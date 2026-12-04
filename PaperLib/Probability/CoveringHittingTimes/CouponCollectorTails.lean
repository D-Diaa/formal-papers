module

public import PaperLib.Probability.CoveringHittingTimes.CoverTime
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.UniformSampling

/-!
# Finite-Horizon Coupon Collector Tail Bounds and Asymptotics

For a finite nonempty measurable state space `α` with measurable singletons, the infinite product
measure `ProbabilityTheory.couponCollectorMeasure α := Measure.infinitePi fun _ : ℕ ↦ uniformOn
(Set.univ : Set α)` models an infinite sequence of independent uniform draws with replacement from
`α` (the coupon-collector trajectory space).

First, we establish the probability-measure instance, coordinate marginals, mutual coordinate
independence (`iIndepFun`), finite-horizon pushforward to `uniformOn (Set.univ : Set (Fin T → α))`,
collision upper bounds via `TauCeti.Probability.UniformSampling`, and exact joint avoidance
probabilities `(1 - S.card / Fintype.card α) ^ T` for any subset `S : Finset α` and horizon
`T : ℕ`.

Second, we prove the union-bound upper tail on incomplete collection in `T` draws (and on
`MeasureTheory.coverTime` exceeding `t`), together with polynomial and exponential upper bounds
`n * (1 - n⁻¹) ^ T ≤ n * exp (-T / n)`.

Third, using the unvisited-coupon count `ProbabilityTheory.unvisitedCount`, negative pairwise
covariance of coupon-miss indicators (`(1 - 2 / n) ^ T ≤ (1 - 1 / n) ^ (2 * T)`), and Chebyshev's
inequality, we prove the second-moment lower-tail bound `((n * (1 - n⁻¹) ^ T))⁻¹` and exponential
bound `exp (T / (n - 1)) / n` for `2 ≤ Fintype.card α`, deduce the `0`-`1` threshold phase
transition around `n * log n` on `Fin (n + 1)`, and exhibit exact non-vacuity witnesses on `Fin 2`.

## Main declarations

- `ProbabilityTheory.couponCollectorMeasure`: infinite product measure of independent uniform
  draws on a finite nonempty measurable state space `α` with measurable singletons, with
  `couponCollectorMeasure_def` and `instIsProbabilityMeasureCouponCollectorMeasure`.
- `ProbabilityTheory.measurePreserving_eval_couponCollectorMeasure`,
  `ProbabilityTheory.couponCollectorMeasure_map_eval`,
  `ProbabilityTheory.iIndepFun_eval_couponCollectorMeasure`,
  `ProbabilityTheory.couponCollectorMeasure_map_fin`,
  `ProbabilityTheory.couponCollectorMeasure_eval_mem`,
  `ProbabilityTheory.couponCollectorMeasure_eval_eq`,
  `ProbabilityTheory.couponCollectorMeasure_prefix_not_injective_le`: coordinate marginals,
  mutual independence, finite-prefix uniform law, and collision bound.
- `ProbabilityTheory.couponCollectorMeasure_forall_lt_not_mem`,
  `ProbabilityTheory.couponCollectorMeasure_forall_lt_not_mem_real`,
  `ProbabilityTheory.couponCollectorMeasure_forall_lt_ne_real`: exact joint avoidance probabilities
  `(1 - S.card / Fintype.card α) ^ T` over the first `T` draws.
- `ProbabilityTheory.couponCollectorMeasure_exists_not_mem_le`,
  `ProbabilityTheory.couponCollectorMeasure_exists_not_mem_le_exp`,
  `ProbabilityTheory.couponCollectorMeasure_coverTime_gt_le`,
  `ProbabilityTheory.couponCollectorMeasure_coverTime_gt_le_exp`: union-bound polynomial and
  exponential upper tail bounds for incomplete collection and `MeasureTheory.coverTime`.
- `ProbabilityTheory.unvisitedCount`, `ProbabilityTheory.integral_unvisitedCount`,
  `ProbabilityTheory.variance_unvisitedCount_le`,
  `ProbabilityTheory.couponCollectorMeasure_forall_mem_le`,
  `ProbabilityTheory.couponCollectorMeasure_forall_mem_le_exp`,
  `ProbabilityTheory.couponCollectorMeasure_coverTime_le_le`,
  `ProbabilityTheory.couponCollectorMeasure_coverTime_le_le_exp`: negative-correlation variance
  bound and Chebyshev lower-tail bounds on complete collection and `MeasureTheory.coverTime`.
- `ProbabilityTheory.tendsto_couponCollectorMeasure_cover_one`,
  `ProbabilityTheory.tendsto_couponCollectorMeasure_cover_zero`: asymptotic `0`-`1` threshold laws
  around `n * Real.log n` on `Fin (n + 1)`.
- `ProbabilityTheory.witness_couponCollectorMeasure_fin2_miss`,
  `ProbabilityTheory.witness_couponCollectorMeasure_fin2_cover`,
  `ProbabilityTheory.witness_couponCollectorMeasure_fin2_coverTime`: exact non-vacuity witnesses
  on `Fin 2`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Coupon-Collector Product Measure and Coordinate Marginals -/

section MeasureAndMarginals

/-- The infinite-horizon coupon-collector probability measure on `ℕ → α`, defined as the countable
product `Measure.infinitePi` of independent uniform draws `uniformOn Set.univ` on `α`. -/
@[nolint unusedArguments]
noncomputable def couponCollectorMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] : Measure (ℕ → α) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set α)

variable (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Definitional unfolding of `couponCollectorMeasure`. -/
theorem couponCollectorMeasure_def :
    couponCollectorMeasure α =
      Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set α) :=
  rfl

/-- `couponCollectorMeasure α` is a probability measure whenever `α` is finite, nonempty, and has
measurable singletons. -/
instance instIsProbabilityMeasureCouponCollectorMeasure :
    IsProbabilityMeasure (couponCollectorMeasure α) := by
  rw [couponCollectorMeasure_def]
  infer_instance

/-- Every coordinate projection `Function.eval n` is measure-preserving from
`couponCollectorMeasure α` to `uniformOn (Set.univ : Set α)`. -/
theorem measurePreserving_eval_couponCollectorMeasure (n : ℕ) :
    MeasurePreserving (Function.eval n) (couponCollectorMeasure α)
      (uniformOn (Set.univ : Set α)) := by
  rw [couponCollectorMeasure_def]
  exact measurePreserving_eval_infinitePi _ n

/-- Each coordinate marginal of `couponCollectorMeasure α` is `uniformOn (Set.univ : Set α)`. -/
@[simp]
theorem couponCollectorMeasure_map_eval (n : ℕ) :
    (couponCollectorMeasure α).map (fun ω : ℕ → α ↦ ω n) =
      uniformOn (Set.univ : Set α) :=
  (measurePreserving_eval_couponCollectorMeasure α n).map_eq

/-- The coordinate projections `fun n ω ↦ ω n` are mutually independent under
`couponCollectorMeasure α`. -/
theorem iIndepFun_eval_couponCollectorMeasure :
    iIndepFun (fun (n : ℕ) (ω : ℕ → α) ↦ ω n) (couponCollectorMeasure α) := by
  rw [couponCollectorMeasure_def]
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : α) ↦ x) fun _ ↦ measurable_id

/-- Pushing `couponCollectorMeasure α` forward to the first `T` coordinates yields the uniform
measure `uniformOn (Set.univ : Set (Fin T → α))`. -/
@[simp]
theorem couponCollectorMeasure_map_fin (T : ℕ) :
    (couponCollectorMeasure α).map (fun (ω : ℕ → α) (j : Fin T) ↦ ω j) =
      uniformOn (Set.univ : Set (Fin T → α)) := by
  rw [couponCollectorMeasure_def,
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    Measure.infinitePi_eq_pi]
  have huniv : (Set.univ : Set (Fin T → α)) =
      Set.univ.pi (fun _ : Fin T ↦ (Set.univ : Set α)) := by
    ext f
    simp
  rw [huniv, uniformOn_pi]

/-- Single-coordinate event probability under `couponCollectorMeasure α`. -/
@[simp]
theorem couponCollectorMeasure_eval_mem (n : ℕ) (s : Set α) :
    couponCollectorMeasure α {ω : ℕ → α | ω n ∈ s} =
      uniformOn (Set.univ : Set α) s := by
  have hm : MeasurableSet s := (Set.toFinite s).measurableSet
  have hpre : {ω : ℕ → α | ω n ∈ s} = Function.eval n ⁻¹' s := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply n) hm,
    couponCollectorMeasure_map_eval]

/-- Single-coordinate singleton probability `(Fintype.card α)⁻¹` under
`couponCollectorMeasure α`. -/
@[simp]
theorem couponCollectorMeasure_eval_eq (n : ℕ) (a : α) :
    couponCollectorMeasure α {ω : ℕ → α | ω n = a} =
      ((Fintype.card α : ℝ≥0∞))⁻¹ := by
  have hset : {ω : ℕ → α | ω n = a} = {ω : ℕ → α | ω n ∈ ({a} : Set α)} := rfl
  rw [hset, couponCollectorMeasure_eval_mem, uniformOn_univ, Measure.count_singleton,
    one_div]

/-- Collision upper bound on the first `T` draws under `couponCollectorMeasure α`: the probability
that the first `T` draws fail to be pairwise distinct is at most `T.choose 2 / Fintype.card α`. -/
theorem couponCollectorMeasure_prefix_not_injective_le (T : ℕ) :
    couponCollectorMeasure α
        {ω : ℕ → α | ¬ Function.Injective (fun j : Fin T ↦ ω j)} ≤
      (T.choose 2 : ℝ≥0∞) / Fintype.card α := by
  have hpre :
      {ω : ℕ → α | ¬ Function.Injective (fun j : Fin T ↦ ω j)} =
        (fun (ω : ℕ → α) (j : Fin T) ↦ ω j) ⁻¹'
          {x : Fin T → α | ¬ Function.Injective x} := rfl
  rw [hpre, ← Measure.map_apply (by fun_prop) (Set.toFinite _).measurableSet,
    couponCollectorMeasure_map_fin]
  simpa using TauCeti.Probability.uniformOn_not_injective_le (ι := Fin T) (κ := α)

end MeasureAndMarginals

/-! ### Joint Avoidance Probabilities and Pathwise Covering Events -/

section MeasurabilityHelpers

private lemma measurableSet_forall_lt_not_mem {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α) (T : ℕ) :
    MeasurableSet {ω : ℕ → α | ∀ j < T, ω j ∉ S} := by
  have hset : {ω : ℕ → α | ∀ j < T, ω j ∉ S} =
      ((Finset.range T : Set ℕ).pi fun _ ↦ (S : Set α)ᶜ) := by
    ext ω
    simp
  rw [hset]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦
    (Set.toFinite (S : Set α)).measurableSet.compl

private lemma measurableSet_forall_lt_ne {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a : α) (T : ℕ) :
    MeasurableSet {ω : ℕ → α | ∀ j < T, ω j ≠ a} := by
  simpa only [Finset.mem_singleton] using measurableSet_forall_lt_not_mem ({a} : Finset α) T

private lemma measurableSet_forall_mem_lt {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (T : ℕ) :
    MeasurableSet {ω : ℕ → α | ∀ a : α, ∃ j < T, ω j = a} := by
  have hset : {ω : ℕ → α | ∀ a : α, ∃ j < T, ω j = a} =
      ⋂ a : α, ⋃ j ∈ Finset.range T, {ω : ℕ → α | ω j = a} := by
    ext ω
    simp
  rw [hset]
  exact MeasurableSet.iInter fun a ↦
    MeasurableSet.biUnion (Finset.range T).countable_toSet fun j _ ↦
      (measurableSet_singleton a).preimage (measurable_pi_apply j)

end MeasurabilityHelpers

section AvoidanceAndEvents

/-- Extended-real joint avoidance probability: under `couponCollectorMeasure α`, the probability
that none of the first `T` draws falls in `S : Finset α` equals
`(uniformOn Set.univ (S : Set α)ᶜ) ^ T`. -/
theorem couponCollectorMeasure_forall_lt_not_mem (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (S : Finset α) (T : ℕ) :
    couponCollectorMeasure α {ω : ℕ → α | ∀ j < T, ω j ∉ S} =
      (uniformOn (Set.univ : Set α) (S : Set α)ᶜ) ^ T := by
  have hset : {ω : ℕ → α | ∀ j < T, ω j ∉ S} =
      ((Finset.range T : Set ℕ).pi fun _ ↦ (S : Set α)ᶜ) := by
    ext ω
    simp
  rw [hset, couponCollectorMeasure_def, Measure.infinitePi_pi]
  · simp
  · intro _ _
    exact (Set.toFinite (S : Set α)).measurableSet.compl

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Real-valued joint avoidance probability: for any `S : Finset α` and `T : ℕ`, the probability
under `couponCollectorMeasure α` that none of the first `T` draws lands in `S` equals
`(1 - (S.card : ℝ) / (Fintype.card α : ℝ)) ^ T`. -/
@[simp]
theorem couponCollectorMeasure_forall_lt_not_mem_real (S : Finset α) (T : ℕ) :
    (couponCollectorMeasure α).real {ω : ℕ → α | ∀ j < T, ω j ∉ S} =
      (1 - (S.card : ℝ) / (Fintype.card α : ℝ)) ^ T := by
  classical
  rw [Measure.real_def, couponCollectorMeasure_forall_lt_not_mem, ENNReal.toReal_pow]
  congr 1
  rw [TauCeti.Probability.uniformOn_toReal]
  have eCompl : {x : α // x ∈ (Set.univ : Set α) ∩ (S : Set α)ᶜ} ≃ {x : α // x ∉ S} :=
    { toFun := fun x ↦ ⟨x.1, x.2.2⟩, invFun := fun x ↦ ⟨x.1, Set.mem_univ _, x.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have eUniv : {x : α // x ∈ (Set.univ : Set α)} ≃ α :=
    { toFun := fun x ↦ x.1, invFun := fun x ↦ ⟨x, Set.mem_univ _⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eCompl, Nat.card_congr eUniv, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe S,
    Nat.cast_sub (Finset.card_le_univ S)]
  have hn0 : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hn0]

/-- Real-valued single-coupon miss probability: for any `a : α` and `T : ℕ`, the probability under
`couponCollectorMeasure α` that `a` is never drawn in the first `T` draws equals
`(1 - (Fintype.card α : ℝ)⁻¹) ^ T`. -/
theorem couponCollectorMeasure_forall_lt_ne_real (a : α) (T : ℕ) :
    (couponCollectorMeasure α).real {ω : ℕ → α | ∀ j < T, ω j ≠ a} =
      (1 - (Fintype.card α : ℝ)⁻¹) ^ T := by
  have hset : {ω : ℕ → α | ∀ j < T, ω j ≠ a} =
      {ω : ℕ → α | ∀ j < T, ω j ∉ ({a} : Finset α)} := by
    ext ω
    simp
  rw [hset, couponCollectorMeasure_forall_lt_not_mem_real, Finset.card_singleton, Nat.cast_one,
    one_div]

/-- Real-valued pairwise coupon miss probability: for distinct coupons `a ≠ b` in `α` and `T : ℕ`,
the probability under `couponCollectorMeasure α` that neither `a` nor `b` is drawn in the first
`T` draws equals `(1 - 2 / (Fintype.card α : ℝ)) ^ T`. -/
theorem couponCollectorMeasure_forall_lt_ne_pair_real {a b : α} (hab : a ≠ b) (T : ℕ) :
    (couponCollectorMeasure α).real {ω : ℕ → α | ∀ j < T, ω j ≠ a ∧ ω j ≠ b} =
      (1 - 2 / (Fintype.card α : ℝ)) ^ T := by
  classical
  have hset : {ω : ℕ → α | ∀ j < T, ω j ≠ a ∧ ω j ≠ b} =
      {ω : ℕ → α | ∀ j < T, ω j ∉ ({a, b} : Finset α)} := by
    ext ω
    simp
  rw [hset, couponCollectorMeasure_forall_lt_not_mem_real, Finset.card_pair hab, Nat.cast_ofNat]

/-- Sublevel equivalence between `MeasureTheory.coverTime` on coordinate paths and universal
coupon coverage over the first `t + 1` draws. -/
theorem coverTime_coord_le_coe_eq (β : Type*) (t : ℕ) :
    {ω : ℕ → β | coverTime (fun k w ↦ w k) ω ≤ (t : WithTop ℕ)} =
      {ω : ℕ → β | ∀ a : β, ∃ j < t + 1, ω j = a} := by
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Nat.cast_withTop, coverTime_le_coe_iff]
  simp only [Nat.lt_succ_iff]

/-- Superlevel equivalence between `(t : WithTop ℕ) < coverTime ...` on coordinate paths and
existence of an unvisited coupon over the first `t + 1` draws. -/
theorem coe_lt_coverTime_coord_eq (β : Type*) (t : ℕ) :
    {ω : ℕ → β | (t : WithTop ℕ) < coverTime (fun k w ↦ w k) ω} =
      {ω : ℕ → β | ∃ a : β, ∀ j < t + 1, ω j ≠ a} := by
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Nat.cast_withTop, ← not_le, coverTime_le_coe_iff]
  simp only [Nat.lt_succ_iff, not_forall, not_exists, not_and]

end AvoidanceAndEvents

/-! ### Union-Bound Upper Tail Inequalities -/

section UpperTails

private lemma one_sub_inv_pow_le_exp (n : ℕ) (T : ℕ) :
    (1 - (n : ℝ)⁻¹) ^ T ≤ Real.exp (-(T : ℝ) / (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnonneg : 0 ≤ 1 - (n : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hn1)
    have hstep : 1 - (n : ℝ)⁻¹ ≤ Real.exp (-(n : ℝ)⁻¹) := by
      linarith [Real.add_one_le_exp (-(n : ℝ)⁻¹)]
    calc
      (1 - (n : ℝ)⁻¹) ^ T ≤ (Real.exp (-(n : ℝ)⁻¹)) ^ T := pow_le_pow_left₀ hnonneg hstep T
      _ = Real.exp ((T : ℝ) * -(n : ℝ)⁻¹) := (Real.exp_nat_mul _ T).symm
      _ = Real.exp (-(T : ℝ) / (n : ℝ)) := by
        congr 1
        ring

/-- **Polynomial union-bound upper tail on incomplete collection.** Under `couponCollectorMeasure α`
with `n = Fintype.card α`, the probability that at least one coupon is missing after `T` draws is
at most `n * (1 - n⁻¹) ^ T`. -/
theorem couponCollectorMeasure_exists_not_mem_le (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (T : ℕ) :
    (couponCollectorMeasure α).real {ω : ℕ → α | ∃ a : α, ∀ j < T, ω j ≠ a} ≤
      (Fintype.card α : ℝ) * (1 - (Fintype.card α : ℝ)⁻¹) ^ T := by
  set n : ℕ := Fintype.card α
  have hunion : {ω : ℕ → α | ∃ a : α, ∀ j < T, ω j ≠ a} =
      ⋃ a : α, {ω : ℕ → α | ∀ j < T, ω j ≠ a} := by
    ext ω
    simp
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hterm_nonneg : 0 ≤ (1 - (n : ℝ)⁻¹) ^ T :=
    pow_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hn1)) T
  have hmeas :
      couponCollectorMeasure α {ω : ℕ → α | ∃ a : α, ∀ j < T, ω j ≠ a} ≤
        ENNReal.ofReal ((n : ℝ) * (1 - (n : ℝ)⁻¹) ^ T) := by
    rw [hunion]
    calc
      couponCollectorMeasure α (⋃ a : α, {ω : ℕ → α | ∀ j < T, ω j ≠ a})
          ≤ ∑' a : α, couponCollectorMeasure α {ω : ℕ → α | ∀ j < T, ω j ≠ a} :=
        measure_iUnion_le _
      _ = ∑ a : α, couponCollectorMeasure α {ω : ℕ → α | ∀ j < T, ω j ≠ a} :=
        tsum_eq_sum fun a ha ↦ (ha (Finset.mem_univ a)).elim
      _ = ∑ _a : α, ENNReal.ofReal ((1 - (n : ℝ)⁻¹) ^ T) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← couponCollectorMeasure_forall_lt_ne_real a T, Measure.real_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ = ENNReal.ofReal ((n : ℝ) * (1 - (n : ℝ)⁻¹) ^ T) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  rw [Measure.real_def]
  calc
    (couponCollectorMeasure α {ω : ℕ → α | ∃ a : α, ∀ j < T, ω j ≠ a}).toReal
        ≤ (ENNReal.ofReal ((n : ℝ) * (1 - (n : ℝ)⁻¹) ^ T)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas
    _ = (n : ℝ) * (1 - (n : ℝ)⁻¹) ^ T :=
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) hterm_nonneg)

/-- **Exponential union-bound upper tail on incomplete collection.** Under
`couponCollectorMeasure α` with `n = Fintype.card α`, the probability that at least one coupon is
missing after `T` draws is at most `n * Real.exp (-(T : ℝ) / n)`. -/
theorem couponCollectorMeasure_exists_not_mem_le_exp (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (T : ℕ) :
    (couponCollectorMeasure α).real {ω : ℕ → α | ∃ a : α, ∀ j < T, ω j ≠ a} ≤
      (Fintype.card α : ℝ) * Real.exp (-(T : ℝ) / (Fintype.card α : ℝ)) :=
  (couponCollectorMeasure_exists_not_mem_le α T).trans <|
    mul_le_mul_of_nonneg_left (one_sub_inv_pow_le_exp (Fintype.card α) T) (Nat.cast_nonneg _)

/-- **Polynomial upper tail on pathwise covering time.** Under `couponCollectorMeasure α` with
`n = Fintype.card α`, the probability that `MeasureTheory.coverTime` exceeds `t : ℕ` is at most
`n * (1 - n⁻¹) ^ (t + 1)`. -/
theorem couponCollectorMeasure_coverTime_gt_le (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (t : ℕ) :
    (couponCollectorMeasure α).real
        {ω : ℕ → α | (t : WithTop ℕ) < coverTime (fun k w ↦ w k) ω} ≤
      (Fintype.card α : ℝ) * (1 - (Fintype.card α : ℝ)⁻¹) ^ (t + 1) := by
  rw [coe_lt_coverTime_coord_eq]
  exact couponCollectorMeasure_exists_not_mem_le α (t + 1)

/-- **Exponential upper tail on pathwise covering time.** Under `couponCollectorMeasure α` with
`n = Fintype.card α`, the probability that `MeasureTheory.coverTime` exceeds `t : ℕ` is at most
`n * Real.exp (-((t + 1 : ℕ) : ℝ) / n)`. -/
theorem couponCollectorMeasure_coverTime_gt_le_exp (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (t : ℕ) :
    (couponCollectorMeasure α).real
        {ω : ℕ → α | (t : WithTop ℕ) < coverTime (fun k w ↦ w k) ω} ≤
      (Fintype.card α : ℝ) * Real.exp (-((t + 1 : ℕ) : ℝ) / (Fintype.card α : ℝ)) := by
  rw [coe_lt_coverTime_coord_eq]
  exact couponCollectorMeasure_exists_not_mem_le_exp α (t + 1)

end UpperTails

/-! ### Negative Correlation, Variance Bound, and Chebyshev Lower Tails -/

section LowerTails

/-- Number of coupons in `α` that have not yet appeared during the first `T` draws along `ω`. -/
noncomputable def unvisitedCount {α : Type*} [Fintype α] (T : ℕ) (ω : ℕ → α) : ℝ :=
  ∑ a : α, Set.indicator {ξ : ℕ → α | ∀ j < T, ξ j ≠ a} (fun _ ↦ (1 : ℝ)) ω

/-- Definitional expansion of `unvisitedCount`. -/
theorem unvisitedCount_def {α : Type*} [Fintype α] (T : ℕ) (ω : ℕ → α) :
    unvisitedCount T ω =
      ∑ a : α, Set.indicator {ξ : ℕ → α | ∀ j < T, ξ j ≠ a} (fun _ ↦ (1 : ℝ)) ω :=
  rfl

/-- At horizon `T = 0`, no draws have occurred, so every coupon in `α` is unvisited. -/
@[simp, grind =]
theorem unvisitedCount_zero (α : Type*) [Fintype α] (ω : ℕ → α) :
    unvisitedCount 0 ω = (Fintype.card α : ℝ) := by
  simp [unvisitedCount_def]

/-- If every coupon in `α` appears at least once before step `T`, then `unvisitedCount T ω = 0`. -/
theorem unvisitedCount_eq_zero_of_forall_mem {α : Type*} [Fintype α] {T : ℕ} {ω : ℕ → α}
    (hω : ∀ a : α, ∃ j < T, ω j = a) :
    unvisitedCount T ω = 0 := by
  rw [unvisitedCount_def]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  obtain ⟨j, hj, hja⟩ := hω a
  have hnot : ω ∉ {ξ : ℕ → α | ∀ k < T, ξ k ≠ a} := by
    simp only [Set.mem_ofPred_eq, not_forall, not_not]
    exact ⟨j, hj, hja⟩
  exact Set.indicator_of_notMem hnot _

private lemma one_sub_two_div_pow_le_one_sub_inv_sq_pow {n : ℕ} (hn : 2 ≤ n) (T : ℕ) :
    (1 - 2 / (n : ℝ)) ^ T ≤ (1 - (n : ℝ)⁻¹) ^ (2 * T) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnonneg : 0 ≤ 1 - 2 / (n : ℝ) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hnR)
  have hbase : 1 - 2 / (n : ℝ) ≤ (1 - (n : ℝ)⁻¹) ^ 2 := by
    have hsq : (1 - (n : ℝ)⁻¹) ^ 2 = 1 - 2 / (n : ℝ) + ((n : ℝ)⁻¹) ^ 2 := by ring
    linarith [sq_nonneg ((n : ℝ)⁻¹)]
  calc
    (1 - 2 / (n : ℝ)) ^ T ≤ ((1 - (n : ℝ)⁻¹) ^ 2) ^ T := pow_le_pow_left₀ hnonneg hbase T
    _ = (1 - (n : ℝ)⁻¹) ^ (2 * T) := by rw [← pow_mul]

section MomentsAndChebyshev

private noncomputable def missInd {α : Type*} (T : ℕ) (a : α) : (ℕ → α) → ℝ :=
  Set.indicator {ξ : ℕ → α | ∀ j < T, ξ j ≠ a} (fun _ ↦ (1 : ℝ))

private lemma measurable_missInd {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (T : ℕ) (a : α) :
    Measurable (missInd T a) :=
  measurable_const.indicator (measurableSet_forall_lt_ne a T)

private lemma memLp_missInd {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure (ℕ → α)) [IsFiniteMeasure μ] (T : ℕ) (a : α) :
    MemLp (missInd T a) 2 μ := by
  classical
  refine MemLp.of_bound (measurable_missInd T a).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [missInd]
  rw [Set.indicator_apply]
  split_ifs <;> norm_num

private lemma integral_missInd {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (T : ℕ) (a : α) :
    ∫ ω : ℕ → α, missInd T a ω ∂couponCollectorMeasure α =
      (1 - (Fintype.card α : ℝ)⁻¹) ^ T := by
  rw [missInd, integral_indicator_const _ (measurableSet_forall_lt_ne a T), smul_eq_mul, mul_one,
    couponCollectorMeasure_forall_lt_ne_real]

private lemma measurable_unvisitedCount {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (T : ℕ) :
    Measurable (unvisitedCount (α := α) T) :=
  Finset.measurable_sum Finset.univ fun a _ ↦ measurable_missInd T a

private lemma memLp_unvisitedCount {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (T : ℕ) :
    MemLp (unvisitedCount (α := α) T) 2 (couponCollectorMeasure α) := by
  classical
  refine MemLp.of_bound (measurable_unvisitedCount T).aestronglyMeasurable
    (Fintype.card α : ℝ) (Eventually.of_forall fun ω ↦ ?_)
  rw [unvisitedCount_def, Real.norm_eq_abs]
  calc
    |∑ a : α, Set.indicator {ξ : ℕ → α | ∀ j < T, ξ j ≠ a} (fun _ ↦ (1 : ℝ)) ω|
        ≤ ∑ a : α, |Set.indicator {ξ : ℕ → α | ∀ j < T, ξ j ≠ a} (fun _ ↦ (1 : ℝ)) ω| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : α, (1 : ℝ) := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [Set.indicator_apply]
      split_ifs <;> norm_num
    _ = (Fintype.card α : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Exact expected number of unvisited coupons after `T` draws under `couponCollectorMeasure α`:
`𝔼[unvisitedCount T] = Fintype.card α * (1 - (Fintype.card α : ℝ)⁻¹) ^ T`. -/
theorem integral_unvisitedCount (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (T : ℕ) :
    ∫ ω : ℕ → α, unvisitedCount T ω ∂couponCollectorMeasure α =
      (Fintype.card α : ℝ) * (1 - (Fintype.card α : ℝ)⁻¹) ^ T := by
  classical
  let μ := couponCollectorMeasure α
  have hsum : ∀ s : Finset α,
      Integrable (fun ω : ℕ → α ↦ ∑ a ∈ s, missInd T a ω) μ ∧
        ∫ ω : ℕ → α, ∑ a ∈ s, missInd T a ω ∂μ =
          ∑ a ∈ s, ∫ ω : ℕ → α, missInd T a ω ∂μ := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_int : Integrable (missInd T a) μ := (memLp_missInd μ T a).integrable one_le_two
      exact ⟨ha_int.add ih.1, (integral_add ha_int ih.1).trans (by rw [ih.2])⟩
  have hfun : unvisitedCount (α := α) T = fun ω ↦ ∑ a : α, missInd T a ω := rfl
  rw [hfun, (hsum Finset.univ).2]
  have hcongr :
      ∑ a : α, (∫ ω : ℕ → α, missInd T a ω ∂μ) =
        ∑ _a : α, (1 - (Fintype.card α : ℝ)⁻¹) ^ T :=
    Finset.sum_congr rfl fun a _ ↦ integral_missInd T a
  rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma covariance_missInd_nonpos {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hcard : 2 ≤ Fintype.card α) (T : ℕ)
    {a b : α} (hab : a ≠ b) :
    covariance (missInd T a) (missInd T b) (couponCollectorMeasure α) ≤ 0 := by
  classical
  have hmul : missInd T a * missInd T b =
      Set.indicator {ω : ℕ → α | ∀ j < T, ω j ≠ a ∧ ω j ≠ b} (fun _ ↦ (1 : ℝ)) := by
    ext ω
    simp only [Pi.mul_apply, missInd, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  have hmeas_pair : MeasurableSet {ω : ℕ → α | ∀ j < T, ω j ≠ a ∧ ω j ≠ b} := by
    have hset : {ω : ℕ → α | ∀ j < T, ω j ≠ a ∧ ω j ≠ b} =
        {ω : ℕ → α | ∀ j < T, ω j ∉ ({a, b} : Finset α)} := by
      ext ω
      simp
    rw [hset]
    exact measurableSet_forall_lt_not_mem ({a, b} : Finset α) T
  rw [covariance_eq_sub (memLp_missInd _ T a) (memLp_missInd _ T b), hmul,
    integral_indicator_const _ hmeas_pair, smul_eq_mul, mul_one,
    couponCollectorMeasure_forall_lt_ne_pair_real hab T,
    integral_missInd T a, integral_missInd T b, sub_nonpos, ← pow_add, ← two_mul]
  exact one_sub_two_div_pow_le_one_sub_inv_sq_pow hcard T

/-- **Negative-correlation variance bound for unvisited coupons.** For `2 ≤ Fintype.card α`,
distinct coupon-miss indicators have nonpositive covariance, so
`Var(unvisitedCount T) ≤ Fintype.card α * (1 - (Fintype.card α : ℝ)⁻¹) ^ T`. -/
theorem variance_unvisitedCount_le {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hcard : 2 ≤ Fintype.card α) (T : ℕ) :
    variance (unvisitedCount (α := α) T) (couponCollectorMeasure α) ≤
      (Fintype.card α : ℝ) * (1 - (Fintype.card α : ℝ)⁻¹) ^ T := by
  classical
  set μ := couponCollectorMeasure α
  have hfun : unvisitedCount (α := α) T = fun ω ↦ ∑ a : α, missInd T a ω := rfl
  rw [hfun, variance_fun_sum (fun a ↦ memLp_missInd μ T a)]
  have hsum_split :
      ∑ a : α, ∑ b : α, covariance (missInd T a) (missInd T b) μ =
        (∑ a : α, variance (missInd T a) μ) +
          ∑ a : α, ∑ b ∈ Finset.univ.erase a, covariance (missInd T a) (missInd T b) μ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun b ↦ covariance (missInd T a) (missInd T b) μ)
      (Finset.mem_univ a), covariance_self (memLp_missInd μ T a).aemeasurable]
  have hdiag :
      ∑ a : α, variance (missInd T a) μ ≤
        (Fintype.card α : ℝ) * (1 - (Fintype.card α : ℝ)⁻¹) ^ T := by
    have hterm : ∀ a : α,
        variance (missInd T a) μ ≤ (1 - (Fintype.card α : ℝ)⁻¹) ^ T := fun a ↦ by
      have hsq : (missInd (α := α) T a) ^ 2 = missInd (α := α) T a := by
        ext ω
        simp only [Pi.pow_apply, missInd, Set.indicator_apply]
        split_ifs <;> norm_num
      rw [variance_eq_sub (memLp_missInd μ T a), hsq, integral_missInd T a]
      exact sub_le_self _ (sq_nonneg _)
    calc
      ∑ a : α, variance (missInd T a) μ
          ≤ ∑ _a : α, (1 - (Fintype.card α : ℝ)⁻¹) ^ T :=
        Finset.sum_le_sum fun a _ ↦ hterm a
      _ = (Fintype.card α : ℝ) * (1 - (Fintype.card α : ℝ)⁻¹) ^ T := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hoff :
      ∑ a : α, ∑ b ∈ Finset.univ.erase a, covariance (missInd T a) (missInd T b) μ ≤ 0 :=
    Finset.sum_nonpos fun a _ ↦ Finset.sum_nonpos fun b hb ↦
      covariance_missInd_nonpos hcard T (Finset.ne_of_mem_erase hb).symm
  linarith

private lemma inv_mul_one_sub_inv_pow_le_exp {n : ℕ} (hn : 2 ≤ n) (T : ℕ) :
    ((n : ℝ) * (1 - (n : ℝ)⁻¹) ^ T)⁻¹ ≤ Real.exp ((T : ℝ) / ((n : ℝ) - 1)) / (n : ℝ) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hbase_eq : (1 - (n : ℝ)⁻¹)⁻¹ = ((n : ℝ) - 1)⁻¹ + 1 := by
    field_simp [hnpos.ne', hn1pos.ne']
    ring
  have hbase_pos : 0 ≤ (1 - (n : ℝ)⁻¹)⁻¹ := by
    rw [hbase_eq]
    positivity
  have hbase_le : (1 - (n : ℝ)⁻¹)⁻¹ ≤ Real.exp (((n : ℝ) - 1)⁻¹) := by
    rw [hbase_eq]
    exact Real.add_one_le_exp (((n : ℝ) - 1)⁻¹)
  have hpow : ((1 - (n : ℝ)⁻¹) ^ T)⁻¹ ≤ Real.exp ((T : ℝ) / ((n : ℝ) - 1)) := by
    calc
      ((1 - (n : ℝ)⁻¹) ^ T)⁻¹ = ((1 - (n : ℝ)⁻¹)⁻¹) ^ T := (inv_pow _ T).symm
      _ ≤ (Real.exp (((n : ℝ) - 1)⁻¹)) ^ T := pow_le_pow_left₀ hbase_pos hbase_le T
      _ = Real.exp ((T : ℝ) * ((n : ℝ) - 1)⁻¹) := (Real.exp_nat_mul _ T).symm
      _ = Real.exp ((T : ℝ) / ((n : ℝ) - 1)) := by rw [div_eq_mul_inv]
  calc
    ((n : ℝ) * (1 - (n : ℝ)⁻¹) ^ T)⁻¹
        = (n : ℝ)⁻¹ * ((1 - (n : ℝ)⁻¹) ^ T)⁻¹ := mul_inv _ _
    _ ≤ (n : ℝ)⁻¹ * Real.exp ((T : ℝ) / ((n : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hnpos.le)
    _ = Real.exp ((T : ℝ) / ((n : ℝ) - 1)) / (n : ℝ) := by
      rw [mul_comm]
      rfl

/-- **Chebyshev polynomial lower-tail bound on complete collection.** When `2 ≤ Fintype.card α`
(`n = Fintype.card α`), the probability under `couponCollectorMeasure α` that every coupon has
been collected within `T` draws is at most `(n * (1 - n⁻¹) ^ T)⁻¹`. -/
theorem couponCollectorMeasure_forall_mem_le (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hcard : 2 ≤ Fintype.card α) (T : ℕ) :
    (couponCollectorMeasure α).real {ω : ℕ → α | ∀ a : α, ∃ j < T, ω j = a} ≤
      ((Fintype.card α : ℝ) * (1 - (Fintype.card α : ℝ)⁻¹) ^ T)⁻¹ := by
  set μ := couponCollectorMeasure α
  set m : ℝ := (Fintype.card α : ℝ) * (1 - (Fintype.card α : ℝ)⁻¹) ^ T
  have hnR : (2 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hcard
  have hbase_pos : 0 < 1 - (Fintype.card α : ℝ)⁻¹ :=
    sub_pos.mpr (inv_lt_one_iff₀.mpr (Or.inr (by linarith)))
  have hm_pos : 0 < m := mul_pos (by linarith) (pow_pos hbase_pos T)
  have hmean : ∫ ω : ℕ → α, unvisitedCount T ω ∂μ = m := integral_unvisitedCount α T
  have hsub : {ω : ℕ → α | ∀ a : α, ∃ j < T, ω j = a} ⊆
      {ω : ℕ → α | m ≤ |unvisitedCount T ω - ∫ x : ℕ → α, unvisitedCount T x ∂μ|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, hmean, unvisitedCount_eq_zero_of_forall_mem hω, zero_sub,
      abs_neg, abs_of_pos hm_pos]
  have hcheb := meas_ge_le_variance_div_sq (μ := μ) (memLp_unvisitedCount T) hm_pos
  have hreal_cheb :
      μ.real {ω : ℕ → α | m ≤ |unvisitedCount T ω - ∫ x : ℕ → α, unvisitedCount T x ∂μ|} ≤
        variance (unvisitedCount T) μ / m ^ 2 := by
    rw [Measure.real_def]
    calc
      (μ {ω : ℕ → α | m ≤ |unvisitedCount T ω - ∫ x : ℕ → α, unvisitedCount T x ∂μ|}).toReal
          ≤ (ENNReal.ofReal (variance (unvisitedCount T) μ / m ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = variance (unvisitedCount T) μ / m ^ 2 :=
        ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg m))
  calc
    μ.real {ω : ℕ → α | ∀ a : α, ∃ j < T, ω j = a}
        ≤ μ.real {ω : ℕ → α | m ≤ |unvisitedCount T ω - ∫ x : ℕ → α, unvisitedCount T x ∂μ|} :=
      measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ variance (unvisitedCount T) μ / m ^ 2 := hreal_cheb
    _ ≤ m / m ^ 2 :=
      div_le_div_of_nonneg_right (variance_unvisitedCount_le hcard T) (sq_nonneg m)
    _ = m⁻¹ := by field_simp [hm_pos.ne']

/-- **Chebyshev exponential lower-tail bound on complete collection.** When `2 ≤ Fintype.card α`
(`n = Fintype.card α`), the probability under `couponCollectorMeasure α` that every coupon has
been collected within `T` draws is at most `Real.exp ((T : ℝ) / (n - 1)) / n`. -/
theorem couponCollectorMeasure_forall_mem_le_exp (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hcard : 2 ≤ Fintype.card α) (T : ℕ) :
    (couponCollectorMeasure α).real {ω : ℕ → α | ∀ a : α, ∃ j < T, ω j = a} ≤
      Real.exp ((T : ℝ) / ((Fintype.card α : ℝ) - 1)) / (Fintype.card α : ℝ) :=
  (couponCollectorMeasure_forall_mem_le α hcard T).trans
    (inv_mul_one_sub_inv_pow_le_exp hcard T)

/-- **Chebyshev polynomial lower-tail bound on pathwise covering time.** When
`2 ≤ Fintype.card α` (`n = Fintype.card α`), the probability under `couponCollectorMeasure α` that
`MeasureTheory.coverTime` is at most `t : ℕ` is at most `(n * (1 - n⁻¹) ^ (t + 1))⁻¹`. -/
theorem couponCollectorMeasure_coverTime_le_le (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hcard : 2 ≤ Fintype.card α) (t : ℕ) :
    (couponCollectorMeasure α).real
        {ω : ℕ → α | coverTime (fun k w ↦ w k) ω ≤ (t : WithTop ℕ)} ≤
      ((Fintype.card α : ℝ) * (1 - (Fintype.card α : ℝ)⁻¹) ^ (t + 1))⁻¹ := by
  rw [coverTime_coord_le_coe_eq]
  exact couponCollectorMeasure_forall_mem_le α hcard (t + 1)

/-- **Chebyshev exponential lower-tail bound on pathwise covering time.** When
`2 ≤ Fintype.card α` (`n = Fintype.card α`), the probability under `couponCollectorMeasure α` that
`MeasureTheory.coverTime` is at most `t : ℕ` is at most
`Real.exp (((t + 1 : ℕ) : ℝ) / (n - 1)) / n`. -/
theorem couponCollectorMeasure_coverTime_le_le_exp (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hcard : 2 ≤ Fintype.card α) (t : ℕ) :
    (couponCollectorMeasure α).real
        {ω : ℕ → α | coverTime (fun k w ↦ w k) ω ≤ (t : WithTop ℕ)} ≤
      Real.exp (((t + 1 : ℕ) : ℝ) / ((Fintype.card α : ℝ) - 1)) / (Fintype.card α : ℝ) := by
  rw [coverTime_coord_le_coe_eq]
  exact couponCollectorMeasure_forall_mem_le_exp α hcard (t + 1)

end MomentsAndChebyshev

end LowerTails

/-! ### Asymptotic `0`-`1` Threshold Laws on `Fin (n + 1)` -/

section Asymptotics

/-- **Upper threshold limit (`P → 1`) for the coupon-collector cover event.** If `T : ℕ → ℕ` and
`ω : ℕ → ℝ` satisfy `Tendsto ω atTop atTop` and eventually
`(n : ℝ) * (Real.log n + ω n) ≤ T n`, then the probability under
`couponCollectorMeasure (Fin (n + 1))` of collecting all `n + 1` coupons within `T (n + 1)` draws
converges to `1` as `n → ∞`. -/
theorem tendsto_couponCollectorMeasure_cover_one {T : ℕ → ℕ} {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop)
    (hT : ∀ᶠ (n : ℕ) in atTop, (n : ℝ) * (Real.log (n : ℝ) + ω n) ≤ (T n : ℝ)) :
    Tendsto
      (fun n ↦ (couponCollectorMeasure (Fin (n + 1))).real
        {ξ | ∀ a : Fin (n + 1), ∃ j < T (n + 1), ξ j = a})
      atTop (𝓝 1) := by
  let p : ℕ → ℝ := fun n ↦ (couponCollectorMeasure (Fin (n + 1))).real
    {ξ | ∀ a : Fin (n + 1), ∃ j < T (n + 1), ξ j = a}
  have hω_shift : Tendsto (fun n ↦ ω (n + 1)) atTop atTop :=
    hω.comp (tendsto_add_atTop_nat 1)
  have hlim_lower : Tendsto (fun n ↦ 1 - Real.exp (-ω (n + 1))) atTop (𝓝 1) := by
    have hexp : Tendsto (fun n ↦ Real.exp (-ω (n + 1))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hω_shift)
    simpa using tendsto_const_nhds.sub hexp
  have hT_shift : ∀ᶠ (n : ℕ) in atTop,
      ((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) + ω (n + 1)) ≤ (T (n + 1) : ℝ) :=
    (tendsto_add_atTop_nat 1).eventually hT
  have hlower : ∀ᶠ n in atTop, 1 - Real.exp (-ω (n + 1)) ≤ p n := by
    filter_upwards [hT_shift] with n hn
    set m : ℕ := n + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hcompl :
        {ξ : ℕ → Fin m | ∀ a : Fin m, ∃ j < T m, ξ j = a}ᶜ =
          {ξ : ℕ → Fin m | ∃ a : Fin m, ∀ j < T m, ξ j ≠ a} := by
      ext ξ
      simp
    have hp_eq : p n =
        1 - (couponCollectorMeasure (Fin m)).real
          {ξ : ℕ → Fin m | ∃ a : Fin m, ∀ j < T m, ξ j ≠ a} := by
      dsimp only [p]
      have hsub := probReal_compl_eq_one_sub (μ := couponCollectorMeasure (Fin m))
        (measurableSet_forall_mem_lt (T m))
      rw [hcompl] at hsub
      linarith
    have hmiss_le :
        (couponCollectorMeasure (Fin m)).real
            {ξ : ℕ → Fin m | ∃ a : Fin m, ∀ j < T m, ξ j ≠ a} ≤
          Real.exp (-ω m) := by
      have h1 := couponCollectorMeasure_exists_not_mem_le_exp (Fin m) (T m)
      rw [Fintype.card_fin] at h1
      have hexp_arg : -(T m : ℝ) / (m : ℝ) ≤ -Real.log (m : ℝ) - ω m := by
        have hdiv : Real.log (m : ℝ) + ω m ≤ (T m : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ hm_pos, mul_comm]
          exact hn
        have hneg : -(T m : ℝ) / (m : ℝ) = -((T m : ℝ) / (m : ℝ)) := by ring
        linarith
      calc
        (couponCollectorMeasure (Fin m)).real
            {ξ : ℕ → Fin m | ∃ a : Fin m, ∀ j < T m, ξ j ≠ a}
            ≤ (m : ℝ) * Real.exp (-(T m : ℝ) / (m : ℝ)) := h1
        _ ≤ (m : ℝ) * Real.exp (-Real.log (m : ℝ) - ω m) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hm_pos.le
        _ = (m : ℝ) * (Real.exp (-Real.log (m : ℝ)) * Real.exp (-ω m)) := by
          rw [sub_eq_add_neg, Real.exp_add]
        _ = Real.exp (-ω m) := by
          rw [Real.exp_neg, Real.exp_log hm_pos]
          field_simp [hm_pos.ne']
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lower tendsto_const_nhds hlower
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- **Lower threshold limit (`P → 0`) for the coupon-collector cover event.** If `T : ℕ → ℕ` and
`ω : ℕ → ℝ` satisfy `Tendsto ω atTop atTop` and eventually
`(T n : ℝ) ≤ (n : ℝ) * (Real.log n - ω n)`, then the probability under
`couponCollectorMeasure (Fin (n + 1))` of collecting all `n + 1` coupons within `T (n + 1)` draws
converges to `0` as `n → ∞`. -/
theorem tendsto_couponCollectorMeasure_cover_zero {T : ℕ → ℕ} {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop)
    (hT : ∀ᶠ (n : ℕ) in atTop, (T n : ℝ) ≤ (n : ℝ) * (Real.log (n : ℝ) - ω n)) :
    Tendsto
      (fun n ↦ (couponCollectorMeasure (Fin (n + 1))).real
        {ξ | ∀ a : Fin (n + 1), ∃ j < T (n + 1), ξ j = a})
      atTop (𝓝 0) := by
  let p : ℕ → ℝ := fun n ↦ (couponCollectorMeasure (Fin (n + 1))).real
    {ξ | ∀ a : Fin (n + 1), ∃ j < T (n + 1), ξ j = a}
  have hω_shift : Tendsto (fun n ↦ ω (n + 1)) atTop atTop :=
    hω.comp (tendsto_add_atTop_nat 1)
  have hlim_upper : Tendsto (fun n ↦ Real.exp (1 - ω (n + 1))) atTop (𝓝 0) := by
    have hbot : Tendsto (fun n ↦ 1 - ω (n + 1)) atTop atBot := by
      simp_rw [sub_eq_add_neg]
      exact tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp hω_shift)
    exact Real.tendsto_exp_atBot.comp hbot
  have hT_shift : ∀ᶠ (n : ℕ) in atTop,
      (T (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - ω (n + 1)) :=
    (tendsto_add_atTop_nat 1).eventually hT
  have hupper : ∀ᶠ n in atTop, p n ≤ Real.exp (1 - ω (n + 1)) := by
    filter_upwards [hT_shift, hω_shift.eventually_ge_atTop 0, eventually_ge_atTop 1] with
      n hn hωn hn1
    set m : ℕ := n + 1
    have hcard : 2 ≤ Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
      linarith
    have hp_le := couponCollectorMeasure_forall_mem_le_exp (Fin m) hcard (T m)
    rw [Fintype.card_fin] at hp_le
    have hlog_le : Real.log (m : ℝ) ≤ (m : ℝ) - 1 := by
      have hexp := Real.add_one_le_exp (Real.log (m : ℝ))
      rw [Real.exp_log hm_pos] at hexp
      linarith
    have hexp_arg : (T m : ℝ) / ((m : ℝ) - 1) ≤ Real.log (m : ℝ) + (1 - ω m) := by
      rw [div_le_iff₀ hm1_pos]
      have hdiff :
          (Real.log (m : ℝ) + (1 - ω m)) * ((m : ℝ) - 1) -
              (m : ℝ) * (Real.log (m : ℝ) - ω m) =
            ((m : ℝ) - 1 - Real.log (m : ℝ)) + ω m := by
        ring
      linarith
    calc
      p n ≤ Real.exp ((T m : ℝ) / ((m : ℝ) - 1)) / (m : ℝ) := hp_le
      _ ≤ Real.exp (Real.log (m : ℝ) + (1 - ω m)) / (m : ℝ) :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hexp_arg) hm_pos.le
      _ = (Real.exp (Real.log (m : ℝ)) * Real.exp (1 - ω m)) / (m : ℝ) := by rw [Real.exp_add]
      _ = Real.exp (1 - ω m) := by
        rw [Real.exp_log hm_pos]
        field_simp [hm_pos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upper
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hupper

end Asymptotics

/-! ### Non-Vacuity Witnesses on `Fin 2` -/

section Witnesses

/-- **Single-coupon miss witness on `Fin 2`.** Under `couponCollectorMeasure (Fin 2)`, the
probability of missing coupon `0` in `2` draws equals `1 / 4`. -/
theorem witness_couponCollectorMeasure_fin2_miss :
    (couponCollectorMeasure (Fin 2)).real {ω : ℕ → Fin 2 | ∀ j < 2, ω j ≠ 0} = 1 / 4 := by
  rw [couponCollectorMeasure_forall_lt_ne_real, Fintype.card_fin]
  norm_num

/-- **Exact two-draw cover probability witness on `Fin 2`.** Under `couponCollectorMeasure (Fin 2)`,
both the two-draw complete-collection event and its complement have exact probability `1 / 2`,
strictly between `0` and `1`, matching the union-bound upper tail
`2 * (1 - 1 / 2) ^ 2 = 1 / 2`. -/
theorem witness_couponCollectorMeasure_fin2_cover :
    (couponCollectorMeasure (Fin 2)).real {ω : ℕ → Fin 2 | ∀ a : Fin 2, ∃ j < 2, ω j = a} =
        1 / 2 ∧
      (couponCollectorMeasure (Fin 2)).real {ω : ℕ → Fin 2 | ∃ a : Fin 2, ∀ j < 2, ω j ≠ a} =
        1 / 2 := by
  have hunion :
      {ω : ℕ → Fin 2 | ∃ a : Fin 2, ∀ j < 2, ω j ≠ a} =
        {ω : ℕ → Fin 2 | ∀ j < 2, ω j ≠ 0} ∪ {ω : ℕ → Fin 2 | ∀ j < 2, ω j ≠ 1} := by
    ext ω
    simp [Fin.exists_fin_two]
  have hdisj : Disjoint
      {ω : ℕ → Fin 2 | ∀ j < 2, ω j ≠ 0} {ω : ℕ → Fin 2 | ∀ j < 2, ω j ≠ 1} := by
    rw [Set.disjoint_left]
    intro ω h0 h1
    exact (Fin.exists_fin_two.mp ⟨ω 0, rfl⟩).elim (h0 0 (by decide)) (h1 0 (by decide))
  have hmiss :
      (couponCollectorMeasure (Fin 2)).real
          {ω : ℕ → Fin 2 | ∃ a : Fin 2, ∀ j < 2, ω j ≠ a} = 1 / 2 := by
    rw [hunion, measureReal_union hdisj (measurableSet_forall_lt_ne (1 : Fin 2) 2),
      couponCollectorMeasure_forall_lt_ne_real, couponCollectorMeasure_forall_lt_ne_real,
      Fintype.card_fin]
    norm_num
  have hcompl :
      {ω : ℕ → Fin 2 | ∀ a : Fin 2, ∃ j < 2, ω j = a}ᶜ =
        {ω : ℕ → Fin 2 | ∃ a : Fin 2, ∀ j < 2, ω j ≠ a} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists, not_and]
  have hcov :
      (couponCollectorMeasure (Fin 2)).real
          {ω : ℕ → Fin 2 | ∀ a : Fin 2, ∃ j < 2, ω j = a} = 1 / 2 := by
    have hsub := probReal_compl_eq_one_sub (μ := couponCollectorMeasure (Fin 2))
      (measurableSet_forall_mem_lt (α := Fin 2) 2)
    rw [hcompl, hmiss] at hsub
    linarith
  exact ⟨hcov, hmiss⟩

/-- **Pathwise covering-time witness on `Fin 2`.** Under `couponCollectorMeasure (Fin 2)`, the
events `{coverTime ≤ 1}` and `{1 < coverTime}` both have exact probability `1 / 2`. -/
theorem witness_couponCollectorMeasure_fin2_coverTime :
    (couponCollectorMeasure (Fin 2)).real
        {ω : ℕ → Fin 2 | coverTime (fun k w ↦ w k) ω ≤ ((1 : ℕ) : WithTop ℕ)} = 1 / 2 ∧
      (couponCollectorMeasure (Fin 2)).real
        {ω : ℕ → Fin 2 | ((1 : ℕ) : WithTop ℕ) < coverTime (fun k w ↦ w k) ω} = 1 / 2 := by
  rw [coverTime_coord_le_coe_eq, coe_lt_coverTime_coord_eq]
  exact witness_couponCollectorMeasure_fin2_cover

end Witnesses

end ProbabilityTheory

end
