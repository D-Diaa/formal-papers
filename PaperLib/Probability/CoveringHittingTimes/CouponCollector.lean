module

public import PaperLib.Probability.CoveringHittingTimes.WalkCover
public import Mathlib.NumberTheory.Harmonic.Defs

import PaperLib.Probability.CoveringHittingTimes.Matthews
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Coupon Collector Cover Time and Logarithmic Asymptotics

For a finite nonempty measurable state space `S` with measurable singletons, the state-independent
uniform Markov kernel `Kernel.const S (ProbabilityTheory.uniformOn (Set.univ : Set S))` models
independent uniform sampling with replacement (the classical coupon-collector chain).

We compute its exact state-to-state hitting times, commute times, return times, and subset/global
cover times, demonstrating that constant off-diagonal hitting times achieve simultaneous equality in
both Matthews bounds with exact harmonic factor `harmonic (Fintype.card S - 1)`, and derive the
sharp logarithmic sandwich on `1 + meanCoverTime` in both `ℝ≥0∞` and `ℝ`.

## Main declarations

- `ProbabilityTheory.Kernel.const_uniformOn_meanHittingTime_of_ne`: for `x ≠ y`, the uniform kernel
  has mean hitting time `(Fintype.card S : ℝ≥0∞)`.
- `ProbabilityTheory.Kernel.const_uniformOn_commuteTime_of_ne`: for `x ≠ y`, the uniform kernel has
  commute time `2 * (Fintype.card S : ℝ≥0∞)`.
- `ProbabilityTheory.Kernel.const_uniformOn_meanReturnTime`: every state `x : S` has mean return
  time `(Fintype.card S : ℝ≥0∞)`.
- `ProbabilityTheory.Kernel.const_uniformOn_meanCoverAfter_of_mem`,
  `ProbabilityTheory.Kernel.const_uniformOn_meanCoverTime`: exact subset and global cover-time
  formulas `(Fintype.card S : ℝ≥0∞) * ENNReal.ofReal (harmonic (Fintype.card S - 1) : ℝ)`.
- `ProbabilityTheory.Kernel.const_uniformOn_meanCoverTime_lt_top`,
  `ProbabilityTheory.Kernel.const_uniformOn_meanCoverTime_ne_top`: finiteness of the coupon
  collector mean cover time.
- `ProbabilityTheory.Kernel.one_add_const_uniformOn_meanCoverTime`,
  `ProbabilityTheory.Kernel.toReal_const_uniformOn_meanCoverTime`,
  `ProbabilityTheory.Kernel.one_add_toReal_const_uniformOn_meanCoverTime`: exact `n * harmonic n`
  identities for `1 + meanCoverTime` in `ℝ≥0∞` and `ℝ`.
- `ProbabilityTheory.Kernel.ennreal_mul_log_add_one_le_one_add_const_uniformOn_meanCoverTime`,
  `ProbabilityTheory.Kernel.one_add_const_uniformOn_meanCoverTime_le_mul_one_add_log`,
  `ProbabilityTheory.Kernel.mul_log_add_one_le_one_add_toReal_const_uniformOn_meanCoverTime`,
  `ProbabilityTheory.Kernel.one_add_toReal_const_uniformOn_meanCoverTime_le_mul_one_add_log`:
  logarithmic lower and upper bounds `n log(n + 1) ≤ 1 + c(x) ≤ n (1 + log n)` in `ℝ≥0∞` and `ℝ`.
- `ProbabilityTheory.Kernel.const_uniformOn_meanCoverTime_pos_iff`,
  `ProbabilityTheory.Kernel.const_uniformOn_meanCoverTime_pos`,
  `ProbabilityTheory.Kernel.exists_pos_lt_top_const_uniformOn_meanCoverTime`: nontriviality
  characterization and `[Nontrivial S]` strict-positivity / finiteness witnesses.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

/-! ### Exact hitting, commute, and return times of the uniform kernel -/

section UniformHelpers

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma uniformOn_univ_singleton (y : S) :
    uniformOn (Set.univ : Set S) {y} = ((Fintype.card S : ℝ≥0∞))⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton, one_div]

private lemma lintegral_uniformOn_univ (f : S → ℝ≥0∞) :
    ∫⁻ w, f w ∂uniformOn (Set.univ : Set S) =
      (∑ w : S, f w) * ((Fintype.card S : ℝ≥0∞))⁻¹ := by
  rw [lintegral_fintype, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [uniformOn_univ_singleton]

end UniformHelpers

section HittingAndReturn

variable {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma one_add_lintegral_ite_uniformOn_univ [DecidableEq S] (y : S) :
    1 + ∫⁻ w, (if w = y then (0 : ℝ≥0∞) else (Fintype.card S : ℝ≥0∞))
        ∂uniformOn (Set.univ : Set S) =
      (Fintype.card S : ℝ≥0∞) := by
  have hn0 : (Fintype.card S : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hntop : (Fintype.card S : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (Fintype.card S)
  have hsum : (∑ w : S, if w = y then (0 : ℝ≥0∞) else (Fintype.card S : ℝ≥0∞)) =
      ((Fintype.card S - 1 : ℕ) : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y),
      ite_eq_left_of_eq_true _ _ (eq_true rfl), zero_add]
    have herase : ∑ w ∈ Finset.univ.erase y,
          (if w = y then (0 : ℝ≥0∞) else (Fintype.card S : ℝ≥0∞)) =
        ∑ _w ∈ Finset.univ.erase y, (Fintype.card S : ℝ≥0∞) :=
      Finset.sum_congr rfl fun w hw ↦
        ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hw))
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ,
      nsmul_eq_mul]
  rw [lintegral_uniformOn_univ, hsum, mul_assoc, ENNReal.mul_inv_cancel hn0 hntop, mul_one,
    ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le Fintype.card_pos]

/-- **Coupon-collector state-to-state hitting time.** Under the state-independent uniform Markov
kernel `Kernel.const S (uniformOn Set.univ)` on a finite nonempty measurable state space `S` with
measurable singletons, the mean hitting time between any two distinct states `x ≠ y` equals
`(Fintype.card S : ℝ≥0∞)`. -/
theorem const_uniformOn_meanHittingTime_of_ne {x y : S} (hxy : x ≠ y) :
    (Kernel.const S (uniformOn (Set.univ : Set S))).meanHittingTime x y =
      (Fintype.card S : ℝ≥0∞) := by
  classical
  let κ : Kernel S S := Kernel.const S (uniformOn (Set.univ : Set S))
  let g : S → ℝ≥0∞ := fun z ↦ if z = y then 0 else (Fintype.card S : ℝ≥0∞)
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_singleton y) measurable_const measurable_const
  have hg_fin : ∀ z, g z ≠ ⊤ := fun z ↦ by
    dsimp only [g]
    split_ifs
    · exact ENNReal.zero_ne_top
    · exact ENNReal.natCast_ne_top (Fintype.card S)
  have hg_zero : ∀ z ∈ ({y} : Set S), g z = 0 := fun z hz ↦ by
    dsimp only [g]
    exact ite_eq_left_of_eq_true _ _ (eq_true (Set.mem_singleton_iff.mp hz))
  have hg_eq : ∀ z ∉ ({y} : Set S), g z = 1 + ∫⁻ w, g w ∂(κ z) := fun z hz ↦ by
    have hzy : z ≠ y := Set.mem_singleton_iff.not.mp hz
    dsimp only [g, κ]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hzy), Kernel.const_apply,
      one_add_lintegral_ite_uniformOn_univ y]
  have hreach : ∀ z : S, ∃ n, 0 < (κ ^ n) z {y} := fun z ↦ by
    refine ⟨1, ?_⟩
    dsimp only [κ]
    rw [pow_one, Kernel.const_apply, uniformOn_univ_singleton]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (Fintype.card S))
  have hsol := κ.eq_meanSetHittingTime_of_finite (measurableSet_singleton y) hg_meas hg_fin
    hg_zero hg_eq hreach x
  rw [meanHittingTime_def, ← hsol]
  exact ite_eq_right_of_eq_false _ _ (eq_false hxy)

/-- **Coupon-collector commute time.** Under `Kernel.const S (uniformOn Set.univ)`, any two distinct
states `x ≠ y` have commute time `2 * (Fintype.card S : ℝ≥0∞)`. -/
theorem const_uniformOn_commuteTime_of_ne {x y : S} (hxy : x ≠ y) :
    (Kernel.const S (uniformOn (Set.univ : Set S))).commuteTime x y =
      2 * (Fintype.card S : ℝ≥0∞) := by
  rw [commuteTime_def, const_uniformOn_meanHittingTime_of_ne hxy,
    const_uniformOn_meanHittingTime_of_ne hxy.symm, two_mul]

/-- **Coupon-collector mean return time.** Under `Kernel.const S (uniformOn Set.univ)`, every state
`x : S` has mean return time `(Fintype.card S : ℝ≥0∞)`. -/
@[simp, grind =]
theorem const_uniformOn_meanReturnTime (x : S) :
    (Kernel.const S (uniformOn (Set.univ : Set S))).meanReturnTime x =
      (Fintype.card S : ℝ≥0∞) := by
  classical
  rw [meanReturnTime_eq_one_add_lintegral_meanHittingTime, Kernel.const_apply]
  have hcongr : ∫⁻ y, (Kernel.const S (uniformOn (Set.univ : Set S))).meanHittingTime y x
        ∂uniformOn (Set.univ : Set S) =
      ∫⁻ y, (if y = x then (0 : ℝ≥0∞) else (Fintype.card S : ℝ≥0∞))
        ∂uniformOn (Set.univ : Set S) := by
    refine lintegral_congr fun y ↦ ?_
    by_cases hyx : y = x
    · rw [hyx, meanHittingTime_self, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    · rw [const_uniformOn_meanHittingTime_of_ne hyx, ite_eq_right_of_eq_false _ _ (eq_false hyx)]
  rw [hcongr, one_add_lintegral_ite_uniformOn_univ x]

end HittingAndReturn

/-! ### Exact coupon-collector cover time and logarithmic sandwich -/

section HarmonicHelpers

private lemma harmonic_cast_nonneg (m : ℕ) : (0 : ℝ) ≤ (harmonic m : ℝ) :=
  (Real.log_nonneg (by norm_cast; omega)).trans (log_add_one_le_harmonic m)

private lemma harmonic_cast_pos {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) < (harmonic m : ℝ) :=
  (Real.log_pos (by norm_cast; omega)).trans_le (log_add_one_le_harmonic m)

end HarmonicHelpers

section CoverTimeExact

variable {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Coupon-collector subset cover time.** Under `Kernel.const S (uniformOn Set.univ)`, starting
from `x ∈ A`, the expected time to cover any subset `A : Set S` equals
`(Fintype.card S : ℝ≥0∞) * ENNReal.ofReal (harmonic (A.ncard - 1) : ℝ)`. -/
theorem const_uniformOn_meanCoverAfter_of_mem {A : Set S} {x : S} (hx : x ∈ A) :
    (Kernel.const S (uniformOn (Set.univ : Set S))).meanCoverAfter A x =
      (Fintype.card S : ℝ≥0∞) * ENNReal.ofReal (harmonic (A.ncard - 1) : ℝ) :=
  (Kernel.const S (uniformOn (Set.univ : Set S))).meanCoverAfter_eq_mul_harmonic_pred_of_const
    A.toFinite hx fun _ _ _ _ hne ↦ const_uniformOn_meanHittingTime_of_ne hne

/-- **Exact coupon-collector cover time.** Under `Kernel.const S (uniformOn Set.univ)`, the mean
global cover time from any starting state `x : S` equals
`(Fintype.card S : ℝ≥0∞) * ENNReal.ofReal (harmonic (Fintype.card S - 1) : ℝ)`. -/
@[simp, grind =]
theorem const_uniformOn_meanCoverTime (x : S) :
    (Kernel.const S (uniformOn (Set.univ : Set S))).meanCoverTime x =
      (Fintype.card S : ℝ≥0∞) * ENNReal.ofReal (harmonic (Fintype.card S - 1) : ℝ) := by
  rw [(Kernel.const S (uniformOn (Set.univ : Set S))).meanCoverTime_eq_mul_harmonic_pred_of_const x
    (fun _ _ hne ↦ const_uniformOn_meanHittingTime_of_ne hne), Nat.card_eq_fintype_card]

end CoverTimeExact

section CoverTimeQualitative

variable {S : Type*} [Finite S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The coupon-collector mean global cover time is strictly less than `⊤` from every state. -/
theorem const_uniformOn_meanCoverTime_lt_top (x : S) :
    (Kernel.const S (uniformOn (Set.univ : Set S))).meanCoverTime x < ⊤ := by
  cases nonempty_fintype S
  rw [const_uniformOn_meanCoverTime]
  exact ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top ENNReal.ofReal_lt_top

/-- The coupon-collector mean global cover time is finite (`≠ ⊤`) from every starting state. -/
theorem const_uniformOn_meanCoverTime_ne_top (x : S) :
    (Kernel.const S (uniformOn (Set.univ : Set S))).meanCoverTime x ≠ ⊤ :=
  (const_uniformOn_meanCoverTime_lt_top x).ne

/-- The coupon-collector mean global cover time from `x : S` is strictly positive if and only if `S`
is nontrivial. -/
theorem const_uniformOn_meanCoverTime_pos_iff (x : S) :
    0 < (Kernel.const S (uniformOn (Set.univ : Set S))).meanCoverTime x ↔ Nontrivial S := by
  cases nonempty_fintype S
  rw [const_uniformOn_meanCoverTime, ENNReal.mul_pos_iff]
  refine ⟨fun ⟨_, hpos⟩ ↦ Fintype.one_lt_card_iff_nontrivial.mp ?_, fun hnt ↦ ?_⟩
  · by_contra! hle
    have hsub : Fintype.card S - 1 = 0 := Nat.sub_eq_zero_of_le hle
    rw [hsub, harmonic_zero, Rat.cast_zero, ENNReal.ofReal_zero] at hpos
    exact lt_irrefl 0 hpos
  · have hlt : 1 < Fintype.card S := Fintype.one_lt_card_iff_nontrivial.mpr hnt
    exact ⟨Nat.cast_pos.mpr Fintype.card_pos,
      ENNReal.ofReal_pos.mpr (harmonic_cast_pos (Nat.le_sub_one_of_lt hlt))⟩

end CoverTimeQualitative

section CoverTimeAsymptotics

variable {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Full-collection identity in `ℝ≥0∞`.** Adding the initial draw at time `0` shifts the harmonic
factor from `harmonic (Fintype.card S - 1)` to `harmonic (Fintype.card S)`:
`1 + meanCoverTime x = Fintype.card S * ENNReal.ofReal (harmonic (Fintype.card S))`. -/
theorem one_add_const_uniformOn_meanCoverTime (x : S) :
    1 + (Kernel.const S (uniformOn (Set.univ : Set S))).meanCoverTime x =
      (Fintype.card S : ℝ≥0∞) * ENNReal.ofReal (harmonic (Fintype.card S) : ℝ) := by
  set n := Fintype.card S
  have hn_pos : 0 < n := Fintype.card_pos
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hharm : (harmonic n : ℝ) = (harmonic (n - 1) : ℝ) + ((n : ℝ))⁻¹ := by
    conv_lhs => rw [← Nat.sub_add_cancel hn_pos]
    rw [harmonic_succ, Nat.sub_add_cancel hn_pos, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
  rw [const_uniformOn_meanCoverTime, hharm,
    ENNReal.ofReal_add (harmonic_cast_nonneg _) (by positivity),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn_pos), ENNReal.ofReal_natCast, mul_add,
    ENNReal.mul_inv_cancel hn0 hntop, add_comm]

/-- **Real-valued coupon-collector cover time.** Converting `meanCoverTime x` to `ℝ` via `.toReal`
gives `(Fintype.card S : ℝ) * (harmonic (Fintype.card S - 1) : ℝ)`. -/
theorem toReal_const_uniformOn_meanCoverTime (x : S) :
    ((Kernel.const S (uniformOn (Set.univ : Set S))).meanCoverTime x).toReal =
      (Fintype.card S : ℝ) * (harmonic (Fintype.card S - 1) : ℝ) := by
  rw [const_uniformOn_meanCoverTime, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (harmonic_cast_nonneg _)]

/-- **Real-valued full-collection identity.** For every `x : S`,
`1 + (meanCoverTime x).toReal = (Fintype.card S : ℝ) * (harmonic (Fintype.card S) : ℝ)`. -/
theorem one_add_toReal_const_uniformOn_meanCoverTime (x : S) :
    1 + ((Kernel.const S (uniformOn (Set.univ : Set S))).meanCoverTime x).toReal =
      (Fintype.card S : ℝ) * (harmonic (Fintype.card S) : ℝ) := by
  have h := congrArg ENNReal.toReal (one_add_const_uniformOn_meanCoverTime (S := S) x)
  rwa [ENNReal.toReal_add ENNReal.one_ne_top (const_uniformOn_meanCoverTime_ne_top x),
    ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (harmonic_cast_nonneg _)] at h

/-- **Logarithmic lower bound on the coupon-collector cover time (`ℝ≥0∞` form).** For every `x : S`,
`Fintype.card S * ENNReal.ofReal (Real.log (Fintype.card S + 1)) ≤ 1 + meanCoverTime x`. -/
theorem ennreal_mul_log_add_one_le_one_add_const_uniformOn_meanCoverTime (x : S) :
    (Fintype.card S : ℝ≥0∞) * ENNReal.ofReal (Real.log (Fintype.card S + 1)) ≤
      1 + (Kernel.const S (uniformOn (Set.univ : Set S))).meanCoverTime x := by
  rw [one_add_const_uniformOn_meanCoverTime]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic (Fintype.card S)

/-- **Logarithmic upper bound on the coupon-collector cover time (`ℝ≥0∞` form).** For every `x : S`,
`1 + meanCoverTime x ≤ Fintype.card S * (1 + ENNReal.ofReal (Real.log (Fintype.card S)))`. -/
theorem one_add_const_uniformOn_meanCoverTime_le_mul_one_add_log (x : S) :
    1 + (Kernel.const S (uniformOn (Set.univ : Set S))).meanCoverTime x ≤
      (Fintype.card S : ℝ≥0∞) * (1 + ENNReal.ofReal (Real.log (Fintype.card S))) := by
  rw [one_add_const_uniformOn_meanCoverTime]
  have hlog_nonneg : 0 ≤ Real.log (Fintype.card S) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hlog_nonneg]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (harmonic_le_one_add_log (Fintype.card S))) _

/-- **Logarithmic lower bound on the coupon-collector cover time (`ℝ` form).** For every `x : S`,
`(Fintype.card S : ℝ) * Real.log (Fintype.card S + 1) ≤ 1 + (meanCoverTime x).toReal`. -/
theorem mul_log_add_one_le_one_add_toReal_const_uniformOn_meanCoverTime (x : S) :
    (Fintype.card S : ℝ) * Real.log (Fintype.card S + 1) ≤
      1 + ((Kernel.const S (uniformOn (Set.univ : Set S))).meanCoverTime x).toReal := by
  rw [one_add_toReal_const_uniformOn_meanCoverTime]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic (Fintype.card S)

/-- **Logarithmic upper bound on the coupon-collector cover time (`ℝ` form).** For every `x : S`,
`1 + (meanCoverTime x).toReal ≤ (Fintype.card S : ℝ) * (1 + Real.log (Fintype.card S))`. -/
theorem one_add_toReal_const_uniformOn_meanCoverTime_le_mul_one_add_log (x : S) :
    1 + ((Kernel.const S (uniformOn (Set.univ : Set S))).meanCoverTime x).toReal ≤
      (Fintype.card S : ℝ) * (1 + Real.log (Fintype.card S)) := by
  rw [one_add_toReal_const_uniformOn_meanCoverTime]
  exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log (Fintype.card S)) (Nat.cast_nonneg _)

end CoverTimeAsymptotics

/-! ### Non-vacuity and strict-positivity witnesses -/

section Witnesses

/-- On any finite nontrivial measurable state space with measurable singletons, the uniform
coupon-collector mean cover time is strictly positive from every starting state. -/
theorem const_uniformOn_meanCoverTime_pos {S : Type*} [Finite S] [Nontrivial S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (x : S) :
    0 < (Kernel.const S (uniformOn (Set.univ : Set S))).meanCoverTime x :=
  (const_uniformOn_meanCoverTime_pos_iff x).mpr inferInstance

/-- **Strict-positivity and finiteness witness.** On any finite nontrivial measurable state space
with measurable singletons, there exists a starting state `x : S` whose uniform coupon-collector
mean global cover time satisfies `0 < meanCoverTime x < ⊤`. -/
theorem exists_pos_lt_top_const_uniformOn_meanCoverTime (S : Type*) [Finite S] [Nontrivial S]
    [MeasurableSpace S] [MeasurableSingletonClass S] :
    ∃ x : S,
      0 < (Kernel.const S (uniformOn (Set.univ : Set S))).meanCoverTime x ∧
        (Kernel.const S (uniformOn (Set.univ : Set S))).meanCoverTime x < ⊤ :=
  let ⟨x⟩ := (inferInstance : Nonempty S)
  ⟨x, const_uniformOn_meanCoverTime_pos x, const_uniformOn_meanCoverTime_lt_top x⟩

end Witnesses

end ProbabilityTheory.Kernel

end
