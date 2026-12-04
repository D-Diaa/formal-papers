module

public import PaperLib.Probability.CoveringHittingTimes.WalkCover
public import Mathlib.NumberTheory.Harmonic.Defs
public import TauCeti.Probability.MarkovChain.Examples.Cycle

/-!
# Hitting, Commute, and Cover Times of the Deterministic Directed Cycle

For a positive integer `n` (`[NeZero n]`), `TauCeti.Probability.cycleKernel n` is the deterministic
shift Markov kernel on `Fin n` advancing `x` to `x + 1` modulo `n`. Unlike the uniform
coupon-collector chain (whose constant off-diagonal hitting times achieve simultaneous equality in
Matthews' lower and upper cover-time bounds), the directed cycle has maximally asymmetric pairwise
hitting times ranging from `1` to `n - 1` and strictly separates both Matthews bounds whenever
`3 ≤ n`.

First, we show that under `markovChainLaw (Measure.dirac x) (cycleKernel n)`, almost every sample
trajectory satisfies `∀ k : ℕ, ω k = x + (k : Fin n)`. Evaluating coordinate hitting and covering
times along this deterministic trajectory yields exact closed-form expectations for all
`(n : ℕ) [NeZero n]` and `x, y : Fin n`:
- `(cycleKernel n).meanHittingTime x y = ((y - x : Fin n).val : ℝ≥0∞)`;
- `(cycleKernel n).commuteTime x y = (n : ℝ≥0∞)` whenever `x ≠ y`;
- `(cycleKernel n).meanReturnTime x = (n : ℝ≥0∞)`;
- `(cycleKernel n).meanCoverTime x = ((n - 1 : ℕ) : ℝ≥0∞)`.

Second, we compute the off-diagonal minimum hitting time (`= 1` for `2 ≤ n`) and global maximum
hitting time (`= ((n - 1 : ℕ) : ℝ≥0∞)`), prove that both Matthews bounds strictly separate from
`(cycleKernel n).meanCoverTime x` if and only if `3 ≤ n`, and evaluate the `n = 3` benchmark
explicitly as `3 / 2 < 2 < 3`.

## Main declarations

- `TauCeti.Probability.cycleKernel_markovChainLaw_ae_eq`: under
  `markovChainLaw (Measure.dirac x) (cycleKernel n)`, almost every path satisfies
  `∀ k : ℕ, ω k = x + (k : Fin n)`.
- `TauCeti.Probability.cycleKernel_meanHittingTime`,
  `TauCeti.Probability.cycleKernel_commuteTime_of_ne`,
  `TauCeti.Probability.cycleKernel_meanReturnTime_cycle_cover`,
  `TauCeti.Probability.cycleKernel_meanCoverTime`: exact hitting, commute, return, and global cover
  times of `cycleKernel n`.
- `TauCeti.Probability.cycleKernel_sInf_meanHittingTime_of_two_le`,
  `TauCeti.Probability.cycleKernel_sSup_meanHittingTime`: exact off-diagonal infimum (`= 1`) and
  global supremum (`= n - 1`) of pairwise mean hitting times of `cycleKernel n`.
- `TauCeti.Probability.cycleKernel_matthews_lower_lt_meanCoverTime`,
  `TauCeti.Probability.cycleKernel_meanCoverTime_lt_matthews_upper`,
  `TauCeti.Probability.cycleKernel_matthews_lower_lt_meanCoverTime_iff`,
  `TauCeti.Probability.cycleKernel_meanCoverTime_lt_matthews_upper_iff`: strict two-sided separation
  of Matthews' bounds on `cycleKernel n` for `3 ≤ n` and sharp `↔ 3 ≤ n` characterizations.
- `TauCeti.Probability.cycleKernel_three_matthews_lower_eq`,
  `TauCeti.Probability.cycleKernel_three_meanCoverTime`,
  `TauCeti.Probability.cycleKernel_three_matthews_upper_eq`,
  `TauCeti.Probability.cycleKernel_three_matthews_lower_lt_meanCoverTime`,
  `TauCeti.Probability.cycleKernel_three_meanCoverTime_lt_matthews_upper`: explicit `n = 3`
  evaluations (`3 / 2`, `2`, `3`) and strict inequalities `3 / 2 < (cycleKernel 3).meanCoverTime x`
  and `(cycleKernel 3).meanCoverTime x < 3`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Fin.NatCast

namespace TauCeti.Probability

/-! ### Modular residue and deterministic path helpers -/

section Helpers

private lemma toENNReal_withTop_coe (k : ℕ) : ENat.toENNReal (k : WithTop ℕ) = (k : ℝ≥0∞) :=
  ENat.toENNReal_coe k

private lemma val_neg_of_ne_zero {n : ℕ} [NeZero n] {z : Fin n} (hz : z ≠ 0) :
    (-z).val = n - z.val := by
  have hz0 : z.val ≠ 0 := fun h ↦ hz (Fin.ext h)
  have hlt : z.val < n := z.isLt
  let w : Fin n := ⟨n - z.val, by omega⟩
  have hadd : z + w = 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_zero]
    change (z.val + (n - z.val)) % n = 0
    rw [Nat.add_sub_of_le hlt.le, Nat.mod_self]
  exact congrArg Fin.val (neg_eq_of_add_eq_zero_right hadd)

private lemma val_neg_one (n : ℕ) [NeZero n] : (-1 : Fin n).val = n - 1 := by
  rcases eq_or_lt_of_le (NeZero.one_le : 1 ≤ n) with h1 | hn2
  · subst h1
    have hlt : (-1 : Fin 1).val < 1 := (-1 : Fin 1).isLt
    omega
  · have hone : (1 : Fin n).val = 1 := by
      change (1 : ℕ) % n = 1
      exact Nat.mod_eq_of_lt hn2
    have hne : (1 : Fin n) ≠ 0 := fun h ↦ by
      have h0 : (1 : Fin n).val = 0 := congrArg Fin.val h
      omega
    rw [val_neg_of_ne_zero hne, hone]

private lemma hittingAfter_coord_eq_of_forall_add {n : ℕ} [NeZero n] {x : Fin n} {ω : ℕ → Fin n}
    (hω : ∀ k : ℕ, ω k = x + (k : Fin n)) (y : Fin n) :
    hittingAfter (fun k (w : ℕ → Fin n) ↦ w k) {y} 0 ω =
      (((y - x : Fin n).val : ℕ) : WithTop ℕ) := by
  set r : ℕ := (y - x : Fin n).val
  refine le_antisymm ?_ ?_
  · have hmem : ω r ∈ ({y} : Set (Fin n)) := by
      rw [Set.mem_singleton_iff, hω r]
      change x + (((y - x : Fin n).val : ℕ) : Fin n) = y
      rw [Fin.cast_val_eq_self, add_sub_cancel]
    simpa only [Nat.cast_withTop] using
      hittingAfter_le_of_mem (u := fun k (w : ℕ → Fin n) ↦ w k) (s := {y}) (n := 0) (i := r)
        (ω := ω) (Nat.zero_le r) hmem
  · by_contra! hlt
    rw [Nat.cast_withTop, hittingAfter_lt_iff] at hlt
    obtain ⟨j, ⟨_, hjr⟩, hjmem⟩ := hlt
    rw [Set.mem_singleton_iff, hω j] at hjmem
    have hj_fin : (j : Fin n) = y - x := by
      rw [← hjmem, add_sub_cancel_left]
    have hj_val : (j : Fin n).val = r := congrArg Fin.val hj_fin
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (hjr.trans (y - x).isLt)] at hj_val
    omega

private lemma coverTime_coord_eq_of_forall_add {n : ℕ} [NeZero n] {x : Fin n} {ω : ℕ → Fin n}
    (hω : ∀ k : ℕ, ω k = x + (k : Fin n)) :
    coverTime (fun k (w : ℕ → Fin n) ↦ w k) ω = ((n - 1 : ℕ) : WithTop ℕ) := by
  refine le_antisymm ?_ ?_
  · rw [Nat.cast_withTop, coverTime_le_coe_iff]
    intro y
    refine ⟨(y - x : Fin n).val, ?_, ?_⟩
    · have hlt : (y - x : Fin n).val < n := (y - x : Fin n).isLt
      omega
    · rw [hω ((y - x : Fin n).val), Fin.cast_val_eq_self, add_sub_cancel]
  · have hle := hittingAfter_singleton_le_coverAfter
      (u := fun k (w : ℕ → Fin n) ↦ w k) (Set.mem_univ (x - 1)) 0 ω
    have hsub : (x - 1) - x = (-1 : Fin n) := by abel
    rw [hittingAfter_coord_eq_of_forall_add hω (x - 1), hsub, val_neg_one n] at hle
    rw [coverTime_def, show (⊥ : ℕ) = 0 from rfl]
    exact hle

private lemma one_lt_harmonic_of_two_le {m : ℕ} (hm : 2 ≤ m) : (1 : ℝ) < (harmonic m : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero =>
    simp only [Nat.add_zero, harmonic_succ, harmonic_zero]
    push_cast
    norm_num
  | succ k ih =>
    rw [show 2 + (k + 1) = (2 + k) + 1 by omega, harmonic_succ]
    push_cast
    have hpos : (0 : ℝ) < ((2 : ℝ) + (k : ℝ) + 1)⁻¹ := by positivity
    linarith [ih (Nat.le_add_right 2 k)]

private lemma harmonic_lt_natCast_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    (harmonic m : ℝ) < (m : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero =>
    simp only [Nat.add_zero, harmonic_succ, harmonic_zero]
    push_cast
    norm_num
  | succ k ih =>
    rw [show 2 + (k + 1) = (2 + k) + 1 by omega, harmonic_succ]
    push_cast
    have hih := ih (Nat.le_add_right 2 k)
    push_cast at hih
    have hinv : ((2 : ℝ) + (k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith

private lemma ennreal_harmonic_two : ENNReal.ofReal (harmonic 2 : ℝ) = 3 / 2 := by
  have h2 : (harmonic 2 : ℝ) = 3 / 2 := by
    simp only [show (2 : ℕ) = 0 + 1 + 1 from rfl, harmonic_succ, harmonic_zero]
    push_cast
    norm_num
  rw [h2, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

end Helpers

/-! ### Exact hitting, commute, return, and cover times of `cycleKernel n` -/

section ExactMoments

/-- Under `markovChainLaw (Measure.dirac x) (cycleKernel n)`, almost every sample path equals the
deterministic modular trajectory `k ↦ x + (k : Fin n)`. -/
theorem cycleKernel_markovChainLaw_ae_eq (n : ℕ) [NeZero n] (x : Fin n) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (cycleKernel n), ∀ k : ℕ, ω k = x + (k : Fin n) := by
  refine ae_all_iff.mpr fun k ↦ HasLaw.ae_eq_of_dirac ⟨(measurable_pi_apply k).aemeasurable, ?_⟩
  rw [Measure.markovChainLaw_map_eval, cycleKernel_pow_comp_dirac]

/-- **Mean hitting time of the directed cycle.** For all states `x, y : Fin n`, the expected hitting
time from `x` to `y` under `cycleKernel n` is the canonical forward residue `(y - x).val`. -/
@[simp, grind =]
theorem cycleKernel_meanHittingTime (n : ℕ) [NeZero n] (x y : Fin n) :
    (cycleKernel n).meanHittingTime x y = ((y - x : Fin n).val : ℝ≥0∞) := by
  rw [Kernel.meanHittingTime_def, Kernel.meanSetHittingTime_def]
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (cycleKernel n),
      ENat.toENNReal (hittingAfter (fun k w ↦ w k) {y} 0 ω) = ((y - x : Fin n).val : ℝ≥0∞) := by
    filter_upwards [cycleKernel_markovChainLaw_ae_eq n x] with ω hω
    rw [hittingAfter_coord_eq_of_forall_add hω y, toENNReal_withTop_coe]
  rw [lintegral_congr_ae hae, MeasureTheory.lintegral_const, measure_univ, mul_one]

/-- **Commute time of the directed cycle.** Between any two distinct states `x ≠ y` in `Fin n`, the
commute time under `cycleKernel n` equals `n`. -/
theorem cycleKernel_commuteTime_of_ne {n : ℕ} [NeZero n] {x y : Fin n} (hxy : x ≠ y) :
    (cycleKernel n).commuteTime x y = (n : ℝ≥0∞) := by
  rw [Kernel.commuteTime_def, cycleKernel_meanHittingTime, cycleKernel_meanHittingTime]
  have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hneg : (x - y : Fin n).val = n - (y - x : Fin n).val := by
    rw [show x - y = -(y - x) by abel, val_neg_of_ne_zero hsub_ne]
  have hlt : (y - x : Fin n).val < n := (y - x : Fin n).isLt
  rw [hneg]
  norm_cast
  omega

/-- **Mean return time of the directed cycle.** Every state `x : Fin n` has mean return time `n`
under `cycleKernel n` (including `n = 1`, where returning takes `1` step). -/
@[simp, grind =]
theorem cycleKernel_meanReturnTime_cycle_cover (n : ℕ) [NeZero n] (x : Fin n) :
    (cycleKernel n).meanReturnTime x = (n : ℝ≥0∞) := by
  rw [Kernel.meanReturnTime_eq_one_add_lintegral_meanHittingTime, cycleKernel_apply,
    lintegral_dirac' _ (measurable_of_countable _), cycleKernel_meanHittingTime]
  have hsub : x - (x + 1) = (-1 : Fin n) := by abel
  have hn : 1 ≤ n := NeZero.one_le
  rw [hsub, val_neg_one n]
  norm_cast
  omega

/-- **Mean global cover time of the directed cycle.** Starting from any state `x : Fin n`, the
expected global cover time under `cycleKernel n` is `n - 1`. -/
@[simp, grind =]
theorem cycleKernel_meanCoverTime (n : ℕ) [NeZero n] (x : Fin n) :
    (cycleKernel n).meanCoverTime x = ((n - 1 : ℕ) : ℝ≥0∞) := by
  rw [Kernel.meanCoverTime_def]
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (cycleKernel n),
      ENat.toENNReal (coverTime (fun k w ↦ w k) ω) = ((n - 1 : ℕ) : ℝ≥0∞) := by
    filter_upwards [cycleKernel_markovChainLaw_ae_eq n x] with ω hω
    rw [coverTime_coord_eq_of_forall_add hω, toENNReal_withTop_coe]
  rw [lintegral_congr_ae hae, MeasureTheory.lintegral_const, measure_univ, mul_one]

end ExactMoments

/-! ### Extremal hitting times and strict separation of Matthews' bounds -/

section MatthewsSeparation

/-- On `Fin n` with `2 ≤ n`, the minimum off-diagonal pairwise mean hitting time of `cycleKernel n`
is `1` (attained by adjacent transitions `x` to `x + 1`). -/
theorem cycleKernel_sInf_meanHittingTime_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    sInf ((fun p : Fin n × Fin n ↦ (cycleKernel n).meanHittingTime p.1 p.2) ''
      {p : Fin n × Fin n |
        p.1 ∈ (Set.univ : Set (Fin n)) ∧ p.2 ∈ (Set.univ : Set (Fin n)) ∧ p.1 ≠ p.2}) = 1 := by
  refine le_antisymm ?_ ?_
  · have hone_val : (1 : Fin n).val = 1 := by
      change (1 : ℕ) % n = 1
      exact Nat.mod_eq_of_lt hn
    have h01 : (0 : Fin n) ≠ (1 : Fin n) := fun h ↦ by
      have hval := congrArg Fin.val h
      rw [Fin.val_zero, hone_val] at hval
      exact zero_ne_one hval
    refine (sInf_le (Set.mem_image_of_mem
      (fun p : Fin n × Fin n ↦ (cycleKernel n).meanHittingTime p.1 p.2)
      (show ((0 : Fin n), (1 : Fin n)) ∈
        {p : Fin n × Fin n |
          p.1 ∈ (Set.univ : Set (Fin n)) ∧ p.2 ∈ (Set.univ : Set (Fin n)) ∧ p.1 ≠ p.2} from
        ⟨Set.mem_univ _, Set.mem_univ _, h01⟩))).trans_eq ?_
    rw [cycleKernel_meanHittingTime, sub_zero, hone_val, Nat.cast_one]
  · refine le_sInf ?_
    rintro _ ⟨⟨x, y⟩, ⟨_, _, hxy⟩, rfl⟩
    exact (cycleKernel n).one_le_meanHittingTime_of_ne hxy

/-- On `Fin n` (`[NeZero n]`), the maximum pairwise mean hitting time of `cycleKernel n` over all
ordered pairs is `n - 1` (attained by backward steps `x` to `x - 1`). -/
theorem cycleKernel_sSup_meanHittingTime (n : ℕ) [NeZero n] :
    sSup ((fun p : Fin n × Fin n ↦ (cycleKernel n).meanHittingTime p.1 p.2) ''
      ((Set.univ : Set (Fin n)) ×ˢ (Set.univ : Set (Fin n)))) =
      ((n - 1 : ℕ) : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨⟨x, y⟩, _, rfl⟩
    dsimp only
    rw [cycleKernel_meanHittingTime, Nat.cast_le]
    have hlt : (y - x : Fin n).val < n := (y - x : Fin n).isLt
    omega
  · refine le_trans ?_ (le_sSup (Set.mem_image_of_mem
      (fun p : Fin n × Fin n ↦ (cycleKernel n).meanHittingTime p.1 p.2)
      (Set.mk_mem_prod (Set.mem_univ (0 : Fin n)) (Set.mem_univ (-1 : Fin n)))))
    rw [cycleKernel_meanHittingTime, sub_zero, val_neg_one n]

/-- **Strict separation of Matthews' lower bound (`3 ≤ n`).** Whenever `3 ≤ n`, Matthews' global
lower bound on `Fin n` is strictly smaller than `(cycleKernel n).meanCoverTime x` for every starting
state `x : Fin n`. -/
theorem cycleKernel_matthews_lower_lt_meanCoverTime {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : Fin n) :
    sInf ((fun p : Fin n × Fin n ↦ (cycleKernel n).meanHittingTime p.1 p.2) ''
        {p : Fin n × Fin n |
          p.1 ∈ (Set.univ : Set (Fin n)) ∧ p.2 ∈ (Set.univ : Set (Fin n)) ∧ p.1 ≠ p.2}) *
      ENNReal.ofReal (harmonic (Nat.card (Fin n) - 1) : ℝ) <
    (cycleKernel n).meanCoverTime x := by
  rw [cycleKernel_sInf_meanHittingTime_of_two_le (by omega), one_mul, Nat.card_fin,
    cycleKernel_meanCoverTime, ← ENNReal.ofReal_natCast (n - 1)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast (show 0 < n - 1 by omega))).mpr
    (harmonic_lt_natCast_of_two_le (by omega))

/-- **Strict separation of Matthews' upper bound (`3 ≤ n`).** Whenever `3 ≤ n`, the mean cover time
`(cycleKernel n).meanCoverTime x` is strictly smaller than Matthews' global upper bound on `Fin n`
for every starting state `x : Fin n`. -/
theorem cycleKernel_meanCoverTime_lt_matthews_upper {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : Fin n) :
    (cycleKernel n).meanCoverTime x <
      sSup ((fun p : Fin n × Fin n ↦ (cycleKernel n).meanHittingTime p.1 p.2) ''
        ((Set.univ : Set (Fin n)) ×ˢ (Set.univ : Set (Fin n)))) *
        ENNReal.ofReal (harmonic (Nat.card (Fin n) - 1) : ℝ) := by
  rw [cycleKernel_meanCoverTime, cycleKernel_sSup_meanHittingTime, Nat.card_fin]
  have hne0 : ((n - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htop : ((n - 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (n - 1)
  have hgt1 : (1 : ℝ) < (harmonic (n - 1) : ℝ) := one_lt_harmonic_of_two_le (by omega)
  have h1lt : (1 : ℝ≥0∞) < ENNReal.ofReal (harmonic (n - 1) : ℝ) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hgt1)).mpr hgt1
  have hmul := ENNReal.mul_lt_mul_left hne0 htop h1lt
  rwa [one_mul, mul_comm] at hmul

/-- **Sharp threshold for Matthews' lower-bound strictness on `cycleKernel n`.** Matthews' global
lower bound is strictly below `(cycleKernel n).meanCoverTime x` if and only if `3 ≤ n`. -/
theorem cycleKernel_matthews_lower_lt_meanCoverTime_iff (n : ℕ) [NeZero n] (x : Fin n) :
    sInf ((fun p : Fin n × Fin n ↦ (cycleKernel n).meanHittingTime p.1 p.2) ''
        {p : Fin n × Fin n |
          p.1 ∈ (Set.univ : Set (Fin n)) ∧ p.2 ∈ (Set.univ : Set (Fin n)) ∧ p.1 ≠ p.2}) *
      ENNReal.ofReal (harmonic (Nat.card (Fin n) - 1) : ℝ) <
    (cycleKernel n).meanCoverTime x ↔ 3 ≤ n := by
  refine ⟨fun hlt ↦ ?_, fun hn ↦ cycleKernel_matthews_lower_lt_meanCoverTime hn x⟩
  by_contra hn
  have h12 : n = 1 ∨ n = 2 := by
    have hpos : 1 ≤ n := NeZero.one_le
    omega
  rcases h12 with rfl | rfl
  · simp [harmonic_zero] at hlt
  · rw [cycleKernel_sInf_meanHittingTime_of_two_le le_rfl, Nat.card_fin,
      cycleKernel_meanCoverTime] at hlt
    simp [harmonic_succ, harmonic_zero] at hlt

/-- **Sharp threshold for Matthews' upper-bound strictness on `cycleKernel n`.** The mean cover time
`(cycleKernel n).meanCoverTime x` is strictly below Matthews' global upper bound if and only if
`3 ≤ n`. -/
theorem cycleKernel_meanCoverTime_lt_matthews_upper_iff (n : ℕ) [NeZero n] (x : Fin n) :
    (cycleKernel n).meanCoverTime x <
      sSup ((fun p : Fin n × Fin n ↦ (cycleKernel n).meanHittingTime p.1 p.2) ''
        ((Set.univ : Set (Fin n)) ×ˢ (Set.univ : Set (Fin n)))) *
        ENNReal.ofReal (harmonic (Nat.card (Fin n) - 1) : ℝ) ↔ 3 ≤ n := by
  refine ⟨fun hlt ↦ ?_, fun hn ↦ cycleKernel_meanCoverTime_lt_matthews_upper hn x⟩
  by_contra hn
  have h12 : n = 1 ∨ n = 2 := by
    have hpos : 1 ≤ n := NeZero.one_le
    omega
  rcases h12 with rfl | rfl
  · simp [harmonic_zero] at hlt
  · rw [cycleKernel_sSup_meanHittingTime, Nat.card_fin, cycleKernel_meanCoverTime] at hlt
    simp [harmonic_succ, harmonic_zero] at hlt

/-! ### Explicit evaluation and strict separation on the `3`-cycle (`n = 3`) -/

/-- On the directed `3`-cycle `Fin 3`, Matthews' off-diagonal lower bound evaluates to `3 / 2`. -/
theorem cycleKernel_three_matthews_lower_eq :
    sInf ((fun p : Fin 3 × Fin 3 ↦ (cycleKernel 3).meanHittingTime p.1 p.2) ''
        {p : Fin 3 × Fin 3 |
          p.1 ∈ (Set.univ : Set (Fin 3)) ∧ p.2 ∈ (Set.univ : Set (Fin 3)) ∧ p.1 ≠ p.2}) *
      ENNReal.ofReal (harmonic (Nat.card (Fin 3) - 1) : ℝ) = 3 / 2 := by
  rw [cycleKernel_sInf_meanHittingTime_of_two_le (by omega), one_mul, Nat.card_fin]
  exact ennreal_harmonic_two

/-- On the directed `3`-cycle `Fin 3`, the mean global cover time from every state `x : Fin 3`
equals `2`. -/
theorem cycleKernel_three_meanCoverTime (x : Fin 3) :
    (cycleKernel 3).meanCoverTime x = 2 := by
  rw [cycleKernel_meanCoverTime]
  norm_num

/-- On the directed `3`-cycle `Fin 3`, Matthews' global upper bound evaluates to `3`. -/
theorem cycleKernel_three_matthews_upper_eq :
    sSup ((fun p : Fin 3 × Fin 3 ↦ (cycleKernel 3).meanHittingTime p.1 p.2) ''
        ((Set.univ : Set (Fin 3)) ×ˢ (Set.univ : Set (Fin 3)))) *
      ENNReal.ofReal (harmonic (Nat.card (Fin 3) - 1) : ℝ) = 3 := by
  rw [cycleKernel_sSup_meanHittingTime, Nat.card_fin]
  change (2 : ℝ≥0∞) * ENNReal.ofReal (harmonic 2 : ℝ) = 3
  rw [ennreal_harmonic_two, mul_comm]
  exact ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- On the directed `3`-cycle `Fin 3`, Matthews' lower bound (`= 3 / 2`) is strictly smaller than
the mean global cover time `(cycleKernel 3).meanCoverTime x` (`= 2`). -/
theorem cycleKernel_three_matthews_lower_lt_meanCoverTime (x : Fin 3) :
    sInf ((fun p : Fin 3 × Fin 3 ↦ (cycleKernel 3).meanHittingTime p.1 p.2) ''
        {p : Fin 3 × Fin 3 |
          p.1 ∈ (Set.univ : Set (Fin 3)) ∧ p.2 ∈ (Set.univ : Set (Fin 3)) ∧ p.1 ≠ p.2}) *
      ENNReal.ofReal (harmonic (Nat.card (Fin 3) - 1) : ℝ) <
    (cycleKernel 3).meanCoverTime x :=
  cycleKernel_matthews_lower_lt_meanCoverTime le_rfl x

/-- On the directed `3`-cycle `Fin 3`, the mean global cover time `(cycleKernel 3).meanCoverTime x`
(`= 2`) is strictly smaller than Matthews' upper bound (`= 3`). -/
theorem cycleKernel_three_meanCoverTime_lt_matthews_upper (x : Fin 3) :
    (cycleKernel 3).meanCoverTime x <
      sSup ((fun p : Fin 3 × Fin 3 ↦ (cycleKernel 3).meanHittingTime p.1 p.2) ''
        ((Set.univ : Set (Fin 3)) ×ˢ (Set.univ : Set (Fin 3)))) *
        ENNReal.ofReal (harmonic (Nat.card (Fin 3) - 1) : ℝ) :=
  cycleKernel_meanCoverTime_lt_matthews_upper le_rfl x

end MatthewsSeparation

end TauCeti.Probability

end
