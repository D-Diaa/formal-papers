module

public import PaperLib.Probability.Control.FiniteHorizonMDP.Basic

import Mathlib.Tactic.Linarith
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Horizon MDPs: Hitting Times, Hitting Probabilities, and Masked Coupling

Trajectory hitting times, backward hitting-probability dynamic programming, trajectory-law
equivalence for hitting probabilities, and the hitting-time coupling inequality for masked
finite-horizon Markov decision processes.

## Main declarations

- `PaperLib.ProbabilityTheory.FiniteHorizonMDP.firstHitIdx`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.stoppedRewardSum`: first hitting index of a target
  set `T : Set (S × A)` along a finite trajectory `ω : Fin k → S × A` and pre-hit stopped reward
  sum.
- `PaperLib.ProbabilityTheory.FiniteHorizonMDP.hitProbRem`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.hitProb`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.hitProbLaw`: backward dynamic programming for the
  probability of visiting `T` during the remaining horizon, and equivalence with the
  trajectory-law hitting probability (`hitProbRem_eq_sum_trajPMF`, `hitProb_eq_sum_trajPMF`,
  `hitProbLaw_one_eq_sum_episodeTrajPMF`).
- `PaperLib.ProbabilityTheory.FiniteHorizonMDP.maskedMDP_diffRem_le_mul_hitProbRem`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.maskedMDP_diff_le_horizon_mul_hitProb`,
  `PaperLib.ProbabilityTheory.FiniteHorizonMDP.maskedMDP_diffLaw_le_horizon_mul_hitProbLaw`:
  hitting-time coupling bound for two masks agreeing outside `T` on `[0, 1]`-bounded MDPs.

## References

- R. Bellman, *A Markovian Decision Process*, Indiana Univ. Math. J. 6 (1957), no. 4, 679–684,
  doi:10.1512/iumj.1957.6.56038.
- L. S. Shapley, *Stochastic Games*, Proc. Natl. Acad. Sci. USA 39 (1953), no. 10, 1095–1100,
  doi:10.1073/pnas.39.10.1953.
- M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley
  (1994), doi:10.1002/9780470316887.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace PaperLib.ProbabilityTheory

namespace FiniteHorizonMDP

section FirstHittingTime

/-- First index in `ω : Fin k → S × A` at which `(ω i) ∈ T`, or `k` if `ω` never enters `T`. -/
def firstHitIdx {S A : Type*} (T : Set (S × A)) : ∀ {k : ℕ}, (Fin k → S × A) → ℕ
  | 0, _ => 0
  | _ + 1, ω => by
      classical
      exact if ω 0 ∈ T then 0 else firstHitIdx T (Fin.tail ω) + 1

/-- The first hitting index of a length-`0` trajectory is `0`. -/
@[simp, grind =]
lemma firstHitIdx_zero {S A : Type*} (T : Set (S × A)) (ω : Fin 0 → S × A) :
    firstHitIdx T ω = 0 := by rfl

/-- Recurrence for `firstHitIdx` on a cons trajectory `Fin.cons sa ω'`. -/
@[simp, grind =]
lemma firstHitIdx_cons {S A : Type*} (T : Set (S × A)) {k : ℕ} (sa : S × A)
    (ω' : Fin k → S × A) :
    firstHitIdx T (Fin.cons sa ω') = by
      classical
      exact if sa ∈ T then 0 else firstHitIdx T ω' + 1 := by
  classical
  let ω : Fin (k + 1) → S × A := Fin.cons sa ω'
  change (if ω 0 ∈ T then 0 else firstHitIdx T (Fin.tail ω) + 1) = _
  have h0 : ω 0 = sa := Fin.cons_zero (α := fun _ ↦ S × A) sa ω'
  have htail : Fin.tail ω = ω' := Fin.tail_cons (α := fun _ ↦ S × A) sa ω'
  rw [htail]
  by_cases hsa : sa ∈ T
  · have h0' : ω 0 ∈ T := h0 ▸ hsa
    simp [h0', hsa]
  · have h0' : ω 0 ∉ T := h0 ▸ hsa
    simp [h0', hsa]

/-- The first hitting index never exceeds the trajectory length `k`. -/
lemma firstHitIdx_le {S A : Type*} (T : Set (S × A)) :
    ∀ {k : ℕ} (ω : Fin k → S × A), firstHitIdx T ω ≤ k
  | 0, _ => le_rfl
  | k + 1, ω => by
      classical
      change (if ω 0 ∈ T then 0 else firstHitIdx T (Fin.tail ω) + 1) ≤ k + 1
      split_ifs
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (firstHitIdx_le T (Fin.tail ω))

/-- `firstHitIdx T ω < k` holds iff `ω` hits `T` at some step `i : Fin k`. -/
lemma firstHitIdx_lt_iff_exists {S A : Type*} (T : Set (S × A)) :
    ∀ {k : ℕ} (ω : Fin k → S × A), firstHitIdx T ω < k ↔ ∃ i : Fin k, ω i ∈ T
  | 0, ω => by simp
  | k + 1, ω => by
      classical
      change (if ω 0 ∈ T then 0 else firstHitIdx T (Fin.tail ω) + 1) < k + 1 ↔
        ∃ i : Fin (k + 1), ω i ∈ T
      rw [Fin.exists_fin_succ]
      by_cases h0 : ω 0 ∈ T
      · simp [h0]
      · simpa [h0, Fin.tail] using firstHitIdx_lt_iff_exists T (Fin.tail ω)

/-- `firstHitIdx T ω = k` holds iff `ω` never visits `T`. -/
lemma firstHitIdx_eq_iff_not_exists {S A : Type*} (T : Set (S × A)) {k : ℕ}
    (ω : Fin k → S × A) :
    firstHitIdx T ω = k ↔ ∀ i : Fin k, ω i ∉ T := by
  have hle := firstHitIdx_le T ω
  have hlt := firstHitIdx_lt_iff_exists T ω
  constructor
  · intro heq i hi
    have : firstHitIdx T ω < k := hlt.mpr ⟨i, hi⟩
    omega
  · intro hne
    by_contra hne'
    have hlt' : firstHitIdx T ω < k := lt_of_le_of_ne hle hne'
    obtain ⟨i, hi⟩ := hlt.mp hlt'
    exact hne i hi

/-- Index `i` precedes `firstHitIdx T ω` iff no step `j ≤ i` visits `T`. -/
lemma lt_firstHitIdx_iff {S A : Type*} (T : Set (S × A)) :
    ∀ {k : ℕ} (ω : Fin k → S × A) (i : Fin k),
      (i : ℕ) < firstHitIdx T ω ↔ ∀ j : Fin k, j ≤ i → ω j ∉ T
  | 0, _, i => Fin.elim0 i
  | k + 1, ω, i => by
      classical
      change (i : ℕ) < (if ω 0 ∈ T then 0 else firstHitIdx T (Fin.tail ω) + 1) ↔
        ∀ j : Fin (k + 1), j ≤ i → ω j ∉ T
      refine Fin.cases ?_ ?_ i
      · by_cases h0 : ω 0 ∈ T
        · simp only [h0, ite_true, Fin.val_zero, lt_self_iff_false, false_iff]
          intro h
          exact h 0 le_rfl h0
        · simp only [h0, ite_false, Fin.val_zero, Nat.zero_lt_succ, true_iff]
          intro j hj
          have hj0 : j = 0 := Fin.le_zero_iff.mp hj
          subst hj0
          exact h0
      · intro i'
        by_cases h0 : ω 0 ∈ T
        · simp only [h0, ite_true, Fin.val_succ, Nat.not_lt_zero, false_iff]
          intro h
          exact h 0 (Fin.zero_le _) h0
        · simp only [h0, ite_false, Fin.val_succ, Nat.add_lt_add_iff_right]
          rw [lt_firstHitIdx_iff T (Fin.tail ω) i', Fin.forall_fin_succ]
          constructor
          · intro h
            refine ⟨fun _ ↦ h0, fun j' hj' ↦ h j' (Fin.succ_le_succ_iff.mp hj')⟩
          · intro h j' hj'
            exact h.2 j' (Fin.succ_le_succ_iff.mpr hj')

/-- Sum of rewards collected strictly before the first hitting time of `T`. -/
def stoppedRewardSum {S A : Type*} (M : FiniteHorizonMDP S A) (T : Set (S × A)) {k : ℕ}
    (ω : Fin k → S × A) : ℝ :=
  ∑ i : Fin k, if (i : ℕ) < firstHitIdx T ω then M.reward (ω i).1 (ω i).2 else 0

/-- Stopped reward sum on a length-`0` trajectory vanishes. -/
@[simp, grind =]
lemma stoppedRewardSum_zero {S A : Type*} (M : FiniteHorizonMDP S A) (T : Set (S × A))
    (ω : Fin 0 → S × A) :
    M.stoppedRewardSum T ω = 0 := by
  simp [stoppedRewardSum]

/-- Stopped reward sum vanishes immediately if the first pair lies in `T`. -/
@[simp]
lemma stoppedRewardSum_cons_of_mem {S A : Type*} (M : FiniteHorizonMDP S A) (T : Set (S × A))
    {k : ℕ} {sa : S × A} (ω' : Fin k → S × A) (hsa : sa ∈ T) :
    M.stoppedRewardSum T (Fin.cons sa ω') = 0 := by
  classical
  simp [stoppedRewardSum, firstHitIdx_cons, hsa]

/-- Stopped reward sum decomposes over a non-hitting first step `sa ∉ T`. -/
@[simp]
lemma stoppedRewardSum_cons_of_notMem {S A : Type*} (M : FiniteHorizonMDP S A)
    (T : Set (S × A)) {k : ℕ} {sa : S × A} (ω' : Fin k → S × A) (hsa : sa ∉ T) :
    M.stoppedRewardSum T (Fin.cons sa ω') = M.reward sa.1 sa.2 + M.stoppedRewardSum T ω' := by
  classical
  simp only [stoppedRewardSum, firstHitIdx_cons, hsa, ite_false]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.zero_lt_succ, ite_true, Fin.cons_zero,
    Fin.val_succ, Nat.add_lt_add_iff_right, Fin.cons_succ]

/-- Stopped reward sum is nonnegative when rewards are nonnegative. -/
lemma stoppedRewardSum_nonneg {S A : Type*} (M : FiniteHorizonMDP S A) (T : Set (S × A))
    (hr0 : ∀ s a, 0 ≤ M.reward s a) {k : ℕ} (ω : Fin k → S × A) :
    0 ≤ M.stoppedRewardSum T ω := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact hr0 _ _
  · exact le_rfl

/-- Stopped reward sum is bounded by total trajectory reward when rewards are nonnegative. -/
lemma stoppedRewardSum_le_total {S A : Type*} (M : FiniteHorizonMDP S A) (T : Set (S × A))
    (hr0 : ∀ s a, 0 ≤ M.reward s a) {k : ℕ} (ω : Fin k → S × A) :
    M.stoppedRewardSum T ω ≤ ∑ i : Fin k, M.reward (ω i).1 (ω i).2 := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hr0 _ _

/-- Stopped reward sum over `k` steps is at most `k` when rewards are at most `1`. -/
lemma stoppedRewardSum_le_len {S A : Type*} (M : FiniteHorizonMDP S A) (T : Set (S × A))
    (hr1 : ∀ s a, M.reward s a ≤ 1) {k : ℕ} (ω : Fin k → S × A) :
    M.stoppedRewardSum T ω ≤ k := by
  calc
    M.stoppedRewardSum T ω ≤ ∑ _i : Fin k, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs
      · exact hr1 _ _
      · exact zero_le_one
    _ = k := by simp

end FirstHittingTime

section HittingProbability

variable {S A : Type*} [Fintype S] [Fintype A] (M : FiniteHorizonMDP S A)

/-- Remaining-steps probability of hitting `T` from state `s` under randomized Markov policy `π`. -/
def hitProbRem (T : Set (S × A)) (π : ℕ → S → PMF A) : ℕ → S → ℝ
  | 0, _ => 0
  | k + 1, s => by
      classical
      exact ∑ a : A, (π (M.horizon - k) s a).toReal *
        if (s, a) ∈ T then 1 else
          ∑ s' : S, (M.transition s a s').toReal * hitProbRem T π k s'

/-- Definitional recursion for `hitProbRem`. -/
lemma hitProbRem_def (T : Set (S × A)) (π : ℕ → S → PMF A) (k : ℕ) (s : S) :
    M.hitProbRem T π k s = match k with
      | 0 => 0
      | m + 1 => by
          classical
          exact ∑ a : A, (π (M.horizon - m) s a).toReal *
            if (s, a) ∈ T then 1 else
              ∑ s' : S, (M.transition s a s').toReal * M.hitProbRem T π m s' := by
  cases k <;> rfl

/-- Zero remaining steps yield zero hitting probability. -/
@[simp, grind =]
lemma hitProbRem_zero (T : Set (S × A)) (π : ℕ → S → PMF A) (s : S) :
    M.hitProbRem T π 0 s = 0 := by rfl

/-- Successor step of `hitProbRem`. -/
@[simp, grind =]
lemma hitProbRem_succ (T : Set (S × A)) (π : ℕ → S → PMF A) (k : ℕ) (s : S) :
    M.hitProbRem T π (k + 1) s = by
      classical
      exact ∑ a : A, (π (M.horizon - k) s a).toReal *
        if (s, a) ∈ T then 1 else
          ∑ s' : S, (M.transition s a s').toReal * M.hitProbRem T π k s' := by rfl

/-- Nonnegativity of `hitProbRem`. -/
lemma hitProbRem_nonneg (T : Set (S × A)) (π : ℕ → S → PMF A) (k : ℕ) (s : S) :
    0 ≤ M.hitProbRem T π k s := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      rw [hitProbRem_succ]
      refine Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
      split_ifs
      · exact zero_le_one
      · exact Finset.sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg (ih s')

/-- Upper bound `hitProbRem ≤ 1`. -/
lemma hitProbRem_le_one (T : Set (S × A)) (π : ℕ → S → PMF A) (k : ℕ) (s : S) :
    M.hitProbRem T π k s ≤ 1 := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      rw [hitProbRem_succ]
      refine le_trans (Finset.sum_le_sum
        (g := fun a ↦ (π (M.horizon - k) s a).toReal * 1) fun a _ ↦
        mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg) ?_
      · split_ifs
        · exact le_rfl
        · simpa using PMF.sum_toReal_mul_le (M.transition s a) Finset.univ zero_le_one
            fun s' _ ↦ ih s'
      · simp

/-- Monotonicity of `hitProbRem` under enlarging the target set `T`. -/
lemma hitProbRem_mono {T₁ T₂ : Set (S × A)} (hsub : T₁ ⊆ T₂) (π : ℕ → S → PMF A)
    (k : ℕ) (s : S) :
    M.hitProbRem T₁ π k s ≤ M.hitProbRem T₂ π k s := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      rw [hitProbRem_succ, hitProbRem_succ]
      refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (hsub h1) h2
      · simpa using PMF.sum_toReal_mul_le (M.transition s a) Finset.univ zero_le_one
          fun s' _ ↦ M.hitProbRem_le_one T₁ π k s'
      · exact Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (ih s') ENNReal.toReal_nonneg

/-- Remaining-steps probability of hitting `somePair T` from the cemetery state `none` is `0`. -/
@[simp, grind =]
lemma hitProbRem_maskedMDP_none (T : Set (S × A)) (m : S × A → Bool)
    (π : ℕ → Option S → PMF A) (k : ℕ) :
    (M.maskedMDP m).hitProbRem (somePair T) π k none = 0 := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
      rw [hitProbRem_succ]
      simp [none_mem_somePair, PMF.pure_apply, apply_ite ENNReal.toReal, ih]

/-- Probability `p_T^π(t, s)` of visiting `T` from step `t` through `M.horizon`. -/
def hitProb (T : Set (S × A)) (π : ℕ → S → PMF A) (t : ℕ) (s : S) : ℝ :=
  M.hitProbRem T π (M.horizon + 1 - t) s

/-- Definitional formula for `hitProb`. -/
lemma hitProb_def (T : Set (S × A)) (π : ℕ → S → PMF A) (t : ℕ) (s : S) :
    M.hitProb T π t s = M.hitProbRem T π (M.horizon + 1 - t) s := by rfl

/-- Terminal boundary condition `p_T^π(H + 1, s) = 0`. -/
@[simp, grind =]
lemma hitProb_terminal (T : Set (S × A)) (π : ℕ → S → PMF A) (s : S) :
    M.hitProb T π (M.horizon + 1) s = 0 := by
  simp [hitProb]

/-- One-step recursion for `hitProb` at `t ≤ M.horizon`. -/
lemma hitProb_step (T : Set (S × A)) (π : ℕ → S → PMF A) {t : ℕ} (ht : t ≤ M.horizon) (s : S) :
    M.hitProb T π t s = by
      classical
      exact ∑ a : A, (π t s a).toReal *
        if (s, a) ∈ T then 1 else
          ∑ s' : S, (M.transition s a s').toReal * M.hitProb T π (t + 1) s' := by
  have hk : M.horizon + 1 - t = (M.horizon - t) + 1 := by omega
  have hh : M.horizon - (M.horizon - t) = t := by omega
  have hk' : M.horizon + 1 - (t + 1) = M.horizon - t := by omega
  rw [hitProb, hk, hitProbRem_succ, hh]
  simp [hitProb, hk']

/-- Nonnegativity of `hitProb`. -/
lemma hitProb_nonneg (T : Set (S × A)) (π : ℕ → S → PMF A) (t : ℕ) (s : S) :
    0 ≤ M.hitProb T π t s :=
  M.hitProbRem_nonneg T π _ s

/-- Upper bound `hitProb ≤ 1`. -/
lemma hitProb_le_one (T : Set (S × A)) (π : ℕ → S → PMF A) (t : ℕ) (s : S) :
    M.hitProb T π t s ≤ 1 :=
  M.hitProbRem_le_one T π _ s

/-- Monotonicity of `hitProb` under enlarging the target set `T`. -/
lemma hitProb_mono {T₁ T₂ : Set (S × A)} (hsub : T₁ ⊆ T₂) (π : ℕ → S → PMF A)
    (t : ℕ) (s : S) :
    M.hitProb T₁ π t s ≤ M.hitProb T₂ π t s :=
  M.hitProbRem_mono hsub π _ s

/-- Hitting probability of `somePair T` starting from cemetery state `none` is always `0`. -/
@[simp, grind =]
lemma hitProb_maskedMDP_none (T : Set (S × A)) (m : S × A → Bool)
    (π : ℕ → Option S → PMF A) (t : ℕ) :
    (M.maskedMDP m).hitProb (somePair T) π t none = 0 := by
  simp [hitProb]

/-- Initial-distribution hitting probability `p_T^π(t, ρ) = ∑ s, ρ(s) p_T^π(t, s)`. -/
def hitProbLaw (T : Set (S × A)) (π : ℕ → S → PMF A) (t : ℕ) (ρ : PMF S) : ℝ :=
  ∑ s : S, (ρ s).toReal * M.hitProb T π t s

/-- Definitional formula for `hitProbLaw`. -/
lemma hitProbLaw_def (T : Set (S × A)) (π : ℕ → S → PMF A) (t : ℕ) (ρ : PMF S) :
    M.hitProbLaw T π t ρ = ∑ s : S, (ρ s).toReal * M.hitProb T π t s := by rfl

/-- `hitProbLaw` evaluated on a Dirac initial state `PMF.pure s`. -/
@[simp, grind =]
lemma hitProbLaw_pure (T : Set (S × A)) (π : ℕ → S → PMF A) (t : ℕ) (s : S) :
    M.hitProbLaw T π t (PMF.pure s) = M.hitProb T π t s := by
  classical
  simp [hitProbLaw, PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Nonnegativity of `hitProbLaw`. -/
lemma hitProbLaw_nonneg (T : Set (S × A)) (π : ℕ → S → PMF A) (t : ℕ) (ρ : PMF S) :
    0 ≤ M.hitProbLaw T π t ρ :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg (M.hitProb_nonneg T π t s)

/-- Upper bound `hitProbLaw ≤ 1`. -/
lemma hitProbLaw_le_one (T : Set (S × A)) (π : ℕ → S → PMF A) (t : ℕ) (ρ : PMF S) :
    M.hitProbLaw T π t ρ ≤ 1 := by
  simpa [hitProbLaw] using
    PMF.sum_toReal_mul_le ρ Finset.univ zero_le_one fun s _ ↦ M.hitProb_le_one T π t s

/-- Monotonicity of `hitProbLaw` under enlarging the target set `T`. -/
lemma hitProbLaw_mono {T₁ T₂ : Set (S × A)} (hsub : T₁ ⊆ T₂) (π : ℕ → S → PMF A)
    (t : ℕ) (ρ : PMF S) :
    M.hitProbLaw T₁ π t ρ ≤ M.hitProbLaw T₂ π t ρ :=
  Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (M.hitProb_mono hsub π t s) ENNReal.toReal_nonneg

/-- **Trajectory equivalence for `hitProbRem`**: for `k ≤ M.horizon + 1`, the backward recursion
`M.hitProbRem T π k s` equals the `trajPMF` probability of visiting `T` at least once. -/
theorem hitProbRem_eq_sum_trajPMF (T : Set (S × A)) (π : ℕ → S → PMF A) :
    ∀ (k : ℕ), k ≤ M.horizon + 1 → ∀ (s : S),
      M.hitProbRem T π k s =
        ∑ ω : Fin k → S × A, (M.trajPMF π (M.horizon + 1 - k) k s ω).toReal *
          ({ω : Fin k → S × A | ∃ i : Fin k, ω i ∈ T}).indicator (fun _ ↦ (1 : ℝ)) ω := by
  intro k
  induction k with
  | zero =>
      intro _ s
      simp
  | succ k ih =>
      intro hk s
      have hk' : k ≤ M.horizon + 1 := Nat.le_of_succ_le hk
      have hidx : M.horizon + 1 - (k + 1) = M.horizon - k := by omega
      have hnext : M.horizon - k + 1 = M.horizon + 1 - k := by omega
      rw [hitProbRem_succ, hidx, sum_trajPMF_succ_apply, hnext]
      refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
      by_cases hsa : (s, a) ∈ T
      · classical
        simp only [hsa, ite_true]
        have hind (ω' : Fin k → S × A) :
            ({ω : Fin (k + 1) → S × A | ∃ i : Fin (k + 1), ω i ∈ T}).indicator
              (fun _ ↦ (1 : ℝ)) (Fin.cons (s, a) ω') = 1 := by
          rw [Set.indicator_of_mem]
          exact ⟨0, by simpa [Fin.cons_zero] using hsa⟩
        simp_rw [hind, mul_one, PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one]
      · classical
        simp only [hsa, ite_false]
        refine Finset.sum_congr rfl fun s' _ ↦ congrArg _ ?_
        have hind (ω' : Fin k → S × A) :
            ({ω : Fin (k + 1) → S × A | ∃ i : Fin (k + 1), ω i ∈ T}).indicator
              (fun _ ↦ (1 : ℝ)) (Fin.cons (s, a) ω') =
            ({ω' : Fin k → S × A | ∃ i : Fin k, ω' i ∈ T}).indicator
              (fun _ ↦ (1 : ℝ)) ω' := by
          have hmem : (∃ i : Fin (k + 1),
              (Fin.cons (α := fun _ ↦ S × A) (s, a) ω' i) ∈ T) ↔
              ∃ j : Fin k, ω' j ∈ T := by
            rw [Fin.exists_fin_succ]
            simp [Fin.cons_zero, Fin.cons_succ, hsa]
          by_cases h : ∃ j : Fin k, ω' j ∈ T
          · rw [Set.indicator_of_mem (by simpa [Set.mem_ofPred_eq] using hmem.mpr h),
              Set.indicator_of_mem (by simpa [Set.mem_ofPred_eq] using h)]
          · rw [Set.indicator_of_notMem (by simpa [Set.mem_ofPred_eq] using mt hmem.mp h),
              Set.indicator_of_notMem (by simpa [Set.mem_ofPred_eq] using h)]
        simp_rw [hind]
        exact ih hk' s'

/-- **Trajectory equivalence for `hitProb`**: for `1 ≤ t`, `M.hitProb T π t s` equals the
`trajPMF` probability of visiting `T` during the remaining horizon. -/
theorem hitProb_eq_sum_trajPMF (T : Set (S × A)) (π : ℕ → S → PMF A) (t : ℕ) (s : S)
    (ht : 1 ≤ t) :
    M.hitProb T π t s =
      ∑ ω : Fin (M.horizon + 1 - t) → S × A,
        (M.trajPMF π t (M.horizon + 1 - t) s ω).toReal *
          ({ω : Fin (M.horizon + 1 - t) → S × A | ∃ i, ω i ∈ T}).indicator
            (fun _ ↦ (1 : ℝ)) ω := by
  by_cases hle : t ≤ M.horizon + 1
  · have hsub : M.horizon + 1 - (M.horizon + 1 - t) = t := by omega
    rw [hitProb_def]
    simpa [hsub] using M.hitProbRem_eq_sum_trajPMF T π (M.horizon + 1 - t) (by omega) s
  · have h0 : M.horizon + 1 - t = 0 := by omega
    simp [hitProb_def, h0]

/-- **Episode trajectory equivalence for `hitProbLaw`**: `M.hitProbLaw T π 1 ρ` equals the
`episodeTrajPMF` probability of visiting `T`. -/
theorem hitProbLaw_one_eq_sum_episodeTrajPMF (T : Set (S × A)) (ρ : PMF S)
    (π : ℕ → S → PMF A) :
    M.hitProbLaw T π 1 ρ =
      ∑ ω : Fin M.horizon → S × A, (M.episodeTrajPMF ρ π ω).toReal *
        ({ω : Fin M.horizon → S × A | ∃ i : Fin M.horizon, ω i ∈ T}).indicator
          (fun _ ↦ (1 : ℝ)) ω := by
  classical
  have hbind (ω : Fin M.horizon → S × A) :
      (M.episodeTrajPMF ρ π ω).toReal =
        ∑ s : S, (ρ s).toReal * (M.trajPMF π 1 M.horizon s ω).toReal := by
    rw [episodeTrajPMF_def, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum
        (fun s _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun s _ ↦ by rw [ENNReal.toReal_mul]
  calc
    M.hitProbLaw T π 1 ρ
      = ∑ s : S, (ρ s).toReal *
          ∑ ω : Fin M.horizon → S × A, (M.trajPMF π 1 M.horizon s ω).toReal *
            ({ω : Fin M.horizon → S × A | ∃ i : Fin M.horizon, ω i ∈ T}).indicator
              (fun _ ↦ (1 : ℝ)) ω := by
          refine Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
          simpa using M.hitProb_eq_sum_trajPMF T π 1 s (by omega)
    _ = ∑ s : S, ∑ ω : Fin M.horizon → S × A,
          ((ρ s).toReal * (M.trajPMF π 1 M.horizon s ω).toReal) *
            ({ω : Fin M.horizon → S × A | ∃ i : Fin M.horizon, ω i ∈ T}).indicator
              (fun _ ↦ (1 : ℝ)) ω := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp_rw [Finset.mul_sum, mul_assoc]
    _ = ∑ ω : Fin M.horizon → S × A, ∑ s : S,
          ((ρ s).toReal * (M.trajPMF π 1 M.horizon s ω).toReal) *
            ({ω : Fin M.horizon → S × A | ∃ i : Fin M.horizon, ω i ∈ T}).indicator
              (fun _ ↦ (1 : ℝ)) ω :=
          Finset.sum_comm
    _ = ∑ ω : Fin M.horizon → S × A,
          (∑ s : S, (ρ s).toReal * (M.trajPMF π 1 M.horizon s ω).toReal) *
            ({ω : Fin M.horizon → S × A | ∃ i : Fin M.horizon, ω i ∈ T}).indicator
              (fun _ ↦ (1 : ℝ)) ω := by
          refine Finset.sum_congr rfl fun ω _ ↦ by rw [← Finset.sum_mul]
    _ = _ := by
          refine Finset.sum_congr rfl fun ω _ ↦ by rw [hbind ω]

end HittingProbability

section MaskedCoupling

variable {S A : Type*} [Fintype S] [Fintype A] (M : FiniteHorizonMDP S A)

/-- **Remaining-steps hitting-time coupling**: if two masks `m₁, m₂` agree outside `T` and
rewards satisfy `0 ≤ M.reward ≤ 1`, then the `k`-step value difference under any policy `π` is at
most `k` times the probability of hitting `somePair T` under `m₁`. -/
theorem maskedMDP_diffRem_le_mul_hitProbRem (T : Set (S × A)) (m₁ m₂ : S × A → Bool)
    (hagree : ∀ s a, (s, a) ∉ T → m₁ (s, a) = m₂ (s, a))
    (hr0 : ∀ s a, 0 ≤ M.reward s a) (hr1 : ∀ s a, M.reward s a ≤ 1)
    (π : ℕ → Option S → PMF A) (k : ℕ) (os : Option S) :
    |(M.maskedMDP m₁).randPolicyValueRem π k os -
        (M.maskedMDP m₂).randPolicyValueRem π k os| ≤
      (k : ℝ) * (M.maskedMDP m₁).hitProbRem (somePair T) π k os := by
  classical
  induction k generalizing os with
  | zero => simp
  | succ k ih =>
      cases os with
      | none => simp
      | some s =>
          rw [randPolicyValueRem_succ, randPolicyValueRem_succ, hitProbRem_succ]
          simp only [maskedMDP_horizon, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases hsa : (s, a) ∈ T
          · have hpair : (some s, a) ∈ somePair T := (some_mem_somePair T s a).mpr hsa
            simp only [hpair, ite_true, mul_one]
            have hbound : ∀ m : S × A → Bool,
                0 ≤ (M.maskedMDP m).reward (some s) a +
                  ∑ os' : Option S, ((M.maskedMDP m).transition (some s) a os').toReal *
                    (M.maskedMDP m).randPolicyValueRem π k os' ∧
                (M.maskedMDP m).reward (some s) a +
                  ∑ os' : Option S, ((M.maskedMDP m).transition (some s) a os').toReal *
                    (M.maskedMDP m).randPolicyValueRem π k os' ≤ ((k + 1 : ℕ) : ℝ) := by
              intro m
              constructor
              · refine add_nonneg ?_ (Finset.sum_nonneg fun os' _ ↦ mul_nonneg
                    ENNReal.toReal_nonneg (M.randPolicyValueRem_maskedMDP_nonneg m π hr0 k os'))
                rw [maskedMDP_reward_some]
                split_ifs
                · exact hr0 s a
                · exact le_rfl
              · have hrew : (M.maskedMDP m).reward (some s) a ≤ 1 := by
                  rw [maskedMDP_reward_some]
                  split_ifs
                  · exact hr1 s a
                  · exact zero_le_one
                have hcont : ∑ os' : Option S, ((M.maskedMDP m).transition (some s) a os').toReal *
                    (M.maskedMDP m).randPolicyValueRem π k os' ≤ k := by
                  simpa using PMF.sum_toReal_mul_le ((M.maskedMDP m).transition (some s) a)
                    Finset.univ (Nat.cast_nonneg k)
                    fun os' _ ↦ M.randPolicyValueRem_maskedMDP_le m π hr1 k os'
                push_cast
                linarith
            obtain ⟨h10, h11⟩ := hbound m₁
            obtain ⟨h20, h21⟩ := hbound m₂
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · have hpair : (some s, a) ∉ somePair T := by
              simpa [some_mem_somePair] using hsa
            have hm : m₁ (s, a) = m₂ (s, a) := hagree s a hsa
            have hrew : (M.maskedMDP m₁).reward (some s) a =
                (M.maskedMDP m₂).reward (some s) a := by
              simp [maskedMDP_reward_some, hm]
            have htrans : (M.maskedMDP m₁).transition (some s) a =
                (M.maskedMDP m₂).transition (some s) a := by
              simp [maskedMDP_transition_some, hm]
            simp only [hpair, ite_false]
            rw [hrew, htrans]
            have hdiff : ((M.maskedMDP m₂).reward (some s) a +
                ∑ os' : Option S, ((M.maskedMDP m₂).transition (some s) a os').toReal *
                  (M.maskedMDP m₁).randPolicyValueRem π k os') -
                ((M.maskedMDP m₂).reward (some s) a +
                ∑ os' : Option S, ((M.maskedMDP m₂).transition (some s) a os').toReal *
                  (M.maskedMDP m₂).randPolicyValueRem π k os') =
                ∑ os' : Option S, ((M.maskedMDP m₂).transition (some s) a os').toReal *
                  ((M.maskedMDP m₁).randPolicyValueRem π k os' -
                    (M.maskedMDP m₂).randPolicyValueRem π k os') := by
              rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun os' _ ↦ by rw [mul_sub]
            rw [hdiff, ← htrans]
            calc
              |∑ os' : Option S, ((M.maskedMDP m₁).transition (some s) a os').toReal *
                  ((M.maskedMDP m₁).randPolicyValueRem π k os' -
                    (M.maskedMDP m₂).randPolicyValueRem π k os')|
                ≤ ∑ os' : Option S, ((M.maskedMDP m₁).transition (some s) a os').toReal *
                    |(M.maskedMDP m₁).randPolicyValueRem π k os' -
                      (M.maskedMDP m₂).randPolicyValueRem π k os'| := by
                    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
                    refine Finset.sum_congr rfl fun os' _ ↦ ?_
                    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              _ ≤ ∑ os' : Option S, ((M.maskedMDP m₁).transition (some s) a os').toReal *
                    ((k : ℝ) * (M.maskedMDP m₁).hitProbRem (somePair T) π k os') := by
                    refine Finset.sum_le_sum fun os' _ ↦
                      mul_le_mul_of_nonneg_left (ih os') ENNReal.toReal_nonneg
              _ = (k : ℝ) * ∑ os' : Option S,
                    ((M.maskedMDP m₁).transition (some s) a os').toReal *
                      (M.maskedMDP m₁).hitProbRem (somePair T) π k os' := by
                    simp only [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun os' _ ↦ by ring
              _ ≤ ((k + 1 : ℕ) : ℝ) * ∑ os' : Option S,
                    ((M.maskedMDP m₁).transition (some s) a os').toReal *
                      (M.maskedMDP m₁).hitProbRem (somePair T) π k os' := by
                    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun os' _ ↦
                      mul_nonneg ENNReal.toReal_nonneg
                        ((M.maskedMDP m₁).hitProbRem_nonneg (somePair T) π k os'))
                    exact_mod_cast Nat.le_succ k

/-- **Hitting-time coupling for masked MDPs**: if two masks `m₁, m₂` agree outside `T` and
`0 ≤ M.reward ≤ 1`, then for `1 ≤ t`, the difference in masked policy values is at most
`M.horizon * hitProb (somePair T)`. -/
theorem maskedMDP_diff_le_horizon_mul_hitProb (T : Set (S × A)) (m₁ m₂ : S × A → Bool)
    (hagree : ∀ s a, (s, a) ∉ T → m₁ (s, a) = m₂ (s, a))
    (hr0 : ∀ s a, 0 ≤ M.reward s a) (hr1 : ∀ s a, M.reward s a ≤ 1)
    (π : ℕ → Option S → PMF A) {t : ℕ} (ht : 1 ≤ t) (os : Option S) :
    |(M.maskedMDP m₁).randPolicyValue π t os -
        (M.maskedMDP m₂).randPolicyValue π t os| ≤
      (M.horizon : ℝ) * (M.maskedMDP m₁).hitProb (somePair T) π t os := by
  simp only [randPolicyValue_def, hitProb_def, maskedMDP_horizon]
  refine (M.maskedMDP_diffRem_le_mul_hitProbRem T m₁ m₂ hagree hr0 hr1 π
    (M.horizon + 1 - t) os).trans ?_
  refine mul_le_mul_of_nonneg_right ?_
    ((M.maskedMDP m₁).hitProbRem_nonneg (somePair T) π (M.horizon + 1 - t) os)
  exact_mod_cast (by omega : M.horizon + 1 - t ≤ M.horizon)

/-- **Initial-distribution hitting-time coupling for masked MDPs**: for any initial law
`ρ : PMF (Option S)` and `1 ≤ t`, the difference in `randPolicyValueLaw` is at most
`M.horizon * hitProbLaw (somePair T)`. -/
theorem maskedMDP_diffLaw_le_horizon_mul_hitProbLaw (T : Set (S × A)) (m₁ m₂ : S × A → Bool)
    (hagree : ∀ s a, (s, a) ∉ T → m₁ (s, a) = m₂ (s, a))
    (hr0 : ∀ s a, 0 ≤ M.reward s a) (hr1 : ∀ s a, M.reward s a ≤ 1)
    (π : ℕ → Option S → PMF A) {t : ℕ} (ht : 1 ≤ t) (ρ : PMF (Option S)) :
    |(M.maskedMDP m₁).randPolicyValueLaw π t ρ -
        (M.maskedMDP m₂).randPolicyValueLaw π t ρ| ≤
      (M.horizon : ℝ) * (M.maskedMDP m₁).hitProbLaw (somePair T) π t ρ := by
  calc
    |(M.maskedMDP m₁).randPolicyValueLaw π t ρ -
        (M.maskedMDP m₂).randPolicyValueLaw π t ρ|
      = |∑ os : Option S, (ρ os).toReal *
          ((M.maskedMDP m₁).randPolicyValue π t os -
            (M.maskedMDP m₂).randPolicyValue π t os)| := by
          simp only [randPolicyValueLaw_def, ← Finset.sum_sub_distrib, ← mul_sub]
    _ ≤ ∑ os : Option S, (ρ os).toReal *
          |(M.maskedMDP m₁).randPolicyValue π t os -
            (M.maskedMDP m₂).randPolicyValue π t os| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun os _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ os : Option S, (ρ os).toReal *
          ((M.horizon : ℝ) * (M.maskedMDP m₁).hitProb (somePair T) π t os) := by
          refine Finset.sum_le_sum fun os _ ↦ mul_le_mul_of_nonneg_left
            (M.maskedMDP_diff_le_horizon_mul_hitProb T m₁ m₂ hagree hr0 hr1 π ht os)
            ENNReal.toReal_nonneg
    _ = (M.horizon : ℝ) * (M.maskedMDP m₁).hitProbLaw (somePair T) π t ρ := by
          simp only [hitProbLaw_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun os _ ↦ by ring

end MaskedCoupling

end FiniteHorizonMDP

section Witnesses

/-- Non-degenerate 2-state, 2-action, horizon-2 MDP witness showing
`maskedMDP_diff_le_horizon_mul_hitProb` is jointly inhabited with masks disagreeing on `T`,
strictly positive value difference `1`, and bound `horizon * hitProb = 2` (`1 < 2`). -/
private theorem exists_nontrivial_maskedMDP_coupling_witness :
    ∃ (M : FiniteHorizonMDP (Fin 2) (Fin 2)) (T : Set (Fin 2 × Fin 2))
      (m₁ m₂ : Fin 2 × Fin 2 → Bool) (π : ℕ → Option (Fin 2) → PMF (Fin 2)),
      M.horizon = 2 ∧
      (∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) ∧
      (∀ s a, (s, a) ∉ T → m₁ (s, a) = m₂ (s, a)) ∧
      (∃ s a, (s, a) ∈ T ∧ m₁ (s, a) ≠ m₂ (s, a)) ∧
      |(M.maskedMDP m₁).randPolicyValue π 1 (some 0) -
          (M.maskedMDP m₂).randPolicyValue π 1 (some 0)| = 1 ∧
      (M.horizon : ℝ) *
          (M.maskedMDP m₁).hitProb (FiniteHorizonMDP.somePair T) π 1 (some 0) = 2 := by
  classical
  let M : FiniteHorizonMDP (Fin 2) (Fin 2) :=
    { transition := fun _ a ↦ if a = 0 then PMF.pure 1 else PMF.pure 0
      reward := fun _ a ↦ if a = 0 then 1 else 0
      horizon := 2 }
  let T : Set (Fin 2 × Fin 2) := {(1, 0)}
  let m₁ : Fin 2 × Fin 2 → Bool := fun _ ↦ true
  let m₂ : Fin 2 × Fin 2 → Bool := fun p ↦ decide (p ≠ (1, 0))
  let π : ℕ → Option (Fin 2) → PMF (Fin 2) := fun _ _ ↦ PMF.pure 0
  have hagree : ∀ s a, (s, a) ∉ T → m₁ (s, a) = m₂ (s, a) := by
    intro s a hsa
    have hne : (s, a) ≠ (1, 0) := by simpa [T] using hsa
    simp [m₁, m₂, hne]
  have hdis : ∃ s a, (s, a) ∈ T ∧ m₁ (s, a) ≠ m₂ (s, a) :=
    ⟨1, 0, by simp [T], by simp [m₁, m₂]⟩
  have hpi_sum (f : Fin 2 → ℝ) :
      ∑ a : Fin 2, (PMF.pure (0 : Fin 2) a).toReal * f a = f 0 := by
    simp [PMF.pure_apply, apply_ite ENNReal.toReal]
  have hsum_pure (b : Fin 2) (f : Option (Fin 2) → ℝ) :
      ∑ x : Option (Fin 2), ((PMF.pure b).map some x).toReal * f x = f (some b) := by
    have hmap : (PMF.pure b).map some = PMF.pure (some b) := by
      ext x
      rw [PMF.map_apply, tsum_fintype]
      simp only [PMF.pure_apply]
      cases x <;> simp
    rw [hmap]
    simp [PMF.pure_apply, apply_ite ENNReal.toReal]
  have hval₁ : (M.maskedMDP m₁).randPolicyValue π 1 (some 0) = 2 := by
    have h11 : (M.maskedMDP m₁).randPolicyValueRem π 1 (some 1) = 1 := by
      rw [FiniteHorizonMDP.randPolicyValueRem_succ]
      dsimp only [π]
      rw [hpi_sum]
      simp [M, m₁]
    rw [FiniteHorizonMDP.randPolicyValue_def, FiniteHorizonMDP.maskedMDP_horizon]
    change (M.maskedMDP m₁).randPolicyValueRem π 2 (some 0) = 2
    rw [FiniteHorizonMDP.randPolicyValueRem_succ]
    dsimp only [π]
    rw [hpi_sum]
    simp only [M, m₁, FiniteHorizonMDP.maskedMDP_reward_some,
      FiniteHorizonMDP.maskedMDP_transition_some, ite_true]
    rw [hsum_pure, h11]
    norm_num
  have hval₂ : (M.maskedMDP m₂).randPolicyValue π 1 (some 0) = 1 := by
    have h11 : (M.maskedMDP m₂).randPolicyValueRem π 1 (some 1) = 0 := by
      rw [FiniteHorizonMDP.randPolicyValueRem_succ]
      dsimp only [π]
      rw [hpi_sum]
      have hm1 : m₂ (1, 0) = false := by decide
      simp [M, hm1]
    rw [FiniteHorizonMDP.randPolicyValue_def, FiniteHorizonMDP.maskedMDP_horizon]
    change (M.maskedMDP m₂).randPolicyValueRem π 2 (some 0) = 1
    rw [FiniteHorizonMDP.randPolicyValueRem_succ]
    dsimp only [π]
    rw [hpi_sum]
    have hm0 : m₂ (0, 0) = true := by decide
    simp only [M, FiniteHorizonMDP.maskedMDP_reward_some,
      FiniteHorizonMDP.maskedMDP_transition_some, hm0, ite_true]
    rw [hsum_pure, h11]
    norm_num
  have hhit : (M.maskedMDP m₁).hitProb (FiniteHorizonMDP.somePair T) π 1 (some 0) = 1 := by
    have h11 : (M.maskedMDP m₁).hitProbRem (FiniteHorizonMDP.somePair T) π 1 (some 1) = 1 := by
      rw [FiniteHorizonMDP.hitProbRem_succ]
      dsimp only [π]
      rw [hpi_sum]
      have hmem : (some (1 : Fin 2), (0 : Fin 2)) ∈ FiniteHorizonMDP.somePair T := by
        simp [T]
      simp [hmem]
    rw [FiniteHorizonMDP.hitProb_def, FiniteHorizonMDP.maskedMDP_horizon]
    change (M.maskedMDP m₁).hitProbRem (FiniteHorizonMDP.somePair T) π 2 (some 0) = 1
    rw [FiniteHorizonMDP.hitProbRem_succ]
    dsimp only [π]
    rw [hpi_sum]
    have hnot : (some (0 : Fin 2), (0 : Fin 2)) ∉ FiniteHorizonMDP.somePair T := by
      simp [T]
    simp only [M, m₁, FiniteHorizonMDP.maskedMDP_transition_some, ite_true, hnot, ite_false]
    rw [hsum_pure, h11]
  refine ⟨M, T, m₁, m₂, π, rfl, fun _ a ↦ by dsimp [M]; split_ifs <;> norm_num,
    hagree, hdis, ?_, ?_⟩
  · rw [hval₁, hval₂]
    norm_num
  · rw [hhit]
    norm_num [M]

end Witnesses

end PaperLib.ProbabilityTheory
