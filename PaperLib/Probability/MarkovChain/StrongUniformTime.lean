/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.FiniteMixing

/-!
# Strong Uniform Times and Discrete Absorbing-Chain Harmonic Potentials

This module formalizes strong uniform stopping times on finite state spaces and the
Aldous--Diaconis total-variation upper bound (`ProbabilityTheory.IsStrongUniformTime`,
`ProbabilityTheory.tvDistVec_le_prob_gt_of_isStrongUniformTime`), together with exact rational
potential bounds for absorbing discrete-time Markov chains (`ProbabilityTheory.IsAbsorbingKernel`,
`ProbabilityTheory.IsHarmonicOnTransient`, `ProbabilityTheory.IsSubharmonicOnTransient`). All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `ProbabilityTheory.IsStrongUniformTime`: strong uniformity condition
  $\mathbb{P}(X_t = x, \tau \le t) = \pi(x)\,\mathbb{P}(\tau \le t)$ for a stopped-event joint
  mass family.
* `ProbabilityTheory.IsAbsorbingKernel`: rational stochastic matrix $P$ on a finite state space
  with absorbing sinks (`isSink u = true → P u u = 1`).
* `ProbabilityTheory.IsSubharmonicOnTransient`: rational potential $h$ bounded above by $r$ on
  sinks and satisfying $h(u) \le \sum_v P(u, v) h(v)$ on transient states.
* `ProbabilityTheory.IsHarmonicOnTransient`: rational potential $h$ agreeing with $r$ on sinks
  and satisfying $h(u) = \sum_v P(u, v) h(v)$ on transient states.

## Main results

* `ProbabilityTheory.tvDistVec_le_prob_gt_of_isStrongUniformTime`: Aldous--Diaconis inequality
  $d_{\mathrm{TV}}(\mathcal{L}(X_t), \pi) \le \mathbb{P}(t < \tau)$.
* `ProbabilityTheory.IsAbsorbingKernel.sink_off_diag`, `ProbabilityTheory.IsAbsorbingKernel.pow`:
  vanishing off-diagonal transitions from sinks and closure of absorbing stochastic kernels under
  matrix powers.
* `ProbabilityTheory.IsHarmonicOnTransient.eq_pow_mulVec`,
  `ProbabilityTheory.IsSubharmonicOnTransient.le_pow_mulVec`: multi-step harmonic equality and
  subharmonic inequality along $P^n$.
* `ProbabilityTheory.absorbing_hit_monotone`,
  `ProbabilityTheory.absorbing_hit_le_add_unabsorbed`: monotonicity of finite-horizon absorbed
  reward mass and truncation error bound by unabsorbed mass.
* `ProbabilityTheory.absorbing_hit_eq_of_isHarmonic`,
  `ProbabilityTheory.absorbing_hit_ge_of_isSubharmonic`: finite-horizon harmonic sandwich and
  subharmonic lower bounds for absorbing Markov chains.

## References

* D. Aldous and P. Diaconis, *Shuffling cards and stopping times* (1986), Amer. Math. Monthly 93(5),
  333--348, doi:10.2307/2323590.
* D. Aldous and P. Diaconis, *Strong uniform times and finite random walks* (1987), Adv. in Appl.
  Math. 8(1), 69--97.
* D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov Chains and Mixing Times* (2nd ed., 2017),
  American Mathematical Society, Providence, RI, ISBN 978-1-4704-2962-1, MR3726904,
  doi:10.1090/mbk/107.

## Tags

Markov chain, strong uniform time, Aldous-Diaconis inequality, absorbing Markov chain,
harmonic potential
-/

public section

open scoped BigOperators
open Finset

namespace ProbabilityTheory

section StrongUniformTime

variable {S : Type*} [Fintype S]

/-- A stopped-event joint distribution family `joint t x b` (representing
$\mathbb{P}(X_t = x, \tau \le t)$ when `b = true` and $\mathbb{P}(X_t = x, t < \tau)$ when
`b = false`) is a *strong uniform time* with respect to $\pi : S \to \mathbb{R}$ if for every
step $t$ and state $x$, $\mathrm{joint}(t, x, \mathrm{true}) = \pi(x)\,\sum_y \mathrm{joint}(t, y,
\mathrm{true})$. -/
@[expose]
def IsStrongUniformTime (joint : ℕ → S → Bool → ℝ) (π : S → ℝ) : Prop :=
  ∀ (t : ℕ) (x : S), joint t x true = π x * ∑ y : S, joint t y true

/-- Definitional expansion of `IsStrongUniformTime`. -/
lemma isStrongUniformTime_def (joint : ℕ → S → Bool → ℝ) (π : S → ℝ) :
    IsStrongUniformTime joint π ↔
      ∀ (t : ℕ) (x : S), joint t x true = π x * ∑ y : S, joint t y true :=
  Iff.rfl

/-- Unfolding simp lemma for `IsStrongUniformTime`. -/
@[simp] lemma isStrongUniformTime_iff (joint : ℕ → S → Bool → ℝ) (π : S → ℝ) :
    IsStrongUniformTime joint π ↔
      ∀ (t : ℕ) (x : S), joint t x true = π x * ∑ y : S, joint t y true :=
  Iff.rfl

/-- Aldous--Diaconis inequality: if `joint` is a strong uniform time with respect to a
probability vector $\pi$, then the total-variation distance between the step-$t$ marginal
$x \mapsto \mathrm{joint}(t, x, \mathrm{true}) + \mathrm{joint}(t, x, \mathrm{false})$ and $\pi$
is bounded above by the tail mass $\sum_x \mathrm{joint}(t, x, \mathrm{false})$. -/
theorem tvDistVec_le_prob_gt_of_isStrongUniformTime
    {joint : ℕ → S → Bool → ℝ} {π : S → ℝ}
    (hsut : IsStrongUniformTime joint π)
    (hπ : IsProbDist π)
    (hnonneg : ∀ (t : ℕ) (x : S), 0 ≤ joint t x false)
    (hsum : ∀ t : ℕ, ∑ x : S, (joint t x true + joint t x false) = 1)
    (t : ℕ) :
    tvDistVec (fun x ↦ joint t x true + joint t x false) π ≤ ∑ x : S, joint t x false := by
  set pTrue : ℝ := ∑ y : S, joint t y true
  set pFalse : ℝ := ∑ y : S, joint t y false
  have hp : pTrue + pFalse = 1 := by
    simpa [pTrue, pFalse, sum_add_distrib] using hsum t
  have hpFalse_nonneg : 0 ≤ pFalse := sum_nonneg fun x _ ↦ hnonneg t x
  have hpoint (x : S) :
      |joint t x true + joint t x false - π x| ≤ joint t x false + π x * pFalse := by
    have hdiff : joint t x true + joint t x false - π x = joint t x false - π x * pFalse := by
      rw [hsut t x]
      have h1 : pTrue - 1 = -pFalse := by linarith
      calc
        π x * pTrue + joint t x false - π x = joint t x false + π x * (pTrue - 1) := by ring
        _ = joint t x false - π x * pFalse := by rw [h1]; ring
    rw [hdiff]
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (hnonneg t x), abs_of_nonneg (mul_nonneg (hπ.nonneg x) hpFalse_nonneg)])
  rw [tvDistVec_apply]
  have htot :
      ∑ x : S, |joint t x true + joint t x false - π x| ≤ 2 * pFalse := by
    calc
      ∑ x : S, |joint t x true + joint t x false - π x|
        ≤ ∑ x : S, (joint t x false + π x * pFalse) := sum_le_sum fun x _ ↦ hpoint x
      _ = pFalse + (∑ x : S, π x) * pFalse := by
        rw [sum_add_distrib, ← sum_mul]
      _ = 2 * pFalse := by rw [hπ.sum_eq_one]; ring
  linarith

end StrongUniformTime

section AbsorbingPotential

variable {V : Type*} [Fintype V]

/-- A rational transition matrix $P$ on a finite state space $V$ is *stochastic and absorbing*
with respect to `isSink : V → Bool` if all entries are nonnegative, each row sums to $1$, and
every sink state has self-transition probability $1$. -/
structure IsAbsorbingKernel (P : Matrix V V ℚ) (isSink : V → Bool) : Prop where
  /-- Every transition entry is nonnegative. -/
  nonneg : ∀ u v : V, 0 ≤ P u v
  /-- Every row sums to $1$. -/
  row_sum_one : ∀ u : V, ∑ v : V, P u v = 1
  /-- Every sink state is absorbing. -/
  sink_absorbing : ∀ u : V, isSink u = true → P u u = 1

/-- Off-diagonal entries out of a sink vanish. -/
lemma IsAbsorbingKernel.sink_off_diag {P : Matrix V V ℚ} {isSink : V → Bool}
    (hP : IsAbsorbingKernel P isSink) {u v : V} (hu : isSink u = true) (huv : u ≠ v) :
    P u v = 0 := by
  classical
  have hsum : ∑ w ∈ univ.erase u, P u w = 0 := by
    have h1 := add_sum_erase univ (fun w ↦ P u w) (mem_univ u)
    rw [hP.row_sum_one u, hP.sink_absorbing u hu] at h1
    linarith
  exact (sum_eq_zero_iff_of_nonneg fun w _ ↦ hP.nonneg u w).mp hsum v
    (mem_erase.mpr ⟨huv.symm, mem_univ v⟩)

private lemma IsAbsorbingKernel.sum_mul_of_sink {P : Matrix V V ℚ} {isSink : V → Bool}
    (hP : IsAbsorbingKernel P isSink) {u : V} (hu : isSink u = true) (f : V → ℚ) :
    ∑ v : V, P u v * f v = f u := by
  classical
  rw [← add_sum_erase univ _ (mem_univ u), hP.sink_absorbing u hu, one_mul]
  have hzero : ∑ v ∈ univ.erase u, P u v * f v = 0 :=
    sum_eq_zero fun v hv ↦ by
      rw [hP.sink_off_diag hu (mem_erase.mp hv).1.symm, zero_mul]
  rw [hzero, add_zero]

private lemma sum_mul_apply_mul (A B : Matrix V V ℚ) (u₀ : V) (f : V → ℚ) :
    ∑ v : V, (A * B) u₀ v * f v = ∑ w : V, A u₀ w * ∑ v : V, B w v * f v := by
  simp_rw [Matrix.mul_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun v _ ↦ by ring

/-- Every matrix power $P^n$ of an absorbing stochastic matrix is again an absorbing stochastic
matrix. -/
theorem IsAbsorbingKernel.pow [DecidableEq V] {P : Matrix V V ℚ} {isSink : V → Bool}
    (hP : IsAbsorbingKernel P isSink) (n : ℕ) :
    IsAbsorbingKernel (P ^ n) isSink := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      by_cases h : u = v <;> simp [h]
    · intro u
      simp [Matrix.one_apply]
    · intro u _
      simp
  | succ n ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun w _ ↦ mul_nonneg (ih.nonneg u w) (hP.nonneg w v)
    · intro u
      calc
        ∑ v : V, (P ^ (n + 1)) u v = ∑ v : V, (P ^ n * P) u v * 1 := by simp [pow_succ]
        _ = ∑ w : V, (P ^ n) u w * ∑ v : V, P w v * 1 := sum_mul_apply_mul (P ^ n) P u (fun _ ↦ 1)
        _ = 1 := by simp [hP.row_sum_one, ih.row_sum_one u]
    · intro u hu
      rw [pow_succ, Matrix.mul_apply]
      exact (ih.sum_mul_of_sink hu fun w ↦ P w u).trans (hP.sink_absorbing u hu)

/-- A potential $h : V \to \mathbb{Q}$ is *subharmonic* on transient states with boundary upper
bound $r$ on sinks if $h(u) \le r(u)$ for sinks and $h(u) \le \sum_v P(u, v) h(v)$ for transient
states. -/
@[expose]
def IsSubharmonicOnTransient (P : Matrix V V ℚ) (isSink : V → Bool) (r h : V → ℚ) : Prop :=
  (∀ u : V, isSink u = true → h u ≤ r u) ∧
    (∀ u : V, isSink u = false → h u ≤ ∑ v : V, P u v * h v)

/-- Unfolding simp lemma for `IsSubharmonicOnTransient`. -/
@[simp] lemma isSubharmonicOnTransient_iff (P : Matrix V V ℚ) (isSink : V → Bool) (r h : V → ℚ) :
    IsSubharmonicOnTransient P isSink r h ↔
      (∀ u : V, isSink u = true → h u ≤ r u) ∧
        (∀ u : V, isSink u = false → h u ≤ ∑ v : V, P u v * h v) :=
  Iff.rfl

/-- A potential $h : V \to \mathbb{Q}$ is *harmonic* on transient states with boundary values
$r$ on sinks if $h(u) = r(u)$ for sinks and $h(u) = \sum_v P(u, v) h(v)$ for transient states. -/
@[expose]
def IsHarmonicOnTransient (P : Matrix V V ℚ) (isSink : V → Bool) (r h : V → ℚ) : Prop :=
  (∀ u : V, isSink u = true → h u = r u) ∧
    (∀ u : V, isSink u = false → h u = ∑ v : V, P u v * h v)

/-- Unfolding simp lemma for `IsHarmonicOnTransient`. -/
@[simp] lemma isHarmonicOnTransient_iff (P : Matrix V V ℚ) (isSink : V → Bool) (r h : V → ℚ) :
    IsHarmonicOnTransient P isSink r h ↔
      (∀ u : V, isSink u = true → h u = r u) ∧
        (∀ u : V, isSink u = false → h u = ∑ v : V, P u v * h v) :=
  Iff.rfl

/-- Every harmonic potential is subharmonic. -/
lemma IsHarmonicOnTransient.isSubharmonic {P : Matrix V V ℚ} {isSink : V → Bool} {r h : V → ℚ}
    (hh : IsHarmonicOnTransient P isSink r h) :
    IsSubharmonicOnTransient P isSink r h :=
  ⟨fun u hu ↦ le_of_eq (hh.1 u hu), fun u hu ↦ le_of_eq (hh.2 u hu)⟩

/-- One-step inequality $h(u) \le \sum_v P(u, v) h(v)$ holds everywhere for a subharmonic
potential when $r(u) \le h(u)$ on sinks (in particular when $h = r$ on sinks). -/
lemma IsSubharmonicOnTransient.le_mulVec {P : Matrix V V ℚ} {isSink : V → Bool} {r h : V → ℚ}
    (hP : IsAbsorbingKernel P isSink) (hh : IsSubharmonicOnTransient P isSink r h)
    (hsink_ge : ∀ u : V, isSink u = true → r u ≤ h u) (u : V) :
    h u ≤ ∑ v : V, P u v * h v := by
  cases hs : isSink u with
  | false => exact hh.2 u hs
  | true =>
    have heq : h u = r u := le_antisymm (hh.1 u hs) (hsink_ge u hs)
    rw [hP.sum_mul_of_sink hs h, heq]

/-- One-step equality $h(u) = \sum_v P(u, v) h(v)$ holds everywhere for a harmonic potential. -/
lemma IsHarmonicOnTransient.eq_mulVec {P : Matrix V V ℚ} {isSink : V → Bool} {r h : V → ℚ}
    (hP : IsAbsorbingKernel P isSink) (hh : IsHarmonicOnTransient P isSink r h) (u : V) :
    h u = ∑ v : V, P u v * h v := by
  cases hs : isSink u with
  | false => exact hh.2 u hs
  | true => rw [hP.sum_mul_of_sink hs h]

/-- Multi-step equality $h(u_0) = \sum_v (P^n)_{u_0, v} h(v)$ for a harmonic potential. -/
theorem IsHarmonicOnTransient.eq_pow_mulVec [DecidableEq V]
    {P : Matrix V V ℚ} {isSink : V → Bool} {r h : V → ℚ}
    (hP : IsAbsorbingKernel P isSink) (hh : IsHarmonicOnTransient P isSink r h)
    (n : ℕ) (u₀ : V) :
    h u₀ = ∑ v : V, (P ^ n) u₀ v * h v := by
  induction n generalizing u₀ with
  | zero =>
    simp [Matrix.one_apply]
  | succ n ih =>
    rw [ih u₀, pow_succ, sum_mul_apply_mul]
    exact sum_congr rfl fun w _ ↦ congrArg ((P ^ n) u₀ w * ·) (hh.eq_mulVec hP w)

/-- Multi-step inequality $h(u_0) \le \sum_v (P^n)_{u_0, v} h(v)$ for a subharmonic potential. -/
theorem IsSubharmonicOnTransient.le_pow_mulVec [DecidableEq V]
    {P : Matrix V V ℚ} {isSink : V → Bool} {r h : V → ℚ}
    (hP : IsAbsorbingKernel P isSink) (hh : IsSubharmonicOnTransient P isSink r h)
    (hsink_ge : ∀ u : V, isSink u = true → r u ≤ h u) (n : ℕ) (u₀ : V) :
    h u₀ ≤ ∑ v : V, (P ^ n) u₀ v * h v := by
  induction n generalizing u₀ with
  | zero =>
    simp [Matrix.one_apply]
  | succ n ih =>
    refine (ih u₀).trans ?_
    rw [pow_succ, sum_mul_apply_mul]
    exact sum_le_sum fun w _ ↦
      mul_le_mul_of_nonneg_left (hh.le_mulVec hP hsink_ge w) ((hP.pow n).nonneg u₀ w)

/-- Monotonicity of absorbed reward mass: for any nonnegative reward $r$ supported on sinks,
the expected reward $\sum_v (P^n)_{u_0, v} r(v)$ is non-decreasing in $n$. -/
theorem absorbing_hit_monotone [DecidableEq V] {P : Matrix V V ℚ} {isSink : V → Bool}
    (hP : IsAbsorbingKernel P isSink) {r : V → ℚ}
    (hr_nonneg : ∀ u : V, 0 ≤ r u) (hr_trans : ∀ u : V, isSink u = false → r u = 0)
    (u₀ : V) :
    Monotone (fun n : ℕ ↦ ∑ v : V, (P ^ n) u₀ v * r v) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hsub : IsSubharmonicOnTransient P isSink r r := by
    refine ⟨fun _ _ ↦ le_rfl, fun u hu ↦ ?_⟩
    rw [hr_trans u hu]
    exact sum_nonneg fun v _ ↦ mul_nonneg (hP.nonneg u v) (hr_nonneg v)
  rw [pow_succ, sum_mul_apply_mul]
  exact sum_le_sum fun w _ ↦
    mul_le_mul_of_nonneg_left (hsub.le_mulVec hP (fun _ _ ↦ le_rfl) w) ((hP.pow n).nonneg u₀ w)

/-- Finite-horizon truncation bound: for any $m \ge n$ and any sink reward $r \le 1$, the
absorbed reward at step $m$ exceeds that at step $n$ by at most the unabsorbed mass at step $n$. -/
theorem absorbing_hit_le_add_unabsorbed [DecidableEq V] {P : Matrix V V ℚ} {isSink : V → Bool}
    (hP : IsAbsorbingKernel P isSink) {r : V → ℚ}
    (hr_le_one : ∀ u : V, r u ≤ 1)
    (hr_trans : ∀ u : V, isSink u = false → r u = 0)
    (u₀ : V) {n m : ℕ} (hnm : n ≤ m) :
    ∑ v : V, (P ^ m) u₀ v * r v ≤
      (∑ v : V, (P ^ n) u₀ v * r v) + ∑ v : V, if isSink v then 0 else (P ^ n) u₀ v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [pow_add, sum_mul_apply_mul]
  have hbound (w : V) :
      (P ^ n) u₀ w * ∑ v : V, (P ^ k) w v * r v ≤
        (P ^ n) u₀ w * r w + (if isSink w then 0 else (P ^ n) u₀ w) := by
    cases hs : isSink w with
    | true =>
      simp only [↓reduceIte, add_zero, (hP.pow k).sum_mul_of_sink hs r, le_rfl]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hr_trans w hs, mul_zero, zero_add]
      have hle1 : ∑ v : V, (P ^ k) w v * r v ≤ 1 := by
        calc
          ∑ v : V, (P ^ k) w v * r v ≤ ∑ v : V, (P ^ k) w v * 1 :=
            sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hr_le_one v) ((hP.pow k).nonneg w v)
          _ = 1 := by simp [(hP.pow k).row_sum_one w]
      exact mul_le_of_le_one_right ((hP.pow n).nonneg u₀ w) hle1
  calc
    ∑ w : V, (P ^ n) u₀ w * ∑ v : V, (P ^ k) w v * r v
      ≤ ∑ w : V, ((P ^ n) u₀ w * r w + if isSink w then 0 else (P ^ n) u₀ w) :=
        sum_le_sum fun w _ ↦ hbound w
    _ = (∑ v : V, (P ^ n) u₀ v * r v) + ∑ v : V, if isSink v then 0 else (P ^ n) u₀ v :=
        sum_add_distrib

private lemma sum_pow_mul_le_add_unabsorbed [DecidableEq V] {P : Matrix V V ℚ} {isSink : V → Bool}
    (hP : IsAbsorbingKernel P isSink) {r h : V → ℚ}
    (hr_trans : ∀ u : V, isSink u = false → r u = 0)
    (hsink_eq : ∀ u : V, isSink u = true → h u = r u)
    (hh_le_one : ∀ u : V, h u ≤ 1)
    (n : ℕ) (u₀ : V) :
    ∑ v : V, (P ^ n) u₀ v * h v ≤
      (∑ v : V, (P ^ n) u₀ v * r v) + ∑ v : V, if isSink v then 0 else (P ^ n) u₀ v := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ ↦ ?_
  cases hs : isSink v with
  | true =>
    simp only [↓reduceIte, add_zero, hsink_eq v hs, le_rfl]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hr_trans v hs, mul_zero, zero_add]
    exact mul_le_of_le_one_right ((hP.pow n).nonneg u₀ v) (hh_le_one v)

/-- Exact harmonic sandwich: if $h : V \to \mathbb{Q}$ is harmonic on transient states with
$h = r$ on sinks and $0 \le h \le 1$, then for every $n \in \mathbb{N}$,
$\sum_v (P^n)_{u_0, v} r(v) \le h(u_0) \le \sum_v (P^n)_{u_0, v} r(v) + \sum_{v \notin
\mathrm{Sink}} (P^n)_{u_0, v}$. -/
theorem absorbing_hit_eq_of_isHarmonic [DecidableEq V] {P : Matrix V V ℚ} {isSink : V → Bool}
    (hP : IsAbsorbingKernel P isSink) {r h : V → ℚ}
    (hr_trans : ∀ u : V, isSink u = false → r u = 0)
    (hh : IsHarmonicOnTransient P isSink r h)
    (hh_nonneg : ∀ u : V, 0 ≤ h u) (hh_le_one : ∀ u : V, h u ≤ 1)
    (n : ℕ) (u₀ : V) :
    (∑ v : V, (P ^ n) u₀ v * r v) ≤ h u₀ ∧
      h u₀ ≤ (∑ v : V, (P ^ n) u₀ v * r v) + ∑ v : V, if isSink v then 0 else (P ^ n) u₀ v := by
  rw [hh.eq_pow_mulVec hP n u₀]
  refine ⟨sum_le_sum fun v _ ↦ ?_,
    sum_pow_mul_le_add_unabsorbed hP hr_trans hh.1 hh_le_one n u₀⟩
  cases hs : isSink v with
  | true => rw [hh.1 v hs]
  | false =>
    rw [hr_trans v hs, mul_zero]
    exact mul_nonneg ((hP.pow n).nonneg u₀ v) (hh_nonneg v)

/-- Subharmonic lower bound: if $h : V \to \mathbb{Q}$ is subharmonic on transient states with
$h = r$ on sinks and $h \le 1$, then $h(u_0) \le \sum_v (P^n)_{u_0, v} r(v) + \sum_{v \notin
\mathrm{Sink}} (P^n)_{u_0, v}$ for every $n \in \mathbb{N}$. -/
theorem absorbing_hit_ge_of_isSubharmonic [DecidableEq V] {P : Matrix V V ℚ} {isSink : V → Bool}
    (hP : IsAbsorbingKernel P isSink) {r h : V → ℚ}
    (hr_trans : ∀ u : V, isSink u = false → r u = 0)
    (hh : IsSubharmonicOnTransient P isSink r h)
    (hsink_eq : ∀ u : V, isSink u = true → h u = r u)
    (hh_le_one : ∀ u : V, h u ≤ 1)
    (n : ℕ) (u₀ : V) :
    h u₀ ≤ (∑ v : V, (P ^ n) u₀ v * r v) + ∑ v : V, if isSink v then 0 else (P ^ n) u₀ v :=
  (hh.le_pow_mulVec hP (fun u hu ↦ le_of_eq (hsink_eq u hu).symm) n u₀).trans
    (sum_pow_mul_le_add_unabsorbed hP hr_trans hsink_eq hh_le_one n u₀)

private theorem isStrongUniformTime_fin_two_nonvacuous :
    let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let joint : ℕ → Fin 2 → Bool → ℝ := fun t x b ↦
      if b then (1 - (1 / 2 : ℝ) ^ t) * (1 / 2) else (1 / 2 : ℝ) ^ t * (if x = 0 then 1 else 0)
    IsStrongUniformTime joint π ∧ IsProbDist π ∧
      (∀ (t : ℕ) (x : Fin 2), 0 ≤ joint t x false) ∧
      (∀ t : ℕ, ∑ x : Fin 2, (joint t x true + joint t x false) = 1) := by
  intro π joint
  refine ⟨fun t x ↦ ?_, ⟨fun _ ↦ by norm_num, by simp [π]⟩, fun t x ↦ ?_, fun t ↦ ?_⟩
  · simp only [joint, π, ↓reduceIte, Fin.sum_univ_two]
    ring
  · dsimp [joint]
    split_ifs <;> positivity
  · simp only [joint, ↓reduceIte, Bool.false_eq_true, Fin.sum_univ_two, Fin.isValue,
      one_ne_zero, mul_one, mul_zero, add_zero]
    ring

private theorem isHarmonicOnTransient_fin_three_nonvacuous :
    let P : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j : Fin 3 ↦
      if i = 1 then (if j = 1 then 0 else 1 / 2) else if i = j then 1 else 0
    let isSink : Fin 3 → Bool := fun i ↦ decide (i ≠ 1)
    let r : Fin 3 → ℚ := fun i ↦ if i = 2 then 1 else 0
    let h : Fin 3 → ℚ := fun i ↦ if i = 0 then 0 else if i = 1 then 1 / 2 else 1
    IsAbsorbingKernel P isSink ∧ IsHarmonicOnTransient P isSink r h ∧
      (∀ u : Fin 3, isSink u = false → r u = 0) ∧
      (∀ u : Fin 3, 0 ≤ h u) ∧ (∀ u : Fin 3, h u ≤ 1) := by
  intro P isSink r h
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro u v
    fin_cases u <;> fin_cases v <;> simp [P]
  · intro u
    fin_cases u <;> simp [P, Fin.sum_univ_three]; norm_num
  · intro u hu
    fin_cases u <;> simp_all [P, isSink]
  · intro u hu
    fin_cases u <;> simp_all [isSink, r, h]
  · intro u hu
    fin_cases u <;> simp_all [P, isSink, h, Fin.sum_univ_three]
  · intro u hu
    fin_cases u <;> simp_all [isSink, r]
  · intro u
    fin_cases u <;> simp [h]
  · intro u
    fin_cases u <;> simp [h]; norm_num

end AbsorbingPotential

end ProbabilityTheory
