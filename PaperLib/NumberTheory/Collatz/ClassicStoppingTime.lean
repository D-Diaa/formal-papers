module

public import PaperLib.NumberTheory.Collatz.StoppingTime
public import Mathlib.Data.Nat.PadicValNat

/-!
# Classical Collatz Stopping Times, Reverse-Cascade Ladders, and Coincidence Conjectures

This module extends `PaperLib.NumberTheory.Collatz.StoppingTime` with classical
(unaccelerated) Collatz stopping-time primitives, reverse-cascade ladder extraction, and two
canonical open-problem / unrefereed-preprint proposition definitions:

1. **Classical stopping times and even-step counts**:
   - `Nat.collatzClassicStoppingTime` ($\sigma_{\mathrm{cl}}(C)$): the least $k \ge 1$ with
     $T_{\mathrm{cl}}^k(C) < C$ (or $0$ if none exists), together with minimality, descent, and
     positivity APIs.
   - `Nat.collatzClassicEvenSteps`: the count of even classical iterates among
     $0 \le j < k$ starting from $f$, with additive shift and upper-bound lemmas.
   - `Nat.collatzClassicTotalStoppingTime`: the least $k \in \mathbb{N}$ with
     $T_{\mathrm{cl}}^k(C) = 1$ (or $0$ if $1$ is never reached), evaluated at $1$ and $2^k$.
2. **Terras–Garner stopping-time coincidence conjecture**:
   - `Nat.TerrasGarnerStoppingTimeConjecture : Prop`, asserting that for every $f \ge 2$ with
     positive classical stopping time $S = \sigma_{\mathrm{cl}}(f) \ge 1$, every intermediate
     step $1 \le j < S$ satisfies $2^{E_j(f)} \le 3^{j - E_j(f)}$ (equivalently, the classical
     stopping time $\sigma_{\mathrm{cl}}(f)$ coincides with the coefficient stopping time
     $\sigma_\infty(f)$ of Terras (1976) and Garner (1981), so every residue class
     $2^b n + f$ with $b \ge E_S(f)$ shares stopping time $S$).
3. **Maximum Cascade Starts (MCS) and Trümper's reverse-cascade conjecture**:
   - `Nat.mcsExponent`, `Nat.mcsIndex`, `Nat.maxCascadeStart` ($\mathrm{mcs}(y)$, the unique
     maximum-exponent standard form $2^p n + 2^{p-1} - 1$ whose $p$-step cascade yields $y$),
     `Nat.HasPrimaryMCS`, `Nat.primaryMCS`, unconditional forward-Collatz descent
     `Nat.collatzStep_iterate_maxCascadeStart`, the cycle-obstruction theorem
     `Nat.CollatzConjecture.no_maxCascadeStart_cycle`, and
     `Nat.TrumperReverseCascadeConjecture : Prop` (guarded on $y \ge 2$ with $3 \nmid y$, since
     $y = 1$ is a fixed point $\mathrm{mcs}(1) = 1$).

Every declaration in this module is proved under standard Lean axioms (zero `sorry`, zero custom
axioms, zero `megatheorem`).

## Main declarations

- `Nat.collatzClassicStoppingTime`, `Nat.collatzClassicStoppingTime_def`,
  `Nat.collatzClassicStoppingTime_eq_iff`, `Nat.collatzClassicStoppingTime_le_of_iterate_lt`,
  `Nat.iterate_collatzClassicStoppingTime_lt`, `Nat.le_iterate_of_lt_collatzClassicStoppingTime`:
  classical Collatz stopping time and minimality characterization.
- `Nat.collatzClassicEvenSteps`, `Nat.collatzClassicEvenSteps_def`,
  `Nat.collatzClassicEvenSteps_zero`, `Nat.collatzClassicEvenSteps_succ`,
  `Nat.collatzClassicEvenSteps_mono`, `Nat.collatzClassicEvenSteps_le`,
  `Nat.collatzClassicEvenSteps_add`: classical even-step count along finite orbit prefixes.
- `Nat.collatzClassicTotalStoppingTime`, `Nat.collatzClassicTotalStoppingTime_def`,
  `Nat.collatzClassicTotalStoppingTime_one`, `Nat.collatzClassicTotalStoppingTime_two_pow`,
  `Nat.iterate_collatzClassicTotalStoppingTime`: classical total stopping time and exact
  evaluation on powers of two.
- `Nat.TerrasGarnerStoppingTimeConjecture`, `Nat.terrasGarnerStoppingTimeConjecture_def`,
  `Nat.terrasGarnerStoppingTimeConjecture_iff`, `Nat.collatzClassicStoppingTime_two_pow_mul_add_le`,
  `Nat.collatzClassicStoppingTime_two_pow_mul_add_of_dominance`,
  `Nat.terrasGarnerStoppingTimeConjecture_iff_composite_invariance`: Terras–Garner stopping-time
  coincidence proposition and equivalence with composite-class stopping-time invariance.
- `Nat.mcsExponent`, `Nat.mcsExponent_def`, `Nat.one_le_mcsExponent`, `Nat.mcsIndex`,
  `Nat.mcsIndex_def`, `Nat.three_pow_mcsExponent_sub_one_mul`, `Nat.maxCascadeStart`,
  `Nat.maxCascadeStart_def`, `Nat.maxCascadeStart_add_one`, `Nat.maxCascadeStart_eq_two_mul`,
  `Nat.three_dvd_maxCascadeStart_of_three_dvd`, `Nat.three_dvd_iterate_maxCascadeStart`,
  `Nat.maxCascadeStart_one`, `Nat.maxCascadeStart_two`, `Nat.maxCascadeStart_four`,
  `Nat.HasPrimaryMCS`, `Nat.hasPrimaryMCS_def`, `Nat.hasPrimaryMCS_iff`, `Nat.primaryMCS`,
  `Nat.primaryMCS_def`, `Nat.not_hasPrimaryMCS_one`, `Nat.hasPrimaryMCS_two`, `Nat.primaryMCS_two`,
  `Nat.collatzStep_iterate_maxCascadeStart`,
  `Nat.exists_iterate_collatzStep_eq_of_iterate_maxCascadeStart`,
  `Nat.not_collatzConjecture_of_maxCascadeStart_cycle`,
  `Nat.CollatzConjecture.no_maxCascadeStart_cycle`, `Nat.TrumperReverseCascadeConjecture`,
  `Nat.trumperReverseCascadeConjecture_def`, `Nat.trumperReverseCascadeConjecture_iff`:
  reverse-cascade MCS/PMCS operators, forward-Collatz descent and cycle obstruction, positive and
  sharpness witnesses at $y = 2$ and $y = 1$, and Trümper's guarded reverse-cascade conjecture.
-/

@[expose] public section

namespace Nat

open PaperLib.Nat

/-! ### 1. Classical Stopping Time, Even-Step Count, and Total Stopping Time -/

/-- The classical Collatz stopping time of `C`: the least positive integer `k` such that
`Nat.collatzClassicStep^[k] C < C`, or `0` if no such `k` exists. -/
noncomputable def collatzClassicStoppingTime' (C : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 1 ≤ k ∧ Nat.collatzClassicStep^[k] C < C then Nat.find h else 0

/-- Definitional unfolding of `Nat.collatzClassicStoppingTime`. -/
lemma collatzClassicStoppingTime_def' (C : ℕ) :
    collatzClassicStoppingTime' C = by
      classical
      exact if h : ∃ k : ℕ, 1 ≤ k ∧ Nat.collatzClassicStep^[k] C < C then Nat.find h else 0 :=
  rfl

/-- Exact characterization of `Nat.collatzClassicStoppingTime C = k`. -/
theorem collatzClassicStoppingTime_eq_iff' {C k : ℕ} (hk1 : 1 ≤ k)
    (hlt : Nat.collatzClassicStep^[k] C < C)
    (hge : ∀ j : ℕ, 1 ≤ j → j < k → C ≤ Nat.collatzClassicStep^[j] C) :
    collatzClassicStoppingTime' C = k := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ Nat.collatzClassicStep^[m] C < C := ⟨k, hk1, hlt⟩
  rw [collatzClassicStoppingTime_def']
  simp only [hex, ↓reduceDIte]
  apply le_antisymm (Nat.find_min' hex ⟨hk1, hlt⟩)
  by_contra hlt'
  push Not at hlt'
  have hspec := Nat.find_spec hex
  have := hge (Nat.find hex) hspec.1 hlt'
  omega

/-- Upper and lower bounds on `Nat.collatzClassicStoppingTime C` from any descending iterate. -/
theorem collatzClassicStoppingTime_le_of_iterate_lt {C k : ℕ} (hk1 : 1 ≤ k)
    (hlt : Nat.collatzClassicStep^[k] C < C) :
    1 ≤ collatzClassicStoppingTime' C ∧ collatzClassicStoppingTime' C ≤ k := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ Nat.collatzClassicStep^[m] C < C := ⟨k, hk1, hlt⟩
  rw [collatzClassicStoppingTime_def']
  simp only [hex, ↓reduceDIte]
  exact ⟨(Nat.find_spec hex).1, Nat.find_min' hex ⟨hk1, hlt⟩⟩

/-- Strict descent at the classical stopping time when `1 ≤ collatzClassicStoppingTime C`. -/
theorem iterate_collatzClassicStoppingTime_lt {C : ℕ}
    (hpos : 1 ≤ collatzClassicStoppingTime' C) :
    Nat.collatzClassicStep^[collatzClassicStoppingTime' C] C < C := by
  classical
  by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ Nat.collatzClassicStep^[k] C < C
  · rw [collatzClassicStoppingTime_def']
    simp only [hex, ↓reduceDIte]
    exact (Nat.find_spec hex).2
  · rw [collatzClassicStoppingTime_def'] at hpos
    simp only [hex, ↓reduceDIte] at hpos
    omega

/-- Non-descent prior to the classical stopping time. -/
theorem le_iterate_of_lt_collatzClassicStoppingTime {C j : ℕ} (hj1 : 1 ≤ j)
    (hj : j < collatzClassicStoppingTime' C) :
    C ≤ Nat.collatzClassicStep^[j] C := by
  classical
  by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ Nat.collatzClassicStep^[k] C < C
  · rw [collatzClassicStoppingTime_def'] at hj
    simp only [hex, ↓reduceDIte] at hj
    by_contra hlt
    push Not at hlt
    have := Nat.find_min' hex ⟨hj1, hlt⟩
    omega
  · rw [collatzClassicStoppingTime_def'] at hj
    simp only [hex, ↓reduceDIte] at hj
    omega

/-- Number of even classical Collatz steps among indices `j < k` starting from `f`. -/
def collatzClassicEvenSteps (f k : ℕ) : ℕ :=
  ((Finset.range k).filter fun j ↦ Even (Nat.collatzClassicStep^[j] f)).card

/-- Definitional unfolding of `Nat.collatzClassicEvenSteps`. -/
lemma collatzClassicEvenSteps_def (f k : ℕ) :
    collatzClassicEvenSteps f k =
      ((Finset.range k).filter fun j ↦ Even (Nat.collatzClassicStep^[j] f)).card :=
  rfl

@[simp, grind =]
theorem collatzClassicEvenSteps_zero (f : ℕ) : collatzClassicEvenSteps f 0 = 0 := by
  simp [collatzClassicEvenSteps_def]

/-- One-step recurrence for `Nat.collatzClassicEvenSteps`. -/
theorem collatzClassicEvenSteps_succ (f k : ℕ) :
    collatzClassicEvenSteps f (k + 1) =
      collatzClassicEvenSteps f k + if Even (Nat.collatzClassicStep^[k] f) then 1 else 0 := by
  rw [collatzClassicEvenSteps_def, collatzClassicEvenSteps_def, Finset.range_add_one,
    Finset.filter_insert]
  split_ifs with hev
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-- Monotonicity of `Nat.collatzClassicEvenSteps` in the step count. -/
theorem collatzClassicEvenSteps_mono {f j k : ℕ} (hjk : j ≤ k) :
    collatzClassicEvenSteps f j ≤ collatzClassicEvenSteps f k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih =>
    rw [collatzClassicEvenSteps_succ]
    omega

/-- Upper bound `collatzClassicEvenSteps f k ≤ k`. -/
theorem collatzClassicEvenSteps_le (f k : ℕ) : collatzClassicEvenSteps f k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [collatzClassicEvenSteps_succ]
    split_ifs <;> omega

/-- Additive decomposition of `Nat.collatzClassicEvenSteps` across `a + b` steps. -/
theorem collatzClassicEvenSteps_add (f a b : ℕ) :
    collatzClassicEvenSteps f (a + b) =
      collatzClassicEvenSteps f a + collatzClassicEvenSteps (Nat.collatzClassicStep^[a] f) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, collatzClassicEvenSteps_succ, collatzClassicEvenSteps_succ, ih,
      Nat.add_comm a b, Function.iterate_add_apply]
    ring

/-- The classical Collatz total stopping time of `C`: the least `k` such that
`Nat.collatzClassicStep^[k] C = 1`, or `0` if `1` is never reached. -/
noncomputable def collatzClassicTotalStoppingTime (C : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, Nat.collatzClassicStep^[k] C = 1 then Nat.find h else 0

/-- Definitional unfolding of `Nat.collatzClassicTotalStoppingTime`. -/
lemma collatzClassicTotalStoppingTime_def (C : ℕ) :
    collatzClassicTotalStoppingTime C = by
      classical
      exact if h : ∃ k : ℕ, Nat.collatzClassicStep^[k] C = 1 then Nat.find h else 0 :=
  rfl

/-- Classical total stopping time of `1` equals `0`. -/
@[simp, grind =]
theorem collatzClassicTotalStoppingTime_one : collatzClassicTotalStoppingTime 1 = 0 := by
  classical
  have h : ∃ k : ℕ, Nat.collatzClassicStep^[k] 1 = 1 := ⟨0, rfl⟩
  rw [collatzClassicTotalStoppingTime_def]
  simp only [h, ↓reduceDIte]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' h rfl)

private lemma iterate_collatzClassicStep_two_pow_sub_local {k j : ℕ} (hj : j ≤ k) :
    Nat.collatzClassicStep^[j] (2 ^ k) = 2 ^ (k - j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hsub : k - j = (k - (j + 1)) + 1 := by omega
    rw [hsub, pow_succ', Nat.collatzClassicStep_two_mul]

private lemma le_two_pow_mul_iterate_collatzClassicStep (n k : ℕ) :
    n ≤ 2 ^ k * Nat.collatzClassicStep^[k] n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc]
    refine ih.trans (Nat.mul_le_mul_left _ ?_)
    rcases Nat.even_or_odd (Nat.collatzClassicStep^[k] n) with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [Nat.collatzClassicStep_of_even ⟨t, ht⟩]
      omega
    · rw [Nat.collatzClassicStep_of_odd ⟨t, ht⟩]
      omega

/-- Classical total stopping time of `2^k` equals `k`. -/
@[simp, grind =]
theorem collatzClassicTotalStoppingTime_two_pow (k : ℕ) :
    collatzClassicTotalStoppingTime (2 ^ k) = k := by
  classical
  have hk : Nat.collatzClassicStep^[k] (2 ^ k) = 1 := by
    simpa using iterate_collatzClassicStep_two_pow_sub_local (le_rfl : k ≤ k)
  have hex : ∃ m : ℕ, Nat.collatzClassicStep^[m] (2 ^ k) = 1 := ⟨k, hk⟩
  rw [collatzClassicTotalStoppingTime_def]
  simp only [hex, ↓reduceDIte]
  refine le_antisymm (Nat.find_min' hex hk) ?_
  have hbound := le_two_pow_mul_iterate_collatzClassicStep (2 ^ k) (Nat.find hex)
  rw [Nat.find_spec hex, mul_one] at hbound
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hbound

/-- Reaching `1` at `collatzClassicTotalStoppingTime C` whenever `1 ≤ C` and `CollatzTerminates C`.
-/
theorem iterate_collatzClassicTotalStoppingTime {C : ℕ} (hC : 1 ≤ C)
    (hterm : CollatzTerminates C) :
    Nat.collatzClassicStep^[collatzClassicTotalStoppingTime C] C = 1 := by
  classical
  have hex : ∃ k : ℕ, Nat.collatzClassicStep^[k] C = 1 :=
    (collatzTerminates_iff_classic hC).mp hterm
  rw [collatzClassicTotalStoppingTime_def]
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-! ### 2. Terras–Garner Stopping-Time Coincidence Conjecture -/

/-- **The Terras–Garner Stopping-Time Coincidence Conjecture** (R. Terras, *Acta Arith.* **30**
(1976), 241–252; L. E. Garner, *Proc. Amer. Math. Soc.* **82** (1981), 19–22): for every integer
`f ≥ 2` having a finite classical stopping time `S = collatzClassicStoppingTime f ≥ 1`, every
intermediate prefix `1 ≤ j < S` satisfies `2 ^ E_j(f) ≤ 3 ^ (j - E_j(f))`, where
`E_j(f) = collatzClassicEvenSteps f j`. Equivalently, the stopping time `σ(f)` coincides with the
coefficient stopping time `σ_∞(f)`, so every residue class `2^b * n + f` (`b ≥ E_S(f)`) has exact
stopping time `S`. -/
def TerrasGarnerStoppingTimeConjecture : Prop :=
  ∀ f : ℕ, 2 ≤ f → 1 ≤ collatzClassicStoppingTime' f →
    ∀ j : ℕ, 1 ≤ j → j < collatzClassicStoppingTime' f →
      2 ^ collatzClassicEvenSteps f j ≤ 3 ^ (j - collatzClassicEvenSteps f j)

/-- Definitional unfolding of `Nat.TerrasGarnerStoppingTimeConjecture`. -/
lemma terrasGarnerStoppingTimeConjecture_def :
    TerrasGarnerStoppingTimeConjecture =
      (∀ f : ℕ, 2 ≤ f → 1 ≤ collatzClassicStoppingTime' f →
        ∀ j : ℕ, 1 ≤ j → j < collatzClassicStoppingTime' f →
          2 ^ collatzClassicEvenSteps f j ≤ 3 ^ (j - collatzClassicEvenSteps f j)) :=
  rfl

/-- Unfolding characterization of `Nat.TerrasGarnerStoppingTimeConjecture`. -/
@[simp, grind =]
theorem terrasGarnerStoppingTimeConjecture_iff :
    TerrasGarnerStoppingTimeConjecture ↔
      ∀ f : ℕ, 2 ≤ f → 1 ≤ collatzClassicStoppingTime' f →
        ∀ j : ℕ, 1 ≤ j → j < collatzClassicStoppingTime' f →
          2 ^ collatzClassicEvenSteps f j ≤ 3 ^ (j - collatzClassicEvenSteps f j) :=
  Iff.rfl

private theorem iterate_collatzClassicStep_two_pow_mul_add_aux {f b k : ℕ}
    (hb : ∀ j : ℕ, j < k → collatzClassicEvenSteps f j < b) (n : ℕ) :
    Nat.collatzClassicStep^[k] (2 ^ b * n + f) =
      3 ^ (k - collatzClassicEvenSteps f k) * 2 ^ (b - collatzClassicEvenSteps f k) * n +
        Nat.collatzClassicStep^[k] f := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb' : ∀ j : ℕ, j < k → collatzClassicEvenSteps f j < b := fun j hj ↦ hb j (by omega)
    have hbk : collatzClassicEvenSteps f k < b := hb k (by omega)
    have ih_eq := ih hb'
    set e := collatzClassicEvenSteps f k
    have hek : e ≤ k := collatzClassicEvenSteps_le f k
    have hpow : 2 ^ (b - e) = 2 * 2 ^ (b - (e + 1)) := by
      rw [show b - e = (b - (e + 1)) + 1 by omega, pow_succ']
    set M := 3 ^ (k - e) * 2 ^ (b - (e + 1)) * n
    have hstate : Nat.collatzClassicStep^[k] (2 ^ b * n + f) =
        2 * M + Nat.collatzClassicStep^[k] f := by
      rw [ih_eq, hpow]
      dsimp [M]
      ring
    have hpar_k : Even (Nat.collatzClassicStep^[k] (2 ^ b * n + f)) ↔
        Even (Nat.collatzClassicStep^[k] f) := by
      rw [hstate, Nat.even_add]
      simp [even_two_mul M]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' Nat.collatzClassicStep k f,
      collatzClassicEvenSteps_succ]
    change Nat.collatzClassicStep (Nat.collatzClassicStep^[k] (2 ^ b * n + f)) =
      3 ^ (k + 1 - (e + if Even (Nat.collatzClassicStep^[k] f) then 1 else 0)) *
        2 ^ (b - (e + if Even (Nat.collatzClassicStep^[k] f) then 1 else 0)) * n +
        Nat.collatzClassicStep (Nat.collatzClassicStep^[k] f)
    rcases Nat.even_or_odd (Nat.collatzClassicStep^[k] f) with hev | hodd
    · have hev' : Even (Nat.collatzClassicStep^[k] (2 ^ b * n + f)) := hpar_k.2 hev
      simp only [hev, ↓reduceIte]
      rw [Nat.collatzClassicStep_of_even hev', Nat.collatzClassicStep_of_even hev, hstate,
        show k + 1 - (e + 1) = k - e by omega]
      rcases hev with ⟨t, ht⟩
      rw [ht]
      have : (2 * M + (t + t)) / 2 = M + t := by omega
      have : (t + t) / 2 = t := by omega
      omega
    · have hn_ev : ¬ Even (Nat.collatzClassicStep^[k] f) := Nat.not_even_iff_odd.2 hodd
      have hodd' : Odd (Nat.collatzClassicStep^[k] (2 ^ b * n + f)) :=
        Nat.not_even_iff_odd.1 (fun h ↦ hn_ev (hpar_k.1 h))
      simp only [hn_ev, ↓reduceIte, Nat.add_zero]
      rw [Nat.collatzClassicStep_of_odd hodd', Nat.collatzClassicStep_of_odd hodd, ih_eq,
        show k + 1 - e = (k - e) + 1 by omega, pow_succ']
      ring

private lemma even_pred_collatzClassicStoppingTime {f S : ℕ}
    (hS : collatzClassicStoppingTime' f = S) (hSpos : 1 ≤ S) :
    Even (Nat.collatzClassicStep^[S - 1] f) := by
  obtain ⟨k, rfl⟩ : ∃ k, S = k + 1 := ⟨S - 1, (Nat.sub_add_cancel hSpos).symm⟩
  rw [Nat.add_sub_cancel]
  have hlt : Nat.collatzClassicStep^[k + 1] f < f := by
    rw [← hS]
    exact iterate_collatzClassicStoppingTime_lt (hS ▸ hSpos)
  by_contra hnev
  have hodd : Odd (Nat.collatzClassicStep^[k] f) := Nat.not_even_iff_odd.1 hnev
  have hstep : Nat.collatzClassicStep^[k + 1] f = 3 * Nat.collatzClassicStep^[k] f + 1 := by
    rw [Function.iterate_succ_apply', Nat.collatzClassicStep_of_odd hodd]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [Nat.zero_add, Function.iterate_zero_apply] at hstep hlt
    omega
  · have hge : f ≤ Nat.collatzClassicStep^[k] f :=
      le_iterate_of_lt_collatzClassicStoppingTime hkpos (by rw [hS]; omega)
    omega

private lemma three_pow_le_two_pow_classic_iterate (f k : ℕ) :
    3 ^ (k - collatzClassicEvenSteps f k) * f ≤
      2 ^ (collatzClassicEvenSteps f k) * Nat.collatzClassicStep^[k] f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', collatzClassicEvenSteps_succ]
    set e := collatzClassicEvenSteps f k
    have hek : e ≤ k := collatzClassicEvenSteps_le f k
    change 3 ^ (k - e) * f ≤ 2 ^ e * Nat.collatzClassicStep^[k] f at ih
    rcases Nat.even_or_odd (Nat.collatzClassicStep^[k] f) with hev | hodd
    · simp only [hev, ↓reduceIte]
      rw [Nat.collatzClassicStep_of_even hev, show k + 1 - (e + 1) = k - e by omega, pow_succ']
      rcases hev with ⟨t, ht⟩
      rw [ht] at ih ⊢
      have hdiv : 2 * ((t + t) / 2) = t + t := by omega
      calc
        3 ^ (k - e) * f ≤ 2 ^ e * (t + t) := ih
        _ = 2 ^ e * (2 * ((t + t) / 2)) := by rw [hdiv]
        _ = 2 * 2 ^ e * ((t + t) / 2) := by ring
    · have hnev : ¬ Even (Nat.collatzClassicStep^[k] f) := Nat.not_even_iff_odd.2 hodd
      simp only [hnev, ↓reduceIte, Nat.add_zero]
      rw [Nat.collatzClassicStep_of_odd hodd, show k + 1 - e = (k - e) + 1 by omega, pow_succ']
      nlinarith [Nat.one_le_two_pow (n := e)]

/-- Unconditional upper bound on the classical stopping time of a composite form `2^b * n + f`
(`b ≥ collatzClassicEvenSteps f S`, where `S = collatzClassicStoppingTime f ≥ 1`). -/
theorem collatzClassicStoppingTime_two_pow_mul_add_le {f S E b : ℕ}
    (hS : collatzClassicStoppingTime' f = S) (hSpos : 1 ≤ S)
    (hE : collatzClassicEvenSteps f S = E) (hb : E ≤ b) (n : ℕ) :
    1 ≤ collatzClassicStoppingTime' (2 ^ b * n + f) ∧
      collatzClassicStoppingTime' (2 ^ b * n + f) ≤ S ∧
      Nat.collatzClassicStep^[S] (2 ^ b * n + f) =
        3 ^ (S - E) * 2 ^ (b - E) * n + Nat.collatzClassicStep^[S] f := by
  have hev_pred := even_pred_collatzClassicStoppingTime hS hSpos
  have hE_pred : collatzClassicEvenSteps f (S - 1) + 1 = E := by
    rw [← hE, show S = (S - 1) + 1 by omega, collatzClassicEvenSteps_succ]
    simp [hev_pred]
  have hb_lt : ∀ j : ℕ, j < S → collatzClassicEvenSteps f j < b := by
    intro j hj
    have hmono := collatzClassicEvenSteps_mono (f := f) (show j ≤ S - 1 by omega)
    omega
  have htr := iterate_collatzClassicStep_two_pow_mul_add_aux hb_lt n
  rw [hE] at htr
  have hlt_f : Nat.collatzClassicStep^[S] f < f := by
    rw [← hS]
    exact iterate_collatzClassicStoppingTime_lt (hS ▸ hSpos)
  have h32 : 3 ^ (S - E) < 2 ^ E := by
    have hbound := three_pow_le_two_pow_classic_iterate f S
    rw [hE] at hbound
    have hmul_lt : 2 ^ E * Nat.collatzClassicStep^[S] f < 2 ^ E * f :=
      Nat.mul_lt_mul_of_pos_left hlt_f (Nat.two_pow_pos E)
    nlinarith
  have hcoeff : 3 ^ (S - E) * 2 ^ (b - E) ≤ 2 ^ b := by
    have hsplit : 2 ^ b = 2 ^ E * 2 ^ (b - E) := by
      rw [← pow_add, Nat.add_sub_of_le hb]
    rw [hsplit]
    exact Nat.mul_le_mul_right _ (le_of_lt h32)
  have hdec : Nat.collatzClassicStep^[S] (2 ^ b * n + f) < 2 ^ b * n + f := by
    rw [htr]
    nlinarith
  rcases collatzClassicStoppingTime_le_of_iterate_lt hSpos hdec with ⟨h1, h2⟩
  exact ⟨h1, h2, htr⟩

/-- Exact composite-form stopping-time invariance under intermediate coefficient dominance
`2 ^ E_j(f) ≤ 3 ^ (j - E_j(f))` for `1 ≤ j < S`. -/
theorem collatzClassicStoppingTime_two_pow_mul_add_of_dominance {f S E b : ℕ}
    (hS : collatzClassicStoppingTime' f = S) (hSpos : 1 ≤ S)
    (hE : collatzClassicEvenSteps f S = E) (hb : E ≤ b)
    (hdom : ∀ j : ℕ, 1 ≤ j → j < S →
      2 ^ collatzClassicEvenSteps f j ≤ 3 ^ (j - collatzClassicEvenSteps f j))
    (n : ℕ) :
    collatzClassicStoppingTime' (2 ^ b * n + f) = S ∧
      Nat.collatzClassicStep^[S] (2 ^ b * n + f) =
        3 ^ (S - E) * 2 ^ (b - E) * n + Nat.collatzClassicStep^[S] f := by
  have hle := collatzClassicStoppingTime_two_pow_mul_add_le hS hSpos hE hb n
  have hev_pred := even_pred_collatzClassicStoppingTime hS hSpos
  have hE_pred : collatzClassicEvenSteps f (S - 1) + 1 = E := by
    rw [← hE, show S = (S - 1) + 1 by omega, collatzClassicEvenSteps_succ]
    simp [hev_pred]
  have hb_lt : ∀ j : ℕ, j < S → collatzClassicEvenSteps f j < b := by
    intro j hj
    have hmono := collatzClassicEvenSteps_mono (f := f) (show j ≤ S - 1 by omega)
    omega
  refine ⟨?_, hle.2.2⟩
  apply collatzClassicStoppingTime_eq_iff' hSpos
  · rw [hle.2.2]
    have hlt_f : Nat.collatzClassicStep^[S] f < f := by
      rw [← hS]
      exact iterate_collatzClassicStoppingTime_lt (hS ▸ hSpos)
    have hbound := three_pow_le_two_pow_classic_iterate f S
    rw [hE] at hbound
    have hmul_lt : 2 ^ E * Nat.collatzClassicStep^[S] f < 2 ^ E * f :=
      Nat.mul_lt_mul_of_pos_left hlt_f (Nat.two_pow_pos E)
    have h32 : 3 ^ (S - E) < 2 ^ E := by nlinarith
    have hsplit : 2 ^ b = 2 ^ E * 2 ^ (b - E) := by
      rw [← pow_add, Nat.add_sub_of_le hb]
    have hcoeff : 3 ^ (S - E) * 2 ^ (b - E) * n ≤ 2 ^ E * 2 ^ (b - E) * n :=
      Nat.mul_le_mul_right n (Nat.mul_le_mul_right _ (le_of_lt h32))
    rw [hsplit]
    omega
  · intro j hj1 hjlt
    have hb_j : ∀ i : ℕ, i < j → collatzClassicEvenSteps f i < b := fun i hi ↦ hb_lt i (by omega)
    have htr_j := iterate_collatzClassicStep_two_pow_mul_add_aux hb_j n
    have hge_f : f ≤ Nat.collatzClassicStep^[j] f :=
      le_iterate_of_lt_collatzClassicStoppingTime hj1 (hS ▸ hjlt)
    have hej_le : collatzClassicEvenSteps f j ≤ b := le_of_lt (hb_lt j hjlt)
    have hsplit :
        2 ^ b = 2 ^ collatzClassicEvenSteps f j * 2 ^ (b - collatzClassicEvenSteps f j) := by
      rw [← pow_add, Nat.add_sub_of_le hej_le]
    have hdom_j := hdom j hj1 hjlt
    have hmul : 2 ^ collatzClassicEvenSteps f j * 2 ^ (b - collatzClassicEvenSteps f j) * n ≤
        3 ^ (j - collatzClassicEvenSteps f j) * 2 ^ (b - collatzClassicEvenSteps f j) * n :=
      Nat.mul_le_mul_right n (Nat.mul_le_mul_right _ hdom_j)
    rw [htr_j, hsplit]
    omega

/-- Equivalence between `Nat.TerrasGarnerStoppingTimeConjecture` and universal composite-class
stopping-time invariance for all `f ≥ 2` and
`b ≥ collatzClassicEvenSteps f (collatzClassicStoppingTime f)`. -/
theorem terrasGarnerStoppingTimeConjecture_iff_composite_invariance :
    TerrasGarnerStoppingTimeConjecture ↔
      ∀ f b : ℕ, 2 ≤ f → 1 ≤ collatzClassicStoppingTime' f →
        collatzClassicEvenSteps f (collatzClassicStoppingTime' f) ≤ b →
        ∀ n : ℕ, collatzClassicStoppingTime' (2 ^ b * n + f) = collatzClassicStoppingTime' f := by
  constructor
  · intro hconj f b hf2 hSpos hb n
    exact (collatzClassicStoppingTime_two_pow_mul_add_of_dominance rfl hSpos rfl hb
      (hconj f hf2 hSpos) n).1
  · intro hinv f hf2 hSpos j hj1 hjlt
    set S := collatzClassicStoppingTime' f
    set E := collatzClassicEvenSteps f S
    have hev_pred : Even (Nat.collatzClassicStep^[S - 1] f) :=
      even_pred_collatzClassicStoppingTime rfl hSpos
    have hE_pred : collatzClassicEvenSteps f (S - 1) + 1 = E := by
      change collatzClassicEvenSteps f (S - 1) + 1 = collatzClassicEvenSteps f S
      rw [show S = (S - 1) + 1 by omega, collatzClassicEvenSteps_succ]
      simp [hev_pred]
    have hb_j : ∀ i : ℕ, i < j → collatzClassicEvenSteps f i < E := by
      intro i hi
      have hmono := collatzClassicEvenSteps_mono (f := f) (show i ≤ S - 1 by omega)
      omega
    by_contra hgt
    push Not at hgt
    have hej_le : collatzClassicEvenSteps f j ≤ E := by
      have hmono := collatzClassicEvenSteps_mono (f := f) (show j ≤ S - 1 by omega)
      omega
    have hpos_pow : 1 ≤ 2 ^ (E - collatzClassicEvenSteps f j) := Nat.one_le_two_pow
    have hsplit : 2 ^ E =
        2 ^ collatzClassicEvenSteps f j * 2 ^ (E - collatzClassicEvenSteps f j) := by
      rw [← pow_add, Nat.add_sub_of_le hej_le]
    have hmul_coeff :
        3 ^ (j - collatzClassicEvenSteps f j) * 2 ^ (E - collatzClassicEvenSteps f j) + 1 ≤
          2 ^ E := by
      have hmul : 3 ^ (j - collatzClassicEvenSteps f j) * 2 ^ (E - collatzClassicEvenSteps f j) <
          2 ^ collatzClassicEvenSteps f j * 2 ^ (E - collatzClassicEvenSteps f j) :=
        Nat.mul_lt_mul_of_pos_right hgt (Nat.two_pow_pos _)
      omega
    set n := Nat.collatzClassicStep^[j] f + 1
    have htr := iterate_collatzClassicStep_two_pow_mul_add_aux (b := E) hb_j n
    have hlt_n : Nat.collatzClassicStep^[j] f < f + n := by
      dsimp [n]
      omega
    have hmul_n :
        (3 ^ (j - collatzClassicEvenSteps f j) * 2 ^ (E - collatzClassicEvenSteps f j) + 1) * n ≤
          2 ^ E * n :=
      Nat.mul_le_mul_right n hmul_coeff
    have hdec : Nat.collatzClassicStep^[j] (2 ^ E * n + f) < 2 ^ E * n + f := by
      rw [htr]
      nlinarith
    have hle := (collatzClassicStoppingTime_le_of_iterate_lt hj1 hdec).2
    have heq := hinv f E hf2 hSpos le_rfl n
    change collatzClassicStoppingTime' (2 ^ E * n + f) = S at heq
    omega

/-! ### 3. Maximum Cascade Starts and Trümper's Reverse-Cascade Conjecture -/

/-- The standard-form exponent `p` of the Maximum Cascade Start (MCS) of `y`, computed via the
`3`-adic valuation of `2 * y + 1`. -/
noncomputable def mcsExponent (y : ℕ) : ℕ :=
  multiplicity 3 (2 * y + 1) + 1

/-- Definitional unfolding of `Nat.mcsExponent`. -/
lemma mcsExponent_def (y : ℕ) :
    mcsExponent y = multiplicity 3 (2 * y + 1) + 1 :=
  rfl

/-- Every Maximum Cascade Start exponent is at least `1`. -/
theorem one_le_mcsExponent (y : ℕ) : 1 ≤ mcsExponent y := by
  rw [mcsExponent_def]
  omega

/-- The standard-form index `n` of the Maximum Cascade Start (MCS) of `y`. -/
def mcsIndex (y : ℕ) : ℕ :=
  ((2 * y + 1).divMaxPow 3 - 1) / 2

/-- Definitional unfolding of `Nat.mcsIndex`. -/
lemma mcsIndex_def (y : ℕ) :
    mcsIndex y = ((2 * y + 1).divMaxPow 3 - 1) / 2 :=
  rfl

/-- Exact `3`-adic factorization `3^(mcsExponent y - 1) * (2 * mcsIndex y + 1) = 2 * y + 1`. -/
theorem three_pow_mcsExponent_sub_one_mul (y : ℕ) :
    3 ^ (mcsExponent y - 1) * (2 * mcsIndex y + 1) = 2 * y + 1 := by
  rw [mcsExponent_def, Nat.add_sub_cancel, mcsIndex_def]
  have hfac := Nat.pow_multiplicity_mul_divMaxPow 3 (2 * y + 1)
  have hodd : Odd ((2 * y + 1).divMaxPow 3) := by
    rcases Nat.even_or_odd ((2 * y + 1).divMaxPow 3) with hev | hodd
    · have h2 : 2 ∣ 2 * y + 1 := by
        rw [← hfac]
        exact dvd_mul_of_dvd_right (even_iff_two_dvd.1 hev) _
      omega
    · exact hodd
  have hodd_eq :
      2 * (((2 * y + 1).divMaxPow 3 - 1) / 2) + 1 = (2 * y + 1).divMaxPow 3 := by
    rcases hodd with ⟨t, ht⟩
    omega
  rw [hodd_eq]
  exact hfac

/-- The Maximum Cascade Start (MCS) of `y`: the unique standard-form number
`2^p * n + 2^(p - 1) - 1` of maximum exponent `p = mcsExponent y` and minimum value whose
cascade terminates at `y`. -/
noncomputable def maxCascadeStart (y : ℕ) : ℕ :=
  2 ^ mcsExponent y * mcsIndex y + 2 ^ (mcsExponent y - 1) - 1

/-- Definitional unfolding of `Nat.maxCascadeStart`. -/
lemma maxCascadeStart_def (y : ℕ) :
    maxCascadeStart y = 2 ^ mcsExponent y * mcsIndex y + 2 ^ (mcsExponent y - 1) - 1 :=
  rfl

/-- Shifted product formula `maxCascadeStart y + 1 = 2^(mcsExponent y - 1) * (2 * mcsIndex y + 1)`.
-/
theorem maxCascadeStart_add_one (y : ℕ) :
    maxCascadeStart y + 1 = 2 ^ (mcsExponent y - 1) * (2 * mcsIndex y + 1) := by
  have hp : 1 ≤ mcsExponent y := one_le_mcsExponent y
  have hpow : 1 ≤ 2 ^ (mcsExponent y - 1) := Nat.one_le_two_pow
  have hsplit : 2 ^ mcsExponent y = 2 ^ (mcsExponent y - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ]
  rw [maxCascadeStart_def, Nat.sub_add_cancel (by omega), hsplit]
  ring

/-- When `3 ∤ 2 * y + 1` (equivalently `y % 3 ≠ 1`), the Maximum Cascade Start of `y` is simply
`2 * y`. -/
theorem maxCascadeStart_eq_two_mul {y : ℕ} (hy : ¬ 3 ∣ 2 * y + 1) :
    maxCascadeStart y = 2 * y := by
  have hfac := Nat.pow_multiplicity_mul_divMaxPow 3 (2 * y + 1)
  have hmult : multiplicity 3 (2 * y + 1) = 0 := by
    by_contra hne
    exact hy (hfac ▸ dvd_mul_of_dvd_left (dvd_pow_self 3 hne) _)
  have hdiv : (2 * y + 1).divMaxPow 3 = 2 * y + 1 := by
    rwa [hmult, pow_zero, one_mul] at hfac
  rw [maxCascadeStart_def, mcsExponent_def, mcsIndex_def, hmult, hdiv]
  simp only [Nat.zero_add, pow_one]
  omega

/-- Multiples of `3` remain multiples of `3` under `Nat.maxCascadeStart` (`mcs (3 * t) = 6 * t`).
-/
theorem three_dvd_maxCascadeStart_of_three_dvd {y : ℕ} (hy : 3 ∣ y) :
    3 ∣ maxCascadeStart y := by
  have hndvd : ¬ 3 ∣ 2 * y + 1 := by omega
  rw [maxCascadeStart_eq_two_mul hndvd]
  exact dvd_mul_of_dvd_right hy 2

/-- Iterating `Nat.maxCascadeStart` from a multiple of `3` yields multiples of `3` forever. -/
theorem three_dvd_iterate_maxCascadeStart {y : ℕ} (hy : 3 ∣ y) (k : ℕ) :
    3 ∣ maxCascadeStart^[k] y := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact three_dvd_maxCascadeStart_of_three_dvd ih

/-- At `y = 1`, `maxCascadeStart 1 = 1` (since `2 * 1 + 1 = 3^1 * 1`, so `mcsExponent 1 = 2` and
`mcsIndex 1 = 0`). -/
@[simp, grind =]
theorem maxCascadeStart_one : maxCascadeStart 1 = 1 := by
  have hmult : multiplicity 3 (2 * 1 + 1) = 1 := by
    rw [show 2 * 1 + 1 = 3 by rfl]
    exact multiplicity_self (by norm_num)
  have hdiv : (2 * 1 + 1).divMaxPow 3 = 1 := by
    have hfac := Nat.pow_multiplicity_mul_divMaxPow 3 (2 * 1 + 1)
    rw [hmult] at hfac
    omega
  rw [maxCascadeStart_def, mcsExponent_def, mcsIndex_def, hmult, hdiv]
  norm_num

/-- At `y = 2`, `maxCascadeStart 2 = 4`. -/
@[simp, grind =]
theorem maxCascadeStart_two : maxCascadeStart 2 = 4 :=
  maxCascadeStart_eq_two_mul (by decide)

/-- At `y = 4`, `maxCascadeStart 4 = 3` (since `2 * 4 + 1 = 3^2 * 1`). -/
@[simp, grind =]
theorem maxCascadeStart_four : maxCascadeStart 4 = 3 := by
  have hfac := Nat.pow_multiplicity_mul_divMaxPow 3 (2 * 4 + 1)
  have hndvd : ¬ 3 ∣ (2 * 4 + 1).divMaxPow 3 :=
    Nat.not_dvd_divMaxPow (by omega) (by omega)
  have hle : multiplicity 3 (2 * 4 + 1) ≤ 2 := by
    by_contra! hgt
    have hpow : 3 ^ 3 ≤ 3 ^ multiplicity 3 (2 * 4 + 1) := Nat.pow_le_pow_right (by omega) hgt
    have hpos : 1 ≤ (2 * 4 + 1).divMaxPow 3 :=
      Nat.pos_of_ne_zero (fun h0 ↦ hndvd (h0 ▸ dvd_zero 3))
    nlinarith
  have hne0 : multiplicity 3 (2 * 4 + 1) ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at hfac
    omega
  have hne1 : multiplicity 3 (2 * 4 + 1) ≠ 1 := by
    intro h1
    rw [h1, pow_one] at hfac
    omega
  have hmult : multiplicity 3 (2 * 4 + 1) = 2 := by omega
  have hdiv : (2 * 4 + 1).divMaxPow 3 = 1 := by
    rw [hmult] at hfac
    omega
  rw [maxCascadeStart_def, mcsExponent_def, mcsIndex_def, hmult, hdiv]
  norm_num

private lemma collatzStep_standardForm_local (k n : ℕ) :
    collatzStep (2 ^ (k + 2) * n + 2 ^ (k + 1) - 1) =
      2 ^ (k + 1) * (3 * n + 1) + 2 ^ k - 1 := by
  have hpow1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have hpow0 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h1 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  have hodd : Odd (2 ^ (k + 2) * n + 2 ^ (k + 1) - 1) := by
    refine ⟨2 ^ (k + 1) * n + 2 ^ k - 1, ?_⟩
    have hmul_odd : 2 ^ (k + 2) * n + 2 ^ (k + 1) = 2 * (2 ^ (k + 1) * n + 2 ^ k) := by
      rw [h1, h2]
      ring
    rw [hmul_odd]
    omega
  have hstep := two_mul_collatzStep_of_odd hodd
  have hge1 : 1 ≤ 2 ^ (k + 1) * (3 * n + 1) + 2 ^ k := by omega
  have hge2 : 1 ≤ 2 ^ (k + 2) * n + 2 ^ (k + 1) := by omega
  have heq : 2 * ((2 ^ (k + 1) * (3 * n + 1) + 2 ^ k - 1) + 1) =
      3 * ((2 ^ (k + 2) * n + 2 ^ (k + 1) - 1) + 1) := by
    rw [Nat.sub_add_cancel hge1, Nat.sub_add_cancel hge2, h1, h2]
    ring
  omega

private lemma collatzStep_iterate_standardForm_local (k n : ℕ) :
    2 * collatzStep^[k + 1] (2 ^ (k + 1) * n + 2 ^ k - 1) + 1 =
      3 ^ k * (2 * n + 1) := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.zero_add, pow_one, pow_zero, Function.iterate_one, Nat.add_sub_cancel,
      collatzStep_two_mul, one_mul]
  | succ k ih =>
    rw [Function.iterate_succ_apply, collatzStep_standardForm_local, ih (3 * n + 1), pow_succ']
    ring

/-- Forward Collatz descent along a Maximum Cascade Start: applying `mcsExponent y` compressed
Collatz steps to `maxCascadeStart y` recovers `y`. -/
theorem collatzStep_iterate_maxCascadeStart (y : ℕ) :
    collatzStep^[mcsExponent y] (maxCascadeStart y) = y := by
  have hmult : mcsExponent y = multiplicity 3 (2 * y + 1) + 1 := rfl
  have hmcs : maxCascadeStart y =
      2 ^ (multiplicity 3 (2 * y + 1) + 1) * mcsIndex y + 2 ^ multiplicity 3 (2 * y + 1) - 1 := by
    rw [maxCascadeStart_def, mcsExponent_def, Nat.add_sub_cancel]
  have hit := collatzStep_iterate_standardForm_local (multiplicity 3 (2 * y + 1)) (mcsIndex y)
  have hfac := three_pow_mcsExponent_sub_one_mul y
  rw [mcsExponent_def, Nat.add_sub_cancel] at hfac
  rw [hmult, hmcs]
  omega

/-- Every positive iterate `maxCascadeStart^[k] y` (`1 ≤ k`) reaches `y` in `m ≥ 1` steps under
`PaperLib.Nat.collatzStep`. -/
theorem exists_iterate_collatzStep_eq_of_iterate_maxCascadeStart (y : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ m : ℕ, 1 ≤ m ∧ collatzStep^[m] (maxCascadeStart^[k] y) = y := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨mcsExponent y, one_le_mcsExponent y,
      by simpa using collatzStep_iterate_maxCascadeStart y⟩
  | succ k hk ih =>
    obtain ⟨m, hm1, hm⟩ := ih
    refine ⟨m + mcsExponent (maxCascadeStart^[k] y), by omega, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply',
      collatzStep_iterate_maxCascadeStart, hm]

/-- Any periodic cycle of `Nat.maxCascadeStart` on integers `y ≥ 2` not divisible by `3` produces
a non-terminating Collatz cycle (`y ≥ 3`), refuting `PaperLib.Nat.CollatzConjecture`. -/
theorem not_collatzConjecture_of_maxCascadeStart_cycle {y k : ℕ} (hy2 : 2 ≤ y) (hy3 : ¬ 3 ∣ y)
    (hk : 1 ≤ k) (hcyc : maxCascadeStart^[k] y = y) :
    ¬ CollatzConjecture := by
  have hy_ne_two : y ≠ 2 := by
    rintro rfl
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [Function.iterate_one, maxCascadeStart_two] at hcyc
      omega
    · obtain ⟨j, hj⟩ : ∃ j, k = j + 2 := ⟨k - 2, (Nat.sub_add_cancel hk2).symm⟩
      have h3 : 3 ∣ maxCascadeStart^[k] 2 := by
        rw [hj, Function.iterate_add_apply, Function.iterate_succ_apply', Function.iterate_one,
          maxCascadeStart_two, maxCascadeStart_four]
        exact three_dvd_iterate_maxCascadeStart (dvd_refl 3) j
      rw [hcyc] at h3
      exact hy3 h3
  have hy3_le : 3 ≤ y := by omega
  obtain ⟨m, hm1, hm⟩ := exists_iterate_collatzStep_eq_of_iterate_maxCascadeStart y hk
  rw [hcyc] at hm
  have hper : ∀ t : ℕ, collatzStep^[t * m] y = y := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul, Function.iterate_add_apply, hm, ih]
  intro hCC
  obtain ⟨r, hr⟩ := CollatzConjecture.terminates hCC (by omega : 1 ≤ y)
  have hle : r ≤ r * m := Nat.le_mul_of_pos_right r hm1
  have hy_orbit : y = collatzStep^[r * m - r] 1 := by
    calc
      y = collatzStep^[r * m] y := (hper r).symm
      _ = collatzStep^[r * m - r + r] y := by rw [Nat.sub_add_cancel hle]
      _ = collatzStep^[r * m - r] (collatzStep^[r] y) := Function.iterate_add_apply ..
      _ = collatzStep^[r * m - r] 1 := by rw [hr]
  rw [collatzStep_iterate_one] at hy_orbit
  split_ifs at hy_orbit <;> omega

/-- Under `PaperLib.Nat.CollatzConjecture`, `Nat.maxCascadeStart` has no nontrivial cycles on
`{y ≥ 2 | ¬ 3 ∣ y}`. -/
theorem CollatzConjecture.no_maxCascadeStart_cycle (hCC : CollatzConjecture) {y k : ℕ}
    (hy2 : 2 ≤ y) (hy3 : ¬ 3 ∣ y) (hk : 1 ≤ k) :
    maxCascadeStart^[k] y ≠ y :=
  fun hcyc ↦ not_collatzConjecture_of_maxCascadeStart_cycle hy2 hy3 hk hcyc hCC

/-- Predicate that iterating `Nat.maxCascadeStart` starting from `y` eventually reaches a
multiple of `3`. -/
def HasPrimaryMCS (y : ℕ) : Prop :=
  ∃ k : ℕ, 3 ∣ maxCascadeStart^[k] y

/-- Definitional unfolding of `Nat.HasPrimaryMCS`. -/
lemma hasPrimaryMCS_def (y : ℕ) :
    HasPrimaryMCS y = ∃ k : ℕ, 3 ∣ maxCascadeStart^[k] y :=
  rfl

/-- Unfolding characterization of `Nat.HasPrimaryMCS`. -/
@[simp, grind =]
theorem hasPrimaryMCS_iff (y : ℕ) :
    HasPrimaryMCS y ↔ ∃ k : ℕ, 3 ∣ maxCascadeStart^[k] y :=
  Iff.rfl

/-- `y = 1` does not satisfy `Nat.HasPrimaryMCS`, because `maxCascadeStart 1 = 1` is a fixed
point not divisible by `3`. -/
theorem not_hasPrimaryMCS_one : ¬ HasPrimaryMCS 1 := by
  rintro ⟨k, hk⟩
  rw [Function.iterate_fixed maxCascadeStart_one k] at hk
  omega

/-- Positive witness at `y = 2`: `maxCascadeStart^[2] 2 = 3`, so `HasPrimaryMCS 2`. -/
theorem hasPrimaryMCS_two : HasPrimaryMCS 2 :=
  ⟨2, by simp [Function.iterate_succ_apply']⟩

/-- The Primary Maximum Cascade Start (PMCS) of `y`: the first multiple of `3` reached by
iterating `Nat.maxCascadeStart` from `y` (or `0` if none exists). -/
noncomputable def primaryMCS (y : ℕ) : ℕ := by
  classical
  exact if h : HasPrimaryMCS y then maxCascadeStart^[Nat.find h] y else 0

/-- Definitional unfolding of `Nat.primaryMCS`. -/
lemma primaryMCS_def (y : ℕ) :
    primaryMCS y = by
      classical
      exact if h : HasPrimaryMCS y then maxCascadeStart^[Nat.find h] y else 0 :=
  rfl

/-- Positive evaluation at `y = 2`: `primaryMCS 2 = 3`. -/
@[simp, grind =]
theorem primaryMCS_two : primaryMCS 2 = 3 := by
  classical
  have h2 : HasPrimaryMCS 2 := hasPrimaryMCS_two
  have hfind : Nat.find h2 = 2 := by
    refine le_antisymm (Nat.find_min' h2 (by simp [Function.iterate_succ_apply'])) ?_
    by_contra! hlt
    have hspec := Nat.find_spec h2
    have hf : Nat.find h2 = 0 ∨ Nat.find h2 = 1 := by omega
    rcases hf with hf | hf
    · rw [hf, Function.iterate_zero_apply] at hspec
      omega
    · rw [hf, Function.iterate_one, maxCascadeStart_two] at hspec
      omega
  rw [primaryMCS_def, dite_eq_left h2, hfind]
  simp [Function.iterate_succ_apply']

/-- **Trümper's Reverse-Cascade Conjecture** (M. Trümper, *Handles, Hooks, and Scenarios: A fresh
Look at the Collatz Conjecture*, unrefereed arXiv preprint `arXiv:math/0612228v1` [math.GM], 2006):
iterating `Nat.maxCascadeStart` from every integer `y ≥ 2` not divisible by `3` eventually reaches
a multiple of `3` (the `y ≥ 2` guard excludes the fixed point `maxCascadeStart 1 = 1`).

Stated as an open Collatz-type conjecture predicate (never published in a peer-reviewed venue;
on `y ≡ 1 (mod 3)` the reverse-cascade step expands `w = 2 * y + 1 = 3^v * m` to
`2^(v + 1) * m - 1`, and by `Nat.CollatzConjecture.no_maxCascadeStart_cycle` any cycle on
`{y ≥ 2 | ¬ 3 ∣ y}` would refute `PaperLib.Nat.CollatzConjecture`). -/
def TrumperReverseCascadeConjecture : Prop :=
  ∀ y : ℕ, 2 ≤ y → ¬ 3 ∣ y → HasPrimaryMCS y

/-- Definitional unfolding of `Nat.TrumperReverseCascadeConjecture`. -/
lemma trumperReverseCascadeConjecture_def :
    TrumperReverseCascadeConjecture = (∀ y : ℕ, 2 ≤ y → ¬ 3 ∣ y → HasPrimaryMCS y) :=
  rfl

/-- Unfolding characterization of `Nat.TrumperReverseCascadeConjecture`. -/
@[simp, grind =]
theorem trumperReverseCascadeConjecture_iff :
    TrumperReverseCascadeConjecture ↔ ∀ y : ℕ, 2 ≤ y → ¬ 3 ∣ y → HasPrimaryMCS y :=
  Iff.rfl

end Nat
