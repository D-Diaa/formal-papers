module

public import PaperLib.NumberTheory.Collatz.StoppingTime
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Collatz Dynamics and Arithmetic Progressions of Stopping Times

This module extends `PaperLib.NumberTheory.Collatz.StoppingTime` with:

1. **Unbounded arithmetic progressions and classical $3n + 1$ stopping times (`namespace Nat`)**:
   `Nat.HasUnboundedArithProg`, `Nat.collatzClassicTerminates`, extended-natural
   `Nat.collatzClassicStoppingTime : ℕ → ℕ∞` with minimality and $\sigma_C(2^k) = k$, and the
   canonical open conjecture `Nat.CollatzPowerProgressionConjecture`.
2. **General iteration hitting time and polynomial Collatz map (`namespace Polynomial`)**:
   `Polynomial.collatzIterStoppingTime`, `Polynomial.collatzStep` ($f \mapsto (X+1)f - f(0)$
   when $f(0) \ne 0$, else $f / X$), `Polynomial.collatzTerminates`,
   `Polynomial.collatzStoppingTime`, `Polynomial.collatzStoppingTimeNat`,
   `Polynomial.IsCollatzPeriodic`, `Polynomial.IsCollatzPreperiodic`, and
   `Polynomial.collatzPreperiodicTime`.
3. **Degree-$d$ polynomials over $\mathbb{F}_2$ and average stopping time**:
   `Polynomial.f2DegFinset`, `Polynomial.f2CollatzMaxStoppingTime`,
   `Polynomial.f2CollatzAvgStoppingTime`, concrete evaluations at $d = 0, 1$, and the canonical
   open conjecture `Polynomial.F2CollatzAverageLinearConjecture`.

Every declaration in this module uses only standard Lean axioms (zero `sorry`, zero custom
axioms, zero `megatheorem`).

## Main declarations

- `Nat.HasUnboundedArithProg`, `Nat.hasUnboundedArithProg_linear`,
  `Nat.collatzClassicTerminates`, `Nat.collatzClassicTerminates_iff_collatzTerminates`,
  `Nat.collatzClassicStoppingTime`, `Nat.collatzClassicStoppingTime_two_pow`,
  `Nat.CollatzPowerProgressionConjecture`,
  `Nat.CollatzPowerProgressionConjecture.hasUnboundedArithProg`.
- `Polynomial.collatzIterStoppingTime`, `Polynomial.collatzIterStoppingTime_eq_iff`,
  `Polynomial.collatzIterStoppingTime_step_of_ne_one`,
  `Polynomial.collatzIterStoppingTime_iterate_le`,
  `Polynomial.collatzIterStoppingTime_iterate_eq_of_ne_one`.
- `Polynomial.collatzStep`, `Polynomial.collatzStep_X_mul`, `Polynomial.collatzTerminates`,
  `Polynomial.collatzStoppingTime`, `Polynomial.collatzStoppingTime_X_pow`,
  `Polynomial.collatzStoppingTimeNat`, `Polynomial.collatzStoppingTimeNat_X_pow`,
  `Polynomial.IsCollatzPeriodic`, `Polynomial.IsCollatzPreperiodic`,
  `Polynomial.collatzPreperiodicTime`.
- `Polynomial.f2DegFinset`, `Polynomial.mem_f2DegFinset`, `Polynomial.card_f2DegFinset`,
  `Polynomial.f2CollatzMaxStoppingTime`, `Polynomial.f2CollatzMaxStoppingTime_one`,
  `Polynomial.f2CollatzAvgStoppingTime`, `Polynomial.f2CollatzAvgStoppingTime_one`,
  `Polynomial.F2CollatzAverageLinearConjecture`.
-/

public section

namespace Nat

/-! ### 1. Unbounded Arithmetic Progressions and Classical Collatz Stopping Time -/

/-- A sequence `seq : ℕ → ℤ` has arbitrarily long finite arithmetic progressions of difference
`r : ℤ` if for every `m ≥ 1` there exists `ℓ` with `seq (ℓ + j) = seq ℓ + j * r` for `j < m`. -/
def HasUnboundedArithProg (seq : ℕ → ℤ) (r : ℤ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ ℓ : ℕ, ∀ j : ℕ, j < m → seq (ℓ + j) = seq ℓ + (j : ℤ) * r

lemma hasUnboundedArithProg_def (seq : ℕ → ℤ) (r : ℤ) :
    HasUnboundedArithProg seq r =
      (∀ m : ℕ, 1 ≤ m → ∃ ℓ : ℕ, ∀ j < m, seq (ℓ + j) = seq ℓ + (j : ℤ) * r) := by rfl

@[simp, grind =]
theorem hasUnboundedArithProg_iff (seq : ℕ → ℤ) (r : ℤ) :
    HasUnboundedArithProg seq r ↔
      ∀ m : ℕ, 1 ≤ m → ∃ ℓ : ℕ, ∀ j < m, seq (ℓ + j) = seq ℓ + (j : ℤ) * r := by rfl

/-- Any affine sequence `n ↦ c + n * r` contains unbounded arithmetic progressions of step `r`. -/
theorem hasUnboundedArithProg_linear (c r : ℤ) :
    HasUnboundedArithProg (fun n ↦ c + (n : ℤ) * r) r := by
  rw [hasUnboundedArithProg_iff]; exact fun m _ ↦ ⟨0, fun j _ ↦ by push_cast; ring⟩

/-- Termination predicate for the classical unaccelerated Collatz map `Nat.collatzClassicStep`. -/
def collatzClassicTerminates (n : ℕ) : Prop := ∃ k : ℕ, collatzClassicStep^[k] n = 1

lemma collatzClassicTerminates_def (n : ℕ) :
    collatzClassicTerminates n = (∃ k : ℕ, collatzClassicStep^[k] n = 1) := by rfl

@[simp, grind =]
theorem collatzClassicTerminates_iff (n : ℕ) :
    collatzClassicTerminates n ↔ ∃ k : ℕ, collatzClassicStep^[k] n = 1 := by rfl

/-- Equivalence between classical termination and shortcut termination on positive integers. -/
theorem collatzClassicTerminates_iff_collatzTerminates {n : ℕ} (hn : 1 ≤ n) :
    collatzClassicTerminates n ↔ CollatzTerminates n := by
  rw [collatzClassicTerminates_iff, collatzTerminates_iff_classic hn]

/-- Termination witness at `n = 1` for `Nat.collatzClassicTerminates`. -/
theorem collatzClassicTerminates_one : collatzClassicTerminates 1 :=
  (collatzClassicTerminates_iff 1).mpr ⟨0, rfl⟩

/-- Exact classical iterate on powers of two: `C^k(2^k) = 1`. -/
theorem iterate_collatzClassicStep_two_pow (k : ℕ) : collatzClassicStep^[k] (2 ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Function.iterate_succ_apply, collatzClassicStep_two_mul, ih]

/-- Every power of two terminates under `Nat.collatzClassicStep`. -/
theorem collatzClassicTerminates_two_pow (k : ℕ) : collatzClassicTerminates (2 ^ k) :=
  (collatzClassicTerminates_iff _).mpr ⟨k, iterate_collatzClassicStep_two_pow k⟩

/-- Negative sharpness witness: `0` does not terminate under `Nat.collatzClassicStep`. -/
theorem not_collatzClassicTerminates_zero : ¬ collatzClassicTerminates 0 := by
  rw [collatzClassicTerminates_iff]; rintro ⟨k, hk⟩
  have h0 : collatzClassicStep^[k] 0 = 0 := Function.iterate_fixed collatzClassicStep_zero k
  omega

/-- Extended total stopping time of `n` under `Nat.collatzClassicStep` (`⊤` if non-terminating). -/
noncomputable def collatzClassicStoppingTime (n : ℕ) : ℕ∞ := by
  classical exact
    if h : collatzClassicTerminates n then (Nat.find ((collatzClassicTerminates_iff n).mp h) : ℕ∞)
    else ⊤

lemma collatzClassicStoppingTime_def (n : ℕ) :
    collatzClassicStoppingTime n = by
      classical exact
        if h : collatzClassicTerminates n then
          (Nat.find ((collatzClassicTerminates_iff n).mp h) : ℕ∞) else ⊤ := by rfl

/-- Non-terminating inputs have classical stopping time `⊤`. -/
theorem collatzClassicStoppingTime_eq_top_of_not {n : ℕ} (h : ¬ collatzClassicTerminates n) :
    collatzClassicStoppingTime n = ⊤ := by
  classical rw [collatzClassicStoppingTime_def, dite_eq_right h]

/-- Finiteness characterization of `Nat.collatzClassicStoppingTime`. -/
theorem collatzClassicStoppingTime_ne_top_iff {n : ℕ} :
    collatzClassicStoppingTime n ≠ ⊤ ↔ collatzClassicTerminates n := by
  by_cases h : collatzClassicTerminates n
  · classical rw [collatzClassicStoppingTime_def, dite_eq_left h]
    exact ⟨fun _ ↦ h, fun _ ↦ WithTop.coe_ne_top⟩
  · rw [collatzClassicStoppingTime_eq_top_of_not h]
    exact ⟨fun ht ↦ absurd rfl ht, fun ht ↦ absurd ht h⟩

@[simp, grind =]
theorem collatzClassicStoppingTime_zero : collatzClassicStoppingTime 0 = ⊤ :=
  collatzClassicStoppingTime_eq_top_of_not not_collatzClassicTerminates_zero

@[simp, grind =]
theorem collatzClassicStoppingTime_one : collatzClassicStoppingTime 1 = 0 := by
  classical
  have h1 : collatzClassicTerminates 1 := collatzClassicTerminates_one
  rw [collatzClassicStoppingTime_def, dite_eq_left h1]
  have hfind : Nat.find ((collatzClassicTerminates_iff 1).mp h1) = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_le (n := 0) rfl)
  simp [hfind]

/-- Every classically terminating `n` reaches `1` at step
`(collatzClassicStoppingTime n).untopD 0`. -/
theorem iterate_collatzClassicStoppingTime {n : ℕ} (h : collatzClassicTerminates n) :
    collatzClassicStep^[(collatzClassicStoppingTime n).untopD 0] n = 1 := by
  classical
  rw [collatzClassicStoppingTime_def, dite_eq_left h]
  change collatzClassicStep^[(Nat.find ((collatzClassicTerminates_iff n).mp h) : ℕ∞).toNat] n = 1
  rw [ENat.toNat_natCast]
  exact Nat.find_spec ((collatzClassicTerminates_iff n).mp h)

/-- Strict minimality: steps `k < collatzClassicStoppingTime n` never reach `1`. -/
theorem lt_collatzClassicStoppingTime_ne_one {n k : ℕ}
    (hk : (k : ℕ∞) < collatzClassicStoppingTime n) : collatzClassicStep^[k] n ≠ 1 := by
  by_cases h : collatzClassicTerminates n
  · classical
    rw [collatzClassicStoppingTime_def, dite_eq_left h] at hk
    exact Nat.find_min ((collatzClassicTerminates_iff n).mp h) (WithTop.coe_lt_coe.mp hk)
  · exact fun heq ↦ h ((collatzClassicTerminates_iff n).mpr ⟨k, heq⟩)

/-- Upper bound by any hitting time: `C^k(n) = 1` implies `collatzClassicStoppingTime n ≤ k`. -/
theorem collatzClassicStoppingTime_le_of_iterate_eq_one {n k : ℕ}
    (hk : collatzClassicStep^[k] n = 1) : collatzClassicStoppingTime n ≤ k := by
  classical
  have h : collatzClassicTerminates n := (collatzClassicTerminates_iff n).mpr ⟨k, hk⟩
  rw [collatzClassicStoppingTime_def, dite_eq_left h]
  exact Nat.cast_le.mpr (Nat.find_le hk)

/-- Exact characterization of `Nat.collatzClassicStoppingTime n = k` for finite `k : ℕ`. -/
theorem collatzClassicStoppingTime_eq_iff {n : ℕ} (k : ℕ) :
    collatzClassicStoppingTime n = k ↔
      collatzClassicStep^[k] n = 1 ∧ ∀ j < k, collatzClassicStep^[j] n ≠ 1 := by
  constructor
  · intro h
    have hterm := collatzClassicStoppingTime_ne_top_iff.mp (by rw [h]; exact WithTop.coe_ne_top)
    have hit := iterate_collatzClassicStoppingTime hterm
    rw [h] at hit
    change collatzClassicStep^[((k : ℕ∞)).toNat] n = 1 at hit
    rw [ENat.toNat_natCast] at hit
    exact ⟨hit, fun j hj ↦ lt_collatzClassicStoppingTime_ne_one (h ▸ Nat.cast_lt.mpr hj)⟩
  · rintro ⟨hk, hmin⟩
    refine le_antisymm (collatzClassicStoppingTime_le_of_iterate_eq_one hk) ?_
    by_contra! hlt
    have hterm : collatzClassicTerminates n := (collatzClassicTerminates_iff n).mpr ⟨k, hk⟩
    let m := (collatzClassicStoppingTime n).toNat
    have hm : (m : ℕ∞) = collatzClassicStoppingTime n :=
      ENat.natCast_toNat (collatzClassicStoppingTime_ne_top_iff.mpr hterm)
    have hit := iterate_collatzClassicStoppingTime hterm
    rw [← hm] at hlt hit
    change collatzClassicStep^[((m : ℕ∞)).toNat] n = 1 at hit
    rw [ENat.toNat_natCast] at hit
    exact hmin m (Nat.cast_lt.mp hlt) hit

private theorem iterate_collatzClassicStep_two_pow_sub {k j : ℕ} (hj : j ≤ k) :
    collatzClassicStep^[j] (2 ^ k) = 2 ^ (k - j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsub : k - j = (k - (j + 1)) + 1 := by omega
    rw [Function.iterate_succ_apply', ih (by omega), hsub, pow_succ', collatzClassicStep_two_mul]

/-- Exact classical stopping time of powers of two: `collatzClassicStoppingTime (2 ^ k) = k`. -/
theorem collatzClassicStoppingTime_two_pow (k : ℕ) :
    collatzClassicStoppingTime (2 ^ k) = k := by
  rw [collatzClassicStoppingTime_eq_iff]
  refine ⟨iterate_collatzClassicStep_two_pow k, fun j hj ↦ ?_⟩
  rw [iterate_collatzClassicStep_two_pow_sub hj.le]
  have htwo : 2 ≤ 2 ^ (k - j) :=
    (by norm_num : (2 : ℕ) = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  omega

/-- **The Collatz Power-Progression Conjecture**: for all `a b : ℕ` and length `m ≥ 1`, there
exist `ℓ s₀ : ℕ` such that the classical Collatz stopping times of `(2^a * 3^b)^(ℓ + j) + 1` for
`j < m` form an arithmetic progression of common difference `a - b` starting at `s₀`.

Stated as a canonical standard Lean axioms `Prop` following Mathlib's `RiemannHypothesis` pattern.
-/
def CollatzPowerProgressionConjecture : Prop :=
  ∀ a b m : ℕ, 1 ≤ m → ∃ ℓ s₀ : ℕ, ∀ j : ℕ, j < m →
    ∃ s : ℕ, (s : ℤ) = (s₀ : ℤ) + (j : ℤ) * ((a : ℤ) - (b : ℤ)) ∧
      collatzClassicStoppingTime ((2 ^ a * 3 ^ b) ^ (ℓ + j) + 1) = (s : ℕ∞)

lemma collatzPowerProgressionConjecture_def :
    CollatzPowerProgressionConjecture =
      (∀ a b m : ℕ, 1 ≤ m → ∃ ℓ s₀ : ℕ, ∀ j : ℕ, j < m →
        ∃ s : ℕ, (s : ℤ) = (s₀ : ℤ) + (j : ℤ) * ((a : ℤ) - (b : ℤ)) ∧
          collatzClassicStoppingTime ((2 ^ a * 3 ^ b) ^ (ℓ + j) + 1) = (s : ℕ∞)) := by rfl

@[simp, grind =]
theorem collatzPowerProgressionConjecture_iff :
    CollatzPowerProgressionConjecture ↔
      ∀ a b m : ℕ, 1 ≤ m → ∃ ℓ s₀ : ℕ, ∀ j : ℕ, j < m →
        ∃ s : ℕ, (s : ℤ) = (s₀ : ℤ) + (j : ℤ) * ((a : ℤ) - (b : ℤ)) ∧
          collatzClassicStoppingTime ((2 ^ a * 3 ^ b) ^ (ℓ + j) + 1) = (s : ℕ∞) := by rfl

/-- Under `Nat.CollatzPowerProgressionConjecture`, the integer sequence
`n ↦ (collatzClassicStoppingTime ((2 ^ a * 3 ^ b) ^ n + 1)).untopD 0` has unbounded arithmetic
progressions of common difference `a - b`. -/
theorem CollatzPowerProgressionConjecture.hasUnboundedArithProg
    (h : CollatzPowerProgressionConjecture) (a b : ℕ) :
    HasUnboundedArithProg
      (fun n ↦ (((collatzClassicStoppingTime ((2 ^ a * 3 ^ b) ^ n + 1)).untopD 0 : ℕ) : ℤ))
      ((a : ℤ) - (b : ℤ)) := by
  rw [collatzPowerProgressionConjecture_iff] at h
  rw [hasUnboundedArithProg_iff]
  intro m hm
  obtain ⟨ℓ, s₀, hprog⟩ := h a b m hm
  obtain ⟨s_zero, hs0_eq, hs0_val⟩ := hprog 0 hm
  have hℓ :
      (((collatzClassicStoppingTime ((2 ^ a * 3 ^ b) ^ ℓ + 1)).untopD 0 : ℕ) : ℤ) = s₀ := by
    rw [add_zero] at hs0_val
    rw [hs0_val]
    change (((s_zero : ℕ∞).toNat : ℕ) : ℤ) = s₀
    rw [ENat.toNat_natCast]
    simpa using hs0_eq
  refine ⟨ℓ, fun j hj ↦ ?_⟩
  obtain ⟨s, hs_eq, hs_val⟩ := hprog j hj
  rw [hs_val, hℓ]
  change (((s : ℕ∞).toNat : ℕ) : ℤ) = s₀ + (j : ℤ) * ((a : ℤ) - (b : ℤ))
  rw [ENat.toNat_natCast]
  exact hs_eq

end Nat

namespace Polynomial

/-! ### 2. General Iteration Hitting Time and the Polynomial Collatz Map -/

/-- Extended-natural hitting time `inf {k ∈ ℕ : u^[k] f = 1}` for iterating `u : R[X] → R[X]`
starting from `f : R[X]`, equal to `⊤` when `1` is never reached. -/
noncomputable def collatzIterStoppingTime {R : Type*} [CommRing R]
    (u : R[X] → R[X]) (f : R[X]) : ℕ∞ := by
  classical exact if h : ∃ k : ℕ, u^[k] f = 1 then (Nat.find h : ℕ∞) else ⊤

lemma collatzIterStoppingTime_def {R : Type*} [CommRing R] (u : R[X] → R[X]) (f : R[X]) :
    collatzIterStoppingTime u f =
      by classical exact if h : ∃ k : ℕ, u^[k] f = 1 then (Nat.find h : ℕ∞) else ⊤ := by rfl

@[simp, grind =]
theorem collatzIterStoppingTime_self {R : Type*} [CommRing R] (u : R[X] → R[X]) :
    collatzIterStoppingTime u 1 = 0 := by
  classical
  have h1 : ∃ k : ℕ, u^[k] 1 = 1 := ⟨0, rfl⟩
  rw [collatzIterStoppingTime_def, dite_eq_left h1]
  have hfind : Nat.find h1 = 0 := Nat.eq_zero_of_le_zero (Nat.find_le (n := 0) rfl)
  simp [hfind]

/-- Characterization of infinite hitting time for `Polynomial.collatzIterStoppingTime`. -/
theorem collatzIterStoppingTime_eq_top_iff {R : Type*} [CommRing R]
    {u : R[X] → R[X]} {f : R[X]} :
    collatzIterStoppingTime u f = ⊤ ↔ ∀ k : ℕ, u^[k] f ≠ 1 := by
  classical
  by_cases h : ∃ k : ℕ, u^[k] f = 1
  · rw [collatzIterStoppingTime_def, dite_eq_left h]
    exact ⟨fun htop ↦ absurd htop WithTop.coe_ne_top, fun hne ↦ absurd h (not_exists.mpr hne)⟩
  · rw [collatzIterStoppingTime_def, dite_eq_right h]
    exact ⟨fun _ k hk ↦ h ⟨k, hk⟩, fun _ ↦ rfl⟩

/-- Characterization of finite hitting time for `Polynomial.collatzIterStoppingTime`. -/
theorem collatzIterStoppingTime_ne_top_iff {R : Type*} [CommRing R]
    {u : R[X] → R[X]} {f : R[X]} :
    collatzIterStoppingTime u f ≠ ⊤ ↔ ∃ k : ℕ, u^[k] f = 1 := by
  rw [ne_eq, collatzIterStoppingTime_eq_top_iff]; push Not; rfl

/-- Whenever `1` is reached along the `u`-orbit of `f`, the iterate at
`(collatzIterStoppingTime u f).untopD 0` equals `1`. -/
theorem iterate_collatzIterStoppingTime {R : Type*} [CommRing R]
    {u : R[X] → R[X]} {f : R[X]} (h : ∃ k : ℕ, u^[k] f = 1) :
    u^[(collatzIterStoppingTime u f).untopD 0] f = 1 := by
  classical
  rw [collatzIterStoppingTime_def, dite_eq_left h]
  change u^[(Nat.find h : ℕ∞).toNat] f = 1
  rw [ENat.toNat_natCast]
  exact Nat.find_spec h

/-- Strict minimality: every iterate strictly before `collatzIterStoppingTime u f` is `≠ 1`. -/
theorem lt_collatzIterStoppingTime_ne_one {R : Type*} [CommRing R]
    {u : R[X] → R[X]} {f : R[X]} {k : ℕ} (hk : (k : ℕ∞) < collatzIterStoppingTime u f) :
    u^[k] f ≠ 1 := by
  by_cases h : ∃ m : ℕ, u^[m] f = 1
  · classical
    rw [collatzIterStoppingTime_def, dite_eq_left h] at hk
    exact Nat.find_min h (WithTop.coe_lt_coe.mp hk)
  · exact fun heq ↦ h ⟨k, heq⟩

/-- Upper bound by any hitting time: `u^[k] f = 1` implies `collatzIterStoppingTime u f ≤ k`. -/
theorem collatzIterStoppingTime_le_of_iterate_eq_one {R : Type*} [CommRing R]
    {u : R[X] → R[X]} {f : R[X]} {k : ℕ} (hk : u^[k] f = 1) :
    collatzIterStoppingTime u f ≤ k := by
  classical
  have h : ∃ m : ℕ, u^[m] f = 1 := ⟨k, hk⟩
  rw [collatzIterStoppingTime_def, dite_eq_left h]
  exact Nat.cast_le.mpr (Nat.find_le hk)

/-- Exact characterization of `collatzIterStoppingTime u f = k` for finite `k : ℕ`. -/
theorem collatzIterStoppingTime_eq_iff {R : Type*} [CommRing R]
    {u : R[X] → R[X]} {f : R[X]} (k : ℕ) :
    collatzIterStoppingTime u f = k ↔ u^[k] f = 1 ∧ ∀ j < k, u^[j] f ≠ 1 := by
  constructor
  · intro h
    have hterm := collatzIterStoppingTime_ne_top_iff.mp (by rw [h]; exact WithTop.coe_ne_top)
    have hit := iterate_collatzIterStoppingTime hterm
    rw [h] at hit
    change u^[((k : ℕ∞)).toNat] f = 1 at hit
    rw [ENat.toNat_natCast] at hit
    exact ⟨hit, fun j hj ↦ lt_collatzIterStoppingTime_ne_one (h ▸ Nat.cast_lt.mpr hj)⟩
  · rintro ⟨hk, hmin⟩
    refine le_antisymm (collatzIterStoppingTime_le_of_iterate_eq_one hk) ?_
    by_contra! hlt
    have hterm : ∃ m : ℕ, u^[m] f = 1 := ⟨k, hk⟩
    let m := (collatzIterStoppingTime u f).toNat
    have hm : (m : ℕ∞) = collatzIterStoppingTime u f :=
      ENat.natCast_toNat (collatzIterStoppingTime_ne_top_iff.mpr hterm)
    have hit := iterate_collatzIterStoppingTime hterm
    rw [← hm] at hlt hit
    change u^[((m : ℕ∞)).toNat] f = 1 at hit
    rw [ENat.toNat_natCast] at hit
    exact hmin m (Nat.cast_lt.mp hlt) hit

/-- One-step shift identity: if `f ≠ 1`, then
`collatzIterStoppingTime u f = collatzIterStoppingTime u (u f) + 1` in `ℕ∞`. -/
theorem collatzIterStoppingTime_step_of_ne_one {R : Type*} [CommRing R]
    (u : R[X] → R[X]) {f : R[X]} (hf : f ≠ 1) :
    collatzIterStoppingTime u f = collatzIterStoppingTime u (u f) + 1 := by
  by_cases h : ∃ m : ℕ, u^[m] (u f) = 1
  · let k := (collatzIterStoppingTime u (u f)).toNat
    have hk : (k : ℕ∞) = collatzIterStoppingTime u (u f) :=
      ENat.natCast_toNat (collatzIterStoppingTime_ne_top_iff.mpr h)
    rw [← hk, ← Nat.cast_one, ← Nat.cast_add, collatzIterStoppingTime_eq_iff]
    obtain ⟨huk, hmin⟩ := (collatzIterStoppingTime_eq_iff k).mp hk.symm
    refine ⟨by rwa [Function.iterate_succ_apply], fun j hj ↦ ?_⟩
    cases j with
    | zero => simpa using hf
    | succ j => rw [Function.iterate_succ_apply]; exact hmin j (Nat.succ_lt_succ_iff.mp hj)
  · have htop1 : collatzIterStoppingTime u (u f) = ⊤ :=
      collatzIterStoppingTime_eq_top_iff.mpr fun k hk ↦ h ⟨k, hk⟩
    have htop2 : collatzIterStoppingTime u f = ⊤ := by
      rw [collatzIterStoppingTime_eq_top_iff]
      intro k hk
      cases k with
      | zero => exact hf (by simpa using hk)
      | succ k => rw [Function.iterate_succ_apply] at hk; exact h ⟨k, hk⟩
    rw [htop1, htop2]; rfl

/-- Subadditivity: `collatzIterStoppingTime u f ≤ collatzIterStoppingTime u (u^[k] f) + k`. -/
theorem collatzIterStoppingTime_iterate_le {R : Type*} [CommRing R]
    (u : R[X] → R[X]) (f : R[X]) (k : ℕ) :
    collatzIterStoppingTime u f ≤ collatzIterStoppingTime u (u^[k] f) + k := by
  by_cases h : ∃ m : ℕ, u^[m] (u^[k] f) = 1
  · let m := (collatzIterStoppingTime u (u^[k] f)).toNat
    have hm : (m : ℕ∞) = collatzIterStoppingTime u (u^[k] f) :=
      ENat.natCast_toNat (collatzIterStoppingTime_ne_top_iff.mpr h)
    rw [← hm, ← Nat.cast_add]
    exact collatzIterStoppingTime_le_of_iterate_eq_one
      (by rw [Function.iterate_add_apply]; exact ((collatzIterStoppingTime_eq_iff m).mp hm.symm).1)
  · rw [collatzIterStoppingTime_eq_top_iff.mpr fun m hm ↦ h ⟨m, hm⟩]; simp

/-- Multi-step shift equality when no iterate in the prefix `0 ≤ j < k` equals `1`. -/
theorem collatzIterStoppingTime_iterate_eq_of_ne_one {R : Type*} [CommRing R]
    (u : R[X] → R[X]) {f : R[X]} {k : ℕ} (h : ∀ j < k, u^[j] f ≠ 1) :
    collatzIterStoppingTime u f = collatzIterStoppingTime u (u^[k] f) + k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hf : f ≠ 1 := by simpa using h 0 (Nat.zero_lt_succ k)
    have hsub : ∀ j < k, u^[j] (u f) ≠ 1 := fun j hj ↦ by
      rw [← Function.iterate_succ_apply]; exact h (j + 1) (Nat.succ_lt_succ hj)
    rw [collatzIterStoppingTime_step_of_ne_one u hf, ih hsub, ← Function.iterate_succ_apply,
      add_assoc, ← Nat.cast_one, ← Nat.cast_add]

/-- The polynomial Collatz step over a commutative ring `R`: if `f.coeff 0 ≠ 0`, send `f` to
`(X + 1) * f - C (f.coeff 0)`; otherwise (`f.coeff 0 = 0`), divide by `X` via `f.divX`. -/
noncomputable def collatzStep {R : Type*} [CommRing R] (f : R[X]) : R[X] := by
  classical exact if f.coeff 0 ≠ 0 then (X + 1) * f - C (f.coeff 0) else f.divX

lemma collatzStep_def {R : Type*} [CommRing R] (f : R[X]) :
    collatzStep f =
      by classical exact if f.coeff 0 ≠ 0 then (X + 1) * f - C (f.coeff 0) else f.divX := by rfl

/-- Evaluation of `Polynomial.collatzStep` when the constant coefficient is nonzero. -/
theorem collatzStep_of_coeff_zero_ne {R : Type*} [CommRing R] {f : R[X]} (h : f.coeff 0 ≠ 0) :
    collatzStep f = (X + 1) * f - C (f.coeff 0) := by
  classical rw [collatzStep_def, ite_eq_left h]

/-- Evaluation of `Polynomial.collatzStep` when the constant coefficient vanishes. -/
theorem collatzStep_of_coeff_zero_eq {R : Type*} [CommRing R] {f : R[X]} (h : f.coeff 0 = 0) :
    collatzStep f = f.divX := by
  classical rw [collatzStep_def, ite_eq_right (not_not.mpr h)]

@[simp, grind =]
theorem collatzStep_zero {R : Type*} [CommRing R] : collatzStep (0 : R[X]) = 0 := by
  rw [collatzStep_of_coeff_zero_eq (coeff_zero 0), divX_zero]

@[simp, grind =]
theorem collatzStep_one {R : Type*} [CommRing R] : collatzStep (1 : R[X]) = X := by
  by_cases h : (1 : R) = 0
  · have hc0 : (1 : R[X]).coeff 0 = 0 := by simpa using h
    have hX : (X : R[X]) = 0 := by
      rw [← one_mul (X : R[X]), show (1 : R[X]) = 0 from by ext m; simp [coeff_one, h], zero_mul]
    rw [collatzStep_of_coeff_zero_eq hc0, divX_one, hX]
  · rw [collatzStep_of_coeff_zero_ne (by simpa using h)]; simp

/-- Action of `Polynomial.collatzStep` on `X * f`: `collatzStep (X * f) = f`. -/
theorem collatzStep_X_mul {R : Type*} [CommRing R] (f : R[X]) : collatzStep (X * f) = f := by
  rw [collatzStep_of_coeff_zero_eq (by simp)]; ext n; simp

/-- Over `ZMod 2`, any polynomial with constant coefficient `1` satisfies
`collatzStep f = (1 + X) * f + 1`. -/
theorem collatzStep_zmod_two_of_coeff_zero_eq_one {f : Polynomial (ZMod 2)} (h : f.coeff 0 = 1) :
    collatzStep f = (1 + X) * f + 1 := by
  have hne : f.coeff 0 ≠ 0 := by rw [h]; decide
  rw [collatzStep_of_coeff_zero_ne hne, h, map_one, sub_eq_add_neg, add_comm X 1]
  rw [show -(1 : Polynomial (ZMod 2)) = 1 from by
    ext n; simp only [coeff_neg, coeff_one]; split_ifs <;> decide]

/-- Over `ZMod 2`, `f.coeff 0 = 0` gives `collatzStep f = f.divX`. -/
theorem collatzStep_zmod_two_of_coeff_zero_eq_zero {f : Polynomial (ZMod 2)} (h : f.coeff 0 = 0) :
    collatzStep f = f.divX :=
  collatzStep_of_coeff_zero_eq h

/-- Termination predicate for `Polynomial.collatzStep`: `f` reaches `1` in finitely many steps. -/
def collatzTerminates {R : Type*} [CommRing R] (f : R[X]) : Prop :=
  ∃ k : ℕ, collatzStep^[k] f = 1

lemma collatzTerminates_def {R : Type*} [CommRing R] (f : R[X]) :
    collatzTerminates f = (∃ k : ℕ, collatzStep^[k] f = 1) := by rfl

@[simp, grind =]
theorem collatzTerminates_iff {R : Type*} [CommRing R] (f : R[X]) :
    collatzTerminates f ↔ ∃ k : ℕ, collatzStep^[k] f = 1 := by rfl

/-- Termination witness at `f = 1` for `Polynomial.collatzTerminates`. -/
theorem collatzTerminates_one {R : Type*} [CommRing R] : collatzTerminates (1 : R[X]) :=
  (collatzTerminates_iff 1).mpr ⟨0, rfl⟩

/-- Exact iterate of `Polynomial.collatzStep` on monomials `X ^ k`:
`collatzStep^[k] (X ^ k) = 1`. -/
theorem iterate_collatzStep_X_pow {R : Type*} [CommRing R] (k : ℕ) :
    collatzStep^[k] (X ^ k : R[X]) = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Function.iterate_succ_apply, collatzStep_X_mul, ih]

/-- Every monomial `X ^ k` terminates under `Polynomial.collatzStep`. -/
theorem collatzTerminates_X_pow {R : Type*} [CommRing R] (k : ℕ) :
    collatzTerminates (X ^ k : R[X]) :=
  (collatzTerminates_iff _).mpr ⟨k, iterate_collatzStep_X_pow k⟩

/-- Extended-natural stopping time to `1` under `Polynomial.collatzStep`. -/
noncomputable def collatzStoppingTime {R : Type*} [CommRing R] (f : R[X]) : ℕ∞ :=
  collatzIterStoppingTime collatzStep f

lemma collatzStoppingTime_def {R : Type*} [CommRing R] (f : R[X]) :
    collatzStoppingTime f = collatzIterStoppingTime collatzStep f := by rfl

@[simp, grind =]
theorem collatzStoppingTime_one {R : Type*} [CommRing R] :
    collatzStoppingTime (1 : R[X]) = 0 := by
  rw [collatzStoppingTime_def, collatzIterStoppingTime_self]

/-- Non-terminating polynomials have stopping time `⊤`. -/
theorem collatzStoppingTime_eq_top_of_not {R : Type*} [CommRing R] {f : R[X]}
    (h : ¬ collatzTerminates f) : collatzStoppingTime f = ⊤ := by
  rw [collatzStoppingTime_def, collatzIterStoppingTime_eq_top_iff]
  exact fun k hk ↦ h ((collatzTerminates_iff f).mpr ⟨k, hk⟩)

/-- Finiteness characterization of `Polynomial.collatzStoppingTime`. -/
theorem collatzStoppingTime_ne_top_iff {R : Type*} [CommRing R] {f : R[X]} :
    collatzStoppingTime f ≠ ⊤ ↔ collatzTerminates f := by
  rw [collatzStoppingTime_def, collatzIterStoppingTime_ne_top_iff, collatzTerminates_iff]

/-- For every terminating `f`, iterating `collatzStep` by `(collatzStoppingTime f).untopD 0` gives
`1`. -/
theorem iterate_collatzStoppingTime {R : Type*} [CommRing R] {f : R[X]}
    (h : collatzTerminates f) : collatzStep^[(collatzStoppingTime f).untopD 0] f = 1 := by
  rw [collatzStoppingTime_def]
  exact iterate_collatzIterStoppingTime ((collatzTerminates_iff f).mp h)

/-- Strict minimality: every step `k` strictly below `collatzStoppingTime f` does not reach `1`. -/
theorem lt_collatzStoppingTime_ne_one {R : Type*} [CommRing R] {f : R[X]} {k : ℕ}
    (hk : (k : ℕ∞) < collatzStoppingTime f) : collatzStep^[k] f ≠ 1 := by
  rw [collatzStoppingTime_def] at hk; exact lt_collatzIterStoppingTime_ne_one hk

/-- Upper bound by any hitting time: `collatzStep^[k] f = 1` implies `collatzStoppingTime f ≤ k`. -/
theorem collatzStoppingTime_le_of_iterate_eq_one {R : Type*} [CommRing R] {f : R[X]} {k : ℕ}
    (hk : collatzStep^[k] f = 1) : collatzStoppingTime f ≤ k := by
  rw [collatzStoppingTime_def]; exact collatzIterStoppingTime_le_of_iterate_eq_one hk

/-- Exact characterization of `Polynomial.collatzStoppingTime f = k` for finite `k : ℕ`. -/
theorem collatzStoppingTime_eq_iff {R : Type*} [CommRing R] {f : R[X]} (k : ℕ) :
    collatzStoppingTime f = k ↔ collatzStep^[k] f = 1 ∧ ∀ j < k, collatzStep^[j] f ≠ 1 := by
  rw [collatzStoppingTime_def, collatzIterStoppingTime_eq_iff]

private theorem iterate_collatzStep_X_pow_sub {R : Type*} [CommRing R] {k j : ℕ} (hj : j ≤ k) :
    collatzStep^[j] (X ^ k : R[X]) = X ^ (k - j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsub : k - j = (k - (j + 1)) + 1 := by omega
    rw [Function.iterate_succ_apply', ih (by omega), hsub, pow_succ', collatzStep_X_mul]

/-- Exact stopping time of monomials `X ^ k` over any nontrivial commutative ring. -/
theorem collatzStoppingTime_X_pow {R : Type*} [CommRing R] [Nontrivial R] (k : ℕ) :
    collatzStoppingTime (X ^ k : R[X]) = k := by
  rw [collatzStoppingTime_eq_iff]
  refine ⟨iterate_collatzStep_X_pow k, fun j hj ↦ ?_⟩
  rw [iterate_collatzStep_X_pow_sub hj.le]
  intro heq
  have hdeg := congr_arg natDegree heq
  rw [natDegree_X_pow, natDegree_one] at hdeg; omega

/-- Natural-number stopping time under `Polynomial.collatzStep` (`0` if non-terminating). -/
noncomputable def collatzStoppingTimeNat {R : Type*} [CommRing R] (f : R[X]) : ℕ :=
  (collatzStoppingTime f).untopD 0

lemma collatzStoppingTimeNat_def {R : Type*} [CommRing R] (f : R[X]) :
    collatzStoppingTimeNat f = (collatzStoppingTime f).untopD 0 := by rfl

@[simp, grind =]
theorem collatzStoppingTimeNat_one {R : Type*} [CommRing R] :
    collatzStoppingTimeNat (1 : R[X]) = 0 := by
  rw [collatzStoppingTimeNat_def, collatzStoppingTime_one]; rfl

/-- On terminating polynomials, coercing `collatzStoppingTimeNat f` to `ℕ∞` recovers
`collatzStoppingTime f`. -/
theorem coe_collatzStoppingTimeNat_of_terminates {R : Type*} [CommRing R] {f : R[X]}
    (h : collatzTerminates f) : (collatzStoppingTimeNat f : ℕ∞) = collatzStoppingTime f := by
  let k := (collatzStoppingTime f).toNat
  have hk : (k : ℕ∞) = collatzStoppingTime f :=
    ENat.natCast_toNat (collatzStoppingTime_ne_top_iff.mpr h)
  rw [collatzStoppingTimeNat_def, ← hk]; change ((k : ℕ∞).toNat : ℕ∞) = k; rw [ENat.toNat_natCast]

/-- Exact natural-number stopping time of monomials `X ^ k` over any nontrivial commutative ring. -/
theorem collatzStoppingTimeNat_X_pow {R : Type*} [CommRing R] [Nontrivial R] (k : ℕ) :
    collatzStoppingTimeNat (X ^ k : R[X]) = k := by
  rw [collatzStoppingTimeNat_def, collatzStoppingTime_X_pow]; exact ENat.toNat_natCast k

/-- A polynomial `f : R[X]` is Collatz-periodic if `collatzStep^[n] f = f` for some `n ≥ 1`. -/
def IsCollatzPeriodic {R : Type*} [CommRing R] (f : R[X]) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ collatzStep^[n] f = f

lemma isCollatzPeriodic_def {R : Type*} [CommRing R] (f : R[X]) :
    IsCollatzPeriodic f = (∃ n : ℕ, 1 ≤ n ∧ collatzStep^[n] f = f) := by rfl

@[simp, grind =]
theorem isCollatzPeriodic_iff {R : Type*} [CommRing R] (f : R[X]) :
    IsCollatzPeriodic f ↔ ∃ n : ℕ, 1 ≤ n ∧ collatzStep^[n] f = f := by rfl

/-- A polynomial `f : R[X]` is Collatz-preperiodic if `collatzStep^[k] f` is periodic for some
`k ≥ 1`. -/
def IsCollatzPreperiodic {R : Type*} [CommRing R] (f : R[X]) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ IsCollatzPeriodic (collatzStep^[k] f)

lemma isCollatzPreperiodic_def {R : Type*} [CommRing R] (f : R[X]) :
    IsCollatzPreperiodic f = (∃ k : ℕ, 1 ≤ k ∧ IsCollatzPeriodic (collatzStep^[k] f)) := by rfl

@[simp, grind =]
theorem isCollatzPreperiodic_iff {R : Type*} [CommRing R] (f : R[X]) :
    IsCollatzPreperiodic f ↔ ∃ k : ℕ, 1 ≤ k ∧ IsCollatzPeriodic (collatzStep^[k] f) := by rfl

/-- Every terminating polynomial is Collatz-preperiodic (entering the `{1, X}` cycle). -/
theorem isCollatzPreperiodic_of_terminates {R : Type*} [CommRing R] {f : R[X]}
    (h : collatzTerminates f) : IsCollatzPreperiodic f := by
  rw [collatzTerminates_iff] at h
  obtain ⟨k, hk⟩ := h
  have h1cycle : collatzStep^[2] (1 : R[X]) = 1 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, collatzStep_one,
      ← mul_one (X : R[X]), collatzStep_X_mul]
  rw [isCollatzPreperiodic_iff]
  refine ⟨k + 2, by omega, (isCollatzPeriodic_iff _).mpr ⟨2, by omega, ?_⟩⟩
  rw [add_comm k 2, Function.iterate_add_apply, hk, h1cycle]; exact h1cycle

/-- Least iterate index `k : ℕ` where `collatzStep^[k] f` is Collatz-periodic (`⊤` if never). -/
noncomputable def collatzPreperiodicTime {R : Type*} [CommRing R] (f : R[X]) : ℕ∞ := by
  classical exact
    if h : ∃ k : ℕ, IsCollatzPeriodic (collatzStep^[k] f) then (Nat.find h : ℕ∞) else ⊤

lemma collatzPreperiodicTime_def {R : Type*} [CommRing R] (f : R[X]) :
    collatzPreperiodicTime f = by
      classical exact
        if h : ∃ k : ℕ, IsCollatzPeriodic (collatzStep^[k] f) then (Nat.find h : ℕ∞) else ⊤ := by
  rfl

/-- Characterization of infinite preperiodicity time for `Polynomial.collatzPreperiodicTime`. -/
theorem collatzPreperiodicTime_eq_top_iff {R : Type*} [CommRing R] {f : R[X]} :
    collatzPreperiodicTime f = ⊤ ↔ ∀ k : ℕ, ¬ IsCollatzPeriodic (collatzStep^[k] f) := by
  classical
  by_cases h : ∃ k : ℕ, IsCollatzPeriodic (collatzStep^[k] f)
  · rw [collatzPreperiodicTime_def, dite_eq_left h]
    exact ⟨fun htop ↦ absurd htop WithTop.coe_ne_top, fun hnot ↦ absurd h (not_exists.mpr hnot)⟩
  · rw [collatzPreperiodicTime_def, dite_eq_right h]
    exact ⟨fun _ k hk ↦ h ⟨k, hk⟩, fun _ ↦ rfl⟩

/-- Whenever `f` enters a cycle, `collatzStep^[(collatzPreperiodicTime f).untopD 0] f` is
Collatz-periodic. -/
theorem isCollatzPeriodic_iterate_collatzPreperiodicTime {R : Type*} [CommRing R] {f : R[X]}
    (h : ∃ k : ℕ, IsCollatzPeriodic (collatzStep^[k] f)) :
    IsCollatzPeriodic (collatzStep^[(collatzPreperiodicTime f).untopD 0] f) := by
  classical
  rw [collatzPreperiodicTime_def, dite_eq_left h]
  change IsCollatzPeriodic (collatzStep^[(Nat.find h : ℕ∞).toNat] f)
  rw [ENat.toNat_natCast]; exact Nat.find_spec h

/-! ### 3. Degree-`d` Polynomials over `𝔽₂` and Average Stopping Time Conjecture -/

/-- The finite set of all nonzero polynomials of degree `d` over `ZMod 2`. -/
noncomputable def f2DegFinset (d : ℕ) : Finset (Polynomial (ZMod 2)) := by
  classical exact (Finset.range d).powerset.image (fun s ↦ X ^ d + ∑ i ∈ s, X ^ i)

lemma f2DegFinset_def (d : ℕ) :
    f2DegFinset d = by
      classical exact (Finset.range d).powerset.image (fun s ↦ X ^ d + ∑ i ∈ s, X ^ i) := by rfl

private lemma zmod_two_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  have hval : a.val ≠ 0 := fun hz ↦ ha (by rw [← ZMod.natCast_zmod_val a, hz]; rfl)
  have h1 : a.val = 1 := by omega
  rw [← ZMod.natCast_zmod_val a, h1]; rfl

private lemma coeff_add_sum_X_pow {d : ℕ} (s : Finset ℕ) (n : ℕ) :
    (X ^ d + ∑ i ∈ s, (X ^ i : Polynomial (ZMod 2))).coeff n =
      (if n = d then (1 : ZMod 2) else 0) + ∑ i ∈ s, if i = n then (1 : ZMod 2) else 0 := by
  simp [coeff_X_pow, eq_comm]

/-- Membership characterization: `f ∈ f2DegFinset d ↔ f ≠ 0 ∧ f.natDegree = d`. -/
theorem mem_f2DegFinset {d : ℕ} {f : Polynomial (ZMod 2)} :
    f ∈ f2DegFinset d ↔ f ≠ 0 ∧ f.natDegree = d := by
  classical rw [f2DegFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [Finset.mem_powerset] at hs
    have hcd : (X ^ d + ∑ i ∈ s, (X ^ i : Polynomial (ZMod 2))).coeff d = 1 := by
      rw [coeff_add_sum_X_pow]
      have hd : d ∉ s := fun h ↦ lt_irrefl d (Finset.mem_range.mp (hs h))
      simp [hd]
    have hne : (X ^ d + ∑ i ∈ s, (X ^ i : Polynomial (ZMod 2))) ≠ 0 := fun h0 ↦ by
      rw [h0, coeff_zero] at hcd; exact zero_ne_one hcd
    have hle : (X ^ d + ∑ i ∈ s, (X ^ i : Polynomial (ZMod 2))).natDegree ≤ d := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      rw [coeff_add_sum_X_pow]
      have hns : n ∉ s := fun h ↦ hn.not_gt (Finset.mem_range.mp (hs h))
      simp [hn.ne', hns]
    exact ⟨hne, le_antisymm hle (le_natDegree_of_ne_zero (by rw [hcd]; decide))⟩
  · rintro ⟨hf0, hdeg⟩
    refine ⟨(Finset.range d).filter (fun i ↦ f.coeff i ≠ 0),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext n; rw [coeff_add_sum_X_pow]
    rcases lt_trichotomy n d with hlt | hEq | hgt
    · simp only [hlt.ne, ↓reduceIte, zero_add, Finset.sum_ite_eq', Finset.mem_filter,
        Finset.mem_range]
      by_cases hfn : f.coeff n = 0
      · simp [hfn]
      · simp [hlt, hfn, (zmod_two_eq_one_of_ne_zero hfn).symm]
    · subst hEq
      have hlead : f.coeff n ≠ 0 := by rw [← hdeg]; exact leadingCoeff_ne_zero.mpr hf0
      simp [(zmod_two_eq_one_of_ne_zero hlead).symm]
    · have hsum : (∑ i ∈ (Finset.range d).filter (fun i ↦ f.coeff i ≠ 0),
          if i = n then (1 : ZMod 2) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp [((Finset.mem_range.mp (Finset.mem_filter.mp hi).1).trans hgt).ne]
      simp [hgt.ne', hsum, coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt)]

/-- Cardinality of `Polynomial.f2DegFinset`: there are `2 ^ d` nonzero degree-`d` polynomials
over `ZMod 2`. -/
theorem card_f2DegFinset (d : ℕ) : (f2DegFinset d).card = 2 ^ d := by
  classical rw [f2DegFinset_def, Finset.card_image_of_injOn]
  · simp
  · intro s₁ _ s₂ _ heq
    have hsum : ∑ i ∈ s₁, (X ^ i : Polynomial (ZMod 2)) = ∑ i ∈ s₂, X ^ i := add_left_cancel heq
    ext n; have hc := congr_arg (fun p : Polynomial (ZMod 2) ↦ p.coeff n) hsum
    simp [coeff_X_pow] at hc
    by_cases h1 : n ∈ s₁ <;> by_cases h2 : n ∈ s₂ <;> simp [h1, h2] at hc ⊢

/-- For every `d : ℕ`, `Polynomial.f2DegFinset d` is nonempty. -/
theorem f2DegFinset_nonempty (d : ℕ) : (f2DegFinset d).Nonempty := by
  rw [← Finset.card_pos, card_f2DegFinset]; positivity

/-- Degree-`0` polynomials over `ZMod 2`: `f2DegFinset 0 = {1}`. -/
theorem f2DegFinset_zero : f2DegFinset 0 = {1} := by
  classical rw [f2DegFinset_def]; simp

/-- Maximum Collatz stopping time among nonzero degree-`d` polynomials over `ZMod 2`. -/
noncomputable def f2CollatzMaxStoppingTime (d : ℕ) : ℕ :=
  ((f2DegFinset d).image collatzStoppingTimeNat).max'
    ((f2DegFinset_nonempty d).image collatzStoppingTimeNat)

lemma f2CollatzMaxStoppingTime_def (d : ℕ) :
    f2CollatzMaxStoppingTime d =
      ((f2DegFinset d).image collatzStoppingTimeNat).max'
        ((f2DegFinset_nonempty d).image collatzStoppingTimeNat) := by rfl

/-- Upper bound: every `f ∈ f2DegFinset d` satisfies `collatzStoppingTimeNat f ≤ M_d`. -/
theorem le_f2CollatzMaxStoppingTime {d : ℕ} {f : Polynomial (ZMod 2)} (hf : f ∈ f2DegFinset d) :
    collatzStoppingTimeNat f ≤ f2CollatzMaxStoppingTime d :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ hf)

/-- Maximum stopping time at degree `0`: `f2CollatzMaxStoppingTime 0 = 0`. -/
theorem f2CollatzMaxStoppingTime_zero : f2CollatzMaxStoppingTime 0 = 0 := by
  simp [f2CollatzMaxStoppingTime_def, f2DegFinset_zero]

private lemma f2DegFinset_one : f2DegFinset 1 = {X, X + 1} := by
  ext f; rw [mem_f2DegFinset]; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hf0, hdeg⟩
    have hf := mem_f2DegFinset.mpr ⟨hf0, hdeg⟩
    classical rw [f2DegFinset_def, Finset.mem_image] at hf
    rcases hf with ⟨s, hs, rfl⟩
    rw [Finset.mem_powerset, Finset.range_one] at hs
    rcases Finset.subset_singleton_iff.mp hs with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨X_ne_zero, natDegree_X⟩
    · refine ⟨fun h0 ↦ ?_, by rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp⟩
      have hc : (X + 1 : Polynomial (ZMod 2)).coeff 1 = 1 := by simp [coeff_one]
      rw [h0, coeff_zero] at hc; exact zero_ne_one hc

private lemma collatzStoppingTimeNat_X_zmod_two :
    collatzStoppingTimeNat (X : Polynomial (ZMod 2)) = 1 := by
  simpa using collatzStoppingTimeNat_X_pow (R := ZMod 2) 1

private lemma collatzStep_X_add_one_zmod_two :
    collatzStep (X + 1 : Polynomial (ZMod 2)) = X ^ 2 := by
  rw [collatzStep_zmod_two_of_coeff_zero_eq_one (by simp)]
  ext n; have hchar : (2 : ZMod 2) = 0 := by decide
  calc (((1 + X) * (X + 1) + 1 : Polynomial (ZMod 2))).coeff n
      = (X ^ 2 + 2 * X + 2 : Polynomial (ZMod 2)).coeff n := by ring_nf
    _ = (X ^ 2 : Polynomial (ZMod 2)).coeff n := by
        simp [show (2 : Polynomial (ZMod 2)) = C (2 : ZMod 2) from rfl, hchar]

private lemma collatzStoppingTimeNat_X_add_one_zmod_two :
    collatzStoppingTimeNat (X + 1 : Polynomial (ZMod 2)) = 3 := by
  have hstop : collatzStoppingTime (X + 1 : Polynomial (ZMod 2)) = (3 : ℕ) := by
    rw [collatzStoppingTime_eq_iff]
    have hs1 := collatzStep_X_add_one_zmod_two
    have hs2 : collatzStep (X ^ 2 : Polynomial (ZMod 2)) = X := by rw [sq, collatzStep_X_mul]
    have hs3 : collatzStep (X : Polynomial (ZMod 2)) = 1 := by
      rw [← mul_one (X : Polynomial (ZMod 2)), collatzStep_X_mul]
    refine ⟨by rw [Function.iterate_succ_apply, hs1, Function.iterate_succ_apply, hs2,
      Function.iterate_one, hs3], fun j hj ↦ ?_⟩
    rcases j with _ | _ | _ | j
    · intro heq; have hc : (X + 1 : Polynomial (ZMod 2)).coeff 1 = 1 := by simp [coeff_one]
      rw [Function.iterate_zero_apply] at heq; rw [heq, coeff_one] at hc; simp at hc
    · rw [Function.iterate_one, hs1]; intro heq
      have hc : (X ^ 2 : Polynomial (ZMod 2)).coeff 2 = 1 := by simp
      rw [heq, coeff_one] at hc; simp at hc
    · rw [Function.iterate_succ_apply, hs1, Function.iterate_one, hs2]; intro heq
      have hc : (X : Polynomial (ZMod 2)).coeff 1 = 1 := by simp
      rw [heq, coeff_one] at hc; simp at hc
    · omega
  rw [collatzStoppingTimeNat_def, hstop]; exact ENat.toNat_natCast 3

/-- Maximum stopping time at degree `1`: `f2CollatzMaxStoppingTime 1 = 3` (attained at `X + 1`). -/
theorem f2CollatzMaxStoppingTime_one : f2CollatzMaxStoppingTime 1 = 3 := by
  simp [f2CollatzMaxStoppingTime_def, f2DegFinset_one, collatzStoppingTimeNat_X_zmod_two,
    collatzStoppingTimeNat_X_add_one_zmod_two]

/-- Average Collatz stopping time over all `2 ^ d` degree-`d` polynomials over `ZMod 2`. -/
noncomputable def f2CollatzAvgStoppingTime (d : ℕ) : ℝ :=
  (∑ f ∈ f2DegFinset d, (collatzStoppingTimeNat f : ℝ)) / (2 : ℝ) ^ d

lemma f2CollatzAvgStoppingTime_def (d : ℕ) :
    f2CollatzAvgStoppingTime d =
      (∑ f ∈ f2DegFinset d, (collatzStoppingTimeNat f : ℝ)) / (2 : ℝ) ^ d := by rfl

/-- Average stopping time at degree `0`: `f2CollatzAvgStoppingTime 0 = 0`. -/
theorem f2CollatzAvgStoppingTime_zero : f2CollatzAvgStoppingTime 0 = 0 := by
  rw [f2CollatzAvgStoppingTime_def, f2DegFinset_zero]; simp

/-- Nonnegativity of `Polynomial.f2CollatzAvgStoppingTime`. -/
theorem f2CollatzAvgStoppingTime_nonneg (d : ℕ) : 0 ≤ f2CollatzAvgStoppingTime d := by
  rw [f2CollatzAvgStoppingTime_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)

/-- Average stopping time at degree `1`: `f2CollatzAvgStoppingTime 1 = 2`. -/
theorem f2CollatzAvgStoppingTime_one : f2CollatzAvgStoppingTime 1 = 2 := by
  rw [f2CollatzAvgStoppingTime_def, f2DegFinset_one]
  have hne : (X : Polynomial (ZMod 2)) ≠ X + 1 := fun heq ↦ by
    have hc := congr_arg (fun p : Polynomial (ZMod 2) ↦ p.coeff 0) heq; simp at hc
  rw [Finset.sum_pair hne, collatzStoppingTimeNat_X_zmod_two,
    collatzStoppingTimeNat_X_add_one_zmod_two]
  norm_num

/-- **Linear Average Stopping Time Conjecture over `𝔽₂[X]`**: there exist `0 < c₁, c₂` such that
`c₁ * d ≤ f2CollatzAvgStoppingTime d ≤ c₂ * d` for all sufficiently large degrees `d`.
Stated as a canonical standard Lean axioms `Prop` following `RiemannHypothesis`. -/
def F2CollatzAverageLinearConjecture : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ᶠ (d : ℕ) in Filter.atTop,
      c₁ * (d : ℝ) ≤ f2CollatzAvgStoppingTime d ∧
        f2CollatzAvgStoppingTime d ≤ c₂ * (d : ℝ)

lemma f2CollatzAverageLinearConjecture_def :
    F2CollatzAverageLinearConjecture =
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ᶠ (d : ℕ) in Filter.atTop,
          c₁ * (d : ℝ) ≤ f2CollatzAvgStoppingTime d ∧
            f2CollatzAvgStoppingTime d ≤ c₂ * (d : ℝ)) := by rfl

@[simp, grind =]
theorem f2CollatzAverageLinearConjecture_iff :
    F2CollatzAverageLinearConjecture ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ᶠ (d : ℕ) in Filter.atTop,
          c₁ * (d : ℝ) ≤ f2CollatzAvgStoppingTime d ∧
            f2CollatzAvgStoppingTime d ≤ c₂ * (d : ℝ) := by rfl

end Polynomial
