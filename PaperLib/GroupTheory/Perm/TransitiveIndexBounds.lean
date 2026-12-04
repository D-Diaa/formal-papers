module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.GroupTheory.Perm.BochertBound
import TauCeti.GroupTheory.Perm.FiberSubgroup
import TauCeti.GroupTheory.Perm.Jordan
import TauCeti.GroupTheory.Perm.PermCongr

/-!
# Index Lower Bounds for Proper Transitive Subgroups of Alternating Groups

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that every proper transitive subgroup `K < A_n` (`n ≥ 9`) has index at least
`choose n r` for every `r` with `3 * r < n`, splitting into the imprimitive case (via wreath
product counting) and the primitive case (via Bochert's index theorem for `n ≠ 10` and Jordan's
prime-cycle theorem plus Sylow conjugacy at `n = 10`).

## Main results

- `PaperLib.GroupTheory.imprimitive_index_ge_choose`: for `9 ≤ |α|`, `3 r < |α|`, and transitive
  imprimitive `K ≤ A_n`, `(|α|).choose r ≤ K.index`.
- `PaperLib.GroupTheory.primitive_index_ge_choose`: for `9 ≤ |α|`, `3 r < |α|`, and proper
  primitive `K < A_n`, `(|α|).choose r ≤ K.index`.
- `PaperLib.GroupTheory.transitive_index_ge_choose`: for `9 ≤ |α|`, `3 r < |α|`, and proper
  transitive `K < A_n`, `(|α|).choose r ≤ K.index`.

## References

- A. Bochert, "Ueber die Zahl der verschiedenen Werthe, die eine Function gegebener Buchstaben
  durch Vertauschung derselben erlangen kann", *Mathematische Annalen* 33(4):584–590, 1889.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Theorems 3.3B and 5.2A.
-/

public section

namespace PaperLib.GroupTheory

open Equiv
open scoped Pointwise

private lemma swap_mul_swap_mem_alt {α : Type*} [Fintype α] [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) : swap a b * swap c d ∈ alternatingGroup α := by
  rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap hab, Perm.sign_swap hcd]; decide

/-- Monotonicity of binomial coefficients on the lower half `a ≤ b ≤ n / 2`. -/
theorem choose_mono_le_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hka ih =>
    have hstep : n.choose k ≤ n.choose (k + 1) := by
      have hmul := Nat.choose_succ_right_eq n k
      have hle : k + 1 ≤ n - k := by omega
      have h1 : n.choose k * (k + 1) ≤ n.choose k * (n - k) := Nat.mul_le_mul_left _ hle
      rw [← hmul] at h1
      exact Nat.le_of_mul_le_mul_right h1 (by omega)
    exact (ih (by omega)).trans hstep

/-! ### Pure Arithmetic Bounds for Primitive and Imprimitive Cases -/

section ArithmeticBounds

private theorem two_pow_le_half_factorial {n : ℕ} (hn : 19 ≤ n) :
    2 ^ (n + 1) ≤ ((n + 1) / 2).factorial := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h21 : n < 21
    · interval_cases n <;> decide
    · have hih := ih (n - 2) (by omega) (by omega)
      have hdiv : (n + 1) / 2 = (n - 2 + 1) / 2 + 1 := by omega
      have hpow : 2 ^ (n + 1) = 4 * 2 ^ (n - 2 + 1) := by
        have : n + 1 = (n - 2 + 1) + 2 := by omega
        rw [this, pow_add]; ring
      have hge4 : 4 ≤ (n - 2 + 1) / 2 + 1 := by omega
      rw [hdiv, Nat.factorial_succ, hpow]
      exact Nat.mul_le_mul hge4 hih

private theorem two_mul_choose_le_half_factorial {n r : ℕ}
    (hn : n = 9 ∨ 11 ≤ n) (hr3 : 3 * r < n) :
    2 * n.choose r ≤ ((n + 1) / 2).factorial := by
  by_cases h19 : 19 ≤ n
  · have h1 : n.choose r ≤ 2 ^ n := by
      calc
        n.choose r ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = 2 ^ n := Nat.sum_range_choose n
    have h2 : 2 * n.choose r ≤ 2 ^ (n + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 h1
    exact h2.trans (two_pow_le_half_factorial h19)
  · rcases hn with rfl | h11
    · have hrlt : r < 3 := by omega
      interval_cases r <;> decide
    · have hnlt : n < 19 := by omega
      have hrlt : r < 6 := by omega
      interval_cases n <;> interval_cases r <;> (try omega) <;> decide

private theorem imprimitive_a_eq_two_poly {r s : ℕ} (hr : 3 ≤ r) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    ((3 * r + s + 6) * (3 * r + s + 4) * (3 * r + s + 2)) ^ 2 ≤
      64 * (r + 2) * (r + 1) * (2 * r + s + 4) * (2 * r + s + 3) *
        (2 * r + s + 2) * (2 * r + s + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hs_cases with rfl | rfl | rfl
  · have hdiff :
        64 * (3 + k + 2) * (3 + k + 1) * (2 * (3 + k) + 1 + 4) * (2 * (3 + k) + 1 + 3) *
            (2 * (3 + k) + 1 + 2) * (2 * (3 + k) + 1 + 1) =
          ((3 * (3 + k) + 1 + 6) * (3 * (3 + k) + 1 + 4) * (3 * (3 + k) + 1 + 2)) ^ 2 +
            (2912256 + 3801088 * k + 2060992 * k ^ 2 + 594208 * k ^ 3 +
              96076 * k ^ 4 + 8260 * k ^ 5 + 295 * k ^ 6) := by ring
    omega
  · have hdiff :
        64 * (3 + k + 2) * (3 + k + 1) * (2 * (3 + k) + 2 + 4) * (2 * (3 + k) + 2 + 3) *
            (2 * (3 + k) + 2 + 2) * (2 * (3 + k) + 2 + 1) =
          ((3 * (3 + k) + 2 + 6) * (3 * (3 + k) + 2 + 4) * (3 * (3 + k) + 2 + 2)) ^ 2 +
            (4217175 + 5216370 * k + 2670937 * k ^ 2 + 724860 * k ^ 3 +
              109993 * k ^ 4 + 8850 * k ^ 5 + 295 * k ^ 6) := by ring
    omega
  · have hdiff :
        64 * (3 + k + 2) * (3 + k + 1) * (2 * (3 + k) + 3 + 4) * (2 * (3 + k) + 3 + 3) *
            (2 * (3 + k) + 3 + 2) * (2 * (3 + k) + 3 + 1) =
          ((3 * (3 + k) + 3 + 6) * (3 * (3 + k) + 3 + 4) * (3 * (3 + k) + 3 + 2)) ^ 2 +
            (5707776 + 6828032 * k + 3353200 * k ^ 2 + 866816 * k ^ 3 +
              124552 * k ^ 4 + 9440 * k ^ 5 + 295 * k ^ 6) := by ring
    omega

private theorem two_mul_choose_le_central_binom {b : ℕ} (hb : 5 ≤ b) :
    ∀ {r : ℕ}, 3 * r < 2 * b → 2 * (2 * b).choose r ≤ (2 * b).choose b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro r hr3
    have hrmax : (2 * b).choose r ≤ (2 * b).choose ((2 * b - 1) / 3) :=
      choose_mono_le_half (by omega) (by omega)
    refine (Nat.mul_le_mul_left 2 hrmax).trans ?_
    by_cases h8 : b < 8
    · interval_cases b <;> decide
    · set b' := b - 3
      set r' := (2 * b' - 1) / 3
      have hb'5 : 5 ≤ b' := by omega
      have hih := ih b' (by omega) hb'5 (r := r') (by omega)
      have hr_eq : (2 * b - 1) / 3 = r' + 2 := by omega
      set n' := 2 * b'
      have hn_eq : 2 * b = n' + 6 := by omega
      rw [hr_eq, hn_eq, show b = b' + 3 by omega]
      have hcb1 : (n' + 6).choose (b' + 3) * ((b' + 3).factorial * (b' + 3).factorial) =
          (n' + 6).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (n := n' + 6) (k := b' + 3) (by omega)
        rw [show n' + 6 - (b' + 3) = b' + 3 by omega, mul_assoc] at this
        exact this
      have hcb0 : n'.choose b' * (b'.factorial * b'.factorial) = n'.factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (n := n') (k := b') (by omega)
        rw [show n' - b' = b' by omega, mul_assoc] at this
        exact this
      have hcr1 : (n' + 6).choose (r' + 2) *
          ((r' + 2).factorial * (n' - r' + 4).factorial) = (n' + 6).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (n := n' + 6) (k := r' + 2) (by omega)
        rw [show n' + 6 - (r' + 2) = n' - r' + 4 by omega, mul_assoc] at this
        exact this
      have hcr0 : n'.choose r' * (r'.factorial * (n' - r').factorial) = n'.factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (n := n') (k := r') (by omega)
        rw [mul_assoc] at this
        exact this
      have hfb : (b' + 3).factorial = (b' + 3) * (b' + 2) * (b' + 1) * b'.factorial := by
        simp [Nat.factorial_succ, mul_assoc]
      have hfr1 : (r' + 2).factorial = (r' + 2) * (r' + 1) * r'.factorial := by
        simp [Nat.factorial_succ, mul_assoc]
      have hfr2 : (n' - r' + 4).factorial =
          (n' - r' + 4) * (n' - r' + 3) * (n' - r' + 2) * (n' - r' + 1) * (n' - r').factorial := by
        simp [Nat.factorial_succ, mul_assoc]
      have hpoly : ((b' + 3) * (b' + 2) * (b' + 1)) ^ 2 ≤
          (r' + 2) * (r' + 1) * (n' - r' + 4) * (n' - r' + 3) *
            (n' - r' + 2) * (n' - r' + 1) := by
        set s := 2 * b' - 3 * r'
        have h64 := imprimitive_a_eq_two_poly (r := r') (s := s) (by omega) (by omega) (by omega)
        have h1 : 3 * r' + s + 6 = 2 * (b' + 3) := by omega
        have h2 : 3 * r' + s + 4 = 2 * (b' + 2) := by omega
        have h3 : 3 * r' + s + 2 = 2 * (b' + 1) := by omega
        have h4 : 2 * r' + s + 4 = n' - r' + 4 := by omega
        have h5 : 2 * r' + s + 3 = n' - r' + 3 := by omega
        have h6 : 2 * r' + s + 2 = n' - r' + 2 := by omega
        have h7 : 2 * r' + s + 1 = n' - r' + 1 := by omega
        rw [h1, h2, h3, h4, h5, h6, h7] at h64
        have hL : (2 * (b' + 3) * (2 * (b' + 2)) * (2 * (b' + 1))) ^ 2 =
            64 * ((b' + 3) * (b' + 2) * (b' + 1)) ^ 2 := by ring
        have hR : 64 * (r' + 2) * (r' + 1) * (n' - r' + 4) * (n' - r' + 3) *
            (n' - r' + 2) * (n' - r' + 1) =
            64 * ((r' + 2) * (r' + 1) * (n' - r' + 4) * (n' - r' + 3) *
              (n' - r' + 2) * (n' - r' + 1)) := by ring
        rw [hL, hR] at h64
        exact Nat.le_of_mul_le_mul_left h64 (by decide)
      have hratio : (n' + 6).choose (r' + 2) * n'.choose b' ≤
          (n' + 6).choose (b' + 3) * n'.choose r' := by
        have hEq1 : (n' + 6).choose (r' + 2) * n'.choose b' *
            ((r' + 2).factorial * (n' - r' + 4).factorial * (b'.factorial * b'.factorial)) =
            (n' + 6).factorial * n'.factorial := by
          calc
            _ = ((n' + 6).choose (r' + 2) * ((r' + 2).factorial * (n' - r' + 4).factorial)) *
                  (n'.choose b' * (b'.factorial * b'.factorial)) := by ring
            _ = (n' + 6).factorial * n'.factorial := by rw [hcr1, hcb0]
        have hEq2 : (n' + 6).choose (b' + 3) * n'.choose r' *
            ((b' + 3).factorial * (b' + 3).factorial * (r'.factorial * (n' - r').factorial)) =
            (n' + 6).factorial * n'.factorial := by
          calc
            _ = ((n' + 6).choose (b' + 3) * ((b' + 3).factorial * (b' + 3).factorial)) *
                  (n'.choose r' * (r'.factorial * (n' - r').factorial)) := by ring
            _ = (n' + 6).factorial * n'.factorial := by rw [hcb1, hcr0]
        have hM1 : (b' + 3).factorial * (b' + 3).factorial *
            (r'.factorial * (n' - r').factorial) ≤
            (r' + 2).factorial * (n' - r' + 4).factorial * (b'.factorial * b'.factorial) := by
          rw [hfb, hfr1, hfr2]
          have hL : ((b' + 3) * (b' + 2) * (b' + 1) * b'.factorial) *
              ((b' + 3) * (b' + 2) * (b' + 1) * b'.factorial) *
              (r'.factorial * (n' - r').factorial) =
              ((b' + 3) * (b' + 2) * (b' + 1)) ^ 2 *
                (b'.factorial * b'.factorial * r'.factorial * (n' - r').factorial) := by ring
          have hR : ((r' + 2) * (r' + 1) * r'.factorial) *
              ((n' - r' + 4) * (n' - r' + 3) * (n' - r' + 2) * (n' - r' + 1) *
                (n' - r').factorial) *
              (b'.factorial * b'.factorial) =
              ((r' + 2) * (r' + 1) * (n' - r' + 4) * (n' - r' + 3) *
                (n' - r' + 2) * (n' - r' + 1)) *
                (b'.factorial * b'.factorial * r'.factorial * (n' - r').factorial) := by ring
          rw [hL, hR]
          exact Nat.mul_le_mul_right _ hpoly
        have hpos2 : 0 < (b' + 3).factorial * (b' + 3).factorial *
            (r'.factorial * (n' - r').factorial) := by positivity
        have hmul : (n' + 6).choose (r' + 2) * n'.choose b' *
            ((b' + 3).factorial * (b' + 3).factorial * (r'.factorial * (n' - r').factorial)) ≤
            (n' + 6).choose (b' + 3) * n'.choose r' *
            ((b' + 3).factorial * (b' + 3).factorial * (r'.factorial * (n' - r').factorial)) := by
          rw [hEq2, ← hEq1]
          exact Nat.mul_le_mul_left _ hM1
        exact Nat.le_of_mul_le_mul_right hmul hpos2
      have hcomb : 2 * (n' + 6).choose (r' + 2) * n'.choose b' ≤
          (n' + 6).choose (b' + 3) * n'.choose b' := by
        calc
          2 * (n' + 6).choose (r' + 2) * n'.choose b'
              = 2 * ((n' + 6).choose (r' + 2) * n'.choose b') := by ring
          _ ≤ 2 * ((n' + 6).choose (b' + 3) * n'.choose r') := Nat.mul_le_mul_left 2 hratio
          _ = (n' + 6).choose (b' + 3) * (2 * n'.choose r') := by ring
          _ ≤ (n' + 6).choose (b' + 3) * n'.choose b' := Nat.mul_le_mul_left _ hih
      exact Nat.le_of_mul_le_mul_right hcomb (Nat.choose_pos (by omega))

private theorem two_pow_le_factorial {a : ℕ} (ha : 4 ≤ a) : 2 ^ a ≤ a.factorial := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private theorem imprimitive_b_eq_three {a : ℕ} (ha : 3 ≤ a) :
    a.factorial * 6 ^ a ≤ (3 * a / 2).factorial * (3 * a - 3 * a / 2).factorial := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hL : (k + 1).factorial * 6 ^ (k + 1) = (6 * (k + 1)) * (k.factorial * 6 ^ k) := by
      rw [Nat.factorial_succ, pow_succ']; ring
    rw [hL]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 2 ≤ m := by omega
      have h1 : 3 * (m + m) / 2 = 3 * m := by omega
      have h2 : 3 * (m + m) - 3 * m = 3 * m := by omega
      have h3 : 3 * (m + m + 1) / 2 = 3 * m + 1 := by omega
      have h4 : 3 * (m + m + 1) - (3 * m + 1) = 3 * m + 2 := by omega
      rw [h1, h2] at ih
      rw [h3, h4]
      have hf : (3 * m + 1).factorial * (3 * m + 2).factorial =
          ((3 * m + 1) * (3 * m + 2) * (3 * m + 1)) * ((3 * m).factorial * (3 * m).factorial) := by
        simp [Nat.factorial_succ]; ring
      rw [hf]
      have hsq : 12 ≤ (3 * m + 1) * (3 * m + 2) := by nlinarith
      exact Nat.mul_le_mul (by nlinarith) ih
    · have hm : 1 ≤ m := by omega
      have h1 : 3 * (2 * m + 1) / 2 = 3 * m + 1 := by omega
      have h2 : 3 * (2 * m + 1) - (3 * m + 1) = 3 * m + 2 := by omega
      have h3 : 3 * (2 * m + 1 + 1) / 2 = 3 * m + 3 := by omega
      have h4 : 3 * (2 * m + 1 + 1) - (3 * m + 3) = 3 * m + 3 := by omega
      rw [h1, h2] at ih
      rw [h3, h4]
      have hf : (3 * m + 3).factorial * (3 * m + 3).factorial =
          ((3 * m + 3) * (3 * m + 2) * (3 * m + 3)) *
            ((3 * m + 1).factorial * (3 * m + 2).factorial) := by
        simp [Nat.factorial_succ]; ring
      rw [hf]
      have hsq : 12 ≤ (3 * m + 3) * (3 * m + 2) := by nlinarith
      exact Nat.mul_le_mul (by nlinarith) ih

private theorem pow_mul_factorial_le_factorial_add (m d : ℕ) :
    (m + 1) ^ d * m.factorial ≤ (m + d).factorial := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Nat.add_assoc, Nat.factorial_succ, mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

private theorem imprimitive_a_ge_three {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) (hab : 9 ≤ a * b) :
    a.factorial * b.factorial ^ a ≤ (a * b / 2).factorial * (a * b - a * b / 2).factorial := by
  by_cases hb2 : b = 2
  · subst hb2
    have ha5 : 5 ≤ a := by omega
    have h1 : a * 2 / 2 = a := by omega
    rw [h1, show a * 2 - a = a by omega, show Nat.factorial 2 = 2 by decide]
    exact Nat.mul_le_mul_left _ (two_pow_le_factorial (by omega))
  · have hb3 : 3 ≤ b := by omega
    clear hb2 hab hb
    induction b, hb3 using Nat.le_induction with
    | base =>
      simpa only [mul_comm a 3, show Nat.factorial 3 = 6 by decide] using
        imprimitive_b_eq_three ha
    | succ k hk ih =>
      have hL : a.factorial * (k + 1).factorial ^ a =
          (k + 1) ^ a * (a.factorial * k.factorial ^ a) := by
        rw [Nat.factorial_succ, mul_pow]; ring
      rw [hL]
      have hmul : a * (k + 1) = a * k + a := by ring
      set p := a * k / 2
      set q := a * k - a * k / 2
      set p' := a * (k + 1) / 2
      set q' := a * (k + 1) - a * (k + 1) / 2
      have hp : p ≤ p' := by omega
      have hq : q ≤ q' := by omega
      have hsum : (p' - p) + (q' - q) = a := by omega
      have h3k : 3 * k ≤ a * k := Nat.mul_le_mul_right k ha
      have hkp : k + 1 ≤ p + 1 := by omega
      have hkq : k + 1 ≤ q + 1 := by omega
      have hfp : (k + 1) ^ (p' - p) * p.factorial ≤ p'.factorial := by
        calc
          (k + 1) ^ (p' - p) * p.factorial ≤ (p + 1) ^ (p' - p) * p.factorial :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hkp _)
          _ ≤ (p + (p' - p)).factorial := pow_mul_factorial_le_factorial_add p (p' - p)
          _ = p'.factorial := by rw [Nat.add_sub_of_le hp]
      have hfq : (k + 1) ^ (q' - q) * q.factorial ≤ q'.factorial := by
        calc
          (k + 1) ^ (q' - q) * q.factorial ≤ (q + 1) ^ (q' - q) * q.factorial :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hkq _)
          _ ≤ (q + (q' - q)).factorial := pow_mul_factorial_le_factorial_add q (q' - q)
          _ = q'.factorial := by rw [Nat.add_sub_of_le hq]
      have hprod := Nat.mul_le_mul hfp hfq
      have hpow : (k + 1) ^ (p' - p) * (k + 1) ^ (q' - q) = (k + 1) ^ a := by
        rw [← pow_add, hsum]
      calc
        (k + 1) ^ a * (a.factorial * k.factorial ^ a)
            ≤ (k + 1) ^ a * (p.factorial * q.factorial) := Nat.mul_le_mul_left _ ih
        _ = ((k + 1) ^ (p' - p) * p.factorial) * ((k + 1) ^ (q' - q) * q.factorial) := by
              rw [← hpow]; ring
        _ ≤ p'.factorial * q'.factorial := hprod

private theorem imprimitive_choose_mul_wreath_le_factorial {a b r : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : 9 ≤ a * b) (hr3 : 3 * r < a * b) :
    (a * b).choose r * (a.factorial * b.factorial ^ a) ≤ (a * b).factorial := by
  by_cases ha2 : a = 2
  · subst ha2
    have hb5 : 5 ≤ b := by omega
    have h1 := two_mul_choose_le_central_binom hb5 hr3
    have h2 := Nat.choose_mul_factorial_mul_factorial (n := 2 * b) (k := b) (by omega)
    rw [show 2 * b - b = b by omega] at h2
    calc
      (2 * b).choose r * (Nat.factorial 2 * b.factorial ^ 2)
          = (2 * (2 * b).choose r) * b.factorial * b.factorial := by
            rw [show Nat.factorial 2 = 2 by decide]; ring
      _ ≤ (2 * b).choose b * b.factorial * b.factorial :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
      _ = (2 * b).factorial := h2
  · have ha3 : 3 ≤ a := by omega
    have h1 := imprimitive_a_ge_three ha3 hb hab
    have hch : (a * b).choose r ≤ (a * b).choose (a * b / 2) := Nat.choose_le_middle r (a * b)
    have h2 := Nat.choose_mul_factorial_mul_factorial (n := a * b) (k := a * b / 2)
      (Nat.div_le_self _ _)
    calc
      (a * b).choose r * (a.factorial * b.factorial ^ a)
          ≤ (a * b).choose (a * b / 2) *
              ((a * b / 2).factorial * (a * b - a * b / 2).factorial) :=
            Nat.mul_le_mul hch h1
      _ = (a * b).factorial := by rw [← mul_assoc]; exact h2

end ArithmeticBounds

/-! ### Degree 10 Primitive Exclusion -/

section DegreeTen

private def stdTwoSubgroupFin10 : Subgroup (Perm (Fin 10)) where
  carrier := {σ |
    (∀ x : Fin 10, (σ x).1 < 8 ↔ x.1 < 8) ∧
    (∀ x y : Fin 10, x.1 / 2 = y.1 / 2 → (σ x).1 / 2 = (σ y).1 / 2) ∧
    (∀ x y : Fin 10, x.1 / 4 = y.1 / 4 → (σ x).1 / 4 = (σ y).1 / 4)}
  one_mem' := ⟨fun _ => Iff.rfl, fun _ _ h => h, fun _ _ h => h⟩
  mul_mem' := fun {a b} ⟨ha0, ha1, ha2⟩ ⟨hb0, hb1, hb2⟩ =>
    ⟨fun x => (ha0 (b x)).trans (hb0 x),
     fun x y h => ha1 _ _ (hb1 x y h),
     fun x y h => ha2 _ _ (hb2 x y h)⟩
  inv_mem' := by
    rintro a ⟨ha0, ha1, ha2⟩
    have hinv0 : ∀ x : Fin 10, (a⁻¹ x).1 < 8 ↔ x.1 < 8 := fun x => by
      have := ha0 (a⁻¹ x); simpa using this.symm
    refine ⟨hinv0, ?_, ?_⟩
    · intro x y hxy
      by_contra hne
      have hcard : ∀ i : Fin 5,
          ((Finset.univ.filter fun z : Fin 10 => z.1 / 2 = i.1).image a) =
            Finset.univ.filter fun z : Fin 10 => z.1 / 2 = (a ⟨2 * i.1, by omega⟩).1 / 2 := by
        intro i
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro u hu
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1 z ⟨2 * i.1, by omega⟩ ?_⟩
          have hz' := (Finset.mem_filter.mp hz).2; dsimp; omega
        · rw [Finset.card_image_of_injective _ a.injective]
          have hc : ∀ m : Fin 5, (Finset.univ.filter fun z : Fin 10 => z.1 / 2 = m.1).card = 2 := by
            intro m; fin_cases m <;> decide
          have hm1 := hc i
          have hm2 := hc ⟨(a ⟨2 * i.1, by omega⟩).1 / 2, by omega⟩
          rw [hm1, hm2]
      let i : Fin 5 := ⟨(a⁻¹ x).1 / 2, by omega⟩
      let j : Fin 5 := ⟨(a⁻¹ y).1 / 2, by omega⟩
      have hx_in : x ∈ (Finset.univ.filter fun z : Fin 10 => z.1 / 2 = i.1).image a :=
        Finset.mem_image.mpr ⟨a⁻¹ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, by simp⟩
      rw [hcard i] at hx_in
      have hy_in : y ∈ (Finset.univ.filter fun z : Fin 10 => z.1 / 2 = j.1).image a :=
        Finset.mem_image.mpr ⟨a⁻¹ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, by simp⟩
      rw [hcard j] at hy_in
      have hsame : (a ⟨2 * i.1, by omega⟩).1 / 2 = (a ⟨2 * j.1, by omega⟩).1 / 2 := by
        have h1 := (Finset.mem_filter.mp hx_in).2
        have h2 := (Finset.mem_filter.mp hy_in).2
        omega
      have hEqImg : (Finset.univ.filter fun z : Fin 10 => z.1 / 2 = i.1).image a =
          (Finset.univ.filter fun z : Fin 10 => z.1 / 2 = j.1).image a := by
        rw [hcard i, hcard j, hsame]
      have hpre := Finset.image_injective a.injective hEqImg
      have hmem : a⁻¹ x ∈ Finset.univ.filter fun z : Fin 10 => z.1 / 2 = j.1 := by
        rw [← hpre]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      exact hne (Finset.mem_filter.mp hmem).2
    · intro x y hxy
      by_cases hx8 : x.1 < 8
      · have hy8 : y.1 < 8 := by omega
        have hainvx8 : (a⁻¹ x).1 < 8 := (hinv0 x).mpr hx8
        have hainvy8 : (a⁻¹ y).1 < 8 := (hinv0 y).mpr hy8
        by_contra hne
        have hcard4 : ∀ k : Fin 2,
            ((Finset.univ.filter fun z : Fin 10 => z.1 / 4 = k.1).image a) =
              Finset.univ.filter fun z : Fin 10 => z.1 / 4 = (a ⟨4 * k.1, by omega⟩).1 / 4 := by
          intro k
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro u hu
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2 z ⟨4 * k.1, by omega⟩ ?_⟩
            have hz' := (Finset.mem_filter.mp hz).2; dsimp; omega
          · rw [Finset.card_image_of_injective _ a.injective]
            have hlt8 : (a ⟨4 * k.1, by omega⟩).1 < 8 := (ha0 ⟨4 * k.1, by omega⟩).mpr (by
              dsimp; omega)
            have hc : ∀ m : Fin 2, (Finset.univ.filter fun z : Fin 10 => z.1 / 4 = m.1).card = 4 :=
              fun m => by fin_cases m <;> decide
            rw [hc k, hc ⟨(a ⟨4 * k.1, by omega⟩).1 / 4, by omega⟩]
        let i : Fin 2 := ⟨(a⁻¹ x).1 / 4, by omega⟩
        let j : Fin 2 := ⟨(a⁻¹ y).1 / 4, by omega⟩
        have hx_in : x ∈ (Finset.univ.filter fun z : Fin 10 => z.1 / 4 = i.1).image a :=
          Finset.mem_image.mpr ⟨a⁻¹ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, by simp⟩
        rw [hcard4 i] at hx_in
        have hy_in : y ∈ (Finset.univ.filter fun z : Fin 10 => z.1 / 4 = j.1).image a :=
          Finset.mem_image.mpr ⟨a⁻¹ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, by simp⟩
        rw [hcard4 j] at hy_in
        have hsame : (a ⟨4 * i.1, by omega⟩).1 / 4 = (a ⟨4 * j.1, by omega⟩).1 / 4 := by
          have h1 := (Finset.mem_filter.mp hx_in).2
          have h2 := (Finset.mem_filter.mp hy_in).2
          omega
        have hEqImg : (Finset.univ.filter fun z : Fin 10 => z.1 / 4 = i.1).image a =
            (Finset.univ.filter fun z : Fin 10 => z.1 / 4 = j.1).image a := by
          rw [hcard4 i, hcard4 j, hsame]
        have hpre := Finset.image_injective a.injective hEqImg
        have hmem : a⁻¹ x ∈ Finset.univ.filter fun z : Fin 10 => z.1 / 4 = j.1 := by
          rw [← hpre]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        exact hne (Finset.mem_filter.mp hmem).2
      · have hy8 : ¬ y.1 < 8 := by omega
        have hainvx8 : ¬ (a⁻¹ x).1 < 8 := fun h => hx8 ((hinv0 x).mp h)
        have hainvy8 : ¬ (a⁻¹ y).1 < 8 := fun h => hy8 ((hinv0 y).mp h)
        omega

private theorem isPGroup_two_stdTwoSubgroupFin10 : IsPGroup 2 stdTwoSubgroupFin10 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [IsPGroup.iff_orderOf]
  intro g
  have hpow8 : g ^ 8 = 1 := by
    have hq2 : ∀ x : Fin 10, ((g.1 ^ 2) x).1 / 4 = x.1 / 4 := by
      intro x
      change (g.1 (g.1 x)).1 / 4 = x.1 / 4
      by_cases hx8 : x.1 < 8
      · have hgx8 : (g.1 x).1 < 8 := (g.2.1 x).mpr hx8
        have hggx8 : (g.1 (g.1 x)).1 < 8 := (g.2.1 (g.1 x)).mpr hgx8
        by_cases hsame : (g.1 x).1 / 4 = x.1 / 4
        · exact (g.2.2.2 (g.1 x) x hsame).trans hsame
        · have hne2 : (g.1 (g.1 x)).1 / 4 ≠ (g.1 x).1 / 4 := by
            intro hEq
            have hinv := (stdTwoSubgroupFin10.inv_mem g.2).2.2 (g.1 (g.1 x)) (g.1 x) hEq
            simp only [Perm.inv_def, Equiv.symm_apply_apply] at hinv
            exact hsame hinv
          omega
      · have hgx8 : ¬ (g.1 x).1 < 8 := fun h => hx8 ((g.2.1 x).mp h)
        have hggx8 : ¬ (g.1 (g.1 x)).1 < 8 := fun h => hgx8 ((g.2.1 (g.1 x)).mp h)
        omega
    let h : stdTwoSubgroupFin10 := g ^ 2
    have hp4 : ∀ x : Fin 10, ((h.1 ^ 2) x).1 / 2 = x.1 / 2 := by
      intro x
      change (h.1 (h.1 x)).1 / 2 = x.1 / 2
      have hhq1 : (h.1 x).1 / 4 = x.1 / 4 := hq2 x
      have hhq2 : (h.1 (h.1 x)).1 / 4 = x.1 / 4 := (hq2 (h.1 x)).trans hhq1
      by_cases hsame : (h.1 x).1 / 2 = x.1 / 2
      · exact (h.2.2.1 (h.1 x) x hsame).trans hsame
      · have hne2 : (h.1 (h.1 x)).1 / 2 ≠ (h.1 x).1 / 2 := by
          intro hEq
          have hinv := (stdTwoSubgroupFin10.inv_mem h.2).2.1 (h.1 (h.1 x)) (h.1 x) hEq
          simp only [Perm.inv_def, Equiv.symm_apply_apply] at hinv
          exact hsame hinv
        omega
    let u : stdTwoSubgroupFin10 := h ^ 2
    have hu2 : u ^ 2 = 1 := by
      apply Subtype.ext; ext x
      change ((u.1 (u.1 x) : Fin 10) : ℕ) = x.1
      have hup1 : (u.1 x).1 / 2 = x.1 / 2 := hp4 x
      have hup2 : (u.1 (u.1 x)).1 / 2 = x.1 / 2 := (hp4 (u.1 x)).trans hup1
      by_cases hsame : u.1 x = x
      · rw [hsame, hsame]
      · have hne2 : u.1 (u.1 x) ≠ u.1 x := fun e => hsame (u.1.injective e)
        have h1 : (u.1 x).1 ≠ x.1 := fun e => hsame (Fin.ext e)
        have h2 : (u.1 (u.1 x)).1 ≠ (u.1 x).1 := fun e => hne2 (Fin.ext e)
        omega
    have heq : g ^ 8 = u ^ 2 := by simp only [u, h, ← pow_mul]
    rw [heq, hu2]
  have hdvd : orderOf g ∣ 2 ^ 3 := orderOf_dvd_of_pow_eq_one (by simpa using hpow8)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨k, hk⟩

private lemma isCycle_conj {α : Type*} [Finite α] {c σ : Perm α}
    (hc : c.IsCycle) : (σ * c * σ⁻¹).IsCycle := by
  let _ := Fintype.ofFinite α
  classical
  rw [← Perm.card_cycleType_eq_one, Perm.cycleType_conj, Perm.card_cycleType_eq_one]
  exact hc

private lemma card_support_conj {α : Type*} [Fintype α] [DecidableEq α] (c σ : Perm α) :
    (σ * c * σ⁻¹).support.card = c.support.card := by
  rw [← Perm.sum_cycleType, ← Perm.sum_cycleType, Perm.cycleType_conj]

private lemma isThreeCycle_conj {α : Type*} [Fintype α] [DecidableEq α] {c σ : Perm α}
    (hc : c.IsThreeCycle) : (σ * c * σ⁻¹).IsThreeCycle := by
  rw [Perm.IsThreeCycle, Perm.cycleType_conj]
  exact hc

/-- Degree-10 primitive exclusion: no proper primitive subgroup `K < A_10` has `K.index < 120`. -/
private theorem not_isPreprimitive_card_ten_index_lt {α : Type*} [Fintype α] [DecidableEq α]
    (h10 : Fintype.card α = 10) {K : Subgroup (alternatingGroup α)}
    (hprim : MulAction.IsPreprimitive (K.map (alternatingGroup α).subtype) α)
    (hne : K ≠ ⊤) (hidx : K.index < 120) : False := by
  classical
  let e : α ≃ Fin 10 := Fintype.equivFinOfCardEq h10
  let φS : Perm α ≃* Perm (Fin 10) := e.permCongrHom
  let φA : alternatingGroup α ≃* alternatingGroup (Fin 10) :=
    { toFun := fun g => ⟨φS g.1, by
        rw [Perm.mem_alternatingGroup]
        change Perm.sign (e.permCongr g.1) = 1
        rw [Perm.sign_permCongr]; exact Perm.mem_alternatingGroup.mp g.2⟩
      invFun := fun g => ⟨φS.symm g.1, by
        rw [Perm.mem_alternatingGroup]
        change Perm.sign (e.symm.permCongr g.1) = 1
        rw [Perm.sign_permCongr]; exact Perm.mem_alternatingGroup.mp g.2⟩
      left_inv := fun g => Subtype.ext (φS.symm_apply_apply g.1)
      right_inv := fun g => Subtype.ext (φS.apply_symm_apply g.1)
      map_mul' := fun a b => Subtype.ext (map_mul φS a.1 b.1) }
  let K₀ : Subgroup (alternatingGroup (Fin 10)) := K.map φA.toMonoidHom
  let G₀ : Subgroup (Perm (Fin 10)) := K₀.map (alternatingGroup (Fin 10)).subtype
  have hK₀_idx : K₀.index = K.index := by
    have h1 := Subgroup.index_mul_card K₀
    have h2 := Subgroup.index_mul_card K
    have hcardA : Nat.card (alternatingGroup (Fin 10)) = Nat.card (alternatingGroup α) :=
      Nat.card_congr φA.symm.toEquiv
    have hcardK : Nat.card K₀ = Nat.card K :=
      Nat.card_congr (Equiv.ofBijective (fun x : K => (⟨φA x.1, ⟨x.1, x.2, rfl⟩⟩ : K₀))
        ⟨fun a b h => Subtype.ext (φA.injective (congrArg Subtype.val h)),
         fun ⟨y, x, hx, hy⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩).symm
    rw [hcardA, hcardK] at h1
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans h2.symm)
  have hK₀_ne : K₀ ≠ ⊤ := fun h => hne (by
    rw [eq_top_iff]; intro x _; have : φA x ∈ K₀ := h ▸ trivial
    obtain ⟨y, hy, hyx⟩ := this; exact φA.injective hyx ▸ hy)
  have hG₀_eq : G₀ = (K.map (alternatingGroup α).subtype).map φS.toMonoidHom := by
    ext σ; simp only [G₀, K₀, Subgroup.mem_map]; constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨g.1, ⟨g, hg, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨φA g, ⟨g, hg, rfl⟩, rfl⟩
  have hprim₀ : MulAction.IsPreprimitive G₀ (Fin 10) := by
    rw [hG₀_eq]; exact (e.isPreprimitive_map_permCongrHom_iff _).mpr hprim
  have hnoA₀ : ¬ alternatingGroup (Fin 10) ≤ G₀ := fun hle => hK₀_ne (by
    rw [eq_top_iff]; intro g _
    obtain ⟨g', hg', hgg'⟩ := hle g.2
    exact Subtype.ext hgg' ▸ hg')
  have hno3₀ : ∀ g ∈ G₀, ¬ g.IsThreeCycle := fun g hg h3 =>
    hnoA₀ (Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim₀ h3 hg)
  have hboch : 60 ≤ K₀.index := by
    have hb := bochert_index_ge_factorial hprim₀ hnoA₀
    rw [Fintype.card_fin] at hb
    have h5f : ((10 + 1) / 2).factorial = 120 := by decide
    rw [h5f] at hb
    have hGidx : G₀.index = 2 * K₀.index := by
      have h1 := Subgroup.index_mul_card G₀
      have h2 := Subgroup.index_mul_card K₀
      have hcardG : Nat.card G₀ = Nat.card K₀ :=
        Nat.card_congr (Equiv.ofBijective
          (fun x : K₀ => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : G₀))
          ⟨fun a b h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : G₀ → Perm (Fin 10)) h)),
           fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩).symm
      have hcardS : Nat.card (Perm (Fin 10)) = 2 * Nat.card (alternatingGroup (Fin 10)) := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact two_mul_card_alternatingGroup.symm
      rw [hcardS, hcardG, ← h2] at h1
      have : G₀.index * Nat.card K₀ = (2 * K₀.index) * Nat.card K₀ := by linarith
      exact Nat.eq_of_mul_eq_mul_right Nat.card_pos this
    omega
  have hcardA10 : Nat.card (alternatingGroup (Fin 10)) = 1814400 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]; decide
  have hmul10 : K₀.index * Nat.card K₀ = 1814400 := by
    rw [← hcardA10]; exact Subgroup.index_mul_card K₀
  have h7dvd : 7 ∣ K₀.index := by
    have h7not : ¬ 7 ∣ Nat.card K₀ := by
      intro h7
      have : Fact (Nat.Prime 7) := ⟨by decide⟩
      let _ : Fintype K₀ := Fintype.ofFinite K₀
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := K₀) 7
        (by rwa [← Nat.card_eq_fintype_card])
      have hord : orderOf (x.1 : Perm (Fin 10)) = 7 := by
        have h1 : orderOf x.1 = 7 := by rw [Subgroup.orderOf_coe]; exact hx
        rw [Subgroup.orderOf_coe]; exact h1
      have hcyc : (x.1 : Perm (Fin 10)).IsCycle ∧ (x.1 : Perm (Fin 10)).support.card = 7 := by
        have hne1 : (x.1 : Perm (Fin 10)) ≠ 1 := fun h => by rw [h, orderOf_one] at hord; omega
        have hct_ne : (x.1 : Perm (Fin 10)).cycleType ≠ 0 := by
          simpa [Perm.cycleType_eq_zero] using hne1
        have hlcm : (x.1 : Perm (Fin 10)).cycleType.lcm = 7 := by
          rw [Perm.lcm_cycleType]; exact hord
        have h7mem : 7 ∈ (x.1 : Perm (Fin 10)).cycleType := by
          by_contra hnot
          have hall : ∀ m ∈ (x.1 : Perm (Fin 10)).cycleType, m ∣ 7 := fun m hm =>
            (Multiset.dvd_lcm hm).trans (hlcm ▸ dvd_rfl)
          have h1 : ∀ m ∈ (x.1 : Perm (Fin 10)).cycleType, m = 1 := fun m hm => by
            rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (hall m hm) with h | h
            · exact h
            · exact absurd (h ▸ hm) hnot
          obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hct_ne
          have h2 := Perm.two_le_of_mem_cycleType hm
          have := h1 m hm; omega
        have hsum_le : (x.1 : Perm (Fin 10)).cycleType.sum ≤ 10 := by
          rw [Perm.sum_cycleType]; exact Finset.card_le_univ _
        have hct_eq : (x.1 : Perm (Fin 10)).cycleType = {7} := by
          obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h7mem
          have hsz : s = 0 := by
            by_contra hs0
            obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hs0
            have hm2 := Perm.two_le_of_mem_cycleType (hs.symm ▸ Multiset.mem_cons_of_mem hm)
            have hmdvd : m ∣ 7 := (Multiset.dvd_lcm (hs.symm ▸ Multiset.mem_cons_of_mem hm)).trans
              (hlcm ▸ dvd_rfl)
            rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hmdvd with hm1 | rfl
            · omega
            · rw [hs, Multiset.sum_cons] at hsum_le
              have := Multiset.le_sum_of_mem hm; omega
          rw [hs, hsz]; rfl
        refine ⟨Perm.card_cycleType_eq_one.mp (by rw [hct_eq]; simp), ?_⟩
        rw [← Perm.sum_cycleType, hct_eq]; simp
      exact hnoA₀ (TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hprim₀
        (by decide) (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])
        hcyc.1 hcyc.2 ⟨x.1, x.2, rfl⟩)
    have h7A : 7 ∣ K₀.index * Nat.card K₀ := by rw [hmul10]; decide
    exact ((by decide : Nat.Prime 7).dvd_mul.mp h7A).resolve_right h7not
  have hsylow_conj : ∀ {p k : ℕ} [Fact (Nat.Prime p)],
      Nat.factorization 1814400 p = k → p ^ k ∣ Nat.card K₀ →
      ∀ (Q : Subgroup (alternatingGroup (Fin 10))), IsPGroup p Q →
        ∃ σ : alternatingGroup (Fin 10), ∀ q ∈ Q, σ * q * σ⁻¹ ∈ K₀ := by
    intro p k hp hfac hdvd Q hQ
    obtain ⟨P, hPcard, hPK⟩ := Sylow.exists_subgroup_card_pow_prime_le hp.out K₀ hdvd
    have hP_sylow_card :
        Nat.card P = p ^ (Nat.card (alternatingGroup (Fin 10))).factorization p := by
      rw [hcardA10, hfac]; exact hPcard
    let P_syl : Sylow p (alternatingGroup (Fin 10)) := Sylow.ofCard P hP_sylow_card
    obtain ⟨Q_syl, hQQ⟩ := hQ.exists_le_sylow
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (alternatingGroup (Fin 10)) Q_syl P_syl
    refine ⟨σ, fun q hq => hPK ?_⟩
    have hmem : σ * q * σ⁻¹ ∈ ((σ • Q_syl : Sylow p (alternatingGroup (Fin 10))) :
        Set (alternatingGroup (Fin 10))) := by
      rw [Sylow.coe_smul]
      exact ⟨q, hQQ hq, rfl⟩
    rw [hσ] at hmem
    exact hmem
  have h5dvd : 5 ∣ K₀.index := by
    have h25not : ¬ 5 ^ 2 ∣ Nat.card K₀ := by
      intro h25
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      let c5 : Perm (Fin 10) :=
        Equiv.swap 0 4 * Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1
      have hc5_alt : c5 ∈ alternatingGroup (Fin 10) := by
        rw [Perm.mem_alternatingGroup]
        simp only [c5, map_mul, Perm.sign_swap (by decide : (0 : Fin 10) ≠ 4),
          Perm.sign_swap (by decide : (0 : Fin 10) ≠ 3),
          Perm.sign_swap (by decide : (0 : Fin 10) ≠ 2),
          Perm.sign_swap (by decide : (0 : Fin 10) ≠ 1)]
        decide
      let c5A : alternatingGroup (Fin 10) := ⟨c5, hc5_alt⟩
      have hc5_pow : c5A ^ 5 = 1 := Subtype.ext (by change c5 ^ 5 = 1; decide)
      have hQ5 : IsPGroup 5 (Subgroup.zpowers c5A) := by
        have hdvd5 : orderOf c5A ∣ 5 := orderOf_dvd_of_pow_eq_one hc5_pow
        have hcard : Nat.card (Subgroup.zpowers c5A) = orderOf c5A := Nat.card_zpowers c5A
        rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd5 with h1 | h5
        · exact IsPGroup.of_card (n := 0) (by rw [hcard, h1, pow_zero])
        · exact IsPGroup.of_card (n := 1) (by rw [hcard, h5, pow_one])
      have hfac5 : Nat.factorization 1814400 5 = 2 := by
        have h1 : 1814400 = 5 ^ 2 * 72576 := by decide
        rw [h1, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide)]
      obtain ⟨σ, hσ⟩ := hsylow_conj hfac5 h25 (Subgroup.zpowers c5A) hQ5
      have hmem : (σ * c5A * σ⁻¹ : alternatingGroup (Fin 10)) ∈ K₀ :=
        hσ c5A (Subgroup.mem_zpowers c5A)
      have hc5_cyc : c5.IsCycle := by
        refine ⟨0, by decide, fun y hy => ?_⟩
        fin_cases y <;> simp only [c5] at hy ⊢
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩
        · exact ⟨3, by decide⟩
        · exact ⟨4, by decide⟩
        all_goals exact absurd (by decide) hy
      have hc5_card : c5.support.card = 5 := by decide
      exact hnoA₀ (TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hprim₀
        (by decide) (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
        (isCycle_conj hc5_cyc) ((card_support_conj c5 σ.1).trans hc5_card)
        ⟨σ * c5A * σ⁻¹, hmem, rfl⟩)
    by_contra h5not
    have h25 : 5 ^ 2 ∣ Nat.card K₀ := by
      have h25A : 5 ^ 2 ∣ K₀.index * Nat.card K₀ := by rw [hmul10]; decide
      have hcop : Nat.Coprime (5 ^ 2) K₀.index :=
        Nat.Coprime.pow_left 2 ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5not)
      exact hcop.dvd_of_dvd_mul_left h25A
    exact h25not h25
  have h35 : 35 ∣ K₀.index := by
    have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 5 7) h5dvd h7dvd
    simpa using this
  have hcases : K₀.index = 70 ∨ K₀.index = 105 := by
    obtain ⟨m, hm⟩ := h35
    have : m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl <;> omega
  rcases hcases with h70 | h105
  · have h81 : 3 ^ 4 ∣ Nat.card K₀ := by
      rw [h70] at hmul10
      have : Nat.card K₀ = 25920 := by omega
      rw [this]; decide
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let c3 : Perm (Fin 10) := Equiv.swap 0 2 * Equiv.swap 0 1
    have hc3_alt : c3 ∈ alternatingGroup (Fin 10) := swap_mul_swap_mem_alt (by decide) (by decide)
    let c3A : alternatingGroup (Fin 10) := ⟨c3, hc3_alt⟩
    have hc3_pow : c3A ^ 3 = 1 := Subtype.ext (by change c3 ^ 3 = 1; decide)
    have hQ3 : IsPGroup 3 (Subgroup.zpowers c3A) := by
      have hdvd3 : orderOf c3A ∣ 3 := orderOf_dvd_of_pow_eq_one hc3_pow
      have hcard : Nat.card (Subgroup.zpowers c3A) = orderOf c3A := Nat.card_zpowers c3A
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd3 with h1 | h3
      · exact IsPGroup.of_card (n := 0) (by rw [hcard, h1, pow_zero])
      · exact IsPGroup.of_card (n := 1) (by rw [hcard, h3, pow_one])
    have hfac3 : Nat.factorization 1814400 3 = 4 := by
      have h1 : 1814400 = 3 ^ 4 * 22400 := by decide
      rw [h1, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide)]
    obtain ⟨σ, hσ⟩ := hsylow_conj hfac3 h81 (Subgroup.zpowers c3A) hQ3
    have hmem : (σ * c3A * σ⁻¹ : alternatingGroup (Fin 10)) ∈ K₀ :=
      hσ c3A (Subgroup.mem_zpowers c3A)
    have h3 : (σ.1 * c3 * σ.1⁻¹).IsThreeCycle :=
      isThreeCycle_conj (Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide))
    exact hno3₀ _ ⟨σ * c3A * σ⁻¹, hmem, rfl⟩ h3
  · have h128 : 2 ^ 7 ∣ Nat.card K₀ := by
      rw [h105] at hmul10
      have : Nat.card K₀ = 17280 := by omega
      rw [this]; decide
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let Q₂ : Subgroup (alternatingGroup (Fin 10)) :=
      stdTwoSubgroupFin10.subgroupOf (alternatingGroup (Fin 10))
    have hQ₂ : IsPGroup 2 Q₂ := by
      let f : Q₂ →* stdTwoSubgroupFin10 :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      exact isPGroup_two_stdTwoSubgroupFin10.of_injective f
        (fun a b h => Subtype.ext (Subtype.ext
          (congrArg (Subtype.val : stdTwoSubgroupFin10 → Perm (Fin 10)) h)))
    have hfac2 : Nat.factorization 1814400 2 = 7 := by
      have h1 : 1814400 = 2 ^ 7 * 14175 := by decide
      rw [h1, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide)]
    obtain ⟨σ, hσ⟩ := hsylow_conj hfac2 h128 Q₂ hQ₂
    let G₁ : Subgroup (Perm (Fin 10)) := G₀.map σ.1⁻¹.permCongrHom.toMonoidHom
    have hprim₁ : MulAction.IsPreprimitive G₁ (Fin 10) :=
      (σ.1⁻¹.isPreprimitive_map_permCongrHom_iff G₀).mpr hprim₀
    have hno3₁ : ∀ g ∈ G₁, ¬ g.IsThreeCycle := by
      rintro _ ⟨g, hg, rfl⟩ h3
      have heq : σ.1⁻¹.permCongrHom.toMonoidHom g = σ.1⁻¹ * g * σ.1 := by
        change σ.1⁻¹.permCongrHom g = _
        rw [← Equiv.conj_eq_permCongrHom]; simp
      rw [heq] at h3
      have h3' : g.IsThreeCycle := by
        have := isThreeCycle_conj (σ := σ.1) h3
        simpa [mul_assoc] using this
      exact hno3₀ g hg h3'
    have hQ₂_le : ∀ q ∈ Q₂, (q : Perm (Fin 10)) ∈ G₁ := by
      intro q hq
      refine ⟨σ.1 * q.1 * σ.1⁻¹, ⟨σ * q * σ⁻¹, hσ q hq, rfl⟩, ?_⟩
      change σ.1⁻¹.permCongrHom _ = _
      rw [← Equiv.conj_eq_permCongrHom]; simp [mul_assoc]
    let t : Fin 4 → Perm (Fin 10) :=
      ![Equiv.swap 0 1 * Equiv.swap 8 9, Equiv.swap 2 3 * Equiv.swap 8 9,
        Equiv.swap 4 5 * Equiv.swap 8 9, Equiv.swap 6 7 * Equiv.swap 8 9]
    let r₀ : Perm (Fin 10) := Equiv.swap 0 1 * Equiv.swap 2 3
    let s₁ : Perm (Fin 10) := Equiv.swap 0 2 * Equiv.swap 1 3
    let s₂ : Perm (Fin 10) :=
      Equiv.swap 0 4 * Equiv.swap 1 5 * Equiv.swap 2 6 * Equiv.swap 3 7
    have ht_mem : ∀ i : Fin 4, t i ∈ G₁ := fun i => by
      have halt : t i ∈ alternatingGroup (Fin 10) := by
        fin_cases i <;> exact swap_mul_swap_mem_alt (by decide) (by decide)
      have hstd : t i ∈ stdTwoSubgroupFin10 := by
        fin_cases i
        · exact ⟨by decide, by decide, by decide⟩
        · exact ⟨by decide, by decide, by decide⟩
        · exact ⟨by decide, by decide, by decide⟩
        · exact ⟨by decide, by decide, by decide⟩
      exact hQ₂_le ⟨t i, halt⟩ hstd
    have hr₀_mem : r₀ ∈ G₁ := hQ₂_le ⟨r₀, swap_mul_swap_mem_alt (by decide) (by decide)⟩
      ⟨by decide, by decide, by decide⟩
    have hs₁_mem : s₁ ∈ G₁ := hQ₂_le ⟨s₁, swap_mul_swap_mem_alt (by decide) (by decide)⟩
      ⟨by decide, by decide, by decide⟩
    have hs₂_mem : s₂ ∈ G₁ := by
      have halt : s₂ ∈ alternatingGroup (Fin 10) := by
        rw [Perm.mem_alternatingGroup]
        simp only [s₂, map_mul, Perm.sign_swap (by decide : (0 : Fin 10) ≠ 4),
          Perm.sign_swap (by decide : (1 : Fin 10) ≠ 5),
          Perm.sign_swap (by decide : (2 : Fin 10) ≠ 6),
          Perm.sign_swap (by decide : (3 : Fin 10) ≠ 7)]
        decide
      have hstd : s₂ ∈ stdTwoSubgroupFin10 := ⟨by decide, by decide, by decide⟩
      exact hQ₂_le ⟨s₂, halt⟩ hstd
    have hnot_blk : ¬ MulAction.IsBlock G₁ ({8, 9} : Set (Fin 10)) := by
      intro hblk
      rcases hprim₁.isTrivialBlock_of_isBlock hblk with hsub | huniv
      · exact (by decide : (8 : Fin 10) ≠ 9) (hsub (Set.mem_insert 8 _) (by simp))
      · have : (0 : Fin 10) ∈ ({8, 9} : Set (Fin 10)) := huniv ▸ Set.mem_univ 0
        simp at this
    rw [MulAction.isBlock_iff_smul_eq_of_nonempty] at hnot_blk
    push Not at hnot_blk
    obtain ⟨k, ⟨b, hb_img, hb89⟩, hk_ne⟩ := hnot_blk
    have hex_a : ∃ a : Fin 10, a ∈ k • ({8, 9} : Set (Fin 10)) ∧ a.1 < 8 := by
      by_contra hall; push Not at hall
      apply hk_ne
      refine Set.eq_of_subset_of_ncard_le ?_ ?_
      · intro z hz
        have hz8 := hall z hz
        have : z = 8 ∨ z = 9 := by omega
        rcases this with rfl | rfl <;> simp
      · rw [← Set.image_smul, Set.ncard_image_of_injective _ (MulAction.injective k)]
    obtain ⟨a, ha_img, ha8⟩ := hex_a
    let p₁ : Perm (Fin 10) := if a.1 < 4 then 1 else s₂
    have hp₁_mem : p₁ ∈ G₁ := by dsimp [p₁]; split_ifs <;> [exact G₁.one_mem; exact hs₂_mem]
    let a₁ := p₁ a
    have ha₁4 : a₁.1 < 4 := by
      dsimp [a₁, p₁]; split_ifs with h
      · exact h
      · exact (by decide : ∀ x : Fin 10, x.1 < 8 → ¬ x.1 < 4 → (s₂ x).1 < 4) a ha8 h
    let p₂ : Perm (Fin 10) := if a₁.1 < 2 then 1 else s₁
    have hp₂_mem : p₂ ∈ G₁ := by dsimp [p₂]; split_ifs <;> [exact G₁.one_mem; exact hs₁_mem]
    let a₂ := p₂ a₁
    have ha₂2 : a₂.1 < 2 := by
      dsimp [a₂, p₂]; split_ifs with h
      · exact h
      · exact (by decide : ∀ x : Fin 10, x.1 < 4 → ¬ x.1 < 2 → (s₁ x).1 < 2) a₁ ha₁4 h
    let p₃ : Perm (Fin 10) := if a₂ = 0 then 1 else r₀
    have hp₃_mem : p₃ ∈ G₁ := by dsimp [p₃]; split_ifs <;> [exact G₁.one_mem; exact hr₀_mem]
    have ha₃ : p₃ a₂ = 0 := by
      dsimp [p₃]; split_ifs with h
      · exact h
      · exact (by decide : ∀ x : Fin 10, x.1 < 2 → x ≠ 0 → r₀ x = 0) a₂ ha₂2 h
    have hb₃ : p₃ (p₂ (p₁ b)) = b := by
      have hb_cases : b = 8 ∨ b = 9 := by simpa using hb89
      have h1 : p₁ b = b := by
        dsimp [p₁]; split_ifs
        · rfl
        · rcases hb_cases with rfl | rfl <;> decide
      have h2 : p₂ b = b := by
        dsimp [p₂]; split_ifs
        · rfl
        · rcases hb_cases with rfl | rfl <;> decide
      have h3 : p₃ b = b := by
        dsimp [p₃]; split_ifs
        · rfl
        · rcases hb_cases with rfl | rfl <;> decide
      rw [h1, h2, h3]
    let p₄ : Perm (Fin 10) := if b = 8 then 1 else t 1
    have hp₄_mem : p₄ ∈ G₁ := by dsimp [p₄]; split_ifs <;> [exact G₁.one_mem; exact ht_mem 1]
    let p : Perm (Fin 10) := p₄ * p₃ * p₂ * p₁
    have hp_mem : p ∈ G₁ := G₁.mul_mem (G₁.mul_mem (G₁.mul_mem hp₄_mem hp₃_mem) hp₂_mem) hp₁_mem
    have hpa : p a = 0 := by
      change p₄ (p₃ a₂) = 0; rw [ha₃]; dsimp [p₄]; split_ifs <;> decide
    have hpb : p b = 8 := by
      change p₄ (p₃ (p₂ (p₁ b))) = 8; rw [hb₃]
      have hb_cases : b = 8 ∨ b = 9 := by simpa using hb89
      dsimp [p₄]; split_ifs with h
      · exact h
      · rcases hb_cases with rfl | rfl
        · exact absurd rfl h
        · decide
    let k' : Perm (Fin 10) := p * k.1
    have hk'_mem : k' ∈ G₁ := G₁.mul_mem hp_mem k.2
    have hk'89 : (k' 8 = 0 ∧ k' 9 = 8) ∨ (k' 8 = 8 ∧ k' 9 = 0) := by
      obtain ⟨xa, hxa89, hxa⟩ := ha_img
      obtain ⟨xb, hxb89, hxb⟩ := hb_img
      have hka : k' xa = 0 := by change p (k.1 xa) = 0; rw [show k.1 xa = a from hxa, hpa]
      have hkb : k' xb = 8 := by change p (k.1 xb) = 8; rw [show k.1 xb = b from hxb, hpb]
      rcases (by simpa using hxa89 : xa = 8 ∨ xa = 9) with rfl | rfl <;>
        rcases (by simpa using hxb89 : xb = 8 ∨ xb = 9) with rfl | rfl
      · exfalso; exact (by decide : (0 : Fin 10) ≠ 8) (hka.symm.trans hkb)
      · exact Or.inl ⟨hka, hkb⟩
      · exact Or.inr ⟨hkb, hka⟩
      · exfalso; exact (by decide : (0 : Fin 10) ≠ 8) (hka.symm.trans hkb)
    have hex_i : ∃ i : Fin 4,
        k' ⟨2 * i.1, by omega⟩ ∉ ({1, 2, 3} : Finset (Fin 10)) ∧
        k' ⟨2 * i.1 + 1, by omega⟩ ∉ ({1, 2, 3} : Finset (Fin 10)) := by
      by_contra hall; push Not at hall
      let f : Fin 4 → Fin 10 := fun i =>
        if k' ⟨2 * i.1, by omega⟩ ∈ ({1, 2, 3} : Finset (Fin 10)) then
          k' ⟨2 * i.1, by omega⟩
        else k' ⟨2 * i.1 + 1, by omega⟩
      have hf_in : ∀ i : Fin 4, f i ∈ ({1, 2, 3} : Finset (Fin 10)) := fun i => by
        dsimp [f]; split_ifs with h
        · exact h
        · exact hall i h
      have hf_inj : Function.Injective f := by
        intro i j hEq
        dsimp [f] at hEq
        split_ifs at hEq <;>
          (have := congrArg Fin.val (k'.injective hEq); dsimp at this; apply Fin.ext; omega)
      have hle : (Finset.univ.image f).card ≤ ({1, 2, 3} : Finset (Fin 10)).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ => hf_in i)
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hle
      have hc3 : ({1, 2, 3} : Finset (Fin 10)).card = 3 := by decide
      omega
    obtain ⟨i, hi0, hi1⟩ := hex_i
    let z : Perm (Fin 10) := k' * t i * k'⁻¹
    have hz_mem : z ∈ G₁ := G₁.mul_mem (G₁.mul_mem hk'_mem (ht_mem i)) (G₁.inv_mem hk'_mem)
    have hinter : z.support ∩ r₀.support = {0} := by
      have hr₀_supp : r₀.support = {0, 1, 2, 3} := by decide
      have ht_supp : (t i).support = {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩, 8, 9} := by
        fin_cases i
        · change (Equiv.swap (0 : Fin 10) 1 * Equiv.swap 8 9).support = {0, 1, 8, 9}; decide
        · change (Equiv.swap (2 : Fin 10) 3 * Equiv.swap 8 9).support = {2, 3, 8, 9}; decide
        · change (Equiv.swap (4 : Fin 10) 5 * Equiv.swap 8 9).support = {4, 5, 8, 9}; decide
        · change (Equiv.swap (6 : Fin 10) 7 * Equiv.swap 8 9).support = {6, 7, 8, 9}; decide
      have hz_supp : z.support =
          {k' ⟨2 * i.1, by omega⟩, k' ⟨2 * i.1 + 1, by omega⟩, k' 8, k' 9} := by
        have hmap : z.support = (t i).support.map k'.toEmbedding := by
          ext u; simp only [z, Perm.mem_support, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · intro hu; refine ⟨k'⁻¹ u, ?_, by simp⟩
            intro e; apply hu; rw [Perm.mul_apply, Perm.mul_apply, e]; simp
          · rintro ⟨w, hw, rfl⟩ e; apply hw
            have := congrArg (⇑k'⁻¹) e; simpa [Perm.mul_apply] using this
        rw [hmap, ht_supp]; ext u; simp
      rw [hz_supp, hr₀_supp]
      have hne0 : k' ⟨2 * i.1, by omega⟩ ≠ 0 := by
        intro e; rcases hk'89 with ⟨h8, _⟩ | ⟨_, h9⟩
        · have := congrArg Fin.val (k'.injective (e.trans h8.symm)); dsimp at this; omega
        · have := congrArg Fin.val (k'.injective (e.trans h9.symm)); dsimp at this; omega
      have hne1 : k' ⟨2 * i.1 + 1, by omega⟩ ≠ 0 := by
        intro e; rcases hk'89 with ⟨h8, _⟩ | ⟨_, h9⟩
        · have := congrArg Fin.val (k'.injective (e.trans h8.symm)); dsimp at this; omega
        · have := congrArg Fin.val (k'.injective (e.trans h9.symm)); dsimp at this; omega
      ext u
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      rcases hk'89 with ⟨h8, h9⟩ | ⟨h8, h9⟩ <;> rw [h8, h9]
      · constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hu⟩
          · rcases hu with h | h | h | h
            · exact absurd h hne0
            · exact (hi0 (by simp [h])).elim
            · exact (hi0 (by simp [h])).elim
            · exact (hi0 (by simp [h])).elim
          · rcases hu with h | h | h | h
            · exact absurd h hne1
            · exact (hi1 (by simp [h])).elim
            · exact (hi1 (by simp [h])).elim
            · exact (hi1 (by simp [h])).elim
          · rfl
          · simp at hu
        · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
      · constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hu⟩
          · rcases hu with h | h | h | h
            · exact absurd h hne0
            · exact (hi0 (by simp [h])).elim
            · exact (hi0 (by simp [h])).elim
            · exact (hi0 (by simp [h])).elim
          · rcases hu with h | h | h | h
            · exact absurd h hne1
            · exact (hi1 (by simp [h])).elim
            · exact (hi1 (by simp [h])).elim
            · exact (hi1 (by simp [h])).elim
          · simp at hu
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl⟩
    have h3 := isThreeCycle_commutator_of_inter_support_eq_singleton hinter
    have hmem : z * r₀ * z⁻¹ * r₀⁻¹ ∈ G₁ :=
      G₁.mul_mem (G₁.mul_mem (G₁.mul_mem hz_mem hr₀_mem) (G₁.inv_mem hz_mem)) (G₁.inv_mem hr₀_mem)
    exact hno3₁ _ hmem h3

end DegreeTen

/-! ### Imprimitive, Primitive, and Transitive Index Bounds -/

/-- Imprimitive exclusion: if `9 ≤ |α|`, `3 * r < |α|`, and `K ≤ A_n` acts transitively and
imprimitively on `α`, then `(Fintype.card α).choose r ≤ K.index`. -/
theorem imprimitive_index_ge_choose {α : Type*} [Fintype α] [DecidableEq α]
    (h9 : 9 ≤ Fintype.card α) {r : ℕ} (hr3 : 3 * r < Fintype.card α)
    {K : Subgroup (alternatingGroup α)}
    (htrans : MulAction.IsPretransitive (K.map (alternatingGroup α).subtype) α)
    (hnprim : ¬ MulAction.IsPreprimitive (K.map (alternatingGroup α).subtype) α) :
    (Fintype.card α).choose r ≤ K.index := by
  classical
  let G : Subgroup (Perm α) := K.map (alternatingGroup α).subtype
  have hex_blk : ∃ B : Set α, MulAction.IsBlock G B ∧ ¬ MulAction.IsTrivialBlock B := by
    by_contra hall; push Not at hall
    exact hnprim ⟨fun {B} hB => hall B hB⟩
  obtain ⟨B, hBblk, hBnt⟩ := hex_blk
  have hBne : B.Nonempty := by
    by_contra hemp; apply hBnt; left
    rw [Set.not_nonempty_iff_eq_empty.mp hemp]; exact Set.subsingleton_empty
  have hB2 : 2 ≤ B.ncard := by
    by_contra hlt
    apply hBnt; left
    exact Set.ncard_le_one_iff_subsingleton.mp (by omega)
  have hBlt : B.ncard < Fintype.card α := by
    have hne_univ : B ≠ Set.univ := fun h => hBnt (Or.inr h)
    have hlt := Set.ncard_lt_ncard (lt_of_le_of_ne (Set.subset_univ B) hne_univ) (Set.toFinite _)
    simpa [Set.ncard_univ] using hlt
  let ℬ : Set (Set α) := MulAction.orbit G B
  set b := B.ncard
  set a := ℬ.ncard
  have hab : b * a = Fintype.card α := by
    simpa [b, a, ℬ, Nat.card_eq_fintype_card] using
      MulAction.IsBlock.ncard_block_mul_ncard_orbit_eq hBblk hBne
  have ha2 : 2 ≤ a := by
    by_contra ha1
    have : a = 0 ∨ a = 1 := by omega
    rcases this with h0 | h1
    · rw [h0, mul_zero] at hab; omega
    · rw [h1, mul_one] at hab; omega
  have hex_mem : ∀ x : α, ∃ C : ℬ, x ∈ C.1 := by
    intro x
    obtain ⟨x₀, hx₀⟩ := hBne
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x₀ x
    exact ⟨⟨g • B, g, rfl⟩, Set.mem_smul_set.mpr ⟨x₀, hx₀, hg⟩⟩
  let blk : α → ℬ := fun x => (hex_mem x).choose
  have hblk_mem : ∀ x : α, x ∈ (blk x).1 := fun x => (hex_mem x).choose_spec
  have hblk_uniq : ∀ (x : α) (C : ℬ), x ∈ C.1 → blk x = C := by
    intro x C hxC
    apply Subtype.ext
    obtain ⟨g₁, hg₁⟩ := (blk x).2
    obtain ⟨g₂, hg₂⟩ := C.2
    dsimp only at hg₁ hg₂
    rw [← hg₁, ← hg₂]
    exact MulAction.isBlock_iff_smul_eq_smul_of_nonempty.mp hBblk
      ⟨x, hg₁ ▸ hblk_mem x, hg₂ ▸ hxC⟩
  have hblk_card : ∀ C : ℬ, (Finset.univ.filter fun x : α => blk x = C).card = b := by
    intro C
    obtain ⟨g, hg⟩ := C.2
    have hset : ((Finset.univ.filter fun x : α => blk x = C) : Set α) = C.1 := by
      ext x; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨fun h => h ▸ hblk_mem x, fun h => hblk_uniq x C h⟩
    have hnc : (Finset.univ.filter fun x : α => blk x = C).card = C.1.ncard := by
      rw [← hset, Set.ncard_coe_finset]
    rw [hnc, ← hg]
    exact Set.ncard_image_of_injective B g.1.injective
  let W : Subgroup (Perm α) :=
    { carrier := {σ | ∀ x y : α, blk x = blk y ↔ blk (σ x) = blk (σ y)}
      one_mem' := fun _ _ => Iff.rfl
      mul_mem' := fun ha hb x y => (hb x y).trans (ha _ _)
      inv_mem' := fun {σ} hσ x y => by
        have := hσ (σ⁻¹ x) (σ⁻¹ y)
        simpa using this.symm }
  have hGW : G ≤ W := by
    intro g hg x y
    have hg_blk : ∀ z : α, blk (g z) = ⟨(⟨g, hg⟩ : G) • (blk z).1, by
        obtain ⟨h, hh⟩ := (blk z).2
        dsimp only at hh
        exact ⟨⟨g, hg⟩ * h, by change ((⟨g, hg⟩ : G) * h) • B = _; rw [mul_smul, hh]⟩⟩ := fun z =>
      hblk_uniq (g z) _ (Set.mem_smul_set.mpr ⟨z, hblk_mem z, rfl⟩)
    rw [hg_blk x, hg_blk y]
    constructor
    · intro h; apply Subtype.ext; dsimp; rw [h]
    · intro h
      have h1 : (⟨g, hg⟩ : G) • (blk x).1 = (⟨g, hg⟩ : G) • (blk y).1 := congrArg Subtype.val h
      apply Subtype.ext
      have := congrArg (fun s => (⟨g, hg⟩ : G)⁻¹ • s) h1
      simpa using this
  have hrep : ∀ C : ℬ, ∃ x : α, blk x = C := fun C => by
    obtain ⟨g, hg⟩ := C.2
    obtain ⟨x₀, hx₀⟩ := hBne
    exact ⟨g • x₀, hblk_uniq _ C (hg ▸ Set.mem_smul_set.mpr ⟨x₀, hx₀, rfl⟩)⟩
  let π : W →* Perm ℬ :=
    { toFun := fun σ =>
        { toFun := fun C => blk (σ.1 (hrep C).choose)
          invFun := fun C => blk (σ.1⁻¹ (hrep C).choose)
          left_inv := fun C => by
            have h1 := (σ.2 (σ.1⁻¹ (hrep (blk (σ.1 (hrep C).choose))).choose) (hrep C).choose).mpr
              (by simpa using (hrep (blk (σ.1 (hrep C).choose))).choose_spec)
            exact h1.trans (hrep C).choose_spec
          right_inv := fun C => by
            have h1 := ((W.inv_mem σ.2) (σ.1 (hrep (blk (σ.1⁻¹ (hrep C).choose))).choose)
              (hrep C).choose).mpr
              (by simpa using (hrep (blk (σ.1⁻¹ (hrep C).choose))).choose_spec)
            exact h1.trans (hrep C).choose_spec }
      map_one' := by apply Equiv.ext; intro C; exact (hrep C).choose_spec
      map_mul' := fun σ₁ σ₂ => by
        apply Equiv.ext; intro C
        exact (σ₁.2 (σ₂.1 (hrep C).choose) (hrep (blk (σ₂.1 (hrep C).choose))).choose).mp
          (hrep (blk (σ₂.1 (hrep C).choose))).choose_spec.symm }
  have hker_le : Nat.card π.ker ≤ b.factorial ^ a := by
    let f : π.ker → TauCeti.fiberSubgroup blk := fun g =>
      ⟨g.1.1, by
        rw [TauCeti.mem_fiberSubgroup]
        intro x
        have hfix : blk (g.1.1 (hrep (blk x)).choose) = blk x :=
          congrArg (fun p : Perm ℬ => p (blk x)) (MonoidHom.mem_ker.mp g.2)
        exact ((g.1.2 x (hrep (blk x)).choose).mp (hrep (blk x)).choose_spec.symm).trans hfix⟩
    have hfinj : Function.Injective f := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : TauCeti.fiberSubgroup blk → Perm α) h))
    have hle := Nat.card_le_card_of_injective f hfinj
    have hfib := TauCeti.natCard_fiberSubgroup blk
    simp_rw [hblk_card] at hfib
    rw [Finset.prod_const, Finset.card_univ] at hfib
    have ha_eq : Fintype.card ℬ = a := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rw [ha_eq] at hfib
    exact hle.trans hfib.le
  have hW_card : Nat.card W ≤ a.factorial * b.factorial ^ a := by
    have h1 := Subgroup.card_mul_index π.ker
    have hidx : π.ker.index = Nat.card π.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv
    have hr : Nat.card π.range ≤ a.factorial := by
      have hle := Nat.card_le_card_of_injective π.range.subtype Subtype.val_injective
      have ha_eq : Nat.card (Perm ℬ) = a.factorial := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
          Nat.card_coe_set_eq]
      exact hle.trans ha_eq.le
    rw [← h1, hidx, mul_comm]
    exact Nat.mul_le_mul hr hker_le
  have hBfin : 1 < B.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card']; omega
  obtain ⟨x, hxBf, y, hyBf, hxy⟩ := Finset.one_lt_card.mp hBfin
  have hxB : x ∈ B := Set.mem_toFinset.mp hxBf
  have hyB : y ∈ B := Set.mem_toFinset.mp hyBf
  have hswapW : Equiv.swap x y ∈ W := by
    have hblk_xy : blk x = blk y :=
      (hblk_uniq x ⟨B, 1, by simp⟩ hxB).trans (hblk_uniq y ⟨B, 1, by simp⟩ hyB).symm
    have hblk_swap : ∀ z : α, blk (Equiv.swap x y z) = blk z := fun z => by
      by_cases hzx : z = x
      · subst hzx; rw [swap_apply_left]; exact hblk_xy.symm
      · by_cases hzy : z = y
        · subst hzy; rw [swap_apply_right]; exact hblk_xy
        · rw [swap_apply_of_ne_of_ne hzx hzy]
    intro u v; rw [hblk_swap u, hblk_swap v]
  let sgnW : W →* ℤˣ := Perm.sign.comp W.subtype
  have hsgn_surj : Function.Surjective sgnW := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨⟨Equiv.swap x y, hswapW⟩, Perm.sign_swap hxy⟩
  have h2card : 2 * Nat.card G ≤ a.factorial * b.factorial ^ a := by
    have hG_le_ker : Nat.card G ≤ Nat.card sgnW.ker := by
      let f : G → sgnW.ker := fun g =>
        ⟨⟨g.1, hGW g.2⟩, by
          obtain ⟨g', -, hg'⟩ := g.2
          change Perm.sign g.1 = 1
          rw [← hg']
          exact Perm.mem_alternatingGroup.mp g'.2⟩
      exact Nat.card_le_card_of_injective f fun a b h =>
        Subtype.ext (congrArg (fun z : sgnW.ker => z.1.1) h)
    have hker_mul : Nat.card sgnW.ker * 2 = Nat.card W := by
      have h1 := Subgroup.card_mul_index sgnW.ker
      have hidx : sgnW.ker.index = Nat.card ℤˣ :=
        Nat.card_congr ((QuotientGroup.quotientKerEquivOfSurjective sgnW hsgn_surj).toEquiv)
      have hz2 : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
      rw [hidx, hz2] at h1
      exact h1
    calc
      2 * Nat.card G ≤ 2 * Nat.card sgnW.ker := Nat.mul_le_mul_left 2 hG_le_ker
      _ = Nat.card W := by rw [mul_comm]; exact hker_mul
      _ ≤ a.factorial * b.factorial ^ a := hW_card
  have hcardG : Nat.card G = Nat.card K :=
    Nat.card_congr (Equiv.ofBijective (fun x : K => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : G))
      ⟨fun a b h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : G → Perm α) h)),
       fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩).symm
  have hcardA : 2 * Nat.card (alternatingGroup α) = (Fintype.card α).factorial := by
    have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    rw [Nat.card_eq_fintype_card, ← Fintype.card_perm]
    exact two_mul_card_alternatingGroup
  have hmulK : K.index * (2 * Nat.card K) = (Fintype.card α).factorial := by
    have := Subgroup.index_mul_card K
    linarith [congrArg (2 * ·) this]
  have hab' : a * b = Fintype.card α := by rw [mul_comm]; exact hab
  have hprod : (Fintype.card α).choose r * (a.factorial * b.factorial ^ a) ≤
      K.index * (a.factorial * b.factorial ^ a) := by
    have h1 := imprimitive_choose_mul_wreath_le_factorial ha2 hB2 (by omega : 9 ≤ a * b)
      (by omega : 3 * r < a * b)
    rw [hab'] at h1
    calc
      (Fintype.card α).choose r * (a.factorial * b.factorial ^ a)
          ≤ (Fintype.card α).factorial := h1
      _ = K.index * (2 * Nat.card K) := hmulK.symm
      _ ≤ K.index * (a.factorial * b.factorial ^ a) :=
            Nat.mul_le_mul_left _ (hcardG ▸ h2card)
  exact Nat.le_of_mul_le_mul_right hprod (by positivity)

/-- Primitive exclusion: if `9 ≤ |α|`, `3 * r < |α|`, and `K < A_n` acts primitively on `α`,
then `(Fintype.card α).choose r ≤ K.index`. -/
theorem primitive_index_ge_choose {α : Type*} [Fintype α] [DecidableEq α]
    (h9 : 9 ≤ Fintype.card α) {r : ℕ} (hr3 : 3 * r < Fintype.card α)
    {K : Subgroup (alternatingGroup α)} (hne : K ≠ ⊤)
    (hprim : MulAction.IsPreprimitive (K.map (alternatingGroup α).subtype) α) :
    (Fintype.card α).choose r ≤ K.index := by
  by_contra hlt; push Not at hlt
  by_cases h10 : Fintype.card α = 10
  · have hch : (Fintype.card α).choose r ≤ 120 := by
      rw [h10]
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    exact not_isPreprimitive_card_ten_index_lt h10 hprim hne (by omega)
  · let G : Subgroup (Perm α) := K.map (alternatingGroup α).subtype
    have hnoA : ¬ alternatingGroup α ≤ G := fun hle => hne (by
      rw [eq_top_iff]; intro g _
      obtain ⟨g', hg', hgg'⟩ := hle g.2
      exact Subtype.ext hgg' ▸ hg')
    have hb := bochert_index_ge_factorial hprim hnoA
    have hGidx : G.index = 2 * K.index := by
      have h1 := Subgroup.index_mul_card G
      have h2 := Subgroup.index_mul_card K
      have hcardG : Nat.card G = Nat.card K :=
        Nat.card_congr (Equiv.ofBijective
          (fun x : K => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : G))
          ⟨fun a b h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : G → Perm α) h)),
           fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩).symm
      have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hcardS : Nat.card (Perm α) = 2 * Nat.card (alternatingGroup α) := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact two_mul_card_alternatingGroup.symm
      rw [hcardS, hcardG, ← h2] at h1
      have : G.index * Nat.card K = (2 * K.index) * Nat.card K := by linarith
      exact Nat.eq_of_mul_eq_mul_right Nat.card_pos this
    have harith := two_mul_choose_le_half_factorial (by omega : Fintype.card α = 9 ∨
      11 ≤ Fintype.card α) hr3
    rw [show (K.map (alternatingGroup α).subtype).index = 2 * K.index from hGidx] at hb
    omega

/-- Combined transitive index bound: every proper transitive subgroup `K < A_n` (`9 ≤ n`,
`3 * r < n`) has index at least `n.choose r`. -/
theorem transitive_index_ge_choose {α : Type*} [Fintype α] [DecidableEq α]
    (h9 : 9 ≤ Fintype.card α) {r : ℕ} (hr3 : 3 * r < Fintype.card α)
    {K : Subgroup (alternatingGroup α)} (hne : K ≠ ⊤)
    (htrans : MulAction.IsPretransitive (K.map (alternatingGroup α).subtype) α) :
    (Fintype.card α).choose r ≤ K.index := by
  by_cases hprim : MulAction.IsPreprimitive (K.map (alternatingGroup α).subtype) α
  · exact primitive_index_ge_choose h9 hr3 hne hprim
  · exact imprimitive_index_ge_choose h9 hr3 htrans hprim

end PaperLib.GroupTheory
