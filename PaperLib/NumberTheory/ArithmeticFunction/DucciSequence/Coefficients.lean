module

public import PaperLib.NumberTheory.ArithmeticFunction.DucciSequence.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Ducci Coefficients, Cyclic Convolution, and Binary Stabilization

This module develops the closed-form coefficient expansion of iterated Ducci operators and the
binary stabilization theory for odd tuple lengths.

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Ducci.coeff`: the natural-number Ducci coefficients `a_{r, s}` (`r ∈ ℕ`, `s ∈ Fin n`),
  defined recursively by `coeff n 0 0 = 1`, `coeff n 0 s = 0` for `s ≠ 0`, and
  `coeff n (r + 1) s = coeff n r s + coeff n r (s - 1)`.

## Main results

* `PaperLib.Ducci.coeff_def`, `PaperLib.Ducci.coeff_zero`, `PaperLib.Ducci.coeff_succ`,
  `PaperLib.Ducci.coeff_zero_zero`, `PaperLib.Ducci.coeff_zero_of_ne`: recursive and base
  evaluations of `PaperLib.Ducci.coeff`.
* `PaperLib.Ducci.iterate_step_apply`, `PaperLib.Ducci.iterate_step_basicTuple`,
  `PaperLib.Ducci.sum_coeff`, `PaperLib.Ducci.coeff_add`, `PaperLib.Ducci.coeff_eq_sum_mul`:
  coordinate expansion over any commutative semiring, evaluation on `PaperLib.Ducci.basicTuple`,
  row-sum identity `∑ s, coeff n r s = 2 ^ r`, and cyclic convolution.
* `PaperLib.Ducci.iterate_two_pow_step_zmod_two`,
  `PaperLib.Ducci.iterate_two_pow_totient_step_eq_of_odd`,
  `PaperLib.Ducci.maxLen_zmod_two_le_one`, `PaperLib.Ducci.coeff_zmod_two_of_odd`:
  characteristic-two Frobenius identity, Euler-totient stabilization for odd `n`, maximal
  tail-length bound `maxLen n 2 ≤ 1`, and parity characterization of `coeff n d s` when `1 ≤ d`
  and `maxPer n 2 ∣ d`.

## References

* A. Ehrlich, *Periods in Ducci's n-Number Game of Differences*, The Fibonacci Quarterly **28**
  (1990), no. 4, 302–305, `doi:10.1080/00150517.1990.12429467`.
* M. Chamberland, *Unbounded Ducci Sequences*, J. Difference Equ. Appl. **9** (2003), no. 10,
  887–895, `doi:10.1080/1023619021000041424`.
* N. J. Calkin, J. G. Stevens, and D. M. Thomas, *A Characterization for the Length of Cycles of
  the N-Number Ducci Game*, The Fibonacci Quarterly **43** (2005), no. 1, 53–59,
  `doi:10.1080/00150517.2005.12428392`.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*,
  Mathematical Surveys and Monographs **104**, American Mathematical Society, Providence, RI,
  2003, `doi:10.1090/surv/104`.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications **20**, Cambridge University Press, Cambridge, 1997,
  `doi:10.1017/cbo9780511525926`.
-/

public section

namespace PaperLib.Ducci

/-! ### Ducci Coefficients and Expansion Formulas -/

/-- The natural-number Ducci coefficient `a_{r, s}` (`r ∈ ℕ`, `s ∈ Fin n`), defined recursively
on `r` by `a_{0, 0} = 1`, `a_{0, s} = 0` for `s ≠ 0`, and `a_{r+1, s} = a_{r, s} + a_{r, s-1}`. -/
def coeff (n : ℕ) [NeZero n] : ℕ → Fin n → ℕ
  | 0, s => if s = 0 then 1 else 0
  | r + 1, s => coeff n r s + coeff n r (s - 1)

/-- Definitional unfolding of `PaperLib.Ducci.coeff`. -/
theorem coeff_def (n : ℕ) [NeZero n] (r : ℕ) (s : Fin n) :
    coeff n r s = match r with
      | 0 => if s = 0 then 1 else 0
      | r' + 1 => coeff n r' s + coeff n r' (s - 1) := by
  cases r <;> rfl

/-- Base step `r = 0` for `PaperLib.Ducci.coeff`. -/
@[simp, grind =]
theorem coeff_zero (n : ℕ) [NeZero n] (s : Fin n) :
    coeff n 0 s = if s = 0 then 1 else 0 := by
  rfl

/-- Recursive step `r + 1` for `PaperLib.Ducci.coeff`. -/
@[simp, grind =]
theorem coeff_succ (n : ℕ) [NeZero n] (r : ℕ) (s : Fin n) :
    coeff n (r + 1) s = coeff n r s + coeff n r (s - 1) := by
  rfl

/-- At `r = 0` and `s = 0`, `PaperLib.Ducci.coeff n 0 0 = 1`. -/
theorem coeff_zero_zero (n : ℕ) [NeZero n] : coeff n 0 0 = 1 := by
  simp

/-- At `r = 0` and `s ≠ 0`, `PaperLib.Ducci.coeff n 0 s = 0`. -/
theorem coeff_zero_of_ne (n : ℕ) [NeZero n] {s : Fin n} (hs : s ≠ 0) : coeff n 0 s = 0 := by
  simp [hs]

/-- Coordinate expansion of `(PaperLib.Ducci.step n R)^[r] x` over any commutative semiring `R`. -/
theorem iterate_step_apply {n : ℕ} {R : Type*} [NeZero n] [CommSemiring R]
    (r : ℕ) (x : Fin n → R) (i : Fin n) :
    (step n R)^[r] x i = ∑ s : Fin n, (coeff n r s : R) * x (i + s) := by
  induction r generalizing i with
  | zero =>
    rw [Function.iterate_zero_apply, Finset.sum_eq_single (0 : Fin n)]
    · rw [coeff_zero_zero, Nat.cast_one, one_mul, add_zero]
    · intro s _ hs
      rw [coeff_zero_of_ne n hs, Nat.cast_zero, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ (0 : Fin n)) hmem
  | succ r ih =>
    rw [Function.iterate_succ_apply', step_apply, ih i, ih (finRotate n i), finRotate_apply]
    have hshift :
        ∑ s : Fin n, (coeff n r s : R) * x (i + 1 + s) =
          ∑ s : Fin n, (coeff n r (s - 1) : R) * x (i + s) := by
      refine Fintype.sum_equiv (Equiv.subRight (1 : Fin n)).symm
        (fun s ↦ (coeff n r s : R) * x (i + 1 + s))
        (fun s ↦ (coeff n r (s - 1) : R) * x (i + s)) fun s ↦ ?_
      simp only [Equiv.subRight_symm_apply, add_sub_cancel_right]
      rw [add_assoc, add_comm 1 s]
    rw [hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [coeff_succ, Nat.cast_add, add_mul]

/-- Evaluation of `(PaperLib.Ducci.step n R)^[r] (PaperLib.Ducci.basicTuple n R) i` via Ducci
coefficients. -/
theorem iterate_step_basicTuple {n : ℕ} {R : Type*} [NeZero n] [CommSemiring R]
    (r : ℕ) (i : Fin n) :
    (step n R)^[r] (basicTuple n R) i = (coeff n r (-1 - i) : R) := by
  rw [iterate_step_apply, basicTuple_eq_single]
  simp only [Pi.single_apply]
  rw [Finset.sum_eq_single (-1 - i)]
  · simp
  · intro s _ hs
    have hne : i + s ≠ -1 := fun h ↦ hs (eq_sub_of_add_eq' h)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ (-1 - i)) hmem

/-- Row-sum identity: for every `r : ℕ`, the Ducci coefficients sum to `2 ^ r`. -/
theorem sum_coeff (n : ℕ) [NeZero n] (r : ℕ) :
    ∑ s : Fin n, coeff n r s = 2 ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, Finset.sum_eq_single (0 : Fin n)]
    · exact coeff_zero_zero n
    · intro s _ hs
      exact coeff_zero_of_ne n hs
    · intro hmem
      exact absurd (Finset.mem_univ (0 : Fin n)) hmem
  | succ r ih =>
    simp_rw [coeff_succ, Finset.sum_add_distrib]
    have hshift : ∑ s : Fin n, coeff n r (s - 1) = ∑ s : Fin n, coeff n r s :=
      Fintype.sum_equiv (Equiv.subRight (1 : Fin n)) _ _ fun _ ↦ rfl
    rw [hshift, ih, ← two_mul, ← pow_succ']

private theorem iterate_step_single_nat (n : ℕ) [NeZero n] (r : ℕ) (s i : Fin n) :
    (step n ℕ)^[r] (Pi.single s (1 : ℕ)) i = coeff n r (s - i) := by
  rw [iterate_step_apply]
  simp only [Nat.cast_id, Pi.single_apply]
  rw [Finset.sum_eq_single (s - i)]
  · simp
  · intro t _ ht
    have hne : i + t ≠ s := fun h ↦ ht (eq_sub_of_add_eq' h)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ (s - i)) hmem

/-- Cyclic convolution law for Ducci coefficients: `coeff n (j + k) s` equals the cyclic
convolution of row `j` and row `k`. -/
theorem coeff_add (n : ℕ) [NeZero n] (j k : ℕ) (s : Fin n) :
    coeff n (j + k) s = ∑ i : Fin n, coeff n j i * coeff n k (s - i) := by
  have h1 : (step n ℕ)^[j + k] (Pi.single s (1 : ℕ)) 0 = coeff n (j + k) s := by
    rw [iterate_step_single_nat, sub_zero]
  rw [← h1, Function.iterate_add_apply, iterate_step_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_id, zero_add, iterate_step_single_nat]

/-- Cyclic convolution decomposition of `coeff n r s` at any split index `j ≤ r`. -/
theorem coeff_eq_sum_mul (n : ℕ) [NeZero n] {j r : ℕ} (hj : j ≤ r) (s : Fin n) :
    coeff n r s = ∑ i : Fin n, coeff n j i * coeff n (r - j) (s - i) := by
  have hr : j + (r - j) = r := Nat.add_sub_of_le hj
  conv_lhs => rw [← hr]
  exact coeff_add n j (r - j) s

/-! ### Binary Stabilization for Odd Lengths -/

/-- Over `ZMod 2`, iterating `PaperLib.Ducci.step` `2 ^ k` times satisfies
`(step n (ZMod 2))^[2 ^ k] x = x + (shift n (ZMod 2))^[2 ^ k] x`. -/
theorem iterate_two_pow_step_zmod_two (n k : ℕ) (x : Fin n → ZMod 2) :
    (step n (ZMod 2))^[2 ^ k] x = x + (shift n (ZMod 2))^[2 ^ k] x := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Function.iterate_one, Function.iterate_one, step_eq_add_shift]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ', two_mul]
    rw [hpow, Function.iterate_add_apply, ih x, ih (x + (shift n (ZMod 2))^[2 ^ k] x)]
    ext i
    simp only [Pi.add_apply, iterate_shift_apply, Function.iterate_add_apply]
    have h2 : (2 : ZMod 2) = 0 := by decide
    calc x i + x ((finRotate n)^[2 ^ k] i) +
          (x ((finRotate n)^[2 ^ k] i) + x ((finRotate n)^[2 ^ k] ((finRotate n)^[2 ^ k] i)))
        = x i + 2 * x ((finRotate n)^[2 ^ k] i) +
            x ((finRotate n)^[2 ^ k] ((finRotate n)^[2 ^ k] i)) := by ring
      _ = x i + 0 * x ((finRotate n)^[2 ^ k] i) +
            x ((finRotate n)^[2 ^ k] ((finRotate n)^[2 ^ k] i)) := by rw [h2]
      _ = x i + x ((finRotate n)^[2 ^ k] ((finRotate n)^[2 ^ k] i)) := by ring

private theorem finRotate_iterate_apply {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (finRotate n)^[k] i = i + Fin.ofNat n k := by
  induction k with
  | zero =>
    have h0 : Fin.ofNat n 0 = 0 := rfl
    rw [Function.iterate_zero_apply, h0, add_zero]
  | succ k ih =>
    have hs : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := Fin.ext (Nat.add_mod k 1 n)
    rw [Function.iterate_succ_apply', finRotate_apply, ih, hs, add_assoc]

/-- For odd `n`, `2 ^ Nat.totient n` steps of `PaperLib.Ducci.step` over `ZMod 2` equal a single
step: `(step n (ZMod 2))^[2 ^ Nat.totient n] = step n (ZMod 2)`. -/
theorem iterate_two_pow_totient_step_eq_of_odd {n : ℕ} (hn : Odd n) :
    (step n (ZMod 2))^[2 ^ Nat.totient n] = step n (ZMod 2) := by
  have hne : NeZero n := NeZero.of_pos hn.pos
  have hmod : 2 ^ Nat.totient n ≡ 1 [MOD n] :=
    Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hn)
  have hcast : Fin.ofNat n (2 ^ Nat.totient n) = 1 := Fin.ext hmod
  ext x i
  rw [iterate_two_pow_step_zmod_two, Pi.add_apply, iterate_shift_apply,
    finRotate_iterate_apply, hcast, ← finRotate_apply, ← step_apply]

/-- For odd `n`, the maximal Ducci tail length over `ZMod 2` is at most `1`. -/
theorem maxLen_zmod_two_le_one {n : ℕ} (hn : Odd n) : maxLen n 2 ≤ 1 := by
  have htot : 1 ≤ Nat.totient n := Nat.totient_pos.mpr hn.pos
  have hpow_ge : 2 ≤ 2 ^ Nat.totient n :=
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ Nat.totient n := Nat.pow_le_pow_right (by decide) htot
  set q : ℕ := 2 ^ Nat.totient n - 1
  have hq_pos : 0 < q := by omega
  have hq_add : 1 + q = 2 ^ Nat.totient n := by omega
  rw [maxLen_def]
  refine len_le (α := 1) (β := q) hq_pos ?_
  rw [hq_add, iterate_two_pow_totient_step_eq_of_odd hn, Function.iterate_one]

/-- Parity characterization of Ducci coefficients for odd `n`: if `1 ≤ d` and `maxPer n 2 ∣ d`,
then `coeff n d 0` is even and `coeff n d s` is odd for all `s ≠ 0`. -/
theorem coeff_zmod_two_of_odd {n d : ℕ} [NeZero n] (hn : Odd n)
    (hd_pos : 1 ≤ d) (hd_dvd : maxPer n 2 ∣ d) :
    (coeff n d 0 : ZMod 2) = 0 ∧ ∀ s : Fin n, s ≠ 0 → (coeff n d s : ZMod 2) = 1 := by
  let w : Fin n → ZMod 2 := basicTuple n (ZMod 2) + fun _ ↦ 1
  let y : Fin n → ZMod 2 := fun i ↦ (i.val : ZMod 2)
  have hstep_y : step n (ZMod 2) y = w := by
    ext i
    simp only [y, w, Pi.add_apply, step_apply, finRotate_apply, basicTuple_apply]
    by_cases hlt : (i : ℕ) + 1 < n
    · have h1 : ((1 : Fin n) : ℕ) = 1 := by
        change 1 % n = 1
        exact Nat.mod_eq_of_lt (by omega)
      have hi1 : ((i + 1 : Fin n) : ℕ) = (i : ℕ) + 1 := by
        rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
      rw [hi1, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne), zero_add, Nat.cast_add,
        Nat.cast_one]
      have hz : ∀ z : ZMod 2, z + z = 0 := by decide
      rw [← add_assoc, hz, zero_add]
    · have heq : (i : ℕ) + 1 = n := by omega
      have hi1 : (i + 1 : Fin n) = 0 := by
        ext
        simp [Fin.val_add, heq]
      obtain ⟨k, hk⟩ := hn
      have hik : (i : ℕ) = 2 * k := by omega
      rw [hi1, Fin.val_zero, Nat.cast_zero, add_zero, hik, Nat.cast_mul, hk]
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      decide
  have hstep_w : step n (ZMod 2) w = step n (ZMod 2) (basicTuple n (ZMod 2)) := by
    ext i
    simp only [w, Pi.add_apply, step_apply, finRotate_apply]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    calc basicTuple n (ZMod 2) i + 1 + (basicTuple n (ZMod 2) (i + 1) + 1)
        = basicTuple n (ZMod 2) i + basicTuple n (ZMod 2) (i + 1) + ((1 : ZMod 2) + 1) := by ring
      _ = basicTuple n (ZMod 2) i + basicTuple n (ZMod 2) (i + 1) := by rw [h2, add_zero]
  have hlen_y : len n 2 y ≤ 1 := (len_le_maxLen y).trans (maxLen_zmod_two_le_one hn)
  have hw_mem : w ∈ cycleSet n 2 := by
    rw [← hstep_y, ← Function.iterate_one (step n (ZMod 2))]
    exact (iterate_mem_cycleSet_iff y 1).mpr hlen_y
  have hlen_w : len n 2 w = 0 := (len_eq_zero_iff w).mpr hw_mem
  have hper_w : per n 2 w = maxPer n 2 := by
    rw [← per_step w, hstep_w, per_step, ← maxPer_def]
  have hd1 : (d - 1) + 1 = d := by omega
  have hiter : (step n (ZMod 2))^[d] (basicTuple n (ZMod 2)) = w := by
    calc (step n (ZMod 2))^[d] (basicTuple n (ZMod 2))
        = (step n (ZMod 2))^[(d - 1) + 1] (basicTuple n (ZMod 2)) := by rw [hd1]
      _ = (step n (ZMod 2))^[d - 1] (step n (ZMod 2) (basicTuple n (ZMod 2))) := by
          rw [Function.iterate_succ_apply]
      _ = (step n (ZMod 2))^[d - 1] (step n (ZMod 2) w) := by rw [hstep_w]
      _ = (step n (ZMod 2))^[(d - 1) + 1] w := by rw [← Function.iterate_succ_apply]
      _ = (step n (ZMod 2))^[0 + d] w := by rw [hd1, zero_add]
      _ = (step n (ZMod 2))^[0] w :=
          iterate_eq_of_len_le_of_per_dvd (by rw [hlen_w]) (by rwa [hper_w])
      _ = w := rfl
  have hbt : basicTuple n (ZMod 2) = Pi.single (-1 : Fin n) (1 : ZMod 2) :=
    basicTuple_eq_single n (ZMod 2)
  have hcoeff : ∀ s : Fin n,
      (coeff n d s : ZMod 2) = basicTuple n (ZMod 2) (-1 - s) + 1 := by
    intro s
    have hs : -1 - (-1 - s) = s := by abel
    calc (coeff n d s : ZMod 2)
        = (coeff n d (-1 - (-1 - s)) : ZMod 2) := by rw [hs]
      _ = (step n (ZMod 2))^[d] (basicTuple n (ZMod 2)) (-1 - s) :=
          (iterate_step_basicTuple d (-1 - s)).symm
      _ = w (-1 - s) := by rw [hiter]
      _ = basicTuple n (ZMod 2) (-1 - s) + 1 := rfl
  refine ⟨?_, ?_⟩
  · rw [hcoeff 0, hbt, sub_zero, Pi.single_eq_same]
    decide
  · intro s hs
    have hne : (-1 - s : Fin n) ≠ -1 := fun h ↦ hs (sub_eq_self.mp h)
    rw [hcoeff s, hbt, Pi.single_eq_of_ne hne, zero_add]

end PaperLib.Ducci
