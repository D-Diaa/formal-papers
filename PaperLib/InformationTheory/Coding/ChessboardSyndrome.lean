module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise

/-!
# Chessboard Hamming Syndrome and Single-Step Parity Reversibility

For every natural number `k`, the *chessboard syndrome* (the binary Hamming parity-check map)
`PaperLib.Coding.chessboardSyndrome : (Fin (2 ^ k) → Bool) → (Fin k → Bool)` sends a truth table
`τ : Fin (2 ^ k) → Bool` to the `k`-bit vector whose `j`-th bit is the Boolean XOR over all
indices `J : Fin (2 ^ k)` of `((J : ℕ).testBit j && τ J)`.

Any subset `S : Finset (Fin k)` of syndrome coordinates is encoded as a single index
`PaperLib.Coding.subsetBitVal S : Fin (2 ^ k)` of value `∑ i ∈ S, 2 ^ (i : ℕ) < 2 ^ k`. Flipping
`τ` at that single coordinate `subsetBitVal S` flips `chessboardSyndrome τ` at precisely the
coordinates in `S`. In particular, every `k`-bit target syndrome is reachable from any
`τ : Fin (2 ^ k) → Bool` by at most one bit flip (and by exactly one bit flip via `flipBit`, since
index `0` leaves the syndrome unchanged). Moreover, any sequence of single-bit flips on
`Fin (2 ^ k) → Bool` whose syndromes also change by single-bit flips at each step and return to
the initial syndrome necessarily restores the underlying `2 ^ k`-bit string.

## Main definitions

* `PaperLib.Coding.subsetBitVal`: the index in `Fin (2 ^ k)` with binary support
  `S : Finset (Fin k)`.
* `PaperLib.Coding.flipBits`: flip a Boolean vector at a finite set of coordinates.
* `PaperLib.Coding.flipBit`: flip a Boolean vector at a single coordinate.
* `PaperLib.Coding.chessboardSyndrome`: the `k`-bit Hamming/chessboard parity syndrome of a
  `2 ^ k`-bit Boolean vector.
* `PaperLib.Coding.chessboardTargetIndex`: the unique index in `Fin (2 ^ k)` whose single-bit flip
  drives `chessboardSyndrome τ` to a prescribed target `w : Fin k → Bool`.

## Main results

* `PaperLib.Coding.testBit_subsetBitVal`: the `j`-th binary digit of `subsetBitVal S` is
  `decide (j ∈ S)`.
* `PaperLib.Coding.chessboardSyndrome_xor`: `chessboardSyndrome` is linear with respect to
  coordinatewise Boolean XOR.
* `PaperLib.Coding.chessboardSyndrome_flipBit`: flipping coordinate `J` XORs the `j`-th syndrome
  bit by `(J : ℕ).testBit j`.
* `PaperLib.Coding.chessboardSyndrome_flipBit_subsetBitVal`: flipping coordinate `subsetBitVal S`
  flips precisely the syndrome coordinates in `S`.
* `PaperLib.Coding.chessboardSyndrome_flipBit_target`: flipping `chessboardTargetIndex τ w` yields
  syndrome `w` at Hamming distance `1` from `τ`.
* `PaperLib.Coding.eq_subsetBitVal_singleton_of_hammingDist_eq_one`: if both `τ` and its syndrome
  change in a single coordinate, the flipped position in `τ` is `subsetBitVal {b}` where `b` is the
  flipped syndrome coordinate.
* `PaperLib.Coding.eq_of_chessboardSyndrome_single_step_chain`: a chain of single-bit flips on
  `Fin (2 ^ k) → Bool` inducing single-bit flips on `chessboardSyndrome` and returning to the
  initial syndrome returns to the initial `2 ^ k`-bit vector.

## References

* R. W. Hamming, *Error detecting and error correcting codes*, Bell System Technical Journal
  **29** (1950), no. 2, 147--160, `doi:10.1002/j.1538-7305.1950.tb00463.x`.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
  North-Holland Mathematical Library, vol. 16, North-Holland, Amsterdam, 1977, ISBN 0-444-85193-3.
-/

public section

namespace PaperLib.Coding

section SubsetBitVal

private lemma sum_two_pow_lt {n : ℕ} (T : Finset ℕ) (hT : ∀ x ∈ T, x < n) :
    (∑ x ∈ T, 2 ^ x) < 2 ^ n := by
  induction n generalizing T with
  | zero =>
    have hempty : T = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ Nat.not_lt_zero x (hT x hx)
    subst hempty
    simp
  | succ n ih =>
    by_cases hn : n ∈ T
    · have hsub : ∀ x ∈ T.erase n, x < n := by
        intro x hx
        have hlt : x < n + 1 := hT x (Finset.mem_of_mem_erase hx)
        have hne : x ≠ n := Finset.ne_of_mem_erase hx
        omega
      have hlt_n : (∑ x ∈ T.erase n, 2 ^ x) < 2 ^ n := ih (T.erase n) hsub
      rw [← Finset.insert_erase hn, Finset.sum_insert (Finset.notMem_erase n T), pow_succ]
      omega
    · have hsub : ∀ x ∈ T, x < n := by
        intro x hx
        have hlt : x < n + 1 := hT x hx
        have hne : x ≠ n := fun h ↦ hn (h ▸ hx)
        omega
      have hlt_n : (∑ x ∈ T, 2 ^ x) < 2 ^ n := ih T hsub
      rw [pow_succ]
      omega

private lemma testBit_two_pow_add_of_lt {n s m : ℕ} (hs : s < 2 ^ n) :
    (2 ^ n + s).testBit m = (decide (m = n) || s.testBit m) := by
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · have hdec : decide (m = n) = false := decide_eq_false hmn.ne
    rw [hdec, Bool.false_or]
    obtain ⟨d, hd⟩ : ∃ d, n = m + (d + 1) := ⟨n - m - 1, by omega⟩
    have hpow : 2 ^ n + s = s + 2 ^ m * (2 * 2 ^ d) := by
      rw [hd, pow_add, pow_succ']
      ring
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.add_mul_mod_self_left]
  · have hs_false : s.testBit m = false := Nat.testBit_lt_two_pow hs
    have hdec : decide (m = m) = true := decide_eq_true rfl
    rw [hdec, Bool.true_or, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (2 ^ m + s) / 2 ^ m = 1 := by
      have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
      rw [Nat.add_comm (2 ^ m) s, Nat.add_div_right s hpos, Nat.div_eq_of_lt hs]
    rw [hdiv]
    rfl
  · have hdec : decide (m = n) = false := decide_eq_false hnm.ne'
    have hle : 2 ^ (n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hnm
    have hsum_lt : 2 ^ n + s < 2 ^ m := by
      have htwo : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
      omega
    have hs_lt : s < 2 ^ m := lt_trans hs (Nat.pow_lt_pow_right (by omega) hnm)
    rw [hdec, Bool.false_or, Nat.testBit_lt_two_pow hsum_lt, Nat.testBit_lt_two_pow hs_lt]

private lemma testBit_sum_two_pow {n : ℕ} (T : Finset ℕ) (hT : ∀ x ∈ T, x < n) (m : ℕ) :
    (∑ x ∈ T, 2 ^ x).testBit m = decide (m ∈ T) := by
  induction n generalizing T with
  | zero =>
    have hempty : T = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ Nat.not_lt_zero x (hT x hx)
    subst hempty
    simp
  | succ n ih =>
    by_cases hn : n ∈ T
    · have hsub : ∀ x ∈ T.erase n, x < n := by
        intro x hx
        have hlt : x < n + 1 := hT x (Finset.mem_of_mem_erase hx)
        have hne : x ≠ n := Finset.ne_of_mem_erase hx
        omega
      have hs : (∑ x ∈ T.erase n, 2 ^ x) < 2 ^ n := sum_two_pow_lt (T.erase n) hsub
      rw [← Finset.insert_erase hn, Finset.sum_insert (Finset.notMem_erase n T),
        testBit_two_pow_add_of_lt hs, ih (T.erase n) hsub]
      by_cases hmn : m = n
      · subst hmn
        simp
      · simp [hmn]
    · have hsub : ∀ x ∈ T, x < n := by
        intro x hx
        have hlt : x < n + 1 := hT x hx
        have hne : x ≠ n := fun h ↦ hn (h ▸ hx)
        omega
      exact ih T hsub

/-- The index in `Fin (2 ^ k)` whose binary representation is the indicator of `S : Finset (Fin k)`,
given by `∑ i ∈ S, 2 ^ (i : ℕ) < 2 ^ k`. -/
def subsetBitVal {k : ℕ} (S : Finset (Fin k)) : Fin (2 ^ k) :=
  ⟨∑ i ∈ S, 2 ^ (i : ℕ), by
    have hmap : (∑ i ∈ S, 2 ^ (i : ℕ)) = ∑ x ∈ S.image Fin.val, 2 ^ x := by
      rw [Finset.sum_image fun a _ b _ hab ↦ Fin.ext hab]
    rw [hmap]
    refine sum_two_pow_lt (S.image Fin.val) ?_
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    exact i.isLt⟩

/-- The underlying natural number of `subsetBitVal S` is `∑ i ∈ S, 2 ^ (i : ℕ)`. -/
theorem val_subsetBitVal {k : ℕ} (S : Finset (Fin k)) :
    (subsetBitVal S : ℕ) = ∑ i ∈ S, 2 ^ (i : ℕ) := by
  rfl

/-- `subsetBitVal` of the empty set is `0`. -/
@[simp]
theorem subsetBitVal_empty (k : ℕ) :
    subsetBitVal (∅ : Finset (Fin k)) = 0 := by
  ext
  rw [val_subsetBitVal]
  simp

/-- On a singleton `{i}`, `subsetBitVal {i}` has value `2 ^ (i : ℕ)`. -/
@[simp]
theorem val_subsetBitVal_singleton {k : ℕ} (i : Fin k) :
    (subsetBitVal ({i} : Finset (Fin k)) : ℕ) = 2 ^ (i : ℕ) := by
  rw [val_subsetBitVal, Finset.sum_singleton]

/-- The `j`-th binary digit of `subsetBitVal S` is `true` if and only if `j ∈ S`. -/
@[simp]
theorem testBit_subsetBitVal {k : ℕ} (S : Finset (Fin k)) (j : Fin k) :
    (subsetBitVal S : ℕ).testBit (j : ℕ) = decide (j ∈ S) := by
  have hmap : (subsetBitVal S : ℕ) = ∑ x ∈ S.image Fin.val, 2 ^ x := by
    rw [val_subsetBitVal, Finset.sum_image fun a _ b _ hab ↦ Fin.ext hab]
  rw [hmap, testBit_sum_two_pow (S.image Fin.val) (by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    exact i.isLt)]
  have hmem : (j : ℕ) ∈ S.image Fin.val ↔ j ∈ S :=
    ⟨fun h ↦ by rcases Finset.mem_image.mp h with ⟨a, ha, hval⟩; exact Fin.ext hval ▸ ha,
      fun hj ↦ Finset.mem_image_of_mem Fin.val hj⟩
  simp [hmem]

/-- `subsetBitVal` is injective on subsets of `Fin k`. -/
theorem subsetBitVal_injective (k : ℕ) :
    Function.Injective (subsetBitVal (k := k)) := by
  intro S₁ S₂ h
  ext j
  have hbit := congrArg (fun x : Fin (2 ^ k) ↦ (x : ℕ).testBit (j : ℕ)) h
  simpa only [testBit_subsetBitVal, decide_eq_decide] using hbit

end SubsetBitVal

section BitFlips

/-- Flip a Boolean vector `τ : Fin n → Bool` at all coordinates in `S : Finset (Fin n)`. -/
def flipBits {n : ℕ} (τ : Fin n → Bool) (S : Finset (Fin n)) : Fin n → Bool :=
  fun j ↦ (τ j) ^^ decide (j ∈ S)

/-- Flip a Boolean vector `τ : Fin n → Bool` at a single coordinate `i : Fin n`. -/
def flipBit {n : ℕ} (τ : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  flipBits τ {i}

/-- Coordinatewise formula for `flipBits`: coordinate `j` is XORed with `decide (j ∈ S)`. -/
theorem flipBits_apply {n : ℕ} (τ : Fin n → Bool) (S : Finset (Fin n)) (j : Fin n) :
    flipBits τ S j = (τ j ^^ decide (j ∈ S)) := by
  rfl

/-- Coordinatewise formula for `flipBit`: coordinate `j` is XORed with `decide (j = i)`. -/
theorem flipBit_apply {n : ℕ} (τ : Fin n → Bool) (i j : Fin n) :
    flipBit τ i j = (τ j ^^ decide (j = i)) := by
  simp [flipBit, flipBits]

/-- At a coordinate `j ∈ S`, `flipBits τ S` negates `τ j`. -/
theorem flipBits_apply_of_mem {n : ℕ} (τ : Fin n → Bool) {S : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ S) : flipBits τ S j = !τ j := by
  simp [flipBits, hj]

/-- At a coordinate `j ∉ S`, `flipBits τ S` leaves `τ j` unchanged. -/
theorem flipBits_apply_of_notMem {n : ℕ} (τ : Fin n → Bool) {S : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ S) : flipBits τ S j = τ j := by
  simp [flipBits, hj]

/-- Flipping the empty set of coordinates is the identity. -/
@[simp]
theorem flipBits_empty {n : ℕ} (τ : Fin n → Bool) :
    flipBits τ ∅ = τ := by
  ext j
  simp [flipBits]

/-- Flipping the same set of coordinates twice restores the original Boolean vector. -/
@[simp]
theorem flipBits_self_cancel {n : ℕ} (τ : Fin n → Bool) (S : Finset (Fin n)) :
    flipBits (flipBits τ S) S = τ := by
  ext j
  simp only [flipBits]
  cases τ j <;> cases decide (j ∈ S) <;> rfl

/-- At the flipped coordinate `i`, `flipBit τ i i = !τ i`. -/
@[simp]
theorem flipBit_same {n : ℕ} (τ : Fin n → Bool) (i : Fin n) :
    flipBit τ i i = !τ i := by
  simp [flipBit, flipBits]

/-- Away from `i`, `flipBit τ i j = τ j`. -/
theorem flipBit_ne {n : ℕ} (τ : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    flipBit τ i j = τ j := by
  simp [flipBit, flipBits, h]

/-- Flipping a single coordinate twice restores the original Boolean vector. -/
@[simp]
theorem flipBit_self_cancel {n : ℕ} (τ : Fin n → Bool) (i : Fin n) :
    flipBit (flipBit τ i) i = τ := by
  exact flipBits_self_cancel τ {i}

/-- The Hamming distance between `τ` and `flipBits τ S` equals `#S`. -/
@[simp]
theorem hammingDist_flipBits {n : ℕ} (τ : Fin n → Bool) (S : Finset (Fin n)) :
    hammingDist τ (flipBits τ S) = S.card := by
  unfold hammingDist
  congr 1
  ext j
  rw [Finset.mem_filter_univ]
  by_cases hj : j ∈ S
  · rw [flipBits_apply_of_mem τ hj]
    cases τ j <;> simp [hj]
  · rw [flipBits_apply_of_notMem τ hj]
    simp [hj]

/-- Flipping a single coordinate changes `τ` at Hamming distance `1`. -/
@[simp]
theorem hammingDist_flipBit {n : ℕ} (τ : Fin n → Bool) (i : Fin n) :
    hammingDist τ (flipBit τ i) = 1 := by
  rw [flipBit, hammingDist_flipBits, Finset.card_singleton]

/-- Two Boolean vectors on `Fin n` have Hamming distance `1` if and only if the second is obtained
from the first by flipping a single coordinate. -/
theorem hammingDist_eq_one_iff_exists_flipBit {n : ℕ} {τ₁ τ₂ : Fin n → Bool} :
    hammingDist τ₁ τ₂ = 1 ↔ ∃ i : Fin n, τ₂ = flipBit τ₁ i := by
  constructor
  · intro h
    unfold hammingDist at h
    rcases Finset.card_eq_one.mp h with ⟨i, hi⟩
    refine ⟨i, funext fun j ↦ ?_⟩
    have hmem : τ₁ j ≠ τ₂ j ↔ j = i := by
      rw [← Finset.mem_filter_univ (p := fun x : Fin n ↦ τ₁ x ≠ τ₂ x), hi, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji
      have hne : τ₁ j ≠ τ₂ j := hmem.mpr rfl
      rw [flipBit_same]
      cases h1 : τ₁ j <;> cases h2 : τ₂ j <;> simp_all
    · have heq : τ₁ j = τ₂ j := not_ne_iff.mp (fun hne ↦ hji (hmem.mp hne))
      rw [flipBit_ne τ₁ hji, heq]
  · rintro ⟨i, rfl⟩
    exact hammingDist_flipBit τ₁ i

end BitFlips

section ChessboardSyndrome

private def xorFold : ∀ (m : ℕ), (Fin m → Bool) → Bool
  | 0, _ => false
  | m + 1, f => xorFold m (fun i ↦ f i.castSucc) ^^ f (Fin.last m)

private lemma xorFold_false (m : ℕ) : xorFold m (fun _ ↦ false) = false := by
  induction m with
  | zero => rfl
  | succ m ih => simp [xorFold, ih]

private lemma xorFold_xor (m : ℕ) (f g : Fin m → Bool) :
    xorFold m (fun i ↦ f i ^^ g i) = (xorFold m f ^^ xorFold m g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [xorFold, ih]
    cases xorFold m (fun i ↦ f i.castSucc) <;>
      cases xorFold m (fun i ↦ g i.castSucc) <;>
      cases f (Fin.last m) <;>
      cases g (Fin.last m) <;> rfl

private lemma xorFold_single : ∀ {m : ℕ} (c : Bool) (i₀ : Fin m),
    xorFold m (fun i ↦ c && decide (i = i₀)) = c
  | 0, _, i₀ => i₀.elim0
  | m + 1, c, i₀ => by
    refine Fin.lastCases ?_ ?_ i₀
    · simp only [xorFold, decide_true, Bool.and_true]
      have hcast : (fun i : Fin m ↦ c && decide (i.castSucc = Fin.last m)) = fun _ ↦ false := by
        ext i
        simp [(Fin.castSucc_lt_last i).ne]
      rw [hcast, xorFold_false]
      cases c <;> rfl
    · intro j
      simp only [xorFold]
      have hlast : decide (Fin.last m = j.castSucc) = false :=
        decide_eq_false (Fin.castSucc_lt_last j).ne'
      have hcast : (fun i : Fin m ↦ c && decide (i.castSucc = j.castSucc)) =
          fun i ↦ c && decide (i = j) := by
        ext i
        simp [Fin.castSucc_inj]
      rw [hlast, Bool.and_false, hcast, xorFold_single c j]
      cases c <;> rfl

/-- The **chessboard Hamming syndrome** `syn(τ) ∈ {false, true}^k` of a Boolean vector
`τ : Fin (2 ^ k) → Bool`, whose `j`-th coordinate is the Boolean XOR over `J : Fin (2 ^ k)` of
`((J : ℕ).testBit j && τ J)`. -/
def chessboardSyndrome {k : ℕ} (τ : Fin (2 ^ k) → Bool) : Fin k → Bool :=
  fun j ↦ xorFold (2 ^ k) (fun J ↦ (J : ℕ).testBit (j : ℕ) && τ J)

/-- The syndrome of the all-`false` vector is all-`false`. -/
@[simp]
theorem chessboardSyndrome_false (k : ℕ) :
    chessboardSyndrome (fun _ : Fin (2 ^ k) ↦ false) = fun _ : Fin k ↦ false := by
  ext j
  simp [chessboardSyndrome, xorFold_false]

/-- `chessboardSyndrome` is linear over coordinatewise Boolean XOR. -/
theorem chessboardSyndrome_xor {k : ℕ} (τ₁ τ₂ : Fin (2 ^ k) → Bool) (j : Fin k) :
    chessboardSyndrome (fun J ↦ τ₁ J ^^ τ₂ J) j =
      (chessboardSyndrome τ₁ j ^^ chessboardSyndrome τ₂ j) := by
  have hdist : (fun J : Fin (2 ^ k) ↦ (J : ℕ).testBit (j : ℕ) && (τ₁ J ^^ τ₂ J)) =
      fun J : Fin (2 ^ k) ↦
        (((J : ℕ).testBit (j : ℕ) && τ₁ J) ^^ ((J : ℕ).testBit (j : ℕ) && τ₂ J)) := by
    ext J
    cases (J : ℕ).testBit (j : ℕ) <;> cases τ₁ J <;> cases τ₂ J <;> rfl
  simp only [chessboardSyndrome]
  rw [hdist, xorFold_xor]

/-- Flipping coordinate `J` of `τ` XORs the `j`-th bit of `chessboardSyndrome τ` with
`(J : ℕ).testBit j`. -/
theorem chessboardSyndrome_flipBit {k : ℕ} (τ : Fin (2 ^ k) → Bool) (J : Fin (2 ^ k)) (j : Fin k) :
    chessboardSyndrome (flipBit τ J) j = (chessboardSyndrome τ j ^^ (J : ℕ).testBit (j : ℕ)) := by
  have hflip : flipBit τ J = fun I ↦ τ I ^^ decide (I = J) := by
    ext I
    simp [flipBit, flipBits]
  rw [hflip, chessboardSyndrome_xor]
  congr 1
  simp only [chessboardSyndrome]
  have hcongr : (fun I : Fin (2 ^ k) ↦ (I : ℕ).testBit (j : ℕ) && decide (I = J)) =
      fun I : Fin (2 ^ k) ↦ (J : ℕ).testBit (j : ℕ) && decide (I = J) := by
    ext I
    by_cases hIJ : I = J
    · subst hIJ; rfl
    · simp [hIJ]
  rw [hcongr]
  exact xorFold_single ((J : ℕ).testBit (j : ℕ)) J

/-- Flipping coordinate `0` leaves `chessboardSyndrome τ` unchanged. -/
@[simp]
theorem chessboardSyndrome_flipBit_zero {k : ℕ} (τ : Fin (2 ^ k) → Bool) :
    chessboardSyndrome (flipBit τ 0) = chessboardSyndrome τ := by
  ext j
  rw [chessboardSyndrome_flipBit]
  simp

/-- **Chessboard syndrome flip identity**: flipping the single coordinate `subsetBitVal S` in `τ`
flips precisely the coordinates `S` in `chessboardSyndrome τ`. -/
theorem chessboardSyndrome_flipBit_subsetBitVal {k : ℕ} (τ : Fin (2 ^ k) → Bool)
    (S : Finset (Fin k)) :
    chessboardSyndrome (flipBit τ (subsetBitVal S)) = flipBits (chessboardSyndrome τ) S := by
  ext j
  rw [chessboardSyndrome_flipBit, testBit_subsetBitVal]
  simp [flipBits]

/-- Flipping coordinate `subsetBitVal {b}` flips the single coordinate `b` of
`chessboardSyndrome τ`. -/
theorem chessboardSyndrome_flipBit_singleton {k : ℕ} (τ : Fin (2 ^ k) → Bool) (b : Fin k) :
    chessboardSyndrome (flipBit τ (subsetBitVal {b})) = flipBit (chessboardSyndrome τ) b := by
  exact chessboardSyndrome_flipBit_subsetBitVal τ {b}

/-- The unique index in `Fin (2 ^ k)` whose single-bit flip transforms `chessboardSyndrome τ` into
the target vector `w : Fin k → Bool`. -/
def chessboardTargetIndex {k : ℕ} (τ : Fin (2 ^ k) → Bool) (w : Fin k → Bool) : Fin (2 ^ k) :=
  subsetBitVal (Finset.univ.filter fun j : Fin k ↦ chessboardSyndrome τ j != w j)

/-- `chessboardTargetIndex τ w` is the `subsetBitVal` of the coordinates where
`chessboardSyndrome τ` differs from `w`. -/
theorem chessboardTargetIndex_eq {k : ℕ} (τ : Fin (2 ^ k) → Bool) (w : Fin k → Bool) :
    chessboardTargetIndex τ w =
      subsetBitVal (Finset.univ.filter fun j : Fin k ↦ chessboardSyndrome τ j != w j) := by
  rfl

/-- The `j`-th binary digit of `chessboardTargetIndex τ w` indicates whether
`chessboardSyndrome τ j` differs from `w j`. -/
@[simp]
theorem testBit_chessboardTargetIndex {k : ℕ} (τ : Fin (2 ^ k) → Bool) (w : Fin k → Bool)
    (j : Fin k) :
    (chessboardTargetIndex τ w : ℕ).testBit (j : ℕ) = (chessboardSyndrome τ j != w j) := by
  rw [chessboardTargetIndex, testBit_subsetBitVal]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases chessboardSyndrome τ j <;> cases w j <;> rfl

/-- Flipping `chessboardTargetIndex τ w` always sets the chessboard syndrome to `w` (even when
`chessboardSyndrome τ = w`, in which case index `0` is flipped). -/
@[simp]
theorem chessboardSyndrome_flipBit_target {k : ℕ} (τ : Fin (2 ^ k) → Bool) (w : Fin k → Bool) :
    chessboardSyndrome (flipBit τ (chessboardTargetIndex τ w)) = w := by
  rw [chessboardTargetIndex, chessboardSyndrome_flipBit_subsetBitVal]
  ext j
  simp only [flipBits, Finset.mem_filter, Finset.mem_univ, true_and]
  cases chessboardSyndrome τ j <;> cases w j <;> rfl

/-- In particular, flipping `chessboardTargetIndex τ (fun _ ↦ false)` resets the syndrome of `τ`
to the all-`false` string `0^k` using a single bit flip. -/
theorem chessboardSyndrome_reset {k : ℕ} (τ : Fin (2 ^ k) → Bool) :
    chessboardSyndrome (flipBit τ (chessboardTargetIndex τ (fun _ ↦ false))) = fun _ ↦ false := by
  exact chessboardSyndrome_flipBit_target τ (fun _ ↦ false)

/-- `chessboardSyndrome` is surjective onto `Fin k → Bool`. -/
theorem chessboardSyndrome_surjective (k : ℕ) :
    Function.Surjective (chessboardSyndrome (k := k)) := by
  exact fun w ↦ ⟨flipBit (fun _ ↦ false) (chessboardTargetIndex (fun _ ↦ false) w),
    chessboardSyndrome_flipBit_target _ w⟩

/-- If `τ' = flipBit τ J` and `chessboardSyndrome τ' = flipBit (chessboardSyndrome τ) b`, then
`J = subsetBitVal {b}`. -/
theorem eq_subsetBitVal_singleton_of_flipBit {k : ℕ} {τ : Fin (2 ^ k) → Bool} {J : Fin (2 ^ k)}
    {b : Fin k} (h : chessboardSyndrome (flipBit τ J) = flipBit (chessboardSyndrome τ) b) :
    J = subsetBitVal {b} := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < k
  · let j : Fin k := ⟨m, hm⟩
    have hj := congrFun h j
    rw [chessboardSyndrome_flipBit] at hj
    have hflip : flipBit (chessboardSyndrome τ) b j =
        (chessboardSyndrome τ j ^^ decide (j = b)) := by
      simp [flipBit, flipBits]
    rw [hflip] at hj
    have hbit : (J : ℕ).testBit m = decide (j = b) := by
      change (J : ℕ).testBit (j : ℕ) = decide (j = b)
      cases h1 : chessboardSyndrome τ j <;>
        cases h2 : (J : ℕ).testBit (j : ℕ) <;>
        cases h3 : decide (j = b) <;> simp_all
    have hsub := testBit_subsetBitVal ({b} : Finset (Fin k)) j
    simp only [Finset.mem_singleton] at hsub
    exact hbit.trans hsub.symm
  · have hge : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hm)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le J.isLt hge),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (subsetBitVal ({b} : Finset (Fin k))).isLt hge)]

/-- If both `τ` and `chessboardSyndrome τ` change in exactly one coordinate, then `τ'` is obtained
from `τ` by flipping `subsetBitVal {b}`, where `b` is the unique coordinate at which the syndrome
changes. -/
theorem eq_subsetBitVal_singleton_of_hammingDist_eq_one {k : ℕ} {τ τ' : Fin (2 ^ k) → Bool}
    (hτ : hammingDist τ τ' = 1)
    (hmem : hammingDist (chessboardSyndrome τ) (chessboardSyndrome τ') = 1) :
    ∃ b : Fin k, τ' = flipBit τ (subsetBitVal {b}) ∧
      chessboardSyndrome τ' = flipBit (chessboardSyndrome τ) b := by
  rcases hammingDist_eq_one_iff_exists_flipBit.mp hτ with ⟨J, rfl⟩
  rcases hammingDist_eq_one_iff_exists_flipBit.mp hmem with ⟨b, hb⟩
  have hJ : J = subsetBitVal {b} := eq_subsetBitVal_singleton_of_flipBit hb
  subst hJ
  exact ⟨b, rfl, hb⟩

/-- **Single-step reversibility of the chessboard syndrome** (including idle steps): if a trajectory
`τ : Fin (t + 1) → Fin (2 ^ k) → Bool` satisfies at every step either `τ (i + 1) = τ i` or both `τ`
and `chessboardSyndrome ∘ τ` change in a single coordinate, and if the final syndrome equals the
initial syndrome, then `τ (Fin.last t) = τ 0`. -/
theorem eq_of_chessboardSyndrome_step_or_eq_chain {k t : ℕ}
    (τ : Fin (t + 1) → Fin (2 ^ k) → Bool)
    (hstep : ∀ i : Fin t, τ i.succ = τ i.castSucc ∨
      (hammingDist (τ i.castSucc) (τ i.succ) = 1 ∧
        hammingDist (chessboardSyndrome (τ i.castSucc)) (chessboardSyndrome (τ i.succ)) = 1))
    (hreturn : chessboardSyndrome (τ (Fin.last t)) = chessboardSyndrome (τ 0)) :
    τ (Fin.last t) = τ 0 := by
  have hinv : ∀ m : Fin (t + 1),
      (∀ b : Fin k, (τ m (subsetBitVal {b}) ^^ τ 0 (subsetBitVal {b})) =
        (chessboardSyndrome (τ m) b ^^ chessboardSyndrome (τ 0) b)) ∧
      (∀ J : Fin (2 ^ k), (∀ b : Fin k, J ≠ subsetBitVal {b}) → τ m J = τ 0 J) := by
    refine Fin.induction ?_ ?_
    · refine ⟨fun b ↦ ?_, fun _ _ ↦ rfl⟩
      cases τ 0 (subsetBitVal {b}) <;> cases chessboardSyndrome (τ 0) b <;> rfl
    · intro i ih
      rcases hstep i with heq | ⟨hτ, hmem⟩
      · refine ⟨fun b ↦ by rw [heq]; exact ih.1 b, fun J hJ ↦ by rw [heq]; exact ih.2 J hJ⟩
      · rcases eq_subsetBitVal_singleton_of_hammingDist_eq_one hτ hmem with ⟨b₀, hτ_eq, hmem_eq⟩
        refine ⟨fun b ↦ ?_, fun J hJ ↦ ?_⟩
        · rw [hmem_eq, hτ_eq]
          have hbinj : subsetBitVal ({b} : Finset (Fin k)) = subsetBitVal {b₀} ↔ b = b₀ := by
            constructor
            · intro h
              have hset := subsetBitVal_injective k h
              exact Finset.singleton_injective hset
            · rintro rfl
              rfl
          have hfl₁ : flipBit (τ i.castSucc) (subsetBitVal {b₀}) (subsetBitVal {b}) =
              (τ i.castSucc (subsetBitVal {b}) ^^ decide (b = b₀)) := by
            simp only [flipBit, flipBits, Finset.mem_singleton, hbinj]
          have hfl₂ : flipBit (chessboardSyndrome (τ i.castSucc)) b₀ b =
              (chessboardSyndrome (τ i.castSucc) b ^^ decide (b = b₀)) := by
            simp only [flipBit, flipBits, Finset.mem_singleton]
          rw [hfl₁, hfl₂]
          have hprev := ih.1 b
          cases h1 : τ i.castSucc (subsetBitVal {b}) <;>
            cases h2 : τ 0 (subsetBitVal {b}) <;>
            cases h3 : chessboardSyndrome (τ i.castSucc) b <;>
            cases h4 : chessboardSyndrome (τ 0) b <;>
            cases h5 : decide (b = b₀) <;> simp_all
        · rw [hτ_eq, flipBit_ne _ (hJ b₀)]
          exact ih.2 J hJ
  obtain ⟨hpow, hother⟩ := hinv (Fin.last t)
  ext J
  by_cases hJ : ∃ b : Fin k, J = subsetBitVal {b}
  · rcases hJ with ⟨b, rfl⟩
    have hb := hpow b
    rw [hreturn] at hb
    cases h1 : τ (Fin.last t) (subsetBitVal {b}) <;>
      cases h2 : τ 0 (subsetBitVal {b}) <;>
      cases h3 : chessboardSyndrome (τ 0) b <;> simp_all
  · push Not at hJ
    exact hother J hJ

/-- **Single-step reversibility of the chessboard syndrome**: if every step changes `τ` in
exactly one coordinate and changes `chessboardSyndrome ∘ τ` in exactly one coordinate, and if
`chessboardSyndrome (τ (Fin.last t)) = chessboardSyndrome (τ 0)`, then `τ (Fin.last t) = τ 0`. -/
theorem eq_of_chessboardSyndrome_single_step_chain {k t : ℕ}
    (τ : Fin (t + 1) → Fin (2 ^ k) → Bool)
    (hτ : ∀ i : Fin t, hammingDist (τ i.castSucc) (τ i.succ) = 1)
    (hmem : ∀ i : Fin t,
      hammingDist (chessboardSyndrome (τ i.castSucc)) (chessboardSyndrome (τ i.succ)) = 1)
    (hreturn : chessboardSyndrome (τ (Fin.last t)) = chessboardSyndrome (τ 0)) :
    τ (Fin.last t) = τ 0 := by
  exact eq_of_chessboardSyndrome_step_or_eq_chain τ (fun i ↦ Or.inr ⟨hτ i, hmem i⟩) hreturn

private example :
    let τ : Fin (2 ^ 3) → Bool := fun J ↦ decide (J.val ∈ ({1, 5, 7} : Finset ℕ))
    let w : Fin 3 → Bool := ![true, false, true]
    chessboardSyndrome (flipBit τ (chessboardTargetIndex τ w)) = w ∧
      hammingDist τ (flipBit τ (chessboardTargetIndex τ w)) = 1 :=
  ⟨chessboardSyndrome_flipBit_target _ _, hammingDist_flipBit _ _⟩

end ChessboardSyndrome

end PaperLib.Coding
