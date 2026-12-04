module

public import PaperLib.Data.Nat.CantorPairing
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Rat.Lemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Boustrophedon (Serpentine) Pairing and Coprime Rational Enumerations

Cantor's diagonal pairing `Nat.cantorPair` traverses every antidiagonal `x + y = d` in the same
direction, causing an unbounded grid jump from `(0, d)` to `(d + 1, 0)` at each diagonal boundary.
Reversing the traversal direction on odd antidiagonals yields the *boustrophedon* (serpentine or
zig-zag) pairing `Nat.boustrophedonPair : ℕ × ℕ → ℕ`, visiting every lattice point of `ℕ × ℕ`
along a continuous unit-Chebyshev-step path while preserving the antidiagonal triangular blocks
`[(d + 1).choose 2, (d + 2).choose 2)`.

Building directly on `PaperLib.Data.Nat.CantorPairing`, this module develops:
1. **Boustrophedon pairing and unpairing on `ℕ × ℕ`** (`Nat.boustrophedonPair`,
   `Nat.boustrophedonUnpair`, `Nat.boustrophedonEquiv`): closed-form triangular encoding/decoding
   reusing `Nat.cantorDiag`, exact equivalence with `Nat.cantorPair` / `Nat.cantorUnpair` up to
   odd-diagonal coordinate swap, antidiagonal interval bijection, exact one-step recurrence
   characterizing all four grid step vectors `(-1, 1)`, `(1, -1)`, `(0, 1)`, `(1, 0)`, unit
   Chebyshev step continuity, and a contrast witness showing `Nat.cantorUnpair` jumps by `2` at
   `n = 2`.
2. **Positive-integer pairing and integer interleaving** (`PNat.boustrophedonEquiv`,
   `PNat.intInterleaveEquiv`): conjugation of `Nat.boustrophedonEquiv` to `ℕ+ × ℕ+ ≃ ℕ+`, and the
   alternating enumeration `1 ↦ 0, 2 ↦ 1, 3 ↦ -1, 4 ↦ 2, 5 ↦ -2, …` with explicit inverse.
3. **Duplicate-skipping coprime enumerations of `ℚ_{>0}` and `ℚ`** (`Nat.IsCoprimeBoustrophedon`,
   `Rat.posBoustrophedonEquiv`, `Rat.intEquivOfPosEquiv`, `Rat.boustrophedonEquiv`): filtering
   the boustrophedon grid to reduced positive fractions via `Nat.nth` / `Nat.count`, yielding
   explicit bijections `ℕ+ ≃ {q : ℚ // 0 < q}` and `ℕ+ ≃ ℚ` together with exact initial values
   `(1, 1/2, 2, 3, 1/3, 1/4, 2/3, 3/2, 4)` and `(0, 1, -1, 1/2, -1/2)`.

## Main declarations

* `Nat.boustrophedonPair`, `Nat.boustrophedonUnpair`, `Nat.boustrophedonEquiv`: serpentine
  pairing on `ℕ × ℕ`, triangular inverse via `Nat.cantorDiag`, and explicit `ℕ × ℕ ≃ ℕ`.
* `Nat.boustrophedonUnpair_succ_eq`, `Nat.boustrophedonUnpair_succ_step`,
  `Nat.boustrophedonUnpair_succ_natAbs_le_one`, `Nat.boustrophedonUnpair_succ_chebyshev_eq_one`,
  `Nat.cantorUnpair_succ_step_gt_one_witness`: exact step recurrence, Chebyshev step-`1`
  continuity of the serpentine path, and discontinuity contrast for `Nat.cantorUnpair`.
* `Nat.IsCoprimeBoustrophedon`, `Nat.infinite_setOf_isCoprimeBoustrophedon`,
  `Nat.isCoprimeBoustrophedon_zero`, `Nat.not_isCoprimeBoustrophedon_four`: coprimality predicate
  on boustrophedon lattice indices with infinitude and positive/negative witnesses.
* `PNat.boustrophedonEquiv`, `PNat.intInterleaveEquiv`: positive-integer boustrophedon bijection
  `ℕ+ × ℕ+ ≃ ℕ+` and alternating integer enumeration `ℕ+ ≃ ℤ`.
* `Rat.posBoustrophedonEquiv`, `Rat.posBoustrophedonEquiv_initial_values`,
  `Rat.intEquivOfPosEquiv`, `Rat.boustrophedonEquiv`, `Rat.boustrophedonEquiv_initial_values`:
  duplicate-skipping coprime enumerations of `{q : ℚ // 0 < q}` and `ℚ` with initial values.
-/

@[expose] public section

namespace Nat

open Function

/-! ### Boustrophedon pairing and unpairing on `ℕ × ℕ` -/

/-- Boustrophedon (serpentine) pairing on `ℕ × ℕ`: on antidiagonal `d = p.1 + p.2`, even
diagonals are traversed in increasing order of `p.2` and odd diagonals in increasing order of
`p.1`. -/
@[pp_nodot]
def boustrophedonPair (p : ℕ × ℕ) : ℕ :=
  let d := p.1 + p.2
  if d % 2 = 0 then (d + 1).choose 2 + p.2 else (d + 1).choose 2 + p.1

/-- Definitional formula for `Nat.boustrophedonPair`. -/
theorem boustrophedonPair_def (p : ℕ × ℕ) :
    boustrophedonPair p =
      if (p.1 + p.2) % 2 = 0 then (p.1 + p.2 + 1).choose 2 + p.2
      else (p.1 + p.2 + 1).choose 2 + p.1 :=
  rfl

/-- `boustrophedonPair` agrees with `cantorPair` on even antidiagonals and with swapped `cantorPair`
on odd antidiagonals. -/
theorem boustrophedonPair_eq_cantorPair (p : ℕ × ℕ) :
    boustrophedonPair p =
      if (p.1 + p.2) % 2 = 0 then cantorPair p.1 p.2 else cantorPair p.2 p.1 := by
  rw [boustrophedonPair_def, cantorPair_def, cantorPair_def, add_comm p.2 p.1]

/-- Base value `boustrophedonPair (0, 0) = 0`. -/
@[simp, grind =]
theorem boustrophedonPair_zero_zero : boustrophedonPair (0, 0) = 0 := by
  simp [boustrophedonPair_def]

/-- Lower triangular bound `(p.1 + p.2 + 1).choose 2 ≤ boustrophedonPair p`. -/
theorem choose_add_succ_two_le_boustrophedonPair (p : ℕ × ℕ) :
    (p.1 + p.2 + 1).choose 2 ≤ boustrophedonPair p := by
  rw [boustrophedonPair_eq_cantorPair]
  split_ifs
  · exact choose_add_succ_two_le_cantorPair p.1 p.2
  · simpa only [add_comm p.2 p.1] using choose_add_succ_two_le_cantorPair p.2 p.1

/-- Strict upper triangular bound `boustrophedonPair p < (p.1 + p.2 + 2).choose 2`. -/
theorem boustrophedonPair_lt_choose_add_two_two (p : ℕ × ℕ) :
    boustrophedonPair p < (p.1 + p.2 + 2).choose 2 := by
  rw [boustrophedonPair_eq_cantorPair]
  split_ifs
  · exact cantorPair_lt_choose_add_two_two p.1 p.2
  · simpa only [add_comm p.2 p.1] using cantorPair_lt_choose_add_two_two p.2 p.1

/-- `cantorDiag` recovers the antidiagonal sum `p.1 + p.2` of `boustrophedonPair p`. -/
@[simp, grind =]
theorem cantorDiag_boustrophedonPair (p : ℕ × ℕ) :
    cantorDiag (boustrophedonPair p) = p.1 + p.2 := by
  rw [boustrophedonPair_eq_cantorPair]
  split_ifs
  · exact cantorDiag_cantorPair p.1 p.2
  · rw [cantorDiag_cantorPair, add_comm]

/-- Explicit inverse of `Nat.boustrophedonPair`, reusing `Nat.cantorDiag`. -/
@[pp_nodot]
def boustrophedonUnpair (n : ℕ) : ℕ × ℕ :=
  let d := cantorDiag n
  let r := n - (d + 1).choose 2
  if d % 2 = 0 then (d - r, r) else (r, d - r)

/-- Definitional formula for `Nat.boustrophedonUnpair`. -/
theorem boustrophedonUnpair_def (n : ℕ) :
    boustrophedonUnpair n =
      if cantorDiag n % 2 = 0 then
        (cantorDiag n - (n - (cantorDiag n + 1).choose 2), n - (cantorDiag n + 1).choose 2)
      else
        (n - (cantorDiag n + 1).choose 2, cantorDiag n - (n - (cantorDiag n + 1).choose 2)) :=
  rfl

/-- `boustrophedonUnpair` equals `cantorUnpair` on even antidiagonals and `(cantorUnpair n).swap`
on odd antidiagonals. -/
theorem boustrophedonUnpair_eq_cantorUnpair (n : ℕ) :
    boustrophedonUnpair n =
      if cantorDiag n % 2 = 0 then cantorUnpair n else (cantorUnpair n).swap := by
  rw [boustrophedonUnpair_def, cantorUnpair_def]
  split_ifs <;> rfl

/-- Base value `boustrophedonUnpair 0 = (0, 0)`. -/
@[simp, grind =]
theorem boustrophedonUnpair_zero : boustrophedonUnpair 0 = (0, 0) := by
  simp [boustrophedonUnpair_eq_cantorUnpair]

/-- The coordinates of `boustrophedonUnpair n` sum to `cantorDiag n`. -/
@[simp, grind =]
theorem boustrophedonUnpair_fst_add_snd (n : ℕ) :
    (boustrophedonUnpair n).1 + (boustrophedonUnpair n).2 = cantorDiag n := by
  rw [boustrophedonUnpair_eq_cantorUnpair]
  split_ifs
  · exact cantorUnpair_fst_add_snd n
  · rw [Prod.fst_swap, Prod.snd_swap, add_comm, cantorUnpair_fst_add_snd]

/-- Left-inverse law: `boustrophedonUnpair (boustrophedonPair p) = p`. -/
@[simp, grind =]
theorem boustrophedonUnpair_boustrophedonPair (p : ℕ × ℕ) :
    boustrophedonUnpair (boustrophedonPair p) = p := by
  rw [boustrophedonUnpair_eq_cantorUnpair, cantorDiag_boustrophedonPair,
    boustrophedonPair_eq_cantorPair]
  split_ifs <;> simp

/-- Right-inverse law: `boustrophedonPair (boustrophedonUnpair n) = n`. -/
@[simp, grind =]
theorem boustrophedonPair_boustrophedonUnpair (n : ℕ) :
    boustrophedonPair (boustrophedonUnpair n) = n := by
  rw [boustrophedonPair_eq_cantorPair, boustrophedonUnpair_fst_add_snd,
    boustrophedonUnpair_eq_cantorUnpair]
  split_ifs <;> simp

/-- Explicit boustrophedon equivalence `ℕ × ℕ ≃ ℕ`. -/
def boustrophedonEquiv : ℕ × ℕ ≃ ℕ where
  toFun := boustrophedonPair
  invFun := boustrophedonUnpair
  left_inv := boustrophedonUnpair_boustrophedonPair
  right_inv := boustrophedonPair_boustrophedonUnpair

/-- Definitional characterization of `Nat.boustrophedonEquiv`. -/
theorem boustrophedonEquiv_def :
    boustrophedonEquiv =
      ⟨boustrophedonPair, boustrophedonUnpair,
        boustrophedonUnpair_boustrophedonPair, boustrophedonPair_boustrophedonUnpair⟩ :=
  rfl

@[simp, grind =]
theorem boustrophedonEquiv_apply (p : ℕ × ℕ) : boustrophedonEquiv p = boustrophedonPair p := rfl

@[simp, grind =]
theorem boustrophedonEquiv_symm_apply (n : ℕ) :
    boustrophedonEquiv.symm n = boustrophedonUnpair n :=
  rfl

/-- `boustrophedonPair : ℕ × ℕ → ℕ` is bijective. -/
theorem bijective_boustrophedonPair : Bijective boustrophedonPair := boustrophedonEquiv.bijective

/-- `boustrophedonUnpair : ℕ → ℕ × ℕ` is bijective. -/
theorem bijective_boustrophedonUnpair : Bijective boustrophedonUnpair :=
  boustrophedonEquiv.symm.bijective

@[simp, grind =]
theorem boustrophedonPair_eq_boustrophedonPair {p q : ℕ × ℕ} :
    boustrophedonPair p = boustrophedonPair q ↔ p = q :=
  boustrophedonEquiv.injective.eq_iff

@[simp, grind =]
theorem boustrophedonPair_eq_zero_iff {p : ℕ × ℕ} :
    boustrophedonPair p = 0 ↔ p = (0, 0) := by
  conv_lhs => rw [← boustrophedonPair_zero_zero, boustrophedonPair_eq_boustrophedonPair]

/-- `boustrophedonPair` maps the `s`-th antidiagonal `Finset.antidiagonal s` onto the
consecutive-triangular interval `Finset.Ico ((s + 1).choose 2) ((s + 2).choose 2)`. -/
theorem image_boustrophedonPair_antidiagonal (s : ℕ) :
    Finset.image boustrophedonPair (Finset.antidiagonal s) =
      Finset.Ico ((s + 1).choose 2) ((s + 2).choose 2) := by
  ext n
  simp only [Finset.mem_image, Finset.mem_antidiagonal, Finset.mem_Ico]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [← hp]
    exact ⟨choose_add_succ_two_le_boustrophedonPair p,
      boustrophedonPair_lt_choose_add_two_two p⟩
  · intro hn
    refine ⟨boustrophedonUnpair n, ?_, boustrophedonPair_boustrophedonUnpair n⟩
    rw [boustrophedonUnpair_fst_add_snd]
    exact cantorDiag_eq_iff.mpr hn

/-! ### Serpentine grid adjacency and unit-Chebyshev step continuity -/

/-- Exact one-step recurrence for `boustrophedonUnpair (n + 1)` in terms of
`p = boustrophedonUnpair n`: even diagonals step `(-1, 1)` until the vertical axis (`p.1 = 0`)
where they step `(0, 1)`; odd diagonals step `(1, -1)` until the horizontal axis (`p.2 = 0`) where
they step `(1, 0)`. -/
theorem boustrophedonUnpair_succ_eq (n : ℕ) :
    let p := boustrophedonUnpair n
    boustrophedonUnpair (n + 1) =
      if (p.1 + p.2) % 2 = 0 then
        if p.1 = 0 then (0, p.2 + 1) else (p.1 - 1, p.2 + 1)
      else
        if p.2 = 0 then (p.1 + 1, 0) else (p.1 + 1, p.2 - 1) := by
  dsimp only
  apply boustrophedonEquiv.injective
  rw [boustrophedonEquiv_apply, boustrophedonEquiv_apply, boustrophedonPair_boustrophedonUnpair]
  nth_rw 1 [← boustrophedonPair_boustrophedonUnpair n]
  rcases boustrophedonUnpair n with ⟨x, y⟩
  dsimp only
  by_cases hpar : (x + y) % 2 = 0
  · simp only [hpar, ↓reduceIte]
    by_cases hx : x = 0
    · subst hx
      rw [zero_add] at hpar
      have hodd : (y + 1) % 2 ≠ 0 := by omega
      simp only [↓reduceIte, boustrophedonPair_def, zero_add, hpar, hodd,
        choose_succ_succ' (y + 1) 1, choose_one_right, Nat.reduceAdd]
      omega
    · have hsum : x - 1 + (y + 1) = x + y := by omega
      simp only [hx, ↓reduceIte, boustrophedonPair_def, hsum, hpar]
      omega
  · simp only [hpar, ↓reduceIte]
    by_cases hy : y = 0
    · subst hy
      rw [add_zero] at hpar
      have heven : (x + 1) % 2 = 0 := by omega
      simp only [↓reduceIte, boustrophedonPair_def, add_zero, hpar, heven,
        choose_succ_succ' (x + 1) 1, choose_one_right, Nat.reduceAdd]
      omega
    · have hsum : x + 1 + (y - 1) = x + y := by omega
      simp only [hy, ↓reduceIte, boustrophedonPair_def, hsum, hpar]
      omega

/-- Exact characterization of the integer displacement from `boustrophedonUnpair n` to
`boustrophedonUnpair (n + 1)`: every step is either an antidiagonal step `(-1, 1)` / `(1, -1)` or
an orthogonal axis-boundary step `(0, 1)` / `(1, 0)`. -/
theorem boustrophedonUnpair_succ_step (n : ℕ) :
    let p := boustrophedonUnpair n
    let q := boustrophedonUnpair (n + 1)
    ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (-1, 1) ∨
    ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (1, -1) ∨
    ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (0, 1) ∨
    ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (1, 0) := by
  dsimp only
  have hrec := boustrophedonUnpair_succ_eq n
  dsimp only at hrec
  rw [hrec]
  set p := boustrophedonUnpair n
  split_ifs with hpar h1 h2
  · right; right; left; ext <;> dsimp <;> omega
  · left; ext <;> dsimp <;> omega
  · right; right; right; ext <;> dsimp <;> omega
  · right; left; ext <;> dsimp <;> omega

/-- Grid adjacency of the boustrophedon path: consecutive lattice points differ by at most `1` in
each coordinate. -/
theorem boustrophedonUnpair_succ_natAbs_le_one (n : ℕ) :
    Int.natAbs (((boustrophedonUnpair (n + 1)).1 : ℤ) - (boustrophedonUnpair n).1) ≤ 1 ∧
      Int.natAbs (((boustrophedonUnpair (n + 1)).2 : ℤ) - (boustrophedonUnpair n).2) ≤ 1 := by
  rcases boustrophedonUnpair_succ_step n with h | h | h | h <;>
    rcases Prod.mk.inj h with ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide

/-- Every step of the boustrophedon path has Chebyshev (`ℓ^∞`) length exactly `1`. -/
theorem boustrophedonUnpair_succ_chebyshev_eq_one (n : ℕ) :
    max (Int.natAbs (((boustrophedonUnpair (n + 1)).1 : ℤ) - (boustrophedonUnpair n).1))
      (Int.natAbs (((boustrophedonUnpair (n + 1)).2 : ℤ) - (boustrophedonUnpair n).2)) = 1 := by
  rcases boustrophedonUnpair_succ_step n with h | h | h | h <;>
    rcases Prod.mk.inj h with ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide

/-- Sharpness contrast with `Nat.cantorUnpair`: standard Cantor pairing lacks unit-Chebyshev step
continuity because `cantorUnpair 2 = (0, 1)` jumps by `2` in the first coordinate to
`cantorUnpair 3 = (2, 0)`. -/
theorem cantorUnpair_succ_step_gt_one_witness :
    1 < Int.natAbs (((cantorUnpair 3).1 : ℤ) - (cantorUnpair 2).1) := by
  have h2 : cantorUnpair 2 = (0, 1) := by simpa [cantorPair_def] using cantorUnpair_cantorPair 0 1
  have h3 : cantorUnpair 3 = (2, 0) := by simpa [cantorPair_def] using cantorUnpair_cantorPair 2 0
  rw [h2, h3]
  decide

/-! ### Coprime indices along the boustrophedon lattice enumeration -/

/-- A boustrophedon index `n : ℕ` is coprime if the positive-integer lattice point
`((boustrophedonUnpair n).1 + 1, (boustrophedonUnpair n).2 + 1)` has coprime coordinates, i.e.,
represents a reduced positive rational fraction. -/
def IsCoprimeBoustrophedon (n : ℕ) : Prop :=
  ((boustrophedonUnpair n).1 + 1).Coprime ((boustrophedonUnpair n).2 + 1)

/-- Definitional formula for `Nat.IsCoprimeBoustrophedon`. -/
theorem isCoprimeBoustrophedon_def (n : ℕ) :
    IsCoprimeBoustrophedon n ↔
      ((boustrophedonUnpair n).1 + 1).Coprime ((boustrophedonUnpair n).2 + 1) :=
  Iff.rfl

/-- Decidability of `Nat.IsCoprimeBoustrophedon`. -/
instance instDecidablePredIsCoprimeBoustrophedon : DecidablePred IsCoprimeBoustrophedon :=
  fun n ↦ inferInstanceAs
    (Decidable (((boustrophedonUnpair n).1 + 1).Coprime ((boustrophedonUnpair n).2 + 1)))

@[simp, grind =]
theorem isCoprimeBoustrophedon_boustrophedonPair (p : ℕ × ℕ) :
    IsCoprimeBoustrophedon (boustrophedonPair p) ↔ (p.1 + 1).Coprime (p.2 + 1) := by
  rw [isCoprimeBoustrophedon_def, boustrophedonUnpair_boustrophedonPair]

/-- Positive witness: index `0` encodes `(1, 1)` (`1/1`), which is coprime. -/
theorem isCoprimeBoustrophedon_zero : IsCoprimeBoustrophedon 0 := by
  rw [isCoprimeBoustrophedon_def, boustrophedonUnpair_zero]
  exact Nat.coprime_one_right 1

/-- Negative witness: index `4` encodes `(2, 2)` (`2/2`), which is skipped as non-coprime. -/
theorem not_isCoprimeBoustrophedon_four : ¬ IsCoprimeBoustrophedon 4 := by
  have h4 : boustrophedonPair (1, 1) = 4 := by decide
  rw [← h4, isCoprimeBoustrophedon_boustrophedonPair]
  decide

/-- Infinitely many boustrophedon indices encode coprime positive-integer pairs. -/
theorem infinite_setOf_isCoprimeBoustrophedon : {n : ℕ | IsCoprimeBoustrophedon n}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ boustrophedonPair (k, 0)) ?_ ?_
  · intro a b hab
    exact congrArg Prod.fst (boustrophedonPair_eq_boustrophedonPair.mp hab)
  · intro k
    simp [isCoprimeBoustrophedon_boustrophedonPair]

/-- Every value `Nat.nth IsCoprimeBoustrophedon m` satisfies `IsCoprimeBoustrophedon`. -/
theorem nth_isCoprimeBoustrophedon_mem (m : ℕ) :
    IsCoprimeBoustrophedon (Nat.nth IsCoprimeBoustrophedon m) :=
  Nat.nth_mem_of_infinite infinite_setOf_isCoprimeBoustrophedon m

@[simp]
theorem count_nth_isCoprimeBoustrophedon (m : ℕ) :
    Nat.count IsCoprimeBoustrophedon (Nat.nth IsCoprimeBoustrophedon m) = m :=
  Nat.count_nth_of_infinite infinite_setOf_isCoprimeBoustrophedon m

end Nat

namespace PNat

/-! ### Positive-integer boustrophedon equivalence and integer interleaving -/

/-- Boustrophedon pairing equivalence `ℕ+ × ℕ+ ≃ ℕ+`, obtained by conjugating
`Nat.boustrophedonEquiv` by `Equiv.pnatEquivNat`. -/
def boustrophedonEquiv : ℕ+ × ℕ+ ≃ ℕ+ :=
  (Equiv.pnatEquivNat.prodCongr Equiv.pnatEquivNat).trans
    (Nat.boustrophedonEquiv.trans Equiv.pnatEquivNat.symm)

/-- Definitional characterization of `PNat.boustrophedonEquiv`. -/
theorem boustrophedonEquiv_def :
    boustrophedonEquiv =
      (Equiv.pnatEquivNat.prodCongr Equiv.pnatEquivNat).trans
        (Nat.boustrophedonEquiv.trans Equiv.pnatEquivNat.symm) :=
  rfl

@[simp, grind =]
theorem coe_boustrophedonEquiv_apply (p : ℕ+ × ℕ+) :
    (boustrophedonEquiv p : ℕ) = Nat.boustrophedonPair ((p.1 : ℕ) - 1, (p.2 : ℕ) - 1) + 1 :=
  rfl

@[simp, grind =]
theorem coe_boustrophedonEquiv_symm_fst (k : ℕ+) :
    ((boustrophedonEquiv.symm k).1 : ℕ) = (Nat.boustrophedonUnpair ((k : ℕ) - 1)).1 + 1 :=
  rfl

@[simp, grind =]
theorem coe_boustrophedonEquiv_symm_snd (k : ℕ+) :
    ((boustrophedonEquiv.symm k).2 : ℕ) = (Nat.boustrophedonUnpair ((k : ℕ) - 1)).2 + 1 :=
  rfl

@[simp, grind =]
theorem boustrophedonEquiv_one_one : boustrophedonEquiv (1, 1) = 1 := by
  apply PNat.eq
  simp

/-- Canonical alternating enumeration `ℕ+ ≃ ℤ` mapping `1 ↦ 0`, `2k ↦ k`, and `2k + 1 ↦ -k`. -/
def intInterleaveEquiv : ℕ+ ≃ ℤ where
  toFun n :=
    if (n : ℕ) % 2 = 0 then (((n : ℕ) / 2 : ℕ) : ℤ)
    else -(((n : ℕ) / 2 : ℕ) : ℤ)
  invFun z :=
    if hz : 0 < z then ⟨2 * z.natAbs, by omega⟩
    else ⟨2 * z.natAbs + 1, Nat.succ_pos _⟩
  left_inv n := by
    apply PNat.eq
    have hpos : 0 < (n : ℕ) := n.pos
    by_cases hpar : (n : ℕ) % 2 = 0
    · have hdiv : 0 < (((n : ℕ) / 2 : ℕ) : ℤ) := by omega
      simp only [hpar, ↓reduceIte, hdiv, ↓reduceDIte, Int.natAbs_natCast, PNat.mk_coe]
      omega
    · have hdiv : ¬ (0 : ℤ) < -(((n : ℕ) / 2 : ℕ) : ℤ) := by omega
      simp only [hpar, ↓reduceIte, hdiv, ↓reduceDIte, Int.natAbs_neg, Int.natAbs_natCast,
        PNat.mk_coe]
      omega
  right_inv z := by
    by_cases hz : 0 < z
    · simp only [hz, ↓reduceDIte, PNat.mk_coe]
      have hpar : 2 * z.natAbs % 2 = 0 := by omega
      simp only [hpar, ↓reduceIte]
      omega
    · simp only [hz, ↓reduceDIte, PNat.mk_coe]
      have hpar : (2 * z.natAbs + 1) % 2 ≠ 0 := by omega
      simp only [hpar, ↓reduceIte]
      omega

/-- Definitional forward formula for `PNat.intInterleaveEquiv`. -/
theorem intInterleaveEquiv_apply (n : ℕ+) :
    intInterleaveEquiv n =
      if (n : ℕ) % 2 = 0 then (((n : ℕ) / 2 : ℕ) : ℤ) else -(((n : ℕ) / 2 : ℕ) : ℤ) :=
  rfl

/-- Definitional inverse formula for `PNat.intInterleaveEquiv`. -/
theorem intInterleaveEquiv_symm_apply (z : ℤ) :
    intInterleaveEquiv.symm z =
      if hz : 0 < z then ⟨2 * z.natAbs, by omega⟩ else ⟨2 * z.natAbs + 1, Nat.succ_pos _⟩ :=
  rfl

@[simp, grind =]
theorem intInterleaveEquiv_one : intInterleaveEquiv 1 = 0 := by decide

@[simp]
theorem intInterleaveEquiv_two_mul (k : ℕ+) : intInterleaveEquiv (2 * k) = (k : ℤ) := by
  rw [intInterleaveEquiv_apply]
  have hval : ((2 * k : ℕ+) : ℕ) = 2 * (k : ℕ) := rfl
  rw [hval]
  have hpar : 2 * (k : ℕ) % 2 = 0 := by omega
  simp [hpar]

@[simp]
theorem intInterleaveEquiv_two_mul_add_one (k : ℕ+) :
    intInterleaveEquiv (2 * k + 1) = -(k : ℤ) := by
  rw [intInterleaveEquiv_apply]
  have hval : ((2 * k + 1 : ℕ+) : ℕ) = 2 * (k : ℕ) + 1 := rfl
  rw [hval]
  have hdiv : (2 * (k : ℕ) + 1) / 2 = (k : ℕ) := by omega
  simp [hdiv]

/-- Evaluation of `intInterleaveEquiv` on any even positive integer. -/
theorem intInterleaveEquiv_of_even {n : ℕ+} (hn : Even (n : ℕ)) :
    intInterleaveEquiv n = (((n : ℕ) / 2 : ℕ) : ℤ) := by
  rw [intInterleaveEquiv_apply]
  simp only [Nat.even_iff.mp hn, ↓reduceIte]

/-- Evaluation of `intInterleaveEquiv` on any odd positive integer. -/
theorem intInterleaveEquiv_of_odd {n : ℕ+} (hn : Odd (n : ℕ)) :
    intInterleaveEquiv n = -(((n : ℕ) / 2 : ℕ) : ℤ) := by
  rw [intInterleaveEquiv_apply]
  have hpar : (n : ℕ) % 2 ≠ 0 := by have := Nat.odd_iff.mp hn; omega
  simp only [hpar, ↓reduceIte]

@[simp, grind =]
theorem intInterleaveEquiv_symm_zero : intInterleaveEquiv.symm 0 = 1 := PNat.eq rfl

@[simp]
theorem intInterleaveEquiv_symm_pnat (k : ℕ+) : intInterleaveEquiv.symm (k : ℤ) = 2 * k := by
  apply intInterleaveEquiv.injective; simp

@[simp]
theorem intInterleaveEquiv_symm_neg_pnat (k : ℕ+) :
    intInterleaveEquiv.symm (-(k : ℤ)) = 2 * k + 1 := by
  apply intInterleaveEquiv.injective; simp

/-- Natural-number value of `intInterleaveEquiv.symm z` for positive `z : ℤ`. -/
theorem coe_intInterleaveEquiv_symm_of_pos {z : ℤ} (hz : 0 < z) :
    (intInterleaveEquiv.symm z : ℕ) = 2 * z.natAbs := by
  rw [intInterleaveEquiv_symm_apply]; simp [hz]

/-- Natural-number value of `intInterleaveEquiv.symm z` for nonpositive `z : ℤ`. -/
theorem coe_intInterleaveEquiv_symm_of_nonpos {z : ℤ} (hz : z ≤ 0) :
    (intInterleaveEquiv.symm z : ℕ) = 2 * z.natAbs + 1 := by
  have hnot : ¬ (0 : ℤ) < z := not_lt.mpr hz
  rw [intInterleaveEquiv_symm_apply]; simp [hnot]

/-- Natural-number value of `intInterleaveEquiv.symm z` for negative `z : ℤ`. -/
theorem coe_intInterleaveEquiv_symm_of_neg {z : ℤ} (hz : z < 0) :
    (intInterleaveEquiv.symm z : ℕ) = 2 * z.natAbs + 1 :=
  coe_intInterleaveEquiv_symm_of_nonpos hz.le

end PNat

namespace Rat

/-! ### Duplicate-skipping coprime enumerations of `{q : ℚ // 0 < q}` and `ℚ` -/

private lemma num_natCast_add_one_div_of_coprime {a b : ℕ} (h : (a + 1).Coprime (b + 1)) :
    (((a + 1 : ℚ) / (b + 1 : ℚ)).num) = (a + 1 : ℤ) := by
  have ha : (((a + 1 : ℕ) : ℤ)).natAbs = a + 1 := Int.natAbs_natCast (a + 1)
  have hb : (((b + 1 : ℕ) : ℤ)).natAbs = b + 1 := Int.natAbs_natCast (b + 1)
  have hcop : Nat.Coprime (((a + 1 : ℕ) : ℤ)).natAbs (((b + 1 : ℕ) : ℤ)).natAbs := by
    rw [ha, hb]; exact h
  have hpos : (0 : ℤ) < ((b + 1 : ℕ) : ℤ) := by omega
  simpa [Nat.cast_add, Nat.cast_one] using Rat.num_div_eq_of_coprime hpos hcop

private lemma den_natCast_add_one_div_of_coprime {a b : ℕ} (h : (a + 1).Coprime (b + 1)) :
    (((a + 1 : ℚ) / (b + 1 : ℚ)).den) = b + 1 := by
  have ha : (((a + 1 : ℕ) : ℤ)).natAbs = a + 1 := Int.natAbs_natCast (a + 1)
  have hb : (((b + 1 : ℕ) : ℤ)).natAbs = b + 1 := Int.natAbs_natCast (b + 1)
  have hcop : Nat.Coprime (((a + 1 : ℕ) : ℤ)).natAbs (((b + 1 : ℕ) : ℤ)).natAbs := by
    rw [ha, hb]; exact h
  have hpos : (0 : ℤ) < ((b + 1 : ℕ) : ℤ) := by omega
  have hden : ((((a + 1 : ℚ) / (b + 1 : ℚ)).den : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Rat.den_div_eq_of_coprime hpos hcop
  exact_mod_cast hden

/-- Duplicate-skipping boustrophedon enumeration `ℕ+ ≃ {q : ℚ // 0 < q}` of positive rationals,
mapping `k` to the reduced fraction `(p.1 + 1) / (p.2 + 1)` at the `(k - 1)`-th coprime
boustrophedon lattice index `p = Nat.boustrophedonUnpair (Nat.nth Nat.IsCoprimeBoustrophedon
(k - 1))`. -/
noncomputable def posBoustrophedonEquiv : ℕ+ ≃ {q : ℚ // 0 < q} where
  toFun k :=
    let p := Nat.boustrophedonUnpair (Nat.nth Nat.IsCoprimeBoustrophedon ((k : ℕ) - 1))
    ⟨((p.1 + 1 : ℚ) / (p.2 + 1 : ℚ)), by positivity⟩
  invFun q :=
    ⟨Nat.count Nat.IsCoprimeBoustrophedon
        (Nat.boustrophedonPair (q.1.num.natAbs - 1, q.1.den - 1)) + 1,
      Nat.succ_pos _⟩
  left_inv k := by
    apply PNat.eq
    set m : ℕ := (k : ℕ) - 1
    set n : ℕ := Nat.nth Nat.IsCoprimeBoustrophedon m
    set p : ℕ × ℕ := Nat.boustrophedonUnpair n
    have hcop : (p.1 + 1).Coprime (p.2 + 1) := Nat.nth_isCoprimeBoustrophedon_mem m
    have hnum := num_natCast_add_one_div_of_coprime hcop
    have hden := den_natCast_add_one_div_of_coprime hcop
    have hpair : Nat.boustrophedonPair (p.1, p.2) = n := Nat.boustrophedonPair_boustrophedonUnpair n
    change Nat.count Nat.IsCoprimeBoustrophedon
        (Nat.boustrophedonPair
          ((((p.1 + 1 : ℚ) / (p.2 + 1 : ℚ)).num).natAbs - 1,
            (((p.1 + 1 : ℚ) / (p.2 + 1 : ℚ)).den) - 1)) + 1 = (k : ℕ)
    rw [hnum, hden]
    have habs : ((p.1 + 1 : ℤ)).natAbs - 1 = p.1 := by omega
    rw [habs, Nat.add_sub_cancel, hpair, Nat.count_nth_isCoprimeBoustrophedon]
    have hkpos : 1 ≤ (k : ℕ) := k.pos
    omega
  right_inv q := by
    apply Subtype.ext
    have hnum_pos : 0 < q.1.num := Rat.num_pos.mpr q.2
    have hnum_abs : q.1.num.natAbs - 1 + 1 = q.1.num.natAbs := by omega
    have hden_pos : 0 < q.1.den := q.1.den_pos
    have hden_sub : q.1.den - 1 + 1 = q.1.den := by omega
    have hcop : Nat.IsCoprimeBoustrophedon
        (Nat.boustrophedonPair (q.1.num.natAbs - 1, q.1.den - 1)) := by
      rw [Nat.isCoprimeBoustrophedon_boustrophedonPair, hnum_abs, hden_sub]
      exact q.1.reduced
    set c : ℕ := Nat.count Nat.IsCoprimeBoustrophedon
      (Nat.boustrophedonPair (q.1.num.natAbs - 1, q.1.den - 1))
    change ((Nat.boustrophedonUnpair
        (Nat.nth Nat.IsCoprimeBoustrophedon (c + 1 - 1))).1 + 1 : ℚ) /
      ((Nat.boustrophedonUnpair
        (Nat.nth Nat.IsCoprimeBoustrophedon (c + 1 - 1))).2 + 1 : ℚ) = q.1
    rw [Nat.add_sub_cancel, Nat.nth_count hcop, Nat.boustrophedonUnpair_boustrophedonPair]
    dsimp only
    have hnum_cast : ((q.1.num.natAbs - 1 : ℕ) : ℚ) + 1 = (q.1.num : ℚ) := by
      have : (q.1.num.natAbs : ℤ) = q.1.num := Int.natAbs_of_nonneg hnum_pos.le
      exact_mod_cast (by omega : ((q.1.num.natAbs - 1 : ℕ) : ℤ) + 1 = q.1.num)
    have hden_cast : ((q.1.den - 1 : ℕ) : ℚ) + 1 = (q.1.den : ℚ) := by exact_mod_cast hden_sub
    rw [hnum_cast, hden_cast, Rat.num_div_den]

/-- Underlying rational value of `Rat.posBoustrophedonEquiv k`. -/
theorem coe_posBoustrophedonEquiv_apply (k : ℕ+) :
    (posBoustrophedonEquiv k : ℚ) =
      let p := Nat.boustrophedonUnpair (Nat.nth Nat.IsCoprimeBoustrophedon ((k : ℕ) - 1))
      (p.1 + 1 : ℚ) / (p.2 + 1 : ℚ) :=
  rfl

/-- Underlying natural-number value of `Rat.posBoustrophedonEquiv.symm q`. -/
theorem coe_posBoustrophedonEquiv_symm_apply (q : {q : ℚ // 0 < q}) :
    (posBoustrophedonEquiv.symm q : ℕ) =
      Nat.count Nat.IsCoprimeBoustrophedon
        (Nat.boustrophedonPair (q.1.num.natAbs - 1, q.1.den - 1)) + 1 :=
  rfl

/-- Reduced numerator of `Rat.posBoustrophedonEquiv k`. -/
theorem posBoustrophedonEquiv_num (k : ℕ+) :
    (posBoustrophedonEquiv k : ℚ).num =
      ((Nat.boustrophedonUnpair
        (Nat.nth Nat.IsCoprimeBoustrophedon ((k : ℕ) - 1))).1 + 1 : ℤ) :=
  num_natCast_add_one_div_of_coprime (Nat.nth_isCoprimeBoustrophedon_mem ((k : ℕ) - 1))

/-- Reduced denominator of `Rat.posBoustrophedonEquiv k`. -/
theorem posBoustrophedonEquiv_den (k : ℕ+) :
    (posBoustrophedonEquiv k : ℚ).den =
      (Nat.boustrophedonUnpair (Nat.nth Nat.IsCoprimeBoustrophedon ((k : ℕ) - 1))).2 + 1 :=
  den_natCast_add_one_div_of_coprime (Nat.nth_isCoprimeBoustrophedon_mem ((k : ℕ) - 1))

private lemma posBoustrophedonEquiv_eq_of_pair {k : ℕ+} {n : ℕ} {p : ℕ × ℕ} {q : ℚ}
    (hp : Nat.boustrophedonPair p = n) (hcop : (p.1 + 1).Coprime (p.2 + 1))
    (hc : Nat.count Nat.IsCoprimeBoustrophedon n = (k : ℕ) - 1)
    (hq : ((p.1 + 1 : ℚ) / (p.2 + 1 : ℚ)) = q) :
    (posBoustrophedonEquiv k : ℚ) = q := by
  have hunp : Nat.boustrophedonUnpair n = p := by
    rw [← hp, Nat.boustrophedonUnpair_boustrophedonPair]
  have his : Nat.IsCoprimeBoustrophedon n := by
    rw [Nat.isCoprimeBoustrophedon_def, hunp]; exact hcop
  rw [coe_posBoustrophedonEquiv_apply, ← hc, Nat.nth_count his, hunp]
  exact hq

private lemma count_succ_of_pair {n c : ℕ} {p : ℕ × ℕ}
    (hc : Nat.count Nat.IsCoprimeBoustrophedon n = c)
    (hp : Nat.boustrophedonPair p = n) (hcop : (p.1 + 1).Coprime (p.2 + 1)) :
    Nat.count Nat.IsCoprimeBoustrophedon (n + 1) = c + 1 := by
  have his : Nat.IsCoprimeBoustrophedon n := by
    rw [← hp, Nat.isCoprimeBoustrophedon_boustrophedonPair]; exact hcop
  rw [Nat.count_succ, hc]; simp [his]

/-- Exact initial values of `Rat.posBoustrophedonEquiv` on `1, …, 9`, yielding the classical
duplicate-skipping serpentine sequence `1, 1/2, 2, 3, 1/3, 1/4, 2/3, 3/2, 4` (with `2/2` at index
`4` skipped). -/
theorem posBoustrophedonEquiv_initial_values :
    (posBoustrophedonEquiv 1 : ℚ) = 1 ∧
    (posBoustrophedonEquiv 2 : ℚ) = 1 / 2 ∧
    (posBoustrophedonEquiv 3 : ℚ) = 2 ∧
    (posBoustrophedonEquiv 4 : ℚ) = 3 ∧
    (posBoustrophedonEquiv 5 : ℚ) = 1 / 3 ∧
    (posBoustrophedonEquiv 6 : ℚ) = 1 / 4 ∧
    (posBoustrophedonEquiv 7 : ℚ) = 2 / 3 ∧
    (posBoustrophedonEquiv 8 : ℚ) = 3 / 2 ∧
    (posBoustrophedonEquiv 9 : ℚ) = 4 := by
  have hc0 : Nat.count Nat.IsCoprimeBoustrophedon 0 = 0 := Nat.count_zero _
  have hc1 := count_succ_of_pair hc0 (p := (0, 0)) (by decide) (by decide)
  have hc2 := count_succ_of_pair hc1 (p := (0, 1)) (by decide) (by decide)
  have hc3 := count_succ_of_pair hc2 (p := (1, 0)) (by decide) (by decide)
  have hc4 := count_succ_of_pair hc3 (p := (2, 0)) (by decide) (by decide)
  have hc5 : Nat.count Nat.IsCoprimeBoustrophedon 5 = 4 := by
    rw [Nat.count_succ, hc4]; simp [Nat.not_isCoprimeBoustrophedon_four]
  have hc6 := count_succ_of_pair hc5 (p := (0, 2)) (by decide) (by decide)
  have hc7 := count_succ_of_pair hc6 (p := (0, 3)) (by decide) (by decide)
  have hc8 := count_succ_of_pair hc7 (p := (1, 2)) (by decide) (by decide)
  have hc9 := count_succ_of_pair hc8 (p := (2, 1)) (by decide) (by decide)
  exact ⟨
    posBoustrophedonEquiv_eq_of_pair (p := (0, 0)) (by decide) (by decide) hc0 (by norm_num),
    posBoustrophedonEquiv_eq_of_pair (p := (0, 1)) (by decide) (by decide) hc1 (by norm_num),
    posBoustrophedonEquiv_eq_of_pair (p := (1, 0)) (by decide) (by decide) hc2 (by norm_num),
    posBoustrophedonEquiv_eq_of_pair (p := (2, 0)) (by decide) (by decide) hc3 (by norm_num),
    posBoustrophedonEquiv_eq_of_pair (p := (0, 2)) (by decide) (by decide) hc5 (by norm_num),
    posBoustrophedonEquiv_eq_of_pair (p := (0, 3)) (by decide) (by decide) hc6 (by norm_num),
    posBoustrophedonEquiv_eq_of_pair (p := (1, 2)) (by decide) (by decide) hc7 (by norm_num),
    posBoustrophedonEquiv_eq_of_pair (p := (2, 1)) (by decide) (by decide) hc8 (by norm_num),
    posBoustrophedonEquiv_eq_of_pair (p := (3, 0)) (by decide) (by decide) hc9 (by norm_num)⟩

/-- Extend any bijection `e : ℕ+ ≃ {q : ℚ // 0 < q}` by odd sign symmetry (`0 ↦ 0`,
`+k ↦ +(e k)`, `-k ↦ -(e k)`) to a bijection `ℤ ≃ ℚ`. -/
def intEquivOfPosEquiv (e : ℕ+ ≃ {q : ℚ // 0 < q}) : ℤ ≃ ℚ where
  toFun z :=
    if hz : 0 < z then (e (⟨z.natAbs, by omega⟩ : ℕ+) : ℚ)
    else if hz' : z < 0 then -(e (⟨z.natAbs, by omega⟩ : ℕ+) : ℚ)
    else 0
  invFun q :=
    if hq : 0 < q then (e.symm ⟨q, hq⟩ : ℤ)
    else if hq' : q < 0 then -(e.symm ⟨-q, neg_pos.mpr hq'⟩ : ℤ)
    else 0
  left_inv z := by
    by_cases hz : 0 < z
    · set k : ℕ+ := ⟨z.natAbs, by omega⟩
      have hq : 0 < (e k : ℚ) := (e k).2
      have hsymm : e.symm ⟨(e k : ℚ), hq⟩ = k := e.symm_apply_apply k
      simp only [hz, ↓reduceDIte]
      change (if h : 0 < (e k : ℚ) then (e.symm ⟨(e k : ℚ), h⟩ : ℤ)
        else if h' : (e k : ℚ) < 0 then -(e.symm ⟨-(e k : ℚ), neg_pos.mpr h'⟩ : ℤ)
        else 0) = z
      rw [dite_eq_left hq, hsymm]
      have hk : (k : ℕ) = z.natAbs := rfl
      omega
    · by_cases hz' : z < 0
      · set k : ℕ+ := ⟨z.natAbs, by omega⟩
        have hpos : 0 < (e k : ℚ) := (e k).2
        have hnotpos : ¬ (0 : ℚ) < -(e k : ℚ) := by linarith
        have hneg : -(e k : ℚ) < 0 := by linarith
        have hsymm : e.symm ⟨- -(e k : ℚ), neg_pos.mpr hneg⟩ = k := by
          simpa only [neg_neg] using e.symm_apply_apply k
        simp only [hz, hz', ↓reduceDIte]
        change (if h : 0 < -(e k : ℚ) then (e.symm ⟨-(e k : ℚ), h⟩ : ℤ)
          else if h' : -(e k : ℚ) < 0 then -(e.symm ⟨- -(e k : ℚ), neg_pos.mpr h'⟩ : ℤ)
          else 0) = z
        rw [dite_eq_right hnotpos, dite_eq_left hneg, hsymm]
        have hk : (k : ℕ) = z.natAbs := rfl
        omega
      · have hz0 : z = 0 := by omega
        subst hz0
        simp
  right_inv q := by
    by_cases hq : 0 < q
    · set k : ℕ+ := e.symm ⟨q, hq⟩
      have hz : 0 < (k : ℤ) := Int.natCast_pos.mpr k.pos
      have hmk : (⟨(k : ℤ).natAbs, by omega⟩ : ℕ+) = k := PNat.eq (by simp)
      simp only [hq, ↓reduceDIte]
      change (if h : 0 < (k : ℤ) then (e (⟨(k : ℤ).natAbs, by omega⟩ : ℕ+) : ℚ)
        else if h' : (k : ℤ) < 0 then -(e (⟨(k : ℤ).natAbs, by omega⟩ : ℕ+) : ℚ) else 0) = q
      rw [dite_eq_left hz, hmk]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
    · by_cases hq' : q < 0
      · set k : ℕ+ := e.symm ⟨-q, neg_pos.mpr hq'⟩
        have hpos : 0 < (k : ℤ) := Int.natCast_pos.mpr k.pos
        have hnotpos : ¬ (0 : ℤ) < -(k : ℤ) := by omega
        have hneg : -(k : ℤ) < 0 := by omega
        have hmk : (⟨(-(k : ℤ)).natAbs, by omega⟩ : ℕ+) = k := PNat.eq (by simp)
        simp only [hq, hq', ↓reduceDIte]
        change (if h : 0 < -(k : ℤ) then (e (⟨(-(k : ℤ)).natAbs, by omega⟩ : ℕ+) : ℚ)
          else if h' : -(k : ℤ) < 0 then -(e (⟨(-(k : ℤ)).natAbs, by omega⟩ : ℕ+) : ℚ)
          else 0) = q
        rw [dite_eq_right hnotpos, dite_eq_left hneg, hmk]
        have heq := congrArg Subtype.val (e.apply_symm_apply ⟨-q, neg_pos.mpr hq'⟩)
        dsimp only at heq
        linarith
      · have hq0 : q = 0 := le_antisymm (not_lt.mp hq) (not_lt.mp hq')
        subst hq0
        simp

/-- Definitional forward formula for `Rat.intEquivOfPosEquiv`. -/
theorem intEquivOfPosEquiv_apply (e : ℕ+ ≃ {q : ℚ // 0 < q}) (z : ℤ) :
    intEquivOfPosEquiv e z =
      if hz : 0 < z then (e (⟨z.natAbs, by omega⟩ : ℕ+) : ℚ)
      else if hz' : z < 0 then -(e (⟨z.natAbs, by omega⟩ : ℕ+) : ℚ)
      else 0 :=
  rfl

/-- Definitional inverse formula for `Rat.intEquivOfPosEquiv`. -/
theorem intEquivOfPosEquiv_symm_apply (e : ℕ+ ≃ {q : ℚ // 0 < q}) (q : ℚ) :
    (intEquivOfPosEquiv e).symm q =
      if hq : 0 < q then (e.symm ⟨q, hq⟩ : ℤ)
      else if hq' : q < 0 then -(e.symm ⟨-q, neg_pos.mpr hq'⟩ : ℤ)
      else 0 :=
  rfl

@[simp, grind =]
theorem intEquivOfPosEquiv_zero (e : ℕ+ ≃ {q : ℚ // 0 < q}) : intEquivOfPosEquiv e 0 = 0 := by
  rw [intEquivOfPosEquiv_apply]; simp

@[simp]
theorem intEquivOfPosEquiv_pnat (e : ℕ+ ≃ {q : ℚ // 0 < q}) (k : ℕ+) :
    intEquivOfPosEquiv e (k : ℤ) = (e k : ℚ) := by
  rw [intEquivOfPosEquiv_apply]
  have hk : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr k.pos
  simp only [hk, ↓reduceDIte]
  have hmk : (⟨((k : ℤ)).natAbs, by omega⟩ : ℕ+) = k := PNat.eq (by simp)
  rw [hmk]

@[simp]
theorem intEquivOfPosEquiv_neg_pnat (e : ℕ+ ≃ {q : ℚ // 0 < q}) (k : ℕ+) :
    intEquivOfPosEquiv e (-(k : ℤ)) = -(e k : ℚ) := by
  rw [intEquivOfPosEquiv_apply]
  have hk : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr k.pos
  have hnotpos : ¬ (0 : ℤ) < -(k : ℤ) := by omega
  have hneg : -(k : ℤ) < 0 := by omega
  simp only [hnotpos, hneg, ↓reduceDIte]
  have hmk : (⟨(-(k : ℤ)).natAbs, by omega⟩ : ℕ+) = k := PNat.eq (by simp)
  rw [hmk]

@[simp, grind =]
theorem intEquivOfPosEquiv_symm_zero (e : ℕ+ ≃ {q : ℚ // 0 < q}) :
    (intEquivOfPosEquiv e).symm 0 = 0 := by
  rw [intEquivOfPosEquiv_symm_apply]; simp

/-- `(intEquivOfPosEquiv e).symm` on positive rationals. -/
theorem intEquivOfPosEquiv_symm_of_pos (e : ℕ+ ≃ {q : ℚ // 0 < q}) {q : ℚ} (hq : 0 < q) :
    (intEquivOfPosEquiv e).symm q = (e.symm ⟨q, hq⟩ : ℤ) := by
  rw [intEquivOfPosEquiv_symm_apply]; simp [hq]

/-- `(intEquivOfPosEquiv e).symm` on negative rationals. -/
theorem intEquivOfPosEquiv_symm_of_neg (e : ℕ+ ≃ {q : ℚ // 0 < q}) {q : ℚ} (hq : q < 0) :
    (intEquivOfPosEquiv e).symm q = -(e.symm ⟨-q, neg_pos.mpr hq⟩ : ℤ) := by
  rw [intEquivOfPosEquiv_symm_apply]
  have hnot : ¬ (0 : ℚ) < q := not_lt.mpr hq.le
  simp [hnot, hq]

/-- Signed boustrophedon enumeration `ℕ+ ≃ ℚ` interleaving `0, +q₁, -q₁, +q₂, -q₂, …` via
`PNat.intInterleaveEquiv` and `Rat.posBoustrophedonEquiv`. -/
noncomputable def boustrophedonEquiv : ℕ+ ≃ ℚ :=
  PNat.intInterleaveEquiv.trans (intEquivOfPosEquiv posBoustrophedonEquiv)

/-- Definitional characterization of `Rat.boustrophedonEquiv`. -/
theorem boustrophedonEquiv_def :
    boustrophedonEquiv =
      PNat.intInterleaveEquiv.trans (intEquivOfPosEquiv posBoustrophedonEquiv) :=
  rfl

/-- `Rat.boustrophedonEquiv` maps `1` to `0`. -/
@[simp, grind =]
theorem boustrophedonEquiv_one : boustrophedonEquiv 1 = 0 := by simp [boustrophedonEquiv_def]

/-- `Rat.boustrophedonEquiv` maps even positive integers `2 * k` to `+(posBoustrophedonEquiv k)`. -/
@[simp]
theorem boustrophedonEquiv_two_mul (k : ℕ+) :
    boustrophedonEquiv (2 * k) = (posBoustrophedonEquiv k : ℚ) := by
  simp [boustrophedonEquiv_def]

/-- `Rat.boustrophedonEquiv` maps odd positive integers `2 * k + 1` to
`-(posBoustrophedonEquiv k)`. -/
@[simp]
theorem boustrophedonEquiv_two_mul_add_one (k : ℕ+) :
    boustrophedonEquiv (2 * k + 1) = -(posBoustrophedonEquiv k : ℚ) := by
  simp [boustrophedonEquiv_def]

/-- `Rat.boustrophedonEquiv.symm` maps `0` to `1`. -/
@[simp, grind =]
theorem boustrophedonEquiv_symm_zero : boustrophedonEquiv.symm 0 = 1 := by
  simp [boustrophedonEquiv_def]

/-- `Rat.boustrophedonEquiv.symm` on positive rationals. -/
theorem boustrophedonEquiv_symm_of_pos {q : ℚ} (hq : 0 < q) :
    boustrophedonEquiv.symm q = 2 * posBoustrophedonEquiv.symm ⟨q, hq⟩ := by
  rw [boustrophedonEquiv_def, Equiv.symm_trans_apply,
    intEquivOfPosEquiv_symm_of_pos _ hq, PNat.intInterleaveEquiv_symm_pnat]

/-- `Rat.boustrophedonEquiv.symm` on negative rationals. -/
theorem boustrophedonEquiv_symm_of_neg {q : ℚ} (hq : q < 0) :
    boustrophedonEquiv.symm q = 2 * posBoustrophedonEquiv.symm ⟨-q, neg_pos.mpr hq⟩ + 1 := by
  rw [boustrophedonEquiv_def, Equiv.symm_trans_apply,
    intEquivOfPosEquiv_symm_of_neg _ hq, PNat.intInterleaveEquiv_symm_neg_pnat]

/-- Exact initial values of `Rat.boustrophedonEquiv` on `1, …, 5`, yielding
`0, 1, -1, 1/2, -1/2`. -/
theorem boustrophedonEquiv_initial_values :
    boustrophedonEquiv 1 = 0 ∧
    boustrophedonEquiv 2 = 1 ∧
    boustrophedonEquiv 3 = -1 ∧
    boustrophedonEquiv 4 = 1 / 2 ∧
    boustrophedonEquiv 5 = -1 / 2 := by
  obtain ⟨h1, h2, _⟩ := posBoustrophedonEquiv_initial_values
  refine ⟨boustrophedonEquiv_one, ?_, ?_, ?_, ?_⟩
  · rw [show (2 : ℕ+) = 2 * 1 from rfl, boustrophedonEquiv_two_mul, h1]
  · rw [show (3 : ℕ+) = 2 * 1 + 1 from rfl, boustrophedonEquiv_two_mul_add_one, h1]
  · rw [show (4 : ℕ+) = 2 * 2 from rfl, boustrophedonEquiv_two_mul, h2]
  · rw [show (5 : ℕ+) = 2 * 2 + 1 from rfl, boustrophedonEquiv_two_mul_add_one, h2]
    norm_num

end Rat
