module

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Doubly Diagonalized Latin Squares and Gergely--Hilton's Existence Theorem

A Latin square `L` of order `n` on `Fin n` is *doubly diagonalized* (`DDLS(n)`) when both its main
diagonal `i ↦ L i i` and its anti-diagonal `i ↦ L i i.rev` are bijections on `Fin n`. This module
formalizes the unbundled and bundled predicates, Kronecker product closure, algebraic and block
constructions, sharpness obstructions at orders `2` and `3`, and Gergely's (1974) / Hilton's (1973)
theorem that a doubly diagonalized Latin square of order `n` exists for every `n ≥ 4`.

## Main declarations

- `LatinSquare.IsDoublyDiagonalLatinSquare`, `LatinSquare.isDoublyDiagonalLatinSquare_def`,
  `LatinSquare.isDoublyDiagonalLatinSquare_iff`,
  `LatinSquare.isDoublyDiagonalLatinSquare_iff_injective`,
  `LatinSquare.IsDoublyDiagonalLatinSquare.isLatinSquare`,
  `LatinSquare.IsDoublyDiagonalLatinSquare.diag_bijective`,
  `LatinSquare.IsDoublyDiagonalLatinSquare.antiDiag_bijective`,
  `LatinSquare.IsDoublyDiagonalLatinSquare.toLatinSquare`:
  unbundled doubly diagonalized Latin square predicate and API.
- `LatinSquare.IsDoublyDiagonal`, `LatinSquare.isDoublyDiagonal_def`,
  `LatinSquare.isDoublyDiagonal_iff`,
  `LatinSquare.IsDoublyDiagonalLatinSquare.isDoublyDiagonal_toLatinSquare`:
  bundled predicate on `LatinSquare (Fin n)`.
- `LatinSquare.IsDoublyDiagonalLatinSquare.kronecker`,
  `LatinSquare.exists_isDoublyDiagonalLatinSquare_mul`: Kronecker product closure of doubly
  diagonalized Latin squares via `finProdFinEquiv`.
- `LatinSquare.exists_isDoublyDiagonalLatinSquare_zero`,
  `LatinSquare.exists_isDoublyDiagonalLatinSquare_one`,
  `LatinSquare.not_exists_isDoublyDiagonalLatinSquare_two`,
  `LatinSquare.not_exists_isDoublyDiagonalLatinSquare_three`:
  trivial small orders and sharpness counterexamples at orders `2` and `3`.
- `LatinSquare.exists_isDoublyDiagonalLatinSquare_of_coprime_six`,
  `LatinSquare.exists_isDoublyDiagonalLatinSquare_two_mul`,
  `LatinSquare.exists_isDoublyDiagonalLatinSquare_three_mul`:
  explicit linear and block constructions for orders coprime to `6`, `2 * m`, and `3 * m`.
- `LatinSquare.exists_isDoublyDiagonalLatinSquare`, `LatinSquare.exists_isDoublyDiagonal`:
  Gergely--Hilton existence theorem for every order `n ≥ 4`.
-/

@[expose] public section

namespace LatinSquare

/-! ### Unbundled and bundled predicates -/

section Predicates

/-- A binary table `L : Fin n → Fin n → Fin n` is a doubly diagonalized Latin square when it is a
Latin square whose main diagonal `i ↦ L i i` and anti-diagonal `i ↦ L i i.rev` are both bijections
on `Fin n`. -/
def IsDoublyDiagonalLatinSquare {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  IsLatinSquare L ∧ Function.Bijective (fun i : Fin n ↦ L i i) ∧
    Function.Bijective (fun i : Fin n ↦ L i i.rev)

/-- Definitional unfolding of `IsDoublyDiagonalLatinSquare`. -/
lemma isDoublyDiagonalLatinSquare_def {n : ℕ} {L : Fin n → Fin n → Fin n} :
    IsDoublyDiagonalLatinSquare L ↔
      IsLatinSquare L ∧ Function.Bijective (fun i : Fin n ↦ L i i) ∧
        Function.Bijective (fun i : Fin n ↦ L i i.rev) :=
  Iff.rfl

/-- Characterization of `IsDoublyDiagonalLatinSquare` by `IsLatinSquare` and bijectivity of both
diagonals. -/
@[simp, grind =]
lemma isDoublyDiagonalLatinSquare_iff {n : ℕ} {L : Fin n → Fin n → Fin n} :
    IsDoublyDiagonalLatinSquare L ↔
      IsLatinSquare L ∧ Function.Bijective (fun i : Fin n ↦ L i i) ∧
        Function.Bijective (fun i : Fin n ↦ L i i.rev) :=
  Iff.rfl

/-- On `Fin n`, a table `L` is a doubly diagonalized Latin square if and only if every row, every
column, the main diagonal, and the anti-diagonal are injective. -/
theorem isDoublyDiagonalLatinSquare_iff_injective {n : ℕ} {L : Fin n → Fin n → Fin n} :
    IsDoublyDiagonalLatinSquare L ↔
      (∀ i, Function.Injective (L i)) ∧ (∀ j, Function.Injective (fun i ↦ L i j)) ∧
        Function.Injective (fun i : Fin n ↦ L i i) ∧
        Function.Injective (fun i : Fin n ↦ L i i.rev) := by
  rw [isDoublyDiagonalLatinSquare_iff, LatinSquare.isLatinSquare_iff_isLatinRectangle,
    isLatinRectangle_iff, Finite.injective_iff_bijective, Finite.injective_iff_bijective]
  tauto

/-- Every doubly diagonalized Latin square is a Latin square. -/
theorem IsDoublyDiagonalLatinSquare.isLatinSquare {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsDoublyDiagonalLatinSquare L) : IsLatinSquare L :=
  hL.1

/-- The main diagonal of a doubly diagonalized Latin square is a bijection. -/
theorem IsDoublyDiagonalLatinSquare.diag_bijective {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsDoublyDiagonalLatinSquare L) : Function.Bijective (fun i : Fin n ↦ L i i) :=
  hL.2.1

/-- The anti-diagonal of a doubly diagonalized Latin square is a bijection. -/
theorem IsDoublyDiagonalLatinSquare.antiDiag_bijective {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsDoublyDiagonalLatinSquare L) : Function.Bijective (fun i : Fin n ↦ L i i.rev) :=
  hL.2.2

/-- Bundle a doubly diagonalized Latin square table as a `LatinSquare (Fin n)`. -/
def IsDoublyDiagonalLatinSquare.toLatinSquare {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsDoublyDiagonalLatinSquare L) : LatinSquare (Fin n) :=
  ⟨L, hL.1.1, hL.1.2⟩

/-- Definitional unfolding of `IsDoublyDiagonalLatinSquare.toLatinSquare`. -/
lemma IsDoublyDiagonalLatinSquare.toLatinSquare_def {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsDoublyDiagonalLatinSquare L) : hL.toLatinSquare = ⟨L, hL.1.1, hL.1.2⟩ :=
  rfl

/-- Evaluating `hL.toLatinSquare` at `(i, j)` returns `L i j`. -/
@[simp, grind =]
lemma IsDoublyDiagonalLatinSquare.toLatinSquare_apply {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsDoublyDiagonalLatinSquare L) (i j : Fin n) : hL.toLatinSquare i j = L i j :=
  rfl

/-- A bundled `LatinSquare (Fin n)` is doubly diagonalized when both its main diagonal and its
anti-diagonal are bijections on `Fin n`. -/
def IsDoublyDiagonal {n : ℕ} (L : LatinSquare (Fin n)) : Prop :=
  Function.Bijective (fun i : Fin n ↦ L i i) ∧ Function.Bijective (fun i : Fin n ↦ L i i.rev)

/-- Definitional unfolding of `LatinSquare.IsDoublyDiagonal`. -/
lemma isDoublyDiagonal_def {n : ℕ} {L : LatinSquare (Fin n)} :
    L.IsDoublyDiagonal ↔
      Function.Bijective (fun i : Fin n ↦ L i i) ∧
        Function.Bijective (fun i : Fin n ↦ L i i.rev) :=
  Iff.rfl

/-- Characterization of `L.IsDoublyDiagonal` by bijectivity of both diagonals. -/
@[simp, grind =]
lemma isDoublyDiagonal_iff {n : ℕ} {L : LatinSquare (Fin n)} :
    L.IsDoublyDiagonal ↔
      Function.Bijective (fun i : Fin n ↦ L i i) ∧
        Function.Bijective (fun i : Fin n ↦ L i i.rev) :=
  Iff.rfl

/-- A bundled Latin square is doubly diagonalized if and only if its underlying table satisfies
`IsDoublyDiagonalLatinSquare`. -/
lemma isDoublyDiagonal_iff_isDoublyDiagonalLatinSquare {n : ℕ}
    {L : LatinSquare (Fin n)} : L.IsDoublyDiagonal ↔ IsDoublyDiagonalLatinSquare L :=
  ⟨fun h ↦ ⟨L.isLatinSquare, h.1, h.2⟩, fun h ↦ ⟨h.2.1, h.2.2⟩⟩

/-- Bundling an unbundled doubly diagonalized Latin square produces a doubly diagonalized
`LatinSquare (Fin n)`. -/
theorem IsDoublyDiagonalLatinSquare.isDoublyDiagonal_toLatinSquare {n : ℕ}
    {L : Fin n → Fin n → Fin n} (hL : IsDoublyDiagonalLatinSquare L) :
    hL.toLatinSquare.IsDoublyDiagonal :=
  ⟨hL.2.1, hL.2.2⟩

end Predicates

/-! ### Transport along rev-compatible equivalences and Kronecker product closure -/

section Kronecker

private lemma finProdFinEquiv_rev {m n : ℕ} (p : Fin m × Fin n) :
    (finProdFinEquiv p).rev = finProdFinEquiv (p.1.rev, p.2.rev) := by
  ext
  have hp1 : p.1.val + 1 ≤ m := p.1.isLt
  have hp2 : p.2.val + 1 ≤ n := p.2.isLt
  have hlt : p.2.val + n * p.1.val + 1 ≤ m * n := (finProdFinEquiv p).isLt
  simp only [Fin.val_rev, finProdFinEquiv, Equiv.coe_fn_mk]
  zify [hp1, hp2, hlt]
  ring

/-- Transporting a doubly diagonalized Latin square on a finite carrier `α` with involution `r`
along an equivalence `e : α ≃ Fin n` intertwining `r` with `Fin.rev`. -/
private theorem isDoublyDiagonalLatinSquare_transport {n : ℕ} {α : Type*}
    (e : α ≃ Fin n) (r : α → α) (hr : ∀ x, e (r x) = (e x).rev)
    (M : α → α → α)
    (hrow : ∀ x, Function.Injective (M x))
    (hcol : ∀ y, Function.Injective (fun x ↦ M x y))
    (hdiag : Function.Injective (fun x ↦ M x x))
    (hanti : Function.Injective (fun x ↦ M x (r x))) :
    IsDoublyDiagonalLatinSquare (fun i j ↦ e (M (e.symm i) (e.symm j))) := by
  rw [isDoublyDiagonalLatinSquare_iff_injective]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
  · exact e.injective.comp ((hrow (e.symm i)).comp e.symm.injective)
  · exact e.injective.comp ((hcol (e.symm j)).comp e.symm.injective)
  · intro i₁ i₂ h
    dsimp only at h
    exact e.symm.injective (hdiag (e.injective h))
  · intro i₁ i₂ h
    dsimp only at h
    have hrev : ∀ i : Fin n, e.symm i.rev = r (e.symm i) := fun i ↦ by
      apply e.injective
      rw [Equiv.apply_symm_apply, hr, Equiv.apply_symm_apply]
    rw [hrev i₁, hrev i₂] at h
    exact e.symm.injective (hanti (e.injective h))

/-- The Kronecker product of two doubly diagonalized Latin squares `L₁` of order `m` and `L₂` of
order `n`, transported to `Fin (m * n)` via `finProdFinEquiv`. -/
def IsDoublyDiagonalLatinSquare.kronecker {m n : ℕ}
    (L₁ : Fin m → Fin m → Fin m) (L₂ : Fin n → Fin n → Fin n) :
    Fin (m * n) → Fin (m * n) → Fin (m * n) :=
  fun i j ↦
    finProdFinEquiv
      (L₁ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1,
        L₂ (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2)

/-- Definitional unfolding of `IsDoublyDiagonalLatinSquare.kronecker`. -/
lemma IsDoublyDiagonalLatinSquare.kronecker_def {m n : ℕ}
    (L₁ : Fin m → Fin m → Fin m) (L₂ : Fin n → Fin n → Fin n) :
    IsDoublyDiagonalLatinSquare.kronecker L₁ L₂ =
      fun i j ↦
        finProdFinEquiv
          (L₁ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1,
            L₂ (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2) :=
  rfl

/-- Evaluating `IsDoublyDiagonalLatinSquare.kronecker L₁ L₂` on `finProdFinEquiv p` and
`finProdFinEquiv q`. -/
@[simp, grind =]
lemma IsDoublyDiagonalLatinSquare.kronecker_apply {m n : ℕ}
    (L₁ : Fin m → Fin m → Fin m) (L₂ : Fin n → Fin n → Fin n)
    (p q : Fin m × Fin n) :
    IsDoublyDiagonalLatinSquare.kronecker L₁ L₂ (finProdFinEquiv p) (finProdFinEquiv q) =
      finProdFinEquiv (L₁ p.1 q.1, L₂ p.2 q.2) := by
  simp [IsDoublyDiagonalLatinSquare.kronecker]

/-- The Kronecker product of two doubly diagonalized Latin squares is a doubly diagonalized Latin
square. -/
theorem IsDoublyDiagonalLatinSquare.isDoublyDiagonalLatinSquare_kronecker {m n : ℕ}
    {L₁ : Fin m → Fin m → Fin m} {L₂ : Fin n → Fin n → Fin n}
    (h₁ : IsDoublyDiagonalLatinSquare L₁) (h₂ : IsDoublyDiagonalLatinSquare L₂) :
    IsDoublyDiagonalLatinSquare (IsDoublyDiagonalLatinSquare.kronecker L₁ L₂) := by
  rw [IsDoublyDiagonalLatinSquare.kronecker_def]
  exact isDoublyDiagonalLatinSquare_transport finProdFinEquiv
    (fun p ↦ (p.1.rev, p.2.rev)) (fun p ↦ (finProdFinEquiv_rev p).symm)
    (fun p q ↦ (L₁ p.1 q.1, L₂ p.2 q.2))
    (fun p q₁ q₂ h ↦ by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext ((h₁.1.1 p.1).injective h1) ((h₂.1.1 p.2).injective h2))
    (fun q p₁ p₂ h ↦ by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext ((h₁.1.2 q.1).injective h1) ((h₂.1.2 q.2).injective h2))
    (fun p₁ p₂ h ↦ by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (h₁.2.1.injective h1) (h₂.2.1.injective h2))
    (fun p₁ p₂ h ↦ by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (h₁.2.2.injective h1) (h₂.2.2.injective h2))

/-- Existence of doubly diagonalized Latin squares is closed under multiplication of orders. -/
theorem exists_isDoublyDiagonalLatinSquare_mul {m n : ℕ}
    (hm : ∃ L₁ : Fin m → Fin m → Fin m, IsDoublyDiagonalLatinSquare L₁)
    (hn : ∃ L₂ : Fin n → Fin n → Fin n, IsDoublyDiagonalLatinSquare L₂) :
    ∃ L : Fin (m * n) → Fin (m * n) → Fin (m * n), IsDoublyDiagonalLatinSquare L := by
  rcases hm with ⟨L₁, h₁⟩
  rcases hn with ⟨L₂, h₂⟩
  exact ⟨IsDoublyDiagonalLatinSquare.kronecker L₁ L₂,
    h₁.isDoublyDiagonalLatinSquare_kronecker h₂⟩

end Kronecker

/-! ### Trivial orders `0, 1` and sharpness counterexamples at orders `2, 3` -/

section SmallCasesAndSharpness

/-- A doubly diagonalized Latin square of order `0` exists vacuously. -/
theorem exists_isDoublyDiagonalLatinSquare_zero :
    ∃ L : Fin 0 → Fin 0 → Fin 0, IsDoublyDiagonalLatinSquare L := by
  refine ⟨fun i _ ↦ i.elim0, ?_⟩
  rw [isDoublyDiagonalLatinSquare_iff_injective]
  exact ⟨fun i ↦ i.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- A doubly diagonalized Latin square of order `1` exists trivially. -/
theorem exists_isDoublyDiagonalLatinSquare_one :
    ∃ L : Fin 1 → Fin 1 → Fin 1, IsDoublyDiagonalLatinSquare L := by
  refine ⟨fun _ _ ↦ 0, ?_⟩
  rw [isDoublyDiagonalLatinSquare_iff_injective]
  refine ⟨fun _ a b _ ↦ Subsingleton.elim a b, fun _ a b _ ↦ Subsingleton.elim a b,
    fun a b _ ↦ Subsingleton.elim a b, fun a b _ ↦ Subsingleton.elim a b⟩

/-- No doubly diagonalized Latin square of order `2` exists. -/
theorem not_exists_isDoublyDiagonalLatinSquare_two :
    ¬ ∃ L : Fin 2 → Fin 2 → Fin 2, IsDoublyDiagonalLatinSquare L := by
  rintro ⟨L, hL⟩
  rw [isDoublyDiagonalLatinSquare_iff_injective] at hL
  rcases hL with ⟨hrow, hcol, _, hanti⟩
  have h01 : L 0 0 ≠ L 0 1 := fun h ↦ absurd (hrow 0 h) (by decide)
  have h10 : L 0 0 ≠ L 1 0 := fun h ↦ absurd (hcol 0 h) (by decide)
  have h01_10 : L 0 1 ≠ L 1 0 := fun h ↦
    absurd (hanti (show L 0 (0 : Fin 2).rev = L 1 (1 : Fin 2).rev from h)) (by decide)
  have hcard : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b ≠ c → False := by decide
  exact hcard (L 0 0) (L 0 1) (L 1 0) h01 h10 h01_10

/-- No doubly diagonalized Latin square of order `3` exists. -/
theorem not_exists_isDoublyDiagonalLatinSquare_three :
    ¬ ∃ L : Fin 3 → Fin 3 → Fin 3, IsDoublyDiagonalLatinSquare L := by
  rintro ⟨L, hL⟩
  rw [isDoublyDiagonalLatinSquare_iff_injective] at hL
  rcases hL with ⟨hrow, hcol, hdiag, hanti⟩
  have h01 : L 0 1 ≠ L 0 0 := fun h ↦ absurd (hrow 0 h) (by decide)
  have h02 : L 0 1 ≠ L 0 2 := fun h ↦ absurd (hrow 0 h) (by decide)
  have h11 : L 0 1 ≠ L 1 1 := fun h ↦ absurd (hcol 1 h) (by decide)
  have hd01 : L 0 0 ≠ L 1 1 := fun h ↦ absurd (hdiag h) (by decide)
  have ha01 : L 0 2 ≠ L 1 1 := fun h ↦
    absurd (hanti (show L 0 (0 : Fin 3).rev = L 1 (1 : Fin 3).rev from h)) (by decide)
  have h00_02 : L 0 0 ≠ L 0 2 := fun h ↦ absurd (hrow 0 h) (by decide)
  have hfour : ∀ a b c d : Fin 3,
      a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d ≠ c → False := by decide
  exact hfour (L 0 0) (L 0 1) (L 0 2) (L 1 1)
    h01.symm h00_02 h02 hd01.symm h11.symm ha01.symm

end SmallCasesAndSharpness

/-! ### `ZMod` arithmetic helpers and linear construction for `gcd n 6 = 1` -/

section ZModConstructions

private lemma zmod_finEquiv_rev {n : ℕ} [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n).toEquiv i.rev = -1 - (ZMod.finEquiv n).toEquiv i := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k =>
    have hadd : i.rev.val + i.val + 1 = k + 1 := by
      rw [Fin.val_rev]
      omega
    have hcast : ((i.rev.val : ZMod (k + 1)) + (i.val : ZMod (k + 1)) + 1) = 0 := by
      have h0 : ((i.rev.val + i.val + 1 : ℕ) : ZMod (k + 1)) = 0 := by
        rw [hadd]
        exact ZMod.natCast_self (k + 1)
      push_cast at h0
      exact h0
    have hval : ∀ x : Fin (k + 1), (ZMod.finEquiv (k + 1)).toEquiv x = (x.val : ZMod (k + 1)) :=
      fun x ↦ (ZMod.natCast_zmod_val (n := k + 1) x).symm
    rw [hval i.rev, hval i]
    linear_combination hcast

private lemma zmod_finEquiv_symm_neg_one_sub {n : ℕ} [NeZero n] (x : ZMod n) :
    (ZMod.finEquiv n).toEquiv.symm (-1 - x) = ((ZMod.finEquiv n).toEquiv.symm x).rev := by
  apply (ZMod.finEquiv n).toEquiv.injective
  rw [Equiv.apply_symm_apply, zmod_finEquiv_rev, Equiv.apply_symm_apply]

private lemma zmod_mul_right_injective {n : ℕ} (a : ℕ) (hcop : Nat.Coprime a n) :
    Function.Injective (fun x : ZMod n ↦ (a : ZMod n) * x) := by
  have hu : IsUnit (a : ZMod n) := (ZMod.isUnit_iff_coprime a n).mpr hcop
  intro x y h
  exact hu.mul_left_cancel h

private lemma zmod_two_mul_injective {m : ℕ} (hcop : Nat.Coprime m 6) :
    Function.Injective (fun x : ZMod m ↦ (2 : ZMod m) * x) := by
  have h2 : Nat.Coprime 2 m := (hcop.coprime_dvd_right (by decide : 2 ∣ 6)).symm
  simpa using zmod_mul_right_injective 2 h2

private lemma zmod_three_mul_injective {m : ℕ} (hcop : Nat.Coprime m 6) :
    Function.Injective (fun x : ZMod m ↦ (3 : ZMod m) * x) := by
  have h3 : Nat.Coprime 3 m := (hcop.coprime_dvd_right (by decide : 3 ∣ 6)).symm
  simpa using zmod_mul_right_injective 3 h3

private lemma zmod_natCast_ne_zero {m : ℕ} (k : ℕ) (hk0 : 0 < k) (hkm : k < m) :
    (k : ZMod m) ≠ 0 := by
  intro h
  have hdvd : m ∣ k := (ZMod.natCast_eq_zero_iff k m).mp h
  exact Nat.not_lt_of_ge (Nat.le_of_dvd hk0 hdvd) hkm

/-- For every `n ≥ 1` coprime to `6`, the linear table `(i, j) ↦ i + 2 * j` on `ZMod n` defines
a doubly diagonalized Latin square of order `n`. -/
theorem exists_isDoublyDiagonalLatinSquare_of_coprime_six {n : ℕ} (hn : 1 ≤ n)
    (hcop : Nat.Coprime n 6) :
    ∃ L : Fin n → Fin n → Fin n, IsDoublyDiagonalLatinSquare L := by
  have : NeZero n := ⟨by omega⟩
  have h2 := zmod_two_mul_injective hcop
  have h3 := zmod_three_mul_injective hcop
  refine ⟨_, isDoublyDiagonalLatinSquare_transport (ZMod.finEquiv n).toEquiv.symm
    (fun x : ZMod n ↦ -1 - x) (fun x ↦ zmod_finEquiv_symm_neg_one_sub x)
    (fun x y : ZMod n ↦ x + 2 * y) ?_ ?_ ?_ ?_⟩
  · intro x y₁ y₂ h
    exact h2 (add_left_cancel h)
  · intro y x₁ x₂ h
    exact add_right_cancel h
  · intro x₁ x₂ h
    dsimp only at h
    apply h3
    dsimp only
    linear_combination h
  · intro x₁ x₂ h
    dsimp only at h
    linear_combination -h

/-! ### General `k × m` shifted-block Latin square helper -/

private lemma block_equiv_rev {k m : ℕ} [NeZero k] [NeZero m] (p : ZMod k × ZMod m) :
    ((Equiv.prodCongr (ZMod.finEquiv k).toEquiv.symm (ZMod.finEquiv m).toEquiv.symm).trans
      finProdFinEquiv) (-1 - p.1, -1 - p.2) =
    (((Equiv.prodCongr (ZMod.finEquiv k).toEquiv.symm (ZMod.finEquiv m).toEquiv.symm).trans
      finProdFinEquiv) p).rev := by
  rcases p with ⟨a, i⟩
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    zmod_finEquiv_symm_neg_one_sub, finProdFinEquiv_rev]

private lemma block_row_injective {k m : ℕ} (hcop : Nat.Coprime m 6)
    (f : ZMod m → ZMod m → ZMod k) (p : ZMod k × ZMod m) :
    Function.Injective (fun q : ZMod k × ZMod m ↦
      (p.1 + q.1 + f (p.2 + (p.1.val : ZMod m)) q.2,
        p.2 + (p.1.val : ZMod m) + 2 * q.2)) := by
  intro q₁ q₂ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h1 h2
  have hq2 : q₁.2 = q₂.2 := zmod_two_mul_injective hcop (add_left_cancel h2)
  rw [hq2] at h1
  have hq1 : q₁.1 = q₂.1 := by linear_combination h1
  exact Prod.ext hq1 hq2

private lemma block_col_injective {k m : ℕ}
    (f : ZMod m → ZMod m → ZMod k) (q : ZMod k × ZMod m) :
    Function.Injective (fun p : ZMod k × ZMod m ↦
      (p.1 + q.1 + f (p.2 + (p.1.val : ZMod m)) q.2,
        p.2 + (p.1.val : ZMod m) + 2 * q.2)) := by
  intro p₁ p₂ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h1 h2
  have hu : p₁.2 + (p₁.1.val : ZMod m) = p₂.2 + (p₂.1.val : ZMod m) := add_right_cancel h2
  rw [hu] at h1
  have hp1 : p₁.1 = p₂.1 := by linear_combination h1
  rw [hp1] at hu
  have hp2 : p₁.2 = p₂.2 := add_right_cancel hu
  exact Prod.ext hp1 hp2

/-! ### `2 * m` block construction (`5 ≤ m`, `gcd m 6 = 1`) -/

private def fTwo {m : ℕ} (u j : ZMod m) : ZMod 2 :=
  if u = j then 0
  else if u - j = 1 then 1
  else if u + j = -1 then (if u + 1 = -1 then 1 else 0)
  else if u + j = 0 then (if u - 1 = 1 then 0 else 1)
  else 0

private lemma zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private lemma zmod3_cases : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

private lemma fTwo_anti_ne {m : ℕ} (hm : 5 ≤ m) (hcop : Nat.Coprime m 6) (i : ZMod m) :
    fTwo i (-1 - i) ≠ fTwo (i + 2) (-2 - i) := by
  have h1 : (1 : ZMod m) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := m) 1 (by omega) (by omega)
  have h2 : (2 : ZMod m) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := m) 2 (by omega) (by omega)
  have h3 : (3 : ZMod m) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := m) 3 (by omega) (by omega)
  have h4 : (4 : ZMod m) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := m) 4 (by omega) (by omega)
  have h2inj := zmod_two_mul_injective hcop
  have hs1 : i + (-1 - i) = -1 := by ring
  have hs2 : (i + 2) + (-2 - i) = 0 := by ring
  have hne01 : (0 : ZMod m) ≠ -1 := fun h ↦ h1 (by linear_combination h)
  have hd1 : i - (-1 - i) = 2 * i + 1 := by ring
  have hd2 : (i + 2) - (-2 - i) = 2 * i + 4 := by ring
  by_cases hc1 : i = -1 - i
  · have h2i : 2 * i + 1 = 0 := by linear_combination hc1
    have h2ne0 : i + 2 ≠ -2 - i := fun h ↦ h3 (by linear_combination h - h2i)
    have h2ne1 : (i + 2) - (-2 - i) ≠ 1 := fun h ↦ h2 (by linear_combination -hd2 - h2i + h)
    have hu2 : (i + 2) - 1 ≠ 1 := fun h ↦ h1 (by
      have hi0 : i = 0 := by linear_combination h
      rw [hi0] at h2i; linear_combination h2i)
    have hlhs : fTwo i (-1 - i) = 0 := by unfold fTwo; split_ifs; rfl
    have hrhs : fTwo (i + 2) (-2 - i) = 1 := by
      unfold fTwo
      simp only [h2ne0, h2ne1, hs2, hne01, hu2, ↓reduceIte]
    rw [hlhs, hrhs]; decide
  · by_cases hc2 : i - (-1 - i) = 1
    · have hi0 : i = 0 := by
        apply h2inj
        dsimp only
        linear_combination hc2 - hd1
      have h2ne0 : i + 2 ≠ -2 - i := fun h ↦ h4 (by rw [hi0] at h; linear_combination h)
      have h2ne1 : (i + 2) - (-2 - i) ≠ 1 := fun h ↦ h3 (by rw [hi0] at h; linear_combination h)
      have hu2 : (i + 2) - 1 = 1 := by rw [hi0]; ring
      have hlhs : fTwo i (-1 - i) = 1 := by unfold fTwo; split_ifs; rfl
      have hrhs : fTwo (i + 2) (-2 - i) = 0 := by
        unfold fTwo
        simp only [h2ne0, h2ne1, hs2, hne01, hu2, ↓reduceIte]
      rw [hlhs, hrhs]; decide
    · by_cases hc3 : i + 2 = -2 - i
      · have hi2 : i = -2 := by
          apply h2inj
          dsimp only
          linear_combination hc3
        have hu1 : i + 1 = -1 := by rw [hi2]; ring
        have hlhs : fTwo i (-1 - i) = 1 := by
          unfold fTwo; simp only [hc1, hc2, hs1, hu1, ↓reduceIte]
        have hrhs : fTwo (i + 2) (-2 - i) = 0 := by unfold fTwo; split_ifs; rfl
        rw [hlhs, hrhs]; decide
      · by_cases hc4 : (i + 2) - (-2 - i) = 1
        · have hu1 : i + 1 ≠ -1 := fun h ↦ h1 (by
            have hi2 : i = -2 := by linear_combination h
            rw [hi2] at hc4; linear_combination -hc4)
          have hlhs : fTwo i (-1 - i) = 0 := by
            unfold fTwo; simp only [hc1, hc2, hs1, hu1, ↓reduceIte]
          have hrhs : fTwo (i + 2) (-2 - i) = 1 := by unfold fTwo; split_ifs; rfl
          rw [hlhs, hrhs]; decide
        · have hu1 : i + 1 ≠ -1 := fun h ↦ hc3 (by linear_combination 2 * h)
          have hu2 : (i + 2) - 1 ≠ 1 := fun h ↦ hc2 (by linear_combination 2 * h)
          have hlhs : fTwo i (-1 - i) = 0 := by
            unfold fTwo; simp only [hc1, hc2, hs1, hu1, ↓reduceIte]
          have hrhs : fTwo (i + 2) (-2 - i) = 1 := by
            unfold fTwo
            simp only [hc3, hc4, hs2, hne01, hu2, ↓reduceIte]
          rw [hlhs, hrhs]; decide

/-- For every `m ≥ 5` coprime to `6`, there exists a doubly diagonalized Latin square of order
`2 * m`. -/
theorem exists_isDoublyDiagonalLatinSquare_two_mul {m : ℕ} (hm : 5 ≤ m) (hcop : Nat.Coprime m 6) :
    ∃ L : Fin (2 * m) → Fin (2 * m) → Fin (2 * m), IsDoublyDiagonalLatinSquare L := by
  have : NeZero m := ⟨by omega⟩
  have h1m : (1 : ZMod m) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := m) 1 (by omega) (by omega)
  have hv0 : ((0 : ZMod 2).val : ZMod m) = 0 := by
    rw [show (0 : ZMod 2).val = 0 from rfl]; simp
  have hv1 : ((1 : ZMod 2).val : ZMod m) = 1 := by
    rw [show (1 : ZMod 2).val = 1 from rfl]; simp
  let e : ZMod 2 × ZMod m ≃ Fin (2 * m) :=
    (Equiv.prodCongr (ZMod.finEquiv 2).toEquiv.symm (ZMod.finEquiv m).toEquiv.symm).trans
      finProdFinEquiv
  let M : (ZMod 2 × ZMod m) → (ZMod 2 × ZMod m) → (ZMod 2 × ZMod m) :=
    fun p q ↦ (p.1 + q.1 + fTwo (p.2 + (p.1.val : ZMod m)) q.2,
      p.2 + (p.1.val : ZMod m) + 2 * q.2)
  refine ⟨_, isDoublyDiagonalLatinSquare_transport e (fun p ↦ (-1 - p.1, -1 - p.2))
    (fun p ↦ block_equiv_rev p) M
    (block_row_injective hcop fTwo) (block_col_injective fTwo) ?_ ?_⟩
  · intro ⟨a₁, i₁⟩ ⟨a₂, i₂⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only [M] at h1 h2
    have hdiag_f : ∀ (a : ZMod 2) (i : ZMod m),
        a + a + fTwo (i + (a.val : ZMod m)) i = a := fun a i ↦ by
      rcases zmod2_cases a with rfl | rfl
      · rw [hv0, add_zero, add_zero]; unfold fTwo; simp only [↓reduceIte]; rfl
      · rw [hv1]
        have hne : i + 1 ≠ i := fun heq ↦ h1m (by linear_combination heq)
        have hsub : (i + 1) - i = 1 := by ring
        unfold fTwo; simp only [hne, hsub, ↓reduceIte]; decide
    rw [hdiag_f a₁ i₁, hdiag_f a₂ i₂] at h1
    subst h1
    have hi : i₁ = i₂ := by
      apply zmod_three_mul_injective hcop
      dsimp only
      linear_combination h2
    rw [hi]
  · intro ⟨a₁, i₁⟩ ⟨a₂, i₂⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only [M] at h1 h2
    have ha_cancel : ∀ a : ZMod 2, a + (-1 - a) = 1 := by decide
    rw [ha_cancel a₁, ha_cancel a₂] at h1
    have hf : fTwo (i₁ + (a₁.val : ZMod m)) (-1 - i₁) =
        fTwo (i₂ + (a₂.val : ZMod m)) (-1 - i₂) := add_left_cancel h1
    rcases zmod2_cases a₁ with rfl | rfl <;> rcases zmod2_cases a₂ with rfl | rfl
    · rw [hv0, add_zero] at h2
      have hi : i₁ = i₂ := by linear_combination -h2
      rw [hi]
    · rw [hv0, hv1, add_zero] at hf h2
      have hi2 : i₂ = i₁ + 1 := by linear_combination h2
      rw [hi2] at hf
      have harg1 : i₁ + 1 + 1 = i₁ + 2 := by ring
      have harg2 : -1 - (i₁ + 1) = -2 - i₁ := by ring
      rw [harg1, harg2] at hf
      exact absurd hf (fTwo_anti_ne hm hcop i₁)
    · rw [hv0, hv1, add_zero] at hf h2
      have hi1 : i₁ = i₂ + 1 := by linear_combination -h2
      rw [hi1] at hf
      have harg1 : i₂ + 1 + 1 = i₂ + 2 := by ring
      have harg2 : -1 - (i₂ + 1) = -2 - i₂ := by ring
      rw [harg1, harg2] at hf
      exact absurd hf.symm (fTwo_anti_ne hm hcop i₂)
    · rw [hv1] at h2
      have hi : i₁ = i₂ := by linear_combination -h2
      rw [hi]

/-! ### `3 * m` block construction (`11 ≤ m`, `gcd m 6 = 1`) -/

private def inD {m : ℕ} (u j : ZMod m) : Prop :=
  u - j = 0 ∨ u - j = 1 ∨ u - j = 2

private instance instDecidableInD {m : ℕ} (u j : ZMod m) : Decidable (inD u j) := by
  unfold inD; infer_instance

private def fThree {m : ℕ} (u j : ZMod m) : ZMod 3 :=
  if inD u j then 0
  else if u + j = -1 then
    if inD u (-1 - u) then 0
    else if inD (u + 2) (-2 - u) then 1
    else if inD (u + 4) (-3 - u) then 1
    else 0
  else if u + j = 0 then
    let k := u - 2
    if inD k (-1 - k) then 1
    else if inD (k + 2) (-2 - k) then 0
    else if inD (k + 4) (-3 - k) then 2
    else 1
  else if u + j = 1 then
    let k := u - 4
    if inD k (-1 - k) then 2
    else if inD (k + 2) (-2 - k) then 2
    else if inD (k + 4) (-3 - k) then 0
    else 2
  else 0

private lemma zmod_diff_ne_three_or_six {m : ℕ} (hm : 11 ≤ m) {x y : ZMod m}
    (hx : x = 0 ∨ x = 1 ∨ x = 2) (hy : y = 0 ∨ y = 1 ∨ y = 2) :
    x - y ≠ 3 ∧ x - y ≠ 6 := by
  have hnz : ∀ k : ℕ, 0 < k → k ≤ 8 → (k : ZMod m) ≠ 0 :=
    fun k hk0 hk8 ↦ zmod_natCast_ne_zero k hk0 (by omega)
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> constructor <;> intro h
  · exact hnz 3 (by omega) (by omega) (by norm_num; linear_combination -h)
  · exact hnz 6 (by omega) (by omega) (by norm_num; linear_combination -h)
  · exact hnz 4 (by omega) (by omega) (by norm_num; linear_combination -h)
  · exact hnz 7 (by omega) (by omega) (by norm_num; linear_combination -h)
  · exact hnz 5 (by omega) (by omega) (by norm_num; linear_combination -h)
  · exact hnz 8 (by omega) (by omega) (by norm_num; linear_combination -h)
  · exact hnz 2 (by omega) (by omega) (by norm_num; linear_combination -h)
  · exact hnz 5 (by omega) (by omega) (by norm_num; linear_combination -h)
  · exact hnz 3 (by omega) (by omega) (by norm_num; linear_combination -h)
  · exact hnz 6 (by omega) (by omega) (by norm_num; linear_combination -h)
  · exact hnz 4 (by omega) (by omega) (by norm_num; linear_combination -h)
  · exact hnz 7 (by omega) (by omega) (by norm_num; linear_combination -h)
  · exact hnz 1 (by omega) (by omega) (by norm_num; linear_combination -h)
  · exact hnz 4 (by omega) (by omega) (by norm_num; linear_combination -h)
  · exact hnz 2 (by omega) (by omega) (by norm_num; linear_combination -h)
  · exact hnz 5 (by omega) (by omega) (by norm_num; linear_combination -h)
  · exact hnz 3 (by omega) (by omega) (by norm_num; linear_combination -h)
  · exact hnz 6 (by omega) (by omega) (by norm_num; linear_combination -h)

private lemma fThree_anti_distinct {m : ℕ} (hm : 11 ≤ m) (k : ZMod m) :
    fThree k (-1 - k) ≠ fThree (k + 2) (-2 - k) ∧
    fThree k (-1 - k) ≠ fThree (k + 4) (-3 - k) ∧
    fThree (k + 2) (-2 - k) ≠ fThree (k + 4) (-3 - k) := by
  have hnot01 : ¬ (inD k (-1 - k) ∧ inD (k + 2) (-2 - k)) := by
    rintro ⟨h0, h1⟩
    have hdiff : ((k + 2) - (-2 - k)) - (k - (-1 - k)) = 3 := by ring
    exact (zmod_diff_ne_three_or_six hm h1 h0).1 hdiff
  have hnot02 : ¬ (inD k (-1 - k) ∧ inD (k + 4) (-3 - k)) := by
    rintro ⟨h0, h2⟩
    have hdiff : ((k + 4) - (-3 - k)) - (k - (-1 - k)) = 6 := by ring
    exact (zmod_diff_ne_three_or_six hm h2 h0).2 hdiff
  have hnot12 : ¬ (inD (k + 2) (-2 - k) ∧ inD (k + 4) (-3 - k)) := by
    rintro ⟨h1, h2⟩
    have hdiff : ((k + 4) - (-3 - k)) - ((k + 2) - (-2 - k)) = 3 := by ring
    exact (zmod_diff_ne_three_or_six hm h2 h1).1 hdiff
  have h1 : (1 : ZMod m) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := m) 1 (by omega) (by omega)
  have h2 : (2 : ZMod m) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := m) 2 (by omega) (by omega)
  have hne0_neg1 : (0 : ZMod m) ≠ -1 := fun h ↦ h1 (by linear_combination h)
  have hne1_neg1 : (1 : ZMod m) ≠ -1 := fun h ↦ h2 (by linear_combination h)
  have hs0 : k + (-1 - k) = -1 := by ring
  have hs1 : (k + 2) + (-2 - k) = 0 := by ring
  have hs2 : (k + 4) + (-3 - k) = 1 := by ring
  have hk1 : (k + 2) - 2 = k := by ring
  have hk2 : (k + 4) - 4 = k := by ring
  by_cases h0 : inD k (-1 - k)
  · have h1' : ¬ inD (k + 2) (-2 - k) := fun h ↦ hnot01 ⟨h0, h⟩
    have h2' : ¬ inD (k + 4) (-3 - k) := fun h ↦ hnot02 ⟨h0, h⟩
    simp only [fThree, h0, h1', h2', ↓reduceIte, hs1, hs2, hne0_neg1, hne1_neg1, h1, hk1, hk2]
    decide
  · by_cases h1' : inD (k + 2) (-2 - k)
    · have h2' : ¬ inD (k + 4) (-3 - k) := fun h ↦ hnot12 ⟨h1', h⟩
      simp only [fThree, h0, h1', h2', ↓reduceIte, hs0, hs2, hne1_neg1, h1, hk2]
      decide
    · by_cases h2' : inD (k + 4) (-3 - k)
      · simp only [fThree, h0, h1', h2', ↓reduceIte, hs0, hs1, hne0_neg1, hk1]
        decide
      · simp only [fThree, h0, h1', h2', ↓reduceIte, hs0, hs1, hs2, hne0_neg1, hne1_neg1, h1,
          hk1, hk2]
        decide

/-- For every `m ≥ 11` coprime to `6`, there exists a doubly diagonalized Latin square of order
`3 * m`. -/
theorem exists_isDoublyDiagonalLatinSquare_three_mul {m : ℕ} (hm : 11 ≤ m)
    (hcop : Nat.Coprime m 6) :
    ∃ L : Fin (3 * m) → Fin (3 * m) → Fin (3 * m), IsDoublyDiagonalLatinSquare L := by
  have : NeZero m := ⟨by omega⟩
  let e : ZMod 3 × ZMod m ≃ Fin (3 * m) :=
    (Equiv.prodCongr (ZMod.finEquiv 3).toEquiv.symm (ZMod.finEquiv m).toEquiv.symm).trans
      finProdFinEquiv
  let M : (ZMod 3 × ZMod m) → (ZMod 3 × ZMod m) → (ZMod 3 × ZMod m) :=
    fun p q ↦ (p.1 + q.1 + fThree (p.2 + (p.1.val : ZMod m)) q.2,
      p.2 + (p.1.val : ZMod m) + 2 * q.2)
  refine ⟨_, isDoublyDiagonalLatinSquare_transport e (fun p ↦ (-1 - p.1, -1 - p.2))
    (fun p ↦ block_equiv_rev p) M
    (block_row_injective hcop fThree) (block_col_injective fThree) ?_ ?_⟩
  · intro ⟨a₁, i₁⟩ ⟨a₂, i₂⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only [M] at h1 h2
    have hdiag_f : ∀ (a : ZMod 3) (i : ZMod m), fThree (i + (a.val : ZMod m)) i = 0 := fun a i ↦ by
      have hval : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by fin_cases a <;> decide
      have hin : inD (i + (a.val : ZMod m)) i := by
        unfold inD
        rcases hval with h0 | h1 | h2
        · left; rw [h0]; simp
        · right; left; rw [h1]; simp
        · right; right; rw [h2]; simp
      simp only [fThree, hin, ↓reduceIte]
    rw [hdiag_f a₁ i₁, hdiag_f a₂ i₂, add_zero, add_zero] at h1
    have ha : a₁ = a₂ := by
      have h23 : Function.Injective (fun x : ZMod 3 ↦ x + x) := by decide
      exact h23 h1
    subst ha
    have hi : i₁ = i₂ := by
      apply zmod_three_mul_injective hcop
      dsimp only
      linear_combination h2
    rw [hi]
  · intro ⟨a₁, i₁⟩ ⟨a₂, i₂⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only [M] at h1 h2
    have ha_cancel : ∀ a : ZMod 3, a + (-1 - a) = 2 := by decide
    rw [ha_cancel a₁, ha_cancel a₂] at h1
    have hf : fThree (i₁ + (a₁.val : ZMod m)) (-1 - i₁) =
        fThree (i₂ + (a₂.val : ZMod m)) (-1 - i₂) := add_left_cancel h1
    set k : ZMod m := i₁ - (a₁.val : ZMod m)
    have hi1 : i₁ = k + (a₁.val : ZMod m) := by simp [k]
    have hi2 : i₂ = k + (a₂.val : ZMod m) := by
      linear_combination h2 + hi1
    have hdist := fThree_anti_distinct hm k
    have hval0 : ((0 : ZMod 3).val : ZMod m) = 0 := by
      rw [show (0 : ZMod 3).val = 0 from rfl]; simp
    have hval1 : ((1 : ZMod 3).val : ZMod m) = 1 := by
      rw [show (1 : ZMod 3).val = 1 from rfl]; simp
    have hval2 : ((2 : ZMod 3).val : ZMod m) = 2 := by
      rw [show (2 : ZMod 3).val = 2 from rfl]; norm_num
    have ha : a₁ = a₂ := by
      rcases zmod3_cases a₁ with rfl | rfl | rfl <;>
        rcases zmod3_cases a₂ with rfl | rfl | rfl
      · rfl
      · exfalso; apply hdist.1
        rw [hi1, hi2, hval0, hval1] at hf
        simpa [show k + 1 + 1 = k + 2 by ring, show -1 - (k + 1) = -2 - k by ring] using hf
      · exfalso; apply hdist.2.1
        rw [hi1, hi2, hval0, hval2] at hf
        simpa [show k + 2 + 2 = k + 4 by ring, show -1 - (k + 2) = -3 - k by ring] using hf
      · exfalso; apply hdist.1.symm
        rw [hi1, hi2, hval0, hval1] at hf
        simpa [show k + 1 + 1 = k + 2 by ring, show -1 - (k + 1) = -2 - k by ring] using hf
      · rfl
      · exfalso; apply hdist.2.2
        rw [hi1, hi2, hval1, hval2] at hf
        simpa [show k + 1 + 1 = k + 2 by ring, show -1 - (k + 1) = -2 - k by ring,
          show k + 2 + 2 = k + 4 by ring, show -1 - (k + 2) = -3 - k by ring] using hf
      · exfalso; apply hdist.2.1.symm
        rw [hi1, hi2, hval0, hval2] at hf
        simpa [show k + 2 + 2 = k + 4 by ring, show -1 - (k + 2) = -3 - k by ring] using hf
      · exfalso; apply hdist.2.2.symm
        rw [hi1, hi2, hval1, hval2] at hf
        simpa [show k + 1 + 1 = k + 2 by ring, show -1 - (k + 1) = -2 - k by ring,
          show k + 2 + 2 = k + 4 by ring, show -1 - (k + 2) = -3 - k by ring] using hf
      · rfl
    subst ha
    exact Prod.ext rfl (by rw [hi1, hi2])

end ZModConstructions

/-! ### Small base cases (`4, 6, 8, 9, 12, 15, 18, 21, 27`) and tripling for even orders -/

section BaseCases

/-- Tripling construction: if `m` is even and admits a doubly diagonalized Latin square, then
`3 * m` also admits a doubly diagonalized Latin square. -/
private theorem exists_isDoublyDiagonalLatinSquare_three_mul_even {m : ℕ} (hm : Even m)
    (hL : ∃ L : Fin m → Fin m → Fin m, IsDoublyDiagonalLatinSquare L) :
    ∃ L' : Fin (3 * m) → Fin (3 * m) → Fin (3 * m), IsDoublyDiagonalLatinSquare L' := by
  rcases hL with ⟨L, hL⟩
  rcases hm with ⟨t, rfl⟩
  let e : ZMod 3 × Fin (t + t) ≃ Fin (3 * (t + t)) :=
    (Equiv.prodCongr (ZMod.finEquiv 3).toEquiv.symm (Equiv.refl _)).trans finProdFinEquiv
  let M : (ZMod 3 × Fin (t + t)) → (ZMod 3 × Fin (t + t)) → (ZMod 3 × Fin (t + t)) :=
    fun p q ↦ (if p.2 = q.2 then p.1 + q.1 else p.1 - q.1, L p.2 q.2)
  have hrev_ne : ∀ i : Fin (t + t), i ≠ i.rev := fun i h ↦ by
    have hval := congrArg Fin.val h
    rw [Fin.val_rev] at hval
    omega
  refine ⟨_, isDoublyDiagonalLatinSquare_transport e (fun p ↦ (-1 - p.1, p.2.rev))
    (fun ⟨a, i⟩ ↦ by
      simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
        zmod_finEquiv_symm_neg_one_sub, finProdFinEquiv_rev])
    M ?_ ?_ ?_ ?_⟩
  · intro p q₁ q₂ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only [M] at h1 h2
    have hq2 : q₁.2 = q₂.2 := (hL.1.1 p.2).injective h2
    rw [hq2] at h1
    split_ifs at h1
    · exact Prod.ext (add_left_cancel h1) hq2
    · exact Prod.ext (by linear_combination -h1) hq2
  · intro q p₁ p₂ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only [M] at h1 h2
    have hp2 : p₁.2 = p₂.2 := (hL.1.2 q.2).injective h2
    rw [hp2] at h1
    split_ifs at h1
    · exact Prod.ext (add_right_cancel h1) hp2
    · exact Prod.ext (sub_left_inj.mp h1) hp2
  · intro p₁ p₂ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only [M] at h1 h2
    simp only [↓reduceIte] at h1
    have h23 : Function.Injective (fun x : ZMod 3 ↦ x + x) := by decide
    exact Prod.ext (h23 h1) (hL.2.1.injective h2)
  · intro p₁ p₂ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only [M] at h1 h2
    simp only [hrev_ne p₁.2, hrev_ne p₂.2, ↓reduceIte] at h1
    have hanti3 : Function.Injective (fun x : ZMod 3 ↦ x - (-1 - x)) := by decide
    exact Prod.ext (hanti3 h1) (hL.2.2.injective h2)

/-- Linear construction on `ZMod p × ZMod p` for `p = 2` (`n = 4`) and `p = 3` (`n = 9`). -/
private theorem exists_ddls_sq {p : ℕ} [NeZero p] (A : ZMod p × ZMod p → ZMod p × ZMod p)
    (hA : Function.Injective A)
    (hAp : Function.Injective (fun v ↦ A v + v))
    (hAm : Function.Injective (fun v ↦ A v + (-1 - v.1, -1 - v.2))) :
    ∃ L : Fin (p * p) → Fin (p * p) → Fin (p * p), IsDoublyDiagonalLatinSquare L := by
  let e : ZMod p × ZMod p ≃ Fin (p * p) :=
    (Equiv.prodCongr (ZMod.finEquiv p).toEquiv.symm (ZMod.finEquiv p).toEquiv.symm).trans
      finProdFinEquiv
  exact ⟨_, isDoublyDiagonalLatinSquare_transport e (fun v ↦ (-1 - v.1, -1 - v.2))
    (fun v ↦ block_equiv_rev v) (fun u v ↦ A u + v)
    (fun u v₁ v₂ h ↦ add_left_cancel h)
    (fun v u₁ u₂ h ↦ hA (add_right_cancel h))
    hAp hAm⟩

/-- Linear construction on `(ZMod p × ZMod p) × ZMod p` for `p = 2` (`n = 8`) and `p = 3`
(`n = 27`). -/
private theorem exists_ddls_cube {p : ℕ} [NeZero p]
    (A : (ZMod p × ZMod p) × ZMod p → (ZMod p × ZMod p) × ZMod p)
    (hA : Function.Injective A)
    (hAp : Function.Injective (fun v ↦ A v + v))
    (hAm : Function.Injective (fun v ↦ A v + ((-1 - v.1.1, -1 - v.1.2), -1 - v.2))) :
    ∃ L : Fin ((p * p) * p) → Fin ((p * p) * p) → Fin ((p * p) * p),
      IsDoublyDiagonalLatinSquare L := by
  let e2 : ZMod p × ZMod p ≃ Fin (p * p) :=
    (Equiv.prodCongr (ZMod.finEquiv p).toEquiv.symm (ZMod.finEquiv p).toEquiv.symm).trans
      finProdFinEquiv
  let e3 : (ZMod p × ZMod p) × ZMod p ≃ Fin ((p * p) * p) :=
    (Equiv.prodCongr e2 (ZMod.finEquiv p).toEquiv.symm).trans finProdFinEquiv
  refine ⟨_, isDoublyDiagonalLatinSquare_transport e3
    (fun v ↦ ((-1 - v.1.1, -1 - v.1.2), -1 - v.2)) (fun ⟨⟨x, y⟩, z⟩ ↦ ?_)
    (fun u v ↦ A u + v)
    (fun u v₁ v₂ h ↦ add_left_cancel h)
    (fun v u₁ u₂ h ↦ hA (add_right_cancel h))
    hAp hAm⟩
  simp only [e3, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply]
  rw [show e2 (-1 - x, -1 - y) = (e2 (x, y)).rev from block_equiv_rev (x, y),
    zmod_finEquiv_symm_neg_one_sub]
  exact (finProdFinEquiv_rev (e2 (x, y), (ZMod.finEquiv p).toEquiv.symm z)).symm

private theorem exists_isDoublyDiagonalLatinSquare_four :
    ∃ L : Fin 4 → Fin 4 → Fin 4, IsDoublyDiagonalLatinSquare L :=
  exists_ddls_sq (p := 2) (fun v ↦ (v.2, v.1 + v.2)) (by decide) (by decide) (by decide)

private theorem exists_isDoublyDiagonalLatinSquare_eight :
    ∃ L : Fin 8 → Fin 8 → Fin 8, IsDoublyDiagonalLatinSquare L :=
  exists_ddls_cube (p := 2) (fun v ↦ ((v.1.2, v.2), v.1.1 + v.1.2))
    (by decide) (by decide) (by decide)

private theorem exists_isDoublyDiagonalLatinSquare_nine :
    ∃ L : Fin 9 → Fin 9 → Fin 9, IsDoublyDiagonalLatinSquare L :=
  exists_ddls_sq (p := 3) (fun v ↦ (-v.2, v.1)) (by decide) (by decide) (by decide)

private theorem exists_isDoublyDiagonalLatinSquare_twentySeven :
    ∃ L : Fin 27 → Fin 27 → Fin 27, IsDoublyDiagonalLatinSquare L :=
  exists_ddls_cube (p := 3) (fun v ↦ ((v.1.2, v.2), v.1.2 - v.1.1))
    (by decide) (by decide) (by decide)

private def ddlsSix : Fin 6 → Fin 6 → Fin 6
  | ⟨0, _⟩ => ![0, 1, 2, 3, 4, 5]
  | ⟨1, _⟩ => ![1, 2, 0, 5, 3, 4]
  | ⟨2, _⟩ => ![4, 3, 5, 0, 2, 1]
  | ⟨3, _⟩ => ![3, 0, 1, 4, 5, 2]
  | ⟨4, _⟩ => ![5, 4, 3, 2, 1, 0]
  | ⟨5, _⟩ => ![2, 5, 4, 1, 0, 3]

private theorem exists_isDoublyDiagonalLatinSquare_six :
    ∃ L : Fin 6 → Fin 6 → Fin 6, IsDoublyDiagonalLatinSquare L := by
  refine ⟨ddlsSix, ?_⟩
  rw [isDoublyDiagonalLatinSquare_iff_injective]
  refine ⟨by decide, by decide, by decide, by decide⟩

private theorem exists_isDoublyDiagonalLatinSquare_twelve :
    ∃ L : Fin 12 → Fin 12 → Fin 12, IsDoublyDiagonalLatinSquare L :=
  exists_isDoublyDiagonalLatinSquare_three_mul_even ⟨2, rfl⟩
    exists_isDoublyDiagonalLatinSquare_four

private theorem exists_isDoublyDiagonalLatinSquare_eighteen :
    ∃ L : Fin 18 → Fin 18 → Fin 18, IsDoublyDiagonalLatinSquare L :=
  exists_isDoublyDiagonalLatinSquare_three_mul_even ⟨3, rfl⟩
    exists_isDoublyDiagonalLatinSquare_six

private def fFifteen (u j : ZMod 5) : ZMod 3 :=
  match u.val, j.val with
  | 1, 0 | 1, 1 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 1 | 4, 0 => 1
  | 2, 2 | 2, 4 | 3, 2 | 3, 3 | 4, 2 | 4, 3 => 2
  | _, _ => 0

private theorem exists_isDoublyDiagonalLatinSquare_fifteen :
    ∃ L : Fin 15 → Fin 15 → Fin 15, IsDoublyDiagonalLatinSquare L := by
  let e : ZMod 3 × ZMod 5 ≃ Fin (3 * 5) :=
    (Equiv.prodCongr (ZMod.finEquiv 3).toEquiv.symm (ZMod.finEquiv 5).toEquiv.symm).trans
      finProdFinEquiv
  let M : (ZMod 3 × ZMod 5) → (ZMod 3 × ZMod 5) → (ZMod 3 × ZMod 5) :=
    fun p q ↦ (p.1 + q.1 + fFifteen (p.2 + (p.1.val : ZMod 5)) q.2,
      p.2 + (p.1.val : ZMod 5) + 2 * q.2)
  exact ⟨_, isDoublyDiagonalLatinSquare_transport e (fun p ↦ (-1 - p.1, -1 - p.2))
    (fun p ↦ block_equiv_rev p) M
    (block_row_injective (by decide) fFifteen) (block_col_injective fFifteen)
    (by decide) (by decide)⟩

private def fTwentyOne (u j : ZMod 7) : ZMod 3 :=
  match u.val, j.val with
  | 2, 4 | 2, 6 | 3, 4 | 3, 5 | 4, 4 | 5, 2 | 5, 5 | 6, 1 | 6, 5 | 6, 6 => 1
  | 2, 5 | 3, 1 | 3, 3 | 4, 2 | 5, 1 | 5, 3 | 6, 0 | 6, 2 => 2
  | _, _ => 0

private theorem exists_isDoublyDiagonalLatinSquare_twentyOne :
    ∃ L : Fin 21 → Fin 21 → Fin 21, IsDoublyDiagonalLatinSquare L := by
  let e : ZMod 3 × ZMod 7 ≃ Fin (3 * 7) :=
    (Equiv.prodCongr (ZMod.finEquiv 3).toEquiv.symm (ZMod.finEquiv 7).toEquiv.symm).trans
      finProdFinEquiv
  let M : (ZMod 3 × ZMod 7) → (ZMod 3 × ZMod 7) → (ZMod 3 × ZMod 7) :=
    fun p q ↦ (p.1 + q.1 + fTwentyOne (p.2 + (p.1.val : ZMod 7)) q.2,
      p.2 + (p.1.val : ZMod 7) + 2 * q.2)
  exact ⟨_, isDoublyDiagonalLatinSquare_transport e (fun p ↦ (-1 - p.1, -1 - p.2))
    (fun p ↦ block_equiv_rev p) M
    (block_row_injective (by decide) fTwentyOne) (block_col_injective fTwentyOne)
    (by decide) (by decide)⟩

end BaseCases

/-! ### Gergely--Hilton existence theorem for all `n ≥ 4` -/

section MainTheorem

private lemma coprime_six_of_not_dvd {m : ℕ} (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) :
    Nat.Coprime m 6 := by
  have hc2 : Nat.Coprime m 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |>.symm
  have hc3 : Nat.Coprime m 3 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3 |>.symm
  exact hc2.mul_right hc3

/-- Gergely's (1974) / Hilton's (1973) theorem: a doubly diagonalized Latin square of order `n`
exists for every `n ≥ 4`. -/
theorem exists_isDoublyDiagonalLatinSquare {n : ℕ} (hn : 4 ≤ n) :
    ∃ L : Fin n → Fin n → Fin n, IsDoublyDiagonalLatinSquare L := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h4 : 4 ∣ n
    · rcases h4 with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by omega
      by_cases hk : k < 4
      · interval_cases k
        · exact exists_isDoublyDiagonalLatinSquare_four
        · exact exists_isDoublyDiagonalLatinSquare_eight
        · exact exists_isDoublyDiagonalLatinSquare_twelve
      · push Not at hk
        exact exists_isDoublyDiagonalLatinSquare_mul exists_isDoublyDiagonalLatinSquare_four
          (ih k (by omega) hk)
    · by_cases h9 : 9 ∣ n
      · rcases h9 with ⟨k, rfl⟩
        have hk1 : 1 ≤ k := by omega
        by_cases hk : k < 4
        · interval_cases k
          · exact exists_isDoublyDiagonalLatinSquare_nine
          · exact exists_isDoublyDiagonalLatinSquare_eighteen
          · exact exists_isDoublyDiagonalLatinSquare_twentySeven
        · push Not at hk
          exact exists_isDoublyDiagonalLatinSquare_mul exists_isDoublyDiagonalLatinSquare_nine
            (ih k (by omega) hk)
      · by_cases h2 : 2 ∣ n
        · by_cases h3 : 3 ∣ n
          · have h6 : 6 ∣ n := (Nat.coprime_two_left.mpr (by decide : Odd 3)).mul_dvd_of_dvd_of_dvd
              h2 h3
            rcases h6 with ⟨m, rfl⟩
            have hm2 : ¬ 2 ∣ m := fun ⟨q, hq⟩ ↦ h4 ⟨3 * q, by omega⟩
            have hm3 : ¬ 3 ∣ m := fun ⟨q, hq⟩ ↦ h9 ⟨2 * q, by omega⟩
            have hcop : Nat.Coprime m 6 := coprime_six_of_not_dvd hm2 hm3
            have hm1 : 1 ≤ m := by omega
            by_cases hm_eq : m = 1
            · subst hm_eq; exact exists_isDoublyDiagonalLatinSquare_six
            · have hm5 : 5 ≤ m := by
                by_contra hlt
                push Not at hlt
                interval_cases m <;> omega
              exact exists_isDoublyDiagonalLatinSquare_mul exists_isDoublyDiagonalLatinSquare_six
                (exists_isDoublyDiagonalLatinSquare_of_coprime_six (by omega) hcop)
          · rcases h2 with ⟨m, rfl⟩
            have hm2 : ¬ 2 ∣ m := fun ⟨q, hq⟩ ↦ h4 ⟨q, by omega⟩
            have hm3 : ¬ 3 ∣ m := fun ⟨q, hq⟩ ↦ h3 ⟨2 * q, by omega⟩
            have hcop : Nat.Coprime m 6 := coprime_six_of_not_dvd hm2 hm3
            have hm5 : 5 ≤ m := by
              by_contra hlt
              push Not at hlt
              interval_cases m <;> omega
            exact exists_isDoublyDiagonalLatinSquare_two_mul hm5 hcop
        · by_cases h3 : 3 ∣ n
          · rcases h3 with ⟨m, rfl⟩
            have hm2 : ¬ 2 ∣ m := fun ⟨q, hq⟩ ↦ h2 ⟨3 * q, by omega⟩
            have hm3 : ¬ 3 ∣ m := fun ⟨q, hq⟩ ↦ h9 ⟨q, by omega⟩
            have hcop : Nat.Coprime m 6 := coprime_six_of_not_dvd hm2 hm3
            by_cases hm11 : 11 ≤ m
            · exact exists_isDoublyDiagonalLatinSquare_three_mul hm11 hcop
            · push Not at hm11
              interval_cases m
              · omega
              · omega
              · exact absurd ⟨1, rfl⟩ hm2
              · exact absurd ⟨1, rfl⟩ hm3
              · exact absurd ⟨2, rfl⟩ hm2
              · exact exists_isDoublyDiagonalLatinSquare_fifteen
              · exact absurd ⟨3, rfl⟩ hm2
              · exact exists_isDoublyDiagonalLatinSquare_twentyOne
              · exact absurd ⟨4, rfl⟩ hm2
              · exact absurd ⟨3, rfl⟩ hm3
              · exact absurd ⟨5, rfl⟩ hm2
          · exact exists_isDoublyDiagonalLatinSquare_of_coprime_six (by omega)
              (coprime_six_of_not_dvd h2 h3)

/-- Bundled Gergely--Hilton theorem: for every `n ≥ 4`, there exists a doubly diagonalized
`LatinSquare (Fin n)`. -/
theorem exists_isDoublyDiagonal {n : ℕ} (hn : 4 ≤ n) :
    ∃ L : LatinSquare (Fin n), L.IsDoublyDiagonal := by
  rcases exists_isDoublyDiagonalLatinSquare hn with ⟨L, hL⟩
  exact ⟨hL.toLatinSquare, hL.isDoublyDiagonal_toLatinSquare⟩

end MainTheorem

end LatinSquare
