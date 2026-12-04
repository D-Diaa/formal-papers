module

public import PaperLib.RingTheory.GeneralizedInverse.AdditiveDrazin.Cline
public import Mathlib.Data.Matrix.Block

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Block Matrix Group Inverses

This module develops explicit group-inverse (`IsGroupInvertible` / `drazinInverse`) formulas for
`2 × 2` block matrices over rings and rectangular block matrices `Matrix.fromBlocks A B C D`:

1. **Two-by-two block builder `PaperLib.Matrix.block2`**: constructs `Matrix (Fin 2) (Fin 2) R`
   from four entries without nested `!![...]` literals, with a complete algebraic, extensionality,
   and `@[simp, grind =]` entry-evaluation API.
2. **Block-diagonal and lower-triangular block group inverses**: Drazin and group invertibility of
   diagonal blocks `block2 A 0 0 D` and `fromBlocks A 0 0 D`, together with the lower-triangular
   group-inverse theorems `PaperLib.Matrix.isGroupInvertible_block2_lower`,
   `PaperLib.Matrix.drazinInverse_block2_lower`,
   `PaperLib.Matrix.isGroupInvertible_fromBlocks_lower`, and
   `PaperLib.Matrix.drazinInverse_fromBlocks_lower` under $D^\pi C = 0$.
3. **Anti-diagonal block Drazin and group inverses**: unconditional Drazin-inverse formulas and
   exact spectral-idempotent characterizations of group invertibility for `block2 0 B C 0` and
   `fromBlocks 0 B C 0`.
4. **Four dual full `2 × 2` block group-inverse theorems**: all four dual cases for
   `block2 A B C D` over an algebra `Algebra R S` (with `c : R`, `IsUnit c`, and
   `IsGroupInvertible (B * C)`) and for rectangular `fromBlocks A B C D` over a field `K`
   (without assuming `IsGroupInvertible (B * C)`).
5. **Concrete `4 × 4` non-degenerate witnesses**: explicit complex `4 × 4` matrices (both as
   `Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ)` and
   `Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ`) whose four blocks are all nonzero and singular,
   witnessing joint consistency and evaluating `drazinInverse` for both the full-block and
   lower-triangular cases.

## Main declarations

* `PaperLib.Matrix.block2`, `PaperLib.Matrix.block2_def`, `PaperLib.Matrix.block2_apply_zero_zero`,
  `PaperLib.Matrix.block2_apply_zero_one`, `PaperLib.Matrix.block2_apply_one_zero`,
  `PaperLib.Matrix.block2_apply_one_one`, `PaperLib.Matrix.block2_zero`,
  `PaperLib.Matrix.block2_one`, `PaperLib.Matrix.block2_add`, `PaperLib.Matrix.block2_neg`,
  `PaperLib.Matrix.block2_sub`, `PaperLib.Matrix.block2_smul`, `PaperLib.Matrix.block2_mul`,
  `PaperLib.Matrix.block2_eq_iff`, `PaperLib.Matrix.block2_entries`.
* `PaperLib.Matrix.isDrazinInvertible_block2_diag_iff`, `PaperLib.Matrix.drazinInverse_block2_diag`,
  `PaperLib.Matrix.isDrazinInvertible_fromBlocks_diag_iff`,
  `PaperLib.Matrix.drazinInverse_fromBlocks_diag`,
  `PaperLib.Matrix.isGroupInvertible_block2_lower`, `PaperLib.Matrix.drazinInverse_block2_lower`,
  `PaperLib.Matrix.isGroupInvertible_fromBlocks_lower`,
  `PaperLib.Matrix.drazinInverse_fromBlocks_lower`.
* `PaperLib.Matrix.isDrazinInvertible_block2_antiDiag_iff`,
  `PaperLib.Matrix.drazinInverse_block2_antiDiag`,
  `PaperLib.Matrix.isGroupInvertible_block2_antiDiag_iff`,
  `PaperLib.Matrix.isGroupInvertible_block2_antiDiag`,
  `PaperLib.Matrix.isDrazinInvertible_fromBlocks_antiDiag_iff`,
  `PaperLib.Matrix.drazinInverse_fromBlocks_antiDiag`,
  `PaperLib.Matrix.isGroupInvertible_fromBlocks_antiDiag_iff`,
  `PaperLib.Matrix.isGroupInvertible_fromBlocks_antiDiag`.
* `PaperLib.Matrix.isGroupInvertible_block2_of_topRight_zero_mul_spectralIdempotent`,
  `PaperLib.Matrix.drazinInverse_block2_of_topRight_zero_mul_spectralIdempotent`,
  `PaperLib.Matrix.isGroupInvertible_block2_of_botLeft_zero_mul_spectralIdempotent`,
  `PaperLib.Matrix.drazinInverse_block2_of_botLeft_zero_mul_spectralIdempotent`,
  `PaperLib.Matrix.isGroupInvertible_block2_of_botLeft_zero_spectralIdempotent_mul`,
  `PaperLib.Matrix.drazinInverse_block2_of_botLeft_zero_spectralIdempotent_mul`,
  `PaperLib.Matrix.isGroupInvertible_block2_of_topRight_zero_spectralIdempotent_mul`,
  `PaperLib.Matrix.drazinInverse_block2_of_topRight_zero_spectralIdempotent_mul`.
* `PaperLib.Matrix.isGroupInvertible_fromBlocks_of_topRight_zero_mul_spectralIdempotent`,
  `PaperLib.Matrix.drazinInverse_fromBlocks_of_topRight_zero_mul_spectralIdempotent`,
  `PaperLib.Matrix.isGroupInvertible_fromBlocks_of_botLeft_zero_mul_spectralIdempotent`,
  `PaperLib.Matrix.drazinInverse_fromBlocks_of_botLeft_zero_mul_spectralIdempotent`,
  `PaperLib.Matrix.isGroupInvertible_fromBlocks_of_botLeft_zero_spectralIdempotent_mul`,
  `PaperLib.Matrix.drazinInverse_fromBlocks_of_botLeft_zero_spectralIdempotent_mul`,
  `PaperLib.Matrix.isGroupInvertible_fromBlocks_of_topRight_zero_spectralIdempotent_mul`,
  `PaperLib.Matrix.drazinInverse_fromBlocks_of_topRight_zero_spectralIdempotent_mul`.
* `PaperLib.Matrix.witnessBlockA`, `PaperLib.Matrix.witnessBlockB`, `PaperLib.Matrix.witnessBlockC`,
  `PaperLib.Matrix.witnessBlockD`, `PaperLib.Matrix.witnessBlocks_nonzero_and_singular`,
  `PaperLib.Matrix.witnessBlocks_joint_consistency`.
-/

public section

namespace PaperLib

namespace Matrix

open _root_.Matrix

private lemma isDrazinInverseOf_one_drazinInverse {A : Type*} [Monoid A] [Zero A] {a : A}
    (h : _root_.IsGroupInvertible a) : _root_.IsDrazinInverseOf a (drazinInverse a) 1 := by
  rcases h with ⟨x, hx⟩; rwa [← hx.eq_drazinInverse]

private lemma drazinInverse_mul_eq_zero_of_mul_eq_zero {A : Type*} [MonoidWithZero A] {a b : A}
    (h : a * b = 0) : drazinInverse a * b = 0 := by
  calc drazinInverse a * b
      = (drazinInverse a * (a * drazinInverse a)) * b := by
        rw [← mul_assoc (drazinInverse a), drazinInverse_mul_self]
    _ = drazinInverse a * drazinInverse a * (a * b) := by
        rw [(commute_drazinInverse a).eq, ← mul_assoc (drazinInverse a), mul_assoc]
    _ = 0 := by rw [h, mul_zero]

/-! ### 1. `Matrix.block2` constructor and algebraic API -/

section Block2

/-- Construct a `2 × 2` matrix over `R` from its four entries `A`, `B`, `C`, `D`. -/
@[expose] def block2 {R : Type*} (A B C D : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => A | 0, 1 => B | 1, 0 => C | 1, 1 => D

/-- Definitional unfolding of `Matrix.block2`. -/
theorem block2_def {R : Type*} (A B C D : R) :
    block2 A B C D = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => A | 0, 1 => B | 1, 0 => C | 1, 1 => D := rfl

@[simp, grind =] theorem block2_apply_zero_zero {R : Type*} (A B C D : R) :
    block2 A B C D 0 0 = A := rfl

@[simp, grind =] theorem block2_apply_zero_one {R : Type*} (A B C D : R) :
    block2 A B C D 0 1 = B := rfl

@[simp, grind =] theorem block2_apply_one_zero {R : Type*} (A B C D : R) :
    block2 A B C D 1 0 = C := rfl

@[simp, grind =] theorem block2_apply_one_one {R : Type*} (A B C D : R) :
    block2 A B C D 1 1 = D := rfl

@[simp, grind =] theorem block2_zero {R : Type*} [Zero R] : block2 (0 : R) 0 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =] theorem block2_one {R : Type*} [Zero R] [One R] :
    block2 (1 : R) 0 0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem block2_add {R : Type*} [Add R] (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : R) :
    block2 A₁ B₁ C₁ D₁ + block2 A₂ B₂ C₂ D₂ =
      block2 (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =] theorem block2_neg {R : Type*} [Neg R] (A B C D : R) :
    -block2 A B C D = block2 (-A) (-B) (-C) (-D) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =] theorem block2_sub {R : Type*} [Sub R] (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : R) :
    block2 A₁ B₁ C₁ D₁ - block2 A₂ B₂ C₂ D₂ =
      block2 (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =] theorem block2_smul {S R : Type*} [SMul S R] (c : S) (A B C D : R) :
    c • block2 A B C D = block2 (c • A) (c • B) (c • C) (c • D) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =] theorem block2_mul {R : Type*} [AddCommMonoid R] [Mul R]
    (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : R) :
    block2 A₁ B₁ C₁ D₁ * block2 A₂ B₂ C₂ D₂ =
      block2 (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[grind =] theorem block2_eq_iff {R : Type*} {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : R} :
    block2 A₁ B₁ C₁ D₁ = block2 A₂ B₂ C₂ D₂ ↔
      A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ ∧ D₁ = D₂ := by
  refine ⟨fun h ↦ ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1,
    congrFun (congrFun h 1) 0, congrFun (congrFun h 1) 1⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- Every `2 × 2` matrix equals `block2` of its four entries. -/
theorem block2_entries {R : Type*} (M : Matrix (Fin 2) (Fin 2) R) :
    block2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem block2_diag_pow {R : Type*} [Semiring R] (A D : R) (k : ℕ) :
    block2 A 0 0 D ^ k = block2 (A ^ k) 0 0 (D ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

end Block2

/-! ### 2. Block-diagonal and lower-triangular block group inverses -/

section BlockDiagAndLower

section Block2DiagAndLower

variable {R : Type*} [Ring R]

private lemma isDrazinInverseOf_block2_diag {A D X Y : R} {k l : ℕ}
    (hA : _root_.IsDrazinInverseOf A X k) (hD : _root_.IsDrazinInverseOf D Y l) :
    _root_.IsDrazinInverseOf (block2 A 0 0 D) (block2 X 0 0 Y) (max k l) := by
  have hA' := hA.mono (le_max_left k l)
  have hD' := hD.mono (le_max_right k l)
  refine isDrazinInverseOf_iff.mpr ⟨?_, by simp [hA.2.1, hD.2.1],
    by simp [block2_diag_pow, hA'.2.2, hD'.2.2]⟩
  rw [Commute, SemiconjBy, block2_mul, block2_mul]; simp [hA.1.eq, hD.1.eq]

/-- A block-diagonal `2 × 2` matrix `block2 A 0 0 D` is Drazin invertible iff `A` and `D` are. -/
theorem isDrazinInvertible_block2_diag_iff {A D : R} :
    _root_.IsDrazinInvertible (block2 A 0 0 D) ↔
      _root_.IsDrazinInvertible A ∧ _root_.IsDrazinInvertible D := by
  refine ⟨fun ⟨X, k, hX⟩ ↦ ?_, fun ⟨⟨X, k, hX⟩, ⟨Y, l, hY⟩⟩ ↦
    ⟨block2 X 0 0 Y, max k l, isDrazinInverseOf_block2_diag hX hY⟩⟩
  have hXcomm : Commute X (block2 (1 : R) 0 0 0) :=
    hX.commute_of_commute (by rw [Commute, SemiconjBy]; simp)
  have hXeq : X = block2 (X 0 0) 0 0 (X 1 1) := by
    have hE := hXcomm.eq
    conv_lhs at hE => rw [← block2_entries X]
    conv_rhs at hE => rw [← block2_entries X]
    simp only [block2_mul, mul_one, mul_zero, zero_mul, add_zero, one_mul, block2_eq_iff] at hE
    conv_lhs => rw [← block2_entries X]
    exact block2_eq_iff.mpr ⟨rfl, hE.2.1.symm, hE.2.2.1, rfl⟩
  rw [hXeq, isDrazinInverseOf_iff] at hX
  obtain ⟨hc, hmul, hpow⟩ := hX
  rw [Commute, SemiconjBy] at hc
  simp only [block2_mul, mul_zero, add_zero, zero_mul, zero_add, block2_eq_iff] at hc hmul
  simp only [block2_diag_pow, block2_mul, mul_zero, add_zero, zero_mul, zero_add,
    block2_eq_iff] at hpow
  exact ⟨⟨X 0 0, k, hc.1, hmul.1, hpow.1⟩, ⟨X 1 1, k, hc.2.2.2, hmul.2.2.2, hpow.2.2.2⟩⟩

/-- Drazin inverse of a block-diagonal `2 × 2` matrix `block2 A 0 0 D` when both `A` and `D` are
Drazin invertible. -/
theorem drazinInverse_block2_diag {A D : R}
    (hA : _root_.IsDrazinInvertible A) (hD : _root_.IsDrazinInvertible D) :
    drazinInverse (block2 A 0 0 D) = block2 (drazinInverse A) 0 0 (drazinInverse D) :=
  (isDrazinInverseOf_block2_diag hA.isDrazinInverseOf_drazinInverse
    hD.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm

private lemma isGroupInvertible_block2_diag {A D : R}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D) :
    _root_.IsGroupInvertible (block2 A 0 0 D) :=
  ⟨block2 (drazinInverse A) 0 0 (drazinInverse D), by
    simpa only [max_self] using isDrazinInverseOf_block2_diag
      (isDrazinInverseOf_one_drazinInverse hA) (isDrazinInverseOf_one_drazinInverse hD)⟩

private lemma isDrazinInverseOf_one_block2_lower {A C D : R}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hDC : drazinSpectralIdempotent D * C = 0) :
    _root_.IsDrazinInverseOf (block2 A 0 C D)
      (block2 (drazinInverse A) 0
        (-(drazinInverse D * C * drazinInverse A) +
          drazinInverse D ^ 2 * C * drazinSpectralIdempotent A)
        (drazinInverse D)) 1 := by
  have ha := isDrazinInverseOf_one_drazinInverse hA
  have hd := isDrazinInverseOf_one_drazinInverse hD
  have hAAdA : A * drazinInverse A * A = A := by simpa only [pow_one] using ha.pow_mul_self
  have hDDdD : D * drazinInverse D * D = D := by simpa only [pow_one] using hd.pow_mul_self
  have hApA : drazinSpectralIdempotent A * A = 0 := by
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, hAAdA, sub_self]
  have hDDdC : D * drazinInverse D * C = C := by
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, sub_eq_zero] at hDC; exact hDC.symm
  have hDDd2 : D * drazinInverse D ^ 2 = drazinInverse D := by
    rw [sq, ← mul_assoc, hd.commute.eq, hd.mul_self]
  let E : R := -(drazinInverse D * C * drazinInverse A) +
    drazinInverse D ^ 2 * C * drazinSpectralIdempotent A
  have h1 : C * drazinInverse A + D * E = drazinInverse D * C * drazinSpectralIdempotent A := by
    have hDE : D * E = -(C * drazinInverse A) +
        drazinInverse D * C * drazinSpectralIdempotent A := by
      dsimp only [E]
      rw [mul_add, mul_neg, ← mul_assoc D (drazinInverse D * C) (drazinInverse A),
        ← mul_assoc D (drazinInverse D) C, hDDdC,
        ← mul_assoc D (drazinInverse D ^ 2 * C) (drazinSpectralIdempotent A),
        ← mul_assoc D (drazinInverse D ^ 2) C, hDDd2]
    rw [hDE, add_neg_cancel_left]
  have h2 : E * A + drazinInverse D * C = drazinInverse D * C * drazinSpectralIdempotent A := by
    have hEA : E * A = -(drazinInverse D * C * (drazinInverse A * A)) := by
      dsimp only [E]
      rw [add_mul, neg_mul, mul_assoc (drazinInverse D * C) (drazinInverse A) A,
        mul_assoc (drazinInverse D ^ 2 * C) (drazinSpectralIdempotent A) A, hApA, mul_zero,
        add_zero]
    rw [hEA, ← ha.commute.eq, drazinSpectralIdempotent_def, mul_sub, mul_one, neg_add_eq_sub,
      mul_assoc (drazinInverse D) C (A * drazinInverse A)]
  have h3 : drazinInverse D * C * drazinSpectralIdempotent A * A + D * drazinInverse D * C = C := by
    rw [mul_assoc (drazinInverse D * C) (drazinSpectralIdempotent A) A, hApA, mul_zero, zero_add,
      hDDdC]
  have h4 : E * (A * drazinInverse A) +
      drazinInverse D * (drazinInverse D * C * drazinSpectralIdempotent A) = E := by
    have hEAAd : E * (A * drazinInverse A) = -(drazinInverse D * C * drazinInverse A) := by
      dsimp only [E]
      rw [add_mul, neg_mul, mul_assoc (drazinInverse D * C) (drazinInverse A) (A * drazinInverse A),
        ← mul_assoc (drazinInverse A) A (drazinInverse A), ha.mul_self,
        mul_assoc (drazinInverse D ^ 2 * C) (drazinSpectralIdempotent A) (A * drazinInverse A),
        ← mul_assoc (drazinSpectralIdempotent A) A (drazinInverse A), hApA, zero_mul, mul_zero,
        add_zero]
    rw [hEAAd, ← mul_assoc (drazinInverse D) (drazinInverse D * C) (drazinSpectralIdempotent A),
      ← mul_assoc (drazinInverse D) (drazinInverse D) C, ← sq]
  rw [isDrazinInverseOf_iff, pow_one, Commute, SemiconjBy]
  refine ⟨?_, ?_, ?_⟩
  · simp only [block2_mul, mul_zero, add_zero, zero_add, zero_mul, block2_eq_iff]
    exact ⟨ha.commute.eq, trivial, h1.trans h2.symm, hd.commute.eq⟩
  · rw [mul_assoc, block2_mul]; simp only [mul_zero, add_zero, zero_add, zero_mul]
    rw [h1, block2_mul]; simp only [mul_zero, add_zero, zero_add, zero_mul, block2_eq_iff]
    exact ⟨by rw [← mul_assoc]; exact ha.mul_self, trivial, h4,
      by rw [← mul_assoc]; exact hd.mul_self⟩
  · rw [block2_mul]; simp only [mul_zero, add_zero, zero_add, zero_mul]
    rw [h1, block2_mul]; simp only [mul_zero, add_zero, zero_add, zero_mul, block2_eq_iff]
    exact ⟨hAAdA, trivial, h3, hDDdD⟩

/-- **Lower-triangular `2 × 2` block group invertibility**: if `A` and `D` are group invertible
and `drazinSpectralIdempotent D * C = 0`, then `block2 A 0 C D` is group invertible. -/
theorem isGroupInvertible_block2_lower {A C D : R}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hDC : drazinSpectralIdempotent D * C = 0) :
    _root_.IsGroupInvertible (block2 A 0 C D) :=
  ⟨_, isDrazinInverseOf_one_block2_lower hA hD hDC⟩

/-- **Lower-triangular `2 × 2` block group inverse formula**: when `A` and `D` are group
invertible and `drazinSpectralIdempotent D * C = 0`, gives the explicit formula for
`drazinInverse (block2 A 0 C D)`. -/
theorem drazinInverse_block2_lower {A C D : R}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hDC : drazinSpectralIdempotent D * C = 0) :
    drazinInverse (block2 A 0 C D) =
      block2 (drazinInverse A) 0
        (-(drazinInverse D * C * drazinInverse A) +
          drazinInverse D ^ 2 * C * drazinSpectralIdempotent A)
        (drazinInverse D) :=
  (isDrazinInverseOf_one_block2_lower hA hD hDC).eq_drazinInverse.symm

end Block2DiagAndLower

section FromBlocksDiagAndLower

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Ring R]

private lemma isDrazinInverseOf_fromBlocks_diag {A : Matrix m m R} {D : Matrix n n R}
    {X : Matrix m m R} {Y : Matrix n n R} {k l : ℕ}
    (hA : _root_.IsDrazinInverseOf A X k) (hD : _root_.IsDrazinInverseOf D Y l) :
    _root_.IsDrazinInverseOf (fromBlocks A 0 0 D) (fromBlocks X 0 0 Y) (max k l) := by
  have hA' := hA.mono (le_max_left k l)
  have hD' := hD.mono (le_max_right k l)
  refine isDrazinInverseOf_iff.mpr ⟨?_, by simp [fromBlocks_multiply, hA.2.1, hD.2.1],
    by simp [fromBlocks_diagonal_pow, fromBlocks_multiply, hA'.2.2, hD'.2.2]⟩
  rw [Commute, SemiconjBy, fromBlocks_multiply, fromBlocks_multiply]; simp [hA.1.eq, hD.1.eq]

/-- A block-diagonal matrix `fromBlocks A 0 0 D` is Drazin invertible iff `A` and `D` are. -/
theorem isDrazinInvertible_fromBlocks_diag_iff {A : Matrix m m R} {D : Matrix n n R} :
    _root_.IsDrazinInvertible (fromBlocks A 0 0 D) ↔
      _root_.IsDrazinInvertible A ∧ _root_.IsDrazinInvertible D := by
  refine ⟨fun ⟨X, k, hX⟩ ↦ ?_, fun ⟨⟨X, k, hX⟩, ⟨Y, l, hY⟩⟩ ↦
    ⟨fromBlocks X 0 0 Y, max k l, isDrazinInverseOf_fromBlocks_diag hX hY⟩⟩
  have hcommE : Commute (fromBlocks A 0 0 D) (fromBlocks (1 : Matrix m m R) 0 0 0) := by
    rw [Commute, SemiconjBy, fromBlocks_multiply, fromBlocks_multiply]; simp
  have hXeq : X = fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂ := by
    have hE := (hX.commute_of_commute hcommE).eq
    conv_lhs at hE => rw [← fromBlocks_toBlocks X]
    conv_rhs at hE => rw [← fromBlocks_toBlocks X]
    simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, add_zero, fromBlocks_inj] at hE
    conv_lhs => rw [← fromBlocks_toBlocks X]
    exact fromBlocks_inj.mpr ⟨rfl, hE.2.1.symm, hE.2.2.1, rfl⟩
  rw [hXeq, isDrazinInverseOf_iff] at hX
  obtain ⟨hc, hmul, hpow⟩ := hX
  rw [Commute, SemiconjBy] at hc
  simp only [fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
    fromBlocks_inj] at hc hmul
  simp only [fromBlocks_diagonal_pow, fromBlocks_multiply, Matrix.mul_zero, add_zero,
    Matrix.zero_mul, zero_add, fromBlocks_inj] at hpow
  exact ⟨⟨X.toBlocks₁₁, k, hc.1, hmul.1, hpow.1⟩,
    ⟨X.toBlocks₂₂, k, hc.2.2.2, hmul.2.2.2, hpow.2.2.2⟩⟩

/-- Drazin inverse of a block-diagonal matrix `fromBlocks A 0 0 D` when both `A` and `D` are
Drazin invertible. -/
theorem drazinInverse_fromBlocks_diag {A : Matrix m m R} {D : Matrix n n R}
    (hA : _root_.IsDrazinInvertible A) (hD : _root_.IsDrazinInvertible D) :
    drazinInverse (fromBlocks A 0 0 D) = fromBlocks (drazinInverse A) 0 0 (drazinInverse D) :=
  (isDrazinInverseOf_fromBlocks_diag hA.isDrazinInverseOf_drazinInverse
    hD.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm

private lemma isGroupInvertible_fromBlocks_diag {A : Matrix m m R} {D : Matrix n n R}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D) :
    _root_.IsGroupInvertible (fromBlocks A 0 0 D) :=
  ⟨fromBlocks (drazinInverse A) 0 0 (drazinInverse D), by
    simpa only [max_self] using isDrazinInverseOf_fromBlocks_diag
      (isDrazinInverseOf_one_drazinInverse hA) (isDrazinInverseOf_one_drazinInverse hD)⟩

private lemma isDrazinInverseOf_one_fromBlocks_lower
    {A : Matrix m m R} {C : Matrix n m R} {D : Matrix n n R}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hDC : drazinSpectralIdempotent D * C = 0) :
    _root_.IsDrazinInverseOf (fromBlocks A 0 C D)
      (fromBlocks (drazinInverse A) 0
        (-(drazinInverse D * C * drazinInverse A) +
          drazinInverse D ^ 2 * C * drazinSpectralIdempotent A)
        (drazinInverse D)) 1 := by
  have ha := isDrazinInverseOf_one_drazinInverse hA
  have hd := isDrazinInverseOf_one_drazinInverse hD
  have hAAdA : A * drazinInverse A * A = A := by simpa only [pow_one] using ha.pow_mul_self
  have hDDdD : D * drazinInverse D * D = D := by simpa only [pow_one] using hd.pow_mul_self
  have hApA : drazinSpectralIdempotent A * A = 0 := by
    rw [drazinSpectralIdempotent_def, Matrix.sub_mul, Matrix.one_mul, hAAdA, sub_self]
  have hDDdC : D * drazinInverse D * C = C := by
    rw [drazinSpectralIdempotent_def, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hDC
    exact hDC.symm
  have hDDd2 : D * drazinInverse D ^ 2 = drazinInverse D := by
    rw [sq, ← Matrix.mul_assoc, hd.commute.eq, hd.mul_self]
  let E : Matrix n m R := -(drazinInverse D * C * drazinInverse A) +
    drazinInverse D ^ 2 * C * drazinSpectralIdempotent A
  have h1 : C * drazinInverse A + D * E = drazinInverse D * C * drazinSpectralIdempotent A := by
    have hDE : D * E = -(C * drazinInverse A) +
        drazinInverse D * C * drazinSpectralIdempotent A := by
      dsimp only [E]
      rw [Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc D (drazinInverse D * C),
        ← Matrix.mul_assoc D (drazinInverse D) C, hDDdC,
        ← Matrix.mul_assoc D (drazinInverse D ^ 2 * C) (drazinSpectralIdempotent A),
        ← Matrix.mul_assoc D (drazinInverse D ^ 2) C, hDDd2]
    rw [hDE, add_neg_cancel_left]
  have h2 : E * A + drazinInverse D * C = drazinInverse D * C * drazinSpectralIdempotent A := by
    have hEA : E * A = -(drazinInverse D * C * (drazinInverse A * A)) := by
      dsimp only [E]
      rw [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc (drazinInverse D * C),
        Matrix.mul_assoc (drazinInverse D ^ 2 * C), hApA, Matrix.mul_zero, add_zero]
    rw [hEA, ← ha.commute.eq, drazinSpectralIdempotent_def, Matrix.mul_sub, Matrix.mul_one,
      neg_add_eq_sub, Matrix.mul_assoc (drazinInverse D) C (A * drazinInverse A)]
  have h3 : drazinInverse D * C * drazinSpectralIdempotent A * A + D * drazinInverse D * C = C := by
    rw [Matrix.mul_assoc (drazinInverse D * C), hApA, Matrix.mul_zero, zero_add, hDDdC]
  have h4 : E * (A * drazinInverse A) +
      drazinInverse D * (drazinInverse D * C * drazinSpectralIdempotent A) = E := by
    have hEAAd : E * (A * drazinInverse A) = -(drazinInverse D * C * drazinInverse A) := by
      dsimp only [E]
      rw [Matrix.add_mul, Matrix.neg_mul,
        Matrix.mul_assoc (drazinInverse D * C) (drazinInverse A) (A * drazinInverse A),
        ← Matrix.mul_assoc (drazinInverse A) A (drazinInverse A), ha.mul_self,
        Matrix.mul_assoc (drazinInverse D ^ 2 * C) (drazinSpectralIdempotent A)
          (A * drazinInverse A),
        ← Matrix.mul_assoc (drazinSpectralIdempotent A) A (drazinInverse A), hApA,
        Matrix.zero_mul, Matrix.mul_zero, add_zero]
    rw [hEAAd,
      ← Matrix.mul_assoc (drazinInverse D) (drazinInverse D * C) (drazinSpectralIdempotent A),
      ← Matrix.mul_assoc (drazinInverse D) (drazinInverse D) C, ← sq]
  rw [isDrazinInverseOf_iff, pow_one, Commute, SemiconjBy]
  refine ⟨?_, ?_, ?_⟩
  · simp only [fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add, Matrix.zero_mul,
      fromBlocks_inj]
    exact ⟨ha.commute.eq, trivial, h1.trans h2.symm, hd.commute.eq⟩
  · rw [Matrix.mul_assoc, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.zero_mul]
    rw [h1, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.zero_mul, fromBlocks_inj]
    exact ⟨by rw [← Matrix.mul_assoc]; exact ha.mul_self, trivial, h4,
      by rw [← Matrix.mul_assoc]; exact hd.mul_self⟩
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.zero_mul]
    rw [h1, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.zero_mul, fromBlocks_inj]
    exact ⟨hAAdA, trivial, h3, hDDdD⟩

/-- **Lower-triangular rectangular block group invertibility**: if `A` and `D` are group
invertible and `drazinSpectralIdempotent D * C = 0`, then `fromBlocks A 0 C D` is group
invertible. -/
theorem isGroupInvertible_fromBlocks_lower
    {A : Matrix m m R} {C : Matrix n m R} {D : Matrix n n R}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hDC : drazinSpectralIdempotent D * C = 0) :
    _root_.IsGroupInvertible (fromBlocks A 0 C D) :=
  ⟨_, isDrazinInverseOf_one_fromBlocks_lower hA hD hDC⟩

/-- **Lower-triangular rectangular block group inverse formula**: when `A` and `D` are group
invertible and `drazinSpectralIdempotent D * C = 0`, gives the explicit formula for
`drazinInverse (fromBlocks A 0 C D)`. -/
theorem drazinInverse_fromBlocks_lower
    {A : Matrix m m R} {C : Matrix n m R} {D : Matrix n n R}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hDC : drazinSpectralIdempotent D * C = 0) :
    drazinInverse (fromBlocks A 0 C D) =
      fromBlocks (drazinInverse A) 0
        (-(drazinInverse D * C * drazinInverse A) +
          drazinInverse D ^ 2 * C * drazinSpectralIdempotent A)
        (drazinInverse D) :=
  (isDrazinInverseOf_one_fromBlocks_lower hA hD hDC).eq_drazinInverse.symm

end FromBlocksDiagAndLower

end BlockDiagAndLower

/-! ### 3. Anti-diagonal block Drazin and group inverses -/

section AntiDiag

section Block2AntiDiag

variable {R : Type*} [Ring R]

private lemma pow_mul_swap_ring (B C : R) (k : ℕ) : (C * B) ^ k * C = C * (B * C) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ', mul_assoc, ih]

private lemma block2_antiDiag_pow_odd (B C : R) (k : ℕ) :
    block2 (0 : R) B C 0 ^ (2 * k + 1) = block2 0 ((B * C) ^ k * B) ((C * B) ^ k * C) 0 := by
  have hsq : block2 (0 : R) B C 0 ^ 2 = block2 (B * C) 0 0 (C * B) := by
    rw [sq, block2_mul]; simp
  rw [pow_add, pow_mul, hsq, block2_diag_pow, pow_one, block2_mul]; simp

private lemma isDrazinInverseOf_block2_antiDiag_aux (B C : R) :
    let Q := block2 (0 : R) B C 0
    let W := block2 (0 : R) (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) 0
    Commute Q W ∧ W * Q * W = W ∧
      Q * W = block2 (B * C * drazinInverse (B * C)) 0 0 (C * B * drazinInverse (C * B)) := by
  intro Q W
  have hBY := PaperLib.mul_drazinInverse_mul_swap B C
  have hYC := PaperLib.drazinInverse_mul_swap_mul B C
  have hQW : Q * W =
      block2 (B * C * drazinInverse (B * C)) 0 0 (C * B * drazinInverse (C * B)) := by
    dsimp only [Q, W]; rw [block2_mul]; simp [mul_assoc]
  have hWQ : W * Q =
      block2 (B * C * drazinInverse (B * C)) 0 0 (C * B * drazinInverse (C * B)) := by
    dsimp only [Q, W]; rw [block2_mul]
    simp only [mul_zero, zero_mul, add_zero, zero_add, block2_eq_iff]
    exact ⟨by rw [mul_assoc B, hYC, ← mul_assoc], trivial, trivial,
      by rw [mul_assoc C, ← hBY, ← mul_assoc]⟩
  have hWQW : W * Q * W = W := by
    rw [hWQ]; dsimp only [W]; rw [block2_mul]
    simp only [mul_zero, zero_mul, add_zero, zero_add, block2_eq_iff]
    refine ⟨trivial, ?_, ?_, trivial⟩
    · rw [hBY, ← mul_assoc (B * C * drazinInverse (B * C)), (commute_drazinInverse (B * C)).eq,
        drazinInverse_mul_self]
    · rw [← hYC, ← mul_assoc (C * B * drazinInverse (C * B)), (commute_drazinInverse (C * B)).eq,
        drazinInverse_mul_self]
  exact ⟨hQW.trans hWQ.symm, hWQW, hQW⟩

private lemma isDrazinInverseOf_block2_antiDiag {B C : R}
    (hBC : _root_.IsDrazinInvertible (B * C)) :
    _root_.IsDrazinInverseOf (block2 (0 : R) B C 0)
      (block2 0 (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) 0)
      (2 * drazinIndex (B * C) + 1) := by
  obtain ⟨hcomm, hWQW, hQW⟩ := isDrazinInverseOf_block2_antiDiag_aux B C
  have hd := hBC.isDrazinInverseOf_drazinInverse
  refine isDrazinInverseOf_iff.mpr ⟨hcomm, hWQW, ?_⟩
  rw [mul_assoc, ← hcomm.eq, hQW, block2_antiDiag_pow_odd, block2_mul]
  simp only [mul_zero, zero_mul, add_zero, zero_add, block2_eq_iff]
  refine ⟨trivial, ?_, ?_, trivial⟩
  · rw [mul_assoc ((B * C) ^ drazinIndex (B * C)) B,
      ← mul_assoc B (C * B) (drazinInverse (C * B)), ← mul_assoc B C B,
      mul_assoc (B * C) B (drazinInverse (C * B)), PaperLib.mul_drazinInverse_mul_swap,
      ← mul_assoc (B * C) (drazinInverse (B * C)) B,
      ← mul_assoc ((B * C) ^ drazinIndex (B * C)) (B * C * drazinInverse (B * C)) B,
      ← mul_assoc ((B * C) ^ drazinIndex (B * C)) (B * C) (drazinInverse (B * C)),
      mul_assoc ((B * C) ^ drazinIndex (B * C)) (B * C), (commute_drazinInverse (B * C)).eq,
      ← mul_assoc ((B * C) ^ drazinIndex (B * C)), hd.pow_mul_self]
  · rw [pow_mul_swap_ring,
      mul_assoc C ((B * C) ^ drazinIndex (B * C)) (B * C * drazinInverse (B * C)),
      (commute_drazinInverse (B * C)).eq, ← mul_assoc ((B * C) ^ drazinIndex (B * C)),
      hd.pow_mul_self]

/-- An anti-diagonal `2 × 2` matrix `block2 0 B C 0` is Drazin invertible iff `B * C` is. -/
theorem isDrazinInvertible_block2_antiDiag_iff {B C : R} :
    _root_.IsDrazinInvertible (block2 (0 : R) B C 0) ↔ _root_.IsDrazinInvertible (B * C) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨_, _, isDrazinInverseOf_block2_antiDiag h⟩⟩
  have h2 : _root_.IsDrazinInvertible (block2 (0 : R) B C 0 ^ 2) := h.pow 2
  rw [sq, block2_mul] at h2
  simp only [mul_zero, zero_mul, add_zero, zero_add] at h2
  exact (isDrazinInvertible_block2_diag_iff.mp h2).1

/-- Unconditional Drazin inverse formula for an anti-diagonal `2 × 2` matrix `block2 0 B C 0`. -/
theorem drazinInverse_block2_antiDiag (B C : R) :
    drazinInverse (block2 (0 : R) B C 0) =
      block2 0 (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) 0 := by
  by_cases hBC : _root_.IsDrazinInvertible (B * C)
  · exact (isDrazinInverseOf_block2_antiDiag hBC).eq_drazinInverse.symm
  · have hQ : ¬ _root_.IsDrazinInvertible (block2 (0 : R) B C 0) :=
      mt isDrazinInvertible_block2_antiDiag_iff.mp hBC
    have hCB : ¬ _root_.IsDrazinInvertible (C * B) :=
      mt PaperLib.isDrazinInvertible_mul_comm.mpr hBC
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible hQ,
      drazinInverse_eq_zero_of_not_isDrazinInvertible hBC,
      drazinInverse_eq_zero_of_not_isDrazinInvertible hCB, mul_zero, mul_zero, block2_zero]

private lemma isDrazinInverseOf_one_block2_antiDiag {B C : R}
    (hB : B * drazinSpectralIdempotent (C * B) = 0)
    (hC : C * drazinSpectralIdempotent (B * C) = 0) :
    _root_.IsDrazinInverseOf (block2 (0 : R) B C 0)
      (block2 0 (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) 0) 1 := by
  obtain ⟨hcomm, hWQW, hQW⟩ := isDrazinInverseOf_block2_antiDiag_aux B C
  rw [drazinSpectralIdempotent_def, mul_sub, mul_one, sub_eq_zero] at hB hC
  refine isDrazinInverseOf_iff.mpr ⟨hcomm, hWQW, ?_⟩
  rw [pow_one, mul_assoc, ← hcomm.eq, hQW, block2_mul]
  simp only [mul_zero, zero_mul, add_zero, zero_add, block2_eq_iff]
  exact ⟨trivial, hB.symm, hC.symm, trivial⟩

/-- Exact spectral-idempotent characterization of group invertibility of `block2 0 B C 0`
(right-spectral-idempotent form). -/
theorem isGroupInvertible_block2_antiDiag_iff {B C : R} :
    _root_.IsGroupInvertible (block2 (0 : R) B C 0) ↔
      B * drazinSpectralIdempotent (C * B) = 0 ∧ C * drazinSpectralIdempotent (B * C) = 0 := by
  refine ⟨fun hQ ↦ ?_, fun ⟨hB, hC⟩ ↦ ⟨_, isDrazinInverseOf_one_block2_antiDiag hB hC⟩⟩
  have hQ1 := (isDrazinInverseOf_one_drazinInverse hQ).pow_mul_self
  rw [pow_one, drazinInverse_block2_antiDiag] at hQ1
  obtain ⟨hcomm, _, hQW⟩ := isDrazinInverseOf_block2_antiDiag_aux B C
  rw [mul_assoc, ← hcomm.eq, hQW, block2_mul] at hQ1
  simp only [mul_zero, zero_mul, add_zero, zero_add, block2_eq_iff] at hQ1
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, mul_sub, mul_sub, mul_one,
    mul_one, sub_eq_zero, sub_eq_zero]
  exact ⟨hQ1.2.1.symm, hQ1.2.2.1.symm⟩

/-- Exact spectral-idempotent characterization of group invertibility of `block2 0 B C 0`
(left-spectral-idempotent form). -/
theorem isGroupInvertible_block2_antiDiag_iff' {B C : R} :
    _root_.IsGroupInvertible (block2 (0 : R) B C 0) ↔
      drazinSpectralIdempotent (B * C) * B = 0 ∧ drazinSpectralIdempotent (C * B) * C = 0 := by
  rw [isGroupInvertible_block2_antiDiag_iff, ← PaperLib.mul_drazinSpectralIdempotent_mul_swap B C,
    ← PaperLib.mul_drazinSpectralIdempotent_mul_swap C B]

/-- Sufficiency form of `Matrix.isGroupInvertible_block2_antiDiag_iff`. -/
theorem isGroupInvertible_block2_antiDiag {B C : R}
    (hB : B * drazinSpectralIdempotent (C * B) = 0)
    (hC : C * drazinSpectralIdempotent (B * C) = 0) :
    _root_.IsGroupInvertible (block2 (0 : R) B C 0) :=
  isGroupInvertible_block2_antiDiag_iff.mpr ⟨hB, hC⟩

end Block2AntiDiag

section FromBlocksAntiDiag

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Ring R]

private lemma pow_mul_swap_rect (B : Matrix m n R) (C : Matrix n m R) (k : ℕ) :
    (C * B) ^ k * C = C * (B * C) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ', Matrix.mul_assoc, ih]

private lemma fromBlocks_antiDiag_pow_odd (B : Matrix m n R) (C : Matrix n m R) (k : ℕ) :
    fromBlocks (0 : Matrix m m R) B C (0 : Matrix n n R) ^ (2 * k + 1) =
      fromBlocks 0 ((B * C) ^ k * B) ((C * B) ^ k * C) 0 := by
  have hsq : fromBlocks (0 : Matrix m m R) B C (0 : Matrix n n R) ^ 2 =
      fromBlocks (B * C) 0 0 (C * B) := by
    rw [sq, fromBlocks_multiply]; simp
  rw [pow_add, pow_mul, hsq, fromBlocks_diagonal_pow, pow_one, fromBlocks_multiply]; simp

private lemma isDrazinInverseOf_fromBlocks_antiDiag_aux (B : Matrix m n R) (C : Matrix n m R) :
    let Q := fromBlocks (0 : Matrix m m R) B C (0 : Matrix n n R)
    let W := fromBlocks (0 : Matrix m m R)
      (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) (0 : Matrix n n R)
    Commute Q W ∧ W * Q * W = W ∧
      Q * W = fromBlocks (B * C * drazinInverse (B * C)) 0 0 (C * B * drazinInverse (C * B)) := by
  intro Q W
  have hBY := mul_drazinInverse_mul_swap B C
  have hYC := drazinInverse_mul_swap_mul B C
  have hQW : Q * W =
      fromBlocks (B * C * drazinInverse (B * C)) 0 0 (C * B * drazinInverse (C * B)) := by
    dsimp only [Q, W]; rw [fromBlocks_multiply]; simp [Matrix.mul_assoc]
  have hWQ : W * Q =
      fromBlocks (B * C * drazinInverse (B * C)) 0 0 (C * B * drazinInverse (C * B)) := by
    dsimp only [Q, W]; rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_inj]
    exact ⟨by rw [Matrix.mul_assoc B, hYC, ← Matrix.mul_assoc], trivial, trivial,
      by rw [Matrix.mul_assoc C, ← hBY, ← Matrix.mul_assoc]⟩
  have hWQW : W * Q * W = W := by
    rw [hWQ]; dsimp only [W]; rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_inj]
    refine ⟨trivial, ?_, ?_, trivial⟩
    · rw [hBY, ← Matrix.mul_assoc (B * C * drazinInverse (B * C)),
        (commute_drazinInverse (B * C)).eq, drazinInverse_mul_self]
    · rw [← hYC, ← Matrix.mul_assoc (C * B * drazinInverse (C * B)),
        (commute_drazinInverse (C * B)).eq, drazinInverse_mul_self]
  exact ⟨hQW.trans hWQ.symm, hWQW, hQW⟩

private lemma isDrazinInverseOf_fromBlocks_antiDiag {B : Matrix m n R} {C : Matrix n m R}
    (hBC : _root_.IsDrazinInvertible (B * C)) :
    _root_.IsDrazinInverseOf (fromBlocks (0 : Matrix m m R) B C (0 : Matrix n n R))
      (fromBlocks 0 (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) 0)
      (2 * drazinIndex (B * C) + 1) := by
  obtain ⟨hcomm, hWQW, hQW⟩ := isDrazinInverseOf_fromBlocks_antiDiag_aux B C
  have hd := hBC.isDrazinInverseOf_drazinInverse
  refine isDrazinInverseOf_iff.mpr ⟨hcomm, hWQW, ?_⟩
  rw [mul_assoc, ← hcomm.eq, hQW, fromBlocks_antiDiag_pow_odd, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_inj]
  refine ⟨trivial, ?_, ?_, trivial⟩
  · rw [Matrix.mul_assoc ((B * C) ^ drazinIndex (B * C)) B,
      ← Matrix.mul_assoc B (C * B) (drazinInverse (C * B)), ← Matrix.mul_assoc B C B,
      Matrix.mul_assoc (B * C) B (drazinInverse (C * B)), mul_drazinInverse_mul_swap,
      ← Matrix.mul_assoc (B * C) (drazinInverse (B * C)) B,
      ← Matrix.mul_assoc ((B * C) ^ drazinIndex (B * C)) (B * C * drazinInverse (B * C)) B,
      ← Matrix.mul_assoc ((B * C) ^ drazinIndex (B * C)) (B * C) (drazinInverse (B * C)),
      Matrix.mul_assoc ((B * C) ^ drazinIndex (B * C)) (B * C), (commute_drazinInverse (B * C)).eq,
      ← Matrix.mul_assoc ((B * C) ^ drazinIndex (B * C)), hd.pow_mul_self]
  · rw [pow_mul_swap_rect,
      Matrix.mul_assoc C ((B * C) ^ drazinIndex (B * C)) (B * C * drazinInverse (B * C)),
      (commute_drazinInverse (B * C)).eq, ← Matrix.mul_assoc ((B * C) ^ drazinIndex (B * C)),
      hd.pow_mul_self]

/-- An anti-diagonal rectangular block matrix `fromBlocks 0 B C 0` is Drazin invertible iff
`B * C` is. -/
theorem isDrazinInvertible_fromBlocks_antiDiag_iff {B : Matrix m n R} {C : Matrix n m R} :
    _root_.IsDrazinInvertible (fromBlocks (0 : Matrix m m R) B C (0 : Matrix n n R)) ↔
      _root_.IsDrazinInvertible (B * C) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨_, _, isDrazinInverseOf_fromBlocks_antiDiag h⟩⟩
  have h2 : _root_.IsDrazinInvertible
      (fromBlocks (0 : Matrix m m R) B C (0 : Matrix n n R) ^ 2) := h.pow 2
  rw [sq, fromBlocks_multiply] at h2
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at h2
  exact (isDrazinInvertible_fromBlocks_diag_iff.mp h2).1

/-- Unconditional Drazin inverse formula for an anti-diagonal rectangular block matrix
`fromBlocks 0 B C 0`. -/
theorem drazinInverse_fromBlocks_antiDiag (B : Matrix m n R) (C : Matrix n m R) :
    drazinInverse (fromBlocks (0 : Matrix m m R) B C (0 : Matrix n n R)) =
      fromBlocks 0 (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) 0 := by
  by_cases hBC : _root_.IsDrazinInvertible (B * C)
  · exact (isDrazinInverseOf_fromBlocks_antiDiag hBC).eq_drazinInverse.symm
  · have hQ : ¬ _root_.IsDrazinInvertible
        (fromBlocks (0 : Matrix m m R) B C (0 : Matrix n n R)) :=
      mt isDrazinInvertible_fromBlocks_antiDiag_iff.mp hBC
    have hCB : ¬ _root_.IsDrazinInvertible (C * B) := mt isDrazinInvertible_mul_comm.mpr hBC
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible hQ,
      drazinInverse_eq_zero_of_not_isDrazinInvertible hBC,
      drazinInverse_eq_zero_of_not_isDrazinInvertible hCB,
      Matrix.mul_zero, Matrix.mul_zero, fromBlocks_zero]

private lemma isDrazinInverseOf_one_fromBlocks_antiDiag {B : Matrix m n R} {C : Matrix n m R}
    (hB : B * drazinSpectralIdempotent (C * B) = 0)
    (hC : C * drazinSpectralIdempotent (B * C) = 0) :
    _root_.IsDrazinInverseOf (fromBlocks (0 : Matrix m m R) B C (0 : Matrix n n R))
      (fromBlocks 0 (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) 0) 1 := by
  obtain ⟨hcomm, hWQW, hQW⟩ := isDrazinInverseOf_fromBlocks_antiDiag_aux B C
  rw [drazinSpectralIdempotent_def, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hB hC
  refine isDrazinInverseOf_iff.mpr ⟨hcomm, hWQW, ?_⟩
  rw [pow_one, mul_assoc, ← hcomm.eq, hQW, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_inj]
  exact ⟨trivial, hB.symm, hC.symm, trivial⟩

/-- Exact spectral-idempotent characterization of group invertibility of `fromBlocks 0 B C 0`
(right-spectral-idempotent form). -/
theorem isGroupInvertible_fromBlocks_antiDiag_iff {B : Matrix m n R} {C : Matrix n m R} :
    _root_.IsGroupInvertible (fromBlocks (0 : Matrix m m R) B C (0 : Matrix n n R)) ↔
      B * drazinSpectralIdempotent (C * B) = 0 ∧ C * drazinSpectralIdempotent (B * C) = 0 := by
  refine ⟨fun hQ ↦ ?_, fun ⟨hB, hC⟩ ↦ ⟨_, isDrazinInverseOf_one_fromBlocks_antiDiag hB hC⟩⟩
  have hQ1 := (isDrazinInverseOf_one_drazinInverse hQ).pow_mul_self
  rw [pow_one, drazinInverse_fromBlocks_antiDiag] at hQ1
  obtain ⟨hcomm, _, hQW⟩ := isDrazinInverseOf_fromBlocks_antiDiag_aux B C
  rw [mul_assoc, ← hcomm.eq, hQW, fromBlocks_multiply] at hQ1
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_inj] at hQ1
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.mul_one, Matrix.mul_one, sub_eq_zero, sub_eq_zero]
  exact ⟨hQ1.2.1.symm, hQ1.2.2.1.symm⟩

/-- Exact spectral-idempotent characterization of group invertibility of `fromBlocks 0 B C 0`
(left-spectral-idempotent form). -/
theorem isGroupInvertible_fromBlocks_antiDiag_iff' {B : Matrix m n R} {C : Matrix n m R} :
    _root_.IsGroupInvertible (fromBlocks (0 : Matrix m m R) B C (0 : Matrix n n R)) ↔
      drazinSpectralIdempotent (B * C) * B = 0 ∧ drazinSpectralIdempotent (C * B) * C = 0 := by
  rw [isGroupInvertible_fromBlocks_antiDiag_iff, ← mul_drazinSpectralIdempotent_mul_swap B C,
    drazinSpectralIdempotent_mul_swap_mul B C]

/-- Sufficiency form of `Matrix.isGroupInvertible_fromBlocks_antiDiag_iff`. -/
theorem isGroupInvertible_fromBlocks_antiDiag {B : Matrix m n R} {C : Matrix n m R}
    (hB : B * drazinSpectralIdempotent (C * B) = 0)
    (hC : C * drazinSpectralIdempotent (B * C) = 0) :
    _root_.IsGroupInvertible (fromBlocks (0 : Matrix m m R) B C (0 : Matrix n n R)) :=
  isGroupInvertible_fromBlocks_antiDiag_iff.mpr ⟨hB, hC⟩

end FromBlocksAntiDiag

end AntiDiag

/-! ### 4. Four dual full `2 × 2` block group-inverse theorems -/

section FullBlockGroup

section Block2Full

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]

private lemma block2_full_of_ortho {A B C D : S}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hB : B * drazinSpectralIdempotent (C * B) = 0)
    (hC : C * drazinSpectralIdempotent (B * C) = 0)
    (hAB : A * B = 0) (hBD : B * D = 0) (hCA : C * A = 0) (hDC : D * C = 0) :
    _root_.IsGroupInvertible (block2 A B C D) ∧
      drazinInverse (block2 A B C D) =
        block2 (drazinInverse A) (B * drazinInverse (C * B)) (C * drazinInverse (B * C))
          (drazinInverse D) := by
  let P := block2 A 0 0 D; let Q := block2 (0 : S) B C 0
  have hP := isGroupInvertible_block2_diag hA hD
  have hQ := isGroupInvertible_block2_antiDiag hB hC
  have hPQ : P * Q = 0 := by dsimp only [P, Q]; simp [hAB, hDC]
  have hQP : Q * P = 0 := by dsimp only [P, Q]; simp [hBD, hCA]
  have hsum : block2 A B C D = P + Q := by dsimp only [P, Q]; simp
  rw [hsum]
  refine ⟨PaperLib.IsGroupInvertible.add_of_mul_eq_zero hP hQ hPQ hQP, ?_⟩
  rw [PaperLib.IsGroupInvertible.drazinInverse_add_of_mul_eq_zero hP hQ hPQ hQP,
    drazinInverse_block2_diag hA.isDrazinInvertible hD.isDrazinInvertible,
    drazinInverse_block2_antiDiag, block2_add]; simp

private lemma eq_zero_of_isUnit_smul_right {A B C D : S} {c : R} (hc : IsUnit c)
    (hBD : B * D = 0) (hC : C * drazinSpectralIdempotent (B * C) = 0)
    (hDC : D * C = c • (C * A)) : C * A = 0 ∧ D * C = 0 := by
  have hcBCA : c • (B * C * A) = 0 := by
    calc c • (B * C * A) = B * (c • (C * A)) := by rw [mul_assoc, Algebra.mul_smul_comm]
      _ = (B * D) * C := by rw [← hDC, mul_assoc]
      _ = 0 := by rw [hBD, zero_mul]
  have hinv_mul : (↑hc.unit⁻¹ : R) * c = 1 :=
    (congrArg ((↑hc.unit⁻¹ : R) * ·) hc.unit_spec.symm).trans (Units.inv_mul hc.unit)
  have hBCA : B * C * A = 0 := by
    have h1 := congrArg ((↑hc.unit⁻¹ : R) • ·) hcBCA
    rwa [smul_zero, smul_smul, hinv_mul, one_smul] at h1
  have hdA := drazinInverse_mul_eq_zero_of_mul_eq_zero hBCA
  have hCA : C * A = 0 := by
    rw [drazinSpectralIdempotent_def, mul_sub, mul_one, sub_eq_zero] at hC
    calc C * A = (C * (B * C * drazinInverse (B * C))) * A := by rw [← hC]
      _ = C * (B * C) * (drazinInverse (B * C) * A) := by simp only [mul_assoc]
      _ = 0 := by rw [hdA, mul_zero]
  exact ⟨hCA, by rw [hDC, hCA, smul_zero]⟩

private lemma eq_zero_of_isUnit_smul_left {A B C D : S} {c : R} (hc : IsUnit c)
    (hCA : C * A = 0) (hB : B * drazinSpectralIdempotent (C * B) = 0)
    (hAB : A * B = c • (B * D)) : B * D = 0 ∧ A * B = 0 := by
  have hcCBD : c • (C * B * D) = 0 := by
    calc c • (C * B * D) = C * (c • (B * D)) := by rw [mul_assoc, Algebra.mul_smul_comm]
      _ = (C * A) * B := by rw [← hAB, mul_assoc]
      _ = 0 := by rw [hCA, zero_mul]
  have hinv_mul : (↑hc.unit⁻¹ : R) * c = 1 :=
    (congrArg ((↑hc.unit⁻¹ : R) * ·) hc.unit_spec.symm).trans (Units.inv_mul hc.unit)
  have hCBD : C * B * D = 0 := by
    have h1 := congrArg ((↑hc.unit⁻¹ : R) • ·) hcCBD
    rwa [smul_zero, smul_smul, hinv_mul, one_smul] at h1
  have hdD := drazinInverse_mul_eq_zero_of_mul_eq_zero hCBD
  have hBD : B * D = 0 := by
    rw [drazinSpectralIdempotent_def, mul_sub, mul_one, sub_eq_zero] at hB
    calc B * D = (B * (C * B * drazinInverse (C * B))) * D := by rw [← hB]
      _ = B * (C * B) * (drazinInverse (C * B) * D) := by simp only [mul_assoc]
      _ = 0 := by rw [hdD, mul_zero]
  exact ⟨hBD, by rw [hAB, hBD, smul_zero]⟩

private lemma block2_case_i {A B C D : S} {c : R} (hc : IsUnit c)
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (_hBC : _root_.IsGroupInvertible (B * C))
    (hAB : A * B = 0) (hBD : B * D = 0) (hB : B * drazinSpectralIdempotent (C * B) = 0)
    (hC : C * drazinSpectralIdempotent (B * C) = 0) (hDC : D * C = c • (C * A)) :
    _root_.IsGroupInvertible (block2 A B C D) ∧
      drazinInverse (block2 A B C D) = block2 (drazinInverse A)
        (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) (drazinInverse D) :=
  let ⟨hCA, hDC0⟩ := eq_zero_of_isUnit_smul_right hc hBD hC hDC
  block2_full_of_ortho hA hD hB hC hAB hBD hCA hDC0

private lemma block2_case_ii {A B C D : S} {c : R} (hc : IsUnit c)
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (_hBC : _root_.IsGroupInvertible (B * C))
    (hCA : C * A = 0) (hDC : D * C = 0) (hB : B * drazinSpectralIdempotent (C * B) = 0)
    (hC : C * drazinSpectralIdempotent (B * C) = 0) (hAB : A * B = c • (B * D)) :
    _root_.IsGroupInvertible (block2 A B C D) ∧
      drazinInverse (block2 A B C D) = block2 (drazinInverse A)
        (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) (drazinInverse D) :=
  let ⟨hBD, hAB0⟩ := eq_zero_of_isUnit_smul_left hc hCA hB hAB
  block2_full_of_ortho hA hD hB hC hAB0 hBD hCA hDC

/-- **Full `2 × 2` block group invertibility, dual (i)**: when `A`, `D`, and `B * C` are group
invertible, `A * B = 0`, `B * D = 0`, `B * p_D(C * B) = 0`, `C * p_D(B * C) = 0`, and
`D * C = c • (C * A)` for a unit `c : R`, `block2 A B C D` is group invertible. -/
theorem isGroupInvertible_block2_of_topRight_zero_mul_spectralIdempotent {A B C D : S} {c : R}
    (hc : IsUnit c) (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hBC : _root_.IsGroupInvertible (B * C)) (hAB : A * B = 0) (hBD : B * D = 0)
    (hB : B * drazinSpectralIdempotent (C * B) = 0)
    (hC : C * drazinSpectralIdempotent (B * C) = 0) (hDC : D * C = c • (C * A)) :
    _root_.IsGroupInvertible (block2 A B C D) :=
  (block2_case_i hc hA hD hBC hAB hBD hB hC hDC).1

/-- **Full `2 × 2` block group inverse formula, dual (i)**. -/
theorem drazinInverse_block2_of_topRight_zero_mul_spectralIdempotent {A B C D : S} {c : R}
    (hc : IsUnit c) (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hBC : _root_.IsGroupInvertible (B * C)) (hAB : A * B = 0) (hBD : B * D = 0)
    (hB : B * drazinSpectralIdempotent (C * B) = 0)
    (hC : C * drazinSpectralIdempotent (B * C) = 0) (hDC : D * C = c • (C * A)) :
    drazinInverse (block2 A B C D) = block2 (drazinInverse A)
      (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) (drazinInverse D) :=
  (block2_case_i hc hA hD hBC hAB hBD hB hC hDC).2

/-- **Full `2 × 2` block group invertibility, dual (ii)**: when `A`, `D`, and `B * C` are group
invertible, `C * A = 0`, `D * C = 0`, `B * p_D(C * B) = 0`, `C * p_D(B * C) = 0`, and
`A * B = c • (B * D)` for a unit `c : R`, `block2 A B C D` is group invertible. -/
theorem isGroupInvertible_block2_of_botLeft_zero_mul_spectralIdempotent {A B C D : S} {c : R}
    (hc : IsUnit c) (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hBC : _root_.IsGroupInvertible (B * C)) (hCA : C * A = 0) (hDC : D * C = 0)
    (hB : B * drazinSpectralIdempotent (C * B) = 0)
    (hC : C * drazinSpectralIdempotent (B * C) = 0) (hAB : A * B = c • (B * D)) :
    _root_.IsGroupInvertible (block2 A B C D) :=
  (block2_case_ii hc hA hD hBC hCA hDC hB hC hAB).1

/-- **Full `2 × 2` block group inverse formula, dual (ii)**. -/
theorem drazinInverse_block2_of_botLeft_zero_mul_spectralIdempotent {A B C D : S} {c : R}
    (hc : IsUnit c) (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hBC : _root_.IsGroupInvertible (B * C)) (hCA : C * A = 0) (hDC : D * C = 0)
    (hB : B * drazinSpectralIdempotent (C * B) = 0)
    (hC : C * drazinSpectralIdempotent (B * C) = 0) (hAB : A * B = c • (B * D)) :
    drazinInverse (block2 A B C D) = block2 (drazinInverse A)
      (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) (drazinInverse D) :=
  (block2_case_ii hc hA hD hBC hCA hDC hB hC hAB).2

/-- **Full `2 × 2` block group invertibility, dual (iii)**: when `A`, `D`, and `B * C` are group
invertible, `C * A = 0`, `D * C = 0`, `p_D(C * B) * C = 0`, `p_D(B * C) * B = 0`, and
`A * B = c • (B * D)` for a unit `c : R`, `block2 A B C D` is group invertible. -/
theorem isGroupInvertible_block2_of_botLeft_zero_spectralIdempotent_mul {A B C D : S} {c : R}
    (hc : IsUnit c) (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hBC : _root_.IsGroupInvertible (B * C)) (hCA : C * A = 0) (hDC : D * C = 0)
    (hC : drazinSpectralIdempotent (C * B) * C = 0)
    (hB : drazinSpectralIdempotent (B * C) * B = 0) (hAB : A * B = c • (B * D)) :
    _root_.IsGroupInvertible (block2 A B C D) :=
  (block2_case_ii hc hA hD hBC hCA hDC
    ((PaperLib.mul_drazinSpectralIdempotent_mul_swap B C).trans hB)
    ((PaperLib.mul_drazinSpectralIdempotent_mul_swap C B).trans hC) hAB).1

/-- **Full `2 × 2` block group inverse formula, dual (iii)**. -/
theorem drazinInverse_block2_of_botLeft_zero_spectralIdempotent_mul {A B C D : S} {c : R}
    (hc : IsUnit c) (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hBC : _root_.IsGroupInvertible (B * C)) (hCA : C * A = 0) (hDC : D * C = 0)
    (hC : drazinSpectralIdempotent (C * B) * C = 0)
    (hB : drazinSpectralIdempotent (B * C) * B = 0) (hAB : A * B = c • (B * D)) :
    drazinInverse (block2 A B C D) = block2 (drazinInverse A)
      (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) (drazinInverse D) :=
  (block2_case_ii hc hA hD hBC hCA hDC
    ((PaperLib.mul_drazinSpectralIdempotent_mul_swap B C).trans hB)
    ((PaperLib.mul_drazinSpectralIdempotent_mul_swap C B).trans hC) hAB).2

/-- **Full `2 × 2` block group invertibility, dual (iv)**: when `A`, `D`, and `B * C` are group
invertible, `A * B = 0`, `B * D = 0`, `p_D(B * C) * B = 0`, `p_D(C * B) * C = 0`, and
`D * C = c • (C * A)` for a unit `c : R`, `block2 A B C D` is group invertible. -/
theorem isGroupInvertible_block2_of_topRight_zero_spectralIdempotent_mul {A B C D : S} {c : R}
    (hc : IsUnit c) (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hBC : _root_.IsGroupInvertible (B * C)) (hAB : A * B = 0) (hBD : B * D = 0)
    (hB : drazinSpectralIdempotent (B * C) * B = 0)
    (hC : drazinSpectralIdempotent (C * B) * C = 0) (hDC : D * C = c • (C * A)) :
    _root_.IsGroupInvertible (block2 A B C D) :=
  (block2_case_i hc hA hD hBC hAB hBD
    ((PaperLib.mul_drazinSpectralIdempotent_mul_swap B C).trans hB)
    ((PaperLib.mul_drazinSpectralIdempotent_mul_swap C B).trans hC) hDC).1

/-- **Full `2 × 2` block group inverse formula, dual (iv)**. -/
theorem drazinInverse_block2_of_topRight_zero_spectralIdempotent_mul {A B C D : S} {c : R}
    (hc : IsUnit c) (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hBC : _root_.IsGroupInvertible (B * C)) (hAB : A * B = 0) (hBD : B * D = 0)
    (hB : drazinSpectralIdempotent (B * C) * B = 0)
    (hC : drazinSpectralIdempotent (C * B) * C = 0) (hDC : D * C = c • (C * A)) :
    drazinInverse (block2 A B C D) = block2 (drazinInverse A)
      (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) (drazinInverse D) :=
  (block2_case_i hc hA hD hBC hAB hBD
    ((PaperLib.mul_drazinSpectralIdempotent_mul_swap B C).trans hB)
    ((PaperLib.mul_drazinSpectralIdempotent_mul_swap C B).trans hC) hDC).2

end Block2Full

section FromBlocksFull

variable {K m n : Type*} [Field K] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma fromBlocks_full_of_ortho
    {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hB : B * drazinSpectralIdempotent (C * B) = 0)
    (hC : C * drazinSpectralIdempotent (B * C) = 0)
    (hAB : A * B = 0) (hBD : B * D = 0) (hCA : C * A = 0) (hDC : D * C = 0) :
    _root_.IsGroupInvertible (fromBlocks A B C D) ∧
      drazinInverse (fromBlocks A B C D) = fromBlocks (drazinInverse A)
        (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) (drazinInverse D) := by
  let P := fromBlocks A 0 0 D; let Q := fromBlocks (0 : Matrix m m K) B C (0 : Matrix n n K)
  have hP := isGroupInvertible_fromBlocks_diag hA hD
  have hQ := isGroupInvertible_fromBlocks_antiDiag hB hC
  have hPQ : P * Q = 0 := by dsimp only [P, Q]; rw [fromBlocks_multiply]; simp [hAB, hDC]
  have hQP : Q * P = 0 := by dsimp only [P, Q]; rw [fromBlocks_multiply]; simp [hBD, hCA]
  have hsum : fromBlocks A B C D = P + Q := by dsimp only [P, Q]; rw [fromBlocks_add]; simp
  rw [hsum]
  refine ⟨PaperLib.IsGroupInvertible.add_of_mul_eq_zero hP hQ hPQ hQP, ?_⟩
  rw [PaperLib.IsGroupInvertible.drazinInverse_add_of_mul_eq_zero hP hQ hPQ hQP,
    drazinInverse_fromBlocks_diag hA.isDrazinInvertible hD.isDrazinInvertible,
    drazinInverse_fromBlocks_antiDiag, fromBlocks_add]
  simp

omit [DecidableEq n] in
private lemma rect_eq_zero_of_smul_right
    {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K}
    {c : K} (hc : c ≠ 0) (hBD : B * D = 0)
    (hC : C * drazinSpectralIdempotent (B * C) = 0) (hDC : D * C = c • (C * A)) :
    C * A = 0 ∧ D * C = 0 := by
  have hcBCA : c • (B * C * A) = 0 := by
    calc c • (B * C * A) = B * (c • (C * A)) := by rw [Matrix.mul_assoc, Matrix.mul_smul]
      _ = (B * D) * C := by rw [← hDC, Matrix.mul_assoc]
      _ = 0 := by rw [hBD, Matrix.zero_mul]
  have hdA := drazinInverse_mul_eq_zero_of_mul_eq_zero ((smul_eq_zero.mp hcBCA).resolve_left hc)
  have hCA : C * A = 0 := by
    rw [drazinSpectralIdempotent_def, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hC
    calc C * A = (C * (B * C * drazinInverse (B * C))) * A := by rw [← hC]
      _ = C * (B * C) * (drazinInverse (B * C) * A) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hdA, Matrix.mul_zero]
  exact ⟨hCA, by rw [hDC, hCA, smul_zero]⟩

omit [DecidableEq m] in
private lemma rect_eq_zero_of_smul_left
    {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K}
    {c : K} (hc : c ≠ 0) (hCA : C * A = 0)
    (hB : B * drazinSpectralIdempotent (C * B) = 0) (hAB : A * B = c • (B * D)) :
    B * D = 0 ∧ A * B = 0 := by
  have hcCBD : c • (C * B * D) = 0 := by
    calc c • (C * B * D) = C * (c • (B * D)) := by rw [Matrix.mul_assoc, Matrix.mul_smul]
      _ = (C * A) * B := by rw [← hAB, Matrix.mul_assoc]
      _ = 0 := by rw [hCA, Matrix.zero_mul]
  have hdD := drazinInverse_mul_eq_zero_of_mul_eq_zero ((smul_eq_zero.mp hcCBD).resolve_left hc)
  have hBD : B * D = 0 := by
    rw [drazinSpectralIdempotent_def, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hB
    calc B * D = (B * (C * B * drazinInverse (C * B))) * D := by rw [← hB]
      _ = B * (C * B) * (drazinInverse (C * B) * D) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hdD, Matrix.mul_zero]
  exact ⟨hBD, by rw [hAB, hBD, smul_zero]⟩

private lemma fromBlocks_case_i
    {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K}
    {c : K} (hc : c ≠ 0) (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hAB : A * B = 0) (hBD : B * D = 0) (hB : B * drazinSpectralIdempotent (C * B) = 0)
    (hC : C * drazinSpectralIdempotent (B * C) = 0) (hDC : D * C = c • (C * A)) :
    _root_.IsGroupInvertible (fromBlocks A B C D) ∧
      drazinInverse (fromBlocks A B C D) = fromBlocks (drazinInverse A)
        (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) (drazinInverse D) :=
  let ⟨hCA, hDC0⟩ := rect_eq_zero_of_smul_right hc hBD hC hDC
  fromBlocks_full_of_ortho hA hD hB hC hAB hBD hCA hDC0

private lemma fromBlocks_case_ii
    {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K}
    {c : K} (hc : c ≠ 0) (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hCA : C * A = 0) (hDC : D * C = 0) (hB : B * drazinSpectralIdempotent (C * B) = 0)
    (hC : C * drazinSpectralIdempotent (B * C) = 0) (hAB : A * B = c • (B * D)) :
    _root_.IsGroupInvertible (fromBlocks A B C D) ∧
      drazinInverse (fromBlocks A B C D) = fromBlocks (drazinInverse A)
        (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) (drazinInverse D) :=
  let ⟨hBD, hAB0⟩ := rect_eq_zero_of_smul_left hc hCA hB hAB
  fromBlocks_full_of_ortho hA hD hB hC hAB0 hBD hCA hDC

/-- **Rectangular block group invertibility over a field, dual (i)**: without assuming
`IsGroupInvertible (B * C)`, when `A` and `D` are group invertible, `A * B = 0`, `B * D = 0`,
`B * p_D(C * B) = 0`, `C * p_D(B * C) = 0`, and `D * C = c • (C * A)` for `c ≠ 0`,
`fromBlocks A B C D` is group invertible. -/
theorem isGroupInvertible_fromBlocks_of_topRight_zero_mul_spectralIdempotent
    {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K}
    {c : K} (hc : c ≠ 0) (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hAB : A * B = 0) (hBD : B * D = 0) (hB : B * drazinSpectralIdempotent (C * B) = 0)
    (hC : C * drazinSpectralIdempotent (B * C) = 0) (hDC : D * C = c • (C * A)) :
    _root_.IsGroupInvertible (fromBlocks A B C D) :=
  (fromBlocks_case_i hc hA hD hAB hBD hB hC hDC).1

/-- **Rectangular block group inverse formula over a field, dual (i)**. -/
theorem drazinInverse_fromBlocks_of_topRight_zero_mul_spectralIdempotent
    {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K}
    {c : K} (hc : c ≠ 0) (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hAB : A * B = 0) (hBD : B * D = 0) (hB : B * drazinSpectralIdempotent (C * B) = 0)
    (hC : C * drazinSpectralIdempotent (B * C) = 0) (hDC : D * C = c • (C * A)) :
    drazinInverse (fromBlocks A B C D) = fromBlocks (drazinInverse A)
      (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) (drazinInverse D) :=
  (fromBlocks_case_i hc hA hD hAB hBD hB hC hDC).2

/-- **Rectangular block group invertibility over a field, dual (ii)**: without assuming
`IsGroupInvertible (B * C)`, when `A` and `D` are group invertible, `C * A = 0`, `D * C = 0`,
`B * p_D(C * B) = 0`, `C * p_D(B * C) = 0`, and `A * B = c • (B * D)` for `c ≠ 0`,
`fromBlocks A B C D` is group invertible. -/
theorem isGroupInvertible_fromBlocks_of_botLeft_zero_mul_spectralIdempotent
    {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K}
    {c : K} (hc : c ≠ 0) (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hCA : C * A = 0) (hDC : D * C = 0) (hB : B * drazinSpectralIdempotent (C * B) = 0)
    (hC : C * drazinSpectralIdempotent (B * C) = 0) (hAB : A * B = c • (B * D)) :
    _root_.IsGroupInvertible (fromBlocks A B C D) :=
  (fromBlocks_case_ii hc hA hD hCA hDC hB hC hAB).1

/-- **Rectangular block group inverse formula over a field, dual (ii)**. -/
theorem drazinInverse_fromBlocks_of_botLeft_zero_mul_spectralIdempotent
    {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K}
    {c : K} (hc : c ≠ 0) (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hCA : C * A = 0) (hDC : D * C = 0) (hB : B * drazinSpectralIdempotent (C * B) = 0)
    (hC : C * drazinSpectralIdempotent (B * C) = 0) (hAB : A * B = c • (B * D)) :
    drazinInverse (fromBlocks A B C D) = fromBlocks (drazinInverse A)
      (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) (drazinInverse D) :=
  (fromBlocks_case_ii hc hA hD hCA hDC hB hC hAB).2

/-- **Rectangular block group invertibility over a field, dual (iii)**: without assuming
`IsGroupInvertible (B * C)`, when `A` and `D` are group invertible, `C * A = 0`, `D * C = 0`,
`p_D(C * B) * C = 0`, `p_D(B * C) * B = 0`, and `A * B = c • (B * D)` for `c ≠ 0`,
`fromBlocks A B C D` is group invertible. -/
theorem isGroupInvertible_fromBlocks_of_botLeft_zero_spectralIdempotent_mul
    {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K}
    {c : K} (hc : c ≠ 0) (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hCA : C * A = 0) (hDC : D * C = 0)
    (hC : drazinSpectralIdempotent (C * B) * C = 0)
    (hB : drazinSpectralIdempotent (B * C) * B = 0) (hAB : A * B = c • (B * D)) :
    _root_.IsGroupInvertible (fromBlocks A B C D) :=
  (fromBlocks_case_ii hc hA hD hCA hDC
    ((mul_drazinSpectralIdempotent_mul_swap B C).trans hB)
    ((drazinSpectralIdempotent_mul_swap_mul B C).symm.trans hC) hAB).1

/-- **Rectangular block group inverse formula over a field, dual (iii)**. -/
theorem drazinInverse_fromBlocks_of_botLeft_zero_spectralIdempotent_mul
    {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K}
    {c : K} (hc : c ≠ 0) (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hCA : C * A = 0) (hDC : D * C = 0)
    (hC : drazinSpectralIdempotent (C * B) * C = 0)
    (hB : drazinSpectralIdempotent (B * C) * B = 0) (hAB : A * B = c • (B * D)) :
    drazinInverse (fromBlocks A B C D) = fromBlocks (drazinInverse A)
      (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) (drazinInverse D) :=
  (fromBlocks_case_ii hc hA hD hCA hDC
    ((mul_drazinSpectralIdempotent_mul_swap B C).trans hB)
    ((drazinSpectralIdempotent_mul_swap_mul B C).symm.trans hC) hAB).2

/-- **Rectangular block group invertibility over a field, dual (iv)**: without assuming
`IsGroupInvertible (B * C)`, when `A` and `D` are group invertible, `A * B = 0`, `B * D = 0`,
`p_D(B * C) * B = 0`, `p_D(C * B) * C = 0`, and `D * C = c • (C * A)` for `c ≠ 0`,
`fromBlocks A B C D` is group invertible. -/
theorem isGroupInvertible_fromBlocks_of_topRight_zero_spectralIdempotent_mul
    {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K}
    {c : K} (hc : c ≠ 0) (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hAB : A * B = 0) (hBD : B * D = 0)
    (hB : drazinSpectralIdempotent (B * C) * B = 0)
    (hC : drazinSpectralIdempotent (C * B) * C = 0) (hDC : D * C = c • (C * A)) :
    _root_.IsGroupInvertible (fromBlocks A B C D) :=
  (fromBlocks_case_i hc hA hD hAB hBD
    ((mul_drazinSpectralIdempotent_mul_swap B C).trans hB)
    ((drazinSpectralIdempotent_mul_swap_mul B C).symm.trans hC) hDC).1

/-- **Rectangular block group inverse formula over a field, dual (iv)**. -/
theorem drazinInverse_fromBlocks_of_topRight_zero_spectralIdempotent_mul
    {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K}
    {c : K} (hc : c ≠ 0) (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hAB : A * B = 0) (hBD : B * D = 0)
    (hB : drazinSpectralIdempotent (B * C) * B = 0)
    (hC : drazinSpectralIdempotent (C * B) * C = 0) (hDC : D * C = c • (C * A)) :
    drazinInverse (fromBlocks A B C D) = fromBlocks (drazinInverse A)
      (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) (drazinInverse D) :=
  (fromBlocks_case_i hc hA hD hAB hBD
    ((mul_drazinSpectralIdempotent_mul_swap B C).trans hB)
    ((drazinSpectralIdempotent_mul_swap_mul B C).symm.trans hC) hDC).2

end FromBlocksFull

end FullBlockGroup

/-! ### 5. Concrete non-degenerate `4 × 4` complex witnesses -/

section ConcreteWitnesses

/-- Nonzero singular `2 × 2` complex block `A = block2 2 2 0 0`. -/
@[expose] def witnessBlockA : Matrix (Fin 2) (Fin 2) ℂ := block2 2 2 0 0

/-- Definitional unfolding of `Matrix.witnessBlockA`. -/
theorem witnessBlockA_def : witnessBlockA = block2 (2 : ℂ) 2 0 0 := rfl

@[simp, grind =] theorem witnessBlockA_apply (i j : Fin 2) :
    witnessBlockA i j = block2 (2 : ℂ) 2 0 0 i j := rfl

/-- Nonzero singular `2 × 2` complex block `B = block2 2 0 (-2) 0`. -/
@[expose] def witnessBlockB : Matrix (Fin 2) (Fin 2) ℂ := block2 2 0 (-2) 0

/-- Definitional unfolding of `Matrix.witnessBlockB`. -/
theorem witnessBlockB_def : witnessBlockB = block2 (2 : ℂ) 0 (-2) 0 := rfl

@[simp, grind =] theorem witnessBlockB_apply (i j : Fin 2) :
    witnessBlockB i j = block2 (2 : ℂ) 0 (-2) 0 i j := rfl

/-- Nonzero singular `2 × 2` complex block `C = block2 0 3 0 (-3)`. -/
@[expose] def witnessBlockC : Matrix (Fin 2) (Fin 2) ℂ := block2 0 3 0 (-3)

/-- Definitional unfolding of `Matrix.witnessBlockC`. -/
theorem witnessBlockC_def : witnessBlockC = block2 (0 : ℂ) 3 0 (-3) := rfl

@[simp, grind =] theorem witnessBlockC_apply (i j : Fin 2) :
    witnessBlockC i j = block2 (0 : ℂ) 3 0 (-3) i j := rfl

/-- Nonzero singular `2 × 2` complex block `D = block2 0 0 3 3`. -/
@[expose] def witnessBlockD : Matrix (Fin 2) (Fin 2) ℂ := block2 0 0 3 3

/-- Definitional unfolding of `Matrix.witnessBlockD`. -/
theorem witnessBlockD_def : witnessBlockD = block2 (0 : ℂ) 0 3 3 := rfl

@[simp, grind =] theorem witnessBlockD_apply (i j : Fin 2) :
    witnessBlockD i j = block2 (0 : ℂ) 0 3 3 i j := rfl

/-- All four blocks `witnessBlockA`, `witnessBlockB`, `witnessBlockC`, `witnessBlockD` are
nonzero and singular (`det = 0`, non-unit). -/
theorem witnessBlocks_nonzero_and_singular :
    witnessBlockA ≠ 0 ∧ witnessBlockB ≠ 0 ∧ witnessBlockC ≠ 0 ∧ witnessBlockD ≠ 0 ∧
      ¬ IsUnit witnessBlockA ∧ ¬ IsUnit witnessBlockB ∧
      ¬ IsUnit witnessBlockC ∧ ¬ IsUnit witnessBlockD := by
  have hA0 : witnessBlockA ≠ 0 := by intro h; simpa using congrFun (congrFun h 0) 0
  have hB0 : witnessBlockB ≠ 0 := by intro h; simpa using congrFun (congrFun h 0) 0
  have hC0 : witnessBlockC ≠ 0 := by intro h; simpa using congrFun (congrFun h 0) 1
  have hD0 : witnessBlockD ≠ 0 := by intro h; simpa using congrFun (congrFun h 1) 0
  have hdetA : witnessBlockA.det = 0 := by rw [witnessBlockA_def, det_fin_two]; simp
  have hdetB : witnessBlockB.det = 0 := by rw [witnessBlockB_def, det_fin_two]; simp
  have hdetC : witnessBlockC.det = 0 := by rw [witnessBlockC_def, det_fin_two]; simp
  have hdetD : witnessBlockD.det = 0 := by rw [witnessBlockD_def, det_fin_two]; simp
  exact ⟨hA0, hB0, hC0, hD0,
    fun hu ↦ ((isUnit_iff_isUnit_det _).mp hu).ne_zero hdetA,
    fun hu ↦ ((isUnit_iff_isUnit_det _).mp hu).ne_zero hdetB,
    fun hu ↦ ((isUnit_iff_isUnit_det _).mp hu).ne_zero hdetC,
    fun hu ↦ ((isUnit_iff_isUnit_det _).mp hu).ne_zero hdetD⟩

private lemma isDrazinInverseOf_one_of_block2_eq {M X : Matrix (Fin 2) (Fin 2) ℂ}
    (hcomm : M * X = X * M) (hXMX : X * M * X = X) (hMXM : M * X * M = M) :
    _root_.IsDrazinInverseOf M X 1 :=
  isDrazinInverseOf_iff.mpr ⟨hcomm, hXMX, by simpa only [pow_one] using hMXM⟩

private lemma isDrazinInverseOf_witnessBlockA :
    _root_.IsDrazinInverseOf witnessBlockA (block2 (1 / 2 : ℂ) (1 / 2) 0 0) 1 := by
  rw [witnessBlockA_def]
  exact isDrazinInverseOf_one_of_block2_eq
    (by rw [block2_mul, block2_mul]; norm_num)
    (by rw [block2_mul, block2_mul]; norm_num)
    (by rw [block2_mul, block2_mul]; norm_num)

private lemma isDrazinInverseOf_witnessBlockD :
    _root_.IsDrazinInverseOf witnessBlockD (block2 (0 : ℂ) 0 (1 / 3) (1 / 3)) 1 := by
  rw [witnessBlockD_def]
  exact isDrazinInverseOf_one_of_block2_eq
    (by rw [block2_mul, block2_mul]; norm_num)
    (by rw [block2_mul, block2_mul]; norm_num)
    (by rw [block2_mul, block2_mul]; norm_num)

private lemma isDrazinInverseOf_witnessBC :
    _root_.IsDrazinInverseOf (witnessBlockB * witnessBlockC)
      (block2 (0 : ℂ) (1 / 6) 0 (-1 / 6)) 1 := by
  rw [witnessBlockB_def, witnessBlockC_def, block2_mul]
  exact isDrazinInverseOf_one_of_block2_eq
    (by rw [block2_mul, block2_mul]; norm_num)
    (by rw [block2_mul, block2_mul]; norm_num)
    (by rw [block2_mul, block2_mul]; norm_num)

private lemma isDrazinInverseOf_witnessCB :
    _root_.IsDrazinInverseOf (witnessBlockC * witnessBlockB)
      (block2 (-1 / 6 : ℂ) 0 (1 / 6) 0) 1 := by
  rw [witnessBlockB_def, witnessBlockC_def, block2_mul]
  exact isDrazinInverseOf_one_of_block2_eq
    (by rw [block2_mul, block2_mul]; norm_num)
    (by rw [block2_mul, block2_mul]; norm_num)
    (by rw [block2_mul, block2_mul]; norm_num)

/-- Joint consistency of the hypotheses of all four dual full-block group-inverse theorems on the
nonzero singular complex blocks `witnessBlockA`, `witnessBlockB`, `witnessBlockC`, `witnessBlockD`.
-/
theorem witnessBlocks_joint_consistency :
    _root_.IsGroupInvertible witnessBlockA ∧
    _root_.IsGroupInvertible witnessBlockD ∧
    _root_.IsGroupInvertible (witnessBlockB * witnessBlockC) ∧
    witnessBlockA * witnessBlockB = 0 ∧ witnessBlockB * witnessBlockD = 0 ∧
    witnessBlockC * witnessBlockA = 0 ∧ witnessBlockD * witnessBlockC = 0 ∧
    witnessBlockB * drazinSpectralIdempotent (witnessBlockC * witnessBlockB) = 0 ∧
    witnessBlockC * drazinSpectralIdempotent (witnessBlockB * witnessBlockC) = 0 ∧
    drazinSpectralIdempotent (witnessBlockB * witnessBlockC) * witnessBlockB = 0 ∧
    drazinSpectralIdempotent (witnessBlockC * witnessBlockB) * witnessBlockC = 0 := by
  have hdBC : drazinInverse (witnessBlockB * witnessBlockC) =
      block2 (0 : ℂ) (1 / 6) 0 (-1 / 6) := isDrazinInverseOf_witnessBC.eq_drazinInverse.symm
  have hdCB : drazinInverse (witnessBlockC * witnessBlockB) =
      block2 (-1 / 6 : ℂ) 0 (1 / 6) 0 := isDrazinInverseOf_witnessCB.eq_drazinInverse.symm
  have hBp : witnessBlockB * drazinSpectralIdempotent (witnessBlockC * witnessBlockB) = 0 := by
    rw [drazinSpectralIdempotent_def, hdCB, witnessBlockB_def, witnessBlockC_def, block2_mul,
      block2_mul, ← block2_one, block2_sub, block2_mul]; norm_num
  have hCp : witnessBlockC * drazinSpectralIdempotent (witnessBlockB * witnessBlockC) = 0 := by
    rw [drazinSpectralIdempotent_def, hdBC, witnessBlockB_def, witnessBlockC_def, block2_mul,
      block2_mul, ← block2_one, block2_sub, block2_mul]; norm_num
  refine ⟨⟨_, isDrazinInverseOf_witnessBlockA⟩, ⟨_, isDrazinInverseOf_witnessBlockD⟩,
    ⟨_, isDrazinInverseOf_witnessBC⟩, ?_, ?_, ?_, ?_, hBp, hCp,
    (mul_drazinSpectralIdempotent_mul_swap witnessBlockB witnessBlockC).symm.trans hBp,
    (drazinSpectralIdempotent_mul_swap_mul witnessBlockB witnessBlockC).trans hCp⟩
  · rw [witnessBlockA_def, witnessBlockB_def, block2_mul]; norm_num
  · rw [witnessBlockB_def, witnessBlockD_def, block2_mul]; norm_num
  · rw [witnessBlockC_def, witnessBlockA_def, block2_mul]; norm_num
  · rw [witnessBlockD_def, witnessBlockC_def, block2_mul]; norm_num

/-- Concrete `Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ)` group-invertibility witness
where all four `2 × 2` blocks are nonzero and singular. -/
private theorem isGroupInvertible_block2_witness :
    _root_.IsGroupInvertible
      (block2 witnessBlockA witnessBlockB witnessBlockC witnessBlockD) := by
  rcases witnessBlocks_joint_consistency with ⟨hA, hD, hBC, hAB, hBD, hCA, hDC, hBp, hCp, _, _⟩
  exact isGroupInvertible_block2_of_topRight_zero_mul_spectralIdempotent
    (c := (2 : ℂ)) (by norm_num) hA hD hBC hAB hBD hBp hCp (by rw [hCA, hDC, smul_zero])

/-- Exact evaluation of `drazinInverse` on the `Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ)`
witness `block2 witnessBlockA witnessBlockB witnessBlockC witnessBlockD`. -/
private theorem drazinInverse_block2_witness :
    drazinInverse (block2 witnessBlockA witnessBlockB witnessBlockC witnessBlockD) =
      block2 (block2 (1 / 2 : ℂ) (1 / 2) 0 0) (block2 (-1 / 3 : ℂ) 0 (1 / 3) 0)
        (block2 (0 : ℂ) (-1 / 2) 0 (1 / 2)) (block2 (0 : ℂ) 0 (1 / 3) (1 / 3)) := by
  rcases witnessBlocks_joint_consistency with ⟨hA, hD, hBC, hAB, hBD, hCA, hDC, hBp, hCp, _, _⟩
  rw [drazinInverse_block2_of_topRight_zero_mul_spectralIdempotent
    (c := (2 : ℂ)) (by norm_num) hA hD hBC hAB hBD hBp hCp (by rw [hCA, hDC, smul_zero]),
    ← isDrazinInverseOf_witnessBlockA.eq_drazinInverse,
    ← isDrazinInverseOf_witnessBlockD.eq_drazinInverse,
    ← isDrazinInverseOf_witnessBC.eq_drazinInverse,
    ← isDrazinInverseOf_witnessCB.eq_drazinInverse,
    witnessBlockB_def, witnessBlockC_def, block2_mul, block2_mul]
  norm_num

/-- Concrete `Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ` group-invertibility witness where all four
`2 × 2` blocks are nonzero and singular. -/
private theorem isGroupInvertible_fromBlocks_witness :
    _root_.IsGroupInvertible
      (fromBlocks witnessBlockA witnessBlockB witnessBlockC witnessBlockD) := by
  rcases witnessBlocks_joint_consistency with ⟨hA, hD, _, hAB, hBD, hCA, hDC, hBp, hCp, _, _⟩
  exact isGroupInvertible_fromBlocks_of_topRight_zero_mul_spectralIdempotent
    (c := (2 : ℂ)) (by norm_num) hA hD hAB hBD hBp hCp (by rw [hCA, hDC, smul_zero])

/-- Exact evaluation of `drazinInverse` on the `4 × 4` block matrix
`fromBlocks witnessBlockA witnessBlockB witnessBlockC witnessBlockD`. -/
private theorem drazinInverse_fromBlocks_witness :
    drazinInverse (fromBlocks witnessBlockA witnessBlockB witnessBlockC witnessBlockD) =
      fromBlocks (block2 (1 / 2 : ℂ) (1 / 2) 0 0) (block2 (-1 / 3 : ℂ) 0 (1 / 3) 0)
        (block2 (0 : ℂ) (-1 / 2) 0 (1 / 2)) (block2 (0 : ℂ) 0 (1 / 3) (1 / 3)) := by
  rcases witnessBlocks_joint_consistency with ⟨hA, hD, _, hAB, hBD, hCA, hDC, hBp, hCp, _, _⟩
  rw [drazinInverse_fromBlocks_of_topRight_zero_mul_spectralIdempotent
    (c := (2 : ℂ)) (by norm_num) hA hD hAB hBD hBp hCp (by rw [hCA, hDC, smul_zero]),
    ← isDrazinInverseOf_witnessBlockA.eq_drazinInverse,
    ← isDrazinInverseOf_witnessBlockD.eq_drazinInverse,
    ← isDrazinInverseOf_witnessBC.eq_drazinInverse,
    ← isDrazinInverseOf_witnessCB.eq_drazinInverse,
    witnessBlockB_def, witnessBlockC_def, block2_mul, block2_mul]
  norm_num

/-- Concrete singular lower-triangular `4 × 4` complex witness for
`isGroupInvertible_fromBlocks_lower` where both `-D^d * C * A^d` and `(D^d)^2 * C * A^π` are
nonzero. -/
private theorem isGroupInvertible_fromBlocks_lower_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := block2 2 0 0 0
    let C : Matrix (Fin 2) (Fin 2) ℂ := block2 0 0 3 5
    let D : Matrix (Fin 2) (Fin 2) ℂ := block2 0 0 0 2
    _root_.IsGroupInvertible (fromBlocks A 0 C D) := by
  intro A C D
  have hAi : _root_.IsDrazinInverseOf A (block2 (1 / 2 : ℂ) 0 0 0) 1 :=
    isDrazinInverseOf_one_of_block2_eq (by dsimp only [A]; rw [block2_mul, block2_mul]; norm_num)
      (by dsimp only [A]; rw [block2_mul, block2_mul]; norm_num)
      (by dsimp only [A]; rw [block2_mul, block2_mul]; norm_num)
  have hDi : _root_.IsDrazinInverseOf D (block2 (0 : ℂ) 0 0 (1 / 2)) 1 :=
    isDrazinInverseOf_one_of_block2_eq (by dsimp only [D]; rw [block2_mul, block2_mul]; norm_num)
      (by dsimp only [D]; rw [block2_mul, block2_mul]; norm_num)
      (by dsimp only [D]; rw [block2_mul, block2_mul]; norm_num)
  have hDC : drazinSpectralIdempotent D * C = 0 := by
    rw [drazinSpectralIdempotent_def, ← hDi.eq_drazinInverse]
    dsimp only [D, C]
    rw [block2_mul, ← block2_one, block2_sub, block2_mul]; norm_num
  exact isGroupInvertible_fromBlocks_lower ⟨_, hAi⟩ ⟨_, hDi⟩ hDC

/-- Exact evaluation of `drazinInverse` on the concrete lower-triangular `4 × 4` witness. -/
private theorem drazinInverse_fromBlocks_lower_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := block2 2 0 0 0
    let C : Matrix (Fin 2) (Fin 2) ℂ := block2 0 0 3 5
    let D : Matrix (Fin 2) (Fin 2) ℂ := block2 0 0 0 2
    drazinInverse (fromBlocks A 0 C D) =
      fromBlocks (block2 (1 / 2 : ℂ) 0 0 0) 0 (block2 0 0 (-3 / 4) (5 / 4))
        (block2 0 0 0 (1 / 2)) := by
  intro A C D
  have hAi : _root_.IsDrazinInverseOf A (block2 (1 / 2 : ℂ) 0 0 0) 1 :=
    isDrazinInverseOf_one_of_block2_eq (by dsimp only [A]; rw [block2_mul, block2_mul]; norm_num)
      (by dsimp only [A]; rw [block2_mul, block2_mul]; norm_num)
      (by dsimp only [A]; rw [block2_mul, block2_mul]; norm_num)
  have hDi : _root_.IsDrazinInverseOf D (block2 (0 : ℂ) 0 0 (1 / 2)) 1 :=
    isDrazinInverseOf_one_of_block2_eq (by dsimp only [D]; rw [block2_mul, block2_mul]; norm_num)
      (by dsimp only [D]; rw [block2_mul, block2_mul]; norm_num)
      (by dsimp only [D]; rw [block2_mul, block2_mul]; norm_num)
  have hAd : drazinInverse A = block2 (1 / 2 : ℂ) 0 0 0 := hAi.eq_drazinInverse.symm
  have hDd : drazinInverse D = block2 (0 : ℂ) 0 0 (1 / 2) := hDi.eq_drazinInverse.symm
  have hDC : drazinSpectralIdempotent D * C = 0 := by
    rw [drazinSpectralIdempotent_def, hDd]; dsimp only [D, C]
    rw [block2_mul, ← block2_one, block2_sub, block2_mul]; norm_num
  rw [drazinInverse_fromBlocks_lower ⟨_, hAi⟩ ⟨_, hDi⟩ hDC, hAd, hDd,
    drazinSpectralIdempotent_def, hAd, sq]
  simp only [A, C, ← block2_one, block2_mul, block2_sub, block2_neg, block2_add]
  norm_num

end ConcreteWitnesses

end Matrix

end PaperLib
