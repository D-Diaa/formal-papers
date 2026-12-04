/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Design.OrthogonalDesign.Defs
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import PaperLib.NumberTheory.LegendreSymbol.CubicCharacterSum

/-!
# Paley Core Matrix over Finite Fields

This module formalizes the textbook Paley core matrix $Q$ over a finite field $F$ (van Lint and
Wilson, *A Course in Combinatorics*, 1992, Chapter 18), whose $(r, s)$-entry is $\chi_F(r - s)$
where $\chi_F$ is the quadratic character on $F$, proved entirely under standard Lean axioms:

1. **Core definition and entrywise API**: `PaperLib.Matrix.paleyCore`, definitional and
   entrywise unfolding lemmas `PaperLib.Matrix.paleyCore_def` and
   `PaperLib.Matrix.paleyCore_apply`, zero diagonal `PaperLib.Matrix.paleyCore_diag`,
   off-diagonal $\{\pm 1\}$-membership `PaperLib.Matrix.paleyCore_offDiag_mem` and
   unitary/square identities, `PaperLib.Matrix.isGroupInvariant_paleyCore`, and invariance under
   field ring isomorphisms `PaperLib.Matrix.paleyCore_ringEquiv`.
2. **Transposition, skew-type, and symmetry laws**: `PaperLib.Matrix.paleyCore_transpose`
   showing $Q^{\mathsf{T}} = \chi_F(-1) Q$, skew-symmetry and `PaperLib.Matrix.IsSkewType`
   characterization when $|F| \equiv 3 \pmod{4}$ (`PaperLib.Matrix.isSkewType_paleyCore_iff`),
   symmetry when $|F| \equiv 1 \pmod{4}$
   (`PaperLib.Matrix.paleyCore_transpose_of_card_mod_four_eq_one`,
   `PaperLib.Matrix.isSymm_paleyCore_iff`), and sharpness showing $Q$ fails
   `PaperLib.Matrix.IsSkewType` whenever $|F| \equiv 1 \pmod{4}$.
3. **All-ones annihilation and Gram identities**: `PaperLib.Matrix.paleyCore_mul_allOnes` and
   `PaperLib.Matrix.allOnes_mul_paleyCore` ($Q J = J Q = 0$ in odd characteristic), the Gram
   identity `PaperLib.Matrix.paleyCore_mul_transpose` ($Q Q^{\mathsf{T}} = |F| I - J$) and its
   two-sided/square variants, and the Paley Type I shifted identity
   `PaperLib.Matrix.one_add_paleyCore_mul_one_sub_paleyCore`
   ($(I + Q)(I - Q) = (|F| + 1) I - J$) together with skew-type, group-invariance, and
   $\{\pm 1\}$-entry properties of $I + Q$ for $|F| \equiv 3 \pmod{4}$.
4. **Concrete `[Nontrivial]` and sharpness witnesses**: an explicit positive witness on `ZMod 7`
   ($7 \equiv 3 \pmod{4}$) realizing skew-type, Gram orthogonality, and the shifted identity, and
   an explicit sharpness witness on `ZMod 5` ($5 \equiv 1 \pmod{4}$) showing symmetry, failure of
   skew-symmetry, and persistence of $Q Q^{\mathsf{T}} = 5 I - J$.

## Main declarations

- `PaperLib.Matrix.paleyCore`, `PaperLib.Matrix.paleyCore_def`, `PaperLib.Matrix.paleyCore_apply`,
  `PaperLib.Matrix.paleyCore_diag`, `PaperLib.Matrix.paleyCore_eq_zero_iff`,
  `PaperLib.Matrix.paleyCore_entry_mem`, `PaperLib.Matrix.paleyCore_offDiag_mem`,
  `PaperLib.Matrix.paleyCore_offDiag_mem_unitary`, `PaperLib.Matrix.paleyCore_sq_entry`,
  `PaperLib.Matrix.paleyCore_zeroDiag`, `PaperLib.Matrix.isGroupInvariant_paleyCore`,
  `PaperLib.Matrix.paleyCore_ringEquiv`, `PaperLib.Matrix.paleyCore_reindex_ringEquiv`.
- `PaperLib.Matrix.paleyCore_transpose`,
  `PaperLib.Matrix.paleyCore_transpose_of_card_mod_four_eq_three`,
  `PaperLib.Matrix.paleyCore_add_transpose_of_card_mod_four_eq_three`,
  `PaperLib.Matrix.isSkewType_paleyCore_of_card_mod_four_eq_three`,
  `PaperLib.Matrix.isSkewType_paleyCore_iff`,
  `PaperLib.Matrix.paleyCore_transpose_of_card_mod_four_eq_one`,
  `PaperLib.Matrix.isSymm_paleyCore_of_card_mod_four_eq_one`,
  `PaperLib.Matrix.isSymm_paleyCore_iff`,
  `PaperLib.Matrix.not_isSkewType_paleyCore_of_card_mod_four_eq_one`.
- `PaperLib.Matrix.paleyCore_mul_allOnes`, `PaperLib.Matrix.allOnes_mul_paleyCore`,
  `PaperLib.Matrix.paleyCore_mul_transpose`, `PaperLib.Matrix.paleyCore_transpose_mul`,
  `PaperLib.Matrix.paleyCore_sq_of_card_mod_four_eq_one`,
  `PaperLib.Matrix.paleyCore_sq_of_card_mod_four_eq_three`,
  `PaperLib.Matrix.one_add_paleyCore_mul_one_sub_paleyCore`,
  `PaperLib.Matrix.one_add_paleyCore_entry_mem`,
  `PaperLib.Matrix.isGroupInvariant_one_add_paleyCore`,
  `PaperLib.Matrix.isSkewType_one_add_paleyCore_of_card_mod_four_eq_three`,
  `PaperLib.Matrix.one_add_paleyCore_mul_transpose_of_card_mod_four_eq_three`.
-/

public section

open scoped BigOperators Matrix

namespace PaperLib

namespace Matrix

/-! ### 1. Definition and Basic API -/

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

variable (F) in
/-- The **Paley core matrix** over a finite field `F`, defined entrywise by
`(paleyCore F) r s = quadraticChar F (r - s)`. -/
@[expose] def paleyCore : Matrix F F ℤ :=
  _root_.Matrix.of fun r s ↦ quadraticChar F (r - s)

/-- Definitional unfolding of `PaperLib.Matrix.paleyCore`. -/
theorem paleyCore_def :
    paleyCore F = _root_.Matrix.of fun r s ↦ quadraticChar F (r - s) := by
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.paleyCore`. -/
@[simp, grind =]
theorem paleyCore_apply (r s : F) :
    paleyCore F r s = quadraticChar F (r - s) := by
  rfl

/-- All diagonal entries of `PaperLib.Matrix.paleyCore` vanish. -/
@[grind =]
theorem paleyCore_diag (r : F) : paleyCore F r r = 0 := by
  rw [paleyCore_apply, sub_self, quadraticChar_zero]

/-- An entry `(paleyCore F) r s` vanishes if and only if `r = s`. -/
theorem paleyCore_eq_zero_iff (r s : F) : paleyCore F r s = 0 ↔ r = s := by
  rw [paleyCore_apply, quadraticChar_eq_zero_iff, sub_eq_zero]

/-- Every entry of `PaperLib.Matrix.paleyCore` belongs to `{0, 1, -1}`. -/
theorem paleyCore_entry_mem (r s : F) :
    paleyCore F r s = 0 ∨ paleyCore F r s = 1 ∨ paleyCore F r s = -1 := by
  by_cases hrs : r = s
  · subst hrs
    exact Or.inl (paleyCore_diag r)
  · rw [paleyCore_apply]
    exact Or.inr (quadraticChar_dichotomy (sub_ne_zero.mpr hrs))

/-- Every off-diagonal entry of `PaperLib.Matrix.paleyCore` lies in `{1, -1}`. -/
theorem paleyCore_offDiag_mem {r s : F} (hrs : r ≠ s) :
    paleyCore F r s = 1 ∨ paleyCore F r s = -1 := by
  rw [paleyCore_apply]
  exact quadraticChar_dichotomy (sub_ne_zero.mpr hrs)

/-- Every off-diagonal entry of `PaperLib.Matrix.paleyCore` lies in `unitary ℤ`. -/
theorem paleyCore_offDiag_mem_unitary {r s : F} (hrs : r ≠ s) :
    paleyCore F r s ∈ unitary ℤ := by
  rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
  exact paleyCore_offDiag_mem hrs

/-- Every off-diagonal entry of `PaperLib.Matrix.paleyCore` squares to `1`. -/
theorem paleyCore_sq_entry {r s : F} (hrs : r ≠ s) :
    paleyCore F r s ^ 2 = 1 := by
  rw [paleyCore_apply]
  exact quadraticChar_sq_one (sub_ne_zero.mpr hrs)

/-- Zeroing the diagonal of `PaperLib.Matrix.paleyCore` leaves `PaperLib.Matrix.paleyCore`
unchanged. -/
theorem paleyCore_zeroDiag : zeroDiag (paleyCore F) = paleyCore F := by
  ext r s
  by_cases hrs : r = s
  · subst hrs
    simp [zeroDiag_apply]
  · simp [zeroDiag_apply, hrs]

/-- The Paley core matrix `PaperLib.Matrix.paleyCore F` is `F`-invariant under additive
translation. -/
theorem isGroupInvariant_paleyCore : IsGroupInvariant (paleyCore F) := by
  intro x y z
  simp only [paleyCore_apply, add_sub_add_right_eq_sub]

/-- Any ring isomorphism `e : F ≃+* E` between finite fields preserves `PaperLib.Matrix.paleyCore`
entrywise. -/
theorem paleyCore_ringEquiv {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (e : F ≃+* E) (r s : F) :
    paleyCore E (e r) (e s) = paleyCore F r s := by
  rw [paleyCore_apply, paleyCore_apply, ← e.map_sub r s]
  exact FiniteField.quadraticChar_ringEquiv e (r - s)

/-- Any ring isomorphism `e : F ≃+* E` between finite fields identifies
`PaperLib.Matrix.paleyCore F` with the reindexing of `PaperLib.Matrix.paleyCore E` by
`e.symm`. -/
theorem paleyCore_reindex_ringEquiv {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (e : F ≃+* E) :
    (paleyCore E).reindex e.symm.toEquiv e.symm.toEquiv = paleyCore F := by
  ext r s
  rw [_root_.Matrix.reindex_apply, _root_.Matrix.submatrix_apply]
  exact paleyCore_ringEquiv e r s

end

/-! ### 2. Transpose, Skew-Type, and Symmetry Laws -/

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
private lemma ringChar_ne_two_of_card_mod_four_eq_three (hF4 : Fintype.card F % 4 = 3) :
    ringChar F ≠ 2 := by
  intro h2
  have heven := FiniteField.even_card_of_char_two h2
  omega

omit [DecidableEq F] in
private lemma ringChar_ne_two_of_card_mod_four_eq_one (hF4 : Fintype.card F % 4 = 1) :
    ringChar F ≠ 2 := by
  intro h2
  have heven := FiniteField.even_card_of_char_two h2
  omega

private lemma quadraticChar_neg_one_of_card_mod_four_eq_one (hF4 : Fintype.card F % 4 = 1) :
    quadraticChar F (-1) = 1 := by
  rw [quadraticChar_neg_one (ringChar_ne_two_of_card_mod_four_eq_one hF4),
    ZMod.χ₄_nat_one_mod_four hF4]

/-- The transpose of `PaperLib.Matrix.paleyCore F` satisfies
`(paleyCore F)ᵀ = quadraticChar F (-1) • paleyCore F`. -/
theorem paleyCore_transpose :
    (paleyCore F)ᵀ = quadraticChar F (-1) • paleyCore F := by
  ext r s
  simp only [_root_.Matrix.transpose_apply, paleyCore_apply, _root_.Matrix.smul_apply, smul_eq_mul]
  have hsub : s - r = (-1 : F) * (r - s) := by ring
  rw [hsub, map_mul]

/-- Over a finite field `F` with `Fintype.card F % 4 = 3`, `PaperLib.Matrix.paleyCore F` is
skew-symmetric: `(paleyCore F)ᵀ = -paleyCore F`. -/
theorem paleyCore_transpose_of_card_mod_four_eq_three (hF4 : Fintype.card F % 4 = 3) :
    (paleyCore F)ᵀ = -paleyCore F := by
  rw [paleyCore_transpose, FiniteField.quadraticChar_neg_one_of_card_mod_four_eq_three hF4,
    neg_one_smul]

/-- Over a finite field `F` with `Fintype.card F % 4 = 3`, `paleyCore F + (paleyCore F)ᵀ = 0`. -/
theorem paleyCore_add_transpose_of_card_mod_four_eq_three (hF4 : Fintype.card F % 4 = 3) :
    paleyCore F + (paleyCore F)ᵀ = 0 := by
  rw [paleyCore_transpose_of_card_mod_four_eq_three hF4, add_neg_cancel]

/-- Over a finite field `F` with `Fintype.card F % 4 = 3`, `PaperLib.Matrix.paleyCore F` is of
skew type. -/
theorem isSkewType_paleyCore_of_card_mod_four_eq_three (hF4 : Fintype.card F % 4 = 3) :
    IsSkewType (paleyCore F) := by
  refine ⟨fun i j ↦ by simp, fun i j _ ↦ ?_⟩
  have hT := congrFun (congrFun (paleyCore_transpose_of_card_mod_four_eq_three hF4) j) i
  simpa [_root_.Matrix.transpose_apply] using hT

/-- `PaperLib.Matrix.paleyCore F` is of skew type if and only if `Fintype.card F % 4 = 3`. -/
theorem isSkewType_paleyCore_iff :
    IsSkewType (paleyCore F) ↔ Fintype.card F % 4 = 3 := by
  constructor
  · intro hskew
    have h10 := hskew.offDiag_eq_neg (one_ne_zero : (1 : F) ≠ 0)
    simp only [paleyCore_apply, sub_zero, zero_sub, map_one] at h10
    have hneg1 : quadraticChar F (-1) = -1 := by omega
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff,
      not_not] at hneg1
    exact hneg1
  · exact isSkewType_paleyCore_of_card_mod_four_eq_three

/-- Over a finite field `F` with `Fintype.card F % 4 = 1`, `PaperLib.Matrix.paleyCore F` is
symmetric: `(paleyCore F)ᵀ = paleyCore F`. -/
theorem paleyCore_transpose_of_card_mod_four_eq_one (hF4 : Fintype.card F % 4 = 1) :
    (paleyCore F)ᵀ = paleyCore F := by
  rw [paleyCore_transpose, quadraticChar_neg_one_of_card_mod_four_eq_one hF4, one_smul]

/-- Over a finite field `F` with `Fintype.card F % 4 = 1`, `PaperLib.Matrix.paleyCore F` is
symmetric (`IsSymm`). -/
theorem isSymm_paleyCore_of_card_mod_four_eq_one (hF4 : Fintype.card F % 4 = 1) :
    (paleyCore F).IsSymm :=
  paleyCore_transpose_of_card_mod_four_eq_one hF4

/-- In odd characteristic (`ringChar F ≠ 2`), `PaperLib.Matrix.paleyCore F` is symmetric if and
only if `Fintype.card F % 4 = 1`. -/
theorem isSymm_paleyCore_iff (hF : ringChar F ≠ 2) :
    (paleyCore F).IsSymm ↔ Fintype.card F % 4 = 1 := by
  constructor
  · intro hsymm
    have h10 := congrFun (congrFun hsymm.eq 0) 1
    simp only [_root_.Matrix.transpose_apply, paleyCore_apply, sub_zero, zero_sub, map_one] at h10
    have hsq : IsSquare (-1 : F) :=
      (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mp h10.symm
    have hne3 : Fintype.card F % 4 ≠ 3 := FiniteField.isSquare_neg_one_iff.mp hsq
    have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
    omega
  · exact isSymm_paleyCore_of_card_mod_four_eq_one

/-- Over a finite field `F` with `Fintype.card F % 4 = 1`, `PaperLib.Matrix.paleyCore F` is never
of skew type. -/
theorem not_isSkewType_paleyCore_of_card_mod_four_eq_one (hF4 : Fintype.card F % 4 = 1) :
    ¬ IsSkewType (paleyCore F) := by
  rw [isSkewType_paleyCore_iff]
  omega

end

/-! ### 3. All-Ones Annihilation and Gram Identities -/

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Over a finite field `F` of characteristic different from `2`, right multiplication of
`PaperLib.Matrix.paleyCore F` by the all-ones matrix vanishes: `Q * J = 0`. -/
theorem paleyCore_mul_allOnes (hF : ringChar F ≠ 2) :
    paleyCore F * _root_.Matrix.of (fun _ _ : F ↦ (1 : ℤ)) = 0 := by
  ext r s
  simp only [_root_.Matrix.mul_apply, paleyCore_apply, _root_.Matrix.of_apply, mul_one]
  calc
    ∑ t : F, quadraticChar F (r - t)
      = ∑ u : F, quadraticChar F u := (Equiv.subLeft r).sum_comp (quadraticChar F)
    _ = 0 := quadraticChar_sum_zero hF

/-- Over a finite field `F` of characteristic different from `2`, left multiplication of
`PaperLib.Matrix.paleyCore F` by the all-ones matrix vanishes: `J * Q = 0`. -/
theorem allOnes_mul_paleyCore (hF : ringChar F ≠ 2) :
    _root_.Matrix.of (fun _ _ : F ↦ (1 : ℤ)) * paleyCore F = 0 := by
  ext r s
  simp only [_root_.Matrix.mul_apply, _root_.Matrix.of_apply, paleyCore_apply, one_mul]
  calc
    ∑ t : F, quadraticChar F (t - s)
      = ∑ u : F, quadraticChar F u := (Equiv.subRight s).sum_comp (quadraticChar F)
    _ = 0 := quadraticChar_sum_zero hF

/-- **Gram identity for the Paley core matrix**: over any finite field `F` of characteristic
different from `2`, `paleyCore F * (paleyCore F)ᵀ = (Fintype.card F : ℤ) • 1 - J`. -/
theorem paleyCore_mul_transpose (hF : ringChar F ≠ 2) :
    paleyCore F * (paleyCore F)ᵀ =
      (Fintype.card F : ℤ) • (1 : Matrix F F ℤ) - _root_.Matrix.of fun _ _ ↦ 1 := by
  ext r s
  simp only [_root_.Matrix.mul_apply, paleyCore_apply, _root_.Matrix.transpose_apply,
    _root_.Matrix.sub_apply, _root_.Matrix.smul_apply, _root_.Matrix.of_apply, smul_eq_mul]
  have hterm : ∀ t : F,
      quadraticChar F (r - t) * quadraticChar F (s - t) =
        quadraticChar F (-1) * quadraticChar F ((r - t) * ((r - s) - (r - t))) := by
    intro t
    have hmul : (r - t) * (s - t) = (-1 : F) * ((r - t) * ((r - s) - (r - t))) := by ring
    rw [← map_mul, hmul, map_mul]
  calc
    ∑ t : F, quadraticChar F (r - t) * quadraticChar F (s - t)
      = ∑ t : F, quadraticChar F (-1) * quadraticChar F ((r - t) * ((r - s) - (r - t))) :=
        Finset.sum_congr rfl fun t _ ↦ hterm t
    _ = quadraticChar F (-1) *
        ∑ t : F, quadraticChar F ((r - t) * ((r - s) - (r - t))) :=
        (Finset.mul_sum _ _ _).symm
    _ = quadraticChar F (-1) *
        ∑ u : F, quadraticChar F (u * ((r - s) - u)) := by
        congr 1
        exact (Equiv.subLeft r).sum_comp fun u : F ↦ quadraticChar F (u * ((r - s) - u))
    _ = quadraticChar F (-1) *
        (quadraticChar F (-1) * if r - s = 0 then (Fintype.card F : ℤ) - 1 else -1) := by
        rw [TauCeti.sum_quadraticChar_mul_sub hF (r - s)]
    _ = quadraticChar F (-1) ^ 2 *
        (if r - s = 0 then (Fintype.card F : ℤ) - 1 else -1) := by ring
    _ = if r = s then (Fintype.card F : ℤ) - 1 else -1 := by
        have hsq : quadraticChar F (-1) ^ 2 = 1 :=
          quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))
        simp only [hsq, one_mul, sub_eq_zero]
    _ = (Fintype.card F : ℤ) * (1 : Matrix F F ℤ) r s - 1 := by
        by_cases hrs : r = s
        · subst hrs
          simp
        · simp [hrs]

/-- Over a finite field `F` of characteristic different from `2`, the left Gram product satisfies
`(paleyCore F)ᵀ * paleyCore F = (Fintype.card F : ℤ) • 1 - J`. -/
theorem paleyCore_transpose_mul (hF : ringChar F ≠ 2) :
    (paleyCore F)ᵀ * paleyCore F =
      (Fintype.card F : ℤ) • (1 : Matrix F F ℤ) - _root_.Matrix.of fun _ _ ↦ 1 := by
  rw [isGroupInvariant_paleyCore.transpose.mul_comm isGroupInvariant_paleyCore]
  exact paleyCore_mul_transpose hF

/-- Over a finite field `F` with `Fintype.card F % 4 = 1`, `paleyCore F * paleyCore F =
(Fintype.card F : ℤ) • 1 - J`. -/
theorem paleyCore_sq_of_card_mod_four_eq_one (hF4 : Fintype.card F % 4 = 1) :
    paleyCore F * paleyCore F =
      (Fintype.card F : ℤ) • (1 : Matrix F F ℤ) - _root_.Matrix.of fun _ _ ↦ 1 := by
  calc
    paleyCore F * paleyCore F = paleyCore F * (paleyCore F)ᵀ := by
      rw [paleyCore_transpose_of_card_mod_four_eq_one hF4]
    _ = (Fintype.card F : ℤ) • (1 : Matrix F F ℤ) - _root_.Matrix.of fun _ _ ↦ 1 :=
      paleyCore_mul_transpose (ringChar_ne_two_of_card_mod_four_eq_one hF4)

/-- Over a finite field `F` with `Fintype.card F % 4 = 3`, `paleyCore F * paleyCore F =
J - (Fintype.card F : ℤ) • 1`. -/
theorem paleyCore_sq_of_card_mod_four_eq_three (hF4 : Fintype.card F % 4 = 3) :
    paleyCore F * paleyCore F =
      _root_.Matrix.of (fun _ _ ↦ 1) - (Fintype.card F : ℤ) • (1 : Matrix F F ℤ) := by
  have hgram := paleyCore_mul_transpose (ringChar_ne_two_of_card_mod_four_eq_three hF4)
  rw [paleyCore_transpose_of_card_mod_four_eq_three hF4, mul_neg] at hgram
  have hneg := congrArg Neg.neg hgram
  simpa [neg_sub] using hneg

/-- Over a finite field `F` with `Fintype.card F % 4 = 3`, the shifted Paley matrices `1 + Q`
and `1 - Q` satisfy `(1 + Q) * (1 - Q) = (|F| + 1) • 1 - J`. -/
theorem one_add_paleyCore_mul_one_sub_paleyCore (hF4 : Fintype.card F % 4 = 3) :
    ((1 : Matrix F F ℤ) + paleyCore F) * ((1 : Matrix F F ℤ) - paleyCore F) =
      ((Fintype.card F : ℤ) + 1) • 1 - _root_.Matrix.of fun _ _ ↦ 1 := by
  have hsq := paleyCore_sq_of_card_mod_four_eq_three hF4
  calc
    ((1 : Matrix F F ℤ) + paleyCore F) * ((1 : Matrix F F ℤ) - paleyCore F)
      = (1 : Matrix F F ℤ) - paleyCore F * paleyCore F := by noncomm_ring
    _ = (1 : Matrix F F ℤ) -
        (_root_.Matrix.of (fun _ _ ↦ 1) - (Fintype.card F : ℤ) • (1 : Matrix F F ℤ)) := by
        rw [hsq]
    _ = ((Fintype.card F : ℤ) + 1) • (1 : Matrix F F ℤ) - _root_.Matrix.of fun _ _ ↦ 1 := by
        rw [add_smul, one_smul]
        abel

/-- Every entry of `1 + paleyCore F` lies in `{1, -1}`. -/
theorem one_add_paleyCore_entry_mem (r s : F) :
    ((1 : Matrix F F ℤ) + paleyCore F) r s = 1 ∨
      ((1 : Matrix F F ℤ) + paleyCore F) r s = -1 := by
  by_cases hrs : r = s
  · subst hrs
    left
    simp
  · simp only [_root_.Matrix.add_apply, _root_.Matrix.one_apply_ne hrs, zero_add]
    exact paleyCore_offDiag_mem hrs

/-- The shifted Paley matrix `1 + paleyCore F` is `F`-invariant. -/
theorem isGroupInvariant_one_add_paleyCore :
    IsGroupInvariant ((1 : Matrix F F ℤ) + paleyCore F) :=
  isGroupInvariant_one.add isGroupInvariant_paleyCore

/-- Over a finite field `F` with `Fintype.card F % 4 = 3`, `1 + paleyCore F` is of skew type. -/
theorem isSkewType_one_add_paleyCore_of_card_mod_four_eq_three (hF4 : Fintype.card F % 4 = 3) :
    IsSkewType ((1 : Matrix F F ℤ) + paleyCore F) :=
  isSkewType_one.add (isSkewType_paleyCore_of_card_mod_four_eq_three hF4)

/-- Over a finite field `F` with `Fintype.card F % 4 = 3`, `(1 + paleyCore F) *
(1 + paleyCore F)ᵀ = (|F| + 1) • 1 - J`. -/
theorem one_add_paleyCore_mul_transpose_of_card_mod_four_eq_three
    (hF4 : Fintype.card F % 4 = 3) :
    ((1 : Matrix F F ℤ) + paleyCore F) * ((1 : Matrix F F ℤ) + paleyCore F)ᵀ =
      ((Fintype.card F : ℤ) + 1) • 1 - _root_.Matrix.of fun _ _ ↦ 1 := by
  have hT : ((1 : Matrix F F ℤ) + paleyCore F)ᵀ = (1 : Matrix F F ℤ) - paleyCore F := by
    rw [_root_.Matrix.transpose_add, _root_.Matrix.transpose_one,
      paleyCore_transpose_of_card_mod_four_eq_three hF4, sub_eq_add_neg]
  rw [hT]
  exact one_add_paleyCore_mul_one_sub_paleyCore hF4

end

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section

private lemma zmod5_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide

private lemma zmod5_two_pow_two_ne_one : (2 : ZMod 5) ^ (5 / 2) ≠ 1 := by decide

/-- Positive `[Nontrivial]` witness on `ZMod 7` (`7 % 4 = 3`): `paleyCore (ZMod 7)` is
skew-symmetric and of skew type, satisfies `Q * Qᵀ = 7 • 1 - J` and
`(1 + Q) * (1 - Q) = 8 • 1 - J`, and attains both `+1` and `-1` off the diagonal. -/
private theorem paleyCore_zmod_seven_witness :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    (paleyCore (ZMod 7))ᵀ = -paleyCore (ZMod 7) ∧
      IsSkewType (paleyCore (ZMod 7)) ∧
      paleyCore (ZMod 7) * (paleyCore (ZMod 7))ᵀ =
        (7 : ℤ) • 1 - (_root_.Matrix.of fun _ _ ↦ 1) ∧
      ((1 : Matrix (ZMod 7) (ZMod 7) ℤ) + paleyCore (ZMod 7)) *
        ((1 : Matrix (ZMod 7) (ZMod 7) ℤ) - paleyCore (ZMod 7)) =
        (8 : ℤ) • 1 - (_root_.Matrix.of fun _ _ ↦ 1) ∧
      paleyCore (ZMod 7) 1 0 = 1 ∧
      paleyCore (ZMod 7) 0 1 = -1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  have hmod : Fintype.card (ZMod 7) % 4 = 3 := by omega
  have hchar : ringChar (ZMod 7) ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_three hmod
  have hT := paleyCore_transpose_of_card_mod_four_eq_three hmod
  have hskew := isSkewType_paleyCore_of_card_mod_four_eq_three hmod
  have hgram : paleyCore (ZMod 7) * (paleyCore (ZMod 7))ᵀ =
      (7 : ℤ) • 1 - _root_.Matrix.of fun _ _ ↦ 1 := by
    simpa [hcard] using paleyCore_mul_transpose hchar
  have hshift : ((1 : Matrix (ZMod 7) (ZMod 7) ℤ) + paleyCore (ZMod 7)) *
      ((1 : Matrix (ZMod 7) (ZMod 7) ℤ) - paleyCore (ZMod 7)) =
      (8 : ℤ) • 1 - _root_.Matrix.of fun _ _ ↦ 1 := by
    have h := one_add_paleyCore_mul_one_sub_paleyCore hmod
    rw [hcard, show (((7 : ℕ) : ℤ) + 1) = 8 by norm_num] at h
    exact h
  have h10 : paleyCore (ZMod 7) 1 0 = 1 := by
    simp [paleyCore_apply]
  have h01 : paleyCore (ZMod 7) 0 1 = -1 := by
    have hentry := congrFun (congrFun hT 1) 0
    simpa [_root_.Matrix.transpose_apply, h10] using hentry
  exact ⟨hT, hskew, hgram, hshift, h10, h01⟩

/-- Sharpness `[Nontrivial]` witness on `ZMod 5` (`5 % 4 = 1`): `paleyCore (ZMod 5)` is symmetric
rather than skew-symmetric (`(paleyCore (ZMod 5))ᵀ ≠ -paleyCore (ZMod 5)` and
`¬ IsSkewType (paleyCore (ZMod 5))`), showing `|F| % 4 = 3` is sharp for skew-symmetry while
`Q * Qᵀ = 5 • 1 - J` still holds. -/
private theorem paleyCore_zmod_five_witness :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (paleyCore (ZMod 5))ᵀ = paleyCore (ZMod 5) ∧
      (paleyCore (ZMod 5))ᵀ ≠ -paleyCore (ZMod 5) ∧
      ¬ IsSkewType (paleyCore (ZMod 5)) ∧
      paleyCore (ZMod 5) * (paleyCore (ZMod 5))ᵀ =
        (5 : ℤ) • 1 - (_root_.Matrix.of fun _ _ ↦ 1) ∧
      paleyCore (ZMod 5) 1 0 = 1 ∧
      paleyCore (ZMod 5) 2 0 = -1 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hcard : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  have hmod : Fintype.card (ZMod 5) % 4 = 1 := by omega
  have hchar : ringChar (ZMod 5) ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one hmod
  have hT := paleyCore_transpose_of_card_mod_four_eq_one hmod
  have h10 : paleyCore (ZMod 5) 1 0 = 1 := by
    simp [paleyCore_apply]
  have hne : (paleyCore (ZMod 5))ᵀ ≠ -paleyCore (ZMod 5) := by
    intro h
    have h01 := congrFun (congrFun (hT.symm.trans h) 1) 0
    simp only [_root_.Matrix.neg_apply, h10] at h01
    omega
  have hnot : ¬ IsSkewType (paleyCore (ZMod 5)) :=
    not_isSkewType_paleyCore_of_card_mod_four_eq_one hmod
  have hgram : paleyCore (ZMod 5) * (paleyCore (ZMod 5))ᵀ =
      (5 : ℤ) • 1 - _root_.Matrix.of fun _ _ ↦ 1 := by
    simpa [hcard] using paleyCore_mul_transpose hchar
  have h20 : paleyCore (ZMod 5) 2 0 = -1 := by
    rw [paleyCore_apply, sub_zero,
      quadraticChar_eq_pow_of_char_ne_two hchar zmod5_two_ne_zero, hcard]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h zmod5_two_pow_two_ne_one
  exact ⟨hT, hne, hnot, hgram, h10, h20⟩

end

end Matrix

end PaperLib
