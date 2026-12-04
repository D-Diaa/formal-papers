/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.BlockReducibility
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.VargaIrreducibility
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Cogredient Equivalence, Block Cuts, and Metzler Exponential Positivity

This module develops cogredient matrix equivalence (`Matrix.IsCogredient`), permutation-matrix
and block-triangular characterizations of bipartition cuts (`Matrix.IsBlockCutReducible`),
bridges for `Matrix.IsCogredientIrreducible` (defined in
`PaperLib.LinearAlgebra.Matrix.BlockReducibility`) to quiver irreducibility
(`Matrix.IsIrreducible`), and strict entrywise positivity of the Metzler matrix exponential
`NormedSpace.exp (t • A)` for `t > 0`:

1. **Cogredient matrices**: `Matrix.IsCogredient A E` (existence of `e : m ≃ n` with
   `E = A.submatrix e.symm e.symm`), reflexive/symmetric/transitive equivalence laws, entrywise
   characterization (`Matrix.isCogredient_iff_exists_equiv`), equivalence with permutation-matrix
   conjugation `P * A * Pᵀ = E` for same-type matrices (`Matrix.isCogredient_iff_exists_permMatrix`)
   and general index types via unit-row permutation matrices
   (`Matrix.isCogredient_iff_exists_rowPermMatrix`), and invariance of entrywise nonnegativity,
   Metzler property, bipartition cut reducibility, determinant, trace, and powers.
2. **Bipartition cuts via cogredience and partitions**: equivalence of having a zero cross-cut
   `∃ I : Set m, I.Nonempty ∧ Iᶜ.Nonempty ∧ ∀ i ∈ I, ∀ j ∉ I, A i j = 0` with cogredience to
   nontrivial upper-right-zero block matrices `fromBlocks B 0 C D`, lower-left-zero block
   matrices `fromBlocks B C 0 D`, and permutation-matrix conjugation
   `P * A * Pᵀ = fromBlocks B 0 C D`.
3. **Bridges for `Matrix.IsCogredientReducible` and `Matrix.IsCogredientIrreducible`**:
   equivalence `A.IsCogredientReducible ↔ (Fintype.card m = 1 ∧ A = 0) ∨ ∃ s, ...`,
   invariance under cogredience, negation, and diagonal shifts on nontrivial index types,
   and `Fin 1` / `Fin 2` characterizations.
4. **Bridges to `Matrix.IsIrreducible` and `NormedSpace.exp`**:
   - For entrywise nonnegative matrices `hA : A.IsEntrywiseNonneg` on any nonempty finite index
     type (including `Fin 1`), `A.IsCogredientIrreducible ↔ A.IsIrreducible`
     (`Matrix.isCogredientIrreducible_iff_isIrreducible`).
   - Every cogredient-irreducible Metzler matrix on a nonempty finite index type satisfies
     `0 < NormedSpace.exp (t • A) i j` for all `t > 0` and all `i, j`
     (`Matrix.IsCogredientIrreducible.exp_smul_pos`).
   - Off-diagonal sign-flip equivalence (`Matrix.isCogredientIrreducible_neg_metzler_iff`) and
     concrete `Fin 1` and `Fin 2` positive and sharpness witnesses.

## Main declarations

* `Matrix.IsCogredient`, `Matrix.isCogredient_def`, `Matrix.isCogredient_iff`,
  `Matrix.isCogredient_iff_exists_equiv`, `Matrix.isCogredient_refl`, `Matrix.isCogredient_symm`,
  `Matrix.isCogredient_trans`, `Matrix.isCogredient_submatrix_self`,
  `Matrix.isCogredient_reindex_self`, `Matrix.isCogredient_iff_exists_permMatrix`,
  `Matrix.isCogredient_iff_exists_rowPermMatrix`, `Matrix.IsCogredient.det`,
  `Matrix.IsCogredient.trace`, `Matrix.IsCogredient.pow`, `Matrix.IsCogredient.isEntrywiseNonneg`,
  `Matrix.IsCogredient.isMetzler`, `Matrix.IsCogredient.isCogredientReducible`.
* `Matrix.exists_cut_iff_exists_cogredient_fromBlocks_zero₁₂`,
  `Matrix.exists_cut_iff_exists_cogredient_fromBlocks_zero₂₁`,
  `Matrix.exists_cut_iff_exists_permMatrix_fromBlocks_zero₁₂`.
* `Matrix.IsCogredientIrreducible.ne_zero_of_subsingleton`,
  `Matrix.isCogredientIrreducible_iff_ne_zero_of_subsingleton`,
  `Matrix.IsCogredient.isCogredientIrreducible`, `Matrix.isCogredientIrreducible_neg_iff`,
  `Matrix.isCogredientIrreducible_add_diagonal_iff_of_nontrivial`.
* `Matrix.isCogredientIrreducible_iff_isIrreducible`,
  `Matrix.IsCogredientIrreducible.isIrreducible_of_isEntrywiseNonneg`,
  `Matrix.IsCogredientIrreducible.exp_smul_pos`,
  `Matrix.isCogredientIrreducible_neg_metzler_iff`.
* `Matrix.isCogredientIrreducible_fin_one_iff`, `Matrix.isCogredientIrreducible_fin_two_iff`,
  `Matrix.exists_isCogredient_fin_two`, `Matrix.exists_isCogredientIrreducible_fin_two`,
  `Matrix.exists_not_isCogredientIrreducible_fin_one`,
  `Matrix.exists_not_isCogredientIrreducible_fin_two`.

## Formalization notes

None.
-/

@[expose] public section

open Equiv
open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Cogredient matrices and permutation-matrix conjugation -/

section Cogredient

section Basic

variable {m n p α : Type*}

/-- Two square matrices `A : Matrix m m α` and `E : Matrix n n α` are **cogredient** if `E` is
obtained from `A` by simultaneous row and column permutation along an equivalence `e : m ≃ n`,
namely `E = A.submatrix e.symm e.symm` (equivalently, `∀ i j, E (e i) (e j) = A i j`). -/
def IsCogredient (A : Matrix m m α) (E : Matrix n n α) : Prop :=
  ∃ e : m ≃ n, E = A.submatrix e.symm e.symm

/-- Definitional expansion of `Matrix.IsCogredient`. -/
theorem isCogredient_def (A : Matrix m m α) (E : Matrix n n α) :
    A.IsCogredient E ↔ ∃ e : m ≃ n, E = A.submatrix e.symm e.symm :=
  Iff.rfl

/-- Characterization of `Matrix.IsCogredient`. -/
@[grind =]
theorem isCogredient_iff {A : Matrix m m α} {E : Matrix n n α} :
    A.IsCogredient E ↔ ∃ e : m ≃ n, E = A.submatrix e.symm e.symm :=
  Iff.rfl

/-- Entrywise characterization of `Matrix.IsCogredient`: `A` is cogredient to `E` iff there exists
`e : m ≃ n` such that `E (e i) (e j) = A i j` for all `i, j`. -/
theorem isCogredient_iff_exists_equiv (A : Matrix m m α) (E : Matrix n n α) :
    A.IsCogredient E ↔ ∃ e : m ≃ n, ∀ i j : m, E (e i) (e j) = A i j := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e, fun i j ↦ by simp⟩
  · rintro ⟨e, he⟩
    refine ⟨e, ?_⟩
    ext i j
    simpa using he (e.symm i) (e.symm j)

/-- Reflexivity of cogredient equivalence. -/
@[simp]
theorem isCogredient_refl (A : Matrix m m α) : A.IsCogredient A :=
  ⟨Equiv.refl m, by ext i j; rfl⟩

/-- Symmetry of cogredient equivalence. -/
theorem IsCogredient.symm {A : Matrix m m α} {E : Matrix n n α} (h : A.IsCogredient E) :
    E.IsCogredient A := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨e.symm, ?_⟩
  ext i j
  simp

/-- Cogredient equivalence is symmetric. -/
theorem isCogredient_symm {A : Matrix m m α} {E : Matrix n n α} :
    A.IsCogredient E ↔ E.IsCogredient A :=
  ⟨IsCogredient.symm, IsCogredient.symm⟩

/-- Transitivity of cogredient equivalence. -/
theorem IsCogredient.trans {A : Matrix m m α} {B : Matrix n n α} {C : Matrix p p α}
    (hAB : A.IsCogredient B) (hBC : B.IsCogredient C) : A.IsCogredient C := by
  obtain ⟨e₁, rfl⟩ := hAB
  obtain ⟨e₂, rfl⟩ := hBC
  refine ⟨e₁.trans e₂, ?_⟩
  ext i j
  simp

/-- Simultaneous submatrix reindexing by an equivalence produces a cogredient matrix. -/
theorem isCogredient_submatrix_self (A : Matrix m m α) (e : n ≃ m) :
    A.IsCogredient (A.submatrix e e) :=
  ⟨e.symm, by ext i j; simp⟩

/-- `Matrix.reindex e e A` is cogredient to `A`. -/
theorem isCogredient_reindex_self (A : Matrix m m α) (e : m ≃ n) :
    A.IsCogredient (A.reindex e e) :=
  ⟨e, rfl⟩

/-- Transposition preserves cogredience. -/
theorem IsCogredient.transpose {A : Matrix m m α} {E : Matrix n n α} (h : A.IsCogredient E) :
    Aᵀ.IsCogredient Eᵀ := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e, rfl⟩

/-- Negation preserves cogredience. -/
theorem IsCogredient.neg [Neg α] {A : Matrix m m α} {E : Matrix n n α} (h : A.IsCogredient E) :
    (-A).IsCogredient (-E) := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e, rfl⟩

/-- Entrywise nonnegativity is invariant under cogredience. -/
theorem IsCogredient.isEntrywiseNonneg [LE α] [Zero α] {A : Matrix m m α} {E : Matrix n n α}
    (h : A.IsCogredient E) : A.IsEntrywiseNonneg ↔ E.IsEntrywiseNonneg := by
  obtain ⟨e, rfl⟩ := h
  constructor <;> intro hnn i j
  · exact hnn (e.symm i) (e.symm j)
  · simpa using hnn (e i) (e j)

/-- The Metzler property is invariant under cogredience. -/
theorem IsCogredient.isMetzler [LE α] [Zero α] {A : Matrix m m α} {E : Matrix n n α}
    (h : A.IsCogredient E) : A.IsMetzler ↔ E.IsMetzler := by
  obtain ⟨e, rfl⟩ := h
  constructor <;> intro hM i j hij
  · exact hM (e.symm i) (e.symm j) (fun heq ↦ hij (e.symm.injective heq))
  · simpa using hM (e i) (e j) (fun heq ↦ hij (e.injective heq))

end Basic

section PermutationConjugation

/-- For square matrices on the same finite index type `m`, `A` is cogredient to `E` if and only if
`E = P * A * Pᵀ` for a permutation matrix `P = σ.permMatrix R` (`σ : Equiv.Perm m`). -/
theorem isCogredient_iff_exists_permMatrix {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (A E : Matrix m m R) :
    A.IsCogredient E ↔ ∃ σ : Equiv.Perm m, σ.permMatrix R * A * (σ.permMatrix R)ᵀ = E := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨e.symm, ?_⟩
    rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, ← PEquiv.toMatrix_symm,
      ← Equiv.toPEquiv_symm, Equiv.symm_symm, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp
  · rintro ⟨σ, hE⟩
    refine ⟨σ.symm, ?_⟩
    rw [← hE, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, ← PEquiv.toMatrix_symm,
      ← Equiv.toPEquiv_symm, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp

/-- Rectangular permutation-matrix conjugation characterization of cogredience across arbitrary
finite index types `m` and `n`: `A : Matrix m m R` is cogredient to `E : Matrix n n R` if and
only if there exists an `n × m` matrix `P` whose rows and columns each contain a unique `1` (with
all other entries `0`) such that `P * A * Pᵀ = E`. -/
theorem isCogredient_iff_exists_rowPermMatrix {m n R : Type*} [Fintype m] [Finite n]
    [CommRing R] [Nontrivial R] (A : Matrix m m R) (E : Matrix n n R) :
    A.IsCogredient E ↔
      ∃ P : Matrix n m R,
        (∀ i : n, ∃ j : m, P i j = 1 ∧ ∀ j' : m, j' ≠ j → P i j' = 0) ∧
        (∀ j : m, ∃ i : n, P i j = 1 ∧ ∀ i' : n, i' ≠ i → P i' j = 0) ∧
        P * A * Pᵀ = E := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨e.symm.toPEquiv.toMatrix, ?_, ?_, ?_⟩
    · intro i
      refine ⟨e.symm i, ?_, fun j' hj' ↦ ?_⟩
      · simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      · simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hj'.symm]
    · intro j
      refine ⟨e j, ?_, fun i' hi' ↦ ?_⟩
      · simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      · have hne : e.symm i' ≠ j := fun h ↦ hi' (e.symm_apply_eq.mp h)
        simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
    · rw [PEquiv.toMatrix_toPEquiv_mul, ← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm,
        Equiv.symm_symm, PEquiv.mul_toMatrix_toPEquiv]
      ext i j
      simp
  · rintro ⟨P, hrow, hcol, hE⟩
    choose f hf1 hf0 using hrow
    choose g hg1 hg0 using hcol
    have hgf : ∀ i : n, g (f i) = i := fun i ↦ by
      by_contra hne
      exact one_ne_zero (α := R) ((hf1 i).symm.trans (hg0 (f i) i (Ne.symm hne)))
    have hfg : ∀ j : m, f (g j) = j := fun j ↦ by
      by_contra hne
      exact one_ne_zero (α := R) ((hg1 j).symm.trans (hf0 (g j) j (Ne.symm hne)))
    let e : m ≃ n := ⟨g, f, hfg, hgf⟩
    refine ⟨e, ?_⟩
    have hP : P = e.symm.toPEquiv.toMatrix := by
      ext i j
      simp only [e, Equiv.coe_fn_symm_mk, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq]
      split_ifs with hij
      · subst hij; exact hf1 i
      · exact hf0 i j (Ne.symm hij)
    rw [hP, PEquiv.toMatrix_toPEquiv_mul, ← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm,
      Equiv.symm_symm, PEquiv.mul_toMatrix_toPEquiv] at hE
    rw [← hE]
    ext i j
    simp

/-- Cogredient matrices have equal determinants. -/
theorem IsCogredient.det {m n α : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing α] {A : Matrix m m α} {E : Matrix n n α} (h : A.IsCogredient E) : A.det = E.det := by
  obtain ⟨e, rfl⟩ := h
  exact (det_submatrix_equiv_self e.symm A).symm

/-- Cogredient matrices have equal traces. -/
theorem IsCogredient.trace {m n α : Type*} [Fintype m] [Fintype n] [AddCommMonoid α]
    {A : Matrix m m α} {E : Matrix n n α} (h : A.IsCogredient E) : A.trace = E.trace := by
  obtain ⟨e, rfl⟩ := h
  simp only [Matrix.trace, Matrix.diag]
  exact (e.symm.sum_comp fun i ↦ A i i).symm

/-- Powers preserve cogredience along the same equivalence. -/
theorem IsCogredient.pow {m n α : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Semiring α] {A : Matrix m m α} {E : Matrix n n α} (h : A.IsCogredient E) (k : ℕ) :
    (A ^ k).IsCogredient (E ^ k) := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨e, ?_⟩
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, submatrix_mul_equiv]

/-- Cogredient irreducibility is invariant under cogredience (also restated in Section 3). -/
theorem IsCogredient.isCogredientReducible {m n α : Type*} [Fintype m] [Fintype n] [Zero α]
    {A : Matrix m m α} {E : Matrix n n α} (h : A.IsCogredient E) :
    A.IsCogredientReducible ↔ E.IsCogredientReducible := by
  obtain ⟨e, rfl⟩ := h
  exact (isCogredientReducible_submatrix_equiv_iff A e.symm).symm

end PermutationConjugation

end Cogredient

/-! ### 2. Zero-cut bipartitions and cogredient block forms -/

section BlockReducibleCogredient

/-- A finite square matrix `A` admits a zero cross-cut `(I, Iᶜ)` (with `I` and `Iᶜ` nonempty)
if and only if `A` is cogredient to a nontrivial `2 × 2` block matrix
`Matrix.fromBlocks B 0 C D` with zero upper-right block (`B` and `D` square on nonempty index
types). -/
theorem exists_cut_iff_exists_cogredient_fromBlocks_zero₁₂.{u, v}
    {m : Type u} {α : Type v} [Zero α] (A : Matrix m m α) :
    (∃ I : Set m, I.Nonempty ∧ I ≠ Set.univ ∧ ∀ i ∈ I, ∀ j ∉ I, A i j = 0) ↔
      ∃ (p q : Type u), Nonempty p ∧ Nonempty q ∧
        ∃ (B : Matrix p p α) (C : Matrix q p α) (D : Matrix q q α),
          A.IsCogredient (fromBlocks B 0 C D) := by
  classical
  constructor
  · rintro ⟨I, ⟨i₀, hi₀⟩, hne, hzero⟩
    have hIc : Iᶜ.Nonempty := Set.nonempty_compl.mpr hne
    obtain ⟨j₀, hj₀⟩ := hIc
    let p := {x : m // x ∈ I}
    let q := {x : m // x ∉ I}
    let e : m ≃ p ⊕ q :=
      { toFun := fun x ↦ if hx : x ∈ I then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun x ↦ by by_cases hx : x ∈ I <;> simp [hx]
        right_inv := fun z ↦ by rcases z with ⟨x, hx⟩ | ⟨x, hx⟩ <;> simp [hx] }
    refine ⟨p, q, ⟨⟨i₀, hi₀⟩⟩, ⟨⟨j₀, hj₀⟩⟩,
      A.submatrix Subtype.val Subtype.val,
      A.submatrix Subtype.val Subtype.val,
      A.submatrix Subtype.val Subtype.val, e, ?_⟩
    ext (r | r) (c | c)
    · simp [e]
    · simp [e, (hzero r.1 r.2 c.1 c.2).symm]
    · simp [e]
    · simp [e]
  · rintro ⟨p, q, ⟨i₀⟩, ⟨j₀⟩, B, C, D, e, heq⟩
    let I : Set m := {x : m | (e x).isLeft}
    have hI : I.Nonempty := ⟨e.symm (Sum.inl i₀), by simp [I]⟩
    have hIc : Iᶜ.Nonempty := ⟨e.symm (Sum.inr j₀), by simp [I]⟩
    refine ⟨I, hI, Set.nonempty_compl.mp hIc, fun i hi j hj ↦ ?_⟩
    cases hei : e i with
    | inr b =>
      have : (e i).isLeft := hi
      simp [hei] at this
    | inl a =>
      cases hej : e j with
      | inl b =>
        have : ¬ (e j).isLeft := hj
        simp [hej] at this
      | inr b =>
        have hi_eq : e.symm (Sum.inl a) = i := by rw [← hei, e.symm_apply_apply]
        have hj_eq : e.symm (Sum.inr b) = j := by rw [← hej, e.symm_apply_apply]
        have hblock := congr_fun₂ heq (Sum.inl a) (Sum.inr b)
        simpa [hi_eq, hj_eq] using hblock.symm

/-- A finite square matrix `A` admits a zero cross-cut `(I, Iᶜ)` (with `I` and `I ≠ univ`)
if and only if `A` is cogredient to a nontrivial `2 × 2` block matrix
`Matrix.fromBlocks B C 0 D` with zero lower-left block (`B` and `D` square on nonempty index
types). -/
theorem exists_cut_iff_exists_cogredient_fromBlocks_zero₂₁.{u, v}
    {m : Type u} {α : Type v} [Zero α] (A : Matrix m m α) :
    (∃ I : Set m, I.Nonempty ∧ I ≠ Set.univ ∧ ∀ i ∈ I, ∀ j ∉ I, A i j = 0) ↔
      ∃ (p q : Type u), Nonempty p ∧ Nonempty q ∧
        ∃ (B : Matrix p p α) (C : Matrix p q α) (D : Matrix q q α),
          A.IsCogredient (fromBlocks B C 0 D) := by
  rw [exists_cut_iff_exists_cogredient_fromBlocks_zero₁₂]
  constructor
  · rintro ⟨p, q, hp, hq, B, C, D, e, heq⟩
    refine ⟨q, p, hq, hp, D, C, B, e.trans (Equiv.sumComm p q), ?_⟩
    ext (r | r) (c | c)
    · simpa using congr_fun₂ heq (Sum.inr r) (Sum.inr c)
    · simpa using congr_fun₂ heq (Sum.inr r) (Sum.inl c)
    · simpa using congr_fun₂ heq (Sum.inl r) (Sum.inr c)
    · simpa using congr_fun₂ heq (Sum.inl r) (Sum.inl c)
  · rintro ⟨p, q, hp, hq, B, C, D, e, heq⟩
    refine ⟨q, p, hq, hp, D, C, B, e.trans (Equiv.sumComm p q), ?_⟩
    ext (r | r) (c | c)
    · simpa using congr_fun₂ heq (Sum.inr r) (Sum.inr c)
    · simpa using congr_fun₂ heq (Sum.inr r) (Sum.inl c)
    · simpa using congr_fun₂ heq (Sum.inl r) (Sum.inr c)
    · simpa using congr_fun₂ heq (Sum.inl r) (Sum.inl c)

/-- Permutation-matrix conjugation characterization of a zero cross-cut: `A` admits a zero
cross-cut `(I, Iᶜ)` (`I.Nonempty` and `I ≠ Set.univ`) if and only if there exist nonempty index
types `p, q` and a row/column-unit permutation matrix `P : Matrix (p ⊕ q) m R` such that
`P * A * Pᵀ = Matrix.fromBlocks B 0 C D`. -/
theorem exists_cut_iff_exists_permMatrix_fromBlocks_zero₁₂.{u, v}
    {m : Type u} {R : Type v} [Fintype m] [CommRing R] [Nontrivial R]
    (A : Matrix m m R) :
    (∃ I : Set m, I.Nonempty ∧ I ≠ Set.univ ∧ ∀ i ∈ I, ∀ j ∉ I, A i j = 0) ↔
      ∃ (p q : Type u) (_ : Fintype p) (_ : Fintype q) (_ : DecidableEq p) (_ : DecidableEq q),
        Nonempty p ∧ Nonempty q ∧
        ∃ (P : Matrix (p ⊕ q) m R) (B : Matrix p p R) (C : Matrix q p R) (D : Matrix q q R),
          (∀ i : p ⊕ q, ∃ j : m, P i j = 1 ∧ ∀ j' : m, j' ≠ j → P i j' = 0) ∧
          (∀ j : m, ∃ i : p ⊕ q, P i j = 1 ∧ ∀ i' : p ⊕ q, i' ≠ i → P i' j = 0) ∧
          P * A * Pᵀ = fromBlocks B 0 C D := by
  classical
  rw [exists_cut_iff_exists_cogredient_fromBlocks_zero₁₂]
  constructor
  · rintro ⟨p, q, hp, hq, B, C, D, e, heq⟩
    have _ : Finite (p ⊕ q) := Finite.of_equiv m e
    have _ : Finite p := Finite.of_injective (Sum.inl : p → p ⊕ q) Sum.inl_injective
    have _ : Finite q := Finite.of_injective (Sum.inr : q → p ⊕ q) Sum.inr_injective
    let _ : Fintype p := Fintype.ofFinite p
    let _ : Fintype q := Fintype.ofFinite q
    obtain ⟨P, hrow, hcol, hmul⟩ :=
      (isCogredient_iff_exists_rowPermMatrix A (fromBlocks B 0 C D)).mp ⟨e, heq⟩
    exact ⟨p, q, inferInstance, inferInstance, inferInstance, inferInstance, hp, hq,
      P, B, C, D, hrow, hcol, hmul⟩
  · rintro ⟨p, q, _, _, _, _, hp, hq, P, B, C, D, hrow, hcol, hmul⟩
    exact ⟨p, q, hp, hq, B, C, D,
      (isCogredient_iff_exists_rowPermMatrix A (fromBlocks B 0 C D)).mpr
        ⟨P, hrow, hcol, hmul⟩⟩

/-- Block lower-triangular form characterization of `Matrix.IsCogredientReducible`: `A` is
cogredient-reducible if and only if either `Fintype.card m = 1 ∧ A = 0` or `A` is cogredient to
a nontrivial `2 × 2` block lower-triangular matrix `Matrix.fromBlocks B 0 C D`. -/
theorem isCogredientReducible_iff_card_eq_one_or_cogredient_fromBlocks_zero₁₂.{u, v}
    {m : Type u} {α : Type v} [Fintype m] [Zero α] (A : Matrix m m α) :
    A.IsCogredientReducible ↔
      (Fintype.card m = 1 ∧ A = 0) ∨
        ∃ (p q : Type u), Nonempty p ∧ Nonempty q ∧
          ∃ (B : Matrix p p α) (C : Matrix q p α) (D : Matrix q q α),
            A.IsCogredient (fromBlocks B 0 C D) := by
  rw [isCogredientReducible_iff, exists_cut_iff_exists_cogredient_fromBlocks_zero₁₂]

end BlockReducibleCogredient

/-! ### 3. Bridges and invariance for `Matrix.IsCogredientIrreducible` -/

section CogredientIrreducible

section Basic

variable {m n α : Type*} [Fintype m] [Zero α]

/-- On a nonempty `Subsingleton` index type, a cogredient-irreducible matrix is nonzero. -/
theorem IsCogredientIrreducible.ne_zero_of_subsingleton [Nonempty m] [Subsingleton m]
    {A : Matrix m m α} (hA : A.IsCogredientIrreducible) : A ≠ 0 := by
  have hcard : Fintype.card m = 1 := Fintype.card_eq_one_iff.mpr
    (let ⟨x⟩ := ‹Nonempty m›; ⟨x, fun y ↦ Subsingleton.elim y x⟩)
  rw [isCogredientIrreducible_iff, isCogredientReducible_card_eq_one_iff hcard] at hA
  exact hA

/-- On a `Subsingleton` nonempty index type, `Matrix.IsCogredientIrreducible` holds iff `A ≠ 0`. -/
theorem isCogredientIrreducible_iff_ne_zero_of_subsingleton [Nonempty m] [Subsingleton m]
    (A : Matrix m m α) : A.IsCogredientIrreducible ↔ A ≠ 0 := by
  have hcard : Fintype.card m = 1 := Fintype.card_eq_one_iff.mpr
    (let ⟨x⟩ := ‹Nonempty m›; ⟨x, fun y ↦ Subsingleton.elim y x⟩)
  rw [isCogredientIrreducible_iff, isCogredientReducible_card_eq_one_iff hcard]

/-- Invariance of `Matrix.IsCogredientIrreducible` under cogredience. -/
theorem IsCogredient.isCogredientIrreducible [Fintype n] {A : Matrix m m α} {E : Matrix n n α}
    (h : A.IsCogredient E) : A.IsCogredientIrreducible ↔ E.IsCogredientIrreducible := by
  obtain ⟨e, rfl⟩ := h
  exact (isCogredientIrreducible_submatrix_equiv_iff A e.symm).symm

/-- Negation preserves and reflects cogredient irreducibility. -/
theorem isCogredientIrreducible_neg_iff {R : Type*} [SubtractionMonoid R]
    (A : Matrix m m R) : (-A).IsCogredientIrreducible ↔ A.IsCogredientIrreducible := by
  rw [isCogredientIrreducible_iff, isCogredientIrreducible_iff,
    isCogredientReducible_iff, isCogredientReducible_iff]
  refine not_congr (or_congr ?_ ?_)
  · refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext i j; have := congr_fun₂ h i j; simpa using this
    · ext i j; have := congr_fun₂ h i j; simpa using this
  · simp only [Matrix.neg_apply, neg_eq_zero]

/-- On a nontrivial finite index type, adding any diagonal matrix preserves cogredient
irreducibility. -/
theorem isCogredientIrreducible_add_diagonal_iff_of_nontrivial {R : Type*} [Nontrivial m]
    [DecidableEq m] [AddZeroClass R] (A : Matrix m m R) (d : m → R) :
    (A + Matrix.diagonal d).IsCogredientIrreducible ↔ A.IsCogredientIrreducible := by
  have hcard : 2 ≤ Fintype.card m := Fintype.one_lt_card
  rw [isCogredientIrreducible_iff, isCogredientIrreducible_iff,
    isCogredientReducible_iff, isCogredientReducible_iff]
  have hn1 : Fintype.card m ≠ 1 := by omega
  simp only [hn1, false_and, false_or]
  refine not_congr (exists_congr fun I ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
  refine forall₂_congr fun i _ ↦ forall₂_congr fun j _ ↦ ?_
  have hij : i ≠ j := fun h ↦ by subst h; rename_i hi hj; exact hj hi
  simp [Matrix.diagonal_apply_ne _ hij]

end Basic

/-! ### 4. Bridges to `Matrix.IsIrreducible` and `NormedSpace.exp` -/

section Bridges

variable {m R : Type*} [Fintype m]

section OrderedRing

variable [Ring R] [LinearOrder R]

omit [Fintype m] in
private lemma ne_zero_of_isIrreducible_of_subsingleton [Nonempty m] [Subsingleton m]
    {A : Matrix m m R} (hA : A.IsIrreducible) : A ≠ 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  obtain ⟨p, hp⟩ := hA.connected i₀ i₀
  cases p with
  | nil => simp at hp
  | @cons b _ q e =>
    have hb : b = i₀ := Subsingleton.elim b i₀
    have hpos : 0 < A i₀ i₀ := hb ▸ e.down
    intro hzero
    have h00 : A i₀ i₀ = 0 := congr_fun₂ hzero i₀ i₀
    exact hpos.ne' h00

private lemma isCogredientIrreducible_of_isIrreducible_nontrivial [Nontrivial m]
    {A : Matrix m m R} (hA : A.IsIrreducible) : A.IsCogredientIrreducible := by
  have hcard : 2 ≤ Fintype.card m := Fintype.one_lt_card
  rw [isCogredientIrreducible_iff, isCogredientReducible_iff]
  have hn1 : Fintype.card m ≠ 1 := by omega
  rintro (⟨h1, _⟩ | ⟨I, ⟨i₀, hi₀⟩, hnu, hzero⟩)
  · exact hn1 h1
  · have hIc : Iᶜ.Nonempty := Set.nonempty_compl.mpr hnu
    obtain ⟨j₀, hj₀⟩ := hIc
    obtain ⟨p, _⟩ := hA.connected i₀ j₀
    have hreach : ∀ {u v : m}, @Quiver.Path m (toQuiver A) u v → u ∈ I → v ∈ I := by
      intro u v p hu
      induction p with
      | nil => exact hu
      | @cons b c q e ih =>
        have hb : b ∈ I := ih
        by_contra hc
        exact (ne_of_gt e.down) (hzero b hb c hc)
    exact hj₀ (hreach p hi₀)

private lemma isIrreducible_of_isCogredientIrreducible_nonneg [Nonempty m] {A : Matrix m m R}
    (hA : A.IsEntrywiseNonneg) (hI : A.IsCogredientIrreducible) : A.IsIrreducible := by
  let _ : Quiver m := toQuiver A
  refine ⟨hA.apply, fun i j ↦ ?_⟩
  rcases subsingleton_or_nontrivial m with hsub | hnt
  · obtain ⟨i₀⟩ := ‹Nonempty m›
    have hne := hI.ne_zero_of_subsingleton
    have hi0 : A i₀ i₀ ≠ 0 := fun h0 ↦ hne <| by
      ext a b
      rw [Subsingleton.elim a i₀, Subsingleton.elim b i₀]
      exact h0
    have hpos : 0 < A i₀ i₀ := lt_of_le_of_ne (hA.apply i₀ i₀) hi0.symm
    rw [Subsingleton.elim i i₀, Subsingleton.elim j i₀]
    exact ⟨@Quiver.Hom.toPath m (toQuiver A) i₀ i₀ (PLift.up hpos), by simp⟩
  · have htr : Relation.TransGen A.nonzeroSupportDigraph.Adj i j :=
      (isCogredientIrreducible_iff_forall_transGen A).mp hI i j
    suffices ∀ u v : m, Relation.TransGen A.nonzeroSupportDigraph.Adj u v →
        ∃ p : @Quiver.Path m (toQuiver A) u v, 0 < p.length from this i j htr
    intro u v huv
    induction huv with
    | single hadj =>
      rename_i b
      have hne : A u b ≠ 0 := (nonzeroSupportDigraph_adj A u b).mp hadj
      have hpos : 0 < A u b := lt_of_le_of_ne (hA.apply u b) hne.symm
      exact ⟨@Quiver.Hom.toPath m (toQuiver A) u b (PLift.up hpos), by simp⟩
    | @tail b c _ hbc ih =>
      obtain ⟨p, hp⟩ := ih
      have hne : A b c ≠ 0 := (nonzeroSupportDigraph_adj A b c).mp hbc
      have hpos : 0 < A b c := lt_of_le_of_ne (hA.apply b c) hne.symm
      exact ⟨@Quiver.Path.cons m (toQuiver A) _ _ _ p (PLift.up hpos), by simp⟩

/-- On any nonempty finite index type (including `Fin 1`), an entrywise nonnegative matrix `A`
is cogredient-irreducible if and only if `A.IsIrreducible`. -/
theorem isCogredientIrreducible_iff_isIrreducible [Nonempty m] {A : Matrix m m R}
    (hA : A.IsEntrywiseNonneg) :
    A.IsCogredientIrreducible ↔ A.IsIrreducible := by
  rcases subsingleton_or_nontrivial m with hsub | hnt
  · rw [isCogredientIrreducible_iff_ne_zero_of_subsingleton]
    refine ⟨fun hne ↦ isIrreducible_of_isCogredientIrreducible_nonneg hA
        ((isCogredientIrreducible_iff_ne_zero_of_subsingleton A).mpr hne),
      ne_zero_of_isIrreducible_of_subsingleton⟩
  · exact ⟨isIrreducible_of_isCogredientIrreducible_nonneg hA,
      isCogredientIrreducible_of_isIrreducible_nontrivial⟩

/-- On a nonempty finite index type, every entrywise nonnegative cogredient-irreducible matrix is
`Matrix.IsIrreducible`. -/
theorem IsCogredientIrreducible.isIrreducible_of_isEntrywiseNonneg [Nonempty m] {A : Matrix m m R}
    (hA : A.IsEntrywiseNonneg) (hI : A.IsCogredientIrreducible) : A.IsIrreducible :=
  (isCogredientIrreducible_iff_isIrreducible hA).mp hI

end OrderedRing

section ExponentialPositivity

variable [DecidableEq m]

private lemma exp_smul_pos_of_nonneg_of_isIrreducible
    {B : Matrix m m ℝ} (hBnn : B.IsEntrywiseNonneg)
    (hBirr : B.IsIrreducible) {t : ℝ} (ht : 0 < t) (i j : m) :
    0 < NormedSpace.exp (t • B) i j := by
  obtain ⟨k, hk_pos, hk_pow⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos hBnn.apply).mp hBirr i j
  have hk_term_pos : 0 < ((k.factorial : ℝ)⁻¹ • (t • B) ^ k) i j := by
    rw [Matrix.smul_apply, smul_eq_mul, smul_pow, Matrix.smul_apply, smul_eq_mul]
    have hfac : 0 < (k.factorial : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
    have htk : 0 < t ^ k := pow_pos ht k
    exact mul_pos hfac (mul_pos htk hk_pow)
  have hpow_nn : ∀ r : ℕ, (((r.factorial : ℝ)⁻¹ • (t • B) ^ r)).IsEntrywiseNonneg := fun r ↦
    ((hBnn.smul ht.le).pow r).smul (inv_nonneg.mpr (Nat.cast_nonneg _))
  open scoped Matrix.Norms.Operator in
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hsum : Summable (fun r : ℕ ↦ (r.factorial : ℝ)⁻¹ • (t • B) ^ r) :=
    (NormedSpace.expSeries_summable (𝕂 := ℝ) (t • B)).congr fun r ↦ by
      rw [NormedSpace.expSeries_apply_eq]
  have heval : (∑' r : ℕ, (r.factorial : ℝ)⁻¹ • (t • B) ^ r) i j =
      ∑' r : ℕ, ((r.factorial : ℝ)⁻¹ • (t • B) ^ r) i j := by
    let evalAdd : Matrix m m ℝ →+ ℝ :=
      { toFun := fun M ↦ M i j
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    exact (hsum.hasSum.map evalAdd (continuous_apply_apply i j)).tsum_eq.symm
  have hsum_entry : Summable (fun r : ℕ ↦ ((r.factorial : ℝ)⁻¹ • (t • B) ^ r) i j) := by
    let evalAdd : Matrix m m ℝ →+ ℝ :=
      { toFun := fun M ↦ M i j
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    exact (hsum.hasSum.map evalAdd (continuous_apply_apply i j)).summable
  rw [heval]
  exact lt_of_lt_of_le hk_term_pos
    (hsum_entry.le_tsum k fun r _ ↦ (hpow_nn r).apply i j)

/-- For any cogredient-irreducible Metzler real matrix `A` (including `1 × 1` nonzero matrices and
all `n × n` irreducible Metzler matrices with `n ≥ 2`) and any `t > 0`, every entry of
`NormedSpace.exp (t • A)` is strictly positive. -/
theorem IsCogredientIrreducible.exp_smul_pos {A : Matrix m m ℝ}
    (hM : A.IsMetzler) (hI : A.IsCogredientIrreducible) {t : ℝ} (ht : 0 < t) (i j : m) :
    0 < NormedSpace.exp (t • A) i j := by
  have _ : Nonempty m := ⟨i⟩
  let α : ℝ := 1 + ∑ l : m, max (-A l l) 0
  let B : Matrix m m ℝ := A + α • (1 : Matrix m m ℝ)
  have hdiag : ∀ l, 0 < B l l := fun l ↦ by
    have hterm : -A l l ≤ ∑ k : m, max (-A k k) 0 :=
      (le_max_left _ _).trans <|
        Finset.single_le_sum (fun k _ ↦ le_max_right (-A k k) 0) (Finset.mem_univ l)
    simp only [B, α, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one]
    linarith [zero_lt_one (α := ℝ)]
  have hBnn : B.IsEntrywiseNonneg := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; exact (hdiag a).le
    · simpa [B, hab] using hM.offDiag hab
  have hBirr : B.IsIrreducible := by
    rcases subsingleton_or_nontrivial m with hsub | hnt
    · refine (isCogredientIrreducible_iff_isIrreducible hBnn).mp ?_
      rw [isCogredientIrreducible_iff_ne_zero_of_subsingleton]
      intro h0
      have h00 : B i i = 0 := congr_fun₂ h0 i i
      exact (hdiag i).ne' h00
    · refine (isCogredientIrreducible_iff_isIrreducible hBnn).mp ?_
      have hB_eq : B = A + Matrix.diagonal (fun _ ↦ α) := by
        ext a b; by_cases hab : a = b <;> simp [B, hab]
      rw [hB_eq, isCogredientIrreducible_add_diagonal_iff_of_nontrivial]
      exact hI
  have hB_exp_pos : 0 < NormedSpace.exp (t • B) i j :=
    exp_smul_pos_of_nonneg_of_isIrreducible hBnn hBirr ht i j
  have hsplit : t • B = t • A + (t * α) • (1 : Matrix m m ℝ) := by
    simp [B, smul_add, smul_smul]
  have hcomm : Commute (t • A) ((t * α) • (1 : Matrix m m ℝ)) :=
    (Commute.one_right (t • A)).smul_right (t * α)
  have hexp_mul : NormedSpace.exp (t • B) i j =
      Real.exp (t * α) * NormedSpace.exp (t • A) i j := by
    have hexp_mat : NormedSpace.exp (t • B) =
        Real.exp (t * α) • NormedSpace.exp (t • A) := by
      open scoped Matrix.Norms.Operator in
      calc NormedSpace.exp (t • B)
          = NormedSpace.exp (t • A + (t * α) • (1 : Matrix m m ℝ)) := by rw [hsplit]
        _ = NormedSpace.exp (t • A) * NormedSpace.exp ((t * α) • (1 : Matrix m m ℝ)) :=
            NormedSpace.exp_add_of_commute hcomm
        _ = NormedSpace.exp (t • A) * (Real.exp (t * α) • (1 : Matrix m m ℝ)) := by
            rw [Matrix.exp_smul_one]
        _ = Real.exp (t * α) • NormedSpace.exp (t • A) := by
            rw [Matrix.mul_smul, Matrix.mul_one]
    rw [hexp_mat, Matrix.smul_apply, smul_eq_mul]
  rw [hexp_mul] at hB_exp_pos
  exact pos_of_mul_pos_right hB_exp_pos (Real.exp_pos _).le

/-- When `-A` is Metzler (e.g. off-diagonal entries of `A` are nonpositive),
`(-A).IsCogredientIrreducible` holds if and only if `A.IsCogredientIrreducible`, and
`NormedSpace.exp (t • (-A))` has strictly positive entries for all `t > 0`. -/
theorem isCogredientIrreducible_neg_metzler_iff {A : Matrix m m ℝ}
    (hnegM : (-A).IsMetzler) (hI : A.IsCogredientIrreducible) {t : ℝ} (ht : 0 < t) (i j : m) :
    (-A).IsCogredientIrreducible ∧ 0 < NormedSpace.exp (t • (-A)) i j := by
  have hnegI : (-A).IsCogredientIrreducible := (isCogredientIrreducible_neg_iff A).mpr hI
  exact ⟨hnegI, hnegI.exp_smul_pos hnegM ht i j⟩

end ExponentialPositivity

end Bridges

/-! ### 5. `Fin 1`, `Fin 2` characterizations, and sharpness witnesses -/

section ConcreteWitnesses

/-- A `1 × 1` matrix `A : Matrix (Fin 1) (Fin 1) α` is cogredient-irreducible if and only if its
sole entry `A 0 0` is nonzero. -/
theorem isCogredientIrreducible_fin_one_iff {α : Type*} [Zero α]
    (A : Matrix (Fin 1) (Fin 1) α) : A.IsCogredientIrreducible ↔ A 0 0 ≠ 0 := by
  rw [isCogredientIrreducible_iff_ne_zero_of_subsingleton]
  constructor
  · intro hne h00
    apply hne
    ext i j
    fin_cases i
    fin_cases j
    exact h00
  · intro h00 hzero
    apply h00
    simpa using congr_fun₂ hzero 0 0

/-- A `2 × 2` matrix `A : Matrix (Fin 2) (Fin 2) α` is cogredient-irreducible if and only if both
off-diagonal entries `A 0 1` and `A 1 0` are nonzero. -/
theorem isCogredientIrreducible_fin_two_iff {α : Type*} [Zero α]
    (A : Matrix (Fin 2) (Fin 2) α) :
    A.IsCogredientIrreducible ↔ A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 := by
  rw [isCogredientIrreducible_iff, isCogredientReducible_iff]
  have hne1 : Fintype.card (Fin 2) ≠ 1 := by simp
  simp only [hne1, false_and, false_or]
  constructor
  · intro hnot
    constructor
    · intro h01
      refine hnot ⟨{0}, ⟨0, rfl⟩, fun huniv ↦ by
        have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := huniv ▸ Set.mem_univ 1
        simp at h1, fun i hi j hj ↦ ?_⟩
      obtain rfl : i = 0 := hi
      have hj' : j ≠ 0 := hj
      obtain rfl : j = 1 := by omega
      exact h01
    · intro h10
      refine hnot ⟨{1}, ⟨1, rfl⟩, fun huniv ↦ by
        have h0 : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := huniv ▸ Set.mem_univ 0
        simp at h0, fun i hi j hj ↦ ?_⟩
      obtain rfl : i = 1 := hi
      have hj' : j ≠ 1 := hj
      obtain rfl : j = 0 := by omega
      exact h10
  · rintro ⟨h01, h10⟩ ⟨I, ⟨i₀, hi₀⟩, hnu, hzero⟩
    obtain ⟨j₀, hj₀⟩ := Set.nonempty_compl.mpr hnu
    have h0 := hzero i₀ hi₀ j₀ hj₀
    rcases Fin.exists_fin_two.mp ⟨i₀, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j₀, rfl⟩ with rfl | rfl <;> simp_all

/-- Concrete `2 × 2` cogredience witness: swapping indices conjugates `![![1, 2], ![0, 3]]` to
`![![3, 0], ![2, 1]]` via a permutation matrix. -/
theorem exists_isCogredient_fin_two :
    ∃ A E : Matrix (Fin 2) (Fin 2) ℝ,
      A ≠ E ∧ A.IsCogredient E ∧ E.IsCogredientReducible ∧ ¬ A.IsCogredientIrreducible := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![0, 3]]
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 0], ![2, 1]]
  have hne : A ≠ E := fun h ↦ by
    have h00 : (1 : ℝ) = 3 := by simpa [A, E] using congr_fun₂ h 0 0
    norm_num at h00
  have hcog : A.IsCogredient E := by
    refine ⟨Equiv.swap (0 : Fin 2) 1, ?_⟩
    ext i j
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp [A, E]
  have hnot : ¬ A.IsCogredientIrreducible := by
    rw [isCogredientIrreducible_fin_two_iff]
    norm_num [A]
  have hred : E.IsCogredientReducible := by
    rw [isCogredientReducible_iff]
    right
    refine ⟨{0}, ⟨0, rfl⟩, fun huniv ↦ by
      have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := huniv ▸ Set.mem_univ 1
      simp at h1, fun i hi j hj ↦ ?_⟩
    obtain rfl : i = 0 := hi
    have hj' : j ≠ 0 := hj
    obtain rfl : j = 1 := by omega
    simp [E]
  exact ⟨A, E, hne, hcog, hred, hnot⟩

/-- Positive intended-domain witness: a `2 × 2` cogredient-irreducible Metzler matrix with
negative diagonal entries has strictly positive exponential `NormedSpace.exp (t • A)` for
all `t > 0`. -/
theorem exists_isCogredientIrreducible_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsMetzler ∧ A.IsCogredientIrreducible ∧ ¬ A.IsEntrywiseNonneg ∧
        ∀ t : ℝ, 0 < t → ∀ i j : Fin 2, 0 < NormedSpace.exp (t • A) i j := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-3 : ℝ), 2], ![1, -2]]
  have hM : A.IsMetzler := by
    intro i j hij
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp_all [A]
  have hI : A.IsCogredientIrreducible := by
    rw [isCogredientIrreducible_fin_two_iff]
    norm_num [A]
  have hnn : ¬ A.IsEntrywiseNonneg := fun h ↦ by
    have h00 : (0 : ℝ) ≤ -3 := by simpa [A] using h 0 0
    linarith
  exact ⟨A, hM, hI, hnn, fun t ht i j ↦ hI.exp_smul_pos hM ht i j⟩

/-- Sharpness witness for `1 × 1` matrices: `(0 : Matrix (Fin 1) (Fin 1) ℝ)` satisfies
`(1 + 0)^1 > 0` (every shift `1 + A` is positive), yet fails both `Matrix.IsIrreducible` (as
`IsSStronglyConnected` requires a positive-length path) and `Matrix.IsCogredientIrreducible`. -/
theorem exists_not_isCogredientIrreducible_fin_one :
    ∃ A : Matrix (Fin 1) (Fin 1) ℝ,
      A.IsEntrywiseNonneg ∧ (∀ i j : Fin 1, 0 < ((1 : Matrix (Fin 1) (Fin 1) ℝ) + A) i j) ∧
        ¬ A.IsIrreducible ∧ ¬ A.IsCogredientIrreducible := by
  refine ⟨0, isEntrywiseNonneg_zero, fun i j ↦ ?_, ?_, ?_⟩
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  · intro hirr
    exact ne_zero_of_isIrreducible_of_subsingleton hirr rfl
  · rw [isCogredientIrreducible_fin_one_iff]; simp

/-- Sharpness witness for `2 × 2` Metzler matrices: `![![1, 1], ![0, 1]]` is Metzler and
cogredient-reducible, hence fails `IsCogredientIrreducible`, and its exponential has a vanishing
`(1, 0)` entry for all `t`. -/
theorem exists_not_isCogredientIrreducible_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsMetzler ∧ A.IsCogredientReducible ∧ ¬ A.IsCogredientIrreducible ∧
        ∀ t : ℝ, NormedSpace.exp (t • A) 1 0 = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  have hM : A.IsMetzler := by
    intro i j hij
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp_all [A]
  have hnot : ¬ A.IsCogredientIrreducible := by
    rw [isCogredientIrreducible_fin_two_iff]
    simp [A]
  have hred : A.IsCogredientReducible := by
    rw [isCogredientIrreducible_iff] at hnot
    exact not_not.mp hnot
  have hexp : ∀ t : ℝ, NormedSpace.exp (t • A) 1 0 = 0 := by
    intro t
    have hpow : ∀ k : ℕ, (A ^ k) 1 0 = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
        have h10 : A 1 0 = 0 := by simp [A]
        simp [ih, h10]
    have hsmul_pow : ∀ k : ℕ, ((t • A) ^ k) 1 0 = 0 := fun k ↦ by
      rw [smul_pow, Matrix.smul_apply, smul_eq_mul, hpow k, mul_zero]
    open scoped Matrix.Norms.Operator in
    rw [NormedSpace.exp_eq_tsum ℝ]
    dsimp only
    have hsum : Summable (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (t • A) ^ k) :=
      (NormedSpace.expSeries_summable (𝕂 := ℝ) (t • A)).congr fun k ↦ by
        rw [NormedSpace.expSeries_apply_eq]
    have heval : (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • (t • A) ^ k) 1 0 =
        ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ • (t • A) ^ k) 1 0 := by
      let evalAdd : Matrix (Fin 2) (Fin 2) ℝ →+ ℝ :=
        { toFun := fun M ↦ M 1 0
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      exact (hsum.hasSum.map evalAdd (continuous_apply_apply 1 0)).tsum_eq.symm
    rw [heval]
    have hzero_term : ∀ k : ℕ, ((k.factorial : ℝ)⁻¹ • (t • A) ^ k) 1 0 = 0 := fun k ↦ by
      rw [Matrix.smul_apply, smul_eq_mul, hsmul_pow k, mul_zero]
    simp_rw [hzero_term]
    exact _root_.tsum_zero
  exact ⟨A, hM, hred, hnot, hexp⟩

end ConcreteWitnesses

end CogredientIrreducible

end Matrix
