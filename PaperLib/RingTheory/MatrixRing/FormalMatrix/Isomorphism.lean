module

public import PaperLib.RingTheory.MatrixRing.FormalMatrix.PrimeRadical

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Quotient
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Isomorphism Classification of `(01)`- and `(s1)`-Formal Matrix Rings

This module establishes the isomorphism classifications for `(01)`- and `(s1)`-formal matrix rings
over a unital associative ring `R`, building on
`PaperLib.RingTheory.MatrixRing.FormalMatrix.PrimeRadical`:

1. **Isomorphism classification of `(01)`-formal matrix rings**:
   When `R ⧸ P(R)` is indecomposable and satisfies the `(n, m)`-condition, we prove that
   `K₁ ⧸ P(K₁) ≃+* K₂ ⧸ P(K₂)` iff `S` and `T` share the same `(0, 1)`-canonical form
   (`PaperLib.Ring.MultiplierFormalMatrix.quotient_primeRadical_ringEquiv_iff_sameCanonicalForm`),
   `K₁ ≃+* K₂` implies matched canonical forms
   (`PaperLib.Ring.MultiplierFormalMatrix.sameCanonicalForm_of_ringEquiv`), and matched canonical
   forms suffice for `K₀`-form rings over any ring `R`
   (`PaperLib.Ring.MultiplierFormalMatrix.ringEquiv_of_isFormKZero_of_sameCanonicalForm`).
2. **`P(K)²` invariant and cyclic-order classification of `(s1)`-formal matrix rings**:
   For an `(s1)`-formal matrix ring with `c ∈ P(R)`, the `P(K)²` block-product condition
   between distinct blocks `u ≠ w` characterizes the existence of an intermediate block `v` with
   `hs.blockCoeff u v w = 1`
   (`PaperLib.Ring.MultiplierFormalMatrix.blockIdem_mul_primeRadical_sq_iff`). Combined with cyclic
   recovery from `BlockStructure`, we prove the sharp classification
   `Nonempty (MultiplierFormalMatrix s₁ ≃+* MultiplierFormalMatrix s₂) ↔ ∃ τ, s₂.reindex τ = s₁`
   (`PaperLib.Ring.MultiplierFormalMatrix.ringEquiv_iff_exists_perm_of_isSOne`), necessity of
   matched `(c, 1)`-canonical forms
   (`PaperLib.Ring.MultiplierFormalMatrix.sameCanonicalForm_of_ringEquiv_of_isSOne`), and
   sufficiency when there are at most two diagonal blocks
   (`PaperLib.Ring.MultiplierFormalMatrix.ringEquiv_of_sameCanonicalForm_of_isSOne_of_card_le_two`).

## Main declarations

* `PaperLib.Ring.MultiplierFormalMatrix.sameCanonicalForm_of_quotient_primeRadical_ringEquiv`,
  `PaperLib.Ring.MultiplierFormalMatrix.quotient_primeRadical_ringEquiv_of_sameCanonicalForm`,
  `PaperLib.Ring.MultiplierFormalMatrix.quotient_primeRadical_ringEquiv_iff_sameCanonicalForm`,
  `PaperLib.Ring.MultiplierFormalMatrix.sameCanonicalForm_of_ringEquiv`,
  `PaperLib.Ring.MultiplierFormalMatrix.ringEquiv_of_isFormKZero_of_sameCanonicalForm`.
* `PaperLib.Ring.MultiplierFormalMatrix.blockIdem`,
  `PaperLib.Ring.MultiplierFormalMatrix.blockIdem_mul_primeRadical_sq_iff`,
  `PaperLib.Ring.MultiplierFormalMatrix.ringEquiv_iff_exists_perm_of_isSOne`,
  `PaperLib.Ring.MultiplierFormalMatrix.sameCanonicalForm_of_ringEquiv_of_isSOne`,
  `PaperLib.Ring.MultiplierFormalMatrix.ringEquiv_of_sameCanonicalForm_of_isSOne_of_card_le_two`.
-/

public section

namespace PaperLib

namespace Ring

namespace MultiplierFormalMatrix

open scoped PaperLib.Ring.IsIndecomposable PaperLib.Ring.IsMatrixSizeInvariant

private lemma nontrivial_of_nontrivial_quotient {R : Type*} [Ring R]
    {I : TwoSidedIdeal R} [Nontrivial (R ⧸ I)] : Nontrivial R := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have heq : (0 : R) = 1 := Subsingleton.elim _ _
  have hq : (0 : R ⧸ I) = 1 := by
    rw [← map_zero (TwoSidedIdeal.Quotient.mkRingHom I),
      ← map_one (TwoSidedIdeal.Quotient.mkRingHom I), heq]
  exact zero_ne_one hq

private lemma perm_of_block_card_eq_general {ι : Type*} [Fintype ι]
    (S₁ S₂ : Setoid ι) [DecidableEq (Quotient S₁)] [DecidableEq (Quotient S₂)]
    (σ : Quotient S₁ ≃ Quotient S₂)
    (hcard : ∀ u, Fintype.card {i : ι // Quotient.mk S₁ i = u} =
      Fintype.card {j : ι // Quotient.mk S₂ j = σ u}) :
    ∃ τ : Equiv.Perm ι, ∀ i, Quotient.mk S₂ (τ i) = σ (Quotient.mk S₁ i) := by
  let e₁ : (u : Quotient S₁) × {i : ι // Quotient.mk S₁ i = u} ≃ ι :=
    Equiv.sigmaFiberEquiv (Quotient.mk S₁)
  let e₂ : (v : Quotient S₂) × {j : ι // Quotient.mk S₂ j = v} ≃ ι :=
    Equiv.sigmaFiberEquiv (Quotient.mk S₂)
  let eFib : (u : Quotient S₁) → {i : ι // Quotient.mk S₁ i = u} ≃
      {j : ι // Quotient.mk S₂ j = σ u} :=
    fun u ↦ Fintype.equivOfCardEq (hcard u)
  let eSig := (Equiv.sigmaCongrRight eFib).trans
    (@Equiv.sigmaCongrLeft _ _ (fun v ↦ {j : ι // Quotient.mk S₂ j = v}) σ)
  refine ⟨(e₁.symm.trans eSig).trans e₂, fun i ↦ ?_⟩
  exact (eFib (Quotient.mk S₁ i) ⟨i, rfl⟩).2

private lemma isZeroOne_reduce {ι R : Type*} [Ring R] {s : FormalMatrixMultipliers ι R}
    (hs : s.IsZeroOne) (i j k : ι) :
    s i j k = 1 ∨ s i j k ∈ (⊥ : TwoSidedIdeal R).primeRadical := by
  rcases hs i j k with h0 | h1
  · right; rw [h0]; exact TwoSidedIdeal.zero_mem _
  · left; exact h1

private lemma isSOne_reduce {ι R : Type*} [Ring R] {c : R} {s : FormalMatrixMultipliers ι R}
    (hs : s.IsSOne c) (hc : c ∈ (⊥ : TwoSidedIdeal R).primeRadical) (i j k : ι) :
    s i j k = 1 ∨ s i j k ∈ (⊥ : TwoSidedIdeal R).primeRadical := by
  rcases hs.2.2.2 i j k with h1 | hcs
  · left; exact h1
  · right; rw [hcs]; exact hc

section ZeroOneAnyRing

variable {R : Type*} [Ring R]

/-- **Corollary 4.2 (`←`)**: Over any unital ring `R`, if the principal multiplier matrices of
two `(01)`-formal matrix rings have the same canonical form, then their prime-radical quotients are
ring-isomorphic. -/
theorem quotient_primeRadical_ringEquiv_of_sameCanonicalForm {n : ℕ}
    {s₁ s₂ : FormalMatrixMultipliers (Fin n) R} (hs₁ : s₁.IsZeroOne) (hs₂ : s₂.IsZeroOne)
    (h : Matrix.SameCanonicalForm 0 s₁.principalMatrix s₂.principalMatrix) :
    Nonempty
      ((MultiplierFormalMatrix s₁ ⧸
          (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₁)).primeRadical) ≃+*
        (MultiplierFormalMatrix s₂ ⧸
          (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₂)).primeRadical)) := by
  obtain ⟨τ, hτ⟩ := h.exists_perm_submatrix
  let s₂' := s₂.reindex τ
  have hs₂' : s₂'.IsZeroOne := hs₂.reindex τ
  have hp_eq : s₂'.principalMatrix = s₁.principalMatrix := by
    rw [FormalMatrixMultipliers.principalMatrix_reindex, hτ]
  have e_re : MultiplierFormalMatrix s₂' ≃+* MultiplierFormalMatrix s₂ := (reindexRingEquiv τ).symm
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · refine ⟨
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        left_inv := TwoSidedIdeal.Quotient.forall.mpr fun A ↦ by
          have hA : A = 0 := by ext i j; exact Subsingleton.elim _ _
          subst hA
          simpa only [TwoSidedIdeal.Quotient.coe_mkRingHom] using
            (map_zero (TwoSidedIdeal.Quotient.mkRingHom
              (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₁)).primeRadical)).symm
        right_inv := TwoSidedIdeal.Quotient.forall.mpr fun B ↦ by
          have hB : B = 0 := by ext i j; exact Subsingleton.elim _ _
          subst hB
          simpa only [TwoSidedIdeal.Quotient.coe_mkRingHom] using
            (map_zero (TwoSidedIdeal.Quotient.mkRingHom
              (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₂)).primeRadical)).symm
        map_mul' := fun _ _ ↦ (zero_mul 0).symm
        map_add' := fun _ _ ↦ (zero_add 0).symm }⟩
  · classical
    have hS₂' : ∀ i j, hs₁.setoid i j ↔ s₂' i j i = 1 := fun i j ↦ by
      have hij : s₂' i j i = s₁ i j i := congrFun (congrFun hp_eq i) j
      rw [hij]
      exact Iff.rfl
    let e₁ := quotientPrimeRadicalEquivPiMatrixOfSetoid s₁ (isZeroOne_reduce hs₁)
      hs₁.setoid fun _ _ ↦ Iff.rfl
    let e₂' := quotientPrimeRadicalEquivPiMatrixOfSetoid s₂' (isZeroOne_reduce hs₂')
      hs₁.setoid hS₂'
    exact ⟨e₁.trans (e₂'.symm.trans (PaperLib.RingEquiv.primeRadicalQuotientEquiv e_re))⟩

/-- **Theorem 4.1(2)**: Over any unital ring `R`, two `(01)`-formal matrix rings of the form `K₀`
whose principal multiplier matrices have the same canonical form are ring-isomorphic. -/
theorem ringEquiv_of_isFormKZero_of_sameCanonicalForm {n : ℕ}
    {s₁ s₂ : FormalMatrixMultipliers (Fin n) R}
    (hs₁ : s₁.IsZeroOne) (hs₁₀ : s₁.IsFormKZero)
    (hs₂ : s₂.IsZeroOne) (hs₂₀ : s₂.IsFormKZero)
    (h : Matrix.SameCanonicalForm 0 s₁.principalMatrix s₂.principalMatrix) :
    Nonempty (MultiplierFormalMatrix s₁ ≃+* MultiplierFormalMatrix s₂) := by
  obtain ⟨τ, hτ⟩ := h.exists_perm_submatrix
  have heq : s₂.reindex τ = s₁ := by
    refine FormalMatrixMultipliers.IsZeroOne.eq_of_isFormKZero_of_principalMatrix_eq
      (hs₂.reindex τ) (hs₂₀.reindex τ) hs₁ hs₁₀ ?_
    rw [FormalMatrixMultipliers.principalMatrix_reindex, hτ]
  exact ⟨((reindexRingEquiv τ).trans (castRingEquiv heq)).symm⟩

end ZeroOneAnyRing

section ZeroOneIndecomposable

variable {R : Type*} [Ring R]

/-- **Theorem 4.1(1) / Corollary 4.2 (`→`)**: If `R ⧸ P(R)` is indecomposable and satisfies the
`(n, m)`-condition, then an isomorphism `K₁ ⧸ P(K₁) ≃+* K₂ ⧸ P(K₂)` between prime-radical
quotients of `(01)`-formal matrix rings forces `S` and `T` to have the same canonical form. -/
theorem sameCanonicalForm_of_quotient_primeRadical_ringEquiv
    [hInd : IsIndecomposable (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)]
    [hInv : IsMatrixSizeInvariant (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)] {n : ℕ}
    {s₁ s₂ : FormalMatrixMultipliers (Fin n) R} (hs₁ : s₁.IsZeroOne) (hs₂ : s₂.IsZeroOne)
    (e : (MultiplierFormalMatrix s₁ ⧸
          (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₁)).primeRadical) ≃+*
        (MultiplierFormalMatrix s₂ ⧸
          (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₂)).primeRadical)) :
    Matrix.SameCanonicalForm 0 s₁.principalMatrix s₂.principalMatrix := by
  classical
  have : Nontrivial R :=
    nontrivial_of_nontrivial_quotient (I := (⊥ : TwoSidedIdeal R).primeRadical)
  let e₁ := quotientPrimeRadicalEquivPiMatrixOfSetoid s₁ (isZeroOne_reduce hs₁)
    hs₁.setoid fun _ _ ↦ Iff.rfl
  let e₂ := quotientPrimeRadicalEquivPiMatrixOfSetoid s₂ (isZeroOne_reduce hs₂)
    hs₂.setoid fun _ _ ↦ Iff.rfl
  let d₁ : Quotient hs₁.setoid → ℕ :=
    fun u ↦ Fintype.card {i : Fin n // Quotient.mk hs₁.setoid i = u}
  let d₂ : Quotient hs₂.setoid → ℕ :=
    fun v ↦ Fintype.card {j : Fin n // Quotient.mk hs₂.setoid j = v}
  have hd₁ : ∀ u, 0 < d₁ u := fun u ↦
    let ⟨i, hi⟩ := Quotient.exists_rep u
    @Fintype.card_pos _ _ ⟨⟨i, hi⟩⟩
  have hd₂ : ∀ v, 0 < d₂ v := fun v ↦
    let ⟨j, hj⟩ := Quotient.exists_rep v
    @Fintype.card_pos _ _ ⟨⟨j, hj⟩⟩
  let r₁ : (∀ u, Matrix {i : Fin n // Quotient.mk hs₁.setoid i = u}
        {i : Fin n // Quotient.mk hs₁.setoid i = u} (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)) ≃+*
      ∀ u, Matrix (Fin (d₁ u)) (Fin (d₁ u)) (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical) :=
    RingEquiv.piCongrRight fun u ↦ Matrix.reindexRingEquiv _ (Fintype.equivFin _)
  let r₂ : (∀ v, Matrix {j : Fin n // Quotient.mk hs₂.setoid j = v}
        {j : Fin n // Quotient.mk hs₂.setoid j = v} (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)) ≃+*
      ∀ v, Matrix (Fin (d₂ v)) (Fin (d₂ v)) (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical) :=
    RingEquiv.piCongrRight fun v ↦ Matrix.reindexRingEquiv _ (Fintype.equivFin _)
  let fFin := r₁.symm.trans (e₁.symm.trans (e.trans (e₂.trans r₂)))
  obtain ⟨σ, hcard, -⟩ :=
    RingEquiv.blocks_unique_of_isIndecomposable_of_isMatrixSizeInvariant hd₁ hd₂ fFin
  obtain ⟨τ, hτ⟩ := perm_of_block_card_eq_general hs₁.setoid hs₂.setoid σ hcard
  refine (Matrix.sameCanonicalForm_iff_exists_perm zero_ne_one
    hs₁.isPrincipalMultiplier.exists_perm_isBlockCanonicalForm
    hs₂.isPrincipalMultiplier.exists_perm_isBlockCanonicalForm).mpr ⟨τ, ?_⟩
  ext i j
  rw [Matrix.submatrix_apply, FormalMatrixMultipliers.principalMatrix_apply,
    FormalMatrixMultipliers.principalMatrix_apply]
  have heq : s₂ (τ i) (τ j) (τ i) = 1 ↔ s₁ i j i = 1 := by
    calc s₂ (τ i) (τ j) (τ i) = 1 ↔ Quotient.mk hs₂.setoid (τ i) = Quotient.mk hs₂.setoid (τ j) :=
          ⟨fun h ↦ Quotient.sound h, fun h ↦ Quotient.exact h⟩
      _ ↔ σ (Quotient.mk hs₁.setoid i) = σ (Quotient.mk hs₁.setoid j) := by rw [hτ i, hτ j]
      _ ↔ Quotient.mk hs₁.setoid i = Quotient.mk hs₁.setoid j := σ.injective.eq_iff
      _ ↔ s₁ i j i = 1 := ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩
  rcases hs₁ i j i with h0 | h1
  · have h2 : s₂ (τ i) (τ j) (τ i) ≠ 1 := fun h1' ↦ zero_ne_one (h0.symm.trans (heq.mp h1'))
    exact ((hs₂ (τ i) (τ j) (τ i)).resolve_right h2).trans h0.symm
  · exact (heq.mpr h1).trans h1.symm

/-- **Corollary 4.2**: When `R ⧸ P(R)` is indecomposable and satisfies the `(n, m)`-condition,
the prime-radical quotients `K₁ ⧸ P(K₁)` and `K₂ ⧸ P(K₂)` of two `(01)`-formal matrix rings are
ring-isomorphic if and only if their principal multiplier matrices have the same canonical form. -/
theorem quotient_primeRadical_ringEquiv_iff_sameCanonicalForm
    [_hInd : IsIndecomposable (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)]
    [_hInv : IsMatrixSizeInvariant (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)] {n : ℕ}
    {s₁ s₂ : FormalMatrixMultipliers (Fin n) R} (hs₁ : s₁.IsZeroOne) (hs₂ : s₂.IsZeroOne) :
    Nonempty
      ((MultiplierFormalMatrix s₁ ⧸
          (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₁)).primeRadical) ≃+*
        (MultiplierFormalMatrix s₂ ⧸
          (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₂)).primeRadical)) ↔
      Matrix.SameCanonicalForm 0 s₁.principalMatrix s₂.principalMatrix :=
  ⟨fun ⟨e⟩ ↦ sameCanonicalForm_of_quotient_primeRadical_ringEquiv hs₁ hs₂ e,
    quotient_primeRadical_ringEquiv_of_sameCanonicalForm hs₁ hs₂⟩

/-- **Theorem 4.1(1)**: When `R ⧸ P(R)` is indecomposable and satisfies the `(n, m)`-condition,
isomorphic `(01)`-formal matrix rings have principal multiplier matrices with the same canonical
form. -/
theorem sameCanonicalForm_of_ringEquiv
    [_hInd : IsIndecomposable (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)]
    [_hInv : IsMatrixSizeInvariant (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)] {n : ℕ}
    {s₁ s₂ : FormalMatrixMultipliers (Fin n) R} (hs₁ : s₁.IsZeroOne) (hs₂ : s₂.IsZeroOne)
    (h : Nonempty (MultiplierFormalMatrix s₁ ≃+* MultiplierFormalMatrix s₂)) :
    Matrix.SameCanonicalForm 0 s₁.principalMatrix s₂.principalMatrix :=
  let ⟨f⟩ := h
  sameCanonicalForm_of_quotient_primeRadical_ringEquiv hs₁ hs₂
    (PaperLib.RingEquiv.primeRadicalQuotientEquiv f)

end ZeroOneIndecomposable

section SOneBlockIdem

variable {ι R : Type*} [Ring R]

/-- Block diagonal idempotent `∑ i with ⟦i⟧ = u, E_{i,i}(1)` in an `(s1)`-formal matrix ring. -/
@[expose]
def blockIdem (s : FormalMatrixMultipliers ι R) [Fintype ι] [DecidableEq ι]
    {c : R} (hs : s.IsSOne c) [DecidableEq (Quotient hs.setoid)]
    (u : Quotient hs.setoid) : MultiplierFormalMatrix s :=
  ∑ i with Quotient.mk hs.setoid i = u, single i i (1 : R)

private lemma toMatrix_blockIdem [Fintype ι] [DecidableEq ι]
    (s : FormalMatrixMultipliers ι R) {c : R} (hs : s.IsSOne c)
    [DecidableEq (Quotient hs.setoid)] (u : Quotient hs.setoid) (x y : ι) :
    (blockIdem s hs u).toMatrix x y =
      if Quotient.mk hs.setoid x = u ∧ x = y then 1 else 0 := by
  rw [blockIdem, toMatrix_sum]
  simp only [Matrix.sum_apply, toMatrix_single, Matrix.single_apply]
  by_cases hxy : x = y
  · subst hxy
    by_cases hxu : Quotient.mk hs.setoid x = u
    · rw [Finset.sum_eq_single x]
      · simp [hxu]
      · intro r _ hrx
        simp [hrx]
      · intro hx
        exact False.elim (hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxu⟩))
    · simp only [hxu, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrx : r ≠ x := fun heq ↦ hxu (heq ▸ (Finset.mem_filter.mp hr).2)
      simp [hrx]
  · simp only [hxy, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs with h1
    · exact False.elim (hxy (h1.1.symm.trans h1.2))
    · rfl

private lemma toMatrix_blockIdem_mul_mul_blockIdem [Fintype ι] [DecidableEq ι]
    (s : FormalMatrixMultipliers ι R) {c : R} (hs : s.IsSOne c)
    [DecidableEq (Quotient hs.setoid)] (u w : Quotient hs.setoid)
    (A : MultiplierFormalMatrix s) (i k : ι) :
    (blockIdem s hs u * A * blockIdem s hs w).toMatrix i k =
      if Quotient.mk hs.setoid i = u ∧ Quotient.mk hs.setoid k = w then A.toMatrix i k else 0 := by
  have hL : ∀ B : MultiplierFormalMatrix s, ∀ x y : ι,
      (blockIdem s hs u * B).toMatrix x y =
        if Quotient.mk hs.setoid x = u then B.toMatrix x y else 0 := by
    intro B x y
    rw [toMatrix_mul_apply]
    rw [Finset.sum_eq_single x]
    · simp [toMatrix_blockIdem]
    · intro r _ hrx
      simp [toMatrix_blockIdem, hrx.symm]
    · intro hx
      exact False.elim (hx (Finset.mem_univ x))
  rw [toMatrix_mul_apply]
  rw [Finset.sum_eq_single k]
  · simp only [toMatrix_blockIdem, and_true, hL]
    split_ifs <;> simp_all
  · intro r _ hrk
    simp [toMatrix_blockIdem, hrk]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

private lemma single_mem_primeRadical_of_ne [Fintype ι] [DecidableEq ι]
    {c : R} {s : FormalMatrixMultipliers ι R} (hs : s.IsSOne c)
    (hc : c ∈ (⊥ : TwoSidedIdeal R).primeRadical) {i j : ι}
    (hij : Quotient.mk hs.setoid i ≠ Quotient.mk hs.setoid j) (r : R) :
    (single i j r : MultiplierFormalMatrix s) ∈
      (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical := by
  rw [mem_primeRadical_bot_iff_of_isSOne hs hc]
  intro a b hab
  have hne : (a, b) ≠ (i, j) := by
    intro heq
    have ha : a = i := congrArg Prod.fst heq
    have hb : b = j := congrArg Prod.snd heq
    subst ha hb
    exact hij (Quotient.sound hab)
  have h0 : (single i j r : MultiplierFormalMatrix s).toMatrix a b = 0 := by
    simp only [toMatrix_single, Matrix.single_apply]
    exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (Prod.ext h1.symm h2.symm) hne
  rw [h0]
  exact TwoSidedIdeal.zero_mem _

/-- **`P(K)²` block-product invariant**: For an `(s1)`-formal matrix ring over `R` with
`c ∈ P(R)` and distinct diagonal blocks `u ≠ w`, `blockIdem s hs u * A * blockIdem s hs w ∈ P(K)²`
for every `A ∈ P(K)` if and only if there exists a third block `v ∉ {u, w}` with
`hs.blockCoeff u v w = 1`. -/
theorem blockIdem_mul_primeRadical_sq_iff [Fintype ι] [DecidableEq ι]
    {c : R} {s : FormalMatrixMultipliers ι R} (hs : s.IsSOne c)
    [DecidableEq (Quotient hs.setoid)]
    (hc : c ∈ (⊥ : TwoSidedIdeal R).primeRadical) {u w : Quotient hs.setoid} (huw : u ≠ w) :
    (∀ A ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical,
      blockIdem s hs u * A * blockIdem s hs w ∈
        (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical ^ 2) ↔
      ∃ v : Quotient hs.setoid, v ≠ u ∧ v ≠ w ∧ hs.blockCoeff u v w = 1 := by
  classical
  have : Nontrivial R := hs.nontrivial
  have : Nontrivial (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical) :=
    TwoSidedIdeal.nontrivial_quotient_primeRadical_bot R
  constructor
  · intro hall
    by_contra hno
    obtain ⟨i₀, hi₀⟩ := Quotient.exists_rep u
    obtain ⟨k₀, hk₀⟩ := Quotient.exists_rep w
    have hik : Quotient.mk hs.setoid i₀ ≠ Quotient.mk hs.setoid k₀ := by
      rwa [hi₀, hk₀]
    let A : MultiplierFormalMatrix s := single i₀ k₀ (1 : R)
    have hA : A ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical :=
      single_mem_primeRadical_of_ne hs hc hik 1
    have hsq := hall A hA
    rw [sq] at hsq
    have hmem : ∀ Z ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical *
          (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical,
        Z.toMatrix i₀ k₀ ∈ (⊥ : TwoSidedIdeal R).primeRadical := by
      intro Z hZ
      refine TwoSidedIdeal.mul_induction_on hZ (fun X hX Y hY ↦ ?_) (TwoSidedIdeal.zero_mem _)
        (fun _ _ ha hb ↦ TwoSidedIdeal.add_mem _ ha hb) (fun _ ha ↦ TwoSidedIdeal.neg_mem _ ha)
      rw [toMatrix_mul_apply]
      refine Finset.sum_induction _ (fun x ↦ x ∈ (⊥ : TwoSidedIdeal R).primeRadical)
        (fun _ _ ha hb ↦ TwoSidedIdeal.add_mem _ ha hb) (TwoSidedIdeal.zero_mem _) fun m _ ↦ ?_
      let v := Quotient.mk hs.setoid m
      by_cases hvu : v = u
      · have hsm : s i₀ m i₀ = 1 := Quotient.exact (hi₀.trans hvu.symm)
        have hXm := (mem_primeRadical_bot_iff_of_isSOne hs hc X).mp hX i₀ m hsm
        exact (⊥ : TwoSidedIdeal R).primeRadical.mul_mem_left _ _
          ((⊥ : TwoSidedIdeal R).primeRadical.mul_mem_right _ _ hXm)
      · by_cases hvw : v = w
        · have hsm : s m k₀ m = 1 := Quotient.exact (hvw.trans hk₀.symm)
          have hYm := (mem_primeRadical_bot_iff_of_isSOne hs hc Y).mp hY m k₀ hsm
          exact (⊥ : TwoSidedIdeal R).primeRadical.mul_mem_left _ _
            ((⊥ : TwoSidedIdeal R).primeRadical.mul_mem_left _ _ hYm)
        · have hne1 : hs.blockCoeff u v w ≠ 1 := fun h1 ↦ hno ⟨v, hvu, hvw, h1⟩
          have hsc : s i₀ m k₀ = c := by
            have hbc : hs.blockCoeff u v w = c :=
              (hs.blockCoeff_eq_one_or_c u v w).resolve_left hne1
            rw [← hi₀, ← hk₀] at hbc
            exact hbc
          rw [hsc]
          exact (⊥ : TwoSidedIdeal R).primeRadical.mul_mem_right _ _ hc
    have h1 := hmem _ hsq
    rw [toMatrix_blockIdem_mul_mul_blockIdem] at h1
    have hcond : Quotient.mk hs.setoid i₀ = u ∧ Quotient.mk hs.setoid k₀ = w := ⟨hi₀, hk₀⟩
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn] at h1
    have h1' : (1 : R) ∈ (⊥ : TwoSidedIdeal R).primeRadical := by simpa [A] using h1
    exact ((TwoSidedIdeal.nontrivial_quotient_iff).mp inferInstance)
      ((TwoSidedIdeal.one_mem_iff _).mp h1')
  · rintro ⟨v, hvu, hvw, h1⟩ A _
    obtain ⟨j₀, hj₀⟩ := Quotient.exists_rep v
    rw [eq_sum_single (blockIdem s hs u * A * blockIdem s hs w)]
    rw [sq]
    refine Finset.sum_induction _
      (fun x ↦ x ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical *
        (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical)
      (fun _ _ ha hb ↦ TwoSidedIdeal.add_mem _ ha hb) (TwoSidedIdeal.zero_mem _) fun i _ ↦ ?_
    refine Finset.sum_induction _
      (fun x ↦ x ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical *
        (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical)
      (fun _ _ ha hb ↦ TwoSidedIdeal.add_mem _ ha hb) (TwoSidedIdeal.zero_mem _) fun k _ ↦ ?_
    rw [toMatrix_blockIdem_mul_mul_blockIdem]
    split_ifs with hik
    · have hij : Quotient.mk hs.setoid i ≠ Quotient.mk hs.setoid j₀ := by
        rw [hik.1, hj₀]; exact hvu.symm
      have hjk : Quotient.mk hs.setoid j₀ ≠ Quotient.mk hs.setoid k := by
        rw [hik.2, hj₀]; exact hvw
      have hs1 : s i j₀ k = 1 := by
        rw [← hs.blockCoeff_mk i j₀ k, hik.1, hj₀, hik.2, h1]
      have hprod : (single i k (A.toMatrix i k) : MultiplierFormalMatrix s) =
          single i j₀ (A.toMatrix i k) * single j₀ k 1 := by
        simp [single_mul_single_same, hs1]
      rw [hprod]
      exact TwoSidedIdeal.mul_mem_mul
        (single_mem_primeRadical_of_ne hs hc hij (A.toMatrix i k))
        (single_mem_primeRadical_of_ne hs hc hjk 1)
    · rw [single_zero]
      exact TwoSidedIdeal.zero_mem _

private lemma blockIdem_image_pi [Nontrivial R] [Fintype ι] [DecidableEq ι]
    {c : R} {s : FormalMatrixMultipliers ι R} (hs : s.IsSOne c)
    [DecidableEq (Quotient hs.setoid)]
    (hc : c ∈ (⊥ : TwoSidedIdeal R).primeRadical) (u : Quotient hs.setoid) :
    quotientPrimeRadicalEquivPiMatrixOfSetoid s (isSOne_reduce hs hc) hs.setoid
        (fun _ _ ↦ Iff.rfl)
        (TwoSidedIdeal.Quotient.mk _ (blockIdem s hs u)) =
      Pi.single u (1 : Matrix {i : ι // Quotient.mk hs.setoid i = u}
        {i : ι // Quotient.mk hs.setoid i = u} (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)) := by
  ext v i j
  rw [quotientPrimeRadicalEquivPiMatrixOfSetoid_mk s (isSOne_reduce hs hc) hs.setoid
    (fun _ _ ↦ Iff.rfl)]
  by_cases hvu : v = u
  · subst hvu
    rw [Pi.single_eq_same, toMatrix_blockIdem]
    by_cases hij : i = j
    · subst hij
      simp [i.2]
    · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp [hij, hij']
  · rw [Pi.single_eq_of_ne hvu, toMatrix_blockIdem]
    have hne : Quotient.mk hs.setoid i.1 ≠ u := fun h ↦ hvu (i.2.symm.trans h)
    simp [hne]

end SOneBlockIdem

section SOneIndecomposable

variable {ι R : Type*} [Ring R]

/-- **Repaired Theorem 4.3**: When `R ⧸ P(R)` is indecomposable and satisfies the
`(n, m)`-condition, two `(s1)`-formal matrix rings `MultiplierFormalMatrix s₁` and
`MultiplierFormalMatrix s₂` over `R` with the same central parameter `c ∈ P(R)` are
ring-isomorphic if and only if `s₂` is a permutation reindexing of `s₁`
(`∃ τ : Equiv.Perm ι, s₂.reindex τ = s₁`). -/
theorem ringEquiv_iff_exists_perm_of_isSOne
    [hInd : IsIndecomposable (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)]
    [hInv : IsMatrixSizeInvariant (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)] [Fintype ι]
    {c : R} {s₁ s₂ : FormalMatrixMultipliers ι R}
    (hs₁ : s₁.IsSOne c) (hs₂ : s₂.IsSOne c) (hc : c ∈ (⊥ : TwoSidedIdeal R).primeRadical) :
    Nonempty (MultiplierFormalMatrix s₁ ≃+* MultiplierFormalMatrix s₂) ↔
      ∃ τ : Equiv.Perm ι, s₂.reindex τ = s₁ := by
  classical
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨τ, hτ⟩ ↦ ⟨((reindexRingEquiv τ).trans (castRingEquiv hτ)).symm⟩⟩
  have : Nontrivial R := hs₁.nontrivial
  let e₁ := quotientPrimeRadicalEquivPiMatrixOfSetoid s₁ (isSOne_reduce hs₁ hc)
    hs₁.setoid fun _ _ ↦ Iff.rfl
  let e₂ := quotientPrimeRadicalEquivPiMatrixOfSetoid s₂ (isSOne_reduce hs₂ hc)
    hs₂.setoid fun _ _ ↦ Iff.rfl
  let d₁ : Quotient hs₁.setoid → ℕ :=
    fun u ↦ Fintype.card {i : ι // Quotient.mk hs₁.setoid i = u}
  let d₂ : Quotient hs₂.setoid → ℕ :=
    fun v ↦ Fintype.card {j : ι // Quotient.mk hs₂.setoid j = v}
  have hd₁ : ∀ u, 0 < d₁ u := fun u ↦
    let ⟨i, hi⟩ := Quotient.exists_rep u; @Fintype.card_pos _ _ ⟨⟨i, hi⟩⟩
  have hd₂ : ∀ v, 0 < d₂ v := fun v ↦
    let ⟨j, hj⟩ := Quotient.exists_rep v; @Fintype.card_pos _ _ ⟨⟨j, hj⟩⟩
  let r₁ : (∀ u, Matrix {i : ι // Quotient.mk hs₁.setoid i = u}
        {i : ι // Quotient.mk hs₁.setoid i = u} (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)) ≃+*
      ∀ u, Matrix (Fin (d₁ u)) (Fin (d₁ u)) (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical) :=
    RingEquiv.piCongrRight fun u ↦ Matrix.reindexRingEquiv _ (Fintype.equivFin _)
  let r₂ : (∀ v, Matrix {j : ι // Quotient.mk hs₂.setoid j = v}
        {j : ι // Quotient.mk hs₂.setoid j = v} (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)) ≃+*
      ∀ v, Matrix (Fin (d₂ v)) (Fin (d₂ v)) (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical) :=
    RingEquiv.piCongrRight fun v ↦ Matrix.reindexRingEquiv _ (Fintype.equivFin _)
  let fFin :=
    r₁.symm.trans (e₁.symm.trans
      ((PaperLib.RingEquiv.primeRadicalQuotientEquiv f).trans (e₂.trans r₂)))
  obtain ⟨σ, hcard, hsingle⟩ :=
    RingEquiv.blocks_unique_of_isIndecomposable_of_isMatrixSizeInvariant hd₁ hd₂ fFin
  have hf_idem : ∀ u : Quotient hs₁.setoid,
      f (blockIdem s₁ hs₁ u) - blockIdem s₂ hs₂ (σ u) ∈
        (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₂)).primeRadical := by
    intro u
    have hq : PaperLib.RingEquiv.primeRadicalQuotientEquiv f
          (TwoSidedIdeal.Quotient.mk _ (blockIdem s₁ hs₁ u)) =
        TwoSidedIdeal.Quotient.mk _ (blockIdem s₂ hs₂ (σ u)) := by
      have hs1 := congrArg (fun x ↦ e₂.symm (r₂.symm x)) (hsingle u)
      have hr₁_single : r₁.symm (Pi.single u (1 : Matrix (Fin (d₁ u)) (Fin (d₁ u))
            (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical))) =
          Pi.single u (1 : Matrix {i : ι // Quotient.mk hs₁.setoid i = u}
            {i : ι // Quotient.mk hs₁.setoid i = u}
            (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)) := by
        ext v a b
        by_cases hvu : v = u
        · subst hvu; simp [r₁, Matrix.one_apply]
        · simp [r₁, Pi.single_eq_of_ne hvu]
      have hr₂_single : r₂.symm (Pi.single (σ u) (1 : Matrix (Fin (d₂ (σ u))) (Fin (d₂ (σ u)))
            (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical))) =
          Pi.single (σ u) (1 : Matrix {j : ι // Quotient.mk hs₂.setoid j = σ u}
            {j : ι // Quotient.mk hs₂.setoid j = σ u}
            (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)) := by
        ext v a b
        by_cases hvσ : v = σ u
        · subst hvσ; simp [r₂, Matrix.one_apply]
        · simp [r₂, Pi.single_eq_of_ne hvσ]
      have he1 : e₁ (TwoSidedIdeal.Quotient.mk _ (blockIdem s₁ hs₁ u)) =
          Pi.single u (1 : Matrix {i : ι // Quotient.mk hs₁.setoid i = u}
            {i : ι // Quotient.mk hs₁.setoid i = u}
            (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)) := by
        simpa [e₁] using blockIdem_image_pi hs₁ hc u
      have he2 : e₂ (TwoSidedIdeal.Quotient.mk _ (blockIdem s₂ hs₂ (σ u))) =
          Pi.single (σ u) (1 : Matrix {j : ι // Quotient.mk hs₂.setoid j = σ u}
            {j : ι // Quotient.mk hs₂.setoid j = σ u}
            (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)) := by
        simpa [e₂] using blockIdem_image_pi hs₂ hc (σ u)
      dsimp only [fFin, RingEquiv.trans_apply] at hs1
      rw [hr₁_single, ← he1, e₁.symm_apply_apply] at hs1
      rw [hr₂_single, ← he2] at hs1
      simp only [RingEquiv.symm_apply_apply] at hs1
      exact hs1
    rw [RingEquiv.primeRadicalQuotientEquiv_mk, TwoSidedIdeal.Quotient.eq] at hq
    exact hq
  have hsq_pres : ∀ (A : MultiplierFormalMatrix s₁)
    (f' : MultiplierFormalMatrix s₁ ≃+* MultiplierFormalMatrix s₂),
      A ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₁)).primeRadical ^ 2 ↔
        f' A ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₂)).primeRadical ^ 2 := fun A f' ↦ by
    have hmap :=
      TwoSidedIdeal.primeRadical_map_ringEquiv f'
        (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₁))
    rw [TwoSidedIdeal.map_bot] at hmap
    have hpow := TwoSidedIdeal.map_pow_of_surjective f' f'.surjective
      (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₁)).primeRadical 2
    rw [hmap] at hpow
    refine ⟨fun hA ↦ hpow ▸ TwoSidedIdeal.subset_span ⟨A, hA, rfl⟩, fun hfA ↦ ?_⟩
    rw [← hpow, TwoSidedIdeal.mem_map_iff_of_surjective f' f'.surjective] at hfA
    obtain ⟨B, hB, hBA⟩ := hfA
    rwa [← f'.injective hBA]
  have hpr_pres : ∀ A : MultiplierFormalMatrix s₁,
      A ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₁)).primeRadical ↔
        f A ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₂)).primeRadical := fun A ↦ by
    simpa only [pow_one] using
      (by
        have hmap := TwoSidedIdeal.primeRadical_map_ringEquiv f
          (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₁))
        rw [TwoSidedIdeal.map_bot] at hmap
        exact ⟨fun hA ↦ hmap ▸ TwoSidedIdeal.subset_span ⟨A, hA, rfl⟩, fun hfA ↦ by
          rw [← hmap, TwoSidedIdeal.mem_map_iff_of_surjective f f.surjective] at hfA
          obtain ⟨B, hB, hBA⟩ := hfA
          rwa [← f.injective hBA]⟩ :
        A ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₁)).primeRadical ↔
          f A ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₂)).primeRadical)
  have hmid : ∀ u w : Quotient hs₁.setoid, u ≠ w →
      ((¬ ∃ v : Quotient hs₁.setoid, v ≠ u ∧ v ≠ w ∧ hs₁.blockCoeff u v w = 1) ↔
        (¬ ∃ v' : Quotient hs₂.setoid, v' ≠ σ u ∧ v' ≠ σ w ∧
          hs₂.blockCoeff (σ u) v' (σ w) = 1)) := by
    intro u w huw
    rw [← blockIdem_mul_primeRadical_sq_iff hs₁ hc huw,
      ← blockIdem_mul_primeRadical_sq_iff hs₂ hc (σ.injective.ne huw)]
    refine not_congr ⟨fun h B hB ↦ ?_, fun h A hA ↦ ?_⟩
    · have hA_mem : f.symm B ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₁)).primeRadical :=
        (hpr_pres (f.symm B)).mpr (by simpa using hB)
      have h1 : f (blockIdem s₁ hs₁ u * f.symm B * blockIdem s₁ hs₁ w) ∈
          (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₂)).primeRadical ^ 2 :=
        (hsq_pres _ f).mp (h (f.symm B) hA_mem)
      let δu := f (blockIdem s₁ hs₁ u) - blockIdem s₂ hs₂ (σ u)
      let δw := f (blockIdem s₁ hs₁ w) - blockIdem s₂ hs₂ (σ w)
      have hδu : δu ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₂)).primeRadical := hf_idem u
      have hδw : δw ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₂)).primeRadical := hf_idem w
      have hdecomp : blockIdem s₂ hs₂ (σ u) * B * blockIdem s₂ hs₂ (σ w) =
          f (blockIdem s₁ hs₁ u * f.symm B * blockIdem s₁ hs₁ w) -
            (δu * B * f (blockIdem s₁ hs₁ w) + blockIdem s₂ hs₂ (σ u) * B * δw) := by
        simp only [map_mul, f.apply_symm_apply, δu, δw, sub_mul, mul_sub]
        abel
      rw [hdecomp]
      refine (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₂)).primeRadical ^ 2 |>.sub_mem h1 ?_
      rw [sq]
      refine TwoSidedIdeal.add_mem _ ?_ ?_
      · exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_mul hδu hB)
      · rw [mul_assoc]
        exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.mul_mem_mul hB hδw)
    · have hB_mem : f A ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₂)).primeRadical :=
      (hpr_pres A).mp hA
      have h1 : blockIdem s₂ hs₂ (σ u) * f A * blockIdem s₂ hs₂ (σ w) ∈
          (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₂)).primeRadical ^ 2 := h (f A) hB_mem
      let δu := f (blockIdem s₁ hs₁ u) - blockIdem s₂ hs₂ (σ u)
      let δw := f (blockIdem s₁ hs₁ w) - blockIdem s₂ hs₂ (σ w)
      have hδu : δu ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₂)).primeRadical := hf_idem u
      have hδw : δw ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₂)).primeRadical := hf_idem w
      have hdecomp : f (blockIdem s₁ hs₁ u * A * blockIdem s₁ hs₁ w) =
          blockIdem s₂ hs₂ (σ u) * f A * blockIdem s₂ hs₂ (σ w) +
            (δu * f A * f (blockIdem s₁ hs₁ w) + blockIdem s₂ hs₂ (σ u) * f A * δw) := by
        simp only [map_mul, δu, δw, sub_mul, mul_sub]
        abel
      refine (hsq_pres _ f).mpr ?_
      rw [hdecomp]
      refine ((⊥ : TwoSidedIdeal (MultiplierFormalMatrix s₂)).primeRadical ^ 2).add_mem h1 ?_
      rw [sq]
      refine TwoSidedIdeal.add_mem _ ?_ ?_
      · exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_mul hδu hB_mem)
      · rw [mul_assoc]
        exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.mul_mem_mul hB_mem hδw)
  obtain ⟨inst₁, hord₁⟩ := hs₁.exists_linearOrder_eq_ofBlockOrder
  obtain ⟨inst₂, hord₂⟩ := hs₂.exists_linearOrder_eq_ofBlockOrder
  have hbc₁ : ∀ u v w : Quotient hs₁.setoid,
      hs₁.blockCoeff u v w = 1 ↔ @FormalMatrixMultipliers.IsCyclicTriple _ inst₁ u v w := by
    intro u v w
    obtain ⟨i, rfl⟩ := Quotient.exists_rep u
    obtain ⟨j, rfl⟩ := Quotient.exists_rep v
    obtain ⟨k, rfl⟩ := Quotient.exists_rep w
    have hcoeff : (@FormalMatrixMultipliers.ofBlockOrder _ _ R _ inst₁
        (Quotient.mk hs₁.setoid) c hs₁.1) i j k = s₁ i j k := by rw [hord₁]
    rw [FormalMatrixMultipliers.ofBlockOrder_apply, ← hs₁.blockCoeff_mk i j k] at hcoeff
    rw [← hcoeff]
    split_ifs with hct
    · exact iff_of_true rfl hct
    · exact iff_of_false hs₁.ne_one hct
  have hbc₂ : ∀ u v w : Quotient hs₂.setoid,
      hs₂.blockCoeff u v w = 1 ↔ @FormalMatrixMultipliers.IsCyclicTriple _ inst₂ u v w := by
    intro u v w
    obtain ⟨i, rfl⟩ := Quotient.exists_rep u
    obtain ⟨j, rfl⟩ := Quotient.exists_rep v
    obtain ⟨k, rfl⟩ := Quotient.exists_rep w
    have hcoeff : (@FormalMatrixMultipliers.ofBlockOrder _ _ R _ inst₂
        (Quotient.mk hs₂.setoid) c hs₂.1) i j k = s₂ i j k := by rw [hord₂]
    rw [FormalMatrixMultipliers.ofBlockOrder_apply, ← hs₂.blockCoeff_mk i j k] at hcoeff
    rw [← hcoeff]
    split_ifs with hct
    · exact iff_of_true rfl hct
    · exact iff_of_false hs₂.ne_one hct
  have : Finite (Quotient hs₁.setoid) := Finite.of_surjective _ Quotient.mk_surjective
  have : Finite (Quotient hs₂.setoid) := Finite.of_surjective _ Quotient.mk_surjective
  have hcyc : ∀ u w : Quotient hs₁.setoid, u ≠ w →
      ((¬ ∃ v, v ≠ u ∧ v ≠ w ∧ @FormalMatrixMultipliers.IsCyclicTriple _ inst₁ u v w) ↔
        (¬ ∃ v', v' ≠ σ u ∧ v' ≠ σ w ∧
          @FormalMatrixMultipliers.IsCyclicTriple _ inst₂ (σ u) v' (σ w))) := by
    intro u w huw
    have hm := hmid u w huw
    simpa only [hbc₁, hbc₂] using hm
  have hpres := @FormalMatrixMultipliers.isCyclicTriple_preserved_of_cycSucc
    (Quotient hs₁.setoid) (Quotient hs₂.setoid) inst₁ _ inst₂ _ σ hcyc
  have hcoeff_pres : ∀ u v w : Quotient hs₁.setoid,
      hs₂.blockCoeff (σ u) (σ v) (σ w) = hs₁.blockCoeff u v w := by
    intro u v w
    have hiff : hs₂.blockCoeff (σ u) (σ v) (σ w) = 1 ↔ hs₁.blockCoeff u v w = 1 :=
      (hbc₂ _ _ _).trans ((hpres u v w).trans (hbc₁ _ _ _).symm)
    rcases hs₁.blockCoeff_eq_one_or_c u v w with h1 | hc1
    · exact (hiff.mpr h1).trans h1.symm
    · have hne1 : hs₂.blockCoeff (σ u) (σ v) (σ w) ≠ 1 :=
        fun h1' ↦ hs₁.ne_one (hc1.symm.trans (hiff.mp h1'))
      exact ((hs₂.blockCoeff_eq_one_or_c (σ u) (σ v) (σ w)).resolve_left hne1).trans hc1.symm
  obtain ⟨τ, hτ⟩ := perm_of_block_card_eq_general hs₁.setoid hs₂.setoid σ hcard
  refine ⟨τ, ?_⟩
  ext i j k
  rw [FormalMatrixMultipliers.reindex_apply, ← hs₂.blockCoeff_mk (τ i) (τ j) (τ k),
    hτ i, hτ j, hτ k, hcoeff_pres, hs₁.blockCoeff_mk]

/-- **Theorem 4.3 (Necessity)**: When `R ⧸ P(R)` is indecomposable and satisfies the
`(n, m)`-condition, isomorphic `(s1)`-formal matrix rings with `c ∈ P(R)` have principal
multiplier matrices with the same `(c, 1)`-canonical form. -/
theorem sameCanonicalForm_of_ringEquiv_of_isSOne
    [hInd : IsIndecomposable (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)]
    [hInv : IsMatrixSizeInvariant (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)] {n : ℕ}
    {c : R} {s₁ s₂ : FormalMatrixMultipliers (Fin n) R}
    (hs₁ : s₁.IsSOne c) (hs₂ : s₂.IsSOne c) (hc : c ∈ (⊥ : TwoSidedIdeal R).primeRadical)
    (h : Nonempty (MultiplierFormalMatrix s₁ ≃+* MultiplierFormalMatrix s₂)) :
    Matrix.SameCanonicalForm c s₁.principalMatrix s₂.principalMatrix := by
  obtain ⟨τ, hτ⟩ := (ringEquiv_iff_exists_perm_of_isSOne hs₁ hs₂ hc).mp h
  refine (Matrix.sameCanonicalForm_iff_exists_perm hs₁.ne_one
    hs₁.exists_perm_isBlockCanonicalForm hs₂.exists_perm_isBlockCanonicalForm).mpr ⟨τ, ?_⟩
  rw [← FormalMatrixMultipliers.principalMatrix_reindex, hτ]

end SOneIndecomposable

section SOneAnyRing

variable {R : Type*} [Ring R]

/-- **At-most-two-blocks sufficiency for `(s1)`-formal matrix rings**: Over any ring `R`, if `s₁`
and `s₂` are `(s1)`-multiplier families with the same central parameter `c` having at most two
diagonal blocks (`Fintype.card (Quotient hs₁.setoid) ≤ 2`), then matched `(c, 1)`-canonical forms
imply `MultiplierFormalMatrix s₁ ≃+* MultiplierFormalMatrix s₂`. -/
theorem ringEquiv_of_sameCanonicalForm_of_isSOne_of_card_le_two {n : ℕ}
    {c : R} {s₁ s₂ : FormalMatrixMultipliers (Fin n) R}
    (hs₁ : s₁.IsSOne c) (hs₂ : s₂.IsSOne c)
    {instF : Fintype (Quotient hs₁.setoid)} (hcard : @Fintype.card _ instF ≤ 2)
    (h : Matrix.SameCanonicalForm c s₁.principalMatrix s₂.principalMatrix) :
    Nonempty (MultiplierFormalMatrix s₁ ≃+* MultiplierFormalMatrix s₂) := by
  classical
  obtain ⟨τ, hτ⟩ := h.exists_perm_submatrix
  have hp_eq : (s₂.reindex τ).principalMatrix = s₁.principalMatrix := by
    rw [FormalMatrixMultipliers.principalMatrix_reindex, hτ]
  have hs₂' : (s₂.reindex τ).IsSOne c := hs₂.reindex τ
  have hquot_card : ∀ x y z : Quotient hs₁.setoid, x = y ∨ y = z ∨ x = z := fun x y z ↦ by
    let eQ := @Fintype.equivFin (Quotient hs₁.setoid) instF
    have hx := (eQ x).isLt
    have hy := (eQ y).isLt
    have hz := (eQ z).isLt
    by_contra! hne
    have h1 : (eQ x).1 ≠ (eQ y).1 := fun h1' ↦ hne.1 (eQ.injective (Fin.ext h1'))
    have h2 : (eQ y).1 ≠ (eQ z).1 := fun h2' ↦ hne.2.1 (eQ.injective (Fin.ext h2'))
    have h3 : (eQ x).1 ≠ (eQ z).1 := fun h3' ↦ hne.2.2 (eQ.injective (Fin.ext h3'))
    omega
  have heq : s₂.reindex τ = s₁ := by
    ext i j k
    have hp : ∀ u v, (s₂.reindex τ) u v u = s₁ u v u := fun u v ↦ congrFun (congrFun hp_eq u) v
    rcases hquot_card (Quotient.mk hs₁.setoid i) (Quotient.mk hs₁.setoid j)
        (Quotient.mk hs₁.setoid k) with hij | hjk | hik
    · have hij₁ : s₁ i j i = 1 := Quotient.exact hij
      have hij₂ : (s₂.reindex τ) i j i = 1 := (hp i j).trans hij₁
      rw [← hs₂'.blockCoeff_mk i j k,
        (Quotient.sound hij₂ : Quotient.mk hs₂'.setoid i = Quotient.mk hs₂'.setoid j),
        hs₂'.blockCoeff_self_left, ← hs₁.blockCoeff_mk i j k, hij, hs₁.blockCoeff_self_left]
    · have hjk₁ : s₁ j k j = 1 := Quotient.exact hjk
      have hjk₂ : (s₂.reindex τ) j k j = 1 := (hp j k).trans hjk₁
      rw [← hs₂'.blockCoeff_mk i j k,
        (Quotient.sound hjk₂ : Quotient.mk hs₂'.setoid j = Quotient.mk hs₂'.setoid k),
        hs₂'.blockCoeff_self_right, ← hs₁.blockCoeff_mk i j k, hjk, hs₁.blockCoeff_self_right]
    · have hik₁ : s₁ i k i = 1 := Quotient.exact hik
      have hik₂ : (s₂.reindex τ) i k i = 1 := (hp i k).trans hik₁
      by_cases hij : s₁ i j i = 1
      · have hij₂ : (s₂.reindex τ) i j i = 1 := (hp i j).trans hij
        rw [← hs₂'.blockCoeff_mk i j k,
          (Quotient.sound hij₂ : Quotient.mk hs₂'.setoid i = Quotient.mk hs₂'.setoid j),
          hs₂'.blockCoeff_self_left, ← hs₁.blockCoeff_mk i j k,
          (Quotient.sound hij : Quotient.mk hs₁.setoid i = Quotient.mk hs₁.setoid j),
          hs₁.blockCoeff_self_left]
      · have hij_ne : Quotient.mk hs₁.setoid i ≠ Quotient.mk hs₁.setoid j :=
          fun hq ↦ hij (Quotient.exact hq)
        have hij_ne₂ : Quotient.mk hs₂'.setoid i ≠ Quotient.mk hs₂'.setoid j :=
          fun hq ↦ hij ((hp i j).symm.trans (Quotient.exact hq))
        rw [← hs₂'.blockCoeff_mk i j k,
          ← (Quotient.sound hik₂ : Quotient.mk hs₂'.setoid i = Quotient.mk hs₂'.setoid k),
          hs₂'.blockCoeff_self_outer hij_ne₂,
          ← hs₁.blockCoeff_mk i j k, ← hik, hs₁.blockCoeff_self_outer hij_ne]
  exact ⟨((reindexRingEquiv τ).trans (castRingEquiv heq)).symm⟩

end SOneAnyRing

end MultiplierFormalMatrix

end Ring

end PaperLib
