module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ClassicalBase
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.TypeAModel

/-!
# Concrete Standard Chevalley Datum of Type `C_l`

This module constructs the concrete standard Chevalley datum `classicalDatumC l hl` of type `C_l`
(`l ≥ 3`, matrix dimension `2 * l`, Lie algebra `sp_{2l}`) via `mkMatrixChevalleyDatum`.

## Main declarations

- `revC`, `sgnC`, `omegaC`: index reversal `a ↦ 2l - 1 - a`, symplectic signs, and the
  skew-symmetric anti-diagonal bilinear form `Ω_C` on `Fin (2 * l)`.
- `matEC`, `matFC`, `wtC`, `matHC`, `isSerreSystem_C`, `linearIndependent_matHC`, `wBasisC`:
  rational matrix Serre system and `ℤ`-basis of the weight lattice for type `C_l`.
- `classicalDatumC`, `toMatC`: standard matrix Chevalley datum of type `C_l` and its underlying
  `(2l) × (2l)` matrix projection.
- `spCSubalgebra`, `lieImage_classicalDatumC`, `traceBilin_classicalDatumC_nondegenerate`,
  `points_preserve_omegaC`: the symplectic Lie subalgebra `sp_{2l}(K)` over any field `K`; equality
  with the Lie image of `classicalDatumC` and nondegeneracy of the trace bilinear form over
  characteristic-`0` fields (`[CharZero K]`); and preservation of `omegaC l K` by
  `points_preserve_omegaC` over an algebraically closed field of characteristic zero
  (`[IsAlgClosed K] [CharZero K]`).
- `degC`, `hdegC`, `mem_map_parabolicNilradical_C_iff`, `mem_map_borelNilradical_C_iff`,
  `standardParabolic_C_apply_eq_zero`, `borelSubgroup_C_apply_eq_zero`: scale-`2` antisymmetric
  parabolic grading (`degC`, `hdegC`), giving two-way (`↔`) grading characterizations of the matrix
  images of `parabolicNilradical` and `borelNilradical` over `[CharZero K]`, in contrast to the
  one-way (`→`) entry-vanishing conditions on `standardParabolic` and `borelSubgroup` over
  `[CharZero K]`.
- `single_zero_five_mem_spCSubalgebra_three_rat`, `one_notMem_spCSubalgebra_three_rat`: positive
  and negative non-vacuity witnesses for `spCSubalgebra 3 ℚ` on `Matrix (Fin 6) (Fin 6) ℚ`.
-/

public section

universe u

open scoped Matrix

namespace TauCeti.DynkinType

section TypeCDefinitions

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Index reversal `a ↦ 2l - 1 - a` on `Fin (2 * l)`. -/
@[expose] def revC (l : ℕ) (a : Fin (2 * l)) : Fin (2 * l) :=
  ⟨2 * l - 1 - a.1, by omega⟩

/-- Underlying natural-number value of the index reversal `revC l a`. -/
@[simp] theorem revC_val (l : ℕ) (a : Fin (2 * l)) : (revC l a).1 = 2 * l - 1 - a.1 := rfl

/-- The index reversal `revC l` is an involution on `Fin (2 * l)`. -/
@[simp] theorem revC_revC (l : ℕ) (a : Fin (2 * l)) : revC l (revC l a) = a :=
  Fin.ext (by simp only [revC_val]; omega)

/-- The index reversal `revC l` is injective on `Fin (2 * l)`. -/
theorem revC_injective (l : ℕ) : Function.Injective (revC l) := fun a b h ↦ by
  have := congrArg (revC l) h
  simpa only [revC_revC] using this

/-- Equivalence `revC l a = b ↔ a = revC l b` reflecting involutivity of `revC l`. -/
theorem revC_eq_iff (l : ℕ) (a b : Fin (2 * l)) : revC l a = b ↔ a = revC l b :=
  ⟨fun h ↦ by rw [← h, revC_revC], fun h ↦ by rw [h, revC_revC]⟩

/-- Symplectic sign `sgnC l R a` in a ring `R`: `1` if `a.1 < l` and `-1` otherwise. -/
@[expose] def sgnC (l : ℕ) (R : Type*) [Ring R] (a : Fin (2 * l)) : R :=
  if a.1 < l then 1 else -1

/-- Index reversal negates the symplectic sign `sgnC l R` over any ring `R`. -/
@[simp] theorem sgnC_revC (l : ℕ) (R : Type*) [Ring R] (a : Fin (2 * l)) :
    sgnC l R (revC l a) = -sgnC l R a := by
  have ha : a.1 < 2 * l := a.2
  simp only [sgnC, revC_val]
  by_cases h : a.1 < l
  · have h' : ¬(2 * l - 1 - a.1 < l) := by omega
    simp [h, h']
  · have h' : 2 * l - 1 - a.1 < l := by omega
    simp [h, h']

/-- The symplectic sign `sgnC l R a` squares to `1` in any ring `R`. -/
theorem sgnC_mul_self (l : ℕ) (R : Type*) [Ring R] (a : Fin (2 * l)) :
    sgnC l R a * sgnC l R a = 1 := by
  simp only [sgnC]
  split_ifs <;> simp

/-- The symplectic sign `sgnC l K a` is nonzero in any field `K`. -/
theorem sgnC_ne_zero (l : ℕ) (K : Type*) [Field K] (a : Fin (2 * l)) :
    sgnC l K a ≠ 0 := by
  intro h
  have h1 := sgnC_mul_self l K a
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- Skew-symmetric anti-diagonal form `Ω_C` of `Sp_{2l}` with `(Ω_C)_{r, 2l-1-r} = sgnC r`. -/
@[expose] def omegaC (l : ℕ) (R : Type*) [Ring R] :
    Matrix (Fin (2 * l)) (Fin (2 * l)) R :=
  Matrix.of fun r s ↦ if r = revC l s then sgnC l R r else 0

/-- Entry formula for the anti-diagonal symplectic form `omegaC l R` over any ring `R`. -/
theorem omegaC_apply (l : ℕ) (R : Type*) [Ring R] (r s : Fin (2 * l)) :
    omegaC l R r s = if r = revC l s then sgnC l R r else 0 :=
  rfl

/-- The anti-diagonal symplectic form `omegaC l R` is skew-symmetric over any ring `R`. -/
theorem omegaC_transpose (l : ℕ) (R : Type*) [Ring R] : (omegaC l R)ᵀ = -omegaC l R := by
  ext r s
  rw [Matrix.transpose_apply, Matrix.neg_apply, omegaC_apply, omegaC_apply]
  by_cases h : r = revC l s
  · subst h
    simp only [revC_revC, ↓reduceIte, sgnC_revC, neg_neg]
  · have h' : s ≠ revC l r := fun hs ↦ h (by rw [hs, revC_revC])
    simp [h, h']

/-- Simple positive root matrix of type `C_l` in `M_{2l}(ℚ)`:
`E_{i,i+1} - E_{2l-2-i, 2l-1-i}` for `i < l - 1`, and `E_{l-1, l}` for `i = l - 1`. -/
@[expose] def matEC (l : ℕ) (i : Fin (DynkinType.C l).rank) :
    Matrix (Fin (2 * l)) (Fin (2 * l)) ℚ :=
  if h : i.1 + 1 < l then
    Matrix.single ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ 1 -
      Matrix.single ⟨2 * l - 2 - i.1, by omega⟩ ⟨2 * l - 1 - i.1, by omega⟩ 1
  else
    Matrix.single ⟨l - 1, by have := i.2; change i.1 < l at this; omega⟩
      ⟨l, by have := i.2; change i.1 < l at this; omega⟩ 1

/-- Simple negative root matrix of type `C_l`: `(matEC l i)ᵀ`. -/
@[expose] def matFC (l : ℕ) (i : Fin (DynkinType.C l).rank) :
    Matrix (Fin (2 * l)) (Fin (2 * l)) ℚ :=
  (matEC l i)ᵀ

/-- Cartan weight table of the standard `2l`-dimensional representation of `sp_{2l}`. -/
@[expose] def wtC (l : ℕ) (a : Fin (2 * l)) (i : Fin (DynkinType.C l).rank) : ℤ :=
  if i.1 + 1 < l then
    (if a.1 = i.1 then 1 else 0) - (if a.1 = i.1 + 1 then 1 else 0) +
      (if a.1 = 2 * l - 2 - i.1 then 1 else 0) - (if a.1 = 2 * l - 1 - i.1 then 1 else 0)
  else
    (if a.1 = l - 1 then 1 else 0) - (if a.1 = l then 1 else 0)

/-- Simple coroot diagonal matrix `H_i` of type `C_l`. -/
@[expose] def matHC (l : ℕ) (i : Fin (DynkinType.C l).rank) :
    Matrix (Fin (2 * l)) (Fin (2 * l)) ℚ :=
  Matrix.diagonal fun a ↦ (wtC l a i : ℚ)

/-- Index reversal negates the Cartan weight `wtC l a i`. -/
theorem wtC_revC (l : ℕ) (a : Fin (2 * l)) (i : Fin (DynkinType.C l).rank) :
    wtC l (revC l a) i = -wtC l a i := by
  have hi : i.1 < l := i.2
  have ha : a.1 < 2 * l := a.2
  simp only [wtC, revC_val]
  by_cases h : i.1 + 1 < l
  · simp only [h, ↓reduceIte]
    have h1 : (2 * l - 1 - a.1 = i.1) ↔ (a.1 = 2 * l - 1 - i.1) := by omega
    have h2 : (2 * l - 1 - a.1 = i.1 + 1) ↔ (a.1 = 2 * l - 2 - i.1) := by omega
    have h3 : (2 * l - 1 - a.1 = 2 * l - 2 - i.1) ↔ (a.1 = i.1 + 1) := by omega
    have h4 : (2 * l - 1 - a.1 = 2 * l - 1 - i.1) ↔ (a.1 = i.1) := by omega
    simp only [h1, h2, h3, h4]
    ring
  · simp only [h, ↓reduceIte]
    have h1 : (2 * l - 1 - a.1 = l - 1) ↔ (a.1 = l) := by omega
    have h2 : (2 * l - 1 - a.1 = l) ↔ (a.1 = l - 1) := by omega
    simp only [h1, h2]
    ring

private theorem wtC_of_lt_of_lt (l : ℕ) {a : Fin (2 * l)} (ha : a.1 < l)
    {i : Fin (DynkinType.C l).rank} (hi : i.1 + 1 < l) :
    wtC l a i = (if a.1 = i.1 then 1 else 0) - (if a.1 = i.1 + 1 then 1 else 0) := by
  have h1 : a.1 ≠ 2 * l - 2 - i.1 := by omega
  have h2 : a.1 ≠ 2 * l - 1 - i.1 := by omega
  simp [wtC, hi, h1, h2]

private theorem wtC_of_lt_of_last (l : ℕ) {a : Fin (2 * l)} (ha : a.1 < l)
    {i : Fin (DynkinType.C l).rank} (hi : ¬(i.1 + 1 < l)) :
    wtC l a i = if a.1 = l - 1 then 1 else 0 := by
  have h1 : a.1 ≠ l := by omega
  simp [wtC, hi, h1]

/-- Explicit formula for `matEC l i` when `i.1 + 1 < l` (difference of two matrix units). -/
theorem matEC_eq_of_lt (l : ℕ) {i : Fin (DynkinType.C l).rank} (hi : i.1 + 1 < l) :
    matEC l i =
      Matrix.single ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ 1 -
        Matrix.single ⟨2 * l - 2 - i.1, by omega⟩ ⟨2 * l - 1 - i.1, by omega⟩ 1 := by
  simp only [matEC, hi, ↓reduceDIte]

/-- Explicit formula for `matEC l i` at the last node (`¬(i.1 + 1 < l)`): `E_{l-1, l}`. -/
theorem matEC_eq_last (l : ℕ) {i : Fin (DynkinType.C l).rank} (hi : ¬(i.1 + 1 < l)) :
    matEC l i =
      Matrix.single ⟨l - 1, by have := i.2; change i.1 < l at this; omega⟩
        ⟨l, by have := i.2; change i.1 < l at this; omega⟩ 1 := by
  simp only [matEC, hi, ↓reduceDIte]

/-- Explicit formula for `matFC l i` when `i.1 + 1 < l` (difference of two matrix units). -/
theorem matFC_eq_of_lt (l : ℕ) {i : Fin (DynkinType.C l).rank} (hi : i.1 + 1 < l) :
    matFC l i =
      Matrix.single ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ 1 -
        Matrix.single ⟨2 * l - 1 - i.1, by omega⟩ ⟨2 * l - 2 - i.1, by omega⟩ 1 := by
  ext r s
  rw [matFC, Matrix.transpose_apply, matEC_eq_of_lt l hi]
  simp only [Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, and_comm, eq_comm]

/-- Explicit formula for `matFC l i` at the last node (`¬(i.1 + 1 < l)`): `E_{l, l-1}`. -/
theorem matFC_eq_last (l : ℕ) {i : Fin (DynkinType.C l).rank} (hi : ¬(i.1 + 1 < l)) :
    matFC l i =
      Matrix.single ⟨l, by have := i.2; change i.1 < l at this; omega⟩
        ⟨l - 1, by have := i.2; change i.1 < l at this; omega⟩ 1 := by
  ext r s
  rw [matFC, Matrix.transpose_apply, matEC_eq_last l hi]
  simp only [Matrix.single_apply, Fin.ext_iff, and_comm, eq_comm]

private theorem cartanMatrixT_C_apply (l : ℕ) (i j : Fin (DynkinType.C l).rank) :
    (DynkinType.C l).cartanMatrixᵀ i j =
      if j.1 = i.1 then 2
      else if j.1 + 1 = i.1 then -1
      else if i.1 + 1 = j.1 then (if j.1 = l - 1 then -2 else -1)
      else 0 := by
  rw [Matrix.transpose_apply, cartanMatrix_C]
  change (if j = i then 2 else _) = _
  simp only [Fin.ext_iff]

private theorem matEC_apply (l : ℕ) (i : Fin (DynkinType.C l).rank) (r s : Fin (2 * l)) :
    matEC l i r s =
      if i.1 + 1 < l then
        (if r.1 = i.1 ∧ s.1 = i.1 + 1 then 1 else 0) -
          (if r.1 = 2 * l - 2 - i.1 ∧ s.1 = 2 * l - 1 - i.1 then 1 else 0)
      else
        if r.1 = l - 1 ∧ s.1 = l then 1 else 0 := by
  by_cases hi : i.1 + 1 < l
  · rw [matEC_eq_of_lt l hi]
    simp only [hi, ↓reduceIte, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, eq_comm]
  · rw [matEC_eq_last l hi]
    simp only [hi, ↓reduceIte, Matrix.single_apply, Fin.ext_iff, eq_comm]

private theorem matFC_apply (l : ℕ) (i : Fin (DynkinType.C l).rank) (r s : Fin (2 * l)) :
    matFC l i r s =
      if i.1 + 1 < l then
        (if r.1 = i.1 + 1 ∧ s.1 = i.1 then 1 else 0) -
          (if r.1 = 2 * l - 1 - i.1 ∧ s.1 = 2 * l - 2 - i.1 then 1 else 0)
      else
        if r.1 = l ∧ s.1 = l - 1 then 1 else 0 := by
  rw [matFC, Matrix.transpose_apply, matEC_apply]
  by_cases hi : i.1 + 1 < l <;> simp only [hi, ↓reduceIte, and_comm]

private theorem matEC_ne_zero_imp (l : ℕ) {i : Fin (DynkinType.C l).rank}
    {r s : Fin (2 * l)} (h : matEC l i r s ≠ 0) :
    (i.1 + 1 < l ∧ ((r.1 = i.1 ∧ s.1 = i.1 + 1) ∨
        (r.1 = 2 * l - 2 - i.1 ∧ s.1 = 2 * l - 1 - i.1))) ∨
      (¬(i.1 + 1 < l) ∧ r.1 = l - 1 ∧ s.1 = l) := by
  rw [matEC_apply] at h
  by_cases hi : i.1 + 1 < l
  · left
    refine ⟨hi, ?_⟩
    simp only [hi, ↓reduceIte] at h
    by_contra hnot
    push Not at hnot
    have h1 : ¬(r.1 = i.1 ∧ s.1 = i.1 + 1) := fun ⟨a, b⟩ ↦ hnot.1 a b
    have h2 : ¬(r.1 = 2 * l - 2 - i.1 ∧ s.1 = 2 * l - 1 - i.1) := fun ⟨a, b⟩ ↦ hnot.2 a b
    simp [h1, h2] at h
  · right
    refine ⟨hi, ?_⟩
    simp only [hi, ↓reduceIte] at h
    by_contra hnot
    simp [hnot] at h

private theorem matFC_ne_zero_imp (l : ℕ) {i : Fin (DynkinType.C l).rank}
    {r s : Fin (2 * l)} (h : matFC l i r s ≠ 0) :
    (i.1 + 1 < l ∧ ((r.1 = i.1 + 1 ∧ s.1 = i.1) ∨
        (r.1 = 2 * l - 1 - i.1 ∧ s.1 = 2 * l - 2 - i.1))) ∨
      (¬(i.1 + 1 < l) ∧ r.1 = l ∧ s.1 = l - 1) := by
  rw [matFC, Matrix.transpose_apply] at h
  rcases matEC_ne_zero_imp l h with ⟨hi, ⟨hr, hs⟩ | ⟨hr, hs⟩⟩ | ⟨hi, hr, hs⟩
  · exact Or.inl ⟨hi, Or.inl ⟨hs, hr⟩⟩
  · exact Or.inl ⟨hi, Or.inr ⟨hs, hr⟩⟩
  · exact Or.inr ⟨hi, hs, hr⟩

/-- Every simple positive root matrix `matEC l i` has square zero. -/
theorem matEC_sq (l : ℕ) (i : Fin (DynkinType.C l).rank) : matEC l i ^ 2 = 0 := by
  have hi_lt : i.1 < l := i.2
  by_cases hi : i.1 + 1 < l
  · rw [sq, matEC_eq_of_lt l hi]
    simp only [sub_mul, mul_sub, matrix_single_mul_single]
    have h1 : (⟨i.1 + 1, by omega⟩ : Fin (2 * l)) ≠ ⟨i.1, by omega⟩ := by
      simp [Fin.ext_iff]
    have h2 : (⟨i.1 + 1, by omega⟩ : Fin (2 * l)) ≠ ⟨2 * l - 2 - i.1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have h3 : (⟨2 * l - 1 - i.1, by omega⟩ : Fin (2 * l)) ≠ ⟨i.1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have h4 : (⟨2 * l - 1 - i.1, by omega⟩ : Fin (2 * l)) ≠ ⟨2 * l - 2 - i.1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    simp [h1, h2, h3, h4]
  · rw [sq, matEC_eq_last l hi, matrix_single_mul_single]
    have h1 : (⟨l, by omega⟩ : Fin (2 * l)) ≠ ⟨l - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    simp [h1]

/-- Every simple negative root matrix `matFC l i` has square zero. -/
theorem matFC_sq (l : ℕ) (i : Fin (DynkinType.C l).rank) : matFC l i ^ 2 = 0 := by
  rw [sq, matFC, ← Matrix.transpose_mul, ← sq, matEC_sq, Matrix.transpose_zero]

private theorem matEC_lie_matFC_same (l : ℕ) (i : Fin (DynkinType.C l).rank) :
    ⁅matEC l i, matFC l i⁆ = matHC l i := by
  have hi_lt : i.1 < l := i.2
  ext r s
  change (matEC l i * matFC l i - matFC l i * matEC l i) r s = matHC l i r s
  rw [Matrix.sub_apply, matHC, Matrix.diagonal_apply]
  by_cases hi : i.1 + 1 < l
  · rw [matEC_eq_of_lt l hi, matFC_eq_of_lt l hi]
    simp only [sub_mul, mul_sub, matrix_single_mul_single]
    have h1 : (⟨i.1 + 1, by omega⟩ : Fin (2 * l)) ≠ ⟨2 * l - 1 - i.1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have h2 : (⟨2 * l - 1 - i.1, by omega⟩ : Fin (2 * l)) ≠ ⟨i.1 + 1, by omega⟩ := h1.symm
    have h3 : (⟨i.1, by omega⟩ : Fin (2 * l)) ≠ ⟨2 * l - 2 - i.1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have h4 : (⟨2 * l - 2 - i.1, by omega⟩ : Fin (2 * l)) ≠ ⟨i.1, by omega⟩ := h3.symm
    simp only [↓reduceIte, h1, h2, h3, h4, mul_one, sub_zero, zero_sub, sub_neg_eq_add,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.single_apply, wtC, hi, Int.cast_sub, Int.cast_add,
      Int.cast_ite, Int.cast_one, Int.cast_zero, Fin.ext_iff]
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte, and_self, eq_comm]
      ring
    · have hrs' : r.1 ≠ s.1 := fun h ↦ hrs (Fin.ext h)
      have ha : ¬(i.1 = r.1 ∧ i.1 = s.1) := fun ⟨a, b⟩ ↦ hrs' (a.symm.trans b)
      have hb : ¬(2 * l - 2 - i.1 = r.1 ∧ 2 * l - 2 - i.1 = s.1) :=
        fun ⟨a, b⟩ ↦ hrs' (a.symm.trans b)
      have hc : ¬(i.1 + 1 = r.1 ∧ i.1 + 1 = s.1) := fun ⟨a, b⟩ ↦ hrs' (a.symm.trans b)
      have hd : ¬(2 * l - 1 - i.1 = r.1 ∧ 2 * l - 1 - i.1 = s.1) :=
        fun ⟨a, b⟩ ↦ hrs' (a.symm.trans b)
      simp [hrs', ha, hb, hc, hd]
  · rw [matEC_eq_last l hi, matFC_eq_last l hi, matrix_single_mul_single, matrix_single_mul_single]
    simp only [↓reduceIte, mul_one, Matrix.single_apply, wtC, hi, Int.cast_sub,
      Int.cast_ite, Int.cast_one, Int.cast_zero, Fin.ext_iff]
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte, and_self, eq_comm]
    · have hrs' : r.1 ≠ s.1 := fun h ↦ hrs (Fin.ext h)
      have ha : ¬(l - 1 = r.1 ∧ l - 1 = s.1) := fun ⟨a, b⟩ ↦ hrs' (a.symm.trans b)
      have hb : ¬(l = r.1 ∧ l = s.1) := fun ⟨a, b⟩ ↦ hrs' (a.symm.trans b)
      simp [hrs', ha, hb]

private theorem matEC_lie_matFC_ne (l : ℕ) {i j : Fin (DynkinType.C l).rank} (hij : i ≠ j) :
    ⁅matEC l i, matFC l j⁆ = 0 := by
  have hi_lt : i.1 < l := i.2
  have hj_lt : j.1 < l := j.2
  have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  ext r s
  change (matEC l i * matFC l j - matFC l j * matEC l i) r s = 0
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sub_eq_zero]
  have hL : ∀ k : Fin (2 * l), matEC l i r k * matFC l j k s = 0 := by
    intro k
    by_contra h
    have h1 := matEC_ne_zero_imp l (left_ne_zero_of_mul h)
    have h2 := matFC_ne_zero_imp l (right_ne_zero_of_mul h)
    rcases h1 with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩ <;>
      rcases h2 with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩ <;> omega
  have hR : ∀ k : Fin (2 * l), matFC l j r k * matEC l i k s = 0 := by
    intro k
    by_contra h
    have h1 := matFC_ne_zero_imp l (left_ne_zero_of_mul h)
    have h2 := matEC_ne_zero_imp l (right_ne_zero_of_mul h)
    rcases h1 with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩ <;>
      rcases h2 with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩ <;> omega
  rw [Finset.sum_eq_zero fun k _ ↦ hL k, Finset.sum_eq_zero fun k _ ↦ hR k]

private theorem wtC_step_eq_cartanMatrixT_C (l : ℕ) (i j : Fin (DynkinType.C l).rank) :
    wtC l ⟨j.1, by have := j.2; change j.1 < l at this; omega⟩ i -
        wtC l ⟨j.1 + 1, by have := j.2; change j.1 < l at this; omega⟩ i =
      (DynkinType.C l).cartanMatrixᵀ i j := by
  have hi_lt : i.1 < l := i.2
  have hj_lt : j.1 < l := j.2
  rw [cartanMatrixT_C_apply]
  by_cases hj : j.1 + 1 < l
  · by_cases hi : i.1 + 1 < l
    · rw [wtC_of_lt_of_lt l hj_lt hi, wtC_of_lt_of_lt l hj hi]
      by_cases hji : j.1 = i.1
      · simp [hji]
      · by_cases h1 : j.1 + 1 = i.1
        · simp [hji, h1, show j.1 ≠ i.1 + 1 by omega]
        · by_cases h2 : i.1 + 1 = j.1
          · have hjl : j.1 ≠ l - 1 := by omega
            simp [hji, h1, h2, hjl]
          · simp [hji, h1, h2, show j.1 ≠ i.1 + 1 by omega]
    · rw [wtC_of_lt_of_last l hj_lt hi, wtC_of_lt_of_last l hj hi]
      have hji : j.1 ≠ i.1 := by omega
      have h2 : i.1 + 1 ≠ j.1 := by omega
      by_cases h1 : j.1 + 1 = i.1
      · have hjl : j.1 ≠ l - 1 := by omega
        have hj1l : j.1 + 1 = l - 1 := by omega
        simp only [eq_false hji, eq_true h1, eq_false hjl, eq_true hj1l, ↓reduceIte]
        norm_num
      · simp [hji, h1, h2, show j.1 ≠ l - 1 by omega, show j.1 + 1 ≠ l - 1 by omega]
  · have hjl : j.1 = l - 1 := by omega
    have hrev_eq : (⟨j.1 + 1, by omega⟩ : Fin (2 * l)) =
        revC l ⟨j.1, by omega⟩ := Fin.ext (by simp [revC_val]; omega)
    rw [hrev_eq, wtC_revC, sub_neg_eq_add]
    by_cases hi : i.1 + 1 < l
    · rw [wtC_of_lt_of_lt l hj_lt hi]
      have hji : j.1 ≠ i.1 := by omega
      have h1 : j.1 + 1 ≠ i.1 := by omega
      by_cases h2 : i.1 + 1 = j.1
      · have h2' : j.1 = i.1 + 1 := h2.symm
        simp only [eq_false hji, eq_false h1, eq_true h2, eq_true h2', eq_true hjl, ↓reduceIte]
        norm_num
      · simp [hji, h1, h2, show j.1 ≠ i.1 + 1 by omega]
    · rw [wtC_of_lt_of_last l hj_lt hi]
      have hji : j.1 = i.1 := by omega
      have hil : i.1 = l - 1 := by omega
      simp [hji, hil]

private theorem matHC_lie_matEC (l : ℕ) (i j : Fin (DynkinType.C l).rank) :
    ⁅matHC l i, matEC l j⁆ = ((DynkinType.C l).cartanMatrixᵀ i j) • matEC l j := by
  have hj_lt : j.1 < l := j.2
  have hjl : j.1 < 2 * l := by omega
  have hjl1 : j.1 + 1 < 2 * l := by omega
  ext r s
  change (matHC l i * matEC l j - matEC l j * matHC l i) r s =
    (((DynkinType.C l).cartanMatrixᵀ i j) • matEC l j) r s
  rw [Matrix.sub_apply, matHC, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    zsmul_eq_mul]
  by_cases h0 : matEC l j r s = 0
  · simp [h0]
  · have hwt : wtC l r i - wtC l s i = (DynkinType.C l).cartanMatrixᵀ i j := by
      have hstep := wtC_step_eq_cartanMatrixT_C l i j
      rcases matEC_ne_zero_imp l h0 with ⟨hj, ⟨hr, hs⟩ | ⟨hr, hs⟩⟩ | ⟨hj, hr, hs⟩
      · have hr' : r = ⟨j.1, hjl⟩ := Fin.ext hr
        have hs' : s = ⟨j.1 + 1, hjl1⟩ := Fin.ext hs
        rw [hr', hs']; exact hstep
      · have hr' : r = revC l ⟨j.1 + 1, hjl1⟩ := Fin.ext (by simp [revC_val]; omega)
        have hs' : s = revC l ⟨j.1, hjl⟩ := Fin.ext (by simp [revC_val]; omega)
        rw [hr', hs', wtC_revC, wtC_revC]; linarith
      · have hr' : r = ⟨j.1, hjl⟩ := Fin.ext (by dsimp; omega)
        have hs' : s = ⟨j.1 + 1, hjl1⟩ := Fin.ext (by dsimp; omega)
        rw [hr', hs']; exact hstep
    have hwtQ : (wtC l r i : ℚ) - (wtC l s i : ℚ) = ((DynkinType.C l).cartanMatrixᵀ i j : ℚ) := by
      exact_mod_cast hwt
    calc (wtC l r i : ℚ) * matEC l j r s - matEC l j r s * (wtC l s i : ℚ)
        = ((wtC l r i : ℚ) - (wtC l s i : ℚ)) * matEC l j r s := by ring
      _ = ((DynkinType.C l).cartanMatrixᵀ i j : ℚ) * matEC l j r s := by rw [hwtQ]

private theorem serre_E_C (l : ℕ) (i j : Fin (DynkinType.C l).rank) :
    ((LieAlgebra.ad ℚ (Matrix (Fin (2 * l)) (Fin (2 * l)) ℚ) (matEC l i)) ^
        (-(DynkinType.C l).cartanMatrixᵀ i j).toNat)
      ⁅matEC l i, matEC l j⁆ = 0 := by
  by_cases hij : i = j
  · subst hij; simp
  have hi_lt : i.1 < l := i.2
  have hj_lt : j.1 < l := j.2
  have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  have hsq := matEC_sq l i
  have had2 : ∀ X : Matrix (Fin (2 * l)) (Fin (2 * l)) ℚ,
      ⁅matEC l i, ⁅matEC l i, X⁆⁆ = -(2 : ℚ) • (matEC l i * X * matEC l i) := by
    intro X
    change matEC l i * (matEC l i * X - X * matEC l i) -
        (matEC l i * X - X * matEC l i) * matEC l i = _
    have h2 : matEC l i * matEC l i = 0 := by rw [← sq, hsq]
    rw [mul_sub, sub_mul, ← Matrix.mul_assoc, h2, Matrix.zero_mul, Matrix.mul_assoc X, h2,
      Matrix.mul_zero, zero_sub, sub_zero, neg_smul, two_smul, ← Matrix.mul_assoc]
    abel
  rw [cartanMatrixT_C_apply]
  have hji : j.1 ≠ i.1 := hne.symm
  simp only [hji, ↓reduceIte]
  by_cases h1 : j.1 + 1 = i.1
  · simp only [h1, ↓reduceIte]
    change ⁅matEC l i, ⁅matEC l i, matEC l j⁆⁆ = 0
    rw [had2]
    have hmid : matEC l i * matEC l j * matEC l i = 0 := by
      ext r s
      simp only [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_contra h
      have h' := left_ne_zero_of_mul h
      have ha := matEC_ne_zero_imp l (left_ne_zero_of_mul h')
      have hb := matEC_ne_zero_imp l (right_ne_zero_of_mul h')
      have hc := matEC_ne_zero_imp l (right_ne_zero_of_mul h)
      rcases ha with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩ <;>
        rcases hb with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩ <;>
          rcases hc with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩ <;> omega
    rw [hmid, smul_zero]
  · by_cases h2 : i.1 + 1 = j.1
    · by_cases hjl : j.1 = l - 1
      · simp only [eq_false h1, eq_true h2, eq_true hjl, ↓reduceIte]
        change ⁅matEC l i, ⁅matEC l i, ⁅matEC l i, matEC l j⁆⁆⁆ = 0
        rw [had2]
        have h3 : matEC l i * ⁅matEC l i, matEC l j⁆ * matEC l i = 0 := by
          change matEC l i * (matEC l i * matEC l j - matEC l j * matEC l i) * matEC l i = 0
          have h2' : matEC l i * matEC l i = 0 := by rw [← sq, hsq]
          rw [mul_sub, sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2', Matrix.zero_mul,
            Matrix.zero_mul, Matrix.mul_assoc (matEC l i * matEC l j), h2', Matrix.mul_zero,
            sub_self]
        rw [h3, smul_zero]
      · simp only [h1, h2, hjl, ↓reduceIte]
        change ⁅matEC l i, ⁅matEC l i, matEC l j⁆⁆ = 0
        rw [had2]
        have hmid : matEC l i * matEC l j * matEC l i = 0 := by
          ext r s
          simp only [Matrix.mul_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          by_contra h
          have h' := left_ne_zero_of_mul h
          have ha := matEC_ne_zero_imp l (left_ne_zero_of_mul h')
          have hb := matEC_ne_zero_imp l (right_ne_zero_of_mul h')
          have hc := matEC_ne_zero_imp l (right_ne_zero_of_mul h)
          rcases ha with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩ <;>
            rcases hb with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩ <;>
              rcases hc with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩ <;> omega
        rw [hmid, smul_zero]
    · simp only [h1, h2, ↓reduceIte]
      change ⁅matEC l i, matEC l j⁆ = 0
      ext r s
      change (matEC l i * matEC l j - matEC l j * matEC l i) r s = 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sub_eq_zero]
      have hcomm : ∀ a b : Fin (DynkinType.C l).rank,
          a.1 ≠ b.1 → a.1 + 1 ≠ b.1 → b.1 + 1 ≠ a.1 →
          ∀ k : Fin (2 * l), matEC l a r k * matEC l b k s = 0 := by
        intro a b hab h1' h2' k
        have ha_lt : a.1 < l := a.2
        have hb_lt : b.1 < l := b.2
        by_contra h
        have ha := matEC_ne_zero_imp l (left_ne_zero_of_mul h)
        have hb := matEC_ne_zero_imp l (right_ne_zero_of_mul h)
        rcases ha with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩ <;>
          rcases hb with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩ <;> omega
      rw [Finset.sum_eq_zero fun k _ ↦ hcomm i j hne h2 h1 k,
        Finset.sum_eq_zero fun k _ ↦ hcomm j i hji h1 h2 k]

/-- `(matHC l, matEC l, matFC l)` is a Serre system for `(C l).cartanMatrixᵀ`. -/
theorem isSerreSystem_C (l : ℕ) :
    TauCeti.IsSerreSystem ℚ (DynkinType.C l).cartanMatrixᵀ
      (matHC l) (matEC l) (matFC l) := by
  refine isSerreSystem_of_diagConjTranspose (fun _ ↦ (1 : ℚ)) (fun _ ↦ one_ne_zero)
    (fun i ↦ ⟨fun a ↦ (wtC l a i : ℚ), rfl⟩)
    (fun i ↦ by simp [matFC])
    (matEC_lie_matFC_same l) (fun i j hij ↦ matEC_lie_matFC_ne l hij)
    (matHC_lie_matEC l) (serre_E_C l)

/-- The simple coroot diagonal matrices `matHC l` are linearly independent over `ℚ`. -/
theorem linearIndependent_matHC (l : ℕ) : LinearIndependent ℚ (matHC l) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hval : ∀ a : Fin (2 * l), ∑ i : Fin (DynkinType.C l).rank, g i * (wtC l a i : ℚ) = 0 := by
    intro a
    have h := congrFun (congrFun hg a) a
    simp only [Matrix.sum_apply, Matrix.smul_apply, matHC, Matrix.diagonal_apply, ↓reduceIte,
      smul_eq_mul, Matrix.zero_apply] at h
    exact h
  have hdiag : ∀ i : Fin (DynkinType.C l).rank,
      (wtC l ⟨i.1, by have := i.2; change i.1 < l at this; omega⟩ i : ℚ) = 1 := by
    intro i
    have hi_lt : i.1 < l := i.2
    by_cases hi : i.1 + 1 < l
    · rw [wtC_of_lt_of_lt l hi_lt hi]; simp
    · rw [wtC_of_lt_of_last l hi_lt hi]; simp [show i.1 = l - 1 by omega]
  have hind : ∀ k : ℕ, (hk : k < (DynkinType.C l).rank) → g ⟨k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hk_l : 0 < l := hk
      have h0 := hval ⟨0, by omega⟩
      rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin (DynkinType.C l).rank)] at h0
      · rw [hdiag ⟨0, hk⟩, mul_one] at h0; exact h0
      · intro i _ hi
        have hi_lt : i.1 < l := i.2
        have hne : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        have hwt : wtC l ⟨0, by omega⟩ i = 0 := by
          by_cases h1 : i.1 + 1 < l
          · rw [wtC_of_lt_of_lt l hk_l h1]; simp [hne.symm]
          · rw [wtC_of_lt_of_last l hk_l h1]; simp [show 0 ≠ l - 1 by omega]
        rw [hwt, Int.cast_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ k ih =>
      intro hk
      have hk_l : k + 1 < l := hk
      have hstep := hval ⟨k + 1, by omega⟩
      have hterm : ∀ i : Fin (DynkinType.C l).rank, i ≠ ⟨k + 1, hk⟩ →
          g i * (wtC l ⟨k + 1, by omega⟩ i : ℚ) = 0 := by
        intro i hi
        have hi_lt : i.1 < l := i.2
        by_cases hik : i.1 = k
        · have heq : i = ⟨k, by change k < l; omega⟩ := Fin.ext hik
          rw [heq, ih (by change k < l; omega), zero_mul]
        · have hne : i.1 ≠ k + 1 := fun h ↦ hi (Fin.ext h)
          have hwt : wtC l ⟨k + 1, by omega⟩ i = 0 := by
            by_cases h1 : i.1 + 1 < l
            · rw [wtC_of_lt_of_lt l hk_l h1]; simp [hne.symm, Ne.symm hik]
            · rw [wtC_of_lt_of_last l hk_l h1]; simp [show k + 1 ≠ l - 1 by omega]
          rw [hwt, Int.cast_zero, mul_zero]
      rw [Finset.sum_eq_single (⟨k + 1, hk⟩ : Fin (DynkinType.C l).rank)
        (fun i _ hi ↦ hterm i hi) (fun h ↦ (h (Finset.mem_univ _)).elim)] at hstep
      rw [hdiag ⟨k + 1, hk⟩, mul_one] at hstep; exact hstep
  intro i
  exact hind i.1 i.2

/-- `ℤ`-basis of the weight lattice spanned by `wtC l`. -/
noncomputable def wBasisC (l : ℕ) :
    Module.Basis (Fin (DynkinType.C l).rank) ℤ (Submodule.span ℤ (Set.range (wtC l))) :=
  weightLatticeBasisOfSubfamily (wtC l)
    (fun i : Fin (DynkinType.C l).rank ↦ ⟨i.1, by have := i.2; change i.1 < l at this; omega⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hval : ∀ j : Fin (DynkinType.C l).rank,
          ∑ i : Fin (DynkinType.C l).rank,
            g i * wtC l ⟨i.1, by have := i.2; change i.1 < l at this; omega⟩ j = 0 := by
        intro j
        have h := congrFun hg j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
        exact h
      have hind : ∀ d : ℕ, (hd : d < l) →
          g ⟨l - 1 - d, by change l - 1 - d < l; omega⟩ = 0 := by
        intro d
        induction d with
        | zero =>
          intro hd
          have hlast : l - 1 < (DynkinType.C l).rank := by change l - 1 < l; omega
          have h0 := hval ⟨l - 1, hlast⟩
          rw [Finset.sum_eq_single (⟨l - 1, hlast⟩ : Fin (DynkinType.C l).rank)] at h0
          · have hwt : wtC l ⟨l - 1, by omega⟩ ⟨l - 1, hlast⟩ = 1 := by
              rw [wtC_of_lt_of_last l (by dsimp; omega) (by dsimp; omega)]; simp
            rw [hwt, mul_one] at h0
            have : l - 1 - 0 = l - 1 := by omega
            simpa only [this] using h0
          · intro i _ hi
            have hi_lt : i.1 < l := i.2
            have hne : i.1 ≠ l - 1 := fun h ↦ hi (Fin.ext h)
            have hwt : wtC l ⟨i.1, by omega⟩ ⟨l - 1, hlast⟩ = 0 := by
              rw [wtC_of_lt_of_last l hi_lt (by dsimp; omega)]; simp [hne]
            rw [hwt, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        | succ d ih =>
          intro hd
          have hj_lt : l - 1 - (d + 1) < (DynkinType.C l).rank := by
            change l - 1 - (d + 1) < l; omega
          let j : Fin (DynkinType.C l).rank := ⟨l - 1 - (d + 1), hj_lt⟩
          have hj_lt' : j.1 + 1 < l := by dsimp [j]; omega
          have hstep := hval j
          have hterm : ∀ i : Fin (DynkinType.C l).rank, i ≠ j →
              g i * wtC l ⟨i.1, by have := i.2; change i.1 < l at this; omega⟩ j = 0 := by
            intro i hi
            have hi_lt : i.1 < l := i.2
            have hne : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h)
            by_cases h1 : i.1 = l - 1 - d
            · have heq : i = ⟨l - 1 - d, by change l - 1 - d < l; omega⟩ := Fin.ext h1
              rw [heq, ih (by omega), zero_mul]
            · have hwt : wtC l ⟨i.1, by omega⟩ j = 0 := by
                rw [wtC_of_lt_of_lt l hi_lt hj_lt']
                simp [hne, show i.1 ≠ j.1 + 1 by dsimp [j]; omega]
              rw [hwt, mul_zero]
          rw [Finset.sum_eq_single j (fun i _ hi ↦ hterm i hi)
            (fun h ↦ (h (Finset.mem_univ _)).elim)] at hstep
          have hwt : wtC l ⟨j.1, by omega⟩ j = 1 := by
            rw [wtC_of_lt_of_lt l (by dsimp [j]; omega) hj_lt']; simp
          rw [hwt, mul_one] at hstep
          exact hstep
      intro i
      have hi_lt : i.1 < l := i.2
      have h := hind (l - 1 - i.1) (by omega)
      have heq : (⟨l - 1 - (l - 1 - i.1), by change l - 1 - (l - 1 - i.1) < l; omega⟩ :
          Fin (DynkinType.C l).rank) = i := Fin.ext (by dsimp; omega)
      simpa only [heq] using h)
    (by
      intro a
      by_cases ha : a.1 < l
      · exact Submodule.subset_span ⟨⟨a.1, ha⟩, rfl⟩
      · have hrev_lt : (revC l a).1 < l := by simp only [revC_val]; omega
        have hneg : wtC l a = -wtC l (revC l a) := by
          ext i; simp only [Pi.neg_apply, wtC_revC, neg_neg]
        rw [hneg]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨(revC l a).1, hrev_lt⟩, rfl⟩))

private theorem exists_int_subC {x y : ℚ} (hx : ∃ a : ℤ, (a : ℚ) = x)
    (hy : ∃ b : ℤ, (b : ℚ) = y) : ∃ z : ℤ, (z : ℚ) = x - y := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩; exact ⟨a - b, by push_cast; rfl⟩

private theorem exists_int_iteC {p : Prop} [Decidable p] {x y : ℚ}
    (hx : ∃ a : ℤ, (a : ℚ) = x) (hy : ∃ b : ℤ, (b : ℚ) = y) :
    ∃ z : ℤ, (z : ℚ) = if p then x else y := by
  by_cases h : p <;> simp [h, hx, hy]

/-- The concrete standard Chevalley datum of valid type `C_l` (`(DynkinType.C l).Valid`, i.e.
`l ≥ 3`; `dim = 2l`, Lie algebra `sp_{2l}`). -/
@[expose] noncomputable def classicalDatumC (l : ℕ) (hl : (DynkinType.C l).Valid) :
    ChevalleyDatum (.C l) hl :=
  mkMatrixChevalleyDatum (ht := hl) (matHC l) (matEC l) (matFC l) (isSerreSystem_C l)
    (wtC l) (fun _ ↦ rfl) (linearIndependent_matHC l) 2 (matEC_sq l) (matFC_sq l)
    (fun i ↦ dividedPower_mem_int_of_sq_zero fun r s ↦ by
      rw [matEC_apply]
      exact exists_int_iteC
        (exists_int_subC (exists_int_iteC ⟨1, by norm_num⟩ ⟨0, by norm_num⟩)
          (exists_int_iteC ⟨1, by norm_num⟩ ⟨0, by norm_num⟩))
        (exists_int_iteC ⟨1, by norm_num⟩ ⟨0, by norm_num⟩))
    (fun i ↦ dividedPower_mem_int_of_sq_zero fun r s ↦ by
      rw [matFC_apply]
      exact exists_int_iteC
        (exists_int_subC (exists_int_iteC ⟨1, by norm_num⟩ ⟨0, by norm_num⟩)
          (exists_int_iteC ⟨1, by norm_num⟩ ⟨0, by norm_num⟩))
        (exists_int_iteC ⟨1, by norm_num⟩ ⟨0, by norm_num⟩))
    (wBasisC l)

/-- Underlying `(2l) × (2l)` matrix of a `K`-point of `classicalDatumC l hl` (for any field `K` and
`hl : (DynkinType.C l).Valid`). -/
abbrev toMatC {l : ℕ} {hl : (DynkinType.C l).Valid} {K : Type u}
    [Field K] (g : (classicalDatumC l hl).points K) :
    Matrix (Fin (2 * l)) (Fin (2 * l)) K :=
  g.1.1

/-- For `(DynkinType.C l).Valid`, the standard matrix representation dimension of
`classicalDatumC l hl` is `2 * l`. -/
@[simp] theorem classicalDatumC_dim (l : ℕ) (hl : (DynkinType.C l).Valid) :
    (classicalDatumC l hl).dim = 2 * l := rfl

/-- For `(DynkinType.C l).Valid`, the weight table of `classicalDatumC l hl` equals `wtC l`. -/
@[simp] theorem classicalDatumC_weight (l : ℕ) (hl : (DynkinType.C l).Valid) :
    (classicalDatumC l hl).weight = wtC l := rfl

private theorem matrixRepRat_classicalDatumC (l : ℕ) (hl : (DynkinType.C l).Valid)
    (x : (DynkinType.C l).lieAlgebra hl) :
    (classicalDatumC l hl).matrixRepRat x = matrixSerreLieHom (ht := hl) (isSerreSystem_C l) x :=
  matrixRepRat_mkMatrixChevalleyDatum (ht := hl) _ _ _ _ _ _ _ _ _ _ _ _ _ x

/-- For `(DynkinType.C l).Valid`, matrix image under `classicalDatumC l hl` over a
characteristic-`0` field `K` of the simple positive Chevalley generator `e i` when `i.1 + 1 < l`. -/
theorem matrixRep_classicalDatumC_e_of_lt (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.C l).rank} (hi : i.1 + 1 < l) :
    (classicalDatumC l hl).matrixRep K (1 ⊗ₜ[ℚ] ((DynkinType.C l).lieBasis hl).e i) =
      Matrix.single (⟨i.1, by omega⟩ : Fin (2 * l)) (⟨i.1 + 1, by omega⟩ : Fin (2 * l)) (1 : K) -
        Matrix.single (⟨2 * l - 2 - i.1, by omega⟩ : Fin (2 * l))
          (⟨2 * l - 1 - i.1, by omega⟩ : Fin (2 * l)) (1 : K) := by
  rw [ChevalleyDatum.matrixRep_tmul, one_smul, matrixRepRat_classicalDatumC, matrixSerreLieHom_e]
  refine Matrix.ext fun (r s : Fin (2 * l)) ↦ ?_
  change (matEC l i).map (algebraMap ℚ K) r s = _
  rw [Matrix.map_apply, matEC_apply]
  simp only [hi, ↓reduceIte, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, eq_comm, map_sub]
  congr 1 <;> split_ifs <;> simp

/-- For `(DynkinType.C l).Valid`, matrix image under `classicalDatumC l hl` over a
characteristic-`0` field `K` of the simple positive Chevalley generator `e i` at the last node
(`¬(i.1 + 1 < l)`). -/
theorem matrixRep_classicalDatumC_e_last (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.C l).rank} (hi : ¬(i.1 + 1 < l)) :
    (classicalDatumC l hl).matrixRep K (1 ⊗ₜ[ℚ] ((DynkinType.C l).lieBasis hl).e i) =
      Matrix.single (⟨l - 1, by have := i.2; change i.1 < l at this; omega⟩ : Fin (2 * l))
        (⟨l, by have := i.2; change i.1 < l at this; omega⟩ : Fin (2 * l)) (1 : K) := by
  rw [ChevalleyDatum.matrixRep_tmul, one_smul, matrixRepRat_classicalDatumC, matrixSerreLieHom_e]
  refine Matrix.ext fun (r s : Fin (2 * l)) ↦ ?_
  change (matEC l i).map (algebraMap ℚ K) r s = _
  rw [Matrix.map_apply, matEC_apply]
  simp only [hi, ↓reduceIte, Matrix.single_apply, Fin.ext_iff, eq_comm]
  split_ifs <;> simp

/-- For `(DynkinType.C l).Valid`, matrix image under `classicalDatumC l hl` over a
characteristic-`0` field `K` of the simple negative Chevalley generator `f i` when `i.1 + 1 < l`. -/
theorem matrixRep_classicalDatumC_f_of_lt (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.C l).rank} (hi : i.1 + 1 < l) :
    (classicalDatumC l hl).matrixRep K (1 ⊗ₜ[ℚ] ((DynkinType.C l).lieBasis hl).f i) =
      Matrix.single (⟨i.1 + 1, by omega⟩ : Fin (2 * l)) (⟨i.1, by omega⟩ : Fin (2 * l)) (1 : K) -
        Matrix.single (⟨2 * l - 1 - i.1, by omega⟩ : Fin (2 * l))
          (⟨2 * l - 2 - i.1, by omega⟩ : Fin (2 * l)) (1 : K) := by
  rw [ChevalleyDatum.matrixRep_tmul, one_smul, matrixRepRat_classicalDatumC, matrixSerreLieHom_f]
  refine Matrix.ext fun (r s : Fin (2 * l)) ↦ ?_
  change (matFC l i).map (algebraMap ℚ K) r s = _
  rw [Matrix.map_apply, matFC_apply]
  simp only [hi, ↓reduceIte, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, eq_comm, map_sub]
  congr 1 <;> split_ifs <;> simp

/-- For `(DynkinType.C l).Valid`, matrix image under `classicalDatumC l hl` over a
characteristic-`0` field `K` of the simple negative Chevalley generator `f i` at the last node
(`¬(i.1 + 1 < l)`). -/
theorem matrixRep_classicalDatumC_f_last (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.C l).rank} (hi : ¬(i.1 + 1 < l)) :
    (classicalDatumC l hl).matrixRep K (1 ⊗ₜ[ℚ] ((DynkinType.C l).lieBasis hl).f i) =
      Matrix.single (⟨l, by have := i.2; change i.1 < l at this; omega⟩ : Fin (2 * l))
        (⟨l - 1, by have := i.2; change i.1 < l at this; omega⟩ : Fin (2 * l)) (1 : K) := by
  rw [ChevalleyDatum.matrixRep_tmul, one_smul, matrixRepRat_classicalDatumC, matrixSerreLieHom_f]
  refine Matrix.ext fun (r s : Fin (2 * l)) ↦ ?_
  change (matFC l i).map (algebraMap ℚ K) r s = _
  rw [Matrix.map_apply, matFC_apply]
  simp only [hi, ↓reduceIte, Matrix.single_apply, Fin.ext_iff, eq_comm]
  split_ifs <;> simp

/-! ### Symplectic Lie subalgebra `spCSubalgebra`, Lie image, trace form, and bilinear invariance -/

/-- Symplectic Lie subalgebra `sp_{2l}(K)` of matrices infinitesimally preserving `omegaC l K`. -/
def spCSubalgebra (l : ℕ) (K : Type u) [Field K] :
    LieSubalgebra K (Matrix (Fin (2 * l)) (Fin (2 * l)) K) where
  carrier := { M | Mᵀ * omegaC l K + omegaC l K * M = 0 }
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy ↦ by
    change (x + y)ᵀ * omegaC l K + omegaC l K * (x + y) = 0
    rw [Matrix.transpose_add, add_mul, mul_add]
    calc xᵀ * omegaC l K + yᵀ * omegaC l K + (omegaC l K * x + omegaC l K * y)
        = (xᵀ * omegaC l K + omegaC l K * x) + (yᵀ * omegaC l K + omegaC l K * y) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  smul_mem' := fun c {x} hx ↦ by
    change (c • x)ᵀ * omegaC l K + omegaC l K * (c • x) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
  lie_mem' := fun {x y} hx hy ↦ by
    change (x * y - y * x)ᵀ * omegaC l K + omegaC l K * (x * y - y * x) = 0
    have hx' : xᵀ * omegaC l K = -(omegaC l K * x) := eq_neg_of_add_eq_zero_left hx
    have hy' : yᵀ * omegaC l K = -(omegaC l K * y) := eq_neg_of_add_eq_zero_left hy
    have h1 : yᵀ * (xᵀ * omegaC l K) = omegaC l K * (y * x) := by
      rw [hx', Matrix.mul_neg, ← Matrix.mul_assoc, hy', Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    have h2 : xᵀ * (yᵀ * omegaC l K) = omegaC l K * (x * y) := by
      rw [hy', Matrix.mul_neg, ← Matrix.mul_assoc, hx', Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, sub_mul, mul_sub, Matrix.mul_assoc,
      h1, h2]
    abel

/-- Entrywise characterization of membership in `spCSubalgebra l K` over any field `K`:
`sgnC l K r * M r s + sgnC l K s * M (revC l s) (revC l r) = 0` for all `r, s`. -/
theorem mem_spCSubalgebra_iff (l : ℕ) (K : Type u) [Field K]
    (M : Matrix (Fin (2 * l)) (Fin (2 * l)) K) :
    M ∈ spCSubalgebra l K ↔
      ∀ r s : Fin (2 * l),
        sgnC l K r * M r s + sgnC l K s * M (revC l s) (revC l r) = 0 := by
  have hmul : ∀ r s : Fin (2 * l),
      (Mᵀ * omegaC l K + omegaC l K * M) (revC l r) s =
        -(sgnC l K s * M (revC l s) (revC l r) + sgnC l K r * M r s) := by
    intro r s
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single (revC l s), Finset.sum_eq_single r]
    · rw [Matrix.transpose_apply, omegaC_apply, omegaC_apply]
      simp only [↓reduceIte, sgnC_revC]
      ring
    · intro k _ hk
      rw [omegaC_apply]
      have hne : revC l r ≠ revC l k := fun h ↦ hk (revC_injective l h).symm
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hk; rw [omegaC_apply]; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  constructor
  · intro hM r s
    have h0 := congrFun (congrFun hM (revC l r)) s
    rw [hmul, Matrix.zero_apply] at h0
    linear_combination -h0
  · intro hM
    ext r s
    have h0 := hmul (revC l r) s
    rw [revC_revC] at h0
    rw [h0, Matrix.zero_apply, neg_eq_zero, add_comm]
    simpa only [revC_revC] using hM (revC l r) s

private theorem card_le_sum_two_mul_sub_one (l : ℕ) :
    (Finset.univ.filter fun p : Fin (2 * l) × Fin (2 * l) ↦
      p.1.1 + p.2.1 ≤ 2 * l - 1).card = l * (2 * l + 1) := by
  have hpart : (Finset.univ.filter fun p : Fin (2 * l) × Fin (2 * l) ↦
      p.1.1 + p.2.1 ≤ 2 * l - 1).card =
      ∑ r : Fin (2 * l), (Finset.univ.filter fun s : Fin (2 * l) ↦
        r.1 + s.1 ≤ 2 * l - 1).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
      exact ⟨(q.1, q.2), by simp [hq], rfl⟩
  rw [hpart]
  have hrow : ∀ r : Fin (2 * l),
      (Finset.univ.filter fun s : Fin (2 * l) ↦ r.1 + s.1 ≤ 2 * l - 1).card = 2 * l - r.1 := by
    intro r
    have heq : (Finset.univ.filter fun s : Fin (2 * l) ↦ r.1 + s.1 ≤ 2 * l - 1).map
        ⟨Fin.val, Fin.val_injective⟩ = Finset.range (2 * l - r.1) := by
      ext n
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨s, hs, hns⟩ ↦ by omega, fun hn ↦ ⟨⟨n, by omega⟩, by dsimp; omega, rfl⟩⟩
    have hc := congrArg Finset.card heq
    rw [Finset.card_map, Finset.card_range] at hc
    exact hc
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ 2 * l - r) (2 * l)]
  have hsum : ∀ n : ℕ, 2 * ∑ r ∈ Finset.range n, (n - r) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsub1 : n + 1 - n = 1 := by omega
      rw [Finset.sum_range_succ, hsub1]
      have hshift : ∑ r ∈ Finset.range n, (n + 1 - r) =
          ∑ r ∈ Finset.range n, (n - r + 1) :=
        Finset.sum_congr rfl fun r hr ↦ by rw [Finset.mem_range] at hr; omega
      rw [hshift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one, mul_add, mul_add, ih]
      ring
  have h2 := hsum (2 * l)
  have hmul : 2 * (l * (2 * l + 1)) = 2 * l * (2 * l + 1) := by ring
  omega

/-- The signed matrix-unit difference `Matrix.single a b (sgnC l K b) -
Matrix.single (revC l b) (revC l a) (sgnC l K a)` lies in `spCSubalgebra l K` over any field `K`. -/
theorem single_sub_rev_mem_spCSubalgebra (l : ℕ) (K : Type u) [Field K]
    (a b : Fin (2 * l)) :
    Matrix.single a b (sgnC l K b) -
      Matrix.single (revC l b) (revC l a) (sgnC l K a) ∈ spCSubalgebra l K := by
  rw [mem_spCSubalgebra_iff]
  intro r s
  simp only [Matrix.sub_apply, Matrix.single_apply, mul_sub]
  have h1 : (revC l b = revC l s ∧ revC l a = revC l r) ↔ (a = r ∧ b = s) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨revC_injective l h2, revC_injective l h1⟩,
     fun ⟨h1, h2⟩ ↦ ⟨congrArg (revC l) h2, congrArg (revC l) h1⟩⟩
  have h2 : (a = revC l s ∧ b = revC l r) ↔ (revC l b = r ∧ revC l a = s) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨(revC_eq_iff l b r).mpr h2, (revC_eq_iff l a s).mpr h1⟩,
     fun ⟨h1, h2⟩ ↦ ⟨(revC_eq_iff l a s).mp h2, (revC_eq_iff l b r).mp h1⟩⟩
  have hc1 : sgnC l K r * (if a = r ∧ b = s then sgnC l K b else 0) =
      sgnC l K s * (if revC l b = revC l s ∧ revC l a = revC l r then sgnC l K a else 0) := by
    simp only [h1]
    by_cases h : a = r ∧ b = s
    · rcases h with ⟨rfl, rfl⟩; simp [mul_comm]
    · simp [h]
  have hc2 : sgnC l K s * (if a = revC l s ∧ b = revC l r then sgnC l K b else 0) =
      sgnC l K r * (if revC l b = r ∧ revC l a = s then sgnC l K a else 0) := by
    simp only [h2]
    by_cases h : revC l b = r ∧ revC l a = s
    · rcases h with ⟨rfl, rfl⟩; simp [sgnC_revC, mul_comm]
    · simp [h]
  linear_combination hc1 + hc2

/-- Over any field `K`, every anti-diagonal unit `Matrix.single a (revC l a) 1` lies in
`spCSubalgebra l K`. -/
theorem single_antiDiag_mem_spCSubalgebra (l : ℕ) (K : Type u) [Field K]
    (a : Fin (2 * l)) :
    Matrix.single a (revC l a) (1 : K) ∈ spCSubalgebra l K := by
  rw [mem_spCSubalgebra_iff]
  intro r s
  simp only [Matrix.single_apply]
  have h1 : (a = revC l s ∧ revC l a = revC l r) ↔ (a = r ∧ revC l a = s) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨revC_injective l h2, (revC_eq_iff l a s).mpr h1⟩,
     fun ⟨h1, h2⟩ ↦ ⟨(revC_eq_iff l a s).mp h2, congrArg (revC l) h1⟩⟩
  simp only [h1]
  by_cases h : a = r ∧ revC l a = s
  · rcases h with ⟨rfl, rfl⟩; simp [sgnC_revC]
  · simp [h]

/-- For `(DynkinType.C l).Valid` and any characteristic-`0` field `K`, the Lie algebra image of
`classicalDatumC l hl` equals `spCSubalgebra l K`. -/
theorem lieImage_classicalDatumC (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] :
    (classicalDatumC l hl).lieImage K = spCSubalgebra l K := by
  refine (classicalDatumC l hl).lieImage_eq_of_le_of_finrank K (spCSubalgebra l K) ?_ ?_ ?_
  · intro i
    have hi_lt : i.1 < l := i.2
    by_cases hi : i.1 + 1 < l
    · rw [matrixRep_classicalDatumC_e_of_lt l hl K hi]
      let a : Fin (2 * l) := ⟨i.1, by omega⟩
      let b : Fin (2 * l) := ⟨i.1 + 1, by omega⟩
      have hsa : sgnC l K a = 1 := by simp [sgnC, a, hi_lt]
      have hsb : sgnC l K b = 1 := by simp [sgnC, b, hi]
      have hra : revC l a = ⟨2 * l - 1 - i.1, by omega⟩ := Fin.ext (by simp [revC_val, a])
      have hrb : revC l b = ⟨2 * l - 2 - i.1, by omega⟩ := Fin.ext (by simp [revC_val, b]; omega)
      have hmem := single_sub_rev_mem_spCSubalgebra l K a b
      simp only [a, b, hsa, hsb, hra, hrb] at hmem; exact hmem
    · rw [matrixRep_classicalDatumC_e_last l hl K hi]
      let a : Fin (2 * l) := ⟨l - 1, by omega⟩
      have hra : revC l a = ⟨l, by omega⟩ := Fin.ext (by simp [revC_val, a]; omega)
      have hmem := single_antiDiag_mem_spCSubalgebra l K a
      simp only [a, hra] at hmem; exact hmem
  · intro i
    have hi_lt : i.1 < l := i.2
    by_cases hi : i.1 + 1 < l
    · rw [matrixRep_classicalDatumC_f_of_lt l hl K hi]
      let a : Fin (2 * l) := ⟨i.1 + 1, by omega⟩
      let b : Fin (2 * l) := ⟨i.1, by omega⟩
      have hsa : sgnC l K a = 1 := by simp [sgnC, a, hi]
      have hsb : sgnC l K b = 1 := by simp [sgnC, b, hi_lt]
      have hra : revC l a = ⟨2 * l - 2 - i.1, by omega⟩ := Fin.ext (by simp [revC_val, a]; omega)
      have hrb : revC l b = ⟨2 * l - 1 - i.1, by omega⟩ := Fin.ext (by simp [revC_val, b])
      have hmem := single_sub_rev_mem_spCSubalgebra l K a b
      simp only [a, b, hsa, hsb, hra, hrb] at hmem; exact hmem
    · rw [matrixRep_classicalDatumC_f_last l hl K hi]
      let a : Fin (2 * l) := ⟨l, by omega⟩
      have hra : revC l a = ⟨l - 1, by omega⟩ := Fin.ext (by simp [revC_val, a]; omega)
      have hmem := single_antiDiag_mem_spCSubalgebra l K a
      simp only [a, hra] at hmem; exact hmem
  · let S := Finset.univ.filter fun p : Fin (2 * l) × Fin (2 * l) ↦
      p.1.1 + p.2.1 ≤ 2 * l - 1
    let proj : spCSubalgebra l K →ₗ[K] (S → K) :=
      { toFun := fun M p ↦ M.1 p.1.1 p.1.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective proj := by
      intro M₁ M₂ h
      have hle : ∀ r s : Fin (2 * l), r.1 + s.1 ≤ 2 * l - 1 → M₁.1 r s = M₂.1 r s :=
        fun r s hrs ↦ congrFun h ⟨(r, s), by simp [S, hrs]⟩
      apply Subtype.ext
      ext r s
      by_cases hrs : r.1 + s.1 ≤ 2 * l - 1
      · exact hle r s hrs
      · have hlt' : (revC l s).1 + (revC l r).1 ≤ 2 * l - 1 := by simp only [revC_val]; omega
        have h1 := (mem_spCSubalgebra_iff l K M₁.1).mp M₁.2 r s
        have h2 := (mem_spCSubalgebra_iff l K M₂.1).mp M₂.2 r s
        have he := hle (revC l s) (revC l r) hlt'
        rw [he] at h1
        have hsub : sgnC l K r * (M₁.1 r s - M₂.1 r s) = 0 := by linear_combination h1 - h2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (sgnC_ne_zero l K r))
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Fintype.card_coe, card_le_sum_two_mul_sub_one] at hle
    have hnr : (DynkinType.C l).numRoots = 2 * l ^ 2 := by simp
    have hrk : (DynkinType.C l).rank = l := rfl
    rw [hnr, hrk]
    exact hle.trans_eq (by ring)

/-- For `(DynkinType.C l).Valid` and any characteristic-`0` field `K`, the trace bilinear form on
the Lie image of `classicalDatumC l hl` is nondegenerate. -/
theorem traceBilin_classicalDatumC_nondegenerate (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] :
    ((classicalDatumC l hl).traceBilin K).Nondegenerate := by
  refine ((classicalDatumC l hl).traceBilin_isSymm K).isRefl.nondegenerate_iff_separatingLeft.mpr ?_
  intro X hX
  have hXsp : X.1 ∈ spCSubalgebra l K := by rw [← lieImage_classicalDatumC l hl K]; exact X.2
  have hXeq := (mem_spCSubalgebra_iff l K X.1).mp hXsp
  apply Subtype.ext
  ext (r : Fin (2 * l)) (s : Fin (2 * l))
  let M : Matrix (Fin (2 * l)) (Fin (2 * l)) K := X.1
  let N : Matrix (Fin (2 * l)) (Fin (2 * l)) K :=
    Matrix.single s r (sgnC l K r) - Matrix.single (revC l r) (revC l s) (sgnC l K s)
  have hNmem : N ∈ (classicalDatumC l hl).lieImage K := by
    rw [lieImage_classicalDatumC l hl K]; exact single_sub_rev_mem_spCSubalgebra l K s r
  have htr : (M * N).trace = 0 := by
    have h := hX ⟨N, hNmem⟩
    rw [ChevalleyDatum.traceBilin_apply] at h
    exact h
  have hms : ∀ a b : Fin (2 * l), ∀ c : K, (M * Matrix.single a b c).trace = c * M b a := by
    intro a b c
    rw [Matrix.trace, Finset.sum_eq_single b]
    · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single a]
      · simp only [Matrix.single_apply_same]; ring
      · intro k _ hk; simp [hk.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hk
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hk.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  dsimp only [N] at htr
  rw [Matrix.mul_sub, Matrix.trace_sub, hms s r (sgnC l K r),
    hms (revC l r) (revC l s) (sgnC l K s)] at htr
  have h0 := hXeq r s
  change sgnC l K r * M r s + sgnC l K s * M (revC l s) (revC l r) = 0 at h0
  have h2 : (2 : K) * sgnC l K r * M r s = 0 := by linear_combination htr + h0
  exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero (sgnC_ne_zero l K r))

/-- For `(DynkinType.C l).Valid` and any algebraically closed characteristic-`0` field `K`, every
point of `classicalDatumC l hl` preserves the skew-symmetric form `omegaC l K`. -/
theorem points_preserve_omegaC (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (g : (classicalDatumC l hl).points K) :
    (toMatC g)ᵀ * omegaC l K * toMatC g = omegaC l K := by
  refine (classicalDatumC l hl).points_preserve_bilinForm K (omegaC l K) ?_ ?_ g
  · intro i
    have hmem : (classicalDatumC l hl).matrixRep K (1 ⊗ₜ[ℚ] ((DynkinType.C l).lieBasis hl).e i) ∈
        spCSubalgebra l K := by rw [← lieImage_classicalDatumC l hl K]; exact ⟨_, rfl⟩
    exact hmem
  · intro i
    have hmem : (classicalDatumC l hl).matrixRep K (1 ⊗ₜ[ℚ] ((DynkinType.C l).lieBasis hl).f i) ∈
        spCSubalgebra l K := by rw [← lieImage_classicalDatumC l hl K]; exact ⟨_, rfl⟩
    exact hmem

/-! ### Parabolic grading `degC` (scale `2`), nilradicals, standard parabolic, and Borel subgroup -/

/-- Antisymmetric integer parabolic grading `degC l J` (at scale `2`) for type `C_l`. -/
@[expose] noncomputable def degC (l : ℕ) (J : Set (Fin (DynkinType.C l).rank))
    (a : Fin (2 * l)) : ℤ :=
  if a.1 < l then
    ∑ i : Fin (DynkinType.C l).rank,
      @ite ℤ (a.1 ≤ i.1 ∧ i ∉ J) (Classical.propDecidable _) (if i.1 + 1 < l then 2 else 1) 0
  else
    -(∑ i : Fin (DynkinType.C l).rank,
      @ite ℤ ((revC l a).1 ≤ i.1 ∧ i ∉ J) (Classical.propDecidable _)
        (if i.1 + 1 < l then 2 else 1) 0)

/-- The parabolic grading `degC l J` is antisymmetric under index reversal `revC l`. -/
theorem degC_revC (l : ℕ) (J : Set (Fin (DynkinType.C l).rank)) (a : Fin (2 * l)) :
    degC l J (revC l a) = -degC l J a := by
  have ha : a.1 < 2 * l := a.2
  rw [degC, degC, revC_revC]
  by_cases h1 : a.1 < l
  · have h2 : ¬((revC l a).1 < l) := by simp only [revC_val]; omega
    simp only [eq_true h1, eq_false h2, ↓reduceIte]
  · have h2 : (revC l a).1 < l := by simp only [revC_val]; omega
    simp only [eq_false h1, eq_true h2, ↓reduceIte, neg_neg]

/-- For `(DynkinType.C l).Valid` (`l ≥ 3`), evaluation of `degC` for the maximal parabolic omitting
only the first simple root `0`: `2` at index `0`, `-2` at index `2 * l - 1`, and `0` elsewhere. -/
theorem degC_compl_singleton_zero (l : ℕ) (hl : (DynkinType.C l).Valid)
    (a : Fin (2 * l)) :
    degC l ({⟨0, by have := DynkinType.valid_C.mp hl; change 0 < l; omega⟩}ᶜ) a =
      if a.1 = 0 then 2 else if a.1 = 2 * l - 1 then -2 else 0 := by
  have hl3 : 3 ≤ l := DynkinType.valid_C.mp hl
  let i0 : Fin (DynkinType.C l).rank := ⟨0, by change 0 < l; omega⟩
  have hsum : ∀ n : ℕ, n < l →
      (∑ i : Fin (DynkinType.C l).rank,
        @ite ℤ (n ≤ i.1 ∧ i ∉ ({i0}ᶜ : Set (Fin (DynkinType.C l).rank)))
          (Classical.propDecidable _) (if i.1 + 1 < l then 2 else 1) 0) =
        if n = 0 then 2 else 0 := by
    intro n hn
    rw [Finset.sum_eq_single i0]
    · have h0lt : i0.1 + 1 < l := by dsimp [i0]; omega
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not, and_true, h0lt, ↓reduceIte, i0]
      by_cases h0 : n = 0
      · subst h0; simp
      · have : ¬(n ≤ 0) := by omega
        simp [h0, this]
    · intro i _ hi
      have hnot : ¬(n ≤ i.1 ∧ i ∉ ({i0}ᶜ : Set (Fin (DynkinType.C l).rank))) :=
        fun ⟨_, h⟩ ↦ h hi
      simp only [eq_false hnot, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [degC]
  by_cases ha : a.1 < l
  · simp only [eq_true ha, ↓reduceIte]; rw [hsum a.1 ha]
    have ha2 : a.1 ≠ 2 * l - 1 := by omega
    simp [ha2]
  · have hrev : (revC l a).1 < l := by simp only [revC_val]; omega
    simp only [eq_false ha, ↓reduceIte]; rw [hsum (revC l a).1 hrev]
    have ha0 : a.1 ≠ 0 := by omega
    have hrev0 : ((revC l a).1 = 0) ↔ (a.1 = 2 * l - 1) := by simp only [revC_val]; omega
    simp only [eq_false ha0, ↓reduceIte, hrev0]
    split_ifs <;> rfl

/-- For `(DynkinType.C l).Valid` (`l ≥ 3`), evaluation of `degC` for the maximal parabolic omitting
only the last simple root `l - 1`: `1` for `a.1 < l` and `-1` otherwise. -/
theorem degC_compl_singleton_last (l : ℕ) (hl : (DynkinType.C l).Valid)
    (a : Fin (2 * l)) :
    degC l ({⟨l - 1, by have := DynkinType.valid_C.mp hl; change l - 1 < l; omega⟩}ᶜ) a =
      if a.1 < l then 1 else -1 := by
  have hl3 : 3 ≤ l := DynkinType.valid_C.mp hl
  let il : Fin (DynkinType.C l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
  have hsum : ∀ n : ℕ, n < l →
      (∑ i : Fin (DynkinType.C l).rank,
        @ite ℤ (n ≤ i.1 ∧ i ∉ ({il}ᶜ : Set (Fin (DynkinType.C l).rank)))
          (Classical.propDecidable _) (if i.1 + 1 < l then 2 else 1) 0) = 1 := by
    intro n hn
    rw [Finset.sum_eq_single il]
    · have hok : n ≤ il.1 ∧ il ∉ ({il}ᶜ : Set (Fin (DynkinType.C l).rank)) :=
        ⟨by dsimp [il]; omega, fun h ↦ h rfl⟩
      have hnot : ¬(il.1 + 1 < l) := by dsimp [il]; omega
      simp only [eq_true hok, eq_false hnot, ↓reduceIte]
    · intro i _ hi
      have hnot : ¬(n ≤ i.1 ∧ i ∉ ({il}ᶜ : Set (Fin (DynkinType.C l).rank))) :=
        fun ⟨_, h⟩ ↦ h hi
      simp only [eq_false hnot, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [degC]
  by_cases ha : a.1 < l
  · simp only [eq_true ha, ↓reduceIte]; exact hsum a.1 ha
  · have hrev : (revC l a).1 < l := by simp only [revC_val]; omega
    simp only [eq_false ha, ↓reduceIte]; rw [hsum (revC l a).1 hrev]

/-- Evaluation of the Borel grading `degC l ∅` (for `1 ≤ l`): `(2 * l - 1) - 2 * a`. -/
theorem degC_empty (l : ℕ) (hl : 1 ≤ l) (a : Fin (2 * l)) :
    degC l ∅ a = (2 * l - 1 : ℤ) - 2 * (a.1 : ℤ) := by
  have hsum : ∀ n : ℕ, n < l →
      (∑ i : Fin (DynkinType.C l).rank,
        @ite ℤ (n ≤ i.1 ∧ i ∉ (∅ : Set (Fin (DynkinType.C l).rank)))
          (Classical.propDecidable _) (if i.1 + 1 < l then 2 else 1) 0) =
        (2 * l - 1 : ℤ) - 2 * (n : ℤ) := by
    intro n hn
    classical
    have hsplit : ∀ i : Fin (DynkinType.C l).rank,
        @ite ℤ (n ≤ i.1 ∧ i ∉ (∅ : Set (Fin (DynkinType.C l).rank)))
          (Classical.propDecidable _) (if i.1 + 1 < l then 2 else 1) 0 =
        (if n ≤ i.1 then (2 : ℤ) else 0) - (if i.1 = l - 1 then (1 : ℤ) else 0) := by
      intro i
      have hi_lt : i.1 < l := i.2
      simp only [Set.mem_empty_iff_false, not_false_eq_true, and_true]
      split_ifs <;> omega
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin (DynkinType.C l).rank, if n ≤ i.1 then (2 : ℤ) else 0) =
        2 * ((l : ℤ) - (n : ℤ)) := by
      have hcard : (Finset.univ.filter fun i : Fin (DynkinType.C l).rank ↦ n ≤ i.1).card =
          l - n := by
        have heq : (Finset.univ.filter fun i : Fin (DynkinType.C l).rank ↦ n ≤ i.1).map
            ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico n l := by
          ext k
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, Finset.mem_Ico]
          exact ⟨fun ⟨i, hi, hki⟩ ↦ ⟨hki ▸ hi, hki ▸ i.2⟩,
            fun ⟨ha, hb⟩ ↦ ⟨⟨k, hb⟩, ha, rfl⟩⟩
        have hc := congrArg Finset.card heq
        rw [Finset.card_map, Nat.card_Ico] at hc
        exact hc
      rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
      omega
    have h2 : (∑ i : Fin (DynkinType.C l).rank, if i.1 = l - 1 then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single (⟨l - 1, by change l - 1 < l; omega⟩ : Fin (DynkinType.C l).rank)]
      · simp
      · intro i _ hi; have hne : i.1 ≠ l - 1 := fun h ↦ hi (Fin.ext h); simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1, h2]
    ring
  simp only [degC]
  by_cases ha : a.1 < l
  · simp only [eq_true ha, ↓reduceIte]; exact hsum a.1 ha
  · have hrev : (revC l a).1 < l := by simp only [revC_val]; omega
    simp only [eq_false ha, ↓reduceIte]; rw [hsum (revC l a).1 hrev, revC_val]; omega

/-- For `(DynkinType.C l).Valid`, grade differences `degC l J r - degC l J s` equal twice the
parabolic height of the weight difference `wtC l r - wtC l s` for every parabolic subset `J`. -/
theorem hdegC (l : ℕ) (hl : (DynkinType.C l).Valid)
    (J : Set (Fin (DynkinType.C l).rank)) :
    ∀ r s : Fin (2 * l),
      ((degC l J r - degC l J s : ℤ) : ℚ) =
        ((2 : ℕ) : ℚ) * (DynkinType.C l).parabolicHeight hl J
          (fun k ↦ (((classicalDatumC l hl).weight r k -
            (classicalDatumC l hl).weight s k : ℤ) : ℚ)) := by
  classical
  have hl3 : 3 ≤ l := DynkinType.valid_C.mp hl
  let F : Fin (2 * l) → ℚ := fun a ↦
    ((degC l J a : ℤ) : ℚ) -
      (2 : ℚ) * (DynkinType.C l).parabolicHeight hl J (fun k ↦ ((wtC l a k : ℤ) : ℚ))
  have hF_rev : ∀ a : Fin (2 * l), F (revC l a) = -F a := by
    intro a
    have hwt_neg : (fun k ↦ ((wtC l (revC l a) k : ℤ) : ℚ)) =
        -(fun k ↦ ((wtC l a k : ℤ) : ℚ)) := by
      ext k; simp only [Pi.neg_apply, wtC_revC, Int.cast_neg]
    simp only [F, degC_revC, Int.cast_neg, hwt_neg, map_neg]
    ring
  have hstep : ∀ i : Fin (DynkinType.C l).rank,
      F ⟨i.1, by have := i.2; change i.1 < l at this; omega⟩ =
        F ⟨i.1 + 1, by have := i.2; change i.1 < l at this; omega⟩ := by
    intro i
    have hi_lt : i.1 < l := i.2
    let a : Fin (2 * l) := ⟨i.1, by omega⟩
    let b : Fin (2 * l) := ⟨i.1 + 1, by omega⟩
    have he_ne : (classicalDatumC l hl).matrixRep ℚ
        (1 ⊗ₜ[ℚ] (DynkinType.C l).chevalleySystem hl ((DynkinType.C l).simpleIndex hl i)) a b ≠
          0 := by
      rw [DynkinType.chevalleySystem_simpleIndex]
      by_cases hi : i.1 + 1 < l
      · rw [matrixRep_classicalDatumC_e_of_lt l hl ℚ hi]
        have h2 : ¬(2 * l - 2 - i.1 = i.1 ∧ 2 * l - 1 - i.1 = i.1 + 1) := by omega
        simp [a, b, Matrix.sub_apply, Fin.ext_iff, eq_false h2]
      · rw [matrixRep_classicalDatumC_e_last l hl ℚ hi]
        have h1 : l - 1 = i.1 ∧ l = i.1 + 1 := by omega
        simp [a, b, Matrix.single_apply, Fin.ext_iff, eq_true h1]
    have hwt := (classicalDatumC l hl).weight_sub_eq_root_of_matrixRep_chevalleySystem_ne_zero ℚ
      ((DynkinType.C l).simpleIndex hl i) he_ne
    have hwtQ : (fun k ↦ ((wtC l a k : ℤ) : ℚ)) - (fun k ↦ ((wtC l b k : ℤ) : ℚ)) =
        ((DynkinType.C l).rationalRootSystem hl).root ((DynkinType.C l).simpleIndex hl i) := by
      ext k
      have hk := congrFun hwt k
      simp only [Pi.sub_apply, classicalDatumC_weight] at hk
      simp only [Pi.sub_apply, root_rationalRootSystem]
      exact_mod_cast hk
    have hdeg_step : degC l J a - degC l J b = if i ∈ J then 0 else 2 := by
      by_cases hi : i.1 + 1 < l
      · have ha : a.1 < l := hi_lt
        have hb : b.1 < l := hi
        simp only [degC, eq_true ha, eq_true hb, ↓reduceIte, a, b]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · have h1 : i.1 ≤ i.1 := le_rfl
          have h2 : ¬(i.1 + 1 ≤ i.1) := by omega
          by_cases hJ : i ∈ J
          · simp only [eq_true h1, eq_false h2, eq_true hJ, not_true_eq_false, and_false,
              ↓reduceIte, sub_self]
          · simp only [eq_true h1, eq_false h2, eq_false hJ, not_false_eq_true, and_true,
              eq_true hi, ↓reduceIte, sub_zero]
        · intro k _ hk
          have hne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
          have heq : (i.1 ≤ k.1) ↔ (i.1 + 1 ≤ k.1) := by omega
          by_cases hP : i.1 + 1 ≤ k.1 ∧ k ∉ J
          · have hP1 : i.1 ≤ k.1 ∧ k ∉ J := ⟨heq.mpr hP.1, hP.2⟩
            simp only [eq_true hP1, eq_true hP, ↓reduceIte, sub_self]
          · have hP1 : ¬(i.1 ≤ k.1 ∧ k ∉ J) := fun ⟨h, hj⟩ ↦ hP ⟨heq.mp h, hj⟩
            simp only [eq_false hP1, eq_false hP, ↓reduceIte, sub_self]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hb_eq : b = revC l a := Fin.ext (by simp only [revC_val, a, b]; omega)
        rw [hb_eq, degC_revC, sub_neg_eq_add]
        have ha : a.1 < l := hi_lt
        simp only [degC, eq_true ha, ↓reduceIte, a]
        rw [Finset.sum_eq_single i]
        · by_cases hJ : i ∈ J
          · simp only [le_rfl, eq_true hJ, not_true_eq_false, and_false, ↓reduceIte, add_zero]
          · simp only [le_rfl, eq_false hJ, not_false_eq_true, and_true, eq_false hi, ↓reduceIte]
            norm_num
        · intro k _ hk
          have hk_lt : k.1 < l := k.2
          have hne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
          have hnot : ¬(i.1 ≤ k.1) := by omega
          simp only [eq_false hnot, false_and, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
    have hph : (2 : ℚ) * ((DynkinType.C l).parabolicHeight hl J (fun k ↦ ((wtC l a k : ℤ) : ℚ)) -
        (DynkinType.C l).parabolicHeight hl J (fun k ↦ ((wtC l b k : ℤ) : ℚ))) =
        ((degC l J a - degC l J b : ℤ) : ℚ) := by
      rw [← map_sub, hwtQ, hdeg_step]
      by_cases hJ : i ∈ J
      · rw [(DynkinType.C l).parabolicHeight_root_simpleIndex_of_mem hl hJ]
        simp only [eq_true hJ, ↓reduceIte, Int.cast_zero, mul_zero]
      · rw [(DynkinType.C l).parabolicHeight_root_simpleIndex_of_notMem hl hJ]
        simp only [eq_false hJ, ↓reduceIte, Int.cast_ofNat, mul_one]
    dsimp only [F]
    push_cast at hph
    linarith
  have hlast_zero : F ⟨l - 1, by omega⟩ = 0 := by
    have hlast_lt : l - 1 < (DynkinType.C l).rank := by change l - 1 < l; omega
    have h1 := hstep ⟨l - 1, hlast_lt⟩
    have hrev : (⟨l - 1 + 1, by omega⟩ : Fin (2 * l)) = revC l ⟨l - 1, by omega⟩ :=
      Fin.ext (by simp only [revC_val]; omega)
    rw [hrev, hF_rev] at h1
    linarith
  have hzero_lt : ∀ d : ℕ, d < l → F ⟨l - 1 - d, by omega⟩ = 0 := by
    intro d
    induction d with
    | zero => intro _; simpa using hlast_zero
    | succ d ih =>
      intro hd
      have hlt : l - 1 - (d + 1) < (DynkinType.C l).rank := by change l - 1 - (d + 1) < l; omega
      have h1 := hstep ⟨l - 1 - (d + 1), hlt⟩
      have h2 : (⟨l - 1 - (d + 1) + 1, by omega⟩ : Fin (2 * l)) = ⟨l - 1 - d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h2, ih (by omega)] at h1
      exact h1
  have hF0 : ∀ a : Fin (2 * l), F a = 0 := by
    intro a
    by_cases ha : a.1 < l
    · have heq : a = ⟨l - 1 - (l - 1 - a.1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact hzero_lt (l - 1 - a.1) (by omega)
    · have hrev_lt : (revC l a).1 < l := by simp only [revC_val]; omega
      have hrev0 : F (revC l a) = 0 := by
        have heq : revC l a = ⟨l - 1 - (l - 1 - (revC l a).1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq]; exact hzero_lt (l - 1 - (revC l a).1) (by omega)
      have hneg := hF_rev a
      linarith
  intro r s
  have hsub : (fun k ↦ ((wtC l r k - wtC l s k : ℤ) : ℚ)) =
      (fun k ↦ ((wtC l r k : ℤ) : ℚ)) - (fun k ↦ ((wtC l s k : ℤ) : ℚ)) := by
    ext k; simp only [Int.cast_sub]; rfl
  simp only [Nat.cast_ofNat, classicalDatumC_weight, hsub, map_sub]
  rw [Int.cast_sub]
  have hr := hF0 r
  have hs := hF0 s
  dsimp only [F] at hr hs
  linarith

/-- For `(DynkinType.C l).Valid` and a characteristic-`0` field `K`, membership in the matrix image
of the parabolic nilradical for `J` under `classicalDatumC l hl` is equivalent (`↔`) to membership
in `spCSubalgebra l K` with vanishing entries whenever `degC l J r ≤ degC l J s`. -/
theorem mem_map_parabolicNilradical_C_iff (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] (J : Set (Fin (DynkinType.C l).rank))
    (M : Matrix (Fin (2 * l)) (Fin (2 * l)) K) :
    M ∈ ((DynkinType.C l).parabolicNilradical hl K J).map ((classicalDatumC l hl).matrixRep K) ↔
      M ∈ spCSubalgebra l K ∧ ∀ r s : Fin (2 * l), degC l J r ≤ degC l J s → M r s = 0 := by
  have h := (classicalDatumC l hl).mem_map_parabolicNilradical_iff_of_deg K (degC l J) 2
    (by norm_num) (hdegC l hl J) M
  rw [lieImage_classicalDatumC l hl K] at h
  exact h

/-- For `(DynkinType.C l).Valid` and a characteristic-`0` field `K`, membership in the matrix image
of the Borel nilradical under `classicalDatumC l hl` is equivalent (`↔`) to being strictly
upper-triangular in `spCSubalgebra l K`. -/
theorem mem_map_borelNilradical_C_iff (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] (M : Matrix (Fin (2 * l)) (Fin (2 * l)) K) :
    M ∈ ((DynkinType.C l).borelNilradical hl K).map ((classicalDatumC l hl).matrixRep K) ↔
      M ∈ spCSubalgebra l K ∧ ∀ r s : Fin (2 * l), s ≤ r → M r s = 0 := by
  have hl1 : 1 ≤ l := by have := DynkinType.valid_C.mp hl; omega
  rw [show (DynkinType.C l).borelNilradical hl K = (DynkinType.C l).parabolicNilradical hl K ∅ from
    rfl, mem_map_parabolicNilradical_C_iff]
  refine and_congr_right fun _ ↦ ⟨fun h r s hrs ↦ h r s ?_, fun h r s hrs ↦ h r s ?_⟩
  · rw [degC_empty l hl1, degC_empty l hl1]; omega
  · rw [degC_empty l hl1, degC_empty l hl1] at hrs; exact Fin.le_def.mpr (by omega)

/-- For `(DynkinType.C l).Valid` and a characteristic-`0` field `K`, every point of
`(classicalDatumC l hl).standardParabolic K J` satisfies the one-way entry-vanishing condition: its
`(r, s)`-entry vanishes whenever `degC l J r < degC l J s`. -/
theorem standardParabolic_C_apply_eq_zero (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] (J : Set (Fin (DynkinType.C l).rank))
    (p : (classicalDatumC l hl).standardParabolic K J)
    {r s : Fin (2 * l)} (hrs : degC l J r < degC l J s) :
    toMatC p.1 r s = 0 :=
  (classicalDatumC l hl).standardParabolic_apply_eq_zero_of_deg_lt K (degC l J) 2 (by norm_num)
    (hdegC l hl J) p hrs

/-- For `(DynkinType.C l).Valid` and a characteristic-`0` field `K`, every point of
`(classicalDatumC l hl).borelSubgroup K` satisfies the one-way upper-triangular condition: its
`(r, s)`-entry vanishes whenever `s < r`. -/
theorem borelSubgroup_C_apply_eq_zero (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] (b : (classicalDatumC l hl).borelSubgroup K)
    {r s : Fin (2 * l)} (hrs : s < r) :
    toMatC b.1 r s = 0 :=
  (classicalDatumC l hl).borelSubgroup_apply_eq_zero_of_lt K (degC l ∅) 2 (by norm_num)
    (hdegC l hl ∅)
    (fun (x y : Fin (2 * l)) h ↦ by
      have hl1 : 1 ≤ l := by have := DynkinType.valid_C.mp hl; omega
      rw [degC_empty l hl1, degC_empty l hl1]; omega)
    b hrs

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Positive non-vacuity witness on the nontrivial matrix ring `Matrix (Fin 6) (Fin 6) ℚ`:
the anti-diagonal unit `Matrix.single 0 5 1` is nonzero and belongs to `spCSubalgebra 3 ℚ`. -/
theorem single_zero_five_mem_spCSubalgebra_three_rat :
    Nontrivial (Matrix (Fin 6) (Fin 6) ℚ) ∧
      Matrix.single (0 : Fin 6) (5 : Fin 6) (1 : ℚ) ≠ 0 ∧
      Matrix.single (0 : Fin 6) (5 : Fin 6) (1 : ℚ) ∈ spCSubalgebra 3 ℚ := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro h
    have h05 := congrFun (congrFun h 0) 5
    simp at h05
  · exact single_antiDiag_mem_spCSubalgebra 3 ℚ 0

/-- Negative non-tautology witness on the nontrivial matrix ring `Matrix (Fin 6) (Fin 6) ℚ`:
the identity matrix `1` fails `1ᵀ * omegaC 3 ℚ + omegaC 3 ℚ * 1 = 0` at entry `(0, 5)`, so
`1 ∉ spCSubalgebra 3 ℚ`. -/
theorem one_notMem_spCSubalgebra_three_rat :
    Nontrivial (Matrix (Fin 6) (Fin 6) ℚ) ∧
      (1 : Matrix (Fin 6) (Fin 6) ℚ) ∉ spCSubalgebra 3 ℚ := by
  refine ⟨inferInstance, ?_⟩
  intro h
  have hmem : (1 : Matrix (Fin 6) (Fin 6) ℚ)ᵀ * omegaC 3 ℚ +
      omegaC 3 ℚ * (1 : Matrix (Fin 6) (Fin 6) ℚ) = 0 := h
  rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hmem
  have h05 := congrFun (congrFun hmem 0) 5
  simp only [Matrix.add_apply, Matrix.zero_apply, omegaC_apply, revC, sgnC] at h05
  norm_num at h05

end TypeCDefinitions

end TauCeti.DynkinType
