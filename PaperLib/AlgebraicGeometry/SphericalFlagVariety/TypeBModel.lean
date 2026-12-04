module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ClassicalBase
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.TypeAModel

/-!
# Concrete Standard Chevalley Datum of Type `B_l`

This module constructs the concrete standard Chevalley datum `classicalDatumB l hl` of type `B_l`
(`l ≥ 2`, matrix dimension `2 * l + 1`, Lie algebra `so_{2l+1}`) via `mkMatrixChevalleyDatum`.

## Main declarations

- `revB`, `deltaB`, `omegaB`: index reversal `a ↦ 2l - a`, diagonal weight `Δ` over a ring `R`,
  and symmetric anti-diagonal bilinear form `Ω_B` of `SO_{2l+1}` over a ring `R`.
- `matEB`, `matFB`, `wtB`, `matHB`, `isSerreSystem_B`, `wBasisB`: rational matrix Serre system,
  cube-vanishing lemmas (`matEB_cube`, `matFB_cube`), and `ℤ`-basis of the weight lattice.
- `classicalDatumB`, `toMatB`, `soBSubalgebra`, `lieImage_classicalDatumB`,
  `traceBilin_classicalDatumB_nondegenerate`, `points_preserve_omegaB`: standard Chevalley datum of
  valid type `B_l` (`2 ≤ l`), orthogonal Lie subalgebra `so_{2l+1}(K)` over a field `K`,
  identification of the Lie image with `so_{2l+1}(K)` and nondegeneracy of the trace form over a
  field `K` of characteristic zero (`[Field K] [CharZero K]`), and invariance of `omegaB l K` under
  `(classicalDatumB l hl).points K` over an algebraically closed field `K` of characteristic zero
  (`[Field K] [IsAlgClosed K] [CharZero K]`).
- `degB`, `hdegB`, `mem_map_parabolicNilradical_B_iff`, `mem_map_borelNilradical_B_iff`,
  `standardParabolic_B_apply_eq_zero`, `borelSubgroup_B_apply_eq_zero`: over a field `K` of
  characteristic zero (`[Field K] [CharZero K]`) and valid type `B_l` (`2 ≤ l`), the integer
  grading `degB` gives a two-way (`↔`) characterization of `parabolicNilradical` and
  `borelNilradical` on matrix entries, and proves one-way entry vanishing
  (`degB l J r < degB l J s` / `s < r`) for `standardParabolic` and `borelSubgroup`.
- `matEB_zero_mem_soBSubalgebra_two_rat`, `one_notMem_soBSubalgebra_two_rat`: positive and negative
  non-vacuity witnesses for `soBSubalgebra 2 ℚ` on `Matrix (Fin 5) (Fin 5) ℚ`.
-/

public section

universe u

open scoped Matrix

namespace TauCeti.DynkinType

section TypeBDefinitions

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Index reversal `a ↦ 2l - a` on `Fin (2 * l + 1)`. -/
@[expose] def revB (l : ℕ) (a : Fin (2 * l + 1)) : Fin (2 * l + 1) :=
  ⟨2 * l - a.1, by omega⟩

/-- Underlying natural number value of `revB l a` is `2 * l - a.1`. -/
@[simp] theorem revB_val (l : ℕ) (a : Fin (2 * l + 1)) : (revB l a).1 = 2 * l - a.1 := rfl

/-- Index reversal `revB l` is an involution on `Fin (2 * l + 1)`. -/
@[simp] theorem revB_revB (l : ℕ) (a : Fin (2 * l + 1)) : revB l (revB l a) = a :=
  Fin.ext (by simp only [revB_val]; omega)

/-- Index reversal `revB l` is injective on `Fin (2 * l + 1)`. -/
theorem revB_injective (l : ℕ) : Function.Injective (revB l) := fun _ _ h ↦ by
  simpa only [revB_revB] using congrArg (revB l) h

/-- Characterization of `revB l a = b` as `a = revB l b`. -/
theorem revB_eq_iff (l : ℕ) (a b : Fin (2 * l + 1)) : revB l a = b ↔ a = revB l b :=
  ⟨fun h ↦ by rw [← h, revB_revB], fun h ↦ by rw [h, revB_revB]⟩

/-- Diagonal weight `Δ(a) = 2` if `a = l` else `1` over a ring `R`, for the symmetric form
`omegaB`. -/
@[expose] def deltaB (l : ℕ) (R : Type*) [Ring R] (a : Fin (2 * l + 1)) : R :=
  if a.1 = l then 2 else 1

/-- Over any ring `R`, the diagonal weight `deltaB l R` is invariant under `revB l`. -/
@[simp] theorem deltaB_revB (l : ℕ) (R : Type*) [Ring R] (a : Fin (2 * l + 1)) :
    deltaB l R (revB l a) = deltaB l R a := by
  simp only [deltaB, revB_val]; by_cases h : a.1 = l
  · simp only [eq_true h, eq_true (show 2 * l - a.1 = l by omega), ↓reduceIte]
  · simp only [eq_false h, eq_false (show 2 * l - a.1 ≠ l by omega), ↓reduceIte]

/-- Over a characteristic-zero field `K`, every diagonal weight `deltaB l K a` is nonzero. -/
theorem deltaB_ne_zero (l : ℕ) (K : Type*) [Field K] [CharZero K] (a : Fin (2 * l + 1)) :
    deltaB l K a ≠ 0 := by
  simp only [deltaB]; split_ifs <;> [exact two_ne_zero; exact one_ne_zero]

/-- Symmetric anti-diagonal bilinear form `Ω_B` of `SO_{2l+1}` over a ring `R`, with
`(Ω_B)_{r, 2l-r} = Δ(r)`. -/
@[expose] def omegaB (l : ℕ) (R : Type*) [Ring R] :
    Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) R :=
  Matrix.of fun r s ↦ if r = revB l s then deltaB l R r else 0

/-- Entry formula for the anti-diagonal symmetric form `omegaB l R` over any ring `R`. -/
theorem omegaB_apply (l : ℕ) (R : Type*) [Ring R] (r s : Fin (2 * l + 1)) :
    omegaB l R r s = if r = revB l s then deltaB l R r else 0 := rfl

/-- The bilinear form matrix `omegaB l R` is symmetric over any ring `R`. -/
theorem omegaB_transpose (l : ℕ) (R : Type*) [Ring R] : (omegaB l R)ᵀ = omegaB l R := by
  ext r s; rw [Matrix.transpose_apply, omegaB_apply, omegaB_apply]
  by_cases h : r = revB l s
  · subst h; simp only [revB_revB, ↓reduceIte, deltaB_revB]
  · simp only [h, show s ≠ revB l r from fun hs ↦ h (by rw [hs, revB_revB]), ↓reduceIte]

/-- Simple positive root matrix of type `B_l` in `M_{2l+1}(ℚ)`:
`E_{i,i+1} - E_{2l-1-i, 2l-i}` for `i < l - 1`, and `2 E_{l-1, l} - E_{l, l+1}` for `i = l - 1`. -/
@[expose] def matEB (l : ℕ) (i : Fin (DynkinType.B l).rank) :
    Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℚ :=
  if h : i.1 + 1 < l then
    Matrix.single ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ 1 -
      Matrix.single ⟨2 * l - 1 - i.1, by omega⟩ ⟨2 * l - i.1, by omega⟩ 1
  else
    Matrix.single ⟨l - 1, by have := i.2; change i.1 < l at this; omega⟩ ⟨l, by omega⟩ 2 -
      Matrix.single ⟨l, by omega⟩ ⟨l + 1, by have := i.2; change i.1 < l at this; omega⟩ 1

/-- Simple negative root matrix of type `B_l` in `M_{2l+1}(ℚ)`:
`diag(Δ)⁻¹ * (matEB l i)ᵀ * diag(Δ)`. -/
@[expose] def matFB (l : ℕ) (i : Fin (DynkinType.B l).rank) :
    Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℚ :=
  Matrix.diagonal (fun a ↦ (deltaB l ℚ a)⁻¹) * (matEB l i)ᵀ * Matrix.diagonal (deltaB l ℚ)

/-- Cartan weight table of the standard `(2l + 1)`-dimensional representation of `so_{2l+1}`. -/
@[expose] def wtB (l : ℕ) (a : Fin (2 * l + 1)) (i : Fin (DynkinType.B l).rank) : ℤ :=
  if i.1 + 1 < l then
    (if a.1 = i.1 then 1 else 0) - (if a.1 = i.1 + 1 then 1 else 0) +
      (if a.1 = 2 * l - 1 - i.1 then 1 else 0) - (if a.1 = 2 * l - i.1 then 1 else 0)
  else
    (if a.1 = l - 1 then 2 else 0) - (if a.1 = l + 1 then 2 else 0)

/-- Simple coroot diagonal matrix `H_i` of type `B_l` in `M_{2l+1}(ℚ)`. -/
@[expose] def matHB (l : ℕ) (i : Fin (DynkinType.B l).rank) :
    Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℚ :=
  Matrix.diagonal fun a ↦ (wtB l a i : ℚ)

/-- The middle index `l` has zero Cartan weight `wtB l ⟨l, _⟩ i = 0`. -/
theorem wtB_mid (l : ℕ) (i : Fin (DynkinType.B l).rank) :
    wtB l ⟨l, by omega⟩ i = 0 := by
  have hi : i.1 < l := i.2; simp only [wtB]; split_ifs <;> omega

/-- Reversing indices negates the Cartan weight: `wtB l (revB l a) i = -wtB l a i`. -/
theorem wtB_revB (l : ℕ) (a : Fin (2 * l + 1)) (i : Fin (DynkinType.B l).rank) :
    wtB l (revB l a) i = -wtB l a i := by
  have hi : i.1 < l := i.2; have ha : a.1 < 2 * l + 1 := a.2; simp only [wtB, revB_val]
  by_cases h : i.1 + 1 < l
  · simp only [h, ↓reduceIte, show (2 * l - a.1 = i.1) ↔ (a.1 = 2 * l - i.1) by omega,
      show (2 * l - a.1 = i.1 + 1) ↔ (a.1 = 2 * l - 1 - i.1) by omega,
      show (2 * l - a.1 = 2 * l - 1 - i.1) ↔ (a.1 = i.1 + 1) by omega,
      show (2 * l - a.1 = 2 * l - i.1) ↔ (a.1 = i.1) by omega]; ring
  · simp only [h, ↓reduceIte, show (2 * l - a.1 = l - 1) ↔ (a.1 = l + 1) by omega,
      show (2 * l - a.1 = l + 1) ↔ (a.1 = l - 1) by omega]; ring

private theorem wtB_of_lt_of_lt (l : ℕ) {a : Fin (2 * l + 1)} (ha : a.1 < l)
    {i : Fin (DynkinType.B l).rank} (hi : i.1 + 1 < l) :
    wtB l a i = (if a.1 = i.1 then 1 else 0) - (if a.1 = i.1 + 1 then 1 else 0) := by
  simp [wtB, hi, show a.1 ≠ 2 * l - 1 - i.1 by omega, show a.1 ≠ 2 * l - i.1 by omega]

private theorem wtB_of_lt_of_last (l : ℕ) {a : Fin (2 * l + 1)} (ha : a.1 < l)
    {i : Fin (DynkinType.B l).rank} (hi : ¬(i.1 + 1 < l)) :
    wtB l a i = if a.1 = l - 1 then 2 else 0 := by
  simp [wtB, hi, show a.1 ≠ l + 1 by omega]

/-- Explicit formula for `matEB l i` at a long simple root (`i.1 + 1 < l`). -/
theorem matEB_eq_of_lt (l : ℕ) {i : Fin (DynkinType.B l).rank} (hi : i.1 + 1 < l) :
    matEB l i =
      Matrix.single ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ 1 -
        Matrix.single ⟨2 * l - 1 - i.1, by omega⟩ ⟨2 * l - i.1, by omega⟩ 1 := by
  simp only [matEB, hi, ↓reduceDIte]

/-- Explicit formula for `matEB l i` at the short simple root (`¬(i.1 + 1 < l)`). -/
theorem matEB_eq_last (l : ℕ) {i : Fin (DynkinType.B l).rank} (hi : ¬(i.1 + 1 < l)) :
    matEB l i =
      Matrix.single ⟨l - 1, by have := i.2; change i.1 < l at this; omega⟩ ⟨l, by omega⟩ 2 -
        Matrix.single ⟨l, by omega⟩
          ⟨l + 1, by have := i.2; change i.1 < l at this; omega⟩ 1 := by
  simp only [matEB, hi, ↓reduceDIte]

/-- Explicit formula for `matFB l i` at a long simple root (`i.1 + 1 < l`). -/
theorem matFB_eq_of_lt (l : ℕ) {i : Fin (DynkinType.B l).rank} (hi : i.1 + 1 < l) :
    matFB l i =
      Matrix.single ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ 1 -
        Matrix.single ⟨2 * l - i.1, by omega⟩ ⟨2 * l - 1 - i.1, by omega⟩ 1 := by
  ext r s
  rw [matFB, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, matEB_eq_of_lt l hi]
  simp only [Matrix.sub_apply, Matrix.single_apply, deltaB, Fin.ext_iff]
  by_cases h1 : i.1 = s.1 ∧ i.1 + 1 = r.1
  · have h1' : i.1 + 1 = r.1 ∧ i.1 = s.1 := ⟨h1.2, h1.1⟩
    simp only [eq_true h1, eq_true h1', eq_false (show r.1 ≠ l by omega),
      eq_false (show s.1 ≠ l by omega),
      eq_false (show ¬(2 * l - 1 - i.1 = s.1 ∧ 2 * l - i.1 = r.1) by omega),
      eq_false (show ¬(2 * l - i.1 = r.1 ∧ 2 * l - 1 - i.1 = s.1) by omega), ↓reduceIte]
    norm_num
  · by_cases h2 : 2 * l - 1 - i.1 = s.1 ∧ 2 * l - i.1 = r.1
    · have h2' : 2 * l - i.1 = r.1 ∧ 2 * l - 1 - i.1 = s.1 := ⟨h2.2, h2.1⟩
      simp only [eq_false h1, eq_false (show ¬(i.1 + 1 = r.1 ∧ i.1 = s.1) by omega),
        eq_true h2, eq_true h2', eq_false (show r.1 ≠ l by omega),
        eq_false (show s.1 ≠ l by omega), ↓reduceIte]; norm_num
    · have h1' : ¬(i.1 + 1 = r.1 ∧ i.1 = s.1) := fun ⟨a, b⟩ ↦ h1 ⟨b, a⟩
      have h2' : ¬(2 * l - i.1 = r.1 ∧ 2 * l - 1 - i.1 = s.1) := fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩
      simp only [eq_false h1, eq_false h1', eq_false h2, eq_false h2', ↓reduceIte]; ring

/-- Explicit formula for `matFB l i` at the short simple root (`¬(i.1 + 1 < l)`). -/
theorem matFB_eq_last (l : ℕ) {i : Fin (DynkinType.B l).rank} (hi : ¬(i.1 + 1 < l)) :
    matFB l i =
      Matrix.single ⟨l, by omega⟩ ⟨l - 1, by have := i.2; change i.1 < l at this; omega⟩ 1 -
        Matrix.single ⟨l + 1, by have := i.2; change i.1 < l at this; omega⟩
          ⟨l, by omega⟩ 2 := by
  have hl : 1 ≤ l := by have := i.2; change i.1 < l at this; omega
  ext r s
  rw [matFB, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, matEB_eq_last l hi]
  simp only [Matrix.sub_apply, Matrix.single_apply, deltaB, Fin.ext_iff]
  by_cases h1 : l - 1 = s.1 ∧ l = r.1
  · have h1' : l = r.1 ∧ l - 1 = s.1 := ⟨h1.2, h1.1⟩
    simp only [eq_true h1, eq_true h1', eq_true h1.2.symm, eq_false (show s.1 ≠ l by omega),
      eq_false (show ¬(l = s.1 ∧ l + 1 = r.1) by omega),
      eq_false (show ¬(l + 1 = r.1 ∧ l = s.1) by omega), ↓reduceIte]; norm_num
  · by_cases h2 : l = s.1 ∧ l + 1 = r.1
    · have h2' : l + 1 = r.1 ∧ l = s.1 := ⟨h2.2, h2.1⟩
      simp only [eq_false h1, eq_false (show ¬(l = r.1 ∧ l - 1 = s.1) by omega),
        eq_true h2, eq_true h2', eq_false (show r.1 ≠ l by omega), eq_true h2.1.symm,
        ↓reduceIte]; norm_num
    · have h1' : ¬(l = r.1 ∧ l - 1 = s.1) := fun ⟨a, b⟩ ↦ h1 ⟨b, a⟩
      have h2' : ¬(l + 1 = r.1 ∧ l = s.1) := fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩
      simp only [eq_false h1, eq_false h1', eq_false h2, eq_false h2', ↓reduceIte]; ring

private theorem cartanMatrixT_B_apply (l : ℕ) (i j : Fin (DynkinType.B l).rank) :
    (DynkinType.B l).cartanMatrixᵀ i j =
      if j.1 = i.1 then 2
      else if j.1 + 1 = i.1 then (if i.1 = l - 1 then -2 else -1)
      else if i.1 + 1 = j.1 then -1
      else 0 := by
  rw [Matrix.transpose_apply, cartanMatrix_B]; change (if j = i then 2 else _) = _
  simp only [Fin.ext_iff]

private theorem matEB_apply (l : ℕ) (i : Fin (DynkinType.B l).rank) (r s : Fin (2 * l + 1)) :
    matEB l i r s =
      if i.1 + 1 < l then
        (if r.1 = i.1 ∧ s.1 = i.1 + 1 then 1 else 0) -
          (if r.1 = 2 * l - 1 - i.1 ∧ s.1 = 2 * l - i.1 then 1 else 0)
      else
        (if r.1 = l - 1 ∧ s.1 = l then 2 else 0) -
          (if r.1 = l ∧ s.1 = l + 1 then 1 else 0) := by
  by_cases hi : i.1 + 1 < l
  · rw [matEB_eq_of_lt l hi]
    simp only [hi, ↓reduceIte, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, eq_comm]
  · rw [matEB_eq_last l hi]
    simp only [hi, ↓reduceIte, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, eq_comm]

private theorem matFB_apply (l : ℕ) (i : Fin (DynkinType.B l).rank) (r s : Fin (2 * l + 1)) :
    matFB l i r s =
      if i.1 + 1 < l then
        (if r.1 = i.1 + 1 ∧ s.1 = i.1 then 1 else 0) -
          (if r.1 = 2 * l - i.1 ∧ s.1 = 2 * l - 1 - i.1 then 1 else 0)
      else
        (if r.1 = l ∧ s.1 = l - 1 then 1 else 0) -
          (if r.1 = l + 1 ∧ s.1 = l then 2 else 0) := by
  by_cases hi : i.1 + 1 < l
  · rw [matFB_eq_of_lt l hi]
    simp only [hi, ↓reduceIte, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, eq_comm]
  · rw [matFB_eq_last l hi]
    simp only [hi, ↓reduceIte, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, eq_comm]

private theorem matEB_ne_zero_imp (l : ℕ) {i : Fin (DynkinType.B l).rank}
    {r s : Fin (2 * l + 1)} (h : matEB l i r s ≠ 0) :
    (i.1 + 1 < l ∧ ((r.1 = i.1 ∧ s.1 = i.1 + 1) ∨
        (r.1 = 2 * l - 1 - i.1 ∧ s.1 = 2 * l - i.1))) ∨
      (¬(i.1 + 1 < l) ∧ ((r.1 = l - 1 ∧ s.1 = l) ∨ (r.1 = l ∧ s.1 = l + 1))) := by
  rw [matEB_apply] at h; by_cases hi : i.1 + 1 < l
  · left; refine ⟨hi, ?_⟩; simp only [hi, ↓reduceIte] at h; by_contra hnot; push Not at hnot
    have h1 : ¬(r.1 = i.1 ∧ s.1 = i.1 + 1) := fun ⟨a, b⟩ ↦ hnot.1 a b
    have h2 : ¬(r.1 = 2 * l - 1 - i.1 ∧ s.1 = 2 * l - i.1) := fun ⟨a, b⟩ ↦ hnot.2 a b
    simp [h1, h2] at h
  · right; refine ⟨hi, ?_⟩; simp only [hi, ↓reduceIte] at h; by_contra hnot; push Not at hnot
    have h1 : ¬(r.1 = l - 1 ∧ s.1 = l) := fun ⟨a, b⟩ ↦ hnot.1 a b
    have h2 : ¬(r.1 = l ∧ s.1 = l + 1) := fun ⟨a, b⟩ ↦ hnot.2 a b
    simp [h1, h2] at h

private theorem matFB_ne_zero_imp (l : ℕ) {i : Fin (DynkinType.B l).rank}
    {r s : Fin (2 * l + 1)} (h : matFB l i r s ≠ 0) :
    (i.1 + 1 < l ∧ ((r.1 = i.1 + 1 ∧ s.1 = i.1) ∨
        (r.1 = 2 * l - i.1 ∧ s.1 = 2 * l - 1 - i.1))) ∨
      (¬(i.1 + 1 < l) ∧ ((r.1 = l ∧ s.1 = l - 1) ∨ (r.1 = l + 1 ∧ s.1 = l))) := by
  rw [matFB_apply] at h; by_cases hi : i.1 + 1 < l
  · left; refine ⟨hi, ?_⟩; simp only [hi, ↓reduceIte] at h; by_contra hnot; push Not at hnot
    have h1 : ¬(r.1 = i.1 + 1 ∧ s.1 = i.1) := fun ⟨a, b⟩ ↦ hnot.1 a b
    have h2 : ¬(r.1 = 2 * l - i.1 ∧ s.1 = 2 * l - 1 - i.1) := fun ⟨a, b⟩ ↦ hnot.2 a b
    simp [h1, h2] at h
  · right; refine ⟨hi, ?_⟩; simp only [hi, ↓reduceIte] at h; by_contra hnot; push Not at hnot
    have h1 : ¬(r.1 = l ∧ s.1 = l - 1) := fun ⟨a, b⟩ ↦ hnot.1 a b
    have h2 : ¬(r.1 = l + 1 ∧ s.1 = l) := fun ⟨a, b⟩ ↦ hnot.2 a b
    simp [h1, h2] at h

private theorem matEB_mul_matEB_of_lt (l : ℕ) {i : Fin (DynkinType.B l).rank}
    (hi : i.1 + 1 < l) : matEB l i ^ 2 = 0 := by
  rw [sq, matEB_eq_of_lt l hi]; simp only [sub_mul, mul_sub, matrix_single_mul_single]
  simp [Fin.ext_iff, show i.1 + 1 ≠ 2 * l - 1 - i.1 by omega, show 2 * l - i.1 ≠ i.1 by omega,
    show 2 * l - i.1 ≠ 2 * l - 1 - i.1 by omega]

private theorem matEB_sq_last (l : ℕ) {i : Fin (DynkinType.B l).rank} (hi : ¬(i.1 + 1 < l)) :
    matEB l i ^ 2 =
      -Matrix.single ⟨l - 1, by have := i.2; change i.1 < l at this; omega⟩
        ⟨l + 1, by have := i.2; change i.1 < l at this; omega⟩ (2 : ℚ) := by
  have hl : 1 ≤ l := by have := i.2; change i.1 < l at this; omega
  rw [sq, matEB_eq_last l hi]; simp only [sub_mul, mul_sub, matrix_single_mul_single]
  simp [Fin.ext_iff, show l ≠ l - 1 by omega, show l + 1 ≠ l - 1 by omega]

/-- Every simple positive root matrix `matEB l i` satisfies `(matEB l i) ^ 3 = 0`. -/
theorem matEB_cube (l : ℕ) (i : Fin (DynkinType.B l).rank) : matEB l i ^ 3 = 0 := by
  by_cases hi : i.1 + 1 < l
  · rw [pow_succ, matEB_mul_matEB_of_lt l hi, zero_mul]
  · have hl : 1 ≤ l := by have := i.2; change i.1 < l at this; omega
    rw [pow_succ, matEB_sq_last l hi, matEB_eq_last l hi, neg_mul, mul_sub,
      matrix_single_mul_single, matrix_single_mul_single]
    simp [Fin.ext_iff, show l + 1 ≠ l - 1 by omega]

/-- Every simple negative root matrix `matFB l i` satisfies `(matFB l i) ^ 3 = 0`. -/
theorem matFB_cube (l : ℕ) (i : Fin (DynkinType.B l).rank) : matFB l i ^ 3 = 0 := by
  let D : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℚ := Matrix.diagonal (deltaB l ℚ)
  let Dinv : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℚ :=
    Matrix.diagonal fun a ↦ (deltaB l ℚ a)⁻¹
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with a; exact mul_inv_cancel₀ (deltaB_ne_zero l ℚ a)
  change (Dinv * (matEB l i)ᵀ * D) ^ 3 = 0
  have h3 : (Dinv * (matEB l i)ᵀ * D) ^ 3 = Dinv * ((matEB l i) ^ 3)ᵀ * D := by
    calc (Dinv * (matEB l i)ᵀ * D) ^ 3
        = Dinv * (matEB l i)ᵀ * (D * Dinv) * (matEB l i)ᵀ * (D * Dinv) * (matEB l i)ᵀ * D := by
          simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
      _ = Dinv * ((matEB l i)ᵀ * (matEB l i)ᵀ * (matEB l i)ᵀ) * D := by
          rw [hDD]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Dinv * ((matEB l i) ^ 3)ᵀ * D := by
          simp only [pow_succ, pow_zero, one_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h3, matEB_cube, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul]

private theorem matEB_lie_matFB_same (l : ℕ) (i : Fin (DynkinType.B l).rank) :
    ⁅matEB l i, matFB l i⁆ = matHB l i := by
  have hi_lt : i.1 < l := i.2; ext r s
  change (matEB l i * matFB l i - matFB l i * matEB l i) r s = matHB l i r s
  rw [Matrix.sub_apply, matHB, Matrix.diagonal_apply]
  by_cases hi : i.1 + 1 < l
  · rw [matEB_eq_of_lt l hi, matFB_eq_of_lt l hi]
    simp only [sub_mul, mul_sub, matrix_single_mul_single]
    have h1 : (⟨i.1 + 1, by omega⟩ : Fin (2 * l + 1)) ≠ ⟨2 * l - i.1, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    have h3 : (⟨i.1, by omega⟩ : Fin (2 * l + 1)) ≠ ⟨2 * l - 1 - i.1, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    simp only [↓reduceIte, h1, h1.symm, h3, h3.symm, mul_one, sub_zero, zero_sub, sub_neg_eq_add,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.single_apply, wtB, hi,
      Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, Fin.ext_iff]
    by_cases hrs : r = s
    · subst hrs; simp only [↓reduceIte, and_self, eq_comm]; ring
    · have hrs' : r.1 ≠ s.1 := fun h ↦ hrs (Fin.ext h)
      simp [hrs', show ¬(i.1 = r.1 ∧ i.1 = s.1) from fun ⟨a, b⟩ ↦ hrs' (a.symm.trans b),
        show ¬(2 * l - 1 - i.1 = r.1 ∧ 2 * l - 1 - i.1 = s.1) from
          fun ⟨a, b⟩ ↦ hrs' (a.symm.trans b),
        show ¬(i.1 + 1 = r.1 ∧ i.1 + 1 = s.1) from fun ⟨a, b⟩ ↦ hrs' (a.symm.trans b),
        show ¬(2 * l - i.1 = r.1 ∧ 2 * l - i.1 = s.1) from fun ⟨a, b⟩ ↦ hrs' (a.symm.trans b)]
  · rw [matEB_eq_last l hi, matFB_eq_last l hi]
    simp only [sub_mul, mul_sub, matrix_single_mul_single]
    have h1 : (⟨l, by omega⟩ : Fin (2 * l + 1)) ≠ ⟨l + 1, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    have h3 : (⟨l - 1, by omega⟩ : Fin (2 * l + 1)) ≠ ⟨l, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    simp only [↓reduceIte, h1, h1.symm, h3, h3.symm, mul_one, one_mul, sub_zero, zero_sub,
      sub_neg_eq_add, Matrix.sub_apply, Matrix.neg_apply, Matrix.single_apply, wtB, hi,
      Int.cast_sub, Int.cast_ite, Int.cast_ofNat, Int.cast_zero, Fin.ext_iff]
    by_cases hrs : r = s
    · subst hrs; simp only [↓reduceIte, and_self, eq_comm]; ring
    · have hrs' : r.1 ≠ s.1 := fun h ↦ hrs (Fin.ext h)
      simp [hrs', show ¬(l - 1 = r.1 ∧ l - 1 = s.1) from fun ⟨a, b⟩ ↦ hrs' (a.symm.trans b),
        show ¬(l = r.1 ∧ l = s.1) from fun ⟨a, b⟩ ↦ hrs' (a.symm.trans b),
        show ¬(l + 1 = r.1 ∧ l + 1 = s.1) from fun ⟨a, b⟩ ↦ hrs' (a.symm.trans b)]

private theorem matEB_lie_matFB_ne (l : ℕ) {i j : Fin (DynkinType.B l).rank} (hij : i ≠ j) :
    ⁅matEB l i, matFB l j⁆ = 0 := by
  have hi_lt : i.1 < l := i.2; have hj_lt : j.1 < l := j.2
  have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); ext r s
  change (matEB l i * matFB l j - matFB l j * matEB l i) r s = 0
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sub_eq_zero]
  have hL : ∀ k : Fin (2 * l + 1), matEB l i r k * matFB l j k s = 0 := fun k ↦ by
    by_contra h
    have h1 := matEB_ne_zero_imp l (left_ne_zero_of_mul h)
    have h2 := matFB_ne_zero_imp l (right_ne_zero_of_mul h)
    rcases h1 with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;>
      rcases h2 with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega
  have hR : ∀ k : Fin (2 * l + 1), matFB l j r k * matEB l i k s = 0 := fun k ↦ by
    by_contra h
    have h1 := matFB_ne_zero_imp l (left_ne_zero_of_mul h)
    have h2 := matEB_ne_zero_imp l (right_ne_zero_of_mul h)
    rcases h1 with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;>
      rcases h2 with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega
  rw [Finset.sum_eq_zero fun k _ ↦ hL k, Finset.sum_eq_zero fun k _ ↦ hR k]

private theorem wtB_step_eq_cartanMatrixT_B (l : ℕ) (i j : Fin (DynkinType.B l).rank) :
    wtB l ⟨j.1, by have := j.2; change j.1 < l at this; omega⟩ i -
        wtB l ⟨j.1 + 1, by have := j.2; change j.1 < l at this; omega⟩ i =
      (DynkinType.B l).cartanMatrixᵀ i j := by
  have hi_lt : i.1 < l := i.2; have hj_lt : j.1 < l := j.2; rw [cartanMatrixT_B_apply]
  by_cases hj : j.1 + 1 < l
  · by_cases hi : i.1 + 1 < l
    · rw [wtB_of_lt_of_lt l hj_lt hi, wtB_of_lt_of_lt l hj hi]
      by_cases hji : j.1 = i.1
      · simp [hji]
      · by_cases h1 : j.1 + 1 = i.1
        · simp [hji, h1, show i.1 ≠ l - 1 by omega, show j.1 ≠ i.1 + 1 by omega]
        · by_cases h2 : i.1 + 1 = j.1
          · simp [hji, h1, h2]
          · simp [hji, h1, h2, show j.1 ≠ i.1 + 1 by omega]
    · rw [wtB_of_lt_of_last l hj_lt hi, wtB_of_lt_of_last l hj hi]
      by_cases h1 : j.1 + 1 = i.1
      · simp [h1, show i.1 = l - 1 by omega, show j.1 ≠ l - 1 by omega]
      · simp [show j.1 ≠ i.1 by omega, h1, show i.1 + 1 ≠ j.1 by omega,
          show j.1 ≠ l - 1 by omega, show j.1 + 1 ≠ l - 1 by omega]
  · rw [show (⟨j.1 + 1, by omega⟩ : Fin (2 * l + 1)) = ⟨l, by omega⟩ from
      Fin.ext (by dsimp; omega), wtB_mid, sub_zero]
    by_cases hi : i.1 + 1 < l
    · rw [wtB_of_lt_of_lt l hj_lt hi]
      by_cases h2 : i.1 + 1 = j.1
      · simp [show j.1 ≠ i.1 by omega, show j.1 + 1 ≠ i.1 by omega, h2]
      · simp [show j.1 ≠ i.1 by omega, show j.1 + 1 ≠ i.1 by omega, h2,
          show j.1 ≠ i.1 + 1 by omega]
    · rw [wtB_of_lt_of_last l hj_lt hi]; simp [show j.1 = i.1 by omega, show i.1 = l - 1 by omega]

private theorem matHB_lie_matEB (l : ℕ) (i j : Fin (DynkinType.B l).rank) :
    ⁅matHB l i, matEB l j⁆ = ((DynkinType.B l).cartanMatrixᵀ i j) • matEB l j := by
  have hj_lt : j.1 < l := j.2
  have hjl : j.1 < 2 * l + 1 := by omega
  have hjl1 : j.1 + 1 < 2 * l + 1 := by omega
  ext r s
  change (matHB l i * matEB l j - matEB l j * matHB l i) r s =
    (((DynkinType.B l).cartanMatrixᵀ i j) • matEB l j) r s
  rw [Matrix.sub_apply, matHB, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    zsmul_eq_mul]
  by_cases h0 : matEB l j r s = 0
  · simp [h0]
  · have hwt : wtB l r i - wtB l s i = (DynkinType.B l).cartanMatrixᵀ i j := by
      have hstep := wtB_step_eq_cartanMatrixT_B l i j
      rcases matEB_ne_zero_imp l h0 with
          ⟨hj, ⟨hr, hs⟩ | ⟨hr, hs⟩⟩ | ⟨hj, ⟨hr, hs⟩ | ⟨hr, hs⟩⟩
      · rw [show r = ⟨j.1, hjl⟩ from Fin.ext hr, show s = ⟨j.1 + 1, hjl1⟩ from Fin.ext hs]
        exact hstep
      · rw [show r = revB l ⟨j.1 + 1, hjl1⟩ from Fin.ext (by simp [revB_val]; omega),
          show s = revB l ⟨j.1, hjl⟩ from Fin.ext (by simp [revB_val]; omega),
          wtB_revB, wtB_revB]; linarith
      · rw [show r = ⟨j.1, hjl⟩ from Fin.ext (by dsimp; omega),
          show s = ⟨j.1 + 1, hjl1⟩ from Fin.ext (by dsimp; omega)]; exact hstep
      · rw [show r = revB l ⟨j.1 + 1, hjl1⟩ from Fin.ext (by simp [revB_val]; omega),
          show s = revB l ⟨j.1, hjl⟩ from Fin.ext (by simp [revB_val]; omega),
          wtB_revB, wtB_revB]; linarith
    have hwtQ : (wtB l r i : ℚ) - (wtB l s i : ℚ) = ((DynkinType.B l).cartanMatrixᵀ i j : ℚ) := by
      exact_mod_cast hwt
    calc (wtB l r i : ℚ) * matEB l j r s - matEB l j r s * (wtB l s i : ℚ)
        = ((wtB l r i : ℚ) - (wtB l s i : ℚ)) * matEB l j r s := by ring
      _ = ((DynkinType.B l).cartanMatrixᵀ i j : ℚ) * matEB l j r s := by rw [hwtQ]

private theorem ad_sq_eq_zero_of_sq_zero {n : ℕ} {E X : Matrix (Fin n) (Fin n) ℚ}
    (hsq : E ^ 2 = 0) (hmid : E * X * E = 0) : ⁅E, ⁅E, X⁆⁆ = 0 := by
  have hexp : ⁅E, ⁅E, X⁆⁆ = (E ^ 2) * X - (2 : ℚ) • (E * X * E) + X * (E ^ 2) := by
    change E * (E * X - X * E) - (E * X - X * E) * E = _
    simp only [sq, mul_sub, sub_mul, Matrix.mul_assoc, two_smul]; abel
  rw [hexp, hsq, hmid]; simp

private theorem serre_E_B (l : ℕ) (i j : Fin (DynkinType.B l).rank) :
    ((LieAlgebra.ad ℚ (Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℚ) (matEB l i)) ^
        (-(DynkinType.B l).cartanMatrixᵀ i j).toNat)
      ⁅matEB l i, matEB l j⁆ = 0 := by
  by_cases hij : i = j
  · subst hij; simp
  have hi_lt : i.1 < l := i.2; have hj_lt : j.1 < l := j.2
  have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  rw [cartanMatrixT_B_apply]; have hji : j.1 ≠ i.1 := hne.symm; simp only [hji, ↓reduceIte]
  have hEXE : i.1 + 1 < l → (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) →
      matEB l i * matEB l j * matEB l i = 0 := by
    intro hi_lt' hadj; ext r s; simp only [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun p _ ↦ ?_; by_contra h
    have h' := left_ne_zero_of_mul h
    have ha := matEB_ne_zero_imp l (left_ne_zero_of_mul h')
    have hb := matEB_ne_zero_imp l (right_ne_zero_of_mul h')
    have hc := matEB_ne_zero_imp l (right_ne_zero_of_mul h)
    rcases ha with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;>
      rcases hb with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;>
        rcases hc with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega
  by_cases h1 : j.1 + 1 = i.1
  · by_cases hil : i.1 = l - 1
    · have hi_not : ¬(i.1 + 1 < l) := by omega
      simp only [h1, hil, ↓reduceIte]
      change ⁅matEB l i, ⁅matEB l i, ⁅matEB l i, matEB l j⁆⁆⁆ = 0
      have hsq : matEB l i ^ 2 =
          -Matrix.single ⟨l - 1, by omega⟩ ⟨l + 1, by omega⟩ (2 : ℚ) := matEB_sq_last l hi_not
      have hcube : matEB l i ^ 3 = 0 := matEB_cube l i
      have hsq_ne : ∀ r s : Fin (2 * l + 1), (matEB l i ^ 2) r s ≠ 0 →
          r.1 = l - 1 ∧ s.1 = l + 1 := by
        intro r s h; rw [hsq, Matrix.neg_apply, Matrix.single_apply] at h; by_contra hnot
        have hnot' : ¬((⟨l - 1, by omega⟩ : Fin (2 * l + 1)) = r ∧
            (⟨l + 1, by omega⟩ : Fin (2 * l + 1)) = s) := fun ⟨a, b⟩ ↦
          hnot ⟨(congrArg Fin.val a).symm, (congrArg Fin.val b).symm⟩
        simp [hnot'] at h
      have h21 : matEB l i ^ 2 * matEB l j * matEB l i = 0 := by
        ext r s; simp only [Matrix.mul_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun p _ ↦ ?_; by_contra h
        have h' := left_ne_zero_of_mul h; have ha := hsq_ne r p (left_ne_zero_of_mul h')
        have hb := matEB_ne_zero_imp l (right_ne_zero_of_mul h')
        have hc := matEB_ne_zero_imp l (right_ne_zero_of_mul h)
        rcases hb with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;>
          rcases hc with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega
      have h12 : matEB l i * matEB l j * matEB l i ^ 2 = 0 := by
        ext r s; simp only [Matrix.mul_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun p _ ↦ ?_; by_contra h
        have h' := left_ne_zero_of_mul h
        have ha := matEB_ne_zero_imp l (left_ne_zero_of_mul h')
        have hb := matEB_ne_zero_imp l (right_ne_zero_of_mul h')
        have hc := hsq_ne k s (right_ne_zero_of_mul h)
        rcases ha with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;>
          rcases hb with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega
      have hexp : ⁅matEB l i, ⁅matEB l i, ⁅matEB l i, matEB l j⁆⁆⁆ =
          (matEB l i ^ 3) * matEB l j - (3 : ℚ) • (matEB l i ^ 2 * matEB l j * matEB l i) +
            (3 : ℚ) • (matEB l i * matEB l j * matEB l i ^ 2) - matEB l j * (matEB l i ^ 3) := by
        let E := matEB l i; let X := matEB l j
        change E * (E * (E * X - X * E) - (E * X - X * E) * E) -
            (E * (E * X - X * E) - (E * X - X * E) * E) * E =
          E ^ 3 * X - (3 : ℚ) • (E ^ 2 * X * E) + (3 : ℚ) • (E * X * E ^ 2) - X * E ^ 3
        rw [show E ^ 3 = E * E * E by rw [pow_succ, sq], sq E]
        simp only [mul_sub, sub_mul, Matrix.mul_assoc]
        have h3s : ∀ A : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℚ,
            (3 : ℚ) • A = A + A + A := fun A ↦ by
          rw [show (3 : ℚ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
        rw [h3s, h3s]; abel
      rw [hexp, hcube, h21, h12]; simp
    · have hi_lt' : i.1 + 1 < l := by omega
      simp only [h1, hil, ↓reduceIte]; change ⁅matEB l i, ⁅matEB l i, matEB l j⁆⁆ = 0
      exact ad_sq_eq_zero_of_sq_zero (matEB_mul_matEB_of_lt l hi_lt') (hEXE hi_lt' (.inl h1))
  · by_cases h2 : i.1 + 1 = j.1
    · have hi_lt' : i.1 + 1 < l := by omega
      simp only [h1, h2, ↓reduceIte]; change ⁅matEB l i, ⁅matEB l i, matEB l j⁆⁆ = 0
      exact ad_sq_eq_zero_of_sq_zero (matEB_mul_matEB_of_lt l hi_lt') (hEXE hi_lt' (.inr h2))
    · simp only [h1, h2, ↓reduceIte]; change ⁅matEB l i, matEB l j⁆ = 0; ext r s
      change (matEB l i * matEB l j - matEB l j * matEB l i) r s = 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sub_eq_zero]
      have hcomm : ∀ a b : Fin (DynkinType.B l).rank,
          a.1 ≠ b.1 → a.1 + 1 ≠ b.1 → b.1 + 1 ≠ a.1 →
          ∀ k : Fin (2 * l + 1), matEB l a r k * matEB l b k s = 0 := by
        intro a b hab h1' h2' k; have ha_lt : a.1 < l := a.2; have hb_lt : b.1 < l := b.2
        by_contra h
        have ha := matEB_ne_zero_imp l (left_ne_zero_of_mul h)
        have hb := matEB_ne_zero_imp l (right_ne_zero_of_mul h)
        rcases ha with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;>
          rcases hb with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega
      rw [Finset.sum_eq_zero fun k _ ↦ hcomm i j hne h2 h1 k,
        Finset.sum_eq_zero fun k _ ↦ hcomm j i hji h1 h2 k]

/-- Over `ℚ`, `(matHB l, matEB l, matFB l)` is a Serre system for `(B l).cartanMatrixᵀ`. -/
theorem isSerreSystem_B (l : ℕ) :
    TauCeti.IsSerreSystem ℚ (DynkinType.B l).cartanMatrixᵀ
      (matHB l) (matEB l) (matFB l) := by
  refine isSerreSystem_of_diagConjTranspose (deltaB l ℚ) (deltaB_ne_zero l ℚ)
    (fun i ↦ ⟨fun a ↦ (wtB l a i : ℚ), rfl⟩) (fun _ ↦ rfl)
    (matEB_lie_matFB_same l) (fun i j hij ↦ matEB_lie_matFB_ne l hij)
    (matHB_lie_matEB l) (serre_E_B l)

/-- The diagonal simple coroot matrices `matHB l` are `ℚ`-linearly independent. -/
theorem linearIndependent_matHB (l : ℕ) : LinearIndependent ℚ (matHB l) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hval : ∀ a : Fin (2 * l + 1),
      ∑ i : Fin (DynkinType.B l).rank, g i * (wtB l a i : ℚ) = 0 := fun a ↦ by
    have h := congrFun (congrFun hg a) a
    simpa only [Matrix.sum_apply, Matrix.smul_apply, matHB, Matrix.diagonal_apply, ↓reduceIte,
      smul_eq_mul, Matrix.zero_apply] using h
  have hdiag : ∀ i : Fin (DynkinType.B l).rank,
      (wtB l ⟨i.1, by have := i.2; change i.1 < l at this; omega⟩ i : ℚ) ≠ 0 := fun i ↦ by
    have hi_lt : i.1 < l := i.2; by_cases hi : i.1 + 1 < l
    · rw [wtB_of_lt_of_lt l hi_lt hi]; simp
    · rw [wtB_of_lt_of_last l hi_lt hi]; simp [show i.1 = l - 1 by omega]
  have hind : ∀ k : ℕ, (hk : k < (DynkinType.B l).rank) → g ⟨k, hk⟩ = 0 := by
    intro k; induction k with
    | zero =>
      intro hk; have hk_l : 0 < l := hk; have h0 := hval ⟨0, by omega⟩
      rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin (DynkinType.B l).rank)] at h0
      · exact (mul_eq_zero.mp h0).resolve_right (hdiag ⟨0, hk⟩)
      · intro i _ hi; have hi_lt : i.1 < l := i.2; have hne : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        have hwt : wtB l ⟨0, by omega⟩ i = 0 := by
          by_cases h1 : i.1 + 1 < l
          · rw [wtB_of_lt_of_lt l hk_l h1]; simp [hne.symm]
          · rw [wtB_of_lt_of_last l hk_l h1]; simp [show 0 ≠ l - 1 by omega]
        rw [hwt, Int.cast_zero, mul_zero]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    | succ k ih =>
      intro hk; have hk_l : k + 1 < l := hk; have hstep := hval ⟨k + 1, by omega⟩
      have hterm : ∀ i : Fin (DynkinType.B l).rank, i ≠ ⟨k + 1, hk⟩ →
          g i * (wtB l ⟨k + 1, by omega⟩ i : ℚ) = 0 := by
        intro i hi; have hi_lt : i.1 < l := i.2; by_cases hik : i.1 = k
        · rw [show i = ⟨k, by change k < l; omega⟩ from Fin.ext hik,
            ih (by change k < l; omega), zero_mul]
        · have hne : i.1 ≠ k + 1 := fun h ↦ hi (Fin.ext h)
          have hwt : wtB l ⟨k + 1, by omega⟩ i = 0 := by
            by_cases h1 : i.1 + 1 < l
            · rw [wtB_of_lt_of_lt l hk_l h1]; simp [hne.symm, Ne.symm hik]
            · rw [wtB_of_lt_of_last l hk_l h1]; simp [show k + 1 ≠ l - 1 by omega]
          rw [hwt, Int.cast_zero, mul_zero]
      rw [Finset.sum_eq_single (⟨k + 1, hk⟩ : Fin (DynkinType.B l).rank)
        (fun i _ hi ↦ hterm i hi) (fun h ↦ (h (Finset.mem_univ _)).elim)] at hstep
      exact (mul_eq_zero.mp hstep).resolve_right (hdiag ⟨k + 1, hk⟩)
  exact fun i ↦ hind i.1 i.2

/-- `ℤ`-basis of the weight lattice spanned by `wtB l`. -/
noncomputable def wBasisB (l : ℕ) :
    Module.Basis (Fin (DynkinType.B l).rank) ℤ (Submodule.span ℤ (Set.range (wtB l))) :=
  weightLatticeBasisOfSubfamily (wtB l)
    (fun i : Fin (DynkinType.B l).rank ↦ ⟨i.1, by have := i.2; change i.1 < l at this; omega⟩)
    (by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hval : ∀ j : Fin (DynkinType.B l).rank,
          ∑ i : Fin (DynkinType.B l).rank,
            g i * wtB l ⟨i.1, by have := i.2; change i.1 < l at this; omega⟩ j = 0 := fun j ↦ by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hg j
      have hind : ∀ d : ℕ, (hd : d < l) →
          g ⟨l - 1 - d, by change l - 1 - d < l; omega⟩ = 0 := by
        intro d; induction d with
        | zero =>
          intro hd; have hlast : l - 1 < (DynkinType.B l).rank := by change l - 1 < l; omega
          have h0 := hval ⟨l - 1, hlast⟩
          rw [Finset.sum_eq_single (⟨l - 1, hlast⟩ : Fin (DynkinType.B l).rank)] at h0
          · have hwt : wtB l ⟨l - 1, by omega⟩ ⟨l - 1, hlast⟩ = 2 := by
              rw [wtB_of_lt_of_last l (by dsimp; omega) (by dsimp; omega)]; simp
            rw [hwt] at h0
            simpa only [show l - 1 - 0 = l - 1 by omega] using (by omega : g ⟨l - 1, hlast⟩ = 0)
          · intro i _ hi; have hi_lt : i.1 < l := i.2
            have hne : i.1 ≠ l - 1 := fun h ↦ hi (Fin.ext h)
            have hwt : wtB l ⟨i.1, by omega⟩ ⟨l - 1, hlast⟩ = 0 := by
              rw [wtB_of_lt_of_last l hi_lt (by dsimp; omega)]; simp [hne]
            rw [hwt, mul_zero]
          · exact fun h ↦ (h (Finset.mem_univ _)).elim
        | succ d ih =>
          intro hd
          let j : Fin (DynkinType.B l).rank :=
            ⟨l - 1 - (d + 1), by change l - 1 - (d + 1) < l; omega⟩
          have hj_lt' : j.1 + 1 < l := by dsimp [j]; omega
          have hstep := hval j
          have hterm : ∀ i : Fin (DynkinType.B l).rank, i ≠ j →
              g i * wtB l ⟨i.1, by have := i.2; change i.1 < l at this; omega⟩ j = 0 := by
            intro i hi; have hi_lt : i.1 < l := i.2; have hne : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h)
            by_cases h1 : i.1 = l - 1 - d
            · rw [show i = ⟨l - 1 - d, by change l - 1 - d < l; omega⟩ from Fin.ext h1,
                ih (by omega), zero_mul]
            · have hwt : wtB l ⟨i.1, by omega⟩ j = 0 := by
                rw [wtB_of_lt_of_lt l hi_lt hj_lt']
                simp [hne, show i.1 ≠ j.1 + 1 by dsimp [j]; omega]
              rw [hwt, mul_zero]
          rw [Finset.sum_eq_single j (fun i _ hi ↦ hterm i hi)
            (fun h ↦ (h (Finset.mem_univ _)).elim)] at hstep
          have hwt : wtB l ⟨j.1, by omega⟩ j = 1 := by
            rw [wtB_of_lt_of_lt l (by dsimp [j]; omega) hj_lt']; simp
          rwa [hwt, mul_one] at hstep
      intro i; have hi_lt : i.1 < l := i.2
      have h := hind (l - 1 - i.1) (by omega)
      have heq : (⟨l - 1 - (l - 1 - i.1), by change l - 1 - (l - 1 - i.1) < l; omega⟩ :
          Fin (DynkinType.B l).rank) = i := Fin.ext (by dsimp; omega)
      simpa only [heq] using h)
    (by
      intro a; by_cases ha1 : a.1 < l
      · exact Submodule.subset_span ⟨⟨a.1, ha1⟩, rfl⟩
      · by_cases ha2 : a.1 = l
        · have hzero : wtB l a = 0 := by
            ext i; rw [show a = ⟨l, by omega⟩ from Fin.ext ha2, wtB_mid]; rfl
          rw [hzero]; exact Submodule.zero_mem _
        · have hrev_lt : (revB l a).1 < l := by simp only [revB_val]; omega
          have hneg : wtB l a = -wtB l (revB l a) := by
            ext i; simp only [Pi.neg_apply, wtB_revB, neg_neg]
          rw [hneg]
          exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨(revB l a).1, hrev_lt⟩, rfl⟩))

private theorem exists_int_sub {x y : ℚ} (hx : ∃ a : ℤ, (a : ℚ) = x)
    (hy : ∃ b : ℤ, (b : ℚ) = y) : ∃ z : ℤ, (z : ℚ) = x - y := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩; exact ⟨a - b, by push_cast; rfl⟩

private theorem exists_int_ite {p : Prop} [Decidable p] {x y : ℚ}
    (hx : ∃ a : ℤ, (a : ℚ) = x) (hy : ∃ b : ℤ, (b : ℚ) = y) :
    ∃ z : ℤ, (z : ℚ) = if p then x else y := by
  by_cases h : p <;> simp [h, hx, hy]

/-- Standard Chevalley datum of valid type `B_l` (`2 ≤ l`, `hl : (DynkinType.B l).Valid`), with
`dim = 2l + 1` and Lie algebra `so_{2l+1}`. -/
@[expose] noncomputable def classicalDatumB (l : ℕ) (hl : (DynkinType.B l).Valid) :
    ChevalleyDatum (.B l) hl :=
  mkMatrixChevalleyDatum (ht := hl) (matHB l) (matEB l) (matFB l) (isSerreSystem_B l)
    (wtB l) (fun _ ↦ rfl) (linearIndependent_matHB l) 3 (matEB_cube l) (matFB_cube l)
    (fun i ↦ dividedPower_mem_int_of_cube_zero
      (fun r s ↦ by
        rw [matEB_apply]
        exact exists_int_ite
          (exists_int_sub (exists_int_ite ⟨1, by norm_num⟩ ⟨0, by norm_num⟩)
            (exists_int_ite ⟨1, by norm_num⟩ ⟨0, by norm_num⟩))
          (exists_int_sub (exists_int_ite ⟨2, by norm_num⟩ ⟨0, by norm_num⟩)
            (exists_int_ite ⟨1, by norm_num⟩ ⟨0, by norm_num⟩)))
      (fun r s ↦ by
        by_cases hi : i.1 + 1 < l
        · rw [matEB_mul_matEB_of_lt l hi, Matrix.zero_apply, mul_zero]; exact ⟨0, by norm_num⟩
        · rw [matEB_sq_last l hi, Matrix.neg_apply, Matrix.single_apply]
          split_ifs <;> [exact ⟨-1, by norm_num⟩; exact ⟨0, by norm_num⟩]))
    (fun i ↦ dividedPower_mem_int_of_cube_zero
      (fun r s ↦ by
        rw [matFB_apply]
        exact exists_int_ite
          (exists_int_sub (exists_int_ite ⟨1, by norm_num⟩ ⟨0, by norm_num⟩)
            (exists_int_ite ⟨1, by norm_num⟩ ⟨0, by norm_num⟩))
          (exists_int_sub (exists_int_ite ⟨1, by norm_num⟩ ⟨0, by norm_num⟩)
            (exists_int_ite ⟨2, by norm_num⟩ ⟨0, by norm_num⟩)))
      (fun r s ↦ by
        have hl1 : 1 ≤ l := by have := i.2; change i.1 < l at this; omega
        by_cases hi : i.1 + 1 < l
        · have hsq : matFB l i ^ 2 = 0 := by
            rw [sq, matFB_eq_of_lt l hi]; simp only [sub_mul, mul_sub, matrix_single_mul_single]
            simp [Fin.ext_iff, show i.1 ≠ 2 * l - i.1 by omega,
              show 2 * l - 1 - i.1 ≠ i.1 + 1 by omega, show 2 * l - 1 - i.1 ≠ 2 * l - i.1 by omega]
          rw [hsq, Matrix.zero_apply, mul_zero]; exact ⟨0, by norm_num⟩
        · have hsq : matFB l i ^ 2 =
              -Matrix.single ⟨l + 1, by omega⟩ ⟨l - 1, by omega⟩ (2 : ℚ) := by
            rw [sq, matFB_eq_last l hi]; simp only [sub_mul, mul_sub, matrix_single_mul_single]
            simp [Fin.ext_iff, show l - 1 ≠ l by omega, show l - 1 ≠ l + 1 by omega]
          rw [hsq, Matrix.neg_apply, Matrix.single_apply]
          split_ifs <;> [exact ⟨-1, by norm_num⟩; exact ⟨0, by norm_num⟩]))
    (wBasisB l)

/-- Underlying `(2l + 1) × (2l + 1)` matrix over a field `K` of a `K`-point of
`classicalDatumB l hl` (for valid type `B_l`, `2 ≤ l`). -/
abbrev toMatB {l : ℕ} {hl : (DynkinType.B l).Valid} {K : Type u}
    [Field K] (g : (classicalDatumB l hl).points K) :
    Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K := g.1.1

/-- For valid type `B_l` (`2 ≤ l`), the representation dimension of `classicalDatumB l hl` is
`2 * l + 1`. -/
@[simp] theorem classicalDatumB_dim (l : ℕ) (hl : (DynkinType.B l).Valid) :
    (classicalDatumB l hl).dim = 2 * l + 1 := rfl

/-- For valid type `B_l` (`2 ≤ l`), the weight table of `classicalDatumB l hl` is `wtB l`. -/
@[simp] theorem classicalDatumB_weight (l : ℕ) (hl : (DynkinType.B l).Valid) :
    (classicalDatumB l hl).weight = wtB l := rfl

private theorem matrixRepRat_classicalDatumB (l : ℕ) (hl : (DynkinType.B l).Valid)
    (x : (DynkinType.B l).lieAlgebra hl) :
    (classicalDatumB l hl).matrixRepRat x = matrixSerreLieHom (ht := hl) (isSerreSystem_B l) x :=
  matrixRepRat_mkMatrixChevalleyDatum (ht := hl) _ _ _ _ _ _ _ _ _ _ _ _ _ x

/-- Matrix image of `e_i` in `classicalDatumB l hl` (`2 ≤ l`, `(DynkinType.B l).Valid`) over a
field `K` of characteristic zero (`[Field K] [CharZero K]`) for `i.1 + 1 < l`. -/
theorem matrixRep_classicalDatumB_e_of_lt (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.B l).rank} (hi : i.1 + 1 < l) :
    (classicalDatumB l hl).matrixRep K (1 ⊗ₜ[ℚ] ((DynkinType.B l).lieBasis hl).e i) =
      Matrix.single (⟨i.1, by omega⟩ : Fin (2 * l + 1)) (⟨i.1 + 1, by omega⟩ : Fin (2 * l + 1))
          (1 : K) -
        Matrix.single (⟨2 * l - 1 - i.1, by omega⟩ : Fin (2 * l + 1))
          (⟨2 * l - i.1, by omega⟩ : Fin (2 * l + 1)) (1 : K) := by
  rw [ChevalleyDatum.matrixRep_tmul, one_smul, matrixRepRat_classicalDatumB, matrixSerreLieHom_e]
  refine Matrix.ext fun (r s : Fin (2 * l + 1)) ↦ ?_
  change (matEB l i).map (algebraMap ℚ K) r s = _; rw [Matrix.map_apply, matEB_apply]
  simp only [hi, ↓reduceIte, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, eq_comm, map_sub]
  congr 1 <;> split_ifs <;> simp

/-- Matrix image of `e_i` in `classicalDatumB l hl` (`2 ≤ l`, `(DynkinType.B l).Valid`) over a
field `K` of characteristic zero (`[Field K] [CharZero K]`) for `¬(i.1 + 1 < l)`. -/
theorem matrixRep_classicalDatumB_e_last (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.B l).rank} (hi : ¬(i.1 + 1 < l)) :
    (classicalDatumB l hl).matrixRep K (1 ⊗ₜ[ℚ] ((DynkinType.B l).lieBasis hl).e i) =
      Matrix.single (⟨l - 1, by have := i.2; change i.1 < l at this; omega⟩ : Fin (2 * l + 1))
          (⟨l, by omega⟩ : Fin (2 * l + 1)) (2 : K) -
        Matrix.single (⟨l, by omega⟩ : Fin (2 * l + 1))
          (⟨l + 1, by have := i.2; change i.1 < l at this; omega⟩ : Fin (2 * l + 1)) (1 : K) := by
  rw [ChevalleyDatum.matrixRep_tmul, one_smul, matrixRepRat_classicalDatumB, matrixSerreLieHom_e]
  refine Matrix.ext fun (r s : Fin (2 * l + 1)) ↦ ?_
  change (matEB l i).map (algebraMap ℚ K) r s = _; rw [Matrix.map_apply, matEB_apply]
  simp only [hi, ↓reduceIte, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, eq_comm, map_sub]
  congr 1 <;> split_ifs <;> simp

/-- Matrix image of `f_i` in `classicalDatumB l hl` (`2 ≤ l`, `(DynkinType.B l).Valid`) over a
field `K` of characteristic zero (`[Field K] [CharZero K]`) for `i.1 + 1 < l`. -/
theorem matrixRep_classicalDatumB_f_of_lt (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.B l).rank} (hi : i.1 + 1 < l) :
    (classicalDatumB l hl).matrixRep K (1 ⊗ₜ[ℚ] ((DynkinType.B l).lieBasis hl).f i) =
      Matrix.single (⟨i.1 + 1, by omega⟩ : Fin (2 * l + 1)) (⟨i.1, by omega⟩ : Fin (2 * l + 1))
          (1 : K) -
        Matrix.single (⟨2 * l - i.1, by omega⟩ : Fin (2 * l + 1))
          (⟨2 * l - 1 - i.1, by omega⟩ : Fin (2 * l + 1)) (1 : K) := by
  rw [ChevalleyDatum.matrixRep_tmul, one_smul, matrixRepRat_classicalDatumB, matrixSerreLieHom_f]
  refine Matrix.ext fun (r s : Fin (2 * l + 1)) ↦ ?_
  change (matFB l i).map (algebraMap ℚ K) r s = _; rw [Matrix.map_apply, matFB_apply]
  simp only [hi, ↓reduceIte, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, eq_comm, map_sub]
  congr 1 <;> split_ifs <;> simp

/-- Matrix image of `f_i` in `classicalDatumB l hl` (`2 ≤ l`, `(DynkinType.B l).Valid`) over a
field `K` of characteristic zero (`[Field K] [CharZero K]`) for `¬(i.1 + 1 < l)`. -/
theorem matrixRep_classicalDatumB_f_last (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.B l).rank} (hi : ¬(i.1 + 1 < l)) :
    (classicalDatumB l hl).matrixRep K (1 ⊗ₜ[ℚ] ((DynkinType.B l).lieBasis hl).f i) =
      Matrix.single (⟨l, by omega⟩ : Fin (2 * l + 1))
          (⟨l - 1, by have := i.2; change i.1 < l at this; omega⟩ : Fin (2 * l + 1)) (1 : K) -
        Matrix.single (⟨l + 1, by have := i.2; change i.1 < l at this; omega⟩ : Fin (2 * l + 1))
          (⟨l, by omega⟩ : Fin (2 * l + 1)) (2 : K) := by
  rw [ChevalleyDatum.matrixRep_tmul, one_smul, matrixRepRat_classicalDatumB, matrixSerreLieHom_f]
  refine Matrix.ext fun (r s : Fin (2 * l + 1)) ↦ ?_
  change (matFB l i).map (algebraMap ℚ K) r s = _; rw [Matrix.map_apply, matFB_apply]
  simp only [hi, ↓reduceIte, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, eq_comm, map_sub]
  congr 1 <;> split_ifs <;> simp

/-! ### Orthogonal Lie subalgebra `soBSubalgebra`, Lie image, trace form, and bilinear invariance -/

/-- Orthogonal Lie subalgebra `so_{2l+1}(K)` over a field `K` preserving `omegaB l K`. -/
def soBSubalgebra (l : ℕ) (K : Type u) [Field K] :
    LieSubalgebra K (Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K) where
  carrier := { M | Mᵀ * omegaB l K + omegaB l K * M = 0 }
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy ↦ by
    change (x + y)ᵀ * omegaB l K + omegaB l K * (x + y) = 0
    rw [Matrix.transpose_add, add_mul, mul_add]
    calc xᵀ * omegaB l K + yᵀ * omegaB l K + (omegaB l K * x + omegaB l K * y)
        = (xᵀ * omegaB l K + omegaB l K * x) + (yᵀ * omegaB l K + omegaB l K * y) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  smul_mem' := fun c {x} hx ↦ by
    change (c • x)ᵀ * omegaB l K + omegaB l K * (c • x) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
  lie_mem' := fun {x y} hx hy ↦ by
    change (x * y - y * x)ᵀ * omegaB l K + omegaB l K * (x * y - y * x) = 0
    have hx' : xᵀ * omegaB l K = -(omegaB l K * x) := eq_neg_of_add_eq_zero_left hx
    have hy' : yᵀ * omegaB l K = -(omegaB l K * y) := eq_neg_of_add_eq_zero_left hy
    have h1 : yᵀ * (xᵀ * omegaB l K) = omegaB l K * (y * x) := by
      rw [hx', Matrix.mul_neg, ← Matrix.mul_assoc, hy', Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    have h2 : xᵀ * (yᵀ * omegaB l K) = omegaB l K * (x * y) := by
      rw [hy', Matrix.mul_neg, ← Matrix.mul_assoc, hx', Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, sub_mul, mul_sub, Matrix.mul_assoc,
      h1, h2]; abel

/-- Entrywise characterization of membership in `soBSubalgebra l K` over a field `K`. -/
theorem mem_soBSubalgebra_iff (l : ℕ) (K : Type u) [Field K]
    (M : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K) :
    M ∈ soBSubalgebra l K ↔
      ∀ r s : Fin (2 * l + 1),
        deltaB l K r * M r s + deltaB l K s * M (revB l s) (revB l r) = 0 := by
  have hmul : ∀ r s : Fin (2 * l + 1),
      (Mᵀ * omegaB l K + omegaB l K * M) (revB l r) s =
        deltaB l K s * M (revB l s) (revB l r) + deltaB l K r * M r s := by
    intro r s
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single (revB l s), Finset.sum_eq_single r]
    · rw [Matrix.transpose_apply, omegaB_apply, omegaB_apply]
      simp only [↓reduceIte, deltaB_revB]; ring
    · intro k _ hk; rw [omegaB_apply]
      simp [show revB l r ≠ revB l k from fun h ↦ hk (revB_injective l h).symm]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · intro k _ hk; rw [omegaB_apply]; simp [hk]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  constructor
  · intro hM r s
    have h0 := congrFun (congrFun hM (revB l r)) s
    rw [hmul, Matrix.zero_apply] at h0; rw [add_comm]; exact h0
  · intro hM; ext r s
    have h0 := hmul (revB l r) s; rw [revB_revB] at h0
    rw [h0, Matrix.zero_apply, add_comm]; simpa only [revB_revB] using hM (revB l r) s

private theorem card_lt_sum_two_mul (l : ℕ) :
    (Finset.univ.filter fun p : Fin (2 * l + 1) × Fin (2 * l + 1) ↦
      p.1.1 + p.2.1 < 2 * l).card = l * (2 * l + 1) := by
  have hpart : (Finset.univ.filter fun p : Fin (2 * l + 1) × Fin (2 * l + 1) ↦
      p.1.1 + p.2.1 < 2 * l).card =
      ∑ r : Fin (2 * l + 1), (Finset.univ.filter fun s : Fin (2 * l + 1) ↦
        r.1 + s.1 < 2 * l).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; simp [hp]
    · exact fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
    · intro q hq; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
      exact ⟨(q.1, q.2), by simp [hq], rfl⟩
  rw [hpart]
  have hrow : ∀ r : Fin (2 * l + 1),
      (Finset.univ.filter fun s : Fin (2 * l + 1) ↦ r.1 + s.1 < 2 * l).card = 2 * l - r.1 := by
    intro r
    have heq : (Finset.univ.filter fun s : Fin (2 * l + 1) ↦ r.1 + s.1 < 2 * l).map
        ⟨Fin.val, Fin.val_injective⟩ = Finset.range (2 * l - r.1) := by
      ext n; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨s, hs, hns⟩ ↦ by omega, fun hn ↦ ⟨⟨n, by omega⟩, by dsimp; omega, rfl⟩⟩
    have hc := congrArg Finset.card heq; rwa [Finset.card_map, Finset.card_range] at hc
  simp_rw [hrow]; rw [Fin.sum_univ_eq_sum_range (fun r ↦ 2 * l - r) (2 * l + 1)]
  have hsum : ∀ n : ℕ, 2 * ∑ r ∈ Finset.range (n + 1), (n - r) = n * (n + 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.sub_self, add_zero]
      have hshift : ∑ r ∈ Finset.range (n + 1), (n + 1 - r) =
          ∑ r ∈ Finset.range (n + 1), (n - r + 1) :=
        Finset.sum_congr rfl fun r hr ↦ by rw [Finset.mem_range] at hr; omega
      rw [hshift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one, mul_add, ih]; ring
  have h2 := hsum (2 * l)
  have hmul : 2 * (l * (2 * l + 1)) = 2 * l * (2 * l + 1) := by ring
  omega

/-- Over a field `K`, each weighted pair `Δ(b) E_{a,b} - Δ(a) E_{rev b, rev a}` lies in
`soBSubalgebra l K`. -/
theorem single_sub_rev_mem_soBSubalgebra (l : ℕ) (K : Type u) [Field K]
    (a b : Fin (2 * l + 1)) :
    Matrix.single a b (deltaB l K b) -
      Matrix.single (revB l b) (revB l a) (deltaB l K a) ∈ soBSubalgebra l K := by
  rw [mem_soBSubalgebra_iff]; intro r s; simp only [Matrix.sub_apply, Matrix.single_apply, mul_sub]
  have h1 : (revB l b = revB l s ∧ revB l a = revB l r) ↔ (a = r ∧ b = s) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨revB_injective l h2, revB_injective l h1⟩,
     fun ⟨h1, h2⟩ ↦ ⟨congrArg (revB l) h2, congrArg (revB l) h1⟩⟩
  have h2 : (a = revB l s ∧ b = revB l r) ↔ (revB l b = r ∧ revB l a = s) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨(revB_eq_iff l b r).mpr h2, (revB_eq_iff l a s).mpr h1⟩,
     fun ⟨h1, h2⟩ ↦ ⟨(revB_eq_iff l a s).mp h2, (revB_eq_iff l b r).mp h1⟩⟩
  have hc1 : deltaB l K r * (if a = r ∧ b = s then deltaB l K b else 0) =
      deltaB l K s * (if revB l b = revB l s ∧ revB l a = revB l r then deltaB l K a else 0) := by
    simp only [h1]; by_cases h : a = r ∧ b = s
    · rcases h with ⟨rfl, rfl⟩; simp [mul_comm]
    · simp [h]
  have hc2 : deltaB l K s * (if a = revB l s ∧ b = revB l r then deltaB l K b else 0) =
      deltaB l K r * (if revB l b = r ∧ revB l a = s then deltaB l K a else 0) := by
    simp only [h2]; by_cases h : revB l b = r ∧ revB l a = s
    · rcases h with ⟨rfl, rfl⟩; simp [deltaB_revB, mul_comm]
    · simp [h]
  linear_combination hc1 + hc2

/-- For valid type `B_l` (`2 ≤ l`) over a field `K` of characteristic zero
(`[Field K] [CharZero K]`), the Lie image of `classicalDatumB l hl` equals `soBSubalgebra l K`. -/
theorem lieImage_classicalDatumB (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [CharZero K] :
    (classicalDatumB l hl).lieImage K = soBSubalgebra l K := by
  refine (classicalDatumB l hl).lieImage_eq_of_le_of_finrank K (soBSubalgebra l K) ?_ ?_ ?_
  · intro i; have hi_lt : i.1 < l := i.2; by_cases hi : i.1 + 1 < l
    · rw [matrixRep_classicalDatumB_e_of_lt l hl K hi]
      have hmem := single_sub_rev_mem_soBSubalgebra l K ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
      have hra : revB l ⟨i.1, by omega⟩ = ⟨2 * l - i.1, by omega⟩ := Fin.ext (by simp [revB_val])
      have hrb : revB l ⟨i.1 + 1, by omega⟩ = ⟨2 * l - 1 - i.1, by omega⟩ :=
        Fin.ext (by simp [revB_val]; omega)
      simp only [deltaB, show i.1 ≠ l by omega, show i.1 + 1 ≠ l by omega, ↓reduceIte,
        hra, hrb] at hmem; exact hmem
    · rw [matrixRep_classicalDatumB_e_last l hl K hi]
      have hmem := single_sub_rev_mem_soBSubalgebra l K ⟨l - 1, by omega⟩ ⟨l, by omega⟩
      have hra : revB l ⟨l - 1, by omega⟩ = ⟨l + 1, by omega⟩ := Fin.ext (by simp [revB_val]; omega)
      have hrb : revB l ⟨l, by omega⟩ = ⟨l, by omega⟩ := Fin.ext (by simp [revB_val]; omega)
      simp only [deltaB, show l - 1 ≠ l by omega, ↓reduceIte, hra, hrb] at hmem; exact hmem
  · intro i; have hi_lt : i.1 < l := i.2; by_cases hi : i.1 + 1 < l
    · rw [matrixRep_classicalDatumB_f_of_lt l hl K hi]
      have hmem := single_sub_rev_mem_soBSubalgebra l K ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩
      have hra : revB l ⟨i.1 + 1, by omega⟩ = ⟨2 * l - 1 - i.1, by omega⟩ :=
        Fin.ext (by simp [revB_val]; omega)
      have hrb : revB l ⟨i.1, by omega⟩ = ⟨2 * l - i.1, by omega⟩ := Fin.ext (by simp [revB_val])
      simp only [deltaB, show i.1 + 1 ≠ l by omega, show i.1 ≠ l by omega, ↓reduceIte,
        hra, hrb] at hmem; exact hmem
    · rw [matrixRep_classicalDatumB_f_last l hl K hi]
      have hmem := single_sub_rev_mem_soBSubalgebra l K ⟨l, by omega⟩ ⟨l - 1, by omega⟩
      have hra : revB l ⟨l, by omega⟩ = ⟨l, by omega⟩ := Fin.ext (by simp [revB_val]; omega)
      have hrb : revB l ⟨l - 1, by omega⟩ = ⟨l + 1, by omega⟩ := Fin.ext (by simp [revB_val]; omega)
      simp only [deltaB, show l - 1 ≠ l by omega, ↓reduceIte, hra, hrb] at hmem; exact hmem
  · let S := Finset.univ.filter fun p : Fin (2 * l + 1) × Fin (2 * l + 1) ↦
      p.1.1 + p.2.1 < 2 * l
    let proj : soBSubalgebra l K →ₗ[K] (S → K) :=
      { toFun := fun M p ↦ M.1 p.1.1 p.1.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective proj := by
      intro M₁ M₂ h
      have hdiff : ∀ r s : Fin (2 * l + 1), r.1 + s.1 < 2 * l → M₁.1 r s = M₂.1 r s :=
        fun r s hrs ↦ congrFun h ⟨(r, s), by simp [S, hrs]⟩
      apply Subtype.ext; ext r s
      rcases lt_trichotomy (r.1 + s.1) (2 * l) with hlt | heq | hgt
      · exact hdiff r s hlt
      · have hs : s = revB l r := Fin.ext (by simp only [revB_val]; omega)
        subst hs
        have h1 := (mem_soBSubalgebra_iff l K M₁.1).mp M₁.2 r (revB l r)
        have h2 := (mem_soBSubalgebra_iff l K M₂.1).mp M₂.2 r (revB l r)
        rw [revB_revB, deltaB_revB] at h1 h2
        have h2d : (2 : K) * deltaB l K r ≠ 0 := mul_ne_zero two_ne_zero (deltaB_ne_zero l K r)
        have hM1 : M₁.1 r (revB l r) = 0 := (mul_eq_zero.mp (by linear_combination h1 :
          (2 : K) * deltaB l K r * M₁.1 r (revB l r) = 0)).resolve_left h2d
        have hM2 : M₂.1 r (revB l r) = 0 := (mul_eq_zero.mp (by linear_combination h2 :
          (2 : K) * deltaB l K r * M₂.1 r (revB l r) = 0)).resolve_left h2d
        rw [hM1, hM2]
      · have hlt' : (revB l s).1 + (revB l r).1 < 2 * l := by simp only [revB_val]; omega
        have h1 := (mem_soBSubalgebra_iff l K M₁.1).mp M₁.2 r s
        have h2 := (mem_soBSubalgebra_iff l K M₂.1).mp M₂.2 r s
        rw [hdiff (revB l s) (revB l r) hlt'] at h1
        have hsub : deltaB l K r * (M₁.1 r s - M₂.1 r s) = 0 := by linear_combination h1 - h2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (deltaB_ne_zero l K r))
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Fintype.card_coe, card_lt_sum_two_mul] at hle
    have hnr : (DynkinType.B l).numRoots = 2 * l ^ 2 := by simp
    have hrk : (DynkinType.B l).rank = l := rfl
    rw [hnr, hrk]; exact hle.trans_eq (by ring)

/-- For valid type `B_l` (`2 ≤ l`) over a field `K` of characteristic zero
(`[Field K] [CharZero K]`), the trace bilinear form on `classicalDatumB l hl` is nondegenerate. -/
theorem traceBilin_classicalDatumB_nondegenerate (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [CharZero K] :
    ((classicalDatumB l hl).traceBilin K).Nondegenerate := by
  refine ((classicalDatumB l hl).traceBilin_isSymm K).isRefl.nondegenerate_iff_separatingLeft.mpr ?_
  intro X hX
  have hXso : X.1 ∈ soBSubalgebra l K := by rw [← lieImage_classicalDatumB l hl K]; exact X.2
  have hXeq := (mem_soBSubalgebra_iff l K X.1).mp hXso
  apply Subtype.ext; ext (r : Fin (2 * l + 1)) (s : Fin (2 * l + 1))
  let M : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K := X.1
  let N : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K :=
    Matrix.single s r (deltaB l K r) - Matrix.single (revB l r) (revB l s) (deltaB l K s)
  have hNmem : N ∈ (classicalDatumB l hl).lieImage K := by
    rw [lieImage_classicalDatumB l hl K]; exact single_sub_rev_mem_soBSubalgebra l K s r
  have htr : (M * N).trace = 0 := by
    have h := hX ⟨N, hNmem⟩; rwa [ChevalleyDatum.traceBilin_apply] at h
  have hms : ∀ a b : Fin (2 * l + 1), ∀ c : K, (M * Matrix.single a b c).trace = c * M b a := by
    intro a b c; rw [Matrix.trace, Finset.sum_eq_single b]
    · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single a]
      · simp only [Matrix.single_apply_same]; ring
      · exact fun k _ hk ↦ by simp [hk.symm]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · exact fun k _ hk ↦ by
        rw [Matrix.diag_apply, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hk.symm]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  dsimp only [N] at htr
  rw [Matrix.mul_sub, Matrix.trace_sub, hms s r (deltaB l K r),
    hms (revB l r) (revB l s) (deltaB l K s)] at htr
  have h0 := hXeq r s
  change deltaB l K r * M r s + deltaB l K s * M (revB l s) (revB l r) = 0 at h0
  have h2 : (2 : K) * deltaB l K r * M r s = 0 := by linear_combination htr + h0
  exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero (deltaB_ne_zero l K r))

/-- For valid type `B_l` (`2 ≤ l`) over an algebraically closed field `K` of characteristic zero
(`[Field K] [IsAlgClosed K] [CharZero K]`), every `K`-point of `classicalDatumB l hl` preserves
the symmetric form `omegaB l K`. -/
theorem points_preserve_omegaB (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (g : (classicalDatumB l hl).points K) :
    (toMatB g)ᵀ * omegaB l K * toMatB g = omegaB l K := by
  refine (classicalDatumB l hl).points_preserve_bilinForm K (omegaB l K) ?_ ?_ g <;>
    exact fun i ↦ (show _ ∈ soBSubalgebra l K from by
      rw [← lieImage_classicalDatumB l hl K]; exact ⟨_, rfl⟩)

/-! ### Parabolic grading `degB`, nilradicals, standard parabolic, and Borel subgroup -/

/-- Integer grading `degB l J` for type `B_l`: for `a < l`, number of omitted nodes `i ≥ a`;
`0` at `a = l`; and `-degB l J (2l - a)` for `a > l`. -/
@[expose] noncomputable def degB (l : ℕ) (J : Set (Fin (DynkinType.B l).rank))
    (a : Fin (2 * l + 1)) : ℤ :=
  if a.1 < l then
    ∑ i : Fin (DynkinType.B l).rank,
      @ite ℤ (a.1 ≤ i.1 ∧ i ∉ J) (Classical.propDecidable _) 1 0
  else if a.1 = l then 0
  else
    -(∑ i : Fin (DynkinType.B l).rank,
      @ite ℤ ((revB l a).1 ≤ i.1 ∧ i ∉ J) (Classical.propDecidable _) 1 0)

/-- The parabolic grading `degB l J` vanishes at the middle index `l`. -/
theorem degB_mid (l : ℕ) (J : Set (Fin (DynkinType.B l).rank)) :
    degB l J ⟨l, by omega⟩ = 0 := by simp [degB]

/-- The parabolic grading `degB l J` is antisymmetric under `revB l`. -/
theorem degB_revB (l : ℕ) (J : Set (Fin (DynkinType.B l).rank)) (a : Fin (2 * l + 1)) :
    degB l J (revB l a) = -degB l J a := by
  have ha : a.1 < 2 * l + 1 := a.2; rw [degB, degB, revB_revB]
  by_cases h1 : a.1 < l
  · simp only [eq_true h1, eq_false (show ¬((revB l a).1 < l) by simp only [revB_val]; omega),
      eq_false (show ¬((revB l a).1 = l) by simp only [revB_val]; omega), ↓reduceIte]
  · by_cases h2 : a.1 = l
    · simp only [eq_false h1, eq_true h2,
        eq_false (show ¬((revB l a).1 < l) by simp only [revB_val]; omega),
        eq_true (show (revB l a).1 = l by simp only [revB_val]; omega), ↓reduceIte, neg_zero]
    · simp only [eq_false h1, eq_false h2,
        eq_true (show (revB l a).1 < l by simp only [revB_val]; omega), ↓reduceIte, neg_neg]

/-- For valid type `B_l` (`2 ≤ l`), explicit formula for `degB l ({0}ᶜ)` (values `1` at `0`,
`-1` at `2l`, and `0` elsewhere). -/
theorem degB_compl_singleton_zero (l : ℕ) (hl : (DynkinType.B l).Valid)
    (a : Fin (2 * l + 1)) :
    degB l ({⟨0, by have := DynkinType.valid_B.mp hl; change 0 < l; omega⟩}ᶜ) a =
      if a.1 = 0 then 1 else if a.1 = 2 * l then -1 else 0 := by
  have hl2 : 2 ≤ l := DynkinType.valid_B.mp hl
  let i0 : Fin (DynkinType.B l).rank := ⟨0, by change 0 < l; omega⟩
  have hsum : ∀ n : ℕ, n < l →
      (∑ i : Fin (DynkinType.B l).rank,
        @ite ℤ (n ≤ i.1 ∧ i ∉ ({i0}ᶜ : Set (Fin (DynkinType.B l).rank)))
          (Classical.propDecidable _) 1 0) = if n = 0 then 1 else 0 := by
    intro n hn; rw [Finset.sum_eq_single i0]
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not, and_true, i0]
      by_cases h0 : n = 0
      · subst h0; simp
      · simp [h0, show ¬(n ≤ 0) by omega]
    · intro i _ hi
      simp only [eq_false (show ¬(n ≤ i.1 ∧ i ∉ ({i0}ᶜ : Set (Fin (DynkinType.B l).rank))) from
        fun ⟨_, h⟩ ↦ h hi), ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [degB]; by_cases ha1 : a.1 < l
  · simp only [eq_true ha1, ↓reduceIte]; rw [hsum a.1 ha1]; simp [show a.1 ≠ 2 * l by omega]
  · by_cases ha2 : a.1 = l
    · simp only [eq_false ha1, eq_true ha2, eq_false (show a.1 ≠ 0 by omega),
        eq_false (show a.1 ≠ 2 * l by omega), ↓reduceIte]
    · have hrev : (revB l a).1 < l := by simp only [revB_val]; omega
      simp only [eq_false ha1, eq_false ha2, ↓reduceIte]; rw [hsum (revB l a).1 hrev]
      have hrev0 : ((revB l a).1 = 0) ↔ (a.1 = 2 * l) := by simp only [revB_val]; omega
      simp only [eq_false (show a.1 ≠ 0 by omega), ↓reduceIte, hrev0]; split_ifs <;> rfl

/-- For valid type `B_l` (`2 ≤ l`), explicit formula for `degB l ({l - 1}ᶜ)` (values `1` for
`< l`, `0` at `l`, `-1` for `> l`). -/
theorem degB_compl_singleton_last (l : ℕ) (hl : (DynkinType.B l).Valid)
    (a : Fin (2 * l + 1)) :
    degB l ({⟨l - 1, by have := DynkinType.valid_B.mp hl; change l - 1 < l; omega⟩}ᶜ) a =
      if a.1 < l then 1 else if a.1 = l then 0 else -1 := by
  have hl2 : 2 ≤ l := DynkinType.valid_B.mp hl
  let il : Fin (DynkinType.B l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
  have hsum : ∀ n : ℕ, n < l →
      (∑ i : Fin (DynkinType.B l).rank,
        @ite ℤ (n ≤ i.1 ∧ i ∉ ({il}ᶜ : Set (Fin (DynkinType.B l).rank)))
          (Classical.propDecidable _) 1 0) = 1 := by
    intro n hn; rw [Finset.sum_eq_single il]
    · simp only [eq_true (⟨by dsimp [il]; omega, fun h ↦ h rfl⟩ :
        n ≤ il.1 ∧ il ∉ ({il}ᶜ : Set (Fin (DynkinType.B l).rank))), ↓reduceIte]
    · intro i _ hi
      simp only [eq_false (show ¬(n ≤ i.1 ∧ i ∉ ({il}ᶜ : Set (Fin (DynkinType.B l).rank))) from
        fun ⟨_, h⟩ ↦ h hi), ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [degB]; by_cases ha1 : a.1 < l
  · simp only [eq_true ha1, ↓reduceIte]; exact hsum a.1 ha1
  · by_cases ha2 : a.1 = l
    · simp only [eq_false ha1, eq_true ha2, ↓reduceIte]
    · have hrev : (revB l a).1 < l := by simp only [revB_val]; omega
      simp only [eq_false ha1, eq_false ha2, ↓reduceIte]; rw [hsum (revB l a).1 hrev]

/-- For `J = ∅` (the Borel grading), `degB l ∅ a = l - a`. -/
theorem degB_empty (l : ℕ) (a : Fin (2 * l + 1)) :
    degB l ∅ a = (l : ℤ) - (a.1 : ℤ) := by
  have hcard : ∀ n : ℕ, n < l →
      (∑ i : Fin (DynkinType.B l).rank,
        @ite ℤ (n ≤ i.1 ∧ i ∉ (∅ : Set (Fin (DynkinType.B l).rank)))
          (Classical.propDecidable _) 1 0) = (l : ℤ) - (n : ℤ) := by
    intro n hn; classical
    have heq : (Finset.univ.filter fun i : Fin (DynkinType.B l).rank ↦ n ≤ i.1).map
        ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico n l := by
      ext k; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_Ico]
      exact ⟨fun ⟨i, hi, hki⟩ ↦ ⟨hki ▸ hi, hki ▸ i.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨k, h2⟩, h1, rfl⟩⟩
    have hc := congrArg Finset.card heq; rw [Finset.card_map, Nat.card_Ico] at hc
    simp only [Set.mem_empty_iff_false, not_false_eq_true, and_true, Finset.sum_boole]
    rw [hc]; omega
  simp only [degB]; by_cases ha1 : a.1 < l
  · simp only [eq_true ha1, ↓reduceIte]; exact hcard a.1 ha1
  · by_cases ha2 : a.1 = l
    · simp only [eq_false ha1, eq_true ha2, ↓reduceIte]; omega
    · have hrev : (revB l a).1 < l := by simp only [revB_val]; omega
      simp only [eq_false ha1, eq_false ha2, ↓reduceIte]; rw [hcard (revB l a).1 hrev, revB_val]
      omega

/-- For valid type `B_l` (`2 ≤ l`), grade differences `degB l J r - degB l J s` match
`parabolicHeight` of weight differences of `classicalDatumB l hl`. -/
theorem hdegB (l : ℕ) (hl : (DynkinType.B l).Valid)
    (J : Set (Fin (DynkinType.B l).rank)) :
    ∀ r s : Fin (2 * l + 1),
      ((degB l J r - degB l J s : ℤ) : ℚ) =
        ((1 : ℕ) : ℚ) * (DynkinType.B l).parabolicHeight hl J
          (fun k ↦ (((classicalDatumB l hl).weight r k -
            (classicalDatumB l hl).weight s k : ℤ) : ℚ)) := by
  classical
  have hl2 : 2 ≤ l := DynkinType.valid_B.mp hl
  let F : Fin (2 * l + 1) → ℚ := fun a ↦
    ((degB l J a : ℤ) : ℚ) -
      (DynkinType.B l).parabolicHeight hl J (fun k ↦ ((wtB l a k : ℤ) : ℚ))
  have hmid : F ⟨l, by omega⟩ = 0 := by
    have hwt0 : (fun k ↦ ((wtB l ⟨l, by omega⟩ k : ℤ) : ℚ)) = 0 := by ext k; simp [wtB_mid]
    simp only [F, degB_mid, Int.cast_zero, hwt0, map_zero, sub_self]
  have hstep : ∀ i : Fin (DynkinType.B l).rank,
      F ⟨i.1, by have := i.2; change i.1 < l at this; omega⟩ =
        F ⟨i.1 + 1, by have := i.2; change i.1 < l at this; omega⟩ := by
    intro i; have hi_lt : i.1 < l := i.2
    let a : Fin (2 * l + 1) := ⟨i.1, by omega⟩
    let b : Fin (2 * l + 1) := ⟨i.1 + 1, by omega⟩
    have he_ne : (classicalDatumB l hl).matrixRep ℚ
        (1 ⊗ₜ[ℚ] (DynkinType.B l).chevalleySystem hl ((DynkinType.B l).simpleIndex hl i)) a b ≠
          0 := by
      rw [DynkinType.chevalleySystem_simpleIndex]
      by_cases hi : i.1 + 1 < l
      · rw [matrixRep_classicalDatumB_e_of_lt l hl ℚ hi]
        have h2 : ¬(2 * l - 1 - i.1 = i.1 ∧ 2 * l - i.1 = i.1 + 1) := by omega
        simp [a, b, Matrix.sub_apply, Fin.ext_iff, eq_false h2]
      · rw [matrixRep_classicalDatumB_e_last l hl ℚ hi]
        have h1 : l - 1 = i.1 ∧ l = i.1 + 1 := by omega
        simp [a, b, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, eq_true h1,
          show l ≠ i.1 by omega]
    have hwt := (classicalDatumB l hl).weight_sub_eq_root_of_matrixRep_chevalleySystem_ne_zero ℚ
      ((DynkinType.B l).simpleIndex hl i) he_ne
    have hwtQ : (fun k ↦ ((wtB l a k : ℤ) : ℚ)) - (fun k ↦ ((wtB l b k : ℤ) : ℚ)) =
        ((DynkinType.B l).rationalRootSystem hl).root ((DynkinType.B l).simpleIndex hl i) := by
      ext k; have hk := congrFun hwt k
      simp only [Pi.sub_apply, classicalDatumB_weight] at hk
      simp only [Pi.sub_apply, root_rationalRootSystem]; exact_mod_cast hk
    have hdeg_step : degB l J a - degB l J b = if i ∈ J then 0 else 1 := by
      by_cases hi : i.1 + 1 < l
      · simp only [degB, eq_true hi_lt, eq_true hi, ↓reduceIte, a, b]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · have h2 : ¬(i.1 + 1 ≤ i.1) := by omega
          by_cases hJ : i ∈ J
          · simp only [le_rfl, eq_false h2, eq_true hJ, not_true_eq_false, and_false, ↓reduceIte,
              sub_self]
          · simp only [le_rfl, eq_false h2, eq_false hJ, not_false_eq_true, and_true, ↓reduceIte,
              sub_zero]
        · intro k _ hk
          have hne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
          have heq : (i.1 ≤ k.1) ↔ (i.1 + 1 ≤ k.1) := by omega
          by_cases hP : i.1 + 1 ≤ k.1 ∧ k ∉ J
          · simp only [eq_true (⟨heq.mpr hP.1, hP.2⟩ : i.1 ≤ k.1 ∧ k ∉ J), eq_true hP,
              ↓reduceIte, sub_self]
          · have hP1 : ¬(i.1 ≤ k.1 ∧ k ∉ J) := fun ⟨h, hj⟩ ↦ hP ⟨heq.mp h, hj⟩
            simp only [eq_false hP1, eq_false hP, ↓reduceIte, sub_self]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [show b = ⟨l, by omega⟩ from Fin.ext (by dsimp [b]; omega), degB_mid, sub_zero]
        simp only [degB, eq_true hi_lt, ↓reduceIte, a]
        rw [Finset.sum_eq_single i]
        · by_cases hJ : i ∈ J
          · simp only [le_rfl, eq_true hJ, not_true_eq_false, and_false, ↓reduceIte]
          · simp only [le_rfl, eq_false hJ, not_false_eq_true, and_true, ↓reduceIte]
        · intro k _ hk
          have hk_lt : k.1 < l := k.2; have hne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
          simp only [eq_false (show ¬(i.1 ≤ k.1) by omega), false_and, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
    have hph : (DynkinType.B l).parabolicHeight hl J (fun k ↦ ((wtB l a k : ℤ) : ℚ)) -
        (DynkinType.B l).parabolicHeight hl J (fun k ↦ ((wtB l b k : ℤ) : ℚ)) =
        ((degB l J a - degB l J b : ℤ) : ℚ) := by
      rw [← map_sub, hwtQ, hdeg_step]
      by_cases hJ : i ∈ J
      · rw [(DynkinType.B l).parabolicHeight_root_simpleIndex_of_mem hl hJ]
        simp only [eq_true hJ, ↓reduceIte, Int.cast_zero]
      · rw [(DynkinType.B l).parabolicHeight_root_simpleIndex_of_notMem hl hJ]
        simp only [eq_false hJ, ↓reduceIte, Int.cast_one]
    dsimp only [F]; push_cast at hph; linarith
  have hzero_le : ∀ d : ℕ, d ≤ l → F ⟨l - d, by omega⟩ = 0 := by
    intro d; induction d with
    | zero => intro _; simpa using hmid
    | succ d ih =>
      intro hd
      have h1 := hstep ⟨l - (d + 1), by change l - (d + 1) < l; omega⟩
      have h2 : (⟨l - (d + 1) + 1, by omega⟩ : Fin (2 * l + 1)) = ⟨l - d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h2, ih (by omega)] at h1; exact h1
  have hF0 : ∀ a : Fin (2 * l + 1), F a = 0 := by
    intro a; by_cases ha : a.1 ≤ l
    · rw [show a = ⟨l - (l - a.1), by omega⟩ from Fin.ext (by dsimp; omega)]
      exact hzero_le (l - a.1) (by omega)
    · have hrev_le : (revB l a).1 ≤ l := by simp only [revB_val]; omega
      have hrev0 : F (revB l a) = 0 := by
        rw [show revB l a = ⟨l - (l - (revB l a).1), by omega⟩ from Fin.ext (by dsimp; omega)]
        exact hzero_le (l - (revB l a).1) (by omega)
      have hneg : F (revB l a) = -F a := by
        have hwt_neg : (fun k ↦ ((wtB l (revB l a) k : ℤ) : ℚ)) =
            -(fun k ↦ ((wtB l a k : ℤ) : ℚ)) := by
          ext k; simp only [Pi.neg_apply, wtB_revB, Int.cast_neg]
        simp only [F, degB_revB, Int.cast_neg, hwt_neg, map_neg]; ring
      linarith
  intro r s
  have hsub : (fun k ↦ ((wtB l r k - wtB l s k : ℤ) : ℚ)) =
      (fun k ↦ ((wtB l r k : ℤ) : ℚ)) - (fun k ↦ ((wtB l s k : ℤ) : ℚ)) := by
    ext k; simp only [Int.cast_sub]; rfl
  simp only [Nat.cast_one, one_mul, classicalDatumB_weight, hsub, map_sub]
  rw [Int.cast_sub]
  have hr := hF0 r; have hs := hF0 s; dsimp only [F] at hr hs; linarith

/-- For valid type `B_l` (`2 ≤ l`) over a field `K` of characteristic zero
(`[Field K] [CharZero K]`), two-way (`↔`) matrix characterization of the parabolic nilradical
of `classicalDatumB l hl` via `degB`: membership in `soBSubalgebra l K` with entries vanishing
whenever `degB l J r ≤ degB l J s`. -/
theorem mem_map_parabolicNilradical_B_iff (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [CharZero K] (J : Set (Fin (DynkinType.B l).rank))
    (M : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K) :
    M ∈ ((DynkinType.B l).parabolicNilradical hl K J).map ((classicalDatumB l hl).matrixRep K) ↔
      M ∈ soBSubalgebra l K ∧ ∀ r s : Fin (2 * l + 1), degB l J r ≤ degB l J s → M r s = 0 := by
  have h := (classicalDatumB l hl).mem_map_parabolicNilradical_iff_of_deg K (degB l J) 1 one_pos
    (hdegB l hl J) M
  rwa [lieImage_classicalDatumB l hl K] at h

/-- For valid type `B_l` (`2 ≤ l`) over a field `K` of characteristic zero
(`[Field K] [CharZero K]`), two-way (`↔`) matrix characterization of the Borel nilradical of
`classicalDatumB l hl`: membership in `soBSubalgebra l K` with strictly upper triangular
entries (`s ≤ r → M r s = 0`). -/
theorem mem_map_borelNilradical_B_iff (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [CharZero K] (M : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K) :
    M ∈ ((DynkinType.B l).borelNilradical hl K).map ((classicalDatumB l hl).matrixRep K) ↔
      M ∈ soBSubalgebra l K ∧ ∀ r s : Fin (2 * l + 1), s ≤ r → M r s = 0 := by
  rw [show (DynkinType.B l).borelNilradical hl K = (DynkinType.B l).parabolicNilradical hl K ∅ from
    rfl, mem_map_parabolicNilradical_B_iff]
  refine and_congr_right fun _ ↦ ⟨fun h r s hrs ↦ h r s ?_, fun h r s hrs ↦ h r s ?_⟩
  · rw [degB_empty, degB_empty]; exact Int.sub_le_sub_left (Int.ofNat_le.mpr hrs) l
  · rw [degB_empty, degB_empty] at hrs; exact Fin.le_def.mpr (by omega)

/-- For valid type `B_l` (`2 ≤ l`) over a field `K` of characteristic zero
(`[Field K] [CharZero K]`), points of the standard parabolic subgroup of `classicalDatumB l hl`
vanish on matrix entries `(r, s)` with `degB l J r < degB l J s` (one-way implication). -/
theorem standardParabolic_B_apply_eq_zero (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [CharZero K] (J : Set (Fin (DynkinType.B l).rank))
    (p : (classicalDatumB l hl).standardParabolic K J)
    {r s : Fin (2 * l + 1)} (hrs : degB l J r < degB l J s) :
    toMatB p.1 r s = 0 :=
  (classicalDatumB l hl).standardParabolic_apply_eq_zero_of_deg_lt K (degB l J) 1 one_pos
    (hdegB l hl J) p hrs

/-- For valid type `B_l` (`2 ≤ l`) over a field `K` of characteristic zero
(`[Field K] [CharZero K]`), points of the Borel subgroup of `classicalDatumB l hl` are upper
triangular (`s < r → toMatB b.1 r s = 0`, one-way implication). -/
theorem borelSubgroup_B_apply_eq_zero (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [CharZero K] (b : (classicalDatumB l hl).borelSubgroup K)
    {r s : Fin (2 * l + 1)} (hrs : s < r) :
    toMatB b.1 r s = 0 :=
  (classicalDatumB l hl).borelSubgroup_apply_eq_zero_of_lt K (degB l ∅) 1 one_pos (hdegB l hl ∅)
    (fun (x y : Fin (2 * l + 1)) h ↦ by rw [degB_empty, degB_empty]; omega) b hrs

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Positive non-vacuity witness: `Matrix (Fin 5) (Fin 5) ℚ` is nontrivial, and `matEB 2 ⟨0, _⟩`
is nonzero and lies in `soBSubalgebra 2 ℚ`. -/
theorem matEB_zero_mem_soBSubalgebra_two_rat :
    Nontrivial (Matrix (Fin 5) (Fin 5) ℚ) ∧
      matEB 2 ⟨0, by decide⟩ ≠ 0 ∧ matEB 2 ⟨0, by decide⟩ ∈ soBSubalgebra 2 ℚ := by
  have hlt : (⟨0, by decide⟩ : Fin (DynkinType.B 2).rank).1 + 1 < 2 := by decide
  refine ⟨inferInstance, fun h ↦ ?_, ?_⟩
  · have h01 := congrFun (congrFun h 0) 1
    rw [matEB_eq_of_lt 2 hlt] at h01; norm_num at h01
  · rw [matEB_eq_of_lt 2 hlt]
    simpa [deltaB, revB] using single_sub_rev_mem_soBSubalgebra 2 ℚ 0 1

/-- Negative non-tautology witness: `Matrix (Fin 5) (Fin 5) ℚ` is nontrivial, and the identity
matrix `1` is not in `soBSubalgebra 2 ℚ`. -/
theorem one_notMem_soBSubalgebra_two_rat :
    Nontrivial (Matrix (Fin 5) (Fin 5) ℚ) ∧
      (1 : Matrix (Fin 5) (Fin 5) ℚ) ∉ soBSubalgebra 2 ℚ := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have h0 := (mem_soBSubalgebra_iff 2 ℚ 1).mp h 0 0
  norm_num [deltaB, revB] at h0

end TypeBDefinitions

end TauCeti.DynkinType
