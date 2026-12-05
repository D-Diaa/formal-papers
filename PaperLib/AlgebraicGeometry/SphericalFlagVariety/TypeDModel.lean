module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ClassicalBase
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.TypeAModel

/-!
# Concrete Standard Chevalley Datum of Type `D_l`

This module constructs the concrete standard Chevalley datum `classicalDatumD l hl` of type `D_l`
(`(DynkinType.D l).Valid`, i.e. `4 ≤ l`, matrix dimension `2 * l`, Lie algebra `so_{2l}`) via
`mkMatrixChevalleyDatum`.

## Main declarations

- `revD`, `omegaD`: anti-diagonal index reversal `a ↦ 2l - 1 - a` on `Fin (2 * l)` and the
  symmetric anti-diagonal form `Ω_D` over any ring `R`.
- `matED`, `matFD`, `wtD`, `matHD`, `isSerreSystem_D`, `wBasisD`: rational matrix Serre system
  and `ℤ`-basis of the weight lattice for type `D_l` (`4 ≤ l`).
- `classicalDatumD`, `toMatD`, `soDSubalgebra`, `lieImage_classicalDatumD`,
  `traceBilin_classicalDatumD_nondegenerate`, `points_preserve_omegaD`: standard matrix Chevalley
  datum of type `D_l` (`(DynkinType.D l).Valid`, i.e. `4 ≤ l`); identification of its Lie image
  with `so_{2l}(K)` and nondegeneracy of its trace form over any field `K` of characteristic zero
  (`[CharZero K]`); invariance of `omegaD l K` under group points (`points_preserve_omegaD`) over
  an algebraically closed field `K` of characteristic zero (`[IsAlgClosed K] [CharZero K]`).
- `degDPos`, `degD`, `hdegD`, `mem_map_parabolicNilradical_D_iff`, `mem_map_borelNilradical_D_iff`,
  `standardParabolic_D_apply_eq_zero`, `borelSubgroup_D_apply_eq_zero`: scale-`2` parabolic grading
  for type `D_l` (`4 ≤ l`); over a field `K` of characteristic zero (`[CharZero K]`), `degD` gives
  a two-way (`↔`) grading characterization of `parabolicNilradical` and `borelNilradical`, and
  proves one-way entry vanishing (`degD r < degD s` / `s < r`) for `standardParabolic` and
  `borelSubgroup`.
- `single_sub_rev_zero_one_mem_soDSubalgebra_four_rat`, `one_notMem_soDSubalgebra_four_rat`:
  positive and negative non-vacuity witnesses for `soDSubalgebra 4 ℚ` on
  `Matrix (Fin 8) (Fin 8) ℚ`.
-/

public section

universe u

open scoped Matrix

namespace TauCeti.DynkinType

section TypeDDefinitions

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Index reversal `a ↦ 2l - 1 - a` on `Fin (2 * l)`. -/
@[expose] def revD (l : ℕ) (a : Fin (2 * l)) : Fin (2 * l) := ⟨2 * l - 1 - a.1, by omega⟩

/-- Underlying natural number value of `revD l a`. -/
@[simp] theorem revD_val (l : ℕ) (a : Fin (2 * l)) : (revD l a).1 = 2 * l - 1 - a.1 := rfl

/-- `revD l` is an involution on `Fin (2 * l)`. -/
@[simp] theorem revD_revD (l : ℕ) (a : Fin (2 * l)) : revD l (revD l a) = a :=
  Fin.ext (by simp only [revD_val]; omega)

/-- `revD l` is injective on `Fin (2 * l)`. -/
theorem revD_injective (l : ℕ) : Function.Injective (revD l) := fun _ _ h ↦ by
  simpa only [revD_revD] using congrArg (revD l) h

/-- Symmetry of equality under the involution `revD l`. -/
theorem revD_eq_iff (l : ℕ) (a b : Fin (2 * l)) : revD l a = b ↔ a = revD l b :=
  ⟨fun h ↦ by rw [← h, revD_revD], fun h ↦ by rw [h, revD_revD]⟩

/-- Symmetric anti-diagonal form `Ω_D` over any ring `R` with `(Ω_D)_{r, 2l-1-r} = 1`. -/
@[expose] def omegaD (l : ℕ) (R : Type*) [Ring R] : Matrix (Fin (2 * l)) (Fin (2 * l)) R :=
  Matrix.of fun r s ↦ if r = revD l s then 1 else 0

/-- Entry evaluation of the anti-diagonal form `omegaD l R` over any ring `R`. -/
theorem omegaD_apply (l : ℕ) (R : Type*) [Ring R] (r s : Fin (2 * l)) :
    omegaD l R r s = if r = revD l s then 1 else 0 := rfl

/-- The anti-diagonal form `omegaD l R` is symmetric over any ring `R`. -/
theorem omegaD_transpose (l : ℕ) (R : Type*) [Ring R] : (omegaD l R)ᵀ = omegaD l R := by
  ext r s; rw [Matrix.transpose_apply, omegaD_apply, omegaD_apply]
  have h : (s = revD l r) ↔ (r = revD l s) :=
    ⟨fun hs ↦ by rw [hs, revD_revD], fun hr ↦ by rw [hr, revD_revD]⟩
  simp only [h]

/-- Simple positive root matrix of type `D_l` (`4 ≤ l`) in `M_{2l}(ℚ)`:
`E_{i,i+1} - E_{2l-2-i, 2l-1-i}` for `i < l - 1`, and
`E_{l-2, l} - E_{l-1, l+1}` for `i = l - 1`. -/
@[expose] def matED (l : ℕ) (hl : 4 ≤ l) (i : Fin (DynkinType.D l).rank) :
    Matrix (Fin (2 * l)) (Fin (2 * l)) ℚ :=
  if h : i.1 + 1 < l then
    Matrix.single ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ 1 -
      Matrix.single ⟨2 * l - 2 - i.1, by omega⟩ ⟨2 * l - 1 - i.1, by omega⟩ 1
  else
    Matrix.single ⟨l - 2, by omega⟩ ⟨l, by omega⟩ 1 -
      Matrix.single ⟨l - 1, by omega⟩ ⟨l + 1, by omega⟩ 1

/-- Simple negative root matrix of type `D_l` (`4 ≤ l`) in `M_{2l}(ℚ)`: `(matED l hl i)ᵀ`. -/
@[expose] def matFD (l : ℕ) (hl : 4 ≤ l) (i : Fin (DynkinType.D l).rank) :
    Matrix (Fin (2 * l)) (Fin (2 * l)) ℚ := (matED l hl i)ᵀ

/-- Cartan weight table of the standard `2l`-dimensional representation of `so_{2l}`. -/
@[expose] def wtD (l : ℕ) (a : Fin (2 * l)) (i : Fin (DynkinType.D l).rank) : ℤ :=
  if i.1 + 1 < l then
    (if a.1 = i.1 then 1 else 0) - (if a.1 = i.1 + 1 then 1 else 0) +
      (if a.1 = 2 * l - 2 - i.1 then 1 else 0) - (if a.1 = 2 * l - 1 - i.1 then 1 else 0)
  else
    (if a.1 = l - 2 then 1 else 0) + (if a.1 = l - 1 then 1 else 0) -
      (if a.1 = l then 1 else 0) - (if a.1 = l + 1 then 1 else 0)

/-- Simple coroot diagonal matrix `H_i` of type `D_l`. -/
@[expose] def matHD (l : ℕ) (i : Fin (DynkinType.D l).rank) :
    Matrix (Fin (2 * l)) (Fin (2 * l)) ℚ := Matrix.diagonal fun a ↦ (wtD l a i : ℚ)

/-- Weight antisymmetry under index reversal: `wtD l (revD l a) i = -wtD l a i` for `4 ≤ l`. -/
theorem wtD_revD (l : ℕ) (hl : 4 ≤ l) (a : Fin (2 * l)) (i : Fin (DynkinType.D l).rank) :
    wtD l (revD l a) i = -wtD l a i := by
  have hi : i.1 < l := i.2; have ha : a.1 < 2 * l := a.2
  simp only [wtD, revD_val]
  by_cases h : i.1 + 1 < l
  · simp only [eq_true h, ↓reduceIte,
      show (2 * l - 1 - a.1 = i.1) ↔ (a.1 = 2 * l - 1 - i.1) by omega,
      show (2 * l - 1 - a.1 = i.1 + 1) ↔ (a.1 = 2 * l - 2 - i.1) by omega,
      show (2 * l - 1 - a.1 = 2 * l - 2 - i.1) ↔ (a.1 = i.1 + 1) by omega,
      show (2 * l - 1 - a.1 = 2 * l - 1 - i.1) ↔ (a.1 = i.1) by omega]; ring
  · simp only [eq_false h, ↓reduceIte,
      show (2 * l - 1 - a.1 = l - 2) ↔ (a.1 = l + 1) by omega,
      show (2 * l - 1 - a.1 = l - 1) ↔ (a.1 = l) by omega,
      show (2 * l - 1 - a.1 = l) ↔ (a.1 = l - 1) by omega,
      show (2 * l - 1 - a.1 = l + 1) ↔ (a.1 = l - 2) by omega]; ring

private theorem wtD_of_lt_of_lt (l : ℕ) {a : Fin (2 * l)} (ha : a.1 < l)
    {i : Fin (DynkinType.D l).rank} (hi : i.1 + 1 < l) :
    wtD l a i = (if a.1 = i.1 then 1 else 0) - (if a.1 = i.1 + 1 then 1 else 0) := by
  simp [wtD, hi, show a.1 ≠ 2 * l - 2 - i.1 by omega, show a.1 ≠ 2 * l - 1 - i.1 by omega]

private theorem wtD_of_lt_of_last (l : ℕ) {a : Fin (2 * l)} (ha : a.1 < l)
    {i : Fin (DynkinType.D l).rank} (hi : ¬(i.1 + 1 < l)) :
    wtD l a i = (if a.1 = l - 2 then 1 else 0) + (if a.1 = l - 1 then 1 else 0) := by
  simp [wtD, hi, show a.1 ≠ l by omega, show a.1 ≠ l + 1 by omega]

/-- Explicit matrix-unit formula for `matED l hl i` when `4 ≤ l` and `i.1 + 1 < l`. -/
theorem matED_eq_of_lt (l : ℕ) (hl : 4 ≤ l) {i : Fin (DynkinType.D l).rank}
    (hi : i.1 + 1 < l) :
    matED l hl i =
      Matrix.single ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ 1 -
        Matrix.single ⟨2 * l - 2 - i.1, by omega⟩ ⟨2 * l - 1 - i.1, by omega⟩ 1 := by
  simp only [matED, hi, ↓reduceDIte]

/-- Explicit matrix-unit formula for `matED l hl i` (`4 ≤ l`) at the last simple root
`i.1 = l - 1` (`¬(i.1 + 1 < l)`). -/
theorem matED_eq_last (l : ℕ) (hl : 4 ≤ l) {i : Fin (DynkinType.D l).rank}
    (hi : ¬(i.1 + 1 < l)) :
    matED l hl i =
      Matrix.single ⟨l - 2, by omega⟩ ⟨l, by omega⟩ 1 -
        Matrix.single ⟨l - 1, by omega⟩ ⟨l + 1, by omega⟩ 1 := by
  simp only [matED, hi, ↓reduceDIte]

/-- Explicit matrix-unit formula for `matFD l hl i` when `4 ≤ l` and `i.1 + 1 < l`. -/
theorem matFD_eq_of_lt (l : ℕ) (hl : 4 ≤ l) {i : Fin (DynkinType.D l).rank}
    (hi : i.1 + 1 < l) :
    matFD l hl i =
      Matrix.single ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ 1 -
        Matrix.single ⟨2 * l - 1 - i.1, by omega⟩ ⟨2 * l - 2 - i.1, by omega⟩ 1 := by
  ext r s; rw [matFD, Matrix.transpose_apply, matED_eq_of_lt l hl hi]
  simp only [Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, and_comm, eq_comm]

/-- Explicit matrix-unit formula for `matFD l hl i` (`4 ≤ l`) at the last simple root
`i.1 = l - 1` (`¬(i.1 + 1 < l)`). -/
theorem matFD_eq_last (l : ℕ) (hl : 4 ≤ l) {i : Fin (DynkinType.D l).rank}
    (hi : ¬(i.1 + 1 < l)) :
    matFD l hl i =
      Matrix.single ⟨l, by omega⟩ ⟨l - 2, by omega⟩ 1 -
        Matrix.single ⟨l + 1, by omega⟩ ⟨l - 1, by omega⟩ 1 := by
  ext r s; rw [matFD, Matrix.transpose_apply, matED_eq_last l hl hi]
  simp only [Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, and_comm, eq_comm]

private theorem cartanMatrixT_D_apply (l : ℕ) (hl : 4 ≤ l)
    (i j : Fin (DynkinType.D l).rank) :
    (DynkinType.D l).cartanMatrixᵀ i j =
      if i.1 = j.1 then 2
      else if (i.1 + 1 = j.1 ∧ j.1 + 2 < l) ∨ (j.1 + 1 = i.1 ∧ i.1 + 2 < l) ∨
        (i.1 + 3 = l ∧ (j.1 + 2 = l ∨ j.1 + 1 = l)) ∨
        (j.1 + 3 = l ∧ (i.1 + 2 = l ∨ i.1 + 1 = l)) then -1
      else 0 := by
  rw [Matrix.transpose_apply, DynkinType.cartanMatrix_D]
  change (if j = i then 2 else if l ≤ 2 then 0
    else if j.1 + 1 = i.1 ∧ i.1 + 2 < l then -1
    else if i.1 + 1 = j.1 ∧ j.1 + 2 < l then -1
    else if j.1 + 3 = l ∧ (i.1 + 2 = l ∨ i.1 + 1 = l) then -1
    else if i.1 + 3 = l ∧ (j.1 + 2 = l ∨ j.1 + 1 = l) then -1 else 0) = _
  simp only [Fin.ext_iff, show ¬(l ≤ 2) by omega, ↓reduceIte]
  by_cases h0 : i.1 = j.1
  · simp only [eq_true h0, eq_true h0.symm, ↓reduceIte]
  · simp only [eq_false h0, eq_false (Ne.symm h0), ↓reduceIte]
    by_cases h1 : j.1 + 1 = i.1 ∧ i.1 + 2 < l
    · simp only [eq_true h1, or_true, true_or, ↓reduceIte]
    · by_cases h2 : i.1 + 1 = j.1 ∧ j.1 + 2 < l
      · simp only [eq_false h1, eq_true h2, true_or, ↓reduceIte]
      · by_cases h3 : j.1 + 3 = l ∧ (i.1 + 2 = l ∨ i.1 + 1 = l)
        · simp only [eq_false h1, eq_false h2, eq_true h3, or_true, ↓reduceIte]
        · by_cases h4 : i.1 + 3 = l ∧ (j.1 + 2 = l ∨ j.1 + 1 = l)
          · simp only [eq_false h1, eq_false h2, eq_false h3, eq_true h4, or_true, true_or,
              ↓reduceIte]
          · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, or_false, ↓reduceIte]

private theorem matED_apply (l : ℕ) (hl : 4 ≤ l) (i : Fin (DynkinType.D l).rank)
    (r s : Fin (2 * l)) :
    matED l hl i r s =
      if i.1 + 1 < l then
        (if r.1 = i.1 ∧ s.1 = i.1 + 1 then 1 else 0) -
          (if r.1 = 2 * l - 2 - i.1 ∧ s.1 = 2 * l - 1 - i.1 then 1 else 0)
      else
        (if r.1 = l - 2 ∧ s.1 = l then 1 else 0) -
          (if r.1 = l - 1 ∧ s.1 = l + 1 then 1 else 0) := by
  by_cases hi : i.1 + 1 < l
  · rw [matED_eq_of_lt l hl hi]
    simp only [eq_true hi, ↓reduceIte, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, eq_comm]
  · rw [matED_eq_last l hl hi]
    simp only [eq_false hi, ↓reduceIte, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, eq_comm]

private theorem matFD_apply (l : ℕ) (hl : 4 ≤ l) (i : Fin (DynkinType.D l).rank)
    (r s : Fin (2 * l)) :
    matFD l hl i r s =
      if i.1 + 1 < l then
        (if r.1 = i.1 + 1 ∧ s.1 = i.1 then 1 else 0) -
          (if r.1 = 2 * l - 1 - i.1 ∧ s.1 = 2 * l - 2 - i.1 then 1 else 0)
      else
        (if r.1 = l ∧ s.1 = l - 2 then 1 else 0) -
          (if r.1 = l + 1 ∧ s.1 = l - 1 then 1 else 0) := by
  rw [matFD, Matrix.transpose_apply, matED_apply]
  by_cases hi : i.1 + 1 < l <;> simp only [hi, ↓reduceIte, and_comm]

private theorem matED_ne_zero_imp (l : ℕ) (hl : 4 ≤ l) {i : Fin (DynkinType.D l).rank}
    {r s : Fin (2 * l)} (h : matED l hl i r s ≠ 0) :
    (i.1 + 1 < l ∧ ((r.1 = i.1 ∧ s.1 = i.1 + 1) ∨
        (r.1 = 2 * l - 2 - i.1 ∧ s.1 = 2 * l - 1 - i.1))) ∨
      (¬(i.1 + 1 < l) ∧ ((r.1 = l - 2 ∧ s.1 = l) ∨ (r.1 = l - 1 ∧ s.1 = l + 1))) := by
  rw [matED_apply] at h
  by_cases hi : i.1 + 1 < l
  · left; refine ⟨hi, ?_⟩; simp only [eq_true hi, ↓reduceIte] at h
    by_contra hnot; push Not at hnot
    simp [show ¬(r.1 = i.1 ∧ s.1 = i.1 + 1) from fun ⟨a, b⟩ ↦ hnot.1 a b,
      show ¬(r.1 = 2 * l - 2 - i.1 ∧ s.1 = 2 * l - 1 - i.1) from fun ⟨a, b⟩ ↦ hnot.2 a b] at h
  · right; refine ⟨hi, ?_⟩; simp only [eq_false hi, ↓reduceIte] at h
    by_contra hnot; push Not at hnot
    simp [show ¬(r.1 = l - 2 ∧ s.1 = l) from fun ⟨a, b⟩ ↦ hnot.1 a b,
      show ¬(r.1 = l - 1 ∧ s.1 = l + 1) from fun ⟨a, b⟩ ↦ hnot.2 a b] at h

private theorem matFD_ne_zero_imp (l : ℕ) (hl : 4 ≤ l) {i : Fin (DynkinType.D l).rank}
    {r s : Fin (2 * l)} (h : matFD l hl i r s ≠ 0) :
    (i.1 + 1 < l ∧ ((r.1 = i.1 + 1 ∧ s.1 = i.1) ∨
        (r.1 = 2 * l - 1 - i.1 ∧ s.1 = 2 * l - 2 - i.1))) ∨
      (¬(i.1 + 1 < l) ∧ ((r.1 = l ∧ s.1 = l - 2) ∨ (r.1 = l + 1 ∧ s.1 = l - 1))) := by
  rw [matFD, Matrix.transpose_apply] at h
  rcases matED_ne_zero_imp l hl h with ⟨hi, ⟨hr, hs⟩ | ⟨hr, hs⟩⟩ | ⟨hi, ⟨hr, hs⟩ | ⟨hr, hs⟩⟩
  exacts [Or.inl ⟨hi, Or.inl ⟨hs, hr⟩⟩, Or.inl ⟨hi, Or.inr ⟨hs, hr⟩⟩,
    Or.inr ⟨hi, Or.inl ⟨hs, hr⟩⟩, Or.inr ⟨hi, Or.inr ⟨hs, hr⟩⟩]

/-- For `4 ≤ l`, every simple positive root matrix `matED l hl i` is square-zero. -/
theorem matED_sq (l : ℕ) (hl : 4 ≤ l) (i : Fin (DynkinType.D l).rank) : matED l hl i ^ 2 = 0 := by
  have hi_lt : i.1 < l := i.2
  have hne : ∀ {x y : ℕ} (hx : x < 2 * l) (hy : y < 2 * l), x ≠ y →
      (⟨x, hx⟩ : Fin (2 * l)) ≠ ⟨y, hy⟩ := fun _ _ h ↦ Fin.ne_of_val_ne h
  by_cases hi : i.1 + 1 < l
  · rw [sq, matED_eq_of_lt l hl hi]; simp only [sub_mul, mul_sub, matrix_single_mul_single]
    simp [hne _ _ (by omega : i.1 + 1 ≠ i.1), hne _ _ (by omega : i.1 + 1 ≠ 2 * l - 2 - i.1),
      hne _ _ (by omega : 2 * l - 1 - i.1 ≠ i.1),
      hne _ _ (by omega : 2 * l - 1 - i.1 ≠ 2 * l - 2 - i.1)]
  · rw [sq, matED_eq_last l hl hi]; simp only [sub_mul, mul_sub, matrix_single_mul_single]
    simp [hne _ _ (by omega : l ≠ l - 2), hne _ _ (by omega : l ≠ l - 1),
      hne _ _ (by omega : l + 1 ≠ l - 2), hne _ _ (by omega : l + 1 ≠ l - 1)]

/-- For `4 ≤ l`, every simple negative root matrix `matFD l hl i` is square-zero. -/
theorem matFD_sq (l : ℕ) (hl : 4 ≤ l) (i : Fin (DynkinType.D l).rank) : matFD l hl i ^ 2 = 0 := by
  rw [sq, matFD, ← Matrix.transpose_mul, ← sq, matED_sq, Matrix.transpose_zero]

private theorem matED_lie_matFD_same (l : ℕ) (hl : 4 ≤ l) (i : Fin (DynkinType.D l).rank) :
    ⁅matED l hl i, matFD l hl i⁆ = matHD l i := by
  have hi_lt : i.1 < l := i.2
  have hne : ∀ {x y : ℕ} (hx : x < 2 * l) (hy : y < 2 * l), x ≠ y →
      (⟨x, hx⟩ : Fin (2 * l)) ≠ ⟨y, hy⟩ := fun _ _ h ↦ Fin.ne_of_val_ne h
  ext r s
  change (matED l hl i * matFD l hl i - matFD l hl i * matED l hl i) r s = matHD l i r s
  rw [Matrix.sub_apply, matHD, Matrix.diagonal_apply]
  by_cases hi : i.1 + 1 < l
  · rw [matED_eq_of_lt l hl hi, matFD_eq_of_lt l hl hi]
    simp only [sub_mul, mul_sub, matrix_single_mul_single, ↓reduceIte,
      hne _ _ (by omega : i.1 + 1 ≠ 2 * l - 1 - i.1),
      hne _ _ (by omega : 2 * l - 1 - i.1 ≠ i.1 + 1), hne _ _ (by omega : i.1 ≠ 2 * l - 2 - i.1),
      hne _ _ (by omega : 2 * l - 2 - i.1 ≠ i.1), mul_one, sub_zero, zero_sub, sub_neg_eq_add,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.single_apply, wtD, eq_true hi, Int.cast_sub,
      Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, Fin.ext_iff]
    by_cases hrs : r = s
    · subst hrs; simp only [↓reduceIte, and_self, eq_comm]; ring
    · have hrs' : r.1 ≠ s.1 := fun h ↦ hrs (Fin.ext h)
      simp [hrs', show ∀ n : ℕ, ¬(n = r.1 ∧ n = s.1) from fun _ ⟨a, b⟩ ↦ hrs' (a.symm.trans b)]
  · rw [matED_eq_last l hl hi, matFD_eq_last l hl hi]
    simp only [sub_mul, mul_sub, matrix_single_mul_single, ↓reduceIte,
      hne _ _ (by omega : l ≠ l + 1), hne _ _ (by omega : l + 1 ≠ l),
      hne _ _ (by omega : l - 2 ≠ l - 1), hne _ _ (by omega : l - 1 ≠ l - 2), mul_one, sub_zero,
      zero_sub, sub_neg_eq_add, Matrix.sub_apply, Matrix.neg_apply, Matrix.single_apply, wtD,
      eq_false hi, Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
      Fin.ext_iff]
    by_cases hrs : r = s
    · subst hrs; simp only [↓reduceIte, and_self, eq_comm]; ring
    · have hrs' : r.1 ≠ s.1 := fun h ↦ hrs (Fin.ext h)
      simp [hrs', show ∀ n : ℕ, ¬(n = r.1 ∧ n = s.1) from fun _ ⟨a, b⟩ ↦ hrs' (a.symm.trans b)]

private theorem matED_lie_matFD_ne (l : ℕ) (hl : 4 ≤ l) {i j : Fin (DynkinType.D l).rank}
    (hij : i ≠ j) : ⁅matED l hl i, matFD l hl j⁆ = 0 := by
  have hi_lt : i.1 < l := i.2; have hj_lt : j.1 < l := j.2
  have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  have hfne : ∀ {x y : ℕ} (hx : x < 2 * l) (hy : y < 2 * l), x ≠ y →
      (⟨x, hx⟩ : Fin (2 * l)) ≠ ⟨y, hy⟩ := fun _ _ h ↦ Fin.ne_of_val_ne h
  by_cases hpair1 : i.1 = l - 2 ∧ j.1 = l - 1
  · change matED l hl i * matFD l hl j - matFD l hl j * matED l hl i = 0
    rw [matED_eq_of_lt l hl (by omega), matFD_eq_last l hl (by omega),
      show (⟨i.1, by omega⟩ : Fin (2 * l)) = ⟨l - 2, by omega⟩ from Fin.ext (by dsimp; omega),
      show (⟨i.1 + 1, by omega⟩ : Fin (2 * l)) = ⟨l - 1, by omega⟩ from Fin.ext (by dsimp; omega),
      show (⟨2 * l - 2 - i.1, by omega⟩ : Fin (2 * l)) = ⟨l, by omega⟩ from
        Fin.ext (by dsimp; omega),
      show (⟨2 * l - 1 - i.1, by omega⟩ : Fin (2 * l)) = ⟨l + 1, by omega⟩ from
        Fin.ext (by dsimp; omega)]
    simp only [sub_mul, mul_sub, matrix_single_mul_single]
    simp [hfne _ _ (by omega : l - 1 ≠ l), hfne _ _ (by omega : l - 1 ≠ l + 1),
      hfne _ _ (by omega : l + 1 ≠ l), hfne _ _ (by omega : l - 2 ≠ l),
      hfne _ _ (by omega : l - 1 ≠ l - 2)]
  · by_cases hpair2 : i.1 = l - 1 ∧ j.1 = l - 2
    · change matED l hl i * matFD l hl j - matFD l hl j * matED l hl i = 0
      rw [matED_eq_last l hl (by omega), matFD_eq_of_lt l hl (by omega),
        show (⟨j.1, by omega⟩ : Fin (2 * l)) = ⟨l - 2, by omega⟩ from Fin.ext (by dsimp; omega),
        show (⟨j.1 + 1, by omega⟩ : Fin (2 * l)) = ⟨l - 1, by omega⟩ from Fin.ext (by dsimp; omega),
        show (⟨2 * l - 2 - j.1, by omega⟩ : Fin (2 * l)) = ⟨l, by omega⟩ from
          Fin.ext (by dsimp; omega),
        show (⟨2 * l - 1 - j.1, by omega⟩ : Fin (2 * l)) = ⟨l + 1, by omega⟩ from
          Fin.ext (by dsimp; omega)]
      simp only [sub_mul, mul_sub, matrix_single_mul_single]
      simp [hfne _ _ (by omega : l ≠ l - 1), hfne _ _ (by omega : l ≠ l + 1),
        hfne _ _ (by omega : l + 1 ≠ l - 1), hfne _ _ (by omega : l - 2 ≠ l - 1),
        hfne _ _ (by omega : l ≠ l - 2)]
    · ext r s
      change (matED l hl i * matFD l hl j - matFD l hl j * matED l hl i) r s = 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sub_eq_zero]
      have hL : ∀ k : Fin (2 * l), matED l hl i r k * matFD l hl j k s = 0 := fun k ↦ by
        by_contra h
        rcases matED_ne_zero_imp l hl (left_ne_zero_of_mul h) with
          ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;>
          rcases matFD_ne_zero_imp l hl (right_ne_zero_of_mul h) with
            ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega
      have hR : ∀ k : Fin (2 * l), matFD l hl j r k * matED l hl i k s = 0 := fun k ↦ by
        by_contra h
        rcases matFD_ne_zero_imp l hl (left_ne_zero_of_mul h) with
          ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;>
          rcases matED_ne_zero_imp l hl (right_ne_zero_of_mul h) with
            ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega
      rw [Finset.sum_eq_zero fun k _ ↦ hL k, Finset.sum_eq_zero fun k _ ↦ hR k]

private theorem wtD_step_eq_cartanMatrixT_D_of_lt (l : ℕ) (hl : 4 ≤ l)
    (i : Fin (DynkinType.D l).rank) {j : Fin (DynkinType.D l).rank} (hj : j.1 + 1 < l) :
    wtD l ⟨j.1, by omega⟩ i - wtD l ⟨j.1 + 1, by omega⟩ i = (DynkinType.D l).cartanMatrixᵀ i j := by
  have hi_lt : i.1 < l := i.2; have hj_lt : j.1 < l := j.2
  rw [cartanMatrixT_D_apply l hl]
  by_cases hi : i.1 + 1 < l
  · rw [wtD_of_lt_of_lt l hj_lt hi, wtD_of_lt_of_lt l hj hi]; dsimp only; split_ifs <;> omega
  · rw [wtD_of_lt_of_last l hj_lt hi, wtD_of_lt_of_last l hj hi]; dsimp only; split_ifs <;> omega

private theorem wtD_step_eq_cartanMatrixT_D_last (l : ℕ) (hl : 4 ≤ l)
    (i : Fin (DynkinType.D l).rank) {j : Fin (DynkinType.D l).rank} (hj : ¬(j.1 + 1 < l)) :
    wtD l ⟨l - 2, by omega⟩ i - wtD l ⟨l, by omega⟩ i = (DynkinType.D l).cartanMatrixᵀ i j := by
  have hi_lt : i.1 < l := i.2; have hj_lt : j.1 < l := j.2
  have hrev : (⟨l, by omega⟩ : Fin (2 * l)) = revD l ⟨l - 1, by omega⟩ :=
    Fin.ext (by simp only [revD_val]; omega)
  rw [hrev, wtD_revD l hl, sub_neg_eq_add, cartanMatrixT_D_apply l hl]
  by_cases hi : i.1 + 1 < l
  · rw [wtD_of_lt_of_lt l (by dsimp; omega) hi, wtD_of_lt_of_lt l (by dsimp; omega) hi]
    dsimp only; split_ifs <;> omega
  · rw [wtD_of_lt_of_last l (by dsimp; omega) hi, wtD_of_lt_of_last l (by dsimp; omega) hi]
    dsimp only; split_ifs <;> omega

private theorem matHD_lie_matED (l : ℕ) (hl : 4 ≤ l) (i j : Fin (DynkinType.D l).rank) :
    ⁅matHD l i, matED l hl j⁆ = ((DynkinType.D l).cartanMatrixᵀ i j) • matED l hl j := by
  have hj_lt : j.1 < l := j.2
  have hjl : j.1 < 2 * l := by omega
  have hjl1 : j.1 + 1 < 2 * l := by omega
  have hl2 : l - 2 < 2 * l := by omega
  have hl0 : l < 2 * l := by omega
  ext r s
  change (matHD l i * matED l hl j - matED l hl j * matHD l i) r s =
    (((DynkinType.D l).cartanMatrixᵀ i j) • matED l hl j) r s
  rw [Matrix.sub_apply, matHD, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    zsmul_eq_mul]
  by_cases h0 : matED l hl j r s = 0
  · simp [h0]
  · have hwt : wtD l r i - wtD l s i = (DynkinType.D l).cartanMatrixᵀ i j := by
      rcases matED_ne_zero_imp l hl h0 with ⟨hj, ⟨hr, hs⟩ | ⟨hr, hs⟩⟩ | ⟨hj, ⟨hr, hs⟩ | ⟨hr, hs⟩⟩
      · rw [show r = ⟨j.1, hjl⟩ from Fin.ext hr, show s = ⟨j.1 + 1, hjl1⟩ from Fin.ext hs]
        exact wtD_step_eq_cartanMatrixT_D_of_lt l hl i hj
      · rw [show r = revD l ⟨j.1 + 1, hjl1⟩ from Fin.ext (by simp [revD_val]; omega),
          show s = revD l ⟨j.1, hjl⟩ from Fin.ext (by simp [revD_val]; omega),
          wtD_revD l hl, wtD_revD l hl]
        linarith [wtD_step_eq_cartanMatrixT_D_of_lt l hl i hj]
      · rw [show r = ⟨l - 2, hl2⟩ from Fin.ext hr, show s = ⟨l, hl0⟩ from Fin.ext hs]
        exact wtD_step_eq_cartanMatrixT_D_last l hl i hj
      · rw [show r = revD l ⟨l, hl0⟩ from Fin.ext (by simp [revD_val]; omega),
          show s = revD l ⟨l - 2, hl2⟩ from Fin.ext (by simp [revD_val]; omega),
          wtD_revD l hl, wtD_revD l hl]
        linarith [wtD_step_eq_cartanMatrixT_D_last l hl i hj]
    have hwtQ : (wtD l r i : ℚ) - (wtD l s i : ℚ) = ((DynkinType.D l).cartanMatrixᵀ i j : ℚ) := by
      exact_mod_cast hwt
    rw [mul_comm (matED l hl j r s), ← sub_mul, hwtQ]

private theorem serre_E_D (l : ℕ) (hl : 4 ≤ l) (i j : Fin (DynkinType.D l).rank) :
    ((LieAlgebra.ad ℚ (Matrix (Fin (2 * l)) (Fin (2 * l)) ℚ) (matED l hl i)) ^
        (-(DynkinType.D l).cartanMatrixᵀ i j).toNat)
      ⁅matED l hl i, matED l hl j⁆ = 0 := by
  by_cases hij : i = j
  · subst hij; simp
  have hi_lt : i.1 < l := i.2; have hj_lt : j.1 < l := j.2
  have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  have hsq := matED_sq l hl i
  rw [cartanMatrixT_D_apply l hl]; simp only [eq_false hne, ↓reduceIte]
  by_cases hadj : (i.1 + 1 = j.1 ∧ j.1 + 2 < l) ∨ (j.1 + 1 = i.1 ∧ i.1 + 2 < l) ∨
      (i.1 + 3 = l ∧ (j.1 + 2 = l ∨ j.1 + 1 = l)) ∨
      (j.1 + 3 = l ∧ (i.1 + 2 = l ∨ i.1 + 1 = l))
  · simp only [eq_true hadj, ↓reduceIte]
    change ⁅matED l hl i, ⁅matED l hl i, matED l hl j⁆⁆ = 0
    have had2 : ⁅matED l hl i, ⁅matED l hl i, matED l hl j⁆⁆ =
        -(2 : ℚ) • (matED l hl i * matED l hl j * matED l hl i) := by
      change matED l hl i * (matED l hl i * matED l hl j - matED l hl j * matED l hl i) -
          (matED l hl i * matED l hl j - matED l hl j * matED l hl i) * matED l hl i = _
      have h2 : matED l hl i * matED l hl i = 0 := by rw [← sq, hsq]
      rw [mul_sub, sub_mul, ← Matrix.mul_assoc, h2, Matrix.zero_mul,
        Matrix.mul_assoc (matED l hl j), h2, Matrix.mul_zero, zero_sub, sub_zero, neg_smul,
        two_smul, ← Matrix.mul_assoc]; abel
    rw [had2]
    have hmid : matED l hl i * matED l hl j * matED l hl i = 0 := by
      ext r s; simp only [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_eq_zero fun p _ ↦ ?_; by_contra h
      have h' := left_ne_zero_of_mul h
      rcases matED_ne_zero_imp l hl (left_ne_zero_of_mul h') with
        ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;>
        rcases matED_ne_zero_imp l hl (right_ne_zero_of_mul h') with
          ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;>
          rcases matED_ne_zero_imp l hl (right_ne_zero_of_mul h) with
            ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega
    rw [hmid, smul_zero]
  · simp only [eq_false hadj, ↓reduceIte]
    change ⁅matED l hl i, matED l hl j⁆ = 0
    by_cases hpair : (i.1 = l - 2 ∧ j.1 = l - 1) ∨ (i.1 = l - 1 ∧ j.1 = l - 2)
    · have hcomm_fork : ∀ a b : Fin (DynkinType.D l).rank, a.1 = l - 2 → b.1 = l - 1 →
          matED l hl a * matED l hl b = matED l hl b * matED l hl a := fun a b ha hb ↦ by
        rw [matED_eq_of_lt l hl (by omega), matED_eq_last l hl (by omega),
          show (⟨a.1, by omega⟩ : Fin (2 * l)) = ⟨l - 2, by omega⟩ from Fin.ext (by dsimp; omega),
          show (⟨a.1 + 1, by omega⟩ : Fin (2 * l)) = ⟨l - 1, by omega⟩ from
            Fin.ext (by dsimp; omega),
          show (⟨2 * l - 2 - a.1, by omega⟩ : Fin (2 * l)) = ⟨l, by omega⟩ from
            Fin.ext (by dsimp; omega),
          show (⟨2 * l - 1 - a.1, by omega⟩ : Fin (2 * l)) = ⟨l + 1, by omega⟩ from
            Fin.ext (by dsimp; omega)]
        simp only [sub_mul, mul_sub, matrix_single_mul_single]
        have hne : ∀ {x y : ℕ} (hx : x < 2 * l) (hy : y < 2 * l), x ≠ y →
            (⟨x, hx⟩ : Fin (2 * l)) ≠ ⟨y, hy⟩ := fun _ _ h ↦ Fin.ne_of_val_ne h
        simp [hne _ _ (by omega : l - 1 ≠ l - 2), hne _ _ (by omega : l + 1 ≠ l - 2),
          hne _ _ (by omega : l + 1 ≠ l - 1), hne _ _ (by omega : l ≠ l - 2),
          hne _ _ (by omega : l + 1 ≠ l)]
      change matED l hl i * matED l hl j - matED l hl j * matED l hl i = 0
      rcases hpair with ⟨hi2, hj1⟩ | ⟨hi1, hj2⟩
      · rw [hcomm_fork i j hi2 hj1, sub_self]
      · rw [hcomm_fork j i hj2 hi1, sub_self]
    · ext r s
      change (matED l hl i * matED l hl j - matED l hl j * matED l hl i) r s = 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sub_eq_zero]
      have hcomm : ∀ a b : Fin (DynkinType.D l).rank, a.1 ≠ b.1 →
          ¬(a.1 + 1 = b.1 ∧ b.1 + 2 < l) → ¬(b.1 + 1 = a.1 ∧ a.1 + 2 < l) →
          ¬(a.1 + 3 = l ∧ (b.1 + 2 = l ∨ b.1 + 1 = l)) →
          ¬(b.1 + 3 = l ∧ (a.1 + 2 = l ∨ a.1 + 1 = l)) →
          ¬(a.1 = l - 2 ∧ b.1 = l - 1) → ¬(a.1 = l - 1 ∧ b.1 = l - 2) →
          ∀ k : Fin (2 * l), matED l hl a r k * matED l hl b k s = 0 := by
        intro a b hab h1 h2 h3 h4 hp1 hp2 k
        have ha_lt : a.1 < l := a.2; have hb_lt : b.1 < l := b.2; by_contra h
        rcases matED_ne_zero_imp l hl (left_ne_zero_of_mul h) with
          ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;>
          rcases matED_ne_zero_imp l hl (right_ne_zero_of_mul h) with
            ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega
      rw [Finset.sum_eq_zero fun k _ ↦ hcomm i j hne (fun h ↦ hadj (Or.inl h))
          (fun h ↦ hadj (Or.inr (Or.inl h))) (fun h ↦ hadj (Or.inr (Or.inr (Or.inl h))))
          (fun h ↦ hadj (Or.inr (Or.inr (Or.inr h)))) (fun h ↦ hpair (Or.inl h))
          (fun h ↦ hpair (Or.inr h)) k,
        Finset.sum_eq_zero fun k _ ↦ hcomm j i hne.symm (fun h ↦ hadj (Or.inr (Or.inl h)))
          (fun h ↦ hadj (Or.inl h)) (fun h ↦ hadj (Or.inr (Or.inr (Or.inr h))))
          (fun h ↦ hadj (Or.inr (Or.inr (Or.inl h)))) (fun ⟨a, b⟩ ↦ hpair (Or.inr ⟨b, a⟩))
          (fun ⟨a, b⟩ ↦ hpair (Or.inl ⟨b, a⟩)) k]

/-- For `4 ≤ l`, `(matHD l, matED l hl, matFD l hl)` is a rational Serre system for
`(DynkinType.D l).cartanMatrixᵀ`. -/
theorem isSerreSystem_D (l : ℕ) (hl : 4 ≤ l) :
    TauCeti.IsSerreSystem ℚ (DynkinType.D l).cartanMatrixᵀ
      (matHD l) (matED l hl) (matFD l hl) :=
  isSerreSystem_of_diagConjTranspose (fun _ ↦ (1 : ℚ)) (fun _ ↦ one_ne_zero)
    (fun i ↦ ⟨fun a ↦ (wtD l a i : ℚ), rfl⟩) (fun i ↦ by simp [matFD])
    (matED_lie_matFD_same l hl) (fun i j hij ↦ matED_lie_matFD_ne l hl hij)
    (matHD_lie_matED l hl) (serre_E_D l hl)

/-- For `4 ≤ l`, the simple coroot diagonal matrices `matHD l` are linearly independent
over `ℚ`. -/
theorem linearIndependent_matHD (l : ℕ) (hl : 4 ≤ l) : LinearIndependent ℚ (matHD l) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hval : ∀ a : Fin (2 * l), ∑ i : Fin (DynkinType.D l).rank, g i * (wtD l a i : ℚ) = 0 :=
    fun a ↦ by
      simpa only [Matrix.sum_apply, Matrix.smul_apply, matHD, Matrix.diagonal_apply, ↓reduceIte,
        smul_eq_mul, Matrix.zero_apply] using congrFun (congrFun hg a) a
  have hind : ∀ k : ℕ, (hk : k + 2 < l) → g ⟨k, by change k < l; omega⟩ = 0 := by
    intro k; induction k with
    | zero =>
      intro hk; have h0 := hval ⟨0, by omega⟩
      rw [Finset.sum_eq_single (⟨0, by change 0 < l; omega⟩ : Fin (DynkinType.D l).rank)] at h0
      · have hwt : wtD l ⟨0, by omega⟩ ⟨0, by change 0 < l; omega⟩ = 1 := by
          rw [wtD_of_lt_of_lt l (by dsimp; omega) (by dsimp; omega)]; simp
        rw [hwt, Int.cast_one, mul_one] at h0; exact h0
      · intro i _ hi
        have hi_lt : i.1 < l := i.2; have hne : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        have hwt : wtD l ⟨0, by omega⟩ i = 0 := by
          by_cases h1 : i.1 + 1 < l
          · rw [wtD_of_lt_of_lt l (by dsimp; omega) h1]; simp [hne.symm]
          · rw [wtD_of_lt_of_last l (by dsimp; omega) h1]
            simp [show 0 ≠ l - 2 by omega, show 0 ≠ l - 1 by omega]
        rw [hwt, Int.cast_zero, mul_zero]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    | succ k ih =>
      intro hk; have hstep := hval ⟨k + 1, by omega⟩
      have hterm : ∀ i : Fin (DynkinType.D l).rank, i ≠ ⟨k + 1, by change k + 1 < l; omega⟩ →
          g i * (wtD l ⟨k + 1, by omega⟩ i : ℚ) = 0 := fun i hi ↦ by
        have hi_lt : i.1 < l := i.2
        by_cases hik : i.1 = k
        · rw [show i = ⟨k, by change k < l; omega⟩ from Fin.ext hik, ih (by omega), zero_mul]
        · have hne : i.1 ≠ k + 1 := fun h ↦ hi (Fin.ext h)
          have hwt : wtD l ⟨k + 1, by omega⟩ i = 0 := by
            by_cases h1 : i.1 + 1 < l
            · rw [wtD_of_lt_of_lt l (by dsimp; omega) h1]; simp [hne.symm, Ne.symm hik]
            · rw [wtD_of_lt_of_last l (by dsimp; omega) h1]
              simp [show k + 1 ≠ l - 2 by omega, show k + 1 ≠ l - 1 by omega]
          rw [hwt, Int.cast_zero, mul_zero]
      rw [Finset.sum_eq_single (⟨k + 1, by change k + 1 < l; omega⟩ : Fin (DynkinType.D l).rank)
        (fun i _ hi ↦ hterm i hi) (fun h ↦ (h (Finset.mem_univ _)).elim)] at hstep
      have hwt : wtD l ⟨k + 1, by omega⟩ ⟨k + 1, by change k + 1 < l; omega⟩ = 1 := by
        rw [wtD_of_lt_of_lt l (by dsimp; omega) (by dsimp; omega)]; simp
      rw [hwt, Int.cast_one, mul_one] at hstep; exact hstep
  let i1 : Fin (DynkinType.D l).rank := ⟨l - 2, by change l - 2 < l; omega⟩
  let i2 : Fin (DynkinType.D l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
  have h12 : i1 ≠ i2 := Fin.ne_of_val_ne (by dsimp [i1, i2]; omega)
  have hrest : ∀ (a : Fin (2 * l)) (i : Fin (DynkinType.D l).rank), i ∉ ({i1, i2} : Finset _) →
      g i * (wtD l a i : ℚ) = 0 := fun a i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hi_lt : i.1 < l := i.2
    have hne1 : i.1 ≠ l - 2 := fun h0 ↦ hi.1 (Fin.ext h0)
    have hne2 : i.1 ≠ l - 1 := fun h0 ↦ hi.2 (Fin.ext h0)
    rw [show i = ⟨i.1, by change i.1 < l; omega⟩ from rfl, hind i.1 (by omega), zero_mul]
  have heq1 : g i1 + g i2 = 0 := by
    have h := hval ⟨l - 2, by omega⟩
    rw [← Finset.sum_subset (Finset.subset_univ ({i1, i2} : Finset _))
      (fun i _ hi ↦ hrest _ i hi), Finset.sum_pair h12] at h
    have hw1 : wtD l ⟨l - 2, by omega⟩ i1 = 1 := by
      rw [wtD_of_lt_of_lt l (by dsimp; omega) (by dsimp [i1]; omega)]; simp [i1]
    have hw2 : wtD l ⟨l - 2, by omega⟩ i2 = 1 := by
      rw [wtD_of_lt_of_last l (by dsimp; omega) (by dsimp [i2]; omega)]
      simp [show l - 2 ≠ l - 1 by omega]
    rw [hw1, hw2, Int.cast_one, mul_one, mul_one] at h; exact h
  have heq2 : -g i1 + g i2 = 0 := by
    have h := hval ⟨l - 1, by omega⟩
    rw [← Finset.sum_subset (Finset.subset_univ ({i1, i2} : Finset _))
      (fun i _ hi ↦ hrest _ i hi), Finset.sum_pair h12] at h
    have hw1 : wtD l ⟨l - 1, by omega⟩ i1 = -1 := by
      rw [wtD_of_lt_of_lt l (by dsimp; omega) (by dsimp [i1]; omega)]
      simp [i1, show l - 1 = l - 2 + 1 by omega]
    have hw2 : wtD l ⟨l - 1, by omega⟩ i2 = 1 := by
      rw [wtD_of_lt_of_last l (by dsimp; omega) (by dsimp [i2]; omega)]
      simp [show l - 1 ≠ l - 2 by omega]
    rw [hw1, hw2, Int.cast_neg, Int.cast_one] at h; linarith
  intro i; have hi_lt : i.1 < l := i.2
  by_cases h1 : i.1 + 2 < l
  · exact hind i.1 h1
  · by_cases h2 : i.1 = l - 2
    · rw [show i = i1 from Fin.ext h2]; linarith
    · rw [show i = i2 from Fin.ext (by dsimp [i2]; omega)]; linarith

/-- For `4 ≤ l`, a `ℤ`-basis of the weight lattice spanned by `wtD l`. -/
noncomputable def wBasisD (l : ℕ) (hl : 4 ≤ l) :
    Module.Basis (Fin (DynkinType.D l).rank) ℤ (Submodule.span ℤ (Set.range (wtD l))) :=
  weightLatticeBasisOfSubfamily (wtD l)
    (fun i : Fin (DynkinType.D l).rank ↦ ⟨i.1, by have := i.2; change i.1 < l at this; omega⟩)
    (by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hval : ∀ j : Fin (DynkinType.D l).rank, ∑ i : Fin (DynkinType.D l).rank,
            g i * wtD l ⟨i.1, by have := i.2; change i.1 < l at this; omega⟩ j = 0 := fun j ↦ by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hg j
      let i1 : Fin (DynkinType.D l).rank := ⟨l - 2, by change l - 2 < l; omega⟩
      let i2 : Fin (DynkinType.D l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
      have h12 : i1 ≠ i2 := Fin.ne_of_val_ne (by dsimp [i1, i2]; omega)
      have heq1 : g i1 + g i2 = 0 := by
        have h := hval i2
        rw [← Finset.sum_subset (Finset.subset_univ ({i1, i2} : Finset _)),
          Finset.sum_pair h12] at h
        · have hw1 : wtD l ⟨i1.1, by dsimp [i1]; omega⟩ i2 = 1 := by
            rw [wtD_of_lt_of_last l (by dsimp [i1]; omega) (by dsimp [i2]; omega)]
            simp [i1, show l - 2 ≠ l - 1 by omega]
          have hw2 : wtD l ⟨i2.1, by dsimp [i2]; omega⟩ i2 = 1 := by
            rw [wtD_of_lt_of_last l (by dsimp [i2]; omega) (by dsimp [i2]; omega)]
            simp [i2, show l - 1 ≠ l - 2 by omega]
          rw [hw1, hw2, mul_one, mul_one] at h; exact h
        · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          have hi_lt : i.1 < l := i.2
          have hwt : wtD l ⟨i.1, by omega⟩ i2 = 0 := by
            rw [wtD_of_lt_of_last l hi_lt (by dsimp [i2]; omega)]
            simp [show i.1 ≠ l - 2 from fun h0 ↦ hi.1 (Fin.ext h0),
              show i.1 ≠ l - 1 from fun h0 ↦ hi.2 (Fin.ext h0)]
          rw [hwt, mul_zero]
      have heq2 : g i1 - g i2 = 0 := by
        have h := hval i1
        rw [← Finset.sum_subset (Finset.subset_univ ({i1, i2} : Finset _)),
          Finset.sum_pair h12] at h
        · have hw1 : wtD l ⟨i1.1, by dsimp [i1]; omega⟩ i1 = 1 := by
            rw [wtD_of_lt_of_lt l (by dsimp [i1]; omega) (by dsimp [i1]; omega)]; simp [i1]
          have hw2 : wtD l ⟨i2.1, by dsimp [i2]; omega⟩ i1 = -1 := by
            rw [wtD_of_lt_of_lt l (by dsimp [i2]; omega) (by dsimp [i1]; omega)]
            simp [i1, i2, show l - 1 = l - 2 + 1 by omega]
          rw [hw1, hw2] at h; linarith
        · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          have hi_lt : i.1 < l := i.2
          have hne1 : i.1 ≠ l - 2 := fun h0 ↦ hi.1 (Fin.ext h0)
          have hne2 : i.1 ≠ l - 1 := fun h0 ↦ hi.2 (Fin.ext h0)
          have hwt : wtD l ⟨i.1, by omega⟩ i1 = 0 := by
            rw [wtD_of_lt_of_lt l hi_lt (by dsimp [i1]; omega)]
            simp [i1, hne1, show i.1 ≠ l - 2 + 1 by omega]
          rw [hwt, mul_zero]
      have hg1 : g i1 = 0 := by omega
      have hg2 : g i2 = 0 := by omega
      have hind : ∀ d : ℕ, d < l → g ⟨l - 1 - d, by change l - 1 - d < l; omega⟩ = 0 := by
        intro d; induction d with
        | zero => exact fun _ ↦ hg2
        | succ d ih =>
          intro hd; by_cases hd0 : d = 0
          · subst hd0
            rw [show (⟨l - 1 - 1, by change l - 1 - 1 < l; omega⟩ : Fin (DynkinType.D l).rank) =
                i1 from Fin.ext (by dsimp [i1]; omega)]; exact hg1
          · let j : Fin (DynkinType.D l).rank :=
              ⟨l - 1 - (d + 1), by change l - 1 - (d + 1) < l; omega⟩
            have hj_lt : j.1 + 1 < l := by dsimp [j]; omega
            have hstep := hval j
            have hterm : ∀ i : Fin (DynkinType.D l).rank, i ≠ j →
                g i * wtD l ⟨i.1, by have := i.2; change i.1 < l at this; omega⟩ j = 0 :=
              fun i hi ↦ by
                have hi_lt : i.1 < l := i.2; have hne : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h)
                by_cases h1 : i.1 = l - 1 - d
                · rw [show i = ⟨l - 1 - d, by change l - 1 - d < l; omega⟩ from Fin.ext h1,
                    ih (by omega), zero_mul]
                · have hwt : wtD l ⟨i.1, by omega⟩ j = 0 := by
                    rw [wtD_of_lt_of_lt l hi_lt hj_lt]
                    simp [hne, show i.1 ≠ j.1 + 1 by dsimp [j]; omega]
                  rw [hwt, mul_zero]
            rw [Finset.sum_eq_single j (fun i _ hi ↦ hterm i hi)
              (fun h ↦ (h (Finset.mem_univ _)).elim)] at hstep
            have hwt : wtD l ⟨j.1, by omega⟩ j = 1 := by
              rw [wtD_of_lt_of_lt l (by dsimp [j]; omega) hj_lt]; simp
            rw [hwt, mul_one] at hstep; exact hstep
      intro i; have hi_lt : i.1 < l := i.2
      have h := hind (l - 1 - i.1) (by omega)
      simpa only [show (⟨l - 1 - (l - 1 - i.1), by change l - 1 - (l - 1 - i.1) < l; omega⟩ :
        Fin (DynkinType.D l).rank) = i from Fin.ext (by dsimp; omega)] using h)
    (fun a ↦ by
      by_cases ha : a.1 < l
      · exact Submodule.subset_span ⟨⟨a.1, ha⟩, rfl⟩
      · have hrev_lt : (revD l a).1 < l := by simp only [revD_val]; omega
        rw [show wtD l a = -wtD l (revD l a) from by
          ext i; simp only [Pi.neg_apply, wtD_revD l hl, neg_neg]]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨(revD l a).1, hrev_lt⟩, rfl⟩))

private theorem exists_int_subD {x y : ℚ} (hx : ∃ a : ℤ, (a : ℚ) = x)
    (hy : ∃ b : ℤ, (b : ℚ) = y) : ∃ z : ℤ, (z : ℚ) = x - y := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩; exact ⟨a - b, by push_cast; rfl⟩

private theorem exists_int_iteD {p : Prop} [Decidable p] {x y : ℚ}
    (hx : ∃ a : ℤ, (a : ℚ) = x) (hy : ∃ b : ℤ, (b : ℚ) = y) :
    ∃ z : ℤ, (z : ℚ) = if p then x else y := by by_cases h : p <;> simp [h, hx, hy]

/-- The concrete standard Chevalley datum of type `D_l` for valid `l`
(`(DynkinType.D l).Valid`, i.e. `4 ≤ l`; `dim = 2 * l`, Lie algebra `so_{2l}`). -/
@[expose] noncomputable def classicalDatumD (l : ℕ) (hl : (DynkinType.D l).Valid) :
    ChevalleyDatum (.D l) hl :=
  mkMatrixChevalleyDatum (ht := hl) (matHD l) (matED l (DynkinType.valid_D.mp hl))
    (matFD l (DynkinType.valid_D.mp hl)) (isSerreSystem_D l (DynkinType.valid_D.mp hl))
    (wtD l) (fun _ ↦ rfl) (linearIndependent_matHD l (DynkinType.valid_D.mp hl)) 2
    (matED_sq l (DynkinType.valid_D.mp hl)) (matFD_sq l (DynkinType.valid_D.mp hl))
    (fun _ ↦ dividedPower_mem_int_of_sq_zero fun _ _ ↦ by
      let h01 {p : Prop} [Decidable p] : ∃ z : ℤ, (z : ℚ) = if p then 1 else 0 :=
        exists_int_iteD ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
      rw [matED_apply]; exact exists_int_iteD (exists_int_subD h01 h01) (exists_int_subD h01 h01))
    (fun _ ↦ dividedPower_mem_int_of_sq_zero fun _ _ ↦ by
      let h01 {p : Prop} [Decidable p] : ∃ z : ℤ, (z : ℚ) = if p then 1 else 0 :=
        exists_int_iteD ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
      rw [matFD_apply]; exact exists_int_iteD (exists_int_subD h01 h01) (exists_int_subD h01 h01))
    (wBasisD l (DynkinType.valid_D.mp hl))

/-- Underlying `(2l) × (2l)` matrix over a field `K` of a `K`-point of `classicalDatumD l hl`
(`(DynkinType.D l).Valid`, i.e. `4 ≤ l`). -/
abbrev toMatD {l : ℕ} {hl : (DynkinType.D l).Valid} {K : Type u} [Field K]
    (g : (classicalDatumD l hl).points K) : Matrix (Fin (2 * l)) (Fin (2 * l)) K := g.1.1

/-- For valid `l` (`(DynkinType.D l).Valid`, i.e. `4 ≤ l`), the standard matrix representation of
`classicalDatumD l hl` has dimension `2 * l`. -/
@[simp] theorem classicalDatumD_dim (l : ℕ) (hl : (DynkinType.D l).Valid) :
    (classicalDatumD l hl).dim = 2 * l := rfl

/-- For valid `l` (`(DynkinType.D l).Valid`, i.e. `4 ≤ l`), the weight table of
`classicalDatumD l hl` is `wtD l`. -/
@[simp] theorem classicalDatumD_weight (l : ℕ) (hl : (DynkinType.D l).Valid) :
    (classicalDatumD l hl).weight = wtD l := rfl

private theorem matrixRepRat_classicalDatumD (l : ℕ) (hl : (DynkinType.D l).Valid)
    (x : (DynkinType.D l).lieAlgebra hl) :
    (classicalDatumD l hl).matrixRepRat x =
      matrixSerreLieHom (ht := hl) (isSerreSystem_D l (DynkinType.valid_D.mp hl)) x :=
  matrixRepRat_mkMatrixChevalleyDatum (ht := hl) _ _ _ _ _ _ _ _ _ _ _ _ _ x

/-- For valid `l` (`(DynkinType.D l).Valid`, i.e. `4 ≤ l`) and a field `K` of characteristic zero
(`[CharZero K]`), matrix image of `e i` when `i.1 + 1 < l`. -/
theorem matrixRep_classicalDatumD_e_of_lt (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.D l).rank} (hi : i.1 + 1 < l) :
    (classicalDatumD l hl).matrixRep K (1 ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis hl).e i) =
      Matrix.single (⟨i.1, by omega⟩ : Fin (2 * l)) (⟨i.1 + 1, by omega⟩ : Fin (2 * l)) (1 : K) -
        Matrix.single (⟨2 * l - 2 - i.1, by omega⟩ : Fin (2 * l))
          (⟨2 * l - 1 - i.1, by omega⟩ : Fin (2 * l)) (1 : K) := by
  rw [ChevalleyDatum.matrixRep_tmul, one_smul, matrixRepRat_classicalDatumD, matrixSerreLieHom_e]
  refine Matrix.ext fun (r s : Fin (2 * l)) ↦ ?_
  change (matED l (DynkinType.valid_D.mp hl) i).map (algebraMap ℚ K) r s = _
  rw [Matrix.map_apply, matED_apply]
  simp only [eq_true hi, ↓reduceIte, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, eq_comm,
    map_sub]; congr 1 <;> split_ifs <;> simp

/-- For valid `l` (`(DynkinType.D l).Valid`, i.e. `4 ≤ l`) and a field `K` of characteristic zero
(`[CharZero K]`), matrix image of `e i` when `¬(i.1 + 1 < l)`. -/
theorem matrixRep_classicalDatumD_e_last (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.D l).rank} (hi : ¬(i.1 + 1 < l)) :
    (classicalDatumD l hl).matrixRep K (1 ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis hl).e i) =
      Matrix.single (⟨l - 2, by have := DynkinType.valid_D.mp hl; omega⟩ : Fin (2 * l))
        (⟨l, by have := DynkinType.valid_D.mp hl; omega⟩ : Fin (2 * l)) (1 : K) -
        Matrix.single (⟨l - 1, by have := DynkinType.valid_D.mp hl; omega⟩ : Fin (2 * l))
          (⟨l + 1, by have := DynkinType.valid_D.mp hl; omega⟩ : Fin (2 * l)) (1 : K) := by
  rw [ChevalleyDatum.matrixRep_tmul, one_smul, matrixRepRat_classicalDatumD, matrixSerreLieHom_e]
  refine Matrix.ext fun (r s : Fin (2 * l)) ↦ ?_
  change (matED l (DynkinType.valid_D.mp hl) i).map (algebraMap ℚ K) r s = _
  rw [Matrix.map_apply, matED_apply]
  simp only [eq_false hi, ↓reduceIte, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, eq_comm,
    map_sub]; congr 1 <;> split_ifs <;> simp

/-- For valid `l` (`(DynkinType.D l).Valid`, i.e. `4 ≤ l`) and a field `K` of characteristic zero
(`[CharZero K]`), matrix image of `f i` when `i.1 + 1 < l`. -/
theorem matrixRep_classicalDatumD_f_of_lt (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.D l).rank} (hi : i.1 + 1 < l) :
    (classicalDatumD l hl).matrixRep K (1 ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis hl).f i) =
      Matrix.single (⟨i.1 + 1, by omega⟩ : Fin (2 * l)) (⟨i.1, by omega⟩ : Fin (2 * l)) (1 : K) -
        Matrix.single (⟨2 * l - 1 - i.1, by omega⟩ : Fin (2 * l))
          (⟨2 * l - 2 - i.1, by omega⟩ : Fin (2 * l)) (1 : K) := by
  rw [ChevalleyDatum.matrixRep_tmul, one_smul, matrixRepRat_classicalDatumD, matrixSerreLieHom_f]
  refine Matrix.ext fun (r s : Fin (2 * l)) ↦ ?_
  change (matFD l (DynkinType.valid_D.mp hl) i).map (algebraMap ℚ K) r s = _
  rw [Matrix.map_apply, matFD_apply]
  simp only [eq_true hi, ↓reduceIte, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, eq_comm,
    map_sub]; congr 1 <;> split_ifs <;> simp

/-- For valid `l` (`(DynkinType.D l).Valid`, i.e. `4 ≤ l`) and a field `K` of characteristic zero
(`[CharZero K]`), matrix image of `f i` when `¬(i.1 + 1 < l)`. -/
theorem matrixRep_classicalDatumD_f_last (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] {i : Fin (DynkinType.D l).rank} (hi : ¬(i.1 + 1 < l)) :
    (classicalDatumD l hl).matrixRep K (1 ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis hl).f i) =
      Matrix.single (⟨l, by have := DynkinType.valid_D.mp hl; omega⟩ : Fin (2 * l))
        (⟨l - 2, by have := DynkinType.valid_D.mp hl; omega⟩ : Fin (2 * l)) (1 : K) -
        Matrix.single (⟨l + 1, by have := DynkinType.valid_D.mp hl; omega⟩ : Fin (2 * l))
          (⟨l - 1, by have := DynkinType.valid_D.mp hl; omega⟩ : Fin (2 * l)) (1 : K) := by
  rw [ChevalleyDatum.matrixRep_tmul, one_smul, matrixRepRat_classicalDatumD, matrixSerreLieHom_f]
  refine Matrix.ext fun (r s : Fin (2 * l)) ↦ ?_
  change (matFD l (DynkinType.valid_D.mp hl) i).map (algebraMap ℚ K) r s = _
  rw [Matrix.map_apply, matFD_apply]
  simp only [eq_false hi, ↓reduceIte, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff, eq_comm,
    map_sub]; congr 1 <;> split_ifs <;> simp

/-! ### Orthogonal Lie subalgebra `soDSubalgebra`, Lie image, trace form, and bilinear invariance -/

/-- Orthogonal Lie subalgebra `so_{2l}(K)` over a field `K`, skew-adjoint for `omegaD l K`. -/
def soDSubalgebra (l : ℕ) (K : Type u) [Field K] :
    LieSubalgebra K (Matrix (Fin (2 * l)) (Fin (2 * l)) K) where
  carrier := { M | Mᵀ * omegaD l K + omegaD l K * M = 0 }
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy ↦ by
    change (x + y)ᵀ * omegaD l K + omegaD l K * (x + y) = 0
    rw [Matrix.transpose_add, add_mul, mul_add]
    calc xᵀ * omegaD l K + yᵀ * omegaD l K + (omegaD l K * x + omegaD l K * y)
        = (xᵀ * omegaD l K + omegaD l K * x) + (yᵀ * omegaD l K + omegaD l K * y) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  smul_mem' := fun c {x} hx ↦ by
    change (c • x)ᵀ * omegaD l K + omegaD l K * (c • x) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
  lie_mem' := fun {x y} hx hy ↦ by
    change (x * y - y * x)ᵀ * omegaD l K + omegaD l K * (x * y - y * x) = 0
    have hx' : xᵀ * omegaD l K = -(omegaD l K * x) := eq_neg_of_add_eq_zero_left hx
    have hy' : yᵀ * omegaD l K = -(omegaD l K * y) := eq_neg_of_add_eq_zero_left hy
    have h1 : yᵀ * (xᵀ * omegaD l K) = omegaD l K * (y * x) := by
      rw [hx', Matrix.mul_neg, ← Matrix.mul_assoc, hy', Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    have h2 : xᵀ * (yᵀ * omegaD l K) = omegaD l K * (x * y) := by
      rw [hy', Matrix.mul_neg, ← Matrix.mul_assoc, hx', Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, sub_mul, mul_sub, Matrix.mul_assoc,
      h1, h2]; abel

/-- Entrywise characterization of membership in `soDSubalgebra l K` over any field `K`. -/
theorem mem_soDSubalgebra_iff (l : ℕ) (K : Type u) [Field K]
    (M : Matrix (Fin (2 * l)) (Fin (2 * l)) K) :
    M ∈ soDSubalgebra l K ↔
      ∀ r s : Fin (2 * l), M r s + M (revD l s) (revD l r) = 0 := by
  have hmul : ∀ r s : Fin (2 * l),
      (Mᵀ * omegaD l K + omegaD l K * M) (revD l r) s = M (revD l s) (revD l r) + M r s := by
    intro r s
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single (revD l s), Finset.sum_eq_single r]
    · rw [Matrix.transpose_apply, omegaD_apply, omegaD_apply]
      simp only [↓reduceIte, mul_one, one_mul]
    · intro k _ hk; rw [omegaD_apply]
      simp [show revD l r ≠ revD l k from fun h ↦ hk (revD_injective l h).symm]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · intro k _ hk; rw [omegaD_apply]; simp [hk]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  constructor
  · intro hM r s
    have h0 := congrFun (congrFun hM (revD l r)) s
    rw [hmul, Matrix.zero_apply] at h0; rw [add_comm]; exact h0
  · intro hM; ext r s
    have h0 := hmul (revD l r) s; rw [revD_revD] at h0
    rw [h0, Matrix.zero_apply, add_comm]; simpa only [revD_revD] using hM (revD l r) s

private theorem card_lt_sum_two_mul_sub_one (l : ℕ) :
    (Finset.univ.filter fun p : Fin (2 * l) × Fin (2 * l) ↦
      p.1.1 + p.2.1 < 2 * l - 1).card = l * (2 * l - 1) := by
  have hpart : (Finset.univ.filter fun p : Fin (2 * l) × Fin (2 * l) ↦
      p.1.1 + p.2.1 < 2 * l - 1).card =
      ∑ r : Fin (2 * l), (Finset.univ.filter fun s : Fin (2 * l) ↦
        r.1 + s.1 < 2 * l - 1).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; simp [hp]
    · intro _ _ _ _ h
      exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
      exact ⟨(q.1, q.2), by simp [hq], rfl⟩
  rw [hpart]
  have hrow : ∀ r : Fin (2 * l),
      (Finset.univ.filter fun s : Fin (2 * l) ↦ r.1 + s.1 < 2 * l - 1).card =
        2 * l - 1 - r.1 := fun r ↦ by
    have heq : (Finset.univ.filter fun s : Fin (2 * l) ↦ r.1 + s.1 < 2 * l - 1).map
        ⟨Fin.val, Fin.val_injective⟩ = Finset.range (2 * l - 1 - r.1) := by
      ext n
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨s, hs, hns⟩ ↦ by omega, fun hn ↦ ⟨⟨n, by omega⟩, by dsimp; omega, rfl⟩⟩
    simpa [Finset.card_map, Finset.card_range] using congrArg Finset.card heq
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ 2 * l - 1 - r) (2 * l)]
  have hsum : ∀ n : ℕ, 2 * ∑ r ∈ Finset.range n, (n - 1 - r) = n * (n - 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, show n + 1 - 1 - n = 0 by omega, add_zero]
      cases n with
      | zero => simp
      | succ m =>
        have hshift : ∑ r ∈ Finset.range (m + 1), (m + 1 + 1 - 1 - r) =
            ∑ r ∈ Finset.range (m + 1), (m + 1 - 1 - r + 1) :=
          Finset.sum_congr rfl fun r hr ↦ by rw [Finset.mem_range] at hr; omega
        rw [hshift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          mul_one, mul_add, ih, show m + 1 - 1 = m by omega,
          show m + 1 + 1 - 1 = m + 1 by omega]; ring
  have h2 := hsum (2 * l)
  have hmul : 2 * (l * (2 * l - 1)) = 2 * l * (2 * l - 1) := by ring
  omega

/-- Over any field `K`, the matrix-unit difference `E_{a, b} - E_{revD b, revD a}` lies in
`soDSubalgebra l K`. -/
theorem single_sub_rev_mem_soDSubalgebra (l : ℕ) (K : Type u) [Field K]
    (a b : Fin (2 * l)) :
    Matrix.single a b (1 : K) -
      Matrix.single (revD l b) (revD l a) (1 : K) ∈ soDSubalgebra l K := by
  rw [mem_soDSubalgebra_iff]; intro r s
  simp only [Matrix.sub_apply, Matrix.single_apply]
  have h1 : (revD l b = revD l s ∧ revD l a = revD l r) ↔ (a = r ∧ b = s) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨revD_injective l h2, revD_injective l h1⟩,
     fun ⟨h1, h2⟩ ↦ ⟨congrArg (revD l) h2, congrArg (revD l) h1⟩⟩
  have h2 : (a = revD l s ∧ b = revD l r) ↔ (revD l b = r ∧ revD l a = s) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨(revD_eq_iff l b r).mpr h2, (revD_eq_iff l a s).mpr h1⟩,
     fun ⟨h1, h2⟩ ↦ ⟨(revD_eq_iff l a s).mp h2, (revD_eq_iff l b r).mp h1⟩⟩
  simp only [h1, h2]; ring

/-- For valid `l` (`(DynkinType.D l).Valid`, i.e. `4 ≤ l`), the Lie image of
`classicalDatumD l hl` over a field `K` of characteristic zero (`[CharZero K]`) is
`soDSubalgebra l K`. -/
theorem lieImage_classicalDatumD (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] :
    (classicalDatumD l hl).lieImage K = soDSubalgebra l K := by
  have hl4 : 4 ≤ l := DynkinType.valid_D.mp hl
  refine (classicalDatumD l hl).lieImage_eq_of_le_of_finrank K (soDSubalgebra l K) ?_ ?_ ?_
  · intro i; have hi_lt : i.1 < l := i.2
    by_cases hi : i.1 + 1 < l
    · rw [matrixRep_classicalDatumD_e_of_lt l hl K hi]
      let a : Fin (2 * l) := ⟨i.1, by omega⟩; let b : Fin (2 * l) := ⟨i.1 + 1, by omega⟩
      have hra : revD l a = ⟨2 * l - 1 - i.1, by omega⟩ := Fin.ext (by simp [revD_val, a])
      have hrb : revD l b = ⟨2 * l - 2 - i.1, by omega⟩ := Fin.ext (by simp [revD_val, b]; omega)
      have hmem := single_sub_rev_mem_soDSubalgebra l K a b
      simp only [a, b, hra, hrb] at hmem; exact hmem
    · rw [matrixRep_classicalDatumD_e_last l hl K hi]
      let a : Fin (2 * l) := ⟨l - 2, by omega⟩; let b : Fin (2 * l) := ⟨l, by omega⟩
      have hra : revD l a = ⟨l + 1, by omega⟩ := Fin.ext (by simp [revD_val, a]; omega)
      have hrb : revD l b = ⟨l - 1, by omega⟩ := Fin.ext (by simp [revD_val, b]; omega)
      have hmem := single_sub_rev_mem_soDSubalgebra l K a b
      simp only [a, b, hra, hrb] at hmem; exact hmem
  · intro i; have hi_lt : i.1 < l := i.2
    by_cases hi : i.1 + 1 < l
    · rw [matrixRep_classicalDatumD_f_of_lt l hl K hi]
      let a : Fin (2 * l) := ⟨i.1 + 1, by omega⟩; let b : Fin (2 * l) := ⟨i.1, by omega⟩
      have hra : revD l a = ⟨2 * l - 2 - i.1, by omega⟩ := Fin.ext (by simp [revD_val, a]; omega)
      have hrb : revD l b = ⟨2 * l - 1 - i.1, by omega⟩ := Fin.ext (by simp [revD_val, b])
      have hmem := single_sub_rev_mem_soDSubalgebra l K a b
      simp only [a, b, hra, hrb] at hmem; exact hmem
    · rw [matrixRep_classicalDatumD_f_last l hl K hi]
      let a : Fin (2 * l) := ⟨l, by omega⟩; let b : Fin (2 * l) := ⟨l - 2, by omega⟩
      have hra : revD l a = ⟨l - 1, by omega⟩ := Fin.ext (by simp [revD_val, a]; omega)
      have hrb : revD l b = ⟨l + 1, by omega⟩ := Fin.ext (by simp [revD_val, b]; omega)
      have hmem := single_sub_rev_mem_soDSubalgebra l K a b
      simp only [a, b, hra, hrb] at hmem; exact hmem
  · let S := Finset.univ.filter fun p : Fin (2 * l) × Fin (2 * l) ↦ p.1.1 + p.2.1 < 2 * l - 1
    let proj : soDSubalgebra l K →ₗ[K] (S → K) :=
      { toFun := fun M p ↦ M.1 p.1.1 p.1.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective proj := by
      intro M₁ M₂ h
      have hlt : ∀ r s : Fin (2 * l), r.1 + s.1 < 2 * l - 1 → M₁.1 r s = M₂.1 r s :=
        fun r s hrs ↦ congrFun h ⟨(r, s), by simp [S, hrs]⟩
      apply Subtype.ext; ext r s
      by_cases hrs : r.1 + s.1 < 2 * l - 1
      · exact hlt r s hrs
      · by_cases heq : r.1 + s.1 = 2 * l - 1
        · have hrev1 : revD l s = r := Fin.ext (by simp only [revD_val]; omega)
          have hrev2 : revD l r = s := Fin.ext (by simp only [revD_val]; omega)
          have h1 := (mem_soDSubalgebra_iff l K M₁.1).mp M₁.2 r s
          have h2 := (mem_soDSubalgebra_iff l K M₂.1).mp M₂.2 r s
          rw [hrev1, hrev2] at h1 h2
          rw [(mul_eq_zero.mp (by linear_combination h1 : (2 : K) * M₁.1 r s = 0)).resolve_left
            two_ne_zero,
            (mul_eq_zero.mp (by linear_combination h2 : (2 : K) * M₂.1 r s = 0)).resolve_left
            two_ne_zero]
        · have hlt' : (revD l s).1 + (revD l r).1 < 2 * l - 1 := by simp only [revD_val]; omega
          have h1 := (mem_soDSubalgebra_iff l K M₁.1).mp M₁.2 r s
          have h2 := (mem_soDSubalgebra_iff l K M₂.1).mp M₂.2 r s
          rw [hlt (revD l s) (revD l r) hlt'] at h1; linear_combination h1 - h2
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Fintype.card_coe, card_lt_sum_two_mul_sub_one] at hle
    rw [show (DynkinType.D l).numRoots = 2 * l * (l - 1) from rfl,
      show (DynkinType.D l).rank = l from rfl]
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hle
    rw [show m + 1 - 1 = m by omega]; exact hle.trans_eq (by ring)

/-- For valid `l` (`(DynkinType.D l).Valid`, i.e. `4 ≤ l`) and a field `K` of characteristic zero
(`[CharZero K]`), the trace bilinear form on the Lie image of `classicalDatumD l hl` is
nondegenerate. -/
theorem traceBilin_classicalDatumD_nondegenerate (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] :
    ((classicalDatumD l hl).traceBilin K).Nondegenerate := by
  refine ((classicalDatumD l hl).traceBilin_isSymm K).isRefl.nondegenerate_iff_separatingLeft.mpr ?_
  intro X hX
  have hXso : X.1 ∈ soDSubalgebra l K := by rw [← lieImage_classicalDatumD l hl K]; exact X.2
  have hXeq := (mem_soDSubalgebra_iff l K X.1).mp hXso
  apply Subtype.ext; ext (r : Fin (2 * l)) (s : Fin (2 * l))
  let M : Matrix (Fin (2 * l)) (Fin (2 * l)) K := X.1
  let N : Matrix (Fin (2 * l)) (Fin (2 * l)) K :=
    Matrix.single s r (1 : K) - Matrix.single (revD l r) (revD l s) (1 : K)
  have hNmem : N ∈ (classicalDatumD l hl).lieImage K := by
    rw [lieImage_classicalDatumD l hl K]; exact single_sub_rev_mem_soDSubalgebra l K s r
  have htr : (M * N).trace = 0 := by
    have h := hX ⟨N, hNmem⟩; rwa [ChevalleyDatum.traceBilin_apply] at h
  have hms : ∀ a b : Fin (2 * l), (M * Matrix.single a b (1 : K)).trace = M b a := fun a b ↦ by
    rw [Matrix.trace, Finset.sum_eq_single b]
    · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single a]
      · simp only [Matrix.single_apply_same, mul_one]
      · intro k _ hk; simp [hk.symm]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · intro k _ hk; rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [hk.symm]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  dsimp only [N] at htr
  rw [Matrix.mul_sub, Matrix.trace_sub, hms s r, hms (revD l r) (revD l s)] at htr
  have h0 : M r s + M (revD l s) (revD l r) = 0 := hXeq r s
  have h2 : (2 : K) * M r s = 0 := by linear_combination htr + h0
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- For valid `l` (`(DynkinType.D l).Valid`, i.e. `4 ≤ l`), every `K`-point of
`classicalDatumD l hl` over an algebraically closed field `K` of characteristic zero
(`[IsAlgClosed K] [CharZero K]`) preserves the symmetric form `omegaD l K`. -/
theorem points_preserve_omegaD (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (g : (classicalDatumD l hl).points K) :
    (toMatD g)ᵀ * omegaD l K * toMatD g = omegaD l K := by
  refine (classicalDatumD l hl).points_preserve_bilinForm K (omegaD l K) ?_ ?_ g
  · intro i
    exact (show (classicalDatumD l hl).matrixRep K
      (1 ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis hl).e i) ∈ soDSubalgebra l K from by
        rw [← lieImage_classicalDatumD l hl K]; exact ⟨_, rfl⟩)
  · intro i
    exact (show (classicalDatumD l hl).matrixRep K
      (1 ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis hl).f i) ∈ soDSubalgebra l K from by
        rw [← lieImage_classicalDatumD l hl K]; exact ⟨_, rfl⟩)

/-! ### Parabolic grading `degD` (scale `2`), nilradicals, standard parabolic, and Borel subgroup -/

/-- Positive-half integer grading helper for type `D_l` (`4 ≤ l`, `n < l`, scale `2`). -/
@[expose] noncomputable def degDPos (l : ℕ) (hl : 4 ≤ l) (J : Set (Fin (DynkinType.D l).rank))
    (n : ℕ) : ℤ :=
  let c1 : ℤ := @ite ℤ (⟨l - 2, by change l - 2 < l; omega⟩ ∉ J) (Classical.propDecidable _) 1 0
  let c2 : ℤ := @ite ℤ (⟨l - 1, by change l - 1 < l; omega⟩ ∉ J) (Classical.propDecidable _) 1 0
  if n + 1 < l then
    (∑ i : Fin (DynkinType.D l).rank,
      @ite ℤ (n ≤ i.1 ∧ i.1 + 2 < l ∧ i ∉ J) (Classical.propDecidable _) 2 0) + c1 + c2
  else
    c2 - c1

/-- Integer grading `degD l hl J` (at scale `2`) for type `D_l` (`4 ≤ l`). -/
@[expose] noncomputable def degD (l : ℕ) (hl : 4 ≤ l) (J : Set (Fin (DynkinType.D l).rank))
    (a : Fin (2 * l)) : ℤ :=
  if a.1 < l then degDPos l hl J a.1 else -degDPos l hl J (revD l a).1

/-- For `4 ≤ l`, index reversal negates the parabolic grading `degD l hl J`. -/
theorem degD_revD (l : ℕ) (hl : 4 ≤ l) (J : Set (Fin (DynkinType.D l).rank))
    (a : Fin (2 * l)) :
    degD l hl J (revD l a) = -degD l hl J a := by
  have ha : a.1 < 2 * l := a.2
  rw [degD, degD, revD_revD]
  by_cases h1 : a.1 < l
  · have h2 : ¬((revD l a).1 < l) := by simp only [revD_val]; omega
    simp only [eq_true h1, eq_false h2, ↓reduceIte]
  · have h2 : (revD l a).1 < l := by simp only [revD_val]; omega
    simp only [eq_false h1, eq_true h2, ↓reduceIte, neg_neg]

/-- For `4 ≤ l`, explicit evaluation of `degD` for the complement of simple root `0`. -/
theorem degD_compl_singleton_zero (l : ℕ) (hl : 4 ≤ l) (a : Fin (2 * l)) :
    degD l hl ({⟨0, by change 0 < l; omega⟩}ᶜ) a =
      if a.1 = 0 then 2 else if a.1 = 2 * l - 1 then -2 else 0 := by
  let i0 : Fin (DynkinType.D l).rank := ⟨0, by change 0 < l; omega⟩
  let i1 : Fin (DynkinType.D l).rank := ⟨l - 2, by change l - 2 < l; omega⟩
  let i2 : Fin (DynkinType.D l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
  have h1 : ¬(i1 ∉ ({i0}ᶜ : Set (Fin (DynkinType.D l).rank))) :=
    fun h ↦ h (Fin.ne_of_val_ne (by dsimp [i0, i1]; omega))
  have h2 : ¬(i2 ∉ ({i0}ᶜ : Set (Fin (DynkinType.D l).rank))) :=
    fun h ↦ h (Fin.ne_of_val_ne (by dsimp [i0, i2]; omega))
  have hpos : ∀ n : ℕ, n < l → degDPos l hl ({i0}ᶜ) n = if n = 0 then 2 else 0 := by
    intro n hn; dsimp only [degDPos]
    simp only [show (⟨l - 2, _⟩ : Fin (DynkinType.D l).rank) = i1 from rfl,
      show (⟨l - 1, _⟩ : Fin (DynkinType.D l).rank) = i2 from rfl,
      eq_false h1, eq_false h2, ↓reduceIte, add_zero, sub_zero]
    by_cases hn1 : n + 1 < l
    · simp only [eq_true hn1, ↓reduceIte]
      rw [Finset.sum_eq_single i0]
      · by_cases h0 : n = 0
        · subst h0
          have hok : 0 ≤ i0.1 ∧ i0.1 + 2 < l ∧ i0 ∉ ({i0}ᶜ : Set _) :=
            ⟨le_rfl, by dsimp [i0]; omega, fun h ↦ h rfl⟩
          simp only [eq_true hok, ↓reduceIte]
        · have hnot : ¬(n ≤ i0.1 ∧ i0.1 + 2 < l ∧ i0 ∉ ({i0}ᶜ : Set _)) := by
            dsimp [i0]; omega
          simp only [eq_false hnot, eq_false h0, ↓reduceIte]
      · intro i _ hi
        have hnot : ¬(n ≤ i.1 ∧ i.1 + 2 < l ∧ i ∉ ({i0}ᶜ : Set _)) := fun ⟨_, _, h⟩ ↦ h hi
        simp only [eq_false hnot, ↓reduceIte]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · have h0 : n ≠ 0 := by omega
      simp only [eq_false hn1, eq_false h0, ↓reduceIte]
  simp only [degD]
  by_cases ha : a.1 < l
  · simp only [eq_true ha, ↓reduceIte]; rw [hpos a.1 ha]
    simp [show a.1 ≠ 2 * l - 1 by omega]
  · have hrev : (revD l a).1 < l := by simp only [revD_val]; omega
    simp only [eq_false ha, ↓reduceIte]; rw [hpos (revD l a).1 hrev]
    have ha0 : a.1 ≠ 0 := by omega
    have hrev0 : ((revD l a).1 = 0) ↔ (a.1 = 2 * l - 1) := by simp only [revD_val]; omega
    simp only [eq_false ha0, ↓reduceIte, hrev0]; split_ifs <;> rfl

/-- For `4 ≤ l`, explicit evaluation of `degD` for the complement of the last simple root
`l - 1`. -/
theorem degD_compl_singleton_last (l : ℕ) (hl : 4 ≤ l) (a : Fin (2 * l)) :
    degD l hl ({⟨l - 1, by change l - 1 < l; omega⟩}ᶜ) a =
      if a.1 < l then 1 else -1 := by
  let i1 : Fin (DynkinType.D l).rank := ⟨l - 2, by change l - 2 < l; omega⟩
  let i2 : Fin (DynkinType.D l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
  have h1 : ¬(i1 ∉ ({i2}ᶜ : Set (Fin (DynkinType.D l).rank))) :=
    fun h ↦ h (Fin.ne_of_val_ne (by dsimp [i1, i2]; omega))
  have h2 : i2 ∉ ({i2}ᶜ : Set (Fin (DynkinType.D l).rank)) := fun h ↦ h rfl
  have hpos : ∀ n : ℕ, n < l → degDPos l hl ({i2}ᶜ) n = 1 := by
    intro n hn; dsimp only [degDPos]
    have hsum0 : (∑ i : Fin (DynkinType.D l).rank,
        @ite ℤ (n ≤ i.1 ∧ i.1 + 2 < l ∧ i ∉ ({i2}ᶜ : Set _)) (Classical.propDecidable _) 2 0) =
        0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : ¬(n ≤ i.1 ∧ i.1 + 2 < l ∧ i ∉ ({i2}ᶜ : Set _)) := by
        rintro ⟨_, hlt, hmem⟩; exact hmem (Fin.ne_of_val_ne (by dsimp [i2]; omega))
      simp only [eq_false hnot, ↓reduceIte]
    simp only [show (⟨l - 2, _⟩ : Fin (DynkinType.D l).rank) = i1 from rfl,
      show (⟨l - 1, _⟩ : Fin (DynkinType.D l).rank) = i2 from rfl,
      eq_false h1, eq_true h2, hsum0, ↓reduceIte, zero_add, sub_zero, ite_self]
  simp only [degD]
  by_cases ha : a.1 < l
  · simp only [eq_true ha, ↓reduceIte]; exact hpos a.1 ha
  · have hrev : (revD l a).1 < l := by simp only [revD_val]; omega
    simp only [eq_false ha, ↓reduceIte]; rw [hpos (revD l a).1 hrev]

/-- For `4 ≤ l`, explicit evaluation of `degD` for the empty parabolic subset `∅`
(Borel grading). -/
theorem degD_empty (l : ℕ) (hl : 4 ≤ l) (a : Fin (2 * l)) :
    degD l hl ∅ a =
      if a.1 < l then 2 * ((l - 1 : ℤ) - (a.1 : ℤ)) else 2 * ((l : ℤ) - (a.1 : ℤ)) := by
  have hpos : ∀ n : ℕ, n < l → degDPos l hl ∅ n = 2 * ((l - 1 : ℤ) - (n : ℤ)) := by
    intro n hn
    classical
    dsimp only [degDPos]
    simp only [Set.mem_empty_iff_false, not_false_eq_true, and_true, ↓reduceIte]
    by_cases hn1 : n + 1 < l
    · simp only [eq_true hn1, ↓reduceIte]
      have hcard : (Finset.univ.filter fun i : Fin (DynkinType.D l).rank ↦
          n ≤ i.1 ∧ i.1 + 2 < l).card = l - 2 - n := by
        have heq : (Finset.univ.filter fun i : Fin (DynkinType.D l).rank ↦
            n ≤ i.1 ∧ i.1 + 2 < l).map ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico n (l - 2) := by
          ext k
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, Finset.mem_Ico]
          exact ⟨fun ⟨i, hi, hki⟩ ↦ by omega,
            fun ⟨ha, hb⟩ ↦ ⟨⟨k, by change k < l; omega⟩, by dsimp; omega, rfl⟩⟩
        simpa [Finset.card_map, Nat.card_Ico] using congrArg Finset.card heq
      have hsum : (∑ i : Fin (DynkinType.D l).rank,
          if n ≤ i.1 ∧ i.1 + 2 < l then (2 : ℤ) else 0) = 2 * ((l - 2 - n : ℕ) : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]
      rw [hsum]; omega
    · simp only [eq_false hn1, ↓reduceIte]; omega
  simp only [degD]
  by_cases ha : a.1 < l
  · simp only [eq_true ha, ↓reduceIte]; exact hpos a.1 ha
  · have hrev : (revD l a).1 < l := by simp only [revD_val]; omega
    simp only [eq_false ha, ↓reduceIte]; rw [hpos (revD l a).1 hrev, revD_val]; omega

/-- For valid `l` (`(DynkinType.D l).Valid`, i.e. `4 ≤ l`), `degD` differences equal twice the
`D_l` parabolic height of weight differences. -/
theorem hdegD (l : ℕ) (hl : (DynkinType.D l).Valid)
    (J : Set (Fin (DynkinType.D l).rank)) :
    ∀ r s : Fin (2 * l),
      ((degD l (DynkinType.valid_D.mp hl) J r - degD l (DynkinType.valid_D.mp hl) J s : ℤ) : ℚ) =
        ((2 : ℕ) : ℚ) * (DynkinType.D l).parabolicHeight hl J
          (fun k ↦ (((classicalDatumD l hl).weight r k -
            (classicalDatumD l hl).weight s k : ℤ) : ℚ)) := by
  classical
  have hl4 : 4 ≤ l := DynkinType.valid_D.mp hl
  let F : Fin (2 * l) → ℚ := fun a ↦
    ((degD l hl4 J a : ℤ) : ℚ) -
      (2 : ℚ) * (DynkinType.D l).parabolicHeight hl J (fun k ↦ ((wtD l a k : ℤ) : ℚ))
  have hF_rev : ∀ a : Fin (2 * l), F (revD l a) = -F a := fun a ↦ by
    have hwt_neg : (fun k ↦ ((wtD l (revD l a) k : ℤ) : ℚ)) =
        -(fun k ↦ ((wtD l a k : ℤ) : ℚ)) := by
      ext k; simp only [Pi.neg_apply, wtD_revD l hl4, Int.cast_neg]
    simp only [F, degD_revD l hl4, Int.cast_neg, hwt_neg, map_neg]; ring
  have hstep_of_lt : ∀ i : Fin (DynkinType.D l).rank, i.1 + 1 < l →
      F ⟨i.1, by have := i.2; change i.1 < l at this; omega⟩ =
        F ⟨i.1 + 1, by have := i.2; change i.1 < l at this; omega⟩ := by
    intro i hi; have hi_lt : i.1 < l := i.2
    let a : Fin (2 * l) := ⟨i.1, by omega⟩; let b : Fin (2 * l) := ⟨i.1 + 1, by omega⟩
    have he_ne : (classicalDatumD l hl).matrixRep ℚ
        (1 ⊗ₜ[ℚ] (DynkinType.D l).chevalleySystem hl ((DynkinType.D l).simpleIndex hl i)) a b ≠
          0 := by
      rw [DynkinType.chevalleySystem_simpleIndex, matrixRep_classicalDatumD_e_of_lt l hl ℚ hi]
      have h2 : ¬(2 * l - 2 - i.1 = i.1 ∧ 2 * l - 1 - i.1 = i.1 + 1) := by omega
      simp [a, b, Matrix.sub_apply, Fin.ext_iff, eq_false h2]
    have hwt := (classicalDatumD l hl).weight_sub_eq_root_of_matrixRep_chevalleySystem_ne_zero ℚ
      ((DynkinType.D l).simpleIndex hl i) he_ne
    have hwtQ : (fun k ↦ ((wtD l a k : ℤ) : ℚ)) - (fun k ↦ ((wtD l b k : ℤ) : ℚ)) =
        ((DynkinType.D l).rationalRootSystem hl).root ((DynkinType.D l).simpleIndex hl i) := by
      ext k; have hk := congrFun hwt k
      simp only [Pi.sub_apply, classicalDatumD_weight] at hk
      simp only [Pi.sub_apply, root_rationalRootSystem]; exact_mod_cast hk
    have hdeg_step : degD l hl4 J a - degD l hl4 J b = if i ∈ J then 0 else 2 := by
      have ha : a.1 < l := hi_lt; have hb : b.1 < l := hi
      simp only [degD, eq_true ha, eq_true hb, ↓reduceIte, a, b, degDPos]
      by_cases hi2 : i.1 + 2 < l
      · simp only [eq_true hi2, ↓reduceIte]
        have hsum_sub :
            (∑ k : Fin (DynkinType.D l).rank,
              @ite ℤ (i.1 ≤ k.1 ∧ k.1 + 2 < l ∧ k ∉ J) (Classical.propDecidable _) 2 0) -
            (∑ k : Fin (DynkinType.D l).rank,
              @ite ℤ (i.1 + 1 ≤ k.1 ∧ k.1 + 2 < l ∧ k ∉ J) (Classical.propDecidable _) 2 0) =
            if i ∈ J then 0 else 2 := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
          · have hnot : ¬(i.1 + 1 ≤ i.1 ∧ i.1 + 2 < l ∧ i ∉ J) := by omega
            by_cases hJ : i ∈ J
            · have hnot1 : ¬(i.1 ≤ i.1 ∧ i.1 + 2 < l ∧ i ∉ J) := fun ⟨_, _, h⟩ ↦ h hJ
              simp only [eq_false hnot1, eq_false hnot, ↓reduceIte, sub_self]
              simp only [eq_true hJ, ↓reduceIte]
            · have hok1 : i.1 ≤ i.1 ∧ i.1 + 2 < l ∧ i ∉ J := ⟨le_rfl, hi2, hJ⟩
              simp only [eq_true hok1, eq_false hnot, ↓reduceIte, sub_zero]
              simp only [eq_false hJ, ↓reduceIte]
          · intro k _ hk
            have hne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
            have heq : (i.1 ≤ k.1) ↔ (i.1 + 1 ≤ k.1) := by omega
            by_cases hP : i.1 + 1 ≤ k.1 ∧ k.1 + 2 < l ∧ k ∉ J
            · have hP1 : i.1 ≤ k.1 ∧ k.1 + 2 < l ∧ k ∉ J := ⟨heq.mpr hP.1, hP.2⟩
              simp only [eq_true hP1, eq_true hP, ↓reduceIte, sub_self]
            · have hP1 : ¬(i.1 ≤ k.1 ∧ k.1 + 2 < l ∧ k ∉ J) :=
                fun ⟨h, h2, hj⟩ ↦ hP ⟨heq.mp h, h2, hj⟩
              simp only [eq_false hP1, eq_false hP, ↓reduceIte, sub_self]
          · exact fun h ↦ (h (Finset.mem_univ _)).elim
        linarith
      · have hil2 : i = ⟨l - 2, by change l - 2 < l; omega⟩ := Fin.ext (by dsimp; omega)
        have hsum0 : (∑ k : Fin (DynkinType.D l).rank,
            @ite ℤ (i.1 ≤ k.1 ∧ k.1 + 2 < l ∧ k ∉ J) (Classical.propDecidable _) 2 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp only [eq_false (show ¬(i.1 ≤ k.1 ∧ k.1 + 2 < l ∧ k ∉ J) by omega), ↓reduceIte]
        simp only [eq_false hi2, hsum0, ↓reduceIte, zero_add, ← hil2]
        by_cases hJ : i ∈ J
        · simp only [eq_true hJ, not_true_eq_false, ↓reduceIte]; ring
        · simp only [eq_false hJ, not_false_eq_true, ↓reduceIte]; ring
    have hph : (2 : ℚ) * ((DynkinType.D l).parabolicHeight hl J (fun k ↦ ((wtD l a k : ℤ) : ℚ)) -
        (DynkinType.D l).parabolicHeight hl J (fun k ↦ ((wtD l b k : ℤ) : ℚ))) =
        ((degD l hl4 J a - degD l hl4 J b : ℤ) : ℚ) := by
      rw [← map_sub, hwtQ, hdeg_step]
      by_cases hJ : i ∈ J
      · rw [(DynkinType.D l).parabolicHeight_root_simpleIndex_of_mem hl hJ]
        simp only [eq_true hJ, ↓reduceIte, Int.cast_zero, mul_zero]
      · rw [(DynkinType.D l).parabolicHeight_root_simpleIndex_of_notMem hl hJ]
        simp only [eq_false hJ, ↓reduceIte, Int.cast_ofNat, mul_one]
    dsimp only [F]; push_cast at hph; linarith
  have hstep_last : F ⟨l - 2, by omega⟩ = F ⟨l, by omega⟩ := by
    let il : Fin (DynkinType.D l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
    let a : Fin (2 * l) := ⟨l - 2, by omega⟩; let b : Fin (2 * l) := ⟨l, by omega⟩
    have hil : ¬(il.1 + 1 < l) := by dsimp [il]; omega
    have he_ne : (classicalDatumD l hl).matrixRep ℚ
        (1 ⊗ₜ[ℚ] (DynkinType.D l).chevalleySystem hl ((DynkinType.D l).simpleIndex hl il)) a b ≠
          0 := by
      rw [DynkinType.chevalleySystem_simpleIndex, matrixRep_classicalDatumD_e_last l hl ℚ hil]
      simp [a, b, Matrix.sub_apply, Fin.ext_iff]
    have hwt := (classicalDatumD l hl).weight_sub_eq_root_of_matrixRep_chevalleySystem_ne_zero ℚ
      ((DynkinType.D l).simpleIndex hl il) he_ne
    have hwtQ : (fun k ↦ ((wtD l a k : ℤ) : ℚ)) - (fun k ↦ ((wtD l b k : ℤ) : ℚ)) =
        ((DynkinType.D l).rationalRootSystem hl).root ((DynkinType.D l).simpleIndex hl il) := by
      ext k; have hk := congrFun hwt k
      simp only [Pi.sub_apply, classicalDatumD_weight] at hk
      simp only [Pi.sub_apply, root_rationalRootSystem]; exact_mod_cast hk
    have hdeg_step : degD l hl4 J a - degD l hl4 J b = if il ∈ J then 0 else 2 := by
      have hb_eq : b = revD l ⟨l - 1, by omega⟩ := Fin.ext (by simp only [revD_val, b]; omega)
      rw [hb_eq, degD_revD l hl4, sub_neg_eq_add]
      have ha : a.1 < l := by dsimp [a]; omega
      have hb' : (⟨l - 1, by omega⟩ : Fin (2 * l)).1 < l := by dsimp; omega
      simp only [degD, eq_true ha, eq_true hb', ↓reduceIte, a, degDPos]
      have h1 : l - 2 + 1 < l := by omega
      have h2 : ¬(l - 1 + 1 < l) := by omega
      have hsum0 : (∑ k : Fin (DynkinType.D l).rank,
          @ite ℤ (l - 2 ≤ k.1 ∧ k.1 + 2 < l ∧ k ∉ J) (Classical.propDecidable _) 2 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp only [eq_false (show ¬(l - 2 ≤ k.1 ∧ k.1 + 2 < l ∧ k ∉ J) by omega), ↓reduceIte]
      simp only [eq_true h1, eq_false h2, hsum0, ↓reduceIte, zero_add]
      change _ + (@ite ℤ (il ∉ J) (Classical.propDecidable _) 1 0) +
          ((@ite ℤ (il ∉ J) (Classical.propDecidable _) 1 0) - _) = _
      by_cases hJ : il ∈ J
      · simp only [eq_true hJ, not_true_eq_false, ↓reduceIte]; ring
      · simp only [eq_false hJ, not_false_eq_true, ↓reduceIte]; ring
    have hph : (2 : ℚ) * ((DynkinType.D l).parabolicHeight hl J (fun k ↦ ((wtD l a k : ℤ) : ℚ)) -
        (DynkinType.D l).parabolicHeight hl J (fun k ↦ ((wtD l b k : ℤ) : ℚ))) =
        ((degD l hl4 J a - degD l hl4 J b : ℤ) : ℚ) := by
      rw [← map_sub, hwtQ, hdeg_step]
      by_cases hJ : il ∈ J
      · rw [(DynkinType.D l).parabolicHeight_root_simpleIndex_of_mem hl hJ]
        simp only [eq_true hJ, ↓reduceIte, Int.cast_zero, mul_zero]
      · rw [(DynkinType.D l).parabolicHeight_root_simpleIndex_of_notMem hl hJ]
        simp only [eq_false hJ, ↓reduceIte, Int.cast_ofNat, mul_one]
    dsimp only [F]; push_cast at hph; linarith
  have hlast_zero : F ⟨l - 1, by omega⟩ = 0 := by
    have h1 := hstep_of_lt ⟨l - 2, by change l - 2 < l; omega⟩ (by dsimp; omega)
    rw [show (⟨l - 2 + 1, by omega⟩ : Fin (2 * l)) = ⟨l - 1, by omega⟩ from
      Fin.ext (by dsimp; omega)] at h1
    have h2 := hstep_last
    rw [show (⟨l, by omega⟩ : Fin (2 * l)) = revD l ⟨l - 1, by omega⟩ from
      Fin.ext (by simp only [revD_val]; omega), hF_rev] at h2
    linarith
  have hzero_lt : ∀ d : ℕ, d < l → F ⟨l - 1 - d, by omega⟩ = 0 := by
    intro d; induction d with
    | zero => exact fun _ ↦ by simpa using hlast_zero
    | succ d ih =>
      intro hd
      have h1 := hstep_of_lt ⟨l - 1 - (d + 1), by change l - 1 - (d + 1) < l; omega⟩
        (by dsimp; omega)
      rw [show (⟨l - 1 - (d + 1) + 1, by omega⟩ : Fin (2 * l)) = ⟨l - 1 - d, by omega⟩ from
        Fin.ext (by dsimp; omega), ih (by omega)] at h1
      exact h1
  have hF0 : ∀ a : Fin (2 * l), F a = 0 := fun a ↦ by
    by_cases ha : a.1 < l
    · rw [show a = ⟨l - 1 - (l - 1 - a.1), by omega⟩ from Fin.ext (by dsimp; omega)]
      exact hzero_lt (l - 1 - a.1) (by omega)
    · have hrev_lt : (revD l a).1 < l := by simp only [revD_val]; omega
      have hrev0 : F (revD l a) = 0 := by
        rw [show revD l a = ⟨l - 1 - (l - 1 - (revD l a).1), by omega⟩ from
          Fin.ext (by dsimp; omega)]
        exact hzero_lt (l - 1 - (revD l a).1) (by omega)
      linarith [hF_rev a]
  intro r s
  have hsub : (fun k ↦ ((wtD l r k - wtD l s k : ℤ) : ℚ)) =
      (fun k ↦ ((wtD l r k : ℤ) : ℚ)) - (fun k ↦ ((wtD l s k : ℤ) : ℚ)) := by
    ext k; simp only [Int.cast_sub]; rfl
  simp only [Nat.cast_ofNat, classicalDatumD_weight, hsub, map_sub]
  rw [Int.cast_sub]
  have hr := hF0 r; have hs := hF0 s; dsimp only [F] at hr hs; linarith

/-- For valid `l` (`(DynkinType.D l).Valid`, i.e. `4 ≤ l`) and a field `K` of characteristic zero
(`[CharZero K]`), entrywise `↔` characterization of the parabolic nilradical image under
`matrixRep K`. -/
theorem mem_map_parabolicNilradical_D_iff (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] (J : Set (Fin (DynkinType.D l).rank))
    (M : Matrix (Fin (2 * l)) (Fin (2 * l)) K) :
    M ∈ ((DynkinType.D l).parabolicNilradical hl K J).map ((classicalDatumD l hl).matrixRep K) ↔
      M ∈ soDSubalgebra l K ∧
        ∀ r s : Fin (2 * l),
          degD l (DynkinType.valid_D.mp hl) J r ≤ degD l (DynkinType.valid_D.mp hl) J s →
          M r s = 0 := by
  have h := (classicalDatumD l hl).mem_map_parabolicNilradical_iff_of_deg K
    (degD l (DynkinType.valid_D.mp hl) J) 2 (by norm_num) (hdegD l hl J) M
  rwa [lieImage_classicalDatumD l hl K] at h

/-- For valid `l` (`(DynkinType.D l).Valid`, i.e. `4 ≤ l`) and a field `K` of characteristic zero
(`[CharZero K]`), entrywise `↔` characterization of the Borel nilradical image under
`matrixRep K`. -/
theorem mem_map_borelNilradical_D_iff (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] (M : Matrix (Fin (2 * l)) (Fin (2 * l)) K) :
    M ∈ ((DynkinType.D l).borelNilradical hl K).map ((classicalDatumD l hl).matrixRep K) ↔
      M ∈ soDSubalgebra l K ∧ ∀ r s : Fin (2 * l), s ≤ r → M r s = 0 := by
  have hl4 : 4 ≤ l := DynkinType.valid_D.mp hl
  rw [show (DynkinType.D l).borelNilradical hl K = (DynkinType.D l).parabolicNilradical hl K ∅ from
    rfl, mem_map_parabolicNilradical_D_iff]
  refine and_congr_right fun hM ↦ ⟨fun h r s hrs ↦ h r s ?_, fun h r s hrs ↦ ?_⟩
  · rw [degD_empty l hl4, degD_empty l hl4]; split_ifs <;> omega
  · by_cases hsr : s ≤ r
    · exact h r s hsr
    · rw [degD_empty l hl4, degD_empty l hl4] at hrs
      have hpair : r.1 = l - 1 ∧ s.1 = l := by
        have hlt : r.1 < s.1 := Fin.lt_def.mp (lt_of_not_ge hsr)
        split_ifs at hrs <;> omega
      have h0 := (mem_soDSubalgebra_iff l K M).mp hM r s
      rw [show revD l s = r from Fin.ext (by simp only [revD_val]; omega),
        show revD l r = s from Fin.ext (by simp only [revD_val]; omega)] at h0
      exact (mul_eq_zero.mp (by linear_combination h0 : (2 : K) * M r s = 0)).resolve_left
        two_ne_zero

/-- For valid `l` (`(DynkinType.D l).Valid`, i.e. `4 ≤ l`) over a field `K` of characteristic
zero (`[CharZero K]`), entries of `p ∈ standardParabolic K J` vanish whenever
`degD r < degD s`. -/
theorem standardParabolic_D_apply_eq_zero (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] (J : Set (Fin (DynkinType.D l).rank))
    (p : (classicalDatumD l hl).standardParabolic K J)
    {r s : Fin (2 * l)}
    (hrs : degD l (DynkinType.valid_D.mp hl) J r < degD l (DynkinType.valid_D.mp hl) J s) :
    toMatD p.1 r s = 0 :=
  (classicalDatumD l hl).standardParabolic_apply_eq_zero_of_deg_lt K
    (degD l (DynkinType.valid_D.mp hl) J) 2 (by norm_num) (hdegD l hl J) p hrs

/-- For valid `l` (`(DynkinType.D l).Valid`, i.e. `4 ≤ l`) over a field `K` of characteristic
zero (`[CharZero K]`), elements of `borelSubgroup K` are upper triangular
(`(toMatD b.1) r s = 0` for `s < r`). -/
theorem borelSubgroup_D_apply_eq_zero (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] (b : (classicalDatumD l hl).borelSubgroup K)
    {r s : Fin (2 * l)} (hrs : s < r) :
    toMatD b.1 r s = 0 := by
  have hl4 : 4 ≤ l := DynkinType.valid_D.mp hl
  have hlt : s.1 < r.1 := Fin.lt_def.mp hrs
  by_cases hpair : r.1 = l ∧ s.1 = l - 1
  · let J : Set (Fin (DynkinType.D l).rank) := {⟨l - 1, by change l - 1 < l; omega⟩}ᶜ
    refine standardParabolic_D_apply_eq_zero l hl K J
      ⟨b.1, (classicalDatumD l hl).borelSubgroup_le_standardParabolic K J b.2⟩ ?_
    rw [degD_compl_singleton_last l hl4, degD_compl_singleton_last l hl4]
    simp only [eq_false (show ¬(r.1 < l) by omega), eq_true (show s.1 < l by omega), ↓reduceIte]
    omega
  · refine standardParabolic_D_apply_eq_zero l hl K ∅
      ⟨b.1, (classicalDatumD l hl).borelSubgroup_le_standardParabolic K ∅ b.2⟩ ?_
    rw [degD_empty l hl4, degD_empty l hl4]; split_ifs <;> omega

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Positive non-vacuity witness on the nontrivial matrix ring `Matrix (Fin 8) (Fin 8) ℚ`:
`E_{0, 1} - E_{6, 7}` is nonzero and belongs to `soDSubalgebra 4 ℚ`. -/
theorem single_sub_rev_zero_one_mem_soDSubalgebra_four_rat :
    Nontrivial (Matrix (Fin 8) (Fin 8) ℚ) ∧
      Matrix.single (0 : Fin 8) 1 (1 : ℚ) - Matrix.single (revD 4 1) (revD 4 0) 1 ≠ 0 ∧
      Matrix.single (0 : Fin 8) 1 (1 : ℚ) -
        Matrix.single (revD 4 1) (revD 4 0) 1 ∈ soDSubalgebra 4 ℚ := by
  refine ⟨inferInstance, ?_, single_sub_rev_mem_soDSubalgebra 4 ℚ 0 1⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.sub_apply, revD] at h01

/-- Negative non-tautology witness on the nontrivial matrix ring `Matrix (Fin 8) (Fin 8) ℚ`:
the identity matrix `1` fails skew-adjointness and lies outside `soDSubalgebra 4 ℚ`. -/
theorem one_notMem_soDSubalgebra_four_rat :
    Nontrivial (Matrix (Fin 8) (Fin 8) ℚ) ∧
      (1 : Matrix (Fin 8) (Fin 8) ℚ) ∉ soDSubalgebra 4 ℚ := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have h00 := (mem_soDSubalgebra_iff 4 ℚ 1).mp h 0 0
  simp at h00

end TypeDDefinitions

end TauCeti.DynkinType
