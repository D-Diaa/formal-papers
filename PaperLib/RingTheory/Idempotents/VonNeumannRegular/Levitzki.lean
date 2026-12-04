module

public import PaperLib.RingTheory.Idempotents.Peirce
public import PaperLib.RingTheory.Idempotents.VonNeumannRegular.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import PaperLib.RingTheory.Nilpotent.NilpotencyClass
import Mathlib.Algebra.Field.ZMod

/-!
# Levitzki's Matrix-Unit Lemma and $2 \times 2$ Matrix Corners in Non-Reduced Rings

This module formalizes Levitzki's classical matrix-unit construction (Levitzki 1945; Goodearl,
*Von Neumann Regular Rings*, Lemma 7.1) over arbitrary associative unital rings under standard
Lean axioms:

1. **Nested idempotent corners and corner nontriviality**:
   - Reusing `IsIdempotentElem.nontrivial_corner_iff`
     (`PaperLib.RingTheory.Nilpotent.NilpotencyClass`),
     `PaperLib.IsIdempotentElem.nontrivial_corner` states that the corner ring `he.Corner` of a
     nonzero idempotent `e : A` is nontrivial.
   - `PaperLib.IsIdempotentElem.cornerCornerRingEquiv`: canonical ring isomorphism identifying an
     iterated corner `he'.Corner` inside `hf.Corner` (`e'.1 = e`) with the ambient corner
     `he.Corner`.
2. **Levitzki's explicit $2 \times 2$ matrix units (`PaperLib.Ring.levitzkiMatrixUnit`,
   `PaperLib.Ring.levitzkiIdempotent`)**:
   - From `a, x : R` with `ha2 : a * a = 0` and `hx : IsIdempotentElem (a * x)`, setting
     `e = a * x`, `e₀₀ = e`, `e₀₁ = e * a`, `e₁₀ = (1 - e) * x * e`, `e₁₁ = e₁₀ * e₀₁`, and
     `f = e₀₀ + e₁₁`, the elements `eᵢⱼ` satisfy the $2 \times 2$ matrix-unit identities
     `eᵢⱼ * eₖₗ = δⱼₖ eᵢₗ`, `f` is idempotent, every `eᵢⱼ` and `f` belong to
     `TwoSidedIdeal.span {a}` and to `hf.Corner`, and `(eᵢⱼ)` forms a system of matrix units
     (`Ring.IsMatrixUnits`) inside `hf.Corner`.
   - Applying Lam's matrix ring reconstruction (`Ring.IsMatrixUnits.ringEquivMatrixCorner`) and
     `PaperLib.IsIdempotentElem.cornerCornerRingEquiv` yields the explicit ring isomorphism
     `PaperLib.Ring.levitzkiCornerRingEquiv : hf.Corner ≃+* Matrix (Fin 2) (Fin 2) hx.Corner` and
     the existential theorem `PaperLib.Ring.exists_isIdempotentElem_corner_ringEquiv_matrix_fin_two`
     (with `Nontrivial hx.Corner`, `Nonempty (hf.Corner ≃+* Matrix (Fin 2) (Fin 2) hx.Corner)`,
     and `f ∈ TwoSidedIdeal.span {a}` when `a * x ≠ 0`).
3. **Right-ideal Levitzki theorem, Kaplansky–Levitzki regular corollary, and $M_2(\mathbb{Z}/2)$
   witness**:
   - `PaperLib.Ring.exists_isIdempotentElem_corner_ringEquiv_matrix_fin_two_of_not_isReduced`:
     any non-reduced ring in which every nonzero right ideal (`Ideal Rᵐᵒᵖ`) contains a nonzero
     idempotent admits a nonzero square-zero element `a` and idempotents `e, f` with
     `Nontrivial he.Corner`, `Nonempty (hf.Corner ≃+* Matrix (Fin 2) (Fin 2) he.Corner)`, and
     `f ∈ TwoSidedIdeal.span {a}`.
   - Specialization to non-reduced von Neumann regular rings and the contrapositive criterion for
     strong regularity (`PaperLib.Ring.IsVonNeumannRegular.exists_corner_ringEquiv_matrix_fin_two`,
     `PaperLib.Ring.IsVonNeumannRegular.isStronglyRegular_of_forall_corner`), together with explicit
     matrix-unit recovery and non-vacuity witnesses on `Matrix (Fin 2) (Fin 2) (ZMod 2)`.

## Main definitions

- `PaperLib.IsIdempotentElem.cornerCornerRingEquiv`: canonical ring isomorphism between an iterated
  corner `he'.Corner` inside `hf.Corner` and the ambient corner `he.Corner`.
- `PaperLib.Ring.levitzkiMatrixUnit`: explicit $2 \times 2$ matrix-unit family associated to
  `a, x : R`.
- `PaperLib.Ring.levitzkiIdempotent`: diagonal sum `e₀₀ + e₁₁` of Levitzki's $2 \times 2$ family.
- `PaperLib.Ring.levitzkiCornerMatrixUnit`: Levitzki's matrix units viewed inside `hf.Corner`.
- `PaperLib.Ring.levitzkiCornerRingEquiv`: explicit ring isomorphism
  `hf.Corner ≃+* Matrix (Fin 2) (Fin 2) hx.Corner`.

## Main results

- `PaperLib.IsIdempotentElem.nontrivial_corner`,
  `PaperLib.IsIdempotentElem.val_cornerCornerRingEquiv_apply`,
  `PaperLib.IsIdempotentElem.val_cornerCornerRingEquiv_symm_apply`.
- `PaperLib.Ring.levitzkiMatrixUnit_mul_same`, `PaperLib.Ring.levitzkiMatrixUnit_mul_of_ne`,
  `PaperLib.Ring.isIdempotentElem_levitzkiIdempotent`,
  `PaperLib.Ring.levitzkiMatrixUnit_mem_twoSidedIdeal_span`,
  `PaperLib.Ring.levitzkiIdempotent_mem_twoSidedIdeal_span`,
  `PaperLib.Ring.levitzkiMatrixUnit_mem_corner`,
  `PaperLib.Ring.isMatrixUnits_levitzkiCornerMatrixUnit`,
  `PaperLib.Ring.val_levitzkiCornerRingEquiv_apply`.
- `PaperLib.Ring.exists_isIdempotentElem_corner_ringEquiv_matrix_fin_two`,
  `PaperLib.Ring.exists_isIdempotentElem_corner_ringEquiv_matrix_fin_two_of_not_isReduced`,
  `PaperLib.Ring.IsVonNeumannRegular.exists_isIdempotentElem_of_rightIdeal_ne_bot`,
  `PaperLib.Ring.IsVonNeumannRegular.exists_corner_ringEquiv_matrix_fin_two`,
  `PaperLib.Ring.IsVonNeumannRegular.isStronglyRegular_of_forall_corner`.
- `PaperLib.Matrix.levitzkiMatrixUnit_single_zmod_two`,
  `PaperLib.Matrix.levitzkiIdempotent_single_zmod_two`,
  `PaperLib.Matrix.not_isReduced_fin_two_zmod_two`,
  `PaperLib.Matrix.exists_isIdempotentElem_of_rightIdeal_ne_bot_fin_two_zmod_two`,
  `PaperLib.Matrix.levitzki_witness_fin_two_zmod_two`.

## Implementation notes

Plain `public section` suffices since all public evaluation lemmas expose the underlying entries
and ring-homomorphism action explicitly.

## References

- J. Levitzki (1945), matrix-unit construction for square-zero elements with idempotent right
  multiples (as presented in Goodearl 1979, Lemma 7.1, and Faith 1967).
- K. R. Goodearl, *Von Neumann Regular Rings*, Monographs and Studies in Mathematics **4**, Pitman,
  London, 1979 (Lemma 7.1).
- T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**, Springer,
  New York, 1999, DOI `10.1007/978-1-4612-0525-8`.
- C. Faith, *Lectures on Injective Modules and Quotient Rings*, Lecture Notes in Mathematics
  **49**, Springer-Verlag, Berlin, 1967, DOI `10.1007/bfb0074319`.
-/

public section

open Ring

namespace PaperLib

/-! ### 1. Nested Idempotent Corners and Corner Nontriviality -/

namespace IsIdempotentElem

section NestedCorner

variable {A : Type*} [NonUnitalSemiring A] {e f : A}

/-- If `e : A` is a nonzero idempotent, then its corner `he.Corner` is nontrivial. -/
theorem nontrivial_corner (he : IsIdempotentElem e) (he0 : e ≠ 0) : Nontrivial he.Corner :=
  he.nontrivial_corner_iff.mpr he0

/-- Canonical ring isomorphism identifying an iterated corner `he'.Corner` inside `hf.Corner`
(where `e' : hf.Corner` satisfies `e'.1 = e`) with the ambient corner `he.Corner`. -/
@[expose]
def cornerCornerRingEquiv (he : IsIdempotentElem e) (hf : IsIdempotentElem f) {e' : hf.Corner}
    (he' : IsIdempotentElem e') (hval : e'.1 = e) :
    he'.Corner ≃+* he.Corner where
  toFun c :=
    ⟨c.1.1, (Subsemigroup.mem_corner_iff he).mpr
      ⟨by rw [← hval]; exact congrArg Subtype.val (he'.mul_corner_val c),
       by rw [← hval]; exact congrArg Subtype.val (he'.corner_val_mul c)⟩⟩
  invFun b :=
    ⟨⟨b.1, (Subsemigroup.mem_corner_iff hf).mpr
      ⟨by
        have hfe : f * e = e := by rw [← hval]; exact hf.mul_corner_val e'
        rw [← he.mul_corner_val b, ← mul_assoc, hfe],
       by
        have hef : e * f = e := by rw [← hval]; exact hf.corner_val_mul e'
        rw [← he.corner_val_mul b, mul_assoc, hef]⟩⟩,
     (Subsemigroup.mem_corner_iff he').mpr
      ⟨Subtype.ext (by change e'.1 * b.1 = b.1; rw [hval]; exact he.mul_corner_val b),
       Subtype.ext (by change b.1 * e'.1 = b.1; rw [hval]; exact he.corner_val_mul b)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Underlying `A`-value of `PaperLib.IsIdempotentElem.cornerCornerRingEquiv`. -/
@[simp, grind =]
theorem val_cornerCornerRingEquiv_apply (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    {e' : hf.Corner} (he' : IsIdempotentElem e') (hval : e'.1 = e) (c : he'.Corner) :
    (cornerCornerRingEquiv he hf he' hval c).1 = c.1.1 :=
  rfl

/-- Underlying `A`-value of the inverse of `PaperLib.IsIdempotentElem.cornerCornerRingEquiv`. -/
@[simp, grind =]
theorem val_cornerCornerRingEquiv_symm_apply (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    {e' : hf.Corner} (he' : IsIdempotentElem e') (hval : e'.1 = e) (b : he.Corner) :
    ((cornerCornerRingEquiv he hf he' hval).symm b).1.1 = b.1 :=
  rfl

end NestedCorner

end IsIdempotentElem

/-! ### 2. Levitzki's $2 \times 2$ Matrix-Unit Construction -/

namespace Ring

section LevitzkiConstruction

variable {R : Type*} [Ring R]

/-- Levitzki's $2 \times 2$ family of elements associated to `a, x : R` (with `e = a * x`):
`e₀₀ = e`, `e₀₁ = e * a`, `e₁₀ = (1 - e) * x * e`, and `e₁₁ = e₁₀ * e₀₁`. -/
@[expose]
def levitzkiMatrixUnit (a x : R) : Fin 2 → Fin 2 → R
  | 0, 0 => a * x
  | 0, 1 => (a * x) * a
  | 1, 0 => (1 - a * x) * x * (a * x)
  | 1, 1 => ((1 - a * x) * x * (a * x)) * ((a * x) * a)

/-- Definitional unfolding of `PaperLib.Ring.levitzkiMatrixUnit`. -/
theorem levitzkiMatrixUnit_def (a x : R) :
    levitzkiMatrixUnit a x = fun
      | (0 : Fin 2), (0 : Fin 2) => a * x
      | 0, 1 => (a * x) * a
      | 1, 0 => (1 - a * x) * x * (a * x)
      | 1, 1 => ((1 - a * x) * x * (a * x)) * ((a * x) * a) :=
  rfl

/-- The `(0, 0)`-entry of `PaperLib.Ring.levitzkiMatrixUnit a x` is `a * x`. -/
@[simp, grind =]
theorem levitzkiMatrixUnit_zero_zero (a x : R) : levitzkiMatrixUnit a x 0 0 = a * x :=
  rfl

/-- The `(0, 1)`-entry of `PaperLib.Ring.levitzkiMatrixUnit a x` is `(a * x) * a`. -/
@[simp, grind =]
theorem levitzkiMatrixUnit_zero_one (a x : R) : levitzkiMatrixUnit a x 0 1 = (a * x) * a :=
  rfl

/-- The `(1, 0)`-entry of `PaperLib.Ring.levitzkiMatrixUnit a x` is
`(1 - a * x) * x * (a * x)`. -/
@[simp, grind =]
theorem levitzkiMatrixUnit_one_zero (a x : R) :
    levitzkiMatrixUnit a x 1 0 = (1 - a * x) * x * (a * x) :=
  rfl

/-- The `(1, 1)`-entry of `PaperLib.Ring.levitzkiMatrixUnit a x` is `e₁₀ * e₀₁`. -/
@[simp, grind =]
theorem levitzkiMatrixUnit_one_one (a x : R) :
    levitzkiMatrixUnit a x 1 1 = ((1 - a * x) * x * (a * x)) * ((a * x) * a) :=
  rfl

/-- The diagonal sum `f = e₀₀ + e₁₁` of Levitzki's $2 \times 2$ family for `a, x : R`. -/
@[expose]
def levitzkiIdempotent (a x : R) : R :=
  levitzkiMatrixUnit a x 0 0 + levitzkiMatrixUnit a x 1 1

/-- Definitional unfolding of `PaperLib.Ring.levitzkiIdempotent`. -/
theorem levitzkiIdempotent_def (a x : R) :
    levitzkiIdempotent a x = levitzkiMatrixUnit a x 0 0 + levitzkiMatrixUnit a x 1 1 :=
  rfl

private lemma mul_idempotent_eq_zero_of_sq_zero {a x : R} (ha2 : a * a = 0) :
    a * (a * x) = 0 := by
  rw [← mul_assoc, ha2, zero_mul]

private lemma levitzki_e01_mul_e10 {a x : R} (ha2 : a * a = 0) (hx : IsIdempotentElem (a * x)) :
    ((a * x) * a) * ((1 - a * x) * x * (a * x)) = a * x := by
  have hae : a * (a * x) = 0 := mul_idempotent_eq_zero_of_sq_zero ha2
  calc
    ((a * x) * a) * ((1 - a * x) * x * (a * x))
        = (a * x) * (a * (1 - a * x)) * x * (a * x) := by simp only [mul_assoc]
    _ = ((a * x) * (a * x)) * (a * x) := by
      rw [mul_sub, mul_one, hae, sub_zero]; simp only [mul_assoc]
    _ = a * x := by rw [hx.eq, hx.eq]

/-- Matched-index multiplication rule `eᵢⱼ * eⱼₗ = eᵢₗ` for `PaperLib.Ring.levitzkiMatrixUnit`
when `a * a = 0` and `IsIdempotentElem (a * x)`. -/
theorem levitzkiMatrixUnit_mul_same {a x : R} (ha2 : a * a = 0)
    (hx : IsIdempotentElem (a * x)) (i j l : Fin 2) :
    levitzkiMatrixUnit a x i j * levitzkiMatrixUnit a x j l = levitzkiMatrixUnit a x i l := by
  have he01_10 : ((a * x) * a) * ((1 - a * x) * x * (a * x)) = a * x :=
    levitzki_e01_mul_e10 ha2 hx
  revert i j l
  simp only [Fin.forall_fin_two, Fin.isValue, levitzkiMatrixUnit_zero_zero,
    levitzkiMatrixUnit_zero_one, levitzkiMatrixUnit_one_zero, levitzkiMatrixUnit_one_one]
  refine ⟨⟨⟨hx.eq, by rw [← mul_assoc, hx.eq]⟩,
    ⟨he01_10, by rw [← mul_assoc, he01_10, ← mul_assoc, hx.eq]⟩⟩,
    ⟨⟨by rw [mul_assoc, hx.eq], trivial⟩, ⟨?_, ?_⟩⟩⟩
  · calc
      ((1 - a * x) * x * (a * x)) * ((a * x) * a) * ((1 - a * x) * x * (a * x))
          = ((1 - a * x) * x * (a * x)) * (((a * x) * a) * ((1 - a * x) * x * (a * x))) :=
        mul_assoc _ _ _
      _ = (1 - a * x) * x * (a * x) := by rw [he01_10, mul_assoc, hx.eq]
  · calc
      ((1 - a * x) * x * (a * x) * (a * x * a)) * ((1 - a * x) * x * (a * x) * (a * x * a))
          = ((1 - a * x) * x * (a * x)) * (((a * x) * a) * ((1 - a * x) * x * (a * x))) *
              ((a * x) * a) := by simp only [mul_assoc]
      _ = (1 - a * x) * x * (a * x) * (a * x * a) := by
        rw [he01_10, mul_assoc ((1 - a * x) * x) (a * x) (a * x), hx.eq]

/-- Off-diagonal annihilation `eᵢⱼ * eₘₗ = 0` (`j ≠ m`) for `PaperLib.Ring.levitzkiMatrixUnit`
when `a * a = 0` and `IsIdempotentElem (a * x)`. -/
theorem levitzkiMatrixUnit_mul_of_ne {a x : R} (ha2 : a * a = 0)
    (hx : IsIdempotentElem (a * x)) (i : Fin 2) {j m : Fin 2} (l : Fin 2) (hjm : j ≠ m) :
    levitzkiMatrixUnit a x i j * levitzkiMatrixUnit a x m l = 0 := by
  have hae : a * (a * x) = 0 := mul_idempotent_eq_zero_of_sq_zero ha2
  have he_1e : (a * x) * ((1 - a * x) * x * (a * x)) = 0 := by
    calc
      (a * x) * ((1 - a * x) * x * (a * x))
          = ((a * x) * (1 - a * x)) * x * (a * x) := by simp only [mul_assoc]
      _ = 0 := by rw [hx.mul_one_sub_self, zero_mul, zero_mul]
  have he01_e : ((a * x) * a) * (a * x) = 0 := by rw [mul_assoc, hae, mul_zero]
  revert i j m l
  simp only [Fin.forall_fin_two, Fin.isValue, levitzkiMatrixUnit_zero_zero,
    levitzkiMatrixUnit_zero_one, levitzkiMatrixUnit_one_zero, levitzkiMatrixUnit_one_one]
  refine ⟨⟨⟨⟨fun h ↦ absurd rfl h, fun h ↦ absurd rfl h⟩,
      ⟨fun _ ↦ he_1e, fun _ ↦ by rw [← mul_assoc, he_1e, zero_mul]⟩⟩,
    ⟨⟨fun _ ↦ he01_e, fun _ ↦ by rw [← mul_assoc, he01_e, zero_mul]⟩,
      ⟨fun h ↦ absurd rfl h, fun h ↦ absurd rfl h⟩⟩⟩,
    ⟨⟨⟨fun h ↦ absurd rfl h, fun h ↦ absurd rfl h⟩, ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩⟩,
      ⟨⟨fun _ ↦ ?_, fun _ ↦ ?_⟩, ⟨fun h ↦ absurd rfl h, fun h ↦ absurd rfl h⟩⟩⟩⟩
  · calc
      ((1 - a * x) * x * (a * x)) * ((1 - a * x) * x * (a * x))
          = (1 - a * x) * x * ((a * x) * ((1 - a * x) * x * (a * x))) := by simp only [mul_assoc]
      _ = 0 := by rw [he_1e, mul_zero]
  · calc
      ((1 - a * x) * x * (a * x)) * (((1 - a * x) * x * (a * x)) * ((a * x) * a))
          = (1 - a * x) * x * ((a * x) * ((1 - a * x) * x * (a * x))) * ((a * x) * a) := by
        simp only [mul_assoc]
      _ = 0 := by rw [he_1e, mul_zero, zero_mul]
  · calc
      ((1 - a * x) * x * (a * x) * (a * x * a)) * (a * x)
          = (1 - a * x) * x * (a * x) * (((a * x) * a) * (a * x)) := by simp only [mul_assoc]
      _ = 0 := by rw [he01_e, mul_zero]
  · calc
      ((1 - a * x) * x * (a * x) * (a * x * a)) * (a * x * a)
          = (1 - a * x) * x * (a * x) * (((a * x) * a) * (a * x)) * a := by simp only [mul_assoc]
      _ = 0 := by rw [he01_e, mul_zero, zero_mul]

/-- When `a * a = 0` and `IsIdempotentElem (a * x)`, `PaperLib.Ring.levitzkiIdempotent a x`
(`e₀₀ + e₁₁`) is an idempotent element of `R`. -/
theorem isIdempotentElem_levitzkiIdempotent {a x : R} (ha2 : a * a = 0)
    (hx : IsIdempotentElem (a * x)) : IsIdempotentElem (levitzkiIdempotent a x) := by
  rw [IsIdempotentElem, levitzkiIdempotent_def, add_mul, mul_add, mul_add,
    levitzkiMatrixUnit_mul_same ha2 hx 0 0 0,
    levitzkiMatrixUnit_mul_of_ne ha2 hx 0 1 (by decide),
    levitzkiMatrixUnit_mul_of_ne ha2 hx 1 0 (by decide),
    levitzkiMatrixUnit_mul_same ha2 hx 1 1 1, add_zero, zero_add]

/-- Every entry `PaperLib.Ring.levitzkiMatrixUnit a x i j` lies in the two-sided ideal generated
by `a`. -/
theorem levitzkiMatrixUnit_mem_twoSidedIdeal_span (a x : R) (i j : Fin 2) :
    levitzkiMatrixUnit a x i j ∈ TwoSidedIdeal.span ({a} : Set R) := by
  have ha_mem : a ∈ TwoSidedIdeal.span ({a} : Set R) := TwoSidedIdeal.subset_span rfl
  have he_mem : a * x ∈ TwoSidedIdeal.span ({a} : Set R) :=
    TwoSidedIdeal.mul_mem_right _ a x ha_mem
  fin_cases i <;> fin_cases j
  · exact he_mem
  · exact TwoSidedIdeal.mul_mem_left _ (a * x) a ha_mem
  · exact TwoSidedIdeal.mul_mem_left _ ((1 - a * x) * x) (a * x) he_mem
  · exact TwoSidedIdeal.mul_mem_left _ ((1 - a * x) * x * (a * x)) ((a * x) * a)
      (TwoSidedIdeal.mul_mem_left _ (a * x) a ha_mem)

/-- The diagonal sum `PaperLib.Ring.levitzkiIdempotent a x` belongs to
`TwoSidedIdeal.span {a}`. -/
theorem levitzkiIdempotent_mem_twoSidedIdeal_span (a x : R) :
    levitzkiIdempotent a x ∈ TwoSidedIdeal.span ({a} : Set R) :=
  add_mem (levitzkiMatrixUnit_mem_twoSidedIdeal_span a x 0 0)
    (levitzkiMatrixUnit_mem_twoSidedIdeal_span a x 1 1)

/-- Every entry of `PaperLib.Ring.levitzkiMatrixUnit a x` belongs to
`Subsemigroup.corner (levitzkiIdempotent a x)` when `a * a = 0` and
`IsIdempotentElem (a * x)`. -/
theorem levitzkiMatrixUnit_mem_corner {a x : R} (ha2 : a * a = 0)
    (hx : IsIdempotentElem (a * x)) (i j : Fin 2) :
    levitzkiMatrixUnit a x i j ∈ Subsemigroup.corner (levitzkiIdempotent a x) := by
  rw [Subsemigroup.mem_corner_iff (isIdempotentElem_levitzkiIdempotent ha2 hx),
    levitzkiIdempotent_def]
  revert i j
  simp only [Fin.forall_fin_two, Fin.isValue]
  refine ⟨⟨⟨by rw [add_mul, levitzkiMatrixUnit_mul_same ha2 hx 0 0 0,
      levitzkiMatrixUnit_mul_of_ne ha2 hx 1 0 (by decide), add_zero],
    by rw [mul_add, levitzkiMatrixUnit_mul_same ha2 hx 0 0 0,
      levitzkiMatrixUnit_mul_of_ne ha2 hx 0 1 (by decide), add_zero]⟩,
    ⟨by rw [add_mul, levitzkiMatrixUnit_mul_same ha2 hx 0 0 1,
      levitzkiMatrixUnit_mul_of_ne ha2 hx 1 1 (by decide), add_zero],
    by rw [mul_add, levitzkiMatrixUnit_mul_of_ne ha2 hx 0 0 (by decide),
      levitzkiMatrixUnit_mul_same ha2 hx 0 1 1, zero_add]⟩⟩,
    ⟨⟨by rw [add_mul, levitzkiMatrixUnit_mul_of_ne ha2 hx 0 0 (by decide),
      levitzkiMatrixUnit_mul_same ha2 hx 1 1 0, zero_add],
    by rw [mul_add, levitzkiMatrixUnit_mul_same ha2 hx 1 0 0,
      levitzkiMatrixUnit_mul_of_ne ha2 hx 1 1 (by decide), add_zero]⟩,
    ⟨by rw [add_mul, levitzkiMatrixUnit_mul_of_ne ha2 hx 0 1 (by decide),
      levitzkiMatrixUnit_mul_same ha2 hx 1 1 1, zero_add],
    by rw [mul_add, levitzkiMatrixUnit_mul_of_ne ha2 hx 1 0 (by decide),
      levitzkiMatrixUnit_mul_same ha2 hx 1 1 1, zero_add]⟩⟩⟩

/-- Levitzki's $2 \times 2$ matrix units viewed inside the corner ring
`(isIdempotentElem_levitzkiIdempotent ha2 hx).Corner` of `f = e₀₀ + e₁₁`. -/
@[expose]
def levitzkiCornerMatrixUnit {a x : R} (ha2 : a * a = 0) (hx : IsIdempotentElem (a * x))
    (i j : Fin 2) : (isIdempotentElem_levitzkiIdempotent ha2 hx).Corner :=
  ⟨levitzkiMatrixUnit a x i j, levitzkiMatrixUnit_mem_corner ha2 hx i j⟩

/-- Underlying `R`-value of `PaperLib.Ring.levitzkiCornerMatrixUnit`. -/
@[simp, grind =]
theorem val_levitzkiCornerMatrixUnit {a x : R} (ha2 : a * a = 0) (hx : IsIdempotentElem (a * x))
    (i j : Fin 2) :
    (levitzkiCornerMatrixUnit ha2 hx i j).1 = levitzkiMatrixUnit a x i j :=
  rfl

/-- `PaperLib.Ring.levitzkiCornerMatrixUnit` forms a complete system of $2 \times 2$ matrix units
inside the corner ring `(isIdempotentElem_levitzkiIdempotent ha2 hx).Corner`. -/
theorem isMatrixUnits_levitzkiCornerMatrixUnit {a x : R} (ha2 : a * a = 0)
    (hx : IsIdempotentElem (a * x)) :
    IsMatrixUnits (levitzkiCornerMatrixUnit ha2 hx) := by
  rw [isMatrixUnits_iff]
  refine ⟨fun i j l ↦ Subtype.ext (levitzkiMatrixUnit_mul_same ha2 hx i j l),
    fun i j m l hjm ↦ Subtype.ext (levitzkiMatrixUnit_mul_of_ne ha2 hx i l hjm), ?_⟩
  apply Subtype.ext
  rw [Fin.sum_univ_two, IsIdempotentElem.Corner.val_add, val_levitzkiCornerMatrixUnit,
    val_levitzkiCornerMatrixUnit, IsIdempotentElem.Corner.val_one, levitzkiIdempotent_def]

/-- Explicit ring isomorphism between the Levitzki corner `(e₀₀ + e₁₁) R (e₀₀ + e₁₁)` and the
$2 \times 2$ matrix ring `Matrix (Fin 2) (Fin 2) hx.Corner` over `T = (a * x) R (a * x)`. -/
@[expose]
def levitzkiCornerRingEquiv {a x : R} (ha2 : a * a = 0) (hx : IsIdempotentElem (a * x)) :
    (isIdempotentElem_levitzkiIdempotent ha2 hx).Corner ≃+* Matrix (Fin 2) (Fin 2) hx.Corner :=
  ((isMatrixUnits_levitzkiCornerMatrixUnit ha2 hx).ringEquivMatrixCorner 0).trans
    ((IsIdempotentElem.cornerCornerRingEquiv hx (isIdempotentElem_levitzkiIdempotent ha2 hx)
      ((isMatrixUnits_levitzkiCornerMatrixUnit ha2 hx).isIdempotentElem_diag 0) rfl).mapMatrix)

/-- Entrywise evaluation of `PaperLib.Ring.levitzkiCornerRingEquiv` in `R`. -/
@[simp, grind =]
theorem val_levitzkiCornerRingEquiv_apply {a x : R} (ha2 : a * a = 0)
    (hx : IsIdempotentElem (a * x))
    (c : (isIdempotentElem_levitzkiIdempotent ha2 hx).Corner) (i j : Fin 2) :
    (levitzkiCornerRingEquiv ha2 hx c i j).1 =
      levitzkiMatrixUnit a x 0 i * c.1 * levitzkiMatrixUnit a x j 0 :=
  rfl

end LevitzkiConstruction

/-! ### 3. Levitzki's Matrix-Unit Theorem and Von Neumann Regular Corollaries -/

section LevitzkiTheorem

variable {R : Type*} [Ring R]

/-- **Levitzki's matrix-unit lemma (elementwise form)**: if `a, x : R` satisfy `a * a = 0`,
`IsIdempotentElem (a * x)`, and `a * x ≠ 0`, then `T = hx.Corner` (`(a * x) R (a * x)`) is a
nontrivial ring and there exists an idempotent `f : R` such that `f ∈ TwoSidedIdeal.span {a}` and
`hf.Corner ≃+* Matrix (Fin 2) (Fin 2) hx.Corner`. -/
theorem exists_isIdempotentElem_corner_ringEquiv_matrix_fin_two {a x : R} (ha2 : a * a = 0)
    (hx : IsIdempotentElem (a * x)) (hne : a * x ≠ 0) :
    ∃ (f : R) (hf : IsIdempotentElem f),
      Nontrivial hx.Corner ∧
        Nonempty (hf.Corner ≃+* Matrix (Fin 2) (Fin 2) hx.Corner) ∧
        f ∈ TwoSidedIdeal.span ({a} : Set R) :=
  ⟨levitzkiIdempotent a x, isIdempotentElem_levitzkiIdempotent ha2 hx,
    IsIdempotentElem.nontrivial_corner hx hne, ⟨levitzkiCornerRingEquiv ha2 hx⟩,
    levitzkiIdempotent_mem_twoSidedIdeal_span a x⟩

private lemma exists_ne_zero_and_mul_self_eq_zero_of_not_isReduced (hred : ¬ IsReduced R) :
    ∃ a : R, a ≠ 0 ∧ a * a = 0 := by
  rw [isReduced_iff] at hred
  push Not at hred
  obtain ⟨b, ⟨n, hbn⟩, hb0⟩ := hred
  have hstep : ∀ m : ℕ, ∀ c : R, c ^ m = 0 → c ≠ 0 → ∃ a : R, a ≠ 0 ∧ a * a = 0 := by
    intro m
    induction m with
    | zero =>
      intro c hc0 hcne
      rw [pow_zero] at hc0
      exact absurd (by rw [← mul_one c, hc0, mul_zero]) hcne
    | succ m ih =>
      cases m with
      | zero =>
        intro c hc1 hcne
        rw [pow_one] at hc1
        exact absurd hc1 hcne
      | succ k =>
        intro c hck hcne
        by_cases hprev : c ^ (k + 1) = 0
        · exact ih c hprev hcne
        · refine ⟨c ^ (k + 1), hprev, ?_⟩
          rw [← pow_add, show (k + 1) + (k + 1) = (k + 2) + k by omega, pow_add, hck, zero_mul]
  exact hstep n b hbn hb0

/-- **Levitzki's theorem for non-reduced rings with idempotent-rich right ideals**: if `R` is not
reduced and every nonzero right ideal (`I : Ideal Rᵐᵒᵖ`) contains a nonzero idempotent, then `R`
admits a nonzero square-zero element `a : R` and idempotents `e, f : R` with `Nontrivial he.Corner`,
`Nonempty (hf.Corner ≃+* Matrix (Fin 2) (Fin 2) he.Corner)`, and `f ∈ TwoSidedIdeal.span {a}`. -/
theorem exists_isIdempotentElem_corner_ringEquiv_matrix_fin_two_of_not_isReduced
    (hred : ¬ IsReduced R)
    (hidem : ∀ I : Ideal Rᵐᵒᵖ, I ≠ ⊥ → ∃ e ∈ I, IsIdempotentElem e ∧ e ≠ 0) :
    ∃ (a e f : R) (he : IsIdempotentElem e) (hf : IsIdempotentElem f),
      a ≠ 0 ∧ a * a = 0 ∧ Nontrivial he.Corner ∧
        Nonempty (hf.Corner ≃+* Matrix (Fin 2) (Fin 2) he.Corner) ∧
        f ∈ TwoSidedIdeal.span ({a} : Set R) := by
  obtain ⟨a, ha0, ha2⟩ := exists_ne_zero_and_mul_self_eq_zero_of_not_isReduced hred
  let I : Ideal Rᵐᵒᵖ := Ideal.span ({MulOpposite.op a} : Set Rᵐᵒᵖ)
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    have hmem : MulOpposite.op a ∈ I := Ideal.mem_span_singleton_self _
    rw [hbot, Submodule.mem_bot] at hmem
    exact ha0 (MulOpposite.op_injective hmem)
  obtain ⟨e_op, he_mem, he_idem, he_ne⟩ := hidem I hI_ne_bot
  obtain ⟨x_op, hx_eq⟩ := Ideal.mem_span_singleton'.mp he_mem
  let x : R := x_op.unop
  have hax_eq : a * x = e_op.unop := by
    have := congrArg MulOpposite.unop hx_eq
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using this
  have hx_idem : IsIdempotentElem (a * x) := by
    rw [hax_eq, IsIdempotentElem, ← MulOpposite.unop_mul, he_idem.eq]
  have hx_ne : a * x ≠ 0 := by
    rw [hax_eq]
    exact fun h0 ↦ he_ne (MulOpposite.unop_injective h0)
  obtain ⟨f, hf, hnt, hmat, hf_mem⟩ :=
    exists_isIdempotentElem_corner_ringEquiv_matrix_fin_two ha2 hx_idem hx_ne
  exact ⟨a, a * x, f, hx_idem, hf, ha0, ha2, hnt, hmat, hf_mem⟩

/-- In a von Neumann regular ring `R`, every nonzero right ideal (`I : Ideal Rᵐᵒᵖ`) contains a
nonzero idempotent. -/
theorem IsVonNeumannRegular.exists_isIdempotentElem_of_rightIdeal_ne_bot [IsVonNeumannRegular R]
    {I : Ideal Rᵐᵒᵖ} (hI : I ≠ ⊥) :
    ∃ e ∈ I, IsIdempotentElem e ∧ e ≠ 0 := by
  rw [Submodule.ne_bot_iff] at hI
  obtain ⟨y, hyI, hy0⟩ := hI
  obtain ⟨x, hx⟩ := IsVonNeumannRegular.exists_mul_self y
  refine ⟨x * y, I.mul_mem_left x hyI, ?_, ?_⟩
  · rw [IsIdempotentElem, mul_assoc x y (x * y), ← mul_assoc y x y, hx]
  · intro hxy0
    apply hy0
    calc
      y = y * (x * y) := ((mul_assoc y x y).symm.trans hx).symm
      _ = 0 := by rw [hxy0, mul_zero]

/-- **Kaplansky–Levitzki theorem for non-reduced von Neumann regular rings**: if `R` is von Neumann
regular and not reduced, then `R` contains idempotents `e, f : R` with `he.Corner` nontrivial and
`hf.Corner ≃+* Matrix (Fin 2) (Fin 2) he.Corner`. -/
theorem IsVonNeumannRegular.exists_corner_ringEquiv_matrix_fin_two [IsVonNeumannRegular R]
    (hred : ¬ IsReduced R) :
    ∃ (e f : R) (he : IsIdempotentElem e) (hf : IsIdempotentElem f),
      Nontrivial he.Corner ∧ Nonempty (hf.Corner ≃+* Matrix (Fin 2) (Fin 2) he.Corner) := by
  obtain ⟨_, e, f, he, hf, _, _, hnt, hmat, _⟩ :=
    exists_isIdempotentElem_corner_ringEquiv_matrix_fin_two_of_not_isReduced hred
      fun _ ↦ IsVonNeumannRegular.exists_isIdempotentElem_of_rightIdeal_ne_bot
  exact ⟨e, f, he, hf, hnt, hmat⟩

/-- Contrapositive Kaplansky–Levitzki criterion: a von Neumann regular ring admitting no idempotent
corner isomorphic to `Matrix (Fin 2) (Fin 2) T` over a nontrivial corner `T` is strongly regular. -/
theorem IsVonNeumannRegular.isStronglyRegular_of_forall_corner [IsVonNeumannRegular R]
    (hno : ∀ (e f : R) (he : IsIdempotentElem e) (hf : IsIdempotentElem f),
      Nontrivial he.Corner → IsEmpty (hf.Corner ≃+* Matrix (Fin 2) (Fin 2) he.Corner)) :
    IsStronglyRegular R := by
  have hred : IsReduced R := by
    by_contra hnot_red
    obtain ⟨e, f, he, hf, hnt, ⟨φ⟩⟩ :=
      IsVonNeumannRegular.exists_corner_ringEquiv_matrix_fin_two hnot_red
    exact (hno e f he hf hnt).false φ
  exact isStronglyRegular_iff_isVonNeumannRegular_and_isReduced.mpr ⟨inferInstance, hred⟩

end LevitzkiTheorem

end Ring

/-! ### 4. Concrete Witness on `Matrix (Fin 2) (Fin 2) (ZMod 2)` -/

namespace Matrix

/-- For `a = Matrix.single 0 1 1` and `x = Matrix.single 1 0 1` in
`Matrix (Fin 2) (Fin 2) (ZMod 2)`, `PaperLib.Ring.levitzkiMatrixUnit a x` recovers the standard
elementary matrix units `Matrix.single i j 1`. -/
theorem levitzkiMatrixUnit_single_zmod_two (i j : Fin 2) :
    Ring.levitzkiMatrixUnit
      (Matrix.single 0 1 (1 : ZMod 2)) (Matrix.single 1 0 (1 : ZMod 2)) i j =
      Matrix.single i j (1 : ZMod 2) := by
  have h00 : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 2) *
      Matrix.single 1 0 1 = Matrix.single 0 0 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  have h01 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2) *
      Matrix.single 0 1 1 = Matrix.single 0 1 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  have h1_eq : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) - Matrix.single 0 0 1 =
      Matrix.single 1 1 1 := by
    have hsum : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2) + Matrix.single 1 1 1 = 1 := by
      rw [← Fin.sum_univ_two fun k ↦ Matrix.single k k (1 : ZMod 2), Matrix.sum_single_one]
    exact sub_eq_of_eq_add' hsum.symm
  have h10 : (1 - Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2)) *
      Matrix.single 1 0 1 * Matrix.single 0 0 1 = Matrix.single 1 0 1 := by
    rw [h1_eq, Matrix.single_mul_single_same, mul_one, Matrix.single_mul_single_same, mul_one]
  have h11 : Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ZMod 2) *
      Matrix.single 0 1 1 = Matrix.single 1 1 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  revert i j
  simp only [Fin.forall_fin_two, Fin.isValue, Ring.levitzkiMatrixUnit_zero_zero,
    Ring.levitzkiMatrixUnit_zero_one, Ring.levitzkiMatrixUnit_one_zero,
    Ring.levitzkiMatrixUnit_one_one, h00, h01, h10, h11, and_self]

/-- For `a = Matrix.single 0 1 1` and `x = Matrix.single 1 0 1` in
`Matrix (Fin 2) (Fin 2) (ZMod 2)`, `PaperLib.Ring.levitzkiIdempotent a x` equals the identity
matrix `1`. -/
theorem levitzkiIdempotent_single_zmod_two :
    Ring.levitzkiIdempotent
      (Matrix.single 0 1 (1 : ZMod 2)) (Matrix.single 1 0 (1 : ZMod 2)) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  rw [Ring.levitzkiIdempotent_def, levitzkiMatrixUnit_single_zmod_two,
    levitzkiMatrixUnit_single_zmod_two, ← Fin.sum_univ_two fun k ↦ Matrix.single k k (1 : ZMod 2),
    Matrix.sum_single_one]

/-- `Matrix (Fin 2) (Fin 2) (ZMod 2)` is not reduced (`Matrix.single 0 1 1` is nonzero with square
`0`). -/
theorem not_isReduced_fin_two_zmod_two : ¬ IsReduced (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  intro hred
  let a : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
  have ha2 : a ^ 2 = 0 := by
    rw [sq]; dsimp [a]
    rw [Matrix.single_mul_single_of_ne (h := (by decide : (1 : Fin 2) ≠ 0))]
  have ha0 : a = 0 := hred.eq_zero a ⟨2, ha2⟩
  have h01 := congrFun (congrFun ha0 0) 1
  simp [a] at h01

/-- Every nonzero right ideal of `Matrix (Fin 2) (Fin 2) (ZMod 2)` contains a nonzero idempotent. -/
theorem exists_isIdempotentElem_of_rightIdeal_ne_bot_fin_two_zmod_two
    {I : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 2))ᵐᵒᵖ} (hI : I ≠ ⊥) :
    ∃ e ∈ I, IsIdempotentElem e ∧ e ≠ 0 :=
  Ring.IsVonNeumannRegular.exists_isIdempotentElem_of_rightIdeal_ne_bot hI

/-- Joint non-vacuity witness for Levitzki's theorem on `Matrix (Fin 2) (Fin 2) (ZMod 2)`:
`Matrix (Fin 2) (Fin 2) (ZMod 2)` is nontrivial, unit-regular (so every nonzero right ideal contains
a nonzero idempotent), and not reduced, and admits explicit square-zero `a = E₀₁` and `x = E₁₀`
producing a nontrivial corner `T = hx.Corner` and an idempotent `f = 1 ∈ TwoSidedIdeal.span {a}`
with `hf.Corner ≃+* Matrix (Fin 2) (Fin 2) T`. -/
theorem levitzki_witness_fin_two_zmod_two :
    Nontrivial (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      ¬ IsReduced (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      (∀ I : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 2))ᵐᵒᵖ, I ≠ ⊥ →
        ∃ e ∈ I, IsIdempotentElem e ∧ e ≠ 0) ∧
      ∃ (a e f : Matrix (Fin 2) (Fin 2) (ZMod 2))
        (he : IsIdempotentElem e) (hf : IsIdempotentElem f),
        a ≠ 0 ∧ a * a = 0 ∧ Nontrivial he.Corner ∧
          Nonempty (hf.Corner ≃+* Matrix (Fin 2) (Fin 2) he.Corner) ∧
          f ∈ TwoSidedIdeal.span ({a} : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) :=
  ⟨inferInstance, not_isReduced_fin_two_zmod_two,
    fun _ ↦ exists_isIdempotentElem_of_rightIdeal_ne_bot_fin_two_zmod_two,
    Ring.exists_isIdempotentElem_corner_ringEquiv_matrix_fin_two_of_not_isReduced
      not_isReduced_fin_two_zmod_two
      fun _ ↦ exists_isIdempotentElem_of_rightIdeal_ne_bot_fin_two_zmod_two⟩

end Matrix

end PaperLib
