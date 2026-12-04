/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.RingTheory.Idempotents.Peirce
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import PaperLib.RingTheory.Idempotents.Equivalence
import PaperLib.RingTheory.Nilpotent.NilpotencyClass
import PaperLib.RingTheory.TwoSidedIdeal.Prime
import TauCeti.RingTheory.Idempotents.Jacobson
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Levitzki's Nilpotent-Element-to-Matrix-Unit Corner Theorem

We formalize Levitzki's nilpotent-element-to-matrix-unit corner extraction theorem for rings with
zero Jacobson radical whose nonzero right ideals contain nonzero idempotents, proved under standard
Lean axioms:

1. **Right-ideal idempotent extraction (`PaperLib.Ring.exists_isIdempotentElem_rightIdeal_iff`)**:
   a semiring `R` has a nonzero idempotent in every nonzero right ideal (`Ideal Rᵐᵒᵖ`) if and only
   if every nonzero `x : R` admits `r : R` such that `x * r` is a nonzero idempotent
   (`PaperLib.Ring.exists_isIdempotentElem_mul_ne_zero`). Over a ring `R`, this right-ideal
   condition forces `Ring.jacobson R = ⊥`
   (`PaperLib.Ring.jacobson_eq_bot_of_exists_isIdempotentElem_rightIdeal`), and conversely under
   `Ring.jacobson R = ⊥` it follows from every non-nil right ideal containing a nonzero idempotent
   (`PaperLib.Ring.exists_isIdempotentElem_rightIdeal_of_nonNil`).
2. **Levitzki's matrix-unit corner extraction
   (`PaperLib.Ring.exists_isMatrixUnits_corner_of_isNilpotent`,
   `PaperLib.Ring.exists_corner_ringEquiv_matrix_of_isNilpotent`)**: given
   `hJ : Ring.jacobson R = ⊥`, `hRight`, `n ≥ 2`, and `a : R` with `a ^ n = 0` and
   `a ^ (n - 1) ≠ 0`, we extract nonzero idempotents `e₀, e : R` with
   `e ∈ TwoSidedIdeal.span {a}`, a system of `n × n` matrix units
   `E : Fin n → Fin n → he.Corner`, an isomorphism `(hE.isIdempotentElem_diag i₀).Corner ≃+*
   he₀.Corner` via `IsIdempotentElem.cornerRingEquivOfMul`, and an isomorphism
   `he.Corner ≃+* Matrix (Fin n) (Fin n) he₀.Corner` via `Ring.IsMatrixUnits.ringEquivMatrixCorner`
   composed with `RingEquiv.mapMatrix`.
3. **Finite matrix rings over division rings**:
   `PaperLib.Ring.exists_isIdempotentElem_rightIdeal_matrix` establishes the right-ideal idempotent
   property for `Matrix ι ι D` over any division ring `D` and finite `ι`.

## Main definitions

* `PaperLib.IsIdempotentElem.nestedCornerRingEquiv`: canonical ring isomorphism between a nested
  corner inside `he.Corner` and the ambient corner inside `R`.

## Main results

* `PaperLib.Ring.exists_isIdempotentElem_mul_ne_zero`,
  `PaperLib.Ring.exists_isIdempotentElem_rightIdeal_iff`,
  `PaperLib.Ring.jacobson_eq_bot_of_exists_isIdempotentElem_rightIdeal`,
  `PaperLib.Ring.exists_isIdempotentElem_rightIdeal_of_nonNil`.
* `PaperLib.IsIdempotentElem.nestedCornerRingEquiv_def`,
  `PaperLib.IsIdempotentElem.val_nestedCornerRingEquiv_apply`,
  `PaperLib.IsIdempotentElem.val_nestedCornerRingEquiv_symm_apply`.
* `PaperLib.Ring.exists_isMatrixUnits_corner_of_isNilpotent`,
  `PaperLib.Ring.exists_corner_ringEquiv_matrix_of_isNilpotent`,
  `PaperLib.Ring.exists_isIdempotentElem_rightIdeal_matrix`.

## References

* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics, Springer, 1999,
  ISBN `9781461268024`, doi:10.1007/978-1-4612-0525-8.
* T. Y. Lam, *A First Course in Noncommutative Rings*, Graduate Texts in Mathematics, Springer,
  2001, ISBN `9780387953250`, doi:10.1007/978-1-4419-8616-0.
* Nathan Jacobson, *Structure of Rings*, American Mathematical Society, vol. 37, 1956,
  Zbl `0073.02002`.
* W. K. Nicholson, *Lifting Idempotents and Exchange Rings*, Transactions of the American
  Mathematical Society, vol. 229, pp. 269--278, 1977, doi:10.1090/s0002-9947-1977-0439876-2.
-/

public section

universe u

namespace PaperLib

/-! ### 1. Right-Ideal Idempotent Extraction and Jacobson-Radical Equivalence -/

namespace Ring

section RightIdeal

/-- If every nonzero right ideal (`Ideal Rᵐᵒᵖ`) of a semiring `R` contains a nonzero idempotent,
then every nonzero `x : R` has a right multiple `x * r` that is a nonzero idempotent. -/
theorem exists_isIdempotentElem_mul_ne_zero {R : Type*} [Semiring R]
    (hRight : ∀ I : Ideal Rᵐᵒᵖ, I ≠ ⊥ →
      ∃ e : R, MulOpposite.op e ∈ I ∧ IsIdempotentElem e ∧ e ≠ 0)
    {x : R} (hx : x ≠ 0) : ∃ r : R, IsIdempotentElem (x * r) ∧ x * r ≠ 0 := by
  let I : Ideal Rᵐᵒᵖ := Ideal.span {MulOpposite.op x}
  have hI : I ≠ ⊥ := by
    intro hbot
    have hmem : MulOpposite.op x ∈ (⊥ : Ideal Rᵐᵒᵖ) := hbot ▸ Ideal.mem_span_singleton_self _
    exact hx (MulOpposite.op_injective (Ideal.mem_bot.mp hmem))
  obtain ⟨e, heI, he_idem, he_ne⟩ := hRight I hI
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp heI
  refine ⟨MulOpposite.unop s, ?_⟩
  have hxr : x * MulOpposite.unop s = e := MulOpposite.op_injective <| by
    rw [MulOpposite.op_mul, MulOpposite.op_unop, hs]
  exact hxr ▸ ⟨he_idem, he_ne⟩

/-- Every nonzero right ideal (`Ideal Rᵐᵒᵖ`) of a semiring `R` contains a nonzero idempotent if and
only if every nonzero `x : R` admits `r : R` with `x * r` a nonzero idempotent. -/
theorem exists_isIdempotentElem_rightIdeal_iff {R : Type*} [Semiring R] :
    (∀ I : Ideal Rᵐᵒᵖ, I ≠ ⊥ →
      ∃ e : R, MulOpposite.op e ∈ I ∧ IsIdempotentElem e ∧ e ≠ 0) ↔
    (∀ x : R, x ≠ 0 → ∃ r : R, IsIdempotentElem (x * r) ∧ x * r ≠ 0) := by
  refine ⟨fun hRight _ hx ↦ exists_isIdempotentElem_mul_ne_zero hRight hx, fun hmul I hI ↦ ?_⟩
  obtain ⟨y, hyI, hy0⟩ : ∃ y ∈ I, y ≠ 0 := by
    by_contra! hall
    exact hI (eq_bot_iff.mpr fun y hy ↦ Ideal.mem_bot.mpr (hall y hy))
  have hx0 : MulOpposite.unop y ≠ 0 := fun h ↦ hy0 (MulOpposite.unop_injective h)
  obtain ⟨r, hidem, hne⟩ := hmul (MulOpposite.unop y) hx0
  refine ⟨MulOpposite.unop y * r, ?_, hidem, hne⟩
  rw [MulOpposite.op_mul]
  exact I.mul_mem_left (MulOpposite.op r) (by simpa using hyI)

/-- If every nonzero right ideal (`Ideal Rᵐᵒᵖ`) of a ring `R` contains a nonzero idempotent, then
the Jacobson radical `Ring.jacobson R` vanishes. -/
theorem jacobson_eq_bot_of_exists_isIdempotentElem_rightIdeal {R : Type*} [Ring R]
    (hRight : ∀ I : Ideal Rᵐᵒᵖ, I ≠ ⊥ →
      ∃ e : R, MulOpposite.op e ∈ I ∧ IsIdempotentElem e ∧ e ≠ 0) :
    Ring.jacobson R = ⊥ := by
  by_contra hne
  have hJop : Ring.jacobson Rᵐᵒᵖ ≠ ⊥ := by
    intro hbot
    apply hne
    rw [eq_bot_iff]
    intro x hx
    have hop : MulOpposite.op x ∈ Ring.jacobson Rᵐᵒᵖ :=
      TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hx
    rw [hbot] at hop
    exact Ideal.mem_bot.mpr (MulOpposite.op_injective (Ideal.mem_bot.mp hop))
  obtain ⟨e, heJ, he_idem, he_ne⟩ := hRight (Ring.jacobson Rᵐᵒᵖ) hJop
  have heR : e ∈ Ideal.jacobson (⊥ : Ideal R) := by
    rw [Ideal.jacobson_bot]
    exact TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp heJ
  exact he_ne (he_idem.eq_zero_of_mem_jacobson_bot heR)

/-- In a ring `R` with `Ring.jacobson R = ⊥`, if every non-nil right ideal (`Ideal Rᵐᵒᵖ`) contains
a nonzero idempotent, then every nonzero right ideal contains a nonzero idempotent. -/
theorem exists_isIdempotentElem_rightIdeal_of_nonNil {R : Type*} [Ring R]
    (hJ : Ring.jacobson R = ⊥)
    (hNonNil : ∀ I : Ideal Rᵐᵒᵖ, (∃ x ∈ I, ¬ IsNilpotent x) →
      ∃ e : R, MulOpposite.op e ∈ I ∧ IsIdempotentElem e ∧ e ≠ 0) :
    ∀ I : Ideal Rᵐᵒᵖ, I ≠ ⊥ →
      ∃ e : R, MulOpposite.op e ∈ I ∧ IsIdempotentElem e ∧ e ≠ 0 := by
  intro I hI
  refine hNonNil I ?_
  by_contra! hnil
  have hle : I ≤ Ring.jacobson Rᵐᵒᵖ := fun x hx ↦
    TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ hnil (y * x) (I.mul_mem_left y hx)
  apply hI
  rw [eq_bot_iff]
  intro x hx
  have hxJ : x.unop ∈ Ring.jacobson R :=
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (by simpa using hle hx)
  rw [hJ] at hxJ
  exact Ideal.mem_bot.mpr (MulOpposite.unop_injective (Ideal.mem_bot.mp hxJ))

end RightIdeal

end Ring

/-! ### 2. Nested Corner Identification -/

namespace IsIdempotentElem

/-- Given an idempotent `e : R` and an idempotent `f : he.Corner`, the nested corner `hf.Corner`
inside `he.Corner` is canonically ring-isomorphic to the ambient corner of `f.1` inside `R`. -/
def nestedCornerRingEquiv {R : Type*} [NonUnitalSemiring R] {e : R} {he : IsIdempotentElem e}
    {f : he.Corner} (hf : IsIdempotentElem f) :
    hf.Corner ≃+* (show IsIdempotentElem f.1 from congrArg Subtype.val hf.eq).Corner where
  toFun x := ⟨x.1.1, (Subsemigroup.mem_corner_iff (congrArg Subtype.val hf.eq)).mpr
    ⟨congrArg Subtype.val (hf.mul_corner_val x), congrArg Subtype.val (hf.corner_val_mul x)⟩⟩
  invFun y :=
    let hy : f.1 * y.1 = y.1 ∧ y.1 * f.1 = y.1 :=
      (Subsemigroup.mem_corner_iff (congrArg Subtype.val hf.eq)).mp y.2
    let hyCorner : y.1 ∈ Subsemigroup.corner e := (Subsemigroup.mem_corner_iff he).mpr
      ⟨by calc e * y.1 = e * (f.1 * y.1) := by rw [hy.1]
            _ = (e * f.1) * y.1 := by rw [mul_assoc]
            _ = f.1 * y.1 := by rw [he.mul_corner_val f]
            _ = y.1 := hy.1,
       by calc y.1 * e = (y.1 * f.1) * e := by rw [hy.2]
            _ = y.1 * (f.1 * e) := by rw [mul_assoc]
            _ = y.1 * f.1 := by rw [he.corner_val_mul f]
            _ = y.1 := hy.2⟩
    ⟨⟨y.1, hyCorner⟩, (Subsemigroup.mem_corner_iff hf).mpr ⟨Subtype.ext hy.1, Subtype.ext hy.2⟩⟩
  left_inv x := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `PaperLib.IsIdempotentElem.nestedCornerRingEquiv`. -/
theorem nestedCornerRingEquiv_def {R : Type*} [NonUnitalSemiring R] {e : R}
    {he : IsIdempotentElem e} {f : he.Corner} (hf : IsIdempotentElem f) (x : hf.Corner) :
    (nestedCornerRingEquiv hf x).1 = x.1.1 := by rfl

/-- Underlying ambient element of `PaperLib.IsIdempotentElem.nestedCornerRingEquiv`. -/
@[simp, grind =]
theorem val_nestedCornerRingEquiv_apply {R : Type*} [NonUnitalSemiring R] {e : R}
    {he : IsIdempotentElem e} {f : he.Corner} (hf : IsIdempotentElem f) (x : hf.Corner) :
    (nestedCornerRingEquiv hf x).1 = x.1.1 := by rfl

/-- Underlying ambient element of the inverse of
`PaperLib.IsIdempotentElem.nestedCornerRingEquiv`. -/
@[simp, grind =]
theorem val_nestedCornerRingEquiv_symm_apply {R : Type*} [NonUnitalSemiring R] {e : R}
    {he : IsIdempotentElem e} {f : he.Corner} (hf : IsIdempotentElem f)
    (y : (show IsIdempotentElem f.1 from congrArg Subtype.val hf.eq).Corner) :
    ((nestedCornerRingEquiv hf).symm y).1.1 = y.1 := by rfl

end IsIdempotentElem

/-! ### 3. Levitzki's Nilpotent-Element-to-Matrix-Unit Corner Extraction -/

namespace Ring

section LevitzkiProof

private def levitzkiU {R : Type*} [Ring R] (a r e₀ : R) (n i : ℕ) : R :=
  a ^ (n - 1 - i) * r * e₀

private def levitzkiV {R : Type*} [Ring R] (a e₀ : R) (i : ℕ) : R :=
  e₀ * a ^ i

private def levitzkiPartialSum {R : Type*} [Ring R] (a r e₀ : R) (n : ℕ) : ℕ → R
  | 0 => 0
  | k + 1 =>
    levitzkiPartialSum a r e₀ n k +
      (1 - levitzkiPartialSum a r e₀ n k) * levitzkiU a r e₀ n k * levitzkiV a e₀ k

private def levitzkiU' {R : Type*} [Ring R] (a r e₀ : R) (n k : ℕ) : R :=
  (1 - levitzkiPartialSum a r e₀ n k) * levitzkiU a r e₀ n k

private def levitzkiDiag {R : Type*} [Ring R] (a r e₀ : R) (n k : ℕ) : R :=
  levitzkiU' a r e₀ n k * levitzkiV a e₀ k

private def levitzkiUnit {R : Type*} [Ring R] (a r e₀ : R) (n i j : ℕ) : R :=
  levitzkiU' a r e₀ n i * levitzkiV a e₀ j

private theorem levitzkiPartialSum_eq_sum {R : Type*} [Ring R] (a r e₀ : R) (n k : ℕ) :
    levitzkiPartialSum a r e₀ n k = ∑ m ∈ Finset.range k, levitzkiDiag a r e₀ n m := by
  induction k with
  | zero => simp [levitzkiPartialSum]
  | succ k ih =>
    rw [Finset.sum_range_succ, levitzkiPartialSum, levitzkiDiag, levitzkiU', ih]

private theorem levitzkiU_mul_e₀ {R : Type*} [Ring R] (a r e₀ : R) (he₀ : IsIdempotentElem e₀)
    (n i : ℕ) : levitzkiU a r e₀ n i * e₀ = levitzkiU a r e₀ n i := by
  simp only [levitzkiU, mul_assoc, he₀.eq]

private theorem e₀_mul_levitzkiV {R : Type*} [Ring R] (a e₀ : R) (he₀ : IsIdempotentElem e₀)
    (i : ℕ) : e₀ * levitzkiV a e₀ i = levitzkiV a e₀ i := by
  simp only [levitzkiV, ← mul_assoc, he₀.eq]

private theorem levitzkiU'_mul_e₀ {R : Type*} [Ring R] (a r e₀ : R) (he₀ : IsIdempotentElem e₀)
    (n i : ℕ) : levitzkiU' a r e₀ n i * e₀ = levitzkiU' a r e₀ n i := by
  rw [levitzkiU', mul_assoc, levitzkiU_mul_e₀ a r e₀ he₀ n i]

private theorem levitzkiV_mul_levitzkiU {R : Type*} [Ring R] {a r e₀ : R} {n : ℕ}
    (he₀ : IsIdempotentElem e₀) (har : a ^ (n - 1) * r = e₀) (han : a ^ n = 0)
    {i j : ℕ} (hi : i < n) (hij : i ≤ j) :
    levitzkiV a e₀ j * levitzkiU a r e₀ n i = if j = i then e₀ else 0 := by
  rw [levitzkiV, levitzkiU]
  have hmul : e₀ * a ^ j * (a ^ (n - 1 - i) * r * e₀) =
      e₀ * (a ^ (j + (n - 1 - i)) * r) * e₀ := by
    simp only [mul_assoc, pow_add]
  rw [hmul]
  split_ifs with hji
  · rw [hji]
    have hexp : i + (n - 1 - i) = n - 1 := by omega
    rw [hexp, har, he₀.eq, he₀.eq]
  · have hle : n ≤ j + (n - 1 - i) := by omega
    have hpow : a ^ (j + (n - 1 - i)) = 0 := by
      rw [← Nat.add_sub_cancel' hle, pow_add, han, zero_mul]
    rw [hpow, zero_mul, mul_zero, zero_mul]

private theorem levitzkiV_mul_levitzkiU'_and_diag {R : Type*} [Ring R] {a r e₀ : R} {n : ℕ}
    (he₀ : IsIdempotentElem e₀) (har : a ^ (n - 1) * r = e₀) (han : a ^ n = 0) :
    ∀ k < n, ∀ j < n,
      levitzkiV a e₀ j * levitzkiU' a r e₀ n k = (if j = k then e₀ else 0) ∧
      levitzkiV a e₀ j * levitzkiDiag a r e₀ n k = (if j = k then levitzkiV a e₀ k else 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk j hj
    have hsum : levitzkiV a e₀ j * levitzkiPartialSum a r e₀ n k =
        ∑ m ∈ Finset.range k, if j = m then levitzkiV a e₀ m else 0 := by
      rw [levitzkiPartialSum_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < k := Finset.mem_range.mp hm
      exact (ih m hm_lt (hm_lt.trans hk) j hj).2
    by_cases hjk : j < k
    · have hps : levitzkiV a e₀ j * levitzkiPartialSum a r e₀ n k = levitzkiV a e₀ j := by
        rw [hsum, Finset.sum_eq_single j (fun m _ hmj ↦ by simp [hmj.symm])
          (fun h ↦ absurd (Finset.mem_range.mpr hjk) h)]
        simp
      have hs : levitzkiV a e₀ j * (1 - levitzkiPartialSum a r e₀ n k) = 0 := by
        rw [mul_sub, mul_one, hps, sub_self]
      have hu' : levitzkiV a e₀ j * levitzkiU' a r e₀ n k = 0 := by
        rw [levitzkiU', ← mul_assoc, hs, zero_mul]
      have hdiag : levitzkiV a e₀ j * levitzkiDiag a r e₀ n k = 0 := by
        rw [levitzkiDiag, ← mul_assoc, hu', zero_mul]
      simp [hjk.ne, hu', hdiag]
    · have hkj : k ≤ j := Nat.le_of_not_lt hjk
      have hps : levitzkiV a e₀ j * levitzkiPartialSum a r e₀ n k = 0 := by
        rw [hsum]
        exact Finset.sum_eq_zero fun m hm ↦ by
          have hm_lt : m < k := Finset.mem_range.mp hm
          simp [show j ≠ m by omega]
      have hs : levitzkiV a e₀ j * (1 - levitzkiPartialSum a r e₀ n k) = levitzkiV a e₀ j := by
        rw [mul_sub, mul_one, hps, sub_zero]
      have hu' : levitzkiV a e₀ j * levitzkiU' a r e₀ n k =
          if j = k then e₀ else 0 := by
        rw [levitzkiU', ← mul_assoc, hs]
        exact levitzkiV_mul_levitzkiU he₀ har han hk hkj
      have hdiag : levitzkiV a e₀ j * levitzkiDiag a r e₀ n k =
          if j = k then levitzkiV a e₀ k else 0 := by
        rw [levitzkiDiag, ← mul_assoc, hu']
        split_ifs with hjeq
        · subst hjeq; exact e₀_mul_levitzkiV a e₀ he₀ j
        · exact zero_mul _
      exact ⟨hu', hdiag⟩

private theorem levitzkiUnit_mul {R : Type*} [Ring R] {a r e₀ : R} {n : ℕ}
    (he₀ : IsIdempotentElem e₀) (har : a ^ (n - 1) * r = e₀) (han : a ^ n = 0)
    (i : ℕ) {j m : ℕ} (hj : j < n) (hm : m < n) (l : ℕ) :
    levitzkiUnit a r e₀ n i j * levitzkiUnit a r e₀ n m l =
      if j = m then levitzkiUnit a r e₀ n i l else 0 := by
  have hmid := (levitzkiV_mul_levitzkiU'_and_diag he₀ har han m hm j hj).1
  calc
    levitzkiUnit a r e₀ n i j * levitzkiUnit a r e₀ n m l
      = levitzkiU' a r e₀ n i * (levitzkiV a e₀ j * levitzkiU' a r e₀ n m) *
          levitzkiV a e₀ l := by simp only [levitzkiUnit, mul_assoc]
    _ = levitzkiU' a r e₀ n i * (if j = m then e₀ else 0) * levitzkiV a e₀ l := by rw [hmid]
    _ = if j = m then levitzkiUnit a r e₀ n i l else 0 := by
        split_ifs
        · rw [levitzkiU'_mul_e₀ a r e₀ he₀ n i, levitzkiUnit]
        · rw [mul_zero, zero_mul]

private theorem levitzkiUnit_zero_zero {R : Type*} [Ring R] {a r e₀ : R} {n : ℕ}
    (he₀ : IsIdempotentElem e₀) (har : a ^ (n - 1) * r = e₀) :
    levitzkiUnit a r e₀ n 0 0 = e₀ := by
  simp only [levitzkiUnit, levitzkiU', levitzkiPartialSum, sub_zero, one_mul, levitzkiU,
    Nat.sub_zero, har, he₀.eq, levitzkiV, pow_zero, mul_one]

private theorem levitzkiUnit_mem_span {R : Type*} [Ring R] {a r e₀ : R} {n : ℕ}
    (har : a ^ (n - 1) * r = e₀) (hn : 2 ≤ n) (i j : ℕ) :
    levitzkiUnit a r e₀ n i j ∈ TwoSidedIdeal.span ({a} : Set R) := by
  have ha_mem : a ^ (n - 1) ∈ TwoSidedIdeal.span ({a} : Set R) := by
    have hsucc : n - 1 = (n - 2) + 1 := by omega
    rw [hsucc, pow_succ]
    exact (TwoSidedIdeal.span {a}).mul_mem_left _ _ (TwoSidedIdeal.subset_span rfl)
  have he₀_mem : e₀ ∈ TwoSidedIdeal.span ({a} : Set R) := by
    rw [← har]
    exact (TwoSidedIdeal.span {a}).mul_mem_right _ _ ha_mem
  have hv_mem : levitzkiV a e₀ j ∈ TwoSidedIdeal.span ({a} : Set R) :=
    (TwoSidedIdeal.span {a}).mul_mem_right _ _ he₀_mem
  exact (TwoSidedIdeal.span {a}).mul_mem_left _ _ hv_mem

end LevitzkiProof

section MainTheorem

/-- **Levitzki's Nilpotent-Element-to-Matrix-Unit Corner Extraction**: in a ring `R` with
`Ring.jacobson R = ⊥` in which every nonzero right ideal (`Ideal Rᵐᵒᵖ`) contains a nonzero
idempotent, any nilpotent element `a : R` of index `n ≥ 2` (`a ^ n = 0` and `a ^ (n - 1) ≠ 0`)
produces nonzero idempotents `e₀, e : R` with `e ∈ TwoSidedIdeal.span {a}`, a system of `n × n`
matrix units `E : Fin n → Fin n → he.Corner`, an isomorphism `(hE.isIdempotentElem_diag i₀).Corner
≃+* he₀.Corner` via `IsIdempotentElem.cornerRingEquivOfMul`, and an isomorphism
`he.Corner ≃+* Matrix (Fin n) (Fin n) he₀.Corner` via `Ring.IsMatrixUnits.ringEquivMatrixCorner`
and `RingEquiv.mapMatrix`. -/
theorem exists_isMatrixUnits_corner_of_isNilpotent {R : Type u} [Ring R]
    (hJ : Ring.jacobson R = ⊥)
    (hRight : ∀ I : Ideal Rᵐᵒᵖ, I ≠ ⊥ →
      ∃ e : R, MulOpposite.op e ∈ I ∧ IsIdempotentElem e ∧ e ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {a : R} (han : a ^ n = 0) (han1 : a ^ (n - 1) ≠ 0) :
    ∃ (e₀ e : R) (he₀ : IsIdempotentElem e₀) (he : IsIdempotentElem e)
      (E : Fin n → Fin n → he.Corner) (hE : Ring.IsMatrixUnits E),
      e₀ ≠ 0 ∧ e ≠ 0 ∧ e ∈ TwoSidedIdeal.span ({a} : Set R) ∧
        Nonempty ((hE.isIdempotentElem_diag ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩).Corner ≃+*
          he₀.Corner) ∧
        Nonempty (he.Corner ≃+* Matrix (Fin n) (Fin n) he₀.Corner) := by
  -- Step 1: Use semiprimeness and `hRight` to find a nonzero idempotent `e₀ = a ^ (n - 1) * r`.
  have hSemi : IsSemiprimeRing R := isSemiprimeRing_of_jacobson_eq_bot hJ
  obtain ⟨y, hy⟩ : ∃ y : R, a ^ (n - 1) * y * a ^ (n - 1) ≠ 0 := by
    by_contra! hall
    exact han1 ((isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp hSemi) (a ^ (n - 1)) hall)
  obtain ⟨r₀, he₀_idem, he₀_ne⟩ := exists_isIdempotentElem_mul_ne_zero hRight hy
  let r : R := y * a ^ (n - 1) * r₀
  let e₀ : R := a ^ (n - 1) * r
  have har : a ^ (n - 1) * r = e₀ := rfl
  have he₀ : IsIdempotentElem e₀ := by
    simpa only [e₀, r, mul_assoc] using he₀_idem
  have he₀_ne' : e₀ ≠ 0 := by
    simpa only [e₀, r, mul_assoc] using he₀_ne
  -- Step 2: Assemble the orthogonalized matrix units `levitzkiUnit` and their sum `e`.
  let e : R := ∑ i : Fin n, levitzkiUnit a r e₀ n i.1 i.1
  have hunit_mul : ∀ i j m l : Fin n,
      levitzkiUnit a r e₀ n i.1 j.1 * levitzkiUnit a r e₀ n m.1 l.1 =
        if j = m then levitzkiUnit a r e₀ n i.1 l.1 else 0 := fun i j m l ↦ by
    rw [levitzkiUnit_mul he₀ har han i.1 j.2 m.2 l.1]
    simp only [Fin.ext_iff]
  have he : IsIdempotentElem e := by
    rw [IsIdempotentElem]
    calc
      e * e = ∑ i : Fin n, ∑ j : Fin n,
          levitzkiUnit a r e₀ n i.1 i.1 * levitzkiUnit a r e₀ n j.1 j.1 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i : Fin n, ∑ j : Fin n,
          (if i = j then levitzkiUnit a r e₀ n i.1 j.1 else 0) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hunit_mul i i j j
      _ = e := Finset.sum_congr rfl fun i _ ↦ by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have he_mul_unit : ∀ i j : Fin n, e * levitzkiUnit a r e₀ n i.1 j.1 =
      levitzkiUnit a r e₀ n i.1 j.1 := fun i j ↦ by
    rw [Finset.sum_mul]
    calc
      ∑ k : Fin n, levitzkiUnit a r e₀ n k.1 k.1 * levitzkiUnit a r e₀ n i.1 j.1
        = ∑ k : Fin n, (if k = i then levitzkiUnit a r e₀ n k.1 j.1 else 0) :=
          Finset.sum_congr rfl fun k _ ↦ hunit_mul k k i j
      _ = levitzkiUnit a r e₀ n i.1 j.1 := by simp
  have hunit_mul_e : ∀ i j : Fin n, levitzkiUnit a r e₀ n i.1 j.1 * e =
      levitzkiUnit a r e₀ n i.1 j.1 := fun i j ↦ by
    rw [Finset.mul_sum]
    calc
      ∑ k : Fin n, levitzkiUnit a r e₀ n i.1 j.1 * levitzkiUnit a r e₀ n k.1 k.1
        = ∑ k : Fin n, (if j = k then levitzkiUnit a r e₀ n i.1 k.1 else 0) :=
          Finset.sum_congr rfl fun k _ ↦ hunit_mul i j k k
      _ = levitzkiUnit a r e₀ n i.1 j.1 := by simp
  let E : Fin n → Fin n → he.Corner := fun i j ↦
    ⟨levitzkiUnit a r e₀ n i.1 j.1,
      (Subsemigroup.mem_corner_iff he).mpr ⟨he_mul_unit i j, hunit_mul_e i j⟩⟩
  have hE : Ring.IsMatrixUnits E := by
    rw [Ring.isMatrixUnits_iff]
    refine ⟨fun i j l ↦ Subtype.ext ?_, fun i j m l hjm ↦ Subtype.ext ?_, Subtype.ext ?_⟩
    · change levitzkiUnit a r e₀ n i.1 j.1 * levitzkiUnit a r e₀ n j.1 l.1 =
        levitzkiUnit a r e₀ n i.1 l.1
      simp [hunit_mul]
    · change levitzkiUnit a r e₀ n i.1 j.1 * levitzkiUnit a r e₀ n m.1 l.1 = 0
      simp [hunit_mul, hjm]
    · rw [IsIdempotentElem.Corner.val_sum, IsIdempotentElem.Corner.val_one]
  -- Step 3: Verify `e ≠ 0`, `e ∈ (a)`, and identify the `(0, 0)`-corner with `he₀.Corner`.
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩
  have hE00 : (E i₀ i₀).1 = e₀ := levitzkiUnit_zero_zero he₀ har
  have he_ne : e ≠ 0 := fun h0 ↦ by
    have hmul0 := he_mul_unit i₀ i₀
    rw [h0, zero_mul, show levitzkiUnit a r e₀ n i₀.1 i₀.1 = e₀ from hE00] at hmul0
    exact he₀_ne' hmul0.symm
  have he_mem : e ∈ TwoSidedIdeal.span ({a} : Set R) :=
    Finset.sum_induction (fun i : Fin n ↦ levitzkiUnit a r e₀ n i.1 i.1)
      (· ∈ TwoSidedIdeal.span ({a} : Set R))
      (fun _ _ ha hb ↦ (TwoSidedIdeal.span {a}).add_mem ha hb)
      (TwoSidedIdeal.span {a}).zero_mem
      fun i _ ↦ levitzkiUnit_mem_span har hn i.1 i.1
  have hf₀ : IsIdempotentElem (E i₀ i₀).1 := congrArg Subtype.val (hE.isIdempotentElem_diag i₀).eq
  have hmul_e₀ : (E i₀ i₀).1 * e₀ = e₀ := by rw [hE00, he₀.eq]
  have he₀_mul : e₀ * (E i₀ i₀).1 = e₀ := by rw [hE00, he₀.eq]
  let φ₀ : (hE.isIdempotentElem_diag i₀).Corner ≃+* he₀.Corner :=
    (PaperLib.IsIdempotentElem.nestedCornerRingEquiv (hE.isIdempotentElem_diag i₀)).trans
      (hf₀.cornerRingEquivOfMul he₀ e₀ e₀ hmul_e₀ he₀.eq he₀.eq he₀_mul
        (by rw [he₀.eq, hE00]) he₀.eq)
  let φ : he.Corner ≃+* Matrix (Fin n) (Fin n) he₀.Corner :=
    (hE.ringEquivMatrixCorner i₀).trans φ₀.mapMatrix
  exact ⟨e₀, e, he₀, he, E, hE, he₀_ne', he_ne, he_mem, ⟨φ₀⟩, ⟨φ⟩⟩

/-- **Levitzki's Matrix-Ring Corner Theorem**: in a ring `R` with `Ring.jacobson R = ⊥` whose
nonzero right ideals contain nonzero idempotents, any nilpotent element `a : R` of index `n ≥ 2`
(`a ^ n = 0` and `a ^ (n - 1) ≠ 0`) generates a two-sided ideal containing an idempotent `e`
whose corner `he.Corner` is isomorphic to `Matrix (Fin n) (Fin n) T` for a nontrivial ring
`T : Type u`. -/
theorem exists_corner_ringEquiv_matrix_of_isNilpotent {R : Type u} [Ring R]
    (hJ : Ring.jacobson R = ⊥)
    (hRight : ∀ I : Ideal Rᵐᵒᵖ, I ≠ ⊥ →
      ∃ e : R, MulOpposite.op e ∈ I ∧ IsIdempotentElem e ∧ e ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {a : R} (han : a ^ n = 0) (han1 : a ^ (n - 1) ≠ 0) :
    ∃ (e : R) (he : IsIdempotentElem e) (T : Type u) (_ : Ring T),
      Nontrivial T ∧ e ∈ TwoSidedIdeal.span ({a} : Set R) ∧
        Nonempty (he.Corner ≃+* Matrix (Fin n) (Fin n) T) := by
  obtain ⟨e₀, e, he₀, he, _, _, he₀_ne, _, he_mem, _, ⟨φ⟩⟩ :=
    exists_isMatrixUnits_corner_of_isNilpotent hJ hRight hn han han1
  exact ⟨e, he, he₀.Corner, inferInstance, he₀.nontrivial_corner_iff.mpr he₀_ne, he_mem, ⟨φ⟩⟩

end MainTheorem

/-! ### 4. Matrix Rings -/

section MatrixRings

/-- Every nonzero right ideal (`Ideal (Matrix ι ι D)ᵐᵒᵖ`) of a finite square matrix ring over a
division ring `D` contains a nonzero idempotent. -/
theorem exists_isIdempotentElem_rightIdeal_matrix {ι D : Type*} [Fintype ι] [DecidableEq ι]
    [DivisionRing D] :
    ∀ I : Ideal (Matrix ι ι D)ᵐᵒᵖ, I ≠ ⊥ →
      ∃ e : Matrix ι ι D, MulOpposite.op e ∈ I ∧ IsIdempotentElem e ∧ e ≠ 0 := by
  rw [exists_isIdempotentElem_rightIdeal_iff]
  intro X hX
  have hex : ∃ i₀ j₀ : ι, X i₀ j₀ ≠ 0 := by
    by_contra! hall
    exact hX (Matrix.ext hall)
  obtain ⟨i₀, j₀, hxij⟩ := hex
  let Y : Matrix ι ι D := Matrix.single j₀ i₀ (X i₀ j₀)⁻¹
  refine ⟨Y, ?_, ?_⟩
  · ext a b
    rw [Matrix.mul_apply]
    by_cases hb : b = i₀
    · rw [hb, Finset.sum_eq_single i₀ (fun m _ hm ↦ by simp [Y, hm])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      simp [Y, hxij]
    · simp [Y, hb]
  · intro h0
    have hentry := congrFun (congrFun h0 i₀) i₀
    simp [Y, hxij] at hentry

end MatrixRings

end Ring

end PaperLib
