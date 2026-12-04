/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import PaperLib.RingTheory.Nilpotent.ReducedHierarchy
public import TauCeti.RingTheory.Idempotents.Corner.Basic

import PaperLib.RingTheory.Idempotents.CentralBoolean

/-!
# I-Reversible Rings, Idempotent Corners, Direct Products, and Upper-Triangular Matrices

This module develops the class of *I-reversible* (idempotent-reversible) rings introduced by
Khurana–Khurana (2020) as a noncommutative generalization of Cohn's reversible rings: a magma with
zero `R` is I-reversible if whenever `a * b` is a nonzero idempotent, `b * a` is also idempotent.
Together with Cohn's idempotent characterization of reversibility (`a * b` idempotent implies
`b * a` idempotent, including `a * b = 0`), we establish permanence under injective homomorphisms,
multiplicative and ring equivalences, subsemirings, subrings, and opposite rings; prove the corner
reversibility and central-idempotent splitting theorems of Khurana–Khurana; characterize
I-reversibility of direct products of nontrivial rings and of `n × n` upper-triangular matrix
subrings `Matrix.upperTriangularSubring (Fin n) R` for `1 < n`; and exhibit concrete `[Nontrivial]`
separation witnesses over `ℤ`. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Ring.IsIReversible`: typeclass for a magma with zero `R` in which `b * a` is idempotent whenever
  `a * b` is a nonzero idempotent.

## Main results

* `Ring.isIReversible_iff`, `Ring.isIdempotentElem_and_mul_ne_zero_comm`,
  `Ring.isReversible_iff_isIdempotentElem_mul_comm`, `Ring.isIReversible_of_isReversible`,
  `Ring.IsReversible.toIsIReversible`, `Ring.isIReversible_of_idempotent_eq_zero_or_one`,
  `Ring.instIsIReversibleOfSubsingleton`: basic characterizations, Cohn's idempotent criterion for
  reversibility, and the trivial-idempotent criterion.
* `Ring.IsIReversible.of_injective`, `MulEquiv.isIReversible_iff`, `RingEquiv.isIReversible_iff`,
  `Subsemiring.instIsIReversible`, `Subring.instIsIReversible`,
  `Ring.instIsIReversibleMulOpposite`, `MulOpposite.isIReversible_iff`: permanence under injective
  multiplicative zero-preserving homomorphisms, equivalences, subsemirings, subrings, and opposite
  rings.
* `IsIdempotentElem.isReversible_corner_of_isIReversible`,
  `Ring.isReversible_of_isIReversible_of_central_idempotent`,
  `Prod.isIReversible_iff_of_nontrivial`: corner reversibility, central-idempotent splitting, and
  characterization of I-reversible direct products of nontrivial rings.
* `Matrix.not_isReversible_upperTriangularSubring_of_two_le`,
  `Matrix.isIReversible_upperTriangularSubring_two`,
  `Matrix.not_isIReversible_upperTriangularSubring_of_three_le`,
  `Matrix.isIReversible_upperTriangularSubring_iff`: exact `n = 2` upper-triangular matrix
  criterion for I-reversibility.
* `Matrix.isIReversible_and_not_isReversible_upperTriangularSubring_two_int`,
  `Matrix.not_isIReversible_upperTriangularSubring_three_int`,
  `Matrix.not_isIReversible_upperTriangularSubring_two_prod_int`: concrete `[Nontrivial]` separation
  witnesses over `ℤ`.

## References

* P. M. Cohn, *Reversible rings*, Bull. London Math. Soc. **31** (1999), 641–648,
  `doi:10.1112/S0024609399006116`.
* A. Khurana and D. Khurana, *I-reversible rings*, J. Algebra Appl. **19** (2020), 2050076,
  `doi:10.1142/S0219498820500760`.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics,
  Vol. 131, Springer-Verlag, New York, 2001, `doi:10.1007/978-1-4419-8616-0`.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics, Vol. 189,
  Springer-Verlag, New York, 1999, `doi:10.1007/978-1-4612-0525-8`.
* B. J. Gardner and R. Wiegandt, *Radical Theory of Rings*, Marcel Dekker / CRC Press, 2003,
  `doi:10.1201/9780203913352`, ISBN 978-1-135-52215-5.
-/

public section

/-! ### 1. Definition and Basic Characterizations -/

namespace Ring

section MulZero
variable (R : Type*) [Mul R] [Zero R]

/-- A magma with zero `R` is *I-reversible* (Khurana–Khurana) if whenever `a * b` is a nonzero
idempotent, `b * a` is also idempotent. -/
class IsIReversible : Prop where
  /-- Nonzero idempotence transfers across reversing a product:
  `a * b ≠ 0 → IsIdempotentElem (a * b) → IsIdempotentElem (b * a)`. -/
  isIdempotentElem_mul_comm :
    ∀ ⦃a b : R⦄, a * b ≠ 0 → IsIdempotentElem (a * b) → IsIdempotentElem (b * a)
end MulZero

section MulZeroAPI
variable {R : Type*} [Mul R] [Zero R]

/-- Characterization of `Ring.IsIReversible R`: whenever `a * b ≠ 0` is idempotent, `b * a` is
idempotent. -/
@[grind =] theorem isIReversible_iff :
    Ring.IsIReversible R ↔
      ∀ ⦃a b : R⦄, a * b ≠ 0 → IsIdempotentElem (a * b) → IsIdempotentElem (b * a) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Every subsingleton magma with zero is vacuously I-reversible. -/
instance instIsIReversibleOfSubsingleton [Subsingleton R] : Ring.IsIReversible R :=
  ⟨fun {_ _} h _ ↦ absurd (Subsingleton.elim _ _) h⟩
end MulZeroAPI

/-- In an I-reversible semigroup with zero, `a * b` is a nonzero idempotent if and only if `b * a`
is a nonzero idempotent. -/
theorem isIdempotentElem_and_mul_ne_zero_comm {R : Type*} [SemigroupWithZero R]
    [Ring.IsIReversible R] {a b : R} :
    a * b ≠ 0 ∧ IsIdempotentElem (a * b) ↔ b * a ≠ 0 ∧ IsIdempotentElem (b * a) := by
  have hdir : ∀ {u v : R}, u * v ≠ 0 → IsIdempotentElem (u * v) →
      v * u ≠ 0 ∧ IsIdempotentElem (v * u) := fun {u v} huv0 huv ↦
    ⟨fun hvu0 ↦ huv0 <| by
      calc u * v = (u * v) * (u * v) := huv.eq.symm
        _ = u * (v * u) * v := by simp only [mul_assoc]
        _ = 0 := by rw [hvu0, mul_zero, zero_mul],
     Ring.IsIReversible.isIdempotentElem_mul_comm huv0 huv⟩
  exact ⟨fun ⟨h0, hid⟩ ↦ hdir h0 hid, fun ⟨h0, hid⟩ ↦ hdir h0 hid⟩

/-- **Cohn's Idempotent Characterization of Reversibility**: a nonunital associative ring `R` is
reversible if and only if `IsIdempotentElem (a * b)` implies `IsIdempotentElem (b * a)` for all
`a, b : R` (including `a * b = 0`). -/
theorem isReversible_iff_isIdempotentElem_mul_comm {R : Type*} [NonUnitalRing R] :
    Ring.IsReversible R ↔ ∀ ⦃a b : R⦄, IsIdempotentElem (a * b) → IsIdempotentElem (b * a) := by
  refine ⟨fun hrev a b hab ↦ ?_, fun h ↦ ⟨fun {a b} hab ↦ ?_⟩⟩
  · have hzero : a * (b * a * b - b) = 0 := by
      rw [mul_sub, sub_eq_zero]
      calc a * (b * a * b) = (a * b) * (a * b) := by simp only [mul_assoc]
        _ = a * b := hab.eq
    have hrev0 : (b * a * b - b) * a = 0 := hrev.mul_zero_comm hzero
    rw [sub_mul, sub_eq_zero] at hrev0
    simpa only [IsIdempotentElem, mul_assoc] using hrev0
  · have hba : IsIdempotentElem (b * a) := h (hab ▸ IsIdempotentElem.zero)
    calc b * a = (b * a) * (b * a) := hba.eq.symm
      _ = b * (a * b) * a := by simp only [mul_assoc]
      _ = 0 := by rw [hab, mul_zero, zero_mul]

/-- Every reversible nonunital associative ring is I-reversible. -/
theorem isIReversible_of_isReversible (R : Type*) [NonUnitalRing R] [Ring.IsReversible R] :
    Ring.IsIReversible R :=
  ⟨fun {_ _} _ hab ↦ isReversible_iff_isIdempotentElem_mul_comm.mp inferInstance hab⟩

/-- Every reversible nonunital associative ring is I-reversible. -/
instance IsReversible.toIsIReversible {R : Type*} [NonUnitalRing R] [Ring.IsReversible R] :
    Ring.IsIReversible R :=
  isIReversible_of_isReversible R

/-- Every unital semiring whose only idempotents are `0` and `1` is I-reversible. -/
theorem isIReversible_of_idempotent_eq_zero_or_one {R : Type*} [Semiring R]
    (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) : Ring.IsIReversible R :=
  ⟨fun {a b} hab0 hab ↦ by
    have hab1 : a * b = 1 := (h (a * b) hab).resolve_left hab0
    rw [IsIdempotentElem, mul_assoc, ← mul_assoc a b a, hab1, one_mul]⟩

end Ring

/-! ### 2. Permanence Under Embeddings, Equivalences, Substructures, and Opposites -/

/-- I-reversibility descends along any injective multiplicative zero-preserving homomorphism. -/
theorem Ring.IsIReversible.of_injective {S R F : Type*} [MulZeroClass S] [MulZeroClass R]
    [FunLike F S R] [MulHomClass F S R] [ZeroHomClass F S R] [Ring.IsIReversible R]
    (φ : F) (hφ : Function.Injective φ) : Ring.IsIReversible S :=
  ⟨fun {a b} hab0 hab ↦ by
    have hφ0 : φ a * φ b ≠ 0 := fun h0 ↦
      hab0 (hφ (by rw [map_mul, h0, map_zero]))
    have hφid : IsIdempotentElem (φ a * φ b) := by
      rw [IsIdempotentElem, ← map_mul, ← map_mul, hab.eq]
    have hba := Ring.IsIReversible.isIdempotentElem_mul_comm hφ0 hφid
    exact hφ (by rw [map_mul, map_mul, hba.eq])⟩

/-- Multiplicative equivalences of `MulZeroClass`es preserve and reflect I-reversibility. -/
theorem MulEquiv.isIReversible_iff {R S : Type*} [MulZeroClass R] [MulZeroClass S] (e : R ≃* S) :
    Ring.IsIReversible R ↔ Ring.IsIReversible S :=
  ⟨fun _ ↦ Ring.IsIReversible.of_injective e.symm e.symm.injective,
   fun _ ↦ Ring.IsIReversible.of_injective e e.injective⟩

/-- Ring equivalences of nonunital nonassociative semirings preserve and reflect I-reversibility. -/
theorem RingEquiv.isIReversible_iff {R S : Type*} [NonUnitalNonAssocSemiring R]
    [NonUnitalNonAssocSemiring S] (e : R ≃+* S) :
    Ring.IsIReversible R ↔ Ring.IsIReversible S :=
  ⟨fun _ ↦ Ring.IsIReversible.of_injective e.symm e.symm.injective,
   fun _ ↦ Ring.IsIReversible.of_injective e e.injective⟩

/-- Every subsemiring of an I-reversible unital semiring is I-reversible. -/
instance Subsemiring.instIsIReversible {R : Type*} [Semiring R] [Ring.IsIReversible R]
    (S : Subsemiring R) : Ring.IsIReversible S :=
  Ring.IsIReversible.of_injective S.subtype Subtype.val_injective

/-- Every subring of an I-reversible unital ring is I-reversible. -/
instance Subring.instIsIReversible {R : Type*} [Ring R] [Ring.IsIReversible R] (S : Subring R) :
    Ring.IsIReversible S :=
  Ring.IsIReversible.of_injective S.subtype Subtype.val_injective

/-- The multiplicative opposite `Rᵐᵒᵖ` of an I-reversible `MulZeroClass` is I-reversible. -/
instance Ring.instIsIReversibleMulOpposite {R : Type*} [MulZeroClass R] [Ring.IsIReversible R] :
    Ring.IsIReversible Rᵐᵒᵖ :=
  ⟨fun {a b} hab0 hab ↦ by
    have h0 : b.unop * a.unop ≠ 0 := fun h ↦
      hab0 (MulOpposite.unop_injective (by simpa [MulOpposite.unop_mul] using h))
    have hid : IsIdempotentElem (b.unop * a.unop) := by
      have hsq := congrArg MulOpposite.unop hab.eq
      simpa only [IsIdempotentElem, MulOpposite.unop_mul] using hsq
    have hcomm := Ring.IsIReversible.isIdempotentElem_mul_comm h0 hid
    exact MulOpposite.unop_injective (by simpa only [MulOpposite.unop_mul] using hcomm.eq)⟩

/-- A `MulZeroClass` `R` is I-reversible if and only if its multiplicative opposite `Rᵐᵒᵖ` is
I-reversible. -/
@[simp] theorem MulOpposite.isIReversible_iff {R : Type*} [MulZeroClass R] :
    Ring.IsIReversible Rᵐᵒᵖ ↔ Ring.IsIReversible R :=
  ⟨fun h ↦ ⟨fun {a b} hab0 hab ↦ by
      have h0 : MulOpposite.op b * MulOpposite.op a ≠ 0 := fun hzero ↦
        hab0 (MulOpposite.op_injective (by simpa [MulOpposite.op_mul] using hzero))
      have hid : IsIdempotentElem (MulOpposite.op b * MulOpposite.op a) := by
        rw [IsIdempotentElem, ← MulOpposite.op_mul, ← MulOpposite.op_mul, hab.eq]
      have hcomm := h.isIdempotentElem_mul_comm h0 hid
      exact MulOpposite.op_injective (by simpa only [MulOpposite.op_mul] using hcomm.eq)⟩,
   fun _ ↦ inferInstance⟩

/-! ### 3. Idempotent Corners, Central Splitting, and Direct Products -/

/-- **Corner Reversibility for I-Reversible Rings**: if `R` is an I-reversible unital ring and
`e : R` is an idempotent with `e ≠ 1`, then the corner ring `he.Corner` (`e R e`) is reversible. -/
theorem IsIdempotentElem.isReversible_corner_of_isIReversible {R : Type*} [Ring R]
    [Ring.IsIReversible R] {e : R} (he : IsIdempotentElem e) (he1 : e ≠ 1) :
    Ring.IsReversible he.Corner := by
  refine ⟨fun {a b} hab ↦ ?_⟩
  have hab1 : a.1 * b.1 = 0 := congrArg Subtype.val hab
  have haL : (1 - e) * a.1 = 0 := by rw [sub_mul, one_mul, he.mul_corner_val, sub_self]
  have haR : a.1 * (1 - e) = 0 := by rw [mul_sub, mul_one, he.corner_val_mul, sub_self]
  have hbL : (1 - e) * b.1 = 0 := by rw [sub_mul, one_mul, he.mul_corner_val, sub_self]
  have hbR : b.1 * (1 - e) = 0 := by rw [mul_sub, mul_one, he.corner_val_mul, sub_self]
  let x : R := (1 - e) + a.1
  let y : R := (1 - e) + b.1
  have hxy : x * y = 1 - e := by
    simp only [x, y, add_mul, mul_add, he.one_sub.eq, hbL, haR, hab1, add_zero]
  have hxy0 : x * y ≠ 0 := by
    rw [hxy]; exact sub_ne_zero.mpr he1.symm
  have hyx_idem : IsIdempotentElem (y * x) :=
    Ring.IsIReversible.isIdempotentElem_mul_comm hxy0 (hxy ▸ he.one_sub)
  have hyx : y * x = (1 - e) + b.1 * a.1 := by
    simp only [x, y, add_mul, mul_add, he.one_sub.eq, haL, hbR, add_zero, zero_add]
  have hbaL : (1 - e) * (b.1 * a.1) = 0 := by rw [← mul_assoc, hbL, zero_mul]
  have hbaR : (b.1 * a.1) * (1 - e) = 0 := by rw [mul_assoc, haR, mul_zero]
  have hba_sq : (b.1 * a.1) * (b.1 * a.1) = 0 := by
    calc (b.1 * a.1) * (b.1 * a.1) = b.1 * (a.1 * b.1) * a.1 := by simp only [mul_assoc]
      _ = 0 := by rw [hab1, mul_zero, zero_mul]
  have hyx_sq : (y * x) * (y * x) = 1 - e := by
    rw [hyx, add_mul, mul_add, mul_add, he.one_sub.eq, hbaL, hbaR, hba_sq,
      add_zero, add_zero, add_zero]
  have heq : (1 - e) + b.1 * a.1 = 1 - e := hyx.symm.trans (hyx_idem.eq.symm.trans hyx_sq)
  exact Subtype.ext (add_eq_left.mp heq)

/-- **Central Idempotent Splitting for I-Reversible Rings**: if an I-reversible unital ring `R`
contains a nontrivial central idempotent `e ∈ Subring.center R` (`e ≠ 0`, `e ≠ 1`), then `R` is
reversible. -/
theorem Ring.isReversible_of_isIReversible_of_central_idempotent {R : Type*} [Ring R]
    [Ring.IsIReversible R] {e : R} (he : IsIdempotentElem e) (hcent : e ∈ Subring.center R)
    (he0 : e ≠ 0) (he1 : e ≠ 1) : Ring.IsReversible R := by
  have h1e_ne : 1 - e ≠ 1 := fun h ↦ he0 (sub_eq_self.mp h)
  have hrev1 : Ring.IsReversible he.Corner := he.isReversible_corner_of_isIReversible he1
  have hrev2 : Ring.IsReversible he.one_sub.Corner :=
    he.one_sub.isReversible_corner_of_isIReversible h1e_ne
  have hcent1 : 1 - e ∈ Subring.center R := Subring.sub_mem _ (Subring.one_mem _) hcent
  have hcompress_mul : ∀ {u : R} (hu : IsIdempotentElem u), u ∈ Subring.center R →
      ∀ (x y : R), hu.compress x * hu.compress y = hu.compress (x * y) := fun {u} hu huc x y ↦ by
    apply Subtype.ext
    simp only [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress]
    have hcz (z : R) : u * z * u = u * z := by
      rw [mul_assoc, Subring.mem_center_iff.mp huc z, ← mul_assoc, hu.eq]
    rw [hcz, hcz, hcz]
    calc (u * x) * (u * y) = u * (x * u) * y := by simp only [mul_assoc]
      _ = u * (u * x) * y := by rw [Subring.mem_center_iff.mp huc x]
      _ = (u * u) * (x * y) := by simp only [mul_assoc]
      _ = u * (x * y) := by rw [hu.eq]
  refine ⟨fun {a b} hab ↦ ?_⟩
  have hmul_zero : ∀ {u : R} (hu : IsIdempotentElem u), u ∈ Subring.center R →
      Ring.IsReversible hu.Corner → u * (b * a) = 0 := fun {u} hu huc hrevu ↦ by
    have h0 : hu.compress a * hu.compress b = 0 := by
      rw [hcompress_mul hu huc, hab, hu.compress_zero]
    have h0' := congrArg Subtype.val (hrevu.mul_zero_comm h0)
    rw [hcompress_mul hu huc, IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_zero,
      mul_assoc, Subring.mem_center_iff.mp huc (b * a), ← mul_assoc, hu.eq] at h0'
    exact h0'
  have heba : e * (b * a) = 0 := hmul_zero he hcent hrev1
  have h1eba : (1 - e) * (b * a) = 0 := hmul_zero he.one_sub hcent1 hrev2
  calc b * a = (e + (1 - e)) * (b * a) := by rw [add_sub_cancel, one_mul]
    _ = e * (b * a) + (1 - e) * (b * a) := add_mul _ _ _
    _ = 0 := by rw [heba, h1eba, add_zero]

/-- **Direct Product Characterization of I-Reversibility**: a binary direct product `R × S` of two
nontrivial unital rings is I-reversible if and only if both `R` and `S` are reversible. -/
theorem Prod.isIReversible_iff_of_nontrivial {R S : Type*} [Ring R] [Ring S]
    [Nontrivial R] [Nontrivial S] :
    Ring.IsIReversible (R × S) ↔ Ring.IsReversible R ∧ Ring.IsReversible S := by
  refine ⟨fun hIR ↦ ?_, fun ⟨hR, hS⟩ ↦ ?_⟩
  · have he : IsIdempotentElem ((1 : R), (0 : S)) := Prod.ext (mul_one 1) (mul_zero 0)
    have hcent : ((1 : R), (0 : S)) ∈ Subring.center (R × S) :=
      Subring.mem_center_iff.mpr fun p ↦ Prod.ext (by simp) (by simp)
    have he0 : ((1 : R), (0 : S)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
    have he1 : ((1 : R), (0 : S)) ≠ 1 := fun h ↦ zero_ne_one (congrArg Prod.snd h)
    have hrev : Ring.IsReversible (R × S) :=
      Ring.isReversible_of_isIReversible_of_central_idempotent he hcent he0 he1
    exact Prod.isReversible_iff.mp hrev
  · have hrev : Ring.IsReversible (R × S) := Prod.isReversible_iff.mpr ⟨hR, hS⟩
    exact Ring.isIReversible_of_isReversible (R × S)

/-! ### 4. Upper-Triangular Matrix Subrings and Separation Witnesses -/

namespace Matrix

private lemma upperTriangularSubring_single_mul_same {R : Type*} [Ring R] {n : ℕ}
    {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) (a b : R) :
    (⟨single i j a, single_mem_upperTriangularSubring hij a⟩ : upperTriangularSubring (Fin n) R) *
        ⟨single j k b, single_mem_upperTriangularSubring hjk b⟩ =
      ⟨single i k (a * b), single_mem_upperTriangularSubring (hij.trans hjk) (a * b)⟩ :=
  Subtype.ext <| single_mul_single_same a i j k b

private lemma upperTriangularSubring_single_mul_of_ne {R : Type*} [Ring R] {n : ℕ}
    {i j k l : Fin n} (hij : i ≤ j) (hkl : k ≤ l) (hjk : j ≠ k) (a b : R) :
    (⟨single i j a, single_mem_upperTriangularSubring hij a⟩ : upperTriangularSubring (Fin n) R) *
        ⟨single k l b, single_mem_upperTriangularSubring hkl b⟩ =
      0 :=
  Subtype.ext <| single_mul_single_of_ne a i j k hjk b

private lemma upperTriangularSubring_val_apply_ne_zero {R : Type*} [Ring R] {n : ℕ}
    {M : upperTriangularSubring (Fin n) R} (i j : Fin n) (h : M.1 i j ≠ 0) : M ≠ 0 :=
  fun h0 ↦ h <| by simpa using congrFun (congrFun (congrArg Subtype.val h0) i) j

private lemma upperTriangularSubring_val_apply_ne_one_diag {R : Type*} [Ring R] {n : ℕ}
    {M : upperTriangularSubring (Fin n) R} (i : Fin n) (h : M.1 i i ≠ 1) : M ≠ 1 :=
  fun h1 ↦ h <| by simpa using congrFun (congrFun (congrArg Subtype.val h1) i) i

/-- For every `2 ≤ n` and every nontrivial unital ring `R`, the `n × n` upper-triangular matrix
subring `Matrix.upperTriangularSubring (Fin n) R` is not reversible. -/
theorem not_isReversible_upperTriangularSubring_of_two_le {R : Type*} [Ring R] [Nontrivial R]
    {n : ℕ} (hn : 2 ≤ n) : ¬ Ring.IsReversible (upperTriangularSubring (Fin n) R) := by
  intro hrev
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≤ i1 := Fin.le_iff_val_le_val.mpr (by dsimp [i0, i1]; omega)
  have h10 : i1 ≠ i0 := fun h ↦ by
    have hv : (1 : ℕ) = 0 := congrArg Fin.val h
    omega
  let e00 : upperTriangularSubring (Fin n) R :=
    ⟨single i0 i0 1, single_mem_upperTriangularSubring le_rfl 1⟩
  let e01 : upperTriangularSubring (Fin n) R :=
    ⟨single i0 i1 1, single_mem_upperTriangularSubring h01 1⟩
  have hzero : e01 * e00 = 0 :=
    upperTriangularSubring_single_mul_of_ne h01 le_rfl h10 1 1
  have hprod : e00 * e01 = e01 := by
    rw [upperTriangularSubring_single_mul_same le_rfl h01 1 1, one_mul]
  have he01_zero : e01 = 0 := hprod.symm.trans (hrev.mul_zero_comm hzero)
  exact upperTriangularSubring_val_apply_ne_zero i0 i1
    (by simp [e01, one_ne_zero]) he01_zero

private theorem isIdempotentElem_upperTriangular_two_of_diag {R : Type*} [Ring R]
    {M : upperTriangularSubring (Fin 2) R}
    (hdiag : (M.1 0 0 = 1 ∧ M.1 1 1 = 0) ∨ (M.1 0 0 = 0 ∧ M.1 1 1 = 1)) :
    IsIdempotentElem M := by
  have h10 : M.1 1 0 = 0 := (mem_upperTriangularSubring.mp M.2) (by decide : (0 : Fin 2) < 1)
  ext i j
  change (M.1 * M.1) i j = M.1 i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  rcases hdiag with ⟨h00, h11⟩ | ⟨h00, h11⟩ <;> fin_cases i <;> fin_cases j <;>
    simp [h00, h11, h10]

private lemma upperTriangular_two_sq_diag {R : Type*} [Ring R]
    {M : upperTriangularSubring (Fin 2) R} (hM : IsIdempotentElem M) (i : Fin 2) :
    IsIdempotentElem (M.1 i i) := by
  have hMu := mem_upperTriangularSubring.mp M.2
  have hsq := congrFun (congrFun (congrArg Subtype.val hM.eq) i) i
  change (M.1 * M.1) i i = M.1 i i at hsq
  rwa [mul_apply_diag_of_isUpperTriangular hMu hMu i] at hsq

/-- If `R` is a reversible unital ring whose only idempotents are `0` and `1`, then the `2 × 2`
upper-triangular matrix subring `Matrix.upperTriangularSubring (Fin 2) R` is I-reversible. -/
theorem isIReversible_upperTriangularSubring_two {R : Type*} [Ring R] [Ring.IsReversible R]
    (htriv : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    Ring.IsIReversible (upperTriangularSubring (Fin 2) R) := by
  have hdedekind : ∀ {x y : R}, x * y = 1 → y * x = 1 := fun {x y} hxy ↦
    (Ring.IsIdempotentCentral.isDedekindFiniteMonoid R).mul_eq_one_symm hxy
  refine ⟨fun {A B} hAB0 hAB ↦ ?_⟩
  have hAu : A.1.IsUpperTriangular := mem_upperTriangularSubring.mp A.2
  have hBu : B.1.IsUpperTriangular := mem_upperTriangularSubring.mp B.2
  have hP00 : (A * B).1 0 0 = A.1 0 0 * B.1 0 0 :=
    mul_apply_diag_of_isUpperTriangular hAu hBu 0
  have hP11 : (A * B).1 1 1 = A.1 1 1 * B.1 1 1 :=
    mul_apply_diag_of_isUpperTriangular hAu hBu 1
  have hQ00 : (B * A).1 0 0 = B.1 0 0 * A.1 0 0 :=
    mul_apply_diag_of_isUpperTriangular hBu hAu 0
  have hQ11 : (B * A).1 1 1 = B.1 1 1 * A.1 1 1 :=
    mul_apply_diag_of_isUpperTriangular hBu hAu 1
  have hid00 : IsIdempotentElem (A.1 0 0 * B.1 0 0) :=
    hP00 ▸ upperTriangular_two_sq_diag hAB 0
  have hid11 : IsIdempotentElem (A.1 1 1 * B.1 1 1) :=
    hP11 ▸ upperTriangular_two_sq_diag hAB 1
  have hP10 : (A * B).1 1 0 = 0 :=
    (mem_upperTriangularSubring.mp (A * B).2) (by decide : (0 : Fin 2) < 1)
  have hP01_sq : (A * B).1 0 0 * (A * B).1 0 1 + (A * B).1 0 1 * (A * B).1 1 1 = (A * B).1 0 1 := by
    have hsq := congrFun (congrFun (congrArg Subtype.val hAB.eq) 0) 1
    change ((A * B).1 * (A * B).1) 0 1 = (A * B).1 0 1 at hsq
    simpa only [Matrix.mul_apply, Fin.sum_univ_two] using hsq
  rcases htriv _ hid00 with h00 | h00 <;> rcases htriv _ hid11 with h11 | h11
  · exfalso
    have h01 : (A * B).1 0 1 = 0 := by
      simpa [hP00, hP11, h00, h11] using hP01_sq.symm
    apply hAB0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hP00, hP11, h00, h11, hP10, h01]
  · exact isIdempotentElem_upperTriangular_two_of_diag <|
      Or.inr ⟨by rw [hQ00]; exact Ring.IsReversible.mul_zero_comm h00,
        by rw [hQ11]; exact hdedekind h11⟩
  · exact isIdempotentElem_upperTriangular_two_of_diag <|
      Or.inl ⟨by rw [hQ00]; exact hdedekind h00,
        by rw [hQ11]; exact Ring.IsReversible.mul_zero_comm h11⟩
  · have h01 : (A * B).1 0 1 = 0 := by
      rw [hP00, hP11, h00, h11, one_mul, mul_one] at hP01_sq
      exact add_eq_left.mp hP01_sq
    have hAB1 : A * B = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hP00, hP11, h00, h11, hP10, h01]
    rw [IsIdempotentElem, mul_assoc, ← mul_assoc A B A, hAB1, one_mul]

/-- For every `3 ≤ n` and every nontrivial unital ring `R`, the `n × n` upper-triangular matrix
subring `Matrix.upperTriangularSubring (Fin n) R` is not I-reversible. -/
theorem not_isIReversible_upperTriangularSubring_of_three_le {R : Type*} [Ring R] [Nontrivial R]
    {n : ℕ} (hn : 3 ≤ n) : ¬ Ring.IsIReversible (upperTriangularSubring (Fin n) R) := by
  intro hIR
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≤ i1 := Fin.le_iff_val_le_val.mpr (by dsimp [i0, i1]; omega)
  have h01_ne : i0 ≠ i1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
  have h10_ne : i1 ≠ i0 := h01_ne.symm
  have h02_ne : i0 ≠ i2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i0, i2] at hv; omega
  have h12_ne : i1 ≠ i2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i1, i2] at hv; omega
  let e00 : upperTriangularSubring (Fin n) R :=
    ⟨single i0 i0 1, single_mem_upperTriangularSubring le_rfl 1⟩
  let e11 : upperTriangularSubring (Fin n) R :=
    ⟨single i1 i1 1, single_mem_upperTriangularSubring le_rfl 1⟩
  let e01 : upperTriangularSubring (Fin n) R :=
    ⟨single i0 i1 1, single_mem_upperTriangularSubring h01 1⟩
  let e : upperTriangularSubring (Fin n) R := e00 + e11
  have he00_sq : e00 * e00 = e00 := by
    rw [upperTriangularSubring_single_mul_same le_rfl le_rfl 1 1, one_mul]
  have he11_sq : e11 * e11 = e11 := by
    rw [upperTriangularSubring_single_mul_same le_rfl le_rfl 1 1, one_mul]
  have he00_11 : e00 * e11 = 0 :=
    upperTriangularSubring_single_mul_of_ne le_rfl le_rfl h01_ne 1 1
  have he11_00 : e11 * e00 = 0 :=
    upperTriangularSubring_single_mul_of_ne le_rfl le_rfl h10_ne 1 1
  have he : IsIdempotentElem e := by
    change (e00 + e11) * (e00 + e11) = e00 + e11
    rw [add_mul, mul_add, mul_add, he00_sq, he11_sq, he00_11, he11_00, add_zero, zero_add]
  have he1 : e ≠ 1 := upperTriangularSubring_val_apply_ne_one_diag i2 <| by
    simp [e, e00, e11, single_apply_of_ne, h02_ne, h12_ne]
  have hrevCorner : Ring.IsReversible he.Corner :=
    he.isReversible_corner_of_isIReversible he1
  let x : he.Corner := ⟨e01, (Subsemigroup.mem_corner_iff he).mpr
    ⟨by
      change (e00 + e11) * e01 = e01
      rw [add_mul, upperTriangularSubring_single_mul_same le_rfl h01 1 1, one_mul,
        upperTriangularSubring_single_mul_of_ne le_rfl h01 h10_ne 1 1, add_zero],
     by
      change e01 * (e00 + e11) = e01
      rw [mul_add, upperTriangularSubring_single_mul_of_ne h01 le_rfl h10_ne 1 1,
        upperTriangularSubring_single_mul_same h01 le_rfl 1 1, mul_one, zero_add]⟩⟩
  let y : he.Corner := ⟨e00, (Subsemigroup.mem_corner_iff he).mpr
    ⟨by
      change (e00 + e11) * e00 = e00
      rw [add_mul, he00_sq, he11_00, add_zero],
     by
      change e00 * (e00 + e11) = e00
      rw [mul_add, he00_sq, he00_11, add_zero]⟩⟩
  have hxy : x * y = 0 := Subtype.ext <|
    upperTriangularSubring_single_mul_of_ne h01 le_rfl h10_ne 1 1
  have hyx0 : y * x = 0 := hrevCorner.mul_zero_comm hxy
  have hyx_eq : y * x = x := Subtype.ext <| by
    change e00 * e01 = e01
    rw [upperTriangularSubring_single_mul_same le_rfl h01 1 1, one_mul]
  have hx0 : e01 = 0 := congrArg Subtype.val (hyx_eq.symm.trans hyx0)
  exact upperTriangularSubring_val_apply_ne_zero i0 i1 (by simp [e01, one_ne_zero]) hx0

/-- **Upper-Triangular Matrix Criterion for I-Reversibility** (Khurana–Khurana): for any nontrivial
unital ring `R` and `1 < n`, `Matrix.upperTriangularSubring (Fin n) R` is I-reversible if and only
if `n = 2`, `R` is reversible, and `R` has only trivial idempotents (`0` and `1`). -/
theorem isIReversible_upperTriangularSubring_iff {R : Type*} [Ring R] [Nontrivial R]
    {n : ℕ} (hn : 1 < n) :
    Ring.IsIReversible (upperTriangularSubring (Fin n) R) ↔
      n = 2 ∧ Ring.IsReversible R ∧ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  refine ⟨fun hIR ↦ ?_,
    fun ⟨hn2, hrev, htriv⟩ ↦ hn2 ▸ isIReversible_upperTriangularSubring_two htriv⟩
  have hn2 : n = 2 := by
    by_contra hne
    exact not_isIReversible_upperTriangularSubring_of_three_le (by omega) hIR
  subst hn2
  have hrevR : Ring.IsReversible R := by
    let e0 : upperTriangularSubring (Fin 2) R :=
      ⟨single 0 0 1, single_mem_upperTriangularSubring le_rfl 1⟩
    have he0 : IsIdempotentElem e0 := by
      change e0 * e0 = e0
      rw [upperTriangularSubring_single_mul_same le_rfl le_rfl 1 1, one_mul]
    have he0_ne : e0 ≠ 1 := upperTriangularSubring_val_apply_ne_one_diag 1 <| by
      simp [e0, zero_ne_one]
    have hrevCorner : Ring.IsReversible he0.Corner :=
      he0.isReversible_corner_of_isIReversible he0_ne
    refine ⟨fun {a b} hab ↦ ?_⟩
    let mkCorner : R → he0.Corner := fun r ↦
      ⟨⟨single 0 0 r, single_mem_upperTriangularSubring le_rfl r⟩,
        (Subsemigroup.mem_corner_iff he0).mpr
          ⟨by rw [upperTriangularSubring_single_mul_same le_rfl le_rfl 1 r, one_mul],
           by rw [upperTriangularSubring_single_mul_same le_rfl le_rfl r 1, mul_one]⟩⟩
    have hAB : mkCorner a * mkCorner b = 0 := Subtype.ext <| by
      change (⟨single 0 0 a, single_mem_upperTriangularSubring le_rfl a⟩ :
          upperTriangularSubring (Fin 2) R) *
          ⟨single 0 0 b, single_mem_upperTriangularSubring le_rfl b⟩ = 0
      rw [upperTriangularSubring_single_mul_same le_rfl le_rfl a b, hab]
      exact Subtype.ext (single_zero (0 : Fin 2) 0)
    have hBA : mkCorner b * mkCorner a = 0 := hrevCorner.mul_zero_comm hAB
    have hval := congrFun (congrFun (congrArg (fun z : he0.Corner ↦ z.1.1) hBA) 0) 0
    change (single (0 : Fin 2) (0 : Fin 2) b * single (0 : Fin 2) (0 : Fin 2) a) 0 0 = 0 at hval
    simpa [single_mul_single_same] using hval
  refine ⟨rfl, hrevR, fun e he ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨he0, he1⟩ := hnot
  have hcent : e ∈ Subring.center R := Ring.IsIdempotentCentral.mem_subring_center he
  let E : upperTriangularSubring (Fin 2) R :=
    ⟨diagonal (fun _ : Fin 2 ↦ e), mem_upperTriangularSubring.mpr (blockTriangular_diagonal _)⟩
  have hE : IsIdempotentElem E := Subtype.ext <| by
    change diagonal (fun _ : Fin 2 ↦ e) * diagonal (fun _ ↦ e) = diagonal (fun _ ↦ e)
    ext i j
    by_cases hij : i = j <;> simp [hij, he.eq]
  have hEcent : E ∈ Subring.center (upperTriangularSubring (Fin 2) R) :=
    Subring.mem_center_iff.mpr fun M ↦ Subtype.ext <| by
      change M.1 * diagonal (fun _ : Fin 2 ↦ e) = diagonal (fun _ : Fin 2 ↦ e) * M.1
      ext i j
      simp [mul_diagonal, diagonal_mul, Subring.mem_center_iff.mp hcent (M.1 i j)]
  have hE0 : E ≠ 0 := upperTriangularSubring_val_apply_ne_zero 0 0 (by simpa [E])
  have hE1 : E ≠ 1 := upperTriangularSubring_val_apply_ne_one_diag 0 (by simpa [E])
  have hrevT2 : Ring.IsReversible (upperTriangularSubring (Fin 2) R) :=
    Ring.isReversible_of_isIReversible_of_central_idempotent hE hEcent hE0 hE1
  exact not_isReversible_upperTriangularSubring_of_two_le le_rfl hrevT2

/-- **Strict Separation of I-Reversible and Reversible Rings**: the `[Nontrivial]` `2 × 2`
upper-triangular integer matrix ring `Matrix.upperTriangularSubring (Fin 2) ℤ` is I-reversible, yet
is not reversible. -/
theorem isIReversible_and_not_isReversible_upperTriangularSubring_two_int :
    Ring.IsIReversible (upperTriangularSubring (Fin 2) ℤ) ∧
      ¬ Ring.IsReversible (upperTriangularSubring (Fin 2) ℤ) :=
  ⟨isIReversible_upperTriangularSubring_two fun _ he ↦ IsIdempotentElem.iff_eq_zero_or_one.mp he,
   not_isReversible_upperTriangularSubring_of_two_le le_rfl⟩

/-- **Failure of I-Reversibility at Size `3`**: the `[Nontrivial]` `3 × 3` upper-triangular integer
matrix ring `Matrix.upperTriangularSubring (Fin 3) ℤ` is not I-reversible. -/
theorem not_isIReversible_upperTriangularSubring_three_int :
    ¬ Ring.IsIReversible (upperTriangularSubring (Fin 3) ℤ) :=
  not_isIReversible_upperTriangularSubring_of_three_le le_rfl

/-- **Non-Closure of I-Reversibility Under Direct Products**: although both
`Matrix.upperTriangularSubring (Fin 2) ℤ` and `ℤ` are `[Nontrivial]` and I-reversible, their direct
product is not I-reversible. -/
theorem not_isIReversible_upperTriangularSubring_two_prod_int :
    ¬ Ring.IsIReversible (upperTriangularSubring (Fin 2) ℤ × ℤ) := fun h ↦
  isIReversible_and_not_isReversible_upperTriangularSubring_two_int.2
    (Prod.isIReversible_iff_of_nontrivial.mp h).1

end Matrix

end
