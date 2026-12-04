module

public import PaperLib.Algebra.NonAssociative.Division
public import PaperLib.Algebra.OreExtension.PetitAlgebra.Irreducibility
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Galois.Basic

import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Albert Isotopy Nucleus Transport, Reciprocal Cyclic Isotopy, and Monomial Rigidity

Nucleus-transport theory for unital nonassociative algebras, reciprocal cyclic isotopy, and
monomial semilinear rigidity for Petit remainder algebras `S_f` (`PetitAlgebra`).

## Main definitions

- `PaperLib.NonAssocRing.Isotopy.{mulOpposite, middleNucleusEquiv, leftNucleusEquiv,
  rightNucleusEquiv, middleNucleusAlgEquiv, leftNucleusAlgEquiv, rightNucleusAlgEquiv}`
- `PaperLib.OreExtension.PetitAlgebra.monomialSemilinearEquiv`,
  `PaperLib.OreExtension.reciprocalIsotopy`

## Main results

- `PaperLib.OreExtension.{areIsotopic_reciprocal, isotopy_left_monomial_rigidity,
  isotopy_right_monomial_rigidity, isotopy_right_monomial_rigidity_of_pow_eq_one,
  isotopy_monomial_semilinear_of_finrank_eq}`
- `PaperLib.OreExtension.areIsotopic_reciprocal_galoisField_3_3`,
  `PaperLib.NonAssocRing.quaternion_rat_isotopy_nuclei`

## References

- A. A. Albert, *Non-Associative Algebras: I*, Ann. of Math. 43 (1942), `doi:10.2307/1968960`.
- J.-C. Petit, *Sur certains quasi-corps généralisant un type d'anneau-quotient* (1966/67).
- S. Pumplün, *Finite nonassociative algebras obtained from skew polynomials* (2017),
  `doi:10.3934/amc.2017046`.
- C. Brown and S. Pumplün, *How a nonassociative algebra reflects the properties of a skew
  polynomial*, Glasgow Math. J. (2019), `doi:10.1017/s0017089519000478`.
-/

public section

namespace PaperLib.NonAssocRing

namespace Isotopy

open _root_.NonAssocRing _root_.NonAssocRing.Isotopy

/-! ### 1. Opposite isotopy and Albert nucleus transport -/

section MulOpposite

variable {R A₁ A₂ : Type*} [Semiring R] [AddCommMonoid A₁] [AddCommMonoid A₂]
  [Mul A₁] [Mul A₂] [Module R A₁] [Module R A₂]

/-- The opposite Albert isotopy `Isotopy R A₁ᵐᵒᵖ A₂ᵐᵒᵖ`, swapping `left` and `right`. -/
@[expose] def mulOpposite (ι : Isotopy R A₁ A₂) : Isotopy R A₁ᵐᵒᵖ A₂ᵐᵒᵖ where
  left := (MulOpposite.opLinearEquiv R).symm.trans (ι.right.trans (MulOpposite.opLinearEquiv R))
  right := (MulOpposite.opLinearEquiv R).symm.trans (ι.left.trans (MulOpposite.opLinearEquiv R))
  out := (MulOpposite.opLinearEquiv R).symm.trans (ι.out.trans (MulOpposite.opLinearEquiv R))
  map_mul' x y := by
    change MulOpposite.op (ι.out (y.unop * x.unop)) =
      MulOpposite.op (ι.right x.unop) * MulOpposite.op (ι.left y.unop)
    rw [ι.map_mul, ← MulOpposite.op_mul]

@[simp, grind =] theorem mulOpposite_left_apply (ι : Isotopy R A₁ A₂) (x : A₁ᵐᵒᵖ) :
    (mulOpposite ι).left x = MulOpposite.op (ι.right x.unop) := rfl
@[simp, grind =] theorem mulOpposite_right_apply (ι : Isotopy R A₁ A₂) (y : A₁ᵐᵒᵖ) :
    (mulOpposite ι).right y = MulOpposite.op (ι.left y.unop) := rfl
@[simp, grind =] theorem mulOpposite_out_apply (ι : Isotopy R A₁ A₂) (z : A₁ᵐᵒᵖ) :
    (mulOpposite ι).out z = MulOpposite.op (ι.out z.unop) := rfl
@[simp, grind =] theorem mulOpposite_left_symm_apply (ι : Isotopy R A₁ A₂) (x : A₂ᵐᵒᵖ) :
    (mulOpposite ι).left.symm x = MulOpposite.op (ι.right.symm x.unop) := rfl
@[simp, grind =] theorem mulOpposite_right_symm_apply (ι : Isotopy R A₁ A₂) (y : A₂ᵐᵒᵖ) :
    (mulOpposite ι).right.symm y = MulOpposite.op (ι.left.symm y.unop) := rfl
@[simp, grind =] theorem mulOpposite_out_symm_apply (ι : Isotopy R A₁ A₂) (z : A₂ᵐᵒᵖ) :
    (mulOpposite ι).out.symm z = MulOpposite.op (ι.out.symm z.unop) := rfl
@[simp, grind =] theorem mulOpposite_symm (ι : Isotopy R A₁ A₂) :
    (mulOpposite ι).symm = mulOpposite ι.symm := by ext x <;> rfl

end MulOpposite

section NucleusTransport

variable {R A₁ A₂ : Type*} [Semiring R] [NonAssocRing A₁] [NonAssocRing A₂]
  [Module R A₁] [Module R A₂]

private lemma middleNucleus_assoc_compat (ι : Isotopy R A₁ A₂) {c : A₁}
    (hc : c ∈ middleNucleus A₁) (x y : A₁) :
    ι.left (x * c) * ι.right y = ι.left x * ι.right (c * y) := by
  rw [← ι.map_mul, ← ι.map_mul, sub_eq_zero.mp (mem_middleNucleus_iff.mp hc x y)]

private lemma middleNucleus_left_eq_right (ι : Isotopy R A₁ A₂) {c : A₁}
    (hc : c ∈ middleNucleus A₁) : ι.left (ι.left.symm 1 * c) = ι.right (c * ι.right.symm 1) := by
  simpa only [LinearEquiv.apply_symm_apply, mul_one, one_mul] using
    middleNucleus_assoc_compat ι hc (ι.left.symm 1) (ι.right.symm 1)

private lemma middleNucleus_left_mul_aux (ι : Isotopy R A₁ A₂) {c : A₁}
    (hc : c ∈ middleNucleus A₁) (x : A₁) :
    ι.left (x * c) = ι.left x * ι.right (c * ι.right.symm 1) := by
  simpa only [LinearEquiv.apply_symm_apply, mul_one] using
    middleNucleus_assoc_compat ι hc x (ι.right.symm 1)

private lemma middleNucleus_right_mul_aux (ι : Isotopy R A₁ A₂) {c : A₁}
    (hc : c ∈ middleNucleus A₁) (y : A₁) :
    ι.right (c * y) = ι.right (c * ι.right.symm 1) * ι.right y := by
  have h := middleNucleus_assoc_compat ι hc (ι.left.symm 1) y
  rw [LinearEquiv.apply_symm_apply, one_mul, middleNucleus_left_eq_right ι hc] at h; exact h.symm

/-- For `c ∈ middleNucleus A₁`, `ι.right (c * ι.right.symm 1)` lies in `middleNucleus A₂`. -/
theorem middleNucleus_image_mem (ι : Isotopy R A₁ A₂) {c : A₁} (hc : c ∈ middleNucleus A₁) :
    ι.right (c * ι.right.symm 1) ∈ middleNucleus A₂ := by
  refine mem_middleNucleus_iff_mul_assoc.mpr fun u v ↦ ?_
  set x := ι.left.symm u; set y := ι.right.symm v
  rw [← ι.left.apply_symm_apply u, ← ι.right.apply_symm_apply v,
    ← middleNucleus_left_mul_aux ι hc x, middleNucleus_assoc_compat ι hc x y,
    middleNucleus_right_mul_aux ι hc y]

/-- Albert isotopy **middle nucleus transport**: `middleNucleus A₁ ≃+* middleNucleus A₂`. -/
@[expose] def middleNucleusEquiv (ι : Isotopy R A₁ A₂) : middleNucleus A₁ ≃+* middleNucleus A₂ where
  toFun c := ⟨ι.right (c.1 * ι.right.symm 1), middleNucleus_image_mem ι c.2⟩
  invFun d := ⟨ι.symm.right (d.1 * ι.symm.right.symm 1), middleNucleus_image_mem ι.symm d.2⟩
  left_inv c := Subtype.ext <| by
    change ι.right.symm (ι.right (c.1 * ι.right.symm 1) * ι.right 1) = c.1
    rw [← middleNucleus_right_mul_aux ι c.2 1, mul_one, LinearEquiv.symm_apply_apply]
  right_inv d := Subtype.ext <| by
    have h := middleNucleus_right_mul_aux ι.symm d.2 1
    simp only [symm_right, LinearEquiv.symm_symm, mul_one] at h
    change ι.right (ι.right.symm (d.1 * ι.right 1) * ι.right.symm 1) = d.1
    rw [← h, LinearEquiv.apply_symm_apply]
  map_mul' c₁ c₂ := Subtype.ext <| by
    change ι.right ((c₁.1 * c₂.1) * ι.right.symm 1) =
      ι.right (c₁.1 * ι.right.symm 1) * ι.right (c₂.1 * ι.right.symm 1)
    rw [← middleNucleus_left_eq_right ι (mul_mem c₁.2 c₂.2),
      ← sub_eq_zero.mp (mem_middleNucleus_iff.mp c₁.2 (ι.left.symm 1) c₂.1),
      middleNucleus_left_mul_aux ι c₂.2 (ι.left.symm 1 * c₁.1),
      middleNucleus_left_mul_aux ι c₁.2 (ι.left.symm 1), LinearEquiv.apply_symm_apply, one_mul]
  map_add' c₁ c₂ := Subtype.ext <| by dsimp; rw [add_mul, map_add]

@[simp, grind =] theorem coe_middleNucleusEquiv_eq_right (ι : Isotopy R A₁ A₂)
    (c : middleNucleus A₁) : (middleNucleusEquiv ι c).1 = ι.right (c.1 * ι.right.symm 1) := rfl
theorem coe_middleNucleusEquiv_eq_left (ι : Isotopy R A₁ A₂) (c : middleNucleus A₁) :
    (middleNucleusEquiv ι c).1 = ι.left (ι.left.symm 1 * c.1) :=
  (middleNucleus_left_eq_right ι c.2).symm
theorem left_mul_middleNucleus (ι : Isotopy R A₁ A₂) (x : A₁) (c : middleNucleus A₁) :
    ι.left (x * c.1) = ι.left x * (middleNucleusEquiv ι c).1 := middleNucleus_left_mul_aux ι c.2 x
theorem right_middleNucleus_mul (ι : Isotopy R A₁ A₂) (c : middleNucleus A₁) (y : A₁) :
    ι.right (c.1 * y) = (middleNucleusEquiv ι c).1 * ι.right y :=
  middleNucleus_right_mul_aux ι c.2 y
@[simp, grind =] theorem middleNucleusEquiv_symm (ι : Isotopy R A₁ A₂) :
    (middleNucleusEquiv ι).symm = middleNucleusEquiv ι.symm := rfl

private lemma leftNucleus_out_mul_aux (ι : Isotopy R A₁ A₂) {c : A₁}
    (hc : c ∈ leftNucleus A₁) (z : A₁) : ι.out (c * z) = ι.left (c * ι.left.symm 1) * ι.out z := by
  set y := ι.right.symm (ι.out z)
  have hz : z = ι.left.symm 1 * y := ι.out.injective <| by
    rw [ι.map_mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, one_mul]
  nth_rw 1 [hz]
  rw [← sub_eq_zero.mp (mem_leftNucleus_iff.mp hc (ι.left.symm 1) y), ι.map_mul,
    LinearEquiv.apply_symm_apply]

private lemma leftNucleus_left_mul_aux (ι : Isotopy R A₁ A₂) {c : A₁}
    (hc : c ∈ leftNucleus A₁) (x : A₁) :
    ι.left (c * x) = ι.left (c * ι.left.symm 1) * ι.left x := by
  have h1 : ι.out ((c * x) * ι.right.symm 1) = ι.left (c * x) := by
    rw [ι.map_mul, LinearEquiv.apply_symm_apply, mul_one]
  have h2 : ι.out (x * ι.right.symm 1) = ι.left x := by
    rw [ι.map_mul, LinearEquiv.apply_symm_apply, mul_one]
  rw [← h1, sub_eq_zero.mp (mem_leftNucleus_iff.mp hc x (ι.right.symm 1)),
    leftNucleus_out_mul_aux ι hc (x * ι.right.symm 1), h2]

/-- For `c ∈ leftNucleus A₁`, `ι.left (c * ι.left.symm 1)` lies in `leftNucleus A₂`. -/
theorem leftNucleus_image_mem (ι : Isotopy R A₁ A₂) {c : A₁} (hc : c ∈ leftNucleus A₁) :
    ι.left (c * ι.left.symm 1) ∈ leftNucleus A₂ := by
  refine mem_leftNucleus_iff_mul_assoc.mpr fun u v ↦ ?_
  set x := ι.left.symm u; set y := ι.right.symm v
  rw [← ι.left.apply_symm_apply u, ← ι.right.apply_symm_apply v,
    ← leftNucleus_left_mul_aux ι hc x, ← ι.map_mul (c * x) y,
    sub_eq_zero.mp (mem_leftNucleus_iff.mp hc x y), leftNucleus_out_mul_aux ι hc (x * y), ι.map_mul]

/-- Albert isotopy **left nucleus transport**: `leftNucleus A₁ ≃+* leftNucleus A₂`. -/
@[expose] def leftNucleusEquiv (ι : Isotopy R A₁ A₂) : leftNucleus A₁ ≃+* leftNucleus A₂ where
  toFun c := ⟨ι.left (c.1 * ι.left.symm 1), leftNucleus_image_mem ι c.2⟩
  invFun d := ⟨ι.symm.left (d.1 * ι.symm.left.symm 1), leftNucleus_image_mem ι.symm d.2⟩
  left_inv c := Subtype.ext <| by
    change ι.left.symm (ι.left (c.1 * ι.left.symm 1) * ι.left 1) = c.1
    rw [← leftNucleus_left_mul_aux ι c.2 1, mul_one, LinearEquiv.symm_apply_apply]
  right_inv d := Subtype.ext <| by
    have h := leftNucleus_left_mul_aux ι.symm d.2 1
    simp only [symm_left, LinearEquiv.symm_symm, mul_one] at h
    change ι.left (ι.left.symm (d.1 * ι.left 1) * ι.left.symm 1) = d.1
    rw [← h, LinearEquiv.apply_symm_apply]
  map_mul' c₁ c₂ := Subtype.ext <| by
    change ι.left ((c₁.1 * c₂.1) * ι.left.symm 1) =
      ι.left (c₁.1 * ι.left.symm 1) * ι.left (c₂.1 * ι.left.symm 1)
    rw [sub_eq_zero.mp (mem_leftNucleus_iff.mp c₁.2 c₂.1 (ι.left.symm 1)),
      leftNucleus_left_mul_aux ι c₁.2 (c₂.1 * ι.left.symm 1)]
  map_add' c₁ c₂ := Subtype.ext <| by dsimp; rw [add_mul, map_add]

@[simp, grind =] theorem coe_leftNucleusEquiv_eq_left (ι : Isotopy R A₁ A₂)
    (c : leftNucleus A₁) : (leftNucleusEquiv ι c).1 = ι.left (c.1 * ι.left.symm 1) := rfl
theorem coe_leftNucleusEquiv_eq_out (ι : Isotopy R A₁ A₂) (c : leftNucleus A₁) :
    (leftNucleusEquiv ι c).1 = ι.out (c.1 * ι.out.symm 1) := by
  rw [coe_leftNucleusEquiv_eq_left]
  simpa only [LinearEquiv.apply_symm_apply, mul_one] using
    (leftNucleus_out_mul_aux ι c.2 (ι.out.symm 1)).symm
theorem left_leftNucleus_mul (ι : Isotopy R A₁ A₂) (c : leftNucleus A₁) (x : A₁) :
    ι.left (c.1 * x) = (leftNucleusEquiv ι c).1 * ι.left x := leftNucleus_left_mul_aux ι c.2 x
theorem out_leftNucleus_mul (ι : Isotopy R A₁ A₂) (c : leftNucleus A₁) (z : A₁) :
    ι.out (c.1 * z) = (leftNucleusEquiv ι c).1 * ι.out z := leftNucleus_out_mul_aux ι c.2 z
@[simp, grind =] theorem leftNucleusEquiv_symm (ι : Isotopy R A₁ A₂) :
    (leftNucleusEquiv ι).symm = leftNucleusEquiv ι.symm := rfl

private lemma mem_leftNucleus_op_iff {A : Type*} [NonAssocRing A] {c : A} :
    MulOpposite.op c ∈ leftNucleus Aᵐᵒᵖ ↔ c ∈ rightNucleus A := by
  rw [mem_leftNucleus_iff_mul_assoc, mem_rightNucleus_iff_mul_assoc]
  exact ⟨fun h x y ↦ (congrArg MulOpposite.unop (h (MulOpposite.op y) (MulOpposite.op x))).symm,
    fun h x y ↦ MulOpposite.unop_injective (by simp [h y.unop x.unop])⟩

private lemma rightNucleus_out_mul_aux (ι : Isotopy R A₁ A₂) {c : A₁}
    (hc : c ∈ rightNucleus A₁) (z : A₁) :
    ι.out (z * c) = ι.out z * ι.right (ι.right.symm 1 * c) := by
  simpa [MulOpposite.unop_mul] using congrArg MulOpposite.unop
    (leftNucleus_out_mul_aux (mulOpposite ι) (mem_leftNucleus_op_iff.mpr hc) (MulOpposite.op z))

private lemma rightNucleus_right_mul_aux (ι : Isotopy R A₁ A₂) {c : A₁}
    (hc : c ∈ rightNucleus A₁) (y : A₁) :
    ι.right (y * c) = ι.right y * ι.right (ι.right.symm 1 * c) := by
  simpa [MulOpposite.unop_mul] using congrArg MulOpposite.unop
    (leftNucleus_left_mul_aux (mulOpposite ι) (mem_leftNucleus_op_iff.mpr hc) (MulOpposite.op y))

/-- For `c ∈ rightNucleus A₁`, `ι.right (ι.right.symm 1 * c)` lies in `rightNucleus A₂`. -/
theorem rightNucleus_image_mem (ι : Isotopy R A₁ A₂) {c : A₁} (hc : c ∈ rightNucleus A₁) :
    ι.right (ι.right.symm 1 * c) ∈ rightNucleus A₂ := by
  rw [← mem_leftNucleus_op_iff]
  simpa [MulOpposite.unop_mul] using
    leftNucleus_image_mem (mulOpposite ι) (mem_leftNucleus_op_iff.mpr hc)

/-- Albert isotopy **right nucleus transport**: `rightNucleus A₁ ≃+* rightNucleus A₂`. -/
@[expose] def rightNucleusEquiv (ι : Isotopy R A₁ A₂) : rightNucleus A₁ ≃+* rightNucleus A₂ where
  toFun c := ⟨ι.right (ι.right.symm 1 * c.1), rightNucleus_image_mem ι c.2⟩
  invFun d := ⟨ι.symm.right (ι.symm.right.symm 1 * d.1), rightNucleus_image_mem ι.symm d.2⟩
  left_inv c := Subtype.ext <| by
    change ι.right.symm (ι.right 1 * ι.right (ι.right.symm 1 * c.1)) = c.1
    rw [← rightNucleus_right_mul_aux ι c.2 1, one_mul, LinearEquiv.symm_apply_apply]
  right_inv d := Subtype.ext <| by
    have h := rightNucleus_right_mul_aux ι.symm d.2 1
    simp only [symm_right, LinearEquiv.symm_symm, one_mul] at h
    change ι.right (ι.right.symm 1 * ι.right.symm (ι.right 1 * d.1)) = d.1
    rw [← h, LinearEquiv.apply_symm_apply]
  map_mul' c₁ c₂ := Subtype.ext <| by
    change ι.right (ι.right.symm 1 * (c₁.1 * c₂.1)) =
      ι.right (ι.right.symm 1 * c₁.1) * ι.right (ι.right.symm 1 * c₂.1)
    rw [← sub_eq_zero.mp (mem_rightNucleus_iff.mp c₂.2 (ι.right.symm 1) c₁.1),
      rightNucleus_right_mul_aux ι c₂.2 (ι.right.symm 1 * c₁.1)]
  map_add' c₁ c₂ := Subtype.ext <| by dsimp; rw [mul_add, map_add]

@[simp, grind =] theorem coe_rightNucleusEquiv_eq_right (ι : Isotopy R A₁ A₂)
    (c : rightNucleus A₁) : (rightNucleusEquiv ι c).1 = ι.right (ι.right.symm 1 * c.1) := rfl
theorem coe_rightNucleusEquiv_eq_out (ι : Isotopy R A₁ A₂) (c : rightNucleus A₁) :
    (rightNucleusEquiv ι c).1 = ι.out (ι.out.symm 1 * c.1) := by
  rw [coe_rightNucleusEquiv_eq_right]
  simpa only [LinearEquiv.apply_symm_apply, one_mul] using
    (rightNucleus_out_mul_aux ι c.2 (ι.out.symm 1)).symm
theorem right_mul_rightNucleus (ι : Isotopy R A₁ A₂) (y : A₁) (c : rightNucleus A₁) :
    ι.right (y * c.1) = ι.right y * (rightNucleusEquiv ι c).1 := rightNucleus_right_mul_aux ι c.2 y
theorem out_mul_rightNucleus (ι : Isotopy R A₁ A₂) (z : A₁) (c : rightNucleus A₁) :
    ι.out (z * c.1) = ι.out z * (rightNucleusEquiv ι c).1 := rightNucleus_out_mul_aux ι c.2 z
@[simp, grind =] theorem rightNucleusEquiv_symm (ι : Isotopy R A₁ A₂) :
    (rightNucleusEquiv ι).symm = rightNucleusEquiv ι.symm := rfl

end NucleusTransport

section NucleusAlgTransport

variable {R A₁ A₂ : Type*} [CommRing R] [NonAssocRing A₁] [NonAssocRing A₂]
  [Module R A₁] [Module R A₂] [IsScalarTower R A₁ A₁] [SMulCommClass R A₁ A₁]
  [IsScalarTower R A₂ A₂] [SMulCommClass R A₂ A₂]

/-- Albert isotopy **middle nucleus `R`-algebra transport**. -/
@[expose] def middleNucleusAlgEquiv (ι : Isotopy R A₁ A₂) :
    middleNucleusSubalgebra R A₁ ≃ₐ[R] middleNucleusSubalgebra R A₂ where
  toFun c := ⟨(middleNucleusEquiv ι ⟨c.1, mem_middleNucleusSubalgebra_iff.mp c.2⟩).1,
    mem_middleNucleusSubalgebra_iff.mpr
      (middleNucleusEquiv ι ⟨c.1, mem_middleNucleusSubalgebra_iff.mp c.2⟩).2⟩
  invFun d := ⟨((middleNucleusEquiv ι).symm ⟨d.1, mem_middleNucleusSubalgebra_iff.mp d.2⟩).1,
    mem_middleNucleusSubalgebra_iff.mpr
      ((middleNucleusEquiv ι).symm ⟨d.1, mem_middleNucleusSubalgebra_iff.mp d.2⟩).2⟩
  left_inv c := Subtype.ext <| by
    dsimp only; exact congrArg Subtype.val
      ((middleNucleusEquiv ι).symm_apply_apply ⟨c.1, mem_middleNucleusSubalgebra_iff.mp c.2⟩)
  right_inv d := Subtype.ext <| by
    dsimp only; exact congrArg Subtype.val
      ((middleNucleusEquiv ι).apply_symm_apply ⟨d.1, mem_middleNucleusSubalgebra_iff.mp d.2⟩)
  map_mul' c₁ c₂ := Subtype.ext <| by
    dsimp only; simp only [MulMemClass.coe_mul]; exact congrArg Subtype.val
      ((middleNucleusEquiv ι).map_mul ⟨c₁.1, mem_middleNucleusSubalgebra_iff.mp c₁.2⟩
        ⟨c₂.1, mem_middleNucleusSubalgebra_iff.mp c₂.2⟩)
  map_add' c₁ c₂ := Subtype.ext <| by
    dsimp only; simp only [AddMemClass.coe_add]; exact congrArg Subtype.val
      ((middleNucleusEquiv ι).map_add ⟨c₁.1, mem_middleNucleusSubalgebra_iff.mp c₁.2⟩
        ⟨c₂.1, mem_middleNucleusSubalgebra_iff.mp c₂.2⟩)
  commutes' r := Subtype.ext <| by
    dsimp only; rw [coe_middleNucleusEquiv_eq_right, coe_algebraMap_middleNucleusSubalgebra,
      coe_algebraMap_middleNucleusSubalgebra, smul_mul_assoc, one_mul, map_smul,
      LinearEquiv.apply_symm_apply]

@[simp, grind =] theorem coe_middleNucleusAlgEquiv (ι : Isotopy R A₁ A₂)
    (c : middleNucleusSubalgebra R A₁) : (middleNucleusAlgEquiv ι c).1 =
      (middleNucleusEquiv ι ⟨c.1, mem_middleNucleusSubalgebra_iff.mp c.2⟩).1 := rfl

/-- Albert isotopy **left nucleus `R`-algebra transport**. -/
@[expose] def leftNucleusAlgEquiv (ι : Isotopy R A₁ A₂) :
    leftNucleusSubalgebra R A₁ ≃ₐ[R] leftNucleusSubalgebra R A₂ where
  toFun c := ⟨(leftNucleusEquiv ι ⟨c.1, mem_leftNucleusSubalgebra_iff.mp c.2⟩).1,
    mem_leftNucleusSubalgebra_iff.mpr
      (leftNucleusEquiv ι ⟨c.1, mem_leftNucleusSubalgebra_iff.mp c.2⟩).2⟩
  invFun d := ⟨((leftNucleusEquiv ι).symm ⟨d.1, mem_leftNucleusSubalgebra_iff.mp d.2⟩).1,
    mem_leftNucleusSubalgebra_iff.mpr
      ((leftNucleusEquiv ι).symm ⟨d.1, mem_leftNucleusSubalgebra_iff.mp d.2⟩).2⟩
  left_inv c := Subtype.ext <| by
    dsimp only; exact congrArg Subtype.val
      ((leftNucleusEquiv ι).symm_apply_apply ⟨c.1, mem_leftNucleusSubalgebra_iff.mp c.2⟩)
  right_inv d := Subtype.ext <| by
    dsimp only; exact congrArg Subtype.val
      ((leftNucleusEquiv ι).apply_symm_apply ⟨d.1, mem_leftNucleusSubalgebra_iff.mp d.2⟩)
  map_mul' c₁ c₂ := Subtype.ext <| by
    dsimp only; simp only [MulMemClass.coe_mul]; exact congrArg Subtype.val
      ((leftNucleusEquiv ι).map_mul ⟨c₁.1, mem_leftNucleusSubalgebra_iff.mp c₁.2⟩
        ⟨c₂.1, mem_leftNucleusSubalgebra_iff.mp c₂.2⟩)
  map_add' c₁ c₂ := Subtype.ext <| by
    dsimp only; simp only [AddMemClass.coe_add]; exact congrArg Subtype.val
      ((leftNucleusEquiv ι).map_add ⟨c₁.1, mem_leftNucleusSubalgebra_iff.mp c₁.2⟩
        ⟨c₂.1, mem_leftNucleusSubalgebra_iff.mp c₂.2⟩)
  commutes' r := Subtype.ext <| by
    dsimp only; rw [coe_leftNucleusEquiv_eq_left, coe_algebraMap_leftNucleusSubalgebra,
      coe_algebraMap_leftNucleusSubalgebra, smul_mul_assoc, one_mul, map_smul,
      LinearEquiv.apply_symm_apply]

@[simp, grind =] theorem coe_leftNucleusAlgEquiv (ι : Isotopy R A₁ A₂)
    (c : leftNucleusSubalgebra R A₁) : (leftNucleusAlgEquiv ι c).1 =
      (leftNucleusEquiv ι ⟨c.1, mem_leftNucleusSubalgebra_iff.mp c.2⟩).1 := rfl

/-- Albert isotopy **right nucleus `R`-algebra transport**. -/
@[expose] def rightNucleusAlgEquiv (ι : Isotopy R A₁ A₂) :
    rightNucleusSubalgebra R A₁ ≃ₐ[R] rightNucleusSubalgebra R A₂ where
  toFun c := ⟨(rightNucleusEquiv ι ⟨c.1, mem_rightNucleusSubalgebra_iff.mp c.2⟩).1,
    mem_rightNucleusSubalgebra_iff.mpr
      (rightNucleusEquiv ι ⟨c.1, mem_rightNucleusSubalgebra_iff.mp c.2⟩).2⟩
  invFun d := ⟨((rightNucleusEquiv ι).symm ⟨d.1, mem_rightNucleusSubalgebra_iff.mp d.2⟩).1,
    mem_rightNucleusSubalgebra_iff.mpr
      ((rightNucleusEquiv ι).symm ⟨d.1, mem_rightNucleusSubalgebra_iff.mp d.2⟩).2⟩
  left_inv c := Subtype.ext <| by
    dsimp only; exact congrArg Subtype.val
      ((rightNucleusEquiv ι).symm_apply_apply ⟨c.1, mem_rightNucleusSubalgebra_iff.mp c.2⟩)
  right_inv d := Subtype.ext <| by
    dsimp only; exact congrArg Subtype.val
      ((rightNucleusEquiv ι).apply_symm_apply ⟨d.1, mem_rightNucleusSubalgebra_iff.mp d.2⟩)
  map_mul' c₁ c₂ := Subtype.ext <| by
    dsimp only; simp only [MulMemClass.coe_mul]; exact congrArg Subtype.val
      ((rightNucleusEquiv ι).map_mul ⟨c₁.1, mem_rightNucleusSubalgebra_iff.mp c₁.2⟩
        ⟨c₂.1, mem_rightNucleusSubalgebra_iff.mp c₂.2⟩)
  map_add' c₁ c₂ := Subtype.ext <| by
    dsimp only; simp only [AddMemClass.coe_add]; exact congrArg Subtype.val
      ((rightNucleusEquiv ι).map_add ⟨c₁.1, mem_rightNucleusSubalgebra_iff.mp c₁.2⟩
        ⟨c₂.1, mem_rightNucleusSubalgebra_iff.mp c₂.2⟩)
  commutes' r := Subtype.ext <| by
    dsimp only; rw [coe_rightNucleusEquiv_eq_right, coe_algebraMap_rightNucleusSubalgebra,
      coe_algebraMap_rightNucleusSubalgebra, mul_smul_comm, mul_one, map_smul,
      LinearEquiv.apply_symm_apply]

@[simp, grind =] theorem coe_rightNucleusAlgEquiv (ι : Isotopy R A₁ A₂)
    (c : rightNucleusSubalgebra R A₁) : (rightNucleusAlgEquiv ι c).1 =
      (rightNucleusEquiv ι ⟨c.1, mem_rightNucleusSubalgebra_iff.mp c.2⟩).1 := rfl

end NucleusAlgTransport

end Isotopy

end PaperLib.NonAssocRing

/-! ### 2. `X ^ m - C a` Petit helpers and reciprocal cyclic isotopy -/

noncomputable section

namespace PaperLib.OreExtension

open TauCeti (OreExtension SigmaDerivation)
open TauCeti.OreExtension _root_.NonAssocRing

section PetitXPowSubCAPI

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]

/-- Underlying Ore polynomial of `PetitAlgebra.monomialBasis i` is `X ^ (i : ℕ)`. -/
theorem PetitAlgebra.toOre_monomialBasis {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}
    {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff) (hm : 1 ≤ f.natDegree)
    (i : Fin f.natDegree) :
    (PetitAlgebra.monomialBasis (hf := hf) (hm := hm) i).toOre = X ^ (i : ℕ) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · let _ : Subsingleton (OreExtension σ δ) := toFinsupp_injective.subsingleton
    exact Subsingleton.elim _ _
  · rw [PetitAlgebra.monomialBasis_apply,
      PetitAlgebra.toOre_ofOre_of_natDegree_lt (by rw [natDegree_X_pow]; exact i.2)]

/-- Right multiplication by `toPetitC c` on `x • monomialBasis i` when `δ = 0`. -/
theorem PetitAlgebra.smul_monomialBasis_mul_toPetitC {σ : R →ₐ[k] R}
    {f : OreExtension σ 0} (hf : IsUnit f.leadingCoeff) (hm : 1 ≤ f.natDegree)
    (x c : R) (i : Fin f.natDegree) :
    (x • PetitAlgebra.monomialBasis (hf := hf) (hm := hm) i) * PetitAlgebra.toPetitC c =
      (x * (σ : R → R)^[(i : ℕ)] c) • PetitAlgebra.monomialBasis (hf := hf) (hm := hm) i := by
  apply PetitAlgebra.ext
  have hdeg : ((C (σ := σ) (δ := 0) x * X ^ (i : ℕ)) * C c).natDegree < f.natDegree := by
    rcases subsingleton_or_nontrivial R with _ | _
    · let _ : Subsingleton (OreExtension σ 0) := toFinsupp_injective.subsingleton
      rw [Subsingleton.elim ((C x * X ^ (i : ℕ)) * C c) 0, natDegree_zero]; exact hm
    · refine (natDegree_mul_le _ _).trans_lt ?_; rw [natDegree_C, add_zero]
      refine (natDegree_mul_le _ _).trans_lt ?_
      rw [natDegree_C, natDegree_X_pow, zero_add]; exact i.2
  rw [PetitAlgebra.toOre_mul, PetitAlgebra.toOre_smul_R, PetitAlgebra.toOre_monomialBasis,
    PetitAlgebra.toOre_toPetitC, PetitAlgebra.toOre_smul_R, PetitAlgebra.toOre_monomialBasis,
    modByUnit_of_natDegree_lt hf hdeg, mul_assoc, X_pow_mul_C_zero, ← mul_assoc, ← C_mul]

/-- Remainder of `X ^ (m + r)` modulo `X ^ m - C a` when `r < m`. -/
theorem PetitAlgebra.ofOre_X_pow_add {σ : R →ₐ[k] R} {m : ℕ} (hm : 1 ≤ m) {a : R}
    (hf : IsUnit (X (σ := σ) (δ := 0) ^ m - C a).leadingCoeff)
    (hmdeg : 1 ≤ (X (σ := σ) (δ := 0) ^ m - C a).natDegree) {r : ℕ} (hr : r < m) :
    PetitAlgebra.ofOre (hf := hf) (hm := hmdeg) (X ^ (m + r)) =
      ((σ : R → R)^[r] a) • PetitAlgebra.monomialBasis (hf := hf) (hm := hmdeg) ⟨r, by
        rcases subsingleton_or_nontrivial R with _ | _
        · exact False.elim (by
            have h0 := @Subsingleton.elim (OreExtension σ 0) toFinsupp_injective.subsingleton
              (X ^ m - C a) 0
            rw [h0, natDegree_zero] at hmdeg; omega)
        · exact Nat.lt_of_lt_of_eq hr (natDegree_X_pow_sub_C hm a).symm⟩ := by
  apply PetitAlgebra.ext
  have heq : X (σ := σ) (δ := 0) ^ (m + r) =
      X ^ r * (X ^ m - C a) + C ((σ : R → R)^[r] a) * X ^ r := by
    rw [mul_sub, ← pow_add, Nat.add_comm r m, X_pow_mul_C_zero, sub_add_cancel]
  have hdeg : C (σ := σ) (δ := 0) ((σ : R → R)^[r] a) * X ^ r = 0 ∨
      (C (σ := σ) (δ := 0) ((σ : R → R)^[r] a) * X ^ r).natDegree <
        (X (σ := σ) (δ := 0) ^ m - C a).natDegree := by
    rcases subsingleton_or_nontrivial R with _ | _
    · let _ : Subsingleton (OreExtension σ 0) := toFinsupp_injective.subsingleton
      exact Or.inl (Subsingleton.elim _ _)
    · refine Or.inr ?_; rw [natDegree_X_pow_sub_C hm a]
      exact (natDegree_mul_le _ _).trans_lt (by simp [natDegree_C, natDegree_X_pow, hr])
  rw [PetitAlgebra.toOre_ofOre, ← (eq_divByUnit_and_modByUnit_of_eq hf heq hdeg).2,
    PetitAlgebra.toOre_smul_R, PetitAlgebra.toOre_monomialBasis]

/-- Multiplication of `x • monomialBasis i` and `y • monomialBasis j` for `X ^ m - C a` when
`i + j < f.natDegree`. -/
theorem PetitAlgebra.smul_monomialBasis_mul_of_lt {σ : R →ₐ[k] R} {m : ℕ} (_hm : 1 ≤ m) {a : R}
    (hf : IsUnit (X (σ := σ) (δ := 0) ^ m - C a).leadingCoeff)
    (hmdeg : 1 ≤ (X (σ := σ) (δ := 0) ^ m - C a).natDegree)
    (x y : R) (i j : Fin (X (σ := σ) (δ := 0) ^ m - C a).natDegree)
    (hlt : (i : ℕ) + (j : ℕ) < (X (σ := σ) (δ := 0) ^ m - C a).natDegree) :
    (x • PetitAlgebra.monomialBasis (hf := hf) (hm := hmdeg) i) *
        (y • PetitAlgebra.monomialBasis (hf := hf) (hm := hmdeg) j) =
      (x * (σ : R → R)^[(i : ℕ)] y) •
        PetitAlgebra.monomialBasis (hf := hf) (hm := hmdeg) ⟨(i : ℕ) + (j : ℕ), hlt⟩ := by
  apply PetitAlgebra.ext
  have hdeg : (C (σ := σ) (δ := 0) (x * (σ : R → R)^[(i : ℕ)] y) *
      X ^ ((i : ℕ) + (j : ℕ))).natDegree < (X (σ := σ) (δ := 0) ^ m - C a).natDegree := by
    rcases subsingleton_or_nontrivial R with _ | _
    · let _ : Subsingleton (OreExtension σ 0) := toFinsupp_injective.subsingleton
      rw [Subsingleton.elim (C _ * X ^ _) 0, natDegree_zero]; exact hmdeg
    · refine (natDegree_mul_le _ _).trans_lt ?_
      rw [natDegree_C, natDegree_X_pow, zero_add]; exact hlt
  rw [PetitAlgebra.toOre_mul, PetitAlgebra.toOre_smul_R, PetitAlgebra.toOre_smul_R,
    PetitAlgebra.toOre_monomialBasis, PetitAlgebra.toOre_monomialBasis,
    PetitAlgebra.toOre_smul_R, PetitAlgebra.toOre_monomialBasis, mul_assoc,
    ← mul_assoc (X ^ (i : ℕ)), X_pow_mul_C_zero, mul_assoc (C _), ← pow_add,
    ← mul_assoc, ← C_mul, modByUnit_of_natDegree_lt hf hdeg]

/-- Multiplication of `x • monomialBasis i` and `y • monomialBasis j` for `X ^ m - C a` when
`m ≤ i + j`. -/
theorem PetitAlgebra.smul_monomialBasis_mul_of_le {σ : R →ₐ[k] R} {m : ℕ} (hm : 1 ≤ m) {a : R}
    (hf : IsUnit (X (σ := σ) (δ := 0) ^ m - C a).leadingCoeff)
    (hmdeg : 1 ≤ (X (σ := σ) (δ := 0) ^ m - C a).natDegree)
    (x y : R) (i j : Fin (X (σ := σ) (δ := 0) ^ m - C a).natDegree)
    (hle : m ≤ (i : ℕ) + (j : ℕ)) :
    (x • PetitAlgebra.monomialBasis (hf := hf) (hm := hmdeg) i) *
        (y • PetitAlgebra.monomialBasis (hf := hf) (hm := hmdeg) j) =
      (x * (σ : R → R)^[(i : ℕ)] y * (σ : R → R)^[(i : ℕ) + (j : ℕ) - m] a) •
        PetitAlgebra.monomialBasis (hf := hf) (hm := hmdeg) ⟨(i : ℕ) + (j : ℕ) - m, by
          rcases subsingleton_or_nontrivial R with _ | _
          · exact False.elim (by
              have h0 := @Subsingleton.elim (OreExtension σ 0) toFinsupp_injective.subsingleton
                (X ^ m - C a) 0
              rw [h0, natDegree_zero] at hmdeg; omega)
          · have hdeg := natDegree_X_pow_sub_C (σ := σ) (δ := 0) hm a
            exact Nat.lt_of_lt_of_eq (by
              have _hi := Nat.lt_of_lt_of_eq i.2 hdeg; have _hj := Nat.lt_of_lt_of_eq j.2 hdeg
              omega) hdeg.symm⟩ := by
  rcases subsingleton_or_nontrivial R with _ | _
  · let _ : Subsingleton (OreExtension σ 0) := toFinsupp_injective.subsingleton
    exact PetitAlgebra.ext (Subsingleton.elim _ _)
  · have hdeg := natDegree_X_pow_sub_C (σ := σ) (δ := 0) hm a
    have _hi := Nat.lt_of_lt_of_eq i.2 hdeg; have _hj := Nat.lt_of_lt_of_eq j.2 hdeg
    set r : ℕ := (i : ℕ) + (j : ℕ) - m
    have hr : r < m := by omega
    have hadd : m + r = (i : ℕ) + (j : ℕ) := by omega
    have h1 : (x • PetitAlgebra.monomialBasis (hf := hf) (hm := hmdeg) i) *
        (y • PetitAlgebra.monomialBasis (hf := hf) (hm := hmdeg) j) =
        (x * (σ : R → R)^[(i : ℕ)] y) •
          PetitAlgebra.ofOre (hf := hf) (hm := hmdeg) (X ^ (m + r)) := by
      apply PetitAlgebra.ext
      rw [PetitAlgebra.toOre_mul, PetitAlgebra.toOre_smul_R, PetitAlgebra.toOre_smul_R,
        PetitAlgebra.toOre_monomialBasis, PetitAlgebra.toOre_monomialBasis,
        PetitAlgebra.toOre_smul_R, PetitAlgebra.toOre_ofOre, mul_assoc,
        ← mul_assoc (X ^ (i : ℕ)), X_pow_mul_C_zero, mul_assoc (C _), ← pow_add,
        ← mul_assoc, ← C_mul, hadd, modByUnit_C_mul]
    rw [h1, PetitAlgebra.ofOre_X_pow_add hm hf hmdeg hr, smul_smul, mul_assoc]

end PetitXPowSubCAPI

section MonomialSemilinearEquiv

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Monomial `α`-semilinear `F`-linear equivalence `PetitAlgebra hf₁ hm₁ ≃ₗ[F] PetitAlgebra hf₂ hm₂`
sending `x • monomialBasis i` to `(u i * α x) • monomialBasis (π i)`. -/
@[expose] def PetitAlgebra.monomialSemilinearEquiv {σ₁ σ₂ : K ≃ₐ[F] K}
    {f₁ : OreExtension σ₁.toAlgHom 0} {f₂ : OreExtension σ₂.toAlgHom 0}
    (hf₁ : IsUnit f₁.leadingCoeff) (hm₁ : 1 ≤ f₁.natDegree)
    (hf₂ : IsUnit f₂.leadingCoeff) (hm₂ : 1 ≤ f₂.natDegree)
    (α : K ≃ₐ[F] K) (π : Fin f₁.natDegree ≃ Fin f₂.natDegree) (u : Fin f₁.natDegree → Kˣ) :
    PetitAlgebra hf₁ hm₁ ≃ₗ[F] PetitAlgebra hf₂ hm₂ where
  toFun x := ∑ i : Fin f₁.natDegree,
    ((u i : K) * α ((PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)).repr x i)) •
      PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂) (π i)
  invFun y := ∑ j : Fin f₂.natDegree,
    α.symm (((u (π.symm j) : K)⁻¹) *
      (PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)).repr y j) •
      PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁) (π.symm j)
  map_add' x₁ x₂ := by
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply]; rw [← algebraMap_smul K c x, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, AlgEquiv.commutes, mul_left_comm,
      mul_smul, algebraMap_smul]
  left_inv x := by
    simp only [map_sum, map_smul, PetitAlgebra.monomialBasis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finset.sum_apply', Finsupp.single_apply]
    have hswap : ∀ j : Fin f₂.natDegree, (∑ i : Fin f₁.natDegree,
        if π i = j then (u i : K) * α (PetitAlgebra.monomialBasis.repr x i) else 0) =
        (u (π.symm j) : K) * α (PetitAlgebra.monomialBasis.repr x (π.symm j)) := fun j ↦ by
      rw [Finset.sum_eq_single (π.symm j)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte]
      · intro i _ hne
        simp only [show π i ≠ j from fun h ↦ hne (π.eq_symm_apply.mpr h), ↓reduceIte]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    simp only [hswap, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul,
      AlgEquiv.symm_apply_apply]
    rw [Equiv.sum_comp π.symm fun i ↦ PetitAlgebra.monomialBasis.repr x i •
      PetitAlgebra.monomialBasis i]
    exact PetitAlgebra.monomialBasis.sum_repr x
  right_inv y := by
    simp only [map_sum, map_smul, PetitAlgebra.monomialBasis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finset.sum_apply', Finsupp.single_apply]
    trans ∑ i : Fin f₁.natDegree,
        (PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)).repr y (π i) •
          PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂) (π i)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (π i)]
      · simp only [Equiv.symm_apply_apply, ↓reduceIte, AlgEquiv.apply_symm_apply,
          mul_inv_cancel_left₀ (Units.ne_zero _)]
      · intro j _ hne
        simp only [show π.symm j ≠ i from fun h ↦ hne (π.symm_apply_eq.mp h), ↓reduceIte, map_zero]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    · rw [Equiv.sum_comp π fun j ↦ PetitAlgebra.monomialBasis.repr y j •
        PetitAlgebra.monomialBasis j]
      exact PetitAlgebra.monomialBasis.sum_repr y

/-- Evaluating `PetitAlgebra.monomialSemilinearEquiv` on `x • monomialBasis i`. -/
@[grind =]
theorem PetitAlgebra.monomialSemilinearEquiv_smul_monomialBasis {σ₁ σ₂ : K ≃ₐ[F] K}
    {f₁ : OreExtension σ₁.toAlgHom 0} {f₂ : OreExtension σ₂.toAlgHom 0}
    (hf₁ : IsUnit f₁.leadingCoeff) (hm₁ : 1 ≤ f₁.natDegree)
    (hf₂ : IsUnit f₂.leadingCoeff) (hm₂ : 1 ≤ f₂.natDegree)
    (α : K ≃ₐ[F] K) (π : Fin f₁.natDegree ≃ Fin f₂.natDegree) (u : Fin f₁.natDegree → Kˣ)
    (x : K) (i : Fin f₁.natDegree) :
    PetitAlgebra.monomialSemilinearEquiv hf₁ hm₁ hf₂ hm₂ α π u
        (x • PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁) i) =
      ((u i : K) * α x) • PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂) (π i) := by
  dsimp only [PetitAlgebra.monomialSemilinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [map_smul, PetitAlgebra.monomialBasis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finset.sum_eq_single i]
  · rw [Finsupp.single_eq_same]
  · intro j _ hji; rw [Finsupp.single_eq_of_ne hji, map_zero, mul_zero, zero_smul]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

end MonomialSemilinearEquiv

section ReciprocalCyclicIsotopy

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private lemma algEquiv_iterate_eq_pow (τ : K ≃ₐ[F] K) (n : ℕ) (x : K) :
    (τ.toAlgHom : K → K)^[n] x = (τ ^ n) x := by
  change (τ : K → K)^[n] x = (τ ^ n) x; rw [AlgEquiv.coe_pow]

private lemma algEquiv_inv_pow_eq_pow_sub (τ : K ≃ₐ[F] K) {m : ℕ} (hord : τ ^ m = 1)
    {i : ℕ} (hi : i < m) (x : K) : τ⁻¹ ((τ⁻¹ ^ i) x) = (τ ^ (m - 1 - i)) x := by
  rw [← AlgEquiv.mul_apply, ← pow_succ']
  have h1 : τ ^ (m - 1 - i) * τ ^ (i + 1) = 1 := by
    rw [← pow_add, show m - 1 - i + (i + 1) = m by omega, hord]
  rw [inv_pow, ← eq_inv_of_mul_eq_one_left h1]

private lemma algEquiv_inv_mul_pow_cancel (τ : K ≃ₐ[F] K) {m : ℕ} (hord : τ ^ m = 1)
    {r : ℕ} (hr : r < m) (a : K) (ha : a ≠ 0) :
    τ⁻¹ ((τ⁻¹ ^ r) a) * (τ ^ (m - 1 - r)) a⁻¹ = 1 := by
  rw [algEquiv_inv_pow_eq_pow_sub τ hord hr a, ← map_mul, mul_inv_cancel₀ ha, map_one]

private lemma reciprocalIsotopy_map_mul_term (σ : K ≃ₐ[F] K) {m : ℕ} (hm : 2 ≤ m) (hord : σ ^ m = 1)
    {a : K} (ha : a ≠ 0)
    (hf₁ : IsUnit (X (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0) ^ m - C a).leadingCoeff)
    (hm₁ : 1 ≤ (X (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0) ^ m - C a).natDegree)
    (hf₂ : IsUnit (X (σ := σ.toAlgHom) (δ := 0) ^ m - C a⁻¹).leadingCoeff)
    (hm₂ : 1 ≤ (X (σ := σ.toAlgHom) (δ := 0) ^ m - C a⁻¹).natDegree)
    (rev neg : Fin (X (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0) ^ m - C a).natDegree ≃
      Fin (X (σ := σ.toAlgHom) (δ := 0) ^ m - C a⁻¹).natDegree)
    (hrev : ∀ k, (rev k).1 = m - 1 - k.1)
    (hneg : ∀ k, (neg k).1 = if k.1 = 0 then 0 else m - k.1)
    (uR uO : Fin (X (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0) ^ m - C a).natDegree → Kˣ)
    (huR : ∀ i, uR i = if i.1 = 0 then Units.mk0 a⁻¹ (inv_ne_zero ha) else 1)
    (huO : ∀ r, (uO r : K) = (σ ^ (m - 1 - r.1)) a⁻¹) (cx cy : K)
    (i j : Fin (X (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0) ^ m - C a).natDegree) :
    PetitAlgebra.monomialSemilinearEquiv hf₁ hm₁ hf₂ hm₂ σ⁻¹ rev uO
        ((cx • PetitAlgebra.monomialBasis i) * (cy • PetitAlgebra.monomialBasis j)) =
      PetitAlgebra.monomialSemilinearEquiv hf₁ hm₁ hf₂ hm₂ σ⁻¹ rev (fun _ ↦ 1)
          (cx • PetitAlgebra.monomialBasis i) *
        PetitAlgebra.monomialSemilinearEquiv hf₁ hm₁ hf₂ hm₂ 1 neg uR
          (cy • PetitAlgebra.monomialBasis j) := by
  have hdeg₁ :=
    natDegree_X_pow_sub_C (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0) (m := m) (by omega) a
  have hdeg₂ := natDegree_X_pow_sub_C (σ := σ.toAlgHom) (δ := 0) (m := m) (by omega) a⁻¹
  have hi1 := Nat.lt_of_lt_of_eq i.2 hdeg₁; have hj1 := Nat.lt_of_lt_of_eq j.2 hdeg₁
  simp only [PetitAlgebra.monomialSemilinearEquiv_smul_monomialBasis]
  by_cases hj0 : j.1 = 0
  · have hlt₁ := Nat.lt_of_lt_of_eq (by omega : i.1 + j.1 < m) hdeg₁.symm
    have hlt₂ : (rev i).1 + (neg j).1 < (X (σ := σ.toAlgHom) (δ := 0) ^ m - C a⁻¹).natDegree :=
      Nat.lt_of_lt_of_eq (by simp only [hrev, hneg, hj0, ↓reduceIte]; omega) hdeg₂.symm
    rw [PetitAlgebra.smul_monomialBasis_mul_of_lt (by omega) hf₁ hm₁ cx cy i j hlt₁,
      PetitAlgebra.monomialSemilinearEquiv_smul_monomialBasis,
      PetitAlgebra.smul_monomialBasis_mul_of_lt (by omega) hf₂ hm₂ _ _ (rev i) (neg j) hlt₂]
    simp only [huO, huR, hj0, ↓reduceIte, Units.val_mk0, Units.val_one, one_mul, AlgEquiv.one_apply,
      map_mul, algEquiv_iterate_eq_pow]
    rw [algEquiv_inv_pow_eq_pow_sub σ hord hi1 cy,
      show (σ ^ (m - 1 - (i.1 + 0))) a⁻¹ * (σ⁻¹ cx * (σ ^ (m - 1 - i.1)) cy) =
        σ⁻¹ cx * ((σ ^ (rev i).1) a⁻¹ * (σ ^ (rev i).1) cy) by rw [hrev, Nat.add_zero]; ring,
      show rev ⟨i.1 + 0, by simpa only [hj0] using hlt₁⟩ = ⟨(rev i).1 + (neg j).1, hlt₂⟩ by
        ext; simp only [hrev, hneg, hj0, ↓reduceIte]; omega]
  · have huRj : (uR j : K) = 1 := by simp [huR, hj0]
    by_cases hsum : i.1 + j.1 < m
    · have hlt₁ := Nat.lt_of_lt_of_eq hsum hdeg₁.symm
      have hle₂ : m ≤ (rev i).1 + (neg j).1 := by simp only [hrev, hneg, hj0, ↓reduceIte]; omega
      rw [PetitAlgebra.smul_monomialBasis_mul_of_lt (by omega) hf₁ hm₁ cx cy i j hlt₁,
        PetitAlgebra.monomialSemilinearEquiv_smul_monomialBasis,
        PetitAlgebra.smul_monomialBasis_mul_of_le (by omega) hf₂ hm₂ _ _ (rev i) (neg j) hle₂]
      simp only [huO, huRj, Units.val_one, one_mul, AlgEquiv.one_apply, map_mul,
        algEquiv_iterate_eq_pow]
      rw [algEquiv_inv_pow_eq_pow_sub σ hord hi1 cy,
        show (σ ^ (m - 1 - (i.1 + j.1))) a⁻¹ * (σ⁻¹ cx * (σ ^ (m - 1 - i.1)) cy) =
          σ⁻¹ cx * (σ ^ (rev i).1) cy * (σ ^ ((rev i).1 + (neg j).1 - m)) a⁻¹ by
          simp only [hrev, hneg, hj0, ↓reduceIte]
          rw [show m - 1 - i.1 + (m - j.1) - m = m - 1 - (i.1 + j.1) by omega]; ring,
        show rev ⟨i.1 + j.1, hlt₁⟩ = ⟨(rev i).1 + (neg j).1 - m, by
            have _h1 := Nat.lt_of_lt_of_eq (rev i).2 hdeg₂
            have _h2 := Nat.lt_of_lt_of_eq (neg j).2 hdeg₂
            exact Nat.lt_of_lt_of_eq (by omega) hdeg₂.symm⟩ by
          ext; simp only [hrev, hneg, hj0, ↓reduceIte]; omega]
    · have hle₁ : m ≤ i.1 + j.1 := Nat.le_of_not_lt hsum
      have hlt₂ : (rev i).1 + (neg j).1 < (X (σ := σ.toAlgHom) (δ := 0) ^ m - C a⁻¹).natDegree :=
        Nat.lt_of_lt_of_eq (by simp only [hrev, hneg, hj0, ↓reduceIte]; omega) hdeg₂.symm
      rw [PetitAlgebra.smul_monomialBasis_mul_of_le (by omega) hf₁ hm₁ cx cy i j hle₁,
        PetitAlgebra.monomialSemilinearEquiv_smul_monomialBasis,
        PetitAlgebra.smul_monomialBasis_mul_of_lt (by omega) hf₂ hm₂ _ _ (rev i) (neg j) hlt₂]
      have hr : i.1 + j.1 - m < m := by omega
      simp only [huO, huRj, Units.val_one, one_mul, AlgEquiv.one_apply, map_mul,
        algEquiv_iterate_eq_pow]
      have hprod_eq : (σ ^ (m - 1 - (i.1 + j.1 - m))) a⁻¹ *
          (σ⁻¹ cx * σ⁻¹ ((σ⁻¹ ^ i.1) cy) * σ⁻¹ ((σ⁻¹ ^ (i.1 + j.1 - m)) a)) =
          (σ⁻¹ cx * (σ ^ (rev i).1) cy) *
            (σ⁻¹ ((σ⁻¹ ^ (i.1 + j.1 - m)) a) * (σ ^ (m - 1 - (i.1 + j.1 - m))) a⁻¹) := by
        rw [hrev, algEquiv_inv_pow_eq_pow_sub σ hord hi1 cy]; ring
      rw [hprod_eq, algEquiv_inv_mul_pow_cancel σ hord hr a ha, mul_one,
        show rev ⟨i.1 + j.1 - m, Nat.lt_of_lt_of_eq hr hdeg₁.symm⟩ =
          ⟨(rev i).1 + (neg j).1, hlt₂⟩ by ext; simp only [hrev, hneg, hj0, ↓reduceIte]; omega]

/-- Multiplication compatibility for `reciprocalIsotopy`. -/
theorem reciprocalIsotopy_map_mul (σ : K ≃ₐ[F] K) {m : ℕ} (hm : 2 ≤ m) (hord : σ ^ m = 1)
    {a : K} (ha : a ≠ 0)
    (hf₁ : IsUnit (X (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0) ^ m - C a).leadingCoeff)
    (hm₁ : 1 ≤ (X (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0) ^ m - C a).natDegree)
    (hf₂ : IsUnit (X (σ := σ.toAlgHom) (δ := 0) ^ m - C a⁻¹).leadingCoeff)
    (hm₂ : 1 ≤ (X (σ := σ.toAlgHom) (δ := 0) ^ m - C a⁻¹).natDegree)
    (x y : PetitAlgebra hf₁ hm₁) :
    let hdeg₁ := natDegree_X_pow_sub_C (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0) (by omega) a
    let hdeg₂ := natDegree_X_pow_sub_C (σ := σ.toAlgHom) (δ := 0) (by omega) a⁻¹
    let rev : Fin _ ≃ Fin _ :=
      { toFun := fun i ↦ ⟨m - 1 - i.1,
          Nat.lt_of_lt_of_eq (by have := Nat.lt_of_lt_of_eq i.2 hdeg₁; omega) hdeg₂.symm⟩
        invFun := fun j ↦ ⟨m - 1 - j.1,
          Nat.lt_of_lt_of_eq (by have := Nat.lt_of_lt_of_eq j.2 hdeg₂; omega) hdeg₁.symm⟩
        left_inv := fun i ↦ Fin.ext (by have := Nat.lt_of_lt_of_eq i.2 hdeg₁; dsimp; omega)
        right_inv := fun j ↦ Fin.ext (by have := Nat.lt_of_lt_of_eq j.2 hdeg₂; dsimp; omega) }
    let neg : Fin _ ≃ Fin _ :=
      { toFun := fun i ↦ ⟨if i.1 = 0 then 0 else m - i.1, Nat.lt_of_lt_of_eq (by
          have := Nat.lt_of_lt_of_eq i.2 hdeg₁; split_ifs <;> omega) hdeg₂.symm⟩
        invFun := fun j ↦ ⟨if j.1 = 0 then 0 else m - j.1, Nat.lt_of_lt_of_eq (by
          have := Nat.lt_of_lt_of_eq j.2 hdeg₂; split_ifs <;> omega) hdeg₁.symm⟩
        left_inv := fun i ↦ Fin.ext (by
          have := Nat.lt_of_lt_of_eq i.2 hdeg₁; dsimp; split_ifs <;> omega)
        right_inv := fun j ↦ Fin.ext (by
          have := Nat.lt_of_lt_of_eq j.2 hdeg₂; dsimp; split_ifs <;> omega) }
    let uR : Fin _ → Kˣ := fun i ↦ if i.1 = 0 then Units.mk0 a⁻¹ (inv_ne_zero ha) else 1
    let uO : Fin _ → Kˣ := fun r ↦ Units.mk0 ((σ ^ (m - 1 - r.1)) a⁻¹)
      (fun h ↦ inv_ne_zero ha ((σ ^ (m - 1 - r.1)).injective (h.trans (map_zero _).symm)))
    PetitAlgebra.monomialSemilinearEquiv hf₁ hm₁ hf₂ hm₂ σ⁻¹ rev uO (x * y) =
      PetitAlgebra.monomialSemilinearEquiv hf₁ hm₁ hf₂ hm₂ σ⁻¹ rev (fun _ ↦ 1) x *
        PetitAlgebra.monomialSemilinearEquiv hf₁ hm₁ hf₂ hm₂ 1 neg uR y := by
  intro hdeg₁ hdeg₂ rev neg uR uO
  conv_lhs => rw [← (PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)).sum_repr x,
    ← (PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)).sum_repr y]
  conv_rhs => rw [← (PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)).sum_repr x,
    ← (PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)).sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
    reciprocalIsotopy_map_mul_term σ hm hord ha hf₁ hm₁ hf₂ hm₂ rev neg (fun _ ↦ rfl)
      (fun _ ↦ rfl) uR uO (fun _ ↦ rfl) (fun _ ↦ rfl) _ _ i j

/-- **Opposite/Reciprocal Cyclic Petit Isotopy**: when `σ ^ m = 1` (`2 ≤ m`) and `a ≠ 0`, the
Petit remainder algebras for `(X ^ m - C a, σ⁻¹)` and `(X ^ m - C a⁻¹, σ)` are Albert isotopic
over `F`. -/
@[expose] def reciprocalIsotopy (σ : K ≃ₐ[F] K) {m : ℕ} (hm : 2 ≤ m) (hord : σ ^ m = 1)
    {a : K} (ha : a ≠ 0) :
    NonAssocRing.Isotopy F
      (PetitAlgebra
        (f := X (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0) ^ m - C a)
        (monic_X_pow_sub_C (by omega) a).isUnit_leadingCoeff
        (by rw [natDegree_X_pow_sub_C (by omega) a]; omega))
      (PetitAlgebra
        (f := X (σ := σ.toAlgHom) (δ := 0) ^ m - C a⁻¹)
        (monic_X_pow_sub_C (by omega) a⁻¹).isUnit_leadingCoeff
        (by rw [natDegree_X_pow_sub_C (by omega) a⁻¹]; omega)) :=
  let hf₁ := (monic_X_pow_sub_C (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0)
    (by omega) a).isUnit_leadingCoeff
  let hm₁ : 1 ≤ (X (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0) ^ m - C a).natDegree := by
    rw [natDegree_X_pow_sub_C (by omega) a]; omega
  let hf₂ := (monic_X_pow_sub_C (σ := σ.toAlgHom) (δ := 0) (by omega) a⁻¹).isUnit_leadingCoeff
  let hm₂ : 1 ≤ (X (σ := σ.toAlgHom) (δ := 0) ^ m - C a⁻¹).natDegree := by
    rw [natDegree_X_pow_sub_C (by omega) a⁻¹]; omega
  let hdeg₁ := natDegree_X_pow_sub_C (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0) (by omega) a
  let hdeg₂ := natDegree_X_pow_sub_C (σ := σ.toAlgHom) (δ := 0) (by omega) a⁻¹
  let rev : Fin _ ≃ Fin _ :=
    { toFun := fun i ↦ ⟨m - 1 - i.1,
        Nat.lt_of_lt_of_eq (by have := Nat.lt_of_lt_of_eq i.2 hdeg₁; omega) hdeg₂.symm⟩
      invFun := fun j ↦ ⟨m - 1 - j.1,
        Nat.lt_of_lt_of_eq (by have := Nat.lt_of_lt_of_eq j.2 hdeg₂; omega) hdeg₁.symm⟩
      left_inv := fun i ↦ Fin.ext (by have := Nat.lt_of_lt_of_eq i.2 hdeg₁; dsimp; omega)
      right_inv := fun j ↦ Fin.ext (by have := Nat.lt_of_lt_of_eq j.2 hdeg₂; dsimp; omega) }
  let neg : Fin _ ≃ Fin _ :=
    { toFun := fun i ↦ ⟨if i.1 = 0 then 0 else m - i.1, Nat.lt_of_lt_of_eq (by
        have := Nat.lt_of_lt_of_eq i.2 hdeg₁; split_ifs <;> omega) hdeg₂.symm⟩
      invFun := fun j ↦ ⟨if j.1 = 0 then 0 else m - j.1, Nat.lt_of_lt_of_eq (by
        have := Nat.lt_of_lt_of_eq j.2 hdeg₂; split_ifs <;> omega) hdeg₁.symm⟩
      left_inv := fun i ↦ Fin.ext (by
        have := Nat.lt_of_lt_of_eq i.2 hdeg₁; dsimp; split_ifs <;> omega)
      right_inv := fun j ↦ Fin.ext (by
        have := Nat.lt_of_lt_of_eq j.2 hdeg₂; dsimp; split_ifs <;> omega) }
  let uR : Fin _ → Kˣ := fun i ↦ if i.1 = 0 then Units.mk0 a⁻¹ (inv_ne_zero ha) else 1
  let uO : Fin _ → Kˣ := fun r ↦ Units.mk0 ((σ ^ (m - 1 - r.1)) a⁻¹)
    (fun h ↦ inv_ne_zero ha ((σ ^ (m - 1 - r.1)).injective (h.trans (map_zero _).symm)))
  { left := PetitAlgebra.monomialSemilinearEquiv hf₁ hm₁ hf₂ hm₂ σ⁻¹ rev fun _ ↦ 1
    right := PetitAlgebra.monomialSemilinearEquiv hf₁ hm₁ hf₂ hm₂ 1 neg uR
    out := PetitAlgebra.monomialSemilinearEquiv hf₁ hm₁ hf₂ hm₂ σ⁻¹ rev uO
    map_mul' := reciprocalIsotopy_map_mul σ hm hord ha hf₁ hm₁ hf₂ hm₂ }

@[grind =]
theorem reciprocalIsotopy_left_smul_monomialBasis (σ : K ≃ₐ[F] K) {m : ℕ} (hm : 2 ≤ m)
    (hord : σ ^ m = 1) {a : K} (ha : a ≠ 0) (x : K)
    (i : Fin (X (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0) ^ m - C a).natDegree) :
    (reciprocalIsotopy σ hm hord ha).left (x • PetitAlgebra.monomialBasis i) =
      (σ⁻¹ x) • PetitAlgebra.monomialBasis ⟨m - 1 - i.1, by
        have hi := Nat.lt_of_lt_of_eq i.2
          (natDegree_X_pow_sub_C (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0) (by omega) a)
        exact Nat.lt_of_lt_of_eq (by omega) (natDegree_X_pow_sub_C (by omega) a⁻¹).symm⟩ := by
  dsimp only [reciprocalIsotopy]
  rw [PetitAlgebra.monomialSemilinearEquiv_smul_monomialBasis, Units.val_one, one_mul]; rfl

@[grind =]
theorem reciprocalIsotopy_right_smul_monomialBasis_zero (σ : K ≃ₐ[F] K) {m : ℕ} (hm : 2 ≤ m)
    (hord : σ ^ m = 1) {a : K} (ha : a ≠ 0) (y : K) :
    (reciprocalIsotopy σ hm hord ha).right
        (y • PetitAlgebra.monomialBasis ⟨0, by rw [natDegree_X_pow_sub_C (by omega) a]; omega⟩) =
      (a⁻¹ * y) • PetitAlgebra.monomialBasis
        ⟨0, by rw [natDegree_X_pow_sub_C (by omega) a⁻¹]; omega⟩ := by
  dsimp only [reciprocalIsotopy]; rw [PetitAlgebra.monomialSemilinearEquiv_smul_monomialBasis]; simp

@[grind =]
theorem reciprocalIsotopy_right_smul_monomialBasis_of_pos (σ : K ≃ₐ[F] K) {m : ℕ} (hm : 2 ≤ m)
    (hord : σ ^ m = 1) {a : K} (ha : a ≠ 0) (y : K)
    (j : Fin (X (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0) ^ m - C a).natDegree)
    (_hj : 1 ≤ j.1) :
    (reciprocalIsotopy σ hm hord ha).right (y • PetitAlgebra.monomialBasis j) =
      y • PetitAlgebra.monomialBasis ⟨m - j.1, by
        have hj1 := Nat.lt_of_lt_of_eq j.2
          (natDegree_X_pow_sub_C (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0) (by omega) a)
        exact Nat.lt_of_lt_of_eq (by omega) (natDegree_X_pow_sub_C (by omega) a⁻¹).symm⟩ := by
  dsimp only [reciprocalIsotopy]
  rw [PetitAlgebra.monomialSemilinearEquiv_smul_monomialBasis]; simp [show j.1 ≠ 0 by omega]

@[grind =]
theorem reciprocalIsotopy_out_smul_monomialBasis (σ : K ≃ₐ[F] K) {m : ℕ} (hm : 2 ≤ m)
    (hord : σ ^ m = 1) {a : K} (ha : a ≠ 0) (z : K)
    (r : Fin (X (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0) ^ m - C a).natDegree) :
    (reciprocalIsotopy σ hm hord ha).out (z • PetitAlgebra.monomialBasis r) =
      (σ⁻¹ z * (σ ^ (m - 1 - r.1)) a⁻¹) • PetitAlgebra.monomialBasis ⟨m - 1 - r.1, by
        have hr1 := Nat.lt_of_lt_of_eq r.2
          (natDegree_X_pow_sub_C (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0) (by omega) a)
        exact Nat.lt_of_lt_of_eq (by omega) (natDegree_X_pow_sub_C (by omega) a⁻¹).symm⟩ := by
  dsimp only [reciprocalIsotopy]
  rw [PetitAlgebra.monomialSemilinearEquiv_smul_monomialBasis, Units.val_mk0, mul_comm]; rfl

/-- When `σ ^ m = 1` (`2 ≤ m`) and `a ≠ 0`, the cyclic Petit algebras for `(X ^ m - C a, σ⁻¹)`
and `(X ^ m - C a⁻¹, σ)` are Albert isotopic over `F`. -/
theorem areIsotopic_reciprocal (σ : K ≃ₐ[F] K) {m : ℕ} (hm : 2 ≤ m) (hord : σ ^ m = 1)
    {a : K} (ha : a ≠ 0) :
    NonAssocRing.AreIsotopic F
      (PetitAlgebra
        (f := X (σ := (σ⁻¹ : K ≃ₐ[F] K).toAlgHom) (δ := 0) ^ m - C a)
        (monic_X_pow_sub_C (by omega) a).isUnit_leadingCoeff
        (by rw [natDegree_X_pow_sub_C (by omega) a]; omega))
      (PetitAlgebra
        (f := X (σ := σ.toAlgHom) (δ := 0) ^ m - C a⁻¹)
        (monic_X_pow_sub_C (by omega) a⁻¹).isUnit_leadingCoeff
        (by rw [natDegree_X_pow_sub_C (by omega) a⁻¹]; omega)) :=
  ⟨reciprocalIsotopy σ hm hord ha⟩

end ReciprocalCyclicIsotopy

/-! ### 3. Monomial semilinear rigidity of isotopies of Petit algebras -/

section MonomialRigidity

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private lemma toPetitC_algebraMap {σ : K →ₐ[F] K} {f : OreExtension σ 0}
    (hf : IsUnit f.leadingCoeff) (hm : 1 ≤ f.natDegree) (r : F) :
    PetitAlgebra.toPetitC (hf := hf) (hm := hm) (algebraMap F K r) =
      r • (1 : PetitAlgebra hf hm) := by
  apply PetitAlgebra.ext
  rw [PetitAlgebra.toOre_toPetitC, PetitAlgebra.toOre_smul_k, PetitAlgebra.toOre_one,
    ← OreExtension.algebraMap_apply, Algebra.algebraMap_eq_smul_one]

/-- When `σ ^ m = 1`, every constant `toPetitC c` belongs to the right nucleus of the Petit
algebra for `X ^ m - C a`. -/
theorem toPetitC_mem_rightNucleus_of_pow_eq_one (σ : K ≃ₐ[F] K) {m : ℕ} (hm : 1 ≤ m)
    (hord : σ ^ m = 1) (a c : K) :
    PetitAlgebra.toPetitC
        (f := X (σ := σ.toAlgHom) (δ := 0) ^ m - C a)
        (hf := (monic_X_pow_sub_C hm a).isUnit_leadingCoeff)
        (hm := by rw [natDegree_X_pow_sub_C hm a]; exact hm) c ∈
      NonAssocRing.rightNucleus (PetitAlgebra
        (f := X (σ := σ.toAlgHom) (δ := 0) ^ m - C a)
        (monic_X_pow_sub_C hm a).isUnit_leadingCoeff
        (by rw [natDegree_X_pow_sub_C hm a]; exact hm)) := by
  refine NonAssocRing.mem_rightNucleus_iff_mul_assoc.mpr fun x y ↦ ?_
  rw [petit_mul_assoc_iff, mul_assoc]; refine Ideal.mul_mem_left _ _ ?_
  rw [PetitAlgebra.toOre_toPetitC, sub_mul, X_pow_mul_C_zero, algEquiv_iterate_eq_pow, hord,
    AlgEquiv.one_apply, ← C_mul, mul_comm a c, C_mul, ← mul_sub]
  exact Ideal.mem_span_singleton'.mpr ⟨C c, rfl⟩

section AutHelpers

open PaperLib.NonAssocRing.Isotopy (leftNucleusAlgEquiv leftNucleusEquiv left_leftNucleus_mul
  out_leftNucleus_mul middleNucleusAlgEquiv middleNucleusEquiv right_middleNucleus_mul
  left_mul_middleNucleus)

private def leftNucleusSubalgebraEquiv {σ : K ≃ₐ[F] K} {f : OreExtension σ.toAlgHom 0}
    (hf : IsUnit f.leadingCoeff) (hm : 1 ≤ f.natDegree)
    (hL : ∀ x ∈ NonAssocRing.leftNucleus (PetitAlgebra hf hm),
      ∃ c : K, PetitAlgebra.toPetitC (hf := hf) (hm := hm) c = x) :
    K ≃ₐ[F] NonAssocRing.leftNucleusSubalgebra F (PetitAlgebra hf hm) :=
  AlgEquiv.ofBijective
    { toFun := fun c ↦ ⟨PetitAlgebra.toPetitC c,
        NonAssocRing.mem_leftNucleusSubalgebra_iff.mpr (toPetitC_mem_leftNucleus c)⟩
      map_one' := Subtype.ext PetitAlgebra.toPetitC_one
      map_mul' := fun c d ↦ Subtype.ext (PetitAlgebra.toPetitC_mul c d)
      map_zero' := Subtype.ext PetitAlgebra.toPetitC_zero
      map_add' := fun c d ↦ Subtype.ext (PetitAlgebra.toPetitC_add c d)
      commutes' := fun r ↦ Subtype.ext (by
        dsimp only; rw [NonAssocRing.coe_algebraMap_leftNucleusSubalgebra, toPetitC_algebraMap]) }
    ⟨fun _ _ h ↦ PetitAlgebra.toPetitC_injective (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦
      let ⟨c, hc⟩ := hL x (NonAssocRing.mem_leftNucleusSubalgebra_iff.mp hx); ⟨c, Subtype.ext hc⟩⟩

private def middleNucleusSubalgebraEquiv {σ : K ≃ₐ[F] K} {f : OreExtension σ.toAlgHom 0}
    (hf : IsUnit f.leadingCoeff) (hm : 1 ≤ f.natDegree)
    (hM : ∀ x ∈ NonAssocRing.middleNucleus (PetitAlgebra hf hm),
      ∃ c : K, PetitAlgebra.toPetitC (hf := hf) (hm := hm) c = x) :
    K ≃ₐ[F] NonAssocRing.middleNucleusSubalgebra F (PetitAlgebra hf hm) :=
  AlgEquiv.ofBijective
    { toFun := fun c ↦ ⟨PetitAlgebra.toPetitC c,
        NonAssocRing.mem_middleNucleusSubalgebra_iff.mpr (toPetitC_mem_middleNucleus c)⟩
      map_one' := Subtype.ext PetitAlgebra.toPetitC_one
      map_mul' := fun c d ↦ Subtype.ext (PetitAlgebra.toPetitC_mul c d)
      map_zero' := Subtype.ext PetitAlgebra.toPetitC_zero
      map_add' := fun c d ↦ Subtype.ext (PetitAlgebra.toPetitC_add c d)
      commutes' := fun r ↦ Subtype.ext (by
        dsimp only; rw [NonAssocRing.coe_algebraMap_middleNucleusSubalgebra, toPetitC_algebraMap]) }
    ⟨fun _ _ h ↦ PetitAlgebra.toPetitC_injective (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦
      let ⟨c, hc⟩ := hM x (NonAssocRing.mem_middleNucleusSubalgebra_iff.mp hx); ⟨c, Subtype.ext hc⟩⟩

private def rightNucleusSubalgebraEquiv {σ : K ≃ₐ[F] K} {f : OreExtension σ.toAlgHom 0}
    (hf : IsUnit f.leadingCoeff) (hm : 1 ≤ f.natDegree)
    (hR_mem : ∀ c : K, PetitAlgebra.toPetitC (hf := hf) (hm := hm) c ∈
      NonAssocRing.rightNucleus (PetitAlgebra hf hm))
    (hR : ∀ x ∈ NonAssocRing.rightNucleus (PetitAlgebra hf hm),
      ∃ c : K, PetitAlgebra.toPetitC (hf := hf) (hm := hm) c = x) :
    K ≃ₐ[F] NonAssocRing.rightNucleusSubalgebra F (PetitAlgebra hf hm) :=
  AlgEquiv.ofBijective
    { toFun := fun c ↦ ⟨PetitAlgebra.toPetitC c,
        NonAssocRing.mem_rightNucleusSubalgebra_iff.mpr (hR_mem c)⟩
      map_one' := Subtype.ext PetitAlgebra.toPetitC_one
      map_mul' := fun c d ↦ Subtype.ext (PetitAlgebra.toPetitC_mul c d)
      map_zero' := Subtype.ext PetitAlgebra.toPetitC_zero
      map_add' := fun c d ↦ Subtype.ext (PetitAlgebra.toPetitC_add c d)
      commutes' := fun r ↦ Subtype.ext (by
        dsimp only; rw [NonAssocRing.coe_algebraMap_rightNucleusSubalgebra, toPetitC_algebraMap]) }
    ⟨fun _ _ h ↦ PetitAlgebra.toPetitC_injective (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦
      let ⟨c, hc⟩ := hR x (NonAssocRing.mem_rightNucleusSubalgebra_iff.mp hx); ⟨c, Subtype.ext hc⟩⟩

private lemma leftNucleus_aut_smul {σ₁ σ₂ : K ≃ₐ[F] K}
    {f₁ : OreExtension σ₁.toAlgHom 0} {f₂ : OreExtension σ₂.toAlgHom 0}
    {hf₁ : IsUnit f₁.leadingCoeff} {hm₁ : 1 ≤ f₁.natDegree}
    {hf₂ : IsUnit f₂.leadingCoeff} {hm₂ : 1 ≤ f₂.natDegree}
    (ι : NonAssocRing.Isotopy F (PetitAlgebra hf₁ hm₁) (PetitAlgebra hf₂ hm₂))
    (hL₁ : ∀ x ∈ NonAssocRing.leftNucleus (PetitAlgebra hf₁ hm₁),
      ∃ c : K, PetitAlgebra.toPetitC (hf := hf₁) (hm := hm₁) c = x)
    (hL₂ : ∀ x ∈ NonAssocRing.leftNucleus (PetitAlgebra hf₂ hm₂),
      ∃ c : K, PetitAlgebra.toPetitC (hf := hf₂) (hm := hm₂) c = x) :
    ∃ αL : K ≃ₐ[F] K,
      (∀ (c : K) (w : PetitAlgebra hf₁ hm₁), ι.left (c • w) = αL c • ι.left w) ∧
      (∀ (c : K) (w : PetitAlgebra hf₁ hm₁), ι.out (c • w) = αL c • ι.out w) := by
  let eL₁ := leftNucleusSubalgebraEquiv hf₁ hm₁ hL₁
  let eL₂ := leftNucleusSubalgebraEquiv hf₂ hm₂ hL₂
  let αL : K ≃ₐ[F] K := eL₁.trans ((leftNucleusAlgEquiv ι).trans eL₂.symm)
  have hv : ∀ c : K, (leftNucleusEquiv ι ⟨PetitAlgebra.toPetitC c, toPetitC_mem_leftNucleus c⟩).1 =
      PetitAlgebra.toPetitC (αL c) := fun c ↦
    (congrArg Subtype.val (eL₂.apply_symm_apply (leftNucleusAlgEquiv ι (eL₁ c)))).symm
  refine ⟨αL, fun c w ↦ ?_, fun c w ↦ ?_⟩
  · rw [← PetitAlgebra.toPetitC_mul_eq_smul, left_leftNucleus_mul ι ⟨_, toPetitC_mem_leftNucleus c⟩,
      hv c, PetitAlgebra.toPetitC_mul_eq_smul]
  · rw [← PetitAlgebra.toPetitC_mul_eq_smul, out_leftNucleus_mul ι ⟨_, toPetitC_mem_leftNucleus c⟩,
      hv c, PetitAlgebra.toPetitC_mul_eq_smul]

private lemma middleNucleus_aut_smul {σ₁ σ₂ : K ≃ₐ[F] K}
    {f₁ : OreExtension σ₁.toAlgHom 0} {f₂ : OreExtension σ₂.toAlgHom 0}
    {hf₁ : IsUnit f₁.leadingCoeff} {hm₁ : 1 ≤ f₁.natDegree}
    {hf₂ : IsUnit f₂.leadingCoeff} {hm₂ : 1 ≤ f₂.natDegree}
    (ι : NonAssocRing.Isotopy F (PetitAlgebra hf₁ hm₁) (PetitAlgebra hf₂ hm₂))
    (hM₁ : ∀ x ∈ NonAssocRing.middleNucleus (PetitAlgebra hf₁ hm₁),
      ∃ c : K, PetitAlgebra.toPetitC (hf := hf₁) (hm := hm₁) c = x)
    (hM₂ : ∀ x ∈ NonAssocRing.middleNucleus (PetitAlgebra hf₂ hm₂),
      ∃ c : K, PetitAlgebra.toPetitC (hf := hf₂) (hm := hm₂) c = x) :
    ∃ αM : K ≃ₐ[F] K,
      (∀ (c : K) (w : PetitAlgebra hf₁ hm₁), ι.right (c • w) = αM c • ι.right w) ∧
      (∀ (w : PetitAlgebra hf₁ hm₁) (c : K),
        ι.left (w * PetitAlgebra.toPetitC c) = ι.left w * PetitAlgebra.toPetitC (αM c)) := by
  let eM₁ := middleNucleusSubalgebraEquiv hf₁ hm₁ hM₁
  let eM₂ := middleNucleusSubalgebraEquiv hf₂ hm₂ hM₂
  let αM : K ≃ₐ[F] K := eM₁.trans ((middleNucleusAlgEquiv ι).trans eM₂.symm)
  have hv : ∀ c : K,
      (middleNucleusEquiv ι ⟨PetitAlgebra.toPetitC c, toPetitC_mem_middleNucleus c⟩).1 =
        PetitAlgebra.toPetitC (αM c) := fun c ↦
    (congrArg Subtype.val (eM₂.apply_symm_apply (middleNucleusAlgEquiv ι (eM₁ c)))).symm
  refine ⟨αM, fun c w ↦ ?_, fun w c ↦ ?_⟩
  · rw [← PetitAlgebra.toPetitC_mul_eq_smul,
      right_middleNucleus_mul ι ⟨_, toPetitC_mem_middleNucleus c⟩, hv c,
      PetitAlgebra.toPetitC_mul_eq_smul]
  · rw [left_mul_middleNucleus ι w ⟨_, toPetitC_mem_middleNucleus c⟩, hv c]

end AutHelpers

private lemma coord_eq_algEquiv_mul_of_smul_eq_mul_toPetitC
    {σ₂ : K ≃ₐ[F] K} {f₂ : OreExtension σ₂.toAlgHom 0}
    {hf₂ : IsUnit f₂.leadingCoeff} {hm₂ : 1 ≤ f₂.natDegree}
    (α β : K ≃ₐ[F] K) (v : PetitAlgebra hf₂ hm₂)
    (h : ∀ c : K, α c • v = v * PetitAlgebra.toPetitC (β c))
    (s : Fin f₂.natDegree) (hs : (PetitAlgebra.monomialBasis.repr v) s ≠ 0) :
    α = σ₂ ^ (s : ℕ) * β := by
  ext c
  have hc := congrArg (fun w ↦ (PetitAlgebra.monomialBasis.repr w) s) (h c)
  have hlhs : (PetitAlgebra.monomialBasis.repr (α c • v)) s =
      α c * (PetitAlgebra.monomialBasis.repr v) s := by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hrhs : (PetitAlgebra.monomialBasis.repr (v * PetitAlgebra.toPetitC (β c))) s =
      (PetitAlgebra.monomialBasis.repr v) s * (σ₂ ^ (s : ℕ)) (β c) := by
    conv_lhs => rw [← PetitAlgebra.monomialBasis.sum_repr v]
    simp only [Finset.sum_mul, PetitAlgebra.smul_monomialBasis_mul_toPetitC, map_sum, map_smul,
      PetitAlgebra.monomialBasis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finset.sum_apply', Finsupp.single_apply]
    rw [Finset.sum_eq_single s]
    · simp
    · exact fun i _ his ↦ by simp [his]
    · exact fun hmem ↦ absurd (Finset.mem_univ s) hmem
  rw [hlhs, hrhs, mul_comm (α c)] at hc; exact mul_left_cancel₀ hs hc

private lemma galois_cyclic_comm_and_pow_inj [FiniteDimensional F K] [IsGalois F K]
    {σ₂ : K ≃ₐ[F] K} (hσ₂ : orderOf σ₂ = Module.finrank F K) :
    IsMulCommutative (K ≃ₐ[F] K) ∧
      ∀ {i j : ℕ}, i < Module.finrank F K → j < Module.finrank F K →
        σ₂ ^ i = σ₂ ^ j → i = j := by
  have hcyc : IsCyclic (K ≃ₐ[F] K) :=
    isCyclic_of_orderOf_eq_card σ₂ (hσ₂.trans (IsGalois.card_aut_eq_finrank F K).symm)
  refine ⟨IsCyclic.isMulCommutative, fun {i j} hi hj hij ↦ ?_⟩
  rw [pow_inj_mod, hσ₂, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hij; exact hij

private lemma monomial_rigidity_core [FiniteDimensional F K] [IsGalois F K]
    {σ₁ σ₂ : K ≃ₐ[F] K} (hσ₂ : orderOf σ₂ = Module.finrank F K)
    {m : ℕ} (hm : 2 ≤ m) (hm_le : m ≤ Module.finrank F K) {a₁ a₂ : K}
    (hf₁ : IsUnit (X (σ := σ₁.toAlgHom) (δ := 0) ^ m - C a₁).leadingCoeff)
    (hm₁ : 1 ≤ (X (σ := σ₁.toAlgHom) (δ := 0) ^ m - C a₁).natDegree)
    (hf₂ : IsUnit (X (σ := σ₂.toAlgHom) (δ := 0) ^ m - C a₂).leadingCoeff)
    (hm₂ : 1 ≤ (X (σ := σ₂.toAlgHom) (δ := 0) ^ m - C a₂).natDegree)
    (φ : PetitAlgebra hf₁ hm₁ ≃ₗ[F] PetitAlgebra hf₂ hm₂) (α β : K ≃ₐ[F] K)
    (hφ_smul : ∀ (c : K) (w : PetitAlgebra hf₁ hm₁), φ (c • w) = α c • φ w)
    (hφ_mulC : ∀ (w : PetitAlgebra hf₁ hm₁) (c : K),
      φ (w * PetitAlgebra.toPetitC c) = φ w * PetitAlgebra.toPetitC (β c)) :
    ∃! r₀ : Fin m,
      ((PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)).repr (φ 1))
        ⟨r₀.1, by rw [natDegree_X_pow_sub_C (by omega) a₂]; exact r₀.2⟩ ≠ 0 ∧
      ∀ (k : Fin m) (x : K) (s : Fin m),
        ((PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)).repr
          (φ (x • PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)
            ⟨k.1, by rw [natDegree_X_pow_sub_C (by omega) a₁]; exact k.2⟩)))
          ⟨s.1, by rw [natDegree_X_pow_sub_C (by omega) a₂]; exact s.2⟩ ≠ 0 →
        σ₂ ^ (s : ℕ) = σ₂ ^ (r₀ : ℕ) * σ₁ ^ (k : ℕ) := by
  have hdeg₁ := natDegree_X_pow_sub_C (σ := σ₁.toAlgHom) (δ := 0) (m := m) (by omega) a₁
  have hdeg₂ := natDegree_X_pow_sub_C (σ := σ₂.toAlgHom) (δ := 0) (m := m) (by omega) a₂
  have hcoord : ∀ (k s : Fin m),
      ((PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)).repr
        (φ (PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)
          ⟨k.1, Nat.lt_of_lt_of_eq k.2 hdeg₁.symm⟩)))
        ⟨s.1, Nat.lt_of_lt_of_eq s.2 hdeg₂.symm⟩ ≠ 0 → α * σ₁ ^ (k : ℕ) = σ₂ ^ (s : ℕ) * β := by
    intro k s hs
    let b₁k := PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)
      ⟨k.1, Nat.lt_of_lt_of_eq k.2 hdeg₁.symm⟩
    refine coord_eq_algEquiv_mul_of_smul_eq_mul_toPetitC (α * σ₁ ^ (k : ℕ)) β (φ b₁k)
      (fun c ↦ ?_) ⟨s.1, Nat.lt_of_lt_of_eq s.2 hdeg₂.symm⟩ hs
    calc (α * σ₁ ^ (k : ℕ)) c • φ b₁k = α ((σ₁ ^ (k : ℕ)) c) • φ b₁k := rfl
      _ = φ ((σ₁ ^ (k : ℕ)) c • b₁k) := (hφ_smul _ _).symm
      _ = φ (b₁k * PetitAlgebra.toPetitC c) := by
        have hm1 := PetitAlgebra.smul_monomialBasis_mul_toPetitC hf₁ hm₁ 1 c
          ⟨k.1, Nat.lt_of_lt_of_eq k.2 hdeg₁.symm⟩
        simp only [one_smul, one_mul, algEquiv_iterate_eq_pow] at hm1; rw [hm1]
      _ = φ b₁k * PetitAlgebra.toPetitC (β c) := hφ_mulC b₁k c
  have hb₁0 : (1 : PetitAlgebra hf₁ hm₁) = PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)
      ⟨0, Nat.lt_of_lt_of_eq (by omega) hdeg₁.symm⟩ := by
    apply PetitAlgebra.ext; rw [PetitAlgebra.toOre_one, PetitAlgebra.toOre_monomialBasis, pow_zero]
  have h1_ne : φ 1 ≠ 0 := fun h0 ↦ by
    have hb_ne := (PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)).ne_zero
      ⟨0, Nat.lt_of_lt_of_eq (by omega) hdeg₁.symm⟩
    exact hb_ne (hb₁0 ▸ φ.injective (h0.trans (map_zero _).symm))
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin m, ((PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)).repr (φ 1))
      ⟨r₀.1, Nat.lt_of_lt_of_eq r₀.2 hdeg₂.symm⟩ ≠ 0 := by
    by_contra hall; push Not at hall; apply h1_ne
    rw [← (PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)).sum_repr (φ 1)]
    exact Finset.sum_eq_zero fun s _ ↦ by
      have hs := hall ⟨s.1, Nat.lt_of_lt_of_eq s.2 hdeg₂⟩; dsimp at hs; rw [hs, zero_smul]
  have hα : α = σ₂ ^ (r₀ : ℕ) * β := by
    simpa only [pow_zero, mul_one] using hcoord ⟨0, by omega⟩ r₀ (by simpa only [← hb₁0] using hr₀)
  obtain ⟨hcomm, hpow_inj⟩ := galois_cyclic_comm_and_pow_inj hσ₂
  refine ⟨r₀, ⟨hr₀, fun k x s hs ↦ ?_⟩, fun r₀' ⟨hr₀', _⟩ ↦ ?_⟩
  · have hnz : ((PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)).repr
        (φ (PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)
          ⟨k.1, Nat.lt_of_lt_of_eq k.2 hdeg₁.symm⟩)))
        ⟨s.1, Nat.lt_of_lt_of_eq s.2 hdeg₂.symm⟩ ≠ 0 := fun h0 ↦ by
      apply hs; rw [hφ_smul x _, map_smul, Finsupp.smul_apply, smul_eq_mul, h0, mul_zero]
    have hk := hcoord k s hnz
    rw [hα, mul_assoc, hcomm.is_comm.comm β (σ₁ ^ (k : ℕ)), ← mul_assoc] at hk
    exact (mul_right_cancel hk).symm
  · have h0' := hcoord ⟨0, by omega⟩ r₀' (by simpa only [← hb₁0] using hr₀')
    simp only [pow_zero, mul_one, hα] at h0'
    exact Fin.ext (hpow_inj (lt_of_lt_of_le r₀'.2 hm_le) (lt_of_lt_of_le r₀.2 hm_le)
      (mul_right_cancel h0').symm)

private lemma collapse_single_coord {σ₂ : K ≃ₐ[F] K} {m j : ℕ} (hm : 2 ≤ m) (a₂ : K)
    (hf₂ : IsUnit (X (σ := σ₂.toAlgHom) (δ := 0) ^ m - C a₂).leadingCoeff)
    (hm₂ : 1 ≤ (X (σ := σ₂.toAlgHom) (δ := 0) ^ m - C a₂).natDegree)
    (hdeg₂ : (X (σ := σ₂.toAlgHom) (δ := 0) ^ m - C a₂).natDegree = m)
    (hord₂ : orderOf σ₂ = m) (r₀ k : ℕ) (v : PetitAlgebra hf₂ hm₂)
    (hv : ∀ s : Fin m, (PetitAlgebra.monomialBasis.repr v)
        ⟨s.1, Nat.lt_of_lt_of_eq s.2 hdeg₂.symm⟩ ≠ 0 → σ₂ ^ (s : ℕ) = σ₂ ^ r₀ * σ₂ ^ (k * j)) :
    v = (PetitAlgebra.monomialBasis.repr v ⟨(r₀ + k * j) % m,
      Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hdeg₂.symm⟩) •
      PetitAlgebra.monomialBasis ⟨(r₀ + k * j) % m,
        Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hdeg₂.symm⟩ := by
  let idx : Fin _ := ⟨(r₀ + k * j) % m, Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hdeg₂.symm⟩
  conv_lhs => rw [← (PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)).sum_repr v]
  refine Finset.sum_eq_single idx (fun s _ hne ↦ ?_) (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
  suffices h0 : (PetitAlgebra.monomialBasis.repr v) s = 0 by rw [h0, zero_smul]
  by_contra hnz
  have hs1 := Nat.lt_of_lt_of_eq s.2 hdeg₂; have hspec := hv ⟨s.1, hs1⟩ hnz
  rw [← pow_add, pow_inj_mod, hord₂, Nat.mod_eq_of_lt hs1] at hspec; exact hne (Fin.ext hspec)

section RigidityStatements

open PaperLib.NonAssocRing.Isotopy (rightNucleusAlgEquiv rightNucleusEquiv right_mul_rightNucleus)

variable [FiniteDimensional F K] [IsGalois F K]

/-- **Monomial semilinear rigidity for `ι.left`**: when `σ₂` generates `Gal(K/F)`,
`2 ≤ m ≤ [K : F]`, and `leftNucleus` and `middleNucleus` of `A₁, A₂` consist solely of constants
`toPetitC K`, `ι.left 1` has a single nonzero `monomialBasis` coordinate `r₀ : Fin m`, and every
nonzero `s`-coordinate of `ι.left (x • monomialBasis k)` satisfies
`σ₂ ^ (s : ℕ) = σ₂ ^ (r₀ : ℕ) * σ₁ ^ (k : ℕ)`. -/
theorem isotopy_left_monomial_rigidity
    (σ₁ σ₂ : K ≃ₐ[F] K) (hσ₂ : orderOf σ₂ = Module.finrank F K)
    {m : ℕ} (hm : 2 ≤ m) (hm_le : m ≤ Module.finrank F K) (a₁ a₂ : K)
    (hf₁ : IsUnit (X (σ := σ₁.toAlgHom) (δ := 0) ^ m - C a₁).leadingCoeff)
    (hm₁ : 1 ≤ (X (σ := σ₁.toAlgHom) (δ := 0) ^ m - C a₁).natDegree)
    (hf₂ : IsUnit (X (σ := σ₂.toAlgHom) (δ := 0) ^ m - C a₂).leadingCoeff)
    (hm₂ : 1 ≤ (X (σ := σ₂.toAlgHom) (δ := 0) ^ m - C a₂).natDegree)
    (ι : NonAssocRing.Isotopy F (PetitAlgebra hf₁ hm₁) (PetitAlgebra hf₂ hm₂))
    (hL₁ : ∀ x ∈ NonAssocRing.leftNucleus (PetitAlgebra hf₁ hm₁),
      ∃ c : K, PetitAlgebra.toPetitC (hf := hf₁) (hm := hm₁) c = x)
    (hL₂ : ∀ x ∈ NonAssocRing.leftNucleus (PetitAlgebra hf₂ hm₂),
      ∃ c : K, PetitAlgebra.toPetitC (hf := hf₂) (hm := hm₂) c = x)
    (hM₁ : ∀ x ∈ NonAssocRing.middleNucleus (PetitAlgebra hf₁ hm₁),
      ∃ c : K, PetitAlgebra.toPetitC (hf := hf₁) (hm := hm₁) c = x)
    (hM₂ : ∀ x ∈ NonAssocRing.middleNucleus (PetitAlgebra hf₂ hm₂),
      ∃ c : K, PetitAlgebra.toPetitC (hf := hf₂) (hm := hm₂) c = x) :
    ∃! r₀ : Fin m,
      ((PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)).repr (ι.left 1))
        ⟨r₀.1, by rw [natDegree_X_pow_sub_C (by omega) a₂]; exact r₀.2⟩ ≠ 0 ∧
      ∀ (k : Fin m) (x : K) (s : Fin m),
        ((PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)).repr
          (ι.left (x • PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)
            ⟨k.1, by rw [natDegree_X_pow_sub_C (by omega) a₁]; exact k.2⟩)))
          ⟨s.1, by rw [natDegree_X_pow_sub_C (by omega) a₂]; exact s.2⟩ ≠ 0 →
        σ₂ ^ (s : ℕ) = σ₂ ^ (r₀ : ℕ) * σ₁ ^ (k : ℕ) := by
  obtain ⟨αL, hL_sm, _⟩ := leftNucleus_aut_smul ι hL₁ hL₂
  obtain ⟨αM, _, hM_mul⟩ := middleNucleus_aut_smul ι hM₁ hM₂
  exact monomial_rigidity_core hσ₂ hm hm_le hf₁ hm₁ hf₂ hm₂ ι.left αL αM hL_sm hM_mul

/-- **Monomial semilinear rigidity for `ι.right`**: when `σ₂` generates `Gal(K/F)`,
`2 ≤ m ≤ [K : F]`, and `middleNucleus` and `rightNucleus` of `A₁, A₂` equal the constant image
`toPetitC K`, `ι.right 1` has a single nonzero `monomialBasis` coordinate `u₀ : Fin m`, and every
nonzero `π`-coordinate of `ι.right (y • monomialBasis l)` satisfies
`σ₂ ^ (π : ℕ) = σ₂ ^ (u₀ : ℕ) * σ₁ ^ (l : ℕ)`. -/
theorem isotopy_right_monomial_rigidity
    (σ₁ σ₂ : K ≃ₐ[F] K) (hσ₂ : orderOf σ₂ = Module.finrank F K)
    {m : ℕ} (hm : 2 ≤ m) (hm_le : m ≤ Module.finrank F K) (a₁ a₂ : K)
    (hf₁ : IsUnit (X (σ := σ₁.toAlgHom) (δ := 0) ^ m - C a₁).leadingCoeff)
    (hm₁ : 1 ≤ (X (σ := σ₁.toAlgHom) (δ := 0) ^ m - C a₁).natDegree)
    (hf₂ : IsUnit (X (σ := σ₂.toAlgHom) (δ := 0) ^ m - C a₂).leadingCoeff)
    (hm₂ : 1 ≤ (X (σ := σ₂.toAlgHom) (δ := 0) ^ m - C a₂).natDegree)
    (ι : NonAssocRing.Isotopy F (PetitAlgebra hf₁ hm₁) (PetitAlgebra hf₂ hm₂))
    (hM₁ : ∀ x ∈ NonAssocRing.middleNucleus (PetitAlgebra hf₁ hm₁),
      ∃ c : K, PetitAlgebra.toPetitC (hf := hf₁) (hm := hm₁) c = x)
    (hM₂ : ∀ x ∈ NonAssocRing.middleNucleus (PetitAlgebra hf₂ hm₂),
      ∃ c : K, PetitAlgebra.toPetitC (hf := hf₂) (hm := hm₂) c = x)
    (hR₁ : ∀ x, x ∈ NonAssocRing.rightNucleus (PetitAlgebra hf₁ hm₁) ↔
      ∃ c : K, PetitAlgebra.toPetitC (hf := hf₁) (hm := hm₁) c = x)
    (hR₂ : ∀ x, x ∈ NonAssocRing.rightNucleus (PetitAlgebra hf₂ hm₂) ↔
      ∃ c : K, PetitAlgebra.toPetitC (hf := hf₂) (hm := hm₂) c = x) :
    ∃! u₀ : Fin m,
      ((PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)).repr (ι.right 1))
        ⟨u₀.1, by rw [natDegree_X_pow_sub_C (by omega) a₂]; exact u₀.2⟩ ≠ 0 ∧
      ∀ (l : Fin m) (y : K) (π : Fin m),
        ((PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)).repr
          (ι.right (y • PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)
            ⟨l.1, by rw [natDegree_X_pow_sub_C (by omega) a₁]; exact l.2⟩)))
          ⟨π.1, by rw [natDegree_X_pow_sub_C (by omega) a₂]; exact π.2⟩ ≠ 0 →
        σ₂ ^ (π : ℕ) = σ₂ ^ (u₀ : ℕ) * σ₁ ^ (l : ℕ) := by
  have hR₁_mem : ∀ c : K, PetitAlgebra.toPetitC (hf := hf₁) (hm := hm₁) c ∈
      NonAssocRing.rightNucleus (PetitAlgebra hf₁ hm₁) := fun c ↦ (hR₁ _).mpr ⟨c, rfl⟩
  have hR₂_mem : ∀ c : K, PetitAlgebra.toPetitC (hf := hf₂) (hm := hm₂) c ∈
      NonAssocRing.rightNucleus (PetitAlgebra hf₂ hm₂) := fun c ↦ (hR₂ _).mpr ⟨c, rfl⟩
  let eR₁ := rightNucleusSubalgebraEquiv hf₁ hm₁ hR₁_mem (fun x hx ↦ (hR₁ x).mp hx)
  let eR₂ := rightNucleusSubalgebraEquiv hf₂ hm₂ hR₂_mem (fun x hx ↦ (hR₂ x).mp hx)
  let αR : K ≃ₐ[F] K := eR₁.trans ((rightNucleusAlgEquiv ι).trans eR₂.symm)
  obtain ⟨αM, hM_sm, _⟩ := middleNucleus_aut_smul ι hM₁ hM₂
  refine monomial_rigidity_core hσ₂ hm hm_le hf₁ hm₁ hf₂ hm₂ ι.right αM αR hM_sm fun w c ↦ ?_
  have hR_val : (rightNucleusEquiv ι ⟨PetitAlgebra.toPetitC c, hR₁_mem c⟩).1 =
      PetitAlgebra.toPetitC (αR c) :=
    (congrArg Subtype.val (eR₂.apply_symm_apply (rightNucleusAlgEquiv ι (eR₁ c)))).symm
  rw [right_mul_rightNucleus ι w ⟨PetitAlgebra.toPetitC c, hR₁_mem c⟩, hR_val]

/-- Specialization of `isotopy_right_monomial_rigidity` assuming `σ₁ ^ m = 1`, `σ₂ ^ m = 1`, and
one-way inclusions `rightNucleus Aᵢ ⊆ toPetitC K`. -/
theorem isotopy_right_monomial_rigidity_of_pow_eq_one
    (σ₁ σ₂ : K ≃ₐ[F] K) (hσ₂ : orderOf σ₂ = Module.finrank F K)
    {m : ℕ} (hm : 2 ≤ m) (hm_le : m ≤ Module.finrank F K)
    (hσ₁m : σ₁ ^ m = 1) (hσ₂m : σ₂ ^ m = 1) (a₁ a₂ : K)
    (hf₁ : IsUnit (X (σ := σ₁.toAlgHom) (δ := 0) ^ m - C a₁).leadingCoeff)
    (hm₁ : 1 ≤ (X (σ := σ₁.toAlgHom) (δ := 0) ^ m - C a₁).natDegree)
    (hf₂ : IsUnit (X (σ := σ₂.toAlgHom) (δ := 0) ^ m - C a₂).leadingCoeff)
    (hm₂ : 1 ≤ (X (σ := σ₂.toAlgHom) (δ := 0) ^ m - C a₂).natDegree)
    (ι : NonAssocRing.Isotopy F (PetitAlgebra hf₁ hm₁) (PetitAlgebra hf₂ hm₂))
    (hM₁ : ∀ x ∈ NonAssocRing.middleNucleus (PetitAlgebra hf₁ hm₁),
      ∃ c : K, PetitAlgebra.toPetitC (hf := hf₁) (hm := hm₁) c = x)
    (hM₂ : ∀ x ∈ NonAssocRing.middleNucleus (PetitAlgebra hf₂ hm₂),
      ∃ c : K, PetitAlgebra.toPetitC (hf := hf₂) (hm := hm₂) c = x)
    (hR₁ : ∀ x ∈ NonAssocRing.rightNucleus (PetitAlgebra hf₁ hm₁),
      ∃ c : K, PetitAlgebra.toPetitC (hf := hf₁) (hm := hm₁) c = x)
    (hR₂ : ∀ x ∈ NonAssocRing.rightNucleus (PetitAlgebra hf₂ hm₂),
      ∃ c : K, PetitAlgebra.toPetitC (hf := hf₂) (hm := hm₂) c = x) :
    ∃! u₀ : Fin m,
      ((PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)).repr (ι.right 1))
        ⟨u₀.1, by rw [natDegree_X_pow_sub_C (by omega) a₂]; exact u₀.2⟩ ≠ 0 ∧
      ∀ (l : Fin m) (y : K) (π : Fin m),
        ((PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)).repr
          (ι.right (y • PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)
            ⟨l.1, by rw [natDegree_X_pow_sub_C (by omega) a₁]; exact l.2⟩)))
          ⟨π.1, by rw [natDegree_X_pow_sub_C (by omega) a₂]; exact π.2⟩ ≠ 0 →
        σ₂ ^ (π : ℕ) = σ₂ ^ (u₀ : ℕ) * σ₁ ^ (l : ℕ) :=
  isotopy_right_monomial_rigidity σ₁ σ₂ hσ₂ hm hm_le a₁ a₂ hf₁ hm₁ hf₂ hm₂ ι hM₁ hM₂
    (fun x ↦ ⟨hR₁ x, fun ⟨c, hc⟩ ↦ hc ▸ toPetitC_mem_rightNucleus_of_pow_eq_one σ₁ (by omega)
      hσ₁m a₁ c⟩)
    (fun x ↦ ⟨hR₂ x, fun ⟨c, hc⟩ ↦ hc ▸ toPetitC_mem_rightNucleus_of_pow_eq_one σ₂ (by omega)
      hσ₂m a₂ c⟩)

/-- **Full cyclic monomial semilinearity**: when `m = Module.finrank F K = orderOf σ₂`,
`σ₁ = σ₂ ^ j`, and all three nuclei of `A₁, A₂` are contained in `toPetitC K`, `ι.left`,
`ι.right`, and `ι.out` are all monomial `K`-semilinear maps with exact shifts `(r₀ + k * j) % m`,
`(u₀ + l * j) % m`, and `(r₀ + u₀ + r * j) % m`. -/
theorem isotopy_monomial_semilinear_of_finrank_eq
    (σ₁ σ₂ : K ≃ₐ[F] K) (hσ₂ : orderOf σ₂ = Module.finrank F K)
    {m j : ℕ} (hm : 2 ≤ m) (hm_eq : m = Module.finrank F K) (hσ₁ : σ₁ = σ₂ ^ j) (a₁ a₂ : K)
    (hf₁ : IsUnit (X (σ := σ₁.toAlgHom) (δ := 0) ^ m - C a₁).leadingCoeff)
    (hm₁ : 1 ≤ (X (σ := σ₁.toAlgHom) (δ := 0) ^ m - C a₁).natDegree)
    (hf₂ : IsUnit (X (σ := σ₂.toAlgHom) (δ := 0) ^ m - C a₂).leadingCoeff)
    (hm₂ : 1 ≤ (X (σ := σ₂.toAlgHom) (δ := 0) ^ m - C a₂).natDegree)
    (ι : NonAssocRing.Isotopy F (PetitAlgebra hf₁ hm₁) (PetitAlgebra hf₂ hm₂))
    (hN₁ :
      (∀ x ∈ NonAssocRing.leftNucleus (PetitAlgebra hf₁ hm₁),
        ∃ c : K, PetitAlgebra.toPetitC (hf := hf₁) (hm := hm₁) c = x) ∧
      (∀ x ∈ NonAssocRing.middleNucleus (PetitAlgebra hf₁ hm₁),
        ∃ c : K, PetitAlgebra.toPetitC (hf := hf₁) (hm := hm₁) c = x) ∧
      (∀ x ∈ NonAssocRing.rightNucleus (PetitAlgebra hf₁ hm₁),
        ∃ c : K, PetitAlgebra.toPetitC (hf := hf₁) (hm := hm₁) c = x))
    (hN₂ :
      (∀ x ∈ NonAssocRing.leftNucleus (PetitAlgebra hf₂ hm₂),
        ∃ c : K, PetitAlgebra.toPetitC (hf := hf₂) (hm := hm₂) c = x) ∧
      (∀ x ∈ NonAssocRing.middleNucleus (PetitAlgebra hf₂ hm₂),
        ∃ c : K, PetitAlgebra.toPetitC (hf := hf₂) (hm := hm₂) c = x) ∧
      (∀ x ∈ NonAssocRing.rightNucleus (PetitAlgebra hf₂ hm₂),
        ∃ c : K, PetitAlgebra.toPetitC (hf := hf₂) (hm := hm₂) c = x)) :
    ∃ (αL αM : K ≃ₐ[F] K) (r₀ u₀ : Fin m) (lam rho mu : Fin m → Kˣ),
      (∀ (k : Fin m) (x : K),
        ι.left (x • PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)
          ⟨k.1, by rw [natDegree_X_pow_sub_C (by omega) a₁]; exact k.2⟩) =
        (αL x * (lam k : K)) • PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)
          ⟨(r₀.1 + k.1 * j) % m, by
            rw [natDegree_X_pow_sub_C (by omega) a₂]; exact Nat.mod_lt _ (by omega)⟩) ∧
      (∀ (l : Fin m) (y : K),
        ι.right (y • PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)
          ⟨l.1, by rw [natDegree_X_pow_sub_C (by omega) a₁]; exact l.2⟩) =
        (αM y * (rho l : K)) • PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)
          ⟨(u₀.1 + l.1 * j) % m, by
            rw [natDegree_X_pow_sub_C (by omega) a₂]; exact Nat.mod_lt _ (by omega)⟩) ∧
      (∀ (r : Fin m) (z : K),
        ι.out (z • PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)
          ⟨r.1, by rw [natDegree_X_pow_sub_C (by omega) a₁]; exact r.2⟩) =
        (αL z * (mu r : K)) • PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)
          ⟨(r₀.1 + u₀.1 + r.1 * j) % m, by
            rw [natDegree_X_pow_sub_C (by omega) a₂]; exact Nat.mod_lt _ (by omega)⟩) := by
  obtain ⟨hL₁, hM₁, hR₁⟩ := hN₁; obtain ⟨hL₂, hM₂, hR₂⟩ := hN₂
  have hdeg₁ := natDegree_X_pow_sub_C (σ := σ₁.toAlgHom) (δ := 0) (m := m) (by omega) a₁
  have hdeg₂ := natDegree_X_pow_sub_C (σ := σ₂.toAlgHom) (δ := 0) (m := m) (by omega) a₂
  have hord₂ : orderOf σ₂ = m := hσ₂.trans hm_eq.symm
  have hσ₂m : σ₂ ^ m = 1 := hord₂ ▸ pow_orderOf_eq_one σ₂
  have hσ₁m : σ₁ ^ m = 1 := by rw [hσ₁, ← pow_mul, mul_comm, pow_mul, hσ₂m, one_pow]
  obtain ⟨r₀, ⟨_, hLrig⟩, _⟩ := isotopy_left_monomial_rigidity σ₁ σ₂ hσ₂ hm
    (le_of_eq hm_eq) a₁ a₂ hf₁ hm₁ hf₂ hm₂ ι hL₁ hL₂ hM₁ hM₂
  obtain ⟨u₀, ⟨_, hRrig⟩, _⟩ := isotopy_right_monomial_rigidity_of_pow_eq_one σ₁ σ₂ hσ₂ hm
    (le_of_eq hm_eq) hσ₁m hσ₂m a₁ a₂ hf₁ hm₁ hf₂ hm₂ ι hM₁ hM₂ hR₁ hR₂
  obtain ⟨αL, hLsm, hOsm⟩ := leftNucleus_aut_smul ι hL₁ hL₂
  obtain ⟨αM, hRsm, _⟩ := middleNucleus_aut_smul ι hM₁ hM₂
  let lamVal : Fin m → K := fun k ↦ (PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)).repr
    (ι.left (PetitAlgebra.monomialBasis ⟨k.1, Nat.lt_of_lt_of_eq k.2 hdeg₁.symm⟩))
    ⟨(r₀.1 + k.1 * j) % m, Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hdeg₂.symm⟩
  let rhoVal : Fin m → K := fun l ↦ (PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)).repr
    (ι.right (PetitAlgebra.monomialBasis ⟨l.1, Nat.lt_of_lt_of_eq l.2 hdeg₁.symm⟩))
    ⟨(u₀.1 + l.1 * j) % m, Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hdeg₂.symm⟩
  have hL_single : ∀ k : Fin m, ι.left (PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)
      ⟨k.1, Nat.lt_of_lt_of_eq k.2 hdeg₁.symm⟩) = lamVal k • PetitAlgebra.monomialBasis
      ⟨(r₀.1 + k.1 * j) % m, Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hdeg₂.symm⟩ :=
    fun k ↦ collapse_single_coord hm a₂ hf₂ hm₂ hdeg₂ hord₂ r₀.1 k.1 _ fun s hs ↦ by
      have h := hLrig k 1 s (by simpa only [one_smul] using hs)
      rwa [hσ₁, ← pow_mul, mul_comm j k.1] at h
  have hR_single : ∀ l : Fin m, ι.right (PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)
      ⟨l.1, Nat.lt_of_lt_of_eq l.2 hdeg₁.symm⟩) = rhoVal l • PetitAlgebra.monomialBasis
      ⟨(u₀.1 + l.1 * j) % m, Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hdeg₂.symm⟩ :=
    fun l ↦ collapse_single_coord hm a₂ hf₂ hm₂ hdeg₂ hord₂ u₀.1 l.1 _ fun π hπ ↦ by
      have h := hRrig l 1 π (by simpa only [one_smul] using hπ)
      rwa [hσ₁, ← pow_mul, mul_comm j l.1] at h
  have hL_ne : ∀ k : Fin m, lamVal k ≠ 0 := fun k h0 ↦ (PetitAlgebra.monomialBasis (hf := hf₁)
    (hm := hm₁)).ne_zero _ (ι.left.injective ((by rw [hL_single k, h0, zero_smul] :
      ι.left _ = 0).trans (map_zero _).symm))
  have hR_ne : ∀ l : Fin m, rhoVal l ≠ 0 := fun l h0 ↦ (PetitAlgebra.monomialBasis (hf := hf₁)
    (hm := hm₁)).ne_zero _ (ι.right.injective ((by rw [hR_single l, h0, zero_smul] :
      ι.right _ = 0).trans (map_zero _).symm))
  have hb₁0 : (1 : PetitAlgebra hf₁ hm₁) = PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)
      ⟨0, Nat.lt_of_lt_of_eq (by omega) hdeg₁.symm⟩ := by
    apply PetitAlgebra.ext; rw [PetitAlgebra.toOre_one, PetitAlgebra.toOre_monomialBasis, pow_zero]
  have hO_single : ∀ r : Fin m, ∃ c : K, c ≠ 0 ∧
      ι.out (PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)
        ⟨r.1, Nat.lt_of_lt_of_eq r.2 hdeg₁.symm⟩) =
      c • PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂) ⟨(r₀.1 + u₀.1 + r.1 * j) % m,
        Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hdeg₂.symm⟩ := by
    intro r
    let b₁r := PetitAlgebra.monomialBasis (hf := hf₁) (hm := hm₁)
      ⟨r.1, Nat.lt_of_lt_of_eq r.2 hdeg₁.symm⟩
    have hne : ι.out b₁r ≠ 0 := fun h0 ↦ (PetitAlgebra.monomialBasis (hf := hf₁)
      (hm := hm₁)).ne_zero _ (ι.out.injective (h0.trans (map_zero _).symm))
    set idxL : Fin _ :=
      ⟨(r₀.1 + r.1 * j) % m, Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hdeg₂.symm⟩
    set idxR0 : Fin _ :=
      ⟨(u₀.1 + 0 * j) % m, Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hdeg₂.symm⟩
    have hmul : ι.out b₁r = (lamVal r • PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂) idxL) *
        (rhoVal ⟨0, by omega⟩ • PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂) idxR0) := by
      rw [← mul_one b₁r, ι.map_mul, hL_single r, hb₁0, hR_single ⟨0, by omega⟩]
    have hidxR0 : idxR0.1 = u₀.1 := by
      dsimp [idxR0]; rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt u₀.2]
    by_cases hsum : idxL.1 + idxR0.1 < m
    · have hlt := Nat.lt_of_lt_of_eq hsum hdeg₂.symm
      have hprod := PetitAlgebra.smul_monomialBasis_mul_of_lt (by omega) hf₂ hm₂ (lamVal r)
        (rhoVal ⟨0, by omega⟩) idxL idxR0 hlt
      have hidx_eq : (⟨idxL.1 + idxR0.1, hlt⟩ : Fin _) = ⟨(r₀.1 + u₀.1 + r.1 * j) % m,
          Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hdeg₂.symm⟩ := by
        ext; dsimp [idxL]
        rw [hidxR0, ← Nat.mod_eq_of_lt (by rwa [← hidxR0] : (r₀.1 + r.1 * j) % m + u₀.1 < m),
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show r₀.1 + r.1 * j + u₀.1 = r₀.1 + u₀.1 + r.1 * j by omega]
      rw [hidx_eq] at hprod
      exact ⟨_, fun h0 ↦ hne (by rw [hmul, hprod, h0, zero_smul]), hmul.trans hprod⟩
    · have hprod := PetitAlgebra.smul_monomialBasis_mul_of_le (by omega) hf₂ hm₂ (lamVal r)
        (rhoVal ⟨0, by omega⟩) idxL idxR0 (Nat.le_of_not_lt hsum)
      have hlt_sub : (r₀.1 + r.1 * j) % m + u₀.1 - m < m := by
        have := Nat.mod_lt (r₀.1 + r.1 * j) (by omega : 0 < m); omega
      have hidx_eq : (⟨idxL.1 + idxR0.1 - m, Nat.lt_of_lt_of_eq (by
            have _h1 := Nat.lt_of_lt_of_eq idxL.2 hdeg₂
            have _h2 := Nat.lt_of_lt_of_eq idxR0.2 hdeg₂; omega) hdeg₂.symm⟩ : Fin _) =
          ⟨(r₀.1 + u₀.1 + r.1 * j) % m,
            Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hdeg₂.symm⟩ := by
        ext; dsimp [idxL]
        rw [hidxR0, ← Nat.mod_eq_of_lt hlt_sub,
          ← Nat.mod_eq_sub_mod (by rw [← hidxR0]; exact Nat.le_of_not_lt hsum),
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show r₀.1 + r.1 * j + u₀.1 = r₀.1 + u₀.1 + r.1 * j by omega]
      rw [hidx_eq] at hprod
      exact ⟨_, fun h0 ↦ hne (by rw [hmul, hprod, h0, zero_smul]), hmul.trans hprod⟩
  choose muVal hmu_ne hmu_eq using hO_single
  refine ⟨αL, αM, r₀, u₀, fun k ↦ Units.mk0 (lamVal k) (hL_ne k),
    fun l ↦ Units.mk0 (rhoVal l) (hR_ne l), fun r ↦ Units.mk0 (muVal r) (hmu_ne r),
    fun k x ↦ by rw [hLsm x, hL_single k, smul_smul]; rfl,
    fun l y ↦ by rw [hRsm y, hR_single l, smul_smul]; rfl,
    fun r z ↦ by rw [hOsm z, hmu_eq r, smul_smul]; rfl⟩

end RigidityStatements

end MonomialRigidity

/-! ### 4. Concrete witnesses -/

/-- Positive witness: over `GaloisField 3 3` with the `ZMod 3`-Frobenius automorphism `σ`, there
exists `a ≠ 0` such that the reciprocal cyclic Petit algebras for `(X ^ 3 - C a, σ⁻¹)` and
`(X ^ 3 - C a⁻¹, σ)` are Albert isotopic and nonassociative. -/
theorem areIsotopic_reciprocal_galoisField_3_3 :
    ∃ (a : GaloisField 3 3) (_ha : a ≠ 0),
      let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) (GaloisField 3 3)
      let hf₁ : IsUnit (X (σ := (σ⁻¹ : GaloisField 3 3 ≃ₐ[ZMod 3] GaloisField 3 3).toAlgHom)
        (δ := 0) ^ 3 - C a).leadingCoeff :=
        (monic_X_pow_sub_C (m := 3) (by decide) a).isUnit_leadingCoeff
      let hm₁ : 1 ≤ (X (σ := (σ⁻¹ : GaloisField 3 3 ≃ₐ[ZMod 3] GaloisField 3 3).toAlgHom)
        (δ := 0) ^ 3 - C a).natDegree := by rw [natDegree_X_pow_sub_C (by decide) a]; decide
      let hf₂ : IsUnit (X (σ := σ.toAlgHom) (δ := 0) ^ 3 - C a⁻¹).leadingCoeff :=
        (monic_X_pow_sub_C (σ := σ.toAlgHom) (δ := 0) (m := 3)
          (by decide) a⁻¹).isUnit_leadingCoeff
      let hm₂ : 1 ≤ (X (σ := σ.toAlgHom) (δ := 0) ^ 3 - C a⁻¹).natDegree := by
        rw [natDegree_X_pow_sub_C (by decide) a⁻¹]; decide
      NonAssocRing.AreIsotopic (ZMod 3) (PetitAlgebra hf₁ hm₁) (PetitAlgebra hf₂ hm₂) ∧
        (¬ ∀ x y z : PetitAlgebra hf₂ hm₂, x * y * z = x * (y * z)) := by
  let K := GaloisField 3 3
  let σ : K ≃ₐ[ZMod 3] K := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) K
  have hrank : Module.finrank (ZMod 3) K = 3 := GaloisField.finrank 3 (by decide : 3 ≠ 0)
  have hord : orderOf σ = 3 :=
    (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod 3) K).trans hrank
  have hpow : σ ^ 3 = 1 := (congrArg (σ ^ ·) hord.symm).trans (pow_orderOf_eq_one σ)
  have hne1 : σ ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hord; omega
  obtain ⟨a, ha_ne⟩ : ∃ a : K, σ a ≠ a := by
    by_contra hall; push Not at hall; exact hne1 (AlgEquiv.ext hall)
  have ha0 : a ≠ 0 := by rintro rfl; exact ha_ne (map_zero σ)
  refine ⟨a, ha0, areIsotopic_reciprocal σ (by decide) hpow ha0, fun hassoc ↦ ?_⟩
  have hdeg := natDegree_X_pow_sub_C (σ := σ.toAlgHom) (δ := 0) (m := 3) (by decide) a⁻¹
  let hf₂ := (monic_X_pow_sub_C (σ := σ.toAlgHom) (δ := 0) (m := 3)
    (by decide) a⁻¹).isUnit_leadingCoeff
  let hm₂ : 1 ≤ (X (σ := σ.toAlgHom) (δ := 0) ^ 3 - C a⁻¹).natDegree := by rw [hdeg]; decide
  let b := PetitAlgebra.monomialBasis (hf := hf₂) (hm := hm₂)
  let e0 : Fin _ := ⟨0, Nat.lt_of_lt_of_eq (by decide) hdeg.symm⟩
  let e1 : Fin _ := ⟨1, Nat.lt_of_lt_of_eq (by decide) hdeg.symm⟩
  let e2 : Fin _ := ⟨2, Nat.lt_of_lt_of_eq (by decide) hdeg.symm⟩
  have h12 : b e1 * b e2 = a⁻¹ • b e0 := by
    simpa only [e0, e1, e2, one_smul, one_mul, algEquiv_iterate_eq_pow, map_one, pow_zero,
      AlgEquiv.one_apply, Nat.reduceAdd, Nat.sub_self] using
      PetitAlgebra.smul_monomialBasis_mul_of_le (σ := σ.toAlgHom) (m := 3) (by decide)
        hf₂ hm₂ 1 1 e1 e2 (by dsimp [e1, e2]; omega)
  have h21 : b e2 * b e1 = a⁻¹ • b e0 := by
    simpa only [e0, e1, e2, one_smul, one_mul, algEquiv_iterate_eq_pow, map_one, pow_zero,
      AlgEquiv.one_apply, Nat.reduceAdd, Nat.sub_self] using
      PetitAlgebra.smul_monomialBasis_mul_of_le (σ := σ.toAlgHom) (m := 3) (by decide)
        hf₂ hm₂ 1 1 e2 e1 (by dsimp [e1, e2]; omega)
  have hxyx : (b e1 * b e2) * b e1 = a⁻¹ • b e1 := by
    rw [h12]; simpa only [e0, e1, one_smul, algEquiv_iterate_eq_pow, pow_zero, AlgEquiv.one_apply,
      mul_one, Nat.zero_add] using PetitAlgebra.smul_monomialBasis_mul_of_lt (σ := σ.toAlgHom)
      (m := 3) (by decide) hf₂ hm₂ a⁻¹ 1 e0 e1 (by dsimp only [e0, e1]; rw [hdeg]; omega)
  have hxyx' : b e1 * (b e2 * b e1) = σ a⁻¹ • b e1 := by
    rw [h21]; simpa only [e0, e1, one_smul, algEquiv_iterate_eq_pow, pow_one, one_mul, Nat.add_zero]
      using PetitAlgebra.smul_monomialBasis_mul_of_lt (σ := σ.toAlgHom) (m := 3) (by decide)
      hf₂ hm₂ 1 a⁻¹ e1 e0 (by dsimp only [e0, e1]; rw [hdeg]; omega)
  have hcoord := congrArg (fun w ↦ b.repr w e1)
    ((hxyx.symm.trans (hassoc (b e1) (b e2) (b e1))).trans hxyx')
  simp only [b, map_smul, PetitAlgebra.monomialBasis.repr_self, Finsupp.smul_single,
    Finsupp.single_apply, ↓reduceIte, smul_eq_mul, mul_one] at hcoord
  rw [map_inv₀, inv_inj] at hcoord; exact ha_ne hcoord.symm

end PaperLib.OreExtension

namespace PaperLib.NonAssocRing

open _root_.NonAssocRing
open scoped Quaternion

/-- Concrete witness on rational quaternions `ℍ[ℚ]`: the conjugation-scaling isotopy
`left x = x * (1 + i)`, `right y = (1 + i)⁻¹ * y`, `out z = z` fixes `j` under `leftNucleusEquiv`
yet sends `j` to `-k` under `middleNucleusEquiv`. -/
theorem quaternion_rat_isotopy_nuclei :
    let jQ : ℍ[ℚ] := ⟨0, 0, 1, 0⟩
    ∃ ι : Isotopy ℚ ℍ[ℚ] ℍ[ℚ],
      ∀ (hjL : jQ ∈ leftNucleus ℍ[ℚ]) (hjM : jQ ∈ middleNucleus ℍ[ℚ]),
        (Isotopy.leftNucleusEquiv ι ⟨jQ, hjL⟩).1 = jQ ∧
        (Isotopy.middleNucleusEquiv ι ⟨jQ, hjM⟩).1 = ⟨0, 0, 0, -1⟩ ∧
        (Isotopy.leftNucleusEquiv ι ⟨jQ, hjL⟩).1 ≠
          (Isotopy.middleNucleusEquiv ι ⟨jQ, hjM⟩).1 := by
  intro jQ
  let u : ℍ[ℚ] := ⟨1, 1, 0, 0⟩; let uInv : ℍ[ℚ] := ⟨1 / 2, -1 / 2, 0, 0⟩
  have hu1 : u * uInv = 1 := by ext <;> simp [u, uInv] <;> norm_num
  have hu2 : uInv * u = 1 := by ext <;> simp [u, uInv] <;> norm_num
  let ι : Isotopy ℚ ℍ[ℚ] ℍ[ℚ] :=
    { left := ⟨⟨⟨fun x ↦ x * u, fun x y ↦ add_mul x y u⟩, fun r x ↦ smul_mul_assoc r x u⟩,
        fun x ↦ x * uInv, fun x ↦ by dsimp; rw [mul_assoc, hu1, mul_one],
        fun x ↦ by dsimp; rw [mul_assoc, hu2, mul_one]⟩
      right :=
        ⟨⟨⟨fun y ↦ uInv * y, fun x y ↦ mul_add uInv x y⟩, fun r y ↦ mul_smul_comm r uInv y⟩,
        fun y ↦ u * y, fun y ↦ by dsimp; rw [← mul_assoc, hu1, one_mul],
        fun y ↦ by dsimp; rw [← mul_assoc, hu2, one_mul]⟩
      out := LinearEquiv.refl ℚ ℍ[ℚ]
      map_mul' := fun x y ↦ by
        change x * y = (x * u) * (uInv * y); rw [mul_assoc, ← mul_assoc u uInv y, hu1, one_mul] }
  refine ⟨ι, fun hjL hjM ↦ ?_⟩
  have hL : (Isotopy.leftNucleusEquiv ι ⟨jQ, hjL⟩).1 = jQ := by
    rw [Isotopy.coe_leftNucleusEquiv_eq_left]; change (jQ * (1 * uInv)) * u = jQ
    rw [one_mul, mul_assoc, hu2, mul_one]
  have hM : (Isotopy.middleNucleusEquiv ι ⟨jQ, hjM⟩).1 = ⟨0, 0, 0, -1⟩ := by
    rw [Isotopy.coe_middleNucleusEquiv_eq_right]; change uInv * (jQ * (u * 1)) = ⟨0, 0, 0, -1⟩
    ext <;> simp [jQ, u, uInv] <;> norm_num
  refine ⟨hL, hM, fun hne ↦ ?_⟩
  rw [hL, hM] at hne; have hj := congrArg QuaternionAlgebra.imJ hne; norm_num at hj

end PaperLib.NonAssocRing

end

