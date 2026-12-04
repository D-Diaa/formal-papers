module

public import PaperLib.Algebra.Quandle.QuandleRing.Augmentation
public import PaperLib.Algebra.Bialgebra.SelfDistributive.Basic
public import Mathlib.RingTheory.Coalgebra.MonoidAlgebra

import Mathlib.Tactic.FinCases

/-!
# Right-Action Quandles and Self-Distributive Bialgebra Structure on Quandle Rings

This module connects right-action shelves, racks, and quandles to `Mathlib`'s left-action
`Shelf`, `Rack`, and `Quandle` typeclasses via `PaperLib.Shelf.RightMagma` and
`PaperLib.Shelf.OfRight`, and proves that every shelf or quandle algebra `PaperLib.QuandleRing k S`
equipped with `Mathlib`'s canonical group-like coalgebra structure (`Coalgebra.comul`, with counit
`PaperLib.QuandleRing.augmentationLinearMap`) is a counital, cocommutative self-distributive
bialgebra. It also proves that over any field `k` distinct from $\mathbb{F}_2$, the quandle ring of
any nonempty quandle fails to be a self-distributive algebra.

## Main definitions

- `PaperLib.NonAssocAlgebra.IsRightRack`, `PaperLib.NonAssocAlgebra.IsRightQuandle`,
  `PaperLib.Shelf.OfRight`, `PaperLib.Shelf.OfRight.equiv`,
  `PaperLib.Shelf.ofRightRightMagmaEquiv`, `PaperLib.Shelf.rightMagmaOfRightEquiv`: right-action
  rack and quandle predicates alongside the equivalence transferring between left-action
  (`Shelf`, `Rack`, `Quandle`) and right-action conventions.

## Main results

- `PaperLib.QuandleRing.comul_single`, `PaperLib.QuandleRing.comul_of`,
  `PaperLib.QuandleRing.counit_eq_augmentationLinearMap`: group-like comultiplication
  `Δ(e_x) = e_x ⊗ e_x` and augmentation counit formulas reusing `Mathlib`'s
  `MonoidAlgebra.instCoalgebra`.
- `PaperLib.QuandleRing.isCoassociativeComul_comul`, `PaperLib.QuandleRing.isCocommComul_comul`,
  `PaperLib.QuandleRing.isCounit_comul_augmentationLinearMap`,
  `PaperLib.QuandleRing.hasCounit_comul`, `PaperLib.QuandleRing.isNonCounitalBialgebra_comul`,
  `PaperLib.QuandleRing.isSelfDistributiveBialgebra_comul`: counital, cocommutative
  self-distributive bialgebra theorem for arbitrary shelf, rack, and quandle algebras
  `PaperLib.QuandleRing k S`.
- `PaperLib.QuandleRing.not_isSelfDistributive_of_exists_sq_ne`,
  `PaperLib.NonAssocAlgebra.not_isRightRack_of_nil`: failure of algebra self-distributivity for
  nonempty quandle rings over fields `k ≠ 𝔽₂` and rack obstruction under right-nilpotency.

## References

- V. G. Bardakov, I. B. S. Passi, and M. Singh, *Quandle rings*, Journal of Algebra and Its
  Applications **18** (2019), no. 8, 1950157, DOI `10.1142/S0219498819501573`.
- N. Andruskiewitsch and M. Graña, *From racks to pointed Hopf algebras*, Advances in Mathematics
  **178** (2003), 177–243, DOI `10.1016/S0001-8708(02)00071-3`.
- P. Dehornoy, *Braids and Self-Distributivity*, Progress in Mathematics **192**, Birkhäuser,
  Basel, 2000, DOI `10.1007/978-3-0348-8442-6`.
-/

public section

open scoped Quandles TensorProduct

namespace PaperLib

/-! ### 1. Right-action shelves, racks, and quandles -/

namespace NonAssocAlgebra

/-- A right rack `(X, *)` is a right self-distributive magma in which every right translation
`z ↦ z * y` is bijective. -/
class IsRightRack (X : Type*) [Mul X] : Prop extends IsSelfDistributive X where
  /-- Every right translation `(· * y)` is bijective on `X`. -/
  bijective_mulRight : ∀ y : X, Function.Bijective (fun x : X ↦ x * y)

/-- Definitional unfolding of `PaperLib.NonAssocAlgebra.IsRightRack`. -/
theorem isRightRack_def (X : Type*) [Mul X] :
    IsRightRack X ↔
      IsSelfDistributive X ∧
        ∀ y : X, Function.Bijective (fun x : X ↦ x * y) :=
  ⟨fun h ↦ ⟨h.toIsSelfDistributive, h.bijective_mulRight⟩, fun ⟨_, h2⟩ ↦ ⟨h2⟩⟩

/-- Equational characterization of `PaperLib.NonAssocAlgebra.IsRightRack`. -/
theorem isRightRack_iff (X : Type*) [Mul X] :
    IsRightRack X ↔
      (∀ a b c : X, (a * b) * c = (a * c) * (b * c)) ∧
        ∀ y : X, Function.Bijective (fun x : X ↦ x * y) := by
  rw [isRightRack_def, isSelfDistributive_iff]

/-- A right quandle `(X, *)` is a right rack in which every element is idempotent (`x * x = x`). -/
class IsRightQuandle (X : Type*) [Mul X] : Prop extends IsRightRack X where
  /-- Every element is idempotent under multiplication: `x * x = x`. -/
  mul_self : ∀ x : X, x * x = x

/-- Definitional unfolding of `PaperLib.NonAssocAlgebra.IsRightQuandle`. -/
theorem isRightQuandle_def (X : Type*) [Mul X] :
    IsRightQuandle X ↔ IsRightRack X ∧ ∀ x : X, x * x = x :=
  ⟨fun h ↦ ⟨h.toIsRightRack, h.mul_self⟩, fun ⟨_, h2⟩ ↦ ⟨h2⟩⟩

/-- Equational characterization of `PaperLib.NonAssocAlgebra.IsRightQuandle`. -/
theorem isRightQuandle_iff (X : Type*) [Mul X] :
    IsRightQuandle X ↔
      ((∀ a b c : X, (a * b) * c = (a * c) * (b * c)) ∧
        ∀ y : X, Function.Bijective (fun x : X ↦ x * y)) ∧
      ∀ x : X, x * x = x := by
  rw [isRightQuandle_def, isRightRack_iff]

/-- In any nontrivial non-unital ring `A` satisfying `(a * b) * c = 0` for all `a, b, c`, `A`
cannot form a right rack under multiplication. -/
theorem not_isRightRack_of_nil {A : Type*} [NonUnitalNonAssocRing A] [Nontrivial A]
    (hnil : ∀ a b c : A, (a * b) * c = 0) : ¬ IsRightRack A := by
  intro hr
  exact IsSelfDistributive.not_surjective_mulRight_of_nontrivial hnil 0
    (hr.bijective_mulRight 0).surjective

end NonAssocAlgebra

namespace Shelf

section RightMagmaInstances
open _root_.PaperLib.NonAssocAlgebra

/-- `Shelf.RightMagma S` is right self-distributive whenever `S` is a left-action `Shelf`. -/
instance instIsSelfDistributiveRightMagma {S : Type*} [Shelf S] :
    IsSelfDistributive (RightMagma S) where
  self_distrib a b c :=
    RightMagma.ext (Shelf.self_distrib (x := c.val) (y := b.val) (z := a.val))

/-- `Shelf.RightMagma R` is a right rack whenever `R` is a left-action `Rack`. -/
instance instIsRightRackRightMagma {R : Type*} [Rack R] :
    IsRightRack (RightMagma R) where
  bijective_mulRight y :=
    ⟨fun {_ _} hab ↦ RightMagma.ext <| (Rack.left_cancel y.val).mp (congrArg RightMagma.val hab),
      fun b ↦ ⟨RightMagma.ofVal (y.val ◃⁻¹ b.val), RightMagma.ext (Rack.act_invAct_eq _ _)⟩⟩

/-- `Shelf.RightMagma Q` is a right quandle whenever `Q` is a left-action `Quandle`. -/
instance instIsRightQuandleRightMagma {Q : Type*} [Quandle Q] :
    IsRightQuandle (RightMagma Q) where
  mul_self x := RightMagma.ext (Quandle.fix (x := x.val))

end RightMagmaInstances

/-- Wrapper equipping a right-action type `(X, *)` with the reversed left-action `x ◃ y = y * x`. -/
@[ext]
structure OfRight (X : Type*) where
  /-- Wraps an element of `X` into `Shelf.OfRight X`. -/
  ofVal ::
  /-- Extracts the underlying element of `X`. -/
  val : X

namespace OfRight
section Carrier
variable {X : Type*}

/-- Extracting `.val` after `Shelf.OfRight.ofVal` recovers `x`. -/
@[simp] theorem val_ofVal (x : X) : (ofVal x).val = x := rfl

/-- Wrapping `x.val` via `Shelf.OfRight.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val (x : OfRight X) : ofVal x.val = x := rfl

/-- Canonical bijection between `Shelf.OfRight X` and `X`. -/
@[expose] def equiv (X : Type*) : OfRight X ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Shelf.OfRight.equiv X`. -/
@[simp, grind =] theorem equiv_apply (x : OfRight X) : equiv X x = x.val := rfl

/-- Evaluation of `(Shelf.OfRight.equiv X).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (x : X) : (equiv X).symm x = ofVal x := rfl

/-- `Shelf.OfRight X` is nonempty whenever `X` is nonempty. -/
instance instNonempty [h : Nonempty X] : Nonempty (OfRight X) := h.map ofVal

/-- `Shelf.OfRight X` is nontrivial whenever `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (OfRight X) :=
  (equiv X).symm.injective.nontrivial

/-- `Shelf.OfRight X` is finite whenever `X` is finite. -/
instance instFinite [Finite X] : Finite (OfRight X) := Finite.of_equiv X (equiv X).symm

/-- `Shelf.OfRight X` carries a canonical `Fintype` structure whenever `X` does. -/
instance instFintype [Fintype X] : Fintype (OfRight X) := Fintype.ofEquiv X (equiv X).symm

end Carrier

section RightToLeft
variable {X : Type*} [Mul X]

/-- Any right self-distributive magma `(X, *)` yields a left-action `Shelf` on `Shelf.OfRight X`
via `x ◃ y = y * x`. -/
instance instShelf [NonAssocAlgebra.IsSelfDistributive X] : Shelf (OfRight X) where
  act x y := ofVal (y.val * x.val)
  self_distrib {x y z} :=
    congrArg ofVal (NonAssocAlgebra.IsSelfDistributive.self_distrib z.val y.val x.val)

/-- Left action on `Shelf.OfRight X` agrees with reversed multiplication `y.val * x.val`. -/
@[simp, grind =] theorem val_act [NonAssocAlgebra.IsSelfDistributive X] (x y : OfRight X) :
    (x ◃ y).val = y.val * x.val := rfl

/-- Left action on wrapped elements of `Shelf.OfRight X`. -/
@[simp, grind =] theorem ofVal_act [NonAssocAlgebra.IsSelfDistributive X] (x y : X) :
    ofVal x ◃ ofVal y = ofVal (y * x) := rfl

/-- Any right rack `(X, *)` yields a left-action `Rack` on `Shelf.OfRight X`. -/
noncomputable instance instRack [hR : NonAssocAlgebra.IsRightRack X] : Rack (OfRight X) where
  invAct x y := ofVal ((Equiv.ofBijective _ (hR.bijective_mulRight x.val)).symm y.val)
  left_inv x y := congrArg ofVal <| by
    change ((Equiv.ofBijective (fun z : X ↦ z * x.val) (hR.bijective_mulRight x.val)).symm
      ((Equiv.ofBijective (fun z : X ↦ z * x.val) (hR.bijective_mulRight x.val)) y.val)) = y.val
    exact Equiv.symm_apply_apply _ _
  right_inv x y := congrArg ofVal <| by
    change (Equiv.ofBijective (fun z : X ↦ z * x.val) (hR.bijective_mulRight x.val))
      ((Equiv.ofBijective (fun z : X ↦ z * x.val) (hR.bijective_mulRight x.val)).symm y.val) =
        y.val
    exact Equiv.apply_symm_apply _ _

/-- Any right quandle `(X, *)` yields a left-action `Quandle` on `Shelf.OfRight X`. -/
noncomputable instance instQuandle [hQ : NonAssocAlgebra.IsRightQuandle X] :
    Quandle (OfRight X) where
  fix {x} := congrArg ofVal (hQ.mul_self x.val)

end RightToLeft
end OfRight

/-- Reversing twice via `Shelf.OfRight (Shelf.RightMagma S)` yields a shelf isomorphism onto `S`. -/
def ofRightRightMagmaEquiv (S : Type*) [Shelf S] : OfRight (RightMagma S) ≃◃ S where
  toFun x := x.val.val
  invFun s := OfRight.ofVal (RightMagma.ofVal s)
  left_inv _ := rfl
  right_inv _ := rfl
  map_act' := rfl

/-- Evaluation of `Shelf.ofRightRightMagmaEquiv S`. -/
@[simp, grind =] theorem ofRightRightMagmaEquiv_apply {S : Type*} [Shelf S]
    (x : OfRight (RightMagma S)) : ofRightRightMagmaEquiv S x = x.val.val := by rfl

/-- Evaluation of `(Shelf.ofRightRightMagmaEquiv S).symm`. -/
@[simp, grind =] theorem ofRightRightMagmaEquiv_symm_apply {S : Type*} [Shelf S] (s : S) :
    (ofRightRightMagmaEquiv S).symm s = OfRight.ofVal (RightMagma.ofVal s) := by rfl

/-- Reversing twice via `Shelf.RightMagma (Shelf.OfRight X)` yields a magma isomorphism onto `X`.
-/
def rightMagmaOfRightEquiv (X : Type*) [Mul X] [NonAssocAlgebra.IsSelfDistributive X] :
    RightMagma (OfRight X) ≃* X where
  toFun x := x.val.val
  invFun a := RightMagma.ofVal (OfRight.ofVal a)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `Shelf.rightMagmaOfRightEquiv X`. -/
@[simp, grind =] theorem rightMagmaOfRightEquiv_apply {X : Type*} [Mul X]
    [NonAssocAlgebra.IsSelfDistributive X] (x : RightMagma (OfRight X)) :
    rightMagmaOfRightEquiv X x = x.val.val := by rfl

/-- Evaluation of `(Shelf.rightMagmaOfRightEquiv X).symm`. -/
@[simp, grind =] theorem rightMagmaOfRightEquiv_symm_apply {X : Type*} [Mul X]
    [NonAssocAlgebra.IsSelfDistributive X] (a : X) :
    (rightMagmaOfRightEquiv X).symm a = RightMagma.ofVal (OfRight.ofVal a) := by rfl

end Shelf

/-! ### 2. Self-distributive bialgebra structure on `QuandleRing k S` -/

namespace QuandleRing

section CoalgebraAPI
variable {k S : Type*} [CommRing k]

/-- Group-like evaluation of Mathlib's `Coalgebra.comul` on `single x r` in `QuandleRing k S`. -/
theorem comul_single (x : S) (r : k) :
    CoalgebraStruct.comul (R := k) (single x r) = r • (of k x ⊗ₜ[k] of k x) := by
  rw [single_eq_smul_of, map_smul, of_def, single_def, MonoidAlgebra.comul_single]
  simp [TensorProduct.smul_tmul']

/-- On canonical basis elements `of k x`, Mathlib's `Coalgebra.comul` satisfies
`Δ(e_x) = e_x ⊗ₜ e_x`. -/
@[simp, grind =]
theorem comul_of (x : S) :
    CoalgebraStruct.comul (R := k) (of k x) = of k x ⊗ₜ[k] of k x := by
  conv_lhs => rw [of_def]
  rw [comul_single, one_smul]

/-- Mathlib's `Coalgebra.counit` on `QuandleRing k S` evaluates `single x r` to `r`. -/
@[simp, grind =]
theorem counit_single (x : S) (r : k) :
    CoalgebraStruct.counit (R := k) (single x r) = r := by
  rw [single_def, MonoidAlgebra.counit_single]
  rfl

/-- Mathlib's `Coalgebra.counit` on `QuandleRing k S` evaluates `of k x` to `1`. -/
@[simp, grind =]
theorem counit_of (x : S) : CoalgebraStruct.counit (R := k) (of k x) = 1 := by
  rw [of_def, counit_single]

/-- `Coalgebra.comul` on `QuandleRing k S` satisfies `InfinitesimalBialgebra.IsCoassociativeComul`.
-/
theorem isCoassociativeComul_comul :
    InfinitesimalBialgebra.IsCoassociativeComul
      (CoalgebraStruct.comul (R := k) (A := QuandleRing k S)) :=
  InfinitesimalBialgebra.isCoassociativeComul_comul

/-- `Coalgebra.comul` on `QuandleRing k S` is cocommutative (`τ ∘ Δ = Δ`). -/
theorem isCocommComul_comul :
    Coalgebra.IsCocommComul (CoalgebraStruct.comul (R := k) (A := QuandleRing k S)) :=
  Coalgebra.isCocommComul_iff _ |>.mpr (_root_.Coalgebra.comm_comp_comul k (QuandleRing k S))

end CoalgebraAPI

section BialgebraStructure
variable {k S : Type*} [CommRing k] [Shelf S]

/-- Mathlib's counit on `QuandleRing k S` coincides with `QuandleRing.augmentationLinearMap k S`.
-/
theorem counit_eq_augmentationLinearMap :
    (CoalgebraStruct.counit (R := k) (A := QuandleRing k S)) = augmentationLinearMap k S := by
  apply (basis k S).ext
  intro x
  simp

/-- Pointwise equality between `Coalgebra.counit` and `QuandleRing.augmentation k S`. -/
theorem counit_apply_eq_augmentation (u : QuandleRing k S) :
    CoalgebraStruct.counit (R := k) u = augmentation k S u := by
  rw [← augmentationLinearMap_apply]
  exact LinearMap.congr_fun (counit_eq_augmentationLinearMap (k := k) (S := S)) u

/-- `QuandleRing.augmentationLinearMap k S` is a counit for `Coalgebra.comul` on `QuandleRing k S`.
-/
theorem isCounit_comul_augmentationLinearMap :
    Coalgebra.IsCounit (CoalgebraStruct.comul (R := k) (A := QuandleRing k S))
      (augmentationLinearMap k S) := by
  rw [← counit_eq_augmentationLinearMap]
  exact Coalgebra.isCounit_comul_counit

/-- `QuandleRing k S` admits a counit (given by augmentation). -/
theorem hasCounit_comul :
    Coalgebra.HasCounit (CoalgebraStruct.comul (R := k) (A := QuandleRing k S)) :=
  (Coalgebra.hasCounit_iff _).mpr ⟨augmentationLinearMap k S, isCounit_comul_augmentationLinearMap⟩

/-- `(QuandleRing k S, Coalgebra.comul)` is a bialgebra: `Coalgebra.comul` is coassociative and
a non-unital `k`-algebra homomorphism. -/
theorem isNonCounitalBialgebra_comul :
    Bialgebra.IsNonCounitalBialgebra (CoalgebraStruct.comul (R := k) (A := QuandleRing k S)) := by
  rw [Bialgebra.isNonCounitalBialgebra_iff_basis (basis k S)]
  refine ⟨isCoassociativeComul_comul, fun x y ↦ ?_⟩
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- `(QuandleRing k S, Coalgebra.comul)` is a self-distributive bialgebra for any shelf (in
particular, any rack or quandle) `S`. -/
theorem isSelfDistributiveBialgebra_comul :
    Bialgebra.IsSelfDistributiveBialgebra
      (CoalgebraStruct.comul (R := k) (A := QuandleRing k S)) := by
  rw [Bialgebra.isSelfDistributiveBialgebra_iff_basis (basis k S)]
  refine ⟨isCoassociativeComul_comul, fun x y ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul],
    fun x y z ↦ ?_⟩
  simp [_root_.Shelf.self_distrib (x := z) (y := y) (z := x)]

end BialgebraStructure

section NonSelfDistributiveAlgebra
variable {k Q : Type*} [Field k] [Quandle Q]

/-- Over any field `k` containing `α` with `α ^ 2 ≠ α` (i.e., `k ≠ 𝔽₂`), the quandle ring
`QuandleRing k Q` of any nonempty quandle `Q` is never a self-distributive algebra. -/
theorem not_isSelfDistributive_of_exists_sq_ne [Nonempty Q] (hα : ∃ α : k, α ^ 2 ≠ α) :
    ¬ NonAssocAlgebra.IsSelfDistributive (QuandleRing k Q) := by
  intro hsd
  obtain ⟨x⟩ := ‹Nonempty Q›
  have hzero : (of k x * of k x) * of k x = 0 :=
    NonAssocAlgebra.IsSelfDistributive.mul_mul_mul_eq_zero_of_exists_sq_ne hα _ _ _
  rw [of_mul_self, of_mul_self] at hzero
  exact of_ne_zero x hzero

/-- Over any finite field `k` with `2 < Fintype.card k`, the quandle ring of any nonempty quandle
is not a self-distributive algebra. -/
theorem not_isSelfDistributive_of_card_gt_two [Fintype k] (hc : 2 < Fintype.card k)
    [Nonempty Q] : ¬ NonAssocAlgebra.IsSelfDistributive (QuandleRing k Q) :=
  not_isSelfDistributive_of_exists_sq_ne
    (NonAssocAlgebra.IsSelfDistributive.exists_sq_ne_of_card_gt_two hc)

/-- Over any infinite field `k`, the quandle ring of any nonempty quandle is not a
self-distributive algebra. -/
theorem not_isSelfDistributive_of_infinite [Infinite k] [Nonempty Q] :
    ¬ NonAssocAlgebra.IsSelfDistributive (QuandleRing k Q) :=
  not_isSelfDistributive_of_exists_sq_ne
    NonAssocAlgebra.IsSelfDistributive.exists_sq_ne_of_infinite

end NonSelfDistributiveAlgebra

section Witnesses

private theorem witness_sdBialgebra_trivial_bool :
    Nontrivial (QuandleRing ℚ (_root_.Shelf.Trivial Bool)) ∧
    Coalgebra.IsCocommComul
      (CoalgebraStruct.comul (R := ℚ) (A := QuandleRing ℚ (_root_.Shelf.Trivial Bool))) ∧
    Coalgebra.HasCounit
      (CoalgebraStruct.comul (R := ℚ) (A := QuandleRing ℚ (_root_.Shelf.Trivial Bool))) ∧
    Bialgebra.IsSelfDistributiveBialgebra
      (CoalgebraStruct.comul (R := ℚ) (A := QuandleRing ℚ (_root_.Shelf.Trivial Bool))) ∧
    ¬ NonAssocAlgebra.IsSelfDistributive
      (QuandleRing ℚ (_root_.Shelf.Trivial Bool)) :=
  ⟨inferInstance, isCocommComul_comul, hasCounit_comul, isSelfDistributiveBialgebra_comul,
    not_isSelfDistributive_of_infinite⟩

private theorem witness_sdBialgebra_dihedral_three :
    Nontrivial (QuandleRing ℚ (Quandle.Dihedral 3)) ∧
    (¬ ∀ u v w : QuandleRing ℚ (Quandle.Dihedral 3), (u * v) * w = u * (v * w)) ∧
    Coalgebra.IsCocommComul
      (CoalgebraStruct.comul (R := ℚ) (A := QuandleRing ℚ (Quandle.Dihedral 3))) ∧
    Coalgebra.HasCounit
      (CoalgebraStruct.comul (R := ℚ) (A := QuandleRing ℚ (Quandle.Dihedral 3))) ∧
    Bialgebra.IsSelfDistributiveBialgebra
      (CoalgebraStruct.comul (R := ℚ) (A := QuandleRing ℚ (Quandle.Dihedral 3))) ∧
    ¬ NonAssocAlgebra.IsSelfDistributive (QuandleRing ℚ (Quandle.Dihedral 3)) := by
  refine ⟨inferInstance, fun h ↦ ?_, isCocommComul_comul, hasCounit_comul,
    isSelfDistributiveBialgebra_comul, not_isSelfDistributive_of_infinite⟩
  have htriv : _root_.Shelf.IsTrivial (Quandle.Dihedral 3) := isAssociative_iff_isTrivial.mp h
  have h01 := congrArg Quandle.Dihedral.toZMod
    (htriv (Quandle.Dihedral.ofZMod 0) (Quandle.Dihedral.ofZMod 1))
  simp only [Quandle.Dihedral.toZMod_act, Quandle.Dihedral.toZMod_ofZMod] at h01
  exact absurd h01 (by decide)

end Witnesses

end QuandleRing

end PaperLib
