module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.OrderIso
public import Mathlib.Order.Hom.Lex

import TauCeti.Order.Hom.Set

/-!
# Interval Restrictions of Order Isomorphisms

This module completes the evaluation, functoriality, order-duality, and lexicographic ray-split
naturality API for interval restrictions of order isomorphisms `e : α ≃o β`:

1. **Closed-ray and closed-interval evaluation (`[Lattice α] [Lattice β]`)**: supplies the
   `@[simp, grind =]` coercion evaluation lemmas `OrderIso.Ici_apply_coe`,
   `OrderIso.Ici_symm_apply_coe`, `OrderIso.Icc_apply_coe`, and `OrderIso.Icc_symm_apply_coe`
   complementing `TauCeti.Order.Hom.Set` (`OrderIso.Iic_apply_coe`, `OrderIso.Iic_symm_apply_coe`),
   together with reflexivity, transitivity, and symmetry laws for `Iic`, `Ici`, and `Icc` and
   lattice-compatibility bridges `OrderIso.IicPreorder_eq_Iic`, `OrderIso.IciPreorder_eq_Ici`, and
   `OrderIso.IccPreorder_eq_Icc`.
2. **Preorder-general restrictions (`[Preorder α] [Preorder β]`)**: constructs all eight restricted
   order isomorphisms `OrderIso.IicPreorder`, `OrderIso.IciPreorder`, `OrderIso.IccPreorder`,
   `OrderIso.Iio`, `OrderIso.Ioi`, `OrderIso.Ioo`, `OrderIso.Ico`, and `OrderIso.Ioc` without
   lattice hypotheses, with `@[simp, grind =]` coercion evaluation lemmas and full
   `refl` / `trans` / `symm` functoriality.
3. **Order-duality exchanges (`[Preorder α] [Preorder β]`)**: constructs canonical interval-duality
   order isomorphisms `OrderIso.IioToDual`, `OrderIso.IoiToDual`, `OrderIso.IooToDual`,
   `OrderIso.IcoToDual`, and `OrderIso.IocToDual` and proves exact conjugation identities relating
   `e.dual.Iio` with `(e.Ioi a).dual`, `e.dual.Ioi` with `(e.Iio a).dual`, `e.dual.Ioo` with
   `(e.Ioo b a).dual`, `e.dual.Ico` with `(e.Ioc b a).dual`, and `e.dual.Ioc` with
   `(e.Ico b a).dual`.
4. **Lexicographic ray-split naturality (`[LinearOrder α] [LinearOrder β]`)**: proves pointwise and
   bundled naturality of `OrderIso.sumLexIioIci` and `OrderIso.sumLexIicIoi` with respect to
   `(e.Iio a).sumLexCongr (e.Ici a)` and `(e.Iic a).sumLexCongr (e.Ioi a)`, together with
   nonemptiness and non-identity integer translation witnesses.

## Main declarations

- `OrderIso.Ici_apply_coe`, `OrderIso.Ici_symm_apply_coe`, `OrderIso.Icc_apply_coe`,
  `OrderIso.Icc_symm_apply_coe`: `@[simp, grind =]` evaluation rules for `OrderIso.Ici` and
  `OrderIso.Icc`.
- `OrderIso.Iic_refl`, `OrderIso.Ici_refl`, `OrderIso.Icc_refl`, `OrderIso.Iic_trans`,
  `OrderIso.Ici_trans`, `OrderIso.Icc_trans`, `OrderIso.Iic_symm`, `OrderIso.Ici_symm`,
  `OrderIso.Icc_symm`: functoriality for closed-interval restrictions on lattices.
- `OrderIso.IicPreorder`, `OrderIso.IciPreorder`, `OrderIso.IccPreorder`,
  `OrderIso.IicPreorder_apply_coe`, `OrderIso.IicPreorder_symm_apply_coe`,
  `OrderIso.IciPreorder_apply_coe`, `OrderIso.IciPreorder_symm_apply_coe`,
  `OrderIso.IccPreorder_apply_coe`, `OrderIso.IccPreorder_symm_apply_coe`,
  `OrderIso.IicPreorder_refl`, `OrderIso.IciPreorder_refl`, `OrderIso.IccPreorder_refl`,
  `OrderIso.IicPreorder_trans`, `OrderIso.IciPreorder_trans`, `OrderIso.IccPreorder_trans`,
  `OrderIso.IicPreorder_symm`, `OrderIso.IciPreorder_symm`, `OrderIso.IccPreorder_symm`,
  `OrderIso.IicPreorder_eq_Iic`, `OrderIso.IciPreorder_eq_Ici`, `OrderIso.IccPreorder_eq_Icc`:
  preorder-general closed-ray and closed-interval restrictions, functoriality, and lattice bridges.
- `OrderIso.Iio`, `OrderIso.Ioi`, `OrderIso.Ioo`, `OrderIso.Ico`, `OrderIso.Ioc`: restrictions of
  `e : α ≃o β` to strict rays and open or half-open bounded intervals in preorders.
- `OrderIso.Iio_refl`, `OrderIso.Ioi_refl`, `OrderIso.Ioo_refl`, `OrderIso.Ico_refl`,
  `OrderIso.Ioc_refl`, `OrderIso.Iio_trans`, `OrderIso.Ioi_trans`, `OrderIso.Ioo_trans`,
  `OrderIso.Ico_trans`, `OrderIso.Ioc_trans`, `OrderIso.Iio_symm`, `OrderIso.Ioi_symm`,
  `OrderIso.Ioo_symm`, `OrderIso.Ico_symm`, `OrderIso.Ioc_symm`: functoriality for strict-ray and
  open/half-open interval restrictions.
- `OrderIso.IioToDual`, `OrderIso.IoiToDual`, `OrderIso.IooToDual`, `OrderIso.IcoToDual`,
  `OrderIso.IocToDual`, `OrderIso.dual_Iio`, `OrderIso.dual_Ioi`, `OrderIso.dual_Ioo`,
  `OrderIso.dual_Ico`, `OrderIso.dual_Ioc`: order-duality isomorphisms and conjugation laws.
- `OrderIso.sumLexIioIci_sumLexCongr_apply`, `OrderIso.sumLexCongr_trans_sumLexIioIci`,
  `OrderIso.sumLexIioIci_symm_trans_sumLexCongr_trans`,
  `OrderIso.sumLexIicIoi_sumLexCongr_apply`, `OrderIso.sumLexCongr_trans_sumLexIicIoi`,
  `OrderIso.sumLexIicIoi_symm_trans_sumLexCongr_trans`: naturality of lexicographic ray splits.
- `OrderIso.instNontrivialIntIcoZeroThree`, `OrderIso.instNontrivialIntIooZeroFour`,
  `OrderIso.nonempty_int_Iio`, `OrderIso.nonempty_int_Ioi`, `OrderIso.nonempty_int_Ico`,
  `OrderIso.nonempty_int_Ioc`, `OrderIso.addRight_Iio_apply_coe_ne`,
  `OrderIso.addRight_Ioi_apply_coe_ne`, `OrderIso.addRight_Ico_apply_coe_ne`,
  `OrderIso.addRight_Ioc_apply_coe_ne`, `OrderIso.exists_int_Ico_apply_ne`: `[Nontrivial]`,
  nonemptiness, and non-identity integer translation witnesses on `ℤ`.
-/

@[expose] public section

namespace OrderIso

section LatticeRefl

variable {α : Type*} [Lattice α]

/-- Restricting `OrderIso.refl α` to `Set.Iic a` yields `OrderIso.refl (Set.Iic a)`. -/
@[simp]
theorem Iic_refl (a : α) : (OrderIso.refl α).Iic a = OrderIso.refl (Set.Iic a) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting `OrderIso.refl α` to `Set.Ici a` yields `OrderIso.refl (Set.Ici a)`. -/
@[simp]
theorem Ici_refl (a : α) : (OrderIso.refl α).Ici a = OrderIso.refl (Set.Ici a) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting `OrderIso.refl α` to `Set.Icc a b` yields `OrderIso.refl (Set.Icc a b)`. -/
@[simp]
theorem Icc_refl (a b : α) : (OrderIso.refl α).Icc a b = OrderIso.refl (Set.Icc a b) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

end LatticeRefl

section Lattice

variable {α β : Type*} [Lattice α] [Lattice β]

/-- Applying an order isomorphism restricted to a closed upper ray evaluates the original order
isomorphism on the underlying element. -/
@[simp, grind =]
theorem Ici_apply_coe (e : α ≃o β) (a : α) (x : Set.Ici a) : ((e.Ici a) x : β) = e x :=
  rfl

/-- Applying the inverse of an order isomorphism restricted to a closed upper ray evaluates the
inverse of the original order isomorphism on the underlying element. -/
@[simp, grind =]
theorem Ici_symm_apply_coe (e : α ≃o β) (a : α) (y : Set.Ici (e a)) :
    ((e.Ici a).symm y : α) = e.symm y :=
  rfl

/-- Applying an order isomorphism restricted to a closed bounded interval evaluates the original
order isomorphism on the underlying element. -/
@[simp, grind =]
theorem Icc_apply_coe (e : α ≃o β) (a b : α) (x : Set.Icc a b) : ((e.Icc a b) x : β) = e x :=
  rfl

/-- Applying the inverse of an order isomorphism restricted to a closed bounded interval evaluates
the inverse of the original order isomorphism on the underlying element. -/
@[simp, grind =]
theorem Icc_symm_apply_coe (e : α ≃o β) (a b : α) (y : Set.Icc (e a) (e b)) :
    ((e.Icc a b).symm y : α) = e.symm y :=
  rfl

/-- Inverting `e.Iic a` agrees with `e.symm.Iic (e a)` followed by the equality transport along
`e.symm (e a) = a`. -/
theorem Iic_symm (e : α ≃o β) (a : α) :
    (e.Iic a).symm =
      (e.symm.Iic (e a)).trans
        (Set.orderIsoOfEq _ _ (congrArg Set.Iic (e.symm_apply_apply a))) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Inverting `e.Ici a` agrees with `e.symm.Ici (e a)` followed by the equality transport along
`e.symm (e a) = a`. -/
theorem Ici_symm (e : α ≃o β) (a : α) :
    (e.Ici a).symm =
      (e.symm.Ici (e a)).trans
        (Set.orderIsoOfEq _ _ (congrArg Set.Ici (e.symm_apply_apply a))) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Inverting `e.Icc a b` agrees with `e.symm.Icc (e a) (e b)` followed by the equality transport
along `e.symm (e a) = a` and `e.symm (e b) = b`. -/
theorem Icc_symm (e : α ≃o β) (a b : α) :
    (e.Icc a b).symm =
      (e.symm.Icc (e a) (e b)).trans
        (Set.orderIsoOfEq _ _ (by rw [e.symm_apply_apply, e.symm_apply_apply])) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

end Lattice

section LatticeTrans

variable {α β γ : Type*} [Lattice α] [Lattice β] [Lattice γ]

/-- Restricting a composite order isomorphism `e.trans f` to `Set.Iic a` factors as `(e.Iic a)`
followed by `f.Iic (e a)`. -/
theorem Iic_trans (e : α ≃o β) (f : β ≃o γ) (a : α) :
    (e.trans f).Iic a = (e.Iic a).trans (f.Iic (e a)) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting a composite order isomorphism `e.trans f` to `Set.Ici a` factors as `(e.Ici a)`
followed by `f.Ici (e a)`. -/
theorem Ici_trans (e : α ≃o β) (f : β ≃o γ) (a : α) :
    (e.trans f).Ici a = (e.Ici a).trans (f.Ici (e a)) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting a composite order isomorphism `e.trans f` to `Set.Icc a b` factors as
`(e.Icc a b)` followed by `f.Icc (e a) (e b)`. -/
theorem Icc_trans (e : α ≃o β) (f : β ≃o γ) (a b : α) :
    (e.trans f).Icc a b = (e.Icc a b).trans (f.Icc (e a) (e b)) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

end LatticeTrans

section Preorder

variable {α β : Type*} [Preorder α] [Preorder β]

/-- An order isomorphism between preorders restricts to an order isomorphism between closed lower
rays `Set.Iic a` and `Set.Iic (e a)` without lattice hypotheses. -/
def IicPreorder (e : α ≃o β) (a : α) : Set.Iic a ≃o Set.Iic (e a) where
  toFun x := ⟨e x, Set.mem_Iic.mpr (e.le_iff_le.mpr x.2)⟩
  invFun y := ⟨e.symm y, Set.mem_Iic.mpr (e.symm_apply_le.mpr y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_rel_iff' := e.le_iff_le

/-- An order isomorphism between preorders restricts to an order isomorphism between closed upper
rays `Set.Ici a` and `Set.Ici (e a)` without lattice hypotheses. -/
def IciPreorder (e : α ≃o β) (a : α) : Set.Ici a ≃o Set.Ici (e a) where
  toFun x := ⟨e x, Set.mem_Ici.mpr (e.le_iff_le.mpr x.2)⟩
  invFun y := ⟨e.symm y, Set.mem_Ici.mpr (e.le_symm_apply.mpr y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_rel_iff' := e.le_iff_le

/-- An order isomorphism between preorders restricts to an order isomorphism between closed bounded
intervals `Set.Icc a b` and `Set.Icc (e a) (e b)` without lattice hypotheses. -/
def IccPreorder (e : α ≃o β) (a b : α) : Set.Icc a b ≃o Set.Icc (e a) (e b) where
  toFun x := ⟨e x, ⟨e.le_iff_le.mpr x.2.1, e.le_iff_le.mpr x.2.2⟩⟩
  invFun y := ⟨e.symm y, ⟨e.le_symm_apply.mpr y.2.1, e.symm_apply_le.mpr y.2.2⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_rel_iff' := e.le_iff_le

/-- An order isomorphism between preorders restricts to an order isomorphism between open lower
rays `Set.Iio a` and `Set.Iio (e a)`. -/
protected def Iio (e : α ≃o β) (a : α) : Set.Iio a ≃o Set.Iio (e a) where
  toFun x := ⟨e x, Set.mem_Iio.mpr (e.lt_iff_lt.mpr x.2)⟩
  invFun y := ⟨e.symm y, Set.mem_Iio.mpr (e.symm_apply_lt.mpr y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_rel_iff' := e.le_iff_le

/-- An order isomorphism between preorders restricts to an order isomorphism between open upper
rays `Set.Ioi a` and `Set.Ioi (e a)`. -/
protected def Ioi (e : α ≃o β) (a : α) : Set.Ioi a ≃o Set.Ioi (e a) where
  toFun x := ⟨e x, Set.mem_Ioi.mpr (e.lt_iff_lt.mpr x.2)⟩
  invFun y := ⟨e.symm y, Set.mem_Ioi.mpr (e.lt_symm_apply.mpr y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_rel_iff' := e.le_iff_le

/-- An order isomorphism between preorders restricts to an order isomorphism between open bounded
intervals `Set.Ioo a b` and `Set.Ioo (e a) (e b)`. -/
protected def Ioo (e : α ≃o β) (a b : α) : Set.Ioo a b ≃o Set.Ioo (e a) (e b) where
  toFun x := ⟨e x, ⟨e.lt_iff_lt.mpr x.2.1, e.lt_iff_lt.mpr x.2.2⟩⟩
  invFun y := ⟨e.symm y, ⟨e.lt_symm_apply.mpr y.2.1, e.symm_apply_lt.mpr y.2.2⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_rel_iff' := e.le_iff_le

/-- An order isomorphism between preorders restricts to an order isomorphism between closed-open
intervals `Set.Ico a b` and `Set.Ico (e a) (e b)`. -/
protected def Ico (e : α ≃o β) (a b : α) : Set.Ico a b ≃o Set.Ico (e a) (e b) where
  toFun x := ⟨e x, ⟨e.le_iff_le.mpr x.2.1, e.lt_iff_lt.mpr x.2.2⟩⟩
  invFun y := ⟨e.symm y, ⟨e.le_symm_apply.mpr y.2.1, e.symm_apply_lt.mpr y.2.2⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_rel_iff' := e.le_iff_le

/-- An order isomorphism between preorders restricts to an order isomorphism between open-closed
intervals `Set.Ioc a b` and `Set.Ioc (e a) (e b)`. -/
protected def Ioc (e : α ≃o β) (a b : α) : Set.Ioc a b ≃o Set.Ioc (e a) (e b) where
  toFun x := ⟨e x, ⟨e.lt_iff_lt.mpr x.2.1, e.le_iff_le.mpr x.2.2⟩⟩
  invFun y := ⟨e.symm y, ⟨e.lt_symm_apply.mpr y.2.1, e.symm_apply_le.mpr y.2.2⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_rel_iff' := e.le_iff_le

/-- Applying `e.IicPreorder a` evaluates `e` on the underlying element. -/
@[simp, grind =]
theorem IicPreorder_apply_coe (e : α ≃o β) (a : α) (x : Set.Iic a) :
    ((e.IicPreorder a) x : β) = e x :=
  rfl

/-- Applying `(e.IicPreorder a).symm` evaluates `e.symm` on the underlying element. -/
@[simp, grind =]
theorem IicPreorder_symm_apply_coe (e : α ≃o β) (a : α) (y : Set.Iic (e a)) :
    ((e.IicPreorder a).symm y : α) = e.symm y :=
  rfl

/-- Applying `e.IciPreorder a` evaluates `e` on the underlying element. -/
@[simp, grind =]
theorem IciPreorder_apply_coe (e : α ≃o β) (a : α) (x : Set.Ici a) :
    ((e.IciPreorder a) x : β) = e x :=
  rfl

/-- Applying `(e.IciPreorder a).symm` evaluates `e.symm` on the underlying element. -/
@[simp, grind =]
theorem IciPreorder_symm_apply_coe (e : α ≃o β) (a : α) (y : Set.Ici (e a)) :
    ((e.IciPreorder a).symm y : α) = e.symm y :=
  rfl

/-- Applying `e.IccPreorder a b` evaluates `e` on the underlying element. -/
@[simp, grind =]
theorem IccPreorder_apply_coe (e : α ≃o β) (a b : α) (x : Set.Icc a b) :
    ((e.IccPreorder a b) x : β) = e x :=
  rfl

/-- Applying `(e.IccPreorder a b).symm` evaluates `e.symm` on the underlying element. -/
@[simp, grind =]
theorem IccPreorder_symm_apply_coe (e : α ≃o β) (a b : α) (y : Set.Icc (e a) (e b)) :
    ((e.IccPreorder a b).symm y : α) = e.symm y :=
  rfl

/-- Applying `e.Iio a` evaluates `e` on the underlying element. -/
@[simp, grind =]
theorem Iio_apply_coe (e : α ≃o β) (a : α) (x : Set.Iio a) : ((e.Iio a) x : β) = e x :=
  rfl

/-- Applying `(e.Iio a).symm` evaluates `e.symm` on the underlying element. -/
@[simp, grind =]
theorem Iio_symm_apply_coe (e : α ≃o β) (a : α) (y : Set.Iio (e a)) :
    ((e.Iio a).symm y : α) = e.symm y :=
  rfl

/-- Applying `e.Ioi a` evaluates `e` on the underlying element. -/
@[simp, grind =]
theorem Ioi_apply_coe (e : α ≃o β) (a : α) (x : Set.Ioi a) : ((e.Ioi a) x : β) = e x :=
  rfl

/-- Applying `(e.Ioi a).symm` evaluates `e.symm` on the underlying element. -/
@[simp, grind =]
theorem Ioi_symm_apply_coe (e : α ≃o β) (a : α) (y : Set.Ioi (e a)) :
    ((e.Ioi a).symm y : α) = e.symm y :=
  rfl

/-- Applying `e.Ioo a b` evaluates `e` on the underlying element. -/
@[simp, grind =]
theorem Ioo_apply_coe (e : α ≃o β) (a b : α) (x : Set.Ioo a b) : ((e.Ioo a b) x : β) = e x :=
  rfl

/-- Applying `(e.Ioo a b).symm` evaluates `e.symm` on the underlying element. -/
@[simp, grind =]
theorem Ioo_symm_apply_coe (e : α ≃o β) (a b : α) (y : Set.Ioo (e a) (e b)) :
    ((e.Ioo a b).symm y : α) = e.symm y :=
  rfl

/-- Applying `e.Ico a b` evaluates `e` on the underlying element. -/
@[simp, grind =]
theorem Ico_apply_coe (e : α ≃o β) (a b : α) (x : Set.Ico a b) : ((e.Ico a b) x : β) = e x :=
  rfl

/-- Applying `(e.Ico a b).symm` evaluates `e.symm` on the underlying element. -/
@[simp, grind =]
theorem Ico_symm_apply_coe (e : α ≃o β) (a b : α) (y : Set.Ico (e a) (e b)) :
    ((e.Ico a b).symm y : α) = e.symm y :=
  rfl

/-- Applying `e.Ioc a b` evaluates `e` on the underlying element. -/
@[simp, grind =]
theorem Ioc_apply_coe (e : α ≃o β) (a b : α) (x : Set.Ioc a b) : ((e.Ioc a b) x : β) = e x :=
  rfl

/-- Applying `(e.Ioc a b).symm` evaluates `e.symm` on the underlying element. -/
@[simp, grind =]
theorem Ioc_symm_apply_coe (e : α ≃o β) (a b : α) (y : Set.Ioc (e a) (e b)) :
    ((e.Ioc a b).symm y : α) = e.symm y :=
  rfl

/-- Inverting `e.IicPreorder a` agrees with `e.symm.IicPreorder (e a)` followed by the equality
transport along `e.symm (e a) = a`. -/
theorem IicPreorder_symm (e : α ≃o β) (a : α) :
    (e.IicPreorder a).symm =
      (e.symm.IicPreorder (e a)).trans
        (Set.orderIsoOfEq _ _ (congrArg Set.Iic (e.symm_apply_apply a))) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Inverting `e.IciPreorder a` agrees with `e.symm.IciPreorder (e a)` followed by the equality
transport along `e.symm (e a) = a`. -/
theorem IciPreorder_symm (e : α ≃o β) (a : α) :
    (e.IciPreorder a).symm =
      (e.symm.IciPreorder (e a)).trans
        (Set.orderIsoOfEq _ _ (congrArg Set.Ici (e.symm_apply_apply a))) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Inverting `e.IccPreorder a b` agrees with `e.symm.IccPreorder (e a) (e b)` followed by the
equality transport along `e.symm (e a) = a` and `e.symm (e b) = b`. -/
theorem IccPreorder_symm (e : α ≃o β) (a b : α) :
    (e.IccPreorder a b).symm =
      (e.symm.IccPreorder (e a) (e b)).trans
        (Set.orderIsoOfEq _ _ (by rw [e.symm_apply_apply, e.symm_apply_apply])) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Inverting `e.Iio a` agrees with `e.symm.Iio (e a)` followed by the equality transport along
`e.symm (e a) = a`. -/
theorem Iio_symm (e : α ≃o β) (a : α) :
    (e.Iio a).symm =
      (e.symm.Iio (e a)).trans
        (Set.orderIsoOfEq _ _ (congrArg Set.Iio (e.symm_apply_apply a))) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Inverting `e.Ioi a` agrees with `e.symm.Ioi (e a)` followed by the equality transport along
`e.symm (e a) = a`. -/
theorem Ioi_symm (e : α ≃o β) (a : α) :
    (e.Ioi a).symm =
      (e.symm.Ioi (e a)).trans
        (Set.orderIsoOfEq _ _ (congrArg Set.Ioi (e.symm_apply_apply a))) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Inverting `e.Ioo a b` agrees with `e.symm.Ioo (e a) (e b)` followed by the equality transport
along `e.symm (e a) = a` and `e.symm (e b) = b`. -/
theorem Ioo_symm (e : α ≃o β) (a b : α) :
    (e.Ioo a b).symm =
      (e.symm.Ioo (e a) (e b)).trans
        (Set.orderIsoOfEq _ _ (by rw [e.symm_apply_apply, e.symm_apply_apply])) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Inverting `e.Ico a b` agrees with `e.symm.Ico (e a) (e b)` followed by the equality transport
along `e.symm (e a) = a` and `e.symm (e b) = b`. -/
theorem Ico_symm (e : α ≃o β) (a b : α) :
    (e.Ico a b).symm =
      (e.symm.Ico (e a) (e b)).trans
        (Set.orderIsoOfEq _ _ (by rw [e.symm_apply_apply, e.symm_apply_apply])) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Inverting `e.Ioc a b` agrees with `e.symm.Ioc (e a) (e b)` followed by the equality transport
along `e.symm (e a) = a` and `e.symm (e b) = b`. -/
theorem Ioc_symm (e : α ≃o β) (a b : α) :
    (e.Ioc a b).symm =
      (e.symm.Ioc (e a) (e b)).trans
        (Set.orderIsoOfEq _ _ (by rw [e.symm_apply_apply, e.symm_apply_apply])) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

end Preorder

section PreorderEqLattice

variable {α β : Type*} [Lattice α] [Lattice β]

/-- On lattices, the preorder-general restriction `OrderIso.IicPreorder` agrees with
`OrderIso.Iic`. -/
theorem IicPreorder_eq_Iic (e : α ≃o β) (a : α) : e.IicPreorder a = e.Iic a :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- On lattices, the preorder-general restriction `OrderIso.IciPreorder` agrees with
`OrderIso.Ici`. -/
theorem IciPreorder_eq_Ici (e : α ≃o β) (a : α) : e.IciPreorder a = e.Ici a :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- On lattices, the preorder-general restriction `OrderIso.IccPreorder` agrees with
`OrderIso.Icc`. -/
theorem IccPreorder_eq_Icc (e : α ≃o β) (a b : α) : e.IccPreorder a b = e.Icc a b :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

end PreorderEqLattice

section PreorderTrans

variable {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]

/-- Restricting a composite order isomorphism `e.trans f` to `Set.Iic a` over preorders factors as
`e.IicPreorder a` followed by `f.IicPreorder (e a)`. -/
@[simp]
theorem IicPreorder_trans (e : α ≃o β) (f : β ≃o γ) (a : α) :
    (e.trans f).IicPreorder a = (e.IicPreorder a).trans (f.IicPreorder (e a)) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting a composite order isomorphism `e.trans f` to `Set.Ici a` over preorders factors as
`e.IciPreorder a` followed by `f.IciPreorder (e a)`. -/
@[simp]
theorem IciPreorder_trans (e : α ≃o β) (f : β ≃o γ) (a : α) :
    (e.trans f).IciPreorder a = (e.IciPreorder a).trans (f.IciPreorder (e a)) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting a composite order isomorphism `e.trans f` to `Set.Icc a b` over preorders factors
as `e.IccPreorder a b` followed by `f.IccPreorder (e a) (e b)`. -/
@[simp]
theorem IccPreorder_trans (e : α ≃o β) (f : β ≃o γ) (a b : α) :
    (e.trans f).IccPreorder a b = (e.IccPreorder a b).trans (f.IccPreorder (e a) (e b)) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting a composite order isomorphism `e.trans f` to `Set.Iio a` factors as `(e.Iio a)`
followed by `f.Iio (e a)`. -/
theorem Iio_trans (e : α ≃o β) (f : β ≃o γ) (a : α) :
    (e.trans f).Iio a = (e.Iio a).trans (f.Iio (e a)) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting a composite order isomorphism `e.trans f` to `Set.Ioi a` factors as `(e.Ioi a)`
followed by `f.Ioi (e a)`. -/
theorem Ioi_trans (e : α ≃o β) (f : β ≃o γ) (a : α) :
    (e.trans f).Ioi a = (e.Ioi a).trans (f.Ioi (e a)) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting a composite order isomorphism `e.trans f` to `Set.Ioo a b` factors as
`(e.Ioo a b)` followed by `f.Ioo (e a) (e b)`. -/
theorem Ioo_trans (e : α ≃o β) (f : β ≃o γ) (a b : α) :
    (e.trans f).Ioo a b = (e.Ioo a b).trans (f.Ioo (e a) (e b)) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting a composite order isomorphism `e.trans f` to `Set.Ico a b` factors as
`(e.Ico a b)` followed by `f.Ico (e a) (e b)`. -/
theorem Ico_trans (e : α ≃o β) (f : β ≃o γ) (a b : α) :
    (e.trans f).Ico a b = (e.Ico a b).trans (f.Ico (e a) (e b)) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting a composite order isomorphism `e.trans f` to `Set.Ioc a b` factors as
`(e.Ioc a b)` followed by `f.Ioc (e a) (e b)`. -/
theorem Ioc_trans (e : α ≃o β) (f : β ≃o γ) (a b : α) :
    (e.trans f).Ioc a b = (e.Ioc a b).trans (f.Ioc (e a) (e b)) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

end PreorderTrans

section PreorderRefl

variable {α : Type*} [Preorder α]

/-- Restricting `OrderIso.refl α` to `Set.Iic a` over a preorder yields
`OrderIso.refl (Set.Iic a)`. -/
@[simp]
theorem IicPreorder_refl (a : α) : (OrderIso.refl α).IicPreorder a = OrderIso.refl (Set.Iic a) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting `OrderIso.refl α` to `Set.Ici a` over a preorder yields
`OrderIso.refl (Set.Ici a)`. -/
@[simp]
theorem IciPreorder_refl (a : α) : (OrderIso.refl α).IciPreorder a = OrderIso.refl (Set.Ici a) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting `OrderIso.refl α` to `Set.Icc a b` over a preorder yields
`OrderIso.refl (Set.Icc a b)`. -/
@[simp]
theorem IccPreorder_refl (a b : α) :
    (OrderIso.refl α).IccPreorder a b = OrderIso.refl (Set.Icc a b) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting `OrderIso.refl α` to `Set.Iio a` yields `OrderIso.refl (Set.Iio a)`. -/
@[simp]
theorem Iio_refl (a : α) : (OrderIso.refl α).Iio a = OrderIso.refl (Set.Iio a) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting `OrderIso.refl α` to `Set.Ioi a` yields `OrderIso.refl (Set.Ioi a)`. -/
@[simp]
theorem Ioi_refl (a : α) : (OrderIso.refl α).Ioi a = OrderIso.refl (Set.Ioi a) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting `OrderIso.refl α` to `Set.Ioo a b` yields `OrderIso.refl (Set.Ioo a b)`. -/
@[simp]
theorem Ioo_refl (a b : α) : (OrderIso.refl α).Ioo a b = OrderIso.refl (Set.Ioo a b) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting `OrderIso.refl α` to `Set.Ico a b` yields `OrderIso.refl (Set.Ico a b)`. -/
@[simp]
theorem Ico_refl (a b : α) : (OrderIso.refl α).Ico a b = OrderIso.refl (Set.Ico a b) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting `OrderIso.refl α` to `Set.Ioc a b` yields `OrderIso.refl (Set.Ioc a b)`. -/
@[simp]
theorem Ioc_refl (a b : α) : (OrderIso.refl α).Ioc a b = OrderIso.refl (Set.Ioc a b) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Canonical order isomorphism identifying `Set.Iio (OrderDual.toDual a)` in `αᵒᵈ` with the order
dual `(Set.Ioi a)ᵒᵈ`. -/
def IioToDual (a : α) : Set.Iio (OrderDual.toDual a) ≃o (Set.Ioi a)ᵒᵈ where
  toFun x := OrderDual.toDual ⟨OrderDual.ofDual x.1, OrderDual.ofDual_lt_ofDual.mpr x.2⟩
  invFun y := ⟨OrderDual.toDual (OrderDual.ofDual y).1,
    OrderDual.toDual_lt_toDual.mpr (OrderDual.ofDual y).2⟩
  left_inv x := Subtype.ext (OrderDual.toDual_ofDual x.1)
  right_inv y := OrderDual.ext (Subtype.ext (OrderDual.ofDual_toDual (OrderDual.ofDual y).1))
  map_rel_iff' := @fun x y ↦ by
    simp only [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual, ← Subtype.coe_le_coe,
      OrderDual.ofDual_le_ofDual]

/-- Canonical order isomorphism identifying `Set.Ioi (OrderDual.toDual a)` in `αᵒᵈ` with the order
dual `(Set.Iio a)ᵒᵈ`. -/
def IoiToDual (a : α) : Set.Ioi (OrderDual.toDual a) ≃o (Set.Iio a)ᵒᵈ where
  toFun x := OrderDual.toDual ⟨OrderDual.ofDual x.1, OrderDual.ofDual_lt_ofDual.mpr x.2⟩
  invFun y := ⟨OrderDual.toDual (OrderDual.ofDual y).1,
    OrderDual.toDual_lt_toDual.mpr (OrderDual.ofDual y).2⟩
  left_inv x := Subtype.ext (OrderDual.toDual_ofDual x.1)
  right_inv y := OrderDual.ext (Subtype.ext (OrderDual.ofDual_toDual (OrderDual.ofDual y).1))
  map_rel_iff' := @fun x y ↦ by
    simp only [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual, ← Subtype.coe_le_coe,
      OrderDual.ofDual_le_ofDual]

/-- Canonical order isomorphism identifying `Set.Ioo (OrderDual.toDual a) (OrderDual.toDual b)` in
`αᵒᵈ` with the order dual `(Set.Ioo b a)ᵒᵈ`. -/
def IooToDual (a b : α) :
    Set.Ioo (OrderDual.toDual a) (OrderDual.toDual b) ≃o (Set.Ioo b a)ᵒᵈ where
  toFun x := OrderDual.toDual
    ⟨OrderDual.ofDual x.1, OrderDual.ofDual_lt_ofDual.mpr x.2.2,
      OrderDual.ofDual_lt_ofDual.mpr x.2.1⟩
  invFun y := ⟨OrderDual.toDual (OrderDual.ofDual y).1,
    OrderDual.toDual_lt_toDual.mpr (OrderDual.ofDual y).2.2,
    OrderDual.toDual_lt_toDual.mpr (OrderDual.ofDual y).2.1⟩
  left_inv x := Subtype.ext (OrderDual.toDual_ofDual x.1)
  right_inv y := OrderDual.ext (Subtype.ext (OrderDual.ofDual_toDual (OrderDual.ofDual y).1))
  map_rel_iff' := @fun x y ↦ by
    simp only [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual, ← Subtype.coe_le_coe,
      OrderDual.ofDual_le_ofDual]

/-- Canonical order isomorphism identifying `Set.Ico (OrderDual.toDual a) (OrderDual.toDual b)` in
`αᵒᵈ` with the order dual `(Set.Ioc b a)ᵒᵈ`. -/
def IcoToDual (a b : α) :
    Set.Ico (OrderDual.toDual a) (OrderDual.toDual b) ≃o (Set.Ioc b a)ᵒᵈ where
  toFun x := OrderDual.toDual
    ⟨OrderDual.ofDual x.1, OrderDual.ofDual_lt_ofDual.mpr x.2.2,
      OrderDual.ofDual_le_ofDual.mpr x.2.1⟩
  invFun y := ⟨OrderDual.toDual (OrderDual.ofDual y).1,
    OrderDual.toDual_le_toDual.mpr (OrderDual.ofDual y).2.2,
    OrderDual.toDual_lt_toDual.mpr (OrderDual.ofDual y).2.1⟩
  left_inv x := Subtype.ext (OrderDual.toDual_ofDual x.1)
  right_inv y := OrderDual.ext (Subtype.ext (OrderDual.ofDual_toDual (OrderDual.ofDual y).1))
  map_rel_iff' := @fun x y ↦ by
    simp only [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual, ← Subtype.coe_le_coe,
      OrderDual.ofDual_le_ofDual]

/-- Canonical order isomorphism identifying `Set.Ioc (OrderDual.toDual a) (OrderDual.toDual b)` in
`αᵒᵈ` with the order dual `(Set.Ico b a)ᵒᵈ`. -/
def IocToDual (a b : α) :
    Set.Ioc (OrderDual.toDual a) (OrderDual.toDual b) ≃o (Set.Ico b a)ᵒᵈ where
  toFun x := OrderDual.toDual
    ⟨OrderDual.ofDual x.1, OrderDual.ofDual_le_ofDual.mpr x.2.2,
      OrderDual.ofDual_lt_ofDual.mpr x.2.1⟩
  invFun y := ⟨OrderDual.toDual (OrderDual.ofDual y).1,
    OrderDual.toDual_lt_toDual.mpr (OrderDual.ofDual y).2.2,
    OrderDual.toDual_le_toDual.mpr (OrderDual.ofDual y).2.1⟩
  left_inv x := Subtype.ext (OrderDual.toDual_ofDual x.1)
  right_inv y := OrderDual.ext (Subtype.ext (OrderDual.ofDual_toDual (OrderDual.ofDual y).1))
  map_rel_iff' := @fun x y ↦ by
    simp only [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual, ← Subtype.coe_le_coe,
      OrderDual.ofDual_le_ofDual]

/-- Evaluating `OrderIso.IioToDual a` unwraps `OrderDual` on the underlying element. -/
@[grind =]
theorem IioToDual_apply_coe (a : α) (x : Set.Iio (OrderDual.toDual a)) :
    ((OrderDual.ofDual (IioToDual a x) : Set.Ioi a) : α) = OrderDual.ofDual x.1 :=
  rfl

/-- Evaluating `(OrderIso.IioToDual a).symm` wraps `OrderDual` on the underlying element. -/
@[grind =]
theorem IioToDual_symm_apply_coe (a : α) (y : (Set.Ioi a)ᵒᵈ) :
    ((IioToDual a).symm y : αᵒᵈ) = OrderDual.toDual (OrderDual.ofDual y).1 :=
  rfl

/-- Evaluating `OrderIso.IoiToDual a` unwraps `OrderDual` on the underlying element. -/
@[grind =]
theorem IoiToDual_apply_coe (a : α) (x : Set.Ioi (OrderDual.toDual a)) :
    ((OrderDual.ofDual (IoiToDual a x) : Set.Iio a) : α) = OrderDual.ofDual x.1 :=
  rfl

/-- Evaluating `(OrderIso.IoiToDual a).symm` wraps `OrderDual` on the underlying element. -/
@[grind =]
theorem IoiToDual_symm_apply_coe (a : α) (y : (Set.Iio a)ᵒᵈ) :
    ((IoiToDual a).symm y : αᵒᵈ) = OrderDual.toDual (OrderDual.ofDual y).1 :=
  rfl

/-- Evaluating `OrderIso.IooToDual a b` unwraps `OrderDual` on the underlying element. -/
@[simp, grind =]
theorem IooToDual_apply_coe (a b : α) (x : Set.Ioo (OrderDual.toDual a) (OrderDual.toDual b)) :
    ((OrderDual.ofDual (IooToDual a b x) : Set.Ioo b a) : α) = OrderDual.ofDual x.1 :=
  rfl

/-- Evaluating `(OrderIso.IooToDual a b).symm` wraps `OrderDual` on the underlying element. -/
@[simp, grind =]
theorem IooToDual_symm_apply_coe (a b : α) (y : (Set.Ioo b a)ᵒᵈ) :
    ((IooToDual a b).symm y : αᵒᵈ) = OrderDual.toDual (OrderDual.ofDual y).1 :=
  rfl

/-- Evaluating `OrderIso.IcoToDual a b` unwraps `OrderDual` on the underlying element. -/
@[simp, grind =]
theorem IcoToDual_apply_coe (a b : α) (x : Set.Ico (OrderDual.toDual a) (OrderDual.toDual b)) :
    ((OrderDual.ofDual (IcoToDual a b x) : Set.Ioc b a) : α) = OrderDual.ofDual x.1 :=
  rfl

/-- Evaluating `(OrderIso.IcoToDual a b).symm` wraps `OrderDual` on the underlying element. -/
@[simp, grind =]
theorem IcoToDual_symm_apply_coe (a b : α) (y : (Set.Ioc b a)ᵒᵈ) :
    ((IcoToDual a b).symm y : αᵒᵈ) = OrderDual.toDual (OrderDual.ofDual y).1 :=
  rfl

/-- Evaluating `OrderIso.IocToDual a b` unwraps `OrderDual` on the underlying element. -/
@[simp, grind =]
theorem IocToDual_apply_coe (a b : α) (x : Set.Ioc (OrderDual.toDual a) (OrderDual.toDual b)) :
    ((OrderDual.ofDual (IocToDual a b x) : Set.Ico b a) : α) = OrderDual.ofDual x.1 :=
  rfl

/-- Evaluating `(OrderIso.IocToDual a b).symm` wraps `OrderDual` on the underlying element. -/
@[simp, grind =]
theorem IocToDual_symm_apply_coe (a b : α) (y : (Set.Ico b a)ᵒᵈ) :
    ((IocToDual a b).symm y : αᵒᵈ) = OrderDual.toDual (OrderDual.ofDual y).1 :=
  rfl

end PreorderRefl

section PreorderDual

variable {α β : Type*} [Preorder α] [Preorder β]

/-- Restricting `e.dual` to `Set.Iio (OrderDual.toDual a)` conjugates `(e.Ioi a).dual` by
`OrderIso.IioToDual`. -/
theorem dual_Iio (e : α ≃o β) (a : α) :
    e.dual.Iio (OrderDual.toDual a) =
      ((IioToDual a).trans (e.Ioi a).dual).trans (IioToDual (e a)).symm :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting `e.dual` to `Set.Ioi (OrderDual.toDual a)` conjugates `(e.Iio a).dual` by
`OrderIso.IoiToDual`. -/
theorem dual_Ioi (e : α ≃o β) (a : α) :
    e.dual.Ioi (OrderDual.toDual a) =
      ((IoiToDual a).trans (e.Iio a).dual).trans (IoiToDual (e a)).symm :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting `e.dual` to `Set.Ioo (OrderDual.toDual a) (OrderDual.toDual b)` conjugates
`(e.Ioo b a).dual` by `OrderIso.IooToDual`. -/
theorem dual_Ioo (e : α ≃o β) (a b : α) :
    e.dual.Ioo (OrderDual.toDual a) (OrderDual.toDual b) =
      ((IooToDual a b).trans (e.Ioo b a).dual).trans (IooToDual (e a) (e b)).symm :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting `e.dual` to `Set.Ico (OrderDual.toDual a) (OrderDual.toDual b)` conjugates
`(e.Ioc b a).dual` by `OrderIso.IcoToDual`. -/
theorem dual_Ico (e : α ≃o β) (a b : α) :
    e.dual.Ico (OrderDual.toDual a) (OrderDual.toDual b) =
      ((IcoToDual a b).trans (e.Ioc b a).dual).trans (IcoToDual (e a) (e b)).symm :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

/-- Restricting `e.dual` to `Set.Ioc (OrderDual.toDual a) (OrderDual.toDual b)` conjugates
`(e.Ico b a).dual` by `OrderIso.IocToDual`. -/
theorem dual_Ioc (e : α ≃o β) (a b : α) :
    e.dual.Ioc (OrderDual.toDual a) (OrderDual.toDual b) =
      ((IocToDual a b).trans (e.Ico b a).dual).trans (IocToDual (e a) (e b)).symm :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl

end PreorderDual

section LinearOrder

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Pointwise naturality of `OrderIso.sumLexIioIci` with respect to an order isomorphism `e`
acting on the lower strict ray `Set.Iio a` and the upper closed ray `Set.Ici a`. -/
theorem sumLexIioIci_sumLexCongr_apply (e : α ≃o β) (a : α) (z : Set.Iio a ⊕ₗ Set.Ici a) :
    OrderIso.sumLexIioIci (e a) ((e.Iio a).sumLexCongr (e.Ici a) z) =
      e (OrderIso.sumLexIioIci a z) :=
  Lex.rec (fun w ↦ Sum.casesOn w (fun u ↦ Iio_apply_coe e a u) (fun v ↦ Ici_apply_coe e a v)) z

/-- Bundled naturality square `(e.Iio a ⊕ₗ e.Ici a)` followed by `OrderIso.sumLexIioIci (e a)`
equals `OrderIso.sumLexIioIci a` followed by `e`. -/
theorem sumLexCongr_trans_sumLexIioIci (e : α ≃o β) (a : α) :
    ((e.Iio a).sumLexCongr (e.Ici a)).trans (OrderIso.sumLexIioIci (e a)) =
      (OrderIso.sumLexIioIci a).trans e :=
  DFunLike.ext _ _ (sumLexIioIci_sumLexCongr_apply e a)

/-- Splitting `α` at `a` into `Set.Iio a ⊕ₗ Set.Ici a`, applying `(e.Iio a).sumLexCongr (e.Ici a)`,
and reassembling `β` at `e a` recovers `e`. -/
@[simp]
theorem sumLexIioIci_symm_trans_sumLexCongr_trans (e : α ≃o β) (a : α) :
    ((OrderIso.sumLexIioIci a).symm.trans ((e.Iio a).sumLexCongr (e.Ici a))).trans
      (OrderIso.sumLexIioIci (e a)) = e :=
  DFunLike.ext _ _ fun x ↦
    (sumLexIioIci_sumLexCongr_apply e a ((OrderIso.sumLexIioIci a).symm x)).trans
      (congrArg e ((OrderIso.sumLexIioIci a).apply_symm_apply x))

/-- Pointwise naturality of `OrderIso.sumLexIicIoi` with respect to an order isomorphism `e`
acting on the lower closed ray `Set.Iic a` and the upper strict ray `Set.Ioi a`. -/
theorem sumLexIicIoi_sumLexCongr_apply (e : α ≃o β) (a : α) (z : Set.Iic a ⊕ₗ Set.Ioi a) :
    OrderIso.sumLexIicIoi (e a) ((e.Iic a).sumLexCongr (e.Ioi a) z) =
      e (OrderIso.sumLexIicIoi a z) :=
  Lex.rec (fun w ↦ Sum.casesOn w (fun u ↦ Iic_apply_coe e a u) (fun v ↦ Ioi_apply_coe e a v)) z

/-- Bundled naturality square `(e.Iic a ⊕ₗ e.Ioi a)` followed by `OrderIso.sumLexIicIoi (e a)`
equals `OrderIso.sumLexIicIoi a` followed by `e`. -/
theorem sumLexCongr_trans_sumLexIicIoi (e : α ≃o β) (a : α) :
    ((e.Iic a).sumLexCongr (e.Ioi a)).trans (OrderIso.sumLexIicIoi (e a)) =
      (OrderIso.sumLexIicIoi a).trans e :=
  DFunLike.ext _ _ (sumLexIicIoi_sumLexCongr_apply e a)

/-- Splitting `α` at `a` into `Set.Iic a ⊕ₗ Set.Ioi a`, applying `(e.Iic a).sumLexCongr (e.Ioi a)`,
and reassembling `β` at `e a` recovers `e`. -/
@[simp]
theorem sumLexIicIoi_symm_trans_sumLexCongr_trans (e : α ≃o β) (a : α) :
    ((OrderIso.sumLexIicIoi a).symm.trans ((e.Iic a).sumLexCongr (e.Ioi a))).trans
      (OrderIso.sumLexIicIoi (e a)) = e :=
  DFunLike.ext _ _ fun x ↦
    (sumLexIicIoi_sumLexCongr_apply e a ((OrderIso.sumLexIicIoi a).symm x)).trans
      (congrArg e ((OrderIso.sumLexIicIoi a).apply_symm_apply x))

end LinearOrder

/-- Half-open integer interval `[0, 3)` contains at least two distinct elements. -/
scoped instance instNontrivialIntIcoZeroThree : Nontrivial (Set.Ico (0 : ℤ) 3) :=
  ⟨⟨0, by decide, by decide⟩, ⟨1, by decide, by decide⟩,
    fun h ↦ (by decide : (0 : ℤ) ≠ 1) (congrArg Subtype.val h)⟩

/-- Open integer interval `(0, 4)` contains at least two distinct elements. -/
scoped instance instNontrivialIntIooZeroFour : Nontrivial (Set.Ioo (0 : ℤ) 4) :=
  ⟨⟨1, by decide, by decide⟩, ⟨2, by decide, by decide⟩,
    fun h ↦ (by decide : (1 : ℤ) ≠ 2) (congrArg Subtype.val h)⟩

/-- Every open lower integer ray `Set.Iio a` is nonempty. -/
theorem nonempty_int_Iio (a : ℤ) : Nonempty (Set.Iio a) :=
  ⟨⟨a - 1, Int.sub_one_lt_of_le le_rfl⟩⟩

/-- Every open upper integer ray `Set.Ioi a` is nonempty. -/
theorem nonempty_int_Ioi (a : ℤ) : Nonempty (Set.Ioi a) :=
  ⟨⟨a + 1, Int.lt_succ a⟩⟩

/-- For integers `a < b`, the closed-open interval `Set.Ico a b` is nonempty. -/
theorem nonempty_int_Ico {a b : ℤ} (hab : a < b) : Nonempty (Set.Ico a b) :=
  ⟨⟨a, le_rfl, hab⟩⟩

/-- For integers `a < b`, the open-closed interval `Set.Ioc a b` is nonempty. -/
theorem nonempty_int_Ioc {a b : ℤ} (hab : a < b) : Nonempty (Set.Ioc a b) :=
  ⟨⟨b, hab, le_rfl⟩⟩

/-- Every nonzero integer translation `OrderIso.addRight k` acts without fixed points on any open
lower integer ray `Set.Iio a`. -/
theorem addRight_Iio_apply_coe_ne {k : ℤ} (hk : k ≠ 0) (a : ℤ) (x : Set.Iio a) :
    (((OrderIso.addRight k).Iio a) x : ℤ) ≠ x.1 :=
  fun h ↦ hk (add_left_cancel (h.trans (add_zero x.1).symm))

/-- Every nonzero integer translation `OrderIso.addRight k` acts without fixed points on any open
upper integer ray `Set.Ioi a`. -/
theorem addRight_Ioi_apply_coe_ne {k : ℤ} (hk : k ≠ 0) (a : ℤ) (x : Set.Ioi a) :
    (((OrderIso.addRight k).Ioi a) x : ℤ) ≠ x.1 :=
  fun h ↦ hk (add_left_cancel (h.trans (add_zero x.1).symm))

/-- Every nonzero integer translation `OrderIso.addRight k` acts without fixed points on any
closed-open integer interval `Set.Ico a b`. -/
theorem addRight_Ico_apply_coe_ne {k : ℤ} (hk : k ≠ 0) (a b : ℤ) (x : Set.Ico a b) :
    (((OrderIso.addRight k).Ico a b) x : ℤ) ≠ x.1 :=
  fun h ↦ hk (add_left_cancel (h.trans (add_zero x.1).symm))

/-- Every nonzero integer translation `OrderIso.addRight k` acts without fixed points on any
open-closed integer interval `Set.Ioc a b`. -/
theorem addRight_Ioc_apply_coe_ne {k : ℤ} (hk : k ≠ 0) (a b : ℤ) (x : Set.Ioc a b) :
    (((OrderIso.addRight k).Ioc a b) x : ℤ) ≠ x.1 :=
  fun h ↦ hk (add_left_cancel (h.trans (add_zero x.1).symm))

/-- Half-open integer interval `[0, 2)` is mapped non-identically onto `[1, 3)` by unit right
translation `x ↦ x + 1` on `ℤ`. -/
theorem exists_int_Ico_apply_ne :
    ∃ e : ℤ ≃o ℤ, ∃ x : Set.Ico (0 : ℤ) 2, ((e.Ico 0 2) x : ℤ) ≠ x.1 :=
  ⟨OrderIso.addRight 1, ⟨0, by decide, by decide⟩, fun h ↦ (by decide : ((0 : ℤ) + 1) ≠ 0) h⟩

end OrderIso

end
