module

public import PaperLib.Logic.Propositional.BasicLogic.Specialization
public import PaperLib.Logic.NonClassical.BasicHoop.Defs

/-!
# Product BL-Algebras, Boolean Skeletons, and Subvarieties of Basic Hoops

This module develops the theory of product BL-algebras (`PaperLib.BLAlgebra.IsProductAlgebra`), the
Boolean skeleton (`PaperLib.BLAlgebra.booleanSkeleton`) of an arbitrary BL-algebra, and the
principal subvarieties of basic hoops: cancellative hoops
(`PaperLib.BasicHoop.IsCancellativeHoop`), Wajsberg hoops (`PaperLib.BasicHoop.IsWajsbergHoop`),
Gödel hoops (`PaperLib.BasicHoop.IsGodelHoop`), generalized Boolean algebras
(`PaperLib.BasicHoop.IsGenBooleanAlgebra`), and product hoops (`PaperLib.BasicHoop.IsProductHoop`).

We show that the complemented elements of any `BLAlgebra L` form a `BooleanAlgebra` and a
`0`-free subreduct (`PaperLib.BLAlgebra.booleanSkeletonSubreduct L`), establish the equational
calculus of product BL-algebras (including `a = neg (neg a) * (a ⊔ neg a)`,
`a ↠ (a * a) = a ⊔ neg a`, cancellation on dense elements, and the cancellative hoop structure on
`PaperLib.BLAlgebra.IsProductAlgebra.denseSubreduct`), separate the product, Łukasiewicz, and
Gödel `t`-algebras on `[0, 1]` and the 3-element lifted Boolean Gödel algebra, introduce the
`0`-free components `PaperLib.BasicHoop.boolPart` and `PaperLib.BasicHoop.cancPart`, and prove
that in any product hoop their ranges form a generalized Boolean subhoop
(`PaperLib.BasicHoop.boolPartSubhoop`) and a cancellative subhoop
(`PaperLib.BasicHoop.cancPartSubhoop`).

## Main declarations

- `PaperLib.BLAlgebra.IsComplemented`, `PaperLib.BLAlgebra.booleanSkeleton`,
  `PaperLib.BLAlgebra.booleanSkeletonSubreduct`: complemented elements of any BL-algebra, their
  induced `BooleanAlgebra`, and their `0`-free subreduct.
- `PaperLib.BLAlgebra.IsProductAlgebra`, `PaperLib.BLAlgebra.isProductAlgebra_tAlgebra_product`,
  `PaperLib.BLAlgebra.IsProductAlgebra.denseSubreduct`,
  `PaperLib.BLAlgebra.IsProductAlgebra.isCancellativeHoop_denseSubreduct`: product BL-algebras,
  equational calculus, dense cancellative subreduct, and unit-interval separation.
- `PaperLib.BasicHoop.IsCancellativeHoop`, `PaperLib.BasicHoop.IsWajsbergHoop`,
  `PaperLib.BasicHoop.wajsbergAdd`, `PaperLib.BasicHoop.IsGodelHoop`,
  `PaperLib.BasicHoop.IsGenBooleanAlgebra`, `PaperLib.BasicHoop.IsProductHoop`: subvarieties of
  basic hoops, invariance under `PaperLib.BasicHoop.Equiv`, closure under subhoops/products/lifts,
  and lifting equivalences.
- `PaperLib.BasicHoop.boolPart`, `PaperLib.BasicHoop.cancPart`,
  `PaperLib.BasicHoop.boolPartSubhoop`, `PaperLib.BasicHoop.cancPartSubhoop`: `0`-free Boolean and
  cancellative components on basic hoops and their subhoop decompositions in product hoops.
- `PaperLib.BasicHoop.Lifting.isGodelAlgebra_bool`,
  `PaperLib.BasicHoop.Lifting.not_isProductAlgebra_bool`,
  `PaperLib.BasicHoop.Lifting.not_isMVAlgebra_bool`: 3-element lifted Boolean Gödel algebra witness.

## References

* P. Hájek, L. Godo, and F. Esteva, *A complete many-valued logic with product-conjunction*,
  Archive for Mathematical Logic **35** (1996), 191–208, doi:10.1007/bf01268618.
* P. Aglianò and F. Montagna, *Varieties of BL-algebras I: general properties*, Journal of Pure
  and Applied Algebra **181** (2003), 105–129, doi:10.1016/s0022-4049(02)00329-8.
* W. J. Blok and I. M. A. Ferreirim, *On the structure of hoops*, Algebra Universalis **43**
  (2000), 233–257, doi:10.1007/s000120050156.
* U. Höhle, *Metamathematics of fuzzy logic*, Fuzzy Sets and Systems **132** (2002),
  doi:10.1016/s0165-0114(02)00356-1.
* M. H. Stone, *Postulates for Boolean Algebras and Generalized Boolean Algebras*, American
  Journal of Mathematics **57** (1935), 703–732, doi:10.2307/2371008.
-/

public section

namespace PaperLib

section BooleanSkeleton
namespace BLAlgebra
variable {L : Type*} [BLAlgebra L]

/-- An element `a` of a BL-algebra `L` is complemented if `a ⊓ neg a = 0` and `a ⊔ neg a = 1`. -/
@[expose] def IsComplemented (a : L) : Prop := a ⊓ neg a = 0 ∧ a ⊔ neg a = 1

@[grind =] lemma isComplemented_iff {a : L} :
    IsComplemented a ↔ a ⊓ neg a = 0 ∧ a ⊔ neg a = 1 := Iff.rfl

/-- In any BL-algebra, `a ⊔ neg a = 1` implies multiplicative idempotence `a * a = a`. -/
lemma mul_self_of_sup_neg_eq_one {a : L} (ha : a ⊔ neg a = 1) : a * a = a := by
  calc
    a * a = a * a ⊔ 0 := by rw [zero_eq_bot, sup_bot_eq]
    _ = a * (a ⊔ neg a) := by rw [BLAlgebra.mul_sup, mul_neg_self]
    _ = a := by rw [ha, mul_one]

/-- In any BL-algebra, `a ⊔ neg a = 1` implies `a * x = a ⊓ x` for every `x ∈ L`. -/
lemma mul_eq_inf_of_sup_neg_eq_one {a : L} (ha : a ⊔ neg a = 1) (x : L) : a * x = a ⊓ x := by
  apply le_antisymm (mul_le_inf a x)
  calc
    a ⊓ x = (a ⊓ x) * (a ⊔ neg a) := by rw [ha, mul_one]
    _ = (a ⊓ x) * a ⊔ (a ⊓ x) * neg a := BLAlgebra.mul_sup _ _ _
    _ ≤ a * x ⊔ 0 := sup_le_sup
      ((mul_le_mul_right inf_le_right a).trans_eq (mul_comm x a))
      ((mul_le_mul_right inf_le_left (neg a)).trans_eq (mul_neg_self a))
    _ = a * x := by rw [zero_eq_bot, sup_bot_eq]

/-- In any BL-algebra, `a ⊔ neg a = 1` implies `a ⊓ neg a = 0`. -/
lemma inf_neg_of_sup_neg_eq_one {a : L} (ha : a ⊔ neg a = 1) : a ⊓ neg a = 0 := by
  rw [← mul_eq_inf_of_sup_neg_eq_one ha (neg a), mul_neg_self]

/-- In any BL-algebra, `a ⊔ neg a = 1` implies `neg (neg a) = a`. -/
lemma neg_neg_of_sup_neg_eq_one {a : L} (ha : a ⊔ neg a = 1) : neg (neg a) = a := by
  apply le_antisymm _ (le_neg_neg a)
  calc
    neg (neg a) = neg (neg a) * (a ⊔ neg a) := by rw [ha, mul_one]
    _ = neg (neg a) * a ⊔ 0 := by rw [BLAlgebra.mul_sup, neg_mul_self (neg a)]
    _ ≤ a := by rw [zero_eq_bot, sup_bot_eq]; exact mul_le_right _ _

/-- In any BL-algebra, `a ⊔ neg a = 1` implies `a ↠ x = neg a ⊔ x` for every `x ∈ L`. -/
lemma resid_eq_neg_sup_of_sup_neg_eq_one {a : L} (ha : a ⊔ neg a = 1) (x : L) :
    (a ↠ x) = neg a ⊔ x := by
  apply le_antisymm
  · calc
      (a ↠ x) = (a ↠ x) * a ⊔ (a ↠ x) * neg a := by rw [← BLAlgebra.mul_sup, ha, mul_one]
      _ ≤ x ⊔ neg a := sup_le_sup (resid_mul_le a x) (mul_le_right _ _)
      _ = neg a ⊔ x := sup_comm _ _
  · rw [le_resid_iff, BLAlgebra.sup_mul, neg_mul_self, zero_eq_bot, bot_sup_eq]
    exact mul_le_left x a

/-- In any BL-algebra, `a` is complemented if and only if `a ⊔ neg a = 1`. -/
theorem isComplemented_iff_sup_neg_eq_one {a : L} : IsComplemented a ↔ a ⊔ neg a = 1 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨inf_neg_of_sup_neg_eq_one h, h⟩⟩

variable (L) in
/-- The Boolean skeleton of a BL-algebra `L`: the set of all complemented elements of `L`. -/
@[expose] def booleanSkeleton : Set L := {a : L | IsComplemented a}

lemma booleanSkeleton_def : booleanSkeleton L = {a : L | IsComplemented a} := rfl

@[simp, grind =] lemma mem_booleanSkeleton_iff {a : L} :
    a ∈ booleanSkeleton L ↔ IsComplemented a := Iff.rfl

/-- `0` belongs to the Boolean skeleton of any BL-algebra. -/
lemma zero_mem_booleanSkeleton : (0 : L) ∈ booleanSkeleton L :=
  isComplemented_iff_sup_neg_eq_one.mpr (by rw [BLAlgebra.neg_zero, zero_eq_bot, bot_sup_eq])

/-- `1` belongs to the Boolean skeleton of any BL-algebra. -/
lemma one_mem_booleanSkeleton : (1 : L) ∈ booleanSkeleton L :=
  isComplemented_iff_sup_neg_eq_one.mpr (by rw [neg_one, zero_eq_bot, sup_bot_eq])

/-- The Boolean skeleton of any BL-algebra is closed under residual negation `neg`. -/
lemma neg_mem_booleanSkeleton {a : L} (ha : a ∈ booleanSkeleton L) :
    neg a ∈ booleanSkeleton L := by
  rw [mem_booleanSkeleton_iff, isComplemented_iff_sup_neg_eq_one,
    neg_neg_of_sup_neg_eq_one ha.2, sup_comm]
  exact ha.2

/-- The Boolean skeleton of any BL-algebra is closed under lattice join `⊔`. -/
lemma sup_mem_booleanSkeleton {a b : L} (ha : a ∈ booleanSkeleton L) (hb : b ∈ booleanSkeleton L) :
    a ⊔ b ∈ booleanSkeleton L := by
  rw [mem_booleanSkeleton_iff, isComplemented_iff_sup_neg_eq_one, BLAlgebra.neg_sup]
  let _ : DistribLattice L := toDistribLattice L
  rw [sup_inf_left, sup_assoc, sup_comm b (neg a), ← sup_assoc, ha.2, one_eq_top, top_sup_eq,
    top_inf_eq, sup_assoc, hb.2, one_eq_top, sup_top_eq]

/-- The Boolean skeleton of any BL-algebra is closed under lattice meet `⊓`. -/
lemma inf_mem_booleanSkeleton {a b : L} (ha : a ∈ booleanSkeleton L) (hb : b ∈ booleanSkeleton L) :
    a ⊓ b ∈ booleanSkeleton L := by
  have hneg : neg (neg a ⊔ neg b) = a ⊓ b := by
    rw [BLAlgebra.neg_sup, neg_neg_of_sup_neg_eq_one ha.2, neg_neg_of_sup_neg_eq_one hb.2]
  rw [← hneg]
  exact neg_mem_booleanSkeleton
    (sup_mem_booleanSkeleton (neg_mem_booleanSkeleton ha) (neg_mem_booleanSkeleton hb))

/-- The Boolean skeleton of any BL-algebra is closed under monoid multiplication `*`. -/
lemma mul_mem_booleanSkeleton {a b : L} (ha : a ∈ booleanSkeleton L) (hb : b ∈ booleanSkeleton L) :
    a * b ∈ booleanSkeleton L := by
  rw [mul_eq_inf_of_sup_neg_eq_one ha.2 b]; exact inf_mem_booleanSkeleton ha hb

/-- The Boolean skeleton of any BL-algebra is closed under residuation `↠`. -/
lemma resid_mem_booleanSkeleton {a b : L} (ha : a ∈ booleanSkeleton L)
    (hb : b ∈ booleanSkeleton L) : (a ↠ b) ∈ booleanSkeleton L := by
  rw [resid_eq_neg_sup_of_sup_neg_eq_one ha.2 b]
  exact sup_mem_booleanSkeleton (neg_mem_booleanSkeleton ha) hb

/-- The Boolean skeleton `BLAlgebra.booleanSkeleton L` of any BL-algebra `L` carries a canonical
`BooleanAlgebra` structure. -/
instance instBooleanAlgebraBooleanSkeleton : BooleanAlgebra (booleanSkeleton L) where
  __ := Subtype.partialOrder _
  sup a b := ⟨a.1 ⊔ b.1, sup_mem_booleanSkeleton a.2 b.2⟩
  le_sup_left a b := le_sup_left (a := a.1) (b := b.1)
  le_sup_right a b := le_sup_right (a := a.1) (b := b.1)
  sup_le a b c := sup_le (a := a.1) (b := b.1) (c := c.1)
  inf a b := ⟨a.1 ⊓ b.1, inf_mem_booleanSkeleton a.2 b.2⟩
  inf_le_left a b := inf_le_left (a := a.1) (b := b.1)
  inf_le_right a b := inf_le_right (a := a.1) (b := b.1)
  le_inf a b c := le_inf (a := b.1) (b := c.1) (c := a.1)
  le_sup_inf a b c := by
    change (a.1 ⊔ b.1) ⊓ (a.1 ⊔ c.1) ≤ a.1 ⊔ (b.1 ⊓ c.1)
    let _ : DistribLattice L := toDistribLattice L; exact le_sup_inf
  top := ⟨1, one_mem_booleanSkeleton⟩
  le_top a := le_one a.1
  bot := ⟨0, zero_mem_booleanSkeleton⟩
  bot_le a := zero_le a.1
  compl a := ⟨neg a.1, neg_mem_booleanSkeleton a.2⟩
  sdiff a b := ⟨a.1 ⊓ neg b.1, inf_mem_booleanSkeleton a.2 (neg_mem_booleanSkeleton b.2)⟩
  himp a b := ⟨a.1 ↠ b.1, resid_mem_booleanSkeleton a.2 b.2⟩
  inf_compl_le_bot a := (a.2.1).le
  top_le_sup_compl a := (a.2.2).ge
  sdiff_eq _ _ := rfl
  himp_eq a b := Subtype.ext <| by
    change (a.1 ↠ b.1) = b.1 ⊔ neg a.1
    rw [resid_eq_neg_sup_of_sup_neg_eq_one a.2.2 b.1, sup_comm]

@[simp, grind =] lemma coe_bot_booleanSkeleton : ((⊥ : booleanSkeleton L) : L) = 0 := rfl

@[simp, grind =] lemma coe_top_booleanSkeleton : ((⊤ : booleanSkeleton L) : L) = 1 := rfl

@[simp, grind =] lemma coe_sup_booleanSkeleton (a b : booleanSkeleton L) :
    ((a ⊔ b : booleanSkeleton L) : L) = (a : L) ⊔ (b : L) := rfl

@[simp, grind =] lemma coe_inf_booleanSkeleton (a b : booleanSkeleton L) :
    ((a ⊓ b : booleanSkeleton L) : L) = (a : L) ⊓ (b : L) := rfl

@[simp, grind =] lemma coe_compl_booleanSkeleton (a : booleanSkeleton L) :
    ((aᶜ : booleanSkeleton L) : L) = neg (a : L) := rfl

@[simp, grind =] lemma coe_himp_booleanSkeleton (a b : booleanSkeleton L) :
    ((a ⇨ b : booleanSkeleton L) : L) = ((a : L) ↠ (b : L)) := rfl

@[simp, grind =] lemma coe_sdiff_booleanSkeleton (a b : booleanSkeleton L) :
    ((a \ b : booleanSkeleton L) : L) = (a : L) ⊓ neg (b : L) := rfl

variable (L) in
/-- The Boolean skeleton of a BL-algebra `L` bundled as a `BLAlgebra.ZeroFreeSubreduct L`. -/
@[expose] def booleanSkeletonSubreduct : ZeroFreeSubreduct L where
  carrier := booleanSkeleton L
  one_mem' := one_mem_booleanSkeleton
  mul_mem' ha hb := mul_mem_booleanSkeleton ha hb
  resid_mem' ha hb := resid_mem_booleanSkeleton ha hb

@[simp, grind =] lemma mem_booleanSkeletonSubreduct_iff {a : L} :
    a ∈ booleanSkeletonSubreduct L ↔ IsComplemented a := Iff.rfl

end BLAlgebra
end BooleanSkeleton

section ProductBLAlgebras
namespace BLAlgebra
variable {L : Type*} [BLAlgebra L]

variable (L) in
/-- A BL-algebra `L` is a product algebra if `neg a ⊔ ((a ↠ (a * b)) ↠ b) = 1` for all `a, b`. -/
@[expose] def IsProductAlgebra : Prop := ∀ a b : L, neg a ⊔ ((a ↠ (a * b)) ↠ b) = 1

@[grind =] lemma isProductAlgebra_iff :
    IsProductAlgebra L ↔ ∀ a b : L, neg a ⊔ ((a ↠ (a * b)) ↠ b) = 1 := Iff.rfl

/-- `PUnit` is a product BL-algebra. -/
theorem isProductAlgebra_punit : IsProductAlgebra _root_.PUnit := fun _ _ ↦ rfl

/-- The two-element Boolean BL-algebra `Bool` is a product BL-algebra. -/
theorem isProductAlgebra_bool : IsProductAlgebra Bool := fun a b ↦ by cases a <;> cases b <;> rfl

/-- Every `BooleanAlgebra` is a product BL-algebra under `BooleanAlgebra.toBLAlgebra`. -/
theorem isProductAlgebra_booleanAlgebra (B : Type*) [BooleanAlgebra B] :
    @IsProductAlgebra B (BooleanAlgebra.toBLAlgebra B) := fun a b ↦ by
  let _ : BLAlgebra B := BooleanAlgebra.toBLAlgebra B
  have hsup : neg a ⊔ a = 1 := by
    rw [show neg a = aᶜ from himp_bot a, sup_comm, sup_compl_eq_top]; rfl
  have hle : a ≤ ((a ↠ (a * b)) ↠ b) := by
    rw [le_resid_iff, mul_comm, ← le_resid_iff]; exact resid_le_resid_right (mul_le_right a b) a
  exact one_le_iff.mp (hsup ▸ sup_le_sup_left hle (neg a))

/-- Binary products of product BL-algebras are product BL-algebras. -/
theorem isProductAlgebra_prod {M : Type*} [BLAlgebra M]
    (hL : IsProductAlgebra L) (hM : IsProductAlgebra M) : IsProductAlgebra (L × M) :=
  fun a b ↦ _root_.Prod.ext (hL a.1 b.1) (hM a.2 b.2)

/-- Indexed direct products of product BL-algebras are product BL-algebras. -/
theorem isProductAlgebra_pi {ι : Type*} {M : ι → Type*} [∀ i, BLAlgebra (M i)]
    (hM : ∀ i, IsProductAlgebra (M i)) : IsProductAlgebra (∀ i, M i) :=
  fun a b ↦ funext fun i ↦ hM i (a i) (b i)

/-- The universe lift `ULift L` of a product BL-algebra `L` is a product BL-algebra. -/
theorem isProductAlgebra_ulift.{w, u} {M : Type u} [BLAlgebra M] (hM : IsProductAlgebra M) :
    IsProductAlgebra (_root_.ULift.{w, u} M) := fun a b ↦ _root_.ULift.ext (hM a.down b.down)

end BLAlgebra

namespace BLEquiv

/-- Isomorphism invariance of `PaperLib.BLAlgebra.IsProductAlgebra`. -/
theorem isProductAlgebra_iff {L M : Type*} [BLAlgebra L] [BLAlgebra M]
    (e : BLEquiv L M) : BLAlgebra.IsProductAlgebra L ↔ BLAlgebra.IsProductAlgebra M := by
  refine ⟨fun h a b ↦ ?_, fun h a b ↦ ?_⟩
  · simpa only [e.map_sup, e.map_neg, e.map_resid, e.map_mul, e.apply_symm_apply, e.map_one]
      using congrArg e (h (e.symm a) (e.symm b))
  · simpa only [e.symm.map_sup, e.symm.map_neg, e.symm.map_resid, e.symm.map_mul,
      e.symm_apply_apply, e.symm.map_one] using congrArg e.symm (h (e a) (e b))

end BLEquiv

section UnitIntervalProductSeparation
open unitInterval
namespace BLAlgebra

private lemma neg_tAlgebra_product_eq_zero {a : TAlgebra TNorm.product} (ha : a ≠ 0) :
    neg a = 0 := by
  have ha0 : (0 : ℝ) < (a.val : ℝ) :=
    lt_of_le_of_ne a.val.2.1 (fun h ↦ ha (TAlgebra.ext (Subtype.ext h.symm)))
  have hm := congrArg (fun x : TAlgebra TNorm.product ↦ (x.val : ℝ)) (neg_mul_self a)
  simp only [TAlgebra.val_mul, TNorm.coe_product, TAlgebra.val_zero, Set.Icc.coe_zero,
    mul_eq_zero] at hm
  exact TAlgebra.ext (Subtype.ext (hm.resolve_right ha0.ne'))

/-- The product `t`-algebra `TAlgebra TNorm.product` on `[0, 1]` is a product BL-algebra. -/
theorem isProductAlgebra_tAlgebra_product : IsProductAlgebra (TAlgebra TNorm.product) := by
  intro a b
  by_cases ha : a = 0
  · subst ha; rw [BLAlgebra.neg_zero, one_eq_top, top_sup_eq]
  · have ha0 : (0 : ℝ) < (a.val : ℝ) :=
      lt_of_le_of_ne a.val.2.1 (fun h ↦ ha (TAlgebra.ext (Subtype.ext h.symm)))
    have hle : (a ↠ (a * b)) ≤ b := by
      have hm : ((a ↠ (a * b)) * a).val ≤ (a * b).val := resid_mul_le a (a * b)
      change ((a ↠ (a * b)).val : ℝ) * (a.val : ℝ) ≤ (a.val : ℝ) * (b.val : ℝ) at hm
      rw [mul_comm (a.val : ℝ) (b.val : ℝ)] at hm
      exact TAlgebra.val_le_val_iff.mp (Subtype.coe_le_coe.mp (le_of_mul_le_mul_right hm ha0))
    rw [le_iff_resid_eq_one.mp hle, one_eq_top, sup_top_eq]

/-- The product `t`-algebra on `[0, 1]` is not an MV-algebra (`neg (neg (1/2)) = 1 ≠ 1/2`). -/
theorem not_isMVAlgebra_tAlgebra_product : ¬ IsMVAlgebra (TAlgebra TNorm.product) := fun h ↦ by
  let x : TAlgebra TNorm.product := ⟨halfUnitInterval⟩
  have hx0 : x ≠ 0 := fun h0 ↦ halfUnitInterval_ne_zero (congrArg TAlgebra.val h0)
  have hx := h x
  rw [neg_tAlgebra_product_eq_zero hx0, BLAlgebra.neg_zero] at hx
  exact halfUnitInterval_ne_one (congrArg TAlgebra.val hx).symm

/-- The product `t`-algebra on `[0, 1]` is not a Gödel algebra. -/
theorem not_isGodelAlgebra_tAlgebra_product :
    ¬ IsGodelAlgebra (TAlgebra TNorm.product) := fun h ↦ by
  let x : TAlgebra TNorm.product := ⟨halfUnitInterval⟩
  have hval := congrArg (fun z : TAlgebra TNorm.product ↦ (z.val : ℝ)) (h x)
  simp only [TAlgebra.val_mul, TNorm.coe_product, coe_halfUnitInterval, x] at hval
  norm_num at hval

/-- The Łukasiewicz `t`-algebra on `[0, 1]` is not a product BL-algebra. -/
theorem not_isProductAlgebra_tAlgebra_lukasiewicz :
    ¬ IsProductAlgebra (TAlgebra TNorm.lukasiewicz) := fun h ↦ by
  let x : TAlgebra TNorm.lukasiewicz := ⟨halfUnitInterval⟩
  have hneg : neg x = x := by
    rw [neg_tAlgebra_lukasiewicz]
    apply TAlgebra.ext; apply Subtype.ext
    simp only [coe_symm_eq, coe_halfUnitInterval, x]; norm_num
  have h0 := h x 0
  rw [BLAlgebra.mul_zero, ← neg_def, ← neg_def, isMVAlgebra_tAlgebra_lukasiewicz x, hneg,
    sup_idem] at h0
  exact halfUnitInterval_ne_one (congrArg TAlgebra.val h0)

/-- The Gödel `t`-algebra on `[0, 1]` is not a product BL-algebra. -/
theorem not_isProductAlgebra_tAlgebra_godel :
    ¬ IsProductAlgebra (TAlgebra TNorm.godel) := fun h ↦ by
  let x : TAlgebra TNorm.godel := ⟨halfUnitInterval⟩
  have hm := congrArg TAlgebra.val (neg_mul_self x)
  rw [TAlgebra.val_mul, TAlgebra.val_zero, TNorm.godel_apply, min_eq_zero_iff] at hm
  have hneg : neg x = 0 := TAlgebra.ext (hm.resolve_right halfUnitInterval_ne_zero)
  have hprod := h x x
  rw [isGodelAlgebra_tAlgebra_godel x, resid_self, one_resid, hneg, zero_eq_bot, bot_sup_eq]
    at hprod
  exact halfUnitInterval_ne_one (congrArg TAlgebra.val hprod)

end BLAlgebra
end UnitIntervalProductSeparation

section ProductCalculus
namespace BLAlgebra
variable {L : Type*} [BLAlgebra L]

/-- In any product BL-algebra, every negated element is complemented: `neg a ⊔ neg (neg a) = 1`. -/
theorem IsProductAlgebra.neg_sup_neg_neg (h : IsProductAlgebra L) (a : L) :
    neg a ⊔ neg (neg a) = 1 := by
  have h0 := h a 0; rwa [BLAlgebra.mul_zero, ← neg_def, ← neg_def] at h0

/-- In any product BL-algebra, `neg a` lies in `booleanSkeleton L`. -/
lemma IsProductAlgebra.neg_mem_booleanSkeleton (h : IsProductAlgebra L) (a : L) :
    neg a ∈ booleanSkeleton L := isComplemented_iff_sup_neg_eq_one.mpr (h.neg_sup_neg_neg a)

/-- In any product BL-algebra, `neg (neg a)` lies in `booleanSkeleton L`. -/
lemma IsProductAlgebra.neg_neg_mem_booleanSkeleton (h : IsProductAlgebra L) (a : L) :
    neg (neg a) ∈ booleanSkeleton L :=
  BLAlgebra.neg_mem_booleanSkeleton (h.neg_mem_booleanSkeleton a)

/-- In any product BL-algebra, every element satisfies `a ⊓ neg a = 0`. -/
theorem IsProductAlgebra.inf_neg (h : IsProductAlgebra L) (a : L) : a ⊓ neg a = 0 := by
  apply BLAlgebra.le_zero_iff.mp
  calc
    a ⊓ neg a ≤ neg (neg a) ⊓ neg a := inf_le_inf_right (neg a) (le_neg_neg a)
    _ = 0 := by rw [inf_comm]; exact (h.neg_mem_booleanSkeleton a).1

/-- Product decomposition `a = neg (neg a) * (a ⊔ neg a)` in any product BL-algebra. -/
theorem IsProductAlgebra.eq_neg_neg_mul_sup_neg (h : IsProductAlgebra L) (a : L) :
    a = neg (neg a) * (a ⊔ neg a) := by
  have hna : neg (neg a) * a = a := by
    rw [mul_eq_inf_of_sup_neg_eq_one (h.neg_neg_mem_booleanSkeleton a).2 a,
      inf_eq_right.mpr (le_neg_neg a)]
  rw [BLAlgebra.mul_sup, hna, neg_mul_self (neg a), zero_eq_bot, sup_bot_eq]

/-- Meet decomposition `a = neg (neg a) ⊓ (a ⊔ neg a)` in any product BL-algebra. -/
theorem IsProductAlgebra.eq_neg_neg_inf_sup_neg (h : IsProductAlgebra L) (a : L) :
    a = neg (neg a) ⊓ (a ⊔ neg a) := by
  rw [← mul_eq_inf_of_sup_neg_eq_one (h.neg_neg_mem_booleanSkeleton a).2 (a ⊔ neg a)]
  exact h.eq_neg_neg_mul_sup_neg a

/-- In any product BL-algebra, `a ↠ (a * a) = a ⊔ neg a` for all `a ∈ L`. -/
theorem IsProductAlgebra.resid_mul_self_eq_sup_neg (h : IsProductAlgebra L) (a : L) :
    (a ↠ (a * a)) = a ⊔ neg a := by
  apply le_antisymm
  · have hstep : (a ↠ (a * a)) ≤ neg a ⊔ a := by
      calc
        (a ↠ (a * a)) = (a ↠ (a * a)) * (neg a ⊔ ((a ↠ (a * a)) ↠ a)) := by rw [h a a, mul_one]
        _ = (a ↠ (a * a)) * neg a ⊔ (a ↠ (a * a)) * ((a ↠ (a * a)) ↠ a) :=
          BLAlgebra.mul_sup _ _ _
        _ ≤ neg a ⊔ a := sup_le_sup (mul_le_right _ _) (mul_resid_le _ _)
    rwa [sup_comm] at hstep
  · refine sup_le (le_resid_mul a a) ?_
    rw [le_resid_iff, neg_mul_self]; exact zero_le _

/-- In any product BL-algebra, `(a ↠ (a * a)) ↠ a = neg (neg a)` for all `a ∈ L`. -/
theorem IsProductAlgebra.resid_resid_mul_self_eq_neg_neg (h : IsProductAlgebra L) (a : L) :
    ((a ↠ (a * a)) ↠ a) = neg (neg a) := by
  rw [h.resid_mul_self_eq_sup_neg a, sup_resid, resid_self, one_eq_top, top_inf_eq,
    resid_eq_neg_sup_of_sup_neg_eq_one (h.neg_mem_booleanSkeleton a).2 a,
    sup_eq_left.mpr (le_neg_neg a)]

/-- In any product BL-algebra, `a ⊔ neg a` is dense: `neg (a ⊔ neg a) = 0`. -/
theorem IsProductAlgebra.neg_sup_neg (h : IsProductAlgebra L) (a : L) : neg (a ⊔ neg a) = 0 := by
  rw [BLAlgebra.neg_sup]; exact (h.neg_mem_booleanSkeleton a).1

/-- In any product BL-algebra, every dense element (`neg a = 0`) satisfies `a ↠ (a * b) = b`. -/
theorem IsProductAlgebra.resid_mul_eq_of_neg_eq_zero (h : IsProductAlgebra L) {a : L}
    (ha : neg a = 0) (b : L) : (a ↠ (a * b)) = b := by
  apply le_antisymm _ (le_resid_mul' b a)
  have h1 := h a b; rw [ha, zero_eq_bot, bot_sup_eq] at h1; exact resid_eq_one_iff.mp h1

/-- In any product BL-algebra, dense elements (`neg a = 0`) are left-cancellable. -/
theorem IsProductAlgebra.mul_left_cancel_of_neg_eq_zero (h : IsProductAlgebra L) {a b c : L}
    (ha : neg a = 0) (hbc : a * b = a * c) : b = c := by
  calc
    b = (a ↠ (a * b)) := (h.resid_mul_eq_of_neg_eq_zero ha b).symm
    _ = c := by rw [hbc]; exact h.resid_mul_eq_of_neg_eq_zero ha c

/-- In any product BL-algebra, residual negation turns multiplication into join. -/
theorem IsProductAlgebra.neg_mul (h : IsProductAlgebra L) (a b : L) :
    neg (a * b) = neg a ⊔ neg b := by
  have hneg_dense : ∀ d c : L, neg d = 0 → neg (d * c) = neg c := fun d c hd ↦ by
    rw [neg_def, mul_comm, ← resid_resid_eq_mul_resid, ← neg_def, hd, ← neg_def]
  calc
    neg (a * b) = neg ((neg (neg a) * (a ⊔ neg a)) * (neg (neg b) * (b ⊔ neg b))) := by
      rw [← h.eq_neg_neg_mul_sup_neg a, ← h.eq_neg_neg_mul_sup_neg b]
    _ = neg ((a ⊔ neg a) * ((b ⊔ neg b) * (neg (neg a) * neg (neg b)))) := by ac_rfl
    _ = neg (neg (neg a) ⊓ neg (neg b)) := by
      rw [hneg_dense _ _ (h.neg_sup_neg a), hneg_dense _ _ (h.neg_sup_neg b),
        mul_eq_inf_of_sup_neg_eq_one (h.neg_neg_mem_booleanSkeleton a).2]
    _ = neg a ⊔ neg b := by
      have hsup : neg (neg a ⊔ neg b) = neg (neg a) ⊓ neg (neg b) :=
        BLAlgebra.neg_sup (neg a) (neg b)
      rw [← hsup, neg_neg_of_sup_neg_eq_one
        (sup_mem_booleanSkeleton (h.neg_mem_booleanSkeleton a) (h.neg_mem_booleanSkeleton b)).2]

/-- In any product BL-algebra, `neg (a ^ n) = neg a` for every nonzero `n : ℕ`. -/
theorem IsProductAlgebra.neg_pow (h : IsProductAlgebra L) (a : L) {n : ℕ} (hn : n ≠ 0) :
    neg (a ^ n) = neg a := by
  induction n with
  | zero => exact absurd rfl hn
  | succ k ih =>
    cases k with
    | zero => rw [pow_one]
    | succ m => rw [pow_succ, h.neg_mul, ih (Nat.succ_ne_zero m), sup_idem]

/-- In any product BL-algebra, `neg (neg (a * b)) = neg (neg a) ⊓ neg (neg b)`. -/
theorem IsProductAlgebra.neg_neg_mul (h : IsProductAlgebra L) (a b : L) :
    neg (neg (a * b)) = neg (neg a) ⊓ neg (neg b) := by
  rw [h.neg_mul, BLAlgebra.neg_sup]

/-- In any product BL-algebra, `neg (neg (a ↠ b)) = (neg (neg a) ↠ neg (neg b))`. -/
theorem IsProductAlgebra.neg_neg_resid (h : IsProductAlgebra L) (a b : L) :
    neg (neg (a ↠ b)) = (neg (neg a) ↠ neg (neg b)) := by
  rw [resid_eq_neg_sup_of_sup_neg_eq_one (h.neg_neg_mem_booleanSkeleton a).2, neg_neg_neg]
  refine le_antisymm ?_ (sup_le (le_trans (resid_le_resid_right (zero_le b) a) (le_neg_neg _))
    (neg_anti (neg_anti (le_resid b a))))
  have hneg_le : neg (neg a ⊔ neg (neg b)) ≤ neg (a ↠ b) := by
    rw [BLAlgebra.neg_sup, neg_neg_neg, le_neg_iff]
    refine BLAlgebra.le_zero_iff.mp ?_
    calc
      (neg (neg a) ⊓ neg b) * (a ↠ b)
        = neg (neg a) * ((a ↠ b) * neg b) := by
          rw [← mul_eq_inf_of_sup_neg_eq_one (h.neg_neg_mem_booleanSkeleton a).2]; ac_rfl
      _ ≤ neg (neg a) * neg a := by
          refine mul_le_mul_left ?_ _
          rw [le_neg_iff, mul_assoc, mul_comm (neg b) a, ← mul_assoc]
          exact BLAlgebra.le_zero_iff.mp
            ((mul_le_mul_right (resid_mul_le a b) (neg b)).trans_eq (mul_neg_self b))
      _ = 0 := neg_mul_self (neg a)
  exact (neg_anti hneg_le).trans_eq (neg_neg_of_sup_neg_eq_one
    (sup_mem_booleanSkeleton (h.neg_mem_booleanSkeleton a) (h.neg_neg_mem_booleanSkeleton b)).2)

/-- A product BL-algebra is an MV-algebra if and only if it is a Gödel algebra (Boolean). -/
theorem IsProductAlgebra.isMVAlgebra_iff_isGodelAlgebra (h : IsProductAlgebra L) :
    IsMVAlgebra L ↔ IsGodelAlgebra L := by
  refine ⟨fun hMV a ↦ mul_self_of_sup_neg_eq_one ?_, fun hG a ↦ neg_neg_of_sup_neg_eq_one ?_⟩
  · have h1 := h.neg_sup_neg_neg a; rwa [hMV a, sup_comm] at h1
  · rw [← h.resid_mul_self_eq_sup_neg a, hG a, resid_self]

/-- The dense elements `{a : L | neg a = 0}` of a product BL-algebra `L` form a `0`-free
subreduct of `L`. -/
@[expose] def IsProductAlgebra.denseSubreduct (h : IsProductAlgebra L) : ZeroFreeSubreduct L where
  carrier := {a : L | neg a = 0}
  one_mem' := neg_one
  mul_mem' {a b} ha hb := by rw [Set.mem_ofPred_eq, h.neg_mul, ha, hb, sup_idem]
  resid_mem' {a b} _ hb := BLAlgebra.le_zero_iff.mp (hb ▸ neg_anti (le_resid b a))

@[simp, grind =] lemma IsProductAlgebra.mem_denseSubreduct_iff (h : IsProductAlgebra L) {a : L} :
    a ∈ h.denseSubreduct ↔ neg a = 0 := Iff.rfl

/-- The dense subreduct of a product BL-algebra coincides with `{a ⊔ neg a | a : L}`. -/
theorem IsProductAlgebra.mem_denseSubreduct_iff_exists_sup_neg (h : IsProductAlgebra L) {x : L} :
    x ∈ h.denseSubreduct ↔ ∃ a : L, a ⊔ neg a = x :=
  ⟨fun hx ↦ ⟨x, by rw [h.mem_denseSubreduct_iff] at hx; rw [hx, zero_eq_bot, sup_bot_eq]⟩,
    by rintro ⟨a, rfl⟩; exact h.neg_sup_neg a⟩

end BLAlgebra
end ProductCalculus
end ProductBLAlgebras

section BasicHoopSubvarieties
namespace BasicHoop

section CancellativeAndWajsberg
variable {H : Type*} [BasicHoop H]

variable (H) in
/-- A basic hoop `H` is cancellative if `(a ↠ (a * b)) = b` for all `a, b ∈ H`. -/
@[expose] def IsCancellativeHoop : Prop := ∀ a b : H, (a ↠ (a * b)) = b

@[grind =] lemma isCancellativeHoop_iff :
    IsCancellativeHoop H ↔ ∀ a b : H, (a ↠ (a * b)) = b := Iff.rfl

/-- A basic hoop `H` is cancellative if and only if multiplication is left-cancellable. -/
theorem isCancellativeHoop_iff_mul_left_cancel :
    IsCancellativeHoop H ↔ ∀ a b c : H, a * b = a * c → b = c := by
  refine ⟨fun h a b c hbc ↦ by rw [← h a b, hbc, h a c], fun h a b ↦ h a (a ↠ (a * b)) b ?_⟩
  rw [← inf_eq_mul_resid]; exact inf_eq_right.mpr (mul_le_left a b)

variable (H) in
/-- A basic hoop `H` is a Wajsberg hoop if `((a ↠ b) ↠ b) = ((b ↠ a) ↠ a)` for all `a, b ∈ H`. -/
@[expose] def IsWajsbergHoop : Prop := ∀ a b : H, ((a ↠ b) ↠ b) = ((b ↠ a) ↠ a)

@[grind =] lemma isWajsbergHoop_iff :
    IsWajsbergHoop H ↔ ∀ a b : H, ((a ↠ b) ↠ b) = ((b ↠ a) ↠ a) := Iff.rfl

/-- A basic hoop `H` is a Wajsberg hoop if and only if `((a ↠ b) ↠ b) = a ⊔ b`. -/
theorem isWajsbergHoop_iff_resid_resid_eq_sup :
    IsWajsbergHoop H ↔ ∀ a b : H, ((a ↠ b) ↠ b) = a ⊔ b :=
  ⟨fun h a b ↦ by rw [sup_eq_resid_resid_inf, ← h a b, inf_idem],
    fun h a b ↦ by rw [h a b, h b a, sup_comm]⟩

/-- Every cancellative basic hoop is a Wajsberg hoop. -/
theorem IsCancellativeHoop.isWajsbergHoop (h : IsCancellativeHoop H) : IsWajsbergHoop H := by
  rw [isWajsbergHoop_iff_resid_resid_eq_sup]; intro a b
  let u : H := a ⊔ b
  have hu_a : u * (u ↠ a) = a := mul_resid_eq_of_le le_sup_left
  have hu_b : u * (u ↠ b) = b := mul_resid_eq_of_le le_sup_right
  have hab : (a ↠ b) = ((u ↠ a) ↠ (u ↠ b)) := by
    calc
      (a ↠ b) = ((u * (u ↠ a)) ↠ (u * (u ↠ b))) := by rw [hu_a, hu_b]
      _ = ((u ↠ a) ↠ (u ↠ (u * (u ↠ b)))) := by
        rw [mul_comm u (u ↠ a), ← resid_resid_eq_mul_resid]
      _ = ((u ↠ a) ↠ (u ↠ b)) := by rw [h u (u ↠ b)]
  have hkill : ((u ↠ a) ↠ (u ↠ b)) = u ↠ b := by
    calc
      ((u ↠ a) ↠ (u ↠ b)) = ((u ↠ a) ↠ (u ↠ b)) ⊓ ((u ↠ b) ↠ (u ↠ b)) := by
        rw [resid_self, one_eq_top, inf_top_eq]
      _ = (((u ↠ a) ⊔ (u ↠ b)) ↠ (u ↠ b)) := (sup_resid _ _ _).symm
      _ = (u ↠ b) := by rw [← resid_sup, resid_self u, one_resid]
  calc
    ((a ↠ b) ↠ b) = ((u ↠ b) ↠ (u * (u ↠ b))) := by rw [hab, hkill, hu_b]
    _ = ((u ↠ b) ↠ ((u ↠ b) * u)) := by rw [mul_comm u (u ↠ b)]
    _ = u := h (u ↠ b) u

/-- Induced Wajsberg dual addition `a ⊕ b = (a ↠ (a * b)) ↠ b` on a basic hoop `H`. -/
@[expose] def wajsbergAdd (a b : H) : H := (a ↠ (a * b)) ↠ b

@[grind =] lemma wajsbergAdd_def (a b : H) : wajsbergAdd a b = (a ↠ (a * b)) ↠ b := rfl

@[simp, grind =] lemma wajsbergAdd_one (a : H) : wajsbergAdd a 1 = 1 := by
  rw [wajsbergAdd_def, resid_one]

@[simp, grind =] lemma one_wajsbergAdd (a : H) : wajsbergAdd 1 a = 1 := by
  rw [wajsbergAdd_def, one_mul, one_resid, resid_self]

/-- Left lower bound `a ≤ wajsbergAdd a b` in any basic hoop. -/
lemma le_wajsbergAdd_left (a b : H) : a ≤ wajsbergAdd a b := by
  rw [wajsbergAdd_def, le_resid_iff, mul_comm, ← le_resid_iff]
  exact resid_le_resid_right (mul_le_right a b) a

/-- Right lower bound `b ≤ wajsbergAdd a b` in any basic hoop. -/
lemma le_wajsbergAdd_right (a b : H) : b ≤ wajsbergAdd a b := by
  rw [wajsbergAdd_def]; exact le_resid b _

private lemma IsWajsbergHoop.wajsbergAdd_eq_resid_resid (h : IsWajsbergHoop H) {a b z : H}
    (hz : z ≤ a * b) : wajsbergAdd a b = (a ↠ z) ↠ b := by
  have hW := isWajsbergHoop_iff_resid_resid_eq_sup.mp h
  have hres : (a ↠ (a * b)) = (a ↠ z) ⊔ b := by
    apply le_antisymm _ (sup_le (resid_le_resid_right hz a) (le_resid_mul' b a))
    have hsup_idem : ((((a ↠ z) ⊔ b) ↠ z) ↠ z) = (a ↠ z) ⊔ b := by
      rw [hW, sup_eq_left.mpr ((hz.trans (mul_le_right a b)).trans le_sup_right)]
    have haz : ((a ↠ z) ↠ z) = a := by rw [hW, sup_eq_left.mpr (hz.trans (mul_le_left a b))]
    rw [← hsup_idem, le_resid_iff, sup_resid, haz, inf_eq_mul_resid, resid_resid_eq_mul_resid,
      ← mul_assoc]
    exact (mul_le_mul_right (resid_mul_le a (a * b)) _).trans (mul_resid_le (a * b) z)
  rw [wajsbergAdd_def, hres, sup_resid, resid_self, one_eq_top, inf_top_eq]

/-- Commutativity of `wajsbergAdd` in a Wajsberg hoop: `wajsbergAdd a b = wajsbergAdd b a`. -/
theorem IsWajsbergHoop.wajsbergAdd_comm (h : IsWajsbergHoop H) (a b : H) :
    wajsbergAdd a b = wajsbergAdd b a := by
  have hW := isWajsbergHoop_iff_resid_resid_eq_sup.mp h
  have ha : ((a ↠ (a * b)) ↠ (a * b)) = a := by rw [hW, sup_eq_left.mpr (mul_le_left a b)]
  have hb : ((b ↠ (a * b)) ↠ (a * b)) = b := by rw [hW, sup_eq_left.mpr (mul_le_right a b)]
  calc
    wajsbergAdd a b = (a ↠ (a * b)) ↠ ((b ↠ (a * b)) ↠ (a * b)) := by rw [wajsbergAdd_def, hb]
    _ = (b ↠ (a * b)) ↠ ((a ↠ (a * b)) ↠ (a * b)) := resid_comm _ _ _
    _ = wajsbergAdd b a := by rw [ha, mul_comm a b, ← wajsbergAdd_def]

/-- Residuation distributes from the right into `wajsbergAdd` in a Wajsberg hoop. -/
theorem IsWajsbergHoop.resid_wajsbergAdd_right (h : IsWajsbergHoop H) (a b c : H) :
    (c ↠ wajsbergAdd a b) = wajsbergAdd a (c ↠ b) := by
  rw [h.wajsbergAdd_eq_resid_resid (le_refl (a * b)),
    h.wajsbergAdd_eq_resid_resid (mul_le_mul_left (le_resid b c) a), resid_comm]

/-- Associativity of `wajsbergAdd` in a Wajsberg hoop. -/
theorem IsWajsbergHoop.wajsbergAdd_assoc (h : IsWajsbergHoop H) (a b c : H) :
    wajsbergAdd (wajsbergAdd a b) c = wajsbergAdd a (wajsbergAdd b c) := by
  let z : H := a * b * c
  have hz_ab : z ≤ a * b := mul_le_left (a * b) c
  have hz_cb : z ≤ c * b := by
    rw [show z = a * (c * b) by dsimp [z]; rw [mul_assoc, mul_comm b c]]
    exact mul_le_right a (c * b)
  calc
    wajsbergAdd (wajsbergAdd a b) c = wajsbergAdd c (wajsbergAdd a b) := h.wajsbergAdd_comm _ c
    _ = (c ↠ z) ↠ wajsbergAdd a b :=
      h.wajsbergAdd_eq_resid_resid (hz_cb.trans (mul_le_mul_left (le_wajsbergAdd_right a b) c))
    _ = (c ↠ z) ↠ ((a ↠ z) ↠ b) := by rw [h.wajsbergAdd_eq_resid_resid hz_ab]
    _ = (a ↠ z) ↠ ((c ↠ z) ↠ b) := resid_comm _ _ _
    _ = (a ↠ z) ↠ wajsbergAdd b c := by
      rw [← h.wajsbergAdd_eq_resid_resid hz_cb, h.wajsbergAdd_comm c b]
    _ = wajsbergAdd a (wajsbergAdd b c) :=
      (h.wajsbergAdd_eq_resid_resid
        (hz_ab.trans (mul_le_mul_left (le_wajsbergAdd_left b c) a))).symm

variable (H) in
/-- A basic hoop `H` is a Gödel hoop if its multiplication is idempotent: `a * a = a`. -/
@[expose] def IsGodelHoop : Prop := ∀ a : H, a * a = a

@[grind =] lemma isGodelHoop_iff : IsGodelHoop H ↔ ∀ a : H, a * a = a := Iff.rfl

/-- A basic hoop `H` is a Gödel hoop if and only if `a * b = a ⊓ b` for all `a, b ∈ H`. -/
theorem isGodelHoop_iff_mul_eq_inf : IsGodelHoop H ↔ ∀ a b : H, a * b = a ⊓ b := by
  refine ⟨fun h a b ↦ le_antisymm (mul_le_inf a b) ?_, fun h a ↦ by rw [h a a, inf_idem]⟩
  exact (h (a ⊓ b)).symm.trans_le (mul_le_mul inf_le_left inf_le_right)

/-- In an idempotent Wajsberg hoop, `wajsbergAdd` reduces to lattice join `a ⊔ b`. -/
theorem IsWajsbergHoop.wajsbergAdd_eq_sup_of_isGodelHoop (hW : IsWajsbergHoop H)
    (hG : IsGodelHoop H) (a b : H) : wajsbergAdd a b = a ⊔ b := by
  rw [wajsbergAdd_def, isGodelHoop_iff_mul_eq_inf.mp hG, resid_inf, resid_self, one_eq_top,
    top_inf_eq, isWajsbergHoop_iff_resid_resid_eq_sup.mp hW]

variable (H) in
/-- A basic hoop `H` is a generalized Boolean algebra if it is both a Wajsberg and Gödel hoop. -/
@[expose] def IsGenBooleanAlgebra : Prop := IsWajsbergHoop H ∧ IsGodelHoop H

@[grind =] lemma isGenBooleanAlgebra_iff :
    IsGenBooleanAlgebra H ↔ IsWajsbergHoop H ∧ IsGodelHoop H := Iff.rfl

/-- In a generalized Boolean algebra, `wajsbergAdd a b = a ⊔ b`. -/
theorem IsGenBooleanAlgebra.wajsbergAdd_eq_sup (h : IsGenBooleanAlgebra H) (a b : H) :
    wajsbergAdd a b = a ⊔ b := h.1.wajsbergAdd_eq_sup_of_isGodelHoop h.2 a b

/-- In a generalized Boolean algebra, `wajsbergAdd a a = a`. -/
theorem IsGenBooleanAlgebra.wajsbergAdd_self (h : IsGenBooleanAlgebra H) (a : H) :
    wajsbergAdd a a = a := by rw [h.wajsbergAdd_eq_sup, sup_idem]

end CancellativeAndWajsberg

section ProductHoopDef

private inductive BLTerm (K : Type*) where
  | var : K → BLTerm K | zero : BLTerm K
  | mul : BLTerm K → BLTerm K → BLTerm K | resid : BLTerm K → BLTerm K → BLTerm K

private def blTermEval {K P : Type*} [BLAlgebra P] (f : K → P) : BLTerm K → P
  | .var k => f k | .zero => 0
  | .mul x y => blTermEval f x * blTermEval f y
  | .resid x y => BLAlgebra.resid (blTermEval f x) (blTermEval f y)

private def blTermQuotEval {K P : Type*} [BLAlgebra P] (f : K → P) :
    Quotient (Setoid.ker (blTermEval f)) → P :=
  Quotient.lift (blTermEval f) fun _ _ h ↦ h

private lemma blTermQuotEval_injective {K P : Type*} [BLAlgebra P] (f : K → P) :
    Function.Injective (blTermQuotEval f) := by rintro ⟨a⟩ ⟨b⟩ h; exact Quotient.sound h

@[instance_reducible]
private def blTermQuotBLAlgebra {K P : Type*} [BasicHoop K] [BLAlgebra P] (f : K → P)
    (hf1 : f 1 = 1) : BLAlgebra (Quotient (Setoid.ker (blTermEval f))) :=
  let eval := blTermQuotEval f
  let hinj := blTermQuotEval_injective f
  let mulOp : Quotient (Setoid.ker (blTermEval f)) → Quotient (Setoid.ker (blTermEval f)) →
      Quotient (Setoid.ker (blTermEval f)) :=
    Quotient.lift₂ (fun x y ↦ ⟦BLTerm.mul x y⟧)
      fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (congrArg₂ (· * ·) h₁ h₂)
  let resOp : Quotient (Setoid.ker (blTermEval f)) → Quotient (Setoid.ker (blTermEval f)) →
      Quotient (Setoid.ker (blTermEval f)) :=
    Quotient.lift₂ (fun x y ↦ ⟦BLTerm.resid x y⟧)
      fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (congrArg₂ BLAlgebra.resid h₁ h₂)
  let infOp := fun x y ↦ mulOp x (resOp x y)
  let supOp := fun x y ↦ infOp (resOp (resOp x y) y) (resOp (resOp y x) x)
  have hmul : ∀ x y, eval (mulOp x y) = eval x * eval y := by rintro ⟨x⟩ ⟨y⟩; rfl
  have hres : ∀ x y, eval (resOp x y) = BLAlgebra.resid (eval x) (eval y) := by
    rintro ⟨x⟩ ⟨y⟩; rfl
  have hinf : ∀ x y, eval (infOp x y) = eval x ⊓ eval y := fun x y ↦ by
    change eval (mulOp x (resOp x y)) = eval x ⊓ eval y
    rw [hmul, hres, ← BLAlgebra.inf_eq_mul_resid]
  have hsup : ∀ x y, eval (supOp x y) = eval x ⊔ eval y := fun x y ↦ by
    change eval (infOp (resOp (resOp x y) y) (resOp (resOp y x) x)) = eval x ⊔ eval y
    rw [hinf, hres, hres, hres, hres, ← BLAlgebra.sup_eq_resid_resid_inf]
  have h1 : eval ⟦BLTerm.var 1⟧ = 1 := hf1
  { le x y := eval x ≤ eval y, lt x y := eval x < eval y
    le_refl x := le_refl (eval x)
    le_trans _ _ _ := le_trans
    lt_iff_le_not_ge x y := lt_iff_le_not_ge (a := eval x) (b := eval y)
    le_antisymm _ _ h₁ h₂ := hinj (le_antisymm h₁ h₂)
    sup := supOp
    le_sup_left x y := by rw [hsup]; exact le_sup_left
    le_sup_right x y := by rw [hsup]; exact le_sup_right
    sup_le x y z h₁ h₂ := by rw [hsup]; exact sup_le h₁ h₂
    inf := infOp
    inf_le_left x y := by rw [hinf]; exact inf_le_left
    inf_le_right x y := by rw [hinf]; exact inf_le_right
    le_inf x y z h₁ h₂ := by rw [hinf]; exact le_inf h₁ h₂
    top := ⟦BLTerm.var 1⟧, bot := ⟦BLTerm.zero⟧
    le_top x := by rw [h1]; exact BLAlgebra.le_one _
    bot_le x := BLAlgebra.zero_le _
    zero := ⟦BLTerm.zero⟧, one := ⟦BLTerm.var 1⟧, mul := mulOp
    mul_assoc x y z := hinj (by
      change eval (mulOp (mulOp x y) z) = eval (mulOp x (mulOp y z))
      simp only [hmul, mul_assoc])
    one_mul x := hinj (by
      change eval (mulOp ⟦BLTerm.var 1⟧ x) = eval x; rw [hmul, h1, one_mul])
    mul_one x := hinj (by
      change eval (mulOp x ⟦BLTerm.var 1⟧) = eval x; rw [hmul, h1, mul_one])
    mul_comm x y := hinj (by
      change eval (mulOp x y) = eval (mulOp y x); simp only [hmul, mul_comm])
    zero_eq_bot := rfl, one_eq_top := rfl, resid := resOp
    le_resid_iff x y z := by
      change eval z ≤ eval (resOp x y) ↔ eval (mulOp z x) ≤ eval y
      rw [hres, hmul, BLAlgebra.le_resid_iff]
    inf_eq_mul_resid _ _ := rfl
    resid_sup_resid x y := hinj (by
      change eval (supOp (resOp x y) (resOp y x)) = eval ⟦BLTerm.var 1⟧
      rw [hsup, hres, hres, h1, BLAlgebra.resid_sup_resid]) }

universe u v

variable (H) in
/-- A basic hoop `H` is a product hoop if it is hoop-isomorphic to a `0`-free subreduct of some
product BL-algebra. -/
@[expose] def IsProductHoop (H : Type u) [BasicHoop H] : Prop :=
  ∃ (P : Type u) (_ : BLAlgebra P) (_ : BLAlgebra.IsProductAlgebra P)
    (S : BLAlgebra.ZeroFreeSubreduct P), Nonempty (BasicHoop.Equiv H S)

@[grind =] lemma isProductHoop_iff {H : Type u} [BasicHoop H] :
    IsProductHoop H ↔
      ∃ (P : Type u) (_ : BLAlgebra P) (_ : BLAlgebra.IsProductAlgebra P)
        (S : BLAlgebra.ZeroFreeSubreduct P), Nonempty (BasicHoop.Equiv H S) := Iff.rfl

private lemma isProductHoop_of_hoopEquiv {H : Type u} {K : Type v} [BasicHoop H] [BasicHoop K]
    (e : BasicHoop.Equiv K H) (hH : IsProductHoop H) : IsProductHoop K := by
  rcases hH with ⟨P, _, hP, S, ⟨eS⟩⟩
  let φ : BasicHoop.Equiv K S := e.trans eS
  let f : K → P := fun k ↦ (φ k : P)
  have hf1 : f 1 = 1 := by dsimp [f]; rw [φ.map_one, S.coe_one]
  have hfmul : ∀ a b, f (a * b) = f a * f b := fun a b ↦ by
    dsimp [f]; rw [φ.map_mul, S.coe_mul]
  have hfres : ∀ a b, f (a ↠ b) = BLAlgebra.resid (f a) (f b) := fun a b ↦ by
    dsimp [f]; rw [φ.map_resid, S.coe_resid]
  let instBL := blTermQuotBLAlgebra f hf1
  let Q := Quotient (Setoid.ker (blTermEval f))
  let eval := blTermQuotEval f
  have heval_inj : Function.Injective eval := blTermQuotEval_injective f
  have heval_zero : eval (@Zero.zero Q instBL.toZero) = 0 := rfl
  have heval_one : eval (@One.one Q instBL.toOne) = 1 := hf1
  have heval_mul : ∀ x y : Q, eval (@Mul.mul Q instBL.toMul x y) = eval x * eval y := by
    rintro ⟨x⟩ ⟨y⟩; rfl
  have heval_res : ∀ x y : Q,
      eval (@BLAlgebra.resid Q instBL x y) = BLAlgebra.resid (eval x) (eval y) := by
    rintro ⟨x⟩ ⟨y⟩; rfl
  have heval_sup : ∀ x y : Q, eval (@Max.max Q instBL.toMax x y) = eval x ⊔ eval y := fun x y ↦ by
    change eval (@Mul.mul Q instBL.toMul
      (@BLAlgebra.resid Q instBL (@BLAlgebra.resid Q instBL x y) y)
      (@BLAlgebra.resid Q instBL
        (@BLAlgebra.resid Q instBL (@BLAlgebra.resid Q instBL x y) y)
        (@BLAlgebra.resid Q instBL (@BLAlgebra.resid Q instBL y x) x))) =
      eval x ⊔ eval y
    rw [heval_mul, heval_res, heval_res, heval_res, heval_res, heval_res, heval_res, heval_res]
    calc
      BLAlgebra.resid (BLAlgebra.resid (eval x) (eval y)) (eval y) *
          BLAlgebra.resid
            (BLAlgebra.resid (BLAlgebra.resid (eval x) (eval y)) (eval y))
            (BLAlgebra.resid (BLAlgebra.resid (eval y) (eval x)) (eval x))
        = BLAlgebra.resid (BLAlgebra.resid (eval x) (eval y)) (eval y) ⊓
            BLAlgebra.resid (BLAlgebra.resid (eval y) (eval x)) (eval x) :=
          (BLAlgebra.inf_eq_mul_resid _ _).symm
      _ = eval x ⊔ eval y := (BLAlgebra.sup_eq_resid_resid_inf _ _).symm
  have hQ : @BLAlgebra.IsProductAlgebra Q instBL := fun a b ↦ heval_inj <| by
    change eval (@Max.max Q instBL.toMax
      (@BLAlgebra.resid Q instBL a (@Zero.zero Q instBL.toZero))
      (@BLAlgebra.resid Q instBL (@BLAlgebra.resid Q instBL a
        (@Mul.mul Q instBL.toMul a b)) b)) = eval (@One.one Q instBL.toOne)
    rw [heval_sup, heval_res, heval_zero, ← BLAlgebra.neg_def, heval_res, heval_res,
      heval_mul, heval_one, hP (eval a) (eval b)]
  let SQ : @BLAlgebra.ZeroFreeSubreduct Q instBL :=
    @BLAlgebra.ZeroFreeSubreduct.mk Q instBL (Set.range (fun k : K ↦ (⟦BLTerm.var k⟧ : Q)))
      ⟨1, rfl⟩
      (by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a * b, heval_inj (by
          change f (a * b) = eval (@Mul.mul Q instBL.toMul ⟦BLTerm.var a⟧ ⟦BLTerm.var b⟧)
          rw [heval_mul]; exact hfmul a b)⟩)
      (by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a ↠ b, heval_inj (by
          change f (a ↠ b) =
            eval (@BLAlgebra.resid Q instBL ⟦BLTerm.var a⟧ ⟦BLTerm.var b⟧)
          rw [heval_res]; exact hfres a b)⟩)
  have hinj : Function.Injective (fun k : K ↦ (⟨⟦BLTerm.var k⟧, ⟨k, rfl⟩⟩ : SQ)) :=
    fun a b hab ↦ EquivLike.injective φ (Subtype.ext (congrArg eval (congrArg Subtype.val hab)))
  have hsurj : Function.Surjective (fun k : K ↦ (⟨⟦BLTerm.var k⟧, ⟨k, rfl⟩⟩ : SQ)) := by
    rintro ⟨_, k, rfl⟩; exact ⟨k, rfl⟩
  let eQ : @BasicHoop.Equiv K SQ _ (@BLAlgebra.ZeroFreeSubreduct.instBasicHoop Q instBL SQ) :=
    { toEquiv := _root_.Equiv.ofBijective _ ⟨hinj, hsurj⟩
      map_one' := Subtype.ext rfl
      map_mul' a b := Subtype.ext (heval_inj (by
        change eval (⟦BLTerm.var (a * b)⟧ : Q) =
          eval (@Mul.mul Q instBL.toMul ⟦BLTerm.var a⟧ ⟦BLTerm.var b⟧)
        rw [heval_mul]; exact hfmul a b))
      map_resid' a b := Subtype.ext (heval_inj (by
        change eval (⟦BLTerm.var (a ↠ b)⟧ : Q) =
          eval (@BLAlgebra.resid Q instBL ⟦BLTerm.var a⟧ ⟦BLTerm.var b⟧)
        rw [heval_res]; exact hfres a b)) }
  exact ⟨Q, instBL, hQ, SQ, ⟨eQ⟩⟩

end ProductHoopDef
end BasicHoop
end BasicHoopSubvarieties

section VarietyTransferAndClosure
open BasicHoop

namespace BasicHoop.Equiv
variable {H K : Type*} [BasicHoop H] [BasicHoop K]

private lemma isCancellativeHoop_mp {A B : Type*} [BasicHoop A] [BasicHoop B]
    (f : BasicHoop.Equiv A B) (h : IsCancellativeHoop A) : IsCancellativeHoop B := fun a b ↦ by
  simpa only [f.map_resid, f.map_mul, f.apply_symm_apply] using congrArg f (h (f.symm a) (f.symm b))

/-- Isomorphism invariance of `BasicHoop.IsCancellativeHoop`. -/
theorem isCancellativeHoop_iff (e : BasicHoop.Equiv H K) :
    IsCancellativeHoop H ↔ IsCancellativeHoop K :=
  ⟨isCancellativeHoop_mp e, isCancellativeHoop_mp e.symm⟩

private lemma isWajsbergHoop_mp {A B : Type*} [BasicHoop A] [BasicHoop B]
    (f : BasicHoop.Equiv A B) (h : IsWajsbergHoop A) : IsWajsbergHoop B := fun a b ↦ by
  simpa only [f.map_resid, f.apply_symm_apply] using congrArg f (h (f.symm a) (f.symm b))

/-- Isomorphism invariance of `BasicHoop.IsWajsbergHoop`. -/
theorem isWajsbergHoop_iff (e : BasicHoop.Equiv H K) : IsWajsbergHoop H ↔ IsWajsbergHoop K :=
  ⟨isWajsbergHoop_mp e, isWajsbergHoop_mp e.symm⟩

private lemma isGodelHoop_mp {A B : Type*} [BasicHoop A] [BasicHoop B]
    (f : BasicHoop.Equiv A B) (h : IsGodelHoop A) : IsGodelHoop B := fun a ↦ by
  simpa only [f.map_mul, f.apply_symm_apply] using congrArg f (h (f.symm a))

/-- Isomorphism invariance of `BasicHoop.IsGodelHoop`. -/
theorem isGodelHoop_iff (e : BasicHoop.Equiv H K) : IsGodelHoop H ↔ IsGodelHoop K :=
  ⟨isGodelHoop_mp e, isGodelHoop_mp e.symm⟩

/-- Isomorphism invariance of `BasicHoop.IsGenBooleanAlgebra`. -/
theorem isGenBooleanAlgebra_iff (e : BasicHoop.Equiv H K) :
    IsGenBooleanAlgebra H ↔ IsGenBooleanAlgebra K :=
  and_congr e.isWajsbergHoop_iff e.isGodelHoop_iff

/-- Isomorphism invariance of `BasicHoop.IsProductHoop`. -/
theorem isProductHoop_iff {H' : Type*} {K' : Type*} [BasicHoop H'] [BasicHoop K']
    (e : BasicHoop.Equiv H' K') : IsProductHoop H' ↔ IsProductHoop K' :=
  ⟨BasicHoop.isProductHoop_of_hoopEquiv e.symm, BasicHoop.isProductHoop_of_hoopEquiv e⟩

end BasicHoop.Equiv

namespace Subhoop
variable {H : Type*} [BasicHoop H]

/-- Every subhoop of a cancellative basic hoop is cancellative. -/
theorem isCancellativeHoop (S : Subhoop H) (h : IsCancellativeHoop H) :
    IsCancellativeHoop S := fun a b ↦ Subtype.ext (h a.1 b.1)

/-- Every subhoop of a Wajsberg hoop is a Wajsberg hoop. -/
theorem isWajsbergHoop (S : Subhoop H) (h : IsWajsbergHoop H) :
    IsWajsbergHoop S := fun a b ↦ Subtype.ext (h a.1 b.1)

/-- Every subhoop of a Gödel hoop is a Gödel hoop. -/
theorem isGodelHoop (S : Subhoop H) (h : IsGodelHoop H) :
    IsGodelHoop S := fun a ↦ Subtype.ext (h a.1)

/-- Every subhoop of a generalized Boolean algebra is a generalized Boolean algebra. -/
theorem isGenBooleanAlgebra (S : Subhoop H) (h : IsGenBooleanAlgebra H) :
    IsGenBooleanAlgebra S := ⟨S.isWajsbergHoop h.1, S.isGodelHoop h.2⟩

/-- Every subhoop of a product hoop is a product hoop. -/
theorem isProductHoop {H' : Type*} [BasicHoop H'] (S : Subhoop H') (h : IsProductHoop H') :
    IsProductHoop S := by
  rcases h with ⟨P, _, hP, T, ⟨e⟩⟩
  let ST : BLAlgebra.ZeroFreeSubreduct P :=
    { carrier := {p : P | ∃ x ∈ S, (e x : P) = p}
      one_mem' := ⟨1, S.one_mem, by rw [e.map_one, T.coe_one]⟩
      mul_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, S.mul_mem hx hy, by rw [e.map_mul, T.coe_mul]⟩
      resid_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x ↠ y, S.resid_mem hx hy, by rw [e.map_resid, T.coe_resid]⟩ }
  have hinj : Function.Injective (fun x : S ↦ (⟨(e x.1 : P), x.1, x.2, rfl⟩ : ST)) := by
    intro a b hab
    have hval : (e a.1 : P) = (e b.1 : P) := congrArg (fun z : ST ↦ (z : P)) hab
    exact Subtype.ext (EquivLike.injective e (Subtype.ext hval))
  have hsurj : Function.Surjective (fun x : S ↦ (⟨(e x.1 : P), x.1, x.2, rfl⟩ : ST)) := by
    rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  let eS : BasicHoop.Equiv S ST :=
    { toEquiv := _root_.Equiv.ofBijective _ ⟨hinj, hsurj⟩
      map_one' := Subtype.ext (by
        change (e (1 : S).1 : P) = (1 : ST).1; rw [S.coe_one, e.map_one, T.coe_one, ST.coe_one])
      map_mul' a b := Subtype.ext (by
        change (e (a.1 * b.1) : P) = (e a.1 : P) * (e b.1 : P); rw [e.map_mul, T.coe_mul])
      map_resid' a b := Subtype.ext (by
        change (e (a.1 ↠ b.1) : P) = BLAlgebra.resid (e a.1 : P) (e b.1 : P)
        rw [e.map_resid, T.coe_resid]) }
  exact ⟨P, inferInstance, hP, ST, ⟨eS⟩⟩

end Subhoop

namespace Prod
variable {H K : Type*} [BasicHoop H] [BasicHoop K]

/-- Binary products of cancellative basic hoops are cancellative. -/
theorem isCancellativeHoop (hH : IsCancellativeHoop H) (hK : IsCancellativeHoop K) :
    IsCancellativeHoop (H × K) := fun a b ↦ _root_.Prod.ext (hH a.1 b.1) (hK a.2 b.2)

/-- Binary products of Wajsberg hoops are Wajsberg hoops. -/
theorem isWajsbergHoop (hH : IsWajsbergHoop H) (hK : IsWajsbergHoop K) :
    IsWajsbergHoop (H × K) := fun a b ↦ _root_.Prod.ext (hH a.1 b.1) (hK a.2 b.2)

/-- Binary products of Gödel hoops are Gödel hoops. -/
theorem isGodelHoop (hH : IsGodelHoop H) (hK : IsGodelHoop K) :
    IsGodelHoop (H × K) := fun a ↦ _root_.Prod.ext (hH a.1) (hK a.2)

/-- Binary products of generalized Boolean algebras are generalized Boolean algebras. -/
theorem isGenBooleanAlgebra (hH : IsGenBooleanAlgebra H) (hK : IsGenBooleanAlgebra K) :
    IsGenBooleanAlgebra (H × K) := ⟨Prod.isWajsbergHoop hH.1 hK.1, Prod.isGodelHoop hH.2 hK.2⟩

/-- Binary products of product hoops are product hoops. -/
theorem isProductHoop {H' : Type*} {K' : Type*} [BasicHoop H'] [BasicHoop K']
    (hH : IsProductHoop H') (hK : IsProductHoop K') : IsProductHoop (H' × K') := by
  rcases hH with ⟨P₁, _, hP₁, S₁, ⟨e₁⟩⟩
  rcases hK with ⟨P₂, _, hP₂, S₂, ⟨e₂⟩⟩
  let S : BLAlgebra.ZeroFreeSubreduct (P₁ × P₂) :=
    { carrier := {p : P₁ × P₂ | p.1 ∈ S₁ ∧ p.2 ∈ S₂}
      one_mem' := ⟨S₁.one_mem, S₂.one_mem⟩
      mul_mem' ha hb := ⟨S₁.mul_mem ha.1 hb.1, S₂.mul_mem ha.2 hb.2⟩
      resid_mem' ha hb := ⟨S₁.resid_mem ha.1 hb.1, S₂.resid_mem ha.2 hb.2⟩ }
  let e : BasicHoop.Equiv (H' × K') S :=
    { toFun p := ⟨((e₁ p.1 : P₁), (e₂ p.2 : P₂)), (e₁ p.1).2, (e₂ p.2).2⟩
      invFun q := (e₁.symm ⟨q.1.1, q.2.1⟩, e₂.symm ⟨q.1.2, q.2.2⟩)
      left_inv p := _root_.Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
      right_inv q := Subtype.ext (_root_.Prod.ext (congrArg Subtype.val (e₁.apply_symm_apply _))
        (congrArg Subtype.val (e₂.apply_symm_apply _)))
      map_one' := Subtype.ext (_root_.Prod.ext
        (by change (e₁ 1 : P₁) = 1; rw [e₁.map_one, S₁.coe_one])
        (by change (e₂ 1 : P₂) = 1; rw [e₂.map_one, S₂.coe_one]))
      map_mul' a b := Subtype.ext (_root_.Prod.ext
        (by change (e₁ (a.1 * b.1) : P₁) = (e₁ a.1 : P₁) * (e₁ b.1 : P₁)
            rw [e₁.map_mul, S₁.coe_mul])
        (by change (e₂ (a.2 * b.2) : P₂) = (e₂ a.2 : P₂) * (e₂ b.2 : P₂)
            rw [e₂.map_mul, S₂.coe_mul]))
      map_resid' a b := Subtype.ext (_root_.Prod.ext
        (by change (e₁ (a.1 ↠ b.1) : P₁) = BLAlgebra.resid (e₁ a.1 : P₁) (e₁ b.1 : P₁)
            rw [e₁.map_resid, S₁.coe_resid])
        (by change (e₂ (a.2 ↠ b.2) : P₂) = BLAlgebra.resid (e₂ a.2 : P₂) (e₂ b.2 : P₂)
            rw [e₂.map_resid, S₂.coe_resid])) }
  exact ⟨P₁ × P₂, inferInstance, BLAlgebra.isProductAlgebra_prod hP₁ hP₂, S, ⟨e⟩⟩

end Prod

namespace Pi
variable {ι : Type*} {H : ι → Type*} [∀ i, BasicHoop (H i)]

/-- Indexed products of cancellative basic hoops are cancellative. -/
theorem isCancellativeHoop (hH : ∀ i, IsCancellativeHoop (H i)) :
    IsCancellativeHoop (∀ i, H i) := fun a b ↦ funext fun i ↦ hH i (a i) (b i)

/-- Indexed products of Wajsberg hoops are Wajsberg hoops. -/
theorem isWajsbergHoop (hH : ∀ i, IsWajsbergHoop (H i)) :
    IsWajsbergHoop (∀ i, H i) := fun a b ↦ funext fun i ↦ hH i (a i) (b i)

/-- Indexed products of Gödel hoops are Gödel hoops. -/
theorem isGodelHoop (hH : ∀ i, IsGodelHoop (H i)) :
    IsGodelHoop (∀ i, H i) := fun a ↦ funext fun i ↦ hH i (a i)

/-- Indexed products of generalized Boolean algebras are generalized Boolean algebras. -/
theorem isGenBooleanAlgebra (hH : ∀ i, IsGenBooleanAlgebra (H i)) :
    IsGenBooleanAlgebra (∀ i, H i) :=
  ⟨Pi.isWajsbergHoop (fun i ↦ (hH i).1), Pi.isGodelHoop (fun i ↦ (hH i).2)⟩

/-- Indexed products of product hoops are product hoops. -/
theorem isProductHoop {ι' : Type*} {H' : ι' → Type*} [∀ i, BasicHoop (H' i)]
    (hH : ∀ i, IsProductHoop (H' i)) : IsProductHoop (∀ i, H' i) := by
  choose P instBL hP S e using hH
  let _ := instBL
  let Sprod : BLAlgebra.ZeroFreeSubreduct (∀ i, P i) :=
    { carrier := {f : ∀ i, P i | ∀ i, f i ∈ S i}
      one_mem' i := (S i).one_mem
      mul_mem' ha hb i := (S i).mul_mem (ha i) (hb i)
      resid_mem' ha hb i := (S i).resid_mem (ha i) (hb i) }
  let eprod : BasicHoop.Equiv (∀ i, H' i) Sprod :=
    { toFun f := ⟨fun i ↦ ((e i).some (f i) : P i), fun i ↦ ((e i).some (f i)).2⟩
      invFun g i := (e i).some.symm ⟨g.1 i, g.2 i⟩
      left_inv f := funext fun i ↦ (e i).some.symm_apply_apply (f i)
      right_inv g := Subtype.ext (funext fun i ↦ congrArg Subtype.val
        ((e i).some.apply_symm_apply ⟨g.1 i, g.2 i⟩))
      map_one' := Subtype.ext (funext fun i ↦ by
        change ((e i).some 1 : P i) = 1; rw [(e i).some.map_one, (S i).coe_one])
      map_mul' a b := Subtype.ext (funext fun i ↦ by
        change ((e i).some (a i * b i) : P i) = ((e i).some (a i) : P i) * ((e i).some (b i) : P i)
        rw [(e i).some.map_mul, (S i).coe_mul])
      map_resid' a b := Subtype.ext (funext fun i ↦ by
        change ((e i).some (a i ↠ b i) : P i) =
          BLAlgebra.resid ((e i).some (a i) : P i) ((e i).some (b i) : P i)
        rw [(e i).some.map_resid, (S i).coe_resid]) }
  exact ⟨∀ i, P i, inferInstance, BLAlgebra.isProductAlgebra_pi hP, Sprod, ⟨eprod⟩⟩

end Pi

namespace ULift
universe w u
variable {H : Type u} [BasicHoop H]

/-- Universe lifting preserves `BasicHoop.IsCancellativeHoop`. -/
theorem isCancellativeHoop (hH : IsCancellativeHoop H) :
    IsCancellativeHoop (_root_.ULift.{w, u} H) := fun a b ↦ _root_.ULift.ext (hH a.down b.down)

/-- Universe lifting preserves `BasicHoop.IsWajsbergHoop`. -/
theorem isWajsbergHoop (hH : IsWajsbergHoop H) :
    IsWajsbergHoop (_root_.ULift.{w, u} H) := fun a b ↦ _root_.ULift.ext (hH a.down b.down)

/-- Universe lifting preserves `BasicHoop.IsGodelHoop`. -/
theorem isGodelHoop (hH : IsGodelHoop H) :
    IsGodelHoop (_root_.ULift.{w, u} H) := fun a ↦ _root_.ULift.ext (hH a.down)

/-- Universe lifting preserves `BasicHoop.IsGenBooleanAlgebra`. -/
theorem isGenBooleanAlgebra (hH : IsGenBooleanAlgebra H) :
    IsGenBooleanAlgebra (_root_.ULift.{w, u} H) :=
  ⟨ULift.isWajsbergHoop hH.1, ULift.isGodelHoop hH.2⟩

/-- Universe lifting preserves `BasicHoop.IsProductHoop`. -/
theorem isProductHoop (hH : IsProductHoop H) :
    IsProductHoop (_root_.ULift.{w, u} H) := (ULift.hoopEquiv.{w, u} _).isProductHoop_iff.mp hH

end ULift

namespace BasicHoop.Lifting
variable {H : Type*} [BasicHoop H]

/-- The ordinal-sum lifting `Lifting H` is a product BL-algebra iff `H` is cancellative. -/
theorem isProductAlgebra_iff_isCancellativeHoop :
    BLAlgebra.IsProductAlgebra (Lifting H) ↔ IsCancellativeHoop H := by
  constructor
  · intro h a b
    have h1 := h (of a) (of b)
    rw [neg_of, zero_sup, of_mul_of, blResid_of_of, blResid_of_of, ← of_one, of_eq_of_iff] at h1
    exact le_antisymm (resid_eq_one_iff.mp h1) (le_resid_mul' b a)
  · intro h x y
    cases x with
    | zero => rw [zero_eq_zero, BLAlgebra.neg_zero, BLAlgebra.one_eq_top, top_sup_eq]
    | of a =>
      cases y with
      | zero =>
        rw [zero_eq_zero, BLAlgebra.mul_zero, blResid_of_zero, BLAlgebra.resid_self,
          BLAlgebra.one_eq_top, sup_top_eq]
      | of b =>
        rw [of_mul_of, blResid_of_of, blResid_of_of, h a b, resid_self, of_one,
          BLAlgebra.one_eq_top, sup_top_eq]

/-- The ordinal-sum lifting `Lifting H` is a Gödel BL-algebra iff `H` is a Gödel hoop. -/
theorem isGodelAlgebra_iff_isGodelHoop :
    BLAlgebra.IsGodelAlgebra (Lifting H) ↔ IsGodelHoop H := by
  refine ⟨fun h a ↦ of_injective (h (of a)), fun h x ↦ ?_⟩
  cases x with | zero => rfl | of a => exact congrArg of (h a)

end BasicHoop.Lifting

namespace ResiduatedLattice.NonposIntRL
open _root_.ResiduatedLattice (NonposIntRL)

/-- The unbounded non-positive integers `NonposIntRL` form a cancellative basic hoop. -/
theorem isCancellativeHoop : BasicHoop.IsCancellativeHoop NonposIntRL := fun a b ↦ by
  apply Subtype.ext; change ((-a.1 + (a.1 + b.1)) ⊓ 0) = b.1; have hb : b.1 ≤ 0 := b.2; omega

end ResiduatedLattice.NonposIntRL

namespace BLAlgebra

/-- A BL-algebra `L` is an MV-algebra iff `BLAlgebra.toBasicHoop L` is a Wajsberg hoop. -/
theorem isMVAlgebra_iff_isWajsbergHoop {L : Type*} [BLAlgebra L] :
    BLAlgebra.IsMVAlgebra L ↔ @BasicHoop.IsWajsbergHoop L (toBasicHoop L) := by
  rw [BLAlgebra.isMVAlgebra_iff_resid_resid_eq_sup,
    @BasicHoop.isWajsbergHoop_iff_resid_resid_eq_sup L (toBasicHoop L)]
  rfl

/-- Every `0`-free subreduct `S` of a product BL-algebra `L` is a product hoop. -/
theorem ZeroFreeSubreduct.isProductHoop {L : Type*} [BLAlgebra L] (h : IsProductAlgebra L)
    (S : ZeroFreeSubreduct L) : BasicHoop.IsProductHoop S :=
  ⟨L, inferInstance, h, S, ⟨BasicHoop.Equiv.refl S⟩⟩

/-- Every `0`-free subreduct `S` contained in `booleanSkeleton L` is a generalized Boolean
algebra. -/
theorem ZeroFreeSubreduct.isGenBooleanAlgebra_of_booleanSkeleton {L : Type*} [BLAlgebra L]
    {S : ZeroFreeSubreduct L} (hS : (S : Set L) ⊆ booleanSkeleton L) :
    BasicHoop.IsGenBooleanAlgebra S := by
  refine ⟨BasicHoop.isWajsbergHoop_iff_resid_resid_eq_sup.mpr fun a b ↦ Subtype.ext ?_, fun a ↦
    Subtype.ext ?_⟩
  · change BLAlgebra.resid (BLAlgebra.resid a.1 b.1) b.1 = a.1 ⊔ b.1
    have ha := hS a.2
    rw [resid_eq_neg_sup_of_sup_neg_eq_one ha.2 b.1, BLAlgebra.sup_resid,
      BLAlgebra.resid_self, BLAlgebra.one_eq_top, inf_top_eq,
      resid_eq_neg_sup_of_sup_neg_eq_one (neg_mem_booleanSkeleton ha).2 b.1,
      neg_neg_of_sup_neg_eq_one ha.2]
  · change a.1 * a.1 = a.1; exact mul_self_of_sup_neg_eq_one (hS a.2).2

/-- The Boolean skeleton subreduct `booleanSkeletonSubreduct L` of any BL-algebra `L` is a
generalized Boolean algebra. -/
theorem isGenBooleanAlgebra_booleanSkeletonSubreduct (L : Type*) [BLAlgebra L] :
    BasicHoop.IsGenBooleanAlgebra (booleanSkeletonSubreduct L) :=
  ZeroFreeSubreduct.isGenBooleanAlgebra_of_booleanSkeleton fun _ h ↦ h

/-- Every `0`-free subreduct of a `BooleanAlgebra` is a generalized Boolean algebra. -/
theorem ZeroFreeSubreduct.isGenBooleanAlgebra_booleanAlgebra {B : Type*} [BooleanAlgebra B]
    (S : @ZeroFreeSubreduct B (BooleanAlgebra.toBLAlgebra B)) :
    @BasicHoop.IsGenBooleanAlgebra S
      (@ZeroFreeSubreduct.instBasicHoop B (BooleanAlgebra.toBLAlgebra B) S) :=
  @ZeroFreeSubreduct.isGenBooleanAlgebra_of_booleanSkeleton B (BooleanAlgebra.toBLAlgebra B) S
    fun a _ ↦
      (@isComplemented_iff_sup_neg_eq_one B (BooleanAlgebra.toBLAlgebra B) a).mpr <| by
        let _ : BLAlgebra B := BooleanAlgebra.toBLAlgebra B
        have hneg : BLAlgebra.neg a = aᶜ := himp_bot a
        rw [hneg]; exact sup_compl_eq_top

end BLAlgebra

namespace BasicHoop

/-- Every cancellative basic hoop is a product hoop (embedded via `Lifting`). -/
theorem IsCancellativeHoop.isProductHoop {H : Type*} [BasicHoop H] (h : IsCancellativeHoop H) :
    IsProductHoop H :=
  ⟨Lifting H, inferInstance, Lifting.isProductAlgebra_iff_isCancellativeHoop.mpr h,
    Lifting.rangeSubreduct H, ⟨Lifting.equivRangeSubreduct H⟩⟩

end BasicHoop

namespace BLAlgebra.IsProductAlgebra

/-- Every dense subreduct `h.denseSubreduct` of a product BL-algebra is a cancellative hoop. -/
theorem isCancellativeHoop_denseSubreduct {L : Type*} [BLAlgebra L]
    (h : BLAlgebra.IsProductAlgebra L) :
    BasicHoop.IsCancellativeHoop h.denseSubreduct := fun a b ↦
  Subtype.ext (h.resid_mul_eq_of_neg_eq_zero a.2 b.1)

end BLAlgebra.IsProductAlgebra
end VarietyTransferAndClosure

section ProductHoopPartsAndCounterexamples
namespace BasicHoop

section Parts
variable {H : Type*} [BasicHoop H]

/-- The `0`-free Boolean component `boolPart a = (a ↠ (a * a)) ↠ a` of `a` in a basic hoop `H`. -/
@[expose] def boolPart (a : H) : H := (a ↠ (a * a)) ↠ a

lemma boolPart_def (a : H) : boolPart a = (a ↠ (a * a)) ↠ a := rfl

/-- The `0`-free cancellative component `cancPart a = a ↠ (a * a)` of `a` in a basic hoop `H`. -/
@[expose] def cancPart (a : H) : H := a ↠ (a * a)

lemma cancPart_def (a : H) : cancPart a = (a ↠ (a * a)) := rfl

@[simp, grind =] lemma boolPart_one : boolPart (1 : H) = 1 := by
  rw [boolPart_def, mul_one, resid_self, one_resid]

@[simp, grind =] lemma cancPart_one : cancPart (1 : H) = 1 := by
  rw [cancPart_def, mul_one, resid_self]

lemma le_boolPart (a : H) : a ≤ boolPart a := le_resid a _

lemma le_cancPart (a : H) : a ≤ cancPart a := le_resid_mul a a

end Parts
end BasicHoop

namespace BasicHoop.Hom
variable {H K : Type*} [BasicHoop H] [BasicHoop K]

@[simp, grind =] theorem map_boolPart (f : BasicHoop.Hom H K) (a : H) :
    f (BasicHoop.boolPart a) = BasicHoop.boolPart (f a) := by
  rw [BasicHoop.boolPart_def, f.map_resid, f.map_resid, f.map_mul, ← BasicHoop.boolPart_def]

@[simp, grind =] theorem map_cancPart (f : BasicHoop.Hom H K) (a : H) :
    f (BasicHoop.cancPart a) = BasicHoop.cancPart (f a) := by
  rw [BasicHoop.cancPart_def, f.map_resid, f.map_mul, ← BasicHoop.cancPart_def]

end BasicHoop.Hom

namespace BasicHoop.Equiv
variable {H K : Type*} [BasicHoop H] [BasicHoop K]

@[simp, grind =] theorem map_boolPart (e : BasicHoop.Equiv H K) (a : H) :
    e (BasicHoop.boolPart a) = BasicHoop.boolPart (e a) := e.toHom.map_boolPart a

@[simp, grind =] theorem map_cancPart (e : BasicHoop.Equiv H K) (a : H) :
    e (BasicHoop.cancPart a) = BasicHoop.cancPart (e a) := e.toHom.map_cancPart a

end BasicHoop.Equiv

namespace BasicHoop
section ProductHoopCalculus
universe u
variable {H : Type u} [BasicHoop H]

private lemma exists_embedding_productAlgebra (h : IsProductHoop H) :
    ∃ (P : Type u) (_ : BLAlgebra P) (_ : BLAlgebra.IsProductAlgebra P)
      (φ : @BasicHoop.Hom H P _ (BLAlgebra.toBasicHoop P)), Function.Injective φ := by
  rcases h with ⟨P, _, hP, S, ⟨e⟩⟩
  exact ⟨P, inferInstance, hP,
    @BasicHoop.Hom.comp H S P _ _ (BLAlgebra.toBasicHoop P) S.subtype e.toHom,
    S.subtype_injective.comp (EquivLike.injective e)⟩

private lemma map_boolPart_embed {P : Type*} [BLAlgebra P]
    (hP : BLAlgebra.IsProductAlgebra P)
    (φ : @BasicHoop.Hom H P _ (BLAlgebra.toBasicHoop P)) (a : H) :
    φ (boolPart a) = BLAlgebra.neg (BLAlgebra.neg (φ a)) := by
  let _ : BasicHoop P := BLAlgebra.toBasicHoop P
  rw [boolPart_def, φ.map_resid, φ.map_resid, φ.map_mul]
  exact hP.resid_resid_mul_self_eq_neg_neg (φ a)

private lemma map_cancPart_embed {P : Type*} [BLAlgebra P]
    (hP : BLAlgebra.IsProductAlgebra P)
    (φ : @BasicHoop.Hom H P _ (BLAlgebra.toBasicHoop P)) (a : H) :
    φ (cancPart a) = φ a ⊔ BLAlgebra.neg (φ a) := by
  let _ : BasicHoop P := BLAlgebra.toBasicHoop P
  rw [cancPart_def, φ.map_resid, φ.map_mul]
  exact hP.resid_mul_self_eq_sup_neg (φ a)

/-- Multiplicative decomposition `a = boolPart a * cancPart a` in any product hoop. -/
theorem IsProductHoop.eq_boolPart_mul_cancPart (h : IsProductHoop H) (a : H) :
    a = boolPart a * cancPart a := by
  rcases exists_embedding_productAlgebra h with ⟨P, _, hP, φ, hinj⟩
  let _ : BasicHoop P := BLAlgebra.toBasicHoop P
  apply hinj
  rw [φ.map_mul, map_boolPart_embed hP φ, map_cancPart_embed hP φ]
  exact hP.eq_neg_neg_mul_sup_neg (φ a)

/-- Meet decomposition `a = boolPart a ⊓ cancPart a` in any product hoop. -/
theorem IsProductHoop.eq_boolPart_inf_cancPart (h : IsProductHoop H) (a : H) :
    a = boolPart a ⊓ cancPart a := by
  rcases exists_embedding_productAlgebra h with ⟨P, _, hP, φ, hinj⟩
  let _ : BasicHoop P := BLAlgebra.toBasicHoop P
  apply hinj
  rw [φ.map_inf, map_boolPart_embed hP φ, map_cancPart_embed hP φ]
  exact hP.eq_neg_neg_inf_sup_neg (φ a)

/-- Idempotence of `boolPart` in any product hoop: `boolPart (boolPart a) = boolPart a`. -/
theorem IsProductHoop.boolPart_boolPart (h : IsProductHoop H) (a : H) :
    boolPart (boolPart a) = boolPart a := by
  rcases exists_embedding_productAlgebra h with ⟨P, _, hP, φ, hinj⟩
  apply hinj
  rw [map_boolPart_embed hP φ, map_boolPart_embed hP φ,
    BLAlgebra.neg_neg_of_sup_neg_eq_one (hP.neg_neg_mem_booleanSkeleton (φ a)).2]

/-- Idempotence of `cancPart` in any product hoop: `cancPart (cancPart a) = cancPart a`. -/
theorem IsProductHoop.cancPart_cancPart (h : IsProductHoop H) (a : H) :
    cancPart (cancPart a) = cancPart a := by
  rcases exists_embedding_productAlgebra h with ⟨P, _, hP, φ, hinj⟩
  apply hinj
  rw [map_cancPart_embed hP φ, map_cancPart_embed hP φ, hP.neg_sup_neg,
    BLAlgebra.zero_eq_bot, sup_bot_eq]

/-- In any product hoop, `boolPart (cancPart a) = 1`. -/
theorem IsProductHoop.boolPart_cancPart (h : IsProductHoop H) (a : H) :
    boolPart (cancPart a) = 1 := by
  rcases exists_embedding_productAlgebra h with ⟨P, _, hP, φ, hinj⟩
  let _ : BasicHoop P := BLAlgebra.toBasicHoop P
  apply hinj
  rw [map_boolPart_embed hP φ, map_cancPart_embed hP φ, hP.neg_sup_neg,
    BLAlgebra.neg_zero, φ.map_one]

/-- In any product hoop, `cancPart (boolPart a) = 1`. -/
theorem IsProductHoop.cancPart_boolPart (h : IsProductHoop H) (a : H) :
    cancPart (boolPart a) = 1 := by
  rcases exists_embedding_productAlgebra h with ⟨P, _, hP, φ, hinj⟩
  let _ : BasicHoop P := BLAlgebra.toBasicHoop P
  apply hinj
  rw [map_cancPart_embed hP φ, map_boolPart_embed hP φ, φ.map_one]
  exact (hP.neg_neg_mem_booleanSkeleton (φ a)).2

/-- In any product hoop, `boolPart` preserves multiplication. -/
theorem IsProductHoop.boolPart_mul (h : IsProductHoop H) (a b : H) :
    boolPart (a * b) = boolPart a * boolPart b := by
  rcases exists_embedding_productAlgebra h with ⟨P, _, hP, φ, hinj⟩
  let _ : BasicHoop P := BLAlgebra.toBasicHoop P
  apply hinj
  rw [map_boolPart_embed hP φ, φ.map_mul, φ.map_mul, map_boolPart_embed hP φ,
    map_boolPart_embed hP φ, hP.neg_neg_mul,
    ← BLAlgebra.mul_eq_inf_of_sup_neg_eq_one (hP.neg_neg_mem_booleanSkeleton (φ a)).2]

/-- In any product hoop, `boolPart` preserves residuation. -/
theorem IsProductHoop.boolPart_resid (h : IsProductHoop H) (a b : H) :
    boolPart (a ↠ b) = (boolPart a ↠ boolPart b) := by
  rcases exists_embedding_productAlgebra h with ⟨P, _, hP, φ, hinj⟩
  let _ : BasicHoop P := BLAlgebra.toBasicHoop P
  apply hinj
  rw [map_boolPart_embed hP φ, φ.map_resid, φ.map_resid, BLAlgebra.resid_toBasicHoop,
    map_boolPart_embed hP φ, map_boolPart_embed hP φ, hP.neg_neg_resid,
    BLAlgebra.resid_toBasicHoop]

/-- In any product hoop, `boolPart 1 = 1`. -/
theorem IsProductHoop.boolPart_one (_ : IsProductHoop H) : boolPart (1 : H) = 1 :=
  BasicHoop.boolPart_one

/-- In any product hoop, `cancPart 1 = 1`. -/
theorem IsProductHoop.cancPart_one (_ : IsProductHoop H) : cancPart (1 : H) = 1 :=
  BasicHoop.cancPart_one

variable (H) in
/-- The subhoop `{boolPart a | a : H}` of Boolean components in a product hoop `H`. -/
@[expose] def boolPartSubhoop (h : IsProductHoop H) : Subhoop H where
  carrier := {boolPart a | a : H}
  one_mem' := ⟨1, BasicHoop.boolPart_one⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, h.boolPart_mul a b⟩
  resid_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a ↠ b, h.boolPart_resid a b⟩

@[grind =] lemma mem_boolPartSubhoop_iff (h : IsProductHoop H) {x : H} :
    x ∈ boolPartSubhoop H h ↔ ∃ a : H, boolPart a = x := Iff.rfl

/-- An element `x` lies in `boolPartSubhoop H h` if and only if `boolPart x = x`. -/
theorem mem_boolPartSubhoop_iff_boolPart_eq (h : IsProductHoop H) {x : H} :
    x ∈ boolPartSubhoop H h ↔ boolPart x = x :=
  ⟨by rintro ⟨a, rfl⟩; exact h.boolPart_boolPart a, fun hx ↦ ⟨x, hx⟩⟩

/-- In any product hoop `H`, `boolPartSubhoop H h` is a generalized Boolean algebra. -/
theorem isGenBooleanAlgebra_boolPartSubhoop (h : IsProductHoop H) :
    IsGenBooleanAlgebra (boolPartSubhoop H h) := by
  rcases exists_embedding_productAlgebra h with ⟨P, _, hP, φ, hinj⟩
  let _ : BasicHoop P := BLAlgebra.toBasicHoop P
  have hmemB : ∀ x : boolPartSubhoop H h, φ x.1 ∈ BLAlgebra.booleanSkeleton P := by
    rintro ⟨_, a, rfl⟩
    rw [map_boolPart_embed hP φ]
    exact hP.neg_neg_mem_booleanSkeleton (φ a)
  refine ⟨isWajsbergHoop_iff_resid_resid_eq_sup.mpr fun a b ↦ Subtype.ext (hinj ?_), fun a ↦
    Subtype.ext (hinj ?_)⟩
  · have ha := hmemB a
    rw [Subhoop.coe_resid, Subhoop.coe_resid, Subhoop.coe_sup, φ.map_resid, φ.map_resid,
      φ.map_sup, BLAlgebra.resid_toBasicHoop, BLAlgebra.resid_toBasicHoop,
      BLAlgebra.resid_eq_neg_sup_of_sup_neg_eq_one ha.2 (φ b.1),
      BLAlgebra.sup_resid, BLAlgebra.resid_self, BLAlgebra.one_eq_top,
      inf_top_eq,
      BLAlgebra.resid_eq_neg_sup_of_sup_neg_eq_one (BLAlgebra.neg_mem_booleanSkeleton ha).2
        (φ b.1),
      BLAlgebra.neg_neg_of_sup_neg_eq_one ha.2]
  · rw [Subhoop.coe_mul, φ.map_mul]; exact BLAlgebra.mul_self_of_sup_neg_eq_one (hmemB a).2

variable (H) in
/-- The subhoop `{cancPart a | a : H}` of cancellative (dense) components in a product hoop `H`. -/
@[expose] def cancPartSubhoop (h : IsProductHoop H) : Subhoop H where
  carrier := {cancPart a | a : H}
  one_mem' := ⟨1, BasicHoop.cancPart_one⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨cancPart a * cancPart b, ?_⟩
    rcases exists_embedding_productAlgebra h with ⟨P, _, hP, φ, hinj⟩
    let _ : BasicHoop P := BLAlgebra.toBasicHoop P
    apply hinj
    rw [map_cancPart_embed hP φ, φ.map_mul, map_cancPart_embed hP φ, map_cancPart_embed hP φ,
      hP.neg_mul, hP.neg_sup_neg, hP.neg_sup_neg, sup_idem, BLAlgebra.zero_eq_bot,
      sup_bot_eq]
  resid_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨cancPart a ↠ cancPart b, ?_⟩
    rcases exists_embedding_productAlgebra h with ⟨P, _, hP, φ, hinj⟩
    let _ : BasicHoop P := BLAlgebra.toBasicHoop P
    apply hinj
    rw [map_cancPart_embed hP φ, φ.map_resid, BLAlgebra.resid_toBasicHoop]
    have hneg_b : BLAlgebra.neg (φ (cancPart b)) = 0 := by
      rw [map_cancPart_embed hP φ, hP.neg_sup_neg]
    have hneg_res :
        BLAlgebra.neg (BLAlgebra.resid (φ (cancPart a)) (φ (cancPart b))) = 0 :=
      BLAlgebra.le_zero_iff.mp
        (hneg_b ▸ BLAlgebra.neg_anti
          (BLAlgebra.le_resid (φ (cancPart b)) (φ (cancPart a))))
    rw [hneg_res, BLAlgebra.zero_eq_bot, sup_bot_eq]

@[grind =] lemma mem_cancPartSubhoop_iff (h : IsProductHoop H) {x : H} :
    x ∈ cancPartSubhoop H h ↔ ∃ a : H, cancPart a = x := Iff.rfl

/-- An element `x` lies in `cancPartSubhoop H h` if and only if `cancPart x = x`. -/
theorem mem_cancPartSubhoop_iff_cancPart_eq (h : IsProductHoop H) {x : H} :
    x ∈ cancPartSubhoop H h ↔ cancPart x = x :=
  ⟨by rintro ⟨a, rfl⟩; exact h.cancPart_cancPart a, fun hx ↦ ⟨x, hx⟩⟩

/-- In any product hoop `H`, `cancPartSubhoop H h` is a cancellative basic hoop. -/
theorem isCancellativeHoop_cancPartSubhoop (h : IsProductHoop H) :
    IsCancellativeHoop (cancPartSubhoop H h) := by
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
  apply Subtype.ext
  rcases exists_embedding_productAlgebra h with ⟨P, _, hP, φ, hinj⟩
  let _ : BasicHoop P := BLAlgebra.toBasicHoop P
  apply hinj
  rw [Subhoop.coe_resid, Subhoop.coe_mul, φ.map_resid, φ.map_mul, BLAlgebra.resid_toBasicHoop,
    map_cancPart_embed hP φ]
  exact hP.resid_mul_eq_of_neg_eq_zero (hP.neg_sup_neg (φ a)) _

end ProductHoopCalculus
end BasicHoop

namespace BasicHoop.Lifting

/-- The 3-element lifting `Lifting (BLAlgebra.fullZeroFreeSubreduct Bool)` is a Gödel BL-algebra. -/
theorem isGodelAlgebra_bool :
    BLAlgebra.IsGodelAlgebra (Lifting (BLAlgebra.fullZeroFreeSubreduct Bool)) :=
  isGodelAlgebra_iff_isGodelHoop.mpr fun a ↦ Subtype.ext (by
    change a.1 * a.1 = a.1; cases a.1 <;> rfl)

/-- The 3-element lifting `Lifting (BLAlgebra.fullZeroFreeSubreduct Bool)` is not a product
BL-algebra. -/
theorem not_isProductAlgebra_bool :
    ¬ BLAlgebra.IsProductAlgebra (Lifting (BLAlgebra.fullZeroFreeSubreduct Bool)) := by
  intro h
  have hcanc := isProductAlgebra_iff_isCancellativeHoop.mp h
  let f : BLAlgebra.fullZeroFreeSubreduct Bool := ⟨false, trivial⟩
  have h1 := congrArg Subtype.val (hcanc f f)
  change (!false || (false && false)) = false at h1
  cases h1

/-- The 3-element lifting `Lifting (BLAlgebra.fullZeroFreeSubreduct Bool)` is not an MV-algebra. -/
theorem not_isMVAlgebra_bool :
    ¬ BLAlgebra.IsMVAlgebra (Lifting (BLAlgebra.fullZeroFreeSubreduct Bool)) := by
  intro h
  let f : BLAlgebra.fullZeroFreeSubreduct Bool := ⟨false, trivial⟩
  have h1 := h (of f)
  rw [neg_of, BLAlgebra.neg_zero, ← of_one, of_eq_of_iff] at h1
  have h2 := congrArg Subtype.val h1
  cases h2

end BasicHoop.Lifting
end ProductHoopPartsAndCounterexamples

end PaperLib
