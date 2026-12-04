module

public import PaperLib.Order.Domain.ConeProduct
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.Data.Set.Countable
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Equalizers, Completeness, and Coproducts of Positive Cones

This module constructs equalizers and coproducts in the category of $\omega$-complete positive cones
`Order.PositiveConeCat` (in the sense of Selinger and Ehrhard--Pagani--Tasson):

1. **Equalizers and completeness**: For any parallel pair `f g : ConeHom P Q`, the subcone
   `Order.ConeEqualizer f g` of elements `x : P` with `f x = g x` inherits a positive cone
   structure, its inclusion `Order.ConeEqualizer.incl` reflects the partial order, and
   `Order.PositiveConeCat.equalizerFork` is a limiting fork. Together with `Order.ConePi` products,
   this yields `CategoryTheory.Limits.HasEqualizers` and `CategoryTheory.Limits.HasLimits` on
   `Order.PositiveConeCat`.
2. **Coproducts**: For any family of positive cones `P : I → Type u`, `Order.ConeSum P` consists of
   families `x : ∀ i, P i` with summable coordinate norms `∑' i, coneNorm (x i) < ∞`. Every
   element of `Order.ConeSum P` has countable support, enabling canonical summation
   `Order.coneSumEval` of families of cone-linear maps with uniformly bounded operator norms and
   exhibiting `Order.ConeSum` as the categorical coproduct in `Order.PositiveConeCat`
   (`CategoryTheory.Limits.HasCoproducts`).
3. **Hom-coproduct-product isomorphism**: Explicit mutually inverse cone morphisms
   `Order.coneLinearMapSumToPi` and `Order.coneLinearMapPiToSum` establishing
   `ConeLinearMap (ConeSum P) Q ≅ ConePi (fun i ↦ ConeLinearMap (P i) Q)` and the dual-cone
   isomorphism `Order.coneDualSumIsoPi`.
4. **Non-vacuity witnesses**: Explicit nonzero norm-positive witnesses in `Order.ConeEqualizer` and
   `Order.ConeSum Bool (fun _ ↦ unitCone.{u})`.

All declarations are universe-polymorphic and proved under standard Lean axioms.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped NNReal Topology

namespace Order

open PositiveCone

universe u v w

/-! ### 1. $\omega$-Continuity of the Cone Norm and Finite Sum Helpers -/

/-- The cone norm `coneNorm : P → ℝ≥0` on any positive cone is $\omega$-continuous. -/
theorem isOmegaContinuous_coneNorm (P : Type u) [PositiveCone P] :
    IsOmegaContinuous (coneNorm : P → ℝ≥0) := by
  rw [isOmegaContinuous_cone_iff]
  refine ⟨fun _ _ hxy ↦ coneNorm_mono hxy, fun u hu hbdd s hs ↦
    ⟨by rintro _ ⟨n, rfl⟩; exact coneNorm_mono (hs.1 ⟨n, rfl⟩), fun c hc ↦ ?_⟩⟩
  rw [← coneSup_eq_of_isLUB hu hbdd hs]
  exact coneNorm_coneSup_le hu hbdd c fun n ↦ hc ⟨n, rfl⟩

/-- Finite sums in a positive cone satisfy the triangle inequality for `coneNorm`. -/
theorem coneNorm_sum_le {ι : Type*} {Q : Type v} [PositiveCone Q] (s : Finset ι) (g : ι → Q) :
    coneNorm (∑ i ∈ s, g i) ≤ ∑ i ∈ s, coneNorm (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coneNorm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem isLUB_range_prod_iff {α : Type*} {β : Type*} [Preorder α] [Preorder β]
    {u : ℕ → α × β} {p : α × β} :
    IsLUB (Set.range u) p ↔
      IsLUB (Set.range fun n ↦ (u n).1) p.1 ∧ IsLUB (Set.range fun n ↦ (u n).2) p.2 := by
  rw [isLUB_prod, ← Set.range_comp, ← Set.range_comp]; rfl

private theorem coneLinearMap_map_sum {ι : Type*} {R : Type u} {Q : Type v}
    [PositiveCone R] [PositiveCone Q] (g : ConeLinearMap R Q) (s : Finset ι) (u : ι → R) :
    g (∑ i ∈ s, u i) = ∑ i ∈ s, g (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, g.map_add, ih]

private theorem precone_sum_le_sum {ι : Type*} {Q : Type v} [Precone Q] {s : Finset ι}
    {f g : ι → Q} (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact Precone.add_le_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem precone_sum_le_sum_of_subset {ι : Type*} {Q : Type v} [Precone Q] (f : ι → Q)
    {s t : Finset ι} (h : s ⊆ t) : ∑ i ∈ s, f i ≤ ∑ i ∈ t, f i := by
  classical
  rw [← Finset.sum_sdiff h, add_comm]
  exact Precone.le_add_right _ _

private theorem isLUB_finset_sum_of_isLUB {ι : Type*} {Q : Type v} [PositiveCone Q]
    (s : Finset ι) (u : ι → ℕ → Q) (l : ι → Q) (hu : ∀ i ∈ s, Monotone (u i))
    (hl : ∀ i ∈ s, IsLUB (Set.range (u i)) (l i)) :
    IsLUB (Set.range fun n ↦ ∑ i ∈ s, u i n) (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Set.range_const]; exact isLUB_singleton
  | @insert i s hi ih =>
    have hm : ∀ j ∈ s, Monotone (u j) := fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)
    have hadd := isOmegaContinuous_iff_isLUB.mp (isOmegaContinuous_add_prod Q)
      (u := fun n ↦ (u i n, ∑ j ∈ s, u j n)) (x := (l i, ∑ j ∈ s, l j))
      (fun _ _ hmn ↦ ⟨hu i (Finset.mem_insert_self i s) hmn,
        precone_sum_le_sum fun j hj ↦ hm j hj hmn⟩)
      (isLUB_range_prod_iff.mpr ⟨hl i (Finset.mem_insert_self i s),
        ih hm fun j hj ↦ hl j (Finset.mem_insert_of_mem hj)⟩)
    simpa only [Function.comp_def, Finset.sum_insert hi] using hadd

/-! ### 2. Equalizers and Completeness of `PositiveConeCat` -/

/-- The equalizer subcone `{ x : P // f x = g x }` of a parallel pair `f g : ConeHom P Q`. -/
structure ConeEqualizer {P : Type u} {Q : Type v} [PositiveCone P] [PositiveCone Q]
    (f g : ConeHom P Q) : Type u where
  /-- The underlying element of `P`. -/
  val : P
  /-- Equalization condition `f val = g val`. -/
  eq' : f val = g val

namespace ConeEqualizer

section Algebraic
variable {P : Type u} {Q : Type v} [PositiveCone P] [PositiveCone Q] {f g : ConeHom P Q}

/-- Extensionality for `Order.ConeEqualizer`. -/
@[ext] theorem ext {x y : ConeEqualizer f g} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- `AddCommMonoid` instance on `Order.ConeEqualizer f g`. -/
instance instAddCommMonoid : AddCommMonoid (ConeEqualizer f g) where
  zero := ⟨0, by simp⟩
  add x y := ⟨x.val + y.val, by simp only [ConeHom.map_add, x.eq', y.eq']⟩
  add_assoc x y z := ext (add_assoc x.val y.val z.val)
  zero_add x := ext (zero_add x.val)
  add_zero x := ext (add_zero x.val)
  nsmul n x := ⟨n • x.val, by
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0, ConeHom.map_smul, ConeHom.map_smul, x.eq']⟩
  nsmul_zero x := ext (zero_nsmul x.val)
  nsmul_succ n x := ext (succ_nsmul x.val n)
  add_comm x y := ext (add_comm x.val y.val)

/-- Underlying value of `0` in `Order.ConeEqualizer f g`. -/
@[simp] theorem zero_val : (0 : ConeEqualizer f g).val = 0 := by rfl

/-- Underlying value of a sum in `Order.ConeEqualizer f g`. -/
@[simp] theorem add_val (x y : ConeEqualizer f g) : (x + y).val = x.val + y.val := by rfl

/-- Underlying value of an `ℕ`-multiple in `Order.ConeEqualizer f g`. -/
@[simp] theorem nsmul_val (n : ℕ) (x : ConeEqualizer f g) : (n • x).val = n • x.val := by rfl

/-- `ℝ≥0`-semimodule instance on `Order.ConeEqualizer f g`. -/
instance instModule : Module ℝ≥0 (ConeEqualizer f g) where
  smul a x := ⟨a • x.val, by simp only [ConeHom.map_smul, x.eq']⟩
  one_smul x := ext (one_smul ℝ≥0 x.val)
  mul_smul a b x := ext (mul_smul a b x.val)
  smul_zero a := ext (smul_zero a)
  smul_add a x y := ext (smul_add a x.val y.val)
  add_smul a b x := ext (add_smul a b x.val)
  zero_smul x := ext (zero_smul ℝ≥0 x.val)

/-- Underlying value of an `ℝ≥0`-scalar multiple in `Order.ConeEqualizer f g`. -/
@[simp] theorem smul_val (a : ℝ≥0) (x : ConeEqualizer f g) :
    (a • x).val = a • x.val := by rfl

/-- Induced partial order on `Order.ConeEqualizer f g`. -/
instance instPartialOrder : PartialOrder (ConeEqualizer f g) where
  le x y := x.val ≤ y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁ h₂)

/-- Order characterization on `Order.ConeEqualizer f g`. -/
@[simp] theorem le_iff (x y : ConeEqualizer f g) : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

/-- `Precone` instance on `Order.ConeEqualizer f g`. -/
instance instPrecone : Precone (ConeEqualizer f g) where
  add_left_cancel' _ _ _ h := ext (Precone.add_left_cancel (congrArg val h))
  eq_zero_of_add_eq_zero _ _ h := ext (Precone.eq_zero_of_add_eq_zero _ _ (congrArg val h))
  le_iff_exists_add x y := by
    refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ (Precone.le_iff_exists_add x.val y.val).mpr ⟨c.val,
      congrArg val hc⟩⟩
    have hd_eq : f (Precone.coneSub y.val x.val h) = g (Precone.coneSub y.val x.val h) := by
      apply Precone.add_left_cancel (a := f x.val)
      calc f x.val + f (Precone.coneSub y.val x.val h)
          = f (x.val + Precone.coneSub y.val x.val h) := (f.map_add _ _).symm
        _ = f y.val := by rw [Precone.add_coneSub_cancel]
        _ = g y.val := y.eq'
        _ = g (x.val + Precone.coneSub y.val x.val h) := by rw [Precone.add_coneSub_cancel]
        _ = g x.val + g (Precone.coneSub y.val x.val h) := g.map_add _ _
        _ = f x.val + g (Precone.coneSub y.val x.val h) := by rw [x.eq']
    exact ⟨⟨Precone.coneSub y.val x.val h, hd_eq⟩,
      ext (Precone.add_coneSub_cancel y.val x.val h).symm⟩

/-- `PositiveCone` instance on `Order.ConeEqualizer f g` with norm inherited from `P`. -/
instance instPositiveCone : PositiveCone (ConeEqualizer f g) where
  toPrecone := instPrecone
  coneNorm x := coneNorm x.val
  coneNorm_smul a x := coneNorm_smul a x.val
  eq_zero_of_coneNorm_eq_zero x h := ext (eq_zero_of_coneNorm_eq_zero x.val h)
  coneNorm_add_le x y := coneNorm_add_le x.val y.val
  coneNorm_le_add x y := coneNorm_le_add x.val y.val
  exists_isLUB_of_monotone_unitBall u hu h1 := by
    have hu_val : Monotone (fun n ↦ (u n).val) := fun _ _ hmn ↦ hu hmn
    rcases exists_isLUB_of_monotone_unitBall (fun n ↦ (u n).val) hu_val h1 with ⟨s, hs, hs1⟩
    have hbdd : IsConeBounded (Set.range fun n ↦ (u n).val) :=
      isConeBounded_iff.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact h1 n⟩
    have hfs := (isOmegaContinuous_cone_iff.mp f.omegaContinuous).2 _ hu_val hbdd s hs
    have hgs := (isOmegaContinuous_cone_iff.mp g.omegaContinuous).2 _ hu_val hbdd s hs
    have hcomp : g ∘ (fun n ↦ (u n).val) = f ∘ (fun n ↦ (u n).val) :=
      funext fun n ↦ ((u n).eq').symm
    rw [hcomp] at hgs
    exact ⟨⟨s, hfs.unique hgs⟩,
      ⟨by rintro _ ⟨n, rfl⟩; exact hs.1 ⟨n, rfl⟩,
       fun y hy ↦ hs.2 (by rintro _ ⟨n, rfl⟩; exact hy ⟨n, rfl⟩)⟩, hs1⟩

/-- The cone norm on `Order.ConeEqualizer f g` is inherited from `P`. -/
@[simp] theorem coneNorm_eq (x : ConeEqualizer f g) : coneNorm x = coneNorm x.val := by rfl

/-- If `x.val` is the least upper bound of `val '' S` in `P`, then `x` is the least upper bound
of `S` in `Order.ConeEqualizer f g`. -/
theorem isLUB_of_isLUB_val {S : Set (ConeEqualizer f g)} {x : ConeEqualizer f g}
    (hx : IsLUB (val '' S) x.val) : IsLUB S x :=
  ⟨fun _ hy ↦ hx.1 ⟨_, hy, rfl⟩, fun _ hw ↦ hx.2 (by rintro _ ⟨y, hy, rfl⟩; exact hw hy)⟩

/-- Least upper bounds of monotone sequences in `Order.ConeEqualizer f g` coincide with least
upper bounds of their underlying sequences in `P`. -/
theorem isLUB_iff {u : ℕ → ConeEqualizer f g} (hu : Monotone u) {x : ConeEqualizer f g} :
    IsLUB (Set.range u) x ↔ IsLUB (Set.range fun n ↦ (u n).val) x.val := by
  have him : val '' Set.range u = Set.range (fun n ↦ (u n).val) := by ext y; simp
  refine ⟨fun hx ↦ ?_, fun hx ↦ isLUB_of_isLUB_val (by rw [him]; exact hx)⟩
  have h1 : IsConeBounded (Set.range fun n ↦ (u n).val) := IsOrderBounded.isConeBounded
    (isOrderBounded_iff.mpr ⟨x.val, by rintro _ ⟨n, rfl⟩; exact hx.1 ⟨n, rfl⟩⟩)
  let s : P := coneSup (fun n ↦ (u n).val) (fun _ _ h ↦ hu h) h1
  have hs := isLUB_coneSup (fun n ↦ (u n).val) (fun _ _ h ↦ hu h) h1
  have hfs := (isOmegaContinuous_cone_iff.mp f.omegaContinuous).2 _ (fun _ _ h ↦ hu h) h1 s hs
  have hgs := (isOmegaContinuous_cone_iff.mp g.omegaContinuous).2 _ (fun _ _ h ↦ hu h) h1 s hs
  have hcomp : g ∘ (fun n ↦ (u n).val) = f ∘ (fun n ↦ (u n).val) := funext fun n ↦ ((u n).eq').symm
  rw [hcomp] at hgs
  have hx_eq : x = ⟨s, hfs.unique hgs⟩ := hx.unique (isLUB_of_isLUB_val (by rw [him]; exact hs))
  rwa [hx_eq]

/-- The canonical inclusion morphism `Order.ConeEqualizer f g → P`. -/
@[expose] def incl : ConeHom (ConeEqualizer f g) P where
  toFun := val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  omegaContinuous' := isOmegaContinuous_cone_iff.mpr
    ⟨fun _ _ h ↦ h, fun _ hu _ _ hx ↦ by simpa [Function.comp_def] using (isLUB_iff hu).mp hx⟩
  coneNorm_le' _ := le_rfl

/-- Evaluation of `Order.ConeEqualizer.incl`. -/
@[simp] theorem incl_apply (x : ConeEqualizer f g) : incl x = x.val := rfl

/-- Injectivity of `Order.ConeEqualizer.incl`. -/
theorem incl_injective : Function.Injective (incl : ConeEqualizer f g → P) := fun _ _ h ↦ ext h

/-- `Order.ConeEqualizer.incl` reflects the partial order. -/
theorem incl_reflects_le {x y : ConeEqualizer f g} (h : incl x ≤ incl y) : x ≤ y := h

/-- `Order.ConeEqualizer.incl` is an order embedding: `incl x ≤ incl y ↔ x ≤ y`. -/
@[simp] theorem incl_le_iff {x y : ConeEqualizer f g} : incl x ≤ incl y ↔ x ≤ y := Iff.rfl

/-- Universal lift morphism `R → Order.ConeEqualizer f g` induced by `h : ConeHom R P` with
`f.comp h = g.comp h`. -/
@[expose] def lift {R : Type w} [PositiveCone R] (h : ConeHom R P) (hh : f.comp h = g.comp h) :
    ConeHom R (ConeEqualizer f g) where
  toFun z := ⟨h z, DFunLike.congr_fun hh z⟩
  map_add' x y := ext (h.map_add x y)
  map_smul' a x := ext (h.map_smul a x)
  omegaContinuous' := by
    rw [isOmegaContinuous_cone_iff]
    refine ⟨fun _ _ hxy ↦ h.monotone hxy, fun u hu hbdd s hs ↦ ?_⟩
    rw [Function.comp_def, isLUB_iff (fun _ _ hmn ↦ h.monotone (hu hmn))]
    simpa [Function.comp_def] using
      (isOmegaContinuous_cone_iff.mp h.omegaContinuous).2 u hu hbdd s hs
  coneNorm_le' z := h.coneNorm_le z

/-- Evaluation of `Order.ConeEqualizer.lift`. -/
@[simp] theorem lift_apply {R : Type w} [PositiveCone R] (h : ConeHom R P)
    (hh : f.comp h = g.comp h) (z : R) : (lift h hh z).val = h z := rfl

/-- Composing `Order.ConeEqualizer.incl` with `Order.ConeEqualizer.lift h hh` recovers `h`. -/
@[simp] theorem incl_comp_lift {R : Type w} [PositiveCone R] (h : ConeHom R P)
    (hh : f.comp h = g.comp h) : incl.comp (lift h hh) = h := ConeHom.ext fun _ ↦ rfl

/-- Uniqueness of morphisms factoring through `Order.ConeEqualizer.incl`. -/
theorem eq_lift_of_incl_comp_eq {R : Type w} [PositiveCone R] (h : ConeHom R P)
    (hh : f.comp h = g.comp h) {k : ConeHom R (ConeEqualizer f g)} (hk : incl.comp k = h) :
    k = lift h hh := ConeHom.ext fun z ↦ ext (DFunLike.congr_fun hk z)

end Algebraic

end ConeEqualizer

namespace PositiveConeCat

/-- The canonical equalizer fork of two parallel morphisms `f g : P ⟶ Q` in
`Order.PositiveConeCat`. -/
@[expose] def equalizerFork {P Q : PositiveConeCat.{u}} (f g : P ⟶ Q) : Fork f g :=
  Fork.ofι (P := PositiveConeCat.of (ConeEqualizer f.hom g.hom))
    (PositiveConeCat.ofHom (P := PositiveConeCat.of (ConeEqualizer f.hom g.hom)) ConeEqualizer.incl)
    (PositiveConeCat.hom_ext fun x ↦ x.eq')

/-- The cone point of `equalizerFork f g` is `ConeEqualizer f.hom g.hom`. -/
@[simp] theorem equalizerFork_pt {P Q : PositiveConeCat.{u}} (f g : P ⟶ Q) :
    (equalizerFork f g).pt = PositiveConeCat.of (ConeEqualizer f.hom g.hom) := rfl

/-- The inclusion morphism of `equalizerFork f g` is `ConeEqualizer.incl`. -/
@[simp] theorem equalizerFork_ι {P Q : PositiveConeCat.{u}} (f g : P ⟶ Q) :
    (equalizerFork f g).ι =
      PositiveConeCat.ofHom (P := PositiveConeCat.of (ConeEqualizer f.hom g.hom))
        ConeEqualizer.incl := rfl

/-- `Order.PositiveConeCat.equalizerFork f g` is a limit cone in `Order.PositiveConeCat`. -/
def isLimitEqualizerFork {P Q : PositiveConeCat.{u}} (f g : P ⟶ Q) :
    IsLimit (equalizerFork f g) :=
  Fork.IsLimit.mk _
    (fun s ↦ PositiveConeCat.ofHom (Q := PositiveConeCat.of (ConeEqualizer f.hom g.hom))
      (ConeEqualizer.lift s.ι.hom (congrArg PositiveConeCat.Hom.hom s.condition)))
    (fun _ ↦ PositiveConeCat.hom_ext fun _ ↦ rfl)
    (fun _ _ hm ↦ PositiveConeCat.hom_ext fun x ↦ ConeEqualizer.ext
      (congrArg (fun k : _ ⟶ P ↦ k.hom x) hm))

/-- The canonical equalizer morphism `(equalizerFork f g).ι` reflects the partial order. -/
theorem equalizerFork_reflects_le {P Q : PositiveConeCat.{u}} (f g : P ⟶ Q)
    {x y : (equalizerFork f g).pt}
    (h : (equalizerFork f g).ι.hom x ≤ (equalizerFork f g).ι.hom y) : x ≤ y :=
  ConeEqualizer.incl_reflects_le h

/-- Any categorical equalizer morphism in `Order.PositiveConeCat` reflects the partial order. -/
theorem reflects_le_of_isLimitFork {P Q : PositiveConeCat.{u}} {f g : P ⟶ Q}
    {t : Fork f g} (ht : IsLimit t) {x y : t.pt} (h : t.ι.hom x ≤ t.ι.hom y) : x ≤ y := by
  let e : t.pt ≅ (equalizerFork f g).pt :=
    IsLimit.conePointUniqueUpToIso ht (isLimitEqualizerFork f g)
  have he_comm : e.hom ≫ (equalizerFork f g).ι = t.ι :=
    IsLimit.conePointUniqueUpToIso_hom_comp ht (isLimitEqualizerFork f g) WalkingParallelPair.zero
  have hle_eq : (equalizerFork f g).ι.hom (e.hom.hom x) ≤
      (equalizerFork f g).ι.hom (e.hom.hom y) := by
    have h0 := congrArg (fun k : t.pt ⟶ P ↦ k.hom x) he_comm
    have h1 := congrArg (fun k : t.pt ⟶ P ↦ k.hom y) he_comm
    simp only [hom_comp, ConeHom.comp_apply] at h0 h1
    rwa [h0, h1]
  have hx : e.inv.hom (e.hom.hom x) = x := by
    have h0 := congrArg (fun k : t.pt ⟶ t.pt ↦ k.hom x) e.hom_inv_id
    rwa [hom_comp, hom_id, ConeHom.comp_apply, ConeHom.id_apply] at h0
  have hy : e.inv.hom (e.hom.hom y) = y := by
    have h0 := congrArg (fun k : t.pt ⟶ t.pt ↦ k.hom y) e.hom_inv_id
    rwa [hom_comp, hom_id, ConeHom.comp_apply, ConeHom.id_apply] at h0
  calc x = e.inv.hom (e.hom.hom x) := hx.symm
    _ ≤ e.inv.hom (e.hom.hom y) := e.inv.hom.monotone (equalizerFork_reflects_le f g hle_eq)
    _ = y := hy

/-- Equalizers exist in `Order.PositiveConeCat`. -/
instance instHasEqualizers : HasEqualizers PositiveConeCat.{u} :=
  @hasEqualizers_of_hasLimit_parallelPair PositiveConeCat.{u} _
    (fun {_ _ f g} ↦ HasLimit.mk ⟨equalizerFork f g, isLimitEqualizerFork f g⟩)

/-- `Order.PositiveConeCat.{u}` has all small limits (completeness). -/
instance instHasLimits : HasLimits PositiveConeCat.{u} :=
  has_limits_of_hasEqualizers_and_products

end PositiveConeCat

/-! ### 3. Coproducts of Positive Cones (`Order.ConeSum`) -/

/-- The $\ell^1$-coproduct of a family of positive cones `P : I → Type u`: elements are dependent
families `x : ∀ i, P i` with summable coordinate norms `Summable (fun i ↦ coneNorm (x i))`,
equipped with componentwise algebraic operations, componentwise order, and `ℓ¹` norm
`∑' i, coneNorm (x i)`. -/
structure ConeSum {I : Type w} (P : I → Type u) [∀ i, PositiveCone (P i)] :
    Type (max w u) where
  /-- The underlying dependent family. -/
  toFun : ∀ i, P i
  /-- Summability of coordinate cone norms in `ℝ≥0`. -/
  summable : Summable (fun i ↦ coneNorm (toFun i))

namespace ConeSum

section Algebraic
variable {I : Type w} {P : I → Type u} [∀ i, PositiveCone (P i)]

/-- Extensionality for `Order.ConeSum`. -/
@[ext] theorem ext {x y : ConeSum P} (h : x.toFun = y.toFun) : x = y := by
  cases x; cases y; congr

/-- Construct an element of `Order.ConeSum P` from a norm-summable family. -/
@[expose] def mk' (x : ∀ i, P i) (hx : Summable (fun i ↦ coneNorm (x i))) : ConeSum P where
  toFun := x
  summable := hx

/-- Coordinate evaluation of `Order.ConeSum.mk'`. -/
@[simp] theorem mk'_toFun (x : ∀ i, P i) (hx : Summable (fun i ↦ coneNorm (x i))) (i : I) :
    (mk' x hx).toFun i = x i := rfl

/-- `AddCommMonoid` instance on `Order.ConeSum P`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (ConeSum P) where
  zero := mk' 0 (by simp [summable_zero])
  add x y := mk' (fun i ↦ x.toFun i + y.toFun i)
    (NNReal.summable_of_le (fun i ↦ coneNorm_add_le _ _) (x.summable.add y.summable))
  add_assoc x y z := ext (funext fun i ↦ add_assoc (x.toFun i) (y.toFun i) (z.toFun i))
  zero_add x := ext (funext fun i ↦ zero_add (x.toFun i))
  add_zero x := ext (funext fun i ↦ add_zero (x.toFun i))
  nsmul n x := mk' (fun i ↦ n • x.toFun i) (NNReal.summable_of_le (fun i ↦ by
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0, coneNorm_smul])
    (x.summable.mul_left (n : ℝ≥0)))
  nsmul_zero x := ext (funext fun i ↦ zero_nsmul (x.toFun i))
  nsmul_succ n x := ext (funext fun i ↦ succ_nsmul (x.toFun i) n)
  add_comm x y := ext (funext fun i ↦ add_comm (x.toFun i) (y.toFun i))

/-- Coordinate of `0` in `Order.ConeSum P`. -/
@[simp] theorem zero_toFun (i : I) : (0 : ConeSum P).toFun i = 0 := by rfl

/-- Coordinate of a sum in `Order.ConeSum P`. -/
@[simp] theorem add_toFun (x y : ConeSum P) (i : I) :
    (x + y).toFun i = x.toFun i + y.toFun i := by rfl

/-- Coordinate of an `ℕ`-multiple in `Order.ConeSum P`. -/
@[simp] theorem nsmul_toFun (n : ℕ) (x : ConeSum P) (i : I) :
    (n • x).toFun i = n • x.toFun i := by rfl

/-- `ℝ≥0`-semimodule instance on `Order.ConeSum P`. -/
noncomputable instance instModule : Module ℝ≥0 (ConeSum P) where
  smul a x := mk' (fun i ↦ a • x.toFun i)
    (NNReal.summable_of_le (fun i ↦ by rw [coneNorm_smul]) (x.summable.mul_left a))
  one_smul x := ext (funext fun i ↦ one_smul ℝ≥0 (x.toFun i))
  mul_smul a b x := ext (funext fun i ↦ mul_smul a b (x.toFun i))
  smul_zero a := ext (funext fun _ ↦ smul_zero a)
  smul_add a x y := ext (funext fun i ↦ smul_add a (x.toFun i) (y.toFun i))
  add_smul a b x := ext (funext fun i ↦ add_smul a b (x.toFun i))
  zero_smul x := ext (funext fun i ↦ zero_smul ℝ≥0 (x.toFun i))

/-- Coordinate of an `ℝ≥0`-scalar multiple in `Order.ConeSum P`. -/
@[simp] theorem smul_toFun (a : ℝ≥0) (x : ConeSum P) (i : I) :
    (a • x).toFun i = a • x.toFun i := by rfl

/-- Componentwise partial order on `Order.ConeSum P`. -/
instance instPartialOrder : PartialOrder (ConeSum P) where
  le x y := ∀ i : I, x.toFun i ≤ y.toFun i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ i := (h₁ i).trans (h₂ i)
  le_antisymm _ _ h₁ h₂ := ext (funext fun i ↦ (h₁ i).antisymm (h₂ i))

/-- Order characterization in `Order.ConeSum P`. -/
@[simp] theorem le_iff (x y : ConeSum P) : x ≤ y ↔ ∀ i : I, x.toFun i ≤ y.toFun i := Iff.rfl

/-- Componentwise `Precone` instance on `Order.ConeSum P`. -/
noncomputable instance instPrecone : Precone (ConeSum P) where
  add_left_cancel' _ _ _ h :=
    ext (funext fun i ↦ Precone.add_left_cancel (congrFun (congrArg toFun h) i))
  eq_zero_of_add_eq_zero _ _ h :=
    ext (funext fun i ↦ Precone.eq_zero_of_add_eq_zero _ _ (congrFun (congrArg toFun h) i))
  le_iff_exists_add x y := by
    refine ⟨fun hle ↦ ⟨mk' (fun i ↦ Precone.coneSub (y.toFun i) (x.toFun i) (hle i))
      (NNReal.summable_of_le (fun i ↦ coneNorm_mono (Precone.coneSub_le (hle i))) y.summable),
      ext (funext fun i ↦ (Precone.add_coneSub_cancel (y.toFun i) (x.toFun i) (hle i)).symm)⟩,
      fun ⟨c, hc⟩ i ↦ (Precone.le_iff_exists_add (x.toFun i) (y.toFun i)).mpr
        ⟨c.toFun i, congrFun (congrArg toFun hc) i⟩⟩

/-- `PositiveCone` instance on `Order.ConeSum P` with `ℓ¹` norm `∑' i, coneNorm (x.toFun i)`. -/
noncomputable instance instPositiveCone : PositiveCone (ConeSum P) where
  toPrecone := instPrecone
  coneNorm x := ∑' i : I, coneNorm (x.toFun i)
  coneNorm_smul a x := by simp only [smul_toFun, coneNorm_smul]; exact NNReal.tsum_mul_left a _
  eq_zero_of_coneNorm_eq_zero x h := by
    change ∑' i : I, coneNorm (x.toFun i) = 0 at h
    rw [x.summable.tsum_eq_zero_iff] at h
    exact ext (funext fun i ↦ eq_zero_of_coneNorm_eq_zero _ (h i))
  coneNorm_add_le x y := by
    change ∑' i : I, coneNorm (x.toFun i + y.toFun i) ≤
      (∑' i : I, coneNorm (x.toFun i)) + ∑' i : I, coneNorm (y.toFun i)
    rw [← x.summable.tsum_add y.summable]
    exact (x + y).summable.tsum_le_tsum (fun i ↦ coneNorm_add_le _ _) (x.summable.add y.summable)
  coneNorm_le_add x y := x.summable.tsum_le_tsum (fun i ↦ coneNorm_le_add _ _) (x + y).summable
  exists_isLUB_of_monotone_unitBall u hu h1 := by
    have hcb : ∀ (i : I) (n : ℕ), coneNorm ((u n).toFun i) ≤ 1 := fun i n ↦
      ((u n).summable.le_tsum' i).trans (h1 n)
    choose s hs_lub _ using fun i ↦ exists_isLUB_of_monotone_unitBall
      (fun n ↦ (u n).toFun i) (fun _ _ hmn ↦ hu hmn i) (hcb i)
    have hnlub : ∀ i : I, IsLUB (Set.range fun n ↦ coneNorm ((u n).toFun i)) (coneNorm (s i)) :=
      fun i ↦ by
        have hbdd_i : IsConeBounded (Set.range fun n ↦ (u n).toFun i) :=
          isConeBounded_iff.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact hcb i n⟩
        simpa [Function.comp_def] using
          (isOmegaContinuous_cone_iff.mp (isOmegaContinuous_coneNorm (P i))).2
            (fun n ↦ (u n).toFun i) (fun _ _ hmn ↦ hu hmn i) hbdd_i (s i) (hs_lub i)
    have hfin : ∀ J : Finset I, ∑ i ∈ J, coneNorm (s i) ≤ 1 := fun J ↦ by
      classical
      have htend : Filter.Tendsto (fun n ↦ ∑ i ∈ J, coneNorm ((u n).toFun i)) Filter.atTop
          (𝓝 (∑ i ∈ J, coneNorm (s i))) := by
        induction J using Finset.induction_on with
        | empty => simp
        | @insert i J hi ih =>
          simp only [Finset.sum_insert hi]
          exact (tendsto_atTop_isLUB (fun _ _ hmn ↦ coneNorm_mono (hu hmn i)) (hnlub i)).add ih
      exact le_of_tendsto' htend fun n ↦
        ((u n).summable.sum_le_tsum J (fun _ _ ↦ zero_le)).trans (h1 n)
    have hs_sum : Summable (fun i : I ↦ coneNorm (s i)) := NNReal.summable_coe.mp
      (summable_of_sum_le (fun _ ↦ NNReal.coe_nonneg _) fun J ↦ by
        simpa only [NNReal.coe_sum, NNReal.coe_one] using NNReal.coe_le_coe.mpr (hfin J))
    exact ⟨mk' s hs_sum, ⟨by rintro _ ⟨n, rfl⟩ i; exact (hs_lub i).1 ⟨n, rfl⟩,
      fun y hy i ↦ (hs_lub i).2 (by rintro _ ⟨n, rfl⟩; exact hy ⟨n, rfl⟩ i)⟩,
      hs_sum.tsum_le_of_sum_le hfin⟩

/-- Defining formula for `coneNorm` on `Order.ConeSum P`. -/
theorem coneNorm_def (x : ConeSum P) : coneNorm x = ∑' i : I, coneNorm (x.toFun i) := by rfl

/-- Each coordinate norm is bounded by `coneNorm x` in `Order.ConeSum P`. -/
theorem coneNorm_apply_le (x : ConeSum P) (i : I) : coneNorm (x.toFun i) ≤ coneNorm x :=
  x.summable.le_tsum' i

/-- Any finite sum of coordinate norms is bounded by `coneNorm x` in `Order.ConeSum P`. -/
theorem sum_coneNorm_le (x : ConeSum P) (s : Finset I) :
    ∑ i ∈ s, coneNorm (x.toFun i) ≤ coneNorm x :=
  x.summable.sum_le_tsum s (fun _ _ ↦ zero_le)

/-- Every element of `Order.ConeSum P` has countable support `{ i : I | x.toFun i ≠ 0 }`. -/
theorem countable_support (x : ConeSum P) : { i : I | x.toFun i ≠ 0 }.Countable := by
  have hsup : { i : I | x.toFun i ≠ 0 } = Function.support (fun i ↦ coneNorm (x.toFun i)) := by
    ext i; simp [Function.mem_support, coneNorm_eq_zero_iff]
  rw [hsup]; exact Summable.countable_support_nnreal _ x.summable

/-- Sequence least upper bounds in `Order.ConeSum P` are computed componentwise. -/
theorem isLUB_iff {u : ℕ → ConeSum P} {x : ConeSum P} :
    IsLUB (Set.range u) x ↔ ∀ i : I, IsLUB (Set.range fun n ↦ (u n).toFun i) (x.toFun i) := by
  classical
  refine ⟨fun hx i ↦ ⟨by rintro _ ⟨n, rfl⟩; exact hx.1 ⟨n, rfl⟩ i, fun b hb ↦ ?_⟩,
    fun h ↦ ⟨by rintro _ ⟨n, rfl⟩ i; exact (h i).1 ⟨n, rfl⟩,
      fun y hy i ↦ (h i).2 (by rintro _ ⟨n, rfl⟩; exact hy ⟨n, rfl⟩ i)⟩⟩
  have hupd : Summable (fun j : I ↦ coneNorm (Function.update x.toFun i b j)) := by
    refine NNReal.summable_of_le (fun j ↦ ?_)
      (x.summable.add (hasSum_ite_eq i (coneNorm b)).summable)
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hy_ub : mk' (Function.update x.toFun i b) hupd ∈ upperBounds (Set.range u) := by
    rintro _ ⟨n, rfl⟩ j
    by_cases hj : j = i
    · subst hj; simpa [mk'_toFun] using hb ⟨n, rfl⟩
    · simpa [mk'_toFun, hj] using hx.1 ⟨n, rfl⟩ j
  simpa [mk'_toFun] using hx.2 hy_ub i

/-- Canonical injection morphism `Order.ConeSum.inj i : ConeHom (P i) (ConeSum P)`. -/
@[expose] noncomputable def inj (i : I) : ConeHom (P i) (ConeSum P) where
  toFun y := mk' (@Function.update I P (Classical.decEq I) 0 i y) (by
    classical
    refine NNReal.summable_of_le (fun j ↦ ?_) (hasSum_ite_eq i (coneNorm y)).summable
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj])
  map_add' y₁ y₂ := ext (funext fun j ↦ by
    classical
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj])
  map_smul' a y := ext (funext fun j ↦ by
    classical
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj])
  omegaContinuous' := by
    classical
    rw [isOmegaContinuous_cone_iff]
    refine ⟨fun _ _ hy j ↦ ?_, fun u _ _ s hs ↦ isLUB_iff.mpr fun j ↦ ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa using hy
      · simp [hj]
    · by_cases hj : j = i
      · subst hj; simpa [Function.comp_def] using hs
      · simp [hj, Set.range_const, isLUB_singleton]
  coneNorm_le' y := by
    classical
    change ∑' j : I, coneNorm (@Function.update I P (Classical.decEq I) 0 i y j) ≤ coneNorm y
    rw [tsum_eq_single i (fun j hj ↦ by simp [hj])]; simp

/-- Evaluating `Order.ConeSum.inj i y` at coordinate `i` recovers `y`. -/
@[simp] theorem inj_apply_self (i : I) (y : P i) : (inj i y).toFun i = y := by
  classical
  change @Function.update I P (Classical.decEq I) 0 i y i = y; simp

/-- Evaluating `Order.ConeSum.inj i y` at coordinate `j ≠ i` yields `0`. -/
@[simp] theorem inj_apply_of_ne (i : I) (y : P i) {j : I} (h : j ≠ i) :
    (inj i y).toFun j = 0 := by
  classical
  change @Function.update I P (Classical.decEq I) 0 i y j = 0; simp [h]

/-- `Order.ConeSum.inj i` is an isometry: `coneNorm (inj i y) = coneNorm y`. -/
@[simp] theorem coneNorm_inj (i : I) (y : P i) : coneNorm (inj i y) = coneNorm y := by
  classical
  change ∑' j : I, coneNorm ((inj i y).toFun j) = coneNorm y
  rw [tsum_eq_single i (fun j hj ↦ by simp [hj])]; simp

end Algebraic

end ConeSum

/-! ### 4. Countable-Support Summation (`coneSumEval`) and Coproduct Universal Property -/

section ConeSumEval

private theorem finset_sum_inj_toFun_of_notMem {I : Type w} {P : I → Type u}
    [∀ i, PositiveCone (P i)] (s : Finset I) (x : ConeSum P) {j : I} (hj : j ∉ s) :
    (∑ i ∈ s, ConeSum.inj i (x.toFun i)).toFun j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hne : j ≠ i := fun h ↦ hj (by rw [h]; exact Finset.mem_insert_self i s)
    rw [Finset.sum_insert hi, ConeSum.add_toFun, ConeSum.inj_apply_of_ne i (x.toFun i) hne,
      zero_add]
    exact ih (fun h ↦ hj (Finset.mem_insert_of_mem h))

private theorem finset_sum_inj_toFun_of_mem {I : Type w} {P : I → Type u}
    [∀ i, PositiveCone (P i)] (s : Finset I) (x : ConeSum P) {j : I} (hj : j ∈ s) :
    (∑ i ∈ s, ConeSum.inj i (x.toFun i)).toFun j = x.toFun j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.notMem_empty j hj).elim
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ConeSum.add_toFun]
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · rw [ConeSum.inj_apply_self, finset_sum_inj_toFun_of_notMem s x hi, add_zero]
    · have hne : j ≠ i := fun h ↦ hi (by rw [← h]; exact hjs)
      rw [ConeSum.inj_apply_of_ne i (x.toFun i) hne, zero_add, ih hjs]

private theorem finset_sum_inj_le {I : Type w} {P : I → Type u} [∀ i, PositiveCone (P i)]
    (s : Finset I) (x : ConeSum P) : (∑ i ∈ s, ConeSum.inj i (x.toFun i)) ≤ x := by
  classical
  intro j
  by_cases hj : j ∈ s
  · rw [finset_sum_inj_toFun_of_mem s x hj]
  · rw [finset_sum_inj_toFun_of_notMem s x hj]; exact Precone.zero_le _

private noncomputable def coneSumSupportSeq {I : Type w} {P : I → Type u}
    [∀ i, PositiveCone (P i)] (x : ConeSum P) : ℕ → Finset I :=
  @dite _ ({ i : I | x.toFun i ≠ 0 }.Nonempty) (Classical.propDecidable _)
    (fun hS n ↦ @Finset.image ℕ I (Classical.decEq I)
      (Set.enumerateCountable x.countable_support hS.some) (Finset.range n))
    (fun _ _ ↦ ∅)

private theorem coneSumSupportSeq_mono {I : Type w} {P : I → Type u}
    [∀ i, PositiveCone (P i)] (x : ConeSum P) : Monotone (coneSumSupportSeq x) := by
  classical
  intro m n hmn
  dsimp only [coneSumSupportSeq]
  split_ifs with hS
  · exact Finset.image_subset_image (Finset.range_mono hmn)
  · exact Finset.Subset.rfl

private theorem coneSumSupportSeq_exhausts {I : Type w} {P : I → Type u}
    [∀ i, PositiveCone (P i)] (x : ConeSum P) (t : Finset I) :
    ∃ n : ℕ, ∀ i ∈ t, x.toFun i ≠ 0 → i ∈ coneSumSupportSeq x n := by
  classical
  by_cases hS : { i : I | x.toFun i ≠ 0 }.Nonempty
  · let e : ℕ → I := Set.enumerateCountable x.countable_support hS.some
    have hrange : Set.range e = { i : I | x.toFun i ≠ 0 } :=
      Set.range_enumerateCountable_of_mem x.countable_support hS.some_mem
    let t₀ : Finset I := t.filter (fun i ↦ x.toFun i ≠ 0)
    have hex : ∀ i : t₀, ∃ k : ℕ, e k = i.1 := by
      rintro ⟨i, hi⟩
      have hiS : i ∈ { j : I | x.toFun j ≠ 0 } := (Finset.mem_filter.mp hi).2
      rw [← hrange] at hiS
      exact hiS
    choose idx hidx using hex
    refine ⟨Finset.univ.sup (fun i : t₀ ↦ idx i + 1), fun i hit hne ↦ ?_⟩
    have hi₀ : i ∈ t₀ := Finset.mem_filter.mpr ⟨hit, hne⟩
    dsimp only [coneSumSupportSeq]
    simp only [hS, ↓reduceDIte]
    rw [Finset.mem_image]
    exact ⟨idx ⟨i, hi₀⟩, Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Finset.le_sup (f := fun j : t₀ ↦ idx j + 1) (Finset.mem_univ (⟨i, hi₀⟩ : t₀)))),
      hidx ⟨i, hi₀⟩⟩
  · exact ⟨0, fun i _ hne ↦ (hS ⟨i, hne⟩).elim⟩

private theorem isLUB_finset_sum_inj {I : Type w} {P : I → Type u}
    [∀ i, PositiveCone (P i)] (x : ConeSum P) :
    IsLUB (Set.range fun n ↦ ∑ i ∈ coneSumSupportSeq x n, ConeSum.inj i (x.toFun i)) x := by
  classical
  rw [ConeSum.isLUB_iff]
  intro j
  by_cases hj0 : x.toFun j = 0
  · have hconst : (fun n ↦ (∑ i ∈ coneSumSupportSeq x n, ConeSum.inj i (x.toFun i)).toFun j) =
        fun _ ↦ 0 := funext fun n ↦ by
      by_cases hj : j ∈ coneSumSupportSeq x n
      · rw [finset_sum_inj_toFun_of_mem _ x hj, hj0]
      · rw [finset_sum_inj_toFun_of_notMem _ x hj]
    rw [hconst, hj0, Set.range_const]; exact isLUB_singleton
  · obtain ⟨N, hN⟩ := coneSumSupportSeq_exhausts x {j}
    have hj_mem := hN j (Finset.mem_singleton_self j) hj0
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩
      change (∑ i ∈ coneSumSupportSeq x n, ConeSum.inj i (x.toFun i)).toFun j ≤ x.toFun j
      by_cases hj : j ∈ coneSumSupportSeq x n
      · rw [finset_sum_inj_toFun_of_mem _ x hj]
      · rw [finset_sum_inj_toFun_of_notMem _ x hj]; exact Precone.zero_le _
    · have hwN : (∑ i ∈ coneSumSupportSeq x N, ConeSum.inj i (x.toFun i)).toFun j ≤ w :=
        hw ⟨N, rfl⟩
      rwa [finset_sum_inj_toFun_of_mem _ x hj_mem] at hwN

private theorem coneSumEval_seq_mono {I : Type w} {P : I → Type u} {Q : Type v}
    [∀ i, PositiveCone (P i)] [PositiveCone Q] (f : ∀ i : I, ConeLinearMap (P i) Q)
    (x : ConeSum P) :
    Monotone (fun n ↦ ∑ i ∈ coneSumSupportSeq x n, f i (x.toFun i)) :=
  fun _ _ hmn ↦ precone_sum_le_sum_of_subset _ (coneSumSupportSeq_mono x hmn)

private theorem coneSumEval_seq_bdd {I : Type w} {P : I → Type u} {Q : Type v}
    [∀ i, PositiveCone (P i)] [PositiveCone Q] (f : ∀ i : I, ConeLinearMap (P i) Q)
    (hf : ∃ c : ℝ≥0, ∀ i : I, coneNorm (f i) ≤ c) (x : ConeSum P) :
    IsConeBounded (Set.range fun n ↦ ∑ i ∈ coneSumSupportSeq x n, f i (x.toFun i)) := by
  rcases hf with ⟨c, hc⟩
  refine isConeBounded_iff.mpr ⟨c * coneNorm x, ?_⟩
  rintro _ ⟨n, rfl⟩
  calc coneNorm (∑ i ∈ coneSumSupportSeq x n, f i (x.toFun i))
      ≤ ∑ i ∈ coneSumSupportSeq x n, coneNorm (f i (x.toFun i)) := coneNorm_sum_le _ _
    _ ≤ ∑ i ∈ coneSumSupportSeq x n, coneNorm (f i) * coneNorm (x.toFun i) :=
        Finset.sum_le_sum fun i _ ↦ (f i).coneNorm_apply_le (x.toFun i)
    _ ≤ ∑ i ∈ coneSumSupportSeq x n, c * coneNorm (x.toFun i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc i) zero_le
    _ = c * ∑ i ∈ coneSumSupportSeq x n, coneNorm (x.toFun i) := (Finset.mul_sum ..).symm
    _ ≤ c * coneNorm x := mul_le_mul_of_nonneg_left (x.sum_coneNorm_le _) zero_le

/-- Canonical sum of a family of `Order.ConeLinearMap`s with uniformly bounded operator norms on
`Order.ConeSum P`, constructed as the `coneSup` of partial sums over an exhaustion of the
countable support of `x`. -/
noncomputable def coneSumEval {I : Type w} {P : I → Type u} {Q : Type v}
    [∀ i, PositiveCone (P i)] [PositiveCone Q] (f : ∀ i : I, ConeLinearMap (P i) Q)
    (hf : ∃ c : ℝ≥0, ∀ i : I, coneNorm (f i) ≤ c) (x : ConeSum P) : Q :=
  coneSup (fun n ↦ ∑ i ∈ coneSumSupportSeq x n, f i (x.toFun i))
    (coneSumEval_seq_mono f x) (coneSumEval_seq_bdd f hf x)

/-- `Order.coneSumEval f hf x` is the least upper bound of all finite partial sums
`∑ i ∈ s, f i (x.toFun i)` over `s : Finset I`. -/
theorem isLUB_coneSumEval {I : Type w} {P : I → Type u} {Q : Type v}
    [∀ i, PositiveCone (P i)] [PositiveCone Q] (f : ∀ i : I, ConeLinearMap (P i) Q)
    (hf : ∃ c : ℝ≥0, ∀ i : I, coneNorm (f i) ≤ c) (x : ConeSum P) :
    IsLUB (Set.range fun s : Finset I ↦ ∑ i ∈ s, f i (x.toFun i)) (coneSumEval f hf x) := by
  classical
  dsimp only [coneSumEval]
  have hlub_seq := isLUB_coneSup _ (coneSumEval_seq_mono f x) (coneSumEval_seq_bdd f hf x)
  refine ⟨?_, fun w hw ↦ hlub_seq.2 (by rintro _ ⟨n, rfl⟩; exact hw ⟨coneSumSupportSeq x n, rfl⟩)⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨N, hN⟩ := coneSumSupportSeq_exhausts x t
  let t₀ : Finset I := t.filter (fun i ↦ x.toFun i ≠ 0)
  have hsum_eq : ∑ i ∈ t, f i (x.toFun i) = ∑ i ∈ t₀, f i (x.toFun i) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i hit hi0 ↦ ?_).symm
    have hx0 : x.toFun i = 0 := by_contradiction fun hne ↦ hi0 (Finset.mem_filter.mpr ⟨hit, hne⟩)
    rw [hx0, (f i).map_zero]
  calc ∑ i ∈ t, f i (x.toFun i) = ∑ i ∈ t₀, f i (x.toFun i) := hsum_eq
    _ ≤ ∑ i ∈ coneSumSupportSeq x N, f i (x.toFun i) :=
        precone_sum_le_sum_of_subset _ fun i hi ↦
          hN i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    _ ≤ coneSup _ (coneSumEval_seq_mono f x) (coneSumEval_seq_bdd f hf x) := hlub_seq.1 ⟨N, rfl⟩

/-- Any uniform operator norm bound `c` on `f` yields `coneNorm (coneSumEval f hf x) ≤ c *
coneNorm x`. -/
theorem coneNorm_coneSumEval_le {I : Type w} {P : I → Type u} {Q : Type v}
    [∀ i, PositiveCone (P i)] [PositiveCone Q] (f : ∀ i : I, ConeLinearMap (P i) Q)
    (hf : ∃ c₀ : ℝ≥0, ∀ i : I, coneNorm (f i) ≤ c₀) {c : ℝ≥0}
    (hc : ∀ i : I, coneNorm (f i) ≤ c) (x : ConeSum P) :
    coneNorm (coneSumEval f hf x) ≤ c * coneNorm x := by
  dsimp only [coneSumEval]
  refine coneNorm_coneSup_le _ _ (c * coneNorm x) fun n ↦ ?_
  calc coneNorm (∑ i ∈ coneSumSupportSeq x n, f i (x.toFun i))
      ≤ ∑ i ∈ coneSumSupportSeq x n, coneNorm (f i (x.toFun i)) := coneNorm_sum_le _ _
    _ ≤ ∑ i ∈ coneSumSupportSeq x n, coneNorm (f i) * coneNorm (x.toFun i) :=
        Finset.sum_le_sum fun i _ ↦ (f i).coneNorm_apply_le (x.toFun i)
    _ ≤ ∑ i ∈ coneSumSupportSeq x n, c * coneNorm (x.toFun i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc i) zero_le
    _ = c * ∑ i ∈ coneSumSupportSeq x n, coneNorm (x.toFun i) := (Finset.mul_sum ..).symm
    _ ≤ c * coneNorm x := mul_le_mul_of_nonneg_left (x.sum_coneNorm_le _) zero_le

/-- `Order.coneSumEval` is independent of the norm-bound proof `hf`. -/
theorem coneSumEval_congr_proof {I : Type w} {P : I → Type u} {Q : Type v}
    [∀ i, PositiveCone (P i)] [PositiveCone Q] (f : ∀ i : I, ConeLinearMap (P i) Q)
    (hf₁ hf₂ : ∃ c : ℝ≥0, ∀ i : I, coneNorm (f i) ≤ c) (x : ConeSum P) :
    coneSumEval f hf₁ x = coneSumEval f hf₂ x :=
  (isLUB_coneSumEval f hf₁ x).unique (isLUB_coneSumEval f hf₂ x)

/-- `Order.coneSumEval` maps `0` to `0`. -/
@[simp] theorem coneSumEval_zero {I : Type w} {P : I → Type u} {Q : Type v}
    [∀ i, PositiveCone (P i)] [PositiveCone Q] (f : ∀ i : I, ConeLinearMap (P i) Q)
    (hf : ∃ c : ℝ≥0, ∀ i : I, coneNorm (f i) ≤ c) : coneSumEval f hf 0 = 0 :=
  (isLUB_coneSumEval f hf 0).unique
    ⟨by rintro _ ⟨s, rfl⟩; simp,
     fun _ hw ↦ by have h0 := hw ⟨∅, rfl⟩; simp only [Finset.sum_empty] at h0; exact h0⟩

/-- `Order.coneSumEval` is additive in `x : Order.ConeSum P`. -/
theorem coneSumEval_add {I : Type w} {P : I → Type u} {Q : Type v}
    [∀ i, PositiveCone (P i)] [PositiveCone Q] (f : ∀ i : I, ConeLinearMap (P i) Q)
    (hf : ∃ c : ℝ≥0, ∀ i : I, coneNorm (f i) ≤ c) (x y : ConeSum P) :
    coneSumEval f hf (x + y) = coneSumEval f hf x + coneSumEval f hf y := by
  classical
  refine le_antisymm ((isLUB_coneSumEval f hf (x + y)).2 ?_) ?_
  · rintro _ ⟨s, rfl⟩
    simp only [ConeSum.add_toFun, ConeLinearMap.map_add, Finset.sum_add_distrib]
    exact Precone.add_le_add
      ((isLUB_coneSumEval f hf x).1 ⟨s, rfl⟩) ((isLUB_coneSumEval f hf y).1 ⟨s, rfl⟩)
  · have hsum_lub := isOmegaContinuous_iff_isLUB.mp (isOmegaContinuous_add_prod Q)
      (u := fun n ↦ (∑ i ∈ coneSumSupportSeq x n, f i (x.toFun i),
        ∑ i ∈ coneSumSupportSeq y n, f i (y.toFun i)))
      (x := (coneSumEval f hf x, coneSumEval f hf y))
      (fun _ _ hmn ↦ ⟨coneSumEval_seq_mono f x hmn, coneSumEval_seq_mono f y hmn⟩)
      (isLUB_range_prod_iff.mpr ⟨isLUB_coneSup _ (coneSumEval_seq_mono f x)
        (coneSumEval_seq_bdd f hf x),
        isLUB_coneSup _ (coneSumEval_seq_mono f y) (coneSumEval_seq_bdd f hf y)⟩)
    refine hsum_lub.2 ?_
    rintro _ ⟨n, rfl⟩
    let s := coneSumSupportSeq x n ∪ coneSumSupportSeq y n
    calc (∑ i ∈ coneSumSupportSeq x n, f i (x.toFun i)) +
          ∑ i ∈ coneSumSupportSeq y n, f i (y.toFun i)
        ≤ (∑ i ∈ s, f i (x.toFun i)) + ∑ i ∈ s, f i (y.toFun i) :=
          Precone.add_le_add (precone_sum_le_sum_of_subset _ Finset.subset_union_left)
            (precone_sum_le_sum_of_subset _ Finset.subset_union_right)
      _ = ∑ i ∈ s, f i ((x + y).toFun i) := by
          simp only [ConeSum.add_toFun, ConeLinearMap.map_add, Finset.sum_add_distrib]
      _ ≤ coneSumEval f hf (x + y) := (isLUB_coneSumEval f hf (x + y)).1 ⟨s, rfl⟩

/-- `Order.coneSumEval` is `ℝ≥0`-homogeneous in `x : Order.ConeSum P`. -/
theorem coneSumEval_smul {I : Type w} {P : I → Type u} {Q : Type v}
    [∀ i, PositiveCone (P i)] [PositiveCone Q] (f : ∀ i : I, ConeLinearMap (P i) Q)
    (hf : ∃ c : ℝ≥0, ∀ i : I, coneNorm (f i) ≤ c) (a : ℝ≥0) (x : ConeSum P) :
    coneSumEval f hf (a • x) = a • coneSumEval f hf x := by
  refine le_antisymm ((isLUB_coneSumEval f hf (a • x)).2 ?_) ?_
  · rintro _ ⟨s, rfl⟩
    have hsmul : ∑ i ∈ s, f i ((a • x).toFun i) = a • ∑ i ∈ s, f i (x.toFun i) := by
      simp only [ConeSum.smul_toFun, ConeLinearMap.map_smul, Finset.smul_sum]
    change ∑ i ∈ s, f i ((a • x).toFun i) ≤ a • coneSumEval f hf x
    rw [hsmul]
    exact Precone.smul_le_smul_left ((isLUB_coneSumEval f hf x).1 ⟨s, rfl⟩)
  · have hsmul_lub := isOmegaContinuous_iff_isLUB.mp
      (IsOmegaContinuous.const_smul a IsOmegaContinuous.id)
      (u := fun n ↦ ∑ i ∈ coneSumSupportSeq x n, f i (x.toFun i))
      (x := coneSumEval f hf x) (coneSumEval_seq_mono f x)
      (isLUB_coneSup _ (coneSumEval_seq_mono f x) (coneSumEval_seq_bdd f hf x))
    refine hsmul_lub.2 ?_
    rintro _ ⟨n, rfl⟩
    change a • ∑ i ∈ coneSumSupportSeq x n, f i (x.toFun i) ≤ coneSumEval f hf (a • x)
    simp only [Finset.smul_sum, ← ConeLinearMap.map_smul, ← ConeSum.smul_toFun]
    exact (isLUB_coneSumEval f hf (a • x)).1 ⟨coneSumSupportSeq x n, rfl⟩

/-- `Order.coneSumEval` is monotone in `x : Order.ConeSum P`. -/
theorem coneSumEval_mono {I : Type w} {P : I → Type u} {Q : Type v}
    [∀ i, PositiveCone (P i)] [PositiveCone Q] (f : ∀ i : I, ConeLinearMap (P i) Q)
    (hf : ∃ c : ℝ≥0, ∀ i : I, coneNorm (f i) ≤ c) {x y : ConeSum P} (hxy : x ≤ y) :
    coneSumEval f hf x ≤ coneSumEval f hf y :=
  (isLUB_coneSumEval f hf x).2 (by
    rintro _ ⟨s, rfl⟩
    exact (precone_sum_le_sum fun i _ ↦ (f i).monotone (hxy i)).trans
      ((isLUB_coneSumEval f hf y).1 ⟨s, rfl⟩))

/-- `Order.coneSumEval` is $\omega$-continuous in `x : Order.ConeSum P`. -/
theorem isOmegaContinuous_coneSumEval {I : Type w} {P : I → Type u} {Q : Type v}
    [∀ i, PositiveCone (P i)] [PositiveCone Q] (f : ∀ i : I, ConeLinearMap (P i) Q)
    (hf : ∃ c : ℝ≥0, ∀ i : I, coneNorm (f i) ≤ c) :
    IsOmegaContinuous (coneSumEval f hf) := by
  rw [isOmegaContinuous_cone_iff]
  refine ⟨fun _ _ hxy ↦ coneSumEval_mono f hf hxy, fun u hu _ x hx ↦
    ⟨by rintro _ ⟨n, rfl⟩; exact coneSumEval_mono f hf (hx.1 ⟨n, rfl⟩), fun w hw ↦ ?_⟩⟩
  refine (isLUB_coneSumEval f hf x).2 ?_
  rintro _ ⟨s, rfl⟩
  have hlub_s := isLUB_finset_sum_of_isLUB s (fun i n ↦ f i ((u n).toFun i))
    (fun i ↦ f i (x.toFun i)) (fun i _ _ _ hmn ↦ (f i).monotone (hu hmn i)) fun i _ ↦ by
      have hxi := (ConeSum.isLUB_iff.mp hx) i
      simpa [Function.comp_def] using (isOmegaContinuous_cone_iff.mp (f i).omegaContinuous).2
        _ (fun _ _ hmn ↦ hu hmn i) (IsOrderBounded.isConeBounded
          (isOrderBounded_iff.mpr ⟨x.toFun i, by rintro _ ⟨n, rfl⟩; exact hxi.1 ⟨n, rfl⟩⟩))
        (x.toFun i) hxi
  exact hlub_s.2 (by
    rintro _ ⟨n, rfl⟩
    exact ((isLUB_coneSumEval f hf (u n)).1 ⟨s, rfl⟩).trans (hw ⟨n, rfl⟩))

/-- Evaluating `Order.coneSumEval` on `Order.ConeSum.inj j y` recovers `f j y`. -/
@[simp] theorem coneSumEval_inj {I : Type w} {P : I → Type u} {Q : Type v}
    [∀ i, PositiveCone (P i)] [PositiveCone Q] (f : ∀ i : I, ConeLinearMap (P i) Q)
    (hf : ∃ c : ℝ≥0, ∀ i : I, coneNorm (f i) ≤ c) (j : I) (y : P j) :
    coneSumEval f hf (ConeSum.inj j y) = f j y := by
  classical
  refine (isLUB_coneSumEval f hf (ConeSum.inj j y)).unique
    ⟨?_, fun w hw ↦ by simpa using hw ⟨{j}, rfl⟩⟩
  rintro _ ⟨s, rfl⟩
  change ∑ i ∈ s, f i ((ConeSum.inj j y).toFun i) ≤ f j y
  by_cases hj : j ∈ s
  · rw [← Finset.add_sum_erase s (fun i ↦ f i ((ConeSum.inj j y).toFun i)) hj,
      Finset.sum_eq_zero (fun i hi ↦ by
        rw [ConeSum.inj_apply_of_ne j y (Finset.ne_of_mem_erase hi), (f i).map_zero]),
      add_zero, ConeSum.inj_apply_self]
  · rw [Finset.sum_eq_zero (fun i hi ↦ by
      rw [ConeSum.inj_apply_of_ne j y (fun h ↦ hj (h ▸ hi)), (f i).map_zero])]
    exact Precone.zero_le _

/-- `Order.coneSumEval` is additive in the operator family `f`. -/
theorem coneSumEval_add_left {I : Type w} {P : I → Type u} {Q : Type v}
    [∀ i, PositiveCone (P i)] [PositiveCone Q] (f g : ∀ i : I, ConeLinearMap (P i) Q)
    (hf : ∃ c : ℝ≥0, ∀ i : I, coneNorm (f i) ≤ c)
    (hg : ∃ c : ℝ≥0, ∀ i : I, coneNorm (g i) ≤ c)
    (hfg : ∃ c : ℝ≥0, ∀ i : I, coneNorm (f i + g i) ≤ c) (x : ConeSum P) :
    coneSumEval (fun i ↦ f i + g i) hfg x = coneSumEval f hf x + coneSumEval g hg x := by
  refine le_antisymm ((isLUB_coneSumEval _ hfg x).2 ?_) ?_
  · rintro _ ⟨s, rfl⟩
    simp only [ConeLinearMap.add_apply, Finset.sum_add_distrib]
    exact Precone.add_le_add
      ((isLUB_coneSumEval f hf x).1 ⟨s, rfl⟩) ((isLUB_coneSumEval g hg x).1 ⟨s, rfl⟩)
  · have hsum_lub := isOmegaContinuous_iff_isLUB.mp (isOmegaContinuous_add_prod Q)
      (u := fun n ↦ (∑ i ∈ coneSumSupportSeq x n, f i (x.toFun i),
        ∑ i ∈ coneSumSupportSeq x n, g i (x.toFun i)))
      (x := (coneSumEval f hf x, coneSumEval g hg x))
      (fun _ _ hmn ↦ ⟨coneSumEval_seq_mono f x hmn, coneSumEval_seq_mono g x hmn⟩)
      (isLUB_range_prod_iff.mpr
        ⟨isLUB_coneSup _ (coneSumEval_seq_mono f x) (coneSumEval_seq_bdd f hf x),
         isLUB_coneSup _ (coneSumEval_seq_mono g x) (coneSumEval_seq_bdd g hg x)⟩)
    refine hsum_lub.2 ?_
    rintro _ ⟨n, rfl⟩
    change (∑ i ∈ coneSumSupportSeq x n, f i (x.toFun i)) +
        ∑ i ∈ coneSumSupportSeq x n, g i (x.toFun i) ≤
      coneSumEval (fun i ↦ f i + g i) hfg x
    simp only [← Finset.sum_add_distrib, ← ConeLinearMap.add_apply]
    exact (isLUB_coneSumEval _ hfg x).1 ⟨coneSumSupportSeq x n, rfl⟩

/-- `Order.coneSumEval` is `ℝ≥0`-homogeneous in the operator family `f`. -/
theorem coneSumEval_smul_left {I : Type w} {P : I → Type u} {Q : Type v}
    [∀ i, PositiveCone (P i)] [PositiveCone Q] (a : ℝ≥0) (f : ∀ i : I, ConeLinearMap (P i) Q)
    (hf : ∃ c : ℝ≥0, ∀ i : I, coneNorm (f i) ≤ c)
    (haf : ∃ c : ℝ≥0, ∀ i : I, coneNorm (a • f i) ≤ c) (x : ConeSum P) :
    coneSumEval (fun i ↦ a • f i) haf x = a • coneSumEval f hf x := by
  refine le_antisymm ((isLUB_coneSumEval _ haf x).2 ?_) ?_
  · rintro _ ⟨s, rfl⟩
    have hsmul : ∑ i ∈ s, (a • f i) (x.toFun i) = a • ∑ i ∈ s, f i (x.toFun i) := by
      simp only [ConeLinearMap.smul_apply, Finset.smul_sum]
    change ∑ i ∈ s, (a • f i) (x.toFun i) ≤ a • coneSumEval f hf x
    rw [hsmul]
    exact Precone.smul_le_smul_left ((isLUB_coneSumEval f hf x).1 ⟨s, rfl⟩)
  · have hsmul_lub := isOmegaContinuous_iff_isLUB.mp
      (IsOmegaContinuous.const_smul a IsOmegaContinuous.id)
      (u := fun n ↦ ∑ i ∈ coneSumSupportSeq x n, f i (x.toFun i))
      (x := coneSumEval f hf x) (coneSumEval_seq_mono f x)
      (isLUB_coneSup _ (coneSumEval_seq_mono f x) (coneSumEval_seq_bdd f hf x))
    refine hsmul_lub.2 ?_
    rintro _ ⟨n, rfl⟩
    change a • ∑ i ∈ coneSumSupportSeq x n, f i (x.toFun i) ≤ coneSumEval (fun i ↦ a • f i) haf x
    simp only [Finset.smul_sum, ← ConeLinearMap.smul_apply]
    exact (isLUB_coneSumEval _ haf x).1 ⟨coneSumSupportSeq x n, rfl⟩

/-- `Order.coneSumEval` is monotone in the operator family `f`. -/
theorem coneSumEval_mono_left {I : Type w} {P : I → Type u} {Q : Type v}
    [∀ i, PositiveCone (P i)] [PositiveCone Q] {f g : ∀ i : I, ConeLinearMap (P i) Q}
    (hf : ∃ c : ℝ≥0, ∀ i : I, coneNorm (f i) ≤ c)
    (hg : ∃ c : ℝ≥0, ∀ i : I, coneNorm (g i) ≤ c)
    (hfg : ∀ i : I, f i ≤ g i) (x : ConeSum P) :
    coneSumEval f hf x ≤ coneSumEval g hg x :=
  (isLUB_coneSumEval f hf x).2 (by
    rintro _ ⟨s, rfl⟩
    exact (precone_sum_le_sum fun i _ ↦ hfg i (x.toFun i)).trans
      ((isLUB_coneSumEval g hg x).1 ⟨s, rfl⟩))

end ConeSumEval

namespace ConeSum

section Universal
variable {I : Type w} {P : I → Type u} [∀ i, PositiveCone (P i)]

/-- Universal cotuple morphism `Order.ConeSum.desc f : ConeHom (ConeSum P) Q` induced by a
family of morphisms `f : ∀ i, ConeHom (P i) Q`. -/
noncomputable def desc {Q : Type v} [PositiveCone Q] (f : ∀ i : I, ConeHom (P i) Q) :
    ConeHom (ConeSum P) Q where
  toFun := coneSumEval (fun i ↦ (f i).toConeLinearMap)
    ⟨1, fun i ↦ (f i).coneNorm_toConeLinearMap_le⟩
  map_add' := coneSumEval_add _ _
  map_smul' := coneSumEval_smul _ _
  omegaContinuous' := isOmegaContinuous_coneSumEval _ _
  coneNorm_le' x := by
    simpa using coneNorm_coneSumEval_le (fun i ↦ (f i).toConeLinearMap)
      ⟨1, fun i ↦ (f i).coneNorm_toConeLinearMap_le⟩
      (fun i ↦ (f i).coneNorm_toConeLinearMap_le) x

/-- Defining formula for `Order.ConeSum.desc`. -/
theorem desc_def {Q : Type v} [PositiveCone Q] (f : ∀ i : I, ConeHom (P i) Q) :
    (desc f : ConeSum P → Q) = coneSumEval (fun i ↦ (f i).toConeLinearMap)
      ⟨1, fun i ↦ (f i).coneNorm_toConeLinearMap_le⟩ := by rfl

/-- Evaluation of `Order.ConeSum.desc`. -/
@[simp] theorem desc_apply {Q : Type v} [PositiveCone Q] (f : ∀ i : I, ConeHom (P i) Q)
    (x : ConeSum P) :
    desc f x = coneSumEval (fun i ↦ (f i).toConeLinearMap)
      ⟨1, fun i ↦ (f i).coneNorm_toConeLinearMap_le⟩ x := by rfl

/-- `Order.ConeSum.desc f x` is the least upper bound of finite partial sums
`∑ i ∈ s, f i (x.toFun i)`. -/
theorem isLUB_desc {Q : Type v} [PositiveCone Q] (f : ∀ i : I, ConeHom (P i) Q) (x : ConeSum P) :
    IsLUB (Set.range fun s : Finset I ↦ ∑ i ∈ s, f i (x.toFun i)) (desc f x) :=
  isLUB_coneSumEval (fun i ↦ (f i).toConeLinearMap)
    ⟨1, fun i ↦ (f i).coneNorm_toConeLinearMap_le⟩ x

/-- Precomposing `Order.ConeSum.desc f` with `Order.ConeSum.inj i` recovers `f i`. -/
@[simp] theorem desc_comp_inj {Q : Type v} [PositiveCone Q] (f : ∀ i : I, ConeHom (P i) Q)
    (i : I) : (desc f).comp (inj i) = f i :=
  ConeHom.ext fun y ↦ coneSumEval_inj (fun j ↦ (f j).toConeLinearMap)
    ⟨1, fun j ↦ (f j).coneNorm_toConeLinearMap_le⟩ i y

/-- Every `g : ConeLinearMap (ConeSum P) Q` is recovered by `coneSumEval` from its restrictions
`g.comp (inj i).toConeLinearMap`. -/
theorem coneSumEval_comp_inj {Q : Type v} [PositiveCone Q] (g : ConeLinearMap (ConeSum P) Q)
    (hgc : ∃ c : ℝ≥0, ∀ i : I, coneNorm (g.comp (inj i).toConeLinearMap) ≤ c)
    (x : ConeSum P) :
    coneSumEval (fun i ↦ g.comp (inj i).toConeLinearMap) hgc x = g x := by
  refine le_antisymm ((isLUB_coneSumEval (fun i ↦ g.comp (inj i).toConeLinearMap) hgc x).2 ?_) ?_
  · rintro _ ⟨s, rfl⟩
    calc ∑ i ∈ s, g (inj i (x.toFun i)) = g (∑ i ∈ s, inj i (x.toFun i)) :=
          (coneLinearMap_map_sum g s _).symm
      _ ≤ g x := g.monotone (finset_sum_inj_le s x)
  · have hg_lub := (isOmegaContinuous_cone_iff.mp g.omegaContinuous).2
      _ (fun _ _ hmn ↦ precone_sum_le_sum_of_subset _ (coneSumSupportSeq_mono x hmn))
      (IsOrderBounded.isConeBounded
        (isOrderBounded_iff.mpr ⟨x, by rintro _ ⟨n, rfl⟩; exact finset_sum_inj_le _ x⟩))
      x (isLUB_finset_sum_inj x)
    refine hg_lub.2 ?_
    rintro _ ⟨n, rfl⟩
    change g (∑ i ∈ coneSumSupportSeq x n, inj i (x.toFun i)) ≤
      coneSumEval (fun i ↦ g.comp (inj i).toConeLinearMap) hgc x
    rw [coneLinearMap_map_sum]
    exact (isLUB_coneSumEval (fun i ↦ g.comp (inj i).toConeLinearMap) hgc x).1
      ⟨coneSumSupportSeq x n, rfl⟩

/-- Uniqueness of morphisms out of `Order.ConeSum P`. -/
theorem eq_desc_of_comp_inj {Q : Type v} [PositiveCone Q] (f : ∀ i : I, ConeHom (P i) Q)
    {g : ConeHom (ConeSum P) Q} (hg : ∀ i : I, g.comp (inj i) = f i) : g = desc f := by
  refine ConeHom.ext fun x ↦ ?_
  have hgb : ∃ c : ℝ≥0, ∀ i : I,
      coneNorm (g.toConeLinearMap.comp (inj i).toConeLinearMap) ≤ c :=
    ⟨coneNorm g.toConeLinearMap, fun i ↦ ConeLinearMap.coneNorm_le_of_forall_unitBall fun y hy ↦ by
      calc coneNorm (g (inj i y)) ≤ coneNorm g.toConeLinearMap * coneNorm (inj i y) :=
          g.toConeLinearMap.coneNorm_apply_le _
        _ = coneNorm g.toConeLinearMap * coneNorm y := by rw [coneNorm_inj]
        _ ≤ coneNorm g.toConeLinearMap * 1 :=
          mul_le_mul_of_nonneg_left (mem_unitBall_iff.mp hy) zero_le
        _ = coneNorm g.toConeLinearMap := mul_one _⟩
  have h1 := coneSumEval_comp_inj g.toConeLinearMap hgb x
  change g.toConeLinearMap x = desc f x
  rw [← h1, desc_apply]
  refine (isLUB_coneSumEval _ hgb x).unique ?_
  have hrw : (fun s : Finset I ↦ ∑ i ∈ s, (g.toConeLinearMap.comp (inj i).toConeLinearMap)
      (x.toFun i)) =
      fun s : Finset I ↦ ∑ i ∈ s, (f i).toConeLinearMap (x.toFun i) := funext fun s ↦
    Finset.sum_congr rfl fun i _ ↦ by
      have hi : g.toConeLinearMap.comp (inj i).toConeLinearMap = (f i).toConeLinearMap :=
        congrArg ConeHom.toConeLinearMap (hg i)
      rw [hi]
  rw [hrw]
  exact isLUB_coneSumEval (fun i ↦ (f i).toConeLinearMap)
    ⟨1, fun i ↦ (f i).coneNorm_toConeLinearMap_le⟩ x

end Universal

end ConeSum

/-- Small coproducts exist in `Order.PositiveConeCat.{u}`, realized by `Order.ConeSum` and its
canonical injections `Order.ConeSum.inj`. -/
noncomputable instance PositiveConeCat.instHasCoproducts :
    HasCoproducts.{u} PositiveConeCat.{u} :=
  hasCoproducts_of_colimit_cofans
    (fun {I} F ↦ Cofan.mk (PositiveConeCat.of (ConeSum fun i : I ↦ (F i : Type u)))
      fun i ↦ PositiveConeCat.ofHom (P := F i)
        (Q := PositiveConeCat.of (ConeSum fun j : I ↦ (F j : Type u)))
        (ConeSum.inj (P := fun j : I ↦ (F j : Type u)) i))
    (fun {I} F ↦ Cofan.IsColimit.mk _
      (fun s ↦ PositiveConeCat.ofHom
        (P := PositiveConeCat.of (ConeSum fun j : I ↦ (F j : Type u)))
        (ConeSum.desc (P := fun j : I ↦ (F j : Type u)) fun i ↦ (s.inj i).hom))
      (fun s i ↦ PositiveConeCat.hom_ext fun y ↦ DFunLike.congr_fun
        (ConeSum.desc_comp_inj (P := fun j : I ↦ (F j : Type u)) (fun j ↦ (s.inj j).hom) i) y)
      (fun s _ hm ↦ PositiveConeCat.hom_ext fun x ↦ DFunLike.congr_fun
        (ConeSum.eq_desc_of_comp_inj (P := fun j : I ↦ (F j : Type u)) (fun j ↦ (s.inj j).hom)
          fun i ↦ congrArg PositiveConeCat.Hom.hom (hm i)) x))

/-! ### 5. Hom-Coproduct-Product Isomorphism (`ConeLinearMap (ConeSum P) Q ≅ ConePi ...`) -/

section HomCoproductProduct

private theorem coneLinearMap_comp_inj_norm_le {I : Type w} {P : I → Type u} {Q : Type v}
    [∀ i, PositiveCone (P i)] [PositiveCone Q] (g : ConeLinearMap (ConeSum P) Q) (i : I) :
    coneNorm (g.comp (ConeSum.inj i).toConeLinearMap) ≤ coneNorm g :=
  ConeLinearMap.coneNorm_le_of_forall_unitBall fun y hy ↦ by
    calc coneNorm (g (ConeSum.inj i y)) ≤ coneNorm g * coneNorm (ConeSum.inj i y) :=
        g.coneNorm_apply_le _
      _ = coneNorm g * coneNorm y := by rw [ConeSum.coneNorm_inj]
      _ ≤ coneNorm g * 1 := mul_le_mul_of_nonneg_left (mem_unitBall_iff.mp hy) zero_le
      _ = coneNorm g := mul_one _

/-- Forward morphism `ConeLinearMap (ConeSum P) Q → ConePi (fun i ↦ ConeLinearMap (P i) Q)`
sending `g` to the family `i ↦ g.comp (ConeSum.inj i).toConeLinearMap`. -/
@[expose] noncomputable def coneLinearMapSumToPi {I : Type w} (P : I → Type u) (Q : Type v)
    [∀ i, PositiveCone (P i)] [PositiveCone Q] :
    ConeHom (ConeLinearMap (ConeSum P) Q) (ConePi fun i ↦ ConeLinearMap (P i) Q) where
  toFun g := ConePi.mk' (fun i ↦ g.comp (ConeSum.inj i).toConeLinearMap)
    ⟨coneNorm g, fun i ↦ ConeLinearMap.coneNorm_le_of_forall_unitBall fun y hy ↦ by
      calc coneNorm (g (ConeSum.inj i y)) ≤ coneNorm g * coneNorm (ConeSum.inj i y) :=
          g.coneNorm_apply_le _
        _ = coneNorm g * coneNorm y := by rw [ConeSum.coneNorm_inj]
        _ ≤ coneNorm g * 1 := mul_le_mul_of_nonneg_left (mem_unitBall_iff.mp hy) zero_le
        _ = coneNorm g := mul_one _⟩
  map_add' _ _ := ConePi.ext (funext fun _ ↦ ConeLinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := ConePi.ext (funext fun _ ↦ ConeLinearMap.ext fun _ ↦ rfl)
  omegaContinuous' := by
    rw [isOmegaContinuous_cone_iff]
    refine ⟨fun _ _ hg i y ↦ hg _, fun u hu _ g hg ↦ ConePi.isLUB_iff.mpr fun i ↦ ?_⟩
    have hu_i : Monotone fun n ↦ (u n).comp (ConeSum.inj i).toConeLinearMap :=
      fun _ _ hmn y ↦ hu hmn _
    change IsLUB (Set.range fun n ↦ (u n).comp (ConeSum.inj i).toConeLinearMap)
      (g.comp (ConeSum.inj i).toConeLinearMap)
    rw [ConeLinearMap.isLUB_iff hu_i]
    intro y
    simpa [Function.comp_def] using (ConeLinearMap.isLUB_iff hu).mp hg (ConeSum.inj i y)
  coneNorm_le' g := (ConePi.coneNorm_le_iff _ _).mpr fun i ↦
    ConeLinearMap.coneNorm_le_of_forall_unitBall fun y hy ↦ by
      calc coneNorm (g (ConeSum.inj i y)) ≤ coneNorm g * coneNorm (ConeSum.inj i y) :=
          g.coneNorm_apply_le _
        _ = coneNorm g * coneNorm y := by rw [ConeSum.coneNorm_inj]
        _ ≤ coneNorm g * 1 := mul_le_mul_of_nonneg_left (mem_unitBall_iff.mp hy) zero_le
        _ = coneNorm g := mul_one _

/-- Evaluation of `Order.coneLinearMapSumToPi`. -/
@[simp] theorem coneLinearMapSumToPi_apply {I : Type w} (P : I → Type u) (Q : Type v)
    [∀ i, PositiveCone (P i)] [PositiveCone Q] (g : ConeLinearMap (ConeSum P) Q) (i : I) :
    (coneLinearMapSumToPi P Q g).toFun i = g.comp (ConeSum.inj i).toConeLinearMap := rfl

/-- Helper packaging a norm-bounded family `F : ConePi (fun i ↦ ConeLinearMap (P i) Q)` as a
`ConeLinearMap (ConeSum P) Q`. -/
@[expose] noncomputable def piToConeLinearMap {I : Type w} (P : I → Type u) (Q : Type v)
    [∀ i, PositiveCone (P i)] [PositiveCone Q]
    (F : ConePi fun i ↦ ConeLinearMap (P i) Q) : ConeLinearMap (ConeSum P) Q where
  toFun := coneSumEval F.toFun F.exists_norm_le
  map_add' := coneSumEval_add F.toFun F.exists_norm_le
  map_smul' := coneSumEval_smul F.toFun F.exists_norm_le
  omegaContinuous' := isOmegaContinuous_coneSumEval F.toFun F.exists_norm_le

/-- Evaluation of `Order.piToConeLinearMap`. -/
@[simp] theorem piToConeLinearMap_apply {I : Type w} (P : I → Type u) (Q : Type v)
    [∀ i, PositiveCone (P i)] [PositiveCone Q]
    (F : ConePi fun i ↦ ConeLinearMap (P i) Q) (x : ConeSum P) :
    piToConeLinearMap P Q F x = coneSumEval F.toFun F.exists_norm_le x := rfl

/-- Inverse morphism `ConePi (fun i ↦ ConeLinearMap (P i) Q) → ConeLinearMap (ConeSum P) Q`
sending `F` to `x ↦ coneSumEval F.toFun F.exists_norm_le x`. -/
@[expose] noncomputable def coneLinearMapPiToSum {I : Type w} (P : I → Type u) (Q : Type v)
    [∀ i, PositiveCone (P i)] [PositiveCone Q] :
    ConeHom (ConePi fun i ↦ ConeLinearMap (P i) Q) (ConeLinearMap (ConeSum P) Q) where
  toFun := piToConeLinearMap P Q
  map_add' F G := ConeLinearMap.ext fun x ↦
    coneSumEval_add_left F.toFun G.toFun F.exists_norm_le G.exists_norm_le _ x
  map_smul' a F := ConeLinearMap.ext fun x ↦
    coneSumEval_smul_left a F.toFun F.exists_norm_le _ x
  omegaContinuous' := by
    rw [isOmegaContinuous_cone_iff]
    refine ⟨fun F G hFG x ↦ coneSumEval_mono_left F.exists_norm_le G.exists_norm_le hFG x,
      fun U hU _ F hF ↦ ?_⟩
    have hU_mono : Monotone (piToConeLinearMap P Q ∘ U) := fun m n hmn x ↦
      coneSumEval_mono_left (U m).exists_norm_le (U n).exists_norm_le (hU hmn) x
    refine (ConeLinearMap.isLUB_iff hU_mono).mpr fun x ↦ ⟨by
      rintro _ ⟨n, rfl⟩
      exact coneSumEval_mono_left (U n).exists_norm_le F.exists_norm_le (hF.1 ⟨n, rfl⟩) x,
      fun w hw ↦ ?_⟩
    refine (isLUB_coneSumEval F.toFun F.exists_norm_le x).2 ?_
    rintro _ ⟨s, rfl⟩
    have hs_lub := isLUB_finset_sum_of_isLUB s (fun i n ↦ (U n).toFun i (x.toFun i))
      (fun i ↦ F.toFun i (x.toFun i)) (fun i _ _ _ hmn ↦ hU hmn i (x.toFun i)) fun i _ ↦
        (ConeLinearMap.isLUB_iff (fun _ _ hmn ↦ hU hmn i)).mp
          ((ConePi.isLUB_iff.mp hF) i) (x.toFun i)
    exact hs_lub.2 (by rintro _ ⟨n, rfl⟩; exact
      ((isLUB_coneSumEval (U n).toFun (U n).exists_norm_le x).1 ⟨s, rfl⟩).trans (hw ⟨n, rfl⟩))
  coneNorm_le' F := ConeLinearMap.coneNorm_le_of_forall_unitBall fun x hx ↦ by
    calc coneNorm (piToConeLinearMap P Q F x)
        ≤ coneNorm F * coneNorm x :=
          coneNorm_coneSumEval_le F.toFun F.exists_norm_le (ConePi.coneNorm_apply_le F) x
      _ ≤ coneNorm F * 1 := mul_le_mul_of_nonneg_left (mem_unitBall_iff.mp hx) zero_le
      _ = coneNorm F := mul_one _

/-- Evaluation of `Order.coneLinearMapPiToSum`. -/
@[simp] theorem coneLinearMapPiToSum_apply {I : Type w} (P : I → Type u) (Q : Type v)
    [∀ i, PositiveCone (P i)] [PositiveCone Q]
    (F : ConePi fun i ↦ ConeLinearMap (P i) Q) (x : ConeSum P) :
    coneLinearMapPiToSum P Q F x = coneSumEval F.toFun F.exists_norm_le x := rfl

/-- Left inverse identity: `coneLinearMapPiToSum (coneLinearMapSumToPi g) = g`. -/
@[simp] theorem coneLinearMapPiToSum_sumToPi {I : Type w} (P : I → Type u) (Q : Type v)
    [∀ i, PositiveCone (P i)] [PositiveCone Q] (g : ConeLinearMap (ConeSum P) Q) :
    coneLinearMapPiToSum P Q (coneLinearMapSumToPi P Q g) = g := by
  ext x
  rw [coneLinearMapPiToSum_apply]
  have h1 := isLUB_coneSumEval (coneLinearMapSumToPi P Q g).toFun
    (coneLinearMapSumToPi P Q g).exists_norm_le x
  have hrw : (fun s : Finset I ↦ ∑ i ∈ s, ((coneLinearMapSumToPi P Q g).toFun i) (x.toFun i)) =
      fun s : Finset I ↦ ∑ i ∈ s, (g.comp (ConeSum.inj i).toConeLinearMap) (x.toFun i) :=
    funext fun s ↦ Finset.sum_congr rfl fun i _ ↦ by rw [coneLinearMapSumToPi_apply]
  rw [hrw] at h1
  rw [← ConeSum.coneSumEval_comp_inj g ⟨coneNorm g, coneLinearMap_comp_inj_norm_le g⟩ x]
  exact h1.unique (isLUB_coneSumEval _ _ x)

/-- Right inverse identity: `coneLinearMapSumToPi (coneLinearMapPiToSum F) = F`. -/
@[simp] theorem coneLinearMapSumToPi_piToSum {I : Type w} (P : I → Type u) (Q : Type v)
    [∀ i, PositiveCone (P i)] [PositiveCone Q]
    (F : ConePi fun i ↦ ConeLinearMap (P i) Q) :
    coneLinearMapSumToPi P Q (coneLinearMapPiToSum P Q F) = F := by
  refine ConePi.ext (funext fun i ↦ ConeLinearMap.ext fun y ↦ ?_)
  change coneLinearMapPiToSum P Q F (ConeSum.inj i y) = F.toFun i y
  rw [coneLinearMapPiToSum_apply]
  exact coneSumEval_inj F.toFun F.exists_norm_le i y

/-- Categorical isomorphism `ConeLinearMap (ConeSum P) Q ≅ ConePi (fun i ↦ ConeLinearMap (P i) Q)`
in `Order.PositiveConeCat`. -/
noncomputable def coneLinearMapSumIsoPi {I : Type u} (P : I → Type u) (Q : Type u)
    [∀ i, PositiveCone (P i)] [PositiveCone Q] :
    PositiveConeCat.of (ConeLinearMap (ConeSum P) Q) ≅
      PositiveConeCat.of (ConePi fun i ↦ ConeLinearMap (P i) Q) where
  hom := PositiveConeCat.ofHom (coneLinearMapSumToPi P Q)
  inv := PositiveConeCat.ofHom (coneLinearMapPiToSum P Q)
  hom_inv_id := PositiveConeCat.hom_ext fun g ↦ coneLinearMapPiToSum_sumToPi P Q g
  inv_hom_id := PositiveConeCat.hom_ext fun F ↦ coneLinearMapSumToPi_piToSum P Q F

/-- Categorical isomorphism of dual cones `(ConeSum P)' ≅ ConePi (fun i ↦ ConeDual (P i))` in
`Order.PositiveConeCat`. -/
noncomputable def coneDualSumIsoPi {I : Type w} (P : I → Type u) [∀ i, PositiveCone (P i)] :
    PositiveConeCat.of (ConeDual (ConeSum P)) ≅
      PositiveConeCat.of (ConePi fun i ↦ ConeDual (P i)) where
  hom := PositiveConeCat.ofHom (coneLinearMapSumToPi P ℝ≥0)
  inv := PositiveConeCat.ofHom (coneLinearMapPiToSum P ℝ≥0)
  hom_inv_id := PositiveConeCat.hom_ext fun g ↦ coneLinearMapPiToSum_sumToPi P ℝ≥0 g
  inv_hom_id := PositiveConeCat.hom_ext fun F ↦ coneLinearMapSumToPi_piToSum P ℝ≥0 F

/-- Evaluation formula for the dual pairing on `Order.ConeSum P`:
`coneLinearMapPiToSum P ℝ≥0 x' x = ∑' i, x'.toFun i (x.toFun i)`. -/
theorem coneDualSum_apply {I : Type w} {P : I → Type u} [∀ i, PositiveCone (P i)]
    (x' : ConePi fun i ↦ ConeDual (P i)) (x : ConeSum P) :
    coneLinearMapPiToSum P ℝ≥0 x' x = ∑' i : I, x'.toFun i (x.toFun i) := by
  have hsum : Summable (fun i : I ↦ x'.toFun i (x.toFun i)) :=
    NNReal.summable_of_le (fun i ↦ (ConeLinearMap.coneNorm_apply_le _ _).trans
      (mul_le_mul_of_nonneg_right (ConePi.coneNorm_apply_le x' i) zero_le))
      (x.summable.mul_left (coneNorm x'))
  rw [coneLinearMapPiToSum_apply]
  exact (isLUB_coneSumEval x'.toFun x'.exists_norm_le x).unique (isLUB_hasSum' hsum.hasSum)

/-- Cauchy--Schwarz-style norm bound for the dual pairing on `Order.ConeSum P`. -/
theorem coneDualSum_apply_le {I : Type w} {P : I → Type u} [∀ i, PositiveCone (P i)]
    (x' : ConePi fun i ↦ ConeDual (P i)) (x : ConeSum P) :
    coneLinearMapPiToSum P ℝ≥0 x' x ≤ coneNorm x' * coneNorm x := by
  simpa only [coneNorm_nnreal, coneLinearMapPiToSum_apply] using
    coneNorm_coneSumEval_le x'.toFun x'.exists_norm_le (ConePi.coneNorm_apply_le x') x

end HomCoproductProduct

/-! ### 6. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness: the diagonal element `(ULiftCone.up 1, ULiftCone.up 1)` defines a
nonzero norm-`1` element in the equalizer of `fstHom` and `sndHom` on
`ConeProd unitCone.{u} unitCone.{u}`. -/
theorem coneEqualizer_prod_unitCone_one_ne_zero :
    (⟨⟨ULiftCone.up (1 : ℝ≥0), ULiftCone.up (1 : ℝ≥0)⟩, rfl⟩ :
      ConeEqualizer (ConeProd.fstHom : ConeHom (ConeProd unitCone.{u} unitCone.{u}) unitCone.{u})
        ConeProd.sndHom) ≠ 0 ∧
      coneNorm (⟨⟨ULiftCone.up (1 : ℝ≥0), ULiftCone.up (1 : ℝ≥0)⟩, rfl⟩ :
        ConeEqualizer
          (ConeProd.fstHom : ConeHom (ConeProd unitCone.{u} unitCone.{u}) unitCone.{u})
          ConeProd.sndHom) = 1 := by
  refine ⟨fun h ↦ unitCone_one_ne_zero (congrArg (fun z ↦ z.val.fst) h), ?_⟩
  rw [ConeEqualizer.coneNorm_eq, ConeProd.coneNorm_eq]
  change max (coneNorm (ULiftCone.up (1 : ℝ≥0) : unitCone.{u}))
      (coneNorm (ULiftCone.up (1 : ℝ≥0) : unitCone.{u})) = 1
  rw [coneNorm_unitCone_one, max_self]

/-- Non-vacuity witness: the two-term family `(1, 2)` in `ConeSum Bool (fun _ ↦ unitCone.{u})` is
nonzero and has `ℓ¹` cone norm `3`. -/
theorem coneSum_bool_unitCone_ne_zero :
    (ConeSum.mk' (fun b : Bool ↦ (ULiftCone.up (if b then (1 : ℝ≥0) else 2) : unitCone.{u}))
      Summable.of_finite) ≠ 0 ∧
      coneNorm (ConeSum.mk' (fun b : Bool ↦
        (ULiftCone.up (if b then (1 : ℝ≥0) else 2) : unitCone.{u})) Summable.of_finite) = 3 := by
  refine ⟨fun h ↦ unitCone_one_ne_zero (congrFun (congrArg ConeSum.toFun h) true), ?_⟩
  rw [ConeSum.coneNorm_def]
  change ∑' b : Bool, (if b then (1 : ℝ≥0) else 2) = 3
  rw [tsum_bool]; norm_num

end Order
