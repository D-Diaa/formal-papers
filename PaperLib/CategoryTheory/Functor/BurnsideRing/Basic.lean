module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Set
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.FinCategory.Basic
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Atoms
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.CategoryTheory.GrothendieckGroup.Presentation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Limits.FintypeCat
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Finite Category Sets (`CSet`) and Simple/Indecomposable Decompositions

This module develops the category of finite functorial sets (`CSet C`) over a small category `C`,
including subfunctors, sums, products, finite indexed coproducts, representables, support and
cardinality invariants, simple and indecomposable objects, congruences, quotients, and finiteness
of isomorphism classes of simple `CSet`s when `C` is finite.

## Main declarations

* `PaperLib.CategoryTheory.CSet`, `PaperLib.CategoryTheory.SubCSet`,
  `PaperLib.CategoryTheory.SubCSet.toCSet`,
  `PaperLib.CategoryTheory.SubCSet.incl`, `PaperLib.CategoryTheory.SubCSet.range`,
  `PaperLib.CategoryTheory.SubCSet.toRange`,
  `PaperLib.CategoryTheory.finite_subCSet`.
* `PaperLib.CategoryTheory.emptyCSet`, `PaperLib.CategoryTheory.unitCSet`,
  `PaperLib.CategoryTheory.sumCSet`,
  `PaperLib.CategoryTheory.prodCSet`, `PaperLib.CategoryTheory.sigmaCSet`,
  `PaperLib.CategoryTheory.homCSet`.
* `PaperLib.CategoryTheory.CSet.Nonempty`, `PaperLib.CategoryTheory.CSet.IsEmpty`,
  `PaperLib.CategoryTheory.csetSupport`,
  `PaperLib.CategoryTheory.csetOrder`.
* `PaperLib.CategoryTheory.generatedSubCSet`, `PaperLib.CategoryTheory.IsSimpleCSet`,
  `PaperLib.CategoryTheory.isSimpleCSet_iff_isSimpleOrder`,
  `PaperLib.CategoryTheory.IsIndecomposableCSet`,
  `PaperLib.CategoryTheory.IsSimpleCSet.to_isIndecomposableCSet`,
  `PaperLib.CategoryTheory.IsIndecomposableCSet.homSumEquiv`,
  `PaperLib.CategoryTheory.exists_iso_sigma_indecomposable`,
  `PaperLib.CategoryTheory.isIndecomposableCSet_iff_transitive_of_isGroupoid`.
* `PaperLib.CategoryTheory.app_surjective_of_isSimpleCSet`,
  `PaperLib.CategoryTheory.csetOrder_le_of_hom_of_isSimpleCSet`,
  `PaperLib.CategoryTheory.isIso_of_hom_of_csetOrder_eq`,
  `PaperLib.CategoryTheory.homCSet_map_surjective_of_isSimpleCSet`.
* `PaperLib.CategoryTheory.CSetCongruence`, `PaperLib.CategoryTheory.quotientCSet`,
  `PaperLib.CategoryTheory.quotientMk`,
  `PaperLib.CategoryTheory.quotientLift`, `PaperLib.CategoryTheory.quotientCSet_universal_property`,
  `PaperLib.CategoryTheory.kerCongruence`, `PaperLib.CategoryTheory.quotientKerIsoRange`,
  `PaperLib.CategoryTheory.pointStabilizerCongruence`, `PaperLib.CategoryTheory.quotientHomCSetIso`,
  `PaperLib.CategoryTheory.isSimpleCSet_quotientHomCSet_iff`.
* `PaperLib.CategoryTheory.essentiallySmall_cset`, `PaperLib.CategoryTheory.SimpleCSet`,
  `PaperLib.CategoryTheory.essentiallySmall_simpleCSet`, `PaperLib.CategoryTheory.SimpleCSetCode`,
  `PaperLib.CategoryTheory.simpleCode`, `PaperLib.CategoryTheory.finite_simpleCSetCode`.
-/

open CategoryTheory

public section

namespace PaperLib.CategoryTheory

universe u

section SubCSet

/-- A finite `C`-set on a small category `C` is a covariant functor `C ⥤ FintypeCat.{u}`. -/
abbrev CSet (C : Type u) [SmallCategory C] := C ⥤ FintypeCat.{u}

/-- A sub-`C`-set of `Ω : CSet C` is a subfunctor of the underlying type-valued functor. -/
abbrev SubCSet {C : Type u} [SmallCategory C] (Ω : CSet C) := Subfunctor (Ω ⋙ FintypeCat.incl)

variable {C : Type u} [SmallCategory C]

/-- View a sub-`C`-set `U : SubCSet Ω` as a `CSet C`. -/
@[expose] def SubCSet.toCSet {Ω : CSet C} (U : SubCSet Ω) : CSet C where
  obj x := FintypeCat.of {a : Ω.obj x // a ∈ U.obj x}
  map f := FintypeCat.homMk (fun a => ⟨Ω.map f a.1, U.map f a.2⟩)
@[simp] lemma SubCSet.toCSet_obj {Ω : CSet C} (U : SubCSet Ω) (x : C) :
    U.toCSet.obj x = FintypeCat.of {a : Ω.obj x // a ∈ U.obj x} := by rfl
lemma SubCSet.toCSet_map {Ω : CSet C} (U : SubCSet Ω) {x y : C} (f : x ⟶ y)
    (a : {a : Ω.obj x // a ∈ U.obj x}) :
    (U.toCSet.map f a : {b : Ω.obj y // b ∈ U.obj y}) = ⟨Ω.map f a.1, U.map f a.2⟩ := by rfl
/-- The canonical inclusion morphism `U.toCSet ⟶ Ω` of a sub-`C`-set. -/
@[expose] def SubCSet.incl {Ω : CSet C} (U : SubCSet Ω) : U.toCSet ⟶ Ω where
  app _ := FintypeCat.homMk Subtype.val
  naturality _ _ _ := rfl
lemma SubCSet.incl_app {Ω : CSet C} (U : SubCSet Ω) (x : C)
    (a : {a : Ω.obj x // a ∈ U.obj x}) : U.incl.app x a = a.1 := by rfl
instance SubCSet.mono_incl {Ω : CSet C} (U : SubCSet Ω) : Mono U.incl where
  right_cancellation _ _ eq := by
    ext x z; exact Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app eq x) z)
/-- The canonical inclusion `U.toCSet ⟶ V.toCSet` whenever `U ≤ V`. -/
@[expose] def SubCSet.homOfLe {Ω : CSet C} {U V : SubCSet Ω} (h : U ≤ V) : U.toCSet ⟶ V.toCSet where
  app _ := FintypeCat.homMk (fun a => ⟨a.1, h _ a.2⟩)
  naturality _ _ _ := rfl
lemma SubCSet.homOfLe_app {Ω : CSet C} {U V : SubCSet Ω} (h : U ≤ V) (x : C)
    (a : {a : Ω.obj x // a ∈ U.obj x}) : (SubCSet.homOfLe h).app x a = ⟨a.1, h _ a.2⟩ := by rfl
@[reassoc (attr := simp)] lemma SubCSet.homOfLe_incl {Ω : CSet C} {U V : SubCSet Ω} (h : U ≤ V) :
    SubCSet.homOfLe h ≫ V.incl = U.incl := by rfl
instance SubCSet.mono_homOfLe {Ω : CSet C} {U V : SubCSet Ω} (h : U ≤ V) :
    Mono (SubCSet.homOfLe h) := mono_of_mono_fac (SubCSet.homOfLe_incl h)
/-- The canonical isomorphism `(⊤ : SubCSet Ω).toCSet ≅ Ω`. -/
@[expose] def SubCSet.topIso (Ω : CSet C) : (⊤ : SubCSet Ω).toCSet ≅ Ω where
  hom := (⊤ : SubCSet Ω).incl
  inv := { app := fun _ => FintypeCat.homMk (fun a => ⟨a, trivial⟩)
           naturality := fun _ _ _ => rfl }
@[simp] lemma SubCSet.topIso_hom (Ω : CSet C) :
    (SubCSet.topIso Ω).hom = (⊤ : SubCSet Ω).incl := by rfl
lemma SubCSet.topIso_inv_app (Ω : CSet C) (x : C) (a : Ω.obj x) :
    (SubCSet.topIso Ω).inv.app x a = (⟨a, trivial⟩ : (⊤ : SubCSet Ω).obj x) := by rfl
/-- The image sub-`C`-set `SubCSet.range η : SubCSet Λ` of a morphism `η : Ω ⟶ Λ`. -/
@[expose] def SubCSet.range {Ω Λ : CSet C} (η : Ω ⟶ Λ) : SubCSet Λ where
  obj x := Set.range (η.app x)
  map {x y} f := by rintro _ ⟨a, rfl⟩; exact ⟨Ω.map f a, NatTrans.naturality_apply η f a⟩
@[simp] lemma SubCSet.range_obj {Ω Λ : CSet C} (η : Ω ⟶ Λ) (x : C) :
    (SubCSet.range η).obj x = Set.range (η.app x) := by rfl
@[simp] lemma SubCSet.range_incl {Ω : CSet C} (U : SubCSet Ω) : SubCSet.range U.incl = U := by
  ext x a; exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩
/-- The corestriction `Ω ⟶ (SubCSet.range η).toCSet` of a morphism `η : Ω ⟶ Λ` onto its range. -/
@[expose] def SubCSet.toRange {Ω Λ : CSet C} (η : Ω ⟶ Λ) : Ω ⟶ (SubCSet.range η).toCSet where
  app x := FintypeCat.homMk (fun a => ⟨η.app x a, ⟨a, rfl⟩⟩)
  naturality x y f := by ext a; exact Subtype.ext (NatTrans.naturality_apply η f a)
lemma SubCSet.toRange_app {Ω Λ : CSet C} (η : Ω ⟶ Λ) (x : C) (a : Ω.obj x) :
    (SubCSet.toRange η).app x a = (⟨η.app x a, ⟨a, rfl⟩⟩ : (SubCSet.range η).obj x) := by rfl
@[reassoc (attr := simp)] lemma SubCSet.toRange_incl {Ω Λ : CSet C} (η : Ω ⟶ Λ) :
    SubCSet.toRange η ≫ (SubCSet.range η).incl = η := by rfl
instance SubCSet.epi_toRange {Ω Λ : CSet C} (η : Ω ⟶ Λ) : Epi (SubCSet.toRange η) where
  left_cancellation _ _ eq := by
    ext x ⟨b, a, rfl⟩; exact ConcreteCategory.congr_hom (NatTrans.congr_app eq x) a
instance SubCSet.isIso_toRange {Ω Λ : CSet C} (η : Ω ⟶ Λ) [Mono η] : IsIso (SubCSet.toRange η) := by
  have hmono : Mono (SubCSet.toRange η) := mono_of_mono_fac (SubCSet.toRange_incl η)
  rw [NatTrans.isIso_iff_isIso_app]; intro x; rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(ConcreteCategory.mono_iff_injective_of_preservesPullback _).mp inferInstance, ?_⟩
  rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩
/-- When `C` is a finite category, every `Ω : CSet C` has finitely many sub-`C`-sets. -/
theorem finite_subCSet [FinCategory C] (Ω : CSet C) : Finite (SubCSet Ω) := by
  let f : SubCSet Ω → ∀ x : C, Ω.obj x → Prop := fun U x a => a ∈ U.obj x
  have hfin : Finite (∀ x : C, Ω.obj x → Prop) := inferInstance
  exact Finite.of_injective f fun _ _ h => by ext x a; exact iff_of_eq (congr_fun (congr_fun h x) a)
end SubCSet

section Constructors

/-- The initial (empty) `CSet C`. -/
@[expose] def emptyCSet (C : Type u) [SmallCategory C] : CSet C where
  obj _ := FintypeCat.of PEmpty.{u + 1}
  map _ := FintypeCat.homMk PEmpty.elim
/-- The terminal (singleton) `CSet C`. -/
@[expose] def unitCSet (C : Type u) [SmallCategory C] : CSet C where
  obj _ := FintypeCat.of PUnit.{u + 1}
  map _ := FintypeCat.homMk id
variable {C : Type u} [SmallCategory C]
@[simp] lemma emptyCSet_obj (x : C) : (emptyCSet C).obj x = FintypeCat.of PEmpty.{u + 1} := by rfl
/-- The unique morphism from `emptyCSet C` to any `Ω : CSet C`. -/
@[expose] def emptyCSet.from (Ω : CSet C) : emptyCSet C ⟶ Ω where
  app _ := FintypeCat.homMk PEmpty.elim
  naturality _ _ _ := by ext a; exact PEmpty.elim a
@[ext] lemma emptyCSet.hom_ext {Ω : CSet C} (f g : emptyCSet C ⟶ Ω) : f = g := by
  ext x a; exact PEmpty.elim a
instance emptyCSet.uniqueHom (Ω : CSet C) : Unique (emptyCSet C ⟶ Ω) :=
  ⟨⟨emptyCSet.from Ω⟩, fun f => emptyCSet.hom_ext f _⟩
@[simp] lemma unitCSet_obj (x : C) : (unitCSet C).obj x = FintypeCat.of PUnit.{u + 1} := by rfl
lemma unitCSet_map {x y : C} (f : x ⟶ y) (a : PUnit.{u + 1}) :
    (unitCSet C).map f a = a := by rfl
/-- The unique morphism from any `Ω : CSet C` to `unitCSet C`. -/
@[expose] def unitCSet.to (Ω : CSet C) : Ω ⟶ unitCSet C where
  app _ := FintypeCat.homMk (fun _ => PUnit.unit)
lemma unitCSet.to_app (Ω : CSet C) (x : C) (a : Ω.obj x) :
    (unitCSet.to Ω).app x a = PUnit.unit := by rfl
/-- Any two morphisms into `unitCSet C` are equal. -/
@[ext] theorem unitCSet.hom_ext {Ω : CSet C} (f g : Ω ⟶ unitCSet C) : f = g := by ext x a; rfl
instance unitCSet.uniqueHom (Ω : CSet C) : Unique (Ω ⟶ unitCSet C) :=
  ⟨⟨unitCSet.to Ω⟩, fun f => unitCSet.hom_ext f _⟩
/-- The binary coproduct (disjoint union) `sumCSet Ω Λ` of two `C`-sets. -/
@[expose] def sumCSet (Ω Λ : CSet C) : CSet C where
  obj x := FintypeCat.of (Ω.obj x ⊕ Λ.obj x)
  map f := FintypeCat.homMk (Sum.map (Ω.map f) (Λ.map f))
  map_id x := by
    ext (a | b) <;> (rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl)
  map_comp f g := by ext (a | b) <;> (rw [Functor.map_comp, Functor.map_comp]; rfl)
@[simp] lemma sumCSet_obj (Ω Λ : CSet C) (x : C) :
    (sumCSet Ω Λ).obj x = FintypeCat.of (Ω.obj x ⊕ Λ.obj x) := by rfl
lemma sumCSet_map_inl (Ω Λ : CSet C) {x y : C} (f : x ⟶ y) (a : Ω.obj x) :
    (sumCSet Ω Λ).map f (Sum.inl a : Ω.obj x ⊕ Λ.obj x) = Sum.inl (Ω.map f a) := by rfl
lemma sumCSet_map_inr (Ω Λ : CSet C) {x y : C} (f : x ⟶ y) (b : Λ.obj x) :
    (sumCSet Ω Λ).map f (Sum.inr b : Ω.obj x ⊕ Λ.obj x) = Sum.inr (Λ.map f b) := by rfl
/-- Left coproduct injection `Ω ⟶ sumCSet Ω Λ`. -/
@[expose] def sumCSet.inl (Ω Λ : CSet C) : Ω ⟶ sumCSet Ω Λ where
  app _ := FintypeCat.homMk Sum.inl
  naturality _ _ _ := rfl
/-- Right coproduct injection `Λ ⟶ sumCSet Ω Λ`. -/
@[expose] def sumCSet.inr (Ω Λ : CSet C) : Λ ⟶ sumCSet Ω Λ where
  app _ := FintypeCat.homMk Sum.inr
  naturality _ _ _ := rfl
lemma sumCSet.inl_app (Ω Λ : CSet C) (x : C) (a : Ω.obj x) :
    (sumCSet.inl Ω Λ).app x a = Sum.inl a := by rfl
lemma sumCSet.inr_app (Ω Λ : CSet C) (x : C) (b : Λ.obj x) :
    (sumCSet.inr Ω Λ).app x b = Sum.inr b := by rfl
instance sumCSet.mono_inl (Ω Λ : CSet C) : Mono (sumCSet.inl Ω Λ) where
  right_cancellation _ _ eq := by
    ext x z; exact Sum.inl.inj (ConcreteCategory.congr_hom (NatTrans.congr_app eq x) z)
instance sumCSet.mono_inr (Ω Λ : CSet C) : Mono (sumCSet.inr Ω Λ) where
  right_cancellation _ _ eq := by
    ext x z; exact Sum.inr.inj (ConcreteCategory.congr_hom (NatTrans.congr_app eq x) z)
/-- Coproduct eliminator `sumCSet Ω Λ ⟶ Γ` from a pair of morphisms `Ω ⟶ Γ` and `Λ ⟶ Γ`. -/
@[expose] def sumCSet.desc {Ω Λ Γ : CSet C} (f : Ω ⟶ Γ) (g : Λ ⟶ Γ) : sumCSet Ω Λ ⟶ Γ where
  app x := FintypeCat.homMk (Sum.elim (f.app x) (g.app x))
  naturality _ _ α := by
    ext (a | b) <;> [exact NatTrans.naturality_apply f α a; exact NatTrans.naturality_apply g α b]
@[reassoc (attr := simp)] lemma sumCSet.desc_inl {Ω Λ Γ : CSet C} (f : Ω ⟶ Γ) (g : Λ ⟶ Γ) :
    sumCSet.inl Ω Λ ≫ sumCSet.desc f g = f := by rfl
@[reassoc (attr := simp)] lemma sumCSet.desc_inr {Ω Λ Γ : CSet C} (f : Ω ⟶ Γ) (g : Λ ⟶ Γ) :
    sumCSet.inr Ω Λ ≫ sumCSet.desc f g = g := by rfl
lemma sumCSet.desc_app_inl {Ω Λ Γ : CSet C} (f : Ω ⟶ Γ) (g : Λ ⟶ Γ) (x : C)
    (a : Ω.obj x) : (sumCSet.desc f g).app x (Sum.inl a : Ω.obj x ⊕ Λ.obj x) = f.app x a := by rfl
lemma sumCSet.desc_app_inr {Ω Λ Γ : CSet C} (f : Ω ⟶ Γ) (g : Λ ⟶ Γ) (x : C)
    (b : Λ.obj x) : (sumCSet.desc f g).app x (Sum.inr b : Ω.obj x ⊕ Λ.obj x) = g.app x b := by rfl
/-- Extensionality for morphisms out of `sumCSet Ω Λ`. -/
lemma sumCSet.hom_ext {Ω Λ Γ : CSet C} {u v : sumCSet Ω Λ ⟶ Γ}
    (hl : sumCSet.inl Ω Λ ≫ u = sumCSet.inl Ω Λ ≫ v)
    (hr : sumCSet.inr Ω Λ ≫ u = sumCSet.inr Ω Λ ≫ v) : u = v := by
  ext x (a | b)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hl x) a
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hr x) b
/-- Universal property equivalence `(sumCSet Ω Λ ⟶ Γ) ≃ (Ω ⟶ Γ) × (Λ ⟶ Γ)`. -/
def sumCSet.homEquiv (Ω Λ Γ : CSet C) : (sumCSet Ω Λ ⟶ Γ) ≃ (Ω ⟶ Γ) × (Λ ⟶ Γ) where
  toFun u := (sumCSet.inl Ω Λ ≫ u, sumCSet.inr Ω Λ ≫ u)
  invFun p := sumCSet.desc p.1 p.2
  left_inv _ := sumCSet.hom_ext rfl rfl
  right_inv _ := Prod.ext rfl rfl
@[simp] lemma sumCSet.homEquiv_apply (Ω Λ Γ : CSet C) (u : sumCSet Ω Λ ⟶ Γ) :
    sumCSet.homEquiv Ω Λ Γ u = (sumCSet.inl Ω Λ ≫ u, sumCSet.inr Ω Λ ≫ u) := by rfl
@[simp] lemma sumCSet.homEquiv_symm_apply (Ω Λ Γ : CSet C) (p : (Ω ⟶ Γ) × (Λ ⟶ Γ)) :
    (sumCSet.homEquiv Ω Λ Γ).symm p = sumCSet.desc p.1 p.2 := by rfl
/-- Commutativity isomorphism `sumCSet Ω Λ ≅ sumCSet Λ Ω`. -/
def sumCSet.comm (Ω Λ : CSet C) : sumCSet Ω Λ ≅ sumCSet Λ Ω where
  hom := sumCSet.desc (sumCSet.inr Λ Ω) (sumCSet.inl Λ Ω)
  inv := sumCSet.desc (sumCSet.inr Ω Λ) (sumCSet.inl Ω Λ)
  hom_inv_id := sumCSet.hom_ext rfl rfl
  inv_hom_id := sumCSet.hom_ext rfl rfl
lemma sumCSet.comm_hom_app (Ω Λ : CSet C) (x : C) (s : Ω.obj x ⊕ Λ.obj x) :
    (sumCSet.comm Ω Λ).hom.app x s = Sum.swap s := by rcases s with _ | _ <;> rfl
lemma sumCSet.comm_inv_app (Ω Λ : CSet C) (x : C) (s : Λ.obj x ⊕ Ω.obj x) :
    (sumCSet.comm Ω Λ).inv.app x s = Sum.swap s := by rcases s with _ | _ <;> rfl
/-- Associativity isomorphism `sumCSet (sumCSet Ω Λ) Γ ≅ sumCSet Ω (sumCSet Λ Γ)`. -/
def sumCSet.assoc (Ω Λ Γ : CSet C) : sumCSet (sumCSet Ω Λ) Γ ≅ sumCSet Ω (sumCSet Λ Γ) where
  hom := sumCSet.desc (sumCSet.desc (sumCSet.inl Ω _) (sumCSet.inl Λ Γ ≫ sumCSet.inr Ω _))
    (sumCSet.inr Λ Γ ≫ sumCSet.inr Ω _)
  inv := sumCSet.desc (sumCSet.inl Ω Λ ≫ sumCSet.inl _ Γ)
    (sumCSet.desc (sumCSet.inr Ω Λ ≫ sumCSet.inl _ Γ) (sumCSet.inr _ Γ))
  hom_inv_id := sumCSet.hom_ext (sumCSet.hom_ext rfl rfl) rfl
  inv_hom_id := sumCSet.hom_ext rfl (sumCSet.hom_ext rfl rfl)
lemma sumCSet.assoc_hom_app (Ω Λ Γ : CSet C) (x : C) (s : (Ω.obj x ⊕ Λ.obj x) ⊕ Γ.obj x) :
    (sumCSet.assoc Ω Λ Γ).hom.app x s = Equiv.sumAssoc _ _ _ s := by
  rcases s with (_ | _) | _ <;> rfl
lemma sumCSet.assoc_inv_app (Ω Λ Γ : CSet C) (x : C) (s : Ω.obj x ⊕ (Λ.obj x ⊕ Γ.obj x)) :
    (sumCSet.assoc Ω Λ Γ).inv.app x s = (Equiv.sumAssoc _ _ _).symm s := by
  rcases s with _ | (_ | _) <;> rfl
/-- Left identity isomorphism `sumCSet (emptyCSet C) Ω ≅ Ω`. -/
def sumCSet.emptyLeft (Ω : CSet C) : sumCSet (emptyCSet C) Ω ≅ Ω where
  hom := sumCSet.desc (emptyCSet.from Ω) (𝟙 Ω)
  inv := sumCSet.inr (emptyCSet C) Ω
  hom_inv_id := sumCSet.hom_ext (emptyCSet.hom_ext _ _) rfl
  inv_hom_id := rfl
lemma sumCSet.emptyLeft_hom_app (Ω : CSet C) (x : C) (s : PEmpty.{u + 1} ⊕ Ω.obj x) :
    (sumCSet.emptyLeft Ω).hom.app x s = Equiv.emptySum PEmpty (Ω.obj x) s := by
  rcases s with a | _ <;> [exact PEmpty.elim a; rfl]
lemma sumCSet.emptyLeft_inv_app (Ω : CSet C) (x : C) (b : Ω.obj x) :
    (sumCSet.emptyLeft Ω).inv.app x b = Sum.inr b := by rfl
/-- Right identity isomorphism `sumCSet Ω (emptyCSet C) ≅ Ω`. -/
def sumCSet.emptyRight (Ω : CSet C) : sumCSet Ω (emptyCSet C) ≅ Ω where
  hom := sumCSet.desc (𝟙 Ω) (emptyCSet.from Ω)
  inv := sumCSet.inl Ω (emptyCSet C)
  hom_inv_id := sumCSet.hom_ext rfl (emptyCSet.hom_ext _ _)
  inv_hom_id := rfl
lemma sumCSet.emptyRight_hom_app (Ω : CSet C) (x : C) (s : Ω.obj x ⊕ PEmpty.{u + 1}) :
    (sumCSet.emptyRight Ω).hom.app x s = Equiv.sumEmpty (Ω.obj x) PEmpty s := by
  rcases s with _ | b <;> [rfl; exact PEmpty.elim b]
lemma sumCSet.emptyRight_inv_app (Ω : CSet C) (x : C) (a : Ω.obj x) :
    (sumCSet.emptyRight Ω).inv.app x a = Sum.inl a := by rfl
/-- The binary product `prodCSet Ω Λ` of two `C`-sets. -/
@[expose] def prodCSet (Ω Λ : CSet C) : CSet C where
  obj x := FintypeCat.of (Ω.obj x × Λ.obj x)
  map f := FintypeCat.homMk (fun p => (Ω.map f p.1, Λ.map f p.2))
@[simp] lemma prodCSet_obj (Ω Λ : CSet C) (x : C) :
    (prodCSet Ω Λ).obj x = FintypeCat.of (Ω.obj x × Λ.obj x) := by rfl
lemma prodCSet_map (Ω Λ : CSet C) {x y : C} (f : x ⟶ y) (p : Ω.obj x × Λ.obj x) :
    (prodCSet Ω Λ).map f p = (Ω.map f p.1, Λ.map f p.2) := by rfl

/-- First product projection `prodCSet Ω Λ ⟶ Ω`. -/
@[expose] def prodCSet.fst (Ω Λ : CSet C) : prodCSet Ω Λ ⟶ Ω where
  app _ := FintypeCat.homMk (fun p => p.1)
  naturality _ _ _ := rfl

/-- Second product projection `prodCSet Ω Λ ⟶ Λ`. -/
@[expose] def prodCSet.snd (Ω Λ : CSet C) : prodCSet Ω Λ ⟶ Λ where
  app _ := FintypeCat.homMk (fun p => p.2)
  naturality _ _ _ := rfl
lemma prodCSet.fst_app (Ω Λ : CSet C) (x : C) (p : Ω.obj x × Λ.obj x) :
    (prodCSet.fst Ω Λ).app x p = p.1 := by rfl
lemma prodCSet.snd_app (Ω Λ : CSet C) (x : C) (p : Ω.obj x × Λ.obj x) :
    (prodCSet.snd Ω Λ).app x p = p.2 := by rfl

/-- Product pairing `Γ ⟶ prodCSet Ω Λ` from a pair of morphisms `Γ ⟶ Ω` and `Γ ⟶ Λ`. -/
@[expose] def prodCSet.lift {Γ Ω Λ : CSet C} (f : Γ ⟶ Ω) (g : Γ ⟶ Λ) : Γ ⟶ prodCSet Ω Λ where
  app x := FintypeCat.homMk (fun c => (f.app x c, g.app x c))
  naturality x y α := by
    ext c; exact Prod.ext (NatTrans.naturality_apply f α c) (NatTrans.naturality_apply g α c)
@[reassoc (attr := simp)] lemma prodCSet.lift_fst {Γ Ω Λ : CSet C} (f : Γ ⟶ Ω) (g : Γ ⟶ Λ) :
    prodCSet.lift f g ≫ prodCSet.fst Ω Λ = f := by rfl
@[reassoc (attr := simp)] lemma prodCSet.lift_snd {Γ Ω Λ : CSet C} (f : Γ ⟶ Ω) (g : Γ ⟶ Λ) :
    prodCSet.lift f g ≫ prodCSet.snd Ω Λ = g := by rfl
lemma prodCSet.lift_app {Γ Ω Λ : CSet C} (f : Γ ⟶ Ω) (g : Γ ⟶ Λ) (x : C)
    (c : Γ.obj x) : (prodCSet.lift f g).app x c = (f.app x c, g.app x c) := by rfl

/-- Extensionality for morphisms into `prodCSet Ω Λ`. -/
lemma prodCSet.hom_ext {Γ Ω Λ : CSet C} {u v : Γ ⟶ prodCSet Ω Λ}
    (hfst : u ≫ prodCSet.fst Ω Λ = v ≫ prodCSet.fst Ω Λ)
    (hsnd : u ≫ prodCSet.snd Ω Λ = v ≫ prodCSet.snd Ω Λ) : u = v := by
  ext x c
  exact Prod.ext (ConcreteCategory.congr_hom (NatTrans.congr_app hfst x) c)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hsnd x) c)

/-- Universal property equivalence `(Γ ⟶ prodCSet Ω Λ) ≃ (Γ ⟶ Ω) × (Γ ⟶ Λ)`. -/
def prodCSet.homEquiv (Γ Ω Λ : CSet C) : (Γ ⟶ prodCSet Ω Λ) ≃ (Γ ⟶ Ω) × (Γ ⟶ Λ) where
  toFun u := (u ≫ prodCSet.fst Ω Λ, u ≫ prodCSet.snd Ω Λ)
  invFun p := prodCSet.lift p.1 p.2
  left_inv _ := prodCSet.hom_ext rfl rfl
  right_inv _ := Prod.ext rfl rfl
@[simp] lemma prodCSet.homEquiv_apply (Γ Ω Λ : CSet C) (u : Γ ⟶ prodCSet Ω Λ) :
    prodCSet.homEquiv Γ Ω Λ u = (u ≫ prodCSet.fst Ω Λ, u ≫ prodCSet.snd Ω Λ) := by rfl
@[simp] lemma prodCSet.homEquiv_symm_apply (Γ Ω Λ : CSet C) (p : (Γ ⟶ Ω) × (Γ ⟶ Λ)) :
    (prodCSet.homEquiv Γ Ω Λ).symm p = prodCSet.lift p.1 p.2 := by rfl

/-- Commutativity isomorphism `prodCSet Ω Λ ≅ prodCSet Λ Ω`. -/
def prodCSet.comm (Ω Λ : CSet C) : prodCSet Ω Λ ≅ prodCSet Λ Ω where
  hom := prodCSet.lift (prodCSet.snd Ω Λ) (prodCSet.fst Ω Λ)
  inv := prodCSet.lift (prodCSet.snd Λ Ω) (prodCSet.fst Λ Ω)
  hom_inv_id := prodCSet.hom_ext rfl rfl
  inv_hom_id := prodCSet.hom_ext rfl rfl
lemma prodCSet.comm_hom_app (Ω Λ : CSet C) (x : C) (p : Ω.obj x × Λ.obj x) :
    (prodCSet.comm Ω Λ).hom.app x p = (p.2, p.1) := by rfl
lemma prodCSet.comm_inv_app (Ω Λ : CSet C) (x : C) (p : Λ.obj x × Ω.obj x) :
    (prodCSet.comm Ω Λ).inv.app x p = (p.2, p.1) := by rfl

/-- Associativity isomorphism `prodCSet (prodCSet Ω Λ) Γ ≅ prodCSet Ω (prodCSet Λ Γ)`. -/
def prodCSet.assoc (Ω Λ Γ : CSet C) : prodCSet (prodCSet Ω Λ) Γ ≅ prodCSet Ω (prodCSet Λ Γ) where
  hom := prodCSet.lift (prodCSet.fst _ Γ ≫ prodCSet.fst Ω Λ)
    (prodCSet.lift (prodCSet.fst _ Γ ≫ prodCSet.snd Ω Λ) (prodCSet.snd _ Γ))
  inv := prodCSet.lift (prodCSet.lift (prodCSet.fst Ω _) (prodCSet.snd Ω _ ≫ prodCSet.fst Λ Γ))
    (prodCSet.snd Ω _ ≫ prodCSet.snd Λ Γ)
  hom_inv_id := prodCSet.hom_ext (prodCSet.hom_ext rfl rfl) rfl
  inv_hom_id := prodCSet.hom_ext rfl (prodCSet.hom_ext rfl rfl)
lemma prodCSet.assoc_hom_app (Ω Λ Γ : CSet C) (x : C) (p : (Ω.obj x × Λ.obj x) × Γ.obj x) :
    (prodCSet.assoc Ω Λ Γ).hom.app x p = Equiv.prodAssoc _ _ _ p := by rfl
lemma prodCSet.assoc_inv_app (Ω Λ Γ : CSet C) (x : C) (p : Ω.obj x × (Λ.obj x × Γ.obj x)) :
    (prodCSet.assoc Ω Λ Γ).inv.app x p = (Equiv.prodAssoc _ _ _).symm p := by rfl

/-- Left unit isomorphism `prodCSet (unitCSet C) Ω ≅ Ω`. -/
def prodCSet.unitLeft (Ω : CSet C) : prodCSet (unitCSet C) Ω ≅ Ω where
  hom := prodCSet.snd (unitCSet C) Ω
  inv := prodCSet.lift (unitCSet.to Ω) (𝟙 Ω)
  hom_inv_id := prodCSet.hom_ext (unitCSet.hom_ext _ _) rfl
  inv_hom_id := rfl
lemma prodCSet.unitLeft_hom_app (Ω : CSet C) (x : C) (p : PUnit.{u + 1} × Ω.obj x) :
    (prodCSet.unitLeft Ω).hom.app x p = p.2 := by rfl
lemma prodCSet.unitLeft_inv_app (Ω : CSet C) (x : C) (a : Ω.obj x) :
    (prodCSet.unitLeft Ω).inv.app x a = (PUnit.unit, a) := by rfl

/-- Right unit isomorphism `prodCSet Ω (unitCSet C) ≅ Ω`. -/
def prodCSet.unitRight (Ω : CSet C) : prodCSet Ω (unitCSet C) ≅ Ω where
  hom := prodCSet.fst Ω (unitCSet C)
  inv := prodCSet.lift (𝟙 Ω) (unitCSet.to Ω)
  hom_inv_id := prodCSet.hom_ext rfl (unitCSet.hom_ext _ _)
  inv_hom_id := rfl
lemma prodCSet.unitRight_hom_app (Ω : CSet C) (x : C) (p : Ω.obj x × PUnit.{u + 1}) :
    (prodCSet.unitRight Ω).hom.app x p = p.1 := by rfl
lemma prodCSet.unitRight_inv_app (Ω : CSet C) (x : C) (a : Ω.obj x) :
    (prodCSet.unitRight Ω).inv.app x a = (a, PUnit.unit) := by rfl

/-- Left zero isomorphism `prodCSet (emptyCSet C) Ω ≅ emptyCSet C`. -/
def prodCSet.emptyLeft (Ω : CSet C) : prodCSet (emptyCSet C) Ω ≅ emptyCSet C where
  hom := prodCSet.fst (emptyCSet C) Ω
  inv := emptyCSet.from (prodCSet (emptyCSet C) Ω)
  hom_inv_id := by ext x ⟨a, _⟩; exact PEmpty.elim a
  inv_hom_id := emptyCSet.hom_ext _ _

/-- Right zero isomorphism `prodCSet Ω (emptyCSet C) ≅ emptyCSet C`. -/
def prodCSet.emptyRight (Ω : CSet C) : prodCSet Ω (emptyCSet C) ≅ emptyCSet C where
  hom := prodCSet.snd Ω (emptyCSet C)
  inv := emptyCSet.from (prodCSet Ω (emptyCSet C))
  hom_inv_id := by ext x ⟨_, b⟩; exact PEmpty.elim b
  inv_hom_id := emptyCSet.hom_ext _ _

/-- Left distributivity isomorphism
`prodCSet Ω (sumCSet Λ Γ) ≅ sumCSet (prodCSet Ω Λ) (prodCSet Ω Γ)`. -/
def prodCSet.sumDistribLeft (Ω Λ Γ : CSet C) :
    prodCSet Ω (sumCSet Λ Γ) ≅ sumCSet (prodCSet Ω Λ) (prodCSet Ω Γ) where
  hom := ⟨fun _ => FintypeCat.homMk (Equiv.prodSumDistrib _ _ _),
    fun _ _ _ => by ext ⟨_, _ | _⟩ <;> rfl⟩
  inv := ⟨fun _ => FintypeCat.homMk (Equiv.prodSumDistrib _ _ _).symm,
    fun _ _ _ => by ext (⟨_, _⟩ | ⟨_, _⟩) <;> rfl⟩
  hom_inv_id := by ext x ⟨_, _ | _⟩ <;> rfl
  inv_hom_id := by ext x (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
lemma prodCSet.sumDistribLeft_hom_app (Ω Λ Γ : CSet C) (x : C)
    (p : Ω.obj x × (Λ.obj x ⊕ Γ.obj x)) :
    (prodCSet.sumDistribLeft Ω Λ Γ).hom.app x p = Equiv.prodSumDistrib _ _ _ p := by rfl
lemma prodCSet.sumDistribLeft_inv_app (Ω Λ Γ : CSet C) (x : C)
    (s : (Ω.obj x × Λ.obj x) ⊕ (Ω.obj x × Γ.obj x)) :
    (prodCSet.sumDistribLeft Ω Λ Γ).inv.app x s = (Equiv.prodSumDistrib _ _ _).symm s := by rfl

/-- Right distributivity isomorphism
`prodCSet (sumCSet Ω Λ) Γ ≅ sumCSet (prodCSet Ω Γ) (prodCSet Λ Γ)`. -/
def prodCSet.sumDistribRight (Ω Λ Γ : CSet C) :
    prodCSet (sumCSet Ω Λ) Γ ≅ sumCSet (prodCSet Ω Γ) (prodCSet Λ Γ) where
  hom := ⟨fun _ => FintypeCat.homMk (Equiv.sumProdDistrib _ _ _),
    fun _ _ _ => by ext ⟨_ | _, _⟩ <;> rfl⟩
  inv := ⟨fun _ => FintypeCat.homMk (Equiv.sumProdDistrib _ _ _).symm,
    fun _ _ _ => by ext (⟨_, _⟩ | ⟨_, _⟩) <;> rfl⟩
  hom_inv_id := by ext x ⟨_ | _, _⟩ <;> rfl
  inv_hom_id := by ext x (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
lemma prodCSet.sumDistribRight_hom_app (Ω Λ Γ : CSet C) (x : C)
    (p : (Ω.obj x ⊕ Λ.obj x) × Γ.obj x) :
    (prodCSet.sumDistribRight Ω Λ Γ).hom.app x p = Equiv.sumProdDistrib _ _ _ p := by rfl
lemma prodCSet.sumDistribRight_inv_app (Ω Λ Γ : CSet C) (x : C)
    (s : (Ω.obj x × Γ.obj x) ⊕ (Λ.obj x × Γ.obj x)) :
    (prodCSet.sumDistribRight Ω Λ Γ).inv.app x s = (Equiv.sumProdDistrib _ _ _).symm s := by rfl

/-- Finite indexed coproduct `sigmaCSet F` of a family `F : ι → CSet C`. -/
@[expose] def sigmaCSet {ι : Type u} [Finite ι] (F : ι → CSet C) : CSet C where
  obj x := FintypeCat.of (Σ i, (F i).obj x)
  map f := FintypeCat.homMk (Sigma.map id (fun i => (F i).map f))
  map_id x := by
    apply FintypeCat.hom_ext; rintro ⟨i, a⟩; simp only [CategoryTheory.Functor.map_id]; rfl
  map_comp f g := by apply FintypeCat.hom_ext; rintro ⟨i, a⟩; simp only [Functor.map_comp]; rfl
@[simp] lemma sigmaCSet_obj {ι : Type u} [Finite ι] (F : ι → CSet C) (x : C) :
    (sigmaCSet F).obj x = FintypeCat.of (Σ i, (F i).obj x) := by rfl
lemma sigmaCSet_map {ι : Type u} [Finite ι] (F : ι → CSet C) {x y : C} (f : x ⟶ y)
    (p : Σ i, (F i).obj x) : (sigmaCSet F).map f p = ⟨p.1, (F p.1).map f p.2⟩ := by rfl

/-- Coproduct injection `F i ⟶ sigmaCSet F` into a finite indexed coproduct. -/
@[expose] def sigmaCSet.iota {ι :
    Type u} [Finite ι] (F : ι → CSet C) (i : ι) : F i ⟶ sigmaCSet F where
  app _ := FintypeCat.homMk (fun a => ⟨i, a⟩)
  naturality _ _ _ := rfl
lemma sigmaCSet.iota_app {ι : Type u} [Finite ι] (F : ι → CSet C) (i : ι)
    (x : C) (a : (F i).obj x) : (sigmaCSet.iota F i).app x a = ⟨i, a⟩ := by rfl
instance sigmaCSet.mono_iota {ι : Type u} [Finite ι] (F : ι → CSet C) (i : ι) :
    Mono (sigmaCSet.iota F i) where
  right_cancellation _ _ eq := by
    ext x z
    exact eq_of_heq (Sigma.mk.inj_iff.mp (ConcreteCategory.congr_hom (NatTrans.congr_app eq x) z)).2

/-- Coproduct eliminator `sigmaCSet F ⟶ Γ` from a family of morphisms `∀ i, F i ⟶ Γ`. -/
@[expose] def sigmaCSet.desc {ι : Type u} [Finite ι] {F : ι → CSet C} {Γ : CSet C}
    (f : ∀ i, F i ⟶ Γ) : sigmaCSet F ⟶ Γ where
  app x := FintypeCat.homMk (fun p => (f p.1).app x p.2)
  naturality _ _ α := by
    apply FintypeCat.hom_ext; rintro ⟨i, a⟩; exact NatTrans.naturality_apply (f i) α a
@[reassoc (attr := simp)] lemma sigmaCSet.iota_desc {ι : Type u} [Finite ι] {F : ι → CSet C}
    {Γ : CSet C} (f : ∀ i, F i ⟶ Γ) (i : ι) : sigmaCSet.iota F i ≫ sigmaCSet.desc f = f i := by rfl
lemma sigmaCSet.desc_app {ι : Type u} [Finite ι] {F : ι → CSet C} {Γ : CSet C}
    (f : ∀ i, F i ⟶ Γ) (x : C) (p : Σ i, (F i).obj x) :
    (sigmaCSet.desc f).app x p = (f p.1).app x p.2 := by rfl

/-- Extensionality for morphisms out of `sigmaCSet F`. -/
lemma sigmaCSet.hom_ext {ι : Type u} [Finite ι] {F : ι → CSet C} {Γ : CSet C}
    {u v : sigmaCSet F ⟶ Γ} (h : ∀ i, sigmaCSet.iota F i ≫ u = sigmaCSet.iota F i ≫ v) :
    u = v := by
  refine NatTrans.ext (funext fun x => FintypeCat.hom_ext _ _ ?_)
  rintro ⟨i, a⟩; exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) x) a

/-- Universal property equivalence `(sigmaCSet F ⟶ Γ) ≃ ∀ i, F i ⟶ Γ`. -/
def sigmaCSet.homEquiv {ι : Type u} [Finite ι] (F : ι → CSet C) (Γ : CSet C) :
    (sigmaCSet F ⟶ Γ) ≃ ∀ i, F i ⟶ Γ where
  toFun u i := sigmaCSet.iota F i ≫ u
  invFun f := sigmaCSet.desc f
  left_inv _ := sigmaCSet.hom_ext fun _ => rfl
  right_inv _ := rfl
@[simp] lemma sigmaCSet.homEquiv_apply {ι : Type u} [Finite ι] (F : ι → CSet C) (Γ : CSet C)
    (u : sigmaCSet F ⟶ Γ) (i : ι) : sigmaCSet.homEquiv F Γ u i = sigmaCSet.iota F i ≫ u := by rfl
@[simp] lemma sigmaCSet.homEquiv_symm_apply {ι : Type u} [Finite ι] (F : ι → CSet C)
    (Γ : CSet C) (f : ∀ i, F i ⟶ Γ) : (sigmaCSet.homEquiv F Γ).symm f = sigmaCSet.desc f := by rfl

/-- The representable `C`-set `homCSet x` sending `y` to `x ⟶ y` when `C` is finite. -/
@[expose] def homCSet [FinCategory C] (x : C) : CSet C where
  obj y := FintypeCat.of (x ⟶ y)
  map f := FintypeCat.homMk (fun g => g ≫ f)
@[simp] lemma homCSet_obj [FinCategory C] (x y : C) :
    (homCSet x).obj y = FintypeCat.of (x ⟶ y) := by rfl
lemma homCSet_map [FinCategory C] (x : C) {y z : C} (f : y ⟶ z) (g : x ⟶ y) :
    (homCSet x).map f g = g ≫ f := by rfl

/-- The Yoneda equivalence `(homCSet x ⟶ Ω) ≃ Ω.obj x` for `CSet C`. -/
def homCSet.yonedaEquiv [FinCategory C] (x : C) (Ω : CSet C) : (homCSet x ⟶ Ω) ≃ Ω.obj x where
  toFun η := η.app x (𝟙 x)
  invFun a := ⟨fun _ => FintypeCat.homMk (fun f => Ω.map f a), fun _ _ g => by
    ext (f : x ⟶ _); change Ω.map (f ≫ g) a = Ω.map g (Ω.map f a); simp⟩
  left_inv η := by
    ext y (f : x ⟶ y); change Ω.map f (η.app x (𝟙 x)) = η.app y f
    rw [← NatTrans.naturality_apply η f (𝟙 x)]
    change η.app y (𝟙 x ≫ f) = η.app y f; rw [Category.id_comp]
  right_inv a := by change Ω.map (𝟙 x) a = a; simp
@[simp] lemma homCSet.yonedaEquiv_apply [FinCategory C] (x : C) (Ω : CSet C) (η : homCSet x ⟶ Ω) :
    homCSet.yonedaEquiv x Ω η = η.app x (𝟙 x) := by rfl
lemma homCSet.yonedaEquiv_symm_app [FinCategory C] (x : C) (Ω : CSet C) (a : Ω.obj x)
    (y : C) (f : x ⟶ y) : ((homCSet.yonedaEquiv x Ω).symm a).app y f = Ω.map f a := by rfl
lemma homCSet.yonedaEquiv_naturality [FinCategory C] {x : C} {Ω Λ : CSet C}
    (η : homCSet x ⟶ Ω) (θ : Ω ⟶ Λ) :
    homCSet.yonedaEquiv x Λ (η ≫ θ) = θ.app x (homCSet.yonedaEquiv x Ω η) := by rfl
@[simp] lemma homCSet.yonedaEquiv_symm_comp [FinCategory C] {x : C} {Ω Λ : CSet C}
    (a : Ω.obj x) (θ : Ω ⟶ Λ) :
    (homCSet.yonedaEquiv x Ω).symm a ≫ θ = (homCSet.yonedaEquiv x Λ).symm (θ.app x a) := by
  ext y (f : x ⟶ y); change θ.app y (Ω.map f a) = Λ.map f (θ.app x a)
  exact NatTrans.naturality_apply θ f a

end Constructors

section SupportAndOrder

variable {C : Type u} [SmallCategory C]

/-- A `CSet` `Ω` is nonempty if `Ω.obj x` is nonempty for at least one object `x : C`. -/
@[expose] def CSet.Nonempty (Ω : CSet C) : Prop := ∃ x : C, _root_.Nonempty (Ω.obj x)

/-- A `CSet` `Ω` is empty if `Ω.obj x` is empty for every object `x : C`. -/
@[expose] def CSet.IsEmpty (Ω : CSet C) : Prop := ∀ x : C, _root_.IsEmpty (Ω.obj x)
lemma CSet.nonempty_def (Ω : CSet C) : Ω.Nonempty ↔ ∃ x : C, _root_.Nonempty (Ω.obj x) := Iff.rfl
lemma CSet.isEmpty_def (Ω : CSet C) : Ω.IsEmpty ↔ ∀ x : C, _root_.IsEmpty (Ω.obj x) := Iff.rfl

/-- Negated emptiness of a `CSet` is equivalent to nonemptiness. -/
theorem not_isEmpty_iff_nonempty (Ω : CSet C) : ¬ Ω.IsEmpty ↔ Ω.Nonempty := by
  simp [CSet.IsEmpty, CSet.Nonempty]

/-- Negated nonemptiness of a `CSet` is equivalent to emptiness. -/
@[simp] theorem not_nonempty_iff_isEmpty (Ω : CSet C) : ¬ Ω.Nonempty ↔ Ω.IsEmpty := by
  simp [CSet.IsEmpty, CSet.Nonempty]

/-- Any morphism out of a nonempty `CSet` lands in a nonempty `CSet`. -/
theorem nonempty_of_hom {Ω Λ : CSet C} (η : Ω ⟶ Λ) (hΩ : Ω.Nonempty) : Λ.Nonempty := by
  obtain ⟨x, ⟨a⟩⟩ := hΩ; exact ⟨x, ⟨η.app x a⟩⟩

/-- Any `CSet` admitting a morphism into an empty `CSet` is empty. -/
theorem isEmpty_of_hom {Ω Λ : CSet C} (η : Ω ⟶ Λ) (hΛ : Λ.IsEmpty) : Ω.IsEmpty :=
  fun x => ⟨fun a => (hΛ x).false (η.app x a)⟩

/-- Isomorphic `CSet`s are simultaneously nonempty. -/
theorem CSet.nonempty_congr {Ω Λ : CSet C} (e : Ω ≅ Λ) : Ω.Nonempty ↔ Λ.Nonempty :=
  ⟨nonempty_of_hom e.hom, nonempty_of_hom e.inv⟩

/-- Isomorphic `CSet`s are simultaneously empty. -/
theorem CSet.isEmpty_congr {Ω Λ : CSet C} (e : Ω ≅ Λ) : Ω.IsEmpty ↔ Λ.IsEmpty :=
  ⟨isEmpty_of_hom e.inv, isEmpty_of_hom e.hom⟩
@[simp] theorem CSet.nonempty_sumCSet (Ω Λ : CSet C) :
    (sumCSet Ω Λ).Nonempty ↔ Ω.Nonempty ∨ Λ.Nonempty := by simp [CSet.Nonempty, exists_or]
@[simp] theorem CSet.isEmpty_sumCSet (Ω Λ : CSet C) :
    (sumCSet Ω Λ).IsEmpty ↔ Ω.IsEmpty ∧ Λ.IsEmpty := by simp [CSet.IsEmpty, forall_and]

/-- The object support of `Ω : CSet C`, consisting of objects `x : C` with `Nonempty (Ω.obj x)`. -/
@[expose] def csetSupport (Ω : CSet C) : Set C := Set.ofPred (fun x => _root_.Nonempty (Ω.obj x))
@[simp] lemma mem_csetSupport (Ω : CSet C) (x : C) :
    x ∈ csetSupport Ω ↔ _root_.Nonempty (Ω.obj x) := Iff.rfl
/-- A morphism `η : Ω ⟶ Λ` induces an inclusion of object supports. -/
theorem csetSupport_mono_of_hom {Ω Λ : CSet C} (η : Ω ⟶ Λ) :
    csetSupport Ω ⊆ csetSupport Λ := fun _ ⟨a⟩ => ⟨η.app _ a⟩
/-- Isomorphic `CSet`s have equal object supports. -/
theorem csetSupport_congr {Ω Λ : CSet C} (e : Ω ≅ Λ) : csetSupport Ω = csetSupport Λ :=
  Set.Subset.antisymm (csetSupport_mono_of_hom e.hom) (csetSupport_mono_of_hom e.inv)
@[simp] theorem csetSupport_sum (Ω Λ : CSet C) :
    csetSupport (sumCSet Ω Λ) = csetSupport Ω ∪ csetSupport Λ := by ext x; simp
@[simp] theorem csetSupport_prod (Ω Λ : CSet C) :
    csetSupport (prodCSet Ω Λ) = csetSupport Ω ∩ csetSupport Λ := by ext x; simp
/-- A `CSet` is nonempty if and only if its object support is nonempty. -/
theorem nonempty_iff_csetSupport_nonempty (Ω : CSet C) :
    Ω.Nonempty ↔ (csetSupport Ω).Nonempty := Iff.rfl
/-- A `CSet` is empty if and only if its object support is empty. -/
theorem isEmpty_iff_csetSupport_eq_empty (Ω : CSet C) : Ω.IsEmpty ↔ csetSupport Ω = ∅ := by
  rw [← not_nonempty_iff_isEmpty, nonempty_iff_csetSupport_nonempty, Set.not_nonempty_iff_eq_empty]
/-- The total cardinality (order) of `Ω : CSet C` over a finite category `C`. -/
noncomputable def csetOrder [FinCategory C] (Ω : CSet C) : ℕ := ∑ x : C, Nat.card (Ω.obj x)
/-- Defining formula for `csetOrder Ω`. -/
lemma csetOrder_def [FinCategory C] (Ω : CSet C) :
    csetOrder Ω = ∑ x : C, Nat.card (Ω.obj x) := by rfl
@[simp] theorem csetOrder_sum [FinCategory C] (Ω Λ : CSet C) :
    csetOrder (sumCSet Ω Λ) = csetOrder Ω + csetOrder Λ := by
  simp only [csetOrder_def, sumCSet_obj, Nat.card_sum, Finset.sum_add_distrib]

end SupportAndOrder

@[simp] theorem CSet.isEmpty_emptyCSet (C : Type u) [SmallCategory C] :
    (emptyCSet C).IsEmpty := fun _ => ⟨PEmpty.elim⟩
@[simp] theorem CSet.not_nonempty_emptyCSet (C : Type u) [SmallCategory C] :
    ¬ (emptyCSet C).Nonempty := (not_nonempty_iff_isEmpty _).2 (CSet.isEmpty_emptyCSet C)
@[simp] theorem csetSupport_empty (C : Type u) [SmallCategory C] :
    csetSupport (emptyCSet C) = ∅ := by ext x; simp
@[simp] theorem csetSupport_unit (C : Type u) [SmallCategory C] :
    csetSupport (unitCSet C) = Set.univ := by
  ext x; simp only [mem_csetSupport, Set.mem_univ, iff_true]; exact ⟨PUnit.unit⟩
@[simp] theorem csetOrder_empty (C : Type u) [SmallCategory C] [FinCategory C] :
    csetOrder (emptyCSet C) = 0 := by simp [csetOrder_def]
@[simp] theorem csetOrder_unit (C : Type u) [SmallCategory C] [FinCategory C] :
    csetOrder (unitCSet C) = Fintype.card C := by
  have : ∀ x : C, Nat.card ((unitCSet C).obj x) = 1 :=
    fun _ => @Nat.card_unique _ ⟨PUnit.unit⟩ ⟨fun _ _ => rfl⟩
  simp [csetOrder_def]

section BasicConstructions2

variable {C : Type u} [SmallCategory C]

theorem csetOrder_prod [FinCategory C] (Ω Λ : CSet C) :
    csetOrder (prodCSet Ω Λ) = ∑ x : C, Nat.card (Ω.obj x) * Nat.card (Λ.obj x) := by
  simp only [csetOrder_def, prodCSet_obj, Nat.card_prod]
/-- `csetOrder Ω` is strictly positive if and only if `Ω` is nonempty. -/
theorem csetOrder_pos_iff [FinCategory C] (Ω : CSet C) : 0 < csetOrder Ω ↔ Ω.Nonempty := by
  rw [csetOrder_def, Finset.sum_pos_iff, CSet.nonempty_def]
  simp only [Finset.mem_univ, true_and, Nat.card_pos_iff]
  exact exists_congr fun x => and_iff_left inferInstance
/-- `csetOrder Ω` vanishes if and only if `Ω` is empty. -/
theorem csetOrder_eq_zero_iff [FinCategory C] (Ω : CSet C) : csetOrder Ω = 0 ↔ Ω.IsEmpty := by
  rw [← not_nonempty_iff_isEmpty, ← csetOrder_pos_iff]; omega
/-- Isomorphic `CSet`s have the same order. -/
theorem csetOrder_congr [FinCategory C] {Ω Λ : CSet C} (e : Ω ≅ Λ) : csetOrder Ω = csetOrder Λ :=
  Finset.sum_congr rfl fun x _ => Nat.card_congr (FintypeCat.equivEquivIso.symm (e.app x))
/-- A monomorphism `η : Ω ⟶ Λ` implies `csetOrder Ω ≤ csetOrder Λ`. -/
theorem csetOrder_le_of_mono [FinCategory C] {Ω Λ : CSet C} (η : Ω ⟶ Λ) [Mono η] :
    csetOrder Ω ≤ csetOrder Λ :=
  Finset.sum_le_sum fun x _ => Nat.card_le_card_of_injective (η.app x)
    ((ConcreteCategory.mono_iff_injective_of_preservesPullback (η.app x)).mp inferInstance)
/-- A proper sub-`C`-set `U ≠ ⊤` has strictly smaller order than `Ω`. -/
theorem csetOrder_lt_of_ne_top [FinCategory C] {Ω : CSet C} (U : SubCSet Ω) (hU : U ≠ ⊤) :
    csetOrder U.toCSet < csetOrder Ω := by
  obtain ⟨x₀, a₀, ha₀⟩ : ∃ x : C, ∃ a : Ω.obj x, a ∉ U.obj x := by
    by_contra h; push Not at h; apply hU; ext x a; simp [h x a]
  refine Finset.sum_lt_sum (fun x _ => ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
  · exact Nat.card_le_card_of_injective (U.incl.app x) Subtype.val_injective
  · classical
    let fΩ : Fintype (Ω.obj x₀) := Fintype.ofFinite _
    let fU : Fintype (U.toCSet.obj x₀) := Fintype.ofFinite _
    rw [@Nat.card_eq_fintype_card (U.toCSet.obj x₀) fU, @Nat.card_eq_fintype_card (Ω.obj x₀) fΩ]
    exact @Fintype.card_lt_of_injective_of_notMem (U.toCSet.obj x₀) (Ω.obj x₀) fU fΩ
      Subtype.val Subtype.val_injective a₀ (fun ⟨y, hy⟩ => ha₀ (hy ▸ y.2))

end BasicConstructions2

section SimpleAndIndecomposable

variable {C : Type u} [SmallCategory C]

/-- The sub-`C`-set of `Ω` generated by an element `a : Ω.obj x`. -/
@[expose] def generatedSubCSet (Ω : CSet C) (x : C) (a : Ω.obj x) : SubCSet Ω where
  obj y := Set.ofPred (fun b => ∃ α : x ⟶ y, Ω.map α a = b)
  map {y z} β := by
    rintro b ⟨α, hα⟩; refine ⟨α ≫ β, ?_⟩; change Ω.map (α ≫ β) a = Ω.map β b; rw [← hα]; simp
@[simp] lemma mem_generatedSubCSet (Ω : CSet C) (x : C) (a : Ω.obj x) (y : C) (b : Ω.obj y) :
    b ∈ (generatedSubCSet Ω x a).obj y ↔ ∃ α : x ⟶ y, Ω.map α a = b := Iff.rfl
@[simp] theorem mem_generatedSubCSet_self (Ω : CSet C) (x : C) (a : Ω.obj x) :
    a ∈ (generatedSubCSet Ω x a).obj x := ⟨𝟙 x, ConcreteCategory.congr_hom (Ω.map_id x) a⟩

/-- A generated sub-`C`-set `generatedSubCSet Ω x a` lies inside `U` iff `a ∈ U.obj x`. -/
theorem generatedSubCSet_le_iff (Ω : CSet C) (x : C) (a : Ω.obj x) (U : SubCSet Ω) :
    generatedSubCSet Ω x a ≤ U ↔ a ∈ U.obj x :=
  ⟨fun h => h x (mem_generatedSubCSet_self Ω x a), fun ha _ _ ⟨α, hα⟩ => hα ▸ U.map α ha⟩

/-- A `CSet` `Ω` is simple if it is nonempty and has no proper nontrivial sub-`C`-sets. -/
@[mk_iff] class IsSimpleCSet (Ω : CSet C) : Prop where
  /-- A simple `CSet` is nonempty. -/
  nonempty : CSet.Nonempty Ω
  /-- Every sub-`C`-set of a simple `CSet` is either `⊥` or `⊤`. -/
  eq_bot_or_eq_top : ∀ U : SubCSet Ω, U = ⊥ ∨ U = ⊤

/-- Simplicity of `CSet`s is invariant under isomorphism. -/
theorem IsSimpleCSet.of_iso {Ω Λ : CSet C} (e : Ω ≅ Λ) [IsSimpleCSet Ω] : IsSimpleCSet Λ where
  nonempty := nonempty_of_hom e.hom IsSimpleCSet.nonempty
  eq_bot_or_eq_top V := by
    let U : SubCSet Ω := ⟨fun x => Set.ofPred (fun a => e.hom.app x a ∈ V.obj x),
      fun {x y} f a ha => by
        change e.hom.app y (Ω.map f a) ∈ V.obj y
        rw [NatTrans.naturality_apply e.hom f a]; exact V.map f ha⟩
    rcases IsSimpleCSet.eq_bot_or_eq_top U with hU | hU
    · left; ext x b; simp only [Subfunctor.bot_obj, Set.mem_empty_iff_false, iff_false]
      intro hb; have hin : e.inv.app x b ∈ U.obj x := by
        change e.hom.app x (e.inv.app x b) ∈ V.obj x; simpa using hb
      rw [hU] at hin; exact hin
    · right; ext x b; simp only [Subfunctor.top_obj, Set.mem_univ, iff_true]
      have hin : e.inv.app x b ∈ U.obj x := by rw [hU]; trivial
      change e.hom.app x (e.inv.app x b) ∈ V.obj x at hin; simpa using hin
private lemma nontrivial_subCSet_iff_nonempty (Ω : CSet C) : Nontrivial (SubCSet Ω) ↔ Ω.Nonempty :=
  ⟨fun ⟨⟨U, V, hUV⟩⟩ => by
    by_contra h; rw [not_nonempty_iff_isEmpty] at h; apply hUV; ext x a; exact (h x).elim a,
   fun ⟨x, ⟨a⟩⟩ => ⟨⟨⊥, ⊤, fun h => by
    have ha : a ∈ (⊥ : SubCSet Ω).obj x := by rw [h]; trivial
    exact ha⟩⟩⟩

/-- `Ω : CSet C` is simple if and only if its lattice of sub-`C`-sets is a simple order. -/
theorem isSimpleCSet_iff_isSimpleOrder (Ω : CSet C) :
    IsSimpleCSet Ω ↔ IsSimpleOrder (SubCSet Ω) := by
  rw [isSimpleCSet_iff, isSimpleOrder_iff, nontrivial_subCSet_iff_nonempty]

/-- Every element of a simple `CSet` generates the whole `CSet`. -/
theorem generatedSubCSet_eq_top {Ω : CSet C} [IsSimpleCSet Ω] (x : C) (a : Ω.obj x) :
    generatedSubCSet Ω x a = ⊤ := by
  rcases IsSimpleCSet.eq_bot_or_eq_top (generatedSubCSet Ω x a) with h | h
  · exfalso; have ha : a ∈ (⊥ : SubCSet Ω).obj x := h ▸ mem_generatedSubCSet_self Ω x a; exact ha
  · exact h

/-- Distinct simple sub-`C`-sets of `Ω` have trivial intersection. -/
theorem disjoint_of_ne_of_isSimpleCSet {Ω : CSet C} {U₁ U₂ : SubCSet Ω}
    [IsSimpleCSet U₁.toCSet] [IsSimpleCSet U₂.toCSet] (h : U₁ ≠ U₂) : U₁ ⊓ U₂ = ⊥ := by
  let V₁ : SubCSet U₁.toCSet :=
    ⟨fun x => Set.ofPred (fun a => a.1 ∈ U₂.obj x), fun f _ ha => U₂.map f ha⟩
  rcases IsSimpleCSet.eq_bot_or_eq_top V₁ with hV₁ | hV₁
  · ext x a; simp only [Subfunctor.min_obj, Set.mem_inter_iff, Subfunctor.bot_obj,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro ha₁ ha₂; have hin : (⟨a, ha₁⟩ : U₁.obj x) ∈ V₁.obj x := ha₂; rw [hV₁] at hin; exact hin
  · have h12 : U₁ ≤ U₂ := fun x a ha₁ => by
      have hin : (⟨a, ha₁⟩ : U₁.obj x) ∈ V₁.obj x := by rw [hV₁]; trivial
      exact hin
    let V₂ : SubCSet U₂.toCSet :=
      ⟨fun x => Set.ofPred (fun a => a.1 ∈ U₁.obj x), fun f _ ha => U₁.map f ha⟩
    rcases IsSimpleCSet.eq_bot_or_eq_top V₂ with hV₂ | hV₂
    · exfalso; obtain ⟨x₀, ⟨⟨a₀, ha₀⟩⟩⟩ := IsSimpleCSet.nonempty (Ω := U₁.toCSet)
      have hin : (⟨a₀, h12 x₀ ha₀⟩ : U₂.obj x₀) ∈ V₂.obj x₀ := ha₀; rw [hV₂] at hin; exact hin
    · exfalso; apply h; refine le_antisymm h12 fun x a ha₂ => ?_
      have hin : (⟨a, ha₂⟩ : U₂.obj x) ∈ V₂.obj x := by rw [hV₂]; trivial
      exact hin
private lemma exists_simple_subCSet_aux [FinCategory C] (Ω : CSet C) :
    ∀ (n : ℕ) (U : SubCSet Ω), U.toCSet.Nonempty → csetOrder U.toCSet = n →
      ∃ S : SubCSet Ω, IsSimpleCSet S.toCSet := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hU hn
    by_cases hS : IsSimpleCSet U.toCSet
    · exact ⟨U, hS⟩
    · rw [isSimpleCSet_iff] at hS; push Not at hS
      obtain ⟨V, hVbot, hVtop⟩ := hS hU
      let W : SubCSet Ω :=
        ⟨fun x => Set.ofPred (fun a => ∃ h : a ∈ U.obj x, ⟨a, h⟩ ∈ V.obj x),
         fun f _ ⟨ha, hva⟩ => ⟨U.map f ha, V.map f hva⟩⟩
      have hWne : W.toCSet.Nonempty := by
        have hVne : V.toCSet.Nonempty := by
          rw [← not_isEmpty_iff_nonempty]; intro h; apply hVbot; ext x y
          simp only [Subfunctor.bot_obj, Set.mem_empty_iff_false, iff_false]
          exact fun hy => (h x).false ⟨y, hy⟩
        obtain ⟨x, ⟨y⟩⟩ := hVne; exact ⟨x, ⟨⟨y.1.1, ⟨y.1.2, y.2⟩⟩⟩⟩
      have hWV : W.toCSet ≅ V.toCSet :=
        { hom := { app := fun _ => FintypeCat.homMk (fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩) }
          inv := { app := fun _ => FintypeCat.homMk (fun y => ⟨y.1.1, ⟨y.1.2, y.2⟩⟩) } }
      have hlt : csetOrder W.toCSet < n := by
        rw [← hn, csetOrder_congr hWV]; exact csetOrder_lt_of_ne_top V hVtop
      exact ih (csetOrder W.toCSet) hlt W hWne rfl

/-- Over a finite category, every nonempty `CSet` contains a simple sub-`C`-set. -/
theorem exists_simple_subCSet_of_nonempty [FinCategory C] (Ω : CSet C) (hΩ : Ω.Nonempty) :
    ∃ U : SubCSet Ω, IsSimpleCSet U.toCSet := by
  obtain ⟨x, ⟨a⟩⟩ := hΩ
  exact exists_simple_subCSet_aux Ω (csetOrder (⊤ : SubCSet Ω).toCSet) ⊤ ⟨x, ⟨⟨a, trivial⟩⟩⟩ rfl

/-- A `CSet` `Ω` is indecomposable if it is nonempty and admits no nontrivial binary coproduct
decomposition. -/
@[mk_iff] class IsIndecomposableCSet (Ω : CSet C) : Prop where
  /-- An indecomposable `CSet` is nonempty. -/
  nonempty : CSet.Nonempty Ω
  /-- In any binary coproduct decomposition of `Ω`, one summand is empty. -/
  eq_empty_or_eq_empty :
    ∀ Ω₁ Ω₂ : CSet C, _root_.Nonempty (Ω ≅ sumCSet Ω₁ Ω₂) →
      CSet.IsEmpty Ω₁ ∨ CSet.IsEmpty Ω₂

/-- Every simple `CSet` is indecomposable. -/
instance IsSimpleCSet.to_isIndecomposableCSet (Ω : CSet C) [IsSimpleCSet Ω] :
    IsIndecomposableCSet Ω where
  nonempty := IsSimpleCSet.nonempty
  eq_empty_or_eq_empty Ω₁ Ω₂ := by
    rintro ⟨e⟩
    let U₁ : SubCSet Ω :=
      { obj := fun x => Set.ofPred (fun a => ∃ b : Ω₁.obj x, e.hom.app x a = Sum.inl b)
        map := fun {x y} f a ⟨b, hb⟩ => ⟨Ω₁.map f b, by
          have hnat := NatTrans.naturality_apply e.hom f a; rw [hb] at hnat; exact hnat⟩ }
    rcases IsSimpleCSet.eq_bot_or_eq_top U₁ with hU | hU
    · left; intro x; refine ⟨fun b => ?_⟩
      have hin : e.inv.app x (Sum.inl b) ∈ U₁.obj x :=
        ⟨b, ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id x)
          (Sum.inl b : (sumCSet Ω₁ Ω₂).obj x)⟩
      rw [hU] at hin; exact hin
    · right; intro x; refine ⟨fun c => ?_⟩
      have hin : e.inv.app x (Sum.inr c) ∈ U₁.obj x := by rw [hU]; trivial
      obtain ⟨b, hb⟩ := hin
      have hinv : e.hom.app x (e.inv.app x (Sum.inr c)) = Sum.inr c :=
        ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id x)
          (Sum.inr c : (sumCSet Ω₁ Ω₂).obj x)
      rw [hb] at hinv; cases hinv

/-- Indecomposability of `CSet`s is invariant under isomorphism. -/
theorem IsIndecomposableCSet.of_iso {Ω Λ : CSet C} (e : Ω ≅ Λ) [IsIndecomposableCSet Ω] :
    IsIndecomposableCSet Λ where
  nonempty := nonempty_of_hom e.hom IsIndecomposableCSet.nonempty
  eq_empty_or_eq_empty Ω₁ Ω₂ := by
    rintro ⟨f⟩; exact IsIndecomposableCSet.eq_empty_or_eq_empty Ω₁ Ω₂ ⟨e.trans f⟩

/-- Morphisms from an indecomposable `CSet` `S` into a binary coproduct `sumCSet Ω Λ` split
canonically into morphisms into `Ω` or morphisms into `Λ`. -/
noncomputable def IsIndecomposableCSet.homSumEquiv {S Ω Λ : CSet C} [IsIndecomposableCSet S] :
    (S ⟶ sumCSet Ω Λ) ≃ (S ⟶ Ω) ⊕ (S ⟶ Λ) :=
  let hfactor : ∀ η : S ⟶ sumCSet Ω Λ,
      (∃ f : S ⟶ Ω, η = f ≫ sumCSet.inl Ω Λ) ∨
        (∃ g : S ⟶ Λ, η = g ≫ sumCSet.inr Ω Λ) := by
    intro η; classical
    let S₁ : SubCSet S :=
      { obj := fun x => Set.ofPred (fun s => ∃ a : Ω.obj x, η.app x s = Sum.inl a)
        map := fun {x y} f s ⟨a, ha⟩ => ⟨Ω.map f a, by
          have hnat := NatTrans.naturality_apply η f s; rw [ha] at hnat; exact hnat⟩ }
    let S₂ : SubCSet S :=
      { obj := fun x => Set.ofPred (fun s => ∃ b : Λ.obj x, η.app x s = Sum.inr b)
        map := fun {x y} f s ⟨b, hb⟩ => ⟨Λ.map f b, by
          have hnat := NatTrans.naturality_apply η f s; rw [hb] at hnat; exact hnat⟩ }
    have hsum : ∀ x (s : S.obj x), s ∈ S₁.obj x ∨ s ∈ S₂.obj x := fun x s => by
      rcases h : (η.app x s : Ω.obj x ⊕ Λ.obj x) with a | b
      · exact Or.inl ⟨a, h⟩
      · exact Or.inr ⟨b, h⟩
    have hdisj : ∀ x (s : S.obj x), s ∈ S₁.obj x → s ∉ S₂.obj x := by
      rintro x s ⟨a, ha⟩ ⟨b, hb⟩; cases ha.symm.trans hb
    let φ : ∀ x, S.obj x → S₁.toCSet.obj x ⊕ S₂.toCSet.obj x := fun x s =>
      if hs : s ∈ S₁.obj x then Sum.inl ⟨s, hs⟩ else Sum.inr ⟨s, (hsum x s).resolve_left hs⟩
    have e : S ≅ sumCSet S₁.toCSet S₂.toCSet :=
      { hom :=
          { app := fun x => FintypeCat.homMk (φ x)
            naturality := fun x y f => by
              ext s; change φ y (S.map f s) = (sumCSet S₁.toCSet S₂.toCSet).map f (φ x s)
              dsimp only [φ]
              by_cases hs : s ∈ S₁.obj x
              · have hs' : S.map f s ∈ S₁.obj y := S₁.map f hs
                rw [dite_eq_left hs', dite_eq_left hs]; rfl
              · have hs' : S.map f s ∉ S₁.obj y :=
                  fun h => hdisj y (S.map f s) h (S₂.map f ((hsum x s).resolve_left hs))
                rw [dite_eq_right hs', dite_eq_right hs]; rfl }
        inv := sumCSet.desc S₁.incl S₂.incl
        hom_inv_id := by
          ext x s; change (sumCSet.desc S₁.incl S₂.incl).app x (φ x s) = s; dsimp only [φ]
          by_cases hs : s ∈ S₁.obj x <;> [rw [dite_eq_left hs]; rw [dite_eq_right hs]] <;> rfl
        inv_hom_id := by
          ext x (⟨s, hs⟩ | ⟨s, hs⟩) <;> dsimp only [φ]
          · exact dite_eq_left hs
          · exact dite_eq_right (fun h => hdisj x s h hs) }
    rcases IsIndecomposableCSet.eq_empty_or_eq_empty S₁.toCSet S₂.toCSet ⟨e⟩ with h₁ | h₂
    · right
      have hex : ∀ x (s : S.obj x), ∃ b : Λ.obj x, η.app x s = Sum.inr b := fun x s =>
        (hsum x s).resolve_left (fun hs => (h₁ x).false ⟨s, hs⟩)
      exact ⟨{ app := fun x => FintypeCat.homMk (fun s => Classical.choose (hex x s))
               naturality := fun x y f => by
                 ext s; exact Sum.inr.inj (by
                   have hnat := NatTrans.naturality_apply η f s
                   rwa [Classical.choose_spec (hex x s),
                     Classical.choose_spec (hex y (S.map f s))] at hnat) },
        by ext x s; exact Classical.choose_spec (hex x s)⟩
    · left
      have hex : ∀ x (s : S.obj x), ∃ a : Ω.obj x, η.app x s = Sum.inl a := fun x s =>
        (hsum x s).resolve_right (fun hs => (h₂ x).false ⟨s, hs⟩)
      exact ⟨{ app := fun x => FintypeCat.homMk (fun s => Classical.choose (hex x s))
               naturality := fun x y f => by
                 ext s; exact Sum.inl.inj (by
                   have hnat := NatTrans.naturality_apply η f s
                   rwa [Classical.choose_spec (hex x s),
                     Classical.choose_spec (hex y (S.map f s))] at hnat) },
        by ext x s; exact Classical.choose_spec (hex x s)⟩
  { toFun := fun η => by
      classical
      exact if h : ∃ f : S ⟶ Ω, η = f ≫ sumCSet.inl Ω Λ then Sum.inl (Classical.choose h)
        else Sum.inr (Classical.choose ((hfactor η).resolve_left h))
    invFun := Sum.elim (fun f => f ≫ sumCSet.inl Ω Λ) (fun g => g ≫ sumCSet.inr Ω Λ)
    left_inv := fun η => by
      classical
      dsimp only
      by_cases h : ∃ f : S ⟶ Ω, η = f ≫ sumCSet.inl Ω Λ
      · rw [dite_eq_left h]; exact (Classical.choose_spec h).symm
      · rw [dite_eq_right h]; exact (Classical.choose_spec ((hfactor η).resolve_left h)).symm
    right_inv := by
      classical
      rintro (f | g)
      · have h : ∃ f' : S ⟶ Ω, f ≫ sumCSet.inl Ω Λ = f' ≫ sumCSet.inl Ω Λ := ⟨f, rfl⟩
        dsimp only [Sum.elim]; rw [dite_eq_left h]; congr 1
        exact (cancel_mono (sumCSet.inl Ω Λ)).mp (Classical.choose_spec h).symm
      · have hnot : ¬ ∃ f : S ⟶ Ω, g ≫ sumCSet.inr Ω Λ = f ≫ sumCSet.inl Ω Λ := by
          rintro ⟨f, hf⟩; obtain ⟨x, ⟨s⟩⟩ := IsIndecomposableCSet.nonempty (Ω := S)
          cases ConcreteCategory.congr_hom (NatTrans.congr_app hf x) s
        dsimp only [Sum.elim]; rw [dite_eq_right hnot]; congr 1
        exact (cancel_mono (sumCSet.inr Ω Λ)).mp
          (Classical.choose_spec ((hfactor _).resolve_left hnot)).symm }
@[simp] lemma IsIndecomposableCSet.homSumEquiv_symm_inl {S Ω Λ : CSet C}
    [IsIndecomposableCSet S] (f : S ⟶ Ω) :
    (IsIndecomposableCSet.homSumEquiv (S := S) (Ω := Ω) (Λ := Λ)).symm (Sum.inl f) =
      f ≫ sumCSet.inl Ω Λ := by rfl
@[simp] lemma IsIndecomposableCSet.homSumEquiv_symm_inr {S Ω Λ : CSet C}
    [IsIndecomposableCSet S] (g : S ⟶ Λ) :
    (IsIndecomposableCSet.homSumEquiv (S := S) (Ω := Ω) (Λ := Λ)).symm (Sum.inr g) =
      g ≫ sumCSet.inr Ω Λ := by rfl
@[simp] lemma IsIndecomposableCSet.homSumEquiv_comp_inl {S Ω Λ : CSet C}
    [IsIndecomposableCSet S] (f : S ⟶ Ω) :
    IsIndecomposableCSet.homSumEquiv (f ≫ sumCSet.inl Ω Λ) = Sum.inl f :=
  (IsIndecomposableCSet.homSumEquiv).apply_symm_apply (Sum.inl f)
@[simp] lemma IsIndecomposableCSet.homSumEquiv_comp_inr {S Ω Λ : CSet C}
    [IsIndecomposableCSet S] (g : S ⟶ Λ) :
    IsIndecomposableCSet.homSumEquiv (g ≫ sumCSet.inr Ω Λ) = Sum.inr g :=
  (IsIndecomposableCSet.homSumEquiv).apply_symm_apply (Sum.inr g)
private lemma sigma_eqToHom_mk {ι : Type u} (G : ι → CSet C) {i j : ι} (hij : i = j)
    {x : C} (a : (G i).obj x) (b : (G j).obj x)
    (hab : (eqToHom (congrArg G hij)).app x a = b) :
    (⟨i, a⟩ : Σ k, (G k).obj x) = ⟨j, b⟩ := by subst hij hab; rfl
private lemma eqToHom_app_trans {G₁ G₂ G₃ : CSet C} (h₁ : G₁ = G₂) (h₂ : G₂ = G₃)
    (x : C) (a : G₁.obj x) :
    (eqToHom h₂).app x ((eqToHom h₁).app x a) = (eqToHom (h₁.trans h₂)).app x a := by
  subst h₁ h₂; rfl
private lemma exists_iso_sigma_indecomposable_aux [FinCategory C] :
    ∀ (m : ℕ) (Ω : CSet C), csetOrder Ω = m →
      ∃ (n : ℕ) (F : Fin n → CSet C),
        (∀ i, IsIndecomposableCSet (F i)) ∧
          _root_.Nonempty (Ω ≅ sigmaCSet (fun i : ULift.{u} (Fin n) => F i.down)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Ω hm
    by_cases hne : Ω.Nonempty
    · by_cases hind : IsIndecomposableCSet Ω
      · refine ⟨1, fun _ => Ω, fun _ => hind, ⟨?_⟩⟩
        exact
          { hom := sigmaCSet.iota (fun _ : ULift.{u} (Fin 1) => Ω) ⟨0⟩
            inv := sigmaCSet.desc (fun _ => 𝟙 Ω)
            hom_inv_id := sigmaCSet.iota_desc _ _
            inv_hom_id := NatTrans.ext (funext fun x => FintypeCat.hom_ext _ _ (by
              rintro ⟨⟨i⟩, a⟩; obtain rfl : i = 0 := Subsingleton.elim i 0; rfl)) }
      · rw [isIndecomposableCSet_iff] at hind; push Not at hind
        obtain ⟨Ω₁, Ω₂, ⟨e⟩, h₁, h₂⟩ := hind hne
        rw [not_isEmpty_iff_nonempty] at h₁ h₂
        have hpos₁ : 0 < csetOrder Ω₁ := (csetOrder_pos_iff Ω₁).mpr h₁
        have hpos₂ : 0 < csetOrder Ω₂ := (csetOrder_pos_iff Ω₂).mpr h₂
        have hsum : csetOrder Ω = csetOrder Ω₁ + csetOrder Ω₂ := by
          rw [csetOrder_congr e, csetOrder_sum]
        obtain ⟨n₁, F₁, hF₁, ⟨e₁⟩⟩ := ih (csetOrder Ω₁) (by omega) Ω₁ rfl
        obtain ⟨n₂, F₂, hF₂, ⟨e₂⟩⟩ := ih (csetOrder Ω₂) (by omega) Ω₂ rfl
        let F : Fin (n₁ + n₂) → CSet C := fun k =>
          if hk : (k : ℕ) < n₁ then F₁ ⟨k, hk⟩ else F₂ ⟨k - n₁, by omega⟩
        let idxL : Fin n₁ → Fin (n₁ + n₂) := fun i => ⟨i, by omega⟩
        let idxR : Fin n₂ → Fin (n₁ + n₂) := fun j => ⟨n₁ + j, by omega⟩
        have hL : ∀ i : Fin n₁, F (idxL i) = F₁ i := fun i => dite_eq_left i.2
        have hR : ∀ j : Fin n₂, F (idxR j) = F₂ j := fun j => by
          have hnot : ¬ ((idxR j : ℕ) < n₁) := by simp [idxR]
          exact (dite_eq_right hnot).trans (congrArg F₂ (Fin.ext (Nat.add_sub_cancel_left n₁ j)))
        let G₁ : ULift.{u} (Fin n₁) → CSet C := fun i => F₁ i.down
        let G₂ : ULift.{u} (Fin n₂) → CSet C := fun j => F₂ j.down
        let G : ULift.{u} (Fin (n₁ + n₂)) → CSet C := fun k => F k.down
        let mkF : ∀ x (k : Fin (n₁ + n₂)), (F k).obj x → (sigmaCSet G).obj x :=
          fun _ k c => ⟨⟨k⟩, c⟩
        let invL : ∀ x (k : Fin (n₁ + n₂)), (k : ℕ) < n₁ → (F k).obj x → (sigmaCSet G₁).obj x :=
          fun x k hk c => (⟨⟨⟨k, hk⟩⟩, (eqToHom (dite_eq_left hk : F k = F₁ ⟨k, hk⟩)).app x c⟩ :
            (sigmaCSet G₁).obj x)
        let invR : ∀ x (k : Fin (n₁ + n₂)), ¬ (k : ℕ) < n₁ → (F k).obj x → (sigmaCSet G₂).obj x :=
          fun x k hk c => (⟨⟨⟨k - n₁, by omega⟩⟩,
            (eqToHom (dite_eq_right hk : F k = F₂ ⟨k - n₁, by omega⟩)).app x c⟩ :
            (sigmaCSet G₂).obj x)
        let invFun : ∀ x, (sigmaCSet G).obj x → (sumCSet (sigmaCSet G₁) (sigmaCSet G₂)).obj x :=
          fun x p => if hk : (p.1.down : ℕ) < n₁ then Sum.inl (invL x p.1.down hk p.2)
            else Sum.inr (invR x p.1.down hk p.2)
        let eSum : sumCSet (sigmaCSet G₁) (sigmaCSet G₂) ≅ sigmaCSet G :=
          { hom :=
              { app := fun x => FintypeCat.homMk (Sum.elim
                  (fun p => mkF x (idxL p.1.down) ((eqToHom (hL p.1.down).symm).app x p.2))
                  (fun q => mkF x (idxR q.1.down) ((eqToHom (hR q.1.down).symm).app x q.2)))
                naturality := fun _ _ f => FintypeCat.hom_ext _ _ (by
                  rintro (⟨⟨i⟩, a⟩ | ⟨⟨j⟩, b⟩)
                  · exact congrArg (Sigma.mk (ULift.up.{u} (idxL i)))
                      (NatTrans.naturality_apply (eqToHom (hL i).symm) f a)
                  · exact congrArg (Sigma.mk (ULift.up.{u} (idxR j)))
                      (NatTrans.naturality_apply (eqToHom (hR j).symm) f b)) }
            inv :=
              { app := fun x => FintypeCat.homMk (invFun x)
                naturality := fun x y f => FintypeCat.hom_ext _ _ (by
                  rintro ⟨⟨k⟩, c⟩
                  change invFun y ((sigmaCSet G).map f ⟨⟨k⟩, c⟩) =
                    ((sumCSet _ _).map f) (invFun x ⟨⟨k⟩, c⟩)
                  by_cases hk : (k : ℕ) < n₁
                  · have h1 : invFun y ((sigmaCSet G).map f ⟨⟨k⟩, c⟩) =
                        Sum.inl (invL y k hk ((F k).map f c)) := dite_eq_left hk
                    have h2 : invFun x ⟨⟨k⟩, c⟩ = Sum.inl (invL x k hk c) := dite_eq_left hk
                    rw [h1, h2]
                    exact congrArg Sum.inl (congrArg (Sigma.mk (ULift.up.{u} (⟨k, hk⟩ : Fin n₁)))
                      (NatTrans.naturality_apply
                        (eqToHom (dite_eq_left hk : F k = F₁ ⟨k, hk⟩)) f c))
                  · have h1 : invFun y ((sigmaCSet G).map f ⟨⟨k⟩, c⟩) =
                        Sum.inr (invR y k hk ((F k).map f c)) := dite_eq_right hk
                    have h2 : invFun x ⟨⟨k⟩, c⟩ = Sum.inr (invR x k hk c) := dite_eq_right hk
                    rw [h1, h2]
                    exact congrArg Sum.inr
                      (congrArg (Sigma.mk (ULift.up.{u} (⟨k - n₁, by omega⟩ : Fin n₂)))
                        (NatTrans.naturality_apply
                          (eqToHom (dite_eq_right hk : F k = F₂ ⟨k - n₁, by omega⟩)) f c))) }
            hom_inv_id := by
              ext x s; rcases s with (⟨⟨i⟩, a⟩ | ⟨⟨j⟩, b⟩)
              · refine (dite_eq_left i.2 : invFun x (mkF x (idxL i)
                    ((eqToHom (hL i).symm).app x a)) =
                  Sum.inl (invL x (idxL i) i.2 ((eqToHom (hL i).symm).app x a))).trans
                  (congrArg Sum.inl (sigma_eqToHom_mk G₁ rfl _ _ ?_))
                rw [eqToHom_app_trans, eqToHom_app_trans]; rfl
              · have hk : ¬ ((idxR j : ℕ) < n₁) := by simp [idxR]
                refine (dite_eq_right hk : invFun x (mkF x (idxR j)
                    ((eqToHom (hR j).symm).app x b)) =
                  Sum.inr (invR x (idxR j) hk ((eqToHom (hR j).symm).app x b))).trans
                  (congrArg Sum.inr (sigma_eqToHom_mk G₂
                    (congrArg ULift.up (Fin.ext (Nat.add_sub_cancel_left n₁ j))) _ _ ?_))
                rw [eqToHom_app_trans, eqToHom_app_trans]; rfl
            inv_hom_id := NatTrans.ext (funext fun x => FintypeCat.hom_ext _ _ (by
              rintro ⟨⟨k⟩, c⟩
              by_cases hk : (k : ℕ) < n₁
              · have h1 : invFun x ⟨⟨k⟩, c⟩ = Sum.inl (invL x k hk c) := dite_eq_left hk
                change Sum.elim _ _ (invFun x ⟨⟨k⟩, c⟩) = _; rw [h1]
                refine sigma_eqToHom_mk G rfl _ _ ?_
                rw [eqToHom_app_trans, eqToHom_app_trans]; rfl
              · have h1 : invFun x ⟨⟨k⟩, c⟩ = Sum.inr (invR x k hk c) := dite_eq_right hk
                change Sum.elim _ _ (invFun x ⟨⟨k⟩, c⟩) = _; rw [h1]
                refine sigma_eqToHom_mk G
                  (congrArg ULift.up (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hk)))) _ _ ?_
                rw [eqToHom_app_trans, eqToHom_app_trans]; rfl)) }
        refine ⟨n₁ + n₂, F, fun k => ?_, ⟨e.trans (Iso.trans ?_ eSum)⟩⟩
        · dsimp only [F]; by_cases hk : (k : ℕ) < n₁
          · rw [dite_eq_left hk]; exact hF₁ ⟨k, hk⟩
          · rw [dite_eq_right hk]; exact hF₂ ⟨k - n₁, by omega⟩
        · exact
            { hom := sumCSet.desc (e₁.hom ≫ sumCSet.inl _ _) (e₂.hom ≫ sumCSet.inr _ _)
              inv := sumCSet.desc (e₁.inv ≫ sumCSet.inl _ _) (e₂.inv ≫ sumCSet.inr _ _)
              hom_inv_id := by
                ext x (a | b)
                · exact congrArg Sum.inl
                    (ConcreteCategory.congr_hom (NatTrans.congr_app e₁.hom_inv_id x) a)
                · exact congrArg Sum.inr
                    (ConcreteCategory.congr_hom (NatTrans.congr_app e₂.hom_inv_id x) b)
              inv_hom_id := by
                ext x (a | b)
                · exact congrArg Sum.inl
                    (ConcreteCategory.congr_hom (NatTrans.congr_app e₁.inv_hom_id x) a)
                · exact congrArg Sum.inr
                    (ConcreteCategory.congr_hom (NatTrans.congr_app e₂.inv_hom_id x) b) }
    · rw [not_nonempty_iff_isEmpty] at hne
      refine ⟨0, Fin.elim0, fun i => i.elim0, ⟨?_⟩⟩
      exact
        { hom := ⟨fun x => FintypeCat.homMk (fun a => (hne x).elim a),
            fun x _ _ => by ext a; exact (hne x).elim a⟩
          inv := sigmaCSet.desc (fun ⟨i⟩ => i.elim0)
          hom_inv_id := by ext x a; exact (hne x).elim a
          inv_hom_id := NatTrans.ext (funext fun x => FintypeCat.hom_ext _ _
            fun ⟨⟨i⟩, _⟩ => i.elim0) }

/-- Every `CSet` over a finite category decomposes as a finite coproduct of indecomposable
`CSet`s. -/
theorem exists_iso_sigma_indecomposable [FinCategory C] (Ω : CSet C) :
    ∃ (n : ℕ) (F : Fin n → CSet C),
      (∀ i, IsIndecomposableCSet (F i)) ∧
        _root_.Nonempty (Ω ≅ sigmaCSet (fun i : ULift.{u} (Fin n) => F i.down)) :=
  exists_iso_sigma_indecomposable_aux (csetOrder Ω) Ω rfl

/-- Over a groupoid, a `CSet` is indecomposable if and only if it is nonempty and transitive. -/
theorem isIndecomposableCSet_iff_transitive_of_isGroupoid [IsGroupoid C] (Ω : CSet C) :
    IsIndecomposableCSet Ω ↔
      CSet.Nonempty Ω ∧ ∀ x y (a : Ω.obj x) (b : Ω.obj y), ∃ f : x ⟶ y, Ω.map f a = b := by
  constructor
  · intro _
    refine ⟨IsIndecomposableCSet.nonempty, fun x y a b => ?_⟩
    let U₁ : SubCSet Ω := generatedSubCSet Ω x a
    let U₂ : SubCSet Ω :=
      { obj := fun z => Set.ofPred (fun c => c ∉ U₁.obj z)
        map := fun {z w} g c hc ⟨α, hα⟩ => hc ⟨α ≫ inv g, by simp [hα]⟩ }
    classical
    let φ : ∀ z, Ω.obj z → U₁.toCSet.obj z ⊕ U₂.toCSet.obj z :=
      fun z c => if hc : c ∈ U₁.obj z then Sum.inl ⟨c, hc⟩ else Sum.inr ⟨c, hc⟩
    have e : Ω ≅ sumCSet U₁.toCSet U₂.toCSet :=
      { hom :=
          { app := fun z => FintypeCat.homMk (φ z)
            naturality := fun z w g => by
              ext c
              change φ w (Ω.map g c) = (sumCSet U₁.toCSet U₂.toCSet).map g (φ z c)
              dsimp only [φ]
              by_cases hc : c ∈ U₁.obj z
              · have hgw : Ω.map g c ∈ U₁.obj w := U₁.map g hc
                rw [dite_eq_left hgw, dite_eq_left hc]; rfl
              · have hnot : Ω.map g c ∉ U₁.obj w := U₂.map g hc
                rw [dite_eq_right hnot, dite_eq_right hc]; rfl }
        inv := sumCSet.desc U₁.incl U₂.incl
        hom_inv_id := by
          ext z c; change (sumCSet.desc U₁.incl U₂.incl).app z (φ z c) = c; dsimp only [φ]
          by_cases hc : c ∈ U₁.obj z <;> [rw [dite_eq_left hc]; rw [dite_eq_right hc]] <;> rfl
        inv_hom_id := by
          ext z (⟨c, hc⟩ | ⟨c, hc⟩) <;> dsimp only [φ]
          · exact dite_eq_left hc
          · exact dite_eq_right (hc : c ∉ U₁.obj z) }
    rcases IsIndecomposableCSet.eq_empty_or_eq_empty U₁.toCSet U₂.toCSet ⟨e⟩ with h₁ | h₂
    · exact False.elim ((h₁ x).false ⟨a, mem_generatedSubCSet_self Ω x a⟩)
    · by_contra hnot; exact (h₂ y).false ⟨b, hnot⟩
  · rintro ⟨hne, htrans⟩
    refine ⟨hne, fun Ω₁ Ω₂ ⟨e⟩ => ?_⟩
    by_contra h; push Not at h
    rw [not_isEmpty_iff_nonempty, not_isEmpty_iff_nonempty] at h
    obtain ⟨⟨x, ⟨a₁⟩⟩, ⟨y, ⟨b₂⟩⟩⟩ := h
    obtain ⟨f, hf⟩ := htrans x y (e.inv.app x (Sum.inl a₁)) (e.inv.app y (Sum.inr b₂))
    have happ := congrArg (e.hom.app y) hf
    rw [NatTrans.naturality_apply e.hom f] at happ
    have hx : e.hom.app x (e.inv.app x (Sum.inl a₁)) = Sum.inl a₁ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id x)
        (Sum.inl a₁ : (sumCSet Ω₁ Ω₂).obj x)
    have hy : e.hom.app y (e.inv.app y (Sum.inr b₂)) = Sum.inr b₂ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id y)
        (Sum.inr b₂ : (sumCSet Ω₁ Ω₂).obj y)
    rw [hx, hy] at happ; cases happ

end SimpleAndIndecomposable

section SurjectivityAndComparison

variable {C : Type u} [SmallCategory C]

/-- Any morphism from a nonempty `CSet` into a simple `CSet` is componentwise surjective. -/
theorem app_surjective_of_isSimpleCSet {Ω S : CSet C} (η : Ω ⟶ S)
    (hΩ : CSet.Nonempty Ω) [IsSimpleCSet S] (x : C) : Function.Surjective (η.app x) := by
  have hrange : SubCSet.range η = ⊤ := by
    rcases IsSimpleCSet.eq_bot_or_eq_top (SubCSet.range η) with h | h
    · exfalso; obtain ⟨x₀, ⟨a₀⟩⟩ := hΩ
      have hin : η.app x₀ a₀ ∈ (⊥ : SubCSet S).obj x₀ := h ▸ ⟨a₀, rfl⟩; exact hin
    · exact h
  intro b; have hb : b ∈ (SubCSet.range η).obj x := by rw [hrange]; trivial
  exact hb

/-- If `Ω` is nonempty and `S` is simple, the existence of `η : Ω ⟶ S` implies
`csetOrder S ≤ csetOrder Ω`. -/
theorem csetOrder_le_of_hom_of_isSimpleCSet [FinCategory C] {Ω S : CSet C}
    (η : Ω ⟶ S) (hΩ : CSet.Nonempty Ω) [IsSimpleCSet S] : csetOrder S ≤ csetOrder Ω :=
  Finset.sum_le_sum fun x _ =>
    Nat.card_le_card_of_surjective (η.app x) (app_surjective_of_isSimpleCSet η hΩ x)

/-- Any morphism between simple `CSet`s of equal order is an isomorphism. -/
theorem isIso_of_hom_of_csetOrder_eq [FinCategory C] {Ω S : CSet C}
    [IsSimpleCSet Ω] [IsSimpleCSet S] (h : csetOrder Ω = csetOrder S) (η : Ω ⟶ S) : IsIso η := by
  have hsurj : ∀ x : C, Function.Surjective (η.app x) :=
    fun x => app_surjective_of_isSimpleCSet η IsSimpleCSet.nonempty x
  have hle : ∀ x ∈ (Finset.univ : Finset C), Nat.card (S.obj x) ≤ Nat.card (Ω.obj x) :=
    fun x _ => Nat.card_le_card_of_surjective (η.app x) (hsurj x)
  have hcard : ∀ x : C, Nat.card (S.obj x) = Nat.card (Ω.obj x) :=
    fun x => (Finset.sum_eq_sum_iff_of_le hle).mp h.symm x (Finset.mem_univ x)
  rw [NatTrans.isIso_iff_isIso_app]; intro x
  rw [ConcreteCategory.isIso_iff_bijective]
  exact (Nat.bijective_iff_surjective_and_card (η.app x)).mpr ⟨hsurj x, (hcard x).symm⟩

/-- For any simple `CSet` `S` and element `a : S.obj x`, the Yoneda morphism
`homCSet x ⟶ S` corresponding to `a` is componentwise surjective. -/
theorem homCSet_map_surjective_of_isSimpleCSet [FinCategory C] {S : CSet C}
    [IsSimpleCSet S] (x : C) (a : S.obj x) (y : C) :
    Function.Surjective (((homCSet.yonedaEquiv x S).symm a).app y) :=
  app_surjective_of_isSimpleCSet ((homCSet.yonedaEquiv x S).symm a) ⟨x, ⟨𝟙 x⟩⟩ y

end SurjectivityAndComparison

section CongruencesAndQuotients

variable {C : Type u} [SmallCategory C]

/-- A congruence on `Ω : CSet C` is a family of equivalence relations (`Setoid`s) on each
`Ω.obj x` compatible with the functorial action of morphisms in `C`. -/
@[ext] structure CSetCongruence (Ω : CSet C) where
  /-- The `Setoid` (equivalence relation) on elements over each object `x`. -/
  setoid : ∀ x : C, Setoid (Ω.obj x)
  /-- Compatibility with functorial transport along morphisms of `C`. -/
  map_rel : ∀ {x y : C} (f : x ⟶ y) {a b : Ω.obj x},
    (setoid x).r a b → (setoid y).r (Ω.map f a) (Ω.map f b)

/-- The underlying relation on `Ω.obj x` of a congruence `c : CSetCongruence Ω`. -/
@[expose] def CSetCongruence.rel {Ω : CSet C} (c : CSetCongruence Ω) (x : C) :
    Ω.obj x → Ω.obj x → Prop :=
  (c.setoid x).r
private instance finite_quotient_of_csetCongruence {Ω : CSet C} (c : CSetCongruence Ω) (x : C) :
    Finite (Quotient (c.setoid x)) := Finite.of_surjective _ Quotient.mk_surjective

/-- The quotient `CSet` `quotientCSet Ω c` of `Ω` modulo a congruence `c`. -/
@[expose] def quotientCSet (Ω : CSet C) (c : CSetCongruence Ω) : CSet C where
  obj x := FintypeCat.of (Quotient (c.setoid x))
  map f := FintypeCat.homMk (Quotient.map (Ω.map f) (fun _ _ h => c.map_rel f h))
  map_id x := by ext q; induction q using Quotient.inductionOn with
    | h a => exact congrArg (Quotient.mk _) (ConcreteCategory.congr_hom (Ω.map_id x) a)
  map_comp f g := by ext q; induction q using Quotient.inductionOn with
    | h a => exact congrArg (Quotient.mk _) (ConcreteCategory.congr_hom (Ω.map_comp f g) a)
@[simp] lemma quotientCSet_obj (Ω : CSet C) (c : CSetCongruence Ω) (x : C) :
    (quotientCSet Ω c).obj x = FintypeCat.of (Quotient (c.setoid x)) := by rfl
lemma quotientCSet_map_mk (Ω : CSet C) (c : CSetCongruence Ω) {x y : C} (f : x ⟶ y)
    (a : Ω.obj x) :
    (quotientCSet Ω c).map f (Quotient.mk (c.setoid x) a) =
      Quotient.mk (c.setoid y) (Ω.map f a) := by rfl

/-- The canonical quotient morphism `Ω ⟶ quotientCSet Ω c`. -/
@[expose] def quotientMk (Ω : CSet C) (c : CSetCongruence Ω) : Ω ⟶ quotientCSet Ω c where
  app x := FintypeCat.homMk (Quotient.mk (c.setoid x))
  naturality _ _ _ := rfl
lemma quotientMk_app (Ω : CSet C) (c : CSetCongruence Ω) (x : C) (a : Ω.obj x) :
    (quotientMk Ω c).app x a = Quotient.mk (c.setoid x) a := by rfl

/-- Two elements have equal images under `quotientMk Ω c` iff they are `c`-related. -/
theorem quotientMk_eq_iff (Ω : CSet C) (c : CSetCongruence Ω) (x : C) (a b : Ω.obj x) :
    (quotientMk Ω c).app x a = (quotientMk Ω c).app x b ↔ c.rel x a b :=
  Quotient.eq (r := c.setoid x)
instance epi_quotientMk (Ω : CSet C) (c : CSetCongruence Ω) : Epi (quotientMk Ω c) where
  left_cancellation _ _ eq := by ext x q; induction q using Quotient.inductionOn with
    | h a => exact ConcreteCategory.congr_hom (NatTrans.congr_app eq x) a

/-- Descent of a congruence-respecting morphism `η : Ω ⟶ Λ` to `quotientCSet Ω c ⟶ Λ`. -/
@[expose] def quotientLift {Ω Λ : CSet C} (c : CSetCongruence Ω) (η : Ω ⟶ Λ)
    (h : ∀ x (a b : Ω.obj x), c.rel x a b → η.app x a = η.app x b) : quotientCSet Ω c ⟶ Λ where
  app x := FintypeCat.homMk (Quotient.lift (η.app x) (h x))
  naturality x y f := by
    ext q; induction q using Quotient.inductionOn with | h a =>
      exact NatTrans.naturality_apply η f a
@[reassoc (attr := simp)] lemma quotientMk_quotientLift {Ω Λ : CSet C} (c : CSetCongruence Ω)
    (η : Ω ⟶ Λ) (h : ∀ x (a b : Ω.obj x), c.rel x a b → η.app x a = η.app x b) :
    quotientMk Ω c ≫ quotientLift c η h = η := by rfl
lemma quotientLift_app_mk {Ω Λ : CSet C} (c : CSetCongruence Ω) (η : Ω ⟶ Λ)
    (h : ∀ x (a b : Ω.obj x), c.rel x a b → η.app x a = η.app x b) (x : C) (a : Ω.obj x) :
    (quotientLift c η h).app x (Quotient.mk (c.setoid x) a) = η.app x a := by rfl

/-- Extensionality for morphisms out of `quotientCSet Ω c`. -/
lemma quotientCSet_hom_ext {Ω Λ : CSet C} (c : CSetCongruence Ω) {u v : quotientCSet Ω c ⟶ Λ}
    (h : quotientMk Ω c ≫ u = quotientMk Ω c ≫ v) : u = v := (cancel_epi (quotientMk Ω c)).mp h

/-- Universal property of `quotientCSet Ω c`: any congruence-respecting morphism `η : Ω ⟶ Λ`
factors uniquely through `quotientMk Ω c`. -/
theorem quotientCSet_universal_property {Ω Λ : CSet C} (c : CSetCongruence Ω) (η : Ω ⟶ Λ)
    (h : ∀ x (a b : Ω.obj x), c.rel x a b → η.app x a = η.app x b) :
    ∃! ψ : quotientCSet Ω c ⟶ Λ, quotientMk Ω c ≫ ψ = η :=
  ⟨quotientLift c η h, quotientMk_quotientLift c η h, fun _ hψ =>
    quotientCSet_hom_ext c (hψ.trans (quotientMk_quotientLift c η h).symm)⟩

/-- The kernel congruence `kerCongruence η` identifying elements with equal `η`-images. -/
@[expose] def kerCongruence {Ω Λ : CSet C} (η : Ω ⟶ Λ) : CSetCongruence Ω where
  setoid x := Setoid.ker (η.app x)
  map_rel {x y} f {a b} (h : η.app x a = η.app x b) := by
    change η.app y (Ω.map f a) = η.app y (Ω.map f b)
    rw [NatTrans.naturality_apply η f a, NatTrans.naturality_apply η f b, h]
@[simp] lemma kerCongruence_rel {Ω Λ : CSet C} (η : Ω ⟶ Λ) (x : C) (a b : Ω.obj x) :
    (kerCongruence η).rel x a b ↔ η.app x a = η.app x b := Iff.rfl

/-- First isomorphism theorem for `CSet`s:
`quotientCSet Ω (kerCongruence η) ≅ (SubCSet.range η).toCSet`. -/
noncomputable def quotientKerIsoRange {Ω Λ : CSet C} (η : Ω ⟶ Λ) :
    quotientCSet Ω (kerCongruence η) ≅ (SubCSet.range η).toCSet := by
  classical
  refine
    { hom := quotientLift (kerCongruence η) (SubCSet.toRange η) (fun _ _ _ h => Subtype.ext h)
      inv :=
        { app := fun x => FintypeCat.homMk (fun b =>
            (quotientMk Ω (kerCongruence η)).app x (Classical.choose b.2))
          naturality := fun x y f => by
            ext ⟨b, hb⟩; apply (quotientMk_eq_iff Ω (kerCongruence η) y _ _).mpr
            have hb' : Λ.map f b ∈ (SubCSet.range η).obj y := (SubCSet.range η).map f hb
            change η.app y (Classical.choose hb') = η.app y (Ω.map f (Classical.choose hb))
            rw [Classical.choose_spec hb', NatTrans.naturality_apply η f (Classical.choose hb),
              Classical.choose_spec hb] }
      hom_inv_id := by
        ext x q; induction q using Quotient.inductionOn with
        | h a =>
          apply (quotientMk_eq_iff Ω (kerCongruence η) x _ _).mpr
          exact Classical.choose_spec (⟨a, rfl⟩ : η.app x a ∈ Set.range (η.app x))
      inv_hom_id := by ext x ⟨b, hb⟩; exact Subtype.ext (Classical.choose_spec hb) }
lemma quotientKerIsoRange_hom_mk {Ω Λ : CSet C} (η : Ω ⟶ Λ) (x : C) (a : Ω.obj x) :
    (quotientKerIsoRange η).hom.app x (Quotient.mk ((kerCongruence η).setoid x) a) =
      (⟨η.app x a, ⟨a, rfl⟩⟩ : (SubCSet.range η).obj x) := by rfl
@[reassoc (attr := simp)]
lemma quotientMk_comp_quotientKerIsoRange_hom {Ω Λ : CSet C} (η : Ω ⟶ Λ) :
    quotientMk Ω (kerCongruence η) ≫ (quotientKerIsoRange η).hom = SubCSet.toRange η := by rfl

/-- The point-stabilizer congruence on `homCSet x` induced by `a : S.obj x`, relating
`f g : x ⟶ y` when `S.map f a = S.map g a`. -/
@[expose] def pointStabilizerCongruence [FinCategory C] (S : CSet C) (x : C) (a : S.obj x) :
    CSetCongruence (homCSet x) where
  setoid _ := Setoid.ker (fun f : x ⟶ _ => S.map f a)
  map_rel {y z} α {f g} (h : S.map (f : x ⟶ y) a = S.map (g : x ⟶ y) a) := by
    let f' : x ⟶ y := f; let g' : x ⟶ y := g
    change S.map (f' ≫ α) a = S.map (g' ≫ α) a
    rw [Functor.map_comp, Functor.map_comp]; exact congrArg (S.map α) h
@[simp] lemma pointStabilizerCongruence_rel [FinCategory C] (S : CSet C) (x : C) (a : S.obj x)
    (y : C) (f g : x ⟶ y) :
    (pointStabilizerCongruence S x a).rel y f g ↔ S.map f a = S.map g a := Iff.rfl

/-- Every simple `CSet` `S` is isomorphic to the quotient of `homCSet x` by the
point-stabilizer congruence of any element `a : S.obj x`. -/
noncomputable def quotientHomCSetIso [FinCategory C] (S : CSet C) [IsSimpleCSet S]
    (x : C) (a : S.obj x) :
    quotientCSet (homCSet x) (pointStabilizerCongruence S x a) ≅ S := by
  classical
  have hsurj := homCSet_map_surjective_of_isSimpleCSet x a
  refine
    { hom := quotientLift (pointStabilizerCongruence S x a)
        ((homCSet.yonedaEquiv x S).symm a) (fun _ _ _ h => h)
      inv :=
        { app := fun y => FintypeCat.homMk (fun b =>
            (quotientMk (homCSet x) (pointStabilizerCongruence S x a)).app y
              (Classical.choose (hsurj y b)))
          naturality := fun y z α => by
            ext b; apply (quotientMk_eq_iff (homCSet x) (pointStabilizerCongruence S x a) z _ _).mpr
            have h1 : S.map (Classical.choose (hsurj y b) : x ⟶ y) a = b :=
              Classical.choose_spec (hsurj y b)
            have h2 : S.map (Classical.choose (hsurj z (S.map α b)) : x ⟶ z) a = S.map α b :=
              Classical.choose_spec (hsurj z (S.map α b))
            change S.map (Classical.choose (hsurj z (S.map α b)) : x ⟶ z) a =
              S.map ((Classical.choose (hsurj y b) : x ⟶ y) ≫ α) a
            rw [h2, Functor.map_comp, FintypeCat.comp_apply, h1] }
      hom_inv_id := by
        ext y q; induction q using Quotient.inductionOn with
        | h f =>
          apply (quotientMk_eq_iff (homCSet x) (pointStabilizerCongruence S x a) y _ _).mpr
          exact Classical.choose_spec (hsurj y (S.map (f : x ⟶ y) a))
      inv_hom_id := by ext y b; exact Classical.choose_spec (hsurj y b) }
lemma quotientHomCSetIso_hom_mk [FinCategory C] (S : CSet C) [IsSimpleCSet S] (x : C)
    (a : S.obj x) (y : C) (f : x ⟶ y) : (quotientHomCSetIso S x a).hom.app y
      (Quotient.mk ((pointStabilizerCongruence S x a).setoid y) f) = S.map f a := by rfl

/-- Characterization of when a quotient of `homCSet x` is simple: every morphism `g : x ⟶ y`
must admit a right inverse `h : y ⟶ x` up to the congruence `c`. -/
theorem isSimpleCSet_quotientHomCSet_iff [FinCategory C] (x : C) (c : CSetCongruence (homCSet x)) :
    IsSimpleCSet (quotientCSet (homCSet x) c) ↔
      ∀ (y : C) (g : x ⟶ y), ∃ h : y ⟶ x, c.rel x (g ≫ h) (𝟙 x) := by
  let Q := quotientCSet (homCSet x) c
  let a₀ : Q.obj x := Quotient.mk (c.setoid x) (𝟙 x)
  constructor
  · intro _ y g
    have hgen := generatedSubCSet_eq_top (Ω := Q) y (Quotient.mk (c.setoid y) g)
    obtain ⟨h, hh⟩ : a₀ ∈ (generatedSubCSet Q y (Quotient.mk (c.setoid y) g)).obj x := by
      rw [hgen]; trivial
    exact ⟨h, (quotientMk_eq_iff (homCSet x) c x (g ≫ h) (𝟙 x)).mp hh⟩
  · intro H
    refine ⟨⟨x, ⟨a₀⟩⟩, fun U => ?_⟩
    by_cases hU : U = ⊥
    · exact Or.inl hU
    · right
      obtain ⟨y, b, hb⟩ : ∃ y : C, ∃ b : Q.obj y, b ∈ U.obj y := by
        by_contra h; push Not at h; apply hU; ext y b
        simp only [Subfunctor.bot_obj, Set.mem_empty_iff_false, iff_false]; exact h y b
      obtain ⟨(g : x ⟶ y), rfl⟩ := Quotient.exists_rep b
      obtain ⟨h, hh⟩ := H y g
      have ha₀ : a₀ ∈ U.obj x := by
        have hmap : Q.map h (Quotient.mk (c.setoid y) g) = a₀ :=
          (quotientMk_eq_iff (homCSet x) c x (g ≫ h) (𝟙 x)).mpr hh
        rw [← hmap]; exact U.map h hb
      ext z q; simp only [Subfunctor.top_obj, Set.mem_univ, iff_true]
      obtain ⟨(k : x ⟶ z), rfl⟩ := Quotient.exists_rep q
      have hk : Q.map k a₀ = Quotient.mk (c.setoid z) k := by
        change Quotient.mk (c.setoid z) ((𝟙 x : x ⟶ x) ≫ k) = _; rw [Category.id_comp]
      rw [← hk]; exact U.map k ha₀
private lemma small_of_finite_type (α : Type u) [Finite α] : Small.{0} α := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α; exact small_of_surjective e.symm.surjective

/-- Over a finite category `C`, the category `CSet C` is `0`-essentially small. -/
theorem essentiallySmall_cset [FinCategory C] : EssentiallySmall.{0} (CSet C) := by
  have hsmallC : Small.{0} C := small_of_finite_type C
  have hlocC : LocallySmall.{0} C := ⟨fun _ _ => small_of_finite_type _⟩
  exact EssentiallySmall.mk'
    ((Equivalence.congrLeft ((Shrink.equivalence.{0} C).trans
        (ShrinkHoms.equivalence.{0} (Shrink.{0} C)))).trans
      (Equivalence.congrRight (FintypeCat.uSwitchEquivalence.{u, 0}.trans
        FintypeCat.Skeleton.equivalence.{0}.symm)))

end CongruencesAndQuotients

/-- The full subcategory of simple `CSet`s over `C`. -/
abbrev SimpleCSet (C : Type u) [SmallCategory C] :=
  ObjectProperty.FullSubcategory (IsSimpleCSet (C := C))

/-- Over a finite category `C`, `SimpleCSet C` is `0`-essentially small. -/
instance essentiallySmall_simpleCSet (C : Type u) [SmallCategory C] [FinCategory C] :
    EssentiallySmall.{0} (SimpleCSet C) :=
  let _ : EssentiallySmall.{0} (CSet C) := essentiallySmall_cset
  essentiallySmall_of_fully_faithful (ObjectProperty.ι (IsSimpleCSet (C := C)))

/-- A `Type 0` type of codes for isomorphism classes of simple `CSet`s over a finite category
`C`. -/
abbrev SimpleCSetCode (C : Type u) [SmallCategory C] [FinCategory C] : Type 0 :=
  TauCeti.ObjectCode.{0} (SimpleCSet C)

section SimpleCodes

variable {C : Type u} [SmallCategory C]

/-- The isomorphism-class code of a simple `CSet`. -/
noncomputable def simpleCode [FinCategory C] (S : CSet C) [IsSimpleCSet S] : SimpleCSetCode C :=
  TauCeti.objectCode (⟨S, inferInstance⟩ : SimpleCSet C)

/-- Isomorphic simple `CSet`s have the same code. -/
theorem simpleCode_congr [FinCategory C] {S₁ S₂ : CSet C} [IsSimpleCSet S₁] [IsSimpleCSet S₂]
    (e : S₁ ≅ S₂) : simpleCode S₁ = simpleCode S₂ := TauCeti.objectCode_congr
  (ObjectProperty.isoMk (IsSimpleCSet (C := C)) (X := (⟨S₁, inferInstance⟩ : SimpleCSet C))
    (Y := (⟨S₂, inferInstance⟩ : SimpleCSet C)) e)

/-- Two simple `CSet`s have the same code if and only if they are isomorphic. -/
theorem simpleCode_eq_iff [FinCategory C] (S₁ S₂ : CSet C) [IsSimpleCSet S₁] [IsSimpleCSet S₂] :
    simpleCode S₁ = simpleCode S₂ ↔ _root_.Nonempty (S₁ ≅ S₂) :=
  (TauCeti.objectCode_eq_objectCode_iff
    (X := (⟨S₁, inferInstance⟩ : SimpleCSet C))
    (Y := (⟨S₂, inferInstance⟩ : SimpleCSet C))).trans
    ⟨fun ⟨e⟩ => ⟨(ObjectProperty.ι _).mapIso e⟩, fun ⟨e⟩ => ⟨ObjectProperty.isoMk
      (IsSimpleCSet (C := C)) (X := (⟨S₁, inferInstance⟩ : SimpleCSet C))
      (Y := (⟨S₂, inferInstance⟩ : SimpleCSet C)) e⟩⟩

/-- Every code in `SimpleCSetCode C` is realized by some simple `CSet`. -/
theorem simpleCode_surjective [FinCategory C] (c : SimpleCSetCode C) :
    ∃ (S : CSet C) (_ : IsSimpleCSet S), simpleCode S = c :=
  let ⟨⟨S, hS⟩, hc⟩ := TauCeti.objectCode_surjective c; ⟨S, hS, hc⟩
private instance finite_csetCongruence [FinCategory C] (Ω : CSet C) :
    Finite (CSetCongruence Ω) :=
  Finite.of_injective CSetCongruence.rel fun _ _ h => by
    ext x a b; exact iff_of_eq (congr_fun (congr_fun (congr_fun h x) a) b)

/-- Over a finite category `C`, there are only finitely many isomorphism classes of simple
`CSet`s. -/
instance finite_simpleCSetCode [FinCategory C] : Finite (SimpleCSetCode C) := by
  let P := { p : Σ x : C, CSetCongruence (homCSet x) //
    IsSimpleCSet (quotientCSet (homCSet p.1) p.2) }
  have hfinP : Finite P := inferInstance
  let f : P → SimpleCSetCode C :=
    fun ⟨⟨x, c⟩, hc⟩ => @simpleCode C _ _ (quotientCSet (homCSet x) c) hc
  refine Finite.of_surjective f ?_
  intro k
  obtain ⟨S, hS, rfl⟩ := simpleCode_surjective k
  obtain ⟨x, ⟨a⟩⟩ := IsSimpleCSet.nonempty (Ω := S)
  let e : quotientCSet (homCSet x) (pointStabilizerCongruence S x a) ≅ S :=
    quotientHomCSetIso S x a
  have hc : IsSimpleCSet (quotientCSet (homCSet x) (pointStabilizerCongruence S x a)) :=
    IsSimpleCSet.of_iso e.symm
  exact ⟨⟨⟨x, pointStabilizerCongruence S x a⟩, hc⟩, simpleCode_congr e⟩

end SimpleCodes

section Witnesses

/-- Non-vacuity witness: over `SingleObj (Equiv.Perm (Fin 3))`, the terminal `CSet` is
simple and indecomposable, whereas `sumCSet (unitCSet _) (unitCSet _)` is not indecomposable. -/
theorem unitCSet_isSimpleCSet_singleObj_perm :
    IsSimpleCSet (unitCSet (SingleObj (Equiv.Perm (Fin 3)))) ∧
      ¬ IsIndecomposableCSet (sumCSet (unitCSet (SingleObj (Equiv.Perm (Fin 3))))
        (unitCSet (SingleObj (Equiv.Perm (Fin 3))))) := by
  refine ⟨⟨⟨SingleObj.star _, ⟨PUnit.unit⟩⟩, fun U => ?_⟩, fun h => ?_⟩
  · by_cases hmem : PUnit.unit ∈ U.obj (SingleObj.star _)
    · right; ext x a; obtain rfl : x = SingleObj.star _ := rfl; obtain rfl : a = PUnit.unit := rfl
      exact iff_true_intro hmem
    · left; ext x a; obtain rfl : x = SingleObj.star _ := rfl; obtain rfl : a = PUnit.unit := rfl
      exact iff_false_intro hmem
  · rcases h.eq_empty_or_eq_empty (unitCSet _) (unitCSet _) ⟨Iso.refl _⟩ with h₁ | h₂ <;>
      [exact (h₁ (SingleObj.star _)).false PUnit.unit;
       exact (h₂ (SingleObj.star _)).false PUnit.unit]

end Witnesses

end PaperLib.CategoryTheory
