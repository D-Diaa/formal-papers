module

public import PaperLib.Logic.Propositional.BasicLogic.NominalSet
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# The Category of Nominal Sets and Its Finite Limits

This module constructs the category `Nominal.NomCat A` of nominal sets and equivariant maps over an
atom type `A`, and establishes its explicit finite limits (terminal object, binary products,
equalizers, pullbacks, and `HasFiniteLimits`).

## Main declarations

- `Nominal.EquivariantSub`: equivariant subtype carrier with `MulAction`, `NominalSet`, and support
  preservation `Nominal.supp_equivariantSub`.
- `Nominal.NomCat`, `Nominal.NomCat.Hom`, `Nominal.NomCat.instCategory`, `Nominal.NomCat.forget`,
  `Nominal.NomCat.isoMk`: the category of nominal sets and equivariant maps.
- `Nominal.NomCat.terminalObj`, `Nominal.NomCat.prodObj`, `Nominal.NomCat.equalizerObj`,
  `Nominal.NomCat.pullbackObj`, and `Nominal.NomCat.instHasFiniteLimits`: explicit finite limits.

## References

* Andrew M. Pitts, *Nominal Sets: Names and Symmetry in Computer Science*, Chapter 2
  (Cambridge University Press, 2013).
-/

@[expose] public section

namespace Nominal

open CategoryTheory CategoryTheory.Limits PaperLib.Nominal
open scoped PaperLib.Nominal

universe u v

/-! ### Equivariant subtypes -/

/-- An equivariant subtype of a `Perm.finitary A`-set `X`, carved out by an invariant predicate `P`.
Bundling the subtype as a dedicated structure avoids orphan global instances on `_root_.Subtype`. -/
@[ext]
structure EquivariantSub (A : Type u) {X : Type v}
    [MulAction ↥(Equiv.Perm.finitary A) X] (P : X → Prop)
    (hP : ∀ (π : ↥(Equiv.Perm.finitary A)) (x : X), P x → P (π • x)) : Type v where
  /-- The underlying element of the ambient `Perm.finitary A`-set. -/
  val : X
  /-- Witness that the underlying element satisfies the equivariant predicate `P`. -/
  prop : P val

section EquivariantSub

variable {A : Type u} {X : Type v} [MulAction ↥(Equiv.Perm.finitary A) X]
  {P : X → Prop} {hP : ∀ (π : ↥(Equiv.Perm.finitary A)) (x : X), P x → P (π • x)}

/-- Restricted scalar multiplication of finitary atom permutations on an equivariant subtype. -/
instance EquivariantSub.instSMul :
    SMul ↥(Equiv.Perm.finitary A) (EquivariantSub A P hP) where
  smul π s := ⟨π • s.val, hP π s.val s.prop⟩

@[simp]
lemma EquivariantSub.smul_val (π : ↥(Equiv.Perm.finitary A)) (s : EquivariantSub A P hP) :
    (π • s).val = π • s.val := rfl

/-- Restricted group action of finitary atom permutations on an equivariant subtype. -/
instance EquivariantSub.instMulAction :
    MulAction ↥(Equiv.Perm.finitary A) (EquivariantSub A P hP) where
  one_smul s := by ext; exact one_smul _ s.val
  mul_smul π σ s := by ext; exact mul_smul π σ s.val

/-- The inclusion map `EquivariantSub.val` is equivariant. -/
theorem EquivariantSub.isEquivariant_val :
    IsEquivariant A (EquivariantSub.val (A := A) (P := P) (hP := hP)) :=
  fun _ _ ↦ rfl

/-- A set of atoms supports an element of an equivariant subtype if and only if it supports its
underlying element. -/
theorem EquivariantSub.supports_iff {B : Set A} (s : EquivariantSub A P hP) :
    Supports B s ↔ Supports B s.val := by
  constructor
  · intro hs π hπ
    exact congrArg EquivariantSub.val (hs π hπ)
  · intro hs π hπ
    ext
    exact hs π hπ

/-- Every equivariant subtype of a nominal set is again a nominal set. -/
instance EquivariantSub.instNominalSet [NominalSet A X] :
    NominalSet A (EquivariantSub A P hP) where
  exists_finite_supports s := by
    obtain ⟨B, hB, hs⟩ := NominalSet.exists_finite_supports (A := A) s.val
    exact ⟨B, hB, (EquivariantSub.supports_iff s).mpr hs⟩

/-- Least finite support of an element in an equivariant subtype coincides with its support in the
ambient space. -/
@[simp]
theorem supp_equivariantSub (s : EquivariantSub A P hP) :
    supp A s = supp A s.val := by
  simp only [supp_def, EquivariantSub.supports_iff]

end EquivariantSub

/-! ### Category of nominal sets -/

/-- Bundled objects of the category of nominal sets over an atom type `A`. -/
structure NomCat (A : Type u) : Type (max u (v + 1)) where
  /-- The underlying carrier type of the nominal set. -/
  carrier : Type v
  /-- The finitary atom-permutation action on the carrier. -/
  [mulAction : MulAction ↥(Equiv.Perm.finitary A) carrier]
  /-- The finite-support axiom making the carrier a nominal set. -/
  [nominalSet : NominalSet A carrier]

attribute [instance] NomCat.mulAction NomCat.nominalSet

namespace NomCat

/-- Coercion from an object of `NomCat A` to its underlying carrier type. -/
instance instCoeSort {A : Type u} : CoeSort (NomCat.{u, v} A) (Type v) where
  coe X := X.carrier

/-- Construct an object of `NomCat A` from a carrier type endowed with a `NominalSet A` instance. -/
def of {A : Type u} (X : Type v) [MulAction ↥(Equiv.Perm.finitary A) X]
    [NominalSet A X] : NomCat.{u, v} A :=
  ⟨X⟩

lemma of_def {A : Type u} (X : Type v) [MulAction ↥(Equiv.Perm.finitary A) X]
    [NominalSet A X] : of (A := A) X = ⟨X⟩ := rfl

@[simp]
lemma coe_of {A : Type u} (X : Type v) [MulAction ↥(Equiv.Perm.finitary A) X]
    [NominalSet A X] : (of (A := A) X : Type v) = X := rfl

/-- Equivariant maps between objects of `NomCat A`. -/
@[ext]
structure Hom {A : Type u} (X Y : NomCat.{u, v} A) : Type v where
  /-- The underlying function between carrier types. -/
  toFun : X → Y
  /-- Equivariance of `toFun` with respect to finitary atom permutations. -/
  equivariant : IsEquivariant A toFun

/-- Coercion from a morphism in `NomCat A` to its underlying function. -/
instance Hom.instCoeFun {A : Type u} {X Y : NomCat.{u, v} A} :
    CoeFun (Hom X Y) (fun _ ↦ X → Y) where
  coe f := f.toFun

@[simp]
lemma Hom.coe_mk {A : Type u} {X Y : NomCat.{u, v} A} (f : X → Y)
    (hf : IsEquivariant A f) (x : X) :
    (Hom.mk f hf : Hom X Y) x = f x := rfl

@[simp]
lemma Hom.map_smul {A : Type u} {X Y : NomCat.{u, v} A} (f : Hom X Y)
    (π : ↥(Equiv.Perm.finitary A)) (x : X) :
    f (π • x) = π • f x :=
  f.equivariant π x

/-- Category structure on `NomCat A`, with equivariant maps as morphisms. -/
instance instCategory {A : Type u} : Category.{v} (NomCat.{u, v} A) where
  Hom X Y := Hom X Y
  id _ := ⟨id, IsEquivariant.id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.equivariant.comp f.equivariant⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Coercion from a categorical morphism in `NomCat A` to its underlying function. -/
instance instCoeFunHom {A : Type u} {X Y : NomCat.{u, v} A} :
    CoeFun (X ⟶ Y) (fun _ ↦ X → Y) where
  coe f := Hom.toFun f

@[simp]
lemma id_apply {A : Type u} (X : NomCat.{u, v} A) (x : X) :
    (𝟙 X : X ⟶ X) x = x := rfl

@[simp]
lemma comp_apply {A : Type u} {X Y Z : NomCat.{u, v} A} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

/-- Pointwise extensionality for morphisms in `NomCat A`. -/
@[ext]
theorem hom_ext {A : Type u} {X Y : NomCat.{u, v} A} {f g : X ⟶ Y}
    (h : ∀ x : X, f x = g x) : f = g :=
  Hom.ext (funext h)

/-- An injective equivariant map is a monomorphism in `NomCat A`. -/
theorem mono_of_injective {A : Type u} {X Y : NomCat.{u, v} A} (f : X ⟶ Y)
    (hf : Function.Injective f) : Mono f where
  right_cancellation g₁ g₂ h := by
    ext x
    exact hf (congrArg (fun k : _ ⟶ Y ↦ k x) h)

/-- The forgetful functor from `NomCat A` to `Type v`. -/
def forget (A : Type u) : NomCat.{u, v} A ⥤ Type v where
  obj X := X
  map f := TypeCat.ofHom (Hom.toFun f)

lemma forget_def (A : Type u) :
    forget.{u, v} A =
      { obj := fun X ↦ X, map := fun f ↦ TypeCat.ofHom (Hom.toFun f) } := rfl

@[simp]
lemma forget_obj {A : Type u} (X : NomCat.{u, v} A) :
    (forget.{u, v} A).obj X = X := rfl

@[simp]
lemma forget_map {A : Type u} {X Y : NomCat.{u, v} A} (f : X ⟶ Y) :
    (forget.{u, v} A).map f = TypeCat.ofHom (Hom.toFun f) := rfl

/-- The inverse of an equivariant bijection is equivariant. -/
lemma isEquivariant_symm {A : Type u} {X Y : NomCat.{u, v} A}
    (e : X ≃ Y) (he : IsEquivariant A e) : IsEquivariant A e.symm := by
  intro π y
  apply e.injective
  rw [e.apply_symm_apply, he π (e.symm y), e.apply_symm_apply]

/-- An equivariant bijection between nominal sets induces an isomorphism in `NomCat A`. -/
def isoMk {A : Type u} {X Y : NomCat.{u, v} A} (e : X ≃ Y) (he : IsEquivariant A e) :
    X ≅ Y where
  hom := Hom.mk e he
  inv := Hom.mk e.symm (isEquivariant_symm e he)
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

lemma isoMk_def {A : Type u} {X Y : NomCat.{u, v} A} (e : X ≃ Y) (he : IsEquivariant A e) :
    isoMk e he =
      { hom := Hom.mk e he
        inv := Hom.mk e.symm (isEquivariant_symm e he)
        hom_inv_id := by ext x; exact e.symm_apply_apply x
        inv_hom_id := by ext y; exact e.apply_symm_apply y } := rfl

@[simp]
lemma isoMk_hom_apply {A : Type u} {X Y : NomCat.{u, v} A} (e : X ≃ Y) (he : IsEquivariant A e)
    (x : X) : (isoMk e he).hom x = e x := rfl

@[simp]
lemma isoMk_inv_apply {A : Type u} {X Y : NomCat.{u, v} A} (e : X ≃ Y) (he : IsEquivariant A e)
    (y : Y) : (isoMk e he).inv y = e.symm y := rfl

/-! ### Finite limits in `NomCat A` -/

section FiniteLimits

variable {A : Type u}

/-- The canonical terminal nominal set, carried by `PUnit` with trivial action. -/
def terminalObj (A : Type u) : NomCat.{u, v} A :=
  of PUnit.{v + 1}

lemma terminalObj_def : terminalObj.{u, v} A = of PUnit.{v + 1} := rfl

@[simp]
lemma coe_terminalObj : (terminalObj.{u, v} A : Type v) = PUnit.{v + 1} := rfl

/-- The unique equivariant map from any nominal set to `terminalObj A`. -/
def toTerminal (X : NomCat.{u, v} A) : X ⟶ terminalObj.{u, v} A :=
  Hom.mk (fun _ ↦ PUnit.unit) (fun _ _ ↦ rfl)

lemma toTerminal_def (X : NomCat.{u, v} A) :
    toTerminal X = Hom.mk (fun _ ↦ PUnit.unit) (fun _ _ ↦ rfl) := rfl

@[simp]
lemma toTerminal_apply (X : NomCat.{u, v} A) (x : X) :
    toTerminal X x = PUnit.unit := rfl

/-- `terminalObj A` is a terminal object in `NomCat A`. -/
def isTerminalTerminalObj (A : Type u) : IsTerminal (terminalObj.{u, v} A) :=
  IsTerminal.ofUniqueHom (fun X ↦ toTerminal X) (fun _ _ ↦ by ext x; rfl)

lemma isTerminalTerminalObj_def :
    isTerminalTerminalObj.{u, v} A =
      IsTerminal.ofUniqueHom (fun X ↦ toTerminal X) (fun _ _ ↦ by ext x; rfl) := rfl

@[simp]
lemma isTerminalTerminalObj_from (X : NomCat.{u, v} A) :
    (isTerminalTerminalObj.{u, v} A).from X = toTerminal X := rfl

/-- `NomCat A` has a terminal object. -/
instance instHasTerminal : HasTerminal (NomCat.{u, v} A) :=
  (isTerminalTerminalObj.{u, v} A).hasTerminal

/-- Explicit binary Cartesian product object in `NomCat A`. -/
def prodObj (X Y : NomCat.{u, v} A) : NomCat.{u, v} A :=
  of (X × Y)

lemma prodObj_def (X Y : NomCat.{u, v} A) : prodObj X Y = of (X × Y) := rfl

@[simp]
lemma coe_prodObj (X Y : NomCat.{u, v} A) : (prodObj X Y : Type v) = (X × Y) := rfl

/-- First projection from the explicit binary product `prodObj X Y`. -/
def prodFst (X Y : NomCat.{u, v} A) : prodObj X Y ⟶ X :=
  Hom.mk Prod.fst (fun _ _ ↦ rfl)

lemma prodFst_def (X Y : NomCat.{u, v} A) : prodFst X Y = Hom.mk Prod.fst (fun _ _ ↦ rfl) := rfl

@[simp]
lemma prodFst_apply (X Y : NomCat.{u, v} A) (p : prodObj X Y) :
    prodFst X Y p = p.1 := rfl

/-- Second projection from the explicit binary product `prodObj X Y`. -/
def prodSnd (X Y : NomCat.{u, v} A) : prodObj X Y ⟶ Y :=
  Hom.mk Prod.snd (fun _ _ ↦ rfl)

lemma prodSnd_def (X Y : NomCat.{u, v} A) : prodSnd X Y = Hom.mk Prod.snd (fun _ _ ↦ rfl) := rfl

@[simp]
lemma prodSnd_apply (X Y : NomCat.{u, v} A) (p : prodObj X Y) :
    prodSnd X Y p = p.2 := rfl

/-- Universal pairing map into `prodObj X Y`. -/
def prodLift {W X Y : NomCat.{u, v} A} (f : W ⟶ X) (g : W ⟶ Y) : W ⟶ prodObj X Y :=
  Hom.mk (fun w ↦ (f w, g w)) (fun π w ↦ Prod.ext (Hom.equivariant f π w) (Hom.equivariant g π w))

lemma prodLift_def {W X Y : NomCat.{u, v} A} (f : W ⟶ X) (g : W ⟶ Y) :
    prodLift f g =
      Hom.mk (fun w ↦ (f w, g w))
        (fun π w ↦ Prod.ext (Hom.equivariant f π w) (Hom.equivariant g π w)) := rfl

@[simp]
lemma prodLift_apply {W X Y : NomCat.{u, v} A} (f : W ⟶ X) (g : W ⟶ Y) (w : W) :
    prodLift f g w = (f w, g w) := rfl

/-- Functorial action of `prodObj` on pairs of equivariant maps. -/
def prodMap {X₁ X₂ Y₁ Y₂ : NomCat.{u, v} A} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    prodObj X₁ X₂ ⟶ prodObj Y₁ Y₂ :=
  prodLift (prodFst X₁ X₂ ≫ f) (prodSnd X₁ X₂ ≫ g)

lemma prodMap_def {X₁ X₂ Y₁ Y₂ : NomCat.{u, v} A} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    prodMap f g = prodLift (prodFst X₁ X₂ ≫ f) (prodSnd X₁ X₂ ≫ g) := rfl

@[simp]
lemma prodMap_apply {X₁ X₂ Y₁ Y₂ : NomCat.{u, v} A} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : prodObj X₁ X₂) : prodMap f g p = (f p.1, g p.2) := rfl

/-- The explicit binary product fan on `prodObj X Y`. -/
def prodFan (X Y : NomCat.{u, v} A) : BinaryFan X Y :=
  BinaryFan.mk (prodFst X Y) (prodSnd X Y)

lemma prodFan_def (X Y : NomCat.{u, v} A) :
    prodFan X Y = BinaryFan.mk (prodFst X Y) (prodSnd X Y) := rfl

@[simp]
lemma prodFan_pt (X Y : NomCat.{u, v} A) : (prodFan X Y).pt = prodObj X Y := rfl

/-- `prodFan X Y` is a limit cone for `pair X Y` in `NomCat A`. -/
def isLimitProdFan (X Y : NomCat.{u, v} A) : IsLimit (prodFan X Y) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦ prodLift f g)
    (fun _ _ ↦ by ext w; rfl)
    (fun _ _ ↦ by ext w; rfl)
    (fun {T} f g m hm₁ hm₂ ↦ by
      apply hom_ext
      intro w
      apply Prod.ext
      · exact congrArg (fun k : T ⟶ X ↦ k w) hm₁
      · exact congrArg (fun k : T ⟶ Y ↦ k w) hm₂)

lemma isLimitProdFan_def (X Y : NomCat.{u, v} A) :
    isLimitProdFan X Y =
      BinaryFan.IsLimit.mk _ (fun f g ↦ prodLift f g)
        (fun _ _ ↦ by ext w; rfl)
        (fun _ _ ↦ by ext w; rfl)
        (fun {T} f g m hm₁ hm₂ ↦ by
          apply hom_ext
          intro w
          apply Prod.ext
          · exact congrArg (fun k : T ⟶ X ↦ k w) hm₁
          · exact congrArg (fun k : T ⟶ Y ↦ k w) hm₂) := rfl

/-- `NomCat A` has all binary products. -/
instance instHasBinaryProducts : HasBinaryProducts (NomCat.{u, v} A) := by
  have : ∀ {X Y : NomCat.{u, v} A}, HasLimit (pair X Y) :=
    fun {X Y} ↦ HasLimit.mk ⟨prodFan X Y, isLimitProdFan X Y⟩
  exact hasBinaryProducts_of_hasLimit_pair (NomCat.{u, v} A)

/-- The equalizer locus of two equivariant maps is invariant under finitary atom permutations. -/
lemma equalizer_inv {X Y : NomCat.{u, v} A} (f g : X ⟶ Y) :
    ∀ (π : ↥(Equiv.Perm.finitary A)) (x : X), f x = g x → f (π • x) = g (π • x) := by
  intro π x hx
  rw [Hom.equivariant f, Hom.equivariant g, hx]

/-- Explicit equalizer object of two parallel morphisms in `NomCat A`, constructed via
`EquivariantSub`. -/
def equalizerObj {X Y : NomCat.{u, v} A} (f g : X ⟶ Y) : NomCat.{u, v} A :=
  of (EquivariantSub A (fun x : X ↦ f x = g x) (equalizer_inv f g))

lemma equalizerObj_def {X Y : NomCat.{u, v} A} (f g : X ⟶ Y) :
    equalizerObj f g = of (EquivariantSub A (fun x : X ↦ f x = g x) (equalizer_inv f g)) := rfl

@[simp]
lemma coe_equalizerObj {X Y : NomCat.{u, v} A} (f g : X ⟶ Y) :
    (equalizerObj f g : Type v) =
      EquivariantSub A (fun x : X ↦ f x = g x) (equalizer_inv f g) := rfl

/-- Canonical inclusion morphism from `equalizerObj f g` into `X`. -/
def equalizerIota {X Y : NomCat.{u, v} A} (f g : X ⟶ Y) : equalizerObj f g ⟶ X :=
  Hom.mk EquivariantSub.val EquivariantSub.isEquivariant_val

lemma equalizerIota_def {X Y : NomCat.{u, v} A} (f g : X ⟶ Y) :
    equalizerIota f g = Hom.mk EquivariantSub.val EquivariantSub.isEquivariant_val := rfl

@[simp]
lemma equalizerIota_apply {X Y : NomCat.{u, v} A} (f g : X ⟶ Y) (s : equalizerObj f g) :
    equalizerIota f g s = s.val := rfl

/-- The explicit equalizer fork for `f g : X ⟶ Y`. -/
def equalizerFork {X Y : NomCat.{u, v} A} (f g : X ⟶ Y) : Fork f g :=
  Fork.ofι (equalizerIota f g) (by ext s; exact s.prop)

lemma equalizerFork_def {X Y : NomCat.{u, v} A} (f g : X ⟶ Y) :
    equalizerFork f g = Fork.ofι (equalizerIota f g) (by ext s; exact s.prop) := rfl

@[simp]
lemma equalizerFork_ι {X Y : NomCat.{u, v} A} (f g : X ⟶ Y) :
    (equalizerFork f g).ι = equalizerIota f g := rfl

/-- `equalizerFork f g` is a limit cone in `NomCat A`. -/
def isLimitEqualizerFork {X Y : NomCat.{u, v} A} (f g : X ⟶ Y) :
    IsLimit (equalizerFork f g) :=
  Fork.IsLimit.mk _
    (fun s ↦ Hom.mk
      (fun w ↦ (⟨s.ι w, congrArg (fun k : s.pt ⟶ Y ↦ k w) s.condition⟩ : equalizerObj f g))
      (fun π w ↦ EquivariantSub.ext (Hom.equivariant s.ι π w)))
    (fun _ ↦ by ext w; rfl)
    (fun s m hm ↦ by
      apply hom_ext
      intro w
      apply EquivariantSub.ext
      exact congrArg (fun k : s.pt ⟶ X ↦ k w) hm)

lemma isLimitEqualizerFork_def {X Y : NomCat.{u, v} A} (f g : X ⟶ Y) :
    isLimitEqualizerFork f g =
      Fork.IsLimit.mk _
        (fun s : Fork f g ↦ Hom.mk
          (fun w ↦ (⟨s.ι w, congrArg (fun k : s.pt ⟶ Y ↦ k w) s.condition⟩ : equalizerObj f g))
          (fun π w ↦ EquivariantSub.ext (Hom.equivariant s.ι π w)))
        (fun _ ↦ by ext w; rfl)
        (fun s m hm ↦ by
          apply hom_ext
          intro w
          apply EquivariantSub.ext
          exact congrArg (fun k : s.pt ⟶ X ↦ k w) hm) := rfl

/-- `NomCat A` has all equalizers. -/
instance instHasEqualizers : HasEqualizers (NomCat.{u, v} A) := by
  have : ∀ {X Y : NomCat.{u, v} A} {f g : X ⟶ Y}, HasLimit (parallelPair f g) :=
    fun {X Y f g} ↦ HasLimit.mk ⟨equalizerFork f g, isLimitEqualizerFork f g⟩
  exact hasEqualizers_of_hasLimit_parallelPair (NomCat.{u, v} A)

/-- The pullback locus of a cospan of equivariant maps is invariant under finitary atom
permutations. -/
lemma pullback_inv {X Y Z : NomCat.{u, v} A} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∀ (π : ↥(Equiv.Perm.finitary A)) (p : X × Y),
      f p.1 = g p.2 → f (π • p).1 = g (π • p).2 := by
  intro π p hp
  change f (π • p.1) = g (π • p.2)
  rw [Hom.equivariant f, Hom.equivariant g, hp]

/-- Explicit pullback object of a cospan `X ⟶ Z ⟵ Y` in `NomCat A`, constructed via
`EquivariantSub`. -/
def pullbackObj {X Y Z : NomCat.{u, v} A} (f : X ⟶ Z) (g : Y ⟶ Z) : NomCat.{u, v} A :=
  of (EquivariantSub A (fun p : X × Y ↦ f p.1 = g p.2) (pullback_inv f g))

lemma pullbackObj_def {X Y Z : NomCat.{u, v} A} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pullbackObj f g =
      of (EquivariantSub A (fun p : X × Y ↦ f p.1 = g p.2) (pullback_inv f g)) := rfl

@[simp]
lemma coe_pullbackObj {X Y Z : NomCat.{u, v} A} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (pullbackObj f g : Type v) =
      EquivariantSub A (fun p : X × Y ↦ f p.1 = g p.2) (pullback_inv f g) := rfl

/-- First projection from the explicit pullback `pullbackObj f g`. -/
def pullbackFst {X Y Z : NomCat.{u, v} A} (f : X ⟶ Z) (g : Y ⟶ Z) : pullbackObj f g ⟶ X :=
  Hom.mk (fun s : pullbackObj f g ↦ s.val.1) (fun _ _ ↦ rfl)

lemma pullbackFst_def {X Y Z : NomCat.{u, v} A} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pullbackFst f g = Hom.mk (fun s : pullbackObj f g ↦ s.val.1) (fun _ _ ↦ rfl) := rfl

@[simp]
lemma pullbackFst_apply {X Y Z : NomCat.{u, v} A} (f : X ⟶ Z) (g : Y ⟶ Z)
    (s : pullbackObj f g) : pullbackFst f g s = s.val.1 := rfl

/-- Second projection from the explicit pullback `pullbackObj f g`. -/
def pullbackSnd {X Y Z : NomCat.{u, v} A} (f : X ⟶ Z) (g : Y ⟶ Z) : pullbackObj f g ⟶ Y :=
  Hom.mk (fun s : pullbackObj f g ↦ s.val.2) (fun _ _ ↦ rfl)

lemma pullbackSnd_def {X Y Z : NomCat.{u, v} A} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pullbackSnd f g = Hom.mk (fun s : pullbackObj f g ↦ s.val.2) (fun _ _ ↦ rfl) := rfl

@[simp]
lemma pullbackSnd_apply {X Y Z : NomCat.{u, v} A} (f : X ⟶ Z) (g : Y ⟶ Z)
    (s : pullbackObj f g) : pullbackSnd f g s = s.val.2 := rfl

/-- The explicit pullback cone for a cospan `f : X ⟶ Z` and `g : Y ⟶ Z`. -/
def pullbackCone {X Y Z : NomCat.{u, v} A} (f : X ⟶ Z) (g : Y ⟶ Z) : PullbackCone f g :=
  PullbackCone.mk (pullbackFst f g) (pullbackSnd f g) (by ext s; exact s.prop)

lemma pullbackCone_def {X Y Z : NomCat.{u, v} A} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pullbackCone f g =
      PullbackCone.mk (pullbackFst f g) (pullbackSnd f g) (by ext s; exact s.prop) := rfl

@[simp]
lemma pullbackCone_fst {X Y Z : NomCat.{u, v} A} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (pullbackCone f g).fst = pullbackFst f g := rfl

@[simp]
lemma pullbackCone_snd {X Y Z : NomCat.{u, v} A} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (pullbackCone f g).snd = pullbackSnd f g := rfl

/-- `pullbackCone f g` is a limit cone in `NomCat A`. -/
def isLimitPullbackCone {X Y Z : NomCat.{u, v} A} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsLimit (pullbackCone f g) :=
  PullbackCone.IsLimit.mk _
    (fun s ↦ Hom.mk
      (fun w ↦ (⟨(s.fst w, s.snd w),
        congrArg (fun k : s.pt ⟶ Z ↦ k w) s.condition⟩ : pullbackObj f g))
      (fun π w ↦
        EquivariantSub.ext (Prod.ext (Hom.equivariant s.fst π w) (Hom.equivariant s.snd π w))))
    (fun _ ↦ by ext w; rfl)
    (fun _ ↦ by ext w; rfl)
    (fun s m hm₁ hm₂ ↦ by
      apply hom_ext
      intro w
      apply EquivariantSub.ext
      apply Prod.ext
      · exact congrArg (fun k : s.pt ⟶ X ↦ k w) hm₁
      · exact congrArg (fun k : s.pt ⟶ Y ↦ k w) hm₂)

lemma isLimitPullbackCone_def {X Y Z : NomCat.{u, v} A} (f : X ⟶ Z) (g : Y ⟶ Z) :
    isLimitPullbackCone f g =
      PullbackCone.IsLimit.mk _
        (fun s : PullbackCone f g ↦ Hom.mk
          (fun w ↦ (⟨(s.fst w, s.snd w),
            congrArg (fun k : s.pt ⟶ Z ↦ k w) s.condition⟩ : pullbackObj f g))
          (fun π w ↦ EquivariantSub.ext
            (Prod.ext (Hom.equivariant s.fst π w) (Hom.equivariant s.snd π w))))
        (fun _ ↦ by ext w; rfl)
        (fun _ ↦ by ext w; rfl)
        (fun s m hm₁ hm₂ ↦ by
          apply hom_ext
          intro w
          apply EquivariantSub.ext
          apply Prod.ext
          · exact congrArg (fun k : s.pt ⟶ X ↦ k w) hm₁
          · exact congrArg (fun k : s.pt ⟶ Y ↦ k w) hm₂) := rfl

/-- `NomCat A` has all pullbacks. -/
instance instHasPullbacks : HasPullbacks (NomCat.{u, v} A) := by
  have : ∀ {X Y Z : NomCat.{u, v} A} {f : X ⟶ Z} {g : Y ⟶ Z}, HasLimit (cospan f g) :=
    fun {X Y Z f g} ↦ HasLimit.mk ⟨pullbackCone f g, isLimitPullbackCone f g⟩
  exact hasPullbacks_of_hasLimit_cospan (NomCat.{u, v} A)

/-- `NomCat A` has all finite products. -/
instance instHasFiniteProducts : HasFiniteProducts (NomCat.{u, v} A) :=
  hasFiniteProducts_of_has_binary_and_terminal

/-- `NomCat A` has all finite limits. -/
instance instHasFiniteLimits : HasFiniteLimits (NomCat.{u, v} A) :=
  hasFiniteLimits_of_hasEqualizers_and_finite_products

end FiniteLimits

end NomCat

end Nominal
