module

public import Mathlib.ModelTheory.Basic
public import Mathlib.ModelTheory.LanguageMap
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Categories of First-Order Structures, Factorisation Data, and Equality Expansion

This module develops the categorical infrastructure for first-order `L`-structures and
relational languages with constants:

1. `FirstOrder.Language.IsRelationalWithConstants`: languages whose function symbols of
   positive arity are empty (allowing arbitrary constant symbols `L.Constants = L.Functions 0`
   and relation symbols of arbitrary arity).
2. `FirstOrder.Language.Struc`: the concrete category of `L`-structures in universe `w` with
   `L`-homomorphisms (`FirstOrder.Language.Struc.Hom`) as morphisms, together with its
   isomorphism equivalence to `L.Equiv`.
3. `FirstOrder.Language.IsStrongRelHom`, `FirstOrder.Language.IsStrongInjective`,
   `FirstOrder.Language.surjectiveHom`, and `FirstOrder.Language.strongInjectiveHom`:
   strong homomorphisms, their correspondence with `L.Embedding`, stability under
   isomorphisms and composition, epi/mono properties, image factorisation
   (`imageStruc`, `imageFactorE`, `imageFactorM`), and unique diagonal lifting
   (`existsUnique_lift_surjective_strongInjective`).
4. `FirstOrder.Language.withEqRel`: the universe-preserving expansion adjoining a binary
   equality relation symbol (`withEqRel.eqRel`), its canonical interpretation
   `withEqRelStructure`, the discrete translation functor `Struc.withEqRelFunctor`, the
   reduct functor `Struc.reductWithEqRel`, the characterization of strong homomorphisms on
   the expansion as strong injective homomorphisms on the base language, and a concrete
   witness on `Bool`.

All results are proved under standard Lean axioms.

## Main declarations

- `FirstOrder.Language.IsRelationalWithConstants`,
  `FirstOrder.Language.isEmpty_functions_of_ne_zero`
- `FirstOrder.Language.Struc`, `FirstOrder.Language.Struc.of`,
  `FirstOrder.Language.Struc.Hom`, `FirstOrder.Language.Struc.toHom`,
  `FirstOrder.Language.Struc.ofHom`, `FirstOrder.Language.Struc.instCategory`,
  `FirstOrder.Language.Struc.instConcreteCategory`, `FirstOrder.Language.Struc.isoEquiv`
- `FirstOrder.Language.IsStrongRelHom`, `FirstOrder.Language.IsStrongInjective`,
  `FirstOrder.Language.Embedding.toHom_isStrongInjective`,
  `FirstOrder.Language.IsStrongInjective.toEmbedding`
- `FirstOrder.Language.surjectiveHom`, `FirstOrder.Language.strongInjectiveHom`,
  `FirstOrder.Language.imageStructure`, `FirstOrder.Language.imageStruc`,
  `FirstOrder.Language.imageFactorE`, `FirstOrder.Language.imageFactorM`,
  `FirstOrder.Language.existsUnique_lift_surjective_strongInjective`
- `FirstOrder.Language.withEqRel`, `FirstOrder.Language.withEqRel.eqRel`,
  `FirstOrder.Language.withEqRel.ofRel`, `FirstOrder.Language.withEqRelStructure`,
  `FirstOrder.Language.Struc.withEqRel`, `FirstOrder.Language.Struc.withEqRelFunctor`,
  `FirstOrder.Language.Struc.reductWithEqRel`, `FirstOrder.Language.Struc.homWithEqRelEquiv`,
  `FirstOrder.Language.isStrongRelHom_withEqRel_iff`
-/

@[expose] public section

open CategoryTheory

namespace FirstOrder.Language

/-! ### Relational languages with constants -/

section RelationalWithConstants

universe u v

/-- A first-order language is relational with constants when it has no function symbols of
strictly positive arity (constants `L.Functions 0` and relations of any arity are allowed). -/
class IsRelationalWithConstants (L : Language.{u, v}) : Prop where
  /-- Every positive-arity function symbol type is empty. -/
  isEmpty_functions_succ : ∀ n : ℕ, IsEmpty (L.Functions (n + 1))

/-- Every purely relational language is relational with constants. -/
instance IsRelationalWithConstants.of_isRelational (L : Language.{u, v}) [h : L.IsRelational] :
    L.IsRelationalWithConstants where
  isEmpty_functions_succ n := h (n + 1)

/-- In a relational language with constants, the function symbol type of every nonzero arity
is empty. -/
theorem isEmpty_functions_of_ne_zero (L : Language.{u, v}) [L.IsRelationalWithConstants]
    {n : ℕ} (hn : n ≠ 0) : IsEmpty (L.Functions n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact IsRelationalWithConstants.isEmpty_functions_succ k

end RelationalWithConstants

/-! ### Category of `L`-structures -/

/-- Bundled `L`-structures with carriers in universe `w`. -/
structure Struc.{w, u, v} (L : Language.{u, v}) : Type (max u v (w + 1)) where
  /-- The underlying carrier type. -/
  carrier : Type w
  /-- The `L`-structure on the carrier. -/
  [str : L.Structure carrier]

universe u v w

section StrucCategory

variable {L : Language.{u, v}}

/-- Coercion from a bundled `L`-structure to its underlying carrier type. -/
instance Struc.instCoeSort : CoeSort (Struc.{w} L) (Type w) :=
  ⟨Struc.carrier⟩

/-- The canonical `L`-structure on the carrier of a bundled structure `A : Struc L`. -/
instance Struc.instStructure (A : Struc.{w} L) : L.Structure A :=
  A.str

/-- Construct a bundled `L`-structure from a type equipped with an `L.Structure` instance. -/
def Struc.of (α : Type w) [L.Structure α] : Struc.{w} L :=
  ⟨α⟩

/-- The underlying carrier of `Struc.of α` is `α`. -/
@[simp] theorem Struc.of_carrier (α : Type w) [L.Structure α] :
    (Struc.of (L := L) α).carrier = α :=
  rfl

/-- The type of morphisms in `Struc.{w} L`, bundling an `L`-homomorphism between carriers. -/
@[ext]
structure Struc.Hom (A B : Struc.{w} L) where
  /-- The underlying `L`-homomorphism. -/
  hom' : A.carrier →[L] B.carrier

/-- Category instance on `Struc.{w} L` with `L`-homomorphisms as morphisms. -/
instance Struc.instCategory : Category.{w} (Struc.{w} L) where
  Hom A B := Struc.Hom A B
  id A := ⟨Hom.id L A.carrier⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- `Struc.{w} L` is a concrete category with morphisms given by `L`-homomorphisms. -/
instance Struc.instConcreteCategory :
    ConcreteCategory (Struc.{w} L) (fun A B ↦ A.carrier →[L] B.carrier) where
  hom f := f.hom'
  ofHom f := ⟨f⟩

/-- Turn a morphism in `Struc.{w} L` back into an `L`-homomorphism. -/
abbrev Struc.Hom.hom {A B : Struc.{w} L} (f : Struc.Hom A B) : A.carrier →[L] B.carrier :=
  ConcreteCategory.hom (C := Struc.{w} L) f

/-- Extract the underlying `L`-homomorphism from a morphism `f : A ⟶ B` in `Struc.{w} L`. -/
abbrev Struc.toHom {A B : Struc.{w} L} (f : A ⟶ B) : A.carrier →[L] B.carrier :=
  ConcreteCategory.hom (C := Struc.{w} L) f

/-- Construct a morphism in `Struc.{w} L` from an `L`-homomorphism. -/
abbrev Struc.ofHom {A B : Struc.{w} L} (f : A.carrier →[L] B.carrier) : A ⟶ B :=
  ConcreteCategory.ofHom (C := Struc.{w} L) f

/-- The underlying `L`-homomorphism of the identity morphism in `Struc L` is `Hom.id`. -/
@[simp] theorem Struc.hom_id (A : Struc.{w} L) :
    Struc.toHom (𝟙 A : A ⟶ A) = Hom.id L A.carrier :=
  rfl

/-- The underlying `L`-homomorphism of a composite morphism in `Struc L` is `Hom.comp`. -/
@[simp] theorem Struc.hom_comp {A B C : Struc.{w} L} (f : A ⟶ B) (g : B ⟶ C) :
    Struc.toHom (f ≫ g) = (Struc.toHom g).comp (Struc.toHom f) :=
  rfl

/-- Evaluating a `Struc.ofHom` morphism agrees with evaluating the underlying `L`-homomorphism. -/
@[simp] theorem Struc.ofHom_apply {A B : Struc.{w} L} (f : A.carrier →[L] B.carrier) (x : A) :
    (Struc.ofHom f) x = f x :=
  rfl

/-- Applying the identity morphism in `Struc L` is the identity function. -/
theorem Struc.id_apply (A : Struc.{w} L) (x : A) :
    (𝟙 A : A ⟶ A) x = x :=
  rfl

/-- Applying a composite morphism in `Struc L` evaluates the factors in diagram order. -/
theorem Struc.comp_apply {A B C : Struc.{w} L} (f : A ⟶ B) (g : B ⟶ C) (x : A) :
    (f ≫ g) x = g (f x) :=
  rfl

/-- Two morphisms in `Struc L` are equal if they agree pointwise on the carrier. -/
theorem Struc.hom_ext {A B : Struc.{w} L} {f g : A ⟶ B} (h : ∀ x : A, f x = g x) :
    f = g :=
  ConcreteCategory.hom_ext _ _ h

/-- Categorical isomorphisms in `Struc L` correspond bijectively to `L`-isomorphisms
`A.carrier ≃[L] B.carrier`. -/
def Struc.isoEquiv {A B : Struc.{w} L} : (A ≅ B) ≃ (A.carrier ≃[L] B.carrier) where
  toFun e :=
    { toFun := e.hom
      invFun := e.inv
      left_inv := fun x ↦ by
        have h := ConcreteCategory.congr_hom e.hom_inv_id x
        simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply] at h
        exact h
      right_inv := fun y ↦ by
        have h := ConcreteCategory.congr_hom e.inv_hom_id y
        simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply] at h
        exact h
      map_fun' := (Struc.toHom e.hom).map_fun'
      map_rel' := fun R x ↦
        ⟨fun h ↦ by
          have h' := (Struc.toHom e.inv).map_rel R (e.hom ∘ x) h
          have hcomp : (e.inv ∘ e.hom ∘ x) = x := by
            funext i
            have hi := ConcreteCategory.congr_hom e.hom_inv_id (x i)
            simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply] at hi
            exact hi
          rwa [hcomp] at h',
         (Struc.toHom e.hom).map_rel R x⟩ }
  invFun e :=
    { hom := Struc.ofHom e.toHom
      inv := Struc.ofHom e.symm.toHom
      hom_inv_id := by
        ext x
        exact e.left_inv x
      inv_hom_id := by
        ext y
        exact e.right_inv y }
  left_inv e := by
    apply Iso.ext
    ext x
    rfl
  right_inv e := by
    ext x
    rfl

/-- Applying `Struc.isoEquiv e` agrees with `e.hom`. -/
@[simp] theorem Struc.isoEquiv_apply {A B : Struc.{w} L} (e : A ≅ B) (x : A) :
    Struc.isoEquiv e x = e.hom x :=
  rfl

/-- Applying `(Struc.isoEquiv e).symm` agrees with `e.inv`. -/
@[simp] theorem Struc.isoEquiv_symm_apply {A B : Struc.{w} L} (e : A ≅ B) (y : B) :
    (Struc.isoEquiv e).symm y = e.inv y :=
  rfl

/-- The forward morphism of `Struc.isoEquiv.symm e` is `Struc.ofHom e.toHom`. -/
@[simp] theorem Struc.isoEquiv_symm_hom {A B : Struc.{w} L} (e : A.carrier ≃[L] B.carrier) :
    (Struc.isoEquiv.symm e).hom = Struc.ofHom e.toHom :=
  rfl

/-- The inverse morphism of `Struc.isoEquiv.symm e` is `Struc.ofHom e.symm.toHom`. -/
@[simp] theorem Struc.isoEquiv_symm_inv {A B : Struc.{w} L} (e : A.carrier ≃[L] B.carrier) :
    (Struc.isoEquiv.symm e).inv = Struc.ofHom e.symm.toHom :=
  rfl

end StrucCategory

/-! ### Strong homomorphisms, morphism properties, and image factorisation -/

section StrongHomAndFactorization

variable {L : Language.{u, v}}

/-- An `L`-homomorphism `f : A →[L] B` is strong when it reflects every relation symbol of `L`. -/
def IsStrongRelHom {A B : Type*} [L.Structure A] [L.Structure B] (f : A →[L] B) : Prop :=
  ∀ ⦃n : ℕ⦄ (R : L.Relations n) (x : Fin n → A),
    Structure.RelMap R (f ∘ x) → Structure.RelMap R x

/-- A homomorphism is strong iff it both preserves and reflects every relation symbol. -/
theorem isStrongRelHom_iff {A B : Type*} [L.Structure A] [L.Structure B] (f : A →[L] B) :
    IsStrongRelHom f ↔
      ∀ ⦃n : ℕ⦄ (R : L.Relations n) (x : Fin n → A),
        Structure.RelMap R (f ∘ x) ↔ Structure.RelMap R x :=
  ⟨fun hf _ R x ↦ ⟨hf R x, f.map_rel R x⟩, fun hf _ R x h ↦ (hf R x).mp h⟩

/-- The identity homomorphism is strong. -/
theorem isStrongRelHom_id (A : Type*) [L.Structure A] : IsStrongRelHom (Hom.id L A) :=
  fun _ _ _ h ↦ h

/-- The composite of strong homomorphisms is strong. -/
theorem IsStrongRelHom.comp {A B C : Type*} [L.Structure A] [L.Structure B] [L.Structure C]
    {f : A →[L] B} {g : B →[L] C} (hf : IsStrongRelHom f) (hg : IsStrongRelHom g) :
    IsStrongRelHom (g.comp f) :=
  fun _ R x h ↦ hf R x (hg R (f ∘ x) h)

/-- An `L`-homomorphism is strong injective when it is both injective and strong. -/
def IsStrongInjective {A B : Type*} [L.Structure A] [L.Structure B] (f : A →[L] B) : Prop :=
  Function.Injective f ∧ IsStrongRelHom f

/-- The identity homomorphism is strong injective. -/
theorem isStrongInjective_id (A : Type*) [L.Structure A] : IsStrongInjective (Hom.id L A) :=
  ⟨Function.injective_id, isStrongRelHom_id A⟩

/-- The composite of strong injective homomorphisms is strong injective. -/
theorem IsStrongInjective.comp {A B C : Type*} [L.Structure A] [L.Structure B] [L.Structure C]
    {f : A →[L] B} {g : B →[L] C} (hf : IsStrongInjective f) (hg : IsStrongInjective g) :
    IsStrongInjective (g.comp f) :=
  ⟨hg.1.comp hf.1, hf.2.comp hg.2⟩

/-- The underlying homomorphism of an `L`-embedding is strong injective. -/
theorem Embedding.toHom_isStrongInjective {A B : Type*} [L.Structure A] [L.Structure B]
    (f : A ↪[L] B) : IsStrongInjective f.toHom :=
  ⟨f.injective, fun _ R x h ↦ (f.map_rel R x).mp h⟩

/-- Every strong injective `L`-homomorphism defines an `L`-embedding. -/
def IsStrongInjective.toEmbedding {A B : Type*} [L.Structure A] [L.Structure B]
    {f : A →[L] B} (hf : IsStrongInjective f) : A ↪[L] B where
  toFun := f
  inj' := hf.1
  map_fun' := f.map_fun'
  map_rel' R x := ⟨hf.2 R x, f.map_rel R x⟩

/-- Coercing `hf.toEmbedding` to a function recovers `f`. -/
@[simp] theorem IsStrongInjective.coe_toEmbedding {A B : Type*} [L.Structure A] [L.Structure B]
    {f : A →[L] B} (hf : IsStrongInjective f) : (hf.toEmbedding : A → B) = f :=
  rfl

/-- Converting `hf.toEmbedding` back to a homomorphism recovers `f`. -/
@[simp] theorem IsStrongInjective.toEmbedding_toHom {A B : Type*} [L.Structure A] [L.Structure B]
    {f : A →[L] B} (hf : IsStrongInjective f) : hf.toEmbedding.toHom = f :=
  rfl

/-- Round-tripping an `L`-embedding through `toHom_isStrongInjective` and `toEmbedding` is the
identity. -/
@[simp] theorem Embedding.toHom_isStrongInjective_toEmbedding {A B : Type*}
    [L.Structure A] [L.Structure B] (f : A ↪[L] B) :
    f.toHom_isStrongInjective.toEmbedding = f :=
  rfl

/-- The morphism property of surjective `L`-homomorphisms in `Struc.{w} L`. -/
def surjectiveHom (L : Language.{u, v}) : MorphismProperty (Struc.{w} L) :=
  fun _ _ f ↦ Function.Surjective f

/-- The morphism property of strong injective `L`-homomorphisms in `Struc.{w} L`. -/
def strongInjectiveHom (L : Language.{u, v}) : MorphismProperty (Struc.{w} L) :=
  fun _ _ f ↦ IsStrongInjective (Struc.toHom f)

/-- Characterization of `surjectiveHom`. -/
@[simp] theorem surjectiveHom_iff {A B : Struc.{w} L} (f : A ⟶ B) :
    surjectiveHom L f ↔ Function.Surjective f :=
  Iff.rfl

/-- Characterization of `strongInjectiveHom`. -/
@[simp] theorem strongInjectiveHom_iff {A B : Struc.{w} L} (f : A ⟶ B) :
    strongInjectiveHom L f ↔ IsStrongInjective (Struc.toHom f) :=
  Iff.rfl

/-- Every isomorphism in `Struc L` is a surjective homomorphism. -/
theorem surjectiveHom_of_isIso {A B : Struc.{w} L} (f : A ⟶ B) [IsIso f] :
    surjectiveHom L f := by
  intro b
  refine ⟨(inv f) b, ?_⟩
  have h := ConcreteCategory.congr_hom (IsIso.inv_hom_id (f := f)) b
  simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply] at h
  exact h

/-- Every isomorphism in `Struc L` is a strong injective homomorphism. -/
theorem strongInjectiveHom_of_isIso {A B : Struc.{w} L} (f : A ⟶ B) [IsIso f] :
    strongInjectiveHom L f := by
  refine ⟨fun a₁ a₂ h ↦ ?_, fun n R x h ↦ ?_⟩
  · have h₁ := ConcreteCategory.congr_hom (IsIso.hom_inv_id (f := f)) a₁
    have h₂ := ConcreteCategory.congr_hom (IsIso.hom_inv_id (f := f)) a₂
    simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply] at h₁ h₂
    rw [← h₁, ← h₂, h]
  · have h' := (Struc.toHom (inv f)).map_rel R (f ∘ x) h
    have hcomp : (inv f ∘ f ∘ x) = x := by
      funext i
      have hi := ConcreteCategory.congr_hom (IsIso.hom_inv_id (f := f)) (x i)
      simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply] at hi
      exact hi
    rwa [hcomp] at h'

/-- Surjective homomorphisms in `Struc L` are closed under composition. -/
theorem surjectiveHom_comp {A B C : Struc.{w} L} {f : A ⟶ B} {g : B ⟶ C}
    (hf : surjectiveHom L f) (hg : surjectiveHom L g) :
    surjectiveHom L (f ≫ g) :=
  hg.comp hf

/-- Strong injective homomorphisms in `Struc L` are closed under composition. -/
theorem strongInjectiveHom_comp {A B C : Struc.{w} L} {f : A ⟶ B} {g : B ⟶ C}
    (hf : strongInjectiveHom L f) (hg : strongInjectiveHom L g) :
    strongInjectiveHom L (f ≫ g) :=
  hf.comp hg

/-- Every surjective homomorphism in `Struc L` is an epimorphism. -/
theorem epi_of_surjectiveHom {A B : Struc.{w} L} {f : A ⟶ B} (hf : surjectiveHom L f) :
    Epi f where
  left_cancellation {C} g h hfg := by
    ext b
    obtain ⟨a, rfl⟩ := hf b
    have ha := ConcreteCategory.congr_hom hfg a
    simp only [CategoryTheory.comp_apply] at ha
    exact ha

/-- Every strong injective homomorphism in `Struc L` is a monomorphism. -/
theorem mono_of_strongInjectiveHom {A B : Struc.{w} L} {f : A ⟶ B}
    (hf : strongInjectiveHom L f) : Mono f where
  right_cancellation {C} g h hgf := by
    ext c
    apply hf.1
    have hc := ConcreteCategory.congr_hom hgf c
    simp only [CategoryTheory.comp_apply] at hc
    exact hc

/-- The induced `L`-structure on the set-theoretic range `Set.range f` of a homomorphism
`f : A →[L] B`, inheriting functions and relations from the codomain `B`. -/
@[instance_reducible]
noncomputable def imageStructure {A B : Type*} [L.Structure A] [L.Structure B]
    (f : A →[L] B) : L.Structure (Set.range f) where
  funMap F y :=
    ⟨Structure.funMap F (Subtype.val ∘ y), by
      have hmem : ∀ i, ∃ a : A, f a = (y i).1 := fun i ↦ (y i).2
      choose a ha using hmem
      refine ⟨Structure.funMap F a, ?_⟩
      rw [f.map_fun]
      congr 1
      funext i
      exact ha i⟩
  RelMap R y := Structure.RelMap R (Subtype.val ∘ y)

/-- The image of a morphism `f : A ⟶ B` as an object of `Struc.{w} L`. -/
noncomputable def imageStruc {A B : Struc.{w} L} (f : A ⟶ B) : Struc.{w} L :=
  { carrier := Set.range (Struc.toHom f), str := imageStructure (Struc.toHom f) }

/-- The surjective factor `A ⟶ imageStruc f` of a morphism `f : A ⟶ B` in `Struc L`. -/
noncomputable def imageFactorE {A B : Struc.{w} L} (f : A ⟶ B) : A ⟶ imageStruc f :=
  Struc.ofHom
    { toFun := fun a ↦ ⟨f a, a, rfl⟩
      map_fun' := fun F x ↦ by
        apply Subtype.ext
        exact (Struc.toHom f).map_fun F x
      map_rel' := fun R x h ↦ (Struc.toHom f).map_rel R x h }

/-- The strong injective factor `imageStruc f ⟶ B` of a morphism `f : A ⟶ B` in `Struc L`. -/
noncomputable def imageFactorM {A B : Struc.{w} L} (f : A ⟶ B) : imageStruc f ⟶ B :=
  Struc.ofHom
    { toFun := fun y ↦ y.1
      map_fun' := fun _ _ ↦ rfl
      map_rel' := fun _ _ h ↦ h }

/-- Evaluation of `imageFactorE f` on an element `a : A`. -/
@[simp] theorem imageFactorE_apply {A B : Struc.{w} L} (f : A ⟶ B) (a : A) :
    (imageFactorE f a).1 = f a :=
  rfl

/-- Evaluation of `imageFactorM f` on an element `y : imageStruc f`. -/
@[simp] theorem imageFactorM_apply {A B : Struc.{w} L} (f : A ⟶ B) (y : imageStruc f) :
    imageFactorM f y = y.1 :=
  rfl

/-- The image factorisation of `f` composes back to `f`. -/
@[simp] theorem imageFactorE_comp_imageFactorM {A B : Struc.{w} L} (f : A ⟶ B) :
    imageFactorE f ≫ imageFactorM f = f := by
  ext a
  rfl

/-- The first factor `imageFactorE f` is a surjective homomorphism. -/
theorem surjectiveHom_imageFactorE {A B : Struc.{w} L} (f : A ⟶ B) :
    surjectiveHom L (imageFactorE f) := by
  rintro ⟨b, a, rfl⟩
  exact ⟨a, rfl⟩

/-- The second factor `imageFactorM f` is a strong injective homomorphism. -/
theorem strongInjectiveHom_imageFactorM {A B : Struc.{w} L} (f : A ⟶ B) :
    strongInjectiveHom L (imageFactorM f) :=
  ⟨Subtype.val_injective, fun _ _ _ h ↦ h⟩

/-- Unique diagonal lifting property for surjective homomorphisms on the left against strong
injective homomorphisms on the right in `Struc L`. -/
theorem existsUnique_lift_surjective_strongInjective {A B C D : Struc.{w} L}
    {e : A ⟶ B} {m : C ⟶ D} (he : surjectiveHom L e) (hm : strongInjectiveHom L m)
    (u : A ⟶ C) (v : B ⟶ D) (hsq : u ≫ m = e ≫ v) :
    ∃! d : B ⟶ C, e ≫ d = u ∧ d ≫ m = v := by
  classical
  let dFun : B → C := fun b ↦ u (Classical.choose (he b))
  have hdm : ∀ b : B, m (dFun b) = v b := fun b ↦ by
    have hcomm := ConcreteCategory.congr_hom hsq (Classical.choose (he b))
    simp only [CategoryTheory.comp_apply] at hcomm
    rw [show dFun b = u (Classical.choose (he b)) from rfl, hcomm,
      Classical.choose_spec (he b)]
  let d : B ⟶ C :=
    Struc.ofHom
      { toFun := dFun
        map_fun' := fun F y ↦ by
          apply hm.1
          change m (dFun (Structure.funMap F y)) = m (Structure.funMap F (dFun ∘ y))
          rw [hdm, (Struc.toHom v).map_fun, (Struc.toHom m).map_fun]
          congr 1
          funext i
          exact (hdm (y i)).symm
        map_rel' := fun R y hy ↦ by
          apply hm.2 R (dFun ∘ y)
          have hcomp : (m ∘ dFun ∘ y) = v ∘ y := funext fun i ↦ hdm (y i)
          rw [hcomp]
          exact (Struc.toHom v).map_rel R y hy }
  have hd_apply : ∀ b : B, d b = dFun b := fun _ ↦ rfl
  refine ⟨d, ⟨?_, ?_⟩, ?_⟩
  · ext a
    apply hm.1
    have ha := ConcreteCategory.congr_hom hsq a
    simp only [CategoryTheory.comp_apply] at ha ⊢
    rw [hd_apply, hdm (e a), ha]
  · ext b
    simp only [CategoryTheory.comp_apply]
    exact hdm b
  · rintro d' ⟨_, hd'm⟩
    ext b
    apply hm.1
    have hb := ConcreteCategory.congr_hom hd'm b
    simp only [CategoryTheory.comp_apply] at hb
    rw [hb, hd_apply, hdm b]

end StrongHomAndFactorization

/-! ### Equality-relation expansion `L.withEqRel` and discrete translation -/

section WithEqRel

/-- The expansion of a first-order language `L` by a fresh binary relation symbol (representing
equality) without increasing either universe parameter. -/
def withEqRel (L : Language.{u, v}) : Language.{u, v} where
  Functions := L.Functions
  Relations n :=
    match n with
    | 2 => Option (L.Relations 2)
    | n => L.Relations n

/-- The distinguished binary equality relation symbol in `L.withEqRel`. -/
def withEqRel.eqRel (L : Language.{u, v}) : L.withEqRel.Relations 2 :=
  none

/-- The canonical language embedding `L →ᴸ L.withEqRel` sending each symbol of `L` to its
copy in `L.withEqRel`. -/
def withEqRel.ofRel (L : Language.{u, v}) : L →ᴸ L.withEqRel where
  onFunction _ f := f
  onRelation n :=
    match n with
    | 0 => id
    | 1 => id
    | 2 => some
    | _ + 3 => id

/-- The canonical language map `withEqRel.ofRel L` is injective on symbols. -/
theorem withEqRel.ofRel_injective (L : Language.{u, v}) :
    (withEqRel.ofRel L).Injective where
  onFunction {n} := Function.injective_id
  onRelation {n} := by
    match n with
    | 0 => exact Function.injective_id
    | 1 => exact Function.injective_id
    | 2 => exact Option.some_injective _
    | _ + 3 => exact Function.injective_id

/-- If `L` is relational with constants, so is `L.withEqRel`. -/
instance withEqRel.instIsRelationalWithConstants (L : Language.{u, v})
    [L.IsRelationalWithConstants] : L.withEqRel.IsRelationalWithConstants where
  isEmpty_functions_succ := IsRelationalWithConstants.isEmpty_functions_succ (L := L)

/-- Equivalence between all relation symbols of `L.withEqRel` and `Option (Σ n, L.Relations n)`,
sending the distinguished equality symbol to `none`. -/
def withEqRelRelationsEquiv (L : Language.{u, v}) :
    (Σ n, L.withEqRel.Relations n) ≃ Option (Σ n, L.Relations n) where
  toFun
    | ⟨0, R⟩ => some ⟨0, R⟩
    | ⟨1, R⟩ => some ⟨1, R⟩
    | ⟨2, none⟩ => none
    | ⟨2, some R⟩ => some ⟨2, R⟩
    | ⟨n + 3, R⟩ => some ⟨n + 3, R⟩
  invFun
    | none => ⟨2, none⟩
    | some ⟨0, R⟩ => ⟨0, R⟩
    | some ⟨1, R⟩ => ⟨1, R⟩
    | some ⟨2, R⟩ => ⟨2, some R⟩
    | some ⟨n + 3, R⟩ => ⟨n + 3, R⟩
  left_inv := by
    rintro ⟨_ | _ | _ | n, R⟩
    · rfl
    · rfl
    · cases R <;> rfl
    · rfl
  right_inv := by
    rintro (_ | ⟨_ | _ | _ | n, R⟩) <;> rfl

/-- If `L` has finitely many relation symbols, so does `L.withEqRel`. -/
instance withEqRel.instFiniteRelations (L : Language.{u, v})
    [Finite (Σ n, L.Relations n)] : Finite (Σ n, L.withEqRel.Relations n) :=
  Finite.of_equiv (Option (Σ n, L.Relations n)) (withEqRelRelationsEquiv L).symm

/-- If `L` has finitely many constant symbols, so does `L.withEqRel`. -/
instance withEqRel.instFiniteConstants (L : Language.{u, v})
    [h : Finite L.Constants] : Finite L.withEqRel.Constants :=
  h

/-- The canonical `L.withEqRel`-structure on an `L`-structure `M`, interpreting the fresh
binary relation symbol `withEqRel.eqRel L` as equality `x 0 = x 1`. -/
@[instance_reducible]
def withEqRelStructure {L : Language.{u, v}} (M : Type w) [L.Structure M] :
    L.withEqRel.Structure M where
  funMap := Structure.funMap (L := L)
  RelMap {n} R x :=
    match n, R with
    | 0, R => Structure.RelMap (L := L) R x
    | 1, R => Structure.RelMap (L := L) R x
    | 2, none => x 0 = x 1
    | 2, some R => Structure.RelMap (L := L) R x
    | _ + 3, R => Structure.RelMap (L := L) R x

/-- Function interpretations in `withEqRelStructure M` coincide with those in `M`. -/
@[simp] theorem withEqRelStructure_funMap {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {n : ℕ} (f : L.withEqRel.Functions n) (x : Fin n → M) :
    @Structure.funMap L.withEqRel M (withEqRelStructure M) n f x =
      Structure.funMap (L := L) f x :=
  rfl

/-- The equality symbol `withEqRel.eqRel L` is interpreted as equality in `withEqRelStructure`. -/
@[simp] theorem withEqRelStructure_relMap_eqRel {L : Language.{u, v}} (M : Type w) [L.Structure M]
    (x : Fin 2 → M) :
    @Structure.RelMap L.withEqRel M (withEqRelStructure M) 2 (withEqRel.eqRel L) x ↔
      x 0 = x 1 :=
  Iff.rfl

/-- Base relation symbols retain their original interpretations in `withEqRelStructure`. -/
@[simp] theorem withEqRelStructure_relMap_ofRel {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {n : ℕ} (R : L.Relations n) (x : Fin n → M) :
    @Structure.RelMap L.withEqRel M (withEqRelStructure M) n
      ((withEqRel.ofRel L).onRelation R) x ↔ Structure.RelMap R x := by
  match n with
  | 0 => exact Iff.rfl
  | 1 => exact Iff.rfl
  | 2 => exact Iff.rfl
  | _ + 3 => exact Iff.rfl

/-- `withEqRelStructure M` is an expansion of `M` along `withEqRel.ofRel L`. -/
theorem isExpansionOn_withEqRelStructure {L : Language.{u, v}} (M : Type w) [L.Structure M] :
    let _ : L.withEqRel.Structure M := withEqRelStructure M
    (withEqRel.ofRel L).IsExpansionOn M := by
  let _ : L.withEqRel.Structure M := withEqRelStructure M
  refine ⟨fun _ _ ↦ rfl, fun {n} R x ↦ ?_⟩
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

/-- Equip a bundled `L`-structure `A` with its canonical `L.withEqRel`-structure. -/
def Struc.withEqRel {L : Language.{u, v}} (A : Struc.{w} L) : Struc.{w} L.withEqRel :=
  { carrier := A.carrier, str := withEqRelStructure A.carrier }

/-- The underlying carrier of `A.withEqRel` is `A.carrier`. -/
theorem Struc.withEqRel_carrier {L : Language.{u, v}} (A : Struc.{w} L) :
    A.withEqRel.carrier = A.carrier :=
  rfl

/-- Function symbols act identically in `A.withEqRel` and `A`. -/
@[simp] theorem Struc.withEqRel_funMap {L : Language.{u, v}} (A : Struc.{w} L) {n : ℕ}
    (f : L.withEqRel.Functions n) (x : Fin n → A) :
    Structure.funMap (L := L.withEqRel) (M := A.withEqRel) f x =
      Structure.funMap (L := L) (M := A) f x :=
  rfl

/-- In `A.withEqRel`, the distinguished binary relation symbol holds iff the two entries agree. -/
@[simp] theorem Struc.withEqRel_relMap_eqRel {L : Language.{u, v}} (A : Struc.{w} L)
    (x : Fin 2 → A) :
    Structure.RelMap (L := L.withEqRel) (M := A.withEqRel) (withEqRel.eqRel L) x ↔
      x 0 = x 1 :=
  Iff.rfl

/-- In `A.withEqRel`, every relation symbol of `L` keeps its original interpretation. -/
@[simp] theorem Struc.withEqRel_relMap_ofRel {L : Language.{u, v}} (A : Struc.{w} L) {n : ℕ}
    (R : L.Relations n) (x : Fin n → A) :
    Structure.RelMap (L := L.withEqRel) (M := A.withEqRel)
      ((withEqRel.ofRel L).onRelation R) x ↔ Structure.RelMap (L := L) (M := A) R x :=
  withEqRelStructure_relMap_ofRel A.carrier R x

/-- The discrete translation functor `Discrete (Struc L) ⥤ Struc L.withEqRel` sending each
`L`-structure to its canonical equality-relation expansion. -/
def Struc.withEqRelFunctor (L : Language.{u, v}) :
    Discrete (Struc.{w} L) ⥤ Struc.{w} L.withEqRel :=
  Discrete.functor Struc.withEqRel

/-- Object action of `Struc.withEqRelFunctor`. -/
@[simp] theorem Struc.withEqRelFunctor_obj (L : Language.{u, v}) (A : Struc.{w} L) :
    (Struc.withEqRelFunctor L).obj ⟨A⟩ = A.withEqRel :=
  rfl

/-- The reduct (forgetful) functor `Struc L.withEqRel ⥤ Struc L` along `withEqRel.ofRel L`. -/
def Struc.reductWithEqRel (L : Language.{u, v}) :
    Struc.{w} L.withEqRel ⥤ Struc.{w} L where
  obj A := { carrier := A.carrier, str := (withEqRel.ofRel L).reduct A.carrier }
  map f :=
    Struc.ofHom
      { toFun := f
        map_fun' := fun F x ↦ (Struc.toHom f).map_fun F x
        map_rel' := fun R x h ↦ (Struc.toHom f).map_rel ((withEqRel.ofRel L).onRelation R) x h }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The reduct functor preserves carriers. -/
theorem Struc.reductWithEqRel_obj_carrier (L : Language.{u, v})
    (A : Struc.{w} L.withEqRel) :
    ((Struc.reductWithEqRel L).obj A).carrier = A.carrier :=
  rfl

/-- Action of the reduct functor on morphisms. -/
@[simp] theorem Struc.reductWithEqRel_map_apply {L : Language.{u, v}}
    {A B : Struc.{w} L.withEqRel} (f : A ⟶ B) (x : A) :
    (Struc.reductWithEqRel L).map f x = f x :=
  rfl

/-- Taking the reduct of `A.withEqRel` recovers `A`. -/
@[simp] theorem Struc.reductWithEqRel_withEqRel {L : Language.{u, v}} (A : Struc.{w} L) :
    (Struc.reductWithEqRel L).obj A.withEqRel = A := by
  cases A with
  | @mk α str =>
    cases str with
    | mk fm rm =>
      have hstr :
          ((Struc.reductWithEqRel L).obj
            ({ carrier := α, str := { funMap := fm, RelMap := rm } } : Struc.{w} L).withEqRel).str
            = { funMap := fm, RelMap := rm } := by
        change ({ funMap := fm, RelMap := _ } : L.Structure α) = { funMap := fm, RelMap := rm }
        congr 1
        funext n R x
        match n with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | _ + 3 => rfl
      exact congrArg (fun s : L.Structure α ↦ ({ carrier := α, str := s } : Struc.{w} L)) hstr

/-- Morphisms `A.withEqRel ⟶ B.withEqRel` correspond bijectively to morphisms `A ⟶ B`, since
every function automatically preserves equality. -/
def Struc.homWithEqRelEquiv {L : Language.{u, v}} {A B : Struc.{w} L} :
    (A.withEqRel ⟶ B.withEqRel) ≃ (A ⟶ B) where
  toFun f :=
    Struc.ofHom
      { toFun := f
        map_fun' := (Struc.toHom f).map_fun'
        map_rel' := fun R x h ↦
          (B.withEqRel_relMap_ofRel R (f ∘ x)).mp
            ((Struc.toHom f).map_rel ((withEqRel.ofRel L).onRelation R) x
              ((A.withEqRel_relMap_ofRel R x).mpr h)) }
  invFun f :=
    Struc.ofHom
      { toFun := f
        map_fun' := (Struc.toHom f).map_fun'
        map_rel' := fun {n} R x h ↦ by
          match n, R with
          | 0, R => exact (Struc.toHom f).map_rel R x h
          | 1, R => exact (Struc.toHom f).map_rel R x h
          | 2, none => exact congrArg f h
          | 2, some R => exact (Struc.toHom f).map_rel R x h
          | _ + 3, R => exact (Struc.toHom f).map_rel R x h }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `Struc.homWithEqRelEquiv`. -/
@[simp] theorem Struc.homWithEqRelEquiv_apply {L : Language.{u, v}} {A B : Struc.{w} L}
    (f : A.withEqRel ⟶ B.withEqRel) (x : A) :
    Struc.homWithEqRelEquiv f x = f x :=
  rfl

/-- Evaluation of `Struc.homWithEqRelEquiv.symm`. -/
@[simp] theorem Struc.homWithEqRelEquiv_symm_apply {L : Language.{u, v}} {A B : Struc.{w} L}
    (f : A ⟶ B) (x : A) :
    Struc.homWithEqRelEquiv.symm f x = f x :=
  rfl

/-- A homomorphism `f : A.withEqRel ⟶ B.withEqRel` is strong if and only if its underlying
`L`-homomorphism `Struc.homWithEqRelEquiv f : A ⟶ B` is strong injective: reflecting the
equality symbol is equivalent to injectivity. -/
theorem isStrongRelHom_withEqRel_iff {L : Language.{u, v}} {A B : Struc.{w} L}
    (f : A.withEqRel ⟶ B.withEqRel) :
    IsStrongRelHom (Struc.toHom f) ↔
      IsStrongInjective (Struc.toHom (Struc.homWithEqRelEquiv f)) := by
  constructor
  · intro hf
    refine ⟨fun a b hab ↦ ?_, fun n R x h ↦ ?_⟩
    · let pair : Fin 2 → A.withEqRel := fun i ↦ if i = 0 then a else b
      have hrel : Structure.RelMap (L := L.withEqRel) (M := B.withEqRel)
          (withEqRel.eqRel L) (Struc.toHom f ∘ pair) := hab
      exact hf (withEqRel.eqRel L) pair hrel
    · have hrel : Structure.RelMap (L := L.withEqRel) (M := B.withEqRel)
          ((withEqRel.ofRel L).onRelation R) (Struc.toHom f ∘ x) :=
        (B.withEqRel_relMap_ofRel R (Struc.toHom f ∘ x)).mpr h
      exact (A.withEqRel_relMap_ofRel R x).mp (hf ((withEqRel.ofRel L).onRelation R) x hrel)
  · rintro ⟨hinj, hstrong⟩ n R x h
    match n, R with
    | 0, R => exact hstrong R x h
    | 1, R => exact hstrong R x h
    | 2, none => exact hinj h
    | 2, some R => exact hstrong R x h
    | _ + 3, R => exact hstrong R x h

/-- Strong injective homomorphisms between equality-relation expansions coincide with strong
injective homomorphisms between the base structures. -/
theorem isStrongInjective_withEqRel_iff {L : Language.{u, v}} {A B : Struc.{w} L}
    (f : A.withEqRel ⟶ B.withEqRel) :
    IsStrongInjective (Struc.toHom f) ↔
      IsStrongInjective (Struc.toHom (Struc.homWithEqRelEquiv f)) :=
  ⟨fun hf ↦ (isStrongRelHom_withEqRel_iff f).mp hf.2,
   fun hf ↦ ⟨hf.1, (isStrongRelHom_withEqRel_iff f).mpr hf⟩⟩

end WithEqRel

/-! ### Non-degenerate witness on `Bool` -/

section BoolWitness

/-- Non-degenerate witness on `Bool` with a single binary relation: the identity map from the
directed edge `(false, true)` to the complete binary relation is a bijective homomorphism that
is not strong, whereas its identity endomorphism on the equality expansion is strong and
injective, and its image factorisation recovers the morphism. -/
theorem exists_bool_binaryRel_witness :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelationalWithConstants)
      (A B : Struc.{0} L) (f : A ⟶ B),
      A.carrier = Bool ∧ B.carrier = Bool ∧
        surjectiveHom L f ∧ ¬ IsStrongRelHom (Struc.toHom f) ∧
        imageFactorE f ≫ imageFactorM f = f ∧
        IsStrongRelHom (Struc.toHom (𝟙 A.withEqRel)) := by
  let L : Language.{0, 0} :=
    { Functions := fun _ ↦ PEmpty
      Relations := fun n ↦
        match n with
        | 2 => PUnit
        | _ => PEmpty }
  have hRel : L.IsRelationalWithConstants :=
    ⟨fun _ ↦ inferInstanceAs (IsEmpty PEmpty)⟩
  let A : Struc.{0} L :=
    { carrier := Bool
      str :=
        { funMap := fun f ↦ PEmpty.elim f
          RelMap := fun {n} R x ↦
            match n, R with
            | 2, PUnit.unit => x 0 = false ∧ x 1 = true
            | 0, R => PEmpty.elim R
            | 1, R => PEmpty.elim R
            | _ + 3, R => PEmpty.elim R } }
  let B : Struc.{0} L :=
    { carrier := Bool
      str :=
        { funMap := fun f ↦ PEmpty.elim f
          RelMap := fun {n} R _ ↦
            match n, R with
            | 2, PUnit.unit => True
            | 0, R => PEmpty.elim R
            | 1, R => PEmpty.elim R
            | _ + 3, R => PEmpty.elim R } }
  let f : A ⟶ B :=
    Struc.ofHom
      (@Hom.mk L A.carrier B.carrier A.str B.str id
        (fun F ↦ PEmpty.elim F)
        (fun {n} R x _ ↦
          match n, R with
          | 2, PUnit.unit => trivial
          | 0, R => PEmpty.elim R
          | 1, R => PEmpty.elim R
          | _ + 3, R => PEmpty.elim R))
  refine ⟨L, hRel, A, B, f, rfl, rfl, Function.surjective_id,
    ?_, imageFactorE_comp_imageFactorM f, isStrongRelHom_id A.withEqRel⟩
  intro hf
  have h : @Structure.RelMap L A.carrier A.str 2
      (PUnit.unit : L.Relations 2) (fun _ ↦ true) :=
    hf (n := 2) (PUnit.unit : L.Relations 2) (fun _ ↦ true) trivial
  exact Bool.noConfusion h.1

end BoolWitness

end FirstOrder.Language
