module

public import PaperLib.Algebra.MVAlgebra.Completeness
public import PaperLib.Algebra.MVAlgebra.Hom
public import PaperLib.Algebra.Order.LatticeGroup.Basic
public import PaperLib.Algebra.Order.LatticeGroup.Hom
public import PaperLib.Algebra.Order.LatticeGroup.Product
public import PaperLib.Algebra.PseudoMVAlgebra.Representation.Equivalence
public import Mathlib.Algebra.Order.Group.Units
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Algebra.Order.Monoid.TypeTags
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Equivalence

/-!
# Additively Idempotent Semifields, Rump's Equivalence, and Unital Tropicalization

Develops `max`-convention additively idempotent semirings and semifields
(`Tropical.AddIdempotentSemiring`, `Tropical.IdempotentSemifield`), Rump's categorical equivalence
`Tropical.rumpEquivalence : Tropical.IdempotentSemifieldCat ≌ Order.AbelianLGroupCat`, Mundici's
unit-interval equivalence `MVAlgebra.mundiciEquivalence : Order.UnitalAbelianLGroupCat ≌
MVAlgebra.Cat`, and unital tropicalization
`Tropical.idemSemifieldWithUnitCatEquivMVAlgebraCat : Tropical.IdempotentSemifieldWithUnitCat ≌
MVAlgebra.Cat`, with concrete witnesses on `ℤ`, `ℚ`, and `LexLatticeProd ℤ ℤ`.

## Main declarations

* `Order.AbelianLGroupCat`, `Order.UnitalAbelianLGroupCat`: bundled categories of abelian
  $\ell$-groups and unital abelian $\ell$-groups.
* `MVAlgebra.Cat`, `MVAlgebra.gammaFunctor`, `MVAlgebra.universalGroupFunctor`,
  `MVAlgebra.mundiciEquivalence`: bundled MV-algebra category and Mundici's $\Gamma$-equivalence.
* `Tropical.AddIdempotentSemiring`, `Tropical.IdempotentSemifield`,
  `Tropical.IdempotentSemifield.IsStrongUnit`: `max`-convention idempotent semirings, semifields,
  and strong multiplicative units.
* `Tropical.RumpSemifield`, `Tropical.DetropGroup`, `Tropical.IdempotentSemifieldCat`,
  `Tropical.rumpEquivalence`: Rump's semifield construction, detropicalization group, and
  categorical equivalence.
* `Tropical.IdempotentSemifieldWithUnitCat`, `Tropical.unitalRumpEquivalence`,
  `Tropical.idemSemifieldWithUnitCatEquivMVAlgebraCat`: unital Rump equivalence and unital
  tropicalization equivalence with MV-algebras.
* `Tropical.isStrongUnit_of_one_int`, `Tropical.not_isStrongUnit_one_int`,
  `Tropical.isStrongUnit_of_one_rat`, `Tropical.not_isStrongUnit_of_neg_one_rat`,
  `Tropical.isStrongUnit_of_one_zero_lexInt`, `Tropical.not_isStrongUnit_of_zero_one_lexInt`,
  `Tropical.one_lt_of_zero_one_lexInt`: concrete strong-unit witnesses.
-/

@[expose] public section

universe u

/-! ### Section 1: Categories of Abelian $\ell$-Groups and Unital Abelian $\ell$-Groups -/

namespace Order

open CategoryTheory

/-- Bundled category `Order.AbelianLGroupCat` of abelian lattice-ordered groups and
`LatticeAddMonoidHom`s. -/
structure AbelianLGroupCat : Type (u + 1) where
  /-- Construct an object of `Order.AbelianLGroupCat` from a carrier type and $\ell$-group
  instances. -/
  of ::
  /-- Underlying carrier type of the abelian $\ell$-group. -/
  carrier : Type u
  [instAddCommGroup : AddCommGroup carrier]
  [instLattice : Lattice carrier]
  [instIsOrderedAddMonoid : IsOrderedAddMonoid carrier]

attribute [instance] AbelianLGroupCat.instAddCommGroup AbelianLGroupCat.instLattice
  AbelianLGroupCat.instIsOrderedAddMonoid

namespace AbelianLGroupCat

instance instCoeSort : CoeSort AbelianLGroupCat.{u} (Type u) := ⟨carrier⟩
attribute [coe] carrier

/-- Morphisms in `Order.AbelianLGroupCat`, wrapping `LatticeAddMonoidHom`. -/
@[ext] structure Hom (X Y : AbelianLGroupCat.{u}) where
  /-- Construct a morphism in `Order.AbelianLGroupCat`. -/
  mk ::
  /-- Underlying `LatticeAddMonoidHom`. -/
  hom' : LatticeAddMonoidHom X Y

instance instLargeCategory : LargeCategory.{u} AbelianLGroupCat.{u} :=
  { Hom := Hom, id := fun X ↦ ⟨LatticeAddMonoidHom.id X⟩,
    comp := fun f g ↦ ⟨g.hom'.comp f.hom'⟩ }

instance instConcreteCategory :
    ConcreteCategory AbelianLGroupCat.{u} (fun X Y ↦ LatticeAddMonoidHom X Y) :=
  { hom := fun f ↦ f.hom', ofHom := fun f ↦ ⟨f⟩ }

/-- Unwrap the underlying `LatticeAddMonoidHom` of a morphism in `Order.AbelianLGroupCat`. -/
abbrev Hom.hom {X Y : AbelianLGroupCat.{u}} (f : X ⟶ Y) : LatticeAddMonoidHom X Y := f.hom'

/-- Lift a `LatticeAddMonoidHom` into a morphism of `Order.AbelianLGroupCat`. -/
abbrev ofHom {X Y : Type u} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] (f : LatticeAddMonoidHom X Y) :
    of X ⟶ of Y := ⟨f⟩

@[ext] theorem ext {X Y : AbelianLGroupCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) :
    f = g := ConcreteCategory.hom_ext _ _ w

end AbelianLGroupCat

/-- Bundled category `Order.UnitalAbelianLGroupCat` of pairs `(G, u)` where `G` is an abelian
lattice-ordered group and `u : G` is a strong order unit. -/
structure UnitalAbelianLGroupCat : Type (u + 1) where
  /-- Construct an object of `Order.UnitalAbelianLGroupCat` from a carrier, unit, and proof. -/
  of ::
  /-- Underlying carrier type of the unital abelian $\ell$-group. -/
  carrier : Type u
  [instAddCommGroup : AddCommGroup carrier]
  [instLattice : Lattice carrier]
  [instIsOrderedAddMonoid : IsOrderedAddMonoid carrier]
  /-- Distinguished strong order unit. -/
  unit : carrier
  /-- Proof that `unit` is a strong order unit. -/
  isStrongOrderUnit : Order.IsStrongOrderUnit unit

attribute [instance] UnitalAbelianLGroupCat.instAddCommGroup UnitalAbelianLGroupCat.instLattice
  UnitalAbelianLGroupCat.instIsOrderedAddMonoid

/-- Nonnegativity `Fact (0 ≤ G.unit)` for any object `G : Order.UnitalAbelianLGroupCat`. -/
instance instFactUnitalAbelianLGroupUnit (G : UnitalAbelianLGroupCat.{u}) : Fact (0 ≤ G.unit) :=
  ⟨G.isStrongOrderUnit.nonneg⟩

namespace UnitalAbelianLGroupCat

instance instCoeSort : CoeSort UnitalAbelianLGroupCat.{u} (Type u) := ⟨carrier⟩
attribute [coe] carrier

/-- Morphisms in `Order.UnitalAbelianLGroupCat`, wrapping `UnitalLatticeAddMonoidHom`. -/
@[ext] structure Hom (X Y : UnitalAbelianLGroupCat.{u}) where
  /-- Construct a morphism in `Order.UnitalAbelianLGroupCat`. -/
  mk ::
  /-- Underlying `UnitalLatticeAddMonoidHom`. -/
  hom' : UnitalLatticeAddMonoidHom X Y X.unit Y.unit

instance instLargeCategory : LargeCategory.{u} UnitalAbelianLGroupCat.{u} :=
  { Hom := Hom, id := fun X ↦ ⟨UnitalLatticeAddMonoidHom.id X X.unit⟩,
    comp := fun f g ↦ ⟨g.hom'.comp f.hom'⟩ }

instance instConcreteCategory : ConcreteCategory UnitalAbelianLGroupCat.{u}
    (fun X Y ↦ UnitalLatticeAddMonoidHom X Y X.unit Y.unit) :=
  { hom := fun f ↦ f.hom', ofHom := fun f ↦ ⟨f⟩ }

/-- Unwrap the underlying `UnitalLatticeAddMonoidHom` of a morphism. -/
abbrev Hom.hom {X Y : UnitalAbelianLGroupCat.{u}} (f : X ⟶ Y) :
    UnitalLatticeAddMonoidHom X Y X.unit Y.unit := f.hom'

/-- Lift a `UnitalLatticeAddMonoidHom` into `Order.UnitalAbelianLGroupCat`. -/
abbrev ofHom {X Y : UnitalAbelianLGroupCat.{u}}
    (f : UnitalLatticeAddMonoidHom X Y X.unit Y.unit) : X ⟶ Y := ⟨f⟩

@[ext] theorem ext {X Y : UnitalAbelianLGroupCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) :
    f = g := ConcreteCategory.hom_ext _ _ w

end UnitalAbelianLGroupCat

end Order

/-! ### Section 2: Bundled MV-Algebra Category and Mundici's Equivalence -/

namespace MVAlgebra

open CategoryTheory Order

/-- Bundled category `MVAlgebra.Cat` of Chang MV-algebras and `MVHom`s. -/
structure Cat : Type (u + 1) where
  /-- Construct an object of `MVAlgebra.Cat` from a carrier and `MVAlgebra` instance. -/
  of ::
  /-- Underlying carrier type of the MV-algebra. -/
  carrier : Type u
  [instMVAlgebra : MVAlgebra carrier]

attribute [instance] Cat.instMVAlgebra

namespace Cat

instance instCoeSort : CoeSort Cat.{u} (Type u) := ⟨carrier⟩
attribute [coe] carrier

/-- Morphisms in `MVAlgebra.Cat`, wrapping `MVHom`. -/
@[ext] structure Hom (X Y : Cat.{u}) where
  /-- Construct a morphism in `MVAlgebra.Cat`. -/
  mk ::
  /-- Underlying `MVHom`. -/
  hom' : MVHom X Y

instance instLargeCategory : LargeCategory.{u} Cat.{u} :=
  { Hom := Hom, id := fun X ↦ ⟨MVHom.id X⟩, comp := fun f g ↦ ⟨g.hom'.comp f.hom'⟩ }

instance instConcreteCategory : ConcreteCategory Cat.{u} (fun X Y ↦ MVHom X Y) :=
  { hom := fun f ↦ f.hom', ofHom := fun f ↦ ⟨f⟩ }

/-- Unwrap the underlying `MVHom` of a morphism in `MVAlgebra.Cat`. -/
abbrev Hom.hom {X Y : Cat.{u}} (f : X ⟶ Y) : MVHom X Y := f.hom'

/-- Lift an `MVHom` into a morphism of `MVAlgebra.Cat`. -/
abbrev ofHom {X Y : Cat.{u}} (f : MVHom X Y) : X ⟶ Y := ⟨f⟩

@[ext] theorem ext {X Y : Cat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) :
    f = g := ConcreteCategory.hom_ext _ _ w

end Cat

/-- View `UnitIntervalPseudoMV.mapHom f` as an `MVHom`. -/
def unitIntervalToMVHom {G₁ G₂ : Type*} [AddCommGroup G₁] [Lattice G₁] [IsOrderedAddMonoid G₁]
    [AddCommGroup G₂] [Lattice G₂] [IsOrderedAddMonoid G₂] {u₁ : G₁} {u₂ : G₂}
    [Fact (0 ≤ u₁)] [Fact (0 ≤ u₂)] (f : UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂) :
    MVHom (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂) :=
  let g := UnitIntervalPseudoMV.mapHom f
  { toFun := g, map_mvZero' := g.map_zero', map_mvNeg' := g.map_pNegL', map_mvAdd' := g.map_add' }

/-- Universal unital $\ell$-group carrier of an MV-algebra `A`. -/
noncomputable def mvUniversalGroup (A : Type u) [MVAlgebra A] : Type u :=
  let _ := MVAlgebra.toPseudoMVAlgebra A; PseudoMVAlgebra.UniversalGroup A

noncomputable instance instAddCommGroupMVUniversalGroup (A : Type u) [MVAlgebra A] :
    AddCommGroup (mvUniversalGroup A) :=
  let _ := MVAlgebra.toPseudoMVAlgebra A
  PseudoMVAlgebra.UniversalGroup.toAddCommGroup MVAlgebra.mvAdd_comm

noncomputable instance instLatticeMVUniversalGroup (A : Type u) [MVAlgebra A] :
    Lattice (mvUniversalGroup A) :=
  let _ := MVAlgebra.toPseudoMVAlgebra A; PseudoMVAlgebra.UniversalGroup.instLattice

noncomputable instance instAddLeftMonoMVUniversalGroup (A : Type u) [MVAlgebra A] :
    AddLeftMono (mvUniversalGroup A) :=
  let _ := MVAlgebra.toPseudoMVAlgebra A; PseudoMVAlgebra.UniversalGroup.instAddLeftMono

noncomputable instance instAddRightMonoMVUniversalGroup (A : Type u) [MVAlgebra A] :
    AddRightMono (mvUniversalGroup A) :=
  let _ := MVAlgebra.toPseudoMVAlgebra A; PseudoMVAlgebra.UniversalGroup.instAddRightMono

noncomputable instance instIsOrderedAddMonoidMVUniversalGroup (A : Type u) [MVAlgebra A] :
    IsOrderedAddMonoid (mvUniversalGroup A) :=
  { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }

/-- Distinguished strong order unit in `mvUniversalGroup A`. -/
noncomputable def mvUniversalUnit (A : Type u) [MVAlgebra A] : mvUniversalGroup A :=
  let _ := MVAlgebra.toPseudoMVAlgebra A; PseudoMVAlgebra.universalUnit A

/-- `mvUniversalUnit A` is a strong order unit in `mvUniversalGroup A`. -/
theorem mvUniversalUnit_isStrongOrderUnit (A : Type u) [MVAlgebra A] :
    Order.IsStrongOrderUnit (mvUniversalUnit A) :=
  let _ := MVAlgebra.toPseudoMVAlgebra A; PseudoMVAlgebra.isStrongOrderUnit_universalUnit A

noncomputable instance instFactMVUniversalUnit (A : Type u) [MVAlgebra A] :
    Fact (0 ≤ mvUniversalUnit A) := ⟨(mvUniversalUnit_isStrongOrderUnit A).nonneg⟩

/-- Canonical `MVEquiv` identifying `A` with `UnitIntervalPseudoMV (mvUniversalGroup A)
(mvUniversalUnit A)`. -/
noncomputable def mvUniversalMVEquiv (A : Type u) [MVAlgebra A] :
    MVEquiv A (UnitIntervalPseudoMV (mvUniversalGroup A) (mvUniversalUnit A)) :=
  let _ := MVAlgebra.toPseudoMVAlgebra A; let e := PseudoMVAlgebra.universalUnitIntervalEquiv A
  { toEquiv := e.toEquiv, map_mvZero' := map_zero e,
    map_mvNeg' := e.map_pNegL', map_mvAdd' := e.map_add' }

/-- Lift an `MVEquiv` between commutative unit intervals to a `PseudoMVEquiv`. -/
def unitIntervalPseudoMVEquivOfMVEquiv {G₁ G₂ : Type u} [AddCommGroup G₁] [Lattice G₁]
    [IsOrderedAddMonoid G₁] [AddCommGroup G₂] [Lattice G₂] [IsOrderedAddMonoid G₂]
    {u₁ : G₁} {u₂ : G₂} [Fact (0 ≤ u₁)] [Fact (0 ≤ u₂)]
    (e : MVEquiv (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂)) :
    PseudoMVEquiv (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂) :=
  { toEquiv := e.toEquiv, map_add' := e.map_mvAdd', map_pNegL' := e.map_mvNeg',
    map_pNegR' := fun x ↦ by
      have hcomm : ∀ {H : Type u} [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H]
          {v : H} [Fact (0 ≤ v)] (y : UnitIntervalPseudoMV H v),
          PseudoMVAlgebra.pNegR y = PseudoMVAlgebra.pNegL y :=
        fun y ↦ UnitIntervalPseudoMV.ext (by
          rw [UnitIntervalPseudoMV.val_pNegR, UnitIntervalPseudoMV.val_pNegL,
            sub_eq_add_neg, add_comm])
      rw [hcomm, hcomm]; exact e.map_mvNeg' x }

/-- Functorial lift of `φ : MVHom A B` to `mvUniversalGroup A → mvUniversalGroup B`. -/
noncomputable def mvUniversalGroupMap {A B : Type u} [MVAlgebra A] [MVAlgebra B] (φ : MVHom A B) :
    UnitalLatticeAddMonoidHom (mvUniversalGroup A) (mvUniversalGroup B)
      (mvUniversalUnit A) (mvUniversalUnit B) :=
  let _ := MVAlgebra.toPseudoMVAlgebra A; let _ := MVAlgebra.toPseudoMVAlgebra B
  PseudoMVAlgebra.UniversalGroup.liftUnitalHom
    ((PseudoMVAlgebra.universalUnitIntervalEquiv B).toPseudoMVHom.comp φ.toPseudoMVHom)

/-- Evaluation of `mvUniversalGroupMap φ` on the canonical unit-interval image of `x : A`. -/
@[simp, grind =] theorem mvUniversalGroupMap_val {A B : Type u} [MVAlgebra A] [MVAlgebra B]
    (φ : MVHom A B) (x : A) :
    mvUniversalGroupMap φ (mvUniversalMVEquiv A x).val = (mvUniversalMVEquiv B (φ x)).val :=
  let _ := MVAlgebra.toPseudoMVAlgebra A; let _ := MVAlgebra.toPseudoMVAlgebra B
  PseudoMVAlgebra.UniversalGroup.liftUnitalHom_universalUnitIntervalEquiv _ x

/-- Mundici's unit-interval functor `Γ : Order.UnitalAbelianLGroupCat ⥤ MVAlgebra.Cat`. -/
def gammaFunctor : UnitalAbelianLGroupCat.{u} ⥤ Cat.{u} :=
  { obj := fun G ↦ Cat.of (UnitIntervalPseudoMV G G.unit),
    map := fun f ↦ Cat.ofHom (unitIntervalToMVHom f.hom),
    map_id := fun _ ↦ Cat.ext fun _ ↦ rfl,
    map_comp := fun _ _ ↦ Cat.ext fun _ ↦ rfl }

/-- Universal unital $\ell$-group functor `MVAlgebra.Cat ⥤ Order.UnitalAbelianLGroupCat`. -/
noncomputable def universalGroupFunctor : Cat.{u} ⥤ UnitalAbelianLGroupCat.{u} where
  obj A := UnitalAbelianLGroupCat.of (mvUniversalGroup A) (mvUniversalUnit A)
    (mvUniversalUnit_isStrongOrderUnit A)
  map φ := UnitalAbelianLGroupCat.ofHom (mvUniversalGroupMap φ.hom)
  map_id A := UnitalAbelianLGroupCat.ext fun g ↦ by
    let _ := MVAlgebra.toPseudoMVAlgebra A
    exact DFunLike.congr_fun (PseudoMVAlgebra.UniversalGroup.liftUnitalHom_unique
      (PseudoMVAlgebra.universalUnitIntervalEquiv A).toPseudoMVHom (ψ :=
        UnitalLatticeAddMonoidHom.id (mvUniversalGroup A) (mvUniversalUnit A)) (fun _ ↦ rfl)).symm g
  map_comp {A B C} φ ψ := UnitalAbelianLGroupCat.ext fun g ↦ by
    let _ := MVAlgebra.toPseudoMVAlgebra A
    exact DFunLike.congr_fun (PseudoMVAlgebra.UniversalGroup.liftUnitalHom_unique _
      (ψ := (mvUniversalGroupMap ψ.hom).comp (mvUniversalGroupMap φ.hom)) fun x ↦
        (congrArg (mvUniversalGroupMap ψ.hom) (mvUniversalGroupMap_val φ.hom x)).trans
          (mvUniversalGroupMap_val ψ.hom (φ.hom x))).symm g

/-- Unit isomorphism `G ≃+o mvUniversalGroup (UnitIntervalPseudoMV G G.unit)`. -/
noncomputable def gammaUnitOrderIso (G : UnitalAbelianLGroupCat.{u}) : UnitalOrderAddMonoidIso G
    (mvUniversalGroup (UnitIntervalPseudoMV G G.unit)) G.unit
    (mvUniversalUnit (UnitIntervalPseudoMV G G.unit)) :=
  UnitIntervalPseudoMV.liftUnitalEquiv G.isStrongOrderUnit
    (mvUniversalUnit_isStrongOrderUnit (UnitIntervalPseudoMV G G.unit))
    (unitIntervalPseudoMVEquivOfMVEquiv (mvUniversalMVEquiv (UnitIntervalPseudoMV G G.unit)))

/-- Evaluation of `gammaUnitOrderIso G` on unit-interval elements. -/
theorem gammaUnitOrderIso_val (G : UnitalAbelianLGroupCat.{u})
    (x : UnitIntervalPseudoMV G G.unit) :
    gammaUnitOrderIso G x.val = (mvUniversalMVEquiv (UnitIntervalPseudoMV G G.unit) x).val :=
  UnitIntervalPseudoMV.liftUnitalEquiv_val G.isStrongOrderUnit
    (mvUniversalUnit_isStrongOrderUnit (UnitIntervalPseudoMV G G.unit)) _ x

/-- Naturality of `gammaUnitOrderIso` with respect to unital $\ell$-group morphisms. -/
theorem gammaUnitOrderIso_naturality {G H : UnitalAbelianLGroupCat.{u}} (f : G ⟶ H) :
    (gammaUnitOrderIso H).toUnitalLatticeAddMonoidHom.comp f.hom =
      (mvUniversalGroupMap (unitIntervalToMVHom f.hom)).comp
        (gammaUnitOrderIso G).toUnitalLatticeAddMonoidHom := by
  refine UnitIntervalPseudoMV.unitalLatticeAddMonoidHom_ext_of_mapHom G.isStrongOrderUnit ?_
  ext x; change gammaUnitOrderIso H (UnitIntervalPseudoMV.mapHom f.hom x).val =
    mvUniversalGroupMap (unitIntervalToMVHom f.hom) (gammaUnitOrderIso G x.val)
  rw [gammaUnitOrderIso_val, gammaUnitOrderIso_val]
  exact (mvUniversalGroupMap_val (unitIntervalToMVHom f.hom) x).symm

/-- Mundici's categorical equivalence `Order.UnitalAbelianLGroupCat ≌ MVAlgebra.Cat`. -/
noncomputable def mundiciEquivalence : UnitalAbelianLGroupCat.{u} ≌ Cat.{u} where
  functor := gammaFunctor; inverse := universalGroupFunctor
  unitIso := NatIso.ofComponents
    (fun G ↦ ⟨UnitalAbelianLGroupCat.ofHom (gammaUnitOrderIso G).toUnitalLatticeAddMonoidHom,
      UnitalAbelianLGroupCat.ofHom (gammaUnitOrderIso G).symm.toUnitalLatticeAddMonoidHom,
      UnitalAbelianLGroupCat.ext (gammaUnitOrderIso G).symm_apply_apply,
      UnitalAbelianLGroupCat.ext (gammaUnitOrderIso G).apply_symm_apply⟩)
    (fun f ↦ UnitalAbelianLGroupCat.ext (DFunLike.congr_fun (gammaUnitOrderIso_naturality f)))
  counitIso := NatIso.ofComponents (fun A ↦
    ⟨Cat.ofHom (mvUniversalMVEquiv A).symm.toMVHom,
      Cat.ofHom (mvUniversalMVEquiv A).toMVHom,
      Cat.ext (mvUniversalMVEquiv A).apply_symm_apply,
      Cat.ext (mvUniversalMVEquiv A).symm_apply_apply⟩)
    (fun {A B} φ ↦ Cat.ext fun y ↦ by
      change (mvUniversalMVEquiv B).symm (unitIntervalToMVHom (mvUniversalGroupMap φ.hom) y) =
        φ.hom ((mvUniversalMVEquiv A).symm y)
      apply (mvUniversalMVEquiv B).injective
      change mvUniversalMVEquiv B ((mvUniversalMVEquiv B).symm _) =
        mvUniversalMVEquiv B (φ.hom ((mvUniversalMVEquiv A).symm y))
      rw [(mvUniversalMVEquiv B).apply_symm_apply]; apply UnitIntervalPseudoMV.ext
      change mvUniversalGroupMap φ.hom y.val =
        (mvUniversalMVEquiv B (φ.hom ((mvUniversalMVEquiv A).symm y))).val
      have hy := congrArg UnitIntervalPseudoMV.val ((mvUniversalMVEquiv A).apply_symm_apply y)
      rw [← hy, mvUniversalGroupMap_val])
  functor_unitIso_comp G := Cat.ext fun (x : UnitIntervalPseudoMV G G.unit) ↦ by
    have hx : unitIntervalToMVHom (gammaUnitOrderIso G).toUnitalLatticeAddMonoidHom x =
        mvUniversalMVEquiv (UnitIntervalPseudoMV G G.unit) x :=
      UnitIntervalPseudoMV.ext (gammaUnitOrderIso_val G x)
    exact (congrArg (mvUniversalMVEquiv (UnitIntervalPseudoMV G G.unit)).symm hx).trans
      ((mvUniversalMVEquiv (UnitIntervalPseudoMV G G.unit)).symm_apply_apply x)

end MVAlgebra

/-! ### Section 3: Max-Convention Additively Idempotent Commutative Semirings and Semifields -/

namespace Tropical

open CategoryTheory Order MVAlgebra

/-- A commutative semiring `(S, +, *, 0, 1)` in the `max`-tropical convention whose addition is
idempotent (`a + a = a`), carrying canonical `SemilatticeSup` (`a ⊔ b = a + b`, `a ≤ b ↔
a + b = b`) and `OrderBot` (`⊥ = 0`). -/
class AddIdempotentSemiring (S : Type*) extends CommSemiring S where
  /-- Idempotence of addition: `a + a = a`. -/
  add_idem : ∀ a : S, a + a = a

namespace AddIdempotentSemiring
variable {S : Type*} [AddIdempotentSemiring S]

@[simp] theorem add_self (a : S) : a + a = a := add_idem a

instance instStdAssociativeAdd : Std.Associative ((· + ·) : S → S → S) := ⟨add_assoc⟩

instance instStdCommutativeAdd : Std.Commutative ((· + ·) : S → S → S) := ⟨add_comm⟩

instance instStdIdempotentOpAdd : Std.IdempotentOp ((· + ·) : S → S → S) := ⟨add_idem⟩

/-- Canonical `SemilatticeSup` and `PartialOrder` on a `Tropical.AddIdempotentSemiring`. -/
instance (priority := 100) toSemilatticeSup : SemilatticeSup S :=
  { sup := (· + ·), le := fun a b ↦ a + b = b, le_refl := add_idem,
    le_trans := fun _ _ _ hab hbc ↦ by rw [← hbc, ← add_assoc, hab],
    le_antisymm := fun _ _ hab hba ↦ by rw [← hba, add_comm, hab],
    le_sup_left := fun _ _ ↦ by rw [← add_assoc, add_idem],
    le_sup_right := fun a b ↦ by rw [add_comm a b, ← add_assoc, add_idem],
    sup_le := fun _ _ _ hac hbc ↦ by rw [add_assoc, hbc, hac] }

/-- Definitional expansion of `a ≤ b` as `a + b = b`. -/
theorem le_def {a b : S} : (a ≤ b) = (a + b = b) := rfl

/-- Characterization `a ≤ b ↔ a + b = b` in a `Tropical.AddIdempotentSemiring`. -/
@[grind =] theorem le_iff_add_eq_right {a b : S} : a ≤ b ↔ a + b = b := Iff.rfl

/-- Characterization `a ≤ b ↔ b + a = b`. -/
theorem le_iff_add_eq_left {a b : S} : a ≤ b ↔ b + a = b := by rw [le_iff_add_eq_right, add_comm]

@[simp, grind =] theorem sup_eq_add (a b : S) : a ⊔ b = a + b := rfl

/-- Canonical `OrderBot` on a `Tropical.AddIdempotentSemiring` with `⊥ = 0`. -/
instance (priority := 100) toOrderBot : OrderBot S := { bot := 0, bot_le := zero_add }

@[simp] theorem bot_eq_zero : (⊥ : S) = 0 := rfl

@[simp] theorem zero_le (a : S) : (0 : S) ≤ a := zero_add a

@[simp] theorem le_zero_iff {a : S} : a ≤ 0 ↔ a = 0 := by rw [le_iff_add_eq_right, add_zero]

@[simp] theorem add_eq_zero_iff {a b : S} : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← le_zero_iff, ← sup_eq_add, sup_le_iff, le_zero_iff, le_zero_iff]

/-- Sum of a nonzero left summand and any element is nonzero. -/
theorem add_ne_zero_of_left {a : S} (ha : a ≠ 0) (b : S) : a + b ≠ 0 :=
  fun h ↦ ha (add_eq_zero_iff.mp h).1

/-- Sum of any element and a nonzero right summand is nonzero. -/
theorem add_ne_zero_of_right (a : S) {b : S} (hb : b ≠ 0) : a + b ≠ 0 :=
  fun h ↦ hb (add_eq_zero_iff.mp h).2

instance (priority := 100) instAddLeftMono : AddLeftMono S := ⟨fun c _ _ h ↦ sup_le_sup_left h c⟩

instance (priority := 100) instAddRightMono : AddRightMono S := ⟨fun c _ _ h ↦ sup_le_sup_right h c⟩

instance (priority := 100) instIsOrderedAddMonoid : IsOrderedAddMonoid S :=
  { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }

instance (priority := 100) instMulLeftMono : MulLeftMono S :=
  ⟨fun c a b (h : a + b = b) ↦ show c * a + c * b = c * b by rw [← left_distrib, h]⟩

instance (priority := 100) instMulRightMono : MulRightMono S :=
  ⟨fun c a b (h : a + b = b) ↦ show a * c + b * c = b * c by rw [← right_distrib, h]⟩

/-- Multiplication is monotone in both arguments. -/
theorem mul_le_mul' {a b c d : S} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  (mul_le_mul_left hab c).trans (mul_le_mul_right hcd b)

/-- Natural powers preserve order. -/
theorem pow_le_pow_left' {a b : S} (hab : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, pow_succ]; exact mul_le_mul' ih hab

/-- Positive natural multiples collapse by idempotence: `(n + 1) • a = a`. -/
theorem succ_nsmul_eq (n : ℕ) (a : S) : (n + 1) • a = a := by
  induction n with | zero => simp | succ n ih => rw [succ_nsmul, ih, add_idem]

/-- Every `RingHom` between `Tropical.AddIdempotentSemiring`s is monotone. -/
theorem ringHom_mono {T : Type*} [AddIdempotentSemiring T] (f : S →+* T) : Monotone f :=
  fun a b (h : a + b = b) ↦ show f a + f b = f b by rw [← map_add, h]

/-- Every `RingHom` between `Tropical.AddIdempotentSemiring`s preserves binary suprema. -/
theorem ringHom_map_sup {T : Type*} [AddIdempotentSemiring T] (f : S →+* T) (a b : S) :
    f (a ⊔ b) = f a ⊔ f b := map_add f a b

instance (priority := 100) instOrderHomClassRingHom {T : Type*} [AddIdempotentSemiring T] :
    OrderHomClass (S →+* T) S T := ⟨fun f _ _ h ↦ ringHom_mono f h⟩

instance (priority := 100) instSupHomClassRingHom {T : Type*} [AddIdempotentSemiring T] :
    SupHomClass (S →+* T) S T := ⟨fun f a b ↦ ringHom_map_sup f a b⟩

end AddIdempotentSemiring

/-- An additively idempotent semifield `(F, +, *, 0, 1, ⁻¹)` in the `max`-tropical convention,
with canonical `Lattice` where `a ⊔ b = a + b` and
`a ⊓ b = if a = 0 ∨ b = 0 then 0 else (a⁻¹ + b⁻¹)⁻¹`. -/
class IdempotentSemifield (F : Type*) extends Semifield F where
  /-- Idempotence of addition: `a + a = a`. -/
  add_idem : ∀ a : F, a + a = a

namespace IdempotentSemifield
open AddIdempotentSemiring
variable {F : Type*} [IdempotentSemifield F]

instance (priority := 100) toAddIdempotentSemiring : AddIdempotentSemiring F :=
  { ‹IdempotentSemifield F›.toSemifield.toCommSemiring with add_idem := add_idem }

/-- Inversion reverses inequalities on nonzero elements. -/
theorem inv_le_inv_of_le {a b : F} (ha : a ≠ 0) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : b ≠ 0 := fun h ↦ ha (AddIdempotentSemiring.le_zero_iff.mp (h ▸ hab))
  change b⁻¹ + a⁻¹ = a⁻¹; have h := congrArg (· * (a⁻¹ * b⁻¹)) hab
  rwa [right_distrib, ← mul_assoc a a⁻¹ b⁻¹, mul_inv_cancel₀ ha, one_mul,
    mul_left_comm b a⁻¹ b⁻¹, mul_inv_cancel₀ hb, mul_one] at h

/-- Antitone equivalence of inversion on nonzero elements. -/
theorem inv_le_inv_iff {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a⁻¹ ≤ b⁻¹ ↔ b ≤ a :=
  ⟨fun h ↦ by simpa only [inv_inv] using inv_le_inv_of_le (inv_ne_zero ha) h,
   fun h ↦ inv_le_inv_of_le hb h⟩

/-- Strict antitone equivalence of inversion on nonzero elements. -/
theorem inv_lt_inv_iff {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a⁻¹ < b⁻¹ ↔ b < a :=
  lt_iff_lt_of_le_iff_le' (inv_le_inv_iff hb ha) (inv_le_inv_iff ha hb)

/-- Division ordering `a / b ≤ 1 ↔ a ≤ b` for `b ≠ 0`. -/
theorem div_le_one_iff {a b : F} (hb : b ≠ 0) : a / b ≤ 1 ↔ a ≤ b := by
  rw [le_iff_add_eq_right, le_iff_add_eq_right]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (· * b) h; rwa [right_distrib, div_mul_cancel₀ a hb, one_mul] at h'
  · have h' := congrArg (· / b) h; rwa [add_div, div_self hb] at h'

/-- Division ordering `1 ≤ a / b ↔ b ≤ a` for `b ≠ 0`. -/
theorem one_le_div_iff {a b : F} (hb : b ≠ 0) : 1 ≤ a / b ↔ b ≤ a := by
  rw [le_iff_add_eq_right, le_iff_add_eq_right]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (· * b) h; rwa [right_distrib, one_mul, div_mul_cancel₀ a hb] at h'
  · have h' := congrArg (· / b) h; rwa [add_div, div_self hb] at h'

/-- Canonical `Lattice` instance on a `Tropical.IdempotentSemifield`. -/
noncomputable instance (priority := 100) toLattice : Lattice F where
  __ := toAddIdempotentSemiring.toSemilatticeSup
  inf a b := by classical exact if a = 0 ∨ b = 0 then 0 else (a⁻¹ + b⁻¹)⁻¹
  inf_le_left a b := by
    classical split_ifs with h; · exact zero_le a
    push Not at h; exact (inv_le_inv_iff h.1 (inv_ne_zero (add_ne_zero_of_left
      (inv_ne_zero h.1) b⁻¹))).mp (by rw [inv_inv]; exact le_sup_left)
  inf_le_right a b := by
    classical split_ifs with h; · exact zero_le b
    push Not at h; exact (inv_le_inv_iff h.2 (inv_ne_zero (add_ne_zero_of_left
      (inv_ne_zero h.1) b⁻¹))).mp (by rw [inv_inv]; exact le_sup_right)
  le_inf c a b hca hcb := by
    classical by_cases hc : c = 0; · subst hc; exact zero_le _
    have ha : a ≠ 0 := fun h ↦ hc (AddIdempotentSemiring.le_zero_iff.mp (h ▸ hca))
    have hb : b ≠ 0 := fun h ↦ hc (AddIdempotentSemiring.le_zero_iff.mp (h ▸ hcb))
    split_ifs with h; · exact absurd h (not_or.mpr ⟨ha, hb⟩)
    refine (inv_le_inv_iff (inv_ne_zero (add_ne_zero_of_left (inv_ne_zero ha) b⁻¹)) hc).mp ?_
    rw [inv_inv]; exact sup_le ((inv_le_inv_iff ha hc).mpr hca) ((inv_le_inv_iff hb hc).mpr hcb)

/-- Definitional characterization of `a ⊓ b` in a `Tropical.IdempotentSemifield`. -/
theorem inf_def (a b : F) :
    a ⊓ b = by classical exact if a = 0 ∨ b = 0 then 0 else (a⁻¹ + b⁻¹)⁻¹ := rfl

/-- Harmonic-sum formula `a ⊓ b = (a⁻¹ + b⁻¹)⁻¹` for nonzero elements. -/
theorem inf_eq_inv_add_inv {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a ⊓ b = (a⁻¹ + b⁻¹)⁻¹ := by
  classical rw [inf_def]; split_ifs with h <;> simp_all

/-- Infimum with `0` on the left is `0`. -/
theorem zero_inf (a : F) : (0 : F) ⊓ a = 0 := by
  classical rw [inf_def]; split_ifs with h <;> simp at h ⊢

/-- Infimum with `0` on the right is `0`. -/
theorem inf_zero (a : F) : a ⊓ (0 : F) = 0 := by
  classical rw [inf_def]; split_ifs with h <;> simp at h ⊢

/-- Every `RingHom` from a `Tropical.IdempotentSemifield` into a `Semifield` preserves
nonzeroness. -/
theorem ringHom_map_ne_zero {K : Type*} [Semifield K] (f : F →+* K) {x : F} (hx : x ≠ 0) :
    f x ≠ 0 := fun h ↦ zero_ne_one (by
  have h1 := congrArg f (mul_inv_cancel₀ hx); rwa [map_mul, h, zero_mul, map_one] at h1)

/-- Every `RingHom` between `Tropical.IdempotentSemifield`s preserves binary infima. -/
theorem ringHom_map_inf {K : Type*} [IdempotentSemifield K] (f : F →+* K) (a b : F) :
    f (a ⊓ b) = f a ⊓ f b := by
  by_cases ha : a = 0; · subst ha; simp
  by_cases hb : b = 0; · subst hb; simp
  rw [inf_eq_inv_add_inv ha hb, inf_eq_inv_add_inv (ringHom_map_ne_zero f ha)
    (ringHom_map_ne_zero f hb), map_inv₀, map_add, map_inv₀, map_inv₀]

/-- An element `u : F` of an additively idempotent semifield is a *strong unit* if `1 ≤ u`
and every nonzero element `x : F` is bounded above by some natural power `u ^ n` (`x ≤ u ^ n`). -/
def IsStrongUnit (u : F) : Prop := 1 ≤ u ∧ ∀ x : F, x ≠ 0 → ∃ n : ℕ, x ≤ u ^ n

/-- Definitional unfolding of `Tropical.IdempotentSemifield.IsStrongUnit`. -/
theorem isStrongUnit_def (u : F) :
    IsStrongUnit u = (1 ≤ u ∧ ∀ x : F, x ≠ 0 → ∃ n : ℕ, x ≤ u ^ n) := rfl

@[simp, grind =] theorem isStrongUnit_iff {u : F} :
    IsStrongUnit u ↔ 1 ≤ u ∧ ∀ x : F, x ≠ 0 → ∃ n : ℕ, x ≤ u ^ n := Iff.rfl

/-- Any strong unit in an additively idempotent semifield is nonzero. -/
theorem IsStrongUnit.ne_zero {u : F} (hu : IsStrongUnit u) : u ≠ 0 :=
  fun h ↦ one_ne_zero (AddIdempotentSemiring.le_zero_iff.mp (h ▸ hu.1))

/-- Any strong unit satisfies `1 ≤ u`. -/
theorem IsStrongUnit.one_le {u : F} (hu : IsStrongUnit u) : 1 ≤ u := hu.1

end IdempotentSemifield

/-! ### Section 4: Rump's Semifield Construction `Tropical.RumpSemifield G` -/

/-- Rump's `max`-tropical semifield `G ∪ {0}` associated to an additive lattice-ordered group `G`,
defined on `WithZero (Multiplicative G)`. -/
def RumpSemifield (G : Type*) := WithZero (Multiplicative G)

namespace RumpSemifield

section Basic
variable {G : Type*}
/-- Embed `g : G` into `RumpSemifield G`. -/
def of (g : G) : RumpSemifield G :=
  ((Multiplicative.ofAdd g : Multiplicative G) : WithZero (Multiplicative G))

/-- View `a : Multiplicative G` as an element of `RumpSemifield G`. -/
def coe (a : Multiplicative G) : RumpSemifield G := (a : WithZero (Multiplicative G))

/-- Definitional unfolding of `RumpSemifield.of`. -/
theorem of_def (g : G) :
    of g = ((Multiplicative.ofAdd g : Multiplicative G) : WithZero (Multiplicative G)) := rfl

/-- Definitional unfolding of `RumpSemifield.coe`. -/
theorem coe_def (a : Multiplicative G) : coe a = (a : WithZero (Multiplicative G)) := rfl

/-- Explicit equivalence between `RumpSemifield G` and `WithZero (Multiplicative G)`. -/
def toWithZero : RumpSemifield G ≃ WithZero (Multiplicative G) := Equiv.refl _

/-- Definitional unfolding of `RumpSemifield.toWithZero`. -/
theorem toWithZero_def : ⇑(toWithZero (G := G)) = _root_.id := rfl

@[simp, grind =] theorem toWithZero_apply (x : RumpSemifield G) : toWithZero x = x := rfl

/-- `RumpSemifield.of` is injective. -/
theorem of_injective : Function.Injective (of (G := G)) :=
  WithZero.coe_injective.comp Multiplicative.ofAdd.injective

/-- `RumpSemifield.coe` is injective. -/
theorem coe_injective : Function.Injective (coe (G := G)) := WithZero.coe_injective

/-- Recursor splitting `x : RumpSemifield G` into `0` or `coe a`. -/
@[reducible, elab_as_elim]
def recZeroCoe {motive : RumpSemifield G → Sort*}
    (zero : motive (0 : WithZero (Multiplicative G)))
    (coe : ∀ a : Multiplicative G, motive (RumpSemifield.coe a)) : ∀ x, motive x
  | Option.none => zero | Option.some a => coe a
end Basic

section Algebra
/-- Tropical addition on `WithZero (Multiplicative G)`. -/
def add {G : Type*} [SemilatticeSup G] :
    WithZero (Multiplicative G) → WithZero (Multiplicative G) → WithZero (Multiplicative G)
  | 0, x => x | x, 0 => x
  | (a : Multiplicative G), (b : Multiplicative G) =>
    ((Multiplicative.ofAdd (Multiplicative.toAdd a ⊔ Multiplicative.toAdd b) :
      Multiplicative G) : WithZero (Multiplicative G))

variable {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]

/-- Canonical `Tropical.IdempotentSemifield` instance on `RumpSemifield G`. -/
instance instIdempotentSemifield : IdempotentSemifield (RumpSemifield G) :=
  let instW : CommGroupWithZero (WithZero (Multiplicative G)) := inferInstance
  let mk : G → WithZero (Multiplicative G) := fun g ↦
    ((Multiplicative.ofAdd g : Multiplicative G) : WithZero (Multiplicative G))
  let idem : ∀ x : WithZero (Multiplicative G), add x x = x := fun x ↦ by
    cases x using WithZero.recZeroCoe with | zero => rfl | coe a => exact congrArg mk (sup_idem _)
  let ldist : ∀ x y z : WithZero (Multiplicative G), x * add y z = add (x * y) (x * z) := by
    intro x y z; cases x using WithZero.recZeroCoe with | zero => simp [add] | coe a =>
    cases y using WithZero.recZeroCoe with | zero => simp [add] | coe b =>
    cases z using WithZero.recZeroCoe with
    | zero => simp [add]; rfl | coe c => exact congrArg mk (add_sup _ _ _)
  { add := add (G := G), add_assoc := fun x y z ↦ by
      cases x using WithZero.recZeroCoe with | zero => rfl | coe a =>
      cases y using WithZero.recZeroCoe with | zero => rfl | coe b =>
      cases z using WithZero.recZeroCoe with | zero => rfl | coe c =>
        exact congrArg mk (sup_assoc _ _ _),
    zero := (0 : WithZero (Multiplicative G)), zero_add := fun _ ↦ rfl,
    add_zero := fun x ↦ by cases x <;> rfl,
    nsmul := fun n x ↦ if n = 0 then (0 : WithZero (Multiplicative G)) else x,
    nsmul_zero := fun _ ↦ rfl, nsmul_succ := fun n x ↦ Nat.rec rfl (fun _ _ ↦ (idem x).symm) n,
    add_comm := fun x y ↦ by cases x using WithZero.recZeroCoe with
      | zero => cases y using WithZero.recZeroCoe <;> rfl
      | coe a => cases y using WithZero.recZeroCoe with | zero => rfl | coe b =>
        exact congrArg mk (sup_comm _ _),
    mul := instW.mul, left_distrib := ldist,
    right_distrib := fun (x y z : WithZero (Multiplicative G)) ↦ by
      change add x y * z = add (x * z) (y * z)
      rw [mul_comm (add x y) z, ldist, mul_comm z x, mul_comm z y],
    zero_mul := instW.zero_mul, mul_zero := instW.mul_zero, mul_assoc := instW.mul_assoc,
    one := instW.one, one_mul := instW.one_mul, mul_one := instW.mul_one,
    natCast := fun n ↦ if n = 0 then (0 : WithZero (Multiplicative G)) else instW.one,
    natCast_zero := rfl, natCast_succ := fun n ↦ Nat.rec rfl (fun _ _ ↦ (idem instW.one).symm) n,
    mul_comm := instW.mul_comm, inv := instW.inv, div := instW.div,
    div_eq_mul_inv := instW.div_eq_mul_inv, zpow := instW.zpow, zpow_zero' := instW.zpow_zero',
    zpow_succ' := instW.zpow_succ', zpow_neg' := instW.zpow_neg',
    exists_pair_ne := instW.exists_pair_ne, mul_inv_cancel := instW.mul_inv_cancel,
    inv_zero := instW.inv_zero,
    nnratCast := fun q ↦ if q = 0 then (0 : WithZero (Multiplicative G)) else instW.one,
    nnratCast_def := fun q ↦ by
      let z0 : WithZero (Multiplicative G) := 0; let o1 := instW.one; by_cases hq : q = 0
      · subst hq; change (if (0 : ℚ≥0) = 0 then z0 else o1) =
          (if (0 : ℕ) = 0 then z0 else o1) / (if (1 : ℕ) = 0 then z0 else o1)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_div]
      · have hn : q.num ≠ 0 := NNRat.num_ne_zero.mpr hq
        have hd : (q.den : ℕ) ≠ 0 := (q : ℚ).den_nz
        change (if q = 0 then z0 else o1) =
          (if q.num = 0 then z0 else o1) / (if (q.den : ℕ) = 0 then z0 else o1)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq), ite_eq_right_iff.mpr (fun h ↦ absurd h hn),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hd), div_self WithZero.coe_ne_zero]; rfl,
    nnqsmul := fun q x ↦ if q = 0 then (0 : WithZero (Multiplicative G)) else x,
    nnqsmul_def := fun q (x : WithZero (Multiplicative G)) ↦ by
      let z0 : WithZero (Multiplicative G) := 0; let o1 := instW.one; by_cases hq : q = 0
      · subst hq
        change (if (0 : ℚ≥0) = 0 then z0 else x) = (if (0 : ℚ≥0) = 0 then z0 else o1) * x
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; exact (instW.zero_mul x).symm
      · change (if q = 0 then z0 else x) = (if q = 0 then z0 else o1) * x
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq), ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]
        exact (instW.one_mul x).symm,
    add_idem := idem }

theorem zero_add_eq (x : RumpSemifield G) : (0 : RumpSemifield G) + x = x := zero_add x

theorem add_zero_eq (x : RumpSemifield G) : x + (0 : RumpSemifield G) = x := add_zero x

@[simp, grind =] theorem coe_add_coe (a b : Multiplicative G) : coe a + coe b =
    coe (Multiplicative.ofAdd (Multiplicative.toAdd a ⊔ Multiplicative.toAdd b)) := rfl

@[simp, grind =] theorem of_add_of (g h : G) : of g + of h = of (g ⊔ h) := rfl

@[simp] theorem of_ne_zero (g : G) : of g ≠ (0 : RumpSemifield G) := WithZero.coe_ne_zero

@[simp] theorem coe_ne_zero (a : Multiplicative G) : coe a ≠ (0 : RumpSemifield G) :=
  WithZero.coe_ne_zero

@[simp] theorem of_zero : of (0 : G) = 1 := rfl

@[simp, grind =] theorem of_add (g h : G) : of (g + h) = of g * of h := rfl

@[simp, grind =] theorem of_neg (g : G) : of (-g) = (of g)⁻¹ := rfl

@[simp, grind =] theorem of_sub (g h : G) : of (g - h) = of g / of h := rfl

@[simp, grind =] theorem of_nsmul (n : ℕ) (g : G) : of (n • g) = (of g) ^ n := by
  induction n with | zero => simp | succ n ih => rw [succ_nsmul, of_add, ih, pow_succ]

@[simp, grind =] theorem of_zsmul (k : ℤ) (g : G) : of (k • g) = (of g) ^ k := by
  cases k with | ofNat n => simp | negSucc n => simp

@[simp, grind =] theorem of_le_of {g h : G} : of g ≤ of h ↔ g ≤ h := by
  rw [AddIdempotentSemiring.le_iff_add_eq_right, of_add_of, of_injective.eq_iff, sup_eq_right]

@[simp, grind =] theorem of_lt_of {g h : G} : of g < of h ↔ g < h :=
  lt_iff_lt_of_le_iff_le' of_le_of of_le_of

@[simp] theorem zero_lt_of (g : G) : (0 : RumpSemifield G) < of g :=
  lt_of_le_of_ne (AddIdempotentSemiring.zero_le _) (of_ne_zero g).symm

/-- Embedded group elements are never `≤ 0` in `RumpSemifield G`. -/
theorem not_of_le_zero (g : G) : ¬ of g ≤ (0 : RumpSemifield G) :=
  fun h ↦ of_ne_zero g (AddIdempotentSemiring.le_zero_iff.mp h)

@[simp, grind =] theorem of_inf_of (g h : G) : of g ⊓ of h = of (g ⊓ h) := by
  rw [IdempotentSemifield.inf_eq_inv_add_inv (of_ne_zero g) (of_ne_zero h), ← of_neg, ← of_neg,
    of_add_of, ← of_neg, neg_sup, neg_neg, neg_neg]

/-- Extract the underlying `G` element from a nonzero element of `RumpSemifield G`. -/
def unzero {x : RumpSemifield G} (hx : x ≠ 0) : G :=
  Multiplicative.toAdd (WithZero.unzero (α := Multiplicative G) hx)

@[simp] theorem of_unzero {x : RumpSemifield G} (hx : x ≠ 0) : of (unzero hx) = x :=
  WithZero.coe_unzero (α := Multiplicative G) hx

@[simp] theorem unzero_of (g : G) : unzero (of_ne_zero g) = g :=
  WithZero.unzero_coe (x := Multiplicative.ofAdd g) WithZero.coe_ne_zero

end Algebra

section Functoriality
variable {G H K : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
  [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H]
  [AddCommGroup K] [Lattice K] [IsOrderedAddMonoid K]

/-- Underlying function of `RumpSemifield.map f`. -/
def mapFun (f : LatticeAddMonoidHom G H) : RumpSemifield G → RumpSemifield H :=
  recZeroCoe (0 : WithZero (Multiplicative H)) fun a ↦ of (f (Multiplicative.toAdd a))

/-- Functorial action of `RumpSemifield` on a `LatticeAddMonoidHom G H`. -/
def map (f : LatticeAddMonoidHom G H) : RumpSemifield G →+* RumpSemifield H where
  toFun := mapFun f
  map_one' := congrArg of (map_zero f)
  map_zero' := rfl
  map_mul' x y := by cases x using recZeroCoe with
    | zero => cases y using recZeroCoe <;> rfl
    | coe a => cases y using recZeroCoe with
      | zero => rfl | coe b => exact congrArg of (map_add f _ _)
  map_add' x y := by cases x using recZeroCoe with
    | zero => cases y using recZeroCoe <;> rfl
    | coe a => cases y using recZeroCoe with
      | zero => rfl | coe b => exact congrArg of (map_sup f _ _)

/-- Definitional unfolding of `RumpSemifield.map`. -/
theorem map_def (f : LatticeAddMonoidHom G H) : ⇑(map f) = mapFun f := rfl

@[simp, grind =] theorem map_zero_eq (f : LatticeAddMonoidHom G H) :
    map f (0 : RumpSemifield G) = (0 : RumpSemifield H) := rfl

@[simp, grind =] theorem map_coe (f : LatticeAddMonoidHom G H) (a : Multiplicative G) :
    map f (coe a) = coe (Multiplicative.ofAdd (f (Multiplicative.toAdd a))) := rfl

@[simp, grind =] theorem map_of (f : LatticeAddMonoidHom G H) (g : G) :
    map f (of g) = of (f g) := rfl

@[simp, grind =] theorem map_id :
    map (LatticeAddMonoidHom.id G) = RingHom.id (RumpSemifield G) := by
  ext x; cases x using recZeroCoe <;> rfl

@[simp, grind =] theorem map_comp (g : LatticeAddMonoidHom H K) (f : LatticeAddMonoidHom G H) :
    map (g.comp f) = (map g).comp (map f) := by ext x; cases x using recZeroCoe <;> rfl

end Functoriality

end RumpSemifield

/-! ### Section 5: Detropicalization Group `Tropical.DetropGroup F` and Rump's Equivalence -/

/-- The detropicalization abelian lattice-ordered group `Additive Fˣ` of nonzero elements of an
additively idempotent semifield `F`, ordered via `Units.val`. -/
def DetropGroup (F : Type*) [IdempotentSemifield F] := Additive Fˣ

namespace DetropGroup

section Basic
variable {F : Type*} [IdempotentSemifield F]
/-- Wrap a unit `u : Fˣ` in `DetropGroup F`. -/
def of (u : Fˣ) : DetropGroup F := Additive.ofMul u

/-- Unwrap `x : DetropGroup F` as a unit in `Fˣ`. -/
def toUnits (x : DetropGroup F) : Fˣ := Additive.toMul x

/-- Underlying nonzero element of `F` for `x : DetropGroup F`. -/
def val (x : DetropGroup F) : F := (x.toUnits : F)

/-- Wrap a nonzero element `a : F` into `DetropGroup F`. -/
def ofNonzero {a : F} (ha : a ≠ 0) : DetropGroup F := of (Units.mk0 a ha)

/-- Definitional unfolding of `DetropGroup.of`. -/
theorem of_def (u : Fˣ) : of u = Additive.ofMul u := rfl

/-- Definitional unfolding of `DetropGroup.toUnits`. -/
theorem toUnits_def (x : DetropGroup F) : toUnits x = Additive.toMul x := rfl

/-- Definitional unfolding of `DetropGroup.val`. -/
theorem val_def (x : DetropGroup F) : val x = (x.toUnits : F) := rfl

/-- Definitional unfolding of `DetropGroup.ofNonzero`. -/
theorem ofNonzero_def {a : F} (ha : a ≠ 0) : ofNonzero ha = of (Units.mk0 a ha) := rfl

@[ext] theorem ext {x y : DetropGroup F} (h : x.val = y.val) : x = y :=
  Additive.toMul.injective (Units.ext h)

@[simp, grind =] theorem val_of (u : Fˣ) : (of u).val = (u : F) := rfl

@[simp, grind =] theorem val_ofNonzero {a : F} (ha : a ≠ 0) : (ofNonzero ha).val = a := rfl

@[simp] theorem val_ne_zero (x : DetropGroup F) : x.val ≠ 0 := x.toUnits.ne_zero

@[simp] theorem ofNonzero_val (x : DetropGroup F) : ofNonzero x.val_ne_zero = x := ext rfl

instance instAddCommGroup : AddCommGroup (DetropGroup F) :=
  inferInstanceAs (AddCommGroup (Additive Fˣ))

@[simp, grind =] theorem val_zero : (0 : DetropGroup F).val = 1 := rfl

@[simp, grind =] theorem val_add (x y : DetropGroup F) : (x + y).val = x.val * y.val := rfl

@[simp, grind =] theorem val_neg (x : DetropGroup F) : (-x).val = (x.val)⁻¹ :=
  Units.val_inv_eq_inv_val x.toUnits

@[simp, grind =] theorem val_sub (x y : DetropGroup F) : (x - y).val = x.val / y.val := by
  rw [sub_eq_add_neg, val_add, val_neg, div_eq_mul_inv]

@[simp, grind =] theorem val_nsmul (n : ℕ) (x : DetropGroup F) : (n • x).val = x.val ^ n := by
  induction n with | zero => simp | succ n ih => rw [succ_nsmul, val_add, ih, pow_succ]

@[simp, grind =] theorem val_zsmul (k : ℤ) (x : DetropGroup F) : (k • x).val = x.val ^ k := by
  cases k with | ofNat n => simp | negSucc n => simp [negSucc_zsmul]

/-- Canonical `Lattice` instance on `DetropGroup F` induced by `Units.val` order in `F`. -/
noncomputable instance instLattice : Lattice (DetropGroup F) :=
  { le := fun x y ↦ x.val ≤ y.val, lt := fun x y ↦ x.val < y.val,
    le_refl := fun x ↦ le_refl x.val, le_trans := fun _ _ _ ↦ le_trans,
    le_antisymm := fun _ _ hxy hyx ↦ ext (le_antisymm hxy hyx),
    lt_iff_le_not_ge := fun _ _ ↦ lt_iff_le_not_ge,
    sup := fun x y ↦ ofNonzero (AddIdempotentSemiring.add_ne_zero_of_left x.val_ne_zero y.val),
    le_sup_left := fun _ _ ↦ show _ ≤ _ + _ from le_sup_left,
    le_sup_right := fun _ _ ↦ show _ ≤ _ + _ from le_sup_right,
    sup_le := fun _ _ _ hxz hyz ↦ show _ + _ ≤ _ from sup_le hxz hyz,
    inf := fun x y ↦ ofNonzero (inv_ne_zero
      (AddIdempotentSemiring.add_ne_zero_of_left (inv_ne_zero x.val_ne_zero) (y.val)⁻¹)),
    inf_le_left := fun x y ↦ by change (x.val⁻¹ + y.val⁻¹)⁻¹ ≤ x.val; rw [←
      IdempotentSemifield.inf_eq_inv_add_inv x.val_ne_zero y.val_ne_zero]; exact inf_le_left,
    inf_le_right := fun x y ↦ by change (x.val⁻¹ + y.val⁻¹)⁻¹ ≤ y.val; rw [←
      IdempotentSemifield.inf_eq_inv_add_inv x.val_ne_zero y.val_ne_zero]; exact inf_le_right,
    le_inf := fun z x y hzx hzy ↦ by change z.val ≤ (x.val⁻¹ + y.val⁻¹)⁻¹; rw [←
      IdempotentSemifield.inf_eq_inv_add_inv x.val_ne_zero y.val_ne_zero]; exact le_inf hzx hzy }

@[simp, grind =] theorem le_iff {x y : DetropGroup F} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

@[simp, grind =] theorem lt_iff {x y : DetropGroup F} : x < y ↔ x.val < y.val := Iff.rfl

@[simp, grind =] theorem val_sup (x y : DetropGroup F) : (x ⊔ y).val = x.val + y.val := rfl

@[simp, grind =] theorem val_inf (x y : DetropGroup F) : (x ⊓ y).val = x.val ⊓ y.val :=
  (IdempotentSemifield.inf_eq_inv_add_inv x.val_ne_zero y.val_ne_zero).symm

noncomputable instance instIsOrderedAddMonoid : IsOrderedAddMonoid (DetropGroup F) :=
  { add_le_add_left := fun x y h z ↦ by
      have h' : x.val ≤ y.val := h; rw [le_iff, val_add, val_add]; exact mul_le_mul_left h' z.val }

end Basic

section Functoriality
variable {F K L : Type*} [IdempotentSemifield F] [IdempotentSemifield K] [IdempotentSemifield L]
/-- Functorial action of `DetropGroup` on a `RingHom` `f : F →+* K`. -/
noncomputable def map (f : F →+* K) : LatticeAddMonoidHom (DetropGroup F) (DetropGroup K) :=
  { toFun := fun x ↦ of (Units.map f.toMonoidHom x.toUnits), map_zero' := ext (map_one f),
    map_add' := fun x y ↦ ext (map_mul f x.val y.val),
    map_sup' := fun x y ↦ ext (map_add f x.val y.val), map_inf' := fun x y ↦ ext (by
      have h1 : (of ((Units.map f.toMonoidHom) (x ⊓ y).toUnits)).val = f (x ⊓ y).val := rfl
      have h2 : (of ((Units.map f.toMonoidHom) x.toUnits) ⊓ of ((Units.map f.toMonoidHom)
        y.toUnits)).val = f x.val ⊓ f y.val := val_inf _ _
      rw [h1, h2, val_inf, IdempotentSemifield.ringHom_map_inf]) }

/-- Definitional unfolding of `DetropGroup.map`. -/
theorem map_def (f : F →+* K) :
    ⇑(map f) = fun x : DetropGroup F ↦ of (Units.map f.toMonoidHom x.toUnits) := rfl

@[simp, grind =] theorem val_map (f : F →+* K) (x : DetropGroup F) : (map f x).val = f x.val := rfl

@[simp, grind =] theorem map_id : map (RingHom.id F) = LatticeAddMonoidHom.id (DetropGroup F) :=
  LatticeAddMonoidHom.ext fun _ ↦ ext rfl

@[simp, grind =] theorem map_comp (g : K →+* L) (f : F →+* K) :
    map (g.comp f) = (map g).comp (map f) := LatticeAddMonoidHom.ext fun _ ↦ ext rfl

end Functoriality

end DetropGroup

section RumpEquivalence

/-- Bundled category `Tropical.IdempotentSemifieldCat` of `max`-convention additively idempotent
semifields and ring homomorphisms. -/
structure IdempotentSemifieldCat : Type (u + 1) where
  /-- Construct an object of `Tropical.IdempotentSemifieldCat`. -/
  of ::
  /-- Underlying carrier type of the additively idempotent semifield. -/
  carrier : Type u
  [instIdempotentSemifield : IdempotentSemifield carrier]

attribute [instance] IdempotentSemifieldCat.instIdempotentSemifield

namespace IdempotentSemifieldCat
instance instCoeSort : CoeSort IdempotentSemifieldCat.{u} (Type u) := ⟨carrier⟩
attribute [coe] carrier
/-- Morphisms in `Tropical.IdempotentSemifieldCat`, wrapping `RingHom`. -/
@[ext] structure Hom (X Y : IdempotentSemifieldCat.{u}) where
  /-- Construct a morphism in `Tropical.IdempotentSemifieldCat`. -/
  mk ::
  /-- Underlying `RingHom`. -/
  hom' : X →+* Y

instance instLargeCategory : LargeCategory.{u} IdempotentSemifieldCat.{u} :=
  { Hom := Hom, id := fun X ↦ ⟨RingHom.id X⟩, comp := fun f g ↦ ⟨g.hom'.comp f.hom'⟩ }

instance instConcreteCategory : ConcreteCategory IdempotentSemifieldCat.{u} (fun X Y ↦ X →+* Y) :=
  { hom := fun f ↦ f.hom', ofHom := fun f ↦ ⟨f⟩ }

/-- Unwrap the underlying `RingHom`. -/
abbrev Hom.hom {X Y : IdempotentSemifieldCat.{u}} (f : X ⟶ Y) : X →+* Y := f.hom'

/-- Lift a `RingHom` into `Tropical.IdempotentSemifieldCat`. -/
abbrev ofHom {X Y : Type u} [IdempotentSemifield X] [IdempotentSemifield Y] (f : X →+* Y) :
    of X ⟶ of Y := ⟨f⟩

@[ext] theorem ext {X Y : IdempotentSemifieldCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) :
    f = g := ConcreteCategory.hom_ext _ _ w
end IdempotentSemifieldCat

/-- Canonical order-preserving additive group isomorphism `DetropGroup (RumpSemifield G) ≃+o G`. -/
def detropRumpOrderAddIso (G : Type*) [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] :
    DetropGroup (RumpSemifield G) ≃+o G :=
  { toFun := fun x ↦ RumpSemifield.unzero x.val_ne_zero,
    invFun := fun g ↦ DetropGroup.ofNonzero (RumpSemifield.of_ne_zero g),
    left_inv := fun x ↦ DetropGroup.ext (by simp), right_inv := RumpSemifield.unzero_of,
    map_add' := fun _ _ ↦ RumpSemifield.of_injective (by simp), map_le_map_iff' := fun {x y} ↦ by
      rw [DetropGroup.le_iff, ← RumpSemifield.of_le_of (g := RumpSemifield.unzero x.val_ne_zero)
        (h := RumpSemifield.unzero y.val_ne_zero), RumpSemifield.of_unzero,
        RumpSemifield.of_unzero] }

@[simp, grind =] theorem detropRumpOrderAddIso_ofNonzero {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (g : G) :
    detropRumpOrderAddIso G (DetropGroup.ofNonzero (RumpSemifield.of_ne_zero g)) = g :=
  RumpSemifield.unzero_of g

@[simp, grind =] theorem detropRumpOrderAddIso_symm_apply {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (g : G) :
    (detropRumpOrderAddIso G).symm g = DetropGroup.ofNonzero (RumpSemifield.of_ne_zero g) := rfl

/-- Naturality of `detropRumpOrderAddIso`. -/
theorem detropRumpOrderAddIso_naturality {G H : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H]
    (f : LatticeAddMonoidHom G H) (x : DetropGroup (RumpSemifield G)) :
    detropRumpOrderAddIso H (DetropGroup.map (RumpSemifield.map f) x) =
      f (detropRumpOrderAddIso G x) := RumpSemifield.of_injective (by
  change RumpSemifield.of (RumpSemifield.unzero _) =
    RumpSemifield.of (f (RumpSemifield.unzero _))
  rw [RumpSemifield.of_unzero, ← RumpSemifield.map_of, RumpSemifield.of_unzero,
    DetropGroup.val_map])

/-- Underlying forward map of `rumpDetropRingEquiv`. -/
def rumpDetropFun (F : Type*) [IdempotentSemifield F] : RumpSemifield (DetropGroup F) → F :=
  RumpSemifield.recZeroCoe (0 : F) fun a ↦ (Multiplicative.toAdd a).val

/-- Canonical ring isomorphism `RumpSemifield (DetropGroup F) ≃+* F`. -/
noncomputable def rumpDetropRingEquiv (F : Type*) [IdempotentSemifield F] :
    RumpSemifield (DetropGroup F) ≃+* F where
  toFun := rumpDetropFun F
  invFun y := @dite (RumpSemifield (DetropGroup F)) (y = 0) (Classical.propDecidable _)
    (fun _ ↦ 0) (fun hy ↦ RumpSemifield.of (DetropGroup.ofNonzero hy))
  left_inv z := by
    cases z using RumpSemifield.recZeroCoe with
    | zero => dsimp [rumpDetropFun]; split_ifs with h <;> [rfl; exact absurd rfl h]
    | coe a =>
      dsimp [rumpDetropFun]; split_ifs with h
      · exact absurd h (Multiplicative.toAdd a).val_ne_zero
      · congr 1; exact Multiplicative.toAdd.injective (DetropGroup.ext rfl)
  right_inv y := by dsimp; split_ifs with hy <;> [exact hy.symm; exact DetropGroup.val_ofNonzero hy]
  map_mul' z₁ z₂ := by
    cases z₁ using RumpSemifield.recZeroCoe with
    | zero => cases z₂ using RumpSemifield.recZeroCoe <;> exact (zero_mul _).symm
    | coe a => cases z₂ using RumpSemifield.recZeroCoe with
      | zero => exact (mul_zero _).symm | coe b => exact congrArg DetropGroup.val (toAdd_mul a b)
  map_add' z₁ z₂ := by
    cases z₁ using RumpSemifield.recZeroCoe with
    | zero => cases z₂ using RumpSemifield.recZeroCoe <;> exact (zero_add _).symm
    | coe a => cases z₂ using RumpSemifield.recZeroCoe with
      | zero => exact (add_zero _).symm | coe b => exact DetropGroup.val_sup _ _

@[simp, grind =] theorem rumpDetropRingEquiv_zero (F : Type*) [IdempotentSemifield F] :
    rumpDetropRingEquiv F (0 : RumpSemifield (DetropGroup F)) = 0 := rfl

@[simp, grind =] theorem rumpDetropRingEquiv_of (F : Type*) [IdempotentSemifield F]
    (x : DetropGroup F) : rumpDetropRingEquiv F (RumpSemifield.of x) = x.val := rfl

@[simp, grind =] theorem rumpDetropRingEquiv_symm_of (F : Type*) [IdempotentSemifield F]
    (x : DetropGroup F) : (rumpDetropRingEquiv F).symm x.val = RumpSemifield.of x := by
  have h : rumpDetropRingEquiv F (RumpSemifield.of x) = x.val := rfl
  rw [← h, (rumpDetropRingEquiv F).symm_apply_apply]

/-- Naturality of `(rumpDetropRingEquiv _).symm`. -/
theorem rumpDetropRingEquiv_symm_naturality {F K : Type*}
    [IdempotentSemifield F] [IdempotentSemifield K] (f : F →+* K) (y : F) :
    (rumpDetropRingEquiv K).symm (f y) =
      RumpSemifield.map (DetropGroup.map f) ((rumpDetropRingEquiv F).symm y) := by
  by_cases hy : y = 0; · subst hy; simp
  have hfy : f y ≠ 0 := IdempotentSemifield.ringHom_map_ne_zero f hy
  change (rumpDetropRingEquiv K).symm (DetropGroup.ofNonzero hfy).val =
    RumpSemifield.map (DetropGroup.map f)
      ((rumpDetropRingEquiv F).symm (DetropGroup.ofNonzero hy).val)
  rw [rumpDetropRingEquiv_symm_of, rumpDetropRingEquiv_symm_of, RumpSemifield.map_of]
  congr 1; exact DetropGroup.ext rfl

/-- Detropicalization functor `DetropGroup : Tropical.IdempotentSemifieldCat ⥤
Order.AbelianLGroupCat`. -/
noncomputable def detropFunctor : IdempotentSemifieldCat.{u} ⥤ AbelianLGroupCat.{u} :=
  { obj := fun F ↦ AbelianLGroupCat.of (DetropGroup F),
    map := fun f ↦ AbelianLGroupCat.ofHom (DetropGroup.map (IdempotentSemifieldCat.Hom.hom f)),
    map_id := fun _ ↦ AbelianLGroupCat.ext fun _ ↦ DetropGroup.ext rfl,
    map_comp := fun _ _ ↦ AbelianLGroupCat.ext fun _ ↦ DetropGroup.ext rfl }

/-- Rump tropicalization functor `RumpSemifield : Order.AbelianLGroupCat ⥤
Tropical.IdempotentSemifieldCat`. -/
def rumpFunctor : AbelianLGroupCat.{u} ⥤ IdempotentSemifieldCat.{u} :=
  { obj := fun G ↦ IdempotentSemifieldCat.of (RumpSemifield G),
    map := fun f ↦ IdempotentSemifieldCat.ofHom (RumpSemifield.map (AbelianLGroupCat.Hom.hom f)),
    map_id := fun _ ↦ IdempotentSemifieldCat.ext fun x ↦
      RumpSemifield.recZeroCoe rfl (fun _ ↦ rfl) x,
    map_comp := fun _ _ ↦ IdempotentSemifieldCat.ext fun x ↦
      RumpSemifield.recZeroCoe rfl (fun _ ↦ rfl) x }

/-- **Rump's Categorical Equivalence** between `max`-convention additively idempotent semifields
and abelian lattice-ordered groups: `Tropical.IdempotentSemifieldCat ≌
Order.AbelianLGroupCat`. -/
noncomputable def rumpEquivalence : IdempotentSemifieldCat.{u} ≌ AbelianLGroupCat.{u} where
  functor := detropFunctor; inverse := rumpFunctor
  unitIso := NatIso.ofComponents
    (fun F ↦ ⟨IdempotentSemifieldCat.ofHom (rumpDetropRingEquiv F).symm.toRingHom,
      IdempotentSemifieldCat.ofHom (rumpDetropRingEquiv F).toRingHom,
      IdempotentSemifieldCat.ext (rumpDetropRingEquiv F).apply_symm_apply,
      IdempotentSemifieldCat.ext (rumpDetropRingEquiv F).symm_apply_apply⟩)
    (fun f ↦ IdempotentSemifieldCat.ext
      (rumpDetropRingEquiv_symm_naturality (IdempotentSemifieldCat.Hom.hom f)))
  counitIso := NatIso.ofComponents
    (fun G ↦ ⟨AbelianLGroupCat.ofHom (detropRumpOrderAddIso G).toLatticeAddMonoidHom,
      AbelianLGroupCat.ofHom (detropRumpOrderAddIso G).symm.toLatticeAddMonoidHom,
      AbelianLGroupCat.ext (detropRumpOrderAddIso G).symm_apply_apply,
      AbelianLGroupCat.ext (detropRumpOrderAddIso G).apply_symm_apply⟩)
    (fun f ↦ AbelianLGroupCat.ext (detropRumpOrderAddIso_naturality (AbelianLGroupCat.Hom.hom f)))
  functor_unitIso_comp F := AbelianLGroupCat.ext fun x ↦ by
    have hmap : DetropGroup.map (rumpDetropRingEquiv F).symm.toRingHom (x : DetropGroup F) =
        DetropGroup.ofNonzero (RumpSemifield.of_ne_zero (x : DetropGroup F)) :=
      DetropGroup.ext ((DetropGroup.val_map _ _).trans (rumpDetropRingEquiv_symm_of F x))
    exact (congrArg (detropRumpOrderAddIso (DetropGroup F)) hmap).trans
      (detropRumpOrderAddIso_ofNonzero x)

end RumpEquivalence

/-! ### Section 6: Strong Units and Unital Tropicalization Equivalence with MV-Algebras -/

namespace IdempotentSemifield
variable {F : Type*} [IdempotentSemifield F]

/-- Characterization of strong units via `Order.IsStrongOrderUnit` on `DetropGroup F`. -/
theorem isStrongUnit_val_iff_detropGroup (u : DetropGroup F) :
    IsStrongUnit u.val ↔ Order.IsStrongOrderUnit u := by
  rw [isStrongUnit_iff, Order.isStrongOrderUnit_iff_exists_le]
  refine and_congr Iff.rfl ⟨fun h g ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h g.val g.val_ne_zero
    exact ⟨n, by rwa [DetropGroup.le_iff, DetropGroup.val_nsmul]⟩
  · obtain ⟨n, hn⟩ := h (DetropGroup.ofNonzero hx)
    rw [DetropGroup.le_iff, DetropGroup.val_ofNonzero, DetropGroup.val_nsmul] at hn; exact ⟨n, hn⟩

/-- Nonzero strong-unit equivalence with `Order.IsStrongOrderUnit (DetropGroup.ofNonzero hu)`. -/
theorem isStrongUnit_iff_detropGroup {u : F} (hu : u ≠ 0) :
    IsStrongUnit u ↔ Order.IsStrongOrderUnit (DetropGroup.ofNonzero hu) := by
  simpa only [DetropGroup.val_ofNonzero] using
    isStrongUnit_val_iff_detropGroup (DetropGroup.ofNonzero hu)

end IdempotentSemifield

section UnitalTropicalizationEquivalence

/-- Bundled category `Tropical.IdempotentSemifieldWithUnitCat` of pairs `(F, u)` where `F` is a
`max`-convention additively idempotent semifield and `u : F` is a strong unit. -/
structure IdempotentSemifieldWithUnitCat : Type (u + 1) where
  /-- Construct an object of `Tropical.IdempotentSemifieldWithUnitCat`. -/
  of ::
  /-- Underlying carrier type of the additively idempotent semifield. -/
  carrier : Type u
  [instIdempotentSemifield : IdempotentSemifield carrier]
  /-- Distinguished strong multiplicative unit. -/
  unit : carrier
  /-- Proof that `unit` is a strong unit. -/
  isStrongUnit : IdempotentSemifield.IsStrongUnit unit

attribute [instance] IdempotentSemifieldWithUnitCat.instIdempotentSemifield

namespace IdempotentSemifieldWithUnitCat
instance instCoeSort : CoeSort IdempotentSemifieldWithUnitCat.{u} (Type u) := ⟨carrier⟩
attribute [coe] carrier
/-- Unit-preserving ring homomorphisms between objects of `IdempotentSemifieldWithUnitCat`. -/
@[ext] structure Hom (X Y : IdempotentSemifieldWithUnitCat.{u}) where
  /-- Construct a morphism in `Tropical.IdempotentSemifieldWithUnitCat`. -/
  mk ::
  /-- Underlying `RingHom`. -/
  toRingHom : X →+* Y
  /-- Preservation of the distinguished strong unit. -/
  map_unit' : toRingHom X.unit = Y.unit

instance instFunLike (X Y : IdempotentSemifieldWithUnitCat.{u}) : FunLike (Hom X Y) X Y :=
  { coe := fun f ↦ f.toRingHom,
    coe_injective := fun f g h ↦ by cases f; cases g; congr; exact DFunLike.coe_injective h }

instance instRingHomClass (X Y : IdempotentSemifieldWithUnitCat.{u}) : RingHomClass (Hom X Y) X Y :=
  { map_mul := fun f ↦ f.toRingHom.map_mul', map_one := fun f ↦ f.toRingHom.map_one',
    map_add := fun f ↦ f.toRingHom.map_add', map_zero := fun f ↦ f.toRingHom.map_zero' }

@[simp, grind =] theorem Hom.map_unit {X Y : IdempotentSemifieldWithUnitCat.{u}} (f : Hom X Y) :
    f X.unit = Y.unit := f.map_unit'

instance instLargeCategory : LargeCategory.{u} IdempotentSemifieldWithUnitCat.{u} :=
  { Hom := Hom, id := fun X ↦ ⟨RingHom.id X, rfl⟩,
    comp := fun f g ↦ ⟨g.toRingHom.comp f.toRingHom, (congrArg g f.map_unit).trans g.map_unit⟩ }

instance instConcreteCategory : ConcreteCategory IdempotentSemifieldWithUnitCat.{u} Hom :=
  { hom := fun f ↦ f, ofHom := fun f ↦ f }

@[ext] theorem ext {X Y : IdempotentSemifieldWithUnitCat.{u}} {f g : X ⟶ Y}
    (w : ∀ x : X, f x = g x) : f = g := ConcreteCategory.hom_ext _ _ w
end IdempotentSemifieldWithUnitCat

/-- Unital detropicalization functor `Tropical.IdempotentSemifieldWithUnitCat ⥤
Order.UnitalAbelianLGroupCat`. -/
noncomputable def unitalDetropFunctor :
    IdempotentSemifieldWithUnitCat.{u} ⥤ UnitalAbelianLGroupCat.{u} where
  obj X := UnitalAbelianLGroupCat.of (DetropGroup X) (DetropGroup.ofNonzero X.isStrongUnit.ne_zero)
    ((IdempotentSemifield.isStrongUnit_iff_detropGroup X.isStrongUnit.ne_zero).mp X.isStrongUnit)
  map f := UnitalAbelianLGroupCat.ofHom
    { toLatticeAddMonoidHom := DetropGroup.map f.toRingHom,
      map_unit' := DetropGroup.ext (by simp [f.map_unit']) }
  map_id _ := UnitalAbelianLGroupCat.ext fun _ ↦ DetropGroup.ext rfl
  map_comp _ _ := UnitalAbelianLGroupCat.ext fun _ ↦ DetropGroup.ext rfl

/-- Unital Rump tropicalization functor `Order.UnitalAbelianLGroupCat ⥤
Tropical.IdempotentSemifieldWithUnitCat`. -/
def unitalRumpFunctor : UnitalAbelianLGroupCat.{u} ⥤ IdempotentSemifieldWithUnitCat.{u} where
  obj G := IdempotentSemifieldWithUnitCat.of (RumpSemifield G) (RumpSemifield.of G.unit)
    ((IdempotentSemifield.isStrongUnit_iff_detropGroup (RumpSemifield.of_ne_zero G.unit)).mpr
      (detropRumpOrderAddIso_symm_apply G.unit ▸ G.isStrongOrderUnit.map_surjective
        (detropRumpOrderAddIso G).symm.toLatticeAddMonoidHom
        (detropRumpOrderAddIso G).symm.surjective))
  map f :=
    { toRingHom := RumpSemifield.map f.hom.toLatticeAddMonoidHom,
      map_unit' := by simp [RumpSemifield.map_of] }
  map_id _ := IdempotentSemifieldWithUnitCat.ext fun x ↦
    RumpSemifield.recZeroCoe rfl (fun _ ↦ rfl) x
  map_comp _ _ := IdempotentSemifieldWithUnitCat.ext fun x ↦
    RumpSemifield.recZeroCoe rfl (fun _ ↦ rfl) x

/-- Unital Rump equivalence `Tropical.IdempotentSemifieldWithUnitCat ≌
Order.UnitalAbelianLGroupCat`. -/
noncomputable def unitalRumpEquivalence :
    IdempotentSemifieldWithUnitCat.{u} ≌ UnitalAbelianLGroupCat.{u} where
  functor := unitalDetropFunctor; inverse := unitalRumpFunctor
  unitIso := NatIso.ofComponents
    (fun X ↦ ⟨⟨(rumpDetropRingEquiv X).symm.toRingHom,
        rumpDetropRingEquiv_symm_of X (DetropGroup.ofNonzero X.isStrongUnit.ne_zero)⟩,
      ⟨(rumpDetropRingEquiv X).toRingHom,
        rumpDetropRingEquiv_of X (DetropGroup.ofNonzero X.isStrongUnit.ne_zero)⟩,
      IdempotentSemifieldWithUnitCat.ext (rumpDetropRingEquiv X).apply_symm_apply,
      IdempotentSemifieldWithUnitCat.ext (rumpDetropRingEquiv X).symm_apply_apply⟩)
    (fun f ↦ IdempotentSemifieldWithUnitCat.ext (rumpDetropRingEquiv_symm_naturality f.toRingHom))
  counitIso := NatIso.ofComponents
    (fun G ↦ ⟨UnitalAbelianLGroupCat.ofHom ⟨(detropRumpOrderAddIso G).toLatticeAddMonoidHom,
        detropRumpOrderAddIso_ofNonzero G.unit⟩,
      UnitalAbelianLGroupCat.ofHom ⟨(detropRumpOrderAddIso G).symm.toLatticeAddMonoidHom, rfl⟩,
      UnitalAbelianLGroupCat.ext (detropRumpOrderAddIso G).symm_apply_apply,
      UnitalAbelianLGroupCat.ext (detropRumpOrderAddIso G).apply_symm_apply⟩)
    (fun f ↦ UnitalAbelianLGroupCat.ext
      (detropRumpOrderAddIso_naturality f.hom.toLatticeAddMonoidHom))
  functor_unitIso_comp X := UnitalAbelianLGroupCat.ext fun x ↦ by
    have hmap : DetropGroup.map (rumpDetropRingEquiv X).symm.toRingHom (x : DetropGroup X) =
        DetropGroup.ofNonzero (RumpSemifield.of_ne_zero (x : DetropGroup X)) :=
      DetropGroup.ext ((DetropGroup.val_map _ _).trans (rumpDetropRingEquiv_symm_of X x))
    exact (congrArg (detropRumpOrderAddIso (DetropGroup X)) hmap).trans
      (detropRumpOrderAddIso_ofNonzero x)

/-- **Unital Tropicalization Categorical Equivalence**: `Tropical.IdempotentSemifieldWithUnitCat ≌
MVAlgebra.Cat`, obtained by composing Rump's detropicalization equivalence with Mundici's
unit-interval functor. -/
noncomputable def idemSemifieldWithUnitCatEquivMVAlgebraCat :
    IdempotentSemifieldWithUnitCat.{u} ≌ MVAlgebra.Cat.{u} :=
  unitalRumpEquivalence.trans MVAlgebra.mundiciEquivalence

end UnitalTropicalizationEquivalence

/-! ### Section 7: Concrete Witnesses on `ℤ`, `ℚ`, and `LexLatticeProd ℤ ℤ` -/

section ConcreteWitnesses

local instance instIsOrderedAddMonoidLexLatticeProd {G H : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H] :
    IsOrderedAddMonoid (LexLatticeProd G H) :=
  { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }

/-- In `WithZero (Multiplicative ℤ)` (`RumpSemifield ℤ`), `of 1` is a strong unit. -/
theorem isStrongUnit_of_one_int : IdempotentSemifield.IsStrongUnit (RumpSemifield.of (1 : ℤ)) :=
  (IdempotentSemifield.isStrongUnit_iff_detropGroup (RumpSemifield.of_ne_zero 1)).mpr
    ((detropRumpOrderAddIso_symm_apply (1 : ℤ)).subst
      (Order.isStrongOrderUnit_one_int.map_surjective
        (detropRumpOrderAddIso ℤ).symm.toLatticeAddMonoidHom
        (detropRumpOrderAddIso ℤ).symm.surjective))

/-- In `WithZero (Multiplicative ℤ)` (`RumpSemifield ℤ`), `1 = of 0` is not a strong unit. -/
theorem not_isStrongUnit_one_int : ¬ IdempotentSemifield.IsStrongUnit (1 : RumpSemifield ℤ) := by
  intro hu; rw [← RumpSemifield.of_zero] at hu
  have hu' := ((IdempotentSemifield.isStrongUnit_iff_detropGroup
    (RumpSemifield.of_ne_zero (0 : ℤ))).mp hu).map_surjective
    (detropRumpOrderAddIso ℤ).toLatticeAddMonoidHom (detropRumpOrderAddIso ℤ).surjective
  exact Order.not_isStrongOrderUnit_zero_int ((detropRumpOrderAddIso_ofNonzero (0 : ℤ)).subst hu')

/-- In `WithZero (Multiplicative ℚ)` (`RumpSemifield ℚ`), `of 1` is a strong unit. -/
theorem isStrongUnit_of_one_rat : IdempotentSemifield.IsStrongUnit (RumpSemifield.of (1 : ℚ)) := by
  refine ⟨by rw [← RumpSemifield.of_zero, RumpSemifield.of_le_of]; norm_num, fun x hx ↦ ?_⟩
  cases x using RumpSemifield.recZeroCoe with | zero => exact False.elim (hx rfl) | coe a =>
    obtain ⟨n, hn⟩ := exists_nat_ge (Multiplicative.toAdd a); refine ⟨n, ?_⟩
    change RumpSemifield.of (Multiplicative.toAdd a) ≤ (RumpSemifield.of (1 : ℚ)) ^ n
    rw [← RumpSemifield.of_nsmul, RumpSemifield.of_le_of, nsmul_eq_mul, mul_one]; exact hn

/-- In `WithZero (Multiplicative ℚ)` (`RumpSemifield ℚ`), `of (-1)` is not a strong unit. -/
theorem not_isStrongUnit_of_neg_one_rat :
    ¬ IdempotentSemifield.IsStrongUnit (RumpSemifield.of (-1 : ℚ)) := by
  rintro ⟨hle, _⟩; rw [← RumpSemifield.of_zero] at hle
  have h01 : (0 : ℚ) ≤ -1 := RumpSemifield.of_le_of.mp hle; norm_num at h01

/-- In `WithZero (Multiplicative (LexLatticeProd ℤ ℤ))` (`RumpSemifield (LexLatticeProd ℤ ℤ)`),
`of ⟨1, 0⟩` is a strong unit. -/
theorem isStrongUnit_of_one_zero_lexInt :
    IdempotentSemifield.IsStrongUnit (RumpSemifield.of (⟨1, 0⟩ : LexLatticeProd ℤ ℤ)) :=
  (IdempotentSemifield.isStrongUnit_iff_detropGroup
    (RumpSemifield.of_ne_zero (⟨1, 0⟩ : LexLatticeProd ℤ ℤ))).mpr
    ((detropRumpOrderAddIso_symm_apply (⟨1, 0⟩ : LexLatticeProd ℤ ℤ)).subst
      ((LexLatticeProd.isStrongOrderUnit_mk_of_pos Order.isStrongOrderUnit_one_int
        (by decide) (0 : ℤ)).map_surjective
        (detropRumpOrderAddIso (LexLatticeProd ℤ ℤ)).symm.toLatticeAddMonoidHom
        (detropRumpOrderAddIso (LexLatticeProd ℤ ℤ)).symm.surjective))

/-- In `WithZero (Multiplicative (LexLatticeProd ℤ ℤ))` (`RumpSemifield (LexLatticeProd ℤ ℤ)`),
`of ⟨0, 1⟩` satisfies `1 < of ⟨0, 1⟩` yet is NOT a strong unit. -/
theorem not_isStrongUnit_of_zero_one_lexInt :
    ¬ IdempotentSemifield.IsStrongUnit (RumpSemifield.of (⟨0, 1⟩ : LexLatticeProd ℤ ℤ)) := by
  intro hu
  have hu' := ((IdempotentSemifield.isStrongUnit_iff_detropGroup
    (RumpSemifield.of_ne_zero (⟨0, 1⟩ : LexLatticeProd ℤ ℤ))).mp hu).map_surjective
    (detropRumpOrderAddIso (LexLatticeProd ℤ ℤ)).toLatticeAddMonoidHom
    (detropRumpOrderAddIso (LexLatticeProd ℤ ℤ)).surjective
  have hu'' := (detropRumpOrderAddIso_ofNonzero (⟨0, 1⟩ : LexLatticeProd ℤ ℤ)).subst hu'
  rw [LexLatticeProd.isStrongOrderUnit_mk_iff] at hu''
  exact Order.not_isStrongOrderUnit_zero_int hu''

/-- Strict inequality `1 < RumpSemifield.of ⟨0, 1⟩` in `RumpSemifield (LexLatticeProd ℤ ℤ)`. -/
theorem one_lt_of_zero_one_lexInt :
    (1 : RumpSemifield (LexLatticeProd ℤ ℤ)) < RumpSemifield.of (⟨0, 1⟩ : LexLatticeProd ℤ ℤ) := by
  rw [← RumpSemifield.of_zero]; exact RumpSemifield.of_lt_of.mpr
    (LexLatticeProd.lt_iff.mpr (Or.inr ⟨rfl, by decide⟩) : (⟨0, 0⟩ : LexLatticeProd ℤ ℤ) < ⟨0, 1⟩)

end ConcreteWitnesses

end Tropical
