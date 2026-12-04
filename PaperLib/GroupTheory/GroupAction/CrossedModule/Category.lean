module

public import PaperLib.GroupTheory.GroupAction.CrossedModule.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Adjunction.Triple

/-!
# The Category of Crossed Modules, Adjoint Triples, and Image Factorizations

This module organizes crossed modules of groups and their equivariant boundary-commuting morphisms
into a bundled category `PaperLib.CategoryTheory.CrossedModuleCat`, establishes the pre-pointed
adjoint triple relating it to `GrpCat`, and constructs the canonical central extension--normal
subgroup image factorization:

- **Category of crossed modules** (`PaperLib.CategoryTheory.CrossedModuleCat`,
  `PaperLib.CategoryTheory.CrossedModuleCat.of`, `PaperLib.CategoryTheory.CrossedModuleCat.Hom`,
  `PaperLib.CategoryTheory.CrossedModuleCat.homMk`,
  `PaperLib.CategoryTheory.CrossedModuleCat.isoMk`, `PaperLib.CrossedModuleEquiv.toIso`,
  `PaperLib.CategoryTheory.CrossedModuleCat.isIso_iff_bijective`): bundled objects
  $(T, G, \cdot, \partial)$ over `GrpCat`, morphisms wrapping `PaperLib.CrossedModuleHom`, and the
  characterization of categorical isomorphisms as componentwise bijective morphisms.
- **Forgetful and embedding functors** (`PaperLib.CategoryTheory.CrossedModuleCat.dom`,
  `PaperLib.CategoryTheory.CrossedModuleCat.cod`, `PaperLib.CategoryTheory.CrossedModuleCat.ofGrp`,
  `PaperLib.CategoryTheory.CrossedModuleCat.toArrow`): domain $\mathcal{D}$ and codomain
  $\mathcal{C}$ functors into `GrpCat`, the full and faithful conjugation-identity functor
  $\mathcal{U} : \mathrm{GrpCat} \to \mathrm{CrossedModuleCat}$, and the faithful forgetful
  functor into `Arrow GrpCat`.
- **Adjoint triple and diagonal factorizations**
  (`PaperLib.CategoryTheory.CrossedModuleCat.codOfGrpAdj`,
  `PaperLib.CategoryTheory.CrossedModuleCat.ofGrpDomAdj`,
  `PaperLib.CategoryTheory.CrossedModuleCat.adjunctionTriple`,
  `PaperLib.CategoryTheory.CrossedModuleCat.factorization_eq_iff`): the string of adjunctions
  $\mathcal{C} \dashv \mathcal{U} \dashv \mathcal{D}$ with units
  $\gamma_X = (\partial_X, \mathrm{id}_G)$ and counits $\beta_X = (\mathrm{id}_T, \partial_X)$,
  together with the equivalence between factorizations $\beta_Y \circ \mathcal{U}(\lambda) \circ
  \gamma_X = f$ and diagonal group homomorphisms $\lambda : X.\mathrm{bot} \to Y.\mathrm{top}$.
- **Central extension--normal subgroup factorization and diagonal lifting**
  (`PaperLib.CategoryTheory.CrossedModuleCat.centralExtensions`,
  `PaperLib.CategoryTheory.CrossedModuleCat.normalSubgroups`,
  `PaperLib.CategoryTheory.CrossedModuleCat.centralExtPart`,
  `PaperLib.CategoryTheory.CrossedModuleCat.normalSubgroupPart`,
  `PaperLib.CategoryTheory.CrossedModuleCat.centralExtFrom`,
  `PaperLib.CategoryTheory.CrossedModuleCat.normalSubgroupTo`,
  `PaperLib.CategoryTheory.CrossedModuleCat.liftDiagonal`,
  `PaperLib.CategoryTheory.CrossedModuleCat.existsUnique_liftDiagonal`):
  isomorphism-closed object properties of surjective central extensions and normal subgroup
  inclusions, canonical factorization of any crossed module through $\mathrm{im}(\partial)$,
  unique diagonal lifting from central extensions to normal subgroups, and `[Nontrivial]`
  separation witnesses across all four regimes.

## Main definitions

- `PaperLib.CategoryTheory.CrossedModuleCat`, `PaperLib.CategoryTheory.CrossedModuleCat.of`,
  `PaperLib.CategoryTheory.CrossedModuleCat.Hom`,
  `PaperLib.CategoryTheory.CrossedModuleCat.instCategory`,
  `PaperLib.CategoryTheory.CrossedModuleCat.homMk`,
  `PaperLib.CategoryTheory.CrossedModuleCat.isoMk`, `PaperLib.CrossedModuleEquiv.toIso`,
  `PaperLib.CategoryTheory.Iso.toCrossedModuleEquiv`.
- `PaperLib.CategoryTheory.CrossedModuleCat.dom`, `PaperLib.CategoryTheory.CrossedModuleCat.cod`,
  `PaperLib.CategoryTheory.CrossedModuleCat.ofGrp`,
  `PaperLib.CategoryTheory.CrossedModuleCat.toArrow`,
  `PaperLib.CategoryTheory.CrossedModuleCat.toArrowCompLeftFuncIso`,
  `PaperLib.CategoryTheory.CrossedModuleCat.toArrowCompRightFuncIso`.
- `PaperLib.CategoryTheory.CrossedModuleCat.codOfGrpAdj`,
  `PaperLib.CategoryTheory.CrossedModuleCat.ofGrpDomAdj`,
  `PaperLib.CategoryTheory.CrossedModuleCat.adjunctionTriple`.
- `PaperLib.CategoryTheory.CrossedModuleCat.centralExtensions`,
  `PaperLib.CategoryTheory.CrossedModuleCat.normalSubgroups`,
  `PaperLib.CategoryTheory.CrossedModuleCat.centralExtPart`,
  `PaperLib.CategoryTheory.CrossedModuleCat.normalSubgroupPart`,
  `PaperLib.CategoryTheory.CrossedModuleCat.centralExtFrom`,
  `PaperLib.CategoryTheory.CrossedModuleCat.normalSubgroupTo`,
  `PaperLib.CategoryTheory.CrossedModuleCat.liftDiagonal`.

## Main results

- `PaperLib.CategoryTheory.CrossedModuleCat.isIso_iff_bijective`,
  `PaperLib.CategoryTheory.CrossedModuleCat.instFullOfGrp`,
  `PaperLib.CategoryTheory.CrossedModuleCat.instFaithfulOfGrp`,
  `PaperLib.CategoryTheory.CrossedModuleCat.instFaithfulToArrow`.
- `PaperLib.CategoryTheory.CrossedModuleCat.adjunctionTriple_rightToLeft_app`,
  `PaperLib.CategoryTheory.CrossedModuleCat.factorization_eq_iff`,
  `PaperLib.CategoryTheory.CrossedModuleCat.factorization_eq_iff_grp`.
- `PaperLib.CategoryTheory.CrossedModuleCat.centralExtensions_iff_surjective_and_ker_le_center`,
  `PaperLib.CategoryTheory.CrossedModuleCat.normalSubgroups_iff_ker_eq_bot`,
  `PaperLib.CategoryTheory.CrossedModuleCat.centralExtPart_mem_centralExtensions`,
  `PaperLib.CategoryTheory.CrossedModuleCat.normalSubgroupPart_mem_normalSubgroups`,
  `PaperLib.CategoryTheory.CrossedModuleCat.centralExtFrom_comp_normalSubgroupTo`,
  `PaperLib.CategoryTheory.CrossedModuleCat.existsUnique_liftDiagonal`.
- Nontrivial separation witnesses in `PaperLib.CategoryTheory.CrossedModuleCat`:
  `exists_nontrivial_centralExtensions_and_not_normalSubgroups`,
  `exists_nontrivial_normalSubgroups_and_not_centralExtensions`, and
  `exists_nontrivial_not_centralExtensions_and_not_normalSubgroups`.

## References

- J. H. C. Whitehead, *Combinatorial homotopy. II*, Bull. Amer. Math. Soc. 55 (1949), 453–496,
  DOI: `10.1090/s0002-9904-1949-09213-3`.
- R. Brown and C. B. Spencer, *$G$-groupoids, crossed modules and the fundamental groupoid of a
  topological group*, Indag. Math. 79 (1976), 296–302, DOI: `10.1016/1385-7258(76)90068-8`.
- T. Porter, *Extensions, crossed modules and internal categories in categories of groups with
  operations*, Proc. Edinburgh Math. Soc. 30 (1987), 373–381, DOI: `10.1017/s0013091500026766`.
- R. Brown, P. J. Higgins, and R. Sivera, *Nonabelian Algebraic Topology*, EMS Press (2011),
  DOI: `10.4171/083`.
-/

public section

namespace PaperLib

open scoped IsPrecrossedModule IsCrossedModule

universe u

namespace CategoryTheory

open _root_.CategoryTheory

/-! ### 1. The Category of Crossed Modules -/

/-- A bundled crossed module of groups as an object of the category `CrossedModuleCat`. -/
structure CrossedModuleCat : Type (u + 1) where
  /-- The top (acting-on) group. -/
  top : GrpCat.{u}
  /-- The base (acting) group. -/
  bot : GrpCat.{u}
  /-- Left action of `bot` on `top` by group automorphisms. -/
  [act : MulDistribMulAction bot top]
  /-- Boundary group homomorphism `top →* bot`. -/
  bdy : top →* bot
  /-- Proof that `bdy` is a crossed module under `act`. -/
  [isCrossed : IsCrossedModule bdy]

attribute [instance] CrossedModuleCat.act CrossedModuleCat.isCrossed

namespace CrossedModuleCat

/-- Construct an object of `CrossedModuleCat` from unbundled groups and a crossed module. -/
abbrev of {T G : Type u} [Group T] [Group G] [MulDistribMulAction G T]
    (bdy : T →* G) [IsCrossedModule bdy] : CrossedModuleCat.{u} :=
  ⟨GrpCat.of T, GrpCat.of G, bdy⟩

/-- Morphisms in `CrossedModuleCat` wrap `CrossedModuleHom`. -/
@[ext]
structure Hom (X Y : CrossedModuleCat.{u}) where
  /-- The underlying `CrossedModuleHom`. -/
  hom : CrossedModuleHom X.bdy Y.bdy

/-- Category instance on `CrossedModuleCat` with componentwise identity and composition. -/
instance instCategory : Category CrossedModuleCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨CrossedModuleHom.id X.bdy⟩
  comp f g := ⟨g.hom.comp f.hom⟩
  id_comp _ := Hom.ext (CrossedModuleHom.id_comp _)
  comp_id _ := Hom.ext (CrossedModuleHom.comp_id _)
  assoc _ _ _ := Hom.ext (CrossedModuleHom.comp_assoc _ _ _)

/-- Extensionality for morphisms in `CrossedModuleCat` via top and base homomorphisms. -/
@[ext]
lemma hom_ext {X Y : CrossedModuleCat.{u}} {f g : X ⟶ Y}
    (hTop : f.hom.homTop = g.hom.homTop) (hBot : f.hom.homBot = g.hom.homBot) : f = g :=
  Hom.ext (CrossedModuleHom.ext hTop hBot)

/-- Package a `CrossedModuleHom` as a morphism in `CrossedModuleCat`. -/
@[expose]
def ofHom {X Y : CrossedModuleCat.{u}} (f : CrossedModuleHom X.bdy Y.bdy) : X ⟶ Y :=
  ⟨f⟩

@[simp]
theorem hom_ofHom {X Y : CrossedModuleCat.{u}} (f : CrossedModuleHom X.bdy Y.bdy) :
    (ofHom f).hom = f := rfl

@[simp]
theorem ofHom_hom {X Y : CrossedModuleCat.{u}} (f : X ⟶ Y) :
    ofHom f.hom = f := rfl

@[simp]
theorem id_hom (X : CrossedModuleCat.{u}) :
    (𝟙 X : X ⟶ X).hom = CrossedModuleHom.id X.bdy := rfl

@[simp]
theorem comp_hom {X Y Z : CrossedModuleCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Construct a morphism in `CrossedModuleCat` from morphisms in `GrpCat` satisfying
boundary compatibility and action equivariance. -/
@[expose]
def homMk {X Y : CrossedModuleCat.{u}} (α : X.top ⟶ Y.top) (β : X.bot ⟶ Y.bot)
    (hcomm : ∀ t : X.top, Y.bdy (α t) = β (X.bdy t))
    (hsmul : ∀ (g : X.bot) (t : X.top), α (g • t) = β g • α t) : X ⟶ Y :=
  ⟨⟨α.hom, β.hom, hcomm, hsmul⟩⟩

@[simp]
theorem homMk_homTop {X Y : CrossedModuleCat.{u}} (α : X.top ⟶ Y.top) (β : X.bot ⟶ Y.bot)
    (hcomm : ∀ t : X.top, Y.bdy (α t) = β (X.bdy t))
    (hsmul : ∀ (g : X.bot) (t : X.top), α (g • t) = β g • α t) :
    (homMk α β hcomm hsmul).hom.homTop = α.hom := rfl

@[simp]
theorem homMk_homBot {X Y : CrossedModuleCat.{u}} (α : X.top ⟶ Y.top) (β : X.bot ⟶ Y.bot)
    (hcomm : ∀ t : X.top, Y.bdy (α t) = β (X.bdy t))
    (hsmul : ∀ (g : X.bot) (t : X.top), α (g • t) = β g • α t) :
    (homMk α β hcomm hsmul).hom.homBot = β.hom := rfl

end CrossedModuleCat

end CategoryTheory

namespace CrossedModuleEquiv

open _root_.CategoryTheory
open PaperLib.CategoryTheory

/-- Build an isomorphism in `CrossedModuleCat` from a `CrossedModuleEquiv`. -/
@[expose]
def toIso {X Y : CrossedModuleCat.{u}}
    (e : CrossedModuleEquiv X.bdy Y.bdy) : X ≅ Y where
  hom := ⟨e.toCrossedModuleHom⟩
  inv := ⟨e.symm.toCrossedModuleHom⟩
  hom_inv_id := by ext x <;> simp
  inv_hom_id := by ext x <;> simp

@[simp]
theorem toIso_hom {X Y : CrossedModuleCat.{u}}
    (e : CrossedModuleEquiv X.bdy Y.bdy) :
    e.toIso.hom = ⟨e.toCrossedModuleHom⟩ := rfl

@[simp]
theorem toIso_inv {X Y : CrossedModuleCat.{u}}
    (e : CrossedModuleEquiv X.bdy Y.bdy) :
    e.toIso.inv = ⟨e.symm.toCrossedModuleHom⟩ := rfl

end CrossedModuleEquiv

namespace CategoryTheory

open _root_.CategoryTheory

/-- Extract a `CrossedModuleEquiv` from an isomorphism in `CrossedModuleCat`. -/
@[expose]
def Iso.toCrossedModuleEquiv {X Y : CrossedModuleCat.{u}} (e : X ≅ Y) :
    CrossedModuleEquiv X.bdy Y.bdy where
  equivTop := MonoidHom.toMulEquiv e.hom.hom.homTop e.inv.hom.homTop
    (by ext t; exact DFunLike.congr_fun (congrArg (fun φ ↦ φ.hom.homTop) e.hom_inv_id) t)
    (by ext t; exact DFunLike.congr_fun (congrArg (fun φ ↦ φ.hom.homTop) e.inv_hom_id) t)
  equivBot := MonoidHom.toMulEquiv e.hom.hom.homBot e.inv.hom.homBot
    (by ext g; exact DFunLike.congr_fun (congrArg (fun φ ↦ φ.hom.homBot) e.hom_inv_id) g)
    (by ext g; exact DFunLike.congr_fun (congrArg (fun φ ↦ φ.hom.homBot) e.inv_hom_id) g)
  comm_bdy' := e.hom.hom.comm_bdy
  map_smul' := e.hom.hom.homTop_smul

@[simp]
theorem Iso.toCrossedModuleEquiv_equivTop_apply {X Y : CrossedModuleCat.{u}} (e : X ≅ Y)
    (t : X.top) : (Iso.toCrossedModuleEquiv e).equivTop t = e.hom.hom.homTop t := rfl

@[simp]
theorem Iso.toCrossedModuleEquiv_equivBot_apply {X Y : CrossedModuleCat.{u}} (e : X ≅ Y)
    (g : X.bot) : (Iso.toCrossedModuleEquiv e).equivBot g = e.hom.hom.homBot g := rfl

namespace CrossedModuleCat

/-- Construct an isomorphism in `CrossedModuleCat` from isomorphisms in `GrpCat`
intertwining the boundary homomorphisms and base actions. -/
@[expose]
def isoMk {X Y : CrossedModuleCat.{u}} (eTop : X.top ≅ Y.top) (eBot : X.bot ≅ Y.bot)
    (hcomm : ∀ t : X.top, Y.bdy (eTop.hom t) = eBot.hom (X.bdy t))
    (hsmul : ∀ (g : X.bot) (t : X.top), eTop.hom (g • t) = eBot.hom g • eTop.hom t) :
    X ≅ Y :=
  (CrossedModuleEquiv.mk eTop.groupIsoToMulEquiv eBot.groupIsoToMulEquiv hcomm hsmul).toIso

@[simp]
theorem isoMk_hom {X Y : CrossedModuleCat.{u}} (eTop : X.top ≅ Y.top) (eBot : X.bot ≅ Y.bot)
    (hcomm : ∀ t : X.top, Y.bdy (eTop.hom t) = eBot.hom (X.bdy t))
    (hsmul : ∀ (g : X.bot) (t : X.top), eTop.hom (g • t) = eBot.hom g • eTop.hom t) :
    (isoMk eTop eBot hcomm hsmul).hom = homMk eTop.hom eBot.hom hcomm hsmul := rfl

@[simp]
theorem isoMk_inv_homTop {X Y : CrossedModuleCat.{u}} (eTop : X.top ≅ Y.top) (eBot : X.bot ≅ Y.bot)
    (hcomm : ∀ t : X.top, Y.bdy (eTop.hom t) = eBot.hom (X.bdy t))
    (hsmul : ∀ (g : X.bot) (t : X.top), eTop.hom (g • t) = eBot.hom g • eTop.hom t) :
    (isoMk eTop eBot hcomm hsmul).inv.hom.homTop = eTop.inv.hom := rfl

@[simp]
theorem isoMk_inv_homBot {X Y : CrossedModuleCat.{u}} (eTop : X.top ≅ Y.top) (eBot : X.bot ≅ Y.bot)
    (hcomm : ∀ t : X.top, Y.bdy (eTop.hom t) = eBot.hom (X.bdy t))
    (hsmul : ∀ (g : X.bot) (t : X.top), eTop.hom (g • t) = eBot.hom g • eTop.hom t) :
    (isoMk eTop eBot hcomm hsmul).inv.hom.homBot = eBot.inv.hom := rfl

/-- A morphism in `CrossedModuleCat` is an isomorphism if and only if both its top and base
group homomorphisms are bijective. -/
theorem isIso_iff_bijective {X Y : CrossedModuleCat.{u}} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f.hom.homTop ∧ Function.Bijective f.hom.homBot := by
  constructor
  · intro _
    let e := Iso.toCrossedModuleEquiv (asIso f)
    exact ⟨e.equivTop.bijective, e.equivBot.bijective⟩
  · rintro ⟨hTop, hBot⟩
    exact (CrossedModuleEquiv.ofBijective f.hom hTop hBot).toIso.isIso_hom

/-! ### 2. Forgetful Functors and the Conjugation-Identity Embedding -/

/-- The domain functor $\mathcal{D} : \mathrm{CrossedModuleCat} \to \mathrm{GrpCat}$ sending
$(T, G, \cdot, \partial)$ to $T$. -/
@[expose]
def dom : CrossedModuleCat.{u} ⥤ GrpCat.{u} where
  obj X := X.top
  map f := GrpCat.ofHom f.hom.homTop
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
theorem dom_obj (X : CrossedModuleCat.{u}) : dom.obj X = X.top := rfl

@[simp]
theorem dom_map {X Y : CrossedModuleCat.{u}} (f : X ⟶ Y) :
    dom.map f = GrpCat.ofHom f.hom.homTop := rfl

/-- The codomain functor $\mathcal{C} : \mathrm{CrossedModuleCat} \to \mathrm{GrpCat}$ sending
$(T, G, \cdot, \partial)$ to $G$. -/
@[expose]
def cod : CrossedModuleCat.{u} ⥤ GrpCat.{u} where
  obj X := X.bot
  map f := GrpCat.ofHom f.hom.homBot
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
theorem cod_obj (X : CrossedModuleCat.{u}) : cod.obj X = X.bot := rfl

@[simp]
theorem cod_map {X Y : CrossedModuleCat.{u}} (f : X ⟶ Y) :
    cod.map f = GrpCat.ofHom f.hom.homBot := rfl

/-- The conjugation-identity functor $\mathcal{U} : \mathrm{GrpCat} \to \mathrm{CrossedModuleCat}$
sending $G$ to $(G, G, \mathrm{inn}_G, \mathrm{id}_G)$. -/
@[expose]
def ofGrp : GrpCat.{u} ⥤ CrossedModuleCat.{u} where
  obj G :=
    @CrossedModuleCat.mk G G (Group.conjMulDistribMulAction G) (MonoidHom.id G)
      (Group.isCrossedModule_id G)
  map {G H} f :=
    ⟨@CrossedModuleHom.mk G G H H _ _ (Group.conjMulDistribMulAction G) _ _
      (Group.conjMulDistribMulAction H) (MonoidHom.id G) (MonoidHom.id H) f.hom f.hom
      (fun _ ↦ rfl) (fun g x ↦ by
        change f (g * x * g⁻¹) = f g * f x * (f g)⁻¹
        rw [map_mul, map_mul, map_inv])⟩
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

@[simp]
theorem ofGrp_obj_top (G : GrpCat.{u}) : (ofGrp.obj G).top = G := rfl

@[simp]
theorem ofGrp_obj_bot (G : GrpCat.{u}) : (ofGrp.obj G).bot = G := rfl

@[simp]
theorem ofGrp_obj_bdy (G : GrpCat.{u}) : (ofGrp.obj G).bdy = MonoidHom.id G := rfl

@[simp]
theorem ofGrp_map_homTop {G H : GrpCat.{u}} (f : G ⟶ H) :
    (ofGrp.map f).hom.homTop = f.hom := rfl

@[simp]
theorem ofGrp_map_homBot {G H : GrpCat.{u}} (f : G ⟶ H) :
    (ofGrp.map f).hom.homBot = f.hom := rfl

/-- Action formula inside `ofGrp.obj G`: scalar multiplication is group conjugation. -/
theorem ofGrp_smul_eq {G : GrpCat.{u}} (g x : G) :
    @HSMul.hSMul (ofGrp.obj G).bot (ofGrp.obj G).top (ofGrp.obj G).top
      (@instHSMul (ofGrp.obj G).bot (ofGrp.obj G).top (ofGrp.obj G).act.toSMul) g x =
      g * x * g⁻¹ :=
  Group.conjSMul_def g x

/-- `ofGrp` is fully faithful. -/
@[expose]
def ofGrpFullyFaithful : (ofGrp.{u}).FullyFaithful where
  preimage {G H} φ := GrpCat.ofHom φ.hom.homTop
  map_preimage {G H} φ := by
    ext t
    · rfl
    · exact φ.hom.comm_bdy t
  preimage_map _ := rfl

/-- Fullness of `ofGrp : GrpCat.{u} ⥤ CrossedModuleCat.{u}`. -/
instance instFullOfGrp : (ofGrp.{u}).Full := ofGrpFullyFaithful.full

/-- Faithfulness of `ofGrp : GrpCat.{u} ⥤ CrossedModuleCat.{u}`. -/
instance instFaithfulOfGrp : (ofGrp.{u}).Faithful := ofGrpFullyFaithful.faithful

/-- The faithful forgetful functor from `CrossedModuleCat` to `Arrow GrpCat`,
forgetting the base group action. -/
@[expose]
def toArrow : CrossedModuleCat.{u} ⥤ Arrow GrpCat.{u} where
  obj X := Arrow.mk (GrpCat.ofHom X.bdy)
  map f := Arrow.homMk (GrpCat.ofHom f.hom.homTop) (GrpCat.ofHom f.hom.homBot)
    (by ext t; exact f.hom.comm_bdy t)
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

@[simp]
theorem toArrow_obj (X : CrossedModuleCat.{u}) :
    toArrow.obj X = Arrow.mk (GrpCat.ofHom X.bdy) := rfl

@[simp]
theorem toArrow_map_left {X Y : CrossedModuleCat.{u}} (f : X ⟶ Y) :
    (toArrow.map f).left = GrpCat.ofHom f.hom.homTop := rfl

@[simp]
theorem toArrow_map_right {X Y : CrossedModuleCat.{u}} (f : X ⟶ Y) :
    (toArrow.map f).right = GrpCat.ofHom f.hom.homBot := rfl

/-- Faithfulness of `toArrow : CrossedModuleCat.{u} ⥤ Arrow GrpCat.{u}`. -/
instance instFaithfulToArrow : (toArrow.{u}).Faithful where
  map_injective {X Y f g} h := by
    ext t
    · exact congrArg (fun (sq : toArrow.obj X ⟶ toArrow.obj Y) ↦ sq.left t) h
    · exact congrArg (fun (sq : toArrow.obj X ⟶ toArrow.obj Y) ↦ sq.right t) h

/-- Natural identification `toArrow ⋙ Arrow.leftFunc ≅ dom`. -/
@[expose]
def toArrowCompLeftFuncIso : toArrow.{u} ⋙ Arrow.leftFunc ≅ dom.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- Natural identification `toArrow ⋙ Arrow.rightFunc ≅ cod`. -/
@[expose]
def toArrowCompRightFuncIso : toArrow.{u} ⋙ Arrow.rightFunc ≅ cod.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- Forgetting `ofGrp.obj G` to `Arrow GrpCat` produces the identity arrow `Arrow.mk (𝟙 G)`. -/
theorem toArrow_obj_ofGrp (G : GrpCat.{u}) :
    toArrow.obj (ofGrp.obj G) = Arrow.mk (𝟙 G) := rfl

@[simp]
theorem toArrow_map_ofGrp {G H : GrpCat.{u}} (f : G ⟶ H) :
    toArrow.map (ofGrp.map f) = Arrow.homMk f f := by
  ext <;> rfl

/-! ### 3. The Pre-Pointed Adjoint Triple `cod ⊣ ofGrp ⊣ dom` -/

/-- The left adjunction `cod ⊣ ofGrp` with unit
$\gamma_X = (\partial_X, \mathrm{id}_{X.\mathrm{bot}})$ witnessed by precrossed boundary
equivariance. -/
@[expose]
def codOfGrpAdj : cod.{u} ⊣ ofGrp.{u} where
  unit :=
    { app := fun X ↦
        ⟨{ homTop := X.bdy
           homBot := MonoidHom.id X.bot
           comm_bdy' := fun _ ↦ rfl
           map_smul' := fun g t ↦ IsPrecrossedModule.bdy_smul g t }⟩
      naturality := fun {X Y} f ↦ by
        ext t
        · exact f.hom.comm_bdy t
        · rfl }
  counit :=
    { app := fun G ↦ 𝟙 G
      naturality := fun {G H} f ↦ by ext; rfl }
  left_triangle_components _ := by ext; rfl
  right_triangle_components _ := by ext <;> rfl

@[simp]
theorem codOfGrpAdj_unit_app_homTop (X : CrossedModuleCat.{u}) :
    (codOfGrpAdj.unit.app X).hom.homTop = X.bdy := rfl

@[simp]
theorem codOfGrpAdj_unit_app_homBot (X : CrossedModuleCat.{u}) :
    (codOfGrpAdj.unit.app X).hom.homBot = MonoidHom.id X.bot := rfl

@[simp]
theorem codOfGrpAdj_counit_app (G : GrpCat.{u}) :
    codOfGrpAdj.counit.app G = 𝟙 G := rfl

/-- The right adjunction `ofGrp ⊣ dom` with counit
$\beta_X = (\mathrm{id}_{X.\mathrm{top}}, \partial_X)$ witnessed by Whitehead's Peiffer identity. -/
@[expose]
def ofGrpDomAdj : ofGrp.{u} ⊣ dom.{u} where
  unit :=
    { app := fun G ↦ 𝟙 G
      naturality := fun {G H} f ↦ by ext; rfl }
  counit :=
    { app := fun X ↦
        ⟨{ homTop := MonoidHom.id X.top
           homBot := X.bdy
           comm_bdy' := fun _ ↦ rfl
           map_smul' := fun t s ↦ (IsCrossedModule.peiffer (bdy := X.bdy) t s).symm }⟩
      naturality := fun {X Y} f ↦ by
        ext t
        · rfl
        · exact f.hom.comm_bdy t }
  left_triangle_components _ := by ext <;> rfl
  right_triangle_components _ := by ext; rfl

@[simp]
theorem ofGrpDomAdj_unit_app (G : GrpCat.{u}) :
    ofGrpDomAdj.unit.app G = 𝟙 G := rfl

@[simp]
theorem ofGrpDomAdj_counit_app_homTop (X : CrossedModuleCat.{u}) :
    (ofGrpDomAdj.counit.app X).hom.homTop = MonoidHom.id X.top := rfl

@[simp]
theorem ofGrpDomAdj_counit_app_homBot (X : CrossedModuleCat.{u}) :
    (ofGrpDomAdj.counit.app X).hom.homBot = X.bdy := rfl

/-- The pre-pointed adjoint triple `cod ⊣ ofGrp ⊣ dom` on `CrossedModuleCat`. -/
@[expose]
def adjunctionTriple : Adjunction.Triple cod.{u} ofGrp.{u} dom.{u} where
  adj₁ := codOfGrpAdj.{u}
  adj₂ := ofGrpDomAdj.{u}

@[simp]
theorem adjunctionTriple_rightToLeft_app (X : CrossedModuleCat.{u}) :
    adjunctionTriple.rightToLeft.app X = GrpCat.ofHom X.bdy := by
  apply ofGrp.map_injective
  rw [Adjunction.Triple.map_rightToLeft_app]
  ext <;> rfl

/-- Diagonal factorization of a morphism `f : X ⟶ Y` through `ofGrp.map l` matches the pair of
diagonal triangles in `GrpCat`. -/
theorem factorization_eq_iff {X Y : CrossedModuleCat.{u}} (f : X ⟶ Y) (l : X.bot ⟶ Y.top) :
    codOfGrpAdj.unit.app X ≫ ofGrp.map l ≫ ofGrpDomAdj.counit.app Y = f ↔
      l.hom.comp X.bdy = f.hom.homTop ∧ Y.bdy.comp l.hom = f.hom.homBot := by
  constructor
  · intro h
    constructor
    · ext t; exact congrArg (fun φ ↦ φ.hom.homTop t) h
    · ext g; exact congrArg (fun φ ↦ φ.hom.homBot g) h
  · rintro ⟨h1, h2⟩
    ext t
    · exact DFunLike.congr_fun h1 t
    · exact DFunLike.congr_fun h2 t

/-- Categorical `GrpCat` formulation of `factorization_eq_iff`. -/
theorem factorization_eq_iff_grp {X Y : CrossedModuleCat.{u}} (f : X ⟶ Y) (l : X.bot ⟶ Y.top) :
    codOfGrpAdj.unit.app X ≫ ofGrp.map l ≫ ofGrpDomAdj.counit.app Y = f ↔
      GrpCat.ofHom X.bdy ≫ l = dom.map f ∧ l ≫ GrpCat.ofHom Y.bdy = cod.map f := by
  rw [factorization_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨GrpCat.hom_ext h1, GrpCat.hom_ext h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨congrArg GrpCat.Hom.hom h1, congrArg GrpCat.Hom.hom h2⟩

/-! ### 4. Central Extensions, Normal Subgroups, and Image Factorization -/

/-- The object property of central extensions (crossed modules with surjective boundary). -/
@[expose]
def centralExtensions : ObjectProperty CrossedModuleCat.{u} :=
  fun X ↦ Function.Surjective X.bdy

@[simp]
theorem centralExtensions_iff (X : CrossedModuleCat.{u}) :
    centralExtensions X ↔ Function.Surjective X.bdy := Iff.rfl

/-- Being in `centralExtensions` is equivalent to having a surjective boundary homomorphism with
central kernel. -/
theorem centralExtensions_iff_surjective_and_ker_le_center (X : CrossedModuleCat.{u}) :
    centralExtensions X ↔ Function.Surjective X.bdy ∧ X.bdy.ker ≤ Subgroup.center X.top :=
  ⟨fun h ↦ ⟨h, IsCrossedModule.ker_le_center⟩, fun ⟨h, _⟩ ↦ h⟩

/-- Every object in `centralExtensions` has trivial (`Subsingleton`) fundamental group $\pi_1$. -/
theorem subsingleton_piOne_of_centralExtensions {X : CrossedModuleCat.{u}}
    (hX : centralExtensions X) : Subsingleton (IsPrecrossedModule.PiOne X.bdy) :=
  IsPrecrossedModule.subsingleton_piOne_of_surjective hX

/-- The object property of normal subgroup inclusions (crossed modules with injective boundary). -/
@[expose]
def normalSubgroups : ObjectProperty CrossedModuleCat.{u} :=
  fun X ↦ Function.Injective X.bdy

@[simp]
theorem normalSubgroups_iff (X : CrossedModuleCat.{u}) :
    normalSubgroups X ↔ Function.Injective X.bdy := Iff.rfl

/-- An object lies in `normalSubgroups` if and only if its boundary kernel is trivial. -/
theorem normalSubgroups_iff_ker_eq_bot (X : CrossedModuleCat.{u}) :
    normalSubgroups X ↔ X.bdy.ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff X.bdy).symm

/-- `centralExtensions` is closed under categorical isomorphisms in `CrossedModuleCat`. -/
instance instIsClosedUnderIsomorphismsCentralExtensions :
    centralExtensions.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    rw [centralExtensions_iff] at hX ⊢
    obtain ⟨_, hBot⟩ := (isIso_iff_bijective e.hom).mp e.isIso_hom
    intro y
    obtain ⟨g, rfl⟩ := hBot.surjective y
    obtain ⟨t, rfl⟩ := hX g
    exact ⟨e.hom.hom.homTop t, e.hom.hom.comm_bdy t⟩

/-- `normalSubgroups` is closed under categorical isomorphisms in `CrossedModuleCat`. -/
instance instIsClosedUnderIsomorphismsNormalSubgroups :
    normalSubgroups.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    rw [normalSubgroups_iff] at hX ⊢
    obtain ⟨hTop, hBot⟩ := (isIso_iff_bijective e.hom).mp e.isIso_hom
    intro y₁ y₂ hy
    obtain ⟨t₁, rfl⟩ := hTop.surjective y₁
    obtain ⟨t₂, rfl⟩ := hTop.surjective y₂
    rw [e.hom.hom.comm_bdy, e.hom.hom.comm_bdy] at hy
    rw [hX (hBot.injective hy)]

/-- The surjective central-extension factor $(X.\mathrm{top}, \mathrm{im}(\partial), \ast,
e_\partial)$ of a crossed module `X`. -/
@[expose]
def centralExtPart (X : CrossedModuleCat.{u}) : CrossedModuleCat.{u} :=
  @CrossedModuleCat.mk X.top (GrpCat.of X.bdy.range)
    (MulDistribMulAction.compHom X.top X.bdy.range.subtype)
    X.bdy.rangeRestrict
    { bdy_smul := fun a s ↦ Subtype.ext <| by
        change X.bdy ((a : X.bot) • s) = (a : X.bot) * X.bdy s * (a : X.bot)⁻¹
        exact IsPrecrossedModule.bdy_smul (a : X.bot) s
      peiffer := fun t s ↦ by
        change (X.bdy t) • s = t * s * t⁻¹
        exact IsCrossedModule.peiffer (bdy := X.bdy) t s }

@[simp]
theorem centralExtPart_top (X : CrossedModuleCat.{u}) :
    X.centralExtPart.top = X.top := rfl

@[simp]
theorem centralExtPart_bot (X : CrossedModuleCat.{u}) :
    X.centralExtPart.bot = GrpCat.of X.bdy.range := rfl

@[simp]
theorem centralExtPart_bdy (X : CrossedModuleCat.{u}) :
    X.centralExtPart.bdy = X.bdy.rangeRestrict := rfl

/-- Membership of `X.centralExtPart` in `centralExtensions`. -/
theorem centralExtPart_mem_centralExtensions (X : CrossedModuleCat.{u}) :
    centralExtensions X.centralExtPart :=
  X.bdy.rangeRestrict_surjective

/-- The boundary kernel of `X.centralExtPart` coincides with `X.bdy.ker`. -/
theorem centralExtPart_ker_eq (X : CrossedModuleCat.{u}) :
    X.centralExtPart.bdy.ker = X.bdy.ker :=
  MonoidHom.ker_rangeRestrict X.bdy

/-- The boundary kernel of `X.centralExtPart` is central in `X.top`. -/
theorem centralExtPart_ker_le_center (X : CrossedModuleCat.{u}) :
    X.centralExtPart.bdy.ker ≤ Subgroup.center X.top :=
  IsCrossedModule.ker_le_center

/-- Compatibility of the action on `X.centralExtPart` with
`PaperLib.MonoidHom.centralExtMulDistribMulAction`. -/
theorem centralExtPart_smul_eq_centralExt (X : CrossedModuleCat.{u})
    (a : X.bdy.range) (t : X.top) :
    @HSMul.hSMul X.centralExtPart.bot X.centralExtPart.top X.centralExtPart.top
      (@instHSMul X.centralExtPart.bot X.centralExtPart.top X.centralExtPart.act.toSMul) a t =
      @HSMul.hSMul X.bdy.range X.top X.top
        (@instHSMul X.bdy.range X.top
          (MonoidHom.centralExtMulDistribMulAction X.bdy.rangeRestrict
            X.centralExtPart_mem_centralExtensions X.centralExtPart_ker_le_center).toSMul)
        a t := by
  obtain ⟨s, hs⟩ := X.bdy.rangeRestrict_surjective a
  have h1 : @HSMul.hSMul X.centralExtPart.bot X.centralExtPart.top X.centralExtPart.top
      (@instHSMul X.centralExtPart.bot X.centralExtPart.top X.centralExtPart.act.toSMul) a t =
      (a : X.bot) • t := rfl
  have hs' : (a : X.bot) = X.bdy s := congrArg Subtype.val hs.symm
  rw [h1, hs']
  exact (IsCrossedModule.peiffer (bdy := X.bdy) s t).trans
    (MonoidHom.centralExtSMul_eq_conj_of_eq X.bdy.rangeRestrict
      X.centralExtPart_mem_centralExtensions X.centralExtPart_ker_le_center hs t).symm

/-- The injective normal-subgroup factor $(\mathrm{im}(\partial), X.\mathrm{bot}, \mathrm{conj},
m_\partial)$ of a crossed module `X`. -/
@[expose]
def normalSubgroupPart (X : CrossedModuleCat.{u}) : CrossedModuleCat.{u} :=
  @CrossedModuleCat.mk (GrpCat.of X.bdy.range) X.bot
    (Subgroup.conjugationAction (G := X.bot) (N := X.bdy.range))
    X.bdy.range.subtype
    (Subgroup.Normal.isCrossedModule_subtype X.bot X.bdy.range)

@[simp]
theorem normalSubgroupPart_top (X : CrossedModuleCat.{u}) :
    X.normalSubgroupPart.top = GrpCat.of X.bdy.range := rfl

@[simp]
theorem normalSubgroupPart_bot (X : CrossedModuleCat.{u}) :
    X.normalSubgroupPart.bot = X.bot := rfl

@[simp]
theorem normalSubgroupPart_bdy (X : CrossedModuleCat.{u}) :
    X.normalSubgroupPart.bdy = X.bdy.range.subtype := rfl

/-- Membership of `X.normalSubgroupPart` in `normalSubgroups`. -/
theorem normalSubgroupPart_mem_normalSubgroups (X : CrossedModuleCat.{u}) :
    normalSubgroups X.normalSubgroupPart :=
  X.bdy.range.subtype_injective

/-- Canonical morphism $(\mathrm{id}_T, m_\partial) :
$X.\mathrm{centralExtPart} \longrightarrow X$. -/
@[expose]
def centralExtFrom (X : CrossedModuleCat.{u}) : X.centralExtPart ⟶ X :=
  ⟨{ homTop := MonoidHom.id X.top
     homBot := X.bdy.range.subtype
     comm_bdy' := fun _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl }⟩

@[simp]
theorem centralExtFrom_homTop (X : CrossedModuleCat.{u}) :
    X.centralExtFrom.hom.homTop = MonoidHom.id X.top := rfl

@[simp]
theorem centralExtFrom_homBot (X : CrossedModuleCat.{u}) :
    X.centralExtFrom.hom.homBot = X.bdy.range.subtype := rfl

/-- Canonical morphism $(e_\partial, \mathrm{id}_G) :
$X \longrightarrow X.\mathrm{normalSubgroupPart}$. -/
@[expose]
def normalSubgroupTo (X : CrossedModuleCat.{u}) : X ⟶ X.normalSubgroupPart :=
  ⟨{ homTop := X.bdy.rangeRestrict
     homBot := MonoidHom.id X.bot
     comm_bdy' := fun _ ↦ rfl
     map_smul' := fun g t ↦ Subtype.ext <|
       (IsPrecrossedModule.bdy_smul g t).trans
         (@Subgroup.coe_conjugationAction_smul X.bot _ X.bdy.range _ g
           (X.bdy.rangeRestrict t)).symm }⟩

@[simp]
theorem normalSubgroupTo_homTop (X : CrossedModuleCat.{u}) :
    X.normalSubgroupTo.hom.homTop = X.bdy.rangeRestrict := rfl

@[simp]
theorem normalSubgroupTo_homBot (X : CrossedModuleCat.{u}) :
    X.normalSubgroupTo.hom.homBot = MonoidHom.id X.bot := rfl

/-- The canonical `ExCExNSub` factorization: composing `X.centralExtFrom ≫ X.normalSubgroupTo`
factors through `ofGrp.map (GrpCat.ofHom (MonoidHom.id X.bdy.range))` via the unit and counit
of the adjoint triple. -/
theorem centralExtFrom_comp_normalSubgroupTo (X : CrossedModuleCat.{u}) :
    codOfGrpAdj.unit.app X.centralExtPart ≫
        ofGrp.map (GrpCat.ofHom (MonoidHom.id X.bdy.range)) ≫
        ofGrpDomAdj.counit.app X.normalSubgroupPart =
      X.centralExtFrom ≫ X.normalSubgroupTo := by
  ext <;> rfl

/-- Unique diagonal group homomorphism $\lambda : T.\mathrm{bot} \to F.\mathrm{top}$ induced by a
morphism $h : T \to F$ from a central extension $T$ to a normal subgroup inclusion $F$. -/
noncomputable def liftDiagonal {T F : CrossedModuleCat.{u}} (h : T ⟶ F)
    (hT : centralExtensions T) (hF : normalSubgroups F) : T.bot ⟶ F.top :=
  GrpCat.ofHom (T.bdy.liftOfSurjective hT ⟨h.hom.homTop, fun t ht ↦ by
    rw [MonoidHom.mem_ker] at ht ⊢
    apply hF
    rw [h.hom.comm_bdy, ht, map_one, map_one]⟩)

@[simp]
theorem liftDiagonal_comp_bdy {T F : CrossedModuleCat.{u}} (h : T ⟶ F)
    (hT : centralExtensions T) (hF : normalSubgroups F) :
    (liftDiagonal h hT hF).hom.comp T.bdy = h.hom.homTop :=
  T.bdy.liftOfRightInverse_comp (Function.surjInv hT) (Function.rightInverse_surjInv hT) _

@[simp]
theorem bdy_comp_liftDiagonal {T F : CrossedModuleCat.{u}} (h : T ⟶ F)
    (hT : centralExtensions T) (hF : normalSubgroups F) :
    F.bdy.comp (liftDiagonal h hT hF).hom = h.hom.homBot := by
  ext g
  obtain ⟨t, rfl⟩ := hT g
  have htop : (liftDiagonal h hT hF).hom (T.bdy t) = h.hom.homTop t :=
    DFunLike.congr_fun (liftDiagonal_comp_bdy h hT hF) t
  simp only [MonoidHom.comp_apply, htop, h.hom.comm_bdy]

/-- The diagonal homomorphism `liftDiagonal h hT hF` factors `h` through `ofGrp`. -/
theorem factorization_liftDiagonal {T F : CrossedModuleCat.{u}} (h : T ⟶ F)
    (hT : centralExtensions T) (hF : normalSubgroups F) :
    codOfGrpAdj.unit.app T ≫ ofGrp.map (liftDiagonal h hT hF) ≫ ofGrpDomAdj.counit.app F = h :=
  (factorization_eq_iff h (liftDiagonal h hT hF)).mpr
    ⟨liftDiagonal_comp_bdy h hT hF, bdy_comp_liftDiagonal h hT hF⟩

/-- Uniqueness of `liftDiagonal` from the upper triangle $\lambda \circ \partial_T =
h_{\mathrm{top}}$. -/
theorem eq_liftDiagonal_of_comp_bdy {T F : CrossedModuleCat.{u}} (h : T ⟶ F)
    (hT : centralExtensions T) (hF : normalSubgroups F) (l : T.bot ⟶ F.top)
    (hl : l.hom.comp T.bdy = h.hom.homTop) : l = liftDiagonal h hT hF := by
  ext g
  obtain ⟨t, rfl⟩ := hT g
  have h1 := DFunLike.congr_fun hl t
  have h2 := DFunLike.congr_fun (liftDiagonal_comp_bdy h hT hF) t
  exact h1.trans h2.symm

/-- Uniqueness of `liftDiagonal` from the lower triangle $\partial_F \circ \lambda =
h_{\mathrm{bot}}$. -/
theorem eq_liftDiagonal_of_bdy_comp {T F : CrossedModuleCat.{u}} (h : T ⟶ F)
    (hT : centralExtensions T) (hF : normalSubgroups F) (l : T.bot ⟶ F.top)
    (hl : F.bdy.comp l.hom = h.hom.homBot) : l = liftDiagonal h hT hF := by
  ext g
  apply hF
  have h1 := DFunLike.congr_fun hl g
  have h2 := DFunLike.congr_fun (bdy_comp_liftDiagonal h hT hF) g
  exact h1.trans h2.symm

/-- Unique existence of the diagonal group homomorphism factoring any morphism $h : T \to F$
from `T ∈ centralExtensions` to `F ∈ normalSubgroups`. -/
theorem existsUnique_liftDiagonal {T F : CrossedModuleCat.{u}} (h : T ⟶ F)
    (hT : centralExtensions T) (hF : normalSubgroups F) :
    ∃! l : T.bot ⟶ F.top,
      codOfGrpAdj.unit.app T ≫ ofGrp.map l ≫ ofGrpDomAdj.counit.app F = h := by
  refine ⟨liftDiagonal h hT hF, factorization_liftDiagonal h hT hF, fun l hl ↦ ?_⟩
  dsimp only at hl
  rw [factorization_eq_iff] at hl
  exact eq_liftDiagonal_of_comp_bdy h hT hF l hl.1

/-! ### 5. Nontrivial Separation Witnesses -/

section Witnesses

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-- A `Nontrivial` crossed module in both `centralExtensions` and `normalSubgroups`:
`ofGrp.obj (GrpCat.of (Equiv.Perm (Fin 3)))`. -/
def centralAndNormalWitness : CrossedModuleCat.{0} :=
  ofGrp.obj (GrpCat.of (Equiv.Perm (Fin 3)))

/-- The top group of `centralAndNormalWitness` is `Nontrivial`. -/
theorem nontrivial_top_centralAndNormalWitness : Nontrivial centralAndNormalWitness.top :=
  ⟨⟨(1 : Equiv.Perm (Fin 3)), Equiv.swap 0 1,
    fun h ↦ absurd (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h) (by decide)⟩⟩

/-- The base group of `centralAndNormalWitness` is `Nontrivial`. -/
theorem nontrivial_bot_centralAndNormalWitness : Nontrivial centralAndNormalWitness.bot :=
  ⟨⟨(1 : Equiv.Perm (Fin 3)), Equiv.swap 0 1,
    fun h ↦ absurd (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h) (by decide)⟩⟩

/-- `centralAndNormalWitness` belongs to `centralExtensions`. -/
theorem centralAndNormalWitness_mem_centralExtensions :
    centralExtensions centralAndNormalWitness :=
  Function.surjective_id

/-- `centralAndNormalWitness` belongs to `normalSubgroups`. -/
theorem centralAndNormalWitness_mem_normalSubgroups :
    normalSubgroups centralAndNormalWitness :=
  Function.injective_id

/-- A `Nontrivial` crossed module in `centralExtensions` that is not in `normalSubgroups`:
the first projection $\mathbb{Z} \times \mathbb{Z} \to \mathbb{Z}$ with trivial action. -/
def centralNotNormalWitness : CrossedModuleCat.{0} :=
  @CrossedModuleCat.mk (GrpCat.of (Multiplicative ℤ × Multiplicative ℤ))
    (GrpCat.of (Multiplicative ℤ))
    (TauCeti.trivialMulDistribMulAction (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ))
    (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
    { bdy_smul := fun g t ↦ by
        dsimp
        rw [mul_comm g t.1, mul_inv_cancel_right]
      peiffer := fun t s ↦ by
        dsimp
        rw [mul_comm t s, mul_inv_cancel_right] }

/-- The top group of `centralNotNormalWitness` is `Nontrivial`. -/
theorem nontrivial_top_centralNotNormalWitness : Nontrivial centralNotNormalWitness.top :=
  inferInstanceAs (Nontrivial (Multiplicative ℤ × Multiplicative ℤ))

/-- The base group of `centralNotNormalWitness` is `Nontrivial`. -/
theorem nontrivial_bot_centralNotNormalWitness : Nontrivial centralNotNormalWitness.bot :=
  inferInstanceAs (Nontrivial (Multiplicative ℤ))

/-- `centralNotNormalWitness` belongs to `centralExtensions`. -/
theorem centralNotNormalWitness_mem_centralExtensions :
    centralExtensions centralNotNormalWitness :=
  fun z ↦ ⟨(z, 1), rfl⟩

/-- `centralNotNormalWitness` does not belong to `normalSubgroups`. -/
theorem centralNotNormalWitness_not_mem_normalSubgroups :
    ¬ normalSubgroups centralNotNormalWitness := fun hinj ↦ by
  have h := hinj (a₁ := (1, Multiplicative.ofAdd (1 : ℤ))) (a₂ := (1, 1)) rfl
  have h2 := congrArg (fun p ↦ Multiplicative.toAdd p.2) h
  simp at h2

/-- Existence of a `Nontrivial` crossed module in `centralExtensions` outside `normalSubgroups`. -/
theorem exists_nontrivial_centralExtensions_and_not_normalSubgroups :
    ∃ X : CrossedModuleCat.{0},
      Nontrivial X.top ∧ Nontrivial X.bot ∧ centralExtensions X ∧ ¬ normalSubgroups X :=
  ⟨centralNotNormalWitness, nontrivial_top_centralNotNormalWitness,
    nontrivial_bot_centralNotNormalWitness, centralNotNormalWitness_mem_centralExtensions,
    centralNotNormalWitness_not_mem_normalSubgroups⟩

/-- A `Nontrivial` crossed module in `normalSubgroups` that is not in `centralExtensions`:
the first inclusion $\mathbb{Z} \to \mathbb{Z} \times \mathbb{Z}$ with trivial action. -/
def normalNotCentralWitness : CrossedModuleCat.{0} :=
  @CrossedModuleCat.mk (GrpCat.of (Multiplicative ℤ))
    (GrpCat.of (Multiplicative ℤ × Multiplicative ℤ))
    (TauCeti.trivialMulDistribMulAction (Multiplicative ℤ × Multiplicative ℤ) (Multiplicative ℤ))
    (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ))
    { bdy_smul := fun g t ↦ by
        dsimp
        rw [mul_comm g (t, 1), mul_inv_cancel_right]
      peiffer := fun t s ↦ by
        dsimp
        rw [mul_comm t s, mul_inv_cancel_right] }

/-- The top group of `normalNotCentralWitness` is `Nontrivial`. -/
theorem nontrivial_top_normalNotCentralWitness : Nontrivial normalNotCentralWitness.top :=
  inferInstanceAs (Nontrivial (Multiplicative ℤ))

/-- The base group of `normalNotCentralWitness` is `Nontrivial`. -/
theorem nontrivial_bot_normalNotCentralWitness : Nontrivial normalNotCentralWitness.bot :=
  inferInstanceAs (Nontrivial (Multiplicative ℤ × Multiplicative ℤ))

/-- `normalNotCentralWitness` belongs to `normalSubgroups`. -/
theorem normalNotCentralWitness_mem_normalSubgroups :
    normalSubgroups normalNotCentralWitness :=
  fun _ _ h ↦ congrArg _root_.Prod.fst h

/-- `normalNotCentralWitness` does not belong to `centralExtensions`. -/
theorem normalNotCentralWitness_not_mem_centralExtensions :
    ¬ centralExtensions normalNotCentralWitness := fun hsurj ↦ by
  obtain ⟨_, ht⟩ := hsurj (1, Multiplicative.ofAdd (1 : ℤ))
  have h2 : (1 : Multiplicative ℤ) = Multiplicative.ofAdd (1 : ℤ) :=
    congrArg (fun p : Multiplicative ℤ × Multiplicative ℤ ↦ p.2) ht
  have h3 : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h2
  omega

/-- Existence of a `Nontrivial` crossed module in `normalSubgroups` outside `centralExtensions`. -/
theorem exists_nontrivial_normalSubgroups_and_not_centralExtensions :
    ∃ X : CrossedModuleCat.{0},
      Nontrivial X.top ∧ Nontrivial X.bot ∧ normalSubgroups X ∧ ¬ centralExtensions X :=
  ⟨normalNotCentralWitness, nontrivial_top_normalNotCentralWitness,
    nontrivial_bot_normalNotCentralWitness, normalNotCentralWitness_mem_normalSubgroups,
    normalNotCentralWitness_not_mem_centralExtensions⟩

/-- A `Nontrivial` crossed module outside both `centralExtensions` and `normalSubgroups`:
the trivial homomorphism $1 : \mathbb{Z} \to \mathbb{Z}$ with trivial action. -/
def neitherCentralNorNormalWitness : CrossedModuleCat.{0} :=
  @CrossedModuleCat.mk (GrpCat.of (Multiplicative ℤ)) (GrpCat.of (Multiplicative ℤ))
    (TauCeti.trivialMulDistribMulAction (Multiplicative ℤ) (Multiplicative ℤ))
    (1 : Multiplicative ℤ →* Multiplicative ℤ)
    isCrossedModule_one_trivial_multiplicative_int

/-- The top group of `neitherCentralNorNormalWitness` is `Nontrivial`. -/
theorem nontrivial_top_neitherCentralNorNormalWitness :
    Nontrivial neitherCentralNorNormalWitness.top :=
  inferInstanceAs (Nontrivial (Multiplicative ℤ))

/-- The base group of `neitherCentralNorNormalWitness` is `Nontrivial`. -/
theorem nontrivial_bot_neitherCentralNorNormalWitness :
    Nontrivial neitherCentralNorNormalWitness.bot :=
  inferInstanceAs (Nontrivial (Multiplicative ℤ))

/-- `neitherCentralNorNormalWitness` does not belong to `centralExtensions`. -/
theorem neitherCentralNorNormalWitness_not_mem_centralExtensions :
    ¬ centralExtensions neitherCentralNorNormalWitness := fun hsurj ↦ by
  obtain ⟨_, ht⟩ := hsurj (Multiplicative.ofAdd (1 : ℤ))
  have h1 : (1 : Multiplicative ℤ) = Multiplicative.ofAdd (1 : ℤ) := ht
  have h2 : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h1
  omega

/-- `neitherCentralNorNormalWitness` does not belong to `normalSubgroups`. -/
theorem neitherCentralNorNormalWitness_not_mem_normalSubgroups :
    ¬ normalSubgroups neitherCentralNorNormalWitness := fun hinj ↦ by
  have h := hinj (a₁ := Multiplicative.ofAdd (1 : ℤ)) (a₂ := 1) rfl
  have h1 : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd h
  omega

/-- Existence of a `Nontrivial` crossed module outside both `centralExtensions` and
`normalSubgroups`. -/
theorem exists_nontrivial_not_centralExtensions_and_not_normalSubgroups :
    ∃ X : CrossedModuleCat.{0},
      Nontrivial X.top ∧ Nontrivial X.bot ∧ ¬ centralExtensions X ∧ ¬ normalSubgroups X :=
  ⟨neitherCentralNorNormalWitness, nontrivial_top_neitherCentralNorNormalWitness,
    nontrivial_bot_neitherCentralNorNormalWitness,
    neitherCentralNorNormalWitness_not_mem_centralExtensions,
    neitherCentralNorNormalWitness_not_mem_normalSubgroups⟩

end Witnesses

end CrossedModuleCat

end CategoryTheory

end PaperLib
