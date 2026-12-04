module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Comon_
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The Cartesian Monoidal Category of Smooth Manifolds

This module constructs the cartesian monoidal category `Geometry.SmoothManifoldCat.{u}` of
finite-dimensional boundaryless smooth (`C^∞`) real manifolds and smooth maps, equipped with:

- the canonical embeddings `ofNormedSpace`, `unit`, `real`, and `ofContDiff`;
- binary products `prod` with projections `fst`, `snd`, and universal pairing `lift`;
- explicit `CartesianMonoidalCategory`, `BraidedCategory`, and `SymmetricCategory` instances,
  together with the canonical comonoid functor `toComon`;
- the additive commutative monoid object `(ℝ, 0, +)` (`MonObj` and `IsCommMonObj`) on
  `SmoothManifoldCat.real`.

## Main declarations

* `Geometry.SmoothManifoldCat`, `Geometry.SmoothManifoldCat.Hom`,
  `Geometry.SmoothManifoldCat.instCategory`.
* `Geometry.SmoothManifoldCat.ofNormedSpace`, `Geometry.SmoothManifoldCat.ofContDiff`,
  `Geometry.SmoothManifoldCat.unit`, `Geometry.SmoothManifoldCat.real`,
  `Geometry.SmoothManifoldCat.toUnit`, `Geometry.SmoothManifoldCat.isTerminalUnit`.
* `Geometry.SmoothManifoldCat.prod`, `Geometry.SmoothManifoldCat.fst`,
  `Geometry.SmoothManifoldCat.snd`, `Geometry.SmoothManifoldCat.lift`,
  `Geometry.SmoothManifoldCat.prodMap`, `Geometry.SmoothManifoldCat.prodAssocIso`,
  `Geometry.SmoothManifoldCat.leftUnitorIso`, `Geometry.SmoothManifoldCat.rightUnitorIso`,
  `Geometry.SmoothManifoldCat.prodBraidingIso`, `Geometry.SmoothManifoldCat.prodOfNormedSpaceIso`.
* `Geometry.SmoothManifoldCat.instCartesianMonoidalCategory`,
  `Geometry.SmoothManifoldCat.instBraidedCategory`,
  `Geometry.SmoothManifoldCat.instSymmetricCategory`,
  `Geometry.SmoothManifoldCat.toComon`, `Geometry.SmoothManifoldCat.realZero`,
  `Geometry.SmoothManifoldCat.realAdd`, `Geometry.SmoothManifoldCat.instMonObjReal`,
  `Geometry.SmoothManifoldCat.instIsCommMonObjReal`.
-/

public section

open CategoryTheory MonoidalCategory
open scoped ContDiff Manifold

namespace Geometry

universe u

/-- An object of the category of finite-dimensional boundaryless smooth (`C^∞`) real
manifolds. -/
structure SmoothManifoldCat.{v} : Type (v + 1) where
  /-- The underlying set of points of the manifold. -/
  carrier : Type v
  /-- The finite-dimensional real normed model space. -/
  model : Type v
  [instNormedAddCommGroup : NormedAddCommGroup model]
  [instNormedSpace : NormedSpace ℝ model]
  [instFiniteDimensional : FiniteDimensional ℝ model]
  [instTopologicalSpace : TopologicalSpace carrier]
  [instChartedSpace : ChartedSpace model carrier]
  [instIsManifold : IsManifold 𝓘(ℝ, model) ∞ carrier]

attribute [instance]
  SmoothManifoldCat.instNormedAddCommGroup
  SmoothManifoldCat.instNormedSpace
  SmoothManifoldCat.instFiniteDimensional
  SmoothManifoldCat.instTopologicalSpace
  SmoothManifoldCat.instChartedSpace
  SmoothManifoldCat.instIsManifold

namespace SmoothManifoldCat

/-- A morphism in `SmoothManifoldCat` is a smooth (`C^∞`) map between the underlying
manifolds. -/
@[ext]
structure Hom (M N : SmoothManifoldCat.{u}) : Type u where
  /-- The underlying function between manifold carriers. -/
  toFun : M.carrier → N.carrier
  /-- Smoothness (`C^∞`) with respect to the bundled smooth manifold atlases. -/
  contMDiff : ContMDiff 𝓘(ℝ, M.model) 𝓘(ℝ, N.model) ∞ toFun

/-- Two morphisms of smooth manifolds are equal if their underlying functions agree
pointwise. -/
theorem hom_fun_ext {M N : SmoothManifoldCat.{u}} {f g : Hom M N}
    (h : ∀ x : M.carrier, f.toFun x = g.toFun x) : f = g :=
  Hom.ext (funext h)

/-- The identity morphism on a smooth manifold. -/
@[expose] def Hom.id (M : SmoothManifoldCat.{u}) : Hom M M where
  toFun := _root_.id
  contMDiff := contMDiff_id

/-- Diagrammatic composition `f ≫ g` of smooth manifold morphisms (`x ↦ g (f x)`). -/
@[expose] def Hom.comp {M N P : SmoothManifoldCat.{u}} (f : Hom M N) (g : Hom N P) : Hom M P where
  toFun := g.toFun ∘ f.toFun
  contMDiff := g.contMDiff.comp f.contMDiff

@[simp]
theorem Hom.id_toFun (M : SmoothManifoldCat.{u}) (x : M.carrier) :
    (Hom.id M).toFun x = x := rfl

@[simp]
theorem Hom.comp_toFun {M N P : SmoothManifoldCat.{u}} (f : Hom M N) (g : Hom N P)
    (x : M.carrier) : (Hom.comp f g).toFun x = g.toFun (f.toFun x) := rfl

/-- The category structure on `SmoothManifoldCat.{u}`. -/
instance instCategory : Category.{u} SmoothManifoldCat.{u} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := hom_fun_ext fun _ ↦ rfl
  comp_id _ := hom_fun_ext fun _ ↦ rfl
  assoc _ _ _ := hom_fun_ext fun _ ↦ rfl

/-- Extensionality for morphisms in `SmoothManifoldCat`. -/
theorem hom_ext {M N : SmoothManifoldCat.{u}} {f g : M ⟶ N}
    (h : ∀ x : M.carrier, f.toFun x = g.toFun x) : f = g :=
  hom_fun_ext h

@[simp]
theorem id_toFun (M : SmoothManifoldCat.{u}) (x : M.carrier) :
    (𝟙 M : M ⟶ M).toFun x = x := rfl

@[simp]
theorem comp_toFun {M N P : SmoothManifoldCat.{u}} (f : M ⟶ N) (g : N ⟶ P) (x : M.carrier) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) := rfl

/-- View any finite-dimensional real normed space as an object of `SmoothManifoldCat`. -/
@[expose, reducible] noncomputable def ofNormedSpace (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : SmoothManifoldCat.{u} where
  carrier := E
  model := E
  instChartedSpace := chartedSpaceSelf E
  instIsManifold := instIsManifoldModelSpace

@[simp]
theorem ofNormedSpace_carrier (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : (ofNormedSpace E).carrier = E := rfl

@[simp]
theorem ofNormedSpace_model (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : (ofNormedSpace E).model = E := rfl

/-- Promote a `C^∞` map between finite-dimensional real normed spaces to a morphism in
`SmoothManifoldCat`. -/
@[expose] noncomputable def ofContDiff {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ ∞ f) : ofNormedSpace E ⟶ ofNormedSpace F where
  toFun := f
  contMDiff := hf.contMDiff

@[simp]
theorem ofContDiff_toFun {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ ∞ f) (x : E) :
    (ofContDiff f hf).toFun x = f x := rfl

/-- The one-point terminal smooth manifold `PUnit.{u + 1}`. -/
@[expose, reducible] noncomputable def unit : SmoothManifoldCat.{u} :=
  ofNormedSpace PUnit.{u + 1}

@[simp]
theorem unit_carrier : unit.{u}.carrier = PUnit.{u + 1} := rfl

@[simp]
theorem unit_model : unit.{u}.model = PUnit.{u + 1} := rfl

/-- The real line `ℝ` as a smooth manifold in universe `0`. -/
@[expose, reducible] noncomputable def real : SmoothManifoldCat.{0} :=
  ofNormedSpace ℝ

@[simp]
theorem real_carrier : real.carrier = ℝ := rfl

@[simp]
theorem real_model : real.model = ℝ := rfl

/-- The unique smooth morphism from any smooth manifold to the terminal point manifold
`unit`. -/
@[expose] noncomputable def toUnit (M : SmoothManifoldCat.{u}) : M ⟶ unit.{u} where
  toFun _ := PUnit.unit
  contMDiff := contMDiff_const

@[simp]
theorem toUnit_toFun (M : SmoothManifoldCat.{u}) (x : M.carrier) :
    (toUnit M).toFun x = PUnit.unit := rfl

/-- The one-point manifold `unit` is a terminal object in `SmoothManifoldCat`. -/
@[expose] noncomputable def isTerminalUnit : Limits.IsTerminal unit.{u} :=
  Limits.IsTerminal.ofUniqueHom toUnit fun M f ↦ hom_ext fun x ↦ by
    cases (f.toFun x : PUnit.{u + 1})
    rfl

/-- The product of two finite-dimensional smooth manifolds, modelled on the product normed space
with the product smooth atlas. -/
@[expose, reducible] noncomputable def prod (M N : SmoothManifoldCat.{u}) :
    SmoothManifoldCat.{u} where
  carrier := M.carrier × N.carrier
  model := M.model × N.model
  instChartedSpace := prodChartedSpace M.model M.carrier N.model N.carrier
  instIsManifold := by
    let : ChartedSpace (M.model × N.model) (M.carrier × N.carrier) :=
      prodChartedSpace M.model M.carrier N.model N.carrier
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod M.carrier N.carrier

@[simp]
theorem prod_carrier (M N : SmoothManifoldCat.{u}) :
    (M.prod N).carrier = (M.carrier × N.carrier) := rfl

@[simp]
theorem prod_model (M N : SmoothManifoldCat.{u}) :
    (M.prod N).model = (M.model × N.model) := rfl

/-- The first smooth projection `M × N → M`. -/
@[expose] noncomputable def fst (M N : SmoothManifoldCat.{u}) : M.prod N ⟶ M where
  toFun := Prod.fst
  contMDiff := by
    let : ChartedSpace (M.model × N.model) (M.carrier × N.carrier) :=
      prodChartedSpace M.model M.carrier N.model N.carrier
    change ContMDiff 𝓘(ℝ, M.model × N.model) 𝓘(ℝ, M.model) ∞
      (Prod.fst : M.carrier × N.carrier → M.carrier)
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst

@[simp]
theorem fst_toFun (M N : SmoothManifoldCat.{u}) (p : M.carrier × N.carrier) :
    (fst M N).toFun p = p.1 := rfl

/-- The second smooth projection `M × N → N`. -/
@[expose] noncomputable def snd (M N : SmoothManifoldCat.{u}) : M.prod N ⟶ N where
  toFun := Prod.snd
  contMDiff := by
    let : ChartedSpace (M.model × N.model) (M.carrier × N.carrier) :=
      prodChartedSpace M.model M.carrier N.model N.carrier
    change ContMDiff 𝓘(ℝ, M.model × N.model) 𝓘(ℝ, N.model) ∞
      (Prod.snd : M.carrier × N.carrier → N.carrier)
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd

@[simp]
theorem snd_toFun (M N : SmoothManifoldCat.{u}) (p : M.carrier × N.carrier) :
    (snd M N).toFun p = p.2 := rfl

/-- Universal pairing of two smooth morphisms into a product manifold. -/
@[expose] noncomputable def lift {T M N : SmoothManifoldCat.{u}} (f : T ⟶ M) (g : T ⟶ N) :
    T ⟶ M.prod N where
  toFun x := (f.toFun x, g.toFun x)
  contMDiff := by
    let : ChartedSpace (M.model × N.model) (M.carrier × N.carrier) :=
      prodChartedSpace M.model M.carrier N.model N.carrier
    change ContMDiff 𝓘(ℝ, T.model) 𝓘(ℝ, M.model × N.model) ∞ fun x ↦ (f.toFun x, g.toFun x)
    rw [modelWithCornersSelf_prod]
    exact f.contMDiff.prodMk g.contMDiff

@[simp]
theorem lift_toFun {T M N : SmoothManifoldCat.{u}} (f : T ⟶ M) (g : T ⟶ N) (x : T.carrier) :
    (lift f g).toFun x = (f.toFun x, g.toFun x) := rfl

@[simp]
theorem fst_comp_lift {T M N : SmoothManifoldCat.{u}} (f : T ⟶ M) (g : T ⟶ N) :
    lift f g ≫ fst M N = f :=
  hom_ext fun _ ↦ rfl

@[simp]
theorem snd_comp_lift {T M N : SmoothManifoldCat.{u}} (f : T ⟶ M) (g : T ⟶ N) :
    lift f g ≫ snd M N = g :=
  hom_ext fun _ ↦ rfl

/-- Two morphisms into a product manifold are equal if their compositions with both projections
agree. -/
theorem prod_hom_ext {T M N : SmoothManifoldCat.{u}} {f g : T ⟶ M.prod N}
    (h₁ : f ≫ fst M N = g ≫ fst M N) (h₂ : f ≫ snd M N = g ≫ snd M N) : f = g := by
  refine hom_ext fun x ↦ Prod.ext ?_ ?_
  · exact congrArg (fun k : T ⟶ M ↦ k.toFun x) h₁
  · exact congrArg (fun k : T ⟶ N ↦ k.toFun x) h₂

/-- Functorial action of the product on morphisms of smooth manifolds. -/
@[expose] noncomputable def prodMap {M₁ N₁ M₂ N₂ : SmoothManifoldCat.{u}} (f : M₁ ⟶ N₁)
    (g : M₂ ⟶ N₂) : M₁.prod M₂ ⟶ N₁.prod N₂ :=
  lift (fst M₁ M₂ ≫ f) (snd M₁ M₂ ≫ g)

@[simp]
theorem prodMap_toFun {M₁ N₁ M₂ N₂ : SmoothManifoldCat.{u}} (f : M₁ ⟶ N₁) (g : M₂ ⟶ N₂)
    (p : M₁.carrier × M₂.carrier) :
    (prodMap f g).toFun p = (f.toFun p.1, g.toFun p.2) := rfl

/-- Associativity diffeomorphism `(M × N) × P ≅ M × (N × P)` in `SmoothManifoldCat`. -/
@[expose] noncomputable def prodAssocIso (M N P : SmoothManifoldCat.{u}) :
    (M.prod N).prod P ≅ M.prod (N.prod P) where
  hom :=
    lift (fst (M.prod N) P ≫ fst M N) (lift (fst (M.prod N) P ≫ snd M N) (snd (M.prod N) P))
  inv :=
    lift (lift (fst M (N.prod P)) (snd M (N.prod P) ≫ fst N P)) (snd M (N.prod P) ≫ snd N P)
  hom_inv_id := hom_ext fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  inv_hom_id := hom_ext fun ⟨_, ⟨_, _⟩⟩ ↦ rfl

@[simp]
theorem prodAssocIso_hom_toFun (M N P : SmoothManifoldCat.{u})
    (x : (M.carrier × N.carrier) × P.carrier) :
    (prodAssocIso M N P).hom.toFun x = (x.1.1, (x.1.2, x.2)) := rfl

@[simp]
theorem prodAssocIso_inv_toFun (M N P : SmoothManifoldCat.{u})
    (x : M.carrier × (N.carrier × P.carrier)) :
    (prodAssocIso M N P).inv.toFun x = ((x.1, x.2.1), x.2.2) := rfl

/-- Left unitor diffeomorphism `1 × M ≅ M` in `SmoothManifoldCat`. -/
@[expose] noncomputable def leftUnitorIso (M : SmoothManifoldCat.{u}) :
    unit.{u}.prod M ≅ M where
  hom := snd unit.{u} M
  inv := lift (toUnit M) (𝟙 M)
  hom_inv_id := hom_ext fun ⟨u, _⟩ ↦ by cases (u : PUnit.{u + 1}); rfl
  inv_hom_id := hom_ext fun _ ↦ rfl

@[simp]
theorem leftUnitorIso_hom_toFun (M : SmoothManifoldCat.{u}) (p : PUnit.{u + 1} × M.carrier) :
    (leftUnitorIso M).hom.toFun p = p.2 := rfl

@[simp]
theorem leftUnitorIso_inv_toFun (M : SmoothManifoldCat.{u}) (x : M.carrier) :
    (leftUnitorIso M).inv.toFun x = (PUnit.unit, x) := rfl

/-- Right unitor diffeomorphism `M × 1 ≅ M` in `SmoothManifoldCat`. -/
@[expose] noncomputable def rightUnitorIso (M : SmoothManifoldCat.{u}) :
    M.prod unit.{u} ≅ M where
  hom := fst M unit.{u}
  inv := lift (𝟙 M) (toUnit M)
  hom_inv_id := hom_ext fun ⟨_, u⟩ ↦ by cases (u : PUnit.{u + 1}); rfl
  inv_hom_id := hom_ext fun _ ↦ rfl

@[simp]
theorem rightUnitorIso_hom_toFun (M : SmoothManifoldCat.{u}) (p : M.carrier × PUnit.{u + 1}) :
    (rightUnitorIso M).hom.toFun p = p.1 := rfl

@[simp]
theorem rightUnitorIso_inv_toFun (M : SmoothManifoldCat.{u}) (x : M.carrier) :
    (rightUnitorIso M).inv.toFun x = (x, PUnit.unit) := rfl

/-- Swap diffeomorphism `M × N ≅ N × M` in `SmoothManifoldCat`. -/
@[expose] noncomputable def prodBraidingIso (M N : SmoothManifoldCat.{u}) :
    M.prod N ≅ N.prod M where
  hom := lift (snd M N) (fst M N)
  inv := lift (snd N M) (fst N M)
  hom_inv_id := hom_ext fun ⟨_, _⟩ ↦ rfl
  inv_hom_id := hom_ext fun ⟨_, _⟩ ↦ rfl

@[simp]
theorem prodBraidingIso_hom_toFun (M N : SmoothManifoldCat.{u}) (p : M.carrier × N.carrier) :
    (prodBraidingIso M N).hom.toFun p = (p.2, p.1) := rfl

@[simp]
theorem prodBraidingIso_inv_toFun (M N : SmoothManifoldCat.{u}) (p : N.carrier × M.carrier) :
    (prodBraidingIso M N).inv.toFun p = (p.2, p.1) := rfl

/-- Canonical diffeomorphism `(ofNormedSpace E) × (ofNormedSpace F) ≅ ofNormedSpace (E × F)`
whose underlying function in both directions is the identity on `E × F`. -/
@[expose] noncomputable def prodOfNormedSpaceIso (E F : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    (ofNormedSpace E).prod (ofNormedSpace F) ≅ ofNormedSpace (E × F) where
  hom :=
    { toFun := _root_.id
      contMDiff := by
        let : ChartedSpace (E × F) (E × F) := prodChartedSpace E E F F
        have h₁ : ContMDiff 𝓘(ℝ, E × F) 𝓘(ℝ, E) ∞ (Prod.fst : E × F → E) := by
          rw [modelWithCornersSelf_prod]
          exact contMDiff_fst
        have h₂ : ContMDiff 𝓘(ℝ, E × F) 𝓘(ℝ, F) ∞ (Prod.snd : E × F → F) := by
          rw [modelWithCornersSelf_prod]
          exact contMDiff_snd
        exact h₁.prodMk_space h₂ }
  inv :=
    lift (ofContDiff Prod.fst contDiff_fst) (ofContDiff Prod.snd contDiff_snd)
  hom_inv_id := hom_ext fun _ ↦ rfl
  inv_hom_id := hom_ext fun _ ↦ rfl

@[simp]
theorem prodOfNormedSpaceIso_hom_toFun (E F : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (p : E × F) :
    (prodOfNormedSpaceIso E F).hom.toFun p = p := rfl

@[simp]
theorem prodOfNormedSpaceIso_inv_toFun (E F : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (p : E × F) :
    (prodOfNormedSpaceIso E F).inv.toFun p = p := rfl

/-- The cartesian monoidal structure on `SmoothManifoldCat.{u}` given by cartesian products and
the terminal point manifold `unit`. -/
noncomputable instance instCartesianMonoidalCategory :
    CartesianMonoidalCategory SmoothManifoldCat.{u} where
  tensorObj := prod
  whiskerLeft M _ _ g := prodMap (𝟙 M) g
  whiskerRight f N := prodMap f (𝟙 N)
  tensorHom f g := prodMap f g
  tensorUnit := unit.{u}
  associator := prodAssocIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso
  tensorHom_def _ _ := hom_ext fun _ ↦ rfl
  id_tensorHom_id _ _ := hom_ext fun _ ↦ rfl
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext fun _ ↦ rfl
  whiskerLeft_id _ _ := hom_ext fun _ ↦ rfl
  id_whiskerRight _ _ := hom_ext fun _ ↦ rfl
  associator_naturality _ _ _ := hom_ext fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  leftUnitor_naturality _ := hom_ext fun ⟨_, _⟩ ↦ rfl
  rightUnitor_naturality _ := hom_ext fun ⟨_, _⟩ ↦ rfl
  pentagon _ _ _ _ := hom_ext fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
  triangle _ _ := hom_ext fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  isTerminalTensorUnit := isTerminalUnit
  fst := fst
  snd := snd
  fst_def _ _ := hom_ext fun _ ↦ rfl
  snd_def _ _ := hom_ext fun _ ↦ rfl
  tensorProductIsBinaryProduct _ _ :=
    Limits.BinaryFan.IsLimit.mk _
      (fun f g ↦ lift f g)
      (fun f g ↦ fst_comp_lift f g)
      (fun f g ↦ snd_comp_lift f g)
      (fun _ _ _ h₁ h₂ ↦ prod_hom_ext h₁ h₂)

@[simp]
theorem tensorObj_eq_prod (M N : SmoothManifoldCat.{u}) : M ⊗ N = M.prod N := rfl

@[simp]
theorem tensorUnit_eq_unit : 𝟙_ SmoothManifoldCat.{u} = unit.{u} := rfl

@[simp]
theorem tensorHom_toFun {M₁ N₁ M₂ N₂ : SmoothManifoldCat.{u}} (f : M₁ ⟶ N₁) (g : M₂ ⟶ N₂)
    (p : M₁.carrier × M₂.carrier) : (f ⊗ₘ g).toFun p = (f.toFun p.1, g.toFun p.2) := rfl

@[simp]
theorem whiskerLeft_toFun (M : SmoothManifoldCat.{u}) {N₁ N₂ : SmoothManifoldCat.{u}}
    (g : N₁ ⟶ N₂) (p : M.carrier × N₁.carrier) : (M ◁ g).toFun p = (p.1, g.toFun p.2) := rfl

@[simp]
theorem whiskerRight_toFun {M₁ M₂ : SmoothManifoldCat.{u}} (f : M₁ ⟶ M₂)
    (N : SmoothManifoldCat.{u}) (p : M₁.carrier × N.carrier) :
    (f ▷ N).toFun p = (f.toFun p.1, p.2) := rfl

@[simp]
theorem associator_hom_toFun (M N P : SmoothManifoldCat.{u})
    (x : (M.carrier × N.carrier) × P.carrier) :
    (α_ M N P).hom.toFun x = (x.1.1, (x.1.2, x.2)) := rfl

@[simp]
theorem associator_inv_toFun (M N P : SmoothManifoldCat.{u})
    (x : M.carrier × (N.carrier × P.carrier)) :
    (α_ M N P).inv.toFun x = ((x.1, x.2.1), x.2.2) := rfl

@[simp]
theorem leftUnitor_hom_toFun (M : SmoothManifoldCat.{u}) (p : PUnit.{u + 1} × M.carrier) :
    (λ_ M).hom.toFun p = p.2 := rfl

@[simp]
theorem leftUnitor_inv_toFun (M : SmoothManifoldCat.{u}) (x : M.carrier) :
    (λ_ M).inv.toFun x = (PUnit.unit, x) := rfl

@[simp]
theorem rightUnitor_hom_toFun (M : SmoothManifoldCat.{u}) (p : M.carrier × PUnit.{u + 1}) :
    (ρ_ M).hom.toFun p = p.1 := rfl

@[simp]
theorem rightUnitor_inv_toFun (M : SmoothManifoldCat.{u}) (x : M.carrier) :
    (ρ_ M).inv.toFun x = (x, PUnit.unit) := rfl

@[simp]
theorem cartesian_fst_eq (M N : SmoothManifoldCat.{u}) :
    CartesianMonoidalCategory.fst M N = fst M N := rfl

@[simp]
theorem cartesian_snd_eq (M N : SmoothManifoldCat.{u}) :
    CartesianMonoidalCategory.snd M N = snd M N := rfl

@[simp]
theorem cartesian_toUnit_toFun (M : SmoothManifoldCat.{u}) (x : M.carrier) :
    (CartesianMonoidalCategory.toUnit M).toFun x = PUnit.unit := rfl

@[simp]
theorem cartesian_lift_toFun {T M N : SmoothManifoldCat.{u}} (f : T ⟶ M) (g : T ⟶ N)
    (x : T.carrier) :
    (CartesianMonoidalCategory.lift f g).toFun x = (f.toFun x, g.toFun x) := rfl

/-- The canonical braiding on `SmoothManifoldCat.{u}` induced by swapping coordinates. -/
noncomputable instance instBraidedCategory : BraidedCategory SmoothManifoldCat.{u} :=
  .ofCartesianMonoidalCategory

@[simp]
theorem braiding_hom_toFun (M N : SmoothManifoldCat.{u}) (p : M.carrier × N.carrier) :
    (β_ M N).hom.toFun p = (p.2, p.1) := rfl

@[simp]
theorem braiding_inv_toFun (M N : SmoothManifoldCat.{u}) (p : N.carrier × M.carrier) :
    (β_ M N).inv.toFun p = (p.2, p.1) := rfl

theorem tensorHom_eq_prodMap {M₁ N₁ M₂ N₂ : SmoothManifoldCat.{u}} (f : M₁ ⟶ N₁)
    (g : M₂ ⟶ N₂) :
    f ⊗ₘ g =
      eqToHom (tensorObj_eq_prod M₁ M₂) ≫ prodMap f g ≫
        eqToHom (tensorObj_eq_prod N₁ N₂).symm :=
  hom_ext fun _ ↦ rfl

theorem whiskerLeft_eq_prodMap (M : SmoothManifoldCat.{u}) {N₁ N₂ : SmoothManifoldCat.{u}}
    (g : N₁ ⟶ N₂) :
    M ◁ g =
      eqToHom (tensorObj_eq_prod M N₁) ≫ prodMap (𝟙 M) g ≫
        eqToHom (tensorObj_eq_prod M N₂).symm :=
  hom_ext fun _ ↦ rfl

theorem whiskerRight_eq_prodMap {M₁ M₂ : SmoothManifoldCat.{u}} (f : M₁ ⟶ M₂)
    (N : SmoothManifoldCat.{u}) :
    f ▷ N =
      eqToHom (tensorObj_eq_prod M₁ N) ≫ prodMap f (𝟙 N) ≫
        eqToHom (tensorObj_eq_prod M₂ N).symm :=
  hom_ext fun _ ↦ rfl

theorem associator_hom_eq (M N P : SmoothManifoldCat.{u}) :
    (α_ M N P).hom =
      eqToHom (by rw [tensorObj_eq_prod, tensorObj_eq_prod]) ≫ (prodAssocIso M N P).hom ≫
        eqToHom (by rw [tensorObj_eq_prod, tensorObj_eq_prod]) :=
  hom_ext fun ⟨⟨_, _⟩, _⟩ ↦ rfl

theorem leftUnitor_hom_eq (M : SmoothManifoldCat.{u}) :
    (λ_ M).hom =
      eqToHom (by rw [tensorObj_eq_prod, tensorUnit_eq_unit]) ≫ (leftUnitorIso M).hom :=
  hom_ext fun ⟨_, _⟩ ↦ rfl

theorem rightUnitor_hom_eq (M : SmoothManifoldCat.{u}) :
    (ρ_ M).hom =
      eqToHom (by rw [tensorObj_eq_prod, tensorUnit_eq_unit]) ≫ (rightUnitorIso M).hom :=
  hom_ext fun ⟨_, _⟩ ↦ rfl

theorem braiding_hom_eq (M N : SmoothManifoldCat.{u}) :
    (β_ M N).hom =
      eqToHom (tensorObj_eq_prod M N) ≫ (prodBraidingIso M N).hom ≫
        eqToHom (tensorObj_eq_prod N M).symm :=
  hom_ext fun ⟨_, _⟩ ↦ rfl

theorem prodMap_eqToHom {M₁ M₁' N₁ M₂ M₂' N₂ : SmoothManifoldCat.{u}}
    (h₁ : M₁ = M₁') (h₂ : M₂ = M₂') (f : M₁' ⟶ N₁) (g : M₂' ⟶ N₂) :
    prodMap (eqToHom h₁ ≫ f) (eqToHom h₂ ≫ g) =
      eqToHom (by rw [h₁, h₂]) ≫ prodMap f g := by
  subst h₁ h₂
  exact hom_ext fun _ ↦ rfl

theorem prodMap_comp_eqToHom {M₁ N₁ N₁' M₂ N₂ N₂' : SmoothManifoldCat.{u}}
    (f : M₁ ⟶ N₁) (g : M₂ ⟶ N₂) (h₁ : N₁ = N₁') (h₂ : N₂ = N₂') :
    prodMap (f ≫ eqToHom h₁) (g ≫ eqToHom h₂) =
      prodMap f g ≫ eqToHom (by rw [h₁, h₂]) := by
  subst h₁ h₂
  exact hom_ext fun _ ↦ rfl

theorem prodMap_eqToHom_id {M₁ M₁' M₂ M₂' : SmoothManifoldCat.{u}}
    (h₁ : M₁ = M₁') (h₂ : M₂ = M₂') :
    prodMap (eqToHom h₁) (eqToHom h₂) = eqToHom (by rw [h₁, h₂]) := by
  subst h₁ h₂
  exact hom_ext fun _ ↦ rfl

/-- The symmetric monoidal structure on `SmoothManifoldCat.{u}`. -/
noncomputable instance instSymmetricCategory : SymmetricCategory SmoothManifoldCat.{u} where
  symmetry _ _ := hom_ext fun _ ↦ rfl

/-- The canonical functor equipping every smooth manifold with its diagonal comonoid structure
via `CartesianMonoidalCategory`. -/
@[expose] noncomputable def toComon : SmoothManifoldCat.{u} ⥤ Comon SmoothManifoldCat.{u} :=
  cartesianComon SmoothManifoldCat.{u}

theorem toComon_def : toComon.{u} = cartesianComon SmoothManifoldCat.{u} := rfl

@[simp]
theorem toComon_obj_X (M : SmoothManifoldCat.{u}) : (toComon.obj M).X = M := rfl

@[simp]
theorem toComon_obj_counit_toFun (M : SmoothManifoldCat.{u}) (x : M.carrier) :
    (@ComonObj.counit _ _ _ (toComon.obj M).X (toComon.obj M).comon).toFun x =
      PUnit.unit := rfl

@[simp]
theorem toComon_obj_comul_toFun (M : SmoothManifoldCat.{u}) (x : M.carrier) :
    (@ComonObj.comul _ _ _ (toComon.obj M).X (toComon.obj M).comon).toFun x =
      (x, x) := rfl

/-- The zero point `0 : 1 → ℝ` as a smooth morphism in `SmoothManifoldCat.{0}`. -/
@[expose] noncomputable def realZero : 𝟙_ SmoothManifoldCat.{0} ⟶ real where
  toFun _ := (0 : ℝ)
  contMDiff := contMDiff_const

@[simp]
theorem realZero_toFun (u : PUnit.{1}) : realZero.toFun u = (0 : ℝ) := rfl

/-- Addition `+ : ℝ × ℝ → ℝ` as a smooth morphism in `SmoothManifoldCat.{0}`. -/
@[expose] noncomputable def realAdd : real ⊗ real ⟶ real :=
  (prodOfNormedSpaceIso ℝ ℝ).hom ≫ ofContDiff (fun p : ℝ × ℝ ↦ p.1 + p.2) contDiff_add

@[simp]
theorem realAdd_toFun (p : ℝ × ℝ) : realAdd.toFun p = p.1 + p.2 := rfl

/-- The additive monoid object `(ℝ, 0, +)` in `SmoothManifoldCat.{0}`. -/
noncomputable instance instMonObjReal : MonObj real where
  one := realZero
  mul := realAdd
  one_mul := hom_ext fun ⟨_, x⟩ ↦ zero_add (M := ℝ) x
  mul_one := hom_ext fun ⟨x, _⟩ ↦ add_zero (M := ℝ) x
  mul_assoc := hom_ext fun ⟨⟨x, y⟩, z⟩ ↦ add_assoc (G := ℝ) x y z

@[simp]
theorem real_one_toFun (u : PUnit.{1}) : (MonObj.one (X := real)).toFun u = (0 : ℝ) := rfl

@[simp]
theorem real_mul_toFun (p : ℝ × ℝ) : (MonObj.mul (X := real)).toFun p = p.1 + p.2 := rfl

/-- The additive monoid object `(ℝ, 0, +)` in `SmoothManifoldCat.{0}` is commutative. -/
noncomputable instance instIsCommMonObjReal : IsCommMonObj real where
  mul_comm := hom_ext fun ⟨x, y⟩ ↦ add_comm (G := ℝ) y x

end SmoothManifoldCat

end Geometry
