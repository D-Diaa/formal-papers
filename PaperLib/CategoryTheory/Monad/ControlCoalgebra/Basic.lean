module

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Control Coalgebras, Feedback Closing, and Limit Creation

This module develops the category of control coalgebras
`PaperLib.CategoryTheory.ControlCoalgebra F π` associated to an endofunctor `F : C ⥤ C` equipped
with a natural projection `π : F ⟶ 𝟭 C` to the identity functor. A control coalgebra consists of
a state-space object `base`, a control-bundle object `bundle` with bundle projection
`proj : bundle ⟶ base`, and a control-system dynamics map `dyn : bundle ⟶ F.obj base` compatible
with `π` via `dyn ≫ π.app base = proj`.

We establish the category structure on `ControlCoalgebra F π`, isomorphism constructors, forgetful
functors to the state space and control bundle, the embedding of autonomous systems (where
`bundle = base` and `proj = 𝟙 base`) and the bridge to `CategoryTheory.Endofunctor.Coalgebra F`,
feedback controllers `PaperLib.CategoryTheory.ControlCoalgebra.IsFeedback` as sections of `proj`
together with closed-loop autonomous systems and their canonical inclusions, creation of pullbacks
over a mediator whenever base and bundle pullbacks exist and `F` preserves the base pullback, the
specialization to autonomous target pullbacks, and creation of arbitrary small limits from
`F`-preserved base limits and bundle limits.

## Main declarations

- `PaperLib.CategoryTheory.ControlCoalgebra`: bundled control coalgebras over `(F, π)`.
- `PaperLib.CategoryTheory.ControlCoalgebra.Hom`,
  `PaperLib.CategoryTheory.ControlCoalgebra.instCategory`: morphisms of control coalgebras and
  the category `ControlCoalgebra F π`.
- `PaperLib.CategoryTheory.ControlCoalgebra.isoMk`,
  `PaperLib.CategoryTheory.ControlCoalgebra.forgetBase`,
  `PaperLib.CategoryTheory.ControlCoalgebra.forgetBundle`: isomorphism constructor and state/bundle
  forgetful functors to `C`.
- `PaperLib.CategoryTheory.ControlCoalgebra.ofAutonomous`,
  `PaperLib.CategoryTheory.ControlCoalgebra.autonomousHom`,
  `PaperLib.CategoryTheory.ControlCoalgebra.toEndofunctorCoalgebra`: autonomous control coalgebras,
  strict autonomous morphisms, and the bridge to `Endofunctor.Coalgebra F`.
- `PaperLib.CategoryTheory.ControlCoalgebra.IsFeedback`,
  `PaperLib.CategoryTheory.ControlCoalgebra.closedLoopDyn`,
  `PaperLib.CategoryTheory.ControlCoalgebra.closedLoop`,
  `PaperLib.CategoryTheory.ControlCoalgebra.closedLoopIncl`: feedback sections
  `k : P.base ⟶ P.bundle`, closed-loop dynamics, closed-loop autonomous control coalgebras, and
  the canonical closed-loop inclusion morphism.
- `PaperLib.CategoryTheory.ControlCoalgebra.pullbackDyn`,
  `PaperLib.CategoryTheory.ControlCoalgebra.pullbackProj`,
  `PaperLib.CategoryTheory.ControlCoalgebra.pullbackObj`,
  `PaperLib.CategoryTheory.ControlCoalgebra.pullbackFst`,
  `PaperLib.CategoryTheory.ControlCoalgebra.pullbackSnd`,
  `PaperLib.CategoryTheory.ControlCoalgebra.pullbackObj_unique`,
  `PaperLib.CategoryTheory.ControlCoalgebra.isPullback_pullbackObj`: mediator composition of control
  coalgebras via pullbacks in `ControlCoalgebra F π`, uniqueness of the induced structure, and the
  pullback universal property.
- `PaperLib.CategoryTheory.ControlCoalgebra.autonomousPullbackDyn`,
  `PaperLib.CategoryTheory.ControlCoalgebra.autonomousPullback`,
  `PaperLib.CategoryTheory.ControlCoalgebra.autonomousPullbackFst`,
  `PaperLib.CategoryTheory.ControlCoalgebra.autonomousPullbackSnd`,
  `PaperLib.CategoryTheory.ControlCoalgebra.isPullback_autonomousPullback`: autonomous
  comparison-target pullbacks in `ControlCoalgebra F π`.
- `PaperLib.CategoryTheory.ControlCoalgebra.limitDyn`,
  `PaperLib.CategoryTheory.ControlCoalgebra.limitProj`,
  `PaperLib.CategoryTheory.ControlCoalgebra.limitObj`,
  `PaperLib.CategoryTheory.ControlCoalgebra.limitCone`,
  `PaperLib.CategoryTheory.ControlCoalgebra.isLimitLimitCone`: creation of general limits of
  diagrams `D : J ⥤ ControlCoalgebra F π` from `F`-preserved base limits and bundle limits.

## References

- Saunders Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics 5,
  Springer-Verlag, 1971, doi:10.1007/978-1-4612-9839-7.
- Jiří Adámek and Jiří Rosický, *Locally Presentable and Accessible Categories*, London Mathematical
  Society Lecture Note Series 189, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511600579, ISBN 0-521-42261-2.
- Peter Aczel and Nax Mendler, "A final coalgebra theorem", *Lecture Notes in Computer Science*,
  Springer-Verlag, 1989, doi:10.1007/bfb0018361.
- Joachim Lambek, "A fixpoint theorem for complete categories", *Mathematische Zeitschrift*, 1968,
  doi:10.1007/bf01110627.
-/

public section

universe w w' v u

namespace PaperLib

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits

namespace CategoryTheory

/-- A control coalgebra over an endofunctor `F : C ⥤ C` equipped with a natural transformation
`π : F ⟶ 𝟭 C` consists of a state space `base`, a control bundle `proj : bundle ⟶ base`, and a
dynamics morphism `dyn : bundle ⟶ F.obj base` commuting over `base` via `dyn ≫ π.app base = proj`.
-/
structure ControlCoalgebra {C : Type u} [Category.{v} C] (F : C ⥤ C) (π : F ⟶ 𝟭 C) where
  /-- The underlying state-space object `B`. -/
  base : C
  /-- The control-bundle object `E`. -/
  bundle : C
  /-- The bundle projection morphism `p : E ⟶ B`. -/
  proj : bundle ⟶ base
  /-- The control-system dynamics morphism `f : E ⟶ F.obj B`. -/
  dyn : bundle ⟶ F.obj base
  /-- Bundle compatibility between dynamics and projection: `dyn ≫ π.app base = proj`. -/
  proj_eq : dyn ≫ π.app base = proj := by cat_disch

attribute [reassoc (attr := simp)] ControlCoalgebra.proj_eq

namespace ControlCoalgebra

section Category

variable {C : Type u} [Category.{v} C] {F : C ⥤ C} {π : F ⟶ 𝟭 C}

/-- A morphism of control coalgebras `(baseMap, bundleMap) : P ⟶ P'` consists of a state-space map
`baseMap : P.base ⟶ P'.base` and a bundle map `bundleMap : P.bundle ⟶ P'.bundle` intertwining both
the bundle projections and the `F`-dynamics. -/
@[ext]
structure Hom (P P' : ControlCoalgebra F π) where
  /-- The morphism on state spaces `P.base ⟶ P'.base`. -/
  baseMap : P.base ⟶ P'.base
  /-- The morphism on control bundles `P.bundle ⟶ P'.bundle`. -/
  bundleMap : P.bundle ⟶ P'.bundle
  /-- Compatibility with the control-bundle projections. -/
  comm_proj : bundleMap ≫ P'.proj = P.proj ≫ baseMap := by cat_disch
  /-- Compatibility with the control-system dynamics. -/
  comm_dyn : bundleMap ≫ P'.dyn = P.dyn ≫ F.map baseMap := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm_proj Hom.comm_dyn

/-- The identity morphism on a control coalgebra `P`. -/
@[expose]
def Hom.id (P : ControlCoalgebra F π) : Hom P P where
  baseMap := 𝟙 P.base
  bundleMap := 𝟙 P.bundle

/-- Composition of morphisms of control coalgebras. -/
@[expose]
def Hom.comp {P₁ P₂ P₃ : ControlCoalgebra F π} (φ : Hom P₁ P₂) (ψ : Hom P₂ P₃) : Hom P₁ P₃ where
  baseMap := φ.baseMap ≫ ψ.baseMap
  bundleMap := φ.bundleMap ≫ ψ.bundleMap
  comm_proj := by
    rw [Category.assoc, ψ.comm_proj, ← Category.assoc, φ.comm_proj, Category.assoc]
  comm_dyn := by
    rw [Category.assoc, ψ.comm_dyn, ← Category.assoc, φ.comm_dyn, Category.assoc, F.map_comp]

/-- Category structure on `ControlCoalgebra F π`. -/
instance instCategory (F : C ⥤ C) (π : F ⟶ 𝟭 C) : Category (ControlCoalgebra F π) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp φ := Hom.ext (Category.id_comp φ.baseMap) (Category.id_comp φ.bundleMap)
  comp_id φ := Hom.ext (Category.comp_id φ.baseMap) (Category.comp_id φ.bundleMap)
  assoc φ ψ χ := Hom.ext (Category.assoc φ.baseMap ψ.baseMap χ.baseMap)
    (Category.assoc φ.bundleMap ψ.bundleMap χ.bundleMap)

/-- Extensionality for morphisms in `ControlCoalgebra F π`. -/
@[ext]
lemma hom_ext {P P' : ControlCoalgebra F π} {φ ψ : P ⟶ P'}
    (hB : φ.baseMap = ψ.baseMap) (hE : φ.bundleMap = ψ.bundleMap) : φ = ψ :=
  Hom.ext hB hE

@[simp, grind =]
lemma id_baseMap (P : ControlCoalgebra F π) : (𝟙 P : P ⟶ P).baseMap = 𝟙 P.base :=
  rfl

@[simp, grind =]
lemma id_bundleMap (P : ControlCoalgebra F π) : (𝟙 P : P ⟶ P).bundleMap = 𝟙 P.bundle :=
  rfl

@[simp, reassoc, grind =]
lemma comp_baseMap {P₁ P₂ P₃ : ControlCoalgebra F π} (φ : P₁ ⟶ P₂) (ψ : P₂ ⟶ P₃) :
    (φ ≫ ψ).baseMap = φ.baseMap ≫ ψ.baseMap :=
  rfl

@[simp, reassoc, grind =]
lemma comp_bundleMap {P₁ P₂ P₃ : ControlCoalgebra F π} (φ : P₁ ⟶ P₂) (ψ : P₂ ⟶ P₃) :
    (φ ≫ ψ).bundleMap = φ.bundleMap ≫ ψ.bundleMap :=
  rfl

/-- Construct an isomorphism in `ControlCoalgebra F π` from state-space and control-bundle
isomorphisms `eB : P.base ≅ P'.base` and `eE : P.bundle ≅ P'.bundle` whose forward directions
intertwine projections and dynamics. -/
@[expose, simps]
def isoMk {P P' : ControlCoalgebra F π} (eB : P.base ≅ P'.base) (eE : P.bundle ≅ P'.bundle)
    (comm_proj : eE.hom ≫ P'.proj = P.proj ≫ eB.hom := by cat_disch)
    (comm_dyn : eE.hom ≫ P'.dyn = P.dyn ≫ F.map eB.hom := by cat_disch) : P ≅ P' where
  hom :=
    { baseMap := eB.hom
      bundleMap := eE.hom
      comm_proj := comm_proj
      comm_dyn := comm_dyn }
  inv :=
    { baseMap := eB.inv
      bundleMap := eE.inv
      comm_proj := by
        rw [← cancel_mono eB.hom, Category.assoc, Category.assoc, eB.inv_hom_id,
          Category.comp_id, ← comm_proj, ← Category.assoc, eE.inv_hom_id, Category.id_comp]
      comm_dyn := by
        rw [← cancel_mono (F.map eB.hom), Category.assoc, Category.assoc, ← F.map_comp,
          eB.inv_hom_id, F.map_id, Category.comp_id, ← comm_dyn, ← Category.assoc, eE.inv_hom_id,
          Category.id_comp] }
  hom_inv_id := hom_ext eB.hom_inv_id eE.hom_inv_id
  inv_hom_id := hom_ext eB.inv_hom_id eE.inv_hom_id

/-- Definitional characterization of `ControlCoalgebra.isoMk`. -/
lemma isoMk_def {P P' : ControlCoalgebra F π} (eB : P.base ≅ P'.base) (eE : P.bundle ≅ P'.bundle)
    (comm_proj : eE.hom ≫ P'.proj = P.proj ≫ eB.hom)
    (comm_dyn : eE.hom ≫ P'.dyn = P.dyn ≫ F.map eB.hom) :
    (isoMk eB eE comm_proj comm_dyn).hom.baseMap = eB.hom ∧
      (isoMk eB eE comm_proj comm_dyn).hom.bundleMap = eE.hom :=
  ⟨rfl, rfl⟩

/-- The forgetful functor sending a control coalgebra to its state-space object `base`. -/
@[expose, implicit_reducible, simps]
def forgetBase (F : C ⥤ C) (π : F ⟶ 𝟭 C) : ControlCoalgebra F π ⥤ C where
  obj P := P.base
  map φ := φ.baseMap

/-- Definitional characterization of `ControlCoalgebra.forgetBase`. -/
lemma forgetBase_def (F : C ⥤ C) (π : F ⟶ 𝟭 C) :
    forgetBase F π = { obj := fun P ↦ P.base, map := fun φ ↦ φ.baseMap } :=
  rfl

/-- The forgetful functor sending a control coalgebra to its control-bundle object `bundle`. -/
@[expose, implicit_reducible, simps]
def forgetBundle (F : C ⥤ C) (π : F ⟶ 𝟭 C) : ControlCoalgebra F π ⥤ C where
  obj P := P.bundle
  map φ := φ.bundleMap

/-- Definitional characterization of `ControlCoalgebra.forgetBundle`. -/
lemma forgetBundle_def (F : C ⥤ C) (π : F ⟶ 𝟭 C) :
    forgetBundle F π = { obj := fun P ↦ P.bundle, map := fun φ ↦ φ.bundleMap } :=
  rfl

end Category

section AutonomousAndFeedback

variable {C : Type u} [Category.{v} C] {F : C ⥤ C} {π : F ⟶ 𝟭 C}

/-- An autonomous system `(B, f)` with `f : B ⟶ F.obj B` satisfying `f ≫ π.app B = 𝟙 B` viewed as
a control coalgebra with trivial identity control bundle `𝟙 B : B ⟶ B`. -/
@[expose, implicit_reducible, simps]
def ofAutonomous (B : C) (f : B ⟶ F.obj B) (hf : f ≫ π.app B = 𝟙 B) : ControlCoalgebra F π where
  base := B
  bundle := B
  proj := 𝟙 B
  dyn := f
  proj_eq := hf

/-- Definitional characterization of `ControlCoalgebra.ofAutonomous`. -/
lemma ofAutonomous_def (B : C) (f : B ⟶ F.obj B) (hf : f ≫ π.app B = 𝟙 B) :
    ofAutonomous B f hf = ⟨B, B, 𝟙 B, f, hf⟩ :=
  rfl

/-- A coalgebra morphism `n : B₁ ⟶ B₂` intertwining `f₁` and `f₂` induces a morphism `(n, n)`
between the corresponding autonomous control coalgebras. -/
@[expose, implicit_reducible, simps]
def autonomousHom {B₁ B₂ : C} {f₁ : B₁ ⟶ F.obj B₁} {f₂ : B₂ ⟶ F.obj B₂}
    (hf₁ : f₁ ≫ π.app B₁ = 𝟙 B₁) (hf₂ : f₂ ≫ π.app B₂ = 𝟙 B₂)
    (n : B₁ ⟶ B₂) (hn : f₁ ≫ F.map n = n ≫ f₂) :
    ofAutonomous B₁ f₁ hf₁ ⟶ ofAutonomous B₂ f₂ hf₂ where
  baseMap := n
  bundleMap := n
  comm_proj := by
    change n ≫ 𝟙 B₂ = 𝟙 B₁ ≫ n
    rw [Category.comp_id, Category.id_comp]
  comm_dyn := hn.symm

/-- Definitional characterization of `ControlCoalgebra.autonomousHom`. -/
lemma autonomousHom_def {B₁ B₂ : C} {f₁ : B₁ ⟶ F.obj B₁} {f₂ : B₂ ⟶ F.obj B₂}
    (hf₁ : f₁ ≫ π.app B₁ = 𝟙 B₁) (hf₂ : f₂ ≫ π.app B₂ = 𝟙 B₂)
    (n : B₁ ⟶ B₂) (hn : f₁ ≫ F.map n = n ≫ f₂) :
    (autonomousHom hf₁ hf₂ n hn).baseMap = n ∧ (autonomousHom hf₁ hf₂ n hn).bundleMap = n :=
  ⟨rfl, rfl⟩

/-- View a morphism `f : B ⟶ F.obj B` as a standard Mathlib `Endofunctor.Coalgebra F`. -/
@[expose, simps]
def toEndofunctorCoalgebra (B : C) (f : B ⟶ F.obj B) : Endofunctor.Coalgebra F where
  V := B
  str := f

/-- Definitional characterization of `ControlCoalgebra.toEndofunctorCoalgebra`. -/
lemma toEndofunctorCoalgebra_def (B : C) (f : B ⟶ F.obj B) :
    toEndofunctorCoalgebra B f = { V := B, str := f } :=
  rfl

/-- A feedback controller for a control coalgebra `P` is a section `k : P.base ⟶ P.bundle` of the
control bundle projection `P.proj`, i.e., `k ≫ P.proj = 𝟙 P.base`. -/
@[expose]
def IsFeedback (P : ControlCoalgebra F π) (k : P.base ⟶ P.bundle) : Prop :=
  k ≫ P.proj = 𝟙 P.base

/-- Definitional characterization of `ControlCoalgebra.IsFeedback`. -/
lemma isFeedback_def (P : ControlCoalgebra F π) (k : P.base ⟶ P.bundle) :
    P.IsFeedback k = (k ≫ P.proj = 𝟙 P.base) :=
  rfl

/-- Section characterization of `ControlCoalgebra.IsFeedback`. -/
@[grind =]
lemma isFeedback_iff {P : ControlCoalgebra F π} {k : P.base ⟶ P.bundle} :
    P.IsFeedback k ↔ k ≫ P.proj = 𝟙 P.base :=
  Iff.rfl

/-- The closed-loop dynamics `k ≫ P.dyn : P.base ⟶ F.obj P.base` induced by a morphism
`k : P.base ⟶ P.bundle`. -/
@[expose]
def closedLoopDyn (P : ControlCoalgebra F π) (k : P.base ⟶ P.bundle) : P.base ⟶ F.obj P.base :=
  k ≫ P.dyn

/-- Definitional characterization of `ControlCoalgebra.closedLoopDyn`. -/
lemma closedLoopDyn_def (P : ControlCoalgebra F π) (k : P.base ⟶ P.bundle) :
    P.closedLoopDyn k = k ≫ P.dyn :=
  rfl

/-- When `k` is a feedback controller for `P`, the closed-loop dynamics `P.closedLoopDyn k` is a
section of `π.app P.base`. -/
@[reassoc]
lemma closedLoopDyn_proj {P : ControlCoalgebra F π} {k : P.base ⟶ P.bundle}
    (hk : P.IsFeedback k) : P.closedLoopDyn k ≫ π.app P.base = 𝟙 P.base := by
  rw [closedLoopDyn_def, Category.assoc, P.proj_eq, isFeedback_iff.mp hk]

/-- The closed-loop autonomous control coalgebra on `P.base` obtained by closing `P` with a
feedback controller `k`. -/
@[expose, implicit_reducible, simps!]
def closedLoop (P : ControlCoalgebra F π) (k : P.base ⟶ P.bundle) (hk : P.IsFeedback k) :
    ControlCoalgebra F π :=
  ofAutonomous P.base (P.closedLoopDyn k) (P.closedLoopDyn_proj hk)

/-- Definitional characterization of `ControlCoalgebra.closedLoop`. -/
lemma closedLoop_def (P : ControlCoalgebra F π) (k : P.base ⟶ P.bundle) (hk : P.IsFeedback k) :
    P.closedLoop k hk = ofAutonomous P.base (P.closedLoopDyn k) (P.closedLoopDyn_proj hk) :=
  rfl

/-- The canonical inclusion morphism `(𝟙 P.base, k) : P.closedLoop k hk ⟶ P` embedding the
closed-loop autonomous system into the open-loop control coalgebra `P`. -/
@[expose, simps]
def closedLoopIncl (P : ControlCoalgebra F π) (k : P.base ⟶ P.bundle) (hk : P.IsFeedback k) :
    P.closedLoop k hk ⟶ P where
  baseMap := 𝟙 P.base
  bundleMap := k
  comm_proj := by
    change k ≫ P.proj = 𝟙 P.base ≫ 𝟙 P.base
    rw [Category.id_comp, isFeedback_iff.mp hk]
  comm_dyn := by
    change k ≫ P.dyn = P.closedLoopDyn k ≫ F.map (𝟙 P.base)
    rw [F.map_id, Category.comp_id, closedLoopDyn_def]

/-- Definitional characterization of `ControlCoalgebra.closedLoopIncl`. -/
lemma closedLoopIncl_def (P : ControlCoalgebra F π) (k : P.base ⟶ P.bundle) (hk : P.IsFeedback k) :
    (P.closedLoopIncl k hk).baseMap = 𝟙 P.base ∧ (P.closedLoopIncl k hk).bundleMap = k :=
  ⟨rfl, rfl⟩

end AutonomousAndFeedback

section Pullback

variable {C : Type u} [Category.{v} C] {F : C ⥤ C} {π : F ⟶ 𝟭 C}
variable {P₁ P₂ M : ControlCoalgebra F π} (φ₁ : P₁ ⟶ M) (φ₂ : P₂ ⟶ M)
variable {B E : C} {p₁B : B ⟶ P₁.base} {p₂B : B ⟶ P₂.base}
variable {p₁E : E ⟶ P₁.bundle} {p₂E : E ⟶ P₂.bundle}

/-- Induced dynamics `E ⟶ F.obj B` on the pullback bundle `E` of a cospan `P₁ ⟶ M ← P₂` when `F`
preserves the state-space pullback `B`. -/
@[expose]
noncomputable def pullbackDyn
    (hFB : IsPullback (F.map p₁B) (F.map p₂B) (F.map φ₁.baseMap) (F.map φ₂.baseMap))
    (hE : IsPullback p₁E p₂E φ₁.bundleMap φ₂.bundleMap) : E ⟶ F.obj B :=
  hFB.lift (p₁E ≫ P₁.dyn) (p₂E ≫ P₂.dyn) (by
    rw [Category.assoc, ← φ₁.comm_dyn, ← Category.assoc, hE.w, Category.assoc, φ₂.comm_dyn,
      Category.assoc])

/-- Definitional characterization of `ControlCoalgebra.pullbackDyn`. -/
lemma pullbackDyn_def
    (hFB : IsPullback (F.map p₁B) (F.map p₂B) (F.map φ₁.baseMap) (F.map φ₂.baseMap))
    (hE : IsPullback p₁E p₂E φ₁.bundleMap φ₂.bundleMap) :
    pullbackDyn φ₁ φ₂ hFB hE =
      hFB.lift (p₁E ≫ P₁.dyn) (p₂E ≫ P₂.dyn) (by
        rw [Category.assoc, ← φ₁.comm_dyn, ← Category.assoc, hE.w, Category.assoc, φ₂.comm_dyn,
          Category.assoc]) :=
  rfl

/-- First projection law for `ControlCoalgebra.pullbackDyn`. -/
@[reassoc (attr := simp)]
lemma pullbackDyn_fst
    (hFB : IsPullback (F.map p₁B) (F.map p₂B) (F.map φ₁.baseMap) (F.map φ₂.baseMap))
    (hE : IsPullback p₁E p₂E φ₁.bundleMap φ₂.bundleMap) :
    pullbackDyn φ₁ φ₂ hFB hE ≫ F.map p₁B = p₁E ≫ P₁.dyn :=
  hFB.lift_fst _ _ _

/-- Second projection law for `ControlCoalgebra.pullbackDyn`. -/
@[reassoc (attr := simp)]
lemma pullbackDyn_snd
    (hFB : IsPullback (F.map p₁B) (F.map p₂B) (F.map φ₁.baseMap) (F.map φ₂.baseMap))
    (hE : IsPullback p₁E p₂E φ₁.bundleMap φ₂.bundleMap) :
    pullbackDyn φ₁ φ₂ hFB hE ≫ F.map p₂B = p₂E ≫ P₂.dyn :=
  hFB.lift_snd _ _ _

/-- Induced bundle projection `E ⟶ B` on the pullback of a cospan `P₁ ⟶ M ← P₂`, defined as
`pullbackDyn ≫ π.app B`. -/
@[expose]
noncomputable def pullbackProj
    (hFB : IsPullback (F.map p₁B) (F.map p₂B) (F.map φ₁.baseMap) (F.map φ₂.baseMap))
    (hE : IsPullback p₁E p₂E φ₁.bundleMap φ₂.bundleMap) : E ⟶ B :=
  pullbackDyn φ₁ φ₂ hFB hE ≫ π.app B

/-- Definitional characterization of `ControlCoalgebra.pullbackProj`. -/
lemma pullbackProj_def
    (hFB : IsPullback (F.map p₁B) (F.map p₂B) (F.map φ₁.baseMap) (F.map φ₂.baseMap))
    (hE : IsPullback p₁E p₂E φ₁.bundleMap φ₂.bundleMap) :
    pullbackProj φ₁ φ₂ hFB hE = pullbackDyn φ₁ φ₂ hFB hE ≫ π.app B :=
  rfl

/-- First projection compatibility for `ControlCoalgebra.pullbackProj`. -/
@[reassoc (attr := simp)]
lemma pullbackProj_fst
    (hFB : IsPullback (F.map p₁B) (F.map p₂B) (F.map φ₁.baseMap) (F.map φ₂.baseMap))
    (hE : IsPullback p₁E p₂E φ₁.bundleMap φ₂.bundleMap) :
    pullbackProj φ₁ φ₂ hFB hE ≫ p₁B = p₁E ≫ P₁.proj := by
  have hnat : π.app B ≫ p₁B = F.map p₁B ≫ π.app P₁.base := (π.naturality p₁B).symm
  rw [pullbackProj_def, Category.assoc, hnat, ← Category.assoc, pullbackDyn_fst, Category.assoc,
    P₁.proj_eq]

/-- Second projection compatibility for `ControlCoalgebra.pullbackProj`. -/
@[reassoc (attr := simp)]
lemma pullbackProj_snd
    (hFB : IsPullback (F.map p₁B) (F.map p₂B) (F.map φ₁.baseMap) (F.map φ₂.baseMap))
    (hE : IsPullback p₁E p₂E φ₁.bundleMap φ₂.bundleMap) :
    pullbackProj φ₁ φ₂ hFB hE ≫ p₂B = p₂E ≫ P₂.proj := by
  have hnat : π.app B ≫ p₂B = F.map p₂B ≫ π.app P₂.base := (π.naturality p₂B).symm
  rw [pullbackProj_def, Category.assoc, hnat, ← Category.assoc, pullbackDyn_snd, Category.assoc,
    P₂.proj_eq]

/-- The composed control coalgebra `P₁ ×_M P₂` over state space `B` and control bundle `E` induced
by a cospan `φ₁ : P₁ ⟶ M`, `φ₂ : P₂ ⟶ M` whose state pullback is preserved by `F`. -/
@[expose, implicit_reducible, simps]
noncomputable def pullbackObj
    (hB : IsPullback p₁B p₂B φ₁.baseMap φ₂.baseMap)
    (hFB : IsPullback (F.map p₁B) (F.map p₂B) (F.map φ₁.baseMap) (F.map φ₂.baseMap))
    (hE : IsPullback p₁E p₂E φ₁.bundleMap φ₂.bundleMap) : ControlCoalgebra F π where
  base := B
  bundle := E
  proj := pullbackProj φ₁ φ₂ hFB hE
  dyn := pullbackDyn φ₁ φ₂ hFB hE
  proj_eq := hB.hom_ext
    (by
      have hnat : π.app B ≫ p₁B = F.map p₁B ≫ π.app P₁.base := (π.naturality p₁B).symm
      rw [Category.assoc, hnat, ← Category.assoc, pullbackDyn_fst, Category.assoc, P₁.proj_eq,
        pullbackProj_fst])
    (by
      have hnat : π.app B ≫ p₂B = F.map p₂B ≫ π.app P₂.base := (π.naturality p₂B).symm
      rw [Category.assoc, hnat, ← Category.assoc, pullbackDyn_snd, Category.assoc, P₂.proj_eq,
        pullbackProj_snd])

/-- Definitional characterization of `ControlCoalgebra.pullbackObj` in terms of `pullbackProj` and
`pullbackDyn`. -/
lemma pullbackObj_def
    (hB : IsPullback p₁B p₂B φ₁.baseMap φ₂.baseMap)
    (hFB : IsPullback (F.map p₁B) (F.map p₂B) (F.map φ₁.baseMap) (F.map φ₂.baseMap))
    (hE : IsPullback p₁E p₂E φ₁.bundleMap φ₂.bundleMap) :
    pullbackObj φ₁ φ₂ hB hFB hE =
      ⟨B, E, pullbackProj φ₁ φ₂ hFB hE, pullbackDyn φ₁ φ₂ hFB hE, rfl⟩ :=
  rfl

/-- First projection morphism `pullbackObj ⟶ P₁` in `ControlCoalgebra F π`. -/
@[expose, simps]
noncomputable def pullbackFst
    (hB : IsPullback p₁B p₂B φ₁.baseMap φ₂.baseMap)
    (hFB : IsPullback (F.map p₁B) (F.map p₂B) (F.map φ₁.baseMap) (F.map φ₂.baseMap))
    (hE : IsPullback p₁E p₂E φ₁.bundleMap φ₂.bundleMap) :
    pullbackObj φ₁ φ₂ hB hFB hE ⟶ P₁ where
  baseMap := p₁B
  bundleMap := p₁E
  comm_proj := (pullbackProj_fst φ₁ φ₂ hFB hE).symm
  comm_dyn := (pullbackDyn_fst φ₁ φ₂ hFB hE).symm

/-- Second projection morphism `pullbackObj ⟶ P₂` in `ControlCoalgebra F π`. -/
@[expose, simps]
noncomputable def pullbackSnd
    (hB : IsPullback p₁B p₂B φ₁.baseMap φ₂.baseMap)
    (hFB : IsPullback (F.map p₁B) (F.map p₂B) (F.map φ₁.baseMap) (F.map φ₂.baseMap))
    (hE : IsPullback p₁E p₂E φ₁.bundleMap φ₂.bundleMap) :
    pullbackObj φ₁ φ₂ hB hFB hE ⟶ P₂ where
  baseMap := p₂B
  bundleMap := p₂E
  comm_proj := (pullbackProj_snd φ₁ φ₂ hFB hE).symm
  comm_dyn := (pullbackDyn_snd φ₁ φ₂ hFB hE).symm

/-- Uniqueness of the composed control coalgebra structure on `(B, E)`: any control coalgebra `P`
with `P.base = B` and `P.bundle = E` for which `(p₁B, p₁E)` and `(p₂B, p₂E)` intertwine the
subsystem dynamics must coincide with `pullbackObj φ₁ φ₂ hB hFB hE`. -/
theorem pullbackObj_unique
    (hB : IsPullback p₁B p₂B φ₁.baseMap φ₂.baseMap)
    (hFB : IsPullback (F.map p₁B) (F.map p₂B) (F.map φ₁.baseMap) (F.map φ₂.baseMap))
    (hE : IsPullback p₁E p₂E φ₁.bundleMap φ₂.bundleMap)
    (P : ControlCoalgebra F π) (hbase : P.base = B) (hbundle : P.bundle = E)
    (hdyn₁ : eqToHom hbundle.symm ≫ P.dyn ≫ F.map (eqToHom hbase ≫ p₁B) = p₁E ≫ P₁.dyn)
    (hdyn₂ : eqToHom hbundle.symm ≫ P.dyn ≫ F.map (eqToHom hbase ≫ p₂B) = p₂E ≫ P₂.dyn) :
    P = pullbackObj φ₁ φ₂ hB hFB hE := by
  rw [pullbackObj_def]
  cases P with
  | mk baseP bundleP projP dynP hprojP =>
    dsimp at hbase hbundle hdyn₁ hdyn₂
    subst hbase hbundle
    simp only [eqToHom_refl, Category.id_comp] at hdyn₁ hdyn₂
    have hdyn : dynP = pullbackDyn φ₁ φ₂ hFB hE :=
      hFB.hom_ext (hdyn₁.trans (pullbackDyn_fst φ₁ φ₂ hFB hE).symm)
        (hdyn₂.trans (pullbackDyn_snd φ₁ φ₂ hFB hE).symm)
    subst hdyn
    subst hprojP
    rfl

/-- Given a cospan `φ₁ : P₁ ⟶ M`, `φ₂ : P₂ ⟶ M` in `ControlCoalgebra F π`, if `hB` is a pullback
of state spaces preserved by `F` (`hFB`) and `hE` is a pullback of control bundles, then
`pullbackObj φ₁ φ₂ hB hFB hE` with `pullbackFst` and `pullbackSnd` is a pullback square in
`ControlCoalgebra F π`. -/
theorem isPullback_pullbackObj
    (hB : IsPullback p₁B p₂B φ₁.baseMap φ₂.baseMap)
    (hFB : IsPullback (F.map p₁B) (F.map p₂B) (F.map φ₁.baseMap) (F.map φ₂.baseMap))
    (hE : IsPullback p₁E p₂E φ₁.bundleMap φ₂.bundleMap) :
    IsPullback (pullbackFst φ₁ φ₂ hB hFB hE) (pullbackSnd φ₁ φ₂ hB hFB hE) φ₁ φ₂ := by
  have hw : pullbackFst φ₁ φ₂ hB hFB hE ≫ φ₁ = pullbackSnd φ₁ φ₂ hB hFB hE ≫ φ₂ :=
    hom_ext hB.w hE.w
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw (fun s ↦
    have hsB : s.fst.baseMap ≫ φ₁.baseMap = s.snd.baseMap ≫ φ₂.baseMap :=
      (comp_baseMap s.fst φ₁).symm.trans
        ((congrArg Hom.baseMap s.condition).trans (comp_baseMap s.snd φ₂))
    have hsE : s.fst.bundleMap ≫ φ₁.bundleMap = s.snd.bundleMap ≫ φ₂.bundleMap :=
      (comp_bundleMap s.fst φ₁).symm.trans
        ((congrArg Hom.bundleMap s.condition).trans (comp_bundleMap s.snd φ₂))
    { baseMap := hB.lift s.fst.baseMap s.snd.baseMap hsB
      bundleMap := hE.lift s.fst.bundleMap s.snd.bundleMap hsE
      comm_proj := hB.hom_ext
        (by rw [Category.assoc, pullbackObj_proj, pullbackProj_fst,
          IsPullback.lift_fst_assoc, s.fst.comm_proj, Category.assoc, IsPullback.lift_fst])
        (by rw [Category.assoc, pullbackObj_proj, pullbackProj_snd,
          IsPullback.lift_snd_assoc, s.snd.comm_proj, Category.assoc, IsPullback.lift_snd])
      comm_dyn := hFB.hom_ext
        (by rw [Category.assoc, pullbackObj_dyn, pullbackDyn_fst, IsPullback.lift_fst_assoc,
          s.fst.comm_dyn, Category.assoc, ← F.map_comp, IsPullback.lift_fst])
        (by rw [Category.assoc, pullbackObj_dyn, pullbackDyn_snd, IsPullback.lift_snd_assoc,
          s.snd.comm_dyn, Category.assoc, ← F.map_comp, IsPullback.lift_snd]) }) ?_ ?_ ?_)
  · intro s
    exact hom_ext (hB.lift_fst _ _ _) (hE.lift_fst _ _ _)
  · intro s
    exact hom_ext (hB.lift_snd _ _ _) (hE.lift_snd _ _ _)
  · intro s m hm₁ hm₂
    exact hom_ext
      (hB.hom_ext ((congrArg Hom.baseMap hm₁).trans (hB.lift_fst _ _ _).symm)
        ((congrArg Hom.baseMap hm₂).trans (hB.lift_snd _ _ _).symm))
      (hE.hom_ext ((congrArg Hom.bundleMap hm₁).trans (hE.lift_fst _ _ _).symm)
        ((congrArg Hom.bundleMap hm₂).trans (hE.lift_snd _ _ _).symm))

end Pullback

section AutonomousPullback

variable {C : Type u} [Category.{v} C] {F : C ⥤ C} {π : F ⟶ 𝟭 C}
variable {R₁ R₂ R₀ R : C}
variable {σ₁ : R₁ ⟶ F.obj R₁} {σ₂ : R₂ ⟶ F.obj R₂} {σ₀ : R₀ ⟶ F.obj R₀}
variable {n₁ : R₁ ⟶ R₀} {n₂ : R₂ ⟶ R₀}
variable {p₁R : R ⟶ R₁} {p₂R : R ⟶ R₂}

/-- Induced autonomous dynamics `R ⟶ F.obj R` on the pullback `R = R₁ ×_{R₀} R₂` of two autonomous
systems over a mediator `R₀` when `F` preserves the pullback `hR`. -/
@[expose]
noncomputable def autonomousPullbackDyn
    (hn₁ : σ₁ ≫ F.map n₁ = n₁ ≫ σ₀) (hn₂ : σ₂ ≫ F.map n₂ = n₂ ≫ σ₀)
    (hR : IsPullback p₁R p₂R n₁ n₂)
    (hFR : IsPullback (F.map p₁R) (F.map p₂R) (F.map n₁) (F.map n₂)) : R ⟶ F.obj R :=
  hFR.lift (p₁R ≫ σ₁) (p₂R ≫ σ₂) (by
    rw [Category.assoc, hn₁, ← Category.assoc, hR.w, Category.assoc, ← hn₂, Category.assoc])

/-- Definitional characterization of `ControlCoalgebra.autonomousPullbackDyn`. -/
lemma autonomousPullbackDyn_def
    (hn₁ : σ₁ ≫ F.map n₁ = n₁ ≫ σ₀) (hn₂ : σ₂ ≫ F.map n₂ = n₂ ≫ σ₀)
    (hR : IsPullback p₁R p₂R n₁ n₂)
    (hFR : IsPullback (F.map p₁R) (F.map p₂R) (F.map n₁) (F.map n₂)) :
    autonomousPullbackDyn hn₁ hn₂ hR hFR =
      hFR.lift (p₁R ≫ σ₁) (p₂R ≫ σ₂) (by
        rw [Category.assoc, hn₁, ← Category.assoc, hR.w, Category.assoc, ← hn₂, Category.assoc]) :=
  rfl

/-- First projection law for `ControlCoalgebra.autonomousPullbackDyn`. -/
@[reassoc (attr := simp)]
lemma autonomousPullbackDyn_fst
    (hn₁ : σ₁ ≫ F.map n₁ = n₁ ≫ σ₀) (hn₂ : σ₂ ≫ F.map n₂ = n₂ ≫ σ₀)
    (hR : IsPullback p₁R p₂R n₁ n₂)
    (hFR : IsPullback (F.map p₁R) (F.map p₂R) (F.map n₁) (F.map n₂)) :
    autonomousPullbackDyn hn₁ hn₂ hR hFR ≫ F.map p₁R = p₁R ≫ σ₁ :=
  hFR.lift_fst _ _ _

/-- Second projection law for `ControlCoalgebra.autonomousPullbackDyn`. -/
@[reassoc (attr := simp)]
lemma autonomousPullbackDyn_snd
    (hn₁ : σ₁ ≫ F.map n₁ = n₁ ≫ σ₀) (hn₂ : σ₂ ≫ F.map n₂ = n₂ ≫ σ₀)
    (hR : IsPullback p₁R p₂R n₁ n₂)
    (hFR : IsPullback (F.map p₁R) (F.map p₂R) (F.map n₁) (F.map n₂)) :
    autonomousPullbackDyn hn₁ hn₂ hR hFR ≫ F.map p₂R = p₂R ≫ σ₂ :=
  hFR.lift_snd _ _ _

/-- The induced dynamics `autonomousPullbackDyn` is automatically a section of `π.app R`. -/
@[reassoc (attr := simp)]
lemma autonomousPullbackDyn_proj
    (hσ₁ : σ₁ ≫ π.app R₁ = 𝟙 R₁) (hσ₂ : σ₂ ≫ π.app R₂ = 𝟙 R₂)
    (hn₁ : σ₁ ≫ F.map n₁ = n₁ ≫ σ₀) (hn₂ : σ₂ ≫ F.map n₂ = n₂ ≫ σ₀)
    (hR : IsPullback p₁R p₂R n₁ n₂)
    (hFR : IsPullback (F.map p₁R) (F.map p₂R) (F.map n₁) (F.map n₂)) :
    autonomousPullbackDyn hn₁ hn₂ hR hFR ≫ π.app R = 𝟙 R := by
  refine hR.hom_ext ?_ ?_
  · have hnat : π.app R ≫ p₁R = F.map p₁R ≫ π.app R₁ := (π.naturality p₁R).symm
    rw [Category.id_comp, Category.assoc, hnat, ← Category.assoc, autonomousPullbackDyn_fst,
      Category.assoc, hσ₁, Category.comp_id]
  · have hnat : π.app R ≫ p₂R = F.map p₂R ≫ π.app R₂ := (π.naturality p₂R).symm
    rw [Category.id_comp, Category.assoc, hnat, ← Category.assoc, autonomousPullbackDyn_snd,
      Category.assoc, hσ₂, Category.comp_id]

/-- The autonomous pullback control coalgebra `(R, autonomousPullbackDyn)` of two autonomous target
systems `(R₁, σ₁)` and `(R₂, σ₂)` over `(R₀, σ₀)`. -/
@[expose, implicit_reducible, simps!]
noncomputable def autonomousPullback
    (hσ₁ : σ₁ ≫ π.app R₁ = 𝟙 R₁) (hσ₂ : σ₂ ≫ π.app R₂ = 𝟙 R₂)
    (hn₁ : σ₁ ≫ F.map n₁ = n₁ ≫ σ₀) (hn₂ : σ₂ ≫ F.map n₂ = n₂ ≫ σ₀)
    (hR : IsPullback p₁R p₂R n₁ n₂)
    (hFR : IsPullback (F.map p₁R) (F.map p₂R) (F.map n₁) (F.map n₂)) : ControlCoalgebra F π :=
  ofAutonomous R (autonomousPullbackDyn hn₁ hn₂ hR hFR)
    (autonomousPullbackDyn_proj hσ₁ hσ₂ hn₁ hn₂ hR hFR)

/-- Definitional characterization of `ControlCoalgebra.autonomousPullback`. -/
lemma autonomousPullback_def
    (hσ₁ : σ₁ ≫ π.app R₁ = 𝟙 R₁) (hσ₂ : σ₂ ≫ π.app R₂ = 𝟙 R₂)
    (hn₁ : σ₁ ≫ F.map n₁ = n₁ ≫ σ₀) (hn₂ : σ₂ ≫ F.map n₂ = n₂ ≫ σ₀)
    (hR : IsPullback p₁R p₂R n₁ n₂)
    (hFR : IsPullback (F.map p₁R) (F.map p₂R) (F.map n₁) (F.map n₂)) :
    autonomousPullback hσ₁ hσ₂ hn₁ hn₂ hR hFR =
      ofAutonomous R (autonomousPullbackDyn hn₁ hn₂ hR hFR)
        (autonomousPullbackDyn_proj hσ₁ hσ₂ hn₁ hn₂ hR hFR) :=
  rfl

/-- First strict autonomous projection `autonomousPullback ⟶ ofAutonomous R₁ σ₁ hσ₁`. -/
@[expose, simps!]
noncomputable def autonomousPullbackFst
    (hσ₁ : σ₁ ≫ π.app R₁ = 𝟙 R₁) (hσ₂ : σ₂ ≫ π.app R₂ = 𝟙 R₂)
    (hn₁ : σ₁ ≫ F.map n₁ = n₁ ≫ σ₀) (hn₂ : σ₂ ≫ F.map n₂ = n₂ ≫ σ₀)
    (hR : IsPullback p₁R p₂R n₁ n₂)
    (hFR : IsPullback (F.map p₁R) (F.map p₂R) (F.map n₁) (F.map n₂)) :
    autonomousPullback hσ₁ hσ₂ hn₁ hn₂ hR hFR ⟶ ofAutonomous R₁ σ₁ hσ₁ :=
  autonomousHom (autonomousPullbackDyn_proj hσ₁ hσ₂ hn₁ hn₂ hR hFR) hσ₁ p₁R
    (autonomousPullbackDyn_fst hn₁ hn₂ hR hFR)

/-- Second strict autonomous projection `autonomousPullback ⟶ ofAutonomous R₂ σ₂ hσ₂`. -/
@[expose, simps!]
noncomputable def autonomousPullbackSnd
    (hσ₁ : σ₁ ≫ π.app R₁ = 𝟙 R₁) (hσ₂ : σ₂ ≫ π.app R₂ = 𝟙 R₂)
    (hn₁ : σ₁ ≫ F.map n₁ = n₁ ≫ σ₀) (hn₂ : σ₂ ≫ F.map n₂ = n₂ ≫ σ₀)
    (hR : IsPullback p₁R p₂R n₁ n₂)
    (hFR : IsPullback (F.map p₁R) (F.map p₂R) (F.map n₁) (F.map n₂)) :
    autonomousPullback hσ₁ hσ₂ hn₁ hn₂ hR hFR ⟶ ofAutonomous R₂ σ₂ hσ₂ :=
  autonomousHom (autonomousPullbackDyn_proj hσ₁ hσ₂ hn₁ hn₂ hR hFR) hσ₂ p₂R
    (autonomousPullbackDyn_snd hn₁ hn₂ hR hFR)

/-- The autonomous pullback `(R, autonomousPullbackDyn)` is the categorical pullback of the cospan
of autonomous systems `ofAutonomous R₁ σ₁ hσ₁ ⟶ ofAutonomous R₀ σ₀ hσ₀ ← ofAutonomous R₂ σ₂ hσ₂` in
`ControlCoalgebra F π`. -/
theorem isPullback_autonomousPullback
    (hσ₁ : σ₁ ≫ π.app R₁ = 𝟙 R₁) (hσ₂ : σ₂ ≫ π.app R₂ = 𝟙 R₂) (hσ₀ : σ₀ ≫ π.app R₀ = 𝟙 R₀)
    (hn₁ : σ₁ ≫ F.map n₁ = n₁ ≫ σ₀) (hn₂ : σ₂ ≫ F.map n₂ = n₂ ≫ σ₀)
    (hR : IsPullback p₁R p₂R n₁ n₂)
    (hFR : IsPullback (F.map p₁R) (F.map p₂R) (F.map n₁) (F.map n₂)) :
    IsPullback (autonomousPullbackFst hσ₁ hσ₂ hn₁ hn₂ hR hFR)
      (autonomousPullbackSnd hσ₁ hσ₂ hn₁ hn₂ hR hFR)
      (autonomousHom hσ₁ hσ₀ n₁ hn₁) (autonomousHom hσ₂ hσ₀ n₂ hn₂) := by
  let φ₁ := autonomousHom hσ₁ hσ₀ n₁ hn₁
  let φ₂ := autonomousHom hσ₂ hσ₀ n₂ hn₂
  have hw : autonomousPullbackFst hσ₁ hσ₂ hn₁ hn₂ hR hFR ≫ φ₁ =
      autonomousPullbackSnd hσ₁ hσ₂ hn₁ hn₂ hR hFR ≫ φ₂ := hom_ext hR.w hR.w
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw (fun s ↦
    have hsB : s.fst.baseMap ≫ n₁ = s.snd.baseMap ≫ n₂ :=
      (comp_baseMap s.fst φ₁).symm.trans
        ((congrArg Hom.baseMap s.condition).trans (comp_baseMap s.snd φ₂))
    have hsE : s.fst.bundleMap ≫ n₁ = s.snd.bundleMap ≫ n₂ :=
      (comp_bundleMap s.fst φ₁).symm.trans
        ((congrArg Hom.bundleMap s.condition).trans (comp_bundleMap s.snd φ₂))
    { baseMap := hR.lift s.fst.baseMap s.snd.baseMap hsB
      bundleMap := hR.lift s.fst.bundleMap s.snd.bundleMap hsE
      comm_proj := hR.hom_ext
        (by
          have h1 := s.fst.comm_proj; dsimp at h1 ⊢
          rw [Category.comp_id] at h1 ⊢
          rw [IsPullback.lift_fst, Category.assoc, hR.lift_fst, h1])
        (by
          have h2 := s.snd.comm_proj; dsimp at h2 ⊢
          rw [Category.comp_id] at h2 ⊢
          rw [IsPullback.lift_snd, Category.assoc, hR.lift_snd, h2])
      comm_dyn := hFR.hom_ext
        (by
          have hd1 : s.fst.bundleMap ≫ σ₁ = s.pt.dyn ≫ F.map s.fst.baseMap := s.fst.comm_dyn
          dsimp
          rw [Category.assoc, autonomousPullbackDyn_fst, IsPullback.lift_fst_assoc, hd1,
            Category.assoc, ← F.map_comp, IsPullback.lift_fst])
        (by
          have hd2 : s.snd.bundleMap ≫ σ₂ = s.pt.dyn ≫ F.map s.snd.baseMap := s.snd.comm_dyn
          dsimp
          rw [Category.assoc, autonomousPullbackDyn_snd, IsPullback.lift_snd_assoc, hd2,
            Category.assoc, ← F.map_comp, IsPullback.lift_snd]) })
    (fun _ ↦ hom_ext (hR.lift_fst _ _ _) (hR.lift_fst _ _ _))
    (fun _ ↦ hom_ext (hR.lift_snd _ _ _) (hR.lift_snd _ _ _))
    (fun _ _ hm₁ hm₂ ↦ hom_ext
      (hR.hom_ext ((congrArg Hom.baseMap hm₁).trans (hR.lift_fst _ _ _).symm)
        ((congrArg Hom.baseMap hm₂).trans (hR.lift_snd _ _ _).symm))
      (hR.hom_ext ((congrArg Hom.bundleMap hm₁).trans (hR.lift_fst _ _ _).symm)
        ((congrArg Hom.bundleMap hm₂).trans (hR.lift_snd _ _ _).symm))))

end AutonomousPullback

section GeneralLimits

variable {C : Type u} [Category.{v} C] {F : C ⥤ C} {π : F ⟶ 𝟭 C}
variable {J : Type w'} [Category.{w} J] (D : J ⥤ ControlCoalgebra F π)

/-- Cone on `(D ⋙ forgetBase F π) ⋙ F` with vertex `cE.pt` induced by the bundle cone legs
`cE.π.app j ≫ (D.obj j).dyn`. -/
@[expose, implicit_reducible, simps]
def limitDynCone (cE : Cone (D ⋙ forgetBundle F π)) : Cone ((D ⋙ forgetBase F π) ⋙ F) where
  pt := cE.pt
  π :=
    { app := fun j ↦ cE.π.app j ≫ (D.obj j).dyn
      naturality := fun j j' u ↦ by
        dsimp
        rw [Category.id_comp, Category.assoc, ← (D.map u).comm_dyn, ← Category.assoc]
        exact congrArg (· ≫ (D.obj j').dyn) (cE.w u).symm }

/-- Induced dynamics `cE.pt ⟶ F.obj cB.pt` on the vertex of a bundle limit cone `cE` when `F`
preserves the state-space limit cone `cB`. -/
@[expose]
noncomputable def limitDyn {cB : Cone (D ⋙ forgetBase F π)} (hcFB : IsLimit (F.mapCone cB))
    (cE : Cone (D ⋙ forgetBundle F π)) : cE.pt ⟶ F.obj cB.pt :=
  hcFB.lift (limitDynCone D cE)

/-- Definitional characterization of `ControlCoalgebra.limitDyn`. -/
lemma limitDyn_def {cB : Cone (D ⋙ forgetBase F π)} (hcFB : IsLimit (F.mapCone cB))
    (cE : Cone (D ⋙ forgetBundle F π)) :
    limitDyn D hcFB cE = hcFB.lift (limitDynCone D cE) :=
  rfl

/-- Cone leg compatibility for `ControlCoalgebra.limitDyn`. -/
@[reassoc (attr := simp)]
lemma limitDyn_π {cB : Cone (D ⋙ forgetBase F π)} (hcFB : IsLimit (F.mapCone cB))
    (cE : Cone (D ⋙ forgetBundle F π)) (j : J) :
    limitDyn D hcFB cE ≫ F.map (cB.π.app j) = cE.π.app j ≫ (D.obj j).dyn :=
  hcFB.fac (limitDynCone D cE) j

/-- Induced bundle projection `cE.pt ⟶ cB.pt` for a diagram `D : J ⥤ ControlCoalgebra F π`,
defined as `limitDyn ≫ π.app cB.pt`. -/
@[expose]
noncomputable def limitProj {cB : Cone (D ⋙ forgetBase F π)} (hcFB : IsLimit (F.mapCone cB))
    (cE : Cone (D ⋙ forgetBundle F π)) : cE.pt ⟶ cB.pt :=
  limitDyn D hcFB cE ≫ π.app cB.pt

/-- Definitional characterization of `ControlCoalgebra.limitProj`. -/
lemma limitProj_def {cB : Cone (D ⋙ forgetBase F π)} (hcFB : IsLimit (F.mapCone cB))
    (cE : Cone (D ⋙ forgetBundle F π)) :
    limitProj D hcFB cE = limitDyn D hcFB cE ≫ π.app cB.pt :=
  rfl

/-- Cone leg compatibility for `ControlCoalgebra.limitProj`. -/
@[reassoc (attr := simp)]
lemma limitProj_π {cB : Cone (D ⋙ forgetBase F π)} (hcFB : IsLimit (F.mapCone cB))
    (cE : Cone (D ⋙ forgetBundle F π)) (j : J) :
    limitProj D hcFB cE ≫ cB.π.app j = cE.π.app j ≫ (D.obj j).proj := by
  have hnat : π.app cB.pt ≫ cB.π.app j = F.map (cB.π.app j) ≫ π.app (D.obj j).base :=
    (π.naturality (cB.π.app j)).symm
  rw [limitProj_def, Category.assoc, hnat, ← Category.assoc, limitDyn_π, Category.assoc,
    (D.obj j).proj_eq]

/-- Limit control coalgebra object constructed from a state-space limit cone `cB` preserved by `F`
and a control-bundle cone `cE`. -/
@[expose, implicit_reducible, simps]
noncomputable def limitObj {cB : Cone (D ⋙ forgetBase F π)} (hcFB : IsLimit (F.mapCone cB))
    (cE : Cone (D ⋙ forgetBundle F π)) : ControlCoalgebra F π where
  base := cB.pt
  bundle := cE.pt
  proj := limitProj D hcFB cE
  dyn := limitDyn D hcFB cE
  proj_eq := rfl

/-- Definitional characterization of `ControlCoalgebra.limitObj`. -/
lemma limitObj_def {cB : Cone (D ⋙ forgetBase F π)} (hcFB : IsLimit (F.mapCone cB))
    (cE : Cone (D ⋙ forgetBundle F π)) :
    limitObj D hcFB cE = ⟨cB.pt, cE.pt, limitProj D hcFB cE, limitDyn D hcFB cE, rfl⟩ :=
  rfl

/-- Uniqueness of the limit control coalgebra structure on `(cB.pt, cE.pt)`: any control coalgebra
`P` with `P.base = cB.pt` and `P.bundle = cE.pt` whose dynamics intertwines every cone leg `j : J`
coincides with `limitObj D hcFB cE`. -/
theorem limitObj_unique {cB : Cone (D ⋙ forgetBase F π)} (hcFB : IsLimit (F.mapCone cB))
    (cE : Cone (D ⋙ forgetBundle F π)) (P : ControlCoalgebra F π)
    (hbase : P.base = cB.pt) (hbundle : P.bundle = cE.pt)
    (hdyn : ∀ j : J,
      eqToHom hbundle.symm ≫ P.dyn ≫ F.map (eqToHom hbase ≫ cB.π.app j) =
        cE.π.app j ≫ (D.obj j).dyn) :
    P = limitObj D hcFB cE := by
  rw [limitObj_def]
  cases P with
  | mk baseP bundleP projP dynP hprojP =>
    dsimp at hbase hbundle hdyn
    subst hbase hbundle
    simp only [eqToHom_refl, Category.id_comp] at hdyn
    have hd : dynP = limitDyn D hcFB cE :=
      hcFB.hom_ext fun j ↦ (hdyn j).trans (limitDyn_π D hcFB cE j).symm
    subst hd
    subst hprojP
    rfl

/-- Limit cone over `D : J ⥤ ControlCoalgebra F π` with vertex `limitObj D hcFB cE`. -/
@[expose, implicit_reducible, simps]
noncomputable def limitCone {cB : Cone (D ⋙ forgetBase F π)} (hcFB : IsLimit (F.mapCone cB))
    (cE : Cone (D ⋙ forgetBundle F π)) : Cone D where
  pt := limitObj D hcFB cE
  π :=
    { app := fun j ↦
        { baseMap := cB.π.app j
          bundleMap := cE.π.app j
          comm_proj := (limitProj_π D hcFB cE j).symm
          comm_dyn := (limitDyn_π D hcFB cE j).symm }
      naturality := fun j j' u ↦ hom_ext (by simpa using (cB.w u).symm)
        (by simpa using (cE.w u).symm) }

/-- General limit creation in `ControlCoalgebra F π`: if `cB` is a limit cone for `D ⋙ forgetBase`
preserved by `F` (`hcFB`) and `cE` is a limit cone for `D ⋙ forgetBundle` (`hcE`), then
`limitCone D hcFB cE` is a limit cone for `D`. -/
noncomputable def isLimitLimitCone {cB : Cone (D ⋙ forgetBase F π)} (hcB : IsLimit cB)
    (hcFB : IsLimit (F.mapCone cB)) {cE : Cone (D ⋙ forgetBundle F π)} (hcE : IsLimit cE) :
    IsLimit (limitCone D hcFB cE) where
  lift s :=
    { baseMap := hcB.lift ((forgetBase F π).mapCone s)
      bundleMap := hcE.lift ((forgetBundle F π).mapCone s)
      comm_proj := hcB.hom_ext fun j ↦ by
        have hpj : (s.π.app j).bundleMap ≫ (D.obj j).proj = s.pt.proj ≫ (s.π.app j).baseMap :=
          (s.π.app j).comm_proj
        dsimp
        rw [Category.assoc, limitProj_π, IsLimit.fac_assoc, Functor.mapCone_π_app,
          forgetBundle_map, hpj, Category.assoc, IsLimit.fac, Functor.mapCone_π_app,
          forgetBase_map]
      comm_dyn := hcFB.hom_ext fun j ↦ by
        have hdj : (s.π.app j).bundleMap ≫ (D.obj j).dyn =
            s.pt.dyn ≫ F.map (s.π.app j).baseMap := (s.π.app j).comm_dyn
        dsimp
        rw [Category.assoc, limitDyn_π, IsLimit.fac_assoc, Functor.mapCone_π_app,
          forgetBundle_map, hdj, Category.assoc, ← F.map_comp, IsLimit.fac,
          Functor.mapCone_π_app, forgetBase_map] }
  fac s j := hom_ext (hcB.fac ((forgetBase F π).mapCone s) j)
    (hcE.fac ((forgetBundle F π).mapCone s) j)
  uniq s m hm := hom_ext
    (hcB.uniq ((forgetBase F π).mapCone s) m.baseMap fun j ↦ congrArg Hom.baseMap (hm j))
    (hcE.uniq ((forgetBundle F π).mapCone s) m.bundleMap fun j ↦ congrArg Hom.bundleMap (hm j))

end GeneralLimits

end ControlCoalgebra

end CategoryTheory

end PaperLib
