module

public import PaperLib.AlgebraicTopology.Cohomology.ModTwoRing
public import TauCeti.Topology.CategoryTheory.ActionGroupoid.Homotopy
public import TauCeti.Topology.CategoryTheory.Groupoid.Examples

/-!
# Topological Borel Quotient Functoriality, Sections, and Cohomology Pullback

For a topological monoid or group $G$ acting continuously on $X$, `TauCeti.fatClassifyingSpace
(ActionCategory G X)` models $B(G \ltimes X)$ over $B(\mathrm{SingleObj}\,G)$.

## Main declarations
- `TauCeti.OneObjectGroupoid.continuous_mapTotal_toFunctor`, `TauCeti.topClassifyingSpaceMap`
  (`_id`, `_comp`)
- `CategoryTheory.ActionCategory.projFunctor`, `TauCeti.ActionGroupoid.projMap`,
  `TauCeti.ActionGroupoid.continuous_mapTotal_projFunctor`, `TauCeti.ActionGroupoid.mapFatMap`
  (`_id`, `_comp`, `_comp_projMap`), `TauCeti.ActionGroupoid.restrictMap` (`_comp_projMap`)
- `TauCeti.ActionGroupoid.continuous_mapTotal_singleObjFunctor`,
  `TauCeti.ActionGroupoid.fixedPointSection` (`_comp_projMap`),
  `TauCeti.ActionGroupoid.fixedLift` (`_comp_projMap`)
- `TauCeti.ActionGroupoid.punitHomeomorph`, `TauCeti.ActionGroupoid.punitHomotopyEquiv`,
  `TauCeti.ActionGroupoid.fatClassifyingSpaceHomotopyEquivOfEquivariant`
- `TauCeti.ActionGroupoid.singularCohomologyMap_*`,
  `TauCeti.ActionGroupoid.singularCohomologyRingMap_*`
-/

public section

open CategoryTheory Opposite Topology
open CategoryTheory.ActionCategory
open scoped ContinuousMap

universe v u w

/-! ### Section 1: Topological classifying-space functoriality -/

namespace TauCeti
noncomputable section

/-- Under `arrowHomeomorph`, a monoid homomorphism acts on total arrows of `SingleObj` by `φ`. -/
theorem OneObjectGroupoid.arrowHomeomorph_mapTotal_toFunctor {G H : Type*} [Monoid G]
    [Monoid H] [TopologicalSpace G] [TopologicalSpace H] (φ : G →* H)
    (a : Quiver.Total (SingleObj G)) :
    OneObjectGroupoid.arrowHomeomorph H (φ.toFunctor.toPrefunctor.mapTotal a) =
      φ (OneObjectGroupoid.arrowHomeomorph G a) := by
  rw [OneObjectGroupoid.arrowHomeomorph_apply, OneObjectGroupoid.arrowHomeomorph_apply]; rfl

/-- A continuous monoid homomorphism induces a continuous map on total arrows of `SingleObj`. -/
theorem OneObjectGroupoid.continuous_mapTotal_toFunctor {G H : Type*} [Monoid G] [Monoid H]
    [TopologicalSpace G] [TopologicalSpace H] {φ : G →* H} (hφ : Continuous φ) :
    Continuous φ.toFunctor.toPrefunctor.mapTotal :=
  (OneObjectGroupoid.arrowHomeomorph H).isInducing.continuous_iff.2 <|
    (hφ.comp (OneObjectGroupoid.arrowHomeomorph G).continuous).congr fun a ↦
      (OneObjectGroupoid.arrowHomeomorph_mapTotal_toFunctor φ a).symm

/-- The fat classifying space of any nonempty topologized category is nonempty. -/
instance instNonemptyFatClassifyingSpace {C : Type u} [Category.{v} C]
    [TopologicalSpace (Quiver.Total C)] [Nonempty C] : Nonempty (fatClassifyingSpace C) := by
  obtain ⟨t⟩ : Nonempty (SimplexCategory.toTop.{max u v}.obj
      (SemiSimplexCategory.toSimplexCategory.obj (SemiSimplexCategory.mk 0))) := inferInstance
  exact ⟨fatRealization.ι _ (SemiSimplexCategory.mk 0)
    (ComposableArrows.mk₀ (Classical.arbitrary C), t)⟩

section TopClassifyingSpaceMap
variable {G H K : Type u} [Monoid G] [Monoid H] [Monoid K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]

/-- Induced map `B(SingleObj G) ⟶ B(SingleObj H)` for a continuous monoid homomorphism `φ`. -/
@[expose] def topClassifyingSpaceMap (φ : G →* H) (hφ : Continuous φ) :
    fatClassifyingSpace (SingleObj G) ⟶ fatClassifyingSpace (SingleObj H) :=
  fatClassifyingSpaceMap φ.toFunctor (OneObjectGroupoid.continuous_mapTotal_toFunctor hφ)

/-- Defining expression for `TauCeti.topClassifyingSpaceMap`. -/
theorem topClassifyingSpaceMap_def (φ : G →* H) (hφ : Continuous φ) :
    topClassifyingSpaceMap φ hφ = fatClassifyingSpaceMap φ.toFunctor
      (OneObjectGroupoid.continuous_mapTotal_toFunctor hφ) := rfl

/-- Action of `TauCeti.topClassifyingSpaceMap` on each simplex of the fat realization. -/
theorem topClassifyingSpaceMap_ι (φ : G →* H) (hφ : Continuous φ) (n : SemiSimplexCategory)
    (F : ComposableArrows (SingleObj G) (SemiSimplexCategory.toSimplexCategory.obj n).len)
    (t : SemiSimplexCategory.toTop.obj n) :
    topClassifyingSpaceMap φ hφ (fatRealization.ι _ n (F, t)) =
      fatRealization.ι _ n ((φ.toFunctor.mapComposableArrows _).obj F, t) :=
  fatClassifyingSpaceMap_ι φ.toFunctor _ n F t

variable (G) in
/-- The identity homomorphism induces the identity map on `fatClassifyingSpace (SingleObj G)`. -/
@[simp] theorem topClassifyingSpaceMap_id :
    topClassifyingSpaceMap (MonoidHom.id G) continuous_id =
      𝟙 (fatClassifyingSpace (SingleObj G)) := by
  rw [topClassifyingSpaceMap_def]
  refine (fatClassifyingSpaceMap_eq_of_mapComposableArrows_obj _
    (Prefunctor.mapTotal_id (Q := SingleObj G) ▸ continuous_id) fun n F ↦ ?_).trans
    (fatClassifyingSpaceMap_id (SingleObj G))
  simp only [MonoidHom.id_toFunctor]

/-- `TauCeti.topClassifyingSpaceMap` preserves composition of continuous homomorphisms. -/
theorem topClassifyingSpaceMap_comp (φ : G →* H) (ψ : H →* K)
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    topClassifyingSpaceMap (ψ.comp φ) (hψ.comp hφ) =
      topClassifyingSpaceMap φ hφ ≫ topClassifyingSpaceMap ψ hψ := by
  rw [topClassifyingSpaceMap_def, topClassifyingSpaceMap_def, topClassifyingSpaceMap_def,
    ← fatClassifyingSpaceMap_comp]
  exact fatClassifyingSpaceMap_eq_of_mapComposableArrows_obj _ _ fun _ _ ↦ rfl
end TopClassifyingSpaceMap
end
end TauCeti

/-! ### Section 2: Borel projection, equivariant functoriality, and restrictions -/
namespace CategoryTheory.ActionCategory
section ProjFunctor
variable (G X : Type*) [Monoid G] [MulAction G X]

/-- Canonical projection functor `ActionCategory G X ⥤ SingleObj G` forgetting the point. -/
@[expose] def projFunctor : ActionCategory G X ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map g := g.hom
  map_id _ := ActionCategory.id_hom _
  map_comp g g' := ActionCategory.comp_hom g g'

@[simp] theorem projFunctor_obj (a : ActionCategory G X) :
    (projFunctor G X).obj a = SingleObj.star G := rfl

@[simp] theorem projFunctor_map {a b : ActionCategory G X} (g : a ⟶ b) :
    (projFunctor G X).map g = g.hom := rfl
end ProjFunctor

variable {K G H X Y : Type*} [Monoid K] [Monoid G] [Monoid H] [MulAction G X] [MulAction H Y]

/-- Composing `singleObjFunctor φ x₀ hx₀` with `projFunctor G X` yields `φ.toFunctor`. -/
@[simp] theorem singleObjFunctor_comp_projFunctor (φ : K →* G) (x₀ : X)
    (hx₀ : ∀ k, φ k • x₀ = x₀) :
    singleObjFunctor φ x₀ hx₀ ⋙ projFunctor G X = φ.toFunctor := rfl

/-- Equivariant functoriality `ActionCategory.map φ f` commutes strictly with `projFunctor`. -/
theorem map_comp_projFunctor (φ : G →* H) (f : X →ₑ[φ] Y) :
    ActionCategory.map φ f ⋙ projFunctor H Y = projFunctor G X ⋙ φ.toFunctor :=
  Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ by simp

/-- Restricting to an invariant subset commutes strictly with `projFunctor`. -/
theorem restrict_comp_projFunctor (U : SubMulAction G X) :
    ActionCategory.restrict U ⋙ projFunctor G X = projFunctor G U :=
  Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ by simp
end CategoryTheory.ActionCategory

namespace TauCeti.ActionGroupoid
noncomputable section

/-- The projection functor `ActionCategory G X ⥤ SingleObj G` is continuous on total arrows. -/
theorem continuous_mapTotal_projFunctor (G X : Type*) [Monoid G] [MulAction G X]
    [TopologicalSpace G] [TopologicalSpace X] :
    Continuous (ActionCategory.projFunctor G X).toPrefunctor.mapTotal :=
  (OneObjectGroupoid.arrowHomeomorph G).isInducing.continuous_iff.2 <|
    (continuous_label G X).congr fun a ↦
      (OneObjectGroupoid.arrowHomeomorph_apply G
        ((ActionCategory.projFunctor G X).toPrefunctor.mapTotal a)).symm

section ProjAndMaps
variable {G H K X Y Z : Type u} [Monoid G] [Monoid H] [Monoid K]
  [MulAction G X] [MulAction H Y] [MulAction K Z]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

variable (G X) in
/-- Projection `topologicalNerve (ActionCategory G X) ⟶ topologicalNerve (SingleObj G)`. -/
@[expose] def projNerveMap :
    topologicalNerve (ActionCategory G X) ⟶ topologicalNerve (SingleObj G) where
  app Δ := TopCat.ofHom
    ⟨((ActionCategory.projFunctor G X).mapComposableArrows Δ.unop.len).obj,
      ComposableArrows.continuous_mapComposableArrows_obj (continuous_mapTotal_projFunctor G X)⟩

variable (G X) in
/-- Canonical Borel projection `B(G ⋉ X) ⟶ B(SingleObj G)` on fat classifying spaces. -/
@[expose] def projMap :
    fatClassifyingSpace (ActionCategory G X) ⟶ fatClassifyingSpace (SingleObj G) :=
  fatRealization.map
    (Functor.whiskerLeft SemiSimplexCategory.toSimplexCategory.op (projNerveMap G X))

variable (G X) in
/-- Defining expression for `TauCeti.ActionGroupoid.projMap`. -/
theorem projMap_def : projMap G X = fatRealization.map
    (Functor.whiskerLeft SemiSimplexCategory.toSimplexCategory.op (projNerveMap G X)) := rfl

/-- Action of `TauCeti.ActionGroupoid.projMap` on each simplex of the fat realization. -/
theorem projMap_ι (n : SemiSimplexCategory)
    (F : ComposableArrows (ActionCategory G X) (SemiSimplexCategory.toSimplexCategory.obj n).len)
    (t : SemiSimplexCategory.toTop.obj n) :
    projMap G X (fatRealization.ι _ n (F, t)) =
      fatRealization.ι _ n (((ActionCategory.projFunctor G X).mapComposableArrows _).obj F, t) :=
  fatRealization.map_ι
    (Functor.whiskerLeft SemiSimplexCategory.toSimplexCategory.op (projNerveMap G X)) n F t

/-- Map `B(G ⋉ X) ⟶ B(H ⋉ Y)` induced by continuous `φ` and `φ`-equivariant `f`. -/
@[expose] def mapFatMap (φ : G →* H) (hφ : Continuous φ) (f : X →ₑ[φ] Y) (hf : Continuous f) :
    fatClassifyingSpace (ActionCategory G X) ⟶ fatClassifyingSpace (ActionCategory H Y) :=
  fatClassifyingSpaceMap (ActionCategory.map φ f) (continuous_mapTotal_map hφ hf)

/-- Defining expression for `TauCeti.ActionGroupoid.mapFatMap`. -/
theorem mapFatMap_def (φ : G →* H) (hφ : Continuous φ) (f : X →ₑ[φ] Y)
    (hf : Continuous f) : mapFatMap φ hφ f hf =
      fatClassifyingSpaceMap (ActionCategory.map φ f) (continuous_mapTotal_map hφ hf) := rfl

/-- Action of `TauCeti.ActionGroupoid.mapFatMap` on each simplex of the fat realization. -/
theorem mapFatMap_ι (φ : G →* H) (hφ : Continuous φ) (f : X →ₑ[φ] Y) (hf : Continuous f)
    (n : SemiSimplexCategory)
    (F : ComposableArrows (ActionCategory G X) (SemiSimplexCategory.toSimplexCategory.obj n).len)
    (t : SemiSimplexCategory.toTop.obj n) :
    mapFatMap φ hφ f hf (fatRealization.ι _ n (F, t)) =
      fatRealization.ι _ n (((ActionCategory.map φ f).mapComposableArrows _).obj F, t) :=
  fatClassifyingSpaceMap_ι (ActionCategory.map φ f) _ n F t

variable (G X) in
/-- The identity pair induces the identity map on `fatClassifyingSpace (ActionCategory G X)`. -/
@[simp] theorem mapFatMap_id :
    mapFatMap (MonoidHom.id G) continuous_id (MulActionHom.id G : X →[G] X) continuous_id =
      𝟙 (fatClassifyingSpace (ActionCategory G X)) := by
  rw [mapFatMap_def]
  refine (fatClassifyingSpaceMap_eq_of_mapComposableArrows_obj _
    (Prefunctor.mapTotal_id (Q := ActionCategory G X) ▸ continuous_id) fun n F ↦ ?_).trans
    (fatClassifyingSpaceMap_id (ActionCategory G X))
  rw [ActionCategory.map_id G X]

/-- `TauCeti.ActionGroupoid.mapFatMap` preserves composition of continuous equivariant maps. -/
theorem mapFatMap_comp (φ : G →* H) (hφ : Continuous φ) (ψ : H →* K) (hψ : Continuous ψ)
    {χ : G →* K} [MonoidHom.CompTriple φ ψ χ] (hχ : Continuous χ)
    (f : X →ₑ[φ] Y) (hf : Continuous f) (g : Y →ₑ[ψ] Z) (hg : Continuous g) :
    mapFatMap χ hχ (g.comp f) (hg.comp hf) = mapFatMap φ hφ f hf ≫ mapFatMap ψ hψ g hg := by
  rw [mapFatMap_def, mapFatMap_def, mapFatMap_def, ← fatClassifyingSpaceMap_comp]
  exact fatClassifyingSpaceMap_eq_of_mapComposableArrows_obj _ _ fun _ _ ↦ by
    rw [ActionCategory.map_comp φ f g]

/-- Borel projection square: `mapFatMap φ hφ f hf ≫ projMap H Y = projMap G X ≫ Bφ`. -/
@[reassoc (attr := simp)] theorem mapFatMap_comp_projMap (φ : G →* H) (hφ : Continuous φ)
    (f : X →ₑ[φ] Y) (hf : Continuous f) :
    mapFatMap φ hφ f hf ≫ projMap H Y = projMap G X ≫ topClassifyingSpaceMap φ hφ := by
  refine fatClassifyingSpace.hom_ext fun n F t ↦ ?_
  change projMap H Y (mapFatMap φ hφ f hf (fatRealization.ι _ n (F, t))) =
    topClassifyingSpaceMap φ hφ (projMap G X (fatRealization.ι _ n (F, t)))
  rw [mapFatMap_ι, projMap_ι, projMap_ι, topClassifyingSpaceMap_ι]
  congr 2; refine ComposableArrows.ext_of_totalArrow fun i j hij ↦ ?_
  simp only [ComposableArrows.totalArrow_mapComposableArrows_obj]
  rcases F.totalArrow i j hij with ⟨a, b, g⟩
  simp only [Prefunctor.mapTotal_mk, Functor.toPrefunctor_obj, Functor.toPrefunctor_map,
    ActionCategory.projFunctor_obj, ActionCategory.projFunctor_map, ActionCategory.map_map_hom]
  rfl

/-- Inclusion `B(G ⋉ U) ⟶ B(G ⋉ X)` of an invariant subset `U : SubMulAction G X`. -/
@[expose] def restrictMap (U : SubMulAction G X) :
    fatClassifyingSpace (ActionCategory G U) ⟶ fatClassifyingSpace (ActionCategory G X) :=
  fatClassifyingSpaceMap (ActionCategory.restrict U) (isEmbedding_mapTotal_restrict U).continuous

/-- Defining expression for `TauCeti.ActionGroupoid.restrictMap`. -/
theorem restrictMap_def (U : SubMulAction G X) :
    restrictMap U = fatClassifyingSpaceMap (ActionCategory.restrict U)
      (isEmbedding_mapTotal_restrict U).continuous := rfl

/-- Action of `TauCeti.ActionGroupoid.restrictMap` on each simplex of the fat realization. -/
theorem restrictMap_ι (U : SubMulAction G X) (n : SemiSimplexCategory)
    (F : ComposableArrows (ActionCategory G U) (SemiSimplexCategory.toSimplexCategory.obj n).len)
    (t : SemiSimplexCategory.toTop.obj n) :
    restrictMap U (fatRealization.ι _ n (F, t)) =
      fatRealization.ι _ n (((ActionCategory.restrict U).mapComposableArrows _).obj F, t) :=
  fatClassifyingSpaceMap_ι (ActionCategory.restrict U) _ n F t

/-- Restricting to an invariant subset commutes strictly with `projMap`. -/
@[reassoc (attr := simp)] theorem restrictMap_comp_projMap (U : SubMulAction G X) :
    restrictMap U ≫ projMap G X = projMap G U := by
  refine fatClassifyingSpace.hom_ext fun n F t ↦ ?_
  change projMap G X (restrictMap U (fatRealization.ι _ n (F, t))) =
    projMap G U (fatRealization.ι _ n (F, t))
  rw [restrictMap_ι, projMap_ι, projMap_ι]
  congr 2; refine ComposableArrows.ext_of_totalArrow fun i j hij ↦ ?_
  simp only [ComposableArrows.totalArrow_mapComposableArrows_obj]
  rcases F.totalArrow i j hij with ⟨a, b, g⟩
  simp only [Prefunctor.mapTotal_mk, Functor.toPrefunctor_obj, Functor.toPrefunctor_map,
    ActionCategory.projFunctor_obj, ActionCategory.projFunctor_map, ActionCategory.restrict_map_hom]

end ProjAndMaps

/-! ### Section 3: Fixed-point section and Borel lift -/

section FixedPointSection

/-- `singleObjFunctor φ x₀ hx₀` for continuous `φ` is continuous on total arrows. -/
theorem continuous_mapTotal_singleObjFunctor {K G X : Type*} [Monoid K] [Monoid G] [MulAction G X]
    [TopologicalSpace K] [TopologicalSpace G] [TopologicalSpace X] {φ : K →* G}
    (hφ : Continuous φ) (x₀ : X) (hx₀ : ∀ k, φ k • x₀ = x₀) :
    Continuous (ActionCategory.singleObjFunctor φ x₀ hx₀).toPrefunctor.mapTotal := by
  refine (arrowHomeomorph G X).isInducing.continuous_iff.2 ?_
  have hcomp : arrowHomeomorph G X ∘
      (ActionCategory.singleObjFunctor φ x₀ hx₀).toPrefunctor.mapTotal =
        fun a ↦ (φ (OneObjectGroupoid.arrowHomeomorph K a), x₀) := by
    funext ⟨x, y, g⟩
    simp only [Function.comp_apply, arrowHomeomorph_apply, Prefunctor.mapTotal_mk,
      Functor.toPrefunctor_obj, Functor.toPrefunctor_map, singleObjFunctor_map_hom,
      singleObjFunctor_obj, OneObjectGroupoid.arrowHomeomorph_apply]
    rfl
  rw [hcomp]
  exact (hφ.comp (OneObjectGroupoid.arrowHomeomorph K).continuous).prodMk continuous_const

variable {G H X Y : Type u} [Monoid G] [Monoid H] [MulAction G X] [MulAction H Y]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Y]

/-- Nerve section `topologicalNerve (SingleObj G) ⟶ topologicalNerve (ActionCategory G X)`. -/
@[expose] def fixedPointNerveMap {x₀ : X} (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    topologicalNerve (SingleObj G) ⟶ topologicalNerve (ActionCategory G X) where
  app Δ := TopCat.ofHom
    ⟨((ActionCategory.singleObjFunctor (MonoidHom.id G) x₀ hx₀).mapComposableArrows
        Δ.unop.len).obj,
      ComposableArrows.continuous_mapComposableArrows_obj
        (continuous_mapTotal_singleObjFunctor continuous_id x₀ fun g ↦ hx₀ g)⟩

/-- Canonical section `B(SingleObj G) ⟶ B(G ⋉ X)` of `projMap G X` at a fixed point `x₀`. -/
@[expose] def fixedPointSection {x₀ : X} (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    fatClassifyingSpace (SingleObj G) ⟶ fatClassifyingSpace (ActionCategory G X) :=
  fatRealization.map
    (Functor.whiskerLeft SemiSimplexCategory.toSimplexCategory.op (fixedPointNerveMap hx₀))

/-- Defining expression for `TauCeti.ActionGroupoid.fixedPointSection`. -/
theorem fixedPointSection_def {x₀ : X} (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    fixedPointSection hx₀ = fatRealization.map (Functor.whiskerLeft
      SemiSimplexCategory.toSimplexCategory.op (fixedPointNerveMap hx₀)) := rfl

/-- Action of `TauCeti.ActionGroupoid.fixedPointSection` on each simplex of the fat realization. -/
theorem fixedPointSection_ι {x₀ : X} (hx₀ : x₀ ∈ MulAction.fixedPoints G X)
    (n : SemiSimplexCategory)
    (F : ComposableArrows (SingleObj G) (SemiSimplexCategory.toSimplexCategory.obj n).len)
    (t : SemiSimplexCategory.toTop.obj n) :
    fixedPointSection hx₀ (fatRealization.ι _ n (F, t)) = fatRealization.ι _ n
      (((ActionCategory.singleObjFunctor (MonoidHom.id G) x₀ hx₀).mapComposableArrows _).obj F,
        t) :=
  fatRealization.map_ι
    (Functor.whiskerLeft SemiSimplexCategory.toSimplexCategory.op (fixedPointNerveMap hx₀)) n F t

/-- `fixedPointSection hx₀` is a strict right inverse to `projMap G X`. -/
@[reassoc (attr := simp)] theorem fixedPointSection_comp_projMap {x₀ : X}
    (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    fixedPointSection hx₀ ≫ projMap G X = 𝟙 (fatClassifyingSpace (SingleObj G)) := by
  refine fatClassifyingSpace.hom_ext fun n F t ↦ ?_
  change projMap G X (fixedPointSection hx₀ (fatRealization.ι _ n (F, t))) =
    fatRealization.ι _ n (F, t)
  rw [fixedPointSection_ι, projMap_ι]; congr 2

/-- Borel equivariant section lift `B(SingleObj G) ⟶ B(H ⋉ Y)` at `x₀`. -/
@[expose] def fixedLift (φ : G →* H) (hφ : Continuous φ) (f : X →ₑ[φ] Y) (hf : Continuous f)
    {x₀ : X} (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    fatClassifyingSpace (SingleObj G) ⟶ fatClassifyingSpace (ActionCategory H Y) :=
  fixedPointSection hx₀ ≫ mapFatMap φ hφ f hf

/-- Defining expression for `TauCeti.ActionGroupoid.fixedLift`. -/
theorem fixedLift_def (φ : G →* H) (hφ : Continuous φ) (f : X →ₑ[φ] Y) (hf : Continuous f)
    {x₀ : X} (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    fixedLift φ hφ f hf hx₀ = fixedPointSection hx₀ ≫ mapFatMap φ hφ f hf := rfl

/-- Strict classifying square: `fixedLift φ hφ f hf hx₀ ≫ projMap H Y = Bφ`. -/
@[reassoc (attr := simp)] theorem fixedLift_comp_projMap (φ : G →* H) (hφ : Continuous φ)
    (f : X →ₑ[φ] Y) (hf : Continuous f)
    {x₀ : X} (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    fixedLift φ hφ f hf hx₀ ≫ projMap H Y = topClassifyingSpaceMap φ hφ := by
  rw [fixedLift_def, Category.assoc, mapFatMap_comp_projMap, fixedPointSection_comp_projMap_assoc]

end FixedPointSection

/-! ### Section 4: Point quotient identification and equivariant homotopy equivalence -/

section PUnitAndEquivariantHomotopy

/-- Composing `projMap G PUnit` with `fixedPointSection` at `PUnit.unit` is the identity. -/
@[reassoc (attr := simp)] theorem projMap_comp_fixedPointSection_punit (G : Type u) [Monoid G]
    [TopologicalSpace G] :
    projMap G PUnit.{u + 1} ≫ fixedPointSection (G := G) (X := PUnit.{u + 1})
        (x₀ := PUnit.unit) (fun _ ↦ Subsingleton.elim _ _) =
      𝟙 (fatClassifyingSpace (ActionCategory G PUnit.{u + 1})) := by
  refine fatClassifyingSpace.hom_ext fun n F t ↦ ?_
  let hx : PUnit.unit ∈ MulAction.fixedPoints G PUnit.{u + 1} := fun _ ↦ Subsingleton.elim _ _
  refine (congrArg (fixedPointSection hx) (projMap_ι n F t)).trans ?_
  exact (fixedPointSection_ι hx n _ t).trans (by congr 2)

/-- Canonical homeomorphism `B(G ⋉ *) ≃ₜ B(SingleObj G)`. -/
@[expose] def punitHomeomorph (G : Type u) [Monoid G] [TopologicalSpace G] :
    fatClassifyingSpace (ActionCategory G PUnit.{u + 1}) ≃ₜ
      fatClassifyingSpace (SingleObj G) where
  toFun := projMap G PUnit.{u + 1}
  invFun := fixedPointSection (G := G) (X := PUnit.{u + 1}) (x₀ := PUnit.unit)
    (fun _ ↦ Subsingleton.elim _ _)
  left_inv := ConcreteCategory.congr_hom (projMap_comp_fixedPointSection_punit G)
  right_inv := ConcreteCategory.congr_hom (fixedPointSection_comp_projMap (G := G)
    (X := PUnit.{u + 1}) (x₀ := PUnit.unit) (fun _ ↦ Subsingleton.elim _ _))
  continuous_toFun := (projMap G PUnit.{u + 1}).hom.continuous
  continuous_invFun := (fixedPointSection (G := G) (X := PUnit.{u + 1}) (x₀ := PUnit.unit)
    (fun _ ↦ Subsingleton.elim _ _)).hom.continuous

@[simp] theorem punitHomeomorph_apply (G : Type u) [Monoid G] [TopologicalSpace G]
    (z : fatClassifyingSpace (ActionCategory G PUnit.{u + 1})) :
    punitHomeomorph G z = projMap G PUnit.{u + 1} z := rfl

@[simp] theorem punitHomeomorph_symm_apply (G : Type u) [Monoid G] [TopologicalSpace G]
    (z : fatClassifyingSpace (SingleObj G)) :
    (punitHomeomorph G).symm z = fixedPointSection (G := G) (X := PUnit.{u + 1})
      (x₀ := PUnit.unit) (fun _ ↦ Subsingleton.elim _ _) z := rfl

@[simp] theorem punitHomeomorph_toFun (G : Type u) [Monoid G] [TopologicalSpace G] :
    (punitHomeomorph G : C(fatClassifyingSpace (ActionCategory G PUnit.{u + 1}),
      fatClassifyingSpace (SingleObj G))) = (projMap G PUnit.{u + 1}).hom := rfl

@[simp] theorem punitHomeomorph_symm_toFun (G : Type u) [Monoid G] [TopologicalSpace G] :
    ((punitHomeomorph G).symm : C(fatClassifyingSpace (SingleObj G),
      fatClassifyingSpace (ActionCategory G PUnit.{u + 1}))) =
      (fixedPointSection (G := G) (X := PUnit.{u + 1}) (x₀ := PUnit.unit)
        (fun _ ↦ Subsingleton.elim _ _)).hom := rfl

/-- Homotopy equivalence `B(G ⋉ *) ≃ₕ B(SingleObj G)` induced by `punitHomeomorph`. -/
@[expose] def punitHomotopyEquiv (G : Type u) [Monoid G] [TopologicalSpace G] :
    fatClassifyingSpace (ActionCategory G PUnit.{u + 1}) ≃ₕ fatClassifyingSpace (SingleObj G) :=
  (punitHomeomorph G).toHomotopyEquiv

/-- Defining expression for `TauCeti.ActionGroupoid.punitHomotopyEquiv`. -/
theorem punitHomotopyEquiv_def (G : Type u) [Monoid G] [TopologicalSpace G] :
    punitHomotopyEquiv G = (punitHomeomorph G).toHomotopyEquiv := rfl

@[simp] theorem punitHomotopyEquiv_toFun (G : Type u) [Monoid G] [TopologicalSpace G] :
    (punitHomotopyEquiv G).toFun = (projMap G PUnit.{u + 1}).hom := rfl

@[simp] theorem punitHomotopyEquiv_invFun (G : Type u) [Monoid G] [TopologicalSpace G] :
    (punitHomotopyEquiv G).invFun = (fixedPointSection (G := G) (X := PUnit.{u + 1})
      (x₀ := PUnit.unit) (fun _ ↦ Subsingleton.elim _ _)).hom := rfl

section EquivariantHomotopy
variable {G X Y : Type u} [Monoid G] [MulAction G X] [MulAction G Y]
  [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
  (f : X →ₑ[MonoidHom.id G] Y) (hf : Continuous f)
  (g : Y →ₑ[MonoidHom.id G] X) (hg : Continuous g)
  (H₁ : ContinuousMap.Homotopy ⟨g.comp f, hg.comp hf⟩ (ContinuousMap.id X))
  (hH₁ : ∀ (s : unitInterval) (a : G) (x : X), H₁ (s, a • x) = a • H₁ (s, x))
  (H₂ : ContinuousMap.Homotopy ⟨f.comp g, hf.comp hg⟩ (ContinuousMap.id Y))
  (hH₂ : ∀ (s : unitInterval) (a : G) (y : Y), H₂ (s, a • y) = a • H₂ (s, y))

/-- **Equivariant homotopy invariance on fat classifying spaces**: continuous `G`-equivariant
maps with `G`-equivariant homotopies to the identities induce `B(G ⋉ X) ≃ₕ B(G ⋉ Y)`. -/
@[expose] def fatClassifyingSpaceHomotopyEquivOfEquivariant :
    fatClassifyingSpace (ActionCategory G X) ≃ₕ fatClassifyingSpace (ActionCategory G Y) where
  toFun := (mapFatMap (MonoidHom.id G) continuous_id f hf).hom
  invFun := (mapFatMap (MonoidHom.id G) continuous_id g hg).hom
  left_inv := ⟨(fatClassifyingSpaceHomotopy (f₀ := g.comp f) (f₁ := MulActionHom.id G)
      H₁ hH₁).cast
    (by rw [← TopCat.hom_comp, ← mapFatMap_comp (MonoidHom.id G) continuous_id (MonoidHom.id G)
      continuous_id continuous_id]; rfl)
    (by rw [← TopCat.hom_id, ← mapFatMap_id (G := G) (X := X)]; rfl)⟩
  right_inv := ⟨(fatClassifyingSpaceHomotopy (f₀ := f.comp g) (f₁ := MulActionHom.id G)
      H₂ hH₂).cast
    (by rw [← TopCat.hom_comp, ← mapFatMap_comp (MonoidHom.id G) continuous_id (MonoidHom.id G)
      continuous_id continuous_id]; rfl)
    (by rw [← TopCat.hom_id, ← mapFatMap_id (G := G) (X := Y)]; rfl)⟩

@[simp] theorem fatClassifyingSpaceHomotopyEquivOfEquivariant_toFun :
    (fatClassifyingSpaceHomotopyEquivOfEquivariant f hf g hg H₁ hH₁ H₂ hH₂).toFun =
      (mapFatMap (MonoidHom.id G) continuous_id f hf).hom := rfl

@[simp] theorem fatClassifyingSpaceHomotopyEquivOfEquivariant_invFun :
    (fatClassifyingSpaceHomotopyEquivOfEquivariant f hf g hg H₁ hH₁ H₂ hH₂).invFun =
      (mapFatMap (MonoidHom.id G) continuous_id g hg).hom := rfl
end EquivariantHomotopy
end PUnitAndEquivariantHomotopy

/-! ### Section 5: Cohomology pullback factorization -/

section CohomologyPullback
variable {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Abelian C]
  {R : C} {k : Type*} [Ring k] [Linear k C] {M : C}
  {G H X Y : Type u} [Monoid G] [Monoid H] [MulAction G X] [MulAction H Y]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Y]

/-- Degreewise singular-cohomology pullback factorization for a homotopy-commutative lift `s`. -/
theorem singularCohomologyMap_homotopicLift_comp_projMap (φ : G →* H) (hφ : Continuous φ)
    (s : fatClassifyingSpace (SingleObj G) ⟶ fatClassifyingSpace (ActionCategory H Y))
    (hs : (s ≫ projMap H Y).hom.Homotopic (topClassifyingSpaceMap φ hφ).hom) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (projMap H Y) n ≫
        TopCat.singularCohomologyMap (R := R) (k := k) (M := M) s n =
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (topClassifyingSpaceMap φ hφ) n := by
  obtain ⟨htpy⟩ := hs; rw [← TopCat.singularCohomologyMap_comp]
  exact TopCat.Homotopy.congr_singularCohomologyMap htpy R k M n

/-- Degreewise singular-cohomology pullback factorization for `fixedLift φ hφ f hf hx₀`. -/
theorem singularCohomologyMap_fixedLift_comp_projMap (φ : G →* H) (hφ : Continuous φ)
    (f : X →ₑ[φ] Y) (hf : Continuous f) {x₀ : X} (hx₀ : x₀ ∈ MulAction.fixedPoints G X)
    (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (projMap H Y) n ≫
        TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (fixedLift φ hφ f hf hx₀) n =
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (topClassifyingSpaceMap φ hφ) n :=
  singularCohomologyMap_homotopicLift_comp_projMap φ hφ (fixedLift φ hφ f hf hx₀)
    (by rw [fixedLift_comp_projMap]) n

/-- Graded-ring pullback factorization for a homotopy-commutative lift `s` along `projMap H Y`. -/
theorem singularCohomologyRingMap_homotopicLift_comp_projMap (K : Type u) [CommRing K]
    (φ : G →* H) (hφ : Continuous φ)
    (s : fatClassifyingSpace (SingleObj G) ⟶ fatClassifyingSpace (ActionCategory H Y))
    (hs : (s ≫ projMap H Y).hom.Homotopic (topClassifyingSpaceMap φ hφ).hom) :
    (TopCat.singularCohomologyRingMap K s).comp
        (TopCat.singularCohomologyRingMap K (projMap H Y)) =
      TopCat.singularCohomologyRingMap K (topClassifyingSpaceMap φ hφ) := by
  obtain ⟨htpy⟩ := hs; rw [← TopCat.singularCohomologyRingMap_comp]
  exact TopCat.singularCohomologyRingMap_eq_of_homotopy K htpy

/-- Graded-ring pullback factorization for `fixedLift φ hφ f hf hx₀` along `projMap H Y`. -/
theorem singularCohomologyRingMap_fixedLift_comp_projMap (K : Type u) [CommRing K]
    (φ : G →* H) (hφ : Continuous φ) (f : X →ₑ[φ] Y) (hf : Continuous f)
    {x₀ : X} (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    (TopCat.singularCohomologyRingMap K (fixedLift φ hφ f hf hx₀)).comp
        (TopCat.singularCohomologyRingMap K (projMap H Y)) =
      TopCat.singularCohomologyRingMap K (topClassifyingSpaceMap φ hφ) :=
  singularCohomologyRingMap_homotopicLift_comp_projMap K φ hφ (fixedLift φ hφ f hf hx₀)
    (by rw [fixedLift_comp_projMap])
end CohomologyPullback
end
end TauCeti.ActionGroupoid
