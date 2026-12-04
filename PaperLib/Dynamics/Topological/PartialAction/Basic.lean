module

public import PaperLib.GroupTheory.GroupAction.PartialAction
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.IsLocalHomeomorph
public import TauCeti.Topology.CategoryTheory.Groupoid.Basic

import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.Topology.Algebra.Group.ContinuousInv
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Topological Partial Group Actions and Transformation Groupoids

Extending `PaperLib.GroupTheory.GroupAction.PartialAction`, this module develops topological
partial group actions and the Abadie transformation groupoid $G_\theta$:

1. **Topological partial group actions (`PaperLib.PartialMulAction.IsTopological`)**: a partial
   group action $\theta$ of $G$ on a topological space $X$ is topological when each domain
   $\mathrm{dom}(\theta_g) \subseteq X$ is open and each map
   $x \mapsto (\theta_g(x)).\mathrm{getD}\; x$ is continuous on $\mathrm{dom}(\theta_g)$. Every
   range domain $D_g = \mathrm{dom}(\theta_{g^{-1}})$ is open, $\theta_{g^{-1}}$ is continuous on
   $D_g$, each $g \in G$ induces an `OpenPartialHomeomorph X X`
   (`PaperLib.PartialMulAction.openPartialHomeomorph`), and global actions with
   `ContinuousConstSMul G X`, restrictions to open subsets (`PartialMulAction.ofSubset`), and
   partial actions on discrete spaces all satisfy `IsTopological`.
2. **Transformation groupoid $G_\theta$ (Abadie 2004, §2)**:
   `PaperLib.PartialMulAction.TransformationObj θ` carries a `CategoryTheory.Groupoid` (hence
   `Category` and `IsGroupoid`) structure where $y \to x$ consists of
   $\{g \in G \mid x \in \theta_g(y)\}$ with composition $g \cdot f$ and inverse $g^{-1}$.
   Equipping objects with the topology of $X$ and total arrows
   `Quiver.Total (TransformationObj θ)` with the graph topology induced into $X \times G \times X$
   yields `TauCeti.IsTopologicalGroupoid (TransformationObj θ)` for any topological group $G$,
   homeomorphisms onto the graph (`PaperLib.PartialMulAction.totalHomeomorph`) and onto
   $\{(g, x) \in G \times X \mid x \in \mathrm{dom}(\theta_g)\}$ under joint continuity
   (`PaperLib.PartialMulAction.totalDomHomeomorphOfContinuousOn`) or discrete $G$
   (`PaperLib.PartialMulAction.totalDomHomeomorph`).
3. **Étale charts, separation, local compactness, and witnesses**: when $G$ is discrete and
   $\theta$ is topological, fixed-label slices define open source charts
   (`PaperLib.PartialMulAction.sourceChart`) proving that both source and target maps are local
   homeomorphisms; total arrows inherit `T2Space` from $G$ and $X$ and `LocallyCompactSpace` from
   discrete $G$ and locally compact $X$. Concrete `[Nontrivial]` and indiscrete sharpness witnesses
   are established on `PartialMulAction.zmodTwoFinThreePartialAction` and `Bool`.

## Main definitions

- `PaperLib.PartialMulAction.IsTopological`: topological partial group action mixin requiring open
  domains and continuity on each domain.
- `PaperLib.PartialMulAction.openPartialHomeomorph`: induced `OpenPartialHomeomorph X X` on each
  group element.
- `PaperLib.PartialMulAction.TransformationObj`,
  `PaperLib.PartialMulAction.instGroupoidTransformationObj`,
  `PaperLib.PartialMulAction.instTopologicalSpaceTransformationObj`,
  `PaperLib.PartialMulAction.instTopologicalSpaceTotalTransformationObj`,
  `PaperLib.PartialMulAction.objHomeomorph`, `PaperLib.PartialMulAction.totalEquiv`,
  `PaperLib.PartialMulAction.totalHomeomorph`, `PaperLib.PartialMulAction.totalDomEquiv`,
  `PaperLib.PartialMulAction.totalDomHomeomorphOfContinuousOn`,
  `PaperLib.PartialMulAction.totalDomHomeomorph`: Abadie transformation groupoid and its
  coordinate identifications.
- `PaperLib.PartialMulAction.sourceChart`: fixed-label open source chart on the total arrow space.

## Main results

- `PaperLib.PartialMulAction.isTopological_iff`, `PaperLib.PartialMulAction.isOpen_rangeDom`,
  `PaperLib.PartialMulAction.continuousOn_act_inv`,
  `PaperLib.PartialMulAction.isTopological_ofMulAction`,
  `PaperLib.PartialMulAction.isTopological_ofSubset`,
  `PaperLib.PartialMulAction.isTopological_of_discreteTopology`,
  `PaperLib.PartialMulAction.openPartialHomeomorph_symm`: basic openness/continuity properties and
  global, open-subset, and discrete constructors.
- `PaperLib.PartialMulAction.isEmbedding_totalTransformationObj`,
  `PaperLib.PartialMulAction.continuousOn_totalAct_of_discreteTopology`,
  `PaperLib.PartialMulAction.continuous_source_transformationObj`,
  `PaperLib.PartialMulAction.isTopologicalGroupoid_transformationObj`: topological groupoid
  structure of $G_\theta$.
- `PaperLib.PartialMulAction.isLocalHomeomorph_source_transformationObj`,
  `PaperLib.PartialMulAction.isLocalHomeomorph_target_transformationObj`,
  `PaperLib.PartialMulAction.isOpen_totalDom`,
  `PaperLib.PartialMulAction.instT2SpaceTotalTransformationObj`,
  `PaperLib.PartialMulAction.instLocallyCompactSpaceTotalTransformationObj`: étale structure,
  Hausdorffness, and local compactness of $G_\theta$.
- `PaperLib.PartialMulAction.isTopological_zmodTwoFinThreePartialAction`,
  `PaperLib.PartialMulAction.isTopological_and_not_isGlobal_zmodTwoFinThreePartialAction`,
  `PaperLib.PartialMulAction.not_continuous_totalDomEquiv_symm_indiscrete`,
  `PaperLib.PartialMulAction.transformationObj_zmodTwoFinThree_properties`: concrete non-global
  `[Nontrivial]` topological partial action witness and joint-continuity sharpness counterexample.

## References

- F. Abadie, *On partial actions and groupoids*, Proc. Amer. Math. Soc. **132** (2004),
  1037–1047 (electronic pub. 2003), DOI `10.1090/S0002-9939-03-07300-3`.
- R. Exel, *Partial actions of groups and actions of inverse semigroups*, Proc. Amer. Math. Soc.
  **126** (1998), 3481–3494, DOI `10.1090/S0002-9939-98-04575-4`.
- R. Exel, *Partial Dynamical Systems, Fell Bundles and Applications*, Mathematical Surveys and
  Monographs, vol. 224, American Mathematical Society, 2017, DOI `10.1090/surv/224`.
- J. Renault, *A Groupoid Approach to $C^*$-Algebras*, Lecture Notes in Mathematics, vol. 793,
  Springer, 1980, DOI `10.1007/BFb0091072`.
-/

public section

open CategoryTheory Topology

namespace PaperLib.PartialMulAction

open _root_.PartialMulAction

/-! ### Topological Partial Group Actions and Open Partial Homeomorphisms -/

section IsTopological

/-- A partial group action $\theta$ of $G$ on a topological space $X$ is *topological* if every
domain $\mathrm{dom}(\theta_g)$ is open in $X$ and each map
$x \mapsto (\theta_g(x)).\mathrm{getD}\; x$ is continuous on $\mathrm{dom}(\theta_g)$. -/
class IsTopological {G X : Type*} [Group G] (θ : PartialMulAction G X) [TopologicalSpace X] :
    Prop where
  /-- Every domain $\mathrm{dom}(\theta_g) \subseteq X$ is open. -/
  isOpen_dom : ∀ g : G, IsOpen (θ.dom g)
  /-- On $\mathrm{dom}(\theta_g)$, the map $x \mapsto (\theta_g(x)).\mathrm{getD}\; x$ is
  continuous. -/
  continuousOn_act : ∀ g : G, ContinuousOn (fun x : X ↦ (θ.act g x).getD x) (θ.dom g)

/-- Characterization of `IsTopological θ` by open domains and continuity on each domain. -/
@[grind =]
theorem isTopological_iff {G X : Type*} [Group G] (θ : PartialMulAction G X) [TopologicalSpace X] :
    IsTopological θ ↔
      (∀ g : G, IsOpen (θ.dom g)) ∧
        ∀ g : G, ContinuousOn (fun x : X ↦ (θ.act g x).getD x) (θ.dom g) :=
  ⟨fun h ↦ ⟨h.isOpen_dom, h.continuousOn_act⟩, fun ⟨ho, hc⟩ ↦ ⟨ho, hc⟩⟩

/-- For any topological partial group action $\theta$, every range domain
$D_g = \mathrm{dom}(\theta_{g^{-1}})$ is open in $X$. -/
theorem isOpen_rangeDom {G X : Type*} [Group G] (θ : PartialMulAction G X) [TopologicalSpace X]
    [IsTopological θ] (g : G) : IsOpen (θ.rangeDom g) := by
  rw [θ.rangeDom_def]
  exact IsTopological.isOpen_dom g⁻¹

/-- For any topological partial group action $\theta$, the inverse partial map $\theta_{g^{-1}}$
is continuous on the range domain $D_g = \mathrm{dom}(\theta_{g^{-1}})$. -/
theorem continuousOn_act_inv {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] [IsTopological θ] (g : G) :
    ContinuousOn (fun x : X ↦ (θ.act g⁻¹ x).getD x) (θ.rangeDom g) := by
  rw [θ.rangeDom_def]
  exact IsTopological.continuousOn_act g⁻¹

/-- Every global group action that is continuous in the space variable (`ContinuousConstSMul G X`)
induces a topological partial group action. -/
theorem isTopological_ofMulAction {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    [ContinuousConstSMul G X] : IsTopological (ofMulAction G X) where
  isOpen_dom g := by
    have hdom : (ofMulAction G X).dom g = Set.univ := by
      ext x
      simp [act_ofMulAction]
    rw [hdom]
    exact isOpen_univ
  continuousOn_act g := by
    have hfun : (fun x : X ↦ ((ofMulAction G X).act g x).getD x) = fun x : X ↦ g • x := by
      ext x
      simp [act_ofMulAction]
    rw [hfun]
    exact (continuous_const_smul g).continuousOn

/-- Restricting a continuous global group action (`ContinuousConstSMul G Y`) to an open subset
$U \subseteq Y$ produces a topological partial group action on $U$. -/
theorem isTopological_ofSubset {G Y : Type*} [Group G] [MulAction G Y] [TopologicalSpace Y]
    [ContinuousConstSMul G Y] {U : Set Y} (hU : IsOpen U) :
    IsTopological (ofSubset G U) where
  isOpen_dom g := by
    have hdom : (ofSubset G U).dom g = (fun u : U ↦ g • (u : Y)) ⁻¹' U := by
      ext u
      exact mem_dom_ofSubset_iff
    rw [hdom]
    exact hU.preimage ((continuous_const_smul g).comp continuous_subtype_val)
  continuousOn_act g := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine IsInducing.subtypeVal.continuous_iff.mpr ?_
    have hcomp :
        (Subtype.val ∘ ((ofSubset G U).dom g).domRestrict
          (fun u : U ↦ ((ofSubset G U).act g u).getD u)) =
        fun u : ((ofSubset G U).dom g) ↦ g • ((u : U) : Y) := by
      ext ⟨u, hu⟩
      have hmem : g • (u : Y) ∈ U := mem_dom_ofSubset_iff.mp hu
      have hact : (ofSubset G U).act g u = some ⟨g • (u : Y), hmem⟩ :=
        act_ofSubset_eq_some_iff.mpr rfl
      simp [hact]
    rw [hcomp]
    exact (continuous_const_smul g).comp (continuous_subtype_val.comp continuous_subtype_val)

/-- Every partial group action on a discrete topological space is topological. -/
theorem isTopological_of_discreteTopology {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] [DiscreteTopology X] : IsTopological θ where
  isOpen_dom _ := isOpen_discrete _
  continuousOn_act _ := continuous_of_discreteTopology.continuousOn

private lemma getD_act_of_mem {G X : Type*} [Group G] (θ : PartialMulAction G X) {g : G}
    {x y : X} (hy : y ∈ θ.act g x) : (θ.act g x).getD x = y := by
  rw [Option.mem_def.mp hy]
  rfl

/-- The open partial homeomorphism $X \rightharpoonup X$ with source $\mathrm{dom}(\theta_g)$ and
target $D_g = \mathrm{dom}(\theta_{g^{-1}})$ induced by $g \in G$ under a topological partial group
action $\theta$. -/
@[expose]
noncomputable def openPartialHomeomorph {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] [IsTopological θ] (g : G) : OpenPartialHomeomorph X X where
  toFun x := (θ.act g x).getD x
  invFun x := (θ.act g⁻¹ x).getD x
  source := θ.dom g
  target := θ.rangeDom g
  map_source' x hx := by
    have hy : (θ.act g x).get (θ.mem_dom_iff.mp hx) ∈ θ.act g x := (Option.some_get _).symm
    rw [getD_act_of_mem θ hy]
    exact θ.mem_rangeDom_iff.mpr ⟨x, hy⟩
  map_target' y hy := by
    rw [θ.rangeDom_def] at hy
    have hx : (θ.act g⁻¹ y).get (θ.mem_dom_iff.mp hy) ∈ θ.act g⁻¹ y := (Option.some_get _).symm
    rw [getD_act_of_mem θ hx]
    exact θ.mem_dom_iff_exists.mpr ⟨y, θ.mem_act_inv_iff.mp hx⟩
  left_inv' x hx := by
    have hy : (θ.act g x).get (θ.mem_dom_iff.mp hx) ∈ θ.act g x := (Option.some_get _).symm
    rw [getD_act_of_mem θ hy]
    exact getD_act_of_mem θ (θ.mem_act_inv_iff.mpr hy)
  right_inv' y hy := by
    rw [θ.rangeDom_def] at hy
    have hx : (θ.act g⁻¹ y).get (θ.mem_dom_iff.mp hy) ∈ θ.act g⁻¹ y := (Option.some_get _).symm
    rw [getD_act_of_mem θ hx]
    exact getD_act_of_mem θ (θ.mem_act_inv_iff.mp hx)
  open_source := IsTopological.isOpen_dom g
  open_target := isOpen_rangeDom θ g
  continuousOn_toFun := IsTopological.continuousOn_act g
  continuousOn_invFun := continuousOn_act_inv θ g

/-- The source of `openPartialHomeomorph θ g` is `θ.dom g`. -/
@[simp, grind =]
theorem openPartialHomeomorph_source {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] [IsTopological θ] (g : G) :
    (openPartialHomeomorph θ g).source = θ.dom g := rfl

/-- The target of `openPartialHomeomorph θ g` is `θ.rangeDom g`. -/
@[simp, grind =]
theorem openPartialHomeomorph_target {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] [IsTopological θ] (g : G) :
    (openPartialHomeomorph θ g).target = θ.rangeDom g := rfl

/-- Forward application of `openPartialHomeomorph θ g` agrees with `(θ.act g x).getD x`. -/
@[simp, grind =]
theorem openPartialHomeomorph_apply {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] [IsTopological θ] (g : G) (x : X) :
    openPartialHomeomorph θ g x = (θ.act g x).getD x := rfl

/-- Inverse application of `openPartialHomeomorph θ g` agrees with `(θ.act g⁻¹ x).getD x`. -/
@[simp, grind =]
theorem openPartialHomeomorph_symm_apply {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] [IsTopological θ] (g : G) (x : X) :
    (openPartialHomeomorph θ g).symm x = (θ.act g⁻¹ x).getD x := rfl

/-- Inverting `openPartialHomeomorph θ g` yields `openPartialHomeomorph θ g⁻¹`. -/
theorem openPartialHomeomorph_symm {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] [IsTopological θ] (g : G) :
    (openPartialHomeomorph θ g).symm = openPartialHomeomorph θ g⁻¹ := by
  refine OpenPartialHomeomorph.ext _ _ (fun _ ↦ rfl) (fun x ↦ ?_) (θ.rangeDom_def g)
  simp [inv_inv]

end IsTopological

/-! ### Transformation Groupoid $G_\theta$ and Its Topological Groupoid Structure -/

section TransformationGroupoid

universe u v

/-- Object wrapper for the transformation groupoid $G_\theta$ associated to a partial group action
$\theta$ of $G$ on $X$ (Abadie 2004, §2). -/
@[ext]
structure TransformationObj {G X : Type*} [Group G] (θ : PartialMulAction G X) where
  /-- The underlying point of $X$. -/
  val : X

/-- Categorical and groupoid structure on `TransformationObj θ`, where morphisms $y \to x$ are
group elements $g \in G$ satisfying $x \in \theta_g(y)$. This also supplies `Category` and
`IsGroupoid` instances on `TransformationObj θ`. -/
instance instGroupoidTransformationObj {G : Type u} {X : Type v} [Group G]
    (θ : PartialMulAction G X) : CategoryTheory.Groupoid.{u, v} (TransformationObj θ) where
  Hom y x := {g : G // x.val ∈ θ.act g y.val}
  id y := ⟨1, by simp⟩
  comp f g := ⟨g.1 * f.1, θ.mem_act_mul_of_mem f.2 g.2⟩
  id_comp f := Subtype.ext (mul_one f.1)
  comp_id f := Subtype.ext (one_mul f.1)
  assoc f g h := Subtype.ext (mul_assoc h.1 g.1 f.1).symm
  inv f := ⟨f.1⁻¹, θ.mem_act_inv_iff.mpr f.2⟩
  inv_comp f := Subtype.ext (mul_inv_cancel f.1)
  comp_inv f := Subtype.ext (inv_mul_cancel f.1)

/-- The identity morphism at `y` in `TransformationObj θ` has group label `1`. -/
@[simp, grind =]
theorem transformationObj_id_val {G X : Type*} [Group G] (θ : PartialMulAction G X)
    (y : TransformationObj θ) : (𝟙 y : y ⟶ y).1 = 1 := rfl

/-- Composition `f ≫ g` in `TransformationObj θ` multiplies labels in reverse categorical order
`g.1 * f.1`. -/
@[simp, grind =]
theorem transformationObj_comp_val {G X : Type*} [Group G] (θ : PartialMulAction G X)
    {x y z : TransformationObj θ} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).1 = g.1 * f.1 := rfl

/-- Every `eqToHom` morphism in `TransformationObj θ` has group label `1`. -/
@[simp, grind =]
theorem transformationObj_eqToHom_val {G X : Type*} [Group G] (θ : PartialMulAction G X)
    {x y : TransformationObj θ} (h : x = y) : (eqToHom h).1 = 1 := by
  subst h
  rfl

/-- Inversion `CategoryTheory.inv f` in `TransformationObj θ` inverts the group label `f.1`. -/
@[simp, grind =]
theorem transformationObj_inv_val {G X : Type*} [Group G] (θ : PartialMulAction G X)
    {x y : TransformationObj θ} (f : x ⟶ y) : (CategoryTheory.inv f).1 = f.1⁻¹ := by
  rw [← Groupoid.inv_eq_inv]
  rfl

/-- Explicit formula for the identity morphism `𝟙 y` in `TransformationObj θ`. -/
theorem transformationObj_id {G X : Type*} [Group G] (θ : PartialMulAction G X)
    (y : TransformationObj θ) :
    (𝟙 y : y ⟶ y) = ⟨1, by simp⟩ := rfl

/-- Explicit formula for composition `f ≫ g` in `TransformationObj θ`. -/
theorem transformationObj_comp {G X : Type*} [Group G] (θ : PartialMulAction G X)
    {x y z : TransformationObj θ} (f : x ⟶ y) (g : y ⟶ z) :
    f ≫ g = ⟨g.1 * f.1, θ.mem_act_mul_of_mem f.2 g.2⟩ := rfl

/-- Explicit formula for `CategoryTheory.inv f` in `TransformationObj θ`. -/
theorem transformationObj_inv {G X : Type*} [Group G] (θ : PartialMulAction G X)
    {x y : TransformationObj θ} (f : x ⟶ y) :
    CategoryTheory.inv f = ⟨f.1⁻¹, θ.mem_act_inv_iff.mpr f.2⟩ := by
  apply Subtype.ext
  exact transformationObj_inv_val θ f

/-- Object topology on `TransformationObj θ` induced by `TransformationObj.val`. -/
instance instTopologicalSpaceTransformationObj {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] : TopologicalSpace (TransformationObj θ) :=
  TopologicalSpace.induced TransformationObj.val inferInstance

/-- Canonical homeomorphism between `TransformationObj θ` and $X$. -/
@[expose]
def objHomeomorph {G X : Type*} [Group G] (θ : PartialMulAction G X) [TopologicalSpace X] :
    TransformationObj θ ≃ₜ X where
  toFun := TransformationObj.val
  invFun := TransformationObj.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Forward application of `objHomeomorph θ` extracts the underlying point `x.val`. -/
@[simp, grind =]
theorem objHomeomorph_apply {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] (x : TransformationObj θ) :
    objHomeomorph θ x = x.val := rfl

/-- Inverse application of `objHomeomorph θ` wraps a point `x : X` in `TransformationObj.mk`. -/
@[simp, grind =]
theorem objHomeomorph_symm_apply {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] (x : X) :
    (objHomeomorph θ).symm x = ⟨x⟩ := rfl

/-- If $X$ is Hausdorff, then `TransformationObj θ` is Hausdorff. -/
instance instT2SpaceTransformationObj {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] [T2Space X] : T2Space (TransformationObj θ) :=
  (objHomeomorph θ).symm.t2Space

/-- If $X$ is locally compact, then `TransformationObj θ` is locally compact. -/
instance instLocallyCompactSpaceTransformationObj {G X : Type*} [Group G]
    (θ : PartialMulAction G X) [TopologicalSpace X] [LocallyCompactSpace X] :
    LocallyCompactSpace (TransformationObj θ) :=
  (objHomeomorph θ).isOpenEmbedding.locallyCompactSpace

/-- Total-arrow topology on `Quiver.Total (TransformationObj θ)` induced by the graph embedding
`a ↦ (a.right.val, a.hom.1, a.left.val)` into $X \times G \times X$. -/
instance instTopologicalSpaceTotalTransformationObj {G X : Type*} [Group G]
    (θ : PartialMulAction G X) [TopologicalSpace G] [TopologicalSpace X] :
    TopologicalSpace (Quiver.Total (TransformationObj θ)) :=
  TopologicalSpace.induced
    (fun a : Quiver.Total (TransformationObj θ) ↦ (a.right.val, a.hom.1, a.left.val))
    inferInstance

/-- Bijection between `Quiver.Total (TransformationObj θ)` and the graph
$\{(y, g, x) \in X \times G \times X \mid y \in \theta_g(x)\}$. -/
@[expose]
def totalEquiv {G X : Type*} [Group G] (θ : PartialMulAction G X) :
    Quiver.Total (TransformationObj θ) ≃ {p : X × G × X // p.1 ∈ θ.act p.2.1 p.2.2} where
  toFun a := ⟨(a.right.val, a.hom.1, a.left.val), a.hom.2⟩
  invFun p := ⟨⟨p.1.2.2⟩, ⟨p.1.1⟩, ⟨p.1.2.1, p.2⟩⟩
  left_inv a := by
    obtain ⟨⟨x⟩, ⟨y⟩, ⟨g, hg⟩⟩ := a
    rfl
  right_inv _ := rfl

/-- Underlying triple `(a.right.val, a.hom.1, a.left.val)` of `totalEquiv θ a`. -/
@[simp, grind =]
theorem totalEquiv_apply_val {G X : Type*} [Group G] (θ : PartialMulAction G X)
    (a : Quiver.Total (TransformationObj θ)) :
    (totalEquiv θ a).1 = (a.right.val, a.hom.1, a.left.val) := rfl

/-- Source object of `(totalEquiv θ).symm p`. -/
@[simp, grind =]
theorem totalEquiv_symm_apply_left {G X : Type*} [Group G] (θ : PartialMulAction G X)
    (p : {p : X × G × X // p.1 ∈ θ.act p.2.1 p.2.2}) :
    ((totalEquiv θ).symm p).left = ⟨p.1.2.2⟩ := rfl

/-- Target object of `(totalEquiv θ).symm p`. -/
@[simp, grind =]
theorem totalEquiv_symm_apply_right {G X : Type*} [Group G] (θ : PartialMulAction G X)
    (p : {p : X × G × X // p.1 ∈ θ.act p.2.1 p.2.2}) :
    ((totalEquiv θ).symm p).right = ⟨p.1.1⟩ := rfl

/-- Group label of `(totalEquiv θ).symm p`. -/
@[simp, grind =]
theorem totalEquiv_symm_apply_hom_val {G X : Type*} [Group G] (θ : PartialMulAction G X)
    (p : {p : X × G × X // p.1 ∈ θ.act p.2.1 p.2.2}) :
    ((totalEquiv θ).symm p).hom.1 = p.1.2.1 := rfl

/-- Homeomorphism between `Quiver.Total (TransformationObj θ)` and the subspace
$\{(y, g, x) \in X \times G \times X \mid y \in \theta_g(x)\}$. -/
@[expose]
def totalHomeomorph {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace G] [TopologicalSpace X] :
    Quiver.Total (TransformationObj θ) ≃ₜ {p : X × G × X // p.1 ∈ θ.act p.2.1 p.2.2} where
  toEquiv := totalEquiv θ
  continuous_toFun := continuous_induced_dom.subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val

/-- Underlying triple of `totalHomeomorph θ a`. -/
@[simp, grind =]
theorem totalHomeomorph_apply_val {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace G] [TopologicalSpace X] (a : Quiver.Total (TransformationObj θ)) :
    (totalHomeomorph θ a).1 = (a.right.val, a.hom.1, a.left.val) := rfl

/-- Inverse of `totalHomeomorph θ` coincides with `(totalEquiv θ).symm`. -/
@[simp, grind =]
theorem totalHomeomorph_symm_apply {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace G] [TopologicalSpace X] (p : {p : X × G × X // p.1 ∈ θ.act p.2.1 p.2.2}) :
    (totalHomeomorph θ).symm p = (totalEquiv θ).symm p := rfl

/-- The coordinate map `a ↦ (a.right.val, a.hom.1, a.left.val)` is a topological embedding of
`Quiver.Total (TransformationObj θ)` into $X \times G \times X$. -/
theorem isEmbedding_totalTransformationObj {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace G] [TopologicalSpace X] :
    IsEmbedding (fun a : Quiver.Total (TransformationObj θ) ↦
      (a.right.val, a.hom.1, a.left.val)) :=
  IsEmbedding.subtypeVal.comp (totalHomeomorph θ).isEmbedding

/-- Bijection between `Quiver.Total (TransformationObj θ)` and the domain pairs
$\{(g, x) \in G \times X \mid x \in \mathrm{dom}(\theta_g)\}$. -/
@[expose]
def totalDomEquiv {G X : Type*} [Group G] (θ : PartialMulAction G X) :
    Quiver.Total (TransformationObj θ) ≃ {p : G × X // p.2 ∈ θ.dom p.1} where
  toFun a := ⟨(a.hom.1, a.left.val), θ.mem_dom_iff_exists.mpr ⟨a.right.val, a.hom.2⟩⟩
  invFun p := ⟨⟨p.1.2⟩, ⟨(θ.act p.1.1 p.1.2).get (θ.mem_dom_iff.mp p.2)⟩,
    ⟨p.1.1, (Option.some_get _).symm⟩⟩
  left_inv a := by
    obtain ⟨⟨x⟩, ⟨y⟩, ⟨g, hg⟩⟩ := a
    have hy : (θ.act g x).get (θ.mem_dom_iff.mp (θ.mem_dom_iff_exists.mpr ⟨y, hg⟩)) = y :=
      Option.some.inj ((Option.some_get _).trans hg)
    have hmk : ∀ (y' : X) (hy' : y' ∈ θ.act g x), y' = y →
        (⟨⟨x⟩, ⟨y'⟩, ⟨g, hy'⟩⟩ : Quiver.Total (TransformationObj θ)) = ⟨⟨x⟩, ⟨y⟩, ⟨g, hg⟩⟩ := by
      rintro _ _ rfl
      rfl
    exact hmk _ _ hy
  right_inv _ := rfl

/-- Underlying pair `(a.hom.1, a.left.val)` of `totalDomEquiv θ a`. -/
@[simp, grind =]
theorem totalDomEquiv_apply_val {G X : Type*} [Group G] (θ : PartialMulAction G X)
    (a : Quiver.Total (TransformationObj θ)) :
    (totalDomEquiv θ a).1 = (a.hom.1, a.left.val) := rfl

/-- Source object of `(totalDomEquiv θ).symm p`. -/
@[simp, grind =]
theorem totalDomEquiv_symm_apply_left {G X : Type*} [Group G] (θ : PartialMulAction G X)
    (p : {p : G × X // p.2 ∈ θ.dom p.1}) :
    ((totalDomEquiv θ).symm p).left = ⟨p.1.2⟩ := rfl

/-- Underlying target point of `(totalDomEquiv θ).symm p`. -/
@[simp, grind =]
theorem totalDomEquiv_symm_apply_right_val {G X : Type*} [Group G] (θ : PartialMulAction G X)
    (p : {p : G × X // p.2 ∈ θ.dom p.1}) :
    ((totalDomEquiv θ).symm p).right.val = (θ.act p.1.1 p.1.2).get (θ.mem_dom_iff.mp p.2) := rfl

/-- Group label of `(totalDomEquiv θ).symm p`. -/
@[simp, grind =]
theorem totalDomEquiv_symm_apply_hom_val {G X : Type*} [Group G] (θ : PartialMulAction G X)
    (p : {p : G × X // p.2 ∈ θ.dom p.1}) :
    ((totalDomEquiv θ).symm p).hom.1 = p.1.1 := rfl

/-- Under joint continuity of `(g, x) ↦ (θ.act g x).getD x` on
`{p : G × X | p.2 ∈ θ.dom p.1}`, `totalDomEquiv` upgrades to a homeomorphism onto the domain
subspace `{p : G × X // p.2 ∈ θ.dom p.1}`. -/
@[expose]
def totalDomHomeomorphOfContinuousOn {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace G] [TopologicalSpace X]
    (hact : ContinuousOn (fun p : G × X ↦ (θ.act p.1 p.2).getD p.2)
      {p : G × X | p.2 ∈ θ.dom p.1}) :
    Quiver.Total (TransformationObj θ) ≃ₜ {p : G × X // p.2 ∈ θ.dom p.1} where
  toEquiv := totalDomEquiv θ
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_snd.comp
      (continuous_induced_dom (f := fun a : Quiver.Total (TransformationObj θ) ↦
        (a.right.val, a.hom.1, a.left.val)))
  continuous_invFun := by
    refine continuous_induced_rng.mpr ?_
    have hact_cont : Continuous fun p : {p : G × X // p.2 ∈ θ.dom p.1} ↦
        (θ.act p.1.1 p.1.2).get (θ.mem_dom_iff.mp p.2) := by
      refine (continuousOn_iff_continuous_domRestrict.mp hact).congr fun p ↦ ?_
      have hp : (θ.act p.1.1 p.1.2).get (θ.mem_dom_iff.mp p.2) ∈ θ.act p.1.1 p.1.2 :=
        (Option.some_get _).symm
      change (θ.act p.1.1 p.1.2).getD p.1.2 = _
      exact getD_act_of_mem θ hp
    exact hact_cont.prodMk ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp continuous_subtype_val))

/-- For a topological partial group action of a discrete group $G$, the partial action map
$(g, x) \mapsto (\theta_g(x)).\mathrm{getD}\; x$ is jointly continuous on
$\{(g, x) \in G \times X \mid x \in \mathrm{dom}(\theta_g)\}$. -/
theorem continuousOn_totalAct_of_discreteTopology {G X : Type*} [Group G]
    (θ : PartialMulAction G X) [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
    [IsTopological θ] :
    ContinuousOn (fun p : G × X ↦ (θ.act p.1 p.2).getD p.2)
      {p : G × X | p.2 ∈ θ.dom p.1} := by
  intro ⟨g, x⟩ hx
  have hcont : ContinuousAt (fun p : G × X ↦ (θ.act g p.2).getD p.2) (g, x) :=
    ((IsTopological.continuousOn_act g).continuousAt
      ((IsTopological.isOpen_dom g).mem_nhds hx)).comp continuousAt_snd
  have hev : (fun p : G × X ↦ (θ.act g p.2).getD p.2) =ᶠ[𝓝 (g, x)]
      (fun p : G × X ↦ (θ.act p.1 p.2).getD p.2) := by
    filter_upwards [((isOpen_discrete {g}).preimage continuous_fst).mem_nhds rfl] with p hp
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hp
    rw [hp]
  exact (hcont.congr hev).continuousWithinAt

/-- For a topological partial group action of a discrete group $G$,
`Quiver.Total (TransformationObj θ)` is homeomorphic to `{p : G × X // p.2 ∈ θ.dom p.1}`. -/
@[expose]
def totalDomHomeomorph {G X : Type*} [Group G] (θ : PartialMulAction G X) [TopologicalSpace G]
    [DiscreteTopology G] [TopologicalSpace X] [IsTopological θ] :
    Quiver.Total (TransformationObj θ) ≃ₜ {p : G × X // p.2 ∈ θ.dom p.1} :=
  totalDomHomeomorphOfContinuousOn θ (continuousOn_totalAct_of_discreteTopology θ)

/-- Underlying pair `(a.hom.1, a.left.val)` of `totalDomHomeomorph θ a`. -/
@[simp, grind =]
theorem totalDomHomeomorph_apply_val {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [IsTopological θ]
    (a : Quiver.Total (TransformationObj θ)) :
    (totalDomHomeomorph θ a).1 = (a.hom.1, a.left.val) := rfl

/-- Inverse of `totalDomHomeomorph θ` coincides with `(totalDomEquiv θ).symm`. -/
@[simp, grind =]
theorem totalDomHomeomorph_symm_apply {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [IsTopological θ]
    (p : {p : G × X // p.2 ∈ θ.dom p.1}) :
    (totalDomHomeomorph θ).symm p = (totalDomEquiv θ).symm p := rfl

/-- The source projection `Quiver.Total.left` on `TransformationObj θ` is continuous for any
topological spaces $G$ and $X$. -/
@[fun_prop]
theorem continuous_source_transformationObj {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace G] [TopologicalSpace X] :
    Continuous (Quiver.Total.left : Quiver.Total (TransformationObj θ) → TransformationObj θ) :=
  (objHomeomorph θ).isInducing.continuous_iff.mpr <|
    continuous_snd.comp (continuous_snd.comp
      (continuous_induced_dom (f := fun a : Quiver.Total (TransformationObj θ) ↦
        (a.right.val, a.hom.1, a.left.val))))

/-- With the object topology from $X$ and graph total-arrow topology in $X \times G \times X$,
`TransformationObj θ` is a topological groupoid (`TauCeti.IsTopologicalGroupoid`) for every
topological group $G$. -/
instance isTopologicalGroupoid_transformationObj {G X : Type*} [Group G]
    (θ : PartialMulAction G X) [TopologicalSpace G] [TopologicalSpace X] [IsTopologicalGroup G] :
    TauCeti.IsTopologicalGroupoid (TransformationObj θ) where
  continuous_source := continuous_source_transformationObj θ
  continuous_target :=
    (objHomeomorph θ).isInducing.continuous_iff.mpr <|
      continuous_fst.comp
        (continuous_induced_dom (f := fun a : Quiver.Total (TransformationObj θ) ↦
          (a.right.val, a.hom.1, a.left.val)))
  continuous_unit := continuous_induced_rng.mpr <|
    (objHomeomorph θ).continuous.prodMk (continuous_const.prodMk (objHomeomorph θ).continuous)
  continuous_inverse := continuous_induced_rng.mpr <| by
    have hcomp :
        (fun a : Quiver.Total (TransformationObj θ) ↦
          ((⟨a.right, a.left, CategoryTheory.inv a.hom⟩ :
            Quiver.Total (TransformationObj θ)).right.val,
           (⟨a.right, a.left, CategoryTheory.inv a.hom⟩ :
            Quiver.Total (TransformationObj θ)).hom.1,
           (⟨a.right, a.left, CategoryTheory.inv a.hom⟩ :
            Quiver.Total (TransformationObj θ)).left.val)) =
        fun a : Quiver.Total (TransformationObj θ) ↦ (a.left.val, a.hom.1⁻¹, a.right.val) := by
      funext a
      exact Prod.ext rfl (Prod.ext (transformationObj_inv_val θ a.hom) rfl)
    dsimp only [Function.comp_def]
    rw [hcomp]
    have hφ : Continuous (fun a : Quiver.Total (TransformationObj θ) ↦
        (a.right.val, a.hom.1, a.left.val)) := continuous_induced_dom
    exact (continuous_snd.comp (continuous_snd.comp hφ)).prodMk
      ((continuous_fst.comp (continuous_snd.comp hφ)).inv.prodMk (continuous_fst.comp hφ))
  continuous_comp := continuous_induced_rng.mpr <| by
    have hcomp :
        (fun p : {p : Quiver.Total (TransformationObj θ) ×
            Quiver.Total (TransformationObj θ) // p.1.right = p.2.left} ↦
          ((p.1.1.comp p.1.2 p.2).right.val, (p.1.1.comp p.1.2 p.2).hom.1,
            (p.1.1.comp p.1.2 p.2).left.val)) =
        fun p : {p : Quiver.Total (TransformationObj θ) ×
            Quiver.Total (TransformationObj θ) // p.1.right = p.2.left} ↦
          (p.1.2.right.val, p.1.2.hom.1 * p.1.1.hom.1, p.1.1.left.val) := by
      funext ⟨⟨a, b⟩, h⟩
      refine Prod.ext (congrArg TransformationObj.val (Quiver.Total.comp_right a b h))
        (Prod.ext ?_ (congrArg TransformationObj.val (Quiver.Total.comp_left a b h)))
      rw [Quiver.Total.comp_def]
      simp
    dsimp only [Function.comp_def]
    rw [hcomp]
    have hφ : Continuous (fun a : Quiver.Total (TransformationObj θ) ↦
        (a.right.val, a.hom.1, a.left.val)) := continuous_induced_dom
    have hc₁ : Continuous fun a : Quiver.Total (TransformationObj θ) ↦ a.right.val :=
      continuous_fst.comp hφ
    have hc₂ : Continuous fun a : Quiver.Total (TransformationObj θ) ↦ a.hom.1 :=
      continuous_fst.comp (continuous_snd.comp hφ)
    have hc₃ : Continuous fun a : Quiver.Total (TransformationObj θ) ↦ a.left.val :=
      continuous_snd.comp (continuous_snd.comp hφ)
    have hfst : Continuous fun p : {p : Quiver.Total (TransformationObj θ) ×
        Quiver.Total (TransformationObj θ) // p.1.right = p.2.left} ↦ p.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have hsnd : Continuous fun p : {p : Quiver.Total (TransformationObj θ) ×
        Quiver.Total (TransformationObj θ) // p.1.right = p.2.left} ↦ p.1.2 :=
      continuous_snd.comp continuous_subtype_val
    exact (hc₁.comp hsnd).prodMk (((hc₂.comp hsnd).mul (hc₂.comp hfst)).prodMk (hc₃.comp hfst))

end TransformationGroupoid

/-! ### Étale Charts, Separation, Local Compactness, and Witnesses -/

section EtaleAndProperties

/-- Fixed-label open source chart `sourceChart θ g` on `Quiver.Total (TransformationObj θ)` for a
topological partial group action of a discrete group $G$, identifying `{a | a.hom.1 = g}` with
`TransformationObj.val ⁻¹' θ.dom g`. -/
@[expose]
noncomputable def sourceChart {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [IsTopological θ] (g : G) :
    OpenPartialHomeomorph (Quiver.Total (TransformationObj θ)) (TransformationObj θ) where
  toFun := Quiver.Total.left
  invFun := fun x ↦
    @dite _ (x.val ∈ θ.dom g) (Classical.propDecidable _)
      (fun hx ↦ (totalDomEquiv θ).symm ⟨(g, x.val), hx⟩) (fun _ ↦ ⟨x, x, 𝟙 x⟩)
  source := {a | a.hom.1 = g}
  target := TransformationObj.val ⁻¹' θ.dom g
  map_source' := fun a ha ↦ by
    change a.left.val ∈ θ.dom g
    rw [← ha]
    exact θ.mem_dom_iff_exists.mpr ⟨a.right.val, a.hom.2⟩
  map_target' := fun x hx ↦ by
    have hx' : x.val ∈ θ.dom g := hx
    change (@dite _ (x.val ∈ θ.dom g) (Classical.propDecidable _)
      (fun h ↦ (totalDomEquiv θ).symm ⟨(g, x.val), h⟩) (fun _ ↦ ⟨x, x, 𝟙 x⟩)).hom.1 = g
    rw [dite_eq_left hx']
    rfl
  left_inv' := fun a ha ↦ by
    have hdom : a.left.val ∈ θ.dom g := by
      rw [← ha]
      exact θ.mem_dom_iff_exists.mpr ⟨a.right.val, a.hom.2⟩
    rw [dite_eq_left hdom]
    have hpair : (⟨(g, a.left.val), hdom⟩ : {p : G × X // p.2 ∈ θ.dom p.1}) =
        totalDomEquiv θ a := by
      ext
      · exact ha.symm
      · rfl
    rw [hpair]
    exact (totalDomEquiv θ).symm_apply_apply a
  right_inv' := fun x hx ↦ by
    have hx' : x.val ∈ θ.dom g := hx
    rw [dite_eq_left hx']
    rfl
  open_source := (isOpen_discrete {g}).preimage <|
    continuous_fst.comp (continuous_snd.comp
      (continuous_induced_dom (f := fun a : Quiver.Total (TransformationObj θ) ↦
        (a.right.val, a.hom.1, a.left.val))))
  open_target := (IsTopological.isOpen_dom g).preimage (objHomeomorph θ).continuous
  continuousOn_toFun := (continuous_source_transformationObj θ).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hdom :
        (TransformationObj.val ⁻¹' θ.dom g).domRestrict
          (fun x : TransformationObj θ ↦
            @dite _ (x.val ∈ θ.dom g) (Classical.propDecidable _)
              (fun hx ↦ (totalDomEquiv θ).symm ⟨(g, x.val), hx⟩) (fun _ ↦ ⟨x, x, 𝟙 x⟩)) =
        fun x : (TransformationObj.val ⁻¹' θ.dom g) ↦
          (totalDomHomeomorph θ).symm ⟨(g, x.1.val), x.2⟩ := by
      funext ⟨x, hx⟩
      exact dite_eq_left (hx : x.val ∈ θ.dom g)
    rw [hdom]
    exact (totalDomHomeomorph θ).symm.continuous.comp <| Continuous.subtype_mk
      (continuous_const.prodMk ((objHomeomorph θ).continuous.comp continuous_subtype_val)) _

/-- Application of `sourceChart θ g` returns the source object `a.left`. -/
@[simp, grind =]
theorem sourceChart_apply {G X : Type*} [Group G] (θ : PartialMulAction G X) [TopologicalSpace G]
    [DiscreteTopology G] [TopologicalSpace X] [IsTopological θ] (g : G)
    (a : Quiver.Total (TransformationObj θ)) :
    sourceChart θ g a = a.left := rfl

/-- The source of `sourceChart θ g` is the fixed-label slice `{a | a.hom.1 = g}`. -/
@[simp, grind =]
theorem sourceChart_source {G X : Type*} [Group G] (θ : PartialMulAction G X) [TopologicalSpace G]
    [DiscreteTopology G] [TopologicalSpace X] [IsTopological θ] (g : G) :
    (sourceChart θ g).source = {a | a.hom.1 = g} := rfl

/-- The target of `sourceChart θ g` is `TransformationObj.val ⁻¹' θ.dom g`. -/
@[simp, grind =]
theorem sourceChart_target {G X : Type*} [Group G] (θ : PartialMulAction G X) [TopologicalSpace G]
    [DiscreteTopology G] [TopologicalSpace X] [IsTopological θ] (g : G) :
    (sourceChart θ g).target = TransformationObj.val ⁻¹' θ.dom g := rfl

/-- On `x.val ∈ θ.dom g`, `(sourceChart θ g).symm x` gives the arrow labelled `g` out of `x`. -/
@[simp, grind =]
theorem sourceChart_symm_apply_of_mem {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [IsTopological θ] (g : G)
    {x : TransformationObj θ} (hx : x.val ∈ θ.dom g) :
    (sourceChart θ g).symm x = (totalDomEquiv θ).symm ⟨(g, x.val), hx⟩ := by
  dsimp only [sourceChart]
  exact dite_eq_left hx

/-- For a topological partial group action of a discrete group $G$, the source map
`Quiver.Total.left` on `TransformationObj θ` is a local homeomorphism. -/
theorem isLocalHomeomorph_source_transformationObj {G X : Type*} [Group G]
    (θ : PartialMulAction G X) [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
    [IsTopological θ] :
    IsLocalHomeomorph (Quiver.Total.left :
      Quiver.Total (TransformationObj θ) → TransformationObj θ) :=
  IsLocalHomeomorph.mk _ fun a ↦ ⟨sourceChart θ a.hom.1, rfl, fun _ _ ↦ rfl⟩

/-- For a topological partial group action of a discrete group $G$, the target map
`Quiver.Total.right` on `TransformationObj θ` is a local homeomorphism. -/
theorem isLocalHomeomorph_target_transformationObj {G X : Type*} [Group G]
    (θ : PartialMulAction G X) [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
    [IsTopological θ] :
    IsLocalHomeomorph (Quiver.Total.right :
      Quiver.Total (TransformationObj θ) → TransformationObj θ) :=
  (TauCeti.IsTopologicalGroupoid.isLocalHomeomorph_source_iff_target
    (TransformationObj θ)).mp (isLocalHomeomorph_source_transformationObj θ)

/-- If both $G$ and $X$ are Hausdorff, then `Quiver.Total (TransformationObj θ)` is Hausdorff. -/
instance instT2SpaceTotalTransformationObj {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace G] [TopologicalSpace X] [T2Space G] [T2Space X] :
    T2Space (Quiver.Total (TransformationObj θ)) :=
  (isEmbedding_totalTransformationObj θ).t2Space

/-- For a topological partial group action of a discrete group $G$, the total domain
$\{(g, x) \in G \times X \mid x \in \mathrm{dom}(\theta_g)\}$ is open in $G \times X$. -/
theorem isOpen_totalDom {G X : Type*} [Group G] (θ : PartialMulAction G X) [TopologicalSpace G]
    [DiscreteTopology G] [TopologicalSpace X] [IsTopological θ] :
    IsOpen {p : G × X | p.2 ∈ θ.dom p.1} := by
  have heq : {p : G × X | p.2 ∈ θ.dom p.1} = ⋃ g : G, ({g} : Set G) ×ˢ θ.dom g := by
    ext ⟨g, x⟩
    simp
  rw [heq]
  exact isOpen_iUnion fun g ↦ (isOpen_discrete {g}).prod (IsTopological.isOpen_dom g)

/-- For a topological partial group action of a discrete group $G$ on a locally compact space $X$,
the total arrow space `Quiver.Total (TransformationObj θ)` is locally compact. -/
instance instLocallyCompactSpaceTotalTransformationObj {G X : Type*} [Group G]
    (θ : PartialMulAction G X) [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
    [LocallyCompactSpace X] [IsTopological θ] :
    LocallyCompactSpace (Quiver.Total (TransformationObj θ)) := by
  have hdom : LocallyCompactSpace {p : G × X // p.2 ∈ θ.dom p.1} :=
    (isOpen_totalDom θ).locallyCompactSpace
  exact (totalDomHomeomorph θ).isOpenEmbedding.locallyCompactSpace

end EtaleAndProperties

/-! ### Concrete Non-Global and Joint-Continuity Sharpness Witnesses -/

section Witnesses

/-- With discrete topologies on `Multiplicative (ZMod 2)` and `finFourThreeSet`, the concrete
`[Nontrivial]` non-global partial action `zmodTwoFinThreePartialAction` is topological. -/
theorem isTopological_zmodTwoFinThreePartialAction :
    IsTopological zmodTwoFinThreePartialAction :=
  isTopological_of_discreteTopology zmodTwoFinThreePartialAction

/-- The concrete `[Nontrivial]` partial action `zmodTwoFinThreePartialAction` with discrete
topologies is topological yet not global, and its transformation groupoid is a locally compact,
Hausdorff, étale topological groupoid. -/
theorem isTopological_and_not_isGlobal_zmodTwoFinThreePartialAction :
    IsTopological zmodTwoFinThreePartialAction ∧
      ¬ zmodTwoFinThreePartialAction.IsGlobal :=
  ⟨isTopological_zmodTwoFinThreePartialAction, not_isGlobal_zmodTwoFinThreePartialAction⟩

/-- Action of `Multiplicative (ZMod 2)` on `Bool` swapping `false` and `true`. -/
@[expose, instance_reducible]
def boolSwapAction : MulAction (Multiplicative (ZMod 2)) Bool where
  smul g b := if g.toAdd = 0 then b else !b
  one_smul b := by
    change (if (1 : Multiplicative (ZMod 2)).toAdd = 0 then b else !b) = b
    simp
  mul_smul g h b := by
    obtain ⟨g, rfl⟩ := Multiplicative.ofAdd.surjective g
    obtain ⟨h, rfl⟩ := Multiplicative.ofAdd.surjective h
    change (if (Multiplicative.ofAdd g * Multiplicative.ofAdd h).toAdd = 0 then b else !b) =
      if (Multiplicative.ofAdd g).toAdd = 0 then
        (if (Multiplicative.ofAdd h).toAdd = 0 then b else !b)
      else !(if (Multiplicative.ofAdd h).toAdd = 0 then b else !b)
    fin_cases g <;> fin_cases h <;> cases b <;> rfl

/-- Sharpness witness for `totalDomHomeomorph`: equipping `G = Multiplicative (ZMod 2)` with the
indiscrete topology `⊤` and `X = Bool` with the discrete topology `⊥` yields a topological group `G`
and a partial action `θ` satisfying `IsTopological θ` (via `ContinuousConstSMul`) whose inverse
map `(totalDomEquiv θ).symm` is nevertheless discontinuous. -/
theorem not_continuous_totalDomEquiv_symm_indiscrete :
    let tG : TopologicalSpace (Multiplicative (ZMod 2)) := ⊤
    let tX : TopologicalSpace Bool := ⊥
    let θ := @ofMulAction (Multiplicative (ZMod 2)) Bool _ boolSwapAction
    @IsTopologicalGroup (Multiplicative (ZMod 2)) tG _ ∧
      @IsTopological (Multiplicative (ZMod 2)) Bool _ θ tX ∧
      ¬ @Continuous {p : Multiplicative (ZMod 2) × Bool // p.2 ∈ θ.dom p.1}
        (Quiver.Total (TransformationObj θ))
        (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceProd _ _ tG tX))
        (@instTopologicalSpaceTotalTransformationObj _ _ _ θ tG tX)
        (totalDomEquiv θ).symm := by
  intro tG tX θ
  have htG : @IsTopologicalGroup (Multiplicative (ZMod 2)) tG _ :=
    @isTopologicalGroup_of_indiscreteTopology _ tG _ ⟨rfl⟩
  have htθ : @IsTopological (Multiplicative (ZMod 2)) Bool _ θ tX :=
    @isTopological_of_discreteTopology _ _ _ θ tX ⟨rfl⟩
  refine ⟨htG, htθ, fun hcont ↦ ?_⟩
  let U : Set (Quiver.Total (TransformationObj θ)) :=
    {a | a.right.val = false ∧ a.left.val = false}
  have hUopen : @IsOpen (Quiver.Total (TransformationObj θ))
      (@instTopologicalSpaceTotalTransformationObj _ _ _ θ tG tX) U := by
    have hpre : U = (fun a : Quiver.Total (TransformationObj θ) ↦
        (a.right.val, a.hom.1, a.left.val)) ⁻¹'
        (({false} : Set Bool) ×ˢ (Set.univ : Set (Multiplicative (ZMod 2))) ×ˢ
          ({false} : Set Bool)) := by
      ext a
      simp [U]
    rw [hpre]
    have hopenProd : @IsOpen (Bool × Multiplicative (ZMod 2) × Bool)
        (@instTopologicalSpaceProd _ _ tX (@instTopologicalSpaceProd _ _ tG tX))
        (({false} : Set Bool) ×ˢ (Set.univ : Set (Multiplicative (ZMod 2))) ×ˢ
          ({false} : Set Bool)) :=
      @IsOpen.prod _ _ tX (@instTopologicalSpaceProd _ _ tG tX) _ _ (by trivial)
        (@IsOpen.prod _ _ tG tX _ _ (@isOpen_univ _ tG) (by trivial))
    exact (@continuous_induced_dom _ _
        (fun a : Quiver.Total (TransformationObj θ) ↦ (a.right.val, a.hom.1, a.left.val))
        (@instTopologicalSpaceProd _ _ tX (@instTopologicalSpaceProd _ _ tG tX))).isOpen_preimage
      _ hopenProd
  have hVopen : @IsOpen {p : Multiplicative (ZMod 2) × Bool // p.2 ∈ θ.dom p.1}
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceProd _ _ tG tX))
      ((totalDomEquiv θ).symm ⁻¹' U) :=
    hUopen.preimage hcont
  obtain ⟨W, hWopen, hWpre⟩ :=
    (isOpen_induced_iff (f := (Subtype.val :
      {p : Multiplicative (ZMod 2) × Bool // p.2 ∈ θ.dom p.1} → Multiplicative (ZMod 2) × Bool))
      (t := @instTopologicalSpaceProd _ _ tG tX)).mp hVopen
  have h1dom : false ∈ θ.dom (1 : Multiplicative (ZMod 2)) := by
    simp [θ]
  have h1in : (⟨((1 : Multiplicative (ZMod 2)), false), h1dom⟩ :
      {p : Multiplicative (ZMod 2) × Bool // p.2 ∈ θ.dom p.1}) ∈
      (totalDomEquiv θ).symm ⁻¹' U := by
    change ((totalDomEquiv θ).symm ⟨(1, false), h1dom⟩).right.val = false ∧
      ((totalDomEquiv θ).symm ⟨(1, false), h1dom⟩).left.val = false
    refine ⟨?_, rfl⟩
    apply Option.some.inj
    have hmem : ((totalDomEquiv θ).symm ⟨(1, false), h1dom⟩).right.val ∈
        θ.act (1 : Multiplicative (ZMod 2)) false :=
      ((totalDomEquiv θ).symm ⟨(1, false), h1dom⟩).hom.2
    rw [Option.mem_def, θ.act_one_apply] at hmem
    exact hmem.symm
  rw [← hWpre] at h1in
  obtain ⟨A, B, hAopen, h1A, _, hBmem, hAB⟩ :=
    (@mem_nhds_prod_iff' _ _ tG tX (1 : Multiplicative (ZMod 2)) false W).mp
      (@IsOpen.mem_nhds _ (@instTopologicalSpaceProd _ _ tG tX) _ _ hWopen h1in)
  have hAuniv : A = Set.univ := by
    rcases (TopologicalSpace.isOpen_top_iff A).mp hAopen with rfl | rfl
    · simp at h1A
    · rfl
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hg₁dom : false ∈ θ.dom g₁ := by
    simp [θ, act_ofMulAction]
  have hg₁W : (g₁, false) ∈ W := hAB ⟨hAuniv ▸ Set.mem_univ g₁, hBmem⟩
  have hg₁in : (⟨(g₁, false), hg₁dom⟩ :
      {p : Multiplicative (ZMod 2) × Bool // p.2 ∈ θ.dom p.1}) ∈
      (totalDomEquiv θ).symm ⁻¹' U := by
    rw [← hWpre]
    exact hg₁W
  have hright : ((totalDomEquiv θ).symm ⟨(g₁, false), hg₁dom⟩).right.val = false := hg₁in.1
  have hmem : ((totalDomEquiv θ).symm ⟨(g₁, false), hg₁dom⟩).right.val ∈ θ.act g₁ false :=
    ((totalDomEquiv θ).symm ⟨(g₁, false), hg₁dom⟩).hom.2
  rw [hright] at hmem
  let _ := boolSwapAction
  have hsmul : g₁ • false = false := by
    simpa [θ, act_ofMulAction, g₁] using hmem
  change (if g₁.toAdd = 0 then false else !false) = false at hsmul
  have hg₁ne : g₁.toAdd ≠ 0 := by decide
  rw [ite_eq_right hg₁ne] at hsmul
  exact Bool.noConfusion hsmul

/-- On the nontrivial non-global partial action `zmodTwoFinThreePartialAction`, the transformation
groupoid `TransformationObj zmodTwoFinThreePartialAction` is Hausdorff, locally compact, and étale
as a topological groupoid. -/
theorem transformationObj_zmodTwoFinThree_properties :
    TauCeti.IsTopologicalGroupoid (TransformationObj zmodTwoFinThreePartialAction) ∧
      T2Space (Quiver.Total (TransformationObj zmodTwoFinThreePartialAction)) ∧
      LocallyCompactSpace (Quiver.Total (TransformationObj zmodTwoFinThreePartialAction)) ∧
      IsLocalHomeomorph (Quiver.Total.left :
        Quiver.Total (TransformationObj zmodTwoFinThreePartialAction) →
          TransformationObj zmodTwoFinThreePartialAction) ∧
      IsLocalHomeomorph (Quiver.Total.right :
        Quiver.Total (TransformationObj zmodTwoFinThreePartialAction) →
          TransformationObj zmodTwoFinThreePartialAction) := by
  let _ : IsTopological zmodTwoFinThreePartialAction :=
    isTopological_zmodTwoFinThreePartialAction
  exact ⟨inferInstance, inferInstance, inferInstance,
    isLocalHomeomorph_source_transformationObj zmodTwoFinThreePartialAction,
    isLocalHomeomorph_target_transformationObj zmodTwoFinThreePartialAction⟩

end Witnesses

end PaperLib.PartialMulAction
