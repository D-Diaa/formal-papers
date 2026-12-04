module

public import PaperLib.Dynamics.Topological.PartialAction.Basic
public import PaperLib.Topology.EtaleGroupoid.Effective
public import Mathlib.Analysis.Normed.Field.Basic

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Topological Freeness, Strong Topological Freeness, and Groupoid Effectiveness

Extending `PaperLib.Dynamics.Topological.PartialAction.Basic` and building on
`PaperLib.Topology.EtaleGroupoid.Effective`, this module develops the pointwise and global
topological freeness theory of topological partial group actions and proves their exact equivalence
with effectiveness and joint effectiveness of the Abadie transformation groupoid $G_\theta$:

1. **Étale structure of the transformation groupoid
   (`PaperLib.PartialMulAction.instIsEtaleGroupoidTransformationObj`)**: for any topological
   partial action $\theta$ of a discrete group $G$ on a topological space $X$,
   `TransformationObj θ` is an étale topological groupoid (`TopologicalGroupoid.IsEtaleGroupoid`)
   whose fixed-label source slices `(sourceChart θ g).source` are open bisections.
2. **Topological freeness (`PaperLib.PartialMulAction.IsTopologicallyFreeAt`,
   `PaperLib.PartialMulAction.IsTopologicallyFree`)**: pointwise and global topological freeness,
   neighborhood and fixed-point-interior characterizations under `IsTopological θ` (via domain
   shrinking into $\mathrm{dom}(\theta_g)$), comparison with global actions, and the exact
   equivalence `isTopologicallyFreeAt_iff_isEffectiveAt` /
   `isTopologicallyFree_iff_isEffectiveGroupoid` with effectiveness of $G_\theta$ (requiring no
   Hausdorff assumption).
3. **Strong and relative strong topological freeness
   (`PaperLib.PartialMulAction.IsStronglyTopologicallyFreeAt`,
   `PaperLib.PartialMulAction.IsStronglyTopologicallyFree`,
   `PaperLib.PartialMulAction.IsRelativelyStronglyTopologicallyFree`)**: simultaneous separation of
   finite families of non-identity isotropy elements on a common nearby point inside their domains,
   and the exact equivalences `isStronglyTopologicallyFreeAt_iff_isJointlyEffectiveAt` and
   `isRelativelyStronglyTopologicallyFree_iff_isJointlyEffectiveWhereEffective` with joint
   effectiveness of $G_\theta$.
4. **Hausdorff and cyclic-stabilizer criteria**: on any Hausdorff space $X$, strong topological
   freeness holds on every open subset of the topologically free locus (and everywhere when $\theta$
   is topologically free). Without any separation assumption on $X$, isomorphism of point
   stabilizers `stabilizer θ x` with isotropy vertex groups of $G_\theta$ implies relative strong
   topological freeness whenever every stabilizer is trivial or infinite cyclic, and in particular
   for every topological partial action of `Multiplicative ℤ`.
5. **Concrete `[Nontrivial]` and sharpness witnesses**: non-global discrete topological freeness on
   `zmodTwoFinThreePartialAction`; non-free, non-global dyadic scaling on `(-2, 1) ⊆ ℝ`; partial
   topological freeness failing at a fixed point on `Fin 3`; Exel's cross in $\mathbb{R}^2$ as a
   locally compact Hausdorff counterexample to relative strong topological freeness; and an
   indiscrete `Fin 5` witness showing that global topological freeness does not imply strong
   topological freeness without Hausdorffness.

## Main definitions

- `PaperLib.PartialMulAction.instIsEtaleGroupoidTransformationObj`: étale groupoid structure on
  `TransformationObj θ`.
- `PaperLib.PartialMulAction.IsTopologicallyFreeAt`,
  `PaperLib.PartialMulAction.IsTopologicallyFree`: pointwise and global topological freeness.
- `PaperLib.PartialMulAction.IsStronglyTopologicallyFreeAt`,
  `PaperLib.PartialMulAction.IsStronglyTopologicallyFree`,
  `PaperLib.PartialMulAction.IsRelativelyStronglyTopologicallyFree`: strong and relative strong
  topological freeness.
- `PaperLib.PartialMulAction.stabilizer`,
  `PaperLib.PartialMulAction.vertexGroupEquivStabilizer`: point stabilizers and their canonical
  isomorphisms with isotropy vertex groups of `TransformationObj θ`.
- `PaperLib.PartialMulAction.dyadicRealAction`,
  `PaperLib.PartialMulAction.dyadicIntervalPartialAction`,
  `PaperLib.PartialMulAction.finThreeSwapAction`,
  `PaperLib.PartialMulAction.finThreeSwapPartialAction`, `PaperLib.PartialMulAction.ExelCross`,
  `PaperLib.PartialMulAction.exelCrossPerm`, `PaperLib.PartialMulAction.exelCrossPartialAction`:
  concrete witness carriers and actions.

## Main results

- `PaperLib.PartialMulAction.isOpenBisection_sourceChart_source`: fixed-label open bisections of
  `TransformationObj θ`.
- `PaperLib.PartialMulAction.isTopologicallyFreeAt_iff_nhds`,
  `PaperLib.PartialMulAction.isTopologicallyFreeAt_iff_not_mem_interior`,
  `PaperLib.PartialMulAction.isTopologicallyFree_iff_interior_eq_empty`,
  `PaperLib.PartialMulAction.isTopologicallyFreeAt_iff_isEffectiveAt`,
  `PaperLib.PartialMulAction.mem_effectiveUnits_transformationObj_iff`,
  `PaperLib.PartialMulAction.isTopologicallyFree_iff_isEffectiveGroupoid`: topological freeness
  characterizations and equivalence with groupoid effectiveness.
- `PaperLib.PartialMulAction.isStronglyTopologicallyFreeAt_iff_isJointlyEffectiveAt` and
  `isRelativelyStronglyTopologicallyFree_iff_isJointlyEffectiveWhereEffective`
  (in `PaperLib.PartialMulAction`): equivalence between strong / relative strong topological
  freeness and joint effectiveness.
- `PaperLib.PartialMulAction.isStronglyTopologicallyFreeAt_of_mem_open_subset`,
  `PaperLib.PartialMulAction.IsTopologicallyFree.isStronglyTopologicallyFree`,
  `PaperLib.PartialMulAction.isRelativelyStronglyTopologicallyFree_of_cyclic_stabilizer`,
  `PaperLib.PartialMulAction.isRelativelyStronglyTopologicallyFree_multiplicative_int`: Hausdorff
  and cyclic-isotropy criteria.
- `PaperLib.PartialMulAction.isTopologicallyFree_zmodTwoFinThreePartialAction`,
  `PaperLib.PartialMulAction.isStronglyTopologicallyFree_zmodTwoFinThreePartialAction`,
  `PaperLib.PartialMulAction.not_isRelativelyStronglyTopologicallyFree_exelCross`, and
  `exists_isTopologicallyFree_not_isStronglyTopologicallyFree_nonHausdorff`
  (in `PaperLib.PartialMulAction`): positive, negative, and sharpness witnesses.

## References

- F. Abadie, *On partial actions and groupoids*, Proc. Amer. Math. Soc. **132** (2004),
  1037–1047 (electronic pub. 2003), DOI `10.1090/S0002-9939-03-07300-3`.
- R. Exel, *Partial actions of groups and actions of inverse semigroups*, Proc. Amer. Math. Soc.
  **126** (1998), 3481–3494, DOI `10.1090/S0002-9939-98-04575-4`.
- R. Exel, *Partial Dynamical Systems, Fell Bundles and Applications*, Mathematical Surveys and
  Monographs, vol. 224, American Mathematical Society, 2017, DOI `10.1090/surv/224`.
- J. Renault, *A Groupoid Approach to $C^*$-Algebras*, Lecture Notes in Mathematics, vol. 793,
  Springer, 1980, DOI `10.1007/BFb0091072`.
- B. Steinberg, *A groupoid approach to discrete inverse semigroup algebras*, Adv. Math. **223**
  (2010), 689–727, DOI `10.1016/j.aim.2009.09.001`.
-/

public section

open CategoryTheory Filter Set Topology

namespace PaperLib.PartialMulAction

open _root_.PartialMulAction

/-! ### Étale Structure and Fixed-Label Open Bisections of `TransformationObj θ` -/

section EtaleTransformationGroupoid

/-- For a topological partial group action `θ` of a discrete group `G`, the transformation
groupoid `TransformationObj θ` is an étale topological groupoid
(`TopologicalGroupoid.IsEtaleGroupoid`). -/
instance instIsEtaleGroupoidTransformationObj {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [IsTopological θ] :
    TopologicalGroupoid.IsEtaleGroupoid (TransformationObj θ) where
  isLocalHomeomorph_source := isLocalHomeomorph_source_transformationObj θ

/-- For each group element `g : G`, the fixed-label slice `(sourceChart θ g).source`
(`{a : Quiver.Total (TransformationObj θ) | a.hom.1 = g}`) is an open bisection of
`TransformationObj θ`. -/
theorem isOpenBisection_sourceChart_source {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [IsTopological θ] (g : G) :
    TopologicalGroupoid.IsOpenBisection (sourceChart θ g).source := by
  refine ⟨(sourceChart θ g).open_source, (sourceChart θ g).injOn, ?_⟩
  intro a ha b hb hr
  have hag : a.hom.1 = g := ha
  have hbg : b.hom.1 = g := hb
  have hainv : a.left.val ∈ θ.act g⁻¹ a.right.val := by
    rw [θ.mem_act_inv_iff, ← hag]
    exact a.hom.2
  have hbinv : b.left.val ∈ θ.act g⁻¹ b.right.val := by
    rw [θ.mem_act_inv_iff, ← hbg]
    exact b.hom.2
  rw [← hr] at hbinv
  have hleft : a.left = b.left := by
    apply TransformationObj.ext
    exact Option.some.inj (hainv.symm.trans hbinv)
  obtain ⟨xa, ya, ga⟩ := a
  obtain ⟨xb, yb, gb⟩ := b
  dsimp only at hleft hr hag hbg
  subst hleft
  subst hr
  have hga : ga = gb := Subtype.ext (hag.trans hbg.symm)
  subst hga
  rfl

private lemma sourceChart_symm_right_eq_iff {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [IsTopological θ] (g : G)
    {x : X} (hx : x ∈ θ.dom g) :
    ((sourceChart θ g).symm ⟨x⟩).right = ⟨x⟩ ↔ x ∈ θ.act g x := by
  rw [sourceChart_symm_apply_of_mem θ g hx]
  have hmem : (((totalDomEquiv θ).symm ⟨(g, x), hx⟩).right.val) ∈ θ.act g x := by
    rw [totalDomEquiv_symm_apply_right_val θ]
    exact (Option.some_get _).symm
  refine ⟨fun h ↦ ?_, fun hxact ↦ TransformationObj.ext ?_⟩
  · have hv : ((totalDomEquiv θ).symm ⟨(g, x), hx⟩).right.val = x :=
      congrArg TransformationObj.val h
    rw [Option.mem_def] at hmem ⊢
    rw [hmem, Option.some.injEq, hv]
  · rw [totalDomEquiv_symm_apply_right_val θ]
    exact Option.some.inj ((Option.some_get (θ.mem_dom_iff.mp hx)).trans hxact)

end EtaleTransformationGroupoid

/-! ### Topological Freeness and Effectiveness of `TransformationObj θ` -/

section TopologicalFreeness

/-- A partial group action `θ` of `G` on a topological space `X` is *topologically free at*
`x : X` if for every non-identity `g : G` fixing `x` (`x ∈ θ.dom g` and `x ∈ θ.act g x`) and
every open neighborhood `U` of `x`, there exists `y ∈ U` such that `y ∈ θ.dom g` and
`y ∉ θ.act g y`. -/
@[expose]
def IsTopologicallyFreeAt {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] (x : X) : Prop :=
  ∀ g : G, g ≠ 1 → x ∈ θ.dom g → x ∈ θ.act g x →
    ∀ U : Set X, IsOpen U → x ∈ U → ∃ y ∈ U, y ∈ θ.dom g ∧ y ∉ θ.act g y

/-- Definitional unfolding of `PaperLib.PartialMulAction.IsTopologicallyFreeAt`. -/
theorem isTopologicallyFreeAt_def {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] (x : X) :
    IsTopologicallyFreeAt θ x =
      (∀ g : G, g ≠ 1 → x ∈ θ.dom g → x ∈ θ.act g x →
        ∀ U : Set X, IsOpen U → x ∈ U → ∃ y ∈ U, y ∈ θ.dom g ∧ y ∉ θ.act g y) :=
  rfl

/-- Logical characterization of `PaperLib.PartialMulAction.IsTopologicallyFreeAt`. -/
@[grind =]
theorem isTopologicallyFreeAt_iff {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] {x : X} :
    IsTopologicallyFreeAt θ x ↔
      ∀ g : G, g ≠ 1 → x ∈ θ.dom g → x ∈ θ.act g x →
        ∀ U : Set X, IsOpen U → x ∈ U → ∃ y ∈ U, y ∈ θ.dom g ∧ y ∉ θ.act g y :=
  Iff.rfl

/-- For a topological partial action `θ`, topological freeness at `x` is equivalent to the
neighborhood condition dropping `x ∈ θ.dom g` and `y ∈ θ.dom g` (since `θ.dom g` is open). -/
theorem isTopologicallyFreeAt_iff_open_not_mem_act {G X : Type*} [Group G]
    (θ : PartialMulAction G X) [TopologicalSpace X] [IsTopological θ] {x : X} :
    IsTopologicallyFreeAt θ x ↔
      ∀ g : G, g ≠ 1 → x ∈ θ.act g x →
        ∀ U : Set X, IsOpen U → x ∈ U → ∃ y ∈ U, y ∉ θ.act g y := by
  refine ⟨fun h g hg hxact U hUo hxU ↦ ?_, fun h g hg hxdom hxact U hUo hxU ↦ ?_⟩
  · obtain ⟨y, hyU, -, hny⟩ := h g hg (θ.mem_dom_iff_exists.mpr ⟨x, hxact⟩) hxact U hUo hxU
    exact ⟨y, hyU, hny⟩
  · obtain ⟨y, ⟨hyU, hydom⟩, hny⟩ :=
      h g hg hxact (U ∩ θ.dom g) (hUo.inter (IsTopological.isOpen_dom g)) ⟨hxU, hxdom⟩
    exact ⟨y, hyU, hydom, hny⟩

/-- Neighborhood-filter characterization of `PaperLib.PartialMulAction.IsTopologicallyFreeAt` using
the evaluated action `(θ.act g y).getD y` on `θ.dom g`. -/
theorem isTopologicallyFreeAt_iff_nhds {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] {x : X} :
    IsTopologicallyFreeAt θ x ↔
      ∀ g : G, g ≠ 1 → x ∈ θ.act g x →
        ∀ U ∈ 𝓝 x, ∃ y ∈ U, y ∈ θ.dom g ∧ (θ.act g y).getD y ≠ y := by
  refine ⟨fun h g hg hxact U hU ↦ ?_, fun h g hg _ hxact U hUo hxU ↦ ?_⟩
  · obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    obtain ⟨y, hyV, hydom, hny⟩ :=
      h g hg (θ.mem_dom_iff_exists.mpr ⟨x, hxact⟩) hxact V hVo hxV
    refine ⟨y, hVU hyV, hydom, fun heq ↦ hny ?_⟩
    obtain ⟨z, hz⟩ := θ.mem_dom_iff_exists.mp hydom
    rw [Option.mem_def.mp hz] at heq
    exact (heq : z = y) ▸ hz
  · obtain ⟨y, hyU, hydom, hny⟩ := h g hg hxact U (hUo.mem_nhds hxU)
    refine ⟨y, hyU, hydom, fun hyact ↦ hny ?_⟩
    rw [Option.mem_def.mp hyact]
    rfl

/-- A topological partial group action `θ` is topologically free at `x` if and only if for
every `g ≠ 1`, `x` does not lie in the interior of the fixed-point set `{y | y ∈ θ.act g y}`. -/
theorem isTopologicallyFreeAt_iff_not_mem_interior {G X : Type*} [Group G]
    (θ : PartialMulAction G X) [TopologicalSpace X] [IsTopological θ] {x : X} :
    IsTopologicallyFreeAt θ x ↔
      ∀ g : G, g ≠ 1 → x ∉ interior {y : X | y ∈ θ.act g y} := by
  rw [isTopologicallyFreeAt_iff_open_not_mem_act θ]
  refine ⟨fun h g hg hxint ↦ ?_, fun h g hg _ U hUo hxU ↦ ?_⟩
  · obtain ⟨y, hyU, hny⟩ := h g hg (interior_subset hxint) (interior {y : X | y ∈ θ.act g y})
      isOpen_interior hxint
    exact hny (interior_subset hyU)
  · by_contra hsub
    push Not at hsub
    exact h g hg (mem_interior.mpr ⟨U, hsub, hUo, hxU⟩)

/-- A partial group action `θ` of `G` on a topological space `X` is *topologically free* if it
is topologically free at every point `x : X`. -/
@[expose]
def IsTopologicallyFree {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] : Prop :=
  ∀ x : X, IsTopologicallyFreeAt θ x

/-- Definitional unfolding of `PaperLib.PartialMulAction.IsTopologicallyFree`. -/
theorem isTopologicallyFree_def {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] :
    IsTopologicallyFree θ = (∀ x : X, IsTopologicallyFreeAt θ x) :=
  rfl

/-- Logical characterization of `PaperLib.PartialMulAction.IsTopologicallyFree`. -/
@[grind =]
theorem isTopologicallyFree_iff {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] :
    IsTopologicallyFree θ ↔ ∀ x : X, IsTopologicallyFreeAt θ x :=
  Iff.rfl

/-- A topological partial action `θ` is topologically free if and only if for every `g ≠ 1`,
the fixed-point set `{y | y ∈ θ.act g y}` has empty interior. -/
theorem isTopologicallyFree_iff_interior_eq_empty {G X : Type*} [Group G]
    (θ : PartialMulAction G X) [TopologicalSpace X] [IsTopological θ] :
    IsTopologicallyFree θ ↔ ∀ g : G, g ≠ 1 → interior {y : X | y ∈ θ.act g y} = ∅ := by
  simp only [isTopologicallyFree_iff, isTopologicallyFreeAt_iff_not_mem_interior,
    Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h g hg x ↦ h x g hg, fun h x g hg ↦ h g hg x⟩

/-- A topological partial action `θ` is topologically free if and only if for every `g ≠ 1`,
the non-fixed points in `θ.dom g` are dense in `θ.dom g`. -/
theorem isTopologicallyFree_iff_subset_closure {G X : Type*} [Group G]
    (θ : PartialMulAction G X) [TopologicalSpace X] [IsTopological θ] :
    IsTopologicallyFree θ ↔
      ∀ g : G, g ≠ 1 → θ.dom g ⊆ closure {y : X | y ∈ θ.dom g ∧ y ∉ θ.act g y} := by
  rw [isTopologicallyFree_iff_interior_eq_empty θ]
  refine ⟨fun h g hg x hxdom ↦ ?_, fun h g hg ↦ ?_⟩
  · rw [mem_closure_iff]
    intro U hUo hxU
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hdisj
    have hsub : U ∩ θ.dom g ⊆ {y : X | y ∈ θ.act g y} := by
      intro y ⟨hyU, hydom⟩
      by_contra hny
      exact hdisj y ⟨hyU, hydom, hny⟩
    have hxint : x ∈ interior {y : X | y ∈ θ.act g y} :=
      mem_interior.mpr ⟨U ∩ θ.dom g, hsub, hUo.inter (IsTopological.isOpen_dom g), ⟨hxU, hxdom⟩⟩
    rw [h g hg] at hxint
    exact hxint
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x hxint
    have hxdom : x ∈ θ.dom g := θ.mem_dom_iff_exists.mpr ⟨x, interior_subset hxint⟩
    obtain ⟨y, hyint, _, hny⟩ :=
      mem_closure_iff.mp (h g hg hxdom) _ isOpen_interior hxint
    exact hny (interior_subset hyint)

/-- For a global group action `MulAction G X`, `IsTopologicallyFree (ofMulAction G X)` holds if
and only if `interior (MulAction.fixedBy X g) = ∅` for every `g ≠ 1`. -/
theorem isTopologicallyFree_ofMulAction_iff {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] :
    IsTopologicallyFree (ofMulAction G X) ↔
      ∀ g : G, g ≠ 1 → interior (MulAction.fixedBy X g) = ∅ := by
  have hfix : ∀ g : G, {y : X | y ∈ (ofMulAction G X).act g y} = MulAction.fixedBy X g := by
    intro g
    ext y
    simp [act_ofMulAction]
  constructor
  · intro h g hg
    rw [← hfix g, Set.eq_empty_iff_forall_notMem]
    intro x hxint
    have hxdom : x ∈ (ofMulAction G X).dom g := by simp [act_ofMulAction]
    obtain ⟨y, hyint, -, hny⟩ := h x g hg hxdom (interior_subset hxint)
      (interior {y : X | y ∈ (ofMulAction G X).act g y}) isOpen_interior hxint
    exact hny (interior_subset hyint)
  · intro h x g hg _ _ U hUo hxU
    by_contra hnone
    push Not at hnone
    have hsub : U ⊆ MulAction.fixedBy X g := fun y hyU ↦ by
      simpa [act_ofMulAction] using hnone y hyU (by simp [act_ofMulAction])
    have hxint : x ∈ interior (MulAction.fixedBy X g) := mem_interior.mpr ⟨U, hsub, hUo, hxU⟩
    rw [h g hg] at hxint
    exact hxint

/-- A topological partial group action `θ` of a discrete group `G` is topologically free at `x`
if and only if its transformation groupoid `TransformationObj θ` is effective at `⟨x⟩`. -/
theorem isTopologicallyFreeAt_iff_isEffectiveAt {G X : Type*} [Group G]
    (θ : PartialMulAction G X) [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
    [IsTopological θ] (x : X) :
    IsTopologicallyFreeAt θ x ↔ TopologicalGroupoid.IsEffectiveAt (TransformationObj θ) ⟨x⟩ := by
  rw [isTopologicallyFreeAt_iff_not_mem_interior θ, TopologicalGroupoid.isEffectiveAt_iff]
  have hineff : ∀ (g : G) (hg : x ∈ θ.act g x),
      ((⟨⟨x⟩, ⟨x⟩, (⟨g, hg⟩ : (⟨x⟩ : TransformationObj θ) ⟶ ⟨x⟩)⟩ :
          Quiver.Total (TransformationObj θ)) ∈
        TauCeti.ineffectiveArrows (TransformationObj θ)) ↔
      x ∈ interior {y : X | y ∈ θ.act g y} := by
    intro g hg
    have hxdom : x ∈ θ.dom g := θ.mem_dom_iff_exists.mpr ⟨x, hg⟩
    let s := sourceChart θ g
    have hxtgt : (⟨x⟩ : TransformationObj θ) ∈ s.target := hxdom
    have hcont : ContinuousAt s.symm ⟨x⟩ :=
      s.continuousOn_invFun.continuousAt (s.open_target.mem_nhds hxtgt)
    have hsymm : s.symm ⟨x⟩ =
        (⟨⟨x⟩, ⟨x⟩, (⟨g, hg⟩ : (⟨x⟩ : TransformationObj θ) ⟶ ⟨x⟩)⟩ :
          Quiver.Total (TransformationObj θ)) := by
      rw [sourceChart_symm_apply_of_mem θ g hxdom]
      have hpair : (⟨(g, x), hxdom⟩ : {p : G × X // p.2 ∈ θ.dom p.1}) =
          totalDomEquiv θ ⟨⟨x⟩, ⟨x⟩, ⟨g, hg⟩⟩ := rfl
      rw [hpair]
      exact (totalDomEquiv θ).symm_apply_apply _
    have hleft : ∀ᶠ y in 𝓝 (⟨x⟩ : TransformationObj θ), (s.symm y).left = y := by
      filter_upwards [s.open_target.mem_nhds hxtgt] with y hy
      exact s.right_inv hy
    rw [TauCeti.mem_ineffectiveArrows_iff_eventually_right_eq
      (isLocalHomeomorph_source_transformationObj θ) hcont hsymm hleft]
    have hdom_nhds : ∀ᶠ y in 𝓝 (⟨x⟩ : TransformationObj θ), y.val ∈ θ.dom g :=
      s.open_target.mem_nhds hxtgt
    have hev : (∀ᶠ y in 𝓝 (⟨x⟩ : TransformationObj θ), (s.symm y).right = y) ↔
        ∀ᶠ y in 𝓝 (⟨x⟩ : TransformationObj θ), y.val ∈ θ.act g y.val := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · filter_upwards [h, hdom_nhds] with y hy hydom
        exact (sourceChart_symm_right_eq_iff θ g hydom).mp hy
      · filter_upwards [h, hdom_nhds] with y hy hydom
        exact (sourceChart_symm_right_eq_iff θ g hydom).mpr hy
    rw [hev, mem_interior_iff_mem_nhds]
    exact ⟨fun h ↦ (objHomeomorph θ).symm.continuous.continuousAt.tendsto.eventually h,
      fun h ↦ (objHomeomorph θ).continuous.continuousAt.tendsto.eventually h⟩
  constructor
  · intro h f hf
    obtain ⟨g, hg⟩ := f
    by_contra hne
    have hgne : g ≠ 1 := fun h1 ↦ hne (Subtype.ext h1)
    exact h g hgne ((hineff g hg).mp hf)
  · intro h g hgne hxint
    have hxact : x ∈ θ.act g x := interior_subset hxint
    have hid := h ⟨g, hxact⟩ ((hineff g hxact).mpr hxint)
    exact hgne (congrArg Subtype.val hid)

/-- Under a topological partial group action `θ` of a discrete group `G`, the effective unit locus
`TopologicalGroupoid.effectiveUnits (TransformationObj θ)` consists precisely of those `x` whose
underlying point `x.val` is topologically free. -/
@[grind =]
theorem mem_effectiveUnits_transformationObj_iff {G X : Type*} [Group G]
    (θ : PartialMulAction G X) [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
    [IsTopological θ] (x : TransformationObj θ) :
    x ∈ TopologicalGroupoid.effectiveUnits (TransformationObj θ) ↔
      IsTopologicallyFreeAt θ x.val := by
  rw [TopologicalGroupoid.mem_effectiveUnits_iff]
  exact (isTopologicallyFreeAt_iff_isEffectiveAt θ x.val).symm

/-- A topological partial group action `θ` of a discrete group `G` is topologically free if and
only if its transformation groupoid `TransformationObj θ` is an effective étale groupoid. -/
theorem isTopologicallyFree_iff_isEffectiveGroupoid {G X : Type*} [Group G]
    (θ : PartialMulAction G X) [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
    [IsTopological θ] :
    IsTopologicallyFree θ ↔ TopologicalGroupoid.IsEffectiveGroupoid (TransformationObj θ) := by
  rw [TopologicalGroupoid.isEffectiveGroupoid_iff_forall_isEffectiveAt, isTopologicallyFree_iff θ]
  exact ⟨fun h ⟨x⟩ ↦ (isTopologicallyFreeAt_iff_isEffectiveAt θ x).mp (h x),
    fun h x ↦ (isTopologicallyFreeAt_iff_isEffectiveAt θ x).mpr (h ⟨x⟩)⟩

end TopologicalFreeness

/-! ### Strong Topological Freeness, Relative Strong Topological Freeness, and Joint Effectiveness
-/

section StrongTopologicalFreeness

/-- A partial group action `θ` of `G` on a topological space `X` is *strongly topologically free
at* `x : X` if for every finite tuple `g : Fin n → G` of non-identity group elements fixing `x`
(`x ∈ θ.dom (g i)` and `x ∈ θ.act (g i) x`) and every open neighborhood `U` of `x`, there exists
a single point `y ∈ U` such that `y ∈ θ.dom (g i)` and `y ∉ θ.act (g i) y` for all `i`. -/
@[expose]
def IsStronglyTopologicallyFreeAt {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] (x : X) : Prop :=
  ∀ (n : ℕ) (g : Fin n → G), (∀ i, g i ≠ 1) → (∀ i, x ∈ θ.dom (g i)) →
    (∀ i, x ∈ θ.act (g i) x) → ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ y ∈ U, ∀ i, y ∈ θ.dom (g i) ∧ y ∉ θ.act (g i) y

/-- Definitional unfolding of `PaperLib.PartialMulAction.IsStronglyTopologicallyFreeAt`. -/
theorem isStronglyTopologicallyFreeAt_def {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] (x : X) :
    IsStronglyTopologicallyFreeAt θ x =
      (∀ (n : ℕ) (g : Fin n → G), (∀ i, g i ≠ 1) → (∀ i, x ∈ θ.dom (g i)) →
        (∀ i, x ∈ θ.act (g i) x) → ∀ U : Set X, IsOpen U → x ∈ U →
          ∃ y ∈ U, ∀ i, y ∈ θ.dom (g i) ∧ y ∉ θ.act (g i) y) :=
  rfl

/-- Logical characterization of `PaperLib.PartialMulAction.IsStronglyTopologicallyFreeAt`. -/
@[grind =]
theorem isStronglyTopologicallyFreeAt_iff {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] {x : X} :
    IsStronglyTopologicallyFreeAt θ x ↔
      ∀ (n : ℕ) (g : Fin n → G), (∀ i, g i ≠ 1) → (∀ i, x ∈ θ.dom (g i)) →
        (∀ i, x ∈ θ.act (g i) x) → ∀ U : Set X, IsOpen U → x ∈ U →
          ∃ y ∈ U, ∀ i, y ∈ θ.dom (g i) ∧ y ∉ θ.act (g i) y :=
  Iff.rfl

/-- Neighborhood-filter characterization of
`PaperLib.PartialMulAction.IsStronglyTopologicallyFreeAt` using the evaluated action
`(θ.act (g i) y).getD y` on `θ.dom (g i)`. -/
theorem isStronglyTopologicallyFreeAt_iff_nhds {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] {x : X} :
    IsStronglyTopologicallyFreeAt θ x ↔
      ∀ (n : ℕ) (g : Fin n → G), (∀ i, g i ≠ 1) → (∀ i, x ∈ θ.act (g i) x) →
        ∀ U ∈ 𝓝 x, ∃ y ∈ U, ∀ i, y ∈ θ.dom (g i) ∧ (θ.act (g i) y).getD y ≠ y := by
  refine ⟨fun h n g hgne hxact U hU ↦ ?_, fun h n g hgne _ hxact U hUo hxU ↦ ?_⟩
  · obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    obtain ⟨y, hyV, hy⟩ := h n g hgne
      (fun i ↦ θ.mem_dom_iff_exists.mpr ⟨x, hxact i⟩) hxact V hVo hxV
    refine ⟨y, hVU hyV, fun i ↦ ⟨(hy i).1, fun heq ↦ (hy i).2 ?_⟩⟩
    obtain ⟨z, hz⟩ := θ.mem_dom_iff_exists.mp (hy i).1
    rw [Option.mem_def.mp hz] at heq
    exact (heq : z = y) ▸ hz
  · obtain ⟨y, hyU, hy⟩ := h n g hgne hxact U (hUo.mem_nhds hxU)
    refine ⟨y, hyU, fun i ↦ ⟨(hy i).1, fun hyact ↦ (hy i).2 ?_⟩⟩
    rw [Option.mem_def.mp hyact]
    rfl

/-- Strong topological freeness at `x` implies topological freeness at `x`. -/
theorem IsStronglyTopologicallyFreeAt.isTopologicallyFreeAt {G X : Type*} [Group G]
    {θ : PartialMulAction G X} [TopologicalSpace X] {x : X}
    (h : IsStronglyTopologicallyFreeAt θ x) : IsTopologicallyFreeAt θ x := by
  intro g hgne hxdom hxact U hUo hxU
  obtain ⟨y, hyU, hy⟩ := h 1 (fun _ ↦ g) (fun _ ↦ hgne) (fun _ ↦ hxdom) (fun _ ↦ hxact) U hUo hxU
  exact ⟨y, hyU, hy 0⟩

/-- A partial group action `θ` of `G` on a topological space `X` is *strongly topologically free*
if it is strongly topologically free at every point `x : X`. -/
@[expose]
def IsStronglyTopologicallyFree {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] : Prop :=
  ∀ x : X, IsStronglyTopologicallyFreeAt θ x

/-- Definitional unfolding of `PaperLib.PartialMulAction.IsStronglyTopologicallyFree`. -/
theorem isStronglyTopologicallyFree_def {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] :
    IsStronglyTopologicallyFree θ = (∀ x : X, IsStronglyTopologicallyFreeAt θ x) :=
  rfl

/-- Logical characterization of `PaperLib.PartialMulAction.IsStronglyTopologicallyFree`. -/
@[grind =]
theorem isStronglyTopologicallyFree_iff {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] :
    IsStronglyTopologicallyFree θ ↔ ∀ x : X, IsStronglyTopologicallyFreeAt θ x :=
  Iff.rfl

/-- Every strongly topologically free partial action is topologically free. -/
theorem IsStronglyTopologicallyFree.isTopologicallyFree {G X : Type*} [Group G]
    {θ : PartialMulAction G X} [TopologicalSpace X] (h : IsStronglyTopologicallyFree θ) :
    IsTopologicallyFree θ :=
  fun x ↦ (h x).isTopologicallyFreeAt

/-- A partial group action `θ` of `G` on a topological space `X` is *relatively strongly
topologically free* if it is strongly topologically free at every point where it is topologically
free. -/
@[expose]
def IsRelativelyStronglyTopologicallyFree {G X : Type*} [Group G] (θ : PartialMulAction G X)
    [TopologicalSpace X] : Prop :=
  ∀ x : X, IsTopologicallyFreeAt θ x → IsStronglyTopologicallyFreeAt θ x

/-- Definitional unfolding of
`PaperLib.PartialMulAction.IsRelativelyStronglyTopologicallyFree`. -/
theorem isRelativelyStronglyTopologicallyFree_def {G X : Type*} [Group G]
    (θ : PartialMulAction G X) [TopologicalSpace X] :
    IsRelativelyStronglyTopologicallyFree θ =
      (∀ x : X, IsTopologicallyFreeAt θ x → IsStronglyTopologicallyFreeAt θ x) :=
  rfl

/-- Logical characterization of
`PaperLib.PartialMulAction.IsRelativelyStronglyTopologicallyFree`. -/
@[grind =]
theorem isRelativelyStronglyTopologicallyFree_iff {G X : Type*} [Group G]
    (θ : PartialMulAction G X) [TopologicalSpace X] :
    IsRelativelyStronglyTopologicallyFree θ ↔
      ∀ x : X, IsTopologicallyFreeAt θ x → IsStronglyTopologicallyFreeAt θ x :=
  Iff.rfl

/-- A topological partial group action `θ` of a discrete group `G` is strongly topologically free
at `x` if and only if its transformation groupoid `TransformationObj θ` is jointly effective at
`⟨x⟩` (with no separation hypothesis on `X`). -/
theorem isStronglyTopologicallyFreeAt_iff_isJointlyEffectiveAt {G X : Type*} [Group G]
    (θ : PartialMulAction G X) [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
    [IsTopological θ] (x : X) :
    IsStronglyTopologicallyFreeAt θ x ↔
      TopologicalGroupoid.IsJointlyEffectiveAt (TransformationObj θ) ⟨x⟩ := by
  constructor
  · intro h n f hfne B hB hfB _
    let g : Fin n → G := fun i ↦ (f i).1
    have hgne : ∀ i, g i ≠ 1 := fun i h1 ↦ hfne i (Subtype.ext h1)
    have hxact : ∀ i, x ∈ θ.act (g i) x := fun i ↦ (f i).2
    have hxdom : ∀ i, x ∈ θ.dom (g i) := fun i ↦ θ.mem_dom_iff_exists.mpr ⟨x, hxact i⟩
    let V : Fin n → Set (TransformationObj θ) := fun i ↦
      (sourceChart θ (g i)).target ∩ (sourceChart θ (g i)).symm ⁻¹' (B i)
    have hVo : ∀ i, IsOpen (V i) := fun i ↦
      (sourceChart θ (g i)).continuousOn_invFun.isOpen_inter_preimage
        (sourceChart θ (g i)).open_target (hB i).isOpen
    have hxV : ∀ i, (⟨x⟩ : TransformationObj θ) ∈ V i := by
      intro i
      refine ⟨hxdom i, ?_⟩
      rw [Set.mem_preimage, sourceChart_symm_apply_of_mem θ (g i) (hxdom i)]
      have hpair : (⟨(g i, x), hxdom i⟩ : {p : G × X // p.2 ∈ θ.dom p.1}) =
          totalDomEquiv θ ⟨⟨x⟩, ⟨x⟩, f i⟩ := rfl
      rw [hpair, (totalDomEquiv θ).symm_apply_apply]
      exact hfB i
    let U : Set X := ⋂ i : Fin n, (objHomeomorph θ).symm ⁻¹' (V i)
    have hUo : IsOpen U :=
      isOpen_iInter_of_finite fun i ↦ (hVo i).preimage (objHomeomorph θ).symm.continuous
    have hxU : x ∈ U := Set.mem_iInter.mpr fun i ↦ hxV i
    obtain ⟨y, hyU, hy⟩ := h n g hgne hxdom hxact U hUo hxU
    refine ⟨⟨y⟩, fun i ↦ (sourceChart θ (g i)).symm ⟨y⟩, fun i ↦ ?_⟩
    have hyVi : (⟨y⟩ : TransformationObj θ) ∈ V i := Set.mem_iInter.mp hyU i
    refine ⟨hyVi.2, (sourceChart θ (g i)).right_inv hyVi.1, fun hright ↦ (hy i).2 ?_⟩
    exact (sourceChart_symm_right_eq_iff θ (g i) (hy i).1).mp hright
  · intro h n g hgne hxdom hxact U hUo hxU
    cases n with
    | zero => exact ⟨x, hxU, fun i ↦ i.elim0⟩
    | succ m =>
      let f : Fin (m + 1) → ((⟨x⟩ : TransformationObj θ) ⟶ ⟨x⟩) := fun i ↦ ⟨g i, hxact i⟩
      have hfne : ∀ i, f i ≠ 𝟙 (⟨x⟩ : TransformationObj θ) := fun i heq ↦
        hgne i (Subtype.ext_iff.mp heq)
      let B : Fin (m + 1) → Set (Quiver.Total (TransformationObj θ)) := fun i ↦
        (sourceChart θ (g i)).source ∩
          Quiver.Total.left ⁻¹' (TransformationObj.val ⁻¹' U)
      have hB : ∀ i, TopologicalGroupoid.IsOpenBisection (B i) := fun i ↦
        (isOpenBisection_sourceChart_source θ (g i)).inter_isOpen
          ((hUo.preimage (objHomeomorph θ).continuous).preimage
            (continuous_source_transformationObj θ))
      have hfB : ∀ i, (⟨⟨x⟩, ⟨x⟩, f i⟩ : Quiver.Total (TransformationObj θ)) ∈ B i :=
        fun i ↦ ⟨rfl, hxU⟩
      have hBunit : ∀ i, B i ⊆ (TopologicalGroupoid.unitSet (TransformationObj θ))ᶜ := by
        intro i a ha hunit
        rw [TopologicalGroupoid.mem_unitSet_iff] at hunit
        have h1 : a.hom.1 = 1 := by
          rw [hunit]
          rfl
        exact hgne i ((ha.1 : a.hom.1 = g i).symm.trans h1)
      obtain ⟨y₀, a, ha⟩ := h (m + 1) f hfne B hB hfB hBunit
      have hy₀U : y₀.val ∈ U := (ha 0).2.1 ▸ (ha 0).1.2
      refine ⟨y₀.val, hy₀U, fun i ↦ ?_⟩
      have haact : (a i).right.val ∈ θ.act (g i) y₀.val := by
        have hleft : (a i).left = y₀ := (ha i).2.1
        have hhom : (a i).hom.1 = g i := (ha i).1.1
        rw [← hleft, ← hhom]
        exact (a i).hom.2
      refine ⟨θ.mem_dom_iff_exists.mpr ⟨(a i).right.val, haact⟩, fun hyact ↦ (ha i).2.2 ?_⟩
      apply TransformationObj.ext
      exact Option.some.inj (haact.symm.trans hyact)

/-- A topological partial group action `θ` of a discrete group `G` is relatively strongly
topologically free if and only if its transformation groupoid `TransformationObj θ` is jointly
effective where effective. -/
theorem isRelativelyStronglyTopologicallyFree_iff_isJointlyEffectiveWhereEffective {G X : Type*}
    [Group G] (θ : PartialMulAction G X) [TopologicalSpace G] [DiscreteTopology G]
    [TopologicalSpace X] [IsTopological θ] :
    IsRelativelyStronglyTopologicallyFree θ ↔
      TopologicalGroupoid.IsJointlyEffectiveWhereEffective (TransformationObj θ) := by
  rw [isRelativelyStronglyTopologicallyFree_iff θ,
    TopologicalGroupoid.isJointlyEffectiveWhereEffective_iff]
  constructor
  · intro h ⟨x⟩ hx
    exact (isStronglyTopologicallyFreeAt_iff_isJointlyEffectiveAt θ x).mp
      (h x ((mem_effectiveUnits_transformationObj_iff θ ⟨x⟩).mp hx))
  · intro h x hx
    exact (isStronglyTopologicallyFreeAt_iff_isJointlyEffectiveAt θ x).mpr
      (h ⟨x⟩ ((mem_effectiveUnits_transformationObj_iff θ ⟨x⟩).mpr hx))

end StrongTopologicalFreeness

/-! ### Hausdorff and Cyclic-Stabilizer Criteria -/

section Criteria

/-- In a Hausdorff space `X`, any point belonging to an open subset on which a topological partial
action `θ` is topologically free is strongly topologically free. -/
theorem isStronglyTopologicallyFreeAt_of_mem_open_subset {G X : Type*} [Group G]
    (θ : PartialMulAction G X) [TopologicalSpace X] [T2Space X] [IsTopological θ]
    {U : Set X} (hUo : IsOpen U) (hU : U ⊆ {y : X | IsTopologicallyFreeAt θ y}) {x : X}
    (hxU : x ∈ U) : IsStronglyTopologicallyFreeAt θ x := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  rw [isStronglyTopologicallyFreeAt_iff_isJointlyEffectiveAt θ x]
  refine TopologicalGroupoid.isJointlyEffectiveAt_of_mem_open_subset_effectiveUnits
    (U := TransformationObj.val ⁻¹' U) (hUo.preimage (objHomeomorph θ).continuous) ?_ hxU
  intro y hy
  rw [mem_effectiveUnits_transformationObj_iff θ]
  exact hU hy

/-- Every topologically free topological partial group action on a Hausdorff space is strongly
topologically free. -/
theorem IsTopologicallyFree.isStronglyTopologicallyFree {G X : Type*} [Group G]
    {θ : PartialMulAction G X} [TopologicalSpace X] [T2Space X] [IsTopological θ]
    (h : IsTopologicallyFree θ) : IsStronglyTopologicallyFree θ :=
  fun x ↦ isStronglyTopologicallyFreeAt_of_mem_open_subset θ isOpen_univ (fun y _ ↦ h y)
    (Set.mem_univ x)

/-- Every topologically free topological partial group action on a Hausdorff space is relatively
strongly topologically free. -/
theorem IsTopologicallyFree.isRelativelyStronglyTopologicallyFree {G X : Type*} [Group G]
    {θ : PartialMulAction G X} [TopologicalSpace X] [T2Space X] [IsTopological θ]
    (h : IsTopologicallyFree θ) : IsRelativelyStronglyTopologicallyFree θ :=
  fun x _ ↦ h.isStronglyTopologicallyFree x

/-- The stabilizer subgroup `{g : G | x ∈ θ.act g x}` of a point `x : X` under a partial group
action `θ`. -/
@[expose]
def stabilizer {G X : Type*} [Group G] (θ : PartialMulAction G X) (x : X) : Subgroup G where
  carrier := {g : G | x ∈ θ.act g x}
  one_mem' := by simp
  mul_mem' := fun {g h} hg hh ↦ θ.mem_act_mul_of_mem hh hg
  inv_mem' := fun {g} hg ↦ θ.mem_act_inv_iff.mpr hg

/-- Membership in `stabilizer θ x` is `x ∈ θ.act g x`. -/
@[simp, grind =]
theorem mem_stabilizer_iff {G X : Type*} [Group G] (θ : PartialMulAction G X) {x : X} {g : G} :
    g ∈ stabilizer θ x ↔ x ∈ θ.act g x :=
  Iff.rfl

/-- Canonical group isomorphism between the isotropy vertex group `⟨x⟩ ⟶ ⟨x⟩` of
`TransformationObj θ` and the partial-action stabilizer `stabilizer θ x`, given by `f ↦ f.1⁻¹`
(accounting for reverse categorical composition). -/
@[expose]
def vertexGroupEquivStabilizer {G X : Type*} [Group G] (θ : PartialMulAction G X) (x : X) :
    ((⟨x⟩ : TransformationObj θ) ⟶ ⟨x⟩) ≃* stabilizer θ x where
  toFun f := ⟨f.1⁻¹, θ.mem_act_inv_iff.mpr f.2⟩
  invFun g := ⟨g.1⁻¹, θ.mem_act_inv_iff.mpr g.2⟩
  left_inv f := Subtype.ext (inv_inv f.1)
  right_inv g := Subtype.ext (inv_inv g.1)
  map_mul' f₁ f₂ := by
    apply Subtype.ext
    rw [Groupoid.vertexGroup_mul]
    exact mul_inv_rev f₂.1 f₁.1

/-- Underlying group element of `vertexGroupEquivStabilizer θ x f` is `f.1⁻¹`. -/
@[simp, grind =]
theorem vertexGroupEquivStabilizer_apply_coe {G X : Type*} [Group G] (θ : PartialMulAction G X)
    (x : X) (f : (⟨x⟩ : TransformationObj θ) ⟶ ⟨x⟩) :
    ((vertexGroupEquivStabilizer θ x f : stabilizer θ x) : G) = f.1⁻¹ :=
  rfl

/-- Underlying morphism label of `(vertexGroupEquivStabilizer θ x).symm g` is `g.1⁻¹`. -/
@[simp, grind =]
theorem vertexGroupEquivStabilizer_symm_apply_val {G X : Type*} [Group G] (θ : PartialMulAction G X)
    (x : X) (g : stabilizer θ x) :
    ((vertexGroupEquivStabilizer θ x).symm g).1 = g.1⁻¹ :=
  rfl

/-- Without any separation assumption on `X`, if every point stabilizer `stabilizer θ x` is either
trivial or infinite cyclic, then `θ` is relatively strongly topologically free. -/
theorem isRelativelyStronglyTopologicallyFree_of_cyclic_stabilizer {G X : Type*} [Group G]
    (θ : PartialMulAction G X) [TopologicalSpace X] [IsTopological θ]
    (hcyc : ∀ x : X,
      Subsingleton (stabilizer θ x) ∨ Nonempty (stabilizer θ x ≃* Multiplicative ℤ)) :
    IsRelativelyStronglyTopologicallyFree θ := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  rw [isRelativelyStronglyTopologicallyFree_iff_isJointlyEffectiveWhereEffective θ]
  refine TopologicalGroupoid.isJointlyEffectiveWhereEffective_of_infiniteCyclic_isotropy
    fun ⟨x⟩ ↦ ?_
  rcases hcyc x with hsub | hne
  · left
    exact ⟨fun f₁ f₂ ↦ (vertexGroupEquivStabilizer θ x).injective (hsub.elim _ _)⟩
  · right
    obtain ⟨e⟩ := hne
    exact ⟨(vertexGroupEquivStabilizer θ x).trans e⟩

/-- Every topological partial group action of `Multiplicative ℤ` on any topological space `X`
(without Hausdorffness) is relatively strongly topologically free. -/
theorem isRelativelyStronglyTopologicallyFree_multiplicative_int {X : Type*}
    (θ : PartialMulAction (Multiplicative ℤ) X) [TopologicalSpace X] [IsTopological θ] :
    IsRelativelyStronglyTopologicallyFree θ := by
  refine isRelativelyStronglyTopologicallyFree_of_cyclic_stabilizer θ fun x ↦ ?_
  by_cases hsub : Subsingleton (stabilizer θ x)
  · exact Or.inl hsub
  · right
    have hnt : Nontrivial (stabilizer θ x) := not_subsingleton_iff_nontrivial.mp hsub
    exact ⟨(intCyclicMulEquiv (G := stabilizer θ x)).symm⟩

/-- Every topologically free topological partial group action of `Multiplicative ℤ` on an
arbitrary topological space `X` (not necessarily Hausdorff) is strongly topologically free. -/
theorem IsTopologicallyFree.isStronglyTopologicallyFree_multiplicative_int {X : Type*}
    {θ : PartialMulAction (Multiplicative ℤ) X} [TopologicalSpace X] [IsTopological θ]
    (h : IsTopologicallyFree θ) : IsStronglyTopologicallyFree θ :=
  fun x ↦ isRelativelyStronglyTopologicallyFree_multiplicative_int θ x (h x)

end Criteria

/-! ### Concrete `[Nontrivial]` Positive, Negative, and Sharpness Witnesses -/

section Witnesses

/-- Positive non-global discrete witness: `zmodTwoFinThreePartialAction` is topologically free on
discrete `finFourThreeSet` (in fact free, having no non-identity fixed points). -/
theorem isTopologicallyFree_zmodTwoFinThreePartialAction :
    IsTopologicallyFree zmodTwoFinThreePartialAction := by
  let _ := zmodTwoPairSwapAction
  intro x g hgne _ hxact _ _ _
  exfalso
  have hg1 : g = Multiplicative.ofAdd (1 : ZMod 2) := by
    obtain ⟨g, rfl⟩ := Multiplicative.ofAdd.surjective g
    have hz : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
    exact congrArg Multiplicative.ofAdd (hz g fun h0 ↦ hgne (by subst h0; rfl))
  subst hg1
  have hsmul : (Multiplicative.ofAdd (1 : ZMod 2)) • zmodTwoFinThreePartialAction.inl x =
      zmodTwoFinThreePartialAction.inl x :=
    zmodTwoFinThreePartialAction.smul_inl_eq_inl_iff.mpr hxact
  have hfin : (Multiplicative.ofAdd (1 : ZMod 2)) •
      zmodTwoFinThreeGlobalizationEquiv (zmodTwoFinThreePartialAction.inl x) =
      zmodTwoFinThreeGlobalizationEquiv (zmodTwoFinThreePartialAction.inl x) := by
    have hmap := map_smul_zmodTwoFinThreeGlobalizationEquiv (Multiplicative.ofAdd (1 : ZMod 2))
      (zmodTwoFinThreePartialAction.inl x)
    rw [hsmul] at hmap
    exact hmap.symm
  have hnofix : ∀ k : Fin 4, (Multiplicative.ofAdd (1 : ZMod 2)) • k ≠ k := by
    intro k
    fin_cases k <;> decide
  exact hnofix _ hfin

/-- Positive non-global discrete witness: `zmodTwoFinThreePartialAction` is strongly topologically
free on discrete `finFourThreeSet`. -/
theorem isStronglyTopologicallyFree_zmodTwoFinThreePartialAction :
    IsStronglyTopologicallyFree zmodTwoFinThreePartialAction := by
  let _ : IsTopological zmodTwoFinThreePartialAction :=
    isTopological_zmodTwoFinThreePartialAction
  exact isTopologicallyFree_zmodTwoFinThreePartialAction.isStronglyTopologicallyFree

/-- The transformation groupoid of `zmodTwoFinThreePartialAction` is an effective étale
groupoid. -/
theorem isEffectiveGroupoid_transformationObj_zmodTwoFinThree :
    TopologicalGroupoid.IsEffectiveGroupoid (TransformationObj zmodTwoFinThreePartialAction) := by
  let _ : IsTopological zmodTwoFinThreePartialAction :=
    isTopological_zmodTwoFinThreePartialAction
  exact (isTopologicallyFree_iff_isEffectiveGroupoid zmodTwoFinThreePartialAction).mp
    isTopologicallyFree_zmodTwoFinThreePartialAction

/-- The transformation groupoid of `zmodTwoFinThreePartialAction` is jointly effective where
effective. -/
theorem isJointlyEffectiveWhereEffective_transformationObj_zmodTwoFinThree :
    TopologicalGroupoid.IsJointlyEffectiveWhereEffective
      (TransformationObj zmodTwoFinThreePartialAction) := by
  let _ : IsTopological zmodTwoFinThreePartialAction :=
    isTopological_zmodTwoFinThreePartialAction
  exact (isRelativelyStronglyTopologicallyFree_iff_isJointlyEffectiveWhereEffective
    zmodTwoFinThreePartialAction).mp
    (isTopologicallyFree_zmodTwoFinThreePartialAction.isRelativelyStronglyTopologicallyFree)

/-- Dyadic scaling `MulAction (Multiplicative ℤ) ℝ` given by `g • r = 2 ^ (toAdd g) * r`. -/
@[instance_reducible]
noncomputable def dyadicRealAction : MulAction (Multiplicative ℤ) ℝ where
  smul g r := (2 : ℝ) ^ Multiplicative.toAdd g * r
  one_smul r := by
    change (2 : ℝ) ^ Multiplicative.toAdd (1 : Multiplicative ℤ) * r = r
    simp
  mul_smul g h r := by
    change (2 : ℝ) ^ Multiplicative.toAdd (g * h) * r =
      (2 : ℝ) ^ Multiplicative.toAdd g * ((2 : ℝ) ^ Multiplicative.toAdd h * r)
    rw [toAdd_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring

/-- Restriction of dyadic scaling on `ℝ` to the open interval `(-2, 1)`, yielding a non-global,
non-free topological partial `ℤ`-action with full stabilizer at `0`. -/
noncomputable def dyadicIntervalPartialAction :
    PartialMulAction (Multiplicative ℤ) (Set.Ioo (-2 : ℝ) 1) :=
  let _ := dyadicRealAction
  ofSubset (Multiplicative ℤ) (Set.Ioo (-2 : ℝ) 1)

/-- `dyadicIntervalPartialAction` is a topological partial action. -/
theorem isTopological_dyadicIntervalPartialAction :
    IsTopological dyadicIntervalPartialAction := by
  let _ := dyadicRealAction
  have _ : ContinuousConstSMul (Multiplicative ℤ) ℝ :=
    ⟨fun g ↦ continuous_const.mul continuous_id⟩
  exact isTopological_ofSubset (G := Multiplicative ℤ) isOpen_Ioo

/-- `dyadicIntervalPartialAction` is not global because `1 • (3 / 4) = 3 / 2 ∉ (-2, 1)`. -/
theorem not_isGlobal_dyadicIntervalPartialAction :
    ¬ dyadicIntervalPartialAction.IsGlobal := by
  let _ := dyadicRealAction
  rw [dyadicIntervalPartialAction, isGlobal_ofSubset_iff]
  push Not
  refine ⟨Multiplicative.ofAdd (1 : ℤ), 3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
  change ¬ (-2 < (2 : ℝ) ^ (1 : ℤ) * (3 / 4) ∧ (2 : ℝ) ^ (1 : ℤ) * (3 / 4) < 1)
  norm_num

/-- `dyadicIntervalPartialAction` is not free (having full stabilizer at `0`) yet is both
topologically free and strongly topologically free. -/
theorem dyadicIntervalPartialAction_properties :
    stabilizer dyadicIntervalPartialAction ⟨0, by norm_num, by norm_num⟩ = ⊤ ∧
      IsTopologicallyFree dyadicIntervalPartialAction ∧
      IsStronglyTopologicallyFree dyadicIntervalPartialAction := by
  let _ := dyadicRealAction
  have _ := isTopological_dyadicIntervalPartialAction
  have hstab : stabilizer dyadicIntervalPartialAction ⟨0, by norm_num, by norm_num⟩ = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rw [mem_stabilizer_iff, dyadicIntervalPartialAction, mem_act_ofSubset_iff]
    change (2 : ℝ) ^ Multiplicative.toAdd g * 0 = 0
    ring
  have htf : IsTopologicallyFree dyadicIntervalPartialAction := by
    rw [isTopologicallyFree_iff_interior_eq_empty dyadicIntervalPartialAction]
    intro g hgne
    have hg0 : Multiplicative.toAdd g ≠ 0 := fun h0 ↦ hgne (Multiplicative.toAdd.injective h0)
    have hpow_ne : (2 : ℝ) ^ Multiplicative.toAdd g ≠ 1 := by
      intro h1
      rcases lt_or_gt_of_ne hg0 with hlt | hgt
      · exact (zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 2) hlt).ne h1
      · exact (one_lt_zpow₀ (by norm_num : (1 : ℝ) < 2) hgt).ne' h1
    have hfix :
        {y : Set.Ioo (-2 : ℝ) 1 | y ∈ dyadicIntervalPartialAction.act g y} =
          ({⟨0, by norm_num, by norm_num⟩} : Set (Set.Ioo (-2 : ℝ) 1)) := by
      ext ⟨y, hy⟩
      simp only [Set.mem_ofPred_eq, dyadicIntervalPartialAction, mem_act_ofSubset_iff,
        Set.mem_singleton_iff]
      constructor
      · intro hmul
        change (2 : ℝ) ^ Multiplicative.toAdd g * y = y at hmul
        have hzero : ((2 : ℝ) ^ Multiplicative.toAdd g - 1) * y = 0 := by linarith
        rcases mul_eq_zero.mp hzero with hsub | hy0
        · exact absurd (sub_eq_zero.mp hsub) hpow_ne
        · exact Subtype.ext hy0
      · intro h0
        have hy0 : y = 0 := congrArg Subtype.val h0
        subst hy0
        change (2 : ℝ) ^ Multiplicative.toAdd g * 0 = 0
        ring
    rw [hfix, Set.eq_empty_iff_forall_notMem]
    rintro ⟨y, hy⟩ hyint
    obtain ⟨U, hUsub, hUo, hyU⟩ := mem_interior.mp hyint
    rw [isOpen_induced_iff] at hUo
    obtain ⟨W, hWo, rfl⟩ := hUo
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hWo.mem_nhds hyU)
    have hy0 : y = 0 := congrArg Subtype.val (hUsub hyU)
    subst hy0
    let z : ℝ := min b 1 / 2
    have hmpos : 0 < min b (1 : ℝ) := lt_min hab.2 one_pos
    have hzpos : 0 < z := div_pos hmpos two_pos
    have hzb : z < b := by dsimp only [z]; linarith [hmpos, min_le_left b (1 : ℝ)]
    have hz1 : z < 1 := by dsimp only [z]; linarith [hmpos, min_le_right b (1 : ℝ)]
    have hzIoo : z ∈ Set.Ioo (-2 : ℝ) 1 := ⟨by linarith, hz1⟩
    have hzW : z ∈ W := hsub ⟨by linarith [hab.1], hzb⟩
    have hz0 : z = 0 :=
      congrArg Subtype.val (hUsub (show (⟨z, hzIoo⟩ : Set.Ioo (-2 : ℝ) 1) ∈ Subtype.val ⁻¹' W
        from hzW))
    exact hzpos.ne' hz0
  exact ⟨hstab, htf, htf.isStronglyTopologicallyFree⟩

/-- Action of `Multiplicative (ZMod 2)` on `Fin 3` swapping `0 ↔ 1` and fixing `2`. -/
@[expose, instance_reducible]
def finThreeSwapAction : MulAction (Multiplicative (ZMod 2)) (Fin 3) where
  smul g x := if g.toAdd = 0 then x else Equiv.swap (0 : Fin 3) 1 x
  one_smul x := by
    change (if (1 : Multiplicative (ZMod 2)).toAdd = 0 then x else Equiv.swap (0 : Fin 3) 1 x) = x
    simp
  mul_smul g h x := by
    obtain ⟨g, rfl⟩ := Multiplicative.ofAdd.surjective g
    obtain ⟨h, rfl⟩ := Multiplicative.ofAdd.surjective h
    change (if (Multiplicative.ofAdd g * Multiplicative.ofAdd h).toAdd = 0 then x
        else Equiv.swap (0 : Fin 3) 1 x) =
      if (Multiplicative.ofAdd g).toAdd = 0 then
        (if (Multiplicative.ofAdd h).toAdd = 0 then x else Equiv.swap (0 : Fin 3) 1 x)
      else Equiv.swap (0 : Fin 3) 1
        (if (Multiplicative.ofAdd h).toAdd = 0 then x else Equiv.swap (0 : Fin 3) 1 x)
    fin_cases g <;> fin_cases h <;> fin_cases x <;> decide

/-- Partial group action associated to swapping `0 ↔ 1` and fixing `2` on discrete `Fin 3`. -/
@[expose]
def finThreeSwapPartialAction : PartialMulAction (Multiplicative (ZMod 2)) (Fin 3) :=
  let _ := finThreeSwapAction
  ofMulAction (Multiplicative (ZMod 2)) (Fin 3)

/-- On discrete `Fin 3`, `finThreeSwapPartialAction` is topologically free at `0` (as no
non-identity group element fixes `0`) yet fails topological freeness at `2` (since the open
singleton `{2}` is fixed by `Multiplicative.ofAdd 1 ≠ 1`). -/
theorem not_isTopologicallyFree_finThreeSwapPartialAction :
    IsTopologicallyFreeAt finThreeSwapPartialAction 0 ∧
      ¬ IsTopologicallyFreeAt finThreeSwapPartialAction 2 ∧
      ¬ IsTopologicallyFree finThreeSwapPartialAction := by
  let _ := finThreeSwapAction
  have h0 : IsTopologicallyFreeAt finThreeSwapPartialAction 0 := by
    intro g hgne _ hxact
    exfalso
    rw [finThreeSwapPartialAction, act_ofMulAction] at hxact
    simp only [Option.mem_def, Equiv.toPEquiv_apply, MulAction.toPerm_apply,
      Option.some.injEq] at hxact
    have hg0 : g.toAdd ≠ 0 := fun h ↦ hgne (Multiplicative.toAdd.injective h)
    change (if g.toAdd = 0 then (0 : Fin 3) else Equiv.swap (0 : Fin 3) 1 0) = 0 at hxact
    rw [ite_eq_right hg0] at hxact
    exact absurd hxact (by decide)
  have h2 : ¬ IsTopologicallyFreeAt finThreeSwapPartialAction 2 := by
    intro htf
    let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    have hσne : σ ≠ 1 := by decide
    have hσdom : (2 : Fin 3) ∈ finThreeSwapPartialAction.dom σ := by
      simp [finThreeSwapPartialAction, act_ofMulAction]
    have hσact : (2 : Fin 3) ∈ finThreeSwapPartialAction.act σ 2 := by
      rw [finThreeSwapPartialAction, act_ofMulAction]
      simp only [Option.mem_def, Equiv.toPEquiv_apply, MulAction.toPerm_apply, Option.some.injEq]
      change (if (1 : ZMod 2) = 0 then (2 : Fin 3) else Equiv.swap (0 : Fin 3) 1 2) = 2
      decide
    obtain ⟨y, hy, -, hny⟩ := htf σ hσne hσdom hσact {2} (isOpen_discrete {2}) rfl
    subst hy
    exact hny hσact
  exact ⟨h0, h2, fun h ↦ h2 (h 2)⟩

/-- Exel's cross `{(u, v) ∈ ℝ² | u = 0 ∨ v = 0}` with its locally compact Hausdorff subspace
topology. -/
@[expose]
def ExelCross : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0}

/-- Membership characterization for `ExelCross`. -/
@[simp, grind =]
theorem mem_exelCross_iff (p : ℝ × ℝ) : p ∈ ExelCross ↔ p.1 = 0 ∨ p.2 = 0 :=
  Iff.rfl

/-- `ExelCross` is nontrivial. -/
instance instNontrivialExelCross : Nontrivial ExelCross :=
  ⟨⟨⟨(0, 0), Or.inl rfl⟩, ⟨(1, 0), Or.inr rfl⟩, fun h ↦
    zero_ne_one (congrArg (fun p : ExelCross ↦ p.1.1) h)⟩⟩

/-- Sign-flip action of `Multiplicative (ZMod 2 × ZMod 2)` on `ExelCross`. -/
@[expose]
def exelCrossPerm (g : Multiplicative (ZMod 2 × ZMod 2)) : Equiv.Perm ExelCross where
  toFun p :=
    ⟨(if g.toAdd.1 = 0 then p.1.1 else -p.1.1, if g.toAdd.2 = 0 then p.1.2 else -p.1.2), by
      rcases p.2 with h1 | h2
      · left
        split_ifs <;> simp [h1]
      · right
        split_ifs <;> simp [h2]⟩
  invFun p :=
    ⟨(if g.toAdd.1 = 0 then p.1.1 else -p.1.1, if g.toAdd.2 = 0 then p.1.2 else -p.1.2), by
      rcases p.2 with h1 | h2
      · left
        split_ifs <;> simp [h1]
      · right
        split_ifs <;> simp [h2]⟩
  left_inv p := Subtype.ext <| Prod.ext (by split_ifs <;> simp) (by split_ifs <;> simp)
  right_inv p := Subtype.ext <| Prod.ext (by split_ifs <;> simp) (by split_ifs <;> simp)

private lemma exelCrossPerm_one : exelCrossPerm 1 = 1 := by
  ext p <;> simp [exelCrossPerm]

private lemma ite_neg_zmod2 (a b : ZMod 2) (x : ℝ) :
    (if a + b = 0 then x else -x) =
      if a = 0 then (if b = 0 then x else -x) else -(if b = 0 then x else -x) := by
  have hne : ∀ u v : ZMod 2, u ≠ 0 → v ≠ 0 → u + v = 0 := by decide
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst ha hb
    simp
  · subst ha
    simp [hb]
  · subst hb
    simp [ha]
  · simp [ha, hb, hne a b ha hb]

private lemma exelCrossPerm_mul (g h : Multiplicative (ZMod 2 × ZMod 2)) :
    exelCrossPerm (g * h) = exelCrossPerm g * exelCrossPerm h := by
  obtain ⟨⟨g₁, g₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
  obtain ⟨⟨h₁, h₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective h
  ext p
  · exact ite_neg_zmod2 g₁ h₁ p.1.1
  · exact ite_neg_zmod2 g₂ h₂ p.1.2

/-- Partial group action of `Multiplicative (ZMod 2 × ZMod 2)` on `ExelCross` reflecting the two
axes across the origin. -/
@[expose]
def exelCrossPartialAction :
    PartialMulAction (Multiplicative (ZMod 2 × ZMod 2)) ExelCross where
  act g := (exelCrossPerm g).toPEquiv
  act_one := by
    ext p
    simp [exelCrossPerm_one]
  act_inv g := by
    have hinv : exelCrossPerm g⁻¹ = (exelCrossPerm g)⁻¹ := by
      apply mul_eq_one_iff_eq_inv.mp
      rw [← exelCrossPerm_mul, inv_mul_cancel, exelCrossPerm_one]
    rw [← Equiv.toPEquiv_symm, hinv, Equiv.Perm.inv_def]
  act_trans_le g h p r hpr := by
    rcases (PEquiv.mem_trans _ _ _ _).mp hpr with ⟨q, hpq, hqr⟩
    simp only [Option.mem_def, Equiv.toPEquiv_apply, Option.some.injEq] at hpq hqr ⊢
    rw [exelCrossPerm_mul, Equiv.Perm.coe_mul, Function.comp_apply, hpq, hqr]

/-- `exelCrossPartialAction` is a topological partial group action on the Hausdorff space
`ExelCross`. -/
theorem isTopological_exelCrossPartialAction : IsTopological exelCrossPartialAction where
  isOpen_dom g := by
    have hdom : exelCrossPartialAction.dom g = Set.univ := by
      ext p
      simp [exelCrossPartialAction]
    rw [hdom]
    exact isOpen_univ
  continuousOn_act g := by
    have hfun : (fun p : ExelCross ↦ (exelCrossPartialAction.act g p).getD p) =
        exelCrossPerm g := by
      funext p
      rfl
    rw [hfun]
    have hfst : Continuous (fun p : ExelCross ↦ (exelCrossPerm g p).1.1) := by
      by_cases hg1 : g.toAdd.1 = 0
      · have h1 : (fun p : ExelCross ↦ (exelCrossPerm g p).1.1) = fun p ↦ p.1.1 :=
          funext fun p ↦ ite_eq_left hg1
        rw [h1]
        exact continuous_fst.comp continuous_subtype_val
      · have h1 : (fun p : ExelCross ↦ (exelCrossPerm g p).1.1) = fun p ↦ -p.1.1 :=
          funext fun p ↦ ite_eq_right hg1
        rw [h1]
        exact (continuous_fst.comp continuous_subtype_val).neg
    have hsnd : Continuous (fun p : ExelCross ↦ (exelCrossPerm g p).1.2) := by
      by_cases hg2 : g.toAdd.2 = 0
      · have h2 : (fun p : ExelCross ↦ (exelCrossPerm g p).1.2) = fun p ↦ p.1.2 :=
          funext fun p ↦ ite_eq_left hg2
        rw [h2]
        exact continuous_snd.comp continuous_subtype_val
      · have h2 : (fun p : ExelCross ↦ (exelCrossPerm g p).1.2) = fun p ↦ -p.1.2 :=
          funext fun p ↦ ite_eq_right hg2
        rw [h2]
        exact (continuous_snd.comp continuous_subtype_val).neg
    exact (Continuous.subtype_mk (hfst.prodMk hsnd) _).continuousOn

/-- `exelCrossPartialAction` is topologically free at the origin `(0, 0)`. -/
theorem isTopologicallyFreeAt_exelCross_origin :
    IsTopologicallyFreeAt exelCrossPartialAction ⟨(0, 0), Or.inl rfl⟩ := by
  intro g hgne _ _ U hUo hxU
  rw [isOpen_induced_iff] at hUo
  obtain ⟨W, hWo, rfl⟩ := hUo
  obtain ⟨S, hS, T, hT, hST⟩ := mem_nhds_prod_iff.mp (hWo.mem_nhds hxU)
  obtain ⟨a₁, b₁, hab₁, hSsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hS
  obtain ⟨a₂, b₂, hab₂, hTsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  have hadd_ne : g.toAdd ≠ (0, 0) := fun h0 ↦ hgne (Multiplicative.toAdd.injective h0)
  by_cases hg1 : g.toAdd.1 = 0
  · have hg2 : g.toAdd.2 ≠ 0 := fun h2 ↦ hadd_ne (Prod.ext hg1 h2)
    let y : ExelCross := ⟨(0, b₂ / 2), Or.inl rfl⟩
    have hyT : b₂ / 2 ∈ Set.Ioo a₂ b₂ :=
      ⟨by linarith [hab₂.1, hab₂.2], by linarith [hab₂.2]⟩
    refine ⟨y, hST ⟨hSsub hab₁, hTsub hyT⟩,
      by simp [exelCrossPartialAction], fun hyact ↦ ?_⟩
    simp only [exelCrossPartialAction, Option.mem_def, Equiv.toPEquiv_apply, Option.some.injEq,
      Subtype.ext_iff, Prod.ext_iff] at hyact
    have hy2 : (exelCrossPerm g y).1.2 = y.1.2 := hyact.2
    change (if g.toAdd.2 = 0 then b₂ / 2 else -(b₂ / 2)) = b₂ / 2 at hy2
    rw [ite_eq_right hg2] at hy2
    linarith [hab₂.2]
  · let y : ExelCross := ⟨(b₁ / 2, 0), Or.inr rfl⟩
    have hyS : b₁ / 2 ∈ Set.Ioo a₁ b₁ :=
      ⟨by linarith [hab₁.1, hab₁.2], by linarith [hab₁.2]⟩
    refine ⟨y, hST ⟨hSsub hyS, hTsub hab₂⟩,
      by simp [exelCrossPartialAction], fun hyact ↦ ?_⟩
    simp only [exelCrossPartialAction, Option.mem_def, Equiv.toPEquiv_apply, Option.some.injEq,
      Subtype.ext_iff, Prod.ext_iff] at hyact
    have hy1 : (exelCrossPerm g y).1.1 = y.1.1 := hyact.1
    change (if g.toAdd.1 = 0 then b₁ / 2 else -(b₁ / 2)) = b₁ / 2 at hy1
    rw [ite_eq_right hg1] at hy1
    linarith [hab₁.2]

/-- Away from the origin, `exelCrossPartialAction` fails topological freeness (e.g. at `(1, 0)`,
where `(0, 1)` fixes the open horizontal half-line `{p | p.1.1 ≠ 0}`). -/
theorem not_isTopologicallyFreeAt_exelCross_axis :
    ¬ IsTopologicallyFreeAt exelCrossPartialAction ⟨(1, 0), Or.inr rfl⟩ := by
  intro htf
  let σ₂ : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
  have hσ₂ne : σ₂ ≠ 1 := by decide
  have hdom : (⟨(1, 0), Or.inr rfl⟩ : ExelCross) ∈ exelCrossPartialAction.dom σ₂ := by
    simp [exelCrossPartialAction]
  have hact : (⟨(1, 0), Or.inr rfl⟩ : ExelCross) ∈ exelCrossPartialAction.act σ₂
      ⟨(1, 0), Or.inr rfl⟩ := by
    simp [exelCrossPartialAction, exelCrossPerm, σ₂]
  let U : Set ExelCross := {p : ExelCross | p.1.1 ≠ 0}
  have hUo : IsOpen U :=
    (isOpen_compl_singleton (x := (0 : ℝ))).preimage (continuous_fst.comp continuous_subtype_val)
  obtain ⟨y, hyU, -, hny⟩ := htf σ₂ hσ₂ne hdom hact U hUo (by simp [U])
  have hy2 : y.1.2 = 0 := y.2.resolve_left hyU
  apply hny
  simp only [exelCrossPartialAction, Option.mem_def, Equiv.toPEquiv_apply, Option.some.injEq,
    Subtype.ext_iff, Prod.ext_iff]
  change (if σ₂.toAdd.1 = 0 then y.1.1 else -y.1.1) = y.1.1 ∧
    (if σ₂.toAdd.2 = 0 then y.1.2 else -y.1.2) = y.1.2
  simp [σ₂, hy2]

/-- Even though `ExelCross` is locally compact Hausdorff and `exelCrossPartialAction` is
topologically free at `(0, 0)`, it fails strong topological freeness at `(0, 0)`. -/
theorem not_isStronglyTopologicallyFreeAt_exelCross_origin :
    ¬ IsStronglyTopologicallyFreeAt exelCrossPartialAction ⟨(0, 0), Or.inl rfl⟩ := by
  intro hstf
  let g : Fin 2 → Multiplicative (ZMod 2 × ZMod 2)
    | 0 => Multiplicative.ofAdd (1, 0)
    | 1 => Multiplicative.ofAdd (0, 1)
  have hgne : ∀ i, g i ≠ 1 := fun i ↦ by fin_cases i <;> decide
  have hdom : ∀ i, (⟨(0, 0), Or.inl rfl⟩ : ExelCross) ∈ exelCrossPartialAction.dom (g i) :=
    fun _ ↦ by simp [exelCrossPartialAction]
  have hact : ∀ i, (⟨(0, 0), Or.inl rfl⟩ : ExelCross) ∈
      exelCrossPartialAction.act (g i) ⟨(0, 0), Or.inl rfl⟩ := by
    intro i
    fin_cases i <;>
      simp [exelCrossPartialAction, exelCrossPerm, g]
  obtain ⟨y, -, hy⟩ := hstf 2 g hgne hdom hact Set.univ isOpen_univ (Set.mem_univ _)
  rcases y.2 with hy1 | hy2
  · apply (hy 0).2
    simp only [exelCrossPartialAction, Option.mem_def, Equiv.toPEquiv_apply, Option.some.injEq,
      Subtype.ext_iff, Prod.ext_iff]
    change (if (g 0).toAdd.1 = 0 then y.1.1 else -y.1.1) = y.1.1 ∧
      (if (g 0).toAdd.2 = 0 then y.1.2 else -y.1.2) = y.1.2
    simp [g, hy1]
  · apply (hy 1).2
    simp only [exelCrossPartialAction, Option.mem_def, Equiv.toPEquiv_apply, Option.some.injEq,
      Subtype.ext_iff, Prod.ext_iff]
    change (if (g 1).toAdd.1 = 0 then y.1.1 else -y.1.1) = y.1.1 ∧
      (if (g 1).toAdd.2 = 0 then y.1.2 else -y.1.2) = y.1.2
    simp [g, hy2]

/-- On `ExelCross`, `exelCrossPartialAction` is not relatively strongly topologically free. -/
theorem not_isRelativelyStronglyTopologicallyFree_exelCross :
    ¬ IsRelativelyStronglyTopologicallyFree exelCrossPartialAction :=
  fun h ↦ not_isStronglyTopologicallyFreeAt_exelCross_origin
    (h _ isTopologicallyFreeAt_exelCross_origin)

/-- The transformation groupoid of `exelCrossPartialAction` fails to be jointly effective where
effective (even though `ExelCross` is locally compact Hausdorff). -/
theorem not_isJointlyEffectiveWhereEffective_transformationObj_exelCross :
    ¬ TopologicalGroupoid.IsJointlyEffectiveWhereEffective
      (TransformationObj exelCrossPartialAction) := by
  let _ : IsTopological exelCrossPartialAction := isTopological_exelCrossPartialAction
  rw [← isRelativelyStronglyTopologicallyFree_iff_isJointlyEffectiveWhereEffective
    exelCrossPartialAction]
  exact not_isRelativelyStronglyTopologicallyFree_exelCross

/-- Non-Hausdorff sharpness witness: without `T2Space X`, even a globally topologically free
topological partial action (hence an effective étale transformation groupoid) need not be
strongly topologically free or relatively strongly topologically free. -/
theorem exists_isTopologicallyFree_not_isStronglyTopologicallyFree_nonHausdorff :
    ∃ (G X : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : DiscreteTopology G)
      (_ : TopologicalSpace X) (_ : Nontrivial X) (θ : PartialMulAction G X),
      IsTopological θ ∧ IsTopologicallyFree θ ∧ ¬ IsStronglyTopologicallyFree θ ∧
        ¬ IsRelativelyStronglyTopologicallyFree θ ∧
        TopologicalGroupoid.IsEffectiveGroupoid (TransformationObj θ) ∧
        ¬ TopologicalGroupoid.IsJointlyEffectiveWhereEffective (TransformationObj θ) := by
  let tX : TopologicalSpace (Fin 5) := ⊤
  let s₁ : Equiv.Perm (Fin 5) := Equiv.swap 1 2
  let s₂ : Equiv.Perm (Fin 5) := Equiv.swap 3 4
  have hcomm : s₁ * s₂ = s₂ * s₁ := by
    ext x
    fin_cases x <;> decide
  have hs₁2 : s₁ * s₁ = 1 := Equiv.swap_mul_self 1 2
  have hs₂2 : s₂ * s₂ = 1 := Equiv.swap_mul_self 3 4
  have hne2 : ∀ u v : ZMod 2, u ≠ 0 → v ≠ 0 → u + v = 0 := by decide
  have hite : ∀ (a b : ZMod 2) (s : Equiv.Perm (Fin 5)), s * s = 1 →
      (if a + b = 0 then (1 : Equiv.Perm (Fin 5)) else s) =
        (if a = 0 then 1 else s) * (if b = 0 then 1 else s) := by
    intro a b s hs
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha hb
      simp
    · subst ha
      simp [hb]
    · subst hb
      simp [ha]
    · simp [ha, hb, hs, hne2 a b ha hb]
  let ρ : Multiplicative (ZMod 2 × ZMod 2) →* Equiv.Perm (Fin 5) := {
    toFun := fun g ↦ (if g.toAdd.1 = 0 then 1 else s₁) * (if g.toAdd.2 = 0 then 1 else s₂)
    map_one' := by simp
    map_mul' := fun g h ↦ by
      obtain ⟨⟨g₁, g₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
      obtain ⟨⟨h₁, h₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective h
      simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add, Prod.snd_add]
      rw [hite g₁ h₁ s₁ hs₁2, hite g₂ h₂ s₂ hs₂2]
      have hcomm' : (if h₁ = 0 then (1 : Equiv.Perm (Fin 5)) else s₁) *
          (if g₂ = 0 then 1 else s₂) =
          (if g₂ = 0 then 1 else s₂) * (if h₁ = 0 then 1 else s₁) := by
        by_cases hh₁ : h₁ = 0 <;> by_cases hg₂ : g₂ = 0 <;>
          simp [hh₁, hg₂, hcomm]
      calc ((if g₁ = 0 then (1 : Equiv.Perm (Fin 5)) else s₁) * (if h₁ = 0 then 1 else s₁)) *
            ((if g₂ = 0 then 1 else s₂) * (if h₂ = 0 then 1 else s₂))
        _ = (if g₁ = 0 then 1 else s₁) *
              (((if h₁ = 0 then 1 else s₁) * (if g₂ = 0 then 1 else s₂)) *
                (if h₂ = 0 then 1 else s₂)) := by simp only [mul_assoc]
        _ = ((if g₁ = 0 then 1 else s₁) * (if g₂ = 0 then 1 else s₂)) *
              ((if h₁ = 0 then 1 else s₁) * (if h₂ = 0 then 1 else s₂)) := by
          rw [hcomm']; simp only [mul_assoc] }
  let _instMul : MulAction (Multiplicative (ZMod 2 × ZMod 2)) (Fin 5) :=
    MulAction.compHom (Fin 5) ρ
  let θ : PartialMulAction (Multiplicative (ZMod 2 × ZMod 2)) (Fin 5) :=
    ofMulAction (Multiplicative (ZMod 2 × ZMod 2)) (Fin 5)
  have htop : @IsTopological (Multiplicative (ZMod 2 × ZMod 2)) (Fin 5) _ θ tX := {
    isOpen_dom := fun g ↦ by
      have hdom : θ.dom g = Set.univ := by
        ext x
        simp [θ, act_ofMulAction]
      rw [hdom]
      exact @isOpen_univ (Fin 5) tX
    continuousOn_act := fun g ↦
      (@continuous_def (Fin 5) (Fin 5) tX tX _ |>.mpr fun U hU ↦ by
        rcases (@TopologicalSpace.isOpen_top_iff (Fin 5) U).mp hU with rfl | rfl
        · exact @isOpen_empty (Fin 5) tX
        · exact @isOpen_univ (Fin 5) tX).continuousOn }
  have hact_iff : ∀ (g : Multiplicative (ZMod 2 × ZMod 2)) (y : Fin 5),
      y ∈ θ.act g y ↔ ρ g y = y := fun g y ↦ by
    simp only [θ, act_ofMulAction, Option.mem_def, Equiv.toPEquiv_apply,
      MulAction.toPerm_apply, Option.some.injEq]
    rfl
  have htf : @IsTopologicallyFree (Multiplicative (ZMod 2 × ZMod 2)) (Fin 5) _ θ tX := by
    intro x g hgne hxdom _ U hUo hxU
    have hUuniv : U = Set.univ := by
      rcases (@TopologicalSpace.isOpen_top_iff (Fin 5) U).mp hUo with rfl | rfl
      · exact absurd hxU (Set.notMem_empty _)
      · rfl
    subst hUuniv
    obtain ⟨⟨g₁, g₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    have hne : g₁ ≠ 0 ∨ g₂ ≠ 0 := by
      by_contra h
      push Not at h
      exact hgne (by rw [h.1, h.2]; rfl)
    by_cases hg₁ : g₁ = 0
    · have hg₂ : g₂ ≠ 0 := hne.resolve_left (not_not.mpr hg₁)
      refine ⟨3, Set.mem_univ _, by simp [θ, act_ofMulAction], fun hact ↦ ?_⟩
      rw [hact_iff] at hact
      have hval : ((if g₁ = 0 then (1 : Equiv.Perm (Fin 5)) else s₁) *
          (if g₂ = 0 then (1 : Equiv.Perm (Fin 5)) else s₂)) (3 : Fin 5) = 3 := hact
      rw [ite_eq_left hg₁, ite_eq_right hg₂, one_mul] at hval
      exact absurd hval (by decide)
    · refine ⟨1, Set.mem_univ _, by simp [θ, act_ofMulAction], fun hact ↦ ?_⟩
      rw [hact_iff] at hact
      have hval : ((if g₁ = 0 then (1 : Equiv.Perm (Fin 5)) else s₁) *
          (if g₂ = 0 then (1 : Equiv.Perm (Fin 5)) else s₂)) (1 : Fin 5) = 1 := hact
      rw [ite_eq_right hg₁] at hval
      by_cases hg₂ : g₂ = 0
      · rw [ite_eq_left hg₂, mul_one] at hval
        exact absurd hval (by decide)
      · rw [ite_eq_right hg₂] at hval
        exact absurd hval (by decide)
  have hnstf0 : ¬ @IsStronglyTopologicallyFreeAt (Multiplicative (ZMod 2 × ZMod 2)) (Fin 5) _
      θ tX 0 := by
    intro hstf
    let g : Fin 2 → Multiplicative (ZMod 2 × ZMod 2)
      | 0 => Multiplicative.ofAdd (1, 0)
      | 1 => Multiplicative.ofAdd (0, 1)
    have hgne : ∀ i, g i ≠ 1 := fun i ↦ by fin_cases i <;> decide
    have hdom : ∀ i, (0 : Fin 5) ∈ θ.dom (g i) := fun _ ↦ by simp [θ, act_ofMulAction]
    have hact : ∀ i, (0 : Fin 5) ∈ θ.act (g i) 0 := by
      intro i
      rw [hact_iff]
      fin_cases i
      · change (s₁ * 1) (0 : Fin 5) = 0; decide
      · change (1 * s₂) (0 : Fin 5) = 0; decide
    obtain ⟨y, -, hy⟩ :=
      hstf 2 g hgne hdom hact Set.univ (@isOpen_univ (Fin 5) tX) (Set.mem_univ _)
    fin_cases y
    · exact (hy 0).2 ((hact_iff _ _).mpr (by change (s₁ * 1) (0 : Fin 5) = 0; decide))
    · exact (hy 1).2 ((hact_iff _ _).mpr (by change (1 * s₂) (1 : Fin 5) = 1; decide))
    · exact (hy 1).2 ((hact_iff _ _).mpr (by change (1 * s₂) (2 : Fin 5) = 2; decide))
    · exact (hy 0).2 ((hact_iff _ _).mpr (by change (s₁ * 1) (3 : Fin 5) = 3; decide))
    · exact (hy 0).2 ((hact_iff _ _).mpr (by change (s₁ * 1) (4 : Fin 5) = 4; decide))
  let _ := htop
  have heff : @TopologicalGroupoid.IsEffectiveGroupoid (TransformationObj θ) _
      (@instTopologicalSpaceTotalTransformationObj (Multiplicative (ZMod 2 × ZMod 2)) (Fin 5) _
        θ inferInstance tX) :=
    @isTopologicallyFree_iff_isEffectiveGroupoid (Multiplicative (ZMod 2 × ZMod 2)) (Fin 5) _ θ
      inferInstance inferInstance tX htop |>.mp htf
  have hnje : ¬ @TopologicalGroupoid.IsJointlyEffectiveWhereEffective (TransformationObj θ) _
      (@instTopologicalSpaceTotalTransformationObj (Multiplicative (ZMod 2 × ZMod 2)) (Fin 5) _
        θ inferInstance tX) := by
    rw [← @isRelativelyStronglyTopologicallyFree_iff_isJointlyEffectiveWhereEffective
      (Multiplicative (ZMod 2 × ZMod 2)) (Fin 5) _ θ inferInstance inferInstance tX htop]
    exact fun h ↦ hnstf0 (h 0 (htf 0))
  exact ⟨Multiplicative (ZMod 2 × ZMod 2), Fin 5, inferInstance, inferInstance, inferInstance,
    tX, inferInstance, θ, htop, htf, fun h ↦ hnstf0 (h 0), fun h ↦ hnstf0 (h 0 (htf 0)), heff,
    hnje⟩

end Witnesses

end PaperLib.PartialMulAction
