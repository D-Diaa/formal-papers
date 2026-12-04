/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.DomainTopology.DirectedDetermined
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.Order.Category.PartOrd

/-!
# Small Limits and Forgetful Limit Preservation for Directed-Complete Partial Orders

Establishes directed-completeness of `DirSupClosed` subsets (in particular Scott-closed sets and
principal down-sets `Set.Iic`), constructs explicit compatible-section limit cones
(`Order.DcpoCat.sectionsCone`), proves small completeness (`HasLimitsOfSize`,
`HasFiniteLimits`) of `Order.DcpoCat.{u}`, defines the forgetful functor
`Order.DcpoCat.forgetToPartOrd : Order.DcpoCat.{u} ⥤ PartOrd.{u}`, proves that both
`forget Order.DcpoCat.{u}` and `Order.DcpoCat.forgetToPartOrd` preserve small and finite
limits, characterizes monomorphisms in `Order.DcpoCat.{u}` as injective Scott-continuous maps, and
records concrete examples.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Order.DcpoCat.Sections`, `Order.DcpoCat.sectionsCone`, `Order.DcpoCat.isLimitSectionsCone`,
  `Order.DcpoCat.isLimitForgetSectionsCone`: compatible sections of a diagram in `Order.DcpoCat`
  and explicit limit cones in `Order.DcpoCat.{u}` and `Type u`.
- `Order.DcpoCat.forgetToPartOrd`, `Order.DcpoCat.isLimitForgetToPartOrdSectionsCone`: forgetful
  functor `Order.DcpoCat.{u} ⥤ PartOrd.{u}` and its preserved section limit cone.
- `Order.DcpoCat.minTwoMulUnitInterval`: Scott-continuous endomorphism `x ↦ min (2 * x) 1` on
  `Set.Icc (0 : ℝ) 1`.

## Main results

- `Order.DirSupClosed.isDirectedComplete`, `Order.IsDirectedComplete.subtype_of_dirSupClosed`,
  `Order.IsDirectedComplete.Iic`: directed-completeness for `DirSupClosed` subsets and principal
  down-sets `Set.Iic a`.
- `Order.DcpoCat.Sections.instPartialOrder`, `Order.DcpoCat.Sections.le_iff`,
  `Order.DcpoCat.Sections.instIsDirectedComplete`, `Order.DcpoCat.Sections.scottContinuous_proj`,
  `Order.DcpoCat.Sections.scottContinuous_lift`: order, dcpo structure, and Scott-continuity for
  compatible sections.
- `Order.DcpoCat.instHasLimitsOfShape`, `Order.DcpoCat.instHasLimitsOfSize`,
  `Order.DcpoCat.instHasFiniteLimits`, `Order.DcpoCat.instPreservesLimitsOfShapeForget`,
  `Order.DcpoCat.instPreservesLimitsOfSizeForget`,
  `Order.DcpoCat.instPreservesFiniteLimitsForget`: small completeness and forgetful limit
  preservation for `Order.DcpoCat.{u}`.
- `Order.DcpoCat.instPreservesLimitsOfShapeForgetToPartOrd`,
  `Order.DcpoCat.instPreservesLimitsOfSizeForgetToPartOrd`,
  `Order.DcpoCat.instPreservesFiniteLimitsForgetToPartOrd`, `Order.DcpoCat.mono_iff_injective`,
  `Order.DcpoCat.instPreservesMonomorphismsForget`: limit preservation for `forgetToPartOrd` and
  monomorphism characterization in `Order.DcpoCat.{u}`.
- `Order.DcpoCat.nontrivial_equalizer_min_double_unitInterval`,
  `Order.not_isDirectedComplete_Iio_real`: concrete examples of a nontrivial equalizer in
  `Order.DcpoCat.{0}` and a lower set failing directed-completeness.

## References

* [G. Gierz et al., *A Compendium of Continuous Lattices*][GierzEtAl1980] (1980), Springer-Verlag,
  Berlin–New York, doi:10.1007/978-3-642-67678-9, ISBN 3-540-10111-X.
* [S. Abramsky and A. Jung, *Domain Theory*][abramsky_jung_1994] (1994), Handbook of Logic in
  Computer Science, Vol. 3, Oxford University Press, MR1365749.
* [E. Riehl, *Category Theory in Context*][riehl2017] (2017), Dover Publications, ISBN 048680903X,
  Zbl 1348.18001.

## Tags

domain theory, dcpo, categorical limits, forgetful functor, monomorphism
-/

public section

open CategoryTheory Limits Set

universe w v u

namespace Order

section Subsets

/-- A `DirSupClosed` subset of a directed-complete partial order is itself directed-complete
under the induced subtype order, with directed least upper bounds computed in the ambient
poset. -/
theorem IsDirectedComplete.subtype_of_dirSupClosed {P : Type*} [PartialOrder P]
    [IsDirectedComplete P] {s : Set P} (hs : DirSupClosed s) : IsDirectedComplete s where
  exists_isLUB D hne hdir := by
    have hD_img_ne : ((Subtype.val '' D) : Set P).Nonempty := hne.image Subtype.val
    have hD_img_dir : DirectedOn (· ≤ ·) (Subtype.val '' D) :=
      directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)
    have hD_img_sub : Subtype.val '' D ⊆ s := by
      intro x hx
      rcases hx with ⟨y, _, rfl⟩
      exact y.2
    let u : P := directedSup (Subtype.val '' D) hD_img_ne hD_img_dir
    have hu : IsLUB (Subtype.val '' D) u := isLUB_directedSup hD_img_ne hD_img_dir
    have hu_mem : u ∈ s := hs hD_img_sub hD_img_ne hD_img_dir hu
    refine ⟨⟨u, hu_mem⟩, ⟨fun y hy ↦ hu.1 (Set.mem_image_of_mem Subtype.val hy), ?_⟩⟩
    rintro ⟨b, hb⟩ hupper
    refine hu.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hupper hy

/-- Alias for `Order.IsDirectedComplete.subtype_of_dirSupClosed` allowing dot notation on
`DirSupClosed`. -/
theorem DirSupClosed.isDirectedComplete {P : Type*} [PartialOrder P]
    [IsDirectedComplete P] {s : Set P} (hs : DirSupClosed s) : IsDirectedComplete s :=
  IsDirectedComplete.subtype_of_dirSupClosed hs

/-- Every principal down-set `Set.Iic a` in a directed-complete partial order is
directed-complete (since `Set.Iic a` is `DirSupClosed`). -/
theorem IsDirectedComplete.Iic {P : Type*} [PartialOrder P] [IsDirectedComplete P] (a : P) :
    IsDirectedComplete (Set.Iic a) :=
  IsDirectedComplete.subtype_of_dirSupClosed (DirSupClosed.Iic a)

end Subsets

namespace DcpoCat

section Limits

/-- Compatible sections of a diagram `F : J ⥤ DcpoCat.{u}`, equipped with the coordinatewise
partial order. -/
structure Sections {J : Type v} [Category.{w} J] (F : J ⥤ DcpoCat.{u}) : Type (max v u) where
  /-- Coordinate family of elements at each vertex `j : J`. -/
  val : ∀ j : J, F.obj j
  /-- Compatibility of the section along every morphism in `J`. -/
  prop : ∀ {i j : J} (f : i ⟶ j), F.map f (val i) = val j

namespace Sections

variable {J : Type v} [Category.{w} J] {F : J ⥤ DcpoCat.{u}}

@[ext]
theorem ext {s t : Sections F} (h : ∀ j : J, s.val j = t.val j) : s = t := by
  cases s; cases t; simp only [mk.injEq]; exact funext h

/-- Coordinatewise partial order on `Order.DcpoCat.Sections F`. -/
instance instPartialOrder : PartialOrder (Sections F) where
  le s t := ∀ j : J, s.val j ≤ t.val j
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ j := (h₁ j).trans (h₂ j)
  le_antisymm _ _ h₁ h₂ := ext fun j ↦ le_antisymm (h₁ j) (h₂ j)

/-- Order characterization for `Order.DcpoCat.Sections F` via coordinatewise comparison. -/
theorem le_iff (s t : Sections F) : s ≤ t ↔ ∀ j : J, s.val j ≤ t.val j :=
  Iff.rfl

private lemma directedOn_proj {D : Set (Sections F)} (hdir : DirectedOn (· ≤ ·) D) (j : J) :
    DirectedOn (· ≤ ·) ((fun s : Sections F ↦ s.val j) '' D) :=
  directedOn_image.mpr (hdir.mono fun _ _ h ↦ h j)

private theorem directed_compat {D : Set (Sections F)} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) {i j : J} (f : i ⟶ j) :
    let u : ∀ k : J, F.obj k := fun k ↦
      directedSup ((fun s : Sections F ↦ s.val k) '' D) (hne.image _) (directedOn_proj hdir k)
    F.map f (u i) = u j := by
  intro u
  have hDi_ne : ((fun s : Sections F ↦ s.val i) '' D).Nonempty := hne.image _
  have hDi_dir : DirectedOn (· ≤ ·) ((fun s : Sections F ↦ s.val i) '' D) :=
    directedOn_proj hdir i
  have hf_lub : IsLUB ((F.map f) '' ((fun s : Sections F ↦ s.val i) '' D)) (F.map f (u i)) :=
    (F.map f).hom.scottContinuous hDi_ne hDi_dir (isLUB_directedSup hDi_ne hDi_dir)
  have himg_eq : (F.map f) '' ((fun s : Sections F ↦ s.val i) '' D) =
      (fun s : Sections F ↦ s.val j) '' D := by
    rw [Set.image_image]
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, (s.prop f).symm⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, s.prop f⟩
  rw [himg_eq] at hf_lub
  exact hf_lub.unique (isLUB_directedSup (hne.image _) (directedOn_proj hdir j))

private noncomputable def coordDirectedSup {D : Set (Sections F)} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) : Sections F where
  val k := directedSup ((fun s : Sections F ↦ s.val k) '' D) (hne.image _)
    (directedOn_proj hdir k)
  prop f := directed_compat hne hdir f

private lemma isLUB_coordDirectedSup {D : Set (Sections F)} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) : IsLUB D (coordDirectedSup hne hdir) := by
  refine ⟨fun s hs k ↦ ?_, fun b hb k ↦ ?_⟩
  · exact (isLUB_directedSup (hne.image _) (directedOn_proj hdir k)).1 ⟨s, hs, rfl⟩
  · refine (isLUB_directedSup (hne.image _) (directedOn_proj hdir k)).2 ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hb hs k

/-- Directed completeness of `Order.DcpoCat.Sections F` via coordinatewise directed suprema. -/
instance instIsDirectedComplete : IsDirectedComplete (Sections F) where
  exists_isLUB _ hne hdir := ⟨coordDirectedSup hne hdir, isLUB_coordDirectedSup hne hdir⟩

/-- Coordinate projections from `Order.DcpoCat.Sections F` are Scott-continuous. -/
theorem scottContinuous_proj (j : J) : ScottContinuous (fun s : Sections F ↦ s.val j) := by
  intro D hne hdir u hu
  obtain rfl : u = coordDirectedSup hne hdir := hu.unique (isLUB_coordDirectedSup hne hdir)
  exact isLUB_directedSup (hne.image _) (directedOn_proj hdir j)

/-- Maps into `Order.DcpoCat.Sections F` are Scott-continuous whenever all coordinate components
are Scott-continuous. -/
theorem scottContinuous_lift {P : Type*} [Preorder P] (g : ∀ j : J, P → F.obj j)
    (hg_scott : ∀ j : J, ScottContinuous (g j))
    (hg_compat : ∀ {i j : J} (f : i ⟶ j) (x : P), F.map f (g i x) = g j x) :
    ScottContinuous (fun x : P ↦ (⟨fun j ↦ g j x, fun f ↦ hg_compat f x⟩ : Sections F)) := by
  intro D hne hdir a ha
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ j
    exact (hg_scott j hne hdir ha).1 ⟨x, hx, rfl⟩
  · rintro b hb j
    refine (hg_scott j hne hdir ha).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hb ⟨x, hx, rfl⟩ j

end Sections

/-- Explicit limit cone for `F : J ⥤ DcpoCat.{u}` on `Order.DcpoCat.Sections F`. -/
@[expose, simps pt]
def sectionsCone {J : Type u} [Category.{w} J] (F : J ⥤ DcpoCat.{u}) : Cone F where
  pt := of (Sections F)
  π.app j := ofHom ⟨fun s ↦ s.val j, Sections.scottContinuous_proj j⟩
  π.naturality _ _ f := hom_ext fun s ↦ (s.prop f).symm

/-- Evaluation of the `j`-th projection of `Order.DcpoCat.sectionsCone F`. -/
@[grind =]
theorem sectionsCone_π_app_apply {J : Type u} [Category.{w} J] (F : J ⥤ DcpoCat.{u})
    (j : J) (s : (sectionsCone F).pt) : (sectionsCone F).π.app j s = s.val j := rfl

/-- `Order.DcpoCat.sectionsCone F` is a limit cone in `Order.DcpoCat.{u}`. -/
@[expose]
def isLimitSectionsCone {J : Type u} [Category.{w} J] (F : J ⥤ DcpoCat.{u}) :
    IsLimit (sectionsCone F) where
  lift c := ofHom (P := c.pt) (Q := Sections F)
    ⟨fun x ↦ ⟨fun j ↦ c.π.app j x, fun f ↦ ConcreteCategory.congr_hom (c.w f) x⟩,
      Sections.scottContinuous_lift (fun j x ↦ c.π.app j x)
        (fun j ↦ (c.π.app j).hom.scottContinuous)
        (fun f x ↦ ConcreteCategory.congr_hom (c.w f) x)⟩
  fac _ _ := rfl
  uniq _ _ hm := hom_ext fun x ↦
    Sections.ext fun j ↦ ConcreteCategory.congr_hom (hm j) x

/-- Image of `Order.DcpoCat.sectionsCone F` under `forget Order.DcpoCat.{u}` is a limit cone in
`Type u`. -/
@[expose]
def isLimitForgetSectionsCone {J : Type u} [Category.{w} J] (F : J ⥤ DcpoCat.{u}) :
    IsLimit ((forget DcpoCat.{u}).mapCone (sectionsCone F)) where
  lift c := TypeCat.ofHom fun x ↦
    (⟨fun j ↦ c.π.app j x, fun f ↦ ConcreteCategory.congr_hom (c.w f) x⟩ : Sections F)
  fac _ _ := rfl
  uniq _ _ hm := by
    ext x
    exact Sections.ext fun j ↦ ConcreteCategory.congr_hom (hm j) x

private instance instHasLimitsOfShapeSameUniv (J : Type u) [Category.{w} J] :
    HasLimitsOfShape J DcpoCat.{u} where
  has_limit F := ⟨sectionsCone F, isLimitSectionsCone F⟩

/-- `Order.DcpoCat.{u}` has limits of every `u`-small diagram shape `J`. -/
instance instHasLimitsOfShape (J : Type v) [Category.{w} J] [Small.{u} J] :
    HasLimitsOfShape J DcpoCat.{u} :=
  hasLimitsOfShape_of_equivalence (Shrink.equivalence.{u} J).symm

/-- `Order.DcpoCat.{u}` has all limits of size `{w, v}` whenever `UnivLE.{v, u}`. -/
instance instHasLimitsOfSize [UnivLE.{v, u}] : HasLimitsOfSize.{w, v} DcpoCat.{u} where
  has_limits_of_shape _ _ := inferInstance

/-- `Order.DcpoCat.{u}` has finite limits. -/
instance instHasFiniteLimits : HasFiniteLimits DcpoCat.{u} :=
  hasFiniteLimits_of_hasLimitsOfSize₀ DcpoCat.{u}

private noncomputable instance instPreservesLimitsOfShapeForgetSameUniv
    (J : Type u) [Category.{w} J] : PreservesLimitsOfShape J (forget DcpoCat.{u}) where
  preservesLimit {F} :=
    preservesLimit_of_preserves_limit_cone (isLimitSectionsCone F) (isLimitForgetSectionsCone F)

/-- `forget Order.DcpoCat.{u}` preserves limits of every `u`-small diagram shape `J`. -/
noncomputable instance instPreservesLimitsOfShapeForget
    (J : Type v) [Category.{w} J] [Small.{u} J] :
    PreservesLimitsOfShape J (forget DcpoCat.{u}) :=
  preservesLimitsOfShape_of_equiv (Shrink.equivalence.{u} J).symm (forget DcpoCat.{u})

/-- `forget Order.DcpoCat.{u}` preserves limits of size `{w, v}` whenever `UnivLE.{v, u}`. -/
noncomputable instance instPreservesLimitsOfSizeForget [UnivLE.{v, u}] :
    PreservesLimitsOfSize.{w, v} (forget DcpoCat.{u}) where
  preservesLimitsOfShape := inferInstance

/-- `forget Order.DcpoCat.{u}` preserves finite limits. -/
noncomputable instance instPreservesFiniteLimitsForget :
    PreservesFiniteLimits (forget DcpoCat.{u}) :=
  Limits.PreservesLimitsOfSize.preservesFiniteLimits.{0, 0, u, u, u + 1, u + 1}
    (forget DcpoCat.{u})

end Limits

section ForgetToPartOrd

/-- Canonical forgetful functor `Order.DcpoCat.{u} ⥤ PartOrd.{u}` forgetting directed
completeness and viewing Scott-continuous maps as monotone maps. -/
@[expose]
def forgetToPartOrd : DcpoCat.{u} ⥤ PartOrd.{u} where
  obj P := PartOrd.of P
  map f := PartOrd.ofHom ⟨f.hom, f.hom.monotone⟩
  map_id _ := PartOrd.ext fun _ ↦ rfl
  map_comp _ _ := PartOrd.ext fun _ ↦ rfl

@[simp, grind =]
theorem forgetToPartOrd_obj (P : DcpoCat.{u}) :
    forgetToPartOrd.obj P = PartOrd.of P := rfl

@[grind =]
theorem forgetToPartOrd_map {P Q : DcpoCat.{u}} (f : P ⟶ Q) (x : P) :
    forgetToPartOrd.map f x = f x := rfl

/-- `Order.DcpoCat.forgetToPartOrd` is faithful. -/
instance instFaithfulForgetToPartOrd : forgetToPartOrd.{u}.Faithful where
  map_injective h := hom_ext fun x ↦ ConcreteCategory.congr_hom h x

/-- `HasForget₂ DcpoCat.{u} PartOrd.{u}` witness via `Order.DcpoCat.forgetToPartOrd`. -/
instance instHasForget₂PartOrd : HasForget₂ DcpoCat.{u} PartOrd.{u} where
  forget₂ := forgetToPartOrd.{u}

/-- The `forgetToPartOrd`-image of `Order.DcpoCat.sectionsCone F` is a limit cone in
`PartOrd.{u}`. -/
@[expose]
def isLimitForgetToPartOrdSectionsCone {J : Type u} [Category.{w} J] (F : J ⥤ DcpoCat.{u}) :
    IsLimit (forgetToPartOrd.mapCone (sectionsCone F)) where
  lift c := PartOrd.ofHom (X := c.pt) (Y := Sections F)
    ⟨fun x ↦ ⟨fun j ↦ c.π.app j x, fun f ↦ ConcreteCategory.congr_hom (c.w f) x⟩,
      fun _ _ hxy j ↦ (c.π.app j).hom.monotone hxy⟩
  fac _ _ := rfl
  uniq _ _ hm := PartOrd.ext fun x ↦
    Sections.ext fun j ↦ ConcreteCategory.congr_hom (hm j) x

private noncomputable instance instPreservesLimitsOfShapeForgetToPartOrdSameUniv
    (J : Type u) [Category.{w} J] :
    PreservesLimitsOfShape J forgetToPartOrd.{u} where
  preservesLimit {F} :=
    preservesLimit_of_preserves_limit_cone (isLimitSectionsCone F)
      (isLimitForgetToPartOrdSectionsCone F)

/-- `Order.DcpoCat.forgetToPartOrd` preserves limits of every `u`-small diagram shape `J`. -/
noncomputable instance instPreservesLimitsOfShapeForgetToPartOrd
    (J : Type v) [Category.{w} J] [Small.{u} J] :
    PreservesLimitsOfShape J forgetToPartOrd.{u} :=
  preservesLimitsOfShape_of_equiv (Shrink.equivalence.{u} J).symm forgetToPartOrd.{u}

/-- `Order.DcpoCat.forgetToPartOrd` preserves limits of size `{w, v}` whenever `UnivLE.{v, u}`. -/
noncomputable instance instPreservesLimitsOfSizeForgetToPartOrd [UnivLE.{v, u}] :
    PreservesLimitsOfSize.{w, v} forgetToPartOrd.{u} where
  preservesLimitsOfShape := inferInstance

/-- `Order.DcpoCat.forgetToPartOrd` preserves finite limits. -/
noncomputable instance instPreservesFiniteLimitsForgetToPartOrd :
    PreservesFiniteLimits forgetToPartOrd.{u} :=
  Limits.PreservesLimitsOfSize.preservesFiniteLimits.{0, 0, u, u, u + 1, u + 1} forgetToPartOrd.{u}

end ForgetToPartOrd

section Monomorphisms

/-- A morphism in `Order.DcpoCat.{u}` is monic if and only if its underlying function is
injective. -/
theorem mono_iff_injective {P Q : DcpoCat.{u}} (f : P ⟶ Q) :
    Mono f ↔ Function.Injective f := by
  refine ⟨fun hf x₁ x₂ hfx ↦ ?_, ConcreteCategory.mono_of_injective f⟩
  let pt : DcpoCat.{u} := of PUnit.{u + 1}
  let g₁ : pt ⟶ P := ofHom ⟨fun _ ↦ x₁, ScottContinuous.const x₁⟩
  let g₂ : pt ⟶ P := ofHom ⟨fun _ ↦ x₂, ScottContinuous.const x₂⟩
  have hg : g₁ ≫ f = g₂ ≫ f := hom_ext fun _ ↦ hfx
  exact DFunLike.congr_fun (_root_.congrArg Hom.hom ((cancel_mono f).mp hg)) PUnit.unit

/-- `forget Order.DcpoCat.{u}` preserves monomorphisms. -/
instance instPreservesMonomorphismsForget :
    (forget DcpoCat.{u}).PreservesMonomorphisms where
  preserves f hf := (mono_iff_injective f).mp hf |> (CategoryTheory.mono_iff_injective _).mpr

end Monomorphisms

end DcpoCat

section Witnesses

/-- The Scott-continuous endomap `x ↦ min (2 * x) 1` on the unit interval `Set.Icc (0 : ℝ) 1`. -/
@[expose]
noncomputable def DcpoCat.minTwoMulUnitInterval :
    ScottContinuousHom (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) where
  toFun x := ⟨min (2 * x.1) 1,
    ⟨le_min (mul_nonneg zero_le_two x.2.1) zero_le_one, min_le_right _ _⟩⟩
  scottContinuous' := by
    intro D _ _ u hu
    let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨min (2 * x.1) 1, ⟨le_min (mul_nonneg zero_le_two x.2.1) zero_le_one, min_le_right _ _⟩⟩
    have hf_mono : Monotone f := fun x y hxy ↦
      Subtype.mk_le_mk.mpr (min_le_min_right 1 (mul_le_mul_of_nonneg_left hxy zero_le_two))
    refine ⟨fun y hy ↦ by rcases hy with ⟨x, hx, rfl⟩; exact hf_mono (hu.1 hx), fun b hb ↦ ?_⟩
    rw [← Subtype.coe_le_coe]
    by_cases hhalf : 2 * u.1 ≤ 1
    · have hupper : ∀ x ∈ D, x.1 ≤ b.1 / 2 := fun x hx ↦ by
        have hfx : min (2 * x.1) 1 ≤ b.1 := hb ⟨x, hx, rfl⟩
        have hx1 : x.1 ≤ u.1 := hu.1 hx
        have hx2 : 2 * x.1 ≤ (1 : ℝ) := (mul_le_mul_of_nonneg_left hx1 zero_le_two).trans hhalf
        linarith [min_eq_left hx2]
      let bHalf : Set.Icc (0 : ℝ) 1 := ⟨b.1 / 2, div_nonneg b.2.1 zero_le_two, by linarith [b.2.2]⟩
      have hu_le : u ≤ bHalf := hu.2 fun x hx ↦ Subtype.coe_le_coe.mp (hupper x hx)
      have hu_le' : u.1 ≤ b.1 / 2 := hu_le
      linarith [min_eq_left hhalf]
    · push Not at hhalf
      have hex_lt : ∃ x ∈ D, (1 : ℝ) / 2 < x.1 := by
        by_contra hnone
        push Not at hnone
        let halfPt : Set.Icc (0 : ℝ) 1 := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
        have hu_le : u ≤ halfPt := hu.2 fun x hx ↦ Subtype.coe_le_coe.mp (hnone x hx)
        have hu_le' : u.1 ≤ (1 : ℝ) / 2 := hu_le
        linarith
      obtain ⟨x, hx, hx_gt⟩ := hex_lt
      have hfx : min (2 * x.1) 1 ≤ b.1 := hb ⟨x, hx, rfl⟩
      linarith [min_eq_right hhalf.le, min_eq_right (show (1 : ℝ) ≤ 2 * x.1 by linarith)]

/-- On the unit interval `Set.Icc (0 : ℝ) 1`, both the underlying dcpo and the equalizer of
the identity and `x ↦ min (2 * x) 1` in `Order.DcpoCat.{0}` are nontrivial (witnessed by the
constant maps at `0` and `1`). -/
theorem DcpoCat.nontrivial_equalizer_min_double_unitInterval :
    let _ : IsDirectedComplete (Set.Icc (0 : ℝ) 1) := isDirectedComplete_unitInterval
    let D : DcpoCat.{0} := DcpoCat.of (Set.Icc (0 : ℝ) 1)
    let g : D ⟶ D := DcpoCat.ofHom DcpoCat.minTwoMulUnitInterval
    Nontrivial (D : Type) ∧ Nontrivial (Limits.equalizer (C := DcpoCat.{0}) (𝟙 D) g : Type) := by
  intro _ D g
  let x0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let x1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  refine ⟨⟨⟨x0, x1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩, ?_⟩
  let pt : DcpoCat.{0} := DcpoCat.of PUnit.{1}
  let c0 : pt ⟶ D := DcpoCat.ofHom ⟨fun _ ↦ x0, ScottContinuous.const x0⟩
  let c1 : pt ⟶ D := DcpoCat.ofHom ⟨fun _ ↦ x1, ScottContinuous.const x1⟩
  have hc0 : c0 ≫ 𝟙 D = c0 ≫ g := DcpoCat.hom_ext fun _ ↦
    Subtype.ext (by simp [c0, g, DcpoCat.minTwoMulUnitInterval, x0])
  have hc1 : c1 ≫ 𝟙 D = c1 ≫ g := DcpoCat.hom_ext fun _ ↦
    Subtype.ext (by norm_num [c1, g, DcpoCat.minTwoMulUnitInterval, x1])
  let eqObj := Limits.equalizer (C := DcpoCat.{0}) (𝟙 D) g
  let ι : eqObj ⟶ D := Limits.equalizer.ι (C := DcpoCat.{0}) (𝟙 D) g
  let l0 : pt ⟶ eqObj := Limits.equalizer.lift c0 hc0
  let l1 : pt ⟶ eqObj := Limits.equalizer.lift c1 hc1
  refine ⟨⟨l0 PUnit.unit, l1 PUnit.unit, fun h ↦ ?_⟩⟩
  have h01 : x0 = x1 := by
    have h0 : ι (l0 PUnit.unit) = x0 :=
      ConcreteCategory.congr_hom (Limits.equalizer.lift_ι c0 hc0) PUnit.unit
    have h1 : ι (l1 PUnit.unit) = x1 :=
      ConcreteCategory.congr_hom (Limits.equalizer.lift_ι c1 hc1) PUnit.unit
    exact h0.symm.trans ((congrArg ι h).trans h1)
  exact zero_ne_one (congrArg Subtype.val h01)

/-- The non-Scott-closed lower set `Set.Iio (1 : ℝ)` is not directed-complete, since `[0, 1)`
is a nonempty directed subset with no least upper bound in `Set.Iio (1 : ℝ)`. -/
theorem not_isDirectedComplete_Iio_real : ¬ IsDirectedComplete (Set.Iio (1 : ℝ)) := by
  intro hdc
  let D : Set (Set.Iio (1 : ℝ)) := {x | (0 : ℝ) ≤ x.1}
  have hDne : D.Nonempty := ⟨⟨0, zero_lt_one⟩, (le_rfl : (0 : ℝ) ≤ 0)⟩
  have hDdir : DirectedOn (· ≤ ·) D := fun a ha b _hb ↦ by
    have ha' : (0 : ℝ) ≤ a.1 := ha
    refine ⟨max a b, ?_, le_max_left _ _, le_max_right _ _⟩
    exact le_trans ha' (Subtype.coe_le_coe.mpr (le_max_left a b))
  obtain ⟨u, hu⟩ := @IsDirectedComplete.exists_isLUB _ _ hdc D hDne hDdir
  have hu_lt : u.1 < 1 := Set.mem_Iio.mp u.2
  have h0mem : (⟨0, zero_lt_one⟩ : Set.Iio (1 : ℝ)) ∈ D := (le_rfl : (0 : ℝ) ≤ 0)
  have h0le : (0 : ℝ) ≤ u.1 := hu.1 h0mem
  have hmid_lt : (u.1 + 1) / 2 < 1 := by linarith
  have hmid_nonneg : (0 : ℝ) ≤ (u.1 + 1) / 2 := by linarith
  have hmid_mem : (⟨(u.1 + 1) / 2, hmid_lt⟩ : Set.Iio (1 : ℝ)) ∈ D := hmid_nonneg
  have hmid_le : (u.1 + 1) / 2 ≤ u.1 := hu.1 hmid_mem
  linarith

end Witnesses

end Order
