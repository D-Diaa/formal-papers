/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.Compactification.AffineLine
public import TauCeti.AlgebraicGeometry.Compactification.Cofiltered
public import TauCeti.AlgebraicGeometry.Compactification.DenseReplacement.Basic
public import TauCeti.CategoryTheory.Filtered.Comparison

/-!
# Cofiltered Descent, Birationality, and Global Sections on Scheme Compactifications

Many geometric invariants of a compactifiable morphism `f : X ⟶ S` are constructed by choosing an
auxiliary compactification `C : Compactification f` (or `C : DenseCompactification f`) and proving
that every refinement morphism induces an isomorphism. This module establishes the categorical
initiality and cofiltered limit/colimit descent principles governing compactification-independent
invariants, without completeness or cocompleteness assumptions on the target category, and proves
integrality, birational function-field invariance, and constant global regular functions on
schematically dense compactifications of integral schemes.

## Main declarations

* `PaperLib.AlgebraicGeometry.Compactification.initial_denseInclusion` and
  `PaperLib.AlgebraicGeometry.Compactification.final_denseInclusion_op`: the inclusion
  `(denseCompactificationProperty f).ι` of schematically dense compactifications is functor-initial,
  and its opposite functor is functor-final.
* `PaperLib.AlgebraicGeometry.Compactification.hasLimit_iff_comp_denseInclusion`,
  `PaperLib.AlgebraicGeometry.Compactification.limitIsoCompDenseInclusion`,
  `PaperLib.AlgebraicGeometry.Compactification.hasColimit_op_iff_comp_denseInclusion_op`, and
  `PaperLib.AlgebraicGeometry.Compactification.colimitOpIsoCompDenseInclusionOp`: equivalence of
  limits over `TauCeti.Compactification f` and `TauCeti.DenseCompactification f`, and dually of
  colimits over their opposites.
* `PaperLib.CategoryTheory.Functor.cofilteredComparisonCone`,
  `PaperLib.CategoryTheory.Functor.isLimitCofilteredComparisonCone`,
  `PaperLib.CategoryTheory.Functor.cofilteredComparisonCocone`, and
  `PaperLib.CategoryTheory.Functor.isColimitCofilteredComparisonCocone`: universal limit cones and
  colimit cocones built from `cofilteredComparison` for morphism-inverting functors on a cofiltered
  category in an arbitrary target category `D`.
* `PaperLib.CategoryTheory.Functor.hasLimit_of_isCofiltered_isIso`,
  `PaperLib.CategoryTheory.Functor.hasColimit_of_isCofiltered_isIso`,
  `PaperLib.CategoryTheory.Functor.isIso_limit_π_of_isCofiltered_isIso`, and
  `PaperLib.CategoryTheory.Functor.isIso_colimit_ι_of_isCofiltered_isIso`: existence and projection
  or coprojection invertibility for limits and colimits of morphism-inverting functors on nonempty
  cofiltered categories, with specializations
  `PaperLib.AlgebraicGeometry.Compactification.limitEvalIso`,
  `PaperLib.AlgebraicGeometry.Compactification.limitIsoObjIdentity`,
  `PaperLib.AlgebraicGeometry.DenseCompactification.limitEvalIso`, and
  `PaperLib.AlgebraicGeometry.DenseCompactification.limitIsoObjIdentity`.
* `PaperLib.AlgebraicGeometry.DenseCompactification.isIntegral_Xbar`,
  `PaperLib.AlgebraicGeometry.DenseCompactification.functionFieldIso`, and
  `PaperLib.AlgebraicGeometry.DenseCompactification.functionFieldFunctor`: integrality of the
  ambient scheme, stalk-pullback function-field isomorphism, and refinement-inverting function-field
  functor on `TauCeti.DenseCompactification f` when `X` is integral.
* `PaperLib.AlgebraicGeometry.DenseCompactification.isIso_p_appTop_of_section`,
  `PaperLib.AlgebraicGeometry.DenseCompactification.globalSectionsRingEquivOfSection`,
  `PaperLib.AlgebraicGeometry.DenseCompactification.isIso_p_appTop_of_isAlgClosed`,
  `PaperLib.AlgebraicGeometry.DenseCompactification.globalSectionsRingEquivOfIsAlgClosed`, and
  `PaperLib.AlgebraicGeometry.DenseCompactification.globalSectionsOpFunctor`: constancy of global
  regular functions on dense compactifications over a field in the presence of a rational point or
  over an algebraically closed base field, contrasted with `Spec K[X]` vs `ℙ¹_K` over an arbitrary
  field `K` (in `PaperLib.AlgebraicGeometry.DenseCompactification`:
  `isField_top_projectiveLine_denseCompactification`,
  `globalSectionsProjectiveLineRingEquiv`, and `not_isField_top_affineLine`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite TauCeti

universe u v w

/-! ### Universal Cofiltered Limit and Colimit Descent Without Completeness Assumptions -/

namespace PaperLib.CategoryTheory.Functor

section CofilteredOrEmpty

variable {J D : Type*} [Category* J] [Category* D] [IsCofilteredOrEmpty J]
variable (F : J ⥤ D) [∀ (i j : J) (u : i ⟶ j), IsIso (F.map u)]

/-- For a functor `F : J ⥤ D` out of a (possibly empty) cofiltered category sending every morphism
to an isomorphism and any fixed object `i₀ : J`, the canonical comparison morphisms
`(F.cofilteredComparison i₀ j).hom : F.obj i₀ ⟶ F.obj j` assemble into a cone over `F` with vertex
`F.obj i₀`. -/
@[expose, implicit_reducible]
noncomputable def cofilteredComparisonCone (i₀ : J) : Cone F where
  pt := F.obj i₀
  π :=
    { app j := (F.cofilteredComparison i₀ j).hom
      naturality _ _ _ := by simp }

/-- The cone point of `cofilteredComparisonCone F i₀` is `F.obj i₀`. -/
@[simp]
theorem cofilteredComparisonCone_pt (i₀ : J) :
    (cofilteredComparisonCone F i₀).pt = F.obj i₀ :=
  (rfl)

/-- The `j`-th projection of `cofilteredComparisonCone F i₀` is
`(F.cofilteredComparison i₀ j).hom`. -/
@[simp]
theorem cofilteredComparisonCone_π_app (i₀ j : J) :
    (cofilteredComparisonCone F i₀).π.app j = (F.cofilteredComparison i₀ j).hom :=
  (rfl)

/-- In an arbitrary category `D` (without any completeness assumption), the comparison cone
`cofilteredComparisonCone F i₀` is a limit cone over `F`: every cone `s` over `F` factors uniquely
through `s.π.app i₀`. -/
noncomputable def isLimitCofilteredComparisonCone (i₀ : J) :
    IsLimit (cofilteredComparisonCone F i₀) where
  lift s := s.π.app i₀
  fac s j := by
    have : IsCofiltered J := { nonempty := ⟨i₀⟩ }
    let u : IsCofiltered.min i₀ j ⟶ i₀ := IsCofiltered.minToLeft i₀ j
    let v : IsCofiltered.min i₀ j ⟶ j := IsCofiltered.minToRight i₀ j
    change s.π.app i₀ ≫ (F.cofilteredComparison i₀ j).hom = s.π.app j
    rw [F.cofilteredComparison_hom_eq u v, ← s.w u, ← s.w v, Category.assoc,
      IsIso.hom_inv_id_assoc]
  uniq s m hm := by
    have h : m ≫ (F.cofilteredComparison i₀ i₀).hom = s.π.app i₀ := hm i₀
    rw [F.cofilteredComparison_refl, Iso.refl_hom] at h
    exact (Category.comp_id m).symm.trans h

/-- Dually, for `F : J ⥤ D` out of a (possibly empty) cofiltered category sending every morphism to
an isomorphism and any fixed object `i₀ : J`, the canonical comparison morphisms
`(F.cofilteredComparison j i₀).hom : F.obj j ⟶ F.obj i₀` assemble into a cocone under `F` with
vertex `F.obj i₀`. -/
@[expose, implicit_reducible]
noncomputable def cofilteredComparisonCocone (i₀ : J) : Cocone F where
  pt := F.obj i₀
  ι :=
    { app j := (F.cofilteredComparison j i₀).hom
      naturality _ _ _ := by simp }

/-- The cocone point of `cofilteredComparisonCocone F i₀` is `F.obj i₀`. -/
@[simp]
theorem cofilteredComparisonCocone_pt (i₀ : J) :
    (cofilteredComparisonCocone F i₀).pt = F.obj i₀ :=
  (rfl)

/-- The `j`-th coprojection of `cofilteredComparisonCocone F i₀` is
`(F.cofilteredComparison j i₀).hom`. -/
@[simp]
theorem cofilteredComparisonCocone_ι_app (i₀ j : J) :
    (cofilteredComparisonCocone F i₀).ι.app j = (F.cofilteredComparison j i₀).hom :=
  (rfl)

/-- In an arbitrary category `D` (without any cocompleteness assumption), the comparison cocone
`cofilteredComparisonCocone F i₀` is a colimit cocone under `F`: every cocone `s` under `F` factors
uniquely through `s.ι.app i₀`. -/
noncomputable def isColimitCofilteredComparisonCocone (i₀ : J) :
    IsColimit (cofilteredComparisonCocone F i₀) where
  desc s := s.ι.app i₀
  fac s j := by
    have : IsCofiltered J := { nonempty := ⟨i₀⟩ }
    let u : IsCofiltered.min j i₀ ⟶ j := IsCofiltered.minToLeft j i₀
    let v : IsCofiltered.min j i₀ ⟶ i₀ := IsCofiltered.minToRight j i₀
    change (F.cofilteredComparison j i₀).hom ≫ s.ι.app i₀ = s.ι.app j
    rw [F.cofilteredComparison_hom_eq u v, Category.assoc, s.w v, ← s.w u,
      IsIso.inv_hom_id_assoc]
  uniq s m hm := by
    have h : (F.cofilteredComparison i₀ i₀).hom ≫ m = s.ι.app i₀ := hm i₀
    rw [F.cofilteredComparison_refl, Iso.refl_hom] at h
    exact (Category.id_comp m).symm.trans h

end CofilteredOrEmpty

section Cofiltered

variable {J D : Type*} [Category* J] [Category* D] [IsCofiltered J]
variable (F : J ⥤ D) [∀ (i j : J) (u : i ⟶ j), IsIso (F.map u)]

/-- Every functor out of a nonempty cofiltered category that inverts all morphisms admits a limit in
any target category `D`. -/
theorem hasLimit_of_isCofiltered_isIso : HasLimit F :=
  let i₀ : J := Nonempty.some IsCofiltered.nonempty
  ⟨⟨cofilteredComparisonCone F i₀, isLimitCofilteredComparisonCone F i₀⟩⟩

/-- Scoped priority-100 limit instance for morphism-inverting functors on a nonempty cofiltered
category. -/
scoped instance (priority := 100) instHasLimitOfIsCofilteredIsIso : HasLimit F :=
  hasLimit_of_isCofiltered_isIso F

/-- Every functor out of a nonempty cofiltered category that inverts all morphisms admits a colimit
in any target category `D`. -/
theorem hasColimit_of_isCofiltered_isIso : HasColimit F :=
  let i₀ : J := Nonempty.some IsCofiltered.nonempty
  ⟨⟨cofilteredComparisonCocone F i₀, isColimitCofilteredComparisonCocone F i₀⟩⟩

/-- Scoped priority-100 colimit instance for morphism-inverting functors on a nonempty cofiltered
category. -/
scoped instance (priority := 100) instHasColimitOfIsCofilteredIsIso : HasColimit F :=
  hasColimit_of_isCofiltered_isIso F

/-- For a functor `F` on a nonempty cofiltered category sending every morphism to an isomorphism,
every limit projection `limit.π F j : limit F ⟶ F.obj j` is an isomorphism. -/
theorem isIso_limit_π_of_isCofiltered_isIso (j : J) :
    IsIso (limit.π F j) := by
  let e : limit F ≅ F.obj j :=
    (limit.isLimit F).conePointUniqueUpToIso (isLimitCofilteredComparisonCone F j)
  have he : e.hom = limit.π F j := by
    have h : e.hom ≫ (F.cofilteredComparison j j).hom = limit.π F j :=
      (limit.isLimit F).conePointUniqueUpToIso_hom_comp (isLimitCofilteredComparisonCone F j) j
    simpa using h
  rw [← he]
  exact e.isIso_hom

/-- Scoped priority-100 `IsIso` instance on limit projections of morphism-inverting functors out of
a nonempty cofiltered category. -/
scoped instance (priority := 100) instIsIsoLimitπOfIsCofilteredIsIso (j : J) :
    IsIso (limit.π F j) :=
  isIso_limit_π_of_isCofiltered_isIso F j

/-- The canonical comparison isomorphism `F.cofilteredComparison i j` intertwines the limit
projections `limit.π F i` and `limit.π F j`. -/
@[reassoc]
theorem limit_π_comp_cofilteredComparison_hom (i j : J) :
    limit.π F i ≫ (F.cofilteredComparison i j).hom = limit.π F j := by
  let u : IsCofiltered.min i j ⟶ i := IsCofiltered.minToLeft i j
  let v : IsCofiltered.min i j ⟶ j := IsCofiltered.minToRight i j
  rw [F.cofilteredComparison_hom_eq u v, ← limit.w F u, ← limit.w F v,
    Category.assoc, IsIso.hom_inv_id_assoc]

/-- For a functor `F` on a nonempty cofiltered category sending every morphism to an isomorphism,
every colimit coprojection `colimit.ι F j : F.obj j ⟶ colimit F` is an isomorphism. -/
theorem isIso_colimit_ι_of_isCofiltered_isIso (j : J) :
    IsIso (colimit.ι F j) := by
  let e : F.obj j ≅ colimit F :=
    (isColimitCofilteredComparisonCocone F j).coconePointUniqueUpToIso (colimit.isColimit F)
  have he : e.hom = colimit.ι F j := by
    have h : (F.cofilteredComparison j j).hom ≫ e.hom = colimit.ι F j :=
      (isColimitCofilteredComparisonCocone F j).comp_coconePointUniqueUpToIso_hom
        (colimit.isColimit F) j
    simpa using h
  rw [← he]
  exact e.isIso_hom

/-- Scoped priority-100 `IsIso` instance on colimit coprojections of morphism-inverting functors
out of a nonempty cofiltered category. -/
scoped instance (priority := 100) instIsIsoColimitιOfIsCofilteredIsIso (j : J) :
    IsIso (colimit.ι F j) :=
  isIso_colimit_ι_of_isCofiltered_isIso F j

/-- The canonical comparison isomorphism `F.cofilteredComparison i j` intertwines the colimit
coprojections `colimit.ι F j` and `colimit.ι F i`. -/
@[reassoc]
theorem cofilteredComparison_hom_comp_colimit_ι (i j : J) :
    (F.cofilteredComparison i j).hom ≫ colimit.ι F j = colimit.ι F i := by
  let u : IsCofiltered.min i j ⟶ i := IsCofiltered.minToLeft i j
  let v : IsCofiltered.min i j ⟶ j := IsCofiltered.minToRight i j
  rw [F.cofilteredComparison_hom_eq u v, Category.assoc, colimit.w F v, ← colimit.w F u,
    IsIso.inv_hom_id_assoc]

end Cofiltered

end PaperLib.CategoryTheory.Functor

/-! ### Initiality of Schematic Density and Compactification Limit Descent -/

namespace PaperLib.AlgebraicGeometry.Compactification

open TauCeti.Compactification

section DenseInitial

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The full subcategory inclusion `(denseCompactificationProperty f).ι` of schematically dense
compactifications into all compactifications is functor-initial, being left adjoint to dense
replacement (`denseReplacementAdjunction f`). -/
instance initial_denseInclusion : Functor.Initial (denseCompactificationProperty f).ι :=
  Functor.initial_of_adjunction (denseReplacementAdjunction f)

/-- Passing to opposite categories, the inclusion `(denseCompactificationProperty f).ι.op` of
opposite dense compactifications into opposite compactifications is functor-final. -/
instance final_denseInclusion_op : Functor.Final (denseCompactificationProperty f).ι.op :=
  Functor.final_op_of_initial (denseCompactificationProperty f).ι

section LimitsComparison

variable {f} {D : Type w} [Category.{v} D]

/-- A functor `F : TauCeti.Compactification f ⥤ D` admits a limit in `D` if and only if its
restriction to `TauCeti.DenseCompactification f` admits a limit in `D`. -/
theorem hasLimit_iff_comp_denseInclusion (F : TauCeti.Compactification f ⥤ D) :
    HasLimit F ↔ HasLimit ((denseCompactificationProperty f).ι ⋙ F) :=
  (Functor.Initial.hasLimit_comp_iff (denseCompactificationProperty f).ι).symm

/-- Canonical restriction isomorphism `limit F ≅ limit ((denseCompactificationProperty f).ι ⋙ F)`
between the limit over all compactifications and the limit over schematically dense
compactifications. -/
noncomputable def limitIsoCompDenseInclusion (F : TauCeti.Compactification f ⥤ D) [HasLimit F] :
    limit F ≅ limit ((denseCompactificationProperty f).ι ⋙ F) :=
  (Functor.Initial.limitIso (denseCompactificationProperty f).ι F).symm

/-- Definitional unfolding of `limitIsoCompDenseInclusion F`. -/
theorem limitIsoCompDenseInclusion_def (F : TauCeti.Compactification f ⥤ D) [HasLimit F] :
    limitIsoCompDenseInclusion F =
      (Functor.Initial.limitIso (denseCompactificationProperty f).ι F).symm :=
  (rfl)

/-- The forward morphism of `limitIsoCompDenseInclusion F` is the canonical restriction map
`limit.pre F (denseCompactificationProperty f).ι`. -/
@[simp]
theorem limitIsoCompDenseInclusion_hom (F : TauCeti.Compactification f ⥤ D) [HasLimit F] :
    (limitIsoCompDenseInclusion F).hom = limit.pre F (denseCompactificationProperty f).ι :=
  (rfl)

/-- The restriction isomorphism `limitIsoCompDenseInclusion F` commutes with the limit projections
at every schematically dense compactification `C`. -/
@[reassoc]
theorem limitIsoCompDenseInclusion_hom_π (F : TauCeti.Compactification f ⥤ D) [HasLimit F]
    (C : TauCeti.DenseCompactification f) :
    (limitIsoCompDenseInclusion F).hom ≫
      limit.π ((denseCompactificationProperty f).ι ⋙ F) C =
      limit.π F C.obj :=
  limit.pre_π F (denseCompactificationProperty f).ι C

/-- The inverse of `limitIsoCompDenseInclusion F` followed by projection at `C` factors through
projection at `denseReplacement C` and `F.map (denseReplacementMap C)`. -/
@[reassoc (attr := simp)]
theorem limitIsoCompDenseInclusion_inv_π (F : TauCeti.Compactification f ⥤ D) [HasLimit F]
    (C : TauCeti.Compactification f) :
    (limitIsoCompDenseInclusion F).inv ≫ limit.π F C =
      limit.π ((denseCompactificationProperty f).ι ⋙ F) (denseReplacement C) ≫
        F.map (denseReplacementMap C) := by
  rw [Iso.inv_comp_eq, ← limit.w F (denseReplacementMap C),
    ← limitIsoCompDenseInclusion_hom_π_assoc]

/-- Dually, a functor `G : (TauCeti.Compactification f)ᵒᵖ ⥤ D` admits a colimit in `D` if and only
if its restriction to `(TauCeti.DenseCompactification f)ᵒᵖ` admits a colimit in `D`. -/
theorem hasColimit_op_iff_comp_denseInclusion_op (G : (TauCeti.Compactification f)ᵒᵖ ⥤ D) :
    HasColimit G ↔ HasColimit ((denseCompactificationProperty f).ι.op ⋙ G) :=
  (Functor.Final.hasColimit_comp_iff (denseCompactificationProperty f).ι.op).symm

/-- Canonical colimit isomorphism
`colimit ((denseCompactificationProperty f).ι.op ⋙ G) ≅ colimit G` comparing colimits over
`(TauCeti.DenseCompactification f)ᵒᵖ` and `(TauCeti.Compactification f)ᵒᵖ`. -/
noncomputable def colimitOpIsoCompDenseInclusionOp (G : (TauCeti.Compactification f)ᵒᵖ ⥤ D)
    [HasColimit G] :
    colimit ((denseCompactificationProperty f).ι.op ⋙ G) ≅ colimit G :=
  Functor.Final.colimitIso (denseCompactificationProperty f).ι.op G

/-- Definitional unfolding of `colimitOpIsoCompDenseInclusionOp G`. -/
theorem colimitOpIsoCompDenseInclusionOp_def (G : (TauCeti.Compactification f)ᵒᵖ ⥤ D)
    [HasColimit G] :
    colimitOpIsoCompDenseInclusionOp G =
      Functor.Final.colimitIso (denseCompactificationProperty f).ι.op G :=
  (rfl)

/-- The forward morphism of `colimitOpIsoCompDenseInclusionOp G` is the canonical comparison map
`colimit.pre G (denseCompactificationProperty f).ι.op`. -/
@[simp]
theorem colimitOpIsoCompDenseInclusionOp_hom (G : (TauCeti.Compactification f)ᵒᵖ ⥤ D)
    [HasColimit G] :
    (colimitOpIsoCompDenseInclusionOp G).hom =
      colimit.pre G (denseCompactificationProperty f).ι.op :=
  (rfl)

/-- The colimit comparison isomorphism `colimitOpIsoCompDenseInclusionOp G` commutes with the
colimit coprojections at every opposite schematically dense compactification `C`. -/
@[reassoc]
theorem ι_colimitOpIsoCompDenseInclusionOp_hom (G : (TauCeti.Compactification f)ᵒᵖ ⥤ D)
    [HasColimit G] (C : (TauCeti.DenseCompactification f)ᵒᵖ) :
    colimit.ι ((denseCompactificationProperty f).ι.op ⋙ G) C ≫
      (colimitOpIsoCompDenseInclusionOp G).hom =
      colimit.ι G ((denseCompactificationProperty f).ι.op.obj C) := by
  simp [colimitOpIsoCompDenseInclusionOp]

/-- The colimit coprojection at `C` followed by `(colimitOpIsoCompDenseInclusionOp G).inv` factors
through `G.map (denseReplacementMap C.unop).op` and coprojection at
`op (denseReplacement C.unop)`. -/
@[reassoc (attr := simp)]
theorem ι_colimitOpIsoCompDenseInclusionOp_inv (G : (TauCeti.Compactification f)ᵒᵖ ⥤ D)
    [HasColimit G] (C : (TauCeti.Compactification f)ᵒᵖ) :
    colimit.ι G C ≫ (colimitOpIsoCompDenseInclusionOp G).inv =
      G.map (denseReplacementMap C.unop).op ≫
        colimit.ι ((denseCompactificationProperty f).ι.op ⋙ G)
          (op (denseReplacement C.unop)) := by
  rw [Iso.comp_inv_eq, Category.assoc, ι_colimitOpIsoCompDenseInclusionOp_hom]
  exact (colimit.w G (denseReplacementMap C.unop).op).symm

end LimitsComparison

end DenseInitial

section CofilteredDescent

open scoped PaperLib.CategoryTheory.Functor

variable {X S : Scheme.{u}} {f : X ⟶ S} {D : Type w} [Category.{v} D]

section Compactifiable

variable [Nonempty (TauCeti.Compactification f)]
variable (F : TauCeti.Compactification f ⥤ D)
  [∀ (C₁ C₂ : TauCeti.Compactification f) (φ : C₁ ⟶ C₂), IsIso (F.map φ)]

/-- A refinement-inverting functor on `TauCeti.Compactification f` for a compactifiable morphism `f`
admits a limit in any target category `D`. -/
theorem hasLimit_of_isIso : HasLimit F :=
  PaperLib.CategoryTheory.Functor.hasLimit_of_isCofiltered_isIso F

/-- Canonical evaluation isomorphism `limit F ≅ F.obj C` at any compactification `C` for a
refinement-inverting functor `F : TauCeti.Compactification f ⥤ D`. -/
noncomputable def limitEvalIso (C : TauCeti.Compactification f) : limit F ≅ F.obj C :=
  asIso (limit.π F C)

/-- The forward morphism of `limitEvalIso F C` is the limit projection `limit.π F C`. -/
@[simp]
theorem limitEvalIso_hom (C : TauCeti.Compactification f) :
    (limitEvalIso F C).hom = limit.π F C :=
  (rfl)

/-- Composing `(limitEvalIso F C).inv` with the limit projection at `C'` yields the canonical
cofiltered comparison morphism `(F.cofilteredComparison C C').hom`. -/
@[reassoc (attr := simp)]
theorem limitEvalIso_inv_π (C C' : TauCeti.Compactification f) :
    (limitEvalIso F C).inv ≫ limit.π F C' = (F.cofilteredComparison C C').hom := by
  rw [Iso.inv_comp_eq, limitEvalIso_hom,
    PaperLib.CategoryTheory.Functor.limit_π_comp_cofilteredComparison_hom F C C']

end Compactifiable

section Proper

variable [IsProper f]

/-- Every proper morphism `f` is compactifiable, witnessed by
`TauCeti.Compactification.identity f`. -/
instance nonempty_of_isProper : Nonempty (TauCeti.Compactification f) :=
  ⟨TauCeti.Compactification.identity f⟩

variable (F : TauCeti.Compactification f ⥤ D)
  [∀ (C₁ C₂ : TauCeti.Compactification f) (φ : C₁ ⟶ C₂), IsIso (F.map φ)]

/-- When `f` is proper, the limit of any refinement-inverting functor
`F : TauCeti.Compactification f ⥤ D` is canonically isomorphic to its value
`F.obj (TauCeti.Compactification.identity f)` at the identity compactification. -/
noncomputable def limitIsoObjIdentity : limit F ≅ F.obj (TauCeti.Compactification.identity f) :=
  limitEvalIso F (TauCeti.Compactification.identity f)

/-- The forward morphism of `limitIsoObjIdentity F` is
`limit.π F (TauCeti.Compactification.identity f)`. -/
@[simp]
theorem limitIsoObjIdentity_hom :
    (limitIsoObjIdentity F).hom = limit.π F (TauCeti.Compactification.identity f) :=
  (rfl)

/-- Composing `(limitIsoObjIdentity F).inv` with `limit.π F C` yields the canonical comparison
morphism `(F.cofilteredComparison (TauCeti.Compactification.identity f) C).hom`. -/
@[reassoc (attr := simp)]
theorem limitIsoObjIdentity_inv_π (C : TauCeti.Compactification f) :
    (limitIsoObjIdentity F).inv ≫ limit.π F C =
      (F.cofilteredComparison (TauCeti.Compactification.identity f) C).hom :=
  limitEvalIso_inv_π F (TauCeti.Compactification.identity f) C

end Proper

end CofilteredDescent

end PaperLib.AlgebraicGeometry.Compactification

/-! ### Cofiltered Descent, Integrality, Function Fields, and Global Sections on Dense Models -/

namespace PaperLib.AlgebraicGeometry.DenseCompactification

section CofilteredDescent

open scoped PaperLib.CategoryTheory.Functor

variable {X S : Scheme.{u}} {f : X ⟶ S} {D : Type w} [Category.{v} D]

section Compactifiable

variable [Nonempty (TauCeti.Compactification f)]
variable (G : TauCeti.DenseCompactification f ⥤ D)
  [∀ (C₁ C₂ : TauCeti.DenseCompactification f) (φ : C₁ ⟶ C₂), IsIso (G.map φ)]

/-- A refinement-inverting functor on `TauCeti.DenseCompactification f` for a compactifiable
morphism `f` admits a limit in any target category `D`. -/
theorem hasLimit_of_isIso : HasLimit G :=
  PaperLib.CategoryTheory.Functor.hasLimit_of_isCofiltered_isIso G

/-- Canonical evaluation isomorphism `limit G ≅ G.obj C` at any schematically dense
compactification `C` for a refinement-inverting functor `G : TauCeti.DenseCompactification f ⥤ D`.
-/
noncomputable def limitEvalIso (C : TauCeti.DenseCompactification f) : limit G ≅ G.obj C :=
  asIso (limit.π G C)

/-- The forward morphism of `limitEvalIso G C` is the limit projection `limit.π G C`. -/
@[simp]
theorem limitEvalIso_hom (C : TauCeti.DenseCompactification f) :
    (limitEvalIso G C).hom = limit.π G C :=
  (rfl)

/-- Composing `(limitEvalIso G C).inv` with the limit projection at `C'` yields the canonical
cofiltered comparison morphism `(G.cofilteredComparison C C').hom`. -/
@[reassoc (attr := simp)]
theorem limitEvalIso_inv_π (C C' : TauCeti.DenseCompactification f) :
    (limitEvalIso G C).inv ≫ limit.π G C' = (G.cofilteredComparison C C').hom := by
  rw [Iso.inv_comp_eq, limitEvalIso_hom,
    PaperLib.CategoryTheory.Functor.limit_π_comp_cofilteredComparison_hom G C C']

end Compactifiable

section Proper

variable [IsProper f]

/-- Every proper morphism `f` admits a schematically dense compactification, witnessed by
`TauCeti.DenseCompactification.identity (f := f)`. -/
instance nonempty_of_isProper : Nonempty (TauCeti.DenseCompactification f) :=
  ⟨TauCeti.DenseCompactification.identity (f := f)⟩

variable (G : TauCeti.DenseCompactification f ⥤ D)
  [∀ (C₁ C₂ : TauCeti.DenseCompactification f) (φ : C₁ ⟶ C₂), IsIso (G.map φ)]

/-- When `f` is proper, the limit of any refinement-inverting functor
`G : TauCeti.DenseCompactification f ⥤ D` is canonically isomorphic to its value
`G.obj (TauCeti.DenseCompactification.identity (f := f))` at the dense identity compactification. -/
noncomputable def limitIsoObjIdentity :
    limit G ≅ G.obj (TauCeti.DenseCompactification.identity (f := f)) :=
  limitEvalIso G (TauCeti.DenseCompactification.identity (f := f))

/-- The forward morphism of `limitIsoObjIdentity G` is
`limit.π G (TauCeti.DenseCompactification.identity (f := f))`. -/
@[simp]
theorem limitIsoObjIdentity_hom :
    (limitIsoObjIdentity G).hom = limit.π G (TauCeti.DenseCompactification.identity (f := f)) :=
  (rfl)

/-- Composing `(limitIsoObjIdentity G).inv` with `limit.π G C` yields the canonical comparison
morphism `(G.cofilteredComparison (TauCeti.DenseCompactification.identity (f := f)) C).hom`. -/
@[reassoc (attr := simp)]
theorem limitIsoObjIdentity_inv_π (C : TauCeti.DenseCompactification f) :
    (limitIsoObjIdentity G).inv ≫ limit.π G C =
      (G.cofilteredComparison (TauCeti.DenseCompactification.identity (f := f)) C).hom :=
  limitEvalIso_inv_π G (TauCeti.DenseCompactification.identity (f := f)) C

end Proper

end CofilteredDescent

section Integral

variable {X S : Scheme.{u}} {f : X ⟶ S} [IsIntegral X]

/-- If `X` is an integral scheme, the ambient scheme `C.obj.Xbar` of any schematically dense
compactification `C : TauCeti.DenseCompactification f` is irreducible, as the closure of the
nonempty irreducible dense open image of `X`. -/
instance irreducibleSpace_Xbar (C : TauCeti.DenseCompactification f) :
    IrreducibleSpace C.obj.Xbar where
  toPreirreducibleSpace := ⟨by
    have hd : DenseRange C.obj.j := IsDominant.denseRange (f := C.obj.j)
    rw [← hd.closure_range, ← Set.image_univ]
    exact
      (PreirreducibleSpace.isPreirreducible_univ.image _ C.obj.j.continuous.continuousOn).closure⟩
  toNonempty := Nonempty.map C.obj.j inferInstance

/-- If `X` is an integral scheme, the ambient scheme `C.obj.Xbar` of any schematically dense
compactification `C : TauCeti.DenseCompactification f` is reduced, by schematic dominance of
`C.obj.j`. -/
instance isReduced_Xbar (C : TauCeti.DenseCompactification f) : IsReduced C.obj.Xbar :=
  IsSchemeTheoreticallyDominant.isReduced C.obj.j

/-- If `X` is an integral scheme, the ambient scheme `C.obj.Xbar` of any schematically dense
compactification `C : TauCeti.DenseCompactification f` is integral. -/
instance isIntegral_Xbar (C : TauCeti.DenseCompactification f) : IsIntegral C.obj.Xbar :=
  isIntegral_of_irreducibleSpace_of_isReduced C.obj.Xbar

/-- On an integral scheme `X`, the open immersion `C.obj.j` of a schematically dense
compactification sends the generic point of `X` to the generic point of `C.obj.Xbar`. -/
@[simp]
theorem j_genericPoint (C : TauCeti.DenseCompactification f) :
    C.obj.j (genericPoint X) = genericPoint C.obj.Xbar :=
  genericPoint_eq_of_isOpenImmersion C.obj.j

/-- Canonical function-field isomorphism `C.obj.Xbar.functionField ≅ X.functionField` in
`CommRingCat` induced by stalk pullback along the open immersion `C.obj.j` at `genericPoint X`. -/
noncomputable def functionFieldIso (C : TauCeti.DenseCompactification f) :
    C.obj.Xbar.functionField ≅ X.functionField :=
  C.obj.Xbar.presheaf.stalkCongr (.of_eq (j_genericPoint C).symm) ≪≫
    asIso (C.obj.j.stalkMap (genericPoint X))

/-- Definitional unfolding of `functionFieldIso C`. -/
theorem functionFieldIso_def (C : TauCeti.DenseCompactification f) :
    functionFieldIso C =
      C.obj.Xbar.presheaf.stalkCongr (.of_eq (j_genericPoint C).symm) ≪≫
        asIso (C.obj.j.stalkMap (genericPoint X)) :=
  (rfl)

/-- The forward morphism of `functionFieldIso C` is the stalk congruence followed by
`C.obj.j.stalkMap (genericPoint X)`. -/
@[simp]
theorem functionFieldIso_hom (C : TauCeti.DenseCompactification f) :
    (functionFieldIso C).hom =
      (C.obj.Xbar.presheaf.stalkCongr (.of_eq (j_genericPoint C).symm)).hom ≫
        C.obj.j.stalkMap (genericPoint X) :=
  (rfl)

/-- The inverse morphism of `functionFieldIso C` is the inverse stalk map followed by the inverse
stalk congruence. -/
@[simp]
theorem functionFieldIso_inv (C : TauCeti.DenseCompactification f) :
    (functionFieldIso C).inv =
      inv (C.obj.j.stalkMap (genericPoint X)) ≫
        (C.obj.Xbar.presheaf.stalkCongr (.of_eq (j_genericPoint C).symm)).inv :=
  (rfl)

/-- Every refinement morphism `φ : C ⟶ D` between schematically dense compactifications of an
integral scheme `X` maps the generic point of `C.obj.Xbar` to the generic point of `D.obj.Xbar`. -/
@[simp]
theorem hom_genericPoint {C D : TauCeti.DenseCompactification f} (φ : C ⟶ D) :
    φ.hom.hom.h (genericPoint C.obj.Xbar) = genericPoint D.obj.Xbar := by
  rw [← j_genericPoint C, ← j_genericPoint D, ← Scheme.Hom.comp_apply, φ.hom.hom.ι_h]

/-- The ring homomorphism `D.obj.Xbar.functionField ⟶ C.obj.Xbar.functionField` induced by stalk
pullback along a refinement morphism `φ : C ⟶ D` in `TauCeti.DenseCompactification f` at the generic
point of `C.obj.Xbar`. -/
noncomputable def functionFieldMap {C D : TauCeti.DenseCompactification f} (φ : C ⟶ D) :
    D.obj.Xbar.functionField ⟶ C.obj.Xbar.functionField :=
  (D.obj.Xbar.presheaf.stalkCongr (.of_eq (hom_genericPoint φ).symm)).hom ≫
    φ.hom.hom.h.stalkMap (genericPoint C.obj.Xbar)

/-- Definitional unfolding of `functionFieldMap φ`. -/
theorem functionFieldMap_def {C D : TauCeti.DenseCompactification f} (φ : C ⟶ D) :
    functionFieldMap φ =
      (D.obj.Xbar.presheaf.stalkCongr (.of_eq (hom_genericPoint φ).symm)).hom ≫
        φ.hom.hom.h.stalkMap (genericPoint C.obj.Xbar) :=
  (rfl)

private theorem stalkCongr_hom_self {Y : Scheme.{u}} {y : Y} (e : Inseparable y y) :
    (Y.presheaf.stalkCongr e).hom = 𝟙 (Y.presheaf.stalk y) := by
  rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl]

private theorem stalkCongr_stalkMap_comp_congr {W Y Z : Scheme.{u}}
    (g : W ⟶ Y) (h : Y ⟶ Z) (k : W ⟶ Z) (hgh : g ≫ h = k)
    {w : W} {y : Y} {z : Z} (hy : g w = y) (hz : h y = z) (hk : k w = z) :
    ((Z.presheaf.stalkCongr (.of_eq hz.symm)).hom ≫ h.stalkMap y) ≫
      ((Y.presheaf.stalkCongr (.of_eq hy.symm)).hom ≫ g.stalkMap w) =
      (Z.presheaf.stalkCongr (.of_eq hk.symm)).hom ≫ k.stalkMap w := by
  subst hy
  subst hz
  rw [stalkCongr_hom_self, stalkCongr_hom_self, Category.id_comp, Category.id_comp]
  have hcomp : h.stalkMap (g w) ≫ g.stalkMap w = (g ≫ h).stalkMap w :=
    (Scheme.Hom.stalkMap_comp g h w).symm
  have hcongr : (g ≫ h).stalkMap w =
      (Z.presheaf.stalkCongr (.of_eq (hgh ▸ rfl))).hom ≫ k.stalkMap w :=
    Scheme.Hom.stalkMap_congr_hom (g ≫ h) k hgh w
  exact hcomp.trans hcongr

/-- Stalk pullback along any refinement morphism `φ : C ⟶ D` commutes with the canonical
function-field identifications `functionFieldIso C` and `functionFieldIso D` to `X.functionField`.
-/
@[reassoc]
theorem functionFieldMap_comp_functionFieldIso_hom {C D : TauCeti.DenseCompactification f}
    (φ : C ⟶ D) :
    functionFieldMap φ ≫ (functionFieldIso C).hom = (functionFieldIso D).hom :=
  stalkCongr_stalkMap_comp_congr C.obj.j φ.hom.hom.h D.obj.j φ.hom.hom.ι_h
    (j_genericPoint C) (hom_genericPoint φ) (j_genericPoint D)

/-- Every refinement morphism `φ : C ⟶ D` of schematically dense compactifications of an integral
scheme induces an isomorphism on function fields. -/
instance isIso_functionFieldMap {C D : TauCeti.DenseCompactification f} (φ : C ⟶ D) :
    IsIso (functionFieldMap φ) :=
  IsIso.of_isIso_fac_right (functionFieldMap_comp_functionFieldIso_hom φ)

/-- The identity refinement induces the identity homomorphism on function fields. -/
@[simp]
theorem functionFieldMap_id (C : TauCeti.DenseCompactification f) :
    functionFieldMap (𝟙 C) = 𝟙 C.obj.Xbar.functionField := by
  rw [← cancel_mono (functionFieldIso C).hom, functionFieldMap_comp_functionFieldIso_hom,
    Category.id_comp]

/-- `functionFieldMap` is contravariantly functorial under composition of refinements. -/
@[simp, reassoc]
theorem functionFieldMap_comp {C D E : TauCeti.DenseCompactification f} (φ : C ⟶ D) (ψ : D ⟶ E) :
    functionFieldMap (φ ≫ ψ) = functionFieldMap ψ ≫ functionFieldMap φ := by
  rw [← cancel_mono (functionFieldIso C).hom, Category.assoc,
    functionFieldMap_comp_functionFieldIso_hom, functionFieldMap_comp_functionFieldIso_hom,
    functionFieldMap_comp_functionFieldIso_hom]

variable (f) in
/-- Contravariant functor `TauCeti.DenseCompactification f ⥤ CommRingCatᵒᵖ` assigning to each
schematically dense compactification of an integral scheme `X` its function field, and to each
refinement morphism its opposite stalk-pullback homomorphism at the generic point. -/
@[expose, implicit_reducible]
noncomputable def functionFieldFunctor :
    TauCeti.DenseCompactification f ⥤ CommRingCat.{u}ᵒᵖ where
  obj C := op C.obj.Xbar.functionField
  map φ := (functionFieldMap φ).op
  map_id _ := by simp
  map_comp _ _ := by simp

/-- On objects, `functionFieldFunctor f` sends `C` to `op C.obj.Xbar.functionField`. -/
@[simp]
theorem functionFieldFunctor_obj (C : TauCeti.DenseCompactification f) :
    (functionFieldFunctor f).obj C = op C.obj.Xbar.functionField :=
  (rfl)

/-- On morphisms, `functionFieldFunctor f` sends `φ` to `(functionFieldMap φ).op`. -/
@[simp]
theorem functionFieldFunctor_map {C D : TauCeti.DenseCompactification f} (φ : C ⟶ D) :
    (functionFieldFunctor f).map φ = (functionFieldMap φ).op :=
  (rfl)

/-- `functionFieldFunctor f` sends every refinement morphism in `TauCeti.DenseCompactification f` to
an isomorphism in `CommRingCatᵒᵖ`. -/
instance isIso_functionFieldFunctor_map {C D : TauCeti.DenseCompactification f} (φ : C ⟶ D) :
    IsIso ((functionFieldFunctor f).map φ) :=
  inferInstanceAs (IsIso (functionFieldMap φ).op)

end Integral

/-! ### Global Regular Functions on Dense Compactifications Over a Field -/

section GlobalSectionsFunctor

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Contravariant global-sections functor `TauCeti.DenseCompactification f ⥤ CommRingCatᵒᵖ` sending
each schematically dense compactification `C` to `op Γ(C.obj.Xbar, ⊤)` and each refinement morphism
to the opposite of pullback on global sections. -/
@[expose, implicit_reducible]
noncomputable def globalSectionsOpFunctor :
    TauCeti.DenseCompactification f ⥤ CommRingCat.{u}ᵒᵖ where
  obj C := op Γ(C.obj.Xbar, ⊤)
  map φ := φ.hom.hom.h.appTop.op
  map_id _ := Quiver.Hom.unop_inj Scheme.Hom.id_appTop
  map_comp φ ψ := Quiver.Hom.unop_inj (Scheme.Hom.comp_appTop φ.hom.hom.h ψ.hom.hom.h)

variable {f}

/-- On objects, `globalSectionsOpFunctor f` sends `C` to `op Γ(C.obj.Xbar, ⊤)`. -/
@[simp]
theorem globalSectionsOpFunctor_obj (C : TauCeti.DenseCompactification f) :
    (globalSectionsOpFunctor f).obj C = op Γ(C.obj.Xbar, ⊤) :=
  (rfl)

/-- On morphisms, `globalSectionsOpFunctor f` sends `φ` to `φ.hom.hom.h.appTop.op`. -/
@[simp]
theorem globalSectionsOpFunctor_map {C D : TauCeti.DenseCompactification f} (φ : C ⟶ D) :
    (globalSectionsOpFunctor f).map φ = φ.hom.hom.h.appTop.op :=
  (rfl)

end GlobalSectionsFunctor

section GlobalSections

variable {K : Type u} [Field K] {X : Scheme.{u}} {f : X ⟶ Spec (.of K)} [IsIntegral X]

/-- For any schematically dense compactification `C` of a morphism `f : X ⟶ Spec (.of K)` from an
integral scheme `X` to the spectrum of a field `K`, the global regular functions `Γ(C.obj.Xbar, ⊤)`
form a field. -/
theorem isField_top_Xbar (C : TauCeti.DenseCompactification f) : IsField Γ(C.obj.Xbar, ⊤) :=
  isField_of_universallyClosed K C.obj.p

/-- For any schematically dense compactification `C` of `f : X ⟶ Spec (.of K)` with `X` integral,
the global-sections pullback `C.obj.p.appTop` makes `Γ(C.obj.Xbar, ⊤)` a module-finite algebra over
`Γ(Spec (.of K), ⊤)`. -/
theorem finite_appTop_p (C : TauCeti.DenseCompactification f) : C.obj.p.appTop.hom.Finite :=
  finite_appTop_of_universallyClosed K C.obj.p

section RationalPoint

variable {s : Spec (.of K) ⟶ X}

/-- If `X` is integral and admits a `K`-rational point `s : Spec (.of K) ⟶ X` (`s ≫ f = 𝟙 _`), then
for every schematically dense compactification `C : TauCeti.DenseCompactification f`, the
global-sections homomorphism `C.obj.p.appTop : Γ(Spec (.of K), ⊤) ⟶ Γ(C.obj.Xbar, ⊤)` is an
isomorphism. -/
theorem isIso_p_appTop_of_section (hs : s ≫ f = 𝟙 (Spec (.of K)))
    (C : TauCeti.DenseCompactification f) : IsIso C.obj.p.appTop := by
  let : Field Γ(C.obj.Xbar, ⊤) := (isField_top_Xbar C).toField
  have hsec : (s ≫ C.obj.j) ≫ C.obj.p = 𝟙 (Spec (.of K)) := by
    rw [Category.assoc, C.obj.obj.ι_π, hs]
  have happ : C.obj.p.appTop ≫ (s ≫ C.obj.j).appTop = 𝟙 Γ(Spec (.of K), ⊤) := by
    rw [← Scheme.Hom.comp_appTop, hsec, Scheme.Hom.id_appTop]
  have : Nontrivial Γ(Spec (.of K), ⊤) :=
    (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  have hinj : Function.Injective (s ≫ C.obj.j).appTop :=
    RingHom.injective (s ≫ C.obj.j).appTop.hom
  have hsurj : Function.Surjective C.obj.p.appTop := fun y ↦
    ⟨(s ≫ C.obj.j).appTop y, hinj (by
      have hy := ConcreteCategory.congr_hom happ ((s ≫ C.obj.j).appTop y)
      simpa using hy)⟩
  have hinj_p : Function.Injective C.obj.p.appTop :=
    Function.HasLeftInverse.injective ⟨(s ≫ C.obj.j).appTop, fun x ↦
      ConcreteCategory.congr_hom happ x⟩
  exact (ConcreteCategory.isIso_iff_bijective C.obj.p.appTop).mpr ⟨hinj_p, hsurj⟩

/-- Canonical ring isomorphism `Γ(C.obj.Xbar, ⊤) ≃+* K` for a schematically dense compactification
`C` of an integral scheme `X` over `Spec (.of K)` admitting a `K`-rational point `s`. -/
noncomputable def globalSectionsRingEquivOfSection (hs : s ≫ f = 𝟙 (Spec (.of K)))
    (C : TauCeti.DenseCompactification f) : Γ(C.obj.Xbar, ⊤) ≃+* K :=
  have := isIso_p_appTop_of_section hs C
  ((asIso C.obj.p.appTop).symm ≪≫ Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv

/-- Evaluating `globalSectionsRingEquivOfSection hs C` pulls back a global regular function along
`s ≫ C.obj.j` and identifies `Γ(Spec (.of K), ⊤)` with `K`. -/
@[simp]
theorem globalSectionsRingEquivOfSection_apply (hs : s ≫ f = 𝟙 (Spec (.of K)))
    (C : TauCeti.DenseCompactification f) (a : Γ(C.obj.Xbar, ⊤)) :
    globalSectionsRingEquivOfSection hs C a =
      (Scheme.ΓSpecIso (.of K)).hom ((s ≫ C.obj.j).appTop a) := by
  have := isIso_p_appTop_of_section hs C
  have hsec : (s ≫ C.obj.j) ≫ C.obj.p = 𝟙 (Spec (.of K)) := by
    rw [Category.assoc, C.obj.obj.ι_π, hs]
  have happ : C.obj.p.appTop ≫ (s ≫ C.obj.j).appTop = 𝟙 Γ(Spec (.of K), ⊤) := by
    rw [← Scheme.Hom.comp_appTop, hsec, Scheme.Hom.id_appTop]
  have hinv : inv C.obj.p.appTop = (s ≫ C.obj.j).appTop :=
    IsIso.inv_eq_of_hom_inv_id happ
  change (Scheme.ΓSpecIso (.of K)).hom (inv C.obj.p.appTop a) = _
  rw [hinv]

/-- The inverse of `globalSectionsRingEquivOfSection hs C` sends `c : K` to the constant global
section pulled back along `C.obj.p`. -/
@[simp]
theorem globalSectionsRingEquivOfSection_symm_apply (hs : s ≫ f = 𝟙 (Spec (.of K)))
    (C : TauCeti.DenseCompactification f) (c : K) :
    (globalSectionsRingEquivOfSection hs C).symm c =
      C.obj.p.appTop ((Scheme.ΓSpecIso (.of K)).inv c) := by
  have := isIso_p_appTop_of_section hs C
  rfl

/-- In the presence of a `K`-rational point `s` of `X`, `globalSectionsRingEquivOfSection` is
compatible with pullback on global sections along any refinement `φ : C ⟶ D`. -/
theorem globalSectionsRingEquivOfSection_appTop_hom (hs : s ≫ f = 𝟙 (Spec (.of K)))
    {C D : TauCeti.DenseCompactification f} (φ : C ⟶ D) (a : Γ(D.obj.Xbar, ⊤)) :
    globalSectionsRingEquivOfSection hs C (φ.hom.hom.h.appTop a) =
      globalSectionsRingEquivOfSection hs D a := by
  have hcomp : φ.hom.hom.h.appTop ≫ (s ≫ C.obj.j).appTop = (s ≫ D.obj.j).appTop := by
    rw [← Scheme.Hom.comp_appTop, Category.assoc, φ.hom.hom.ι_h]
  rw [globalSectionsRingEquivOfSection_apply, globalSectionsRingEquivOfSection_apply]
  exact congrArg (Scheme.ΓSpecIso (.of K)).hom (ConcreteCategory.congr_hom hcomp a)

/-- In the presence of a `K`-rational point `s` of `X`, every refinement morphism `φ : C ⟶ D` in
`TauCeti.DenseCompactification f` induces an isomorphism `φ.hom.hom.h.appTop` on global sections.
-/
theorem isIso_hom_appTop_of_section (hs : s ≫ f = 𝟙 (Spec (.of K)))
    {C D : TauCeti.DenseCompactification f} (φ : C ⟶ D) : IsIso φ.hom.hom.h.appTop := by
  have := isIso_p_appTop_of_section hs C
  have := isIso_p_appTop_of_section hs D
  have hfac : D.obj.p.appTop ≫ φ.hom.hom.h.appTop = C.obj.p.appTop := by
    rw [← Scheme.Hom.comp_appTop, φ.hom.hom.h_π]
  exact IsIso.of_isIso_fac_left hfac

end RationalPoint

section AlgClosed

variable [IsAlgClosed K]

/-- Over an algebraically closed field `K`, for every schematically dense compactification `C` of an
integral scheme `X` over `Spec (.of K)`, the global-sections homomorphism
`C.obj.p.appTop : Γ(Spec (.of K), ⊤) ⟶ Γ(C.obj.Xbar, ⊤)` is an isomorphism. -/
instance isIso_p_appTop_of_isAlgClosed (C : TauCeti.DenseCompactification f) :
    IsIso C.obj.p.appTop := by
  let : Field Γ(C.obj.Xbar, ⊤) := (isField_top_Xbar C).toField
  let F := (Scheme.ΓSpecIso (.of K)).inv ≫ C.obj.p.appTop
  let : Algebra K Γ(C.obj.Xbar, ⊤) := F.hom.toAlgebra
  have : Algebra.IsIntegral K Γ(C.obj.Xbar, ⊤) := by
    refine ⟨?_⟩
    change F.hom.IsIntegral
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed C.obj.p
  have hbijF : Function.Bijective F.hom :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := Γ(C.obj.Xbar, ⊤))
  have : IsIso F := (ConcreteCategory.isIso_iff_bijective F).mpr hbijF
  have hF : C.obj.p.appTop = (Scheme.ΓSpecIso (.of K)).hom ≫ F := by simp [F]
  rw [hF]
  infer_instance

/-- Canonical ring isomorphism `Γ(C.obj.Xbar, ⊤) ≃+* K` for a schematically dense compactification
`C` of an integral scheme `X` over `Spec (.of K)` when `K` is algebraically closed. -/
noncomputable def globalSectionsRingEquivOfIsAlgClosed (C : TauCeti.DenseCompactification f) :
    Γ(C.obj.Xbar, ⊤) ≃+* K :=
  ((asIso C.obj.p.appTop).symm ≪≫ Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv

/-- Evaluating `globalSectionsRingEquivOfIsAlgClosed C` applies `inv C.obj.p.appTop` followed by
`(Scheme.ΓSpecIso (.of K)).hom`. -/
@[simp]
theorem globalSectionsRingEquivOfIsAlgClosed_apply (C : TauCeti.DenseCompactification f)
    (a : Γ(C.obj.Xbar, ⊤)) :
    globalSectionsRingEquivOfIsAlgClosed C a =
      (Scheme.ΓSpecIso (.of K)).hom (inv C.obj.p.appTop a) :=
  (rfl)

/-- The inverse of `globalSectionsRingEquivOfIsAlgClosed C` sends `c : K` to the constant global
section pulled back along `C.obj.p`. -/
@[simp]
theorem globalSectionsRingEquivOfIsAlgClosed_symm_apply (C : TauCeti.DenseCompactification f)
    (c : K) :
    (globalSectionsRingEquivOfIsAlgClosed C).symm c =
      C.obj.p.appTop ((Scheme.ΓSpecIso (.of K)).inv c) :=
  (rfl)

/-- Over an algebraically closed field `K`, `globalSectionsRingEquivOfIsAlgClosed` is compatible
with pullback on global sections along any refinement `φ : C ⟶ D`. -/
theorem globalSectionsRingEquivOfIsAlgClosed_appTop_hom
    {C D : TauCeti.DenseCompactification f} (φ : C ⟶ D) (a : Γ(D.obj.Xbar, ⊤)) :
    globalSectionsRingEquivOfIsAlgClosed C (φ.hom.hom.h.appTop a) =
      globalSectionsRingEquivOfIsAlgClosed D a := by
  apply (globalSectionsRingEquivOfIsAlgClosed C).symm.injective
  rw [RingEquiv.symm_apply_apply, globalSectionsRingEquivOfIsAlgClosed_apply,
    globalSectionsRingEquivOfIsAlgClosed_symm_apply, Iso.hom_inv_id_apply]
  have hcomm : inv D.obj.p.appTop ≫ C.obj.p.appTop = φ.hom.hom.h.appTop := by
    rw [IsIso.inv_comp_eq, ← Scheme.Hom.comp_appTop, φ.hom.hom.h_π]
  exact (ConcreteCategory.congr_hom hcomm a).symm.trans (CommRingCat.comp_apply _ _ a)

/-- Over an algebraically closed field `K`, every refinement morphism `φ : C ⟶ D` in
`TauCeti.DenseCompactification f` for an integral scheme `X` over `Spec (.of K)` induces an
isomorphism `φ.hom.hom.h.appTop` on global regular functions. -/
instance isIso_hom_appTop_of_isAlgClosed {C D : TauCeti.DenseCompactification f} (φ : C ⟶ D) :
    IsIso φ.hom.hom.h.appTop := by
  have hfac : D.obj.p.appTop ≫ φ.hom.hom.h.appTop = C.obj.p.appTop := by
    rw [← Scheme.Hom.comp_appTop, φ.hom.hom.h_π]
  exact IsIso.of_isIso_fac_left hfac

/-- Over an algebraically closed field `K`, `globalSectionsOpFunctor f` sends every refinement
morphism in `TauCeti.DenseCompactification f` (with `X` integral) to an isomorphism in
`CommRingCatᵒᵖ`. -/
instance isIso_globalSectionsOpFunctor_map {C D : TauCeti.DenseCompactification f} (φ : C ⟶ D) :
    IsIso ((globalSectionsOpFunctor f).map φ) :=
  inferInstanceAs (IsIso φ.hom.hom.h.appTop.op)

end AlgClosed

end GlobalSections

/-! ### Contrast Witness: Projective Compactification `ℙ¹_K` vs Affine Line `𝔸¹_K` -/

section ContrastWitness

open Polynomial

variable (K : Type u) [Field K]

/-- Over any field `K`, the global regular functions on the ambient scheme `ℙ¹_K` of the dense
projective compactification of the affine line `𝔸¹_K = Spec K[X]` form a field. -/
theorem isField_top_projectiveLine_denseCompactification :
    IsField Γ((TauCeti.AlgebraicGeometry.projectiveLine.denseCompactification K).obj.Xbar, ⊤) := by
  have : IsIntegral (Spec (.of K[X])) := inferInstance
  exact isField_top_Xbar (TauCeti.AlgebraicGeometry.projectiveLine.denseCompactification K)

/-- Over any field `K`, the global regular functions on the ambient scheme `ℙ¹_K` of
`projectiveLine.denseCompactification K` are canonically isomorphic to `K`, witnessed by the origin
rational point `Spec K ⟶ Spec K[X]` (`X ↦ 0`). -/
noncomputable def globalSectionsProjectiveLineRingEquiv :
    Γ((TauCeti.AlgebraicGeometry.projectiveLine.denseCompactification K).obj.Xbar, ⊤) ≃+* K :=
  have : IsIntegral (Spec (.of K[X])) := inferInstance
  let s : Spec (.of K) ⟶ Spec (.of K[X]) := Spec.map (CommRingCat.ofHom (evalRingHom (0 : K)))
  have hs : s ≫ Spec.map (CommRingCat.ofHom (algebraMap K K[X])) = 𝟙 (Spec (.of K)) := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext c
    simp
  globalSectionsRingEquivOfSection hs
    (TauCeti.AlgebraicGeometry.projectiveLine.denseCompactification K)

/-- Evaluating `globalSectionsProjectiveLineRingEquiv K` pulls back a global regular function on
`ℙ¹_K` to the origin `Spec K ⟶ 𝔸¹_K ↪ ℙ¹_K` and identifies `Γ(Spec (.of K), ⊤)` with `K`. -/
@[simp]
theorem globalSectionsProjectiveLineRingEquiv_apply
    (a : Γ((TauCeti.AlgebraicGeometry.projectiveLine.denseCompactification K).obj.Xbar, ⊤)) :
    globalSectionsProjectiveLineRingEquiv K a =
      (Scheme.ΓSpecIso (.of K)).hom
        ((Spec.map (CommRingCat.ofHom (evalRingHom (0 : K))) ≫
          (TauCeti.AlgebraicGeometry.projectiveLine.denseCompactification K).obj.j).appTop a) := by
  dsimp only [globalSectionsProjectiveLineRingEquiv]
  exact globalSectionsRingEquivOfSection_apply _ _ a

/-- The inverse of `globalSectionsProjectiveLineRingEquiv K` sends `c : K` to the constant global
section on `ℙ¹_K` pulled back from `Spec (.of K)`. -/
@[simp]
theorem globalSectionsProjectiveLineRingEquiv_symm_apply (c : K) :
    (globalSectionsProjectiveLineRingEquiv K).symm c =
      (TauCeti.AlgebraicGeometry.projectiveLine.denseCompactification K).obj.p.appTop
        ((Scheme.ΓSpecIso (.of K)).inv c) :=
  (rfl)

/-- By contrast with its projective compactification `ℙ¹_K`, the ring of global regular functions
`Γ(Spec K[X], ⊤) ≅ K[X]` on the non-proper affine line `𝔸¹_K` over any field `K` is not a field. -/
theorem not_isField_top_affineLine : ¬ IsField Γ(Spec (.of K[X]), ⊤) := by
  intro h
  have hpoly : IsField K[X] :=
    (Scheme.ΓSpecIso (.of K[X])).symm.commRingCatIsoToRingEquiv.toMulEquiv.isField h
  exact Polynomial.not_isField K hpoly

end ContrastWitness

end PaperLib.AlgebraicGeometry.DenseCompactification
