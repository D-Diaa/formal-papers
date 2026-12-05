module

public import PaperLib.Condensed.CondensedAb.Exactness.GeneratorsInternalHom
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Condensed.Light.Explicit
public import Mathlib.Topology.Algebra.PontryaginDual

import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Module.ULift
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveColimits
import Mathlib.Condensed.TopComparison
import Mathlib.Topology.Algebra.Group.CompactOpen
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.Topology.Category.TopCat.Yoneda
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Grothendieck AB6, Compact Projective Generators, Internal Hom, and Condensed Pontryagin Duals

Foundations for condensed and light condensed abelian groups and modules under standard Lean axioms:
1. Grothendieck AB4/AB5/AB4*/AB6 and compact projective generators (`R[S]`, `S : Stonean`),
2. Closed symmetric monoidal tensor–internal-Hom adjunction and profinite probe evaluation,
3. Condensed descriptions of `PontryaginDual`: currying to `condContinuousHomToCircle` for locally
   compact abelian groups, light condensed `ihom` into `Circle` for discrete abelian groups, and
   discreteness of the condensed dual for compact abelian groups.
-/

public section

universe u v w w'

open CategoryTheory Category Limits Opposite MonoidalCategory MonoidalClosed
open scoped ZeroObject

namespace PaperLib.Condensed.AbelianHuberAnalytic

noncomputable section

/-! ## 1. Grothendieck AB6 and Compact Projective Generators -/

section AB6General

variable {C : Type*} [Category* C]
variable {I : Type w} {J : I → Type w'} [∀ i, Category* (J i)] [HasLimitsOfShape (Discrete I) C]

/-- The functor `(∀ i, J i) ⥤ C` sending `k` to `∏ᶜ (fun i ↦ (F i).obj (k i))`. -/
@[expose] def ab6ProdDiagram (F : ∀ i : I, J i ⥤ C) : (∀ i : I, J i) ⥤ C where
  obj k := ∏ᶜ (fun i ↦ (F i).obj (k i))
  map { _ _ } φ := Limits.Pi.map fun i ↦ (F i).map (φ i)
  map_id _ := by apply Limits.Pi.hom_ext; intro i; simp
  map_comp _ _ := by apply Limits.Pi.hom_ext; intro i; simp

@[simp] theorem ab6ProdDiagram_obj (F : ∀ i : I, J i ⥤ C) (k : ∀ i : I, J i) :
    (ab6ProdDiagram F).obj k = ∏ᶜ (fun i ↦ (F i).obj (k i)) := rfl

@[simp] theorem ab6ProdDiagram_map (F : ∀ i : I, J i ⥤ C) {k₁ k₂ : ∀ i : I, J i} (φ : k₁ ⟶ k₂) :
    (ab6ProdDiagram F).map φ = Limits.Pi.map fun i ↦ (F i).map (φ i) := rfl

/-- Canonical AB6 comparison `colimit (ab6ProdDiagram F) ⟶ ∏ᶜ (fun i ↦ colimit (F i))`. -/
def ab6Comparison (F : ∀ i : I, J i ⥤ C) [∀ i, HasColimit (F i)]
    [HasColimit (ab6ProdDiagram F)] [HasProduct (fun i ↦ colimit (F i))] :
    colimit (ab6ProdDiagram F) ⟶ ∏ᶜ (fun i ↦ colimit (F i)) :=
  colimit.desc (ab6ProdDiagram F)
    { pt := ∏ᶜ (fun i ↦ colimit (F i))
      ι :=
        { app := fun k ↦ Limits.Pi.lift fun i ↦
            Limits.Pi.π (fun j ↦ (F j).obj (k j)) i ≫ colimit.ι (F i) (k i)
          naturality := fun _ _ _ ↦ by
            dsimp; apply Limits.Pi.hom_ext; intro i
            simp only [Category.assoc, Limits.Pi.lift_comp_π, Category.comp_id,
              Limits.Pi.map_π_assoc, colimit.w] } }

@[reassoc (attr := simp)]
theorem ab6Comparison_ι_π (F : ∀ i : I, J i ⥤ C) [∀ i, HasColimit (F i)]
    [HasColimit (ab6ProdDiagram F)] [HasProduct (fun i ↦ colimit (F i))]
    (k : ∀ i : I, J i) (i : I) :
    colimit.ι (ab6ProdDiagram F) k ≫ ab6Comparison F ≫ Limits.Pi.π (fun j ↦ colimit (F j)) i =
      Limits.Pi.π (fun j ↦ (F j).obj (k j)) i ≫ colimit.ι (F i) (k i) := by
  dsimp only [ab6Comparison]; rw [colimit.ι_desc_assoc]; simp

/-- The product category `∀ i, J i` of a family of filtered categories is filtered. -/
theorem isFiltered_pi {I : Type w} {J : I → Type w'} [∀ i, Category* (J i)]
    [∀ i, IsFiltered (J i)] : IsFiltered (∀ i : I, J i) where
  cocone_objs k₁ k₂ := ⟨fun i ↦ IsFiltered.max (k₁ i) (k₂ i),
    fun i ↦ IsFiltered.leftToMax (k₁ i) (k₂ i),
    fun i ↦ IsFiltered.rightToMax (k₁ i) (k₂ i), trivial⟩
  cocone_maps _ _ f g := ⟨fun i ↦ IsFiltered.coeq (f i) (g i),
    fun i ↦ IsFiltered.coeqHom (f i) (g i), funext fun i ↦ IsFiltered.coeq_condition (f i) (g i)⟩
  nonempty := ⟨fun i ↦ Classical.choice (IsFiltered.nonempty (C := J i))⟩

end AB6General

section AB6ModuleCat

/-- Grothendieck's axiom `AB6` in `ModuleCat.{v} R`. -/
theorem isIso_ab6Comparison_moduleCat {R : Type v} [Ring R] {I : Type v} {J : I → Type v}
    [∀ i, SmallCategory (J i)] [∀ i, IsFiltered (J i)] (F : ∀ i : I, J i ⥤ ModuleCat.{v} R) :
    IsIso (ab6Comparison F) := by
  have : IsFiltered (∀ i : I, J i) := isFiltered_pi
  let U := CategoryTheory.forget (ModuleCat.{v} R)
  let cAll := isColimitOfPreserves U (colimit.isColimit (ab6ProdDiagram F))
  let cFac (i) : IsColimit (U.mapCocone (colimit.cocone (F i))) :=
    isColimitOfPreserves U (colimit.isColimit (F i))
  rw [ConcreteCategory.isIso_iff_bijective]; refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨k₁, x₁, hx₁⟩ := Types.jointly_surjective_of_isColimit cAll x
    obtain ⟨k₂, y₂, hy₂⟩ := Types.jointly_surjective_of_isColimit cAll y
    rw [← hx₁, ← hy₂] at hxy ⊢
    let k : ∀ i, J i := IsFiltered.max k₁ k₂
    let x' : (ab6ProdDiagram F).obj k := (ab6ProdDiagram F).map (IsFiltered.leftToMax k₁ k₂) x₁
    let y' : (ab6ProdDiagram F).obj k := (ab6ProdDiagram F).map (IsFiltered.rightToMax k₁ k₂) y₂
    have hx' : colimit.ι (ab6ProdDiagram F) k₁ x₁ = colimit.ι (ab6ProdDiagram F) k x' := by
      rw [← ConcreteCategory.comp_apply, colimit.w (ab6ProdDiagram F) (IsFiltered.leftToMax k₁ k₂)]
    have hy' : colimit.ι (ab6ProdDiagram F) k₂ y₂ = colimit.ι (ab6ProdDiagram F) k y' := by
      rw [← ConcreteCategory.comp_apply, colimit.w (ab6ProdDiagram F) (IsFiltered.rightToMax k₁ k₂)]
    erw [hx', hy'] at hxy ⊢
    have hcoord : ∀ i : I, ∃ (k' : J i) (φ : k i ⟶ k'),
        (F i).map φ (Limits.Pi.π (fun j ↦ (F j).obj (k j)) i x') =
          (F i).map φ (Limits.Pi.π (fun j ↦ (F j).obj (k j)) i y') := by
      intro i
      have h1 (w : (ab6ProdDiagram F).obj k) :
          Limits.Pi.π (fun j ↦ colimit (F j)) i
            (ab6Comparison F (colimit.ι (ab6ProdDiagram F) k w)) =
          colimit.ι (F i) (k i) (Limits.Pi.π (fun j ↦ (F j).obj (k j)) i w) := by
        erw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ab6Comparison_ι_π,
          ConcreteCategory.comp_apply]
      have hπ : colimit.ι (F i) (k i) (Limits.Pi.π (fun j ↦ (F j).obj (k j)) i x') =
          colimit.ι (F i) (k i) (Limits.Pi.π (fun j ↦ (F j).obj (k j)) i y') := by
        rw [← h1 x', ← h1 y']; exact congrArg (Limits.Pi.π (fun j ↦ colimit (F j)) i) hxy
      obtain ⟨k₀, f₀, g₀, h₀⟩ := (Types.FilteredColimit.isColimit_eq_iff _ (cFac i)).mp hπ
      refine ⟨IsFiltered.coeq f₀ g₀, f₀ ≫ IsFiltered.coeqHom f₀ g₀, ?_⟩
      conv_rhs => rw [IsFiltered.coeq_condition]
      simp only [Functor.map_comp, ConcreteCategory.comp_apply]
      exact congrArg ((F i).map (IsFiltered.coeqHom f₀ g₀)) h₀
    choose k' φ hφ using hcoord
    have hcol (w : (ab6ProdDiagram F).obj k) : colimit.ι (ab6ProdDiagram F) k w =
        colimit.ι (ab6ProdDiagram F) k' ((ab6ProdDiagram F).map φ w) := by
      conv_rhs => rw [← ConcreteCategory.comp_apply, colimit.w (ab6ProdDiagram F) φ]
    rw [hcol x', hcol y']; congr 1
    apply (ConcreteCategory.bijective_of_isIso
      (ModuleCat.piIsoPi (fun i ↦ (F i).obj (k' i))).hom).1; funext i
    have hproj (w : (ab6ProdDiagram F).obj k) :
        ((ModuleCat.piIsoPi (fun i ↦ (F i).obj (k' i))).hom ((ab6ProdDiagram F).map φ w)) i =
          (F i).map (φ i) (Limits.Pi.π (fun j ↦ (F j).obj (k j)) i w) := by
      have h := ConcreteCategory.congr_hom (Limits.Pi.map_π (fun j ↦ (F j).map (φ j)) i) w
      erw [ConcreteCategory.comp_apply] at h; exact h
    rw [hproj x', hproj y', hφ i]
  · have hrep (i : I) : ∃ (k : J i) (xi : (F i).obj k),
        colimit.ι (F i) k xi = Limits.Pi.π (fun j ↦ colimit (F j)) i z :=
      Types.jointly_surjective_of_isColimit (cFac i) _
    choose k x hkx using hrep
    let xProd : (ab6ProdDiagram F).obj k := (ModuleCat.piIsoPi (fun i ↦ (F i).obj (k i))).inv x
    refine ⟨colimit.ι (ab6ProdDiagram F) k xProd, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso
      (ModuleCat.piIsoPi (fun i ↦ colimit (F i))).hom).1; funext i
    change Limits.Pi.π (fun j ↦ colimit (F j)) i (ab6Comparison F
      (colimit.ι (ab6ProdDiagram F) k xProd)) = Limits.Pi.π (fun j ↦ colimit (F j)) i z
    have hxProj : Limits.Pi.π (fun j ↦ (F j).obj (k j)) i xProd = x i :=
      congr_fun (ConcreteCategory.congr_hom
        (ModuleCat.piIsoPi (fun j ↦ (F j).obj (k j))).inv_hom_id x) i
    erw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ab6Comparison_ι_π,
      ConcreteCategory.comp_apply, hxProj, hkx i]

end AB6ModuleCat

section AB6Condensed

variable (R : Type (u + 1)) [Ring R]

private def evalAb6DiagramIso {I : Type (u + 1)} {J : I → Type (u + 1)}
    [∀ i, SmallCategory (J i)] (G : CondensedMod.{u} R ⥤ ModuleCat.{u + 1} R)
    [PreservesLimitsOfShape (Discrete I) G] (F : ∀ i : I, J i ⥤ CondensedMod.{u} R) :
    ab6ProdDiagram F ⋙ G ≅ ab6ProdDiagram (fun i ↦ F i ⋙ G) :=
  NatIso.ofComponents (fun k ↦ PreservesProduct.iso G (fun i ↦ (F i).obj (k i)))
    fun { _ _ } φ ↦ by
      apply Limits.Pi.hom_ext; intro i
      dsimp only [Functor.comp_obj, Functor.comp_map, ab6ProdDiagram_obj, ab6ProdDiagram_map]
      rw [Category.assoc, PreservesProduct.iso_hom, piComparison_comp_π, ← G.map_comp,
        Limits.Pi.map_π, G.map_comp, Category.assoc, Limits.Pi.map_π, ← Category.assoc,
        PreservesProduct.iso_hom, piComparison_comp_π]

/-- Grothendieck's axiom `AB6` in `CondensedMod.{u} R`. -/
theorem isIso_ab6Comparison_condensedMod {I : Type (u + 1)} {J : I → Type (u + 1)}
    [∀ i, SmallCategory (J i)] [∀ i, IsFiltered (J i)]
    (F : ∀ i : I, J i ⥤ CondensedMod.{u} R) : IsIso (ab6Comparison F) := by
  have : IsFiltered (∀ i : I, J i) := isFiltered_pi
  rw [AbExactness.isIso_iff_stonean_sections]; intro S
  let G := AbExactness.evalStonean R S; change IsIso (G.map (ab6Comparison F))
  let lhsIso := preservesColimitIso G (ab6ProdDiagram F) ≪≫
    HasColimit.isoOfNatIso (evalAb6DiagramIso R G F)
  let rhsIso := PreservesProduct.iso G (fun i ↦ colimit (F i)) ≪≫
    Limits.Pi.mapIso (fun i ↦ preservesColimitIso G (F i))
  have hinner : lhsIso.inv ≫ G.map (ab6Comparison F) ≫ rhsIso.hom =
      ab6Comparison (fun i ↦ F i ⋙ G) := by
    apply colimit.hom_ext; intro k; apply Limits.Pi.hom_ext; intro i
    dsimp only [lhsIso, rhsIso, Iso.trans_hom, Iso.trans_inv]; simp only [Category.assoc]
    rw [HasColimit.ι_isoOfNatIso_inv_assoc (evalAb6DiagramIso R G F) k,
      ← Category.assoc (colimit.ι (ab6ProdDiagram F ⋙ G) k), ι_preservesColimitIso_inv,
      Limits.Pi.mapIso_hom_π, PreservesProduct.iso_hom,
      ← Category.assoc (piComparison G _), piComparison_comp_π]
    have hnat : G.map (colimit.ι (ab6ProdDiagram F) k) ≫ G.map (ab6Comparison F) ≫
          G.map (Limits.Pi.π (fun j ↦ colimit (F j)) i) =
        G.map (Limits.Pi.π (fun j ↦ (F j).obj (k j)) i) ≫ G.map (colimit.ι (F i) (k i)) := by
      rw [← G.map_comp, ← G.map_comp, ab6Comparison_ι_π]
      dsimp only [ab6ProdDiagram_obj]; rw [G.map_comp]
    rw [← Category.assoc (G.map (ab6Comparison F)),
      ← Category.assoc (G.map (colimit.ι (ab6ProdDiagram F) k)), hnat]
    change (PreservesProduct.iso G (fun j ↦ (F j).obj (k j))).inv ≫
      (G.map (Limits.Pi.π (fun j ↦ (F j).obj (k j)) i) ≫ G.map (colimit.ι (F i) (k i))) ≫
        (preservesColimitIso G (F i)).hom = _
    rw [Category.assoc, ι_preservesColimitIso_hom]
    have hinv : (PreservesProduct.iso G (fun j ↦ (F j).obj (k j))).inv ≫
          G.map (Limits.Pi.π (fun j ↦ (F j).obj (k j)) i) =
        Limits.Pi.π (fun j ↦ G.obj ((F j).obj (k j))) i := by
      rw [Iso.inv_comp_eq, PreservesProduct.iso_hom, piComparison_comp_π]
    rw [← Category.assoc (PreservesProduct.iso G _).inv, hinv, ab6Comparison_ι_π]; rfl
  have hcomp : G.map (ab6Comparison F) =
      lhsIso.hom ≫ ab6Comparison (fun i ↦ F i ⋙ G) ≫ rhsIso.inv := by
    rw [← hinner, ← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hcomp]
  have : IsIso (ab6Comparison (fun i ↦ F i ⋙ G)) := isIso_ab6Comparison_moduleCat _; infer_instance

/-- Grothendieck's axiom `AB6` in `CondensedAb.{u}`. -/
theorem isIso_ab6Comparison_condensedAb {I : Type (u + 1)} {J : I → Type (u + 1)}
    [∀ i, SmallCategory (J i)] [∀ i, IsFiltered (J i)] (F : ∀ i : I, J i ⥤ CondensedAb.{u}) :
    IsIso (ab6Comparison F) :=
  isIso_ab6Comparison_condensedMod (ULift ℤ) F

end AB6Condensed

section CompactProjectiveGenerators

variable (R : Type (u + 1)) [Ring R]

/-- Natural isomorphism identifying `Hom(R[S], -)` with `S`-section evaluation. -/
def freeStoneanCoyonedaIsoEval (S : Stonean.{u}) :
    coyoneda.obj (op ((Condensed.free R).obj S.toCondensed)) ≅
      AbExactness.evalStonean R S ⋙ CategoryTheory.forget (ModuleCat.{u + 1} R) :=
  NatIso.ofComponents
    (fun M ↦ (AbExactness.freeCondensedModAdjunctionHomEquiv R S.compHaus M).toIso)
    fun { _ _ } g ↦ by
      ext f
      exact AbExactness.freeCondensedModAdjunctionHomEquiv_comp_right R S.compHaus f g

theorem freeStoneanCoyonedaIsoEval_hom_app (S : Stonean.{u}) (M : CondensedMod.{u} R)
    (f : (Condensed.free R).obj S.toCondensed ⟶ M) :
    (freeStoneanCoyonedaIsoEval R S).hom.app M f =
      AbExactness.freeCondensedModAdjunctionHomEquiv R S.compHaus M f := by rfl

theorem freeStoneanCoyonedaIsoEval_inv_app (S : Stonean.{u}) (M : CondensedMod.{u} R)
    (x : M.obj.obj ⟨S.compHaus⟩) :
    (freeStoneanCoyonedaIsoEval R S).inv.app M x =
      (AbExactness.freeCondensedModAdjunctionHomEquiv R S.compHaus M).symm x := by rfl

/-- For every `S : Stonean.{u}`, `R[S]` is compact: `Hom(R[S], -)` preserves filtered colimits. -/
theorem freeStonean_preservesFilteredColimits_coyoneda (S : Stonean.{u}) :
    PreservesFilteredColimits (coyoneda.obj (op ((Condensed.free R).obj S.toCondensed))) :=
  have : PreservesFilteredColimits (AbExactness.evalStonean R S) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  have : PreservesFilteredColimits (AbExactness.evalStonean R S ⋙
      CategoryTheory.forget (ModuleCat.{u + 1} R)) := Limits.comp_preservesFilteredColimits _ _
  ⟨fun _ _ _ ↦ Limits.preservesColimitsOfShape_of_natIso (freeStoneanCoyonedaIsoEval R S).symm⟩

/-- The family `{R[S] | S : Stonean.{u}}` is separating in `CondensedMod.{u} R`. -/
theorem freeStonean_separating {M N : CondensedMod.{u} R} (f g : M ⟶ N)
    (h : ∀ (S : Stonean.{u}) (u : (Condensed.free R).obj S.toCondensed ⟶ M), u ≫ f = u ≫ g) :
    f = g := by
  rw [AbExactness.hom_ext_iff_stonean]; intro S; ext x
  have hu := h S ((AbExactness.freeCondensedModAdjunctionHomEquiv R S.compHaus M).symm x)
  have happ := congrArg (AbExactness.freeCondensedModAdjunctionHomEquiv R S.compHaus N) hu
  erw [AbExactness.freeCondensedModAdjunctionHomEquiv_comp_right,
    AbExactness.freeCondensedModAdjunctionHomEquiv_comp_right,
    Equiv.apply_symm_apply] at happ; exact happ

/-- Index type `(Σ S : Stonean.{u}, M(S))` for the canonical Stonean free cover of `M`. -/
abbrev freeStoneanCoverIndex (M : CondensedMod.{u} R) : Type (u + 1) :=
  Σ S : Stonean.{u}, M.obj.obj ⟨S.compHaus⟩

/-- The canonical presentation morphism `∐_{(S, x)} R[S] ⟶ M` in `CondensedMod.{u} R`. -/
def freeStoneanCover (M : CondensedMod.{u} R) :
    (∐ fun p : freeStoneanCoverIndex R M ↦ (Condensed.free R).obj p.1.toCondensed) ⟶ M :=
  Limits.Sigma.desc fun p ↦
    (AbExactness.freeCondensedModAdjunctionHomEquiv R p.1.compHaus M).symm p.2

@[simp] theorem freeStoneanCover_ι (M : CondensedMod.{u} R) (p : freeStoneanCoverIndex R M) :
    Limits.Sigma.ι (fun q : freeStoneanCoverIndex R M ↦
        (Condensed.free R).obj q.1.toCondensed) p ≫ freeStoneanCover R M =
      (AbExactness.freeCondensedModAdjunctionHomEquiv R p.1.compHaus M).symm p.2 :=
  Limits.Sigma.ι_comp_desc _ p

/-- The canonical Stonean free cover `freeStoneanCover R M` is an epimorphism. -/
theorem epi_freeStoneanCover (M : CondensedMod.{u} R) : Epi (freeStoneanCover R M) := by
  rw [CondensedMod.epi_iff_surjective_on_stonean]; intro S x
  let p : freeStoneanCoverIndex R M := ⟨S, x⟩
  refine ⟨AbExactness.freeCondensedModAdjunctionHomEquiv R S.compHaus _ (Limits.Sigma.ι
    (fun q : freeStoneanCoverIndex R M ↦ (Condensed.free R).obj q.1.toCondensed) p), ?_⟩
  have happ := congrArg (AbExactness.freeCondensedModAdjunctionHomEquiv R S.compHaus M)
    (freeStoneanCover_ι R M p)
  erw [AbExactness.freeCondensedModAdjunctionHomEquiv_comp_right,
    Equiv.apply_symm_apply] at happ; exact happ

/-- Any coproduct of projective `R[S]` objects is projective in `CondensedMod.{u} R`. -/
theorem condensedMod_freeStoneanCover_projective (M : CondensedMod.{u} R) :
    Projective (∐ fun p : freeStoneanCoverIndex R M ↦
      (Condensed.free R).obj p.1.toCondensed) where
  factors { _ _ } f e he := by
    have : ∀ p : freeStoneanCoverIndex R M, Projective ((Condensed.free R).obj p.1.toCondensed) :=
      fun p ↦ AbExactness.projective_free_stonean R p.1
    refine ⟨Limits.Sigma.desc fun p ↦ Projective.factorThru (Limits.Sigma.ι
      (fun q : freeStoneanCoverIndex R M ↦ (Condensed.free R).obj q.1.toCondensed) p ≫ f) e, ?_⟩
    apply Limits.Sigma.hom_ext; intro p; simp

/-- Non-vacuity witness: `ℤ[*]` on `Stonean.of PUnit` is non-zero. -/
theorem condensedAb_pUnitFree_not_isZero :
    ¬ IsZero ((Condensed.free (ULift.{u + 1} ℤ)).obj (Stonean.of PUnit.{u + 1}).toCondensed) := by
  intro hz
  let S₀ : Stonean.{u} := Stonean.of PUnit.{u + 1}
  let Zdisc : CondensedAb.{u} :=
    (CondensedMod.LocallyConstant.functor (ULift ℤ)).obj (ModuleCat.of (ULift ℤ) (ULift ℤ))
  let φ : (Condensed.free (ULift ℤ)).obj S₀.toCondensed ⟶ Zdisc :=
    (AbExactness.freeCondensedModAdjunctionHomEquiv (ULift ℤ) S₀.compHaus Zdisc).symm
      (LocallyConstant.const S₀.compHaus (ULift.up (1 : ℤ)))
  have heval := congrArg (AbExactness.freeCondensedModAdjunctionHomEquiv
    (ULift ℤ) S₀.compHaus Zdisc) (hz.eq_of_src φ 0)
  erw [Equiv.apply_symm_apply,
    AbExactness.freeCondensedModAdjunctionHomEquiv_zero] at heval
  have h10 : (1 : ℤ) = 0 := congrArg ULift.down (congrArg
    (fun f : LocallyConstant S₀.compHaus (ModuleCat.of (ULift ℤ) (ULift ℤ)) ↦ f PUnit.unit) heval)
  omega

/-- Unified Grothendieck AB4/AB5/AB4*/AB6 and compact projective generation package for
`CondensedAb.{u}`. -/
theorem condensedAb_exactProdColim_compactProjectiveGen :
    AB4 CondensedAb.{u} ∧ AB5 CondensedAb.{u} ∧ AB4Star CondensedAb.{u} ∧
    (∀ (I : Type (u + 1)) (J : I → Type (u + 1)) [∀ i, SmallCategory (J i)]
      [∀ i, IsFiltered (J i)] (F : ∀ i, J i ⥤ CondensedAb.{u}), IsIso (ab6Comparison F)) ∧
    (∀ S : Stonean.{u}, Projective ((Condensed.free (ULift.{u + 1} ℤ)).obj S.toCondensed) ∧
      PreservesFilteredColimits
        (coyoneda.obj (op ((Condensed.free (ULift.{u + 1} ℤ)).obj S.toCondensed)))) ∧
    (∀ {M N : CondensedAb.{u}} (f g : M ⟶ N),
      (∀ (S : Stonean.{u}) (u : (Condensed.free (ULift.{u + 1} ℤ)).obj S.toCondensed ⟶ M),
        u ≫ f = u ≫ g) → f = g) ∧
    (∀ M : CondensedAb.{u}, Epi (freeStoneanCover (ULift.{u + 1} ℤ) M)) ∧
    ¬ IsZero ((Condensed.free (ULift.{u + 1} ℤ)).obj (Stonean.of PUnit.{u + 1}).toCondensed) :=
  ⟨inferInstance, inferInstance, inferInstance, fun _ _ _ _ F ↦ isIso_ab6Comparison_condensedAb F,
   fun S ↦ ⟨AbExactness.projective_free_stonean (ULift ℤ) S,
     freeStonean_preservesFilteredColimits_coyoneda (ULift ℤ) S⟩,
   fun f g h ↦ freeStonean_separating (ULift ℤ) f g h, fun M ↦ epi_freeStoneanCover (ULift ℤ) M,
   condensedAb_pUnitFree_not_isZero⟩

end CompactProjectiveGenerators

/-! ## 2. Closed Symmetric Monoidal Adjunction and Profinite Probe Evaluation -/

section LightInternalHom

variable {R : Type u} [CommRing R]

private lemma lightTensorLeft_additive (Y : LightCondMod.{u} R) : (tensorLeft Y).Additive :=
  have : (tensorLeft Y).IsLeftAdjoint := (ihom.adjunction Y).isLeftAdjoint
  have : PreservesBinaryBiproducts (tensorLeft Y) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorLeft Y)
  Functor.additive_of_preservesBinaryBiproducts (tensorLeft Y)

private lemma lightIhom_additive (Y : LightCondMod.{u} R) : (ihom Y).Additive :=
  have : (ihom Y).IsRightAdjoint := (ihom.adjunction Y).isRightAdjoint
  have : PreservesBinaryBiproducts (ihom Y) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts (ihom Y)
  Functor.additive_of_preservesBinaryBiproducts (ihom Y)

/-- Symmetric monoidal tensor–internal-Hom equivalence `(M ⊗ N ⟶ P) ≃ (M ⟶ (ihom N).obj P)`. -/
def lightCondTensorHomEquiv (M N P : LightCondMod.{u} R) :
    (M ⊗ N ⟶ P) ≃ (M ⟶ (ihom N).obj P) where
  toFun f := MonoidalClosed.curry ((β_ N M).hom ≫ f)
  invFun g := (β_ M N).hom ≫ MonoidalClosed.uncurry g
  left_inv f := by simp
  right_inv g := by simp

theorem lightCondTensorHomEquiv_apply (M N P : LightCondMod.{u} R) (f : M ⊗ N ⟶ P) :
    lightCondTensorHomEquiv M N P f = MonoidalClosed.curry ((β_ N M).hom ≫ f) := by rfl

@[simp] theorem lightCondTensorHomEquiv_symm_apply (M N P : LightCondMod.{u} R)
    (g : M ⟶ (ihom N).obj P) :
    (lightCondTensorHomEquiv M N P).symm g = (β_ M N).hom ≫ MonoidalClosed.uncurry g := by rfl

@[simp] theorem lightCondTensorHomEquiv_natural_left {M' M : LightCondMod.{u} R}
    (N P : LightCondMod.{u} R) (a : M' ⟶ M) (f : M ⊗ N ⟶ P) :
    lightCondTensorHomEquiv M' N P ((a ▷ N) ≫ f) = a ≫ lightCondTensorHomEquiv M N P f := by
  simp only [lightCondTensorHomEquiv_apply, ← MonoidalClosed.curry_natural_left]
  congr 1; rw [← Category.assoc, ← BraidedCategory.braiding_naturality_right, Category.assoc]

@[simp] theorem lightCondTensorHomEquiv_natural_middle (M : LightCondMod.{u} R)
    {N' N : LightCondMod.{u} R} (P : LightCondMod.{u} R) (b : N' ⟶ N) (f : M ⊗ N ⟶ P) :
    lightCondTensorHomEquiv M N' P ((M ◁ b) ≫ f) =
      lightCondTensorHomEquiv M N P f ≫ (MonoidalClosed.pre b).app P := by
  apply MonoidalClosed.uncurry_injective; simp only [lightCondTensorHomEquiv_apply]
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre, ← Category.assoc (N' ◁ _), whisker_exchange, Category.assoc,
    show N ◁ MonoidalClosed.curry ((β_ N M).hom ≫ f) ≫ (ihom.ev N).app P =
      MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ N M).hom ≫ f)) from rfl,
    MonoidalClosed.uncurry_curry, ← Category.assoc (b ▷ M),
    BraidedCategory.braiding_naturality_left, Category.assoc]

theorem lightCondTensorHomEquiv_natural_right (M N : LightCondMod.{u} R)
    {P P' : LightCondMod.{u} R} (f : M ⊗ N ⟶ P) (c : P ⟶ P') :
    lightCondTensorHomEquiv M N P' (f ≫ c) = lightCondTensorHomEquiv M N P f ≫ (ihom N).map c := by
  simp [lightCondTensorHomEquiv_apply, MonoidalClosed.curry_natural_right]

@[simp] theorem lightCondTensorHomEquiv_braiding (M N P : LightCondMod.{u} R) (f : M ⊗ N ⟶ P) :
    lightCondTensorHomEquiv N M P ((β_ N M).hom ≫ f) = MonoidalClosed.curry f := by
  simp [lightCondTensorHomEquiv_apply]

/-- Additive upgrade of `lightCondTensorHomEquiv`. -/
def lightCondTensorHomAddEquiv (M N P : LightCondMod.{u} R) :
    (M ⊗ N ⟶ P) ≃+ (M ⟶ (ihom N).obj P) where
  toEquiv := lightCondTensorHomEquiv M N P
  map_add' f₁ f₂ := by
    have : (tensorLeft N).Additive := lightTensorLeft_additive N
    apply (lightCondTensorHomEquiv M N P).symm.injective; dsimp only [Equiv.toFun_as_coe]
    rw [Equiv.symm_apply_apply, lightCondTensorHomEquiv_symm_apply, MonoidalClosed.uncurry_eq]
    have hadd : (tensorLeft N).map (lightCondTensorHomEquiv M N P f₁ +
          lightCondTensorHomEquiv M N P f₂) =
        (tensorLeft N).map (lightCondTensorHomEquiv M N P f₁) +
          (tensorLeft N).map (lightCondTensorHomEquiv M N P f₂) := Functor.map_add (tensorLeft N)
    change N ◁ (lightCondTensorHomEquiv M N P f₁ + lightCondTensorHomEquiv M N P f₂) =
      N ◁ lightCondTensorHomEquiv M N P f₁ + N ◁ lightCondTensorHomEquiv M N P f₂ at hadd
    rw [hadd, Preadditive.add_comp, Preadditive.comp_add, ← MonoidalClosed.uncurry_eq,
      ← MonoidalClosed.uncurry_eq, ← lightCondTensorHomEquiv_symm_apply,
      ← lightCondTensorHomEquiv_symm_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

@[simp] theorem lightCondTensorHomAddEquiv_apply (M N P : LightCondMod.{u} R) (f : M ⊗ N ⟶ P) :
    lightCondTensorHomAddEquiv M N P f = lightCondTensorHomEquiv M N P f := by rfl

@[simp] theorem lightCondTensorHomAddEquiv_symm_apply (M N P : LightCondMod.{u} R)
    (g : M ⟶ (ihom N).obj P) :
    (lightCondTensorHomAddEquiv M N P).symm g = (lightCondTensorHomEquiv M N P).symm g := by rfl

/-- Symmetry isomorphism `(M ⟶ (ihom N).obj P) ≃+ (N ⟶ (ihom M).obj P)`. -/
def lightCondTensorHomSwapEquiv (M N P : LightCondMod.{u} R) :
    (M ⟶ (ihom N).obj P) ≃+ (N ⟶ (ihom M).obj P) :=
  let swapHom : (M ⊗ N ⟶ P) ≃+ (N ⊗ M ⟶ P) :=
    { toFun := fun f ↦ (β_ N M).hom ≫ f, invFun := fun g ↦ (β_ M N).hom ≫ g
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp
      map_add' := fun _ _ ↦ by simp }
  ((lightCondTensorHomAddEquiv M N P).symm.trans swapHom).trans (lightCondTensorHomAddEquiv N M P)

@[simp] theorem lightCondTensorHomSwapEquiv_apply (M N P : LightCondMod.{u} R)
    (g : M ⟶ (ihom N).obj P) : lightCondTensorHomSwapEquiv M N P g =
      MonoidalClosed.curry ((lightCondTensorHomEquiv M N P).symm g) := by
  dsimp [lightCondTensorHomSwapEquiv]; simp [lightCondTensorHomEquiv_apply]

@[simp] theorem lightCondTensorHomSwapEquiv_symm_apply (M N P : LightCondMod.{u} R)
    (h : N ⟶ (ihom M).obj P) : (lightCondTensorHomSwapEquiv M N P).symm h =
      MonoidalClosed.curry ((lightCondTensorHomEquiv N M P).symm h) := by
  dsimp [lightCondTensorHomSwapEquiv]; simp [lightCondTensorHomEquiv_apply]

private def lightFreeAdjEquiv (S : LightProfinite.{u}) (X : LightCondMod.{u} R) :
    ((LightCondensed.free R).obj S.toCondensed ⟶ X) ≃ X.obj.obj ⟨S⟩ :=
  ((LightCondensed.freeForgetAdjunction R).homEquiv S.toCondensed X).trans
    (coherentTopology LightProfinite.{u}).yonedaEquiv

private lemma lightFreeAdjEquiv_comp_right (S : LightProfinite.{u}) {X Y : LightCondMod.{u} R}
    (f : (LightCondensed.free R).obj S.toCondensed ⟶ X) (g : X ⟶ Y) :
    lightFreeAdjEquiv S Y (f ≫ g) = g.hom.app ⟨S⟩ (lightFreeAdjEquiv S X f) := by
  change (coherentTopology LightProfinite.{u}).yonedaEquiv
      ((LightCondensed.freeForgetAdjunction R).homEquiv S.toCondensed Y (f ≫ g)) =
    g.hom.app ⟨S⟩ ((coherentTopology LightProfinite.{u}).yonedaEquiv
      ((LightCondensed.freeForgetAdjunction R).homEquiv S.toCondensed X f))
  rw [Adjunction.homEquiv_naturality_right]; rfl

private lemma lightFreeAdjEquiv_comp_left {S T : LightProfinite.{u}} (φ : S ⟶ T)
    (X : LightCondMod.{u} R) (f : (LightCondensed.free R).obj T.toCondensed ⟶ X) :
    lightFreeAdjEquiv S X ((LightCondensed.free R).map (lightProfiniteToLightCondSet.map φ) ≫ f) =
      X.obj.map ⟨φ⟩ (lightFreeAdjEquiv T X f) := by
  change (coherentTopology LightProfinite.{u}).yonedaEquiv
      ((LightCondensed.freeForgetAdjunction R).homEquiv S.toCondensed X
        ((LightCondensed.free R).map (lightProfiniteToLightCondSet.map φ) ≫ f)) =
    X.obj.map ⟨φ⟩ ((coherentTopology LightProfinite.{u}).yonedaEquiv
      ((LightCondensed.freeForgetAdjunction R).homEquiv T.toCondensed X f))
  rw [Adjunction.homEquiv_naturality_left]
  exact (GrothendieckTopology.yonedaEquiv_naturality (coherentTopology LightProfinite.{u})
    ((LightCondensed.freeForgetAdjunction R).homEquiv T.toCondensed X f) φ).symm

private lemma lightFreeAdjEquiv_add (S : LightProfinite.{u}) (X : LightCondMod.{u} R)
    (a b : (LightCondensed.free R).obj S.toCondensed ⟶ X) :
    lightFreeAdjEquiv S X (a + b) = lightFreeAdjEquiv S X a + lightFreeAdjEquiv S X b := by
  have ha := lightFreeAdjEquiv_comp_right S (𝟙 _) (a + b)
  have ha1 := lightFreeAdjEquiv_comp_right S (𝟙 _) a
  have ha2 := lightFreeAdjEquiv_comp_right S (𝟙 _) b
  simp only [Category.id_comp] at ha ha1 ha2; rw [ha, ha1, ha2]; rfl

/-- Profinite probe evaluation `((ihom M).obj N)(S) ≃ (M ⊗ R[S] ⟶ N)`. -/
def lightCondIhomProbeEquiv (M N : LightCondMod.{u} R) (S : LightProfinite.{u}) :
    ((ihom M).obj N).obj.obj ⟨S⟩ ≃ (M ⊗ (LightCondensed.free R).obj S.toCondensed ⟶ N) :=
  LightCondensed.ihomPoints R M N S

theorem lightCondIhomProbeEquiv_apply (M N : LightCondMod.{u} R) (S : LightProfinite.{u})
    (x : ((ihom M).obj N).obj.obj ⟨S⟩) :
    lightCondIhomProbeEquiv M N S x = LightCondensed.ihomPoints R M N S x := by rfl

theorem lightCondIhomProbeEquiv_symm_apply (M N : LightCondMod.{u} R) (S : LightProfinite.{u})
    (f : M ⊗ (LightCondensed.free R).obj S.toCondensed ⟶ N) :
    (lightCondIhomProbeEquiv M N S).symm f = (LightCondensed.ihomPoints R M N S).symm f := by rfl

@[simp] theorem lightCondIhomProbeEquiv_symm_curry (M N : LightCondMod.{u} R)
    (S : LightProfinite.{u}) (f : M ⊗ (LightCondensed.free R).obj S.toCondensed ⟶ N) :
    (lightCondIhomProbeEquiv M N S).symm f =
      (coherentTopology LightProfinite.{u}).yonedaEquiv
        ((LightCondensed.freeForgetAdjunction R).homEquiv S.toCondensed ((ihom M).obj N)
          (MonoidalClosed.curry f)) := by
  dsimp only [lightCondIhomProbeEquiv]; exact LightCondensed.ihomPoints_symm_apply R M N S f

@[simp] theorem lightCondIhomProbeEquiv_curry_eq (M N : LightCondMod.{u} R)
    (S : LightProfinite.{u}) (g : (LightCondensed.free R).obj S.toCondensed ⟶ (ihom M).obj N) :
    lightCondIhomProbeEquiv M N S ((coherentTopology LightProfinite.{u}).yonedaEquiv
        ((LightCondensed.freeForgetAdjunction R).homEquiv S.toCondensed ((ihom M).obj N) g)) =
      MonoidalClosed.uncurry g := by
  apply (lightCondIhomProbeEquiv M N S).symm.injective
  erw [Equiv.symm_apply_apply, lightCondIhomProbeEquiv_symm_curry, MonoidalClosed.curry_uncurry]

@[simp] theorem lightCondIhomProbeEquiv_natural_left (M N : LightCondMod.{u} R)
    {S S' : LightProfinite.{u}} (π : S' ⟶ S) (x : ((ihom M).obj N).obj.obj ⟨S⟩) :
    lightCondIhomProbeEquiv M N S' ((((ihom M).obj N).obj.map π.op) x) =
      (M ◁ (LightCondensed.free R).map (lightProfiniteToLightCondSet.map π)) ≫
        lightCondIhomProbeEquiv M N S x := by
  apply (lightCondIhomProbeEquiv M N S').symm.injective; rw [Equiv.symm_apply_apply]
  have h := LightCondensed.ihomPoints_symm_comp R N M S' S π (lightCondIhomProbeEquiv M N S x)
  rw [lightCondIhomProbeEquiv_apply, Equiv.symm_apply_apply] at h; exact h.symm

@[simp] theorem lightCondIhomProbeEquiv_natural_middle {M' M : LightCondMod.{u} R}
    (N : LightCondMod.{u} R) (S : LightProfinite.{u}) (m : M' ⟶ M)
    (x : ((ihom M).obj N).obj.obj ⟨S⟩) :
    lightCondIhomProbeEquiv M' N S (((MonoidalClosed.pre m).app N).hom.app ⟨S⟩ x) =
      (m ▷ (LightCondensed.free R).obj S.toCondensed) ≫ lightCondIhomProbeEquiv M N S x := by
  let g := (lightFreeAdjEquiv S ((ihom M).obj N)).symm x
  have hx : x = lightFreeAdjEquiv S ((ihom M).obj N) g :=
    ((lightFreeAdjEquiv S ((ihom M).obj N)).apply_symm_apply x).symm
  rw [hx, ← lightFreeAdjEquiv_comp_right]
  change lightCondIhomProbeEquiv M' N S ((coherentTopology LightProfinite.{u}).yonedaEquiv
        ((LightCondensed.freeForgetAdjunction R).homEquiv S.toCondensed ((ihom M').obj N)
          (g ≫ (MonoidalClosed.pre m).app N))) =
    (m ▷ _) ≫ lightCondIhomProbeEquiv M N S ((coherentTopology LightProfinite.{u}).yonedaEquiv
      ((LightCondensed.freeForgetAdjunction R).homEquiv S.toCondensed ((ihom M).obj N) g))
  rw [lightCondIhomProbeEquiv_curry_eq, lightCondIhomProbeEquiv_curry_eq,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    ← Category.assoc (M' ◁ _), whisker_exchange, Category.assoc]; rfl

@[simp] theorem lightCondIhomProbeEquiv_natural_right (M : LightCondMod.{u} R)
    {N N' : LightCondMod.{u} R} (S : LightProfinite.{u}) (e : N ⟶ N')
    (x : ((ihom M).obj N).obj.obj ⟨S⟩) :
    lightCondIhomProbeEquiv M N' S ((((ihom M).map e).hom.app ⟨S⟩) x) =
      lightCondIhomProbeEquiv M N S x ≫ e := by
  dsimp only [lightCondIhomProbeEquiv]; rw [LightCondensed.ihom_map_val_app, Equiv.apply_symm_apply]

/-- Additive upgrade of `lightCondIhomProbeEquiv`. -/
def lightCondIhomProbeAddEquiv (M N : LightCondMod.{u} R) (S : LightProfinite.{u}) :
    ((ihom M).obj N).obj.obj ⟨S⟩ ≃+ (M ⊗ (LightCondensed.free R).obj S.toCondensed ⟶ N) where
  toEquiv := lightCondIhomProbeEquiv M N S
  map_add' x₁ x₂ := by
    let g₁ := (lightFreeAdjEquiv S ((ihom M).obj N)).symm x₁
    let g₂ := (lightFreeAdjEquiv S ((ihom M).obj N)).symm x₂
    have h1 := ((lightFreeAdjEquiv S ((ihom M).obj N)).apply_symm_apply x₁).symm
    have h2 := ((lightFreeAdjEquiv S ((ihom M).obj N)).apply_symm_apply x₂).symm
    have : (tensorLeft M).Additive := lightTensorLeft_additive M
    dsimp only [Equiv.toFun_as_coe]; rw [h1, h2, ← lightFreeAdjEquiv_add]
    change lightCondIhomProbeEquiv M N S ((coherentTopology LightProfinite.{u}).yonedaEquiv
        ((LightCondensed.freeForgetAdjunction R).homEquiv S.toCondensed ((ihom M).obj N)
          (g₁ + g₂))) =
      lightCondIhomProbeEquiv M N S ((coherentTopology LightProfinite.{u}).yonedaEquiv
        ((LightCondensed.freeForgetAdjunction R).homEquiv S.toCondensed ((ihom M).obj N) g₁)) +
      lightCondIhomProbeEquiv M N S ((coherentTopology LightProfinite.{u}).yonedaEquiv
        ((LightCondensed.freeForgetAdjunction R).homEquiv S.toCondensed ((ihom M).obj N) g₂))
    rw [lightCondIhomProbeEquiv_curry_eq, lightCondIhomProbeEquiv_curry_eq,
      lightCondIhomProbeEquiv_curry_eq, MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq,
      MonoidalClosed.uncurry_eq, show M ◁ (g₁ + g₂) = (tensorLeft M).map (g₁ + g₂) from rfl,
      Functor.map_add, Preadditive.add_comp]; rfl

@[simp] theorem lightCondIhomProbeAddEquiv_apply (M N : LightCondMod.{u} R) (S : LightProfinite.{u})
    (x : ((ihom M).obj N).obj.obj ⟨S⟩) :
    lightCondIhomProbeAddEquiv M N S x = lightCondIhomProbeEquiv M N S x := by rfl

@[simp] theorem lightCondIhomProbeAddEquiv_symm_apply (M N : LightCondMod.{u} R)
    (S : LightProfinite.{u}) (f : M ⊗ (LightCondensed.free R).obj S.toCondensed ⟶ N) :
    (lightCondIhomProbeAddEquiv M N S).symm f = (lightCondIhomProbeEquiv M N S).symm f := by rfl

/-- `ihom P : LightCondMod.{u} R ⥤ LightCondMod.{u} R` preserves all small limits. -/
theorem lightCondIhom_preservesLimits (P : LightCondMod.{u} R) : PreservesLimits (ihom P) :=
  inferInstance

/-- If `P` is internally projective, `ihom P` preserves short exact sequences. -/
theorem lightCondIhom_exact_of_internallyProjective (P : LightCondMod.{u} R)
    [InternallyProjective P] (C : ShortComplex (LightCondMod.{u} R)) (hC : C.ShortExact) :
    (C.map (ihom P)).ShortExact := by
  have : (ihom P).Additive := lightIhom_additive P
  have : PreservesFiniteLimits (ihom P) := inferInstance
  have : Mono C.f := hC.mono_f; have : Epi C.g := hC.epi_g
  exact ShortComplex.ShortExact.mk'
    (hC.exact.map_of_mono_of_preservesKernel (ihom P) hC.mono_f inferInstance)
    ((ihom P).map_mono C.f) ((ihom P).map_epi C.g)

/-- Packaged tensor–internal-Hom adjunction, profinite probe evaluation, naturality, and
internal-projectivity exactness for `LightCondAb`. -/
theorem condensedAb_internalHom_tensorAdjunction_simp :
    (∀ (M N P : LightCondAb) (f : M ⊗ N ⟶ P),
      (lightCondTensorHomAddEquiv M N P).symm (lightCondTensorHomAddEquiv M N P f) = f) ∧
    (∀ (M N P : LightCondAb) (g : M ⟶ (ihom N).obj P),
      lightCondTensorHomAddEquiv M N P ((lightCondTensorHomAddEquiv M N P).symm g) = g) ∧
    (∀ (M N : LightCondAb) (S : LightProfinite.{0}) (x : ((ihom M).obj N).obj.obj ⟨S⟩),
      (lightCondIhomProbeAddEquiv M N S).symm (lightCondIhomProbeAddEquiv M N S x) = x) ∧
    (∀ (M N : LightCondAb) (S : LightProfinite.{0})
      (f : M ⊗ (LightCondensed.free ℤ).obj S.toCondensed ⟶ N),
      lightCondIhomProbeAddEquiv M N S ((lightCondIhomProbeAddEquiv M N S).symm f) = f) ∧
    (∀ (M N : LightCondAb) {S S' : LightProfinite.{0}} (π : S' ⟶ S)
      (x : ((ihom M).obj N).obj.obj ⟨S⟩),
      lightCondIhomProbeEquiv M N S' ((((ihom M).obj N).obj.map π.op) x) =
        (M ◁ (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map π)) ≫
          lightCondIhomProbeEquiv M N S x) ∧
    (∀ (P : LightCondAb) [InternallyProjective P] (C : ShortComplex LightCondAb),
      C.ShortExact → (C.map (ihom P)).ShortExact) :=
  ⟨fun _ _ _ f ↦ (lightCondTensorHomAddEquiv _ _ _).left_inv f,
   fun _ _ _ g ↦ (lightCondTensorHomAddEquiv _ _ _).right_inv g,
   fun _ _ _ x ↦ (lightCondIhomProbeAddEquiv _ _ _).left_inv x,
   fun _ _ _ f ↦ (lightCondIhomProbeAddEquiv _ _ _).right_inv f,
   fun M N _ _ π x ↦ lightCondIhomProbeEquiv_natural_left M N π x,
   fun P _ C hC ↦ lightCondIhom_exact_of_internallyProjective P C hC⟩

end LightInternalHom

/-! ## 3. Condensed Pontryagin Duals -/

section TopCommGrpToCondensed

/-- Lift an `AddMonoidHom` to a `(ULift.{u + 1} ℤ)`-linear map. -/
@[expose] def topCommGrpULiftIntLinear {G H : Type*} [AddCommGroup G]
    [Module (ULift.{u + 1} ℤ) G] [AddCommGroup H] [Module (ULift.{u + 1} ℤ) H]
    (f : G →+ H) : G →ₗ[ULift.{u + 1} ℤ] H where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    rcases r with ⟨n⟩
    rw [RingHom.id_apply, ← Int.cast_id (n := n), ULift.up_intCast, Int.cast_smul_eq_zsmul,
      Int.cast_smul_eq_zsmul, map_zsmul]

/-- Lift an `AddMonoidHom` to a `ℤ`-linear map. -/
@[expose] def topCommGrpIntLinear {G H : Type*} [AddCommGroup G] [Module ℤ G]
    [AddCommGroup H] [Module ℤ H] (f : G →+ H) : G →ₗ[ℤ] H where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    rw [← Int.cast_id (n := r), RingHom.id_apply, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
      map_zsmul]

/-- Presheaf `S ↦ Additive C(S, A)` on `CompHaus.{u}`. -/
@[expose] def topCommGrpPresheaf (A : Type (u + 1)) [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] :
    CompHaus.{u}ᵒᵖ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} ℤ) where
  obj S := ModuleCat.of (ULift.{u + 1} ℤ) (Additive C(S.unop, A))
  map { _ _ } φ := ModuleCat.ofHom <| topCommGrpULiftIntLinear
    { toFun := fun g ↦ Additive.ofMul ((Additive.toMul g).comp φ.unop.hom.hom)
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

theorem topCommGrpPresheaf_preservesFiniteProducts (A : Type (u + 1)) [CommGroup A]
    [TopologicalSpace A] [IsTopologicalGroup A] :
    PreservesFiniteProducts (topCommGrpPresheaf.{u} A ⋙
      CategoryTheory.forget (ModuleCat.{u + 1} (ULift.{u + 1} ℤ))) :=
  ⟨fun _ ↦ Limits.preservesLimitsOfShape_of_natIso (NatIso.ofComponents (fun S ↦
    (Additive.toMul (α := C(S.unop, A))).toIso) fun _ ↦ rfl : topCommGrpPresheaf.{u} A ⋙
      CategoryTheory.forget (ModuleCat.{u + 1} (ULift.{u + 1} ℤ)) ≅
      ContinuousMap.yonedaPresheaf.{u, u + 1} compHausToTop.{u} A).symm⟩

theorem topCommGrpPresheaf_equalizerCondition (A : Type (u + 1)) [CommGroup A]
    [TopologicalSpace A] [IsTopologicalGroup A] :
    regularTopology.EqualizerCondition (topCommGrpPresheaf.{u} A ⋙
      CategoryTheory.forget (ModuleCat.{u + 1} (ULift.{u + 1} ℤ))) :=
  regularTopology.equalizerCondition_of_natIso (NatIso.ofComponents (fun S ↦
    (Additive.toMul (α := C(S.unop, A))).toIso) fun _ ↦ rfl : topCommGrpPresheaf.{u} A ⋙
      CategoryTheory.forget (ModuleCat.{u + 1} (ULift.{u + 1} ℤ)) ≅
      ContinuousMap.yonedaPresheaf.{u, u + 1} compHausToTop.{u} A).symm
    (equalizerCondition_yonedaPresheaf compHausToTop.{u} A fun _ _ π he ↦
      Topology.IsQuotientMap.of_surjective_continuous
        (((CompHaus.effectiveEpi_tfae π).out 1 3).mp he) π.hom.hom.continuous)

/-- Condensed abelian group `S ↦ Additive C(S, A)` for a topological abelian group `A`. -/
@[expose] def topCommGrpToCondensedAb (A : Type (u + 1)) [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] : CondensedAb.{u} :=
  have : PreservesFiniteProducts (topCommGrpPresheaf.{u} A ⋙ CategoryTheory.forget
    (ModuleCat.{u + 1} (ULift.{u + 1} ℤ))) := topCommGrpPresheaf_preservesFiniteProducts A
  Condensed.ofSheafForgetCompHaus (topCommGrpPresheaf.{u} A)
    (topCommGrpPresheaf_equalizerCondition A)

theorem topCommGrpToCondensedAb_obj_obj (A : Type (u + 1)) [CommGroup A]
    [TopologicalSpace A] [IsTopologicalGroup A] (S : CompHaus.{u}) :
    (topCommGrpToCondensedAb.{u} A).obj.obj ⟨S⟩ =
      ModuleCat.of (ULift.{u + 1} ℤ) (Additive C(S, A)) := rfl

@[simp] theorem topCommGrpToCondensedAb_obj_map_apply (A : Type (u + 1)) [CommGroup A]
    [TopologicalSpace A] [IsTopologicalGroup A] {S T : CompHaus.{u}} (φ : T ⟶ S)
    (g : Additive C(S, A)) : (topCommGrpToCondensedAb.{u} A).obj.map φ.op g =
      Additive.ofMul ((Additive.toMul g).comp φ.hom.hom) := rfl

/-- Functorial action of `topCommGrpToCondensedAb` on `f : A →ₜ* B`. -/
def topCommGrpMapToCondensedAb {A B : Type (u + 1)} [CommGroup A] [CommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    (f : A →ₜ* B) : topCommGrpToCondensedAb.{u} A ⟶ topCommGrpToCondensedAb.{u} B where
  hom :=
    { app := fun _ ↦ ModuleCat.ofHom <| topCommGrpULiftIntLinear
        { toFun := fun g ↦ Additive.ofMul (f.toContinuousMap.comp (Additive.toMul g))
          map_zero' := Additive.toMul.injective (ContinuousMap.ext fun _ ↦ map_one f)
          map_add' := fun _ _ ↦ Additive.toMul.injective (ContinuousMap.ext fun _ ↦ map_mul f _ _) }
      naturality := fun _ _ _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl) }

@[simp] theorem topCommGrpMapToCondensedAb_app_apply {A B : Type (u + 1)} [CommGroup A]
    [CommGroup B] [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A]
    [IsTopologicalGroup B] (f : A →ₜ* B) (S : CompHaus.{u}) (g : Additive C(S, A)) :
    (topCommGrpMapToCondensedAb.{u} f).hom.app ⟨S⟩ g =
      Additive.ofMul (f.toContinuousMap.comp (Additive.toMul g)) := by rfl

@[simp] theorem topCommGrpMapToCondensedAb_id (A : Type (u + 1)) [CommGroup A]
    [TopologicalSpace A] [IsTopologicalGroup A] :
    topCommGrpMapToCondensedAb.{u} (ContinuousMonoidHom.id A) = 𝟙 (topCommGrpToCondensedAb.{u} A) :=
  Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
    Additive.toMul.injective <| ContinuousMap.ext fun _ ↦ rfl

@[simp] theorem topCommGrpMapToCondensedAb_comp {A B C : Type (u + 1)} [CommGroup A]
    [CommGroup B] [CommGroup C] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
    (f : A →ₜ* B) (g : B →ₜ* C) : topCommGrpMapToCondensedAb.{u} (g.comp f) =
      topCommGrpMapToCondensedAb.{u} f ≫ topCommGrpMapToCondensedAb.{u} g :=
  Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
    Additive.toMul.injective <| ContinuousMap.ext fun _ ↦ rfl

/-- Presheaf `S ↦ Additive C(S, A)` on `LightProfinite.{0}`. -/
@[expose] def topCommGrpLightPresheaf (A : Type) [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] : LightProfinite.{0}ᵒᵖ ⥤ ModuleCat.{0} ℤ where
  obj S := ModuleCat.of ℤ (Additive C(S.unop, A))
  map { _ _ } φ := ModuleCat.ofHom <| topCommGrpIntLinear
    { toFun := fun g ↦ Additive.ofMul ((Additive.toMul g).comp φ.unop.hom.hom)
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

theorem topCommGrpLightPresheaf_preservesFiniteProducts (A : Type) [CommGroup A]
    [TopologicalSpace A] [IsTopologicalGroup A] :
    PreservesFiniteProducts (topCommGrpLightPresheaf A ⋙ CategoryTheory.forget (ModuleCat.{0} ℤ)) :=
  ⟨fun _ ↦ Limits.preservesLimitsOfShape_of_natIso (NatIso.ofComponents (fun S ↦
    (Additive.toMul (α := C(S.unop, A))).toIso) fun _ ↦ rfl : topCommGrpLightPresheaf A ⋙
      CategoryTheory.forget (ModuleCat.{0} ℤ) ≅
      ContinuousMap.yonedaPresheaf.{0, 0} LightProfinite.toTopCat.{0} A).symm⟩

theorem topCommGrpLightPresheaf_equalizerCondition (A : Type) [CommGroup A]
    [TopologicalSpace A] [IsTopologicalGroup A] :
    regularTopology.EqualizerCondition
      (topCommGrpLightPresheaf A ⋙ CategoryTheory.forget (ModuleCat.{0} ℤ)) :=
  regularTopology.equalizerCondition_of_natIso (NatIso.ofComponents (fun S ↦
    (Additive.toMul (α := C(S.unop, A))).toIso) fun _ ↦ rfl : topCommGrpLightPresheaf A ⋙
      CategoryTheory.forget (ModuleCat.{0} ℤ) ≅
      ContinuousMap.yonedaPresheaf.{0, 0} LightProfinite.toTopCat.{0} A).symm
    (equalizerCondition_yonedaPresheaf LightProfinite.toTopCat.{0} A fun _ _ π he ↦
      Topology.IsQuotientMap.of_surjective_continuous
        ((LightProfinite.effectiveEpi_iff_surjective π).mp he) π.hom.hom.continuous)

/-- Light condensed abelian group `S ↦ Additive C(S, A)` for `A : Type`. -/
@[expose] def topCommGrpToLightCondAb (A : Type) [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] : LightCondAb :=
  have : PreservesFiniteProducts (topCommGrpLightPresheaf A ⋙
    CategoryTheory.forget (ModuleCat.{0} ℤ)) := topCommGrpLightPresheaf_preservesFiniteProducts A
  LightCondensed.ofSheafForgetLightProfinite (topCommGrpLightPresheaf A)
    (topCommGrpLightPresheaf_equalizerCondition A)

theorem topCommGrpToLightCondAb_obj_obj (A : Type) [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] (S : LightProfinite.{0}) :
    (topCommGrpToLightCondAb A).obj.obj ⟨S⟩ = ModuleCat.of ℤ (Additive C(S, A)) := rfl

@[simp] theorem topCommGrpToLightCondAb_obj_map_apply (A : Type) [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] {S T : LightProfinite.{0}} (φ : T ⟶ S) (g : Additive C(S, A)) :
    (topCommGrpToLightCondAb A).obj.map φ.op g =
      Additive.ofMul ((Additive.toMul g).comp φ.hom.hom) := rfl

/-- Functorial action of `topCommGrpToLightCondAb` on `f : A →ₜ* B`. -/
def topCommGrpMapToLightCondAb {A B : Type} [CommGroup A] [CommGroup B] [TopologicalSpace A]
    [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B] (f : A →ₜ* B) :
    topCommGrpToLightCondAb A ⟶ topCommGrpToLightCondAb B where
  hom :=
    { app := fun _ ↦ ModuleCat.ofHom <| topCommGrpIntLinear
        { toFun := fun g ↦ Additive.ofMul (f.toContinuousMap.comp (Additive.toMul g))
          map_zero' := Additive.toMul.injective (ContinuousMap.ext fun _ ↦ map_one f)
          map_add' := fun _ _ ↦ Additive.toMul.injective (ContinuousMap.ext fun _ ↦ map_mul f _ _) }
      naturality := fun _ _ _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl) }

@[simp] theorem topCommGrpMapToLightCondAb_app_apply {A B : Type} [CommGroup A] [CommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    (f : A →ₜ* B) (S : LightProfinite.{0}) (g : Additive C(S, A)) :
    (topCommGrpMapToLightCondAb f).hom.app ⟨S⟩ g =
      Additive.ofMul (f.toContinuousMap.comp (Additive.toMul g)) := by rfl

@[simp] theorem topCommGrpMapToLightCondAb_id (A : Type) [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] :
    topCommGrpMapToLightCondAb (ContinuousMonoidHom.id A) = 𝟙 (topCommGrpToLightCondAb A) :=
  Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
    Additive.toMul.injective <| ContinuousMap.ext fun _ ↦ rfl

@[simp] theorem topCommGrpMapToLightCondAb_comp {A B C : Type} [CommGroup A] [CommGroup B]
    [CommGroup C] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
    (f : A →ₜ* B) (g : B →ₜ* C) : topCommGrpMapToLightCondAb (g.comp f) =
      topCommGrpMapToLightCondAb f ≫ topCommGrpMapToLightCondAb g :=
  Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
    Additive.toMul.injective <| ContinuousMap.ext fun _ ↦ rfl
end TopCommGrpToCondensed

section CondContinuousHomToCircle

/-- Presheaf `S ↦ Additive (A →ₜ* C(S, Circle))` of continuous homomorphisms into `C(S, Circle)`. -/
@[expose] def condContinuousHomToCirclePresheaf (A : Type (u + 1)) [CommGroup A]
    [TopologicalSpace A] :
    CompHaus.{u}ᵒᵖ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} ℤ) where
  obj S := ModuleCat.of (ULift.{u + 1} ℤ) (Additive (A →ₜ* C(S.unop, Circle)))
  map {S _} φ := ModuleCat.ofHom <| topCommGrpULiftIntLinear
    { toFun := fun g ↦ Additive.ofMul
        { toFun := fun a ↦ (Additive.toMul g a).comp φ.unop.hom.hom
          map_one' := ContinuousMap.ext fun t ↦
            congrArg (fun k : C(S.unop, Circle) ↦ k (φ.unop t)) (map_one (Additive.toMul g))
          map_mul' := fun a₁ a₂ ↦ ContinuousMap.ext fun t ↦
            congrArg (fun k : C(S.unop, Circle) ↦ k (φ.unop t)) (map_mul (Additive.toMul g) a₁ a₂)
          continuous_toFun :=
            (ContinuousMap.continuous_precomp φ.unop.hom.hom).comp (Additive.toMul g).continuous }
      map_zero' := Additive.toMul.injective (ContinuousMonoidHom.ext fun _ ↦ rfl)
      map_add' := fun _ _ ↦ Additive.toMul.injective (ContinuousMonoidHom.ext fun _ ↦ rfl) }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Additive.toMul.injective
    (ContinuousMonoidHom.ext fun _ ↦ rfl))
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Additive.toMul.injective
    (ContinuousMonoidHom.ext fun _ ↦ rfl))

private lemma compHaus_coprod_jointly_surjective {n : ℕ} (S : Fin n → CompHaus.{u})
    (x : (∐ S : CompHaus.{u})) : ∃ (i : Fin n) (y : S i), (Limits.Sigma.ι S i) y = x := by
  let e : compHausToTop.obj (∐ S) ≅ TopCat.of (Σ i : Fin n, compHausToTop.obj (S i)) :=
    PreservesCoproduct.iso compHausToTop S ≪≫ TopCat.sigmaIsoSigma (fun i ↦ compHausToTop.obj (S i))
  let xTop : compHausToTop.obj (∐ S) := x
  rcases hxy : e.hom xTop with ⟨i, y⟩
  have hinv : e.inv ⟨i, y⟩ = xTop := by
    have h1 := ConcreteCategory.congr_hom e.hom_inv_id xTop
    rw [ConcreteCategory.comp_apply, hxy] at h1; exact h1
  refine ⟨i, y, ?_⟩; change (Limits.Sigma.ι S i) y = xTop; rw [← hinv]
  dsimp only [e, Iso.trans_inv]
  rw [ConcreteCategory.comp_apply,
    TopCat.sigmaIsoSigma_inv_apply (fun i ↦ compHausToTop.obj (S i)) i y,
    PreservesCoproduct.inv_hom, ← Limits.map_ι_comp_inv_sigmaComparison compHausToTop S i,
    ← ConcreteCategory.comp_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]; rfl

private lemma compHaus_coprod_circle_existsUnique {n : ℕ} (S : Fin n → CompHaus.{u})
    (f : ∀ i : Fin n, C(S i, Circle)) :
    ∃! g : C((∐ S : CompHaus.{u}), Circle),
      ∀ i : Fin n, g.comp (Limits.Sigma.ι S i).hom.hom = f i := by
  let e : compHausToTop.obj (∐ S) ≅ TopCat.of (Σ i : Fin n, compHausToTop.obj (S i)) :=
    PreservesCoproduct.iso compHausToTop S ≪≫ TopCat.sigmaIsoSigma (fun i ↦ compHausToTop.obj (S i))
  have hι : ∀ (i : Fin n) (y : S i), e.hom ((Limits.Sigma.ι S i) y) = ⟨i, y⟩ := fun i y ↦ by
    let y' : compHausToTop.obj (S i) := y
    have hinv : e.inv ⟨i, y'⟩ = (Limits.Sigma.ι S i) y := by
      dsimp only [e, Iso.trans_inv]
      rw [ConcreteCategory.comp_apply,
        TopCat.sigmaIsoSigma_inv_apply (fun j ↦ compHausToTop.obj (S j)) i y',
        PreservesCoproduct.inv_hom, ← Limits.map_ι_comp_inv_sigmaComparison compHausToTop S i,
        ← ConcreteCategory.comp_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]; rfl
    change e.hom ((Limits.Sigma.ι S i) y) = ⟨i, y'⟩; rw [← hinv]
    have h1 := ConcreteCategory.congr_hom e.inv_hom_id ⟨i, y'⟩
    rw [ConcreteCategory.comp_apply] at h1; exact h1
  let g₀ : C(TopCat.of (Σ i : Fin n, compHausToTop.obj (S i)), Circle) :=
    ⟨fun p ↦ f p.1 p.2, continuous_sigma fun i ↦ (f i).continuous⟩
  have hg₀ : ∀ i : Fin n, (g₀.comp e.hom.hom).comp (Limits.Sigma.ι S i).hom.hom = f i :=
    fun i ↦ ContinuousMap.ext fun y ↦ by
      change g₀ (e.hom ((Limits.Sigma.ι S i) y)) = f i y; rw [hι]; rfl
  refine ⟨g₀.comp e.hom.hom, hg₀, fun h hh ↦ ContinuousMap.ext fun z ↦ ?_⟩
  obtain ⟨i, y, rfl⟩ := compHaus_coprod_jointly_surjective S z
  exact (congrArg (fun k : C(S i, Circle) ↦ k y) (hh i)).trans
    (congrArg (fun k : C(S i, Circle) ↦ k y) (hg₀ i)).symm

/-- The presheaf `S ↦ Additive (A →ₜ* C(S, Circle))` preserves finite products. -/
theorem condContinuousHomToCircle_preservesFiniteProducts (A : Type (u + 1)) [CommGroup A]
    [TopologicalSpace A] :
    PreservesFiniteProducts (condContinuousHomToCirclePresheaf.{u} A ⋙
      CategoryTheory.forget (ModuleCat.{u + 1} (ULift.{u + 1} ℤ))) := by
  let F := condContinuousHomToCirclePresheaf.{u} A ⋙
    CategoryTheory.forget (ModuleCat.{u + 1} (ULift.{u + 1} ℤ))
  refine ⟨fun n ↦ ⟨fun {K} ↦ ?_⟩⟩
  let S : Fin n → CompHaus.{u} := fun i ↦ (K.obj ⟨i⟩).unop
  let isoK : K ≅ Discrete.functor (fun i ↦ op (S i)) := Discrete.natIso fun ⟨_⟩ ↦ Iso.refl _
  suffices h : PreservesLimit (Discrete.functor (fun i ↦ op (S i))) F from
    preservesLimit_of_iso_diagram F isoK.symm
  let c : Fan (fun i ↦ op (S i)) := Fan.mk (op (∐ S)) (fun i ↦ (Limits.Sigma.ι S i).op)
  have hc : IsLimit c := Fan.IsLimit.mk _ (fun s ↦ (Limits.Sigma.desc fun i ↦ (s.proj i).unop).op)
    (fun s i ↦ by dsimp [c]; rw [← op_comp, Limits.Sigma.ι_comp_desc]; rfl)
    (fun s m hm ↦ Quiver.Hom.unop_inj <| Limits.Sigma.hom_ext _ _ fun i ↦
      Quiver.Hom.op_inj (by simpa [c] using hm i))
  refine preservesLimit_of_preserves_limit_cone hc ((isLimitMapConeFanMkEquiv F _ _).symm ?_)
  have hlift : ∀ u : ∀ i : Fin n, F.obj (op (S i)),
      ∃! g : F.obj (op (∐ S)), ∀ i : Fin n, F.map (Limits.Sigma.ι S i).op g = u i := by
    intro u; let u' : ∀ i : Fin n, A →ₜ* C(S i, Circle) := fun i ↦ Additive.toMul (u i)
    have hcont (a : A) := compHaus_coprod_circle_existsUnique S (fun i ↦ u' i a)
    let gFun : A → C((∐ S : CompHaus.{u}), Circle) := fun a ↦ (hcont a).choose
    have hgSpec (a i) : (gFun a).comp (Limits.Sigma.ι S i).hom.hom = u' i a :=
      (hcont a).choose_spec.1 i
    have hgOne : gFun 1 = 1 := (hcont 1).unique (hgSpec 1) fun i ↦ by rw [map_one]; rfl
    have hgMul (a b : A) : gFun (a * b) = gFun a * gFun b :=
      (hcont (a * b)).unique (hgSpec (a * b)) fun i ↦ ContinuousMap.ext fun y ↦ by
        simp only [ContinuousMap.comp_apply, ContinuousMap.mul_apply,
          ← ContinuousMap.comp_apply (gFun a), ← ContinuousMap.comp_apply (gFun b), hgSpec, map_mul]
    have hgCont : Continuous gFun := by
      rw [ContinuousMap.continuous_compactOpen]; intro K₀ hK₀ U₀ hU₀
      let K_i : ∀ i : Fin n, Set (S i) := fun i ↦ (Limits.Sigma.ι S i).hom.hom ⁻¹' K₀
      have hKi_compact (i) : IsCompact (K_i i) :=
        (hK₀.isClosed.preimage (Limits.Sigma.ι S i).hom.hom.continuous).isCompact
      have heqSet : {a : A | Set.MapsTo (gFun a) K₀ U₀} =
          ⋂ i : Fin n, {a : A | Set.MapsTo (u' i a) (K_i i) U₀} := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.MapsTo]
        refine ⟨fun ha i y hy ↦ ?_, fun ha z hz ↦ ?_⟩
        · rw [← hgSpec a i, ContinuousMap.comp_apply]; exact ha hy
        · obtain ⟨i, y, rfl⟩ := compHaus_coprod_jointly_surjective S z
          have hmem := ha i hz; rw [← hgSpec a i] at hmem; exact hmem
      rw [heqSet]; exact isOpen_iInter_of_finite fun i ↦
        (ContinuousMap.isOpen_setOfPred_mapsTo (hKi_compact i) hU₀).preimage (u' i).continuous
    refine ⟨Additive.ofMul (ContinuousMonoidHom.mk
      { toFun := gFun, map_one' := hgOne, map_mul' := hgMul } hgCont), fun i ↦ ?_, fun h hh ↦ ?_⟩
    · apply Additive.toMul.injective; exact ContinuousMonoidHom.ext fun a ↦ hgSpec a i
    · apply Additive.toMul.injective; exact ContinuousMonoidHom.ext fun a ↦ (hcont a).unique
        (fun i ↦ congrArg (fun f : Additive (A →ₜ* C(S i, Circle)) ↦ Additive.toMul f a) (hh i))
        (hgSpec a)
  refine Fan.IsLimit.mk _ (fun s ↦ ↾fun x ↦ (hlift fun i ↦ s.proj i x).choose)
    (fun s j ↦ ?_) (fun s m hm ↦ ?_)
  · ext x; exact (hlift fun i ↦ s.proj i x).choose_spec.1 j
  · ext x; exact (hlift fun i ↦ s.proj i x).unique (fun i ↦ ConcreteCategory.congr_hom (hm i) x)
      (hlift fun i ↦ s.proj i x).choose_spec.1

/-- The presheaf `S ↦ Additive (A →ₜ* C(S, Circle))` satisfies `EqualizerCondition`. -/
theorem condContinuousHomToCircle_equalizerCondition (A : Type (u + 1)) [CommGroup A]
    [TopologicalSpace A] :
    regularTopology.EqualizerCondition (condContinuousHomToCirclePresheaf.{u} A ⋙
      CategoryTheory.forget (ModuleCat.{u + 1} (ULift.{u + 1} ℤ))) := by
  apply regularTopology.EqualizerCondition.mk; intro Z B π hπ _
  have hsurj : Function.Surjective π.hom.hom := ((CompHaus.effectiveEpi_tfae π).out 1 3).mp hπ
  have hquot := Topology.IsQuotientMap.of_surjective_continuous hsurj π.hom.hom.continuous
  refine ⟨fun g₁ g₂ hg ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · apply Additive.toMul.injective; apply ContinuousMonoidHom.ext; intro a
    apply ContinuousMap.ext; intro b; obtain ⟨z, rfl⟩ := hsurj b
    exact congrArg (fun f : Additive (A →ₜ* C(Z, Circle)) ↦ (Additive.toMul f a) z)
      (Subtype.ext_iff.mp hg)
  · let g' : A →ₜ* C(Z, Circle) := Additive.toMul g
    have hpull (a : A) : ⇑(g' a) ∘ ⇑(compHausToTop.map (pullback.fst π π)) =
        ⇑(g' a) ∘ ⇑(compHausToTop.map (pullback.snd π π)) := funext fun xy ↦ congrArg
      (fun f : Additive (A →ₜ* C((pullback π π : CompHaus.{u}), Circle)) ↦ (Additive.toMul f a) xy)
      hg
    have hfact (a : A) := factorsThrough_of_pullbackCondition compHausToTop.{u} Circle (hpull a)
    let hFun : A → C(B, Circle) := fun a ↦ hquot.lift (g' a) (hfact a)
    have hhSpec (a : A) : (hFun a).comp π.hom.hom = g' a := hquot.lift_comp (g' a) (hfact a)
    have hhOne : hFun 1 = 1 := ContinuousMap.ext fun b ↦ by
      obtain ⟨z, rfl⟩ := hsurj b; simpa using congrArg (fun f : C(Z, Circle) ↦ f z) (hhSpec 1)
    have hhMul (a₁ a₂ : A) : hFun (a₁ * a₂) = hFun a₁ * hFun a₂ := ContinuousMap.ext fun b ↦ by
      obtain ⟨z, rfl⟩ := hsurj b
      have h12 := congrArg (fun f : C(Z, Circle) ↦ f z) (hhSpec (a₁ * a₂))
      have h1 := congrArg (fun f : C(Z, Circle) ↦ f z) (hhSpec a₁)
      have h2 := congrArg (fun f : C(Z, Circle) ↦ f z) (hhSpec a₂)
      simp only [ContinuousMap.comp_apply] at h12 h1 h2
      rw [h12, map_mul, ContinuousMap.mul_apply, ContinuousMap.mul_apply, h1, h2]
    have hhCont : Continuous hFun := by
      rw [ContinuousMap.continuous_compactOpen]; intro K₀ hK₀ U₀ hU₀
      let K₁ : Set Z := π.hom.hom ⁻¹' K₀
      have hK₁ : IsCompact K₁ := (hK₀.isClosed.preimage π.hom.hom.continuous).isCompact
      have heqSet : {a : A | Set.MapsTo (hFun a) K₀ U₀} = {a : A | Set.MapsTo (g' a) K₁ U₀} := by
        ext a; simp only [Set.mem_ofPred_eq, Set.MapsTo, K₁, Set.mem_preimage]
        refine ⟨fun ha z hz ↦ ?_, fun ha b hb ↦ ?_⟩
        · have hz' := ha hz; rw [← ContinuousMap.comp_apply (hFun a), hhSpec a] at hz'; exact hz'
        · obtain ⟨z, rfl⟩ := hsurj b; have hz := ha hb; rw [← hhSpec a] at hz; exact hz
      rw [heqSet]; exact (ContinuousMap.isOpen_setOfPred_mapsTo hK₁ hU₀).preimage g'.continuous
    refine ⟨Additive.ofMul (ContinuousMonoidHom.mk
      { toFun := hFun, map_one' := hhOne, map_mul' := hhMul } hhCont), ?_⟩
    apply Subtype.ext; apply Additive.toMul.injective; exact ContinuousMonoidHom.ext hhSpec

/-- Condensed abelian group `S ↦ Additive (A →ₜ* C(S, Circle))`. -/
@[expose] def condContinuousHomToCircle (A : Type (u + 1)) [CommGroup A] [TopologicalSpace A] :
    CondensedAb.{u} :=
  have : PreservesFiniteProducts (condContinuousHomToCirclePresheaf.{u} A ⋙
      CategoryTheory.forget (ModuleCat.{u + 1} (ULift.{u + 1} ℤ))) :=
    condContinuousHomToCircle_preservesFiniteProducts A
  Condensed.ofSheafForgetCompHaus (condContinuousHomToCirclePresheaf.{u} A)
    (condContinuousHomToCircle_equalizerCondition A)

theorem condContinuousHomToCircle_obj_obj (A : Type (u + 1)) [CommGroup A]
    [TopologicalSpace A] (S : CompHaus.{u}) :
    (condContinuousHomToCircle.{u} A).obj.obj ⟨S⟩ =
      ModuleCat.of (ULift.{u + 1} ℤ) (Additive (A →ₜ* C(S, Circle))) := rfl

@[simp] theorem condContinuousHomToCircle_obj_map_apply (A : Type (u + 1)) [CommGroup A]
    [TopologicalSpace A] {S T : CompHaus.{u}} (φ : T ⟶ S)
    (g : Additive (A →ₜ* C(S, Circle))) (a : A) (t : T) :
    (Additive.toMul (α := A →ₜ* C(T, Circle))
      ((condContinuousHomToCircle.{u} A).obj.map φ.op g) a) t = (Additive.toMul g a) (φ t) := rfl

end CondContinuousHomToCircle

section LocallyCompactPontryagin

private def pontryaginSectionEquiv {A : Type*} [CommGroup A] [TopologicalSpace A]
    [LocallyCompactSpace A] {S : Type*} [TopologicalSpace S]
    [LocallyCompactSpace S] : Additive C(S, PontryaginDual A) ≃+ Additive (A →ₜ* C(S, Circle)) where
  toFun f := Additive.ofMul
    { toFun := fun a ↦
        { toFun := fun s ↦ (Additive.toMul f s) a
          continuous_toFun := (continuous_eval_const (F := C(A, Circle)) a).comp
            ((ContinuousMonoidHom.isInducing_toContinuousMap A Circle).continuous.comp
              (Additive.toMul f).continuous) }
      map_one' := ContinuousMap.ext fun s ↦ map_one (Additive.toMul f s)
      map_mul' := fun a₁ a₂ ↦ ContinuousMap.ext fun s ↦ map_mul (Additive.toMul f s) a₁ a₂
      continuous_toFun := by
        apply ContinuousMap.continuous_of_continuous_uncurry
        let f' : C(S, C(A, Circle)) :=
          ⟨fun s ↦ ((Additive.toMul f s : A →ₜ* Circle) : C(A, Circle)),
           (ContinuousMonoidHom.isInducing_toContinuousMap A Circle).continuous.comp
             (Additive.toMul f).continuous⟩
        exact (ContinuousMap.continuous_uncurry_of_continuous f').comp continuous_swap }
  invFun g := Additive.ofMul
    { toFun := fun s ↦ ContinuousMonoidHom.mk
        { toFun := fun a ↦ (Additive.toMul g a) s
          map_one' := congrArg (fun h : C(S, Circle) ↦ h s) (map_one (Additive.toMul g))
          map_mul' := fun a₁ a₂ ↦
            congrArg (fun h : C(S, Circle) ↦ h s) (map_mul (Additive.toMul g) a₁ a₂) }
        ((continuous_eval_const (F := C(S, Circle)) s).comp (Additive.toMul g).continuous)
      continuous_toFun := by
        apply ContinuousMonoidHom.continuous_of_continuous_uncurry
        exact (ContinuousMap.continuous_uncurry_of_continuous
          (Additive.toMul g).toContinuousMap).comp continuous_swap }
  left_inv _ := Additive.toMul.injective <| ContinuousMap.ext fun _ ↦
    ContinuousMonoidHom.ext fun _ ↦ rfl
  right_inv _ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    ContinuousMap.ext fun _ ↦ rfl
  map_add' _ _ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    ContinuousMap.ext fun _ ↦ rfl

/-- Canonical currying isomorphism `topCommGrpToCondensedAb (PontryaginDual A) ≅
condContinuousHomToCircle A` for any locally compact topological abelian group `A`. -/
def locallyCompactAbelianPontryaginIso (A : Type (u + 1)) [CommGroup A]
    [TopologicalSpace A] [LocallyCompactSpace A] :
    topCommGrpToCondensedAb.{u} (PontryaginDual A) ≅ condContinuousHomToCircle.{u} A :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso <| NatIso.ofComponents (fun S : CompHaus.{u}ᵒᵖ ↦
    { hom := ModuleCat.ofHom <| topCommGrpULiftIntLinear
        (pontryaginSectionEquiv (A := A) (S := S.unop)).toAddMonoidHom
      inv := ModuleCat.ofHom <| topCommGrpULiftIntLinear
        (pontryaginSectionEquiv (A := A) (S := S.unop)).symm.toAddMonoidHom
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun f ↦
        (pontryaginSectionEquiv (A := A) (S := S.unop)).left_inv f)
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun g ↦
        (pontryaginSectionEquiv (A := A) (S := S.unop)).right_inv g) })
    fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Additive.toMul.injective
      (ContinuousMonoidHom.ext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl))

/-- Nonemptiness of the currying isomorphism `topCommGrpToCondensedAb (PontryaginDual A) ≅
condContinuousHomToCircle A` for any locally compact topological abelian group `A`. -/
theorem locallyCompactAbelian_pontryaginInternalHom_iso (A : Type (u + 1)) [CommGroup A]
    [TopologicalSpace A] [LocallyCompactSpace A] :
    Nonempty (topCommGrpToCondensedAb.{u} (PontryaginDual A) ≅ condContinuousHomToCircle.{u} A) :=
  ⟨locallyCompactAbelianPontryaginIso.{u} A⟩

@[simp] theorem locallyCompactAbelianPontryaginIso_hom_apply (A : Type (u + 1)) [CommGroup A]
    [TopologicalSpace A] [LocallyCompactSpace A]
    (S : CompHaus.{u}) (f : Additive C(S, PontryaginDual A)) (a : A) (s : S) :
    (Additive.toMul (α := A →ₜ* C(S, Circle))
      ((locallyCompactAbelianPontryaginIso.{u} A).hom.hom.app ⟨S⟩ f) a) s =
      (Additive.toMul f s) a := by rfl

@[simp] theorem locallyCompactAbelianPontryaginIso_inv_apply (A : Type (u + 1)) [CommGroup A]
    [TopologicalSpace A] [LocallyCompactSpace A]
    (S : CompHaus.{u}) (g : Additive (A →ₜ* C(S, Circle))) (s : S) (a : A) :
    (Additive.toMul (α := C(S, PontryaginDual A))
      ((locallyCompactAbelianPontryaginIso.{u} A).inv.hom.app ⟨S⟩ g) s) a =
      (Additive.toMul g a) s := by rfl

end LocallyCompactPontryagin

section DiscreteAndCompactPontryagin

private def freePUnitIsoUnit :
    (LightCondensed.free ℤ).obj (LightProfinite.of PUnit.{1}).toCondensed ≅ 𝟙_ LightCondAb :=
  let t : LightProfinite.of PUnit.{1} ≅ 𝟙_ LightProfinite.{0} :=
    LightProfinite.isTerminalPUnit.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  (LightCondensed.free ℤ).mapIso (lightProfiniteToLightCondSet.mapIso t) ≪≫
    (LightCondensed.free ℤ).mapIso (Functor.Monoidal.εIso lightProfiniteToLightCondSet).symm ≪≫
    (Functor.Monoidal.εIso (LightCondensed.free ℤ)).symm

private def freePUnitTensorIso (S : LightProfinite.{0}) :
    (LightCondensed.free ℤ).obj S.toCondensed ⊗
        (LightCondensed.free ℤ).obj (LightProfinite.of PUnit.{1}).toCondensed ≅
      (LightCondensed.free ℤ).obj S.toCondensed :=
  whiskerLeftIso ((LightCondensed.free ℤ).obj S.toCondensed) freePUnitIsoUnit ≪≫
    (ρ_ ((LightCondensed.free ℤ).obj S.toCondensed))

private def lightFreeAdjAddEquiv (S : LightProfinite.{0}) (X : LightCondAb) :
    ((LightCondensed.free ℤ).obj S.toCondensed ⟶ X) ≃+ X.obj.obj ⟨S⟩ where
  toEquiv := lightFreeAdjEquiv S X
  map_add' := lightFreeAdjEquiv_add S X

private def lightDiscreteAdjAddEquiv (A : Type) [AddCommGroup A] (X : LightCondAb) :
    ((LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ A) ⟶ X) ≃+
      (A →+ (LightCondensed.underlying (ModuleCat ℤ)).obj X) where
  toFun f := (((LightCondMod.LocallyConstant.adjunction ℤ).homEquiv
    (ModuleCat.of ℤ A) X f).hom).toAddMonoidHom
  invFun φ := ((LightCondMod.LocallyConstant.adjunction ℤ).homEquiv (ModuleCat.of ℤ A) X).symm
    (ModuleCat.ofHom (topCommGrpIntLinear φ))
  left_inv f := by
    apply ((LightCondMod.LocallyConstant.adjunction ℤ).homEquiv (ModuleCat.of ℤ A) X).injective
    dsimp only; erw [Equiv.apply_symm_apply]; exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  right_inv φ := AddMonoidHom.ext fun x ↦ by
    change (((LightCondMod.LocallyConstant.adjunction ℤ).homEquiv (ModuleCat.of ℤ A) X)
      (((LightCondMod.LocallyConstant.adjunction ℤ).homEquiv (ModuleCat.of ℤ A) X).symm
        (ModuleCat.ofHom (topCommGrpIntLinear φ)))).hom x = φ x
    erw [Equiv.apply_symm_apply]; rfl
  map_add' f₁ f₂ := AddMonoidHom.ext fun _ ↦ by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    have hmap : (LightCondensed.underlying (ModuleCat ℤ)).map (f₁ + f₂) =
        (LightCondensed.underlying (ModuleCat ℤ)).map f₁ +
          (LightCondensed.underlying (ModuleCat ℤ)).map f₂ := rfl
    rw [hmap, Preadditive.comp_add]; rfl

private def lightSectionProbeToCircle (S : LightProfinite.{0}) :
    ((ihom ((LightCondensed.free ℤ).obj S.toCondensed)).obj
        (topCommGrpToLightCondAb Circle)).obj.obj ⟨LightProfinite.of PUnit.{1}⟩ ≃+
      (topCommGrpToLightCondAb Circle).obj.obj ⟨S⟩ :=
  let step2 : ((LightCondensed.free ℤ).obj S.toCondensed ⊗
      (LightCondensed.free ℤ).obj (LightProfinite.of PUnit.{1}).toCondensed ⟶
        topCommGrpToLightCondAb Circle) ≃+
      ((LightCondensed.free ℤ).obj S.toCondensed ⟶ topCommGrpToLightCondAb Circle) :=
    { toFun := fun h ↦ (freePUnitTensorIso S).inv ≫ h
      invFun := fun k ↦ (freePUnitTensorIso S).hom ≫ k
      left_inv := fun _ ↦ by simp [← Category.assoc]
      right_inv := fun _ ↦ by simp [← Category.assoc]
      map_add' := fun _ _ ↦ by simp }
  ((lightCondIhomProbeAddEquiv _ _ (LightProfinite.of PUnit.{1})).trans step2).trans
    (lightFreeAdjAddEquiv S (topCommGrpToLightCondAb Circle))

private lemma lightSectionProbeToCircle_natural {S S' : LightProfinite.{0}} (π : S' ⟶ S)
    (y : ((ihom ((LightCondensed.free ℤ).obj S.toCondensed)).obj
      (topCommGrpToLightCondAb Circle)).obj.obj ⟨LightProfinite.of PUnit.{1}⟩) :
    lightSectionProbeToCircle S' (((MonoidalClosed.pre ((LightCondensed.free ℤ).map
      (lightProfiniteToLightCondSet.map π))).app (topCommGrpToLightCondAb Circle)).hom.app
        ⟨LightProfinite.of PUnit.{1}⟩ y) =
      (topCommGrpToLightCondAb Circle).obj.map π.op (lightSectionProbeToCircle S y) := by
  dsimp only [lightSectionProbeToCircle, AddEquiv.trans_apply, AddEquiv.coe_mk,
    Equiv.coe_fn_mk, lightCondIhomProbeAddEquiv_apply, lightFreeAdjAddEquiv]
  erw [lightCondIhomProbeEquiv_natural_middle]; dsimp only [freePUnitTensorIso, Iso.trans_inv]
  rw [whiskerLeftIso_inv, Category.assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]
  erw [lightFreeAdjEquiv_comp_left π (topCommGrpToLightCondAb Circle)]; rfl

private def addMonoidHomToContinuousMonoidHomEquiv (A : Type) [CommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] (S : LightProfinite.{0}) :
    (Additive A →+ Additive C(S, Circle)) ≃+ Additive (A →ₜ* C(S, Circle)) where
  toFun φ := Additive.ofMul
    { toFun := fun a ↦ Additive.toMul (φ (Additive.ofMul a)), map_one' := φ.map_zero
      map_mul' := fun a₁ a₂ ↦ φ.map_add (Additive.ofMul a₁) (Additive.ofMul a₂)
      continuous_toFun := continuous_of_discreteTopology }
  invFun ψ :=
    { toFun := fun a ↦ Additive.ofMul ((Additive.toMul ψ) (Additive.toMul a))
      map_zero' := map_one (Additive.toMul ψ)
      map_add' := fun a₁ a₂ ↦ map_mul (Additive.toMul ψ) (Additive.toMul a₁) (Additive.toMul a₂) }
  left_inv _ := AddMonoidHom.ext fun _ ↦ rfl
  right_inv _ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦ rfl
  map_add' _ _ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦ rfl

private def addMonoidHomPostcompEquiv (A : Type) [AddCommGroup A] {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] (e : G ≃+ H) : (A →+ G) ≃+ (A →+ H) where
  toFun φ := e.toAddMonoidHom.comp φ; invFun ψ := e.symm.toAddMonoidHom.comp ψ
  left_inv φ := AddMonoidHom.ext fun a ↦ e.left_inv (φ a)
  right_inv ψ := AddMonoidHom.ext fun a ↦ e.right_inv (ψ a)
  map_add' φ₁ φ₂ := AddMonoidHom.ext fun a ↦ map_add e (φ₁ a) (φ₂ a)

private def lightCircleSectionEquiv (S : LightProfinite.{0}) :
    (topCommGrpToLightCondAb Circle).obj.obj ⟨S⟩ ≃+ Additive C(S, Circle) := AddEquiv.refl _

private def lightDiscretePontryaginSectionEquiv (A : Type) [CommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] (S : LightProfinite.{0}) :
    ((ihom ((LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ (Additive A)))).obj
        (topCommGrpToLightCondAb Circle)).obj.obj ⟨S⟩ ≃+ Additive C(S, PontryaginDual A) :=
  let M : LightCondAb := (LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ (Additive A))
  let C_cond : LightCondAb := topCommGrpToLightCondAb Circle
  (((((lightCondIhomProbeAddEquiv M C_cond S).trans
    (lightCondTensorHomAddEquiv M ((LightCondensed.free ℤ).obj S.toCondensed) C_cond)).trans
    (lightDiscreteAdjAddEquiv (Additive A)
      ((ihom ((LightCondensed.free ℤ).obj S.toCondensed)).obj C_cond))).trans
    (addMonoidHomPostcompEquiv (Additive A)
      ((lightSectionProbeToCircle S).trans (lightCircleSectionEquiv S)))).trans
    (addMonoidHomToContinuousMonoidHomEquiv A S)).trans pontryaginSectionEquiv.symm

private lemma lightDiscretePontryaginSectionEquiv_natural (A : Type) [CommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] {S S' : LightProfinite.{0}} (π : S' ⟶ S)
    (x : ((ihom ((LightCondMod.LocallyConstant.functor ℤ).obj
      (ModuleCat.of ℤ (Additive A)))).obj (topCommGrpToLightCondAb Circle)).obj.obj ⟨S⟩) :
    lightDiscretePontryaginSectionEquiv A S' ((((ihom ((LightCondMod.LocallyConstant.functor ℤ).obj
      (ModuleCat.of ℤ (Additive A)))).obj (topCommGrpToLightCondAb Circle)).obj.map π.op) x) =
      (topCommGrpToLightCondAb (PontryaginDual A)).obj.map π.op
        (lightDiscretePontryaginSectionEquiv A S x) := by
  have hx' : lightCondTensorHomEquiv _ _ _ (lightCondIhomProbeEquiv _ _ S'
      ((((ihom ((LightCondMod.LocallyConstant.functor ℤ).obj
        (ModuleCat.of ℤ (Additive A)))).obj (topCommGrpToLightCondAb Circle)).obj.map π.op) x)) =
      lightCondTensorHomEquiv _ _ _ (lightCondIhomProbeEquiv _ _ S x) ≫
        (MonoidalClosed.pre ((LightCondensed.free ℤ).map
          (lightProfiniteToLightCondSet.map π))).app (topCommGrpToLightCondAb Circle) := by
    rw [lightCondIhomProbeEquiv_natural_left, lightCondTensorHomEquiv_natural_middle]
  have h1 : lightDiscreteAdjAddEquiv (Additive A) _
        (lightCondTensorHomEquiv _ _ _ (lightCondIhomProbeEquiv _ _ S x) ≫
          (MonoidalClosed.pre ((LightCondensed.free ℤ).map
            (lightProfiniteToLightCondSet.map π))).app (topCommGrpToLightCondAb Circle)) =
      ((((MonoidalClosed.pre ((LightCondensed.free ℤ).map
        (lightProfiniteToLightCondSet.map π))).app (topCommGrpToLightCondAb Circle)).hom.app
          ⟨LightProfinite.of PUnit.{1}⟩).hom.toAddMonoidHom).comp
        (lightDiscreteAdjAddEquiv (Additive A) _
          (lightCondTensorHomEquiv _ _ _ (lightCondIhomProbeEquiv _ _ S x))) := by
    apply AddMonoidHom.ext; intro a; dsimp only [lightDiscreteAdjAddEquiv, AddEquiv.coe_mk,
      Equiv.coe_fn_mk, AddMonoidHom.coe_comp, Function.comp_apply]
    rw [Adjunction.homEquiv_naturality_right]; rfl
  dsimp only [lightDiscretePontryaginSectionEquiv, AddEquiv.trans_apply,
    lightCondIhomProbeAddEquiv_apply, lightCondTensorHomAddEquiv_apply]
  erw [hx', h1]; apply Additive.toMul.injective; apply ContinuousMap.ext; intro s'
  apply ContinuousMonoidHom.ext; intro a; dsimp only [pontryaginSectionEquiv, AddEquiv.coe_mk,
    Equiv.coe_fn_mk, addMonoidHomToContinuousMonoidHomEquiv, addMonoidHomPostcompEquiv,
    AddMonoidHom.coe_comp, Function.comp_apply, lightCircleSectionEquiv, AddEquiv.refl_apply]
  exact congrArg (fun f : (topCommGrpToLightCondAb Circle).obj.obj ⟨S'⟩ ↦
      (Additive.toMul (α := C(S', Circle)) f) s') (lightSectionProbeToCircle_natural π _)

/-- Isomorphism identifying the light condensed internal Hom from discrete `A` to `Circle` with
`topCommGrpToLightCondAb (PontryaginDual A)`. -/
def discretePontryaginLightIhomIso (A : Type) [CommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] :
    (ihom ((LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ (Additive A)))).obj
        (topCommGrpToLightCondAb Circle) ≅ topCommGrpToLightCondAb (PontryaginDual A) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso <| NatIso.ofComponents
    (fun S : LightProfinite.{0}ᵒᵖ ↦
      { hom := ModuleCat.ofHom <| topCommGrpIntLinear
          (lightDiscretePontryaginSectionEquiv A S.unop).toAddMonoidHom
        inv := ModuleCat.ofHom <| topCommGrpIntLinear
          (lightDiscretePontryaginSectionEquiv A S.unop).symm.toAddMonoidHom
        hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x ↦
          (lightDiscretePontryaginSectionEquiv A S.unop).left_inv x)
        inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun y ↦
          (lightDiscretePontryaginSectionEquiv A S.unop).right_inv y) })
    fun { _ _ } π ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
      lightDiscretePontryaginSectionEquiv_natural A π.unop x)

/-- For discrete `A`, `PontryaginDual A` is compact and `topCommGrpToLightCondAb` of it is
isomorphic to the light condensed internal Hom from discrete `A` to `Circle`. -/
theorem discretePontryagin_compactDual (A : Type) [CommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] : CompactSpace (PontryaginDual A) ∧
      Nonempty ((ihom ((LightCondMod.LocallyConstant.functor ℤ).obj
          (ModuleCat.of ℤ (Additive A)))).obj (topCommGrpToLightCondAb Circle) ≅
        topCommGrpToLightCondAb (PontryaginDual A)) :=
  ⟨inferInstance, ⟨discretePontryaginLightIhomIso A⟩⟩

/-- Explicit isomorphism identifying `topCommGrpToCondensedAb (PontryaginDual K)` for compact
`K` with the discrete condensed abelian group on `PontryaginDual K`. -/
def compactPontryaginDiscreteIso (K : Type (u + 1)) [CommGroup K] [TopologicalSpace K]
    [CompactSpace K] :
    topCommGrpToCondensedAb.{u} (PontryaginDual K) ≅
      (CondensedMod.LocallyConstant.functor (ULift.{u + 1} ℤ)).obj
        (ModuleCat.of (ULift.{u + 1} ℤ) (Additive (PontryaginDual K))) :=
  have : DiscreteTopology (PontryaginDual K) := inferInstance
  (fullyFaithfulSheafToPresheaf _ _).preimageIso <| NatIso.ofComponents (fun S : CompHaus.{u}ᵒᵖ ↦
    { hom := ModuleCat.ofHom <| topCommGrpULiftIntLinear
        { toFun := fun f : Additive C(S.unop, PontryaginDual K) ↦
            ({ toFun := fun s ↦ Additive.ofMul ((Additive.toMul f) s)
               isLocallyConstant :=
                 (IsLocallyConstant.iff_continuous _).mpr (Additive.toMul f).continuous } :
              LocallyConstant S.unop
                (ModuleCat.of (ULift.{u + 1} ℤ) (Additive (PontryaginDual K))))
          map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      inv := ModuleCat.ofHom <| topCommGrpULiftIntLinear
        { toFun := fun g : LocallyConstant S.unop
              (ModuleCat.of (ULift.{u + 1} ℤ) (Additive (PontryaginDual K))) ↦
            (Additive.ofMul ⟨fun s ↦ Additive.toMul (g s), g.continuous⟩ :
              Additive C(S.unop, PontryaginDual K))
          map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ ↦
        Additive.toMul.injective (ContinuousMap.ext fun _ ↦ rfl))
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ LocallyConstant.ext fun _ ↦ rfl) })
    fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ LocallyConstant.ext fun _ ↦ rfl)

@[simp] theorem compactPontryaginDiscreteIso_hom_apply (K : Type (u + 1)) [CommGroup K]
    [TopologicalSpace K] [CompactSpace K]
    (S : CompHaus.{u}) (f : Additive C(S, PontryaginDual K)) (s : S) :
    (DFunLike.coe (F := LocallyConstant S (Additive (PontryaginDual K)))
      ((compactPontryaginDiscreteIso.{u} K).hom.hom.app ⟨S⟩ f)) s =
      Additive.ofMul ((Additive.toMul f) s) := by rfl

@[simp] theorem compactPontryaginDiscreteIso_inv_apply (K : Type (u + 1)) [CommGroup K]
    [TopologicalSpace K] [CompactSpace K]
    (S : CompHaus.{u})
    (g : LocallyConstant S (ModuleCat.of (ULift.{u + 1} ℤ) (Additive (PontryaginDual K))))
    (s : S) :
    (Additive.toMul (α := C(S, PontryaginDual K))
      ((compactPontryaginDiscreteIso.{u} K).inv.hom.app ⟨S⟩ g)) s = Additive.toMul (g s) := by rfl

/-- For compact `K`, `PontryaginDual K` is discrete and `topCommGrpToCondensedAb` on
`PontryaginDual K` is discrete and isomorphic to `(CondensedMod.LocallyConstant.functor _).obj`. -/
theorem compactPontryagin_iso_discrete (K : Type (u + 1)) [CommGroup K] [TopologicalSpace K]
    [CompactSpace K] :
    DiscreteTopology (PontryaginDual K) ∧
      Condensed.IsDiscrete (topCommGrpToCondensedAb.{u} (PontryaginDual K)) ∧
      Nonempty (topCommGrpToCondensedAb.{u} (PontryaginDual K) ≅
        (CondensedMod.LocallyConstant.functor (ULift.{u + 1} ℤ)).obj
          (ModuleCat.of (ULift.{u + 1} ℤ) (Additive (PontryaginDual K)))) := by
  refine ⟨inferInstance, ?_, ⟨compactPontryaginDiscreteIso.{u} K⟩⟩
  rw [((CondensedMod.isDiscrete_tfae (ULift.{u + 1} ℤ)
    (topCommGrpToCondensedAb.{u} (PontryaginDual K))).out 1 4 :)]
  exact ⟨ModuleCat.of (ULift.{u + 1} ℤ) (Additive (PontryaginDual K)),
    ⟨(compactPontryaginDiscreteIso.{u} K).symm⟩⟩

end DiscreteAndCompactPontryagin

section PontryaginWitnesses

private def nontrivialIntChar : PontryaginDual (Multiplicative ℤ) where
  toFun n := (Circle.exp 1) ^ (Multiplicative.toAdd n)
  map_one' := by simp
  map_mul' a b := by simp only [toAdd_mul, zpow_add]
  continuous_toFun := continuous_of_discreteTopology

private lemma nontrivialIntChar_ne_one : nontrivialIntChar ≠ 1 := by
  intro h
  have h1 : nontrivialIntChar (Multiplicative.ofAdd (1 : ℤ)) = 1 :=
    congrArg (fun f : PontryaginDual (Multiplicative ℤ) ↦ f (Multiplicative.ofAdd (1 : ℤ))) h
  change Circle.exp 1 ^ (1 : ℤ) = 1 at h1; rw [zpow_one, Circle.exp_eq_one] at h1
  obtain ⟨m, hm⟩ := h1; have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rcases le_or_gt m 0 with hm0 | hm1
  · have hpi0 : 0 ≤ 2 * Real.pi := by positivity
    have := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hm0) hpi0; linarith
  · have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have := le_mul_of_one_le_left (by positivity : 0 ≤ 2 * Real.pi) hm1'; linarith

/-- Non-vacuity witness on `Multiplicative ℤ`. -/
private theorem condensedAb_intDual_nontrivial_witness :
    DiscreteTopology (Multiplicative ℤ) ∧ CompactSpace (PontryaginDual (Multiplicative ℤ)) ∧
    ¬ IsZero (topCommGrpToLightCondAb (PontryaginDual (Multiplicative ℤ))) ∧
    Nonempty ((ihom ((LightCondMod.LocallyConstant.functor ℤ).obj
        (ModuleCat.of ℤ (Additive (Multiplicative ℤ))))).obj (topCommGrpToLightCondAb Circle) ≅
      topCommGrpToLightCondAb (PontryaginDual (Multiplicative ℤ))) := by
  refine ⟨inferInstance, inferInstance, ?_, ⟨discretePontryaginLightIhomIso (Multiplicative ℤ)⟩⟩
  intro hz
  let S₀ : LightProfinite.{0} := LightProfinite.of PUnit.{1}
  let c : Additive C(S₀, PontryaginDual (Multiplicative ℤ)) :=
    Additive.ofMul (ContinuousMap.const S₀ nontrivialIntChar)
  have heq : c = 0 := congrArg (fun f : topCommGrpToLightCondAb (PontryaginDual (Multiplicative ℤ))
      ⟶ topCommGrpToLightCondAb (PontryaginDual (Multiplicative ℤ)) ↦ f.hom.app ⟨S₀⟩ c)
    (hz.eq_of_src (𝟙 _) 0)
  exact nontrivialIntChar_ne_one (congrArg
    (fun f : Additive C(S₀, PontryaginDual (Multiplicative ℤ)) ↦ Additive.toMul f PUnit.unit) heq)

/-- Non-vacuity witness on `Circle`. -/
private theorem condensedAb_circleDual_nontrivial_witness :
    CompactSpace Circle ∧ DiscreteTopology (PontryaginDual (ULift.{u + 1} Circle)) ∧
    Condensed.IsDiscrete (topCommGrpToCondensedAb.{u} (PontryaginDual (ULift.{u + 1} Circle))) ∧
    ¬ IsZero (topCommGrpToCondensedAb.{u} (PontryaginDual (ULift.{u + 1} Circle))) ∧
    Nonempty (topCommGrpToCondensedAb.{u} (PontryaginDual (ULift.{u + 1} Circle)) ≅
      condContinuousHomToCircle.{u} (ULift.{u + 1} Circle)) := by
  have : T2Space (ULift.{u + 1} Circle) := (Homeomorph.ulift.{u + 1} (X := Circle)).symm.t2Space
  have : LocallyCompactSpace (ULift.{u + 1} Circle) :=
    (Homeomorph.ulift.{u + 1} (X := Circle)).locallyCompactSpace_iff.mpr inferInstance
  refine ⟨inferInstance, inferInstance,
    (compactPontryagin_iso_discrete.{u} (ULift.{u + 1} Circle)).2.1, ?_,
    ⟨locallyCompactAbelianPontryaginIso.{u} (ULift.{u + 1} Circle)⟩⟩
  intro hz; let S₀ : CompHaus.{u} := CompHaus.of PUnit.{u + 1}
  let idChar : PontryaginDual (ULift.{u + 1} Circle) := ContinuousMonoidHom.mk
    { toFun := fun z ↦ z.down, map_one' := rfl, map_mul' := fun _ _ ↦ rfl } continuous_uliftDown
  let c : Additive C(S₀, PontryaginDual (ULift.{u + 1} Circle)) :=
    Additive.ofMul (ContinuousMap.const S₀ idChar)
  have heq : c = 0 := congrArg (fun f : topCommGrpToCondensedAb.{u}
      (PontryaginDual (ULift.{u + 1} Circle)) ⟶ topCommGrpToCondensedAb.{u}
      (PontryaginDual (ULift.{u + 1} Circle)) ↦ f.hom.app ⟨S₀⟩ c) (hz.eq_of_src (𝟙 _) 0)
  have hid : idChar = 1 := congrArg (fun f : Additive C(S₀, PontryaginDual (ULift.{u + 1} Circle)) ↦
    Additive.toMul f PUnit.unit) heq
  exact Circle.neg_ne_self (1 : Circle)
    (congrArg (fun f : PontryaginDual (ULift.{u + 1} Circle) ↦ f (ULift.up (-1 : Circle))) hid)

end PontryaginWitnesses

end

end PaperLib.Condensed.AbelianHuberAnalytic
