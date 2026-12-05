module

public import PaperLib.AlgebraicGeometry.TangentPositivity.EndomorphismSplit
public import PaperLib.AlgebraicGeometry.LineBundle.SymmetricPower.ProjectiveBundle
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections

/-!
# Prerequisites for Projective Bundle Splitting

This module establishes basic results on fixed-rank vector bundles, the projection formula, and
projective bundles:

* `AlgebraicGeometry.exists_lineSum_iso_of_rank_one`: every fixed-rank-$1$ vector bundle is
  isomorphic to `FixedRank.lineSum M 1` for some invertible sheaf `M`.
* `AlgebraicGeometry.isIso_projectionFormulaMap` and `AlgebraicGeometry.projectionFormulaIso`:
  the projection formula `(π_* F) ⊗ M ≅ π_* (F ⊗ π^* M)` for a quasi-coherent module `F` and an
  invertible sheaf `M` along a quasi-compact, quasi-separated morphism `π`.
* `AlgebraicGeometry.pushforwardProjectiveBundleTwistingOneIso`: the canonical isomorphism
  `G ≅ (π_G)_* 𝒪_{ℙ_Y(G)}(1)` for a fixed-rank vector bundle `G` of rank `r ≥ 2`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

section RankOne

/-- Every fixed-rank-$1$ vector bundle is isomorphic to `FixedRank.lineSum M 1` for some
invertible sheaf `M`. -/
theorem exists_lineSum_iso_of_rank_one {X : Scheme.{u}} (E : FixedRank X 1) :
    ∃ M : InvertibleSheaf X, Nonempty (E ≅ FixedRank.lineSum M 1) := by
  have hrank : ∀ p : X, E.obj.rank p = 1 := fun p ↦ E.rank_apply p
  have hinv : SheafOfModules.isInvertible X E.obj.obj :=
    (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one E.obj).2 hrank
  let M : InvertibleSheaf X := ⟨E.obj.obj, hinv⟩
  refine ⟨M, ⟨ObjectProperty.isoMk _ (ObjectProperty.isoMk _ ?_) ≪≫
    (FixedRank.lineSumOneIso M).symm⟩⟩
  rw [InvertibleSheaf.toFixedRankOne_obj_obj]
  exact Iso.refl _

end RankOne

section ProjectionFormula

/-- Canonical morphism from `(π_* F) ⊗ M` to `π_* (F ⊗ π^* M)` in `X.Modules`. -/
@[expose] noncomputable def projectionFormulaMap {P X : Scheme.{u}} (π : P ⟶ X)
    (F : P.Modules) (M : X.Modules) :
    (Scheme.Modules.pushforward π).obj F ⊗ M ⟶
      (Scheme.Modules.pushforward π).obj (F ⊗ (Scheme.Modules.pullback π).obj M) :=
  ((Scheme.Modules.pushforward π).obj F ◁
      (Scheme.Modules.pullbackPushforwardAdjunction π).unit.app M) ≫
    Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) F
      ((Scheme.Modules.pullback π).obj M)

/-- Definitional unfolding of `projectionFormulaMap`. -/
lemma projectionFormulaMap_def {P X : Scheme.{u}} (π : P ⟶ X)
    (F : P.Modules) (M : X.Modules) :
    projectionFormulaMap π F M =
      ((Scheme.Modules.pushforward π).obj F ◁
          (Scheme.Modules.pullbackPushforwardAdjunction π).unit.app M) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) F
          ((Scheme.Modules.pullback π).obj M) := rfl

/-- For `M = 𝟙_ X.Modules`, `projectionFormulaMap π F (𝟙_ X.Modules)` is an isomorphism. -/
theorem isIso_projectionFormulaMap_unit {P X : Scheme.{u}} (π : P ⟶ X) (F : P.Modules) :
    IsIso (projectionFormulaMap π F (𝟙_ X.Modules)) := by
  let η : (Scheme.Modules.pullback π).obj (𝟙_ X.Modules) ⟶ 𝟙_ P.Modules :=
    Functor.OplaxMonoidal.η (Scheme.Modules.pullback π)
  have hcompat : projectionFormulaMap π F (𝟙_ X.Modules) ≫
      (Scheme.Modules.pushforward π).map (F ◁ η ≫ (ρ_ F).hom) =
      (ρ_ ((Scheme.Modules.pushforward π).obj F)).hom := by
    dsimp only [projectionFormulaMap, η]
    rw [Functor.map_comp, ← Category.assoc, Category.assoc _ (Functor.LaxMonoidal.μ _ _ _),
      ← Functor.LaxMonoidal.μ_natural_right, ← Category.assoc]
    have hη : (Scheme.Modules.pullbackPushforwardAdjunction π).unit.app (𝟙_ X.Modules) ≫
        (Scheme.Modules.pushforward π).map η =
        Functor.LaxMonoidal.ε (Scheme.Modules.pushforward π) := by
      dsimp only [η]
      rw [Scheme.Modules.pullback_η]
      refine (Adjunction.homEquiv_unit (Scheme.Modules.pullbackPushforwardAdjunction π)
        (𝟙_ X.Modules) (𝟙_ P.Modules) (Scheme.Modules.pullbackObjUnitIso π).hom).symm.trans ?_
      rw [Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom,
        ← Scheme.Modules.pushforward_ε]
    rw [← MonoidalCategory.whiskerLeft_comp, hη, Category.assoc,
      Functor.LaxMonoidal.right_unitality]
  have hiso : IsIso (F ◁ η ≫ (ρ_ F).hom) := inferInstance
  have hisoComp : IsIso (projectionFormulaMap π F (𝟙_ X.Modules) ≫
      (Scheme.Modules.pushforward π).map (F ◁ η ≫ (ρ_ F).hom)) := by
    rw [hcompat]
    infer_instance
  exact IsIso.of_isIso_comp_right (projectionFormulaMap π F (𝟙_ X.Modules))
    ((Scheme.Modules.pushforward π).map (F ◁ η ≫ (ρ_ F).hom))

/-- Naturality of `projectionFormulaMap` in the second module argument `M`. -/
lemma projectionFormulaMap_natural_right {P X : Scheme.{u}} (π : P ⟶ X)
    (F : P.Modules) {M N : X.Modules} (φ : M ⟶ N) :
    ((Scheme.Modules.pushforward π).obj F ◁ φ) ≫ projectionFormulaMap π F N =
      projectionFormulaMap π F M ≫
        (Scheme.Modules.pushforward π).map (F ◁ (Scheme.Modules.pullback π).map φ) := by
  dsimp only [projectionFormulaMap]
  have hnat := (Scheme.Modules.pullbackPushforwardAdjunction π).unit.naturality φ
  dsimp only [Functor.id_map, Functor.comp_map] at hnat
  rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hnat,
    MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.LaxMonoidal.μ_natural_right]
  rfl

/-- If `M ≅ 𝟙_ X.Modules`, then `projectionFormulaMap π F M` is an isomorphism. -/
theorem isIso_projectionFormulaMap_of_iso_unit {P X : Scheme.{u}} (π : P ⟶ X)
    (F : P.Modules) {M : X.Modules} (e : M ≅ 𝟙_ X.Modules) :
    IsIso (projectionFormulaMap π F M) := by
  have h := projectionFormulaMap_natural_right π F e.hom
  have := isIso_projectionFormulaMap_unit π F
  have hiso : IsIso (projectionFormulaMap π F M ≫
      (Scheme.Modules.pushforward π).map (F ◁ (Scheme.Modules.pullback π).map e.hom)) := by
    rw [← h]
    infer_instance
  exact IsIso.of_isIso_comp_right (projectionFormulaMap π F M)
    ((Scheme.Modules.pushforward π).map (F ◁ (Scheme.Modules.pullback π).map e.hom))

/-- Base-change compatibility of `projectionFormulaMap` along a commutative square of schemes
`g' ≫ π = π' ≫ g`. -/
lemma pullback_map_projectionFormulaMap {P P' X X' : Scheme.{u}}
    {π : P ⟶ X} {π' : P' ⟶ X'} {g : X' ⟶ X} {g' : P' ⟶ P}
    (w : CommSq g' π' π g) (F : P.Modules) (M : X.Modules) :
    let φ_comp : (Scheme.Modules.pullback π').obj ((Scheme.Modules.pullback g).obj M) ⟶
        (Scheme.Modules.pullback g').obj ((Scheme.Modules.pullback π).obj M) :=
      (Scheme.Modules.pullbackComp π' g).hom.app M ≫
        (Scheme.Modules.pullbackCongr w.w.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp g' π).inv.app M
    (Scheme.Modules.pullback g).map (projectionFormulaMap π F M) ≫
        (Scheme.Modules.pushforwardBaseChange w).app (F ⊗ (Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pushforward π').map
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g') F
            ((Scheme.Modules.pullback π).obj M) ≫
            ((Scheme.Modules.pullback g').obj F ◁ inv φ_comp)) =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g)
          ((Scheme.Modules.pushforward π).obj F) M ≫
        ((Scheme.Modules.pushforwardBaseChange w).app F ▷ (Scheme.Modules.pullback g).obj M) ≫
        projectionFormulaMap π' ((Scheme.Modules.pullback g').obj F)
          ((Scheme.Modules.pullback g).obj M) := by
  intro φ_comp
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  let adjG := Scheme.Modules.pullbackPushforwardAdjunction g
  let adjG' := Scheme.Modules.pullbackPushforwardAdjunction g'
  let adjπ := Scheme.Modules.pullbackPushforwardAdjunction π
  let adjπ' := Scheme.Modules.pullbackPushforwardAdjunction π'
  let τ : Scheme.Modules.pushforward g' ⋙ Scheme.Modules.pushforward π ⟶
      Scheme.Modules.pushforward π' ⋙ Scheme.Modules.pushforward g :=
    (Scheme.Modules.pushforwardComp g' π).hom ≫
      (Scheme.Modules.pushforwardCongr w.w).hom ≫
      (Scheme.Modules.pushforwardComp π' g).inv
  have hτ : NatTrans.IsMonoidal τ := by
    dsimp only [τ]
    infer_instance
  let L_g := Scheme.Modules.pullback g
  let L_g' := Scheme.Modules.pullback g'
  let L_π := Scheme.Modules.pullback π
  let L_π' := Scheme.Modules.pullback π'
  let R_g := Scheme.Modules.pushforward g
  let R_g' := Scheme.Modules.pushforward g'
  let R_π := Scheme.Modules.pushforward π
  let R_π' := Scheme.Modules.pushforward π'
  let μ_g (A B) := Functor.LaxMonoidal.μ R_g A B
  let μ_g' (A B) := Functor.LaxMonoidal.μ R_g' A B
  let μ_π (A B) := Functor.LaxMonoidal.μ R_π A B
  let μ_π' (A B) := Functor.LaxMonoidal.μ R_π' A B
  have hδ : ∀ (N₁ N₂ : P.Modules),
      adjG'.unit.app (N₁ ⊗ N₂) ≫ R_g'.map (Functor.OplaxMonoidal.δ L_g' N₁ N₂) =
        (adjG'.unit.app N₁ ⊗ₘ adjG'.unit.app N₂) ≫
          μ_g' (L_g'.obj N₁) (L_g'.obj N₂) := fun N₁ N₂ ↦ by
    have h1 := Scheme.Modules.pullback_δ g' N₁ N₂
    have h2 := congrArg (adjG'.homEquiv _ _) h1
    rw [Adjunction.homEquiv_unit] at h2
    exact h2.trans
      (Equiv.apply_symm_apply ((Scheme.Modules.pullbackPushforwardAdjunction g').homEquiv _ _) _)
  have hδg : ∀ (N₁ N₂ : X.Modules),
      adjG.unit.app (N₁ ⊗ N₂) ≫ R_g.map (Functor.OplaxMonoidal.δ L_g N₁ N₂) =
        (adjG.unit.app N₁ ⊗ₘ adjG.unit.app N₂) ≫ μ_g (L_g.obj N₁) (L_g.obj N₂) := fun N₁ N₂ ↦ by
    have h1 := Scheme.Modules.pullback_δ g N₁ N₂
    have h2 := congrArg (adjG.homEquiv _ _) h1
    rw [Adjunction.homEquiv_unit] at h2
    exact h2.trans
      (Equiv.apply_symm_apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _) _)
  have hτ_nat : R_π.map (R_g'.map (Functor.OplaxMonoidal.δ L_g' F (L_π.obj M))) ≫
      τ.app (L_g'.obj F ⊗ L_g'.obj (L_π.obj M)) =
      τ.app (L_g'.obj (F ⊗ L_π.obj M)) ≫
        R_g.map (R_π'.map (Functor.OplaxMonoidal.δ L_g' F (L_π.obj M))) := by
    have h := τ.naturality (Functor.OplaxMonoidal.δ L_g' F (L_π.obj M))
    exact h
  have hLHS : adjG.homEquiv _ _
      (L_g.map (projectionFormulaMap π F M) ≫
        (Scheme.Modules.pushforwardBaseChange w).app (F ⊗ L_π.obj M) ≫
        R_π'.map (Functor.OplaxMonoidal.δ L_g' F (L_π.obj M) ≫
          (L_g'.obj F ◁ inv φ_comp))) =
      (R_π.obj F ◁ adjπ.unit.app M) ≫ μ_π F (L_π.obj M) ≫
        R_π.map (adjG'.unit.app F ⊗ₘ adjG'.unit.app (L_π.obj M)) ≫
        R_π.map (μ_g' (L_g'.obj F) (L_g'.obj (L_π.obj M))) ≫
        τ.app (L_g'.obj F ⊗ L_g'.obj (L_π.obj M)) ≫
        R_g.map (R_π'.map (L_g'.obj F ◁ inv φ_comp)) := by
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      CategoryTheory.Functor.map_comp, ← Category.assoc,
      Adjunction.homEquiv_unit adjG _ _
        ((Scheme.Modules.pushforwardBaseChange w).app (F ⊗ L_π.obj M))]
    dsimp only [adjG]
    rw [Category.assoc, Category.assoc,
      Scheme.Modules.unit_comp_pushforward_map_pushforwardBaseChange_app_assoc w]
    change projectionFormulaMap π F M ≫
      R_π.map (adjG'.unit.app (F ⊗ L_π.obj M)) ≫
      (τ.app (L_g'.obj (F ⊗ L_π.obj M)) ≫
        R_g.map (R_π'.map (Functor.OplaxMonoidal.δ L_g' F (L_π.obj M)))) ≫
      R_g.map (R_π'.map (L_g'.obj F ◁ inv φ_comp)) = _
    rw [← hτ_nat, ← Category.assoc (R_π.map _), ← Category.assoc (R_π.map _),
      ← CategoryTheory.Functor.map_comp R_π, hδ F (L_π.obj M)]
    dsimp only [projectionFormulaMap]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rfl
  have hτ_tens := hτ.tensor (L_g'.obj F) (L_g'.obj (L_π.obj M))
  have hμ_comp1 : Functor.LaxMonoidal.μ (R_g' ⋙ R_π) (L_g'.obj F) (L_g'.obj (L_π.obj M)) =
      μ_π (R_g'.obj (L_g'.obj F)) (R_g'.obj (L_g'.obj (L_π.obj M))) ≫
        R_π.map (μ_g' (L_g'.obj F) (L_g'.obj (L_π.obj M))) :=
    Functor.LaxMonoidal.comp_μ R_g' R_π _ _
  have hμ_comp2 : Functor.LaxMonoidal.μ (R_π' ⋙ R_g) (L_g'.obj F) (L_g'.obj (L_π.obj M)) =
      μ_g (R_π'.obj (L_g'.obj F)) (R_π'.obj (L_g'.obj (L_π.obj M))) ≫
        R_g.map (μ_π' (L_g'.obj F) (L_g'.obj (L_π.obj M))) :=
    Functor.LaxMonoidal.comp_μ R_π' R_g _ _
  rw [hμ_comp1, hμ_comp2] at hτ_tens
  have hbc_M0 := congrArg (adjG.homEquiv _ _)
    (Scheme.Modules.pullback_map_unit_comp_pushforwardBaseChange_app w M)
  have hbc_M1 : adjG.homEquiv _ _
      (L_g.map (adjπ.unit.app M) ≫
        (Scheme.Modules.pushforwardBaseChange w).app (L_π.obj M)) =
      adjπ.unit.app M ≫
        adjG.unit.app (R_π.obj (L_π.obj M)) ≫
        R_g.map ((Scheme.Modules.pushforwardBaseChange w).app (L_π.obj M)) := by
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit]
    rfl
  have hbc_M2 : adjG.homEquiv _ _
      (adjπ'.unit.app (L_g.obj M) ≫ R_π'.map φ_comp) =
      adjG.unit.app M ≫ R_g.map (adjπ'.unit.app (L_g.obj M) ≫ R_π'.map φ_comp) :=
    Adjunction.homEquiv_unit adjG _ _ _
  have hbc_M : adjπ.unit.app M ≫
      adjG.unit.app (R_π.obj (L_π.obj M)) ≫
      R_g.map ((Scheme.Modules.pushforwardBaseChange w).app (L_π.obj M)) =
      adjG.unit.app M ≫ R_g.map (adjπ'.unit.app (L_g.obj M) ≫ R_π'.map φ_comp) :=
    hbc_M1.symm.trans (hbc_M0.trans hbc_M2)
  have hbc_M'' := Scheme.Modules.unit_comp_pushforward_map_pushforwardBaseChange_app w (L_π.obj M)
  have hbc_M' : adjG.unit.app M ≫ R_g.map (adjπ'.unit.app (L_g.obj M)) =
      adjπ.unit.app M ≫ R_π.map (adjG'.unit.app (L_π.obj M)) ≫
        τ.app (L_g'.obj (L_π.obj M)) ≫ R_g.map (R_π'.map (inv φ_comp)) := by
    have hinv : R_g.map (R_π'.map φ_comp) ≫ R_g.map (R_π'.map (inv φ_comp)) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
        IsIso.hom_inv_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    calc adjG.unit.app M ≫ R_g.map (adjπ'.unit.app (L_g.obj M))
        = (adjG.unit.app M ≫ R_g.map (adjπ'.unit.app (L_g.obj M) ≫ R_π'.map φ_comp)) ≫
            R_g.map (R_π'.map (inv φ_comp)) := by
          rw [CategoryTheory.Functor.map_comp, ← Category.assoc,
            Category.assoc _ (R_g.map (R_π'.map φ_comp)), hinv, Category.comp_id]
      _ = (adjπ.unit.app M ≫
            adjG.unit.app (R_π.obj (L_π.obj M)) ≫
            R_g.map ((Scheme.Modules.pushforwardBaseChange w).app (L_π.obj M))) ≫
            R_g.map (R_π'.map (inv φ_comp)) := by rw [← hbc_M]
      _ = adjπ.unit.app M ≫
            (adjG.unit.app (R_π.obj (L_π.obj M)) ≫
              R_g.map ((Scheme.Modules.pushforwardBaseChange w).app (L_π.obj M))) ≫
            R_g.map (R_π'.map (inv φ_comp)) := by simp only [Category.assoc]
      _ = _ := by
          rw [hbc_M'']
          simp only [Category.assoc]
          rfl
  have hRHS : adjG.homEquiv _ _
      (Functor.OplaxMonoidal.δ L_g (R_π.obj F) M ≫
        ((Scheme.Modules.pushforwardBaseChange w).app F ▷ L_g.obj M) ≫
        projectionFormulaMap π' (L_g'.obj F) (L_g.obj M)) =
      (adjG.unit.app (R_π.obj F) ⊗ₘ adjG.unit.app M) ≫
        μ_g (L_g.obj (R_π.obj F)) (L_g.obj M) ≫
        R_g.map (((Scheme.Modules.pushforwardBaseChange w).app F ▷ L_g.obj M) ≫
          (R_π'.obj (L_g'.obj F) ◁ adjπ'.unit.app (L_g.obj M)) ≫
          μ_π' (L_g'.obj F) (L_π'.obj (L_g.obj M))) := by
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit]
    simp only [Category.assoc]
    rw [← Category.assoc _ _ (R_g.map _)]
    change (adjG.unit.app (R_π.obj F ⊗ M) ≫
        R_g.map (Functor.OplaxMonoidal.δ L_g (R_π.obj F) M)) ≫ _ = _
    rw [hδg (R_π.obj F) M]
    simp only [Category.assoc]
    rfl
  rw [hLHS, hRHS]
  have hμg_nat : μ_g (L_g.obj (R_π.obj F)) (L_g.obj M) ≫
      R_g.map (((Scheme.Modules.pushforwardBaseChange w).app F ▷ L_g.obj M) ≫
        (R_π'.obj (L_g'.obj F) ◁ adjπ'.unit.app (L_g.obj M)) ≫
        μ_π' (L_g'.obj F) (L_π'.obj (L_g.obj M))) =
      ((R_g.map ((Scheme.Modules.pushforwardBaseChange w).app F) ▷ R_g.obj (L_g.obj M)) ≫
        (R_g.obj (R_π'.obj (L_g'.obj F)) ◁ R_g.map (adjπ'.unit.app (L_g.obj M)))) ≫
        μ_g (R_π'.obj (L_g'.obj F)) (R_π'.obj (L_π'.obj (L_g.obj M))) ≫
        R_g.map (μ_π' (L_g'.obj F) (L_π'.obj (L_g.obj M))) := by
    dsimp only [μ_g, R_g, R_π', μ_π']
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
      ← Functor.LaxMonoidal.μ_natural_left_assoc (Scheme.Modules.pushforward g)]
    dsimp only [Functor.comp_obj]
    rw [← Functor.LaxMonoidal.μ_natural_right_assoc (Scheme.Modules.pushforward g)]
  rw [hμg_nat]
  have hbc_F := Scheme.Modules.unit_comp_pushforward_map_pushforwardBaseChange_app w F
  have hten : ((adjG.unit.app (R_π.obj F) ≫
        R_g.map ((Scheme.Modules.pushforwardBaseChange w).app F)) ⊗ₘ
      (adjG.unit.app M ≫ R_g.map (adjπ'.unit.app (L_g.obj M)))) =
      ((R_π.map (adjG'.unit.app F) ≫ τ.app (L_g'.obj F)) ⊗ₘ
        (adjπ.unit.app M ≫ R_π.map (adjG'.unit.app (L_π.obj M)) ≫
          τ.app (L_g'.obj (L_π.obj M)) ≫ R_g.map (R_π'.map (inv φ_comp)))) := by
    rw [hbc_F, hbc_M']
  have hten_eq : (adjG.unit.app (R_π.obj F) ⊗ₘ adjG.unit.app M) ≫
      (R_g.map ((Scheme.Modules.pushforwardBaseChange w).app F) ⊗ₘ
        R_g.map (adjπ'.unit.app (L_g.obj M))) =
      ((adjG.unit.app (R_π.obj F) ≫
          R_g.map ((Scheme.Modules.pushforwardBaseChange w).app F)) ⊗ₘ
        (adjG.unit.app M ≫ R_g.map (adjπ'.unit.app (L_g.obj M)))) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
  have hnat_φ : (R_g.obj (R_π'.obj (L_g'.obj F)) ◁ R_g.map (R_π'.map (inv φ_comp))) ≫
      μ_g (R_π'.obj (L_g'.obj F)) (R_π'.obj (L_π'.obj (L_g.obj M))) ≫
      R_g.map (μ_π' (L_g'.obj F) (L_π'.obj (L_g.obj M))) =
      μ_g (R_π'.obj (L_g'.obj F)) (R_π'.obj (L_g'.obj (L_π.obj M))) ≫
      R_g.map (μ_π' (L_g'.obj F) (L_g'.obj (L_π.obj M))) ≫
      R_g.map (R_π'.map (L_g'.obj F ◁ inv φ_comp)) := by
    dsimp only [μ_g, R_g, R_π', μ_π']
    rw [← Category.assoc,
      Functor.LaxMonoidal.μ_natural_right (Scheme.Modules.pushforward g), Category.assoc,
      ← CategoryTheory.Functor.map_comp,
      Functor.LaxMonoidal.μ_natural_right (Scheme.Modules.pushforward π'),
      CategoryTheory.Functor.map_comp]
  have hsplit : ((R_π.map (adjG'.unit.app F) ≫ τ.app (L_g'.obj F)) ⊗ₘ
      (adjπ.unit.app M ≫ R_π.map (adjG'.unit.app (L_π.obj M)) ≫
        τ.app (L_g'.obj (L_π.obj M)) ≫ R_g.map (R_π'.map (inv φ_comp)))) =
      (R_π.obj F ◁ adjπ.unit.app M) ≫
      (R_π.map (adjG'.unit.app F) ⊗ₘ R_π.map (adjG'.unit.app (L_π.obj M))) ≫
      (τ.app (L_g'.obj F) ⊗ₘ τ.app (L_g'.obj (L_π.obj M))) ≫
      (R_g.obj (R_π'.obj (L_g'.obj F)) ◁ R_g.map (R_π'.map (inv φ_comp))) := by
    rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom]
    erw [Category.comp_id]
    simp only [Category.id_comp]
  calc (R_π.obj F ◁ adjπ.unit.app M) ≫ μ_π F (L_π.obj M) ≫
        R_π.map (adjG'.unit.app F ⊗ₘ adjG'.unit.app (L_π.obj M)) ≫
        R_π.map (μ_g' (L_g'.obj F) (L_g'.obj (L_π.obj M))) ≫
        τ.app (L_g'.obj F ⊗ L_g'.obj (L_π.obj M)) ≫
        R_g.map (R_π'.map (L_g'.obj F ◁ inv φ_comp))
      = (R_π.obj F ◁ adjπ.unit.app M) ≫
          (R_π.map (adjG'.unit.app F) ⊗ₘ R_π.map (adjG'.unit.app (L_π.obj M))) ≫
          (μ_π (R_g'.obj (L_g'.obj F)) (R_g'.obj (L_g'.obj (L_π.obj M))) ≫
            R_π.map (μ_g' (L_g'.obj F) (L_g'.obj (L_π.obj M))) ≫
            τ.app (L_g'.obj F ⊗ L_g'.obj (L_π.obj M))) ≫
          R_g.map (R_π'.map (L_g'.obj F ◁ inv φ_comp)) := by
        dsimp only [μ_π, R_π]
        rw [Category.assoc (Functor.LaxMonoidal.μ _ _ _),
          ← Functor.LaxMonoidal.μ_natural_assoc (Scheme.Modules.pushforward π)]
        simp only [Category.assoc]
        rfl
    _ = (R_π.obj F ◁ adjπ.unit.app M) ≫
          (R_π.map (adjG'.unit.app F) ⊗ₘ R_π.map (adjG'.unit.app (L_π.obj M))) ≫
          (τ.app (L_g'.obj F) ⊗ₘ τ.app (L_g'.obj (L_π.obj M))) ≫
          (μ_g (R_π'.obj (L_g'.obj F)) (R_π'.obj (L_g'.obj (L_π.obj M))) ≫
            R_g.map (μ_π' (L_g'.obj F) (L_g'.obj (L_π.obj M))) ≫
            R_g.map (R_π'.map (L_g'.obj F ◁ inv φ_comp))) := by
        rw [← Category.assoc (μ_π _ _), hτ_tens]
        simp only [Category.assoc]
    _ = (R_π.obj F ◁ adjπ.unit.app M) ≫
          (R_π.map (adjG'.unit.app F) ⊗ₘ R_π.map (adjG'.unit.app (L_π.obj M))) ≫
          (τ.app (L_g'.obj F) ⊗ₘ τ.app (L_g'.obj (L_π.obj M))) ≫
          (R_g.obj (R_π'.obj (L_g'.obj F)) ◁ R_g.map (R_π'.map (inv φ_comp))) ≫
          μ_g (R_π'.obj (L_g'.obj F)) (R_π'.obj (L_π'.obj (L_g.obj M))) ≫
          R_g.map (μ_π' (L_g'.obj F) (L_π'.obj (L_g.obj M))) := by
        rw [← hnat_φ]
    _ = ((adjG.unit.app (R_π.obj F) ⊗ₘ adjG.unit.app M) ≫
          (R_g.map ((Scheme.Modules.pushforwardBaseChange w).app F) ⊗ₘ
            R_g.map (adjπ'.unit.app (L_g.obj M)))) ≫
          μ_g (R_π'.obj (L_g'.obj F)) (R_π'.obj (L_π'.obj (L_g.obj M))) ≫
          R_g.map (μ_π' (L_g'.obj F) (L_π'.obj (L_g.obj M))) := by
        symm
        rw [hten_eq, hten, hsplit]
        simp only [Category.assoc]
    _ = _ := by
        erw [← MonoidalCategory.tensorHom_def]
        simp only [Category.assoc]

/-- **Projection formula for invertible sheaves** along a quasi-compact, quasi-separated morphism
`π : P ⟶ X`: for any quasi-coherent `𝒪_P`-module `F` and invertible sheaf `M` on `X`, the
canonical morphism `(π_* F) ⊗ M ⟶ π_* (F ⊗ π^* M)` is an isomorphism. -/
theorem isIso_projectionFormulaMap {P X : Scheme.{u}} (π : P ⟶ X)
    [QuasiCompact π] [QuasiSeparated π]
    (F : P.Modules) [F.IsQuasicoherent] (M : InvertibleSheaf X) :
    IsIso (projectionFormulaMap π F M.obj) := by
  choose U t hxU using fun x : X ↦ Scheme.Modules.exists_mem_trivialization M.obj x
  have hcov : TopologicalSpace.IsOpenCover U :=
    TopologicalSpace.IsOpenCover.mk (top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr
      ⟨x, hxU x⟩)
  refine (Scheme.Modules.isIso_iff_of_isOpenCover hcov _).mpr fun x ↦ ?_
  let g : (U x).toScheme ⟶ X := (U x).ι
  let g' : (π ⁻¹ᵁ U x).toScheme ⟶ P := (π ⁻¹ᵁ U x).ι
  let π' : (π ⁻¹ᵁ U x).toScheme ⟶ (U x).toScheme := π ∣_ U x
  let H : IsPullback g' π' π g := (isPullback_morphismRestrict π (U x)).flip
  have heq := pullback_map_projectionFormulaMap H.toCommSq F M.obj
  have : (Scheme.Modules.pullback g).obj M.obj ≅ 𝟙_ (U x).toScheme.Modules :=
    ((Scheme.Modules.restrictFunctorIsoPullback g).app M.obj).symm ≪≫
      (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict (t x)).symm
  have hiso_π' : IsIso (projectionFormulaMap π' ((Scheme.Modules.pullback g').obj F)
      ((Scheme.Modules.pullback g).obj M.obj)) :=
    isIso_projectionFormulaMap_of_iso_unit π' ((Scheme.Modules.pullback g').obj F) this
  have : IsIso ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app F) :=
    Scheme.Modules.isIso_pushforwardBaseChange_app H F
  have : IsIso ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app
      (F ⊗ (Scheme.Modules.pullback π).obj M.obj)) :=
    Scheme.Modules.isIso_pushforwardBaseChange_app H (F ⊗ (Scheme.Modules.pullback π).obj M.obj)
  let tail := (Scheme.Modules.pushforwardBaseChange H.toCommSq).app
      (F ⊗ (Scheme.Modules.pullback π).obj M.obj) ≫
    (Scheme.Modules.pushforward π').map
      (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g') F
        ((Scheme.Modules.pullback π).obj M.obj) ≫
        ((Scheme.Modules.pullback g').obj F ◁
          inv ((Scheme.Modules.pullbackComp π' g).hom.app M.obj ≫
            (Scheme.Modules.pullbackCongr H.toCommSq.w.symm).hom.app M.obj ≫
            (Scheme.Modules.pullbackComp g' π).inv.app M.obj)))
  have hiso_tail : IsIso tail := inferInstance
  have hiso_RHS : IsIso ((Scheme.Modules.pullback g).map (projectionFormulaMap π F M.obj) ≫
      tail) := by
    dsimp only [tail]
    rw [heq]
    infer_instance
  exact IsIso.of_isIso_comp_right ((Scheme.Modules.pullback g).map (projectionFormulaMap π F M.obj))
    tail

/-- The projection-formula isomorphism `(π_* F) ⊗ M ≅ π_* (F ⊗ π^* M)` for a quasi-coherent sheaf
`F` and an invertible sheaf `M` along a quasi-compact, quasi-separated morphism `π`. -/
noncomputable def projectionFormulaIso {P X : Scheme.{u}} (π : P ⟶ X)
    [QuasiCompact π] [QuasiSeparated π]
    (F : P.Modules) [F.IsQuasicoherent] (M : InvertibleSheaf X) :
    (Scheme.Modules.pushforward π).obj F ⊗ M.obj ≅
      (Scheme.Modules.pushforward π).obj (F ⊗ (Scheme.Modules.pullback π).obj M.obj) :=
  have := isIso_projectionFormulaMap π F M
  asIso (projectionFormulaMap π F M.obj)

@[simp]
lemma projectionFormulaIso_hom {P X : Scheme.{u}} (π : P ⟶ X)
    [QuasiCompact π] [QuasiSeparated π]
    (F : P.Modules) [F.IsQuasicoherent] (M : InvertibleSheaf X) :
    (projectionFormulaIso π F M).hom = projectionFormulaMap π F M.obj := by
  unfold projectionFormulaIso
  simp only [asIso_hom]

end ProjectionFormula

section PushforwardTwistingOne

/-- Basis of affine opens `U` over which a fixed-rank vector bundle `G` has free sections of rank
`r`. -/
private lemma isBasis_affineFree {Y : Scheme.{u}} {r : ℕ} (G : FixedRank Y r) :
    TopologicalSpace.Opens.IsBasis
      (Set.range (fun i : { U : Y.AffineZariskiSite //
          Nonempty ((Scheme.Modules.sectionsFunctor U.toOpens).obj G.obj.obj ≃ₗ[Γ(Y, U.toOpens)]
            (ULift.{u} (Fin r) → Γ(Y, U.toOpens))) } ↦ i.1.toOpens)) := by
  refine TopologicalSpace.Opens.isBasis_iff_nbhd.mpr fun {W y} hyW ↦ ?_
  obtain ⟨V, hyV, σ, _, _⟩ := G.obj.exists_generatingSections y
  obtain ⟨U, hU, hyU, hUVW⟩ := exists_isAffineOpen_mem_and_subset (U := V ⊓ W) ⟨hyV, hyW⟩
  have hUV : U ≤ V := hUVW.trans inf_le_left
  have hUW : U ≤ W := hUVW.trans inf_le_right
  have hcard : Nat.card σ.I = r := by
    rw [← G.obj.rank_apply_eq_natCard hyV σ, G.rank_apply]
  have hFin : Fintype σ.I := Fintype.ofFinite σ.I
  have hcard' : Fintype.card σ.I = Fintype.card (ULift.{u} (Fin r)) := by
    simpa [Nat.card_eq_fintype_card] using hcard
  let eI : σ.I ≃ ULift.{u} (Fin r) := Fintype.equivOfCardEq hcard'
  let eOverV : G.obj.obj.over V ≅ _root_.SheafOfModules.free σ.I := (asIso σ.π).symm
  let W_ov : Over V := Over.mk (homOfLE hUV)
  let ev_iso := (SheafOfModules.evaluation (Y.ringCatSheaf.over V) (op W_ov)).mapIso eOverV ≪≫
    TauCeti.SheafOfModules.evaluationFreeIso (R := Y.sheaf.over V) σ.I (op W_ov)
  let eSec : (Scheme.Modules.sectionsFunctor U).obj G.obj.obj ≃ₗ[Γ(Y, U)]
      (σ.I → Γ(Y, U)) :=
    { toLinearMap := ev_iso.hom.hom
      invFun := ev_iso.inv.hom
      left_inv := fun x ↦ ConcreteCategory.congr_hom ev_iso.hom_inv_id x
      right_inv := fun y ↦ ConcreteCategory.congr_hom ev_iso.inv_hom_id y }
  let b_lin : (Scheme.Modules.sectionsFunctor U).obj G.obj.obj ≃ₗ[Γ(Y, U)]
      (ULift.{u} (Fin r) → Γ(Y, U)) :=
    eSec.trans (LinearEquiv.funCongrLeft Γ(Y, U) Γ(Y, U) eI.symm)
  exact ⟨U, ⟨⟨⟨U, hU⟩, ⟨b_lin⟩⟩, rfl⟩, hyU, hUW⟩

private noncomputable def symSectionsGradedHomLocal {Y : Scheme.{u}}
    (E : QuasicoherentSheaf Y) {U : Y.Opens} (hU : IsAffineOpen U) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, U)
        ((Scheme.Modules.sectionsFunctor U).obj (E.obj : Y.Modules)) →+*ᵍ
      (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj E).obj).gradedSectionsGrading
        U where
  __ := (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv E hU).toRingHom
  map_mem hx :=
    (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff E hU _ _).mpr hx

private noncomputable def symSectionsGradedHomInvLocal {Y : Scheme.{u}}
    (E : QuasicoherentSheaf Y) {U : Y.Opens} (hU : IsAffineOpen U) :
    (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj E).obj).gradedSectionsGrading
        U →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, U)
        ((Scheme.Modules.sectionsFunctor U).obj (E.obj : Y.Modules)) where
  __ := (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv E hU).symm.toRingHom
  map_mem {_ x} hx :=
    (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff E hU _ _).mp <| by
      convert hx using 1
      exact (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv E hU).apply_symm_apply x

private lemma localizationsMap_comp_id {A B σ τ : Type u}
    [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
    [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (g : ℬ →+*ᵍ 𝒜) (hg : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant ℬ).map g)
    (hgf : g.comp f = GradedRingHom.id 𝒜) (n : ℤ) (z : ProjectiveSpectrum 𝒜)
    {p : ProjectiveSpectrum.comap f hf (ProjectiveSpectrum.comap g hg z) ∈
      (⊤ : (Proj 𝒜).Opens)}
    (s : Γ(Proj.twistingSheaf 𝒜 n, ⊤)) :
    ProjectiveSpectrum.TwistingSheaf.localizationsMap g hg z
        (ProjectiveSpectrum.TwistingSheaf.localizationsMap f hf
          (ProjectiveSpectrum.comap g hg z) (s.1 ⟨_, p⟩)) =
      s.1 ⟨z, trivial⟩ := by
  have h1 := DFunLike.congr_fun
    (ProjectiveSpectrum.TwistingSheaf.localizationsMap_comp f hf g hg z).symm (s.1 ⟨_, p⟩)
  refine h1.trans ?_
  have key : ∀ (k : 𝒜 →+*ᵍ 𝒜) (hk : HomogeneousIdeal.irrelevant 𝒜 ≤
        (HomogeneousIdeal.irrelevant 𝒜).map k) (hkid : k = GradedRingHom.id 𝒜)
      (q : ProjectiveSpectrum.comap k hk z ∈ (⊤ : (Proj 𝒜).Opens)),
      ProjectiveSpectrum.TwistingSheaf.localizationsMap k hk z (s.1 ⟨_, q⟩) = s.1 ⟨z, trivial⟩ := by
    rintro k hk rfl q
    exact ProjectiveSpectrum.TwistingSheaf.localizationsMap_id z (s.1 ⟨z, trivial⟩)
  exact key (g.comp f) (HomogeneousIdeal.irrelevant_le_map_comp hf hg) hgf p

private lemma twistingSheafMap_bijective_top_of_inv {A B σ τ : Type u}
    [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
    [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (ψ : ℬ →+*ᵍ 𝒜) (hφψ : φ.comp ψ = GradedRingHom.id ℬ)
    (hψφ : ψ.comp φ = GradedRingHom.id 𝒜)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    (hψ : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant ℬ).map ψ) (n : ℤ) :
    Function.Bijective ((Proj.twistingSheafMap ψ hψ n).app (⊤ : (Proj ℬ).Opens)) := by
  refine ⟨fun s₁ s₂ hs ↦ ?_, fun t ↦ ?_⟩
  · refine Proj.twistingSheaf.ext fun y ↦ ?_
    have hy := congrArg (fun u : Γ(Proj.twistingSheaf 𝒜 n, Proj.map ψ hψ ⁻¹ᵁ (⊤ : (Proj ℬ).Opens)) ↦
      ProjectiveSpectrum.TwistingSheaf.localizationsMap φ hφ y.1
        (u.1 ⟨ProjectiveSpectrum.comap φ hφ y.1,
          (trivial : ProjectiveSpectrum.comap φ hφ y.1 ∈ Proj.map ψ hψ ⁻¹ᵁ (⊤ : (Proj ℬ).Opens))⟩))
      hs
    rw [Proj.twistingSheafMap_app] at hy
    erw [Proj.twistingSheaf.comap_apply, Proj.twistingSheaf.comap_apply] at hy
    erw [localizationsMap_comp_id ψ hψ φ hφ hφψ n y.1 s₁,
      localizationsMap_comp_id ψ hψ φ hφ hφψ n y.1 s₂] at hy
    exact hy
  · let s : Γ(Proj.twistingSheaf ℬ n, ⊤) :=
      Proj.twistingSheaf.comap φ hφ (U := Proj.map ψ hψ ⁻¹ᵁ (⊤ : (Proj ℬ).Opens))
        (V := (⊤ : (Proj ℬ).Opens)) (fun _ _ ↦ trivial) t
    refine ⟨s, Proj.twistingSheaf.ext fun z ↦ ?_⟩
    rw [Proj.twistingSheafMap_app]
    erw [Proj.twistingSheaf.comap_apply, Proj.twistingSheaf.comap_apply]
    have h1 := DFunLike.congr_fun
      (ProjectiveSpectrum.TwistingSheaf.localizationsMap_comp φ hφ ψ hψ z.1).symm
      (t.1 ⟨_, trivial⟩)
    refine h1.trans ?_
    have key : ∀ (k : 𝒜 →+*ᵍ 𝒜) (hk : HomogeneousIdeal.irrelevant 𝒜 ≤
          (HomogeneousIdeal.irrelevant 𝒜).map k) (hkid : k = GradedRingHom.id 𝒜)
        (q : ProjectiveSpectrum.comap k hk z.1 ∈ Proj.map ψ hψ ⁻¹ᵁ (⊤ : (Proj ℬ).Opens)),
        ProjectiveSpectrum.TwistingSheaf.localizationsMap k hk z.1 (t.1 ⟨_, q⟩) = t.1 z := by
      rintro k hk rfl q
      exact ProjectiveSpectrum.TwistingSheaf.localizationsMap_id z.1 (t.1 z)
    exact key (ψ.comp φ) (HomogeneousIdeal.irrelevant_le_map_comp hφ hψ) hψφ _

private lemma bijective_toTwistingSheaf_of_gradedEquiv {A B σ τ : Type u}
    [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
    [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (ψ : ℬ →+*ᵍ 𝒜) (hφψ : φ.comp ψ = GradedRingHom.id ℬ)
    (hψφ : ψ.comp φ = GradedRingHom.id 𝒜)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    (hψ : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant ℬ).map ψ)
    (hbij : Function.Bijective (Proj.toTwistingSheaf 𝒜 (rfl : (1 : ℤ) = 1) ⊤)) :
    Function.Bijective (Proj.toTwistingSheaf ℬ (rfl : (1 : ℤ) = 1) ⊤) := by
  let Tψ := (Proj.twistingSheafMap ψ hψ 1).app (⊤ : (Proj ℬ).Opens)
  have hTψ_bij : Function.Bijective Tψ :=
    twistingSheafMap_bijective_top_of_inv φ ψ hφψ hψφ hφ hψ 1
  have hpre : Proj.map ψ hψ ⁻¹ᵁ (⊤ : (Proj ℬ).Opens) = ⊤ :=
    TopologicalSpace.Opens.ext (Set.ext fun _ ↦ iff_true_intro trivial)
  let resTop := (Proj.twistingSheaf 𝒜 1).presheaf.map (eqToHom hpre.symm).op
  have hresTop_bij : Function.Bijective resTop := by
    have key : ∀ {U₁ U₂ : (Proj 𝒜).Opens} (h : U₁ = U₂),
        Function.Bijective ((Proj.twistingSheaf 𝒜 1).presheaf.map (eqToHom h).op) := by
      rintro U₁ _ rfl
      simpa using Function.bijective_id
    exact key hpre.symm
  let eDeg : 𝒜 1 ≃ ℬ 1 :=
    { toFun := fun x ↦ ⟨φ x.1, Graded.map_mem φ x.2⟩
      invFun := fun y ↦ ⟨ψ y.1, Graded.map_mem ψ y.2⟩
      left_inv := fun x ↦ Subtype.ext (GradedRingHom.congr_fun hψφ x.1)
      right_inv := fun y ↦ Subtype.ext (GradedRingHom.congr_fun hφψ y.1) }
  have hcomp_eq : ∀ x : 𝒜 1,
      resTop (Tψ (Proj.toTwistingSheaf ℬ (rfl : (1 : ℤ) = 1) ⊤ (eDeg x))) =
        Proj.toTwistingSheaf 𝒜 (rfl : (1 : ℤ) = 1) ⊤ x := fun x ↦ by
    have h1 := Proj.twistingSheafMap_app_toTwistingSheaf ψ hψ (⊤ : (Proj ℬ).Opens)
      (rfl : (1 : ℤ) = 1) (eDeg x)
    have hx : x = ⟨ψ (eDeg x).1, Graded.map_mem ψ (eDeg x).2⟩ :=
      Subtype.ext (GradedRingHom.congr_fun hψφ x.1).symm
    rw [show Tψ (Proj.toTwistingSheaf ℬ (rfl : (1 : ℤ) = 1) ⊤ (eDeg x)) =
      Proj.toTwistingSheaf 𝒜 (rfl : (1 : ℤ) = 1) (Proj.map ψ hψ ⁻¹ᵁ ⊤)
        ⟨ψ (eDeg x).1, Graded.map_mem ψ (eDeg x).2⟩ from h1, ← hx]
    exact (Proj.res_toTwistingSheaf (rfl : (1 : ℤ) = 1) (eqToHom hpre.symm) x).symm
  have hcomp_bij : Function.Bijective
      (fun x : 𝒜 1 ↦ resTop (Tψ (Proj.toTwistingSheaf ℬ (rfl : (1 : ℤ) = 1) ⊤ (eDeg x)))) := by
    have hf : (fun x : 𝒜 1 ↦
          resTop (Tψ (Proj.toTwistingSheaf ℬ (rfl : (1 : ℤ) = 1) ⊤ (eDeg x)))) =
        Proj.toTwistingSheaf 𝒜 (rfl : (1 : ℤ) = 1) ⊤ := funext hcomp_eq
    rw [hf]; exact hbij
  have h1 : Function.Bijective
      (fun x : 𝒜 1 ↦ Tψ (Proj.toTwistingSheaf ℬ (rfl : (1 : ℤ) = 1) ⊤ (eDeg x))) :=
    (hresTop_bij.of_comp_iff' _).mp hcomp_bij
  have h2 : Function.Bijective
      (fun x : 𝒜 1 ↦ Proj.toTwistingSheaf ℬ (rfl : (1 : ℤ) = 1) ⊤ (eDeg x)) :=
    (hTψ_bij.of_comp_iff' _).mp h1
  exact (eDeg.bijective.of_comp_iff _).mp h2

private lemma isIso_projectiveBundleSymToTwistingSheaf_one {Y : Scheme.{u}} {r : ℕ}
    (hr : 2 ≤ r) (G : FixedRank Y r) :
    IsIso (Y.projectiveBundleSymToTwistingSheaf ((toQuasicoherent Y).obj G.obj) 1) := by
  let GQ := (toQuasicoherent Y).obj G.obj
  let A := ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj GQ).obj
  refine Scheme.Modules.Hom.isIso_of_isBasis (Y.projectiveBundleSymToTwistingSheaf GQ 1)
    (isBasis_affineFree G) fun ⟨U, ⟨e_lin⟩⟩ ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  let Uo : Y.Opens := U.toOpens
  have hUo : IsAffineOpen Uo := U.2
  have hπbij : Function.Bijective
      (((A.relativeProjTwistingSheafGlueData 1).π U).app
        (Y.projectiveBundleToBase GQ ⁻¹ᵁ Uo)) :=
    (A.relativeProjTwistingSheafGlueData 1).bijective_π_app
      (A.bijective_relativeProjTwistingSheafGlueData_map_app 1)
      (A.relativeProjToBase_preimage U).le
  have hW : colimit.ι A.relativeProjGluingData.functor U ⁻¹ᵁ
      (Y.projectiveBundleToBase GQ ⁻¹ᵁ Uo) = ⊤ :=
    top_unique fun x _ ↦ by
      change (colimit.ι A.relativeProjGluingData.functor U).base x ∈
        A.relativeProjToBase ⁻¹ᵁ Uo
      rw [A.relativeProjToBase_preimage U]
      exact Set.mem_range_self x
  let b : Module.Basis (ULift.{u} (Fin r)) Γ(Y, Uo)
      ((Scheme.Modules.sectionsFunctor Uo).obj GQ.obj) :=
    (Pi.basisFun Γ(Y, Uo) (ULift.{u} (Fin r))).map e_lin.symm
  have _ : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  have hbij_top := TauCeti.SymmetricAlgebra.bijective_toTwistingSheaf_top 1 b
  let φ := symSectionsGradedHomLocal GQ hUo
  let ψ := symSectionsGradedHomInvLocal GQ hUo
  have hφψ : φ.comp ψ = GradedRingHom.id _ :=
    GradedRingHom.ext fun x ↦
      (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv GQ hUo).apply_symm_apply x
  have hψφ : ψ.comp φ = GradedRingHom.id _ :=
    GradedRingHom.ext fun x ↦
      (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv GQ hUo).symm_apply_apply x
  have hφ_irr : HomogeneousIdeal.irrelevant (A.gradedSectionsGrading Uo) ≤
      (HomogeneousIdeal.irrelevant _).map φ :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective _
      ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv GQ hUo).surjective)
  have hψ_irr : HomogeneousIdeal.irrelevant _ ≤
      (HomogeneousIdeal.irrelevant (A.gradedSectionsGrading Uo)).map ψ :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective _
      ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv GQ hUo).symm.surjective)
  have hbij_to : Function.Bijective
      (Proj.toTwistingSheaf (A.gradedSectionsGrading Uo) (rfl : (1 : ℤ) = 1) ⊤) :=
    bijective_toTwistingSheaf_of_gradedEquiv φ ψ hφψ hψφ hφ_irr hψ_irr hbij_top
  let isoA_fn := Scheme.Modules.Hom.app
    (eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X GQ 1).symm) U.toOpens
  have hisoA_bij : Function.Bijective isoA_fn := by
    have key : ∀ {M₁ M₂ : Y.Modules} (h : M₁ = M₂),
        Function.Bijective (Scheme.Modules.Hom.app (eqToHom h) U.toOpens) := by
      rintro M₁ _ rfl
      simpa using Function.bijective_id
    exact key _
  let isoG : Γ(A.X 1, U.toOpens) ≃ A.gradedSectionsGrading U.toOpens 1 :=
    { toFun := fun a' ↦ ⟨DirectSum.of (fun n ↦ Γ(A.X n, U.toOpens)) 1 a',
        A.of_mem_gradedSectionsGrading 1 a'⟩
      invFun := fun s ↦ (s.1 1)
      left_inv := fun a' ↦ by
        dsimp only
        exact DirectSum.of_eq_same (β := fun n ↦ Γ(A.X n, U.toOpens)) 1 a'
      right_inv := fun s ↦ Subtype.ext <| by
        obtain ⟨a', ha'⟩ := DirectSum.mem_summand.mp s.2
        dsimp only
        rw [← ha', DirectSum.of_eq_same (β := fun n ↦ Γ(A.X n, U.toOpens)) 1 a'] }
  let eSec_fn : Γ((SheafOfModules.symmetricPower Y.sheaf 1).obj GQ.obj, U.toOpens) →
      A.gradedSectionsGrading U.toOpens 1 := fun a ↦ isoG (isoA_fn a)
  have heSec_bij : Function.Bijective eSec_fn := isoG.bijective.comp hisoA_bij
  let resW_fn := (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1).presheaf.map
    (eqToHom hW).op
  have hresW_bij : Function.Bijective resW_fn := by
    have key : ∀ {V₁ V₂ : (Proj (A.gradedSectionsGrading U.toOpens)).Opens} (h : V₁ = V₂),
        Function.Bijective
          ((Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1).presheaf.map
            (eqToHom h).op) := by
      rintro V₁ _ rfl
      simpa using Function.bijective_id
    exact key hW
  have hfac : ∀ a : Γ((SheafOfModules.symmetricPower Y.sheaf 1).obj GQ.obj, U.toOpens),
      ((A.relativeProjTwistingSheafGlueData 1).π U).app (Y.projectiveBundleToBase GQ ⁻¹ᵁ U.toOpens)
        (Scheme.Modules.Hom.app (Y.projectiveBundleSymToTwistingSheaf GQ 1) U.toOpens a) =
      resW_fn (Proj.toTwistingSheaf (A.gradedSectionsGrading U.toOpens) (rfl : (1 : ℤ) = 1) ⊤
        (eSec_fn a)) := fun a ↦ by
    refine (Y.π_app_projectiveBundleSymToTwistingSheaf_app GQ 1 U a).trans ?_
    exact (Proj.res_toTwistingSheaf (rfl : (1 : ℤ) = 1) (eqToHom hW) (eSec_fn a)).symm
  have hcomp_bij : Function.Bijective (fun a ↦
      ((A.relativeProjTwistingSheafGlueData 1).π U).app (Y.projectiveBundleToBase GQ ⁻¹ᵁ U.toOpens)
        (Scheme.Modules.Hom.app (Y.projectiveBundleSymToTwistingSheaf GQ 1) U.toOpens a)) := by
    have : (fun a ↦
        ((A.relativeProjTwistingSheafGlueData 1).π U).app
          (Y.projectiveBundleToBase GQ ⁻¹ᵁ U.toOpens)
          (Scheme.Modules.Hom.app (Y.projectiveBundleSymToTwistingSheaf GQ 1) U.toOpens a)) =
        resW_fn ∘ Proj.toTwistingSheaf (A.gradedSectionsGrading U.toOpens) (rfl : (1 : ℤ) = 1) ⊤ ∘
          eSec_fn := funext hfac
    rw [this]
    exact hresW_bij.comp (hbij_to.comp heSec_bij)
  exact (hπbij.of_comp_iff' _).mp hcomp_bij

/-- Pushforward of `𝒪_{ℙ_Y(G)}(1)` along `π_G : ℙ_Y(G) ⟶ Y` is canonically isomorphic to `G`
whenever `G` has constant rank `r ≥ 2`. -/
noncomputable def pushforwardProjectiveBundleTwistingOneIso {Y : Scheme.{u}} {r : ℕ}
    (hr : 2 ≤ r) (G : FixedRank Y r) :
    G.obj.obj ≅
      (Scheme.Modules.pushforward (Y.projectiveBundleToBase ((toQuasicoherent Y).obj G.obj))).obj
        (Y.projectiveBundleTwistingSheaf ((toQuasicoherent Y).obj G.obj) 1) :=
  @Iso.trans _ _ _ _ _
    ((SheafOfModules.symmetricPowerOneIso Y.sheaf).symm.app G.obj.obj)
    (@asIso _ _ _ _ (Y.projectiveBundleSymToTwistingSheaf ((toQuasicoherent Y).obj G.obj) 1)
      (isIso_projectiveBundleSymToTwistingSheaf_one hr G))

end PushforwardTwistingOne

end AlgebraicGeometry
