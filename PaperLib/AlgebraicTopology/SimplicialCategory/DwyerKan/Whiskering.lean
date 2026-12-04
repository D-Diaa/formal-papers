module

public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
public import TauCeti.AlgebraicTopology.SimplicialCategory.DwyerKan

import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization

/-!
# Vertex Whiskering and Mapping-Space Homotopy Invariance

For any simplicially enriched category `C` (`[EnrichedCategory SSet.{v} C]`), a vertex
`u : (X ⟶[SSet.{v}] Y) _⦋0⦌` induces enriched precomposition and postcomposition morphisms
`CategoryTheory.vertexPrecomp` and `CategoryTheory.vertexPostcomp` on mapping simplicial sets,
recovering `CategoryTheory.eHomWhiskerRight` and `CategoryTheory.eHomWhiskerLeft` when `C` is a
`SimplicialCategory`. Edges in `X ⟶[SSet.{v}] Y` give simplicial homotopies between the induced
maps (`CategoryTheory.edgePrecompHomotopy`, `CategoryTheory.edgePostcompHomotopy`), so vertices
representing the same morphism in `TauCeti.SimplicialHomotopyCategory` induce homotopic maps on
geometric realizations, and homotopy equivalences induce Kan–Quillen weak equivalences on mapping
simplicial sets.

## Main declarations

- `CategoryTheory.vertexPrecomp`, `CategoryTheory.vertexPostcomp`,
  `CategoryTheory.edgePrecompHomotopy`, `CategoryTheory.edgePostcompHomotopy`: vertex whiskering and
  edge-induced simplicial homotopies on mapping simplicial sets.
- `CategoryTheory.homotopic_toTop_vertexPrecomp_of_homMk_eq`,
  `CategoryTheory.homotopic_toTop_vertexPostcomp_of_homMk_eq`,
  `CategoryTheory.toTopVertexPrecompHomotopyEquiv`,
  `CategoryTheory.toTopVertexPostcompHomotopyEquiv`,
  `CategoryTheory.weakEquivalence_vertexPrecomp_of_isIso_homMk`,
  `CategoryTheory.weakEquivalence_vertexPostcomp_of_isIso_homMk`,
  `CategoryTheory.isIso_homMk_unitHomEquiv_of_isIso`,
  `CategoryTheory.weakEquivalence_eHomWhiskerRight_of_isIso_homMk`,
  `CategoryTheory.weakEquivalence_eHomWhiskerLeft_of_isIso_homMk`: homotopy invariance and
  Kan–Quillen weak equivalences induced by homotopy equivalences.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  Opposite Simplicial TauCeti SimplicialHomotopyCategory

open scoped SSet.modelCategoryQuillen

universe v u u₁

namespace CategoryTheory

section Enriched

variable {C : Type u} [EnrichedCategory SSet.{v} C]

/-- Precomposition on enriched mapping simplicial sets `(Y ⟶[SSet] Z) ⟶ (X ⟶[SSet] Z)` along a
vertex `u : (X ⟶[SSet] Y) _⦋0⦌`. -/
noncomputable def vertexPrecomp {X Y : C} (u : (X ⟶[SSet.{v}] Y) _⦋0⦌) (Z : C) :
    (Y ⟶[SSet.{v}] Z) ⟶ (X ⟶[SSet.{v}] Z) :=
  (λ_ _).inv ≫ (SSet.unitHomEquiv _).symm u ▷ _ ≫ eComp SSet.{v} X Y Z

/-- Explicit monoidal formula for `CategoryTheory.vertexPrecomp`. -/
lemma vertexPrecomp_def {X Y : C} (u : (X ⟶[SSet.{v}] Y) _⦋0⦌) (Z : C) :
    vertexPrecomp u Z =
      (λ_ _).inv ≫ (SSet.unitHomEquiv _).symm u ▷ _ ≫ eComp SSet.{v} X Y Z := (rfl)

/-- Postcomposition on enriched mapping simplicial sets `(W ⟶[SSet] X) ⟶ (W ⟶[SSet] Y)` along a
vertex `u : (X ⟶[SSet] Y) _⦋0⦌`. -/
noncomputable def vertexPostcomp (W : C) {X Y : C} (u : (X ⟶[SSet.{v}] Y) _⦋0⦌) :
    (W ⟶[SSet.{v}] X) ⟶ (W ⟶[SSet.{v}] Y) :=
  (ρ_ _).inv ≫ _ ◁ (SSet.unitHomEquiv _).symm u ≫ eComp SSet.{v} W X Y

/-- Explicit monoidal formula for `CategoryTheory.vertexPostcomp`. -/
lemma vertexPostcomp_def (W : C) {X Y : C} (u : (X ⟶[SSet.{v}] Y) _⦋0⦌) :
    vertexPostcomp W u =
      (ρ_ _).inv ≫ _ ◁ (SSet.unitHomEquiv _).symm u ≫ eComp SSet.{v} W X Y := (rfl)

/-- `vertexPrecomp u Z` coincides with right whiskering in `ForgetEnrichment SSet C`. -/
lemma vertexPrecomp_eq_eHomWhiskerRight {X Y : C} (u : (X ⟶[SSet.{v}] Y) _⦋0⦌) (Z : C) :
    vertexPrecomp u Z =
      eHomWhiskerRight SSet.{v}
        (ForgetEnrichment.homOf SSet.{v} ((SSet.unitHomEquiv _).symm u))
        (ForgetEnrichment.of SSet.{v} Z) := (rfl)

/-- `vertexPostcomp W u` coincides with left whiskering in `ForgetEnrichment SSet C`. -/
lemma vertexPostcomp_eq_eHomWhiskerLeft (W : C) {X Y : C} (u : (X ⟶[SSet.{v}] Y) _⦋0⦌) :
    vertexPostcomp W u =
      eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} W)
        (ForgetEnrichment.homOf SSet.{v} ((SSet.unitHomEquiv _).symm u)) := (rfl)

/-- Action of `vertexPrecomp u Z` on `0`-simplices via enriched composition `eComp`. -/
@[simp, grind =]
lemma vertexPrecomp_app_zero {X Y Z : C} (u : (X ⟶[SSet.{v}] Y) _⦋0⦌)
    (w : (Y ⟶[SSet.{v}] Z) _⦋0⦌) :
    (vertexPrecomp u Z).app (op ⦋0⦌) w = (eComp SSet.{v} X Y Z).app (op ⦋0⦌) (u, w) := by
  rw [vertexPrecomp_def, NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  exact congrArg ((eComp SSet.{v} X Y Z).app (op ⦋0⦌))
    (Prod.ext ((SSet.unitHomEquiv _).apply_symm_apply u) rfl)

/-- Action of `vertexPostcomp W u` on `0`-simplices via enriched composition `eComp`. -/
@[simp, grind =]
lemma vertexPostcomp_app_zero {W X Y : C} (u : (X ⟶[SSet.{v}] Y) _⦋0⦌)
    (w : (W ⟶[SSet.{v}] X) _⦋0⦌) :
    (vertexPostcomp W u).app (op ⦋0⦌) w = (eComp SSet.{v} W X Y).app (op ⦋0⦌) (w, u) := by
  rw [vertexPostcomp_def, NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  exact congrArg ((eComp SSet.{v} W X Y).app (op ⦋0⦌))
    (Prod.ext rfl ((SSet.unitHomEquiv _).apply_symm_apply u))

/-- Action of `vertexPrecomp u Z` on connected components `π₀`. -/
@[grind =]
lemma mapπ₀_vertexPrecomp_mk {X Y Z : C} (u : (X ⟶[SSet.{v}] Y) _⦋0⦌)
    (w : (Y ⟶[SSet.{v}] Z) _⦋0⦌) :
    SSet.mapπ₀ (vertexPrecomp u Z) (SSet.π₀.mk w) =
      SSet.π₀.mk ((eComp SSet.{v} X Y Z).app (op ⦋0⦌) (u, w)) := by
  rw [SSet.mapπ₀_mk, vertexPrecomp_app_zero]

/-- Action of `vertexPostcomp W u` on connected components `π₀`. -/
@[grind =]
lemma mapπ₀_vertexPostcomp_mk {W X Y : C} (u : (X ⟶[SSet.{v}] Y) _⦋0⦌)
    (w : (W ⟶[SSet.{v}] X) _⦋0⦌) :
    SSet.mapπ₀ (vertexPostcomp W u) (SSet.π₀.mk w) =
      SSet.π₀.mk ((eComp SSet.{v} W X Y).app (op ⦋0⦌) (w, u)) := by
  rw [SSet.mapπ₀_mk, vertexPostcomp_app_zero]

private lemma unitHomEquiv_symm_app {K L : SSet.{v}} (g : K ⟶ L) (u : K _⦋0⦌) :
    (SSet.unitHomEquiv L).symm (g.app (op ⦋0⦌) u) = (SSet.unitHomEquiv K).symm u ≫ g := by
  apply (SSet.unitHomEquiv L).injective
  rw [Equiv.apply_symm_apply]
  change g.app (op ⦋0⦌) u = g.app (op ⦋0⦌) (((SSet.unitHomEquiv K).symm u).app (op ⦋0⦌) PUnit.unit)
  rw [show ((SSet.unitHomEquiv K).symm u).app (op ⦋0⦌) PUnit.unit = u from
    (SSet.unitHomEquiv K).apply_symm_apply u]

private lemma unitHomEquiv_symm_eId_app (X : C) :
    (SSet.unitHomEquiv (X ⟶[SSet.{v}] X)).symm ((eId SSet.{v} X).app (op ⦋0⦌) PUnit.unit) =
      eId SSet.{v} X :=
  (SSet.unitHomEquiv _).symm_apply_apply (eId SSet.{v} X)

private lemma unitHomEquiv_symm_eComp_app {X Y Z : C} (u : (X ⟶[SSet.{v}] Y) _⦋0⦌)
    (w : (Y ⟶[SSet.{v}] Z) _⦋0⦌) :
    (SSet.unitHomEquiv (X ⟶[SSet.{v}] Z)).symm ((eComp SSet.{v} X Y Z).app (op ⦋0⦌) (u, w)) =
      (λ_ (𝟙_ SSet.{v})).inv ≫
        ((SSet.unitHomEquiv _).symm u ⊗ₘ (SSet.unitHomEquiv _).symm w) ≫
          eComp SSet.{v} X Y Z := by
  apply (SSet.unitHomEquiv _).injective
  rw [Equiv.apply_symm_apply]
  change _ = ((λ_ (𝟙_ SSet.{v})).inv ≫
    ((SSet.unitHomEquiv _).symm u ⊗ₘ (SSet.unitHomEquiv _).symm w) ≫
      eComp SSet.{v} X Y Z).app (op ⦋0⦌) PUnit.unit
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  exact congrArg ((eComp SSet.{v} X Y Z).app (op ⦋0⦌))
    (Prod.ext ((SSet.unitHomEquiv _).apply_symm_apply u).symm
      ((SSet.unitHomEquiv _).apply_symm_apply w).symm)

/-- Precomposing along the enriched identity vertex is the identity on `X ⟶[SSet] Z`. -/
@[grind =]
lemma vertexPrecomp_eId (X Z : C) :
    vertexPrecomp ((eId SSet.{v} X).app (op ⦋0⦌) PUnit.unit) Z = 𝟙 (X ⟶[SSet.{v}] Z) := by
  rw [vertexPrecomp_eq_eHomWhiskerRight, unitHomEquiv_symm_eId_app, ForgetEnrichment.homOf_eId,
    eHomWhiskerRight_id]
  rfl

/-- Precomposing along an enriched composite of vertices reverses composition order. -/
@[reassoc]
lemma vertexPrecomp_eComp {X Y Z : C} (u : (X ⟶[SSet.{v}] Y) _⦋0⦌) (w : (Y ⟶[SSet.{v}] Z) _⦋0⦌)
    (W : C) :
    vertexPrecomp ((eComp SSet.{v} X Y Z).app (op ⦋0⦌) (u, w)) W =
      vertexPrecomp w W ≫ vertexPrecomp u W := by
  rw [vertexPrecomp_eq_eHomWhiskerRight, unitHomEquiv_symm_eComp_app, ForgetEnrichment.homOf_comp,
    eHomWhiskerRight_comp]
  rfl

/-- Postcomposing along the enriched identity vertex is the identity on `W ⟶[SSet] X`. -/
@[grind =]
lemma vertexPostcomp_eId (W X : C) :
    vertexPostcomp W ((eId SSet.{v} X).app (op ⦋0⦌) PUnit.unit) = 𝟙 (W ⟶[SSet.{v}] X) := by
  rw [vertexPostcomp_eq_eHomWhiskerLeft, unitHomEquiv_symm_eId_app, ForgetEnrichment.homOf_eId,
    eHomWhiskerLeft_id]
  rfl

/-- Postcomposing along an enriched composite of vertices preserves composition order. -/
@[reassoc]
lemma vertexPostcomp_eComp (W : C) {X Y Z : C} (u : (X ⟶[SSet.{v}] Y) _⦋0⦌)
    (w : (Y ⟶[SSet.{v}] Z) _⦋0⦌) :
    vertexPostcomp W ((eComp SSet.{v} X Y Z).app (op ⦋0⦌) (u, w)) =
      vertexPostcomp W u ≫ vertexPostcomp W w := by
  rw [vertexPostcomp_eq_eHomWhiskerLeft, unitHomEquiv_symm_eComp_app, ForgetEnrichment.homOf_comp,
    eHomWhiskerLeft_comp]
  rfl

/-- Interchange law between enriched vertex postcomposition and vertex precomposition. -/
@[reassoc]
lemma vertexPostcomp_comp_vertexPrecomp {X X' Y Y' : C} (u : (X ⟶[SSet.{v}] X') _⦋0⦌)
    (w : (Y ⟶[SSet.{v}] Y') _⦋0⦌) :
    vertexPostcomp X' w ≫ vertexPrecomp u Y' = vertexPrecomp u Y ≫ vertexPostcomp X w :=
  eHom_whisker_exchange SSet.{v}
    (ForgetEnrichment.homOf SSet.{v} ((SSet.unitHomEquiv _).symm u))
    (ForgetEnrichment.homOf SSet.{v} ((SSet.unitHomEquiv _).symm w))

/-- Naturality of `vertexPrecomp` with respect to an enriched functor `F`. -/
@[reassoc]
lemma EnrichedFunctor.map_comp_vertexPrecomp {D : Type u₁} [EnrichedCategory SSet.{v} D]
    (F : EnrichedFunctor SSet.{v} C D) {X Y : C} (u : (X ⟶[SSet.{v}] Y) _⦋0⦌) (Z : C) :
    F.map Y Z ≫ vertexPrecomp ((F.map X Y).app (op ⦋0⦌) u) (F.obj Z) =
      vertexPrecomp u Z ≫ F.map X Z := by
  rw [vertexPrecomp_def, vertexPrecomp_def, unitHomEquiv_symm_app, leftUnitor_inv_naturality_assoc,
    comp_whiskerRight_assoc, whisker_exchange_assoc, ← tensorHom_def'_assoc, ← F.map_comp,
    Category.assoc, Category.assoc]

/-- Naturality of `vertexPostcomp` with respect to an enriched functor `F`. -/
@[reassoc]
lemma EnrichedFunctor.map_comp_vertexPostcomp {D : Type u₁} [EnrichedCategory SSet.{v} D]
    (F : EnrichedFunctor SSet.{v} C D) (W : C) {X Y : C} (u : (X ⟶[SSet.{v}] Y) _⦋0⦌) :
    F.map W X ≫ vertexPostcomp (F.obj W) ((F.map X Y).app (op ⦋0⦌) u) =
      vertexPostcomp W u ≫ F.map W Y := by
  rw [vertexPostcomp_def, vertexPostcomp_def, unitHomEquiv_symm_app,
    rightUnitor_inv_naturality_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    ← whisker_exchange_assoc, ← tensorHom_def_assoc, ← F.map_comp, Category.assoc, Category.assoc]

private lemma yonedaEquiv_symm_zero_eq_toUnit_comp {M : SSet.{v}} (u : M _⦋0⦌) :
    (SSet.yonedaEquiv (n := ⦋0⦌)).symm u = toUnit Δ[0] ≫ (SSet.unitHomEquiv M).symm u := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  rcases SSet.yonedaEquiv (toUnit (Δ[0] : SSet.{v})) with ⟨⟩
  exact ((SSet.unitHomEquiv M).apply_symm_apply u).symm

private lemma end_comp_id_tensorHom_yonedaEquiv_symm {K M : SSet.{v}} {s : M _⦋1⦌} {u : M _⦋0⦌}
    {ι : K ⟶ K ⊗ Δ[1]} {i : Fin 2} (hι : K ◁ SSet.stdSimplex.δ i = fst K Δ[0] ≫ ι)
    (hδ : SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm s = SSet.yonedaEquiv.symm u) :
    ι ≫ (𝟙 K ⊗ₘ SSet.yonedaEquiv.symm s) = (ρ_ K).inv ≫ K ◁ (SSet.unitHomEquiv M).symm u := by
  rw [id_tensorHom, ← cancel_epi (fst K Δ[0]), ← Category.assoc, ← hι,
    ← MonoidalCategory.whiskerLeft_comp, hδ, yonedaEquiv_symm_zero_eq_toUnit_comp,
    MonoidalCategory.whiskerLeft_comp]
  have hunit : K ◁ toUnit (Δ[0] : SSet.{v}) = fst K Δ[0] ≫ (ρ_ K).inv :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (toUnit_unique _ _)
  rw [hunit, Category.assoc]

private lemma end_comp_braiding_tensorHom_yonedaEquiv_symm {K M : SSet.{v}} {s : M _⦋1⦌}
    {u : M _⦋0⦌} {ι : K ⟶ K ⊗ Δ[1]} {i : Fin 2} (hι : K ◁ SSet.stdSimplex.δ i = fst K Δ[0] ≫ ι)
    (hδ : SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm s = SSet.yonedaEquiv.symm u) :
    ι ≫ (β_ K Δ[1]).hom ≫ (SSet.yonedaEquiv.symm s ⊗ₘ 𝟙 K) =
      (λ_ K).inv ≫ (SSet.unitHomEquiv M).symm u ▷ K := by
  rw [← BraidedCategory.braiding_naturality, ← Category.assoc,
    end_comp_id_tensorHom_yonedaEquiv_symm hι hδ, Category.assoc,
    BraidedCategory.braiding_naturality_right, ← Category.assoc]
  congr 1

/-- An edge `e : SSet.Edge u w` in `X ⟶[SSet] Y` induces a simplicial homotopy from
`vertexPrecomp u Z` to `vertexPrecomp w Z`. -/
noncomputable def edgePrecompHomotopy {X Y : C} {u w : (X ⟶[SSet.{v}] Y) _⦋0⦌}
    (e : SSet.Edge u w) (Z : C) :
    SSet.Homotopy (vertexPrecomp u Z) (vertexPrecomp w Z) :=
  SSet.Homotopy.mk'
    ((β_ (Y ⟶[SSet.{v}] Z) Δ[1]).hom ≫
      (SSet.yonedaEquiv.symm e.edge ⊗ₘ 𝟙 (Y ⟶[SSet.{v}] Z)) ≫ eComp SSet.{v} X Y Z)
    (by
      rw [← Category.assoc, ← Category.assoc]
      have h := end_comp_braiding_tensorHom_yonedaEquiv_symm
        (SSet.whiskerLeft_stdSimplex_δ_one (Y ⟶[SSet.{v}] Z))
        (SSet.Edge.δ_one_yonedaEquiv_symm e)
      rw [← Category.assoc] at h
      rw [h, Category.assoc, vertexPrecomp_def])
    (by
      rw [← Category.assoc, ← Category.assoc]
      have h := end_comp_braiding_tensorHom_yonedaEquiv_symm
        (SSet.whiskerLeft_stdSimplex_δ_zero (Y ⟶[SSet.{v}] Z))
        (SSet.Edge.δ_zero_yonedaEquiv_symm e)
      rw [← Category.assoc] at h
      rw [h, Category.assoc, vertexPrecomp_def])

/-- Underlying cylinder morphism of `edgePrecompHomotopy e Z`. -/
@[simp, grind =]
lemma edgePrecompHomotopy_h {X Y : C} {u w : (X ⟶[SSet.{v}] Y) _⦋0⦌}
    (e : SSet.Edge u w) (Z : C) :
    (edgePrecompHomotopy e Z).h =
      (β_ (Y ⟶[SSet.{v}] Z) Δ[1]).hom ≫
        (SSet.yonedaEquiv.symm e.edge ⊗ₘ 𝟙 (Y ⟶[SSet.{v}] Z)) ≫ eComp SSet.{v} X Y Z := (rfl)

/-- An edge `e : SSet.Edge u w` in `X ⟶[SSet] Y` induces a simplicial homotopy from
`vertexPostcomp W u` to `vertexPostcomp W w`. -/
noncomputable def edgePostcompHomotopy (W : C) {X Y : C} {u w : (X ⟶[SSet.{v}] Y) _⦋0⦌}
    (e : SSet.Edge u w) :
    SSet.Homotopy (vertexPostcomp W u) (vertexPostcomp W w) :=
  SSet.Homotopy.mk'
    ((𝟙 (W ⟶[SSet.{v}] X) ⊗ₘ SSet.yonedaEquiv.symm e.edge) ≫ eComp SSet.{v} W X Y)
    (by
      rw [← Category.assoc, end_comp_id_tensorHom_yonedaEquiv_symm
        (SSet.whiskerLeft_stdSimplex_δ_one _) (SSet.Edge.δ_one_yonedaEquiv_symm e),
        Category.assoc, vertexPostcomp_def])
    (by
      rw [← Category.assoc, end_comp_id_tensorHom_yonedaEquiv_symm
        (SSet.whiskerLeft_stdSimplex_δ_zero _) (SSet.Edge.δ_zero_yonedaEquiv_symm e),
        Category.assoc, vertexPostcomp_def])

/-- Underlying cylinder morphism of `edgePostcompHomotopy W e`. -/
@[simp, grind =]
lemma edgePostcompHomotopy_h (W : C) {X Y : C} {u w : (X ⟶[SSet.{v}] Y) _⦋0⦌}
    (e : SSet.Edge u w) :
    (edgePostcompHomotopy W e).h =
      (𝟙 (W ⟶[SSet.{v}] X) ⊗ₘ SSet.yonedaEquiv.symm e.edge) ≫ eComp SSet.{v} W X Y := (rfl)

/-- Vertices of `X ⟶[SSet] Y` defining the same morphism in `SimplicialHomotopyCategory C` induce
homotopic continuous maps on geometric realizations of mapping spaces under precomposition. -/
theorem homotopic_toTop_vertexPrecomp_of_homMk_eq {X Y : C} {u w : (X ⟶[SSet.{v}] Y) _⦋0⦌}
    (h : SimplicialHomotopyCategory.homMk u = SimplicialHomotopyCategory.homMk w) (Z : C) :
    (SSet.toTop.map (vertexPrecomp u Z)).hom.Homotopic
      (SSet.toTop.map (vertexPrecomp w Z)).hom := by
  rw [SimplicialHomotopyCategory.homMk_eq_homMk_iff] at h
  induction h with
  | rel _ _ he => obtain ⟨e⟩ := he; exact ⟨(edgePrecompHomotopy e Z).toTop⟩
  | refl _ => exact ContinuousMap.Homotopic.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Vertices of `X ⟶[SSet] Y` defining the same morphism in `SimplicialHomotopyCategory C` induce
homotopic continuous maps on geometric realizations of mapping spaces under postcomposition. -/
theorem homotopic_toTop_vertexPostcomp_of_homMk_eq (W : C) {X Y : C}
    {u w : (X ⟶[SSet.{v}] Y) _⦋0⦌}
    (h : SimplicialHomotopyCategory.homMk u = SimplicialHomotopyCategory.homMk w) :
    (SSet.toTop.map (vertexPostcomp W u)).hom.Homotopic
      (SSet.toTop.map (vertexPostcomp W w)).hom := by
  rw [SimplicialHomotopyCategory.homMk_eq_homMk_iff] at h
  induction h with
  | rel _ _ he => obtain ⟨e⟩ := he; exact ⟨(edgePostcompHomotopy W e).toTop⟩
  | refl _ => exact ContinuousMap.Homotopic.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma homotopic_id_toTop_vertexPrecomp {X Y : C} (u : (X ⟶[SSet.{v}] Y) _⦋0⦌)
    (w : (Y ⟶[SSet.{v}] X) _⦋0⦌)
    (hwu : SimplicialHomotopyCategory.homMk w ≫ SimplicialHomotopyCategory.homMk u = 𝟙 (of Y))
    (Z : C) :
    ((SSet.toTop.map (vertexPrecomp w Z)).hom.comp
      (SSet.toTop.map (vertexPrecomp u Z)).hom).Homotopic
      (ContinuousMap.id |(Y ⟶[SSet.{v}] Z)|) := by
  rw [← TopCat.hom_comp, ← SSet.toTop.map_comp, ← vertexPrecomp_eComp]
  have h : SimplicialHomotopyCategory.homMk ((eComp SSet.{v} Y X Y).app (op ⦋0⦌) (w, u)) =
      SimplicialHomotopyCategory.homMk ((eId SSet.{v} Y).app (op ⦋0⦌) PUnit.unit) := by
    rw [← SimplicialHomotopyCategory.homMk_comp_homMk, hwu, SimplicialHomotopyCategory.homMk_eId]
  have hh := homotopic_toTop_vertexPrecomp_of_homMk_eq h Z
  rwa [vertexPrecomp_eId, SSet.toTop.map_id, TopCat.hom_id] at hh

private lemma homotopic_id_toTop_vertexPostcomp (W : C) {X Y : C} (u : (X ⟶[SSet.{v}] Y) _⦋0⦌)
    (w : (Y ⟶[SSet.{v}] X) _⦋0⦌)
    (huw : SimplicialHomotopyCategory.homMk u ≫ SimplicialHomotopyCategory.homMk w = 𝟙 (of X)) :
    ((SSet.toTop.map (vertexPostcomp W w)).hom.comp
      (SSet.toTop.map (vertexPostcomp W u)).hom).Homotopic
      (ContinuousMap.id |(W ⟶[SSet.{v}] X)|) := by
  rw [← TopCat.hom_comp, ← SSet.toTop.map_comp, ← vertexPostcomp_eComp]
  have h : SimplicialHomotopyCategory.homMk ((eComp SSet.{v} X Y X).app (op ⦋0⦌) (u, w)) =
      SimplicialHomotopyCategory.homMk ((eId SSet.{v} X).app (op ⦋0⦌) PUnit.unit) := by
    rw [← SimplicialHomotopyCategory.homMk_comp_homMk, huw, SimplicialHomotopyCategory.homMk_eId]
  have hh := homotopic_toTop_vertexPostcomp_of_homMk_eq W h
  rwa [vertexPostcomp_eId, SSet.toTop.map_id, TopCat.hom_id] at hh

/-- If `SimplicialHomotopyCategory.homMk u` is an isomorphism, geometric realization of
`vertexPrecomp u Z` underlies a homotopy equivalence of mapping spaces. -/
noncomputable def toTopVertexPrecompHomotopyEquiv {X Y : C} {u : (X ⟶[SSet.{v}] Y) _⦋0⦌}
    (hu : IsIso (SimplicialHomotopyCategory.homMk u)) (Z : C) :
    ContinuousMap.HomotopyEquiv |(Y ⟶[SSet.{v}] Z)| |(X ⟶[SSet.{v}] Z)| :=
  let invHom := @inv _ _ _ _ (SimplicialHomotopyCategory.homMk u) hu
  let w := (SimplicialHomotopyCategory.homMk_surjective (X := Y) (Y := X) invHom).choose
  have hw : SimplicialHomotopyCategory.homMk w = invHom :=
    (SimplicialHomotopyCategory.homMk_surjective invHom).choose_spec
  { toFun := (SSet.toTop.map (vertexPrecomp u Z)).hom
    invFun := (SSet.toTop.map (vertexPrecomp w Z)).hom
    left_inv := homotopic_id_toTop_vertexPrecomp u w (by rw [hw, IsIso.inv_hom_id]) Z
    right_inv := homotopic_id_toTop_vertexPrecomp w u (by rw [hw, IsIso.hom_inv_id]) Z }

/-- The forward map of `toTopVertexPrecompHomotopyEquiv hu Z` is the geometric realization of
`vertexPrecomp u Z`. -/
@[simp]
lemma toTopVertexPrecompHomotopyEquiv_toFun {X Y : C} {u : (X ⟶[SSet.{v}] Y) _⦋0⦌}
    (hu : IsIso (SimplicialHomotopyCategory.homMk u)) (Z : C) :
    (toTopVertexPrecompHomotopyEquiv hu Z).toFun = (SSet.toTop.map (vertexPrecomp u Z)).hom := (rfl)

/-- If `SimplicialHomotopyCategory.homMk u` is an isomorphism, geometric realization of
`vertexPostcomp W u` underlies a homotopy equivalence of mapping spaces. -/
noncomputable def toTopVertexPostcompHomotopyEquiv (W : C) {X Y : C}
    {u : (X ⟶[SSet.{v}] Y) _⦋0⦌} (hu : IsIso (SimplicialHomotopyCategory.homMk u)) :
    ContinuousMap.HomotopyEquiv |(W ⟶[SSet.{v}] X)| |(W ⟶[SSet.{v}] Y)| :=
  let invHom := @inv _ _ _ _ (SimplicialHomotopyCategory.homMk u) hu
  let w := (SimplicialHomotopyCategory.homMk_surjective (X := Y) (Y := X) invHom).choose
  have hw : SimplicialHomotopyCategory.homMk w = invHom :=
    (SimplicialHomotopyCategory.homMk_surjective invHom).choose_spec
  { toFun := (SSet.toTop.map (vertexPostcomp W u)).hom
    invFun := (SSet.toTop.map (vertexPostcomp W w)).hom
    left_inv := homotopic_id_toTop_vertexPostcomp W u w (by rw [hw, IsIso.hom_inv_id])
    right_inv := homotopic_id_toTop_vertexPostcomp W w u (by rw [hw, IsIso.inv_hom_id]) }

/-- The forward map of `toTopVertexPostcompHomotopyEquiv W hu` is the geometric realization of
`vertexPostcomp W u`. -/
@[simp]
lemma toTopVertexPostcompHomotopyEquiv_toFun (W : C) {X Y : C} {u : (X ⟶[SSet.{v}] Y) _⦋0⦌}
    (hu : IsIso (SimplicialHomotopyCategory.homMk u)) :
    (toTopVertexPostcompHomotopyEquiv W hu).toFun =
      (SSet.toTop.map (vertexPostcomp W u)).hom := (rfl)

/-- If `SimplicialHomotopyCategory.homMk u` is an isomorphism, precomposition `vertexPrecomp u Z`
is a Kan–Quillen weak equivalence of mapping simplicial sets. -/
theorem weakEquivalence_vertexPrecomp_of_isIso_homMk {X Y : C} {u : (X ⟶[SSet.{v}] Y) _⦋0⦌}
    (hu : IsIso (SimplicialHomotopyCategory.homMk u)) (Z : C) :
    WeakEquivalence (vertexPrecomp u Z) :=
  (SSet.modelCategoryQuillen.weakEquivalence_iff _).2
    (toTopVertexPrecompHomotopyEquiv hu Z).isWeakHomotopyEquivalence

/-- If `SimplicialHomotopyCategory.homMk u` is an isomorphism, postcomposition `vertexPostcomp W u`
is a Kan–Quillen weak equivalence of mapping simplicial sets. -/
theorem weakEquivalence_vertexPostcomp_of_isIso_homMk (W : C) {X Y : C}
    {u : (X ⟶[SSet.{v}] Y) _⦋0⦌} (hu : IsIso (SimplicialHomotopyCategory.homMk u)) :
    WeakEquivalence (vertexPostcomp W u) :=
  (SSet.modelCategoryQuillen.weakEquivalence_iff _).2
    (toTopVertexPostcompHomotopyEquiv W hu).isWeakHomotopyEquivalence

private lemma homMk_unitHomEquiv_comp_eq_id {X Y : C} (a : 𝟙_ SSet.{v} ⟶ X ⟶[SSet.{v}] Y)
    (b : 𝟙_ SSet.{v} ⟶ Y ⟶[SSet.{v}] X)
    (hab : ForgetEnrichment.homOf SSet.{v} a ≫ ForgetEnrichment.homOf SSet.{v} b =
      𝟙 (ForgetEnrichment.of SSet.{v} X)) :
    SimplicialHomotopyCategory.homMk (SSet.unitHomEquiv _ a) ≫
      SimplicialHomotopyCategory.homMk (SSet.unitHomEquiv _ b) = 𝟙 (of X) := by
  rw [SimplicialHomotopyCategory.homMk_comp_homMk, ← SimplicialHomotopyCategory.homMk_eId]
  congr 1
  apply (SSet.unitHomEquiv _).symm.injective
  rw [unitHomEquiv_symm_eComp_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    unitHomEquiv_symm_eId_app]
  have hcomp := congrArg (ForgetEnrichment.homTo SSet.{v}) hab
  rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf,
    ForgetEnrichment.homTo_id, Category.assoc] at hcomp
  exact hcomp

/-- An isomorphism in `ForgetEnrichment SSet C` projects to an isomorphism in
`SimplicialHomotopyCategory C`. -/
theorem isIso_homMk_unitHomEquiv_of_isIso {X Y : C} (a : 𝟙_ SSet.{v} ⟶ X ⟶[SSet.{v}] Y)
    [IsIso (ForgetEnrichment.homOf SSet.{v} a)] :
    IsIso (SimplicialHomotopyCategory.homMk (SSet.unitHomEquiv _ a)) := by
  let aInv : 𝟙_ SSet.{v} ⟶ Y ⟶[SSet.{v}] X :=
    ForgetEnrichment.homTo SSet.{v} (inv (ForgetEnrichment.homOf SSet.{v} a))
  exact ⟨⟨SimplicialHomotopyCategory.homMk (SSet.unitHomEquiv _ aInv),
    homMk_unitHomEquiv_comp_eq_id a aInv (IsIso.hom_inv_id (ForgetEnrichment.homOf SSet.{v} a)),
    homMk_unitHomEquiv_comp_eq_id aInv a (IsIso.inv_hom_id (ForgetEnrichment.homOf SSet.{v} a))⟩⟩

end Enriched

section SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- In a `SimplicialCategory`, `vertexPrecomp` along `homEquiv' X Y f` equals
`eHomWhiskerRight SSet f Z`. -/
@[simp, grind =]
lemma vertexPrecomp_homEquiv' {X Y : C} (f : X ⟶ Y) (Z : C) :
    vertexPrecomp (SimplicialCategory.homEquiv' X Y f) Z = eHomWhiskerRight SSet.{v} f Z := by
  rw [vertexPrecomp_def, SimplicialCategory.homEquiv', Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- In a `SimplicialCategory`, `vertexPostcomp` along `homEquiv' X Y f` equals
`eHomWhiskerLeft SSet W f`. -/
@[simp, grind =]
lemma vertexPostcomp_homEquiv' (W : C) {X Y : C} (f : X ⟶ Y) :
    vertexPostcomp W (SimplicialCategory.homEquiv' X Y f) = eHomWhiskerLeft SSet.{v} W f := by
  rw [vertexPostcomp_def, SimplicialCategory.homEquiv', Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The identity morphism `𝟙 X` projects to the identity morphism in
`SimplicialHomotopyCategory C`. -/
@[grind =]
lemma homMk_homEquiv'_id (X : C) :
    SimplicialHomotopyCategory.homMk (SimplicialCategory.homEquiv' X X (𝟙 X)) = 𝟙 (of X) := by
  rw [SimplicialCategory.homEquiv', Equiv.trans_apply, eHomEquiv_id]
  exact SimplicialHomotopyCategory.homMk_eId X

/-- Composition in a `SimplicialCategory` projects to composition in
`SimplicialHomotopyCategory C`. -/
@[simp]
lemma homMk_homEquiv'_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    SimplicialHomotopyCategory.homMk (SimplicialCategory.homEquiv' X Z (f ≫ g)) =
      SimplicialHomotopyCategory.homMk (SimplicialCategory.homEquiv' X Y f) ≫
        SimplicialHomotopyCategory.homMk (SimplicialCategory.homEquiv' Y Z g) := by
  rw [SimplicialHomotopyCategory.homMk_comp_homMk]
  congr 1
  rw [SimplicialCategory.homEquiv', Equiv.trans_apply, eHomEquiv_comp]
  rfl

/-- Any isomorphism in a `SimplicialCategory` projects to an isomorphism in
`SimplicialHomotopyCategory`. -/
instance isIso_homMk_homEquiv'_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] :
    IsIso (SimplicialHomotopyCategory.homMk (SimplicialCategory.homEquiv' X Y f)) :=
  ⟨⟨SimplicialHomotopyCategory.homMk (SimplicialCategory.homEquiv' Y X (inv f)),
    by rw [← homMk_homEquiv'_comp, IsIso.hom_inv_id, homMk_homEquiv'_id],
    by rw [← homMk_homEquiv'_comp, IsIso.inv_hom_id, homMk_homEquiv'_id]⟩⟩

/-- In a `SimplicialCategory`, precomposition `eHomWhiskerRight SSet f Z` along any morphism `f`
whose homotopy class is an isomorphism is a Kan–Quillen weak equivalence. -/
theorem weakEquivalence_eHomWhiskerRight_of_isIso_homMk {X Y : C} {f : X ⟶ Y}
    (hf : IsIso (SimplicialHomotopyCategory.homMk (SimplicialCategory.homEquiv' X Y f))) (Z : C) :
    WeakEquivalence (eHomWhiskerRight SSet.{v} f Z) := by
  rw [← vertexPrecomp_homEquiv']
  exact weakEquivalence_vertexPrecomp_of_isIso_homMk hf Z

/-- In a `SimplicialCategory`, postcomposition `eHomWhiskerLeft SSet W f` along any morphism `f`
whose homotopy class is an isomorphism is a Kan–Quillen weak equivalence. -/
theorem weakEquivalence_eHomWhiskerLeft_of_isIso_homMk (W : C) {X Y : C} {f : X ⟶ Y}
    (hf : IsIso (SimplicialHomotopyCategory.homMk (SimplicialCategory.homEquiv' X Y f))) :
    WeakEquivalence (eHomWhiskerLeft SSet.{v} W f) := by
  rw [← vertexPostcomp_homEquiv']
  exact weakEquivalence_vertexPostcomp_of_isIso_homMk W hf

/-- Right whiskering along an isomorphism in a `SimplicialCategory` is a Kan–Quillen weak
equivalence. -/
instance weakEquivalence_eHomWhiskerRight_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] (Z : C) :
    WeakEquivalence (eHomWhiskerRight SSet.{v} f Z) :=
  weakEquivalence_eHomWhiskerRight_of_isIso_homMk inferInstance Z

/-- Left whiskering along an isomorphism in a `SimplicialCategory` is a Kan–Quillen weak
equivalence. -/
instance weakEquivalence_eHomWhiskerLeft_of_isIso (W : C) {X Y : C} (f : X ⟶ Y) [IsIso f] :
    WeakEquivalence (eHomWhiskerLeft SSet.{v} W f) :=
  weakEquivalence_eHomWhiskerLeft_of_isIso_homMk W inferInstance

end SimplicialCategory

end CategoryTheory
