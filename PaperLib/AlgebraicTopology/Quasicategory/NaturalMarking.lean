module

public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom
public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.Anodyne
public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.MappingSpace

import PaperLib.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# Natural Markings, Fibrant Marked Simplicial Sets, and Marked Mapping Cores

This module defines the natural marking functor `X ↦ X♮` on simplicial sets, characterizes
fibrant objects in `TauCeti.MarkedSSet` with respect to `markedAnodyneExtensions`, and identifies
the sharp
marked mapping space `Map♯(K♭, C♮)` with the maximal Kan core `(Fun(K, C))≃`.

1. **Natural marking by equivalences**: `TauCeti.MarkedSSet.naturalMarking` equips `X` with
   `X.core.obj (op ⦋1⦌)`, coinciding with `sharp.obj K` when `K` is a Kan complex
   (`TauCeti.MarkedSSet.naturalMarking_obj_of_kanComplex`), and factoring `flatToSharp` via
   `flatToNaturalMarking` and `naturalMarkingToSharp`.
2. **Characterization of fibrant marked simplicial sets**: `X : MarkedSSet` satisfies
   `markedAnodyneExtensions.rlp (toUnit X)` if and only if `X.toSSet` is a quasicategory and
   `X = naturalMarking.obj X.toSSet` (`TauCeti.MarkedSSet.rlp_markedAnodyneExtensions_toUnit_iff`).
3. **Marked mapping spaces and maximal Kan cores**: `(mapFlat (flat.obj K)).obj Y` is canonically
   isomorphic to `(ihom K).obj Y.toSSet` (`TauCeti.MarkedSSet.mapFlatFlatIso`), and for any
   quasicategory `C`, `(mapSharp (flat.obj K)).obj (naturalMarking.obj C)` is canonically
   isomorphic to `(((ihom K).obj C).core : SSet)`
   (`TauCeti.MarkedSSet.mapSharpFlatNaturalIsoCore`), hence is a Kan complex
   (`TauCeti.MarkedSSet.instKanComplexMapSharpFlatNatural`).

## Main declarations

- `TauCeti.MarkedSSet.naturalMarking`, `TauCeti.MarkedSSet.mem_naturalMarking_marked_iff`,
  `TauCeti.MarkedSSet.naturalMarking_obj_of_kanComplex`, `TauCeti.MarkedSSet.flatToNaturalMarking`,
  `TauCeti.MarkedSSet.naturalMarkingToSharp`,
  `TauCeti.MarkedSSet.rlp_markedAnodyneExtensions_toUnit_iff`: natural marking functor and
  characterization of fibrant edge-marked simplicial sets.
- `TauCeti.MarkedSSet.mapFlatFlatIso`, `TauCeti.MarkedSSet.ihomObjEquiv_mapFlatFlatIso_hom_app`,
  `TauCeti.MarkedSSet.mapFlat_objEquiv_mapFlatFlatIso_inv_app`,
  `TauCeti.MarkedSSet.range_mapSharpToMapFlat_comp_mapFlatFlatIso`,
  `TauCeti.MarkedSSet.mapSharpFlatNaturalIsoCore`,
  `TauCeti.MarkedSSet.instKanComplexMapSharpFlatNatural`: marked mapping-space isomorphisms with
  `Fun(K, Y)` and `(Fun(K, C))≃`, and the resulting `KanComplex` instance.
- `TauCeti.MarkedSSet.fibrant_naturalMarking_and_not_fibrant_sharp_stdSimplex_one`,
  `TauCeti.MarkedSSet.fibrant_naturalMarking_and_not_fibrant_flat_coherentIso`: separating
  witnesses for fibrant markings on `Δ[1]` and `coherentIso`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  Simplicial HomotopicalAlgebra MorphismProperty

open scoped SSet.modelCategoryQuillen

universe u

namespace TauCeti.MarkedSSet

section NaturalMarking

/-- The natural marking functor `X ↦ X♮` sending each simplicial set `X` to `X` marked at its
equivalences (`X.core.obj (op ⦋1⦌)`). -/
@[expose, simps obj_toSSet map_hom]
def naturalMarking : SSet.{u} ⥤ MarkedSSet.{u} where
  obj X :=
    { toSSet := X
      marked := X.core.obj (op ⦋1⦌)
      σ_mem_marked x := by
        rw [← SSet.Edge.id_edge]
        exact (SSet.Edge.edge_mem_core_iff (.id x)).2 (SSet.Edge.isEquivalence_id x) }
  map {X Y} f :=
    ⟨f, fun e he ↦ by
      rw [← SSet.Edge.mk'_edge (f.app _ e), SSet.Edge.edge_mem_core_iff]
      have he_eq : (SSet.Edge.mk' e).IsEquivalence :=
        (SSet.Edge.edge_mem_core_iff (SSet.Edge.mk' e)).1 he
      exact (SSet.Edge.isEquivalence_iff_of_edge_eq
        (e := SSet.Edge.mk' (f.app _ e)) (e' := (SSet.Edge.mk' e).map f) rfl).2 (he_eq.map f)⟩

/-- Unfolding equation for the marked edges of `naturalMarking.obj X`. -/
lemma naturalMarking_def (X : SSet.{u}) :
    (naturalMarking.obj X).marked = X.core.obj (op ⦋1⦌) := rfl

/-- A `1`-simplex `e` of `X` is marked in `naturalMarking.obj X` iff `SSet.Edge.mk' e` is an
equivalence in `X`. -/
@[simp, grind =]
lemma mem_naturalMarking_marked_iff {X : SSet.{u}} {e : X _⦋1⦌} :
    e ∈ (naturalMarking.obj X).marked ↔ (SSet.Edge.mk' e).IsEquivalence :=
  SSet.Edge.edge_mem_core_iff (SSet.Edge.mk' e)

/-- An edge `e : X.Edge x₀ x₁` has `e.edge` marked in `naturalMarking.obj X` iff `e` is an
equivalence in `X`. -/
lemma mem_naturalMarking_marked_edge_iff {X : SSet.{u}} {x₀ x₁ : X _⦋0⦌}
    (e : X.Edge x₀ x₁) :
    e.edge ∈ (naturalMarking.obj X).marked ↔ e.IsEquivalence :=
  SSet.Edge.edge_mem_core_iff e

/-- An edge-marked simplicial set `X` equals `naturalMarking.obj X.toSSet` iff its marked edges
are precisely the equivalences of `X.toSSet`. -/
lemma eq_naturalMarking_obj_iff (X : MarkedSSet.{u}) :
    X = naturalMarking.obj X.toSSet ↔
      ∀ e : X.toSSet _⦋1⦌, e ∈ X.marked ↔ (SSet.Edge.mk' e).IsEquivalence := by
  cases X with | mk toS m hσ => ?_
  change (MarkedSSet.mk toS m hσ = MarkedSSet.mk toS (toS.core.obj (op ⦋1⦌)) _) ↔ _
  simp only [MarkedSSet.mk.injEq, heq_eq_eq, true_and]
  exact ⟨fun h e ↦ h ▸ SSet.Edge.edge_mem_core_iff (SSet.Edge.mk' e),
    fun h ↦ Set.ext fun e ↦ (h e).trans (SSet.Edge.edge_mem_core_iff (SSet.Edge.mk' e)).symm⟩

/-- When `K` is a Kan complex, its natural marking `K♮` coincides with its sharp marking
`K♯`. -/
lemma naturalMarking_obj_of_kanComplex (K : SSet.{u}) [K.KanComplex] :
    naturalMarking.obj K = sharp.obj K := by
  symm
  refine (eq_naturalMarking_obj_iff (sharp.obj K)).2 fun e ↦ ?_
  have he : (SSet.Edge.mk' (X := K) e).IsEquivalence :=
    SSet.Edge.isEquivalence_of_kanComplex (SSet.Edge.mk' (X := K) e)
  exact ⟨fun _ ↦ he, fun _ ↦ mem_sharp_marked e⟩

/-- The natural transformation `X♭ ⟶ X♮`, the identity on underlying simplicial sets. -/
@[expose]
def flatToNaturalMarking : flat.{u} ⟶ naturalMarking.{u} where
  app X := ⟨𝟙 X, by rintro _ ⟨x, rfl⟩; exact (naturalMarking.obj X).σ_mem_marked x⟩

/-- Unfolding equation for `flatToNaturalMarking` in terms of `fromFlat`. -/
lemma flatToNaturalMarking_def (X : SSet.{u}) :
    flatToNaturalMarking.app X = fromFlat (Y := naturalMarking.obj X) (𝟙 X) :=
  hom_ext (fromFlat_hom _).symm

/-- The underlying simplicial map of `flatToNaturalMarking.app X` is `𝟙 X`. -/
@[simp, grind =]
lemma flatToNaturalMarking_app_hom (X : SSet.{u}) :
    (flatToNaturalMarking.app X).hom = 𝟙 X := rfl

/-- The natural transformation `X♮ ⟶ X♯`, the identity on underlying simplicial sets. -/
@[expose]
def naturalMarkingToSharp : naturalMarking.{u} ⟶ sharp.{u} where
  app X := toSharp (X := naturalMarking.obj X) (𝟙 X)

/-- Unfolding equation for `naturalMarkingToSharp`. -/
lemma naturalMarkingToSharp_def (X : SSet.{u}) :
    naturalMarkingToSharp.app X = toSharp (X := naturalMarking.obj X) (𝟙 X) := rfl

/-- The underlying simplicial map of `naturalMarkingToSharp.app X` is `𝟙 X`. -/
@[simp, grind =]
lemma naturalMarkingToSharp_app_hom (X : SSet.{u}) :
    (naturalMarkingToSharp.app X).hom = 𝟙 X := rfl

/-- The canonical comparison `flatToSharp` factors through `naturalMarking`. -/
@[simp, grind =]
lemma flatToNaturalMarking_comp_naturalMarkingToSharp :
    flatToNaturalMarking.{u} ≫ naturalMarkingToSharp.{u} = flatToSharp.{u} :=
  NatTrans.ext (funext fun X ↦ hom_ext (Category.comp_id (𝟙 X)))

/-- For every quasicategory `C`, `naturalMarking.obj C` is fibrant in `MarkedSSet`. -/
theorem rlp_markedAnodyneExtensions_toUnit_naturalMarking (C : SSet.{u}) [C.Quasicategory] :
    markedAnodyneExtensions.rlp (toUnit (naturalMarking.obj C)) := by
  rw [rlp_markedAnodyneExtensions]
  intro A B i hi
  induction hi with
  | innerHorn k h0 hn =>
    rw [flatForgetAdj.hasLiftingProperty_iff]
    have hinner : SSet.InnerFibration (toUnit (naturalMarking.obj C)).hom :=
      (SSet.quasicategory_iff_of_isTerminal (toUnit C) isTerminalTensorUnit).1 inferInstance
    exact hinner.mem _ ⟨k, h0, hn⟩
  | lastEdgeHorn n =>
    refine ⟨fun {a b} _ ↦ ?_⟩
    obtain _ | m := n
    · let a_hom : (Λ[1, Fin.last 1] : SSet.{u}) ⟶ C := a.hom
      let x : C _⦋0⦌ := SSet.yonedaEquiv (SSet.horn.ι (Fin.last 1) 0 (by decide) ≫ a_hom)
      let l_hom : Δ[1] ⟶ C := SSet.yonedaEquiv.symm (C.σ 0 x)
      have hl_marked : ∀ e ∈ (lastEdgeSimplex.{u} 0).marked, l_hom.app (op ⦋1⦌) e ∈
          (naturalMarking.obj C).marked := by
        rintro e (⟨v, rfl⟩ | he)
        · exact map_σ_mem_marked (Y := naturalMarking.obj C) l_hom v
        · rw [Set.mem_singleton_iff] at he
          have he_id : e = SSet.yonedaEquiv (𝟙 Δ[1]) := by
            rw [he]; refine SSet.stdSimplex.ext _ _ fun t ↦ ?_; fin_cases t <;> rfl
          rw [he_id, ← SSet.stdSimplex.yonedaEquiv_eq_app_id, Equiv.apply_symm_apply]
          exact (naturalMarking.obj C).σ_mem_marked x
      refine
        ⟨⟨{ l := ⟨l_hom, hl_marked⟩, fac_left := ?_, fac_right := toUnit_unique _ _ }⟩⟩
      ext : 1; rw [hom_comp, lastEdgeHornι_hom]
      change Λ[1, Fin.last 1].ι ≫ l_hom = a_hom
      refine SSet.horn.hom_ext' fun j hj ↦ ?_
      fin_cases j
      · rw [SSet.horn.ι_ι_assoc]
        apply SSet.yonedaEquiv.injective
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact SSet.δ_comp_σ_self_apply (i := 0) x
      · exact absurd rfl hj
    · let a_hom : (Λ[m + 2, Fin.last (m + 2)] : SSet.{u}) ⟶ C := a.hom
      let e_horn : (Λ[m + 2, Fin.last (m + 2)] : SSet.{u}) _⦋1⦌ :=
        SSet.horn.edge (m + 2) (Fin.last (m + 2))
          (Fin.last (m + 1)).castSucc (Fin.last (m + 2)) (Fin.le_last _) (by simp)
      have he_mem : e_horn ∈ (lastEdgeHorn.{u} (m + 1)).marked := Or.inr rfl
      have ha_eq : (SSet.Edge.mk' (X := C) (a_hom.app (op ⦋1⦌) e_horn)).IsEquivalence :=
        mem_naturalMarking_marked_iff.1 (a.map_mem_marked he_mem)
      obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling_last a_hom ha_eq
      have hσ_marked : ∀ e ∈ (lastEdgeSimplex.{u} (m + 1)).marked,
          σ.app (op ⦋1⦌) e ∈ (naturalMarking.obj C).marked := by
        rintro e (⟨v, rfl⟩ | he)
        · exact map_σ_mem_marked (Y := naturalMarking.obj C) σ v
        · rw [Set.mem_singleton_iff] at he
          have he_ι : σ.app (op ⦋1⦌) e = a_hom.app (op ⦋1⦌) e_horn :=
            (congrArg (σ.app (op ⦋1⦌)) he).trans
              (congrArg (fun φ : _ ⟶ C ↦ φ.app (op ⦋1⦌) e_horn) hσ.symm)
          rw [he_ι]; exact a.map_mem_marked he_mem
      refine
        ⟨⟨{ l := ⟨σ, hσ_marked⟩, fac_left := ?_, fac_right := toUnit_unique _ _ }⟩⟩
      ext : 1; rw [hom_comp, lastEdgeHornι_hom]; exact hσ.symm
  | spine =>
    rw [hasLiftingProperty_iff_of_hom_eq_id spineMarkedToSharp spineMarkedToSharp_hom]
    intro a _ e
    let a_hom : Δ[2] ⟶ C := a.hom
    let s : C _⦋2⦌ := SSet.yonedaEquiv a_hom
    have h01 : (SSet.Edge.mk' (C.δ 2 s)).IsEquivalence := by
      have ha : (SSet.Edge.mk' (a_hom.app (op ⦋1⦌)
          (SSet.yonedaEquiv (SSet.stdSimplex.δ (2 : Fin 3))))).IsEquivalence :=
        mem_naturalMarking_marked_iff.1 (a.map_mem_marked (Or.inr (Or.inl rfl)))
      rwa [← SSet.yonedaEquiv_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at ha
    have h12 : (SSet.Edge.mk' (C.δ 0 s)).IsEquivalence := by
      have ha : (SSet.Edge.mk' (a_hom.app (op ⦋1⦌)
          (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 3))))).IsEquivalence :=
        mem_naturalMarking_marked_iff.1 (a.map_mem_marked (Or.inr (Or.inr rfl)))
      rwa [← SSet.yonedaEquiv_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at ha
    let e₀₁ : C.Edge (C.δ 1 (C.δ 2 s)) (C.δ 0 (C.δ 2 s)) := SSet.Edge.mk' (C.δ 2 s)
    let e₁₂ : C.Edge (C.δ 0 (C.δ 2 s)) (C.δ 0 (C.δ 0 s)) :=
      SSet.Edge.mk (C.δ 0 s) (SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) s).symm rfl
    let e₀₂ : C.Edge (C.δ 1 (C.δ 2 s)) (C.δ 0 (C.δ 0 s)) :=
      SSet.Edge.mk (C.δ 1 s)
        (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl s).symm
        (SSet.δ_comp_δ_self_apply (i := 0) s).symm
    have hc : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂ := SSet.Edge.CompStruct.mk s rfl rfl rfl
    have he₁₂ : e₁₂.IsEquivalence :=
      (SSet.Edge.isEquivalence_iff_of_edge_eq (e := e₁₂) (e' := SSet.Edge.mk' (C.δ 0 s)) rfl).2
        h12
    have h02 : (SSet.Edge.mk' (C.δ 1 s)).IsEquivalence :=
      (SSet.Edge.isEquivalence_iff_of_edge_eq (e := SSet.Edge.mk' (C.δ 1 s)) (e' := e₀₂) rfl).2
        (hc.isEquivalence₀₂ h01 he₁₂)
    have hs_core : s ∈ C.core.obj (op ⦋2⦌) := by
      rw [SSet.mem_core_iff]; intro f
      obtain rfl | rfl | rfl | ⟨k, rfl⟩ := SimplexCategory.eq_of_one_to_two' f
      exacts [h12, h02, h01, SSet.Edge.isEquivalence_mk'_map_of_eq _ _ rfl]
    obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective e
    have hmap : a_hom.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm f) = C.map f.op s := by
      dsimp [s]; rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
    change a_hom.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm f) ∈ C.core.obj (op ⦋1⦌)
    rw [hmap]; exact C.core.map f.op hs_core
  | kanComplex K =>
    refine (hasLiftingProperty_iff_of_hom_eq_id (A := flat.obj K)
      (flatToSharp.app K) (flatToSharp_app_hom K) (toUnit (naturalMarking.obj C))).2 ?_
    intro a _ e
    let a_hom : K ⟶ C := a.hom
    let e_K : K _⦋1⦌ := e
    change a_hom.app (op ⦋1⦌) e_K ∈ (naturalMarking.obj C).marked
    rw [mem_naturalMarking_marked_iff]
    have he : (SSet.Edge.mk' e_K).IsEquivalence := SSet.Edge.isEquivalence_of_kanComplex _
    exact (SSet.Edge.isEquivalence_iff_of_edge_eq
      (e := SSet.Edge.mk' (a_hom.app (op ⦋1⦌) e_K))
      (e' := (SSet.Edge.mk' e_K).map a_hom) rfl).2 (he.map a_hom)

/-- **Characterization of Fibrant Edge-Marked Simplicial Sets**: `X` is fibrant
(`markedAnodyneExtensions.rlp (toUnit X)`) if and only if `X.toSSet` is a quasicategory and
`X = naturalMarking.obj X.toSSet`. -/
theorem rlp_markedAnodyneExtensions_toUnit_iff (X : MarkedSSet.{u}) :
    markedAnodyneExtensions.rlp (toUnit X) ↔
      SSet.Quasicategory X.toSSet ∧ X = naturalMarking.obj X.toSSet := by
  refine ⟨fun hX ↦ ?_, fun ⟨_, hEq⟩ ↦ ?_⟩
  · have hQ : SSet.Quasicategory X.toSSet := quasicategory_of_rlp_markedAnodyneExtensions hX
    refine ⟨hQ, (eq_naturalMarking_obj_iff X).2 fun e ↦ ⟨fun he ↦ ?_, fun he ↦ ?_⟩⟩
    · exact isEquivalence_of_mem_marked hX (SSet.Edge.mk' e) he
    · exact map_mem_marked_of_kanComplex hX X.toSSet.core.ι
        ⟨e, (SSet.Edge.edge_mem_core_iff (SSet.Edge.mk' e)).2 he⟩
  · rw [hEq]; exact rlp_markedAnodyneExtensions_toUnit_naturalMarking X.toSSet

end NaturalMarking

section MarkedMappingCore

private def flatTensorFlatHomEquiv (A B : SSet.{u}) (Y : MarkedSSet.{u}) :
    (flat.obj A ⊗ flat.obj B ⟶ Y) ≃ (A ⊗ B ⟶ Y.toSSet) where
  toFun g := g.hom
  invFun f := ⟨f, by
    rintro ⟨a, b⟩ ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    exact map_σ_mem_marked f ((x, y) : (A ⊗ B) _⦋0⦌)⟩
  left_inv _ := hom_ext rfl
  right_inv _ := rfl

private noncomputable def mapFlatFlatComponentEquiv (K : SSet.{u}) (Y : MarkedSSet.{u})
    (d : SimplexCategoryᵒᵖ) :
    ((mapFlat (flat.obj K)).obj Y).obj d ≃ ((ihom K).obj Y.toSSet).obj d :=
  (mapFlat.objEquiv (X := flat.obj K) (Y := Y) (n := d.unop.len)).trans <|
    (flatTensorFlatHomEquiv Δ[d.unop.len] K Y).trans <|
      ((β_ Δ[d.unop.len] K).homCongr (Iso.refl Y.toSSet)).trans <|
        (SSet.ihomObjEquiv K Y.toSSet (n := d.unop.len)).symm

/-- For any simplicial set `K` and edge-marked simplicial set `Y`, the flat marked mapping space
`Map♭(K♭, Y)` is canonically isomorphic to the internal hom `Fun(K, Y.toSSet)`. -/
noncomputable def mapFlatFlatIso (K : SSet.{u}) (Y : MarkedSSet.{u}) :
    (mapFlat (flat.obj K)).obj Y ≅ (ihom K).obj Y.toSSet :=
  NatIso.ofComponents (fun d ↦ (mapFlatFlatComponentEquiv K Y d).toIso) (by
    intro ⟨d⟩ ⟨e⟩ f
    ext φ
    apply (SSet.ihomObjEquiv K Y.toSSet (n := e.len)).injective
    let f' : ⦋e.len⦌ ⟶ ⦋d.len⦌ := f.unop
    let g_e : Δ[e.len] ⊗ K ⟶ Y.toSSet :=
      (mapFlat.objEquiv (((mapFlat (flat.obj K)).obj Y).map f'.op φ)).hom
    let g_d : Δ[d.len] ⊗ K ⟶ Y.toSSet := (mapFlat.objEquiv φ).hom
    have hg_e : g_e = (SSet.stdSimplex.map f' ▷ K) ≫ g_d := by
      dsimp [g_e, g_d]
      rw [mapFlat.objEquiv_map, hom_comp, whiskerRight_hom, flat_map_hom]
      rfl
    change SSet.ihomObjEquiv K Y.toSSet ((SSet.ihomObjEquiv K Y.toSSet).symm
        ((β_ Δ[e.len] K).inv ≫ g_e ≫ 𝟙 Y.toSSet)) =
      SSet.ihomObjEquiv K Y.toSSet (((ihom K).obj Y.toSSet).map f'.op
        ((SSet.ihomObjEquiv K Y.toSSet).symm
          ((β_ Δ[d.len] K).inv ≫ g_d ≫ 𝟙 Y.toSSet)))
    rw [Equiv.apply_symm_apply, SSet.ihomObjEquiv_map, Equiv.apply_symm_apply,
      Category.comp_id, Category.comp_id, hg_e, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ g_d) ?_
    have he_inv : (β_ Δ[e.len] K).inv = (β_ K Δ[e.len]).hom := rfl
    have hd_inv : (β_ Δ[d.len] K).inv = (β_ K Δ[d.len]).hom := rfl
    rw [he_inv, hd_inv]
    exact (BraidedCategory.braiding_naturality_right K (SSet.stdSimplex.map f')).symm)

/-- Componentwise characterization of `mapFlatFlatIso K Y` on `n`-simplices. -/
lemma mapFlatFlatIso_def (K : SSet.{u}) (Y : MarkedSSet.{u}) (n : ℕ)
    (φ : ((mapFlat (flat.obj K)).obj Y) _⦋n⦌) :
    ((mapFlatFlatIso K Y).hom).app (op ⦋n⦌) φ =
      (SSet.ihomObjEquiv K Y.toSSet).symm
        ((β_ K Δ[n]).hom ≫ ((mapFlat.objEquiv φ).hom : Δ[n] ⊗ K ⟶ Y.toSSet)) :=
  (SSet.ihomObjEquiv K Y.toSSet).injective
    (by
      let g : Δ[n] ⊗ K ⟶ Y.toSSet := (mapFlat.objEquiv φ).hom
      change SSet.ihomObjEquiv K Y.toSSet
        ((SSet.ihomObjEquiv K Y.toSSet).symm ((β_ Δ[n] K).inv ≫ g ≫ 𝟙 Y.toSSet)) =
          SSet.ihomObjEquiv K Y.toSSet ((SSet.ihomObjEquiv K Y.toSSet).symm
            ((β_ K Δ[n]).hom ≫ g))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.comp_id]; rfl)

/-- On `n`-simplices, `mapFlatFlatIso K Y` uncurries to
`(β_ K Δ[n]).hom ≫ (mapFlat.objEquiv φ).hom`. -/
@[simp, grind =]
lemma ihomObjEquiv_mapFlatFlatIso_hom_app (K : SSet.{u}) (Y : MarkedSSet.{u}) {n : ℕ}
    (φ : ((mapFlat (flat.obj K)).obj Y) _⦋n⦌) :
    SSet.ihomObjEquiv K Y.toSSet (((mapFlatFlatIso K Y).hom).app (op ⦋n⦌) φ) =
      (β_ K Δ[n]).hom ≫ ((mapFlat.objEquiv φ).hom : Δ[n] ⊗ K ⟶ Y.toSSet) := by
  let g : Δ[n] ⊗ K ⟶ Y.toSSet := (mapFlat.objEquiv φ).hom
  change SSet.ihomObjEquiv K Y.toSSet
    ((SSet.ihomObjEquiv K Y.toSSet).symm ((β_ Δ[n] K).inv ≫ g ≫ 𝟙 Y.toSSet)) =
      (β_ K Δ[n]).hom ≫ g
  rw [Equiv.apply_symm_apply, Category.comp_id]; rfl

/-- On `n`-simplices, `(mapFlatFlatIso K Y).inv` sends `ψ` to
`(β_ Δ[n] K).hom ≫ ihomObjEquiv K Y.toSSet ψ`. -/
@[simp, grind =]
lemma mapFlat_objEquiv_mapFlatFlatIso_inv_app (K : SSet.{u}) (Y : MarkedSSet.{u}) {n : ℕ}
    (ψ : ((ihom K).obj Y.toSSet) _⦋n⦌) :
    ((mapFlat.objEquiv (((mapFlatFlatIso K Y).inv).app (op ⦋n⦌) ψ)).hom :
        Δ[n] ⊗ K ⟶ Y.toSSet) =
      (β_ Δ[n] K).hom ≫ SSet.ihomObjEquiv K Y.toSSet ψ := by
  let h0 := (flatTensorFlatHomEquiv Δ[n] K Y).symm
    ((β_ Δ[n] K).hom ≫ SSet.ihomObjEquiv K Y.toSSet ψ ≫ 𝟙 Y.toSSet)
  have happ : (((mapFlatFlatIso K Y).inv).app (op ⦋n⦌) ψ) = mapFlat.objEquiv.symm h0 := rfl
  rw [happ, Equiv.apply_symm_apply]
  change (β_ Δ[n] K).hom ≫ SSet.ihomObjEquiv K Y.toSSet ψ ≫ 𝟙 Y.toSSet = _
  rw [Category.comp_id]

/-- On vertices, `mapFlatFlatIso K Y` identifies `ihomObj₀Equiv` with precomposing
`(mapFlat.objEquiv φ).hom` by `lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K)`. -/
@[simp, grind =]
lemma ihomObj₀Equiv_mapFlatFlatIso_hom_app (K : SSet.{u}) (Y : MarkedSSet.{u})
    (φ : ((mapFlat (flat.obj K)).obj Y) _⦋0⦌) :
    SSet.ihomObj₀Equiv K Y.toSSet (((mapFlatFlatIso K Y).hom).app (op ⦋0⦌) φ) =
      lift (SSet.stdSimplex.isTerminalObj₀.from K) (𝟙 K) ≫
        ((mapFlat.objEquiv φ).hom : Δ[0] ⊗ K ⟶ Y.toSSet) := by
  let g₀ : Δ[0] ⊗ K ⟶ Y.toSSet := (mapFlat.objEquiv φ).hom
  change SSet.ihomObj₀Equiv K Y.toSSet (((mapFlatFlatIso K Y).hom).app (op ⦋0⦌) φ) =
    lift (SSet.stdSimplex.isTerminalObj₀.from K) (𝟙 K) ≫ g₀
  apply (cancel_epi (fst K Δ[0])).1
  have h1 : SSet.ihomObjEquiv K Y.toSSet (((mapFlatFlatIso K Y).hom).app (op ⦋0⦌) φ) =
      (β_ K Δ[0]).hom ≫ g₀ := ihomObjEquiv_mapFlatFlatIso_hom_app K Y φ
  rw [SSet.fst_comp_ihomObj₀Equiv, h1, ← Category.assoc]
  refine congrArg (· ≫ g₀) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  rw [braiding_hom_snd, Category.assoc, lift_snd, Category.comp_id]

/-- The image of `Map♯(K♭, C♮) ↪ Map♭(K♭, C♮) ≅ Fun(K, C)` is the maximal Kan core
`(Fun(K, C))≃`. -/
theorem range_mapSharpToMapFlat_comp_mapFlatFlatIso (K C : SSet.{u}) [C.Quasicategory] :
    SSet.Subcomplex.range
      (((mapSharpToMapFlat (flat.obj K)).app (naturalMarking.obj C) ≫
        (mapFlatFlatIso K (naturalMarking.obj C)).hom :
          (mapSharp (flat.obj K)).obj (naturalMarking.obj C) ⟶ (ihom K).obj C)) =
      ((ihom K).obj C).core := by
  let ιSharp : (mapSharp (flat.obj K)).obj (naturalMarking.obj C) ⟶ (ihom K).obj C :=
    (mapSharpToMapFlat (flat.obj K)).app (naturalMarking.obj C) ≫
      (mapFlatFlatIso K (naturalMarking.obj C)).hom
  change SSet.Subcomplex.range ιSharp = ((ihom K).obj C).core
  ext ⟨d⟩ ψ
  induction d using SimplexCategory.rec with | _ n => ?_
  change ψ ∈ Set.range (ιSharp.app (op ⦋n⦌)) ↔
    ψ ∈ ((ihom K).obj C).core.obj (op ⦋n⦌)
  rw [SSet.mem_core_iff]
  let Φ : K ⊗ Δ[n] ⟶ C := SSet.ihomObjEquiv K C ψ
  have h_edge : ∀ (α : ⦋1⦌ ⟶ ⦋n⦌) (k : K _⦋0⦌),
      ((SSet.Edge.mk' (((ihom K).obj C).map α.op ψ)).map (SSet.evalAt k C)).edge =
        ((β_ Δ[n] K).hom ≫ Φ).app (op ⦋1⦌)
          ((SSet.stdSimplex.objEquiv.symm α, K.σ 0 k) : (Δ[n] ⊗ K) _⦋1⦌) := fun α k ↦ by
    change (SSet.evalAt k C).app (op ⦋1⦌) (((ihom K).obj C).map α.op ψ) = _
    rw [SSet.evalAt_app_one, SSet.ihomObjEquiv_map]
    refine congrArg (Φ.app (op ⦋1⦌)) (Prod.ext rfl ?_)
    change (SSet.stdSimplex.map α).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])) =
      SSet.stdSimplex.objEquiv.symm α
    rw [← SSet.stdSimplex.yonedaEquiv_eq_app_id]
    exact SSet.stdSimplex.ext _ _ fun _ ↦ rfl
  have hιSharp : ∀ φ : ((mapSharp (flat.obj K)).obj (naturalMarking.obj C)) _⦋n⦌,
      SSet.ihomObjEquiv K C (ιSharp.app (op ⦋n⦌) φ) =
        (β_ K Δ[n]).hom ≫ ((mapSharp.objEquiv φ).hom : Δ[n] ⊗ K ⟶ C) := fun φ ↦ by
    let p_hom : Δ[n] ⊗ K ⟶ C := (mapSharp.objEquiv φ).hom
    let φ_flat := ((mapSharpToMapFlat (flat.obj K)).app (naturalMarking.obj C)).app (op ⦋n⦌) φ
    have hcomp : ιSharp.app (op ⦋n⦌) φ =
        ((mapFlatFlatIso K (naturalMarking.obj C)).hom).app (op ⦋n⦌) φ_flat := rfl
    have hflat_hom : ((mapFlat.objEquiv φ_flat).hom : Δ[n] ⊗ K ⟶ C) = p_hom := by
      rw [mapFlat.objEquiv_mapSharpToMapFlat]
      change (flatToSharp.app Δ[n] ▷ flat.obj K).hom ≫ p_hom = p_hom
      rw [whiskerRight_hom, flatToSharp_app_hom]
      change (𝟙 Δ[n] ▷ K) ≫ p_hom = p_hom
      rw [id_whiskerRight, Category.id_comp]
    rw [hcomp]
    exact (ihomObjEquiv_mapFlatFlatIso_hom_app K (naturalMarking.obj C) φ_flat).trans
      (congrArg ((β_ K Δ[n]).hom ≫ ·) hflat_hom)
  constructor
  · rintro ⟨φ, rfl⟩ α
    rw [SSet.Edge.isEquivalence_ihom_iff]; intro k
    let p_hom : Δ[n] ⊗ K ⟶ C := (mapSharp.objEquiv φ).hom
    let pair_αk : (Δ[n] ⊗ K) _⦋1⦌ := (SSet.stdSimplex.objEquiv.symm α, K.σ 0 k)
    have hmark : (SSet.Edge.mk' (p_hom.app (op ⦋1⦌) pair_αk)).IsEquivalence :=
      mem_naturalMarking_marked_iff.1
        ((mapSharp.objEquiv φ).map_mem_marked ⟨mem_sharp_marked _, ⟨k, rfl⟩⟩)
    have hιp : SSet.ihomObjEquiv K C (ιSharp.app (op ⦋n⦌) φ) = (β_ K Δ[n]).hom ≫ p_hom :=
      hιSharp φ
    have hhom :
        p_hom = (β_ Δ[n] K).hom ≫ SSet.ihomObjEquiv K C (ιSharp.app (op ⦋n⦌) φ) := by
      rw [hιp, ← Category.assoc, SymmetricCategory.symmetry Δ[n] K, Category.id_comp]
    refine (SSet.Edge.isEquivalence_iff_of_edge_eq
      (e := (SSet.Edge.mk' _).map (SSet.evalAt k C))
      (e' := SSet.Edge.mk' (p_hom.app (op ⦋1⦌) pair_αk)) ?_).2 hmark
    exact (h_edge α k).trans
      (congrArg (fun g : Δ[n] ⊗ K ⟶ C ↦ g.app (op ⦋1⦌) pair_αk) hhom.symm)
  · intro hcore
    let g_hom : Δ[n] ⊗ K ⟶ C := (β_ Δ[n] K).hom ≫ Φ
    have hg_marked : ∀ e ∈ (sharp.obj Δ[n] ⊗ flat.obj K).marked,
        g_hom.app (op ⦋1⦌) e ∈ (naturalMarking.obj C).marked := by
      rintro ⟨a, b⟩ ⟨_, ⟨k, rfl⟩⟩
      obtain ⟨α, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective a
      exact mem_naturalMarking_marked_iff.2 ((SSet.Edge.isEquivalence_iff_of_edge_eq
        (e := SSet.Edge.mk' _)
        (e' := (SSet.Edge.mk' (((ihom K).obj C).map α.op ψ)).map (SSet.evalAt k C))
        (h_edge α k).symm).2 ((SSet.Edge.isEquivalence_ihom_iff _).1 (hcore α) k))
    let φ : ((mapSharp (flat.obj K)).obj (naturalMarking.obj C)) _⦋n⦌ :=
      mapSharp.objEquiv.symm ⟨g_hom, hg_marked⟩
    refine ⟨φ, (SSet.ihomObjEquiv K C).injective ?_⟩
    have hφ : ((mapSharp.objEquiv φ).hom : Δ[n] ⊗ K ⟶ C) = g_hom := by
      rw [Equiv.apply_symm_apply]
    have h3 : (β_ K Δ[n]).hom ≫ g_hom = Φ := by
      dsimp [g_hom]; rw [← Category.assoc, SymmetricCategory.symmetry K Δ[n], Category.id_comp]
    exact (hιSharp φ).trans ((congrArg ((β_ K Δ[n]).hom ≫ ·) hφ).trans h3)

/-- For any simplicial set `K` and quasicategory `C`, the natural monomorphism
`Map♯(K♭, C♮) ↪ Map♭(K♭, C♮) ≅ Fun(K, C)` induces an isomorphism of simplicial sets
`Map♯(K♭, C♮) ≅ (Fun(K, C))≃` onto the maximal Kan core of `Fun(K, C)`. -/
noncomputable def mapSharpFlatNaturalIsoCore (K C : SSet.{u}) [C.Quasicategory] :
    (mapSharp (flat.obj K)).obj (naturalMarking.obj C) ≅ (((ihom K).obj C).core : SSet.{u}) :=
  let ι₁ : (mapSharp (flat.obj K)).obj (naturalMarking.obj C) ⟶
      (mapFlat (flat.obj K)).obj (naturalMarking.obj C) :=
    (mapSharpToMapFlat (flat.obj K)).app (naturalMarking.obj C)
  let ι₂ : (mapFlat (flat.obj K)).obj (naturalMarking.obj C) ⟶ (ihom K).obj C :=
    (mapFlatFlatIso K (naturalMarking.obj C)).hom
  have : IsIso ι₂ := (inferInstance : IsIso (mapFlatFlatIso K (naturalMarking.obj C)).hom)
  have : Mono (ι₁ ≫ ι₂) := mono_comp ι₁ ι₂
  asIso (SSet.Subcomplex.toRange (ι₁ ≫ ι₂)) ≪≫
    SSet.Subcomplex.eqToIso (range_mapSharpToMapFlat_comp_mapFlatFlatIso K C)

/-- `mapSharpFlatNaturalIsoCore K C` factors the inclusion
`Map♯(K♭, C♮) ↪ Map♭(K♭, C♮) ≅ Fun(K, C)` through `((ihom K).obj C).core.ι`. -/
@[reassoc (attr := simp)]
lemma mapSharpFlatNaturalIsoCore_hom_ι (K C : SSet.{u}) [C.Quasicategory] :
    (mapSharpFlatNaturalIsoCore K C).hom ≫ ((ihom K).obj C).core.ι =
      (((mapSharpToMapFlat (flat.obj K)).app (naturalMarking.obj C) ≫
        (mapFlatFlatIso K (naturalMarking.obj C)).hom :
          (mapSharp (flat.obj K)).obj (naturalMarking.obj C) ⟶ (ihom K).obj C)) := by
  let ι₁ : (mapSharp (flat.obj K)).obj (naturalMarking.obj C) ⟶
      (mapFlat (flat.obj K)).obj (naturalMarking.obj C) :=
    (mapSharpToMapFlat (flat.obj K)).app (naturalMarking.obj C)
  let ι₂ : (mapFlat (flat.obj K)).obj (naturalMarking.obj C) ⟶ (ihom K).obj C :=
    (mapFlatFlatIso K (naturalMarking.obj C)).hom
  have : IsIso ι₂ := (inferInstance : IsIso (mapFlatFlatIso K (naturalMarking.obj C)).hom)
  have : Mono (ι₁ ≫ ι₂) := mono_comp ι₁ ι₂
  change (SSet.Subcomplex.toRange (ι₁ ≫ ι₂) ≫
      SSet.Subcomplex.homOfLE (range_mapSharpToMapFlat_comp_mapFlatFlatIso K C).le) ≫
      ((ihom K).obj C).core.ι = ι₁ ≫ ι₂
  rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.toRange_ι]

private lemma kanComplex_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [Y.KanComplex] : X.KanComplex := by
  have : Fibration (toUnit Y) :=
    (isFibrant_iff_of_isTerminal (toUnit Y) isTerminalTensorUnit).1 inferInstance
  have hfac : toUnit X = e.hom ≫ toUnit Y := isTerminalTensorUnit.hom_ext _ _
  have hfib : Fibration (toUnit X) := by rw [hfac]; infer_instance
  exact (isFibrant_iff_of_isTerminal (toUnit X) isTerminalTensorUnit).2 hfib

/-- For any simplicial set `K` and quasicategory `C`, the sharp marked mapping space
`Map♯(K♭, C♮)` is a Kan complex. -/
instance instKanComplexMapSharpFlatNatural (K C : SSet.{u}) [C.Quasicategory] :
    SSet.KanComplex ((mapSharp (flat.obj K)).obj (naturalMarking.obj C)) :=
  kanComplex_of_iso (mapSharpFlatNaturalIsoCore K C)

end MarkedMappingCore

/-! ### Separating witnesses -/

section Witnesses

/-- Separating witness on `Δ[1]`: `naturalMarking.obj Δ[1]` is fibrant in `MarkedSSet`, whereas
`sharp.obj Δ[1]` is not fibrant because `0 → 1` is marked in `sharp` yet not an equivalence. -/
theorem fibrant_naturalMarking_and_not_fibrant_sharp_stdSimplex_one :
    markedAnodyneExtensions.rlp (toUnit (naturalMarking.obj (Δ[1] : SSet.{u}))) ∧
      ¬ markedAnodyneExtensions.rlp (toUnit (sharp.obj (Δ[1] : SSet.{u}))) := by
  refine ⟨rlp_markedAnodyneExtensions_toUnit_naturalMarking Δ[1], fun hsharp ↦ ?_⟩
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
  let e₀₁ : (Δ[1] : SSet.{u}).Edge v₀ v₁ := SSet.Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1]))
    (SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
    (SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
  have heqv : e₀₁.IsEquivalence :=
    isEquivalence_of_mem_marked hsharp e₀₁ (mem_sharp_marked e₀₁.edge)
  have hne : Nonempty ((Δ[1] : SSet.{u}).Edge v₁ v₀) := ⟨heqv.invStruct.inv⟩
  rw [SSet.stdSimplex.nonempty_edge_iff] at hne
  exact absurd hne (by decide)

/-- Separating witness on the nontrivial Kan complex `coherentIso`: `naturalMarking.obj coherentIso`
is fibrant in `MarkedSSet` (and equals `sharp.obj coherentIso`), whereas `flat.obj coherentIso` is
not fibrant because `coherentIso.hom` is a non-degenerate equivalence not marked in `flat`. -/
theorem fibrant_naturalMarking_and_not_fibrant_flat_coherentIso :
    markedAnodyneExtensions.rlp (toUnit (naturalMarking.obj SSet.coherentIso.{u})) ∧
      ¬ markedAnodyneExtensions.rlp (toUnit (flat.obj SSet.coherentIso.{u})) := by
  refine ⟨rlp_markedAnodyneExtensions_toUnit_naturalMarking SSet.coherentIso, fun hflat ↦ ?_⟩
  have heq : flat.obj SSet.coherentIso.{u} = naturalMarking.obj SSet.coherentIso.{u} :=
    ((rlp_markedAnodyneExtensions_toUnit_iff (flat.obj SSet.coherentIso)).1 hflat).2
  have hmem : SSet.coherentIso.hom.{u}.edge ∈ (flat.obj SSet.coherentIso.{u}).marked := by
    have hiff := (eq_naturalMarking_obj_iff (flat.obj SSet.coherentIso.{u})).1 heq
      SSet.coherentIso.hom.edge
    exact hiff.2
      ((SSet.Edge.isEquivalence_iff_of_edge_eq (e := SSet.Edge.mk' _)
        (e' := SSet.coherentIso.hom) rfl).2 SSet.coherentIso.invStructHom.isEquivalence)
  obtain ⟨x, hx⟩ := mem_flat_marked_iff.1 hmem
  have hsrc : SSet.coherentIso.x₀.{u} = x := by
    rw [← SSet.coherentIso.hom.src_eq, ← hx]
    exact SSet.δ_comp_σ_succ_apply (S := SSet.coherentIso.{u}) (i := 0) x
  have htgt : x = SSet.coherentIso.x₁.{u} := by
    rw [← SSet.coherentIso.hom.tgt_eq, ← hx]
    exact SSet.δ_comp_σ_self_apply (S := SSet.coherentIso.{u}) (i := 0) x
  have h' : WalkingIso.zero.{u} = WalkingIso.one.{u} :=
    congrArg (fun z : ComposableArrows WalkingIso.{u} 0 ↦ z.obj 0) (hsrc.trans htgt)
  have h'' := congrArg WalkingIso.equivBool h'
  simp [WalkingIso.equivBool, WalkingIso.zero, WalkingIso.one] at h''


end Witnesses

end TauCeti.MarkedSSet

end
