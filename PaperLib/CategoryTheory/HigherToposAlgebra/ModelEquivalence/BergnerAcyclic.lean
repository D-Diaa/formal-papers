module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.BergnerAcyclicPushout

/-!
# Acyclic Cofibrations in the Bergner Model Structure

This file proves the third Quillen recognition condition (`hJ_W`):
`llp_rlp_bergnerJ_le_dwyerKanEquivalences : bergnerJ.rlp.llp ≤ dwyerKanEquivalences`.

The proof establishes that `AcyclicPushoutProp` is stable under `u`-small transfinite
compositions (using that `levelwiseNerve` preserves filtered colimits and that filtered colimits
of monic Kan–Quillen weak equivalences in `SSet` are monic weak equivalences), then combines
`bergnerJ_pushouts_le` with `pushouts_coproducts_le_transfiniteCompositions_pushouts`
and `MorphismProperty.llp_rlp_of_hasSmallObjectArgument`.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomotopicalAlgebra CategoryTheory.EnrichedCat.FixedObjCat Opposite
open scoped SSet.modelCategoryQuillen Simplicial

namespace CategoryTheory.EnrichedCat

@[expose] public section

/-! ### 1. Filtered Colimits of `AcyclicPushoutProp` Morphisms -/

section FilteredColimit

/-- Evaluation of `levelwiseNerve` at bisimplicial bidegree `(m, n)`. -/
private def evalNerve (m n : SimplexCategoryᵒᵖ) :
    EnrichedCat.{u, u + 1, u} SSet.{u} ⥤ Type u :=
  levelwiseNerve.{u} ⋙
    (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj m ⋙
    (evaluation SimplexCategoryᵒᵖ (Type u)).obj n

/-- Extract the underlying object from a `0`-arrow of `levelwiseNerve`. -/
private def nerve0ToObj {X : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (z : (evalNerve (op ⦋0⦌) (op ⦋0⦌)).obj X) : X.α :=
  z.obj' 0

/-- Embed an object `x : X` as a `0`-arrow of `levelwiseNerve`. -/
private def objToNerve0 {X : EnrichedCat.{u, u + 1, u} SSet.{u}} (x : X.α) :
    (evalNerve (op ⦋0⦌) (op ⦋0⦌)).obj X :=
  ComposableArrows.mk₀ (C := LevelCat X (op ⦋0⦌)) (LevelCat.mk x)

private lemma nerve0ToObj_objToNerve0 {X : EnrichedCat.{u, u + 1, u} SSet.{u}} (x : X.α) :
    nerve0ToObj (objToNerve0 x) = x := rfl

private lemma evalNerve0_map_objToNerve0 {X Y : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (f : X ⟶ Y) (x : X.α) :
    (evalNerve (op ⦋0⦌) (op ⦋0⦌)).map f (objToNerve0 x) = objToNerve0 (f.obj x) := by
  refine ComposableArrows.ext₀ ?_
  rfl

private lemma nerve0ToObj_map {X Y : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (f : X ⟶ Y) (z : (evalNerve (op ⦋0⦌) (op ⦋0⦌)).obj X) :
    nerve0ToObj ((evalNerve (op ⦋0⦌) (op ⦋0⦌)).map f z) = f.obj (nerve0ToObj z) := rfl

private lemma objToNerve0_nerve0ToObj {X : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (z : (evalNerve (op ⦋0⦌) (op ⦋0⦌)).obj X) :
    objToNerve0 (nerve0ToObj z) = z := by
  refine ComposableArrows.ext₀ ?_
  rfl

/-- Embed an `n`-simplex `e : (x ⟶[SSet] y).obj n` as a `1`-arrow of `levelwiseNerve`. -/
private def simplexToNerve1 {X : EnrichedCat.{u, u + 1, u} SSet.{u}}
    {n : SimplexCategoryᵒᵖ} {x y : X.α} (e : (x ⟶[SSet.{u}] y).obj n) :
    (evalNerve (op ⦋1⦌) n).obj X :=
  ComposableArrows.mk₁ (C := LevelCat X n) (X₀ := LevelCat.mk x) (X₁ := LevelCat.mk y) e

private lemma evalNerve1_map_simplexToNerve1 {X Y : EnrichedCat.{u, u + 1, u} SSet.{u}}
    {n : SimplexCategoryᵒᵖ} (f : X ⟶ Y) {x y : X.α} (e : (x ⟶[SSet.{u}] y).obj n) :
    (evalNerve (op ⦋1⦌) n).map f (simplexToNerve1 e) =
      simplexToNerve1 ((f.map x y).app n e) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

private lemma simplexToNerve1_injective {X : EnrichedCat.{u, u + 1, u} SSet.{u}}
    {n : SimplexCategoryᵒᵖ} {x y : X.α} {e₁ e₂ : (x ⟶[SSet.{u}] y).obj n}
    (h : simplexToNerve1 e₁ = simplexToNerve1 e₂) : e₁ = e₂ := by
  have h1 := Functor.congr_hom h (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  exact h1.trans ((Category.id_comp _).trans (Category.comp_id _))

private lemma eqToHom_map_enriched {X Y : EnrichedCat.{u, u + 1, u} SSet.{u}}
    {F G : X ⟶ Y} (h : F = G) (x y : X) :
    F.map x y ≫ eqToHom (by rw [h]) = G.map x y := by
  subst h; exact Category.comp_id _

private lemma hom_cast_app_sset {X : EnrichedCat.{u, u + 1, u} SSet.{u}}
    {n : SimplexCategoryᵒᵖ} {x₁ x₂ y₁ y₂ : X.α} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (e : (x₁ ⟶[SSet.{u}] y₁).obj n) :
    simplexToNerve1 ((eqToHom (show (x₁ ⟶[SSet.{u}] y₁) = (x₂ ⟶[SSet.{u}] y₂) by
      rw [hx, hy])).app n e) = simplexToNerve1 e := by
  subst hx; subst hy
  simp only [eqToHom_refl, NatTrans.id_app, types_id_apply]

/-- For a linearly ordered diagram `D : K ⥤ EnrichedCat SSet` all of whose transition maps lie in
`AcyclicPushoutProp`, every cocone leg `c.ι.app k₀` of a colimit cocone `c` lies in
`AcyclicPushoutProp`. -/
private lemma acyclicPushoutProp_colimit_ι {K : Type u} [LinearOrder K]
    (D : K ⥤ EnrichedCat.{u, u + 1, u} SSet.{u})
    (hD : ∀ ⦃a b : K⦄ (u : a ⟶ b), AcyclicPushoutProp (D.map u))
    {c : Cocone D} (hc : IsColimit c) (k₀ : K) :
    AcyclicPushoutProp (c.ι.app k₀) := by
  have : Nonempty K := ⟨k₀⟩
  have : IsFiltered K := inferInstance
  have hcN : IsColimit (levelwiseNerve.{u}.mapCocone c) :=
    isColimitOfPreserves levelwiseNerve.{u} hc
  have hcEval (m n : SimplexCategoryᵒᵖ) : IsColimit ((evalNerve m n).mapCocone c) :=
    isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj n)
      (isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ SSet.{u}).obj m) hcN)
  -- 1. Injectivity on objects
  have hinj : Function.Injective (c.ι.app k₀).obj := by
    intro x y hxy
    have h0 : ((evalNerve (op ⦋0⦌) (op ⦋0⦌)).mapCocone c).ι.app k₀ (objToNerve0 x) =
        ((evalNerve (op ⦋0⦌) (op ⦋0⦌)).mapCocone c).ι.app k₀ (objToNerve0 y) := by
      change (evalNerve (op ⦋0⦌) (op ⦋0⦌)).map (c.ι.app k₀) (objToNerve0 x) =
        (evalNerve (op ⦋0⦌) (op ⦋0⦌)).map (c.ι.app k₀) (objToNerve0 y)
      rw [evalNerve0_map_objToNerve0, evalNerve0_map_objToNerve0, hxy]
    obtain ⟨k, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff'
      (hcEval (op ⦋0⦌) (op ⦋0⦌)) (objToNerve0 x) (objToNerve0 y)).1 h0
    have hobj : (D.map u).obj x = (D.map u).obj y := by
      have h1 := congrArg nerve0ToObj hu
      exact h1
    exact (hD u).1 hobj
  -- 2. Essential surjectivity on `SimplicialHomotopyCategory`
  have hess : (c.ι.app k₀).mapHomotopyCategory.EssSurj := ⟨fun ⟨z⟩ ↦ by
    obtain ⟨k, zk, hzk⟩ := Types.jointly_surjective_of_isColimit
      (hcEval (op ⦋0⦌) (op ⦋0⦌)) (objToNerve0 z)
    have hzk_obj : (c.ι.app k).obj (nerve0ToObj zk) = z := by
      have h1 := congrArg nerve0ToObj hzk
      exact h1
    let m : K := max k₀ k
    let u0 : k₀ ⟶ m := homOfLE (le_max_left k₀ k)
    let uk : k ⟶ m := homOfLE (le_max_right k₀ k)
    let _ : (D.map u0).mapHomotopyCategory.EssSurj := (hD u0).2.2.essSurj
    let ym : D.obj m := (D.map uk).obj (nerve0ToObj zk)
    let x : D.obj k₀ := ((D.map u0).mapHomotopyCategory.objPreimage
      (TauCeti.SimplicialHomotopyCategory.of ym)).as
    let α : TauCeti.SimplicialHomotopyCategory.of ((D.map u0).obj x) ≅
        TauCeti.SimplicialHomotopyCategory.of ym :=
      (D.map u0).mapHomotopyCategory.objObjPreimageIso (TauCeti.SimplicialHomotopyCategory.of ym)
    have hsrc : (c.ι.app m).obj ((D.map u0).obj x) = (c.ι.app k₀).obj x :=
      congrArg (fun F : D.obj k₀ ⟶ c.pt ↦ F.obj x) (c.w u0)
    have htgt : (c.ι.app m).obj ym = z :=
      (congrArg (fun F : D.obj k ⟶ c.pt ↦ F.obj (nerve0ToObj zk)) (c.w uk)).trans hzk_obj
    let eSrc : TauCeti.SimplicialHomotopyCategory.of ((c.ι.app k₀).obj x) ≅
        TauCeti.SimplicialHomotopyCategory.of ((c.ι.app m).obj ((D.map u0).obj x)) :=
      eqToIso (by rw [hsrc])
    let eTgt : TauCeti.SimplicialHomotopyCategory.of ((c.ι.app m).obj ym) ≅
        TauCeti.SimplicialHomotopyCategory.of z :=
      eqToIso (by rw [htgt])
    exact ⟨TauCeti.SimplicialHomotopyCategory.of x,
      ⟨eSrc ≪≫ (c.ι.app m).mapHomotopyCategory.mapIso α ≪≫ eTgt⟩⟩⟩
  -- 3. Monomorphism and weak equivalence on every hom-space `(x ⟶[SSet] y)`
  let Kge := { k : K // k₀ ≤ k }
  have : Nonempty Kge := ⟨⟨k₀, le_rfl⟩⟩
  have : IsFiltered Kge := inferInstance
  have hhom : ∀ x y : D.obj k₀,
      Mono ((c.ι.app k₀).map x y) ∧ WeakEquivalence ((c.ι.app k₀).map x y) := by
    intro x y
    let objX (k : Kge) : D.obj k.1 := (D.map (homOfLE k.2)).obj x
    let objY (k : Kge) : D.obj k.1 := (D.map (homOfLE k.2)).obj y
    have hobjX {k₁ k₂ : Kge} (u : k₁ ⟶ k₂) : (D.map (homOfLE (leOfHom u))).obj (objX k₁) =
        objX k₂ := by
      dsimp only [objX]
      exact (congrArg (fun F : D.obj k₀ ⟶ D.obj k₂.1 ↦ F.obj x) (D.map_comp _ _)).symm
    have hobjY {k₁ k₂ : Kge} (u : k₁ ⟶ k₂) : (D.map (homOfLE (leOfHom u))).obj (objY k₁) =
        objY k₂ := by
      dsimp only [objY]
      exact (congrArg (fun F : D.obj k₀ ⟶ D.obj k₂.1 ↦ F.obj y) (D.map_comp _ _)).symm
    have hcObjX (k : Kge) : (c.ι.app k.1).obj (objX k) = (c.ι.app k₀).obj x :=
      congrArg (fun F : D.obj k₀ ⟶ c.pt ↦ F.obj x) (c.w (homOfLE k.2))
    have hcObjY (k : Kge) : (c.ι.app k.1).obj (objY k) = (c.ι.app k₀).obj y :=
      congrArg (fun F : D.obj k₀ ⟶ c.pt ↦ F.obj y) (c.w (homOfLE k.2))
    let H : Kge ⥤ SSet.{u} :=
      { obj := fun k ↦ (objX k ⟶[SSet.{u}] objY k)
        map := fun {k₁ k₂} u ↦
          (D.map (homOfLE (leOfHom u))).map (objX k₁) (objY k₁) ≫
            eqToHom (by rw [hobjX u, hobjY u])
        map_id := fun k ↦ by
          have hid : (homOfLE (leOfHom (𝟙 k)) : k.1 ⟶ k.1) = 𝟙 k.1 := Subsingleton.elim _ _
          have h1 := eqToHom_map_enriched (by rw [hid, D.map_id k.1] :
            D.map (homOfLE (leOfHom (𝟙 k))) = 𝟙 (D.obj k.1)) (objX k) (objY k)
          exact h1
        map_comp := fun {k₁ k₂ k₃} u v ↦ by
          have huv : (homOfLE (leOfHom (u ≫ v)) : k₁.1 ⟶ k₃.1) =
              homOfLE (leOfHom u) ≫ homOfLE (leOfHom v) := Subsingleton.elim _ _
          have h1 := eqToHom_map_enriched
            (show D.map (homOfLE (leOfHom u)) ≫ D.map (homOfLE (leOfHom v)) =
                D.map (homOfLE (leOfHom (u ≫ v))) by rw [huv]; exact (D.map_comp _ _).symm)
            (objX k₁) (objY k₁)
          have hx1 := hobjX u; have hy1 := hobjY u
          have hcomm : eqToHom (by rw [hx1, hy1]) ≫
              (D.map (homOfLE (leOfHom v))).map (objX k₂) (objY k₂) =
              (D.map (homOfLE (leOfHom v))).map ((D.map (homOfLE (leOfHom u))).obj (objX k₁))
                ((D.map (homOfLE (leOfHom u))).obj (objY k₁)) ≫
              eqToHom (by rw [hx1, hy1]) := by
            generalize ha : (D.map (homOfLE (leOfHom u))).obj (objX k₁) = a at hx1 ⊢
            generalize hb : (D.map (homOfLE (leOfHom u))).obj (objY k₁) = b at hy1 ⊢
            subst hx1; subst hy1
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          rw [Category.assoc, ← Category.assoc (eqToHom _), hcomm, Category.assoc, eqToHom_trans,
            ← Category.assoc]
          have h2 := congrArg (· ≫ eqToHom (show
              ((D.map (homOfLE (leOfHom (u ≫ v)))).obj (objX k₁) ⟶[SSet.{u}]
                (D.map (homOfLE (leOfHom (u ≫ v)))).obj (objY k₁)) =
              (objX k₃ ⟶[SSet.{u}] objY k₃) by rw [hobjX (u ≫ v), hobjY (u ≫ v)])) h1
          have h2' : (D.map (homOfLE (leOfHom (u ≫ v)))).map (objX k₁) (objY k₁) ≫
              eqToHom (show ((D.map (homOfLE (leOfHom (u ≫ v)))).obj (objX k₁) ⟶[SSet.{u}]
                (D.map (homOfLE (leOfHom (u ≫ v)))).obj (objY k₁)) =
                (objX k₃ ⟶[SSet.{u}] objY k₃) by rw [hobjX (u ≫ v), hobjY (u ≫ v)]) =
              ((D.map (homOfLE (leOfHom u))).map (objX k₁) (objY k₁) ≫
                (D.map (homOfLE (leOfHom v))).map ((D.map (homOfLE (leOfHom u))).obj (objX k₁))
                  ((D.map (homOfLE (leOfHom u))).obj (objY k₁))) ≫
              eqToHom (show ((D.map (homOfLE (leOfHom v))).obj
                  ((D.map (homOfLE (leOfHom u))).obj (objX k₁)) ⟶[SSet.{u}]
                  (D.map (homOfLE (leOfHom v))).obj
                  ((D.map (homOfLE (leOfHom u))).obj (objY k₁))) =
                (objX k₃ ⟶[SSet.{u}] objY k₃) by
                  rw [hobjX u, hobjY u, hobjX v, hobjY v]) := by
            have h2a : (D.map (homOfLE (leOfHom (u ≫ v)))).map (objX k₁) (objY k₁) ≫ eqToHom _ =
                ((D.map (homOfLE (leOfHom u)) ≫ D.map (homOfLE (leOfHom v))).map (objX k₁)
                  (objY k₁) ≫ eqToHom _) ≫ eqToHom _ := h2.symm
            rw [Category.assoc, eqToHom_trans] at h2a
            exact h2a
          exact h2'.trans (Category.assoc _ _ _) }
    let cH : Cocone H :=
      { pt := ((c.ι.app k₀).obj x ⟶[SSet.{u}] (c.ι.app k₀).obj y)
        ι :=
          { app := fun k ↦ (c.ι.app k.1).map (objX k) (objY k) ≫
              eqToHom (show ((c.ι.app k.1).obj (objX k) ⟶[SSet.{u}] (c.ι.app k.1).obj (objY k)) =
                ((c.ι.app k₀).obj x ⟶[SSet.{u}] (c.ι.app k₀).obj y) by rw [hcObjX k, hcObjY k])
            naturality := fun {k₁ k₂} u ↦ by
              dsimp only [Functor.const_obj_obj, Functor.const_obj_map, H]
              rw [Category.comp_id]
              have h1 := eqToHom_map_enriched (c.w (homOfLE (leOfHom u))) (objX k₁) (objY k₁)
              have hx1 := hobjX u; have hy1 := hobjY u
              have hcomm : eqToHom (by rw [hx1, hy1]) ≫
                  (c.ι.app k₂.1).map (objX k₂) (objY k₂) =
                  (c.ι.app k₂.1).map ((D.map (homOfLE (leOfHom u))).obj (objX k₁))
                    ((D.map (homOfLE (leOfHom u))).obj (objY k₁)) ≫
                  eqToHom (by rw [hx1, hy1]) := by
                generalize ha : (D.map (homOfLE (leOfHom u))).obj (objX k₁) = a at hx1 ⊢
                generalize hb : (D.map (homOfLE (leOfHom u))).obj (objY k₁) = b at hy1 ⊢
                subst hx1; subst hy1
                simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
              rw [Category.assoc, ← Category.assoc (eqToHom _), hcomm, Category.assoc,
                eqToHom_trans, ← Category.assoc]
              have h2 := congrArg (· ≫ eqToHom (show
                  ((c.ι.app k₁.1).obj (objX k₁) ⟶[SSet.{u}] (c.ι.app k₁.1).obj (objY k₁)) =
                  ((c.ι.app k₀).obj x ⟶[SSet.{u}] (c.ι.app k₀).obj y) by
                    rw [hcObjX k₁, hcObjY k₁])) h1
              have h2' : ((D.map (homOfLE (leOfHom u))).map (objX k₁) (objY k₁) ≫
                  (c.ι.app k₂.1).map ((D.map (homOfLE (leOfHom u))).obj (objX k₁))
                    ((D.map (homOfLE (leOfHom u))).obj (objY k₁))) ≫
                  eqToHom (show ((c.ι.app k₂.1).obj ((D.map (homOfLE (leOfHom u))).obj (objX k₁))
                      ⟶[SSet.{u}] (c.ι.app k₂.1).obj ((D.map (homOfLE (leOfHom u))).obj (objY k₁)))
                      = ((c.ι.app k₀).obj x ⟶[SSet.{u}] (c.ι.app k₀).obj y) by
                        rw [hobjX u, hobjY u, hcObjX k₂, hcObjY k₂]) =
                  (c.ι.app k₁.1).map (objX k₁) (objY k₁) ≫
                    eqToHom (show ((c.ι.app k₁.1).obj (objX k₁) ⟶[SSet.{u}]
                      (c.ι.app k₁.1).obj (objY k₁)) =
                      ((c.ι.app k₀).obj x ⟶[SSet.{u}] (c.ι.app k₀).obj y) by
                        rw [hcObjX k₁, hcObjY k₁]) := by
                have h2a : ((D.map (homOfLE (leOfHom u)) ≫ c.ι.app k₂.1).map (objX k₁) (objY k₁) ≫
                    eqToHom _) ≫ eqToHom _ = (c.ι.app k₁.1).map (objX k₁) (objY k₁) ≫ eqToHom _ :=
                  h2
                rw [Category.assoc, eqToHom_trans] at h2a
                exact h2a
              exact (Category.assoc _ _ _).symm.trans h2' } }
    have hcH : IsColimit cH := by
      refine evaluationJointlyReflectsColimits _ fun n ↦ ?_
      refine Types.FilteredColimit.isColimitOf _ _ ?_ ?_
      · intro e
        obtain ⟨k, ek, hek⟩ := Types.jointly_surjective_of_isColimit (hcEval (op ⦋1⦌) n)
          (simplexToNerve1 e)
        have hsrc_c : (c.ι.app k).obj (ek.obj' 0) = (c.ι.app k₀).obj x :=
          congrArg (fun F : ComposableArrows (LevelCat c.pt n) 1 ↦ F.obj' 0) hek
        have htgt_c : (c.ι.app k).obj (ek.obj' 1) = (c.ι.app k₀).obj y :=
          congrArg (fun F : ComposableArrows (LevelCat c.pt n) 1 ↦ F.obj' 1) hek
        have hsrc0 : ((evalNerve (op ⦋0⦌) (op ⦋0⦌)).mapCocone c).ι.app k
            (objToNerve0 (ek.obj' 0)) =
            ((evalNerve (op ⦋0⦌) (op ⦋0⦌)).mapCocone c).ι.app k₀ (objToNerve0 x) :=
          (evalNerve0_map_objToNerve0 (c.ι.app k) (ek.obj' 0)).trans
            ((congrArg objToNerve0 hsrc_c).trans (evalNerve0_map_objToNerve0 (c.ι.app k₀) x).symm)
        have htgt0 : ((evalNerve (op ⦋0⦌) (op ⦋0⦌)).mapCocone c).ι.app k
            (objToNerve0 (ek.obj' 1)) =
            ((evalNerve (op ⦋0⦌) (op ⦋0⦌)).mapCocone c).ι.app k₀ (objToNerve0 y) :=
          (evalNerve0_map_objToNerve0 (c.ι.app k) (ek.obj' 1)).trans
            ((congrArg objToNerve0 htgt_c).trans (evalNerve0_map_objToNerve0 (c.ι.app k₀) y).symm)
        obtain ⟨k₁, u₁, v₁, huv₁⟩ := (Types.FilteredColimit.isColimit_eq_iff _
          (hcEval (op ⦋0⦌) (op ⦋0⦌))).1 hsrc0
        obtain ⟨k₂, u₂, v₂, huv₂⟩ := (Types.FilteredColimit.isColimit_eq_iff _
          (hcEval (op ⦋0⦌) (op ⦋0⦌))).1 htgt0
        let m : K := max k₁ k₂
        let hm0 : k₀ ≤ m := (leOfHom v₁).trans (le_max_left k₁ k₂)
        let hmk : k ≤ m := (leOfHom u₁).trans (le_max_left k₁ k₂)
        let m' : Kge := ⟨m, hm0⟩
        have hx_m : (D.map (homOfLE hmk)).obj (ek.obj' 0) = objX m' := by
          have h1 : (D.map u₁).obj (ek.obj' 0) = (D.map v₁).obj x := congrArg nerve0ToObj huv₁
          have h2 := congrArg (D.map (homOfLE (le_max_left k₁ k₂))).obj h1
          have hL : (D.map (homOfLE (le_max_left k₁ k₂))).obj ((D.map u₁).obj (ek.obj' 0)) =
              (D.map (homOfLE hmk)).obj (ek.obj' 0) :=
            (congrArg (fun F : D.obj k ⟶ D.obj m ↦ F.obj (ek.obj' 0)) (D.map_comp _ _)).symm
          have hR : (D.map (homOfLE (le_max_left k₁ k₂))).obj ((D.map v₁).obj x) = objX m' :=
            (congrArg (fun F : D.obj k₀ ⟶ D.obj m ↦ F.obj x) (D.map_comp _ _)).symm
          exact hL.symm.trans (h2.trans hR)
        have hy_m : (D.map (homOfLE hmk)).obj (ek.obj' 1) = objY m' := by
          have h1 : (D.map u₂).obj (ek.obj' 1) = (D.map v₂).obj y := congrArg nerve0ToObj huv₂
          have h2 := congrArg (D.map (homOfLE (le_max_right k₁ k₂))).obj h1
          have hL : (D.map (homOfLE (le_max_right k₁ k₂))).obj ((D.map u₂).obj (ek.obj' 1)) =
              (D.map (homOfLE hmk)).obj (ek.obj' 1) :=
            (congrArg (fun F : D.obj k ⟶ D.obj m ↦ F.obj (ek.obj' 1)) (D.map_comp _ _)).symm
          have hR : (D.map (homOfLE (le_max_right k₁ k₂))).obj ((D.map v₂).obj y) = objY m' :=
            (congrArg (fun F : D.obj k₀ ⟶ D.obj m ↦ F.obj y) (D.map_comp _ _)).symm
          exact hL.symm.trans (h2.trans hR)
        let castM : ((D.map (homOfLE hmk)).obj (ek.obj' 0) ⟶[SSet.{u}]
            (D.map (homOfLE hmk)).obj (ek.obj' 1)) ⟶ (objX m' ⟶[SSet.{u}] objY m') :=
          eqToHom (by rw [hx_m, hy_m])
        let em : (H.obj m').obj n :=
          castM.app n (((D.map (homOfLE hmk)).map (ek.obj' 0) (ek.obj' 1)).app n (ek.map' 0 1))
        refine ⟨m', em, ?_⟩
        apply simplexToNerve1_injective
        refine Eq.symm ?_
        let castC : ((c.ι.app m).obj (objX m') ⟶[SSet.{u}] (c.ι.app m).obj (objY m')) ⟶
            ((c.ι.app k₀).obj x ⟶[SSet.{u}] (c.ι.app k₀).obj y) :=
          eqToHom (by rw [hcObjX m', hcObjY m'])
        change simplexToNerve1 (castC.app n (((c.ι.app m).map (objX m') (objY m')).app n em)) =
          simplexToNerve1 e
        rw [hom_cast_app_sset (hcObjX m') (hcObjY m'), ← evalNerve1_map_simplexToNerve1]
        dsimp only [em, castM]
        rw [hom_cast_app_sset hx_m hy_m]
        have hcomp : (evalNerve (op ⦋1⦌) n).map (c.ι.app m)
            ((evalNerve (op ⦋1⦌) n).map (D.map (homOfLE hmk))
              (simplexToNerve1 (ek.map' 0 1))) =
            (evalNerve (op ⦋1⦌) n).map (c.ι.app k) (simplexToNerve1 (ek.map' 0 1)) := by
          have := ConcreteCategory.congr_hom ((evalNerve (op ⦋1⦌) n).map_comp (D.map (homOfLE hmk))
            (c.ι.app m)).symm (simplexToNerve1 (ek.map' 0 1))
          rw [c.w (homOfLE hmk)] at this
          exact this
        have hek_eq : simplexToNerve1 (ek.map' 0 1) = ek :=
          ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
        exact (congrArg ((evalNerve (op ⦋1⦌) n).map (c.ι.app m))
          (evalNerve1_map_simplexToNerve1 (D.map (homOfLE hmk)) (ek.map' 0 1)).symm).trans
          (hcomp.trans ((congrArg ((evalNerve (op ⦋1⦌) n).map (c.ι.app k)) hek_eq).trans hek))
      · intro k₁ k₂ e₁ e₂ heq
        have hN : ((evalNerve (op ⦋1⦌) n).mapCocone c).ι.app k₁.1 (simplexToNerve1 e₁) =
            ((evalNerve (op ⦋1⦌) n).mapCocone c).ι.app k₂.1 (simplexToNerve1 e₂) := by
          change (evalNerve (op ⦋1⦌) n).map (c.ι.app k₁.1) (simplexToNerve1 e₁) =
            (evalNerve (op ⦋1⦌) n).map (c.ι.app k₂.1) (simplexToNerve1 e₂)
          rw [evalNerve1_map_simplexToNerve1, evalNerve1_map_simplexToNerve1]
          have h1 := congrArg simplexToNerve1 heq
          let cast₁ : ((c.ι.app k₁.1).obj (objX k₁) ⟶[SSet.{u}] (c.ι.app k₁.1).obj (objY k₁)) ⟶
              ((c.ι.app k₀).obj x ⟶[SSet.{u}] (c.ι.app k₀).obj y) :=
            eqToHom (by rw [hcObjX k₁, hcObjY k₁])
          let cast₂ : ((c.ι.app k₂.1).obj (objX k₂) ⟶[SSet.{u}] (c.ι.app k₂.1).obj (objY k₂)) ⟶
              ((c.ι.app k₀).obj x ⟶[SSet.{u}] (c.ι.app k₀).obj y) :=
            eqToHom (by rw [hcObjX k₂, hcObjY k₂])
          change simplexToNerve1 (cast₁.app n (((c.ι.app k₁.1).map _ _).app n e₁)) =
            simplexToNerve1 (cast₂.app n (((c.ι.app k₂.1).map _ _).app n e₂)) at h1
          rw [hom_cast_app_sset (hcObjX k₁) (hcObjY k₁),
            hom_cast_app_sset (hcObjX k₂) (hcObjY k₂)] at h1
          exact h1
        obtain ⟨k, u₁, u₂, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff _
          (hcEval (op ⦋1⦌) n)).1 hN
        let k' : Kge := ⟨k, k₁.2.trans (leOfHom u₁)⟩
        let u₁' : k₁ ⟶ k' := homOfLE (leOfHom u₁)
        let u₂' : k₂ ⟶ k' := homOfLE (leOfHom u₂)
        have hu₁_eq : homOfLE (leOfHom u₁') = u₁ := Subsingleton.elim _ _
        have hu₂_eq : homOfLE (leOfHom u₂') = u₂ := Subsingleton.elim _ _
        refine ⟨k', u₁', u₂', ?_⟩
        apply simplexToNerve1_injective
        let cast₁ : ((D.map (homOfLE (leOfHom u₁'))).obj (objX k₁) ⟶[SSet.{u}]
            (D.map (homOfLE (leOfHom u₁'))).obj (objY k₁)) ⟶ (objX k' ⟶[SSet.{u}] objY k') :=
          eqToHom (by rw [hobjX u₁', hobjY u₁'])
        let cast₂ : ((D.map (homOfLE (leOfHom u₂'))).obj (objX k₂) ⟶[SSet.{u}]
            (D.map (homOfLE (leOfHom u₂'))).obj (objY k₂)) ⟶ (objX k' ⟶[SSet.{u}] objY k') :=
          eqToHom (by rw [hobjX u₂', hobjY u₂'])
        change simplexToNerve1 (cast₁.app n (((D.map (homOfLE (leOfHom u₁'))).map _ _).app n e₁)) =
          simplexToNerve1 (cast₂.app n (((D.map (homOfLE (leOfHom u₂'))).map _ _).app n e₂))
        rw [hom_cast_app_sset (hobjX u₁') (hobjY u₁'), hom_cast_app_sset (hobjX u₂') (hobjY u₂'),
          ← evalNerve1_map_simplexToNerve1, ← evalNerve1_map_simplexToNerve1]
        exact (congrArg (fun f : k₁.1 ⟶ k ↦
            (evalNerve (op ⦋1⦌) n).map (D.map f) (simplexToNerve1 e₁)) hu₁_eq).trans
          (hu.trans (congrArg (fun f : k₂.1 ⟶ k ↦
            (evalNerve (op ⦋1⦌) n).map (D.map f) (simplexToNerve1 e₂)) hu₂_eq).symm)
    have hH_mono : ∀ ⦃k₁ k₂ : Kge⦄ (u : k₁ ⟶ k₂), Mono (H.map u) := fun k₁ k₂ u ↦ by
      dsimp only [H]
      have : Mono ((D.map (homOfLE (leOfHom u))).map (objX k₁) (objY k₁)) :=
        (hD (homOfLE (leOfHom u))).2.1 (objX k₁) (objY k₁)
      infer_instance
    have hH_weq : ∀ k : Kge,
        WeakEquivalence (H.map (homOfLE (show (⟨k₀, le_rfl⟩ : Kge) ≤ k from k.2))) :=
      fun k ↦ by
        let u0 : (⟨k₀, le_rfl⟩ : Kge) ⟶ k := homOfLE k.2
        dsimp only [H]
        have : WeakEquivalence
            ((D.map (homOfLE k.2)).map (objX ⟨k₀, le_rfl⟩) (objY ⟨k₀, le_rfl⟩)) :=
          (hD (homOfLE k.2)).2.2.weakEquivalence_map _ _
        have : WeakEquivalence (eqToHom (show
            ((D.map (homOfLE k.2)).obj (objX ⟨k₀, le_rfl⟩) ⟶[SSet.{u}]
              (D.map (homOfLE k.2)).obj (objY ⟨k₀, le_rfl⟩)) =
            (objX k ⟶[SSet.{u}] objY k) by rw [hobjX u0, hobjY u0])) :=
          SSet.modelCategoryQuillen.weakEquivalence_of_isIso _
        infer_instance
    have hmono_bot : Mono (cH.ι.app ⟨k₀, le_rfl⟩) :=
      SSet.modelCategoryQuillen.mono_ι_of_filtered_mono hcH hH_mono ⟨k₀, le_rfl⟩
    let cConst : Cocone ((Functor.const Kge).obj (H.obj ⟨k₀, le_rfl⟩)) :=
      { pt := H.obj ⟨k₀, le_rfl⟩
        ι := { app := fun _ ↦ 𝟙 _ } }
    have hcConst : IsColimit cConst :=
      { desc := fun s ↦ s.ι.app ⟨k₀, le_rfl⟩
        fac := fun s k ↦ by
          dsimp only [cConst]; rw [Category.id_comp]
          have hn := s.ι.naturality (homOfLE (show (⟨k₀, le_rfl⟩ : Kge) ≤ k from k.2))
          exact (Category.comp_id _).symm.trans (hn.symm.trans (Category.id_comp _))
        uniq := fun s m hm ↦ by simpa only [cConst, Category.id_comp] using hm ⟨k₀, le_rfl⟩ }
    let αH : (Functor.const Kge).obj (H.obj ⟨k₀, le_rfl⟩) ⟶ H :=
      { app := fun k ↦ H.map (homOfLE (show (⟨k₀, le_rfl⟩ : Kge) ≤ k from k.2))
        naturality := fun {k₁ k₂} u ↦
          (Category.id_comp _).trans (H.map_comp _ u) }
    have hweq_bot : WeakEquivalence (cH.ι.app ⟨k₀, le_rfl⟩) :=
      SSet.modelCategoryQuillen.weakEquivalence_colimit_map_of_mono hcConst hcH
        (fun _ _ _ ↦ inferInstanceAs (Mono (𝟙 _))) hH_mono αH hH_weq (cH.ι.app ⟨k₀, le_rfl⟩)
        (fun k ↦ by
          dsimp only [cConst, αH]
          rw [Category.id_comp, cH.w])
    have hx0 : objX ⟨k₀, le_rfl⟩ = x :=
      congrArg (fun F : D.obj k₀ ⟶ D.obj k₀ ↦ F.obj x) (D.map_id k₀)
    have hy0 : objY ⟨k₀, le_rfl⟩ = y :=
      congrArg (fun F : D.obj k₀ ⟶ D.obj k₀ ↦ F.obj y) (D.map_id k₀)
    have hfac_aux : ∀ {a b : (D.obj k₀).α} (ha : a = x) (hb : b = y),
        eqToHom (show (x ⟶[SSet.{u}] y) = (a ⟶[SSet.{u}] b) by rw [ha, hb]) ≫
          ((c.ι.app k₀).map a b ≫
            eqToHom (show ((c.ι.app k₀).obj a ⟶[SSet.{u}] (c.ι.app k₀).obj b) =
              ((c.ι.app k₀).obj x ⟶[SSet.{u}] (c.ι.app k₀).obj y) by rw [ha, hb])) =
        (c.ι.app k₀).map x y := by
      rintro _ _ rfl rfl
      exact (Category.id_comp _).trans (Category.comp_id _)
    have hfac : eqToHom (show (x ⟶[SSet.{u}] y) = H.obj ⟨k₀, le_rfl⟩ by
        change (x ⟶[SSet.{u}] y) = (objX ⟨k₀, le_rfl⟩ ⟶[SSet.{u}] objY ⟨k₀, le_rfl⟩)
        rw [hx0, hy0]) ≫ cH.ι.app ⟨k₀, le_rfl⟩ = (c.ι.app k₀).map x y :=
      hfac_aux hx0 hy0
    rw [← hfac]
    have : WeakEquivalence (eqToHom (show (x ⟶[SSet.{u}] y) = H.obj ⟨k₀, le_rfl⟩ by
        change (x ⟶[SSet.{u}] y) = (objX ⟨k₀, le_rfl⟩ ⟶[SSet.{u}] objY ⟨k₀, le_rfl⟩)
        rw [hx0, hy0])) :=
      SSet.modelCategoryQuillen.weakEquivalence_of_isIso _
    exact ⟨inferInstance, inferInstance⟩
  exact ⟨hinj, fun x y ↦ (hhom x y).1,
    { weakEquivalence_map := fun x y ↦ (hhom x y).2
      essSurj := hess }⟩

/-- `AcyclicPushoutProp` is stable under `u`-small transfinite compositions. -/
instance instIsStableUnderTransfiniteCompositionAcyclicPushoutProp :
    AcyclicPushoutProp.{u}.IsStableUnderTransfiniteComposition.{u} := by
  refine ⟨fun J _ _ _ _ ↦ ⟨fun {A B} f hf ↦ ?_⟩⟩
  rcases hf with ⟨t⟩
  have hchain : ∀ j₂ : J, ∀ ⦃j₁ : J⦄ (φ : j₁ ⟶ j₂), AcyclicPushoutProp (t.F.map φ) := by
    intro j₂
    induction j₂ using WellFoundedLT.induction with
    | ind j₂ ih =>
    intro j₁ φ
    by_cases heq : j₁ = j₂
    · subst heq
      have h1 : φ = 𝟙 j₁ := Subsingleton.elim _ _
      rw [h1, t.F.map_id]
      exact AcyclicPushoutProp.id_mem _
    · have hlt : j₁ < j₂ := lt_of_le_of_ne (leOfHom φ) heq
      have hbot : j₂ ≠ ⊥ := fun h0 ↦ not_lt_bot (h0 ▸ hlt)
      by_cases hlim : Order.IsSuccLimit j₂
      · let hcF := (t.isWellOrderContinuous.nonempty_isColimit j₂ hlim).some
        have hsub : ∀ ⦃a b : Set.Iio j₂⦄ (u : a ⟶ b),
            AcyclicPushoutProp (((Set.principalSegIio j₂).monotone.functor ⋙ t.F).map u) :=
          fun a b u ↦ ih b.1 b.2 ((Set.principalSegIio j₂).monotone.functor.map u)
        exact acyclicPushoutProp_colimit_ι ((Set.principalSegIio j₂).monotone.functor ⋙ t.F)
          hsub hcF ⟨j₁, hlt⟩
      · have hpre : ¬ Order.IsSuccPrelimit j₂ := fun hp ↦
          hlim ⟨fun hmin ↦ hbot (le_antisymm (hmin bot_le) bot_le), hp⟩
        rw [Order.not_isSuccPrelimit_iff] at hpre
        obtain ⟨k, hkj⟩ := hpre
        have hlt_k : k < j₂ := hkj.lt
        have hk_nmax : ¬ IsMax k := fun hmax ↦ not_lt_of_ge (hmax hlt_k.le) hlt_k
        have hk_eq : Order.succ k = j₂ := hkj.succ_eq
        have h1k : j₁ ≤ k := by
          by_contra h
          push Not at h
          exact not_lt_of_ge (hkj.ge_of_gt h) hlt
        have hfac : φ = (homOfLE h1k : j₁ ⟶ k) ≫ (homOfLE (Order.le_succ k) : k ⟶ Order.succ k) ≫
            eqToHom hk_eq := Subsingleton.elim _ _
        rw [hfac, t.F.map_comp, t.F.map_comp]
        have h1 : AcyclicPushoutProp (t.F.map (homOfLE h1k : j₁ ⟶ k)) := ih k hlt_k (homOfLE h1k)
        have h2 : AcyclicPushoutProp (t.F.map (homOfLE (Order.le_succ k) : k ⟶ Order.succ k)) :=
          t.map_mem k hk_nmax
        have h3 : AcyclicPushoutProp (t.F.map (eqToHom hk_eq)) := by
          have : IsIso (t.F.map (eqToHom hk_eq)) := inferInstance
          exact ⟨(bijective_obj_of_isIso _).1,
            fun x y ↦ let _ := isIso_map_of_isIso (t.F.map (eqToHom hk_eq)) x y; inferInstance,
            inferInstance⟩
        exact AcyclicPushoutProp.comp_mem _ _ h1 (AcyclicPushoutProp.comp_mem _ _ h2 h3)
  have hcolim : AcyclicPushoutProp (t.incl.app ⊥) :=
    acyclicPushoutProp_colimit_ι t.F (fun _ _ φ ↦ hchain _ φ) t.isColimit ⊥
  have hinv : AcyclicPushoutProp t.isoBot.inv :=
    ⟨(bijective_obj_of_isIso t.isoBot.inv).1,
     fun x y ↦ let _ := isIso_map_of_isIso t.isoBot.inv x y; inferInstance,
     inferInstance⟩
  have hf_eq : f = t.isoBot.inv ≫ t.incl.app ⊥ := t.fac.symm
  rw [hf_eq]
  exact AcyclicPushoutProp.comp_mem _ _ hinv hcolim

end FilteredColimit

/-! ### 2. Quillen Condition `hJ_W`: `bergnerJ.rlp.llp ≤ dwyerKanEquivalences` -/

section QuillenConditionJW

/-- **Quillen Condition `hJ_W`**: Every morphism in `bergnerJ.rlp.llp` is a Dwyer–Kan
equivalence. -/
theorem llp_rlp_bergnerJ_le_dwyerKanEquivalences :
    bergnerJ.{u}.rlp.llp ≤ dwyerKanEquivalences.{u, u} := by
  have hPush : bergnerJ.{u}.pushouts ≤ AcyclicPushoutProp.{u} := bergnerJ_pushouts_le
  have hCopPush : bergnerJ.{u}.coproducts.pushouts ≤ AcyclicPushoutProp.{u} :=
    (MorphismProperty.pushouts_coproducts_le_transfiniteCompositions_pushouts bergnerJ.{u}).trans
      ((MorphismProperty.transfiniteCompositions_monotone hPush).trans
        AcyclicPushoutProp.{u}.transfiniteCompositions_le)
  have hTC : bergnerJ.{u}.coproducts.pushouts.transfiniteCompositions ≤ AcyclicPushoutProp.{u} :=
    (MorphismProperty.transfiniteCompositions_monotone hCopPush).trans
      AcyclicPushoutProp.{u}.transfiniteCompositions_le
  have hRet : (bergnerJ.{u}.coproducts.pushouts.transfiniteCompositions).retracts ≤
      dwyerKanEquivalences.{u, u} :=
    (MorphismProperty.retracts_monotone
      (hTC.trans acyclicPushoutProp_le_dwyerKanEquivalences)).trans
      dwyerKanEquivalences.{u, u}.retracts_le
  have : MorphismProperty.HasSmallObjectArgument.{u} bergnerJ.{u} :=
    hasSmallObjectArgument_enrichedCatSSet bergnerJ.{u}
  rw [MorphismProperty.llp_rlp_of_hasSmallObjectArgument.{u} bergnerJ.{u}]
  exact hRet

end QuillenConditionJW

end

end CategoryTheory.EnrichedCat
