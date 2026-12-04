module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.BergnerDupObj

/-!
# Pushouts of Bergner Generating Acyclic Cofibrations

This file proves that every pushout of a Bergner generating acyclic cofibration in
`bergnerJ = bergnerA1 ⊔ bergnerA2` lies in `AcyclicPushoutProp`:
- `bergnerA1_pushouts_le`: pushouts of `U(Λ[n+1, k]) ⟶ U(Δ[n+1])` via the pushout bridge to
  `FixedObjCat` and `anodyneExtensions_map_of_mem_llp_rlp_fixedObjJ`.
- `bergnerA2_pushouts_le`: pushouts of `genA2Map S : M₀(S) ⟶ H(S)` via rectification
  (`exists_fixedObjW_to_dup`), left properness of `FixedObjCat`
  (`isLeftProper_fixedObjModelCategory`), and the explicit object-duplication pushout
  `isPushout_dupObj`.
- `bergnerJ_pushouts_le`: combined pushout theorem for `bergnerJ = bergnerA1 ⊔ bergnerA2`.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomotopicalAlgebra CategoryTheory.EnrichedCat.FixedObjCat Opposite
open scoped SSet.modelCategoryQuillen Simplicial
open PaperLib.CategoryTheory.MorphismProperty
  (isWeakFactorizationSystem_llp_rlp_of_hasSmallObjectArgument)

namespace CategoryTheory.EnrichedCat

@[expose] public section

/-! ### 4. Pushouts of `bergnerA1` and `bergnerA2` Lie in `AcyclicPushoutProp` -/

section Pushouts

private lemma some_inj {O : Type u} : Function.Injective (Option.some : O → Option O) :=
  Option.some_injective O

/-- Every pushout of a type-A1 generator `U(Λ[n+1, k]) ⟶ U(Δ[n+1])` lies in
`AcyclicPushoutProp`. -/
theorem bergnerA1_pushouts_le : bergnerA1.{u}.pushouts ≤ AcyclicPushoutProp.{u} := by
  intro C D f hf
  rcases hf with ⟨A, B, g, f_top, f_bot, hg, hpo⟩
  rcases hg with ⟨⟨n, k⟩⟩
  let ι := (SSet.horn (n + 1) k).ι
  let gO : TwoObj.{u} → C.α := f_top.obj
  let i₀ : ofEnrichedCat (twoObjCat (SSet.horn (n + 1) k).toSSet) ⟶
      ofEnrichedCat (twoObjCat Δ[n + 1]) :=
    { map := fun a b ↦ (twoObjCatFunctor.map ι).map a b
      map_id := fun a ↦ (twoObjCatFunctor.map ι).map_id a
      map_comp := fun a b c ↦ (twoObjCatFunctor.map ι).map_comp a b c }
  have hmemJ : (fixedObjJ C.α).rlp.llp ((changeObjLeft gO).map i₀) := by
    intro X Y p hp
    have hp_kan : HasLiftingProperty ι (p.map (gO .src) (gO .tgt)) :=
      (mem_rlp_fixedObjJ_iff C.α p).1 hp (gO .src) (gO .tgt) ι
        (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) k)
    refine ((changeObjAdj gO).hasLiftingProperty_iff i₀ p).2 ⟨fun {fL fR} sq ↦ ?_⟩
    have hsq : CommSq (fL.map .src .tgt) ι (p.map (gO .src) (gO .tgt)) (fR.map .src .tgt) :=
      ⟨congrArg (fun φ ↦ φ.map .src .tgt) sq.w⟩
    have : hsq.HasLift := hp_kan.sq_hasLift hsq
    let ℓ : ofEnrichedCat (twoObjCat Δ[n + 1]) ⟶ (changeObjRight gO).obj X :=
      { map := fun a b ↦ match a, b with
          | .src, .src => X.idHom (gO .src)
          | .src, .tgt => hsq.lift
          | .tgt, .src =>
            { app := fun _ ↦ ↾fun e ↦ PEmpty.elim e
              naturality := fun _ _ _ ↦ SimplicialLeftMod.type_ext fun e ↦ PEmpty.elim e }
          | .tgt, .tgt => X.idHom (gO .tgt)
        map_id := fun a ↦ by cases a <;> exact Category.id_comp _
        map_comp := fun a b c ↦ by
          cases a <;> cases b <;> cases c
          · exact SimplicialLeftMod.sset_ext fun m _ ↦
              (SimplicialLeftMod.sset_app_eq (idHom_whiskerRight_comp X (gO .src) (gO .src)) m
                (PUnit.unit, (X.idHom (gO .src)).app m PUnit.unit)).symm
          · exact SimplicialLeftMod.sset_ext fun m ⟨_, x⟩ ↦
              (SimplicialLeftMod.sset_app_eq (idHom_whiskerRight_comp X (gO .src) (gO .tgt)) m
                (PUnit.unit, hsq.lift.app m x)).symm
          · exact SimplicialLeftMod.sset_ext fun _ p ↦ PEmpty.elim p.2
          · exact SimplicialLeftMod.sset_ext fun m ⟨x, _⟩ ↦
              (SimplicialLeftMod.sset_app_eq (whiskerLeft_idHom_comp X (gO .src) (gO .tgt)) m
                (hsq.lift.app m x, PUnit.unit)).symm
          · exact SimplicialLeftMod.sset_ext fun _ p ↦ PEmpty.elim p.1
          · exact SimplicialLeftMod.sset_ext fun _ p ↦ PEmpty.elim p.1
          · exact SimplicialLeftMod.sset_ext fun _ p ↦ PEmpty.elim p.2
          · exact SimplicialLeftMod.sset_ext fun m _ ↦
              (SimplicialLeftMod.sset_app_eq (idHom_whiskerRight_comp X (gO .tgt) (gO .tgt)) m
                (PUnit.unit, (X.idHom (gO .tgt)).app m PUnit.unit)).symm }
    refine ⟨⟨ℓ, hom_ext fun a b ↦ ?_, hom_ext fun a b ↦ ?_⟩⟩
    · cases a <;> cases b
      · exact (Category.id_comp _).trans (fL.map_id .src).symm
      · exact hsq.fac_left
      · exact SimplicialLeftMod.sset_ext fun _ e ↦ PEmpty.elim e
      · exact (Category.id_comp _).trans (fL.map_id .tgt).symm
    · cases a <;> cases b
      · exact (p.map_id (gO .src)).trans (fR.map_id .src).symm
      · exact hsq.fac_right
      · exact SimplicialLeftMod.sset_ext fun _ e ↦ PEmpty.elim e
      · exact (p.map_id (gO .tgt)).trans (fR.map_id .tgt).symm
  let f_top' : (toEnrichedCat TwoObj.{u}).obj
      (ofEnrichedCat (twoObjCat (SSet.horn (n + 1) k).toSSet)) ⟶
      (toEnrichedCat C.α).obj (ofEnrichedCat C) :=
    { obj := f_top.obj
      map := f_top.map
      map_id := f_top.map_id
      map_comp := f_top.map_comp }
  let f_adj : (changeObjLeft gO).obj (ofEnrichedCat (twoObjCat (SSet.horn (n + 1) k).toSSet)) ⟶
      ofEnrichedCat C :=
    ((changeObjAdj gO).homEquiv _ _).symm (toChangeObjRightHom f_top')
  let i' : ofEnrichedCat C ⟶ pushout ((changeObjLeft gO).map i₀) f_adj := pushout.inr _ _
  have hpoF : IsPushout ((changeObjLeft gO).map i₀) f_adj (pushout.inl _ _) i' :=
    IsPushout.of_hasPushout _ _
  have hi'_llpJ : (fixedObjJ C.α).rlp.llp i' :=
    MorphismProperty.of_isPushout hpoF.flip hmemJ
  have hpoEnr : IsPushout (twoObjCatFunctor.map ι) f_top
      (toEnrichedCatUnit gO _ ≫ (toEnrichedCat C.α).map (pushout.inl _ _))
      ((toEnrichedCat C.α).map i') :=
    isPushout_toEnrichedCat_of_changeObjLeft i₀ f_top' (pushout.inl _ _) i' hpoF
  have hAcyc_i' : AcyclicPushoutProp ((toEnrichedCat C.α).map i') := by
    refine ⟨fun _ _ h ↦ h, fun x y ↦ ?_,
      isDwyerKanEquivalence_toEnrichedCat_map (llp_rlp_fixedObjJ_le_fixedObjW C.α _ hi'_llpJ)⟩
    exact SSet.anodyneExtensions_le_monomorphisms _
      (anodyneExtensions_map_of_mem_llp_rlp_fixedObjJ C.α hi'_llpJ x y)
  let e : Arrow.mk ((toEnrichedCat C.α).map i') ≅ Arrow.mk f :=
    Arrow.isoMk (Iso.refl C) (hpoEnr.isoIsPushout _ _ hpo.flip)
      (by
        dsimp only [Arrow.mk_hom, Iso.refl_hom]
        exact (Category.id_comp f).trans (hpoEnr.inr_isoIsPushout_hom _ _ hpo.flip).symm)
  exact (AcyclicPushoutProp.arrow_mk_iso_iff e).1 hAcyc_i'

/-- Pushing out `addIsolatedIncl punitToSrc _ M` along `f : M ⟶ C` in `EnrichedCat SSet` yields
`addIsolatedIncl Option.some _ (ofEnrichedCat C)`. -/
private lemma isPushout_addIsolatedIncl_punitToSrc (M : FixedObjCat.{u} PUnit.{u + 1})
    (C : EnrichedCat.{u, u + 1, u} SSet.{u}) (f : (toEnrichedCat PUnit.{u + 1}).obj M ⟶ C) :
    let x₀ := f.obj PUnit.unit
    let g := twoObjToOption x₀
    let fC : M ⟶ (changeObjRight (fun _ : PUnit.{u + 1} ↦ x₀)).obj (ofEnrichedCat C) :=
      { map := fun _ _ ↦ f.map PUnit.unit PUnit.unit
        map_id := fun _ ↦ f.map_id PUnit.unit
        map_comp := fun _ _ _ ↦ f.map_comp PUnit.unit PUnit.unit PUnit.unit }
    let fTopFix : (addIsolated punitToSrc.{u} punitToSrc_injective).obj M ⟶
        (changeObjRight g).obj ((addIsolated Option.some some_inj).obj
          (ofEnrichedCat C)) :=
      ((addIsolatedAdj punitToSrc.{u} punitToSrc_injective).homEquiv _ _).symm
        (fC ≫ (changeObjRight (fun _ : PUnit.{u + 1} ↦ x₀)).map
          ((addIsolatedAdj Option.some some_inj).unit.app (ofEnrichedCat C)))
    let fTop : (toEnrichedCat TwoObj.{u}).obj
        ((addIsolated punitToSrc.{u} punitToSrc_injective).obj M) ⟶
        (toEnrichedCat (Option C.α)).obj ((addIsolated Option.some some_inj).obj
          (ofEnrichedCat C)) :=
      { obj := g
        map := fun a b ↦ fTopFix.map a b
        map_id := fun a ↦ fTopFix.map_id a
        map_comp := fun a b c ↦ fTopFix.map_comp a b c }
    IsPushout (addIsolatedIncl punitToSrc.{u} punitToSrc_injective M) f fTop
      (addIsolatedIncl Option.some some_inj (ofEnrichedCat C)) := by
  intro x₀ g fC fTopFix fTop
  let adjS := addIsolatedAdj (Option.some : C.α → Option C.α) some_inj
  let adjP := addIsolatedAdj punitToSrc.{u} punitToSrc_injective
  have hw : addIsolatedIncl punitToSrc.{u} punitToSrc_injective M ≫ fTop =
      f ≫ addIsolatedIncl Option.some some_inj (ofEnrichedCat C) := by
    refine EnrichedFunctor.ext SSet.{u} (fun ⟨⟩ ↦ rfl) fun ⟨⟩ ⟨⟩ ↦ ?_
    refine (Category.comp_id _).trans ?_
    have h := congrArg (fun φ : M ⟶ _ ↦ φ.map PUnit.unit PUnit.unit)
      ((adjP.homEquiv_unit (X := M)
          (Y := (changeObjRight g).obj ((addIsolated Option.some some_inj).obj
            (ofEnrichedCat C)))
          (f := (adjP.homEquiv M _).symm
            (fC ≫ (changeObjRight (fun _ : PUnit.{u + 1} ↦ x₀)).map
              (adjS.unit.app (ofEnrichedCat C))))).symm.trans
        ((adjP.homEquiv M _).apply_symm_apply _))
    exact h
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk hw ?_ ?_ ?_ ?_⟩⟩
  · intro s
    let objD : Option C.α → s.pt.α := fun u ↦ Option.casesOn u (s.inl.obj .tgt) s.inr.obj
    let mapD : (addIsolated Option.some some_inj).obj (ofEnrichedCat C) ⟶
        (changeObjRight objD).obj (ofEnrichedCat s.pt) :=
      (adjS.homEquiv (ofEnrichedCat C) ((changeObjRight objD).obj (ofEnrichedCat s.pt))).symm
        { map := fun a b ↦ s.inr.map a b
          map_id := fun a ↦ s.inr.map_id a
          map_comp := fun a b c ↦ s.inr.map_comp a b c }
    exact
      { obj := objD
        map := fun u v ↦ mapD.map u v
        map_id := fun u ↦ mapD.map_id u
        map_comp := fun u v w ↦ mapD.map_comp u v w }
  · intro s
    let objD : Option C.α → s.pt.α := fun u ↦ Option.casesOn u (s.inl.obj .tgt) s.inr.obj
    have hsrc : s.inr.obj x₀ = s.inl.obj .src :=
      (congrArg (fun φ : (toEnrichedCat PUnit.{u + 1}).obj M ⟶ s.pt ↦ φ.obj PUnit.unit)
        s.condition).symm
    have hobj : ∀ a : TwoObj.{u}, objD (g a) = s.inl.obj a := fun a ↦
      match a with
      | .src => hsrc
      | .tgt => rfl
    have homEq : ∀ {x₁ x₂ y₁ y₂ : s.pt.α}, x₁ = x₂ → y₁ = y₂ →
        (ofEnrichedCat s.pt).Hom x₁ y₁ = (ofEnrichedCat s.pt).Hom x₂ y₂ := by
      rintro _ _ _ _ rfl rfl; rfl
    have idEq : ∀ {x₁ x₂ : s.pt.α} (hx : x₁ = x₂),
        (ofEnrichedCat s.pt).idHom x₁ ≫ eqToHom (homEq hx hx) =
          (ofEnrichedCat s.pt).idHom x₂ := by
      rintro _ _ rfl; exact Category.comp_id _
    have compEq : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : s.pt.α} (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂),
        (ofEnrichedCat s.pt).compHom x₁ y₁ z₁ ≫ eqToHom (homEq hx hz) =
          (eqToHom (homEq hx hy) ⊗ₘ eqToHom (homEq hy hz)) ≫
            (ofEnrichedCat s.pt).compHom x₂ y₂ z₂ := by
      rintro _ _ _ _ _ _ rfl rfl rfl
      simp only [eqToHom_refl, tensorHom_id, id_whiskerRight, Category.comp_id, Category.id_comp]
    let mapD : (addIsolated Option.some some_inj).obj (ofEnrichedCat C) ⟶
        (changeObjRight objD).obj (ofEnrichedCat s.pt) :=
      (adjS.homEquiv (ofEnrichedCat C) ((changeObjRight objD).obj (ofEnrichedCat s.pt))).symm
        { map := fun x y ↦ s.inr.map x y
          map_id := fun x ↦ s.inr.map_id x
          map_comp := fun x y z ↦ s.inr.map_comp x y z }
    let lhsF : (addIsolated punitToSrc.{u} punitToSrc_injective).obj M ⟶
        (changeObjRight s.inl.obj).obj (ofEnrichedCat s.pt) :=
      { map := fun a b ↦ (fTop.map a b ≫ mapD.map (g a) (g b)) ≫
            eqToHom (homEq (hobj a) (hobj b))
        map_id := fun a ↦
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) (fTop.map_id a)).trans (mapD.map_id (g a))))).trans
              (idEq (hobj a)))
        map_comp := fun a b c ↦ by
          have hstep : ((addIsolated punitToSrc.{u} punitToSrc_injective).obj M).compHom a b c ≫
              fTop.map a c ≫ mapD.map (g a) (g c) =
              ((fTop.map a b ≫ mapD.map (g a) (g b)) ⊗ₘ (fTop.map b c ≫ mapD.map (g b) (g c))) ≫
                (ofEnrichedCat s.pt).compHom (objD (g a)) (objD (g b)) (objD (g c)) :=
            (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) (fTop.map_comp a b c)).trans
                ((Category.assoc _ _ _).trans
                  ((congrArg (_ ≫ ·) (mapD.map_comp (g a) (g b) (g c))).trans
                    ((Category.assoc _ _ _).symm.trans
                      (congrArg (· ≫ _) (tensorHom_comp_tensorHom _ _ _ _))))))
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ eqToHom (homEq (hobj a) (hobj c))) hstep).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) (compEq (hobj a) (hobj b) (hobj c))).trans
                  ((Category.assoc _ _ _).symm.trans
                    (congrArg (· ≫ _) (tensorHom_comp_tensorHom _ _ _ _)))))) }
    let rhsF : (addIsolated punitToSrc.{u} punitToSrc_injective).obj M ⟶
        (changeObjRight s.inl.obj).obj (ofEnrichedCat s.pt) :=
      { map := fun a b ↦ s.inl.map a b
        map_id := fun a ↦ s.inl.map_id a
        map_comp := fun a b c ↦ s.inl.map_comp a b c }
    have hEq : lhsF = rhsF := by
      apply (adjP.homEquiv M _).injective
      refine hom_ext fun ⟨⟩ ⟨⟩ ↦ ?_
      have hL := congrArg (fun φ : M ⟶ _ ↦ φ.map PUnit.unit PUnit.unit)
        (adjP.homEquiv_unit (X := M) (Y := (changeObjRight s.inl.obj).obj (ofEnrichedCat s.pt))
          (f := lhsF))
      have hR := congrArg (fun φ : M ⟶ _ ↦ φ.map PUnit.unit PUnit.unit)
        (adjP.homEquiv_unit (X := M) (Y := (changeObjRight s.inl.obj).obj (ofEnrichedCat s.pt))
          (f := rhsF))
      refine hL.trans (Eq.trans ?_ hR.symm)
      have hS : (adjS.unit.app (ofEnrichedCat C)).map x₀ x₀ ≫ mapD.map (some x₀) (some x₀) =
          s.inr.map x₀ x₀ :=
        congrArg (fun φ : ofEnrichedCat C ⟶ _ ↦ φ.map x₀ x₀)
          ((adjS.homEquiv_unit (X := ofEnrichedCat C)
              (Y := (changeObjRight objD).obj (ofEnrichedCat s.pt)) (f := mapD)).symm.trans
            ((adjS.homEquiv (ofEnrichedCat C) _).apply_symm_apply _))
      have hmap_eq : ∀ {A B : EnrichedCat.{u, u + 1, u} SSet.{u}} (F G : A ⟶ B) (hFG : F = G)
          (a b : A), F.map a b ≫ eqToHom (by rw [hFG]) = G.map a b := by
        intro A B F G hFG a b; subst hFG; exact Category.comp_id _
      have hW : (adjP.unit.app M).map PUnit.unit PUnit.unit ≫ fTop.map .src .src =
          f.map PUnit.unit PUnit.unit ≫ (adjS.unit.app (ofEnrichedCat C)).map x₀ x₀ :=
        (Category.comp_id _).symm.trans (hmap_eq _ _ hw PUnit.unit PUnit.unit)
      have hCond : (adjP.unit.app M).map PUnit.unit PUnit.unit ≫ s.inl.map .src .src =
          (f.map PUnit.unit PUnit.unit ≫ s.inr.map x₀ x₀) ≫ eqToHom (homEq hsrc hsrc) :=
        (hmap_eq _ _ s.condition.symm PUnit.unit PUnit.unit).symm
      change (adjP.unit.app M).map PUnit.unit PUnit.unit ≫
          (fTop.map .src .src ≫ mapD.map (some x₀) (some x₀)) ≫ eqToHom (homEq hsrc hsrc) =
        (adjP.unit.app M).map PUnit.unit PUnit.unit ≫ s.inl.map .src .src
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ eqToHom (homEq hsrc hsrc))
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) hW).trans
              ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hS))))).trans hCond.symm)
    refine EnrichedFunctor.ext SSet.{u} hobj fun a b ↦ ?_
    exact congrArg (fun φ ↦ φ.map a b) hEq
  · intro s
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun a b ↦ ?_
    refine (Category.comp_id _).trans ?_
    exact congrArg (fun φ : ofEnrichedCat C ⟶ _ ↦ φ.map a b)
      ((adjS.homEquiv_unit (X := ofEnrichedCat C) (Y := _) (f := _)).symm.trans
        ((adjS.homEquiv (ofEnrichedCat C) _).apply_symm_apply _))
  · intro s m hm₁ hm₂
    have hobj : ∀ u : Option C.α, m.obj u = Option.casesOn u (s.inl.obj .tgt) s.inr.obj := fun u ↦
      match u with
      | some a => congrArg (fun F : C ⟶ s.pt ↦ F.obj a) hm₂
      | none => congrArg
          (fun F : (toEnrichedCat TwoObj.{u}).obj
            ((addIsolated punitToSrc.{u} punitToSrc_injective).obj M) ⟶ s.pt ↦ F.obj TwoObj.tgt)
          hm₁
    let objD : Option C.α → s.pt.α := fun u ↦ Option.casesOn u (s.inl.obj .tgt) s.inr.obj
    have homEq : ∀ {x₁ x₂ y₁ y₂ : s.pt.α}, x₁ = x₂ → y₁ = y₂ →
        (ofEnrichedCat s.pt).Hom x₁ y₁ = (ofEnrichedCat s.pt).Hom x₂ y₂ := by
      rintro _ _ _ _ rfl rfl; rfl
    have idEq : ∀ {x₁ x₂ : s.pt.α} (hx : x₁ = x₂),
        (ofEnrichedCat s.pt).idHom x₁ ≫ eqToHom (homEq hx hx) =
          (ofEnrichedCat s.pt).idHom x₂ := by
      rintro _ _ rfl; exact Category.comp_id _
    have compEq : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : s.pt.α} (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂),
        (ofEnrichedCat s.pt).compHom x₁ y₁ z₁ ≫ eqToHom (homEq hx hz) =
          (eqToHom (homEq hx hy) ⊗ₘ eqToHom (homEq hy hz)) ≫
            (ofEnrichedCat s.pt).compHom x₂ y₂ z₂ := by
      rintro _ _ _ _ _ _ rfl rfl rfl
      simp only [eqToHom_refl, tensorHom_id, id_whiskerRight, Category.comp_id, Category.id_comp]
    let mF : (addIsolated Option.some some_inj).obj (ofEnrichedCat C) ⟶
        (changeObjRight objD).obj (ofEnrichedCat s.pt) :=
      { map := fun u v ↦ m.map u v ≫ eqToHom (homEq (hobj u) (hobj v))
        map_id := fun u ↦ (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (m.map_id u)).trans (idEq (hobj u)))
        map_comp := fun u v w ↦
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ eqToHom (homEq (hobj u) (hobj w))) (m.map_comp u v w)).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) (compEq (hobj u) (hobj v) (hobj w))).trans
                  ((Category.assoc _ _ _).symm.trans
                    (congrArg (· ≫ _) (tensorHom_comp_tensorHom _ _ _ _)))))) }
    have hmEq : mF = (adjS.homEquiv (ofEnrichedCat C)
        ((changeObjRight objD).obj (ofEnrichedCat s.pt))).symm
        { map := fun x y ↦ s.inr.map x y
          map_id := fun x ↦ s.inr.map_id x
          map_comp := fun x y z ↦ s.inr.map_comp x y z } := by
      apply (adjS.homEquiv (ofEnrichedCat C)
        ((changeObjRight objD).obj (ofEnrichedCat s.pt))).injective
      rw [Equiv.apply_symm_apply]
      refine hom_ext fun a b ↦ ?_
      have hL := congrArg (fun φ : ofEnrichedCat C ⟶ _ ↦ φ.map a b)
        (adjS.homEquiv_unit (X := ofEnrichedCat C)
          (Y := (changeObjRight objD).obj (ofEnrichedCat s.pt)) (f := mF))
      refine hL.trans ?_
      have h2 : ∀ (F G : C ⟶ s.pt) (hFG : F = G),
          F.map a b ≫ eqToHom (by rw [hFG]) = G.map a b := by
        intro F G hFG; subst hFG; exact Category.comp_id _
      exact (Category.assoc _ _ _).symm.trans (h2 _ _ hm₂)
    refine EnrichedFunctor.ext SSet.{u} hobj fun u v ↦ ?_
    exact congrArg (fun φ ↦ φ.map u v) hmEq

/-- Composition isomorphism between the two iterated isolated-object extensions from `PUnit` to
`Option O` landing at `some x₀`. -/
private noncomputable def addIsolatedCompIso {O : Type u} (x₀ : O) :
    addIsolated punitToSrc.{u} punitToSrc_injective ⋙
        addIsolated (twoObjToOption x₀) (twoObjToOption_injective x₀) ≅
      addIsolated (fun _ : PUnit.{u + 1} ↦ x₀) (fun _ _ _ ↦ Subsingleton.elim _ _) ⋙
        addIsolated (Option.some : O → Option O) some_inj :=
  ((addIsolatedAdj punitToSrc.{u} punitToSrc_injective).comp
    (addIsolatedAdj (twoObjToOption x₀) (twoObjToOption_injective x₀))).leftAdjointUniq
    ((addIsolatedAdj (fun _ : PUnit.{u + 1} ↦ x₀) (fun _ _ _ ↦ Subsingleton.elim _ _)).comp
      (addIsolatedAdj (Option.some : O → Option O) some_inj))

/-- Compatibility of `addIsolatedCompIso x₀` with `addIsolatedTwoPunitToSome x₀ f`. -/
private lemma addIsolatedCompIso_hom_comp {O : Type u} {M : FixedObjCat.{u} PUnit.{u + 1}}
    {E : FixedObjCat.{u} O} (x₀ : O)
    (f : M ⟶ (changeObjRight (fun _ : PUnit.{u + 1} ↦ x₀)).obj E) :
    (addIsolatedCompIso x₀).hom.app M ≫
      (addIsolated (Option.some : O → Option O) some_inj).map
        (((addIsolatedAdj (fun _ : PUnit.{u + 1} ↦ x₀)
          (fun _ _ _ ↦ Subsingleton.elim _ _)).homEquiv M E).symm f) =
      addIsolatedTwoPunitToSome x₀ f := by
  let g := twoObjToOption x₀
  let hg := twoObjToOption_injective x₀
  let p0 : PUnit.{u + 1} → O := fun _ ↦ x₀
  let hp0 : Function.Injective p0 := fun _ _ _ ↦ Subsingleton.elim _ _
  let adjL := (addIsolatedAdj punitToSrc.{u} punitToSrc_injective).comp (addIsolatedAdj g hg)
  let adjR := (addIsolatedAdj p0 hp0).comp
    (addIsolatedAdj (Option.some : O → Option O) some_inj)
  apply (adjL.homEquiv M ((addIsolated Option.some some_inj).obj E)).injective
  have hL : adjL.homEquiv M _ ((addIsolatedCompIso x₀).hom.app M ≫
      (addIsolated Option.some some_inj).map
        (((addIsolatedAdj p0 hp0).homEquiv M E).symm f)) =
      adjR.homEquiv M _ ((addIsolated Option.some some_inj).map
        (((addIsolatedAdj p0 hp0).homEquiv M E).symm f)) := by
    rw [adjL.homEquiv_unit, adjR.homEquiv_unit, Functor.map_comp, ← Category.assoc]
    exact congrArg (· ≫ _) (Adjunction.unit_leftAdjointUniq_hom_app adjL adjR M)
  refine hL.trans ?_
  have hR1 : adjR.homEquiv M _ ((addIsolated Option.some some_inj).map
      (((addIsolatedAdj p0 hp0).homEquiv M E).symm f)) =
      f ≫ (changeObjRight p0).map
        ((addIsolatedAdj Option.some some_inj).unit.app E) := by
    change ((addIsolatedAdj p0 hp0).homEquiv M _)
      (((addIsolatedAdj Option.some some_inj).homEquiv _ _)
        ((addIsolated Option.some some_inj).map
          (((addIsolatedAdj p0 hp0).homEquiv M E).symm f))) = _
    rw [(addIsolatedAdj Option.some some_inj).homEquiv_unit]
    rw [← Functor.comp_map, ← (addIsolatedAdj Option.some some_inj).unit.naturality]
    rw [(addIsolatedAdj p0 hp0).homEquiv_naturality_right]
    dsimp only [Functor.id_obj, Functor.id_map]
    rw [Equiv.apply_symm_apply]
  have hR2 : adjL.homEquiv M _ (addIsolatedTwoPunitToSome x₀ f) =
      f ≫ (changeObjRight p0).map
        ((addIsolatedAdj Option.some some_inj).unit.app E) :=
    addIsolatedTwoPunitToSome_homEquiv x₀ f
  exact hR1.trans hR2.symm

/-- Rectification data for an A2 generator `S : SmallIsoTwoObj`: a trivial cofibration
`j₀ : genA2Src S ⟶ M₁` such that pushing out `genA2FixedCof S` along `j₀` admits a local weak
equivalence `q : H₁ ⟶ dupCat M₁` under `M₁₊`. -/
lemma exists_rectify_pushout_data (S : SmallIsoTwoObj) :
    ∃ (M₁ : FixedObjCat.{u} PUnit.{u + 1}) (j₀ : genA2Src.{u} S ⟶ M₁)
      (H₁ : FixedObjCat.{u} TwoObj.{u})
      (i₁ : (addIsolated punitToSrc.{u} punitToSrc_injective).obj M₁ ⟶ H₁)
      (jH : genA2Tgt.{u} S ⟶ H₁) (q : H₁ ⟶ dupCat M₁),
      (fixedObjJ PUnit.{u + 1}).rlp.llp j₀ ∧
      IsPushout (genA2FixedCof.{u} S)
        ((addIsolated punitToSrc.{u} punitToSrc_injective).map j₀) jH i₁ ∧
      i₁ ≫ q = addIsolatedPunitToDup M₁ ∧
      fixedObjW TwoObj.{u} q := by
  let M₀ := genA2Src.{u} S
  let H := genA2Tgt.{u} S
  obtain ⟨X, jS, hjS_llp, hjS_weq, hX_kan⟩ := exists_fixedObj_fibrantReplacement S.toFixedObjCat.{u}
  let _ : SimplicialCategory.IsLocallyKan ((toEnrichedCat TwoObj.{u}).obj X) := hX_kan
  let u₀ : (S.toFixedObjCat.{u}.Hom .src .tgt).obj (op ⦋0⦌) :=
    ULift.up (_root_.Quotient.mk (S.setoid 0 .src .tgt) .genU)
  let uX : (X.Hom .src .tgt).obj (op ⦋0⦌) := (jS.map .src .tgt).app (op ⦋0⦌) u₀
  have huX : IsIso (TauCeti.SimplicialHomotopyCategory.homMk
      (C := (toEnrichedCat TwoObj.{u}).obj X) (X := TwoObj.src) (Y := TwoObj.tgt) uX) := by
    let F := (toEnrichedCat TwoObj.{u}).map jS
    have hmap : F.mapHomotopyCategory.map
        (TauCeti.SimplicialHomotopyCategory.homMk
          (C := (toEnrichedCat TwoObj.{u}).obj S.toFixedObjCat.{u})
          (X := TwoObj.src) (Y := TwoObj.tgt) u₀) =
        TauCeti.SimplicialHomotopyCategory.homMk
          (C := (toEnrichedCat TwoObj.{u}).obj X) (X := TwoObj.src) (Y := TwoObj.tgt) uX :=
      F.mapHomotopyCategory_map_homMk u₀
    let _ : IsIso (TauCeti.SimplicialHomotopyCategory.homMk
        (C := (toEnrichedCat TwoObj.{u}).obj S.toFixedObjCat.{u})
        (X := TwoObj.src) (Y := TwoObj.tgt) u₀) := S.isIso_homMk_genU
    exact hmap ▸ (inferInstance : IsIso (F.mapHomotopyCategory.map
      (TauCeti.SimplicialHomotopyCategory.homMk
        (C := (toEnrichedCat TwoObj.{u}).obj S.toFixedObjCat.{u})
        (X := TwoObj.src) (Y := TwoObj.tgt) u₀)))
  have hH_cof : (fixedObjI TwoObj.{u}).rlp.llp (discreteTo TwoObj.{u} H) := by
    have h1 : (fixedObjI TwoObj.{u}).rlp.llp
        ((addIsolated punitToSrc.{u} punitToSrc_injective).map (discreteTo PUnit.{u + 1} M₀)) :=
      addIsolated_cofibration punitToSrc.{u} punitToSrc_injective (genA2Src_cofibrant.{u} S)
    have hdisc : discrete TwoObj.{u} ⟶
        (addIsolated punitToSrc.{u} punitToSrc_injective).obj (discrete PUnit.{u + 1}) :=
      discreteTo TwoObj.{u} _
    have hdisc_iso : IsIso hdisc := by
      let h1_adj := (addIsolatedAdj punitToSrc.{u} punitToSrc_injective).homEquiv
        (discrete PUnit.{u + 1}) (discrete TwoObj.{u})
      refine ⟨h1_adj.symm (discreteTo PUnit.{u + 1} _),
        (discreteTo_unique _ _ _).trans (discreteTo_unique _ _ _).symm, ?_⟩
      apply ((addIsolatedAdj punitToSrc.{u} punitToSrc_injective).homEquiv
        (discrete PUnit.{u + 1}) _).injective
      rw [Adjunction.homEquiv_naturality_right]
      dsimp only [h1_adj]
      rw [Equiv.apply_symm_apply]
      exact (discreteTo_unique _ _ _).trans (discreteTo_unique _ _ _).symm
    have : IsIso hdisc := hdisc_iso
    have hcomp : discreteTo TwoObj.{u} H =
        hdisc ≫
          (addIsolated punitToSrc.{u} punitToSrc_injective).map (discreteTo PUnit.{u + 1} M₀) ≫
          genA2FixedCof.{u} S :=
      (discreteTo_unique _ _ _).symm
    rw [hcomp]
    exact (fixedObjI TwoObj.{u}).rlp.llp.comp_mem _ _
      (MorphismProperty.of_isIso (fixedObjI TwoObj.{u}).rlp.llp hdisc)
      ((fixedObjI TwoObj.{u}).rlp.llp.comp_mem _ _ h1 (genA2FixedCof_cof.{u} S))
  have hwX : fixedObjW TwoObj.{u} (genA2TgtProj.{u} S ≫ jS) :=
    (fixedObjW TwoObj.{u}).comp_mem _ _
      (rlp_fixedObjI_le_fixedObjW TwoObj.{u} _ (genA2TgtProj_rlpI.{u} S)) hjS_weq
  obtain ⟨ψ, hψ_weq⟩ := exists_fixedObjW_to_dup uX huX hH_cof (genA2TgtProj.{u} S ≫ jS) hwX
  let adjP := addIsolatedAdj punitToSrc.{u} punitToSrc_injective
  let φM : M₀ ⟶ restrictSrc X :=
    (adjP.homEquiv M₀ (dupCat (restrictSrc X))) (genA2FixedCof.{u} S ≫ ψ)
  have hφM_weq : fixedObjW PUnit.{u + 1} φM := fun ⟨⟩ ⟨⟩ ↦ by
    let f1 : M₀.Hom PUnit.unit PUnit.unit ⟶ H.Hom .src .src :=
      (genA2Map.{u} S).map PUnit.unit PUnit.unit
    let f2 : H.Hom .src .src ⟶ (restrictSrc X).Hom PUnit.unit PUnit.unit := ψ.map .src .src
    have hmap : φM.map PUnit.unit PUnit.unit = f1 ≫ f2 :=
      congrArg (fun η : M₀ ⟶ restrictSrc X ↦ η.map PUnit.unit PUnit.unit)
        (adjP.homEquiv_unit (X := M₀) (Y := dupCat (restrictSrc X)) (f := genA2FixedCof.{u} S ≫ ψ))
    rw [hmap]
    have : WeakEquivalence f1 :=
      (isDwyerKanEquivalence_genA2Map.{u} S).weakEquivalence_map PUnit.unit PUnit.unit
    have : WeakEquivalence f2 := hψ_weq .src .src
    infer_instance
  let _ : (fixedObjJ PUnit.{u + 1}).rlp.llp.IsWeakFactorizationSystem
      (fixedObjJ PUnit.{u + 1}).rlp :=
    isWeakFactorizationSystem_llp_rlp_of_hasSmallObjectArgument.{u}
      (fixedObjJ PUnit.{u + 1})
  let fac := MorphismProperty.factorizationData (fixedObjJ PUnit.{u + 1}).rlp.llp
    (fixedObjJ PUnit.{u + 1}).rlp φM
  let M₁ := fac.Z
  let j₀ : M₀ ⟶ M₁ := fac.i
  let p₀ : M₁ ⟶ restrictSrc X := fac.p
  have hj₀_llpJ : (fixedObjJ PUnit.{u + 1}).rlp.llp j₀ := fac.hi
  have hp₀_rlpJ : (fixedObjJ PUnit.{u + 1}).rlp p₀ := fac.hp
  have hp₀_weq : fixedObjW PUnit.{u + 1} p₀ :=
    (fixedObjW PUnit.{u + 1}).of_precomp j₀ p₀
      (llp_rlp_fixedObjJ_le_fixedObjW PUnit.{u + 1} _ hj₀_llpJ) (fac.fac.symm ▸ hφM_weq)
  have hp₀_rlpI : (fixedObjI PUnit.{u + 1}).rlp p₀ :=
    rlp_fixedObjJ_inf_fixedObjW_le_rlp_fixedObjI PUnit.{u + 1} _ ⟨hp₀_rlpJ, hp₀_weq⟩
  let sqLift : CommSq ((addIsolated punitToSrc.{u} punitToSrc_injective).map j₀ ≫
      addIsolatedPunitToDup M₁) (genA2FixedCof.{u} S) (dupCatMap p₀) ψ := ⟨by
    apply (adjP.homEquiv M₀ (dupCat (restrictSrc X))).injective
    rw [Category.assoc, adjP.homEquiv_naturality_left, adjP.homEquiv_naturality_right,
      addIsolatedPunitToDup_homEquiv]
    have hpc : idToDupCatSrc M₁ ≫ (changeObjRight punitToSrc.{u}).map (dupCatMap p₀) = p₀ :=
      hom_ext fun ⟨⟩ ⟨⟩ ↦ Category.id_comp _
    rw [hpc]
    exact fac.fac⟩
  have : sqLift.HasLift :=
    (genA2FixedCof_cof.{u} S (dupCatMap p₀) (rlp_fixedObjI_dupCatMap hp₀_rlpI)).sq_hasLift sqLift
  let ψ₁ : H ⟶ dupCat M₁ := sqLift.lift
  have hψ₁_weq : fixedObjW TwoObj.{u} ψ₁ :=
    (fixedObjW TwoObj.{u}).of_postcomp ψ₁ (dupCatMap p₀)
      (show fixedObjW TwoObj.{u} (dupCatMap p₀) from fun _ _ ↦ hp₀_weq PUnit.unit PUnit.unit)
      (sqLift.fac_right.symm ▸ hψ_weq)
  let H₁ := pushout (genA2FixedCof.{u} S) ((addIsolated punitToSrc.{u} punitToSrc_injective).map j₀)
  let jH : H ⟶ H₁ := pushout.inl _ _
  let i₁ : (addIsolated punitToSrc.{u} punitToSrc_injective).obj M₁ ⟶ H₁ := pushout.inr _ _
  have hpoH₁ : IsPushout (genA2FixedCof.{u} S)
      ((addIsolated punitToSrc.{u} punitToSrc_injective).map j₀) jH i₁ :=
    IsPushout.of_hasPushout _ _
  let q : H₁ ⟶ dupCat M₁ := pushout.desc ψ₁ (addIsolatedPunitToDup M₁) sqLift.fac_left
  have hjH_weq : fixedObjW TwoObj.{u} jH :=
    llp_rlp_fixedObjJ_le_fixedObjW TwoObj.{u} _
      (MorphismProperty.of_isPushout hpoH₁
        (addIsolated_trivialCofibration punitToSrc.{u} punitToSrc_injective hj₀_llpJ))
  have hq_weq : fixedObjW TwoObj.{u} q :=
    (fixedObjW TwoObj.{u}).of_precomp jH q hjH_weq
      ((pushout.inl_desc ψ₁ (addIsolatedPunitToDup M₁) sqLift.fac_left).symm ▸ hψ₁_weq)
  exact ⟨M₁, j₀, H₁, i₁, jH, q, hj₀_llpJ, hpoH₁,
    pushout.inr_desc ψ₁ (addIsolatedPunitToDup M₁) sqLift.fac_left, hq_weq⟩

/-- Core fixed-object rectification proof: for any `C : FixedObjCat O`, `x₀ : O`, and
`fC : genA2Src S ⟶ C|_{x₀}`, the pushout `C ⟶ C₊ ⟶ D_opt` of `genA2FixedCof S` is a
Dwyer–Kan equivalence. -/
private lemma fixedObj_a2_pushout_dkEquiv {O : Type u} (S : SmallIsoTwoObj)
    (C : FixedObjCat.{u} O) (x₀ : O)
    (fC : genA2Src.{u} S ⟶ (changeObjRight (fun _ : PUnit.{u + 1} ↦ x₀)).obj C)
    {D_opt : FixedObjCat.{u} (Option O)}
    {fBot : (addIsolated (twoObjToOption x₀) (twoObjToOption_injective x₀)).obj (genA2Tgt.{u} S) ⟶
      D_opt}
    {i' : (addIsolated (Option.some : O → Option O) some_inj).obj C ⟶ D_opt}
    (hpo : IsPushout
      ((addIsolated (twoObjToOption x₀) (twoObjToOption_injective x₀)).map (genA2FixedCof.{u} S))
      (addIsolatedTwoPunitToSome x₀ fC) fBot i') :
    (addIsolatedIncl (Option.some : O → Option O) some_inj C ≫
      (toEnrichedCat (Option O)).map i').IsDwyerKanEquivalence := by
  let g := twoObjToOption x₀
  let hg := twoObjToOption_injective x₀
  let p0 : PUnit.{u + 1} → O := fun _ ↦ x₀
  let hp0 : Function.Injective p0 := fun _ _ _ ↦ Subsingleton.elim _ _
  let M₀ := genA2Src.{u} S
  let C_opt := (addIsolated (Option.some : O → Option O) some_inj).obj C
  obtain ⟨M₁, j₀, H₁, i₁, jH, q, hj₀_llpJ, hpoH₁, hi₁_q, hq_weq⟩ :=
    exists_rectify_pushout_data.{u} S
  -- Push out `(addIsolated p0 hp0).map j₀` along `fC_adj : (addIsolated p0 hp0).obj M₀ ⟶ C`
  let fC_adj : (addIsolated p0 hp0).obj M₀ ⟶ C := ((addIsolatedAdj p0 hp0).homEquiv M₀ C).symm fC
  let E' := pushout ((addIsolated p0 hp0).map j₀) fC_adj
  let jC' : C ⟶ E' := pushout.inr _ _
  let f₁_adj : (addIsolated p0 hp0).obj M₁ ⟶ E' := pushout.inl _ _
  have hpoE' : IsPushout ((addIsolated p0 hp0).map j₀) fC_adj f₁_adj jC' :=
    IsPushout.of_hasPushout _ _
  have hjC'_llpJ : (fixedObjJ O).rlp.llp jC' :=
    MorphismProperty.of_isPushout hpoE'.flip (addIsolated_trivialCofibration p0 hp0 hj₀_llpJ)
  have hjC'_weq : fixedObjW O jC' := llp_rlp_fixedObjJ_le_fixedObjW O _ hjC'_llpJ
  let f₁ : M₁ ⟶ (changeObjRight p0).obj E' := (addIsolatedAdj p0 hp0).homEquiv M₁ E' f₁_adj
  -- Factor `f₁_adj` into cofibration `c₁₀` + trivial fibration `w₁₀`
  let _ : (fixedObjI O).rlp.llp.IsWeakFactorizationSystem (fixedObjI O).rlp :=
    isWeakFactorizationSystem_llp_rlp_of_hasSmallObjectArgument.{u} (fixedObjI O)
  let facK := MorphismProperty.factorizationData (fixedObjI O).rlp.llp (fixedObjI O).rlp f₁_adj
  let K₀ := facK.Z
  let c₁₀ : (addIsolated p0 hp0).obj M₁ ⟶ K₀ := facK.i
  let w₁₀ : K₀ ⟶ E' := facK.p
  have hc₁₀_cof : (fixedObjI O).rlp.llp c₁₀ := facK.hi
  have hw₁₀_weq : fixedObjW O w₁₀ := rlp_fixedObjI_le_fixedObjW O _ facK.hp
  let fK : M₁ ⟶ (changeObjRight p0).obj K₀ := (addIsolatedAdj p0 hp0).homEquiv M₁ K₀ c₁₀
  have hfK_w₁₀ : fK ≫ (changeObjRight p0).map w₁₀ = f₁ := by
    dsimp only [fK, f₁]
    rw [← (addIsolatedAdj p0 hp0).homEquiv_naturality_right, facK.fac]
  -- Move to `FixedObjCat (Option O)`
  let E'_opt := (addIsolated (Option.some : O → Option O) some_inj).obj E'
  let K₀_opt := (addIsolated (Option.some : O → Option O) some_inj).obj K₀
  let jC'_opt : C_opt ⟶ E'_opt := (addIsolated (Option.some : O → Option O) some_inj).map jC'
  let w₁₀_opt : K₀_opt ⟶ E'_opt := (addIsolated (Option.some : O → Option O) some_inj).map w₁₀
  have hjC'_opt_llpJ : (fixedObjJ (Option O)).rlp.llp jC'_opt :=
    addIsolated_trivialCofibration Option.some some_inj hjC'_llpJ
  have hw₁₀_opt_weq : fixedObjW (Option O) w₁₀_opt :=
    fixedObjW_addIsolated Option.some some_inj hw₁₀_weq
  let c₁ : (addIsolated g hg).obj
      ((addIsolated punitToSrc.{u} punitToSrc_injective).obj M₁) ⟶ K₀_opt :=
    addIsolatedTwoPunitToSome x₀ fK
  have hc₁_eq : (addIsolatedCompIso x₀).hom.app M₁ ≫
      (addIsolated (Option.some : O → Option O) some_inj).map c₁₀ = c₁ := by
    have h := addIsolatedCompIso_hom_comp x₀ fK
    have hsymm : ((addIsolatedAdj p0 hp0).homEquiv M₁ K₀).symm fK = c₁₀ :=
      ((addIsolatedAdj p0 hp0).homEquiv M₁ K₀).symm_apply_apply c₁₀
    rw [hsymm] at h; exact h
  have hc₁_cof : (fixedObjI (Option O)).rlp.llp c₁ := by
    rw [← hc₁_eq]
    exact (fixedObjI (Option O)).rlp.llp.comp_mem _ _
      (MorphismProperty.of_isIso (fixedObjI (Option O)).rlp.llp
        ((addIsolatedCompIso x₀).hom.app M₁))
      (addIsolated_cofibration Option.some some_inj hc₁₀_cof)
  have hc₁_w₁₀ : c₁ ≫ w₁₀_opt = addIsolatedTwoPunitToSome x₀ f₁ := by
    rw [← hc₁_eq, Category.assoc, ← Functor.map_comp, facK.fac]
    have h := addIsolatedCompIso_hom_comp x₀ f₁
    have hsymm : ((addIsolatedAdj p0 hp0).homEquiv M₁ E').symm f₁ = f₁_adj :=
      ((addIsolatedAdj p0 hp0).homEquiv M₁ E').symm_apply_apply f₁_adj
    rw [hsymm] at h; exact h
  -- Left pushout square in `FixedObjCat (Option O)`
  let _ : (addIsolated (Option.some : O → Option O) some_inj).IsLeftAdjoint :=
    (addIsolatedAdj Option.some some_inj).isLeftAdjoint
  let _ : (addIsolated g hg).IsLeftAdjoint := (addIsolatedAdj g hg).isLeftAdjoint
  have hpoE'_opt : IsPushout
      ((addIsolated g hg).map ((addIsolated punitToSrc.{u} punitToSrc_injective).map j₀))
      (addIsolatedTwoPunitToSome x₀ fC) (addIsolatedTwoPunitToSome x₀ f₁) jC'_opt := by
    have hpo_img := (addIsolated (Option.some : O → Option O) some_inj).map_isPushout
      hpoE'
    have h1 : (addIsolatedCompIso x₀).hom.app M₀ ≫
        (addIsolated Option.some some_inj).map fC_adj =
        addIsolatedTwoPunitToSome x₀ fC := addIsolatedCompIso_hom_comp x₀ fC
    have h2 : (addIsolatedCompIso x₀).hom.app M₁ ≫
        (addIsolated Option.some some_inj).map f₁_adj =
        addIsolatedTwoPunitToSome x₀ f₁ := by
      have h := addIsolatedCompIso_hom_comp x₀ f₁
      have hsymm : ((addIsolatedAdj p0 hp0).homEquiv M₁ E').symm f₁ = f₁_adj :=
        ((addIsolatedAdj p0 hp0).homEquiv M₁ E').symm_apply_apply f₁_adj
      rw [hsymm] at h; exact h
    exact IsPushout.of_iso hpo_img ((addIsolatedCompIso x₀).app M₀).symm
      ((addIsolatedCompIso x₀).app M₁).symm (Iso.refl C_opt) (Iso.refl E'_opt)
      (by
        change (addIsolated p0 hp0 ⋙ addIsolated Option.some some_inj).map j₀ ≫
            (addIsolatedCompIso x₀).inv.app M₁ =
          (addIsolatedCompIso x₀).inv.app M₀ ≫
            (addIsolated punitToSrc.{u} punitToSrc_injective ⋙ addIsolated g hg).map j₀
        exact (addIsolatedCompIso x₀).inv.naturality j₀)
      (by
        change (addIsolated Option.some some_inj).map fC_adj ≫ 𝟙 C_opt =
          (addIsolatedCompIso x₀).inv.app M₀ ≫ addIsolatedTwoPunitToSome x₀ fC
        rw [Category.comp_id, ← h1, Iso.inv_hom_id_app_assoc])
      (by
        change (addIsolated Option.some some_inj).map f₁_adj ≫ 𝟙 E'_opt =
          (addIsolatedCompIso x₀).inv.app M₁ ≫ addIsolatedTwoPunitToSome x₀ f₁
        rw [Category.comp_id, ← h2, Iso.inv_hom_id_app_assoc])
      (by exact (Category.comp_id _).trans (Category.id_comp _).symm)
  -- Pushout of `(addIsolated g hg).map i₁` along `c₁` -> `D_K`, and along `c₁ ≫ w₁₀_opt` -> `D_E`
  let i₁_opt := (addIsolated g hg).map i₁
  have hi₁_cof : (fixedObjI (Option O)).rlp.llp i₁_opt :=
    addIsolated_cofibration g hg
      (MorphismProperty.of_isPushout hpoH₁.flip (genA2FixedCof_cof.{u} S))
  let D_K := pushout i₁_opt c₁
  let cH : (addIsolated g hg).obj H₁ ⟶ D_K := pushout.inl i₁_opt c₁
  let iK : K₀_opt ⟶ D_K := pushout.inr i₁_opt c₁
  have hpoDK : IsPushout i₁_opt c₁ cH iK := IsPushout.of_hasPushout i₁_opt c₁
  have hcH_cof : (fixedObjI (Option O)).rlp.llp cH :=
    MorphismProperty.of_isPushout hpoDK hc₁_cof
  have hiK_cof : (fixedObjI (Option O)).rlp.llp iK :=
    MorphismProperty.of_isPushout hpoDK.flip hi₁_cof
  let D_E := pushout iK w₁₀_opt
  let wD : D_K ⟶ D_E := pushout.inl iK w₁₀_opt
  let iE : E'_opt ⟶ D_E := pushout.inr iK w₁₀_opt
  have hpoDE_right : IsPushout iK w₁₀_opt wD iE := IsPushout.of_hasPushout iK w₁₀_opt
  have hpoDE : IsPushout i₁_opt (addIsolatedTwoPunitToSome x₀ f₁) (cH ≫ wD) iE := by
    rw [← hc₁_w₁₀]
    exact hpoDK.paste_vert hpoDE_right
  -- Left properness: `wD : D_K ⟶ D_E` is in `fixedObjW (Option O)`
  have hwD_weq : fixedObjW (Option O) wD := by
    let _ : ModelCategory (FixedObjCat.{u} (Option O)) := fixedObjModelCategory (Option O)
    have hLP := isLeftProper_fixedObjModelCategory (Option O)
    have h1 : WeakEquivalence w₁₀_opt := by
      rw [weakEquivalence_iff, fixedObjModelCategory_weakEquivalences]; exact hw₁₀_opt_weq
    have h2 : Cofibration iK := by
      rw [cofibration_iff, fixedObjModelCategory_cofibrations]; exact hiK_cof
    have h3 : WeakEquivalence wD := hLP.weakEquivalence_of_isPushout h2 h1 hpoDE_right
    rwa [weakEquivalence_iff, fixedObjModelCategory_weakEquivalences] at h3
  -- Pushout pasting: `D_E` is also the pushout of `i' : C_opt ⟶ D_opt` along `jC'_opt`
  have hpoH₁_opt : IsPushout ((addIsolated g hg).map (genA2FixedCof.{u} S))
      ((addIsolated g hg).map ((addIsolated punitToSrc.{u} punitToSrc_injective).map j₀))
      ((addIsolated g hg).map jH) i₁_opt :=
    (addIsolated g hg).map_isPushout hpoH₁
  have hpoBig : IsPushout ((addIsolated g hg).map (genA2FixedCof.{u} S))
      (addIsolatedTwoPunitToSome x₀ fC ≫ jC'_opt) ((addIsolated g hg).map jH ≫ cH ≫ wD) iE := by
    have h := hpoH₁_opt.paste_vert hpoDE
    rw [hpoE'_opt.w] at h
    exact h
  let jD' : D_opt ⟶ D_E := hpo.desc ((addIsolated g hg).map jH ≫ cH ≫ wD) (jC'_opt ≫ iE)
    (hpoBig.w.trans (Category.assoc _ _ _))
  have hjD'_po : IsPushout i' jC'_opt jD' iE := by
    have hBig' : IsPushout ((addIsolated g hg).map (genA2FixedCof.{u} S))
        (addIsolatedTwoPunitToSome x₀ fC ≫ jC'_opt) (fBot ≫ jD') iE := by
      rw [show fBot ≫ jD' = (addIsolated g hg).map jH ≫ cH ≫ wD from hpo.inl_desc _ _ _]
      exact hpoBig
    exact IsPushout.of_top hBig' (hpo.inr_desc _ _ _) hpo
  have hjD'_weq : fixedObjW (Option O) jD' :=
    llp_rlp_fixedObjJ_le_fixedObjW (Option O) _
      (MorphismProperty.of_isPushout hjD'_po hjC'_opt_llpJ)
  -- Compare `D_K ⟶ dupObj K₀ x₀` using `isPushout_dupObj M₁ K₀ x₀ fK` + Left Properness
  have hpoDupK := isPushout_dupObj M₁ K₀ x₀ fK
  have hq_opt_weq : fixedObjW (Option O) ((addIsolated g hg).map q) :=
    fixedObjW_addIsolated g hg hq_weq
  have hi₁_q_opt : i₁_opt ≫ (addIsolated g hg).map q =
      (addIsolated g hg).map (addIsolatedPunitToDup M₁) := by
    rw [← Functor.map_comp, hi₁_q]
  let qK : D_K ⟶ dupObj K₀ x₀ := hpoDK.desc
    ((addIsolated g hg).map q ≫ addIsolatedDupToDupObj x₀ fK)
    (addIsolatedSomeToDupObj K₀ x₀)
    (by rw [← Category.assoc, hi₁_q_opt, hpoDupK.w])
  have hpoQK : IsPushout ((addIsolated g hg).map q) cH (addIsolatedDupToDupObj x₀ fK) qK := by
    have hBigK : IsPushout (i₁_opt ≫ (addIsolated g hg).map q) c₁
        (addIsolatedDupToDupObj x₀ fK) (iK ≫ qK) := by
      rw [hi₁_q_opt, show iK ≫ qK = addIsolatedSomeToDupObj K₀ x₀ from hpoDK.inr_desc _ _ _]
      exact hpoDupK
    exact IsPushout.of_left hBigK (hpoDK.inl_desc _ _ _).symm hpoDK
  have hqK_weq : fixedObjW (Option O) qK := by
    let _ : ModelCategory (FixedObjCat.{u} (Option O)) := fixedObjModelCategory (Option O)
    have hLP := isLeftProper_fixedObjModelCategory (Option O)
    have h1 : WeakEquivalence ((addIsolated g hg).map q) := by
      rw [weakEquivalence_iff, fixedObjModelCategory_weakEquivalences]; exact hq_opt_weq
    have h2 : Cofibration cH := by
      rw [cofibration_iff, fixedObjModelCategory_cofibrations]; exact hcH_cof
    have h3 : WeakEquivalence qK := hLP.weakEquivalence_of_isPushout h2 h1 hpoQK.flip
    rwa [weakEquivalence_iff, fixedObjModelCategory_weakEquivalences] at h3
  -- Map `qE : D_E ⟶ dupObj E' x₀` using `isPushout_dupObj M₁ E' x₀ f₁`
  have hpoDupE := isPushout_dupObj M₁ E' x₀ f₁
  let qE : D_E ⟶ dupObj E' x₀ := hpoDE.desc
    ((addIsolated g hg).map q ≫ addIsolatedDupToDupObj x₀ f₁)
    (addIsolatedSomeToDupObj E' x₀)
    (by rw [← Category.assoc, hi₁_q_opt, hpoDupE.w])
  have hwD_qE : wD ≫ qE = qK ≫ dupObjMap w₁₀ x₀ := by
    refine hpoDK.hom_ext ?_ ?_
    · rw [← Category.assoc, hpoDE.inl_desc, ← Category.assoc, hpoDK.inl_desc, Category.assoc]
      congr 1
      apply ((addIsolatedAdj g hg).homEquiv (dupCat M₁) (dupObj E' x₀)).injective
      rw [(addIsolatedAdj g hg).homEquiv_naturality_right,
        addIsolatedDupToDupObj_homEquiv, addIsolatedDupToDupObj_homEquiv]
      refine hom_ext fun a b ↦ ?_
      have hf := congrArg (fun φ : M₁ ⟶ (changeObjRight p0).obj E' ↦ φ.map PUnit.unit PUnit.unit)
        hfK_w₁₀
      cases a <;> cases b <;> exact hf.symm
    · rw [← Category.assoc, hpoDE_right.w, Category.assoc, hpoDE.inr_desc, ← Category.assoc,
        hpoDK.inr_desc]
      let adjS := addIsolatedAdj (Option.some : O → Option O) some_inj
      apply (adjS.homEquiv K₀ (dupObj E' x₀)).injective
      rw [adjS.homEquiv_naturality_left, adjS.homEquiv_naturality_right,
        addIsolatedSomeToDupObj_homEquiv, addIsolatedSomeToDupObj_homEquiv]
      exact hom_ext fun a b ↦ (Category.comp_id _).trans (Category.id_comp _).symm
  have hqE_weq : fixedObjW (Option O) qE :=
    (fixedObjW (Option O)).of_precomp wD qE hwD_weq
      (hwD_qE.symm ▸ (fixedObjW (Option O)).comp_mem _ _ hqK_weq (fixedObjW_dupObjMap x₀ hw₁₀_weq))
  -- Conclude via 2-of-3 in `EnrichedCat SSet`
  have hcomp_enr :
      (addIsolatedIncl (Option.some : O → Option O) some_inj C ≫
        (toEnrichedCat (Option O)).map i') ≫
      (toEnrichedCat (Option O)).map (jD' ≫ qE) =
      (toEnrichedCat O).map jC' ≫ dupObjIncl E' x₀ := by
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun a b ↦ ?_
    refine (Category.comp_id _).trans ?_
    have h1 : i' ≫ jD' ≫ qE = jC'_opt ≫ addIsolatedSomeToDupObj E' x₀ := by
      rw [← Category.assoc, hjD'_po.w, Category.assoc, hpoDE.inr_desc]
    let adjS := addIsolatedAdj (Option.some : O → Option O) some_inj
    have h2 : adjS.unit.app C ≫
        (changeObjRight Option.some).map (jC'_opt ≫ addIsolatedSomeToDupObj E' x₀) = jC' := by
      rw [Functor.map_comp, ← Category.assoc, ← Functor.comp_map, ← adjS.unit.naturality jC',
        Category.assoc]
      have hu := (adjS.homEquiv_unit
          (X := E') (Y := dupObj E' x₀) (f := addIsolatedSomeToDupObj E' x₀)).symm.trans
        ((adjS.homEquiv E' (dupObj E' x₀)).apply_symm_apply (idToDupObjSome E' x₀))
      rw [hu]
      exact hom_ext fun x y ↦ Category.comp_id _
    let a' : O := a
    let b' : O := b
    let uC : C.Hom a' b' ⟶ C_opt.Hom (some a') (some b') := (adjS.unit.app C).map a' b'
    have h3 : uC ≫ (jC'_opt ≫ addIsolatedSomeToDupObj E' x₀).map (some a') (some b') =
        jC'.map a' b' :=
      congrArg (fun φ : C ⟶ E' ↦ φ.map a' b') h2
    have h4 : i'.map (some a') (some b') ≫ (jD' ≫ qE).map (some a') (some b') =
        (jC'_opt ≫ addIsolatedSomeToDupObj E' x₀).map (some a') (some b') :=
      congrArg (fun φ : C_opt ⟶ dupObj E' x₀ ↦ φ.map (some a') (some b')) h1
    change (uC ≫ i'.map (some a') (some b')) ≫ (jD' ≫ qE).map (some a') (some b') =
      jC'.map a' b' ≫ 𝟙 (E'.Hom a' b')
    exact (Category.assoc _ _ _).trans ((congrArg (uC ≫ ·) h4).trans
      (h3.trans (Category.comp_id _).symm))
  have h1_dk : dwyerKanEquivalences.{u, u} ((toEnrichedCat (Option O)).map (jD' ≫ qE)) :=
    (mem_dwyerKanEquivalences_iff _).2
      (isDwyerKanEquivalence_toEnrichedCat_map
        ((fixedObjW (Option O)).comp_mem _ _ hjD'_weq hqE_weq))
  have h2_dk : dwyerKanEquivalences.{u, u} ((toEnrichedCat O).map jC' ≫ dupObjIncl E' x₀) :=
    dwyerKanEquivalences.comp_mem _ _
      ((mem_dwyerKanEquivalences_iff _).2 (isDwyerKanEquivalence_toEnrichedCat_map hjC'_weq))
      ((mem_dwyerKanEquivalences_iff _).2 (isDwyerKanEquivalence_dupObjIncl E' x₀))
  exact (mem_dwyerKanEquivalences_iff _).1
    (dwyerKanEquivalences.of_postcomp _ _ h1_dk (hcomp_enr.symm ▸ h2_dk))

/-- Every pushout of a type-A2 generator `genA2Map S : M₀(S) ⟶ H(S)` lies in
`AcyclicPushoutProp`. -/
theorem bergnerA2_pushouts_le : bergnerA2.{u}.pushouts ≤ AcyclicPushoutProp.{u} := by
  intro C D f hf
  rcases hf with ⟨A, B, gen, f_top, f_bot, hgen, hpo⟩
  rcases hgen with ⟨⟨S⟩⟩
  let M₀ := genA2Src.{u} S
  let O : Type u := C.α
  let x₀ : O := f_top.obj PUnit.unit
  let g : TwoObj.{u} → Option O := twoObjToOption x₀
  let hg : Function.Injective g := twoObjToOption_injective x₀
  let C_opt : FixedObjCat.{u} (Option O) :=
    (addIsolated Option.some some_inj).obj (ofEnrichedCat C)
  let fC : M₀ ⟶ (changeObjRight (fun _ : PUnit.{u + 1} ↦ x₀)).obj (ofEnrichedCat C) :=
    { map := fun _ _ ↦ f_top.map PUnit.unit PUnit.unit
      map_id := fun _ ↦ f_top.map_id PUnit.unit
      map_comp := fun _ _ _ ↦ f_top.map_comp PUnit.unit PUnit.unit PUnit.unit }
  let fTopFix : (addIsolated punitToSrc.{u} punitToSrc_injective).obj M₀ ⟶
      (changeObjRight g).obj C_opt :=
    ((addIsolatedAdj punitToSrc.{u} punitToSrc_injective).homEquiv _ _).symm
      (fC ≫ (changeObjRight (fun _ : PUnit.{u + 1} ↦ x₀)).map
        ((addIsolatedAdj Option.some some_inj).unit.app (ofEnrichedCat C)))
  let fTop : (toEnrichedCat TwoObj.{u}).obj
      ((addIsolated punitToSrc.{u} punitToSrc_injective).obj M₀) ⟶
      (toEnrichedCat (Option O)).obj C_opt :=
    { obj := g
      map := fun a b ↦ fTopFix.map a b
      map_id := fun a ↦ fTopFix.map_id a
      map_comp := fun a b c ↦ fTopFix.map_comp a b c }
  have hpo1 := isPushout_addIsolatedIncl_punitToSrc M₀ C f_top
  let i0_opt := (addIsolated g hg).map (genA2FixedCof.{u} S)
  let f0_opt : (addIsolated g hg).obj
      ((addIsolated punitToSrc.{u} punitToSrc_injective).obj M₀) ⟶ C_opt :=
    addIsolatedTwoPunitToSome x₀ fC
  let D_opt := pushout i0_opt f0_opt
  let i' : C_opt ⟶ D_opt := pushout.inr i0_opt f0_opt
  have hpo_opt : IsPushout i0_opt f0_opt (pushout.inl i0_opt f0_opt) i' :=
    IsPushout.of_hasPushout i0_opt f0_opt
  let eIso : changeObjLeft g ≅ addIsolated g hg :=
    (changeObjAdj g).leftAdjointUniq (addIsolatedAdj g hg)
  let f0_chg : (changeObjLeft g).obj
      ((addIsolated punitToSrc.{u} punitToSrc_injective).obj M₀) ⟶ C_opt :=
    ((changeObjAdj g).homEquiv _ C_opt).symm (toChangeObjRightHom fTop)
  have hf0_eq : eIso.hom.app _ ≫ f0_opt = f0_chg := by
    apply ((changeObjAdj g).homEquiv _ C_opt).injective
    refine Eq.trans ?_
      (((changeObjAdj g).homEquiv _ C_opt).apply_symm_apply (toChangeObjRightHom fTop)).symm
    rw [(changeObjAdj g).homEquiv_unit, Functor.map_comp, ← Category.assoc]
    refine (congrArg (· ≫ (changeObjRight g).map f0_opt)
      (Adjunction.unit_leftAdjointUniq_hom_app (changeObjAdj g) (addIsolatedAdj g hg) _)).trans ?_
    exact ((addIsolatedAdj g hg).homEquiv_unit (f := f0_opt)).symm.trans
      (((addIsolatedAdj g hg).homEquiv _ C_opt).apply_symm_apply fTopFix)
  let inlChg := eIso.hom.app (genA2Tgt.{u} S) ≫ pushout.inl i0_opt f0_opt
  have hpo_chg : IsPushout ((changeObjLeft g).map (genA2FixedCof.{u} S)) f0_chg inlChg i' :=
    IsPushout.of_iso hpo_opt (eIso.app _).symm (eIso.app (genA2Tgt.{u} S)).symm
      (Iso.refl C_opt) (Iso.refl D_opt)
      (by
        change (addIsolated g hg).map (genA2FixedCof.{u} S) ≫ eIso.inv.app (genA2Tgt.{u} S) =
          eIso.inv.app _ ≫ (changeObjLeft g).map (genA2FixedCof.{u} S)
        exact eIso.inv.naturality (genA2FixedCof.{u} S))
      (by
        change f0_opt ≫ 𝟙 C_opt = eIso.inv.app _ ≫ f0_chg
        rw [Category.comp_id, ← hf0_eq, Iso.inv_hom_id_app_assoc])
      (by
        change pushout.inl i0_opt f0_opt ≫ 𝟙 D_opt = eIso.inv.app (genA2Tgt.{u} S) ≫ inlChg
        dsimp only [inlChg]
        rw [Category.comp_id, Iso.inv_hom_id_app_assoc])
      (by exact (Category.comp_id _).trans (Category.id_comp _).symm)
  have hpo2 : IsPushout ((toEnrichedCat TwoObj.{u}).map (genA2FixedCof.{u} S)) fTop
      (toEnrichedCatUnit g (genA2Tgt.{u} S) ≫ (toEnrichedCat (Option O)).map inlChg)
      ((toEnrichedCat (Option O)).map i') :=
    isPushout_toEnrichedCat_of_changeObjLeft (genA2FixedCof.{u} S) fTop inlChg i' hpo_chg
  have hpoTotal : IsPushout (genA2Map.{u} S) f_top
      (toEnrichedCatUnit g (genA2Tgt.{u} S) ≫ (toEnrichedCat (Option O)).map inlChg)
      (addIsolatedIncl Option.some some_inj (ofEnrichedCat C) ≫
        (toEnrichedCat (Option O)).map i') :=
    hpo1.paste_horiz hpo2
  have hi'_cof : (fixedObjI (Option O)).rlp.llp i' :=
    MorphismProperty.of_isPushout hpo_opt.flip
      (addIsolated_cofibration g hg (genA2FixedCof_cof.{u} S))
  have hAcyc : AcyclicPushoutProp
      (addIsolatedIncl Option.some some_inj (ofEnrichedCat C) ≫
        (toEnrichedCat (Option O)).map i') := by
    refine ⟨some_inj, fun x y ↦ ?_,
      fixedObj_a2_pushout_dkEquiv S (ofEnrichedCat C) x₀ fC hpo_opt⟩
    let f1 : (ofEnrichedCat C).Hom x y ⟶ C_opt.Hom (some x) (some y) :=
      (addIsolatedIncl Option.some some_inj (ofEnrichedCat C)).map x y
    let f2 : C_opt.Hom (some x) (some y) ⟶ D_opt.Hom (some x) (some y) :=
      i'.map (some x) (some y)
    have : IsIso f1 := isIso_addIsolatedIncl_map Option.some some_inj (ofEnrichedCat C) x y
    have : Mono f2 := mono_map_of_mem_llp_rlp_fixedObjI (Option O) hi'_cof (some x) (some y)
    change Mono (f1 ≫ f2)
    infer_instance
  let e : Arrow.mk (addIsolatedIncl Option.some some_inj (ofEnrichedCat C) ≫
      (toEnrichedCat (Option O)).map i') ≅ Arrow.mk f :=
    Arrow.isoMk (Iso.refl C) (hpoTotal.isoIsPushout _ _ hpo.flip)
      (by
        dsimp only [Arrow.mk_hom, Iso.refl_hom]
        exact (Category.id_comp f).trans (hpoTotal.inr_isoIsPushout_hom _ _ hpo.flip).symm)
  exact (AcyclicPushoutProp.arrow_mk_iso_iff e).1 hAcyc

/-- Every pushout of a Bergner generating acyclic cofibration (`bergnerJ = bergnerA1 ⊔ bergnerA2`)
lies in `AcyclicPushoutProp`. -/
theorem bergnerJ_pushouts_le : bergnerJ.{u}.pushouts ≤ AcyclicPushoutProp.{u} := by
  intro C D f hf
  rcases hf with ⟨A, B, g, f_top, f_bot, hg, hpo⟩
  rcases hg with hA1 | hA2
  · exact bergnerA1_pushouts_le _ ⟨A, B, g, f_top, f_bot, hA1, hpo⟩
  · exact bergnerA2_pushouts_le _ ⟨A, B, g, f_top, f_bot, hA2, hpo⟩

end Pushouts

end

end CategoryTheory.EnrichedCat

