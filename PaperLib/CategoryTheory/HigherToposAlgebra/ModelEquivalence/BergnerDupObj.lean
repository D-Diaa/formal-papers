module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.BergnerGen

/-!
# Acyclic Pushout Property, Explicit `addIsolated`, and Object Duplication `dupObj`

This file provides the fixed-object and enriched-category infrastructure needed to prove that
pushouts of Bergner generating acyclic cofibrations are Dwyer–Kan equivalences:
- `AcyclicPushoutProp`: injective on objects, monomorphism on all hom-spaces, and Dwyer–Kan
  equivalence (multiplicative and respects isomorphisms).
- `fixedObjW_addIsolated` and `isIso_addIsolatedAdj_unit`: explicit model of `addIsolated g hg`
  proving preservation of local Kan–Quillen weak equivalences `fixedObjW`.
- `dupObj` and `isPushout_dupObj`: strict pushout characterization of object duplication in
  `FixedObjCat (Option O)`, together with `isDwyerKanEquivalence_dupObjIncl`.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomotopicalAlgebra CategoryTheory.EnrichedCat.FixedObjCat Opposite
open scoped SSet.modelCategoryQuillen Simplicial

namespace CategoryTheory.EnrichedCat

@[expose] public section

/-! ### 1. `AcyclicPushoutProp` and Closure Properties -/

section AcyclicPushoutProp

/-- Morphisms in `EnrichedCat SSet` that are injective on objects, monomorphisms on every
hom-space, and Dwyer–Kan equivalences. -/
def AcyclicPushoutProp : MorphismProperty (EnrichedCat.{u, u + 1, u} SSet.{u}) :=
  fun _ _ f ↦
    Function.Injective f.obj ∧ (∀ x y, Mono (f.map x y)) ∧ f.IsDwyerKanEquivalence

lemma acyclicPushoutProp_le_dwyerKanEquivalences :
    AcyclicPushoutProp.{u} ≤ dwyerKanEquivalences.{u, u} :=
  fun _ _ _ h ↦ (mem_dwyerKanEquivalences_iff _).2 h.2.2

private lemma enriched_congr_map {C D : EnrichedCat.{u, u + 1, u} SSet.{u}}
    {F G : C ⟶ D} (h : F = G) (x y : C) :
    F.map x y ≫ eqToHom (by rw [h]) = G.map x y := by
  subst h; exact Category.comp_id _

private lemma enriched_eqToHom_map {C D : EnrichedCat.{u, u + 1, u} SSet.{u}} (f : C ⟶ D)
    {a a' b b' : C} (ha : a = a') (hb : b = b') :
    eqToHom (by rw [ha, hb]) ≫ f.map a' b' = f.map a b ≫ eqToHom (by rw [ha, hb]) := by
  subst ha; subst hb; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- An isomorphism in `EnrichedCat SSet` is an isomorphism on every hom-space. -/
lemma isIso_map_of_isIso {C D : EnrichedCat.{u, u + 1, u} SSet.{u}} (f : C ⟶ D) [IsIso f]
    (x y : C) : IsIso (f.map x y) := by
  have hfg : ∀ a : C, (inv f).obj (f.obj a) = a := fun a ↦
    congrArg (fun F : C ⟶ C ↦ F.obj a) (IsIso.hom_inv_id f)
  have hgf : ∀ b : D, f.obj ((inv f).obj b) = b := fun b ↦
    congrArg (fun F : D ⟶ D ↦ F.obj b) (IsIso.inv_hom_id f)
  let g : (f.obj x ⟶[SSet.{u}] f.obj y) ⟶ (x ⟶[SSet.{u}] y) :=
    (inv f).map (f.obj x) (f.obj y) ≫ eqToHom (by rw [hfg x, hfg y])
  refine ⟨⟨g, ?_, ?_⟩⟩
  · exact (Category.assoc _ _ _).symm.trans (enriched_congr_map (IsIso.hom_inv_id f) x y)
  · have h1 : g ≫ f.map x y =
        ((inv f).map (f.obj x) (f.obj y) ≫
          f.map ((inv f).obj (f.obj x)) ((inv f).obj (f.obj y))) ≫
          eqToHom (by rw [hfg x, hfg y]) :=
      (Category.assoc _ _ _).trans
        ((congrArg ((inv f).map (f.obj x) (f.obj y) ≫ ·)
          (enriched_eqToHom_map f (hfg x) (hfg y))).trans (Category.assoc _ _ _).symm)
    exact h1.trans (enriched_congr_map (IsIso.inv_hom_id f) (f.obj x) (f.obj y))

lemma bijective_obj_of_isIso {C D : EnrichedCat.{u, u + 1, u} SSet.{u}} (f : C ⟶ D) [IsIso f] :
    Function.Bijective f.obj :=
  ⟨fun a b h ↦ by
    have ha : (inv f).obj (f.obj a) = a := congrArg (fun F : C ⟶ C ↦ F.obj a) (IsIso.hom_inv_id f)
    have hb : (inv f).obj (f.obj b) = b := congrArg (fun F : C ⟶ C ↦ F.obj b) (IsIso.hom_inv_id f)
    rw [← ha, ← hb, h],
   fun b ↦ ⟨(inv f).obj b, congrArg (fun F : D ⟶ D ↦ F.obj b) (IsIso.inv_hom_id f)⟩⟩

instance instIsMultiplicativeAcyclicPushoutProp :
    AcyclicPushoutProp.{u}.IsMultiplicative where
  id_mem C := ⟨fun _ _ h ↦ h, fun _ _ ↦ inferInstanceAs (Mono (𝟙 _)), inferInstance⟩
  comp_mem f g hf hg :=
    ⟨hg.1.comp hf.1,
     fun x y ↦ by
       have : Mono (f.map x y) := hf.2.1 x y
       have : Mono (g.map (f.obj x) (f.obj y)) := hg.2.1 (f.obj x) (f.obj y)
       change Mono (f.map x y ≫ g.map (f.obj x) (f.obj y))
       infer_instance,
     (mem_dwyerKanEquivalences_iff (f ≫ g)).1
       (dwyerKanEquivalences.comp_mem f g
         ((mem_dwyerKanEquivalences_iff f).2 hf.2.2)
         ((mem_dwyerKanEquivalences_iff g).2 hg.2.2))⟩

instance instRespectsIsoAcyclicPushoutProp :
    AcyclicPushoutProp.{u}.RespectsIso :=
  MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun {f g} e hf ↦ by
    have hcomp : g.hom = e.inv.left ≫ f.hom ≫ e.hom.right := by
      have hw := e.hom.w
      have h1 := congrArg (e.inv.left ≫ ·) hw
      have hinv : e.inv.left ≫ e.hom.left = 𝟙 g.left := congrArg CommaMorphism.left e.inv_hom_id
      simpa only [← Category.assoc, hinv, Category.id_comp] using h1
    have h1 : AcyclicPushoutProp e.inv.left :=
      ⟨(bijective_obj_of_isIso e.inv.left).1,
       fun x y ↦ let _ := isIso_map_of_isIso e.inv.left x y; inferInstance,
       inferInstance⟩
    have h2 : AcyclicPushoutProp e.hom.right :=
      ⟨(bijective_obj_of_isIso e.hom.right).1,
       fun x y ↦ let _ := isIso_map_of_isIso e.hom.right x y; inferInstance,
       inferInstance⟩
    rw [hcomp]
    exact AcyclicPushoutProp.comp_mem _ _ h1 (AcyclicPushoutProp.comp_mem _ _ hf h2)

/-- A fixed-object weak equivalence maps under `toEnrichedCat O` to a Dwyer–Kan equivalence. -/
lemma isDwyerKanEquivalence_toEnrichedCat_map {O : Type u} {A B : FixedObjCat.{u} O}
    {f : A ⟶ B} (hf : fixedObjW O f) : ((toEnrichedCat O).map f).IsDwyerKanEquivalence :=
  { weakEquivalence_map := fun x y ↦ hf x y
    essSurj := ⟨fun ⟨b⟩ ↦ ⟨TauCeti.SimplicialHomotopyCategory.of b, ⟨Iso.refl _⟩⟩⟩ }

end AcyclicPushoutProp

/-! ### 2. Explicit Model for `addIsolated` and Preservation of `fixedObjW` -/

section ExplicitAddIsolated

variable {O₁ O₂ : Type u} (g : O₁ → O₂)

/-- Concrete empty simplicial set `(op ⦋n⦌ ↦ PEmpty.{u + 1})`. -/
private noncomputable def emptyAddSSet : SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1}

private noncomputable def fromEmptySSet (Y : SSet.{u}) : emptyAddSSet.{u} ⟶ Y where
  app _ := ↾fun e ↦ PEmpty.elim e
  naturality _ _ _ := SimplicialLeftMod.type_ext fun e ↦ PEmpty.elim e

private noncomputable def fromEmptyTensorLeft (Y Z : SSet.{u}) : emptyAddSSet.{u} ⊗ Y ⟶ Z where
  app _ := ↾fun p ↦ PEmpty.elim p.1
  naturality _ _ _ := SimplicialLeftMod.type_ext fun p ↦ PEmpty.elim p.1

private noncomputable def fromEmptyTensorRight (Y Z : SSet.{u}) : Y ⊗ emptyAddSSet.{u} ⟶ Z where
  app _ := ↾fun p ↦ PEmpty.elim p.2
  naturality _ _ _ := SimplicialLeftMod.type_ext fun p ↦ PEmpty.elim p.2

private lemma eq_of_isEmpty_sset {X Y : SSet.{u}} (hX : ∀ n, IsEmpty (X.obj n))
    (f₁ f₂ : X ⟶ Y) : f₁ = f₂ :=
  SimplicialLeftMod.sset_ext fun n x ↦ (hX n).elim x

private lemma eq_of_emptyAdd_hom {Y : SSet.{u}} (f₁ f₂ : emptyAddSSet.{u} ⟶ Y) : f₁ = f₂ :=
  eq_of_isEmpty_sset (fun _ ↦ ⟨fun e ↦ PEmpty.elim e⟩) f₁ f₂

private lemma eq_of_emptyAdd_left {Y Z : SSet.{u}} (f₁ f₂ : emptyAddSSet.{u} ⊗ Y ⟶ Z) :
    f₁ = f₂ :=
  eq_of_isEmpty_sset (fun _ ↦ ⟨by rintro ⟨e, _⟩; exact PEmpty.elim e⟩) f₁ f₂

private lemma eq_of_emptyAdd_right {Y Z : SSet.{u}} (f₁ f₂ : Y ⊗ emptyAddSSet.{u} ⟶ Z) :
    f₁ = f₂ :=
  eq_of_isEmpty_sset (fun _ ↦ ⟨by rintro ⟨_, e⟩; exact PEmpty.elim e⟩) f₁ f₂

private lemma eq_of_emptyAdd_rleft3 {X Y Z : SSet.{u}}
    (f₁ f₂ : emptyAddSSet.{u} ⊗ (X ⊗ Y) ⟶ Z) : f₁ = f₂ :=
  eq_of_isEmpty_sset (fun _ ↦ ⟨by rintro ⟨e, _⟩; exact PEmpty.elim e⟩) f₁ f₂

private lemma eq_of_emptyAdd_rmid3 {X Y Z : SSet.{u}}
    (f₁ f₂ : X ⊗ (emptyAddSSet.{u} ⊗ Y) ⟶ Z) : f₁ = f₂ :=
  eq_of_isEmpty_sset (fun _ ↦ ⟨by rintro ⟨_, e, _⟩; exact PEmpty.elim e⟩) f₁ f₂

private lemma eq_of_emptyAdd_rright3 {X Y Z : SSet.{u}}
    (f₁ f₂ : X ⊗ (Y ⊗ emptyAddSSet.{u}) ⟶ Z) : f₁ = f₂ :=
  eq_of_isEmpty_sset (fun _ ↦ ⟨by rintro ⟨_, _, e⟩; exact PEmpty.elim e⟩) f₁ f₂

/-- Partial inverse of an injective map `g : O₁ → O₂` into `Option O₁`. -/
private noncomputable def invOpt (u : O₂) : Option O₁ := by
  classical
  exact if h : ∃ a, g a = u then some h.choose else none

private lemma invOpt_apply (hg : Function.Injective g) (a : O₁) :
    invOpt g (g a) = some a := by
  classical
  unfold invOpt
  split_ifs with h
  · exact congrArg some (hg h.choose_spec)
  · exact absurd ⟨a, rfl⟩ h

private lemma eq_of_invOpt_eq_some {u : O₂} {a : O₁} (h : invOpt g u = some a) : g a = u := by
  classical
  unfold invOpt at h
  split_ifs at h with hex
  exact (Option.some.inj h) ▸ hex.choose_spec

/-- Classical Boolean equality indicator on `O₂`. -/
private noncomputable def eqBool (u v : O₂) : Bool := by
  classical
  exact decide (u = v)

private lemma eqBool_self (u : O₂) : eqBool u u = true := by
  classical
  exact decide_eq_true rfl

private lemma eq_of_eqBool_true {u v : O₂} (h : eqBool u v = true) : u = v := by
  classical
  exact of_decide_eq_true h

private lemma eqBool_trans {u v w : O₂} (h1 : eqBool u v = true) (h2 : eqBool v w = true) :
    eqBool u w = true := by
  classical
  exact decide_eq_true ((eq_of_eqBool_true h1).trans (eq_of_eqBool_true h2))

/-- `𝟙_ SSet` when `true`, `emptyAddSSet` when `false`. -/
private noncomputable def unitOrEmpty (b : Bool) : SSet.{u} :=
  match b with
  | true => 𝟙_ SSet.{u}
  | false => emptyAddSSet.{u}

/-- Auxiliary hom-space indexed directly by `Option O₁` witnesses and a Boolean flag. -/
private noncomputable def explicitAddIsoHomAux (C : FixedObjCat.{u} O₁)
    (ou ov : Option O₁) (b : Bool) : SSet.{u} :=
  match ou, ov with
  | some a, some b' => C.Hom a b'
  | none, none => unitOrEmpty b
  | _, _ => emptyAddSSet.{u}

/-- Explicit hom-space of `explicitAddIso g C`. -/
private noncomputable abbrev explicitAddIsoHom (C : FixedObjCat.{u} O₁) (u v : O₂) : SSet.{u} :=
  explicitAddIsoHomAux C (invOpt g u) (invOpt g v) (eqBool u v)

private noncomputable def explicitAddIsoIdAux (C : FixedObjCat.{u} O₁)
    (ou : Option O₁) (b : Bool) (hb : b = true) :
    𝟙_ SSet.{u} ⟶ explicitAddIsoHomAux C ou ou b :=
  match ou, b, hb with
  | some a, _, _ => C.idHom a
  | none, true, _ => 𝟙 (𝟙_ SSet.{u})

private noncomputable def explicitAddIsoCompAux (C : FixedObjCat.{u} O₁)
    (ou ov ow : Option O₁) (buv bvw buw : Bool)
    (htr : buv = true → bvw = true → buw = true) :
    explicitAddIsoHomAux C ou ov buv ⊗ explicitAddIsoHomAux C ov ow bvw ⟶
      explicitAddIsoHomAux C ou ow buw :=
  match ou, ov, ow, buv, bvw, buw, htr with
  | some a, some b, some c, _, _, _, _ => C.compHom a b c
  | some _, some _, none, _, _, _, _ => fromEmptyTensorRight _ _
  | some _, none, _, _, _, _, _ => fromEmptyTensorLeft _ _
  | none, some _, _, _, _, _, _ => fromEmptyTensorLeft _ _
  | none, none, some _, _, _, _, _ => fromEmptyTensorRight _ _
  | none, none, none, true, true, true, _ => (λ_ (𝟙_ SSet.{u})).hom
  | none, none, none, true, true, false, h => absurd (h rfl rfl) Bool.noConfusion
  | none, none, none, true, false, _, _ => fromEmptyTensorRight _ _
  | none, none, none, false, _, _, _ => fromEmptyTensorLeft _ _

private lemma explicitAddIsoIdCompAux (C : FixedObjCat.{u} O₁)
    (ou ov : Option O₁) (buu buv : Bool) (huu : buu = true)
    (htr : buu = true → buv = true → buv = true) :
    (λ_ (explicitAddIsoHomAux C ou ov buv)).inv ≫
      (explicitAddIsoIdAux C ou buu huu ▷ explicitAddIsoHomAux C ou ov buv) ≫
      explicitAddIsoCompAux C ou ou ov buu buv buv htr =
    𝟙 (explicitAddIsoHomAux C ou ov buv) := by
  subst huu
  cases ou with
  | some a =>
    cases ov with
    | some b => exact C.str.id_comp a b
    | none => exact eq_of_emptyAdd_hom _ _
  | none =>
    cases ov with
    | some b => exact eq_of_emptyAdd_hom _ _
    | none =>
      cases buv with
      | false => exact eq_of_emptyAdd_hom _ _
      | true =>
        change (λ_ (𝟙_ SSet.{u})).inv ≫ (𝟙 (𝟙_ SSet.{u}) ▷ 𝟙_ SSet.{u}) ≫
          (λ_ (𝟙_ SSet.{u})).hom = 𝟙 (𝟙_ SSet.{u})
        rw [id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

private lemma explicitAddIsoCompIdAux (C : FixedObjCat.{u} O₁)
    (ou ov : Option O₁) (buv bvv : Bool) (hvv : bvv = true)
    (htr : buv = true → bvv = true → buv = true) :
    (ρ_ (explicitAddIsoHomAux C ou ov buv)).inv ≫
      (explicitAddIsoHomAux C ou ov buv ◁ explicitAddIsoIdAux C ov bvv hvv) ≫
      explicitAddIsoCompAux C ou ov ov buv bvv buv htr =
    𝟙 (explicitAddIsoHomAux C ou ov buv) := by
  subst hvv
  cases ou with
  | some a =>
    cases ov with
    | some b => exact C.str.comp_id a b
    | none => exact eq_of_emptyAdd_hom _ _
  | none =>
    cases ov with
    | some b => exact eq_of_emptyAdd_hom _ _
    | none =>
      cases buv with
      | false => exact eq_of_emptyAdd_hom _ _
      | true =>
        exact SimplicialLeftMod.sset_ext fun _ _ ↦ Subsingleton.elim (α := PUnit.{u + 1}) _ _

private lemma explicitAddIsoAssocAux (C : FixedObjCat.{u} O₁)
    (ou ov ow oz : Option O₁) (buv bvw bwz buw bvz buz : Bool)
    (h1 : buv = true → bvw = true → buw = true)
    (h2 : buw = true → bwz = true → buz = true)
    (h3 : bvw = true → bwz = true → bvz = true)
    (h4 : buv = true → bvz = true → buz = true) :
    (α_ (explicitAddIsoHomAux C ou ov buv) (explicitAddIsoHomAux C ov ow bvw)
        (explicitAddIsoHomAux C ow oz bwz)).inv ≫
      (explicitAddIsoCompAux C ou ov ow buv bvw buw h1 ▷ explicitAddIsoHomAux C ow oz bwz) ≫
      explicitAddIsoCompAux C ou ow oz buw bwz buz h2 =
    (explicitAddIsoHomAux C ou ov buv ◁ explicitAddIsoCompAux C ov ow oz bvw bwz bvz h3) ≫
      explicitAddIsoCompAux C ou ov oz buv bvz buz h4 := by
  cases ou with
  | some a =>
    cases ov with
    | some b =>
      cases ow with
      | some c =>
        cases oz with
        | some d => exact C.str.assoc a b c d
        | none => exact eq_of_emptyAdd_rright3 _ _
      | none => exact eq_of_emptyAdd_rmid3 _ _
    | none => exact eq_of_emptyAdd_rleft3 _ _
  | none =>
    cases ov with
    | some b => exact eq_of_emptyAdd_rleft3 _ _
    | none =>
      cases ow with
      | some c => exact eq_of_emptyAdd_rmid3 _ _
      | none =>
        cases oz with
        | some d => exact eq_of_emptyAdd_rright3 _ _
        | none =>
          cases buv with
          | false => exact eq_of_emptyAdd_rleft3 _ _
          | true =>
            cases bvw with
            | false => exact eq_of_emptyAdd_rmid3 _ _
            | true =>
              cases bwz with
              | false => exact eq_of_emptyAdd_rright3 _ _
              | true =>
                have hbuw := h1 rfl rfl
                have hbvz := h3 rfl rfl
                have hbuz := h2 hbuw rfl
                subst hbuw; subst hbvz; subst hbuz
                exact SimplicialLeftMod.sset_ext fun _ _ ↦
                  Subsingleton.elim (α := PUnit.{u + 1}) _ _

/-- Explicit isolated-object extension object `FixedObjCat O₂`. -/
private noncomputable def explicitAddIsoObj (C : FixedObjCat.{u} O₁) : FixedObjCat.{u} O₂ :=
  ⟨{ Hom := fun u v ↦ explicitAddIsoHom g C u v
     id := fun u ↦ explicitAddIsoIdAux C (invOpt g u) (eqBool u u) (eqBool_self u)
     comp := fun u v w ↦ explicitAddIsoCompAux C (invOpt g u) (invOpt g v) (invOpt g w)
       (eqBool u v) (eqBool v w) (eqBool u w) eqBool_trans
     id_comp := fun u v ↦ explicitAddIsoIdCompAux C (invOpt g u) (invOpt g v)
       (eqBool u u) (eqBool u v) (eqBool_self u) eqBool_trans
     comp_id := fun u v ↦ explicitAddIsoCompIdAux C (invOpt g u) (invOpt g v)
       (eqBool u v) (eqBool v v) (eqBool_self v) eqBool_trans
     assoc := fun u v w z ↦
       explicitAddIsoAssocAux C (invOpt g u) (invOpt g v) (invOpt g w) (invOpt g z)
         (eqBool u v) (eqBool v w) (eqBool w z) (eqBool u w) (eqBool v z) (eqBool u z)
         eqBool_trans eqBool_trans eqBool_trans eqBool_trans }⟩

private noncomputable def explicitAddIsoMapAux {C D : FixedObjCat.{u} O₁} (F : C ⟶ D)
    (ou ov : Option O₁) (b : Bool) :
    explicitAddIsoHomAux C ou ov b ⟶ explicitAddIsoHomAux D ou ov b :=
  match ou, ov with
  | some a, some b' => F.map a b'
  | some _, none => 𝟙 _
  | none, some _ => 𝟙 _
  | none, none => 𝟙 _

private lemma explicitAddIsoMapIdAux {C D : FixedObjCat.{u} O₁} (F : C ⟶ D)
    (ou : Option O₁) (b : Bool) (hb : b = true) :
    explicitAddIsoIdAux C ou b hb ≫ explicitAddIsoMapAux F ou ou b =
      explicitAddIsoIdAux D ou b hb := by
  subst hb
  cases ou with
  | some a => exact F.map_id a
  | none => exact Category.comp_id _

private lemma explicitAddIsoMapCompAux {C D : FixedObjCat.{u} O₁} (F : C ⟶ D)
    (ou ov ow : Option O₁) (buv bvw buw : Bool)
    (htr : buv = true → bvw = true → buw = true) :
    explicitAddIsoCompAux C ou ov ow buv bvw buw htr ≫ explicitAddIsoMapAux F ou ow buw =
      (explicitAddIsoMapAux F ou ov buv ⊗ₘ explicitAddIsoMapAux F ov ow bvw) ≫
        explicitAddIsoCompAux D ou ov ow buv bvw buw htr := by
  cases ou with
  | some a =>
    cases ov with
    | some b =>
      cases ow with
      | some c => exact F.map_comp a b c
      | none => exact eq_of_emptyAdd_right _ _
    | none => exact eq_of_emptyAdd_left _ _
  | none =>
    cases ov with
    | some b => exact eq_of_emptyAdd_left _ _
    | none =>
      cases ow with
      | some c => exact eq_of_emptyAdd_right _ _
      | none =>
        change explicitAddIsoCompAux C none none none buv bvw buw htr ≫ 𝟙 _ =
          (𝟙 _ ⊗ₘ 𝟙 _) ≫ explicitAddIsoCompAux D none none none buv bvw buw htr
        rw [id_tensorHom_id, Category.id_comp, Category.comp_id]
        cases buv <;> cases bvw <;> cases buw <;> rfl

private noncomputable def explicitAddIsoMap {C D : FixedObjCat.{u} O₁} (F : C ⟶ D) :
    explicitAddIsoObj g C ⟶ explicitAddIsoObj g D where
  map u v := explicitAddIsoMapAux F (invOpt g u) (invOpt g v) (eqBool u v)
  map_id u := explicitAddIsoMapIdAux F (invOpt g u) (eqBool u u) (eqBool_self u)
  map_comp u v w := explicitAddIsoMapCompAux F (invOpt g u) (invOpt g v) (invOpt g w)
    (eqBool u v) (eqBool v w) (eqBool u w) eqBool_trans

private noncomputable def explicitAddIso : FixedObjCat.{u} O₁ ⥤ FixedObjCat.{u} O₂ where
  obj := explicitAddIsoObj g
  map := explicitAddIsoMap g
  map_id C := hom_ext fun u v ↦ by
    change explicitAddIsoMapAux (𝟙 C) (invOpt g u) (invOpt g v) (eqBool u v) = 𝟙 _
    cases invOpt g u <;> cases invOpt g v <;> rfl
  map_comp F₁ F₂ := hom_ext fun u v ↦ by
    change explicitAddIsoMapAux (F₁ ≫ F₂) (invOpt g u) (invOpt g v) (eqBool u v) =
      explicitAddIsoMapAux F₁ (invOpt g u) (invOpt g v) (eqBool u v) ≫
        explicitAddIsoMapAux F₂ (invOpt g u) (invOpt g v) (eqBool u v)
    cases invOpt g u <;> cases invOpt g v
    · exact (Category.comp_id _).symm
    · exact (Category.comp_id _).symm
    · exact (Category.comp_id _).symm
    · rfl

private noncomputable def explicitAddIsoInvMapAux {C : FixedObjCat.{u} O₁} {D : FixedObjCat.{u} O₂}
    (ψ : C ⟶ (changeObjRight g).obj D) (u v : O₂) (ou ov : Option O₁) (b : Bool)
    (hu : ∀ a, ou = some a → g a = u) (hv : ∀ b', ov = some b' → g b' = v)
    (hb : b = true → u = v) :
    explicitAddIsoHomAux C ou ov b ⟶ D.Hom u v :=
  match ou, ov, b, hu, hv, hb with
  | some a, some b', _, hu, hv, _ =>
    ψ.map a b' ≫ eqToHom (show D.Hom (g a) (g b') = D.Hom u v by rw [hu a rfl, hv b' rfl])
  | some _, none, _, _, _, _ => fromEmptySSet _
  | none, some _, _, _, _, _ => fromEmptySSet _
  | none, none, true, _, _, hb => D.idHom u ≫ eqToHom (by rw [hb rfl])
  | none, none, false, _, _, _ => fromEmptySSet _

private lemma explicitAddIsoHom_eq_aux (C : FixedObjCat.{u} O₁) (a b : O₁)
    (ou ov : Option O₁) (bf : Bool) (hu : ou = some a) (hv : ov = some b) :
    C.Hom a b = explicitAddIsoHomAux C ou ov bf := by
  subst hu; subst hv; rfl

private lemma explicitAddIsoHom_apply_eq (hg : Function.Injective g) (C : FixedObjCat.{u} O₁)
    (a b : O₁) : C.Hom a b = (explicitAddIsoObj g C).Hom (g a) (g b) :=
  explicitAddIsoHom_eq_aux C a b _ _ _ (invOpt_apply g hg a) (invOpt_apply g hg b)

private lemma explicitAddIsoId_eq_aux (C : FixedObjCat.{u} O₁) (a : O₁)
    (ou : Option O₁) (bf : Bool) (hu : ou = some a) (hb : bf = true) :
    C.idHom a ≫ eqToHom (explicitAddIsoHom_eq_aux C a a ou ou bf hu hu) =
      explicitAddIsoIdAux C ou bf hb := by
  subst hu; subst hb; exact Category.comp_id _

private lemma explicitAddIsoComp_eq_aux (C : FixedObjCat.{u} O₁) (a b c : O₁)
    (ou ov ow : Option O₁) (buv bvw buw : Bool)
    (hu : ou = some a) (hv : ov = some b) (hw : ow = some c)
    (htr : buv = true → bvw = true → buw = true) :
    C.compHom a b c ≫ eqToHom (explicitAddIsoHom_eq_aux C a c ou ow buw hu hw) =
      (eqToHom (explicitAddIsoHom_eq_aux C a b ou ov buv hu hv) ⊗ₘ
        eqToHom (explicitAddIsoHom_eq_aux C b c ov ow bvw hv hw)) ≫
      explicitAddIsoCompAux C ou ov ow buv bvw buw htr := by
  subst hu; subst hv; subst hw
  change C.compHom a b c ≫ eqToHom rfl = (eqToHom rfl ⊗ₘ eqToHom rfl) ≫ C.compHom a b c
  simp only [eqToHom_refl, id_tensorHom_id, Category.id_comp, Category.comp_id]

private lemma explicitAddIsoInvMap_id_aux {C : FixedObjCat.{u} O₁} {D : FixedObjCat.{u} O₂}
    (ψ : C ⟶ (changeObjRight g).obj D) (u : O₂) (ou : Option O₁) (bf : Bool)
    (hu : ∀ a, ou = some a → g a = u) (hb : bf = true) (hbu : bf = true → u = u) :
    explicitAddIsoIdAux C ou bf hb ≫
      explicitAddIsoInvMapAux g ψ u u ou ou bf hu hu hbu = D.idHom u := by
  subst hb
  cases ou with
  | some a =>
    have ha := hu a rfl; subst ha
    change C.idHom a ≫ (ψ.map a a ≫ eqToHom rfl) = D.idHom (g a)
    rw [eqToHom_refl, Category.comp_id]; exact ψ.map_id a
  | none =>
    change 𝟙 (𝟙_ SSet.{u}) ≫ D.idHom u ≫ eqToHom rfl = D.idHom u
    rw [eqToHom_refl, Category.comp_id, Category.id_comp]

private lemma explicitAddIsoInvMap_comp_aux {C : FixedObjCat.{u} O₁} {D : FixedObjCat.{u} O₂}
    (ψ : C ⟶ (changeObjRight g).obj D) (u v w : O₂)
    (ou ov ow : Option O₁) (buv bvw buw : Bool)
    (hu : ∀ a, ou = some a → g a = u) (hv : ∀ b, ov = some b → g b = v)
    (hw : ∀ c, ow = some c → g c = w)
    (hbuv : buv = true → u = v) (hbvw : bvw = true → v = w) (hbuw : buw = true → u = w)
    (htr : buv = true → bvw = true → buw = true) :
    explicitAddIsoCompAux C ou ov ow buv bvw buw htr ≫
      explicitAddIsoInvMapAux g ψ u w ou ow buw hu hw hbuw =
      (explicitAddIsoInvMapAux g ψ u v ou ov buv hu hv hbuv ⊗ₘ
        explicitAddIsoInvMapAux g ψ v w ov ow bvw hv hw hbvw) ≫ D.compHom u v w := by
  cases ou with
  | some a =>
    cases ov with
    | some b =>
      cases ow with
      | some c =>
        have ha := hu a rfl; have hb := hv b rfl; have hc := hw c rfl
        subst ha; subst hb; subst hc
        change C.compHom a b c ≫ (ψ.map a c ≫ eqToHom rfl) =
          ((ψ.map a b ≫ eqToHom rfl) ⊗ₘ (ψ.map b c ≫ eqToHom rfl)) ≫ D.compHom (g a) (g b) (g c)
        simp only [eqToHom_refl, Category.comp_id]
        exact ψ.map_comp a b c
      | none => exact eq_of_emptyAdd_right _ _
    | none => exact eq_of_emptyAdd_left _ _
  | none =>
    cases ov with
    | some b => exact eq_of_emptyAdd_left _ _
    | none =>
      cases ow with
      | some c => exact eq_of_emptyAdd_right _ _
      | none =>
        cases buv with
        | false => exact eq_of_emptyAdd_left _ _
        | true =>
          have huv := hbuv rfl; subst huv
          cases bvw with
          | false => exact eq_of_emptyAdd_right _ _
          | true =>
            have hvw := hbvw rfl; subst hvw
            have hbuw' := htr rfl rfl; subst hbuw'
            change (λ_ (𝟙_ SSet.{u})).hom ≫ D.idHom u ≫ eqToHom rfl =
              ((D.idHom u ≫ eqToHom rfl) ⊗ₘ (D.idHom u ≫ eqToHom rfl)) ≫ D.compHom u u u
            simp only [eqToHom_refl, Category.comp_id]
            rw [tensorHom_def', Category.assoc, idHom_whiskerRight_comp D u u,
              ← MonoidalCategory.leftUnitor_naturality]

private lemma explicitAddIsoId_congr (C : FixedObjCat.{u} O₁)
    (ou₁ ou₂ : Option O₁) (b₁ b₂ : Bool) (ho : ou₁ = ou₂) (hb : b₁ = b₂)
    (h1 : b₁ = true) (h2 : b₂ = true) :
    explicitAddIsoIdAux C ou₁ b₁ h1 ≫ eqToHom (by rw [ho, hb]) =
      explicitAddIsoIdAux C ou₂ b₂ h2 := by
  subst ho; subst hb; exact Category.comp_id _

private lemma explicitAddIsoMapComp_hom (hg : Function.Injective g)
    {C : FixedObjCat.{u} O₁} {D : FixedObjCat.{u} O₂}
    (φ : explicitAddIsoObj g C ⟶ D) (a b c : O₁) :
    C.compHom a b c ≫ eqToHom (explicitAddIsoHom_apply_eq g hg C a c) ≫ φ.map (g a) (g c) =
      ((eqToHom (explicitAddIsoHom_apply_eq g hg C a b) ≫ φ.map (g a) (g b)) ⊗ₘ
        (eqToHom (explicitAddIsoHom_apply_eq g hg C b c) ≫ φ.map (g b) (g c))) ≫
      D.compHom (g a) (g b) (g c) := by
  have h1 := explicitAddIsoComp_eq_aux C a b c
    (invOpt g (g a)) (invOpt g (g b)) (invOpt g (g c))
    (eqBool (g a) (g b)) (eqBool (g b) (g c)) (eqBool (g a) (g c))
    (invOpt_apply g hg a) (invOpt_apply g hg b) (invOpt_apply g hg c) eqBool_trans
  calc C.compHom a b c ≫ eqToHom (explicitAddIsoHom_apply_eq g hg C a c) ≫ φ.map (g a) (g c)
      = (C.compHom a b c ≫ eqToHom (explicitAddIsoHom_apply_eq g hg C a c)) ≫
          φ.map (g a) (g c) := (Category.assoc _ _ _).symm
    _ = ((eqToHom (explicitAddIsoHom_apply_eq g hg C a b) ⊗ₘ
          eqToHom (explicitAddIsoHom_apply_eq g hg C b c)) ≫
          (explicitAddIsoObj g C).compHom (g a) (g b) (g c)) ≫
          φ.map (g a) (g c) := congrArg (· ≫ φ.map (g a) (g c)) h1
    _ = (eqToHom (explicitAddIsoHom_apply_eq g hg C a b) ⊗ₘ
          eqToHom (explicitAddIsoHom_apply_eq g hg C b c)) ≫
          (φ.map (g a) (g b) ⊗ₘ φ.map (g b) (g c)) ≫ D.compHom (g a) (g b) (g c) := by
        rw [Category.assoc, φ.map_comp (g a) (g b) (g c)]
    _ = _ := by rw [← Category.assoc, ← tensorHom_comp_tensorHom]

private lemma explicitAddIsoInvMap_left_inv_aux (hg : Function.Injective g)
    {C : FixedObjCat.{u} O₁} {D : FixedObjCat.{u} O₂}
    (φ : explicitAddIsoObj g C ⟶ D) (u v : O₂) (ou ov : Option O₁) (bf : Bool)
    (hu : ou = invOpt g u) (hv : ov = invOpt g v) (hbf : bf = eqBool u v) :
    explicitAddIsoInvMapAux g
      { map := fun a b ↦ eqToHom (explicitAddIsoHom_apply_eq g hg C a b) ≫ φ.map (g a) (g b)
        map_id := fun a ↦ by
          have h1 := explicitAddIsoId_eq_aux C a (invOpt g (g a)) (eqBool (g a) (g a))
            (invOpt_apply g hg a) (eqBool_self (g a))
          exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.map (g a) (g a)) h1).trans
            (φ.map_id (g a)))
        map_comp := fun a b c ↦ explicitAddIsoMapComp_hom g hg φ a b c }
      u v ou ov bf (fun _ h ↦ eq_of_invOpt_eq_some g (hu.symm.trans h))
      (fun _ h ↦ eq_of_invOpt_eq_some g (hv.symm.trans h))
      (fun h ↦ eq_of_eqBool_true (hbf.symm.trans h)) =
    eqToHom (show explicitAddIsoHomAux C ou ov bf = (explicitAddIsoObj g C).Hom u v by
      rw [hu, hv, hbf]; rfl) ≫ φ.map u v := by
  cases ou with
  | some a =>
    cases ov with
    | some b =>
      have ha := eq_of_invOpt_eq_some g hu.symm
      have hb := eq_of_invOpt_eq_some g hv.symm
      subst ha; subst hb
      change (eqToHom _ ≫ φ.map (g a) (g b)) ≫ eqToHom rfl = eqToHom _ ≫ φ.map (g a) (g b)
      rw [eqToHom_refl, Category.comp_id]
    | none => exact eq_of_emptyAdd_hom _ _
  | none =>
    cases ov with
    | some b => exact eq_of_emptyAdd_hom _ _
    | none =>
      cases bf with
      | false => exact eq_of_emptyAdd_hom _ _
      | true =>
        have huv : u = v := eq_of_eqBool_true hbf.symm
        subst huv
        have h := φ.map_id u
        have hid := explicitAddIsoId_congr C none (invOpt g u) true (eqBool u u)
          hu hbf rfl (eqBool_self u)
        have h1 : 𝟙 (𝟙_ SSet.{u}) ≫
            eqToHom (show explicitAddIsoHomAux C none none true = (explicitAddIsoObj g C).Hom u u by
              rw [hu, hbf]; rfl) ≫ φ.map u u = D.idHom u :=
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.map u u) hid).trans h)
        change D.idHom u ≫ eqToHom rfl = eqToHom _ ≫ φ.map u u
        rw [eqToHom_refl, Category.comp_id, ← h1, Category.id_comp]

private lemma explicitAddIsoInvMap_right_inv_aux {C : FixedObjCat.{u} O₁} {D : FixedObjCat.{u} O₂}
    (ψ : C ⟶ (changeObjRight g).obj D) (a b : O₁) (oa ob : Option O₁) (bf : Bool)
    (ha : oa = some a) (hb : ob = some b)
    (hsu : ∀ x, oa = some x → g x = g a) (hsv : ∀ y, ob = some y → g y = g b)
    (hbf : bf = true → g a = g b) :
    eqToHom (explicitAddIsoHom_eq_aux C a b oa ob bf ha hb) ≫
      explicitAddIsoInvMapAux g ψ (g a) (g b) oa ob bf hsu hsv hbf = ψ.map a b := by
  subst ha; subst hb
  change eqToHom rfl ≫ (ψ.map a b ≫ eqToHom rfl) = ψ.map a b
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma explicitAddIsoInvMap_nat_left_aux {C₁ C₂ : FixedObjCat.{u} O₁}
    {D : FixedObjCat.{u} O₂} (F : C₁ ⟶ C₂) (ψ : C₂ ⟶ (changeObjRight g).obj D)
    (u v : O₂) (ou ov : Option O₁) (bf : Bool)
    (hu : ∀ a, ou = some a → g a = u) (hv : ∀ b, ov = some b → g b = v)
    (hbf : bf = true → u = v) :
    explicitAddIsoInvMapAux g (F ≫ ψ) u v ou ov bf hu hv hbf =
      explicitAddIsoMapAux F ou ov bf ≫ explicitAddIsoInvMapAux g ψ u v ou ov bf hu hv hbf := by
  cases ou with
  | some a =>
    cases ov with
    | some b =>
      have ha := hu a rfl; have hb := hv b rfl; subst ha; subst hb
      change (F.map a b ≫ ψ.map a b) ≫ eqToHom rfl = F.map a b ≫ (ψ.map a b ≫ eqToHom rfl)
      simp only [eqToHom_refl, Category.comp_id]
    | none => exact eq_of_emptyAdd_hom _ _
  | none =>
    cases ov with
    | some b => exact eq_of_emptyAdd_hom _ _
    | none =>
      cases bf with
      | true => exact (Category.id_comp (D.idHom u ≫ eqToHom (by rw [hbf rfl]))).symm
      | false => exact eq_of_emptyAdd_hom _ _

private noncomputable def explicitAddIsoAdj (hg : Function.Injective g) :
    explicitAddIso g ⊣ changeObjRight g :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun C D ↦
        { toFun := fun φ ↦
            { map := fun a b ↦
                eqToHom (explicitAddIsoHom_apply_eq g hg C a b) ≫ φ.map (g a) (g b)
              map_id := fun a ↦ by
                have h1 := explicitAddIsoId_eq_aux C a (invOpt g (g a)) (eqBool (g a) (g a))
                  (invOpt_apply g hg a) (eqBool_self (g a))
                exact (Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ φ.map (g a) (g a)) h1).trans (φ.map_id (g a)))
              map_comp := fun a b c ↦ explicitAddIsoMapComp_hom g hg φ a b c }
          invFun := fun ψ ↦
            { map := fun u v ↦
                explicitAddIsoInvMapAux g ψ u v (invOpt g u) (invOpt g v) (eqBool u v)
                  (fun _ h ↦ eq_of_invOpt_eq_some g h) (fun _ h ↦ eq_of_invOpt_eq_some g h)
                  eq_of_eqBool_true
              map_id := fun u ↦ explicitAddIsoInvMap_id_aux g ψ u (invOpt g u) (eqBool u u)
                (fun _ h ↦ eq_of_invOpt_eq_some g h) (eqBool_self u) eq_of_eqBool_true
              map_comp := fun u v w ↦ explicitAddIsoInvMap_comp_aux g ψ u v w
                (invOpt g u) (invOpt g v) (invOpt g w) (eqBool u v) (eqBool v w) (eqBool u w)
                (fun _ h ↦ eq_of_invOpt_eq_some g h) (fun _ h ↦ eq_of_invOpt_eq_some g h)
                (fun _ h ↦ eq_of_invOpt_eq_some g h)
                eq_of_eqBool_true eq_of_eqBool_true eq_of_eqBool_true eqBool_trans }
          left_inv := fun φ ↦ hom_ext fun u v ↦ by
            have h := explicitAddIsoInvMap_left_inv_aux g hg φ u v
              (invOpt g u) (invOpt g v) (eqBool u v) rfl rfl rfl
            exact h.trans (by
              change eqToHom rfl ≫ φ.map u v = φ.map u v
              rw [eqToHom_refl, Category.id_comp])
          right_inv := fun ψ ↦ hom_ext fun a b ↦
            explicitAddIsoInvMap_right_inv_aux g ψ a b
              (invOpt g (g a)) (invOpt g (g b)) (eqBool (g a) (g b))
              (invOpt_apply g hg a) (invOpt_apply g hg b)
              (fun _ h ↦ eq_of_invOpt_eq_some g h) (fun _ h ↦ eq_of_invOpt_eq_some g h)
              eq_of_eqBool_true }
      homEquiv_naturality_left_symm := fun {C₁ C₂ D} F ψ ↦ hom_ext fun u v ↦
        explicitAddIsoInvMap_nat_left_aux g F ψ u v (invOpt g u) (invOpt g v) (eqBool u v)
          (fun _ h ↦ eq_of_invOpt_eq_some g h) (fun _ h ↦ eq_of_invOpt_eq_some g h)
          eq_of_eqBool_true
      homEquiv_naturality_right := fun {C D₁ D₂} φ ψ ↦ hom_ext fun a b ↦
        (Category.assoc _ _ _).symm }

/-- Natural isomorphism `addIsolated g hg ≅ explicitAddIso g` by uniqueness of left adjoints. -/
private noncomputable def addIsolatedIsoExplicit (hg : Function.Injective g) :
    addIsolated g hg ≅ explicitAddIso g :=
  (addIsolatedAdj g hg).leftAdjointUniq (explicitAddIsoAdj g hg)

/-- `addIsolated g hg` preserves local Kan–Quillen weak equivalences `fixedObjW`. -/
theorem fixedObjW_addIsolated (hg : Function.Injective g)
    {C D : FixedObjCat.{u} O₁} {F : C ⟶ D}
    (hF : fixedObjW O₁ F) : fixedObjW O₂ ((addIsolated g hg).map F) := by
  have hexp : fixedObjW O₂ ((explicitAddIso g).map F) := fun u v ↦ by
    change WeakEquivalence (explicitAddIsoMapAux F (invOpt g u) (invOpt g v) (eqBool u v))
    cases invOpt g u with
    | some a =>
      cases invOpt g v with
      | some b => exact hF a b
      | none => exact SSet.modelCategoryQuillen.weakEquivalence_of_isIso (𝟙 _)
    | none =>
      cases invOpt g v with
      | some b => exact SSet.modelCategoryQuillen.weakEquivalence_of_isIso (𝟙 _)
      | none => exact SSet.modelCategoryQuillen.weakEquivalence_of_isIso (𝟙 _)
  let e := addIsolatedIsoExplicit g hg
  have hnat : (addIsolated g hg).map F =
      (e.hom.app C) ≫ (explicitAddIso g).map F ≫ (e.inv.app D) := by
    have h1 := e.hom.naturality F
    have h2 := congrArg (· ≫ e.inv.app D) h1
    simpa only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id] using h2
  rw [hnat]
  intro u v
  have : IsIso ((e.hom.app C).map u v) := ((evalHom O₂ u v).mapIso (e.app C)).isIso_hom
  have : IsIso ((e.inv.app D).map u v) := ((evalHom O₂ u v).mapIso (e.app D)).isIso_inv
  have : WeakEquivalence ((e.hom.app C).map u v) :=
    SSet.modelCategoryQuillen.weakEquivalence_of_isIso _
  have : WeakEquivalence ((e.inv.app D).map u v) :=
    SSet.modelCategoryQuillen.weakEquivalence_of_isIso _
  have : WeakEquivalence (((explicitAddIso g).map F).map u v) := hexp u v
  change WeakEquivalence ((e.hom.app C).map u v ≫
    ((explicitAddIso g).map F).map u v ≫ (e.inv.app D).map u v)
  infer_instance

private lemma explicitAddIsoId_symm_aux (C : FixedObjCat.{u} O₁) (a : O₁)
    (ou : Option O₁) (bf : Bool) (hu : ou = some a) (hb : bf = true) :
    explicitAddIsoIdAux C ou bf hb ≫
        eqToHom (explicitAddIsoHom_eq_aux C a a ou ou bf hu hu).symm = C.idHom a := by
  subst hu; subst hb; exact Category.comp_id _

private lemma explicitAddIsoComp_symm_aux (C : FixedObjCat.{u} O₁) (a b c : O₁)
    (ou ov ow : Option O₁) (buv bvw buw : Bool)
    (hu : ou = some a) (hv : ov = some b) (hw : ow = some c)
    (htr : buv = true → bvw = true → buw = true) :
    explicitAddIsoCompAux C ou ov ow buv bvw buw htr ≫
        eqToHom (explicitAddIsoHom_eq_aux C a c ou ow buw hu hw).symm =
      (eqToHom (explicitAddIsoHom_eq_aux C a b ou ov buv hu hv).symm ⊗ₘ
        eqToHom (explicitAddIsoHom_eq_aux C b c ov ow bvw hv hw).symm) ≫
      C.compHom a b c := by
  subst hu; subst hv; subst hw
  change C.compHom a b c ≫ eqToHom rfl = (eqToHom rfl ⊗ₘ eqToHom rfl) ≫ C.compHom a b c
  simp only [eqToHom_refl, id_tensorHom_id, Category.id_comp, Category.comp_id]

/-- The unit `(addIsolatedAdj g hg).unit.app C` is an isomorphism in `FixedObjCat O₁`. -/
lemma isIso_addIsolatedAdj_unit (hg : Function.Injective g) (C : FixedObjCat.{u} O₁) :
    IsIso ((addIsolatedAdj g hg).unit.app C) := by
  let invUnit : (changeObjRight g).obj ((explicitAddIso g).obj C) ⟶ C :=
    { map := fun a b ↦ eqToHom (explicitAddIsoHom_apply_eq g hg C a b).symm
      map_id := fun a ↦ explicitAddIsoId_symm_aux C a (invOpt g (g a)) (eqBool (g a) (g a))
        (invOpt_apply g hg a) (eqBool_self (g a))
      map_comp := fun a b c ↦ explicitAddIsoComp_symm_aux C a b c
        (invOpt g (g a)) (invOpt g (g b)) (invOpt g (g c))
        (eqBool (g a) (g b)) (eqBool (g b) (g c)) (eqBool (g a) (g c))
        (invOpt_apply g hg a) (invOpt_apply g hg b) (invOpt_apply g hg c) eqBool_trans }
  have h1 : IsIso ((explicitAddIsoAdj g hg).unit.app C) := by
    refine ⟨⟨invUnit, hom_ext fun a b ↦ ?_, hom_ext fun a b ↦ ?_⟩⟩
    · change (eqToHom (explicitAddIsoHom_apply_eq g hg C a b) ≫ 𝟙 _) ≫
        eqToHom (explicitAddIsoHom_apply_eq g hg C a b).symm = 𝟙 _
      rw [Category.comp_id, eqToHom_trans, eqToHom_refl]
    · change eqToHom (explicitAddIsoHom_apply_eq g hg C a b).symm ≫
        (eqToHom (explicitAddIsoHom_apply_eq g hg C a b) ≫ 𝟙 _) = 𝟙 _
      rw [Category.comp_id, eqToHom_trans, eqToHom_refl]
  have hu : (addIsolatedAdj g hg).unit.app C ≫
      (changeObjRight g).map ((addIsolatedIsoExplicit g hg).hom.app C) =
      (explicitAddIsoAdj g hg).unit.app C :=
    Adjunction.unit_leftAdjointUniq_hom_app (addIsolatedAdj g hg) (explicitAddIsoAdj g hg) C
  have : IsIso ((changeObjRight g).map ((addIsolatedIsoExplicit g hg).hom.app C)) :=
    ((changeObjRight g).mapIso ((addIsolatedIsoExplicit g hg).app C)).isIso_hom
  have : IsIso ((addIsolatedAdj g hg).unit.app C ≫
      (changeObjRight g).map ((addIsolatedIsoExplicit g hg).hom.app C)) := hu.symm ▸ h1
  exact IsIso.of_isIso_comp_right ((addIsolatedAdj g hg).unit.app C)
    ((changeObjRight g).map ((addIsolatedIsoExplicit g hg).hom.app C))

/-- The unit map of `addIsolatedIncl` is an isomorphism on every hom-space. -/
lemma isIso_addIsolatedIncl_map (hg : Function.Injective g) (C : FixedObjCat.{u} O₁) (x y : O₁) :
    IsIso ((addIsolatedIncl g hg C).map x y) := by
  have : IsIso ((addIsolatedAdj g hg).unit.app C) := isIso_addIsolatedAdj_unit g hg C
  exact ((evalHom O₁ x y).mapIso (asIso ((addIsolatedAdj g hg).unit.app C))).isIso_hom

/-- `addIsolated g hg` preserves fixed-object cofibrations. -/
lemma addIsolated_cofibration (hg : Function.Injective g) {A B : FixedObjCat.{u} O₁} {i : A ⟶ B}
    (hi : (fixedObjI O₁).rlp.llp i) :
    (fixedObjI O₂).rlp.llp ((addIsolated g hg).map i) := by
  intro C D p hp
  have hp' : (fixedObjI O₁).rlp ((changeObjRight g).map p) := changeObjRight_rlp_fixedObjI g hp
  exact ((addIsolatedAdj g hg).hasLiftingProperty_iff i p).2 (hi _ hp')

/-- `addIsolated g hg` preserves fixed-object acyclic cofibrations. -/
lemma addIsolated_trivialCofibration (hg : Function.Injective g)
    {A B : FixedObjCat.{u} O₁} {i : A ⟶ B}
    (hi : (fixedObjJ O₁).rlp.llp i) :
    (fixedObjJ O₂).rlp.llp ((addIsolated g hg).map i) := by
  intro C D p hp
  have hp' : (fixedObjJ O₁).rlp ((changeObjRight g).map p) := changeObjRight_rlp_fixedObjJ g hp
  exact ((addIsolatedAdj g hg).hasLiftingProperty_iff i p).2 (hi _ hp')

end ExplicitAddIsolated

/-! ### 3. Object Duplication `dupObj` and the Strict Pushout Lemma `isPushout_dupObj` -/

section DupObj

private lemma hom_map_comp_app {O : Type u} {A B : FixedObjCat.{u} O} (h : A ⟶ B)
    (a b c : O) (n : SimplexCategoryᵒᵖ) (x : (A.Hom a b).obj n) (y : (A.Hom b c).obj n) :
    (h.map a c).app n ((A.compHom a b c).app n (x, y)) =
      (B.compHom a b c).app n ((h.map a b).app n x, (h.map b c).app n y) :=
  SimplicialLeftMod.sset_app_eq (h.map_comp a b c) n (x, y)

private lemma hom_map_id_app {O : Type u} {A B : FixedObjCat.{u} O} (h : A ⟶ B)
    (a : O) (n : SimplexCategoryᵒᵖ) :
    (h.map a a).app n ((A.idHom a).app n PUnit.unit) = (B.idHom a).app n PUnit.unit :=
  SimplicialLeftMod.sset_app_eq (h.map_id a) n PUnit.unit

/-- Map `Option O → O` sending `none` to `x₀` and `some a` to `a`. -/
abbrev optionElimX0 {O : Type u} (x₀ : O) (u : Option O) : O :=
  match u with
  | none => x₀
  | some a => a

/-- Duplicate the object `x₀ : O` in `E : FixedObjCat O` by pulling back along `optionElimX0 x₀`. -/
abbrev dupObj {O : Type u} (E : FixedObjCat.{u} O) (x₀ : O) : FixedObjCat.{u} (Option O) :=
  (changeObjRight (optionElimX0 x₀)).obj E

/-- Functorial action of `dupObj · x₀` on fixed-object morphisms. -/
def dupObjMap {O : Type u} {E₁ E₂ : FixedObjCat.{u} O} (f : E₁ ⟶ E₂) (x₀ : O) :
    dupObj E₁ x₀ ⟶ dupObj E₂ x₀ :=
  (changeObjRight (optionElimX0 x₀)).map f

lemma fixedObjW_dupObjMap {O : Type u} {E₁ E₂ : FixedObjCat.{u} O} {f : E₁ ⟶ E₂} (x₀ : O)
    (hf : fixedObjW O f) : fixedObjW (Option O) (dupObjMap f x₀) :=
  fun u v ↦ hf (optionElimX0 x₀ u) (optionElimX0 x₀ v)

/-- Canonical fully faithful inclusion `E ⟶ dupObj E x₀` in `EnrichedCat SSet` sending
`a ↦ some a`. -/
def dupObjIncl {O : Type u} (E : FixedObjCat.{u} O) (x₀ : O) :
    (toEnrichedCat O).obj E ⟶ (toEnrichedCat (Option O)).obj (dupObj E x₀) where
  obj := Option.some
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp a b c := by
    change E.compHom a b c ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ E.compHom a b c
    rw [id_tensorHom_id, Category.comp_id, Category.id_comp]

/-- `dupObjIncl E x₀` is a Dwyer–Kan equivalence: fully faithful on hom-spaces and `none ≅ some x₀`
in `SimplicialHomotopyCategory`. -/
lemma isDwyerKanEquivalence_dupObjIncl {O : Type u} (E : FixedObjCat.{u} O) (x₀ : O) :
    (dupObjIncl E x₀).IsDwyerKanEquivalence := by
  let D := (toEnrichedCat (Option O)).obj (dupObj E x₀)
  refine
    { weakEquivalence_map := fun a b ↦
        SSet.modelCategoryQuillen.weakEquivalence_of_isIso (𝟙 (E.Hom a b))
      essSurj := ⟨fun ⟨u⟩ ↦ by
        cases u with
        | some a => exact ⟨TauCeti.SimplicialHomotopyCategory.of a, ⟨Iso.refl _⟩⟩
        | none =>
          let e₀ : (dupObj E x₀ |>.Hom (some x₀) none).obj (op ⦋0⦌) :=
            (E.idHom x₀).app (op ⦋0⦌) PUnit.unit
          let e₀' : (dupObj E x₀ |>.Hom none (some x₀)).obj (op ⦋0⦌) :=
            (E.idHom x₀).app (op ⦋0⦌) PUnit.unit
          have h1 : TauCeti.SimplicialHomotopyCategory.homMk (C := D)
              (X := some x₀) (Y := none) e₀ ≫
              TauCeti.SimplicialHomotopyCategory.homMk (C := D) (X := none) (Y := some x₀) e₀' =
              𝟙 (TauCeti.SimplicialHomotopyCategory.of (C := D) (some x₀)) := by
            refine (TauCeti.SimplicialHomotopyCategory.homMk_comp_homMk (C := D) e₀ e₀').trans ?_
            refine Eq.trans ?_ (TauCeti.SimplicialHomotopyCategory.homMk_eId (C := D) (some x₀))
            exact congrArg (TauCeti.SimplicialHomotopyCategory.homMk (C := D))
              (SimplicialLeftMod.sset_app_eq (idHom_whiskerRight_comp E x₀ x₀) (op ⦋0⦌)
                (PUnit.unit, (E.idHom x₀).app (op ⦋0⦌) PUnit.unit))
          have h2 : TauCeti.SimplicialHomotopyCategory.homMk (C := D)
              (X := none) (Y := some x₀) e₀' ≫
              TauCeti.SimplicialHomotopyCategory.homMk (C := D) (X := some x₀) (Y := none) e₀ =
              𝟙 (TauCeti.SimplicialHomotopyCategory.of (C := D) none) := by
            refine (TauCeti.SimplicialHomotopyCategory.homMk_comp_homMk (C := D) e₀' e₀).trans ?_
            refine Eq.trans ?_ (TauCeti.SimplicialHomotopyCategory.homMk_eId (C := D) none)
            exact congrArg (TauCeti.SimplicialHomotopyCategory.homMk (C := D))
              (SimplicialLeftMod.sset_app_eq (idHom_whiskerRight_comp E x₀ x₀) (op ⦋0⦌)
                (PUnit.unit, (E.idHom x₀).app (op ⦋0⦌) PUnit.unit))
          exact ⟨TauCeti.SimplicialHomotopyCategory.of x₀,
            ⟨{ hom := TauCeti.SimplicialHomotopyCategory.homMk (C := D) e₀
               inv := TauCeti.SimplicialHomotopyCategory.homMk (C := D)
                  (X := none) (Y := some x₀) e₀'
               hom_inv_id := h1
               inv_hom_id := h2 }⟩⟩⟩ }

/-- Functorial action of `dupCat` on one-object morphisms. -/
def dupCatMap {M₁ M₂ : FixedObjCat.{u} PUnit.{u + 1}} (f : M₁ ⟶ M₂) :
    dupCat M₁ ⟶ dupCat M₂ where
  map _ _ := f.map PUnit.unit PUnit.unit
  map_id _ := f.map_id PUnit.unit
  map_comp _ _ _ := f.map_comp PUnit.unit PUnit.unit PUnit.unit

lemma rlp_fixedObjI_dupCatMap {M₁ M₂ : FixedObjCat.{u} PUnit.{u + 1}} {p : M₁ ⟶ M₂}
    (hp : (fixedObjI PUnit.{u + 1}).rlp p) : (fixedObjI TwoObj.{u}).rlp (dupCatMap p) := by
  rw [mem_rlp_fixedObjI_iff] at hp ⊢
  intro _ _; exact hp PUnit.unit PUnit.unit

/-- Identity morphism `M ⟶ (changeObjRight punitToSrc).obj (dupCat M)`. -/
def idToDupCatSrc (M : FixedObjCat.{u} PUnit.{u + 1}) :
    M ⟶ (changeObjRight punitToSrc.{u}).obj (dupCat M) where
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    change M.compHom PUnit.unit PUnit.unit PUnit.unit ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ M.compHom PUnit.unit PUnit.unit PUnit.unit
    rw [id_tensorHom_id, Category.comp_id, Category.id_comp]

/-- Canonical morphism `(addIsolated punitToSrc _).obj M ⟶ dupCat M` adjoint to `idToDupCatSrc`. -/
noncomputable def addIsolatedPunitToDup (M : FixedObjCat.{u} PUnit.{u + 1}) :
    (addIsolated punitToSrc.{u} punitToSrc_injective).obj M ⟶ dupCat M :=
  ((addIsolatedAdj punitToSrc.{u} punitToSrc_injective).homEquiv M (dupCat M)).symm
    (idToDupCatSrc M)

@[simp]
lemma addIsolatedPunitToDup_homEquiv (M : FixedObjCat.{u} PUnit.{u + 1}) :
    (addIsolatedAdj punitToSrc.{u} punitToSrc_injective).homEquiv M (dupCat M)
      (addIsolatedPunitToDup M) = idToDupCatSrc M :=
  Equiv.apply_symm_apply _ _

/-- Embedding `TwoObj.{u} → Option O` sending `.src ↦ some x₀` and `.tgt ↦ none`. -/
abbrev twoObjToOption {O : Type u} (x₀ : O) (a : TwoObj.{u}) : Option O :=
  match a with
  | .src => some x₀
  | .tgt => none

lemma twoObjToOption_injective {O : Type u} (x₀ : O) :
    Function.Injective (twoObjToOption x₀) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact (Option.some_ne_none x₀ h).elim
  · exact (Option.some_ne_none x₀ h.symm).elim
  · rfl

private lemma some_inj {O : Type u} : Function.Injective (Option.some : O → Option O) :=
  Option.some_injective O

/-- Identity morphism `E ⟶ (changeObjRight Option.some).obj (dupObj E x₀)`. -/
def idToDupObjSome {O : Type u} (E : FixedObjCat.{u} O) (x₀ : O) :
    E ⟶ (changeObjRight (Option.some : O → Option O)).obj (dupObj E x₀) where
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp a b c := by
    change E.compHom a b c ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ E.compHom a b c
    rw [id_tensorHom_id, Category.comp_id, Category.id_comp]

/-- Canonical morphism `(addIsolated Option.some _).obj E ⟶ dupObj E x₀` adjoint to
`idToDupObjSome E x₀`. -/
noncomputable def addIsolatedSomeToDupObj {O : Type u} (E : FixedObjCat.{u} O) (x₀ : O) :
    (addIsolated Option.some (Option.some_injective O)).obj E ⟶ dupObj E x₀ :=
  ((addIsolatedAdj Option.some (Option.some_injective O)).homEquiv E (dupObj E x₀)).symm
    (idToDupObjSome E x₀)

@[simp]
lemma addIsolatedSomeToDupObj_homEquiv {O : Type u} (E : FixedObjCat.{u} O) (x₀ : O) :
    (addIsolatedAdj Option.some (Option.some_injective O)).homEquiv E (dupObj E x₀)
      (addIsolatedSomeToDupObj E x₀) = idToDupObjSome E x₀ :=
  Equiv.apply_symm_apply _ _

/-- Adjoint mate `dupCat M₁ ⟶ (changeObjRight (twoObjToOption x₀)).obj (dupObj E x₀)` induced by
`f : M₁ ⟶ (changeObjRight (fun _ ↦ x₀)).obj E`. -/
def dupCatToDupObj {O : Type u} {M₁ : FixedObjCat.{u} PUnit.{u + 1}}
    {E : FixedObjCat.{u} O} (x₀ : O)
    (f : M₁ ⟶ (changeObjRight (fun _ : PUnit.{u + 1} ↦ x₀)).obj E) :
    dupCat M₁ ⟶ (changeObjRight (twoObjToOption x₀)).obj (dupObj E x₀) where
  map a b := by cases a <;> cases b <;> exact f.map PUnit.unit PUnit.unit
  map_id a := by cases a <;> exact f.map_id PUnit.unit
  map_comp a b c := by
    cases a <;> cases b <;> cases c <;> exact f.map_comp PUnit.unit PUnit.unit PUnit.unit

/-- Canonical morphism `(addIsolated (twoObjToOption x₀) _).obj (dupCat M₁) ⟶ dupObj E x₀`
induced by `f : M₁ ⟶ (changeObjRight (fun _ ↦ x₀)).obj E`. -/
noncomputable def addIsolatedDupToDupObj {O : Type u} {M₁ : FixedObjCat.{u} PUnit.{u + 1}}
    {E : FixedObjCat.{u} O} (x₀ : O)
    (f : M₁ ⟶ (changeObjRight (fun _ : PUnit.{u + 1} ↦ x₀)).obj E) :
    (addIsolated (twoObjToOption x₀) (twoObjToOption_injective x₀)).obj (dupCat M₁) ⟶ dupObj E x₀ :=
  ((addIsolatedAdj (twoObjToOption x₀) (twoObjToOption_injective x₀)).homEquiv
      (dupCat M₁) (dupObj E x₀)).symm (dupCatToDupObj x₀ f)

@[simp]
lemma addIsolatedDupToDupObj_homEquiv {O : Type u} {M₁ : FixedObjCat.{u} PUnit.{u + 1}}
    {E : FixedObjCat.{u} O} (x₀ : O)
    (f : M₁ ⟶ (changeObjRight (fun _ : PUnit.{u + 1} ↦ x₀)).obj E) :
    (addIsolatedAdj (twoObjToOption x₀) (twoObjToOption_injective x₀)).homEquiv
        (dupCat M₁) (dupObj E x₀) (addIsolatedDupToDupObj x₀ f) =
      dupCatToDupObj x₀ f :=
  Equiv.apply_symm_apply _ _

/-- Canonical morphism `(addIsolated (twoObjToOption x₀) _).obj ((addIsolated punitToSrc _).obj M₁)
⟶ (addIsolated Option.some _).obj E` induced by `f : M₁ ⟶ (changeObjRight (fun _ ↦ x₀)).obj E`. -/
noncomputable def addIsolatedTwoPunitToSome {O : Type u} {M₁ : FixedObjCat.{u} PUnit.{u + 1}}
    {E : FixedObjCat.{u} O} (x₀ : O)
    (f : M₁ ⟶ (changeObjRight (fun _ : PUnit.{u + 1} ↦ x₀)).obj E) :
    (addIsolated (twoObjToOption x₀) (twoObjToOption_injective x₀)).obj
        ((addIsolated punitToSrc.{u} punitToSrc_injective).obj M₁) ⟶
      (addIsolated Option.some (Option.some_injective O)).obj E :=
  ((addIsolatedAdj (twoObjToOption x₀) (twoObjToOption_injective x₀)).homEquiv _ _).symm
    (((addIsolatedAdj punitToSrc.{u} punitToSrc_injective).homEquiv _ _).symm
      (f ≫ (changeObjRight (fun _ : PUnit.{u + 1} ↦ x₀)).map
        ((addIsolatedAdj Option.some (Option.some_injective O)).unit.app E)))

@[simp]
lemma addIsolatedTwoPunitToSome_homEquiv {O : Type u} {M₁ : FixedObjCat.{u} PUnit.{u + 1}}
    {E : FixedObjCat.{u} O} (x₀ : O)
    (f : M₁ ⟶ (changeObjRight (fun _ : PUnit.{u + 1} ↦ x₀)).obj E) :
    (addIsolatedAdj punitToSrc.{u} punitToSrc_injective).homEquiv M₁ _
      ((addIsolatedAdj (twoObjToOption x₀) (twoObjToOption_injective x₀)).homEquiv _ _
        (addIsolatedTwoPunitToSome x₀ f)) =
      f ≫ (changeObjRight (fun _ : PUnit.{u + 1} ↦ x₀)).map
        ((addIsolatedAdj Option.some (Option.some_injective O)).unit.app E) := by
  dsimp only [addIsolatedTwoPunitToSome]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- **Object-Duplication Pushout Lemma**: duplicating `x₀` in `E` is the pushout in
`FixedObjCat (Option O)` of `(addIsolated (twoObjToOption x₀) _).map (addIsolatedPunitToDup M₁)`
along `addIsolatedTwoPunitToSome x₀ f`. -/
theorem isPushout_dupObj {O : Type u} (M₁ : FixedObjCat.{u} PUnit.{u + 1})
    (E : FixedObjCat.{u} O) (x₀ : O)
    (f : M₁ ⟶ (changeObjRight (fun _ : PUnit.{u + 1} ↦ x₀)).obj E) :
    IsPushout
      ((addIsolated (twoObjToOption x₀) (twoObjToOption_injective x₀)).map
        (addIsolatedPunitToDup M₁))
      (addIsolatedTwoPunitToSome x₀ f)
      (addIsolatedDupToDupObj x₀ f)
      (addIsolatedSomeToDupObj E x₀) := by
  let g := twoObjToOption x₀
  let hg := twoObjToOption_injective x₀
  let adjG := addIsolatedAdj g hg
  let adjS := addIsolatedAdj (Option.some : O → Option O) some_inj
  let adjP := addIsolatedAdj punitToSrc.{u} punitToSrc_injective
  have hw : (addIsolated g hg).map (addIsolatedPunitToDup M₁) ≫ addIsolatedDupToDupObj x₀ f =
      addIsolatedTwoPunitToSome x₀ f ≫ addIsolatedSomeToDupObj E x₀ := by
    apply (adjG.homEquiv _ _).injective
    apply (adjP.homEquiv _ _).injective
    rw [adjG.homEquiv_naturality_left, adjG.homEquiv_naturality_right]
    dsimp only [g, hg, adjG, addIsolatedDupToDupObj, addIsolatedTwoPunitToSome]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [adjP.homEquiv_naturality_right, adjP.homEquiv_naturality_right]
    dsimp only [adjP, addIsolatedPunitToDup]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine hom_ext fun ⟨⟩ ⟨⟩ ↦ ?_
    let f₀ : M₁.Hom PUnit.unit PUnit.unit ⟶ E.Hom x₀ x₀ := f.map PUnit.unit PUnit.unit
    let uE : E.Hom x₀ x₀ ⟶ ((addIsolated Option.some some_inj).obj E).Hom (some x₀) (some x₀) :=
      (adjS.unit.app E).map x₀ x₀
    let jE : ((addIsolated Option.some some_inj).obj E).Hom (some x₀) (some x₀) ⟶ E.Hom x₀ x₀ :=
      (addIsolatedSomeToDupObj E x₀).map (some x₀) (some x₀)
    have hunit : uE ≫ jE = 𝟙 (E.Hom x₀ x₀) :=
      congrArg (fun φ : E ⟶ (changeObjRight Option.some).obj (dupObj E x₀) ↦ φ.map x₀ x₀)
        ((adjS.homEquiv_unit (X := E) (Y := dupObj E x₀)
            (f := addIsolatedSomeToDupObj E x₀)).symm.trans
          ((adjS.homEquiv E (dupObj E x₀)).apply_symm_apply (idToDupObjSome E x₀)))
    change 𝟙 (M₁.Hom PUnit.unit PUnit.unit) ≫ f₀ = (f₀ ≫ uE) ≫ jE
    rw [Category.id_comp, Category.assoc, hunit, Category.comp_id]
  have hagree_of_cocone : ∀ s : PushoutCocone
      ((addIsolated g hg).map (addIsolatedPunitToDup M₁)) (addIsolatedTwoPunitToSome x₀ f),
      ((adjG.homEquiv (dupCat M₁) s.pt) s.inl).map .src .src =
        f.map PUnit.unit PUnit.unit ≫ ((adjS.homEquiv E s.pt) s.inr).map x₀ x₀ := fun s ↦ by
    have hc := congrArg (fun φ ↦
        (adjP.homEquiv M₁ ((changeObjRight g).obj s.pt)) ((adjG.homEquiv _ s.pt) φ)) s.condition
    rw [adjG.homEquiv_naturality_left, adjG.homEquiv_naturality_right] at hc
    dsimp only [g, hg, adjG, addIsolatedTwoPunitToSome] at hc
    rw [Equiv.apply_symm_apply] at hc
    rw [adjP.homEquiv_naturality_right, adjP.homEquiv_naturality_right] at hc
    dsimp only [adjP, addIsolatedPunitToDup] at hc
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hc
    have hmap := congrArg (fun φ : M₁ ⟶ _ ↦ φ.map PUnit.unit PUnit.unit) hc
    let f₀ : M₁.Hom PUnit.unit PUnit.unit ⟶ E.Hom x₀ x₀ := f.map PUnit.unit PUnit.unit
    let uE : E.Hom x₀ x₀ ⟶ ((addIsolated Option.some some_inj).obj E).Hom (some x₀) (some x₀) :=
      (adjS.unit.app E).map x₀ x₀
    let r₀ : ((addIsolated Option.some some_inj).obj E).Hom (some x₀) (some x₀) ⟶
        s.pt.Hom (some x₀) (some x₀) := s.inr.map (some x₀) (some x₀)
    let l₀ : M₁.Hom PUnit.unit PUnit.unit ⟶ s.pt.Hom (some x₀) (some x₀) :=
      ((adjG.homEquiv (dupCat M₁) s.pt) s.inl).map .src .src
    let q₀ : E.Hom x₀ x₀ ⟶ s.pt.Hom (some x₀) (some x₀) :=
      ((adjS.homEquiv E s.pt) s.inr).map x₀ x₀
    have h1u : uE ≫ r₀ = q₀ :=
      congrArg (fun φ : E ⟶ (changeObjRight Option.some).obj s.pt ↦ φ.map x₀ x₀)
        (adjS.homEquiv_unit (X := E) (Y := s.pt) (f := s.inr)).symm
    change 𝟙 (M₁.Hom PUnit.unit PUnit.unit) ≫ l₀ = (f₀ ≫ uE) ≫ r₀ at hmap
    rw [Category.id_comp, Category.assoc, h1u] at hmap
    exact hmap
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk hw ?_ ?_ ?_ ?_⟩⟩
  · intro s
    let h₁ : E ⟶ (changeObjRight Option.some).obj s.pt := (adjS.homEquiv E s.pt) s.inr
    let h₂ : dupCat M₁ ⟶ (changeObjRight g).obj s.pt := (adjG.homEquiv (dupCat M₁) s.pt) s.inl
    let e : 𝟙_ SSet.{u} ⟶ s.pt.Hom (some x₀) none := M₁.idHom PUnit.unit ≫ h₂.map .src .tgt
    let eInv : 𝟙_ SSet.{u} ⟶ s.pt.Hom none (some x₀) := M₁.idHom PUnit.unit ≫ h₂.map .tgt .src
    have he_inv : ∀ n : SimplexCategoryᵒᵖ,
        (s.pt.compHom (some x₀) none (some x₀)).app n (e.app n PUnit.unit, eInv.app n PUnit.unit) =
          (s.pt.idHom (some x₀)).app n PUnit.unit := fun n ↦ by
      have hmc := hom_map_comp_app h₂ .src .tgt .src n
        ((M₁.idHom PUnit.unit).app n PUnit.unit) ((M₁.idHom PUnit.unit).app n PUnit.unit)
      have hid := SimplicialLeftMod.sset_app_eq (idHom_whiskerRight_comp M₁ PUnit.unit PUnit.unit) n
        (PUnit.unit, (M₁.idHom PUnit.unit).app n PUnit.unit)
      have hmi := hom_map_id_app h₂ .src n
      exact hmc.symm.trans ((congrArg ((h₂.map .src .src).app n) hid).trans hmi)
    have hinv_e : ∀ n : SimplexCategoryᵒᵖ,
        (s.pt.compHom none (some x₀) none).app n (eInv.app n PUnit.unit, e.app n PUnit.unit) =
          (s.pt.idHom none).app n PUnit.unit := fun n ↦ by
      have hmc := hom_map_comp_app h₂ .tgt .src .tgt n
        ((M₁.idHom PUnit.unit).app n PUnit.unit) ((M₁.idHom PUnit.unit).app n PUnit.unit)
      have hid := SimplicialLeftMod.sset_app_eq (idHom_whiskerRight_comp M₁ PUnit.unit PUnit.unit) n
        (PUnit.unit, (M₁.idHom PUnit.unit).app n PUnit.unit)
      have hmi := hom_map_id_app h₂ .tgt n
      exact hmc.symm.trans ((congrArg ((h₂.map .tgt .tgt).app n) hid).trans hmi)
    let descMap (u v : Option O) : (dupObj E x₀).Hom u v ⟶ s.pt.Hom u v :=
      match u, v with
      | some a, some b => h₁.map a b
      | some a, none =>
          (ρ_ (E.Hom a x₀)).inv ≫ (h₁.map a x₀ ⊗ₘ e) ≫ s.pt.compHom (some a) (some x₀) none
      | none, some b =>
          (λ_ (E.Hom x₀ b)).inv ≫ (eInv ⊗ₘ h₁.map x₀ b) ≫ s.pt.compHom none (some x₀) (some b)
      | none, none =>
          (λ_ (E.Hom x₀ x₀)).inv ≫
            (eInv ⊗ₘ ((ρ_ (E.Hom x₀ x₀)).inv ≫ (h₁.map x₀ x₀ ⊗ₘ e) ≫
              s.pt.compHom (some x₀) (some x₀) none)) ≫
            s.pt.compHom none (some x₀) none
    refine
      { map := descMap
        map_id := fun u ↦ SimplicialLeftMod.sset_ext fun n ⟨⟩ ↦ by
          cases u with
          | some a => exact hom_map_id_app h₁ a n
          | none =>
            have hid : (h₁.map x₀ x₀).app n ((E.idHom x₀).app n PUnit.unit) =
                (s.pt.idHom (some x₀)).app n PUnit.unit := hom_map_id_app h₁ x₀ n
            have hl : (s.pt.compHom (some x₀) (some x₀) none).app n
                ((s.pt.idHom (some x₀)).app n PUnit.unit, e.app n PUnit.unit) =
                e.app n PUnit.unit :=
              SimplicialLeftMod.sset_app_eq (idHom_whiskerRight_comp s.pt (some x₀) none) n
                (PUnit.unit, e.app n PUnit.unit)
            change (s.pt.compHom none (some x₀) none).app n
              (eInv.app n PUnit.unit,
                (s.pt.compHom (some x₀) (some x₀) none).app n
                  ((h₁.map x₀ x₀).app n ((E.idHom x₀).app n PUnit.unit), e.app n PUnit.unit)) =
              (s.pt.idHom none).app n PUnit.unit
            rw [hid, hl, hinv_e n]
        map_comp := fun u v w ↦ SimplicialLeftMod.sset_ext fun n ⟨x, y⟩ ↦ by
          have hassoc (p q r t : Option O) (a : (s.pt.Hom p q).obj n) (b : (s.pt.Hom q r).obj n)
              (c : (s.pt.Hom r t).obj n) :
              (s.pt.compHom p r t).app n ((s.pt.compHom p q r).app n (a, b), c) =
                (s.pt.compHom p q t).app n (a, (s.pt.compHom q r t).app n (b, c)) :=
            SimplicialLeftMod.sset_app_eq (compHom_whiskerRight_comp s.pt p q r t) n ((a, b), c)
          have hlid (p q : Option O) (a : (s.pt.Hom p q).obj n) :
              (s.pt.compHom p p q).app n ((s.pt.idHom p).app n PUnit.unit, a) = a :=
            SimplicialLeftMod.sset_app_eq (idHom_whiskerRight_comp s.pt p q) n (PUnit.unit, a)
          have hcancel (r : Option O) (z : (s.pt.Hom (some x₀) r).obj n) :
              (s.pt.compHom (some x₀) none r).app n
                (e.app n PUnit.unit,
                  (s.pt.compHom none (some x₀) r).app n (eInv.app n PUnit.unit, z)) = z := by
            rw [← hassoc (some x₀) none (some x₀) r, he_inv n, hlid]
          let m1 (p q : O) (u : (E.Hom p q).obj n) : (s.pt.Hom (some p) (some q)).obj n :=
            (h₁.map p q).app n u
          have hm1 (p q r : O) (a : (E.Hom p q).obj n) (b : (E.Hom q r).obj n) :
              m1 p r ((E.compHom p q r).app n (a, b)) =
                (s.pt.compHom (some p) (some q) (some r)).app n (m1 p q a, m1 q r b) :=
            hom_map_comp_app h₁ p q r n a b
          rcases u with _ | a <;> rcases v with _ | b <;> rcases w with _ | c
          · let x' : (E.Hom x₀ x₀).obj n := x; let y' : (E.Hom x₀ x₀).obj n := y
            change (s.pt.compHom none (some x₀) none).app n (eInv.app n PUnit.unit,
                (s.pt.compHom (some x₀) (some x₀) none).app n
                  (m1 x₀ x₀ ((E.compHom x₀ x₀ x₀).app n (x', y')), e.app n PUnit.unit)) =
              (s.pt.compHom none none none).app n
                ((s.pt.compHom none (some x₀) none).app n (eInv.app n PUnit.unit,
                  (s.pt.compHom (some x₀) (some x₀) none).app n (m1 x₀ x₀ x', e.app n PUnit.unit)),
                 (s.pt.compHom none (some x₀) none).app n (eInv.app n PUnit.unit,
                  (s.pt.compHom (some x₀) (some x₀) none).app n (m1 x₀ x₀ y', e.app n PUnit.unit)))
            rw [hm1, hassoc, hassoc, hassoc, hcancel]
          · let x' : (E.Hom x₀ x₀).obj n := x; let y' : (E.Hom x₀ c).obj n := y
            change (s.pt.compHom none (some x₀) (some c)).app n (eInv.app n PUnit.unit,
                m1 x₀ c ((E.compHom x₀ x₀ c).app n (x', y'))) =
              (s.pt.compHom none none (some c)).app n
                ((s.pt.compHom none (some x₀) none).app n (eInv.app n PUnit.unit,
                  (s.pt.compHom (some x₀) (some x₀) none).app n (m1 x₀ x₀ x', e.app n PUnit.unit)),
                 (s.pt.compHom none (some x₀) (some c)).app n (eInv.app n PUnit.unit, m1 x₀ c y'))
            rw [hm1, hassoc, hassoc, hcancel]
          · let x' : (E.Hom x₀ b).obj n := x; let y' : (E.Hom b x₀).obj n := y
            change (s.pt.compHom none (some x₀) none).app n (eInv.app n PUnit.unit,
                (s.pt.compHom (some x₀) (some x₀) none).app n
                  (m1 x₀ x₀ ((E.compHom x₀ b x₀).app n (x', y')), e.app n PUnit.unit)) =
              (s.pt.compHom none (some b) none).app n
                ((s.pt.compHom none (some x₀) (some b)).app n (eInv.app n PUnit.unit, m1 x₀ b x'),
                 (s.pt.compHom (some b) (some x₀) none).app n (m1 b x₀ y', e.app n PUnit.unit))
            rw [hm1, hassoc, hassoc]
          · let x' : (E.Hom x₀ b).obj n := x; let y' : (E.Hom b c).obj n := y
            change (s.pt.compHom none (some x₀) (some c)).app n (eInv.app n PUnit.unit,
                m1 x₀ c ((E.compHom x₀ b c).app n (x', y'))) =
              (s.pt.compHom none (some b) (some c)).app n
                ((s.pt.compHom none (some x₀) (some b)).app n (eInv.app n PUnit.unit, m1 x₀ b x'),
                 m1 b c y')
            rw [hm1, hassoc]
          · let x' : (E.Hom a x₀).obj n := x; let y' : (E.Hom x₀ x₀).obj n := y
            change (s.pt.compHom (some a) (some x₀) none).app n
                (m1 a x₀ ((E.compHom a x₀ x₀).app n (x', y')), e.app n PUnit.unit) =
              (s.pt.compHom (some a) none none).app n
                ((s.pt.compHom (some a) (some x₀) none).app n (m1 a x₀ x', e.app n PUnit.unit),
                 (s.pt.compHom none (some x₀) none).app n (eInv.app n PUnit.unit,
                  (s.pt.compHom (some x₀) (some x₀) none).app n (m1 x₀ x₀ y', e.app n PUnit.unit)))
            rw [hm1, hassoc, hassoc, hcancel]
          · let x' : (E.Hom a x₀).obj n := x; let y' : (E.Hom x₀ c).obj n := y
            change m1 a c ((E.compHom a x₀ c).app n (x', y')) =
              (s.pt.compHom (some a) none (some c)).app n
                ((s.pt.compHom (some a) (some x₀) none).app n (m1 a x₀ x', e.app n PUnit.unit),
                 (s.pt.compHom none (some x₀) (some c)).app n (eInv.app n PUnit.unit, m1 x₀ c y'))
            rw [hm1, hassoc, hcancel]
          · let x' : (E.Hom a b).obj n := x; let y' : (E.Hom b x₀).obj n := y
            change (s.pt.compHom (some a) (some x₀) none).app n
                (m1 a x₀ ((E.compHom a b x₀).app n (x', y')), e.app n PUnit.unit) =
              (s.pt.compHom (some a) (some b) none).app n
                (m1 a b x',
                 (s.pt.compHom (some b) (some x₀) none).app n (m1 b x₀ y', e.app n PUnit.unit))
            rw [hm1, hassoc]
          · exact hm1 a b c x y }
  · intro s
    apply (adjG.homEquiv (dupCat M₁) s.pt).injective
    rw [adjG.homEquiv_naturality_right]
    dsimp only [g, hg, adjG, addIsolatedDupToDupObj]
    rw [Equiv.apply_symm_apply]
    let h₁ : E ⟶ (changeObjRight Option.some).obj s.pt := (adjS.homEquiv E s.pt) s.inr
    let h₂ : dupCat M₁ ⟶ (changeObjRight g).obj s.pt := (adjG.homEquiv (dupCat M₁) s.pt) s.inl
    have hagree : h₂.map .src .src = f.map PUnit.unit PUnit.unit ≫ h₁.map x₀ x₀ :=
      hagree_of_cocone s
    refine hom_ext fun a b ↦ SimplicialLeftMod.sset_ext fun n x ↦ ?_
    let i₀ (p q : TwoObj.{u}) : (M₁.dupCat.Hom p q).obj n :=
      (M₁.idHom PUnit.unit).app n PUnit.unit
    have hrid (p q r : TwoObj.{u}) (u : (M₁.dupCat.Hom p q).obj n) :
        (M₁.dupCat.compHom p q r).app n (u, i₀ q r) = u :=
      SimplicialLeftMod.sset_app_eq (whiskerLeft_idHom_comp M₁ PUnit.unit PUnit.unit) n
        (u, PUnit.unit)
    have hlid (p q r : TwoObj.{u}) (u : (M₁.dupCat.Hom q r).obj n) :
        (M₁.dupCat.compHom p q r).app n (i₀ p q, u) = u :=
      SimplicialLeftMod.sset_app_eq (idHom_whiskerRight_comp M₁ PUnit.unit PUnit.unit) n
        (PUnit.unit, u)
    have hm2 (p q r : TwoObj.{u}) (u : (M₁.dupCat.Hom p q).obj n)
        (v : (M₁.dupCat.Hom q r).obj n) :
        (h₂.map p r).app n ((M₁.dupCat.compHom p q r).app n (u, v)) =
          (s.pt.compHom (g p) (g q) (g r)).app n ((h₂.map p q).app n u, (h₂.map q r).app n v) :=
      hom_map_comp_app h₂ p q r n u v
    have ha (u : (M₁.dupCat.Hom .src .src).obj n) :
        (h₂.map .src .src).app n u =
          (h₁.map x₀ x₀).app n ((f.map PUnit.unit PUnit.unit).app n u) :=
      SimplicialLeftMod.sset_app_eq hagree n u
    cases a <;> cases b
    · exact (ha x).symm
    · let x' : (M₁.dupCat.Hom .src .src).obj n := x
      have hmc := hm2 .src .src .tgt x' (i₀ .src .tgt)
      dsimp only [g, twoObjToOption] at hmc
      change (s.pt.compHom (some x₀) (some x₀) none).app n
          ((h₁.map x₀ x₀).app n ((f.map PUnit.unit PUnit.unit).app n x'),
            (h₂.map .src .tgt).app n (i₀ .src .tgt)) =
        (h₂.map .src .tgt).app n x'
      exact (congrArg (fun z : (s.pt.Hom (some x₀) (some x₀)).obj n ↦
          (s.pt.compHom (some x₀) (some x₀) none).app n
            (z, (h₂.map .src .tgt).app n (i₀ .src .tgt)))
        (ha x').symm).trans (hmc.symm.trans
          (congrArg ((h₂.map .src .tgt).app n) (hrid .src .src .tgt x')))
    · let x' : (M₁.dupCat.Hom .src .src).obj n := x
      have hmc := hm2 .tgt .src .src (i₀ .tgt .src) x'
      dsimp only [g, twoObjToOption] at hmc
      change (s.pt.compHom none (some x₀) (some x₀)).app n
          ((h₂.map .tgt .src).app n (i₀ .tgt .src),
            (h₁.map x₀ x₀).app n ((f.map PUnit.unit PUnit.unit).app n x')) =
        (h₂.map .tgt .src).app n x'
      exact (congrArg (fun z : (s.pt.Hom (some x₀) (some x₀)).obj n ↦
          (s.pt.compHom none (some x₀) (some x₀)).app n
            ((h₂.map .tgt .src).app n (i₀ .tgt .src), z))
        (ha x').symm).trans (hmc.symm.trans
          (congrArg ((h₂.map .tgt .src).app n) (hlid .tgt .src .src x')))
    · let x' : (M₁.dupCat.Hom .src .src).obj n := x
      have hmc1 := hm2 .src .src .tgt x' (i₀ .src .tgt)
      have hmc2 := hm2 .tgt .src .tgt (i₀ .tgt .src) x'
      dsimp only [g, twoObjToOption] at hmc1 hmc2
      change (s.pt.compHom none (some x₀) none).app n
          ((h₂.map .tgt .src).app n (i₀ .tgt .src),
            (s.pt.compHom (some x₀) (some x₀) none).app n
              ((h₁.map x₀ x₀).app n ((f.map PUnit.unit PUnit.unit).app n x'),
                (h₂.map .src .tgt).app n (i₀ .src .tgt))) =
        (h₂.map .tgt .tgt).app n x'
      have hinner : (s.pt.compHom (some x₀) (some x₀) none).app n
            ((h₁.map x₀ x₀).app n ((f.map PUnit.unit PUnit.unit).app n x'),
              (h₂.map .src .tgt).app n (i₀ .src .tgt)) =
          (h₂.map .src .tgt).app n x' :=
        (congrArg (fun z : (s.pt.Hom (some x₀) (some x₀)).obj n ↦
            (s.pt.compHom (some x₀) (some x₀) none).app n
              (z, (h₂.map .src .tgt).app n (i₀ .src .tgt)))
          (ha x').symm).trans (hmc1.symm.trans
            (congrArg ((h₂.map .src .tgt).app n) (hrid .src .src .tgt x')))
      exact (congrArg (fun z : (s.pt.Hom (some x₀) none).obj n ↦
          (s.pt.compHom none (some x₀) none).app n ((h₂.map .tgt .src).app n (i₀ .tgt .src), z))
        hinner).trans (hmc2.symm.trans
          (congrArg ((h₂.map .tgt .tgt).app n) (hlid .tgt .src .tgt x')))
  · intro s
    apply (adjS.homEquiv E s.pt).injective
    rw [adjS.homEquiv_naturality_right]
    dsimp only [adjS, addIsolatedSomeToDupObj]
    rw [Equiv.apply_symm_apply]
    refine hom_ext fun a b ↦ Category.id_comp _
  · intro s m hm₁ hm₂
    have hm1' : (addIsolatedAdj g hg).homEquiv (dupCat M₁) s.pt
        (addIsolatedDupToDupObj x₀ f ≫ m) = (adjG.homEquiv (dupCat M₁) s.pt) s.inl :=
      congrArg (adjG.homEquiv (dupCat M₁) s.pt) hm₁
    have hm2' : (adjS.homEquiv E s.pt) (addIsolatedSomeToDupObj E x₀ ≫ m) =
        (adjS.homEquiv E s.pt) s.inr :=
      congrArg (adjS.homEquiv E s.pt) hm₂
    rw [adjG.homEquiv_naturality_right] at hm1'
    dsimp only [g, hg, adjG, addIsolatedDupToDupObj] at hm1'
    rw [Equiv.apply_symm_apply] at hm1'
    rw [adjS.homEquiv_naturality_right] at hm2'
    dsimp only [adjS, addIsolatedSomeToDupObj] at hm2'
    rw [Equiv.apply_symm_apply] at hm2'
    have hm_some : ∀ a b : O, m.map (some a) (some b) =
        ((adjS.homEquiv E s.pt) s.inr).map a b := fun a b ↦
      (Category.id_comp _).symm.trans
        (congrArg (fun φ : E ⟶ (changeObjRight Option.some).obj s.pt ↦ φ.map a b) hm2')
    have hm_e : ∀ n : SimplexCategoryᵒᵖ,
        (m.map (some x₀) none).app n ((E.idHom x₀).app n PUnit.unit) =
          (((adjG.homEquiv (dupCat M₁) s.pt) s.inl).map .src .tgt).app n
            ((M₁.idHom PUnit.unit).app n PUnit.unit) := fun n ↦ by
      have h1 := SimplicialLeftMod.sset_app_eq
        (congrArg (fun φ : dupCat M₁ ⟶ (changeObjRight g).obj s.pt ↦ φ.map .src .tgt) hm1') n
        ((M₁.idHom PUnit.unit).app n PUnit.unit)
      have h2 := hom_map_id_app f PUnit.unit n
      exact (congrArg ((m.map (some x₀) none).app n) h2.symm).trans h1
    have hm_eInv : ∀ n : SimplexCategoryᵒᵖ,
        (m.map none (some x₀)).app n ((E.idHom x₀).app n PUnit.unit) =
          (((adjG.homEquiv (dupCat M₁) s.pt) s.inl).map .tgt .src).app n
            ((M₁.idHom PUnit.unit).app n PUnit.unit) := fun n ↦ by
      have h1 := SimplicialLeftMod.sset_app_eq
        (congrArg (fun φ : dupCat M₁ ⟶ (changeObjRight g).obj s.pt ↦ φ.map .tgt .src) hm1') n
        ((M₁.idHom PUnit.unit).app n PUnit.unit)
      have h2 := hom_map_id_app f PUnit.unit n
      exact (congrArg ((m.map none (some x₀)).app n) h2.symm).trans h1
    refine hom_ext fun u v ↦ SimplicialLeftMod.sset_ext fun n x ↦ ?_
    cases u with
    | some a =>
      cases v with
      | some b => exact SimplicialLeftMod.sset_app_eq (hm_some a b) n x
      | none =>
        have hrid := SimplicialLeftMod.sset_app_eq (whiskerLeft_idHom_comp E a x₀) n (x, PUnit.unit)
        have hmc := hom_map_comp_app m (some a) (some x₀) none n x
          ((E.idHom x₀).app n PUnit.unit)
        have hms := SimplicialLeftMod.sset_app_eq (hm_some a x₀) n x
        exact ((congrArg ((m.map (some a) none).app n) hrid.symm).trans hmc).trans
          (congrArg ((s.pt.compHom (some a) (some x₀) none).app n) (Prod.ext hms (hm_e n)))
    | none =>
      cases v with
      | some b =>
        have hlid := SimplicialLeftMod.sset_app_eq (idHom_whiskerRight_comp E x₀ b) n
          (PUnit.unit, x)
        have hmc := hom_map_comp_app m none (some x₀) (some b) n
          ((E.idHom x₀).app n PUnit.unit) x
        have hms := SimplicialLeftMod.sset_app_eq (hm_some x₀ b) n x
        exact ((congrArg ((m.map none (some b)).app n) hlid.symm).trans hmc).trans
          (congrArg ((s.pt.compHom none (some x₀) (some b)).app n) (Prod.ext (hm_eInv n) hms))
      | none =>
        have hlid := SimplicialLeftMod.sset_app_eq (idHom_whiskerRight_comp E x₀ x₀) n
          (PUnit.unit, x)
        have hrid := SimplicialLeftMod.sset_app_eq (whiskerLeft_idHom_comp E x₀ x₀) n
          (x, PUnit.unit)
        have hmc1 := hom_map_comp_app m none (some x₀) none n ((E.idHom x₀).app n PUnit.unit) x
        have hmc2 := hom_map_comp_app m (some x₀) (some x₀) none n x
          ((E.idHom x₀).app n PUnit.unit)
        have hms := SimplicialLeftMod.sset_app_eq (hm_some x₀ x₀) n x
        refine ((congrArg ((m.map none none).app n) hlid.symm).trans hmc1).trans ?_
        have hmid : (m.map (some x₀) none).app n x =
            (s.pt.compHom (some x₀) (some x₀) none).app n
              ((((adjS.homEquiv E s.pt) s.inr).map x₀ x₀).app n x,
                (((adjG.homEquiv (dupCat M₁) s.pt) s.inl).map .src .tgt).app n
                  ((M₁.idHom PUnit.unit).app n PUnit.unit)) :=
          ((congrArg ((m.map (some x₀) none).app n) hrid.symm).trans hmc2).trans
            (congrArg ((s.pt.compHom (some x₀) (some x₀) none).app n) (Prod.ext hms (hm_e n)))
        exact congrArg ((s.pt.compHom none (some x₀) none).app n) (Prod.ext (hm_eInv n) hmid)

end DupObj

end

end CategoryTheory.EnrichedCat
