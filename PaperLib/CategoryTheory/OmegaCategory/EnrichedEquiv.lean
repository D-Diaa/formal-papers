module

public import PaperLib.CategoryTheory.OmegaCategory.EnrichedConstruction

/-!
# Street's Primary Enrichment Equivalence for $\omega^+$-Categories

This module assembles the unit and counit natural isomorphisms for the constructions of
`PaperLib.CategoryTheory.OmegaCategory.EnrichedConstruction`, establishes Street's primary
categorical equivalence between small categories enriched over `CategoryTheory.OmegaPlusCat` and
small single-sorted $\omega^+$-categories, and provides general descent combinators for full and
faithful subcategory restrictions:
1. **Counit and Unit Natural Isomorphisms and Primary Equivalence**:
   `CategoryTheory.enrichedOmegaPlusCounitIso`, `CategoryTheory.enrichedOmegaPlusUnitIso`, and
   `CategoryTheory.enrichedOmegaPlusEquivOmegaPlus` establishing
   `EnrichedCat.{u, u + 1, u} OmegaPlusCat.{u} ≌ OmegaPlusCat.{u}`.
2. **Full-and-Faithful Restriction Descent Combinators**:
   `CategoryTheory.descendRestrictedCounitIso` and `CategoryTheory.descendRestrictedUnitIso`
   descending the counit and unit natural isomorphisms along full and faithful subcategory
   inclusions equipped with explicit hom-retractions, together with component evaluation lemmas for
   downstream cellular and finite-dimensional restrictions.
3. **Non-Vacuity Witness**:
   `CategoryTheory.exists_nontrivial_enrichedOmegaPlusEquivOmegaPlus` witnessing the primary
   enrichment equivalence on a nontrivial non-cellular $\omega^+$-category whose associated
   enriched category has distinct objects, nontrivial hom-objects, and a non-identity enriched
   endofunctor.

## Main declarations

- `CategoryTheory.enrichedOmegaPlusCounitInvFn`, `CategoryTheory.enrichedOmegaPlusCounitIso`
- `CategoryTheory.enrichedOmegaPlusUnitHom`, `CategoryTheory.enrichedOmegaPlusUnitInvMap`,
  `CategoryTheory.enrichedOmegaPlusUnitInv`, `CategoryTheory.enrichedOmegaPlusUnitIso`
- `CategoryTheory.enrichedOmegaPlusEquivOmegaPlus`
- `CategoryTheory.descendRestrictedCounitIso`, `CategoryTheory.descendRestrictedUnitIso`
- `CategoryTheory.exists_nontrivial_enrichedOmegaPlusEquivOmegaPlus`
-/

@[expose] public section

section OmegaPlusEquivalence

namespace CategoryTheory

open MonoidalCategory

universe u

/-- Inverse counit map $X \to \Sigma(\mathcal{E}(X))$ sending `x` to $(s_0(x), t_0(x), x)$. -/
def enrichedOmegaPlusCounitInvFn (X : OmegaPlusCat.{u}) (x : X) :
    EnrichedOmegaSigma (OmegaPlusCat.ZeroCellObj X) :=
  ⟨⟨X.str.src 0 x, (X.str.level 0).isZeroCell_src x⟩,
   ⟨X.str.tgt 0 x, (X.str.level 0).isZeroCell_tgt x⟩,
   ⟨x, rfl, rfl⟩⟩

/-- Unfolding equation for `CategoryTheory.enrichedOmegaPlusCounitInvFn`. -/
lemma enrichedOmegaPlusCounitInvFn_def (X : OmegaPlusCat.{u}) (x : X) :
    enrichedOmegaPlusCounitInvFn X x =
      ⟨⟨X.str.src 0 x, (X.str.level 0).isZeroCell_src x⟩,
       ⟨X.str.tgt 0 x, (X.str.level 0).isZeroCell_tgt x⟩,
       ⟨x, rfl, rfl⟩⟩ := rfl

/-- Underlying source $0$-cell of `enrichedOmegaPlusCounitInvFn X x`. -/
@[simp, grind =]
lemma enrichedOmegaPlusCounitInvFn_dom_val (X : OmegaPlusCat.{u}) (x : X) :
    (enrichedOmegaPlusCounitInvFn X x).dom.val = X.str.src 0 x := rfl

/-- Underlying target $0$-cell of `enrichedOmegaPlusCounitInvFn X x`. -/
@[simp, grind =]
lemma enrichedOmegaPlusCounitInvFn_cod_val (X : OmegaPlusCat.{u}) (x : X) :
    (enrichedOmegaPlusCounitInvFn X x).cod.val = X.str.tgt 0 x := rfl

/-- Underlying cell of `enrichedOmegaPlusCounitInvFn X x`. -/
@[simp, grind =]
lemma enrichedOmegaPlusCounitInvFn_cell_val (X : OmegaPlusCat.{u}) (x : X) :
    (enrichedOmegaPlusCounitInvFn X x).cell.val = x := rfl

private lemma enrichedOmegaPlusCounitInvFn_homFn (X : OmegaPlusCat.{u})
    (a : EnrichedOmegaSigma (OmegaPlusCat.ZeroCellObj X)) :
    enrichedOmegaPlusCounitInvFn X a.cell.val = a := by
  rcases a with ⟨u, v, ⟨xval, hs, ht⟩⟩
  dsimp [enrichedOmegaPlusCounitInvFn]
  set u' : OmegaPlusCat.ZeroCellObj X :=
    ⟨X.str.src 0 xval, (X.str.level 0).isZeroCell_src xval⟩
  set v' : OmegaPlusCat.ZeroCellObj X :=
    ⟨X.str.tgt 0 xval, (X.str.level 0).isZeroCell_tgt xval⟩
  have hu : u' = u := OmegaPlusCat.ZeroCellObj.ext hs
  have hv : v' = v := OmegaPlusCat.ZeroCellObj.ext ht
  subst hu hv; rfl

private lemma isOmegaPlusFunctor_enrichedOmegaPlusCounitHomFn (X : OmegaPlusCat.{u}) :
    IsOmegaPlusFunctor (StreetOmegaPlusCat.ofEnriched (OmegaPlusCat.ZeroCellObj X)) X.str
      (fun a ↦ a.cell.val) := by
  rw [isOmegaPlusFunctor_iff]
  intro k
  match k with
  | 0 =>
    rw [isStreetOneFunctor_iff]
    refine ⟨fun ⟨_, _, x⟩ ↦ x.src_eq.symm, fun ⟨_, _, x⟩ ↦ x.tgt_eq.symm,
      fun ⟨v', _, y⟩ ⟨_, v, x⟩ h ↦ ?_⟩
    cases EnrichedOmegaSigma.idCell_inj h
    exact ⟨y.src_eq.trans x.tgt_eq.symm, rfl⟩
  | _ + 1 =>
    rw [isStreetOneFunctor_iff]
    refine ⟨fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl, fun ⟨u₁, v₁, _⟩ ⟨u₂, v₂, _⟩ h ↦ ?_⟩
    cases (congrArg EnrichedOmegaSigma.dom h : u₁ = u₂)
    cases (congrArg EnrichedOmegaSigma.cod h : v₁ = v₂)
    exact ⟨congrArg OmegaPlusCat.HomSubCarrier.val (StreetOneCat.ofEnrichedSucc_cell_eq h), rfl⟩

/-- Counit natural isomorphism
$\mathcal{E} \⋙ \Sigma \cong \mathbf{1}_{\omega^+\text{-}\mathbf{Cat}}$. -/
def enrichedOmegaPlusCounitIso :
    omegaPlusToEnrichedOmegaPlus.{u} ⋙ enrichedOmegaPlusToOmegaPlus.{u} ≅
      𝟭 OmegaPlusCat.{u} :=
  NatIso.ofComponents
    (fun X ↦ (OmegaPlusCat.isoOfBijective
      (X := X) (Y := OmegaPlusCat.ofEnriched (OmegaPlusCat.ZeroCellObj X))
      (enrichedOmegaPlusCounitInvFn X)
      (OmegaPlusCat.Hom.mk' (fun a ↦ a.cell.val)
        (by exact isOmegaPlusFunctor_enrichedOmegaPlusCounitHomFn X))
      (fun _ ↦ rfl) (by exact enrichedOmegaPlusCounitInvFn_homFn X)).symm)
    (fun _ ↦ OmegaPlusCat.Hom.ext_fn (funext fun ⟨_, _, _⟩ ↦ rfl))

/-- Unfolding equation for `CategoryTheory.enrichedOmegaPlusCounitIso`. -/
lemma enrichedOmegaPlusCounitIso_def :
    enrichedOmegaPlusCounitIso.{u} =
      NatIso.ofComponents (fun X ↦ enrichedOmegaPlusCounitIso.app X)
        (fun {_ _} f ↦ enrichedOmegaPlusCounitIso.hom.naturality f) := rfl

/-- Evaluation of the forward component of `enrichedOmegaPlusCounitIso` on a triple `a`. -/
@[simp, grind =]
lemma enrichedOmegaPlusCounitIso_hom_app_fn (X : OmegaPlusCat.{u})
    (a : EnrichedOmegaSigma (OmegaPlusCat.ZeroCellObj X)) :
    (enrichedOmegaPlusCounitIso.hom.app X).fn a = a.cell.val := rfl

/-- Evaluation of the inverse component of `enrichedOmegaPlusCounitIso` on a cell `x`. -/
@[simp, grind =]
lemma enrichedOmegaPlusCounitIso_inv_app_fn (X : OmegaPlusCat.{u}) (x : X) :
    (enrichedOmegaPlusCounitIso.inv.app X).fn x = enrichedOmegaPlusCounitInvFn X x := rfl

private lemma enrichedOmegaPlusUnit_zeroCell_eq {C : Type u} [EnrichedCategory OmegaPlusCat.{u} C]
    (a : OmegaPlusCat.ZeroCellObj (OmegaPlusCat.ofEnriched C)) :
    (⟨EnrichedOmegaSigma.idCell a.val.dom, rfl⟩ :
      OmegaPlusCat.ZeroCellObj (OmegaPlusCat.ofEnriched C)) = a := by
  rcases a with ⟨⟨u, v, x⟩, hz⟩
  have hz' : EnrichedOmegaSigma.idCell u = ⟨u, v, x⟩ := hz
  cases (congrArg EnrichedOmegaSigma.cod hz' : u = v)
  cases EnrichedOmegaSigma.eq_idElem_of_idCell_eq hz'
  rfl

/-- Forward unit `EnrichedFunctor` $C \to \mathcal{E}(\Sigma(C))$. -/
def enrichedOmegaPlusUnitHom (C : Type u) [EnrichedCategory OmegaPlusCat.{u} C] :
    EnrichedFunctor OmegaPlusCat.{u} C
      (OmegaPlusCat.ZeroCellObj (OmegaPlusCat.ofEnriched C)) where
  obj u := ⟨EnrichedOmegaSigma.idCell u, rfl⟩
  map u v := OmegaPlusCat.Hom.mk' (fun x ↦ ⟨⟨u, v, x⟩, rfl, rfl⟩)
    ((isOmegaPlusFunctor_iff (u ⟶[OmegaPlusCat.{u}] v).str _ _).mpr fun _ ↦
      (isStreetOneFunctor_iff _ _ _).mpr
        ⟨fun _ ↦ OmegaPlusCat.HomSubCarrier.ext rfl,
         fun _ ↦ OmegaPlusCat.HomSubCarrier.ext rfl,
         fun _ _ h ↦ ⟨OmegaPlusCat.HomSubCarrier.ext (EnrichedOmegaSigma.mk_eq_same h),
           OmegaPlusCat.HomSubCarrier.ext rfl⟩⟩)
  map_id _ := OmegaPlusCat.Hom.ext_fn (funext fun _ ↦ OmegaPlusCat.HomSubCarrier.ext rfl)
  map_comp _ _ _ := OmegaPlusCat.Hom.ext_fn (funext fun ⟨_, _⟩ ↦
    OmegaPlusCat.HomSubCarrier.ext rfl)

/-- Unfolding equation for `CategoryTheory.enrichedOmegaPlusUnitHom`. -/
lemma enrichedOmegaPlusUnitHom_def (C : Type u) [EnrichedCategory OmegaPlusCat.{u} C] :
    enrichedOmegaPlusUnitHom C =
      { obj := fun u ↦ ⟨EnrichedOmegaSigma.idCell u, rfl⟩
        map := (enrichedOmegaPlusUnitHom C).map
        map_id := (enrichedOmegaPlusUnitHom C).map_id
        map_comp := (enrichedOmegaPlusUnitHom C).map_comp } := rfl

/-- Object action of `enrichedOmegaPlusUnitHom C` as a bundled `ZeroCellObj`. -/
lemma enrichedOmegaPlusUnitHom_obj (C : Type u) [EnrichedCategory OmegaPlusCat.{u} C] (u : C) :
    (enrichedOmegaPlusUnitHom C).obj u = ⟨EnrichedOmegaSigma.idCell u, rfl⟩ := rfl

/-- Underlying $0$-cell value of `(enrichedOmegaPlusUnitHom C).obj u`. -/
@[simp, grind =]
lemma enrichedOmegaPlusUnitHom_obj_val (C : Type u) [EnrichedCategory OmegaPlusCat.{u} C] (u : C) :
    ((enrichedOmegaPlusUnitHom C).obj u).val = EnrichedOmegaSigma.idCell u := rfl

/-- Underlying hom-cell value of `(enrichedOmegaPlusUnitHom C).map u v` on `x`. -/
@[simp, grind =]
lemma enrichedOmegaPlusUnitHom_map_fn_val (C : Type u) [EnrichedCategory OmegaPlusCat.{u} C]
    (u v : C) (x : u ⟶[OmegaPlusCat.{u}] v) :
    (((enrichedOmegaPlusUnitHom C).map u v).fn x).val = ⟨u, v, x⟩ := rfl

/-- Inverse hom-object map $\mathcal{E}(\Sigma(C))(a, b) \to C(a_0, b_0)$ extracting the fiberwise
cell transported along source and target object equalities. -/
def enrichedOmegaPlusUnitInvMap {C : Type u} [EnrichedCategory OmegaPlusCat.{u} C]
    (a b : OmegaPlusCat.ZeroCellObj (OmegaPlusCat.ofEnriched C))
    (z : OmegaPlusCat.HomSubCarrier (OmegaPlusCat.ofEnriched C) a b) :
    (a.val.dom ⟶[OmegaPlusCat.{u}] b.val.dom) :=
  (eqToHom (congrArg₂ (fun x y : C ↦ (x ⟶[OmegaPlusCat.{u}] y))
    (congrArg EnrichedOmegaSigma.dom (a₁ := EnrichedOmegaSigma.idCell z.val.dom)
      (a₂ := a.val) z.src_eq)
    (congrArg EnrichedOmegaSigma.dom (a₁ := EnrichedOmegaSigma.idCell z.val.cod)
      (a₂ := b.val) z.tgt_eq))).fn z.val.cell

/-- Unfolding equation for `CategoryTheory.enrichedOmegaPlusUnitInvMap`. -/
lemma enrichedOmegaPlusUnitInvMap_def {C : Type u} [EnrichedCategory OmegaPlusCat.{u} C]
    (a b : OmegaPlusCat.ZeroCellObj (OmegaPlusCat.ofEnriched C))
    (z : OmegaPlusCat.HomSubCarrier (OmegaPlusCat.ofEnriched C) a b) :
    enrichedOmegaPlusUnitInvMap a b z =
      (eqToHom (congrArg₂ (fun x y : C ↦ (x ⟶[OmegaPlusCat.{u}] y))
        (congrArg EnrichedOmegaSigma.dom (a₁ := EnrichedOmegaSigma.idCell z.val.dom)
          (a₂ := a.val) z.src_eq)
        (congrArg EnrichedOmegaSigma.dom (a₁ := EnrichedOmegaSigma.idCell z.val.cod)
          (a₂ := b.val) z.tgt_eq))).fn z.val.cell := rfl

/-- Evaluation of `enrichedOmegaPlusUnitInvMap` on a canonical fiber triple `⟨u, v, x⟩`. -/
@[simp, grind =]
lemma enrichedOmegaPlusUnitInvMap_idCell {C : Type u} [EnrichedCategory OmegaPlusCat.{u} C]
    (u v : C) (x : u ⟶[OmegaPlusCat.{u}] v) :
    enrichedOmegaPlusUnitInvMap ⟨EnrichedOmegaSigma.idCell u, rfl⟩
      ⟨EnrichedOmegaSigma.idCell v, rfl⟩ ⟨⟨u, v, x⟩, rfl, rfl⟩ = x := rfl

private lemma isOmegaPlusFunctor_enrichedOmegaPlusUnitInvMap {C : Type u}
    [EnrichedCategory OmegaPlusCat.{u} C]
    (a b : OmegaPlusCat.ZeroCellObj (OmegaPlusCat.ofEnriched C)) :
    IsOmegaPlusFunctor (OmegaPlusCat.homSub (OmegaPlusCat.ofEnriched C) a b)
      (a.val.dom ⟶[OmegaPlusCat.{u}] b.val.dom).str (enrichedOmegaPlusUnitInvMap a b) := by
  rw [← enrichedOmegaPlusUnit_zeroCell_eq a, ← enrichedOmegaPlusUnit_zeroCell_eq b]
  set u := a.val.dom; set v := b.val.dom
  rw [isOmegaPlusFunctor_iff]
  intro _
  rw [isStreetOneFunctor_iff]
  refine ⟨fun ⟨⟨u', v', _⟩, hs, ht⟩ ↦ ?_, fun ⟨⟨u', v', _⟩, hs, ht⟩ ↦ ?_,
    fun ⟨⟨u₁, v₁, _⟩, hs₁, ht₁⟩ ⟨⟨u₂, v₂, _⟩, hs₂, ht₂⟩ h ↦ ?_⟩
  · cases (congrArg EnrichedOmegaSigma.dom hs : u' = u)
    cases (congrArg EnrichedOmegaSigma.dom ht : v' = v); rfl
  · cases (congrArg EnrichedOmegaSigma.dom hs : u' = u)
    cases (congrArg EnrichedOmegaSigma.dom ht : v' = v); rfl
  · cases (congrArg EnrichedOmegaSigma.dom hs₁ : u₁ = u)
    cases (congrArg EnrichedOmegaSigma.dom ht₁ : v₁ = v)
    cases (congrArg EnrichedOmegaSigma.dom hs₂ : u₂ = u)
    cases (congrArg EnrichedOmegaSigma.dom ht₂ : v₂ = v)
    exact ⟨StreetOneCat.ofEnrichedSucc_cell_eq (congrArg OmegaPlusCat.HomSubCarrier.val h), rfl⟩

/-- Inverse unit `EnrichedFunctor` $\mathcal{E}(\Sigma(C)) \to C$. -/
def enrichedOmegaPlusUnitInv (C : Type u) [EnrichedCategory OmegaPlusCat.{u} C] :
    EnrichedFunctor OmegaPlusCat.{u}
      (OmegaPlusCat.ZeroCellObj (OmegaPlusCat.ofEnriched C)) C where
  obj a := a.val.dom
  map a b := OmegaPlusCat.Hom.mk' (enrichedOmegaPlusUnitInvMap a b)
    (by exact isOmegaPlusFunctor_enrichedOmegaPlusUnitInvMap a b)
  map_id a := by
    rw [← enrichedOmegaPlusUnit_zeroCell_eq a]
    exact OmegaPlusCat.Hom.ext_fn (funext fun _ ↦ rfl)
  map_comp a b c := by
    rw [← enrichedOmegaPlusUnit_zeroCell_eq a, ← enrichedOmegaPlusUnit_zeroCell_eq b,
      ← enrichedOmegaPlusUnit_zeroCell_eq c]
    refine OmegaPlusCat.Hom.ext_fn (funext fun ⟨z₁, z₂⟩ ↦ ?_)
    rcases z₁ with ⟨⟨u₁, v₁, _⟩, hs₁, ht₁⟩
    rcases z₂ with ⟨⟨v₂, w₂, _⟩, hs₂, ht₂⟩
    cases (congrArg EnrichedOmegaSigma.dom hs₁ : u₁ = a.val.dom)
    cases (congrArg EnrichedOmegaSigma.dom ht₁ : v₁ = b.val.dom)
    cases (congrArg EnrichedOmegaSigma.dom hs₂ : v₂ = b.val.dom)
    cases (congrArg EnrichedOmegaSigma.dom ht₂ : w₂ = c.val.dom)
    rfl

/-- Unfolding equation for `CategoryTheory.enrichedOmegaPlusUnitInv`. -/
lemma enrichedOmegaPlusUnitInv_def (C : Type u) [EnrichedCategory OmegaPlusCat.{u} C] :
    enrichedOmegaPlusUnitInv C =
      { obj := fun a ↦ a.val.dom
        map := (enrichedOmegaPlusUnitInv C).map
        map_id := (enrichedOmegaPlusUnitInv C).map_id
        map_comp := (enrichedOmegaPlusUnitInv C).map_comp } := rfl

/-- Object action of `enrichedOmegaPlusUnitInv C`. -/
@[simp, grind =]
lemma enrichedOmegaPlusUnitInv_obj (C : Type u) [EnrichedCategory OmegaPlusCat.{u} C]
    (a : OmegaPlusCat.ZeroCellObj (OmegaPlusCat.ofEnriched C)) :
    (enrichedOmegaPlusUnitInv C).obj a = a.val.dom := rfl

/-- Underlying hom-object action of `(enrichedOmegaPlusUnitInv C).map a b`. -/
@[simp, grind =]
lemma enrichedOmegaPlusUnitInv_map_fn (C : Type u) [EnrichedCategory OmegaPlusCat.{u} C]
    (a b : OmegaPlusCat.ZeroCellObj (OmegaPlusCat.ofEnriched C))
    (z : OmegaPlusCat.HomSubCarrier (OmegaPlusCat.ofEnriched C) a b) :
    ((enrichedOmegaPlusUnitInv C).map a b).fn z = enrichedOmegaPlusUnitInvMap a b z := rfl

private lemma eqToHom_homSubObj_fn_val {Y : OmegaPlusCat.{u}}
    {a₁ b₁ a₂ b₂ : OmegaPlusCat.ZeroCellObj Y}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (z : OmegaPlusCat.HomSubCarrier Y a₁ b₁) :
    ((eqToHom (congrArg₂ (OmegaPlusCat.homSubObj Y) ha hb)).fn z).val = z.val := by
  subst ha hb; rfl

private lemma enrichedOmegaPlusUnit_inv_hom_val {C : Type u} [EnrichedCategory OmegaPlusCat.{u} C]
    (a b : OmegaPlusCat.ZeroCellObj (OmegaPlusCat.ofEnriched C)) :
    ∀ z : OmegaPlusCat.HomSubCarrier (OmegaPlusCat.ofEnriched C) a b,
      (((enrichedOmegaPlusUnitHom C).map a.val.dom b.val.dom).fn
        (enrichedOmegaPlusUnitInvMap a b z)).val = z.val := by
  rw [← enrichedOmegaPlusUnit_zeroCell_eq a, ← enrichedOmegaPlusUnit_zeroCell_eq b]
  rintro ⟨⟨u', v', _⟩, hs, ht⟩
  cases (congrArg EnrichedOmegaSigma.dom hs : u' = a.val.dom)
  cases (congrArg EnrichedOmegaSigma.dom ht : v' = b.val.dom)
  rfl

/-- Unit natural isomorphism $\mathbf{1}_{(\omega^+\text{-}\mathbf{Cat})\text{-}\mathbf{Cat}} \cong
\Sigma \⋙ \mathcal{E}$. -/
def enrichedOmegaPlusUnitIso :
    𝟭 (EnrichedCat.{u, u + 1, u} OmegaPlusCat.{u}) ≅
      enrichedOmegaPlusToOmegaPlus.{u} ⋙ omegaPlusToEnrichedOmegaPlus.{u} :=
  NatIso.ofComponents
    (fun A ↦
      { hom := enrichedOmegaPlusUnitHom A
        inv := enrichedOmegaPlusUnitInv A
        hom_inv_id := EnrichedFunctor.ext OmegaPlusCat.{u} (fun _ ↦ rfl)
          (fun _ _ ↦ OmegaPlusCat.Hom.ext_fn rfl)
        inv_hom_id := by
          have h_obj := enrichedOmegaPlusUnit_zeroCell_eq (C := A)
          exact EnrichedFunctor.ext OmegaPlusCat.{u} h_obj (fun a b ↦
            OmegaPlusCat.Hom.ext_fn (funext fun z ↦ OmegaPlusCat.HomSubCarrier.ext
              ((eqToHom_homSubObj_fn_val (h_obj a) (h_obj b) _).trans
                (enrichedOmegaPlusUnit_inv_hom_val a b z)))) })
    (fun {A B} f ↦ by
      have h_obj : ∀ u : A,
          ((𝟭 _).map f ≫ enrichedOmegaPlusUnitHom B).obj u =
            (enrichedOmegaPlusUnitHom A ≫
              (enrichedOmegaPlusToOmegaPlus ⋙ omegaPlusToEnrichedOmegaPlus).map f).obj u :=
        fun u ↦ OmegaPlusCat.ZeroCellObj.ext (EnrichedOmegaSigma.mk_eq_same
          (congrFun (congrArg OmegaPlusCat.Hom.fn (f.map_id u)) PUnit.unit).symm)
      exact EnrichedFunctor.ext OmegaPlusCat.{u} h_obj
        (fun u v ↦ OmegaPlusCat.Hom.ext_fn (funext fun _ ↦
          OmegaPlusCat.HomSubCarrier.ext (eqToHom_homSubObj_fn_val (h_obj u) (h_obj v) _))))

/-- Unfolding equation for `CategoryTheory.enrichedOmegaPlusUnitIso`. -/
lemma enrichedOmegaPlusUnitIso_def :
    enrichedOmegaPlusUnitIso.{u} =
      NatIso.ofComponents (fun A ↦ enrichedOmegaPlusUnitIso.app A)
        (fun {_ _} f ↦ enrichedOmegaPlusUnitIso.hom.naturality f) := rfl

/-- Forward component of `enrichedOmegaPlusUnitIso` at an enriched category `A`. -/
@[simp, grind =]
lemma enrichedOmegaPlusUnitIso_hom_app (A : EnrichedCat.{u, u + 1, u} OmegaPlusCat.{u}) :
    enrichedOmegaPlusUnitIso.hom.app A = enrichedOmegaPlusUnitHom A := rfl

/-- Inverse component of `enrichedOmegaPlusUnitIso` at an enriched category `A`. -/
@[simp, grind =]
lemma enrichedOmegaPlusUnitIso_inv_app (A : EnrichedCat.{u, u + 1, u} OmegaPlusCat.{u}) :
    enrichedOmegaPlusUnitIso.inv.app A = enrichedOmegaPlusUnitInv A := rfl

/-- Street's primary enrichment equivalence
$(\omega^+\text{-}\mathbf{Cat})\text{-}\mathbf{Cat} \simeq \omega^+\text{-}\mathbf{Cat}$. -/
def enrichedOmegaPlusEquivOmegaPlus :
    EnrichedCat.{u, u + 1, u} OmegaPlusCat.{u} ≌ OmegaPlusCat.{u} where
  functor := enrichedOmegaPlusToOmegaPlus
  inverse := omegaPlusToEnrichedOmegaPlus
  unitIso := enrichedOmegaPlusUnitIso
  counitIso := enrichedOmegaPlusCounitIso
  functor_unitIso_comp _ := OmegaPlusCat.Hom.ext_fn (funext fun ⟨_, _, _⟩ ↦ rfl)

/-- Unfolding equation for `CategoryTheory.enrichedOmegaPlusEquivOmegaPlus`. -/
lemma enrichedOmegaPlusEquivOmegaPlus_def :
    enrichedOmegaPlusEquivOmegaPlus.{u} =
      { functor := enrichedOmegaPlusToOmegaPlus
        inverse := omegaPlusToEnrichedOmegaPlus
        unitIso := enrichedOmegaPlusUnitIso
        counitIso := enrichedOmegaPlusCounitIso
        functor_unitIso_comp := enrichedOmegaPlusEquivOmegaPlus.functor_unitIso_comp } := rfl

/-- Forward functor of `enrichedOmegaPlusEquivOmegaPlus`. -/
@[simp, grind =]
lemma enrichedOmegaPlusEquivOmegaPlus_functor :
    enrichedOmegaPlusEquivOmegaPlus.{u}.functor = enrichedOmegaPlusToOmegaPlus.{u} := rfl

/-- Inverse functor of `enrichedOmegaPlusEquivOmegaPlus`. -/
@[simp, grind =]
lemma enrichedOmegaPlusEquivOmegaPlus_inverse :
    enrichedOmegaPlusEquivOmegaPlus.{u}.inverse = omegaPlusToEnrichedOmegaPlus.{u} := rfl

/-- Unit natural isomorphism of `enrichedOmegaPlusEquivOmegaPlus`. -/
@[simp, grind =]
lemma enrichedOmegaPlusEquivOmegaPlus_unitIso :
    enrichedOmegaPlusEquivOmegaPlus.{u}.unitIso = enrichedOmegaPlusUnitIso.{u} := rfl

/-- Counit natural isomorphism of `enrichedOmegaPlusEquivOmegaPlus`. -/
@[simp, grind =]
lemma enrichedOmegaPlusEquivOmegaPlus_counitIso :
    enrichedOmegaPlusEquivOmegaPlus.{u}.counitIso = enrichedOmegaPlusCounitIso.{u} := rfl

end CategoryTheory

end OmegaPlusEquivalence

section RestrictionDescent

namespace CategoryTheory

universe u

/-- Descend the counit natural isomorphism of `enrichedOmegaPlusEquivOmegaPlus` along full and
faithful subcategory inclusions equipped with an explicit hom-retraction `unmap₂`. -/
def descendRestrictedCounitIso {C₁ E₁ : Type (u + 1)} [Category.{u} C₁] [Category.{u} E₁]
    (I₁ : C₁ ⥤ EnrichedCat.{u, u + 1, u} OmegaPlusCat.{u})
    (I₂ : E₁ ⥤ OmegaPlusCat.{u}) [I₂.Faithful]
    (unmap₂ : ∀ {X Y : E₁}, (I₂.obj X ⟶ I₂.obj Y) → (X ⟶ Y))
    (hmap₂ : ∀ {X Y : E₁} (f : I₂.obj X ⟶ I₂.obj Y), I₂.map (unmap₂ f) = f)
    (G : C₁ ⥤ E₁) (H : E₁ ⥤ C₁)
    (α : G ⋙ I₂ ≅ I₁ ⋙ enrichedOmegaPlusToOmegaPlus.{u})
    (β : H ⋙ I₁ ≅ I₂ ⋙ omegaPlusToEnrichedOmegaPlus.{u}) :
    H ⋙ G ≅ 𝟭 E₁ :=
  let w : (H ⋙ G) ⋙ I₂ ≅ 𝟭 E₁ ⋙ I₂ :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft H α ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight β enrichedOmegaPlusToOmegaPlus ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft I₂ enrichedOmegaPlusCounitIso ≪≫
      Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm
  NatIso.ofComponents
    (fun X ↦
      { hom := unmap₂ (w.app X).hom, inv := unmap₂ (w.app X).inv
        hom_inv_id := I₂.map_injective (by
          rw [Functor.map_comp, Functor.map_id, hmap₂, hmap₂, Iso.hom_inv_id])
        inv_hom_id := I₂.map_injective (by
          rw [Functor.map_comp, Functor.map_id, hmap₂, hmap₂, Iso.inv_hom_id]) })
    (fun f ↦ I₂.map_injective (by
      rw [Functor.map_comp, Functor.map_comp, hmap₂, hmap₂]; exact w.hom.naturality f))

section DescendCounitAPI

variable {C₁ E₁ : Type (u + 1)} [Category.{u} C₁] [Category.{u} E₁]
  (I₁ : C₁ ⥤ EnrichedCat.{u, u + 1, u} OmegaPlusCat.{u})
  (I₂ : E₁ ⥤ OmegaPlusCat.{u}) [I₂.Faithful]
  (unmap₂ : ∀ {X Y : E₁}, (I₂.obj X ⟶ I₂.obj Y) → (X ⟶ Y))
  (hmap₂ : ∀ {X Y : E₁} (f : I₂.obj X ⟶ I₂.obj Y), I₂.map (unmap₂ f) = f)
  (G : C₁ ⥤ E₁) (H : E₁ ⥤ C₁)
  (α : G ⋙ I₂ ≅ I₁ ⋙ enrichedOmegaPlusToOmegaPlus.{u})
  (β : H ⋙ I₁ ≅ I₂ ⋙ omegaPlusToEnrichedOmegaPlus.{u})

/-- Unfolding equation for `CategoryTheory.descendRestrictedCounitIso`. -/
lemma descendRestrictedCounitIso_def :
    descendRestrictedCounitIso I₁ I₂ unmap₂ hmap₂ G H α β =
      NatIso.ofComponents
        (fun X ↦ (descendRestrictedCounitIso I₁ I₂ unmap₂ hmap₂ G H α β).app X)
        (fun f ↦ (descendRestrictedCounitIso I₁ I₂ unmap₂ hmap₂ G H α β).hom.naturality f) := rfl

/-- Forward component of `descendRestrictedCounitIso` at `X`. -/
@[simp, grind =]
lemma descendRestrictedCounitIso_hom_app (X : E₁) :
    (descendRestrictedCounitIso I₁ I₂ unmap₂ hmap₂ G H α β).hom.app X =
      unmap₂ (α.hom.app (H.obj X) ≫
        enrichedOmegaPlusToOmegaPlus.map (β.hom.app X) ≫
        enrichedOmegaPlusCounitIso.hom.app (I₂.obj X)) := rfl

/-- Inverse component of `descendRestrictedCounitIso` at `X`. -/
@[simp, grind =]
lemma descendRestrictedCounitIso_inv_app (X : E₁) :
    (descendRestrictedCounitIso I₁ I₂ unmap₂ hmap₂ G H α β).inv.app X =
      unmap₂ (enrichedOmegaPlusCounitIso.inv.app (I₂.obj X) ≫
        enrichedOmegaPlusToOmegaPlus.map (β.inv.app X) ≫
        α.inv.app (H.obj X)) := rfl

/-- Image under `I₂.map` of the forward component of `descendRestrictedCounitIso` at `X`. -/
@[grind =]
lemma descendRestrictedCounitIso_map_hom_app (X : E₁) :
    I₂.map ((descendRestrictedCounitIso I₁ I₂ unmap₂ hmap₂ G H α β).hom.app X) =
      α.hom.app (H.obj X) ≫
        enrichedOmegaPlusToOmegaPlus.map (β.hom.app X) ≫
        enrichedOmegaPlusCounitIso.hom.app (I₂.obj X) := by
  rw [descendRestrictedCounitIso_hom_app, hmap₂]

/-- Image under `I₂.map` of the inverse component of `descendRestrictedCounitIso` at `X`. -/
@[grind =]
lemma descendRestrictedCounitIso_map_inv_app (X : E₁) :
    I₂.map ((descendRestrictedCounitIso I₁ I₂ unmap₂ hmap₂ G H α β).inv.app X) =
      enrichedOmegaPlusCounitIso.inv.app (I₂.obj X) ≫
        enrichedOmegaPlusToOmegaPlus.map (β.inv.app X) ≫
        α.inv.app (H.obj X) := by
  rw [descendRestrictedCounitIso_inv_app, hmap₂]

end DescendCounitAPI

/-- Descend the unit natural isomorphism of `enrichedOmegaPlusEquivOmegaPlus` along full and
faithful subcategory inclusions equipped with an explicit hom-retraction `unmap`. -/
def descendRestrictedUnitIso {C₁ E₁ : Type (u + 1)} [Category.{u} C₁]
    [Category.{u} E₁] (I₁ : C₁ ⥤ EnrichedCat.{u, u + 1, u} OmegaPlusCat.{u}) [I₁.Faithful]
    (I₂ : E₁ ⥤ OmegaPlusCat.{u})
    (unmap : ∀ {A B : C₁}, (I₁.obj A ⟶ I₁.obj B) → (A ⟶ B))
    (hmap : ∀ {A B : C₁} (F : I₁.obj A ⟶ I₁.obj B), I₁.map (unmap F) = F)
    (G : C₁ ⥤ E₁) (H : E₁ ⥤ C₁)
    (α : G ⋙ I₂ ≅ I₁ ⋙ enrichedOmegaPlusToOmegaPlus.{u})
    (β : H ⋙ I₁ ≅ I₂ ⋙ omegaPlusToEnrichedOmegaPlus.{u}) :
    𝟭 C₁ ≅ G ⋙ H :=
  let w : 𝟭 C₁ ⋙ I₁ ≅ (G ⋙ H) ⋙ I₁ :=
    Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft I₁ enrichedOmegaPlusUnitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight α.symm omegaPlusToEnrichedOmegaPlus ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft G β.symm ≪≫ (Functor.associator _ _ _).symm
  NatIso.ofComponents
    (fun A ↦
      { hom := unmap (w.app A).hom, inv := unmap (w.app A).inv
        hom_inv_id := I₁.map_injective (by
          rw [Functor.map_comp, Functor.map_id, hmap, hmap, Iso.hom_inv_id])
        inv_hom_id := I₁.map_injective (by
          rw [Functor.map_comp, Functor.map_id, hmap, hmap, Iso.inv_hom_id]) })
    (fun f ↦ I₁.map_injective (by
      rw [Functor.map_comp, Functor.map_comp, hmap, hmap]; exact w.hom.naturality f))

section DescendUnitAPI

variable {C₁ E₁ : Type (u + 1)} [Category.{u} C₁] [Category.{u} E₁]
  (I₁ : C₁ ⥤ EnrichedCat.{u, u + 1, u} OmegaPlusCat.{u}) [I₁.Faithful]
  (I₂ : E₁ ⥤ OmegaPlusCat.{u})
  (unmap : ∀ {A B : C₁}, (I₁.obj A ⟶ I₁.obj B) → (A ⟶ B))
  (hmap : ∀ {A B : C₁} (F : I₁.obj A ⟶ I₁.obj B), I₁.map (unmap F) = F)
  (G : C₁ ⥤ E₁) (H : E₁ ⥤ C₁)
  (α : G ⋙ I₂ ≅ I₁ ⋙ enrichedOmegaPlusToOmegaPlus.{u})
  (β : H ⋙ I₁ ≅ I₂ ⋙ omegaPlusToEnrichedOmegaPlus.{u})

/-- Unfolding equation for `CategoryTheory.descendRestrictedUnitIso`. -/
lemma descendRestrictedUnitIso_def :
    descendRestrictedUnitIso I₁ I₂ unmap hmap G H α β =
      NatIso.ofComponents
        (fun A ↦ (descendRestrictedUnitIso I₁ I₂ unmap hmap G H α β).app A)
        (fun f ↦ (descendRestrictedUnitIso I₁ I₂ unmap hmap G H α β).hom.naturality f) := rfl

/-- Forward component of `descendRestrictedUnitIso` at `A`. -/
@[simp, grind =]
lemma descendRestrictedUnitIso_hom_app (A : C₁) :
    (descendRestrictedUnitIso I₁ I₂ unmap hmap G H α β).hom.app A =
      unmap (enrichedOmegaPlusUnitIso.hom.app (I₁.obj A) ≫
        omegaPlusToEnrichedOmegaPlus.map (α.inv.app A) ≫
        β.inv.app (G.obj A)) := rfl

/-- Inverse component of `descendRestrictedUnitIso` at `A`. -/
@[simp, grind =]
lemma descendRestrictedUnitIso_inv_app (A : C₁) :
    (descendRestrictedUnitIso I₁ I₂ unmap hmap G H α β).inv.app A =
      unmap (β.hom.app (G.obj A) ≫
        omegaPlusToEnrichedOmegaPlus.map (α.hom.app A) ≫
        enrichedOmegaPlusUnitIso.inv.app (I₁.obj A)) := rfl

/-- Image under `I₁.map` of the forward component of `descendRestrictedUnitIso` at `A`. -/
@[grind =]
lemma descendRestrictedUnitIso_map_hom_app (A : C₁) :
    I₁.map ((descendRestrictedUnitIso I₁ I₂ unmap hmap G H α β).hom.app A) =
      enrichedOmegaPlusUnitIso.hom.app (I₁.obj A) ≫
        omegaPlusToEnrichedOmegaPlus.map (α.inv.app A) ≫
        β.inv.app (G.obj A) := by
  rw [descendRestrictedUnitIso_hom_app, hmap]

/-- Image under `I₁.map` of the inverse component of `descendRestrictedUnitIso` at `A`. -/
@[grind =]
lemma descendRestrictedUnitIso_map_inv_app (A : C₁) :
    I₁.map ((descendRestrictedUnitIso I₁ I₂ unmap hmap G H α β).inv.app A) =
      β.hom.app (G.obj A) ≫
        omegaPlusToEnrichedOmegaPlus.map (α.hom.app A) ≫
        enrichedOmegaPlusUnitIso.inv.app (I₁.obj A) := by
  rw [descendRestrictedUnitIso_inv_app, hmap]

end DescendUnitAPI

end CategoryTheory

end RestrictionDescent

section NonVacuityWitness

namespace CategoryTheory

/-- Non-vacuity witness for `enrichedOmegaPlusEquivOmegaPlus`: there exist a nontrivial non-cellular
single-sorted $\omega^+$-category `X` and its associated `OmegaPlusCat.{0}`-enriched category
`A := enrichedOmegaPlusEquivOmegaPlus.inverse.obj X` such that `A` is nontrivial, admits a
nontrivial enriched endomorphism hom-object `u ⟶[OmegaPlusCat.{0}] u`, and carries a non-identity
enriched endofunctor `F : A ⟶ A` whose image under `enrichedOmegaPlusEquivOmegaPlus.functor` is
also non-identity. -/
lemma exists_nontrivial_enrichedOmegaPlusEquivOmegaPlus :
    ∃ (X : OmegaPlusCat.{0}) (_ : Nontrivial X) (_ : ¬ IsOmegaCat X.str)
      (A : EnrichedCat.{0, 1, 0} OmegaPlusCat.{0}) (_ : Nontrivial A)
      (u : A) (_ : Nontrivial (u ⟶[OmegaPlusCat.{0}] u)) (F : A ⟶ A),
      A = enrichedOmegaPlusEquivOmegaPlus.inverse.obj X ∧
      F ≠ 𝟙 A ∧
      enrichedOmegaPlusEquivOmegaPlus.functor.map F ≠
        𝟙 (enrichedOmegaPlusEquivOmegaPlus.functor.obj A) := by
  let z₀ : WithTop ℕ := ((0 : ℕ) : WithTop ℕ)
  let D : StreetOmegaPlusCat (ℕ × WithTop ℕ) :=
    (StreetOmegaPlusCat.discrete ℕ).prod StreetOmegaPlusCat.withTopNat
  let X : OmegaPlusCat.{0} := OmegaPlusCat.of (ℕ × WithTop ℕ) D
  have hX_nontriv : Nontrivial X :=
    ⟨⟨(0, z₀), (1, z₀), fun h ↦ Nat.zero_ne_one (congrArg (fun p : ℕ × WithTop ℕ ↦ p.1) h)⟩⟩
  have hX_not_omega : ¬ IsOmegaCat X.str := fun h ↦
    StreetOmegaPlusCat.not_isCell_withTopNat_top
      (((StreetOmegaPlusCat.isCell_prod_iff (StreetOmegaPlusCat.discrete ℕ)
        StreetOmegaPlusCat.withTopNat (0, ⊤)).mp (h.isCell (0, ⊤))).2)
  let A : EnrichedCat.{0, 1, 0} OmegaPlusCat.{0} :=
    enrichedOmegaPlusEquivOmegaPlus.inverse.obj X
  let u₀ : OmegaPlusCat.ZeroCellObj X := ⟨(0, z₀), rfl⟩
  let u₁ : OmegaPlusCat.ZeroCellObj X := ⟨(1, z₀), rfl⟩
  have hu01 : u₀ ≠ u₁ := fun h ↦
    Nat.zero_ne_one (congrArg (fun z : OmegaPlusCat.ZeroCellObj X ↦ z.val.1) h)
  have hA_nontriv : Nontrivial A := ⟨⟨u₀, u₁, hu01⟩⟩
  let c₀ : (u₀ ⟶[OmegaPlusCat.{0}] u₀) := ⟨(0, z₀), rfl, rfl⟩
  let c₁ : (u₀ ⟶[OmegaPlusCat.{0}] u₀) := ⟨(0, ⊤), rfl, rfl⟩
  have hc01 : c₀ ≠ c₁ := fun h ↦
    WithTop.coe_ne_top (congrArg (fun z : OmegaPlusCat.HomSubCarrier X u₀ u₀ ↦ z.val.2) h)
  have hHom_nontriv : Nontrivial (u₀ ⟶[OmegaPlusCat.{0}] u₀) := ⟨⟨c₀, c₁, hc01⟩⟩
  let shiftHom : X ⟶ X := OmegaPlusCat.Hom.mk' (fun p ↦ (p.1 + 1, p.2))
    (isOmegaPlusFunctor_prodMk
      ((isOmegaPlusFunctor_fst (StreetOmegaPlusCat.discrete ℕ)
        StreetOmegaPlusCat.withTopNat).comp (IsOmegaPlusFunctor.of_discrete Nat.succ))
      (isOmegaPlusFunctor_snd (StreetOmegaPlusCat.discrete ℕ) StreetOmegaPlusCat.withTopNat))
  let F : A ⟶ A := enrichedOmegaPlusEquivOmegaPlus.inverse.map shiftHom
  have hF_ne : F ≠ 𝟙 A := fun hEq ↦
    Nat.succ_ne_zero 0 (congrArg (fun z : OmegaPlusCat.ZeroCellObj X ↦ z.val.1)
      (congrArg (fun G : A ⟶ A ↦ G.obj u₀) hEq))
  have hMapF_ne : enrichedOmegaPlusEquivOmegaPlus.functor.map F ≠
      𝟙 (enrichedOmegaPlusEquivOmegaPlus.functor.obj A) := fun hEq ↦ by
    have hcell := congrFun (congrArg OmegaPlusCat.Hom.fn hEq) (EnrichedOmegaSigma.idCell u₀)
    exact Nat.succ_ne_zero 0
      (congrArg (fun z : EnrichedOmegaSigma (OmegaPlusCat.ZeroCellObj X) ↦ z.dom.val.1) hcell)
  exact ⟨X, hX_nontriv, hX_not_omega, A, hA_nontriv, u₀, hHom_nontriv, F, rfl, hF_ne, hMapF_ne⟩

end CategoryTheory

end NonVacuityWitness
