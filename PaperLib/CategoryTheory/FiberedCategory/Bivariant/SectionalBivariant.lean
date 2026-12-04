module

public import PaperLib.CategoryTheory.FiberedCategory.Bivariant.Cooperational
public import PaperLib.CategoryTheory.FiberedCategory.Bivariant.Derived

/-!
# Sectional and Derived Co-Operational Bivariant Theories

This module constructs the naive derived co-operational bivariant subtheory
$\delta\mathbb{B}^{\mathrm{coop}}F^*$ and the enlarged sectional co-operational bivariant
subtheory $\Delta\mathbb{B}^{\mathrm{coop}}F^*$ inside the set-valued co-operational bivariant
theory of a contravariant functor `F : Cᵒᵖ ⥤ Type w` equipped with a natural family of
distinguished basepoints. It establishes the four subtheory closure laws, identifies the identity
fibers and confined pushforward images, constructs the relative `T`-compatible subtheory and
induced Grothendieck transformation, and proves via a slice-multiplication construction on `Type`
that the inclusion $\delta\mathbb{B}^{\mathrm{coop}}F^* \le \Delta\mathbb{B}^{\mathrm{coop}}F^*$ is
strict in general.

## Main definitions
- `PaperLib.CategoryTheory.CohomologyOp.toCooperationalSetElem`,
  `PaperLib.CategoryTheory.cohomologyOpIdSet`, `PaperLib.CategoryTheory.pointedCohomologyOpIdSet`,
  `PaperLib.CategoryTheory.CohomologyOp.toSectionalCooperationalSetElem`: co-operational elements
  on identities and sectional morphisms induced by unstable cohomology operations.
- `PaperLib.CategoryTheory.zeroCooperationalSetElem`,
  `PaperLib.CategoryTheory.pointedCooperationalSubtheory`,
  `PaperLib.CategoryTheory.pointedCooperationalTheory`: basepoint-preserving subtheory
  $\mathbb{B}^{\mathrm{coop}}_0 F^*$.
- `PaperLib.CategoryTheory.naiveDerivedSubtheory`, `PaperLib.CategoryTheory.naiveDerivedTheory`,
  `PaperLib.CategoryTheory.naiveDerivedCompatSubtheory`,
  `PaperLib.CategoryTheory.naiveDerivedGrothendieckTrans`,
  `PaperLib.CategoryTheory.naiveDerivedDescendableSubtheory`,
  `PaperLib.CategoryTheory.naiveDerivedDescendableGrothendieckTrans`: naive derived subtheory
  $\delta\mathbb{B}^{\mathrm{coop}}F^*$ and relative `T`-compatibility.
- `PaperLib.CategoryTheory.CooperationalSetElem.toSectional`,
  `PaperLib.CategoryTheory.enlargedSectionalSubtheory`,
  `PaperLib.CategoryTheory.enlargedSectionalTheory`,
  `PaperLib.CategoryTheory.sliceMulCooperationalSetElem`: enlarged sectional subtheory
  $\Delta\mathbb{B}^{\mathrm{coop}}F^*$ and slice-multiplication elements.

## Main results
- `PaperLib.CategoryTheory.naiveDerived_id_eq`,
  `PaperLib.CategoryTheory.pushforwardImage_naiveDerivedTheory`,
  `PaperLib.CategoryTheory.enlargedSectional_id_eq`,
  `PaperLib.CategoryTheory.naiveDerived_le_enlargedSectional`,
  `PaperLib.CategoryTheory.exists_naiveDerivedSubtheory_ne_enlargedSectionalSubtheory`: identity
  fibers, pushforward images, inclusion, and explicit strict-separation witness on `Type`.

## References
- W. Fulton and R. MacPherson, *Categorical framework for the study of singular spaces*, Memoirs
  of the American Mathematical Society **31** (1981), no. 243, DOI: `10.1090/memo/0243`.
- W. Fulton, *Intersection Theory*, 2nd ed., Springer-Verlag, New York, 1998,
  DOI: `10.1007/978-1-4612-1700-8`.
-/

public section

universe w' w v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory Opposite Limits
open _root_.CategoryTheory.Functor (map_id)

/-! ### Auxiliary order and evaluation API for co-operational set theories -/

section SubtheoryOrderAndHelpers

namespace BivariantSetSubtheory

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} {indep : IndependentSquares C}
  {B : BivariantSetTheory.{w} C W indep}

/-- Inclusion order `S₁ ≤ S₂` on set-valued bivariant subtheories (`S₁(f) ⊆ S₂(f)` for all `f`). -/
instance instLE : LE (BivariantSetSubtheory B) where
  le S₁ S₂ := ∀ {X Y : C} (f : X ⟶ Y), S₁.mem f ⊆ S₂.mem f

theorem le_def {S₁ S₂ : BivariantSetSubtheory B} :
    (S₁ ≤ S₂) ↔ ∀ {X Y : C} (f : X ⟶ Y), S₁.mem f ⊆ S₂.mem f := Iff.rfl

/-- Partial order structure on `BivariantSetSubtheory B` induced by fiberwise set inclusion. -/
instance instPartialOrder : PartialOrder (BivariantSetSubtheory B) where
  le_refl _ := fun _ _ h ↦ h
  le_trans _ _ _ h₁₂ h₂₃ _ _ f _ hx := h₂₃ f (h₁₂ f hx)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun f _ ↦ ⟨fun hx ↦ h₁₂ f hx, fun hx ↦ h₂₁ f hx⟩

end BivariantSetSubtheory

namespace CooperationalSetElem

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w}

/-- Congruence of `CooperationalSetElem.app` across equal pullback square boundaries. -/
theorem app_congr {X Y : C} {f : X ⟶ Y} (α : CooperationalSetElem F f)
    {X' Y' : C} {g₁' g₂' : X' ⟶ X} {f₁' f₂' : X' ⟶ Y'} {g₁ g₂ : Y' ⟶ Y}
    (hg' : g₁' = g₂') (hf' : f₁' = f₂') (hg : g₁ = g₂)
    (sq₁ : IsPullback g₁' f₁' f g₁) (sq₂ : IsPullback g₂' f₂' f g₂)
    (x : F.obj (op X')) : α.app sq₁ x = α.app sq₂ x := by
  subst hg' hf' hg; rfl

/-- Compatibility of `CooperationalSetElem.app` under an isomorphism of pullback squares over
`f`. -/
theorem app_of_iso {X Y : C} {f : X ⟶ Y} (α : CooperationalSetElem F f)
    {X₁' Y₁' X₂' Y₂' : C} {g₁' : X₁' ⟶ X} {f₁' : X₁' ⟶ Y₁'}
    {g₁ : Y₁' ⟶ Y} {g₂' : X₂' ⟶ X} {f₂' : X₂' ⟶ Y₂'} {g₂ : Y₂' ⟶ Y}
    (sq₁ : IsPullback g₁' f₁' f g₁) (sq₂ : IsPullback g₂' f₂' f g₂)
    (eX : X₁' ≅ X₂') (eY : Y₁' ≅ Y₂') (hg' : eX.hom ≫ g₂' = g₁') (hg : eY.hom ≫ g₂ = g₁)
    (hf' : eX.hom ≫ f₂' = f₁' ≫ eY.hom) (x : F.obj (op X₂')) :
    α.app sq₁ (F.map eX.hom.op x) = F.map eY.hom.op (α.app sq₂ x) :=
  α.toCooperationalElem.app_of_iso (m := 0) (n := 0) rfl sq₁ sq₂ eX eY hg' hg hf' x

/-- Identity-bottom compatibility relating `α.app` on any pullback square to
`IsPullback.id_horiz`. -/
theorem map_app_id_horiz {X Y : C} {f : X ⟶ Y} (α : CooperationalSetElem F f)
    {X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (x : F.obj (op X)) :
    F.map g.op (α.app (IsPullback.id_horiz f) x) = α.app sq (F.map g'.op x) :=
  α.toCooperationalElem.map_app_id_horiz (m := 0) (n := 0) rfl sq x

end CooperationalSetElem

section SingleTheoryEval

variable {C : Type u} [Category.{v} C] [HasPullbacks C] (F : Cᵒᵖ ⥤ Type w)
  (W : MorphismProperty C)

theorem cooperationalSingleBivariantSetTheory_val {X Y : C} (f : X ⟶ Y) :
    (cooperationalSingleBivariantSetTheory F W).val f = CooperationalSetElem F f := rfl

@[simp, grind =] theorem cooperationalSingleBivariantSetTheory_prod_app
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} (hfg : f ≫ g = fg)
    (α : CooperationalSetElem F f) (β : CooperationalSetElem F g)
    {X' Z' : C} {u' : X' ⟶ X} {fg' : X' ⟶ Z'} {u : Z' ⟶ Z}
    (sq : IsPullback u' fg' fg u) (x : F.obj (op X')) :
    ((cooperationalSingleBivariantSetTheory F W).prod hfg α β).app sq x =
      β.app (sqPb g u) (α.app (isPullback_liftLeft hfg sq) x) := rfl

@[simp, grind =] theorem cooperationalSingleBivariantSetTheory_pushforward_app
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} (hf : W f) (hfg : f ≫ g = fg)
    (α : CooperationalSetElem F fg)
    {Y' Z' : C} {u' : Y' ⟶ Y} {g' : Y' ⟶ Z'} {u : Z' ⟶ Z}
    (sq : IsPullback u' g' g u) (y : F.obj (op Y')) :
    ((cooperationalSingleBivariantSetTheory F W).pushforward hf hfg α).app sq y =
      α.app (hfg ▸ (sqPb f u').paste_vert sq) (F.map (pullback.snd f u').op y) := rfl

@[simp, grind =] theorem cooperationalSingleBivariantSetTheory_pullback_app
    {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (α : CooperationalSetElem F f)
    {X'' Y'' : C} {h' : X'' ⟶ X'} {f'' : X'' ⟶ Y''} {h : Y'' ⟶ Y'}
    (sq' : IsPullback h' f'' f' h) (x : F.obj (op X'')) :
    ((cooperationalSingleBivariantSetTheory F W).pullback sq α).app sq' x =
      α.app (sq'.paste_horiz sq) x := rfl

@[simp, grind =] theorem cooperationalSingleBivariantSetTheory_unit_app (X : C)
    {X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ X}
    (sq : IsPullback g' f' (𝟙 X) g) (x : F.obj (op X')) :
    ((cooperationalSingleBivariantSetTheory F W).unit X).app sq x =
      F.map (isoOfIsPullbackId sq).inv.op x := rfl

end SingleTheoryEval

end SubtheoryOrderAndHelpers

/-! ### Identity and sectional co-operational elements from cohomology operations -/

section CohomologyOpElements

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w}

private theorem inv_pullback_id_natural {X'' X' Y'' Y' X : C}
    {h' : X'' ⟶ X'} {g' : X' ⟶ X} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {g : Y' ⟶ X} {h : Y'' ⟶ Y'}
    (sq₁ : IsPullback g' f' (𝟙 X) g) (sq₂ : IsPullback h' f'' f' h) :
    (isoOfIsPullbackId (sq₂.paste_horiz sq₁)).inv ≫ h' = h ≫ (isoOfIsPullbackId sq₁).inv := by
  have : IsIso f' := by rw [← isoOfIsPullbackId_hom sq₁]; infer_instance
  rw [← cancel_mono f', Category.assoc, sq₂.w, ← Category.assoc,
    isoOfIsPullbackId_inv_snd (sq₂.paste_horiz sq₁), Category.id_comp, Category.assoc,
    isoOfIsPullbackId_inv_snd sq₁, Category.comp_id]

/-- Co-operational bivariant element on `𝟙 X` induced by an unstable cohomology operation
`θ : CohomologyOp F`, sending a Cartesian square `(g', f', 𝟙 X, g)` to
`θ_{Y'} ∘ ((f')⁻¹)^*`. -/
noncomputable def CohomologyOp.toCooperationalSetElem (θ : CohomologyOp F) (X : C) :
    CooperationalSetElem F (𝟙 X) where
  app {_ Y' _ _ _} sq u := θ.app (op Y') (F.map (isoOfIsPullbackId sq).inv.op u)
  naturality {_ _ Y'' Y' h' _ _ _ _ h} sq₁ sq₂ u := by
    have hinv := inv_pullback_id_natural sq₁ sq₂
    calc
      θ.app (op Y'') (F.map (isoOfIsPullbackId (sq₂.paste_horiz sq₁)).inv.op (F.map h'.op u))
        = θ.app (op Y'') (F.map ((isoOfIsPullbackId (sq₂.paste_horiz sq₁)).inv ≫ h').op u) := by
            rw [op_comp, F.map_comp, types_comp_apply]
      _ = θ.app (op Y'') (F.map (h ≫ (isoOfIsPullbackId sq₁).inv).op u) := by rw [hinv]
      _ = θ.app (op Y'') (F.map h.op (F.map (isoOfIsPullbackId sq₁).inv.op u)) := by
            rw [op_comp, F.map_comp, types_comp_apply]
      _ = F.map h.op (θ.app (op Y') (F.map (isoOfIsPullbackId sq₁).inv.op u)) :=
            θ.naturality_op h _

@[simp, grind =] theorem CohomologyOp.toCooperationalSetElem_app (θ : CohomologyOp F) (X : C)
    {X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ X}
    (sq : IsPullback g' f' (𝟙 X) g) (u : F.obj (op X')) :
    (θ.toCooperationalSetElem X).app sq u =
      θ.app (op Y') (F.map (isoOfIsPullbackId sq).inv.op u) := by rfl

theorem CohomologyOp.toCooperationalSetElem_app_id_horiz
    (θ : CohomologyOp F) (X : C) (u : F.obj (op X)) :
    (θ.toCooperationalSetElem X).app (IsPullback.id_horiz (𝟙 X)) u = θ.app (op X) u := by
  have hinv : (isoOfIsPullbackId (IsPullback.id_horiz (𝟙 X))).inv = 𝟙 X := by
    rw [← cancel_mono (𝟙 X), isoOfIsPullbackId_inv_snd, Category.id_comp]
  simp [hinv]

/-- Subset of `CooperationalSetElem F (𝟙 X)` realized by unstable cohomology operations on `F`. -/
def cohomologyOpIdSet (F : Cᵒᵖ ⥤ Type w) (X : C) : Set (CooperationalSetElem F (𝟙 X)) :=
  { c : CooperationalSetElem F (𝟙 X) | ∃ θ : CohomologyOp F, c = θ.toCooperationalSetElem X }

@[grind =] theorem mem_cohomologyOpIdSet_iff (F : Cᵒᵖ ⥤ Type w) (X : C)
    (c : CooperationalSetElem F (𝟙 X)) :
    c ∈ cohomologyOpIdSet F X ↔ ∃ θ : CohomologyOp F, c = θ.toCooperationalSetElem X := Iff.rfl

/-- Subset of `CooperationalSetElem F (𝟙 X)` realized by pointed cohomology operations on
`(F, pt)`. -/
def pointedCohomologyOpIdSet (F : Cᵒᵖ ⥤ Type w) (pt : ∀ X : C, F.obj (op X)) (X : C) :
    Set (CooperationalSetElem F (𝟙 X)) :=
  { c : CooperationalSetElem F (𝟙 X) |
    ∃ θ : PointedCohomologyOp F pt, c = θ.toCohomologyOp.toCooperationalSetElem X }

@[grind =] theorem mem_pointedCohomologyOpIdSet_iff (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X)) (X : C) (c : CooperationalSetElem F (𝟙 X)) :
    c ∈ pointedCohomologyOpIdSet F pt X ↔
      ∃ θ : PointedCohomologyOp F pt, c = θ.toCohomologyOp.toCooperationalSetElem X := Iff.rfl

/-- Every pointed cohomology operation element on `𝟙 X` lies in `cohomologyOpIdSet F X`. -/
theorem pointedCohomologyOpIdSet_subset_cohomologyOpIdSet (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X)) (X : C) :
    pointedCohomologyOpIdSet F pt X ⊆ cohomologyOpIdSet F X := by
  rintro _ ⟨θ, rfl⟩; exact ⟨θ.toCohomologyOp, rfl⟩

/-- Co-operational bivariant element on a sectional morphism `f : X ⟶ Y` (with section
`s : Y ⟶ X`, `hs : s ≫ f = 𝟙 Y`) induced by `θ : CohomologyOp F` via pulled-back sections. -/
noncomputable def CohomologyOp.toSectionalCooperationalSetElem (θ : CohomologyOp F)
    {X Y : C} (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) : CooperationalSetElem F f where
  app {_ _ _ _ _} sq u := F.map (pullbackSection sq s hs).op (θ.app (op _) u)
  naturality {_ _ _ _ h' _ _ _ _ h} sq₁ sq₂ u := by
    let s₁ := pullbackSection sq₁ s hs
    have hs₁ : s₁ ≫ _ = 𝟙 _ := pullbackSection_comp sq₁ s hs
    calc
      F.map (pullbackSection (sq₂.paste_horiz sq₁) s hs).op (θ.app (op _) (F.map h'.op u))
        = F.map (pullbackSection sq₂ s₁ hs₁).op (F.map h'.op (θ.app (op _) u)) := by
            rw [pullbackSection_paste_horiz sq₂ sq₁ s hs, θ.naturality_op h' u]
      _ = F.map (pullbackSection sq₂ s₁ hs₁ ≫ h').op (θ.app (op _) u) := by
            rw [op_comp, F.map_comp, types_comp_apply]
      _ = F.map (h ≫ s₁).op (θ.app (op _) u) := by rw [pullbackSection_fst]
      _ = F.map h.op (F.map s₁.op (θ.app (op _) u)) := by
            rw [op_comp, F.map_comp, types_comp_apply]

@[simp, grind =] theorem CohomologyOp.toSectionalCooperationalSetElem_app (θ : CohomologyOp F)
    {X Y : C} (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y)
    {X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (u : F.obj (op X')) :
    (θ.toSectionalCooperationalSetElem f s hs).app sq u =
      F.map (pullbackSection sq s hs).op (θ.app (op X') u) := by rfl

/-- On an identity morphism `𝟙 X`, `toSectionalCooperationalSetElem` recovers
`toCooperationalSetElem`. -/
theorem CohomologyOp.toSectionalCooperationalSetElem_id (θ : CohomologyOp F) (X : C)
    (s : X ⟶ X) (hs : s ≫ 𝟙 X = 𝟙 X) :
    θ.toSectionalCooperationalSetElem (𝟙 X) s hs = θ.toCooperationalSetElem X := by
  apply CooperationalSetElem.ext
  funext X' Y' g' f' g sq u
  have : IsIso f' := by rw [← isoOfIsPullbackId_hom sq]; infer_instance
  have hsec : pullbackSection sq s hs = (isoOfIsPullbackId sq).inv := by
    rw [← cancel_mono f', pullbackSection_comp, isoOfIsPullbackId_inv_snd]
  rw [toSectionalCooperationalSetElem_app, hsec, ← θ.naturality_op (isoOfIsPullbackId sq).inv u,
    toCooperationalSetElem_app]

@[simp, grind =] theorem CohomologyOp.toSectionalCooperationalSetElem_id_self
    (θ : CohomologyOp F) (X : C) :
    θ.toSectionalCooperationalSetElem (𝟙 X) (𝟙 X) (Category.id_comp (𝟙 X)) =
      θ.toCooperationalSetElem X :=
  θ.toSectionalCooperationalSetElem_id X (𝟙 X) (Category.id_comp (𝟙 X))

theorem CohomologyOp.one_toCooperationalSetElem [HasPullbacks C]
    (W : MorphismProperty C) (X : C) :
    (1 : CohomologyOp F).toCooperationalSetElem X =
      (cooperationalSingleBivariantSetTheory F W).unit X := by rfl

private theorem pullbackSection_prod_comp [HasPullbacks C]
    {X Y Z X' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} (hfg : f ≫ g = fg)
    {u' : X' ⟶ X} {fg' : X' ⟶ Z'} {u : Z' ⟶ Z} (sq : IsPullback u' fg' fg u)
    (s₁ : Y ⟶ X) (hs₁ : s₁ ≫ f = 𝟙 Y) (s₂ : Z ⟶ Y) (hs₂ : s₂ ≫ g = 𝟙 Z)
    (hs₁₂ : (s₂ ≫ s₁) ≫ fg = 𝟙 Z) :
    pullbackSection (sqPb g u) s₂ hs₂ ≫ pullbackSection (isPullback_liftLeft hfg sq) s₁ hs₁ =
      pullbackSection sq (s₂ ≫ s₁) hs₁₂ := by
  refine pullbackSection_unique sq (s₂ ≫ s₁) hs₁₂ ?_ ?_
  · have hlift : liftLeft hfg sq ≫ pullback.snd g u = fg' := (sqPb g u).lift_snd _ _ _
    have h1 := congrArg (· ≫ pullback.snd g u)
      (pullbackSection_comp (isPullback_liftLeft hfg sq) s₁ hs₁)
    rw [Category.assoc, hlift, Category.id_comp] at h1
    rw [Category.assoc, h1, pullbackSection_comp (sqPb g u) s₂ hs₂]
  · rw [Category.assoc, pullbackSection_fst (isPullback_liftLeft hfg sq) s₁ hs₁,
      ← Category.assoc, pullbackSection_fst (sqPb g u) s₂ hs₂, Category.assoc]

private theorem pullbackSection_pushforward_comp [HasPullbacks C]
    {X Y Z Y' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} (hfg : f ≫ g = fg)
    {u' : Y' ⟶ Y} {g' : Y' ⟶ Z'} {u : Z' ⟶ Z} (sq : IsPullback u' g' g u)
    (s : Z ⟶ X) (hs : s ≫ fg = 𝟙 Z) (hs' : (s ≫ f) ≫ g = 𝟙 Z) :
    pullbackSection (hfg ▸ (sqPb f u').paste_vert sq) s hs ≫ pullback.snd f u' =
      pullbackSection sq (s ≫ f) hs' := by
  let sqV : IsPullback (pullback.fst f u') (pullback.snd f u' ≫ g') fg u :=
    hfg ▸ (sqPb f u').paste_vert sq
  refine pullbackSection_unique sq (s ≫ f) hs' ?_ ?_
  · rw [Category.assoc, pullbackSection_comp sqV s hs]
  · rw [Category.assoc, ← (sqPb f u').w, ← Category.assoc, pullbackSection_fst sqV s hs,
      Category.assoc]

theorem CohomologyOp.prod_toSectionalCooperationalSetElem [HasPullbacks C]
    (W : MorphismProperty C) {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} (hfg : f ≫ g = fg)
    (θ₁ θ₂ : CohomologyOp F) (s₁ : Y ⟶ X) (hs₁ : s₁ ≫ f = 𝟙 Y) (s₂ : Z ⟶ Y) (hs₂ : s₂ ≫ g = 𝟙 Z) :
    (cooperationalSingleBivariantSetTheory F W).prod hfg
        (θ₁.toSectionalCooperationalSetElem f s₁ hs₁)
        (θ₂.toSectionalCooperationalSetElem g s₂ hs₂) =
      (θ₂ * θ₁).toSectionalCooperationalSetElem fg (s₂ ≫ s₁)
        (by rw [← hfg, Category.assoc, ← Category.assoc s₁, hs₁, Category.id_comp, hs₂]) := by
  have hs₁₂ : (s₂ ≫ s₁) ≫ fg = 𝟙 Z := by
    rw [← hfg, Category.assoc, ← Category.assoc s₁, hs₁, Category.id_comp, hs₂]
  apply CooperationalSetElem.ext
  funext X' Z' u' fg' u sq x
  simp only [cooperationalSingleBivariantSetTheory_prod_app,
    toSectionalCooperationalSetElem_app, mul_app]
  rw [θ₂.naturality_op, ← types_comp_apply _ (F.map _), ← F.map_comp, ← op_comp,
    pullbackSection_prod_comp hfg sq s₁ hs₁ s₂ hs₂ hs₁₂]

theorem CohomologyOp.pushforward_toSectionalCooperationalSetElem [HasPullbacks C]
    {W : MorphismProperty C} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hf : W f) (hfg : f ≫ g = fg) (θ : CohomologyOp F) (s : Z ⟶ X) (hs : s ≫ fg = 𝟙 Z) :
    (cooperationalSingleBivariantSetTheory F W).pushforward hf hfg
        (θ.toSectionalCooperationalSetElem fg s hs) =
      θ.toSectionalCooperationalSetElem g (s ≫ f) (by rw [Category.assoc, hfg, hs]) := by
  have hs' : (s ≫ f) ≫ g = 𝟙 Z := by rw [Category.assoc, hfg, hs]
  apply CooperationalSetElem.ext
  funext Y' Z' u' g' u sq y
  simp only [cooperationalSingleBivariantSetTheory_pushforward_app,
    toSectionalCooperationalSetElem_app]
  rw [θ.naturality_op, ← types_comp_apply _ (F.map _), ← F.map_comp, ← op_comp,
    pullbackSection_pushforward_comp hfg sq s hs hs']

theorem CohomologyOp.pullback_toSectionalCooperationalSetElem [HasPullbacks C]
    (W : MorphismProperty C) {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (θ : CohomologyOp F) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    (cooperationalSingleBivariantSetTheory F W).pullback sq
        (θ.toSectionalCooperationalSetElem f s hs) =
      θ.toSectionalCooperationalSetElem f' (pullbackSection sq s hs)
        (pullbackSection_comp sq s hs) := by
  apply CooperationalSetElem.ext
  funext X'' Y'' h' f'' h sq' x
  simp only [cooperationalSingleBivariantSetTheory_pullback_app,
    toSectionalCooperationalSetElem_app]
  rw [pullbackSection_paste_horiz sq' sq s hs]

end CohomologyOpElements

/-! ### Pointed co-operational subtheory -/

section PointedSubtheory

variable {C : Type u} [Category.{v} C]

/-- Zero co-operational bivariant element on `f : X ⟶ Y` induced by a natural family of
distinguished basepoints `pt : ∀ X : C, F.obj (op X)`. -/
def zeroCooperationalSetElem (F : Cᵒᵖ ⥤ Type w) (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    {X Y : C} (f : X ⟶ Y) : CooperationalSetElem F f where
  app {_ Y' _ _ _} _ _ := pt Y'
  naturality {_ _ _ _ _ _ _ _ _ h} _ _ _ := (hpt h).symm

@[simp, grind =] theorem zeroCooperationalSetElem_app (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X)) (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    {X Y : C} (f : X ⟶ Y) {X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (x : F.obj (op X')) :
    (zeroCooperationalSetElem F pt hpt f).app sq x = pt Y' := by rfl

theorem PointedCohomologyOp.zero_toSectionalCooperationalSetElem {F : Cᵒᵖ ⥤ Type w}
    (pt : ∀ X : C, F.obj (op X)) (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    {X Y : C} (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    (PointedCohomologyOp.zero pt hpt).toCohomologyOp.toSectionalCooperationalSetElem f s hs =
      zeroCooperationalSetElem F pt hpt f := by
  apply CooperationalSetElem.ext
  funext X' Y' g' f' g sq u
  rw [CohomologyOp.toSectionalCooperationalSetElem_app, zeroCooperationalSetElem_app]
  change F.map (pullbackSection sq s hs).op
    ((PointedCohomologyOp.zero pt hpt).app (op X') u) = pt Y'
  rw [PointedCohomologyOp.zero_app]
  exact hpt (pullbackSection sq s hs)

variable [HasPullbacks C]

/-- Pointed co-operational bivariant subtheory $\mathbb{B}^{\mathrm{coop}}_0 F^*$, consisting of
co-operational elements preserving `pt` across every Cartesian square. -/
noncomputable def pointedCooperationalSubtheory (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) :
    BivariantSetSubtheory (cooperationalSingleBivariantSetTheory F W) where
  mem {X Y} f :=
    { c : CooperationalSetElem F f |
      ∀ (X' Y' : C) (g' : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y)
        (sq : IsPullback g' f' f g), c.app sq (pt X') = pt Y' }
  prod_mem {X Y Z f g fg} hfg {α β} hα hβ X' Z' u' fg' u sq := by
    have hα' : ∀ (X' Y' : C) (g' : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y)
        (sq : IsPullback g' f' f g), (α : CooperationalSetElem F f).app sq (pt X') = pt Y' := hα
    have hβ' : ∀ (X' Y' : C) (g' : X' ⟶ Y) (f' : X' ⟶ Y') (g'₂ : Y' ⟶ Z)
        (sq : IsPullback g' f' g g'₂), (β : CooperationalSetElem F g).app sq (pt X') = pt Y' := hβ
    change (β : CooperationalSetElem F g).app (sqPb g u)
      ((α : CooperationalSetElem F f).app (isPullback_liftLeft hfg sq) (pt X')) = pt Z'
    rw [hα', hβ']
  pushforward_mem {X Y Z f g fg} hf hfg {α} hα Y' Z' u' g' u sq := by
    have hα' : ∀ (X' Y' : C) (g' : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Z)
        (sq : IsPullback g' f' fg g), (α : CooperationalSetElem F fg).app sq (pt X') = pt Y' := hα
    change (α : CooperationalSetElem F fg).app (hfg ▸ (sqPb f u').paste_vert sq)
      (F.map (pullback.snd f u').op (pt Y')) = pt Z'
    rw [hpt, hα']
  pullback_mem {X' X Y' Y g' f' f g} sq {α} hα X'' Y'' h' f'' h sq' :=
    hα X'' Y'' (h' ≫ _) f'' (h ≫ _) (sq'.paste_horiz sq)
  unit_mem X X' Y' g' f' g sq := by
    rw [cooperationalSingleBivariantSetTheory_unit_app, hpt]

/-- Set-valued bivariant theory $\mathbb{B}^{\mathrm{coop}}_0 F^*$ inherited by
`pointedCooperationalSubtheory`. -/
@[expose] noncomputable def pointedCooperationalTheory (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) :
    BivariantSetTheory.{max u v w} C W (IndependentSquares.allPullbacks C) :=
  (pointedCooperationalSubtheory F pt hpt W).toBivariantSetTheory

@[grind =] theorem mem_pointedCooperationalSubtheory_iff (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) {X Y : C} (f : X ⟶ Y)
    (c : (cooperationalSingleBivariantSetTheory F W).val f) :
    c ∈ (pointedCooperationalSubtheory F pt hpt W).mem f ↔
      ∀ (X' Y' : C) (g' : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y)
        (sq : IsPullback g' f' f g), c.app sq (pt X') = pt Y' := Iff.rfl

theorem zeroCooperationalSetElem_mem_pointedCooperationalSubtheory (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) {X Y : C} (f : X ⟶ Y) :
    zeroCooperationalSetElem F pt hpt f ∈ (pointedCooperationalSubtheory F pt hpt W).mem f :=
  (mem_pointedCooperationalSubtheory_iff F pt hpt W f _).mpr fun _ _ _ _ _ _ ↦ rfl

theorem toSectionalCooperationalSetElem_mem_pointedCooperationalSubtheory {F : Cᵒᵖ ⥤ Type w}
    {pt : ∀ X : C, F.obj (op X)}
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) (θ : PointedCohomologyOp F pt)
    {X Y : C} (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    θ.toCohomologyOp.toSectionalCooperationalSetElem f s hs ∈
      (pointedCooperationalSubtheory F pt hpt W).mem f := by
  refine (mem_pointedCooperationalSubtheory_iff F pt hpt W f _).mpr fun X' Y' g' f' g sq ↦ ?_
  rw [CohomologyOp.toSectionalCooperationalSetElem_app]
  change F.map (pullbackSection sq s hs).op (θ.app (op X') (pt X')) = pt Y'
  rw [θ.app_pt, hpt]

theorem pointedCohomologyOpIdSet_subset_pointedCooperationalSubtheory (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) (X : C) :
    pointedCohomologyOpIdSet F pt X ⊆ (pointedCooperationalSubtheory F pt hpt W).mem (𝟙 X) := by
  rintro _ ⟨θ, rfl⟩
  rw [← θ.toCohomologyOp.toSectionalCooperationalSetElem_id_self X]
  exact toSectionalCooperationalSetElem_mem_pointedCooperationalSubtheory hpt W θ _ _ _

theorem prod_zeroCooperationalSetElem_right (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hfg : f ≫ g = fg) (α : CooperationalSetElem F f) :
    (cooperationalSingleBivariantSetTheory F W).prod hfg α
      (zeroCooperationalSetElem F pt hpt g) = zeroCooperationalSetElem F pt hpt fg := by
  apply CooperationalSetElem.ext; funext _ _ _ _ _ _ _; rfl

theorem prod_zeroCooperationalSetElem_left (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hfg : f ≫ g = fg) {β : CooperationalSetElem F g}
    (hβ : β ∈ (pointedCooperationalSubtheory F pt hpt W).mem g) :
    (cooperationalSingleBivariantSetTheory F W).prod hfg
      (zeroCooperationalSetElem F pt hpt f) β = zeroCooperationalSetElem F pt hpt fg := by
  apply CooperationalSetElem.ext
  funext X' Z' u' fg' u sq x
  have hβ' := (mem_pointedCooperationalSubtheory_iff F pt hpt W g β).mp hβ
  simp [hβ' _ _ _ _ _ (sqPb g u)]

theorem pushforward_zeroCooperationalSetElem (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    {W : MorphismProperty C} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hf : W f) (hfg : f ≫ g = fg) :
    (cooperationalSingleBivariantSetTheory F W).pushforward hf hfg
      (zeroCooperationalSetElem F pt hpt fg) = zeroCooperationalSetElem F pt hpt g := by
  apply CooperationalSetElem.ext; funext _ _ _ _ _ _ _; rfl

theorem pullback_zeroCooperationalSetElem (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) :
    (cooperationalSingleBivariantSetTheory F W).pullback sq
      (zeroCooperationalSetElem F pt hpt f) = zeroCooperationalSetElem F pt hpt f' := by
  apply CooperationalSetElem.ext; funext _ _ _ _ _ _ _; rfl

end PointedSubtheory

/-! ### Naive derived co-operational bivariant subtheory -/

section NaiveDerived

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

/-- Naive derived co-operational bivariant subtheory $\delta\mathbb{B}^{\mathrm{coop}}F^*$,
generated on sectional morphisms by pointed cohomology operations and on non-sectional morphisms by
the zero co-operational element. -/
noncomputable def naiveDerivedSubtheory (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) :
    BivariantSetSubtheory (cooperationalSingleBivariantSetTheory F W) where
  mem {X Y} f :=
    { c : CooperationalSetElem F f |
      (IsSectional f ∧ ∃ (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (θ : PointedCohomologyOp F pt),
        c = θ.toCohomologyOp.toSectionalCooperationalSetElem f s hs) ∨
      (¬ IsSectional f ∧ c = zeroCooperationalSetElem F pt hpt f) }
  prod_mem {X Y Z f g fg} hfg {α β} hα hβ := by
    change _ ∈ _ at hα hβ ⊢
    rcases hβ with ⟨hg, s₂, hs₂, θ₂, rfl⟩ | ⟨_, rfl⟩
    · rcases hα with ⟨hf, s₁, hs₁, θ₁, rfl⟩ | ⟨_, rfl⟩
      · have hfg_sec : IsSectional fg := hfg ▸ hf.comp hg
        have hs₁₂ : (s₂ ≫ s₁) ≫ fg = 𝟙 Z := by
          rw [← hfg, Category.assoc, ← Category.assoc s₁, hs₁, Category.id_comp, hs₂]
        exact Or.inl ⟨hfg_sec, s₂ ≫ s₁, hs₁₂, θ₂ * θ₁,
          CohomologyOp.prod_toSectionalCooperationalSetElem W hfg
            θ₁.toCohomologyOp θ₂.toCohomologyOp s₁ hs₁ s₂ hs₂⟩
      · rw [prod_zeroCooperationalSetElem_left F pt hpt W hfg
          (toSectionalCooperationalSetElem_mem_pointedCooperationalSubtheory hpt W θ₂ g s₂ hs₂)]
        by_cases hfg_sec : IsSectional fg
        · rcases hfg_sec with ⟨s, hs⟩
          exact Or.inl ⟨⟨s, hs⟩, s, hs, PointedCohomologyOp.zero pt hpt,
            (PointedCohomologyOp.zero_toSectionalCooperationalSetElem pt hpt fg s hs).symm⟩
        · exact Or.inr ⟨hfg_sec, rfl⟩
    · rw [prod_zeroCooperationalSetElem_right F pt hpt W hfg α]
      by_cases hfg_sec : IsSectional fg
      · rcases hfg_sec with ⟨s, hs⟩
        exact Or.inl ⟨⟨s, hs⟩, s, hs, PointedCohomologyOp.zero pt hpt,
          (PointedCohomologyOp.zero_toSectionalCooperationalSetElem pt hpt fg s hs).symm⟩
      · exact Or.inr ⟨hfg_sec, rfl⟩
  pushforward_mem {X Y Z f g fg} hf hfg {α} hα := by
    change _ ∈ _ at hα ⊢
    rcases hα with ⟨hfg_sec, s, hs, θ, rfl⟩ | ⟨_, rfl⟩
    · have hg_sec : IsSectional g := IsSectional.of_comp (hfg ▸ hfg_sec)
      exact Or.inl ⟨hg_sec, s ≫ f, by rw [Category.assoc, hfg, hs], θ,
        CohomologyOp.pushforward_toSectionalCooperationalSetElem hf hfg
          θ.toCohomologyOp s hs⟩
    · rw [pushforward_zeroCooperationalSetElem F pt hpt hf hfg]
      by_cases hg_sec : IsSectional g
      · rcases hg_sec with ⟨s, hs⟩
        exact Or.inl ⟨⟨s, hs⟩, s, hs, PointedCohomologyOp.zero pt hpt,
          (PointedCohomologyOp.zero_toSectionalCooperationalSetElem pt hpt g s hs).symm⟩
      · exact Or.inr ⟨hg_sec, rfl⟩
  pullback_mem {X' X Y' Y g' f' f g} sq {α} hα := by
    change _ ∈ _ at hα ⊢
    rcases hα with ⟨hf, s, hs, θ, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl ⟨hf.of_isPullback sq, pullbackSection sq s hs, pullbackSection_comp sq s hs, θ,
        CohomologyOp.pullback_toSectionalCooperationalSetElem W sq
          θ.toCohomologyOp s hs⟩
    · rw [pullback_zeroCooperationalSetElem F pt hpt W sq]
      by_cases hf'_sec : IsSectional f'
      · rcases hf'_sec with ⟨s, hs⟩
        exact Or.inl ⟨⟨s, hs⟩, s, hs, PointedCohomologyOp.zero pt hpt,
          (PointedCohomologyOp.zero_toSectionalCooperationalSetElem pt hpt f' s hs).symm⟩
      · exact Or.inr ⟨hf'_sec, rfl⟩
  unit_mem X :=
    Or.inl ⟨isSectional_id X, 𝟙 X, Category.id_comp (𝟙 X), 1,
      (((1 : CohomologyOp F).toSectionalCooperationalSetElem_id_self X).trans
        (CohomologyOp.one_toCooperationalSetElem (F := F) W X)).symm⟩

/-- Set-valued bivariant theory $\delta\mathbb{B}^{\mathrm{coop}}F^*$ inherited by
`naiveDerivedSubtheory`. -/
@[expose] noncomputable def naiveDerivedTheory (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) :
    BivariantSetTheory.{max u v w} C W (IndependentSquares.allPullbacks C) :=
  (naiveDerivedSubtheory F pt hpt W).toBivariantSetTheory

@[grind =] theorem mem_naiveDerivedSubtheory_iff (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) {X Y : C} (f : X ⟶ Y)
    (c : (cooperationalSingleBivariantSetTheory F W).val f) :
    c ∈ (naiveDerivedSubtheory F pt hpt W).mem f ↔
      (IsSectional f ∧ ∃ (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (θ : PointedCohomologyOp F pt),
        c = θ.toCohomologyOp.toSectionalCooperationalSetElem f s hs) ∨
      (¬ IsSectional f ∧ c = zeroCooperationalSetElem F pt hpt f) := Iff.rfl

theorem zeroCooperationalSetElem_mem_naiveDerivedSubtheory (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) {X Y : C} (f : X ⟶ Y) :
    zeroCooperationalSetElem F pt hpt f ∈ (naiveDerivedSubtheory F pt hpt W).mem f := by
  by_cases hf : IsSectional f
  · rcases hf with ⟨s, hs⟩
    exact Or.inl ⟨⟨s, hs⟩, s, hs, PointedCohomologyOp.zero pt hpt,
      (PointedCohomologyOp.zero_toSectionalCooperationalSetElem pt hpt f s hs).symm⟩
  · exact Or.inr ⟨hf, rfl⟩

theorem naiveDerivedSubtheory_le_pointed (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) :
    naiveDerivedSubtheory F pt hpt W ≤ pointedCooperationalSubtheory F pt hpt W := by
  rintro X Y f c (⟨_, s, hs, θ, rfl⟩ | ⟨_, rfl⟩)
  · exact toSectionalCooperationalSetElem_mem_pointedCooperationalSubtheory hpt W θ f s hs
  · exact zeroCooperationalSetElem_mem_pointedCooperationalSubtheory F pt hpt W f

/-- On identity morphisms `𝟙 X`, the fiber of `naiveDerivedSubtheory` coincides with
`pointedCohomologyOpIdSet F pt X`. -/
theorem naiveDerived_id_eq (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) (X : C) :
    (naiveDerivedSubtheory F pt hpt W).mem (𝟙 X) = pointedCohomologyOpIdSet F pt X := by
  ext c
  constructor
  · rintro (⟨_, s, hs, θ, rfl⟩ | ⟨hnid, _⟩)
    · exact ⟨θ, θ.toCohomologyOp.toSectionalCooperationalSetElem_id X s hs⟩
    · exact absurd (isSectional_id X) hnid
  · rintro ⟨θ, rfl⟩
    exact Or.inl ⟨isSectional_id X, 𝟙 X, Category.id_comp (𝟙 X), θ,
      (θ.toCohomologyOp.toSectionalCooperationalSetElem_id_self X).symm⟩

/-- For a confined sectional morphism `f : X ⟶ Y`, the pushforward image of `naiveDerivedTheory`
into `B(𝟙 Y)` is all of `(naiveDerivedTheory F pt hpt W).val (𝟙 Y)`. -/
theorem pushforwardImage_naiveDerivedTheory_of_isSectional (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) {X Y : C} (f : X ⟶ Y) (hf : W f) (hf_sec : IsSectional f) :
    (naiveDerivedTheory F pt hpt W).pushforwardImage f hf = Set.univ := by
  ext β
  simp only [BivariantSetTheory.mem_pushforwardImage_iff, Set.mem_univ, iff_true]
  have hβ : β.1 ∈ pointedCohomologyOpIdSet F pt Y := by
    rw [← naiveDerived_id_eq F pt hpt W Y]; exact β.2
  rcases hβ with ⟨θ, hθ⟩
  rcases hf_sec with ⟨s, hs⟩
  let α : (naiveDerivedTheory F pt hpt W).val f :=
    ⟨θ.toCohomologyOp.toSectionalCooperationalSetElem f s hs,
      Or.inl ⟨⟨s, hs⟩, s, hs, θ, rfl⟩⟩
  refine ⟨α, Subtype.ext ?_⟩
  rw [BivariantSetTheory.pushforwardToId_def]
  change (cooperationalSingleBivariantSetTheory F W).pushforward hf (Category.comp_id f) α.1 = β.1
  rw [θ.toCohomologyOp.pushforward_toSectionalCooperationalSetElem hf (Category.comp_id f) s hs,
    θ.toCohomologyOp.toSectionalCooperationalSetElem_id, ← hθ]

/-- For a confined non-sectional morphism `f : X ⟶ Y`, the pushforward image of
`naiveDerivedTheory` into `B(𝟙 Y)` collapses to the singleton `{0}`. -/
theorem pushforwardImage_naiveDerivedTheory_of_not_isSectional (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) {X Y : C} (f : X ⟶ Y) (hf : W f) (hnf : ¬ IsSectional f) :
    (naiveDerivedTheory F pt hpt W).pushforwardImage f hf =
      {⟨zeroCooperationalSetElem F pt hpt (𝟙 Y),
        zeroCooperationalSetElem_mem_naiveDerivedSubtheory F pt hpt W (𝟙 Y)⟩} := by
  ext β
  rw [BivariantSetTheory.mem_pushforwardImage_iff]
  change (∃ α, (naiveDerivedTheory F pt hpt W).pushforwardToId f hf α = β) ↔
    β = ⟨zeroCooperationalSetElem F pt hpt (𝟙 Y),
      zeroCooperationalSetElem_mem_naiveDerivedSubtheory F pt hpt W (𝟙 Y)⟩
  constructor
  · rintro ⟨α, rfl⟩
    have hα := α.2
    rw [mem_naiveDerivedSubtheory_iff] at hα
    rcases hα with ⟨hf_sec, _⟩ | ⟨_, hα₀⟩
    · exact absurd hf_sec hnf
    · apply Subtype.ext
      rw [BivariantSetTheory.pushforwardToId_def]
      change (cooperationalSingleBivariantSetTheory F W).pushforward hf (Category.comp_id f) α.1 = _
      rw [hα₀, pushforward_zeroCooperationalSetElem]
  · rintro rfl
    refine ⟨⟨zeroCooperationalSetElem F pt hpt f,
      zeroCooperationalSetElem_mem_naiveDerivedSubtheory F pt hpt W f⟩, ?_⟩
    apply Subtype.ext
    rw [BivariantSetTheory.pushforwardToId_def]
    change (cooperationalSingleBivariantSetTheory F W).pushforward hf (Category.comp_id f) _ = _
    rw [pushforward_zeroCooperationalSetElem]

/-- Dichotomy for the pushforward image of `naiveDerivedTheory` along a confined morphism
`f : X ⟶ Y`: it equals `Set.univ` when `IsSectional f` and `{0}` when `¬ IsSectional f`. -/
theorem pushforwardImage_naiveDerivedTheory (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) {X Y : C} (f : X ⟶ Y) (hf : W f) :
    (IsSectional f ∧ (naiveDerivedTheory F pt hpt W).pushforwardImage f hf = Set.univ) ∨
    (¬ IsSectional f ∧ (naiveDerivedTheory F pt hpt W).pushforwardImage f hf =
      {⟨zeroCooperationalSetElem F pt hpt (𝟙 Y),
        zeroCooperationalSetElem_mem_naiveDerivedSubtheory F pt hpt W (𝟙 Y)⟩}) := by
  by_cases hf_sec : IsSectional f
  · exact Or.inl ⟨hf_sec, pushforwardImage_naiveDerivedTheory_of_isSectional F pt hpt W f hf hf_sec⟩
  · exact Or.inr ⟨hf_sec,
      pushforwardImage_naiveDerivedTheory_of_not_isSectional F pt hpt W f hf hf_sec⟩

end NaiveDerived

/-! ### Relative `T`-compatible subtheory and Grothendieck set transformation -/

section RelativeCompatSet

namespace BivariantSetTheory

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} {indep : IndependentSquares C}

/-- Cartesian product `B₁ × B₂` of two ungraded set-valued bivariant theories on `(C, W, indep)`. -/
@[expose] def prodTheory (B₁ : BivariantSetTheory.{w} C W indep)
    (B₂ : BivariantSetTheory.{w'} C W indep) :
    BivariantSetTheory.{max w w'} C W indep where
  val _ _ f := B₁.val f × B₂.val f
  prod hfg α β := (B₁.prod hfg α.1 β.1, B₂.prod hfg α.2 β.2)
  pushforward hf hfg α := (B₁.pushforward hf hfg α.1, B₂.pushforward hf hfg α.2)
  pullback sq α := (B₁.pullback sq α.1, B₂.pullback sq α.2)
  unit X := (B₁.unit X, B₂.unit X)
  pushforward_id hX _ α := Prod.ext (B₁.pushforward_id hX α.1) (B₂.pushforward_id hX α.2)
  pullback_id sq α := Prod.ext (B₁.pullback_id sq α.1) (B₂.pullback_id sq α.2)
  prod_assoc hfg hgh hfgh₁ hfgh₂ α β γ := Prod.ext
    (B₁.prod_assoc hfg hgh hfgh₁ hfgh₂ α.1 β.1 γ.1)
    (B₂.prod_assoc hfg hgh hfgh₁ hfgh₂ α.2 β.2 γ.2)
  pushforward_comp hf hg hfg hgh hfgh₁ hfgh₂ α := Prod.ext
    (B₁.pushforward_comp hf hg hfg hgh hfgh₁ hfgh₂ α.1)
    (B₂.pushforward_comp hf hg hfg hgh hfgh₁ hfgh₂ α.2)
  pullback_comp sq₁ sq₂ sq₁₂ α :=
    Prod.ext (B₁.pullback_comp sq₁ sq₂ sq₁₂ α.1) (B₂.pullback_comp sq₁ sq₂ sq₁₂ α.2)
  pushforward_prod hf hfg hgh hfgh₁ hfgh₂ α β := Prod.ext
    (B₁.pushforward_prod hf hfg hgh hfgh₁ hfgh₂ α.1 β.1)
    (B₂.pushforward_prod hf hfg hgh hfgh₁ hfgh₂ α.2 β.2)
  pullback_prod sq₁ sq₂ sq₁₂ hfg hfg' α β := Prod.ext
    (B₁.pullback_prod sq₁ sq₂ sq₁₂ hfg hfg' α.1 β.1)
    (B₂.pullback_prod sq₁ sq₂ sq₁₂ hfg hfg' α.2 β.2)
  pushforward_pullback sq₁ sq₂ sq₁₂ hf hf' hfg hfg' α := Prod.ext
    (B₁.pushforward_pullback sq₁ sq₂ sq₁₂ hf hf' hfg hfg' α.1)
    (B₂.pushforward_pullback sq₁ sq₂ sq₁₂ hf hf' hfg hfg' α.2)
  projection_formula sq hg hg' hgh hfh hf'gh hg'fh α β := Prod.ext
    (B₁.projection_formula sq hg hg' hgh hfh hf'gh hg'fh α.1 β.1)
    (B₂.projection_formula sq hg hg' hgh hfh hf'gh hg'fh α.2 β.2)
  prod_unit_right α := Prod.ext (B₁.prod_unit_right α.1) (B₂.prod_unit_right α.2)
  prod_unit_left β := Prod.ext (B₁.prod_unit_left β.1) (B₂.prod_unit_left β.2)
  pullback_unit sq := Prod.ext (B₁.pullback_unit sq) (B₂.pullback_unit sq)

/-- First projection Grothendieck set transformation `B₁ × B₂ → B₁`. -/
def fstTrans (B₁ : BivariantSetTheory.{w} C W indep) (B₂ : BivariantSetTheory.{w'} C W indep) :
    GrothendieckSetTrans (prodTheory B₁ B₂) B₁ where
  app _ α := α.1
  map_prod _ _ _ := rfl
  map_pushforward _ _ _ := rfl
  map_pullback _ _ := rfl

/-- Second projection Grothendieck set transformation `B₁ × B₂ → B₂`. -/
def sndTrans (B₁ : BivariantSetTheory.{w} C W indep) (B₂ : BivariantSetTheory.{w'} C W indep) :
    GrothendieckSetTrans (prodTheory B₁ B₂) B₂ where
  app _ α := α.2
  map_prod _ _ _ := rfl
  map_pushforward _ _ _ := rfl
  map_pullback _ _ := rfl

end BivariantSetTheory

variable {C : Type u} [Category.{v} C] {F G : Cᵒᵖ ⥤ Type w} (T : F ⟶ G)

/-- Compatibility predicate stating that two ungraded co-operational elements `α` (over `F`) and
`β` (over `G`) commute with a natural transformation `T : F ⟶ G` across every pullback square. -/
def CooperationalSetCompat {X Y : C} {f : X ⟶ Y}
    (α : CooperationalSetElem F f) (β : CooperationalSetElem G f) : Prop :=
  ∀ {X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (x : F.obj (op X')),
    T.app (op Y') (α.app sq x) = β.app sq (T.app (op X') x)

@[grind =] theorem cooperationalSetCompat_iff {X Y : C} {f : X ⟶ Y}
    (α : CooperationalSetElem F f) (β : CooperationalSetElem G f) :
    CooperationalSetCompat T α β ↔
      ∀ {X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y}
        (sq : IsPullback g' f' f g) (x : F.obj (op X')),
        T.app (op Y') (α.app sq x) = β.app sq (T.app (op X') x) := Iff.rfl

theorem cooperationalSetCompat_pullback
    {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g)
    {α : CooperationalSetElem F f} {β : CooperationalSetElem G f}
    (h : CooperationalSetCompat T α β) :
    CooperationalSetCompat T
      (CooperationalSetElem.ofCooperationalElem (α.toCooperationalElem.pullback sq))
      (CooperationalSetElem.ofCooperationalElem (β.toCooperationalElem.pullback sq)) :=
  fun {_ _ _ _ _} sq' x ↦ h (sq'.paste_horiz sq) x

/-- Uniqueness of `T`-compatible partners when `T` is objectwise surjective. -/
theorem unique_of_cooperationalSetCompat_of_surjective
    (hT : ∀ X : Cᵒᵖ, Function.Surjective (T.app X))
    {X Y : C} {f : X ⟶ Y} {α : CooperationalSetElem F f} {β₁ β₂ : CooperationalSetElem G f}
    (h₁ : CooperationalSetCompat T α β₁) (h₂ : CooperationalSetCompat T α β₂) :
    β₁ = β₂ := by
  apply CooperationalSetElem.ext
  funext X' Y' g' f' g sq y
  rcases hT (op X') y with ⟨x, rfl⟩
  rw [← h₁ sq x, ← h₂ sq x]

section PullbackCompatSet

variable [HasPullbacks C]

theorem cooperationalSetCompat_unit (W : MorphismProperty C) (X : C) :
    CooperationalSetCompat T
      ((cooperationalSingleBivariantSetTheory F W).unit X)
      ((cooperationalSingleBivariantSetTheory G W).unit X) := by
  intro X' Y' g' f' g sq x
  simp only [cooperationalSingleBivariantSetTheory_unit_app]
  exact types_congr_hom (T.naturality (isoOfIsPullbackId sq).inv.op) x

theorem cooperationalSetCompat_prod (W : MorphismProperty C)
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} (hfg : f ≫ g = fg)
    {α₁ : CooperationalSetElem F f} {β₁ : CooperationalSetElem G f}
    {α₂ : CooperationalSetElem F g} {β₂ : CooperationalSetElem G g}
    (h₁ : CooperationalSetCompat T α₁ β₁) (h₂ : CooperationalSetCompat T α₂ β₂) :
    CooperationalSetCompat T
      ((cooperationalSingleBivariantSetTheory F W).prod hfg α₁ α₂)
      ((cooperationalSingleBivariantSetTheory G W).prod hfg β₁ β₂) := by
  intro X' Z' u' fg' u sq x
  simp only [cooperationalSingleBivariantSetTheory_prod_app]
  rw [h₂, h₁]

theorem cooperationalSetCompat_pushforward {W : MorphismProperty C}
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} (hf : W f) (hfg : f ≫ g = fg)
    {α : CooperationalSetElem F fg} {β : CooperationalSetElem G fg}
    (h : CooperationalSetCompat T α β) :
    CooperationalSetCompat T
      ((cooperationalSingleBivariantSetTheory F W).pushforward hf hfg α)
      ((cooperationalSingleBivariantSetTheory G W).pushforward hf hfg β) := by
  intro Y' Z' u' g' u sq y
  simp only [cooperationalSingleBivariantSetTheory_pushforward_app]
  rw [h]
  exact congrArg (β.app _) (types_congr_hom (T.naturality (pullback.snd f u').op) y)

/-- Relative `T`-compatible bivariant subtheory inside
`naiveDerivedTheory F ptF hptF W × naiveDerivedTheory G ptG hptG W`. -/
noncomputable def naiveDerivedCompatSubtheory
    (ptF : ∀ X : C, F.obj (op X))
    (hptF : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (ptF X) = ptF X')
    (ptG : ∀ X : C, G.obj (op X))
    (hptG : ∀ {X' X : C} (g : X' ⟶ X), G.map g.op (ptG X) = ptG X')
    (W : MorphismProperty C) :
    BivariantSetSubtheory (BivariantSetTheory.prodTheory
      (naiveDerivedTheory F ptF hptF W) (naiveDerivedTheory G ptG hptG W)) where
  mem _ := { p | CooperationalSetCompat T p.1.1 p.2.1 }
  prod_mem hfg _ _ h₁ h₂ := cooperationalSetCompat_prod T W hfg h₁ h₂
  pushforward_mem hf hfg _ h := cooperationalSetCompat_pushforward T hf hfg h
  pullback_mem sq _ h := cooperationalSetCompat_pullback T sq h
  unit_mem X := cooperationalSetCompat_unit T W X

/-- Induced Grothendieck set transformation from `naiveDerivedCompatSubtheory` to
`naiveDerivedTheory G ptG hptG W`. -/
noncomputable def naiveDerivedGrothendieckTrans
    (ptF : ∀ X : C, F.obj (op X))
    (hptF : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (ptF X) = ptF X')
    (ptG : ∀ X : C, G.obj (op X))
    (hptG : ∀ {X' X : C} (g : X' ⟶ X), G.map g.op (ptG X) = ptG X')
    (W : MorphismProperty C) :
    GrothendieckSetTrans
      (naiveDerivedCompatSubtheory T ptF hptF ptG hptG W).toBivariantSetTheory
      (naiveDerivedTheory G ptG hptG W) :=
  (BivariantSetTheory.sndTrans _ _).comp
    (naiveDerivedCompatSubtheory T ptF hptF ptG hptG W).subtypeTrans

/-- First projection from `naiveDerivedCompatSubtheory` to `naiveDerivedTheory F ptF hptF W`. -/
noncomputable def naiveDerivedCompatFstTrans
    (ptF : ∀ X : C, F.obj (op X))
    (hptF : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (ptF X) = ptF X')
    (ptG : ∀ X : C, G.obj (op X))
    (hptG : ∀ {X' X : C} (g : X' ⟶ X), G.map g.op (ptG X) = ptG X')
    (W : MorphismProperty C) :
    GrothendieckSetTrans
      (naiveDerivedCompatSubtheory T ptF hptF ptG hptG W).toBivariantSetTheory
      (naiveDerivedTheory F ptF hptF W) :=
  (BivariantSetTheory.fstTrans _ _).comp
    (naiveDerivedCompatSubtheory T ptF hptF ptG hptG W).subtypeTrans

/-- When `T` is objectwise surjective, `naiveDerivedCompatFstTrans` is componentwise injective. -/
theorem injective_naiveDerivedCompatFstTrans_of_surjective
    (ptF : ∀ X : C, F.obj (op X))
    (hptF : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (ptF X) = ptF X')
    (ptG : ∀ X : C, G.obj (op X))
    (hptG : ∀ {X' X : C} (g : X' ⟶ X), G.map g.op (ptG X) = ptG X')
    (W : MorphismProperty C) (hT : ∀ X : Cᵒᵖ, Function.Surjective (T.app X))
    {X Y : C} (f : X ⟶ Y) :
    Function.Injective ((naiveDerivedCompatFstTrans T ptF hptF ptG hptG W).app f) := by
  rintro ⟨⟨α₁, β₁⟩, h₁⟩ ⟨⟨α₂, β₂⟩, h₂⟩ h_eq
  have h_app : ∀ x : (naiveDerivedCompatSubtheory T ptF hptF ptG hptG W).toBivariantSetTheory.val f,
      (naiveDerivedCompatFstTrans T ptF hptF ptG hptG W).app f x = x.1.1 := fun x ↦ by
    dsimp only [naiveDerivedCompatFstTrans]
    rw [GrothendieckSetTrans.comp_app, BivariantSetSubtheory.subtypeTrans_app]
    rfl
  have hα : α₁ = α₂ := (h_app _).symm.trans (h_eq.trans (h_app _))
  subst hα
  have hβ : β₁ = β₂ :=
    Subtype.ext (unique_of_cooperationalSetCompat_of_surjective T hT h₁ h₂)
  subst hβ
  rfl

/-- Subtheory of `naiveDerivedTheory F ptF hptF W` consisting of elements admitting a `T`-compatible
partner in `naiveDerivedTheory G ptG hptG W`. -/
noncomputable def naiveDerivedDescendableSubtheory
    (ptF : ∀ X : C, F.obj (op X))
    (hptF : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (ptF X) = ptF X')
    (ptG : ∀ X : C, G.obj (op X))
    (hptG : ∀ {X' X : C} (g : X' ⟶ X), G.map g.op (ptG X) = ptG X')
    (W : MorphismProperty C) :
    BivariantSetSubtheory (naiveDerivedTheory F ptF hptF W) where
  mem f :=
    { α | ∃ β : (naiveDerivedTheory G ptG hptG W).val f, CooperationalSetCompat T α.1 β.1 }
  prod_mem hfg := fun ⟨β₁, h₁⟩ ⟨β₂, h₂⟩ ↦
    ⟨(naiveDerivedTheory G ptG hptG W).prod hfg β₁ β₂,
      cooperationalSetCompat_prod T W hfg h₁ h₂⟩
  pushforward_mem hf hfg := fun ⟨β, h⟩ ↦
    ⟨(naiveDerivedTheory G ptG hptG W).pushforward hf hfg β,
      cooperationalSetCompat_pushforward T hf hfg h⟩
  pullback_mem sq := fun ⟨β, h⟩ ↦
    ⟨(naiveDerivedTheory G ptG hptG W).pullback sq β,
      cooperationalSetCompat_pullback T sq h⟩
  unit_mem X :=
    ⟨(naiveDerivedTheory G ptG hptG W).unit X, cooperationalSetCompat_unit T W X⟩

/-- When `T` is objectwise surjective, each `T`-descendable element of `naiveDerivedTheory F`
uniquely determines its compatible partner in `naiveDerivedTheory G`, inducing a unit-preserving
Grothendieck set transformation. -/
noncomputable def naiveDerivedDescendableGrothendieckTrans
    (ptF : ∀ X : C, F.obj (op X))
    (hptF : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (ptF X) = ptF X')
    (ptG : ∀ X : C, G.obj (op X))
    (hptG : ∀ {X' X : C} (g : X' ⟶ X), G.map g.op (ptG X) = ptG X')
    (W : MorphismProperty C) (hT : ∀ X : Cᵒᵖ, Function.Surjective (T.app X)) :
    GrothendieckSetTrans
      (naiveDerivedDescendableSubtheory T ptF hptF ptG hptG W).toBivariantSetTheory
      (naiveDerivedTheory G ptG hptG W) :=
  let huniq {X Y : C} {f : X ⟶ Y} {α : (naiveDerivedTheory F ptF hptF W).val f}
      {β₁ β₂ : (naiveDerivedTheory G ptG hptG W).val f}
      (h₁ : CooperationalSetCompat T α.1 β₁.1) (h₂ : CooperationalSetCompat T α.1 β₂.1) :
      β₁ = β₂ :=
    Subtype.ext (unique_of_cooperationalSetCompat_of_surjective T hT h₁ h₂)
  let B := (naiveDerivedDescendableSubtheory T ptF hptF ptG hptG W).toBivariantSetTheory
  { app := fun _ α ↦ Classical.choose α.2,
    map_prod := fun hfg (α : B.val _) (β : B.val _) ↦
      huniq (Classical.choose_spec (B.prod hfg α β).2)
        (cooperationalSetCompat_prod T W hfg
          (Classical.choose_spec α.2) (Classical.choose_spec β.2)),
    map_pushforward := fun hf hfg (α : B.val _) ↦
      huniq (Classical.choose_spec (B.pushforward hf hfg α).2)
        (cooperationalSetCompat_pushforward T hf hfg (Classical.choose_spec α.2)),
    map_pullback := fun sq (α : B.val _) ↦
      huniq (Classical.choose_spec (B.pullback sq α).2)
        (cooperationalSetCompat_pullback T sq (Classical.choose_spec α.2)) }

theorem preservesUnits_naiveDerivedDescendableGrothendieckTrans
    (ptF : ∀ X : C, F.obj (op X))
    (hptF : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (ptF X) = ptF X')
    (ptG : ∀ X : C, G.obj (op X))
    (hptG : ∀ {X' X : C} (g : X' ⟶ X), G.map g.op (ptG X) = ptG X')
    (W : MorphismProperty C) (hT : ∀ X : Cᵒᵖ, Function.Surjective (T.app X)) :
    (naiveDerivedDescendableGrothendieckTrans T ptF hptF ptG hptG W hT).PreservesUnits := by
  intro X
  let u₀ :
      (naiveDerivedDescendableSubtheory T ptF hptF ptG hptG W).toBivariantSetTheory.val (𝟙 X) :=
    ⟨(naiveDerivedTheory F ptF hptF W).unit X,
      ⟨(naiveDerivedTheory G ptG hptG W).unit X, cooperationalSetCompat_unit T W X⟩⟩
  change Classical.choose u₀.2 = (naiveDerivedTheory G ptG hptG W).unit X
  apply Subtype.ext
  exact unique_of_cooperationalSetCompat_of_surjective T hT
    (Classical.choose_spec u₀.2) (cooperationalSetCompat_unit T W X)

end PullbackCompatSet

end RelativeCompatSet

/-! ### Enlarged sectional co-operational subtheory -/

section EnlargedSectional

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w}

/-- Extension of a co-operational element `c₀ : CooperationalSetElem F (𝟙 X)` along a sectional
morphism `f : X ⟶ Y` (with section `s : Y ⟶ X`, `hs : s ≫ f = 𝟙 Y`) via vertical-identity
squares over `𝟙 X` and pulled-back sections. -/
noncomputable def CooperationalSetElem.toSectional {X Y : C}
    (c₀ : CooperationalSetElem F (𝟙 X)) (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    CooperationalSetElem F f where
  app {_ _ g' _ _} sq u := F.map (pullbackSection sq s hs).op (c₀.app (IsPullback.id_vert g') u)
  naturality {_ _ _ _ h' g' _ _ _ h} sq₁ sq₂ u := by
    let s₁ := pullbackSection sq₁ s hs
    have hs₁ : s₁ ≫ _ = 𝟙 _ := pullbackSection_comp sq₁ s hs
    calc
      F.map (pullbackSection (sq₂.paste_horiz sq₁) s hs).op
          (c₀.app (IsPullback.id_vert (h' ≫ g')) (F.map h'.op u))
        = F.map (pullbackSection sq₂ s₁ hs₁).op
            (F.map h'.op (c₀.app (IsPullback.id_vert g') u)) := by
            rw [pullbackSection_paste_horiz sq₂ sq₁ s hs,
              c₀.naturality (IsPullback.id_vert g') (IsPullback.id_vert h') u]
      _ = F.map (pullbackSection sq₂ s₁ hs₁ ≫ h').op (c₀.app (IsPullback.id_vert g') u) := by
            rw [op_comp, F.map_comp, types_comp_apply]
      _ = F.map (h ≫ s₁).op (c₀.app (IsPullback.id_vert g') u) := by
            rw [pullbackSection_fst]
      _ = F.map h.op (F.map s₁.op (c₀.app (IsPullback.id_vert g') u)) := by
            rw [op_comp, F.map_comp, types_comp_apply]

@[simp, grind =] theorem CooperationalSetElem.toSectional_app {X Y : C}
    (c₀ : CooperationalSetElem F (𝟙 X)) (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y)
    {X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (u : F.obj (op X')) :
    (c₀.toSectional f s hs).app sq u =
      F.map (pullbackSection sq s hs).op (c₀.app (IsPullback.id_vert g') u) := by rfl

theorem CohomologyOp.toCooperationalSetElem_toSectional (θ : CohomologyOp F)
    {X Y : C} (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    (θ.toCooperationalSetElem X).toSectional f s hs =
      θ.toSectionalCooperationalSetElem f s hs := by
  apply CooperationalSetElem.ext
  funext X' Y' g' f' g sq u
  have hinv : (isoOfIsPullbackId (IsPullback.id_vert g')).inv = 𝟙 X' := by
    rw [← cancel_mono (𝟙 X'), isoOfIsPullbackId_inv_snd, Category.id_comp]
  simp [hinv]

/-- On `𝟙 X`, `c₀.toSectional (𝟙 X) s hs` recovers `c₀`. -/
theorem CooperationalSetElem.toSectional_id {X : C}
    (c₀ : CooperationalSetElem F (𝟙 X)) (s : X ⟶ X) (hs : s ≫ 𝟙 X = 𝟙 X) :
    c₀.toSectional (𝟙 X) s hs = c₀ := by
  apply CooperationalSetElem.ext
  funext X' Y' g' f' g sq u
  have : IsIso f' := by rw [← isoOfIsPullbackId_hom sq]; infer_instance
  have hsec : pullbackSection sq s hs = inv f' := by
    rw [← cancel_mono f', pullbackSection_comp, IsIso.inv_hom_id]
  have hbot : inv f' ≫ g' = g := by
    rw [← cancel_epi f', ← Category.assoc, IsIso.hom_inv_id, Category.id_comp,
      ← sq.w, Category.comp_id]
  have hiso := c₀.app_of_iso sq (IsPullback.id_vert g') (Iso.refl X') (asIso f').symm
    (Category.id_comp g') hbot (by simp) u
  simp only [Iso.refl_hom, op_id, map_id, types_id_apply, Iso.symm_hom, asIso_inv] at hiso
  rw [toSectional_app, hsec, hiso]

variable [HasPullbacks C]

private theorem toSectional_mem_pointed (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) {X Y : C} (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y)
    {c₀ : CooperationalSetElem F (𝟙 X)}
    (hc₀ : c₀ ∈ (pointedCooperationalSubtheory F pt hpt W).mem (𝟙 X)) :
    c₀.toSectional f s hs ∈ (pointedCooperationalSubtheory F pt hpt W).mem f := by
  refine (mem_pointedCooperationalSubtheory_iff F pt hpt W f _).mpr fun X' Y' g' f' g sq ↦ ?_
  have hc₀' := (mem_pointedCooperationalSubtheory_iff F pt hpt W (𝟙 X) c₀).mp hc₀
  simp [hc₀' X' X' g' (𝟙 X') g' (IsPullback.id_vert g'), hpt]

private theorem pullback_toSectional (W : MorphismProperty C)
    {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (c₀ : CooperationalSetElem F (𝟙 X))
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    (cooperationalSingleBivariantSetTheory F W).pullback sq (c₀.toSectional f s hs) =
      ((cooperationalSingleBivariantSetTheory F W).pullback (IsPullback.id_vert g') c₀).toSectional
        f' (pullbackSection sq s hs) (pullbackSection_comp sq s hs) := by
  apply CooperationalSetElem.ext
  funext X'' Y'' h' f'' h sq' u
  simp only [cooperationalSingleBivariantSetTheory_pullback_app,
    CooperationalSetElem.toSectional_app]
  rw [pullbackSection_paste_horiz sq' sq s hs]
  congr 1

private theorem pushforward_toSectional {W : MorphismProperty C}
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hf : W f) (hfg : f ≫ g = fg) (c₀ : CooperationalSetElem F (𝟙 X))
    (s : Z ⟶ X) (hs : s ≫ fg = 𝟙 Z) :
    let c₁ := (cooperationalSingleBivariantSetTheory F W).pullback (IsPullback.id_vert (g ≫ s)) c₀
    (cooperationalSingleBivariantSetTheory F W).pushforward hf hfg (c₀.toSectional fg s hs) =
      c₁.toSectional g (s ≫ f) (by rw [Category.assoc, hfg, hs]) := by
  dsimp only
  have hs_g : (s ≫ f) ≫ g = 𝟙 Z := by rw [Category.assoc, hfg, hs]
  apply CooperationalSetElem.ext
  funext Y' Z' u' g' u sq y
  simp only [cooperationalSingleBivariantSetTheory_pushforward_app,
    CooperationalSetElem.toSectional_app]
  let sqV : IsPullback (pullback.fst f u') (pullback.snd f u' ≫ g') fg u :=
    hfg ▸ (sqPb f u').paste_vert sq
  let m := pullbackSection sqV s hs
  let z : F.obj (op (pullback f u')) := F.map (pullback.snd f u').op y
  have hm_fst : m ≫ pullback.fst f u' = u ≫ s := pullbackSection_fst sqV s hs
  have hm_snd : m ≫ pullback.snd f u' = pullbackSection sq (s ≫ f) hs_g :=
    pullbackSection_pushforward_comp hfg sq s hs hs_g
  have hnat := c₀.naturality (IsPullback.id_vert (pullback.fst f u')) (IsPullback.id_vert m) z
  have htop : m ≫ pullback.fst f u' = pullbackSection sq (s ≫ f) hs_g ≫ u' ≫ g ≫ s := by
    calc
      m ≫ pullback.fst f u' = u ≫ s := hm_fst
      _ = u ≫ (s ≫ fg) ≫ s := by rw [hs, Category.id_comp]
      _ = (u ≫ s ≫ f) ≫ g ≫ s := by rw [← hfg]; simp only [Category.assoc]
      _ = pullbackSection sq (s ≫ f) hs_g ≫ u' ≫ g ≫ s := by
          rw [← pullbackSection_fst sq (s ≫ f) hs_g, Category.assoc]
  have hp := c₀.app_congr (X' := Z') (Y' := Z') htop rfl htop
    ((IsPullback.id_vert m).paste_horiz (IsPullback.id_vert (pullback.fst f u')))
    ((IsPullback.id_vert (pullbackSection sq (s ≫ f) hs_g)).paste_horiz
      (IsPullback.id_vert (u' ≫ g ≫ s))) (F.map m.op z)
  have hm_z : F.map m.op z = F.map (pullbackSection sq (s ≫ f) hs_g).op y := by
    change F.map m.op (F.map (pullback.snd f u').op y) = _
    rw [← types_comp_apply _ (F.map _), ← F.map_comp, ← op_comp, hm_snd]
  change F.map m.op (c₀.app (IsPullback.id_vert (pullback.fst f u')) z) =
    F.map (pullbackSection sq (s ≫ f) hs_g).op (c₀.app (IsPullback.id_vert (u' ≫ g ≫ s)) y)
  rw [← hnat, hp, hm_z,
    c₀.naturality (IsPullback.id_vert (u' ≫ g ≫ s))
      (IsPullback.id_vert (pullbackSection sq (s ≫ f) hs_g)) y]

private theorem prod_id_vert_app (W : MorphismProperty C) {X Y : C} (f : X ⟶ Y)
    (c₁ : CooperationalSetElem F (𝟙 X)) (c₂ : CooperationalSetElem F (𝟙 Y))
    {X' : C} (u' : X' ⟶ X) (x : F.obj (op X')) :
    let c₂' : CooperationalSetElem F (𝟙 X) :=
      (cooperationalSingleBivariantSetTheory F W).pullback (IsPullback.id_vert f) c₂
    ((cooperationalSingleBivariantSetTheory F W).prod (Category.id_comp (𝟙 X)) c₁ c₂').app
      (IsPullback.id_vert u') x =
      c₂.app (IsPullback.id_vert (u' ≫ f)) (c₁.app (IsPullback.id_vert u') x) := by
  dsimp only
  let sqL := isPullback_liftLeft (Category.id_comp (𝟙 X)) (IsPullback.id_vert u')
  let sqR := sqPb (𝟙 X) u'
  change c₂.app (sqR.paste_horiz (IsPullback.id_vert f)) (c₁.app sqL x) =
    c₂.app (IsPullback.id_vert (u' ≫ f)) (c₁.app (IsPullback.id_vert u') x)
  let e : X' ≅ pullback (𝟙 X) u' := isoOfIsPullbackId sqL
  have he_hom : e.hom = liftLeft (Category.id_comp (𝟙 X)) (IsPullback.id_vert u') :=
    isoOfIsPullbackId_hom sqL
  have hw_id : (u' ≫ 𝟙 X) ≫ 𝟙 X = 𝟙 X' ≫ u' := by simp
  have h1_iso := c₁.app_of_iso (IsPullback.id_vert u') sqL (Iso.refl X') e
    (Category.id_comp u')
    (by rw [he_hom]; exact ((sqPb (𝟙 X) u').lift_fst _ _ hw_id).trans (Category.comp_id u'))
    (by simp [he_hom]) x
  simp only [Iso.refl_hom, op_id, map_id, types_id_apply] at h1_iso
  have h1 : c₁.app sqL x = F.map e.inv.op (c₁.app (IsPullback.id_vert u') x) := by
    rw [h1_iso, ← types_comp_apply _ (F.map _), ← F.map_comp, ← op_comp, e.inv_hom_id,
      op_id, map_id, types_id_apply]
  have hsnd : e.inv = pullback.snd (𝟙 X) u' := by
    have hlift : e.hom ≫ pullback.snd (𝟙 X) u' = 𝟙 X' := by
      rw [he_hom]; exact (sqPb (𝟙 X) u').lift_snd _ _ hw_id
    rw [← Category.comp_id e.inv, ← hlift, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  rw [h1]
  have h2 := c₂.app_of_iso (sqR.paste_horiz (IsPullback.id_vert f)) (IsPullback.id_vert (u' ≫ f))
    e.symm (Iso.refl X')
    (by simp only [Iso.symm_hom, ← Category.assoc]; rw [isoOfIsPullbackId_inv_fst sqL])
    (Category.id_comp (u' ≫ f)) (by simp [hsnd]) (c₁.app (IsPullback.id_vert u') x)
  simpa using h2

private theorem prod_toSectional (W : MorphismProperty C)
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} (hfg : f ≫ g = fg)
    (c₁ : CooperationalSetElem F (𝟙 X)) (c₂ : CooperationalSetElem F (𝟙 Y))
    (s₁ : Y ⟶ X) (hs₁ : s₁ ≫ f = 𝟙 Y) (s₂ : Z ⟶ Y) (hs₂ : s₂ ≫ g = 𝟙 Z) :
    let c₂' : CooperationalSetElem F (𝟙 X) :=
      (cooperationalSingleBivariantSetTheory F W).pullback (IsPullback.id_vert f) c₂
    let c₁₂ : CooperationalSetElem F (𝟙 X) :=
      (cooperationalSingleBivariantSetTheory F W).prod (Category.id_comp (𝟙 X)) c₁ c₂'
    (cooperationalSingleBivariantSetTheory F W).prod hfg
        (c₁.toSectional f s₁ hs₁) (c₂.toSectional g s₂ hs₂) =
      c₁₂.toSectional fg (s₂ ≫ s₁)
        (by rw [← hfg, Category.assoc, ← Category.assoc s₁, hs₁, Category.id_comp, hs₂]) := by
  dsimp only
  have hs₁₂ : (s₂ ≫ s₁) ≫ fg = 𝟙 Z := by
    rw [← hfg, Category.assoc, ← Category.assoc s₁, hs₁, Category.id_comp, hs₂]
  apply CooperationalSetElem.ext
  funext X' Z' u' fg' u sq x
  let sq₁ := isPullback_liftLeft hfg sq
  let y₀ : F.obj (op X') := c₁.app (IsPullback.id_vert u') x
  have hnat := c₂.naturality (IsPullback.id_vert (u' ≫ f))
    (IsPullback.id_vert (pullbackSection sq₁ s₁ hs₁)) y₀
  have htop : pullback.fst g u = pullbackSection sq₁ s₁ hs₁ ≫ u' ≫ f := by
    rw [← Category.assoc, pullbackSection_fst sq₁ s₁ hs₁, Category.assoc, hs₁, Category.comp_id]
  have hp := c₂.app_congr (X' := pullback g u) (Y' := pullback g u) htop rfl htop
    (IsPullback.id_vert (pullback.fst g u))
    ((IsPullback.id_vert (pullbackSection sq₁ s₁ hs₁)).paste_horiz
      (IsPullback.id_vert (u' ≫ f)))
    (F.map (pullbackSection sq₁ s₁ hs₁).op y₀)
  have hlhs : F.map (pullbackSection (sqPb g u) s₂ hs₂).op
      (c₂.app (IsPullback.id_vert (pullback.fst g u))
        (F.map (pullbackSection sq₁ s₁ hs₁).op y₀)) =
      F.map (pullbackSection sq (s₂ ≫ s₁) hs₁₂).op
        (c₂.app (IsPullback.id_vert (u' ≫ f)) y₀) := by
    rw [hp, hnat, ← types_comp_apply _ (F.map _), ← F.map_comp, ← op_comp,
      pullbackSection_prod_comp hfg sq s₁ hs₁ s₂ hs₂ hs₁₂]
  exact hlhs.trans (congrArg (F.map (pullbackSection sq (s₂ ≫ s₁) hs₁₂).op)
    (prod_id_vert_app W f c₁ c₂ u' x)).symm

private theorem zero_mem_enlargedSectional_aux (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) {X Y : C} (f : X ⟶ Y) :
    (IsSectional f ∧ ∃ (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y)
      (c₀ : CooperationalSetElem F (𝟙 X))
      (_ : c₀ ∈ (pointedCooperationalSubtheory F pt hpt W).mem (𝟙 X)),
      zeroCooperationalSetElem F pt hpt f = c₀.toSectional f s hs) ∨
    (¬ IsSectional f ∧
      zeroCooperationalSetElem F pt hpt f = zeroCooperationalSetElem F pt hpt f) := by
  by_cases hf : IsSectional f
  · rcases hf with ⟨s, hs⟩
    refine Or.inl ⟨⟨s, hs⟩, s, hs,
      (PointedCohomologyOp.zero pt hpt).toCohomologyOp.toCooperationalSetElem X,
      pointedCohomologyOpIdSet_subset_pointedCooperationalSubtheory F pt hpt W X
        ⟨PointedCohomologyOp.zero pt hpt, rfl⟩, ?_⟩
    rw [(PointedCohomologyOp.zero pt hpt).toCohomologyOp.toCooperationalSetElem_toSectional,
      PointedCohomologyOp.zero_toSectionalCooperationalSetElem]
  · exact Or.inr ⟨hf, rfl⟩

/-- Enlarged sectional co-operational bivariant subtheory $\Delta\mathbb{B}^{\mathrm{coop}}F^*$,
obtained by replacing `PointedCohomologyOp` at `𝟙 X` with all pointed co-operational elements
`(pointedCooperationalSubtheory F pt hpt W).mem (𝟙 X)`. -/
noncomputable def enlargedSectionalSubtheory (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) :
    BivariantSetSubtheory (cooperationalSingleBivariantSetTheory F W) where
  mem {X Y} f :=
    { c : CooperationalSetElem F f |
      (IsSectional f ∧ ∃ (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y)
        (c₀ : CooperationalSetElem F (𝟙 X))
        (_ : c₀ ∈ (pointedCooperationalSubtheory F pt hpt W).mem (𝟙 X)),
        c = c₀.toSectional f s hs) ∨
      (¬ IsSectional f ∧ c = zeroCooperationalSetElem F pt hpt f) }
  prod_mem {X Y Z f g fg} hfg {α β} hα hβ := by
    change _ ∈ _ at hα hβ ⊢
    rcases hβ with ⟨hg, s₂, hs₂, c₂, hc₂, rfl⟩ | ⟨_, rfl⟩
    · rcases hα with ⟨hf, s₁, hs₁, c₁, hc₁, rfl⟩ | ⟨_, rfl⟩
      · have hfg_sec : IsSectional fg := hfg ▸ hf.comp hg
        have hs₁₂ : (s₂ ≫ s₁) ≫ fg = 𝟙 Z := by
          rw [← hfg, Category.assoc, ← Category.assoc s₁, hs₁, Category.id_comp, hs₂]
        let c₂' := (cooperationalSingleBivariantSetTheory F W).pullback (IsPullback.id_vert f) c₂
        let c₁₂ := (cooperationalSingleBivariantSetTheory F W).prod (Category.id_comp (𝟙 X)) c₁ c₂'
        have hc₁₂ : c₁₂ ∈ (pointedCooperationalSubtheory F pt hpt W).mem (𝟙 X) :=
          (pointedCooperationalSubtheory F pt hpt W).prod_mem (Category.id_comp (𝟙 X)) hc₁
            ((pointedCooperationalSubtheory F pt hpt W).pullback_mem (IsPullback.id_vert f) hc₂)
        exact Or.inl ⟨hfg_sec, s₂ ≫ s₁, hs₁₂, c₁₂, hc₁₂,
          prod_toSectional W hfg c₁ c₂ s₁ hs₁ s₂ hs₂⟩
      · rw [prod_zeroCooperationalSetElem_left F pt hpt W hfg
          (toSectional_mem_pointed pt hpt W g s₂ hs₂ hc₂)]
        exact zero_mem_enlargedSectional_aux F pt hpt W fg
    · rw [prod_zeroCooperationalSetElem_right F pt hpt W hfg α]
      exact zero_mem_enlargedSectional_aux F pt hpt W fg
  pushforward_mem {X Y Z f g fg} hf hfg {α} hα := by
    change _ ∈ _ at hα ⊢
    rcases hα with ⟨hfg_sec, s, hs, c₀, hc₀, rfl⟩ | ⟨_, rfl⟩
    · have hg_sec : IsSectional g := IsSectional.of_comp (hfg ▸ hfg_sec)
      let c₁ := (cooperationalSingleBivariantSetTheory F W).pullback (IsPullback.id_vert (g ≫ s)) c₀
      have hc₁ : c₁ ∈ (pointedCooperationalSubtheory F pt hpt W).mem (𝟙 Y) :=
        (pointedCooperationalSubtheory F pt hpt W).pullback_mem (IsPullback.id_vert (g ≫ s)) hc₀
      exact Or.inl ⟨hg_sec, s ≫ f, by rw [Category.assoc, hfg, hs], c₁, hc₁,
        pushforward_toSectional hf hfg c₀ s hs⟩
    · rw [pushforward_zeroCooperationalSetElem F pt hpt hf hfg]
      exact zero_mem_enlargedSectional_aux F pt hpt W g
  pullback_mem {X' X Y' Y g' f' f g} sq {α} hα := by
    change _ ∈ _ at hα ⊢
    rcases hα with ⟨hf, s, hs, c₀, hc₀, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl ⟨hf.of_isPullback sq, pullbackSection sq s hs, pullbackSection_comp sq s hs,
        (cooperationalSingleBivariantSetTheory F W).pullback (IsPullback.id_vert g') c₀,
        (pointedCooperationalSubtheory F pt hpt W).pullback_mem (IsPullback.id_vert g') hc₀,
        pullback_toSectional W sq c₀ s hs⟩
    · rw [pullback_zeroCooperationalSetElem F pt hpt W sq]
      exact zero_mem_enlargedSectional_aux F pt hpt W f'
  unit_mem X :=
    Or.inl ⟨isSectional_id X, 𝟙 X, Category.id_comp (𝟙 X),
      (cooperationalSingleBivariantSetTheory F W).unit X,
      (pointedCooperationalSubtheory F pt hpt W).unit_mem X,
      (((cooperationalSingleBivariantSetTheory F W).unit X).toSectional_id (𝟙 X)
        (Category.id_comp (𝟙 X))).symm⟩

/-- Set-valued bivariant theory $\Delta\mathbb{B}^{\mathrm{coop}}F^*$ inherited by
`enlargedSectionalSubtheory`. -/
@[expose] noncomputable def enlargedSectionalTheory (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) :
    BivariantSetTheory.{max u v w} C W (IndependentSquares.allPullbacks C) :=
  (enlargedSectionalSubtheory F pt hpt W).toBivariantSetTheory

@[grind =] theorem mem_enlargedSectionalSubtheory_iff (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) {X Y : C} (f : X ⟶ Y)
    (c : (cooperationalSingleBivariantSetTheory F W).val f) :
    c ∈ (enlargedSectionalSubtheory F pt hpt W).mem f ↔
      (IsSectional f ∧ ∃ (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y)
        (c₀ : CooperationalSetElem F (𝟙 X))
        (_ : c₀ ∈ (pointedCooperationalSubtheory F pt hpt W).mem (𝟙 X)),
        c = c₀.toSectional f s hs) ∨
      (¬ IsSectional f ∧ c = zeroCooperationalSetElem F pt hpt f) := Iff.rfl

theorem enlargedSectionalSubtheory_le_pointed (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) :
    enlargedSectionalSubtheory F pt hpt W ≤ pointedCooperationalSubtheory F pt hpt W := by
  rintro X Y f c (⟨_, s, hs, c₀, hc₀, rfl⟩ | ⟨_, rfl⟩)
  · exact toSectional_mem_pointed pt hpt W f s hs hc₀
  · exact zeroCooperationalSetElem_mem_pointedCooperationalSubtheory F pt hpt W f

/-- On identity morphisms `𝟙 X`, the fiber of `enlargedSectionalSubtheory` coincides with
`(pointedCooperationalSubtheory F pt hpt W).mem (𝟙 X)`. -/
theorem enlargedSectional_id_eq (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) (X : C) :
    (enlargedSectionalSubtheory F pt hpt W).mem (𝟙 X) =
      (pointedCooperationalSubtheory F pt hpt W).mem (𝟙 X) := by
  ext c
  constructor
  · exact fun hc ↦ enlargedSectionalSubtheory_le_pointed F pt hpt W (𝟙 X) hc
  · intro hc
    exact Or.inl ⟨isSectional_id X, 𝟙 X, Category.id_comp (𝟙 X), c, hc,
      (c.toSectional_id (𝟙 X) (Category.id_comp (𝟙 X))).symm⟩

/-- Inclusion $\delta\mathbb{B}^{\mathrm{coop}}F^* \le \Delta\mathbb{B}^{\mathrm{coop}}F^*$. -/
theorem naiveDerived_le_enlargedSectional (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C) :
    naiveDerivedSubtheory F pt hpt W ≤ enlargedSectionalSubtheory F pt hpt W := by
  rintro X Y f c (⟨hf, s, hs, θ, rfl⟩ | ⟨hnf, rfl⟩)
  · refine Or.inl ⟨hf, s, hs, θ.toCohomologyOp.toCooperationalSetElem X, ?_,
      (θ.toCohomologyOp.toCooperationalSetElem_toSectional f s hs).symm⟩
    exact pointedCohomologyOpIdSet_subset_pointedCooperationalSubtheory F pt hpt W X ⟨θ, rfl⟩
  · exact Or.inr ⟨hnf, rfl⟩

end EnlargedSectional

/-! ### Slice multiplication and strict inclusion on `Type` -/

section SliceMultiplicationAndSeparation

variable {C : Type u} [Category.{v} C]

/-- Co-operational element on `𝟙 X` constructed from a natural binary operation `mul` on `F` and
an element `a : F.obj (op X)`, sending `(g', f', 𝟙 X, g)` and `u` to
`mul Y' (((f')⁻¹)^* u) (g^* a)`. -/
noncomputable def sliceMulCooperationalSetElem (F : Cᵒᵖ ⥤ Type w)
    (mul : ∀ (Y : C), F.obj (op Y) → F.obj (op Y) → F.obj (op Y))
    (hmul : ∀ {Y' Y : C} (g : Y' ⟶ Y) (x y : F.obj (op Y)),
      F.map g.op (mul Y x y) = mul Y' (F.map g.op x) (F.map g.op y))
    (X : C) (a : F.obj (op X)) : CooperationalSetElem F (𝟙 X) where
  app {_ Y' _ _ g} sq u :=
    mul Y' (F.map (isoOfIsPullbackId sq).inv.op u) (F.map g.op a)
  naturality {_ _ Y'' Y' h' _ _ _ g h} sq₁ sq₂ u := by
    have hinv := inv_pullback_id_natural sq₁ sq₂
    calc
      mul Y'' (F.map (isoOfIsPullbackId (sq₂.paste_horiz sq₁)).inv.op (F.map h'.op u))
          (F.map (h ≫ g).op a)
        = mul Y'' (F.map (h ≫ (isoOfIsPullbackId sq₁).inv).op u) (F.map (h ≫ g).op a) := by
            rw [← types_comp_apply _ (F.map _), ← F.map_comp, ← op_comp, hinv]
      _ = mul Y'' (F.map h.op (F.map (isoOfIsPullbackId sq₁).inv.op u))
            (F.map h.op (F.map g.op a)) := by
            rw [op_comp, F.map_comp, types_comp_apply, op_comp, F.map_comp, types_comp_apply]
      _ = F.map h.op (mul Y' (F.map (isoOfIsPullbackId sq₁).inv.op u) (F.map g.op a)) :=
            (hmul h _ _).symm

@[simp, grind =] theorem sliceMulCooperationalSetElem_app (F : Cᵒᵖ ⥤ Type w)
    (mul : ∀ (Y : C), F.obj (op Y) → F.obj (op Y) → F.obj (op Y))
    (hmul : ∀ {Y' Y : C} (g : Y' ⟶ Y) (x y : F.obj (op Y)),
      F.map g.op (mul Y x y) = mul Y' (F.map g.op x) (F.map g.op y))
    (X : C) (a : F.obj (op X)) {X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ X}
    (sq : IsPullback g' f' (𝟙 X) g) (u : F.obj (op X')) :
    (sliceMulCooperationalSetElem F mul hmul X a).app sq u =
      mul Y' (F.map (isoOfIsPullbackId sq).inv.op u) (F.map g.op a) := by rfl

theorem sliceMulCooperationalSetElem_mem_pointedCooperationalSubtheory [HasPullbacks C]
    (F : Cᵒᵖ ⥤ Type w) (pt : ∀ X : C, F.obj (op X))
    (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (W : MorphismProperty C)
    (mul : ∀ (Y : C), F.obj (op Y) → F.obj (op Y) → F.obj (op Y))
    (hmul : ∀ {Y' Y : C} (g : Y' ⟶ Y) (x y : F.obj (op Y)),
      F.map g.op (mul Y x y) = mul Y' (F.map g.op x) (F.map g.op y))
    (hpt_mul : ∀ (Y : C) (y : F.obj (op Y)), mul Y (pt Y) y = pt Y)
    (X : C) (a : F.obj (op X)) :
    sliceMulCooperationalSetElem F mul hmul X a ∈
      (pointedCooperationalSubtheory F pt hpt W).mem (𝟙 X) := by
  refine (mem_pointedCooperationalSubtheory_iff F pt hpt W (𝟙 X) _).mpr fun X' Y' g' f' g sq ↦ ?_
  rw [sliceMulCooperationalSetElem_app, hpt, hpt_mul]

private theorem isoOfIsPullbackId_id_horiz_inv (X : C) :
    (isoOfIsPullbackId (IsPullback.id_horiz (𝟙 X))).inv = 𝟙 X := by
  rw [← cancel_mono (𝟙 X), isoOfIsPullbackId_inv_snd, Category.id_comp]

/-- Injectivity of `sliceMulCooperationalSetElem F mul hmul X` in the parameter `a : F.obj (op X)`
whenever `mul` admits a left unit `one`. -/
theorem injective_sliceMulCooperationalSetElem (F : Cᵒᵖ ⥤ Type w)
    (mul : ∀ (Y : C), F.obj (op Y) → F.obj (op Y) → F.obj (op Y))
    (hmul : ∀ {Y' Y : C} (g : Y' ⟶ Y) (x y : F.obj (op Y)),
      F.map g.op (mul Y x y) = mul Y' (F.map g.op x) (F.map g.op y))
    (one : ∀ (Y : C), F.obj (op Y))
    (one_mul : ∀ (Y : C) (y : F.obj (op Y)), mul Y (one Y) y = y) (X : C) :
    Function.Injective (sliceMulCooperationalSetElem F mul hmul X) := by
  intro a₁ a₂ h
  have hev := congrArg (fun c : CooperationalSetElem F (𝟙 X) ↦
    c.app (IsPullback.id_horiz (𝟙 X)) (one X)) h
  simpa [isoOfIsPullbackId_id_horiz_inv, one_mul] using hev

/-- If `a : F.obj (op X)` is not invariant under some endomorphism `k : X ⟶ X`, then
`sliceMulCooperationalSetElem F mul hmul X a` does not arise from any global cohomology operation
in `CohomologyOp F`. -/
theorem sliceMulCooperationalSetElem_not_mem_cohomologyOpIdSet (F : Cᵒᵖ ⥤ Type w)
    (mul : ∀ (Y : C), F.obj (op Y) → F.obj (op Y) → F.obj (op Y))
    (hmul : ∀ {Y' Y : C} (g : Y' ⟶ Y) (x y : F.obj (op Y)),
      F.map g.op (mul Y x y) = mul Y' (F.map g.op x) (F.map g.op y))
    (one : ∀ (Y : C), F.obj (op Y))
    (one_mul : ∀ (Y : C) (y : F.obj (op Y)), mul Y (one Y) y = y)
    {X : C} {a : F.obj (op X)} (hk : ∃ k : X ⟶ X, F.map k.op a ≠ a) :
    sliceMulCooperationalSetElem F mul hmul X a ∉ cohomologyOpIdSet F X := by
  rintro ⟨θ, hθ⟩
  rcases hk with ⟨k, hka⟩
  have h1 := congrArg (fun c : CooperationalSetElem F (𝟙 X) ↦
    c.app (IsPullback.id_horiz (𝟙 X)) (one X)) hθ
  have h2 := congrArg (fun c : CooperationalSetElem F (𝟙 X) ↦
    c.app (IsPullback.id_vert k) (one X)) hθ
  have hinv_v : (isoOfIsPullbackId (IsPullback.id_vert k)).inv = 𝟙 X := by
    rw [← cancel_mono (𝟙 X), isoOfIsPullbackId_inv_snd, Category.id_comp]
  simp only [sliceMulCooperationalSetElem_app, CohomologyOp.toCooperationalSetElem_app,
    isoOfIsPullbackId_id_horiz_inv, hinv_v, op_id, map_id, types_id_apply, one_mul] at h1 h2
  exact hka (h2.trans h1.symm)

private theorem exists_type_pointed_separation :
    ∃ (F : Typeᵒᵖ ⥤ Type) (pt : ∀ Y : Type, F.obj (op Y))
      (hpt : ∀ {Y' Y : Type} (g : Y' ⟶ Y), F.map g.op (pt Y) = pt Y')
      (c : CooperationalSetElem F (𝟙 Bool)),
      (∀ (W : MorphismProperty Type), c ∈ (pointedCooperationalSubtheory F pt hpt W).mem (𝟙 Bool)) ∧
        c ∉ pointedCohomologyOpIdSet F pt Bool := by
  let F : Typeᵒᵖ ⥤ Type :=
    { obj := fun Y ↦ Y.unop → Bool
      map := fun g ↦ TypeCat.ofHom fun (u : _ → Bool) ↦ u ∘ g.unop
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let pt : ∀ Y : Type, F.obj (op Y) := fun _ _ ↦ false
  have hpt : ∀ {Y' Y : Type} (g : Y' ⟶ Y), F.map g.op (pt Y) = pt Y' := fun _ ↦ rfl
  let mul : ∀ (Y : Type), F.obj (op Y) → F.obj (op Y) → F.obj (op Y) :=
    fun _ u v y ↦ u y && v y
  have hmul : ∀ {Y' Y : Type} (g : Y' ⟶ Y) (x y : F.obj (op Y)),
      F.map g.op (mul Y x y) = mul Y' (F.map g.op x) (F.map g.op y) := fun _ _ _ ↦ rfl
  let one : ∀ Y : Type, F.obj (op Y) := fun _ _ ↦ true
  have one_mul : ∀ (Y : Type) (y : F.obj (op Y)), mul Y (one Y) y = y := by
    intro Y y; funext b; simp [mul, one]
  have pt_mul : ∀ (Y : Type) (y : F.obj (op Y)), mul Y (pt Y) y = pt Y := by
    intro Y y; funext b; simp [mul, pt]
  let a : F.obj (op Bool) := id
  let k : Bool ⟶ Bool := TypeCat.ofHom fun _ ↦ false
  have hk : ∃ k' : Bool ⟶ Bool, F.map k'.op a ≠ a :=
    ⟨k, fun h ↦ by have htrue := congrFun h true; cases htrue⟩
  let c := sliceMulCooperationalSetElem F mul hmul Bool a
  refine ⟨F, pt, hpt, c,
    fun W ↦ sliceMulCooperationalSetElem_mem_pointedCooperationalSubtheory F pt hpt W
      mul hmul pt_mul Bool a,
    fun hc ↦ sliceMulCooperationalSetElem_not_mem_cohomologyOpIdSet F mul hmul one one_mul hk
      (pointedCohomologyOpIdSet_subset_cohomologyOpIdSet F pt Bool hc)⟩

/-- Concrete witness on `Type` (`X = Bool`, `F(Y) = Y → Bool`) showing that
`pointedCohomologyOpIdSet F pt Bool` is a proper subset of `Set.univ`. -/
theorem exists_pointedCohomologyOpIdSet_ne_univ :
    ∃ (F : Typeᵒᵖ ⥤ Type) (pt : ∀ Y : Type, F.obj (op Y)) (X : Type),
      pointedCohomologyOpIdSet F pt X ≠ Set.univ := by
  rcases exists_type_pointed_separation with ⟨F, pt, _, c, _, hc_not⟩
  exact ⟨F, pt, Bool, fun huniv ↦ hc_not (huniv ▸ Set.mem_univ c)⟩

/-- Concrete witness on `Type` (`X = Bool`, `F(Y) = Y → Bool`) showing that the inclusion
`naiveDerivedSubtheory F pt hpt W ≤ enlargedSectionalSubtheory F pt hpt W` is strict. -/
theorem exists_naiveDerivedSubtheory_ne_enlargedSectionalSubtheory
    (W : MorphismProperty Type) :
    ∃ (F : Typeᵒᵖ ⥤ Type) (pt : ∀ Y : Type, F.obj (op Y))
      (hpt : ∀ {Y' Y : Type} (g : Y' ⟶ Y), F.map g.op (pt Y) = pt Y'),
      naiveDerivedSubtheory F pt hpt W ≠ enlargedSectionalSubtheory F pt hpt W := by
  rcases exists_type_pointed_separation with ⟨F, pt, hpt, c, hc_pointed, hc_not⟩
  refine ⟨F, pt, hpt, fun heq ↦ hc_not ?_⟩
  have hc_enlarged : c ∈ (enlargedSectionalSubtheory F pt hpt W).mem (𝟙 Bool) := by
    rw [enlargedSectional_id_eq]; exact hc_pointed W
  rw [← heq, naiveDerived_id_eq] at hc_enlarged
  exact hc_enlarged

end SliceMultiplicationAndSeparation

end PaperLib.CategoryTheory
