module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.EnrichedPresentable
public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic

/-!
# Sub-thickenings of Simplicial Thickenings and Unified Pushouts

For a nontrivial bounded linearly ordered set `J` and a subcomplex `A` of the extreme mapping space
`Hom_{ℭ[Δ^J]}(⊥, ⊤)` containing all non-trivial interior composites (`ContainsInteriorComp A`),
this file constructs the simplicially enriched subcategory `SubThickening J A hA` of
`SimplicialThickening J` whose mapping spaces agree with `SimplicialThickening J` everywhere except
at `(⊥, ⊤)`, where it is `A`.

The main results are:
* `SubThickening.isPushout_homOfLE`: for any `A ≤ B` satisfying `ContainsInteriorComp`, the
  inclusion `SubThickening J A hA ↪ SubThickening J B hB` is a pushout of
  `twoObjCatFunctor.map (SSet.Subcomplex.homOfLE hAB)`.
* `preservesPushout_twoObjCatFunctor`: the free two-object simplicial category functor
  `twoObjCatFunctor : SSet.{u} ⥤ EnrichedCat.{u, u + 1, u} SSet.{u}` preserves pushout squares.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory CartesianMonoidalCategory
  Opposite Simplicial

universe u

namespace CategoryTheory.EnrichedCat

/-! ### 0. Helpers for `EnrichedCat SSet` morphisms -/

/-- Bundle an `EnrichedFunctor` as a morphism in `EnrichedCat.{u, u + 1, u} SSet.{u}`. -/
@[expose] def homOfFunctor {C D : Type u} [EnrichedCategory SSet.{u} C]
    [EnrichedCategory SSet.{u} D] (F : EnrichedFunctor SSet.{u} C D) :
    EnrichedCat.of SSet.{u} C ⟶ EnrichedCat.of SSet.{u} D := F

/-- View a morphism in `EnrichedCat.{u, u + 1, u} SSet.{u}` as an `EnrichedFunctor`. -/
@[expose] def functorOfHom {C D : EnrichedCat.{u, u + 1, u} SSet.{u}} (F : C ⟶ D) :
    EnrichedFunctor SSet.{u} C D := F

lemma homOfFunctor_def {C D : Type u} [EnrichedCategory SSet.{u} C]
    [EnrichedCategory SSet.{u} D] (F : EnrichedFunctor SSet.{u} C D) :
    homOfFunctor F = F := rfl

lemma functorOfHom_def {C D : EnrichedCat.{u, u + 1, u} SSet.{u}} (F : C ⟶ D) :
    functorOfHom F = F := rfl

lemma homOfFunctor_obj {C D : Type u} [EnrichedCategory SSet.{u} C]
    [EnrichedCategory SSet.{u} D] (F : EnrichedFunctor SSet.{u} C D) (x : C) :
    (homOfFunctor F).obj x = F.obj x := rfl

lemma homOfFunctor_map {C D : Type u} [EnrichedCategory SSet.{u} C]
    [EnrichedCategory SSet.{u} D] (F : EnrichedFunctor SSet.{u} C D) (x y : C) :
    (homOfFunctor F).map x y = F.map x y := rfl

lemma homOfFunctor_id (C : Type u) [EnrichedCategory SSet.{u} C] :
    homOfFunctor (EnrichedFunctor.id SSet.{u} C) = 𝟙 (EnrichedCat.of SSet.{u} C) :=
  rfl

lemma homOfFunctor_comp {C D E : Type u} [EnrichedCategory SSet.{u} C]
    [EnrichedCategory SSet.{u} D] [EnrichedCategory SSet.{u} E]
    (F : EnrichedFunctor SSet.{u} C D) (G : EnrichedFunctor SSet.{u} D E) :
    homOfFunctor (F.comp SSet.{u} G) = homOfFunctor F ≫ homOfFunctor G :=
  (EnrichedCat.comp_eq (homOfFunctor F) (homOfFunctor G)).symm

lemma functorOfHom_comp {C D E : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (F : C ⟶ D) (G : D ⟶ E) :
    functorOfHom (F ≫ G) = (functorOfHom F).comp SSet.{u} (functorOfHom G) :=
  EnrichedCat.comp_eq F G

lemma twoObjCatHomEquiv_map_comp {K L : SSet.{u}}
    (C : EnrichedCat.{u, u + 1, u} SSet.{u}) (g : K ⟶ L)
    (F : twoObjCatFunctor.obj L ⟶ C) :
    twoObjCatHomEquiv K C (twoObjCatFunctor.map g ≫ F) =
      ⟨(twoObjCatHomEquiv L C F).1, (twoObjCatHomEquiv L C F).2.1,
        g ≫ (twoObjCatHomEquiv L C F).2.2⟩ :=
  twoObjCatHomEquiv_naturality_left C g F

lemma twoObjCatHomEquiv_comp_right {K : SSet.{u}}
    {C D : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (F : twoObjCatFunctor.obj K ⟶ C) (H : C ⟶ D) :
    twoObjCatHomEquiv K D (F ≫ H) =
      ⟨H.obj (twoObjCatHomEquiv K C F).1, H.obj (twoObjCatHomEquiv K C F).2.1,
        (twoObjCatHomEquiv K C F).2.2 ≫ H.map _ _⟩ :=
  twoObjCatHomEquiv_naturality_right K F H

lemma twoObjCat_triple_eq {K : SSet.{u}} {C : EnrichedCat.{u, u + 1, u} SSet.{u}}
    {x₁ x₂ y₁ y₂ : C} {m₁ : K ⟶ (x₁ ⟶[SSet.{u}] y₁)} {m₂ : K ⟶ (x₂ ⟶[SSet.{u}] y₂)}
    (h : (⟨x₁, y₁, m₁⟩ : Σ x y : C, K ⟶ (x ⟶[SSet.{u}] y)) = ⟨x₂, y₂, m₂⟩) :
    ∃ (hx : x₁ = x₂) (hy : y₁ = y₂),
      m₁ ≫ eqToHom (by rw [hx, hy]) = m₂ := by
  obtain rfl : x₁ = x₂ := congrArg Sigma.fst h
  have h2 := eq_of_heq (Sigma.ext_iff.1 h).2
  obtain rfl : y₁ = y₂ := congrArg Sigma.fst h2
  exact ⟨rfl, rfl, by
    simpa only [eqToHom_refl, Category.comp_id] using eq_of_heq (Sigma.ext_iff.1 h2).2⟩

lemma twoObjCat_triple_ext {K : SSet.{u}} {C : EnrichedCat.{u, u + 1, u} SSet.{u}}
    {x₁ x₂ y₁ y₂ : C} {m₁ : K ⟶ (x₁ ⟶[SSet.{u}] y₁)} {m₂ : K ⟶ (x₂ ⟶[SSet.{u}] y₂)}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hm : m₁ ≫ eqToHom (by rw [hx, hy]) = m₂) :
    (⟨x₁, y₁, m₁⟩ : Σ x y : C, K ⟶ (x ⟶[SSet.{u}] y)) = ⟨x₂, y₂, m₂⟩ := by
  subst hx hy
  simp only [eqToHom_refl, Category.comp_id] at hm
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq hm)))

private lemma eqToHom_cancel_left {C : Type*} [Category C] {X Y Z : C}
    (h : X = Y) (f : X ⟶ Z) :
    eqToHom h ≫ eqToHom h.symm ≫ f = f := by
  subst h; simp

private lemma eqToHom_cancel_right {C : Type*} [Category C] {X Y Z : C}
    (h : Y = Z) (f : X ⟶ Y) :
    (f ≫ eqToHom h) ≫ eqToHom h.symm = f := by
  subst h; simp

private lemma eqToHom_cancel_both {C : Type*} [Category C] {W X Y Z : C}
    (h1 : W = X) (h2 : Z = Y) (f : X ⟶ Y) :
    eqToHom h1.symm ≫ (eqToHom h1 ≫ f ≫ eqToHom h2.symm) ≫ eqToHom h2 = f := by
  subst h1 h2; simp

private lemma eqToHom_sandwich_trans {C : Type*} [Category C] {W X Y Z U : C}
    (h1 : W = X) (h2 : Y = Z) (h3 : Z = U) (f : X ⟶ Y) :
    eqToHom h1.symm ≫ (eqToHom h1 ≫ f) ≫ eqToHom h2 ≫ eqToHom h3 =
      f ≫ eqToHom (h2.trans h3) := by
  subst h1 h2 h3; simp

private lemma eqToHom_comp_trans {C : Type*} [Category C] {W X Y Z U : C}
    (f : W ⟶ X) (g : X ⟶ Y) (h1 : Y = Z) (h2 : Z = U) :
    f ≫ g ≫ eqToHom (h1.trans h2) = ((f ≫ g) ≫ eqToHom h1) ≫ eqToHom h2 := by
  subst h1 h2; simp


/-! ### 2. Subcategories of `SimplicialThickening J` and Unified Pushout Theorem -/

section SubThickening

section SubHom

variable {J : Type u} [LinearOrder J] [BoundedOrder J]

/-- A subcomplex `A` of `Hom_{ℭ[Δ^J]}(⊥, ⊤)` contains all non-trivial interior composites if for
every `⊥ < y < ⊤`, the composition map `Hom(⊥, y) ⊗ Hom(y, ⊤) ⟶ Hom(⊥, ⊤)` lands in `A`. -/
@[expose] def ContainsInteriorComp
    (A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex) :
    Prop :=
  ∀ (y : J), ⊥ < y → y < ⊤ →
    SSet.Subcomplex.range
      (eComp SSet.{u} (SimplicialThickening.mk (⊥ : J)) (.mk y) (.mk (⊤ : J))) ≤ A

/-- `ContainsInteriorComp ⊤` holds trivially. -/
lemma containsInteriorComp_top :
    ContainsInteriorComp
      (⊤ : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
        SimplicialThickening.mk (⊤ : J)).Subcomplex) :=
  fun _ _ _ ↦ le_top

/-- The hom-subcomplexes of `SubThickening J A`: `A` at `(⊥, ⊤)` and `⊤` everywhere else. -/
@[expose] def subHom
    (A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex)
    (x y : J) :
    (SimplicialThickening.mk x ⟶[SSet.{u}] SimplicialThickening.mk y).Subcomplex :=
  if h : x = ⊥ ∧ y = ⊤ then h.1.symm ▸ h.2.symm ▸ A else ⊤

@[simp] lemma subHom_bot_top
    (A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex) :
    subHom A (⊥ : J) ⊤ = A := by
  simp [subHom]

lemma subHom_eq_top
    (A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex)
    {x y : J} (h : ¬(x = ⊥ ∧ y = ⊤)) :
    subHom A x y = ⊤ :=
  dite_eq_right h

lemma isIso_subHom_ι
    (A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex)
    {x y : J} (h : ¬(x = ⊥ ∧ y = ⊤)) :
    IsIso (subHom A x y).ι := by
  rw [subHom_eq_top A h, ← SSet.Subcomplex.topIso_hom]
  infer_instance

lemma isIso_subHom_top_ι (x y : J) :
    IsIso (subHom (⊤ : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex) x y).ι := by
  by_cases h : x = ⊥ ∧ y = ⊤
  · obtain ⟨rfl, rfl⟩ := h
    rw [subHom_bot_top, ← SSet.Subcomplex.topIso_hom]
    infer_instance
  · exact isIso_subHom_ι _ h

lemma subHom_le_subHom
    {A B : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex} (hAB : A ≤ B) (x y : J) :
    subHom A x y ≤ subHom B x y := by
  by_cases h : x = ⊥ ∧ y = ⊤
  · obtain ⟨rfl, rfl⟩ := h
    simpa only [subHom_bot_top] using hAB
  · rw [subHom_eq_top A h, subHom_eq_top B h]

private lemma isIso_homOfLE_subHom
    {A B : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex} (hAB : A ≤ B)
    {x y : J} (hxy : ¬(x = ⊥ ∧ y = ⊤)) :
    IsIso (SSet.Subcomplex.homOfLE (subHom_le_subHom hAB x y)) := by
  let _ : IsIso (subHom A x y).ι := isIso_subHom_ι A hxy
  let _ : IsIso (subHom B x y).ι := isIso_subHom_ι B hxy
  have hcomp : SSet.Subcomplex.homOfLE (subHom_le_subHom hAB x y) ≫ (subHom B x y).ι =
      (subHom A x y).ι := SSet.Subcomplex.homOfLE_ι _
  have : IsIso (SSet.Subcomplex.homOfLE (subHom_le_subHom hAB x y) ≫ (subHom B x y).ι) := by
    rw [hcomp]; infer_instance
  exact IsIso.of_isIso_comp_right (SSet.Subcomplex.homOfLE (subHom_le_subHom hAB x y))
    (subHom B x y).ι

lemma eqToHom_subcomplex_ι {X : SSet.{u}} {A B : X.Subcomplex} (h : A = B) :
    eqToHom (congrArg SSet.Subcomplex.toSSet h) ≫ B.ι = A.ι := by
  subst h
  simp

private lemma homOfLE_subHom_bot_top_eqToHom
    {A B : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex} (hAB : A ≤ B) :
    SSet.Subcomplex.homOfLE (subHom_le_subHom hAB (⊥ : J) ⊤) ≫
        eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top B)) =
      eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top A)) ≫
        SSet.Subcomplex.homOfLE hAB := by
  rw [← cancel_mono B.ι, Category.assoc, Category.assoc,
    eqToHom_subcomplex_ι (subHom_bot_top B), SSet.Subcomplex.homOfLE_ι,
    SSet.Subcomplex.homOfLE_ι, eqToHom_subcomplex_ι (subHom_bot_top A)]

private lemma eComp_bot_left {q : SimplexCategoryᵒᵖ}
    (s : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊥ : J)).obj q)
    (t : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).obj q) :
    (eComp SSet.{u} (SimplicialThickening.mk (⊥ : J)) (.mk ⊥) (.mk ⊤)).app q (s, t) = t := by
  refine ComposableArrows.ext (fun k ↦ SimplicialThickening.Path.ext (Set.ext fun z ↦ ?_))
    (fun _ _ ↦ rfl)
  change z ∈ (s.obj k).I ∪ (t.obj k).I ↔ z ∈ (t.obj k).I
  constructor
  · rintro (hz | hz)
    · have hz' : z = ⊥ := le_antisymm ((s.obj k).le_right z hz) bot_le
      exact hz' ▸ (t.obj k).left
    · exact hz
  · exact Or.inr

private lemma eComp_top_right {q : SimplexCategoryᵒᵖ}
    (s : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).obj q)
    (t : (SimplicialThickening.mk (⊤ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).obj q) :
    (eComp SSet.{u} (SimplicialThickening.mk (⊥ : J)) (.mk ⊤) (.mk ⊤)).app q (s, t) = s := by
  refine ComposableArrows.ext (fun k ↦ SimplicialThickening.Path.ext (Set.ext fun z ↦ ?_))
    (fun _ _ ↦ rfl)
  change z ∈ (s.obj k).I ∪ (t.obj k).I ↔ z ∈ (s.obj k).I
  constructor
  · rintro (hz | hz)
    · exact hz
    · have hz' : z = ⊤ := le_antisymm le_top ((t.obj k).left_le z hz)
      exact hz' ▸ (s.obj k).right
  · exact Or.inl

lemma range_eComp_le_subHom
    {A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex}
    (hA : ContainsInteriorComp A) (x y z : J) :
    SSet.Subcomplex.range
      (((subHom A x y).ι ⊗ₘ (subHom A y z).ι) ≫
        eComp SSet.{u} (SimplicialThickening.mk x) (.mk y) (.mk z)) ≤
      subHom A x z := by
  rintro q _ ⟨⟨⟨s, hs⟩, ⟨t, ht⟩⟩, rfl⟩
  by_cases hxz : x = ⊥ ∧ z = ⊤
  swap
  · rw [subHom_eq_top A hxz]
    trivial
  obtain ⟨rfl, rfl⟩ := hxz
  rw [subHom_bot_top]
  by_cases hy : y = ⊥
  · subst hy
    rw [subHom_bot_top] at ht
    change (eComp SSet.{u} (SimplicialThickening.mk ⊥) (.mk ⊥) (.mk ⊤)).app q (s, t) ∈ A.obj q
    rwa [eComp_bot_left]
  by_cases hy' : y = ⊤
  · subst hy'
    rw [subHom_bot_top] at hs
    change (eComp SSet.{u} (SimplicialThickening.mk ⊥) (.mk ⊤) (.mk ⊤)).app q (s, t) ∈ A.obj q
    rwa [eComp_top_right]
  exact hA y (bot_lt_iff_ne_bot.2 hy) (lt_top_iff_ne_top.2 hy') q ⟨(s, t), rfl⟩

lemma range_eId_le_subHom [Nontrivial J]
    (A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex)
    (x : J) :
    SSet.Subcomplex.range (eId SSet.{u} (SimplicialThickening.mk x)) ≤ subHom A x x := by
  rw [subHom_eq_top A fun h ↦ bot_ne_top (h.1.symm.trans h.2)]
  exact le_top

end SubHom

/-- The unbundled simplicial subcategory of `SimplicialThickening J` whose mapping spaces are
`subHom A x y`. -/
@[ext]
structure SubThickening (J : Type u) [LinearOrder J] [BoundedOrder J] [Nontrivial J]
    (A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex)
    (hA : ContainsInteriorComp A) where
  /-- The underlying element of `J`. -/
  as : J

namespace SubThickening

variable {J : Type u} [LinearOrder J] [BoundedOrder J] [Nontrivial J]

instance instEnrichedCategory
    {A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex}
    {hA : ContainsInteriorComp A} :
    EnrichedCategory SSet.{u} (SubThickening J A hA) where
  Hom x y := (subHom A x.as y.as : SSet.{u})
  id x := SSet.Subcomplex.lift _ (range_eId_le_subHom A x.as)
  comp x y z := SSet.Subcomplex.lift _ (range_eComp_le_subHom hA x.as y.as z.as)
  id_comp x y := by
    rw [← cancel_mono (subHom A x.as y.as).ι]
    simp [whiskerRight_comp_tensorHom_assoc, leftUnitor_inv_comp_tensorHom_assoc]
  comp_id x y := by
    rw [← cancel_mono (subHom A x.as y.as).ι]
    simp [whiskerLeft_comp_tensorHom_assoc, rightUnitor_inv_comp_tensorHom_assoc]
  assoc w x y z := by
    rw [← cancel_mono (subHom A w.as z.as).ι]
    simp [whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc,
      ← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft, e_assoc]

@[reassoc (attr := simp)]
lemma eId_ι
    {A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex}
    {hA : ContainsInteriorComp A} (x : SubThickening J A hA) :
    eId SSet.{u} x ≫ (subHom A x.as x.as).ι = eId SSet.{u} (SimplicialThickening.mk x.as) :=
  SSet.Subcomplex.lift_ι _ (range_eId_le_subHom A x.as)

@[reassoc (attr := simp)]
lemma eComp_ι
    {A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex}
    {hA : ContainsInteriorComp A} (x y z : SubThickening J A hA) :
    eComp SSet.{u} x y z ≫ (subHom A x.as z.as).ι =
      ((subHom A x.as y.as).ι ⊗ₘ (subHom A y.as z.as).ι) ≫
        eComp SSet.{u} (SimplicialThickening.mk x.as) (.mk y.as) (.mk z.as) :=
  SSet.Subcomplex.lift_ι _ (range_eComp_le_subHom hA x.as y.as z.as)

/-- The canonical enriched inclusion functor `SubThickening J A hA ⥤ SimplicialThickening J`. -/
@[expose] def ιFunctor
    {A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex}
    (hA : ContainsInteriorComp A) :
    EnrichedFunctor SSet.{u} (SubThickening J A hA) (SimplicialThickening J) where
  obj x := SimplicialThickening.mk x.as
  map x y := (subHom A x.as y.as).ι
  map_id := eId_ι
  map_comp := eComp_ι

/-- The bundled inclusion
`EnrichedCat.of SSet.{u} (SubThickening J A hA) ⟶ EnrichedCat.of SSet.{u} (SimplicialThickening J)`.
-/
@[expose] def ι
    {A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex}
    (hA : ContainsInteriorComp A) :
    EnrichedCat.of SSet.{u} (SubThickening J A hA) ⟶
      EnrichedCat.of SSet.{u} (SimplicialThickening J) :=
  homOfFunctor (ιFunctor hA)

lemma ι_def
    {A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex}
    (hA : ContainsInteriorComp A) :
    ι hA = homOfFunctor (ιFunctor hA) := rfl

/-- The unbundled inclusion functor `SubThickening J A hA ⥤ SubThickening J B hB`. -/
@[expose] def homOfLEFunctor
    {A B : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex}
    {hA : ContainsInteriorComp A} {hB : ContainsInteriorComp B} (hAB : A ≤ B) :
    EnrichedFunctor SSet.{u} (SubThickening J A hA) (SubThickening J B hB) where
  obj x := ⟨x.as⟩
  map x y := SSet.Subcomplex.homOfLE (subHom_le_subHom hAB x.as y.as)
  map_id x := by
    rw [← cancel_mono (subHom B x.as x.as).ι, Category.assoc, SSet.Subcomplex.homOfLE_ι,
      eId_ι, eId_ι]
  map_comp x y z := by
    rw [← cancel_mono (subHom B x.as z.as).ι, Category.assoc, SSet.Subcomplex.homOfLE_ι,
      eComp_ι, Category.assoc, eComp_ι, tensorHom_comp_tensorHom_assoc,
      SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.homOfLE_ι]

/-- The bundled inclusion `SubThickening J A hA ⟶ SubThickening J B hB` induced by `A ≤ B`. -/
@[expose] def homOfLE
    {A B : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex}
    {hA : ContainsInteriorComp A} {hB : ContainsInteriorComp B} (hAB : A ≤ B) :
    EnrichedCat.of SSet.{u} (SubThickening J A hA) ⟶
      EnrichedCat.of SSet.{u} (SubThickening J B hB) :=
  homOfFunctor (homOfLEFunctor hAB)

@[reassoc]
lemma homOfLE_comp_ι
    {A B : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex}
    {hA : ContainsInteriorComp A} {hB : ContainsInteriorComp B} (hAB : A ≤ B) :
    homOfLE (hA := hA) (hB := hB) hAB ≫ ι hB = ι hA := by
  rw [homOfLE, ι, ι, ← homOfFunctor_comp]
  exact congrArg homOfFunctor <| EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦
    (Category.comp_id _).trans (SSet.Subcomplex.homOfLE_ι (subHom_le_subHom hAB x.as y.as))

omit [Nontrivial J] in
private lemma subHom_eqToHom_ι
    {A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex}
    {a₁ a₂ b₁ b₂ : J} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    eqToHom (by rw [ha, hb]) ≫ (subHom A a₂ b₂).ι =
      (subHom A a₁ b₁).ι ≫ eqToHom (by rw [ha, hb]) := by
  subst ha hb; simp

private lemma ιFunctor_left_cancel
    {A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex}
    (hA : ContainsInteriorComp A) {C : Type u} [EnrichedCategory SSet.{u} C]
    {F G : EnrichedFunctor SSet.{u} C (SubThickening J A hA)}
    (h : F.comp SSet.{u} (ιFunctor hA) = G.comp SSet.{u} (ιFunctor hA)) : F = G := by
  have hobj : ∀ x : C, F.obj x = G.obj x := fun x ↦
    SubThickening.ext (congrArg (fun φ ↦ (φ.obj x).as) h)
  refine EnrichedFunctor.ext SSet.{u} hobj fun x y ↦ ?_
  rw [← cancel_mono (subHom A (G.obj x).as (G.obj y).as).ι]
  have hm : (F.comp SSet.{u} (ιFunctor hA)).map x y ≫
      eqToHom (by rw [h]) = (G.comp SSet.{u} (ιFunctor hA)).map x y := by
    have h1 : ∀ {K₁ K₂ : EnrichedFunctor SSet.{u} C (SimplicialThickening J)}
        (hk : K₁ = K₂) (x y : C),
        K₁.map x y ≫ eqToHom (by rw [hk]) = K₂.map x y := by
      intro K₁ K₂ hk x y; subst hk; simp
    exact h1 h x y
  dsimp only [EnrichedFunctor.comp, ιFunctor] at hm
  rw [Category.assoc, subHom_eqToHom_ι (congrArg SubThickening.as (hobj x))
    (congrArg SubThickening.as (hobj y)), ← Category.assoc]
  exact hm

instance mono_ι
    {A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex}
    (hA : ContainsInteriorComp A) : Mono (ι hA) where
  right_cancellation {_} F G h :=
    ιFunctor_left_cancel hA
      ((functorOfHom_comp F (ι hA)).symm.trans
        ((congrArg functorOfHom h).trans (functorOfHom_comp G (ι hA))))

instance mono_homOfLE
    {A B : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex}
    {hA : ContainsInteriorComp A} {hB : ContainsInteriorComp B} (hAB : A ≤ B) :
    Mono (homOfLE (hA := hA) (hB := hB) hAB) := by
  have : Mono (homOfLE (hA := hA) (hB := hB) hAB ≫ ι hB) := by
    rw [homOfLE_comp_ι]; infer_instance
  exact mono_of_mono (homOfLE (hA := hA) (hB := hB) hAB) (ι hB)

/-- The inverse enriched functor `SimplicialThickening J ⥤ SubThickening J ⊤ _`. -/
@[expose] noncomputable def isoTopInvFunctor :
    EnrichedFunctor SSet.{u} (SimplicialThickening J)
      (SubThickening J ⊤ (containsInteriorComp_top (J := J))) where
  obj x := ⟨x.as⟩
  map x y := @inv _ _ _ _ _ (isIso_subHom_top_ι x.as y.as)
  map_id x := by
    let _ : IsIso (subHom (⊤ : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex) x.as x.as).ι :=
      isIso_subHom_top_ι x.as x.as
    rw [← cancel_mono (subHom ⊤ x.as x.as).ι, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, eId_ι]
  map_comp x y z := by
    let _ : IsIso (subHom (⊤ : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex) x.as y.as).ι :=
      isIso_subHom_top_ι x.as y.as
    let _ : IsIso (subHom (⊤ : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex) y.as z.as).ι :=
      isIso_subHom_top_ι y.as z.as
    let _ : IsIso (subHom (⊤ : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex) x.as z.as).ι :=
      isIso_subHom_top_ι x.as z.as
    rw [← cancel_mono (subHom ⊤ x.as z.as).ι, Category.assoc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, eComp_ι, tensorHom_comp_tensorHom_assoc,
      IsIso.inv_hom_id, IsIso.inv_hom_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]

/-- `SubThickening J ⊤` is isomorphic to `EnrichedCat.of SSet.{u} (SimplicialThickening J)` via `ι`.
-/
@[expose] noncomputable def isoTop :
    EnrichedCat.of SSet.{u} (SubThickening J ⊤ (containsInteriorComp_top (J := J))) ≅
      EnrichedCat.of SSet.{u} (SimplicialThickening J) where
  hom := ι containsInteriorComp_top
  inv := homOfFunctor isoTopInvFunctor
  hom_inv_id := by
    rw [ι, ← homOfFunctor_comp, ← homOfFunctor_id]
    refine congrArg homOfFunctor (EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_)
    let _ : IsIso (subHom (⊤ : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex) x.as y.as).ι :=
      isIso_subHom_top_ι x.as y.as
    have hinv := IsIso.hom_inv_id (subHom ⊤ x.as y.as).ι
    change ((subHom ⊤ x.as y.as).ι ≫ inv (subHom ⊤ x.as y.as).ι) ≫ 𝟙 _ = 𝟙 _
    rw [hinv, Category.id_comp]
  inv_hom_id := by
    rw [ι, ← homOfFunctor_comp, ← homOfFunctor_id]
    refine congrArg homOfFunctor (EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_)
    let _ : IsIso (subHom (⊤ : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex) x.as y.as).ι :=
      isIso_subHom_top_ι x.as y.as
    have hinv := IsIso.inv_hom_id (subHom ⊤ x.as y.as).ι
    change (inv (subHom ⊤ x.as y.as).ι ≫ (subHom ⊤ x.as y.as).ι) ≫ 𝟙 _ = 𝟙 _
    rw [hinv, Category.id_comp]

@[simp] lemma isoTop_hom :
    (isoTop (J := J)).hom = ι containsInteriorComp_top := rfl

/-- The canonical simplicial functor `twoObjCat A ⟶ EnrichedCat.of SSet.{u} (SubThickening J A hA)`
sending `src ↦ ⊥` and `tgt ↦ ⊤`. -/
def fromTwoObjCat
    {A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex}
    (hA : ContainsInteriorComp A) :
    twoObjCatFunctor.obj (A : SSet.{u}) ⟶ EnrichedCat.of SSet.{u} (SubThickening J A hA) :=
  (twoObjCatHomEquiv (A : SSet.{u}) (EnrichedCat.of SSet.{u} (SubThickening J A hA))).symm
    ⟨⟨⊥⟩, ⟨⊤⟩, eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top A).symm)⟩

lemma fromTwoObjCat_def
    {A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex}
    (hA : ContainsInteriorComp A) :
    fromTwoObjCat hA =
      (twoObjCatHomEquiv (A : SSet.{u}) (EnrichedCat.of SSet.{u} (SubThickening J A hA))).symm
        ⟨⟨⊥⟩, ⟨⊤⟩, eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top A).symm)⟩ := by
  rfl

lemma twoObjCatHomEquiv_fromTwoObjCat
    {A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex}
    (hA : ContainsInteriorComp A) :
    twoObjCatHomEquiv (A : SSet.{u}) (EnrichedCat.of SSet.{u} (SubThickening J A hA))
        (fromTwoObjCat hA) =
      ⟨⟨⊥⟩, ⟨⊤⟩, eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top A).symm)⟩ := by
  rw [fromTwoObjCat_def]
  exact Equiv.apply_symm_apply _ _

lemma fromTwoObjCat_naturality
    {A B : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex}
    {hA : ContainsInteriorComp A} {hB : ContainsInteriorComp B} (hAB : A ≤ B) :
    twoObjCatFunctor.map (SSet.Subcomplex.homOfLE hAB) ≫ fromTwoObjCat hB =
      fromTwoObjCat hA ≫ homOfLE (hA := hA) (hB := hB) hAB := by
  apply (twoObjCatHomEquiv (A : SSet.{u})
    (EnrichedCat.of SSet.{u} (SubThickening J B hB))).injective
  refine (twoObjCatHomEquiv_map_comp _ _ _).trans <| Eq.trans ?_
    (twoObjCatHomEquiv_comp_right _ _).symm
  dsimp only [fromTwoObjCat, Equiv.apply_symm_apply]
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
  have hsq := homOfLE_subHom_bot_top_eqToHom hAB
  calc
    SSet.Subcomplex.homOfLE hAB ≫
        eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top B).symm)
      = eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top A).symm) ≫
          (eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top A)) ≫
            SSet.Subcomplex.homOfLE hAB) ≫
          eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top B).symm) := by
          simp
    _ = eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top A).symm) ≫
          SSet.Subcomplex.homOfLE (subHom_le_subHom hAB (⊥ : J) ⊤) := by
          rw [← hsq, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Unbundled helper constructing the unique pushout extension `SubThickening J B hB ⥤ D` from
`G : SubThickening J A hA ⥤ D` and a compatible map `h : B ⟶ (G.obj ⟨⊥⟩ ⟶[SSet] G.obj ⟨⊤⟩)`. -/
private noncomputable def pushoutDescFunctor
    {A B : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex}
    {hA : ContainsInteriorComp A} {hB : ContainsInteriorComp B} (hAB : A ≤ B)
    {D : Type u} [EnrichedCategory SSet.{u} D]
    (G : EnrichedFunctor SSet.{u} (SubThickening J A hA) D)
    (h : (B : SSet.{u}) ⟶ (G.obj ⟨⊥⟩ ⟶[SSet.{u}] G.obj ⟨⊤⟩))
    (hcomm : SSet.Subcomplex.homOfLE hAB ≫ h =
      eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top A).symm) ≫ G.map ⟨⊥⟩ ⟨⊤⟩) :
    EnrichedFunctor SSet.{u} (SubThickening J B hB) D := by
  classical
  let mapFn (x y : SubThickening J B hB) :
      ((subHom B x.as y.as : SSet.{u}) ⟶ (G.obj ⟨x.as⟩ ⟶[SSet.{u}] G.obj ⟨y.as⟩)) :=
    if hxy : x.as = ⊥ ∧ y.as = ⊤ then
      match x, y, hxy with
      | ⟨_⟩, ⟨_⟩, ⟨rfl, rfl⟩ =>
        eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top B)) ≫ h
    else
      @inv _ _ _ _ _ (isIso_homOfLE_subHom hAB hxy) ≫ G.map ⟨x.as⟩ ⟨y.as⟩
  have hmap_comp_homOfLE (x y : SubThickening J A hA) :
      SSet.Subcomplex.homOfLE (subHom_le_subHom hAB x.as y.as) ≫ mapFn ⟨x.as⟩ ⟨y.as⟩ =
        G.map x y := by
    by_cases hxy : x.as = ⊥ ∧ y.as = ⊤
    · rcases x with ⟨x⟩; rcases y with ⟨y⟩
      obtain ⟨rfl, rfl⟩ := hxy
      dsimp only [mapFn]
      rw [dite_eq_left ⟨rfl, rfl⟩, ← Category.assoc, homOfLE_subHom_bot_top_eqToHom hAB,
        Category.assoc, hcomm, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · dsimp only [mapFn]
      rw [dite_eq_right hxy]
      let _ : IsIso (SSet.Subcomplex.homOfLE (subHom_le_subHom hAB x.as y.as)) :=
        isIso_homOfLE_subHom hAB hxy
      rw [IsIso.hom_inv_id_assoc]
  have hmap_id (x : SubThickening J B hB) :
      eId SSet.{u} x ≫ mapFn x x = eId SSet.{u} (G.obj ⟨x.as⟩) := by
    have h1 := (homOfLEFunctor (hA := hA) (hB := hB) hAB).map_id ⟨x.as⟩
    dsimp only [homOfLEFunctor] at h1
    rw [← h1, Category.assoc, hmap_comp_homOfLE ⟨x.as⟩ ⟨x.as⟩, G.map_id]
  have heId_iso (x : SubThickening J B hB) : IsIso (eId SSet.{u} x) := by
    let _ : IsIso (subHom B x.as x.as).ι :=
      isIso_subHom_ι B fun h ↦ bot_ne_top (h.1.symm.trans h.2)
    have : IsIso (eId SSet.{u} x ≫ (subHom B x.as x.as).ι) := by
      rw [eId_ι]; infer_instance
    exact IsIso.of_isIso_comp_right (eId SSet.{u} x) (subHom B x.as x.as).ι
  exact
    { obj x := G.obj ⟨x.as⟩
      map := mapFn
      map_id := hmap_id
      map_comp x y z := by
        rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
        rcases lt_trichotomy x y with hxy | rfl | hxy
        · rcases lt_trichotomy y z with hyz | rfl | hyz
          · have h1 : ¬(x = ⊥ ∧ y = ⊤) := fun h ↦ (h.2 ▸ hyz).not_ge le_top
            have h2 : ¬(y = ⊥ ∧ z = ⊤) := fun h ↦ (h.1 ▸ hxy).not_ge bot_le
            let _ := isIso_homOfLE_subHom hAB h1
            let _ := isIso_homOfLE_subHom hAB h2
            rw [← cancel_epi (SSet.Subcomplex.homOfLE (subHom_le_subHom hAB x y) ⊗ₘ
              SSet.Subcomplex.homOfLE (subHom_le_subHom hAB y z))]
            have hc := (homOfLEFunctor (hA := hA) (hB := hB) hAB).map_comp ⟨x⟩ ⟨y⟩ ⟨z⟩
            dsimp only [homOfLEFunctor] at hc
            rw [← Category.assoc, ← hc, Category.assoc, hmap_comp_homOfLE ⟨x⟩ ⟨z⟩, G.map_comp,
              tensorHom_comp_tensorHom_assoc, hmap_comp_homOfLE ⟨x⟩ ⟨y⟩,
              hmap_comp_homOfLE ⟨y⟩ ⟨z⟩]
          · let _ := heId_iso ⟨y⟩
            rw [← cancel_epi ((ρ_ _).inv ≫ _ ◁ eId SSet.{u} (C := SubThickening J B hB) ⟨y⟩)]
            simp [reassoc_of% (e_comp_id SSet.{u} (C := SubThickening J B hB) ⟨x⟩ ⟨y⟩),
              whiskerLeft_comp_tensorHom_assoc, hmap_id, rightUnitor_inv_comp_tensorHom_assoc]
          · ext q ⟨s, t⟩
            exact absurd (SimplicialThickening.Path.le (t.1.obj 0)) (not_le.2 hyz)
        · let _ := heId_iso ⟨x⟩
          rw [← cancel_epi ((λ_ _).inv ≫ eId SSet.{u} (C := SubThickening J B hB) ⟨x⟩ ▷ _)]
          simp [reassoc_of% (e_id_comp SSet.{u} (C := SubThickening J B hB) ⟨x⟩ ⟨z⟩),
            whiskerRight_comp_tensorHom_assoc, hmap_id, leftUnitor_inv_comp_tensorHom_assoc]
        · ext q ⟨s, t⟩
          exact absurd (SimplicialThickening.Path.le (s.1.obj 0)) (not_le.2 hxy) }

private lemma pushoutCocone_data
    {A B : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex}
    {hA : ContainsInteriorComp A} (hAB : A ≤ B)
    (s : PushoutCocone (twoObjCatFunctor.map (SSet.Subcomplex.homOfLE hAB)) (fromTwoObjCat hA)) :
    ∃ (hsrc : s.inl.obj .src = (functorOfHom s.inr).obj ⟨⊥⟩)
      (htgt : s.inl.obj .tgt = (functorOfHom s.inr).obj ⟨⊤⟩),
      SSet.Subcomplex.homOfLE hAB ≫ (s.inl.map .src .tgt ≫ eqToHom (by rw [hsrc, htgt])) =
        eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top A).symm) ≫
          (functorOfHom s.inr).map ⟨⊥⟩ ⟨⊤⟩ := by
  have hcond := (twoObjCatHomEquiv_map_comp s.pt (SSet.Subcomplex.homOfLE hAB) s.inl).symm.trans <|
    (congrArg (twoObjCatHomEquiv (A : SSet.{u}) s.pt) s.condition).trans
    (twoObjCatHomEquiv_comp_right (fromTwoObjCat hA) s.inr)
  have hfrom : twoObjCatHomEquiv (A : SSet.{u}) (EnrichedCat.of SSet.{u} (SubThickening J A hA))
      (fromTwoObjCat hA) =
      ⟨⟨⊥⟩, ⟨⊤⟩, eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top A).symm)⟩ :=
    Equiv.apply_symm_apply _ _
  have hcond' : (⟨s.inl.obj .src, s.inl.obj .tgt,
        SSet.Subcomplex.homOfLE hAB ≫ s.inl.map .src .tgt⟩ :
        Σ x y : s.pt, (A : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y)) =
      ⟨(functorOfHom s.inr).obj ⟨⊥⟩, (functorOfHom s.inr).obj ⟨⊤⟩,
        eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top A).symm) ≫
          (functorOfHom s.inr).map ⟨⊥⟩ ⟨⊤⟩⟩ := by
    refine hcond.trans ?_
    rw [hfrom]
    rfl
  obtain ⟨hsrc, htgt, h3⟩ := twoObjCat_triple_eq hcond'
  exact ⟨hsrc, htgt, (Category.assoc _ _ _).symm.trans h3⟩

private noncomputable def pushoutDescOfCocone
    {A B : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex}
    {hA : ContainsInteriorComp A} {hB : ContainsInteriorComp B} (hAB : A ≤ B)
    (s : PushoutCocone (twoObjCatFunctor.map (SSet.Subcomplex.homOfLE hAB)) (fromTwoObjCat hA)) :
    EnrichedCat.of SSet.{u} (SubThickening J B hB) ⟶ s.pt :=
  pushoutDescFunctor (hB := hB) hAB (functorOfHom s.inr)
    (s.inl.map .src .tgt ≫
      eqToHom (by rw [(pushoutCocone_data hAB s).choose,
        (pushoutCocone_data hAB s).choose_spec.choose]))
    (pushoutCocone_data hAB s).choose_spec.choose_spec

private lemma pushoutDescOfCocone_inl
    {A B : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex}
    {hA : ContainsInteriorComp A} {hB : ContainsInteriorComp B} (hAB : A ≤ B)
    (s : PushoutCocone (twoObjCatFunctor.map (SSet.Subcomplex.homOfLE hAB)) (fromTwoObjCat hA)) :
    fromTwoObjCat hB ≫ pushoutDescOfCocone (hB := hB) hAB s = s.inl := by
  have hd := pushoutCocone_data hAB s
  have hsrc : s.inl.obj .src = (functorOfHom s.inr).obj ⟨⊥⟩ := hd.choose
  have htgt : s.inl.obj .tgt = (functorOfHom s.inr).obj ⟨⊤⟩ := hd.choose_spec.choose
  apply (twoObjCatHomEquiv (B : SSet.{u}) s.pt).injective
  refine (twoObjCatHomEquiv_comp_right (fromTwoObjCat hB) _).trans ?_
  have hfromB : twoObjCatHomEquiv (B : SSet.{u}) (EnrichedCat.of SSet.{u} (SubThickening J B hB))
      (fromTwoObjCat hB) =
      ⟨⟨⊥⟩, ⟨⊤⟩, eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top B).symm)⟩ :=
    Equiv.apply_symm_apply _ _
  have hmap_eq : (functorOfHom (pushoutDescOfCocone (hB := hB) hAB s)).map ⟨⊥⟩ ⟨⊤⟩ =
      eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top B)) ≫
        s.inl.map .src .tgt ≫ eqToHom (by rw [hsrc, htgt]; rfl) := by
    dsimp only [pushoutDescOfCocone, functorOfHom, pushoutDescFunctor]
    rw [dite_eq_left ⟨rfl, rfl⟩]
  have hL : (⟨(functorOfHom (pushoutDescOfCocone (hB := hB) hAB s)).obj ⟨⊥⟩,
        (functorOfHom (pushoutDescOfCocone (hB := hB) hAB s)).obj ⟨⊤⟩,
        eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top B).symm) ≫
          (functorOfHom (pushoutDescOfCocone (hB := hB) hAB s)).map ⟨⊥⟩ ⟨⊤⟩⟩ :
        Σ x y : s.pt, (B : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y)) =
      ⟨s.inl.obj .src, s.inl.obj .tgt, s.inl.map .src .tgt⟩ := by
    refine twoObjCat_triple_ext hsrc.symm htgt.symm ?_
    have hst : (s.inl.obj .src ⟶[SSet.{u}] s.inl.obj .tgt) =
        ((functorOfHom (pushoutDescOfCocone (hB := hB) hAB s)).obj ⟨⊥⟩ ⟶[SSet.{u}]
          (functorOfHom (pushoutDescOfCocone (hB := hB) hAB s)).obj ⟨⊤⟩) := by
      rw [hsrc, htgt]; rfl
    exact (Category.assoc _ _ _).trans <|
      (congrArg (fun k ↦ eqToHom _ ≫ k ≫ eqToHom hst.symm) hmap_eq).trans
        (eqToHom_cancel_both (congrArg SSet.Subcomplex.toSSet (subHom_bot_top B))
          hst.symm (s.inl.map .src .tgt))
  refine Eq.trans ?_ hL
  rw [hfromB]
  rfl

private lemma pushoutDescOfCocone_inr
    {A B : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex}
    {hA : ContainsInteriorComp A} {hB : ContainsInteriorComp B} (hAB : A ≤ B)
    (s : PushoutCocone (twoObjCatFunctor.map (SSet.Subcomplex.homOfLE hAB)) (fromTwoObjCat hA)) :
    homOfLE (hA := hA) (hB := hB) hAB ≫ pushoutDescOfCocone (hB := hB) hAB s = s.inr := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  have hd := pushoutCocone_data hAB s
  change (SSet.Subcomplex.homOfLE (subHom_le_subHom hAB x y) ≫
      (functorOfHom (pushoutDescOfCocone (hB := hB) hAB s)).map ⟨x⟩ ⟨y⟩) ≫ 𝟙 _ =
    (functorOfHom s.inr).map ⟨x⟩ ⟨y⟩
  rw [Category.comp_id]
  dsimp only [functorOfHom, pushoutDescOfCocone, pushoutDescFunctor]
  by_cases hxy : x = ⊥ ∧ y = ⊤
  · obtain ⟨rfl, rfl⟩ := hxy
    rw [dite_eq_left ⟨rfl, rfl⟩, ← Category.assoc, homOfLE_subHom_bot_top_eqToHom hAB,
      Category.assoc]
    refine (congrArg (eqToHom _ ≫ ·) hd.choose_spec.choose_spec).trans ?_
    exact eqToHom_cancel_left (congrArg SSet.Subcomplex.toSSet (subHom_bot_top A)) _
  · rw [dite_eq_right hxy]
    let _ := isIso_homOfLE_subHom hAB hxy
    exact IsIso.hom_inv_id_assoc _ _

private lemma pushoutDescOfCocone_uniq
    {A B : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex}
    {hA : ContainsInteriorComp A} {hB : ContainsInteriorComp B} (hAB : A ≤ B)
    (s : PushoutCocone (twoObjCatFunctor.map (SSet.Subcomplex.homOfLE hAB)) (fromTwoObjCat hA))
    (m : EnrichedCat.of SSet.{u} (SubThickening J B hB) ⟶ s.pt)
    (hml : fromTwoObjCat hB ≫ m = s.inl)
    (hmr : homOfLE (hA := hA) (hB := hB) hAB ≫ m = s.inr) :
    m = pushoutDescOfCocone (hB := hB) hAB s := by
  have hd := pushoutCocone_data hAB s
  have hsrc : s.inl.obj .src = (functorOfHom s.inr).obj ⟨⊥⟩ := hd.choose
  have htgt : s.inl.obj .tgt = (functorOfHom s.inr).obj ⟨⊤⟩ := hd.choose_spec.choose
  have hobj : ∀ x : SubThickening J B hB,
      (functorOfHom m).obj x =
        (functorOfHom (pushoutDescOfCocone (hB := hB) hAB s)).obj x := fun x ↦ by
    let g : (EnrichedCat.of SSet.{u} (SubThickening J A hA) ⟶ s.pt) → s.pt :=
      fun φ ↦ (functorOfHom φ).obj ⟨x.as⟩
    exact congrArg g hmr
  refine EnrichedFunctor.ext SSet.{u} hobj fun x y ↦ ?_
  by_cases hxy : x.as = ⊥ ∧ y.as = ⊤
  · rcases x with ⟨x⟩; rcases y with ⟨y⟩
    obtain ⟨rfl, rfl⟩ := hxy
    have hml' := (twoObjCatHomEquiv_comp_right (fromTwoObjCat hB) m).symm.trans
      (congrArg (twoObjCatHomEquiv (B : SSet.{u}) s.pt) hml)
    have hfromB : twoObjCatHomEquiv (B : SSet.{u}) (EnrichedCat.of SSet.{u} (SubThickening J B hB))
        (fromTwoObjCat hB) =
        ⟨⟨⊥⟩, ⟨⊤⟩, eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top B).symm)⟩ :=
      Equiv.apply_symm_apply _ _
    have hml'' : (⟨(functorOfHom m).obj ⟨⊥⟩, (functorOfHom m).obj ⟨⊤⟩,
          eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top B).symm) ≫
            (functorOfHom m).map ⟨⊥⟩ ⟨⊤⟩⟩ :
          Σ x y : s.pt, (B : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y)) =
        ⟨s.inl.obj .src, s.inl.obj .tgt, s.inl.map .src .tgt⟩ := by
      refine Eq.trans ?_ hml'
      rw [hfromB]
      rfl
    obtain ⟨hm_src, hm_tgt, hml_map⟩ := twoObjCat_triple_eq hml''
    have hmap_desc : (functorOfHom (pushoutDescOfCocone (hB := hB) hAB s)).map ⟨⊥⟩ ⟨⊤⟩ =
        eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top B)) ≫
          s.inl.map .src .tgt ≫ eqToHom (by rw [hsrc, htgt]; rfl) := by
      dsimp only [pushoutDescOfCocone, functorOfHom, pushoutDescFunctor]
      rw [dite_eq_left ⟨rfl, rfl⟩]
    change (functorOfHom m).map ⟨⊥⟩ ⟨⊤⟩ ≫
        eqToHom (by rw [hobj ⟨⊥⟩, hobj ⟨⊤⟩]) =
      (functorOfHom (pushoutDescOfCocone (hB := hB) hAB s)).map ⟨⊥⟩ ⟨⊤⟩
    refine Eq.trans ?_ hmap_desc.symm
    have hst : (s.inl.obj .src ⟶[SSet.{u}] s.inl.obj .tgt) =
        ((functorOfHom (pushoutDescOfCocone (hB := hB) hAB s)).obj ⟨⊥⟩ ⟶[SSet.{u}]
          (functorOfHom (pushoutDescOfCocone (hB := hB) hAB s)).obj ⟨⊤⟩) := by
      rw [hsrc, htgt]; rfl
    have h1 : eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top B)) ≫
        (eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top B).symm) ≫
          (functorOfHom m).map ⟨⊥⟩ ⟨⊤⟩) ≫
          eqToHom (by rw [hm_src, hm_tgt]) ≫ eqToHom hst =
        (functorOfHom m).map ⟨⊥⟩ ⟨⊤⟩ ≫ eqToHom (by rw [hobj ⟨⊥⟩, hobj ⟨⊤⟩]) :=
      eqToHom_sandwich_trans (congrArg SSet.Subcomplex.toSSet (subHom_bot_top B).symm)
        (by rw [hm_src, hm_tgt]) hst ((functorOfHom m).map ⟨⊥⟩ ⟨⊤⟩)
    refine h1.symm.trans ?_
    exact congrArg (eqToHom (congrArg SSet.Subcomplex.toSSet (subHom_bot_top B)) ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom hst) hml_map))
  · let _ := isIso_homOfLE_subHom hAB hxy
    apply (cancel_epi (SSet.Subcomplex.homOfLE (subHom_le_subHom hAB x.as y.as))).1
    have hmr_eq : (functorOfHom (homOfLE (hA := hA) (hB := hB) hAB ≫ m)).map ⟨x.as⟩ ⟨y.as⟩ ≫
        eqToHom (by rw [hmr]) = (functorOfHom s.inr).map ⟨x.as⟩ ⟨y.as⟩ := by
      have h1 : ∀ {K₁ K₂ : EnrichedCat.of SSet.{u} (SubThickening J A hA) ⟶ s.pt}
          (hk : K₁ = K₂),
          (functorOfHom K₁).map ⟨x.as⟩ ⟨y.as⟩ ≫ eqToHom (by rw [hk]) =
            (functorOfHom K₂).map ⟨x.as⟩ ⟨y.as⟩ := by
        intro K₁ K₂ hk; subst hk; simp
      exact h1 hmr
    have hmr' : SSet.Subcomplex.homOfLE (subHom_le_subHom hAB x.as y.as) ≫
        (functorOfHom m).map x y ≫ eqToHom (by rw [hobj x, hobj y]; rfl) =
        (functorOfHom s.inr).map ⟨x.as⟩ ⟨y.as⟩ :=
      (Category.assoc _ _ _).symm.trans hmr_eq
    have hdesc : SSet.Subcomplex.homOfLE (subHom_le_subHom hAB x.as y.as) ≫
        (functorOfHom (pushoutDescOfCocone (hB := hB) hAB s)).map x y =
          (functorOfHom s.inr).map ⟨x.as⟩ ⟨y.as⟩ := by
      dsimp only [pushoutDescOfCocone, functorOfHom, pushoutDescFunctor]
      rw [dite_eq_right hxy, IsIso.hom_inv_id_assoc]
    exact hmr'.trans hdesc.symm

/-- **Unified Pushout Theorem**: for any `A ≤ B` satisfying `ContainsInteriorComp`, the inclusion
`SubThickening.homOfLE hAB` is a pushout of `twoObjCatFunctor.map (SSet.Subcomplex.homOfLE hAB)`.
-/
theorem isPushout_homOfLE
    {A B : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : J)).Subcomplex}
    {hA : ContainsInteriorComp A} {hB : ContainsInteriorComp B} (hAB : A ≤ B) :
    IsPushout (twoObjCatFunctor.map (SSet.Subcomplex.homOfLE hAB)) (fromTwoObjCat hA)
      (fromTwoObjCat hB) (homOfLE (hA := hA) (hB := hB) hAB) :=
  IsPushout.mk ⟨fromTwoObjCat_naturality hAB⟩
    ⟨PushoutCocone.IsColimit.mk _
      (pushoutDescOfCocone (hB := hB) hAB)
      (pushoutDescOfCocone_inl (hB := hB) hAB)
      (pushoutDescOfCocone_inr (hB := hB) hAB)
      (pushoutDescOfCocone_uniq (hB := hB) hAB)⟩

end SubThickening

private lemma twoObjCatPushoutData {A B C : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C}
    (s : PushoutCocone (twoObjCatFunctor.map f) (twoObjCatFunctor.map g)) :
    ∃ (hx : s.inl.obj .src = s.inr.obj .src) (hy : s.inl.obj .tgt = s.inr.obj .tgt),
      f ≫ s.inl.map .src .tgt = g ≫ (s.inr.map .src .tgt ≫ eqToHom (by rw [hx, hy])) := by
  have hcond := (twoObjCatHomEquiv_map_comp s.pt f s.inl).symm.trans <|
    (congrArg (twoObjCatHomEquiv A s.pt) s.condition).trans
    (twoObjCatHomEquiv_map_comp s.pt g s.inr)
  have hcond' : (⟨s.inl.obj .src, s.inl.obj .tgt, f ≫ s.inl.map .src .tgt⟩ :
        Σ x y : s.pt, A ⟶ (x ⟶[SSet.{u}] y)) =
      ⟨s.inr.obj .src, s.inr.obj .tgt, g ≫ s.inr.map .src .tgt⟩ := hcond
  obtain ⟨hx, hy, h3⟩ := twoObjCat_triple_eq hcond'
  refine ⟨hx, hy, ?_⟩
  exact (eqToHom_cancel_right (by rw [hx, hy]) (f ≫ s.inl.map .src .tgt)).symm.trans
    ((congrArg (· ≫ eqToHom (by rw [hx, hy])) h3).trans (Category.assoc _ _ _))

/-- `twoObjCatFunctor : SSet.{u} ⥤ EnrichedCat.{u, u + 1, u} SSet.{u}` preserves pushout squares. -/
theorem preservesPushout_twoObjCatFunctor {A B C P : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ P} {inr : C ⟶ P}
    (h : IsPushout f g inl inr) :
    IsPushout (twoObjCatFunctor.map f) (twoObjCatFunctor.map g)
      (twoObjCatFunctor.map inl) (twoObjCatFunctor.map inr) := by
  refine IsPushout.mk ⟨by rw [← Functor.map_comp, ← Functor.map_comp, h.w]⟩
    ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hml hmr ↦ ?_)⟩
  · have hd := twoObjCatPushoutData s
    exact (twoObjCatHomEquiv P s.pt).symm
      ⟨s.inl.obj .src, s.inl.obj .tgt, h.desc (s.inl.map .src .tgt)
        (s.inr.map .src .tgt ≫ eqToHom (by rw [hd.choose, hd.choose_spec.choose]))
        hd.choose_spec.choose_spec⟩
  · have hd := twoObjCatPushoutData s
    let d : P ⟶ (s.inl.obj .src ⟶[SSet.{u}] s.inl.obj .tgt) :=
      h.desc (s.inl.map .src .tgt)
        (s.inr.map .src .tgt ≫ eqToHom (by rw [hd.choose, hd.choose_spec.choose]))
        hd.choose_spec.choose_spec
    apply (twoObjCatHomEquiv B s.pt).injective
    refine (twoObjCatHomEquiv_map_comp s.pt inl _).trans ?_
    have hsymm : twoObjCatHomEquiv P s.pt
        ((twoObjCatHomEquiv P s.pt).symm ⟨s.inl.obj .src, s.inl.obj .tgt, d⟩) =
        ⟨s.inl.obj .src, s.inl.obj .tgt, d⟩ := Equiv.apply_symm_apply _ _
    rw [hsymm]
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (h.inl_desc _ _ _))))
  · have hd := twoObjCatPushoutData s
    have hx := hd.choose
    have hy := hd.choose_spec.choose
    let d : P ⟶ (s.inl.obj .src ⟶[SSet.{u}] s.inl.obj .tgt) :=
      h.desc (s.inl.map .src .tgt)
        (s.inr.map .src .tgt ≫ eqToHom (by rw [hx, hy]))
        hd.choose_spec.choose_spec
    apply (twoObjCatHomEquiv C s.pt).injective
    refine (twoObjCatHomEquiv_map_comp s.pt inr _).trans ?_
    have hsymm : twoObjCatHomEquiv P s.pt
        ((twoObjCatHomEquiv P s.pt).symm ⟨s.inl.obj .src, s.inl.obj .tgt, d⟩) =
        ⟨s.inl.obj .src, s.inl.obj .tgt, d⟩ := Equiv.apply_symm_apply _ _
    rw [hsymm]
    have hdesc : inr ≫ d = s.inr.map .src .tgt ≫ eqToHom (by rw [hx, hy]) := h.inr_desc _ _ _
    have hxy : (s.inl.obj .src ⟶[SSet.{u}] s.inl.obj .tgt) =
        (s.inr.obj .src ⟶[SSet.{u}] s.inr.obj .tgt) := by rw [hx, hy]
    refine twoObjCat_triple_ext hx hy ?_
    exact (congrArg (· ≫ eqToHom hxy) hdesc).trans
      (eqToHom_cancel_right hxy.symm (s.inr.map .src .tgt))
  · apply (twoObjCatHomEquiv P s.pt).injective
    have hd := twoObjCatPushoutData s
    have hx := hd.choose
    have hy := hd.choose_spec.choose
    have hml' := (twoObjCatHomEquiv_map_comp s.pt inl m).symm.trans
      (congrArg (twoObjCatHomEquiv B s.pt) hml)
    have hmr' := (twoObjCatHomEquiv_map_comp s.pt inr m).symm.trans
      (congrArg (twoObjCatHomEquiv C s.pt) hmr)
    have hml'' : (⟨m.obj .src, m.obj .tgt, inl ≫ m.map .src .tgt⟩ :
        Σ x y : s.pt, B ⟶ (x ⟶[SSet.{u}] y)) =
        ⟨s.inl.obj .src, s.inl.obj .tgt, s.inl.map .src .tgt⟩ := hml'
    have hmr'' : (⟨m.obj .src, m.obj .tgt, inr ≫ m.map .src .tgt⟩ :
        Σ x y : s.pt, C ⟶ (x ⟶[SSet.{u}] y)) =
        ⟨s.inr.obj .src, s.inr.obj .tgt, s.inr.map .src .tgt⟩ := hmr'
    obtain ⟨hmx, hmy, h1⟩ := twoObjCat_triple_eq hml''
    obtain ⟨hmx', hmy', h2⟩ := twoObjCat_triple_eq hmr''
    refine Eq.trans ?_ (Equiv.apply_symm_apply (twoObjCatHomEquiv P s.pt) _).symm
    have hmap : m.map .src .tgt ≫ eqToHom (by rw [hmx, hmy]) =
        h.desc (s.inl.map .src .tgt)
          (s.inr.map .src .tgt ≫ eqToHom (by rw [hx, hy]))
          hd.choose_spec.choose_spec := by
      refine h.hom_ext ?_ ?_
      · exact (Category.assoc _ _ _).symm.trans (h1.trans (h.inl_desc _ _ _).symm)
      · have hcomp : inr ≫ m.map .src .tgt ≫ eqToHom (by rw [hmx, hmy]) =
            ((inr ≫ m.map .src .tgt) ≫ eqToHom (by rw [hmx', hmy'])) ≫
              eqToHom (by rw [hx, hy]) :=
          eqToHom_comp_trans inr (m.map .src .tgt) (by rw [hmx', hmy']) (by rw [hx, hy])
        exact hcomp.trans
          ((congrArg (· ≫ eqToHom (by rw [hx, hy])) h2).trans (h.inr_desc _ _ _).symm)
    exact twoObjCat_triple_ext hmx hmy hmap

end SubThickening

end CategoryTheory.EnrichedCat
