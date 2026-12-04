module

public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import TauCeti.CategoryTheory.Enriched.EnrichedCat

/-!
# Limits and Levelwise Nerve for Simplicially Enriched Categories

This module constructs all `u`-small limits in `EnrichedCat.{u, u + 1, u} SSet.{u}` and establishes
the fully faithful levelwise nerve functor into bisimplicial sets:

1. **Completeness**: explicit construction of `HasLimitsOfSize.{u, u}` for
   `EnrichedCat.{u, u + 1, u} SSet.{u}` with object type given by compatible families and
   hom-spaces given by limits in `SSet.{u}`.
2. **Levelwise category & nerve**: for each `C : EnrichedCat.{u, u + 1, u} SSet.{u}` and
   `n : SimplexCategoryᵒᵖ`, the ordinary category `LevelCat C n` of `n`-simplices, assembling into
   the fully faithful functor
   `levelwiseNerve : EnrichedCat.{u, u + 1, u} SSet.{u} ⥤ SimplicialObject SSet.{u}`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open scoped Simplicial

universe u

namespace CategoryTheory.EnrichedCat

/-! ### 1. Completeness of `EnrichedCat.{u, u + 1, u} SSet.{u}` -/

section Limits

/-- The forgetful functor sending a simplicially enriched category to its underlying type of
objects. -/
@[expose] def forgetObj : EnrichedCat.{u, u + 1, u} SSet.{u} ⥤ Type u where
  obj C := C
  map F := ↾F.obj

@[simp] lemma forgetObj_obj (C : EnrichedCat.{u, u + 1, u} SSet.{u}) :
    forgetObj.obj C = C := rfl

lemma forgetObj_map_apply {C D : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (F : C ⟶ D) (x : C) :
    forgetObj.map F x = F.obj x := rfl

private lemma enrichedFunctor_congr_obj {C D : EnrichedCat.{u, u + 1, u} SSet.{u}}
    {F G : C ⟶ D} (h : F = G) (x : C) : F.obj x = G.obj x :=
  congrArg (fun H : C ⟶ D ↦ H.obj x) h

private lemma enrichedFunctor_congr_map {C D : EnrichedCat.{u, u + 1, u} SSet.{u}}
    {F G : C ⟶ D} (h : F = G) (x y : C) :
    F.map x y ≫ eqToHom (by rw [enrichedFunctor_congr_obj h x, enrichedFunctor_congr_obj h y]) =
      G.map x y := by
  subst h
  exact Category.comp_id _

private lemma eId_eqToHom {C : EnrichedCat.{u, u + 1, u} SSet.{u}} {x y : C} (h : x = y) :
    eId SSet.{u} x ≫ eqToHom (by rw [h]) = eId SSet.{u} y := by
  subst h
  exact Category.comp_id _

private lemma eComp_eqToHom {C : EnrichedCat.{u, u + 1, u} SSet.{u}}
    {x₁ x₂ y₁ y₂ z₁ z₂ : C} (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂) :
    (eqToHom (by rw [hx, hy]) ⊗ₘ eqToHom (by rw [hy, hz])) ≫ eComp SSet.{u} x₂ y₂ z₂ =
      eComp SSet.{u} x₁ y₁ z₁ ≫ eqToHom (by rw [hx, hz]) := by
  subst hx hy hz
  simp only [eqToHom_refl, tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id]

variable {J : Type u} [Category.{u} J] (D : J ⥤ EnrichedCat.{u, u + 1, u} SSet.{u})

/-- Compatible families of objects in a diagram `D : J ⥤ EnrichedCat.{u, u + 1, u} SSet.{u}`. -/
abbrev LimObj : Type u :=
  { val : ∀ j : J, D.obj j // ∀ ⦃j k : J⦄ (f : j ⟶ k), (D.map f).obj (val j) = val k }

/-- For two sections `x, y : LimObj D`, the diagram `J ⥤ SSet.{u}` of hom-spaces
`j ↦ (x.val j ⟶[SSet] y.val j)`. -/
@[expose] def limHomDiag (x y : LimObj D) : J ⥤ SSet.{u} where
  obj j := x.val j ⟶[SSet.{u}] y.val j
  map {j k} f :=
    (D.map f).map (x.val j) (y.val j) ≫
      eqToHom (by rw [x.property f, y.property f])
  map_id j := by
    have h := enrichedFunctor_congr_map (D.map_id j) (x.val j) (y.val j)
    exact h
  map_comp {j k l} f g := by
    have hfg := enrichedFunctor_congr_map (D.map_comp f g) (x.val j) (y.val j)
    have h1 : (D.map f).obj (x.val j) = x.val k := x.property f
    have h2 : (D.map f).obj (y.val j) = y.val k := y.property f
    have h3 : (D.map g).obj (x.val k) = x.val l := x.property g
    have h4 : (D.map g).obj (y.val k) = y.val l := y.property g
    have hG : ∀ {a₁ a₂ b₁ b₂ : D.obj k} (ha : a₁ = a₂) (hb : b₁ = b₂),
        (D.map g).map a₁ b₁ =
          eqToHom (by rw [ha, hb]) ≫ (D.map g).map a₂ b₂ ≫ eqToHom (by rw [ha, hb]) := by
      intro a₁ a₂ b₁ b₂ ha hb
      subst ha hb
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    have hfg' : (D.map (f ≫ g)).map (x.val j) (y.val j) ≫
        eqToHom (by
          rw [enrichedFunctor_congr_obj (D.map_comp f g) (x.val j),
            enrichedFunctor_congr_obj (D.map_comp f g) (y.val j)]; rfl) =
        (D.map f).map (x.val j) (y.val j) ≫
          (D.map g).map ((D.map f).obj (x.val j)) ((D.map f).obj (y.val j)) := hfg
    calc
      (D.map (f ≫ g)).map (x.val j) (y.val j) ≫
          eqToHom (by rw [x.property (f ≫ g), y.property (f ≫ g)])
        = ((D.map f).map (x.val j) (y.val j) ≫
            (D.map g).map ((D.map f).obj (x.val j)) ((D.map f).obj (y.val j))) ≫
            eqToHom (by rw [h1, h2, h3, h4]) := by
          rw [← hfg', Category.assoc, eqToHom_trans]
      _ = ((D.map f).map (x.val j) (y.val j) ≫ eqToHom (by rw [h1, h2])) ≫
            ((D.map g).map (x.val k) (y.val k) ≫ eqToHom (by rw [h3, h4])) := by
          rw [hG h1 h2]
          simp only [Category.assoc, eqToHom_trans]

/-- Cone for the enriched identity morphism in `limEnrichedCat D`. -/
@[expose] def limIdCone (x : LimObj D) : Cone (limHomDiag D x x) where
  pt := 𝟙_ SSet.{u}
  π :=
    { app j := eId SSet.{u} (x.val j)
      naturality {j k} f := by
        dsimp [limHomDiag]
        rw [Category.id_comp, EnrichedFunctor.map_id_assoc, eId_eqToHom (x.property f)] }

/-- Cone for the enriched composition morphism in `limEnrichedCat D`. -/
@[expose] def limCompCone (x y z : LimObj D) : Cone (limHomDiag D x z) where
  pt := limit (limHomDiag D x y) ⊗ limit (limHomDiag D y z)
  π :=
    { app j :=
        (limit.π (limHomDiag D x y) j ⊗ₘ limit.π (limHomDiag D y z) j) ≫
          eComp SSet.{u} (x.val j) (y.val j) (z.val j)
      naturality {j k} f := by
        have w1 : limit.π (limHomDiag D x y) j ≫
            ((D.map f).map (x.val j) (y.val j) ≫
              eqToHom (by rw [x.property f, y.property f]; rfl)) =
            limit.π (limHomDiag D x y) k := limit.w (limHomDiag D x y) f
        have w2 : limit.π (limHomDiag D y z) j ≫
            ((D.map f).map (y.val j) (z.val j) ≫
              eqToHom (by rw [y.property f, z.property f]; rfl)) =
            limit.π (limHomDiag D y z) k := limit.w (limHomDiag D y z) f
        have h1 := MonoidalCategory.tensorHom_comp_tensorHom
          (limit.π (limHomDiag D x y) j)
          (limit.π (limHomDiag D y z) j)
          ((D.map f).map (x.val j) (y.val j) ≫
            eqToHom (by rw [x.property f, y.property f]))
          ((D.map f).map (y.val j) (z.val j) ≫
            eqToHom (by rw [y.property f, z.property f]))
        have h2 := MonoidalCategory.tensorHom_comp_tensorHom
          ((D.map f).map (x.val j) (y.val j))
          ((D.map f).map (y.val j) (z.val j))
          (eqToHom (by rw [x.property f, y.property f]))
          (eqToHom (by rw [y.property f, z.property f]))
        have hmc : eComp SSet.{u} (x.val j) (y.val j) (z.val j) ≫
            (D.map f).map (x.val j) (z.val j) =
            ((D.map f).map (x.val j) (y.val j) ⊗ₘ
              (D.map f).map (y.val j) (z.val j)) ≫
              eComp SSet.{u} ((D.map f).obj (x.val j))
                ((D.map f).obj (y.val j)) ((D.map f).obj (z.val j)) :=
          (D.map f).map_comp (x.val j) (y.val j) (z.val j)
        calc
          𝟙 _ ≫ (limit.π (limHomDiag D x y) k ⊗ₘ limit.π (limHomDiag D y z) k) ≫
              eComp SSet.{u} (x.val k) (y.val k) (z.val k)
            = ((limit.π (limHomDiag D x y) j ⊗ₘ limit.π (limHomDiag D y z) j) ≫
                (((D.map f).map (x.val j) (y.val j) ⊗ₘ
                  (D.map f).map (y.val j) (z.val j)) ≫
                  (eqToHom (by rw [x.property f, y.property f]) ⊗ₘ
                    eqToHom (by rw [y.property f, z.property f])))) ≫
                eComp SSet.{u} (x.val k) (y.val k) (z.val k) := by
              rw [Category.id_comp, ← w1, ← w2]
              exact congrArg (· ≫ eComp SSet.{u} (x.val k) (y.val k) (z.val k))
                (h1.symm.trans (congrArg _ h2.symm))
          _ = ((limit.π (limHomDiag D x y) j ⊗ₘ limit.π (limHomDiag D y z) j) ≫
                eComp SSet.{u} (x.val j) (y.val j) (z.val j)) ≫
                ((D.map f).map (x.val j) (z.val j) ≫
                  eqToHom (by rw [x.property f, z.property f])) := by
              simp only [Category.assoc,
                eComp_eqToHom (x.property f) (y.property f) (z.property f)]
              have hstep := congrArg
                (fun k ↦ (limit.π (limHomDiag D x y) j ⊗ₘ limit.π (limHomDiag D y z) j) ≫
                  k ≫ eqToHom (by rw [x.property f, z.property f])) hmc.symm
              have hL := congrArg
                (fun k ↦ (limit.π (limHomDiag D x y) j ⊗ₘ limit.π (limHomDiag D y z) j) ≫ k)
                (Category.assoc
                  ((D.map f).map (x.val j) (y.val j) ⊗ₘ (D.map f).map (y.val j) (z.val j))
                  (eComp SSet.{u} ((D.map f).obj (x.val j)) ((D.map f).obj (y.val j))
                    ((D.map f).obj (z.val j)))
                  (eqToHom (by rw [x.property f, z.property f])))
              have hR := congrArg
                (fun k ↦ (limit.π (limHomDiag D x y) j ⊗ₘ limit.π (limHomDiag D y z) j) ≫ k)
                (Category.assoc
                  (eComp SSet.{u} (x.val j) (y.val j) (z.val j))
                  ((D.map f).map (x.val j) (z.val j))
                  (eqToHom (by rw [x.property f, z.property f])))
              exact hL.symm.trans (hstep.trans (hR.trans (Category.assoc _ _ _).symm)) }

/-- The enriched identity morphism in `limEnrichedCat D`. -/
@[expose] def limId (x : LimObj D) : 𝟙_ SSet.{u} ⟶ limit (limHomDiag D x x) :=
  limit.lift (limHomDiag D x x) (limIdCone D x)

/-- The enriched composition morphism in `limEnrichedCat D`. -/
@[expose] def limComp (x y z : LimObj D) :
    limit (limHomDiag D x y) ⊗ limit (limHomDiag D y z) ⟶ limit (limHomDiag D x z) :=
  limit.lift (limHomDiag D x z) (limCompCone D x y z)

lemma limId_π (x : LimObj D) (j : J) :
    limId D x ≫ limit.π (limHomDiag D x x) j = eId SSet.{u} (x.val j) :=
  limit.lift_π (limIdCone D x) j

lemma limComp_π (x y z : LimObj D) (j : J) :
    limComp D x y z ≫ limit.π (limHomDiag D x z) j =
    (limit.π (limHomDiag D x y) j ⊗ₘ limit.π (limHomDiag D y z) j) ≫
      eComp SSet.{u} (x.val j) (y.val j) (z.val j) :=
  limit.lift_π (limCompCone D x y z) j

private lemma monoidal_id_comp_step {V : Type*} [Category V] [MonoidalCategory V]
    {A B C D : V} (u : 𝟙_ V ⟶ A) (pA : A ⟶ C) (pB : B ⟶ D) (e : 𝟙_ V ⟶ C) (c : C ⊗ D ⟶ D)
    (hu : u ≫ pA = e) (he : (λ_ D).inv ≫ (e ▷ D) ≫ c = 𝟙 D) :
    (λ_ B).inv ≫ (u ▷ B) ≫ (pA ⊗ₘ pB) ≫ c = pB := by
  rw [← Category.assoc (u ▷ B), ← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, hu, tensorHom_def, Category.assoc, ← whisker_exchange_assoc,
    ← MonoidalCategory.leftUnitor_inv_naturality_assoc, he, Category.comp_id]

private lemma monoidal_comp_id_step {V : Type*} [Category V] [MonoidalCategory V]
    {A B C D : V} (u : 𝟙_ V ⟶ B) (pA : A ⟶ C) (pB : B ⟶ D) (e : 𝟙_ V ⟶ D) (c : C ⊗ D ⟶ C)
    (hu : u ≫ pB = e) (he : (ρ_ C).inv ≫ (C ◁ e) ≫ c = 𝟙 C) :
    (ρ_ A).inv ≫ (A ◁ u) ≫ (pA ⊗ₘ pB) ≫ c = pA := by
  rw [← Category.assoc (A ◁ u), ← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, hu, tensorHom_def', Category.assoc, whisker_exchange_assoc,
    ← MonoidalCategory.rightUnitor_inv_naturality_assoc, he, Category.comp_id]

private lemma monoidal_assoc_step {V : Type*} [Category V] [MonoidalCategory V]
    {X₁ X₂ X₃ Y₁₂ Y₂₃ A₁ A₂ A₃ B₁₂ B₂₃ Z : V}
    (c₁ : X₁ ⊗ X₂ ⟶ Y₁₂) (c₂ : X₂ ⊗ X₃ ⟶ Y₂₃)
    (p₁ : X₁ ⟶ A₁) (p₂ : X₂ ⟶ A₂) (p₃ : X₃ ⟶ A₃)
    (p₁₂ : Y₁₂ ⟶ B₁₂) (p₂₃ : Y₂₃ ⟶ B₂₃)
    (m₁₂ : A₁ ⊗ A₂ ⟶ B₁₂) (m₂₃ : A₂ ⊗ A₃ ⟶ B₂₃)
    (mL : B₁₂ ⊗ A₃ ⟶ Z) (mR : A₁ ⊗ B₂₃ ⟶ Z)
    (hc₁ : c₁ ≫ p₁₂ = (p₁ ⊗ₘ p₂) ≫ m₁₂)
    (hc₂ : c₂ ≫ p₂₃ = (p₂ ⊗ₘ p₃) ≫ m₂₃)
    (hass : (α_ A₁ A₂ A₃).inv ≫ (m₁₂ ▷ A₃) ≫ mL = (A₁ ◁ m₂₃) ≫ mR) :
    (α_ X₁ X₂ X₃).inv ≫ (c₁ ▷ X₃) ≫ (p₁₂ ⊗ₘ p₃) ≫ mL =
      (X₁ ◁ c₂) ≫ (p₁ ⊗ₘ p₂₃) ≫ mR := by
  rw [← Category.assoc (c₁ ▷ X₃), ← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, hc₁, ← Category.assoc (X₁ ◁ c₂), ← id_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hc₂]
  have hL : ((p₁ ⊗ₘ p₂) ≫ m₁₂) ⊗ₘ p₃ = ((p₁ ⊗ₘ p₂) ⊗ₘ p₃) ≫ (m₁₂ ▷ A₃) := by
    rw [← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  have hR : p₁ ⊗ₘ ((p₂ ⊗ₘ p₃) ≫ m₂₃) = (p₁ ⊗ₘ (p₂ ⊗ₘ p₃)) ≫ (A₁ ◁ m₂₃) := by
    rw [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  rw [hL, hR, Category.assoc, ← MonoidalCategory.associator_inv_naturality_assoc, hass,
    Category.assoc]

private lemma comp_eqToHom_cancel {V : Type*} [Category V] {A B C : V}
    (f : A ⟶ B) (h : B = C) : (f ≫ eqToHom h) ≫ eqToHom h.symm = f := by
  subst h; simp only [eqToHom_refl, Category.comp_id]

private lemma monoidal_map_comp_step {V : Type*} [Category V] [MonoidalCategory V]
    {A B C D E F G H : V}
    (l₁ : A ⟶ B) (l₂ : C ⟶ D) (p₁ : B ⟶ E) (p₂ : D ⟶ F)
    (f₁ : A ⟶ E) (f₂ : C ⟶ F) (m : A ⊗ C ⟶ G) (g : G ⟶ H) (c : E ⊗ F ⟶ H)
    (h₁ : l₁ ≫ p₁ = f₁) (h₂ : l₂ ≫ p₂ = f₂) (hm : m ≫ g = (f₁ ⊗ₘ f₂) ≫ c) :
    m ≫ g = (l₁ ⊗ₘ l₂) ≫ (p₁ ⊗ₘ p₂) ≫ c := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, h₁, h₂, hm]

/-- The explicit limit object of a diagram `D : J ⥤ EnrichedCat.{u, u + 1, u} SSet.{u}`. -/
@[expose] def limEnrichedCat : EnrichedCat.{u, u + 1, u} SSet.{u} where
  α := LimObj D
  str :=
    { Hom x y := limit (limHomDiag D x y)
      id x := limId D x
      comp x y z := limComp D x y z
      id_comp x y := by
        refine limit.hom_ext fun j ↦ ?_
        change (λ_ (limit (limHomDiag D x y))).inv ≫ (limId D x ▷ limit (limHomDiag D x y)) ≫
            limComp D x x y ≫ limit.π (limHomDiag D x y) j =
          𝟙 _ ≫ limit.π (limHomDiag D x y) j
        rw [Category.id_comp, limComp_π]
        exact monoidal_id_comp_step (limId D x) (limit.π (limHomDiag D x x) j)
          (limit.π (limHomDiag D x y) j) (eId SSet.{u} (x.val j))
          (eComp SSet.{u} (x.val j) (x.val j) (y.val j)) (limId_π D x j)
          (e_id_comp SSet.{u} (x.val j) (y.val j))
      comp_id x y := by
        refine limit.hom_ext fun j ↦ ?_
        change (ρ_ (limit (limHomDiag D x y))).inv ≫ (limit (limHomDiag D x y) ◁ limId D y) ≫
            limComp D x y y ≫ limit.π (limHomDiag D x y) j =
          𝟙 _ ≫ limit.π (limHomDiag D x y) j
        rw [Category.id_comp, limComp_π]
        exact monoidal_comp_id_step (limId D y) (limit.π (limHomDiag D x y) j)
          (limit.π (limHomDiag D y y) j) (eId SSet.{u} (y.val j))
          (eComp SSet.{u} (x.val j) (y.val j) (y.val j)) (limId_π D y j)
          (e_comp_id SSet.{u} (x.val j) (y.val j))
      assoc w x y z := by
        refine limit.hom_ext fun j ↦ ?_
        change (α_ _ _ _).inv ≫ (limComp D w x y ▷ _) ≫
            limComp D w y z ≫ limit.π (limHomDiag D w z) j =
          (_ ◁ limComp D x y z) ≫
            limComp D w x z ≫ limit.π (limHomDiag D w z) j
        rw [limComp_π, limComp_π]
        exact monoidal_assoc_step (limComp D w x y) (limComp D x y z)
          (limit.π (limHomDiag D w x) j) (limit.π (limHomDiag D x y) j)
          (limit.π (limHomDiag D y z) j) (limit.π (limHomDiag D w y) j)
          (limit.π (limHomDiag D x z) j)
          (eComp SSet.{u} (w.val j) (x.val j) (y.val j))
          (eComp SSet.{u} (x.val j) (y.val j) (z.val j))
          (eComp SSet.{u} (w.val j) (y.val j) (z.val j))
          (eComp SSet.{u} (w.val j) (x.val j) (z.val j))
          (limComp_π D w x y j) (limComp_π D x y z j)
          (e_assoc SSet.{u} (w.val j) (x.val j) (y.val j) (z.val j)) }

/-- The limiting cone over `D : J ⥤ EnrichedCat.{u, u + 1, u} SSet.{u}`. -/
@[expose] def limCone : Cone D where
  pt := limEnrichedCat D
  π :=
    { app j :=
        { obj x := x.val j
          map x y := limit.π (limHomDiag D x y) j
          map_id x := limId_π D x j
          map_comp x y z := limComp_π D x y z j }
      naturality {j k} f := by
        refine EnrichedFunctor.ext SSet.{u} (fun x ↦ (x.property f).symm) (fun x y ↦ ?_)
        let x' : LimObj D := x
        let y' : LimObj D := y
        have hw : limit.π (limHomDiag D x' y') j ≫ (D.map f).map (x'.val j) (y'.val j) ≫
            eqToHom (by dsimp [limHomDiag]; rw [x'.property f, y'.property f]) =
            limit.π (limHomDiag D x' y') k :=
          limit.w (limHomDiag D x' y') f
        change (𝟙 _ ≫ limit.π (limHomDiag D x' y') k) ≫
            eqToHom (by dsimp [limHomDiag]; rw [(x'.property f).symm, (y'.property f).symm]) =
          limit.π (limHomDiag D x' y') j ≫ (D.map f).map (x'.val j) (y'.val j)
        rw [Category.id_comp, ← hw, Category.assoc]
        exact congrArg (limit.π (limHomDiag D x' y') j ≫ ·)
          (comp_eqToHom_cancel ((D.map f).map (x'.val j) (y'.val j))
            (by dsimp [limHomDiag]; rw [x'.property f, y'.property f])) }

/-- `limCone D` is a limit cone in `EnrichedCat.{u, u + 1, u} SSet.{u}`. -/
def isLimitLimCone : IsLimit (limCone D) where
  lift s :=
    let liftObj (a : s.pt) : LimObj D :=
      ⟨fun j ↦ (s.π.app j).obj a, fun {j k} f ↦ enrichedFunctor_congr_obj (s.w f) a⟩
    let liftMap (a b : s.pt) : (a ⟶[SSet.{u}] b) ⟶ limit (limHomDiag D (liftObj a) (liftObj b)) :=
      limit.lift (limHomDiag D (liftObj a) (liftObj b))
        { pt := a ⟶[SSet.{u}] b
          π :=
            { app j := (s.π.app j).map a b
              naturality {j k} f := by
                dsimp [limHomDiag, liftObj]
                rw [Category.id_comp]
                have ha : (D.map f).obj ((s.π.app j).obj a) = (s.π.app k).obj a :=
                  enrichedFunctor_congr_obj (s.w f) a
                have hb : (D.map f).obj ((s.π.app j).obj b) = (s.π.app k).obj b :=
                  enrichedFunctor_congr_obj (s.w f) b
                have h : ((s.π.app j).map a b ≫
                    (D.map f).map ((s.π.app j).obj a) ((s.π.app j).obj b)) ≫
                    eqToHom (by rw [ha, hb]) =
                  (s.π.app k).map a b := enrichedFunctor_congr_map (s.w f) a b
                rw [Category.assoc] at h
                exact h.symm } }
    have hmap_π (a b : s.pt) (j : J) :
        liftMap a b ≫ limit.π (limHomDiag D (liftObj a) (liftObj b)) j = (s.π.app j).map a b :=
      limit.lift_π _ j
    { obj := liftObj
      map := liftMap
      map_id a := by
        refine limit.hom_ext fun j ↦ ?_
        change (eId SSet.{u} a ≫ liftMap a a) ≫ limit.π (limHomDiag D (liftObj a) (liftObj a)) j =
          limId D (liftObj a) ≫ limit.π (limHomDiag D (liftObj a) (liftObj a)) j
        rw [Category.assoc, hmap_π, limId_π]
        exact (s.π.app j).map_id a
      map_comp a b c := by
        refine limit.hom_ext fun j ↦ ?_
        change (eComp SSet.{u} a b c ≫ liftMap a c) ≫
            limit.π (limHomDiag D (liftObj a) (liftObj c)) j =
          ((liftMap a b ⊗ₘ liftMap b c) ≫ limComp D (liftObj a) (liftObj b) (liftObj c)) ≫
            limit.π (limHomDiag D (liftObj a) (liftObj c)) j
        rw [Category.assoc, hmap_π, Category.assoc, limComp_π]
        exact monoidal_map_comp_step (liftMap a b) (liftMap b c)
          (limit.π (limHomDiag D (liftObj a) (liftObj b)) j)
          (limit.π (limHomDiag D (liftObj b) (liftObj c)) j)
          ((s.π.app j).map a b) ((s.π.app j).map b c)
          (eComp SSet.{u} a b c) ((s.π.app j).map a c)
          (eComp SSet.{u} ((liftObj a).val j) ((liftObj b).val j) ((liftObj c).val j))
          (hmap_π a b j) (hmap_π b c j) ((s.π.app j).map_comp a b c) }
  fac s j := by
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun a b ↦ ?_)
    exact (Category.comp_id _).trans (limit.lift_π _ j)
  uniq s m hm := by
    have hobj (a : s.pt) : m.obj a =
        ⟨fun j ↦ (s.π.app j).obj a, fun {j k} f ↦ enrichedFunctor_congr_obj (s.w f) a⟩ :=
      Subtype.ext (funext fun j ↦ enrichedFunctor_congr_obj (hm j) a)
    refine EnrichedFunctor.ext SSet.{u} hobj (fun a b ↦ ?_)
    refine limit.hom_ext fun j ↦ ?_
    simp only [limit.lift_π]
    have hmap := enrichedFunctor_congr_map (hm j) a b
    dsimp [limCone] at hmap
    have hπ : ∀ {x₁ x₂ y₁ y₂ : LimObj D} (hx : x₁ = x₂) (hy : y₁ = y₂),
        eqToHom (by rw [hx, hy]) ≫ limit.π (limHomDiag D x₂ y₂) j =
          limit.π (limHomDiag D x₁ y₁) j ≫ eqToHom (by rw [hx, hy]) := by
      intro x₁ x₂ y₁ y₂ hx hy
      subst hx hy
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (Category.assoc _ _ _).trans
      ((congrArg (m.map a b ≫ ·) (hπ (hobj a) (hobj b))).trans
        ((Category.assoc _ _ _).symm.trans hmap))

/-- `EnrichedCat.{u, u + 1, u} SSet.{u}` has all `u`-small limits. -/
instance instHasLimitsOfSizeEnrichedCatSSet :
    HasLimitsOfSize.{u, u} (EnrichedCat.{u, u + 1, u} SSet.{u}) where
  has_limits_of_shape _ _ := ⟨fun D ↦ ⟨⟨limCone D, isLimitLimCone D⟩⟩⟩

end Limits

/-! ### 2. Levelwise Category and the Fully Faithful Levelwise Nerve -/

section LevelwiseNerve

/-- The type of objects of the ordinary category `LevelCat C n` at simplex degree `n`. -/
@[expose] def LevelCat (C : EnrichedCat.{u, u + 1, u} SSet.{u}) (_ : SimplexCategoryᵒᵖ) :
    Type u := C

/-- Package an object of `C` as an object of `LevelCat C n`. -/
@[expose] def LevelCat.mk {C : EnrichedCat.{u, u + 1, u} SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (x : C) : LevelCat C n := x

/-- Underlying object of `C` from an object of `LevelCat C n`. -/
@[expose] def LevelCat.val {C : EnrichedCat.{u, u + 1, u} SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (x : LevelCat C n) : C := x

/-- Ordinary category structure on `LevelCat C n` formed by the `n`-simplices of the hom-spaces
of `C`. -/
instance instCategoryLevelCat (C : EnrichedCat.{u, u + 1, u} SSet.{u})
    (n : SimplexCategoryᵒᵖ) : Category.{u} (LevelCat C n) where
  Hom x y := (x.val ⟶[SSet.{u}] y.val).obj n
  id x := (eId SSet.{u} x.val).app n PUnit.unit
  comp {x y z} f g := (eComp SSet.{u} x.val y.val z.val).app n ⟨f, g⟩
  id_comp {x y} f :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{u} x.val y.val) n) f
  comp_id {x y} f :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} x.val y.val) n) f
  assoc {w x y z} f g h :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (e_assoc SSet.{u} w.val x.val y.val z.val) n)
      ((f, (g, h)) : ((w.val ⟶[SSet.{u}] x.val) ⊗ (x.val ⟶[SSet.{u}] y.val) ⊗
        (y.val ⟶[SSet.{u}] z.val)).obj n)

/-- The simplicial transition functor `LevelCat C n₁ ⥤ LevelCat C n₂` along `θ : n₁ ⟶ n₂`,
acting as the identity on objects. -/
@[expose] def levelCatMap (C : EnrichedCat.{u, u + 1, u} SSet.{u})
    {n₁ n₂ : SimplexCategoryᵒᵖ} (θ : n₁ ⟶ n₂) : LevelCat C n₁ ⥤ LevelCat C n₂ where
  obj x := LevelCat.mk x.val
  map {x y} f := (x.val ⟶[SSet.{u}] y.val).map θ f
  map_id x :=
    (ConcreteCategory.congr_hom ((eId SSet.{u} x.val).naturality θ) PUnit.unit).symm
  map_comp {x y z} f g :=
    (ConcreteCategory.congr_hom ((eComp SSet.{u} x.val y.val z.val).naturality θ)
      ((f, g) : ((x.val ⟶[SSet.{u}] y.val) ⊗ (y.val ⟶[SSet.{u}] z.val)).obj n₁)).symm

@[simp] lemma levelCatMap_obj (C : EnrichedCat.{u, u + 1, u} SSet.{u})
    {n₁ n₂ : SimplexCategoryᵒᵖ} (θ : n₁ ⟶ n₂) (x : LevelCat C n₁) :
    (levelCatMap C θ).obj x = LevelCat.mk x.val := rfl

@[simp] lemma levelCatMap_map (C : EnrichedCat.{u, u + 1, u} SSet.{u})
    {n₁ n₂ : SimplexCategoryᵒᵖ} (θ : n₁ ⟶ n₂) {x y : LevelCat C n₁} (f : x ⟶ y) :
    (levelCatMap C θ).map f = (x.val ⟶[SSet.{u}] y.val).map θ f := rfl

lemma levelCatMap_id (C : EnrichedCat.{u, u + 1, u} SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    levelCatMap C (𝟙 n) = 𝟭 (LevelCat C n) :=
  Functor.ext (fun _ ↦ rfl) fun x y f ↦ by
    simp only [levelCatMap_map, Functor.map_id, Functor.id_map]
    change f = 𝟙 x ≫ f ≫ 𝟙 y
    simp only [Category.id_comp, Category.comp_id]

lemma levelCatMap_comp (C : EnrichedCat.{u, u + 1, u} SSet.{u})
    {n₁ n₂ n₃ : SimplexCategoryᵒᵖ} (θ₁ : n₁ ⟶ n₂) (θ₂ : n₂ ⟶ n₃) :
    levelCatMap C (θ₁ ≫ θ₂) = levelCatMap C θ₁ ⋙ levelCatMap C θ₂ :=
  Functor.ext (fun _ ↦ rfl) fun x y f ↦ by
    let g : (LevelCat.mk x.val : LevelCat C n₃) ⟶ LevelCat.mk y.val :=
      ((x.val ⟶[SSet.{u}] y.val).map θ₂) (((x.val ⟶[SSet.{u}] y.val).map θ₁) f)
    have h : ((x.val ⟶[SSet.{u}] y.val).map (θ₁ ≫ θ₂)) f = g :=
      ConcreteCategory.congr_hom ((x.val ⟶[SSet.{u}] y.val).map_comp θ₁ θ₂) f
    change ((x.val ⟶[SSet.{u}] y.val).map (θ₁ ≫ θ₂)) f =
      𝟙 (LevelCat.mk x.val : LevelCat C n₃) ≫ g ≫ 𝟙 (LevelCat.mk y.val : LevelCat C n₃)
    rw [Category.id_comp, Category.comp_id]
    exact h

/-- The functor `LevelCat C n ⥤ LevelCat D n` induced by a simplicial functor `F : C ⟶ D`. -/
@[expose] def levelCatFunctor {C D : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (F : C ⟶ D) (n : SimplexCategoryᵒᵖ) : LevelCat C n ⥤ LevelCat D n where
  obj x := LevelCat.mk (F.obj x.val)
  map {x y} f := (F.map x.val y.val).app n f
  map_id x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id x.val) n) PUnit.unit
  map_comp {x y z} f g :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp x.val y.val z.val) n)
      ((f, g) : ((x.val ⟶[SSet.{u}] y.val) ⊗ (y.val ⟶[SSet.{u}] z.val)).obj n)

@[simp] lemma levelCatFunctor_obj {C D : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (F : C ⟶ D) (n : SimplexCategoryᵒᵖ) (x : LevelCat C n) :
    (levelCatFunctor F n).obj x = LevelCat.mk (F.obj x.val) := rfl

@[simp] lemma levelCatFunctor_map {C D : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (F : C ⟶ D) (n : SimplexCategoryᵒᵖ) {x y : LevelCat C n} (f : x ⟶ y) :
    (levelCatFunctor F n).map f = (F.map x.val y.val).app n f := rfl

lemma levelCatFunctor_comp_map {C D : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (F : C ⟶ D) {n₁ n₂ : SimplexCategoryᵒᵖ} (θ : n₁ ⟶ n₂) :
    levelCatFunctor F n₁ ⋙ levelCatMap D θ = levelCatMap C θ ⋙ levelCatFunctor F n₂ :=
  Functor.ext (fun _ ↦ rfl) fun x y f ↦ by
    let g : (LevelCat.mk (F.obj x.val) : LevelCat D n₂) ⟶ LevelCat.mk (F.obj y.val) :=
      ((F.map x.val y.val).app n₂) (((x.val ⟶[SSet.{u}] y.val).map θ) f)
    have h : ((F.obj x.val ⟶[SSet.{u}] F.obj y.val).map θ) (((F.map x.val y.val).app n₁) f) = g :=
      (types_congr_hom ((F.map x.val y.val).naturality θ) f).symm
    change ((F.obj x.val ⟶[SSet.{u}] F.obj y.val).map θ) (((F.map x.val y.val).app n₁) f) =
      𝟙 (LevelCat.mk (F.obj x.val) : LevelCat D n₂) ≫ g ≫
        𝟙 (LevelCat.mk (F.obj y.val) : LevelCat D n₂)
    rw [Category.id_comp, Category.comp_id]
    exact h

/-- The bisimplicial set `([m], [n]) ↦ (nerve (LevelCat C n)).obj m` associated to `C`. -/
@[expose] def levelwiseNerveObj (C : EnrichedCat.{u, u + 1, u} SSet.{u}) :
    SimplicialObject SSet.{u} where
  obj m :=
    { obj n := (nerve (LevelCat C n)).obj m
      map {n₁ n₂} θ := (nerveMap (levelCatMap C θ)).app m
      map_id n := by
        rw [levelCatMap_id]
        ext c
        exact Functor.comp_id c
      map_comp {n₁ n₂ n₃} θ₁ θ₂ := by
        rw [levelCatMap_comp]
        ext c
        exact (Functor.assoc c (levelCatMap C θ₁) (levelCatMap C θ₂)).symm }
  map {m₁ m₂} φ :=
    { app n := (nerve (LevelCat C n)).map φ
      naturality n₁ n₂ θ := ((nerveMap (levelCatMap C θ)).naturality φ).symm }
  map_id m := by
    refine NatTrans.ext (funext fun n ↦ ?_)
    exact (nerve (LevelCat C n)).map_id m
  map_comp {m₁ m₂ m₃} φ₁ φ₂ := by
    refine NatTrans.ext (funext fun n ↦ ?_)
    exact (nerve (LevelCat C n)).map_comp φ₁ φ₂

/-- The levelwise nerve functor `EnrichedCat.{u, u + 1, u} SSet.{u} ⥤ SimplicialObject SSet.{u}`,
sending `C` to the bisimplicial set `([m], [n]) ↦ (nerve (LevelCat C n)).obj m`. -/
@[expose] def levelwiseNerve :
    EnrichedCat.{u, u + 1, u} SSet.{u} ⥤ SimplicialObject SSet.{u} where
  obj C := levelwiseNerveObj C
  map {C D} F :=
    { app m :=
        { app n := (nerveMap (levelCatFunctor F n)).app m
          naturality n₁ n₂ θ := by
            ext (c : ComposableArrows (LevelCat C n₁) m.unop.len)
            change (c ⋙ levelCatMap C θ) ⋙ levelCatFunctor F n₂ =
              (c ⋙ levelCatFunctor F n₁) ⋙ levelCatMap D θ
            rw [Functor.assoc, Functor.assoc, ← levelCatFunctor_comp_map F θ] }
      naturality m₁ m₂ φ := by
        refine NatTrans.ext (funext fun n ↦ ?_)
        exact (nerveMap (levelCatFunctor F n)).naturality φ }
  map_id C := by
    refine NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun n ↦ ?_))
    ext (c : ComposableArrows (LevelCat C n) m.unop.len)
    exact Functor.comp_id c
  map_comp {C D E} F G := by
    refine NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun n ↦ ?_))
    ext (c : ComposableArrows (LevelCat C n) m.unop.len)
    exact (Functor.assoc c (levelCatFunctor F n) (levelCatFunctor G n)).symm

@[simp] lemma levelwiseNerve_obj_obj_obj (C : EnrichedCat.{u, u + 1, u} SSet.{u})
    (m n : SimplexCategoryᵒᵖ) :
    ((levelwiseNerve.obj C).obj m).obj n = (nerve (LevelCat C n)).obj m := rfl

lemma levelwiseNerve_map_app_app {C D : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (F : C ⟶ D) (m n : SimplexCategoryᵒᵖ) (c : (nerve (LevelCat C n)).obj m) :
    ((levelwiseNerve.map F).app m).app n c = c ⋙ levelCatFunctor F n := rfl

/-- Pointwise naturality for a morphism of simplicial sets. -/
lemma sset_naturality_apply {X Y : SSet.{u}} (α : X ⟶ Y)
    {n₁ n₂ : SimplexCategoryᵒᵖ} (θ : n₁ ⟶ n₂) (x : X.obj n₁) :
    α.app n₂ (X.map θ x) = Y.map θ (α.app n₁ x) :=
  types_congr_hom (α.naturality θ) x

/-- Pointwise naturality in the outer simplicial direction for a morphism of bisimplicial sets. -/
lemma bisimp_naturality_apply {X Y : SimplicialObject SSet.{u}} (α : X ⟶ Y)
    {m₁ m₂ : SimplexCategoryᵒᵖ} (φ : m₁ ⟶ m₂) (n : SimplexCategoryᵒᵖ)
    (x : (X.obj m₁).obj n) :
    (α.app m₂).app n ((X.map φ).app n x) = (Y.map φ).app n ((α.app m₁).app n x) :=
  types_congr_hom (NatTrans.congr_app (α.naturality φ) n) x

/-- Auxiliary preimage of a morphism `levelwiseNerve.obj C ⟶ levelwiseNerve.obj D`. -/
def levelwiseNervePreimage {C D : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (α : levelwiseNerve.obj C ⟶ levelwiseNerve.obj D) : C ⟶ D :=
  let objFun : C → D := fun x ↦
    (((α.app (op ⦋0⦌)).app (op ⦋0⦌)) (ComposableArrows.mk₀ (LevelCat.mk x))).obj 0
  have hobj_deg (n : SimplexCategoryᵒᵖ) (x : C) :
      (((α.app (op ⦋0⦌)).app n) (ComposableArrows.mk₀ (LevelCat.mk x))).obj 0 = objFun x := by
    have hnat := sset_naturality_apply (α.app (op ⦋0⦌))
      (SimplexCategory.const ⦋0⦌ n.unop 0).op (ComposableArrows.mk₀ (LevelCat.mk x))
    have hmk : ((levelwiseNerve.obj C).obj (op ⦋0⦌)).map
        (SimplexCategory.const ⦋0⦌ n.unop 0).op (ComposableArrows.mk₀ (LevelCat.mk x)) =
        ComposableArrows.mk₀ (LevelCat.mk x) := ComposableArrows.ext₀ rfl
    rw [hmk] at hnat
    exact congrArg (fun c : ComposableArrows (LevelCat D (op ⦋0⦌)) 0 ↦ (c.obj 0).val) hnat.symm
  have hmap_src (n : SimplexCategoryᵒᵖ) (x y : C) (f : (x ⟶[SSet.{u}] y).obj n) :
      (((α.app (op ⦋1⦌)).app n) (ComposableArrows.mk₁ (X₀ := LevelCat.mk x)
        (X₁ := LevelCat.mk y) f)).obj 0 = LevelCat.mk (objFun x) := by
    have hnat := bisimp_naturality_apply α (SimplexCategory.δ (1 : Fin 2)).op n
      (ComposableArrows.mk₁ (X₀ := LevelCat.mk x) (X₁ := LevelCat.mk y) f)
    have hsrc : ((levelwiseNerve.obj C).map (SimplexCategory.δ (1 : Fin 2)).op).app n
        (ComposableArrows.mk₁ (X₀ := LevelCat.mk x) (X₁ := LevelCat.mk y) f) =
        ComposableArrows.mk₀ (LevelCat.mk x) := ComposableArrows.ext₀ rfl
    rw [hsrc] at hnat
    have h0 := congrArg (fun c : ComposableArrows (LevelCat D n) 0 ↦ (c.obj 0).val) hnat
    exact h0.symm.trans (hobj_deg n x)
  have hmap_tgt (n : SimplexCategoryᵒᵖ) (x y : C) (f : (x ⟶[SSet.{u}] y).obj n) :
      (((α.app (op ⦋1⦌)).app n) (ComposableArrows.mk₁ (X₀ := LevelCat.mk x)
        (X₁ := LevelCat.mk y) f)).obj 1 = LevelCat.mk (objFun y) := by
    have hnat := bisimp_naturality_apply α (SimplexCategory.δ (0 : Fin 2)).op n
      (ComposableArrows.mk₁ (X₀ := LevelCat.mk x) (X₁ := LevelCat.mk y) f)
    have htgt : ((levelwiseNerve.obj C).map (SimplexCategory.δ (0 : Fin 2)).op).app n
        (ComposableArrows.mk₁ (X₀ := LevelCat.mk x) (X₁ := LevelCat.mk y) f) =
        ComposableArrows.mk₀ (LevelCat.mk y) := ComposableArrows.ext₀ rfl
    rw [htgt] at hnat
    have h1 := congrArg (fun c : ComposableArrows (LevelCat D n) 0 ↦ (c.obj 0).val) hnat
    exact h1.symm.trans (hobj_deg n y)
  let mapApp (x y : C) (n : SimplexCategoryᵒᵖ) (f : (x ⟶[SSet.{u}] y).obj n) :
      (LevelCat.mk (objFun x) : LevelCat D n) ⟶ LevelCat.mk (objFun y) :=
    eqToHom (hmap_src n x y f).symm ≫
      (((α.app (op ⦋1⦌)).app n) (ComposableArrows.mk₁ (X₀ := LevelCat.mk x)
        (X₁ := LevelCat.mk y) f)).hom ≫
      eqToHom (hmap_tgt n x y f)
  { obj := objFun
    map x y :=
      { app n := ↾fun f ↦ mapApp x y n f
        naturality n₁ n₂ θ := by
          ext f
          have hnat := sset_naturality_apply (α.app (op ⦋1⦌)) θ
            (ComposableArrows.mk₁ (X₀ := LevelCat.mk x) (X₁ := LevelCat.mk y) f)
          have hmk : ((levelwiseNerve.obj C).obj (op ⦋1⦌)).map θ
              (ComposableArrows.mk₁ (X₀ := LevelCat.mk x) (X₁ := LevelCat.mk y) f) =
              ComposableArrows.mk₁ (X₀ := LevelCat.mk x) (X₁ := LevelCat.mk y)
                ((x ⟶[SSet.{u}] y).map θ f) :=
            ComposableArrows.ext₁ rfl rfl (by
              let g : (LevelCat.mk x : LevelCat C n₂) ⟶ LevelCat.mk y := (x ⟶[SSet.{u}] y).map θ f
              change g = 𝟙 _ ≫ g ≫ 𝟙 _
              rw [Category.id_comp, Category.comp_id])
          rw [hmk] at hnat
          have hcast : ∀ {c₁ c₂ : ComposableArrows (LevelCat D n₂) 1} (hc : c₁ = c₂)
              (h0 : LevelCat.mk (objFun x) = c₁.obj 0) (h1 : c₁.obj 1 = LevelCat.mk (objFun y)),
              eqToHom h0 ≫ c₁.hom ≫ eqToHom h1 =
                eqToHom (hc ▸ h0) ≫ c₂.hom ≫ eqToHom (hc ▸ h1) := by
            intro c₁ c₂ hc h0 h1; subst hc; rfl
          change eqToHom (hmap_src n₂ x y ((x ⟶[SSet.{u}] y).map θ f)).symm ≫
              (((α.app (op ⦋1⦌)).app n₂) (ComposableArrows.mk₁ (X₀ := LevelCat.mk x)
                (X₁ := LevelCat.mk y) ((x ⟶[SSet.{u}] y).map θ f))).hom ≫
              eqToHom (hmap_tgt n₂ x y ((x ⟶[SSet.{u}] y).map θ f)) =
            (levelCatMap D θ).map (eqToHom (hmap_src n₁ x y f).symm ≫
              (((α.app (op ⦋1⦌)).app n₁) (ComposableArrows.mk₁ (X₀ := LevelCat.mk x)
                (X₁ := LevelCat.mk y) f)).hom ≫
              eqToHom (hmap_tgt n₁ x y f))
          rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
          exact hcast hnat (hmap_src n₂ x y ((x ⟶[SSet.{u}] y).map θ f)).symm
            (hmap_tgt n₂ x y ((x ⟶[SSet.{u}] y).map θ f)) }
    map_id x := by
      ext n ⟨⟩
      let c₀ : ComposableArrows (LevelCat C n) 0 := ComposableArrows.mk₀ (LevelCat.mk x)
      let c₁ : ComposableArrows (LevelCat C n) 1 :=
        ComposableArrows.mk₁ (X₀ := LevelCat.mk x) (X₁ := LevelCat.mk x)
          ((eId SSet.{u} x).app n PUnit.unit)
      have hnat : ((α.app (op ⦋1⦌)).app n) c₁ =
          ((levelwiseNerve.obj D).map (SimplexCategory.σ (0 : Fin 1)).op).app n
            (((α.app (op ⦋0⦌)).app n) c₀) := by
        have h := bisimp_naturality_apply α (SimplexCategory.σ (0 : Fin 1)).op n c₀
        have hσ : ((levelwiseNerve.obj C).map (SimplexCategory.σ (0 : Fin 1)).op).app n c₀ = c₁ :=
          ComposableArrows.ext₁ rfl rfl (by
            change 𝟙 (LevelCat.mk x : LevelCat C n) =
              𝟙 (LevelCat.mk x : LevelCat C n) ≫ 𝟙 _ ≫ 𝟙 _
            simp only [Category.id_comp])
        exact (congrArg _ hσ.symm).trans h
      have hcast : ∀ {c₁ c₂ : ComposableArrows (LevelCat D n) 1} (hc : c₁ = c₂)
          (h0 : LevelCat.mk (objFun x) = c₁.obj 0) (h1 : c₁.obj 1 = LevelCat.mk (objFun x)),
          eqToHom h0 ≫ c₁.hom ≫ eqToHom h1 =
            eqToHom (hc ▸ h0) ≫ c₂.hom ≫ eqToHom (hc ▸ h1) := by
        intro c₁ c₂ hc h0 h1; subst hc; rfl
      change eqToHom (hmap_src n x x ((eId SSet.{u} x).app n PUnit.unit)).symm ≫
          (((α.app (op ⦋1⦌)).app n) c₁).hom ≫
          eqToHom (hmap_tgt n x x ((eId SSet.{u} x).app n PUnit.unit)) =
        𝟙 (LevelCat.mk (objFun x))
      refine (hcast hnat (hmap_src n x x _).symm (hmap_tgt n x x _)).trans ?_
      have hσid : (((levelwiseNerve.obj D).map (SimplexCategory.σ (0 : Fin 1)).op).app n
          (((α.app (op ⦋0⦌)).app n) c₀)).hom = 𝟙 ((((α.app (op ⦋0⦌)).app n) c₀).obj 0) :=
        (((α.app (op ⦋0⦌)).app n) c₀).map_id 0
      refine (congrArg (fun k ↦ eqToHom _ ≫ k ≫ eqToHom _) hσid).trans ?_
      have h0 : LevelCat.mk (objFun x) = (((α.app (op ⦋0⦌)).app n) c₀).obj 0 :=
        (hmap_src n x x _).symm.trans
          (congrArg (fun c : ComposableArrows (LevelCat D n) 1 ↦ c.obj 0) hnat)
      change eqToHom h0 ≫ 𝟙 ((((α.app (op ⦋0⦌)).app n) c₀).obj 0) ≫ eqToHom h0.symm =
        𝟙 (LevelCat.mk (objFun x))
      rw [Category.id_comp, eqToHom_trans, eqToHom_refl]
    map_comp x y z := by
      ext n ⟨f, g⟩
      let f' : (LevelCat.mk x : LevelCat C n) ⟶ LevelCat.mk y := f
      let g' : (LevelCat.mk y : LevelCat C n) ⟶ LevelCat.mk z := g
      let c₂ : ComposableArrows (LevelCat C n) 2 := ComposableArrows.mk₂ f' g'
      let d₂ : ComposableArrows (LevelCat D n) 2 := (α.app (op ⦋2⦌)).app n c₂
      have hd₂ : (nerve (LevelCat D n)).map (SimplexCategory.δ (2 : Fin 3)).op d₂ =
          (α.app (op ⦋1⦌)).app n (ComposableArrows.mk₁ f') := by
        have h := bisimp_naturality_apply α (SimplexCategory.δ (2 : Fin 3)).op n c₂
        have hc : ((levelwiseNerve.obj C).map (SimplexCategory.δ (2 : Fin 3)).op).app n c₂ =
            ComposableArrows.mk₁ f' := nerve.δ₂_mk₂_eq f' g'
        exact h.symm.trans (congrArg _ hc)
      have hd₀ : (nerve (LevelCat D n)).map (SimplexCategory.δ (0 : Fin 3)).op d₂ =
          (α.app (op ⦋1⦌)).app n (ComposableArrows.mk₁ g') := by
        have h := bisimp_naturality_apply α (SimplexCategory.δ (0 : Fin 3)).op n c₂
        have hc : ((levelwiseNerve.obj C).map (SimplexCategory.δ (0 : Fin 3)).op).app n c₂ =
            ComposableArrows.mk₁ g' := nerve.δ₀_mk₂_eq f' g'
        exact h.symm.trans (congrArg _ hc)
      have hd₁ : (nerve (LevelCat D n)).map (SimplexCategory.δ (1 : Fin 3)).op d₂ =
          (α.app (op ⦋1⦌)).app n (ComposableArrows.mk₁ (f' ≫ g')) := by
        have h := bisimp_naturality_apply α (SimplexCategory.δ (1 : Fin 3)).op n c₂
        have hc : ((levelwiseNerve.obj C).map (SimplexCategory.δ (1 : Fin 3)).op).app n c₂ =
            ComposableArrows.mk₁ (f' ≫ g') := nerve.δ₁_mk₂_eq f' g'
        exact h.symm.trans (congrArg _ hc)
      have ho0 : d₂.obj 0 = LevelCat.mk (objFun x) :=
        (congrArg (fun c : ComposableArrows (LevelCat D n) 1 ↦ c.obj 0) hd₂).trans
          (hmap_src n x y f)
      have ho1 : d₂.obj 1 = LevelCat.mk (objFun y) :=
        (congrArg (fun c : ComposableArrows (LevelCat D n) 1 ↦ c.obj 1) hd₂).trans
          (hmap_tgt n x y f)
      have ho2 : d₂.obj 2 = LevelCat.mk (objFun z) :=
        (congrArg (fun c : ComposableArrows (LevelCat D n) 1 ↦ c.obj 1) hd₀).trans
          (hmap_tgt n y z g)
      have hcast : ∀ {a b : LevelCat D n} {c₁ c₂ : ComposableArrows (LevelCat D n) 1}
          (hc : c₁ = c₂) (h0 : c₂.obj 0 = a) (h1 : c₂.obj 1 = b),
          eqToHom h0.symm ≫ c₂.hom ≫ eqToHom h1 =
            eqToHom (hc.symm ▸ h0).symm ≫ c₁.hom ≫ eqToHom (hc.symm ▸ h1) := by
        intro a b c₁ c₂ hc h0 h1; subst hc; rfl
      have h01 : mapApp x y n f = eqToHom ho0.symm ≫ d₂.map' 0 1 ≫ eqToHom ho1 :=
        hcast hd₂ (hmap_src n x y f) (hmap_tgt n x y f)
      have h12 : mapApp y z n g = eqToHom ho1.symm ≫ d₂.map' 1 2 ≫ eqToHom ho2 :=
        hcast hd₀ (hmap_src n y z g) (hmap_tgt n y z g)
      have h02 : mapApp x z n ((eComp SSet.{u} x y z).app n ⟨f, g⟩) =
          eqToHom ho0.symm ≫ d₂.map' 0 2 ≫ eqToHom ho2 :=
        hcast hd₁ (hmap_src n x z _) (hmap_tgt n x z _)
      change mapApp x z n ((eComp SSet.{u} x y z).app n ⟨f, g⟩) =
        mapApp x y n f ≫ mapApp y z n g
      rw [h01, h12, h02]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (d₂.map' 0 1), ComposableArrows.map'_comp d₂ 0 1 2] }

/-- `levelwiseNerve` is fully faithful. -/
def fullyFaithfulLevelwiseNerve : levelwiseNerve.{u}.FullyFaithful where
  preimage α := levelwiseNervePreimage α
  map_preimage {C D} α := by
    refine NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun n ↦ ?_))
    ext (c : ComposableArrows (LevelCat C n) m.unop.len)
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
    · have hnat := bisimp_naturality_apply α (SimplexCategory.const ⦋0⦌ m.unop i).op n c
      have hc : ((levelwiseNerve.obj C).map (SimplexCategory.const ⦋0⦌ m.unop i).op).app n c =
          ComposableArrows.mk₀ (c.obj i) := ComposableArrows.ext₀ rfl
      rw [hc] at hnat
      have h0 := congrArg (fun d : ComposableArrows (LevelCat D n) 0 ↦ (d.obj 0).val) hnat
      have hdeg := sset_naturality_apply (α.app (op ⦋0⦌))
        (SimplexCategory.const ⦋0⦌ n.unop 0).op (ComposableArrows.mk₀ (c.obj i))
      have hmk : ((levelwiseNerve.obj C).obj (op ⦋0⦌)).map
          (SimplexCategory.const ⦋0⦌ n.unop 0).op (ComposableArrows.mk₀ (c.obj i)) =
          ComposableArrows.mk₀ (LevelCat.mk (c.obj i).val) := ComposableArrows.ext₀ rfl
      rw [hmk] at hdeg
      have hdeg0 := congrArg (fun d : ComposableArrows (LevelCat D (op ⦋0⦌)) 0 ↦ (d.obj 0).val)
        hdeg
      exact hdeg0.trans h0
    · let i₀ : Fin (m.unop.len + 1) := ⟨i, by omega⟩
      let i₁ : Fin (m.unop.len + 1) := ⟨i + 1, by omega⟩
      have hij : i₀ ≤ i₁ := Nat.le_succ i
      let φ : ⦋1⦌ ⟶ m.unop := SimplexCategory.mkHom
        ⟨fun k ↦ if k = 0 then i₀ else i₁, fun a b hab ↦ by
          fin_cases a <;> fin_cases b
          · exact le_rfl
          · exact hij
          · exact absurd hab (by decide)
          · exact le_rfl⟩
      have hnat := bisimp_naturality_apply α φ.op n c
      have hc : ((levelwiseNerve.obj C).map φ.op).app n c =
          ComposableArrows.mk₁ (c.map' i (i + 1)) :=
        ComposableArrows.ext₁ rfl rfl (by
          change c.map _ = 𝟙 _ ≫ c.map _ ≫ 𝟙 _
          simp only [Category.id_comp, Category.comp_id]
          rfl)
      rw [hc] at hnat
      have hcast : ∀ {a b : LevelCat D n} {c₁ c₂ : ComposableArrows (LevelCat D n) 1}
          (hc : c₁ = c₂) (h0 : a = c₁.obj 0) (h1 : c₁.obj 1 = b),
          eqToHom h0 ≫ c₁.hom ≫ eqToHom h1 =
            eqToHom (hc ▸ h0) ≫ c₂.hom ≫ eqToHom (hc ▸ h1) := by
        intro a b c₁ c₂ hc h0 h1; subst hc; rfl
      change eqToHom _ ≫ (((α.app (op ⦋1⦌)).app n) (ComposableArrows.mk₁ (c.map' i (i + 1)))).hom ≫
        eqToHom _ = eqToHom _ ≫ (((α.app m).app n) c).map' i (i + 1) ≫ eqToHom _
      refine (hcast hnat _ _).trans ?_
      have hφ : ∀ (d : ComposableArrows (LevelCat D n) m.unop.len)
          {a b : LevelCat D n}
          (h0 : a = (((levelwiseNerve.obj D).map φ.op).app n d).obj 0)
          (h1 : (((levelwiseNerve.obj D).map φ.op).app n d).obj 1 = b)
          (h0' : a = d.obj ⟨i, by omega⟩) (h1' : d.obj ⟨i + 1, by omega⟩ = b),
          eqToHom h0 ≫ (((levelwiseNerve.obj D).map φ.op).app n d).hom ≫ eqToHom h1 =
            eqToHom h0' ≫ d.map' i (i + 1) ≫ eqToHom h1' := by
        intro d a b h0 h1 h0' h1'
        rfl
      exact hφ ((α.app m).app n c) _ _ _ _
  preimage_map {C D} F := by
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
    ext n f
    let g : (LevelCat.mk (F.obj x) : LevelCat D n) ⟶ LevelCat.mk (F.obj y) := (F.map x y).app n f
    change eqToHom (rfl : LevelCat.mk (F.obj x) = LevelCat.mk (F.obj x)) ≫ g ≫
      eqToHom (rfl : LevelCat.mk (F.obj y) = LevelCat.mk (F.obj y)) = g
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

instance instFaithfulLevelwiseNerve : levelwiseNerve.{u}.Faithful :=
  fullyFaithfulLevelwiseNerve.faithful

instance instFullLevelwiseNerve : levelwiseNerve.{u}.Full :=
  fullyFaithfulLevelwiseNerve.full

end LevelwiseNerve

end CategoryTheory.EnrichedCat
