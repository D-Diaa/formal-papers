module

public import PaperLib.CategoryTheory.Groupoid.HigherRankGraph.ZappaSzep
public import Mathlib.CategoryTheory.Groupoid.Discrete

/-!
# Trivial Product Actions and the Binary Odometer Zappa–Szép Action

This module constructs concrete Zappa–Szép actions of groupoids on categories, establishing
direct-product identifications and the non-semidirect degree-preserving binary odometer action:

1. **Single-object trivial actions and multi-object constant-isotropy actions**:
   - `ZappaSzepAction.trivial M H`: trivial action of `SingleObj H` on `SingleObj M` (`g · x = x`,
     `g|_x = g`), with strict functor inverses `trivialToProd` and `trivialFromProd`, categorical
     equivalence `trivialEquivalence`, and isomorphism `trivialCatIso` in `Cat`.
   - `ZappaSzepAction.constIsotropy 𝒳 H`: constant-isotropy action of `Discrete 𝒳 × SingleObj H`
     ($V \times H$) on any category `𝒳`, with strict mutual inverses `constIsotropyToProd` and
     `constIsotropyFromProd`, equivalence `constIsotropyEquivalence`, and isomorphism
     `constIsotropyCatIso` in `Cat`.
2. **Binary odometer Zappa–Szép action (`odometerZappaSzepAction`)**: little-endian binary word
   evaluation `binaryWordVal`, binary odometer addition `odometerWordAct`/`odometerFreeAct`, and
   carry quotient `odometerWordCarry`/`odometerFreeCarry` satisfying Euclidean division by
   $2^{|w|}$, yielding a degree-preserving Zappa–Szép action of `SingleObj (Multiplicative ℤ)` on
   the word-pair $2$-graph `SingleObj (FreeMonoid Bool × FreeMonoid Bool)` with nontrivial action
   and nontrivial carry restriction.

## Main declarations

- `PaperLib.CategoryTheory.ZappaSzepAction.trivial`,
  `PaperLib.CategoryTheory.ZappaSzepAction.trivialEquivalence`,
  `PaperLib.CategoryTheory.ZappaSzepAction.trivialCatIso`: trivial single-object Zappa–Szép action
  and identification `BM ⋈ BH ≅ B(M × H)`.
- `PaperLib.CategoryTheory.constIsotropyEquiv`,
  `PaperLib.CategoryTheory.ZappaSzepAction.constIsotropy`,
  `PaperLib.CategoryTheory.ZappaSzepAction.constIsotropyEquivalence`,
  `PaperLib.CategoryTheory.ZappaSzepAction.constIsotropyCatIso`: multi-object constant-isotropy
  Zappa–Szép action and identification `𝒳 ⋈ (V × H) ≅ 𝒳 × BH`.
- `PaperLib.CategoryTheory.HigherRankGraph.binaryWordVal`,
  `PaperLib.CategoryTheory.HigherRankGraph.odometerWordAct`,
  `PaperLib.CategoryTheory.HigherRankGraph.odometerWordCarry`,
  `PaperLib.CategoryTheory.HigherRankGraph.odometerFreeAct`,
  `PaperLib.CategoryTheory.HigherRankGraph.odometerFreeCarry`,
  `PaperLib.CategoryTheory.odometerZappaSzepAction`,
  `PaperLib.CategoryTheory.isSizePreserving_odometerZappaSzepAction`: binary odometer Zappa–Szép
  action on `SingleObj (FreeMonoid Bool × FreeMonoid Bool)`, Euclidean division specification,
  degree preservation, and nontriviality witnesses.

## References

- V. Nekrashevych, *Self-Similar Groups*, Math. Surveys Monogr. 117, AMS, 2005,
  DOI `10.1090/surv/117`, ISBN `9780821838310`.
- N. Brownlowe, J. Ramagge, D. Robertson, and M. F. Whittaker, *Zappa–Szép products of semigroups
  and their C*-algebras*, J. Funct. Anal. 266 (2014), 3937–3967,
  DOI `10.1016/j.jfa.2013.12.025`.
- N. Brownlowe, D. Pask, J. Ramagge, D. Robertson, and M. F. Whittaker, *Zappa–Szép product
  groupoids and C*-blends*, Semigroup Forum 94 (2017), 500–519,
  DOI `10.1007/s00233-016-9775-z`.
-/

public section

universe v₁ u u₁ u₂

open _root_.CategoryTheory

namespace PaperLib.CategoryTheory

/-! ### 1. Trivial single-object and constant-isotropy Zappa–Szép actions -/

section TrivialAndConstIsotropy

/-- Trivial Zappa–Szép action of a single-object groupoid `SingleObj H` on a single-object monoid
category `SingleObj M` (`g · x = x`, `g|_x = g`). -/
@[expose] def ZappaSzepAction.trivial (M : Type u₁) (H : Type u₂) [Monoid M] [Group H] :
    ZappaSzepAction (SingleObj M) (SingleObj H) (Equiv.refl Unit) where
  target {a _ _} _ _ := a
  act _ x := x
  res g _ := g
  id_act _ := rfl
  comp_act _ _ _ := rfl
  act_id _ := rfl
  id_res _ := rfl
  res_id _ := rfl
  res_comp _ _ _ := rfl
  comp_res _ _ _ := rfl
  act_comp _ _ _ := rfl

@[simp, grind =] theorem ZappaSzepAction.trivial_target (M : Type u₁) (H : Type u₂)
    [Monoid M] [Group H] {a b c : SingleObj H} (g : b ⟶ c)
    (x : @Quiver.Hom (SingleObj M) inferInstance a b) :
    (ZappaSzepAction.trivial M H).target g x = a := rfl

@[simp, grind =] theorem ZappaSzepAction.trivial_act (M : Type u₁) (H : Type u₂)
    [Monoid M] [Group H] {a b c : SingleObj H} (g : b ⟶ c)
    (x : @Quiver.Hom (SingleObj M) inferInstance a b) :
    (ZappaSzepAction.trivial M H).act g x = x := rfl

@[simp, grind =] theorem ZappaSzepAction.trivial_res (M : Type u₁) (H : Type u₂)
    [Monoid M] [Group H] {a b c : SingleObj H} (g : b ⟶ c)
    (x : @Quiver.Hom (SingleObj M) inferInstance a b) :
    (ZappaSzepAction.trivial M H).res g x = g := rfl

/-- Comparison functor from `ZappaSzepCat (trivial M H)` to `SingleObj (M × H)`. -/
@[expose] def ZappaSzepAction.trivialToProd (M : Type u₁) (H : Type u₂) [Monoid M] [Group H] :
    ZappaSzepCat (ZappaSzepAction.trivial M H) ⥤ SingleObj (M × H) where
  obj _ := SingleObj.star (M × H)
  map f := (f.x, f.g)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Inverse comparison functor from `SingleObj (M × H)` to `ZappaSzepCat (trivial M H)`. -/
@[expose] def ZappaSzepAction.trivialFromProd (M : Type u₁) (H : Type u₂) [Monoid M] [Group H] :
    SingleObj (M × H) ⥤ ZappaSzepCat (ZappaSzepAction.trivial M H) where
  obj _ := ⟨SingleObj.star H⟩
  map p := ⟨SingleObj.star H, p.1, p.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Strict functor identity `trivialToProd ⋙ trivialFromProd = 𝟭 _`. -/
@[simp] theorem ZappaSzepAction.trivialToProd_comp_fromProd (M : Type u₁) (H : Type u₂)
    [Monoid M] [Group H] :
    ZappaSzepAction.trivialToProd M H ⋙ ZappaSzepAction.trivialFromProd M H =
      𝟭 (ZappaSzepCat (ZappaSzepAction.trivial M H)) := rfl

/-- Strict functor identity `trivialFromProd ⋙ trivialToProd = 𝟭 _`. -/
@[simp] theorem ZappaSzepAction.trivialFromProd_comp_toProd (M : Type u₁) (H : Type u₂)
    [Monoid M] [Group H] :
    ZappaSzepAction.trivialFromProd M H ⋙ ZappaSzepAction.trivialToProd M H =
      𝟭 (SingleObj (M × H)) := rfl

/-- The external Zappa–Szép product of a trivial action `BM ⋈ BH` is equivalent (strictly
isomorphic on objects and hom-sets) to `SingleObj (M × H)`. -/
@[expose] def ZappaSzepAction.trivialEquivalence (M : Type u₁) (H : Type u₂)
    [Monoid M] [Group H] :
    ZappaSzepCat (ZappaSzepAction.trivial M H) ≌ SingleObj (M × H) where
  functor := ZappaSzepAction.trivialToProd M H
  inverse := ZappaSzepAction.trivialFromProd M H
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := _root_.Prod.ext (mul_one _) (mul_one _)

/-- Strict categorical isomorphism `BM ⋈ BH ≅ B(M × H)` in `Cat`. -/
@[expose] def ZappaSzepAction.trivialCatIso (M H : Type u) [Monoid M] [Group H] :
    Cat.of (ZappaSzepCat (ZappaSzepAction.trivial M H)) ≅ Cat.of (SingleObj (M × H)) where
  hom := (ZappaSzepAction.trivialToProd M H).toCatHom
  inv := (ZappaSzepAction.trivialFromProd M H).toCatHom
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Canonical object equivalence between the constant-isotropy groupoid `Discrete 𝒳 × SingleObj H`
($V \times H$) and `𝒳`. -/
@[expose] def constIsotropyEquiv (𝒳 : Type u₁) (H : Type u₂) : Discrete 𝒳 × SingleObj H ≃ 𝒳 where
  toFun p := p.1.as
  invFun X := (Discrete.mk X, SingleObj.star H)
  left_inv p := by rcases p with ⟨⟨_⟩, ⟨⟩⟩; rfl
  right_inv _ := rfl

/-- Definitional formula for `PaperLib.CategoryTheory.constIsotropyEquiv`. -/
theorem constIsotropyEquiv_def (𝒳 : Type u₁) (H : Type u₂) :
    (constIsotropyEquiv 𝒳 H : Discrete 𝒳 × SingleObj H → 𝒳) = fun p ↦ p.1.as := rfl

@[simp, grind =] theorem constIsotropyEquiv_apply (𝒳 : Type u₁) (H : Type u₂)
    (p : Discrete 𝒳 × SingleObj H) : constIsotropyEquiv 𝒳 H p = p.1.as := rfl

@[simp, grind =] theorem constIsotropyEquiv_symm_apply (𝒳 : Type u₁) (H : Type u₂) (X : 𝒳) :
    (constIsotropyEquiv 𝒳 H).symm X = (Discrete.mk X, SingleObj.star H) := rfl

/-- Multi-object trivial Zappa–Szép action of the constant-isotropy groupoid
`Discrete 𝒳 × SingleObj H` ($V \times H$) on any category `𝒳`, sending `(v, g) · x ↦ x` and
`(v, g)|_x ↦ (dom(x), g)`. -/
@[expose] def ZappaSzepAction.constIsotropy (𝒳 : Type u₁) [Category.{v₁} 𝒳] (H : Type u₂)
    [Group H] :
    ZappaSzepAction 𝒳 (Discrete 𝒳 × SingleObj H) (constIsotropyEquiv 𝒳 H) where
  target {a _ _} _ _ := a
  act g x := x ≫ eqToHom g.1.eq
  res g _ := (𝟙 _, g.2)
  id_act x := Arrow.arrow_mk_comp_eqToHom x _
  comp_act {a b c d} g h x := by
    have hbc : b = c := _root_.Prod.ext (Discrete.ext h.1.eq) (Subsingleton.elim b.2 c.2)
    have hcd : c = d := _root_.Prod.ext (Discrete.ext g.1.eq) (Subsingleton.elim c.2 d.2)
    cases hbc; cases hcd
    dsimp only [constIsotropyEquiv_apply] at x ⊢
    simp
  act_id {b c} g := by
    have hbc : b = c := _root_.Prod.ext (Discrete.ext g.1.eq) (Subsingleton.elim b.2 c.2)
    cases hbc
    dsimp only [constIsotropyEquiv_apply]
    simp
  id_res {a _} _ := by rcases a with ⟨⟨_⟩, ⟨⟩⟩; rfl
  res_id {b c} g := by
    have hbc : b = c := _root_.Prod.ext (Discrete.ext g.1.eq) (Subsingleton.elim b.2 c.2)
    cases hbc
    rcases b with ⟨⟨b⟩, ⟨⟩⟩; rcases g with ⟨g₁, g₂⟩
    have hg₁ : g₁ = 𝟙 (Discrete.mk b) := Subsingleton.elim _ _
    subst hg₁; rfl
  res_comp _ _ _ := rfl
  comp_res {a b c d} g h _ := by
    have hbc : b = c := _root_.Prod.ext (Discrete.ext h.1.eq) (Subsingleton.elim b.2 c.2)
    have hcd : c = d := _root_.Prod.ext (Discrete.ext g.1.eq) (Subsingleton.elim c.2 d.2)
    cases hbc; cases hcd; rfl
  act_comp {z a b c} g x y := by
    have hbc : b = c := _root_.Prod.ext (Discrete.ext g.1.eq) (Subsingleton.elim b.2 c.2)
    cases hbc
    dsimp only [constIsotropyEquiv_apply] at x y ⊢
    simp

@[simp, grind =] theorem ZappaSzepAction.constIsotropy_target (𝒳 : Type u₁) [Category.{v₁} 𝒳]
    (H : Type u₂) [Group H] {a b c : Discrete 𝒳 × SingleObj H} (g : b ⟶ c)
    (x : constIsotropyEquiv 𝒳 H a ⟶ constIsotropyEquiv 𝒳 H b) :
    (ZappaSzepAction.constIsotropy 𝒳 H).target g x = a := rfl

@[simp, grind =] theorem ZappaSzepAction.constIsotropy_act (𝒳 : Type u₁) [Category.{v₁} 𝒳]
    (H : Type u₂) [Group H] {a b c : Discrete 𝒳 × SingleObj H} (g : b ⟶ c)
    (x : constIsotropyEquiv 𝒳 H a ⟶ constIsotropyEquiv 𝒳 H b) :
    (ZappaSzepAction.constIsotropy 𝒳 H).act g x = x ≫ eqToHom g.1.eq := rfl

@[simp, grind =] theorem ZappaSzepAction.constIsotropy_res (𝒳 : Type u₁) [Category.{v₁} 𝒳]
    (H : Type u₂) [Group H] {a b c : Discrete 𝒳 × SingleObj H} (g : b ⟶ c)
    (x : constIsotropyEquiv 𝒳 H a ⟶ constIsotropyEquiv 𝒳 H b) :
    (ZappaSzepAction.constIsotropy 𝒳 H).res g x = (𝟙 a.1, g.2) := rfl

/-- Comparison functor from `ZappaSzepCat (constIsotropy 𝒳 H)` to `𝒳 × SingleObj H`. -/
@[expose] def ZappaSzepAction.constIsotropyToProd (𝒳 : Type u₁) [Category.{v₁} 𝒳]
    (H : Type u₂) [Group H] :
    ZappaSzepCat (ZappaSzepAction.constIsotropy 𝒳 H) ⥤ 𝒳 × SingleObj H where
  obj u := (u.of.1.as, u.of.2)
  map f := (eqToHom f.g.1.eq ≫ f.x, f.g.2)
  map_id u := _root_.Prod.ext (Category.id_comp (𝟙 u.of.1.as)) rfl
  map_comp {u v w} f₂ f₁ := by
    rcases f₁ with ⟨m₁, x₁, g₁⟩; rcases f₂ with ⟨m₂, x₂, g₂⟩
    have hm₁ : v.of = m₁ := _root_.Prod.ext (Discrete.ext g₁.1.eq) (Subsingleton.elim v.of.2 m₁.2)
    have hm₂ : u.of = m₂ := _root_.Prod.ext (Discrete.ext g₂.1.eq) (Subsingleton.elim u.of.2 m₂.2)
    cases hm₁; cases hm₂
    refine _root_.Prod.ext ?_ rfl
    let x₂' : u.of.1.as ⟶ v.of.1.as := x₂
    let x₁' : v.of.1.as ⟶ w.of.1.as := x₁
    let e₁ : u.of.1.as ⟶ u.of.1.as := eqToHom (({ mid := u.of, x := x₂, g := g₂ } ≫
      { mid := v.of, x := x₁, g := g₁ } : u ⟶ w).g.1.eq)
    let e₂ : v.of.1.as ⟶ v.of.1.as := eqToHom g₁.1.eq
    let e₃ : u.of.1.as ⟶ u.of.1.as := eqToHom g₂.1.eq
    have he₁ : e₁ = 𝟙 u.of.1.as := eqToHom_refl u.of.1.as _
    have he₂ : e₂ = 𝟙 v.of.1.as := eqToHom_refl v.of.1.as _
    have he₃ : e₃ = 𝟙 u.of.1.as := eqToHom_refl u.of.1.as _
    change e₁ ≫ ((x₂' ≫ e₂) ≫ x₁') = (e₃ ≫ x₂') ≫ (e₂ ≫ x₁')
    rw [he₁, he₂, he₃]; simp only [Category.id_comp, Category.comp_id]

/-- Inverse comparison functor from `𝒳 × SingleObj H` to `ZappaSzepCat (constIsotropy 𝒳 H)`. -/
@[expose] def ZappaSzepAction.constIsotropyFromProd (𝒳 : Type u₁) [Category.{v₁} 𝒳]
    (H : Type u₂) [Group H] :
    𝒳 × SingleObj H ⥤ ZappaSzepCat (ZappaSzepAction.constIsotropy 𝒳 H) where
  obj p := ⟨(Discrete.mk p.1, p.2)⟩
  map k := ⟨(Discrete.mk _, _), k.1, (𝟙 _, k.2)⟩
  map_id _ := rfl
  map_comp k₂ k₁ := ZappaSzepCat.Hom.ext
    (by
      change Arrow.mk (k₂.1 ≫ k₁.1) = Arrow.mk ((k₂.1 ≫ 𝟙 _) ≫ k₁.1)
      rw [Category.comp_id])
    rfl

/-- Applying `constIsotropyFromProd` after `constIsotropyToProd` on morphisms recovers `f`. -/
theorem ZappaSzepAction.constIsotropyFromProd_map_toProd_map (𝒳 : Type u₁) [Category.{v₁} 𝒳]
    (H : Type u₂) [Group H] {u w : ZappaSzepCat (ZappaSzepAction.constIsotropy 𝒳 H)}
    (f : u ⟶ w) :
    (ZappaSzepAction.constIsotropyFromProd 𝒳 H).map
      ((ZappaSzepAction.constIsotropyToProd 𝒳 H).map f) = f := by
  rcases f with ⟨m, x, g⟩
  have hm : u.of = m := _root_.Prod.ext (Discrete.ext g.1.eq) (Subsingleton.elim u.of.2 m.2)
  cases hm
  rcases u with ⟨⟨⟨u⟩, u₂⟩⟩; rcases w with ⟨⟨⟨w⟩, w₂⟩⟩; rcases g with ⟨g₁, g₂⟩
  have hg₁ : g₁ = 𝟙 (Discrete.mk u) := Subsingleton.elim _ _
  subst hg₁
  exact ZappaSzepCat.Hom.ext (congrArg Arrow.mk (Category.id_comp x)) rfl

/-- Applying `constIsotropyToProd` after `constIsotropyFromProd` on morphisms recovers `k`. -/
theorem ZappaSzepAction.constIsotropyToProd_map_fromProd_map (𝒳 : Type u₁) [Category.{v₁} 𝒳]
    (H : Type u₂) [Group H] {p q : 𝒳 × SingleObj H} (k : p ⟶ q) :
    (ZappaSzepAction.constIsotropyToProd 𝒳 H).map
      ((ZappaSzepAction.constIsotropyFromProd 𝒳 H).map k) = k :=
  _root_.Prod.ext (Category.id_comp k.1) rfl

/-- Strict functor identity `constIsotropyToProd ⋙ constIsotropyFromProd = 𝟭 _`. -/
@[simp] theorem ZappaSzepAction.constIsotropyToProd_comp_fromProd (𝒳 : Type u₁) [Category.{v₁} 𝒳]
    (H : Type u₂) [Group H] :
    ZappaSzepAction.constIsotropyToProd 𝒳 H ⋙ ZappaSzepAction.constIsotropyFromProd 𝒳 H =
      𝟭 (ZappaSzepCat (ZappaSzepAction.constIsotropy 𝒳 H)) :=
  _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun u w f ↦ by
    change (ZappaSzepAction.constIsotropyFromProd 𝒳 H).map
      ((ZappaSzepAction.constIsotropyToProd 𝒳 H).map f) = 𝟙 u ≫ f ≫ 𝟙 w
    rw [ZappaSzepAction.constIsotropyFromProd_map_toProd_map,
      Category.id_comp, Category.comp_id])

/-- Strict functor identity `constIsotropyFromProd ⋙ constIsotropyToProd = 𝟭 _`. -/
@[simp] theorem ZappaSzepAction.constIsotropyFromProd_comp_toProd (𝒳 : Type u₁) [Category.{v₁} 𝒳]
    (H : Type u₂) [Group H] :
    ZappaSzepAction.constIsotropyFromProd 𝒳 H ⋙ ZappaSzepAction.constIsotropyToProd 𝒳 H =
      𝟭 (𝒳 × SingleObj H) :=
  _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun p q k ↦ by
    change (ZappaSzepAction.constIsotropyToProd 𝒳 H).map
      ((ZappaSzepAction.constIsotropyFromProd 𝒳 H).map k) = 𝟙 p ≫ k ≫ 𝟙 q
    rw [ZappaSzepAction.constIsotropyToProd_map_fromProd_map,
      Category.id_comp, Category.comp_id])

/-- The external Zappa–Szép product `𝒳 ⋈ (Discrete 𝒳 × SingleObj H)` is equivalent to the direct
product category `𝒳 × SingleObj H`. -/
@[expose] def ZappaSzepAction.constIsotropyEquivalence (𝒳 : Type u₁) [Category.{v₁} 𝒳]
    (H : Type u₂) [Group H] :
    ZappaSzepCat (ZappaSzepAction.constIsotropy 𝒳 H) ≌ 𝒳 × SingleObj H where
  functor := ZappaSzepAction.constIsotropyToProd 𝒳 H
  inverse := ZappaSzepAction.constIsotropyFromProd 𝒳 H
  unitIso := NatIso.ofComponents (fun u ↦ (Iso.refl u :
    (𝟭 (ZappaSzepCat (ZappaSzepAction.constIsotropy 𝒳 H))).obj u ≅
      (ZappaSzepAction.constIsotropyToProd 𝒳 H ⋙
        ZappaSzepAction.constIsotropyFromProd 𝒳 H).obj u)) (fun f ↦
      (Category.comp_id f).trans
        ((Category.id_comp _).trans
          (ZappaSzepAction.constIsotropyFromProd_map_toProd_map 𝒳 H f)).symm)
  counitIso := NatIso.ofComponents (fun p ↦ (Iso.refl p :
    (ZappaSzepAction.constIsotropyFromProd 𝒳 H ⋙
      ZappaSzepAction.constIsotropyToProd 𝒳 H).obj p ≅ (𝟭 (𝒳 × SingleObj H)).obj p))
    (fun k ↦ ((Category.comp_id _).trans
      (ZappaSzepAction.constIsotropyToProd_map_fromProd_map 𝒳 H k)).trans
        (Category.id_comp k).symm)
  functor_unitIso_comp u :=
    (Category.comp_id _).trans ((ZappaSzepAction.constIsotropyToProd 𝒳 H).map_id u)

/-- Strict categorical isomorphism `𝒳 ⋈ (Discrete 𝒳 × SingleObj H) ≅ 𝒳 × SingleObj H` in `Cat`
for small `𝒳` and `H` in the same universe. -/
@[expose] def ZappaSzepAction.constIsotropyCatIso (𝒳 H : Type u) [SmallCategory 𝒳] [Group H] :
    Cat.of (ZappaSzepCat (ZappaSzepAction.constIsotropy 𝒳 H)) ≅ Cat.of (𝒳 × SingleObj H) where
  hom := (ZappaSzepAction.constIsotropyToProd 𝒳 H).toCatHom
  inv := (ZappaSzepAction.constIsotropyFromProd 𝒳 H).toCatHom
  hom_inv_id := congrArg Functor.toCatHom (ZappaSzepAction.constIsotropyToProd_comp_fromProd 𝒳 H)
  inv_hom_id := congrArg Functor.toCatHom (ZappaSzepAction.constIsotropyFromProd_comp_toProd 𝒳 H)

end TrivialAndConstIsotropy

/-! ### 2. Binary odometer Zappa–Szép action -/

namespace HigherRankGraph

/-- Little-endian binary value $\mathrm{val}(b_0 \cdots b_{\ell-1}) = \sum_{j=0}^{\ell-1} b_j 2^j$
of a boolean word `w : List Bool`. -/
@[expose] def binaryWordVal : List Bool → ℕ
  | [] => 0
  | b :: w => b.toNat + 2 * binaryWordVal w

@[simp, grind =] theorem binaryWordVal_nil : binaryWordVal [] = 0 := rfl

@[simp, grind =] theorem binaryWordVal_cons (b : Bool) (w : List Bool) :
    binaryWordVal (b :: w) = b.toNat + 2 * binaryWordVal w := rfl

/-- Concatenation formula $\mathrm{val}(u v) = \mathrm{val}(u) + 2^{|u|} \mathrm{val}(v)$. -/
@[simp, grind =] theorem binaryWordVal_append (u v : List Bool) :
    binaryWordVal (u ++ v) = binaryWordVal u + 2 ^ u.length * binaryWordVal v := by
  induction u with
  | nil => simp
  | cons b u ih =>
    simp only [List.cons_append, binaryWordVal_cons, List.length_cons, ih, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ u.length),
      Nat.mul_assoc, Nat.mul_comm 2 (binaryWordVal v)]

/-- Upper bound $\mathrm{val}(w) < 2^{|w|}$. -/
theorem binaryWordVal_lt_two_pow (w : List Bool) : binaryWordVal w < 2 ^ w.length := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;>
      simp only [binaryWordVal_cons, List.length_cons, Nat.pow_succ,
        Bool.toNat_false, Bool.toNat_true] <;>
      omega

/-- `binaryWordVal` is injective on words of equal length. -/
theorem binaryWordVal_eq_iff_of_length_eq {u v : List Bool} (hLen : u.length = v.length) :
    binaryWordVal u = binaryWordVal v ↔ u = v := by
  refine ⟨?_, fun h ↦ h ▸ rfl⟩
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact fun _ ↦ rfl
    | cons _ _ => simp at hLen
  | cons a u ih =>
    cases v with
    | nil => simp at hLen
    | cons b v =>
      intro hVal
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
      simp only [binaryWordVal_cons] at hVal
      have hab : a = b := by
        cases a <;> cases b <;>
          simp only [Bool.toNat_false, Bool.toNat_true] at hVal ⊢ <;> omega
      subst hab
      rw [ih hLen (by omega)]

/-- Binary odometer action $n \star w$ of `n : ℤ` on a boolean list `w : List Bool`. -/
@[expose] def odometerWordAct : ℤ → List Bool → List Bool
  | _, [] => []
  | n, b :: w => ((n + b.toNat) % 2 == 1) :: odometerWordAct ((n + b.toNat) / 2) w

/-- Binary odometer carry quotient $\mathrm{carry}(n, w) \in \mathbb{Z}$ on `w : List Bool`. -/
@[expose] def odometerWordCarry : ℤ → List Bool → ℤ
  | n, [] => n
  | n, b :: w => odometerWordCarry ((n + b.toNat) / 2) w

@[simp, grind =] theorem odometerWordAct_nil (n : ℤ) : odometerWordAct n [] = [] := rfl

@[simp, grind =] theorem odometerWordAct_cons (n : ℤ) (b : Bool) (w : List Bool) :
    odometerWordAct n (b :: w) =
      ((n + b.toNat) % 2 == 1) :: odometerWordAct ((n + b.toNat) / 2) w := rfl

@[simp, grind =] theorem odometerWordCarry_nil (n : ℤ) : odometerWordCarry n [] = n := rfl

@[simp, grind =] theorem odometerWordCarry_cons (n : ℤ) (b : Bool) (w : List Bool) :
    odometerWordCarry n (b :: w) = odometerWordCarry ((n + b.toNat) / 2) w := rfl

/-- The binary odometer action preserves word length. -/
@[simp, grind =] theorem length_odometerWordAct (n : ℤ) (w : List Bool) :
    (odometerWordAct n w).length = w.length := by
  induction w generalizing n with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private lemma mod_two_beq_one_toNat (s : ℤ) : (((s % 2 == 1) : Bool).toNat : ℤ) = s % 2 := by
  have h0 : 0 ≤ s % 2 := Int.emod_nonneg s (by decide)
  have _h2 : s % 2 < 2 := Int.emod_lt_of_pos s (by decide)
  rcases (by omega : s % 2 = 0 ∨ s % 2 = 1) with h | h <;> simp [h]

/-- Euclidean division specification of the binary odometer:
$n + \mathrm{val}(w) = 2^{|w|} \mathrm{carry}(n, w) + \mathrm{val}(n \star w)$. -/
theorem odometerWord_euclidean_spec (n : ℤ) (w : List Bool) :
    n + (binaryWordVal w : ℤ) =
      (2 : ℤ) ^ w.length * odometerWordCarry n w + (binaryWordVal (odometerWordAct n w) : ℤ) := by
  induction w generalizing n with
  | nil => simp
  | cons b w ih =>
    simp only [binaryWordVal_cons, odometerWordAct_cons, odometerWordCarry_cons, List.length_cons,
      Int.natCast_add, Int.natCast_mul]
    have hBit := mod_two_beq_one_toNat (n + b.toNat)
    have hStep := ih ((n + b.toNat) / 2)
    have hPow : (2 : ℤ) ^ (w.length + 1) * odometerWordCarry ((n + b.toNat) / 2) w =
        2 * ((2 : ℤ) ^ w.length * odometerWordCarry ((n + b.toNat) / 2) w) := by
      rw [pow_succ, mul_comm _ 2, mul_assoc]
    omega

@[simp, grind =] theorem odometerWordAct_zero (w : List Bool) : odometerWordAct 0 w = w := by
  induction w with
  | nil => rfl
  | cons b _ ih => cases b <;> simp [ih]

@[simp, grind =] theorem odometerWordCarry_zero (w : List Bool) : odometerWordCarry 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons b _ ih => cases b <;> simp [ih]

/-- Additive action law $(m + n) \star w = m \star (n \star w)$ on `List Bool`. -/
theorem odometerWordAct_add (m n : ℤ) (w : List Bool) :
    odometerWordAct (m + n) w = odometerWordAct m (odometerWordAct n w) := by
  induction w generalizing m n with
  | nil => rfl
  | cons b w ih =>
    simp only [odometerWordAct_cons]
    have hBit := mod_two_beq_one_toNat (n + b.toNat)
    have hMod : (m + n + b.toNat) % 2 = (m + ((n + b.toNat) % 2 == 1).toNat) % 2 := by omega
    have hQuot : (m + n + b.toNat) / 2 =
        (m + ((n + b.toNat) % 2 == 1).toNat) / 2 + (n + b.toNat) / 2 := by omega
    rw [hMod, hQuot, ih]

/-- Additive carry cocycle law $\mathrm{carry}(m + n, w) = \mathrm{carry}(m, n \star w) +
\mathrm{carry}(n, w)$ on `List Bool`. -/
theorem odometerWordCarry_add (m n : ℤ) (w : List Bool) :
    odometerWordCarry (m + n) w =
      odometerWordCarry m (odometerWordAct n w) + odometerWordCarry n w := by
  induction w generalizing m n with
  | nil => rfl
  | cons b w ih =>
    simp only [odometerWordCarry_cons, odometerWordAct_cons]
    have hBit := mod_two_beq_one_toNat (n + b.toNat)
    have hQuot : (m + n + b.toNat) / 2 =
        (m + ((n + b.toNat) % 2 == 1).toNat) / 2 + (n + b.toNat) / 2 := by omega
    rw [hQuot, ih]

/-- Concatenation action law $n \star (u v) = (n \star u)(\mathrm{carry}(n, u) \star v)$ on
`List Bool`. -/
theorem odometerWordAct_append (n : ℤ) (u v : List Bool) :
    odometerWordAct n (u ++ v) =
      odometerWordAct n u ++ odometerWordAct (odometerWordCarry n u) v := by
  induction u generalizing n with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Concatenation carry law $\mathrm{carry}(n, u v) = \mathrm{carry}(\mathrm{carry}(n, u), v)$ on
`List Bool`. -/
theorem odometerWordCarry_append (n : ℤ) (u v : List Bool) :
    odometerWordCarry n (u ++ v) = odometerWordCarry (odometerWordCarry n u) v := by
  induction u generalizing n with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Binary odometer action on `FreeMonoid Bool`. -/
@[expose] def odometerFreeAct (n : ℤ) (w : FreeMonoid Bool) : FreeMonoid Bool :=
  FreeMonoid.ofList (odometerWordAct n w.toList)

/-- Definitional formula for `PaperLib.CategoryTheory.HigherRankGraph.odometerFreeAct`. -/
theorem odometerFreeAct_def (n : ℤ) (w : FreeMonoid Bool) :
    odometerFreeAct n w = FreeMonoid.ofList (odometerWordAct n w.toList) := rfl

/-- Binary odometer carry quotient on `FreeMonoid Bool`. -/
@[expose] def odometerFreeCarry (n : ℤ) (w : FreeMonoid Bool) : ℤ := odometerWordCarry n w.toList

/-- Definitional formula for `PaperLib.CategoryTheory.HigherRankGraph.odometerFreeCarry`. -/
theorem odometerFreeCarry_def (n : ℤ) (w : FreeMonoid Bool) :
    odometerFreeCarry n w = odometerWordCarry n w.toList := rfl

@[simp, grind =] theorem toList_odometerFreeAct (n : ℤ) (w : FreeMonoid Bool) :
    (odometerFreeAct n w).toList = odometerWordAct n w.toList := rfl

@[grind =] theorem toList_length_odometerFreeAct (n : ℤ) (w : FreeMonoid Bool) :
    (odometerFreeAct n w).toList.length = w.toList.length := length_odometerWordAct n w.toList

/-- Euclidean division specification of `odometerFreeAct` and `odometerFreeCarry`. -/
theorem odometerFree_euclidean_spec (n : ℤ) (w : FreeMonoid Bool) :
    n + (binaryWordVal w.toList : ℤ) =
      (2 : ℤ) ^ w.toList.length * odometerFreeCarry n w +
        (binaryWordVal (odometerFreeAct n w).toList : ℤ) :=
  odometerWord_euclidean_spec n w.toList

@[simp, grind =] theorem odometerFreeAct_zero (w : FreeMonoid Bool) : odometerFreeAct 0 w = w :=
  FreeMonoid.ext (odometerWordAct_zero w.toList)

@[simp, grind =] theorem odometerFreeAct_one (n : ℤ) : odometerFreeAct n 1 = 1 := rfl

@[simp, grind =] theorem odometerFreeCarry_zero (w : FreeMonoid Bool) : odometerFreeCarry 0 w = 0 :=
  odometerWordCarry_zero w.toList

@[simp, grind =] theorem odometerFreeCarry_one (n : ℤ) : odometerFreeCarry n 1 = n := rfl

/-- Additive action law $(m + n) \star w = m \star (n \star w)$ on `FreeMonoid Bool`. -/
theorem odometerFreeAct_add (m n : ℤ) (w : FreeMonoid Bool) :
    odometerFreeAct (m + n) w = odometerFreeAct m (odometerFreeAct n w) :=
  FreeMonoid.ext (odometerWordAct_add m n w.toList)

/-- Additive carry cocycle law on `FreeMonoid Bool`. -/
theorem odometerFreeCarry_add (m n : ℤ) (w : FreeMonoid Bool) :
    odometerFreeCarry (m + n) w =
      odometerFreeCarry m (odometerFreeAct n w) + odometerFreeCarry n w :=
  odometerWordCarry_add m n w.toList

/-- Multiplicative action cocycle law on `FreeMonoid Bool`. -/
theorem odometerFreeAct_mul (n : ℤ) (u v : FreeMonoid Bool) :
    odometerFreeAct n (u * v) =
      odometerFreeAct n u * odometerFreeAct (odometerFreeCarry n u) v :=
  FreeMonoid.ext (odometerWordAct_append n u.toList v.toList)

/-- Multiplicative carry action law on `FreeMonoid Bool`. -/
theorem odometerFreeCarry_mul (n : ℤ) (u v : FreeMonoid Bool) :
    odometerFreeCarry n (u * v) = odometerFreeCarry (odometerFreeCarry n u) v :=
  odometerWordCarry_append n u.toList v.toList

end HigherRankGraph

section BinaryOdometer

open HigherRankGraph

/-- **Binary Odometer Zappa–Szép Action**: the self-similar action of
`SingleObj (Multiplicative ℤ)` ($B\mathbb{Z}$) on the word-pair $2$-graph category
`SingleObj (FreeMonoid Bool × FreeMonoid Bool)` ($B(\{0, 1\}^* \times \{0, 1\}^*)$) acting via
binary odometer addition on the first coordinate and propagating carry as restriction. -/
@[expose] def odometerZappaSzepAction :
    ZappaSzepAction (SingleObj (FreeMonoid Bool × FreeMonoid Bool))
      (SingleObj (Multiplicative ℤ)) (Equiv.refl Unit) where
  target {a _ _} _ _ := a
  act g w := (odometerFreeAct (Multiplicative.toAdd g) w.1, w.2)
  res g w := Multiplicative.ofAdd (odometerFreeCarry (Multiplicative.toAdd g) w.1)
  id_act w := congrArg Arrow.mk (_root_.Prod.ext (odometerFreeAct_zero w.1) rfl)
  comp_act g h w := congrArg Arrow.mk (_root_.Prod.ext
    (odometerFreeAct_add (Multiplicative.toAdd g) (Multiplicative.toAdd h) w.1) rfl)
  act_id _ := rfl
  id_res w := congrArg Arrow.mk (congrArg Multiplicative.ofAdd (odometerFreeCarry_zero w.1))
  res_id _ := rfl
  res_comp g x y := congrArg Arrow.mk (congrArg Multiplicative.ofAdd
    (odometerFreeCarry_mul (Multiplicative.toAdd g) x.1 y.1))
  comp_res g h w := by
    refine congrArg Arrow.mk ?_
    change Multiplicative.ofAdd
        (odometerFreeCarry (Multiplicative.toAdd g + Multiplicative.toAdd h) w.1) =
      Multiplicative.ofAdd
        (odometerFreeCarry (Multiplicative.toAdd g)
          (odometerFreeAct (Multiplicative.toAdd h) w.1)) *
        Multiplicative.ofAdd (odometerFreeCarry (Multiplicative.toAdd h) w.1)
    rw [← ofAdd_add, odometerFreeCarry_add]
  act_comp g x y :=
    congrArg Arrow.mk (_root_.Prod.ext (odometerFreeAct_mul (Multiplicative.toAdd g) x.1 y.1) rfl)

@[simp, grind =] theorem odometerZappaSzepAction_target {a b c : SingleObj (Multiplicative ℤ)}
    (g : b ⟶ c)
    (w : @Quiver.Hom (SingleObj (FreeMonoid Bool × FreeMonoid Bool)) inferInstance a b) :
    odometerZappaSzepAction.target g w = a := rfl

@[simp, grind =] theorem odometerZappaSzepAction_act {a b c : SingleObj (Multiplicative ℤ)}
    (g : b ⟶ c)
    (w : @Quiver.Hom (SingleObj (FreeMonoid Bool × FreeMonoid Bool)) inferInstance a b) :
    odometerZappaSzepAction.act g w =
      (odometerFreeAct (Multiplicative.toAdd g) w.1, w.2) := rfl

@[simp, grind =] theorem odometerZappaSzepAction_res {a b c : SingleObj (Multiplicative ℤ)}
    (g : b ⟶ c)
    (w : @Quiver.Hom (SingleObj (FreeMonoid Bool × FreeMonoid Bool)) inferInstance a b) :
    odometerZappaSzepAction.res g w =
      Multiplicative.ofAdd (odometerFreeCarry (Multiplicative.toAdd g) w.1) := rfl

/-- The binary odometer Zappa–Szép action preserves the $\mathbb{N}^2$ word-length degree
$(|w_1|, |w_2|)$. -/
@[grind =] theorem odometerZappaSzepAction_degree_eq {a b c : SingleObj (Multiplicative ℤ)}
    (g : b ⟶ c)
    (w : @Quiver.Hom (SingleObj (FreeMonoid Bool × FreeMonoid Bool)) inferInstance a b) :
    ((odometerZappaSzepAction.act g w).1.toList.length,
      (odometerZappaSzepAction.act g w).2.toList.length) =
      (w.1.toList.length, w.2.toList.length) := by
  simp

/-- The binary odometer action `odometerZappaSzepAction` is degree-preserving with respect to
`wordPairDegreeFunctor Bool Bool`. -/
theorem isSizePreserving_odometerZappaSzepAction :
    odometerZappaSzepAction.IsSizePreserving (wordPairDegreeFunctor Bool Bool) := by
  intro _ _ _ g w; ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [wordPairDegreeFunctor_degree_zero, odometerZappaSzepAction_act,
      toList_length_odometerFreeAct]
  · rw [Fin.eq_zero j]
    change Functor.degree (wordPairDegreeFunctor Bool Bool)
        (odometerZappaSzepAction.act g w) 1 =
      Functor.degree (wordPairDegreeFunctor Bool Bool) w 1
    simp only [wordPairDegreeFunctor_degree_one, odometerZappaSzepAction_act]

/-- Nontriviality of `odometerZappaSzepAction.act`: $1 \cdot ([0], \varepsilon) =
([1], \varepsilon)$. -/
theorem odometerZappaSzepAction_act_one_false :
    odometerZappaSzepAction.act
      (a := SingleObj.star (Multiplicative ℤ))
      (b := SingleObj.star (Multiplicative ℤ))
      (c := SingleObj.star (Multiplicative ℤ))
      (Multiplicative.ofAdd 1) (FreeMonoid.of false, 1) =
      (FreeMonoid.of true, 1) :=
  _root_.Prod.ext (FreeMonoid.ext (by decide)) rfl

/-- Nontriviality of `odometerZappaSzepAction.act`:
$1 \cdot ([0], \varepsilon) \neq ([0], \varepsilon)$. -/
theorem odometerZappaSzepAction_act_one_false_ne :
    odometerZappaSzepAction.act
      (a := SingleObj.star (Multiplicative ℤ))
      (b := SingleObj.star (Multiplicative ℤ))
      (c := SingleObj.star (Multiplicative ℤ))
      (Multiplicative.ofAdd 1) (FreeMonoid.of false, 1) ≠
      (FreeMonoid.of false, 1) := by
  rw [odometerZappaSzepAction_act_one_false]
  intro h
  have hTrueEqFalse : FreeMonoid.of true = FreeMonoid.of false :=
    congrArg (fun p : FreeMonoid Bool × FreeMonoid Bool ↦ p.1) h
  exact Bool.false_ne_true (FreeMonoid.of_injective hTrueEqFalse.symm)

/-- Nontriviality of `odometerZappaSzepAction.act` on $(0, 0)$:
$1 \cdot ([0], [0]) = ([1], [0]) \neq ([0], [0])$. -/
theorem odometerZappaSzepAction_act_one_false_pair_ne :
    odometerZappaSzepAction.act
      (a := SingleObj.star (Multiplicative ℤ))
      (b := SingleObj.star (Multiplicative ℤ))
      (c := SingleObj.star (Multiplicative ℤ))
      (Multiplicative.ofAdd 1) (FreeMonoid.of false, FreeMonoid.of false) ≠
      (FreeMonoid.of false, FreeMonoid.of false) := by
  intro h
  have hFst : odometerFreeAct 1 (FreeMonoid.of false) = FreeMonoid.of false :=
    congrArg (fun p : FreeMonoid Bool × FreeMonoid Bool ↦ p.1) h
  have hTrue : odometerFreeAct 1 (FreeMonoid.of false) = FreeMonoid.of true :=
    FreeMonoid.ext (by decide)
  exact Bool.false_ne_true (FreeMonoid.of_injective (hFst.symm.trans hTrue))

/-- Carry evaluation $1|_{([0], w_2)} = 0$ ($\neq 1$). -/
theorem odometerZappaSzepAction_res_one_false (w₂ : FreeMonoid Bool) :
    odometerZappaSzepAction.res
      (a := SingleObj.star (Multiplicative ℤ))
      (b := SingleObj.star (Multiplicative ℤ))
      (c := SingleObj.star (Multiplicative ℤ))
      (Multiplicative.ofAdd 1) (FreeMonoid.of false, w₂) =
      Multiplicative.ofAdd 0 := rfl

/-- Carry evaluation $1|_{([1], w_2)} = 1$ ($\neq 0$). -/
theorem odometerZappaSzepAction_res_one_true (w₂ : FreeMonoid Bool) :
    odometerZappaSzepAction.res
      (a := SingleObj.star (Multiplicative ℤ))
      (b := SingleObj.star (Multiplicative ℤ))
      (c := SingleObj.star (Multiplicative ℤ))
      (Multiplicative.ofAdd 1) (FreeMonoid.of true, w₂) =
      Multiplicative.ofAdd 1 := rfl

/-- Carry evaluation $2|_{([1], w_2)} = 1 \notin \{0, 2\}$. -/
theorem odometerZappaSzepAction_res_two_true (w₂ : FreeMonoid Bool) :
    odometerZappaSzepAction.res
      (a := SingleObj.star (Multiplicative ℤ))
      (b := SingleObj.star (Multiplicative ℤ))
      (c := SingleObj.star (Multiplicative ℤ))
      (Multiplicative.ofAdd 2) (FreeMonoid.of true, w₂) =
      Multiplicative.ofAdd 1 := rfl

/-- `ZappaSzepCat odometerZappaSzepAction` is a left-cancellative category. -/
@[expose] instance instIsLeftCancellativeCategoryOdometer :
    IsLeftCancellativeCategory (ZappaSzepCat odometerZappaSzepAction) :=
  ZappaSzepCat.instIsLeftCancellativeCategory odometerZappaSzepAction

end BinaryOdometer

end PaperLib.CategoryTheory
