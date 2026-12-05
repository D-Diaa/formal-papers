module

public import PaperLib.CategoryTheory.Groupoid.HigherRankGraph.Basic
public import PaperLib.CategoryTheory.Groupoid.HigherRankGraph.Ideal
public import Mathlib.CategoryTheory.Core

/-!
# Zappa–Szép Actions of Groupoids on Categories and Product Isomorphisms

This module develops the Brin–Lawson theory of Zappa–Szép (self-similar) actions of groupoids on
categories, their external Zappa–Szép product categories, degree-preserving actions, and internal
unique-factorization reconstruction:

1. **Zappa–Szép actions (`ZappaSzepAction`)**: left actions `g · x` and right restrictions `g|_x`
   between a groupoid `G` and a category `𝒳` with object identification `φ : G ≃ 𝒳`, satisfying
   compatibility conditions (C1)–(C3) and self-similarity cocycle axioms (SS1)–(SS8), together
   with object-equality `@[simp]` lemmas, `eqToHom`-typed morphism rewrite rules, left
   cancellation of `g · -`, the inverse restriction formula `g⁻¹|_x = (g|_{g⁻¹ · x})⁻¹`, and
   degree/size preservation (`ZappaSzepAction.IsSizePreserving`,
   `ZappaSzepAction.inducedSizeFunctor`).
2. **External Zappa–Szép product category (`ZappaSzepCat`)**: the category `𝒳 ⋈ G` with wide,
   faithful, bijective-on-objects embeddings `ZappaSzepCat.inl` and `ZappaSzepCat.inr`, unique
   `𝒳G`-factorization, cross-commutation, and left-cancellation permanence
   (`IsLeftCancellativeCategory (ZappaSzepCat S) ↔ IsLeftCancellativeCategory 𝒳`).
3. **Internal Zappa–Szép reconstruction (`zappaSzepActionOfUniqueFactorization`)**: given a
   multiplicative morphism property `P : MorphismProperty C` satisfying
   `HasUniqueWideCoreFactorization P`, every isomorphism in `WideSubcategory P` is an identity,
   unique factorization induces a Zappa–Szép action of `Core C` on `WideSubcategory P` along
   `coreToWideEquiv P`, and the canonical functors `toZappaSzep` and `fromZappaSzep` are strict
   mutual inverses yielding both `zappaSzepEquivalence` and `zappaSzepCatIso`.

Concrete trivial, constant-isotropy, and binary odometer Zappa–Szép actions are developed in
`PaperLib.CategoryTheory.Groupoid.HigherRankGraph.Odometer`.

## Composition convention

Matching `PaperLib.CategoryTheory.Groupoid.HigherRankGraph.Ideal` and `CategoryTheory.SingleObj`,
functional composition $a \circ b$ of $a : Y \longrightarrow Z$ and $b : X \longrightarrow Y$
corresponds to Mathlib's diagrammatical composition `b ≫ a : X ⟶ Z` (`b ≫ a = a * b` in
`SingleObj`). Accordingly:
- `(g ∘ h) · x = g · (h · x)` is `act (h ≫ g) x = act g (act h x)` (up to `Arrow.mk`);
- `(g ∘ h)|_x = g|_{h · x} ∘ h|_x` is `res (h ≫ g) x = res h x ≫ res g (act h x)`;
- `g · (x ∘ y) = (g · x) ∘ (g|_x · y)` is `act g (y ≫ x) = act (res g x) y ≫ act g x`;
- external product composition `(x, g) ∘ (y, h) = (x ∘ (g · y), g|_y ∘ h)` is
  `f₂ ≫ f₁ = ⟨S.target f₁.g f₂.x, S.act f₁.g f₂.x ≫ f₁.x, f₂.g ≫ S.res f₁.g f₂.x⟩`.

## Main declarations

- `PaperLib.CategoryTheory.ZappaSzepAction`, `PaperLib.CategoryTheory.ZappaSzepAction.ext_iff`,
  `PaperLib.CategoryTheory.ZappaSzepAction.act_arrow_mk_eq_iff`,
  `PaperLib.CategoryTheory.ZappaSzepAction.res_inv`,
  `PaperLib.CategoryTheory.ZappaSzepAction.IsSizePreserving`,
  `PaperLib.CategoryTheory.ZappaSzepAction.inducedSizeFunctor`: Zappa–Szép actions of groupoids on
  categories, left-cancellation of `act`, inverse restriction identity, and degree preservation.
- `PaperLib.CategoryTheory.ZappaSzepCat`, `PaperLib.CategoryTheory.ZappaSzepCat.Hom`,
  `PaperLib.CategoryTheory.ZappaSzepCat.inlMap`, `PaperLib.CategoryTheory.ZappaSzepCat.inl`,
  `PaperLib.CategoryTheory.ZappaSzepCat.inr`,
  `PaperLib.CategoryTheory.ZappaSzepCat.hom_eq_inr_comp_inlMap`,
  `PaperLib.CategoryTheory.ZappaSzepCat.inlMap_comp_inr`,
  `PaperLib.CategoryTheory.ZappaSzepCat.isLeftCancellativeCategory_iff`: external Zappa–Szép product
  category, canonical embeddings, unique factorization, and left-cancellation permanence.
- `PaperLib.CategoryTheory.coreToWideEquiv`, `PaperLib.CategoryTheory.WideCoreFactorization`,
  `PaperLib.CategoryTheory.HasUniqueWideCoreFactorization`,
  `PaperLib.CategoryTheory.HasUniqueWideCoreFactorization.wideSubcategory_arrow_mk_eq_id_of_isIso`,
  `PaperLib.CategoryTheory.zappaSzepActionOfUniqueFactorization`,
  `PaperLib.CategoryTheory.fromZappaSzep`, `PaperLib.CategoryTheory.toZappaSzep`,
  `PaperLib.CategoryTheory.zappaSzepEquivalence`, `PaperLib.CategoryTheory.zappaSzepCatIso`:
  internal Zappa–Szép reconstruction and strict categorical isomorphism.

## References

- M. G. Brin, *On the Zappa-Szép product*, Comm. Algebra 33 (2005), 393–424,
  DOI `10.1081/agb-200047404`.
- N. Brownlowe, J. Ramagge, D. Robertson, and M. F. Whittaker, *Zappa–Szép products of semigroups
  and their C*-algebras*, J. Funct. Anal. 266 (2014), 3937–3967,
  DOI `10.1016/j.jfa.2013.12.025`.
- N. Brownlowe, D. Pask, J. Ramagge, D. Robertson, and M. F. Whittaker, *Zappa–Szép product
  groupoids and C*-blends*, Semigroup Forum 94 (2017), 500–519,
  DOI `10.1007/s00233-016-9775-z`.
- A. Kumjian and D. Pask, *Higher rank graph C*-algebras*, New York J. Math. 6 (2000), 1–20,
  DOI `10.48550/arxiv.math/0007029`.
-/

public section

universe w v v₁ v₂ u u₁ u₂

open _root_.CategoryTheory

namespace PaperLib.CategoryTheory

/-! ### 1. Zappa–Szép (self-similar) actions of groupoids on categories -/

section ArrowHelpers

private lemma arrow_mk_eq_inv_of_comp_eq_id {G : Type u} [Groupoid.{v} G]
    {x y z : G} {u : x ⟶ y} {v : y ⟶ z} (h : Arrow.mk (u ≫ v) = Arrow.mk (𝟙 x)) :
    Arrow.mk u = Arrow.mk (Groupoid.inv v) := by
  have hz : x = z := (congrArg Arrow.right h).symm
  cases hz
  have huv : u ≫ v = 𝟙 x := (Arrow.mk_inj x x).mp h
  congr 1
  calc u = (u ≫ v) ≫ Groupoid.inv v := by simp
    _ = Groupoid.inv v := by rw [huv, Category.id_comp]

private lemma faithful_mapArrow_obj_injective {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [F.Faithful] (hObj : Function.Injective F.obj) :
    Function.Injective F.mapArrow.obj := by
  rintro ⟨X₁, Y₁, f₁⟩ ⟨X₂, Y₂, f₂⟩ h
  have hX : X₁ = X₂ := hObj (congrArg Arrow.left h)
  have hY : Y₁ = Y₂ := hObj (congrArg Arrow.right h)
  cases hX; cases hY
  exact congrArg Arrow.mk (F.map_injective ((Arrow.mk_inj (F.obj X₁) (F.obj Y₁)).mp h))

end ArrowHelpers
/-- A Brin–Lawson *Zappa–Szép action* (or *self-similar action*) of a groupoid `G` on a category
`𝒳` along an object identification `φ : G ≃ 𝒳`. Given composable `g : b ⟶ c` in `G` and
`x : φ a ⟶ φ b` in `𝒳`, the action produces an intermediate vertex `target g x : G`, a left action
morphism `act g x : φ (target g x) ⟶ φ c` in `𝒳`, and a right restriction morphism
`res g x : a ⟶ target g x` in `G` satisfying (SS1)–(SS8). -/
structure ZappaSzepAction (𝒳 : Type u₁) [Category.{v₁} 𝒳]
    (G : Type u₂) [Groupoid.{v₂} G] (φ : G ≃ 𝒳) where
  /-- Intermediate vertex `d(g · x) = r(g|_x)` in `G` (satisfying (C2)). -/
  target : ∀ {a b c : G}, (b ⟶ c) → (φ a ⟶ φ b) → G
  /-- Left action `g · x : φ (target g x) ⟶ φ c` in `𝒳` (satisfying (C1) and (C2)). -/
  act : ∀ {a b c : G} (g : b ⟶ c) (x : φ a ⟶ φ b), φ (target g x) ⟶ φ c
  /-- Right restriction `g|_x : a ⟶ target g x` in `G` (satisfying (C2) and (C3)). -/
  res : ∀ {a b c : G} (g : b ⟶ c) (x : φ a ⟶ φ b), a ⟶ target g x
  /-- (SS1) `r(x) · x = x`. -/
  id_act : ∀ {a b : G} (x : φ a ⟶ φ b), Arrow.mk (act (𝟙 b) x) = Arrow.mk x
  /-- (SS2) `(gh) · x = g · (h · x)`. -/
  comp_act : ∀ {a b c d : G} (g : c ⟶ d) (h : b ⟶ c) (x : φ a ⟶ φ b),
    Arrow.mk (act (h ≫ g) x) = Arrow.mk (act g (act h x))
  /-- (SS3) `g · d(g) = r(g)`. -/
  act_id : ∀ {b c : G} (g : b ⟶ c), Arrow.mk (act g (𝟙 (φ b))) = Arrow.mk (𝟙 (φ c))
  /-- (SS4) `r(x)|_x = d(x)`. -/
  id_res : ∀ {a b : G} (x : φ a ⟶ φ b), Arrow.mk (res (𝟙 b) x) = Arrow.mk (𝟙 a)
  /-- (SS5) `g|_{d(g)} = g`. -/
  res_id : ∀ {b c : G} (g : b ⟶ c), Arrow.mk (res g (𝟙 (φ b))) = Arrow.mk g
  /-- (SS6) `g|_{xy} = (g|_x)|_y`. -/
  res_comp : ∀ {z a b c : G} (g : b ⟶ c) (x : φ a ⟶ φ b) (y : φ z ⟶ φ a),
    Arrow.mk (res g (y ≫ x)) = Arrow.mk (res (res g x) y)
  /-- (SS7) `(gh)|_x = g|_{h · x} h|_x`. -/
  comp_res : ∀ {a b c d : G} (g : c ⟶ d) (h : b ⟶ c) (x : φ a ⟶ φ b),
    Arrow.mk (res (h ≫ g) x) = Arrow.mk (res h x ≫ res g (act h x))
  /-- (SS8) `g · (xy) = (g · x)(g|_x · y)`. -/
  act_comp : ∀ {z a b c : G} (g : b ⟶ c) (x : φ a ⟶ φ b) (y : φ z ⟶ φ a),
    Arrow.mk (act g (y ≫ x)) = Arrow.mk (act (res g x) y ≫ act g x)

namespace ZappaSzepAction

variable {𝒳 : Type u₁} [Category.{v₁} 𝒳] {G : Type u₂} [Groupoid.{v₂} G] {φ : G ≃ 𝒳}

/-- Two Zappa–Szép actions coincide whenever their left actions and right restrictions agree in
`Arrow 𝒳` and `Arrow G`. -/
@[ext] theorem ext {S₁ S₂ : ZappaSzepAction 𝒳 G φ}
    (hAct : ∀ {a b c : G} (g : b ⟶ c) (x : φ a ⟶ φ b),
      Arrow.mk (S₁.act g x) = Arrow.mk (S₂.act g x))
    (hRes : ∀ {a b c : G} (g : b ⟶ c) (x : φ a ⟶ φ b),
      Arrow.mk (S₁.res g x) = Arrow.mk (S₂.res g x)) :
    S₁ = S₂ := by
  rcases S₁ with ⟨t₁, act₁, res₁, _, _, _, _, _, _, _, _⟩
  rcases S₂ with ⟨t₂, act₂, res₂, _, _, _, _, _, _, _, _⟩
  have ht : @t₁ = @t₂ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
    funext fun g ↦ funext fun x ↦ congrArg Arrow.right (hRes g x)
  subst ht
  have hA : @act₁ = @act₂ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
    funext fun g ↦ funext fun x ↦ (Arrow.mk_inj _ _).mp (hAct g x)
  have hR : @res₁ = @res₂ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
    funext fun g ↦ funext fun x ↦ (Arrow.mk_inj _ _).mp (hRes g x)
  subst hA; subst hR; rfl

variable (S : ZappaSzepAction 𝒳 G φ)

/-- Congruence of `S.act` with respect to equality in `Arrow G` and `Arrow 𝒳`. -/
theorem act_congr {a₁ b₁ c₁ a₂ b₂ c₂ : G} {g₁ : b₁ ⟶ c₁} {g₂ : b₂ ⟶ c₂}
    {x₁ : φ a₁ ⟶ φ b₁} {x₂ : φ a₂ ⟶ φ b₂}
    (hg : Arrow.mk g₁ = Arrow.mk g₂) (hx : Arrow.mk x₁ = Arrow.mk x₂) :
    Arrow.mk (S.act g₁ x₁) = Arrow.mk (S.act g₂ x₂) := by
  have ha : a₁ = a₂ := φ.injective (congrArg Arrow.left hx)
  obtain ⟨hb, hc, hg'⟩ := (Arrow.mk_eq_mk_iff g₁ g₂).mp hg
  cases ha; cases hb; cases hc
  obtain rfl : g₁ = g₂ := by simpa using hg'
  obtain rfl : x₁ = x₂ := (Arrow.mk_inj _ _).mp hx
  rfl

/-- Congruence of `S.res` with respect to equality in `Arrow G` and `Arrow 𝒳`. -/
theorem res_congr {a₁ b₁ c₁ a₂ b₂ c₂ : G} {g₁ : b₁ ⟶ c₁} {g₂ : b₂ ⟶ c₂}
    {x₁ : φ a₁ ⟶ φ b₁} {x₂ : φ a₂ ⟶ φ b₂}
    (hg : Arrow.mk g₁ = Arrow.mk g₂) (hx : Arrow.mk x₁ = Arrow.mk x₂) :
    Arrow.mk (S.res g₁ x₁) = Arrow.mk (S.res g₂ x₂) := by
  have ha : a₁ = a₂ := φ.injective (congrArg Arrow.left hx)
  obtain ⟨hb, hc, hg'⟩ := (Arrow.mk_eq_mk_iff g₁ g₂).mp hg
  cases ha; cases hb; cases hc
  obtain rfl : g₁ = g₂ := by simpa using hg'
  obtain rfl : x₁ = x₂ := (Arrow.mk_inj _ _).mp hx
  rfl

@[simp, grind =] theorem target_id_left {a b : G} (x : φ a ⟶ φ b) : S.target (𝟙 b) x = a :=
  congrArg Arrow.right (S.id_res x)

@[simp, grind =] theorem target_id_right {b c : G} (g : b ⟶ c) : S.target g (𝟙 (φ b)) = c :=
  congrArg Arrow.right (S.res_id g)

@[simp, grind =] theorem target_comp_left {a b c d : G} (g : c ⟶ d) (h : b ⟶ c) (x : φ a ⟶ φ b) :
    S.target (h ≫ g) x = S.target g (S.act h x) :=
  congrArg Arrow.right (S.comp_res g h x)

@[simp, grind =] theorem target_comp_right {z a b c : G} (g : b ⟶ c) (x : φ a ⟶ φ b)
    (y : φ z ⟶ φ a) : S.target g (y ≫ x) = S.target (S.res g x) y :=
  congrArg Arrow.right (S.res_comp g x y)

/-- Explicit `eqToHom` form of axiom (SS1). -/
theorem act_id_left {a b : G} (x : φ a ⟶ φ b) :
    S.act (𝟙 b) x = eqToHom (congrArg φ (S.target_id_left x)) ≫ x := by
  obtain ⟨_, _, hHom⟩ := (Arrow.mk_eq_mk_iff (S.act (𝟙 b) x) x).mp (S.id_act x)
  simpa using hHom

/-- Explicit `eqToHom` form of axiom (SS3). -/
theorem act_id_right {b c : G} (g : b ⟶ c) :
    S.act g (𝟙 (φ b)) = eqToHom (congrArg φ (S.target_id_right g)) := by
  obtain ⟨_, _, hHom⟩ := (Arrow.mk_eq_mk_iff (S.act g (𝟙 (φ b))) (𝟙 (φ c))).mp (S.act_id g)
  simpa using hHom

/-- Explicit `eqToHom` form of axiom (SS2). -/
theorem act_comp_left {a b c d : G} (g : c ⟶ d) (h : b ⟶ c) (x : φ a ⟶ φ b) :
    S.act (h ≫ g) x =
      eqToHom (congrArg φ (S.target_comp_left g h x)) ≫ S.act g (S.act h x) := by
  obtain ⟨_, _, hHom⟩ :=
    (Arrow.mk_eq_mk_iff (S.act (h ≫ g) x) (S.act g (S.act h x))).mp (S.comp_act g h x)
  simpa using hHom

/-- Explicit `eqToHom` form of axiom (SS8). -/
theorem act_comp_right {z a b c : G} (g : b ⟶ c) (x : φ a ⟶ φ b) (y : φ z ⟶ φ a) :
    S.act g (y ≫ x) =
      eqToHom (congrArg φ (S.target_comp_right g x y)) ≫ S.act (S.res g x) y ≫ S.act g x := by
  obtain ⟨_, _, hHom⟩ :=
    (Arrow.mk_eq_mk_iff (S.act g (y ≫ x)) (S.act (S.res g x) y ≫ S.act g x)).mp
      (S.act_comp g x y)
  simpa [Category.assoc] using hHom

/-- Explicit `eqToHom` form of axiom (SS4). -/
theorem res_id_left {a b : G} (x : φ a ⟶ φ b) :
    S.res (𝟙 b) x = eqToHom (S.target_id_left x).symm := by
  obtain ⟨_, _, hHom⟩ := (Arrow.mk_eq_mk_iff (S.res (𝟙 b) x) (𝟙 a)).mp (S.id_res x)
  simpa using hHom

/-- Explicit `eqToHom` form of axiom (SS5). -/
theorem res_id_right {b c : G} (g : b ⟶ c) :
    S.res g (𝟙 (φ b)) = g ≫ eqToHom (S.target_id_right g).symm := by
  obtain ⟨_, _, hHom⟩ := (Arrow.mk_eq_mk_iff (S.res g (𝟙 (φ b))) g).mp (S.res_id g)
  simpa using hHom

/-- Explicit `eqToHom` form of axiom (SS7). -/
theorem res_comp_left {a b c d : G} (g : c ⟶ d) (h : b ⟶ c) (x : φ a ⟶ φ b) :
    S.res (h ≫ g) x =
      S.res h x ≫ S.res g (S.act h x) ≫ eqToHom (S.target_comp_left g h x).symm := by
  obtain ⟨_, _, hHom⟩ :=
    (Arrow.mk_eq_mk_iff (S.res (h ≫ g) x) (S.res h x ≫ S.res g (S.act h x))).mp
      (S.comp_res g h x)
  simpa [Category.assoc] using hHom

/-- Explicit `eqToHom` form of axiom (SS6). -/
theorem res_comp_right {z a b c : G} (g : b ⟶ c) (x : φ a ⟶ φ b) (y : φ z ⟶ φ a) :
    S.res g (y ≫ x) =
      S.res (S.res g x) y ≫ eqToHom (S.target_comp_right g x y).symm := by
  obtain ⟨_, _, hHom⟩ :=
    (Arrow.mk_eq_mk_iff (S.res g (y ≫ x)) (S.res (S.res g x) y)).mp (S.res_comp g x y)
  simpa using hHom

/-- Acting by `g` followed by `Groupoid.inv g` recovers `x` in `Arrow 𝒳`. -/
@[simp, grind =] theorem act_inv_act {a b c : G} (g : b ⟶ c) (x : φ a ⟶ φ b) :
    Arrow.mk (S.act (Groupoid.inv g) (S.act g x)) = Arrow.mk x := by
  rw [← S.comp_act (Groupoid.inv g) g x, Groupoid.comp_inv, S.id_act]

/-- Acting by `Groupoid.inv g` followed by `g` recovers `x` in `Arrow 𝒳`. -/
@[simp, grind =] theorem act_act_inv {a b c : G} (g : b ⟶ c) (x : φ a ⟶ φ c) :
    Arrow.mk (S.act g (S.act (Groupoid.inv g) x)) = Arrow.mk x := by
  rw [← S.comp_act g (Groupoid.inv g) x, Groupoid.inv_comp, S.id_act]

/-- Intermediate target after acting by `Groupoid.inv g` and then `g` equals the initial vertex. -/
@[simp, grind =] theorem target_act_inv_left {a b c : G} (g : b ⟶ c) (x : φ a ⟶ φ c) :
    S.target g (S.act (Groupoid.inv g) x) = a := by
  rw [← S.target_comp_left g (Groupoid.inv g) x, Groupoid.inv_comp, S.target_id_left]

/-- Intermediate target after acting by `g` and then `Groupoid.inv g` equals the initial vertex. -/
@[grind =] theorem target_inv_act_left {a b c : G} (g : b ⟶ c) (x : φ a ⟶ φ b) :
    S.target (Groupoid.inv g) (S.act g x) = a := by
  rw [← S.target_comp_left (Groupoid.inv g) g x, Groupoid.comp_inv, S.target_id_left]

@[simp] theorem target_catInv_act_left {a b c : G} (g : b ⟶ c) (x : φ a ⟶ φ b) :
    S.target (inv g) (S.act g x) = a := by
  simpa only [← Groupoid.inv_eq_inv] using S.target_inv_act_left g x

/-- Left cancellation of `S.act g` in `Arrow 𝒳`. -/
theorem act_left_cancel {a₁ a₂ b c : G} (g : b ⟶ c) {x₁ : φ a₁ ⟶ φ b} {x₂ : φ a₂ ⟶ φ b}
    (h : Arrow.mk (S.act g x₁) = Arrow.mk (S.act g x₂)) :
    Arrow.mk x₁ = Arrow.mk x₂ := by
  simpa using S.act_congr (g₁ := Groupoid.inv g) (g₂ := Groupoid.inv g) rfl h

@[simp, grind =] theorem act_arrow_mk_eq_iff {a₁ a₂ b c : G} (g : b ⟶ c)
    {x₁ : φ a₁ ⟶ φ b} {x₂ : φ a₂ ⟶ φ b} :
    Arrow.mk (S.act g x₁) = Arrow.mk (S.act g x₂) ↔ Arrow.mk x₁ = Arrow.mk x₂ :=
  ⟨S.act_left_cancel g, S.act_congr rfl⟩

@[grind =] theorem act_arrow_mk_eq_iff_same {a b c : G} (g : b ⟶ c) {x₁ x₂ : φ a ⟶ φ b} :
    Arrow.mk (S.act g x₁) = Arrow.mk (S.act g x₂) ↔ x₁ = x₂ := by
  rw [S.act_arrow_mk_eq_iff g, Arrow.mk_inj]

/-- **Inverse Restriction Identity**: for `g : b ⟶ c` in `G` and `x : φ a ⟶ φ c` in `𝒳`, the
restriction of `g⁻¹` along `x` equals `(g|_{g⁻¹ · x})⁻¹` in `Arrow G`. -/
theorem res_inv {a b c : G} (g : b ⟶ c) (x : φ a ⟶ φ c) :
    Arrow.mk (S.res (Groupoid.inv g) x) =
      Arrow.mk (Groupoid.inv (S.res g (S.act (Groupoid.inv g) x))) := by
  apply arrow_mk_eq_inv_of_comp_eq_id
  rw [← S.comp_res g (Groupoid.inv g) x, Groupoid.inv_comp, S.id_res]

/-- Typed `eqToHom` form of the inverse restriction identity `res_inv`. -/
theorem res_inv_eq {a b c : G} (g : b ⟶ c) (x : φ a ⟶ φ c) :
    S.res (Groupoid.inv g) x =
      eqToHom (S.target_act_inv_left g x).symm ≫
        Groupoid.inv (S.res g (S.act (Groupoid.inv g) x)) := by
  obtain ⟨_, _, hHom⟩ :=
    (Arrow.mk_eq_mk_iff (S.res (Groupoid.inv g) x)
      (Groupoid.inv (S.res g (S.act (Groupoid.inv g) x)))).mp (S.res_inv g x)
  simpa using hHom

end ZappaSzepAction

/-! ### 2. External Zappa–Szép product category `ZappaSzepCat S` -/

/-- Object wrapper for the external Zappa–Szép product category $\mathcal{X} \bowtie \mathcal{G}$
associated to `S : ZappaSzepAction 𝒳 G φ`. -/
@[ext]
structure ZappaSzepCat {𝒳 : Type u₁} [Category.{v₁} 𝒳] {G : Type u₂} [Groupoid.{v₂} G]
    {φ : G ≃ 𝒳} (_S : ZappaSzepAction 𝒳 G φ) : Type u₂ where
  /-- The underlying vertex in `G`. -/
  of : G

namespace ZappaSzepCat

section CategoryAndEmbeddings

variable {𝒳 : Type u₁} [Category.{v₁} 𝒳] {G : Type u₂} [Groupoid.{v₂} G] {φ : G ≃ 𝒳}
  (S : ZappaSzepAction 𝒳 G φ)
/-- Canonical bijection between objects of `G` and objects of `ZappaSzepCat S`. -/
@[expose] def ofEquiv : G ≃ ZappaSzepCat S :=
  ⟨fun a ↦ ⟨a⟩, fun u ↦ u.of, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional formula for `PaperLib.CategoryTheory.ZappaSzepCat.ofEquiv`. -/
theorem ofEquiv_def : ofEquiv S = ⟨fun a ↦ ⟨a⟩, fun u ↦ u.of, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem ofEquiv_apply (a : G) : ofEquiv S a = ⟨a⟩ := rfl

@[simp, grind =] theorem ofEquiv_symm_apply (u : ZappaSzepCat S) : (ofEquiv S).symm u = u.of := rfl

/-- Morphisms in `ZappaSzepCat S` from `u` to `w`: triples `(mid, x, g)` with `g : u.of ⟶ mid` in
`G` and `x : φ mid ⟶ φ w.of` in `𝒳`, representing the formal product $x \circ g$. -/
structure Hom (u w : ZappaSzepCat S) where
  /-- Intermediate vertex `d(x) = r(g)` in `G`. -/
  mid : G
  /-- Left factor `x : φ mid ⟶ φ w.of` in `𝒳`. -/
  x : φ mid ⟶ φ w.of
  /-- Right factor `g : u.of ⟶ mid` in `G`. -/
  g : u.of ⟶ mid

/-- Extensionality for `ZappaSzepCat.Hom S u w` in terms of `Arrow 𝒳` and `Arrow G`. -/
theorem Hom.ext_hom {u w : ZappaSzepCat S} {f₁ f₂ : Hom S u w}
    (hx : Arrow.mk f₁.x = Arrow.mk f₂.x) (hg : Arrow.mk f₁.g = Arrow.mk f₂.g) : f₁ = f₂ := by
  rcases f₁ with ⟨m₁, x₁, g₁⟩; rcases f₂ with ⟨m₂, x₂, g₂⟩
  have hm : m₁ = m₂ := congrArg Arrow.right hg
  subst hm
  obtain rfl : x₁ = x₂ := (Arrow.mk_inj _ _).mp hx
  obtain rfl : g₁ = g₂ := (Arrow.mk_inj _ _).mp hg
  rfl

/-- Category structure on the external Zappa–Szép product `ZappaSzepCat S`, with composition
`(y, h) ≫ (x, g) = (g · y ≫ x, h ≫ g|_y)`. -/
instance instCategory : Category.{max u₂ v₁ v₂} (ZappaSzepCat S) where
  Hom u w := Hom S u w
  id u := ⟨u.of, 𝟙 (φ u.of), 𝟙 u.of⟩
  comp f₂ f₁ := ⟨S.target f₁.g f₂.x, S.act f₁.g f₂.x ≫ f₁.x, f₂.g ≫ S.res f₁.g f₂.x⟩
  id_comp f := Hom.ext_hom S (by rw [S.act_id_right]; simp) (by rw [S.res_id_right]; simp)
  comp_id f := Hom.ext_hom S (by rw [S.act_id_left]; simp) (by rw [S.res_id_left]; simp)
  assoc f₃ f₂ f₁ := Hom.ext_hom S
    (by rw [S.act_comp_right, S.act_comp_left]; simp [Category.assoc])
    (by rw [S.res_comp_right, S.res_comp_left]; simp [← Category.assoc])

variable {S}

/-- Extensionality for morphisms in `ZappaSzepCat S`. -/
@[ext] theorem Hom.ext {u w : ZappaSzepCat S} {f₁ f₂ : u ⟶ w}
    (hx : Arrow.mk f₁.x = Arrow.mk f₂.x) (hg : Arrow.mk f₁.g = Arrow.mk f₂.g) : f₁ = f₂ :=
  Hom.ext_hom S hx hg

@[simp, grind =] theorem id_mid (u : ZappaSzepCat S) : (𝟙 u : u ⟶ u).mid = u.of := rfl

@[simp, grind =] theorem id_x (u : ZappaSzepCat S) : (𝟙 u : u ⟶ u).x = 𝟙 (φ u.of) := rfl

@[simp, grind =] theorem id_g (u : ZappaSzepCat S) : (𝟙 u : u ⟶ u).g = 𝟙 u.of := rfl

@[simp, grind =] theorem comp_mid {u v w : ZappaSzepCat S} (f₂ : u ⟶ v) (f₁ : v ⟶ w) :
    (f₂ ≫ f₁).mid = S.target f₁.g f₂.x := rfl

@[simp, grind =] theorem comp_x {u v w : ZappaSzepCat S} (f₂ : u ⟶ v) (f₁ : v ⟶ w) :
    (f₂ ≫ f₁).x = S.act f₁.g f₂.x ≫ f₁.x := rfl

@[simp, grind =] theorem comp_g {u v w : ZappaSzepCat S} (f₂ : u ⟶ v) (f₁ : v ⟶ w) :
    (f₂ ≫ f₁).g = f₂.g ≫ S.res f₁.g f₂.x := rfl

variable (S)

/-- Direct `𝒳`-morphism inclusion into `ZappaSzepCat S` over vertices `a, b : G`, sending
`x : φ a ⟶ φ b` to `⟨a, x, 𝟙 a⟩`. -/
@[expose] def inlMap {a b : G} (x : φ a ⟶ φ b) : (⟨a⟩ : ZappaSzepCat S) ⟶ ⟨b⟩ := ⟨a, x, 𝟙 a⟩

/-- Definitional formula for `PaperLib.CategoryTheory.ZappaSzepCat.inlMap`. -/
theorem inlMap_def {a b : G} (x : φ a ⟶ φ b) :
    inlMap S x = (⟨a, x, 𝟙 a⟩ : (⟨a⟩ : ZappaSzepCat S) ⟶ ⟨b⟩) := rfl

@[simp, grind =] theorem inlMap_mid {a b : G} (x : φ a ⟶ φ b) : (inlMap S x).mid = a := rfl

@[simp, grind =] theorem inlMap_x {a b : G} (x : φ a ⟶ φ b) : (inlMap S x).x = x := rfl

@[simp, grind =] theorem inlMap_g {a b : G} (x : φ a ⟶ φ b) : (inlMap S x).g = 𝟙 a := rfl

@[simp, grind =] theorem inlMap_id (a : G) :
    inlMap S (𝟙 (φ a)) = 𝟙 (⟨a⟩ : ZappaSzepCat S) := rfl

@[simp, grind =] theorem inlMap_comp {a b c : G} (x : φ a ⟶ φ b) (y : φ b ⟶ φ c) :
    inlMap S x ≫ inlMap S y = inlMap S (x ≫ y) := by
  refine Hom.ext ?_ ?_
  · dsimp only [inlMap, comp_mid, comp_x]
    rw [S.act_id_left]; simp
  · dsimp only [inlMap, comp_mid, comp_g]
    rw [Category.id_comp]; exact S.id_res x

@[simp, grind =] theorem inlMap_inj {a b : G} {x₁ x₂ : φ a ⟶ φ b} :
    inlMap S x₁ = inlMap S x₂ ↔ x₁ = x₂ := by
  simp [Hom.ext_iff, Arrow.mk_inj]

private lemma eqToHom_comp_inlMap_comp_eqToHom {a a' b' b : G}
    (ha : a = a') (hb : b' = b) (y : φ a' ⟶ φ b') :
    eqToHom (congrArg ZappaSzepCat.mk ha) ≫ inlMap S y ≫
        eqToHom (congrArg ZappaSzepCat.mk hb) =
      inlMap S (eqToHom (congrArg φ ha) ≫ y ≫ eqToHom (congrArg φ hb)) := by
  cases ha; cases hb; simp

/-- Wide, faithful, bijective-on-objects functor embedding $\iota_{\mathcal{X}} : \mathcal{X}
\longrightarrow \mathcal{X} \bowtie \mathcal{G}$. -/
@[expose] def inl : 𝒳 ⥤ ZappaSzepCat S where
  obj X := ⟨φ.symm X⟩
  map {X Y} x :=
    inlMap S (eqToHom (φ.apply_symm_apply X) ≫ x ≫ eqToHom (φ.apply_symm_apply Y).symm)
  map_id _ := by simp
  map_comp x y := by rw [inlMap_comp]; simp [Category.assoc]

/-- Definitional formula for `(inl S).obj`. -/
theorem inl_def : (inl S).obj = (fun X ↦ ⟨φ.symm X⟩) := rfl

@[simp, grind =] theorem inl_obj (X : 𝒳) : (inl S).obj X = ⟨φ.symm X⟩ := rfl

/-- Formula for `(inl S).map` in terms of `inlMap`. -/
theorem inl_map {X Y : 𝒳} (x : X ⟶ Y) :
    (inl S).map x =
      inlMap S (eqToHom (φ.apply_symm_apply X) ≫ x ≫ eqToHom (φ.apply_symm_apply Y).symm) := rfl

/-- Relationship between `inlMap S x` and `(inl S).map x` via canonical `eqToHom`s. -/
theorem inlMap_eq_inl_map {a b : G} (x : φ a ⟶ φ b) :
    inlMap S x =
      eqToHom (congrArg ZappaSzepCat.mk (φ.symm_apply_apply a)).symm ≫
        (inl S).map x ≫ eqToHom (congrArg ZappaSzepCat.mk (φ.symm_apply_apply b)) := by
  have h := eqToHom_comp_inlMap_comp_eqToHom S (φ.symm_apply_apply a).symm
    (φ.symm_apply_apply b)
    (eqToHom (φ.apply_symm_apply (φ a)) ≫ x ≫ eqToHom (φ.apply_symm_apply (φ b)).symm)
  simpa [inl_map] using h.symm

/-- `(inl S).map x` and `inlMap S x` represent the same arrow in `Arrow (ZappaSzepCat S)`. -/
@[simp, grind =] theorem arrow_mk_inl_map {a b : G} (x : φ a ⟶ φ b) :
    Arrow.mk ((inl S).map x) = Arrow.mk (inlMap S x) := by
  rw [inlMap_eq_inl_map S x, Arrow.arrow_mk_eqToHom_comp]
  exact (Arrow.arrow_mk_comp_eqToHom ((inl S).map x) _).symm

/-- The left embedding `ZappaSzepCat.inl S` is faithful. -/
@[expose] instance instFaithfulInl : (inl S).Faithful where
  map_injective {X Y} x₁ x₂ h := by
    have h' := (inlMap_inj S).mp h
    have hCancel := eqToHom (φ.apply_symm_apply X).symm ≫= (h' =≫ eqToHom (φ.apply_symm_apply Y))
    simpa [Category.assoc] using hCancel

/-- The left embedding `ZappaSzepCat.inl S` is bijective on objects (wide). -/
theorem inl_obj_bijective : Function.Bijective (inl S).obj :=
  (ofEquiv S).bijective.comp φ.symm.bijective

/-- The induced map `(inl S).mapArrow.obj : Arrow 𝒳 → Arrow (ZappaSzepCat S)` is injective. -/
theorem inl_mapArrow_obj_injective : Function.Injective (inl S).mapArrow.obj :=
  faithful_mapArrow_obj_injective (inl S) (inl_obj_bijective S).injective

/-- Wide, faithful, bijective-on-objects functor embedding $\iota_{\mathcal{G}} : \mathcal{G}
\longrightarrow \mathcal{X} \bowtie \mathcal{G}$. -/
@[expose] def inr : G ⥤ ZappaSzepCat S where
  obj a := ⟨a⟩
  map {_ b} g := ⟨b, 𝟙 (φ b), g⟩
  map_id _ := rfl
  map_comp _ h := Hom.ext (by dsimp; rw [Category.comp_id]; exact (S.act_id h).symm)
    (by dsimp; rw [S.res_id_right, ← Category.assoc, Arrow.arrow_mk_comp_eqToHom])

/-- Definitional formula for `(inr S).obj`. -/
theorem inr_def : (inr S).obj = (fun a ↦ ⟨a⟩) := rfl

@[simp, grind =] theorem inr_obj (a : G) : (inr S).obj a = ⟨a⟩ := rfl

@[simp, grind =] theorem inr_map_mid {a b : G} (g : a ⟶ b) : ((inr S).map g).mid = b := rfl

@[simp, grind =] theorem inr_map_x {a b : G} (g : a ⟶ b) : ((inr S).map g).x = 𝟙 (φ b) := rfl

@[simp, grind =] theorem inr_map_g {a b : G} (g : a ⟶ b) : ((inr S).map g).g = g := rfl

/-- The right embedding `ZappaSzepCat.inr S` is faithful. -/
@[expose] instance instFaithfulInr : (inr S).Faithful where
  map_injective h := by injection h

/-- The right embedding `ZappaSzepCat.inr S` is bijective on objects (wide). -/
theorem inr_obj_bijective : Function.Bijective (inr S).obj := (ofEquiv S).bijective

/-- The induced map `(inr S).mapArrow.obj : Arrow G → Arrow (ZappaSzepCat S)` is injective. -/
theorem inr_mapArrow_obj_injective : Function.Injective (inr S).mapArrow.obj :=
  faithful_mapArrow_obj_injective (inr S) (inr_obj_bijective S).injective

/-- Composing `(inr S).map g` followed by `inlMap S x` constructs `⟨m, x, g⟩`. -/
@[simp, grind =] theorem inr_comp_inlMap {a m c : G} (g : a ⟶ m) (x : φ m ⟶ φ c) :
    (inr S).map g ≫ inlMap S x = (⟨m, x, g⟩ : (⟨a⟩ : ZappaSzepCat S) ⟶ ⟨c⟩) := by
  refine Hom.ext ?_ ?_
  · dsimp [inr, inlMap]; rw [S.act_id_left]; simp
  · dsimp [inr, inlMap]; rw [S.res_id_left, Arrow.arrow_mk_comp_eqToHom]

/-- Every morphism `f : u ⟶ w` in `ZappaSzepCat S` factors as `(inr S).map f.g ≫ inlMap S f.x`. -/
theorem hom_eq_inr_comp_inlMap {u w : ZappaSzepCat S} (f : u ⟶ w) :
    f = (inr S).map f.g ≫ inlMap S f.x := by
  rcases u with ⟨a⟩; rcases w with ⟨c⟩
  exact (inr_comp_inlMap S f.g f.x).symm

/-- Factorization of `f : u ⟶ w` in `ZappaSzepCat S` in terms of `(inr S).map` and `(inl S).map`. -/
theorem hom_eq_inr_comp_inl {u w : ZappaSzepCat S} (f : u ⟶ w) :
    f =
      (inr S).map f.g ≫
        eqToHom (congrArg ZappaSzepCat.mk (φ.symm_apply_apply f.mid)).symm ≫
          (inl S).map f.x ≫ eqToHom (congrArg ZappaSzepCat.mk (φ.symm_apply_apply w.of)) := by
  conv_lhs => rw [hom_eq_inr_comp_inlMap S f]
  rw [inlMap_eq_inl_map S f.x]; rfl

/-- When `φ = Equiv.refl V`, every morphism `f : u ⟶ w` in `ZappaSzepCat S` factors strictly as
`(inr S).map f.g ≫ (inl S).map f.x`. -/
theorem hom_eq_inr_comp_inl_refl {V : Type u₁} [Category.{v₁} V] [Groupoid.{v₂} V]
    (S₀ : ZappaSzepAction V V (Equiv.refl V)) {u w : ZappaSzepCat S₀} (f : u ⟶ w) :
    f = (inr S₀).map f.g ≫ (inl S₀).map f.x := by
  have hx : (inl S₀).map f.x = inlMap S₀ f.x := by
    rw [inl_map]
    exact congrArg (inlMap S₀) ((Category.id_comp _).trans (Category.comp_id f.x))
  exact (hom_eq_inr_comp_inlMap S₀ f).trans (congrArg ((inr S₀).map f.g ≫ ·) hx.symm)

/-- Uniqueness of the external $\mathcal{X}\mathcal{G}$-factorization in `ZappaSzepCat S`. -/
@[simp, grind =] theorem inr_comp_inlMap_eq_iff {a m₁ m₂ c : G}
    {g₁ : a ⟶ m₁} {x₁ : φ m₁ ⟶ φ c} {g₂ : a ⟶ m₂} {x₂ : φ m₂ ⟶ φ c} :
    (inr S).map g₁ ≫ inlMap S x₁ = (inr S).map g₂ ≫ inlMap S x₂ ↔
      Arrow.mk x₁ = Arrow.mk x₂ ∧ Arrow.mk g₁ = Arrow.mk g₂ := by
  rw [inr_comp_inlMap S g₁ x₁, inr_comp_inlMap S g₂ x₂]
  exact ⟨fun h ↦ Hom.ext_iff.mp h, fun ⟨hx, hg⟩ ↦ Hom.ext hx hg⟩

/-- Cross-commutation law in `ZappaSzepCat S`:
`inlMap S x ≫ (inr S).map g = (inr S).map (S.res g x) ≫ inlMap S (S.act g x)`. -/
theorem inlMap_comp_inr {a b c : G} (g : b ⟶ c) (x : φ a ⟶ φ b) :
    inlMap S x ≫ (inr S).map g = (inr S).map (S.res g x) ≫ inlMap S (S.act g x) := by
  rw [inr_comp_inlMap S (S.res g x) (S.act g x)]
  dsimp only [inr_obj, inlMap, inr]
  ext <;> simp

end CategoryAndEmbeddings

section LeftCancellation

variable {𝒳 : Type u₁} [Category.{v₁} 𝒳] {G : Type u₂} [Groupoid.{v₂} G] {φ : G ≃ 𝒳}
  (S : ZappaSzepAction 𝒳 G φ)
/-- If `𝒳` is left cancellative, then its external Zappa–Szép product `ZappaSzepCat S` with any
groupoid `G` is left cancellative. -/
@[expose] instance instIsLeftCancellativeCategory [IsLeftCancellativeCategory 𝒳] :
    IsLeftCancellativeCategory (ZappaSzepCat S) where
  left_cancel _ _ _ f₁ f₂ f₃ h := by
    obtain ⟨hxComp, hgComp⟩ := Hom.ext_iff.mp h
    obtain ⟨hDom, _, hxEq⟩ :=
      (Arrow.mk_eq_mk_iff (S.act f₁.g f₂.x ≫ f₁.x) (S.act f₁.g f₃.x ≫ f₁.x)).mp hxComp
    simp only [Category.comp_id, eqToHom_refl] at hxEq
    have hActEq : S.act f₁.g f₂.x = eqToHom hDom ≫ S.act f₁.g f₃.x :=
      IsLeftCancellativeCategory.left_cancel f₁.x (S.act f₁.g f₂.x)
        (eqToHom hDom ≫ S.act f₁.g f₃.x) (by simpa [Category.assoc] using hxEq)
    have hActArrow : Arrow.mk (S.act f₁.g f₂.x) = Arrow.mk (S.act f₁.g f₃.x) := by
      rw [hActEq, Arrow.arrow_mk_eqToHom_comp]
    have hx : Arrow.mk f₂.x = Arrow.mk f₃.x := (S.act_arrow_mk_eq_iff f₁.g).mp hActArrow
    rcases f₂ with ⟨m₂, x₂, g₂⟩; rcases f₃ with ⟨m₃, x₃, g₃⟩
    have hm : m₂ = m₃ := φ.injective (congrArg Arrow.left hx)
    subst hm
    obtain rfl : x₂ = x₃ := (Arrow.mk_inj _ _).mp hx
    have hgEq : g₂ ≫ S.res f₁.g x₂ = g₃ ≫ S.res f₁.g x₂ := (Arrow.mk_inj _ _).mp hgComp
    obtain rfl : g₂ = g₃ := IsLeftCancellativeCategory.left_cancel (S.res f₁.g x₂) g₂ g₃ hgEq
    rfl

/-- **Left-Cancellation Permanence for Zappa–Szép Products**: `ZappaSzepCat S` is left
cancellative if and only if `𝒳` is left cancellative. -/
@[grind =] theorem isLeftCancellativeCategory_iff :
    IsLeftCancellativeCategory (ZappaSzepCat S) ↔ IsLeftCancellativeCategory 𝒳 :=
  ⟨fun _ ↦ IsLeftCancellativeCategory.of_faithful (inl S), fun _ ↦ inferInstance⟩

end LeftCancellation

end ZappaSzepCat

/-! ### 3. Internal Zappa–Szép reconstruction and strict category isomorphism -/

section InternalZappaSzep

variable {C : Type u} [Category.{v} C]

/-- Canonical object equivalence between `Core C` and `WideSubcategory P`, whose forward and
inverse round-trips are both definitional `rfl`. -/
@[expose] def coreToWideEquiv (P : MorphismProperty C) [P.IsMultiplicative] :
    Core C ≃ WideSubcategory P :=
  ⟨fun c ↦ ⟨c.of⟩, fun x ↦ ⟨x.obj⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional formula for `PaperLib.CategoryTheory.coreToWideEquiv`. -/
theorem coreToWideEquiv_def (P : MorphismProperty C) [P.IsMultiplicative] :
    coreToWideEquiv P = ⟨fun c ↦ ⟨c.of⟩, fun x ↦ ⟨x.obj⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem coreToWideEquiv_apply (P : MorphismProperty C) [P.IsMultiplicative]
    (c : Core C) : coreToWideEquiv P c = ⟨c.of⟩ := rfl

@[simp, grind =] theorem coreToWideEquiv_symm_apply (P : MorphismProperty C) [P.IsMultiplicative]
    (x : WideSubcategory P) : (coreToWideEquiv P).symm x = ⟨x.obj⟩ := rfl

/-- A composable factorization `f = coreHom ≫ wideHom` ($f = u \circ g \in \mathcal{X}\mathcal{G}$
in functional order) of `f : A ⟶ B` in `C` with `P wideHom` and `IsIso coreHom`. -/
structure WideCoreFactorization (P : MorphismProperty C) {A B : C} (f : A ⟶ B) where
  /-- Intermediate object `M` of the factorization. -/
  mid : C
  /-- Morphism `u : mid ⟶ B` lying in the wide subcategory `P`. -/
  wideHom : mid ⟶ B
  /-- Isomorphism `g : A ⟶ mid` lying in `Core C`. -/
  coreHom : A ⟶ mid
  /-- Proof that `wideHom` belongs to `P`. -/
  wideHom_mem : P wideHom
  /-- Proof that `coreHom` is an isomorphism in `C`. -/
  isIso_coreHom : IsIso coreHom
  /-- Factorization identity `coreHom ≫ wideHom = f`. -/
  fac : coreHom ≫ wideHom = f

namespace WideCoreFactorization

/-- Extensionality for `WideCoreFactorization P f`. -/
@[ext] theorem ext {P : MorphismProperty C} {A B : C} {f : A ⟶ B}
    {F₁ F₂ : WideCoreFactorization P f}
    (hWide : Arrow.mk F₁.wideHom = Arrow.mk F₂.wideHom)
    (hCore : Arrow.mk F₁.coreHom = Arrow.mk F₂.coreHom) : F₁ = F₂ := by
  rcases F₁ with ⟨m₁, u₁, g₁, _, _, _⟩; rcases F₂ with ⟨m₂, u₂, g₂, _, _, _⟩
  have hm : m₁ = m₂ := congrArg Arrow.right hCore
  subst hm
  obtain rfl : u₁ = u₂ := (Arrow.mk_inj _ _).mp hWide
  obtain rfl : g₁ = g₂ := (Arrow.mk_inj _ _).mp hCore
  rfl

/-- Bundled `WideSubcategory P` morphism extracted from `F : WideCoreFactorization P f`. -/
@[expose] def toWide {P : MorphismProperty C} [P.IsMultiplicative] {A B : C} {f : A ⟶ B}
    (F : WideCoreFactorization P f) : (⟨F.mid⟩ : WideSubcategory P) ⟶ ⟨B⟩ :=
  ⟨F.wideHom, F.wideHom_mem⟩

/-- Bundled `Core C` morphism extracted from `F : WideCoreFactorization P f`. -/
@[expose] noncomputable def toCore {P : MorphismProperty C} {A B : C} {f : A ⟶ B}
    (F : WideCoreFactorization P f) : (⟨A⟩ : Core C) ⟶ ⟨F.mid⟩ :=
  have := F.isIso_coreHom
  ⟨asIso F.coreHom⟩

@[simp, grind =] theorem toWide_hom {P : MorphismProperty C} [P.IsMultiplicative] {A B : C}
    {f : A ⟶ B} (F : WideCoreFactorization P f) : F.toWide.hom = F.wideHom := rfl

@[simp, grind =] theorem toCore_iso_hom {P : MorphismProperty C} {A B : C} {f : A ⟶ B}
    (F : WideCoreFactorization P f) : F.toCore.iso.hom = F.coreHom := rfl

end WideCoreFactorization
/-- Predicate asserting that every morphism `f : A ⟶ B` in `C` admits a unique factorization
`f = g ≫ u` ($f = u \circ g$ in functional order) with `P u` and `IsIso g`. -/
@[expose] def HasUniqueWideCoreFactorization (P : MorphismProperty C) : Prop :=
  ∀ ⦃A B : C⦄ (f : A ⟶ B), Nonempty (Unique (WideCoreFactorization P f))

/-- Definitional formula for `PaperLib.CategoryTheory.HasUniqueWideCoreFactorization`. -/
theorem hasUniqueWideCoreFactorization_def (P : MorphismProperty C) :
    HasUniqueWideCoreFactorization P =
      ∀ ⦃A B : C⦄ (f : A ⟶ B), Nonempty (Unique (WideCoreFactorization P f)) := rfl

/-- Explicit existence-and-uniqueness characterization of `HasUniqueWideCoreFactorization P`. -/
@[grind =] theorem hasUniqueWideCoreFactorization_iff (P : MorphismProperty C) :
    HasUniqueWideCoreFactorization P ↔
      (∀ ⦃A B : C⦄ (f : A ⟶ B), ∃ (M : C) (u : M ⟶ B) (g : A ⟶ M),
        P u ∧ IsIso g ∧ g ≫ u = f) ∧
      (∀ ⦃A B M₁ M₂ : C⦄ {u₁ : M₁ ⟶ B} {g₁ : A ⟶ M₁} {u₂ : M₂ ⟶ B} {g₂ : A ⟶ M₂},
        P u₁ → IsIso g₁ → P u₂ → IsIso g₂ → g₁ ≫ u₁ = g₂ ≫ u₂ →
          Arrow.mk u₁ = Arrow.mk u₂ ∧ Arrow.mk g₁ = Arrow.mk g₂) := by
  refine ⟨fun hU ↦ ⟨fun A B f ↦ ?_, fun A B M₁ M₂ u₁ g₁ u₂ g₂ hu₁ hg₁ hu₂ hg₂ hEq ↦ ?_⟩, ?_⟩
  · obtain ⟨uF⟩ := hU f
    exact ⟨uF.default.mid, uF.default.wideHom, uF.default.coreHom,
      uF.default.wideHom_mem, uF.default.isIso_coreHom, uF.default.fac⟩
  · obtain ⟨uF⟩ := hU (g₁ ≫ u₁)
    let F₁ : WideCoreFactorization P (g₁ ≫ u₁) := ⟨M₁, u₁, g₁, hu₁, hg₁, rfl⟩
    let F₂ : WideCoreFactorization P (g₁ ≫ u₁) := ⟨M₂, u₂, g₂, hu₂, hg₂, hEq.symm⟩
    exact WideCoreFactorization.ext_iff.mp ((uF.uniq F₁).trans (uF.uniq F₂).symm)
  · rintro ⟨hEx, hUniq⟩ A B f
    obtain ⟨M, u, g, hu, hg, hfac⟩ := hEx f
    refine ⟨{ default := ⟨M, u, g, hu, hg, hfac⟩, uniq := fun F ↦ ?_ }⟩
    obtain ⟨hW, hC⟩ := hUniq F.wideHom_mem F.isIso_coreHom hu hg (F.fac.trans hfac.symm)
    exact WideCoreFactorization.ext hW hC

namespace HasUniqueWideCoreFactorization

variable {P : MorphismProperty C}

/-- Canonical `WideCoreFactorization P f` selected from `HasUniqueWideCoreFactorization P`. -/
@[expose] noncomputable def factorization (hU : HasUniqueWideCoreFactorization P) {A B : C}
    (f : A ⟶ B) : WideCoreFactorization P f := (Classical.choice (hU f)).default

/-- Any `WideCoreFactorization P f` equals `hU.factorization f`. -/
theorem factorization_unique (hU : HasUniqueWideCoreFactorization P) {A B : C} {f : A ⟶ B}
    (F : WideCoreFactorization P f) : F = hU.factorization f :=
  (Classical.choice (hU f)).uniq F

/-- `WideCoreFactorization P f` is a subsingleton under `HasUniqueWideCoreFactorization P`. -/
theorem subsingleton (hU : HasUniqueWideCoreFactorization P) {A B : C} (f : A ⟶ B) :
    Subsingleton (WideCoreFactorization P f) :=
  ⟨fun F₁ F₂ ↦ (hU.factorization_unique F₁).trans (hU.factorization_unique F₂).symm⟩

variable [P.IsMultiplicative] in
/-- Under `HasUniqueWideCoreFactorization P`, any morphism `u : A ⟶ B` in `C` satisfying both
`P u` and `IsIso u` coincides with `𝟙 A` in `Arrow C`. -/
theorem arrow_mk_eq_id_of_mem_of_isIso (hU : HasUniqueWideCoreFactorization P) {A B : C}
    (u : A ⟶ B) (hu : P u) [IsIso u] : Arrow.mk u = Arrow.mk (𝟙 A) := by
  let F₁ : WideCoreFactorization P u := ⟨A, u, 𝟙 A, hu, inferInstance, Category.id_comp u⟩
  let F₂ : WideCoreFactorization P u := ⟨B, 𝟙 B, u, P.id_mem B, inferInstance, Category.comp_id u⟩
  exact (WideCoreFactorization.ext_iff.mp ((hU.subsingleton u).elim F₁ F₂)).2.symm

variable [P.IsMultiplicative] in
/-- Under `HasUniqueWideCoreFactorization P`, every isomorphism in `WideSubcategory P` is an
identity morphism in `Arrow (WideSubcategory P)`. -/
theorem wideSubcategory_arrow_mk_eq_id_of_isIso (hU : HasUniqueWideCoreFactorization P)
    {X Y : WideSubcategory P} (u : X ⟶ Y) [IsIso u] : Arrow.mk u = Arrow.mk (𝟙 X) := by
  have : IsIso u.hom :=
    inferInstanceAs (IsIso ((wideSubcategoryInclusion P).map u))
  have hC : Arrow.mk u.hom = Arrow.mk (𝟙 X.obj) :=
    hU.arrow_mk_eq_id_of_mem_of_isIso u.hom u.property
  have hXY : X = Y := WideSubcategory.ext (congrArg Arrow.right hC).symm
  subst hXY
  have hu : u = 𝟙 X := WideSubcategory.hom_ext P ((Arrow.mk_inj X.obj X.obj).mp hC)
  rw [hu]

end HasUniqueWideCoreFactorization

section Reconstruction

variable {P : MorphismProperty C} [P.IsMultiplicative]

private lemma wideSubcategory_arrow_mk_eq {X₁ Y₁ X₂ Y₂ : WideSubcategory P}
    {u₁ : X₁ ⟶ Y₁} {u₂ : X₂ ⟶ Y₂} (h : Arrow.mk u₁.hom = Arrow.mk u₂.hom) :
    Arrow.mk u₁ = Arrow.mk u₂ := by
  have hX : X₁ = X₂ := WideSubcategory.ext (congrArg Arrow.left h)
  have hY : Y₁ = Y₂ := WideSubcategory.ext (congrArg Arrow.right h)
  cases hX; cases hY
  exact congrArg Arrow.mk (WideSubcategory.hom_ext P ((Arrow.mk_inj _ _).mp h))

private lemma core_arrow_mk_eq {a₁ b₁ a₂ b₂ : Core C} {g₁ : a₁ ⟶ b₁} {g₂ : a₂ ⟶ b₂}
    (h : Arrow.mk g₁.iso.hom = Arrow.mk g₂.iso.hom) : Arrow.mk g₁ = Arrow.mk g₂ := by
  rcases a₁ with ⟨A₁⟩; rcases b₁ with ⟨B₁⟩; rcases a₂ with ⟨A₂⟩; rcases b₂ with ⟨B₂⟩
  have hA : A₁ = A₂ := congrArg Arrow.left h
  have hB : B₁ = B₂ := congrArg Arrow.right h
  cases hA; cases hB
  exact congrArg Arrow.mk (Core.hom_ext ((Arrow.mk_inj _ _).mp h))

/-- Uniqueness of `(toWide, toCore)` in `Arrow (WideSubcategory P)` and `Arrow (Core C)`. -/
theorem HasUniqueWideCoreFactorization.toWide_toCore_eq (hU : HasUniqueWideCoreFactorization P)
    {a b c m : Core C} (g : b ⟶ c) (x : coreToWideEquiv P a ⟶ coreToWideEquiv P b)
    (u : coreToWideEquiv P m ⟶ coreToWideEquiv P c) (k : a ⟶ m)
    (hComm : k.iso.hom ≫ u.hom = x.hom ≫ g.iso.hom) :
    Arrow.mk (hU.factorization (x.hom ≫ g.iso.hom)).toWide = Arrow.mk u ∧
      Arrow.mk (hU.factorization (x.hom ≫ g.iso.hom)).toCore = Arrow.mk k := by
  let F' : WideCoreFactorization P (x.hom ≫ g.iso.hom) :=
    ⟨m.of, u.hom, k.iso.hom, u.property, k.iso.isIso_hom, hComm⟩
  obtain ⟨hW, hC⟩ := WideCoreFactorization.ext_iff.mp (hU.factorization_unique F').symm
  exact ⟨wideSubcategory_arrow_mk_eq hW, core_arrow_mk_eq hC⟩

/-- Joint (SS2)/(SS7) uniqueness step for `zappaSzepActionOfUniqueFactorization`. -/
theorem HasUniqueWideCoreFactorization.factorization_comp_left
    (hU : HasUniqueWideCoreFactorization P) {a b c d : Core C} (g : c ⟶ d) (h : b ⟶ c)
    (x : coreToWideEquiv P a ⟶ coreToWideEquiv P b) :
    let Fh := hU.factorization (x.hom ≫ h.iso.hom)
    let Fg := hU.factorization (Fh.toWide.hom ≫ g.iso.hom)
    Arrow.mk (hU.factorization (x.hom ≫ (h ≫ g).iso.hom)).toWide = Arrow.mk Fg.toWide ∧
      Arrow.mk (hU.factorization (x.hom ≫ (h ≫ g).iso.hom)).toCore =
        Arrow.mk (Fh.toCore ≫ Fg.toCore) := by
  let Fh := hU.factorization (x.hom ≫ h.iso.hom)
  let Fg := hU.factorization (Fh.toWide.hom ≫ g.iso.hom)
  refine hU.toWide_toCore_eq (h ≫ g) x Fg.toWide (Fh.toCore ≫ Fg.toCore) ?_
  calc
    (Fh.toCore ≫ Fg.toCore).iso.hom ≫ Fg.toWide.hom
        = Fh.coreHom ≫ (Fg.coreHom ≫ Fg.wideHom) := by simp [Category.assoc]; rfl
    _ = (Fh.coreHom ≫ Fh.wideHom) ≫ g.iso.hom := by rw [Fg.fac, ← Category.assoc]; rfl
    _ = x.hom ≫ (h ≫ g).iso.hom := by rw [Fh.fac]; simp [Category.assoc]

/-- Joint (SS8)/(SS6) uniqueness step for `zappaSzepActionOfUniqueFactorization`. -/
theorem HasUniqueWideCoreFactorization.factorization_comp_right
    (hU : HasUniqueWideCoreFactorization P) {z a b c : Core C} (g : b ⟶ c)
    (x : coreToWideEquiv P a ⟶ coreToWideEquiv P b)
    (y : coreToWideEquiv P z ⟶ coreToWideEquiv P a) :
    let Fx := hU.factorization (x.hom ≫ g.iso.hom)
    let Fy := hU.factorization (y.hom ≫ Fx.toCore.iso.hom)
    Arrow.mk (hU.factorization ((y ≫ x).hom ≫ g.iso.hom)).toWide =
        Arrow.mk (Fy.toWide ≫ Fx.toWide) ∧
      Arrow.mk (hU.factorization ((y ≫ x).hom ≫ g.iso.hom)).toCore = Arrow.mk Fy.toCore := by
  let Fx := hU.factorization (x.hom ≫ g.iso.hom)
  let Fy := hU.factorization (y.hom ≫ Fx.toCore.iso.hom)
  refine hU.toWide_toCore_eq g (y ≫ x) (Fy.toWide ≫ Fx.toWide) Fy.toCore ?_
  calc
    Fy.toCore.iso.hom ≫ (Fy.toWide ≫ Fx.toWide).hom
        = (Fy.coreHom ≫ Fy.wideHom) ≫ Fx.wideHom := by
      rw [WideSubcategory.comp_def, ← Category.assoc]; rfl
    _ = y.hom ≫ (Fx.coreHom ≫ Fx.wideHom) := by rw [Fy.fac, Category.assoc]; rfl
    _ = (y ≫ x).hom ≫ g.iso.hom := by rw [Fx.fac]; exact (Category.assoc _ _ _).symm

/-- **Internal Zappa–Szép Action from Unique Factorization**: given
`hU : HasUniqueWideCoreFactorization P`, factoring `x.hom ≫ g.iso.hom` as
`(res g x).iso.hom ≫ (act g x).hom` defines a Zappa–Szép action of `Core C` on
`WideSubcategory P` along `coreToWideEquiv P`. -/
@[expose] noncomputable def zappaSzepActionOfUniqueFactorization
    (hU : HasUniqueWideCoreFactorization P) :
    ZappaSzepAction (WideSubcategory P) (Core C) (coreToWideEquiv P) where
  target g x := ⟨(hU.factorization (x.hom ≫ g.iso.hom)).mid⟩
  act g x := (hU.factorization (x.hom ≫ g.iso.hom)).toWide
  res g x := (hU.factorization (x.hom ≫ g.iso.hom)).toCore
  id_act x := (hU.toWide_toCore_eq (𝟙 _) x x (𝟙 _) (by simp)).1
  id_res x := (hU.toWide_toCore_eq (𝟙 _) x x (𝟙 _) (by simp)).2
  act_id g := (hU.toWide_toCore_eq g (𝟙 _) (𝟙 _) g (by simp)).1
  res_id g := (hU.toWide_toCore_eq g (𝟙 _) (𝟙 _) g (by simp)).2
  comp_act g h x := (hU.factorization_comp_left g h x).1
  comp_res g h x := (hU.factorization_comp_left g h x).2
  res_comp g x y := (hU.factorization_comp_right g x y).2
  act_comp g x y := (hU.factorization_comp_right g x y).1

/-- Defining commutation identity for `zappaSzepActionOfUniqueFactorization`:
`((res g x).iso.hom) ≫ (act g x).hom = x.hom ≫ g.iso.hom`. -/
@[simp, grind =] theorem zappaSzepActionOfUniqueFactorization_comm
    (hU : HasUniqueWideCoreFactorization P) {a b c : Core C} (g : b ⟶ c)
    (x : coreToWideEquiv P a ⟶ coreToWideEquiv P b) :
    ((zappaSzepActionOfUniqueFactorization hU).res g x).iso.hom ≫
      ((zappaSzepActionOfUniqueFactorization hU).act g x).hom = x.hom ≫ g.iso.hom :=
  (hU.factorization (x.hom ≫ g.iso.hom)).fac

/-- Canonical comparison functor $\Phi : \mathcal{X} \bowtie \mathcal{G} \longrightarrow
\mathcal{C}$ sending `u ↦ u.of.of` on objects and `f ↦ f.g.iso.hom ≫ f.x.hom` on morphisms. -/
@[expose] noncomputable def fromZappaSzep (hU : HasUniqueWideCoreFactorization P) :
    ZappaSzepCat (zappaSzepActionOfUniqueFactorization hU) ⥤ C where
  obj u := u.of.of
  map f := f.g.iso.hom ≫ f.x.hom
  map_id _ := by simp
  map_comp {u v w} f₂ f₁ := by
    let g₂ : u.of.of ⟶ f₂.mid.of := f₂.g.iso.hom
    let r : f₂.mid.of ⟶ ((zappaSzepActionOfUniqueFactorization hU).target f₁.g f₂.x).of :=
      ((zappaSzepActionOfUniqueFactorization hU).res f₁.g f₂.x).iso.hom
    let a : ((zappaSzepActionOfUniqueFactorization hU).target f₁.g f₂.x).of ⟶ f₁.mid.of :=
      ((zappaSzepActionOfUniqueFactorization hU).act f₁.g f₂.x).hom
    let x₁ : f₁.mid.of ⟶ w.of.of := f₁.x.hom
    let x₂ : f₂.mid.of ⟶ v.of.of := f₂.x.hom
    let g₁ : v.of.of ⟶ f₁.mid.of := f₁.g.iso.hom
    have hra : r ≫ a = x₂ ≫ g₁ := zappaSzepActionOfUniqueFactorization_comm hU f₁.g f₂.x
    change (g₂ ≫ r) ≫ (a ≫ x₁) = (g₂ ≫ x₂) ≫ (g₁ ≫ x₁)
    calc
      (g₂ ≫ r) ≫ (a ≫ x₁) = g₂ ≫ (r ≫ a) ≫ x₁ := by simp only [Category.assoc]
      _ = (g₂ ≫ x₂) ≫ (g₁ ≫ x₁) := by rw [hra]; simp only [Category.assoc]

/-- Definitional formula for `(fromZappaSzep hU).obj`. -/
theorem fromZappaSzep_def (hU : HasUniqueWideCoreFactorization P) :
    (fromZappaSzep hU).obj = (fun u ↦ u.of.of) := rfl

@[simp, grind =] theorem fromZappaSzep_obj (hU : HasUniqueWideCoreFactorization P)
    (u : ZappaSzepCat (zappaSzepActionOfUniqueFactorization hU)) :
    (fromZappaSzep hU).obj u = u.of.of := rfl

@[simp, grind =] theorem fromZappaSzep_map (hU : HasUniqueWideCoreFactorization P)
    {u w : ZappaSzepCat (zappaSzepActionOfUniqueFactorization hU)} (f : u ⟶ w) :
    (fromZappaSzep hU).map f = f.g.iso.hom ≫ f.x.hom := rfl

/-- Morphism map of `toZappaSzep hU`, packaging `hU.factorization f` into `ZappaSzepCat`. -/
@[expose] noncomputable def toZappaSzepHom (hU : HasUniqueWideCoreFactorization P) {A B : C}
    (f : A ⟶ B) :
    (⟨⟨A⟩⟩ : ZappaSzepCat (zappaSzepActionOfUniqueFactorization hU)) ⟶ ⟨⟨B⟩⟩ :=
  ⟨⟨(hU.factorization f).mid⟩, (hU.factorization f).toWide, (hU.factorization f).toCore⟩

/-- Reassembling the unique factorization of `(fromZappaSzep hU).map k` recovers `k`. -/
theorem factorization_fromZappaSzep_eq (hU : HasUniqueWideCoreFactorization P)
    {u w : ZappaSzepCat (zappaSzepActionOfUniqueFactorization hU)} (k : u ⟶ w) :
    toZappaSzepHom hU ((fromZappaSzep hU).map k) = k := by
  let Fk : WideCoreFactorization P ((fromZappaSzep hU).map k) :=
    ⟨k.mid.of, k.x.hom, k.g.iso.hom, k.x.property, k.g.iso.isIso_hom, rfl⟩
  obtain ⟨hW, hC⟩ := WideCoreFactorization.ext_iff.mp (hU.factorization_unique Fk).symm
  exact ZappaSzepCat.Hom.ext (wideSubcategory_arrow_mk_eq hW) (core_arrow_mk_eq hC)

/-- Inverse comparison functor $\Psi : \mathcal{C} \longrightarrow \mathcal{X} \bowtie \mathcal{G}$
sending every morphism `f : A ⟶ B` to its unique `WideCoreFactorization P f`. -/
@[expose] noncomputable def toZappaSzep (hU : HasUniqueWideCoreFactorization P) :
    C ⥤ ZappaSzepCat (zappaSzepActionOfUniqueFactorization hU) where
  obj A := ⟨⟨A⟩⟩
  map f := toZappaSzepHom hU f
  map_id A := by
    have hId : (fromZappaSzep hU).map
        (𝟙 (⟨⟨A⟩⟩ : ZappaSzepCat (zappaSzepActionOfUniqueFactorization hU))) = 𝟙 A :=
      (fromZappaSzep hU).map_id _
    exact hId ▸ factorization_fromZappaSzep_eq hU
      (𝟙 (⟨⟨A⟩⟩ : ZappaSzepCat (zappaSzepActionOfUniqueFactorization hU)))
  map_comp f₁ f₂ := by
    have hComp : (fromZappaSzep hU).map (toZappaSzepHom hU f₁ ≫ toZappaSzepHom hU f₂) =
        f₁ ≫ f₂ := by
      rw [(fromZappaSzep hU).map_comp]
      exact congrArg₂ CategoryStruct.comp (hU.factorization f₁).fac (hU.factorization f₂).fac
    exact hComp ▸ factorization_fromZappaSzep_eq hU (toZappaSzepHom hU f₁ ≫ toZappaSzepHom hU f₂)

/-- Definitional formula for `(toZappaSzep hU).obj`. -/
theorem toZappaSzep_def (hU : HasUniqueWideCoreFactorization P) :
    (toZappaSzep hU).obj = (fun A ↦ ⟨⟨A⟩⟩) := rfl

@[simp, grind =] theorem toZappaSzep_obj (hU : HasUniqueWideCoreFactorization P) (A : C) :
    (toZappaSzep hU).obj A = ⟨⟨A⟩⟩ := rfl

/-- Applying `fromZappaSzep hU` after `toZappaSzep hU` on morphisms recovers `f`. -/
theorem fromZappaSzep_map_toZappaSzep_map (hU : HasUniqueWideCoreFactorization P)
    {A B : C} (f : A ⟶ B) :
    (fromZappaSzep hU).map ((toZappaSzep hU).map f) = f :=
  (hU.factorization f).fac

/-- Applying `toZappaSzep hU` after `fromZappaSzep hU` on morphisms recovers `k`. -/
theorem toZappaSzep_map_fromZappaSzep_map (hU : HasUniqueWideCoreFactorization P)
    {u w : ZappaSzepCat (zappaSzepActionOfUniqueFactorization hU)} (k : u ⟶ w) :
    (toZappaSzep hU).map ((fromZappaSzep hU).map k) = k :=
  factorization_fromZappaSzep_eq hU k

/-- Strict functor identity `toZappaSzep hU ⋙ fromZappaSzep hU = 𝟭 C`. -/
@[simp] theorem toZappaSzep_comp_fromZappaSzep (hU : HasUniqueWideCoreFactorization P) :
    toZappaSzep hU ⋙ fromZappaSzep hU = 𝟭 C :=
  _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun X Y f ↦ by
    change (fromZappaSzep hU).map ((toZappaSzep hU).map f) = 𝟙 X ≫ f ≫ 𝟙 Y
    rw [fromZappaSzep_map_toZappaSzep_map, Category.id_comp, Category.comp_id])

/-- Strict functor identity `fromZappaSzep hU ⋙ toZappaSzep hU = 𝟭 _`. -/
@[simp] theorem fromZappaSzep_comp_toZappaSzep (hU : HasUniqueWideCoreFactorization P) :
    fromZappaSzep hU ⋙ toZappaSzep hU =
      𝟭 (ZappaSzepCat (zappaSzepActionOfUniqueFactorization hU)) :=
  _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun u w k ↦ by
    change (toZappaSzep hU).map ((fromZappaSzep hU).map k) = 𝟙 u ≫ k ≫ 𝟙 w
    rw [toZappaSzep_map_fromZappaSzep_map, Category.id_comp, Category.comp_id])

/-- Equivalence of categories `C ≌ ZappaSzepCat (zappaSzepActionOfUniqueFactorization hU)` with
strict identity unit and counit components. -/
@[expose] noncomputable def zappaSzepEquivalence (hU : HasUniqueWideCoreFactorization P) :
    C ≌ ZappaSzepCat (zappaSzepActionOfUniqueFactorization hU) where
  functor := toZappaSzep hU
  inverse := fromZappaSzep hU
  unitIso := NatIso.ofComponents (fun X ↦ (Iso.refl X :
    (𝟭 C).obj X ≅ (toZappaSzep hU ⋙ fromZappaSzep hU).obj X)) (fun f ↦
      (Category.comp_id f).trans
        ((Category.id_comp _).trans (fromZappaSzep_map_toZappaSzep_map hU f)).symm)
  counitIso := NatIso.ofComponents (fun u ↦ (Iso.refl u :
    (fromZappaSzep hU ⋙ toZappaSzep hU).obj u ≅
      (𝟭 (ZappaSzepCat (zappaSzepActionOfUniqueFactorization hU))).obj u)) (fun k ↦
      ((Category.comp_id _).trans (toZappaSzep_map_fromZappaSzep_map hU k)).trans
        (Category.id_comp k).symm)
  functor_unitIso_comp X := (Category.comp_id _).trans ((toZappaSzep hU).map_id X)

@[simp] theorem zappaSzepEquivalence_functor (hU : HasUniqueWideCoreFactorization P) :
    (zappaSzepEquivalence hU).functor = toZappaSzep hU := rfl

@[simp] theorem zappaSzepEquivalence_inverse (hU : HasUniqueWideCoreFactorization P) :
    (zappaSzepEquivalence hU).inverse = fromZappaSzep hU := rfl

end Reconstruction

end InternalZappaSzep

section InternalZappaSzepSmall

variable {C : Type u} [SmallCategory C] {P : MorphismProperty C} [P.IsMultiplicative]

/-- **Strict Categorical Isomorphism in `Cat`**: for any small category `C` and multiplicative
`P : MorphismProperty C` satisfying `HasUniqueWideCoreFactorization P`, `C` is isomorphic in `Cat`
to `ZappaSzepCat (zappaSzepActionOfUniqueFactorization hU)`. -/
@[expose] noncomputable def zappaSzepCatIso (hU : HasUniqueWideCoreFactorization P) :
    Cat.of C ≅ Cat.of (ZappaSzepCat (zappaSzepActionOfUniqueFactorization hU)) where
  hom := (toZappaSzep hU).toCatHom
  inv := (fromZappaSzep hU).toCatHom
  hom_inv_id := congrArg Functor.toCatHom (toZappaSzep_comp_fromZappaSzep hU)
  inv_hom_id := congrArg Functor.toCatHom (fromZappaSzep_comp_toZappaSzep hU)

@[simp] theorem zappaSzepCatIso_hom_toFunctor (hU : HasUniqueWideCoreFactorization P) :
    (zappaSzepCatIso hU).hom.toFunctor = toZappaSzep hU := rfl

@[simp] theorem zappaSzepCatIso_inv_toFunctor (hU : HasUniqueWideCoreFactorization P) :
    (zappaSzepCatIso hU).inv.toFunctor = fromZappaSzep hU := rfl

end InternalZappaSzepSmall

namespace ZappaSzepAction

section SizePreserving

variable {𝒳 : Type u₁} [Category.{v₁} 𝒳] {G : Type u₂} [Groupoid.{v₂} G] {φ : G ≃ 𝒳}
/-- A Zappa–Szép action `S : ZappaSzepAction 𝒳 G φ` is *size-preserving* (or *degree-preserving*)
with respect to a degree functor `δ : 𝒳 ⥤ SingleObj (Multiplicative M)` if
`Functor.degree δ (S.act g x) = Functor.degree δ x` ($\delta(g \cdot x) = \delta(x)$) for all
composable `g` in `G` and `x` in `𝒳`. -/
@[expose] def IsSizePreserving (S : ZappaSzepAction 𝒳 G φ) {M : Type w} [AddMonoid M]
    (δ : 𝒳 ⥤ SingleObj (Multiplicative M)) : Prop :=
  ∀ ⦃a b c : G⦄ (g : b ⟶ c) (x : φ a ⟶ φ b), Functor.degree δ (S.act g x) = Functor.degree δ x

/-- Definitional formula for `PaperLib.CategoryTheory.ZappaSzepAction.IsSizePreserving`. -/
theorem isSizePreserving_def (S : ZappaSzepAction 𝒳 G φ) {M : Type w} [AddMonoid M]
    (δ : 𝒳 ⥤ SingleObj (Multiplicative M)) :
    S.IsSizePreserving δ =
      ∀ ⦃a b c : G⦄ (g : b ⟶ c) (x : φ a ⟶ φ b),
        Functor.degree δ (S.act g x) = Functor.degree δ x := rfl

@[grind =] theorem isSizePreserving_iff {S : ZappaSzepAction 𝒳 G φ} {M : Type w} [AddMonoid M]
    {δ : 𝒳 ⥤ SingleObj (Multiplicative M)} :
    S.IsSizePreserving δ ↔
      ∀ ⦃a b c : G⦄ (g : b ⟶ c) (x : φ a ⟶ φ b),
        Functor.degree δ (S.act g x) = Functor.degree δ x := Iff.rfl

/-- Given a size-preserving Zappa–Szép action `S` with respect to
`δ : 𝒳 ⥤ SingleObj (Multiplicative M)`, the induced degree functor on `ZappaSzepCat S` sends each
morphism `f = (x, g)` to `δ.map f.x` ($\lambda(x, g) = \delta(x)$). -/
@[expose] def inducedSizeFunctor (S : ZappaSzepAction 𝒳 G φ) {M : Type w} [AddMonoid M]
    (δ : 𝒳 ⥤ SingleObj (Multiplicative M)) (hSP : S.IsSizePreserving δ) :
    ZappaSzepCat S ⥤ SingleObj (Multiplicative M) :=
  Functor.ofDegree (fun _ _ f ↦ Functor.degree δ f.x) (fun u ↦ Functor.degree_id δ (φ u.of))
    (fun _ _ _ f₂ f₁ ↦ by
      change Functor.degree δ (S.act f₁.g f₂.x ≫ f₁.x) =
        Functor.degree δ f₁.x + Functor.degree δ f₂.x
      rw [Functor.degree_comp δ, hSP f₁.g f₂.x])

/-- Definitional formula for `PaperLib.CategoryTheory.ZappaSzepAction.inducedSizeFunctor`. -/
theorem inducedSizeFunctor_def (S : ZappaSzepAction 𝒳 G φ) {M : Type w} [AddMonoid M]
    (δ : 𝒳 ⥤ SingleObj (Multiplicative M)) (hSP : S.IsSizePreserving δ) :
    S.inducedSizeFunctor δ hSP =
      Functor.ofDegree (C := ZappaSzepCat S)
        (fun u w (f : ZappaSzepCat.Hom S u w) ↦ Functor.degree δ f.x)
        (fun u ↦ Functor.degree_id δ (φ u.of))
        (fun _ _ _ f₂ f₁ ↦ by
          change Functor.degree δ (S.act f₁.g f₂.x ≫ f₁.x) =
            Functor.degree δ f₁.x + Functor.degree δ f₂.x
          rw [Functor.degree_comp δ, hSP f₁.g f₂.x]) := rfl

@[simp, grind =] theorem inducedSizeFunctor_degree (S : ZappaSzepAction 𝒳 G φ)
    {M : Type w} [AddMonoid M] (δ : 𝒳 ⥤ SingleObj (Multiplicative M))
    (hSP : S.IsSizePreserving δ) {u w : ZappaSzepCat S} (f : u ⟶ w) :
    Functor.degree (S.inducedSizeFunctor δ hSP) f = Functor.degree δ f.x := rfl

@[simp] theorem inl_comp_inducedSizeFunctor (S : ZappaSzepAction 𝒳 G φ)
    {M : Type w} [AddMonoid M] (δ : 𝒳 ⥤ SingleObj (Multiplicative M))
    (hSP : S.IsSizePreserving δ) :
    ZappaSzepCat.inl S ⋙ S.inducedSizeFunctor δ hSP = δ :=
  Functor.degree_ext fun X Y x ↦ by
    let y : φ (φ.symm X) ⟶ φ (φ.symm Y) :=
      eqToHom (φ.apply_symm_apply X) ≫ x ≫ eqToHom (φ.apply_symm_apply Y).symm
    change Functor.degree δ y = Functor.degree δ x
    simp only [y, Functor.degree_comp δ, Functor.degree_eqToHom δ, zero_add, add_zero]

end SizePreserving

end ZappaSzepAction

end PaperLib.CategoryTheory
