module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Restricted Arrow Correspondence Spans and Pullback Pasting

This module develops arrow correspondence spans in `CategoryTheory.Arrow`, their pullback-left
(`CategoryTheory.Arrow.CorrSpan.IsPullbackLeft`) and restricted
(`CategoryTheory.Arrow.CorrSpan.IsRestricted`) predicates, canonical operations on arrow
correspondence spans (identities, backward spans, forward spans, pullback pasting, binary
Cartesian products, and covariant functoriality), levelwise pullback characterizations in
`CategoryTheory.Arrow`, closure of pullback and restricted arrow spans under pasting and products,
and concrete separation witnesses in `Type 0`.

## Main declarations

- `CategoryTheory.Arrow.CorrSpan`, `CategoryTheory.Arrow.CorrSpan.IsPullbackLeft`,
  `CategoryTheory.Arrow.CorrSpan.IsRestricted`: arrow correspondence spans and their pullback-left
  and restricted predicates.
- `CategoryTheory.Arrow.CorrSpan.id`, `CategoryTheory.Arrow.CorrSpan.ofBackward`,
  `CategoryTheory.Arrow.CorrSpan.ofForward`, `CategoryTheory.Arrow.CorrSpan.paste`,
  `CategoryTheory.Arrow.prodObj`, `CategoryTheory.Arrow.prodHom`,
  `CategoryTheory.Arrow.CorrSpan.prod`, `CategoryTheory.Arrow.CorrSpan.map`: canonical operations
  and covariant functoriality on arrow correspondence spans.
- `CategoryTheory.Arrow.isPullback_of_levelwise`,
  `CategoryTheory.Arrow.isPullback_left_of_isPullback`,
  `CategoryTheory.Arrow.isPullback_right_of_isPullback`,
  `CategoryTheory.Arrow.isPullback_iff_levelwise_of_hasInitial`: levelwise pullback squares in
  `CategoryTheory.Arrow`.
- `CategoryTheory.Arrow.CorrSpan.isPullback_apex_paste`,
  `CategoryTheory.Arrow.CorrSpan.isPullbackLeft_paste`,
  `CategoryTheory.Arrow.CorrSpan.isRestricted_paste`,
  `CategoryTheory.Arrow.CorrSpan.isPullbackLeft_prod`,
  `CategoryTheory.Arrow.CorrSpan.isRestricted_prod`: stability of pullback and restricted arrow
  correspondence spans under pasting and binary Cartesian products.
- `CategoryTheory.Arrow.CorrSpan.isPullbackLeft_forward_id_unit_bool`,
  `CategoryTheory.Arrow.CorrSpan.not_isRestricted_forward_id_unit_bool`,
  `CategoryTheory.Arrow.CorrSpan.isIso_rightLeg_left_backward_proj_bool_unit`,
  `CategoryTheory.Arrow.CorrSpan.not_isPullbackLeft_backward_proj_bool_unit`,
  `CategoryTheory.Arrow.CorrSpan.exists_isPullbackLeft`,
  `CategoryTheory.Arrow.CorrSpan.exists_not_isPullbackLeft`,
  `CategoryTheory.Arrow.CorrSpan.exists_isRestricted`,
  `CategoryTheory.Arrow.CorrSpan.exists_not_isRestricted`: concrete set-level separation and
  `[Nontrivial]` witnesses for `CategoryTheory.Arrow.CorrSpan.IsPullbackLeft` and
  `CategoryTheory.Arrow.CorrSpan.IsRestricted`.
-/

@[expose] public section

section ArrowCorrSpan

namespace CategoryTheory.Arrow

open Category Limits

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {E : Type*} [Category* E]

/-- Raw data of an arrow correspondence span from `f` to `g` in `Arrow C`, consisting of an apex
arrow `apex : Arrow C` together with morphisms `leftLeg : apex ⟶ f` and `rightLeg : apex ⟶ g` in
`Arrow C`. Pullback and source-isomorphism conditions on the legs are imposed separately via
`CategoryTheory.Arrow.CorrSpan.IsPullbackLeft` and
`CategoryTheory.Arrow.CorrSpan.IsRestricted`. -/
@[ext]
structure CorrSpan (f g : Arrow C) where
  /-- The apex arrow $h : Z_0 \to Z_1$ of the correspondence span. -/
  apex : Arrow C
  /-- The left leg $\ell : h \to f$ in `Arrow C`. -/
  leftLeg : apex ⟶ f
  /-- The right leg $r : h \to g$ in `Arrow C`. -/
  rightLeg : apex ⟶ g

/-- The apex of `CorrSpan.mk h ℓ r` is `h`. -/
@[simp]
lemma CorrSpan.mk_apex {f g : Arrow C} (h : Arrow C) (ℓ : h ⟶ f) (r : h ⟶ g) :
    (CorrSpan.mk h ℓ r).apex = h := rfl

/-- The left leg of `CorrSpan.mk h ℓ r` is `ℓ`. -/
@[simp]
lemma CorrSpan.mk_leftLeg {f g : Arrow C} (h : Arrow C) (ℓ : h ⟶ f) (r : h ⟶ g) :
    (CorrSpan.mk h ℓ r).leftLeg = ℓ := rfl

/-- The right leg of `CorrSpan.mk h ℓ r` is `r`. -/
@[simp]
lemma CorrSpan.mk_rightLeg {f g : Arrow C} (h : Arrow C) (ℓ : h ⟶ f) (r : h ⟶ g) :
    (CorrSpan.mk h ℓ r).rightLeg = r := rfl

/-- An arrow correspondence span `S : CorrSpan f g` is a pullback arrow span if its left square
is cartesian in `C`, exhibiting `S.apex.left` as a pullback of `S.leftLeg.right` and `f.hom`. -/
def CorrSpan.IsPullbackLeft {f g : Arrow C} (S : CorrSpan f g) : Prop :=
  IsPullback S.apex.hom S.leftLeg.left S.leftLeg.right f.hom

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.CorrSpan.IsPullbackLeft`. -/
lemma CorrSpan.isPullbackLeft_def {f g : Arrow C} (S : CorrSpan f g) :
    S.IsPullbackLeft = IsPullback S.apex.hom S.leftLeg.left S.leftLeg.right f.hom := rfl

/-- Characterization of `CategoryTheory.Arrow.CorrSpan.IsPullbackLeft` as a pullback square in
`C`. -/
@[simp, grind =]
lemma CorrSpan.isPullbackLeft_iff {f g : Arrow C} (S : CorrSpan f g) :
    S.IsPullbackLeft ↔ IsPullback S.apex.hom S.leftLeg.left S.leftLeg.right f.hom := Iff.rfl

/-- An arrow correspondence span `S : CorrSpan f g` is a restricted arrow correspondence span if
its left square is cartesian in `C` (`S.IsPullbackLeft`) and its upper-right source morphism
`S.rightLeg.left` is an isomorphism in `C`. -/
def CorrSpan.IsRestricted {f g : Arrow C} (S : CorrSpan f g) : Prop :=
  S.IsPullbackLeft ∧ IsIso S.rightLeg.left

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.CorrSpan.IsRestricted`. -/
lemma CorrSpan.isRestricted_def {f g : Arrow C} (S : CorrSpan f g) :
    S.IsRestricted = (S.IsPullbackLeft ∧ IsIso S.rightLeg.left) := rfl

/-- Characterization of `CategoryTheory.Arrow.CorrSpan.IsRestricted` as a pullback left square
together with an isomorphism on `S.rightLeg.left`. -/
@[simp, grind =]
lemma CorrSpan.isRestricted_iff {f g : Arrow C} (S : CorrSpan f g) :
    S.IsRestricted ↔ S.IsPullbackLeft ∧ IsIso S.rightLeg.left := Iff.rfl

/-- Every restricted arrow correspondence span is a pullback arrow span. -/
lemma CorrSpan.IsRestricted.isPullbackLeft {f g : Arrow C} {S : CorrSpan f g}
    (hS : S.IsRestricted) : S.IsPullbackLeft := hS.1

/-- Every restricted arrow correspondence span has an isomorphism as its upper-right source
morphism. -/
lemma CorrSpan.IsRestricted.isIso_rightLeg_left {f g : Arrow C} {S : CorrSpan f g}
    (hS : S.IsRestricted) : IsIso S.rightLeg.left := hS.2

/-- The identity arrow correspondence span $(f, \mathrm{id}_f, \mathrm{id}_f)$ on `f : Arrow C`. -/
@[simps]
def CorrSpan.id (f : Arrow C) : CorrSpan f f where
  apex := f
  leftLeg := 𝟙 f
  rightLeg := 𝟙 f

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.CorrSpan.id`. -/
lemma CorrSpan.id_def (f : Arrow C) :
    CorrSpan.id f = ⟨f, 𝟙 f, 𝟙 f⟩ := rfl

/-- The backward arrow correspondence span $(g, \alpha, \mathrm{id}_g)$ from `f` to `g` associated
to a morphism $\alpha : g \to f$ in `Arrow C`. -/
@[simps]
def CorrSpan.ofBackward {f g : Arrow C} (α : g ⟶ f) : CorrSpan f g where
  apex := g
  leftLeg := α
  rightLeg := 𝟙 g

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.CorrSpan.ofBackward`. -/
lemma CorrSpan.ofBackward_def {f g : Arrow C} (α : g ⟶ f) :
    CorrSpan.ofBackward α = ⟨g, α, 𝟙 g⟩ := rfl

/-- The forward arrow correspondence span $(f, \mathrm{id}_f, \beta)$ from `f` to `g` associated
to a morphism $\beta : f \to g$ in `Arrow C`. -/
@[simps]
def CorrSpan.ofForward {f g : Arrow C} (β : f ⟶ g) : CorrSpan f g where
  apex := f
  leftLeg := 𝟙 f
  rightLeg := β

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.CorrSpan.ofForward`. -/
lemma CorrSpan.ofForward_def {f g : Arrow C} (β : f ⟶ g) :
    CorrSpan.ofForward β = ⟨f, 𝟙 f, β⟩ := rfl

/-- The pasted arrow correspondence span $(h, p \gg \ell_1, q \gg r_2)$ from `f₁` to `f₃` formed
from spans `S₁ : CorrSpan f₁ f₂` and `S₂ : CorrSpan f₂ f₃` along morphisms `p : h ⟶ S₁.apex` and
`q : h ⟶ S₂.apex` in `Arrow C`. -/
@[simps]
def CorrSpan.paste {f₁ f₂ f₃ : Arrow C} (S₁ : CorrSpan f₁ f₂) (S₂ : CorrSpan f₂ f₃)
    {h : Arrow C} (p : h ⟶ S₁.apex) (q : h ⟶ S₂.apex) : CorrSpan f₁ f₃ where
  apex := h
  leftLeg := p ≫ S₁.leftLeg
  rightLeg := q ≫ S₂.rightLeg

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.CorrSpan.paste`. -/
lemma CorrSpan.paste_def {f₁ f₂ f₃ : Arrow C} (S₁ : CorrSpan f₁ f₂) (S₂ : CorrSpan f₂ f₃)
    {h : Arrow C} (p : h ⟶ S₁.apex) (q : h ⟶ S₂.apex) :
    S₁.paste S₂ p q = ⟨h, p ≫ S₁.leftLeg, q ≫ S₂.rightLeg⟩ := rfl

/-- The binary Cartesian product arrow $f_1 \times f_2 : X_{1, 0} \times X_{2, 0} \to
X_{1, 1} \times X_{2, 1}$ in `Arrow C`. -/
noncomputable abbrev prodObj (f₁ f₂ : Arrow C)
    [HasBinaryProduct f₁.left f₂.left] [HasBinaryProduct f₁.right f₂.right] : Arrow C :=
  Arrow.mk (Limits.prod.map f₁.hom f₂.hom)

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.prodObj`. -/
lemma prodObj_def (f₁ f₂ : Arrow C)
    [HasBinaryProduct f₁.left f₂.left] [HasBinaryProduct f₁.right f₂.right] :
    prodObj f₁ f₂ = Arrow.mk (Limits.prod.map f₁.hom f₂.hom) := rfl

/-- The binary Cartesian product morphism $\alpha_1 \times \alpha_2 : f_1 \times f_2 \to
g_1 \times g_2$ in `Arrow C`. -/
@[simps!]
noncomputable def prodHom {f₁ f₂ g₁ g₂ : Arrow C} (α₁ : f₁ ⟶ g₁) (α₂ : f₂ ⟶ g₂)
    [HasBinaryProduct f₁.left f₂.left] [HasBinaryProduct f₁.right f₂.right]
    [HasBinaryProduct g₁.left g₂.left] [HasBinaryProduct g₁.right g₂.right] :
    prodObj f₁ f₂ ⟶ prodObj g₁ g₂ :=
  Arrow.homMk (Limits.prod.map α₁.left α₂.left) (Limits.prod.map α₁.right α₂.right)
    (by apply Limits.prod.hom_ext <;> simp)

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.prodHom`. -/
lemma prodHom_def {f₁ f₂ g₁ g₂ : Arrow C} (α₁ : f₁ ⟶ g₁) (α₂ : f₂ ⟶ g₂)
    [HasBinaryProduct f₁.left f₂.left] [HasBinaryProduct f₁.right f₂.right]
    [HasBinaryProduct g₁.left g₂.left] [HasBinaryProduct g₁.right g₂.right] :
    prodHom α₁ α₂ =
      Arrow.homMk (Limits.prod.map α₁.left α₂.left) (Limits.prod.map α₁.right α₂.right)
        (by apply Limits.prod.hom_ext <;> simp) := rfl

/-- The binary product of identity morphisms in `Arrow C` is the identity on `prodObj f₁ f₂`. -/
@[simp, grind =]
lemma prodHom_id (f₁ f₂ : Arrow C)
    [HasBinaryProduct f₁.left f₂.left] [HasBinaryProduct f₁.right f₂.right] :
    prodHom (𝟙 f₁) (𝟙 f₂) = 𝟙 (prodObj f₁ f₂) := by
  ext <;> simp

/-- Binary products of morphisms in `Arrow C` preserve composition. -/
@[simp, grind =]
lemma prodHom_comp {f₁ f₂ g₁ g₂ h₁ h₂ : Arrow C}
    (α₁ : f₁ ⟶ g₁) (α₂ : f₂ ⟶ g₂) (β₁ : g₁ ⟶ h₁) (β₂ : g₂ ⟶ h₂)
    [HasBinaryProduct f₁.left f₂.left] [HasBinaryProduct f₁.right f₂.right]
    [HasBinaryProduct g₁.left g₂.left] [HasBinaryProduct g₁.right g₂.right]
    [HasBinaryProduct h₁.left h₂.left] [HasBinaryProduct h₁.right h₂.right] :
    prodHom (α₁ ≫ β₁) (α₂ ≫ β₂) = prodHom α₁ α₂ ≫ prodHom β₁ β₂ := by
  ext <;> simp

/-- The binary Cartesian product of two arrow correspondence spans `S₁` and `S₂`. -/
@[simps]
noncomputable def CorrSpan.prod {f₁ g₁ f₂ g₂ : Arrow C}
    (S₁ : CorrSpan f₁ g₁) (S₂ : CorrSpan f₂ g₂)
    [HasBinaryProduct f₁.left f₂.left] [HasBinaryProduct f₁.right f₂.right]
    [HasBinaryProduct g₁.left g₂.left] [HasBinaryProduct g₁.right g₂.right]
    [HasBinaryProduct S₁.apex.left S₂.apex.left]
    [HasBinaryProduct S₁.apex.right S₂.apex.right] :
    CorrSpan (prodObj f₁ f₂) (prodObj g₁ g₂) where
  apex := prodObj S₁.apex S₂.apex
  leftLeg := prodHom S₁.leftLeg S₂.leftLeg
  rightLeg := prodHom S₁.rightLeg S₂.rightLeg

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.CorrSpan.prod`. -/
lemma CorrSpan.prod_def {f₁ g₁ f₂ g₂ : Arrow C}
    (S₁ : CorrSpan f₁ g₁) (S₂ : CorrSpan f₂ g₂)
    [HasBinaryProduct f₁.left f₂.left] [HasBinaryProduct f₁.right f₂.right]
    [HasBinaryProduct g₁.left g₂.left] [HasBinaryProduct g₁.right g₂.right]
    [HasBinaryProduct S₁.apex.left S₂.apex.left]
    [HasBinaryProduct S₁.apex.right S₂.apex.right] :
    S₁.prod S₂ =
      ⟨prodObj S₁.apex S₂.apex, prodHom S₁.leftLeg S₂.leftLeg, prodHom S₁.rightLeg S₂.rightLeg⟩ :=
  rfl

/-- Covariant functorial action of `F : C ⥤ D` on arrow correspondence spans via `F.mapArrow`. -/
@[simps]
def CorrSpan.map (F : C ⥤ D) {f g : Arrow C} (S : CorrSpan f g) :
    CorrSpan (F.mapArrow.obj f) (F.mapArrow.obj g) where
  apex := F.mapArrow.obj S.apex
  leftLeg := F.mapArrow.map S.leftLeg
  rightLeg := F.mapArrow.map S.rightLeg

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.CorrSpan.map`. -/
lemma CorrSpan.map_def (F : C ⥤ D) {f g : Arrow C} (S : CorrSpan f g) :
    S.map F = ⟨F.mapArrow.obj S.apex, F.mapArrow.map S.leftLeg, F.mapArrow.map S.rightLeg⟩ :=
  rfl

/-- Mapping an arrow correspondence span along the identity functor `𝟭 C` leaves it unchanged. -/
@[simp, grind =]
lemma CorrSpan.map_id {f g : Arrow C} (S : CorrSpan f g) :
    S.map (𝟭 C) = S := by
  ext <;> rfl

/-- Mapping an arrow correspondence span along a composite functor `F ⋙ G` agrees with iterated
mapping. -/
@[simp, grind =]
lemma CorrSpan.map_comp (F : C ⥤ D) (G : D ⥤ E) {f g : Arrow C} (S : CorrSpan f g) :
    S.map (F ⋙ G) = (S.map F).map G := by
  ext <;> rfl

end CategoryTheory.Arrow

end ArrowCorrSpan

section ArrowCorrSpanClosure

namespace CategoryTheory.Arrow

open Category Limits

variable {C : Type*} [Category* C]

/-- If both the source square and the target square of a commutative square in `Arrow C` are
pullback squares in `C`, then the square in `Arrow C` is a pullback square. -/
theorem isPullback_of_levelwise {P X Y Z : Arrow C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hL : IsPullback fst.left snd.left f.left g.left)
    (hR : IsPullback fst.right snd.right f.right g.right) :
    IsPullback fst snd f g := by
  refine IsPullback.mk' (by ext <;> [exact hL.w; exact hR.w])
    (fun T φ φ' h₁ h₂ ↦ ?_) (fun T a b hab ↦ ?_)
  · ext
    · exact hL.hom_ext (congrArg Hom.left h₁) (congrArg Hom.left h₂)
    · exact hR.hom_ext (congrArg Hom.right h₁) (congrArg Hom.right h₂)
  · have habL : a.left ≫ f.left = b.left ≫ g.left := congrArg Hom.left hab
    have habR : a.right ≫ f.right = b.right ≫ g.right := congrArg Hom.right hab
    have hw : hL.lift a.left b.left habL ≫ P.hom = T.hom ≫ hR.lift a.right b.right habR := by
      refine hR.hom_ext ?_ ?_
      · simp only [assoc, IsPullback.lift_fst]
        rw [← Arrow.w fst, ← assoc, hL.lift_fst, Arrow.w a]
      · simp only [assoc, IsPullback.lift_snd]
        rw [← Arrow.w snd, ← assoc, hL.lift_snd, Arrow.w b]
    exact ⟨Arrow.homMk _ _ hw, by ext <;> simp, by ext <;> simp⟩

/-- Every pullback square in `Arrow C` projects to a pullback square on sources in `C`. -/
theorem isPullback_left_of_isPullback {P X Y Z : Arrow C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) :
    IsPullback fst.left snd.left f.left g.left := by
  refine IsPullback.mk' (congrArg Hom.left h.w)
    (fun T φ φ' h₁ h₂ ↦ ?_) (fun T a b hab ↦ ?_)
  · let u : Arrow.mk (𝟙 T) ⟶ P := Arrow.homMk φ (φ ≫ P.hom)
    let v : Arrow.mk (𝟙 T) ⟶ P := Arrow.homMk φ' (φ' ≫ P.hom)
    have hu₁ : u ≫ fst = v ≫ fst := by
      ext
      · exact h₁
      · simp only [u, v, comp_right, homMk_right, assoc]
        rw [← Arrow.w fst, ← assoc, h₁, assoc, Arrow.w fst]
    have hu₂ : u ≫ snd = v ≫ snd := by
      ext
      · exact h₂
      · simp only [u, v, comp_right, homMk_right, assoc]
        rw [← Arrow.w snd, ← assoc, h₂, assoc, Arrow.w snd]
    exact congrArg Hom.left (h.hom_ext hu₁ hu₂)
  · let ta : Arrow.mk (𝟙 T) ⟶ X := Arrow.homMk a (a ≫ X.hom)
    let tb : Arrow.mk (𝟙 T) ⟶ Y := Arrow.homMk b (b ≫ Y.hom)
    have htab : ta ≫ f = tb ≫ g := by
      ext
      · exact hab
      · simp only [ta, tb, comp_right, homMk_right, assoc]
        rw [← Arrow.w f, ← assoc, hab, assoc, Arrow.w g]
    exact ⟨(h.lift ta tb htab).left, congrArg Hom.left (h.lift_fst ta tb htab),
      congrArg Hom.left (h.lift_snd ta tb htab)⟩

/-- In a category `C` with an initial object, every pullback square in `Arrow C` projects to a
pullback square on targets in `C`. -/
theorem isPullback_right_of_isPullback [HasInitial C] {P X Y Z : Arrow C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) :
    IsPullback fst.right snd.right f.right g.right := by
  refine IsPullback.mk' (congrArg Hom.right h.w)
    (fun T φ φ' h₁ h₂ ↦ ?_) (fun T a b hab ↦ ?_)
  · let u : Arrow.mk (initial.to T) ⟶ P := Arrow.homMk (initial.to _) φ (initial.hom_ext _ _)
    let v : Arrow.mk (initial.to T) ⟶ P := Arrow.homMk (initial.to _) φ' (initial.hom_ext _ _)
    have hu₁ : u ≫ fst = v ≫ fst := by ext <;> [exact initial.hom_ext _ _; exact h₁]
    have hu₂ : u ≫ snd = v ≫ snd := by ext <;> [exact initial.hom_ext _ _; exact h₂]
    exact congrArg Hom.right (h.hom_ext hu₁ hu₂)
  · let ta : Arrow.mk (initial.to T) ⟶ X := Arrow.homMk (initial.to _) a (initial.hom_ext _ _)
    let tb : Arrow.mk (initial.to T) ⟶ Y := Arrow.homMk (initial.to _) b (initial.hom_ext _ _)
    have htab : ta ≫ f = tb ≫ g := by ext <;> [exact initial.hom_ext _ _; exact hab]
    exact ⟨(h.lift ta tb htab).right, congrArg Hom.right (h.lift_fst ta tb htab),
      congrArg Hom.right (h.lift_snd ta tb htab)⟩

/-- In a category `C` with an initial object, a square in `Arrow C` is a pullback square if and
only if both its source square and its target square are pullback squares in `C`. -/
theorem isPullback_iff_levelwise_of_hasInitial [HasInitial C] {P X Y Z : Arrow C}
    (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback fst snd f g ↔
      IsPullback fst.left snd.left f.left g.left ∧
        IsPullback fst.right snd.right f.right g.right :=
  ⟨fun h ↦ ⟨isPullback_left_of_isPullback h, isPullback_right_of_isPullback h⟩,
    fun ⟨hL, hR⟩ ↦ isPullback_of_levelwise hL hR⟩

/-- The identity arrow correspondence span on any `f : Arrow C` is restricted. -/
theorem CorrSpan.isRestricted_id (f : Arrow C) :
    (CorrSpan.id f).IsRestricted :=
  ⟨IsPullback.id_vert f.hom, inferInstanceAs (IsIso (𝟙 f.left))⟩

/-- If a morphism `α : g ⟶ f` in `Arrow C` is a cartesian square in `C`, then its backward arrow
correspondence span `CorrSpan.ofBackward α` is restricted. -/
theorem CorrSpan.isRestricted_ofBackward {f g : Arrow C} (α : g ⟶ f)
    (hα : IsPullback g.hom α.left α.right f.hom) :
    (CorrSpan.ofBackward α).IsRestricted :=
  ⟨hα, inferInstanceAs (IsIso (𝟙 g.left))⟩

/-- For any morphism `β : f ⟶ g` in `Arrow C`, the forward arrow correspondence span
`CorrSpan.ofForward β` is a pullback arrow span. -/
theorem CorrSpan.isPullbackLeft_ofForward {f g : Arrow C} (β : f ⟶ g) :
    (CorrSpan.ofForward β).IsPullbackLeft :=
  IsPullback.id_vert f.hom

/-- If the source component `β.left` of `β : f ⟶ g` is an isomorphism in `C`, then the forward
arrow correspondence span `CorrSpan.ofForward β` is restricted. -/
theorem CorrSpan.isRestricted_ofForward {f g : Arrow C} (β : f ⟶ g) [IsIso β.left] :
    (CorrSpan.ofForward β).IsRestricted :=
  ⟨CorrSpan.isPullbackLeft_ofForward β, inferInstanceAs (IsIso β.left)⟩

/-- Given an arrow correspondence span `S₁ : CorrSpan f₁ f₂`, a pullback arrow correspondence span
`S₂ : CorrSpan f₂ f₃`, and morphisms `p : h ⟶ S₁.apex`, `q : h ⟶ S₂.apex` in `Arrow C` whose
source square `(p.left, q.left, S₁.rightLeg.left, S₂.leftLeg.left)` and target square
`(p.right, q.right, S₁.rightLeg.right, S₂.leftLeg.right)` are cartesian in `C`, the induced square
`p : h ⟶ S₁.apex` is cartesian in `C`. -/
theorem CorrSpan.isPullback_apex_paste {f₁ f₂ f₃ : Arrow C}
    {S₁ : CorrSpan f₁ f₂} {S₂ : CorrSpan f₂ f₃}
    (hS₂ : S₂.IsPullbackLeft)
    {h : Arrow C} {p : h ⟶ S₁.apex} {q : h ⟶ S₂.apex}
    (hL : IsPullback p.left q.left S₁.rightLeg.left S₂.leftLeg.left)
    (hR : IsPullback p.right q.right S₁.rightLeg.right S₂.leftLeg.right) :
    IsPullback h.hom p.left p.right S₁.apex.hom := by
  refine IsPullback.mk' (Arrow.w p).symm
    (fun T φ φ' h₁ h₂ ↦ ?_) (fun T u v huv ↦ ?_)
  · refine hL.hom_ext h₂ (hS₂.hom_ext ?_ ?_)
    · simp only [assoc]
      rw [Arrow.w q, reassoc_of% h₁]
    · simp only [assoc]
      rw [← hL.w, reassoc_of% h₂, hL.w]
  · have hw : (u ≫ q.right) ≫ S₂.leftLeg.right = (v ≫ S₁.rightLeg.left) ≫ f₂.hom := by
      simp only [assoc]
      rw [← hR.w, reassoc_of% huv, ← Arrow.w S₁.rightLeg]
    let w := hS₂.lift (u ≫ q.right) (v ≫ S₁.rightLeg.left) hw
    have hvw : v ≫ S₁.rightLeg.left = w ≫ S₂.leftLeg.left :=
      (hS₂.lift_snd (u ≫ q.right) (v ≫ S₁.rightLeg.left) hw).symm
    refine ⟨hL.lift v w hvw, ?_, hL.lift_fst v w hvw⟩
    refine hR.hom_ext ?_ ?_
    · rw [assoc, ← Arrow.w p, ← assoc, hL.lift_fst, huv]
    · rw [assoc, ← Arrow.w q, ← assoc, hL.lift_snd]
      exact hS₂.lift_fst (u ≫ q.right) (v ≫ S₁.rightLeg.left) hw

/-- Pasting two pullback arrow correspondence spans along a levelwise pullback square in `Arrow C`
produces a pullback arrow correspondence span. -/
theorem CorrSpan.isPullbackLeft_paste {f₁ f₂ f₃ : Arrow C}
    {S₁ : CorrSpan f₁ f₂} {S₂ : CorrSpan f₂ f₃}
    (hS₁ : S₁.IsPullbackLeft) (hS₂ : S₂.IsPullbackLeft)
    {h : Arrow C} {p : h ⟶ S₁.apex} {q : h ⟶ S₂.apex}
    (hL : IsPullback p.left q.left S₁.rightLeg.left S₂.leftLeg.left)
    (hR : IsPullback p.right q.right S₁.rightLeg.right S₂.leftLeg.right) :
    (S₁.paste S₂ p q).IsPullbackLeft :=
  (CorrSpan.isPullback_apex_paste hS₂ hL hR).paste_vert hS₁

/-- Pasting two restricted arrow correspondence spans along a levelwise pullback square in
`Arrow C` produces a restricted arrow correspondence span. -/
theorem CorrSpan.isRestricted_paste {f₁ f₂ f₃ : Arrow C}
    {S₁ : CorrSpan f₁ f₂} {S₂ : CorrSpan f₂ f₃}
    (hS₁ : S₁.IsRestricted) (hS₂ : S₂.IsRestricted)
    {h : Arrow C} {p : h ⟶ S₁.apex} {q : h ⟶ S₂.apex}
    (hL : IsPullback p.left q.left S₁.rightLeg.left S₂.leftLeg.left)
    (hR : IsPullback p.right q.right S₁.rightLeg.right S₂.leftLeg.right) :
    (S₁.paste S₂ p q).IsRestricted := by
  refine ⟨CorrSpan.isPullbackLeft_paste hS₁.1 hS₂.1 hL hR, ?_⟩
  have hIso₁ : IsIso S₁.rightLeg.left := hS₁.2
  have hIso₂ : IsIso S₂.rightLeg.left := hS₂.2
  have hIsoq : IsIso q.left := IsPullback.isIso_snd_of_isIso hL
  exact IsIso.comp_isIso' hIsoq hIso₂

/-- Binary Cartesian products in `C` preserve pullback squares componentwise. -/
theorem isPullback_prod_map {P₁ X₁ Y₁ Z₁ P₂ X₂ Y₂ Z₂ : C}
    {fst₁ : P₁ ⟶ X₁} {snd₁ : P₁ ⟶ Y₁} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁}
    {fst₂ : P₂ ⟶ X₂} {snd₂ : P₂ ⟶ Y₂} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}
    [HasBinaryProduct P₁ P₂] [HasBinaryProduct X₁ X₂]
    [HasBinaryProduct Y₁ Y₂] [HasBinaryProduct Z₁ Z₂]
    (h₁ : IsPullback fst₁ snd₁ f₁ g₁) (h₂ : IsPullback fst₂ snd₂ f₂ g₂) :
    IsPullback (Limits.prod.map fst₁ fst₂) (Limits.prod.map snd₁ snd₂)
      (Limits.prod.map f₁ f₂) (Limits.prod.map g₁ g₂) := by
  refine IsPullback.mk' (by ext <;> simp [h₁.w, h₂.w])
    (fun T φ φ' hfst hsnd ↦ ?_) (fun T a b hab ↦ ?_)
  · ext
    · exact h₁.hom_ext (by simpa using hfst =≫ Limits.prod.fst)
        (by simpa using hsnd =≫ Limits.prod.fst)
    · exact h₂.hom_ext (by simpa using hfst =≫ Limits.prod.snd)
        (by simpa using hsnd =≫ Limits.prod.snd)
  · refine ⟨Limits.prod.lift
        (h₁.lift (a ≫ Limits.prod.fst) (b ≫ Limits.prod.fst)
          (by simpa using hab =≫ Limits.prod.fst))
        (h₂.lift (a ≫ Limits.prod.snd) (b ≫ Limits.prod.snd)
          (by simpa using hab =≫ Limits.prod.snd)),
      by ext <;> simp, by ext <;> simp⟩

/-- The binary Cartesian product of two pullback arrow correspondence spans is a pullback arrow
correspondence span. -/
theorem CorrSpan.isPullbackLeft_prod {f₁ g₁ f₂ g₂ : Arrow C}
    {S₁ : CorrSpan f₁ g₁} {S₂ : CorrSpan f₂ g₂}
    [HasBinaryProduct f₁.left f₂.left] [HasBinaryProduct f₁.right f₂.right]
    [HasBinaryProduct g₁.left g₂.left] [HasBinaryProduct g₁.right g₂.right]
    [HasBinaryProduct S₁.apex.left S₂.apex.left]
    [HasBinaryProduct S₁.apex.right S₂.apex.right]
    (hS₁ : S₁.IsPullbackLeft) (hS₂ : S₂.IsPullbackLeft) :
    (S₁.prod S₂).IsPullbackLeft :=
  isPullback_prod_map hS₁ hS₂

/-- The binary Cartesian product of two restricted arrow correspondence spans is a restricted
arrow correspondence span. -/
theorem CorrSpan.isRestricted_prod {f₁ g₁ f₂ g₂ : Arrow C}
    {S₁ : CorrSpan f₁ g₁} {S₂ : CorrSpan f₂ g₂}
    [HasBinaryProduct f₁.left f₂.left] [HasBinaryProduct f₁.right f₂.right]
    [HasBinaryProduct g₁.left g₂.left] [HasBinaryProduct g₁.right g₂.right]
    [HasBinaryProduct S₁.apex.left S₂.apex.left]
    [HasBinaryProduct S₁.apex.right S₂.apex.right]
    (hS₁ : S₁.IsRestricted) (hS₂ : S₂.IsRestricted) :
    (S₁.prod S₂).IsRestricted := by
  refine ⟨CorrSpan.isPullbackLeft_prod hS₁.1 hS₂.1, ?_⟩
  have : IsIso S₁.rightLeg.left := hS₁.2
  have : IsIso S₂.rightLeg.left := hS₂.2
  exact inferInstanceAs (IsIso (Limits.prod.map S₁.rightLeg.left S₂.rightLeg.left))

end CategoryTheory.Arrow

end ArrowCorrSpanClosure

section CorrSpanSeparationWitnesses

namespace CategoryTheory.Arrow.CorrSpan

open Category ConcreteCategory Limits

private def unitToBoolFalse : Unit ⟶ Bool := ↾Function.const Unit false

private def boolToBoolProdFalse : Bool ⟶ Bool × Bool := ↾fun b ↦ (b, false)

private lemma not_isIso_unitToBoolFalse : ¬ IsIso unitToBoolFalse := by
  rw [isIso_iff_bijective]
  intro h
  obtain ⟨u, hu⟩ := h.2 true
  exact Bool.false_ne_true hu

private lemma not_isIso_boolToBoolProdFalse : ¬ IsIso boolToBoolProdFalse := by
  rw [isIso_iff_bijective]
  intro h
  obtain ⟨b, hb⟩ := h.2 (false, true)
  exact Bool.false_ne_true (congrArg _root_.Prod.snd hb : false = true)

/-- In `Type 0`, the forward arrow correspondence span from `Arrow.mk (𝟙 Unit)` to
`Arrow.mk (𝟙 Bool)` along `(Function.const Unit false, Function.const Unit false)` is a pullback
arrow span. -/
theorem isPullbackLeft_forward_id_unit_bool :
    (ofForward
      (Arrow.homMk' (↾Function.const Unit false) (↾Function.const Unit false) rfl :
        Arrow.mk (𝟙 Unit) ⟶ Arrow.mk (𝟙 Bool))).IsPullbackLeft :=
  isPullbackLeft_ofForward _

/-- In `Type 0`, the forward arrow correspondence span from `Arrow.mk (𝟙 Unit)` to
`Arrow.mk (𝟙 Bool)` along `(Function.const Unit false, Function.const Unit false)` is not a
restricted arrow correspondence span. -/
theorem not_isRestricted_forward_id_unit_bool :
    ¬ (ofForward
      (Arrow.homMk' (↾Function.const Unit false) (↾Function.const Unit false) rfl :
        Arrow.mk (𝟙 Unit) ⟶ Arrow.mk (𝟙 Bool))).IsRestricted := by
  simp only [isRestricted_iff, ofForward_rightLeg, homMk'_left]
  intro h
  exact not_isIso_unitToBoolFalse h.2

/-- In `Type 0`, the backward arrow correspondence span from the surjection
`Arrow.mk (↾Function.const Bool ())` to `Arrow.mk (𝟙 Unit)` along
`(Function.const Unit false, 𝟙 Unit)` has an isomorphism as its upper-right source morphism. -/
theorem isIso_rightLeg_left_backward_proj_bool_unit :
    IsIso (ofBackward
      (Arrow.homMk' (↾Function.const Unit false) (𝟙 Unit) rfl :
        Arrow.mk (𝟙 Unit) ⟶ Arrow.mk (↾Function.const Bool ()))).rightLeg.left :=
  inferInstanceAs (IsIso (𝟙 Unit))

/-- In `Type 0`, the backward arrow correspondence span from the surjection
`Arrow.mk (↾Function.const Bool ())` to `Arrow.mk (𝟙 Unit)` along
`(Function.const Unit false, 𝟙 Unit)` is not a pullback arrow span. -/
theorem not_isPullbackLeft_backward_proj_bool_unit :
    ¬ (ofBackward
      (Arrow.homMk' (↾Function.const Unit false) (𝟙 Unit) rfl :
        Arrow.mk (𝟙 Unit) ⟶ Arrow.mk (↾Function.const Bool ()))).IsPullbackLeft := by
  simp only [isPullbackLeft_iff, mk_hom, ofBackward_leftLeg, homMk'_left, homMk'_right]
  intro hpb
  let b : Unit ⟶ Bool := ↾Function.const Unit true
  have hlift := hpb.lift_snd (𝟙 Unit) b rfl
  exact Bool.false_ne_true (ConcreteCategory.congr_hom hlift () : false = true)

/-- In `Type 0`, the forward arrow correspondence span from `Arrow.mk (𝟙 Bool)` to
`Arrow.mk (𝟙 (Bool × Bool))` along `b ↦ (b, false)` is a pullback arrow span on nontrivial
carriers. -/
theorem isPullbackLeft_forward_id_bool_prod :
    (ofForward
      (Arrow.homMk' (↾fun b : Bool ↦ (b, false)) (↾fun b : Bool ↦ (b, false)) rfl :
        Arrow.mk (𝟙 Bool) ⟶ Arrow.mk (𝟙 (Bool × Bool)))).IsPullbackLeft :=
  isPullbackLeft_ofForward _

/-- In `Type 0`, the forward arrow correspondence span from `Arrow.mk (𝟙 Bool)` to
`Arrow.mk (𝟙 (Bool × Bool))` along `b ↦ (b, false)` is not a restricted arrow correspondence
span. -/
theorem not_isRestricted_forward_id_bool_prod :
    ¬ (ofForward
      (Arrow.homMk' (↾fun b : Bool ↦ (b, false)) (↾fun b : Bool ↦ (b, false)) rfl :
        Arrow.mk (𝟙 Bool) ⟶ Arrow.mk (𝟙 (Bool × Bool)))).IsRestricted := by
  simp only [isRestricted_iff, ofForward_rightLeg, homMk'_left]
  intro h
  exact not_isIso_boolToBoolProdFalse h.2

/-- In `Type 0`, the backward arrow correspondence span from
`Arrow.mk (↾_root_.Prod.fst : (Bool × Bool : Type 0) ⟶ Bool)` to `Arrow.mk (𝟙 Bool)` along
`(b ↦ (b, false), 𝟙 Bool)` has an isomorphism as its upper-right source morphism. -/
theorem isIso_rightLeg_left_backward_fst_bool_prod :
    IsIso (ofBackward
      (Arrow.homMk' (↾fun b : Bool ↦ (b, false)) (𝟙 Bool) rfl :
        Arrow.mk (𝟙 Bool) ⟶
          Arrow.mk (↾_root_.Prod.fst : (Bool × Bool : Type 0) ⟶ Bool))).rightLeg.left :=
  inferInstanceAs (IsIso (𝟙 Bool))

/-- In `Type 0`, the backward arrow correspondence span from
`Arrow.mk (↾_root_.Prod.fst : (Bool × Bool : Type 0) ⟶ Bool)` to `Arrow.mk (𝟙 Bool)` along
`(b ↦ (b, false), 𝟙 Bool)` is not a pullback arrow span. -/
theorem not_isPullbackLeft_backward_fst_bool_prod :
    ¬ (ofBackward
      (Arrow.homMk' (↾fun b : Bool ↦ (b, false)) (𝟙 Bool) rfl :
        Arrow.mk (𝟙 Bool) ⟶
          Arrow.mk (↾_root_.Prod.fst : (Bool × Bool : Type 0) ⟶ Bool))).IsPullbackLeft := by
  simp only [isPullbackLeft_iff, mk_hom, ofBackward_leftLeg, homMk'_left, homMk'_right]
  intro hpb
  let b : Bool ⟶ Bool × Bool := ↾fun x ↦ (x, true)
  have hlift := hpb.lift_snd (𝟙 Bool) b rfl
  have heq : (hpb.lift (𝟙 Bool) b rfl false, false) = (false, true) :=
    ConcreteCategory.congr_hom hlift false
  exact Bool.false_ne_true (congrArg _root_.Prod.snd heq)

/-- Non-vacuity witness for `CategoryTheory.Arrow.CorrSpan.IsPullbackLeft` on `[Nontrivial]`
arrows in `Type 0`. -/
theorem exists_isPullbackLeft :
    ∃ f g : Arrow (Type 0),
      Nontrivial f.left ∧ Nontrivial f.right ∧ Nontrivial g.left ∧ Nontrivial g.right ∧
        ∃ S : CorrSpan f g, S.IsPullbackLeft :=
  ⟨Arrow.mk (𝟙 Bool), Arrow.mk (𝟙 Bool),
    inferInstanceAs (Nontrivial Bool), inferInstanceAs (Nontrivial Bool),
    inferInstanceAs (Nontrivial Bool), inferInstanceAs (Nontrivial Bool),
    id (Arrow.mk (𝟙 Bool)), (isRestricted_id (Arrow.mk (𝟙 Bool))).isPullbackLeft⟩

/-- Non-tautology witness for `CategoryTheory.Arrow.CorrSpan.IsPullbackLeft` on `[Nontrivial]`
arrows in `Type 0` (witnessed by a span whose upper-right source morphism is an isomorphism). -/
theorem exists_not_isPullbackLeft :
    ∃ f g : Arrow (Type 0),
      Nontrivial f.left ∧ Nontrivial f.right ∧ Nontrivial g.left ∧ Nontrivial g.right ∧
        ∃ S : CorrSpan f g, IsIso S.rightLeg.left ∧ ¬ S.IsPullbackLeft :=
  ⟨Arrow.mk (↾_root_.Prod.fst : (Bool × Bool : Type 0) ⟶ Bool), Arrow.mk (𝟙 Bool),
    inferInstanceAs (Nontrivial (Bool × Bool)), inferInstanceAs (Nontrivial Bool),
    inferInstanceAs (Nontrivial Bool), inferInstanceAs (Nontrivial Bool),
    ofBackward (Arrow.homMk' boolToBoolProdFalse (𝟙 Bool) rfl),
    isIso_rightLeg_left_backward_fst_bool_prod,
    not_isPullbackLeft_backward_fst_bool_prod⟩

/-- Non-vacuity witness for `CategoryTheory.Arrow.CorrSpan.IsRestricted` on `[Nontrivial]` arrows
in `Type 0`. -/
theorem exists_isRestricted :
    ∃ f g : Arrow (Type 0),
      Nontrivial f.left ∧ Nontrivial f.right ∧ Nontrivial g.left ∧ Nontrivial g.right ∧
        ∃ S : CorrSpan f g, S.IsRestricted :=
  ⟨Arrow.mk (𝟙 Bool), Arrow.mk (𝟙 Bool),
    inferInstanceAs (Nontrivial Bool), inferInstanceAs (Nontrivial Bool),
    inferInstanceAs (Nontrivial Bool), inferInstanceAs (Nontrivial Bool),
    id (Arrow.mk (𝟙 Bool)), isRestricted_id (Arrow.mk (𝟙 Bool))⟩

/-- Non-tautology witness for `CategoryTheory.Arrow.CorrSpan.IsRestricted` on `[Nontrivial]`
arrows in `Type 0` (witnessed by a pullback arrow correspondence span that is not restricted). -/
theorem exists_not_isRestricted :
    ∃ f g : Arrow (Type 0),
      Nontrivial f.left ∧ Nontrivial f.right ∧ Nontrivial g.left ∧ Nontrivial g.right ∧
        ∃ S : CorrSpan f g, S.IsPullbackLeft ∧ ¬ S.IsRestricted :=
  ⟨Arrow.mk (𝟙 Bool), Arrow.mk (𝟙 (Bool × Bool)),
    inferInstanceAs (Nontrivial Bool), inferInstanceAs (Nontrivial Bool),
    inferInstanceAs (Nontrivial (Bool × Bool)), inferInstanceAs (Nontrivial (Bool × Bool)),
    ofForward (Arrow.homMk' boolToBoolProdFalse boolToBoolProdFalse rfl),
    isPullbackLeft_forward_id_bool_prod,
    not_isRestricted_forward_id_bool_prod⟩

end CategoryTheory.Arrow.CorrSpan

end CorrSpanSeparationWitnesses
