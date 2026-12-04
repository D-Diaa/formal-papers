module

public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Adjunction.Reflective

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Presentable.Retracts
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.Basic.Finite.Defs
import Mathlib.Logic.Equiv.Basic

/-!
# Kappa-Presentability Extensions, Orthogonality Classes, and Small-Object Reflection

We develop the Adámek–Rosický theory of `κ`-presentable objects and orthogonality reflection
on top of Mathlib's `IsCardinalPresentable` and `IsFinitelyPresentable`:
1. Regular-cardinal monotonicity (`CategoryTheory.isCardinalPresentable_mono`,
   `CategoryTheory.isCardinalPresentable_of_isFinitelyPresentable`), `κ`-presentability of
   pushouts (`CategoryTheory.isCardinalPresentable_pushout`), closure under idempotent
   splittings (`CategoryTheory.isCardinalPresentable_of_idempotent_splitting`,
   `CategoryTheory.isFinitelyPresentable_of_idempotent_splitting`), and reflection of
   `κ`-presentability by fully faithful `κ`-accessible functors
   (`CategoryTheory.isCardinalPresentable_of_fullyFaithful_isCardinalAccessible`).
2. Orthogonality (`CategoryTheory.IsOrthogonalTo`, `CategoryTheory.IsOrthogonalToFamily`,
   `CategoryTheory.orthogonalClass`), closure under isomorphisms, retracts, and arbitrary limits,
   and the codiagonal characterization (`CategoryTheory.codiagHom`,
   `CategoryTheory.isOrthogonalTo_iff_exists_and_codiag`).
3. The countable Adámek–Rosický transfinite pushout chain reflection onto orthogonality classes
   defined by morphisms between finitely presentable objects
   (`CategoryTheory.orthogReflector`, `CategoryTheory.orthogReflectorAdj`,
   `CategoryTheory.smallObject_finiteOrthogonality_reflection`).
4. Concrete examples in `Type`.
-/

public section

universe w v' v u' u

namespace CategoryTheory

open CategoryTheory Limits Opposite Cardinal

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-! ## Section 1: Kappa-Presentability Monotonicity, Pushouts, Idempotents, and Reflection -/

section PresentabilityExtensions

/-- Monotonicity of `κ`-presentability in the regular cardinal `κ`: if `κ ≤ κ'`, then every
`κ`-presentable object is `κ'`-presentable. -/
theorem isCardinalPresentable_mono
    {C : Type u} [Category.{v} C] {X : C} (κ κ' : Cardinal.{w})
    [Fact κ.IsRegular] [Fact κ'.IsRegular] (hκ : κ ≤ κ')
    (hX : IsCardinalPresentable.{w} X κ) :
    IsCardinalPresentable.{w} X κ' := by
  have : IsCardinalPresentable.{w} X κ := hX
  exact isCardinalPresentable_of_le X hκ

/-- Every finitely presentable object is `κ`-presentable for every regular cardinal `κ`. -/
theorem isCardinalPresentable_of_isFinitelyPresentable
    {C : Type u} [Category.{v} C] {X : C} (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hX : IsFinitelyPresentable.{w} X) :
    IsCardinalPresentable.{w} X κ :=
  isCardinalPresentable_mono ℵ₀ κ (Cardinal.IsRegular.aleph0_le Fact.out) hX

/-- The vertex of a colimiting pushout cocone of `κ`-presentable objects in a locally `w`-small
category is `κ`-presentable for every regular cardinal `κ`. -/
theorem isCardinalPresentable_of_isColimit_pushout
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z} {c : PushoutCocone f g} (hc : IsColimit c)
    (hX : IsCardinalPresentable.{w} X κ) (hY : IsCardinalPresentable.{w} Y κ)
    (hZ : IsCardinalPresentable.{w} Z κ) :
    IsCardinalPresentable.{w} c.pt κ := by
  have hlt0 : HasCardinalLT (Arrow WalkingSpan) Cardinal.aleph0.{w} := by
    simp only [hasCardinalLT_aleph0_iff]
    infer_instance
  have hlt : HasCardinalLT (Arrow WalkingSpan) κ :=
    hlt0.of_le (Cardinal.IsRegular.aleph0_le Fact.out)
  have hD : ∀ k : WalkingSpan, IsCardinalPresentable.{w} ((span f g).obj k) κ := by
    rintro (_ | _ | _)
    · exact hX
    · exact hY
    · exact hZ
  exact isCardinalPresentable_of_isColimit c hc κ hlt

/-- The pushout of two morphisms among `κ`-presentable objects in a locally `w`-small category is
`κ`-presentable for every regular cardinal `κ`. -/
theorem isCardinalPresentable_pushout
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) [HasPushout f g]
    (hX : IsCardinalPresentable.{w} X κ) (hY : IsCardinalPresentable.{w} Y κ)
    (hZ : IsCardinalPresentable.{w} Z κ) :
    IsCardinalPresentable.{w} (pushout f g) κ :=
  isCardinalPresentable_of_isColimit_pushout κ (colimit.isColimit (span f g)) hX hY hZ

/-- If an idempotent `e : X ⟶ X` splits through `Y` via `i : Y ⟶ X` and `r : X ⟶ Y` with
`i ≫ r = 𝟙 Y` and `r ≫ i = e`, then `Y` is `κ`-presentable whenever `X` is. -/
theorem isCardinalPresentable_of_idempotent_splitting
    {C : Type u} [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    {X Y : C} (e : X ⟶ X) (_he : e ≫ e = e)
    (i : Y ⟶ X) (r : X ⟶ Y) (hir : i ≫ r = 𝟙 Y) (_hri : r ≫ i = e)
    (hX : IsCardinalPresentable.{w} X κ) :
    IsCardinalPresentable.{w} Y κ := by
  have : IsCardinalPresentable.{w} X κ := hX
  exact Retract.isCardinalPresentable ⟨i, r, hir⟩ κ

/-- If an idempotent `e : X ⟶ X` splits through `Y` via `i : Y ⟶ X` and `r : X ⟶ Y` with
`i ≫ r = 𝟙 Y` and `r ≫ i = e`, then `Y` is finitely presentable whenever `X` is. -/
theorem isFinitelyPresentable_of_idempotent_splitting
    {C : Type u} [Category.{v} C] {X Y : C} (e : X ⟶ X) (he : e ≫ e = e)
    (i : Y ⟶ X) (r : X ⟶ Y) (hir : i ≫ r = 𝟙 Y) (hri : r ≫ i = e)
    (hX : IsFinitelyPresentable.{w} X) :
    IsFinitelyPresentable.{w} Y :=
  isCardinalPresentable_of_idempotent_splitting ℵ₀ e he i r hir hri hX

/-- Fully faithful `κ`-accessible functors reflect `κ`-presentable objects. -/
theorem isCardinalPresentable_of_fullyFaithful_isCardinalAccessible
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (G : D ⥤ C) [G.Full] [G.Faithful] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [G.IsCardinalAccessible.{w} κ]
    {Y : D} (hGY : IsCardinalPresentable.{w} (G.obj Y) κ) :
    IsCardinalPresentable.{w} Y κ := by
  have : IsCardinalPresentable.{w} (G.obj Y) κ := hGY
  refine IsCardinalPresentable.mk fun J _ _ F c hc ↦ ?_
  have := G.preservesColimitsOfShape_of_isCardinalAccessible κ J
  have hcG : IsColimit (G.mapCocone c) := isColimitOfPreserves G hc
  refine ⟨fun f ↦ ?_, fun j f₁ f₂ hf ↦ ?_⟩
  · obtain ⟨k, q, hq⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcG (G.map f)
    refine ⟨k, G.preimage q, G.map_injective ?_⟩
    simpa using hq
  · have hfG : G.map f₁ ≫ (G.mapCocone c).ι.app j = G.map f₂ ≫ (G.mapCocone c).ι.app j := by
      simpa using congrArg G.map hf
    obtain ⟨k, u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hcG
      (G.map f₁) (G.map f₂) hfG
    refine ⟨k, u, G.map_injective ?_⟩
    simpa using hu

end PresentabilityExtensions

/-! ## Section 2: Orthogonality Classes and Codiagonal Characterization -/

section Orthogonality

/-- An object `X : C` is orthogonal to a morphism `f : A ⟶ B` if precomposition with `f` gives
a bijection `(B ⟶ X) → (A ⟶ X)`. -/
@[expose]
def IsOrthogonalTo {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B) (X : C) : Prop :=
  Function.Bijective (fun g : B ⟶ X ↦ f ≫ g)

/-- Unapplied definitional equality for `IsOrthogonalTo`. -/
theorem isOrthogonalTo_def {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B) (X : C) :
    IsOrthogonalTo f X = Function.Bijective (fun g : B ⟶ X ↦ f ≫ g) :=
  rfl

/-- `X` is orthogonal to `f : A ⟶ B` if and only if every `u : A ⟶ X` admits a unique extension
`v : B ⟶ X` with `f ≫ v = u`. -/
theorem isOrthogonalTo_iff {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B) (X : C) :
    IsOrthogonalTo f X ↔ ∀ u : A ⟶ X, ∃! v : B ⟶ X, f ≫ v = u :=
  Function.bijective_iff_existsUnique _

/-- Explicit injectivity and surjectivity breakdown for `IsOrthogonalTo`. -/
theorem isOrthogonalTo_iff_inj_surj {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B) (X : C) :
    IsOrthogonalTo f X ↔
      (∀ v₁ v₂ : B ⟶ X, f ≫ v₁ = f ≫ v₂ → v₁ = v₂) ∧
      (∀ u : A ⟶ X, ∃ v : B ⟶ X, f ≫ v = u) :=
  Iff.rfl

/-- An object `X : C` is orthogonal to a family of morphisms `S : I → Arrow C` if `X` is orthogonal
to `(S i).hom` for every `i : I`. -/
@[expose]
def IsOrthogonalToFamily {C : Type u} [Category.{v} C]
    {I : Type w} (S : I → Arrow C) (X : C) : Prop :=
  ∀ i, IsOrthogonalTo (S i).hom X

/-- Unapplied definitional equality for `IsOrthogonalToFamily`. -/
theorem isOrthogonalToFamily_def {C : Type u} [Category.{v} C]
    {I : Type w} (S : I → Arrow C) (X : C) :
    IsOrthogonalToFamily S X = ∀ i, IsOrthogonalTo (S i).hom X :=
  rfl

/-- Applied characterization of `IsOrthogonalToFamily`. -/
theorem isOrthogonalToFamily_iff {C : Type u} [Category.{v} C]
    {I : Type w} (S : I → Arrow C) (X : C) :
    IsOrthogonalToFamily S X ↔ ∀ i, IsOrthogonalTo (S i).hom X :=
  Iff.rfl

/-- The orthogonality class `S^⊥` as an `ObjectProperty C`. -/
@[expose]
def orthogonalClass {C : Type u} [Category.{v} C]
    {I : Type w} (S : I → Arrow C) : ObjectProperty C :=
  fun X ↦ IsOrthogonalToFamily S X

/-- Membership characterization for `orthogonalClass S`. -/
@[simp]
theorem orthogonalClass_iff {C : Type u} [Category.{v} C]
    {I : Type w} (S : I → Arrow C) (X : C) :
    orthogonalClass S X ↔ IsOrthogonalToFamily S X :=
  Iff.rfl

/-- Orthogonality to a morphism `f` is invariant under isomorphism of the target object. -/
theorem isOrthogonalTo_iff_of_iso {C : Type u} [Category.{v} C]
    {A B X Y : C} (f : A ⟶ B) (e : X ≅ Y) :
    IsOrthogonalTo f X ↔ IsOrthogonalTo f Y := by
  simp only [isOrthogonalTo_iff]
  constructor
  · intro hX u
    obtain ⟨v, hv, huniq⟩ := hX (u ≫ e.inv)
    refine ⟨v ≫ e.hom, by simp [reassoc_of% hv], fun w hw ↦ ?_⟩
    have hw' : w ≫ e.inv = v := huniq (w ≫ e.inv) (by simp [reassoc_of% hw])
    calc
      w = (w ≫ e.inv) ≫ e.hom := by simp
      _ = v ≫ e.hom := by rw [hw']
  · intro hY u
    obtain ⟨v, hv, huniq⟩ := hY (u ≫ e.hom)
    refine ⟨v ≫ e.inv, by simp [reassoc_of% hv], fun w hw ↦ ?_⟩
    have hw' : w ≫ e.hom = v := huniq (w ≫ e.hom) (by simp [reassoc_of% hw])
    calc
      w = (w ≫ e.hom) ≫ e.inv := by simp
      _ = v ≫ e.inv := by rw [hw']

/-- Orthogonality to a morphism `f` is closed under retracts. -/
theorem isOrthogonalTo_of_retract {C : Type u} [Category.{v} C]
    {A B X Y : C} {f : A ⟶ B} (h : Retract Y X) (hX : IsOrthogonalTo f X) :
    IsOrthogonalTo f Y := by
  refine ⟨fun v₁ v₂ hv ↦ ?_, fun u ↦ ?_⟩
  · have h12 : v₁ ≫ h.i = v₂ ≫ h.i :=
      hX.1 (by simpa only [← Category.assoc] using congrArg (· ≫ h.i) hv)
    calc
      v₁ = v₁ ≫ h.i ≫ h.r := by simp
      _ = (v₁ ≫ h.i) ≫ h.r := by rw [Category.assoc]
      _ = (v₂ ≫ h.i) ≫ h.r := by rw [h12]
      _ = v₂ := by simp
  · obtain ⟨w, hw⟩ := hX.2 (u ≫ h.i)
    dsimp at hw
    refine ⟨w ≫ h.r, ?_⟩
    calc
      f ≫ w ≫ h.r = (f ≫ w) ≫ h.r := by rw [Category.assoc]
      _ = (u ≫ h.i) ≫ h.r := by rw [hw]
      _ = u := by simp

/-- Orthogonality to `f` is closed under arbitrary limits. -/
theorem isOrthogonalTo_of_isLimit {C : Type u} [Category.{v} C]
    {A B : C} {f : A ⟶ B} {K : Type u'} [Category.{v'} K]
    {D : K ⥤ C} {c : Cone D} (hc : IsLimit c)
    (hD : ∀ k, IsOrthogonalTo f (D.obj k)) :
    IsOrthogonalTo f c.pt := by
  refine ⟨fun v₁ v₂ hv ↦ hc.hom_ext fun k ↦ (hD k).1 ?_, fun u ↦ ?_⟩
  · simpa only [← Category.assoc] using congrArg (· ≫ c.π.app k) hv
  · have hex : ∀ k, ∃ v : B ⟶ D.obj k, f ≫ v = u ≫ c.π.app k :=
      fun k ↦ (hD k).2 (u ≫ c.π.app k)
    choose v hv_fac using hex
    let s : Cone D :=
      { pt := B
        π :=
          { app := v
            naturality := fun {k₁ k₂} φ ↦ by
              simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
              apply (hD k₂).1
              dsimp
              calc
                f ≫ v k₂ = u ≫ c.π.app k₂ := hv_fac k₂
                _ = (u ≫ c.π.app k₁) ≫ D.map φ := by simp
                _ = (f ≫ v k₁) ≫ D.map φ := by rw [hv_fac k₁]
                _ = f ≫ v k₁ ≫ D.map φ := Category.assoc _ _ _ } }
    refine ⟨hc.lift s, hc.hom_ext fun k ↦ ?_⟩
    dsimp
    calc
      (f ≫ hc.lift s) ≫ c.π.app k = f ≫ (hc.lift s ≫ c.π.app k) := Category.assoc _ _ _
      _ = f ≫ v k := by rw [hc.fac s k]
      _ = u ≫ c.π.app k := hv_fac k

/-- Orthogonality is closed under products. -/
theorem isOrthogonalTo_product {C : Type u} [Category.{v} C]
    {A B : C} {f : A ⟶ B} {ι : Type w} {X : ι → C} [HasProduct X]
    (hX : ∀ i, IsOrthogonalTo f (X i)) :
    IsOrthogonalTo f (∏ᶜ X) :=
  isOrthogonalTo_of_isLimit (limit.isLimit (Discrete.functor X)) (fun ⟨i⟩ ↦ hX i)

/-- Orthogonality is closed under equalizers. -/
theorem isOrthogonalTo_equalizer {C : Type u} [Category.{v} C]
    {A B X Y : C} {f : A ⟶ B} (g₁ g₂ : X ⟶ Y) [HasEqualizer g₁ g₂]
    (hX : IsOrthogonalTo f X) (hY : IsOrthogonalTo f Y) :
    IsOrthogonalTo f (equalizer g₁ g₂) := by
  refine isOrthogonalTo_of_isLimit (limit.isLimit (parallelPair g₁ g₂)) ?_
  rintro (_ | _)
  · exact hX
  · exact hY

/-- Orthogonality classes are closed under isomorphisms, retracts, and limits. -/
theorem orthogonalClass_closed_iso_retract_limits {C : Type u} [Category.{v} C]
    {I : Type w} (S : I → Arrow C) :
    (∀ {X Y : C}, (X ≅ Y) → orthogonalClass S X → orthogonalClass S Y) ∧
    (∀ {X Y : C}, Retract Y X → orthogonalClass S X → orthogonalClass S Y) ∧
    (∀ {K : Type u'} [Category.{v'} K] (D : K ⥤ C) (c : Cone D), IsLimit c →
      (∀ k, orthogonalClass S (D.obj k)) → orthogonalClass S c.pt) :=
  ⟨fun e hX i ↦ (isOrthogonalTo_iff_of_iso (S i).hom e).mp (hX i),
   fun h hX i ↦ isOrthogonalTo_of_retract h (hX i),
   fun _ _ hc hD i ↦ isOrthogonalTo_of_isLimit hc (fun k ↦ hD k i)⟩

/-- Codiagonal morphism `B ⨿_A B ⟶ B` induced by `𝟙 B` on both sides of the pushout of
`f : A ⟶ B` along itself. -/
noncomputable def codiagHom {C : Type u} [Category.{v} C]
    {A B : C} (f : A ⟶ B) [HasPushout f f] :
    pushout f f ⟶ B :=
  pushout.desc (𝟙 B) (𝟙 B) rfl

/-- Left inclusion followed by the codiagonal is the identity on `B`. -/
@[simp, reassoc]
theorem pushout_inl_codiagHom {C : Type u} [Category.{v} C]
    {A B : C} (f : A ⟶ B) [HasPushout f f] :
    pushout.inl f f ≫ codiagHom f = 𝟙 B :=
  pushout.inl_desc _ _ _

/-- Right inclusion followed by the codiagonal is the identity on `B`. -/
@[simp, reassoc]
theorem pushout_inr_codiagHom {C : Type u} [Category.{v} C]
    {A B : C} (f : A ⟶ B) [HasPushout f f] :
    pushout.inr f f ≫ codiagHom f = 𝟙 B :=
  pushout.inr_desc _ _ _

/-- **Codiagonal Lemma**: `Y` is orthogonal to `f : A ⟶ B` if and only if every `u : A ⟶ Y`
extends along `f` and every `w : pushout f f ⟶ Y` extends along `codiagHom f`. See also
`isOrthogonalTo_codiagHom`. -/
theorem isOrthogonalTo_iff_exists_and_codiag {C : Type u} [Category.{v} C]
    {A B : C} (f : A ⟶ B) [HasPushout f f] (Y : C) :
    IsOrthogonalTo f Y ↔
      (∀ u : A ⟶ Y, ∃ v : B ⟶ Y, f ≫ v = u) ∧
      (∀ w : pushout f f ⟶ Y, ∃ q : B ⟶ Y, codiagHom f ≫ q = w) := by
  constructor
  · intro hY
    refine ⟨hY.2, fun w ↦ ?_⟩
    have hinlr : pushout.inl f f ≫ w = pushout.inr f f ≫ w := by
      apply hY.1
      dsimp
      calc
        f ≫ pushout.inl f f ≫ w = (f ≫ pushout.inl f f) ≫ w := by rw [Category.assoc]
        _ = (f ≫ pushout.inr f f) ≫ w := by rw [pushout.condition]
        _ = f ≫ pushout.inr f f ≫ w := Category.assoc _ _ _
    refine ⟨pushout.inl f f ≫ w, pushout.hom_ext ?_ ?_⟩
    · simp [reassoc_of% pushout_inl_codiagHom]
    · simp [reassoc_of% pushout_inr_codiagHom, hinlr]
  · rintro ⟨hex, hcod⟩
    refine ⟨fun v₁ v₂ hv ↦ ?_, hex⟩
    dsimp at hv
    let w : pushout f f ⟶ Y := pushout.desc v₁ v₂ hv
    obtain ⟨q, hq⟩ := hcod w
    have hq1 : (pushout.inl f f ≫ codiagHom f) ≫ q = v₁ := by
      rw [Category.assoc, hq]
      exact pushout.inl_desc v₁ v₂ hv
    have hq2 : (pushout.inr f f ≫ codiagHom f) ≫ q = v₂ := by
      rw [Category.assoc, hq]
      exact pushout.inr_desc v₁ v₂ hv
    calc
      v₁ = (pushout.inl f f ≫ codiagHom f) ≫ q := hq1.symm
      _ = q := by rw [pushout_inl_codiagHom, Category.id_comp]
      _ = (pushout.inr f f ≫ codiagHom f) ≫ q := by rw [pushout_inr_codiagHom, Category.id_comp]
      _ = v₂ := hq2

/-- If `Y` is orthogonal to `f : A ⟶ B`, then `Y` is also orthogonal to `codiagHom f`. -/
theorem isOrthogonalTo_codiagHom {C : Type u} [Category.{v} C]
    {A B : C} (f : A ⟶ B) [HasPushout f f] {Y : C} (hY : IsOrthogonalTo f Y) :
    IsOrthogonalTo (codiagHom f) Y := by
  refine ⟨fun q₁ q₂ hq ↦ ?_, ((isOrthogonalTo_iff_exists_and_codiag f Y).mp hY).2⟩
  dsimp at hq
  calc
    q₁ = pushout.inl f f ≫ codiagHom f ≫ q₁ := by
      rw [← Category.assoc, pushout_inl_codiagHom, Category.id_comp]
    _ = pushout.inl f f ≫ codiagHom f ≫ q₂ := by rw [hq]
    _ = q₂ := by rw [← Category.assoc, pushout_inl_codiagHom, Category.id_comp]

end Orthogonality

/-! ## Section 3: Adámek–Rosický Small-Object Orthogonality Reflection -/

section SmallObjectReflection

private theorem isOrthogonalTo_sigmaMap
    {C : Type u} [Category.{v} C] {β : Type w} {A B : β → C}
    [HasCoproduct A] [HasCoproduct B] (f : ∀ b, A b ⟶ B b)
    {Y : C} (hY : ∀ b, IsOrthogonalTo (f b) Y) :
    IsOrthogonalTo (Limits.Sigma.map f) Y := by
  refine ⟨fun v₁ v₂ hv ↦ Sigma.hom_ext _ _ fun b ↦ (hY b).1 ?_, fun u ↦ ?_⟩
  · dsimp at hv ⊢
    calc
      f b ≫ Sigma.ι B b ≫ v₁ = (f b ≫ Sigma.ι B b) ≫ v₁ := by rw [Category.assoc]
      _ = (Sigma.ι A b ≫ Limits.Sigma.map f) ≫ v₁ := by rw [Sigma.ι_map]
      _ = Sigma.ι A b ≫ (Limits.Sigma.map f ≫ v₁) := Category.assoc _ _ _
      _ = Sigma.ι A b ≫ (Limits.Sigma.map f ≫ v₂) := by rw [hv]
      _ = (Sigma.ι A b ≫ Limits.Sigma.map f) ≫ v₂ := by rw [Category.assoc]
      _ = (f b ≫ Sigma.ι B b) ≫ v₂ := by rw [Sigma.ι_map]
      _ = f b ≫ Sigma.ι B b ≫ v₂ := Category.assoc _ _ _
  · choose v hv using fun b ↦ (hY b).2 (Sigma.ι A b ≫ u)
    refine ⟨Sigma.desc v, Sigma.hom_ext _ _ fun b ↦ ?_⟩
    dsimp at hv ⊢
    calc
      Sigma.ι A b ≫ Limits.Sigma.map f ≫ Sigma.desc v
          = (Sigma.ι A b ≫ Limits.Sigma.map f) ≫ Sigma.desc v := by rw [Category.assoc]
      _ = (f b ≫ Sigma.ι B b) ≫ Sigma.desc v := by rw [Sigma.ι_map]
      _ = f b ≫ Sigma.ι B b ≫ Sigma.desc v := Category.assoc _ _ _
      _ = f b ≫ v b := by rw [Sigma.ι_comp_desc]
      _ = Sigma.ι A b ≫ u := hv b

private theorem isOrthogonalTo_pushout_inr
    {C : Type u} [Category.{v} C] {A B Z : C} (f : A ⟶ B) (g : A ⟶ Z)
    [HasPushout f g] {Y : C} (hY : IsOrthogonalTo f Y) :
    IsOrthogonalTo (pushout.inr f g) Y := by
  refine ⟨fun v₁ v₂ hv ↦ pushout.hom_ext (hY.1 ?_) hv, fun u ↦ ?_⟩
  · dsimp at hv ⊢
    calc
      f ≫ pushout.inl f g ≫ v₁ = (f ≫ pushout.inl f g) ≫ v₁ := by rw [Category.assoc]
      _ = (g ≫ pushout.inr f g) ≫ v₁ := by rw [pushout.condition]
      _ = g ≫ pushout.inr f g ≫ v₁ := Category.assoc _ _ _
      _ = g ≫ pushout.inr f g ≫ v₂ := by rw [hv]
      _ = (g ≫ pushout.inr f g) ≫ v₂ := by rw [Category.assoc]
      _ = (f ≫ pushout.inl f g) ≫ v₂ := by rw [pushout.condition]
      _ = f ≫ pushout.inl f g ≫ v₂ := Category.assoc _ _ _
  · obtain ⟨w, hw⟩ := hY.2 (g ≫ u)
    dsimp at hw
    refine ⟨pushout.desc w u hw, ?_⟩
    exact pushout.inr_desc _ _ _

private noncomputable def ofSequenceExtMap
    {C : Type u} [Category.{v} C] (D : ℕ ⥤ C)
    {Y : C} (ht : ∀ n, IsOrthogonalTo (D.map (homOfLE (Nat.le_add_right n 1))) Y)
    (u : D.obj 0 ⟶ Y) :
    (n : ℕ) → { g : D.obj n ⟶ Y // D.map (homOfLE (Nat.zero_le n)) ≫ g = u }
  | 0 => ⟨u, by
      have hid : homOfLE (Nat.zero_le 0) = 𝟙 0 := rfl
      rw [hid, Functor.map_id, Category.id_comp]⟩
  | n + 1 =>
      let prev := ofSequenceExtMap D ht u n
      let hex := (isOrthogonalTo_iff (D.map (homOfLE (Nat.le_add_right n 1))) Y).mp (ht n) prev.1
      ⟨hex.choose, by
        have hcomp :
            homOfLE (Nat.zero_le (n + 1)) =
              homOfLE (Nat.zero_le n) ≫ homOfLE (Nat.le_add_right n 1) :=
          Subsingleton.elim _ _
        rw [hcomp, Functor.map_comp, Category.assoc, hex.choose_spec.1, prev.2]⟩

private theorem ofSequenceExtMap_step
    {C : Type u} [Category.{v} C] (D : ℕ ⥤ C)
    {Y : C} (ht : ∀ n, IsOrthogonalTo (D.map (homOfLE (Nat.le_add_right n 1))) Y)
    (u : D.obj 0 ⟶ Y) (n : ℕ) :
    D.map (homOfLE (Nat.le_add_right n 1)) ≫ (ofSequenceExtMap D ht u (n + 1)).1 =
      (ofSequenceExtMap D ht u n).1 :=
  ((isOrthogonalTo_iff (D.map (homOfLE (Nat.le_add_right n 1))) Y).mp (ht n)
    (ofSequenceExtMap D ht u n).1).choose_spec.1

private theorem isOrthogonalTo_ofSequence_ι_zero
    {C : Type u} [Category.{v} C] {X : ℕ → C} (t : ∀ n, X n ⟶ X (n + 1))
    [HasColimit (Functor.ofSequence t)]
    {Y : C} (ht : ∀ n, IsOrthogonalTo (t n) Y) :
    IsOrthogonalTo (colimit.ι (Functor.ofSequence t) 0) Y := by
  let D := Functor.ofSequence t
  have htD : ∀ n, IsOrthogonalTo (D.map (homOfLE (Nat.le_add_right n 1))) Y := fun n ↦ by
    have hsucc : D.map (homOfLE (Nat.le_add_right n 1)) = t n :=
      Functor.ofSequence_map_homOfLE_succ t n
    exact hsucc ▸ ht n
  have hstep : ∀ (n : ℕ) (v₁ v₂ : D.obj n ⟶ Y),
      D.map (homOfLE (Nat.zero_le n)) ≫ v₁ = D.map (homOfLE (Nat.zero_le n)) ≫ v₂ →
      v₁ = v₂ := by
    intro n
    induction n with
    | zero =>
        intro v₁ v₂ h
        have hid : homOfLE (Nat.zero_le 0) = 𝟙 0 := rfl
        rw [hid, Functor.map_id, Category.id_comp, Category.id_comp] at h
        exact h
    | succ n ih =>
        intro v₁ v₂ h
        have hcomp :
            homOfLE (Nat.zero_le (n + 1)) =
              homOfLE (Nat.zero_le n) ≫ homOfLE (Nat.le_add_right n 1) :=
          Subsingleton.elim _ _
        have h' :
            D.map (homOfLE (Nat.zero_le n)) ≫ (D.map (homOfLE (Nat.le_add_right n 1)) ≫ v₁) =
              D.map (homOfLE (Nat.zero_le n)) ≫ (D.map (homOfLE (Nat.le_add_right n 1)) ≫ v₂) := by
          rw [hcomp, Functor.map_comp, Category.assoc, Category.assoc] at h
          exact h
        exact (htD n).1 (ih _ _ h')
  refine ⟨fun v₁ v₂ hv ↦ colimit.hom_ext fun n ↦ hstep n _ _ ?_, fun u ↦ ?_⟩
  · have hwn := colimit.w D (homOfLE (Nat.zero_le n))
    dsimp at hv ⊢
    calc
      D.map (homOfLE (Nat.zero_le n)) ≫ colimit.ι D n ≫ v₁
          = (D.map (homOfLE (Nat.zero_le n)) ≫ colimit.ι D n) ≫ v₁ := by rw [Category.assoc]
      _ = colimit.ι D 0 ≫ v₁ := by rw [hwn]
      _ = colimit.ι D 0 ≫ v₂ := hv
      _ = (D.map (homOfLE (Nat.zero_le n)) ≫ colimit.ι D n) ≫ v₂ := by rw [← hwn]
      _ = D.map (homOfLE (Nat.zero_le n)) ≫ colimit.ι D n ≫ v₂ := Category.assoc _ _ _
  · have extMap_nat : ∀ {i j : ℕ} (φ : i ⟶ j),
        D.map φ ≫ (ofSequenceExtMap D htD u j).1 = (ofSequenceExtMap D htD u i).1 := by
      intro i j φ
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (leOfHom φ)
      subst hk
      obtain rfl := Subsingleton.elim φ (homOfLE (Nat.le_add_right i k))
      induction k with
      | zero =>
          have hid : homOfLE (Nat.le_add_right i 0) = 𝟙 i := rfl
          rw [hid, Functor.map_id]
          exact Category.id_comp _
      | succ k ih =>
          have hcomp :
              homOfLE (Nat.le_add_right i (k + 1)) =
                homOfLE (Nat.le_add_right i k) ≫ homOfLE (Nat.le_add_right (i + k) 1) :=
            Subsingleton.elim _ _
          rw [hcomp, Functor.map_comp, Category.assoc]
          exact (congrArg (D.map (homOfLE (Nat.le_add_right i k)) ≫ ·)
            (ofSequenceExtMap_step D htD u (i + k))).trans ih
    let coc : Cocone D :=
      { pt := Y
        ι :=
          { app := fun n ↦ (ofSequenceExtMap D htD u n).1
            naturality := fun {i j} φ ↦ by
              simp only [Functor.const_obj_obj, Functor.const_obj_map]
              rw [Category.comp_id]
              exact extMap_nat φ } }
    refine ⟨colimit.desc D coc, ?_⟩
    exact colimit.ι_desc coc 0

private noncomputable def codiagAugment {C : Type u} [Category.{v} C] [HasPushouts C]
    {I : Type w} (S : I → Arrow C) : I ⊕ I → Arrow C
  | Sum.inl i => S i
  | Sum.inr i => Arrow.mk (codiagHom (S i).hom)

private noncomputable def smallObjStepObj {C : Type u} [Category.{v} C] [HasColimits C]
    {J : Type v} (T : J → Arrow C) (X : C) : C :=
  let Idx := Σ j : J, ((T j).left ⟶ X)
  let coprodHom : ∐ (fun p : Idx ↦ (T p.1).left) ⟶ ∐ (fun p : Idx ↦ (T p.1).right) :=
    Limits.Sigma.map (fun p ↦ (T p.1).hom)
  let evalHom : ∐ (fun p : Idx ↦ (T p.1).left) ⟶ X :=
    Sigma.desc (fun p ↦ p.2)
  pushout coprodHom evalHom

private noncomputable def smallObjStepHom {C : Type u} [Category.{v} C] [HasColimits C]
    {J : Type v} (T : J → Arrow C) (X : C) : X ⟶ smallObjStepObj T X :=
  let Idx := Σ j : J, ((T j).left ⟶ X)
  let coprodHom : ∐ (fun p : Idx ↦ (T p.1).left) ⟶ ∐ (fun p : Idx ↦ (T p.1).right) :=
    Limits.Sigma.map (fun p ↦ (T p.1).hom)
  let evalHom : ∐ (fun p : Idx ↦ (T p.1).left) ⟶ X :=
    Sigma.desc (fun p ↦ p.2)
  pushout.inr coprodHom evalHom

private theorem smallObjStepHom_extends {C : Type u} [Category.{v} C] [HasColimits C]
    {J : Type v} (T : J → Arrow C) (X : C) (j : J) (u : (T j).left ⟶ X) :
    ∃ v : (T j).right ⟶ smallObjStepObj T X, (T j).hom ≫ v = u ≫ smallObjStepHom T X := by
  let Idx := Σ j : J, ((T j).left ⟶ X)
  let coprodHom : ∐ (fun p : Idx ↦ (T p.1).left) ⟶ ∐ (fun p : Idx ↦ (T p.1).right) :=
    Limits.Sigma.map (fun p ↦ (T p.1).hom)
  let evalHom : ∐ (fun p : Idx ↦ (T p.1).left) ⟶ X :=
    Sigma.desc (fun p ↦ p.2)
  let p : Idx := ⟨j, u⟩
  refine ⟨Sigma.ι (fun q : Idx ↦ (T q.1).right) p ≫ pushout.inl coprodHom evalHom, ?_⟩
  have h1 : (T j).hom ≫ Sigma.ι (fun q : Idx ↦ (T q.1).right) p =
      Sigma.ι (fun q : Idx ↦ (T q.1).left) p ≫ coprodHom :=
    (Sigma.ι_map (fun q : Idx ↦ (T q.1).hom) p).symm
  have h2 : Sigma.ι (fun q : Idx ↦ (T q.1).left) p ≫ evalHom = u :=
    Sigma.ι_comp_desc (fun q : Idx ↦ q.2) p
  change (T j).hom ≫ Sigma.ι (fun q : Idx ↦ (T q.1).right) p ≫ pushout.inl coprodHom evalHom =
    u ≫ pushout.inr coprodHom evalHom
  calc
    (T j).hom ≫ Sigma.ι (fun q : Idx ↦ (T q.1).right) p ≫ pushout.inl coprodHom evalHom
        = ((T j).hom ≫ Sigma.ι (fun q : Idx ↦ (T q.1).right) p) ≫
            pushout.inl coprodHom evalHom := by rw [Category.assoc]
    _ = (Sigma.ι (fun q : Idx ↦ (T q.1).left) p ≫ coprodHom) ≫
            pushout.inl coprodHom evalHom := by rw [h1]
    _ = Sigma.ι (fun q : Idx ↦ (T q.1).left) p ≫
            (coprodHom ≫ pushout.inl coprodHom evalHom) := Category.assoc _ _ _
    _ = Sigma.ι (fun q : Idx ↦ (T q.1).left) p ≫
            (evalHom ≫ pushout.inr coprodHom evalHom) := by rw [pushout.condition]
    _ = (Sigma.ι (fun q : Idx ↦ (T q.1).left) p ≫ evalHom) ≫
            pushout.inr coprodHom evalHom := by rw [Category.assoc]
    _ = u ≫ pushout.inr coprodHom evalHom := by rw [h2]

private theorem isOrthogonalTo_smallObjStepHom {C : Type u} [Category.{v} C] [HasColimits C]
    {J : Type v} (T : J → Arrow C) (X : C) {Y : C} (hY : IsOrthogonalToFamily T Y) :
    IsOrthogonalTo (smallObjStepHom T X) Y :=
  isOrthogonalTo_pushout_inr _ _ (isOrthogonalTo_sigmaMap _ fun p ↦ hY p.1)

private noncomputable def orthogChainObj {C : Type u} [Category.{v} C] [HasColimits C]
    {I : Type v} (S : I → Arrow C) (X : C) : ℕ → C
  | 0 => X
  | n + 1 => smallObjStepObj (codiagAugment S) (orthogChainObj S X n)

private noncomputable def orthogChainStep {C : Type u} [Category.{v} C] [HasColimits C]
    {I : Type v} (S : I → Arrow C) (X : C) (n : ℕ) :
    orthogChainObj S X n ⟶ orthogChainObj S X (n + 1) :=
  smallObjStepHom (codiagAugment S) (orthogChainObj S X n)

private theorem hasColimitsOfShape_nat_of_hasColimits {C : Type u} [Category.{v} C]
    [HasColimits C] : HasColimitsOfShape ℕ C :=
  hasColimitsOfShape_of_equivalence (AsSmall.equiv.{0, 0, v} (C := ℕ)).symm

private theorem exists_hom_of_isColimit_nat
    {C : Type u} [Category.{v} C] {D : ℕ ⥤ C} {c : Cocone D} (hc : IsColimit c)
    {A : C} (hA : IsFinitelyPresentable.{v} A) (f : A ⟶ c.pt) :
    ∃ (n : ℕ) (p : A ⟶ D.obj n), p ≫ c.ι.app n = f := by
  have : IsFinitelyPresentable.{v} A := hA
  have : IsFiltered (AsSmall.{v} ℕ) :=
    IsFiltered.of_equivalence (AsSmall.equiv.{0, 0, v} (C := ℕ))
  let e := (AsSmall.equiv.{0, 0, v} (C := ℕ)).symm
  have hc' : IsColimit (c.whisker e.functor) := hc.whiskerEquivalence e
  obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc' f
  exact ⟨AsSmall.down.obj j, p, hp⟩

/-- The Adámek–Rosický small-object reflection object of `X` onto `orthogonalClass S`, constructed
as the colimit of the countable transfinite pushout chain along `S` and its codiagonals. -/
noncomputable def orthogReflectObj {C : Type u} [Category.{v} C] [HasColimits C]
    {I : Type v} (S : I → Arrow C) (X : C) : C :=
  have : HasColimitsOfShape ℕ C := hasColimitsOfShape_nat_of_hasColimits
  colimit (Functor.ofSequence (orthogChainStep S X))

/-- The reflection unit morphism `η_X : X ⟶ orthogReflectObj S X`. -/
noncomputable def orthogReflectUnit {C : Type u} [Category.{v} C] [HasColimits C]
    {I : Type v} (S : I → Arrow C) (X : C) : X ⟶ orthogReflectObj S X :=
  have : HasColimitsOfShape ℕ C := hasColimitsOfShape_nat_of_hasColimits
  colimit.ι (Functor.ofSequence (orthogChainStep S X)) 0

/-- Every object `Y ∈ S^⊥` is orthogonal to the reflection unit `η_X : X ⟶ orthogReflectObj S X`. -/
theorem isOrthogonalTo_orthogReflectUnit {C : Type u} [Category.{v} C] [HasColimits C]
    {I : Type v} (S : I → Arrow C) (X : C) {Y : C} (hY : orthogonalClass S Y) :
    IsOrthogonalTo (orthogReflectUnit S X) Y := by
  have : HasColimitsOfShape ℕ C := hasColimitsOfShape_nat_of_hasColimits
  have hT : IsOrthogonalToFamily (codiagAugment S) Y := by
    rintro (i | i)
    · exact hY i
    · exact isOrthogonalTo_codiagHom (S i).hom (hY i)
  exact isOrthogonalTo_ofSequence_ι_zero (orthogChainStep S X)
    (fun n ↦ isOrthogonalTo_smallObjStepHom (codiagAugment S) (orthogChainObj S X n) hT)

/-- When every morphism in `S` has finitely presentable domain and codomain, the countable
Adámek–Rosický pushout chain colimit `orthogReflectObj S X` lies in `orthogonalClass S`. -/
theorem orthogReflectObj_mem_orthogonalClass {C : Type u} [Category.{v} C] [HasColimits C]
    {I : Type v} (S : I → Arrow C)
    (hS : ∀ i, IsFinitelyPresentable.{v} (S i).left ∧ IsFinitelyPresentable.{v} (S i).right)
    (X : C) :
    orthogonalClass S (orthogReflectObj S X) := by
  have : HasColimitsOfShape ℕ C := hasColimitsOfShape_nat_of_hasColimits
  have hLift : ∀ (j : I ⊕ I) (u : (codiagAugment S j).left ⟶ orthogReflectObj S X),
      ∃ v : (codiagAugment S j).right ⟶ orthogReflectObj S X,
        (codiagAugment S j).hom ≫ v = u := by
    intro j u
    have hFP : IsFinitelyPresentable.{v} (codiagAugment S j).left := by
      cases j with
      | inl i => exact (hS i).1
      | inr i =>
          exact isCardinalPresentable_pushout.{v, v, u} ℵ₀ (S i).hom (S i).hom
            (hS i).1 (hS i).2 (hS i).2
    let D := Functor.ofSequence (orthogChainStep S X)
    obtain ⟨n, uₙ, huₙ⟩ := exists_hom_of_isColimit_nat (colimit.isColimit D) hFP u
    obtain ⟨vₙ, hvₙ⟩ := smallObjStepHom_extends (codiagAugment S) (orthogChainObj S X n) j uₙ
    refine ⟨vₙ ≫ colimit.ι D (n + 1), ?_⟩
    have hstep : D.map (homOfLE (Nat.le_add_right n 1)) =
        smallObjStepHom (codiagAugment S) (orthogChainObj S X n) :=
      Functor.ofSequence_map_homOfLE_succ (orthogChainStep S X) n
    have hw : D.map (homOfLE (Nat.le_add_right n 1)) ≫ colimit.ι D (n + 1) = colimit.ι D n :=
      colimit.w D (homOfLE (Nat.le_add_right n 1))
    have h1 : (codiagAugment S j).hom ≫ vₙ ≫ colimit.ι D (n + 1) =
        ((codiagAugment S j).hom ≫ vₙ) ≫ colimit.ι D (n + 1) :=
      (Category.assoc _ _ _).symm
    have h2 : ((codiagAugment S j).hom ≫ vₙ) ≫ colimit.ι D (n + 1) =
        (uₙ ≫ D.map (homOfLE (Nat.le_add_right n 1))) ≫ colimit.ι D (n + 1) :=
      congrArg (· ≫ colimit.ι D (n + 1)) (hvₙ.trans (congrArg (uₙ ≫ ·) hstep.symm))
    have h3 : (uₙ ≫ D.map (homOfLE (Nat.le_add_right n 1))) ≫ colimit.ι D (n + 1) =
        uₙ ≫ D.map (homOfLE (Nat.le_add_right n 1)) ≫ colimit.ι D (n + 1) :=
      Category.assoc _ _ _
    have h4 : uₙ ≫ D.map (homOfLE (Nat.le_add_right n 1)) ≫ colimit.ι D (n + 1) = u := by
      rw [hw]
      exact huₙ
    exact h1.trans (h2.trans (h3.trans h4))
  intro i
  rw [isOrthogonalTo_iff_exists_and_codiag]
  exact ⟨hLift (Sum.inl i), hLift (Sum.inr i)⟩

private noncomputable def orthogReflectHomEquiv {C : Type u} [Category.{v} C] [HasColimits C]
    {I : Type v} (S : I → Arrow C)
    (hS : ∀ i, IsFinitelyPresentable.{v} (S i).left ∧ IsFinitelyPresentable.{v} (S i).right)
    (X : C) (Y : (orthogonalClass S).FullSubcategory) :
    ((⟨orthogReflectObj S X, orthogReflectObj_mem_orthogonalClass S hS X⟩ :
        (orthogonalClass S).FullSubcategory) ⟶ Y) ≃
      (X ⟶ (orthogonalClass S).ι.obj Y) where
  toFun g := orthogReflectUnit S X ≫ g.hom
  invFun f := ObjectProperty.homMk
    ((Equiv.ofBijective (fun h : orthogReflectObj S X ⟶ Y.obj ↦ orthogReflectUnit S X ≫ h)
      (isOrthogonalTo_orthogReflectUnit S X Y.property)).symm f)
  left_inv g := by
    apply InducedCategory.hom_ext
    exact (Equiv.ofBijective _ (isOrthogonalTo_orthogReflectUnit S X Y.property)).symm_apply_apply
      g.hom
  right_inv f :=
    (Equiv.ofBijective _ (isOrthogonalTo_orthogReflectUnit S X Y.property)).apply_symm_apply f

private theorem orthogReflectHomEquiv_naturality {C : Type u} [Category.{v} C] [HasColimits C]
    {I : Type v} (S : I → Arrow C)
    (hS : ∀ i, IsFinitelyPresentable.{v} (S i).left ∧ IsFinitelyPresentable.{v} (S i).right)
    (X : C) (Y Y' : (orthogonalClass S).FullSubcategory) (g : Y ⟶ Y')
    (h : (⟨orthogReflectObj S X, orthogReflectObj_mem_orthogonalClass S hS X⟩ :
        (orthogonalClass S).FullSubcategory) ⟶ Y) :
    orthogReflectHomEquiv S hS X Y' (h ≫ g) =
      orthogReflectHomEquiv S hS X Y h ≫ (orthogonalClass S).ι.map g := by
  dsimp [orthogReflectHomEquiv]
  exact (Category.assoc _ _ _).symm

/-- The left adjoint reflector functor `C ⥤ (orthogonalClass S).FullSubcategory` induced by the
countable Adámek–Rosický pushout chain. -/
noncomputable def orthogReflector {C : Type u} [Category.{v} C] [HasColimits C]
    {I : Type v} (S : I → Arrow C)
    (hS : ∀ i, IsFinitelyPresentable.{v} (S i).left ∧ IsFinitelyPresentable.{v} (S i).right) :
    C ⥤ (orthogonalClass S).FullSubcategory :=
  Adjunction.leftAdjointOfEquiv (orthogReflectHomEquiv S hS)
    (orthogReflectHomEquiv_naturality S hS)

/-- The reflection adjunction `orthogReflector S hS ⊣ (orthogonalClass S).ι`. -/
noncomputable def orthogReflectorAdj {C : Type u} [Category.{v} C] [HasColimits C]
    {I : Type v} (S : I → Arrow C)
    (hS : ∀ i, IsFinitelyPresentable.{v} (S i).left ∧ IsFinitelyPresentable.{v} (S i).right) :
    orthogReflector S hS ⊣ (orthogonalClass S).ι :=
  Adjunction.adjunctionOfEquivLeft (orthogReflectHomEquiv S hS)
    (orthogReflectHomEquiv_naturality S hS)

/-- **Adámek–Rosický Small-Object Orthogonality Reflection Theorem**: in any cocomplete category
`C`, for any small family `S : I → Arrow C` of morphisms between finitely presentable objects, the
orthogonality class `S^⊥` is a reflective full subcategory of `C`, with explicit countable
transfinite pushout chain reflections `η_X : X ⟶ RX`. -/
theorem smallObject_finiteOrthogonality_reflection
    {C : Type u} [Category.{v} C] [HasColimits C]
    {I : Type v} (S : I → Arrow C)
    (hS : ∀ i, IsFinitelyPresentable.{v} (S i).left ∧ IsFinitelyPresentable.{v} (S i).right) :
    Nonempty (Reflective (orthogonalClass S).ι) ∧
      ∀ X : C, ∃ (RX : C) (η : X ⟶ RX),
        orthogonalClass S RX ∧ ∀ Y : C, orthogonalClass S Y → IsOrthogonalTo η Y :=
  ⟨⟨Reflective.mk (orthogReflector S hS) (orthogReflectorAdj S hS)⟩,
   fun X ↦ ⟨orthogReflectObj S X, orthogReflectUnit S X,
     orthogReflectObj_mem_orthogonalClass S hS X,
     fun _ hY ↦ isOrthogonalTo_orthogReflectUnit S X hY⟩⟩

end SmallObjectReflection

/-! ## Section 4: Concrete Examples in `Type` -/

section Witnesses

/-- In `Type u`, a type `X` is orthogonal to the unique map `ULift.{u} Bool ⟶ PUnit.{u + 1}` if
and only if `X` is a subsingleton. -/
theorem isOrthogonalTo_boolToPUnit_iff_subsingleton (X : Type u) :
    IsOrthogonalTo (TypeCat.ofHom (fun _ : ULift.{u} Bool ↦ PUnit.unit)) X ↔ Subsingleton X := by
  rw [isOrthogonalTo_iff]
  constructor
  · intro h
    refine ⟨fun x y ↦ ?_⟩
    let u : ULift.{u} Bool ⟶ X := TypeCat.ofHom (fun b : ULift.{u} Bool ↦ if b.down then x else y)
    obtain ⟨v, hv, _⟩ := h u
    have htrue := congrFun (congrArg (fun φ : ULift.{u} Bool ⟶ X ↦ (φ : ULift.{u} Bool → X)) hv)
      (ULift.up true)
    have hfalse := congrFun (congrArg (fun φ : ULift.{u} Bool ⟶ X ↦ (φ : ULift.{u} Bool → X)) hv)
      (ULift.up false)
    exact htrue.symm.trans hfalse
  · intro hsub u
    refine ⟨TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ u (ULift.up true)), ?_, ?_⟩
    · ext b
      exact Subsingleton.elim _ _
    · intro v _
      ext p
      exact Subsingleton.elim _ _

/-- Example in `Type 0`: `PUnit` is orthogonal to `Bool ⟶ PUnit`, while `Bool` is not; the
Adámek–Rosický reflection reflects `Bool` into a subsingleton orthogonal object. -/
theorem witness_smallObject_reflection_type :
    let f : Bool ⟶ PUnit := TypeCat.ofHom (fun _ : Bool ↦ PUnit.unit)
    let S : PUnit.{1} → Arrow (Type 0) := fun _ ↦ Arrow.mk f
    orthogonalClass S PUnit ∧ ¬ orthogonalClass S Bool ∧
      ∃ (RBool : Type 0) (η : Bool ⟶ RBool),
        Subsingleton RBool ∧ ∀ Y : Type 0, Subsingleton Y → IsOrthogonalTo η Y := by
  have hiff : ∀ X : Type 0,
      IsOrthogonalTo (TypeCat.ofHom (fun _ : Bool ↦ PUnit.unit)) X ↔ Subsingleton X := by
    intro X
    constructor
    · intro h
      refine ⟨fun x y ↦ ?_⟩
      let u : Bool ⟶ X := TypeCat.ofHom (fun b : Bool ↦ if b then x else y)
      obtain ⟨v, hv⟩ := h.2 u
      have htrue := congrFun (congrArg (fun φ : Bool ⟶ X ↦ (φ : Bool → X)) hv) true
      have hfalse := congrFun (congrArg (fun φ : Bool ⟶ X ↦ (φ : Bool → X)) hv) false
      exact htrue.symm.trans hfalse
    · intro hsub
      rw [isOrthogonalTo_iff]
      intro u
      refine ⟨TypeCat.ofHom (fun _ : PUnit ↦ u true), ?_, ?_⟩
      · ext b; exact Subsingleton.elim _ _
      · intro v _; ext p; exact Subsingleton.elim _ _
  have hfin : ∀ {X : Type 0}, Finite X → IsFinitelyPresentable.{0} X := fun {_} hX ↦ by
    change IsCardinalPresentable.{0} _ ℵ₀
    rw [Types.isCardinalPresentable_iff ℵ₀, hasCardinalLT_aleph0_iff]
    exact hX
  let f : Bool ⟶ PUnit := TypeCat.ofHom (fun _ : Bool ↦ PUnit.unit)
  let S : PUnit.{1} → Arrow (Type 0) := fun _ ↦ Arrow.mk f
  have hS : ∀ i : PUnit.{1},
      IsFinitelyPresentable.{0} (S i).left ∧ IsFinitelyPresentable.{0} (S i).right :=
    fun _ ↦ ⟨hfin (inferInstance : Finite Bool), hfin (inferInstance : Finite PUnit.{1})⟩
  have hPUnit : orthogonalClass S PUnit := fun _ ↦ (hiff PUnit).mpr inferInstance
  have hBool : ¬ orthogonalClass S Bool := by
    intro h
    have hsub : Subsingleton Bool := (hiff Bool).mp (h PUnit.unit)
    have htf : (true : Bool) = false := Subsingleton.elim true false
    cases htf
  obtain ⟨_, hrefl⟩ := smallObject_finiteOrthogonality_reflection S hS
  obtain ⟨RBool, η, hmem, huniv⟩ := hrefl Bool
  refine ⟨hPUnit, hBool, RBool, η, (hiff RBool).mp (hmem PUnit.unit),
    fun Y hY ↦ huniv Y (fun _ ↦ (hiff Y).mpr hY)⟩

/-- Example in `Type 0`: splitting the constant idempotent `true` on `Bool` through `PUnit`
preserves finite presentability. -/
theorem witness_idempotentSplitting_bool :
    let e : Bool ⟶ Bool := TypeCat.ofHom (fun _ : Bool ↦ true)
    let i : PUnit.{1} ⟶ Bool := TypeCat.ofHom (fun _ : PUnit.{1} ↦ true)
    let r : Bool ⟶ PUnit.{1} := TypeCat.ofHom (fun _ : Bool ↦ PUnit.unit)
    e ≫ e = e ∧ i ≫ r = 𝟙 PUnit.{1} ∧ r ≫ i = e ∧ IsFinitelyPresentable.{0} PUnit.{1} := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  have hBool : IsFinitelyPresentable.{0} Bool := by
    change IsCardinalPresentable.{0} Bool ℵ₀
    rw [Types.isCardinalPresentable_iff ℵ₀, hasCardinalLT_aleph0_iff]
    infer_instance
  exact isFinitelyPresentable_of_idempotent_splitting (C := Type 0)
    (TypeCat.ofHom (fun _ : Bool ↦ true)) rfl
    (TypeCat.ofHom (fun _ : PUnit.{1} ↦ true)) (TypeCat.ofHom (fun _ : Bool ↦ PUnit.unit))
    rfl rfl hBool

end Witnesses

end CategoryTheory
