module

public import TauCeti.CategoryTheory.Bicategory.Functor.CentralCocycle
public import PaperLib.CategoryTheory.Bicategory.Yoneda
public import Mathlib.Algebra.Ring.Int.Units

import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.Opposites
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Center.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Equivalence
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.IsCommutative
import TauCeti.CategoryTheory.Category.Cat

/-!
# Central Cocycle Yoneda Pseudofunctor Bridge

Bridges central `2`-cocycle pseudofunctors `LocallyDiscrete (SingleObj G) ⥤ᵖ Cat`
(`TauCeti.centralCocyclePseudofunctor`, `TauCeti.centralCocycleStrongTrans`,
`TauCeti.centralUnitIso`) with the strict functor-bicategory structure and bicategorical Yoneda
lemma (`CategoryTheory.Pseudofunctor.StrongTrans.ext`, `CategoryTheory.Bicategory.yonedaEval`,
`CategoryTheory.Bicategory.yonedaLift`, `CategoryTheory.Bicategory.yonedaLemmaEquiv`), proved
strictly under standard Lean axioms.

## Main results

1. **Central `2`-cocycles, coboundaries, and coherence in `Cat`**: `IsCentralCocycle₂`,
   `IsCentralCoboundary₂`, `centralCoboundary₂`, normalization (`apply_one_right`,
   `apply_one_left`), pointwise group closure, and pentagon/left-unitor/right-unitor coherence
   identities in `Cat` for `TauCeti.centralCocyclePseudofunctor`.
2. **Central scalar gauge transformations and classification**: `centralCocycleStrongTransHom`,
   `centralCocycleStrongTrans_naturality_simp`, identity/composition/inverse gauges
   (`centralCocycleStrongTransIso`), classification of modifications (`centralGaugeModEquiv`,
   `centralCocycleStrongTrans_iso_iff_eq`, `centralCocycleStrongTransEndMulEquiv`,
   `centralCocycleStrongTransAutMulEquiv`), and self-gauge embeddings
   (`centralSelfGaugeEquiv`, `centralSelfGaugeEndHom`, `centralSelfGaugeAutHom`).
3. **Contravariant central-cocycle presheaves and bicategorical Yoneda representation**:
   `singleObjOpToLocallyDiscrete`, `locallyDiscreteToSingleObjOp`, `centralCocyclePresheaf`,
   `centralCocyclePresheaf_eq_comp`, `centralCocyclePresheafStrongTrans`,
   `centralCocycleYonedaEvalIso`, `centralCocycleYonedaEquiv`, `yonedaLiftObj` naturality, and
   postcomposition compatibility (`centralCocyclePostcompYonedaEvalIso`,
   `centralCocycleYonedaLiftPostcompIso`).
4. **Concrete non-vacuity and sharpness witnesses**: on `G = ℤˣ` and `C = SingleObj ℤˣ`,
   `intUnitsCenterUnit ≠ 1`, nontrivial non-coboundary `2`-cocycle `intUnitsNontrivialCocycle₂`,
   nontrivial coboundary witness, and nontrivial Yoneda evaluation instantiations.
-/

open CategoryTheory CategoryTheory.Bicategory Opposite TauCeti
open scoped IsMulCommutative CategoryTheory.Pseudofunctor.StrongTrans
open scoped CategoryTheory.StrictBicategory

public section

namespace PaperLib.CategoryTheory.BicatMonoidalModInterop

/-! ### 1. Central `2`-cocycles, coboundaries, and coherence in `Cat` -/

section CentralCocycleCoherence

universe w v u

variable {G : Type u} [Monoid G] {C : Type w} [Category.{v} C]

/-- A function `c : G × G → (CatCenter C)ˣ` is a central `2`-cocycle for the trivial `G`-action on
`(CatCenter C)ˣ` if `c (g * h, j) * c (g, h) = c (h, j) * c (g, h * j)` for all `g, h, j : G`. -/
@[expose] def IsCentralCocycle₂ (c : G × G → (CatCenter C)ˣ) : Prop :=
  ∀ g h j : G, c (g * h, j) * c (g, h) = c (h, j) * c (g, h * j)

/-- Characterization of `IsCentralCocycle₂ c` as the multiplicative `2`-cocycle identity. -/
lemma isCentralCocycle₂_iff (c : G × G → (CatCenter C)ˣ) :
    IsCentralCocycle₂ c ↔
      ∀ g h j : G, c (g * h, j) * c (g, h) = c (h, j) * c (g, h * j) := Iff.rfl

/-- Extract the underlying `2`-cocycle identity from `IsCentralCocycle₂ c`. -/
lemma IsCentralCocycle₂.cocycle {c : G × G → (CatCenter C)ˣ} (hc : IsCentralCocycle₂ c) :
    ∀ g h j : G, c (g * h, j) * c (g, h) = c (h, j) * c (g, h * j) := hc

/-- The multiplicative `2`-coboundary attached to `b : G → (CatCenter C)ˣ`, sending `(g, h)` to
`b g * b h / b (g * h)`. -/
def centralCoboundary₂ (b : G → (CatCenter C)ˣ) : G × G → (CatCenter C)ˣ :=
  fun gh ↦ b gh.1 * b gh.2 / b (gh.1 * gh.2)

/-- Pointwise evaluation of `centralCoboundary₂ b` at `(g, h)`. -/
@[simp] lemma centralCoboundary₂_apply (b : G → (CatCenter C)ˣ) (g h : G) :
    centralCoboundary₂ b (g, h) = b g * b h / b (g * h) := by rfl

/-- The coboundary of `1` is `1`. -/
@[simp] lemma centralCoboundary₂_one : centralCoboundary₂ (G := G) (C := C) 1 = 1 := by
  funext ⟨g, h⟩; simp

/-- The coboundary operator preserves pointwise multiplication. -/
@[simp] lemma centralCoboundary₂_mul (b₁ b₂ : G → (CatCenter C)ˣ) :
    centralCoboundary₂ (b₁ * b₂) = centralCoboundary₂ b₁ * centralCoboundary₂ b₂ := by
  funext ⟨g, h⟩; simp only [centralCoboundary₂_apply, Pi.mul_apply, div_eq_mul_inv, mul_inv_rev]
  ac_rfl

/-- The coboundary operator preserves pointwise inversion. -/
@[simp] lemma centralCoboundary₂_inv (b : G → (CatCenter C)ˣ) :
    centralCoboundary₂ b⁻¹ = (centralCoboundary₂ b)⁻¹ := by
  funext ⟨g, h⟩
  simp only [centralCoboundary₂_apply, Pi.inv_apply, div_eq_mul_inv, mul_inv_rev, inv_inv]; ac_rfl

/-- A function `c : G × G → (CatCenter C)ˣ` is a central `2`-coboundary if there exists a central
`1`-cochain `b : G → (CatCenter C)ˣ` with `c (g, h) = b g * b h / b (g * h)` for all `g, h`. -/
@[expose] def IsCentralCoboundary₂ (c : G × G → (CatCenter C)ˣ) : Prop :=
  ∃ b : G → (CatCenter C)ˣ, ∀ g h : G, c (g, h) = b g * b h / b (g * h)

/-- Characterization of `IsCentralCoboundary₂ c` via an explicit central `1`-cochain. -/
lemma isCentralCoboundary₂_iff (c : G × G → (CatCenter C)ˣ) :
    IsCentralCoboundary₂ c ↔
      ∃ b : G → (CatCenter C)ˣ, ∀ g h : G, c (g, h) = b g * b h / b (g * h) := Iff.rfl

/-- Characterization of `IsCentralCoboundary₂ c` in terms of `centralCoboundary₂`. -/
lemma isCentralCoboundary₂_iff_eq_centralCoboundary₂ (c : G × G → (CatCenter C)ˣ) :
    IsCentralCoboundary₂ c ↔ ∃ b : G → (CatCenter C)ˣ, c = centralCoboundary₂ b :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨b, funext fun ⟨g, h⟩ ↦ hb g h⟩, fun ⟨b, heq⟩ ↦ ⟨b, fun _ _ ↦ heq ▸ rfl⟩⟩

/-- Right normalization of a central `2`-cocycle: `c (g, 1) = c (1, 1)` for all `g : G`. -/
theorem IsCentralCocycle₂.apply_one_right {c : G × G → (CatCenter C)ˣ}
    (hc : IsCentralCocycle₂ c) (g : G) : c (g, 1) = c (1, 1) := by
  have h := hc g 1 1; simp only [mul_one] at h
  exact mul_left_cancel (h.trans (mul_comm (c (1, 1)) (c (g, 1))))

/-- Left normalization of a central `2`-cocycle: `c (1, g) = c (1, 1)` for all `g : G`. -/
theorem IsCentralCocycle₂.apply_one_left {c : G × G → (CatCenter C)ˣ}
    (hc : IsCentralCocycle₂ c) (g : G) : c (1, g) = c (1, 1) := by
  have h := hc 1 1 g; simp only [one_mul] at h; exact mul_left_cancel h.symm

/-- Every central `2`-cocycle takes the same value at `(g, 1)` and `(1, h)`. -/
theorem IsCentralCocycle₂.apply_one_right_eq_apply_one_left {c : G × G → (CatCenter C)ˣ}
    (hc : IsCentralCocycle₂ c) (g h : G) : c (g, 1) = c (1, h) :=
  (hc.apply_one_right g).trans (hc.apply_one_left h).symm

/-- The constant unit function `1` is a central `2`-cocycle. -/
theorem isCentralCocycle₂_one : IsCentralCocycle₂ (1 : G × G → (CatCenter C)ˣ) := fun _ _ _ ↦ by
  simp

/-- Central `2`-cocycles are closed under pointwise multiplication. -/
theorem isCentralCocycle₂_mul {c₁ c₂ : G × G → (CatCenter C)ˣ}
    (hc₁ : IsCentralCocycle₂ c₁) (hc₂ : IsCentralCocycle₂ c₂) : IsCentralCocycle₂ (c₁ * c₂) := by
  intro g h j; simp only [Pi.mul_apply]
  calc c₁ (g * h, j) * c₂ (g * h, j) * (c₁ (g, h) * c₂ (g, h))
      = (c₁ (g * h, j) * c₁ (g, h)) * (c₂ (g * h, j) * c₂ (g, h)) := by ac_rfl
    _ = (c₁ (h, j) * c₁ (g, h * j)) * (c₂ (h, j) * c₂ (g, h * j)) := by rw [hc₁ g h j, hc₂ g h j]
    _ = c₁ (h, j) * c₂ (h, j) * (c₁ (g, h * j) * c₂ (g, h * j)) := by ac_rfl

/-- Central `2`-cocycles are closed under pointwise inversion. -/
theorem isCentralCocycle₂_inv {c : G × G → (CatCenter C)ˣ} (hc : IsCentralCocycle₂ c) :
    IsCentralCocycle₂ c⁻¹ := by
  intro g h j; simp only [Pi.inv_apply]
  rw [mul_comm (c (g * h, j))⁻¹, ← mul_inv_rev, hc g h j, mul_inv_rev, mul_comm]

/-- Every central `2`-coboundary `centralCoboundary₂ b` is a central `2`-cocycle. -/
theorem isCentralCocycle₂_centralCoboundary₂ (b : G → (CatCenter C)ˣ) :
    IsCentralCocycle₂ (centralCoboundary₂ b) := by
  intro g h j; simp only [centralCoboundary₂_apply, div_eq_mul_inv, mul_assoc]
  have hL : b (g * h) * (b j * ((b (g * (h * j)))⁻¹ * (b g * (b h * (b (g * h))⁻¹)))) =
      b g * (b h * (b j * (b (g * (h * j)))⁻¹)) := by
    calc _ = (b (g * h) * (b (g * h))⁻¹) * (b g * (b h * (b j * (b (g * (h * j)))⁻¹))) := by ac_rfl
         _ = _ := by rw [mul_inv_cancel, one_mul]
  have hR : b h * (b j * ((b (h * j))⁻¹ * (b g * (b (h * j) * (b (g * (h * j)))⁻¹)))) =
      b g * (b h * (b j * (b (g * (h * j)))⁻¹)) := by
    calc _ = (b (h * j) * (b (h * j))⁻¹) * (b g * (b h * (b j * (b (g * (h * j)))⁻¹))) := by ac_rfl
         _ = _ := by rw [mul_inv_cancel, one_mul]
  exact hL.trans hR.symm

/-- Every central `2`-coboundary is a central `2`-cocycle. -/
theorem IsCentralCoboundary₂.isCentralCocycle₂ {c : G × G → (CatCenter C)ˣ}
    (hc : IsCentralCoboundary₂ c) : IsCentralCocycle₂ c := by
  rcases (isCentralCoboundary₂_iff_eq_centralCoboundary₂ c).mp hc with ⟨b, rfl⟩
  exact isCentralCocycle₂_centralCoboundary₂ b

/-- Multiplying a central `2`-cocycle by a central `2`-coboundary yields a central `2`-cocycle. -/
theorem isCentralCocycle₂_coboundary_mul {d c : G × G → (CatCenter C)ˣ}
    (hd : IsCentralCoboundary₂ d) (hc : IsCentralCocycle₂ c) : IsCentralCocycle₂ (d * c) :=
  isCentralCocycle₂_mul hd.isCentralCocycle₂ hc

/-- The constant unit function `1` is a central `2`-coboundary. -/
theorem isCentralCoboundary₂_one : IsCentralCoboundary₂ (1 : G × G → (CatCenter C)ˣ) :=
  ⟨1, fun _ _ ↦ by simp⟩

/-- Central `2`-coboundaries are closed under pointwise multiplication. -/
theorem isCentralCoboundary₂_mul {d₁ d₂ : G × G → (CatCenter C)ˣ}
    (hd₁ : IsCentralCoboundary₂ d₁) (hd₂ : IsCentralCoboundary₂ d₂) :
    IsCentralCoboundary₂ (d₁ * d₂) := by
  rw [isCentralCoboundary₂_iff_eq_centralCoboundary₂] at hd₁ hd₂ ⊢
  rcases hd₁ with ⟨b₁, rfl⟩; rcases hd₂ with ⟨b₂, rfl⟩
  exact ⟨b₁ * b₂, (centralCoboundary₂_mul b₁ b₂).symm⟩

/-- Central `2`-coboundaries are closed under pointwise inversion. -/
theorem isCentralCoboundary₂_inv {d : G × G → (CatCenter C)ˣ} (hd : IsCentralCoboundary₂ d) :
    IsCentralCoboundary₂ d⁻¹ := by
  rw [isCentralCoboundary₂_iff_eq_centralCoboundary₂] at hd ⊢
  rcases hd with ⟨b, rfl⟩; exact ⟨b⁻¹, (centralCoboundary₂_inv b).symm⟩

/-- Explicit pentagon coherence identity in `Cat` for `TauCeti.centralCocyclePseudofunctor`. -/
theorem centralCocyclePseudofunctor_pentagon {c : G × G → (CatCenter C)ˣ}
    (hc : IsCentralCocycle₂ c) {a₀ a₁ a₂ a₃ : LocallyDiscrete (SingleObj G)}
    (g : a₀ ⟶ a₁) (h : a₁ ⟶ a₂) (j : a₂ ⟶ a₃) :
    let F := centralCocyclePseudofunctor C c hc.cocycle
    (F.mapComp (g ≫ h) j).hom ≫ (F.mapComp g h).hom ▷ F.map j ≫
        (α_ (F.map g) (F.map h) (F.map j)).hom ≫
        F.map g ◁ (F.mapComp h j).inv ≫ (F.mapComp g (h ≫ j)).inv = 𝟙 _ :=
  (centralUnitIso_associativity_iff C c g.as h.as j.as).2 (hc j.as h.as g.as)

/-- Explicit left-unitor coherence identity in `Cat` for `TauCeti.centralCocyclePseudofunctor`. -/
theorem centralCocyclePseudofunctor_leftUnitor {c : G × G → (CatCenter C)ˣ}
    (hc : IsCentralCocycle₂ c) {a b : LocallyDiscrete (SingleObj G)} (g : a ⟶ b) :
    let F := centralCocyclePseudofunctor C c hc.cocycle
    (F.mapComp (𝟙 a) g).hom ≫ (F.mapId a).hom ▷ F.map g ≫ (λ_ (F.map g)).hom = 𝟙 _ :=
  (centralUnitIso_left_unitor_iff C c (c (1, 1))⁻¹ g.as).2 (by
    rw [hc.apply_one_right g.as, mul_inv_cancel])

/-- Explicit right-unitor coherence identity in `Cat` for `TauCeti.centralCocyclePseudofunctor`. -/
theorem centralCocyclePseudofunctor_rightUnitor {c : G × G → (CatCenter C)ˣ}
    (hc : IsCentralCocycle₂ c) {a b : LocallyDiscrete (SingleObj G)} (g : a ⟶ b) :
    let F := centralCocyclePseudofunctor C c hc.cocycle
    (F.mapComp g (𝟙 b)).hom ≫ F.map g ◁ (F.mapId b).hom ≫ (ρ_ (F.map g)).hom = 𝟙 _ :=
  (centralUnitIso_right_unitor_iff C c (c (1, 1))⁻¹ g.as).2 (by
    rw [hc.apply_one_left g.as, mul_inv_cancel])

/-- Forward object component of `(centralCocyclePseudofunctor C c hc.cocycle).mapId a`. -/
lemma centralCocyclePseudofunctor_mapId_hom_app {c : G × G → (CatCenter C)ˣ}
    (hc : IsCentralCocycle₂ c) (a : LocallyDiscrete (SingleObj G)) (X : C) :
    (((centralCocyclePseudofunctor C c hc.cocycle).mapId a).hom.toNatTrans.app X : X ⟶ X) =
      (((c (1, 1))⁻¹ : (CatCenter C)ˣ) : CatCenter C).app X :=
  centralUnitIso_hom_toNatTrans_app (c (1, 1))⁻¹ X

/-- Inverse object component of `(centralCocyclePseudofunctor C c hc.cocycle).mapId a`. -/
lemma centralCocyclePseudofunctor_mapId_inv_app {c : G × G → (CatCenter C)ˣ}
    (hc : IsCentralCocycle₂ c) (a : LocallyDiscrete (SingleObj G)) (X : C) :
    (((centralCocyclePseudofunctor C c hc.cocycle).mapId a).inv.toNatTrans.app X : X ⟶ X) =
      (c (1, 1) : CatCenter C).app X := by
  rw [centralCocyclePseudofunctor_mapId, centralUnitIso_inv_toNatTrans_app, inv_inv]

/-- Forward object component of `(centralCocyclePseudofunctor C c hc.cocycle).mapComp g h`. -/
lemma centralCocyclePseudofunctor_mapComp_hom_app {c : G × G → (CatCenter C)ˣ}
    (hc : IsCentralCocycle₂ c) {a b d : LocallyDiscrete (SingleObj G)}
    (g : a ⟶ b) (h : b ⟶ d) (X : C) :
    (((centralCocyclePseudofunctor C c hc.cocycle).mapComp g h).hom.toNatTrans.app X : X ⟶ X) =
      (c (h.as, g.as) : CatCenter C).app X :=
  centralUnitIso_hom_toNatTrans_app (c (h.as, g.as)) X

/-- Inverse object component of `(centralCocyclePseudofunctor C c hc.cocycle).mapComp g h`. -/
lemma centralCocyclePseudofunctor_mapComp_inv_app {c : G × G → (CatCenter C)ˣ}
    (hc : IsCentralCocycle₂ c) {a b d : LocallyDiscrete (SingleObj G)}
    (g : a ⟶ b) (h : b ⟶ d) (X : C) :
    (((centralCocyclePseudofunctor C c hc.cocycle).mapComp g h).inv.toNatTrans.app X : X ⟶ X) =
      (((c (h.as, g.as))⁻¹ : (CatCenter C)ˣ) : CatCenter C).app X :=
  centralUnitIso_inv_toNatTrans_app (c (h.as, g.as)) X

end CentralCocycleCoherence

/-! ### 2. Central scalar gauge transformations and classification -/

section CentralGaugeClassification

universe w v u

variable {G : Type u} [Monoid G] {C : Type w} [Category.{v} C]

section GaugeBasic

variable {c c' : G × G → (CatCenter C)ˣ}
  {hc : IsCentralCocycle₂ c} {hc' : IsCentralCocycle₂ c'}

/-- View `TauCeti.centralCocycleStrongTrans` as a `1`-morphism in the functor bicategory
`LocallyDiscrete (SingleObj G) ⥤ᵖ Cat.{v, w}`. -/
@[expose] def centralCocycleStrongTransHom (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h)) :
    centralCocyclePseudofunctor C c hc.cocycle ⟶
      centralCocyclePseudofunctor C c' hc'.cocycle :=
  centralCocycleStrongTrans (hc := hc.cocycle) (hc' := hc'.cocycle) b hb

/-- Object component of `centralCocycleStrongTransHom`. -/
@[simp] lemma centralCocycleStrongTransHom_app (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h))
    (a : LocallyDiscrete (SingleObj G)) :
    (centralCocycleStrongTransHom (hc := hc) (hc' := hc') b hb).app a = 𝟙 (Cat.of C) := rfl

/-- Naturality `2`-isomorphism of `centralCocycleStrongTransHom` (lifting
`TauCeti.centralCocycleStrongTrans`) along `g : a ⟶ a'`. -/
@[simp] lemma centralCocycleStrongTrans_naturality_simp (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h))
    {a a' : LocallyDiscrete (SingleObj G)} (g : a ⟶ a') :
    (centralCocycleStrongTransHom (hc := hc) (hc' := hc') b hb).naturality g =
      centralUnitIso C (b g.as) := rfl

/-- Forward object component of `(centralCocycleStrongTransHom b hb).naturality g` at `X : C`. -/
lemma centralCocycleStrongTrans_naturality_hom_app (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h))
    {a a' : LocallyDiscrete (SingleObj G)} (g : a ⟶ a') (X : C) :
    (((centralCocycleStrongTransHom (hc := hc) (hc' := hc') b hb).naturality g).hom.toNatTrans.app
        X : X ⟶ X) = (b g.as : CatCenter C).app X :=
  centralUnitIso_hom_toNatTrans_app (b g.as) X

/-- Inverse object component of `(centralCocycleStrongTransHom b hb).naturality g` at `X : C`. -/
lemma centralCocycleStrongTrans_naturality_inv_app (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h))
    {a a' : LocallyDiscrete (SingleObj G)} (g : a ⟶ a') (X : C) :
    (((centralCocycleStrongTransHom (hc := hc) (hc' := hc') b hb).naturality g).inv.toNatTrans.app
        X : X ⟶ X) = (((b g.as)⁻¹ : (CatCenter C)ˣ) : CatCenter C).app X :=
  centralUnitIso_inv_toNatTrans_app (b g.as) X

end GaugeBasic

/-- Coboundary condition for the trivial gauge `b = 1`. -/
lemma centralGauge_one_cond (c : G × G → (CatCenter C)ˣ) :
    ∀ g h : G, c (g, h) = (1 : G → (CatCenter C)ˣ) g * (1 : G → (CatCenter C)ˣ) h /
      (1 : G → (CatCenter C)ˣ) (g * h) * c (g, h) := fun _ _ ↦ by simp

/-- Coboundary condition for the pointwise product `b₁ * b₂` of two composable gauges. -/
lemma centralGauge_comp_cond {c₁ c₂ c₃ : G × G → (CatCenter C)ˣ}
    {b₁ b₂ : G → (CatCenter C)ˣ}
    (hb₁ : ∀ g h : G, c₂ (g, h) = b₁ g * b₁ h / b₁ (g * h) * c₁ (g, h))
    (hb₂ : ∀ g h : G, c₃ (g, h) = b₂ g * b₂ h / b₂ (g * h) * c₂ (g, h)) :
    ∀ g h : G, c₃ (g, h) = (b₁ * b₂) g * (b₁ * b₂) h / (b₁ * b₂) (g * h) * c₁ (g, h) := by
  intro g h; rw [hb₂ g h, hb₁ g h]
  simp only [Pi.mul_apply, div_eq_mul_inv, mul_inv_rev]; ac_rfl

/-- Coboundary condition for the pointwise inverse gauge `b⁻¹`. -/
lemma centralGauge_inv_cond {c c' : G × G → (CatCenter C)ˣ} {b : G → (CatCenter C)ˣ}
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h)) :
    ∀ g h : G, c (g, h) = b⁻¹ g * b⁻¹ h / b⁻¹ (g * h) * c' (g, h) := by
  intro g h; rw [hb g h]; simp only [Pi.inv_apply, div_eq_mul_inv, inv_inv]
  calc c (g, h)
      = (b g * (b g)⁻¹) * (b h * (b h)⁻¹) * ((b (g * h))⁻¹ * b (g * h)) * c (g, h) := by simp
    _ = (b g)⁻¹ * (b h)⁻¹ * b (g * h) * (b g * b h * (b (g * h))⁻¹ * c (g, h)) := by ac_rfl

private lemma cat_hom2_heq_of_app {F₁ G₁ F₂ G₂ : Cat.of C ⟶ Cat.of C}
    (hF : F₁ = F₂) (hG : G₁ = G₂) {α : F₁ ⟶ G₁} {β : F₂ ⟶ G₂}
    (h : ∀ X : C, α.toNatTrans.app X ≫ eqToHom (by rw [hG]) =
      eqToHom (by rw [hF]) ≫ β.toNatTrans.app X) : α ≍ β := by
  subst hF; subst hG; refine heq_of_eq ?_; ext X
  simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using h X

private lemma centralCocycleStrongTrans_eq_id {c : G × G → (CatCenter C)ˣ}
    {hc : IsCentralCocycle₂ c} {b : G → (CatCenter C)ˣ}
    {hb : ∀ g h : G, c (g, h) = b g * b h / b (g * h) * c (g, h)} (h1 : b = 1) :
    centralCocycleStrongTransHom (hc := hc) (hc' := hc) b hb =
      𝟙 (centralCocyclePseudofunctor C c hc.cocycle) := by
  subst h1
  refine Pseudofunctor.StrongTrans.ext_of_heq (fun _ ↦ rfl) fun {a b} g ↦ ?_
  refine cat_hom2_heq_of_app rfl rfl fun X ↦ ?_
  change (centralUnitIso C 1).hom.toNatTrans.app X ≫ 𝟙 X =
    𝟙 X ≫ (((ρ_ (𝟙 (Cat.of C))).hom ≫ (λ_ (𝟙 (Cat.of C))).inv).toNatTrans.app X)
  simp only [centralUnitIso_one, Iso.refl_hom, Cat.Hom₂.id_app, Cat.Hom.id_toFunctor,
    Functor.id_obj, Cat.Hom₂.comp_app, Cat.rightUnitor_hom_app, Cat.leftUnitor_inv_app,
    eqToHom_refl, Category.id_comp]

/-- The trivial gauge `b = 1` yields the identity strong transformation on
`TauCeti.centralCocyclePseudofunctor C c hc.cocycle`. -/
theorem centralCocycleStrongTrans_one {c : G × G → (CatCenter C)ˣ} (hc : IsCentralCocycle₂ c) :
    centralCocycleStrongTransHom (hc := hc) (hc' := hc) (1 : G → (CatCenter C)ˣ)
      (centralGauge_one_cond c) = 𝟙 (centralCocyclePseudofunctor C c hc.cocycle) :=
  centralCocycleStrongTrans_eq_id rfl

/-- Vertical composition of two central gauge transformations multiplies their defining scalar
`1`-cochains pointwise. -/
theorem centralCocycleStrongTrans_comp {c₁ c₂ c₃ : G × G → (CatCenter C)ˣ}
    {hc₁ : IsCentralCocycle₂ c₁} {hc₂ : IsCentralCocycle₂ c₂} {hc₃ : IsCentralCocycle₂ c₃}
    (b₁ : G → (CatCenter C)ˣ)
    (hb₁ : ∀ g h : G, c₂ (g, h) = b₁ g * b₁ h / b₁ (g * h) * c₁ (g, h))
    (b₂ : G → (CatCenter C)ˣ)
    (hb₂ : ∀ g h : G, c₃ (g, h) = b₂ g * b₂ h / b₂ (g * h) * c₂ (g, h)) :
    centralCocycleStrongTransHom (hc := hc₁) (hc' := hc₂) b₁ hb₁ ≫
        centralCocycleStrongTransHom (hc := hc₂) (hc' := hc₃) b₂ hb₂ =
      centralCocycleStrongTransHom (hc := hc₁) (hc' := hc₃) (b₁ * b₂)
        (centralGauge_comp_cond hb₁ hb₂) := by
  refine Pseudofunctor.StrongTrans.ext_of_heq (fun _ ↦ rfl) fun {a d} g ↦ ?_
  refine cat_hom2_heq_of_app rfl rfl fun X ↦ ?_
  rw [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom]
  change ((α_ (𝟙 (Cat.of C)) (𝟙 (Cat.of C)) (𝟙 (Cat.of C))).inv ≫
      (centralUnitIso C (b₁ g.as)).hom ▷ 𝟙 (Cat.of C) ≫
      (α_ (𝟙 (Cat.of C)) (𝟙 (Cat.of C)) (𝟙 (Cat.of C))).hom ≫
      𝟙 (Cat.of C) ◁ (centralUnitIso C (b₂ g.as)).hom ≫
      (α_ (𝟙 (Cat.of C)) (𝟙 (Cat.of C)) (𝟙 (Cat.of C))).inv).toNatTrans.app X ≫ 𝟙 X =
    𝟙 X ≫ (centralUnitIso C ((b₁ * b₂) g.as)).hom.toNatTrans.app X
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_app, Cat.associator_inv_app, Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor,
    Functor.comp_obj, Functor.id_map, Functor.id_obj, centralUnitIso_hom_toNatTrans_app,
    Pi.mul_apply, Units.val_mul, CatCenter.mul_app, eqToHom_refl, Category.id_comp,
    Category.comp_id]

section GaugeIso

variable {c c' : G × G → (CatCenter C)ˣ}
  {hc : IsCentralCocycle₂ c} {hc' : IsCentralCocycle₂ c'}

/-- Right inverse law for central gauge transformations. -/
theorem centralCocycleStrongTrans_comp_inv (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h)) :
    centralCocycleStrongTransHom (hc := hc) (hc' := hc') b hb ≫
        centralCocycleStrongTransHom (hc := hc') (hc' := hc) b⁻¹ (centralGauge_inv_cond hb) =
      𝟙 (centralCocyclePseudofunctor C c hc.cocycle) := by
  rw [centralCocycleStrongTrans_comp]; exact centralCocycleStrongTrans_eq_id (mul_inv_cancel b)

/-- Left inverse law for central gauge transformations. -/
theorem centralCocycleStrongTrans_inv_comp (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h)) :
    centralCocycleStrongTransHom (hc := hc') (hc' := hc) b⁻¹ (centralGauge_inv_cond hb) ≫
        centralCocycleStrongTransHom (hc := hc) (hc' := hc') b hb =
      𝟙 (centralCocyclePseudofunctor C c' hc'.cocycle) := by
  rw [centralCocycleStrongTrans_comp]; exact centralCocycleStrongTrans_eq_id (inv_mul_cancel b)

/-- Strict isomorphism in `LocallyDiscrete (SingleObj G) ⥤ᵖ Cat` between cohomologous central
`2`-cocycle pseudofunctors induced by a gauge `1`-cochain `b : G → (CatCenter C)ˣ`. -/
def centralCocycleStrongTransIso (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h)) :
    centralCocyclePseudofunctor C c hc.cocycle ≅ centralCocyclePseudofunctor C c' hc'.cocycle where
  hom := centralCocycleStrongTransHom (hc := hc) (hc' := hc') b hb
  inv := centralCocycleStrongTransHom (hc := hc') (hc' := hc) b⁻¹ (centralGauge_inv_cond hb)
  hom_inv_id := centralCocycleStrongTrans_comp_inv b hb
  inv_hom_id := centralCocycleStrongTrans_inv_comp b hb

/-- Forward morphism of `centralCocycleStrongTransIso`. -/
@[simp] lemma centralCocycleStrongTransIso_hom (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h)) :
    (centralCocycleStrongTransIso (hc := hc) (hc' := hc') b hb).hom =
      centralCocycleStrongTransHom (hc := hc) (hc' := hc') b hb := by rfl

/-- Inverse morphism of `centralCocycleStrongTransIso`. -/
@[simp] lemma centralCocycleStrongTransIso_inv (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h)) :
    (centralCocycleStrongTransIso (hc := hc) (hc' := hc') b hb).inv =
      centralCocycleStrongTransHom (hc := hc') (hc' := hc) b⁻¹ (centralGauge_inv_cond hb) := by rfl

/-- Symmetry of a central gauge isomorphism corresponds to pointwise inversion of the gauge. -/
theorem centralCocycleStrongTransIso_symm (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h)) :
    (centralCocycleStrongTransIso (hc := hc) (hc' := hc') b hb).symm =
      centralCocycleStrongTransIso (hc := hc') (hc' := hc) b⁻¹ (centralGauge_inv_cond hb) :=
  Iso.ext rfl

end GaugeIso

/-- The isomorphism attached to the trivial gauge `1` is `Iso.refl`. -/
theorem centralCocycleStrongTransIso_one {c : G × G → (CatCenter C)ˣ}
    (hc : IsCentralCocycle₂ c) :
    centralCocycleStrongTransIso (hc := hc) (hc' := hc) (1 : G → (CatCenter C)ˣ)
      (centralGauge_one_cond c) = Iso.refl (centralCocyclePseudofunctor C c hc.cocycle) :=
  Iso.ext (centralCocycleStrongTrans_one hc)

/-- Composition of central gauge isomorphisms corresponds to pointwise multiplication of gauges. -/
theorem centralCocycleStrongTransIso_trans {c₁ c₂ c₃ : G × G → (CatCenter C)ˣ}
    {hc₁ : IsCentralCocycle₂ c₁} {hc₂ : IsCentralCocycle₂ c₂} {hc₃ : IsCentralCocycle₂ c₃}
    (b₁ : G → (CatCenter C)ˣ)
    (hb₁ : ∀ g h : G, c₂ (g, h) = b₁ g * b₁ h / b₁ (g * h) * c₁ (g, h))
    (b₂ : G → (CatCenter C)ˣ)
    (hb₂ : ∀ g h : G, c₃ (g, h) = b₂ g * b₂ h / b₂ (g * h) * c₂ (g, h)) :
    centralCocycleStrongTransIso (hc := hc₁) (hc' := hc₂) b₁ hb₁ ≪≫
        centralCocycleStrongTransIso (hc := hc₂) (hc' := hc₃) b₂ hb₂ =
      centralCocycleStrongTransIso (hc := hc₁) (hc' := hc₃) (b₁ * b₂)
        (centralGauge_comp_cond hb₁ hb₂) :=
  Iso.ext (centralCocycleStrongTrans_comp (hc₁ := hc₁) (hc₂ := hc₂) (hc₃ := hc₃) b₁ hb₁ b₂ hb₂)

section Modifications

variable {c c' : G × G → (CatCenter C)ˣ}
  {hc : IsCentralCocycle₂ c} {hc' : IsCentralCocycle₂ c'}

/-- Extract the underlying central endomorphism in `CatCenter C` of a modification between two
central gauge transformations by evaluating at `⟨SingleObj.star G⟩`. -/
def centralGaugeModToCenter {b₁ b₂ : G → (CatCenter C)ˣ}
    {hb₁ : ∀ g h : G, c' (g, h) = b₁ g * b₁ h / b₁ (g * h) * c (g, h)}
    {hb₂ : ∀ g h : G, c' (g, h) = b₂ g * b₂ h / b₂ (g * h) * c (g, h)}
    (Γ : centralCocycleStrongTransHom (hc := hc) (hc' := hc') b₁ hb₁ ⟶
      centralCocycleStrongTransHom (hc := hc) (hc' := hc') b₂ hb₂) :
    CatCenter C :=
  End.of (Γ.as.app ⟨SingleObj.star G⟩).toNatTrans

/-- Naturality equation in `CatCenter C` satisfied by the underlying central element of any
modification between two central gauge transformations. -/
theorem centralGaugeModToCenter_mul {b₁ b₂ : G → (CatCenter C)ˣ}
    {hb₁ : ∀ g h : G, c' (g, h) = b₁ g * b₁ h / b₁ (g * h) * c (g, h)}
    {hb₂ : ∀ g h : G, c' (g, h) = b₂ g * b₂ h / b₂ (g * h) * c (g, h)}
    (Γ : centralCocycleStrongTransHom (hc := hc) (hc' := hc') b₁ hb₁ ⟶
      centralCocycleStrongTransHom (hc := hc) (hc' := hc') b₂ hb₂) (g : G) :
    centralGaugeModToCenter Γ * (b₂ g : CatCenter C) =
      (b₁ g : CatCenter C) * centralGaugeModToCenter Γ := by
  refine CatCenter.ext _ _ fun X ↦ ?_
  let a₀ : LocallyDiscrete (SingleObj G) := ⟨SingleObj.star G⟩
  let m : a₀ ⟶ a₀ := Discrete.mk g
  have h := congrArg (fun k ↦ k.toNatTrans.app X) (Γ.as.naturality m)
  change (Γ.as.app a₀).toNatTrans.app X ≫ (centralUnitIso C (b₂ g)).hom.toNatTrans.app X =
    (centralUnitIso C (b₁ g)).hom.toNatTrans.app X ≫ (Γ.as.app a₀).toNatTrans.app X at h
  rw [centralUnitIso_hom_toNatTrans_app, centralUnitIso_hom_toNatTrans_app] at h
  rw [CatCenter.mul_app, CatCenter.mul_app]
  exact h

/-- Construct a modification between two central gauge transformations from any `z : CatCenter C`
intertwining `b₁` and `b₂`. -/
def centralGaugeModOfCenter {b₁ b₂ : G → (CatCenter C)ˣ}
    {hb₁ : ∀ g h : G, c' (g, h) = b₁ g * b₁ h / b₁ (g * h) * c (g, h)}
    {hb₂ : ∀ g h : G, c' (g, h) = b₂ g * b₂ h / b₂ (g * h) * c (g, h)}
    (z : CatCenter C)
    (hz : ∀ g : G, z * (b₂ g : CatCenter C) = (b₁ g : CatCenter C) * z) :
    centralCocycleStrongTransHom (hc := hc) (hc' := hc') b₁ hb₁ ⟶
      centralCocycleStrongTransHom (hc := hc) (hc' := hc') b₂ hb₂ where
  as :=
    { app := fun _ ↦ Cat.Hom₂.ofNatTrans z.asHom
      naturality := fun {a a'} g ↦ by
        refine Cat.Hom₂.ext ?_; ext X
        have h := congrArg (fun m : CatCenter C ↦ m.app X) (hz g.as)
        have h' : z.app X ≫ (b₂ g.as : CatCenter C).app X =
            (b₁ g.as : CatCenter C).app X ≫ z.app X := by
          erw [← CatCenter.mul_app, ← CatCenter.mul_app]; exact h
        change z.app X ≫ (centralUnitIso C (b₂ g.as)).hom.toNatTrans.app X =
          (centralUnitIso C (b₁ g.as)).hom.toNatTrans.app X ≫ z.app X
        erw [centralUnitIso_hom_toNatTrans_app, centralUnitIso_hom_toNatTrans_app]; exact h' }

/-- Exact classification of modifications between two central gauge transformations as central
elements intertwining `b₁` and `b₂`. -/
def centralGaugeModEquiv (b₁ : G → (CatCenter C)ˣ)
    (hb₁ : ∀ g h : G, c' (g, h) = b₁ g * b₁ h / b₁ (g * h) * c (g, h))
    (b₂ : G → (CatCenter C)ˣ)
    (hb₂ : ∀ g h : G, c' (g, h) = b₂ g * b₂ h / b₂ (g * h) * c (g, h)) :
    (centralCocycleStrongTransHom (hc := hc) (hc' := hc') b₁ hb₁ ⟶
      centralCocycleStrongTransHom (hc := hc) (hc' := hc') b₂ hb₂) ≃
      { z : CatCenter C // ∀ g : G, z * (b₂ g : CatCenter C) = (b₁ g : CatCenter C) * z } where
  toFun Γ := ⟨centralGaugeModToCenter Γ, centralGaugeModToCenter_mul Γ⟩
  invFun z := centralGaugeModOfCenter (hc := hc) (hc' := hc') (hb₁ := hb₁) (hb₂ := hb₂) z.1 z.2
  left_inv Γ := by ext ⟨a⟩ X; cases a; rfl
  right_inv z := by apply Subtype.ext; refine CatCenter.ext _ _ fun X ↦ rfl

/-- Two central gauge transformations between the same central `2`-cocycle pseudofunctors are
`2`-isomorphic (via an invertible modification) if and only if their defining `1`-cochains agree. -/
theorem centralCocycleStrongTrans_iso_iff_eq (b₁ : G → (CatCenter C)ˣ)
    (hb₁ : ∀ g h : G, c' (g, h) = b₁ g * b₁ h / b₁ (g * h) * c (g, h))
    (b₂ : G → (CatCenter C)ˣ)
    (hb₂ : ∀ g h : G, c' (g, h) = b₂ g * b₂ h / b₂ (g * h) * c (g, h)) :
    Nonempty (centralCocycleStrongTransHom (hc := hc) (hc' := hc') b₁ hb₁ ≅
      centralCocycleStrongTransHom (hc := hc) (hc' := hc') b₂ hb₂) ↔ b₁ = b₂ := by
  constructor
  · rintro ⟨e⟩; funext g
    have hmul := centralGaugeModToCenter_mul e.hom g
    have hinv : centralGaugeModToCenter e.inv * centralGaugeModToCenter e.hom = 1 := by
      refine CatCenter.ext _ _ fun X ↦ ?_
      exact congrArg (fun Γ ↦ (Γ.as.app ⟨SingleObj.star G⟩).toNatTrans.app X) e.hom_inv_id
    have hcoe : (b₂ g : CatCenter C) = (b₁ g : CatCenter C) := by
      calc (b₂ g : CatCenter C)
          = (centralGaugeModToCenter e.inv * centralGaugeModToCenter e.hom) *
              (b₂ g : CatCenter C) := by rw [hinv, one_mul]
        _ = centralGaugeModToCenter e.inv *
              ((b₁ g : CatCenter C) * centralGaugeModToCenter e.hom) := by rw [mul_assoc, hmul]
        _ = (b₁ g : CatCenter C) *
              (centralGaugeModToCenter e.inv * centralGaugeModToCenter e.hom) := by ac_rfl
        _ = (b₁ g : CatCenter C) := by rw [hinv, mul_one]
    exact (Units.ext hcoe).symm
  · rintro rfl; exact ⟨Iso.refl _⟩

/-- The endomorphism monoid of any central gauge transformation is canonically isomorphic to
`CatCenter C`. -/
def centralCocycleStrongTransEndMulEquiv (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h)) :
    End (centralCocycleStrongTransHom (hc := hc) (hc' := hc') b hb) ≃* CatCenter C where
  toFun Γ := centralGaugeModToCenter Γ.asHom
  invFun z := End.of (centralGaugeModOfCenter (hc := hc) (hc' := hc') (hb₁ := hb) (hb₂ := hb) z
    (fun g ↦ mul_comm z (b g : CatCenter C)))
  left_inv Γ := by apply End.ext; ext ⟨a⟩ X; cases a; rfl
  right_inv _ := CatCenter.ext _ _ fun _ ↦ rfl
  map_mul' Γ₁ Γ₂ := by
    refine CatCenter.ext _ _ fun X ↦ ?_; rw [End.mul_asHom, CatCenter.mul_app]
    have hcomm := congrArg (fun z : CatCenter C ↦ z.app X)
      (mul_comm (centralGaugeModToCenter Γ₂.asHom) (centralGaugeModToCenter Γ₁.asHom))
    rw [CatCenter.mul_app, CatCenter.mul_app] at hcomm; exact hcomm

/-- Forward action of `centralCocycleStrongTransEndMulEquiv`. -/
@[simp] lemma centralCocycleStrongTransEndMulEquiv_apply (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h))
    (Γ : End (centralCocycleStrongTransHom (hc := hc) (hc' := hc') b hb)) :
    centralCocycleStrongTransEndMulEquiv b hb Γ = centralGaugeModToCenter Γ.asHom := by rfl

/-- The automorphism group of any central gauge transformation is canonically isomorphic to
`(CatCenter C)ˣ`. -/
def centralCocycleStrongTransAutMulEquiv (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h)) :
    Aut (centralCocycleStrongTransHom (hc := hc) (hc' := hc') b hb) ≃* (CatCenter C)ˣ :=
  (Aut.unitsEndEquivAut _).symm.trans (Units.mapEquiv (centralCocycleStrongTransEndMulEquiv b hb))

/-- Forward action of `centralCocycleStrongTransAutMulEquiv` evaluated in `CatCenter C`. -/
@[simp] lemma centralCocycleStrongTransAutMulEquiv_apply_val (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h))
    (e : Aut (centralCocycleStrongTransHom (hc := hc) (hc' := hc') b hb)) :
    ((centralCocycleStrongTransAutMulEquiv b hb e : (CatCenter C)ˣ) : CatCenter C) =
      centralGaugeModToCenter e.asIso.hom := by rfl

end Modifications

/-- A central `1`-cochain `b : G → (CatCenter C)ˣ` defines a self-gauge transformation (`c' = c`)
if and only if `b` is multiplicative (`b (g * h) = b g * b h` for all `g, h : G`). -/
theorem centralGauge_self_iff_isMulHom {c : G × G → (CatCenter C)ˣ} (b : G → (CatCenter C)ˣ) :
    (∀ g h : G, c (g, h) = b g * b h / b (g * h) * c (g, h)) ↔
      ∀ g h : G, b (g * h) = b g * b h := by
  constructor
  · intro hb g h
    have h1 : b g * b h / b (g * h) = 1 := by
      simpa using mul_right_cancel ((hb g h).symm.trans (one_mul (c (g, h))).symm)
    exact (div_eq_one.mp h1).symm
  · intro hmul g h; rw [← hmul g h, div_self', one_mul]

/-- Self-gauge `1`-cochains on any central `2`-cocycle `c` are in canonical bijection with monoid
homomorphisms `G →* (CatCenter C)ˣ`. -/
def centralSelfGaugeEquiv (c : G × G → (CatCenter C)ˣ) :
    { b : G → (CatCenter C)ˣ // ∀ g h : G, c (g, h) = b g * b h / b (g * h) * c (g, h) } ≃
      (G →* (CatCenter C)ˣ) where
  toFun b :=
    { toFun := b.1
      map_one' := by
        have hmul := (centralGauge_self_iff_isMulHom b.1).mp b.2 1 1; rw [one_mul] at hmul
        exact mul_left_cancel (hmul.symm.trans (mul_one (b.1 1)).symm)
      map_mul' := (centralGauge_self_iff_isMulHom b.1).mp b.2 }
  invFun φ := ⟨φ, (centralGauge_self_iff_isMulHom φ).mpr φ.map_mul⟩
  left_inv _ := rfl; right_inv _ := rfl

/-- Evaluation of `centralSelfGaugeEquiv c b` at `g : G`. -/
@[simp] lemma centralSelfGaugeEquiv_apply (c : G × G → (CatCenter C)ˣ)
    (b : { b : G → (CatCenter C)ˣ // ∀ g h : G, c (g, h) = b g * b h / b (g * h) * c (g, h) })
    (g : G) : centralSelfGaugeEquiv c b g = b.1 g := by rfl

/-- Inverse of `centralSelfGaugeEquiv c` evaluated at `φ : G →* (CatCenter C)ˣ`. -/
@[simp] lemma centralSelfGaugeEquiv_symm_apply (c : G × G → (CatCenter C)ˣ)
    (φ : G →* (CatCenter C)ˣ) (g : G) : ((centralSelfGaugeEquiv c).symm φ).1 g = φ g := by rfl

/-- Self-gauge strong endomorphism attached to a monoid homomorphism `φ : G →* (CatCenter C)ˣ`. -/
@[expose] def centralSelfGaugeStrongTrans {c : G × G → (CatCenter C)ˣ} (hc : IsCentralCocycle₂ c)
    (φ : G →* (CatCenter C)ˣ) :
    centralCocyclePseudofunctor C c hc.cocycle ⟶ centralCocyclePseudofunctor C c hc.cocycle :=
  centralCocycleStrongTransHom (hc := hc) (hc' := hc) φ
    ((centralGauge_self_iff_isMulHom (c := c) φ).mpr φ.map_mul)

/-- Naturality of `centralSelfGaugeStrongTrans hc φ` at `g`. -/
@[simp] lemma centralSelfGaugeStrongTrans_naturality {c : G × G → (CatCenter C)ˣ}
    (hc : IsCentralCocycle₂ c) (φ : G →* (CatCenter C)ˣ)
    {a a' : LocallyDiscrete (SingleObj G)} (g : a ⟶ a') :
    (centralSelfGaugeStrongTrans hc φ).naturality g = centralUnitIso C (φ g.as) := rfl

/-- Monoid homomorphism embedding `G →* (CatCenter C)ˣ` into the endomorphism monoid of
`centralCocyclePseudofunctor C c hc.cocycle`. -/
def centralSelfGaugeEndHom {c : G × G → (CatCenter C)ˣ} (hc : IsCentralCocycle₂ c) :
    (G →* (CatCenter C)ˣ) →* End (centralCocyclePseudofunctor C c hc.cocycle) where
  toFun φ := End.of (centralSelfGaugeStrongTrans hc φ)
  map_one' := by apply End.ext; rw [End.one_asHom]; exact centralCocycleStrongTrans_one hc
  map_mul' φ₁ φ₂ := by
    apply End.ext; rw [End.mul_asHom]
    change centralSelfGaugeStrongTrans hc (φ₁ * φ₂) =
      centralSelfGaugeStrongTrans hc φ₂ ≫ centralSelfGaugeStrongTrans hc φ₁
    rw [centralSelfGaugeStrongTrans, centralSelfGaugeStrongTrans, centralSelfGaugeStrongTrans,
      centralCocycleStrongTrans_comp]
    refine Pseudofunctor.StrongTrans.ext_of_heq (fun _ ↦ rfl) fun {a b} g ↦ ?_
    refine cat_hom2_heq_of_app rfl rfl fun X ↦ ?_
    change (centralUnitIso C ((φ₁ * φ₂) g.as)).hom.toNatTrans.app X ≫ 𝟙 X =
      𝟙 X ≫ (centralUnitIso C ((φ₂ * φ₁) g.as)).hom.toNatTrans.app X
    simp [centralUnitIso_hom_toNatTrans_app, mul_comm]

/-- `centralSelfGaugeEndHom hc` is injective. -/
theorem centralSelfGaugeEndHom_injective {c : G × G → (CatCenter C)ˣ} (hc : IsCentralCocycle₂ c) :
    Function.Injective (centralSelfGaugeEndHom hc) := by
  intro φ₁ φ₂ h
  refine MonoidHom.ext fun g ↦ ?_
  let a₀ : LocallyDiscrete (SingleObj G) := ⟨SingleObj.star G⟩
  let m : a₀ ⟶ a₀ := Discrete.mk g
  have h' : centralSelfGaugeStrongTrans hc φ₁ = centralSelfGaugeStrongTrans hc φ₂ :=
    congrArg End.asHom h
  have hnat : ((centralSelfGaugeStrongTrans hc φ₁).naturality m).hom =
      ((centralSelfGaugeStrongTrans hc φ₂).naturality m).hom := by
    have hheq : ((centralSelfGaugeStrongTrans hc φ₁).naturality m).hom ≍
        ((centralSelfGaugeStrongTrans hc φ₂).naturality m).hom := by rw [h']
    exact eq_of_heq hheq
  change (centralUnitIso C (φ₁ g)).hom = (centralUnitIso C (φ₂ g)).hom at hnat
  exact centralUnitIso_hom_inj.mp hnat

/-- Group homomorphism embedding `G →* (CatCenter C)ˣ` into the automorphism group of
`centralCocyclePseudofunctor C c hc.cocycle`. -/
def centralSelfGaugeAutHom {c : G × G → (CatCenter C)ˣ} (hc : IsCentralCocycle₂ c) :
    (G →* (CatCenter C)ˣ) →* Aut (centralCocyclePseudofunctor C c hc.cocycle) where
  toFun φ := Aut.of (centralCocycleStrongTransIso (hc := hc) (hc' := hc) φ
    ((centralGauge_self_iff_isMulHom (c := c) φ).mpr φ.map_mul))
  map_one' := by
    apply Aut.ext; rw [Aut.one_asIso]; exact Iso.ext (centralCocycleStrongTrans_one hc)
  map_mul' φ₁ φ₂ := by
    apply Aut.ext; rw [Aut.mul_asIso]; refine Iso.ext ?_
    exact congrArg End.asHom ((centralSelfGaugeEndHom hc).map_mul φ₁ φ₂)

/-- `centralSelfGaugeAutHom hc` is injective. -/
theorem centralSelfGaugeAutHom_injective {c : G × G → (CatCenter C)ˣ} (hc : IsCentralCocycle₂ c) :
    Function.Injective (centralSelfGaugeAutHom hc) := by
  intro φ₁ φ₂ h
  exact centralSelfGaugeEndHom_injective hc (End.ext (congrArg Iso.hom (congrArg Aut.asIso h)))

end CentralGaugeClassification

/-! ### 3. Contravariant central-cocycle presheaves and bicategorical Yoneda bridge -/

section PresheafYonedaBridge

universe u

variable (G : Type u) [Monoid G]

/-- Every two parallel `2`-morphisms in `(LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ` are equal. -/
lemma op_locallyDiscrete_hom2_eq {a b : (LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ}
    {f g : a ⟶ b} (η₁ η₂ : f ⟶ g) : η₁ = η₂ := by
  cases η₁; cases η₂; exact congrArg Bicategory.Opposite.Hom2.op2' (Subsingleton.elim _ _)

/-- Strict pseudofunctor isomorphism `(LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ ⥤ᵖ
LocallyDiscrete (SingleObj G)` sending `k ↦ Discrete.mk (MulOpposite.unop k.unop.as)`. -/
@[expose] def singleObjOpToLocallyDiscrete :
    (LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ ⥤ᵖ LocallyDiscrete (SingleObj G) where
  obj _ := LocallyDiscrete.mk (SingleObj.star G)
  map k := Discrete.mk (MulOpposite.unop k.unop.as)
  map₂ {a b _ _} η := eqToHom (congrArg (fun (x : unop b ⟶ unop a) ↦
    Discrete.mk (MulOpposite.unop x.as)) (LocallyDiscrete.eq_of_hom η.unop2))
  mapId _ := Iso.refl _; mapComp _ _ := Iso.refl _
  map₂_id _ := Subsingleton.elim _ _; map₂_comp _ _ := Subsingleton.elim _ _
  map₂_whisker_left _ _ _ _ := Subsingleton.elim _ _; map₂_whisker_right _ _ :=
    Subsingleton.elim _ _
  map₂_associator _ _ _ := Subsingleton.elim _ _; map₂_left_unitor _ := Subsingleton.elim _ _
  map₂_right_unitor _ := Subsingleton.elim _ _

/-- Strict inverse pseudofunctor `LocallyDiscrete (SingleObj G) ⥤ᵖ
(LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ` sending `g ↦ (Discrete.mk (MulOpposite.op g.as)).op`. -/
@[expose] def locallyDiscreteToSingleObjOp :
    LocallyDiscrete (SingleObj G) ⥤ᵖ (LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ where
  obj _ := op (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
  map g := Quiver.Hom.op (Discrete.mk (MulOpposite.op g.as) :
    LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ) ⟶ LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
  map₂ {a b f g} η := eqToHom (by have h : f = g := LocallyDiscrete.eq_of_hom η; subst h; rfl)
  mapId _ := Iso.refl _; mapComp _ _ := Iso.refl _
  map₂_id _ := op_locallyDiscrete_hom2_eq G _ _; map₂_comp _ _ := op_locallyDiscrete_hom2_eq G _ _
  map₂_whisker_left _ _ _ _ := op_locallyDiscrete_hom2_eq G _ _
  map₂_whisker_right _ _ := op_locallyDiscrete_hom2_eq G _ _
  map₂_associator _ _ _ := op_locallyDiscrete_hom2_eq G _ _
  map₂_left_unitor _ := op_locallyDiscrete_hom2_eq G _ _
  map₂_right_unitor _ := op_locallyDiscrete_hom2_eq G _ _

/-- Object action of `singleObjOpToLocallyDiscrete G`. -/
@[simp] lemma singleObjOpToLocallyDiscrete_obj (a : (LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ) :
    (singleObjOpToLocallyDiscrete G).obj a = LocallyDiscrete.mk (SingleObj.star G) := rfl

/-- `1`-morphism action of `singleObjOpToLocallyDiscrete G`. -/
@[simp] lemma singleObjOpToLocallyDiscrete_map {a b : (LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ}
    (k : a ⟶ b) :
    (singleObjOpToLocallyDiscrete G).map k = Discrete.mk (MulOpposite.unop k.unop.as) := rfl

/-- Unit comparison of `singleObjOpToLocallyDiscrete G`. -/
@[simp] lemma singleObjOpToLocallyDiscrete_mapId (a : (LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ) :
    (singleObjOpToLocallyDiscrete G).mapId a = Iso.refl _ := rfl

/-- Composition comparison of `singleObjOpToLocallyDiscrete G`. -/
@[simp] lemma singleObjOpToLocallyDiscrete_mapComp {a b d : (LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ}
    (k₁ : a ⟶ b) (k₂ : b ⟶ d) : (singleObjOpToLocallyDiscrete G).mapComp k₁ k₂ = Iso.refl _ := rfl

/-- `singleObjOpToLocallyDiscrete G` and `locallyDiscreteToSingleObjOp G` are mutually inverse
on `1`-morphisms (first composite). -/
lemma locallyDiscreteToSingleObjOp_map_singleObjOpToLocallyDiscrete_map
    (k : op (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ)) ⟶
      op (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))) :
    (locallyDiscreteToSingleObjOp G).map ((singleObjOpToLocallyDiscrete G).map k) = k := rfl

/-- `singleObjOpToLocallyDiscrete G` and `locallyDiscreteToSingleObjOp G` are mutually inverse
on `1`-morphisms (second composite). -/
lemma singleObjOpToLocallyDiscrete_map_locallyDiscreteToSingleObjOp_map
    (g : LocallyDiscrete.mk (SingleObj.star G) ⟶ LocallyDiscrete.mk (SingleObj.star G)) :
    (singleObjOpToLocallyDiscrete G).map ((locallyDiscreteToSingleObjOp G).map g) = g := rfl

variable {G}

/-- Contravariant `Cat`-valued pseudofunctor `(LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ ⥤ᵖ Cat.{u, u}`
representing `TauCeti.centralCocyclePseudofunctor` on the opposite locally discrete one-object
bicategory. -/
@[expose] def centralCocyclePresheaf (C : Type u) [Category.{u} C]
    (c : G × G → (CatCenter C)ˣ) (hc : IsCentralCocycle₂ c) :
    (LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ ⥤ᵖ Cat.{u, u} where
  obj _ := Cat.of C
  map _ := 𝟙 (Cat.of C)
  map₂ {a b k₁ k₂} η := eqToHom (by
    have h : k₁ = k₂ := Quiver.Hom.unop_inj (LocallyDiscrete.eq_of_hom η.unop2); subst h; rfl)
  mapId _ := centralUnitIso C (c (1, 1))⁻¹
  mapComp k₁ k₂ := centralUnitIso C (c (MulOpposite.unop k₂.unop.as, MulOpposite.unop k₁.unop.as))
  map₂_id _ := rfl
  map₂_comp {a b k₁ k₂ k₃} η₁ η₂ := by
    have h₁ : k₁ = k₂ := Quiver.Hom.unop_inj (LocallyDiscrete.eq_of_hom η₁.unop2)
    have h₂ : k₂ = k₃ := Quiver.Hom.unop_inj (LocallyDiscrete.eq_of_hom η₂.unop2)
    subst h₁; subst h₂; simp only [eqToHom_refl, Category.comp_id]
  map₂_whisker_left {a b d} f {k₁ k₂} η := by
    have h : k₁ = k₂ := Quiver.Hom.unop_inj (LocallyDiscrete.eq_of_hom η.unop2); subst h
    have hη : η = 𝟙 k₁ := op_locallyDiscrete_hom2_eq G η (𝟙 k₁); subst hη; simp
  map₂_whisker_right {a b d} {k₁ k₂} η f := by
    have h : k₁ = k₂ := Quiver.Hom.unop_inj (LocallyDiscrete.eq_of_hom η.unop2); subst h
    have hη : η = 𝟙 k₁ := op_locallyDiscrete_hom2_eq G η (𝟙 k₁); subst hη; simp
  map₂_associator k₁ k₂ k₃ := (centralCocyclePseudofunctor C c hc.cocycle).map₂_associator
    ((singleObjOpToLocallyDiscrete G).map k₁) ((singleObjOpToLocallyDiscrete G).map k₂)
    ((singleObjOpToLocallyDiscrete G).map k₃)
  map₂_left_unitor k := (centralCocyclePseudofunctor C c hc.cocycle).map₂_left_unitor
    ((singleObjOpToLocallyDiscrete G).map k)
  map₂_right_unitor k := (centralCocyclePseudofunctor C c hc.cocycle).map₂_right_unitor
    ((singleObjOpToLocallyDiscrete G).map k)

variable {C : Type u} [Category.{u} C]

/-- Object action of `centralCocyclePresheaf C c hc`. -/
@[simp] lemma centralCocyclePresheaf_obj {c : G × G → (CatCenter C)ˣ} (hc : IsCentralCocycle₂ c)
    (a : (LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ) :
    (centralCocyclePresheaf C c hc).obj a = Cat.of C := rfl

/-- `1`-morphism action of `centralCocyclePresheaf C c hc`. -/
@[simp] lemma centralCocyclePresheaf_map {c : G × G → (CatCenter C)ˣ} (hc : IsCentralCocycle₂ c)
    {a b : (LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ} (k : a ⟶ b) :
    (centralCocyclePresheaf C c hc).map k = 𝟙 (Cat.of C) := rfl

/-- Unit comparison of `centralCocyclePresheaf C c hc`. -/
@[simp] lemma centralCocyclePresheaf_mapId {c : G × G → (CatCenter C)ˣ} (hc : IsCentralCocycle₂ c)
    (a : (LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ) :
    (centralCocyclePresheaf C c hc).mapId a = centralUnitIso C (c (1, 1))⁻¹ := rfl

/-- Composition comparison of `centralCocyclePresheaf C c hc`. -/
@[simp] lemma centralCocyclePresheaf_mapComp {c : G × G → (CatCenter C)ˣ} (hc : IsCentralCocycle₂ c)
    {a b d : (LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ} (k₁ : a ⟶ b) (k₂ : b ⟶ d) :
    (centralCocyclePresheaf C c hc).mapComp k₁ k₂ =
      centralUnitIso C (c (MulOpposite.unop k₂.unop.as, MulOpposite.unop k₁.unop.as)) := rfl

/-- Helper `Cat.Hom₂` `= ` for `centralCocyclePresheafCompIso` unit comparison. -/
private lemma comp_mapId_hom_app (c : G × G → (CatCenter C)ˣ) (hc : IsCentralCocycle₂ c)
    (a : (LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ) (X : C) :
    ((((singleObjOpToLocallyDiscrete G).comp
        (centralCocyclePseudofunctor C c hc.cocycle)).mapId a).hom.toNatTrans.app X : X ⟶ X) =
      (centralUnitIso C (c (1, 1))⁻¹).hom.toNatTrans.app X := by
  change ((centralCocyclePseudofunctor C c hc.cocycle).map₂
      (𝟙 (𝟙 ((singleObjOpToLocallyDiscrete G).obj a))) ≫
      (centralUnitIso C (c (1, 1))⁻¹).hom).toNatTrans.app X = _
  rw [PrelaxFunctor.map₂_id]
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.id_app, Category.id_comp]

private lemma comp_mapComp_hom_app (c : G × G → (CatCenter C)ˣ) (hc : IsCentralCocycle₂ c)
    {a b d : (LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ} (k₁ : a ⟶ b) (k₂ : b ⟶ d) (X : C) :
    ((((singleObjOpToLocallyDiscrete G).comp
        (centralCocyclePseudofunctor C c hc.cocycle)).mapComp k₁ k₂).hom.toNatTrans.app X :
        X ⟶ X) =
      (centralUnitIso C (c (MulOpposite.unop k₂.unop.as,
        MulOpposite.unop k₁.unop.as))).hom.toNatTrans.app X := by
  change ((centralCocyclePseudofunctor C c hc.cocycle).map₂
      (𝟙 ((singleObjOpToLocallyDiscrete G).map k₁ ≫ (singleObjOpToLocallyDiscrete G).map k₂)) ≫
      (centralUnitIso C (c (MulOpposite.unop k₂.unop.as,
        MulOpposite.unop k₁.unop.as))).hom).toNatTrans.app X = _
  rw [PrelaxFunctor.map₂_id]
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.id_app, Category.id_comp]

private lemma pseudofunctor_eq_of_fields {B D : Type*} [Bicategory B] [Bicategory D]
    {F G : B ⥤ᵖ D}
    (hobj : F.obj = G.obj)
    (hmap : ∀ a b, HEq (F.map (X := a) (Y := b)) (G.map (X := a) (Y := b)))
    (hmap₂ : ∀ a b f g, HEq (F.map₂ (a := a) (b := b) (f := f) (g := g))
      (G.map₂ (a := a) (b := b) (f := f) (g := g)))
    (hmapId : ∀ a, HEq (F.mapId a) (G.mapId a))
    (hmapComp : ∀ a b d f g, HEq (F.mapComp (a := a) (b := b) (c := d) f g)
      (G.mapComp (a := a) (b := b) (c := d) f g)) : F = G := by
  rcases F with ⟨⟨⟨⟨o₁, m₁⟩, m₂₁⟩, _, _⟩, id₁, cp₁, _, _, _, _, _⟩
  rcases G with ⟨⟨⟨⟨o₂, m₂⟩, m₂₂⟩, _, _⟩, id₂, cp₂, _, _, _, _, _⟩
  dsimp only at hobj; subst hobj
  have hm : @m₁ = @m₂ := by funext a b; exact eq_of_heq (hmap a b)
  subst hm
  have hm₂ : @m₂₁ = @m₂₂ := by funext a b f g; exact eq_of_heq (hmap₂ a b f g)
  subst hm₂
  have hid : @id₁ = @id₂ := by funext a; exact eq_of_heq (hmapId a)
  subst hid
  have hcp : @cp₁ = @cp₂ := by funext a b d f g; exact eq_of_heq (hmapComp a b d f g)
  subst hcp; rfl

/-- Strict equality identifying `centralCocyclePresheaf C c hc` with the pseudofunctor composite
`(singleObjOpToLocallyDiscrete G).comp (centralCocyclePseudofunctor C c hc.cocycle)`. -/
theorem centralCocyclePresheaf_eq_comp (c : G × G → (CatCenter C)ˣ) (hc : IsCentralCocycle₂ c) :
    centralCocyclePresheaf C c hc =
      (singleObjOpToLocallyDiscrete G).comp (centralCocyclePseudofunctor C c hc.cocycle) := by
  refine pseudofunctor_eq_of_fields rfl (fun _ _ ↦ HEq.rfl) ?_ ?_ ?_
  · intro a b k₁ k₂; refine heq_of_eq (funext fun η ↦ ?_)
    have hk : k₁ = k₂ := Quiver.Hom.unop_inj (LocallyDiscrete.eq_of_hom η.unop2); subst hk
    have hη : η = 𝟙 k₁ := op_locallyDiscrete_hom2_eq G η (𝟙 k₁); subst hη
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  · intro a
    exact heq_of_eq
      (Iso.ext (Cat.Hom₂.ext (NatTrans.ext (funext (comp_mapId_hom_app c hc a))))).symm
  · intro a b d k₁ k₂
    exact heq_of_eq
      (Iso.ext (Cat.Hom₂.ext (NatTrans.ext (funext (comp_mapComp_hom_app c hc k₁ k₂))))).symm

/-- Comparison isomorphism identifying `centralCocyclePresheaf C c hc` with
`(singleObjOpToLocallyDiscrete G).comp (centralCocyclePseudofunctor C c hc.cocycle)`. -/
def centralCocyclePresheafCompIso (c : G × G → (CatCenter C)ˣ) (hc : IsCentralCocycle₂ c) :
    centralCocyclePresheaf C c hc ≅
      (singleObjOpToLocallyDiscrete G).comp (centralCocyclePseudofunctor C c hc.cocycle) :=
  eqToIso (centralCocyclePresheaf_eq_comp c hc)

section PresheafGauge

variable {c c' : G × G → (CatCenter C)ˣ}
  {hc : IsCentralCocycle₂ c} {hc' : IsCentralCocycle₂ c'}

/-- Pullback of `TauCeti.centralCocycleStrongTrans` along `singleObjOpToLocallyDiscrete G`,
yielding a strong transformation between contravariant central-cocycle presheaves. -/
@[expose] def centralCocyclePresheafStrongTrans (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h)) :
    centralCocyclePresheaf C c hc ⟶ centralCocyclePresheaf C c' hc' where
  app _ := 𝟙 (Cat.of C)
  naturality k := centralUnitIso C (b (MulOpposite.unop k.unop.as))
  naturality_naturality {a b'} {k₁ k₂} η := by
    have hkeq : k₁ = k₂ := Quiver.Hom.unop_inj (LocallyDiscrete.eq_of_hom η.unop2); subst hkeq
    have hη : η = 𝟙 k₁ := op_locallyDiscrete_hom2_eq G η (𝟙 k₁); subst hη
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun (X : C) ↦ ?_))
    change 𝟙 X ≫ (centralUnitIso C (b (MulOpposite.unop k₁.unop.as))).hom.toNatTrans.app X =
      (centralUnitIso C (b (MulOpposite.unop k₁.unop.as))).hom.toNatTrans.app X ≫ 𝟙 X
    erw [Category.id_comp, Category.comp_id]
  naturality_id _ :=
    (centralCocycleStrongTrans (hc := hc.cocycle) (hc' := hc'.cocycle) b hb).naturality_id
      (LocallyDiscrete.mk (SingleObj.star G))
  naturality_comp k₁ k₂ :=
    (centralCocycleStrongTrans (hc := hc.cocycle) (hc' := hc'.cocycle) b hb).naturality_comp
      ((singleObjOpToLocallyDiscrete G).map k₁) ((singleObjOpToLocallyDiscrete G).map k₂)

/-- Object component of `centralCocyclePresheafStrongTrans`. -/
@[simp] lemma centralCocyclePresheafStrongTrans_app (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h))
    (a : (LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ) :
    (centralCocyclePresheafStrongTrans (hc := hc) (hc' := hc') b hb).app a = 𝟙 (Cat.of C) := rfl

/-- Naturality `2`-isomorphism of `centralCocyclePresheafStrongTrans` along `k : a ⟶ a'`. -/
@[simp] lemma centralCocyclePresheafStrongTrans_naturality (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h))
    {a a' : (LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ} (k : a ⟶ a') :
    (centralCocyclePresheafStrongTrans (hc := hc) (hc' := hc') b hb).naturality k =
      centralUnitIso C (b (MulOpposite.unop k.unop.as)) := rfl

end PresheafGauge

/-- Vertical composition of pulled-back central gauge transformations multiplies their `1`-cochains
pointwise. -/
theorem centralCocyclePresheafStrongTrans_comp {c₁ c₂ c₃ : G × G → (CatCenter C)ˣ}
    {hc₁ : IsCentralCocycle₂ c₁} {hc₂ : IsCentralCocycle₂ c₂} {hc₃ : IsCentralCocycle₂ c₃}
    (b₁ : G → (CatCenter C)ˣ)
    (hb₁ : ∀ g h : G, c₂ (g, h) = b₁ g * b₁ h / b₁ (g * h) * c₁ (g, h))
    (b₂ : G → (CatCenter C)ˣ)
    (hb₂ : ∀ g h : G, c₃ (g, h) = b₂ g * b₂ h / b₂ (g * h) * c₂ (g, h)) :
    centralCocyclePresheafStrongTrans (hc := hc₁) (hc' := hc₂) b₁ hb₁ ≫
        centralCocyclePresheafStrongTrans (hc := hc₂) (hc' := hc₃) b₂ hb₂ =
      centralCocyclePresheafStrongTrans (hc := hc₁) (hc' := hc₃) (b₁ * b₂)
        (centralGauge_comp_cond hb₁ hb₂) := by
  refine Pseudofunctor.StrongTrans.ext_of_heq (fun _ ↦ rfl) fun {a d} k ↦ ?_
  refine cat_hom2_heq_of_app rfl rfl fun X ↦ ?_
  rw [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom]
  change ((α_ (𝟙 (Cat.of C)) (𝟙 (Cat.of C)) (𝟙 (Cat.of C))).inv ≫
      (centralUnitIso C (b₁ (MulOpposite.unop k.unop.as))).hom ▷ 𝟙 (Cat.of C) ≫
      (α_ (𝟙 (Cat.of C)) (𝟙 (Cat.of C)) (𝟙 (Cat.of C))).hom ≫
      𝟙 (Cat.of C) ◁ (centralUnitIso C (b₂ (MulOpposite.unop k.unop.as))).hom ≫
      (α_ (𝟙 (Cat.of C)) (𝟙 (Cat.of C)) (𝟙 (Cat.of C))).inv).toNatTrans.app X ≫ 𝟙 X =
    𝟙 X ≫ (centralUnitIso C ((b₁ * b₂) (MulOpposite.unop k.unop.as))).hom.toNatTrans.app X
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_app, Cat.associator_inv_app, Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor,
    Functor.comp_obj, Functor.id_map, Functor.id_obj, centralUnitIso_hom_toNatTrans_app,
    Pi.mul_apply, Units.val_mul, CatCenter.mul_app, eqToHom_refl, Category.id_comp,
    Category.comp_id]

private lemma centralCocyclePresheafStrongTrans_eq_id {c : G × G → (CatCenter C)ˣ}
    {hc : IsCentralCocycle₂ c} {b : G → (CatCenter C)ˣ}
    {hb : ∀ g h : G, c (g, h) = b g * b h / b (g * h) * c (g, h)} (h1 : b = 1) :
    centralCocyclePresheafStrongTrans (hc := hc) (hc' := hc) b hb =
      𝟙 (centralCocyclePresheaf C c hc) := by
  subst h1
  refine Pseudofunctor.StrongTrans.ext_of_heq (fun _ ↦ rfl) fun {a d} k ↦ ?_
  refine cat_hom2_heq_of_app rfl rfl fun X ↦ ?_
  change (centralUnitIso C 1).hom.toNatTrans.app X ≫ 𝟙 X =
    𝟙 X ≫ (((ρ_ (𝟙 (Cat.of C))).hom ≫ (λ_ (𝟙 (Cat.of C))).inv).toNatTrans.app X)
  simp only [centralUnitIso_one, Iso.refl_hom, Cat.Hom₂.id_app, Cat.Hom.id_toFunctor,
    Functor.id_obj, Cat.Hom₂.comp_app, Cat.rightUnitor_hom_app, Cat.leftUnitor_inv_app,
    eqToHom_refl, Category.id_comp]

/-- Strict isomorphism in `(LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ ⥤ᵖ Cat.{u, u}` induced by a
central gauge transformation `b`. -/
def centralCocyclePresheafStrongTransIso {c c' : G × G → (CatCenter C)ˣ}
    {hc : IsCentralCocycle₂ c} {hc' : IsCentralCocycle₂ c'} (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h)) :
    centralCocyclePresheaf C c hc ≅ centralCocyclePresheaf C c' hc' where
  hom := centralCocyclePresheafStrongTrans (hc := hc) (hc' := hc') b hb
  inv := centralCocyclePresheafStrongTrans (hc := hc') (hc' := hc) b⁻¹ (centralGauge_inv_cond hb)
  hom_inv_id := by rw [centralCocyclePresheafStrongTrans_comp]; exact
    centralCocyclePresheafStrongTrans_eq_id (mul_inv_cancel b)
  inv_hom_id := by rw [centralCocyclePresheafStrongTrans_comp]; exact
    centralCocyclePresheafStrongTrans_eq_id (inv_mul_cancel b)

variable (C)

/-- Canonical Yoneda evaluation natural isomorphism
`yonedaLift _ (centralCocyclePresheaf C c hc) ⋙ yonedaEval _ (centralCocyclePresheaf C c hc) ≅
𝟭 C`, whose component at `X : C` is the central unit automorphism `((c (1, 1))⁻¹).app X`. -/
@[expose] def centralCocycleYonedaEvalIso (c : G × G → (CatCenter C)ˣ)
    (hc : IsCentralCocycle₂ c) :
    Bicategory.yonedaLift (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
        (centralCocyclePresheaf C c hc) ⋙
      Bicategory.yonedaEval (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
        (centralCocyclePresheaf C c hc) ≅ 𝟭 C :=
  Bicategory.yonedaLemmaCounitIso (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
    (centralCocyclePresheaf C c hc)

/-- Forward component of `centralCocycleYonedaEvalIso` at `X : C`, evaluating explicitly to
`(((c (1, 1))⁻¹ : (CatCenter C)ˣ) : CatCenter C).app X`. -/
@[simp] lemma centralCocycle_yonedaEval_iso_hom_app (c : G × G → (CatCenter C)ˣ)
    (hc : IsCentralCocycle₂ c) (X : C) :
    ((centralCocycleYonedaEvalIso C c hc).hom.app X : X ⟶ X) =
      (((c (1, 1))⁻¹ : (CatCenter C)ˣ) : CatCenter C).app X := by
  change (((centralCocyclePresheaf C c hc).mapId
    (op (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ)))).hom.toNatTrans.app X : X ⟶ X) = _
  rw [centralCocyclePresheaf_mapId, centralUnitIso_hom_toNatTrans_app]

/-- Inverse component of `centralCocycleYonedaEvalIso` at `X : C`, evaluating explicitly to
`(c (1, 1) : CatCenter C).app X`. -/
@[simp] lemma centralCocycle_yonedaEval_iso_inv_app (c : G × G → (CatCenter C)ˣ)
    (hc : IsCentralCocycle₂ c) (X : C) :
    ((centralCocycleYonedaEvalIso C c hc).inv.app X : X ⟶ X) =
      (c (1, 1) : CatCenter C).app X := by
  change (((centralCocyclePresheaf C c hc).mapId
    (op (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ)))).inv.toNatTrans.app X : X ⟶ X) = _
  rw [centralCocyclePresheaf_mapId, centralUnitIso_inv_toNatTrans_app, inv_inv]

/-- Full bicategorical Yoneda equivalence
`(yoneda.obj (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ)) ⟶ centralCocyclePresheaf C c hc) ≌ C`. -/
@[expose] def centralCocycleYonedaEquiv (c : G × G → (CatCenter C)ˣ) (hc : IsCentralCocycle₂ c) :
    (Bicategory.yoneda.obj (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ)) ⟶
      centralCocyclePresheaf C c hc) ≌ C :=
  Bicategory.yonedaLemmaEquiv (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
    (centralCocyclePresheaf C c hc)

/-- Forward functor of `centralCocycleYonedaEquiv` is `Bicategory.yonedaEval`. -/
@[simp] lemma centralCocycleYonedaEquiv_functor (c : G × G → (CatCenter C)ˣ)
    (hc : IsCentralCocycle₂ c) :
    (centralCocycleYonedaEquiv C c hc).functor =
      Bicategory.yonedaEval (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
        (centralCocyclePresheaf C c hc) := rfl

/-- Inverse functor of `centralCocycleYonedaEquiv` is `Bicategory.yonedaLift`. -/
@[simp] lemma centralCocycleYonedaEquiv_inverse (c : G × G → (CatCenter C)ˣ)
    (hc : IsCentralCocycle₂ c) :
    (centralCocycleYonedaEquiv C c hc).inverse =
      Bicategory.yonedaLift (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
        (centralCocyclePresheaf C c hc) := rfl

/-- Counit isomorphism of `centralCocycleYonedaEquiv` is `centralCocycleYonedaEvalIso`. -/
@[simp] lemma centralCocycleYonedaEquiv_counitIso (c : G × G → (CatCenter C)ˣ)
    (hc : IsCentralCocycle₂ c) :
    (centralCocycleYonedaEquiv C c hc).counitIso = centralCocycleYonedaEvalIso C c hc := rfl

/-- Explicit forward naturality component of `Bicategory.yonedaLiftObj` on
`centralCocyclePresheaf C c hc`, evaluating at `(k, f)` to
`(c (MulOpposite.unop k.unop.as, MulOpposite.unop f.as) : CatCenter C).app X`. -/
theorem centralCocycle_yonedaLiftObj_naturality_hom_app (c : G × G → (CatCenter C)ˣ)
    (hc : IsCentralCocycle₂ c) (X : C) {a b : (LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ}
    (k : a ⟶ b) (f : unop a ⟶ LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ)) :
    ((((Bicategory.yonedaLiftObj (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
        (centralCocyclePresheaf C c hc) X).naturality k).hom).toNatTrans.app f : X ⟶ X) =
      (c (MulOpposite.unop k.unop.as, MulOpposite.unop f.as) : CatCenter C).app X := by
  change ((((centralCocyclePresheaf C c hc).mapComp f.op k).hom).toNatTrans.app X : X ⟶ X) = _
  rw [centralCocyclePresheaf_mapComp, centralUnitIso_hom_toNatTrans_app]; rfl

/-- Explicit inverse naturality component of `Bicategory.yonedaLiftObj` on
`centralCocyclePresheaf C c hc`, evaluating at `(k, f)` to
`((c (MulOpposite.unop k.unop.as, MulOpposite.unop f.as))⁻¹ : CatCenter C).app X`. -/
theorem centralCocycle_yonedaLiftObj_naturality_inv_app (c : G × G → (CatCenter C)ˣ)
    (hc : IsCentralCocycle₂ c) (X : C) {a b : (LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ}
    (k : a ⟶ b) (f : unop a ⟶ LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ)) :
    ((((Bicategory.yonedaLiftObj (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
        (centralCocyclePresheaf C c hc) X).naturality k).inv).toNatTrans.app f : X ⟶ X) =
      (((c (MulOpposite.unop k.unop.as, MulOpposite.unop f.as))⁻¹ : (CatCenter C)ˣ) :
        CatCenter C).app X := by
  change ((((centralCocyclePresheaf C c hc).mapComp f.op k).inv).toNatTrans.app X : X ⟶ X) = _
  rw [centralCocyclePresheaf_mapComp, centralUnitIso_inv_toNatTrans_app]; rfl

variable {C}

section PostcompYoneda

variable {c c' : G × G → (CatCenter C)ˣ}
  {hc : IsCentralCocycle₂ c} {hc' : IsCentralCocycle₂ c'}

/-- Compatibility of `Bicategory.yonedaEval` with postcomposition along a pulled-back central
gauge transformation `centralCocyclePresheafStrongTrans b hb`. -/
def centralCocyclePostcompYonedaEvalIso (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h)) :
    Bicategory.postcomp (Bicategory.yoneda.obj (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ)))
        (centralCocyclePresheafStrongTrans (hc := hc) (hc' := hc') b hb) ⋙
      Bicategory.yonedaEval (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
        (centralCocyclePresheaf C c' hc') ≅
      Bicategory.yonedaEval (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
        (centralCocyclePresheaf C c hc) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {η θ} Γ ↦ by
    change (Γ.as.app (op (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))) ▷
          𝟙 (Cat.of C)).toNatTrans.app (𝟙 (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))) ≫ 𝟙 _ =
      𝟙 _ ≫ (Γ.as.app (op (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ)))).toNatTrans.app
        (𝟙 (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ)))
    erw [Cat.whiskerRight_app]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Forward component of `centralCocyclePostcompYonedaEvalIso` is the identity. -/
@[simp] lemma centralCocyclePostcompYonedaEvalIso_hom_app (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h))
    (η : Bicategory.yoneda.obj (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ)) ⟶
      centralCocyclePresheaf C c hc) :
    (centralCocyclePostcompYonedaEvalIso (hc := hc) (hc' := hc') b hb).hom.app η =
      𝟙 ((Bicategory.yonedaEval (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
        (centralCocyclePresheaf C c hc)).obj η) := by rfl

/-- Component modification isomorphism identifying
`yonedaLiftObj _ _ X ≫ centralCocyclePresheafStrongTrans b hb` with `yonedaLiftObj _ _ X` via
`f ↦ (b (MulOpposite.unop f.as)).app X`. -/
def centralCocycleYonedaLiftPostcompComponentIso (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h)) (X : C) :
    Bicategory.yonedaLiftObj (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
        (centralCocyclePresheaf C c hc) X ≫
      centralCocyclePresheafStrongTrans (hc := hc) (hc' := hc') b hb ≅
      Bicategory.yonedaLiftObj (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
        (centralCocyclePresheaf C c' hc') X :=
  Pseudofunctor.StrongTrans.isoMk
    (fun a ↦
      { hom := Cat.Hom₂.ofNatTrans
          { app := fun f ↦ (b (MulOpposite.unop f.as) : CatCenter C).app X
            naturality := fun {f g} α ↦ by
              have hfg : f = g := LocallyDiscrete.eq_of_hom α; subst hfg; cases α
              change (𝟙 X : X ⟶ X) ≫ (b (MulOpposite.unop f.as) : CatCenter C).app X =
                (b (MulOpposite.unop f.as) : CatCenter C).app X ≫ (𝟙 X : X ⟶ X)
              rw [Category.id_comp, Category.comp_id] }
        inv := Cat.Hom₂.ofNatTrans
          { app := fun f ↦ (((b (MulOpposite.unop f.as))⁻¹ : (CatCenter C)ˣ) : CatCenter C).app X
            naturality := fun {f g} α ↦ by
              have hfg : f = g := LocallyDiscrete.eq_of_hom α; subst hfg; cases α
              change (𝟙 X : X ⟶ X) ≫
                  (((b (MulOpposite.unop f.as))⁻¹ : (CatCenter C)ˣ) : CatCenter C).app X =
                (((b (MulOpposite.unop f.as))⁻¹ : (CatCenter C)ˣ) : CatCenter C).app X ≫
                  (𝟙 X : X ⟶ X)
              rw [Category.id_comp, Category.comp_id] }
        hom_inv_id := by
          refine Cat.Hom₂.ext ?_; ext f
          have h := congrArg (fun z : CatCenter C ↦ z.app X)
            (Units.mul_inv (b (MulOpposite.unop f.as)))
          rw [CatCenter.mul_app] at h; exact h
        inv_hom_id := by
          refine Cat.Hom₂.ext ?_; ext f
          have h := congrArg (fun z : CatCenter C ↦ z.app X)
            (Units.inv_mul (b (MulOpposite.unop f.as)))
          rw [CatCenter.mul_app] at h; exact h })
    (by
      intro a d k; refine Cat.Hom₂.ext ?_; ext f
      have hkf : MulOpposite.unop (k.unop ≫ f).as =
          MulOpposite.unop k.unop.as * MulOpposite.unop f.as := rfl
      have hscalar :
          b (MulOpposite.unop k.unop.as * MulOpposite.unop f.as) *
              c' (MulOpposite.unop k.unop.as, MulOpposite.unop f.as) =
            (c (MulOpposite.unop k.unop.as, MulOpposite.unop f.as) *
              b (MulOpposite.unop k.unop.as)) * b (MulOpposite.unop f.as) := by
        rw [hb (MulOpposite.unop k.unop.as) (MulOpposite.unop f.as), div_eq_mul_inv]
        calc
          b (MulOpposite.unop k.unop.as * MulOpposite.unop f.as) *
              (b (MulOpposite.unop k.unop.as) * b (MulOpposite.unop f.as) *
                (b (MulOpposite.unop k.unop.as * MulOpposite.unop f.as))⁻¹ *
                c (MulOpposite.unop k.unop.as, MulOpposite.unop f.as))
            = (b (MulOpposite.unop k.unop.as * MulOpposite.unop f.as) *
                (b (MulOpposite.unop k.unop.as * MulOpposite.unop f.as))⁻¹) *
                ((c (MulOpposite.unop k.unop.as, MulOpposite.unop f.as) *
                  b (MulOpposite.unop k.unop.as)) * b (MulOpposite.unop f.as)) := by ac_rfl
          _ = _ := by rw [mul_inv_cancel, one_mul]
      have happ := congrArg (fun (z : (CatCenter C)ˣ) ↦ (z : CatCenter C).app X) hscalar
      simp only [Units.val_mul, CatCenter.mul_app] at happ
      change (b (MulOpposite.unop (k.unop ≫ f).as) : CatCenter C).app X ≫
          ((((centralCocyclePresheaf C c' hc').mapComp f.op k).hom).toNatTrans.app X) =
        (((((Bicategory.yonedaLiftObj (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
            (centralCocyclePresheaf C c hc) X ≫
          centralCocyclePresheafStrongTrans (hc := hc) (hc' := hc') b hb).naturality
            k).hom).toNatTrans.app f)) ≫
          (b (MulOpposite.unop f.as) : CatCenter C).app X
      rw [hkf, centralCocyclePresheaf_mapComp, centralUnitIso_hom_toNatTrans_app]
      have hcomp_nat :
          ((((Bicategory.yonedaLiftObj (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
              (centralCocyclePresheaf C c hc) X ≫
            centralCocyclePresheafStrongTrans (hc := hc) (hc' := hc') b hb).naturality
              k).hom).toNatTrans.app f : X ⟶ X) =
            (c (MulOpposite.unop k.unop.as, MulOpposite.unop f.as) : CatCenter C).app X ≫
              (b (MulOpposite.unop k.unop.as) : CatCenter C).app X := by
        rw [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom]
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
          Cat.associator_inv_app, Cat.whiskerRight_app, Cat.whiskerLeft_app]
        have h1 := centralCocycle_yonedaLiftObj_naturality_hom_app C c hc X k f
        change 𝟙 X ≫ (((Bicategory.yonedaLiftObj (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
            (centralCocyclePresheaf C c hc) X).naturality k).hom.toNatTrans.app f : X ⟶ X) ≫
            𝟙 X ≫ (centralUnitIso C (b (MulOpposite.unop k.unop.as))).hom.toNatTrans.app X ≫
            𝟙 X = _
        rw [h1, centralUnitIso_hom_toNatTrans_app, Category.id_comp]
        erw [Category.id_comp]
        exact congrArg (_ ≫ ·) (Category.comp_id _)
      rw [hcomp_nat]; exact happ)

/-- Natural isomorphism identifying postcomposition of `Bicategory.yonedaLift` along
`centralCocyclePresheafStrongTrans b hb` with `Bicategory.yonedaLift` of the gauge-transformed
presheaf. -/
def centralCocycleYonedaLiftPostcompIso (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h)) :
    Bicategory.yonedaLift (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
        (centralCocyclePresheaf C c hc) ⋙
      Bicategory.postcomp (Bicategory.yoneda.obj (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ)))
        (centralCocyclePresheafStrongTrans (hc := hc) (hc' := hc') b hb) ≅
      Bicategory.yonedaLift (LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ))
        (centralCocyclePresheaf C c' hc') :=
  NatIso.ofComponents (centralCocycleYonedaLiftPostcompComponentIso b hb) (by
    intro X Y φ; ext a f
    exact (b (MulOpposite.unop f.as) : CatCenter C).naturality φ)

/-- Explicit component formula for `centralCocycleYonedaLiftPostcompIso`. -/
@[simp] lemma centralCocycleYonedaLiftPostcompIso_hom_app_app (b : G → (CatCenter C)ˣ)
    (hb : ∀ g h : G, c' (g, h) = b g * b h / b (g * h) * c (g, h))
    (X : C) (a : (LocallyDiscrete (SingleObj Gᵐᵒᵖ))ᵒᵖ)
    (f : unop a ⟶ LocallyDiscrete.mk (SingleObj.star Gᵐᵒᵖ)) :
    ((((centralCocycleYonedaLiftPostcompIso (hc := hc) (hc' := hc') b hb).hom.app X).as.app
        a).toNatTrans.app f : X ⟶ X) = (b (MulOpposite.unop f.as) : CatCenter C).app X := by rfl

end PostcompYoneda
end PresheafYonedaBridge

/-! ### 4. Concrete non-vacuity and sharpness witnesses on `G = ℤˣ` and `C = SingleObj ℤˣ` -/

section ConcreteWitnesses

/-- The nontrivial central endomorphism of `SingleObj ℤˣ` whose unique component is `-1 : ℤˣ`. -/
def intUnitsCenterNegOne : CatCenter (SingleObj ℤˣ) :=
  End.of
    { app := fun _ ↦ (-1 : ℤˣ)
      naturality := fun X Y f ↦ by
        cases X; cases Y
        change (f ≫ (-1 : ℤˣ) : SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ) =
          ((-1 : ℤˣ) ≫ f : SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ)
        rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul]; exact mul_comm (-1 : ℤˣ) f }

/-- `intUnitsCenterNegOne` is an involution in `CatCenter (SingleObj ℤˣ)`. -/
@[simp] lemma intUnitsCenterNegOne_mul_self : intUnitsCenterNegOne * intUnitsCenterNegOne = 1 := by
  refine CatCenter.ext _ _ fun X ↦ ?_; cases X; rw [CatCenter.mul_app]
  change ((-1 : ℤˣ) ≫ (-1 : ℤˣ) : SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ) = (1 : ℤˣ)
  rw [SingleObj.comp_as_mul]; exact (neg_mul_neg (1 : ℤˣ) 1).trans (mul_one 1)

/-- The nontrivial central unit `u ∈ (CatCenter (SingleObj ℤˣ))ˣ` corresponding to `-1 : ℤˣ`. -/
def intUnitsCenterUnit : (CatCenter (SingleObj ℤˣ))ˣ where
  val := intUnitsCenterNegOne; inv := intUnitsCenterNegOne
  val_inv := intUnitsCenterNegOne_mul_self; inv_val := intUnitsCenterNegOne_mul_self

/-- Component of `intUnitsCenterUnit` at `SingleObj.star ℤˣ`. -/
@[simp] lemma intUnitsCenterUnit_val_app :
    ((intUnitsCenterUnit : CatCenter (SingleObj ℤˣ)).app (SingleObj.star ℤˣ) : ℤˣ) =
      (-1 : ℤˣ) := by rfl

/-- `intUnitsCenterUnit` has order dividing `2` (`u * u = 1`). -/
@[simp] lemma intUnitsCenterUnit_mul_self : intUnitsCenterUnit * intUnitsCenterUnit = 1 :=
  Units.ext intUnitsCenterNegOne_mul_self

/-- `intUnitsCenterUnit` is self-inverse (`u⁻¹ = u`). -/
@[simp] lemma intUnitsCenterUnit_inv : intUnitsCenterUnit⁻¹ = intUnitsCenterUnit :=
  inv_eq_of_mul_eq_one_right intUnitsCenterUnit_mul_self

/-- Non-vacuity witness: `intUnitsCenterUnit ≠ 1` in `(CatCenter (SingleObj ℤˣ))ˣ`. -/
theorem intUnitsCenterUnit_ne_one : intUnitsCenterUnit ≠ 1 := fun h ↦
  (by decide : (-1 : ℤˣ) ≠ 1) (congrArg (fun (z : (CatCenter (SingleObj ℤˣ))ˣ) ↦
    ((z : CatCenter (SingleObj ℤˣ)).app (SingleObj.star ℤˣ) : ℤˣ)) h)

/-- Classical nontrivial central `2`-cocycle on `G = ℤˣ` with values in
`(CatCenter (SingleObj ℤˣ))ˣ`, sending `(-1, -1)` to `intUnitsCenterUnit` and all other pairs to
`1`. -/
def intUnitsNontrivialCocycle₂ : ℤˣ × ℤˣ → (CatCenter (SingleObj ℤˣ))ˣ :=
  fun gh ↦ if gh.1 = -1 ∧ gh.2 = -1 then intUnitsCenterUnit else 1

/-- Evaluation of `intUnitsNontrivialCocycle₂` at `(g, h)`. -/
@[simp] lemma intUnitsNontrivialCocycle₂_apply (g h : ℤˣ) :
    intUnitsNontrivialCocycle₂ (g, h) = if g = -1 ∧ h = -1 then intUnitsCenterUnit else 1 := by rfl

/-- `intUnitsNontrivialCocycle₂` satisfies `IsCentralCocycle₂`. -/
theorem isCentralCocycle₂_intUnitsNontrivialCocycle₂ :
    IsCentralCocycle₂ intUnitsNontrivialCocycle₂ := by
  intro g h j
  rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;>
    rcases Int.units_eq_one_or j with rfl | rfl <;> simp [intUnitsNontrivialCocycle₂]

/-- Sharpness witness: `intUnitsNontrivialCocycle₂` is NOT a central `2`-coboundary. -/
theorem not_isCentralCoboundary₂_intUnitsNontrivialCocycle₂ :
    ¬ IsCentralCoboundary₂ intUnitsNontrivialCocycle₂ := by
  rintro ⟨b, hb⟩
  have h1 : b 1 = 1 := by
    have h11 := hb 1 1
    simp only [intUnitsNontrivialCocycle₂_apply, one_mul, mul_div_cancel_right,
      show (1 : ℤˣ) ≠ -1 by decide, false_and, ↓reduceIte] at h11; exact h11.symm
  have hneg : intUnitsCenterUnit = b (-1) * b (-1) := by
    have hnn := hb (-1) (-1)
    simp only [intUnitsNontrivialCocycle₂_apply, and_self, ↓reduceIte, neg_mul_neg, one_mul,
      h1, div_one] at hnn; exact hnn
  have happ := congrArg (fun (z : (CatCenter (SingleObj ℤˣ))ˣ) ↦
    ((z : CatCenter (SingleObj ℤˣ)).app (SingleObj.star ℤˣ) : ℤˣ)) hneg
  simp only [intUnitsCenterUnit_val_app, Units.val_mul, CatCenter.mul_app] at happ
  set x : ℤˣ := (b (-1) : CatCenter (SingleObj ℤˣ)).app (SingleObj.star ℤˣ)
  rw [SingleObj.comp_as_mul (M := ℤˣ) x x] at happ
  have hx : x * x = 1 := by rcases Int.units_eq_one_or x with hx1 | hx1 <;> rw [hx1] <;> simp
  exact (by decide : (-1 : ℤˣ) ≠ 1) (happ.trans hx)

/-- Constant nontrivial `1`-cochain `b : ℤˣ → (CatCenter (SingleObj ℤˣ))ˣ` taking the value
`intUnitsCenterUnit` everywhere. -/
def intUnitsNontrivialCochain₁ : ℤˣ → (CatCenter (SingleObj ℤˣ))ˣ := fun _ ↦ intUnitsCenterUnit

/-- `intUnitsNontrivialCochain₁` is nontrivial (`b ≠ 1`). -/
theorem intUnitsNontrivialCochain₁_ne_one : intUnitsNontrivialCochain₁ ≠ 1 :=
  fun h ↦ intUnitsCenterUnit_ne_one (congrFun h 1)

/-- The coboundary of `intUnitsNontrivialCochain₁` is the constant `intUnitsCenterUnit` cocycle. -/
lemma centralCoboundary₂_intUnitsNontrivialCochain₁ (g h : ℤˣ) :
    centralCoboundary₂ intUnitsNontrivialCochain₁ (g, h) = intUnitsCenterUnit := by
  simp [centralCoboundary₂, intUnitsNontrivialCochain₁]

/-- Non-vacuity witness for `IsCentralCoboundary₂` with a nontrivial `1`-cochain `b ≠ 1` and
nontrivial resulting coboundary `≠ 1`. -/
theorem isCentralCoboundary₂_intUnitsNontrivialWitness :
    ∃ b : ℤˣ → (CatCenter (SingleObj ℤˣ))ˣ,
      b ≠ 1 ∧ centralCoboundary₂ b ≠ 1 ∧ IsCentralCoboundary₂ (centralCoboundary₂ b) := by
  refine ⟨intUnitsNontrivialCochain₁, intUnitsNontrivialCochain₁_ne_one, ?_,
    ⟨intUnitsNontrivialCochain₁, fun _ _ ↦ rfl⟩⟩
  intro h; have h1 := congrFun h (1, 1)
  simp only [centralCoboundary₂_intUnitsNontrivialCochain₁, Pi.one_apply] at h1
  exact intUnitsCenterUnit_ne_one h1

/-- Instantiation of `centralCocycleYonedaEvalIso` on the nontrivial non-coboundary twisted
presheaf `centralCocyclePresheaf (SingleObj ℤˣ) intUnitsNontrivialCocycle₂ _`. -/
def intUnitsNontrivialYonedaEvalIso :
    Bicategory.yonedaLift (LocallyDiscrete.mk (SingleObj.star ℤˣᵐᵒᵖ))
        (centralCocyclePresheaf (SingleObj ℤˣ) intUnitsNontrivialCocycle₂
          isCentralCocycle₂_intUnitsNontrivialCocycle₂) ⋙
      Bicategory.yonedaEval (LocallyDiscrete.mk (SingleObj.star ℤˣᵐᵒᵖ))
        (centralCocyclePresheaf (SingleObj ℤˣ) intUnitsNontrivialCocycle₂
          isCentralCocycle₂_intUnitsNontrivialCocycle₂) ≅ 𝟭 (SingleObj ℤˣ) :=
  centralCocycleYonedaEvalIso (SingleObj ℤˣ) intUnitsNontrivialCocycle₂
    isCentralCocycle₂_intUnitsNontrivialCocycle₂

/-- Instantiation of `centralCocycleYonedaEquiv` on the nontrivial non-coboundary twisted
presheaf `centralCocyclePresheaf (SingleObj ℤˣ) intUnitsNontrivialCocycle₂ _`. -/
def intUnitsNontrivialYonedaEquiv :
    (Bicategory.yoneda.obj (LocallyDiscrete.mk (SingleObj.star ℤˣᵐᵒᵖ)) ⟶
      centralCocyclePresheaf (SingleObj ℤˣ) intUnitsNontrivialCocycle₂
        isCentralCocycle₂_intUnitsNontrivialCocycle₂) ≌ SingleObj ℤˣ :=
  centralCocycleYonedaEquiv (SingleObj ℤˣ) intUnitsNontrivialCocycle₂
    isCentralCocycle₂_intUnitsNontrivialCocycle₂

/-- On the nontrivial twisted presheaf, the `yonedaLiftObj` naturality component at `(-1, -1)` is
the nontrivial automorphism `-1 : ℤˣ` (`≠ 1`). -/
theorem intUnitsNontrivial_yonedaLiftObj_naturality_neg_one :
    let m : LocallyDiscrete.mk (SingleObj.star ℤˣᵐᵒᵖ) ⟶
        LocallyDiscrete.mk (SingleObj.star ℤˣᵐᵒᵖ) :=
      Discrete.mk (MulOpposite.op (-1 : ℤˣ))
    ((((Bicategory.yonedaLiftObj (LocallyDiscrete.mk (SingleObj.star ℤˣᵐᵒᵖ))
        (centralCocyclePresheaf (SingleObj ℤˣ) intUnitsNontrivialCocycle₂
          isCentralCocycle₂_intUnitsNontrivialCocycle₂)
        (SingleObj.star ℤˣ)).naturality m.op).hom).toNatTrans.app m :
        SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ) = (-1 : ℤˣ) := by
  intro m; rw [centralCocycle_yonedaLiftObj_naturality_hom_app]; simp [m]; rfl

/-- Non-normalized nontrivial twisted `2`-cocycle obtained by multiplying
`intUnitsNontrivialCocycle₂` by `centralCoboundary₂ intUnitsNontrivialCochain₁`, witnessing a
nontrivial `centralCocycleYonedaEvalIso` component `≠ 𝟙`. -/
def intUnitsUnnormalizedCocycle₂ : ℤˣ × ℤˣ → (CatCenter (SingleObj ℤˣ))ˣ :=
  centralCoboundary₂ intUnitsNontrivialCochain₁ * intUnitsNontrivialCocycle₂

/-- `intUnitsUnnormalizedCocycle₂` is a central `2`-cocycle. -/
theorem isCentralCocycle₂_intUnitsUnnormalizedCocycle₂ :
    IsCentralCocycle₂ intUnitsUnnormalizedCocycle₂ :=
  isCentralCocycle₂_coboundary_mul ⟨intUnitsNontrivialCochain₁, fun _ _ ↦ rfl⟩
    isCentralCocycle₂_intUnitsNontrivialCocycle₂

/-- On `intUnitsUnnormalizedCocycle₂`, `centralCocycleYonedaEvalIso` has the nontrivial
automorphism `-1 ≠ 1` as its component at `SingleObj.star ℤˣ`. -/
theorem intUnitsUnnormalized_yonedaEval_iso_app_ne_id :
    ((centralCocycleYonedaEvalIso (SingleObj ℤˣ) intUnitsUnnormalizedCocycle₂
      isCentralCocycle₂_intUnitsUnnormalizedCocycle₂).hom.app (SingleObj.star ℤˣ) :
      SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ) ≠ 𝟙 (SingleObj.star ℤˣ) := by
  rw [centralCocycle_yonedaEval_iso_hom_app]
  have h11 : intUnitsUnnormalizedCocycle₂ (1, 1) = intUnitsCenterUnit := by
    simp only [intUnitsUnnormalizedCocycle₂, Pi.mul_apply,
      centralCoboundary₂_intUnitsNontrivialCochain₁, intUnitsNontrivialCocycle₂_apply,
      show (1 : ℤˣ) ≠ -1 by decide, false_and, ↓reduceIte, mul_one]
  rw [h11, intUnitsCenterUnit_inv, intUnitsCenterUnit_val_app]
  exact (by decide : (-1 : ℤˣ) ≠ 1)

end ConcreteWitnesses

end PaperLib.CategoryTheory.BicatMonoidalModInterop

end
