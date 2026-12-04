/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.DualCategory
public import Mathlib.Data.Finsupp.Multiset

/-!
# Free Commutative-Monoid Enrichments of Categories and Monoidal Categories

This module constructs the free commutative-monoid enrichment `CategoryTheory.FreeSumCategory C`
(`C⁺`) of a category `C` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Category and `SumCategory` structure**: objects of `FreeSumCategory C` wrap objects of `C`,
   morphisms `X ⟶ Y` wrap finite multisets `Multiset (X.as ⟶ Y.as)` (additively isomorphic to
   finitely supported `ℕ`-valued functions via `FreeSumCategory.homEquivFinsupp`), composition
   extends composition in `C` bilinearly, `FreeSumCategory.ofFunctor C : C ⥤ FreeSumCategory C`
   embeds `C` as singleton bags, and `FreeSumCategory C` carries a canonical `SumCategory`
   instance.
2. **Monoidal structure and `MonoidalSumCategory` instance**: when `C` is monoidal,
   `FreeSumCategory C` inherits a monoidal structure with bilinear whiskering and tensor product
   (`MonoidalSumCategory`), making `ofFunctor C` strict monoidal.
3. **Universal property**: `FreeSumCategory.lift` and `FreeSumCategory.liftSum` extend any functor
   `F : C ⥤ D` into a `SumCategory D` uniquely to a sum-preserving functor `FreeSumCategory C ⥤ D`,
   inheriting lax, oplax, and strong monoidal structures when `D` is a `MonoidalSumCategory`.

## Main definitions

* `CategoryTheory.FreeSumCategory`, `CategoryTheory.FreeSumCategory.Hom`,
  `CategoryTheory.FreeSumCategory.instCategory`,
  `CategoryTheory.FreeSumCategory.instAddCommMonoidHom`,
  `CategoryTheory.FreeSumCategory.instSumCategory`: objects, multiset hom-sets, and bilinear
  category structure on `C⁺`.
* `CategoryTheory.FreeSumCategory.single`, `CategoryTheory.FreeSumCategory.homEquivMultiset`,
  `CategoryTheory.FreeSumCategory.homEquivFinsupp`, `CategoryTheory.FreeSumCategory.ofFunctor`:
  basis arrows, multiset/Finsupp equivalences, and the canonical embedding `C ⥤ C⁺`.
* `CategoryTheory.FreeSumCategory.tensorObj`, `CategoryTheory.FreeSumCategory.tensorUnit`,
  `CategoryTheory.FreeSumCategory.whiskerLeftHom`,
  `CategoryTheory.FreeSumCategory.whiskerRightHom`,
  `CategoryTheory.FreeSumCategory.instMonoidalCategory`,
  `CategoryTheory.FreeSumCategory.instMonoidalSumCategory`,
  `CategoryTheory.FreeSumCategory.instMonoidalOfFunctor`: lifted monoidal structure on `C⁺`.
* `CategoryTheory.FreeSumCategory.lift`, `CategoryTheory.FreeSumCategory.liftSum`,
  `CategoryTheory.FreeSumCategory.instLaxMonoidalLiftSum`,
  `CategoryTheory.FreeSumCategory.instOplaxMonoidalLiftSum`,
  `CategoryTheory.FreeSumCategory.instMonoidalLiftSum`: universal additive and monoidal functor
  lifts out of `C⁺`.

## Main results

* `CategoryTheory.FreeSumCategory.single_comp_single`,
  `CategoryTheory.FreeSumCategory.single_eq_nsmul_ofFunctor_map`,
  `CategoryTheory.FreeSumCategory.hom_eq_sum_ofFunctor_map`,
  `CategoryTheory.FreeSumCategory.hom_induction`: basis composition, decomposition over
  `ofFunctor`, and morphism induction.
* `CategoryTheory.FreeSumCategory.whiskerLeft_single`,
  `CategoryTheory.FreeSumCategory.single_whiskerRight`,
  `CategoryTheory.FreeSumCategory.single_tensorHom_single`: monoidal basis identities.
* `CategoryTheory.FreeSumCategory.ofFunctor_comp_liftSum`,
  `CategoryTheory.FreeSumCategory.liftSum_unique`: existence and uniqueness of universal lifts.

## References

* R. F. Blute, J. R. B. Cockett, and R. A. G. Seely, *Differential categories*, Math. Structures
  Comput. Sci. **16** (2006), no. 6, 1049–1083, `doi:10.1017/s0960129506005676`.
* F. Borceux, *Handbook of Categorical Algebra*, Vol. 2, Encyclopedia of Mathematics and Its
  Applications **51**, Cambridge University Press, 1994, `doi:10.1017/cbo9780511525865`.
* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics **5**,
  Springer-Verlag, New York, 1971, `doi:10.1007/978-1-4612-9839-7`.

## Tags

category theory, monoidal category, free commutative-monoid enrichment, sum category, multiset
-/

public section

universe v₁ v₂ u₁ u₂ v u

namespace CategoryTheory

open MonoidalCategory

/-- The free commutative-monoid enrichment `C⁺` of a category `C`, with objects wrapping objects
of `C` and morphisms given by finite multisets (bags) of morphisms in `C`. -/
@[ext]
structure FreeSumCategory (C : Type u) where
  /-- The underlying object in `C`. -/
  as : C

namespace FreeSumCategory

/-! ### 1. Category and `SumCategory` Structure -/

section Category

variable {C : Type u}

instance instInhabited [Inhabited C] : Inhabited (FreeSumCategory C) :=
  ⟨⟨default⟩⟩

instance instNonempty [Nonempty C] : Nonempty (FreeSumCategory C) :=
  Nonempty.map FreeSumCategory.mk ‹_›

variable [Category.{v} C]

/-- Morphisms in `FreeSumCategory C` from `X` to `Y` wrap finite multisets (bags) of morphisms
`X.as ⟶ Y.as` in `C`. -/
@[ext]
structure Hom (X Y : FreeSumCategory C) : Type v where
  /-- Underlying finite multiset (bag) of morphisms `X.as ⟶ Y.as`. -/
  bag : Multiset (X.as ⟶ Y.as)

/-- Category structure on `FreeSumCategory C` with singleton identity `⟨{𝟙 X.as}⟩` and bilinear
extension of composition in `C`. -/
instance instCategory : Category.{v} (FreeSumCategory C) where
  Hom := Hom
  id X := ⟨{𝟙 X.as}⟩
  comp f g := ⟨f.bag.bind fun u ↦ g.bag.map (u ≫ ·)⟩
  id_comp f := by
    apply Hom.ext
    simp
  comp_id f := by
    apply Hom.ext
    simp only [Multiset.map_singleton, Category.comp_id]
    refine Multiset.induction_on f.bag rfl fun u s ih ↦ ?_
    rw [Multiset.cons_bind, ih, Multiset.singleton_add]
  assoc f g h := by
    apply Hom.ext
    simp [Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind, Multiset.map_map,
      Category.assoc]

@[ext]
theorem hom_ext {X Y : FreeSumCategory C} {f g : X ⟶ Y} (h : f.bag = g.bag) : f = g :=
  Hom.ext h

/-- Commutative additive monoid structure on hom-sets of `FreeSumCategory C`. -/
instance instAddCommMonoidHom (X Y : FreeSumCategory C) : AddCommMonoid (X ⟶ Y) where
  zero := ⟨0⟩
  add f g := ⟨f.bag + g.bag⟩
  nsmul n f := ⟨n • f.bag⟩
  zero_add f := Hom.ext (zero_add f.bag)
  add_zero f := Hom.ext (add_zero f.bag)
  add_assoc f g h := Hom.ext (add_assoc f.bag g.bag h.bag)
  add_comm f g := Hom.ext (add_comm f.bag g.bag)
  nsmul_zero f := Hom.ext (zero_nsmul f.bag)
  nsmul_succ n f := Hom.ext (succ_nsmul f.bag n)

@[simp, grind =]
theorem zero_bag (X Y : FreeSumCategory C) : (0 : X ⟶ Y).bag = 0 := rfl

@[simp, grind =]
theorem add_bag {X Y : FreeSumCategory C} (f g : X ⟶ Y) :
    (f + g).bag = f.bag + g.bag := rfl

@[simp, grind =]
theorem nsmul_bag {X Y : FreeSumCategory C} (n : ℕ) (f : X ⟶ Y) :
    (n • f).bag = n • f.bag := rfl

theorem sum_bag {ι : Type*} {X Y : FreeSumCategory C} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).bag = ∑ i ∈ s, (f i).bag := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, add_bag, ih, Finset.sum_insert ha]

theorem multiset_sum_bag {X Y : FreeSumCategory C} (s : Multiset (X ⟶ Y)) :
    s.sum.bag = (s.map Hom.bag).sum := by
  refine Multiset.induction_on s rfl ?_
  intro a t ih
  rw [Multiset.sum_cons, add_bag, ih, Multiset.map_cons, Multiset.sum_cons]

@[simp, grind =]
theorem id_bag (X : FreeSumCategory C) : (𝟙 X : X ⟶ X).bag = {𝟙 X.as} := rfl

@[simp, grind =]
theorem comp_bag {X Y Z : FreeSumCategory C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).bag = f.bag.bind fun u ↦ g.bag.map (u ≫ ·) := rfl

/-- `FreeSumCategory C` is a category with sums (`SumCategory`). -/
instance instSumCategory : SumCategory (FreeSumCategory C) where
  zero_comp _ := by ext; simp
  comp_zero _ := by ext; simp
  add_comp f₁ f₂ _ := Hom.ext (Multiset.add_bind f₁.bag f₂.bag _)
  comp_add _ _ _ := by ext; simp [Multiset.map_add, Multiset.bind_add]

/-- Formal multiple `m • [u]` of a single morphism `u : X.as ⟶ Y.as` in `FreeSumCategory C`. -/
@[expose]
def single {X Y : FreeSumCategory C} (u : X.as ⟶ Y.as) (m : ℕ) : X ⟶ Y :=
  ⟨m • {u}⟩

@[simp, grind =]
theorem single_bag {X Y : FreeSumCategory C} (u : X.as ⟶ Y.as) (m : ℕ) :
    (single u m : X ⟶ Y).bag = m • {u} := rfl

@[simp]
theorem single_zero {X Y : FreeSumCategory C} (u : X.as ⟶ Y.as) :
    (single u 0 : X ⟶ Y) = 0 := by
  ext; simp

theorem single_add {X Y : FreeSumCategory C} (u : X.as ⟶ Y.as) (m n : ℕ) :
    (single u (m + n) : X ⟶ Y) = single u m + single u n := by
  ext; exact add_nsmul ({u} : Multiset (X.as ⟶ Y.as)) m n

/-- Canonical additive equivalence `(X ⟶ Y) ≃+ Multiset (X.as ⟶ Y.as)` identifying morphisms in
`FreeSumCategory C` with finite multisets (bags) of arrows in `C`. -/
@[expose]
def homEquivMultiset (X Y : FreeSumCategory C) :
    (X ⟶ Y) ≃+ Multiset (X.as ⟶ Y.as) where
  toFun f := f.bag
  invFun s := ⟨s⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem homEquivMultiset_apply (X Y : FreeSumCategory C) (f : X ⟶ Y) :
    homEquivMultiset X Y f = f.bag := rfl

@[simp, grind =]
theorem homEquivMultiset_single {X Y : FreeSumCategory C} (u : X.as ⟶ Y.as) (n : ℕ) :
    homEquivMultiset X Y (single u n) = n • {u} := rfl

@[simp, grind =]
theorem homEquivMultiset_symm_singleton (X Y : FreeSumCategory C) (u : X.as ⟶ Y.as) :
    (homEquivMultiset X Y).symm {u} = single u 1 := by
  ext; simp [homEquivMultiset]

/-- Additive equivalence `(X ⟶ Y) ≃+ ((X.as ⟶ Y.as) →₀ ℕ)` identifying morphisms in
`FreeSumCategory C` with finitely supported `ℕ`-valued multiplicity functions. -/
@[expose]
noncomputable def homEquivFinsupp (X Y : FreeSumCategory C) :
    (X ⟶ Y) ≃+ ((X.as ⟶ Y.as) →₀ ℕ) where
  toFun f := by classical exact Multiset.toFinsupp f.bag
  invFun φ := ⟨Finsupp.toMultiset φ⟩
  left_inv f := Hom.ext (by classical exact Multiset.toFinsupp_toMultiset f.bag)
  right_inv φ := by classical exact Finsupp.toMultiset_toFinsupp φ
  map_add' f g := by classical exact Multiset.toFinsupp.map_add f.bag g.bag

/-- Definitional expansion of the identity morphism in `FreeSumCategory C`. -/
theorem id_def (X : FreeSumCategory C) :
    (𝟙 X : X ⟶ X) = single (𝟙 X.as) 1 := by
  ext; simp

@[simp, grind =]
theorem single_comp_single {X Y Z : FreeSumCategory C}
    (u : X.as ⟶ Y.as) (v : Y.as ⟶ Z.as) (m n : ℕ) :
    (single u m : X ⟶ Y) ≫ (single v n : Y ⟶ Z) = single (u ≫ v) (m * n) := by
  ext
  simp only [comp_bag, single_bag]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, Multiset.add_bind, ih, Multiset.singleton_bind, Multiset.map_nsmul,
      Multiset.map_singleton, Nat.succ_mul, add_nsmul]

/-- The canonical inclusion functor `C ⥤ FreeSumCategory C` sending an object `X` to `⟨X⟩` and a
morphism `u` to the singleton bag `⟨{u}⟩`. -/
@[expose]
def ofFunctor (C : Type u) [Category.{v} C] : C ⥤ FreeSumCategory C where
  obj X := ⟨X⟩
  map u := ⟨{u}⟩
  map_id _ := rfl
  map_comp u v := by ext; simp

@[simp, grind =]
theorem ofFunctor_obj (X : C) : (ofFunctor C).obj X = ⟨X⟩ := rfl

theorem ofFunctor_map {X Y : C} (u : X ⟶ Y) :
    (ofFunctor C).map u = single u 1 := by
  ext; simp [ofFunctor]

@[simp, grind =]
theorem ofFunctor_map_bag {X Y : C} (u : X ⟶ Y) :
    ((ofFunctor C).map u).bag = {u} := rfl

/-- Any basis multiple `single u n` equals `n • (ofFunctor C).map u`. -/
theorem single_eq_nsmul_ofFunctor_map {X Y : FreeSumCategory C} (u : X.as ⟶ Y.as) (n : ℕ) :
    (single u n : X ⟶ Y) = n • (ofFunctor C).map u := rfl

/-- Every morphism in `FreeSumCategory C` is the multiset sum of `(ofFunctor C).map` over its
underlying bag of arrows. -/
theorem hom_eq_sum_ofFunctor_map {X Y : FreeSumCategory C} (f : X ⟶ Y) :
    f = (f.bag.map (ofFunctor C).map).sum := by
  ext
  rw [multiset_sum_bag, Multiset.map_map]
  change f.bag = (f.bag.map fun u ↦ ({u} : Multiset (X.as ⟶ Y.as))).sum
  refine Multiset.induction_on f.bag rfl ?_
  intro u s ih
  rw [Multiset.map_cons, Multiset.sum_cons, ← ih, Multiset.singleton_add]

/-- Induction principle for morphisms in `FreeSumCategory C`: any property containing `0`,
closed under `+`, and holding on `(ofFunctor C).map u` for every arrow `u` of `C` holds for all
morphisms in `FreeSumCategory C`. -/
@[elab_as_elim]
theorem hom_induction {X Y : FreeSumCategory C} {motive : (X ⟶ Y) → Prop} (f : X ⟶ Y)
    (h0 : motive 0)
    (hadd : ∀ g h : X ⟶ Y, motive g → motive h → motive (g + h))
    (hof : ∀ u : X.as ⟶ Y.as, motive ((ofFunctor C).map u)) : motive f := by
  rcases f with ⟨s⟩
  refine Multiset.induction_on s h0 ?_
  intro u t ih
  have hcons : (⟨u ::ₘ t⟩ : X ⟶ Y) = (ofFunctor C).map u + ⟨t⟩ := by
    ext; exact (Multiset.singleton_add u t).symm
  exact hcons ▸ hadd _ _ (hof u) ih

end Category

/-! ### 2. Monoidal Structure on `FreeSumCategory C` -/

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Tensor product on objects in `FreeSumCategory C`. -/
@[expose, reducible]
def tensorObj (X Y : FreeSumCategory C) : FreeSumCategory C :=
  ⟨X.as ⊗ Y.as⟩

/-- Tensor unit in `FreeSumCategory C`. -/
@[expose, reducible]
def tensorUnit : FreeSumCategory C :=
  ⟨𝟙_ C⟩

/-- Left whiskering on `FreeSumCategory C`. -/
@[expose]
def whiskerLeftHom (X : FreeSumCategory C) {Y₁ Y₂ : FreeSumCategory C}
    (f : Y₁ ⟶ Y₂) : tensorObj X Y₁ ⟶ tensorObj X Y₂ :=
  ⟨f.bag.map (X.as ◁ ·)⟩

/-- Right whiskering on `FreeSumCategory C`. -/
@[expose]
def whiskerRightHom {X₁ X₂ : FreeSumCategory C}
    (f : X₁ ⟶ X₂) (Y : FreeSumCategory C) : tensorObj X₁ Y ⟶ tensorObj X₂ Y :=
  ⟨f.bag.map (· ▷ Y.as)⟩

private lemma whiskerLeftHom_zero (X : FreeSumCategory C) {Y₁ Y₂ : FreeSumCategory C} :
    whiskerLeftHom X (0 : Y₁ ⟶ Y₂) = 0 :=
  Hom.ext (Multiset.map_zero _)

private lemma whiskerLeftHom_add (X : FreeSumCategory C) {Y₁ Y₂ : FreeSumCategory C}
    (f₁ f₂ : Y₁ ⟶ Y₂) :
    whiskerLeftHom X (f₁ + f₂) = whiskerLeftHom X f₁ + whiskerLeftHom X f₂ :=
  Hom.ext (Multiset.map_add _ f₁.bag f₂.bag)

private lemma whiskerLeftHom_single (X : FreeSumCategory C) {Y₁ Y₂ : FreeSumCategory C}
    (u : Y₁.as ⟶ Y₂.as) (n : ℕ) :
    whiskerLeftHom X (single u n : Y₁ ⟶ Y₂) = single (X.as ◁ u) n := by
  ext; simp [whiskerLeftHom, Multiset.map_nsmul]

private lemma zero_whiskerRightHom {X₁ X₂ : FreeSumCategory C} (Y : FreeSumCategory C) :
    whiskerRightHom (0 : X₁ ⟶ X₂) Y = 0 :=
  Hom.ext (Multiset.map_zero _)

private lemma add_whiskerRightHom {X₁ X₂ : FreeSumCategory C}
    (f₁ f₂ : X₁ ⟶ X₂) (Y : FreeSumCategory C) :
    whiskerRightHom (f₁ + f₂) Y = whiskerRightHom f₁ Y + whiskerRightHom f₂ Y :=
  Hom.ext (Multiset.map_add _ f₁.bag f₂.bag)

private lemma single_whiskerRightHom {X₁ X₂ : FreeSumCategory C}
    (u : X₁.as ⟶ X₂.as) (n : ℕ) (Y : FreeSumCategory C) :
    whiskerRightHom (single u n : X₁ ⟶ X₂) Y = single (u ▷ Y.as) n := by
  ext; simp [whiskerRightHom, Multiset.map_nsmul]

/-- Monoidal category structure on `FreeSumCategory C` induced by a monoidal structure on `C`,
with bilinear whiskering and tensor product of morphisms. -/
instance instMonoidalCategory : MonoidalCategory (FreeSumCategory C) where
  tensorObj := tensorObj
  whiskerLeft X {_ _} f := whiskerLeftHom X f
  whiskerRight {_ _} f Y := whiskerRightHom f Y
  tensorHom f g := whiskerRightHom f _ ≫ whiskerLeftHom _ g
  tensorUnit := tensorUnit
  associator X Y Z := (ofFunctor C).mapIso (α_ X.as Y.as Z.as)
  leftUnitor X := (ofFunctor C).mapIso (λ_ X.as)
  rightUnitor X := (ofFunctor C).mapIso (ρ_ X.as)
  tensorHom_def _ _ := rfl
  id_tensorHom_id X₁ X₂ := by
    rw [id_def, id_def, single_whiskerRightHom, whiskerLeftHom_single, single_comp_single,
      MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, one_mul,
      ← id_def]
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := by
    refine hom_induction f₁ (by simp [zero_whiskerRightHom, SumCategory.zero_comp])
      (fun a b ha hb ↦ by simp only [add_whiskerRightHom, SumCategory.add_comp, ha, hb])
      (fun u₁ ↦ ?_)
    refine hom_induction f₂
      (by simp [whiskerLeftHom_zero, SumCategory.comp_zero, SumCategory.zero_comp])
      (fun a b ha hb ↦ by
        simp only [whiskerLeftHom_add, SumCategory.comp_add, SumCategory.add_comp, ha, hb])
      (fun u₂ ↦ ?_)
    refine hom_induction g₁
      (by dsimp [ofFunctor]; simp [zero_whiskerRightHom, SumCategory.zero_comp,
        SumCategory.comp_zero])
      (fun a b ha hb ↦ by
        dsimp [ofFunctor] at ha hb ⊢
        simp only [add_whiskerRightHom, SumCategory.comp_add, SumCategory.add_comp, ha, hb])
      (fun v₁ ↦ ?_)
    refine hom_induction g₂
      (by dsimp [ofFunctor]; simp [whiskerLeftHom_zero, SumCategory.comp_zero])
      (fun a b ha hb ↦ by
        dsimp [ofFunctor] at ha hb ⊢
        simp only [whiskerLeftHom_add, SumCategory.comp_add, ha, hb])
      (fun v₂ ↦ ?_)
    simp only [ofFunctor_map, whiskerLeftHom_single, single_whiskerRightHom, single_comp_single,
      ← MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_comp_tensorHom, mul_one]
  whiskerLeft_id X Y := by
    rw [id_def, whiskerLeftHom_single, MonoidalCategory.whiskerLeft_id, ← id_def]
  id_whiskerRight X Y := by
    rw [id_def, single_whiskerRightHom, MonoidalCategory.id_whiskerRight, ← id_def]
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    refine hom_induction f₁
      (by dsimp [Functor.mapIso, ofFunctor]; simp [zero_whiskerRightHom])
      (fun a b ha hb ↦ by
        simp only [add_whiskerRightHom, SumCategory.add_comp, SumCategory.comp_add, ha, hb])
      (fun u₁ ↦ ?_)
    refine hom_induction f₂
      (by dsimp [Functor.mapIso, ofFunctor]; simp [whiskerLeftHom_zero, zero_whiskerRightHom])
      (fun a b ha hb ↦ by
        simp only [whiskerLeftHom_add, add_whiskerRightHom, SumCategory.add_comp,
          SumCategory.comp_add, ha, hb])
      (fun u₂ ↦ ?_)
    refine hom_induction f₃
      (by dsimp [Functor.mapIso, ofFunctor]; simp [whiskerLeftHom_zero])
      (fun a b ha hb ↦ by
        dsimp [Functor.mapIso, ofFunctor] at ha hb ⊢
        simp only [whiskerLeftHom_add, SumCategory.comp_add, SumCategory.add_comp, ha, hb])
      (fun u₃ ↦ ?_)
    simp only [Functor.mapIso_hom, ofFunctor_map, whiskerLeftHom_single, single_whiskerRightHom,
      single_comp_single, ← MonoidalCategory.tensorHom_def,
      MonoidalCategory.associator_naturality, mul_one]
  leftUnitor_naturality {X Y} f := by
    refine hom_induction f
      (by dsimp [Functor.mapIso, ofFunctor]; simp [whiskerLeftHom_zero])
      (fun a b ha hb ↦ by
        simp only [whiskerLeftHom_add, SumCategory.add_comp, SumCategory.comp_add, ha, hb])
      (fun u ↦ ?_)
    simp only [Functor.mapIso_hom, ofFunctor_map, whiskerLeftHom_single, single_comp_single,
      MonoidalCategory.leftUnitor_naturality, mul_one]
  rightUnitor_naturality {X Y} f := by
    refine hom_induction f
      (by dsimp [Functor.mapIso, ofFunctor]; simp [zero_whiskerRightHom])
      (fun a b ha hb ↦ by
        simp only [add_whiskerRightHom, SumCategory.add_comp, SumCategory.comp_add, ha, hb])
      (fun u ↦ ?_)
    simp only [Functor.mapIso_hom, ofFunctor_map, single_whiskerRightHom, single_comp_single,
      MonoidalCategory.rightUnitor_naturality, mul_one]
  pentagon W X Y Z := by
    simp only [Functor.mapIso_hom, ofFunctor_map, whiskerLeftHom_single, single_whiskerRightHom,
      single_comp_single, mul_one, MonoidalCategory.pentagon]
  triangle X Y := by
    simp only [Functor.mapIso_hom, ofFunctor_map, whiskerLeftHom_single, single_whiskerRightHom,
      single_comp_single, mul_one, MonoidalCategory.triangle]

/-- `FreeSumCategory C` is a monoidal category with sums (`MonoidalSumCategory`). -/
instance instMonoidalSumCategory : MonoidalSumCategory (FreeSumCategory C) where
  whiskerLeft_zero := whiskerLeftHom_zero
  zero_whiskerRight := zero_whiskerRightHom
  whiskerLeft_add := whiskerLeftHom_add
  add_whiskerRight := add_whiskerRightHom

@[simp, grind =]
theorem mk_tensorObj (X Y : C) : (⟨X⟩ : FreeSumCategory C) ⊗ ⟨Y⟩ = ⟨X ⊗ Y⟩ := rfl

@[simp, grind =]
theorem tensorObj_as (X Y : FreeSumCategory C) : (X ⊗ Y).as = X.as ⊗ Y.as := rfl

/-- Definitional expansion of the tensor unit in `FreeSumCategory C`. -/
theorem tensorUnit_eq : (𝟙_ (FreeSumCategory C)) = ⟨𝟙_ C⟩ := rfl

@[simp, grind =]
theorem tensorUnit_as : (𝟙_ (FreeSumCategory C)).as = 𝟙_ C := rfl

@[simp, grind =]
theorem whiskerLeft_single (X : FreeSumCategory C) {Y₁ Y₂ : FreeSumCategory C}
    (u : Y₁.as ⟶ Y₂.as) (n : ℕ) :
    X ◁ (single u n : Y₁ ⟶ Y₂) = single (X.as ◁ u) n :=
  whiskerLeftHom_single X u n

@[simp, grind =]
theorem single_whiskerRight {X₁ X₂ : FreeSumCategory C}
    (u : X₁.as ⟶ X₂.as) (n : ℕ) (Y : FreeSumCategory C) :
    (single u n : X₁ ⟶ X₂) ▷ Y = single (u ▷ Y.as) n :=
  single_whiskerRightHom u n Y

@[simp, grind =]
theorem single_tensorHom_single {X₁ Y₁ X₂ Y₂ : FreeSumCategory C}
    (u : X₁.as ⟶ Y₁.as) (v : X₂.as ⟶ Y₂.as) (m n : ℕ) :
    (single u m : X₁ ⟶ Y₁) ⊗ₘ (single v n : X₂ ⟶ Y₂) = single (u ⊗ₘ v) (m * n) := by
  rw [MonoidalCategory.tensorHom_def, single_whiskerRight, whiskerLeft_single, single_comp_single,
    ← MonoidalCategory.tensorHom_def]

/-- Definitional expansion of the associator in `FreeSumCategory C`. -/
theorem associator_def (X Y Z : FreeSumCategory C) :
    α_ X Y Z = (ofFunctor C).mapIso (α_ X.as Y.as Z.as) := rfl

/-- Definitional expansion of the left unitor in `FreeSumCategory C`. -/
theorem leftUnitor_def (X : FreeSumCategory C) :
    λ_ X = (ofFunctor C).mapIso (λ_ X.as) := rfl

/-- Definitional expansion of the right unitor in `FreeSumCategory C`. -/
theorem rightUnitor_def (X : FreeSumCategory C) :
    ρ_ X = (ofFunctor C).mapIso (ρ_ X.as) := rfl

/-- The canonical inclusion `ofFunctor C : C ⥤ FreeSumCategory C` is strict monoidal (`ε = 𝟙 _`
and `μ X Y = 𝟙 _`). -/
instance instMonoidalOfFunctor : (ofFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun f X' ↦ by simp [ofFunctor_map, id_def]
      μIso_hom_natural_right := fun X' f ↦ by simp [ofFunctor_map, id_def]
      associativity := fun X Y Z ↦ by simp [associator_def, ofFunctor_map, id_def]
      left_unitality := fun X ↦ by simp [leftUnitor_def, ofFunctor_map, id_def]
      right_unitality := fun X ↦ by simp [rightUnitor_def, ofFunctor_map, id_def] }

@[simp]
theorem ofFunctor_ε : Functor.LaxMonoidal.ε (ofFunctor C) = 𝟙 _ := rfl

@[simp]
theorem ofFunctor_μ (X Y : C) : Functor.LaxMonoidal.μ (ofFunctor C) X Y = 𝟙 _ := rfl

@[simp]
theorem ofFunctor_η : Functor.OplaxMonoidal.η (ofFunctor C) = 𝟙 _ := rfl

@[simp]
theorem ofFunctor_δ (X Y : C) : Functor.OplaxMonoidal.δ (ofFunctor C) X Y = 𝟙 _ := rfl

end Monoidal

/-! ### 3. Universal Property `FreeSumCategory.lift` and `FreeSumCategory.liftSum` -/

section Lift

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D] [∀ X Y : D, AddCommMonoid (X ⟶ Y)]

/-- Universal lift of a functor `F : C ⥤ D` into any category `D` equipped with commutative
additive monoid hom-sets and bilinear composition, sending a bag `s` of morphisms to
`(s.map F.map).sum`. -/
@[expose]
def lift (F : C ⥤ D)
    (hzero_comp : ∀ {X Y Z : D} (g : Y ⟶ Z), (0 : X ⟶ Y) ≫ g = 0)
    (hcomp_zero : ∀ {X Y Z : D} (f : X ⟶ Y), f ≫ (0 : Y ⟶ Z) = 0)
    (hadd_comp : ∀ {X Y Z : D} (f₁ f₂ : X ⟶ Y) (g : Y ⟶ Z),
      (f₁ + f₂) ≫ g = f₁ ≫ g + f₂ ≫ g)
    (hcomp_add : ∀ {X Y Z : D} (f : X ⟶ Y) (g₁ g₂ : Y ⟶ Z),
      f ≫ (g₁ + g₂) = f ≫ g₁ + f ≫ g₂) :
    FreeSumCategory C ⥤ D where
  obj X := F.obj X.as
  map f := (f.bag.map F.map).sum
  map_id X := by simp
  map_comp {X Y Z} f g := by
    rcases f with ⟨s⟩
    rcases g with ⟨t⟩
    change ((s.bind fun u ↦ t.map (u ≫ ·)).map F.map).sum =
      (s.map F.map).sum ≫ (t.map F.map).sum
    refine Multiset.induction_on s (by simp [hzero_comp]) fun u s' ihs ↦ ?_
    rw [Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, Multiset.map_cons,
      Multiset.sum_cons, hadd_comp, ihs]
    congr 1
    refine Multiset.induction_on t (by simp [hcomp_zero]) fun v t' iht ↦ ?_
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons,
      Multiset.sum_cons, hcomp_add, F.map_comp, iht]

/-- Universal lift of a functor `F : C ⥤ D` into a `SumCategory D`, sending a bag `s` to
`(s.map F.map).sum`. -/
@[expose]
def liftSum [SumCategory D] (F : C ⥤ D) : FreeSumCategory C ⥤ D :=
  lift F SumCategory.zero_comp SumCategory.comp_zero SumCategory.add_comp SumCategory.comp_add

section LiftSumAPI

variable [SumCategory D] (F : C ⥤ D)

@[simp, grind =]
theorem liftSum_obj (X : FreeSumCategory C) : (liftSum F).obj X = F.obj X.as := rfl

@[simp, grind =]
theorem liftSum_map_zero (X Y : FreeSumCategory C) :
    (liftSum F).map (0 : X ⟶ Y) = 0 := rfl

@[simp, grind =]
theorem liftSum_map_add {X Y : FreeSumCategory C} (f₁ f₂ : X ⟶ Y) :
    (liftSum F).map (f₁ + f₂) = (liftSum F).map f₁ + (liftSum F).map f₂ := by
  change (Multiset.map F.map (f₁.bag + f₂.bag)).sum =
    (Multiset.map F.map f₁.bag).sum + (Multiset.map F.map f₂.bag).sum
  rw [Multiset.map_add, Multiset.sum_add]

@[simp, grind =]
theorem liftSum_map_single {X Y : FreeSumCategory C} (u : X.as ⟶ Y.as) (m : ℕ) :
    (liftSum F).map (single u m : X ⟶ Y) = m • F.map u := by
  dsimp [liftSum, lift, single]
  rw [Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul, Multiset.sum_singleton]

@[simp, grind =]
theorem liftSum_map_ofFunctor {X Y : C} (u : X ⟶ Y) :
    (liftSum F).map ((ofFunctor C).map u) = F.map u := by
  simp [ofFunctor_map]

@[simp]
theorem liftSum_map_nsmul {X Y : FreeSumCategory C} (n : ℕ) (f : X ⟶ Y) :
    (liftSum F).map (n • f) = n • (liftSum F).map f := by
  induction n with
  | zero => rw [zero_nsmul, liftSum_map_zero, zero_nsmul]
  | succ k ih => rw [succ_nsmul, liftSum_map_add, ih, succ_nsmul]

theorem liftSum_map_sum {ι : Type*} {X Y : FreeSumCategory C} (s : Finset ι)
    (f : ι → (X ⟶ Y)) :
    (liftSum F).map (∑ i ∈ s, f i) = ∑ i ∈ s, (liftSum F).map (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, liftSum_map_zero, Finset.sum_empty]
  | insert a s ha ih => rw [Finset.sum_insert ha, liftSum_map_add, ih, Finset.sum_insert ha]

/-- Precomposing `FreeSumCategory.liftSum F` with `ofFunctor C` recovers `F` strictly. -/
@[simp]
theorem ofFunctor_comp_liftSum : ofFunctor C ⋙ liftSum F = F :=
  Functor.ext (fun _ ↦ rfl) (fun _ _ u ↦
    (liftSum_map_ofFunctor F u).trans ((Category.id_comp _).symm.trans
      (congrArg (_ ≫ ·) (Category.comp_id _).symm)))

/-- Uniqueness of `FreeSumCategory.liftSum`: any functor `G : FreeSumCategory C ⥤ D` preserving
`0` and `+` on morphisms and satisfying `ofFunctor C ⋙ G = F` equals `liftSum F`. -/
theorem liftSum_unique (G : FreeSumCategory C ⥤ D)
    (hG_zero : ∀ (X Y : FreeSumCategory C), G.map (0 : X ⟶ Y) = 0)
    (hG_add : ∀ {X Y : FreeSumCategory C} (f₁ f₂ : X ⟶ Y),
      G.map (f₁ + f₂) = G.map f₁ + G.map f₂)
    (hG_of : ofFunctor C ⋙ G = F) :
    G = liftSum F := by
  subst hG_of
  refine Functor.ext (fun X ↦ by cases X; rfl) (fun X Y f ↦ ?_)
  rcases X with ⟨X⟩
  rcases Y with ⟨Y⟩
  have hmap : ∀ (u : (⟨X⟩ : FreeSumCategory C) ⟶ ⟨Y⟩),
      G.map u = (liftSum (ofFunctor C ⋙ G)).map u := by
    intro u
    refine hom_induction u ?_ ?_ ?_
    · rw [hG_zero, liftSum_map_zero]; rfl
    · intro g h hg hh
      rw [hG_add, liftSum_map_add, hg, hh]; rfl
    · intro v
      dsimp [liftSum, lift, ofFunctor]
      simp
  exact (hmap f).trans
    ((Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))

end LiftSumAPI

section LiftMonoidal

variable [MonoidalCategory C] [MonoidalCategory D] [SumCategory D]

/-- When `F : C ⥤ D` is lax monoidal and `D` is a `MonoidalSumCategory`, `liftSum F` inherits a
`LaxMonoidal` structure with the same `ε` and `μ` as `F`. -/
instance instLaxMonoidalLiftSum [MonoidalSumCategory D] (F : C ⥤ D) [F.LaxMonoidal] :
    (liftSum F).LaxMonoidal where
  ε := Functor.LaxMonoidal.ε F
  μ X Y := Functor.LaxMonoidal.μ F X.as Y.as
  μ_natural_left {X Y} f X' := by
    refine hom_induction f ?_ ?_ ?_
    · dsimp [liftSum, lift]
      simp
    · intro g h hg hh
      dsimp [liftSum, lift] at hg hh ⊢
      change (Multiset.map F.map (g + h).bag).sum ▷ F.obj X'.as ≫
          Functor.LaxMonoidal.μ F Y.as X'.as =
        Functor.LaxMonoidal.μ F X.as X'.as ≫
          (Multiset.map F.map (whiskerRightHom (g + h) X').bag).sum
      rw [add_bag, Multiset.map_add, Multiset.sum_add, MonoidalSumCategory.add_whiskerRight,
        SumCategory.add_comp, hg, hh, add_whiskerRightHom, add_bag, Multiset.map_add,
        Multiset.sum_add, SumCategory.comp_add]
      rfl
    · intro u
      dsimp [liftSum, lift, ofFunctor]
      change (Multiset.map F.map ({u} : Multiset (X.as ⟶ Y.as))).sum ▷ F.obj X'.as ≫
          Functor.LaxMonoidal.μ F Y.as X'.as =
        Functor.LaxMonoidal.μ F X.as X'.as ≫
          (Multiset.map F.map (whiskerRightHom ⟨{u}⟩ X').bag).sum
      simp [whiskerRightHom]
  μ_natural_right {X Y} X' f := by
    refine hom_induction f ?_ ?_ ?_
    · dsimp [liftSum, lift]
      simp
    · intro g h hg hh
      dsimp [liftSum, lift] at hg hh ⊢
      change F.obj X'.as ◁ (Multiset.map F.map (g + h).bag).sum ≫
          Functor.LaxMonoidal.μ F X'.as Y.as =
        Functor.LaxMonoidal.μ F X'.as X.as ≫
          (Multiset.map F.map (whiskerLeftHom X' (g + h)).bag).sum
      rw [add_bag, Multiset.map_add, Multiset.sum_add, MonoidalSumCategory.whiskerLeft_add,
        SumCategory.add_comp, hg, hh, whiskerLeftHom_add, add_bag, Multiset.map_add,
        Multiset.sum_add, SumCategory.comp_add]
      rfl
    · intro u
      dsimp [liftSum, lift, ofFunctor]
      change F.obj X'.as ◁ (Multiset.map F.map ({u} : Multiset (X.as ⟶ Y.as))).sum ≫
          Functor.LaxMonoidal.μ F X'.as Y.as =
        Functor.LaxMonoidal.μ F X'.as X.as ≫
          (Multiset.map F.map (whiskerLeftHom X' ⟨{u}⟩).bag).sum
      simp [whiskerLeftHom]
  associativity X Y Z := by
    dsimp [liftSum, lift, associator_def, ofFunctor]
    simp [Functor.LaxMonoidal.associativity]
  left_unitality X := by
    dsimp [liftSum, lift, leftUnitor_def, ofFunctor]
    simp [Functor.LaxMonoidal.left_unitality]
  right_unitality X := by
    dsimp [liftSum, lift, rightUnitor_def, ofFunctor]
    simp [Functor.LaxMonoidal.right_unitality]

/-- When `F : C ⥤ D` is oplax monoidal and `D` is a `MonoidalSumCategory`, `liftSum F` inherits an
`OplaxMonoidal` structure with the same `η` and `δ` as `F`. -/
instance instOplaxMonoidalLiftSum [MonoidalSumCategory D] (F : C ⥤ D) [F.OplaxMonoidal] :
    (liftSum F).OplaxMonoidal where
  η := Functor.OplaxMonoidal.η F
  δ X Y := Functor.OplaxMonoidal.δ F X.as Y.as
  δ_natural_left {X Y} f X' := by
    refine hom_induction f ?_ ?_ ?_
    · dsimp [liftSum, lift]
      simp
    · intro g h hg hh
      dsimp [liftSum, lift] at hg hh ⊢
      change Functor.OplaxMonoidal.δ F X.as X'.as ≫
          (Multiset.map F.map (g + h).bag).sum ▷ F.obj X'.as =
        (Multiset.map F.map (whiskerRightHom (g + h) X').bag).sum ≫
          Functor.OplaxMonoidal.δ F Y.as X'.as
      rw [add_bag, Multiset.map_add, Multiset.sum_add, MonoidalSumCategory.add_whiskerRight,
        SumCategory.comp_add, hg, hh, add_whiskerRightHom, add_bag, Multiset.map_add,
        Multiset.sum_add, SumCategory.add_comp]
      rfl
    · intro u
      dsimp [liftSum, lift, ofFunctor]
      change Functor.OplaxMonoidal.δ F X.as X'.as ≫
          (Multiset.map F.map ({u} : Multiset (X.as ⟶ Y.as))).sum ▷ F.obj X'.as =
        (Multiset.map F.map (whiskerRightHom ⟨{u}⟩ X').bag).sum ≫
          Functor.OplaxMonoidal.δ F Y.as X'.as
      simp [whiskerRightHom]
  δ_natural_right {X Y} X' f := by
    refine hom_induction f ?_ ?_ ?_
    · dsimp [liftSum, lift]
      simp
    · intro g h hg hh
      dsimp [liftSum, lift] at hg hh ⊢
      change Functor.OplaxMonoidal.δ F X'.as X.as ≫
          F.obj X'.as ◁ (Multiset.map F.map (g + h).bag).sum =
        (Multiset.map F.map (whiskerLeftHom X' (g + h)).bag).sum ≫
          Functor.OplaxMonoidal.δ F X'.as Y.as
      rw [add_bag, Multiset.map_add, Multiset.sum_add, MonoidalSumCategory.whiskerLeft_add,
        SumCategory.comp_add, hg, hh, whiskerLeftHom_add, add_bag, Multiset.map_add,
        Multiset.sum_add, SumCategory.add_comp]
      rfl
    · intro u
      dsimp [liftSum, lift, ofFunctor]
      change Functor.OplaxMonoidal.δ F X'.as X.as ≫
          F.obj X'.as ◁ (Multiset.map F.map ({u} : Multiset (X.as ⟶ Y.as))).sum =
        (Multiset.map F.map (whiskerLeftHom X' ⟨{u}⟩).bag).sum ≫
          Functor.OplaxMonoidal.δ F X'.as Y.as
      simp [whiskerLeftHom]
  oplax_associativity X Y Z := by
    dsimp [liftSum, lift, associator_def, ofFunctor]
    simp
  oplax_left_unitality X := by
    dsimp [liftSum, lift, leftUnitor_def, ofFunctor]
    simp
  oplax_right_unitality X := by
    dsimp [liftSum, lift, rightUnitor_def, ofFunctor]
    simp

/-- When `F : C ⥤ D` is strong monoidal and `D` is a `MonoidalSumCategory`, `liftSum F` inherits
a strong `Monoidal` structure with the same `ε`, `μ`, `η`, and `δ` as `F`. -/
instance instMonoidalLiftSum [MonoidalSumCategory D] (F : C ⥤ D) [F.Monoidal] :
    (liftSum F).Monoidal where
  ε_η := Functor.Monoidal.ε_η F
  η_ε := Functor.Monoidal.η_ε F
  μ_δ X Y := Functor.Monoidal.μ_δ F X.as Y.as
  δ_μ X Y := Functor.Monoidal.δ_μ F X.as Y.as

@[simp]
theorem liftSum_ε [MonoidalSumCategory D] (F : C ⥤ D) [F.LaxMonoidal] :
    Functor.LaxMonoidal.ε (liftSum F) = Functor.LaxMonoidal.ε F := rfl

@[simp]
theorem liftSum_μ [MonoidalSumCategory D] (F : C ⥤ D) [F.LaxMonoidal]
    (X Y : FreeSumCategory C) :
    Functor.LaxMonoidal.μ (liftSum F) X Y = Functor.LaxMonoidal.μ F X.as Y.as := rfl

@[simp]
theorem liftSum_η [MonoidalSumCategory D] (F : C ⥤ D) [F.OplaxMonoidal] :
    Functor.OplaxMonoidal.η (liftSum F) = Functor.OplaxMonoidal.η F := rfl

@[simp]
theorem liftSum_δ [MonoidalSumCategory D] (F : C ⥤ D) [F.OplaxMonoidal]
    (X Y : FreeSumCategory C) :
    Functor.OplaxMonoidal.δ (liftSum F) X Y = Functor.OplaxMonoidal.δ F X.as Y.as := rfl

end LiftMonoidal
end Lift
end FreeSumCategory
end CategoryTheory
