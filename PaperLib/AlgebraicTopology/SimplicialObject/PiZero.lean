module

public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.CategoryTheory.Limits.Shapes.Reflexive

/-!
# Connected Components, Zero-Simplex Evaluation, and Constant Simplicial Adjunctions

This module develops the categorical connected-components functor `piZero`, zero-simplex evaluation
`evZero`, and their adjoint relationships with the constant simplicial and cosimplicial object
functors in an arbitrary category `C`:

1. **Zero-simplex evaluation and the right-adjoint constant functor**: `evZero C` evaluates a
   simplicial object at `⦋0⦌`, and uniqueness of morphisms into `⦋0⦌` in `SimplexCategory` yields
   an explicit Hom-set equivalence `constHomEquiv` and adjunction
   `constEvZeroAdj : const C ⊣ evZero C` displaying `const C` as fully faithful
   (`constFullyFaithful`).
2. **Coequalizing morphisms into constant objects and sharp augmentations**: any morphism
   `f : X _⦋0⦌ ⟶ B` satisfying `X.δ 1 ≫ f = X.δ 0 ≫ f` equalizes all vertex maps `⦋0⦌ ⟶ m`
   (`map_const_comp_eq_of_δ_comp_eq`), yielding `homConstEquiv` and the sharp augmentation
   constructor `augmentOfδEq` (`augmentOfδEq_def`), while `X.σ 0` exhibits `(X.δ 1, X.δ 0)` as a
   reflexive pair
   (`isReflexivePair_δ`).
3. **Colimit reduction and the reflexive `piZero` left adjoint**: cocones on `X` correspond to
   coforks on `(X.δ 1, X.δ 0)` (`coconeOfCofork`, `coforkOfCocone`, `isColimitCoconeOfCofork`,
   `isColimitCoforkOfCocone`, `hasColimit_iff_hasCoequalizer`,
   `hasColimit_of_hasReflexiveCoequalizers`, `colimitIsoCoequalizer`). When `C` has reflexive
   coequalizers, `piZero C` forms the left adjoint `piZeroConstAdj : piZero C ⊣ const C`, satisfies
   `constCompPiZeroIso : const C ⋙ piZero C ≅ 𝟭 C` and orientation-reversal invariance
   `opFunctorCompPiZeroIso`, and specializes in `SSet` to `π₀IsoColimit` and `π₀FunctorIsoPiZero`,
   together with `[Nontrivial]` witnesses on `Δ[1]` and `(const (Type 0)).obj Bool`.
4. **Dual cosimplicial evaluation, coreflexive equalizers, and limit reduction**: dual constructions
   in `CategoryTheory.CosimplicialObject` (`evZero`, `evZeroConstAdj`, `constCompEvZeroIso`,
   `constFullyFaithful`, `isCoreflexivePair_δ`, `map_comp_const_eq_of_comp_δ_eq`,
   `constToCosimplicialEquiv`, `hasLimit_iff_hasEqualizer`, `limitIsoEqualizer`).

## Main declarations

* `CategoryTheory.SimplicialObject.evZero`
* `CategoryTheory.SimplicialObject.constHomEquiv`
* `CategoryTheory.SimplicialObject.constEvZeroAdj`
* `CategoryTheory.SimplicialObject.constCompEvZeroIso`
* `CategoryTheory.SimplicialObject.constFullyFaithful`
* `CategoryTheory.SimplicialObject.map_const_comp_eq_of_δ_comp_eq`
* `CategoryTheory.SimplicialObject.homConstEquiv`
* `CategoryTheory.SimplicialObject.augmentOfδEq`
* `CategoryTheory.SimplicialObject.isReflexivePair_δ`
* `CategoryTheory.SimplicialObject.coconeOfCofork`
* `CategoryTheory.SimplicialObject.coforkOfCocone`
* `CategoryTheory.SimplicialObject.isColimitCoconeOfCofork`
* `CategoryTheory.SimplicialObject.isColimitCoforkOfCocone`
* `CategoryTheory.SimplicialObject.hasColimit_iff_hasCoequalizer`
* `CategoryTheory.SimplicialObject.hasColimit_of_hasReflexiveCoequalizers`
* `CategoryTheory.SimplicialObject.colimitIsoCoequalizer`
* `CategoryTheory.SimplicialObject.piZero`
* `CategoryTheory.SimplicialObject.toPiZero`
* `CategoryTheory.SimplicialObject.toPiZeroNatTrans`
* `CategoryTheory.SimplicialObject.instEpiToPiZeroNatTrans`
* `CategoryTheory.SimplicialObject.piZeroHomEquiv`
* `CategoryTheory.SimplicialObject.piZeroConstAdj`
* `CategoryTheory.SimplicialObject.constCompPiZeroIso`
* `CategoryTheory.SimplicialObject.isIso_toPiZero_const`
* `CategoryTheory.SimplicialObject.opFunctorCompPiZeroIso`
* `SSet.π₀IsoColimit`
* `SSet.π₀IsoPiZeroObj`
* `SSet.π₀FunctorIsoPiZero`
* `SSet.not_isIso_toPiZero_stdSimplex_one`
* `SSet.isIso_toPiZero_const_bool`
* `CategoryTheory.CosimplicialObject.evZero`
* `CategoryTheory.CosimplicialObject.evZeroConstAdj`
* `CategoryTheory.CosimplicialObject.constCompEvZeroIso`
* `CategoryTheory.CosimplicialObject.constFullyFaithful`
* `CategoryTheory.CosimplicialObject.isCoreflexivePair_δ`
* `CategoryTheory.CosimplicialObject.map_comp_const_eq_of_comp_δ_eq`
* `CategoryTheory.CosimplicialObject.constToCosimplicialEquiv`
* `CategoryTheory.CosimplicialObject.hasLimit_iff_hasEqualizer`
* `CategoryTheory.CosimplicialObject.limitIsoEqualizer`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

universe v u

namespace CategoryTheory.SimplicialObject

section EvZeroAndConst

variable (C : Type u) [Category.{v} C]

/-- Evaluation of a simplicial object in `C` at the `0`-simplex `⦋0⦌`. -/
def evZero : SimplicialObject C ⥤ C := (evaluation SimplexCategoryᵒᵖ C).obj (op ⦋0⦌)

/-- Unfolded definition of `SimplicialObject.evZero` as evaluation at `op ⦋0⦌`. -/
theorem evZero_def : evZero C = (evaluation SimplexCategoryᵒᵖ C).obj (op ⦋0⦌) := rfl

variable {C}

/-- Object action of `evZero C` sends `X` to `X _⦋0⦌`. -/
@[simp, grind =] theorem evZero_obj (X : SimplicialObject C) : (evZero C).obj X = X _⦋0⦌ := rfl

/-- Morphism action of `evZero C` evaluates `f` at `op ⦋0⦌`. -/
@[simp, grind =] theorem evZero_map {X Y : SimplicialObject C} (f : X ⟶ Y) :
    (evZero C).map f = f.app (op ⦋0⦌) := rfl

/-- Morphisms from the constant simplicial object on `A` into `X` correspond bijectively to
morphisms `A ⟶ X _⦋0⦌` via evaluation at `op ⦋0⦌`. -/
def constHomEquiv (A : C) (X : SimplicialObject C) :
    ((const C).obj A ⟶ X) ≃ (A ⟶ X _⦋0⦌) where
  toFun η := η.app (op ⦋0⦌)
  invFun g :=
    { app m := g ≫ X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op
      naturality m₁ m₂ φ := by
        dsimp
        rw [Category.id_comp, Category.assoc, ← X.map_comp]
        have hφ : (SimplexCategory.const m₂.unop ⦋0⦌ 0).op =
            (SimplexCategory.const m₁.unop ⦋0⦌ 0).op ≫ φ :=
          Quiver.Hom.unop_inj (SimplexCategory.eq_const_to_zero _).symm
        rw [hφ] }
  left_inv η := by
    ext m
    have h := η.naturality (SimplexCategory.const m.unop ⦋0⦌ 0).op
    dsimp at h ⊢
    rw [Category.id_comp] at h
    exact h.symm
  right_inv g := by
    dsimp
    rw [SimplexCategory.const_eq_id, op_id, X.map_id, Category.comp_id]

/-- Definitional expansion of `constHomEquiv A X`. -/
theorem constHomEquiv_def (A : C) (X : SimplicialObject C) :
    constHomEquiv A X =
      { toFun := fun η ↦ η.app (op ⦋0⦌)
        invFun := (constHomEquiv A X).invFun
        left_inv := (constHomEquiv A X).left_inv
        right_inv := (constHomEquiv A X).right_inv } := rfl

/-- The forward map of `constHomEquiv A X` evaluates a morphism at `op ⦋0⦌`. -/
@[simp, grind =]
theorem constHomEquiv_apply (A : C) (X : SimplicialObject C) (η : (const C).obj A ⟶ X) :
    constHomEquiv A X η = η.app (op ⦋0⦌) := rfl

/-- Component at `m` of the inverse map of `constHomEquiv A X`. -/
@[simp, grind =]
theorem constHomEquiv_symm_apply_app (A : C) (X : SimplicialObject C) (g : A ⟶ X _⦋0⦌)
    (m : SimplexCategoryᵒᵖ) :
    ((constHomEquiv A X).symm g).app m = g ≫ X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op := rfl

/-- Component at `op ⦋n⦌` of the inverse map of `constHomEquiv A X`. -/
theorem constHomEquiv_symm_apply_app_op_mk (A : C) (X : SimplicialObject C) (g : A ⟶ X _⦋0⦌)
    (n : ℕ) :
    ((constHomEquiv A X).symm g).app (op ⦋n⦌) =
      g ≫ X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op := rfl

variable (C)

/-- The constant simplicial object functor is left adjoint to evaluation at `⦋0⦌`. -/
def constEvZeroAdj : const C ⊣ evZero C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := constHomEquiv
      homEquiv_naturality_left_symm f g := by
        ext m
        exact Category.assoc f g _
      homEquiv_naturality_right η g := rfl }

/-- The Hom-set equivalence of `constEvZeroAdj C` is `constHomEquiv`. -/
@[simp] theorem constEvZeroAdj_homEquiv (A : C) (X : SimplicialObject C) :
    (constEvZeroAdj C).homEquiv A X = constHomEquiv A X := by simp [constEvZeroAdj]

/-- The unit of `constEvZeroAdj C` at `A` is `𝟙 A`. -/
@[simp] theorem constEvZeroAdj_unit_app (A : C) : (constEvZeroAdj C).unit.app A = 𝟙 A := rfl

/-- Component at `m` of the counit of `constEvZeroAdj C` at `X`. -/
@[simp] theorem constEvZeroAdj_counit_app_app (X : SimplicialObject C) (m : SimplexCategoryᵒᵖ) :
    ((constEvZeroAdj C).counit.app X).app m =
      X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op := by
  change ((constHomEquiv (X _⦋0⦌) X).symm (𝟙 (X _⦋0⦌))).app m = _
  simp

/-- Composing the constant simplicial functor with zero-simplex evaluation is canonically
isomorphic to the identity functor on `C`. -/
def constCompEvZeroIso : const C ⋙ evZero C ≅ 𝟭 C := Iso.refl _

/-- The forward component of `constCompEvZeroIso C` at `A` is `𝟙 A`. -/
@[simp] theorem constCompEvZeroIso_hom_app (A : C) : (constCompEvZeroIso C).hom.app A = 𝟙 A := rfl

/-- The inverse component of `constCompEvZeroIso C` at `A` is `𝟙 A`. -/
@[simp] theorem constCompEvZeroIso_inv_app (A : C) : (constCompEvZeroIso C).inv.app A = 𝟙 A := rfl

/-- The constant simplicial object functor `const C : C ⥤ SimplicialObject C` is fully faithful. -/
def constFullyFaithful : (const C).FullyFaithful where
  preimage f := f.app (op ⦋0⦌)
  map_preimage f := by
    ext m
    have h := f.naturality (SimplexCategory.const m.unop ⦋0⦌ 0).op
    dsimp at h ⊢
    rw [Category.id_comp, Category.comp_id] at h
    exact h.symm
  preimage_map _ := rfl

/-- The constant simplicial object functor is full. -/
instance instFullConst : (const C).Full := (constFullyFaithful C).full

/-- The constant simplicial object functor is faithful. -/
instance instFaithfulConst : (const C).Faithful := (constFullyFaithful C).faithful

end EvZeroAndConst

section HomIntoConst

variable {C : Type u} [Category.{v} C]

private lemma map_const_comp_eq_of_le (X : SimplicialObject C) {B : C} (f : X _⦋0⦌ ⟶ B)
    (hf : X.δ 1 ≫ f = X.δ 0 ≫ f) {n : ℕ} {g₁ g₂ : ⦋0⦌ ⟶ ⦋n⦌}
    (hle : g₁.toOrderHom 0 ≤ g₂.toOrderHom 0) :
    X.map g₁.op ≫ f = X.map g₂.op ≫ f := by
  let e : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe (g₁.toOrderHom 0) (g₂.toOrderHom 0) hle
  have he₁ : SimplexCategory.δ 1 ≫ e = g₁ :=
    SimplexCategory.Hom.ext_zero_left _ _ rfl
  have he₂ : SimplexCategory.δ 0 ≫ e = g₂ :=
    SimplexCategory.Hom.ext_zero_left _ _ rfl
  calc
    X.map g₁.op ≫ f = X.map e.op ≫ X.δ 1 ≫ f := by
      rw [← he₁, op_comp, X.map_comp, Category.assoc, SimplicialObject.δ_def]
    _ = X.map e.op ≫ X.δ 0 ≫ f := by rw [hf]
    _ = X.map g₂.op ≫ f := by
      rw [← he₂, op_comp, X.map_comp, Category.assoc, SimplicialObject.δ_def]

/-- Any morphism `f : X _⦋0⦌ ⟶ B` coequalizing `X.δ 1` and `X.δ 0` equalizes the induced actions of
any two vertex maps `g₁ g₂ : ⦋0⦌ ⟶ m` in `SimplexCategory`. -/
theorem map_const_comp_eq_of_δ_comp_eq (X : SimplicialObject C) {B : C} (f : X _⦋0⦌ ⟶ B)
    (hf : X.δ 1 ≫ f = X.δ 0 ≫ f) (m : SimplexCategory) (g₁ g₂ : ⦋0⦌ ⟶ m) :
    X.map g₁.op ≫ f = X.map g₂.op ≫ f := by
  rcases m with ⟨n⟩
  rcases le_total (g₁.toOrderHom 0) (g₂.toOrderHom 0) with hle | hge
  · exact map_const_comp_eq_of_le X f hf hle
  · exact (map_const_comp_eq_of_le X f hf hge).symm

/-- Morphisms from a simplicial object `X` to `(const C).obj B` correspond bijectively to morphisms
`f : X _⦋0⦌ ⟶ B` satisfying `X.δ 1 ≫ f = X.δ 0 ≫ f`. -/
def homConstEquiv (X : SimplicialObject C) (B : C) :
    (X ⟶ (const C).obj B) ≃ { f : X _⦋0⦌ ⟶ B // X.δ 1 ≫ f = X.δ 0 ≫ f } where
  toFun η :=
    ⟨η.app (op ⦋0⦌), by
      have h₁ := η.naturality (SimplexCategory.δ (n := 0) 1).op
      have h₀ := η.naturality (SimplexCategory.δ (n := 0) 0).op
      dsimp [SimplicialObject.δ] at h₁ h₀ ⊢
      rw [Category.comp_id] at h₁ h₀
      exact h₁.trans h₀.symm⟩
  invFun f := (X.augment B f.1 (map_const_comp_eq_of_δ_comp_eq X f.1 f.2)).hom
  left_inv η := by
    ext m
    have h := η.naturality (SimplexCategory.const ⦋0⦌ m.unop 0).op
    dsimp at h ⊢
    rwa [Category.comp_id] at h
  right_inv f := Subtype.ext (X.augment_hom_zero B f.1 (map_const_comp_eq_of_δ_comp_eq X f.1 f.2))

/-- The underlying morphism of `homConstEquiv X B η` is `η.app (op ⦋0⦌)`. -/
@[simp, grind =]
theorem homConstEquiv_apply_coe (X : SimplicialObject C) (B : C) (η : X ⟶ (const C).obj B) :
    (homConstEquiv X B η : X _⦋0⦌ ⟶ B) = η.app (op ⦋0⦌) := rfl

/-- Component at `m` of the inverse map of `homConstEquiv X B`. -/
@[simp, grind =] theorem homConstEquiv_symm_apply_app (X : SimplicialObject C) (B : C)
    (f : { f : X _⦋0⦌ ⟶ B // X.δ 1 ≫ f = X.δ 0 ≫ f }) (m : SimplexCategoryᵒᵖ) :
    ((homConstEquiv X B).symm f).app m = X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op ≫ f.1 := rfl

/-- At `op ⦋0⦌`, the inverse map of `homConstEquiv X B` recovers `f.1`. -/
theorem homConstEquiv_symm_apply_app_op_mk_zero (X : SimplicialObject C) (B : C)
    (f : { f : X _⦋0⦌ ⟶ B // X.δ 1 ≫ f = X.δ 0 ≫ f }) :
    ((homConstEquiv X B).symm f).app (op ⦋0⦌) = f.1 :=
  X.augment_hom_zero B f.1 (map_const_comp_eq_of_δ_comp_eq X f.1 f.2)

/-- Construct an augmented simplicial object from a single `0`-simplex morphism `f : X _⦋0⦌ ⟶ B`
satisfying `X.δ 1 ≫ f = X.δ 0 ≫ f`, without higher-degree obligations. -/
def augmentOfδEq (X : SimplicialObject C) {B : C} (f : X _⦋0⦌ ⟶ B)
    (hf : X.δ 1 ≫ f = X.δ 0 ≫ f) : Augmented C :=
  X.augment B f (map_const_comp_eq_of_δ_comp_eq X f hf)

/-- Unfolded definition of `X.augmentOfδEq f hf` via `SimplicialObject.augment`. -/
theorem augmentOfδEq_def (X : SimplicialObject C) {B : C} (f : X _⦋0⦌ ⟶ B)
    (hf : X.δ 1 ≫ f = X.δ 0 ≫ f) :
    X.augmentOfδEq f hf = X.augment B f (map_const_comp_eq_of_δ_comp_eq X f hf) := rfl

/-- The underlying simplicial object of `X.augmentOfδEq f hf` is `X`. -/
@[simp] theorem augmentOfδEq_left (X : SimplicialObject C) {B : C} (f : X _⦋0⦌ ⟶ B)
    (hf : X.δ 1 ≫ f = X.δ 0 ≫ f) : (X.augmentOfδEq f hf).left = X := rfl

/-- The augmentation object of `X.augmentOfδEq f hf` is `B`. -/
@[simp] theorem augmentOfδEq_right (X : SimplicialObject C) {B : C} (f : X _⦋0⦌ ⟶ B)
    (hf : X.δ 1 ≫ f = X.δ 0 ≫ f) : (X.augmentOfδEq f hf).right = B := rfl

/-- In degree `0`, the augmentation morphism of `X.augmentOfδEq f hf` is `f`. -/
@[simp] theorem augmentOfδEq_hom_app_zero (X : SimplicialObject C) {B : C} (f : X _⦋0⦌ ⟶ B)
    (hf : X.δ 1 ≫ f = X.δ 0 ≫ f) : (X.augmentOfδEq f hf).hom.app (op ⦋0⦌) = f :=
  X.augment_hom_zero B f _

/-- The face maps `X.δ 1, X.δ 0 : X _⦋1⦌ ⟶ X _⦋0⦌` form a reflexive pair with common section
`X.σ 0`. -/
instance isReflexivePair_δ (X : SimplicialObject C) :
    IsReflexivePair (X.δ (n := 0) 1) (X.δ 0) :=
  IsReflexivePair.mk' (X.σ 0) (X.δ_comp_σ_succ (i := 0)) (X.δ_comp_σ_self (i := 0))

end HomIntoConst

section ColimitReduction

variable {C : Type u} [Category.{v} C]

/-- Extend a cofork on `(X.δ 1, X.δ 0)` to a cocone over the entire simplicial object `X`. -/
def coconeOfCofork (X : SimplicialObject C)
    (c : Cofork (X.δ (n := 0) 1) (X.δ 0)) : Cocone X where
  pt := c.pt
  ι := (homConstEquiv X c.pt).symm ⟨c.π, c.condition⟩

/-- The nadir of `coconeOfCofork X c` is `c.pt`. -/
@[simp] theorem coconeOfCofork_pt (X : SimplicialObject C)
    (c : Cofork (X.δ (n := 0) 1) (X.δ 0)) : (coconeOfCofork X c).pt = c.pt := rfl

/-- The leg of `coconeOfCofork X c` at `m` is `X.map (const ⦋0⦌ m.unop 0).op ≫ c.π`. -/
@[simp] theorem coconeOfCofork_ι_app (X : SimplicialObject C)
    (c : Cofork (X.δ (n := 0) 1) (X.δ 0)) (m : SimplexCategoryᵒᵖ) :
    (coconeOfCofork X c).ι.app m = X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op ≫ c.π := rfl

/-- Restrict a cocone over a simplicial object `X` to a cofork on `(X.δ 1, X.δ 0)`. -/
def coforkOfCocone (X : SimplicialObject C) (c : Cocone X) :
    Cofork (X.δ (n := 0) 1) (X.δ 0) :=
  Cofork.ofπ (c.ι.app (op ⦋0⦌)) (homConstEquiv X c.pt c.ι).2

/-- The nadir of `coforkOfCocone X c` is `c.pt`. -/
@[simp] theorem coforkOfCocone_pt (X : SimplicialObject C) (c : Cocone X) :
    (coforkOfCocone X c).pt = c.pt := rfl

/-- The cofork morphism of `coforkOfCocone X c` is `c.ι.app (op ⦋0⦌)`. -/
@[simp] theorem coforkOfCocone_π (X : SimplicialObject C) (c : Cocone X) :
    (coforkOfCocone X c).π = c.ι.app (op ⦋0⦌) := rfl

/-- A colimit cofork on `(X.δ 1, X.δ 0)` induces a colimit cocone over `X`. -/
def isColimitCoconeOfCofork (X : SimplicialObject C)
    {c : Cofork (X.δ (n := 0) 1) (X.δ 0)} (hc : IsColimit c) :
    IsColimit (coconeOfCofork X c) where
  desc s := hc.desc (coforkOfCocone X s)
  fac s m := by
    let d : c.pt ⟶ s.pt := hc.desc (coforkOfCocone X s)
    have hd : c.π ≫ d = s.ι.app (op ⦋0⦌) := hc.fac (coforkOfCocone X s) WalkingParallelPair.one
    change (X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op ≫ c.π) ≫ d = s.ι.app m
    rw [Category.assoc, hd]
    exact s.w (SimplexCategory.const ⦋0⦌ m.unop 0).op
  uniq s g hg := by
    let g' : c.pt ⟶ s.pt := g
    let d : c.pt ⟶ s.pt := hc.desc (coforkOfCocone X s)
    have hd : c.π ≫ d = s.ι.app (op ⦋0⦌) := hc.fac (coforkOfCocone X s) WalkingParallelPair.one
    have hg₀ : (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op ≫ c.π) ≫ g' = s.ι.app (op ⦋0⦌) :=
      hg (op ⦋0⦌)
    rw [SimplexCategory.const_eq_id, op_id, X.map_id, Category.id_comp] at hg₀
    change g' = d
    exact Cofork.IsColimit.hom_ext hc (hg₀.trans hd.symm)

/-- A colimit cocone over `X` restricts to a colimit cofork on `(X.δ 1, X.δ 0)`. -/
def isColimitCoforkOfCocone (X : SimplicialObject C)
    {c : Cocone X} (hc : IsColimit c) :
    IsColimit (coforkOfCocone X c) :=
  Cofork.IsColimit.mk _
    (fun s ↦ hc.desc (coconeOfCofork X s))
    (fun _ ↦ by simp [coconeOfCofork, SimplexCategory.const_eq_id])
    (fun s g hg ↦ by
      let g' : c.pt ⟶ s.pt := g
      let d : c.pt ⟶ s.pt := hc.desc (coconeOfCofork X s)
      have hg' : c.ι.app (op ⦋0⦌) ≫ g' = s.π := hg
      change g' = d
      refine hc.hom_ext fun m ↦ ?_
      have hd : c.ι.app m ≫ d = X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op ≫ s.π :=
        hc.fac (coconeOfCofork X s) m
      rw [hd, ← c.w (SimplexCategory.const ⦋0⦌ m.unop 0).op, Category.assoc, hg'])

/-- A simplicial object `X` has a colimit in `C` if and only if `(X.δ 1, X.δ 0)` has a
coequalizer in `C`. -/
theorem hasColimit_iff_hasCoequalizer (X : SimplicialObject C) :
    HasColimit X ↔ HasCoequalizer (X.δ (n := 0) 1) (X.δ 0) :=
  ⟨fun _ ↦ ⟨⟨_, isColimitCoforkOfCocone X (colimit.isColimit X)⟩⟩,
    fun _ ↦ ⟨⟨_, isColimitCoconeOfCofork X (colimit.isColimit _)⟩⟩⟩

/-- Every simplicial object valued in a category with reflexive coequalizers has a colimit. -/
theorem hasColimit_of_hasReflexiveCoequalizers [HasReflexiveCoequalizers C]
    (X : SimplicialObject C) : HasColimit X :=
  (hasColimit_iff_hasCoequalizer X).mpr inferInstance

/-- The colimit of a simplicial object `X` is canonically isomorphic to the coequalizer of its
face maps `X.δ 1` and `X.δ 0`. -/
noncomputable def colimitIsoCoequalizer (X : SimplicialObject C) [HasColimit X]
    [HasCoequalizer (X.δ (n := 0) 1) (X.δ 0)] :
    colimit X ≅ coequalizer (X.δ (n := 0) 1) (X.δ 0) :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit X)
    (isColimitCoconeOfCofork X (coequalizerIsCoequalizer (X.δ (n := 0) 1) (X.δ 0)))

/-- The `0`-simplex colimit leg followed by `(colimitIsoCoequalizer X).hom` is the coequalizer
projection `coequalizer.π (X.δ 1) (X.δ 0)`. -/
@[reassoc (attr := simp)]
theorem ι_zero_colimitIsoCoequalizer_hom (X : SimplicialObject C) [HasColimit X]
    [HasCoequalizer (X.δ (n := 0) 1) (X.δ 0)] :
    colimit.ι X (op ⦋0⦌) ≫ (colimitIsoCoequalizer X).hom =
      coequalizer.π (X.δ (n := 0) 1) (X.δ 0) := by
  simpa [colimitIsoCoequalizer, coconeOfCofork, SimplexCategory.const_eq_id] using
    (colimit.isColimit X).comp_coconePointUniqueUpToIso_hom
      (isColimitCoconeOfCofork X (coequalizerIsCoequalizer (X.δ (n := 0) 1) (X.δ 0))) (op ⦋0⦌)

/-- The coequalizer projection followed by `(colimitIsoCoequalizer X).inv` is the `0`-simplex
colimit leg `colimit.ι X (op ⦋0⦌)`. -/
@[reassoc (attr := simp)]
theorem π_colimitIsoCoequalizer_inv (X : SimplicialObject C) [HasColimit X]
    [HasCoequalizer (X.δ (n := 0) 1) (X.δ 0)] :
    coequalizer.π (X.δ (n := 0) 1) (X.δ 0) ≫ (colimitIsoCoequalizer X).inv =
      colimit.ι X (op ⦋0⦌) := by
  rw [Iso.comp_inv_eq, ι_zero_colimitIsoCoequalizer_hom]

end ColimitReduction

section PiZero

variable (C : Type u) [Category.{v} C] [HasReflexiveCoequalizers C]

/-- The categorical connected-components functor `SimplicialObject C ⥤ C`, sending `X` to the
reflexive coequalizer of `X.δ 1, X.δ 0 : X _⦋1⦌ ⟶ X _⦋0⦌`. -/
noncomputable def piZero : SimplicialObject C ⥤ C where
  obj X := coequalizer (X.δ (n := 0) 1) (X.δ 0)
  map {X Y} f :=
    coequalizer.desc (f.app (op ⦋0⦌) ≫ coequalizer.π (Y.δ (n := 0) 1) (Y.δ 0)) <| by
      rw [← Category.assoc, SimplicialObject.δ_naturality, Category.assoc, coequalizer.condition,
        ← Category.assoc, ← SimplicialObject.δ_naturality, Category.assoc]
  map_id X := by
    apply coequalizer.hom_ext
    simp
  map_comp f g := by
    apply coequalizer.hom_ext
    simp

variable {C}

/-- The canonical epimorphism `X _⦋0⦌ ⟶ (piZero C).obj X` onto the connected-components object. -/
noncomputable def toPiZero (X : SimplicialObject C) : X _⦋0⦌ ⟶ (piZero C).obj X :=
  coequalizer.π (X.δ (n := 0) 1) (X.δ 0)

/-- Unfolded definition of `X.toPiZero` as `coequalizer.π (X.δ 1) (X.δ 0)`. -/
theorem toPiZero_def (X : SimplicialObject C) :
    X.toPiZero = coequalizer.π (X.δ (n := 0) 1) (X.δ 0) := rfl

/-- The canonical projection `X.toPiZero` coequalizes `X.δ 1` and `X.δ 0`. -/
@[reassoc]
theorem δ_comp_toPiZero (X : SimplicialObject C) :
    X.δ 1 ≫ X.toPiZero = X.δ 0 ≫ X.toPiZero :=
  coequalizer.condition (X.δ (n := 0) 1) (X.δ 0)

/-- The canonical projection `X.toPiZero` is an epimorphism. -/
instance instEpiToPiZero (X : SimplicialObject C) : Epi X.toPiZero :=
  ⟨fun _ _ h ↦ coequalizer.hom_ext h⟩

/-- Naturality of `toPiZero` with respect to morphisms of simplicial objects. -/
@[reassoc (attr := simp)]
theorem toPiZero_naturality {X Y : SimplicialObject C} (f : X ⟶ Y) :
    f.app (op ⦋0⦌) ≫ Y.toPiZero = X.toPiZero ≫ (piZero C).map f :=
  (coequalizer.π_desc _ _).symm

/-- Two morphisms out of `(piZero C).obj X` agree whenever they agree after precomposition with
`X.toPiZero`. -/
@[ext]
theorem piZero_hom_ext {X : SimplicialObject C} {B : C} {g₁ g₂ : (piZero C).obj X ⟶ B}
    (h : X.toPiZero ≫ g₁ = X.toPiZero ≫ g₂) : g₁ = g₂ :=
  coequalizer.hom_ext h

/-- Universal descent of a morphism `f : X _⦋0⦌ ⟶ B` satisfying `X.δ 1 ≫ f = X.δ 0 ≫ f` through
`(piZero C).obj X`. -/
noncomputable def piZeroDesc (X : SimplicialObject C) {B : C} (f : X _⦋0⦌ ⟶ B)
    (hf : X.δ 1 ≫ f = X.δ 0 ≫ f) : (piZero C).obj X ⟶ B :=
  coequalizer.desc f hf

/-- Precomposing `X.piZeroDesc f hf` with `X.toPiZero` recovers `f`. -/
@[reassoc (attr := simp)]
theorem toPiZero_piZeroDesc (X : SimplicialObject C) {B : C} (f : X _⦋0⦌ ⟶ B)
    (hf : X.δ 1 ≫ f = X.δ 0 ≫ f) :
    X.toPiZero ≫ X.piZeroDesc f hf = f :=
  coequalizer.π_desc f hf

variable (C) in
/-- The canonical quotient natural transformation `evZero C ⟶ piZero C`. -/
noncomputable def toPiZeroNatTrans : evZero C ⟶ piZero C where
  app X := X.toPiZero
  naturality _ _ f := toPiZero_naturality f

/-- The component of `toPiZeroNatTrans C` at `X` is `X.toPiZero`. -/
@[simp] theorem toPiZeroNatTrans_app (X : SimplicialObject C) :
    (toPiZeroNatTrans C).app X = X.toPiZero := rfl

variable (C) in
/-- The quotient natural transformation `toPiZeroNatTrans C : evZero C ⟶ piZero C` is an
epimorphism in `SimplicialObject C ⥤ C`. -/
instance instEpiToPiZeroNatTrans : Epi (toPiZeroNatTrans C) :=
  have : ∀ X, Epi ((toPiZeroNatTrans C).app X) := instEpiToPiZero
  NatTrans.epi_of_epi_app _

/-- Morphisms `(piZero C).obj X ⟶ B` correspond bijectively to morphisms `X ⟶ (const C).obj B`. -/
noncomputable def piZeroHomEquiv (X : SimplicialObject C) (B : C) :
    ((piZero C).obj X ⟶ B) ≃ (X ⟶ (const C).obj B) where
  toFun g := (homConstEquiv X B).symm ⟨X.toPiZero ≫ g, X.δ_comp_toPiZero_assoc g⟩
  invFun η := X.piZeroDesc (η.app (op ⦋0⦌)) (homConstEquiv X B η).2
  left_inv g := by
    ext
    simp
  right_inv η := by
    apply (homConstEquiv X B).injective
    ext
    simp only [Equiv.apply_symm_apply, homConstEquiv_apply_coe]
    exact X.toPiZero_piZeroDesc _ _

/-- Component at `m` of the forward map of `piZeroHomEquiv X B`. -/
@[simp]
theorem piZeroHomEquiv_apply_app (X : SimplicialObject C) (B : C) (g : (piZero C).obj X ⟶ B)
    (m : SimplexCategoryᵒᵖ) :
    (piZeroHomEquiv X B g).app m =
      X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op ≫ X.toPiZero ≫ g := rfl

/-- Precomposing `(piZeroHomEquiv X B).symm η` with `X.toPiZero` recovers `η.app (op ⦋0⦌)`. -/
@[simp]
theorem toPiZero_piZeroHomEquiv_symm (X : SimplicialObject C) (B : C)
    (η : X ⟶ (const C).obj B) :
    X.toPiZero ≫ (piZeroHomEquiv X B).symm η = η.app (op ⦋0⦌) :=
  toPiZero_piZeroDesc X _ _

variable (C)

/-- The connected-components functor `piZero C` is left adjoint to `const C`. -/
noncomputable def piZeroConstAdj : piZero C ⊣ const C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := piZeroHomEquiv
      homEquiv_naturality_left_symm f η := by
        ext
        simp [← toPiZero_naturality_assoc]
      homEquiv_naturality_right g h := by
        ext m
        simp }

/-- The Hom-set equivalence of `piZeroConstAdj C` is `piZeroHomEquiv`. -/
@[simp] theorem piZeroConstAdj_homEquiv (X : SimplicialObject C) (B : C) :
    (piZeroConstAdj C).homEquiv X B = piZeroHomEquiv X B := by simp [piZeroConstAdj]

/-- In degree `0`, the unit of `piZeroConstAdj C` at `X` is `X.toPiZero`. -/
@[simp] theorem piZeroConstAdj_unit_app_app_zero (X : SimplicialObject C) :
    ((piZeroConstAdj C).unit.app X).app (op ⦋0⦌) = X.toPiZero := by
  change (piZeroHomEquiv X ((piZero C).obj X) (𝟙 _)).app (op ⦋0⦌) = _
  simp [SimplexCategory.const_eq_id]

/-- Precomposing the counit of `piZeroConstAdj C` at `B` with `toPiZero ((const C).obj B)` gives
`𝟙 B`. -/
@[reassoc (attr := simp)] theorem toPiZero_piZeroConstAdj_counit_app (B : C) :
    toPiZero ((const C).obj B) ≫ (piZeroConstAdj C).counit.app B = 𝟙 B :=
  toPiZero_piZeroHomEquiv_symm ((const C).obj B) B (𝟙 _)

/-- Connected components of a constant simplicial object recover the underlying object up to
canonical natural isomorphism. -/
noncomputable def constCompPiZeroIso : const C ⋙ piZero C ≅ 𝟭 C where
  hom := (piZeroConstAdj C).counit
  inv :=
    { app B := toPiZero ((const C).obj B)
      naturality _ _ f := toPiZero_naturality ((const C).map f) }
  hom_inv_id := by
    ext B
    apply piZero_hom_ext
    simp
  inv_hom_id := by
    ext B
    exact toPiZero_piZeroConstAdj_counit_app C B

/-- The inverse component of `constCompPiZeroIso C` at `B` is `toPiZero ((const C).obj B)`. -/
@[simp] theorem constCompPiZeroIso_inv_app (B : C) :
    (constCompPiZeroIso C).inv.app B = toPiZero ((const C).obj B) := rfl

/-- Precomposing the forward component of `constCompPiZeroIso C` at `B` with
`toPiZero ((const C).obj B)` yields `𝟙 B`. -/
@[reassoc (attr := simp)] theorem toPiZero_constCompPiZeroIso_hom_app (B : C) :
    toPiZero ((const C).obj B) ≫ (constCompPiZeroIso C).hom.app B = 𝟙 B :=
  toPiZero_piZeroConstAdj_counit_app C B

variable {C} in
/-- For any object `B : C`, the canonical projection `toPiZero ((const C).obj B)` on the constant
simplicial object is an isomorphism. -/
instance isIso_toPiZero_const (B : C) : IsIso (toPiZero ((const C).obj B)) := by
  rw [← constCompPiZeroIso_inv_app (C := C) B]
  infer_instance

/-- Reversing orientation of simplices via `_root_.SimplicialObject.opFunctor` swaps `δ 1` and
`δ 0` and therefore preserves `piZero C` up to canonical natural isomorphism. -/
noncomputable def opFunctorCompPiZeroIso :
    _root_.SimplicialObject.opFunctor ⋙ piZero C ≅ piZero C :=
  NatIso.ofComponents
    (fun X ↦
      { hom := piZeroDesc (_root_.SimplicialObject.opFunctor.obj X)
          (_root_.SimplicialObject.opObjIso.hom ≫ X.toPiZero) (by
            rw [_root_.SimplicialObject.opFunctor_obj_δ, _root_.SimplicialObject.opFunctor_obj_δ]
            have h1 : (1 : Fin 2).rev = 0 := rfl
            have h0 : (0 : Fin 2).rev = 1 := rfl
            rw [h1, h0]
            simp [X.δ_comp_toPiZero])
        inv := X.piZeroDesc
          (_root_.SimplicialObject.opObjIso.inv ≫
            toPiZero (_root_.SimplicialObject.opFunctor.obj X)) (by
            have h := δ_comp_toPiZero (_root_.SimplicialObject.opFunctor.obj X)
            rw [_root_.SimplicialObject.opFunctor_obj_δ,
              _root_.SimplicialObject.opFunctor_obj_δ] at h
            have h1 : (1 : Fin 2).rev = 0 := rfl
            have h0 : (0 : Fin 2).rev = 1 := rfl
            rw [h1, h0] at h
            have h' := _root_.SimplicialObject.opObjIso.inv ≫= h
            simpa using h'.symm)
        hom_inv_id := by
          apply piZero_hom_ext
          simp
        inv_hom_id := by
          apply piZero_hom_ext
          simp })
    (fun {X Y} f ↦ by
      dsimp
      apply piZero_hom_ext
      simp [← toPiZero_naturality_assoc])

/-- Compatibility of the forward map of `opFunctorCompPiZeroIso C` with `toPiZero`. -/
@[reassoc (attr := simp)]
theorem toPiZero_opFunctorCompPiZeroIso_hom_app (X : SimplicialObject C) :
    toPiZero (_root_.SimplicialObject.opFunctor.obj X) ≫
        (opFunctorCompPiZeroIso C).hom.app X =
      _root_.SimplicialObject.opObjIso.hom ≫ X.toPiZero :=
  toPiZero_piZeroDesc _ _ _

/-- Compatibility of the inverse map of `opFunctorCompPiZeroIso C` with `toPiZero`. -/
@[reassoc (attr := simp)]
theorem toPiZero_opFunctorCompPiZeroIso_inv_app (X : SimplicialObject C) :
    X.toPiZero ≫ (opFunctorCompPiZeroIso C).inv.app X =
      _root_.SimplicialObject.opObjIso.inv ≫
        toPiZero (_root_.SimplicialObject.opFunctor.obj X) :=
  toPiZero_piZeroDesc _ _ _

end PiZero

end CategoryTheory.SimplicialObject

namespace SSet

open CategoryTheory.SimplicialObject

/-- For any simplicial set `X`, the set of connected components `SSet.π₀ X` is canonically
isomorphic to the colimit of `X` in `Type u`. -/
noncomputable def π₀IsoColimit (X : SSet.{u}) : SSet.π₀ X ≅ colimit X :=
  IsColimit.coconePointUniqueUpToIso
    (isColimitCoconeOfCofork X X.isColimitCoforkπ₀) (colimit.isColimit X)

/-- On a `0`-simplex class `SSet.π₀.mk x`, `(π₀IsoColimit X).hom` evaluates to
`colimit.ι X (op ⦋0⦌) x`. -/
@[simp]
theorem mk_π₀IsoColimit_hom (X : SSet.{u}) (x : X _⦋0⦌) :
    (π₀IsoColimit X).hom (SSet.π₀.mk x) = colimit.ι X (op ⦋0⦌) x := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitCoconeOfCofork X X.isColimitCoforkπ₀) (colimit.isColimit X) (op ⦋0⦌)
  simpa [π₀IsoColimit, coconeOfCofork, SimplexCategory.const_eq_id] using congr($h x)

/-- On the `0`-simplex colimit image `colimit.ι X (op ⦋0⦌) x`, `(π₀IsoColimit X).inv` returns
`SSet.π₀.mk x`. -/
@[simp]
theorem ι_zero_π₀IsoColimit_inv_apply (X : SSet.{u}) (x : X _⦋0⦌) :
    (π₀IsoColimit X).inv (colimit.ι X (op ⦋0⦌) x) = SSet.π₀.mk x := by
  rw [← mk_π₀IsoColimit_hom]
  exact congr($((π₀IsoColimit X).hom_inv_id) (SSet.π₀.mk x))

/-- For any simplicial set `X`, `SSet.π₀ X` is canonically isomorphic to `(piZero (Type u)).obj X`.
-/
noncomputable def π₀IsoPiZeroObj (X : SSet.{u}) :
    SSet.π₀ X ≅ (CategoryTheory.SimplicialObject.piZero (Type u)).obj X :=
  IsColimit.coconePointUniqueUpToIso X.isColimitCoforkπ₀
    (colimit.isColimit (parallelPair (X.δ (n := 0) 1) (X.δ 0)))

/-- On `SSet.π₀.mk x`, `(π₀IsoPiZeroObj X).hom` evaluates to `X.toPiZero x`. -/
@[simp]
theorem π₀IsoPiZeroObj_hom_mk (X : SSet.{u}) (x : X _⦋0⦌) :
    (π₀IsoPiZeroObj X).hom (SSet.π₀.mk x) = X.toPiZero x := by
  have h := X.isColimitCoforkπ₀.comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit (parallelPair (X.δ (n := 0) 1) (X.δ 0))) WalkingParallelPair.one
  exact congr($h x)

/-- On `X.toPiZero x`, `(π₀IsoPiZeroObj X).inv` returns `SSet.π₀.mk x`. -/
@[simp]
theorem π₀IsoPiZeroObj_inv_toPiZero (X : SSet.{u}) (x : X _⦋0⦌) :
    (π₀IsoPiZeroObj X).inv (X.toPiZero x) = SSet.π₀.mk x := by
  rw [← π₀IsoPiZeroObj_hom_mk]
  exact congr($((π₀IsoPiZeroObj X).hom_inv_id) (SSet.π₀.mk x))

/-- Mathlib's simplicial-set connected-components functor `SSet.π₀Functor` is naturally isomorphic
to the general categorical reflexive-coequalizer functor `SimplicialObject.piZero (Type u)`. -/
noncomputable def π₀FunctorIsoPiZero :
    SSet.π₀Functor.{u} ≅ CategoryTheory.SimplicialObject.piZero (Type u) :=
  NatIso.ofComponents π₀IsoPiZeroObj fun {X Y} f ↦ by
    ext x
    induction x using SSet.π₀.rec with | mk x₀ => ?_
    change (π₀IsoPiZeroObj Y).hom (SSet.π₀.mk (f.app (op ⦋0⦌) x₀)) =
      ((piZero (Type u)).map f) ((π₀IsoPiZeroObj X).hom (SSet.π₀.mk x₀))
    rw [π₀IsoPiZeroObj_hom_mk, π₀IsoPiZeroObj_hom_mk]
    exact congr($(toPiZero_naturality f) x₀)

/-- On `SSet.π₀.mk x`, the forward component of `π₀FunctorIsoPiZero` at `X` gives `X.toPiZero x`.
-/
@[simp]
theorem π₀FunctorIsoPiZero_hom_app_mk (X : SSet.{u}) (x : X _⦋0⦌) :
    (π₀FunctorIsoPiZero.hom.app X) (SSet.π₀.mk x) = X.toPiZero x :=
  π₀IsoPiZeroObj_hom_mk X x

/-- On `X.toPiZero x`, the inverse component of `π₀FunctorIsoPiZero` at `X` gives `SSet.π₀.mk x`.
-/
@[simp]
theorem π₀FunctorIsoPiZero_inv_app_toPiZero (X : SSet.{u}) (x : X _⦋0⦌) :
    (π₀FunctorIsoPiZero.inv.app X) (X.toPiZero x) = SSet.π₀.mk x := by
  rw [← π₀FunctorIsoPiZero_hom_app_mk]
  exact congr($((π₀FunctorIsoPiZero.app X).hom_inv_id) (SSet.π₀.mk x))

/-- Non-tautology witness on a nontrivial `0`-simplex carrier: on the standard `1`-simplex `Δ[1]`,
`toPiZero` identifies the two distinct vertices `0` and `1` along the nondegenerate edge and is
therefore **not** an isomorphism. -/
theorem not_isIso_toPiZero_stdSimplex_one :
    ¬ IsIso (toPiZero (Δ[1] : SSet.{0})) := by
  intro hIso
  let v₀ : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let e : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.edge 1 0 1 (Fin.zero_le _)
  have hv₀ : (Δ[1] : SSet.{0}).δ 1 e = v₀ := by
    ext i
    fin_cases i
    rfl
  have hv₁ : (Δ[1] : SSet.{0}).δ 0 e = v₁ := by
    ext i
    fin_cases i
    rfl
  have heq : toPiZero (Δ[1] : SSet.{0}) v₀ = toPiZero (Δ[1] : SSet.{0}) v₁ := by
    have hδ := congr($(δ_comp_toPiZero (Δ[1] : SSet.{0})) e)
    simpa [hv₀, hv₁] using hδ
  have hinj : Function.Injective (toPiZero (Δ[1] : SSet.{0})) :=
    (mono_iff_injective (toPiZero (Δ[1] : SSet.{0}))).mp inferInstance
  exact Fin.zero_ne_one (stdSimplex.obj₀Equiv.symm.injective (hinj heq))

/-- Positive non-vacuity witness on the nontrivial carrier `Bool`: for the constant simplicial set
on `Bool`, `toPiZero` **is** an isomorphism. -/
theorem isIso_toPiZero_const_bool :
    IsIso (toPiZero ((CategoryTheory.SimplicialObject.const (Type 0)).obj Bool)) :=
  inferInstance

end SSet

namespace CategoryTheory.CosimplicialObject

section EvZeroAndConst

variable (C : Type u) [Category.{v} C]

/-- Evaluation of a cosimplicial object in `C` at the `0`-simplex `⦋0⦌`. -/
def evZero : CosimplicialObject C ⥤ C := (evaluation SimplexCategory C).obj ⦋0⦌

/-- Unfolded definition of `CosimplicialObject.evZero` as evaluation at `⦋0⦌`. -/
theorem evZero_def : evZero C = (evaluation SimplexCategory C).obj ⦋0⦌ := rfl

variable {C}

/-- Object action of `evZero C` sends a cosimplicial object `Y` to `Y ^⦋0⦌`. -/
@[simp, grind =] theorem evZero_obj (Y : CosimplicialObject C) : (evZero C).obj Y = Y ^⦋0⦌ := rfl

/-- Morphism action of `evZero C` evaluates `f` at `⦋0⦌`. -/
@[simp, grind =] theorem evZero_map {Y₁ Y₂ : CosimplicialObject C} (f : Y₁ ⟶ Y₂) :
    (evZero C).map f = f.app ⦋0⦌ := rfl

/-- Morphisms from a cosimplicial object `Y` into `(const C).obj B` correspond bijectively to
morphisms `Y ^⦋0⦌ ⟶ B` via evaluation at `⦋0⦌`. -/
def homConstEquiv (Y : CosimplicialObject C) (B : C) :
    (Y ⟶ (const C).obj B) ≃ (Y ^⦋0⦌ ⟶ B) where
  toFun η := η.app ⦋0⦌
  invFun g :=
    { app m := Y.map (SimplexCategory.const m ⦋0⦌ 0) ≫ g
      naturality m₁ m₂ φ := by
        dsimp
        rw [Category.comp_id, ← Category.assoc, ← Y.map_comp,
          SimplexCategory.eq_const_to_zero (φ ≫ SimplexCategory.const m₂ ⦋0⦌ 0)] }
  left_inv η := by
    ext m
    have h := η.naturality (SimplexCategory.const m ⦋0⦌ 0)
    dsimp at h ⊢
    rwa [Category.comp_id] at h
  right_inv g := by
    dsimp
    rw [SimplexCategory.const_eq_id, Y.map_id, Category.id_comp]

/-- Definitional expansion of `CosimplicialObject.homConstEquiv Y B`. -/
theorem homConstEquiv_def (Y : CosimplicialObject C) (B : C) :
    homConstEquiv Y B =
      { toFun := fun η ↦ η.app ⦋0⦌
        invFun := (homConstEquiv Y B).invFun
        left_inv := (homConstEquiv Y B).left_inv
        right_inv := (homConstEquiv Y B).right_inv } := rfl

/-- The forward map of `CosimplicialObject.homConstEquiv Y B` evaluates a morphism at `⦋0⦌`. -/
@[simp, grind =]
theorem homConstEquiv_apply (Y : CosimplicialObject C) (B : C) (η : Y ⟶ (const C).obj B) :
    homConstEquiv Y B η = η.app ⦋0⦌ := rfl

/-- Component at `m` of the inverse map of `CosimplicialObject.homConstEquiv Y B`. -/
@[simp, grind =]
theorem homConstEquiv_symm_apply_app (Y : CosimplicialObject C) (B : C) (g : Y ^⦋0⦌ ⟶ B)
    (m : SimplexCategory) :
    ((homConstEquiv Y B).symm g).app m = Y.map (SimplexCategory.const m ⦋0⦌ 0) ≫ g := rfl

variable (C)

/-- Evaluation at `⦋0⦌` is left adjoint to the constant cosimplicial object functor. -/
def evZeroConstAdj : evZero C ⊣ const C :=
  Adjunction.mkOfHomEquiv
    { homEquiv Y B := (homConstEquiv Y B).symm
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := by
        ext m
        exact (Category.assoc _ _ _).symm }

/-- The Hom-set equivalence of `evZeroConstAdj C` is `(homConstEquiv Y B).symm`. -/
@[simp] theorem evZeroConstAdj_homEquiv (Y : CosimplicialObject C) (B : C) :
    (evZeroConstAdj C).homEquiv Y B = (homConstEquiv Y B).symm := by simp [evZeroConstAdj]

/-- The counit of `evZeroConstAdj C` at `B` is `𝟙 B`. -/
@[simp] theorem evZeroConstAdj_counit_app (B : C) : (evZeroConstAdj C).counit.app B = 𝟙 B := rfl

/-- Composing the constant cosimplicial functor with zero-cosimplex evaluation is canonically
isomorphic to the identity functor on `C`. -/
def constCompEvZeroIso : const C ⋙ evZero C ≅ 𝟭 C := Iso.refl _

/-- The forward component of `CosimplicialObject.constCompEvZeroIso C` at `B` is `𝟙 B`. -/
@[simp] theorem constCompEvZeroIso_hom_app (B : C) : (constCompEvZeroIso C).hom.app B = 𝟙 B := rfl

/-- The inverse component of `CosimplicialObject.constCompEvZeroIso C` at `B` is `𝟙 B`. -/
@[simp] theorem constCompEvZeroIso_inv_app (B : C) : (constCompEvZeroIso C).inv.app B = 𝟙 B := rfl

/-- The constant cosimplicial object functor `const C : C ⥤ CosimplicialObject C` is fully
faithful. -/
def constFullyFaithful : (const C).FullyFaithful where
  preimage f := f.app ⦋0⦌
  map_preimage f := by
    ext m
    have h := f.naturality (SimplexCategory.const m ⦋0⦌ 0)
    dsimp at h ⊢
    rw [Category.id_comp, Category.comp_id] at h
    exact h
  preimage_map _ := rfl

/-- The constant cosimplicial object functor is full. -/
instance instFullConst : (const C).Full := (constFullyFaithful C).full

/-- The constant cosimplicial object functor is faithful. -/
instance instFaithfulConst : (const C).Faithful := (constFullyFaithful C).faithful

end EvZeroAndConst

section LimitReduction

variable {C : Type u} [Category.{v} C]

/-- The coface maps `Y.δ 0, Y.δ 1 : Y ^⦋0⦌ ⟶ Y ^⦋1⦌` form a coreflexive pair with common
retraction `Y.σ 0`. -/
instance isCoreflexivePair_δ (Y : CosimplicialObject C) :
    IsCoreflexivePair (Y.δ (n := 0) 0) (Y.δ 1) :=
  IsCoreflexivePair.mk' (Y.σ 0) (Y.δ_comp_σ_self (i := 0)) (Y.δ_comp_σ_succ (i := 0))

private lemma map_comp_const_eq_of_le (Y : CosimplicialObject C) {A : C} (g : A ⟶ Y ^⦋0⦌)
    (hg : g ≫ Y.δ 0 = g ≫ Y.δ 1) {n : ℕ} {f₁ f₂ : ⦋0⦌ ⟶ ⦋n⦌}
    (hle : f₁.toOrderHom 0 ≤ f₂.toOrderHom 0) :
    g ≫ Y.map f₁ = g ≫ Y.map f₂ := by
  let e : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe (f₁.toOrderHom 0) (f₂.toOrderHom 0) hle
  have he₁ : SimplexCategory.δ 1 ≫ e = f₁ :=
    SimplexCategory.Hom.ext_zero_left _ _ rfl
  have he₂ : SimplexCategory.δ 0 ≫ e = f₂ :=
    SimplexCategory.Hom.ext_zero_left _ _ rfl
  calc
    g ≫ Y.map f₁ = (g ≫ Y.δ 1) ≫ Y.map e := by
      rw [← he₁, Y.map_comp, ← Category.assoc]; rfl
    _ = (g ≫ Y.δ 0) ≫ Y.map e := by rw [hg]
    _ = g ≫ Y.map f₂ := by
      rw [← he₂, Y.map_comp, ← Category.assoc]; rfl

/-- Any morphism `g : A ⟶ Y ^⦋0⦌` equalizing `Y.δ 0` and `Y.δ 1` equalizes all vertex maps
`f₁ f₂ : ⦋0⦌ ⟶ m` in `SimplexCategory`. -/
theorem map_comp_const_eq_of_comp_δ_eq (Y : CosimplicialObject C) {A : C} (g : A ⟶ Y ^⦋0⦌)
    (hg : g ≫ Y.δ 0 = g ≫ Y.δ 1) (m : SimplexCategory) (f₁ f₂ : ⦋0⦌ ⟶ m) :
    g ≫ Y.map f₁ = g ≫ Y.map f₂ := by
  rcases m with ⟨n⟩
  rcases le_total (f₁.toOrderHom 0) (f₂.toOrderHom 0) with hle | hge
  · exact map_comp_const_eq_of_le Y g hg hle
  · exact (map_comp_const_eq_of_le Y g hg hge).symm

/-- Morphisms from `(const C).obj A` into a cosimplicial object `Y` correspond bijectively to
morphisms `g : A ⟶ Y ^⦋0⦌` satisfying `g ≫ Y.δ 0 = g ≫ Y.δ 1`. -/
def constToCosimplicialEquiv (A : C) (Y : CosimplicialObject C) :
    ((const C).obj A ⟶ Y) ≃ { g : A ⟶ Y ^⦋0⦌ // g ≫ Y.δ 0 = g ≫ Y.δ 1 } where
  toFun η :=
    ⟨η.app ⦋0⦌, by
      have h₀ := η.naturality (SimplexCategory.δ (n := 0) 0)
      have h₁ := η.naturality (SimplexCategory.δ (n := 0) 1)
      dsimp [CosimplicialObject.δ] at h₀ h₁ ⊢
      rw [Category.id_comp] at h₀ h₁
      exact h₀.symm.trans h₁⟩
  invFun g := (Y.augment A g.1 (map_comp_const_eq_of_comp_δ_eq Y g.1 g.2)).hom
  left_inv η := by
    ext m
    have h := η.naturality (SimplexCategory.const ⦋0⦌ m 0)
    dsimp at h ⊢
    rw [Category.id_comp] at h
    exact h.symm
  right_inv g := Subtype.ext (Y.augment_hom_zero A g.1 (map_comp_const_eq_of_comp_δ_eq Y g.1 g.2))

/-- The underlying morphism of `constToCosimplicialEquiv A Y η` is `η.app ⦋0⦌`. -/
@[simp, grind =] theorem constToCosimplicialEquiv_apply_coe (A : C) (Y : CosimplicialObject C)
    (η : (const C).obj A ⟶ Y) : (constToCosimplicialEquiv A Y η : A ⟶ Y ^⦋0⦌) = η.app ⦋0⦌ := rfl

/-- Component at `m` of the inverse map of `constToCosimplicialEquiv A Y`. -/
@[simp, grind =] theorem constToCosimplicialEquiv_symm_apply_app (A : C) (Y : CosimplicialObject C)
    (g : { g : A ⟶ Y ^⦋0⦌ // g ≫ Y.δ 0 = g ≫ Y.δ 1 }) (m : SimplexCategory) :
    ((constToCosimplicialEquiv A Y).symm g).app m =
      g.1 ≫ Y.map (SimplexCategory.const ⦋0⦌ m 0) := rfl

/-- Extend a fork on `(Y.δ 0, Y.δ 1)` to a cone over the entire cosimplicial object `Y`. -/
def coneOfFork (Y : CosimplicialObject C)
    (c : Fork (Y.δ (n := 0) 0) (Y.δ 1)) : Cone Y where
  pt := c.pt
  π := (constToCosimplicialEquiv c.pt Y).symm ⟨c.ι, c.condition⟩

/-- The apex of `coneOfFork Y c` is `c.pt`. -/
@[simp] theorem coneOfFork_pt (Y : CosimplicialObject C)
    (c : Fork (Y.δ (n := 0) 0) (Y.δ 1)) : (coneOfFork Y c).pt = c.pt := rfl

/-- The leg of `coneOfFork Y c` at `m` is `c.ι ≫ Y.map (const ⦋0⦌ m 0)`. -/
@[simp] theorem coneOfFork_π_app (Y : CosimplicialObject C)
    (c : Fork (Y.δ (n := 0) 0) (Y.δ 1)) (m : SimplexCategory) :
    (coneOfFork Y c).π.app m = c.ι ≫ Y.map (SimplexCategory.const ⦋0⦌ m 0) := rfl

/-- Restrict a cone over a cosimplicial object `Y` to a fork on `(Y.δ 0, Y.δ 1)`. -/
def forkOfCone (Y : CosimplicialObject C) (c : Cone Y) :
    Fork (Y.δ (n := 0) 0) (Y.δ 1) :=
  Fork.ofι (c.π.app ⦋0⦌) (constToCosimplicialEquiv c.pt Y c.π).2

/-- The apex of `forkOfCone Y c` is `c.pt`. -/
@[simp] theorem forkOfCone_pt (Y : CosimplicialObject C) (c : Cone Y) :
    (forkOfCone Y c).pt = c.pt := rfl

/-- The fork morphism of `forkOfCone Y c` is `c.π.app ⦋0⦌`. -/
@[simp] theorem forkOfCone_ι (Y : CosimplicialObject C) (c : Cone Y) :
    (forkOfCone Y c).ι = c.π.app ⦋0⦌ := rfl

/-- A limit fork on `(Y.δ 0, Y.δ 1)` induces a limit cone over `Y`. -/
def isLimitConeOfFork (Y : CosimplicialObject C)
    {c : Fork (Y.δ (n := 0) 0) (Y.δ 1)} (hc : IsLimit c) :
    IsLimit (coneOfFork Y c) where
  lift s := hc.lift (forkOfCone Y s)
  fac s m := by
    let d : s.pt ⟶ c.pt := hc.lift (forkOfCone Y s)
    have hd : d ≫ c.ι = s.π.app ⦋0⦌ := hc.fac (forkOfCone Y s) WalkingParallelPair.zero
    change d ≫ (c.ι ≫ Y.map (SimplexCategory.const ⦋0⦌ m 0)) = s.π.app m
    rw [← Category.assoc, hd]
    exact s.w (SimplexCategory.const ⦋0⦌ m 0)
  uniq s g hg := by
    let g' : s.pt ⟶ c.pt := g
    let d : s.pt ⟶ c.pt := hc.lift (forkOfCone Y s)
    have hd : d ≫ c.ι = s.π.app ⦋0⦌ := hc.fac (forkOfCone Y s) WalkingParallelPair.zero
    have hg₀ : g' ≫ (c.ι ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)) = s.π.app ⦋0⦌ := hg ⦋0⦌
    rw [SimplexCategory.const_eq_id, Y.map_id, Category.comp_id] at hg₀
    change g' = d
    exact Fork.IsLimit.hom_ext hc (hg₀.trans hd.symm)

/-- A limit cone over `Y` restricts to a limit fork on `(Y.δ 0, Y.δ 1)`. -/
def isLimitForkOfCone (Y : CosimplicialObject C)
    {c : Cone Y} (hc : IsLimit c) :
    IsLimit (forkOfCone Y c) :=
  Fork.IsLimit.mk _
    (fun s ↦ hc.lift (coneOfFork Y s))
    (fun _ ↦ by simp [coneOfFork, SimplexCategory.const_eq_id])
    (fun s g hg ↦ by
      let g' : s.pt ⟶ c.pt := g
      let d : s.pt ⟶ c.pt := hc.lift (coneOfFork Y s)
      have hg' : g' ≫ c.π.app ⦋0⦌ = s.ι := hg
      change g' = d
      refine hc.hom_ext fun m ↦ ?_
      have hd : d ≫ c.π.app m = s.ι ≫ Y.map (SimplexCategory.const ⦋0⦌ m 0) :=
        hc.fac (coneOfFork Y s) m
      rw [hd, ← c.w (SimplexCategory.const ⦋0⦌ m 0), ← Category.assoc, hg'])

/-- A cosimplicial object `Y` has a limit in `C` if and only if `(Y.δ 0, Y.δ 1)` has an equalizer
in `C`. -/
theorem hasLimit_iff_hasEqualizer (Y : CosimplicialObject C) :
    HasLimit Y ↔ HasEqualizer (Y.δ (n := 0) 0) (Y.δ 1) :=
  ⟨fun _ ↦ ⟨⟨_, isLimitForkOfCone Y (limit.isLimit Y)⟩⟩,
    fun _ ↦ ⟨⟨_, isLimitConeOfFork Y (limit.isLimit _)⟩⟩⟩

/-- The limit of a cosimplicial object `Y` is canonically isomorphic to the equalizer of its
coface maps `Y.δ 0` and `Y.δ 1`. -/
noncomputable def limitIsoEqualizer (Y : CosimplicialObject C) [HasLimit Y]
    [HasEqualizer (Y.δ (n := 0) 0) (Y.δ 1)] :
    limit Y ≅ equalizer (Y.δ (n := 0) 0) (Y.δ 1) :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit Y)
    (isLimitConeOfFork Y (equalizerIsEqualizer (Y.δ (n := 0) 0) (Y.δ 1)))

/-- Composing `(limitIsoEqualizer Y).hom` with the equalizer inclusion recovers the `0`-cosimplex
limit projection `limit.π Y ⦋0⦌`. -/
@[reassoc (attr := simp)]
theorem limitIsoEqualizer_hom_ι (Y : CosimplicialObject C) [HasLimit Y]
    [HasEqualizer (Y.δ (n := 0) 0) (Y.δ 1)] :
    (limitIsoEqualizer Y).hom ≫ equalizer.ι (Y.δ (n := 0) 0) (Y.δ 1) =
      limit.π Y ⦋0⦌ := by
  simpa [limitIsoEqualizer, coneOfFork, SimplexCategory.const_eq_id] using
    (limit.isLimit Y).conePointUniqueUpToIso_hom_comp
      (isLimitConeOfFork Y (equalizerIsEqualizer (Y.δ (n := 0) 0) (Y.δ 1))) ⦋0⦌

/-- Composing `(limitIsoEqualizer Y).inv` with the `0`-cosimplex limit projection recovers the
equalizer inclusion `equalizer.ι (Y.δ 0) (Y.δ 1)`. -/
@[reassoc (attr := simp)]
theorem limitIsoEqualizer_inv_π_zero (Y : CosimplicialObject C) [HasLimit Y]
    [HasEqualizer (Y.δ (n := 0) 0) (Y.δ 1)] :
    (limitIsoEqualizer Y).inv ≫ limit.π Y ⦋0⦌ =
      equalizer.ι (Y.δ (n := 0) 0) (Y.δ 1) := by
  rw [Iso.inv_comp_eq, limitIsoEqualizer_hom_ι]

end LimitReduction

end CategoryTheory.CosimplicialObject
