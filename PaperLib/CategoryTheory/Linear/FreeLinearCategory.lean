module

public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Free Linear Categories

For a semiring (or ring, or commutative ring) `k` and a category `C`, this module constructs the
free `k`-linear category `CategoryTheory.FreeLinear k C` (traditionally denoted $k[\mathcal{C}]$),
whose objects are wrapped objects of `C` and whose morphism spaces `(X ⟶ Y)` are finitely
supported formal `k`-linear combinations `(X.as ⟶ Y.as) →₀ k` of morphisms in `C`, composed by
bilinear extension of categorical composition in `C`.

1. **Objects, morphism spaces, and categorical composition (`Semiring k`)**:
   object wrapper `FreeLinear k C` with bijection `FreeLinear.objEquiv`, morphism wrapper
   `FreeLinear.Hom X Y` with `k`-module equivalences `Hom.coeffEquiv`, `Hom.coeffAddEquiv`, and
   `Hom.coeffLinearEquiv`, basis generators `FreeLinear.single`, bilinear composition, canonical
   `Module.Basis` `FreeLinear.homBasis` (with `Module.Free`, `Module.Finite`, and `Module.finrank`
   corollaries), and the canonical embedding functor `FreeLinear.embed : C ⥤ FreeLinear k C`
   (faithful whenever `k` is nontrivial).
2. **Preadditive and `k`-linear structures (`Ring k` and `CommRing k`)**:
   `Preadditive (FreeLinear k C)` over any ring `k` and `Linear k (FreeLinear k C)` over any
   commutative ring `k`.
3. **Concrete evaluation (`Discrete Bool`)**:
   rank evaluations on `FreeLinear k (Discrete Bool)` over any nontrivial commutative ring `k`.

## Main declarations

- `CategoryTheory.FreeLinear`, `CategoryTheory.FreeLinear.objEquiv`: objects of $k[\mathcal{C}]$
  and canonical bijection with `C`.
- `CategoryTheory.FreeLinear.Hom`, `CategoryTheory.FreeLinear.Hom.coeffEquiv`,
  `CategoryTheory.FreeLinear.Hom.coeffAddEquiv`,
  `CategoryTheory.FreeLinear.Hom.coeffLinearEquiv`: morphism spaces of $k[\mathcal{C}]$ and
  equivalences with `(X.as ⟶ Y.as) →₀ k`.
- `CategoryTheory.FreeLinear.single`, `CategoryTheory.FreeLinear.id`,
  `CategoryTheory.FreeLinear.comp`, `CategoryTheory.FreeLinear.instCategory`,
  `CategoryTheory.FreeLinear.single_comp_single`: generator morphisms, bilinear composition, and
  `Category` instance.
- `CategoryTheory.FreeLinear.homBasis`, `CategoryTheory.FreeLinear.instModuleFreeHom`,
  `CategoryTheory.FreeLinear.instModuleFiniteHom`, `CategoryTheory.FreeLinear.finrank_hom`:
  canonical `k`-basis of `(X ⟶ Y)` indexed by `X.as ⟶ Y.as` and module rank formulas.
- `CategoryTheory.FreeLinear.embed`, `CategoryTheory.FreeLinear.instFaithfulEmbed`: canonical
  embedding functor `C ⥤ FreeLinear k C` and its faithfulness over nontrivial semirings.
- `CategoryTheory.FreeLinear.instPreadditive`, `CategoryTheory.FreeLinear.instLinear`:
  `Preadditive` and `Linear k` structures on `FreeLinear k C`.
- `CategoryTheory.FreeLinear.finrank_hom_discrete_bool_self`,
  `CategoryTheory.FreeLinear.finrank_hom_discrete_bool_true_false`: concrete rank witnesses on
  `FreeLinear k (Discrete Bool)`.
-/

public noncomputable section

open Finsupp

namespace CategoryTheory

universe w v u

/-! ### Objects of the free linear category -/

/-- Objects of the free `k`-linear category `FreeLinear k C` built on a category `C`. -/
@[ext]
structure FreeLinear (k : Type w) (C : Type u) where
  /-- Wrap an object of `C` as an object of `FreeLinear k C`. -/
  of ::
  /-- Underlying object of `C`. -/
  as : C

namespace FreeLinear

/-- Wrapping the underlying object `X.as` recovers `X`. -/
@[simp, grind =]
theorem of_as {k : Type w} {C : Type u} (X : FreeLinear k C) : of X.as = X := by rfl

/-- Canonical bijection between objects of `C` and objects of `FreeLinear k C`. -/
def objEquiv (k : Type w) (C : Type u) : C ≃ FreeLinear k C where
  toFun := of
  invFun := as
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `FreeLinear.objEquiv`. -/
theorem objEquiv_def (k : Type w) (C : Type u) :
    objEquiv k C = ⟨of, as, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

/-- `FreeLinear.objEquiv` maps `X : C` to `FreeLinear.of X`. -/
@[simp, grind =]
theorem objEquiv_apply {k : Type w} {C : Type u} (X : C) : objEquiv k C X = of X := by rfl

/-- The inverse of `FreeLinear.objEquiv` extracts `X.as`. -/
@[simp, grind =]
theorem objEquiv_symm_apply {k : Type w} {C : Type u} (X : FreeLinear k C) :
    (objEquiv k C).symm X = X.as := by rfl

/-! ### Formal linear combinations of morphisms and category structure -/

section Semiring

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C]

/-- Morphisms in `FreeLinear k C` are finitely supported formal `k`-linear combinations of
morphisms in `C`. -/
@[ext]
structure Hom (X Y : FreeLinear k C) : Type (max v w) where
  /-- Construct a morphism in `FreeLinear k C` from its `Finsupp` of coefficients. -/
  ofCoeff ::
  /-- Underlying finitely supported coefficient function on `X.as ⟶ Y.as`. -/
  coeff : (X.as ⟶ Y.as) →₀ k

namespace Hom

/-- Wrapping `f.coeff` via `Hom.ofCoeff` recovers `f`. -/
@[simp, grind =]
theorem ofCoeff_coeff {X Y : FreeLinear k C} (f : Hom X Y) : ofCoeff f.coeff = f := by rfl

/-- Canonical equivalence between `FreeLinear.Hom X Y` and `(X.as ⟶ Y.as) →₀ k`. -/
def coeffEquiv (X Y : FreeLinear k C) : Hom X Y ≃ ((X.as ⟶ Y.as) →₀ k) where
  toFun := coeff
  invFun := ofCoeff
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `Hom.coeffEquiv`. -/
theorem coeffEquiv_def (X Y : FreeLinear k C) :
    coeffEquiv X Y = ⟨coeff, ofCoeff, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

/-- `Hom.coeffEquiv` extracts the coefficient function `f.coeff`. -/
@[simp, grind =]
theorem coeffEquiv_apply {X Y : FreeLinear k C} (f : Hom X Y) :
    coeffEquiv X Y f = f.coeff := by rfl

/-- The inverse of `Hom.coeffEquiv` wraps a finitely supported function via `Hom.ofCoeff`. -/
@[simp, grind =]
theorem coeffEquiv_symm_apply {X Y : FreeLinear k C} (c : (X.as ⟶ Y.as) →₀ k) :
    (coeffEquiv X Y).symm c = ofCoeff c := by rfl

/-- Additive commutative monoid structure on `FreeLinear.Hom X Y` transported from `Finsupp`. -/
instance instAddCommMonoid (X Y : FreeLinear k C) : AddCommMonoid (Hom X Y) :=
  fast_instance% (coeffEquiv X Y).addCommMonoid

/-- Additive equivalence `Hom X Y ≃+ ((X.as ⟶ Y.as) →₀ k)`. -/
def coeffAddEquiv (X Y : FreeLinear k C) : Hom X Y ≃+ ((X.as ⟶ Y.as) →₀ k) :=
  (coeffEquiv X Y).addEquiv

/-- Definitional unfolding of `Hom.coeffAddEquiv`. -/
theorem coeffAddEquiv_def (X Y : FreeLinear k C) :
    coeffAddEquiv X Y = (coeffEquiv X Y).addEquiv := by rfl

/-- `Hom.coeffAddEquiv` acts by `Hom.coeff`. -/
@[simp, grind =]
theorem coeffAddEquiv_apply {X Y : FreeLinear k C} (f : Hom X Y) :
    coeffAddEquiv X Y f = f.coeff := by rfl

/-- The inverse of `Hom.coeffAddEquiv` acts by `Hom.ofCoeff`. -/
@[simp, grind =]
theorem coeffAddEquiv_symm_apply {X Y : FreeLinear k C} (c : (X.as ⟶ Y.as) →₀ k) :
    (coeffAddEquiv X Y).symm c = ofCoeff c := by rfl

/-- Left `k`-module structure on `FreeLinear.Hom X Y` transported from `Finsupp`. -/
instance instModule (X Y : FreeLinear k C) : Module k (Hom X Y) :=
  fast_instance% (coeffAddEquiv X Y).module k

/-- `k`-linear equivalence `Hom X Y ≃ₗ[k] ((X.as ⟶ Y.as) →₀ k)`. -/
def coeffLinearEquiv (X Y : FreeLinear k C) : Hom X Y ≃ₗ[k] ((X.as ⟶ Y.as) →₀ k) where
  __ := coeffAddEquiv X Y
  map_smul' r f := by
    change (coeffAddEquiv X Y) ((coeffAddEquiv X Y).symm (r • coeffAddEquiv X Y f)) =
      r • coeffAddEquiv X Y f
    rw [AddEquiv.apply_symm_apply]

/-- Definitional unfolding of `Hom.coeffLinearEquiv` on underlying additive equivalences. -/
theorem coeffLinearEquiv_toAddEquiv (X Y : FreeLinear k C) :
    (coeffLinearEquiv X Y).toAddEquiv = coeffAddEquiv X Y := by rfl

/-- `Hom.coeffLinearEquiv` acts by `Hom.coeff`. -/
@[simp, grind =]
theorem coeffLinearEquiv_apply {X Y : FreeLinear k C} (f : Hom X Y) :
    coeffLinearEquiv X Y f = f.coeff := by rfl

/-- The inverse of `Hom.coeffLinearEquiv` acts by `Hom.ofCoeff`. -/
@[simp, grind =]
theorem coeffLinearEquiv_symm_apply {X Y : FreeLinear k C} (c : (X.as ⟶ Y.as) →₀ k) :
    (coeffLinearEquiv X Y).symm c = ofCoeff c := by rfl

/-- Coefficient function of the zero morphism is zero. -/
@[simp, grind =]
theorem coeff_zero (X Y : FreeLinear k C) : (0 : Hom X Y).coeff = 0 := by rfl

/-- Coefficient function of a sum of morphisms is the sum of coefficient functions. -/
@[simp, grind =]
theorem coeff_add {X Y : FreeLinear k C} (f g : Hom X Y) :
    (f + g).coeff = f.coeff + g.coeff := by rfl

/-- Coefficient function of a scalar multiple is the scalar multiple of the coefficients. -/
@[simp, grind =]
theorem coeff_smul {X Y : FreeLinear k C} (r : k) (f : Hom X Y) :
    (r • f).coeff = r • f.coeff :=
  (coeffLinearEquiv X Y).map_smul r f

/-- Wrapping the zero `Finsupp` produces the zero morphism. -/
@[simp, grind =]
theorem ofCoeff_zero (X Y : FreeLinear k C) :
    (ofCoeff (0 : (X.as ⟶ Y.as) →₀ k) : Hom X Y) = 0 := by rfl

/-- `Hom.ofCoeff` preserves addition. -/
@[simp, grind =]
theorem ofCoeff_add {X Y : FreeLinear k C} (f g : (X.as ⟶ Y.as) →₀ k) :
    (ofCoeff (f + g) : Hom X Y) = ofCoeff f + ofCoeff g := by rfl

/-- `Hom.ofCoeff` commutes with scalar multiplication. -/
@[simp, grind =]
theorem ofCoeff_smul {X Y : FreeLinear k C} (r : k) (f : (X.as ⟶ Y.as) →₀ k) :
    (ofCoeff (r • f) : Hom X Y) = r • ofCoeff f := by
  ext; simp

end Hom

/-- Elementary formal multiple `a • u` of a base morphism `u : X.as ⟶ Y.as` in `FreeLinear k C`. -/
def single {X Y : FreeLinear k C} (u : X.as ⟶ Y.as) (a : k) : Hom X Y :=
  ⟨Finsupp.single u a⟩

/-- Definitional unfolding of `FreeLinear.single`. -/
theorem single_def {X Y : FreeLinear k C} (u : X.as ⟶ Y.as) (a : k) :
    single (X := X) (Y := Y) u a = ⟨Finsupp.single u a⟩ := by rfl

/-- Coefficients of `FreeLinear.single u a` equal `Finsupp.single u a`. -/
@[simp, grind =]
theorem coeff_single {X Y : FreeLinear k C} (u : X.as ⟶ Y.as) (a : k) :
    (single (X := X) (Y := Y) u a).coeff = Finsupp.single u a := by rfl

/-- Zero scalar multiple of any base morphism is zero. -/
@[simp, grind =]
theorem single_zero {X Y : FreeLinear k C} (u : X.as ⟶ Y.as) :
    single (X := X) (Y := Y) u (0 : k) = 0 := by
  ext; simp

/-- `FreeLinear.single` is additive in the scalar argument. -/
@[simp, grind =]
theorem single_add {X Y : FreeLinear k C} (u : X.as ⟶ Y.as) (a b : k) :
    single (X := X) (Y := Y) u (a + b) = single u a + single u b := by
  ext; simp [Finsupp.single_add]

/-- Scalar multiplication on `FreeLinear.single u a` multiplies the scalar weight. -/
@[simp, grind =]
theorem smul_single {X Y : FreeLinear k C} (r : k) (u : X.as ⟶ Y.as) (a : k) :
    r • single (X := X) (Y := Y) u a = single u (r * a) := by
  ext; simp

/-- Identity morphism in `FreeLinear k C`, given by `1 • 𝟙 X.as`. -/
def id (X : FreeLinear k C) : Hom X X := single (𝟙 X.as) 1

/-- Bilinear extension of categorical composition in `C` to `FreeLinear.Hom`. -/
def comp {X Y Z : FreeLinear k C} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨f.coeff.sum fun u a ↦ g.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b)⟩

/-- Definitional unfolding of `FreeLinear.id`. -/
theorem id_hom_def (X : FreeLinear k C) : id X = single (𝟙 X.as) (1 : k) := by rfl

/-- Definitional unfolding of `FreeLinear.comp`. -/
theorem comp_hom_def {X Y Z : FreeLinear k C} (f : Hom X Y) (g : Hom Y Z) :
    comp f g =
      ⟨f.coeff.sum fun u a ↦ g.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b)⟩ := by
  rfl

private theorem id_comp_hom {X Y : FreeLinear k C} (f : Hom X Y) : comp (id X) f = f := by
  classical
  ext m
  simp only [id, comp, coeff_single]
  rw [Finsupp.sum_single_index (by simp)]
  have h : (fun (v : X.as ⟶ Y.as) (b : k) ↦
      Finsupp.single ((𝟙 X.as) ≫ v) ((1 : k) * b)) = Finsupp.single := by
    funext v b
    simp [Category.id_comp, one_mul]
  rw [h, Finsupp.sum_single]

private theorem comp_id_hom {X Y : FreeLinear k C} (f : Hom X Y) : comp f (id Y) = f := by
  classical
  ext m
  simp only [id, comp, coeff_single]
  have h : ∀ (u : X.as ⟶ Y.as) (a : k),
      (Finsupp.single (𝟙 Y.as) (1 : k)).sum (fun v b ↦ Finsupp.single (u ≫ v) (a * b)) =
        Finsupp.single u a := by
    intro u a
    rw [Finsupp.sum_single_index (by simp)]
    simp [Category.comp_id, mul_one]
  simp_rw [h, Finsupp.sum_single]

private theorem comp_assoc_hom {W X Y Z : FreeLinear k C}
    (f : Hom W X) (g : Hom X Y) (h : Hom Y Z) :
    comp (comp f g) h = comp f (comp g h) := by
  classical
  apply Hom.ext
  simp only [comp]
  have h1 : ((f.coeff.sum fun u a ↦ g.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b)).sum
      fun x c ↦ h.coeff.sum fun w d ↦ Finsupp.single (x ≫ w) (c * d)) =
      f.coeff.sum fun u a ↦ (g.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b)).sum
        fun x c ↦ h.coeff.sum fun w d ↦ Finsupp.single (x ≫ w) (c * d) := by
    rw [Finsupp.sum_sum_index]
    · intro; simp
    · intro x c₁ c₂
      simp only [add_mul, Finsupp.single_add]
      exact Finsupp.sum_add (N := (W.as ⟶ Z.as) →₀ k)
  rw [h1]
  refine Finsupp.sum_congr fun u _ ↦ ?_
  have h2 : ((g.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (f.coeff u * b)).sum
      fun x c ↦ h.coeff.sum fun w d ↦ Finsupp.single (x ≫ w) (c * d)) =
      g.coeff.sum fun v b ↦ (Finsupp.single (u ≫ v) (f.coeff u * b)).sum
        fun x c ↦ h.coeff.sum fun w d ↦ Finsupp.single (x ≫ w) (c * d) := by
    rw [Finsupp.sum_sum_index]
    · intro; simp
    · intro x c₁ c₂
      simp only [add_mul, Finsupp.single_add]
      exact Finsupp.sum_add (N := (W.as ⟶ Z.as) →₀ k)
  rw [h2]
  have h3 : ∀ (v : X.as ⟶ Y.as) (b : k),
      (Finsupp.single (u ≫ v) (f.coeff u * b)).sum
        (fun x c ↦ h.coeff.sum fun w d ↦ Finsupp.single (x ≫ w) (c * d)) =
        h.coeff.sum fun w d ↦ Finsupp.single ((u ≫ v) ≫ w) ((f.coeff u * b) * d) := by
    intro v b
    exact Finsupp.sum_single_index (by simp)
  have h4 : (g.coeff.sum fun v b ↦ (Finsupp.single (u ≫ v) (f.coeff u * b)).sum
        fun x c ↦ h.coeff.sum fun w d ↦ Finsupp.single (x ≫ w) (c * d)) =
      g.coeff.sum fun v b ↦
        h.coeff.sum fun w d ↦ Finsupp.single (u ≫ (v ≫ w)) (f.coeff u * (b * d)) := by
    refine Finsupp.sum_congr fun v _ ↦ (h3 v (g.coeff v)).trans ?_
    refine Finsupp.sum_congr fun w _ ↦ ?_
    rw [Category.assoc, mul_assoc]
  have h5 : ((g.coeff.sum fun v b ↦
          h.coeff.sum fun w d ↦ Finsupp.single (v ≫ w) (b * d)).sum
        fun y c ↦ Finsupp.single (u ≫ y) (f.coeff u * c)) =
      g.coeff.sum fun v b ↦
        (h.coeff.sum fun w d ↦ Finsupp.single (v ≫ w) (b * d)).sum
          fun y c ↦ Finsupp.single (u ≫ y) (f.coeff u * c) :=
    Finsupp.sum_sum_index (by intro; simp) (by intro y c₁ c₂; simp [mul_add, Finsupp.single_add])
  have h6 : (g.coeff.sum fun v b ↦ (h.coeff.sum fun w d ↦ Finsupp.single (v ≫ w) (b * d)).sum
        fun y c ↦ Finsupp.single (u ≫ y) (f.coeff u * c)) =
      g.coeff.sum fun v b ↦
        h.coeff.sum fun w d ↦ Finsupp.single (u ≫ (v ≫ w)) (f.coeff u * (b * d)) := by
    refine Finsupp.sum_congr fun v _ ↦ ?_
    rw [Finsupp.sum_sum_index (by intro; simp)
      (by intro y c₁ c₂; simp [mul_add, Finsupp.single_add])]
    refine Finsupp.sum_congr fun w _ ↦ ?_
    exact Finsupp.sum_single_index (by simp)
  exact h4.trans (h5.trans h6).symm

/-- Category structure on `FreeLinear k C` with formal `k`-linear combinations as morphisms. -/
instance instCategory : Category.{max v w} (FreeLinear k C) where
  Hom := Hom
  id := id
  comp := comp
  id_comp f := by exact id_comp_hom f
  comp_id f := by exact comp_id_hom f
  assoc f g h := by exact comp_assoc_hom f g h

/-- Categorical identity morphism in `FreeLinear k C` is `single (𝟙 X.as) 1`. -/
theorem id_def (X : FreeLinear k C) :
    (𝟙 X : X ⟶ X) = single (𝟙 X.as) (1 : k) := by rfl

/-- Categorical composition in `FreeLinear k C` unfolds to bilinear `Finsupp` convolution. -/
theorem comp_def {X Y Z : FreeLinear k C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = ⟨f.coeff.sum fun u a ↦ g.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b)⟩ := by
  rfl

/-- Coefficients of the identity morphism `𝟙 X` equal `Finsupp.single (𝟙 X.as) 1`. -/
@[simp, grind =]
theorem coeff_id (X : FreeLinear k C) :
    (𝟙 X : X ⟶ X).coeff = Finsupp.single (𝟙 X.as) (1 : k) := by rfl

/-- Coefficients of `f ≫ g` equal the bilinear `Finsupp` sum over composable pairs. -/
theorem coeff_comp {X Y Z : FreeLinear k C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).coeff =
      f.coeff.sum fun u a ↦ g.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b) := by rfl

/-- Composing two elementary formal multiples composes base morphisms and multiplies weights. -/
@[simp, grind =]
theorem single_comp_single {X Y Z : FreeLinear k C} (u : X.as ⟶ Y.as) (v : Y.as ⟶ Z.as)
    (a b : k) :
    ((single u a : Hom X Y) ≫ (single v b : Hom Y Z) : X ⟶ Z) =
      (single (u ≫ v) (a * b) : Hom X Z) := by
  classical
  change comp (single u a) (single v b) = single (u ≫ v) (a * b)
  apply Hom.ext
  simp only [comp, coeff_single]
  have h1 : (Finsupp.single u a).sum (fun u' a' ↦
      (Finsupp.single v b).sum fun v' b' ↦ Finsupp.single (u' ≫ v') (a' * b')) =
      (Finsupp.single v b).sum fun v' b' ↦ Finsupp.single (u ≫ v') (a * b') :=
    Finsupp.sum_single_index (by simp)
  rw [h1]
  exact Finsupp.sum_single_index (by simp)

/-- Additive commutative monoid structure on morphism spaces `(X ⟶ Y)` of `FreeLinear k C`. -/
instance instAddCommMonoidHom (X Y : FreeLinear k C) : AddCommMonoid (X ⟶ Y) :=
  Hom.instAddCommMonoid X Y

/-- `k`-module structure on morphism spaces `(X ⟶ Y)` of `FreeLinear k C`. -/
instance instModuleHom (X Y : FreeLinear k C) : Module k (X ⟶ Y) :=
  Hom.instModule X Y

/-- Canonical `k`-basis of `(X ⟶ Y)` in `FreeLinear k C` indexed by `X.as ⟶ Y.as`. -/
def homBasis (X Y : FreeLinear k C) : Module.Basis (X.as ⟶ Y.as) k (X ⟶ Y) :=
  Module.Basis.ofRepr (Hom.coeffLinearEquiv X Y)

/-- Definitional unfolding of `FreeLinear.homBasis` via `Module.Basis.ofRepr`. -/
theorem homBasis_def (X Y : FreeLinear k C) :
    homBasis X Y = Module.Basis.ofRepr (Hom.coeffLinearEquiv X Y) := by rfl

/-- The `u`-th basis element of `FreeLinear.homBasis X Y` is `single u 1`. -/
@[simp, grind =]
theorem homBasis_apply (X Y : FreeLinear k C) (u : X.as ⟶ Y.as) :
    homBasis X Y u = (single u (1 : k) : Hom X Y) := by rfl

/-- Coordinate representation with respect to `FreeLinear.homBasis X Y` extracts `f.coeff`. -/
@[simp, grind =]
theorem homBasis_repr_apply {X Y : FreeLinear k C} (f : X ⟶ Y) :
    (homBasis X Y).repr f = f.coeff := by rfl

/-- Every morphism space `(X ⟶ Y)` in `FreeLinear k C` is a free `k`-module. -/
instance instModuleFreeHom (X Y : FreeLinear k C) : Module.Free k (X ⟶ Y) :=
  Module.Free.of_basis (homBasis X Y)

/-- When `X.as ⟶ Y.as` is finite, `(X ⟶ Y)` in `FreeLinear k C` is a finitely generated
`k`-module. -/
instance instModuleFiniteHom (X Y : FreeLinear k C) [Finite (X.as ⟶ Y.as)] :
    Module.Finite k (X ⟶ Y) :=
  Module.Finite.equiv (Hom.coeffLinearEquiv X Y).symm

/-- Over a semiring satisfying `StrongRankCondition`, the `k`-rank of `(X ⟶ Y)` in
`FreeLinear k C` equals `Fintype.card (X.as ⟶ Y.as)` whenever `X.as ⟶ Y.as` is finite. -/
theorem finrank_hom (X Y : FreeLinear k C) [StrongRankCondition k] [Fintype (X.as ⟶ Y.as)] :
    Module.finrank k (X ⟶ Y) = Fintype.card (X.as ⟶ Y.as) :=
  Module.finrank_eq_card_basis (homBasis X Y)

variable (k C) in
/-- Canonical embedding functor `C ⥤ FreeLinear k C` sending `X` to `of X` and `u` to
`single u 1`. -/
@[expose]
def embed : C ⥤ FreeLinear k C where
  obj := of
  map {X Y} u := (single u 1 : Hom (of X) (of Y))
  map_id _ := by rfl
  map_comp {X Y Z} u v := by
    have h := single_comp_single (X := of X) (Y := of Y) (Z := of Z) u v (1 : k) (1 : k)
    rw [mul_one] at h
    exact h.symm

/-- Object action of `FreeLinear.embed k C` is `FreeLinear.of`. -/
@[simp, grind =]
theorem embed_obj (X : C) : (embed k C).obj X = of X := by rfl

/-- Morphism action of `FreeLinear.embed k C` sends `u` to `single u 1`. -/
@[simp, grind =]
theorem embed_map {X Y : C} (u : X ⟶ Y) :
    (embed k C).map u = (single u 1 : Hom (of X) (of Y)) := by rfl

/-- Over any nontrivial semiring `k`, the canonical embedding `FreeLinear.embed k C` is
faithful. -/
instance instFaithfulEmbed [Nontrivial k] : (embed k C).Faithful where
  map_injective {X Y} u v h := by
    have h' : (single u (1 : k) : Hom (of X) (of Y)) = single v (1 : k) := h
    have hc : Finsupp.single u (1 : k) = Finsupp.single v (1 : k) := by
      simpa only [coeff_single] using congrArg Hom.coeff h'
    exact Finsupp.single_left_inj (one_ne_zero (α := k)) |>.mp hc

end Semiring

/-! ### Preadditive and `k`-linear category instances -/

section Ring

variable {k : Type w} [Ring k] {C : Type u} [Category.{v} C]

/-- Additive commutative group structure on morphism spaces `(X ⟶ Y)` when `k` is a ring. -/
instance instAddCommGroupHom (X Y : FreeLinear k C) : AddCommGroup (X ⟶ Y) :=
  fast_instance% (Hom.coeffEquiv X Y).addCommGroup

/-- Coefficient function of a negated morphism is the negated coefficient function. -/
@[simp, grind =]
theorem Hom.coeff_neg {X Y : FreeLinear k C} (f : X ⟶ Y) : (-f).coeff = -f.coeff := by rfl

/-- Coefficient function of a difference of morphisms is the difference of coefficients. -/
@[simp, grind =]
theorem Hom.coeff_sub {X Y : FreeLinear k C} (f g : X ⟶ Y) :
    (f - g).coeff = f.coeff - g.coeff := by rfl

/-- Preadditive category structure on `FreeLinear k C` over any ring `k`. -/
instance instPreadditive : Preadditive (FreeLinear k C) where
  homGroup X Y := instAddCommGroupHom X Y
  add_comp X Y Z f₁ f₂ g := by
    classical
    apply Hom.ext
    simp only [comp_def]
    change ((f₁ + f₂).coeff.sum fun u a ↦ g.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b)) =
      (f₁.coeff.sum fun u a ↦ g.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b)) +
        (f₂.coeff.sum fun u a ↦ g.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b))
    rw [Hom.coeff_add]
    exact Finsupp.sum_add_index' (fun u ↦ by simp) (fun u a₁ a₂ ↦ by
      simp only [add_mul, Finsupp.single_add]
      exact Finsupp.sum_add (N := (X.as ⟶ Z.as) →₀ k))
  comp_add X Y Z f g₁ g₂ := by
    classical
    apply Hom.ext
    simp only [comp_def]
    have hinner : ∀ (u : X.as ⟶ Y.as) (a : k),
        (g₁.coeff + g₂.coeff).sum (fun v b ↦ Finsupp.single (u ≫ v) (a * b)) =
          (g₁.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b)) +
            (g₂.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b)) := by
      intro u a
      rw [Finsupp.sum_add_index (by intro v; simp)
        (by intro v b₁ b₂; simp [mul_add, Finsupp.single_add])]
    change (f.coeff.sum fun u a ↦
        (g₁ + g₂).coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b)) =
      (f.coeff.sum fun u a ↦ g₁.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b)) +
        (f.coeff.sum fun u a ↦ g₂.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b))
    rw [Hom.coeff_add]
    simp_rw [hinner]
    exact Finsupp.sum_add (N := (X.as ⟶ Z.as) →₀ k)

end Ring

section CommRing

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C]

/-- `k`-linear category structure on `FreeLinear k C` over any commutative ring `k`. -/
instance instLinear : CategoryTheory.Linear k (FreeLinear k C) where
  homModule X Y := instModuleHom X Y
  smul_comp X Y Z r f g := by
    classical
    apply Hom.ext
    simp only [comp_def]
    change ((r • f).coeff.sum fun u a ↦ g.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b)) =
      (r • (f ≫ g)).coeff
    rw [Hom.coeff_smul, Hom.coeff_smul, Finsupp.sum_smul_index' (by intro u; simp)]
    change (f.coeff.sum fun u a ↦ g.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) ((r • a) * b)) =
      r • (f.coeff.sum fun u a ↦ g.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b))
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun u a ↦ ?_
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun v b ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_assoc]
  comp_smul X Y Z f r g := by
    classical
    apply Hom.ext
    simp only [comp_def]
    change (f.coeff.sum fun u a ↦ (r • g).coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b)) =
      (r • (f ≫ g)).coeff
    rw [Hom.coeff_smul]
    change (f.coeff.sum fun u a ↦ (r • g.coeff).sum fun v b ↦ Finsupp.single (u ≫ v) (a * b)) =
      r • (f.coeff.sum fun u a ↦ g.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b))
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun u a ↦ ?_
    rw [Finsupp.sum_smul_index' (by intro v; simp)]
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun v b ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-! ### Concrete rank evaluations on `FreeLinear k (Discrete Bool)` -/

section DiscreteWitness

variable (k) [Nontrivial k]

/-- Over a nontrivial commutative ring `k`, each endomorphism module in
`FreeLinear k (Discrete Bool)` has `k`-rank `1`. -/
theorem finrank_hom_discrete_bool_self (b : Bool) :
    Module.finrank k (of (k := k) (Discrete.mk b) ⟶ of (k := k) (Discrete.mk b)) = 1 := by
  have : Unique (Discrete.mk b ⟶ Discrete.mk b) :=
    ⟨⟨𝟙 _⟩, fun _ ↦ Subsingleton.elim _ _⟩
  rw [finrank_hom, Fintype.card_unique]

/-- Over a nontrivial commutative ring `k`, the off-diagonal morphism module from `true` to
`false` in `FreeLinear k (Discrete Bool)` has `k`-rank `0`. -/
theorem finrank_hom_discrete_bool_true_false :
    Module.finrank k
        (of (k := k) (Discrete.mk true) ⟶ of (k := k) (Discrete.mk false)) = 0 := by
  have : IsEmpty (Discrete.mk true ⟶ Discrete.mk false) :=
    ⟨fun f ↦ Bool.noConfusion (Discrete.eq_of_hom f)⟩
  let _ : Fintype (Discrete.mk true ⟶ Discrete.mk false) := Fintype.ofIsEmpty
  rw [finrank_hom, Fintype.card_eq_zero]

end DiscreteWitness

end CommRing

end FreeLinear

end CategoryTheory
