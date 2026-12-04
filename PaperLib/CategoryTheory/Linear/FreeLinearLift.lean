module

public import PaperLib.CategoryTheory.Linear.FreeLinearCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor

import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Universal Lifts and Opposite Equivalences for Free Linear Categories

For a commutative ring `k`, a category `C`, and a `k`-linear category `D`, this module constructs
the covariant and contravariant universal `k`-linear extensions out of `FreeLinear k C` and proves
that a contravariant functor inducing a bijection on objects and a `k`-basis on every morphism
space lifts to an equivalence of categories `(FreeLinear k C)ᵒᵖ ≌ D`.

1. **Covariant universal lift (`FreeLinear.lift`)**:
   extends any functor `F : C ⥤ D` to an additive `k`-linear functor `lift F : FreeLinear k C ⥤ D`
   satisfying `embed k C ⋙ lift F = F`, uniquely among additive `k`-linear functors
   (`lift_unique`, `lift_eq_of_embed_comp`), with identity witness `lift (embed k C) = 𝟭 _`.
2. **Contravariant lift (`FreeLinear.liftOp`) and hom-space equivalences**:
   extends any contravariant functor `F₀ : Cᵒᵖ ⥤ D` to an additive `k`-linear functor
   `liftOp F₀ : (FreeLinear k C)ᵒᵖ ⥤ D`, identifying its action on morphism spaces with
   `liftOpHomLinearEquiv` whenever `F₀` maps base morphisms to `k`-bases.
3. **Opposite equivalence (`FreeLinear.liftOpEquiv`)**:
   constructs the strict inverse functor `liftOpInverse : D ⥤ (FreeLinear k C)ᵒᵖ` when `F₀` is
   bijective on objects and induces `k`-bases on morphism spaces, proves the strict functor
   identities `liftOp F₀ ⋙ liftOpInverse ... = 𝟭 _` and `liftOpInverse ... ⋙ liftOp F₀ = 𝟭 D`,
   and packages the categorical equivalence `liftOpEquiv : (FreeLinear k C)ᵒᵖ ≌ D`.

## Main declarations

- `CategoryTheory.FreeLinear.lift`, `CategoryTheory.FreeLinear.embed_comp_lift`,
  `CategoryTheory.FreeLinear.instAdditiveLift`, `CategoryTheory.FreeLinear.instLinearLift`,
  `CategoryTheory.FreeLinear.lift_unique`, `CategoryTheory.FreeLinear.lift_eq_of_embed_comp`,
  `CategoryTheory.FreeLinear.lift_embed`: covariant universal `k`-linear extension and uniqueness.
- `CategoryTheory.FreeLinear.liftOp`, `CategoryTheory.FreeLinear.instAdditiveLiftOp`,
  `CategoryTheory.FreeLinear.instLinearLiftOp`, `CategoryTheory.FreeLinear.opHomLinearEquiv`,
  `CategoryTheory.FreeLinear.liftOpHomLinearEquiv`,
  `CategoryTheory.FreeLinear.liftOp_map_bijective`: contravariant `k`-linear lift and hom-space
  linear equivalence.
- `CategoryTheory.FreeLinear.liftOpInverse`,
  `CategoryTheory.FreeLinear.instAdditiveLiftOpInverse`,
  `CategoryTheory.FreeLinear.instLinearLiftOpInverse`,
  `CategoryTheory.FreeLinear.liftOp_comp_liftOpInverse`,
  `CategoryTheory.FreeLinear.liftOpInverse_comp_liftOp`,
  `CategoryTheory.FreeLinear.liftOpEquiv`,
  `CategoryTheory.FreeLinear.liftOpEquiv_functor`,
  `CategoryTheory.FreeLinear.liftOpEquiv_inverse`,
  `CategoryTheory.FreeLinear.instAdditiveLiftOpEquivFunctor`,
  `CategoryTheory.FreeLinear.instLinearLiftOpEquivFunctor`,
  `CategoryTheory.FreeLinear.instAdditiveLiftOpEquivInverse`,
  `CategoryTheory.FreeLinear.instLinearLiftOpEquivInverse`: inverse functor and categorical
  equivalence `(FreeLinear k C)ᵒᵖ ≌ D`.
-/

public noncomputable section

open Finsupp

namespace CategoryTheory.FreeLinear

universe w v u v' u'

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D] [CategoryTheory.Linear k D]

private theorem finsuppSum_comp {C' : Type*} [Category* C'] [Preadditive C']
    {α : Type*} {M : Type*} [AddCommMonoid M] {X Y Z : C'}
    (f : α →₀ M) (a : α → M → (X ⟶ Y)) (g : Y ⟶ Z) :
    (f.sum a) ≫ g = f.sum fun i m ↦ (a i m) ≫ g := by
  simp only [Finsupp.sum, Preadditive.sum_comp]

private theorem comp_finsuppSum {C' : Type*} [Category* C'] [Preadditive C']
    {α : Type*} {M : Type*} [AddCommMonoid M] {X Y Z : C'}
    (f : X ⟶ Y) (g : α →₀ M) (b : α → M → (Y ⟶ Z)) :
    f ≫ (g.sum b) = g.sum fun i m ↦ f ≫ (b i m) := by
  simp only [Finsupp.sum, Preadditive.comp_sum]

/-! ### Covariant universal lift -/

/-- Universal lift of a functor `F : C ⥤ D` into a `k`-linear category `D` to a `k`-linear
functor `FreeLinear k C ⥤ D`. -/
@[expose]
def lift (F : C ⥤ D) : FreeLinear k C ⥤ D where
  obj X := F.obj X.as
  map {X Y} f := (f : Hom X Y).coeff.sum fun u a ↦ a • F.map u
  map_id X := by
    rw [coeff_id, Finsupp.sum_single_index (by simp), one_smul, F.map_id]
  map_comp {X Y Z} f g := by
    classical
    change ((f ≫ g : X ⟶ Z).coeff.sum fun w c ↦ c • F.map w) =
      ((f : Hom X Y).coeff.sum fun u a ↦ a • F.map u) ≫
        ((g : Hom Y Z).coeff.sum fun v b ↦ b • F.map v)
    rw [coeff_comp]
    have h1 : ((f.coeff.sum fun u a ↦ g.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b)).sum
        fun w c ↦ c • F.map w) =
        f.coeff.sum fun u a ↦ (g.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b)).sum
          fun w c ↦ c • F.map w :=
      Finsupp.sum_sum_index (by intro; simp) (by intro w c₁ c₂; simp [add_smul])
    rw [h1, finsuppSum_comp]
    refine Finsupp.sum_congr fun u _ ↦ ?_
    have h2 : ((g.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (f.coeff u * b)).sum
        fun w c ↦ c • F.map w) =
        g.coeff.sum fun v b ↦ (Finsupp.single (u ≫ v) (f.coeff u * b)).sum
          fun w c ↦ c • F.map w :=
      Finsupp.sum_sum_index (by intro; simp) (by intro w c₁ c₂; simp [add_smul])
    rw [h2, comp_finsuppSum]
    refine Finsupp.sum_congr fun v _ ↦ ?_
    rw [Finsupp.sum_single_index (by simp)]
    simp only [F.map_comp, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]

/-- Object action of `FreeLinear.lift F` evaluates `F.obj` on `X.as`. -/
@[simp, grind =]
theorem lift_obj (F : C ⥤ D) (X : FreeLinear k C) :
    (lift (k := k) F).obj X = F.obj X.as := by rfl

/-- Morphism action of `FreeLinear.lift F` extends `F.map` by `k`-linear combinations. -/
@[simp, grind =]
theorem lift_map (F : C ⥤ D) {X Y : FreeLinear k C} (f : X ⟶ Y) :
    (lift (k := k) F).map f = (f : Hom X Y).coeff.sum fun u a ↦ a • F.map u := by rfl

/-- On an elementary multiple `single u a`, `FreeLinear.lift F` evaluates to `a • F.map u`. -/
theorem lift_map_single (F : C ⥤ D) {X Y : C} (u : X ⟶ Y) (a : k) :
    (lift (k := k) F).map (single u a : Hom (of X) (of Y)) = a • F.map u := by
  classical
  rw [lift_map, coeff_single, Finsupp.sum_single_index (by simp)]

/-- Restricting `FreeLinear.lift F` along `FreeLinear.embed k C` recovers `F` strictly. -/
@[simp, grind =]
theorem embed_comp_lift (F : C ⥤ D) : embed k C ⋙ lift (k := k) F = F := by
  refine Functor.ext (fun _ ↦ rfl) fun X Y u ↦ ?_
  change (lift (k := k) F).map (single u (1 : k) : Hom (of X) (of Y)) =
    𝟙 (F.obj X) ≫ F.map u ≫ 𝟙 (F.obj Y)
  rw [lift_map_single, one_smul, Category.id_comp, Category.comp_id]

/-- `FreeLinear.lift F` is an additive functor. -/
instance instAdditiveLift (F : C ⥤ D) : (lift (k := k) F).Additive where
  map_add {X Y f g} := by
    classical
    rw [lift_map, lift_map, lift_map]
    change ((f + g : Hom X Y).coeff.sum fun u a ↦ a • F.map u) = _
    rw [Hom.coeff_add]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ add_smul _ _ _)

/-- `FreeLinear.lift F` is a `k`-linear functor. -/
instance instLinearLift (F : C ⥤ D) : (lift (k := k) F).Linear k where
  map_smul {X Y} f r := by
    classical
    rw [lift_map, lift_map]
    change ((r • f : Hom X Y).coeff.sum fun u a ↦ a • F.map u) = _
    rw [Hom.coeff_smul, Finsupp.sum_smul_index' (fun _ ↦ by simp)]
    change (f.coeff.sum fun u a ↦ (r * a) • F.map u) = r • (f.coeff.sum fun u a ↦ a • F.map u)
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun u _ ↦ ?_
    rw [smul_smul]

/-- Uniqueness of `FreeLinear.lift` on morphisms: any additive `k`-linear functor
`G : FreeLinear k C ⥤ D` agreeing with `F` along `embed k C` acts as `lift F` up to `eqToHom`. -/
theorem lift_unique {F : C ⥤ D} {G : FreeLinear k C ⥤ D} [G.Additive] [G.Linear k]
    (hobj : ∀ X : C, G.obj (of X) = F.obj X)
    (hmap : ∀ (X Y : C) (u : X ⟶ Y),
      G.map (single u (1 : k) : Hom (of X) (of Y)) =
        eqToHom (hobj X) ≫ F.map u ≫ eqToHom (hobj Y).symm) :
    ∀ {X Y : FreeLinear k C} (f : X ⟶ Y),
      G.map f = eqToHom (hobj X.as) ≫ (lift (k := k) F).map f ≫ eqToHom (hobj Y.as).symm := by
  intro X Y f
  let f₀ : (X.as ⟶ Y.as) →₀ k := (f : Hom X Y).coeff
  have hf : f = (Hom.ofCoeff f₀ : Hom X Y) := (Hom.ofCoeff_coeff f).symm
  rw [hf]
  induction f₀ using Finsupp.induction_linear with
  | zero =>
    rw [show (Hom.ofCoeff 0 : X ⟶ Y) = 0 from Hom.ofCoeff_zero X Y,
      G.map_zero, (lift (k := k) F).map_zero]
    change (0 : G.obj X ⟶ G.obj Y) =
      eqToHom (hobj X.as) ≫ (0 : F.obj X.as ⟶ F.obj Y.as) ≫ eqToHom (hobj Y.as).symm
    simp
  | add g₁ g₂ ih₁ ih₂ =>
    rw [show (Hom.ofCoeff (g₁ + g₂) : Hom X Y) =
        ((Hom.ofCoeff g₁ : X ⟶ Y) + (Hom.ofCoeff g₂ : X ⟶ Y)) from Hom.ofCoeff_add g₁ g₂]
    rw [G.map_add, (lift (k := k) F).map_add, ih₁, ih₂]
    let m₁ : F.obj X.as ⟶ F.obj Y.as := (lift (k := k) F).map (Hom.ofCoeff g₁ : Hom X Y)
    let m₂ : F.obj X.as ⟶ F.obj Y.as := (lift (k := k) F).map (Hom.ofCoeff g₂ : Hom X Y)
    change eqToHom (hobj X.as) ≫ m₁ ≫ eqToHom (hobj Y.as).symm +
        eqToHom (hobj X.as) ≫ m₂ ≫ eqToHom (hobj Y.as).symm =
      eqToHom (hobj X.as) ≫ (m₁ + m₂) ≫ eqToHom (hobj Y.as).symm
    simp only [Preadditive.add_comp, Preadditive.comp_add]
  | single u a =>
    have hs : (Hom.ofCoeff (Finsupp.single u a) : Hom X Y) =
        a • (single u (1 : k) : Hom (of X.as) (of Y.as)) := by
      ext m
      simp
    change G.map (Hom.ofCoeff (Finsupp.single u a) : Hom X Y) =
      eqToHom (hobj X.as) ≫
        (lift (k := k) F).map (Hom.ofCoeff (Finsupp.single u a) : Hom X Y) ≫
        eqToHom (hobj Y.as).symm
    rw [hs]
    change G.map (a • (single u (1 : k) : Hom (of X.as) (of Y.as))) =
      eqToHom (hobj X.as) ≫
        (lift (k := k) F).map (a • (single u (1 : k) : Hom (of X.as) (of Y.as))) ≫
        eqToHom (hobj Y.as).symm
    rw [G.map_smul, (lift (k := k) F).map_smul, hmap X.as Y.as u, lift_map_single, one_smul]
    change a • (eqToHom (hobj X.as) ≫ F.map u ≫ eqToHom (hobj Y.as).symm) =
      eqToHom (hobj X.as) ≫ (a • F.map u) ≫ eqToHom (hobj Y.as).symm
    simp only [Linear.smul_comp, Linear.comp_smul]

/-- Strict functor uniqueness: any additive `k`-linear functor `G : FreeLinear k C ⥤ D` satisfying
`embed k C ⋙ G = F` equals `lift F`. -/
theorem lift_eq_of_embed_comp {F : C ⥤ D} {G : FreeLinear k C ⥤ D} [G.Additive] [G.Linear k]
    (h : embed k C ⋙ G = F) : G = lift (k := k) F := by
  have hobj : ∀ X : C, G.obj (of X) = F.obj X := fun X ↦ Functor.congr_obj h X
  refine Functor.ext (fun X ↦ hobj X.as) fun X Y f ↦ ?_
  exact lift_unique hobj (fun X Y u ↦ Functor.congr_hom h u) f

/-- Lifting the canonical embedding `embed k C` yields the identity functor on `FreeLinear k C`. -/
@[simp, grind =]
theorem lift_embed : lift (k := k) (embed k C) = 𝟭 (FreeLinear k C) :=
  (lift_eq_of_embed_comp (Functor.comp_id (embed k C))).symm

/-! ### Contravariant universal lift and opposite equivalence -/

/-- Opposite `k`-linear lift of a contravariant functor `F₀ : Cᵒᵖ ⥤ D` to
`(FreeLinear k C)ᵒᵖ ⥤ D`. -/
@[expose]
def liftOp (F₀ : Cᵒᵖ ⥤ D) : (FreeLinear k C)ᵒᵖ ⥤ D where
  obj X := F₀.obj (Opposite.op X.unop.as)
  map {X Y} f := (f.unop : Hom Y.unop X.unop).coeff.sum fun u a ↦ a • F₀.map u.op
  map_id X := by
    change ((𝟙 X.unop : X.unop ⟶ X.unop).coeff.sum fun u a ↦
        a • F₀.map u.op) = 𝟙 (F₀.obj (Opposite.op X.unop.as))
    rw [coeff_id, Finsupp.sum_single_index (by simp), one_smul]
    exact F₀.map_id _
  map_comp {X Y Z} f g := by
    classical
    change ((g.unop ≫ f.unop : Z.unop ⟶ X.unop).coeff.sum fun w c ↦ c • F₀.map w.op) =
      ((f.unop : Hom Y.unop X.unop).coeff.sum fun v b ↦ b • F₀.map v.op) ≫
        ((g.unop : Hom Z.unop Y.unop).coeff.sum fun u a ↦ a • F₀.map u.op)
    rw [coeff_comp]
    have h1 : ((g.unop.coeff.sum fun u a ↦
          f.unop.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b)).sum
        fun w c ↦ c • F₀.map w.op) =
        g.unop.coeff.sum fun u a ↦
          (f.unop.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b)).sum
            fun w c ↦ c • F₀.map w.op :=
      Finsupp.sum_sum_index (by intro; simp) (by intro w c₁ c₂; simp [add_smul])
    have h2 : (g.unop.coeff.sum fun u a ↦
          (f.unop.coeff.sum fun v b ↦ Finsupp.single (u ≫ v) (a * b)).sum
            fun w c ↦ c • F₀.map w.op) =
        g.unop.coeff.sum fun u a ↦
          f.unop.coeff.sum fun v b ↦ (a * b) • F₀.map (u ≫ v).op := by
      refine Finsupp.sum_congr fun u _ ↦ ?_
      rw [Finsupp.sum_sum_index (by intro; simp) (by intro w c₁ c₂; simp [add_smul])]
      refine Finsupp.sum_congr fun v _ ↦ ?_
      exact Finsupp.sum_single_index (by simp)
    rw [h1, h2, Finsupp.sum_comm, finsuppSum_comp]
    refine Finsupp.sum_congr fun v _ ↦ ?_
    rw [comp_finsuppSum]
    refine Finsupp.sum_congr fun u _ ↦ ?_
    simp only [op_comp, F₀.map_comp, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]

/-- Object action of `FreeLinear.liftOp F₀`. -/
@[simp, grind =]
theorem liftOp_obj (F₀ : Cᵒᵖ ⥤ D) (X : (FreeLinear k C)ᵒᵖ) :
    (liftOp (k := k) F₀).obj X = F₀.obj (Opposite.op X.unop.as) := by rfl

/-- Morphism action of `FreeLinear.liftOp F₀`. -/
@[simp, grind =]
theorem liftOp_map (F₀ : Cᵒᵖ ⥤ D) {X Y : (FreeLinear k C)ᵒᵖ} (f : X ⟶ Y) :
    (liftOp (k := k) F₀).map f =
      (f.unop : Hom Y.unop X.unop).coeff.sum fun u a ↦ a • F₀.map u.op := by rfl

/-- Action of `FreeLinear.liftOp F₀` on the opposite of an elementary multiple `single u a`. -/
theorem liftOp_map_op_single (F₀ : Cᵒᵖ ⥤ D) {X Y : C} (u : Y ⟶ X) (a : k) :
    (liftOp (k := k) F₀).map (Quiver.Hom.op (single u a : Hom (of Y) (of X)) :
        Opposite.op (of X) ⟶ Opposite.op (of Y)) = a • F₀.map u.op := by
  classical
  rw [liftOp_map]
  change ((single u a : Hom (of Y) (of X)).coeff.sum fun v b ↦ b • F₀.map v.op) =
    a • F₀.map u.op
  rw [coeff_single, Finsupp.sum_single_index (by simp)]

/-- `FreeLinear.liftOp F₀` is an additive functor. -/
instance instAdditiveLiftOp (F₀ : Cᵒᵖ ⥤ D) : (liftOp (k := k) F₀).Additive where
  map_add {X Y f g} := by
    classical
    rw [liftOp_map, liftOp_map, liftOp_map]
    change ((f.unop + g.unop : Hom Y.unop X.unop).coeff.sum fun u a ↦ a • F₀.map u.op) = _
    rw [Hom.coeff_add]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ add_smul _ _ _)

/-- `FreeLinear.liftOp F₀` is a `k`-linear functor. -/
instance instLinearLiftOp (F₀ : Cᵒᵖ ⥤ D) : (liftOp (k := k) F₀).Linear k where
  map_smul {X Y} f r := by
    classical
    rw [liftOp_map, liftOp_map]
    change ((r • f.unop : Hom Y.unop X.unop).coeff.sum fun u a ↦ a • F₀.map u.op) = _
    rw [Hom.coeff_smul, Finsupp.sum_smul_index' (fun _ ↦ by simp)]
    change (f.unop.coeff.sum fun u a ↦ (r * a) • F₀.map u.op) =
      r • (f.unop.coeff.sum fun u a ↦ a • F₀.map u.op)
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun u _ ↦ ?_
    rw [smul_smul]

/-- Opposite hom-space `k`-linear equivalence for `FreeLinear k C`. -/
def opHomLinearEquiv (X Y : Cᵒᵖ) :
    (Opposite.op (of (k := k) X.unop) ⟶ Opposite.op (of (k := k) Y.unop)) ≃ₗ[k]
      Hom (of (k := k) Y.unop) (of (k := k) X.unop) where
  toFun := Quiver.Hom.unop
  invFun := fun u ↦ Quiver.Hom.op u
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

/-- `FreeLinear.opHomLinearEquiv` acts by `Quiver.Hom.unop`. -/
@[simp, grind =]
theorem opHomLinearEquiv_apply {X Y : Cᵒᵖ}
    (f : Opposite.op (of (k := k) X.unop) ⟶ Opposite.op (of (k := k) Y.unop)) :
    opHomLinearEquiv (k := k) X Y f = f.unop := by rfl

/-- The inverse of `FreeLinear.opHomLinearEquiv` acts by `Quiver.Hom.op`. -/
@[simp, grind =]
theorem opHomLinearEquiv_symm_apply {X Y : Cᵒᵖ}
    (u : Hom (of (k := k) Y.unop) (of (k := k) X.unop)) :
    (opHomLinearEquiv (k := k) X Y).symm u = Quiver.Hom.op u := by rfl

/-- `k`-linear equivalence from `(Opposite.op (of X.unop) ⟶ Opposite.op (of Y.unop))` to
`(F₀.obj X ⟶ F₀.obj Y)` assembled from `opHomLinearEquiv`, `Hom.coeffLinearEquiv`, `opEquiv`, and
a hom-space basis `bHom X Y`. -/
def liftOpHomLinearEquiv (F₀ : Cᵒᵖ ⥤ D)
    (bHom : ∀ X Y : Cᵒᵖ, Module.Basis (X ⟶ Y) k (F₀.obj X ⟶ F₀.obj Y))
    (X Y : Cᵒᵖ) :
    (Opposite.op (of (k := k) X.unop) ⟶ Opposite.op (of (k := k) Y.unop)) ≃ₗ[k]
      (F₀.obj X ⟶ F₀.obj Y) :=
  (opHomLinearEquiv (k := k) X Y).trans
    ((Hom.coeffLinearEquiv (of (k := k) Y.unop) (of (k := k) X.unop)).trans
      ((Finsupp.domLCongr (opEquiv X Y).symm).trans (bHom X Y).repr.symm))

/-- Definitional unfolding of `FreeLinear.liftOpHomLinearEquiv`. -/
theorem liftOpHomLinearEquiv_def (F₀ : Cᵒᵖ ⥤ D)
    (bHom : ∀ X Y : Cᵒᵖ, Module.Basis (X ⟶ Y) k (F₀.obj X ⟶ F₀.obj Y))
    (X Y : Cᵒᵖ) :
    liftOpHomLinearEquiv F₀ bHom X Y =
      (opHomLinearEquiv (k := k) X Y).trans
        ((Hom.coeffLinearEquiv (of (k := k) Y.unop) (of (k := k) X.unop)).trans
          ((Finsupp.domLCongr (opEquiv X Y).symm).trans (bHom X Y).repr.symm)) := by rfl

/-- When `bHom X Y u = F₀.map u` for all `u`, `liftOpHomLinearEquiv` agrees pointwise with
`(liftOp F₀).map`. -/
theorem liftOpHomLinearEquiv_apply (F₀ : Cᵒᵖ ⥤ D)
    (bHom : ∀ X Y : Cᵒᵖ, Module.Basis (X ⟶ Y) k (F₀.obj X ⟶ F₀.obj Y))
    (hbHom : ∀ (X Y : Cᵒᵖ) (u : X ⟶ Y), bHom X Y u = F₀.map u)
    {X Y : Cᵒᵖ} (f : Opposite.op (of (k := k) X.unop) ⟶ Opposite.op (of (k := k) Y.unop)) :
    liftOpHomLinearEquiv F₀ bHom X Y f = (liftOp (k := k) F₀).map f := by
  classical
  let eOp := opHomLinearEquiv (k := k) X Y
  have hL : (liftOpHomLinearEquiv F₀ bHom X Y :
        (Opposite.op (of (k := k) X.unop) ⟶ Opposite.op (of (k := k) Y.unop)) →ₗ[k]
          (F₀.obj X ⟶ F₀.obj Y)) =
      ((liftOp (k := k) F₀).mapLinearMap k :
        (Opposite.op (of (k := k) X.unop) ⟶ Opposite.op (of (k := k) Y.unop)) →ₗ[k]
          (F₀.obj X ⟶ F₀.obj Y)) := by
    apply ((homBasis (of (k := k) Y.unop) (of (k := k) X.unop)).map eOp.symm).ext
    intro u
    simp only [Module.Basis.map_apply, LinearEquiv.coe_coe, eOp]
    rw [homBasis_apply, opHomLinearEquiv_symm_apply]
    change liftOpHomLinearEquiv F₀ bHom X Y
        (Quiver.Hom.op (single u (1 : k) : Hom (of Y.unop) (of X.unop))) =
      (liftOp (k := k) F₀).map
        (Quiver.Hom.op (single u (1 : k) : Hom (of Y.unop) (of X.unop)))
    rw [liftOp_map_op_single, one_smul, liftOpHomLinearEquiv_def]
    simp only [LinearEquiv.trans_apply, opHomLinearEquiv_apply, Quiver.Hom.unop_op]
    rw [Hom.coeffLinearEquiv_apply, coeff_single,
      Finsupp.domLCongr_single (R := k) (M := k) (opEquiv X Y).symm u (1 : k),
      Module.Basis.repr_symm_single_one]
    exact hbHom X Y ((opEquiv X Y).symm u)
  exact DFunLike.congr_fun hL f

/-- Applying `(liftOp F₀).map` to `(liftOpHomLinearEquiv F₀ bHom X Y).symm g` recovers `g`. -/
theorem liftOp_map_liftOpHomLinearEquiv_symm (F₀ : Cᵒᵖ ⥤ D)
    (bHom : ∀ X Y : Cᵒᵖ, Module.Basis (X ⟶ Y) k (F₀.obj X ⟶ F₀.obj Y))
    (hbHom : ∀ (X Y : Cᵒᵖ) (u : X ⟶ Y), bHom X Y u = F₀.map u)
    {X Y : Cᵒᵖ} (g : F₀.obj X ⟶ F₀.obj Y) :
    (liftOp (k := k) F₀).map ((liftOpHomLinearEquiv F₀ bHom X Y).symm g) = g := by
  rw [← liftOpHomLinearEquiv_apply F₀ bHom hbHom, LinearEquiv.apply_symm_apply]

/-- `FreeLinear.liftOp F₀` is bijective on every morphism space when `F₀` sends base morphisms in
`Cᵒᵖ` to `k`-bases of morphism spaces in `D`. -/
theorem liftOp_map_bijective (F₀ : Cᵒᵖ ⥤ D)
    (bHom : ∀ X Y : Cᵒᵖ, Module.Basis (X ⟶ Y) k (F₀.obj X ⟶ F₀.obj Y))
    (hbHom : ∀ (X Y : Cᵒᵖ) (u : X ⟶ Y), bHom X Y u = F₀.map u)
    (X Y : (FreeLinear k C)ᵒᵖ) :
    Function.Bijective (fun f : X ⟶ Y ↦ (liftOp (k := k) F₀).map f) := by
  let X₀ : Cᵒᵖ := Opposite.op X.unop.as
  let Y₀ : Cᵒᵖ := Opposite.op Y.unop.as
  have hfun : (fun f : X ⟶ Y ↦ (liftOp (k := k) F₀).map f) =
      liftOpHomLinearEquiv F₀ bHom X₀ Y₀ := by
    funext f
    exact (liftOpHomLinearEquiv_apply F₀ bHom hbHom (X := X₀) (Y := Y₀) f).symm
  rw [hfun]
  exact (liftOpHomLinearEquiv F₀ bHom X₀ Y₀).bijective

/-- Inverse `k`-linear functor `D ⥤ (FreeLinear k C)ᵒᵖ` to `liftOp F₀` when `F₀.obj` is realized
by a bijection `eObj : Cᵒᵖ ≃ D` and `F₀.map` sends morphisms in `Cᵒᵖ` to `k`-bases in `D`. -/
@[expose]
def liftOpInverse (F₀ : Cᵒᵖ ⥤ D) (eObj : Cᵒᵖ ≃ D) (heObj : ∀ X, eObj X = F₀.obj X)
    (bHom : ∀ X Y : Cᵒᵖ, Module.Basis (X ⟶ Y) k (F₀.obj X ⟶ F₀.obj Y))
    (hbHom : ∀ (X Y : Cᵒᵖ) (u : X ⟶ Y), bHom X Y u = F₀.map u) :
    D ⥤ (FreeLinear k C)ᵒᵖ where
  obj A := Opposite.op (of (eObj.symm A).unop)
  map {A B} g :=
    let X : Cᵒᵖ := eObj.symm A
    let Y : Cᵒᵖ := eObj.symm B
    let g' : F₀.obj X ⟶ F₀.obj Y :=
      eqToHom (by rw [← heObj, Equiv.apply_symm_apply]) ≫ g ≫
        eqToHom (by rw [← heObj, Equiv.apply_symm_apply])
    (liftOpHomLinearEquiv F₀ bHom X Y).symm g'
  map_id A := by
    let X : Cᵒᵖ := eObj.symm A
    have hEq : eqToHom (by rw [← heObj, Equiv.apply_symm_apply] : F₀.obj X = A) ≫ 𝟙 A ≫
        eqToHom (by rw [← heObj, Equiv.apply_symm_apply] : A = F₀.obj X) = 𝟙 (F₀.obj X) := by
      simp
    dsimp only
    rw [hEq]
    apply (liftOpHomLinearEquiv F₀ bHom X X).injective
    rw [LinearEquiv.apply_symm_apply, liftOpHomLinearEquiv_apply F₀ bHom hbHom, Functor.map_id]
    rfl
  map_comp {A B C'} f g := by
    let X : Cᵒᵖ := eObj.symm A
    let Y : Cᵒᵖ := eObj.symm B
    let Z : Cᵒᵖ := eObj.symm C'
    dsimp only
    apply (liftOpHomLinearEquiv F₀ bHom X Z).injective
    rw [LinearEquiv.apply_symm_apply, liftOpHomLinearEquiv_apply F₀ bHom hbHom, Functor.map_comp,
      ← liftOpHomLinearEquiv_apply F₀ bHom hbHom, LinearEquiv.apply_symm_apply,
      ← liftOpHomLinearEquiv_apply F₀ bHom hbHom, LinearEquiv.apply_symm_apply]
    let pA : F₀.obj X = A := by rw [← heObj, Equiv.apply_symm_apply]
    let pB : F₀.obj Y = B := by rw [← heObj, Equiv.apply_symm_apply]
    let pC : C' = F₀.obj Z := by rw [← heObj, Equiv.apply_symm_apply]
    change eqToHom pA ≫ (f ≫ g) ≫ eqToHom pC =
      (eqToHom pA ≫ f ≫ eqToHom pB.symm) ≫ (eqToHom pB ≫ g ≫ eqToHom pC)
    simp only [Category.assoc]
    have hY : eqToHom pB.symm ≫ eqToHom pB = 𝟙 B := by rw [eqToHom_trans, eqToHom_refl]
    rw [← Category.assoc (eqToHom pB.symm) (eqToHom pB) (g ≫ eqToHom pC), hY, Category.id_comp]

/-- Object action of `FreeLinear.liftOpInverse`. -/
@[simp, grind =]
theorem liftOpInverse_obj (F₀ : Cᵒᵖ ⥤ D) (eObj : Cᵒᵖ ≃ D) (heObj : ∀ X, eObj X = F₀.obj X)
    (bHom : ∀ X Y : Cᵒᵖ, Module.Basis (X ⟶ Y) k (F₀.obj X ⟶ F₀.obj Y))
    (hbHom : ∀ (X Y : Cᵒᵖ) (u : X ⟶ Y), bHom X Y u = F₀.map u) (A : D) :
    (liftOpInverse (k := k) F₀ eObj heObj bHom hbHom).obj A =
      Opposite.op (of (eObj.symm A).unop) := by rfl

/-- `FreeLinear.liftOpInverse` is an additive functor. -/
instance instAdditiveLiftOpInverse (F₀ : Cᵒᵖ ⥤ D) (eObj : Cᵒᵖ ≃ D)
    (heObj : ∀ X, eObj X = F₀.obj X)
    (bHom : ∀ X Y : Cᵒᵖ, Module.Basis (X ⟶ Y) k (F₀.obj X ⟶ F₀.obj Y))
    (hbHom : ∀ (X Y : Cᵒᵖ) (u : X ⟶ Y), bHom X Y u = F₀.map u) :
    (liftOpInverse (k := k) F₀ eObj heObj bHom hbHom).Additive where
  map_add {A B f g} := by
    change (liftOpHomLinearEquiv F₀ bHom (eObj.symm A) (eObj.symm B)).symm
        (eqToHom _ ≫ (f + g) ≫ eqToHom _) =
      (liftOpHomLinearEquiv F₀ bHom (eObj.symm A) (eObj.symm B)).symm
        (eqToHom _ ≫ f ≫ eqToHom _) +
      (liftOpHomLinearEquiv F₀ bHom (eObj.symm A) (eObj.symm B)).symm
        (eqToHom _ ≫ g ≫ eqToHom _)
    simp only [Preadditive.add_comp, Preadditive.comp_add, map_add]

/-- `FreeLinear.liftOpInverse` is a `k`-linear functor. -/
instance instLinearLiftOpInverse (F₀ : Cᵒᵖ ⥤ D) (eObj : Cᵒᵖ ≃ D)
    (heObj : ∀ X, eObj X = F₀.obj X)
    (bHom : ∀ X Y : Cᵒᵖ, Module.Basis (X ⟶ Y) k (F₀.obj X ⟶ F₀.obj Y))
    (hbHom : ∀ (X Y : Cᵒᵖ) (u : X ⟶ Y), bHom X Y u = F₀.map u) :
    (liftOpInverse (k := k) F₀ eObj heObj bHom hbHom).Linear k where
  map_smul {A B} f r := by
    change (liftOpHomLinearEquiv F₀ bHom (eObj.symm A) (eObj.symm B)).symm
        (eqToHom _ ≫ (r • f) ≫ eqToHom _) =
      r • (liftOpHomLinearEquiv F₀ bHom (eObj.symm A) (eObj.symm B)).symm
        (eqToHom _ ≫ f ≫ eqToHom _)
    simp only [Linear.smul_comp, Linear.comp_smul, map_smul]

/-- Strict functor identity `liftOp F₀ ⋙ liftOpInverse F₀ ... = 𝟭 (FreeLinear k C)ᵒᵖ`. -/
theorem liftOp_comp_liftOpInverse (F₀ : Cᵒᵖ ⥤ D) (eObj : Cᵒᵖ ≃ D)
    (heObj : ∀ X, eObj X = F₀.obj X)
    (bHom : ∀ X Y : Cᵒᵖ, Module.Basis (X ⟶ Y) k (F₀.obj X ⟶ F₀.obj Y))
    (hbHom : ∀ (X Y : Cᵒᵖ) (u : X ⟶ Y), bHom X Y u = F₀.map u) :
    liftOp (k := k) F₀ ⋙ liftOpInverse (k := k) F₀ eObj heObj bHom hbHom =
      𝟭 (FreeLinear k C)ᵒᵖ := by
  have hobj : ∀ X : (FreeLinear k C)ᵒᵖ,
      (liftOp (k := k) F₀ ⋙ liftOpInverse (k := k) F₀ eObj heObj bHom hbHom).obj X = X := by
    intro X
    change Opposite.op (of (eObj.symm (F₀.obj (Opposite.op X.unop.as))).unop) = X
    rw [← heObj, Equiv.symm_apply_apply]
  refine Functor.ext hobj fun X Y f ↦ ?_
  apply (liftOp_map_bijective F₀ bHom hbHom _ _).1
  change (liftOp (k := k) F₀).map
      ((liftOpInverse (k := k) F₀ eObj heObj bHom hbHom).map ((liftOp (k := k) F₀).map f)) =
    (liftOp (k := k) F₀).map (eqToHom (hobj X) ≫ f ≫ eqToHom (hobj Y).symm)
  rw [Functor.map_comp, Functor.map_comp]
  have hinv : ∀ (Z : (FreeLinear k C)ᵒᵖ),
      (liftOp (k := k) F₀).map (eqToHom (hobj Z)) =
        eqToHom (congrArg (liftOp (k := k) F₀).obj (hobj Z)) :=
    fun Z ↦ eqToHom_map _ _
  have hinv' : ∀ (Z : (FreeLinear k C)ᵒᵖ),
      (liftOp (k := k) F₀).map (eqToHom (hobj Z).symm) =
        eqToHom (congrArg (liftOp (k := k) F₀).obj (hobj Z).symm) :=
    fun Z ↦ eqToHom_map _ _
  rw [hinv X, hinv' Y]
  change (liftOp (k := k) F₀).map
      ((liftOpHomLinearEquiv F₀ bHom _ _).symm
        (eqToHom _ ≫ (liftOp (k := k) F₀).map f ≫ eqToHom _)) =
    eqToHom _ ≫ (liftOp (k := k) F₀).map f ≫ eqToHom _
  rw [liftOp_map_liftOpHomLinearEquiv_symm F₀ bHom hbHom]
  rfl

/-- Strict functor identity `liftOpInverse F₀ ... ⋙ liftOp F₀ = 𝟭 D`. -/
theorem liftOpInverse_comp_liftOp (F₀ : Cᵒᵖ ⥤ D) (eObj : Cᵒᵖ ≃ D)
    (heObj : ∀ X, eObj X = F₀.obj X)
    (bHom : ∀ X Y : Cᵒᵖ, Module.Basis (X ⟶ Y) k (F₀.obj X ⟶ F₀.obj Y))
    (hbHom : ∀ (X Y : Cᵒᵖ) (u : X ⟶ Y), bHom X Y u = F₀.map u) :
    liftOpInverse (k := k) F₀ eObj heObj bHom hbHom ⋙ liftOp (k := k) F₀ = 𝟭 D := by
  have hobj : ∀ A : D,
      (liftOpInverse (k := k) F₀ eObj heObj bHom hbHom ⋙ liftOp (k := k) F₀).obj A = A := by
    intro A
    change F₀.obj (Opposite.op (eObj.symm A).unop) = A
    rw [Opposite.op_unop, ← heObj, Equiv.apply_symm_apply]
  refine Functor.ext hobj fun A B g ↦ ?_
  change (liftOp (k := k) F₀).map
      ((liftOpHomLinearEquiv F₀ bHom _ _).symm (eqToHom _ ≫ g ≫ eqToHom _)) =
    eqToHom (hobj A) ≫ g ≫ eqToHom (hobj B).symm
  rw [liftOp_map_liftOpHomLinearEquiv_symm F₀ bHom hbHom]
  rfl

/-- Categorical equivalence `(FreeLinear k C)ᵒᵖ ≌ D` induced by `liftOp F₀` when `F₀` is
bijective on objects and induces a `k`-basis on every morphism space. -/
def liftOpEquiv (F₀ : Cᵒᵖ ⥤ D) (eObj : Cᵒᵖ ≃ D) (heObj : ∀ X, eObj X = F₀.obj X)
    (bHom : ∀ X Y : Cᵒᵖ, Module.Basis (X ⟶ Y) k (F₀.obj X ⟶ F₀.obj Y))
    (hbHom : ∀ (X Y : Cᵒᵖ) (u : X ⟶ Y), bHom X Y u = F₀.map u) :
    (FreeLinear k C)ᵒᵖ ≌ D where
  functor := liftOp (k := k) F₀
  inverse := liftOpInverse (k := k) F₀ eObj heObj bHom hbHom
  unitIso := eqToIso (liftOp_comp_liftOpInverse F₀ eObj heObj bHom hbHom).symm
  counitIso := eqToIso (liftOpInverse_comp_liftOp F₀ eObj heObj bHom hbHom)
  functor_unitIso_comp X := by
    rw [eqToIso.hom, eqToIso.hom, eqToHom_app, eqToHom_app, eqToHom_map]
    exact eqToHom_trans _ _ |>.trans (eqToHom_refl _ _)

/-- The forward functor of `FreeLinear.liftOpEquiv` is `FreeLinear.liftOp F₀`. -/
@[simp, grind =]
theorem liftOpEquiv_functor (F₀ : Cᵒᵖ ⥤ D) (eObj : Cᵒᵖ ≃ D) (heObj : ∀ X, eObj X = F₀.obj X)
    (bHom : ∀ X Y : Cᵒᵖ, Module.Basis (X ⟶ Y) k (F₀.obj X ⟶ F₀.obj Y))
    (hbHom : ∀ (X Y : Cᵒᵖ) (u : X ⟶ Y), bHom X Y u = F₀.map u) :
    (liftOpEquiv (k := k) F₀ eObj heObj bHom hbHom).functor = liftOp (k := k) F₀ := by rfl

/-- The inverse functor of `FreeLinear.liftOpEquiv` is `FreeLinear.liftOpInverse`. -/
@[simp, grind =]
theorem liftOpEquiv_inverse (F₀ : Cᵒᵖ ⥤ D) (eObj : Cᵒᵖ ≃ D) (heObj : ∀ X, eObj X = F₀.obj X)
    (bHom : ∀ X Y : Cᵒᵖ, Module.Basis (X ⟶ Y) k (F₀.obj X ⟶ F₀.obj Y))
    (hbHom : ∀ (X Y : Cᵒᵖ) (u : X ⟶ Y), bHom X Y u = F₀.map u) :
    (liftOpEquiv (k := k) F₀ eObj heObj bHom hbHom).inverse =
      liftOpInverse (k := k) F₀ eObj heObj bHom hbHom := by rfl

/-- Forward functor `(FreeLinear.liftOpEquiv ...).functor` is additive. -/
instance instAdditiveLiftOpEquivFunctor (F₀ : Cᵒᵖ ⥤ D) (eObj : Cᵒᵖ ≃ D)
    (heObj : ∀ X, eObj X = F₀.obj X)
    (bHom : ∀ X Y : Cᵒᵖ, Module.Basis (X ⟶ Y) k (F₀.obj X ⟶ F₀.obj Y))
    (hbHom : ∀ (X Y : Cᵒᵖ) (u : X ⟶ Y), bHom X Y u = F₀.map u) :
    (liftOpEquiv (k := k) F₀ eObj heObj bHom hbHom).functor.Additive :=
  instAdditiveLiftOp F₀

/-- Forward functor `(FreeLinear.liftOpEquiv ...).functor` is `k`-linear. -/
instance instLinearLiftOpEquivFunctor (F₀ : Cᵒᵖ ⥤ D) (eObj : Cᵒᵖ ≃ D)
    (heObj : ∀ X, eObj X = F₀.obj X)
    (bHom : ∀ X Y : Cᵒᵖ, Module.Basis (X ⟶ Y) k (F₀.obj X ⟶ F₀.obj Y))
    (hbHom : ∀ (X Y : Cᵒᵖ) (u : X ⟶ Y), bHom X Y u = F₀.map u) :
    (liftOpEquiv (k := k) F₀ eObj heObj bHom hbHom).functor.Linear k :=
  instLinearLiftOp F₀

/-- Inverse functor `(FreeLinear.liftOpEquiv ...).inverse` is additive. -/
instance instAdditiveLiftOpEquivInverse (F₀ : Cᵒᵖ ⥤ D) (eObj : Cᵒᵖ ≃ D)
    (heObj : ∀ X, eObj X = F₀.obj X)
    (bHom : ∀ X Y : Cᵒᵖ, Module.Basis (X ⟶ Y) k (F₀.obj X ⟶ F₀.obj Y))
    (hbHom : ∀ (X Y : Cᵒᵖ) (u : X ⟶ Y), bHom X Y u = F₀.map u) :
    (liftOpEquiv (k := k) F₀ eObj heObj bHom hbHom).inverse.Additive :=
  instAdditiveLiftOpInverse F₀ eObj heObj bHom hbHom

/-- Inverse functor `(FreeLinear.liftOpEquiv ...).inverse` is `k`-linear. -/
instance instLinearLiftOpEquivInverse (F₀ : Cᵒᵖ ⥤ D) (eObj : Cᵒᵖ ≃ D)
    (heObj : ∀ X, eObj X = F₀.obj X)
    (bHom : ∀ X Y : Cᵒᵖ, Module.Basis (X ⟶ Y) k (F₀.obj X ⟶ F₀.obj Y))
    (hbHom : ∀ (X Y : Cᵒᵖ) (u : X ⟶ Y), bHom X Y u = F₀.map u) :
    (liftOpEquiv (k := k) F₀ eObj heObj bHom hbHom).inverse.Linear k :=
  instLinearLiftOpInverse F₀ eObj heObj bHom hbHom

end CategoryTheory.FreeLinear
