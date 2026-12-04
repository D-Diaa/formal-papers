module

public import PaperLib.CategoryTheory.ModularTensorExtension.DyslecticRibbon
public import TauCeti.CategoryTheory.Simple.Endomorphism
public import TauCeti.CategoryTheory.Semisimple.Finrank

/-!
# Classification of Simple Dyslectic Modules over an Order-$2$ Boson Algebra

Classifies the simple objects of the dyslectic (local) module category `LocalMod (𝟙_ C ⊞ X_b)`
associated with an order-$2$ boson `b` in a modular realization `C` of a modular fusion ring `M`
(in the positive pivotal-twist branch `pivotalTwist h b = 1`), establishing:

- simplicity and finite-dimensionality of `End (𝟙_ (LocalMod A))`, together with exact scalar
  readout formulas for quantum dimensions and free-module Hopf links in `LocalMod A`;
- equivalence between locality of an `A`-module and trivial double braiding with the boson `X_b`;
- simplicity of free modules `F(X_u)` for free-orbit labels `u ∈ orb`;
- splitting `F(X_x) ≅ M_{x, false} ⊞ M_{x, true}` into two non-isomorphic simple local modules
  for every fixed point `x ∈ fix`;
- the canonical bijection `coreEquiv : ModularFusionRing.DyslecticCore orb fix ≃ SimpleClasses
  (LocalMod A)` matching the tensor unit, condensed quantum dimensions, and inherited ribbon twists.
-/

@[expose] public section

universe v u

namespace CategoryTheory

namespace DyslecticCondensation

open Category MonoidalCategory BraidedCategory Limits MonObj
  PaperLib.CategoryTheory.DyslecticCondensation
open scoped MonObj ModObj CategoryTheory.DyslecticCondensation
  PaperLib.CategoryTheory.DyslecticCondensation

/-! ### Boson Algebra Predicate and Biproduct-Tensor Helpers -/

section BosonAlgebraPredicate

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [BraidedCategory C] [HasBinaryBiproducts C]

/-- Predicate recording that the monoid and special Frobenius algebra instances on `𝟙_ C ⊞ B`
agree with the canonical order-$2$ boson algebra associated with `m : B ⊗ B ≅ 𝟙_ C`. -/
structure IsBosonAlgebra {B : C} [MonObj (𝟙_ C ⊞ B)] [IsCommMonObj (𝟙_ C ⊞ B)]
    [SpecialFrobeniusAlgebra (𝟙_ C ⊞ B)] (m : B ⊗ B ≅ 𝟙_ C) : Prop where
  /-- The monoid unit is the first biproduct inclusion `biprod.inl`. -/
  one_eq : η[𝟙_ C ⊞ B] = biprod.inl
  /-- The monoid multiplication is `bosonMul m`. -/
  mul_eq : μ[𝟙_ C ⊞ B] = bosonMul m
  /-- The Frobenius counit is the first biproduct projection `biprod.fst`. -/
  counit_eq : SpecialFrobeniusAlgebra.counit (A := 𝟙_ C ⊞ B) = biprod.fst
  /-- The Frobenius specialness isomorphism is `2 • 𝟙 (𝟙_ C)`. -/
  specialIso_eq : (SpecialFrobeniusAlgebra.specialIso (A := 𝟙_ C ⊞ B)).hom = (2 : ℂ) • 𝟙 (𝟙_ C)

omit [Linear ℂ C] [MonoidalLinear ℂ C] [BraidedCategory C] in
/-- Distributivity isomorphism `(U ⊞ V) ⊗ X ≅ (U ⊗ X) ⊞ (V ⊗ X)` in a monoidal preadditive
category. -/
noncomputable def biprodTensorRightIso (U V X : C) :
    (U ⊞ V) ⊗ X ≅ (U ⊗ X) ⊞ (V ⊗ X) where
  hom := biprod.lift (biprod.fst ▷ X) (biprod.snd ▷ X)
  inv := biprod.desc (biprod.inl ▷ X) (biprod.inr ▷ X)
  hom_inv_id := by
    rw [biprod.lift_desc, ← comp_whiskerRight, ← comp_whiskerRight,
      ← MonoidalPreadditive.add_whiskerRight, biprod.total, id_whiskerRight]
  inv_hom_id := by
    apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp [← comp_whiskerRight]

omit [Linear ℂ C] [MonoidalLinear ℂ C] [BraidedCategory C] in
/-- Canonical decomposition `(𝟙_ C ⊞ B) ⊗ X ≅ X ⊞ (B ⊗ X)`. -/
noncomputable def bosonAlgTensorIso (B X : C) : (𝟙_ C ⊞ B) ⊗ X ≅ X ⊞ (B ⊗ X) :=
  biprodTensorRightIso (𝟙_ C) B X ≪≫ biprod.mapIso (λ_ X) (Iso.refl (B ⊗ X))

omit [Linear ℂ C] [MonoidalLinear ℂ C] [BraidedCategory C] in
/-- Extensionality for morphisms out of `(𝟙_ C ⊞ B) ⊗ X`: it suffices to test on the `𝟙_ C` and
`B` summands. -/
theorem bosonAlg_whiskerRight_ext {B X Y : C} {f g : (𝟙_ C ⊞ B) ⊗ X ⟶ Y}
    (h1 : biprod.inl ▷ X ≫ f = biprod.inl ▷ X ≫ g)
    (h2 : biprod.inr ▷ X ≫ f = biprod.inr ▷ X ≫ g) : f = g := by
  have htot : (biprod.fst ≫ biprod.inl) ▷ X + (biprod.snd ≫ biprod.inr) ▷ X =
      𝟙 ((𝟙_ C ⊞ B) ⊗ X) := by
    rw [← MonoidalPreadditive.add_whiskerRight, biprod.total, id_whiskerRight]
  calc f = 𝟙 ((𝟙_ C ⊞ B) ⊗ X) ≫ f := (Category.id_comp _).symm
    _ = ((biprod.fst ≫ biprod.inl) ▷ X + (biprod.snd ≫ biprod.inr) ▷ X) ≫ f := by rw [htot]
    _ = biprod.fst ▷ X ≫ biprod.inl ▷ X ≫ f + biprod.snd ▷ X ≫ biprod.inr ▷ X ≫ f := by
      simp [Preadditive.add_comp, comp_whiskerRight, Category.assoc]
    _ = biprod.fst ▷ X ≫ biprod.inl ▷ X ≫ g + biprod.snd ▷ X ≫ biprod.inr ▷ X ≫ g := by
      rw [h1, h2]
    _ = ((biprod.fst ≫ biprod.inl) ▷ X + (biprod.snd ≫ biprod.inr) ▷ X) ≫ g := by
      simp [Preadditive.add_comp, comp_whiskerRight, Category.assoc]
    _ = g := by rw [htot, Category.id_comp]

omit [Linear ℂ C] [MonoidalLinear ℂ C] [BraidedCategory C] in
/-- Extensionality for morphisms out of `((𝟙_ C ⊞ B) ⊗ (𝟙_ C ⊞ B)) ⊗ X`: it suffices to test on
the four tensor summands `(inl, inl)`, `(inl, inr)`, `(inr, inl)`, and `(inr, inr)`. -/
theorem bosonAlg_tensor_whiskerRight_ext {B X Y : C}
    {f g : ((𝟙_ C ⊞ B) ⊗ (𝟙_ C ⊞ B)) ⊗ X ⟶ Y}
    (h11 : (biprod.inl ⊗ₘ biprod.inl) ▷ X ≫ f = (biprod.inl ⊗ₘ biprod.inl) ▷ X ≫ g)
    (h12 : (biprod.inl ⊗ₘ biprod.inr) ▷ X ≫ f = (biprod.inl ⊗ₘ biprod.inr) ▷ X ≫ g)
    (h21 : (biprod.inr ⊗ₘ biprod.inl) ▷ X ≫ f = (biprod.inr ⊗ₘ biprod.inl) ▷ X ≫ g)
    (h22 : (biprod.inr ⊗ₘ biprod.inr) ▷ X ≫ f = (biprod.inr ⊗ₘ biprod.inr) ▷ X ≫ g) :
    f = g := by
  let A := 𝟙_ C ⊞ B
  let p₁ : A ⟶ A := biprod.fst ≫ biprod.inl
  let p₂ : A ⟶ A := biprod.snd ≫ biprod.inr
  have hA : 𝟙 A = p₁ + p₂ := biprod.total.symm
  have hAA : 𝟙 (A ⊗ A) =
      (biprod.fst ⊗ₘ biprod.fst) ≫ (biprod.inl ⊗ₘ biprod.inl) +
      (biprod.fst ⊗ₘ biprod.snd) ≫ (biprod.inl ⊗ₘ biprod.inr) +
      (biprod.snd ⊗ₘ biprod.fst) ≫ (biprod.inr ⊗ₘ biprod.inl) +
      (biprod.snd ⊗ₘ biprod.snd) ≫ (biprod.inr ⊗ₘ biprod.inr) := by
    have h1 : 𝟙 (A ⊗ A) = (p₁ + p₂) ▷ A ≫ A ◁ (p₁ + p₂) := by
      rw [← hA, id_whiskerRight, whiskerLeft_id, Category.id_comp]
    rw [h1, MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]
    simp only [p₁, p₂, ← MonoidalCategory.tensorHom_def, ← tensorHom_comp_tensorHom, add_assoc]
  have hid : 𝟙 ((A ⊗ A) ⊗ X) =
      ((biprod.fst ⊗ₘ biprod.fst) ≫ (biprod.inl ⊗ₘ biprod.inl)) ▷ X +
      ((biprod.fst ⊗ₘ biprod.snd) ≫ (biprod.inl ⊗ₘ biprod.inr)) ▷ X +
      ((biprod.snd ⊗ₘ biprod.fst) ≫ (biprod.inr ⊗ₘ biprod.inl)) ▷ X +
      ((biprod.snd ⊗ₘ biprod.snd) ≫ (biprod.inr ⊗ₘ biprod.inr)) ▷ X := by
    rw [← id_whiskerRight, hAA]
    simp only [MonoidalPreadditive.add_whiskerRight, add_assoc]
  calc f = 𝟙 ((A ⊗ A) ⊗ X) ≫ f := (Category.id_comp _).symm
    _ = ((biprod.fst ⊗ₘ biprod.fst) ▷ X ≫ (biprod.inl ⊗ₘ biprod.inl) ▷ X ≫ f) +
        ((biprod.fst ⊗ₘ biprod.snd) ▷ X ≫ (biprod.inl ⊗ₘ biprod.inr) ▷ X ≫ f) +
        ((biprod.snd ⊗ₘ biprod.fst) ▷ X ≫ (biprod.inr ⊗ₘ biprod.inl) ▷ X ≫ f) +
        ((biprod.snd ⊗ₘ biprod.snd) ▷ X ≫ (biprod.inr ⊗ₘ biprod.inr) ▷ X ≫ f) := by
      rw [hid]; simp only [Preadditive.add_comp, comp_whiskerRight, Category.assoc]
    _ = ((biprod.fst ⊗ₘ biprod.fst) ▷ X ≫ (biprod.inl ⊗ₘ biprod.inl) ▷ X ≫ g) +
        ((biprod.fst ⊗ₘ biprod.snd) ▷ X ≫ (biprod.inl ⊗ₘ biprod.inr) ▷ X ≫ g) +
        ((biprod.snd ⊗ₘ biprod.fst) ▷ X ≫ (biprod.inr ⊗ₘ biprod.inl) ▷ X ≫ g) +
        ((biprod.snd ⊗ₘ biprod.snd) ▷ X ≫ (biprod.inr ⊗ₘ biprod.inr) ▷ X ≫ g) := by
      rw [h11, h12, h21, h22]
    _ = 𝟙 ((A ⊗ A) ⊗ X) ≫ g := by
      rw [hid]; simp only [Preadditive.add_comp, comp_whiskerRight, Category.assoc]
    _ = g := Category.id_comp _

omit [MonoidalLinear ℂ C] in
/-- Associativity of the boson multiplication isomorphism `m : B ⊗ B ≅ 𝟙_ C` extracted from
`MonObj.mul_assoc` on `𝟙_ C ⊞ B`. -/
theorem IsBosonAlgebra.mul_assoc_boson {B : C} [MonObj (𝟙_ C ⊞ B)] [IsCommMonObj (𝟙_ C ⊞ B)]
    [SpecialFrobeniusAlgebra (𝟙_ C ⊞ B)] {m : B ⊗ B ≅ 𝟙_ C} (hA : IsBosonAlgebra m) :
    m.hom ▷ B ≫ (λ_ B).hom = (α_ B B B).hom ≫ B ◁ m.hom ≫ (ρ_ B).hom := by
  have hassoc := MonObj.mul_assoc (X := 𝟙_ C ⊞ B)
  have h1 := congrArg (fun f ↦
    ((biprod.inr ⊗ₘ biprod.inr) ⊗ₘ biprod.inr) ≫ f ≫ biprod.snd) hassoc
  rw [hA.mul_eq] at h1
  have hlhs : ((biprod.inr ⊗ₘ biprod.inr) ⊗ₘ biprod.inr) ≫
      bosonMul m ▷ (𝟙_ C ⊞ B) ≫ bosonMul m ≫ biprod.snd =
      m.hom ▷ B ≫ (λ_ B).hom := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, whisker_exchange_assoc,
      ← comp_whiskerRight_assoc, inr_inr_bosonMul, comp_whiskerRight_assoc,
      ← MonoidalCategory.tensorHom_def_assoc, inl_inr_bosonMul_assoc, biprod.inr_snd,
      Category.comp_id]
  have hrhs : ((biprod.inr ⊗ₘ biprod.inr) ⊗ₘ biprod.inr) ≫
      (α_ (𝟙_ C ⊞ B) (𝟙_ C ⊞ B) (𝟙_ C ⊞ B)).hom ≫ (𝟙_ C ⊞ B) ◁ bosonMul m ≫
      bosonMul m ≫ biprod.snd =
      (α_ B B B).hom ≫ B ◁ m.hom ≫ (ρ_ B).hom := by
    rw [associator_naturality_assoc, tensorHom_def', Category.assoc, ← whisker_exchange_assoc,
      ← whiskerLeft_comp_assoc, inr_inr_bosonMul, whiskerLeft_comp_assoc,
      ← tensorHom_def'_assoc, inr_inl_bosonMul_assoc, biprod.inr_snd, Category.comp_id]
  simpa only [Category.assoc, hlhs, hrhs] using h1

end BosonAlgebraPredicate

/-! ### Twists, Unit Simplicity, and Scalar Readout in `LocalMod A` -/

section Classification

variable {I : Type*} [Fintype I] [DecidableEq I] {M : ModularFusionRing I}
  {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C]
  [TauCeti.SphericalCategory C] [TauCeti.BalancedCategory C] [TauCeti.RibbonCategory C]
  [Simple (𝟙_ C)] [FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)]
  {e : I ≃ TauCeti.SimpleClasses C}

/-- In the positive pivotal-twist branch, `pivTwist (𝟙_ C ⊞ (e b).repr) = 𝟙 _`. -/
theorem pivTwist_bosonAlg (h : IsModularRealization M C e) {b : I}
    (hθ'b : pivotalTwist h b = 1) :
    pivTwist (𝟙_ C ⊞ (e b).repr) = 𝟙 (𝟙_ C ⊞ (e b).repr) := by
  apply biprod.hom_ext'
  · rw [← pivTwist_naturality biprod.inl, pivTwist_unit, Category.id_comp, Category.comp_id]
  · rw [← pivTwist_naturality biprod.inr, pivotalTwist_smul_id h b, hθ'b, one_smul,
      Category.id_comp, Category.comp_id]

/-- For an order-$2$ boson `b`, the ambient ribbon twist is trivial on `𝟙_ C ⊞ (e b).repr`. -/
theorem twist_bosonAlg (h : IsModularRealization M C e) {b : I} (hb : M.IsOrderTwoBoson b) :
    TauCeti.BalancedCategory.twist.hom.app (𝟙_ C ⊞ (e b).repr) = 𝟙 (𝟙_ C ⊞ (e b).repr) := by
  apply biprod.hom_ext'
  · have hn := TauCeti.BalancedCategory.twist.hom.naturality
      (biprod.inl : 𝟙_ C ⟶ 𝟙_ C ⊞ (e b).repr)
    dsimp only [Functor.id_obj, Functor.id_map] at hn
    rw [TauCeti.BalancedCategory.twist_hom_app_unit, Category.id_comp] at hn
    rw [hn, Category.comp_id]
  · have hn := TauCeti.BalancedCategory.twist.hom.naturality
      (biprod.inr : (e b).repr ⟶ 𝟙_ C ⊞ (e b).repr)
    dsimp only [Functor.id_obj, Functor.id_map] at hn
    rw [h.map_twist b, hb.2.2.2, one_smul, Category.id_comp] at hn
    rw [hn, Category.comp_id]

/-- There is no nonzero morphism `𝟙_ C ⟶ (e b).repr` since `b ≠ M.unit`. -/
theorem hom_unit_boson_eq_zero (h : IsModularRealization M C e) {b : I}
    (hb : M.IsOrderTwoBoson b) (f : 𝟙_ C ⟶ (e b).repr) : f = 0 := by
  by_contra hf
  have _ : IsIso f := isIso_of_hom_simple hf
  have hcl : TauCeti.SimpleClasses.classOf (𝟙_ C) = TauCeti.SimpleClasses.classOf (e b).repr :=
    (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨asIso f⟩
  rw [← h.map_unit, TauCeti.SimpleClasses.classOf_repr] at hcl
  exact hb.1 (e.injective hcl).symm

section WithAlgebra

variable (h : IsModularRealization M C e) {b : I} (hb : M.IsOrderTwoBoson b)
  [MonObj (𝟙_ C ⊞ (e b).repr)] [IsCommMonObj (𝟙_ C ⊞ (e b).repr)]
  [SpecialFrobeniusAlgebra (𝟙_ C ⊞ (e b).repr)]
  {m : (e b).repr ⊗ (e b).repr ≅ 𝟙_ C} (hA : IsBosonAlgebra m)

include h hb hA

/-- Every endomorphism of the tensor unit `𝟙_ (LocalMod A)` is a scalar multiple of the identity,
with scalar read off by `η[A] ≫ g.hom.hom ≫ ε_A`. -/
theorem localUnit_end_eq_smul_id
    (g : 𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)) ⟶ 𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr))) :
    g = TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C)
          (End.of (η[𝟙_ C ⊞ (e b).repr] ≫ g.hom.hom ≫
            SpecialFrobeniusAlgebra.counit (A := 𝟙_ C ⊞ (e b).repr))) •
        𝟙 (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr))) := by
  let A := 𝟙_ C ⊞ (e b).repr
  let gh : A ⟶ A := g.hom.hom
  let g₀ : 𝟙_ C ⟶ 𝟙_ C := η[A] ≫ gh ≫ SpecialFrobeniusAlgebra.counit (A := A)
  let c : ℂ := TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of g₀)
  have hg₀ : g₀ = c • 𝟙 (𝟙_ C) :=
    (TauCeti.endAlgEquivOfSimple_smul_id (k := ℂ) (End.of g₀)).symm
  have hsnd : η[A] ≫ gh ≫ biprod.snd = 0 := hom_unit_boson_eq_zero h hb _
  have hηg : η[A] ≫ gh = c • η[A] := by
    calc η[A] ≫ gh
        = η[A] ≫ gh ≫ 𝟙 A := by rw [Category.comp_id]
      _ = η[A] ≫ gh ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
          rw [biprod.total]
      _ = (η[A] ≫ gh ≫ biprod.fst) ≫ biprod.inl + (η[A] ≫ gh ≫ biprod.snd) ≫ biprod.inr := by
          simp only [Preadditive.comp_add, Category.assoc]
      _ = g₀ ≫ η[A] := by
          rw [hsnd, zero_comp, add_zero, ← hA.counit_eq, ← hA.one_eq]
      _ = c • η[A] := by rw [hg₀, Linear.smul_comp, Category.id_comp]
  apply ObjectProperty.hom_ext
  apply Mod.hom_ext
  have hsmul : μ[A] ≫ gh = A ◁ gh ≫ μ[A] := g.hom.isModHom.smul_hom
  change gh = c • 𝟙 A
  calc gh
      = (ρ_ A).inv ≫ A ◁ η[A] ≫ μ[A] ≫ gh := by
        rw [MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
    _ = (ρ_ A).inv ≫ A ◁ η[A] ≫ A ◁ gh ≫ μ[A] := by rw [hsmul]
    _ = (ρ_ A).inv ≫ A ◁ (η[A] ≫ gh) ≫ μ[A] := by rw [← whiskerLeft_comp_assoc]
    _ = (ρ_ A).inv ≫ A ◁ (c • η[A]) ≫ μ[A] := by rw [hηg]
    _ = c • ((ρ_ A).inv ≫ A ◁ η[A] ≫ μ[A]) := by
        rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
    _ = c • 𝟙 A := by rw [MonObj.mul_one, Iso.inv_hom_id]

/-- The tensor unit `𝟙_ (LocalMod A)` is a simple object of `LocalMod A`. -/
theorem simple_localUnit : Simple (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr))) := by
  let A := 𝟙_ C ⊞ (e b).repr
  let U := 𝟙_ (LocalMod A)
  have hne : (1 : End U) ≠ 0 := by
    intro h0
    have h0' : (𝟙 U : U ⟶ U) = 0 := congrArg End.asHom h0
    have h1 : η[A] ≫ (𝟙 U : U ⟶ U).hom.hom ≫ biprod.fst = 0 := by
      rw [h0']; change η[A] ≫ (0 : A ⟶ A) ≫ biprod.fst = 0; simp
    have h2 : η[A] ≫ (𝟙 U : U ⟶ U).hom.hom ≫ biprod.fst = 𝟙 (𝟙_ C) := by
      change η[A] ≫ 𝟙 A ≫ biprod.fst = 𝟙 (𝟙_ C)
      rw [Category.id_comp, hA.one_eq, biprod.inl_fst]
    exact CategoryTheory.id_ne_zero (𝟙_ C) (h2.symm.trans h1)
  have _ : Nontrivial (End U) := ⟨⟨1, 0, hne⟩⟩
  refine CategoryTheory.simple_of_nontrivial_end_of_isUnit U fun f hf ↦ ?_
  let c : ℂ := TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C)
    (End.of (η[A] ≫ f.asHom.hom.hom ≫ SpecialFrobeniusAlgebra.counit (A := A)))
  have hfc : f.asHom = c • 𝟙 U := localUnit_end_eq_smul_id h hb hA f.asHom
  have hc : c ≠ 0 := by
    intro h0
    apply hf; apply End.ext
    rw [hfc, h0, zero_smul]; rfl
  refine ⟨⟨f, End.of (c⁻¹ • 𝟙 U), ?_, ?_⟩, rfl⟩
  · apply End.ext
    change (c⁻¹ • 𝟙 U) ≫ f.asHom = 𝟙 U
    rw [hfc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  · apply End.ext
    change f.asHom ≫ (c⁻¹ • 𝟙 U) = 𝟙 U
    rw [hfc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      mul_inv_cancel₀ hc, one_smul]

/-- The endomorphism space of `𝟙_ (LocalMod A)` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_localUnit_end :
    FiniteDimensional ℂ
      (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)) ⟶ 𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr))) := by
  let U := 𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr))
  let φ : ℂ →ₗ[ℂ] (U ⟶ U) :=
    { toFun := fun c ↦ c • 𝟙 U
      map_add' := fun x y ↦ add_smul x y _
      map_smul' := fun r x ↦ by simp [smul_smul] }
  exact Module.Finite.of_surjective φ fun g ↦ ⟨_, (localUnit_end_eq_smul_id h hb hA g).symm⟩

/-- Reading off the scalar of an endomorphism of `𝟙_ (LocalMod A)` via `endAlgEquivOfSimple`
agrees with composing with `η[A]` and `SpecialFrobeniusAlgebra.counit` in `C`. -/
theorem endAlgEquivOfSimple_localUnit
    [Simple (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))]
    [FiniteDimensional ℂ
      (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)) ⟶ 𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))]
    (g : 𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)) ⟶ 𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr))) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr))) (End.of g) =
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C)
        (End.of (η[𝟙_ C ⊞ (e b).repr] ≫ g.hom.hom ≫
          SpecialFrobeniusAlgebra.counit (A := 𝟙_ C ⊞ (e b).repr))) := by
  set c : ℂ := TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C)
    (End.of (η[𝟙_ C ⊞ (e b).repr] ≫ g.hom.hom ≫
      SpecialFrobeniusAlgebra.counit (A := 𝟙_ C ⊞ (e b).repr)))
  have hgc : g = c • 𝟙 (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr))) :=
    localUnit_end_eq_smul_id h hb hA g
  rw [hgc, End.of_smul, map_smul, End.of_id, map_one, smul_eq_mul, _root_.mul_one]

/-- Scalar quantum dimension formula in `LocalMod A`: `d_{LocalMod A}(N) = d_C(N.X) / 2`. -/
theorem localQDim_eq
    [Fact (pivTwist (𝟙_ C ⊞ (e b).repr) = 𝟙 (𝟙_ C ⊞ (e b).repr))]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)]
    [Simple (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))]
    [FiniteDimensional ℂ
      (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)) ⟶ 𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))]
    (N : LocalMod (𝟙_ C ⊞ (e b).repr)) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))
        (End.of (TauCeti.quantumDim N)) =
      (1 / 2 : ℂ) * TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C)
        (End.of (TauCeti.quantumDim N.obj.X)) := by
  rw [endAlgEquivOfSimple_localUnit h hb hA,
    unit_comp_localQuantumDim_comp_counit_smul (Units.mk0 (2 : ℂ) two_ne_zero) hA.specialIso_eq,
    End.of_smul, map_smul, smul_eq_mul]; norm_num

/-- Scalar Hopf-link formula between a local module `N` and a local free module `F(Y)`:
`S_{LocalMod A}(N, F(Y)) = S_C(N.X, Y) / 2`. -/
theorem localHopfLink_freeMod_eq
    [Fact (pivTwist (𝟙_ C ⊞ (e b).repr) = 𝟙 (𝟙_ C ⊞ (e b).repr))]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)]
    [Simple (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))]
    [FiniteDimensional ℂ
      (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)) ⟶ 𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))]
    (N : LocalMod (𝟙_ C ⊞ (e b).repr)) (Y : C)
    (hFY : isLocal (𝟙_ C ⊞ (e b).repr) ((TauCeti.freeMod (𝟙_ C ⊞ (e b).repr)).obj Y)) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))
        (End.of (hopfLink N ⟨(TauCeti.freeMod (𝟙_ C ⊞ (e b).repr)).obj Y, hFY⟩)) =
      (1 / 2 : ℂ) * TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C)
        (End.of (hopfLink N.obj.X Y)) := by
  rw [endAlgEquivOfSimple_localUnit h hb hA,
    unit_comp_hopfLink_freeMod_comp_counit_smul (Units.mk0 (2 : ℂ) two_ne_zero)
      hA.specialIso_eq,
    End.of_smul, map_smul, smul_eq_mul]; norm_num

end WithAlgebra

/-! ### Boson Action on Modules and Locality Characterization -/

/-- The restricted `B`-action `B ⊗ N.X ⟶ N.X` on a `(𝟙_ C ⊞ B)`-module `N`. -/
noncomputable def bosonAct {B : C} [MonObj (𝟙_ C ⊞ B)] (N : Mod C (𝟙_ C ⊞ B)) :
    B ⊗ N.X ⟶ N.X :=
  biprod.inr ▷ N.X ≫ γ[𝟙_ C ⊞ B, N.X]

omit [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalLinear ℂ C] [RigidCategory C]
  [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C] [TauCeti.BalancedCategory C]
  [TauCeti.RibbonCategory C] [Simple (𝟙_ C)] [FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)] in
/-- Iterated `B`-action on a `(𝟙_ C ⊞ B)`-module agrees with `m.hom ▷ N.X ≫ (λ_ N.X).hom`. -/
theorem bosonAct_assoc {B : C} [MonObj (𝟙_ C ⊞ B)] [IsCommMonObj (𝟙_ C ⊞ B)]
    [SpecialFrobeniusAlgebra (𝟙_ C ⊞ B)] {m : B ⊗ B ≅ 𝟙_ C} (hA : IsBosonAlgebra m)
    (N : Mod C (𝟙_ C ⊞ B)) :
    (α_ B B N.X).hom ≫ B ◁ bosonAct N ≫ bosonAct N = m.hom ▷ N.X ≫ (λ_ N.X).hom := by
  let A := 𝟙_ C ⊞ B
  have hmul : μ[A] ▷ N.X ≫ γ[A, N.X] = (α_ A A N.X).hom ≫ A ◁ γ[A, N.X] ≫ γ[A, N.X] :=
    ModObj.mul_smul_self A N.X
  have hpre := congrArg ((biprod.inr ⊗ₘ biprod.inr) ▷ N.X ≫ ·) hmul
  have hlhs : (biprod.inr ⊗ₘ biprod.inr) ▷ N.X ≫ μ[A] ▷ N.X ≫ γ[A, N.X] =
      m.hom ▷ N.X ≫ (λ_ N.X).hom := by
    rw [← comp_whiskerRight_assoc, hA.mul_eq, inr_inr_bosonMul, comp_whiskerRight_assoc,
      ← hA.one_eq, ModObj.one_smul_self]
  have hrhs : (biprod.inr ⊗ₘ biprod.inr) ▷ N.X ≫
      (α_ A A N.X).hom ≫ A ◁ γ[A, N.X] ≫ γ[A, N.X] =
      (α_ B B N.X).hom ≫ B ◁ bosonAct N ≫ bosonAct N := by
    rw [MonoidalCategory.tensorHom_def, comp_whiskerRight_assoc,
      associator_naturality_middle_assoc, associator_naturality_left_assoc,
      ← whiskerLeft_comp_assoc, ← whisker_exchange_assoc]
    rfl
  exact hrhs.symm.trans (hpre.symm.trans hlhs)

/-- Every `(𝟙_ C ⊞ B)`-module carries a canonical isomorphism `B ⊗ N.X ≅ N.X`. -/
noncomputable def bosonActIso {B : C} [MonObj (𝟙_ C ⊞ B)] [IsCommMonObj (𝟙_ C ⊞ B)]
    [SpecialFrobeniusAlgebra (𝟙_ C ⊞ B)] {m : B ⊗ B ≅ 𝟙_ C} (hA : IsBosonAlgebra m)
    (N : Mod C (𝟙_ C ⊞ B)) : B ⊗ N.X ≅ N.X where
  hom := bosonAct N
  inv := (λ_ N.X).inv ≫ m.inv ▷ N.X ≫ (α_ B B N.X).hom ≫ B ◁ bosonAct N
  inv_hom_id := by
    simp only [Category.assoc]
    rw [bosonAct_assoc hA N, ← comp_whiskerRight_assoc, m.inv_hom_id, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id]
  hom_inv_id := by
    have hassoc : m.hom ▷ B ≫ (λ_ B).hom = (α_ B B B).hom ≫ B ◁ m.hom ≫ (ρ_ B).hom :=
      hA.mul_assoc_boson
    have hinv_m : m.inv ▷ B ≫ (α_ B B B).hom ≫ B ◁ m.hom ≫ (ρ_ B).hom = (λ_ B).hom := by
      rw [← hassoc, ← comp_whiskerRight_assoc, m.inv_hom_id, id_whiskerRight, Category.id_comp]
    have hstep : bosonAct N ≫ (λ_ N.X).inv ≫ m.inv ▷ N.X ≫ (α_ B B N.X).hom ≫
        B ◁ bosonAct N =
        (λ_ (B ⊗ N.X)).inv ≫ m.inv ▷ (B ⊗ N.X) ≫ (α_ B B (B ⊗ N.X)).hom ≫
          B ◁ (B ◁ bosonAct N ≫ bosonAct N) := by
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
        associator_naturality_right_assoc, whiskerLeft_comp]
    rw [hstep]
    have hba : B ◁ bosonAct N ≫ bosonAct N =
        (α_ B B N.X).inv ≫ m.hom ▷ N.X ≫ (λ_ N.X).hom := by
      rw [← bosonAct_assoc hA N, Iso.inv_hom_id_assoc]
    rw [hba, whiskerLeft_comp, whiskerLeft_comp]
    have hcoh1 : (λ_ (B ⊗ N.X)).inv ≫ m.inv ▷ (B ⊗ N.X) ≫ (α_ B B (B ⊗ N.X)).hom ≫
        B ◁ (α_ B B N.X).inv =
        ((λ_ B).inv ≫ m.inv ▷ B ≫ (α_ B B B).hom) ▷ N.X ≫ (α_ B (B ⊗ B) N.X).hom := by
      have h1 : (λ_ (B ⊗ N.X)).inv = (λ_ B).inv ▷ N.X ≫ (α_ (𝟙_ C) B N.X).hom := by monoidal
      rw [h1, Category.assoc, ← associator_naturality_left_assoc]
      simp only [comp_whiskerRight, Category.assoc]
      congr 2
      monoidal
    have hcoh2 : (α_ B (B ⊗ B) N.X).hom ≫ B ◁ (m.hom ▷ N.X) ≫ B ◁ (λ_ N.X).hom =
        (B ◁ m.hom) ▷ N.X ≫ (ρ_ B).hom ▷ N.X := by
      rw [← associator_naturality_middle_assoc]
      congr 1
      monoidal
    rw [reassoc_of% hcoh1, hcoh2, ← comp_whiskerRight, ← comp_whiskerRight, Category.assoc,
      Category.assoc, hinv_m, Iso.inv_hom_id, id_whiskerRight]

/-- Fusion with the boson object `B = (e b).repr` shifts simple objects by `hb.act`. -/
theorem boson_tensor_simple_iso (h : IsModularRealization M C e) {b : I}
    (hb : M.IsOrderTwoBoson b) (i : I) :
    Nonempty ((e b).repr ⊗ (e i).repr ≅ (e (hb.act i)).repr) :=
  iso_of_simpleMultiplicities_single e ((e b).repr ⊗ (e i).repr) (hb.act i) fun j ↦ by
    rw [h.map_fusion b i j, hb.fusion_boson_eq i j]

/-- Tensoring any object `X : C` on the left by `B = (e b).repr` permutes its simple
multiplicities by `hb.act`. -/
theorem simpleMultiplicities_boson_tensor (h : IsModularRealization M C e) {b : I}
    (hb : M.IsOrderTwoBoson b) (X : C) (i : I) :
    TauCeti.simpleMultiplicities ((e b).repr ⊗ X) (e i) =
      TauCeti.simpleMultiplicities X (e (hb.act i)) := by
  classical
  let B := (e b).repr
  obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let _ := hι; let _ := hf; let _ := hbf
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  let g : ι → C := fun a ↦ B ⊗ f a
  have hg_iso (a : ι) :
      Nonempty (g a ≅ (e (hb.act (e.symm (TauCeti.SimpleClasses.classOf (f a))))).repr) := by
    let j := e.symm (TauCeti.SimpleClasses.classOf (f a))
    have hfa : f a ≅ (e j).repr := by
      simpa [j] using (TauCeti.SimpleClasses.classOfReprIso (f a)).symm
    obtain ⟨hbi⟩ := boson_tensor_simple_iso h hb j
    exact ⟨whiskerLeftIso B hfa ≪≫ hbi⟩
  have hg_simple : ∀ a : ι, Simple (g a) := fun a ↦ Simple.of_iso (hg_iso a).some
  let dB : B ⊗ X ≅ ⨁ g :=
    whiskerLeftIso B d ≪≫ Functor.mapBiproduct (tensorLeft B) f
  rw [TauCeti.simpleMultiplicities_apply_eq_card g dB (e i),
    TauCeti.simpleMultiplicities_apply_eq_card f d (e (hb.act i))]
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl ι) fun a ↦ ?_)
  have hcl : TauCeti.SimpleClasses.classOf (g a) =
      e (hb.act (e.symm (TauCeti.SimpleClasses.classOf (f a)))) := by
    rw [← TauCeti.SimpleClasses.classOf_repr
      (e (hb.act (e.symm (TauCeti.SimpleClasses.classOf (f a)))))]
    exact (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr (hg_iso a)
  rw [hcl]
  constructor
  · intro h1
    have h2 := e.injective h1
    have h3 : e.symm (TauCeti.SimpleClasses.classOf (f a)) = hb.act i := by
      simpa only [hb.act_act] using congrArg hb.act h2
    exact (Equiv.symm_apply_eq e).mp h3
  · intro h1
    dsimp only [Equiv.refl_apply] at h1
    rw [h1, Equiv.symm_apply_apply, hb.act_act]

/-- Every `(𝟙_ C ⊞ B)`-module has `hb.act`-invariant simple multiplicities in `C`. -/
theorem simpleMultiplicities_act_eq (h : IsModularRealization M C e) {b : I}
    (hb : M.IsOrderTwoBoson b)
    [MonObj (𝟙_ C ⊞ (e b).repr)] [IsCommMonObj (𝟙_ C ⊞ (e b).repr)]
    [SpecialFrobeniusAlgebra (𝟙_ C ⊞ (e b).repr)]
    {m : (e b).repr ⊗ (e b).repr ≅ 𝟙_ C} (hA : IsBosonAlgebra m)
    (N : Mod C (𝟙_ C ⊞ (e b).repr)) (i : I) :
    TauCeti.simpleMultiplicities N.X (e (hb.act i)) =
      TauCeti.simpleMultiplicities N.X (e i) := by
  rw [← simpleMultiplicities_boson_tensor h hb N.X i,
    TauCeti.simpleMultiplicities_eq_of_iso (bosonActIso hA N)]

omit [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalLinear ℂ C] [RigidCategory C]
  [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C] [TauCeti.BalancedCategory C]
  [TauCeti.RibbonCategory C] [Simple (𝟙_ C)] [FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)] in
/-- A `(𝟙_ C ⊞ B)`-module `N` is local if and only if its double braiding with `B` is the
identity. -/
theorem isLocal_iff_boson_doubleBraiding {B : C} [MonObj (𝟙_ C ⊞ B)]
    [IsCommMonObj (𝟙_ C ⊞ B)] [SpecialFrobeniusAlgebra (𝟙_ C ⊞ B)]
    {m : B ⊗ B ≅ 𝟙_ C} (hA : IsBosonAlgebra m) (N : Mod C (𝟙_ C ⊞ B)) :
    isLocal (𝟙_ C ⊞ B) N ↔ (β_ B N.X).hom ≫ (β_ N.X B).hom = 𝟙 (B ⊗ N.X) := by
  constructor
  · intro hloc
    have hpre := congrArg (biprod.inr ▷ N.X ≫ ·) hloc
    rw [braiding_naturality_left_assoc, braiding_naturality_right_assoc,
      ← Category.assoc (β_ B N.X).hom] at hpre
    change ((β_ B N.X).hom ≫ (β_ N.X B).hom) ≫ (bosonActIso hA N).hom =
      (bosonActIso hA N).hom at hpre
    exact (cancel_mono (bosonActIso hA N).hom).mp (by simpa only [Category.id_comp] using hpre)
  · intro hdb
    change (β_ (𝟙_ C ⊞ B) N.X).hom ≫ (β_ N.X (𝟙_ C ⊞ B)).hom ≫ γ[𝟙_ C ⊞ B, N.X] =
      γ[𝟙_ C ⊞ B, N.X]
    apply bosonAlg_whiskerRight_ext
    · rw [braiding_naturality_left_assoc, braiding_naturality_right_assoc,
        braiding_tensorUnit_left_assoc, braiding_tensorUnit_right_assoc, Iso.inv_hom_id_assoc,
        Iso.hom_inv_id_assoc]
    · rw [braiding_naturality_left_assoc, braiding_naturality_right_assoc,
        ← Category.assoc (β_ B N.X).hom, hdb, Category.id_comp]

/-- The double braiding of the boson `B = (e b).repr` with a simple object `(e i).repr` is the
scalar `θ_{b ⋆ i} / θ_i`. -/
theorem doubleBraiding_boson_simple (h : IsModularRealization M C e) {b : I}
    (hb : M.IsOrderTwoBoson b) (i : I) :
    (β_ (e b).repr (e i).repr).hom ≫ (β_ (e i).repr (e b).repr).hom =
      (M.twist (hb.act i) / M.twist i) • 𝟙 ((e b).repr ⊗ (e i).repr) := by
  let B := (e b).repr
  let X := (e i).repr
  obtain ⟨φ⟩ := boson_tensor_simple_iso h hb i
  have htwBX : TauCeti.BalancedCategory.twist.hom.app (B ⊗ X) =
      M.twist (hb.act i) • 𝟙 (B ⊗ X) := by
    have hn := TauCeti.BalancedCategory.twist.hom.naturality φ.hom
    dsimp only [Functor.id_obj, Functor.id_map] at hn
    rw [h.map_twist (hb.act i), Linear.comp_smul, Category.comp_id] at hn
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Linear.smul_comp] using
      congrArg (· ≫ φ.inv) hn.symm
  have hten := TauCeti.BalancedCategory.twist_tensor B X
  rw [htwBX] at hten
  dsimp only [B, X, Functor.id_obj] at hten
  rw [h.map_twist b, hb.2.2.2, one_smul, h.map_twist i, id_tensorHom,
    MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Category.id_comp] at hten
  have hmul := congrArg ((M.twist i)⁻¹ • ·) hten.symm
  rw [smul_smul, smul_smul, inv_mul_cancel₀ (M.twist_ne_zero i), one_smul,
    ← div_eq_inv_mul] at hmul
  exact hmul

/-- Every simple summand of a local `(𝟙_ C ⊞ B)`-module lies in the dyslectic locus `Dys(b)`. -/
theorem mem_dyslecticLocus_of_simpleMultiplicities_ne_zero (h : IsModularRealization M C e)
    {b : I} (hb : M.IsOrderTwoBoson b)
    [MonObj (𝟙_ C ⊞ (e b).repr)] [IsCommMonObj (𝟙_ C ⊞ (e b).repr)]
    [SpecialFrobeniusAlgebra (𝟙_ C ⊞ (e b).repr)]
    {m : (e b).repr ⊗ (e b).repr ≅ 𝟙_ C} (hA : IsBosonAlgebra m)
    (N : LocalMod (𝟙_ C ⊞ (e b).repr)) (i : I)
    (hmult : TauCeti.simpleMultiplicities N.obj.X (e i) ≠ 0) :
    i ∈ M.dyslecticLocus b := by
  let B := (e b).repr
  have hmult' : TauCeti.simpleMultiplicities N.obj.X
      (TauCeti.SimpleClasses.classOf (e i).repr) ≠ 0 := by
    simpa only [TauCeti.SimpleClasses.classOf_repr] using hmult
  obtain ⟨f, hf⟩ := (TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff N.obj.X _).mp hmult'
  have hBf_ne : B ◁ f ≠ 0 := by
    intro h0
    apply hf
    have hBB : (B ⊗ B) ◁ f = 0 := by
      have h1 : B ◁ (B ◁ f) = 0 := by rw [h0, MonoidalPreadditive.whiskerLeft_zero]
      have h2 := congrArg (fun k ↦ (α_ B B (e i).repr).hom ≫ k ≫ (α_ B B N.obj.X).inv) h1
      simpa only [← associator_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id,
        zero_comp, comp_zero] using h2
    have h1f : 𝟙_ C ◁ f = 0 := by
      have h2 := congrArg (fun k ↦ m.inv ▷ (e i).repr ≫ k ≫ m.hom ▷ N.obj.X) hBB
      rw [whisker_exchange, ← comp_whiskerRight_assoc, m.inv_hom_id, id_whiskerRight,
        Category.id_comp, zero_comp, comp_zero] at h2
      exact h2
    have h3 := congrArg (fun k ↦ (λ_ (e i).repr).inv ≫ k ≫ (λ_ N.obj.X).hom) h1f
    simpa only [← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id,
      zero_comp, comp_zero] using h3
  have hdbN : (β_ B N.obj.X).hom ≫ (β_ N.obj.X B).hom = 𝟙 (B ⊗ N.obj.X) :=
    (isLocal_iff_boson_doubleBraiding hA N.obj).mp N.property
  have hnat : ((β_ B (e i).repr).hom ≫ (β_ (e i).repr B).hom) ≫ B ◁ f = B ◁ f := by
    rw [Category.assoc, ← braiding_naturality_left, ← braiding_naturality_right_assoc,
      hdbN, Category.comp_id]
  rw [doubleBraiding_boson_simple h hb i, Linear.smul_comp, Category.id_comp] at hnat
  have hsub : (M.twist (hb.act i) / M.twist i - 1) • (B ◁ f) = 0 := by
    rw [sub_smul, one_smul, hnat, sub_self]
  have hrat : M.twist (hb.act i) / M.twist i = 1 := by
    by_contra hne
    have h0 := congrArg ((M.twist (hb.act i) / M.twist i - 1)⁻¹ • ·) hsub
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul, smul_zero] at h0
    exact hBf_ne h0
  rw [ModularFusionRing.mem_dyslecticLocus_iff_twist_act hb]
  exact (div_eq_one_iff_eq (M.twist_ne_zero i)).mp hrat

/-- If every simple summand of `X : C` lies in `Dys(b)`, then the double braiding of `B` with `X`
is the identity. -/
theorem boson_doubleBraiding_eq_id_of_dyslectic (h : IsModularRealization M C e) {b : I}
    (hb : M.IsOrderTwoBoson b) (X : C)
    (hdys : ∀ i : I, TauCeti.simpleMultiplicities X (e i) ≠ 0 → i ∈ M.dyslecticLocus b) :
    (β_ (e b).repr X).hom ≫ (β_ X (e b).repr).hom = 𝟙 ((e b).repr ⊗ X) := by
  let B := (e b).repr
  obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let _ := hι; let _ := hf; let _ := hbf
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  let dB : B ⊗ X ≅ ⨁ (fun a ↦ B ⊗ f a) :=
    whiskerLeftIso B d ≪≫ Functor.mapBiproduct (tensorLeft B) f
  rw [← cancel_mono dB.hom, Category.id_comp, ← cancel_epi dB.inv, Iso.inv_hom_id]
  apply biproduct.hom_ext'
  intro a
  have hι : biproduct.ι (fun a ↦ B ⊗ f a) a ≫ dB.inv =
      B ◁ (biproduct.ι f a ≫ d.inv) := by
    simp only [dB, Iso.trans_inv, whiskerLeftIso_inv, whiskerLeft_comp,
      Functor.mapBiproduct_inv]
    erw [biproduct.ι_desc_assoc]
    rfl
  rw [Category.comp_id, reassoc_of% hι, Category.assoc, braiding_naturality_right_assoc,
    braiding_naturality_left_assoc]
  let j := e.symm (TauCeti.SimpleClasses.classOf (f a))
  have hfa : f a ≅ (e j).repr := by
    simpa [j] using (TauCeti.SimpleClasses.classOfReprIso (f a)).symm
  have hj_mult : TauCeti.simpleMultiplicities X (e j) ≠ 0 := by
    have hcl : e j = TauCeti.SimpleClasses.classOf (f a) := Equiv.apply_symm_apply e _
    rw [hcl, TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff]
    refine ⟨biproduct.ι f a ≫ d.inv, fun h0 ↦ ?_⟩
    have h1 := congrArg (· ≫ d.hom ≫ biproduct.π f a) h0
    simp only [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self, zero_comp] at h1
    exact CategoryTheory.id_ne_zero (f a) h1
  have hjdys : j ∈ M.dyslecticLocus b := hdys j hj_mult
  have htw : M.twist (hb.act j) = M.twist j :=
    (ModularFusionRing.mem_dyslecticLocus_iff_twist_act hb j).mp hjdys
  have hdb_fa : (β_ B (f a)).hom ≫ (β_ (f a) B).hom = 𝟙 (B ⊗ f a) := by
    have hdb_j : (β_ B (e j).repr).hom ≫ (β_ (e j).repr B).hom = 𝟙 (B ⊗ (e j).repr) := by
      rw [doubleBraiding_boson_simple h hb j, htw, div_self (M.twist_ne_zero j), one_smul]
    calc (β_ B (f a)).hom ≫ (β_ (f a) B).hom
        = B ◁ hfa.hom ≫ (β_ B (e j).repr).hom ≫ (β_ (e j).repr B).hom ≫ B ◁ hfa.inv := by
          rw [braiding_naturality_right_assoc, braiding_naturality_left_assoc,
            ← whiskerLeft_comp, hfa.hom_inv_id, whiskerLeft_id, Category.comp_id]
      _ = 𝟙 (B ⊗ f a) := by
          rw [reassoc_of% hdb_j, ← whiskerLeft_comp, hfa.hom_inv_id, whiskerLeft_id]
  rw [reassoc_of% hdb_fa, ← hι, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Underlying simple multiplicities of a free module `F((e x).repr)`. -/
theorem simpleMultiplicities_freeMod_simple (h : IsModularRealization M C e) {b : I}
    (hb : M.IsOrderTwoBoson b) [MonObj (𝟙_ C ⊞ (e b).repr)] (x j : I) :
    TauCeti.simpleMultiplicities ((TauCeti.freeMod (𝟙_ C ⊞ (e b).repr)).obj (e x).repr).X (e j) =
      (if j = x then 1 else 0) + (if j = hb.act x then 1 else 0) := by
  classical
  let B := (e b).repr
  obtain ⟨hbx⟩ := boson_tensor_simple_iso h hb x
  have hiso : ((TauCeti.freeMod (𝟙_ C ⊞ B)).obj (e x).repr).X ≅
      (e x).repr ⊞ (e (hb.act x)).repr :=
    bosonAlgTensorIso B (e x).repr ≪≫ biprod.mapIso (Iso.refl _) hbx
  rw [TauCeti.simpleMultiplicities_eq_of_iso hiso, TauCeti.simpleMultiplicities_biprod,
    Finsupp.add_apply, TauCeti.simpleMultiplicities_simple,
    TauCeti.simpleMultiplicities_simple, TauCeti.SimpleClasses.classOf_repr,
    TauCeti.SimpleClasses.classOf_repr, Finsupp.single_apply, Finsupp.single_apply]
  simp only [e.injective.eq_iff, eq_comm]

/-! ### Orbit Simple Modules and Fixed-Point Splitting -/

section OrbitAndFixed

variable (h : IsModularRealization M C e) {b : I} (hb : M.IsOrderTwoBoson b)
  [MonObj (𝟙_ C ⊞ (e b).repr)] [IsCommMonObj (𝟙_ C ⊞ (e b).repr)]
  [SpecialFrobeniusAlgebra (𝟙_ C ⊞ (e b).repr)]
  {m : (e b).repr ⊗ (e b).repr ≅ 𝟙_ C} (hA : IsBosonAlgebra m)

include h hb hA

/-- The free module `F((e x).repr)` is local if and only if `x ∈ M.dyslecticLocus b`. -/
theorem isLocal_freeMod_simple_iff (x : I) :
    isLocal (𝟙_ C ⊞ (e b).repr) ((TauCeti.freeMod (𝟙_ C ⊞ (e b).repr)).obj (e x).repr) ↔
      x ∈ M.dyslecticLocus b := by
  constructor
  · intro hloc
    refine mem_dyslecticLocus_of_simpleMultiplicities_ne_zero h hb hA ⟨_, hloc⟩ x ?_
    rw [simpleMultiplicities_freeMod_simple h hb x x]
    simp
  · intro hx
    rw [isLocal_iff_boson_doubleBraiding hA]
    refine boson_doubleBraiding_eq_id_of_dyslectic h hb _ fun j hj ↦ ?_
    rw [simpleMultiplicities_freeMod_simple h hb x j] at hj
    by_cases h1 : j = x
    · rwa [h1]
    · by_cases h2 : j = hb.act x
      · rw [h2]; exact (ModularFusionRing.act_mem_dyslecticLocus_iff hb x).mpr hx
      · simp [h1, h2] at hj

/-- The local free module `F((e x).repr)` for a dyslectic simple label `x ∈ Dys(b)`. -/
noncomputable def freeModLocal (x : I) (hx : x ∈ M.dyslecticLocus b) :
    LocalMod (𝟙_ C ⊞ (e b).repr) :=
  ⟨(TauCeti.freeMod (𝟙_ C ⊞ (e b).repr)).obj (e x).repr,
    (isLocal_freeMod_simple_iff h hb hA x).mpr hx⟩

/-- `ℂ`-linear adjunction isomorphism `(freeModLocal x hx ⟶ N) ≃ₗ[ℂ] ((e x).repr ⟶ N.obj.X)`. -/
noncomputable def freeModLocalHomLinearEquiv (x : I) (hx : x ∈ M.dyslecticLocus b)
    (N : LocalMod (𝟙_ C ⊞ (e b).repr)) :
    (freeModLocal h hb hA x hx ⟶ N) ≃ₗ[ℂ] ((e x).repr ⟶ N.obj.X) where
  toFun f := TauCeti.freeModι (𝟙_ C ⊞ (e b).repr) (e x).repr ≫ f.hom.hom
  invFun g := ObjectProperty.homMk (TauCeti.freeModDesc (𝟙_ C ⊞ (e b).repr) N.obj g)
  map_add' f₁ f₂ := by
    let A := 𝟙_ C ⊞ (e b).repr
    let g₁ : ((TauCeti.freeMod A).obj (e x).repr).X ⟶ N.obj.X := f₁.hom.hom
    let g₂ : ((TauCeti.freeMod A).obj (e x).repr).X ⟶ N.obj.X := f₂.hom.hom
    change TauCeti.freeModι A (e x).repr ≫ (g₁ + g₂) = _
    rw [Preadditive.comp_add]
  map_smul' c f := by
    let A := 𝟙_ C ⊞ (e b).repr
    let g : ((TauCeti.freeMod A).obj (e x).repr).X ⟶ N.obj.X := f.hom.hom
    change TauCeti.freeModι A (e x).repr ≫ (c • g) = _
    rw [Linear.comp_smul, RingHom.id_apply]
  left_inv f := by
    apply ObjectProperty.hom_ext
    exact TauCeti.freeModDesc_ι (𝟙_ C ⊞ (e b).repr) N.obj f.hom
  right_inv g := TauCeti.freeModι_desc (𝟙_ C ⊞ (e b).repr) N.obj g

/-- For a non-fixed dyslectic label `x` (`hb.act x ≠ x`), `freeModLocal x hx` is simple in
`LocalMod A`. -/
theorem simple_freeModLocal_of_ne (x : I) (hx : x ∈ M.dyslecticLocus b) (hne : hb.act x ≠ x) :
    Simple (freeModLocal h hb hA x hx) := by
  have _ : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y) :=
    fun X Y ↦ finiteDimensional_hom_of_simple_unit X Y
  apply CategoryTheory.simple_of_finrank_end_eq_one ℂ
  rw [(freeModLocalHomLinearEquiv h hb hA x hx (freeModLocal h hb hA x hx)).finrank_eq,
    TauCeti.finrank_hom_simple_eq_simpleMultiplicities ℂ (e x).repr _,
    TauCeti.SimpleClasses.classOf_repr]
  change TauCeti.simpleMultiplicities
    ((TauCeti.freeMod (𝟙_ C ⊞ (e b).repr)).obj (e x).repr).X (e x) = 1
  rw [simpleMultiplicities_freeMod_simple h hb x x]
  simp [hne.symm]

/-- Quantum dimension of `freeModLocal x hx` in `LocalMod A` equals `M.qdim x`. -/
theorem localQDim_freeModLocal
    [Fact (pivTwist (𝟙_ C ⊞ (e b).repr) = 𝟙 (𝟙_ C ⊞ (e b).repr))]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)]
    [Simple (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))]
    [FiniteDimensional ℂ
      (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)) ⟶ 𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))]
    (x : I) (hx : x ∈ M.dyslecticLocus b) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))
        (End.of (TauCeti.quantumDim (freeModLocal h hb hA x hx))) = (M.qdim x : ℂ) := by
  rw [localQDim_eq h hb hA]
  obtain ⟨hbx⟩ := boson_tensor_simple_iso h hb x
  have hiso : (freeModLocal h hb hA x hx).obj.X ≅ (e x).repr ⊞ (e (hb.act x)).repr :=
    bosonAlgTensorIso (e b).repr (e x).repr ≪≫ biprod.mapIso (Iso.refl _) hbx
  rw [TauCeti.quantumDim_congr hiso, TauCeti.quantumDim_biprod]
  change (1 / 2 : ℂ) * TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C)
    (End.of (TauCeti.quantumDim (e x).repr) + End.of (TauCeti.quantumDim (e (hb.act x)).repr)) = _
  rw [map_add, h.map_qdim x, h.map_qdim (hb.act x), hb.qdim_act x]; ring

/-- Ribbon twist on `freeModLocal x hx` in `LocalMod A` is scalar multiplication by `M.twist x`. -/
theorem twist_freeModLocal
    [Fact (TauCeti.BalancedCategory.twist.hom.app (𝟙_ C ⊞ (e b).repr) =
      𝟙 (𝟙_ C ⊞ (e b).repr))]
    (x : I) (hx : x ∈ M.dyslecticLocus b) :
    TauCeti.BalancedCategory.twist.hom.app (freeModLocal h hb hA x hx) =
      M.twist x • 𝟙 (freeModLocal h hb hA x hx) := by
  apply ObjectProperty.hom_ext; apply Mod.hom_ext
  rw [localModBalanced_twist_hom_app_hom]
  change TauCeti.BalancedCategory.twist.hom.app (freeModLocal h hb hA x hx).obj.X =
    M.twist x • 𝟙 (freeModLocal h hb hA x hx).obj.X
  obtain ⟨hbx⟩ := boson_tensor_simple_iso h hb x
  have hiso : (freeModLocal h hb hA x hx).obj.X ≅ (e x).repr ⊞ (e (hb.act x)).repr :=
    bosonAlgTensorIso (e b).repr (e x).repr ≪≫ biprod.mapIso (Iso.refl _) hbx
  have htw_act : M.twist (hb.act x) = M.twist x :=
    (ModularFusionRing.mem_dyslecticLocus_iff_twist_act hb x).mp hx
  have hbip : TauCeti.BalancedCategory.twist.hom.app ((e x).repr ⊞ (e (hb.act x)).repr) =
      M.twist x • 𝟙 ((e x).repr ⊞ (e (hb.act x)).repr) := by
    apply biprod.hom_ext'
    · have hn := TauCeti.BalancedCategory.twist.hom.naturality
        (biprod.inl : (e x).repr ⟶ (e x).repr ⊞ (e (hb.act x)).repr)
      dsimp only [Functor.id_obj, Functor.id_map] at hn
      rw [h.map_twist x, Linear.smul_comp, Category.id_comp] at hn
      rw [hn, Linear.comp_smul, Category.comp_id]
    · have hn := TauCeti.BalancedCategory.twist.hom.naturality
        (biprod.inr : (e (hb.act x)).repr ⟶ (e x).repr ⊞ (e (hb.act x)).repr)
      dsimp only [Functor.id_obj, Functor.id_map] at hn
      rw [h.map_twist (hb.act x), htw_act, Linear.smul_comp, Category.id_comp] at hn
      rw [hn, Linear.comp_smul, Category.comp_id]
  have hn := TauCeti.BalancedCategory.twist.hom.naturality hiso.hom
  dsimp only [Functor.id_obj, Functor.id_map] at hn
  rw [hbip, Linear.comp_smul, Category.comp_id] at hn
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Linear.smul_comp] using
    congrArg (· ≫ hiso.inv) hn.symm

end OrbitAndFixed

/-- Sign factor `false ↦ 1`, `true ↦ -1` for the two fixed-point module structures. -/
def signBool : Bool → ℂ
  | false => 1
  | true => -1

@[simp]
theorem signBool_mul_self (ε : Bool) : signBool ε * signBool ε = 1 := by
  cases ε <;> norm_num [signBool]

section FixedConstruction

variable (h : IsModularRealization M C e) {b : I} (hb : M.IsOrderTwoBoson b)

include h hb

/-- Chosen unnormalized isomorphism `B ⊗ (e x).repr ≅ (e x).repr` at a fixed point
`hb.act x = x`. -/
noncomputable def fixedRawIso (x : I) (hfix : hb.act x = x) :
    (e b).repr ⊗ (e x).repr ≅ (e x).repr :=
  (boson_tensor_simple_iso h hb x).some ≪≫ eqToIso (congrArg (fun j ↦ (e j).repr) hfix)

/-- Scalar discrepancy between the iterated action of `fixedRawIso` and `m.hom ▷ (e x).repr`. -/
noncomputable def fixedDiscrepancy (m : (e b).repr ⊗ (e b).repr ≅ 𝟙_ C)
    (x : I) (hfix : hb.act x = x) : ℂ :=
  have _ : FiniteDimensional ℂ ((e x).repr ⟶ (e x).repr) :=
    finiteDimensional_hom_of_simple_unit (e x).repr (e x).repr
  let φ₀ := fixedRawIso h hb x hfix
  let u₁ : ((e b).repr ⊗ (e b).repr) ⊗ (e x).repr ≅ (e x).repr :=
    (α_ (e b).repr (e b).repr (e x).repr) ≪≫ whiskerLeftIso (e b).repr φ₀ ≪≫ φ₀
  let u₂ : ((e b).repr ⊗ (e b).repr) ⊗ (e x).repr ≅ (e x).repr :=
    whiskerRightIso m (e x).repr ≪≫ (λ_ (e x).repr)
  TauCeti.endAlgEquivOfSimple ℂ (e x).repr (End.of (u₂.inv ≫ u₁.hom))

theorem fixedDiscrepancy_spec (m : (e b).repr ⊗ (e b).repr ≅ 𝟙_ C)
    (x : I) (hfix : hb.act x = x) :
    (α_ (e b).repr (e b).repr (e x).repr).hom ≫
        (e b).repr ◁ (fixedRawIso h hb x hfix).hom ≫ (fixedRawIso h hb x hfix).hom =
      fixedDiscrepancy h hb m x hfix • (m.hom ▷ (e x).repr ≫ (λ_ (e x).repr).hom) := by
  have _ : FiniteDimensional ℂ ((e x).repr ⟶ (e x).repr) :=
    finiteDimensional_hom_of_simple_unit (e x).repr (e x).repr
  let φ₀ := fixedRawIso h hb x hfix
  let u₁ : ((e b).repr ⊗ (e b).repr) ⊗ (e x).repr ≅ (e x).repr :=
    (α_ (e b).repr (e b).repr (e x).repr) ≪≫ whiskerLeftIso (e b).repr φ₀ ≪≫ φ₀
  let u₂ : ((e b).repr ⊗ (e b).repr) ⊗ (e x).repr ≅ (e x).repr :=
    whiskerRightIso m (e x).repr ≪≫ (λ_ (e x).repr)
  have hsmul : u₂.inv ≫ u₁.hom = fixedDiscrepancy h hb m x hfix • 𝟙 (e x).repr :=
    (TauCeti.endAlgEquivOfSimple_smul_id (k := ℂ) (End.of (u₂.inv ≫ u₁.hom))).symm
  have hpre : u₁.hom = fixedDiscrepancy h hb m x hfix • u₂.hom := by
    have h1 := congrArg (u₂.hom ≫ ·) hsmul
    simpa only [← Category.assoc, u₂.hom_inv_id, Category.id_comp, Linear.comp_smul,
      Category.comp_id] using h1
  simpa only [u₁, u₂, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc] using hpre

theorem fixedDiscrepancy_ne_zero (m : (e b).repr ⊗ (e b).repr ≅ 𝟙_ C)
    (x : I) (hfix : hb.act x = x) : fixedDiscrepancy h hb m x hfix ≠ 0 := by
  intro hc0
  have hspec := fixedDiscrepancy_spec h hb m x hfix
  rw [hc0, zero_smul] at hspec
  let φ₀ := fixedRawIso h hb x hfix
  let u₁ : ((e b).repr ⊗ (e b).repr) ⊗ (e x).repr ≅ (e x).repr :=
    (α_ (e b).repr (e b).repr (e x).repr) ≪≫ whiskerLeftIso (e b).repr φ₀ ≪≫ φ₀
  have hu₁ : u₁.hom = 0 := by
    simpa only [u₁, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc] using hspec
  have hid : 𝟙 (e x).repr = 0 := by rw [← u₁.inv_hom_id, hu₁, comp_zero]
  exact CategoryTheory.id_ne_zero (e x).repr hid

/-- Chosen square root of `fixedDiscrepancy h hb m x hfix`. -/
noncomputable def fixedScale (m : (e b).repr ⊗ (e b).repr ≅ 𝟙_ C)
    (x : I) (hfix : hb.act x = x) : ℂ :=
  (IsAlgClosed.exists_pow_nat_eq (fixedDiscrepancy h hb m x hfix) zero_lt_two).choose

theorem fixedScale_sq (m : (e b).repr ⊗ (e b).repr ≅ 𝟙_ C) (x : I) (hfix : hb.act x = x) :
    fixedScale h hb m x hfix ^ 2 = fixedDiscrepancy h hb m x hfix :=
  (IsAlgClosed.exists_pow_nat_eq (fixedDiscrepancy h hb m x hfix) zero_lt_two).choose_spec

theorem fixedScale_ne_zero (m : (e b).repr ⊗ (e b).repr ≅ 𝟙_ C) (x : I) (hfix : hb.act x = x) :
    fixedScale h hb m x hfix ≠ 0 := by
  intro h0
  have hsq := fixedScale_sq h hb m x hfix
  rw [h0, zero_pow (by decide)] at hsq
  exact fixedDiscrepancy_ne_zero h hb m x hfix hsq.symm

/-- Normalized boson action isomorphism `B ⊗ (e x).repr ≅ (e x).repr` at a fixed point
`hb.act x = x`, satisfying `(α_ B B X).hom ≫ B ◁ φ ≫ φ = m.hom ▷ X ≫ (λ_ X).hom`. -/
noncomputable def fixedBosonIso (m : (e b).repr ⊗ (e b).repr ≅ 𝟙_ C)
    (x : I) (hfix : hb.act x = x) : (e b).repr ⊗ (e x).repr ≅ (e x).repr where
  hom := (fixedScale h hb m x hfix)⁻¹ • (fixedRawIso h hb x hfix).hom
  inv := fixedScale h hb m x hfix • (fixedRawIso h hb x hfix).inv
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul,
      inv_mul_cancel₀ (fixedScale_ne_zero h hb m x hfix), one_smul, Iso.hom_inv_id]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul,
      mul_inv_cancel₀ (fixedScale_ne_zero h hb m x hfix), one_smul, Iso.inv_hom_id]

theorem fixedBosonIso_assoc (m : (e b).repr ⊗ (e b).repr ≅ 𝟙_ C) (x : I) (hfix : hb.act x = x) :
    (α_ (e b).repr (e b).repr (e x).repr).hom ≫
        (e b).repr ◁ (fixedBosonIso h hb m x hfix).hom ≫ (fixedBosonIso h hb m x hfix).hom =
      m.hom ▷ (e x).repr ≫ (λ_ (e x).repr).hom := by
  dsimp only [fixedBosonIso]
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
    Linear.comp_smul, smul_smul, fixedDiscrepancy_spec h hb m x hfix, smul_smul,
    ← fixedScale_sq h hb m x hfix, sq]
  have hs := fixedScale_ne_zero h hb m x hfix
  have h1 : (fixedScale h hb m x hfix)⁻¹ * (fixedScale h hb m x hfix)⁻¹ *
      (fixedScale h hb m x hfix * fixedScale h hb m x hfix) = 1 := by
    field_simp
  rw [h1, one_smul]

variable [MonObj (𝟙_ C ⊞ (e b).repr)] [IsCommMonObj (𝟙_ C ⊞ (e b).repr)]
  [SpecialFrobeniusAlgebra (𝟙_ C ⊞ (e b).repr)]
  {m : (e b).repr ⊗ (e b).repr ≅ 𝟙_ C} (hA : IsBosonAlgebra m)

include hA

/-- Left `(𝟙_ C ⊞ B)`-module structure on `(e x).repr` at a fixed point `hb.act x = x` indexed by
the sign `ε : Bool`. -/
@[instance_reducible]
noncomputable def fixedModObj (x : I) (hfix : hb.act x = x) (ε : Bool) :
    ModObj (𝟙_ C ⊞ (e b).repr) (e x).repr where
  smul :=
    biprod.fst ▷ (e x).repr ≫ (λ_ (e x).repr).hom +
      biprod.snd ▷ (e x).repr ≫ (signBool ε • (fixedBosonIso h hb m x hfix).hom)
  one_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso, hA.one_eq,
      Preadditive.comp_add, ← comp_whiskerRight_assoc, biprod.inl_fst, biprod.inl_snd,
      id_whiskerRight, MonoidalPreadditive.zero_whiskerRight, zero_comp, add_zero, Category.id_comp]
  mul_smul := by
    let B := (e b).repr
    let X := (e x).repr
    let φ : B ⊗ X ⟶ X := signBool ε • (fixedBosonIso h hb m x hfix).hom
    let γX : (𝟙_ C ⊞ B) ⊗ X ⟶ X := biprod.fst ▷ X ≫ (λ_ X).hom + biprod.snd ▷ X ≫ φ
    have hγ_inl : biprod.inl ▷ X ≫ γX = (λ_ X).hom := by
      simp [γX, Preadditive.comp_add, ← comp_whiskerRight_assoc]
    have hγ_inr : biprod.inr ▷ X ≫ γX = φ := by
      simp [γX, Preadditive.comp_add, ← comp_whiskerRight_assoc]
    have hφ_assoc : (α_ B B X).hom ≫ B ◁ φ ≫ φ = m.hom ▷ X ≫ (λ_ X).hom := by
      simp only [φ, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
        smul_smul, signBool_mul_self, one_smul]
      exact fixedBosonIso_assoc h hb m x hfix
    change μ[𝟙_ C ⊞ B] ▷ X ≫ γX = (α_ (𝟙_ C ⊞ B) (𝟙_ C ⊞ B) X).hom ≫ (𝟙_ C ⊞ B) ◁ γX ≫ γX
    apply bosonAlg_tensor_whiskerRight_ext
    · rw [← comp_whiskerRight_assoc, hA.mul_eq, inl_inl_bosonMul, comp_whiskerRight_assoc,
        hγ_inl]
      rw [MonoidalCategory.tensorHom_def, comp_whiskerRight_assoc,
        associator_naturality_middle_assoc, associator_naturality_left_assoc,
        ← whiskerLeft_comp_assoc, hγ_inl, ← whisker_exchange_assoc, hγ_inl]
      monoidal
    · rw [← comp_whiskerRight_assoc, hA.mul_eq, inl_inr_bosonMul, comp_whiskerRight_assoc,
        hγ_inr]
      rw [MonoidalCategory.tensorHom_def, comp_whiskerRight_assoc,
        associator_naturality_middle_assoc, associator_naturality_left_assoc,
        ← whiskerLeft_comp_assoc, hγ_inr, ← whisker_exchange_assoc, hγ_inl, leftUnitor_naturality]
      have h1 : (α_ (𝟙_ C) B X).hom ≫ (λ_ (B ⊗ X)).hom = (λ_ B).hom ▷ X := by monoidal
      rw [reassoc_of% h1]
    · rw [← comp_whiskerRight_assoc, hA.mul_eq, inr_inl_bosonMul, comp_whiskerRight_assoc,
        hγ_inr]
      rw [MonoidalCategory.tensorHom_def, comp_whiskerRight_assoc,
        associator_naturality_middle_assoc, associator_naturality_left_assoc,
        ← whiskerLeft_comp_assoc, hγ_inl, ← whisker_exchange_assoc, hγ_inr]
      have h1 : (α_ B (𝟙_ C) X).hom ≫ B ◁ (λ_ X).hom = (ρ_ B).hom ▷ X := by monoidal
      rw [reassoc_of% h1]
    · rw [← comp_whiskerRight_assoc, hA.mul_eq, inr_inr_bosonMul, comp_whiskerRight_assoc,
        hγ_inl]
      rw [MonoidalCategory.tensorHom_def, comp_whiskerRight_assoc,
        associator_naturality_middle_assoc, associator_naturality_left_assoc,
        ← whiskerLeft_comp_assoc, hγ_inr, ← whisker_exchange_assoc, hγ_inr, hφ_assoc]

/-- The local fixed-point module `M_{x, ε} : LocalMod A` with underlying object `(e x).repr`. -/
noncomputable def fixedMod (x : I) (hx : x ∈ M.dyslecticLocus b) (hfix : hb.act x = x)
    (ε : Bool) : LocalMod (𝟙_ C ⊞ (e b).repr) :=
  let M_mod : Mod C (𝟙_ C ⊞ (e b).repr) :=
    let _ := fixedModObj h hb hA x hfix ε
    ⟨(e x).repr⟩
  ⟨M_mod, (isLocal_iff_boson_doubleBraiding hA M_mod).mpr (by
    change (β_ (e b).repr (e x).repr).hom ≫ (β_ (e x).repr (e b).repr).hom =
      𝟙 ((e b).repr ⊗ (e x).repr)
    rw [doubleBraiding_boson_simple h hb x,
      (ModularFusionRing.mem_dyslecticLocus_iff_twist_act hb x).mp hx,
      div_self (M.twist_ne_zero x), one_smul])⟩

theorem fixedMod_X (x : I) (hx : x ∈ M.dyslecticLocus b) (hfix : hb.act x = x) (ε : Bool) :
    (fixedMod h hb hA x hx hfix ε).obj.X = (e x).repr := rfl

theorem fixedMod_bosonAct (x : I) (hx : x ∈ M.dyslecticLocus b) (hfix : hb.act x = x)
    (ε : Bool) :
    bosonAct (fixedMod h hb hA x hx hfix ε).obj =
      signBool ε • (fixedBosonIso h hb m x hfix).hom := by
  dsimp only [bosonAct, fixedMod, ModObj.smul, fixedModObj]
  rw [Preadditive.comp_add, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    biprod.inr_fst, biprod.inr_snd, MonoidalPreadditive.zero_whiskerRight, zero_comp, zero_add,
    id_whiskerRight, Category.id_comp]

/-- Each fixed-point local module `fixedMod x hx hfix ε` is simple in `LocalMod A`. -/
theorem simple_fixedMod (x : I) (hx : x ∈ M.dyslecticLocus b) (hfix : hb.act x = x)
    (ε : Bool) : Simple (fixedMod h hb hA x hx hfix ε) := by
  let N := fixedMod h hb hA x hx hfix ε
  have _ : FiniteDimensional ℂ ((e x).repr ⟶ (e x).repr) :=
    finiteDimensional_hom_of_simple_unit (e x).repr (e x).repr
  have hne : (1 : End N) ≠ 0 := by
    intro h0
    have h0' : (𝟙 N : N ⟶ N) = 0 := congrArg End.asHom h0
    have h1 : (𝟙 N : N ⟶ N).hom.hom = 0 := by rw [h0']; rfl
    exact CategoryTheory.id_ne_zero (e x).repr h1
  have _ : Nontrivial (End N) := ⟨⟨1, 0, hne⟩⟩
  refine CategoryTheory.simple_of_nontrivial_end_of_isUnit N fun f hf ↦ ?_
  let fX : (e x).repr ⟶ (e x).repr := f.asHom.hom.hom
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ fX
  have hfc : f.asHom = c • 𝟙 N := by
    apply ObjectProperty.hom_ext; apply Mod.hom_ext; exact hc.symm
  have hcne : c ≠ 0 := by
    intro h0
    apply hf; apply End.ext
    rw [hfc, h0, zero_smul]; rfl
  refine ⟨⟨f, End.of (c⁻¹ • 𝟙 N), ?_, ?_⟩, rfl⟩
  · apply End.ext
    change (c⁻¹ • 𝟙 N) ≫ f.asHom = 𝟙 N
    rw [hfc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      inv_mul_cancel₀ hcne, one_smul]
  · apply End.ext
    change f.asHom ≫ (c⁻¹ • 𝟙 N) = 𝟙 N
    rw [hfc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      mul_inv_cancel₀ hcne, one_smul]

/-- The two fixed-point modules `fixedMod x hx hfix false` and `fixedMod x hx hfix true` are
non-isomorphic in `LocalMod A`. -/
theorem not_iso_fixedMod_false_true (x : I) (hx : x ∈ M.dyslecticLocus b) (hfix : hb.act x = x) :
    ¬ Nonempty (fixedMod h hb hA x hx hfix false ≅ fixedMod h hb hA x hx hfix true) := by
  rintro ⟨f⟩
  have _ : FiniteDimensional ℂ ((e x).repr ⟶ (e x).repr) :=
    finiteDimensional_hom_of_simple_unit (e x).repr (e x).repr
  let fX : (e x).repr ⟶ (e x).repr := f.hom.hom.hom
  let fInv : (e x).repr ⟶ (e x).repr := f.inv.hom.hom
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ fX
  have hcne : c ≠ 0 := by
    intro h0
    have hf0 : fX = 0 := by rw [← hc, h0, zero_smul]
    have hinv : fInv ≫ fX = 𝟙 (e x).repr := congrArg (fun g ↦ g.hom.hom) f.inv_hom_id
    rw [hf0, comp_zero] at hinv
    exact CategoryTheory.id_ne_zero (e x).repr hinv.symm
  let γ₀ : (𝟙_ C ⊞ (e b).repr) ⊗ (e x).repr ⟶ (e x).repr :=
    γ[𝟙_ C ⊞ (e b).repr, (fixedMod h hb hA x hx hfix false).obj.X]
  let γ₁ : (𝟙_ C ⊞ (e b).repr) ⊗ (e x).repr ⟶ (e x).repr :=
    γ[𝟙_ C ⊞ (e b).repr, (fixedMod h hb hA x hx hfix true).obj.X]
  have hmod : γ₀ ≫ fX = (𝟙_ C ⊞ (e b).repr) ◁ fX ≫ γ₁ := f.hom.hom.isModHom.smul_hom
  have hsmul : bosonAct (fixedMod h hb hA x hx hfix false).obj ≫ fX =
      (e b).repr ◁ fX ≫ bosonAct (fixedMod h hb hA x hx hfix true).obj := by
    change (biprod.inr ▷ (e x).repr ≫ γ₀) ≫ fX =
      (e b).repr ◁ fX ≫ biprod.inr ▷ (e x).repr ≫ γ₁
    rw [Category.assoc, hmod, ← whisker_exchange_assoc]
  rw [fixedMod_bosonAct, fixedMod_bosonAct, ← hc] at hsmul
  simp only [signBool, one_smul, neg_smul, MonoidalLinear.whiskerLeft_smul,
    whiskerLeft_id] at hsmul
  have hsmul' : (fixedBosonIso h hb m x hfix).hom ≫ (c • 𝟙 (e x).repr) =
      (c • 𝟙 ((e b).repr ⊗ (e x).repr)) ≫ (-(fixedBosonIso h hb m x hfix).hom) := hsmul
  rw [Linear.comp_smul, Category.comp_id, Linear.smul_comp, Category.id_comp, smul_neg] at hsmul'
  have h2 : ((2 : ℂ) * c) • (fixedBosonIso h hb m x hfix).hom = 0 := by
    have hadd : c • (fixedBosonIso h hb m x hfix).hom +
        c • (fixedBosonIso h hb m x hfix).hom = 0 := by
      calc c • (fixedBosonIso h hb m x hfix).hom + c • (fixedBosonIso h hb m x hfix).hom
          = -(c • (fixedBosonIso h hb m x hfix).hom) +
              c • (fixedBosonIso h hb m x hfix).hom := congrArg (· + _) hsmul'
        _ = 0 := neg_add_cancel _
    rw [← add_smul] at hadd
    simpa only [two_mul] using hadd
  have h2c : (2 : ℂ) * c ≠ 0 := mul_ne_zero (by norm_num) hcne
  have hφ0 : (fixedBosonIso h hb m x hfix).hom = 0 := by
    have h0 := congrArg (((2 : ℂ) * c)⁻¹ • ·) h2
    rwa [smul_smul, inv_mul_cancel₀ h2c, one_smul, smul_zero] at h0
  have hid : 𝟙 (e x).repr = 0 := by
    rw [← (fixedBosonIso h hb m x hfix).inv_hom_id, hφ0, comp_zero]
  exact CategoryTheory.id_ne_zero (e x).repr hid

/-- At a fixed point `hb.act x = x`, the local free module `freeModLocal x hx` splits as the
biproduct `fixedMod x hx hfix false ⊞ fixedMod x hx hfix true`. -/
theorem freeModLocal_fixed_iso_biprod (x : I) (hx : x ∈ M.dyslecticLocus b)
    (hfix : hb.act x = x) :
    Nonempty (freeModLocal h hb hA x hx ≅
      fixedMod h hb hA x hx hfix false ⊞ fixedMod h hb hA x hx hfix true) := by
  let A := 𝟙_ C ⊞ (e b).repr
  let X := (e x).repr
  let F := freeModLocal h hb hA x hx
  let M₀ := fixedMod h hb hA x hx hfix false
  let M₁ := fixedMod h hb hA x hx hfix true
  let φ := fixedBosonIso h hb m x hfix
  let i₀ : X ⟶ M₀.obj.X := 𝟙 X
  let i₁ : X ⟶ M₁.obj.X := 𝟙 X
  let p₀ : F ⟶ M₀ := ObjectProperty.homMk (TauCeti.freeModDesc A M₀.obj i₀)
  let p₁ : F ⟶ M₁ := ObjectProperty.homMk (TauCeti.freeModDesc A M₁.obj i₁)
  let ψ : F ⟶ M₀ ⊞ M₁ := biprod.lift p₀ p₁
  let U : LocalMod A ⥤ C := (isLocal A).ι ⋙ Mod.forget A
  let π₀ : U.obj (M₀ ⊞ M₁) ⟶ X := U.map (biprod.fst : M₀ ⊞ M₁ ⟶ M₀)
  let π₁ : U.obj (M₀ ⊞ M₁) ⟶ X := U.map (biprod.snd : M₀ ⊞ M₁ ⟶ M₁)
  let ι₀ : X ⟶ U.obj (M₀ ⊞ M₁) := U.map (biprod.inl : M₀ ⟶ M₀ ⊞ M₁)
  let ι₁ : X ⟶ U.obj (M₀ ⊞ M₁) := U.map (biprod.inr : M₁ ⟶ M₀ ⊞ M₁)
  have htot : π₀ ≫ ι₀ + π₁ ≫ ι₁ = 𝟙 (U.obj (M₀ ⊞ M₁)) := by
    have h1 : U.map ((biprod.fst : M₀ ⊞ M₁ ⟶ M₀) ≫ (biprod.inl : M₀ ⟶ M₀ ⊞ M₁) +
        (biprod.snd : M₀ ⊞ M₁ ⟶ M₁) ≫ (biprod.inr : M₁ ⟶ M₀ ⊞ M₁)) = 𝟙 (U.obj (M₀ ⊞ M₁)) := by
      rw [biprod.total, U.map_id]
    rw [U.map_add, U.map_comp, U.map_comp] at h1
    exact h1
  let ψC : A ⊗ X ⟶ U.obj (M₀ ⊞ M₁) := U.map ψ
  have hψπ₀ : ψC ≫ π₀ = biprod.fst ▷ X ≫ (λ_ X).hom + biprod.snd ▷ X ≫ φ.hom := by
    have h1 : ψC ≫ π₀ = U.map p₀ := by
      change U.map ψ ≫ U.map (biprod.fst : M₀ ⊞ M₁ ⟶ M₀) = U.map p₀
      rw [← U.map_comp, biprod.lift_fst]
    have h2 : (TauCeti.freeModDesc A M₀.obj i₀).hom = A ◁ i₀ ≫ γ[A, M₀.obj.X] :=
      TauCeti.freeModDesc_hom A M₀.obj i₀
    have hs : A ◁ 𝟙 M₀.obj.X ≫ γ[A, M₀.obj.X] = γ[A, M₀.obj.X] := by
      rw [whiskerLeft_id, Category.id_comp]
    have h4 : U.map p₀ =
        biprod.fst ▷ X ≫ (λ_ X).hom + biprod.snd ▷ X ≫ (signBool false • φ.hom) :=
      h2.trans hs
    rw [h1, h4]
    simp only [signBool, one_smul]
    rfl
  have hψπ₁ : ψC ≫ π₁ = biprod.fst ▷ X ≫ (λ_ X).hom - biprod.snd ▷ X ≫ φ.hom := by
    have h1 : ψC ≫ π₁ = U.map p₁ := by
      change U.map ψ ≫ U.map (biprod.snd : M₀ ⊞ M₁ ⟶ M₁) = U.map p₁
      rw [← U.map_comp, biprod.lift_snd]
    have h2 : (TauCeti.freeModDesc A M₁.obj i₁).hom = A ◁ i₁ ≫ γ[A, M₁.obj.X] :=
      TauCeti.freeModDesc_hom A M₁.obj i₁
    have hs : A ◁ 𝟙 M₁.obj.X ≫ γ[A, M₁.obj.X] = γ[A, M₁.obj.X] := by
      rw [whiskerLeft_id, Category.id_comp]
    have h4 : U.map p₁ =
        biprod.fst ▷ X ≫ (λ_ X).hom + biprod.snd ▷ X ≫ (signBool true • φ.hom) :=
      h2.trans hs
    rw [h1, h4]
    simp only [signBool, neg_smul, one_smul, Preadditive.comp_neg, sub_eq_add_neg]
    rfl
  let e₁ : X ⟶ A ⊗ X := (λ_ X).inv ≫ biprod.inl ▷ X
  let e₂ : X ⟶ A ⊗ X := φ.inv ≫ biprod.inr ▷ X
  let g : U.obj (M₀ ⊞ M₁) ⟶ A ⊗ X :=
    (1 / 2 : ℂ) • (π₀ ≫ (e₁ + e₂) + π₁ ≫ (e₁ - e₂))
  have hψg : ψC ≫ g = 𝟙 (A ⊗ X) := by
    dsimp only [g]
    rw [Linear.comp_smul, Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hψπ₀, hψπ₁]
    have hadd : (biprod.fst ▷ X ≫ (λ_ X).hom + biprod.snd ▷ X ≫ φ.hom) ≫ (e₁ + e₂) +
        (biprod.fst ▷ X ≫ (λ_ X).hom - biprod.snd ▷ X ≫ φ.hom) ≫ (e₁ - e₂) =
        (2 : ℂ) • 𝟙 (A ⊗ X) := by
      let p₁ : A ⊗ X ⟶ X := (biprod.fst : A ⟶ 𝟙_ C) ▷ X ≫ (λ_ X).hom
      let p₂ : A ⊗ X ⟶ X := (biprod.snd : A ⟶ (e b).repr) ▷ X ≫ φ.hom
      have hterm1 : p₁ ≫ e₁ = ((biprod.fst : A ⟶ 𝟙_ C) ≫ biprod.inl) ▷ X := by
        simp [p₁, e₁, comp_whiskerRight, Category.assoc]
      have hterm2 : p₂ ≫ e₂ = ((biprod.snd : A ⟶ (e b).repr) ≫ biprod.inr) ▷ X := by
        simp [p₂, e₂, comp_whiskerRight, Category.assoc]
      have h1 : (p₁ + p₂) ≫ (e₁ + e₂) + (p₁ - p₂) ≫ (e₁ - e₂) =
          (p₁ ≫ e₁ + p₂ ≫ e₂) + (p₁ ≫ e₁ + p₂ ≫ e₂) := by
        simp only [Preadditive.add_comp, Preadditive.sub_comp, Preadditive.comp_add,
          Preadditive.comp_sub]; abel
      have hsum : ((biprod.fst : A ⟶ 𝟙_ C) ≫ biprod.inl) ▷ X +
          ((biprod.snd : A ⟶ (e b).repr) ≫ biprod.inr) ▷ X = 𝟙 (A ⊗ X) := by
        rw [← MonoidalPreadditive.add_whiskerRight, biprod.total, id_whiskerRight]
      change (p₁ + p₂) ≫ (e₁ + e₂) + (p₁ - p₂) ≫ (e₁ - e₂) = _
      rw [h1, hterm1, hterm2, hsum, two_smul]
    rw [hadd, smul_smul]
    norm_num
  have hgψ : g ≫ ψC = 𝟙 (U.obj (M₀ ⊞ M₁)) := by
    have he₁p₀ : e₁ ≫ (ψC ≫ π₀) = 𝟙 X := by
      rw [hψπ₀, Preadditive.comp_add]; simp [e₁, ← comp_whiskerRight_assoc]
    have he₁p₁ : e₁ ≫ (ψC ≫ π₁) = 𝟙 X := by
      rw [hψπ₁, Preadditive.comp_sub]; simp [e₁, ← comp_whiskerRight_assoc]
    have he₂p₀ : e₂ ≫ (ψC ≫ π₀) = 𝟙 X := by
      rw [hψπ₀, Preadditive.comp_add]; simp [e₂, ← comp_whiskerRight_assoc]
    have he₂p₁ : e₂ ≫ (ψC ≫ π₁) = -𝟙 X := by
      rw [hψπ₁, Preadditive.comp_sub]; simp [e₂, ← comp_whiskerRight_assoc]
    have hgp₀ : g ≫ ψC ≫ π₀ = π₀ := by
      dsimp only [g]
      rw [Linear.smul_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
        Preadditive.add_comp, Preadditive.sub_comp, he₁p₀, he₂p₀, sub_self, comp_zero, add_zero,
        Preadditive.comp_add, Category.comp_id, ← two_smul ℂ π₀, smul_smul]
      norm_num
    have hgp₁ : g ≫ ψC ≫ π₁ = π₁ := by
      dsimp only [g]
      rw [Linear.smul_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
        Preadditive.add_comp, Preadditive.sub_comp, he₁p₁, he₂p₁, add_neg_cancel, comp_zero,
        zero_add, sub_neg_eq_add, Preadditive.comp_add, Category.comp_id,
        ← two_smul ℂ π₁, smul_smul]
      norm_num
    calc g ≫ ψC = g ≫ ψC ≫ 𝟙 (U.obj (M₀ ⊞ M₁)) := by rw [Category.comp_id]
      _ = g ≫ ψC ≫ (π₀ ≫ ι₀ + π₁ ≫ ι₁) := by rw [htot]
      _ = (g ≫ ψC ≫ π₀) ≫ ι₀ + (g ≫ ψC ≫ π₁) ≫ ι₁ := by
          simp only [Preadditive.comp_add, Category.assoc]
      _ = π₀ ≫ ι₀ + π₁ ≫ ι₁ := by rw [hgp₀, hgp₁]
      _ = 𝟙 (U.obj (M₀ ⊞ M₁)) := htot
  have _ : IsIso ((Mod.forget A).map ((isLocal A).ι.map ψ)) := ⟨⟨g, hψg, hgψ⟩⟩
  have _ : IsIso ((isLocal A).ι.map ψ) := isIso_of_reflects_iso _ (Mod.forget A)
  have _ : IsIso ψ := isIso_of_reflects_iso _ (isLocal A).ι
  exact ⟨asIso ψ⟩

/-- Quantum dimension of `fixedMod x hx hfix ε` in `LocalMod A` equals `M.qdim x / 2`. -/
theorem localQDim_fixedMod
    [Fact (pivTwist (𝟙_ C ⊞ (e b).repr) = 𝟙 (𝟙_ C ⊞ (e b).repr))]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)]
    [Simple (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))]
    [FiniteDimensional ℂ
      (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)) ⟶ 𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))]
    (x : I) (hx : x ∈ M.dyslecticLocus b) (hfix : hb.act x = x) (ε : Bool) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))
        (End.of (TauCeti.quantumDim (fixedMod h hb hA x hx hfix ε))) =
      ((M.qdim x / 2 : ℝ) : ℂ) := by
  rw [localQDim_eq h hb hA, fixedMod_X, h.map_qdim x]; push_cast; ring

/-- Ribbon twist on `fixedMod x hx hfix ε` in `LocalMod A` is scalar multiplication by
`M.twist x`. -/
theorem twist_fixedMod
    [Fact (TauCeti.BalancedCategory.twist.hom.app (𝟙_ C ⊞ (e b).repr) =
      𝟙 (𝟙_ C ⊞ (e b).repr))]
    (x : I) (hx : x ∈ M.dyslecticLocus b) (hfix : hb.act x = x) (ε : Bool) :
    TauCeti.BalancedCategory.twist.hom.app (fixedMod h hb hA x hx hfix ε) =
      M.twist x • 𝟙 (fixedMod h hb hA x hx hfix ε) := by
  apply ObjectProperty.hom_ext; apply Mod.hom_ext
  rw [localModBalanced_twist_hom_app_hom]
  exact h.map_twist x

end FixedConstruction

/-! ### Equivalence `DyslecticCore orb fix ≃ SimpleClasses (LocalMod A)` -/

section CoreEquiv

variable {b : I} {hb : M.IsOrderTwoBoson b} {orb fix : Finset I}

theorem mem_dyslecticLocus_of_mem_orb (hp : M.IsDyslecticOrbitPartition hb orb fix) (u : orb) :
    u.1 ∈ M.dyslecticLocus b := by
  rw [← hp.union_eq]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ u.2)

theorem act_ne_self_of_mem_orb (hp : M.IsDyslecticOrbitPartition hb orb fix) (u : orb) :
    hb.act u.1 ≠ u.1 := by
  intro heq
  have hfix : u.1 ∈ fix := by
    rw [hp.fix_eq, Finset.mem_filter]
    exact ⟨mem_dyslecticLocus_of_mem_orb hp u, heq⟩
  exact Finset.disjoint_left.mp hp.disjoint_orb_fix u.2 hfix

theorem act_ne_of_mem_orb (hp : M.IsDyslecticOrbitPartition hb orb fix) (u v : orb) :
    hb.act u.1 ≠ v.1 := by
  intro heq
  have himg : v.1 ∈ orb.image hb.act := Finset.mem_image.mpr ⟨u.1, u.2, heq⟩
  exact Finset.disjoint_left.mp hp.disjoint_orb_image v.2 himg

theorem mem_dyslecticLocus_of_mem_fix (hp : M.IsDyslecticOrbitPartition hb orb fix) (x : fix) :
    x.1 ∈ M.dyslecticLocus b := by
  have hx : x.1 ∈ (M.dyslecticLocus b).filter (fun z ↦ hb.act z = z) := hp.fix_eq ▸ x.2
  exact (Finset.mem_filter.mp hx).1

theorem act_eq_self_of_mem_fix (hp : M.IsDyslecticOrbitPartition hb orb fix) (x : fix) :
    hb.act x.1 = x.1 := by
  have hx : x.1 ∈ (M.dyslecticLocus b).filter (fun z ↦ hb.act z = z) := hp.fix_eq ▸ x.2
  exact (Finset.mem_filter.mp hx).2

variable (h : IsModularRealization M C e)
  [MonObj (𝟙_ C ⊞ (e b).repr)] [IsCommMonObj (𝟙_ C ⊞ (e b).repr)]
  [SpecialFrobeniusAlgebra (𝟙_ C ⊞ (e b).repr)]
  {m : (e b).repr ⊗ (e b).repr ≅ 𝟙_ C} (hA : IsBosonAlgebra m)

include h hA

/-- The simple local module associated with a label in `ModularFusionRing.DyslecticCore orb fix`. -/
noncomputable def coreMod (hp : M.IsDyslecticOrbitPartition hb orb fix) :
    ModularFusionRing.DyslecticCore orb fix → LocalMod (𝟙_ C ⊞ (e b).repr)
  | Sum.inl u => freeModLocal h hb hA u.1 (mem_dyslecticLocus_of_mem_orb hp u)
  | Sum.inr p =>
      fixedMod h hb hA p.1.1 (mem_dyslecticLocus_of_mem_fix hp p.1)
        (act_eq_self_of_mem_fix hp p.1) p.2

/-- Every module `coreMod y` is simple in `LocalMod A`. -/
theorem simple_coreMod (hp : M.IsDyslecticOrbitPartition hb orb fix)
    (y : ModularFusionRing.DyslecticCore orb fix) :
    Simple (coreMod h hA hp y) := by
  cases y with
  | inl u =>
    exact simple_freeModLocal_of_ne h hb hA u.1 (mem_dyslecticLocus_of_mem_orb hp u)
      (act_ne_self_of_mem_orb hp u)
  | inr p =>
    exact simple_fixedMod h hb hA p.1.1 (mem_dyslecticLocus_of_mem_fix hp p.1)
      (act_eq_self_of_mem_fix hp p.1) p.2

/-- Map from `DyslecticCore orb fix` to simple isomorphism classes of `LocalMod A`. -/
noncomputable def coreFun (hp : M.IsDyslecticOrbitPartition hb orb fix)
    (y : ModularFusionRing.DyslecticCore orb fix) :
    TauCeti.SimpleClasses (LocalMod (𝟙_ C ⊞ (e b).repr)) :=
  let _ := simple_coreMod h hA hp y
  TauCeti.SimpleClasses.classOf (coreMod h hA hp y)

theorem coreFun_bijective (hp : M.IsDyslecticOrbitPartition hb orb fix) :
    Function.Bijective (coreFun h hA hp) := by
  classical
  have hinl_inr : ∀ (u : orb) (p : fix × Bool),
      TauCeti.simpleMultiplicities (coreMod h hA hp (Sum.inl u)).obj.X ≠
        TauCeti.simpleMultiplicities (coreMod h hA hp (Sum.inr p)).obj.X := by
    intro u p hmult
    have hval : ∀ z : I, z = u.1 ∨ z = hb.act u.1 → p.1.1 = z := by
      intro z hz
      have h1 := congrArg (fun f ↦ f (e z)) hmult
      change TauCeti.simpleMultiplicities
          ((TauCeti.freeMod (𝟙_ C ⊞ (e b).repr)).obj (e u.1).repr).X (e z) =
        TauCeti.simpleMultiplicities (e p.1.1).repr (e z) at h1
      rw [simpleMultiplicities_freeMod_simple h hb u.1 z, TauCeti.simpleMultiplicities_simple,
        TauCeti.SimpleClasses.classOf_repr, Finsupp.single_apply] at h1
      by_contra hne
      have hne' : e p.1.1 ≠ e z := fun h0 ↦ hne (e.injective h0)
      rcases hz with rfl | rfl <;> simp [hne'] at h1
    exact act_ne_self_of_mem_orb hp u
      ((hval _ (Or.inr rfl)).symm.trans (hval _ (Or.inl rfl)))
  constructor
  · intro y₁ y₂ heq
    let _ := simple_coreMod h hA hp y₁
    let _ := simple_coreMod h hA hp y₂
    obtain ⟨iso⟩ := (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp heq
    have hmult : TauCeti.simpleMultiplicities (coreMod h hA hp y₁).obj.X =
        TauCeti.simpleMultiplicities (coreMod h hA hp y₂).obj.X :=
      TauCeti.simpleMultiplicities_eq_of_iso (((isLocal _).ι ⋙ Mod.forget _).mapIso iso)
    cases y₁ with
    | inl u =>
      cases y₂ with
      | inl v =>
        have hu := congrArg (fun f ↦ f (e u.1)) hmult
        change TauCeti.simpleMultiplicities
            ((TauCeti.freeMod (𝟙_ C ⊞ (e b).repr)).obj (e u.1).repr).X (e u.1) =
          TauCeti.simpleMultiplicities
            ((TauCeti.freeMod (𝟙_ C ⊞ (e b).repr)).obj (e v.1).repr).X (e u.1) at hu
        rw [simpleMultiplicities_freeMod_simple h hb u.1 u.1,
          simpleMultiplicities_freeMod_simple h hb v.1 u.1] at hu
        have h1 : u.1 ≠ hb.act u.1 := (act_ne_self_of_mem_orb hp u).symm
        have h2 : u.1 ≠ hb.act v.1 := (act_ne_of_mem_orb hp v u).symm
        simp only [↓reduceIte, h1, h2, add_zero] at hu
        exact congrArg Sum.inl (Subtype.ext (by by_contra hne; simp [hne] at hu))
      | inr p => exact absurd hmult (hinl_inr u p)
    | inr p =>
      cases y₂ with
      | inl v => exact absurd hmult.symm (hinl_inr v p)
      | inr q =>
        have hpq := congrArg (fun f ↦ f (e p.1.1)) hmult
        change TauCeti.simpleMultiplicities (e p.1.1).repr (e p.1.1) =
          TauCeti.simpleMultiplicities (e q.1.1).repr (e p.1.1) at hpq
        rw [TauCeti.simpleMultiplicities_simple, TauCeti.simpleMultiplicities_simple,
          TauCeti.SimpleClasses.classOf_repr, TauCeti.SimpleClasses.classOf_repr,
          Finsupp.single_apply, Finsupp.single_apply] at hpq
        have hfst : p.1 = q.1 := Subtype.ext (by
          by_contra hne
          have hne' : e q.1.1 ≠ e p.1.1 := fun h0 ↦ hne (e.injective h0).symm
          simp [hne'] at hpq)
        cases p with
        | mk px pε =>
          cases q with
          | mk qx qε =>
            dsimp only at hfst; subst hfst
            cases pε <;> cases qε
            · rfl
            · exact absurd ⟨iso⟩ (not_iso_fixedMod_false_true h hb hA px.1
                (mem_dyslecticLocus_of_mem_fix hp px) (act_eq_self_of_mem_fix hp px))
            · exact absurd ⟨iso.symm⟩ (not_iso_fixedMod_false_true h hb hA px.1
                (mem_dyslecticLocus_of_mem_fix hp px) (act_eq_self_of_mem_fix hp px))
            · rfl
  · intro S
    have hnotzero : ¬ IsZero S.repr.obj.X := fun hz ↦
      CategoryTheory.id_ne_zero S.repr (by
        apply ObjectProperty.hom_ext; apply Mod.hom_ext; exact hz.eq_of_src _ _)
    have hne0 : TauCeti.simpleMultiplicities S.repr.obj.X ≠ 0 :=
      mt (TauCeti.simpleMultiplicities_eq_zero_iff S.repr.obj.X).mp hnotzero
    obtain ⟨T, hT⟩ := Finsupp.ne_iff.mp hne0
    let j := e.symm T
    have hj_mult : TauCeti.simpleMultiplicities S.repr.obj.X (e j) ≠ 0 := by
      simpa only [j, Equiv.apply_symm_apply, Finsupp.coe_zero, Pi.zero_apply] using hT
    have hne_hom : ∀ (z : I) (hz : z ∈ M.dyslecticLocus b),
        TauCeti.simpleMultiplicities S.repr.obj.X (e z) ≠ 0 →
        ∃ f : freeModLocal h hb hA z hz ⟶ S.repr, f ≠ 0 := by
      intro z hz hzm
      have hm' : TauCeti.simpleMultiplicities S.repr.obj.X
          (TauCeti.SimpleClasses.classOf (e z).repr) ≠ 0 := by
        simpa only [TauCeti.SimpleClasses.classOf_repr] using hzm
      obtain ⟨g, hg⟩ :=
        (TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff S.repr.obj.X _).mp hm'
      refine ⟨(freeModLocalHomLinearEquiv h hb hA z hz S.repr).symm g, fun hf0 ↦ hg ?_⟩
      have := congrArg (freeModLocalHomLinearEquiv h hb hA z hz S.repr) hf0
      simpa only [LinearEquiv.apply_symm_apply, map_zero] using this
    have hhit : ∀ (y : ModularFusionRing.DyslecticCore orb fix)
        (f : coreMod h hA hp y ⟶ S.repr), f ≠ 0 → coreFun h hA hp y = S := by
      intro y f hf
      let _ := simple_coreMod h hA hp y
      have _ : IsIso f := isIso_of_hom_simple hf
      change TauCeti.SimpleClasses.classOf (coreMod h hA hp y) = S
      rw [← TauCeti.SimpleClasses.classOf_repr S]
      exact (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨asIso f⟩
    have hj_dys : j ∈ M.dyslecticLocus b :=
      mem_dyslecticLocus_of_simpleMultiplicities_ne_zero h hb hA S.repr j hj_mult
    rw [← hp.union_eq, Finset.mem_union, Finset.mem_union] at hj_dys
    rcases hj_dys with (hj_orb | hj_img) | hj_fix
    · obtain ⟨f, hf⟩ := hne_hom j (mem_dyslecticLocus_of_mem_orb hp ⟨j, hj_orb⟩) hj_mult
      exact ⟨Sum.inl ⟨j, hj_orb⟩, hhit _ f hf⟩
    · rcases Finset.mem_image.mp hj_img with ⟨u0, hu0, hu0_eq⟩
      have hu_mult : TauCeti.simpleMultiplicities S.repr.obj.X (e u0) ≠ 0 := by
        rw [← hu0_eq] at hj_mult
        rwa [← simpleMultiplicities_act_eq h hb hA S.repr.obj u0]
      obtain ⟨f, hf⟩ := hne_hom u0 (mem_dyslecticLocus_of_mem_orb hp ⟨u0, hu0⟩) hu_mult
      exact ⟨Sum.inl ⟨u0, hu0⟩, hhit _ f hf⟩
    · let x : fix := ⟨j, hj_fix⟩
      obtain ⟨f, hf⟩ := hne_hom j (mem_dyslecticLocus_of_mem_fix hp x) hj_mult
      obtain ⟨hsplit⟩ := freeModLocal_fixed_iso_biprod h hb hA j
        (mem_dyslecticLocus_of_mem_fix hp x) (act_eq_self_of_mem_fix hp x)
      let f' := hsplit.inv ≫ f
      have hf' : f' ≠ 0 := fun h0 ↦ hf (by
        have := congrArg (hsplit.hom ≫ ·) h0
        simpa only [f', Iso.hom_inv_id_assoc, comp_zero] using this)
      by_cases h0 : biprod.inl ≫ f' ≠ 0
      · exact ⟨Sum.inr (x, false), hhit _ (biprod.inl ≫ f') h0⟩
      · push Not at h0
        have h1 : biprod.inr ≫ f' ≠ 0 := fun h1 ↦
          hf' (biprod.hom_ext' _ _ (by simpa using h0) (by simpa using h1))
        exact ⟨Sum.inr (x, true), hhit _ (biprod.inr ≫ f') h1⟩

/-- Bijection `ModularFusionRing.DyslecticCore orb fix ≃ TauCeti.SimpleClasses (LocalMod A)`. -/
noncomputable def coreEquiv (hp : M.IsDyslecticOrbitPartition hb orb fix) :
    ModularFusionRing.DyslecticCore orb fix ≃
      TauCeti.SimpleClasses (LocalMod (𝟙_ C ⊞ (e b).repr)) :=
  Equiv.ofBijective (coreFun h hA hp) (coreFun_bijective h hA hp)

/-- Canonical isomorphism `(coreEquiv y).repr ≅ coreMod y` in `LocalMod A`. -/
noncomputable def coreEquivReprIso (hp : M.IsDyslecticOrbitPartition hb orb fix)
    (y : ModularFusionRing.DyslecticCore orb fix) :
    (coreEquiv h hA hp y).repr ≅ coreMod h hA hp y :=
  let _ := simple_coreMod h hA hp y
  TauCeti.SimpleClasses.classOfReprIso (coreMod h hA hp y)

/-- `coreEquiv` sends the condensed unit `Sum.inl ⟨M.unit, hunit⟩` to
`classOf (𝟙_ (LocalMod A))`. -/
theorem coreEquiv_unit [Simple (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))]
    (hunit : M.unit ∈ orb) (hp : M.IsDyslecticOrbitPartition hb orb fix) :
    coreEquiv h hA hp (Sum.inl ⟨M.unit, hunit⟩) =
      TauCeti.SimpleClasses.classOf (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr))) := by
  let u : orb := ⟨M.unit, hunit⟩
  have hu_dys : M.unit ∈ M.dyslecticLocus b := mem_dyslecticLocus_of_mem_orb hp u
  let _ : Simple (freeModLocal h hb hA M.unit hu_dys) := simple_coreMod h hA hp (Sum.inl u)
  change TauCeti.SimpleClasses.classOf (freeModLocal h hb hA M.unit hu_dys) = _
  have hu : (e M.unit).repr ≅ 𝟙_ C := by
    rw [h.map_unit]; exact TauCeti.SimpleClasses.classOfReprIso (𝟙_ C)
  let g : (e M.unit).repr ⟶ (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr))).obj.X := hu.hom ≫ biprod.inl
  have hg : g ≠ 0 := by
    intro h0
    have h0' : (hu.hom ≫ biprod.inl : (e M.unit).repr ⟶ 𝟙_ C ⊞ (e b).repr) = 0 := h0
    have h1 := congrArg (fun k ↦ hu.inv ≫ k ≫ biprod.fst) h0'
    simp only [Category.assoc, biprod.inl_fst, Category.comp_id, Iso.inv_hom_id,
      comp_zero, zero_comp] at h1
    exact CategoryTheory.id_ne_zero (𝟙_ C) h1
  let f : freeModLocal h hb hA M.unit hu_dys ⟶ 𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)) :=
    (freeModLocalHomLinearEquiv h hb hA M.unit hu_dys _).symm g
  have hf : f ≠ 0 := by
    intro hf0
    apply hg
    have h1 := congrArg (freeModLocalHomLinearEquiv h hb hA M.unit hu_dys _) hf0
    simpa only [f, LinearEquiv.apply_symm_apply, map_zero] using h1
  have _ : IsIso f := isIso_of_hom_simple hf
  exact (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨asIso f⟩

/-- `coreEquiv` matches quantum dimensions in `LocalMod A` with `M.dyslecticCoreQDim orb fix`. -/
theorem coreEquiv_qdim
    [Fact (pivTwist (𝟙_ C ⊞ (e b).repr) = 𝟙 (𝟙_ C ⊞ (e b).repr))]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)]
    [Simple (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))]
    [FiniteDimensional ℂ
      (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)) ⟶ 𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))]
    (hp : M.IsDyslecticOrbitPartition hb orb fix)
    (y : ModularFusionRing.DyslecticCore orb fix) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))
        (End.of (TauCeti.quantumDim (coreEquiv h hA hp y).repr)) =
      (M.dyslecticCoreQDim orb fix y : ℂ) := by
  rw [TauCeti.quantumDim_congr (coreEquivReprIso h hA hp y)]
  cases y with
  | inl u => exact localQDim_freeModLocal h hb hA u.1 (mem_dyslecticLocus_of_mem_orb hp u)
  | inr p =>
    exact localQDim_fixedMod h hb hA p.1.1 (mem_dyslecticLocus_of_mem_fix hp p.1)
      (act_eq_self_of_mem_fix hp p.1) p.2

/-- `coreEquiv` matches ribbon twists in `LocalMod A` with `M.dyslecticCoreTwist orb fix`. -/
theorem coreEquiv_twist
    [Fact (TauCeti.BalancedCategory.twist.hom.app (𝟙_ C ⊞ (e b).repr) =
      𝟙 (𝟙_ C ⊞ (e b).repr))]
    (hp : M.IsDyslecticOrbitPartition hb orb fix)
    (y : ModularFusionRing.DyslecticCore orb fix) :
    TauCeti.BalancedCategory.twist.hom.app (coreEquiv h hA hp y).repr =
      M.dyslecticCoreTwist orb fix y • 𝟙 (coreEquiv h hA hp y).repr := by
  let iso := coreEquivReprIso h hA hp y
  have hn := TauCeti.BalancedCategory.twist.hom.naturality iso.hom
  dsimp only [Functor.id_obj, Functor.id_map] at hn
  have hmod : TauCeti.BalancedCategory.twist.hom.app (coreMod h hA hp y) =
      M.dyslecticCoreTwist orb fix y • 𝟙 (coreMod h hA hp y) := by
    cases y with
    | inl u => exact twist_freeModLocal h hb hA u.1 (mem_dyslecticLocus_of_mem_orb hp u)
    | inr p =>
      exact twist_fixedMod h hb hA p.1.1 (mem_dyslecticLocus_of_mem_fix hp p.1)
        (act_eq_self_of_mem_fix hp p.1) p.2
  rw [hmod, Linear.comp_smul, Category.comp_id] at hn
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Linear.smul_comp] using
    congrArg (· ≫ iso.inv) hn.symm

end CoreEquiv

end Classification

end DyslecticCondensation

end CategoryTheory
