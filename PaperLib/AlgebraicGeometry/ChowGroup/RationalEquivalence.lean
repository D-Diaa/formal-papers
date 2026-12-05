module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FundamentalCycle
public import PaperLib.AlgebraicGeometry.AlgebraicCycle.Localization
public import PaperLib.AlgebraicGeometry.Chow.HigherChow.Excision
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Chow.DivisorClass
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.TensorProduct.Prod
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
import TauCeti.Topology.LocallyFinite.Basic

/-!
# Linear Universal Properties, Thickening Invariance, Coproduct Additivity, and Top Chow Groups

Structural properties of rational equivalence and Chow groups $\mathrm{CH}_k(X)$ and
$\mathrm{CH}_k(X)_{\mathbb{Q}}$ on canonical scheme-theoretic carriers (Fulton, *Intersection
Theory*, §1.3–1.5, Examples 1.3.1(a)–(b); Stacks Project Section 42.19).

## Main declarations

- `AlgebraicGeometry.Chow.cycleClassLinear`, `liftLinear`, `exact_ratEquiv_cycleClassLinear`,
  `rationalCycleClass`, `rationalLift`, `exact_ratEquiv_rationalCycleClass`,
  `rationalChowGroupEquivRatOfUnique`, `pushforwardLinear`, `equivOfIsoLinear`,
  `rationalEquivOfIso`, `openPullbackLinear`.
- `AlgebraicGeometry.Chow.thickeningLift`, `chowGroupThickeningEquiv`,
  `rationalChowGroupThickeningEquiv`, `chowGroupReducedEquiv`, `rationalChowGroupReducedEquiv`.
- `AlgebraicGeometry.Chow.cyclesClopenPullback`, `chowGroupCoprodEquiv`,
  `rationalChowGroupCoprodEquiv`.
- `AlgebraicGeometry.Chow.chowGroupTopEquivInt`, `rationalChowGroupTopEquivRat`,
  `classGroupEquivChowGroupLinear`, `rationalClassGroupEquivChowGroup`, `fundamentalClass`,
  `closedSubschemeClass`, `fundamentalClass_eq_geometricMultiplicity_smul_pushforward`.
- `AlgebraicGeometry.Chow.dualNumberReduction`, `fundamentalClass_spec_dualNumber_eq_two_smul`,
  `fundamentalClass_spec_dualNumber_ne_pushforward`, `chowGroupCoprodSpecFieldEquivIntProd`,
  `finrank_rationalChowGroup_coprod_spec_field`, `chowGroupSpecPolynomialTopEquivInt`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Order Topology TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open PaperLib.AlgebraicGeometry.HigherChow
open scoped TensorProduct Polynomial

universe u

namespace AlgebraicGeometry.Chow

/-! ### 1. `ℤ`-linear and `ℚ`-linear universal properties and functoriality -/

section LinearUniversal
variable (X : Scheme.{u}) [IsLocallyNoetherian X]

/-- The canonical `ℤ`-linear cycle-class map `Z_k(X) →ₗ[ℤ] CH_k(X)`. -/
noncomputable def cycleClassLinear (k : ℤ) : cyclesOfDimension X k →ₗ[ℤ] ChowGroup X k :=
  cycleClass.toIntLinearMap

@[simp, grind =] lemma cycleClassLinear_apply {k : ℤ} (α : cyclesOfDimension X k) :
    cycleClassLinear X k α = cycleClass α := (rfl)

/-- The `ℤ`-linear cycle-class map `Z_k(X) →ₗ[ℤ] CH_k(X)` is surjective. -/
theorem cycleClassLinear_surjective (k : ℤ) : Function.Surjective (cycleClassLinear X k) :=
  cycleClass_surjective

/-- The presentation `RatEquiv(X, k) → Z_k(X) → CH_k(X)` is exact. -/
theorem exact_ratEquiv_cycleClassLinear (k : ℤ) :
    Function.Exact (RatEquiv X k).subtype.toIntLinearMap (cycleClassLinear X k) := fun α ↦ by
  change cycleClass α = 0 ↔ α ∈ Set.range (RatEquiv X k).subtype; rw [cycleClass_eq_zero_iff]
  exact ⟨fun hα ↦ ⟨⟨α, hα⟩, rfl⟩, fun ⟨β, hβ⟩ ↦ hβ ▸ β.2⟩

section LiftInt
variable {X} {k : ℤ} {M : Type*} [AddCommGroup M]

/-- Universal property of `CH_k(X)` as a `ℤ`-module. -/
noncomputable def liftLinear (f : cyclesOfDimension X k →ₗ[ℤ] M)
    (hf : ∀ α ∈ RatEquiv X k, f α = 0) : ChowGroup X k →ₗ[ℤ] M :=
  (ChowGroup.lift f.toAddMonoidHom fun α hα ↦ hf α hα).toIntLinearMap

@[simp, grind =] lemma liftLinear_cycleClass (f : cyclesOfDimension X k →ₗ[ℤ] M)
    (hf : ∀ α ∈ RatEquiv X k, f α = 0) (α : cyclesOfDimension X k) :
    liftLinear f hf (cycleClass α) = f α := ChowGroup.lift_cycleClass f.toAddMonoidHom _ α

/-- Two `ℤ`-linear maps out of `CH_k(X)` coincide whenever they agree on cycle classes. -/
theorem linearHom_ext {f g : ChowGroup X k →ₗ[ℤ] M}
    (h : f.comp (cycleClassLinear X k) = g.comp (cycleClassLinear X k)) : f = g := by
  ext c; obtain ⟨α, rfl⟩ := cycleClass_surjective c; exact LinearMap.congr_fun h α
end LiftInt

variable {X} in
private lemma rationalChowGroup_linearMap_ext {k : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    {f g : rationalChowGroup X k →ₗ[ℚ] V}
    (h : ∀ c : ChowGroup X k, f (1 ⊗ₜ[ℤ] c) = g (1 ⊗ₜ[ℤ] c)) : f = g := by
  let f' : (ℚ ⊗[ℤ] ChowGroup X k) →ₗ[ℚ] V := f; let g' : (ℚ ⊗[ℤ] ChowGroup X k) →ₗ[ℚ] V := g
  refine LinearMap.ext fun z ↦ show f' z = g' z from ?_
  induction z using TensorProduct.inductionOn with
  | tmul q c =>
    rw [show q ⊗ₜ[ℤ] c = q • (1 ⊗ₜ[ℤ] c) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, map_smul]; exact congrArg (q • ·) (h c)
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

/-- The canonical `ℚ`-linear cycle-class map `ℚ ⊗[ℤ] Z_k(X) →ₗ[ℚ] CH_k(X)_ℚ`. -/
noncomputable def rationalCycleClass (k : ℤ) :
    (ℚ ⊗[ℤ] cyclesOfDimension X k) →ₗ[ℚ] rationalChowGroup X k :=
  (cycleClassLinear X k).baseChange ℚ

@[simp, grind =] lemma rationalCycleClass_tmul {k : ℤ} (q : ℚ) (α : cyclesOfDimension X k) :
    rationalCycleClass X k (q ⊗ₜ[ℤ] α) = q ⊗ₜ[ℤ] cycleClass α := (rfl)

/-- The rationalized cycle-class map `ℚ ⊗[ℤ] Z_k(X) →ₗ[ℚ] CH_k(X)_ℚ` is surjective. -/
theorem rationalCycleClass_surjective (k : ℤ) : Function.Surjective (rationalCycleClass X k) :=
  LinearMap.baseChange_surjective ℚ (cycleClassLinear_surjective X k)

/-- Flatness of `ℚ` over `ℤ` gives exactness of `ℚ ⊗ RatEquiv(X, k) → ℚ ⊗ Z_k(X) → CH_k(X)_ℚ`. -/
theorem exact_ratEquiv_rationalCycleClass (k : ℤ) :
    Function.Exact ((RatEquiv X k).subtype.toIntLinearMap.baseChange ℚ) (rationalCycleClass X k) :=
  Module.Flat.lTensor_exact ℚ (exact_ratEquiv_cycleClassLinear X k)

section LiftRat
variable {X} {k : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V]

private noncomputable def rationalLiftAux (f : (ℚ ⊗[ℤ] cyclesOfDimension X k) →ₗ[ℚ] V) :
    cyclesOfDimension X k →ₗ[ℤ] V :=
  { toFun α := f (1 ⊗ₜ[ℤ] α), map_add' _ _ := by rw [TensorProduct.tmul_add, map_add]
    map_smul' _ _ := by simp [TensorProduct.tmul_smul, map_zsmul] }

/-- Universal property of `CH_k(X)_ℚ` for `ℚ`-linear maps vanishing on `1 ⊗ RatEquiv X k`. -/
noncomputable def rationalLift (f : (ℚ ⊗[ℤ] cyclesOfDimension X k) →ₗ[ℚ] V)
    (hf : ∀ α ∈ RatEquiv X k, f (1 ⊗ₜ[ℤ] α) = 0) : rationalChowGroup X k →ₗ[ℚ] V :=
  (liftLinear (rationalLiftAux f) hf).liftBaseChange ℚ

@[simp, grind =] lemma rationalLift_tmul (f : (ℚ ⊗[ℤ] cyclesOfDimension X k) →ₗ[ℚ] V)
    (hf : ∀ α ∈ RatEquiv X k, f (1 ⊗ₜ[ℤ] α) = 0) (q : ℚ) (α : cyclesOfDimension X k) :
    rationalLift f hf (q ⊗ₜ[ℤ] cycleClass α) = f (q ⊗ₜ[ℤ] α) := by
  have hf' : ∀ β ∈ RatEquiv X k, rationalLiftAux f β = 0 := hf
  change q • liftLinear (rationalLiftAux f) hf' (cycleClass α) = f (q ⊗ₜ[ℤ] α)
  rw [liftLinear_cycleClass]; change q • f (1 ⊗ₜ[ℤ] α) = f (q ⊗ₜ[ℤ] α)
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Evaluation of `rationalLift f hf` on `rationalCycleClass X k x`. -/
@[simp, grind =] theorem rationalLift_rationalCycleClass
    (f : (ℚ ⊗[ℤ] cyclesOfDimension X k) →ₗ[ℚ] V) (hf : ∀ α ∈ RatEquiv X k, f (1 ⊗ₜ[ℤ] α) = 0)
    (x : ℚ ⊗[ℤ] cyclesOfDimension X k) : rationalLift f hf (rationalCycleClass X k x) = f x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => rw [rationalCycleClass_tmul, rationalLift_tmul]
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Two `ℚ`-linear maps out of `CH_k(X)_ℚ` coincide if they agree on rational cycle classes. -/
theorem rationalHom_ext {f g : rationalChowGroup X k →ₗ[ℚ] V}
    (h : f.comp (rationalCycleClass X k) = g.comp (rationalCycleClass X k)) : f = g := by
  ext x; obtain ⟨y, rfl⟩ := rationalCycleClass_surjective X k x; exact LinearMap.congr_fun h y
end LiftRat

/-- If `CH_k(X)` is trivial (`Subsingleton`), then `CH_k(X)_ℚ` is also trivial. -/
theorem rationalChowGroup_subsingleton_of_subsingleton {k : ℤ} [Subsingleton (ChowGroup X k)] :
    Subsingleton (rationalChowGroup X k) :=
  have h0 : ∀ z : ℚ ⊗[ℤ] ChowGroup X k, z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ c => rw [Subsingleton.elim c 0, TensorProduct.tmul_zero]
    | add _ _ hx hy => rw [hx, hy, add_zero]
  ⟨fun a b ↦ (h0 a).trans (h0 b).symm⟩

/-- Rationalized Chow groups vanish in negative dimension. -/
theorem rationalChowGroup_subsingleton_of_neg {k : ℤ} (hk : k < 0) :
    Subsingleton (rationalChowGroup X k) :=
  have := ChowGroup.subsingleton_of_neg X hk; rationalChowGroup_subsingleton_of_subsingleton X

/-- On a locally Noetherian scheme `X` with a unique point, `CH_0(X)_ℚ ≃ₗ[ℚ] ℚ`. -/
noncomputable def rationalChowGroupEquivRatOfUnique [Unique X] :
    rationalChowGroup X 0 ≃ₗ[ℚ] ℚ :=
  (LinearEquiv.baseChange ℤ ℚ _ _ (ChowGroup.equivIntOfUnique X).toIntLinearEquiv).trans
    (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ)

@[simp, grind =] lemma rationalChowGroupEquivRatOfUnique_tmul [Unique X] (q : ℚ)
    (α : cyclesOfDimension X 0) : rationalChowGroupEquivRatOfUnique X (q ⊗ₜ[ℤ] cycleClass α) =
      q * ((α : AlgebraicCycle X ℤ) default : ℚ) := by
  change (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ)
    ((LinearEquiv.baseChange ℤ ℚ _ _ (ChowGroup.equivIntOfUnique X).toIntLinearEquiv)
      (q ⊗ₜ[ℤ] cycleClass α)) = _
  rw [LinearEquiv.baseChange_tmul, AddEquiv.coe_toIntLinearEquiv,
    ChowGroup.equivIntOfUnique_cycleClass, TensorProduct.AlgebraTensorModule.rid_tmul,
    zsmul_eq_mul, mul_comm]
end LinearUniversal

section LinearFunctoriality
variable {Z X Y : Scheme.{u}} [IsLocallyNoetherian Z] [IsLocallyNoetherian X]
  [IsLocallyNoetherian Y]

/-- Closed-immersion pushforward `i_* : CH_k(Z) →ₗ[ℤ] CH_k(X)` as a `ℤ`-linear map. -/
noncomputable def pushforwardLinear (i : Z ⟶ X) [IsClosedImmersion i] (k : ℤ) :
    ChowGroup Z k →ₗ[ℤ] ChowGroup X k := (ChowGroup.pushforward i (k := k)).toIntLinearMap

@[simp, grind =] lemma pushforwardLinear_apply (i : Z ⟶ X) [IsClosedImmersion i] (k : ℤ)
    (a : ChowGroup Z k) : pushforwardLinear i k a = ChowGroup.pushforward i a := (rfl)

variable (X) in
@[simp] theorem pushforwardLinear_id (k : ℤ) : pushforwardLinear (𝟙 X) k = LinearMap.id := by
  ext; simp

/-- Linearized closed-immersion pushforward is covariantly functorial. -/
theorem pushforwardLinear_comp (i' : Z ⟶ X) (i : X ⟶ Y) [IsClosedImmersion i']
    [IsClosedImmersion i] (k : ℤ) :
    pushforwardLinear (i' ≫ i) k = (pushforwardLinear i k).comp (pushforwardLinear i' k) := by
  ext a; exact DFunLike.congr_fun (ChowGroup.pushforward_comp (i := i) i') a

/-- Scheme isomorphism equivalence `CH_k(Z) ≃ₗ[ℤ] CH_k(X)` as a `ℤ`-linear equivalence. -/
noncomputable def equivOfIsoLinear (e : Z ≅ X) (k : ℤ) : ChowGroup Z k ≃ₗ[ℤ] ChowGroup X k :=
  (ChowGroup.equivOfIso e (k := k)).toIntLinearEquiv

@[simp, grind =] lemma equivOfIsoLinear_apply (e : Z ≅ X) (k : ℤ) (a : ChowGroup Z k) :
    equivOfIsoLinear e k a = ChowGroup.pushforward e.hom a := ChowGroup.equivOfIso_apply e a

@[simp, grind =] lemma equivOfIsoLinear_symm_apply (e : Z ≅ X) (k : ℤ) (a : ChowGroup X k) :
    (equivOfIsoLinear e k).symm a = ChowGroup.pushforward e.inv a :=
  ChowGroup.equivOfIso_symm_apply e a

/-- A scheme isomorphism `e : Z ≅ X` induces `CH_k(Z)_ℚ ≃ₗ[ℚ] CH_k(X)_ℚ`. -/
noncomputable def rationalEquivOfIso (e : Z ≅ X) (k : ℤ) :
    rationalChowGroup Z k ≃ₗ[ℚ] rationalChowGroup X k :=
  LinearEquiv.ofLinearMap (rationalPushforward e.hom k) (rationalPushforward e.inv k)
    (rationalChowGroup_linearMap_ext fun c ↦ by
      change rationalPushforward e.hom k (rationalPushforward e.inv k (1 ⊗ₜ[ℤ] c)) = 1 ⊗ₜ[ℤ] c
      rw [rationalPushforward_one_tmul, rationalPushforward_one_tmul, ← ChowGroup.equivOfIso_apply,
        ← ChowGroup.equivOfIso_symm_apply, AddEquiv.apply_symm_apply])
    (rationalChowGroup_linearMap_ext fun c ↦ by
      change rationalPushforward e.inv k (rationalPushforward e.hom k (1 ⊗ₜ[ℤ] c)) = 1 ⊗ₜ[ℤ] c
      rw [rationalPushforward_one_tmul, rationalPushforward_one_tmul, ← ChowGroup.equivOfIso_apply,
        ← ChowGroup.equivOfIso_symm_apply, AddEquiv.symm_apply_apply])

@[simp, grind =] lemma rationalEquivOfIso_apply (e : Z ≅ X) (k : ℤ) (a : rationalChowGroup Z k) :
    rationalEquivOfIso e k a = rationalPushforward e.hom k a := (rfl)

@[simp, grind =] lemma rationalEquivOfIso_symm_apply (e : Z ≅ X) (k : ℤ)
    (a : rationalChowGroup X k) :
    (rationalEquivOfIso e k).symm a = rationalPushforward e.inv k a := (rfl)

section OpenPullback
variable (κ : Type u) [Field κ] {U : Scheme.{u}}
  [Scheme.Over U (Spec (.of κ))] [Scheme.Over X (Spec (.of κ))] [Scheme.Over Y (Spec (.of κ))]
  [LocallyOfFiniteType (U ↘ Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of κ))] [IsLocallyNoetherian U]

/-- Open-immersion pullback `j^* : CH_k(X) →ₗ[ℤ] CH_k(U)` as a `ℤ`-linear map. -/
noncomputable def openPullbackLinear (j : U ⟶ X) [Scheme.Hom.IsOver j (Spec (.of κ))]
    [IsOpenImmersion j] (k : ℤ) : ChowGroup X k →ₗ[ℤ] ChowGroup U k :=
  (ChowGroup.openPullback κ j (n := k)).toIntLinearMap

@[simp, grind =] lemma openPullbackLinear_apply (j : U ⟶ X) [Scheme.Hom.IsOver j (Spec (.of κ))]
    [IsOpenImmersion j] (k : ℤ) (a : ChowGroup X k) :
    openPullbackLinear κ j k a = ChowGroup.openPullback κ j a := (rfl)

@[simp] theorem openPullbackLinear_id (k : ℤ) : openPullbackLinear κ (𝟙 X) k = LinearMap.id := by
  ext; simp

/-- Linearized open-immersion pullback is contravariantly functorial. -/
theorem openPullbackLinear_comp (j : U ⟶ X) (j' : X ⟶ Y) [Scheme.Hom.IsOver j (Spec (.of κ))]
    [Scheme.Hom.IsOver j' (Spec (.of κ))] [IsOpenImmersion j] [IsOpenImmersion j'] (k : ℤ) :
    openPullbackLinear κ (j ≫ j') k =
      (openPullbackLinear κ j k).comp (openPullbackLinear κ j' k) := by
  ext a; exact DFunLike.congr_fun (ChowGroup.openPullback_comp κ j j') a
end OpenPullback
end LinearFunctoriality

/-! ### 2. Thickening and reduced-scheme invariance (Fulton Example 1.3.1(a)) -/

/-- Every morphism `f : W ⟶ X` from a reduced scheme kills the nilradical ideal sheaf of `X`. -/
theorem nilradical_le_ker_of_isReduced {W X : Scheme.{u}} [IsReduced W] (f : W ⟶ X) :
    X.nilradical ≤ f.ker := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_top]
  exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset f (Set.subset_univ _)

section ThickeningLift
variable {W Z X : Scheme.{u}} [IsReduced W] (i : Z ⟶ X) [IsThickening i] (f : W ⟶ X)

/-- Unique lift of a morphism from a reduced scheme through a thickening `i : Z ⟶ X`. -/
noncomputable def thickeningLift : W ⟶ Z :=
  IsClosedImmersion.lift i f <|
    ((isThickening_iff_ker_le_nilradical i).mp inferInstance).trans
      (nilradical_le_ker_of_isReduced f)

@[reassoc (attr := simp)] theorem thickeningLift_comp : thickeningLift i f ≫ i = f :=
  IsClosedImmersion.lift_fac i f _

/-- Uniqueness of the factorization of a reduced morphism through a thickening. -/
theorem thickeningLift_unique {g : W ⟶ Z} (hg : g ≫ i = f) : g = thickeningLift i f :=
  (cancel_mono i).mp (hg.trans (thickeningLift_comp i f).symm)

/-- Lifting a closed immersion from a reduced scheme through a thickening is a closed immersion. -/
theorem isClosedImmersion_thickeningLift [IsClosedImmersion f] :
    IsClosedImmersion (thickeningLift i f) := by
  have : IsClosedImmersion (thickeningLift i f ≫ i) := by rw [thickeningLift_comp]; infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion (thickeningLift i f) i
end ThickeningLift

/-- The canonical inclusion `X_red = V(nilradical X) ⟶ X` is a thickening. -/
scoped instance instIsThickeningNilradicalSubschemeι (X : Scheme.{u}) :
    IsThickening X.nilradical.subschemeι :=
  (isThickening_iff_ker_le_nilradical X.nilradical.subschemeι).mpr (by simp)

/-- The nilradical closed subscheme `X_red = V(nilradical X)` is reduced. -/
theorem isReduced_nilradical_subscheme (X : Scheme.{u}) : IsReduced X.nilradical.subscheme := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_top]
  exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal ⊤

/-- Along a thickening `i : Z ⟶ X`, cycle pushforward `i_* : Z_k(Z) →+ Z_k(X)` is bijective. -/
theorem cyclesPushforward_bijective_of_isThickening {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsThickening i] (k : ℤ) : Function.Bijective (cyclesPushforward i (k := k)) :=
  ⟨cyclesPushforward_injective, fun _ ↦ mem_range_cyclesPushforward_iff.mpr <| by
    rw [Set.range_eq_univ.mpr i.surjective]; exact Set.subset_univ _⟩

section ThickeningChow
variable {Z X : Scheme.{u}} [IsLocallyNoetherian Z] [IsLocallyNoetherian X]
  (i : Z ⟶ X) [IsThickening i]

/-- Along a thickening `i : Z ⟶ X`, `i_* α ∈ RatEquiv X k ↔ α ∈ RatEquiv Z k`. -/
theorem cyclesPushforward_mem_ratEquiv_iff_of_isThickening {k : ℤ} {α : cyclesOfDimension Z k} :
    cyclesPushforward i α ∈ RatEquiv X k ↔ α ∈ RatEquiv Z k := by
  refine ⟨fun hα ↦ ?_, cyclesPushforward_mem_ratEquiv i⟩
  obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hα
  let F' : RatEquivFamily Z k :=
    { ι := F.ι, W := F.W, i j := thickeningLift i (F.i j)
      isClosedImmersion j := isClosedImmersion_thickeningLift i (F.i j)
      isIntegral := F.isIntegral, genericPoint_mem := F.genericPoint_mem, r := F.r
      locallyFinite z := by
        obtain ⟨t, ht, hfin⟩ := F.locallyFinite (i z)
        refine ⟨i ⁻¹' t, i.continuous.continuousAt.preimage_mem_nhds ht, hfin.subset ?_⟩
        rintro j ⟨z', ⟨w, hw⟩, hz't⟩
        exact ⟨i z', ⟨w, by rw [← thickeningLift_comp i (F.i j), Scheme.Hom.comp_apply, hw]⟩,
          hz't⟩ }
  refine mem_ratEquiv_iff.mpr ⟨F', AlgebraicCycle.map_height_injective_of_isClosedImmersion i ?_⟩
  rw [← coe_cyclesPushforward, ← hF]; ext x; obtain ⟨z, rfl⟩ := i.surjective x
  rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion, RatEquivFamily.cycle_apply,
    RatEquivFamily.cycle_apply]
  refine finsum_congr fun j ↦ ?_
  by_cases hz : z ∈ Set.range (F'.i j)
  · obtain ⟨w, rfl⟩ := hz
    have h : i (F'.i j w) = F.i j w := by
      rw [← Scheme.Hom.comp_apply]; exact congrArg (· w) (thickeningLift_comp i (F.i j))
    rw [h, F'.component_apply j w, F.component_apply j w]
  · rw [F'.component_apply_eq_zero_of_notMem_range j hz,
      F.component_apply_eq_zero_of_notMem_range j]
    rintro ⟨w, hw⟩; exact hz ⟨w, i.isClosedEmbedding.injective <| by
      rw [← Scheme.Hom.comp_apply, thickeningLift_comp]; exact hw⟩

/-- **Thickening invariance of Chow groups (Fulton Example 1.3.1(a)):** `CH_k(Z) ≃ₗ[ℤ] CH_k(X)`. -/
noncomputable def chowGroupThickeningEquiv (k : ℤ) : ChowGroup Z k ≃ₗ[ℤ] ChowGroup X k :=
  LinearEquiv.ofBijective (pushforwardLinear i k)
    ⟨(injective_iff_map_eq_zero _).mpr fun c hc ↦ by
        obtain ⟨α, rfl⟩ := cycleClass_surjective c
        rw [pushforwardLinear_apply, ChowGroup.pushforward_cycleClass, cycleClass_eq_zero_iff,
          cyclesPushforward_mem_ratEquiv_iff_of_isThickening] at hc
        exact cycleClass_eq_zero_iff.mpr hc,
     fun c ↦ by
        obtain ⟨β, rfl⟩ := cycleClass_surjective c
        obtain ⟨α, rfl⟩ := (cyclesPushforward_bijective_of_isThickening i k).2 β
        exact ⟨cycleClass α, ChowGroup.pushforward_cycleClass α⟩⟩

@[simp, grind =] lemma chowGroupThickeningEquiv_apply (k : ℤ) (a : ChowGroup Z k) :
    chowGroupThickeningEquiv i k a = ChowGroup.pushforward i a := (rfl)

/-- On cycle classes, `chowGroupThickeningEquiv i k` pushes forward along `i`. -/
theorem chowGroupThickeningEquiv_cycleClass (k : ℤ) (α : cyclesOfDimension Z k) :
    chowGroupThickeningEquiv i k (cycleClass α) = cycleClass (cyclesPushforward i α) :=
  ChowGroup.pushforward_cycleClass α

/-- **Thickening invariance of rational Chow groups:** `CH_k(Z)_ℚ ≃ₗ[ℚ] CH_k(X)_ℚ`. -/
noncomputable def rationalChowGroupThickeningEquiv (k : ℤ) :
    rationalChowGroup Z k ≃ₗ[ℚ] rationalChowGroup X k :=
  LinearEquiv.baseChange ℤ ℚ _ _ (chowGroupThickeningEquiv i k)

@[simp, grind =] lemma rationalChowGroupThickeningEquiv_apply (k : ℤ)
    (a : rationalChowGroup Z k) :
    rationalChowGroupThickeningEquiv i k a = rationalPushforward i k a := (rfl)
end ThickeningChow

/-- **Reduced-scheme invariance (Fulton Example 1.3.1(a)):** `CH_k(X_red) ≃ₗ[ℤ] CH_k(X)`. -/
noncomputable def chowGroupReducedEquiv (X : Scheme.{u}) [IsLocallyNoetherian X] (k : ℤ) :
    ChowGroup X.nilradical.subscheme k ≃ₗ[ℤ] ChowGroup X k :=
  chowGroupThickeningEquiv X.nilradical.subschemeι k

@[simp, grind =] lemma chowGroupReducedEquiv_apply (X : Scheme.{u}) [IsLocallyNoetherian X]
    (k : ℤ) (a : ChowGroup X.nilradical.subscheme k) :
    chowGroupReducedEquiv X k a = ChowGroup.pushforward X.nilradical.subschemeι a := (rfl)

/-- **Reduced-scheme invariance of rational Chow groups:** `CH_k(X_red)_ℚ ≃ₗ[ℚ] CH_k(X)_ℚ`. -/
noncomputable def rationalChowGroupReducedEquiv (X : Scheme.{u}) [IsLocallyNoetherian X] (k : ℤ) :
    rationalChowGroup X.nilradical.subscheme k ≃ₗ[ℚ] rationalChowGroup X k :=
  rationalChowGroupThickeningEquiv X.nilradical.subschemeι k

@[simp, grind =] lemma rationalChowGroupReducedEquiv_apply (X : Scheme.{u}) [IsLocallyNoetherian X]
    (k : ℤ) (a : rationalChowGroup X.nilradical.subscheme k) :
    rationalChowGroupReducedEquiv X k a = rationalPushforward X.nilradical.subschemeι k a := (rfl)

/-! ### 3. Disjoint-union / binary coproduct additivity (Fulton Example 1.3.1(b)) -/

/-- The binary coproduct of two locally Noetherian schemes is locally Noetherian. -/
scoped instance instIsLocallyNoetherianCoprod (X Y : Scheme.{u}) [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] : IsLocallyNoetherian (X ⨿ Y) :=
  (isLocallyNoetherian_iff_openCover (coprodOpenCover.{u, 0} X Y)).mpr fun i ↦ by
    rcases i with _ | _ <;> dsimp [coprodOpenCover] <;> infer_instance

/-- The left coproduct injection `coprod.inl : X ⟶ X ⨿ Y` is a closed immersion. -/
scoped instance instIsClosedImmersionCoprodInl (X Y : Scheme.{u}) :
    IsClosedImmersion (coprod.inl : X ⟶ X ⨿ Y) :=
  IsClosedImmersion.of_isPreimmersion _ <| by
    rw [(isCompl_range_inl_inr X Y).eq_compl]
    exact (coprod.inr : Y ⟶ X ⨿ Y).isOpenEmbedding.isOpen_range.isClosed_compl

/-- The right coproduct injection `coprod.inr : Y ⟶ X ⨿ Y` is a closed immersion. -/
scoped instance instIsClosedImmersionCoprodInr (X Y : Scheme.{u}) :
    IsClosedImmersion (coprod.inr : Y ⟶ X ⨿ Y) :=
  IsClosedImmersion.of_isPreimmersion _ <| by
    rw [(isCompl_range_inl_inr X Y).symm.eq_compl]
    exact (coprod.inl : X ⟶ X ⨿ Y).isOpenEmbedding.isOpen_range.isClosed_compl

section ClopenPullback
variable {U S : Scheme.{u}} (j : U ⟶ S) [IsClosedImmersion j]

/-- Graded cycle restriction along a closed immersion `j : U ⟶ S`, preserving height without any
base-field assumption (and preserving rational equivalence when `j` is clopen). -/
noncomputable def cyclesClopenPullback (k : ℤ) :
    cyclesOfDimension S k →+ cyclesOfDimension U k :=
  AddMonoidHom.mk' (fun γ ↦
    ⟨{ toFun u := (γ : AlgebraicCycle S ℤ) (j u), supportWithinDomain' := Set.subset_univ _
       supportLocallyFiniteWithinDomain' u _ := by
         obtain ⟨t, ht, hfin⟩ := (γ : AlgebraicCycle S ℤ).supportLocallyFiniteWithinDomain'
           (j u) (Set.mem_univ _)
         exact ⟨j ⁻¹' t, j.continuous.continuousAt.preimage_mem_nhds ht,
           (hfin.preimage j.isClosedEmbedding.injective.injOn).subset fun _ hz ↦ hz⟩ }, by
      rw [mem_cyclesOfDimension_iff]; exact fun u hu ↦ by
        simpa only [mem_pointsOfDimension, Scheme.Hom.height_apply_eq_height j] using
          mem_cyclesOfDimension_iff.mp γ.2 hu⟩)
    fun _ _ ↦ Subtype.ext (by ext u; rfl)

@[simp, grind =] lemma cyclesClopenPullback_apply (k : ℤ) (γ : cyclesOfDimension S k) (u : U) :
    (cyclesClopenPullback j k γ : AlgebraicCycle U ℤ) u = (γ : AlgebraicCycle S ℤ) (j u) := (rfl)

private lemma range_subset_of_genericPoint_mem_closed {W S : Scheme.{u}} [IrreducibleSpace W]
    (f : W ⟶ S) {C : Set S} (hC : IsClosed C) (hgen : f (genericPoint W) ∈ C) :
    Set.range f ⊆ C := by
  rintro _ ⟨w, rfl⟩; exact ((genericPoint_specializes w).map f.continuous).mem_closed hC hgen

private lemma finsum_subtype_eq_of_zero_off {ι : Type*} {p : ι → Prop} {g : {m : ι // p m} → ℤ}
    {f : ι → ℤ} (hfin : (Function.support f).Finite)
    (heq : ∀ m, g m = f m.1) (hoff : ∀ m, ¬ p m → f m = 0) :
    (∑ᶠ m : {m : ι // p m}, g m) = ∑ᶠ m : ι, f m := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset.subtype p) (fun m hm ↦ by
      rw [Finset.mem_coe, Finset.mem_subtype, Set.Finite.mem_toFinset]
      rwa [Function.mem_support, heq] at hm),
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (fun _ hm ↦ hfin.mem_toFinset.mpr hm)]
  exact Finset.sum_bij (fun m _ ↦ m.1) (fun _ hm ↦ Finset.mem_subtype.mp hm)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun m hm ↦ ⟨⟨m, by by_contra hnot; exact (hfin.mem_toFinset.mp hm) (hoff m hnot)⟩,
      Finset.mem_subtype.mpr hm, rfl⟩) fun m _ ↦ heq m

variable [IsOpenImmersion j] [IsLocallyNoetherian U] [IsLocallyNoetherian S]

/-- Clopen cycle restriction preserves rational equivalence to zero. -/
theorem cyclesClopenPullback_mem_ratEquiv {k : ℤ} {γ : cyclesOfDimension S k}
    (hγ : γ ∈ RatEquiv S k) : cyclesClopenPullback j k γ ∈ RatEquiv U k := by
  obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hγ
  have hsub : ∀ m : {m : F.ι // F.i m (genericPoint (F.W m)) ∈ Set.range j},
      Set.range (F.i m.1) ⊆ Set.range j := fun m ↦
    range_subset_of_genericPoint_mem_closed (F.i m.1) j.isClosedEmbedding.isClosed_range m.2
  let F' : RatEquivFamily U k :=
    { ι := {m : F.ι // F.i m (genericPoint (F.W m)) ∈ Set.range j}
      W m := F.W m.1, i m := IsOpenImmersion.lift j (F.i m.1) (hsub m)
      isClosedImmersion m := by
        have : IsClosedImmersion (IsOpenImmersion.lift j (F.i m.1) (hsub m) ≫ j) := by
          rw [IsOpenImmersion.lift_fac]; exact F.isClosedImmersion m.1
        exact IsClosedImmersion.of_comp_isClosedImmersion _ j
      isIntegral m := F.isIntegral m.1, genericPoint_mem m := F.genericPoint_mem m.1, r m := F.r m.1
      locallyFinite u := by
        obtain ⟨t, ht, hfin⟩ := F.locallyFinite (j u)
        refine ⟨j ⁻¹' t, j.continuous.continuousAt.preimage_mem_nhds ht,
          (hfin.preimage Subtype.val_injective.injOn).subset ?_⟩
        rintro m ⟨u', ⟨w, hw⟩, hu't⟩
        exact ⟨j u', ⟨w, by rw [← hw, ← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]⟩, hu't⟩ }
  refine mem_ratEquiv_iff.mpr ⟨F', ?_⟩
  ext u
  rw [RatEquivFamily.cycle_apply, cyclesClopenPullback_apply, ← hF, RatEquivFamily.cycle_apply]
  refine finsum_subtype_eq_of_zero_off (F.locallyFinite_support_component.point_finite (j u))
    (fun m ↦ ?_) (fun m hnot ↦ F.component_apply_eq_zero_of_notMem_range m fun ⟨w, hw⟩ ↦
      range_subset_of_genericPoint_mem_closed (F.i m)
        j.isOpenEmbedding.isOpen_range.isClosed_compl hnot ⟨w, hw⟩ ⟨u, rfl⟩)
  have hcomm : ∀ w : F.W m.1, j (F'.i m w) = F.i m.1 w := fun w ↦ by
    change (IsOpenImmersion.lift j (F.i m.1) (hsub m) ≫ j) w = F.i m.1 w
    rw [IsOpenImmersion.lift_fac]
  by_cases hu : u ∈ Set.range (F'.i m)
  · obtain ⟨w, rfl⟩ := hu; rw [hcomm w, F'.component_apply m w, F.component_apply m.1 w]
  · rw [F'.component_apply_eq_zero_of_notMem_range m hu,
      F.component_apply_eq_zero_of_notMem_range m.1]
    rintro ⟨w, hw⟩; exact hu ⟨w, j.isClosedEmbedding.injective ((hcomm w).trans hw)⟩

private noncomputable def chowGroupClopenPullback (k : ℤ) : ChowGroup S k →ₗ[ℤ] ChowGroup U k :=
  liftLinear ((cycleClassLinear U k).comp (cyclesClopenPullback j k).toIntLinearMap) fun _ hγ ↦ by
    simp [cyclesClopenPullback_mem_ratEquiv j hγ]

private lemma chowGroupClopenPullback_pushforward_self (k : ℤ) (a : ChowGroup U k) :
    chowGroupClopenPullback j k (ChowGroup.pushforward j a) = a := by
  obtain ⟨α, rfl⟩ := cycleClass_surjective a
  rw [ChowGroup.pushforward_cycleClass, chowGroupClopenPullback, liftLinear_cycleClass]
  exact congrArg cycleClass (by ext u; simp)

private lemma chowGroupClopenPullback_pushforward_disjoint {V : Scheme.{u}} [IsLocallyNoetherian V]
    (i : V ⟶ S) [IsClosedImmersion i] (hdisj : Disjoint (Set.range j) (Set.range i)) (k : ℤ)
    (b : ChowGroup V k) : chowGroupClopenPullback j k (ChowGroup.pushforward i b) = 0 := by
  obtain ⟨β, rfl⟩ := cycleClass_surjective b
  rw [ChowGroup.pushforward_cycleClass, chowGroupClopenPullback, liftLinear_cycleClass]
  change cycleClass (cyclesClopenPullback j k (cyclesPushforward i β)) = 0
  rw [show cyclesClopenPullback j k (cyclesPushforward i β) = 0 by
    ext u; rw [cyclesClopenPullback_apply,
      cyclesPushforward_apply_of_notMem_range _ (Set.disjoint_left.mp hdisj ⟨u, rfl⟩)]; rfl,
    map_zero]
end ClopenPullback

section CoprodEquiv
variable (X Y : Scheme.{u}) [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (k : ℤ)

/-- **Binary coproduct additivity (Fulton Example 1.3.1(b)):**
`(CH_k(X) × CH_k(Y)) ≃ₗ[ℤ] CH_k(X ⨿ Y)`. -/
noncomputable def chowGroupCoprodEquiv :
    (ChowGroup X k × ChowGroup Y k) ≃ₗ[ℤ] ChowGroup (X ⨿ Y) k :=
  LinearEquiv.ofLinearMap
    ((pushforwardLinear (coprod.inl : X ⟶ X ⨿ Y) k).coprod
      (pushforwardLinear (coprod.inr : Y ⟶ X ⨿ Y) k))
    (LinearMap.prod (chowGroupClopenPullback (coprod.inl : X ⟶ X ⨿ Y) k)
      (chowGroupClopenPullback (coprod.inr : Y ⟶ X ⨿ Y) k))
    (linearHom_ext <| by
      ext γ
      change ChowGroup.pushforward (coprod.inl : X ⟶ X ⨿ Y)
          (chowGroupClopenPullback coprod.inl k (cycleClass γ)) +
        ChowGroup.pushforward (coprod.inr : Y ⟶ X ⨿ Y)
          (chowGroupClopenPullback coprod.inr k (cycleClass γ)) = cycleClass γ
      simp only [chowGroupClopenPullback, liftLinear_cycleClass, LinearMap.comp_apply,
        AddMonoidHom.coe_toIntLinearMap, cycleClassLinear_apply, ChowGroup.pushforward_cycleClass,
        ← map_add]
      refine congrArg cycleClass (Subtype.ext ?_)
      ext z; obtain ⟨x | y, rfl⟩ := (coprodMk X Y).surjective z
      · rw [coprodMk_inl, AddSubgroup.coe_add, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
          cyclesPushforward_apply, cyclesClopenPullback_apply,
          cyclesPushforward_apply_of_notMem_range _
            (Set.disjoint_left.mp (isCompl_range_inl_inr X Y).disjoint ⟨x, rfl⟩), add_zero]
      · rw [coprodMk_inr, AddSubgroup.coe_add, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
          cyclesPushforward_apply_of_notMem_range _
            (Set.disjoint_right.mp (isCompl_range_inl_inr X Y).disjoint ⟨y, rfl⟩),
          cyclesPushforward_apply, cyclesClopenPullback_apply, zero_add])
    (LinearMap.ext fun ⟨a, b⟩ ↦ Prod.ext
      (by
        change chowGroupClopenPullback (coprod.inl : X ⟶ X ⨿ Y) k
          (ChowGroup.pushforward coprod.inl a + ChowGroup.pushforward coprod.inr b) = a
        rw [map_add, chowGroupClopenPullback_pushforward_self,
          chowGroupClopenPullback_pushforward_disjoint _ _ (isCompl_range_inl_inr X Y).disjoint,
          add_zero])
      (by
        change chowGroupClopenPullback (coprod.inr : Y ⟶ X ⨿ Y) k
          (ChowGroup.pushforward coprod.inl a + ChowGroup.pushforward coprod.inr b) = b
        rw [map_add, chowGroupClopenPullback_pushforward_disjoint _ _
          (isCompl_range_inl_inr X Y).disjoint.symm, chowGroupClopenPullback_pushforward_self,
          zero_add]))

@[simp, grind =] lemma chowGroupCoprodEquiv_apply (a : ChowGroup X k) (b : ChowGroup Y k) :
    chowGroupCoprodEquiv X Y k (a, b) =
      ChowGroup.pushforward (coprod.inl : X ⟶ X ⨿ Y) a +
        ChowGroup.pushforward (coprod.inr : Y ⟶ X ⨿ Y) b := (rfl)

@[simp, grind =] lemma chowGroupCoprodEquiv_symm_pushforward_inl (a : ChowGroup X k) :
    (chowGroupCoprodEquiv X Y k).symm (ChowGroup.pushforward (coprod.inl : X ⟶ X ⨿ Y) a) =
      (a, 0) :=
  (chowGroupCoprodEquiv X Y k).injective <| by
    rw [LinearEquiv.apply_symm_apply, chowGroupCoprodEquiv_apply, map_zero, add_zero]

@[simp, grind =] lemma chowGroupCoprodEquiv_symm_pushforward_inr (b : ChowGroup Y k) :
    (chowGroupCoprodEquiv X Y k).symm (ChowGroup.pushforward (coprod.inr : Y ⟶ X ⨿ Y) b) =
      (0, b) :=
  (chowGroupCoprodEquiv X Y k).injective <| by
    rw [LinearEquiv.apply_symm_apply, chowGroupCoprodEquiv_apply, map_zero, zero_add]

/-- **Binary coproduct additivity of rational Chow groups:**
`(CH_k(X)_ℚ × CH_k(Y)_ℚ) ≃ₗ[ℚ] CH_k(X ⨿ Y)_ℚ`. -/
noncomputable def rationalChowGroupCoprodEquiv :
    (rationalChowGroup X k × rationalChowGroup Y k) ≃ₗ[ℚ] rationalChowGroup (X ⨿ Y) k :=
  (TensorProduct.prodRight ℤ ℚ ℚ (ChowGroup X k) (ChowGroup Y k)).symm.trans
    (LinearEquiv.baseChange ℤ ℚ _ _ (chowGroupCoprodEquiv X Y k))

@[simp, grind =] lemma rationalChowGroupCoprodEquiv_apply (a : rationalChowGroup X k)
    (b : rationalChowGroup Y k) : rationalChowGroupCoprodEquiv X Y k (a, b) =
      rationalPushforward (coprod.inl : X ⟶ X ⨿ Y) k a +
        rationalPushforward (coprod.inr : Y ⟶ X ⨿ Y) k b := by
  let e := TensorProduct.prodRight ℤ ℚ ℚ (ChowGroup X k) (ChowGroup Y k)
  have hl : (rationalChowGroupCoprodEquiv X Y k).toLinearMap.comp
      (LinearMap.inl ℚ (rationalChowGroup X k) (rationalChowGroup Y k)) =
      rationalPushforward (coprod.inl : X ⟶ X ⨿ Y) k :=
    rationalChowGroup_linearMap_ext fun c ↦ by
      change (LinearEquiv.baseChange ℤ ℚ _ _ (chowGroupCoprodEquiv X Y k))
        (e.symm (1 ⊗ₜ[ℤ] c, 0)) = _
      rw [show e.symm (1 ⊗ₜ[ℤ] c, 0) = 1 ⊗ₜ[ℤ] (c, (0 : ChowGroup Y k)) from
          e.injective (by simp [e]), LinearEquiv.baseChange_tmul, chowGroupCoprodEquiv_apply,
        map_zero, add_zero, rationalPushforward_one_tmul]
  have hr : (rationalChowGroupCoprodEquiv X Y k).toLinearMap.comp
      (LinearMap.inr ℚ (rationalChowGroup X k) (rationalChowGroup Y k)) =
      rationalPushforward (coprod.inr : Y ⟶ X ⨿ Y) k :=
    rationalChowGroup_linearMap_ext fun c ↦ by
      change (LinearEquiv.baseChange ℤ ℚ _ _ (chowGroupCoprodEquiv X Y k))
        (e.symm (0, 1 ⊗ₜ[ℤ] c)) = _
      rw [show e.symm (0, 1 ⊗ₜ[ℤ] c) = 1 ⊗ₜ[ℤ] ((0 : ChowGroup X k), c) from
          e.injective (by simp [e]), LinearEquiv.baseChange_tmul, chowGroupCoprodEquiv_apply,
        map_zero, zero_add, rationalPushforward_one_tmul]
  rw [show (a, b) = (a, 0) + (0, b) from Prod.ext (add_zero a).symm (zero_add b).symm, map_add]
  exact congrArg₂ (· + ·) (LinearMap.congr_fun hl a) (LinearMap.congr_fun hr b)

@[simp, grind =] lemma rationalChowGroupCoprodEquiv_symm_rationalPushforward_inl
    (a : rationalChowGroup X k) : (rationalChowGroupCoprodEquiv X Y k).symm
      (rationalPushforward (coprod.inl : X ⟶ X ⨿ Y) k a) = (a, 0) :=
  (rationalChowGroupCoprodEquiv X Y k).injective <| by
    rw [LinearEquiv.apply_symm_apply, rationalChowGroupCoprodEquiv_apply, map_zero, add_zero]

@[simp, grind =] lemma rationalChowGroupCoprodEquiv_symm_rationalPushforward_inr
    (b : rationalChowGroup Y k) : (rationalChowGroupCoprodEquiv X Y k).symm
      (rationalPushforward (coprod.inr : Y ⟶ X ⨿ Y) k b) = (0, b) :=
  (rationalChowGroupCoprodEquiv X Y k).injective <| by
    rw [LinearEquiv.apply_symm_apply, rationalChowGroupCoprodEquiv_apply, map_zero, zero_add]
end CoprodEquiv

/-! ### 4. Top-dimension Chow groups, divisor class comparison, and fundamental classes -/

section TopDimAndDivisorClass
variable (κ : Type u) [Field κ] {X : Scheme.{u}}
  [Scheme.Over X (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]

section TopDim
variable [IrreducibleSpace X] {n : ℕ}

include κ in
/-- On an irreducible `n`-dimensional scheme `X` over `Spec κ`, `[η_X]` is an `n`-cycle. -/
theorem primeCycle_genericPoint_mem_cyclesOfDimension (hn : topologicalKrullDim X = n) :
    AlgebraicCycle.primeCycle (genericPoint X) ∈ cyclesOfDimension X n := by
  rw [mem_cyclesOfDimension_iff, AlgebraicCycle.support_primeCycle, Set.singleton_subset_iff]
  exact (mem_pointsOfDimension_iff_eq_genericPoint κ hn).mpr rfl

variable [IsLocallyNoetherian X]

/-- **Top-dimension Chow group isomorphism:** `CH_n(X) ≃ₗ[ℤ] ℤ` sends `[η_X]` to `1`. -/
noncomputable def chowGroupTopEquivInt (hn : topologicalKrullDim X = n) :
    ChowGroup X n ≃ₗ[ℤ] ℤ :=
  have hrat : RatEquiv X n = ⊥ := ratEquiv_eq_bot_of_pointsOfDimension_eq_empty X <|
    pointsOfDimension_eq_empty_of_topologicalKrullDim_lt (n := n + 1) <| by
      rw [hn]; exact_mod_cast Nat.lt_succ_self n
  LinearEquiv.ofLinearMap
    (liftLinear ⟨⟨fun α ↦ (α : AlgebraicCycle X ℤ) (genericPoint X), fun _ _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩ fun α hα ↦ by rw [hrat, AddSubgroup.mem_bot] at hα; rw [hα]; rfl)
    (LinearMap.toSpanSingleton ℤ (ChowGroup X n)
      (cycleClass ⟨AlgebraicCycle.primeCycle (genericPoint X),
        primeCycle_genericPoint_mem_cyclesOfDimension κ hn⟩))
    (by
      ext; simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_zsmul,
        liftLinear_cycleClass, LinearMap.id_apply]
      exact AlgebraicCycle.primeCycle_apply_self (genericPoint X))
    (linearHom_ext <| by
      ext α
      simp only [LinearMap.comp_apply, cycleClassLinear_apply, liftLinear_cycleClass,
        LinearMap.toSpanSingleton_apply, LinearMap.id_apply, ← map_zsmul]
      congr 1; apply Subtype.ext; ext x
      rw [AddSubgroup.coe_zsmul, Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply,
        smul_eq_mul]
      by_cases hx : x = genericPoint X
      · subst hx; rw [AlgebraicCycle.primeCycle_apply_self, mul_one]; rfl
      · rw [AlgebraicCycle.primeCycle_apply_of_ne hx, mul_zero]; by_contra hne
        exact hx ((mem_pointsOfDimension_iff_eq_genericPoint κ hn).mp
          (mem_cyclesOfDimension_iff.mp α.2 (Ne.symm hne))))

@[simp, grind =] lemma chowGroupTopEquivInt_cycleClass (hn : topologicalKrullDim X = n)
    (α : cyclesOfDimension X n) :
    chowGroupTopEquivInt κ hn (cycleClass α) = (α : AlgebraicCycle X ℤ) (genericPoint X) := by
  change liftLinear _ _ (cycleClass α) = _; rw [liftLinear_cycleClass]; rfl

@[simp, grind =] lemma chowGroupTopEquivInt_symm_one (hn : topologicalKrullDim X = n) :
    (chowGroupTopEquivInt κ hn).symm 1 =
      cycleClass ⟨AlgebraicCycle.primeCycle (genericPoint X),
        primeCycle_genericPoint_mem_cyclesOfDimension κ hn⟩ := one_zsmul _

/-- **Rational top-dimension Chow group isomorphism:** `CH_n(X)_ℚ ≃ₗ[ℚ] ℚ`. -/
noncomputable def rationalChowGroupTopEquivRat (hn : topologicalKrullDim X = n) :
    rationalChowGroup X n ≃ₗ[ℚ] ℚ :=
  (LinearEquiv.baseChange ℤ ℚ _ _ (chowGroupTopEquivInt κ hn)).trans
    (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ)

@[simp, grind =] lemma rationalChowGroupTopEquivRat_tmul (hn : topologicalKrullDim X = n) (q : ℚ)
    (α : cyclesOfDimension X n) : rationalChowGroupTopEquivRat κ hn (q ⊗ₜ[ℤ] cycleClass α) =
      q * ((α : AlgebraicCycle X ℤ) (genericPoint X) : ℚ) := by
  change (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ)
    ((LinearEquiv.baseChange ℤ ℚ _ _ (chowGroupTopEquivInt κ hn)) (q ⊗ₜ[ℤ] cycleClass α)) = _
  rw [LinearEquiv.baseChange_tmul, chowGroupTopEquivInt_cycleClass,
    TensorProduct.AlgebraTensorModule.rid_tmul, zsmul_eq_mul, mul_comm]

/-- The inverse of `rationalChowGroupTopEquivRat` sends `1 : ℚ` to `1 ⊗ [η_X]`. -/
theorem rationalChowGroupTopEquivRat_symm_one (hn : topologicalKrullDim X = n) :
    (rationalChowGroupTopEquivRat κ hn).symm 1 =
      1 ⊗ₜ[ℤ] cycleClass ⟨AlgebraicCycle.primeCycle (genericPoint X),
        primeCycle_genericPoint_mem_cyclesOfDimension κ hn⟩ :=
  (rationalChowGroupTopEquivRat κ hn).injective <| by
    rw [LinearEquiv.apply_symm_apply, rationalChowGroupTopEquivRat_tmul]; simp
end TopDim

section DivisorClass
variable [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] {n : ℕ}

/-- **Divisor class comparison (`ℤ`-linear):** `Cl(X) ≃ₗ[ℤ] CH_{n-1}(X)`. -/
noncomputable def classGroupEquivChowGroupLinear (hn : topologicalKrullDim X = n) :
    (WeilDivisor.OrderSystem.ofScheme X).ClassGroup ≃ₗ[ℤ] ChowGroup X (n - 1) :=
  (classGroupEquivChowGroup κ hn).toIntLinearEquiv

@[simp, grind =] lemma classGroupEquivChowGroupLinear_divisorClass (hn : topologicalKrullDim X = n)
    (D : SchemeWeilDivisor X) :
    classGroupEquivChowGroupLinear κ hn ((WeilDivisor.OrderSystem.ofScheme X).divisorClass D) =
      cycleClass (weilDivisorEquivCyclesOfDimension κ hn D) :=
  classGroupEquivChowGroup_divisorClass κ hn D

@[simp, grind =] lemma classGroupEquivChowGroupLinear_symm_cycleClass
    (hn : topologicalKrullDim X = n) (α : cyclesOfDimension X (n - 1)) :
    (classGroupEquivChowGroupLinear κ hn).symm (cycleClass α) =
      (WeilDivisor.OrderSystem.ofScheme X).divisorClass
        ((weilDivisorEquivCyclesOfDimension κ hn).symm α) :=
  classGroupEquivChowGroup_symm_cycleClass κ hn α

/-- **Divisor class comparison (`ℚ`-linear):** `ℚ ⊗[ℤ] Cl(X) ≃ₗ[ℚ] CH_{n-1}(X)_ℚ`. -/
noncomputable def rationalClassGroupEquivChowGroup (hn : topologicalKrullDim X = n) :
    (ℚ ⊗[ℤ] (WeilDivisor.OrderSystem.ofScheme X).ClassGroup) ≃ₗ[ℚ] rationalChowGroup X (n - 1) :=
  LinearEquiv.baseChange ℤ ℚ _ _ (classGroupEquivChowGroupLinear κ hn)

/-- Definitional unfolding of `rationalClassGroupEquivChowGroup`. -/
theorem rationalClassGroupEquivChowGroup_def (hn : topologicalKrullDim X = n) :
    rationalClassGroupEquivChowGroup κ hn =
      LinearEquiv.baseChange ℤ ℚ _ _ (classGroupEquivChowGroupLinear κ hn) := by
  rfl

/-- Evaluation of `rationalClassGroupEquivChowGroup` on pure tensors `q ⊗ₜ[ℤ] c`. -/
@[simp, grind =]
lemma rationalClassGroupEquivChowGroup_tmul (hn : topologicalKrullDim X = n) (q : ℚ)
    (c : (WeilDivisor.OrderSystem.ofScheme X).ClassGroup) :
    rationalClassGroupEquivChowGroup κ hn (q ⊗ₜ[ℤ] c) =
      q ⊗ₜ[ℤ] classGroupEquivChowGroupLinear κ hn c := by
  change (LinearEquiv.baseChange ℤ ℚ _ _ (classGroupEquivChowGroupLinear κ hn))
    (q ⊗ₜ[ℤ] c) = _
  rw [LinearEquiv.baseChange_tmul]

/-- Evaluation of `(rationalClassGroupEquivChowGroup κ hn).symm` on pure tensors `q ⊗ₜ[ℤ] c`. -/
@[simp, grind =]
lemma rationalClassGroupEquivChowGroup_symm_tmul (hn : topologicalKrullDim X = n) (q : ℚ)
    (c : ChowGroup X (n - 1)) :
    (rationalClassGroupEquivChowGroup κ hn).symm (q ⊗ₜ[ℤ] c) =
      q ⊗ₜ[ℤ] (classGroupEquivChowGroupLinear κ hn).symm c := by
  change (LinearEquiv.baseChange ℤ ℚ _ _ (classGroupEquivChowGroupLinear κ hn)).symm
    (q ⊗ₜ[ℤ] c) = _
  rw [LinearEquiv.baseChange_symm_tmul]
end DivisorClass
end TopDimAndDivisorClass

section FundamentalClasses
variable (X : Scheme.{u}) [IsLocallyNoetherian X]

/-- If every codimension-zero point of `X` has dimension `k`, then `[X] ∈ Z_k(X)`. -/
theorem fundamentalCycle_mem_cyclesOfDimension {k : ℤ}
    (hdim : ∀ x : X, Order.coheight x = 0 → x ∈ pointsOfDimension X k) :
    AlgebraicCycle.fundamentalCycle X ∈ cyclesOfDimension X k := by
  rw [mem_cyclesOfDimension_iff, AlgebraicCycle.support_fundamentalCycle]; exact hdim

/-- The fundamental Chow class `[X] ∈ CH_k(X)` of a locally Noetherian scheme `X`. -/
noncomputable def fundamentalClass {k : ℤ}
    (hdim : ∀ x : X, Order.coheight x = 0 → x ∈ pointsOfDimension X k) : ChowGroup X k :=
  cycleClass ⟨AlgebraicCycle.fundamentalCycle X, fundamentalCycle_mem_cyclesOfDimension X hdim⟩

/-- Definitional unfolding of `fundamentalClass`. -/
theorem fundamentalClass_def {k : ℤ}
    (hdim : ∀ x : X, Order.coheight x = 0 → x ∈ pointsOfDimension X k) :
    fundamentalClass X hdim =
      cycleClass ⟨AlgebraicCycle.fundamentalCycle X,
        fundamentalCycle_mem_cyclesOfDimension X hdim⟩ := by
  rfl

/-- On an integral locally Noetherian scheme `X`, `[X] = [η_X]`. -/
theorem fundamentalClass_eq_primeCycle_of_isIntegral [IsIntegral X] {k : ℤ}
    (hdim : ∀ x : X, Order.coheight x = 0 → x ∈ pointsOfDimension X k) :
    fundamentalClass X hdim =
      cycleClass ⟨AlgebraicCycle.primeCycle (genericPoint X), by
        rw [AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff]
        exact hdim (genericPoint X)
          (coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint)⟩ :=
  congrArg cycleClass (Subtype.ext (AlgebraicCycle.fundamentalCycle_eq_primeCycle_of_isIntegral X))

variable {X}

/-- On an integral `n`-dimensional scheme `X` over `Spec κ`, `chowGroupTopEquivInt` sends `[X]` to
`1`. -/
theorem chowGroupTopEquivInt_fundamentalClass_of_isIntegral (κ : Type u) [Field κ]
    [IsIntegral X] [Scheme.Over X (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
    {n : ℕ} (hn : topologicalKrullDim X = n)
    (hdim : ∀ x : X, Order.coheight x = 0 → x ∈ pointsOfDimension X n) :
    chowGroupTopEquivInt κ hn (fundamentalClass X hdim) = 1 := by
  rw [fundamentalClass_eq_primeCycle_of_isIntegral, chowGroupTopEquivInt_cycleClass]; simp

/-- The Chow class `[Z]_X := i_* [Z] ∈ CH_k(X)` of a closed subscheme `i : Z ⟶ X`. -/
noncomputable def closedSubschemeClass {Z : Scheme.{u}} [IsLocallyNoetherian Z] (i : Z ⟶ X)
    [IsClosedImmersion i] {k : ℤ}
    (hdim : ∀ z : Z, Order.coheight z = 0 → z ∈ pointsOfDimension Z k) : ChowGroup X k :=
  ChowGroup.pushforward i (fundamentalClass Z hdim)

/-- Definitional unfolding of `closedSubschemeClass`. -/
theorem closedSubschemeClass_def {Z : Scheme.{u}} [IsLocallyNoetherian Z] (i : Z ⟶ X)
    [IsClosedImmersion i] {k : ℤ}
    (hdim : ∀ z : Z, Order.coheight z = 0 → z ∈ pointsOfDimension Z k) :
    closedSubschemeClass i hdim = ChowGroup.pushforward i (fundamentalClass Z hdim) := by
  rfl

variable (X) in
@[simp] theorem closedSubschemeClass_id {k : ℤ}
    (hdim : ∀ x : X, Order.coheight x = 0 → x ∈ pointsOfDimension X k) :
    closedSubschemeClass (𝟙 X) hdim = fundamentalClass X hdim := by
  rw [closedSubschemeClass, ChowGroup.pushforward_id, AddMonoidHom.id_apply]

/-- Pushforward functoriality of closed-subscheme fundamental classes. -/
theorem closedSubschemeClass_comp {Z Y : Scheme.{u}} [IsLocallyNoetherian Z]
    [IsLocallyNoetherian Y] (i : Z ⟶ Y) (j : Y ⟶ X) [IsClosedImmersion i] [IsClosedImmersion j]
    {k : ℤ} (hdim : ∀ z : Z, Order.coheight z = 0 → z ∈ pointsOfDimension Z k) :
    closedSubschemeClass (i ≫ j) hdim = ChowGroup.pushforward j (closedSubschemeClass i hdim) := by
  rw [closedSubschemeClass, closedSubschemeClass, ChowGroup.pushforward_comp (i := j) i,
    AddMonoidHom.comp_apply]

/-- For `I : X.IdealSheafData`, `closedSubschemeClass I.subschemeι = subschemeChowClass I`. -/
theorem closedSubschemeClass_subschemeι (I : X.IdealSheafData) {k : ℤ}
    (hI : ∀ y : I.subscheme, Order.coheight y = 0 → y ∈ pointsOfDimension I.subscheme k) :
    closedSubschemeClass I.subschemeι hI = subschemeChowClass I hI := by
  rw [closedSubschemeClass, fundamentalClass, ChowGroup.pushforward_cycleClass,
    subschemeChowClass_def]
  exact congrArg cycleClass <|
    Subtype.ext ((coe_cyclesPushforward _).trans (AlgebraicCycle.subschemeCycle_def I).symm)

/-- **Multiplicity scaling along an integral thickening:** `[X] = m_X(i(η_Z)) • i_* [Z]`. -/
theorem fundamentalClass_eq_geometricMultiplicity_smul_pushforward {Z : Scheme.{u}}
    [IsLocallyNoetherian Z] [IsIntegral Z] (i : Z ⟶ X) [IsThickening i] {k : ℤ}
    (hdimZ : ∀ z : Z, Order.coheight z = 0 → z ∈ pointsOfDimension Z k)
    (hdimX : ∀ x : X, Order.coheight x = 0 → x ∈ pointsOfDimension X k) :
    fundamentalClass X hdimX =
      (X.geometricMultiplicity (i (genericPoint Z)) : ℤ) •
        ChowGroup.pushforward i (fundamentalClass Z hdimZ) := by
  have hU : IsIrreducible (Set.univ : Set X) := by
    simpa [Set.image_univ, Set.range_eq_univ.mpr i.surjective] using
      (IrreducibleSpace.isIrreducible_univ Z).image i i.continuous.continuousOn
  have : IrreducibleSpace X :=
    { isPreirreducible_univ := hU.isPreirreducible, toNonempty := ⟨i (genericPoint Z)⟩ }
  have hgen : i (genericPoint Z) = genericPoint X :=
    (by
      have h := (genericPoint_spec Z).image i.continuous
      rwa [Set.image_univ, Set.range_eq_univ.mpr i.surjective, closure_univ] at h :
      IsGenericPoint (i (genericPoint Z)) (Set.univ : Set X)).eq (genericPoint_spec X)
  rw [fundamentalClass, fundamentalClass_eq_primeCycle_of_isIntegral Z hdimZ,
    ChowGroup.pushforward_cycleClass, ← map_zsmul]
  congr 1; apply Subtype.ext; ext x
  rw [AlgebraicCycle.fundamentalCycle_apply, AddSubgroup.coe_zsmul,
    Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply, smul_eq_mul, coe_cyclesPushforward,
    AlgebraicCycle.map_height_primeCycle_of_isClosedImmersion, hgen]
  by_cases hx : x = genericPoint X
  · subst hx; simp
  · have hne0 : Order.coheight x ≠ 0 := by
      rwa [ne_eq, coheight_eq_zero, TauCeti.AlgebraicGeometry.Scheme.isMax_iff_eq_genericPoint]
    rw [Scheme.geometricMultiplicity_of_coheight_ne_zero hne0,
      AlgebraicCycle.primeCycle_apply_of_ne hx, mul_zero, Nat.cast_zero]
end FundamentalClasses

/-! ### 5. Non-degenerate intended-domain witnesses -/

/-- On a scheme with a unique point, every codimension-zero point has dimension `0`. -/
theorem mem_pointsOfDimension_zero_of_unique {X : Scheme.{u}} [Unique X] (x : X)
    (_ : Order.coheight x = 0) : x ∈ pointsOfDimension X 0 :=
  mem_pointsOfDimension.mpr ⟨0, height_eq_zero.mpr fun y _ ↦ (Subsingleton.elim x y).le, rfl⟩

section FieldWitnesses
variable (K : Type u) [Field K]

/-- The canonical closed immersion `Spec K ⟶ Spec (K[ε])` induced by `a + bε ↦ a`. -/
noncomputable def dualNumberReduction : Spec (.of K) ⟶ Spec (.of (DualNumber K)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)

/-- `Spec K ⟶ Spec (K[ε])` is a first-order thickening over every field `K`. -/
theorem isFirstOrderThickening_dualNumberReduction :
    IsFirstOrderThickening (dualNumberReduction K) := by
  have hsurj : Function.Surjective (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) :=
    fun c ↦ ⟨TrivSqZeroExt.inl c, TrivSqZeroExt.fst_inl K c⟩
  rw [dualNumberReduction, IsFirstOrderThickening.SpecMap_iff _ hsurj, CommRingCat.hom_ofHom]
  refine le_bot_iff.mp (Ideal.mul_le.mpr fun x hx y hy ↦ ?_)
  rw [RingHom.mem_ker] at hx hy; rw [Ideal.mem_bot]
  have hx' : x.fst = 0 := hx; have hy' : y.fst = 0 := hy
  exact TrivSqZeroExt.ext (by simp [TrivSqZeroExt.fst_mul, hx'])
    (by simp [TrivSqZeroExt.snd_mul, hx', hy'])

/-- `Spec K ⟶ Spec (K[ε])` is a thickening over every field `K`. -/
scoped instance instIsThickeningDualNumberReduction : IsThickening (dualNumberReduction K) :=
  have := isFirstOrderThickening_dualNumberReduction K; inferInstance

/-- Thickening invariance identifies `CH_0(Spec K) ≃ₗ[ℤ] CH_0(Spec K[ε]) ≃ₗ[ℤ] ℤ`. -/
noncomputable def chowGroupSpecDualNumberEquivInt : ChowGroup (Spec (.of K)) 0 ≃ₗ[ℤ] ℤ :=
  (chowGroupThickeningEquiv (dualNumberReduction K) 0).trans
    (ChowGroup.equivIntOfUnique (Spec (.of (DualNumber K)))).toIntLinearEquiv

/-- Reduced-scheme invariance identifies `CH_0((Spec K[ε])_red) ≃ₗ[ℤ] CH_0(Spec K[ε]) ≃ₗ[ℤ] ℤ`. -/
noncomputable def chowGroupReducedSpecDualNumberEquivInt :
    ChowGroup (Spec (.of (DualNumber K))).nilradical.subscheme 0 ≃ₗ[ℤ] ℤ :=
  (chowGroupReducedEquiv (Spec (.of (DualNumber K))) 0).trans
    (ChowGroup.equivIntOfUnique (Spec (.of (DualNumber K)))).toIntLinearEquiv

/-- On `Spec (K[ε])`, `[Spec K[ε]] = 2 • i_* [Spec K]`. -/
theorem fundamentalClass_spec_dualNumber_eq_two_smul :
    fundamentalClass (Spec (.of (DualNumber K))) mem_pointsOfDimension_zero_of_unique =
      (2 : ℤ) • ChowGroup.pushforward (dualNumberReduction K)
        (fundamentalClass (Spec (.of K)) mem_pointsOfDimension_zero_of_unique) := by
  have h := fundamentalClass_eq_geometricMultiplicity_smul_pushforward (dualNumberReduction K)
    mem_pointsOfDimension_zero_of_unique mem_pointsOfDimension_zero_of_unique
  rwa [Unique.eq_default (dualNumberReduction K (genericPoint (Spec (.of K)))),
    Scheme.geometricMultiplicity_spec_dualNumber] at h

/-- On `Spec (K[ε])`, `[Spec K[ε]] ≠ i_* [Spec K]`. -/
theorem fundamentalClass_spec_dualNumber_ne_pushforward :
    fundamentalClass (Spec (.of (DualNumber K))) mem_pointsOfDimension_zero_of_unique ≠
      ChowGroup.pushforward (dualNumberReduction K)
        (fundamentalClass (Spec (.of K)) mem_pointsOfDimension_zero_of_unique) := by
  intro heq
  have h1 := congrArg (ChowGroup.equivIntOfUnique (Spec (.of (DualNumber K)))) heq
  rw [fundamentalClass_spec_dualNumber_eq_two_smul, map_zsmul,
    fundamentalClass_eq_primeCycle_of_isIntegral, ChowGroup.pushforward_cycleClass,
    ChowGroup.equivIntOfUnique_cycleClass, coe_cyclesPushforward,
    AlgebraicCycle.map_height_primeCycle_of_isClosedImmersion,
    Unique.eq_default (dualNumberReduction K (genericPoint (Spec (.of K)))),
    AlgebraicCycle.primeCycle_apply_self, smul_eq_mul] at h1
  omega

/-- Top-dimension Chow equivalence applied to `Spec K[X]` gives `CH_1(Spec K[X]) ≃ₗ[ℤ] ℤ`. -/
noncomputable def chowGroupSpecPolynomialTopEquivInt : ChowGroup (Spec (.of K[X])) 1 ≃ₗ[ℤ] ℤ :=
  chowGroupTopEquivInt K (topologicalKrullDim_spec_polynomial K)

/-- Rational top-dimension Chow equivalence gives `CH_1(Spec K[X])_ℚ ≃ₗ[ℚ] ℚ`. -/
noncomputable def rationalChowGroupSpecPolynomialTopEquivRat :
    rationalChowGroup (Spec (.of K[X])) 1 ≃ₗ[ℚ] ℚ :=
  rationalChowGroupTopEquivRat K (topologicalKrullDim_spec_polynomial K)

/-- `CH_1(Spec K[X])_ℚ` has `ℚ`-dimension `1` over every field `K`. -/
theorem finrank_rationalChowGroup_spec_polynomial_one :
    Module.finrank ℚ (rationalChowGroup (Spec (.of K[X])) 1) = 1 := by
  rw [(rationalChowGroupSpecPolynomialTopEquivRat K).finrank_eq, Module.finrank_self]

private lemma equivIntOfUnique_fundamentalClass_spec_field :
    ChowGroup.equivIntOfUnique (Spec (.of K))
      (fundamentalClass (Spec (.of K)) mem_pointsOfDimension_zero_of_unique) = 1 := by
  rw [fundamentalClass_eq_primeCycle_of_isIntegral, ChowGroup.equivIntOfUnique_cycleClass]
  change AlgebraicCycle.primeCycle (genericPoint (Spec (.of K))) default = 1
  rw [Unique.eq_default (genericPoint (Spec (.of K))), AlgebraicCycle.primeCycle_apply_self]

variable (L : Type u) [Field L]

/-- Disjoint-union additivity identifies `CH_0(Spec K ⨿ Spec L) ≃ₗ[ℤ] ℤ × ℤ`. -/
noncomputable def chowGroupCoprodSpecFieldEquivIntProd :
    ChowGroup (Spec (.of K) ⨿ Spec (.of L)) 0 ≃ₗ[ℤ] ℤ × ℤ :=
  (chowGroupCoprodEquiv (Spec (.of K)) (Spec (.of L)) 0).symm.trans
    ((ChowGroup.equivIntOfUnique (Spec (.of K))).toIntLinearEquiv.prodCongr
      (ChowGroup.equivIntOfUnique (Spec (.of L))).toIntLinearEquiv)

/-- Rationalized disjoint-union additivity identifies `CH_0(Spec K ⨿ Spec L)_ℚ ≃ₗ[ℚ] ℚ × ℚ`. -/
noncomputable def rationalChowGroupCoprodSpecFieldEquivRatProd :
    rationalChowGroup (Spec (.of K) ⨿ Spec (.of L)) 0 ≃ₗ[ℚ] ℚ × ℚ :=
  (rationalChowGroupCoprodEquiv (Spec (.of K)) (Spec (.of L)) 0).symm.trans
    ((rationalChowGroupEquivRatOfUnique (Spec (.of K))).prodCongr
      (rationalChowGroupEquivRatOfUnique (Spec (.of L))))

/-- `CH_0(Spec K ⨿ Spec L)_ℚ` has `ℚ`-dimension `2` over any two fields `K` and `L`. -/
theorem finrank_rationalChowGroup_coprod_spec_field :
    Module.finrank ℚ (rationalChowGroup (Spec (.of K) ⨿ Spec (.of L)) 0) = 2 := by
  rw [(rationalChowGroupCoprodSpecFieldEquivRatProd K L).finrank_eq, Module.finrank_prod,
    Module.finrank_self]

/-- In `CH_0(Spec K ⨿ Spec L)`, the pushed-forward fundamental classes of `Spec K` and `Spec L` are
both nonzero and distinct. -/
theorem pushforward_inl_ne_pushforward_inr_spec_field :
    ChowGroup.pushforward (coprod.inl : Spec (.of K) ⟶ Spec (.of K) ⨿ Spec (.of L))
        (fundamentalClass (Spec (.of K)) mem_pointsOfDimension_zero_of_unique) ≠ 0 ∧
      ChowGroup.pushforward (coprod.inr : Spec (.of L) ⟶ Spec (.of K) ⨿ Spec (.of L))
        (fundamentalClass (Spec (.of L)) mem_pointsOfDimension_zero_of_unique) ≠ 0 ∧
      ChowGroup.pushforward (coprod.inl : Spec (.of K) ⟶ Spec (.of K) ⨿ Spec (.of L))
        (fundamentalClass (Spec (.of K)) mem_pointsOfDimension_zero_of_unique) ≠
      ChowGroup.pushforward (coprod.inr : Spec (.of L) ⟶ Spec (.of K) ⨿ Spec (.of L))
        (fundamentalClass (Spec (.of L)) mem_pointsOfDimension_zero_of_unique) := by
  have eK : chowGroupCoprodSpecFieldEquivIntProd K L (ChowGroup.pushforward coprod.inl
      (fundamentalClass (Spec (.of K)) mem_pointsOfDimension_zero_of_unique)) = (1, 0) := by
    simp [chowGroupCoprodSpecFieldEquivIntProd, equivIntOfUnique_fundamentalClass_spec_field]
  have eL : chowGroupCoprodSpecFieldEquivIntProd K L (ChowGroup.pushforward coprod.inr
      (fundamentalClass (Spec (.of L)) mem_pointsOfDimension_zero_of_unique)) = (0, 1) := by
    simp [chowGroupCoprodSpecFieldEquivIntProd, equivIntOfUnique_fundamentalClass_spec_field]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (chowGroupCoprodSpecFieldEquivIntProd K L) h
    rw [eK, map_zero] at h'; exact one_ne_zero (congrArg Prod.fst h')
  · have h' := congrArg (chowGroupCoprodSpecFieldEquivIntProd K L) h
    rw [eL, map_zero] at h'; exact one_ne_zero (congrArg Prod.snd h')
  · have h' := congrArg (chowGroupCoprodSpecFieldEquivIntProd K L) h
    rw [eK, eL] at h'; exact one_ne_zero (congrArg Prod.fst h')
end FieldWitnesses

end AlgebraicGeometry.Chow
