module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
public import Mathlib.Algebra.NonAssoc.PreLie.Basic
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.FreeAlgebra
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.SetTheory.Cardinal.Ordinal
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Embedding
import TauCeti.LinearAlgebra.FreeAlgebra

/-!
# Universal Multiplicative Enveloping Algebras of Left Pre-Lie Algebras

Universal multiplicative (left-symmetric) enveloping algebra of a left pre-Lie `R`-algebra `A`
over any commutative ring `R` via `RingQuot` on `TensorAlgebra R (A × A)`, unconditional
smash-product tensor factorization `(_root_.UniversalEnvelopingAlgebra R A ⊗[R] TensorAlgebra R A)
≃ₗ[R] UniversalEnvelopingAlgebra R A` via `smashDeriv`, and the Kozybaev–Umirbaev PBW–word basis
theorem (`rightSubalgebraAlgEquivFreeAlgebra`, `leftSubalgebraBasis`, `envelopingBasis`).

## Main declarations
- `LeftPreLieAlgebra.RepPair`, `LeftPreLieAlgebra.RepPair.comp`, `LeftPreLieAlgebra.regularRepPair`
- `LeftPreLieAlgebra.UniversalEnvelopingAlgebra`, `inl`, `inr`, `universalRepPair`, `inlLieHom`,
  `lift`, `adjoin_range_inl_union_range_inr_eq_top`
- `ofLieEnveloping`, `ofTensorAlgebra`, `leftSubalgebra`, `rightSubalgebra`, `augmentation`,
  `rightIdeal`, `rightIdeal_eq_asIdeal_span`
- `smashDeriv`, `tensorEquiv`, `leftSubalgebraAlgEquiv`, `rightSubalgebraAlgEquivTensorAlgebra`,
  `quotientRightIdealAlgEquiv`, `isCompl_leftSubalgebra_rightIdeal`
- `tensorAlgebraAlgEquivFreeAlgebra`, `rightSubalgebraAlgEquivFreeAlgebra`, `leftSubalgebraBasis`,
  `envelopingBasis`, `LeftPreLieAlgebra.ZeroLeftPreLie`
-/

public section
open scoped TensorProduct
namespace LeftPreLieAlgebra

/-! ### 1. Multiplicative Representation Pairs -/
section RepPair
/-- A *multiplicative representation pair* of a left pre-Lie `R`-algebra `A` in a unital
associative `R`-algebra `B` consists of `R`-linear maps `inl, inr : A →ₗ[R] B` satisfying the
sub-adjacent Lie commutator identity and the mixed left-symmetric operator identity. -/
@[ext] structure RepPair (R A B : Type*) [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]
    [Ring B] [Algebra R B] where
  /-- Left-multiplication operator map `A →ₗ[R] B`. -/
  inl : A →ₗ[R] B
  /-- Right-multiplication operator map `A →ₗ[R] B`. -/
  inr : A →ₗ[R] B
  /-- `inl` preserves the sub-adjacent commutator Lie bracket `⁅x, y⁆ = x * y - y * x`. -/
  inl_lie (x y : A) : inl ⁅x, y⁆ = inl x * inl y - inl y * inl x
  /-- Mixed left-symmetric operator identity relating `inr` and `inl`. -/
  inr_mul_inl_rel (x y : A) : inr x * inl y - inl y * inr x - inr x * inr y + inr (y * x) = 0

namespace RepPair
variable {R A B C : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]
  [Ring B] [Algebra R B]
@[simp, grind =] theorem inl_mul_inl_sub (p : RepPair R A B) (x y : A) :
    p.inl x * p.inl y - p.inl y * p.inl x = p.inl ⁅x, y⁆ := (p.inl_lie x y).symm

@[simp, grind =] theorem inr_mul_inl (p : RepPair R A B) (x y : A) :
    p.inr x * p.inl y = p.inl y * p.inr x + p.inr x * p.inr y - p.inr (y * x) :=
  sub_eq_zero.mp (by rw [← p.inr_mul_inl_rel x y]; abel)

instance instZero : Zero (RepPair R A B) := ⟨⟨0, 0, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩

instance instInhabited : Inhabited (RepPair R A B) := ⟨0⟩

section Comp
variable [Ring C] [Algebra R C]
/-- Push a representation pair `p : RepPair R A B` forward along `f : B →ₐ[R] C`. -/
def comp (f : B →ₐ[R] C) (p : RepPair R A B) : RepPair R A C where
  inl := f.toLinearMap.comp p.inl
  inr := f.toLinearMap.comp p.inr
  inl_lie x y := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [p.inl_lie, map_sub, map_mul, map_mul]
  inr_mul_inl_rel x y := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← map_mul, ← map_sub, ← map_add,
      p.inr_mul_inl_rel x y, map_zero]

/-- Components of `RepPair.comp`. -/
theorem comp_def (f : B →ₐ[R] C) (p : RepPair R A B) :
    (p.comp f).inl = f.toLinearMap.comp p.inl ∧ (p.comp f).inr = f.toLinearMap.comp p.inr :=
  ⟨rfl, rfl⟩

@[simp, grind =] theorem comp_inl (f : B →ₐ[R] C) (p : RepPair R A B) :
    (p.comp f).inl = f.toLinearMap.comp p.inl := (rfl)

@[simp, grind =] theorem comp_inr (f : B →ₐ[R] C) (p : RepPair R A B) :
    (p.comp f).inr = f.toLinearMap.comp p.inr := (rfl)
end Comp
end RepPair

/-- Canonical regular representation pair `(mulLeft, mulRight)` of `A` in `Module.End R A`. -/
def regularRepPair (R A : Type*) [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A] :
    RepPair R A (Module.End R A) where
  inl := LinearMap.mul R A
  inr := (LinearMap.mul R A).flip
  inl_lie x y := by
    ext z; have h := sub_eq_zero.mpr (LeftPreLieRing.assoc_symm x y z)
    simp only [associator_apply] at h
    simp only [LinearMap.mul_apply', Ring.lie_def, sub_mul, LinearMap.sub_apply, mul_apply_eq_comp]
    exact eq_of_sub_eq_zero (by abel_nf at h ⊢; exact h)
  inr_mul_inl_rel x y := by
    ext z; have h := sub_eq_zero.mpr (LeftPreLieRing.assoc_symm y z x)
    simp only [associator_apply] at h
    simp only [LinearMap.flip_apply, LinearMap.mul_apply', LinearMap.add_apply,
      LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply]
    exact eq_of_sub_eq_zero (by abel_nf at h ⊢; exact h)

/-- Components of `regularRepPair R A`. -/
theorem regularRepPair_def (R A : Type*) [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A] :
    (regularRepPair R A).inl = LinearMap.mul R A ∧
      (regularRepPair R A).inr = (LinearMap.mul R A).flip := ⟨rfl, rfl⟩

@[simp, grind =] theorem regularRepPair_inl (R A : Type*) [CommRing R] [LeftPreLieRing A]
    [LeftPreLieAlgebra R A] (x : A) : (regularRepPair R A).inl x = LinearMap.mulLeft R x := (rfl)

@[simp, grind =] theorem regularRepPair_inr (R A : Type*) [CommRing R] [LeftPreLieRing A]
    [LeftPreLieAlgebra R A] (x : A) : (regularRepPair R A).inr x = LinearMap.mulRight R x := (rfl)
end RepPair

/-! ### 2. Universal Left-Symmetric Enveloping Algebra -/

namespace UniversalEnvelopingAlgebra
section Rel
variable (R A : Type*) [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]
/-- Defining generator relations on `TensorAlgebra R (A × A)` for `UniversalEnvelopingAlgebra`. -/
inductive Rel : TensorAlgebra R (A × A) → TensorAlgebra R (A × A) → Prop
  | inl_lie (x y : A) : Rel (TensorAlgebra.ι R (⁅x, y⁆, 0))
      (TensorAlgebra.ι R (x, 0) * TensorAlgebra.ι R (y, 0) -
        TensorAlgebra.ι R (y, 0) * TensorAlgebra.ι R (x, 0))
  | inr_mul_inl (x y : A) : Rel (TensorAlgebra.ι R (0, x) * TensorAlgebra.ι R (y, 0) -
      TensorAlgebra.ι R (y, 0) * TensorAlgebra.ι R (0, x) -
      TensorAlgebra.ι R (0, x) * TensorAlgebra.ι R (0, y) + TensorAlgebra.ι R (0, y * x)) 0
end Rel
end UniversalEnvelopingAlgebra

/-- The *universal multiplicative (left-symmetric) enveloping algebra* of a left pre-Lie
`R`-algebra `A`, constructed as `RingQuot` of `TensorAlgebra R (A × A)`. -/
@[expose] def UniversalEnvelopingAlgebra (R A : Type*) [CommRing R] [LeftPreLieRing A]
    [LeftPreLieAlgebra R A] : Type _ := RingQuot (UniversalEnvelopingAlgebra.Rel R A)

namespace UniversalEnvelopingAlgebra
section Basic
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R A B : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

instance instRing : Ring (UniversalEnvelopingAlgebra R A) :=
  inferInstanceAs <| Ring (RingQuot (Rel R A))

instance instAlgebra : Algebra R (UniversalEnvelopingAlgebra R A) :=
  inferInstanceAs <| Algebra R (RingQuot (Rel R A))

instance instInhabited : Inhabited (UniversalEnvelopingAlgebra R A) :=
  inferInstanceAs <| Inhabited (RingQuot (Rel R A))

variable (R A) in
/-- Surjective `R`-algebra quotient map from `TensorAlgebra R (A × A)`. -/
def mkAlgHom : TensorAlgebra R (A × A) →ₐ[R] UniversalEnvelopingAlgebra R A :=
  RingQuot.mkAlgHom R (Rel R A)

/-- Definitional unfolding of `mkAlgHom`. -/
theorem mkAlgHom_def : mkAlgHom R A = RingQuot.mkAlgHom R (Rel R A) := (rfl)

private theorem mkAlgHom_rel {u v : TensorAlgebra R (A × A)} (h : Rel R A u v) :
    mkAlgHom R A u = mkAlgHom R A v := RingQuot.mkAlgHom_rel R h

variable (R) in
/-- Canonical `R`-linear left-operator inclusion `A →ₗ[R] UniversalEnvelopingAlgebra R A`. -/
def inl : A →ₗ[R] UniversalEnvelopingAlgebra R A :=
  (mkAlgHom R A).toLinearMap.comp ((TensorAlgebra.ι R).comp (LinearMap.inl R A A))

/-- Explicit description of `inl` via `mkAlgHom`. -/
theorem inl_def (x : A) : inl R x = mkAlgHom R A (TensorAlgebra.ι R (x, 0)) := (rfl)

variable (R) in
/-- Canonical `R`-linear right-operator inclusion `A →ₗ[R] UniversalEnvelopingAlgebra R A`. -/
def inr : A →ₗ[R] UniversalEnvelopingAlgebra R A :=
  (mkAlgHom R A).toLinearMap.comp ((TensorAlgebra.ι R).comp (LinearMap.inr R A A))

/-- Explicit description of `inr` via `mkAlgHom`. -/
theorem inr_def (x : A) : inr R x = mkAlgHom R A (TensorAlgebra.ι R (0, x)) := (rfl)

/-- Sub-adjacent Lie bracket relation for `inl` in `UniversalEnvelopingAlgebra R A`. -/
theorem inl_lie (x y : A) : inl R ⁅x, y⁆ = inl R x * inl R y - inl R y * inl R x := by
  simpa only [map_sub, map_mul, ← inl_def] using mkAlgHom_rel (Rel.inl_lie (R := R) x y)

/-- Mixed left-symmetric operator relation between `inr` and `inl`. -/
theorem inr_mul_inl_rel (x y : A) :
    inr R x * inl R y - inl R y * inr R x - inr R x * inr R y + inr R (y * x) = 0 := by
  simpa only [map_add, map_sub, map_mul, map_zero, ← inl_def, ← inr_def] using
    mkAlgHom_rel (Rel.inr_mul_inl (R := R) x y)

variable (R A) in
/-- Universal representation pair `(inl R, inr R)` in `UniversalEnvelopingAlgebra R A`. -/
def universalRepPair : RepPair R A (UniversalEnvelopingAlgebra R A) :=
  ⟨inl R, inr R, inl_lie, inr_mul_inl_rel⟩

/-- Components of `universalRepPair R A`. -/
theorem universalRepPair_def :
    (universalRepPair R A).inl = inl R ∧ (universalRepPair R A).inr = inr R := ⟨rfl, rfl⟩

@[simp, grind =] theorem inl_mul_inl_sub (x y : A) :
    inl R x * inl R y - inl R y * inl R x = inl R ⁅x, y⁆ := (inl_lie x y).symm

@[simp, grind =] theorem inr_mul_inl (x y : A) :
    inr R x * inl R y = inl R y * inr R x + inr R x * inr R y - inr R (y * x) :=
  (universalRepPair R A).inr_mul_inl x y

variable (R) in
/-- Left inclusion `inl R` bundled as a Lie algebra morphism. -/
def inlLieHom : A →ₗ⁅R⁆ UniversalEnvelopingAlgebra R A :=
  { inl R with map_lie' := fun {x y} ↦ inl_lie x y }

/-- Underlying linear map of `inlLieHom`. -/
theorem inlLieHom_def : ((inlLieHom R (A := A)) : A →ₗ[R] UniversalEnvelopingAlgebra R A) = inl R :=
  (rfl)

@[simp, grind =] theorem inlLieHom_apply (x : A) : inlLieHom R x = inl R x := (rfl)

/-- `UniversalEnvelopingAlgebra R A` is generated as a unital `R`-algebra by `inl` and `inr`. -/
theorem adjoin_range_inl_union_range_inr_eq_top :
    Algebra.adjoin R (Set.range (inl R (A := A)) ∪ Set.range (inr R (A := A))) = ⊤ := by
  rw [eq_top_iff]; rintro z -; obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R A) z
  change mkAlgHom R A t ∈ _; induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | ι p =>
    have hp : p = (p.1, 0) + (0, p.2) := by ext <;> simp
    rw [hp, map_add, map_add, ← inl_def, ← inr_def]
    exact add_mem (Algebra.subset_adjoin (Or.inl ⟨p.1, rfl⟩))
      (Algebra.subset_adjoin (Or.inr ⟨p.2, rfl⟩))
  | mul _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  | add _ _ ha hb => rw [map_add]; exact add_mem ha hb

/-- Induction principle for `UniversalEnvelopingAlgebra R A` along `inl`, `inr`, scalars, `+`, `*`.
-/
theorem induction {P : UniversalEnvelopingAlgebra R A → Prop}
    (halg : ∀ r : R, P (algebraMap R (UniversalEnvelopingAlgebra R A) r))
    (hinl : ∀ x : A, P (inl R x)) (hinr : ∀ x : A, P (inr R x))
    (hadd : ∀ u v, P u → P v → P (u + v)) (hmul : ∀ u v, P u → P v → P (u * v))
    (z : UniversalEnvelopingAlgebra R A) : P z := by
  have hz : z ∈ Algebra.adjoin R (Set.range (inl R (A := A)) ∪ Set.range (inr R (A := A))) := by
    rw [adjoin_range_inl_union_range_inr_eq_top]; exact Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem _ hw => rcases hw with ⟨x, rfl⟩ | ⟨x, rfl⟩; exacts [hinl x, hinr x]
  | algebraMap r => exact halg r
  | add _ _ _ _ hu hv => exact hadd _ _ hu hv
  | mul _ _ _ _ hu hv => exact hmul _ _ hu hv

section Lift
variable [Ring B] [Algebra R B]
/-- Extensionality for `R`-algebra homomorphisms out of `UniversalEnvelopingAlgebra R A`. -/
@[ext 1100] theorem algHom_ext {f g : UniversalEnvelopingAlgebra R A →ₐ[R] B}
    (hinl : ∀ x : A, f (inl R x) = g (inl R x)) (hinr : ∀ x : A, f (inr R x) = g (inr R x)) :
    f = g := by
  ext z; induction z using UniversalEnvelopingAlgebra.induction with
  | halg _ => rw [AlgHom.commutes, AlgHom.commutes]
  | hinl x => exact hinl x
  | hinr x => exact hinr x
  | hadd _ _ hu hv => rw [map_add, map_add, hu, hv]
  | hmul _ _ hu hv => rw [map_mul, map_mul, hu, hv]

private def liftAux (p : RepPair R A B) : UniversalEnvelopingAlgebra R A →ₐ[R] B :=
  RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R (LinearMap.coprod p.inl p.inr), fun _ _ h ↦ by
    cases h with | inl_lie _ _ => simp | inr_mul_inl _ _ => simp; abel⟩

private theorem liftAux_inl (p : RepPair R A B) (x : A) : liftAux p (inl R x) = p.inl x := by
  change RingQuot.liftAlgHom R _ (RingQuot.mkAlgHom R (Rel R A) (TensorAlgebra.ι R (x, 0))) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]; simp

private theorem liftAux_inr (p : RepPair R A B) (x : A) : liftAux p (inr R x) = p.inr x := by
  change RingQuot.liftAlgHom R _ (RingQuot.mkAlgHom R (Rel R A) (TensorAlgebra.ι R (0, x))) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]; simp

variable (R) in
/-- Universal property of `UniversalEnvelopingAlgebra R A`: representation pairs `RepPair R A B`
correspond bijectively to `R`-algebra homomorphisms `UniversalEnvelopingAlgebra R A →ₐ[R] B`. -/
def lift : RepPair R A B ≃ (UniversalEnvelopingAlgebra R A →ₐ[R] B) where
  toFun := liftAux
  invFun F := (universalRepPair R A).comp F
  left_inv p := by ext x; exacts [liftAux_inl p x, liftAux_inr p x]
  right_inv F := algHom_ext (fun x ↦ liftAux_inl _ x) (fun x ↦ liftAux_inr _ x)

@[simp, grind =] theorem lift_inl (p : RepPair R A B) (x : A) : lift R p (inl R x) = p.inl x :=
  liftAux_inl p x

@[simp, grind =] theorem lift_inr (p : RepPair R A B) (x : A) : lift R p (inr R x) = p.inr x :=
  liftAux_inr p x

@[simp, grind =] theorem lift_symm_apply (F : UniversalEnvelopingAlgebra R A →ₐ[R] B) :
    (lift R).symm F = (universalRepPair R A).comp F := (rfl)

/-- Unique characterization of `lift R p` via `universalRepPair`. -/
theorem lift_def (p : RepPair R A B) : (universalRepPair R A).comp (lift R p) = p :=
  (lift R).symm_apply_apply p
end Lift
end Basic

/-! ### 3. Canonical Maps, Left and Right Subalgebras, Augmentation, and Right Ideal -/

section SubalgebrasAndAugmentation
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R A : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

section Defs
variable (R A)
/-- Canonical `R`-algebra homomorphism from `_root_.UniversalEnvelopingAlgebra R A`. -/
def ofLieEnveloping : _root_.UniversalEnvelopingAlgebra R A →ₐ[R] UniversalEnvelopingAlgebra R A :=
  _root_.UniversalEnvelopingAlgebra.lift R (inlLieHom R (A := A))

/-- Definitional characterization of `ofLieEnveloping`. -/
theorem ofLieEnveloping_def :
    ofLieEnveloping R A = _root_.UniversalEnvelopingAlgebra.lift R (inlLieHom R (A := A)) := (rfl)

/-- Canonical `R`-algebra homomorphism from `TensorAlgebra R A`, lifting `inr R`. -/
def ofTensorAlgebra : TensorAlgebra R A →ₐ[R] UniversalEnvelopingAlgebra R A :=
  TensorAlgebra.lift R (inr R (A := A))

/-- Definitional characterization of `ofTensorAlgebra`. -/
theorem ofTensorAlgebra_def : ofTensorAlgebra R A = TensorAlgebra.lift R (inr R (A := A)) := (rfl)

/-- The *left subalgebra* `(ofLieEnveloping R A).range` of `UniversalEnvelopingAlgebra R A`. -/
@[expose] def leftSubalgebra : Subalgebra R (UniversalEnvelopingAlgebra R A) :=
  (ofLieEnveloping R A).range

/-- Definitional unfolding of `leftSubalgebra`. -/
theorem leftSubalgebra_def : leftSubalgebra R A = (ofLieEnveloping R A).range := (rfl)

/-- The *right subalgebra* `(ofTensorAlgebra R A).range` of `UniversalEnvelopingAlgebra R A`. -/
@[expose] def rightSubalgebra : Subalgebra R (UniversalEnvelopingAlgebra R A) :=
  (ofTensorAlgebra R A).range

/-- Definitional unfolding of `rightSubalgebra`. -/
theorem rightSubalgebra_def : rightSubalgebra R A = (ofTensorAlgebra R A).range := (rfl)

private def augmentationRepPair : RepPair R A (_root_.UniversalEnvelopingAlgebra R A) where
  inl := (_root_.UniversalEnvelopingAlgebra.ι R).toLinearMap
  inr := 0
  inl_lie x y := by
    have h := (_root_.UniversalEnvelopingAlgebra.ι R).map_lie x y
    rwa [LieRing.of_associative_ring_bracket] at h
  inr_mul_inl_rel _ _ := by simp

/-- Augmentation `R`-algebra homomorphism onto `_root_.UniversalEnvelopingAlgebra R A`. -/
def augmentation : UniversalEnvelopingAlgebra R A →ₐ[R] _root_.UniversalEnvelopingAlgebra R A :=
  lift R (augmentationRepPair R A)

/-- Action of `augmentation` on `inl` and `inr`. -/
theorem augmentation_def (x : A) :
    augmentation R A (inl R x) = _root_.UniversalEnvelopingAlgebra.ι R x ∧
      augmentation R A (inr R x) = 0 := by simp [augmentation, augmentationRepPair]

/-- The *right-multiplication augmentation ideal* `RingHom.ker (augmentation R A)`. -/
@[expose] def rightIdeal : Ideal (UniversalEnvelopingAlgebra R A) := RingHom.ker (augmentation R A)

/-- Definitional unfolding of `rightIdeal`. -/
theorem rightIdeal_def : rightIdeal R A = RingHom.ker (augmentation R A) := (rfl)

instance instIsTwoSidedRightIdeal : (rightIdeal R A).IsTwoSided :=
  inferInstanceAs (RingHom.ker (augmentation R A)).IsTwoSided
end Defs

@[grind =] theorem ofLieEnveloping_ι (x : A) :
    ofLieEnveloping R A (_root_.UniversalEnvelopingAlgebra.ι R x) = inl R x :=
  _root_.UniversalEnvelopingAlgebra.lift_ι_apply R (inlLieHom R) x

@[simp, grind =] theorem ofLieEnveloping_mkAlgHom_ι (x : A) :
    ofLieEnveloping R A (_root_.UniversalEnvelopingAlgebra.mkAlgHom R A (TensorAlgebra.ι R x)) =
      inl R x := by
  rw [← _root_.UniversalEnvelopingAlgebra.ι_apply, ofLieEnveloping_ι]

@[simp, grind =] theorem ofTensorAlgebra_ι (x : A) :
    ofTensorAlgebra R A (TensorAlgebra.ι R x) = inr R x := TensorAlgebra.lift_ι_apply (inr R) x

@[simp, grind =] theorem mem_leftSubalgebra_iff {z : UniversalEnvelopingAlgebra R A} :
    z ∈ leftSubalgebra R A ↔ ∃ u, ofLieEnveloping R A u = z := Iff.rfl

@[simp, grind =] theorem mem_rightSubalgebra_iff {z : UniversalEnvelopingAlgebra R A} :
    z ∈ rightSubalgebra R A ↔ ∃ w, ofTensorAlgebra R A w = z := Iff.rfl

@[simp, grind =] theorem augmentation_inl (x : A) :
    augmentation R A (inl R x) = _root_.UniversalEnvelopingAlgebra.ι R x :=
  (augmentation_def R A x).1

@[simp, grind =] theorem augmentation_inr (x : A) : augmentation R A (inr R x) = 0 :=
  (augmentation_def R A x).2

@[simp, grind =] theorem mem_rightIdeal_iff {z : UniversalEnvelopingAlgebra R A} :
    z ∈ rightIdeal R A ↔ augmentation R A z = 0 := RingHom.mem_ker

theorem inr_mem_rightIdeal (x : A) : inr R x ∈ rightIdeal R A := by
  rw [mem_rightIdeal_iff, augmentation_inr]

@[simp, grind =] theorem augmentation_ofLieEnveloping (u : _root_.UniversalEnvelopingAlgebra R A) :
    augmentation R A (ofLieEnveloping R A u) = u := by
  have hc : (augmentation R A).comp (ofLieEnveloping R A) = AlgHom.id R _ := by
    apply _root_.UniversalEnvelopingAlgebra.hom_ext; ext x
    change augmentation R A (ofLieEnveloping R A (_root_.UniversalEnvelopingAlgebra.ι R x)) = _
    rw [ofLieEnveloping_ι, augmentation_inl]; rfl
  exact AlgHom.congr_fun hc u

section Structure
variable (R A)
/-- `leftSubalgebra R A` equals `Algebra.adjoin R (Set.range (inl R))`. -/
theorem leftSubalgebra_eq_adjoin :
    leftSubalgebra R A = Algebra.adjoin R (Set.range (inl R (A := A))) := by
  rw [leftSubalgebra_def, ← Algebra.map_top,
    ← TauCeti.UniversalEnvelopingAlgebra.adjoin_range_ι R A, AlgHom.map_adjoin,
    ← Set.range_comp, Function.comp_def]; simp only [ofLieEnveloping_ι]

/-- `rightSubalgebra R A` equals `Algebra.adjoin R (Set.range (inr R))`. -/
theorem rightSubalgebra_eq_adjoin :
    rightSubalgebra R A = Algebra.adjoin R (Set.range (inr R (A := A))) :=
  TensorAlgebra.range_lift (inr R)

/-- `ofLieEnveloping R A` is unconditionally injective over every commutative ring `R`. -/
theorem ofLieEnveloping_injective : Function.Injective (ofLieEnveloping R A) :=
  Function.LeftInverse.injective (augmentation_ofLieEnveloping (R := R) (A := A))

/-- Canonical `R`-algebra isomorphism `_root_.UniversalEnvelopingAlgebra R A ≃ₐ[R]
leftSubalgebra R A`. -/
noncomputable def leftSubalgebraAlgEquiv :
    _root_.UniversalEnvelopingAlgebra R A ≃ₐ[R] leftSubalgebra R A :=
  AlgEquiv.ofInjective (ofLieEnveloping R A) (ofLieEnveloping_injective R A)

/-- Underlying action of `leftSubalgebraAlgEquiv`. -/
theorem leftSubalgebraAlgEquiv_def (u : _root_.UniversalEnvelopingAlgebra R A) :
    (leftSubalgebraAlgEquiv R A u : UniversalEnvelopingAlgebra R A) = ofLieEnveloping R A u := (rfl)

/-- `rightIdeal R A` equals the two-sided ideal generated by `Set.range (inr R)`. -/
theorem rightIdeal_eq_asIdeal_span :
    rightIdeal R A = (TwoSidedIdeal.span (Set.range (inr R (A := A)))).asIdeal := by
  set J := (TwoSidedIdeal.span (Set.range (inr R (A := A)))).asIdeal
  let d (w : UniversalEnvelopingAlgebra R A) := w - ofLieEnveloping R A (augmentation R A w)
  refine le_antisymm (fun z hz ↦ ?_) fun z hz ↦ ?_
  · have hmod : ∀ w, d w ∈ J := fun w ↦ by
      induction w using UniversalEnvelopingAlgebra.induction with
      | halg _ => simp only [d, AlgHom.commutes, sub_self]; exact J.zero_mem
      | hinl _ => simp only [d, augmentation_inl, ofLieEnveloping_ι, sub_self]; exact J.zero_mem
      | hinr x =>
        simp only [d, augmentation_inr, map_zero, sub_zero]
        exact TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span ⟨x, rfl⟩)
      | hadd u v hu hv =>
        have eq : d (u + v) = d u + d v := by simp only [d, map_add]; abel
        exact eq ▸ J.add_mem hu hv
      | hmul u v hu hv =>
        have eq : d (u * v) = d u * v + ofLieEnveloping R A (augmentation R A u) * d v := by
          simp only [d, map_mul, sub_mul, mul_sub]; abel
        exact eq ▸ J.add_mem (Ideal.mul_mem_right v J hu) (J.mul_mem_left _ hv)
    simpa [d, mem_rightIdeal_iff.mp hz] using hmod z
  · have hle : TwoSidedIdeal.span (Set.range (inr R (A := A))) ≤ (rightIdeal R A).toTwoSided := by
      rw [TwoSidedIdeal.span_le]; rintro _ ⟨x, rfl⟩
      exact Ideal.mem_toTwoSided.mpr (inr_mem_rightIdeal x)
    exact Ideal.mem_toTwoSided.mp (hle (TwoSidedIdeal.mem_asIdeal.mp hz))

/-- Canonical `R`-algebra isomorphism
`(UniversalEnvelopingAlgebra R A ⧸ rightIdeal R A) ≃ₐ[R] _root_.UniversalEnvelopingAlgebra R A`. -/
def quotientRightIdealAlgEquiv :
    (UniversalEnvelopingAlgebra R A ⧸ rightIdeal R A) ≃ₐ[R]
      _root_.UniversalEnvelopingAlgebra R A :=
  Ideal.quotientKerAlgEquivOfRightInverse
    (f := augmentation R A) (g := ofLieEnveloping R A) (augmentation_ofLieEnveloping (R := R))

/-- Underlying `AlgHom` of `quotientRightIdealAlgEquiv`. -/
theorem quotientRightIdealAlgEquiv_def :
    (quotientRightIdealAlgEquiv R A).toAlgHom = Ideal.kerLiftAlg (augmentation R A) := (rfl)

/-- Direct-sum module complement decomposition `leftSubalgebra R A ⊕ rightIdeal R A`. -/
theorem isCompl_leftSubalgebra_rightIdeal :
    IsCompl (leftSubalgebra R A).toSubmodule ((rightIdeal R A).restrictScalars R) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]; rintro z ⟨⟨u, rfl⟩, hz⟩; rw [Submodule.mem_bot]
    have h0 : augmentation R A (ofLieEnveloping R A u) = 0 := mem_rightIdeal_iff.mp hz
    rw [augmentation_ofLieEnveloping] at h0; rw [h0, map_zero]
  · rw [eq_top_iff]; intro z _
    have hs : z = ofLieEnveloping R A (augmentation R A z) +
        (z - ofLieEnveloping R A (augmentation R A z)) := by abel
    rw [hs]; refine Submodule.add_mem_sup ⟨augmentation R A z, rfl⟩ ?_
    change z - ofLieEnveloping R A (augmentation R A z) ∈ rightIdeal R A
    rw [mem_rightIdeal_iff, map_sub, augmentation_ofLieEnveloping, sub_self]
end Structure

@[simp, grind =] theorem coe_leftSubalgebraAlgEquiv (u : _root_.UniversalEnvelopingAlgebra R A) :
    (leftSubalgebraAlgEquiv R A u : UniversalEnvelopingAlgebra R A) = ofLieEnveloping R A u := (rfl)

@[simp, grind =] theorem leftSubalgebraAlgEquiv_symm_apply (z : leftSubalgebra R A) :
    (leftSubalgebraAlgEquiv R A).symm z = augmentation R A z := by
  apply ofLieEnveloping_injective R A; rw [← coe_leftSubalgebraAlgEquiv, AlgEquiv.apply_symm_apply]
  obtain ⟨u, hz⟩ := mem_leftSubalgebra_iff.mp z.2; rw [← hz, augmentation_ofLieEnveloping]

@[simp, grind =] theorem quotientRightIdealAlgEquiv_mk (z : UniversalEnvelopingAlgebra R A) :
    quotientRightIdealAlgEquiv R A (Ideal.Quotient.mk (rightIdeal R A) z) = augmentation R A z :=
  (rfl)

@[simp, grind =] theorem quotientRightIdealAlgEquiv_symm_apply
    (u : _root_.UniversalEnvelopingAlgebra R A) :
    (quotientRightIdealAlgEquiv R A).symm u =
      Ideal.Quotient.mk (rightIdeal R A) (ofLieEnveloping R A u) := (rfl)
end SubalgebrasAndAugmentation

/-! ### 4. Smash-Product Derivations and Unconditional Tensor Factorization -/

section SmashTensor
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R A : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

section Abbrev
variable (R A)
private abbrev UEA := _root_.UniversalEnvelopingAlgebra R A

private abbrev TA := TensorAlgebra R A

private abbrev EndTA := Module.End R (TA R A)

private abbrev SmashMod := UEA R A ⊗[R] TA R A
end Abbrev

variable (R) in
private def smashTrivHom (y : A) : TA R A →ₐ[R] TrivSqZeroExt (TA R A) (TA R A) :=
  TensorAlgebra.lift R <|
    (TrivSqZeroExt.inlAlgHom R (TA R A) (TA R A)).toLinearMap.comp (TensorAlgebra.ι R) +
      ((TrivSqZeroExt.inrHom (TA R A) (TA R A)).restrictScalars R).comp
        ((LinearMap.mulRight R (TensorAlgebra.ι R y)).comp (TensorAlgebra.ι R) -
          (TensorAlgebra.ι R).comp (LinearMap.mulLeft R y))

private theorem fst_smashTrivHom (y : A) (w : TA R A) : (smashTrivHom R y w).fst = w := by
  have hc : (TrivSqZeroExt.fstHom R (TA R A) (TA R A)).comp (smashTrivHom R y) = AlgHom.id R _ :=
    TensorAlgebra.hom_ext <| LinearMap.ext fun x ↦ by simp [smashTrivHom]
  exact AlgHom.congr_fun hc w

variable (R) in
/-- Right-action smash derivation `D_y` of `TensorAlgebra R A` satisfying
`D_y (ι x) = ι x * ι y - ι (y * x)`. -/
def smashDeriv (y : A) : TauCeti.derivationLieAlgebra R (TensorAlgebra R A) :=
  ⟨((TrivSqZeroExt.sndHom (TA R A) (TA R A)).restrictScalars R).comp (smashTrivHom R y).toLinearMap,
    TauCeti.mem_derivationLieAlgebra.mpr fun w₁ w₂ ↦ by
      change (smashTrivHom R y (w₁ * w₂)).snd =
        (smashTrivHom R y w₁).snd * w₂ + w₁ * (smashTrivHom R y w₂).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, fst_smashTrivHom, fst_smashTrivHom,
        smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, add_comm]⟩

@[simp, grind =] theorem smashDeriv_ι (y x : A) :
    (smashDeriv R y : Module.End R (TensorAlgebra R A)) (TensorAlgebra.ι R x) =
      TensorAlgebra.ι R x * TensorAlgebra.ι R y - TensorAlgebra.ι R (y * x) := by
  change (smashTrivHom R y (TensorAlgebra.ι R x)).snd = _; simp [smashTrivHom]

private theorem derivation_tensorAlgebra_ext {D E : TauCeti.derivationLieAlgebra R (TA R A)}
    (h : ∀ x : A, (D : EndTA R A) (TensorAlgebra.ι R x) = (E : EndTA R A) (TensorAlgebra.ι R x)) :
    D = E := by
  ext w; induction w using TensorAlgebra.induction with
  | algebraMap _ =>
    rw [TauCeti.derivationLieAlgebra.map_algebraMap, TauCeti.derivationLieAlgebra.map_algebraMap]
  | ι x => exact h x
  | mul _ _ ha hb =>
    rw [TauCeti.derivationLieAlgebra.leibniz, TauCeti.derivationLieAlgebra.leibniz, ha, hb]
  | add _ _ ha hb => rw [map_add, map_add, ha, hb]

/-- Uniqueness characterization of `smashDeriv R y`. -/
theorem smashDeriv_def (y : A) (D : TauCeti.derivationLieAlgebra R (TensorAlgebra R A))
    (hD : ∀ x : A, (D : Module.End R (TensorAlgebra R A)) (TensorAlgebra.ι R x) =
      TensorAlgebra.ι R x * TensorAlgebra.ι R y - TensorAlgebra.ι R (y * x)) :
    D = smashDeriv R y := derivation_tensorAlgebra_ext fun x ↦ (hD x).trans (smashDeriv_ι y x).symm

/-- `y ↦ smashDeriv R y` reverses Lie brackets: `⁅smashDeriv R z, smashDeriv R y⁆ =
smashDeriv R ⁅y, z⁆`. -/
@[simp, grind =] theorem smashDeriv_lie (y z : A) :
    ⁅smashDeriv R z, smashDeriv R y⁆ = smashDeriv R ⁅y, z⁆ := by
  apply derivation_tensorAlgebra_ext; intro x
  simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, mul_apply_eq_comp,
    LinearMap.sub_apply, smashDeriv_ι, map_sub, TauCeti.derivationLieAlgebra.leibniz]
  have hass := neg_eq_zero.mpr (sub_eq_zero.mpr (LeftPreLieRing.assoc_symm y z x))
  simp only [associator_apply] at hass
  have hmul : y * (z * x) - z * (y * x) = ⁅y, z⁆ * x := by
    rw [Ring.lie_def, sub_mul]; exact eq_of_sub_eq_zero (by abel_nf at hass ⊢; exact hass)
  have hι : TensorAlgebra.ι R (⁅y, z⁆ * x) =
      TensorAlgebra.ι R (y * (z * x)) - TensorAlgebra.ι R (z * (y * x)) := by rw [← hmul, map_sub]
  have hyz : TensorAlgebra.ι R x * TensorAlgebra.ι R ⁅y, z⁆ =
      TensorAlgebra.ι R x * TensorAlgebra.ι R (y * z) -
        TensorAlgebra.ι R x * TensorAlgebra.ι R (z * y) := by rw [Ring.lie_def, map_sub, mul_sub]
  simp only [sub_mul, mul_sub, mul_assoc, hyz, hι]; abel

private theorem smashDeriv_add (y₁ y₂ : A) :
    smashDeriv R (y₁ + y₂) = smashDeriv R y₁ + smashDeriv R y₂ :=
  derivation_tensorAlgebra_ext fun x ↦ by
    change (smashDeriv R (y₁ + y₂) : EndTA R A) _ =
      (smashDeriv R y₁ : EndTA R A) _ + (smashDeriv R y₂ : EndTA R A) _
    simp only [smashDeriv_ι, map_add, mul_add, add_mul]; abel

private theorem smashDeriv_smul (r : R) (y : A) : smashDeriv R (r • y) = r • smashDeriv R y :=
  derivation_tensorAlgebra_ext fun x ↦ by
    change (smashDeriv R (r • y) : EndTA R A) _ = r • (smashDeriv R y : EndTA R A) _
    simp only [smashDeriv_ι, map_smul, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- Commutation formula moving `inl R y` across `ofTensorAlgebra R A w`. -/
theorem ofTensorAlgebra_mul_inl (w : TensorAlgebra R A) (y : A) :
    ofTensorAlgebra R A w * inl R y = inl R y * ofTensorAlgebra R A w +
      ofTensorAlgebra R A ((smashDeriv R y : Module.End R (TensorAlgebra R A)) w) := by
  induction w using TensorAlgebra.induction with
  | algebraMap _ =>
    rw [AlgHom.commutes, Algebra.commutes, TauCeti.derivationLieAlgebra.map_algebraMap,
      map_zero, add_zero]
  | ι x => simp only [ofTensorAlgebra_ι, inr_mul_inl, smashDeriv_ι, map_sub, map_mul, add_sub_assoc]
  | mul _ _ ha hb =>
    rw [map_mul, mul_assoc, hb, mul_add, ← mul_assoc, ha, add_mul, mul_assoc,
      TauCeti.derivationLieAlgebra.leibniz, map_add, map_mul, map_mul, add_assoc]
  | add _ _ ha hb => rw [map_add, add_mul, ha, hb, mul_add, map_add, map_add]; abel

section SmashOps
variable (R A)
private def smashLeftEnd : A →ₗ[R] Module.End R (SmashMod R A) where
  toFun y := TensorProduct.map (LinearMap.mulRight R (_root_.UniversalEnvelopingAlgebra.ι R y))
      LinearMap.id + TensorProduct.map LinearMap.id (smashDeriv R y : EndTA R A)
  map_add' _ _ := TensorProduct.ext' fun _ _ ↦ by
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.mulRight_apply,
      LinearMap.id_apply, map_add, mul_add, smashDeriv_add, AddMemClass.coe_add,
      TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
  map_smul' _ _ := TensorProduct.ext' fun _ _ ↦ by
    simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.add_apply,
      TensorProduct.map_tmul, LinearMap.mulRight_apply, LinearMap.id_apply, map_smul,
      mul_smul_comm, smashDeriv_smul, SetLike.val_smul, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul, smul_add]

private def smashRightEnd : A →ₗ[R] Module.End R (SmashMod R A) where
  toFun x := TensorProduct.map LinearMap.id (LinearMap.mulRight R (TensorAlgebra.ι R x))
  map_add' _ _ := TensorProduct.ext' fun _ _ ↦ by simp [mul_add, TensorProduct.tmul_add]
  map_smul' _ _ := TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.tmul_smul]

private def smashRepPair : RepPair R A (Module.End R (SmashMod R A))ᵐᵒᵖ where
  inl := (MulOpposite.opLinearEquiv R).toLinearMap.comp (smashLeftEnd R A)
  inr := (MulOpposite.opLinearEquiv R).toLinearMap.comp (smashRightEnd R A)
  inl_lie x y := MulOpposite.unop_injective <| TensorProduct.ext' fun u w ↦ by
    let ιU := _root_.UniversalEnvelopingAlgebra.ι R (L := A)
    change smashLeftEnd R A ⁅x, y⁆ (u ⊗ₜ w) =
      smashLeftEnd R A y (smashLeftEnd R A x (u ⊗ₜ w)) -
        smashLeftEnd R A x (smashLeftEnd R A y (u ⊗ₜ w))
    have hU : u * (ιU x * ιU y) - u * (ιU y * ιU x) = u * ιU ⁅x, y⁆ := by
      rw [← mul_sub, ← LieRing.of_associative_ring_bracket, ← ιU.map_lie x y]
    have hD : (smashDeriv R y : EndTA R A) ((smashDeriv R x : EndTA R A) w) -
        (smashDeriv R x : EndTA R A) ((smashDeriv R y : EndTA R A) w) =
        (smashDeriv R ⁅x, y⁆ : EndTA R A) w := by
      simpa only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
        LinearMap.sub_apply, mul_apply_eq_comp] using
        congrArg (fun E : TauCeti.derivationLieAlgebra R (TA R A) ↦ (E : EndTA R A) w)
          (smashDeriv_lie x y)
    simp only [smashLeftEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      TensorProduct.map_tmul, LinearMap.mulRight_apply, LinearMap.id_apply, mul_assoc]
    rw [← hU, ← hD, TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel
  inr_mul_inl_rel x y := MulOpposite.unop_injective <| TensorProduct.ext' fun u w ↦ by
    change smashLeftEnd R A y (smashRightEnd R A x (u ⊗ₜ w)) -
        smashRightEnd R A x (smashLeftEnd R A y (u ⊗ₜ w)) -
        smashRightEnd R A y (smashRightEnd R A x (u ⊗ₜ w)) +
        smashRightEnd R A (y * x) (u ⊗ₜ w) = 0
    simp only [smashLeftEnd, smashRightEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      map_add, TensorProduct.map_tmul, LinearMap.mulRight_apply, LinearMap.id_apply,
      TauCeti.derivationLieAlgebra.leibniz, smashDeriv_ι, mul_sub, TensorProduct.tmul_add,
      TensorProduct.tmul_sub, mul_assoc]; abel

private def rightActHom : UniversalEnvelopingAlgebra R A →ₐ[R] (Module.End R (SmashMod R A))ᵐᵒᵖ :=
  lift R (smashRepPair R A)

private def mulMap : SmashMod R A →ₗ[R] UniversalEnvelopingAlgebra R A :=
  TensorProduct.lift <| ((LinearMap.mul R (UniversalEnvelopingAlgebra R A)).comp
    (ofLieEnveloping R A).toLinearMap).compl₂ (ofTensorAlgebra R A).toLinearMap
end SmashOps

private abbrev rightAct (m : SmashMod R A) (z : UniversalEnvelopingAlgebra R A) :=
  (rightActHom R A z).unop m

private theorem rightAct_mul (m : SmashMod R A) (z₁ z₂ : UniversalEnvelopingAlgebra R A) :
    rightAct m (z₁ * z₂) = rightAct (rightAct m z₁) z₂ := by simp [rightAct, map_mul]

private theorem rightAct_inl (u : UEA R A) (w : TA R A) (y : A) :
    rightAct (u ⊗ₜ[R] w) (inl R y) = (u * _root_.UniversalEnvelopingAlgebra.ι R y) ⊗ₜ[R] w +
      u ⊗ₜ[R] (smashDeriv R y : EndTA R A) w := by
  simp [rightAct, rightActHom, smashRepPair, smashLeftEnd]

private theorem rightAct_inr (u : UEA R A) (w : TA R A) (x : A) :
    rightAct (u ⊗ₜ[R] w) (inr R x) = u ⊗ₜ[R] (w * TensorAlgebra.ι R x) := by
  simp [rightAct, rightActHom, smashRepPair, smashRightEnd]

private theorem mulMap_tmul (u : UEA R A) (w : TA R A) :
    mulMap R A (u ⊗ₜ[R] w) = ofLieEnveloping R A u * ofTensorAlgebra R A w := rfl

private theorem mulMap_rightAct (m : SmashMod R A) (z : UniversalEnvelopingAlgebra R A) :
    mulMap R A (rightAct m z) = mulMap R A m * z := by
  induction z using UniversalEnvelopingAlgebra.induction generalizing m with
  | halg r =>
    have hr : rightAct m (algebraMap R _ r) = r • m := by
      simp [rightAct, Algebra.algebraMap_eq_smul_one]
    rw [hr, map_smul, ← Algebra.commutes r (mulMap R A m), Algebra.smul_def]
  | hinl y =>
    have hlin : (mulMap R A).comp (rightActHom R A (inl R y)).unop =
        (LinearMap.mulRight R (inl R y)).comp (mulMap R A) := TensorProduct.ext' fun u w ↦ by
      change mulMap R A (rightAct (u ⊗ₜ w) (inl R y)) = mulMap R A (u ⊗ₜ w) * inl R y
      rw [rightAct_inl, map_add, mulMap_tmul, mulMap_tmul, mulMap_tmul, map_mul, ofLieEnveloping_ι,
        mul_assoc, ← mul_add, ← ofTensorAlgebra_mul_inl, mul_assoc]
    exact LinearMap.congr_fun hlin m
  | hinr x =>
    have hlin : (mulMap R A).comp (rightActHom R A (inr R x)).unop =
        (LinearMap.mulRight R (inr R x)).comp (mulMap R A) := TensorProduct.ext' fun u w ↦ by
      change mulMap R A (rightAct (u ⊗ₜ w) (inr R x)) = mulMap R A (u ⊗ₜ w) * inr R x
      rw [rightAct_inr, mulMap_tmul, mulMap_tmul, map_mul, ofTensorAlgebra_ι, mul_assoc]
    exact LinearMap.congr_fun hlin m
  | hadd _ _ h₁ h₂ => simp [rightAct, h₁, h₂, mul_add]
  | hmul _ _ h₁ h₂ => rw [rightAct_mul, h₂, h₁, mul_assoc]

private theorem rightAct_ofLieEnveloping (u u' : UEA R A) :
    rightAct (u' ⊗ₜ[R] (1 : TA R A)) (ofLieEnveloping R A u) = (u' * u) ⊗ₜ[R] (1 : TA R A) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing u' with
  | ι y =>
    rw [ofLieEnveloping_ι, rightAct_inl, TauCeti.derivationLieAlgebra.apply_one_eq_zero,
      TensorProduct.tmul_zero, add_zero]
  | algebraMap r =>
    have hr : rightAct (u' ⊗ₜ[R] (1 : TA R A)) (ofLieEnveloping R A (algebraMap R _ r)) =
        r • (u' ⊗ₜ[R] 1) := by simp [rightAct, Algebra.algebraMap_eq_smul_one]
    rw [hr, TensorProduct.smul_tmul', Algebra.smul_def, Algebra.commutes]
  | add _ _ ha hb => simp [rightAct, ha, hb, mul_add, TensorProduct.add_tmul]
  | mul _ _ ha hb => rw [map_mul, rightAct_mul, ha, hb, mul_assoc]

private theorem rightAct_ofTensorAlgebra (u : UEA R A) (w w' : TA R A) :
    rightAct (u ⊗ₜ[R] w') (ofTensorAlgebra R A w) = u ⊗ₜ[R] (w' * w) := by
  induction w using TensorAlgebra.induction generalizing w' with
  | algebraMap r =>
    have hr : rightAct (u ⊗ₜ[R] w') (ofTensorAlgebra R A (algebraMap R _ r)) =
        r • (u ⊗ₜ[R] w') := by simp [rightAct, Algebra.algebraMap_eq_smul_one]
    rw [hr, ← TensorProduct.tmul_smul, Algebra.smul_def, Algebra.commutes]
  | ι x => rw [ofTensorAlgebra_ι, rightAct_inr]
  | mul _ _ ha hb => rw [map_mul, rightAct_mul, ha, hb, mul_assoc]
  | add _ _ ha hb => simp [rightAct, ha, hb, mul_add, TensorProduct.tmul_add]

variable (R A) in
/-- **Unconditional smash-product tensor factorization**: over any commutative ring `R`,
multiplication induces an `R`-linear isomorphism
`(_root_.UniversalEnvelopingAlgebra R A ⊗[R] TensorAlgebra R A) ≃ₗ[R]
UniversalEnvelopingAlgebra R A`. -/
def tensorEquiv :
    (_root_.UniversalEnvelopingAlgebra R A ⊗[R] TensorAlgebra R A) ≃ₗ[R]
      UniversalEnvelopingAlgebra R A :=
  LinearEquiv.ofLinearMap (mulMap R A)
    ⟨⟨fun z ↦ rightAct (1 ⊗ₜ[R] 1) z, fun _ _ ↦ by simp [rightAct]⟩, fun _ _ ↦ by simp [rightAct]⟩
    (LinearMap.ext fun z ↦ by
      change mulMap R A (rightAct (1 ⊗ₜ[R] 1) z) = z
      rw [mulMap_rightAct, mulMap_tmul, map_one, map_one, one_mul, one_mul])
    (TensorProduct.ext' fun u w ↦ by
      change rightAct (1 ⊗ₜ[R] 1) (ofLieEnveloping R A u * ofTensorAlgebra R A w) = u ⊗ₜ[R] w
      rw [rightAct_mul, rightAct_ofLieEnveloping, one_mul, rightAct_ofTensorAlgebra, one_mul])

/-- Pure-tensor formula for `tensorEquiv`. -/
theorem tensorEquiv_def (u : _root_.UniversalEnvelopingAlgebra R A) (w : TensorAlgebra R A) :
    tensorEquiv R A (u ⊗ₜ[R] w) = ofLieEnveloping R A u * ofTensorAlgebra R A w := (rfl)

@[simp, grind =] theorem tensorEquiv_tmul
    (u : _root_.UniversalEnvelopingAlgebra R A) (w : TensorAlgebra R A) :
    tensorEquiv R A (u ⊗ₜ[R] w) = ofLieEnveloping R A u * ofTensorAlgebra R A w := (rfl)

@[simp, grind =] theorem tensorEquiv_symm_ofLieEnveloping_mul_ofTensorAlgebra
    (u : _root_.UniversalEnvelopingAlgebra R A) (w : TensorAlgebra R A) :
    (tensorEquiv R A).symm (ofLieEnveloping R A u * ofTensorAlgebra R A w) = u ⊗ₜ[R] w :=
  (tensorEquiv R A).symm_apply_apply (u ⊗ₜ[R] w)

@[simp, grind =] theorem tensorEquiv_symm_ofTensorAlgebra (w : TensorAlgebra R A) :
    (tensorEquiv R A).symm (ofTensorAlgebra R A w) = 1 ⊗ₜ[R] w := by
  simpa using tensorEquiv_symm_ofLieEnveloping_mul_ofTensorAlgebra 1 w

variable (R A) in
/-- `ofTensorAlgebra R A` is unconditionally injective over every commutative ring `R`. -/
theorem ofTensorAlgebra_injective : Function.Injective (ofTensorAlgebra R A) := by
  let εU := _root_.UniversalEnvelopingAlgebra.lift R (0 : A →ₗ⁅R⁆ R)
  let ret := (TensorProduct.lid R (TA R A)).toLinearMap.comp <|
    (TensorProduct.map εU.toLinearMap LinearMap.id).comp (tensorEquiv R A).symm.toLinearMap
  exact Function.LeftInverse.injective (g := ret) fun w ↦ by simp [ret, εU]

variable (R A) in
/-- Canonical `R`-algebra isomorphism `TensorAlgebra R A ≃ₐ[R] rightSubalgebra R A`. -/
noncomputable def rightSubalgebraAlgEquivTensorAlgebra :
    TensorAlgebra R A ≃ₐ[R] rightSubalgebra R A :=
  AlgEquiv.ofInjective (ofTensorAlgebra R A) (ofTensorAlgebra_injective R A)

/-- Underlying action of `rightSubalgebraAlgEquivTensorAlgebra`. -/
theorem rightSubalgebraAlgEquivTensorAlgebra_def (w : TensorAlgebra R A) :
    (rightSubalgebraAlgEquivTensorAlgebra R A w : UniversalEnvelopingAlgebra R A) =
      ofTensorAlgebra R A w := (rfl)

@[simp, grind =] theorem coe_rightSubalgebraAlgEquivTensorAlgebra (w : TensorAlgebra R A) :
    (rightSubalgebraAlgEquivTensorAlgebra R A w : UniversalEnvelopingAlgebra R A) =
      ofTensorAlgebra R A w := (rfl)

variable (R A) in
/-- `inr R : A →ₗ[R] UniversalEnvelopingAlgebra R A` is unconditionally injective. -/
theorem inr_injective : Function.Injective (inr R (A := A)) := fun _ _ h ↦
  (TensorAlgebra.ι_leftInverse (R := R) (M := A)).injective <|
    ofTensorAlgebra_injective R A (by simpa only [ofTensorAlgebra_ι] using h)

variable (R A) in
/-- Whenever `A` is free over `R`, `inl R : A →ₗ[R] UniversalEnvelopingAlgebra R A` is injective. -/
theorem inl_injective [Module.Free R A] : Function.Injective (inl R (A := A)) := fun _ _ h ↦
  TauCeti.UniversalEnvelopingAlgebra.ι_injective R A <|
    ofLieEnveloping_injective R A (by simpa only [ofLieEnveloping_ι] using h)
end SmashTensor

/-! ### 5. Kozybaev–Umirbaev Basis Theorem -/

section TensorWordBasis
variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
/-- An `R`-basis `b : Module.Basis ι R M` induces `FreeAlgebra R ι ≃ₐ[R] TensorAlgebra R M`. -/
noncomputable def tensorAlgebraAlgEquivFreeAlgebra (b : Module.Basis ι R M) :
    FreeAlgebra R ι ≃ₐ[R] TensorAlgebra R M :=
  AlgEquiv.ofAlgHom (FreeAlgebra.lift R fun i ↦ TensorAlgebra.ι R (b i))
    (TensorAlgebra.lift R (b.constr R (FreeAlgebra.ι R)))
    (TensorAlgebra.hom_ext <| b.ext fun i ↦ by simp) (FreeAlgebra.hom_ext <| funext fun i ↦ by simp)

/-- Generator evaluation for `tensorAlgebraAlgEquivFreeAlgebra`. -/
theorem tensorAlgebraAlgEquivFreeAlgebra_def (b : Module.Basis ι R M) (i : ι) :
    tensorAlgebraAlgEquivFreeAlgebra b (FreeAlgebra.ι R i) = TensorAlgebra.ι R (b i) :=
  FreeAlgebra.lift_ι_apply _ i

@[simp, grind =] theorem tensorAlgebraAlgEquivFreeAlgebra_ι (b : Module.Basis ι R M) (i : ι) :
    tensorAlgebraAlgEquivFreeAlgebra b (FreeAlgebra.ι R i) = TensorAlgebra.ι R (b i) :=
  FreeAlgebra.lift_ι_apply _ i

/-- Word basis of `TensorAlgebra R M` indexed by `FreeMonoid ι` attached to `b`. -/
noncomputable def tensorAlgebraWordBasis (b : Module.Basis ι R M) :
    Module.Basis (FreeMonoid ι) R (TensorAlgebra R M) :=
  (FreeAlgebra.basisFreeMonoid R ι).map (tensorAlgebraAlgEquivFreeAlgebra b).toLinearEquiv

/-- Explicit word-product formula for `tensorAlgebraWordBasis`. -/
theorem tensorAlgebraWordBasis_def (b : Module.Basis ι R M) (w : FreeMonoid ι) :
    tensorAlgebraWordBasis b w = (w.toList.map fun i ↦ TensorAlgebra.ι R (b i)).prod := by
  change tensorAlgebraAlgEquivFreeAlgebra b (FreeAlgebra.basisFreeMonoid R ι w) = _
  rw [TauCeti.basisFreeMonoid_apply, map_list_prod, List.map_map]; simp [Function.comp_def]

@[simp, grind =] theorem tensorAlgebraWordBasis_apply (b : Module.Basis ι R M) (w : FreeMonoid ι) :
    tensorAlgebraWordBasis b w = (w.toList.map fun i ↦ TensorAlgebra.ι R (b i)).prod :=
  tensorAlgebraWordBasis_def b w
end TensorWordBasis

section RightFreeAlgebra
variable {R A ι : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]
/-- **Kozybaev–Umirbaev right-subalgebra freeness**: any `R`-basis `b : Module.Basis ι R A` induces
an `R`-algebra isomorphism `FreeAlgebra R ι ≃ₐ[R] rightSubalgebra R A`. -/
noncomputable def rightSubalgebraAlgEquivFreeAlgebra (b : Module.Basis ι R A) :
    FreeAlgebra R ι ≃ₐ[R] rightSubalgebra R A :=
  (tensorAlgebraAlgEquivFreeAlgebra b).trans (rightSubalgebraAlgEquivTensorAlgebra R A)

/-- Composition formula for `rightSubalgebraAlgEquivFreeAlgebra`. -/
theorem rightSubalgebraAlgEquivFreeAlgebra_def (b : Module.Basis ι R A) :
    rightSubalgebraAlgEquivFreeAlgebra b =
      (tensorAlgebraAlgEquivFreeAlgebra b).trans (rightSubalgebraAlgEquivTensorAlgebra R A) := (rfl)

@[simp, grind =] theorem coe_rightSubalgebraAlgEquivFreeAlgebra_ι (b : Module.Basis ι R A)
    (i : ι) :
    (rightSubalgebraAlgEquivFreeAlgebra b (FreeAlgebra.ι R i) : UniversalEnvelopingAlgebra R A) =
      inr R (b i) := by simp [rightSubalgebraAlgEquivFreeAlgebra_def]
end RightFreeAlgebra

section PBWWordBasis
variable {R A ι : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A] [LinearOrder ι]
/-- **Kozybaev–Umirbaev left-subalgebra PBW basis** indexed by `ι →₀ ℕ`. -/
noncomputable def leftSubalgebraBasis (b : Module.Basis ι R A) :
    Module.Basis (ι →₀ ℕ) R (leftSubalgebra R A) :=
  b.pbwBasis.map (leftSubalgebraAlgEquiv R A).toLinearEquiv

/-- Definition of `leftSubalgebraBasis` via `b.pbwBasis`. -/
theorem leftSubalgebraBasis_def (b : Module.Basis ι R A) :
    leftSubalgebraBasis b = b.pbwBasis.map (leftSubalgebraAlgEquiv R A).toLinearEquiv := (rfl)

@[simp, grind =] theorem coe_leftSubalgebraBasis_apply (b : Module.Basis ι R A) (m : ι →₀ ℕ) :
    (leftSubalgebraBasis b m : UniversalEnvelopingAlgebra R A) =
      ofLieEnveloping R A (b.pbwBasis m) := (rfl)

/-- **Kozybaev–Umirbaev basis theorem for left pre-Lie universal enveloping algebras**: over any
commutative ring `R`, a linearly ordered `R`-basis `b : Module.Basis ι R A` induces an `R`-basis of
`UniversalEnvelopingAlgebra R A` indexed by `(ι →₀ ℕ) × FreeMonoid ι`. -/
noncomputable def envelopingBasis (b : Module.Basis ι R A) :
    Module.Basis ((ι →₀ ℕ) × FreeMonoid ι) R (UniversalEnvelopingAlgebra R A) :=
  (b.pbwBasis.tensorProduct (tensorAlgebraWordBasis b)).map (tensorEquiv R A)

/-- Construction of `envelopingBasis` via `Module.Basis.tensorProduct` and `tensorEquiv`. -/
theorem envelopingBasis_def (b : Module.Basis ι R A) :
    envelopingBasis b =
      (b.pbwBasis.tensorProduct (tensorAlgebraWordBasis b)).map (tensorEquiv R A) := (rfl)

@[simp, grind =] theorem envelopingBasis_apply (b : Module.Basis ι R A) (m : ι →₀ ℕ)
    (w : FreeMonoid ι) : envelopingBasis b (m, w) =
      ofLieEnveloping R A (b.pbwBasis m) * (w.toList.map fun i ↦ inr R (b i)).prod := by
  change tensorEquiv R A ((b.pbwBasis.tensorProduct (tensorAlgebraWordBasis b)) (m, w)) = _
  rw [Module.Basis.tensorProduct_apply, tensorEquiv_tmul, tensorAlgebraWordBasis_apply,
    map_list_prod, List.map_map]; simp [Function.comp_def]
end PBWWordBasis

section ModuleFree
variable {R A : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]
/-- Whenever `A` is a free `R`-module, `UniversalEnvelopingAlgebra R A` is a free `R`-module. -/
instance instModuleFree [Module.Free R A] : Module.Free R (UniversalEnvelopingAlgebra R A) := by
  classical
  let b := Module.Free.chooseBasis R A
  let _ : LinearOrder (Module.Free.ChooseBasisIndex R A) := linearOrderOfSTO WellOrderingRel
  exact Module.Free.of_basis (envelopingBasis b)
end ModuleFree

/-! ### 6. Nontriviality and Noncommutativity Witnesses -/
section Witnesses
variable {R A ι : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]
variable (R A) in
/-- `algebraMap R (UniversalEnvelopingAlgebra R A)` is unconditionally injective. -/
theorem algebraMap_injective : Function.Injective (algebraMap R (UniversalEnvelopingAlgebra R A)) :=
  Function.LeftInverse.injective (g := lift R (0 : RepPair R A R))
    fun r ↦ (lift R (0 : RepPair R A R)).commutes r

/-- Over any nontrivial commutative ring `R`, `UniversalEnvelopingAlgebra R A` is `[Nontrivial]`. -/
instance instNontrivial [Nontrivial R] : Nontrivial (UniversalEnvelopingAlgebra R A) :=
  (algebraMap_injective R A).nontrivial

/-- Over a nontrivial commutative ring `R`, any basis element `b i` with `b i * b i = 0` satisfies
`inr R (b i) * inl R (b i) ≠ inl R (b i) * inr R (b i)`. -/
theorem inr_mul_inl_ne_inl_mul_inr_of_mul_self_eq_zero [Nontrivial R]
    (b : Module.Basis ι R A) (i : ι) (hi : b i * b i = 0) :
    inr R (b i) * inl R (b i) ≠ inl R (b i) * inr R (b i) := by
  intro hcomm
  have hsq : inr R (b i) * inr R (b i) = 0 := by
    have hrel := inr_mul_inl (R := R) (b i) (b i); rw [hi, map_zero, sub_zero, hcomm] at hrel
    simpa only [add_sub_cancel_left, sub_self] using
      congrArg (· - inl R (b i) * inr R (b i)) hrel.symm
  let w₂ : FreeMonoid ι := FreeMonoid.of i * FreeMonoid.of i
  have hw₂ : ofTensorAlgebra R A (tensorAlgebraWordBasis b w₂) = inr R (b i) * inr R (b i) := by
    rw [tensorAlgebraWordBasis_apply]; simp [w₂]
  exact (tensorAlgebraWordBasis b).ne_zero w₂
    ((ofTensorAlgebra_injective R A) (by rw [hw₂, hsq, map_zero]))
end Witnesses
end UniversalEnvelopingAlgebra

/-! ### 7. Zero-Multiplication Left Pre-Lie Witness -/

section ZeroWitness
/-- Type wrapper equipping an additive group / `R`-module `M` with identically zero multiplication,
forming an abelian left pre-Lie algebra. -/
@[ext] structure ZeroLeftPreLie (M : Type*) where
  /-- Underlying element of `M`. -/
  val : M

namespace ZeroLeftPreLie
variable {K R M : Type*}
instance instZero [Zero M] : Zero (ZeroLeftPreLie M) := ⟨⟨0⟩⟩

instance instInhabited [Zero M] : Inhabited (ZeroLeftPreLie M) := ⟨0⟩

instance instAdd [Add M] : Add (ZeroLeftPreLie M) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance instNeg [Neg M] : Neg (ZeroLeftPreLie M) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance instSub [Sub M] : Sub (ZeroLeftPreLie M) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance instSMul [SMul K M] : SMul K (ZeroLeftPreLie M) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

instance instMul [Zero M] : Mul (ZeroLeftPreLie M) := ⟨fun _ _ ↦ 0⟩

@[simp, grind =] theorem mul_eq_zero [Zero M] (x y : ZeroLeftPreLie M) : x * y = 0 := (rfl)

/-- Injectivity of `ZeroLeftPreLie.val`. -/
theorem val_inj : Function.Injective (val : ZeroLeftPreLie M → M) := fun _ _ ↦ ZeroLeftPreLie.ext

instance instAddCommGroup [AddCommGroup M] : AddCommGroup (ZeroLeftPreLie M) :=
  val_inj.addCommGroup val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instNontrivial [Nontrivial M] : Nontrivial (ZeroLeftPreLie M) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne M; ⟨⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg val h)⟩⟩

instance instLeftPreLieRing [AddCommGroup M] : LeftPreLieRing (ZeroLeftPreLie M) where
  left_distrib _ _ _ := by simp
  right_distrib _ _ _ := by simp
  zero_mul _ := rfl
  mul_zero _ := rfl
  assoc_symm' _ _ _ := by simp [associator_apply]

/-- Any `ZeroLeftPreLie M` is an abelian Lie ring because its commutator bracket vanishes. -/
instance instIsLieAbelian [AddCommGroup M] : IsLieAbelian (ZeroLeftPreLie M) where
  trivial x y := by change x * y - y * x = 0; simp
section Mod
variable [CommRing R] [AddCommGroup M] [Module R M]
instance instModule : Module R (ZeroLeftPreLie M) :=
  val_inj.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

instance instIsScalarTower : IsScalarTower R (ZeroLeftPreLie M) (ZeroLeftPreLie M) :=
  ⟨fun _ _ _ ↦ by simp only [smul_eq_mul, mul_eq_zero, smul_zero]⟩

instance instSMulCommClass : SMulCommClass R (ZeroLeftPreLie M) (ZeroLeftPreLie M) :=
  ⟨fun _ _ _ ↦ by simp only [smul_eq_mul, mul_eq_zero, smul_zero]⟩

instance instLeftPreLieAlgebra : LeftPreLieAlgebra R (ZeroLeftPreLie M) where
end Mod
private noncomputable def basisUnit (R : Type*) [CommRing R] :
    Module.Basis Unit R (ZeroLeftPreLie R) :=
  (Module.Basis.singleton Unit R).map
    ⟨⟨⟨fun x ↦ ⟨x⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, val, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem basisUnit_apply (R : Type*) [CommRing R] (u : Unit) : basisUnit R u = ⟨1⟩ := by
  simp [basisUnit]
end ZeroLeftPreLie

namespace UniversalEnvelopingAlgebra
variable {R : Type*} [CommRing R] [Nontrivial R]
/-- On `ZeroLeftPreLie R` over any nontrivial commutative ring `R`,
`inr R ⟨1⟩ * inl R ⟨1⟩ ≠ inl R ⟨1⟩ * inr R ⟨1⟩`. -/
theorem inr_mul_inl_ne_zeroLeftPreLie :
    inr R (⟨1⟩ : ZeroLeftPreLie R) * inl R (⟨1⟩ : ZeroLeftPreLie R) ≠
      inl R (⟨1⟩ : ZeroLeftPreLie R) * inr R (⟨1⟩ : ZeroLeftPreLie R) := by
  simpa [ZeroLeftPreLie.basisUnit_apply] using
    inr_mul_inl_ne_inl_mul_inr_of_mul_self_eq_zero (R := R)
      (ZeroLeftPreLie.basisUnit R) () (ZeroLeftPreLie.mul_eq_zero _ _)

/-- Even when a left pre-Lie algebra has identically zero multiplication, its universal
multiplicative enveloping algebra over any nontrivial commutative ring is noncommutative. -/
theorem exists_mul_ne_mul_zeroLeftPreLie :
    ∃ u v : UniversalEnvelopingAlgebra R (ZeroLeftPreLie R), u * v ≠ v * u :=
  ⟨inr R ⟨1⟩, inl R ⟨1⟩, inr_mul_inl_ne_zeroLeftPreLie⟩

/-- Negative witness for `RepPair`: swapping `inl R` and `inr R` on `ZeroLeftPreLie R` satisfies
the Lie commutator identity yet violates the mixed left-symmetric operator relation. -/
theorem swapped_inr_mul_inl_rel_ne_zero :
    let x : ZeroLeftPreLie R := ⟨1⟩
    inl R x * inr R x - inr R x * inl R x - inl R x * inl R x + inl R (x * x) ≠ 0 := by
  intro x h; let b := ZeroLeftPreLie.basisUnit R; let e : ZeroLeftPreLie R := b ()
  have hx : x = e := (ZeroLeftPreLie.basisUnit_apply R ()).symm
  rw [hx, ZeroLeftPreLie.mul_eq_zero, map_zero, add_zero, inr_mul_inl,
    ZeroLeftPreLie.mul_eq_zero, map_zero, sub_zero] at h
  have haug := congrArg (augmentation R (ZeroLeftPreLie R)) h
  simp only [map_sub, map_add, map_mul, map_zero, augmentation_inl, augmentation_inr, mul_zero,
    zero_add, sub_zero, zero_sub, neg_eq_zero] at haug
  rw [← sq] at haug
  exact b.pbwBasis.ne_zero (Finsupp.single () 2) ((b.pbwBasis_single () 2).trans haug)
end UniversalEnvelopingAlgebra
end ZeroWitness
end LeftPreLieAlgebra
end
