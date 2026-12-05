module

public import PaperLib.Algebra.Algebra.OuterAut
public import PaperLib.Algebra.BrauerGroup.Azumaya
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.PicardGroup

import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.RingTheory.Morita.ModuleEnd

/-!
# The Rosenberg–Zelinsky Exact Sequence and Projective Skolem–Noether Theory

For an `R`-algebra `A` over a commutative semiring `R`, each `σ : A ≃ₐ[R] A` determines its
intertwining `R`-submodule `PaperLib.AlgEquiv.intertwiningSubmodule σ =
{x : A | ∀ a : A, x * a = σ a * x}`. Over a commutative ring `R`, when `A` is Azumaya
(`IsAzumaya R A`), Morita evaluation on the `σ`-twisted `A ⊗[R] Aᵐᵒᵖ`-module structure on `A` gives
`A ⊗[R] PaperLib.AlgEquiv.intertwiningSubmodule σ ≃ₗ[R] A` (`a ⊗ₜ x ↦ a * x`), unconditional
centrality gives `R ≃ₗ[R] PaperLib.AlgEquiv.intertwiningSubmodule (1 : A ≃ₐ[R] A)`, and faithful
flatness of `A` makes multiplication an isomorphism
`PaperLib.AlgEquiv.intertwiningSubmodule σ ⊗[R] PaperLib.AlgEquiv.intertwiningSubmodule τ ≃ₗ[R]`
`PaperLib.AlgEquiv.intertwiningSubmodule (σ * τ)`, so each intertwining submodule is
`Module.Invertible`. Hence `σ ∈ TauCeti.innerAlgAut R A` iff
`PaperLib.AlgEquiv.intertwiningSubmodule σ ≃ₗ[R] R` (iff `Module.Free R _`), and
`σ ↦ CommRing.Pic.mk R (PaperLib.AlgEquiv.intertwiningSubmodule σ)` defines
`PaperLib.IsAzumaya.rosenbergZelinskyHom R A : (A ≃ₐ[R] A) →* CommRing.Pic R` with kernel
`TauCeti.innerAlgAut R A`, inducing an embedding
`PaperLib.IsAzumaya.outerRosenbergZelinskyHom R A : TauCeti.OuterAlgAut R A →* CommRing.Pic R`.
When `CommRing.Pic R` vanishes, every `R`-algebra automorphism of `A` is inner; for
`A = Module.End R P` (`P` finitely generated, projective, faithful), the image consists of `[L]`
with `L ⊗[R] P ≃ₗ[R] P`; and over `ℤ[√-5]` with `I = Ideal.span {2, 1 + √-5}`,
`Module.End (ℤ[√-5]) (ℤ[√-5] × I)` admits an outer automorphism of Rosenberg–Zelinsky class
`[I] ≠ 1`.

## Main definitions

* `PaperLib.AlgEquiv.intertwiningSubmodule`, `PaperLib.AlgEquiv.intertwiningMulLinearMap`
* `PaperLib.IsAzumaya.tensorIntertwiningEquiv`,
  `PaperLib.IsAzumaya.baseLinearEquivIntertwiningOne`, `PaperLib.IsAzumaya.intertwiningMulEquiv`,
  `PaperLib.IsAzumaya.rosenbergZelinskyHom`, `PaperLib.IsAzumaya.outerRosenbergZelinskyHom`
* `PaperLib.Zsqrtd.nonPrincipalIdealNegFive`

## Main results

* `PaperLib.IsAzumaya.invertible_intertwiningSubmodule`,
  `PaperLib.IsAzumaya.mem_innerAlgAut_iff_nonempty_linearEquiv`,
  `PaperLib.IsAzumaya.mem_innerAlgAut_iff_free`, `PaperLib.IsAzumaya.ker_rosenbergZelinskyHom`,
  `PaperLib.IsAzumaya.mulExact_subtype_rosenbergZelinskyHom`,
  `PaperLib.IsAzumaya.outerRosenbergZelinskyHom_injective`
* `PaperLib.IsAzumaya.innerAlgAut_eq_top_of_subsingleton_pic`,
  `PaperLib.IsAzumaya.exists_unit_conj_of_subsingleton_pic`,
  `PaperLib.IsAzumaya.subsingleton_outerAlgAut_of_subsingleton_pic`,
  `PaperLib.IsAzumaya.innerAlgAut_eq_top_of_isLocalRing`,
  `PaperLib.IsAzumaya.exists_unit_conj_of_isLocalRing`,
  `PaperLib.IsAzumaya.innerAlgAut_eq_top_of_isGCDMonoid`,
  `PaperLib.IsAzumaya.exists_unit_conj_of_isGCDMonoid`
* `PaperLib.IsAzumaya.mem_range_rosenbergZelinskyHom_moduleEnd_iff_of_invertible`,
  `PaperLib.IsAzumaya.mem_range_rosenbergZelinskyHom_moduleEnd_iff`
* `PaperLib.Zsqrtd.pic_mk_nonPrincipalIdealNegFive_ne_one`,
  `PaperLib.Zsqrtd.not_free_nonPrincipalIdealNegFive`,
  `PaperLib.Zsqrtd.nonempty_tensor_self_nonPrincipalIdealNegFive`,
  `PaperLib.Zsqrtd.pic_mk_nonPrincipalIdealNegFive_sq`,
  `PaperLib.Zsqrtd.nonempty_tensor_prod_nonPrincipalIdealNegFive`,
  `PaperLib.Zsqrtd.isAzumaya_end_prod_nonPrincipalIdealNegFive`,
  `PaperLib.Zsqrtd.exists_outer_algAut_end_prod_nonPrincipalIdealNegFive`,
  `PaperLib.Zsqrtd.nontrivial_outerAlgAut_end_prod_nonPrincipalIdealNegFive`

## References

* A. Rosenberg and D. Zelinsky, *Automorphisms of separable algebras*, Pacific J. Math. **11**
  (1961), 1109–1117, DOI:10.2140/pjm.1961.11.1109.
* M. Auslander and O. Goldman, *The Brauer group of a commutative ring*, Trans. Amer. Math. Soc.
  **97** (1960), 367–409, DOI:10.1090/s0002-9947-1960-0121392-6.
* F. DeMeyer and E. Ingraham, *Separable Algebras Over Commutative Rings*, Lecture Notes in
  Mathematics 181, Springer-Verlag, Berlin (1971), DOI:10.1007/bfb0061226.
* M.-A. Knus and M. Ojanguren, *Théorie de la Descente et Algèbres d'Azumaya*, Lecture Notes in
  Mathematics 389, Springer-Verlag, Berlin (1974), DOI:10.1007/bfb0057799.
* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge University
  Press (2006), DOI:10.1017/cbo9780511607219.
* T. Ford, *Separable Algebras*, Graduate Studies in Mathematics 183, AMS, Providence, RI (2017),
  DOI:10.1090/gsm/183.

## Tags

Azumaya algebra, Rosenberg–Zelinsky exact sequence, Skolem–Noether theorem, Picard group, outer
automorphism
-/

public section

open scoped TensorProduct
open MulOpposite

namespace PaperLib

universe u v

/-! ### Intertwining submodule of an algebra automorphism -/

namespace AlgEquiv

section IntertwiningSubmodule

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- The intertwining `R`-submodule `{x : A | ∀ a : A, x * a = σ a * x}` of an `R`-algebra
automorphism `σ : A ≃ₐ[R] A`. -/
def intertwiningSubmodule (σ : A ≃ₐ[R] A) : Submodule R A where
  carrier := {x : A | ∀ a : A, x * a = σ a * x}
  add_mem' {x y} hx hy a := by rw [add_mul, mul_add, hx a, hy a]
  zero_mem' a := by rw [zero_mul, mul_zero]
  smul_mem' r {x} hx a := by rw [Algebra.smul_mul_assoc, hx a, Algebra.mul_smul_comm]

/-- Carrier set characterization of `PaperLib.AlgEquiv.intertwiningSubmodule`. -/
theorem intertwiningSubmodule_def (σ : A ≃ₐ[R] A) :
    (intertwiningSubmodule σ : Set A) = {x : A | ∀ a : A, x * a = σ a * x} := by rfl

/-- Membership criterion for `PaperLib.AlgEquiv.intertwiningSubmodule`:
`x ∈ intertwiningSubmodule σ` if and only if `x * a = σ a * x` for all `a : A`. -/
@[grind =]
theorem mem_intertwiningSubmodule_iff {σ : A ≃ₐ[R] A} {x : A} :
    x ∈ intertwiningSubmodule σ ↔ ∀ a : A, x * a = σ a * x := Iff.rfl

/-- For `1 : A ≃ₐ[R] A`, `intertwiningSubmodule` is `(Subalgebra.center R A).toSubmodule`. -/
@[simp, grind =]
theorem intertwiningSubmodule_one :
    intertwiningSubmodule (1 : A ≃ₐ[R] A) = (Subalgebra.center R A).toSubmodule := by
  ext x; simp [mem_intertwiningSubmodule_iff, Subalgebra.mem_center_iff, eq_comm]

/-- Every scalar `algebraMap R A r` lies in the intertwining submodule of `1 : A ≃ₐ[R] A`. -/
theorem algebraMap_mem_intertwiningSubmodule_one (r : R) :
    algebraMap R A r ∈ intertwiningSubmodule (1 : A ≃ₐ[R] A) :=
  fun a ↦ by rw [_root_.AlgEquiv.one_apply, Algebra.commutes]

/-- Multiplicative pairing of intertwiners: if `x ∈ intertwiningSubmodule σ` and
`y ∈ intertwiningSubmodule τ`, then `x * y ∈ intertwiningSubmodule (σ * τ)`. -/
theorem mul_mem_intertwiningSubmodule {σ τ : A ≃ₐ[R] A} {x y : A}
    (hx : x ∈ intertwiningSubmodule σ) (hy : y ∈ intertwiningSubmodule τ) :
    x * y ∈ intertwiningSubmodule (σ * τ) :=
  fun a ↦ by rw [mul_assoc, hy a, ← mul_assoc, hx (τ a), mul_assoc, _root_.AlgEquiv.mul_apply]

/-- For every unit `u : Aˣ`, `(u : A)` belongs to the intertwining submodule of the inner
conjugation automorphism `Algebra.conjAlgAut R A u`. -/
theorem coe_mem_intertwiningSubmodule_conjAlgAut (u : Aˣ) :
    (u : A) ∈ intertwiningSubmodule (Algebra.conjAlgAut R A u) :=
  fun a ↦ by rw [Algebra.conjAlgAut_apply, mul_assoc ((u : A) * a), Units.inv_mul, mul_one]

/-- The `R`-linear multiplication map
`intertwiningSubmodule σ ⊗[R] intertwiningSubmodule τ →ₗ[R] intertwiningSubmodule (σ * τ)`
sending `x ⊗ₜ y` to `x * y`. -/
noncomputable def intertwiningMulLinearMap (σ τ : A ≃ₐ[R] A) :
    intertwiningSubmodule σ ⊗[R] intertwiningSubmodule τ →ₗ[R]
      intertwiningSubmodule (σ * τ) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun (x : intertwiningSubmodule σ) (y : intertwiningSubmodule τ) ↦
      ⟨(x : A) * (y : A), mul_mem_intertwiningSubmodule x.2 y.2⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _))
    (fun r x y ↦ Subtype.ext (Algebra.smul_mul_assoc r (x : A) (y : A)))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _))
    (fun r x y ↦ Subtype.ext (Algebra.mul_smul_comm r (x : A) (y : A)))

/-- Characterization of `PaperLib.AlgEquiv.intertwiningMulLinearMap` after postcomposition with
subtype inclusion into `A`. -/
theorem intertwiningMulLinearMap_def (σ τ : A ≃ₐ[R] A) :
    (intertwiningSubmodule (σ * τ)).subtype.comp (intertwiningMulLinearMap σ τ) =
      (LinearMap.mul' R A).comp
        (TensorProduct.map (intertwiningSubmodule σ).subtype (intertwiningSubmodule τ).subtype) :=
  TensorProduct.ext' fun _ _ ↦ rfl

/-- Evaluation of `PaperLib.AlgEquiv.intertwiningMulLinearMap` on pure tensors `x ⊗ₜ y`. -/
@[simp, grind =]
theorem coe_intertwiningMulLinearMap_tmul (σ τ : A ≃ₐ[R] A)
    (x : intertwiningSubmodule σ) (y : intertwiningSubmodule τ) :
    (intertwiningMulLinearMap σ τ (x ⊗ₜ[R] y) : A) = (x : A) * (y : A) := by rfl

end IntertwiningSubmodule

end AlgEquiv

/-! ### Morita evaluation, invertibility, and the Rosenberg–Zelinsky exact sequence -/

namespace IsAzumaya

section MoritaSemiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

private def TwistedMod (_ : A ≃ₐ[R] A) : Type _ := A

private instance instAddCommMonoidTwistedMod (σ : A ≃ₐ[R] A) : AddCommMonoid (TwistedMod σ) :=
  inferInstanceAs (AddCommMonoid A)

private instance instModuleBaseTwistedMod (σ : A ≃ₐ[R] A) : Module R (TwistedMod σ) :=
  inferInstanceAs (Module R A)

private def toTwistedMod (σ : A ≃ₐ[R] A) : A ≃ₗ[R] TwistedMod σ := LinearEquiv.refl R A

section AzumayaMorita

variable [_root_.IsAzumaya R A]

private noncomputable def twistedEndAction (σ : A ≃ₐ[R] A) :
    Module.End R A →ₐ[R] Module.End R (TwistedMod σ) :=
  ((toTwistedMod σ).conjAlgEquiv R).toAlgHom.comp <| (AlgHom.mulLeftRight R A).comp <|
    (Algebra.TensorProduct.congr _root_.AlgEquiv.refl σ.symm.op).toAlgHom.comp
      (_root_.AlgEquiv.ofBijective (AlgHom.mulLeftRight R A) _root_.IsAzumaya.bij).symm.toAlgHom

private noncomputable instance instModuleEndTwistedMod (σ : A ≃ₐ[R] A) :
    Module (Module.End R A) (TwistedMod σ) :=
  Module.compHom (TwistedMod σ) (twistedEndAction σ).toRingHom

private instance instIsScalarTowerTwistedMod (σ : A ≃ₐ[R] A) :
    IsScalarTower R (Module.End R A) (TwistedMod σ) :=
  IsScalarTower.of_algebraMap_smul fun r y ↦ by
    change (twistedEndAction σ (algebraMap R (Module.End R A) r)) y = r • y
    rw [AlgHom.commutes]; rfl

private lemma twistedMod_smul_mulLeftRight (σ : A ≃ₐ[R] A) (a b : A) (y : TwistedMod σ) :
    AlgHom.mulLeftRight R A (a ⊗ₜ[R] op b) • y =
      toTwistedMod σ (a * (toTwistedMod σ).symm y * σ.symm b) := by
  let e := _root_.AlgEquiv.ofBijective (AlgHom.mulLeftRight R A) _root_.IsAzumaya.bij
  have he : e.symm (AlgHom.mulLeftRight R A (a ⊗ₜ[R] op b)) = a ⊗ₜ[R] op b :=
    e.symm_apply_apply (a ⊗ₜ[R] op b)
  change (twistedEndAction σ (AlgHom.mulLeftRight R A (a ⊗ₜ[R] op b))) y = _
  simp only [twistedEndAction, AlgHom.comp_apply, _root_.AlgEquiv.coe_toAlgHom]
  change ((toTwistedMod σ).conjAlgEquiv R (AlgHom.mulLeftRight R A
    ((Algebra.TensorProduct.congr _root_.AlgEquiv.refl σ.symm.op)
      (e.symm (AlgHom.mulLeftRight R A (a ⊗ₜ[R] op b)))))) y = _
  rw [he]; simp [LinearEquiv.conjAlgEquiv_apply]

private noncomputable def homTwistedModEquivIntertwining (σ : A ≃ₐ[R] A) :
    (A →ₗ[Module.End R A] TwistedMod σ) ≃ₗ[R] AlgEquiv.intertwiningSubmodule σ where
  toFun Λ := ⟨(toTwistedMod σ).symm (Λ 1), fun c ↦ by
    have h1 := map_smul Λ (AlgHom.mulLeftRight R A (σ c ⊗ₜ[R] op (1 : A))) 1
    have h2 := map_smul Λ (AlgHom.mulLeftRight R A ((1 : A) ⊗ₜ[R] op (σ c))) 1
    rw [show AlgHom.mulLeftRight R A (σ c ⊗ₜ[R] op (1 : A)) • (1 : A) = σ c by
      simp [Module.End.smul_def], twistedMod_smul_mulLeftRight] at h1
    rw [show AlgHom.mulLeftRight R A ((1 : A) ⊗ₜ[R] op (σ c)) • (1 : A) = σ c by
      simp [Module.End.smul_def], twistedMod_smul_mulLeftRight] at h2
    simpa using (congrArg (toTwistedMod σ).symm (h1.symm.trans h2)).symm⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  invFun x :=
    { toFun := fun a ↦ toTwistedMod σ (a * (x : A))
      map_add' := fun _ _ ↦ by rw [add_mul, map_add]
      map_smul' := fun f a ↦ by
        rw [RingHom.id_apply]
        obtain ⟨w, rfl⟩ := (_root_.IsAzumaya.bij (R := R) (A := A)).2 f
        induction w using TensorProduct.inductionOn with
        | tmul u v =>
          obtain ⟨v, rfl⟩ := op_surjective v
          rw [twistedMod_smul_mulLeftRight, Module.End.smul_def, AlgHom.mulLeftRight_apply,
            unop_op, LinearEquiv.symm_apply_apply]
          have hx := x.2 (σ.symm v); rw [_root_.AlgEquiv.apply_symm_apply] at hx
          exact congrArg (toTwistedMod σ)
            (by rw [mul_assoc (u * a) v (x : A), ← hx, ← mul_assoc u a, ← mul_assoc])
        | add _ _ hw₁ hw₂ => rw [map_add, add_smul, add_smul, add_mul, map_add, hw₁, hw₂] }
  left_inv Λ := LinearMap.ext fun a ↦ by
    have h1 := map_smul Λ (AlgHom.mulLeftRight R A (a ⊗ₜ[R] op (1 : A))) 1
    rw [show AlgHom.mulLeftRight R A (a ⊗ₜ[R] op (1 : A)) • (1 : A) = a by
      simp [Module.End.smul_def], twistedMod_smul_mulLeftRight] at h1
    simpa using h1.symm
  right_inv x := Subtype.ext (one_mul (x : A))

/-- Morita evaluation isomorphism `A ⊗[R] PaperLib.AlgEquiv.intertwiningSubmodule σ ≃ₗ[R] A`
sending `a ⊗ₜ x` to `a * (x : A)` for any automorphism `σ` of an Azumaya `R`-algebra `A`. -/
noncomputable def tensorIntertwiningEquiv (σ : A ≃ₐ[R] A) :
    A ⊗[R] AlgEquiv.intertwiningSubmodule σ ≃ₗ[R] A :=
  have hbij : Function.Bijective (Algebra.lsmul R R A : Module.End R A →ₐ[R] Module.End R A) := by
    convert Function.bijective_id; ext; rfl
  (TensorProduct.congr (LinearEquiv.refl R A) (homTwistedModEquivIntertwining σ).symm).trans <|
    ((TauCeti.isotypicTensorEquivOfBijective hbij (M := TwistedMod σ)).restrictScalars R).trans
      (toTwistedMod σ).symm

/-- Linear-map characterization of `PaperLib.IsAzumaya.tensorIntertwiningEquiv` via right
multiplication and `TensorProduct.lift`. -/
theorem tensorIntertwiningEquiv_def (σ : A ≃ₐ[R] A) :
    (tensorIntertwiningEquiv σ).toLinearMap =
      TensorProduct.lift
        ((LinearMap.mul R A).compl₂ (AlgEquiv.intertwiningSubmodule σ).subtype) :=
  TensorProduct.ext' fun _ _ ↦ by simp [tensorIntertwiningEquiv, homTwistedModEquivIntertwining]

/-- Evaluation of `PaperLib.IsAzumaya.tensorIntertwiningEquiv` on pure tensors `a ⊗ₜ x`. -/
@[simp, grind =]
theorem tensorIntertwiningEquiv_tmul (σ : A ≃ₐ[R] A) (a : A)
    (x : AlgEquiv.intertwiningSubmodule σ) :
    tensorIntertwiningEquiv σ (a ⊗ₜ[R] x) = a * (x : A) := by
  simp [tensorIntertwiningEquiv, homTwistedModEquivIntertwining]

end AzumayaMorita

end MoritaSemiring

section RosenbergZelinsky

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A] [_root_.IsAzumaya R A]

private lemma faithfullyFlat_of_projective_faithful (P : Type*) [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] [FaithfulSMul R P] :
    Module.FaithfullyFlat R P where
  toFlat := Module.Flat.of_projective
  submodule_ne_top {𝔪} h𝔪 htop := by
    obtain ⟨r, hr𝔪, hr0⟩ :=
      Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔪 ⊤ Module.Finite.fg_top
        htop.symm.le
    have hr : r = 0 :=
      eq_of_smul_eq_smul (α := P) fun p ↦ by rw [hr0 p Submodule.mem_top, zero_smul]
    exact h𝔪.ne_top (𝔪.eq_top_of_isUnit_mem (by simpa [hr] using 𝔪.neg_mem hr𝔪) isUnit_one)

variable (R A) in
/-- For an Azumaya `R`-algebra `A`, the structure map `r ↦ algebraMap R A r` is an `R`-linear
isomorphism `R ≃ₗ[R] PaperLib.AlgEquiv.intertwiningSubmodule (1 : A ≃ₐ[R] A)`. -/
noncomputable def baseLinearEquivIntertwiningOne :
    R ≃ₗ[R] AlgEquiv.intertwiningSubmodule (1 : A ≃ₐ[R] A) :=
  LinearEquiv.ofBijective
    ((Algebra.linearMap R A).codRestrict (AlgEquiv.intertwiningSubmodule (1 : A ≃ₐ[R] A))
      AlgEquiv.algebraMap_mem_intertwiningSubmodule_one)
    ⟨fun _ _ h ↦ _root_.IsAzumaya.algebraMap_injective R A (congrArg Subtype.val h), fun x ↦ by
      have hx : (x : A) ∈ Subalgebra.center R A :=
        Subalgebra.mem_center_iff.mpr fun a ↦ by simpa [eq_comm] using x.2 a
      obtain ⟨r, hr⟩ := (_root_.IsAzumaya.isCentral R A).out hx
      exact ⟨r, Subtype.ext hr⟩⟩

/-- Underlying linear map characterization of
`PaperLib.IsAzumaya.baseLinearEquivIntertwiningOne`. -/
theorem baseLinearEquivIntertwiningOne_def :
    (baseLinearEquivIntertwiningOne R A).toLinearMap =
      (Algebra.linearMap R A).codRestrict (AlgEquiv.intertwiningSubmodule (1 : A ≃ₐ[R] A))
        AlgEquiv.algebraMap_mem_intertwiningSubmodule_one := by rfl

/-- Evaluation of `PaperLib.IsAzumaya.baseLinearEquivIntertwiningOne` coerced into `A`. -/
@[simp, grind =]
theorem coe_baseLinearEquivIntertwiningOne_apply (r : R) :
    (baseLinearEquivIntertwiningOne R A r : A) = algebraMap R A r := by rfl

private lemma intertwiningMulLinearMap_bijective (σ τ : A ≃ₐ[R] A) :
    Function.Bijective (AlgEquiv.intertwiningMulLinearMap σ τ) := by
  let _ : Module.FaithfullyFlat R A := faithfullyFlat_of_projective_faithful (R := R) A
  let eLeft :
      (A ⊗[R] AlgEquiv.intertwiningSubmodule σ) ⊗[R] AlgEquiv.intertwiningSubmodule τ ≃ₗ[R]
        A :=
    (TensorProduct.congr (tensorIntertwiningEquiv σ)
      (LinearEquiv.refl R (AlgEquiv.intertwiningSubmodule τ))).trans (tensorIntertwiningEquiv τ)
  let lhs := (tensorIntertwiningEquiv (σ * τ)).toLinearMap.comp
    ((AlgEquiv.intertwiningMulLinearMap σ τ).lTensor A)
  have hcomp : lhs = eLeft.toLinearMap.comp
      (TensorProduct.assoc R A (AlgEquiv.intertwiningSubmodule σ)
        (AlgEquiv.intertwiningSubmodule τ)).symm.toLinearMap := by
    refine TensorProduct.ext (LinearMap.ext fun a ↦ TensorProduct.ext' fun x y ↦ ?_)
    simp [lhs, eLeft, mul_assoc]
  have hbij : Function.Bijective lhs :=
    hcomp ▸ eLeft.bijective.comp (TensorProduct.assoc R A _ _).symm.bijective
  have hlBij : Function.Bijective ((AlgEquiv.intertwiningMulLinearMap σ τ).lTensor A) :=
    (Function.Bijective.of_comp_iff' (tensorIntertwiningEquiv (σ * τ)).bijective _).mp hbij
  have hiff := @Module.FaithfullyFlat.lTensor_bijective_iff_bijective R A _ _ _
    (AlgEquiv.intertwiningSubmodule σ ⊗[R] AlgEquiv.intertwiningSubmodule τ)
    (AlgEquiv.intertwiningSubmodule (σ * τ)) _ _ _ _
    (AlgEquiv.intertwiningMulLinearMap σ τ) _
  exact hiff.mp hlBij

/-- For `σ, τ : A ≃ₐ[R] A` on an Azumaya `R`-algebra `A`, multiplication induces an `R`-linear
isomorphism
`AlgEquiv.intertwiningSubmodule σ ⊗[R] AlgEquiv.intertwiningSubmodule τ ≃ₗ[R]`
`AlgEquiv.intertwiningSubmodule (σ * τ)`. -/
noncomputable def intertwiningMulEquiv (σ τ : A ≃ₐ[R] A) :
    AlgEquiv.intertwiningSubmodule σ ⊗[R] AlgEquiv.intertwiningSubmodule τ ≃ₗ[R]
      AlgEquiv.intertwiningSubmodule (σ * τ) :=
  LinearEquiv.ofBijective (AlgEquiv.intertwiningMulLinearMap σ τ)
    (intertwiningMulLinearMap_bijective σ τ)

/-- Underlying linear map characterization of `PaperLib.IsAzumaya.intertwiningMulEquiv`. -/
theorem intertwiningMulEquiv_def (σ τ : A ≃ₐ[R] A) :
    (intertwiningMulEquiv σ τ).toLinearMap = AlgEquiv.intertwiningMulLinearMap σ τ := by rfl

/-- Evaluation of `PaperLib.IsAzumaya.intertwiningMulEquiv` on pure tensors `x ⊗ₜ y`, coerced
into `A`. -/
@[simp, grind =]
theorem coe_intertwiningMulEquiv_tmul (σ τ : A ≃ₐ[R] A)
    (x : AlgEquiv.intertwiningSubmodule σ) (y : AlgEquiv.intertwiningSubmodule τ) :
    (intertwiningMulEquiv σ τ (x ⊗ₜ[R] y) : A) = (x : A) * (y : A) := by rfl

/-- Every intertwining submodule `PaperLib.AlgEquiv.intertwiningSubmodule σ` of an Azumaya
`R`-algebra `A` is an invertible `R`-module. -/
instance invertible_intertwiningSubmodule (σ : A ≃ₐ[R] A) :
    Module.Invertible R (AlgEquiv.intertwiningSubmodule σ) :=
  Module.Invertible.left <| (intertwiningMulEquiv σ σ⁻¹).trans <|
    (LinearEquiv.ofEq _ _ (congrArg AlgEquiv.intertwiningSubmodule (mul_inv_cancel σ))).trans
      (baseLinearEquivIntertwiningOne R A).symm

/-- An `R`-algebra automorphism `σ` of an Azumaya `R`-algebra `A` is inner if and only if its
intertwining submodule `PaperLib.AlgEquiv.intertwiningSubmodule σ` is `R`-linearly isomorphic
to `R`. -/
theorem mem_innerAlgAut_iff_nonempty_linearEquiv (σ : A ≃ₐ[R] A) :
    σ ∈ TauCeti.innerAlgAut R A ↔
      Nonempty (AlgEquiv.intertwiningSubmodule σ ≃ₗ[R] R) := by
  refine ⟨fun hσ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · rw [TauCeti.mem_innerAlgAut_iff] at hσ
    obtain ⟨u, hu⟩ := hσ
    have hσeq : σ = Algebra.conjAlgAut R A u :=
      _root_.AlgEquiv.ext fun x ↦ (hu x).trans (Algebra.conjAlgAut_apply u x).symm
    let φ : R →ₗ[R] AlgEquiv.intertwiningSubmodule σ :=
      LinearMap.toSpanSingleton R (AlgEquiv.intertwiningSubmodule σ)
        ⟨(u : A), hσeq ▸ AlgEquiv.coe_mem_intertwiningSubmodule_conjAlgAut u⟩
    have hφ_surj : Function.Surjective φ := fun x ↦ by
      have hux : (↑u⁻¹ : A) * (x : A) ∈
          AlgEquiv.intertwiningSubmodule (1 : A ≃ₐ[R] A) := fun a ↦ by
        calc (↑u⁻¹ : A) * (x : A) * a = (↑u⁻¹ : A) * (σ a * (x : A)) := by rw [mul_assoc, x.2 a]
          _ = (((↑u⁻¹ : A) * (u : A)) * a) * ((↑u⁻¹ : A) * (x : A)) := by
            rw [hu a]; simp only [mul_assoc]
          _ = (1 : A ≃ₐ[R] A) a * ((↑u⁻¹ : A) * (x : A)) := by
            rw [Units.inv_mul, one_mul, _root_.AlgEquiv.one_apply]
      obtain ⟨r, hr⟩ := (baseLinearEquivIntertwiningOne R A).surjective ⟨_, hux⟩
      refine ⟨r, Subtype.ext ?_⟩
      have hrval : algebraMap R A r = (↑u⁻¹ : A) * (x : A) := congrArg Subtype.val hr
      change r • (u : A) = (x : A)
      rw [Algebra.smul_def, Algebra.commutes, hrval, ← mul_assoc, Units.mul_inv, one_mul]
    exact ⟨(LinearEquiv.ofBijective φ (Module.Invertible.bijective_of_surjective hφ_surj)).symm⟩
  · let u0 : AlgEquiv.intertwiningSubmodule σ := e.symm 1
    have h1mem : (1 : A) ∈ AlgEquiv.intertwiningSubmodule (σ * σ⁻¹) := by
      rw [mul_inv_cancel]
      have h1 := AlgEquiv.algebraMap_mem_intertwiningSubmodule_one (R := R) (A := A) 1
      rwa [map_one] at h1
    let eInv :
        AlgEquiv.intertwiningSubmodule σ⁻¹ ≃ₗ[R] AlgEquiv.intertwiningSubmodule (σ * σ⁻¹) :=
      (TensorProduct.lid R (AlgEquiv.intertwiningSubmodule σ⁻¹)).symm.trans
        ((e.symm.rTensor (AlgEquiv.intertwiningSubmodule σ⁻¹)).trans
          (intertwiningMulEquiv σ σ⁻¹))
    let v0 : AlgEquiv.intertwiningSubmodule σ⁻¹ := eInv.symm ⟨1, h1mem⟩
    have huv : (u0 : A) * (v0 : A) = 1 := by
      have happ : (eInv v0 : A) = 1 := congrArg Subtype.val (eInv.apply_symm_apply ⟨1, h1mem⟩)
      simpa [eInv, u0] using happ
    have hvu_mem :
        (v0 : A) * (u0 : A) ∈ AlgEquiv.intertwiningSubmodule (1 : A ≃ₐ[R] A) := by
      simpa [inv_mul_cancel] using AlgEquiv.mul_mem_intertwiningSubmodule v0.2 u0.2
    obtain ⟨c, hc⟩ := (baseLinearEquivIntertwiningOne R A).surjective ⟨_, hvu_mem⟩
    have hcval : algebraMap R A c = (v0 : A) * (u0 : A) := congrArg Subtype.val hc
    have hcu : c • u0 = u0 := Subtype.ext <| by
      change c • (u0 : A) = (u0 : A)
      rw [Algebra.smul_def, Algebra.commutes c (u0 : A), hcval, ← mul_assoc, huv, one_mul]
    have hc1 : c = 1 := by simpa [u0] using congrArg e hcu
    have hvu : (v0 : A) * (u0 : A) = 1 := by rw [← hcval, hc1, map_one]
    refine (TauCeti.mem_innerAlgAut_iff R A σ).mpr ⟨⟨(u0 : A), (v0 : A), huv, hvu⟩, fun a ↦ ?_⟩
    have hmul := congrArg (· * (v0 : A)) (u0.2 a)
    dsimp only at hmul ⊢
    rwa [mul_assoc (σ a), huv, mul_one, eq_comm] at hmul

/-- An `R`-algebra automorphism `σ` of an Azumaya `R`-algebra `A` is inner if and only if its
intertwining submodule `PaperLib.AlgEquiv.intertwiningSubmodule σ` is free over `R`. -/
theorem mem_innerAlgAut_iff_free (σ : A ≃ₐ[R] A) :
    σ ∈ TauCeti.innerAlgAut R A ↔ Module.Free R (AlgEquiv.intertwiningSubmodule σ) :=
  (mem_innerAlgAut_iff_nonempty_linearEquiv σ).trans Module.Invertible.free_iff_linearEquiv.symm

variable (R A) in
/-- The **Rosenberg–Zelinsky group homomorphism** `(A ≃ₐ[R] A) →* CommRing.Pic R` sending an
`R`-algebra automorphism `σ` of an Azumaya `R`-algebra `A` to the Picard class of its invertible
intertwining submodule `PaperLib.AlgEquiv.intertwiningSubmodule σ`. -/
noncomputable def rosenbergZelinskyHom : (A ≃ₐ[R] A) →* CommRing.Pic R where
  toFun σ := CommRing.Pic.mk R (AlgEquiv.intertwiningSubmodule σ)
  map_one' := CommRing.Pic.mk_eq_one_iff.mpr ⟨(baseLinearEquivIntertwiningOne R A).symm⟩
  map_mul' σ τ := by
    rw [← CommRing.Pic.mk_tensor, CommRing.Pic.mk_eq_mk_iff]
    exact ⟨(intertwiningMulEquiv σ τ).symm⟩

/-- Underlying function characterization of `PaperLib.IsAzumaya.rosenbergZelinskyHom`. -/
theorem rosenbergZelinskyHom_def :
    ⇑(rosenbergZelinskyHom R A) =
      fun σ ↦ CommRing.Pic.mk R (AlgEquiv.intertwiningSubmodule σ) := by rfl

/-- Evaluation of `PaperLib.IsAzumaya.rosenbergZelinskyHom` on an automorphism `σ`. -/
@[simp, grind =]
theorem rosenbergZelinskyHom_apply (σ : A ≃ₐ[R] A) :
    rosenbergZelinskyHom R A σ = CommRing.Pic.mk R (AlgEquiv.intertwiningSubmodule σ) := by rfl

variable (R A) in
/-- The kernel of `PaperLib.IsAzumaya.rosenbergZelinskyHom R A` is `TauCeti.innerAlgAut R A`. -/
@[simp, grind =]
theorem ker_rosenbergZelinskyHom : (rosenbergZelinskyHom R A).ker = TauCeti.innerAlgAut R A := by
  ext σ
  rw [MonoidHom.mem_ker, rosenbergZelinskyHom_apply, CommRing.Pic.mk_eq_one_iff,
    mem_innerAlgAut_iff_nonempty_linearEquiv]

variable (R A) in
/-- Exactness of `1 → Inn_R(A) → Aut_{R-alg}(A) → Pic(R)` at `Aut_{R-alg}(A)`. -/
theorem mulExact_subtype_rosenbergZelinskyHom :
    Function.MulExact (TauCeti.innerAlgAut R A).subtype (rosenbergZelinskyHom R A) :=
  MonoidHom.mulExact_iff.mpr ((ker_rosenbergZelinskyHom R A).trans (Subgroup.range_subtype _).symm)

variable (R A) in
/-- The descended Rosenberg–Zelinsky group homomorphism
`TauCeti.OuterAlgAut R A →* CommRing.Pic R` on outer `R`-algebra automorphisms. -/
noncomputable def outerRosenbergZelinskyHom : TauCeti.OuterAlgAut R A →* CommRing.Pic R :=
  QuotientGroup.lift (TauCeti.innerAlgAut R A) (rosenbergZelinskyHom R A)
    (ker_rosenbergZelinskyHom R A).ge

/-- Quotient-lift formula for `PaperLib.IsAzumaya.outerRosenbergZelinskyHom`. -/
theorem outerRosenbergZelinskyHom_def :
    outerRosenbergZelinskyHom R A =
      QuotientGroup.lift (TauCeti.innerAlgAut R A) (rosenbergZelinskyHom R A)
        (ker_rosenbergZelinskyHom R A).ge := by rfl

/-- Evaluation of `PaperLib.IsAzumaya.outerRosenbergZelinskyHom` on a quotient coset
`QuotientGroup.mk σ`. -/
@[simp, grind =]
theorem outerRosenbergZelinskyHom_mk (σ : A ≃ₐ[R] A) :
    outerRosenbergZelinskyHom R A (QuotientGroup.mk σ) =
      CommRing.Pic.mk R (AlgEquiv.intertwiningSubmodule σ) := by rfl

/-- Compatibility of `PaperLib.IsAzumaya.outerRosenbergZelinskyHom` with
`TauCeti.outerAlgAutMk`. -/
@[simp, grind =]
theorem outerRosenbergZelinskyHom_outerAlgAutMk (σ : A ≃ₐ[R] A) :
    outerRosenbergZelinskyHom R A (TauCeti.outerAlgAutMk R A σ) =
      rosenbergZelinskyHom R A σ := by
  rw [TauCeti.outerAlgAutMk_apply, outerRosenbergZelinskyHom_mk, rosenbergZelinskyHom_apply]

variable (R A) in
/-- The descended homomorphism `PaperLib.IsAzumaya.outerRosenbergZelinskyHom R A` embeds
`TauCeti.OuterAlgAut R A` injectively into `CommRing.Pic R`. -/
theorem outerRosenbergZelinskyHom_injective :
    Function.Injective (outerRosenbergZelinskyHom R A) := fun x y ↦
  Quotient.inductionOn₂' x y fun σ τ (h : rosenbergZelinskyHom R A σ = rosenbergZelinskyHom R A τ) ↦
    Quotient.sound' <| by
      rw [QuotientGroup.leftRel_apply, ← ker_rosenbergZelinskyHom, MonoidHom.mem_ker, map_mul,
        map_inv, h, inv_mul_cancel]

variable (R A) in
/-- **Projective Skolem–Noether theorem**: if `CommRing.Pic R` is trivial, every `R`-algebra
automorphism of an Azumaya `R`-algebra `A` is inner (`TauCeti.innerAlgAut R A = ⊤`). -/
theorem innerAlgAut_eq_top_of_subsingleton_pic [Subsingleton (CommRing.Pic R)] :
    TauCeti.innerAlgAut R A = ⊤ :=
  ker_rosenbergZelinskyHom R A ▸ top_unique fun _ _ ↦ MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)

/-- **Projective Skolem–Noether theorem** (elementwise form): when `CommRing.Pic R` is trivial,
every `σ : A ≃ₐ[R] A` on an Azumaya `R`-algebra `A` is conjugation by a unit `u : Aˣ`. -/
theorem exists_unit_conj_of_subsingleton_pic [Subsingleton (CommRing.Pic R)] (σ : A ≃ₐ[R] A) :
    ∃ u : Aˣ, ∀ a : A, σ a = (u : A) * a * (↑u⁻¹ : A) :=
  (TauCeti.mem_innerAlgAut_iff R A σ).mp
    (innerAlgAut_eq_top_of_subsingleton_pic R A ▸ Subgroup.mem_top σ)

/-- When `CommRing.Pic R` is trivial, the outer automorphism group `TauCeti.OuterAlgAut R A` of any
Azumaya `R`-algebra `A` is a subsingleton. -/
scoped instance subsingleton_outerAlgAut_of_subsingleton_pic [Subsingleton (CommRing.Pic R)] :
    Subsingleton (TauCeti.OuterAlgAut R A) :=
  (outerRosenbergZelinskyHom_injective R A).subsingleton

variable (R A) in
/-- Over a commutative local ring `R`, every `R`-algebra automorphism of `A` is inner. -/
theorem innerAlgAut_eq_top_of_isLocalRing [IsLocalRing R] : TauCeti.innerAlgAut R A = ⊤ :=
  innerAlgAut_eq_top_of_subsingleton_pic R A

/-- Over a commutative local ring `R`, every `σ : A ≃ₐ[R] A` is conjugation by a unit `u : Aˣ`. -/
theorem exists_unit_conj_of_isLocalRing [IsLocalRing R] (σ : A ≃ₐ[R] A) :
    ∃ u : Aˣ, ∀ a : A, σ a = (u : A) * a * (↑u⁻¹ : A) :=
  exists_unit_conj_of_subsingleton_pic σ

variable (R A) in
/-- Over an integral domain `R` with normalizable greatest common divisors, every `R`-algebra
automorphism of `A` is inner. -/
theorem innerAlgAut_eq_top_of_isGCDMonoid [IsDomain R] [IsGCDMonoid R] :
    TauCeti.innerAlgAut R A = ⊤ :=
  innerAlgAut_eq_top_of_subsingleton_pic R A

/-- Over an integral domain `R` with normalizable greatest common divisors, every `σ : A ≃ₐ[R] A`
is conjugation by a unit `u : Aˣ`. -/
theorem exists_unit_conj_of_isGCDMonoid [IsDomain R] [IsGCDMonoid R] (σ : A ≃ₐ[R] A) :
    ∃ u : Aˣ, ∀ a : A, σ a = (u : A) * a * (↑u⁻¹ : A) :=
  exists_unit_conj_of_subsingleton_pic σ

end RosenbergZelinsky

/-! ### Image of the Rosenberg–Zelinsky homomorphism for endomorphism algebras -/

section EndomorphismImage

section TwistedProjHelpers

variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]

private def TwistedProjMod (_ : Module.End R P ≃ₐ[R] Module.End R P) : Type _ := P

private instance instAddCommMonoidTwistedProjMod (σ : Module.End R P ≃ₐ[R] Module.End R P) :
    AddCommMonoid (TwistedProjMod σ) :=
  inferInstanceAs (AddCommMonoid P)

private instance instModuleBaseTwistedProjMod (σ : Module.End R P ≃ₐ[R] Module.End R P) :
    Module R (TwistedProjMod σ) :=
  inferInstanceAs (Module R P)

private def toTwistedProjMod (σ : Module.End R P ≃ₐ[R] Module.End R P) : P ≃ₗ[R] TwistedProjMod σ :=
  LinearEquiv.refl R P

private instance instModuleEndTwistedProjMod (σ : Module.End R P ≃ₐ[R] Module.End R P) :
    Module (Module.End R P) (TwistedProjMod σ) :=
  Module.compHom (TwistedProjMod σ)
    (((toTwistedProjMod σ).conjAlgEquiv R).toAlgHom.comp σ.toAlgHom).toRingHom

private instance instIsScalarTowerTwistedProjMod (σ : Module.End R P ≃ₐ[R] Module.End R P) :
    IsScalarTower R (Module.End R P) (TwistedProjMod σ) :=
  IsScalarTower.of_algebraMap_smul fun r y ↦ by
    change (((toTwistedProjMod σ).conjAlgEquiv R).toAlgHom.comp σ.toAlgHom
      (algebraMap R (Module.End R P) r)) y = r • y
    rw [AlgHom.commutes]; rfl

private def homTwistedProjModEquivIntertwining (σ : Module.End R P ≃ₐ[R] Module.End R P) :
    (P →ₗ[Module.End R P] TwistedProjMod σ) ≃ₗ[R] AlgEquiv.intertwiningSubmodule σ where
  toFun α := ⟨(toTwistedProjMod σ).symm.toLinearMap.comp (α.restrictScalars R),
    fun g ↦ LinearMap.ext fun p ↦ congrArg (toTwistedProjMod σ).symm (map_smul α g p)⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  invFun h :=
    { toFun := fun p ↦ toTwistedProjMod σ ((h : Module.End R P) p)
      map_add' := fun _ _ ↦ by rw [map_add, map_add]
      map_smul' := fun f p ↦ congrArg (toTwistedProjMod σ) (LinearMap.congr_fun (h.2 f) p) }
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

private noncomputable def lTensorConjAlgEquiv {L : Type*} [AddCommMonoid L] [Module R L]
    [Module.Invertible R L] (ψ : L ⊗[R] P ≃ₗ[R] P) :
    Module.End R P ≃ₐ[R] Module.End R P :=
  let eComm : Module.End R (P ⊗[R] L) ≃ₐ[R] Module.End R (L ⊗[R] P) :=
    (TensorProduct.comm R P L).conjAlgEquiv R
  let eDual := TensorProduct.comm R L (Module.Dual R L) ≪≫ₗ Module.Invertible.linearEquiv R L
  let eRTens : Module.End R P ≃ₐ[R] Module.End R (P ⊗[R] L) :=
    _root_.AlgEquiv.ofLinearEquiv (Module.Invertible.rTensorEquiv P P eDual)
      (LinearMap.rTensor_id L P) (fun f g ↦ LinearMap.rTensor_comp L f g)
  (eRTens.trans eComm).trans (ψ.conjAlgEquiv R)

private lemma lTensorConjAlgEquiv_apply {L : Type*} [AddCommMonoid L] [Module R L]
    [Module.Invertible R L] (ψ : L ⊗[R] P ≃ₗ[R] P) (f : Module.End R P) :
    lTensorConjAlgEquiv ψ f = ψ.toLinearMap.comp ((f.lTensor L).comp ψ.symm.toLinearMap) := by
  ext p
  obtain ⟨z, rfl⟩ := ψ.surjective p
  simp only [lTensorConjAlgEquiv, _root_.AlgEquiv.trans_apply, LinearEquiv.conjAlgEquiv_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  congr 1
  induction z using TensorProduct.inductionOn with
  | tmul l q =>
    change (TensorProduct.comm R P L) (LinearMap.rTensor L f ((TensorProduct.comm R P L).symm
      (l ⊗ₜ[R] q))) = l ⊗ₜ[R] f q
    simp
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

end TwistedProjHelpers

/-- For a finitely generated, projective, faithful `R`-module `P` and an invertible `R`-module `L`,
`CommRing.Pic.mk R L` lies in the range of
`PaperLib.IsAzumaya.rosenbergZelinskyHom R (Module.End R P)` if and only if `L ⊗[R] P ≃ₗ[R] P`. -/
theorem mem_range_rosenbergZelinskyHom_moduleEnd_iff_of_invertible
    {R : Type u} {P : Type v} {L : Type*} [CommRing R]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P] [FaithfulSMul R P]
    [AddCommMonoid L] [Module R L] [Module.Invertible R L] :
    let _ : _root_.IsAzumaya R (Module.End R P) := _root_.IsAzumaya.moduleEnd R P
    CommRing.Pic.mk R L ∈ (rosenbergZelinskyHom R (Module.End R P)).range ↔
      Nonempty (L ⊗[R] P ≃ₗ[R] P) := by
  let _ : _root_.IsAzumaya R (Module.End R P) := _root_.IsAzumaya.moduleEnd R P
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun ⟨ψ⟩ ↦ ?_⟩
  · rw [rosenbergZelinskyHom_apply, CommRing.Pic.mk_eq_mk_iff] at hσ
    obtain ⟨eL⟩ := hσ
    have hbij : Function.Bijective
        (Algebra.lsmul R R P : Module.End R P →ₐ[R] Module.End R P) := by
      convert Function.bijective_id; ext; rfl
    let eMorita : P ⊗[R] AlgEquiv.intertwiningSubmodule σ ≃ₗ[R] P :=
      (TensorProduct.congr (LinearEquiv.refl R P)
        (homTwistedProjModEquivIntertwining σ).symm).trans <|
        ((TauCeti.isotypicTensorEquivOfBijective hbij
          (M := TwistedProjMod σ)).restrictScalars R).trans (toTwistedProjMod σ).symm
    exact ⟨(TensorProduct.comm R L P).trans
      ((TensorProduct.congr (LinearEquiv.refl R P) eL.symm).trans eMorita)⟩
  · let σ : Module.End R P ≃ₐ[R] Module.End R P := lTensorConjAlgEquiv ψ
    refine ⟨σ, ?_⟩
    rw [rosenbergZelinskyHom_apply, CommRing.Pic.mk_eq_mk_iff]
    let xMap : L →ₗ[R] AlgEquiv.intertwiningSubmodule σ :=
      (TensorProduct.curry ψ.toLinearMap).codRestrict (AlgEquiv.intertwiningSubmodule σ) fun l f ↦
        LinearMap.ext fun p ↦ by
          change ψ (l ⊗ₜ[R] f p) = σ f (ψ (l ⊗ₜ[R] p))
          rw [lTensorConjAlgEquiv_apply]; simp
    let yEnd (φ : Module.Dual R L) : Module.End R P :=
      (TensorProduct.lid R P).toLinearMap.comp ((φ.rTensor P).comp ψ.symm.toLinearMap)
    have hyMem (φ : Module.Dual R L) :
        ∀ h : AlgEquiv.intertwiningSubmodule σ,
          yEnd φ * (h : Module.End R P) ∈
            AlgEquiv.intertwiningSubmodule (1 : Module.End R P ≃ₐ[R] Module.End R P) :=
      fun h g ↦ by
        ext p
        have hgp : (h : Module.End R P) (g p) = (σ g) ((h : Module.End R P) p) :=
          LinearMap.congr_fun (h.2 g) p
        change yEnd φ ((h : Module.End R P) (g p)) = g (yEnd φ ((h : Module.End R P) p))
        rw [hgp, lTensorConjAlgEquiv_apply]
        simp only [yEnd, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        induction ψ.symm ((h : Module.End R P) p) using TensorProduct.inductionOn with
        | tmul l q => simp
        | add _ _ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
    let eOne := baseLinearEquivIntertwiningOne R (Module.End R P)
    let ρ (φ : Module.Dual R L) : AlgEquiv.intertwiningSubmodule σ →ₗ[R] R :=
      eOne.symm.toLinearMap.comp
        (((LinearMap.mulLeft R (yEnd φ)).comp
          (AlgEquiv.intertwiningSubmodule σ).subtype).codRestrict
          (AlgEquiv.intertwiningSubmodule (1 : Module.End R P ≃ₐ[R] Module.End R P)) (hyMem φ))
    have hρ_apply (φ : Module.Dual R L) (l : L) : ρ φ (xMap l) = φ l :=
      eOne.injective <| Subtype.ext <| by
        have hval : (eOne (ρ φ (xMap l)) : Module.End R P) =
            yEnd φ * (xMap l : Module.End R P) := by
          simp only [ρ, LinearMap.comp_apply, LinearEquiv.coe_coe, eOne.apply_symm_apply]
          rfl
        change (eOne (ρ φ (xMap l)) : Module.End R P) = algebraMap R (Module.End R P) (φ l)
        rw [hval]; ext p
        have hx : (xMap l : Module.End R P) p = ψ (l ⊗ₜ[R] p) := rfl
        simp [yEnd, hx]
    obtain ⟨u, hu⟩ := (dualTensorHom_bijective (R := R) (M := L) (N := L)).2 LinearMap.id
    obtain ⟨s, rfl⟩ := TensorProduct.exists_finset u
    have hs : ∀ l : L, ∑ q ∈ s, q.1 l • q.2 = l := fun l ↦ by
      simpa [dualTensorHom_apply] using LinearMap.congr_fun hu l
    let gMap : AlgEquiv.intertwiningSubmodule σ →ₗ[R] L :=
      ∑ q ∈ s, LinearMap.smulRight (ρ q.1) q.2
    exact ⟨Module.Invertible.linearEquivOfLeftInverse
      (f := gMap) (g := xMap) fun l ↦ by simp [gMap, hρ_apply, hs l]⟩

/-- For a finitely generated, projective, faithful `R`-module `P`, a Picard class
`x : CommRing.Pic R` belongs to the range of
`PaperLib.IsAzumaya.rosenbergZelinskyHom R (Module.End R P)` if and only if
`x ⊗[R] P ≃ₗ[R] P`. -/
theorem mem_range_rosenbergZelinskyHom_moduleEnd_iff
    {R : Type u} {P : Type v} [CommRing R]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P] [FaithfulSMul R P]
    (x : CommRing.Pic R) :
    let _ : _root_.IsAzumaya R (Module.End R P) := _root_.IsAzumaya.moduleEnd R P
    x ∈ (rosenbergZelinskyHom R (Module.End R P)).range ↔ Nonempty (x ⊗[R] P ≃ₗ[R] P) := by
  let _ : _root_.IsAzumaya R (Module.End R P) := _root_.IsAzumaya.moduleEnd R P
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← CommRing.Pic.mk_eq_self (M := x)] at h
    exact (mem_range_rosenbergZelinskyHom_moduleEnd_iff_of_invertible (L := x)).mp h
  · rw [← CommRing.Pic.mk_eq_self (M := x)]
    exact (mem_range_rosenbergZelinskyHom_moduleEnd_iff_of_invertible (L := x)).mpr h

end EndomorphismImage

end IsAzumaya

/-! ### Outer automorphism witness over `ℤ[√-5]` -/

namespace Zsqrtd

section AzumayaOuterWitness

private instance instIsDomainNegFive : IsDomain (Zsqrtd (-5)) :=
  have _ : NoZeroDivisors (Zsqrtd (-5)) := ⟨fun {_ _} hab ↦ by
    simpa [_root_.Zsqrtd.norm_mul,
      _root_.Zsqrtd.norm_eq_zero_iff (by decide : (-5 : ℤ) < 0)] using
      congrArg _root_.Zsqrtd.norm hab⟩
  NoZeroDivisors.to_isDomain (Zsqrtd (-5))

private lemma algebraMap_two_ne_zero_negFive :
    algebraMap (Zsqrtd (-5)) (FractionRing (Zsqrtd (-5))) 2 ≠ 0 :=
  fun h ↦ (by decide : (2 : Zsqrtd (-5)) ≠ 0)
    (IsFractionRing.injective (Zsqrtd (-5)) (FractionRing (Zsqrtd (-5)))
      (h.trans (map_zero _).symm))

/-- The non-principal invertible ideal `I = (2, 1 + √-5)` in `ℤ[√-5]`. -/
def nonPrincipalIdealNegFive : Ideal (Zsqrtd (-5)) :=
  Ideal.span {(2 : Zsqrtd (-5)), ⟨1, 1⟩}

/-- Explicit generator characterization of `PaperLib.Zsqrtd.nonPrincipalIdealNegFive`. -/
theorem nonPrincipalIdealNegFive_def :
    nonPrincipalIdealNegFive = Ideal.span {(2 : Zsqrtd (-5)), ⟨1, 1⟩} := by rfl

/-- The generator `2` belongs to `PaperLib.Zsqrtd.nonPrincipalIdealNegFive`. -/
@[simp, grind ←]
theorem two_mem_nonPrincipalIdealNegFive : (2 : Zsqrtd (-5)) ∈ nonPrincipalIdealNegFive :=
  Ideal.subset_span (Set.mem_insert _ _)

/-- The generator `1 + √-5` (`⟨1, 1⟩`) belongs to `PaperLib.Zsqrtd.nonPrincipalIdealNegFive`. -/
@[simp, grind ←]
theorem mk_one_one_mem_nonPrincipalIdealNegFive :
    (⟨1, 1⟩ : Zsqrtd (-5)) ∈ nonPrincipalIdealNegFive :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

/-- An element `x : Zsqrtd (-5)` belongs to `PaperLib.Zsqrtd.nonPrincipalIdealNegFive` if and
only if `u * 2 + v * ⟨1, 1⟩ = x` for some `u, v : Zsqrtd (-5)`. -/
theorem mem_nonPrincipalIdealNegFive_iff {x : Zsqrtd (-5)} :
    x ∈ nonPrincipalIdealNegFive ↔ ∃ u v : Zsqrtd (-5), u * 2 + v * ⟨1, 1⟩ = x :=
  Ideal.mem_span_pair

private noncomputable def fracUnitNegFive :
    (Submodule (Zsqrtd (-5)) (FractionRing (Zsqrtd (-5))))ˣ :=
  let K := FractionRing (Zsqrtd (-5))
  let α : Zsqrtd (-5) := ⟨1, 1⟩
  let β : Zsqrtd (-5) := ⟨1, -1⟩
  let a2 : K := algebraMap (Zsqrtd (-5)) K 2
  let aα : K := algebraMap (Zsqrtd (-5)) K α
  let aβ : K := algebraMap (Zsqrtd (-5)) K β
  let I : Submodule (Zsqrtd (-5)) K := Submodule.span (Zsqrtd (-5)) {a2, aα}
  let J : Submodule (Zsqrtd (-5)) K := Submodule.span (Zsqrtd (-5)) {1, a2⁻¹ * aβ}
  have hmul3 : aα * (a2⁻¹ * aβ) = algebraMap (Zsqrtd (-5)) K 3 := by
    have h1 : aα * aβ = a2 * algebraMap (Zsqrtd (-5)) K 3 := by
      change algebraMap (Zsqrtd (-5)) K α * algebraMap (Zsqrtd (-5)) K β = _
      rw [← map_mul, (by decide : α * β = (2 : Zsqrtd (-5)) * 3), map_mul]
    calc aα * (a2⁻¹ * aβ) = a2⁻¹ * (aα * aβ) := by ring
      _ = a2⁻¹ * (a2 * algebraMap (Zsqrtd (-5)) K 3) := by rw [h1]
      _ = algebraMap (Zsqrtd (-5)) K 3 := by
        rw [← mul_assoc, inv_mul_cancel₀ algebraMap_two_ne_zero_negFive, one_mul]
  have hIJ : I * J = 1 := by
    apply le_antisymm
    · rw [Submodule.span_mul_span, Submodule.span_le, Submodule.one_eq_range]
      rintro _ ⟨x, rfl | hx', y, rfl | hy', rfl⟩
      · exact ⟨2, (mul_one a2).symm⟩
      · rw [Set.mem_singleton_iff.mp hy']
        exact ⟨β, by
          change aβ = a2 * (a2⁻¹ * aβ)
          rw [← mul_assoc, mul_inv_cancel₀ algebraMap_two_ne_zero_negFive, one_mul]⟩
      · rw [Set.mem_singleton_iff.mp hx']
        exact ⟨α, (mul_one aα).symm⟩
      · rw [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hy']
        exact ⟨3, hmul3.symm⟩
    · rw [Submodule.one_le]
      have h3 : algebraMap (Zsqrtd (-5)) K 3 ∈ I * J :=
        hmul3 ▸ Submodule.mul_mem_mul (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp))
      have h2 : algebraMap (Zsqrtd (-5)) K 2 ∈ I * J := by
        simpa using Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_insert a2 {aα}))
          (Submodule.subset_span (Set.mem_insert (1 : K) {a2⁻¹ * aβ}))
      have h1 : (1 : K) = algebraMap (Zsqrtd (-5)) K 3 - algebraMap (Zsqrtd (-5)) K 2 := by
        rw [← map_sub]; norm_num
      exact h1 ▸ (I * J).sub_mem h3 h2
  Units.mkOfMulEqOne I J hIJ

private noncomputable def idealEquivFracUnit :
    nonPrincipalIdealNegFive ≃ₗ[Zsqrtd (-5)]
      (fracUnitNegFive : Submodule (Zsqrtd (-5)) (FractionRing (Zsqrtd (-5)))) :=
  let K := FractionRing (Zsqrtd (-5))
  let f : Zsqrtd (-5) →ₗ[Zsqrtd (-5)] K := Algebra.linearMap (Zsqrtd (-5)) K
  (Submodule.equivMapOfInjective f (IsFractionRing.injective (Zsqrtd (-5)) K)
    nonPrincipalIdealNegFive).trans <| LinearEquiv.ofEq _ _ <| by
      change Submodule.map f (Submodule.span (Zsqrtd (-5)) {(2 : Zsqrtd (-5)), ⟨1, 1⟩}) =
        Submodule.span (Zsqrtd (-5)) {algebraMap (Zsqrtd (-5)) K 2,
          algebraMap (Zsqrtd (-5)) K (⟨1, 1⟩ : Zsqrtd (-5))}
      rw [Submodule.map_span, Set.image_pair]; rfl

private noncomputable def fracUnitEquivInv :
    (fracUnitNegFive : Submodule (Zsqrtd (-5)) (FractionRing (Zsqrtd (-5)))) ≃ₗ[Zsqrtd (-5)]
      ((fracUnitNegFive⁻¹ : (Submodule (Zsqrtd (-5)) (FractionRing (Zsqrtd (-5))))ˣ) :
        Submodule (Zsqrtd (-5)) (FractionRing (Zsqrtd (-5)))) := by
  let K := FractionRing (Zsqrtd (-5))
  let a2 : K := algebraMap (Zsqrtd (-5)) K 2
  let aα : K := algebraMap (Zsqrtd (-5)) K ⟨1, 1⟩
  let aβ : K := algebraMap (Zsqrtd (-5)) K ⟨1, -1⟩
  let f : K →ₗ[Zsqrtd (-5)] K := LinearMap.mulLeft (Zsqrtd (-5)) a2⁻¹
  have hsum : aα + aβ = a2 := by
    change algebraMap (Zsqrtd (-5)) K ⟨1, 1⟩ + algebraMap (Zsqrtd (-5)) K ⟨1, -1⟩ = _
    rw [← map_add]
    exact congrArg (algebraMap (Zsqrtd (-5)) K) (by decide : (⟨1, 1⟩ : Zsqrtd (-5)) + ⟨1, -1⟩ = 2)
  have hfα : a2⁻¹ * aα = 1 - a2⁻¹ * aβ := by
    rw [eq_sub_of_add_eq hsum, mul_sub, inv_mul_cancel₀ algebraMap_two_ne_zero_negFive]
  refine (Submodule.equivMapOfInjective f
    (mul_right_injective₀ (inv_ne_zero algebraMap_two_ne_zero_negFive)) _).trans
    (LinearEquiv.ofEq _ _ ?_)
  change Submodule.map f (Submodule.span (Zsqrtd (-5)) {a2, aα}) =
    Submodule.span (Zsqrtd (-5)) {1, a2⁻¹ * aβ}
  rw [Submodule.map_span, Set.image_pair]
  change Submodule.span (Zsqrtd (-5)) {a2⁻¹ * a2, a2⁻¹ * aα} = _
  rw [inv_mul_cancel₀ algebraMap_two_ne_zero_negFive, hfα]
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ (rfl | h)
  · exact Submodule.subset_span (Set.mem_insert 1 _)
  · rw [Set.mem_singleton_iff.mp h]
    exact sub_mem (Submodule.subset_span (Set.mem_insert 1 _)) (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (Set.mem_insert 1 _)
  · rw [Set.mem_singleton_iff.mp h, ← sub_sub_self 1 (a2⁻¹ * aβ)]
    exact sub_mem (Submodule.subset_span (Set.mem_insert 1 _)) (Submodule.subset_span (by simp))

/-- The ideal `I = (2, 1 + √-5)` is an invertible `ℤ[√-5]`-module. -/
noncomputable scoped instance invertible_nonPrincipalIdealNegFive :
    Module.Invertible (Zsqrtd (-5)) nonPrincipalIdealNegFive :=
  Module.Invertible.congr idealEquivFracUnit.symm

/-- The Picard class of `I = (2, 1 + √-5)` in `CommRing.Pic (Zsqrtd (-5))` is nontrivial. -/
theorem pic_mk_nonPrincipalIdealNegFive_ne_one :
    CommRing.Pic.mk (Zsqrtd (-5)) nonPrincipalIdealNegFive ≠ 1 := by
  let K := FractionRing (Zsqrtd (-5))
  let α : Zsqrtd (-5) := ⟨1, 1⟩
  let a2 : K := algebraMap (Zsqrtd (-5)) K 2
  let aα : K := algebraMap (Zsqrtd (-5)) K α
  let I : Submodule (Zsqrtd (-5)) K := Submodule.span (Zsqrtd (-5)) {a2, aα}
  rw [show CommRing.Pic.mk (Zsqrtd (-5)) nonPrincipalIdealNegFive =
    Submodule.unitsToPic (Zsqrtd (-5)) K fracUnitNegFive from
    CommRing.Pic.mk_eq_mk_iff.mpr ⟨idealEquivFracUnit⟩]
  intro hu
  obtain ⟨x, hx⟩ := (Submodule.ker_unitsToPic (Zsqrtd (-5)) K ▸ hu :
    fracUnitNegFive ∈ (Units.map (Submodule.spanSingleton (Zsqrtd (-5))).toMonoidHom).range)
  have hspan : Submodule.span (Zsqrtd (-5)) {(x : K)} = I := congrArg Units.val hx
  obtain ⟨u1, u2, hγ⟩ := Submodule.mem_span_pair.mp (hspan ▸ Submodule.subset_span rfl)
  let γ : Zsqrtd (-5) := u1 * 2 + u2 * α
  have hxγ : (x : K) = algebraMap (Zsqrtd (-5)) K γ := by
    simpa [γ, a2, aα, Algebra.smul_def, mul_comm] using hγ.symm
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    (hspan.symm ▸ Submodule.subset_span (by simp) : a2 ∈ Submodule.span (Zsqrtd (-5)) {(x : K)})
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp
    (hspan.symm ▸ Submodule.subset_span (by simp) : aα ∈ Submodule.span (Zsqrtd (-5)) {(x : K)})
  have hr' : r * γ = 2 := IsFractionRing.injective (Zsqrtd (-5)) K <| by
    simpa [hxγ, a2, Algebra.smul_def] using hr
  have hs' : s * γ = α := IsFractionRing.injective (Zsqrtd (-5)) K <| by
    simpa [hxγ, aα, Algebra.smul_def] using hs
  have hn4 : r.norm * γ.norm = 4 := by
    simpa [_root_.Zsqrtd.norm_mul, show (2 : Zsqrtd (-5)).norm = 4 by decide] using
      congrArg _root_.Zsqrtd.norm hr'
  have hn6 : s.norm * γ.norm = 6 := by
    simpa [_root_.Zsqrtd.norm_mul, show α.norm = 6 by decide] using congrArg _root_.Zsqrtd.norm hs'
  have hn2 : (s.norm - r.norm) * γ.norm = 2 := by linarith
  have hnγ : γ.norm = γ.re * γ.re + 5 * (γ.im * γ.im) := by
    simp only [_root_.Zsqrtd.norm_def]; ring
  have hnr : 0 ≤ r.norm := _root_.Zsqrtd.norm_nonneg (by decide) r
  have hre2 : 0 ≤ γ.re * γ.re := mul_self_nonneg γ.re
  have him2 : 0 ≤ γ.im * γ.im := mul_self_nonneg γ.im
  have hnγ_le : γ.norm ≤ 2 := by
    nlinarith [show 0 < γ.norm by nlinarith, show 1 ≤ s.norm - r.norm by nlinarith]
  have him0 : γ.im = 0 := by
    by_contra him
    rcases lt_or_gt_of_ne him with h | h <;> nlinarith
  have hre1 : γ.re = 1 ∨ γ.re = -1 := by
    have hne0 : γ.re ≠ 0 := fun h0 ↦ by rw [hnγ, him0, h0] at hn4; norm_num at hn4
    have : -1 ≤ γ.re ∧ γ.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  have hγ_re : γ.re = 2 * u1.re + u2.re - 5 * u2.im := by
    change (u1 * ⟨2, 0⟩ + u2 * ⟨1, 1⟩ : Zsqrtd (-5)).re = _
    simp only [_root_.Zsqrtd.re_add, _root_.Zsqrtd.re_mul]; ring
  have hγ_im : γ.im = 2 * u1.im + u2.re + u2.im := by
    change (u1 * ⟨2, 0⟩ + u2 * ⟨1, 1⟩ : Zsqrtd (-5)).im = _
    simp only [_root_.Zsqrtd.im_add, _root_.Zsqrtd.im_mul]; ring
  omega

/-- The invertible ideal `I = (2, 1 + √-5)` is not free as a `ℤ[√-5]`-module. -/
theorem not_free_nonPrincipalIdealNegFive :
    ¬ Module.Free (Zsqrtd (-5)) nonPrincipalIdealNegFive :=
  CommRing.Pic.mk_eq_one_iff_free.not.mp pic_mk_nonPrincipalIdealNegFive_ne_one

/-- Tensoring `I = (2, 1 + √-5)` with itself over `ℤ[√-5]` yields a module isomorphic to
`ℤ[√-5]`. -/
theorem nonempty_tensor_self_nonPrincipalIdealNegFive :
    Nonempty (nonPrincipalIdealNegFive ⊗[Zsqrtd (-5)] nonPrincipalIdealNegFive ≃ₗ[Zsqrtd (-5)]
      Zsqrtd (-5)) :=
  ⟨(TensorProduct.congr idealEquivFracUnit
    (idealEquivFracUnit.trans fracUnitEquivInv)).trans (Submodule.tensorInvEquiv fracUnitNegFive)⟩

/-- The Picard class of `I = (2, 1 + √-5)` squares to `1` in `CommRing.Pic (Zsqrtd (-5))`. -/
theorem pic_mk_nonPrincipalIdealNegFive_sq :
    (CommRing.Pic.mk (Zsqrtd (-5)) nonPrincipalIdealNegFive) ^ 2 = 1 := by
  rw [sq, ← CommRing.Pic.mk_tensor, CommRing.Pic.mk_eq_one_iff]
  exact nonempty_tensor_self_nonPrincipalIdealNegFive

/-- For `P = Zsqrtd (-5) × nonPrincipalIdealNegFive`, tensoring `P` on the left by
`nonPrincipalIdealNegFive` produces a `ℤ[√-5]`-module linearly isomorphic to `P`. -/
theorem nonempty_tensor_prod_nonPrincipalIdealNegFive :
    Nonempty (nonPrincipalIdealNegFive ⊗[Zsqrtd (-5)]
      (Zsqrtd (-5) × nonPrincipalIdealNegFive) ≃ₗ[Zsqrtd (-5)]
        (Zsqrtd (-5) × nonPrincipalIdealNegFive)) := by
  obtain ⟨eSq⟩ := nonempty_tensor_self_nonPrincipalIdealNegFive
  exact ⟨(TensorProduct.prodRight (Zsqrtd (-5)) (Zsqrtd (-5)) nonPrincipalIdealNegFive
    (Zsqrtd (-5)) nonPrincipalIdealNegFive).trans <|
    ((TensorProduct.rid (Zsqrtd (-5)) nonPrincipalIdealNegFive).prodCongr eSq).trans
      (LinearEquiv.prodComm (Zsqrtd (-5)) nonPrincipalIdealNegFive (Zsqrtd (-5)))⟩

/-- The direct sum `Zsqrtd (-5) × nonPrincipalIdealNegFive` is a faithful `ℤ[√-5]`-module. -/
scoped instance faithfulSMul_prod_nonPrincipalIdealNegFive :
    FaithfulSMul (Zsqrtd (-5)) (Zsqrtd (-5) × nonPrincipalIdealNegFive) :=
  ⟨fun {_ _} h ↦ by simpa using congrArg Prod.fst (h (1, 0))⟩

/-- `Module.End (Zsqrtd (-5)) (Zsqrtd (-5) × nonPrincipalIdealNegFive)` is Azumaya over `ℤ[√-5]`. -/
theorem isAzumaya_end_prod_nonPrincipalIdealNegFive :
    _root_.IsAzumaya (Zsqrtd (-5))
      (Module.End (Zsqrtd (-5)) (Zsqrtd (-5) × nonPrincipalIdealNegFive)) :=
  _root_.IsAzumaya.moduleEnd (Zsqrtd (-5)) (Zsqrtd (-5) × nonPrincipalIdealNegFive)

/-- Over `R = ℤ[√-5]` with `I = (2, 1 + √-5)` and `P = R × I`, the Azumaya `R`-algebra
`A = Module.End R P` admits an `R`-algebra automorphism `σ` whose Rosenberg–Zelinsky class is
`[I] ≠ 1`, so `σ` is not inner and defines a non-identity element of `TauCeti.OuterAlgAut R A`. -/
theorem exists_outer_algAut_end_prod_nonPrincipalIdealNegFive :
    let P := Zsqrtd (-5) × nonPrincipalIdealNegFive
    let A := Module.End (Zsqrtd (-5)) P
    let _ : _root_.IsAzumaya (Zsqrtd (-5)) A := isAzumaya_end_prod_nonPrincipalIdealNegFive
    ∃ σ : A ≃ₐ[Zsqrtd (-5)] A,
      IsAzumaya.rosenbergZelinskyHom (Zsqrtd (-5)) A σ =
        CommRing.Pic.mk (Zsqrtd (-5)) nonPrincipalIdealNegFive ∧
      IsAzumaya.rosenbergZelinskyHom (Zsqrtd (-5)) A σ ≠ 1 ∧
      σ ∉ TauCeti.innerAlgAut (Zsqrtd (-5)) A ∧
      IsAzumaya.outerRosenbergZelinskyHom (Zsqrtd (-5)) A
        (TauCeti.outerAlgAutMk (Zsqrtd (-5)) A σ) ≠ 1 := by
  let P := Zsqrtd (-5) × nonPrincipalIdealNegFive
  let A := Module.End (Zsqrtd (-5)) P
  let _ : _root_.IsAzumaya (Zsqrtd (-5)) A := isAzumaya_end_prod_nonPrincipalIdealNegFive
  obtain ⟨σ, hσ⟩ := IsAzumaya.mem_range_rosenbergZelinskyHom_moduleEnd_iff_of_invertible.mpr
    nonempty_tensor_prod_nonPrincipalIdealNegFive
  have hne1 : IsAzumaya.rosenbergZelinskyHom (Zsqrtd (-5)) A σ ≠ 1 :=
    hσ ▸ pic_mk_nonPrincipalIdealNegFive_ne_one
  exact ⟨σ, hσ, hne1, by rwa [← IsAzumaya.ker_rosenbergZelinskyHom, MonoidHom.mem_ker],
    by rwa [IsAzumaya.outerRosenbergZelinskyHom_outerAlgAutMk]⟩

/-- The outer automorphism group of the Azumaya `ℤ[√-5]`-algebra
`Module.End (Zsqrtd (-5)) (Zsqrtd (-5) × nonPrincipalIdealNegFive)` is nontrivial. -/
noncomputable scoped instance nontrivial_outerAlgAut_end_prod_nonPrincipalIdealNegFive :
    Nontrivial (TauCeti.OuterAlgAut (Zsqrtd (-5))
      (Module.End (Zsqrtd (-5)) (Zsqrtd (-5) × nonPrincipalIdealNegFive))) := by
  obtain ⟨σ, -, -, hnot, -⟩ := exists_outer_algAut_end_prod_nonPrincipalIdealNegFive
  exact ⟨⟨TauCeti.outerAlgAutMk (Zsqrtd (-5)) _ σ, 1,
    fun h ↦ hnot (TauCeti.outerAlgAutMk_eq_one_iff.mp h)⟩⟩

end AzumayaOuterWitness

end Zsqrtd

end PaperLib
