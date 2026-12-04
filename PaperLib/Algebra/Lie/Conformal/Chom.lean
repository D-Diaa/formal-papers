module

public import PaperLib.Algebra.Lie.Conformal.Basic
public import Mathlib.RingTheory.Finiteness.Basic

import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Conformal Linear Maps, Conformal Duals, and Bivariate Lift on `Chom`

This module constructs the `R[∂]`-module `Chom R M N` of conformal linear maps between
`R[∂]`-modules `M` and `N`, the conformal dual `M^{*c} = Chom(M, R)` with its identification
`M^{*c} ≃ₗ[R] (M →ₗ[R[X]] R[X])`, and the bivariate/trivariate evaluation and lifting calculus
used to define conformal endomorphism composition on `Cend(M)` for finitely generated
`R[∂]`-modules `M`, over an arbitrary commutative ring `R`, under standard Lean axioms.

## Main declarations

* `LieConformal.Chom`, `LieConformal.Chom.evalLinear`, `LieConformal.chomEval`,
  `LieConformal.isConformalSesquilinear_chomEval`: conformal linear maps `Chom(M, N)`, their
  `R[∂]`-module structure, evaluation maps, and conformal sesquilinearity.
* `LieConformal.ConformalDual`, `LieConformal.Cend`, `LieConformal.trivialTensorEquivPoly`,
  `LieConformal.dualEval`, `LieConformal.conformalDualEquivLinear`: conformal duals
  `M^{*c} = Chom(M, R)`, conformal endomorphisms `Cend(M) = Chom(M, M)`, and the canonical
  `R`-linear equivalence `M^{*c} ≃ₗ[R] (M →ₗ[R[X]] R[X])`.
* `LieConformal.evalBivar`, `LieConformal.evalBivar_injective`, `LieConformal.evalTrivar`,
  `LieConformal.evalTrivar_injective`, `LieConformal.liftBivarChom`,
  `LieConformal.evalBivar_liftBivarChom`, `LieConformal.chom_comp_partial_bivar`,
  `LieConformal.evalTrivar_pure_subst`, `LieConformal.map_alg_pure_subst`: bivariate and
  trivariate evaluation maps on `Chom(M, P)` and lifting of conformally equivariant bivariate
  maps from finitely generated `R[∂]`-modules `M` into `R[X] ⊗[R] Chom(M, P)`.
-/

public section

open scoped Polynomial TensorProduct

namespace LieConformal

/-! ### 1. Conformal linear maps `Chom R M N`, `ConformalDual R M`, and `Cend R M` -/

/-- A conformal linear map `f ∈ Chom(M, N)` between `R[∂]`-modules `M` and `N` is an `R`-linear
map `f : M →ₗ[R] (R[X] ⊗[R] N)` satisfying `f (∂ u) = (1 ⊗ ∂ + X • id) (f u)`. -/
structure Chom (R M N : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]
    [AddCommGroup N] [Module R N] [Module R[X] N] [IsScalarTower R R[X] N] where
  /-- The underlying `R`-linear map `M →ₗ[R] (R[X] ⊗[R] N)`. -/
  toLinearMap : M →ₗ[R] (R[X] ⊗[R] N)
  /-- Right conformal translation equivariance `f (∂ u) = (1 ⊗ ∂ + X • id) (f u)`. -/
  map_partial' : ∀ u : M,
    toLinearMap (partialOp R M u) =
      polyTensorPartial R N (toLinearMap u) + (Polynomial.X : R[X]) • toLinearMap u

namespace Chom

section Basic
variable {R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]
  [AddCommGroup N] [Module R N] [Module R[X] N] [IsScalarTower R R[X] N]

/-- Function coercion from `Chom R M N` to `M → R[X] ⊗[R] N`. -/
instance instFunLike : FunLike (Chom R M N) M (R[X] ⊗[R] N) where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr; exact LinearMap.ext (congrFun h)

/-- `Chom R M N` is a class of `R`-linear maps `M →ₗ[R] (R[X] ⊗[R] N)`. -/
instance instLinearMapClass : LinearMapClass (Chom R M N) R M (R[X] ⊗[R] N) where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

/-- Coercion of `f.toLinearMap` to a function agrees with `f` as a function. -/
@[simp] theorem toLinearMap_eq_coe (f : Chom R M N) :
    (f.toLinearMap : M → R[X] ⊗[R] N) = f := by rfl

/-- Evaluating `f.toLinearMap` at `u` agrees with `f u`. -/
@[simp, grind =] theorem toLinearMap_apply (f : Chom R M N) (u : M) :
    f.toLinearMap u = f u := by rfl

/-- Evaluating a constructed conformal linear map `⟨f, hf⟩` at `u` yields `f u`. -/
@[simp] theorem mk_apply (f : M →ₗ[R] (R[X] ⊗[R] N)) (hf) (u : M) :
    (⟨f, hf⟩ : Chom R M N) u = f u := by rfl

/-- Function extensionality for `Chom R M N`. -/
@[ext] theorem ext {f g : Chom R M N} (h : ∀ u : M, f u = g u) : f = g :=
  DFunLike.ext f g h

/-- Right conformal `∂`-equivariance `f (∂ u) = (1 ⊗ ∂ + X • id) (f u)`. -/
theorem map_partial (f : Chom R M N) (u : M) :
    f (partialOp R M u) =
      polyTensorPartial R N (f u) + (Polynomial.X : R[X]) • f u :=
  f.map_partial' u

/-- Polynomial equivariance `f (q • u) = q(1 ⊗ ∂ + X • id) (f u)` for `f ∈ Chom(M, N)`. -/
theorem map_smul_poly (f : Chom R M N) (q : R[X]) (u : M) :
    f (q • u) = Polynomial.aeval
      (polyTensorPartial R N +
        Algebra.lsmul R R (R[X] ⊗[R] N) (Polynomial.X : R[X])) q (f u) := by
  induction q using Polynomial.induction_on with
  | C r =>
    simp [Polynomial.C_eq_algebraMap, algebraMap_smul, Algebra.algebraMap_eq_smul_one,
      one_apply_eq_self]
  | add _ _ h₁ h₂ => simp [add_smul, h₁, h₂]
  | monomial _ _ ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X, mul_smul, ← partialOp_apply,
      f.map_partial, ih]
    conv_rhs => rw [map_mul, Polynomial.aeval_X, mul_apply_eq_comp, LinearMap.add_apply,
      Algebra.lsmul_apply]

omit [Module R[X] N] [IsScalarTower R R[X] N] in
private lemma orig_smul_comm_poly (r : R) (p : R[X]) (z : R[X] ⊗[R] N) :
    r • p • z = p • r • z := by
  induction z using TensorProduct.inductionOn with
  | tmul q n =>
    simp only [TensorProduct.smul_tmul', smul_eq_mul, Algebra.smul_def]
    congr 1; ring
  | add _ _ h₁ h₂ => simp [smul_add, h₁, h₂]

/-- Zero element of `Chom R M N`. -/
noncomputable instance instZero : Zero (Chom R M N) := ⟨⟨0, fun _ ↦ by simp⟩⟩

/-- Addition on `Chom R M N`. -/
noncomputable instance instAdd : Add (Chom R M N) :=
  ⟨fun f g ↦ ⟨f.toLinearMap + g.toLinearMap, fun u ↦ by
    simp only [LinearMap.add_apply, toLinearMap_apply, map_partial, map_add, smul_add]; abel⟩⟩

/-- Negation on `Chom R M N`. -/
noncomputable instance instNeg : Neg (Chom R M N) :=
  ⟨fun f ↦ ⟨-f.toLinearMap, fun u ↦ by
    simp only [LinearMap.neg_apply, toLinearMap_apply, map_partial, map_neg, smul_neg]; abel⟩⟩

/-- Subtraction on `Chom R M N`. -/
noncomputable instance instSub : Sub (Chom R M N) :=
  ⟨fun f g ↦ ⟨f.toLinearMap - g.toLinearMap, fun u ↦ by
    simp only [LinearMap.sub_apply, toLinearMap_apply, map_partial, map_sub, smul_sub]; abel⟩⟩

/-- Base `R`-scalar multiplication on `Chom R M N`. -/
noncomputable instance instSMulOrig : SMul R (Chom R M N) :=
  ⟨fun r f ↦ ⟨r • f.toLinearMap, fun u ↦ by
    simp only [LinearMap.smul_apply, toLinearMap_apply, map_partial, smul_add, map_smul,
      orig_smul_comm_poly]⟩⟩

/-- Natural-number scalar multiplication on `Chom R M N`. -/
noncomputable instance instSMulNat : SMul ℕ (Chom R M N) :=
  ⟨fun n f ↦ ⟨n • f.toLinearMap, fun u ↦ by
    simp only [LinearMap.smul_apply, toLinearMap_apply, map_partial, smul_add, map_nsmul]
    rw [← Nat.cast_smul_eq_nsmul R n ((Polynomial.X : R[X]) • f u),
      ← Nat.cast_smul_eq_nsmul R n (f u), orig_smul_comm_poly]⟩⟩

/-- Integer scalar multiplication on `Chom R M N`. -/
noncomputable instance instSMulInt : SMul ℤ (Chom R M N) :=
  ⟨fun z f ↦ ⟨z • f.toLinearMap, fun u ↦ by
    simp only [LinearMap.smul_apply, toLinearMap_apply, map_partial, smul_add, map_zsmul]
    rw [← Int.cast_smul_eq_zsmul R z ((Polynomial.X : R[X]) • f u),
      ← Int.cast_smul_eq_zsmul R z (f u), orig_smul_comm_poly]⟩⟩

/-- Pointwise evaluation of `0 : Chom R M N`. -/
@[simp, grind =] theorem zero_apply (u : M) : (0 : Chom R M N) u = 0 := by rfl

/-- Pointwise evaluation of `f + g` in `Chom R M N`. -/
@[simp, grind =] theorem add_apply (f g : Chom R M N) (u : M) : (f + g) u = f u + g u := by rfl

/-- Pointwise evaluation of `-f` in `Chom R M N`. -/
@[simp, grind =] theorem neg_apply (f : Chom R M N) (u : M) : (-f) u = -f u := by rfl

/-- Pointwise evaluation of `f - g` in `Chom R M N`. -/
@[simp, grind =] theorem sub_apply (f g : Chom R M N) (u : M) : (f - g) u = f u - g u := by rfl

/-- Pointwise evaluation of `r • f` for `r : R` and `f : Chom R M N`. -/
@[simp, grind =] theorem smul_orig_apply (r : R) (f : Chom R M N) (u : M) :
    (r • f) u = r • f u := by rfl

/-- Additive commutative group structure on `Chom R M N`. -/
noncomputable instance instAddCommGroup : AddCommGroup (Chom R M N) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Base `R`-module structure on `Chom R M N`. -/
noncomputable instance instModuleOrig : Module R (Chom R M N) :=
  Function.Injective.module R ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ DFunLike.coe_injective
    fun _ _ ↦ rfl

/-- `R[∂]`-module structure on `Chom R M N`, where `X` (`∂`) acts on `f` by `u ↦ (-X) • f u`. -/
noncomputable instance instModulePoly : Module R[X] (Chom R M N) where
  smul p f :=
    { toLinearMap :=
        { toFun := fun u ↦ Polynomial.aeval (-Polynomial.X : R[X]) p • f u
          map_add' := fun _ _ ↦ by simp [smul_add]
          map_smul' := fun _ _ ↦ by simp [orig_smul_comm_poly] }
      map_partial' := fun u ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_partial, smul_add,
          polyTensorPartial_smul, smul_smul, mul_comm _ (Polynomial.X : R[X])] }
  one_smul f := by ext u; change Polynomial.aeval (-Polynomial.X : R[X]) 1 • f u = f u; simp
  mul_smul p q f := by
    ext u
    change Polynomial.aeval (-Polynomial.X : R[X]) (p * q) • f u =
      Polynomial.aeval (-Polynomial.X : R[X]) p •
        (Polynomial.aeval (-Polynomial.X : R[X]) q • f u)
    rw [map_mul, mul_smul]
  smul_zero p := by
    ext u; change Polynomial.aeval (-Polynomial.X : R[X]) p • (0 : R[X] ⊗[R] N) = 0; simp
  smul_add p f g := by
    ext u
    change Polynomial.aeval (-Polynomial.X : R[X]) p • (f u + g u) =
      Polynomial.aeval (-Polynomial.X : R[X]) p • f u +
        Polynomial.aeval (-Polynomial.X : R[X]) p • g u
    exact smul_add _ (f u) (g u)
  add_smul p q f := by
    ext u
    change Polynomial.aeval (-Polynomial.X : R[X]) (p + q) • f u =
      Polynomial.aeval (-Polynomial.X : R[X]) p • f u +
        Polynomial.aeval (-Polynomial.X : R[X]) q • f u
    rw [map_add, add_smul]
  zero_smul f := by
    ext u; change Polynomial.aeval (-Polynomial.X : R[X]) (0 : R[X]) • f u = 0; simp

/-- Pointwise evaluation of polynomial scalar multiplication on `Chom R M N`. -/
@[simp, grind =] theorem smul_poly_apply (p : R[X]) (f : Chom R M N) (u : M) :
    (p • f) u = Polynomial.aeval (-Polynomial.X : R[X]) p • f u := by rfl

/-- Compatibility of `R`- and `R[X]`-actions on `Chom R M N`. -/
instance instIsScalarTower : IsScalarTower R R[X] (Chom R M N) where
  smul_assoc r p f := by
    ext u; simp

/-- On `Chom R M N`, the translation operator `partialOp` sends `f` to `u ↦ (-X) • f u`. -/
theorem partialOp_apply_apply (f : Chom R M N) (u : M) :
    partialOp R (Chom R M N) f u = (-Polynomial.X : R[X]) • f u := by
  rw [partialOp_apply, smul_poly_apply, Polynomial.aeval_X]

end Basic

section EvalLinear
variable (R M N : Type*) [CommRing R]
  [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]
  [AddCommGroup N] [Module R N] [Module R[X] N] [IsScalarTower R R[X] N]

/-- Evaluation at a fixed `v : M` as an `R`-linear map `Chom R M N →ₗ[R] (R[X] ⊗[R] N)`. -/
noncomputable def evalLinear (v : M) : Chom R M N →ₗ[R] (R[X] ⊗[R] N) :=
  { toFun := fun f ↦ f v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Definitional unfolding of `LieConformal.Chom.evalLinear`. -/
theorem evalLinear_def (v : M) : evalLinear R M N v =
    { toFun := fun f ↦ f v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := by rfl

/-- Evaluation of `LieConformal.Chom.evalLinear` on `f : Chom R M N`. -/
@[simp, grind =] theorem evalLinear_apply (v : M) (f : Chom R M N) :
    evalLinear R M N v f = f v := by rfl

end EvalLinear
end Chom

section ChomUniversal
variable (R M N : Type*) [CommRing R]
  [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]
  [AddCommGroup N] [Module R N] [Module R[X] N] [IsScalarTower R R[X] N]

/-- Canonical `R`-bilinear evaluation map `Chom R M N →ₗ[R] M →ₗ[R] (R[X] ⊗[R] N)`. -/
noncomputable def chomEval : Chom R M N →ₗ[R] M →ₗ[R] (R[X] ⊗[R] N) :=
  { toFun := fun f ↦ f.toLinearMap, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Definitional unfolding of `LieConformal.chomEval`. -/
theorem chomEval_def : chomEval R M N =
    { toFun := fun f ↦ f.toLinearMap, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl } := by rfl

/-- Evaluation of `LieConformal.chomEval` on `f : Chom R M N` and `u : M`. -/
@[simp, grind =] theorem chomEval_apply (f : Chom R M N) (u : M) :
    chomEval R M N f u = f u := by rfl

/-- The canonical evaluation `chomEval R M N` is conformally sesquilinear. -/
theorem isConformalSesquilinear_chomEval : IsConformalSesquilinear (chomEval R M N) :=
  ⟨fun f u ↦ Chom.partialOp_apply_apply f u, fun f u ↦ f.map_partial u⟩

end ChomUniversal

section DualAndEnd
variable (R M : Type*) [CommRing R]
  [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

/-- The conformal dual `M^{*c} = Chom(M, R)` of an `R[∂]`-module `M`, where `R` carries the
canonical trivial `R[∂]`-module structure `Module.AEval' (0 : Module.End R R)` with `∂ = 0`. -/
abbrev ConformalDual : Type _ := Chom R M (Module.AEval' (0 : Module.End R R))

/-- The conformal endomorphism space `Cend(M) = Chom(M, M)` of an `R[∂]`-module `M`. -/
abbrev Cend : Type _ := Chom R M M

/-- `polyTensorPartial` vanishes on `R[X] ⊗[R] Module.AEval' (0 : Module.End R R)`. -/
@[simp] theorem polyTensorPartial_aeval'_zero
    (z : R[X] ⊗[R] Module.AEval' (0 : Module.End R R)) :
    polyTensorPartial R (Module.AEval' (0 : Module.End R R)) z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => rw [polyTensorPartial_tmul, partialOp_aeval'_zero, TensorProduct.tmul_zero]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

/-- Canonical `R`-linear equivalence `(R[X] ⊗[R] Module.AEval' (0 : End_R R)) ≃ₗ[R] R[X]`. -/
noncomputable def trivialTensorEquivPoly :
    (R[X] ⊗[R] Module.AEval' (0 : Module.End R R)) ≃ₗ[R] R[X] :=
  (TensorProduct.congr (LinearEquiv.refl R R[X])
    (Module.AEval'.of (0 : Module.End R R)).symm).trans (TensorProduct.rid R R[X])

/-- Definitional unfolding of `LieConformal.trivialTensorEquivPoly`. -/
theorem trivialTensorEquivPoly_def : trivialTensorEquivPoly R =
    (TensorProduct.congr (LinearEquiv.refl R R[X])
      (Module.AEval'.of (0 : Module.End R R)).symm).trans (TensorProduct.rid R R[X]) := by rfl

/-- Evaluation of `LieConformal.trivialTensorEquivPoly` on a pure tensor. -/
@[simp, grind =] theorem trivialTensorEquivPoly_tmul (p : R[X])
    (m : Module.AEval' (0 : Module.End R R)) :
    trivialTensorEquivPoly R (p ⊗ₜ[R] m) =
      ((Module.AEval'.of (0 : Module.End R R)).symm m) • p := by rfl

/-- Evaluation of `(LieConformal.trivialTensorEquivPoly R).symm` on `p : R[X]`. -/
@[simp, grind =] theorem trivialTensorEquivPoly_symm_apply (p : R[X]) :
    (trivialTensorEquivPoly R).symm p =
      p ⊗ₜ[R] Module.AEval'.of (0 : Module.End R R) 1 := by rfl

/-- `trivialTensorEquivPoly R` intertwines `R[X]`-scalar multiplication with polynomial
product. -/
theorem trivialTensorEquivPoly_smul_poly (q : R[X])
    (z : R[X] ⊗[R] Module.AEval' (0 : Module.End R R)) :
    trivialTensorEquivPoly R (q • z) = q * trivialTensorEquivPoly R z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ =>
    simp only [TensorProduct.smul_tmul', smul_eq_mul, trivialTensorEquivPoly_tmul,
      Algebra.smul_def]; ring
  | add _ _ h₁ h₂ => simp [smul_add, map_add, mul_add, h₁, h₂]

/-- Polynomial-valued evaluation `ConformalDual R M →ₗ[R] M →ₗ[R] R[X]` induced by `rid`. -/
noncomputable def dualEval : ConformalDual R M →ₗ[R] M →ₗ[R] R[X] where
  toFun φ := (trivialTensorEquivPoly R).toLinearMap.comp φ.toLinearMap
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Definitional unfolding of `LieConformal.dualEval`. -/
theorem dualEval_def : dualEval R M =
    { toFun := fun φ ↦ (trivialTensorEquivPoly R).toLinearMap.comp φ.toLinearMap
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp } := by rfl

/-- Evaluation of `LieConformal.dualEval` on `φ : ConformalDual R M` and `u : M`. -/
@[simp, grind =] theorem dualEval_apply (φ : ConformalDual R M) (u : M) :
    dualEval R M φ u = trivialTensorEquivPoly R (φ u) := by rfl

/-- Right `∂`-equivariance of `LieConformal.dualEval`. -/
theorem dualEval_partial_right (φ : ConformalDual R M) (u : M) :
    dualEval R M φ (partialOp R M u) = Polynomial.X * dualEval R M φ u := by
  rw [dualEval_apply, φ.map_partial, polyTensorPartial_aeval'_zero, zero_add,
    trivialTensorEquivPoly_smul_poly, dualEval_apply]

/-- Left `∂`-equivariance of `LieConformal.dualEval`. -/
theorem dualEval_partial_left (φ : ConformalDual R M) (u : M) :
    dualEval R M (partialOp R (ConformalDual R M) φ) u =
      -Polynomial.X * dualEval R M φ u := by
  rw [dualEval_apply, Chom.partialOp_apply_apply, trivialTensorEquivPoly_smul_poly,
    dualEval_apply]

/-- Injectivity of `LieConformal.dualEval`. -/
theorem dualEval_injective : Function.Injective (dualEval R M) := fun _ _ h ↦
  Chom.ext fun u ↦ (trivialTensorEquivPoly R).injective (LinearMap.congr_fun h u)

/-- Canonical `R`-linear equivalence `ConformalDual R M ≃ₗ[R] (M →ₗ[R[X]] R[X])`. -/
noncomputable def conformalDualEquivLinear : ConformalDual R M ≃ₗ[R] (M →ₗ[R[X]] R[X]) where
  toFun φ :=
    { toFun := dualEval R M φ
      map_add' := map_add (dualEval R M φ)
      map_smul' := fun q u ↦ by
        induction q using Polynomial.induction_on with
        | C r => simp [Polynomial.C_eq_algebraMap, algebraMap_smul, Algebra.smul_def]
        | add _ _ h₁ h₂ => simp only [RingHom.id_apply, add_smul, map_add, h₁, h₂]
        | monomial _ _ ih =>
          simp only [RingHom.id_apply] at ih ⊢
          rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X, mul_smul, ← partialOp_apply,
            dualEval_partial_right, ih, smul_eq_mul, smul_eq_mul]; ring }
  invFun g :=
    { toLinearMap := (trivialTensorEquivPoly R).symm.toLinearMap.comp (g.restrictScalars R)
      map_partial' := fun u ↦ by
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          LinearEquiv.coe_toLinearMap, polyTensorPartial_aeval'_zero, zero_add, partialOp_apply,
          g.map_smul, smul_eq_mul]
        exact (trivialTensorEquivPoly R).injective (by
          rw [trivialTensorEquivPoly_smul_poly, LinearEquiv.apply_symm_apply,
            LinearEquiv.apply_symm_apply]) }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv φ := by ext u; simp
  right_inv g := by ext u; simp

/-- Definitional characterization of `LieConformal.conformalDualEquivLinear`. -/
theorem conformalDualEquivLinear_def (φ : ConformalDual R M) (u : M) :
    conformalDualEquivLinear R M φ u = dualEval R M φ u := by rfl

/-- Forward evaluation of `LieConformal.conformalDualEquivLinear`. -/
@[simp, grind =] theorem conformalDualEquivLinear_apply (φ : ConformalDual R M) (u : M) :
    conformalDualEquivLinear R M φ u = dualEval R M φ u := by rfl

/-- Inverse evaluation of `LieConformal.conformalDualEquivLinear`. -/
@[simp, grind =] theorem conformalDualEquivLinear_symm_apply (g : M →ₗ[R[X]] R[X]) (u : M) :
    (conformalDualEquivLinear R M).symm g u = (trivialTensorEquivPoly R).symm (g u) := by rfl

end DualAndEnd

/-! ### 2. Bivariate evaluation, trivariate evaluation, and bivariate lifting on `Chom` -/

section TensorCoeffHelpers
variable (R : Type*) [CommRing R]

private noncomputable def polyCoeffAt (Q : Type*) [AddCommGroup Q] [Module R Q] (n : ℕ) :
    (R[X] ⊗[R] Q) →ₗ[R] Q :=
  TensorProduct.lift
    { toFun := fun p ↦ p.coeff n • LinearMap.id
      map_add' := fun _ _ ↦ by ext; simp [add_smul]
      map_smul' := fun _ _ ↦ by ext; simp [smul_smul] }

@[simp] private lemma polyCoeffAt_tmul {Q : Type*} [AddCommGroup Q] [Module R Q] (n : ℕ)
    (p : R[X]) (q : Q) : polyCoeffAt R Q n (p ⊗ₜ[R] q) = p.coeff n • q := by rfl

private lemma polyCoeffAt_map_right {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [Module R Q₁]
    [AddCommGroup Q₂] [Module R Q₂] (n : ℕ) (L : Q₁ →ₗ[R] Q₂) (z : R[X] ⊗[R] Q₁) :
    polyCoeffAt R Q₂ n (TensorProduct.map LinearMap.id L z) = L (polyCoeffAt R Q₁ n z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

private lemma exists_polyTensor_sum {Q : Type*} [AddCommGroup Q] [Module R Q] (z : R[X] ⊗[R] Q) :
    ∃ B : ℕ, ∀ B' : ℕ, B ≤ B' →
      z = ∑ n ∈ Finset.range B', (Polynomial.X ^ n : R[X]) ⊗ₜ[R] polyCoeffAt R Q n z := by
  induction z using TensorProduct.inductionOn with
  | tmul p q =>
    refine ⟨p.natDegree + 1, fun B' hB' ↦ ?_⟩
    have hp : p = ∑ n ∈ Finset.range B', Polynomial.C (p.coeff n) * Polynomial.X ^ n :=
      Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hB')
    conv_lhs => rw [hp]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul, TensorProduct.smul_tmul, polyCoeffAt_tmul]
  | add x y hx hy =>
    obtain ⟨Bx, hBx⟩ := hx
    obtain ⟨By, hBy⟩ := hy
    refine ⟨max Bx By, fun B' hB' ↦ ?_⟩
    conv_lhs =>
      rw [hBx B' (le_trans (le_max_left _ _) hB'), hBy B' (le_trans (le_max_right _ _) hB')]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [map_add, TensorProduct.tmul_add]

private lemma polyTensor_ext_coeff {Q : Type*} [AddCommGroup Q] [Module R Q] {z₁ z₂ : R[X] ⊗[R] Q}
    (h : ∀ n : ℕ, polyCoeffAt R Q n z₁ = polyCoeffAt R Q n z₂) : z₁ = z₂ := by
  rw [← sub_eq_zero]
  obtain ⟨B, hB⟩ := exists_polyTensor_sum R (z₁ - z₂)
  rw [hB B le_rfl]
  exact Finset.sum_eq_zero fun n _ ↦ by rw [map_sub, h n, sub_self, TensorProduct.tmul_zero]

private noncomputable def mvTwoEquivTensor : MvPolynomial (Fin 2) R ≃ₐ[R] (R[X] ⊗[R] R[X]) :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun i : Fin 2 ↦
      if i = 0 then Polynomial.X ⊗ₜ[R] (1 : R[X]) else (1 : R[X]) ⊗ₜ[R] Polynomial.X))
    (Algebra.TensorProduct.productMap (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)))
      (Polynomial.aeval (MvPolynomial.X (1 : Fin 2))))
    (Algebra.TensorProduct.ext (Polynomial.algHom_ext (by simp))
      (Polynomial.algHom_ext (by simp)))
    (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp)

private noncomputable def bivarSplit (P : Type*) [AddCommGroup P] [Module R P] :
    (MvPolynomial (Fin 2) R ⊗[R] P) ≃ₗ[R] (R[X] ⊗[R] (R[X] ⊗[R] P)) :=
  (TensorProduct.congr (mvTwoEquivTensor R).toLinearEquiv (LinearEquiv.refl R P)).trans
    (TensorProduct.assoc R R[X] R[X] P)

private lemma bivarSplit_symm_tmul_tmul {P : Type*} [AddCommGroup P] [Module R P]
    (p q : R[X]) (y : P) :
    (bivarSplit R P).symm (p ⊗ₜ[R] (q ⊗ₜ[R] y)) =
      (p.toMvPolynomial (0 : Fin 2) * q.toMvPolynomial (1 : Fin 2)) ⊗ₜ[R] y := by
  simp only [bivarSplit, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    TensorProduct.assoc_symm_tmul, TensorProduct.congr_symm, LinearEquiv.refl_symm,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  change Algebra.TensorProduct.productMap (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)))
      (Polynomial.aeval (MvPolynomial.X (1 : Fin 2))) (p ⊗ₜ[R] q) ⊗ₜ[R] y = _
  rw [Algebra.TensorProduct.productMap_apply_tmul]; rfl

private lemma bivarSplit_symm_tmul {P : Type*} [AddCommGroup P] [Module R P]
    [Module R[X] P] [IsScalarTower R R[X] P] (p : R[X]) (z : R[X] ⊗[R] P) :
    (bivarSplit R P).symm (p ⊗ₜ[R] z) = p.toMvPolynomial (0 : Fin 2) • embedSnd R P z := by
  induction z using TensorProduct.inductionOn with
  | tmul q y =>
    rw [bivarSplit_symm_tmul_tmul, embedSnd_tmul, TensorProduct.smul_tmul', smul_eq_mul]
  | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, smul_add, h₁, h₂]

private lemma bivarSplit_tensorPartial {P : Type*} [AddCommGroup P] [Module R P]
    [Module R[X] P] [IsScalarTower R R[X] P] (w : MvPolynomial (Fin 2) R ⊗[R] P) :
    bivarSplit R P (tensorPartial R (Fin 2) P w) =
      TensorProduct.map LinearMap.id (polyTensorPartial R P) (bivarSplit R P w) := by
  apply (bivarSplit R P).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  obtain ⟨z, rfl⟩ := (bivarSplit R P).symm.surjective w
  rw [LinearEquiv.apply_symm_apply]
  induction z using TensorProduct.inductionOn with
  | tmul p u =>
    induction u using TensorProduct.inductionOn with
    | tmul q y =>
      rw [bivarSplit_symm_tmul_tmul, tensorPartial_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply, polyTensorPartial_tmul, bivarSplit_symm_tmul_tmul]
    | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

private lemma bivarSplit_smul_X_one {P : Type*} [AddCommGroup P] [Module R P]
    (w : MvPolynomial (Fin 2) R ⊗[R] P) :
    bivarSplit R P ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) • w) =
      TensorProduct.map LinearMap.id
        (Algebra.lsmul R R (R[X] ⊗[R] P) (Polynomial.X : R[X]))
        (bivarSplit R P w) := by
  apply (bivarSplit R P).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  obtain ⟨z, rfl⟩ := (bivarSplit R P).symm.surjective w
  rw [LinearEquiv.apply_symm_apply]
  induction z using TensorProduct.inductionOn with
  | tmul p u =>
    induction u using TensorProduct.inductionOn with
    | tmul q y =>
      rw [bivarSplit_symm_tmul_tmul, TensorProduct.smul_tmul', smul_eq_mul,
        TensorProduct.map_tmul, LinearMap.id_apply, Algebra.lsmul_apply, TensorProduct.smul_tmul',
        smul_eq_mul, bivarSplit_symm_tmul_tmul]
      congr 1
      rw [map_mul, Polynomial.toMvPolynomial_X]; ring
    | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, smul_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp [map_add, smul_add, h₁, h₂]

private noncomputable def mvThreeSplit :
    MvPolynomial (Fin 3) R ≃ₐ[R] (MvPolynomial (Fin 2) R ⊗[R] R[X]) :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun i : Fin 3 ↦
      if h : i.1 < 2 then MvPolynomial.X (⟨i.1, h⟩ : Fin 2) ⊗ₜ[R] (1 : R[X])
      else (1 : MvPolynomial (Fin 2) R) ⊗ₜ[R] Polynomial.X))
    (Algebra.TensorProduct.productMap (MvPolynomial.rename Fin.castSucc)
      (Polynomial.aeval (MvPolynomial.X (2 : Fin 3))))
    (Algebra.TensorProduct.ext (MvPolynomial.algHom_ext fun j ↦ by fin_cases j <;> simp)
      (Polynomial.algHom_ext (by simp)))
    (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp)

private noncomputable def trivarSplit (P : Type*) [AddCommGroup P] [Module R P] :
    (MvPolynomial (Fin 3) R ⊗[R] P) ≃ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] (R[X] ⊗[R] P)) :=
  (TensorProduct.congr (mvThreeSplit R).toLinearEquiv (LinearEquiv.refl R P)).trans
    (TensorProduct.assoc R (MvPolynomial (Fin 2) R) R[X] P)

private lemma trivarSplit_symm_tmul {P : Type*} [AddCommGroup P] [Module R P]
    [Module R[X] P] [IsScalarTower R R[X] P] (q : MvPolynomial (Fin 2) R) (z : R[X] ⊗[R] P) :
    (trivarSplit R P).symm (q ⊗ₜ[R] z) = MvPolynomial.rename Fin.castSucc q •
      evalSubstPoly R P (Polynomial.aeval (MvPolynomial.X (some (2 : Fin 3)))) z := by
  induction z using TensorProduct.inductionOn with
  | tmul r y =>
    simp only [trivarSplit, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      TensorProduct.assoc_symm_tmul, TensorProduct.congr_symm, LinearEquiv.refl_symm,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, evalSubstPoly_tmul, actPoly_aeval_some,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change Algebra.TensorProduct.productMap (MvPolynomial.rename Fin.castSucc)
        (Polynomial.aeval (MvPolynomial.X (2 : Fin 3))) (q ⊗ₜ[R] r) ⊗ₜ[R] y = _
    rw [Algebra.TensorProduct.productMap_apply_tmul]; rfl
  | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, smul_add, h₁, h₂]

private lemma bivarSplit_map_right {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [Module R Q₁]
    [AddCommGroup Q₂] [Module R Q₂] (L : Q₁ →ₗ[R] Q₂) (w : MvPolynomial (Fin 2) R ⊗[R] Q₁) :
    bivarSplit R Q₂ (TensorProduct.map LinearMap.id L w) =
      TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id L) (bivarSplit R Q₁ w) := by
  induction w using TensorProduct.inductionOn with
  | tmul q u =>
    simp only [bivarSplit, LinearEquiv.trans_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    suffices ∀ t : R[X] ⊗[R] R[X],
        (TensorProduct.assoc R R[X] R[X] Q₂) (t ⊗ₜ[R] L u) =
          (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id L))
            ((TensorProduct.assoc R R[X] R[X] Q₁) (t ⊗ₜ[R] u)) from this _
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add _ _ h₁ h₂ => rw [TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add,
        map_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

end TensorCoeffHelpers

section EvalBivarAndLift
variable (R M P : Type*) [CommRing R]
  [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]
  [AddCommGroup P] [Module R P] [Module R[X] P] [IsScalarTower R R[X] P]

private noncomputable def evalBivarAux (p : R[X]) :
    Chom R M P →ₗ[R] M →ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] P) where
  toFun h :=
    (Algebra.lsmul R R (MvPolynomial (Fin 2) R ⊗[R] P)
      (p.toMvPolynomial (0 : Fin 2))).comp ((embedSnd R P).comp h.toLinearMap)
  map_add' _ _ := by ext; simp [smul_add]
  map_smul' r h := by
    ext v; simp only [LinearMap.comp_apply, Algebra.lsmul_coe, Chom.smul_orig_apply,
      Chom.toLinearMap_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- Canonical bivariate evaluation `(R[X] ⊗[R] Chom R M P) →ₗ[R] M →ₗ[R] (R[λ, μ] ⊗[R] P)`
placing the outer `R[X]` at `X 0` (`λ`) and the `Chom` parameter at `X 1` (`μ`). -/
noncomputable def evalBivar :
    (R[X] ⊗[R] Chom R M P) →ₗ[R] M →ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] P) :=
  TensorProduct.lift
    { toFun := evalBivarAux R M P
      map_add' := fun _ _ ↦ by ext h v; simp [evalBivarAux]
      map_smul' := fun r p ↦ by ext h v; simp [evalBivarAux, Algebra.smul_def] }

/-- Definitional unfolding of `LieConformal.evalBivar`. -/
theorem evalBivar_def (Φ : R[X] ⊗[R] Chom R M P) :
    evalBivar R M P Φ = (evalBivar R M P).toFun Φ := by rfl

/-- Evaluation of `LieConformal.evalBivar` on a pure tensor `(p ⊗ₜ[R] h)` and `v : M`. -/
@[simp, grind =] theorem evalBivar_tmul (p : R[X]) (h : Chom R M P) (v : M) :
    evalBivar R M P (p ⊗ₜ[R] h) v = p.toMvPolynomial (0 : Fin 2) • embedSnd R P (h v) := by rfl

private lemma evalBivar_eq_bivarSplit_symm (Φ : R[X] ⊗[R] Chom R M P) (v : M) :
    evalBivar R M P Φ v =
      (bivarSplit R P).symm (TensorProduct.map LinearMap.id (Chom.evalLinear R M P v) Φ) := by
  induction Φ using TensorProduct.inductionOn with
  | tmul p h =>
    rw [evalBivar_tmul, TensorProduct.map_tmul, LinearMap.id_apply, Chom.evalLinear_apply,
      bivarSplit_symm_tmul]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

/-- `evalBivar R M P` is unconditionally injective over any commutative ring `R`. -/
theorem evalBivar_injective : Function.Injective (evalBivar R M P) := fun Φ₁ Φ₂ h ↦ by
  refine polyTensor_ext_coeff R fun n ↦ Chom.ext fun v ↦ ?_
  have hv := LinearMap.congr_fun h v
  rw [evalBivar_eq_bivarSplit_symm, evalBivar_eq_bivarSplit_symm,
    LinearEquiv.eq_symm_apply, LinearEquiv.apply_symm_apply] at hv
  have hn := congrArg (polyCoeffAt R (R[X] ⊗[R] P) n) hv
  rwa [polyCoeffAt_map_right, polyCoeffAt_map_right, Chom.evalLinear_apply,
    Chom.evalLinear_apply] at hn

/-- `LieConformal.evalBivar` intertwines left `R[X]`-scalar multiplication with `X 0`. -/
theorem evalBivar_smul_poly (q : R[X]) (Φ : R[X] ⊗[R] Chom R M P) (v : M) :
    evalBivar R M P (q • Φ) v = q.toMvPolynomial (0 : Fin 2) • evalBivar R M P Φ v := by
  induction Φ using TensorProduct.inductionOn with
  | tmul p h =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, evalBivar_tmul, evalBivar_tmul, map_mul, mul_smul]
  | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]

/-- `LieConformal.evalBivar` sends `1 ⊗ ∂` on `R[X] ⊗[R] Chom R M P` to `-X 1 • -`. -/
theorem evalBivar_polyTensorPartial (Φ : R[X] ⊗[R] Chom R M P) (v : M) :
    evalBivar R M P (polyTensorPartial R (Chom R M P) Φ) v =
      (-MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) • evalBivar R M P Φ v := by
  induction Φ using TensorProduct.inductionOn with
  | tmul p h =>
    rw [polyTensorPartial_tmul, evalBivar_tmul, evalBivar_tmul, Chom.partialOp_apply_apply]
    induction h v using TensorProduct.inductionOn with
    | tmul r y =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, embedSnd_tmul, map_mul, map_neg,
        Polynomial.toMvPolynomial_X]; congr 1; ring
    | add x₁ x₂ h₁ h₂ =>
      simp only [smul_add, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
  | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]

/-- `LieConformal.evalBivar` intertwines `flipLambda` on `Chom R M P` with `(X 1 - X 0, X 1)`. -/
theorem evalBivar_flipLambda (Φ : R[X] ⊗[R] Chom R M P) (v : M) :
    evalBivar R M P (flipLambda R (Chom R M P) Φ) v =
      TensorProduct.map (MvPolynomial.aeval (fun i : Fin 2 ↦
        if i = 0 then MvPolynomial.X (1 : Fin 2) - MvPolynomial.X (0 : Fin 2)
        else MvPolynomial.X (1 : Fin 2))).toLinearMap LinearMap.id (evalBivar R M P Φ v) := by
  let α : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
    MvPolynomial.aeval (fun i : Fin 2 ↦
      if i = 0 then MvPolynomial.X (1 : Fin 2) - MvPolynomial.X (0 : Fin 2)
      else MvPolynomial.X (1 : Fin 2))
  have hsmul (Q : MvPolynomial (Fin 2) R) (w : MvPolynomial (Fin 2) R ⊗[R] P) :
      TensorProduct.map α.toLinearMap LinearMap.id (Q • w) =
        α Q • TensorProduct.map α.toLinearMap LinearMap.id w := by
    induction w using TensorProduct.inductionOn with
    | tmul _ _ => simp [TensorProduct.smul_tmul', smul_eq_mul]
    | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
  induction Φ using TensorProduct.inductionOn with
  | tmul p h =>
    induction p using Polynomial.induction_on with
    | C r =>
      rw [Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul',
        map_smul, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
        flipLambda_one_tmul, evalBivar_tmul, map_one, one_smul, map_smul]
      congr 1
      induction h v using TensorProduct.inductionOn with
      | tmul q y =>
        rw [embedSnd_tmul, TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply]
        congr 1
        have hcomp : α.comp (Polynomial.aeval (MvPolynomial.X (1 : Fin 2))) =
            Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) := by
          apply Polynomial.algHom_ext
          rw [AlgHom.comp_apply, Polynomial.aeval_X]
          exact MvPolynomial.aeval_X _ (1 : Fin 2)
        exact (AlgHom.congr_fun hcomp q).symm
      | add x₁ x₂ h₁ h₂ =>
        rw [map_add (embedSnd R P), map_add (TensorProduct.map _ _), ← h₁, ← h₂]
    | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, h₁, h₂]
    | monomial m r ih =>
      rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X, ← smul_eq_mul,
        ← TensorProduct.smul_tmul', flipLambda_smul_X, map_sub, LinearMap.sub_apply,
        evalBivar_smul_poly, evalBivar_polyTensorPartial, evalBivar_smul_poly,
        Polynomial.toMvPolynomial_X, map_neg, Polynomial.toMvPolynomial_X, hsmul, ih]
      simp only [α, MvPolynomial.aeval_X, ↓reduceIte, sub_smul, neg_smul]; abel
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

/-- Canonical trivariate evaluation `(MvPolynomial (Fin 2) R ⊗[R] Chom R M P) →ₗ[R]
M →ₗ[R] (MvPolynomial (Fin 3) R ⊗[R] P)` placing the outer two variables at `X 0, X 1` and the
`Chom` parameter at `X 2`. -/
noncomputable def evalTrivar :
    (MvPolynomial (Fin 2) R ⊗[R] Chom R M P) →ₗ[R] M →ₗ[R] (MvPolynomial (Fin 3) R ⊗[R] P) where
  toFun Ψ :=
    { toFun := fun v ↦
        (trivarSplit R P).symm (TensorProduct.map LinearMap.id (Chom.evalLinear R M P v) Ψ)
      map_add' := fun v₁ v₂ ↦ by
        rw [← map_add]; congr 1
        induction Ψ using TensorProduct.inductionOn with
        | tmul q h => simp [TensorProduct.tmul_add]
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, ← map_smul]; congr 1
        induction Ψ using TensorProduct.inductionOn with
        | tmul q h => simp [TensorProduct.tmul_smul]
        | add _ _ h₁ h₂ => simp [map_add, smul_add, h₁, h₂] }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Definitional unfolding of `LieConformal.evalTrivar`. -/
theorem evalTrivar_def (Ψ : MvPolynomial (Fin 2) R ⊗[R] Chom R M P) :
    evalTrivar R M P Ψ = (evalTrivar R M P).toFun Ψ := by rfl

/-- Evaluation of `LieConformal.evalTrivar` on a pure tensor `(q ⊗ₜ[R] h)` and `v : M`. -/
@[simp, grind =] theorem evalTrivar_tmul (q : MvPolynomial (Fin 2) R) (h : Chom R M P) (v : M) :
    evalTrivar R M P (q ⊗ₜ[R] h) v = MvPolynomial.rename Fin.castSucc q •
      evalSubstPoly R P (Polynomial.aeval (MvPolynomial.X (some (2 : Fin 3)))) (h v) :=
  trivarSplit_symm_tmul R q (h v)

/-- `evalTrivar R M P` is unconditionally injective over any commutative ring `R`. -/
theorem evalTrivar_injective : Function.Injective (evalTrivar R M P) := fun Ψ₁ Ψ₂ h ↦ by
  apply (bivarSplit R (Chom R M P)).injective
  refine polyTensor_ext_coeff R fun i ↦ polyTensor_ext_coeff R fun j ↦ Chom.ext fun v ↦ ?_
  have hv := LinearMap.congr_fun h v
  change (trivarSplit R P).symm _ = (trivarSplit R P).symm _ at hv
  rw [LinearEquiv.eq_symm_apply, LinearEquiv.apply_symm_apply] at hv
  have hb := congrArg (bivarSplit R (R[X] ⊗[R] P)) hv
  rw [bivarSplit_map_right, bivarSplit_map_right] at hb
  have hij := congrArg (polyCoeffAt R (R[X] ⊗[R] P) j ∘ polyCoeffAt R _ i) hb
  simpa only [Function.comp_apply, polyCoeffAt_map_right, Chom.evalLinear_apply] using hij

private noncomputable def liftBivarChomCoeff
    (Hb : M →ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] P))
    (hHb : ∀ v : M, Hb (partialOp R M v) =
      tensorPartial R (Fin 2) P (Hb v) +
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) • Hb v) (n : ℕ) : Chom R M P :=
  let H : M →ₗ[R] (R[X] ⊗[R] (R[X] ⊗[R] P)) := (bivarSplit R P).toLinearMap.comp Hb
  let Dμ : Module.End R (R[X] ⊗[R] P) :=
    polyTensorPartial R P + Algebra.lsmul R R (R[X] ⊗[R] P) (Polynomial.X : R[X])
  have hmap_add (z : R[X] ⊗[R] (R[X] ⊗[R] P)) :
      TensorProduct.map LinearMap.id Dμ z =
        TensorProduct.map LinearMap.id (polyTensorPartial R P) z +
          TensorProduct.map LinearMap.id
            (Algebra.lsmul R R (R[X] ⊗[R] P) (Polynomial.X : R[X])) z := by
    induction z using TensorProduct.inductionOn with
    | tmul p u => simp [Dμ, TensorProduct.tmul_add]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
  have hH (v : M) : H (partialOp R M v) = TensorProduct.map LinearMap.id Dμ (H v) := by
    change bivarSplit R P (Hb (partialOp R M v)) = _
    rw [hHb v, map_add, bivarSplit_tensorPartial, bivarSplit_smul_X_one, hmap_add]; rfl
  { toLinearMap := (polyCoeffAt R (R[X] ⊗[R] P) n).comp H
    map_partial' := fun v ↦ by
      simp only [LinearMap.comp_apply, hH v, polyCoeffAt_map_right, Dμ, LinearMap.add_apply,
        Algebra.lsmul_coe] }

/-- Lift a bivariate `R`-linear map `Hb : M →ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] P)` satisfying
right `∂`-equivariance in `X 1` to `R[X] ⊗[R] Chom R M P` when `[Module.Finite R[X] M]`. -/
noncomputable def liftBivarChom [Module.Finite R[X] M]
    (Hb : M →ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] P))
    (hHb : ∀ v : M, Hb (partialOp R M v) =
      tensorPartial R (Fin 2) P (Hb v) +
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) • Hb v) :
    R[X] ⊗[R] Chom R M P :=
  let H : M →ₗ[R] (R[X] ⊗[R] (R[X] ⊗[R] P)) := (bivarSplit R P).toLinearMap.comp Hb
  let S : Finset M := (Module.Finite.fg_top (R := R[X]) (M := M)).choose
  let boundOf (v : M) : ℕ := (exists_polyTensor_sum R (H v)).choose
  ∑ n ∈ Finset.range (S.sup boundOf),
    ((Polynomial.X : R[X]) ^ n) ⊗ₜ[R] liftBivarChomCoeff R M P Hb hHb n

/-- Universal characterization of `LieConformal.liftBivarChom`: its bivariate evaluation
`evalBivar` recovers `Hb`. -/
theorem evalBivar_liftBivarChom [Module.Finite R[X] M]
    (Hb : M →ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] P))
    (hHb : ∀ v : M, Hb (partialOp R M v) =
      tensorPartial R (Fin 2) P (Hb v) +
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) • Hb v)
    (v : M) :
    evalBivar R M P (liftBivarChom R M P Hb hHb) v = Hb v := by
  let H : M →ₗ[R] (R[X] ⊗[R] (R[X] ⊗[R] P)) := (bivarSplit R P).toLinearMap.comp Hb
  let hn (n : ℕ) : Chom R M P := liftBivarChomCoeff R M P Hb hHb n
  let hfg := Module.Finite.fg_top (R := R[X]) (M := M)
  let S : Finset M := hfg.choose
  have hS : Submodule.span R[X] (S : Set M) = ⊤ := hfg.choose_spec
  let boundOf (u : M) : ℕ := (exists_polyTensor_sum R (H u)).choose
  have hbound (u : M) : ∀ B' : ℕ, boundOf u ≤ B' →
      H u = ∑ n ∈ Finset.range B',
        ((Polynomial.X : R[X]) ^ n) ⊗ₜ[R] polyCoeffAt R (R[X] ⊗[R] P) n (H u) :=
    (exists_polyTensor_sum R (H u)).choose_spec
  let B : ℕ := S.sup boundOf
  have hzero_above (u : M) (n : ℕ) (hn_ge : boundOf u ≤ n) : hn n u = 0 := by
    change polyCoeffAt R (R[X] ⊗[R] P) n (H u) = 0
    conv_lhs => rw [hbound u (boundOf u) le_rfl]
    rw [map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [polyCoeffAt_tmul, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega), zero_smul]
  have hvanish (n : ℕ) (hnB : B ≤ n) (u : M) : hn n u = 0 := by
    let Kn : Submodule R[X] M :=
      { carrier := {w : M | hn n w = 0}
        zero_mem' := map_zero (hn n)
        add_mem' := fun {w₁ w₂} hw₁ hw₂ ↦ by
          change hn n (w₁ + w₂) = 0; rw [map_add, hw₁, hw₂, add_zero]
        smul_mem' := fun q {w} hw ↦ by
          change hn n (q • w) = 0; rw [(hn n).map_smul_poly, hw, map_zero] }
    have hSKn : (S : Set M) ⊆ Kn := fun s hs ↦
      hzero_above s n (le_trans (Finset.le_sup (f := boundOf) hs) hnB)
    have htop : (⊤ : Submodule R[X] M) ≤ Kn := hS ▸ Submodule.span_le.mpr hSKn
    exact htop Submodule.mem_top
  apply (bivarSplit R P).injective
  rw [evalBivar_eq_bivarSplit_symm, LinearEquiv.apply_symm_apply]
  have hdef : liftBivarChom R M P Hb hHb =
      ∑ n ∈ Finset.range B, ((Polynomial.X : R[X]) ^ n) ⊗ₜ[R] hn n := rfl
  rw [hdef, map_sum]
  have hsub : Finset.range B ⊆ Finset.range (max B (boundOf v)) :=
    Finset.range_mono (le_max_left _ _)
  have hsum : ∑ n ∈ Finset.range B,
      TensorProduct.map LinearMap.id (Chom.evalLinear R M P v)
        (((Polynomial.X : R[X]) ^ n) ⊗ₜ[R] hn n) =
      ∑ n ∈ Finset.range (max B (boundOf v)),
        ((Polynomial.X : R[X]) ^ n) ⊗ₜ[R] polyCoeffAt R (R[X] ⊗[R] P) n (H v) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [TensorProduct.map_tmul, LinearMap.id_apply, Chom.evalLinear_apply]; rfl
    · intro n _ hn_not
      rw [Finset.mem_range, not_lt] at hn_not
      change ((Polynomial.X : R[X]) ^ n) ⊗ₜ[R] hn n v = 0
      rw [hvanish n hn_not v, TensorProduct.tmul_zero]
  rw [hsum, ← hbound v (max B (boundOf v)) (le_max_right _ _)]; rfl

end EvalBivarAndLift

section ChomCompPartialBivar
variable (R M : Type*) [CommRing R]
  [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

/-- Bivariate `∂`-equivariance for the composition of two conformal linear maps `f : Chom R N P`
and `g : Chom R M N` along substitutions `a₀ + a₁ = X (some 1)`. -/
theorem chom_comp_partial_bivar {N P : Type*}
    [AddCommGroup N] [Module R N] [Module R[X] N] [IsScalarTower R R[X] N]
    [AddCommGroup P] [Module R P] [Module R[X] P] [IsScalarTower R R[X] P]
    (a₀ a₁ : MvPolynomial (Option (Fin 2)) R)
    (ha : a₀ + a₁ = MvPolynomial.X (some (1 : Fin 2)))
    (f : Chom R N P) (g : Chom R M N) (v : M) :
    applySubstTwo R (Polynomial.aeval a₀) (Polynomial.aeval a₁) f.toLinearMap
        (g (partialOp R M v)) =
      tensorPartial R (Fin 2) P
        (applySubstTwo R (Polynomial.aeval a₀) (Polynomial.aeval a₁) f.toLinearMap (g v)) +
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) •
        applySubstTwo R (Polynomial.aeval a₀) (Polynomial.aeval a₁) f.toLinearMap (g v) := by
  rw [g.map_partial]
  suffices ∀ z : R[X] ⊗[R] N,
      applySubstTwo R (Polynomial.aeval a₀) (Polynomial.aeval a₁) f.toLinearMap
        (polyTensorPartial R N z + (Polynomial.X : R[X]) • z) =
      tensorPartial R (Fin 2) P
        (applySubstTwo R (Polynomial.aeval a₀) (Polynomial.aeval a₁) f.toLinearMap z) +
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) •
        applySubstTwo R (Polynomial.aeval a₀) (Polynomial.aeval a₁) f.toLinearMap z from
    this (g v)
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul p n =>
    rw [map_add, polyTensorPartial_tmul, TensorProduct.smul_tmul', smul_eq_mul,
      applySubstTwo_tmul, applySubstTwo_tmul, applySubstTwo_tmul]
    simp only [Chom.toLinearMap_apply]
    rw [f.map_partial, map_add, evalSubstPoly_partial, evalSubstPoly_smul, Polynomial.aeval_X,
      map_mul, Polynomial.aeval_X, ← actPoly_X_none R (Fin 2) P, ← actPoly_X_none R (Fin 2) P,
      ← actPoly_X_some R (Fin 2) P (1 : Fin 2)]
    set w := evalSubstPoly R P (Polynomial.aeval a₁) (f n)
    have hmul (x y : MvPolynomial (Option (Fin 2)) R) :
        actPoly R (Fin 2) P x (actPoly R (Fin 2) P y w) =
          actPoly R (Fin 2) P (x * y) w := by rw [map_mul, mul_apply_eq_comp]
    rw [map_add, hmul, hmul, ← mul_apply_eq_comp, ← map_mul, hmul,
      ← LinearMap.add_apply, ← map_add, ← LinearMap.add_apply, ← map_add,
      ← LinearMap.add_apply, ← map_add]
    congr 2; rw [← ha]; ring
  | add x y h₁ h₂ =>
    rw [map_add (polyTensorPartial R N), smul_add,
      show polyTensorPartial R N x + polyTensorPartial R N y +
          ((Polynomial.X : R[X]) • x + (Polynomial.X : R[X]) • y) =
        (polyTensorPartial R N x + (Polynomial.X : R[X]) • x) +
          (polyTensorPartial R N y + (Polynomial.X : R[X]) • y) by abel,
      map_add, h₁, h₂, map_add, map_add, smul_add]; abel

end ChomCompPartialBivar

section TrivarPureHelpers
variable (R : Type*) [CommRing R]

/-- Evaluation of `evalTrivar` on an `applySubstTwo` lift of pure polynomial substitutions
`a₁, a₂ : MvPolynomial (Fin 2) R`. -/
theorem evalTrivar_pure_subst {U M P : Type*}
    [AddCommGroup U] [Module R U]
    [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]
    [AddCommGroup P] [Module R P] [Module R[X] P] [IsScalarTower R R[X] P]
    (a₁ a₂ : MvPolynomial (Fin 2) R)
    (F : U →ₗ[R] (R[X] ⊗[R] Chom R M P)) (x : R[X] ⊗[R] U) (v : M) :
    evalTrivar R M P
        (applySubstTwo R (Polynomial.aeval (MvPolynomial.rename some a₁))
          (Polynomial.aeval (MvPolynomial.rename some a₂)) F x) v =
      TensorProduct.lift
        { toFun := fun p ↦
            (Algebra.lsmul R R (MvPolynomial (Fin 3) R ⊗[R] P)
              (Polynomial.aeval (MvPolynomial.rename Fin.castSucc a₁) p)).comp
              ((TensorProduct.map (MvPolynomial.aeval (fun i : Fin 2 ↦
                if i = 0 then MvPolynomial.rename Fin.castSucc a₂
                else MvPolynomial.X (2 : Fin 3))).toLinearMap LinearMap.id).comp
                ((evalBivar R M P).flip v ∘ₗ F))
          map_add' := fun _ _ ↦ by ext; simp
          map_smul' := fun _ _ ↦ by ext; simp [Algebra.smul_def] } x := by
  let β : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R :=
    MvPolynomial.aeval (fun i : Fin 2 ↦
      if i = 0 then MvPolynomial.rename Fin.castSucc a₂ else MvPolynomial.X (2 : Fin 3))
  have ha₁ : Polynomial.aeval (MvPolynomial.rename (R := R) some a₁) =
      (MvPolynomial.rename some).comp (Polynomial.aeval a₁) :=
    Polynomial.algHom_ext (by simp)
  have ha₁_cast : ∀ q : R[X], MvPolynomial.rename Fin.castSucc (Polynomial.aeval a₁ q) =
      Polynomial.aeval (MvPolynomial.rename Fin.castSucc a₁) q := fun q ↦ by
    change ((MvPolynomial.rename Fin.castSucc).comp (Polynomial.aeval a₁)) q = _
    congr 1; exact Polynomial.algHom_ext (by simp)
  have hsmul_triv (Q : MvPolynomial (Fin 2) R) (Ψ : MvPolynomial (Fin 2) R ⊗[R] Chom R M P) :
      evalTrivar R M P (Q • Ψ) v =
        MvPolynomial.rename Fin.castSucc Q • evalTrivar R M P Ψ v := by
    induction Ψ using TensorProduct.inductionOn with
    | tmul r h =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, evalTrivar_tmul, evalTrivar_tmul,
        map_mul, mul_smul]
    | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
  have heval (z : R[X] ⊗[R] Chom R M P) :
      evalTrivar R M P
          (evalSubstPoly R (Chom R M P) (Polynomial.aeval (MvPolynomial.rename some a₂)) z) v =
        TensorProduct.map β.toLinearMap LinearMap.id (evalBivar R M P z v) := by
    induction z using TensorProduct.inductionOn with
    | tmul p h =>
      rw [evalSubstPoly_tmul]
      have hp : Polynomial.aeval (MvPolynomial.rename (R := R) some a₂) p =
          MvPolynomial.rename some (Polynomial.aeval a₂ p) := by
        change (Polynomial.aeval (MvPolynomial.rename some a₂)) p =
          ((MvPolynomial.rename some).comp (Polynomial.aeval a₂)) p
        congr 1; exact Polynomial.algHom_ext (by simp)
      rw [hp, actPoly_rename_some, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        evalTrivar_tmul, evalBivar_tmul]
      have h1 : β (p.toMvPolynomial 0) =
          MvPolynomial.rename Fin.castSucc (Polynomial.aeval a₂ p) := by
        change (β.comp (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)))) p =
          ((MvPolynomial.rename Fin.castSucc).comp (Polynomial.aeval a₂)) p
        congr 1; exact Polynomial.algHom_ext (by simp [β])
      have hsmul_β (Q : MvPolynomial (Fin 2) R) (w : MvPolynomial (Fin 2) R ⊗[R] P) :
          TensorProduct.map β.toLinearMap LinearMap.id (Q • w) =
            β Q • TensorProduct.map β.toLinearMap LinearMap.id w := by
        induction w using TensorProduct.inductionOn with
        | tmul _ _ => simp [TensorProduct.smul_tmul', smul_eq_mul]
        | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
      rw [hsmul_β, h1]
      congr 1
      induction h v using TensorProduct.inductionOn with
      | tmul q y =>
        rw [embedSnd_tmul, TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
          evalSubstPoly_tmul, actPoly_aeval_some, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have h2 : β (q.toMvPolynomial 1) = q.toMvPolynomial (2 : Fin 3) := by
          change (β.comp (Polynomial.aeval (MvPolynomial.X (1 : Fin 2)))) q =
            (Polynomial.aeval (MvPolynomial.X (2 : Fin 3))) q
          congr 1; exact Polynomial.algHom_ext (by simp [β])
        rw [h2]
      | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  induction x using TensorProduct.inductionOn with
  | tmul q u =>
    rw [applySubstTwo_tmul, ha₁, AlgHom.comp_apply, actPoly_rename_some, hsmul_triv,
      ha₁_cast, heval]
    simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      Algebra.lsmul_coe, LinearMap.flip_apply]; rfl
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

/-- Functoriality of `applySubstTwo` under an algebra homomorphism
`β : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R` applied to pure polynomial
substitutions `b₁, b₂ : MvPolynomial (Fin 2) R`. -/
theorem map_alg_pure_subst {M P : Type*}
    [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] [Module R[X] P] [IsScalarTower R R[X] P]
    (β : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R)
    (b₁ b₂ : MvPolynomial (Fin 2) R)
    (f : M →ₗ[R] (R[X] ⊗[R] P)) (z : R[X] ⊗[R] M) :
    TensorProduct.map β.toLinearMap LinearMap.id
        (applySubstTwo R (Polynomial.aeval (MvPolynomial.rename some b₁))
          (Polynomial.aeval (MvPolynomial.rename some b₂)) f z) =
      TensorProduct.lift
        { toFun := fun q ↦
            (Algebra.lsmul R R (MvPolynomial (Fin 3) R ⊗[R] P)
              (Polynomial.aeval (β b₁) q)).comp
              ((evalSubstPoly R P
                (Polynomial.aeval (MvPolynomial.rename some (β b₂)))).comp f)
          map_add' := fun _ _ ↦ by ext; simp
          map_smul' := fun _ _ ↦ by ext; simp [Algebra.smul_def] } z := by
  have hb (b : MvPolynomial (Fin 2) R) (q : R[X]) :
      Polynomial.aeval (MvPolynomial.rename (R := R) some b) q =
        MvPolynomial.rename some (Polynomial.aeval b q) := by
    change _ = ((MvPolynomial.rename some).comp (Polynomial.aeval b)) q
    congr 1; exact Polynomial.algHom_ext (by simp)
  have hb3 (b : MvPolynomial (Fin 3) R) (q : R[X]) :
      Polynomial.aeval (MvPolynomial.rename (R := R) some b) q =
        MvPolynomial.rename some (Polynomial.aeval b q) := by
    change _ = ((MvPolynomial.rename some).comp (Polynomial.aeval b)) q
    congr 1; exact Polynomial.algHom_ext (by simp)
  have hβ (b : MvPolynomial (Fin 2) R) (q : R[X]) :
      β (Polynomial.aeval b q) = Polynomial.aeval (β b) q := by
    change (β.comp (Polynomial.aeval b)) q = _
    congr 1; exact Polynomial.algHom_ext (by simp)
  induction z using TensorProduct.inductionOn with
  | tmul q u =>
    rw [applySubstTwo_tmul, hb b₁ q, actPoly_rename_some, TensorProduct.lift.tmul]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Algebra.lsmul_coe]
    induction f u using TensorProduct.inductionOn with
    | tmul p y =>
      rw [evalSubstPoly_tmul, evalSubstPoly_tmul, hb b₂ p, hb3 (β b₂) p,
        actPoly_rename_some, actPoly_rename_some]
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.map_tmul,
        LinearMap.id_apply, AlgHom.toLinearMap_apply, map_mul, hβ]
    | add _ _ h₁ h₂ => simp [map_add, smul_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

end TrivarPureHelpers

end LieConformal
