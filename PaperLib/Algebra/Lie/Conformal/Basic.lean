module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Lie Conformal Algebras, Sesquilinearity, Associative Conformal Algebras, and Virasoro Witness

This module develops the basic algebraic theory of conformal algebras and Lie conformal algebras
over an arbitrary commutative ring `R`, representing `R[∂]`-modules as `R[X]`-modules equipped with
`IsScalarTower R R[X] M` and `λ`-brackets as `R`-bilinear maps into `R[X] ⊗[R] M`.

## Main declarations

* `LieConformal.partialOp`, `LieConformal.trivialPartialModule`, `LieConformal.tensorPartial`,
  `LieConformal.polyTensorPartial`: the translation operator `∂` and its tensor actions.
* `LieConformal.actPoly`, `LieConformal.substLift`, `LieConformal.evalSubst`: canonical action of
  `MvPolynomial (Option τ) R` on `MvPolynomial τ R ⊗[R] M` and functorial polynomial substitution.
* `LieConformal.polyTensorEquivMvOne`, `LieConformal.evalSubstPoly`, `LieConformal.evalSubstOne`,
  `LieConformal.flipLambda`, `LieConformal.evalNegPartial`, `LieConformal.evalAtZero`,
  `LieConformal.embedFst`, `LieConformal.embedSnd`, `LieConformal.embedAdd`,
  `LieConformal.embedNegSubSum`, `LieConformal.shiftTwo`, `LieConformal.applySubstTwo`,
  `LieConformal.applyRight₁`, `LieConformal.applyLeft₁`, `LieConformal.applyLeftAdd`,
  `LieConformal.applyRightAdd`: 1- and 2-variable conformal substitutions and bracket lifts.
* `LieConformal.IsConformalSesquilinear`, `LieConformal.IsAssocConformalMul`,
  `LieConformal.IsConformalSkew`, `LieConformal.IsConformalJacobi`,
  `LieConformal.IsLieConformalBracket`, `LieConformal.conformalCommutator`,
  `LieConformal.IsLieConformalBracket.of_isAssocConformalMul`, `LieConformal.IsConformalHom`:
  sesquilinearity shift identities, associative and Lie conformal algebras, commutators, morphisms.
* `LieConformal.virasoroBracket`, `LieConformal.isLieConformalBracket_virasoroBracket`,
  `LieConformal.symmTestBracket`, `LieConformal.cubicTestBracket`: Virasoro witness and separating
  counterexamples.
-/

public section

open scoped Polynomial TensorProduct

namespace LieConformal

/-! ### 1. `R[∂]`-modules and trivial `∂ = 0` module structure -/

section PartialOp
variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R[X] M]

/-- The translation operator `∂ : M →ₗ[R[X]] M`, acting as scalar multiplication by `X : R[X]`. -/
noncomputable def partialOp : M →ₗ[R[X]] M where
  toFun m := (Polynomial.X : R[X]) • m
  map_add' m₁ m₂ := smul_add _ m₁ m₂
  map_smul' p m := by simp only [RingHom.id_apply, smul_smul, mul_comm p Polynomial.X]

theorem partialOp_def : partialOp R M =
    { toFun := fun m ↦ (Polynomial.X : R[X]) • m
      map_add' := fun m₁ m₂ ↦ smul_add _ m₁ m₂
      map_smul' := fun p m ↦ by
        simp only [RingHom.id_apply, smul_smul, mul_comm p Polynomial.X] } := by rfl
@[simp, grind =] theorem partialOp_apply (m : M) :
    partialOp R M m = (Polynomial.X : R[X]) • m := by rfl
/-- `LieConformal.partialOp` commutes with arbitrary polynomial scalar multiplication. -/
theorem partialOp_smul_poly (p : R[X]) (m : M) : partialOp R M (p • m) = p • partialOp R M m :=
  (partialOp R M).map_smul p m
/-- On `R[X]` viewed as a free rank-`1` `R[∂]`-module, `partialOp` is multiplication by `X`. -/
@[grind =] theorem partialOp_poly (p : R[X]) : partialOp R R[X] p = Polynomial.X * p := by rfl
end PartialOp

section PartialScalar
variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
  [Module R[X] M] [IsScalarTower R R[X] M]

/-- Polynomial scalar multiplication `p • m` equals evaluating `p` at `∂` applied to `m`. -/
theorem smul_poly_eq_aeval_partialOp (p : R[X]) (m : M) :
    p • m = Polynomial.aeval ((partialOp R M).restrictScalars R) p m := by
  induction p using Polynomial.induction_on with
  | C r => simp [Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, algebraMap_smul]
  | add _ _ hp₁ hp₂ => simp [add_smul, hp₁, hp₂]
  | monomial _ _ ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X, mul_smul, ← partialOp_apply,
      ← LinearMap.restrictScalars_apply R, ih]
    nth_rw 2 [map_mul]; rw [Polynomial.aeval_X, mul_apply_eq_comp]
end PartialScalar

section TrivialPartial
variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- Canonical trivial `R[∂]`-module structure on `Module.AEval' (0 : Module.End R M)`, allowing
any `R`-module (in particular `R` itself) to carry `∂ = 0` without orphan global instances. -/
@[instance_reducible] noncomputable def trivialPartialModule :
    Module R[X] (Module.AEval' (0 : Module.End R M)) := inferInstance

theorem trivialPartialModule_def : trivialPartialModule R M =
    (inferInstance : Module R[X] (Module.AEval' (0 : Module.End R M))) := by rfl
/-- On `Module.AEval' φ`, `partialOp` acts by applying `φ`. -/
theorem partialOp_aeval' (φ : Module.End R M) (m : Module.AEval' φ) :
    partialOp R (Module.AEval' φ) m = Module.AEval'.of φ (φ ((Module.AEval'.of φ).symm m)) := by
  rw [partialOp_apply, ← (Module.AEval'.of φ).symm.injective.eq_iff,
    Module.AEval'.of_symm_X_smul, LinearEquiv.symm_apply_apply]
@[grind =] theorem partialOp_aeval'_zero (m : Module.AEval' (0 : Module.End R M)) :
    partialOp R (Module.AEval' (0 : Module.End R M)) m = 0 := by
  rw [partialOp_aeval', LinearMap.zero_apply, map_zero]
@[simp] theorem aeval'_zero_smul_of (p : R[X]) (m : M) :
    p • Module.AEval'.of (0 : Module.End R M) m =
      Module.AEval'.of (0 : Module.End R M) (p.eval 0 • m) := by
  rw [← (Module.AEval'.of (0 : Module.End R M)).symm.injective.eq_iff,
    Module.AEval.of_symm_smul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  induction p using Polynomial.induction_on with
  | C r => simp [Polynomial.eval_C, Algebra.algebraMap_eq_smul_one]
  | add _ _ hp₁ hp₂ => simp [map_add, hp₁, hp₂, add_smul]
  | monomial _ _ _ => simp [map_mul, Polynomial.eval_mul, Polynomial.eval_X]
end TrivialPartial

/-! ### 2. Tensor-partial operators and `MvPolynomial (Option τ) R` action -/

section TensorPartial
variable (R : Type*) [CommRing R]

section TensorPartialSingle
variable (τ M : Type*) [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

/-- The `R`-linear endomorphism `1 ⊗ ∂` on `MvPolynomial τ R ⊗[R] M`. -/
noncomputable def tensorPartial : Module.End R (MvPolynomial τ R ⊗[R] M) :=
  TensorProduct.map LinearMap.id ((partialOp R M).restrictScalars R)

theorem tensorPartial_def : tensorPartial R τ M =
    TensorProduct.map LinearMap.id ((partialOp R M).restrictScalars R) := by rfl
@[simp, grind =] theorem tensorPartial_tmul (q : MvPolynomial τ R) (m : M) :
    tensorPartial R τ M (q ⊗ₜ[R] m) = q ⊗ₜ[R] partialOp R M m := by rfl
/-- `LieConformal.tensorPartial` commutes with left multiplication by `MvPolynomial τ R`. -/
theorem tensorPartial_smul (q : MvPolynomial τ R) (x : MvPolynomial τ R ⊗[R] M) :
    tensorPartial R τ M (q • x) = q • tensorPartial R τ M x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.smul_tmul']
  | add _ _ hx hy => simp [smul_add, map_add, hx, hy]
private lemma commute_lsmul_tensorPartial (q : MvPolynomial τ R) :
    Commute (Algebra.lsmul R R (MvPolynomial τ R ⊗[R] M) q) (tensorPartial R τ M) := by
  rw [Commute, SemiconjBy]; ext q' m; simp [mul_apply_eq_comp, tensorPartial_smul]
end TensorPartialSingle

section PolyTensorPartialSingle
variable (M : Type*) [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

/-- The `R`-linear endomorphism `1 ⊗ ∂` on `R[X] ⊗[R] M`. -/
noncomputable def polyTensorPartial : Module.End R (R[X] ⊗[R] M) :=
  TensorProduct.map LinearMap.id ((partialOp R M).restrictScalars R)

theorem polyTensorPartial_def : polyTensorPartial R M =
    TensorProduct.map LinearMap.id ((partialOp R M).restrictScalars R) := by rfl
@[simp, grind =] theorem polyTensorPartial_tmul (p : R[X]) (m : M) :
    polyTensorPartial R M (p ⊗ₜ[R] m) = p ⊗ₜ[R] partialOp R M m := by rfl
/-- `LieConformal.polyTensorPartial` commutes with left multiplication by `R[X]`. -/
theorem polyTensorPartial_smul (p : R[X]) (x : R[X] ⊗[R] M) :
    polyTensorPartial R M (p • x) = p • polyTensorPartial R M x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.smul_tmul']
  | add _ _ hx hy => simp [smul_add, map_add, hx, hy]
end PolyTensorPartialSingle
end TensorPartial

section ActAndSubst
variable (R : Type*) [CommRing R]

section ActPolySingle
variable (τ M : Type*) [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

/-- Canonical `R`-algebra map `MvPolynomial (Option τ) R →ₐ[R] End_R(MvPolynomial τ R ⊗ M)`
sending `some i` to left multiplication by `X i` and `none` to `1 ⊗ ∂`. -/
noncomputable def actPoly :
    MvPolynomial (Option τ) R →ₐ[R] Module.End R (MvPolynomial τ R ⊗[R] M) :=
  (Polynomial.eval₂AlgHom (Algebra.lsmul R R (MvPolynomial τ R ⊗[R] M))
    (tensorPartial R τ M) (commute_lsmul_tensorPartial R τ M)).comp
    (MvPolynomial.optionEquivLeft R τ).toAlgHom

theorem actPoly_def (Q : MvPolynomial (Option τ) R) : actPoly R τ M Q =
    Polynomial.eval₂ (Algebra.lsmul R R (MvPolynomial τ R ⊗[R] M)).toRingHom
      (tensorPartial R τ M) (MvPolynomial.optionEquivLeft R τ Q) := by rfl
theorem actPoly_C (r : R) (x : MvPolynomial τ R ⊗[R] M) :
    actPoly R τ M (MvPolynomial.C r) x = r • x := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, one_apply_eq_self]
@[simp] theorem actPoly_X_some (i : τ) (x : MvPolynomial τ R ⊗[R] M) :
    actPoly R τ M (MvPolynomial.X (some i)) x = (MvPolynomial.X i : MvPolynomial τ R) • x := by
  rw [actPoly_def, MvPolynomial.optionEquivLeft_X_some, Polynomial.eval₂_C]; rfl
@[simp] theorem actPoly_X_none (x : MvPolynomial τ R ⊗[R] M) :
    actPoly R τ M (MvPolynomial.X none) x = tensorPartial R τ M x := by
  rw [actPoly_def, MvPolynomial.optionEquivLeft_X_none, Polynomial.eval₂_X]
@[simp] theorem actPoly_rename_some (q : MvPolynomial τ R) (x : MvPolynomial τ R ⊗[R] M) :
    actPoly R τ M (MvPolynomial.rename some q) x = q • x := by
  have h : (actPoly R τ M).comp (MvPolynomial.rename (R := R) some) =
      Algebra.lsmul R R (MvPolynomial τ R ⊗[R] M) :=
    MvPolynomial.algHom_ext fun i ↦ by ext q' m; simp
  exact LinearMap.congr_fun (AlgHom.congr_fun h q) x
@[simp] theorem actPoly_aeval_some (i : τ) (p : R[X]) (x : MvPolynomial τ R ⊗[R] M) :
    actPoly R τ M (Polynomial.aeval (MvPolynomial.X (some i)) p) x = p.toMvPolynomial i • x := by
  rw [show Polynomial.aeval (MvPolynomial.X (some i)) p =
    MvPolynomial.rename some (p.toMvPolynomial i) by rw [MvPolynomial.rename_toMvPolynomial]; rfl,
    actPoly_rename_some]
end ActPolySingle

@[simp] theorem actPoly_aeval_add_some (M : Type*) [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M] (p : R[X]) (x : MvPolynomial (Fin 2) R ⊗[R] M) :
    actPoly R (Fin 2) M
        (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some 1)) p) x =
      Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) :
        MvPolynomial (Fin 2) R) p • x := by
  have h : Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some 1)) p =
      MvPolynomial.rename some (Polynomial.aeval
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) p) := by
    induction p using Polynomial.induction_on with
    | C _ => simp
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | monomial _ _ _ => simp [map_mul]
  rw [h, actPoly_rename_some]

/-- `LieConformal.actPoly` commutes with `TensorProduct.map .id f` for `R[X]`-linear `f`. -/
theorem actPoly_map_right {τ M N : Type*} [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M] [AddCommGroup N] [Module R N]
    [Module R[X] N] [IsScalarTower R R[X] N] (f : M →ₗ[R[X]] N)
    (Q : MvPolynomial (Option τ) R) (x : MvPolynomial τ R ⊗[R] M) :
    TensorProduct.map LinearMap.id (f.restrictScalars R) (actPoly R τ M Q x) =
      actPoly R τ N Q (TensorProduct.map LinearMap.id (f.restrictScalars R) x) := by
  induction Q using MvPolynomial.induction_on generalizing x with
  | C _ => simp [map_smul]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X Q o h =>
    simp only [map_mul, mul_apply_eq_comp]; cases o with
    | none =>
      simp only [actPoly_X_none, h]; congr 1
      induction x using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | some i =>
      simp only [actPoly_X_some, h]; congr 1
      induction x using TensorProduct.inductionOn with
      | tmul _ _ => simp [TensorProduct.smul_tmul']
      | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]

section SubstLiftSec
variable {σ τ : Type*} (φ : MvPolynomial σ R →ₐ[R] MvPolynomial (Option τ) R)

/-- Lift `φ : MvPolynomial σ R →ₐ[R] MvPolynomial (Option τ) R` fixing `X none` (`∂`). -/
noncomputable def substLift : MvPolynomial (Option σ) R →ₐ[R] MvPolynomial (Option τ) R :=
  MvPolynomial.aeval (fun o : Option σ ↦ o.elim (MvPolynomial.X none) (φ ∘ MvPolynomial.X))

theorem substLift_def : substLift R φ = MvPolynomial.aeval
    (fun o : Option σ ↦ o.elim (MvPolynomial.X none) (φ ∘ MvPolynomial.X)) := by rfl
@[simp] theorem substLift_X_some (i : σ) :
    substLift R φ (MvPolynomial.X (some i)) = φ (MvPolynomial.X i) := by simp [substLift_def]
@[simp] theorem substLift_X_none : substLift R φ (MvPolynomial.X none) = MvPolynomial.X none := by
  simp [substLift_def]
@[simp] theorem substLift_comp_rename_some : (substLift R φ).comp (MvPolynomial.rename some) = φ :=
  MvPolynomial.algHom_ext fun _ ↦ by simp
end SubstLiftSec

section EvalSubstSingle
variable (M : Type*) [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]
section EvalSubstPhi
variable {σ τ : Type*} (φ : MvPolynomial σ R →ₐ[R] MvPolynomial (Option τ) R)

/-- Multivariate polynomial substitution `MvPolynomial σ R ⊗[R] M →ₗ[R] MvPolynomial τ R ⊗[R] M`
induced by `φ : MvPolynomial σ R →ₐ[R] MvPolynomial (Option τ) R`. -/
noncomputable def evalSubst : (MvPolynomial σ R ⊗[R] M) →ₗ[R] (MvPolynomial τ R ⊗[R] M) :=
  TensorProduct.lift
    { toFun := fun p ↦ (actPoly R τ M (φ p)).comp (TensorProduct.mk R (MvPolynomial τ R) M 1)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

theorem evalSubst_def : evalSubst R M φ = TensorProduct.lift
      { toFun := fun p ↦ (actPoly R τ M (φ p)).comp (TensorProduct.mk R (MvPolynomial τ R) M 1)
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp } := by rfl
@[simp, grind =] theorem evalSubst_tmul (p : MvPolynomial σ R) (m : M) :
    evalSubst R M φ (p ⊗ₜ[R] m) = actPoly R τ M (φ p) (1 ⊗ₜ[R] m) := by rfl
theorem evalSubst_one_tmul (m : M) : evalSubst R M φ (1 ⊗ₜ[R] m) = 1 ⊗ₜ[R] m := by
  rw [evalSubst_tmul, map_one, map_one, one_apply_eq_self]
/-- `LieConformal.evalSubst` intertwines left scalar multiplication by `p` with `actPoly (φ p)`. -/
theorem evalSubst_smul (p : MvPolynomial σ R) (x : MvPolynomial σ R ⊗[R] M) :
    evalSubst R M φ (p • x) = actPoly R τ M (φ p) (evalSubst R M φ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.smul_tmul', smul_eq_mul, mul_apply_eq_comp]
  | add _ _ hx hy => simp [smul_add, map_add, hx, hy]
end EvalSubstPhi
@[simp] theorem evalSubst_id {σ : Type*} :
    evalSubst R M (MvPolynomial.rename (R := R) (some : σ → Option σ)) = LinearMap.id :=
  TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.smul_tmul']
end EvalSubstSingle

/-- `LieConformal.evalSubst` commutes with `TensorProduct.map .id f` for `R[X]`-linear `f`. -/
theorem evalSubst_map_right {σ τ M N : Type*} [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M] [AddCommGroup N] [Module R N]
    [Module R[X] N] [IsScalarTower R R[X] N]
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial (Option τ) R) (f : M →ₗ[R[X]] N) :
    (TensorProduct.map LinearMap.id (f.restrictScalars R)).comp (evalSubst R M φ) =
      (evalSubst R N φ).comp (TensorProduct.map LinearMap.id (f.restrictScalars R)) :=
  TensorProduct.ext' fun _ _ ↦ by simp [actPoly_map_right]

section EvalSubstComp
variable (M : Type*) [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

/-- `LieConformal.evalSubst` intertwines `actPoly Q` with `actPoly (substLift φ Q)`. -/
theorem evalSubst_actPoly {σ τ : Type*} (φ : MvPolynomial σ R →ₐ[R] MvPolynomial (Option τ) R)
    (Q : MvPolynomial (Option σ) R) (x : MvPolynomial σ R ⊗[R] M) :
    evalSubst R M φ (actPoly R σ M Q x) =
      actPoly R τ M (substLift R φ Q) (evalSubst R M φ x) := by
  induction Q using MvPolynomial.induction_on generalizing x with
  | C _ => simp [map_smul]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X Q o h =>
    simp only [map_mul, mul_apply_eq_comp, h]; cases o with
    | none =>
      simp only [actPoly_X_none, substLift_X_none]; congr 1
      simpa [tensorPartial_def] using
        (LinearMap.congr_fun (evalSubst_map_right R φ (partialOp R M)) x).symm
    | some i =>
      simp only [actPoly_X_some, substLift_X_some]; congr 1
      exact evalSubst_smul R M φ (MvPolynomial.X i) _

/-- Functorial composition law for `LieConformal.evalSubst`. -/
theorem evalSubst_comp {σ₁ σ₂ σ₃ : Type*}
    (φ₁ : MvPolynomial σ₁ R →ₐ[R] MvPolynomial (Option σ₂) R)
    (φ₂ : MvPolynomial σ₂ R →ₐ[R] MvPolynomial (Option σ₃) R) :
    (evalSubst R M φ₂).comp (evalSubst R M φ₁) = evalSubst R M ((substLift R φ₂).comp φ₁) :=
  TensorProduct.ext' fun _ _ ↦ by
    rw [LinearMap.comp_apply, evalSubst_tmul, evalSubst_actPoly, evalSubst_one_tmul,
      evalSubst_tmul, AlgHom.comp_apply]
end EvalSubstComp
end ActAndSubst

/-! ### 3. Univariate and bivariate conformal substitutions -/

section UnivariateAndBivariate
variable (R : Type*) [CommRing R]

section SimpleLinearMaps
variable (M : Type*) [AddCommGroup M] [Module R M]

/-- Canonical `R`-linear equivalence `(R[X] ⊗[R] M) ≃ₗ[R] (MvPolynomial (Fin 1) R ⊗[R] M)`. -/
noncomputable def polyTensorEquivMvOne :
    (R[X] ⊗[R] M) ≃ₗ[R] (MvPolynomial (Fin 1) R ⊗[R] M) :=
  TensorProduct.congr (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toLinearEquiv
    (LinearEquiv.refl R M)

theorem polyTensorEquivMvOne_def : polyTensorEquivMvOne R M = TensorProduct.congr
    (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toLinearEquiv (LinearEquiv.refl R M) := by rfl
@[simp, grind =] theorem polyTensorEquivMvOne_tmul (p : R[X]) (m : M) :
    polyTensorEquivMvOne R M (p ⊗ₜ[R] m) =
      (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm p ⊗ₜ[R] m := by rfl
@[simp, grind =] theorem polyTensorEquivMvOne_symm_tmul (q : MvPolynomial (Fin 1) R) (m : M) :
    (polyTensorEquivMvOne R M).symm (q ⊗ₜ[R] m) =
      MvPolynomial.uniqueAlgEquiv R (Fin 1) q ⊗ₜ[R] m := by rfl

/-- Evaluation `(R[X] ⊗[R] M) →ₗ[R] M` sending `λ ↦ 0`. -/
noncomputable def evalAtZero : (R[X] ⊗[R] M) →ₗ[R] M :=
  TensorProduct.lift
    { toFun := fun p ↦ (p.eval 0) • LinearMap.id
      map_add' := fun _ _ ↦ by ext; simp [Polynomial.eval_add, add_smul]
      map_smul' := fun _ _ ↦ by ext; simp [Polynomial.smul_eq_C_mul, smul_smul] }

theorem evalAtZero_def : evalAtZero R M = TensorProduct.lift
    { toFun := fun p ↦ (p.eval 0) • LinearMap.id
      map_add' := fun _ _ ↦ by ext; simp [Polynomial.eval_add, add_smul]
      map_smul' := fun _ _ ↦ by ext; simp [Polynomial.smul_eq_C_mul, smul_smul] } := by rfl
@[simp, grind =] theorem evalAtZero_tmul (p : R[X]) (m : M) :
    evalAtZero R M (p ⊗ₜ[R] m) = p.eval 0 • m := by rfl
@[simp] theorem evalAtZero_smul_X (x : R[X] ⊗[R] M) :
    evalAtZero R M ((Polynomial.X : R[X]) • x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.smul_tmul', smul_eq_mul]
  | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
end SimpleLinearMaps

/-- `evalAtZero` commutes with `R`-linear maps `f : M →ₗ[R] N`. -/
theorem evalAtZero_map_right {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (x : R[X] ⊗[R] M) :
    f (evalAtZero R M x) = evalAtZero R N (TensorProduct.map LinearMap.id f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [map_smul]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

section EvalSubstPolySingle
variable (M : Type*) [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]
  {τ : Type*} (ψ : R[X] →ₐ[R] MvPolynomial (Option τ) R)

/-- Substitution map `(R[X] ⊗[R] M) →ₗ[R] (MvPolynomial τ R ⊗[R] M)` induced by an `R`-algebra
homomorphism `ψ : R[X] →ₐ[R] MvPolynomial (Option τ) R`. -/
noncomputable def evalSubstPoly : (R[X] ⊗[R] M) →ₗ[R] (MvPolynomial τ R ⊗[R] M) :=
  (evalSubst R M (ψ.comp (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toAlgHom)).comp
    (polyTensorEquivMvOne R M).toLinearMap

theorem evalSubstPoly_def : evalSubstPoly R M ψ =
    (evalSubst R M (ψ.comp (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toAlgHom)).comp
      (polyTensorEquivMvOne R M).toLinearMap := by rfl
@[simp, grind =] theorem evalSubstPoly_tmul (p : R[X]) (m : M) :
    evalSubstPoly R M ψ (p ⊗ₜ[R] m) = actPoly R τ M (ψ p) (1 ⊗ₜ[R] m) := by
  rw [evalSubstPoly_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    polyTensorEquivMvOne_tmul, evalSubst_tmul, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.apply_symm_apply]
/-- `LieConformal.evalSubstPoly` intertwines left multiplication by `p` with `actPoly (ψ p)`. -/
theorem evalSubstPoly_smul (p : R[X]) (x : R[X] ⊗[R] M) :
    evalSubstPoly R M ψ (p • x) = actPoly R τ M (ψ p) (evalSubstPoly R M ψ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.smul_tmul', smul_eq_mul, mul_apply_eq_comp]
  | add _ _ hx hy => simp [smul_add, map_add, hx, hy]
end EvalSubstPolySingle

/-- `LieConformal.evalSubstPoly` commutes with `TensorProduct.map .id f` for `R[X]`-linear `f`. -/
theorem evalSubstPoly_map_right {τ M N : Type*} [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M] [AddCommGroup N] [Module R N]
    [Module R[X] N] [IsScalarTower R R[X] N]
    (ψ : R[X] →ₐ[R] MvPolynomial (Option τ) R) (f : M →ₗ[R[X]] N) :
    (TensorProduct.map LinearMap.id (f.restrictScalars R)).comp (evalSubstPoly R M ψ) =
      (evalSubstPoly R N ψ).comp (TensorProduct.map LinearMap.id (f.restrictScalars R)) :=
  TensorProduct.ext' fun _ _ ↦ by simp [actPoly_map_right]

section SingleModule
variable (M : Type*) [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

/-- `LieConformal.evalSubstPoly` commutes with `polyTensorPartial` and `tensorPartial`. -/
theorem evalSubstPoly_partial {τ : Type*} (ψ : R[X] →ₐ[R] MvPolynomial (Option τ) R)
    (x : R[X] ⊗[R] M) :
    evalSubstPoly R M ψ (polyTensorPartial R M x) =
      tensorPartial R τ M (evalSubstPoly R M ψ x) := by
  simpa [polyTensorPartial_def, tensorPartial_def] using
    (LinearMap.congr_fun (evalSubstPoly_map_right R ψ (partialOp R M)) x).symm
/-- Composition law for `evalSubst` after `evalSubstPoly`. -/
theorem evalSubst_comp_evalSubstPoly {σ τ : Type*} (ψ : R[X] →ₐ[R] MvPolynomial (Option σ) R)
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial (Option τ) R) :
    (evalSubst R M φ).comp (evalSubstPoly R M ψ) = evalSubstPoly R M ((substLift R φ).comp ψ) := by
  rw [evalSubstPoly_def, ← LinearMap.comp_assoc, evalSubst_comp, evalSubstPoly_def,
    AlgHom.comp_assoc]

/-- The univariate substitution operator `(R[X] ⊗[R] M) →ₗ[R] (R[X] ⊗[R] M)`. -/
noncomputable def evalSubstOne (β : R[X] →ₐ[R] MvPolynomial (Option (Fin 1)) R) :
    (R[X] ⊗[R] M) →ₗ[R] (R[X] ⊗[R] M) :=
  (polyTensorEquivMvOne R M).symm.toLinearMap.comp (evalSubstPoly R M β)

theorem evalSubstOne_def (β : R[X] →ₐ[R] MvPolynomial (Option (Fin 1)) R) : evalSubstOne R M β =
    (polyTensorEquivMvOne R M).symm.toLinearMap.comp (evalSubstPoly R M β) := by rfl
@[simp, grind =] theorem evalSubstOne_tmul (β : R[X] →ₐ[R] MvPolynomial (Option (Fin 1)) R)
    (p : R[X]) (m : M) : evalSubstOne R M β (p ⊗ₜ[R] m) =
      (polyTensorEquivMvOne R M).symm (actPoly R (Fin 1) M (β p) (1 ⊗ₜ[R] m)) := by
  rw [evalSubstOne_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, evalSubstPoly_tmul]
/-- Composition of `evalSubstOne` with `evalSubstPoly`. -/
theorem evalSubstPoly_comp_evalSubstOne {τ : Type*}
    (β : R[X] →ₐ[R] MvPolynomial (Option (Fin 1)) R)
    (ψ : R[X] →ₐ[R] MvPolynomial (Option τ) R) :
    (evalSubstPoly R M ψ).comp (evalSubstOne R M β) = evalSubstPoly R M
      ((substLift R (ψ.comp (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toAlgHom)).comp β) :=
  TensorProduct.ext' fun _ _ ↦ by
    rw [LinearMap.comp_apply, evalSubstOne_tmul, evalSubstPoly_def, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, evalSubst_actPoly,
      evalSubst_one_tmul, evalSubstPoly_tmul, AlgHom.comp_apply]

/-- The conformal skew-symmetry involution `λ ↦ -λ - ∂` on `R[X] ⊗[R] M`. -/
noncomputable def flipLambda : (R[X] ⊗[R] M) →ₗ[R] (R[X] ⊗[R] M) :=
  evalSubstOne R M (Polynomial.aeval (-MvPolynomial.X (some (0 : Fin 1)) - MvPolynomial.X none))

theorem flipLambda_def : flipLambda R M = evalSubstOne R M
    (Polynomial.aeval (-MvPolynomial.X (some (0 : Fin 1)) - MvPolynomial.X none)) := by rfl
/-- Pure-tensor formula for `LieConformal.flipLambda`. -/
theorem flipLambda_tmul (p : R[X]) (m : M) :
    flipLambda R M (p ⊗ₜ[R] m) = (polyTensorEquivMvOne R M).symm (actPoly R (Fin 1) M
      (Polynomial.aeval (-MvPolynomial.X (some (0 : Fin 1)) - MvPolynomial.X none) p)
      (1 ⊗ₜ[R] m)) := by rw [flipLambda_def, evalSubstOne_tmul]
@[simp, grind =] theorem flipLambda_one_tmul (m : M) : flipLambda R M (1 ⊗ₜ[R] m) = 1 ⊗ₜ[R] m := by
  rw [flipLambda_tmul, map_one, map_one, one_apply_eq_self, polyTensorEquivMvOne_symm_tmul, map_one]
@[simp, grind =] theorem flipLambda_X_tmul (m : M) : flipLambda R M (Polynomial.X ⊗ₜ[R] m) =
    (-Polynomial.X) ⊗ₜ[R] m - 1 ⊗ₜ[R] partialOp R M m := by
  simp [flipLambda_tmul, TensorProduct.smul_tmul', TensorProduct.neg_tmul]
/-- `flipLambda` intertwines `X • x` with `(-X) • flipLambda x - ∂ (flipLambda x)`. -/
theorem flipLambda_smul_X (x : R[X] ⊗[R] M) :
    flipLambda R M ((Polynomial.X : R[X]) • x) =
      (-Polynomial.X : R[X]) • flipLambda R M x - polyTensorPartial R M (flipLambda R M x) := by
  have hsmul (z : MvPolynomial (Fin 1) R ⊗[R] M) :
      (polyTensorEquivMvOne R M).symm ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) • z) =
        (Polynomial.X : R[X]) • (polyTensorEquivMvOne R M).symm z := by
    induction z using TensorProduct.inductionOn with
    | tmul q n =>
      simp only [TensorProduct.smul_tmul', polyTensorEquivMvOne_symm_tmul, smul_eq_mul, map_mul,
        MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X]
    | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
  have hpart (z : MvPolynomial (Fin 1) R ⊗[R] M) :
      (polyTensorEquivMvOne R M).symm (tensorPartial R (Fin 1) M z) =
        polyTensorPartial R M ((polyTensorEquivMvOne R M).symm z) := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  induction x using TensorProduct.inductionOn with
  | tmul p m =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, flipLambda_tmul, Polynomial.aeval_mul,
      Polynomial.aeval_X, map_mul, mul_apply_eq_comp, map_sub, map_neg, LinearMap.sub_apply,
      LinearMap.neg_apply, actPoly_X_some, actPoly_X_none, map_sub, map_neg, hsmul, hpart,
      flipLambda_tmul]; simp [neg_smul]
  | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]; abel
end SingleModule

/-- `flipLambda` commutes with `TensorProduct.map .id f` for `R[X]`-linear `f`. -/
theorem flipLambda_map_right {M N : Type*} [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M] [AddCommGroup N] [Module R N]
    [Module R[X] N] [IsScalarTower R R[X] N] (f : M →ₗ[R[X]] N) (x : R[X] ⊗[R] M) :
    TensorProduct.map LinearMap.id (f.restrictScalars R) (flipLambda R M x) =
      flipLambda R N (TensorProduct.map LinearMap.id (f.restrictScalars R) x) := by
  have hsymm (z : MvPolynomial (Fin 1) R ⊗[R] M) :
      TensorProduct.map LinearMap.id (f.restrictScalars R) ((polyTensorEquivMvOne R M).symm z) =
        (polyTensorEquivMvOne R N).symm
          (TensorProduct.map LinearMap.id (f.restrictScalars R) z) := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  induction x using TensorProduct.inductionOn with
  | tmul p m =>
    simp only [flipLambda_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.restrictScalars_apply, hsymm, actPoly_map_right]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

section SingleModuleCont
variable (M : Type*) [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

/-- `flipLambda` commutes with `polyTensorPartial`. -/
theorem flipLambda_partial (x : R[X] ⊗[R] M) :
    flipLambda R M (polyTensorPartial R M x) = polyTensorPartial R M (flipLambda R M x) := by
  simpa [polyTensorPartial_def] using (flipLambda_map_right R (partialOp R M) x).symm
@[simp] theorem flipLambda_flipLambda (x : R[X] ⊗[R] M) :
    flipLambda R M (flipLambda R M x) = x := by
  have hcomp : (flipLambda R M).comp (flipLambda R M) = LinearMap.id := by
    rw [flipLambda_def]; nth_rw 1 [evalSubstOne_def]
    rw [LinearMap.comp_assoc, evalSubstPoly_comp_evalSubstOne]
    have hx : (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm Polynomial.X =
        MvPolynomial.X (0 : Fin 1) :=
      (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm_apply_eq.mpr (by simp)
    have hβ : (substLift R ((Polynomial.aeval (-MvPolynomial.X (some (0 : Fin 1)) -
        MvPolynomial.X none)).comp (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toAlgHom)).comp
        (Polynomial.aeval (-MvPolynomial.X (some (0 : Fin 1)) - MvPolynomial.X none)) =
        (MvPolynomial.rename (R := R) (some : Fin 1 → Option (Fin 1))).comp
          (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toAlgHom := by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, Polynomial.aeval_X, map_sub, map_neg, substLift_X_some,
        substLift_X_none, AlgEquiv.coe_toAlgHom, MvPolynomial.uniqueAlgEquiv_apply,
        MvPolynomial.eval₂_X]; rw [hx, MvPolynomial.rename_X]; abel
    have hcomp' : ((MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toAlgHom).comp
        (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toAlgHom =
        AlgHom.id R (MvPolynomial (Fin 1) R) :=
      MvPolynomial.algHom_ext fun i ↦ by rw [Fin.eq_zero i]; simp
    rw [hβ, evalSubstPoly_def, ← LinearMap.comp_assoc, AlgHom.comp_assoc, hcomp', AlgHom.comp_id,
      evalSubst_id, LinearMap.comp_id]; ext z; simp
  exact LinearMap.congr_fun hcomp x
/-- Composition identity `flipLambda.comp flipLambda = LinearMap.id`. -/
theorem flipLambda_comp_flipLambda : (flipLambda R M).comp (flipLambda R M) = LinearMap.id :=
  LinearMap.ext (flipLambda_flipLambda R M)

/-- Evaluation `(R[X] ⊗[R] M) →ₗ[R] M` sending `λ ↦ -∂`. -/
noncomputable def evalNegPartial : (R[X] ⊗[R] M) →ₗ[R] M :=
  TensorProduct.lift
    { toFun := fun p ↦ Polynomial.aeval (-(partialOp R M).restrictScalars R) p
      map_add' := fun p₁ p₂ ↦ map_add _ p₁ p₂
      map_smul' := fun r p ↦ map_smul _ r p }

theorem evalNegPartial_def : evalNegPartial R M = TensorProduct.lift
    { toFun := fun p ↦ Polynomial.aeval (-(partialOp R M).restrictScalars R) p
      map_add' := fun p₁ p₂ ↦ map_add _ p₁ p₂
      map_smul' := fun r p ↦ map_smul _ r p } := by rfl
@[simp, grind =] theorem evalNegPartial_tmul (p : R[X]) (m : M) : evalNegPartial R M (p ⊗ₜ[R] m) =
    Polynomial.aeval (-(partialOp R M).restrictScalars R) p m := by rfl
@[simp] theorem evalNegPartial_smul_X (x : R[X] ⊗[R] M) :
    evalNegPartial R M ((Polynomial.X : R[X]) • x) = -partialOp R M (evalNegPartial R M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.smul_tmul', smul_eq_mul, mul_apply_eq_comp]
  | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]; abel
@[simp] theorem evalNegPartial_partial (x : R[X] ⊗[R] M) :
    evalNegPartial R M (polyTensorPartial R M x) = partialOp R M (evalNegPartial R M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul p m =>
    rw [polyTensorPartial_tmul, evalNegPartial_tmul, evalNegPartial_tmul]
    have hcomm : Commute (Polynomial.aeval (-(partialOp R M).restrictScalars R) p)
        ((partialOp R M).restrictScalars R) := by
      induction p using Polynomial.induction_on with
      | C r => rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
               exact (Commute.one_left _).smul_left r
      | add _ _ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
      | monomial _ _ ih =>
        rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
        exact ih.mul_left (Commute.refl _).neg_left
    exact LinearMap.congr_fun hcomm.eq m
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
end SingleModuleCont

/-- `evalNegPartial` commutes with `R[X]`-linear maps `f : M →ₗ[R[X]] N`. -/
theorem evalNegPartial_map_right {M N : Type*} [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M] [AddCommGroup N] [Module R N]
    [Module R[X] N] [IsScalarTower R R[X] N] (f : M →ₗ[R[X]] N) (x : R[X] ⊗[R] M) :
    f (evalNegPartial R M x) =
      evalNegPartial R N (TensorProduct.map LinearMap.id (f.restrictScalars R) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul p m =>
    simp only [evalNegPartial_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.restrictScalars_apply]
    induction p using Polynomial.induction_on with
    | C r => simp [Algebra.algebraMap_eq_smul_one]
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | monomial _ _ ih =>
      rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X]
      conv_lhs => rw [map_mul]
      conv_rhs => rw [map_mul]
      simp only [Polynomial.aeval_X, mul_apply_eq_comp, LinearMap.neg_apply,
        LinearMap.restrictScalars_apply, map_neg, partialOp_apply, map_smul, ih]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

section BivariateEmbeddings
variable (M : Type*) [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

@[simp] theorem evalNegPartial_flipLambda (x : R[X] ⊗[R] M) :
    evalNegPartial R M (flipLambda R M x) = evalAtZero R M x := by
  induction x using TensorProduct.inductionOn with
  | tmul p m =>
    induction p using Polynomial.induction_on with
    | C r =>
      rw [Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul',
        map_smul, map_smul, map_smul, flipLambda_one_tmul, evalNegPartial_tmul, evalAtZero_tmul]
      simp
    | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    | monomial _ _ _ =>
      rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X, ← smul_eq_mul,
        ← TensorProduct.smul_tmul', flipLambda_smul_X, map_sub, neg_smul, map_neg,
        evalNegPartial_smul_X, evalNegPartial_partial, neg_neg, sub_self, evalAtZero_smul_X]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
@[simp] theorem evalAtZero_flipLambda (x : R[X] ⊗[R] M) :
    evalAtZero R M (flipLambda R M x) = evalNegPartial R M x := by
  rw [← evalNegPartial_flipLambda R M (flipLambda R M x), flipLambda_flipLambda]

/-- Embed `R[X] ⊗[R] M` into `MvPolynomial (Fin 2) R ⊗[R] M` sending `λ ↦ X 0`. -/
noncomputable def embedFst : (R[X] ⊗[R] M) →ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] M) :=
  evalSubstPoly R M (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))))
theorem embedFst_def : embedFst R M =
    evalSubstPoly R M (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)))) := by rfl
@[simp, grind =] theorem embedFst_tmul (p : R[X]) (m : M) :
    embedFst R M (p ⊗ₜ[R] m) = p.toMvPolynomial (0 : Fin 2) ⊗ₜ[R] m := by
  simp [embedFst_def, TensorProduct.smul_tmul']
/-- Embed `R[X] ⊗[R] M` into `MvPolynomial (Fin 2) R ⊗[R] M` sending `λ ↦ X 1`. -/
noncomputable def embedSnd : (R[X] ⊗[R] M) →ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] M) :=
  evalSubstPoly R M (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2))))
theorem embedSnd_def : embedSnd R M =
    evalSubstPoly R M (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)))) := by rfl
@[simp, grind =] theorem embedSnd_tmul (p : R[X]) (m : M) :
    embedSnd R M (p ⊗ₜ[R] m) = p.toMvPolynomial (1 : Fin 2) ⊗ₜ[R] m := by
  simp [embedSnd_def, TensorProduct.smul_tmul']
/-- Embed `R[X] ⊗[R] M` into `MvPolynomial (Fin 2) R ⊗[R] M` sending `λ ↦ X 0 + X 1`. -/
noncomputable def embedAdd : (R[X] ⊗[R] M) →ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] M) :=
  evalSubstPoly R M
    (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some 1)))
theorem embedAdd_def : embedAdd R M = evalSubstPoly R M
    (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some 1))) := by rfl
@[simp, grind =] theorem embedAdd_tmul (p : R[X]) (m : M) : embedAdd R M (p ⊗ₜ[R] m) =
    Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) p ⊗ₜ[R] m := by
  simp [embedAdd_def, TensorProduct.smul_tmul']
/-- Embed `R[X] ⊗[R] M` into `MvPolynomial (Fin 2) R ⊗[R] M` sending `λ ↦ -X 0 - X 1 - ∂`. -/
noncomputable def embedNegSubSum : (R[X] ⊗[R] M) →ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] M) :=
  evalSubstPoly R M (Polynomial.aeval
    (-MvPolynomial.X (some (0 : Fin 2)) - MvPolynomial.X (some 1) - MvPolynomial.X none))
theorem embedNegSubSum_def : embedNegSubSum R M = evalSubstPoly R M (Polynomial.aeval
    (-MvPolynomial.X (some (0 : Fin 2)) - MvPolynomial.X (some 1) - MvPolynomial.X none)) := by rfl
@[simp, grind =] theorem embedNegSubSum_tmul (p : R[X]) (m : M) :
    embedNegSubSum R M (p ⊗ₜ[R] m) = actPoly R (Fin 2) M (Polynomial.aeval
      (-MvPolynomial.X (some (0 : Fin 2)) - MvPolynomial.X (some 1) - MvPolynomial.X none) p)
      (1 ⊗ₜ[R] m) := by rw [embedNegSubSum_def, evalSubstPoly_tmul]
/-- `embedNegSubSum` agrees with `embedAdd.comp flipLambda`. -/
theorem embedNegSubSum_eq_embedAdd_flipLambda :
    embedNegSubSum R M = (embedAdd R M).comp (flipLambda R M) := by
  rw [embedNegSubSum_def, embedAdd_def, flipLambda_def, evalSubstPoly_comp_evalSubstOne]
  congr 1; apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, Polynomial.aeval_X, map_sub, map_neg, substLift_X_some,
    substLift_X_none, AlgEquiv.coe_toAlgHom, MvPolynomial.uniqueAlgEquiv_apply,
    MvPolynomial.eval₂_X]; ring
/-- Embed `R[X] ⊗[R] M` into `MvPolynomial (Fin 2) R ⊗[R] M` via `λ ↦ X 0 + X 1 + ∂`. -/
noncomputable def shiftTwo : (R[X] ⊗[R] M) →ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] M) :=
  evalSubstPoly R M (Polynomial.aeval
    (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some 1) + MvPolynomial.X none))
theorem shiftTwo_def : shiftTwo R M = evalSubstPoly R M (Polynomial.aeval
    (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some 1) + MvPolynomial.X none)) := by rfl
@[simp, grind =] theorem shiftTwo_tmul (p : R[X]) (m : M) :
    shiftTwo R M (p ⊗ₜ[R] m) = actPoly R (Fin 2) M (Polynomial.aeval
      (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some 1) + MvPolynomial.X none) p)
      (1 ⊗ₜ[R] m) := by rw [shiftTwo_def, evalSubstPoly_tmul]
end BivariateEmbeddings

section ApplySubst
section ApplySubstMN
variable {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Module R[X] N] [IsScalarTower R R[X] N]
  (ψ₁ ψ₂ : R[X] →ₐ[R] MvPolynomial (Option (Fin 2)) R) (f : M →ₗ[R] (R[X] ⊗[R] N))

/-- General composition of `f : M →ₗ[R] (R[X] ⊗[R] N)` with two bivariate substitutions. -/
noncomputable def applySubstTwo : (R[X] ⊗[R] M) →ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] N) :=
  TensorProduct.lift
    { toFun := fun p ↦ (actPoly R (Fin 2) N (ψ₁ p)).comp ((evalSubstPoly R N ψ₂).comp f)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

theorem applySubstTwo_def : applySubstTwo R ψ₁ ψ₂ f = TensorProduct.lift
    { toFun := fun p ↦ (actPoly R (Fin 2) N (ψ₁ p)).comp ((evalSubstPoly R N ψ₂).comp f)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp } := by rfl
@[simp, grind =] theorem applySubstTwo_tmul (p : R[X]) (m : M) :
    applySubstTwo R ψ₁ ψ₂ f (p ⊗ₜ[R] m) =
      actPoly R (Fin 2) N (ψ₁ p) (evalSubstPoly R N ψ₂ (f m)) := by rfl
/-- Linear substitution of `applySubstTwo` under `evalSubst`. -/
theorem evalSubst_applySubstTwo (α : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Option (Fin 2)) R)
    (x : R[X] ⊗[R] M) :
    evalSubst R N α (applySubstTwo R ψ₁ ψ₂ f x) =
      applySubstTwo R ((substLift R α).comp ψ₁) ((substLift R α).comp ψ₂) f x := by
  induction x using TensorProduct.inductionOn with
  | tmul p m =>
    rw [applySubstTwo_tmul, evalSubst_actPoly, applySubstTwo_tmul,
      ← LinearMap.comp_apply (evalSubst R N α), evalSubst_comp_evalSubstPoly]; rfl
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
end ApplySubstMN

section ApplyFour
variable {A B : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [Module R[X] B] [IsScalarTower R R[X] B]
  (f : A →ₗ[R] (R[X] ⊗[R] B))

/-- Lift `f : A →ₗ[R] (R[X] ⊗[R] B)` placing the input `R[X]` at `X 1` and `f` at `X 0`,
expressing `[a_λ [b_μ c]] = applyRight₁ R (br a) (br b c)`. -/
noncomputable def applyRight₁ : (R[X] ⊗[R] A) →ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] B) :=
  applySubstTwo R (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2))))
    (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)))) f
theorem applyRight₁_def :
    applyRight₁ R f = applySubstTwo R (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2))))
      (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)))) f := by rfl
@[simp, grind =] theorem applyRight₁_tmul (p : R[X]) (a : A) :
    applyRight₁ R f (p ⊗ₜ[R] a) = p.toMvPolynomial (1 : Fin 2) • embedFst R B (f a) := by
  rw [applyRight₁_def, applySubstTwo_tmul, embedFst_def, actPoly_aeval_some]
/-- Lift `f : A →ₗ[R] (R[X] ⊗[R] B)` placing the input `R[X]` at `X 0` and `f` at `X 1`,
expressing `[b_μ [a_λ c]] = applyLeft₁ R (br b) (br a c)`. -/
noncomputable def applyLeft₁ : (R[X] ⊗[R] A) →ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] B) :=
  applySubstTwo R (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))))
    (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)))) f
theorem applyLeft₁_def :
    applyLeft₁ R f = applySubstTwo R (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))))
      (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)))) f := by rfl
@[simp, grind =] theorem applyLeft₁_tmul (p : R[X]) (a : A) :
    applyLeft₁ R f (p ⊗ₜ[R] a) = p.toMvPolynomial (0 : Fin 2) • embedSnd R B (f a) := by
  rw [applyLeft₁_def, applySubstTwo_tmul, embedSnd_def, actPoly_aeval_some]
/-- Lift `f : A →ₗ[R] (R[X] ⊗[R] B)` placing the input `R[X]` at `X 0` and `f` at `X 0 + X 1`,
expressing `[[a_λ b]_{λ+μ} c] = applyLeftAdd R (br.flip c) (br a b)`. -/
noncomputable def applyLeftAdd : (R[X] ⊗[R] A) →ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] B) :=
  applySubstTwo R (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))))
    (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some 1))) f
theorem applyLeftAdd_def :
    applyLeftAdd R f = applySubstTwo R (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))))
      (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some 1))) f := by rfl
@[simp, grind =] theorem applyLeftAdd_tmul (p : R[X]) (a : A) :
    applyLeftAdd R f (p ⊗ₜ[R] a) = p.toMvPolynomial (0 : Fin 2) • embedAdd R B (f a) := by
  rw [applyLeftAdd_def, applySubstTwo_tmul, embedAdd_def, actPoly_aeval_some]
/-- Lift `f : A →ₗ[R] (R[X] ⊗[R] B)` placing the input `R[X]` at `X 1` and `f` at `X 0 + X 1`,
expressing `(a_μ b)_{λ+μ} c`. -/
noncomputable def applyRightAdd : (R[X] ⊗[R] A) →ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] B) :=
  applySubstTwo R (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2))))
    (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some 1))) f
theorem applyRightAdd_def :
    applyRightAdd R f = applySubstTwo R (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2))))
      (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some 1))) f := by rfl
@[simp, grind =] theorem applyRightAdd_tmul (p : R[X]) (a : A) :
    applyRightAdd R f (p ⊗ₜ[R] a) = p.toMvPolynomial (1 : Fin 2) • embedAdd R B (f a) := by
  rw [applyRightAdd_def, applySubstTwo_tmul, embedAdd_def, actPoly_aeval_some]
end ApplyFour

private lemma actPoly_comm {τ M : Type*} [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M] (A B : MvPolynomial (Option τ) R)
    (w : MvPolynomial τ R ⊗[R] M) :
    actPoly R τ M A (actPoly R τ M B w) = actPoly R τ M B (actPoly R τ M A w) := by
  change (actPoly R τ M A * actPoly R τ M B) w = (actPoly R τ M B * actPoly R τ M A) w
  rw [← map_mul, mul_comm A B, map_mul]

section SesquiSubst
variable {M N : Type*} [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]
  [AddCommGroup N] [Module R N] [Module R[X] N] [IsScalarTower R R[X] N]
  (ψ₁ ψ₂ : R[X] →ₐ[R] MvPolynomial (Option (Fin 2)) R)
  (β : R[X] →ₐ[R] MvPolynomial (Option (Fin 1)) R) (f : M →ₗ[R] (R[X] ⊗[R] N))

private lemma applySubstTwo_evalSubstOne_aux (v : MvPolynomial (Option (Fin 2)) R)
    (hv : ∀ m : M, evalSubstPoly R N ψ₂ (f (partialOp R M m)) =
      actPoly R (Fin 2) N v (evalSubstPoly R N ψ₂ (f m)))
    (x : R[X] ⊗[R] M) :
    applySubstTwo R ψ₁ ψ₂ f (evalSubstOne R M β x) = applySubstTwo R ((MvPolynomial.aeval
      (fun o : Option (Fin 1) ↦ o.elim v (fun _ ↦ ψ₁ Polynomial.X))).comp β) ψ₂ f x := by
  have hact (Q : MvPolynomial (Option (Fin 1)) R) (z : MvPolynomial (Fin 1) R ⊗[R] M) :
      applySubstTwo R ψ₁ ψ₂ f ((polyTensorEquivMvOne R M).symm (actPoly R (Fin 1) M Q z)) =
        actPoly R (Fin 2) N
          (MvPolynomial.aeval (fun o : Option (Fin 1) ↦ o.elim v (fun _ ↦ ψ₁ Polynomial.X)) Q)
          (applySubstTwo R ψ₁ ψ₂ f ((polyTensorEquivMvOne R M).symm z)) := by
    induction Q using MvPolynomial.induction_on generalizing z with
    | C _ => simp [map_smul]
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X Q o h =>
      simp only [map_mul, mul_apply_eq_comp, h]; cases o with
      | none =>
        simp only [actPoly_X_none, MvPolynomial.aeval_X, Option.elim_none]; congr 1
        induction z using TensorProduct.inductionOn with
        | tmul _ _ =>
          rw [tensorPartial_tmul, polyTensorEquivMvOne_symm_tmul, polyTensorEquivMvOne_symm_tmul,
            applySubstTwo_tmul, applySubstTwo_tmul, hv]; exact actPoly_comm R _ _ _
        | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      | some i =>
        simp only [actPoly_X_some, MvPolynomial.aeval_X, Option.elim_some]; congr 1
        induction z using TensorProduct.inductionOn with
        | tmul _ _ =>
          rw [TensorProduct.smul_tmul', polyTensorEquivMvOne_symm_tmul,
            polyTensorEquivMvOne_symm_tmul, smul_eq_mul, map_mul, MvPolynomial.uniqueAlgEquiv_apply,
            MvPolynomial.eval₂_X, applySubstTwo_tmul, applySubstTwo_tmul, map_mul, map_mul,
            mul_apply_eq_comp]
        | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
  induction x using TensorProduct.inductionOn with
  | tmul p m =>
    rw [evalSubstOne_tmul, applySubstTwo_tmul, hact (β p) (1 ⊗ₜ[R] m),
      polyTensorEquivMvOne_symm_tmul, map_one, applySubstTwo_tmul, map_one, map_one,
      one_apply_eq_self, AlgHom.comp_apply]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

/-- Left-sesquilinear commutation of `applySubstTwo` with `evalSubstOne`. -/
theorem applySubstTwo_evalSubstOne_of_leftSesqui
    (hf : ∀ m : M, f (partialOp R M m) = (-Polynomial.X : R[X]) • f m) (x : R[X] ⊗[R] M) :
    applySubstTwo R ψ₁ ψ₂ f (evalSubstOne R M β x) = applySubstTwo R ((MvPolynomial.aeval
      (fun o : Option (Fin 1) ↦ o.elim (-ψ₂ Polynomial.X) (fun _ ↦ ψ₁ Polynomial.X))).comp β)
      ψ₂ f x :=
  applySubstTwo_evalSubstOne_aux R ψ₁ ψ₂ β f (-ψ₂ Polynomial.X)
    (fun m ↦ by rw [hf, evalSubstPoly_smul, map_neg]) x

/-- Right-sesquilinear commutation of `applySubstTwo` with `evalSubstOne`. -/
theorem applySubstTwo_evalSubstOne_of_rightSesqui
    (hf : ∀ m : M, f (partialOp R M m) = polyTensorPartial R N (f m) + (Polynomial.X : R[X]) • f m)
    (x : R[X] ⊗[R] M) :
    applySubstTwo R ψ₁ ψ₂ f (evalSubstOne R M β x) = applySubstTwo R ((MvPolynomial.aeval
      (fun o : Option (Fin 1) ↦
        o.elim (ψ₂ Polynomial.X + MvPolynomial.X none) (fun _ ↦ ψ₁ Polynomial.X))).comp β)
      ψ₂ f x :=
  applySubstTwo_evalSubstOne_aux R ψ₁ ψ₂ β f (ψ₂ Polynomial.X + MvPolynomial.X none)
    (fun m ↦ by
      rw [hf, map_add, evalSubstPoly_partial, evalSubstPoly_smul, ← actPoly_X_none R (Fin 2) N,
        map_add, LinearMap.add_apply, add_comm]) x
end SesquiSubst
end ApplySubst
end UnivariateAndBivariate

/-! ### 4. Conformal algebras, Lie conformal algebras, and homomorphisms -/

section ConformalAlgebras

section SesquiDef
variable {R M₁ M₂ N : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁] [Module R[X] M₁]
  [AddCommGroup M₂] [Module R M₂] [Module R[X] M₂]
  [AddCommGroup N] [Module R N] [Module R[X] N] [IsScalarTower R R[X] N]
  (br : M₁ →ₗ[R] M₂ →ₗ[R] (R[X] ⊗[R] N))

/-- Conformal sesquilinearity for an `R`-bilinear map `br : M₁ →ₗ[R] M₂ →ₗ[R] (R[X] ⊗[R] N)`:
`br (∂ a) b = -λ • br a b` and `br a (∂ b) = (∂ + λ) (br a b)`. -/
structure IsConformalSesquilinear : Prop where
  /-- Left `∂`-equivariance: `[∂a_λ b] = -λ [a_λ b]`. -/
  map_partial_left : ∀ a b, br (partialOp R M₁ a) b = (-Polynomial.X : R[X]) • br a b
  /-- Right `∂`-equivariance: `[a_λ ∂b] = (∂ + λ) [a_λ b]`. -/
  map_partial_right : ∀ a b,
    br a (partialOp R M₂ b) = polyTensorPartial R N (br a b) + (Polynomial.X : R[X]) • br a b
@[simp] theorem isConformalSesquilinear_iff : IsConformalSesquilinear br ↔
    (∀ a b, br (partialOp R M₁ a) b = (-Polynomial.X : R[X]) • br a b) ∧
      (∀ a b, br a (partialOp R M₂ b) =
        polyTensorPartial R N (br a b) + (Polynomial.X : R[X]) • br a b) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩
end SesquiDef

namespace IsConformalSesquilinear
section MultiModule
variable {R M₁ M₂ N : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁] [Module R[X] M₁]
  [AddCommGroup M₂] [Module R M₂] [Module R[X] M₂]
  [AddCommGroup N] [Module R N] [Module R[X] N] [IsScalarTower R R[X] N]
  {br : M₁ →ₗ[R] M₂ →ₗ[R] (R[X] ⊗[R] N)}

/-- Left polynomial sesquilinearity: `br (p • a) b = aeval (-X) p • br a b`. -/
theorem map_smul_poly_left [IsScalarTower R R[X] M₁] (hbr : IsConformalSesquilinear br)
    (p : R[X]) (a : M₁) (b : M₂) :
    br (p • a) b = Polynomial.aeval (-Polynomial.X : R[X]) p • br a b := by
  induction p using Polynomial.induction_on with
  | C r => simp [Polynomial.C_eq_algebraMap, algebraMap_smul]
  | add _ _ h₁ h₂ => simp [add_smul, h₁, h₂]
  | monomial _ _ ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X, mul_smul, ← partialOp_apply,
      hbr.map_partial_left, ih]; nth_rw 2 [map_mul]; rw [Polynomial.aeval_X, mul_smul]
/-- Right polynomial sesquilinearity: `br a (q • b) = aeval (1 ⊗ ∂ + X ⊗ 1) q (br a b)`. -/
theorem map_smul_poly_right [IsScalarTower R R[X] M₂] (hbr : IsConformalSesquilinear br)
    (a : M₁) (q : R[X]) (b : M₂) :
    br a (q • b) = Polynomial.aeval
      (polyTensorPartial R N + Algebra.lsmul R R (R[X] ⊗[R] N) (Polynomial.X : R[X])) q
      (br a b) := by
  induction q using Polynomial.induction_on with
  | C r =>
    simp [Polynomial.C_eq_algebraMap, algebraMap_smul, Algebra.algebraMap_eq_smul_one,
      one_apply_eq_self]
  | add _ _ h₁ h₂ => simp [add_smul, h₁, h₂]
  | monomial _ _ ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X, mul_smul, ← partialOp_apply,
      hbr.map_partial_right, ih]
    conv_rhs => rw [map_mul, Polynomial.aeval_X, mul_apply_eq_comp, LinearMap.add_apply,
      Algebra.lsmul_apply]
/-- Composing `flipLambda` on the right exchanges left and right `∂`-equivariance. -/
theorem flipLambda_left_sesqui (hbr : IsConformalSesquilinear br) (a : M₁) (b : M₂) :
    flipLambda R N (br (partialOp R M₁ a) b) =
      polyTensorPartial R N (flipLambda R N (br a b)) +
        (Polynomial.X : R[X]) • flipLambda R N (br a b) := by
  rw [hbr.map_partial_left, neg_smul, map_neg, flipLambda_smul_X, neg_sub, sub_eq_add_neg,
    ← neg_smul, neg_neg, add_comm]
/-- Composing `flipLambda` on the right turns right sesquilinearity into left sesquilinearity. -/
theorem flipLambda_right_sesqui (hbr : IsConformalSesquilinear br) (a : M₁) (b : M₂) :
    flipLambda R N (br a (partialOp R M₂ b)) =
      (-Polynomial.X : R[X]) • flipLambda R N (br a b) := by
  rw [hbr.map_partial_right, map_add, flipLambda_partial, flipLambda_smul_X]; abel
end MultiModule

section KacShift
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [Module R[X] A] [IsScalarTower R R[X] A] {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}

/-- First Kac shift identity: `(a_{-λ-∂} b)_{λ+μ} c = (a_μ b)_{λ+μ} c`. -/
theorem applyLeftAdd_flipLambda (hbr : IsConformalSesquilinear br) (a b c : A) :
    applyLeftAdd R (br.flip c) (flipLambda R A (br a b)) =
      applyRightAdd R (br.flip c) (br a b) := by
  rw [applyLeftAdd_def, flipLambda_def,
    applySubstTwo_evalSubstOne_of_leftSesqui R _ _ _ _ (fun u ↦ hbr.map_partial_left u c),
    applyRightAdd_def]; congr 3; apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, Polynomial.aeval_X, map_sub, map_neg, MvPolynomial.aeval_X,
    Option.elim_some, Option.elim_none]; abel
/-- Second Kac shift identity: `a_μ (b_{-λ-∂} c) = a_μ (b_{-λ-μ-∂} c)`. -/
theorem applyLeft₁_flipLambda (hbr : IsConformalSesquilinear br) (a b c : A) :
    applyLeft₁ R (br a) (flipLambda R A (br b c)) = applySubstTwo R
      (Polynomial.aeval (-MvPolynomial.X (some (0 : Fin 2)) -
        MvPolynomial.X (some 1) - MvPolynomial.X none))
      (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)))) (br a) (br b c) := by
  rw [applyLeft₁_def, flipLambda_def,
    applySubstTwo_evalSubstOne_of_rightSesqui R _ _ _ _ (fun u ↦ hbr.map_partial_right a u)]
  congr 3; apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, Polynomial.aeval_X, map_sub, map_neg, MvPolynomial.aeval_X,
    Option.elim_some, Option.elim_none]; abel
end KacShift
end IsConformalSesquilinear

section BracketDefs
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [Module R[X] A] [IsScalarTower R R[X] A] (br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A))

/-- An associative conformal multiplication `mul : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)` satisfying
conformal sesquilinearity and `(a_λ b)_{λ+μ} c = a_λ (b_μ c)`. -/
structure IsAssocConformalMul : Prop where
  /-- Conformal sesquilinearity of `mul`. -/
  sesqui : IsConformalSesquilinear br
  /-- Conformal associativity: `(a_λ b)_{λ+μ} c = a_λ (b_μ c)`. -/
  assoc : ∀ a b c : A, applyLeftAdd R (br.flip c) (br a b) = applyRight₁ R (br a) (br b c)
@[simp] theorem isAssocConformalMul_iff : IsAssocConformalMul br ↔ IsConformalSesquilinear br ∧
    ∀ a b c : A, applyLeftAdd R (br.flip c) (br a b) = applyRight₁ R (br a) (br b c) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩
/-- Conformal skew-symmetry: `[a_λ b] = -[b_{-λ-∂} a]`. -/
def IsConformalSkew : Prop := ∀ a b : A, br a b = -flipLambda R A (br b a)
theorem isConformalSkew_def :
    IsConformalSkew br = (∀ a b : A, br a b = -flipLambda R A (br b a)) := by rfl
@[simp] theorem isConformalSkew_iff :
    IsConformalSkew br ↔ ∀ a b : A, br a b = -flipLambda R A (br b a) := by rfl
/-- Conformal Jacobi identity: `[a_λ [b_μ c]] = [[a_λ b]_{λ+μ} c] + [b_μ [a_λ c]]`. -/
def IsConformalJacobi : Prop := ∀ a b c : A, applyRight₁ R (br a) (br b c) =
  applyLeftAdd R (br.flip c) (br a b) + applyLeft₁ R (br b) (br a c)
theorem isConformalJacobi_def : IsConformalJacobi br = (∀ a b c : A,
    applyRight₁ R (br a) (br b c) =
      applyLeftAdd R (br.flip c) (br a b) + applyLeft₁ R (br b) (br a c)) := by rfl
@[simp] theorem isConformalJacobi_iff : IsConformalJacobi br ↔ ∀ a b c : A,
    applyRight₁ R (br a) (br b c) =
      applyLeftAdd R (br.flip c) (br a b) + applyLeft₁ R (br b) (br a c) := by rfl
/-- A Lie conformal bracket `br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)` on an `R[∂]`-module `A`. -/
structure IsLieConformalBracket : Prop where
  /-- Conformal sesquilinearity. -/
  sesqui : IsConformalSesquilinear br
  /-- Conformal skew-symmetry. -/
  skew : IsConformalSkew br
  /-- Conformal Jacobi identity. -/
  jacobi : IsConformalJacobi br
@[simp] theorem isLieConformalBracket_iff : IsLieConformalBracket br ↔
    IsConformalSesquilinear br ∧ IsConformalSkew br ∧ IsConformalJacobi br :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩
/-- The commutator `λ`-bracket `[a_λ b] = a_λ b - b_{-λ-∂} a` of a conformal bilinear map. -/
noncomputable def conformalCommutator : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A) where
  toFun a := br a - (flipLambda R A).comp (br.flip a)
  map_add' _ _ := by ext b; simp [LinearMap.flip_apply]; abel
  map_smul' _ _ := by ext b; simp [LinearMap.flip_apply, smul_sub]
theorem conformalCommutator_def (a : A) :
    conformalCommutator br a = br a - (flipLambda R A).comp (br.flip a) := by rfl
@[simp, grind =] theorem conformalCommutator_apply (a b : A) :
    conformalCommutator br a b = br a b - flipLambda R A (br b a) := by rfl
/-- The commutator of a conformally sesquilinear map is conformally sesquilinear. -/
theorem IsConformalSesquilinear.conformalCommutator
    {mul : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} (hmul : IsConformalSesquilinear mul) :
    IsConformalSesquilinear (LieConformal.conformalCommutator mul) where
  map_partial_left a b := by
    rw [conformalCommutator_apply, hmul.map_partial_left, hmul.flipLambda_right_sesqui,
      conformalCommutator_apply, smul_sub]
  map_partial_right a b := by
    rw [conformalCommutator_apply, hmul.map_partial_right, hmul.flipLambda_left_sesqui,
      conformalCommutator_apply, map_sub, smul_sub]; abel
/-- The commutator bracket is always conformally skew-symmetric. -/
theorem isConformalSkew_conformalCommutator : IsConformalSkew (conformalCommutator br) :=
  fun a b ↦ by
    rw [conformalCommutator_apply, conformalCommutator_apply, map_sub, flipLambda_flipLambda,
      neg_sub]
end BracketDefs

section AssocCommutatorHelpers
variable {R : Type*} [CommRing R]

private lemma aeval_flip_comp (u v : MvPolynomial (Option (Fin 2)) R) :
    (MvPolynomial.aeval (fun o : Option (Fin 1) ↦ o.elim u (fun _ ↦ v))).comp
        (Polynomial.aeval (-MvPolynomial.X (some (0 : Fin 1)) - MvPolynomial.X none :
          MvPolynomial (Option (Fin 1)) R)) =
      Polynomial.aeval (-v - u) := Polynomial.algHom_ext (by simp)
section AssocMN
variable {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Module R[X] N] [IsScalarTower R R[X] N]
  (ψ₁ ψ₂ : R[X] →ₐ[R] MvPolynomial (Option (Fin 2)) R)
private lemma applySubstTwo_sub_fun (f₁ f₂ : M →ₗ[R] (R[X] ⊗[R] N)) (x : R[X] ⊗[R] M) :
    applySubstTwo R ψ₁ ψ₂ (f₁ - f₂) x =
      applySubstTwo R ψ₁ ψ₂ f₁ x - applySubstTwo R ψ₁ ψ₂ f₂ x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [applySubstTwo_tmul, map_sub]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
private lemma applySubstTwo_comp_flipLambda (g : M →ₗ[R] (R[X] ⊗[R] N)) (x : R[X] ⊗[R] M) :
    applySubstTwo R ψ₁ ψ₂ ((flipLambda R N).comp g) x =
      applySubstTwo R ψ₁ (Polynomial.aeval (-ψ₂ Polynomial.X - MvPolynomial.X none)) g x := by
  induction x using TensorProduct.inductionOn with
  | tmul p m =>
    rw [applySubstTwo_tmul, LinearMap.comp_apply, ← LinearMap.comp_apply (evalSubstPoly R N ψ₂),
      flipLambda_def, evalSubstPoly_comp_evalSubstOne, applySubstTwo_tmul]
    congr 3; exact Polynomial.algHom_ext (by simp)
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
end AssocMN

section AssocA
variable {A : Type*} [AddCommGroup A] [Module R A] [Module R[X] A] [IsScalarTower R R[X] A]
  {mul : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}

private lemma applySubstTwo_evalSubst_assoc (hmul : IsAssocConformalMul mul)
    (x₀ x₁ : MvPolynomial (Option (Fin 2)) R) (a b c : A) :
    applySubstTwo R (Polynomial.aeval x₀) (Polynomial.aeval (x₀ + x₁)) (mul.flip c) (mul a b) =
      applySubstTwo R (Polynomial.aeval x₁) (Polynomial.aeval x₀) (mul a) (mul b c) := by
  let α : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Option (Fin 2)) R :=
    MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then x₀ else x₁)
  have h := congrArg (evalSubst R A α) (hmul.assoc a b c)
  rw [applyLeftAdd_def, applyRight₁_def, evalSubst_applySubstTwo, evalSubst_applySubstTwo] at h
  have h1 : (substLift R α).comp (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)))) =
      Polynomial.aeval x₀ := Polynomial.algHom_ext (by simp [α])
  have h2 : (substLift R α).comp
      (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some 1))) =
      Polynomial.aeval (x₀ + x₁) := Polynomial.algHom_ext (by simp [α])
  have h3 : (substLift R α).comp (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)))) =
      Polynomial.aeval x₁ := Polynomial.algHom_ext (by simp [α])
  rwa [h1, h2, h3] at h
private lemma applySubstTwo_assoc_flip_right (hmul : IsAssocConformalMul mul)
    (x₀ x₁ : MvPolynomial (Option (Fin 2)) R) (a b c : A) :
    applySubstTwo R (Polynomial.aeval x₁) (Polynomial.aeval x₀) (mul a)
        (flipLambda R A (mul c b)) =
      applySubstTwo R (Polynomial.aeval x₀) (Polynomial.aeval x₁)
        ((flipLambda R A).comp (mul.flip b)) (mul a c) := by
  let D0 : MvPolynomial (Option (Fin 2)) R := MvPolynomial.X none
  conv_lhs => rw [flipLambda_def]
  rw [applySubstTwo_evalSubstOne_of_rightSesqui R _ _ _ _
      (fun u ↦ hmul.sesqui.map_partial_right a u), applySubstTwo_comp_flipLambda]
  simp only [Polynomial.aeval_X]; rw [aeval_flip_comp]
  rw [show -x₁ - (x₀ + D0) = -x₀ - x₁ - D0 by abel]
  exact (by simpa [D0, show x₀ + (-x₀ - x₁ - D0) = -x₁ - D0 by abel] using
    (applySubstTwo_evalSubst_assoc hmul x₀ (-x₀ - x₁ - D0) a c b).symm)

/-- The commutator of an associative conformal algebra is a Lie conformal bracket. -/
theorem IsLieConformalBracket.of_isAssocConformalMul (hmul : IsAssocConformalMul mul) :
    IsLieConformalBracket (conformalCommutator mul) := by
  refine ⟨hmul.sesqui.conformalCommutator, isConformalSkew_conformalCommutator mul, fun a b c ↦ ?_⟩
  let L0 : MvPolynomial (Option (Fin 2)) R := MvPolynomial.X (some (0 : Fin 2))
  let M0 : MvPolynomial (Option (Fin 2)) R := MvPolynomial.X (some (1 : Fin 2))
  let D0 : MvPolynomial (Option (Fin 2)) R := MvPolynomial.X none
  have hcf (u : A) : (conformalCommutator mul).flip u =
      mul.flip u - (flipLambda R A).comp (mul u) := by ext v; rfl
  rw [applyRight₁_def, applyLeftAdd_def, applyLeft₁_def, conformalCommutator_apply,
    conformalCommutator_apply, conformalCommutator_apply, conformalCommutator_def,
    hcf c, conformalCommutator_def, applySubstTwo_sub_fun, applySubstTwo_sub_fun,
    applySubstTwo_sub_fun, map_sub, map_sub, map_sub, map_sub, map_sub, map_sub]
  have hP1 := applySubstTwo_evalSubst_assoc hmul L0 M0 a b c
  have hP2 : applySubstTwo R (Polynomial.aeval L0) (Polynomial.aeval (L0 + M0)) (mul.flip c)
      (flipLambda R A (mul b a)) =
      applySubstTwo R (Polynomial.aeval L0) (Polynomial.aeval M0) (mul b) (mul a c) := by
    have hs := hmul.sesqui.applyLeftAdd_flipLambda (br := mul) b a c
    rw [applyLeftAdd_def, applyRightAdd_def] at hs
    have ha := applySubstTwo_evalSubst_assoc hmul M0 L0 b a c
    rw [add_comm M0 L0] at ha; exact hs.trans ha
  have hP3 := applySubstTwo_assoc_flip_right hmul L0 M0 a b c
  have hP4 := (applySubstTwo_assoc_flip_right hmul M0 L0 b a c).symm
  have hP5 : applySubstTwo R (Polynomial.aeval L0) (Polynomial.aeval (L0 + M0))
      ((flipLambda R A).comp (mul c)) (mul a b) =
      applySubstTwo R (Polynomial.aeval L0) (Polynomial.aeval M0)
        ((flipLambda R A).comp (mul.flip b)) (flipLambda R A (mul c a)) := by
    conv_rhs => rhs; rw [flipLambda_def]
    rw [applySubstTwo_comp_flipLambda, applySubstTwo_evalSubstOne_of_rightSesqui R _ _ _ _
      (fun u ↦ hmul.sesqui.flipLambda_left_sesqui u b), applySubstTwo_comp_flipLambda]
    simp only [Polynomial.aeval_X]; rw [aeval_flip_comp,
      show -(L0 + M0) - D0 = -L0 - M0 - D0 by abel, show -L0 - (M0 + D0) = -L0 - M0 - D0 by abel]
    exact (by simpa [D0, show (-L0 - M0 - D0) + L0 = -M0 - D0 by abel] using
      (applySubstTwo_evalSubst_assoc hmul (-L0 - M0 - D0) L0 c a b).symm)
  have hP6 : applySubstTwo R (Polynomial.aeval M0) (Polynomial.aeval L0)
      ((flipLambda R A).comp (mul.flip a)) (flipLambda R A (mul c b)) =
      applySubstTwo R (Polynomial.aeval L0) (Polynomial.aeval (L0 + M0))
        ((flipLambda R A).comp (mul c)) (flipLambda R A (mul b a)) := by
    conv_lhs => rhs; rw [flipLambda_def]
    conv_rhs => rhs; rw [flipLambda_def]
    rw [applySubstTwo_evalSubstOne_of_rightSesqui R _ _ _ _
        (fun u ↦ hmul.sesqui.flipLambda_left_sesqui u a), applySubstTwo_comp_flipLambda,
      applySubstTwo_evalSubstOne_of_leftSesqui R _ _ _ _
        (fun u ↦ hmul.sesqui.flipLambda_right_sesqui c u), applySubstTwo_comp_flipLambda]
    simp only [Polynomial.aeval_X]; rw [aeval_flip_comp, aeval_flip_comp,
      show -L0 - -(L0 + M0) = M0 by abel, show -(L0 + M0) - D0 = -L0 - M0 - D0 by abel,
      show -M0 - (L0 + D0) = -L0 - M0 - D0 by abel]
    exact (by simpa [D0, show (-L0 - M0 - D0) + M0 = -L0 - D0 by abel] using
      applySubstTwo_evalSubst_assoc hmul (-L0 - M0 - D0) M0 c b a)
  rw [← hP1, ← hP2, hP3, hP4, hP5, hP6]; abel
end AssocA
end AssocCommutatorHelpers

section ConformalHomSec
variable {R A B : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [Module R[X] A] [IsScalarTower R R[X] A]
  [AddCommGroup B] [Module R B] [Module R[X] B] [IsScalarTower R R[X] B]
  (br₁ : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)) (br₂ : B →ₗ[R] B →ₗ[R] (R[X] ⊗[R] B)) (f : A →ₗ[R[X]] B)

/-- A conformal homomorphism is an `R[∂]`-linear map `f : A →ₗ[R[X]] B` intertwining `λ`-brackets:
`(id ⊗ f) [a_λ b]_A = [(f a)_λ (f b)]_B`. -/
def IsConformalHom : Prop :=
  ∀ a b : A, TensorProduct.map LinearMap.id (f.restrictScalars R) (br₁ a b) = br₂ (f a) (f b)
theorem isConformalHom_def : IsConformalHom br₁ br₂ f = (∀ a b : A,
    TensorProduct.map LinearMap.id (f.restrictScalars R) (br₁ a b) = br₂ (f a) (f b)) := by rfl
@[simp] theorem isConformalHom_iff : IsConformalHom br₁ br₂ f ↔ ∀ a b : A,
    TensorProduct.map LinearMap.id (f.restrictScalars R) (br₁ a b) = br₂ (f a) (f b) := by rfl
/-- A conformal homomorphism intertwines the `0`-th modes `evalAtZero`. -/
theorem IsConformalHom.evalAtZero {br₁ : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {br₂ : B →ₗ[R] B →ₗ[R] (R[X] ⊗[R] B)} {f : A →ₗ[R[X]] B}
    (hf : IsConformalHom br₁ br₂ f) (a b : A) :
    f (evalAtZero R A (br₁ a b)) = evalAtZero R B (br₂ (f a) (f b)) := by
  rw [← hf a b, ← LinearMap.restrictScalars_apply R, evalAtZero_map_right]
/-- A homomorphism of associative conformal algebras induces one of commutator Lie conformal
algebras. -/
theorem IsConformalHom.conformalCommutator {mul₁ : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {mul₂ : B →ₗ[R] B →ₗ[R] (R[X] ⊗[R] B)} {f : A →ₗ[R[X]] B}
    (hf : IsConformalHom mul₁ mul₂ f) :
    IsConformalHom (LieConformal.conformalCommutator mul₁)
      (LieConformal.conformalCommutator mul₂) f := fun a b ↦ by
  simp only [conformalCommutator_apply, map_sub, hf a b, flipLambda_map_right, hf b a]
end ConformalHomSec

/-- The identity `R[X]`-linear map is a conformal homomorphism. -/
theorem IsConformalHom.id {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [Module R[X] A] [IsScalarTower R R[X] A] (br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)) :
    IsConformalHom br br LinearMap.id := fun _ _ ↦ by
  simp only [LinearMap.restrictScalars_id, TensorProduct.map_id, LinearMap.id_apply]

/-- Composition of conformal homomorphisms is a conformal homomorphism. -/
theorem IsConformalHom.comp {R A B C : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [Module R[X] A] [IsScalarTower R R[X] A]
    [AddCommGroup B] [Module R B] [Module R[X] B] [IsScalarTower R R[X] B]
    [AddCommGroup C] [Module R C] [Module R[X] C] [IsScalarTower R R[X] C]
    {br₁ : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} {br₂ : B →ₗ[R] B →ₗ[R] (R[X] ⊗[R] B)}
    {br₃ : C →ₗ[R] C →ₗ[R] (R[X] ⊗[R] C)} {g : B →ₗ[R[X]] C} {f : A →ₗ[R[X]] B}
    (hg : IsConformalHom br₂ br₃ g) (hf : IsConformalHom br₁ br₂ f) :
    IsConformalHom br₁ br₃ (g.comp f) := fun a b ↦ by
  have hmap : TensorProduct.map (LinearMap.id : R[X] →ₗ[R] R[X]) ((g.comp f).restrictScalars R) =
      (TensorProduct.map (LinearMap.id : R[X] →ₗ[R] R[X]) (g.restrictScalars R)).comp
        (TensorProduct.map (LinearMap.id : R[X] →ₗ[R] R[X]) (f.restrictScalars R)) := by
    rw [← TensorProduct.map_comp, LinearMap.comp_id]; rfl
  rw [hmap, LinearMap.comp_apply, hf a b, hg (f a) (f b)]; rfl

end ConformalAlgebras

/-! ### 5. Virasoro Lie conformal algebra witness and separating counterexamples -/

section Witnesses
section WitnessHelpers
variable (R : Type*) [CommRing R]

private noncomputable def polyBracket (C : R[X] ⊗[R] R[X]) :
    R[X] →ₗ[R] R[X] →ₗ[R] (R[X] ⊗[R] R[X]) where
  toFun p :=
    { toFun := fun q ↦ Polynomial.aeval (-(Polynomial.X ⊗ₜ[R] (1 : R[X]))) p *
        Polynomial.aeval ((1 : R[X]) ⊗ₜ[R] Polynomial.X + Polynomial.X ⊗ₜ[R] (1 : R[X])) q * C
      map_add' := fun _ _ ↦ by simp only [map_add]; ring
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }
  map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; ring
  map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      map_smul, smul_mul_assoc]
private lemma tmul_X_one_mul (a : R[X]) (z : R[X] ⊗[R] R[X]) :
    (a ⊗ₜ[R] (1 : R[X])) * z = a • z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul]
  | add _ _ h₁ h₂ => rw [mul_add, smul_add, h₁, h₂]
private lemma tmul_one_X_mul (z : R[X] ⊗[R] R[X]) :
    ((1 : R[X]) ⊗ₜ[R] Polynomial.X) * z = polyTensorPartial R R[X] z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, polyTensorPartial_tmul]; rfl
  | add _ _ h₁ h₂ => rw [mul_add, map_add, h₁, h₂]
private lemma polyBracket_sesqui (C : R[X] ⊗[R] R[X]) :
    IsConformalSesquilinear (polyBracket R C) where
  map_partial_left p q := by
    change polyBracket R C (Polynomial.X * p) q = (-Polynomial.X : R[X]) • polyBracket R C p q
    simp only [polyBracket, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Polynomial.aeval_X]
    rw [← tmul_X_one_mul, TensorProduct.neg_tmul]; ring
  map_partial_right p q := by
    change polyBracket R C p (Polynomial.X * q) =
      polyTensorPartial R R[X] (polyBracket R C p q) + (Polynomial.X : R[X]) • polyBracket R C p q
    simp only [polyBracket, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Polynomial.aeval_X]
    rw [← tmul_one_X_mul, ← tmul_X_one_mul]; ring
private noncomputable def flipLambdaAlgHom : (R[X] ⊗[R] R[X]) →ₐ[R] (R[X] ⊗[R] R[X]) :=
  Algebra.TensorProduct.productMap
    (Polynomial.aeval (-(Polynomial.X ⊗ₜ[R] (1 : R[X])) - (1 : R[X]) ⊗ₜ[R] Polynomial.X))
    Algebra.TensorProduct.includeRight
private lemma flipLambda_poly_eq (x : R[X] ⊗[R] R[X]) :
    flipLambda R R[X] x = flipLambdaAlgHom R x := by
  induction x using TensorProduct.inductionOn with
  | tmul p q =>
    induction p using Polynomial.induction_on with
    | C r =>
      rw [Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul',
        map_smul, map_smul, flipLambda_one_tmul]; simp [flipLambdaAlgHom]
    | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    | monomial _ _ ih =>
      rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X, ← smul_eq_mul, ← TensorProduct.smul_tmul',
        flipLambda_smul_X, ih, ← tmul_X_one_mul, ← tmul_one_X_mul, TensorProduct.smul_tmul',
        smul_eq_mul]
      conv_rhs => rw [← one_mul q, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul]
      rw [show flipLambdaAlgHom R (Polynomial.X ⊗ₜ[R] (1 : R[X])) =
        -(Polynomial.X ⊗ₜ[R] (1 : R[X])) - (1 : R[X]) ⊗ₜ[R] Polynomial.X by
        simp [flipLambdaAlgHom, ← Algebra.TensorProduct.one_def], TensorProduct.neg_tmul]; ring
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
private lemma polyBracket_skew_of_neg {C : R[X] ⊗[R] R[X]} (hC : flipLambda R R[X] C = -C) :
    IsConformalSkew (polyBracket R C) := fun p q ↦ by
  rw [flipLambda_poly_eq]
  change polyBracket R C p q = -(flipLambdaAlgHom R (polyBracket R C q p))
  simp only [polyBracket, LinearMap.coe_mk, AddHom.coe_mk, map_mul, ← Polynomial.aeval_algHom_apply]
  have h1 : flipLambdaAlgHom R (-(Polynomial.X ⊗ₜ[R] (1 : R[X]))) =
      (1 : R[X]) ⊗ₜ[R] Polynomial.X + Polynomial.X ⊗ₜ[R] (1 : R[X]) := by
    rw [map_neg]; simp [flipLambdaAlgHom, ← Algebra.TensorProduct.one_def]
  have h2 : flipLambdaAlgHom R ((1 : R[X]) ⊗ₜ[R] Polynomial.X + Polynomial.X ⊗ₜ[R] (1 : R[X])) =
      -(Polynomial.X ⊗ₜ[R] (1 : R[X])) := by
    rw [map_add]; simp [flipLambdaAlgHom, ← Algebra.TensorProduct.one_def]
  rw [h1, h2, ← flipLambda_poly_eq, hC]; ring
private noncomputable def tensorRingEvalAlg (τ : Type*) :
    MvPolynomial (Option τ) R →ₐ[R] (MvPolynomial τ R ⊗[R] R[X]) :=
  MvPolynomial.aeval (fun o : Option τ ↦
    o.elim ((1 : MvPolynomial τ R) ⊗ₜ[R] Polynomial.X) (fun i ↦ MvPolynomial.X i ⊗ₜ[R] (1 : R[X])))
private lemma actPoly_poly_eq_mul {τ : Type*} (P : MvPolynomial (Option τ) R)
    (w : MvPolynomial τ R ⊗[R] R[X]) : actPoly R τ R[X] P w = tensorRingEvalAlg R τ P * w := by
  induction P using MvPolynomial.induction_on generalizing w with
  | C _ => rw [actPoly_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.smul_def]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_mul]
  | mul_X _ o h =>
    rw [map_mul, mul_apply_eq_comp, h, map_mul, mul_assoc]; congr 1
    cases o with
    | none =>
      simp only [actPoly_X_none, tensorRingEvalAlg, MvPolynomial.aeval_X, Option.elim_none]
      induction w using TensorProduct.inductionOn with
      | tmul _ _ =>
        rw [tensorPartial_tmul, partialOp_poly, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      | add _ _ h₁ h₂ => simp [map_add, mul_add, h₁, h₂]
    | some i =>
      simp only [actPoly_X_some, tensorRingEvalAlg, MvPolynomial.aeval_X, Option.elim_some]
      induction w using TensorProduct.inductionOn with
      | tmul _ _ =>
        rw [TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      | add _ _ h₁ h₂ => simp [smul_add, mul_add, h₁, h₂]
private noncomputable def evalSubstPolyAlg (τ : Type*)
    (ψ : R[X] →ₐ[R] MvPolynomial (Option τ) R) :
    (R[X] ⊗[R] R[X]) →ₐ[R] (MvPolynomial τ R ⊗[R] R[X]) :=
  Algebra.TensorProduct.productMap ((tensorRingEvalAlg R τ).comp ψ)
    Algebra.TensorProduct.includeRight
private lemma applySubstTwo_mul_aeval (ψ₁ ψ₂ : R[X] →ₐ[R] MvPolynomial (Option (Fin 2)) R)
    (A B : R[X] ⊗[R] R[X]) (f : R[X] →ₗ[R] (R[X] ⊗[R] R[X]))
    (hf : ∀ u, f u = A * Polynomial.aeval B u) (x : R[X] ⊗[R] R[X]) :
    applySubstTwo R ψ₁ ψ₂ f x = evalSubstPolyAlg R (Fin 2) ψ₂ A *
      Algebra.TensorProduct.productMap
        (Polynomial.aeval (tensorRingEvalAlg R (Fin 2) (ψ₁ Polynomial.X)))
        (Polynomial.aeval (evalSubstPolyAlg R (Fin 2) ψ₂ B)) x := by
  have hev (y : R[X] ⊗[R] R[X]) :
      evalSubstPoly R R[X] ψ₂ y = evalSubstPolyAlg R (Fin 2) ψ₂ y := by
    induction y using TensorProduct.inductionOn with
    | tmul _ _ => simp [evalSubstPoly_tmul, actPoly_poly_eq_mul, evalSubstPolyAlg]
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  have hL : (tensorRingEvalAlg R (Fin 2)).comp ψ₁ =
      Polynomial.aeval (tensorRingEvalAlg R (Fin 2) (ψ₁ Polynomial.X)) :=
    Polynomial.algHom_ext (by simp)
  have hR : (evalSubstPolyAlg R (Fin 2) ψ₂).comp (Polynomial.aeval B) =
      Polynomial.aeval (evalSubstPolyAlg R (Fin 2) ψ₂ B) := Polynomial.algHom_ext (by simp)
  induction x using TensorProduct.inductionOn with
  | tmul u v =>
    rw [applySubstTwo_tmul, actPoly_poly_eq_mul, hev, hf v, map_mul,
      Algebra.TensorProduct.productMap_apply_tmul, ← hL, ← hR, AlgHom.comp_apply,
      AlgHom.comp_apply]; ring
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, mul_add]
private lemma applySubstTwo_polyBracket_both (ψ₁ ψ₂ : R[X] →ₐ[R] MvPolynomial (Option (Fin 2)) R)
    (C : R[X] ⊗[R] R[X]) (p q r : R[X]) :
    let D : MvPolynomial (Fin 2) R ⊗[R] R[X] := (1 : MvPolynomial (Fin 2) R) ⊗ₜ[R] Polynomial.X
    let v₁ := tensorRingEvalAlg R (Fin 2) (ψ₁ Polynomial.X)
    let v₂ := tensorRingEvalAlg R (Fin 2) (ψ₂ Polynomial.X)
    applySubstTwo R ψ₁ ψ₂ (polyBracket R C p) (polyBracket R C q r) =
      Polynomial.aeval (-v₂) p * evalSubstPolyAlg R (Fin 2) ψ₂ C *
        (Polynomial.aeval (-v₁) q * Polynomial.aeval (D + v₁ + v₂) r *
          Algebra.TensorProduct.productMap (Polynomial.aeval v₁) (Polynomial.aeval (D + v₂)) C) ∧
    applySubstTwo R ψ₁ ψ₂ ((polyBracket R C).flip r) (polyBracket R C p q) =
      Polynomial.aeval (D + v₂) r * evalSubstPolyAlg R (Fin 2) ψ₂ C *
        (Polynomial.aeval (-v₁) p * Polynomial.aeval (v₁ - v₂) q *
          Algebra.TensorProduct.productMap (Polynomial.aeval v₁) (Polynomial.aeval (-v₂)) C) := by
  intro D v₁ v₂
  have h1 : evalSubstPolyAlg R (Fin 2) ψ₂ (-(Polynomial.X ⊗ₜ[R] (1 : R[X]))) = -v₂ := by
    simp [evalSubstPolyAlg, v₂, ← Algebra.TensorProduct.one_def]
  have h2 : evalSubstPolyAlg R (Fin 2) ψ₂
      ((1 : R[X]) ⊗ₜ[R] Polynomial.X + Polynomial.X ⊗ₜ[R] (1 : R[X])) = D + v₂ := by
    simp [evalSubstPolyAlg, D, v₂, ← Algebra.TensorProduct.one_def]
  constructor
  · rw [applySubstTwo_mul_aeval R ψ₁ ψ₂
        (Polynomial.aeval (-(Polynomial.X ⊗ₜ[R] (1 : R[X]))) p * C) _ _
        (fun _ ↦ by simp only [polyBracket, LinearMap.coe_mk, AddHom.coe_mk]; ring)]
    simp only [polyBracket, LinearMap.coe_mk, AddHom.coe_mk, map_mul,
      ← Polynomial.aeval_algHom_apply, h1, h2, Algebra.TensorProduct.productMap_apply_tmul,
      Polynomial.aeval_X, map_add, map_neg, map_one, one_mul, mul_one]
    rw [show D + v₂ + v₁ = D + v₁ + v₂ by abel, show D + v₂ = v₂ + D by abel]
  · rw [applySubstTwo_mul_aeval R ψ₁ ψ₂
        (Polynomial.aeval ((1 : R[X]) ⊗ₜ[R] Polynomial.X + Polynomial.X ⊗ₜ[R] (1 : R[X])) r * C)
        _ _ (fun _ ↦ by simp only [LinearMap.flip_apply, polyBracket, LinearMap.coe_mk,
          AddHom.coe_mk]; ring)]
    simp only [polyBracket, LinearMap.coe_mk, AddHom.coe_mk, map_mul,
      ← Polynomial.aeval_algHom_apply, h1, h2, Algebra.TensorProduct.productMap_apply_tmul,
      Polynomial.aeval_X, map_add, map_neg, map_one, one_mul, mul_one]
    rw [show -v₂ + v₁ = v₁ - v₂ by abel]
private lemma flipLambdaAlgHom_virasoro :
    flipLambdaAlgHom R ((1 : R[X]) ⊗ₜ[R] Polynomial.X + (2 : R) • (Polynomial.X ⊗ₜ[R] (1 : R[X]))) =
      -((1 : R[X]) ⊗ₜ[R] Polynomial.X + (2 : R) • (Polynomial.X ⊗ₜ[R] (1 : R[X]))) := by
  simp only [flipLambdaAlgHom, map_add, map_smul, Algebra.TensorProduct.productMap_apply_tmul,
    Polynomial.aeval_X, map_one, one_mul, mul_one, Algebra.TensorProduct.includeRight_apply]; module
end WitnessHelpers

section WitnessDefs
variable (R : Type*) [CommRing R]
/-- The Virasoro Lie conformal bracket on the free rank-`1` `R[∂]`-module `R[X]`, determined by
`[L_λ L] = (∂ + 2λ) L = 1 ⊗ X + (2 • X) ⊗ 1`. -/
noncomputable def virasoroBracket : R[X] →ₗ[R] R[X] →ₗ[R] (R[X] ⊗[R] R[X]) :=
  polyBracket R ((1 : R[X]) ⊗ₜ[R] Polynomial.X + (2 : R) • (Polynomial.X ⊗ₜ[R] (1 : R[X])))
theorem virasoroBracket_def (p q : R[X]) : virasoroBracket R p q =
    Polynomial.aeval (-(Polynomial.X ⊗ₜ[R] (1 : R[X]))) p *
      Polynomial.aeval ((1 : R[X]) ⊗ₜ[R] Polynomial.X + Polynomial.X ⊗ₜ[R] (1 : R[X])) q *
      ((1 : R[X]) ⊗ₜ[R] Polynomial.X + (2 : R) • (Polynomial.X ⊗ₜ[R] (1 : R[X]))) := by rfl
@[simp, grind =] theorem virasoroBracket_apply (p q : R[X]) : virasoroBracket R p q =
    Polynomial.aeval (-(Polynomial.X ⊗ₜ[R] (1 : R[X]))) p *
      Polynomial.aeval ((1 : R[X]) ⊗ₜ[R] Polynomial.X + Polynomial.X ⊗ₜ[R] (1 : R[X])) q *
      ((1 : R[X]) ⊗ₜ[R] Polynomial.X + (2 : R) • (Polynomial.X ⊗ₜ[R] (1 : R[X]))) := by rfl
/-- The Virasoro bracket on generators `L = 1`: `[1_λ 1] = 1 ⊗ X + 2 • (X ⊗ 1)`. -/
theorem virasoroBracket_one_one : virasoroBracket R 1 1 =
    (1 : R[X]) ⊗ₜ[R] Polynomial.X + (2 : R) • (Polynomial.X ⊗ₜ[R] (1 : R[X])) := by
  simp [virasoroBracket_apply]
/-- Over any nontrivial ring `R`, `virasoroBracket R 1 1` is nonzero. -/
theorem virasoroBracket_one_one_ne_zero [Nontrivial R] : virasoroBracket R 1 1 ≠ 0 := by
  intro h; have h0 := congrArg (fun p ↦ (evalAtZero R R[X] p).coeff 1) h; simp at h0
/-- The Virasoro bracket is a Lie conformal bracket over any commutative ring `R`. -/
theorem isLieConformalBracket_virasoroBracket : IsLieConformalBracket (virasoroBracket R) := by
  let C : R[X] ⊗[R] R[X] :=
    (1 : R[X]) ⊗ₜ[R] Polynomial.X + (2 : R) • (Polynomial.X ⊗ₜ[R] (1 : R[X]))
  refine ⟨polyBracket_sesqui R C,
    polyBracket_skew_of_neg R (by rw [flipLambda_poly_eq R]; exact flipLambdaAlgHom_virasoro R),
    fun p q r ↦ ?_⟩
  rw [applyRight₁_def, applyLeftAdd_def, applyLeft₁_def]
  change applySubstTwo R _ _ (polyBracket R C p) (polyBracket R C q r) =
    applySubstTwo R _ _ ((polyBracket R C).flip r) (polyBracket R C p q) +
      applySubstTwo R _ _ (polyBracket R C q) (polyBracket R C p r)
  rw [(applySubstTwo_polyBracket_both R _ _ C p q r).1,
    (applySubstTwo_polyBracket_both R _ _ C p q r).2,
    (applySubstTwo_polyBracket_both R _ _ C q p r).1]
  simp only [C, evalSubstPolyAlg, tensorRingEvalAlg, map_add, map_smul, MvPolynomial.aeval_X,
    Option.elim_some, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply,
    Polynomial.aeval_X, map_one, one_mul, mul_one, Algebra.TensorProduct.includeRight_apply]
  have h2 (z : MvPolynomial (Fin 2) R ⊗[R] R[X]) : (2 : R) • z = z + z := by module
  set L : MvPolynomial (Fin 2) R ⊗[R] R[X] := MvPolynomial.X (0 : Fin 2) ⊗ₜ[R] (1 : R[X])
  set M : MvPolynomial (Fin 2) R ⊗[R] R[X] := MvPolynomial.X (1 : Fin 2) ⊗ₜ[R] (1 : R[X])
  set D : MvPolynomial (Fin 2) R ⊗[R] R[X] := (1 : MvPolynomial (Fin 2) R) ⊗ₜ[R] Polynomial.X
  rw [show D + M + L = D + (L + M) by abel, show D + L + M = D + (L + M) by abel,
    show L - (L + M) = -M by abel]; simp only [h2]; ring
/-- A symmetric associative conformal multiplication on `R[X]` with `[1_λ 1] = 1 ⊗ 1`. -/
noncomputable def symmTestBracket : R[X] →ₗ[R] R[X] →ₗ[R] (R[X] ⊗[R] R[X]) :=
  polyBracket R ((1 : R[X]) ⊗ₜ[R] (1 : R[X]))
theorem symmTestBracket_def (p q : R[X]) : symmTestBracket R p q =
    Polynomial.aeval (-(Polynomial.X ⊗ₜ[R] (1 : R[X]))) p *
      Polynomial.aeval ((1 : R[X]) ⊗ₜ[R] Polynomial.X + Polynomial.X ⊗ₜ[R] (1 : R[X])) q := by
  simp only [symmTestBracket, polyBracket, LinearMap.coe_mk, AddHom.coe_mk,
    ← Algebra.TensorProduct.one_def, mul_one]
/-- `symmTestBracket R` is a genuine associative conformal algebra. -/
theorem isAssocConformalMul_symmTestBracket : IsAssocConformalMul (symmTestBracket R) := by
  refine ⟨polyBracket_sesqui R _, fun p q r ↦ ?_⟩
  rw [applyLeftAdd_def, applyRight₁_def]
  change applySubstTwo R _ _ ((polyBracket R _).flip r) (polyBracket R _ p q) =
    applySubstTwo R _ _ (polyBracket R _ p) (polyBracket R _ q r)
  rw [(applySubstTwo_polyBracket_both R _ _ _ p q r).2,
    (applySubstTwo_polyBracket_both R _ _ _ p q r).1]
  simp only [← Algebra.TensorProduct.one_def, map_one, mul_one, tensorRingEvalAlg,
    Polynomial.aeval_X, MvPolynomial.aeval_X, Option.elim_some, map_add]
  set L : MvPolynomial (Fin 2) R ⊗[R] R[X] := MvPolynomial.X (0 : Fin 2) ⊗ₜ[R] (1 : R[X])
  set M : MvPolynomial (Fin 2) R ⊗[R] R[X] := MvPolynomial.X (1 : Fin 2) ⊗ₜ[R] (1 : R[X])
  set D : MvPolynomial (Fin 2) R ⊗[R] R[X] := (1 : MvPolynomial (Fin 2) R) ⊗ₜ[R] Polynomial.X
  rw [show D + M + L = D + (L + M) by abel, show L - (L + M) = -M by abel]; ring
/-- A sesquilinear, skew-symmetric bracket `[L_λ L] = (∂ + 2λ)^3` that fails Jacobi. -/
noncomputable def cubicTestBracket : R[X] →ₗ[R] R[X] →ₗ[R] (R[X] ⊗[R] R[X]) :=
  polyBracket R (((1 : R[X]) ⊗ₜ[R] Polynomial.X + (2 : R) • (Polynomial.X ⊗ₜ[R] (1 : R[X]))) ^ 3)
theorem cubicTestBracket_def (p q : R[X]) : cubicTestBracket R p q =
    Polynomial.aeval (-(Polynomial.X ⊗ₜ[R] (1 : R[X]))) p *
      Polynomial.aeval ((1 : R[X]) ⊗ₜ[R] Polynomial.X + Polynomial.X ⊗ₜ[R] (1 : R[X])) q *
      ((1 : R[X]) ⊗ₜ[R] Polynomial.X + (2 : R) • (Polynomial.X ⊗ₜ[R] (1 : R[X]))) ^ 3 := by rfl
/-- `cubicTestBracket R` is conformally sesquilinear. -/
theorem isConformalSesquilinear_cubicTestBracket :
    IsConformalSesquilinear (cubicTestBracket R) := polyBracket_sesqui R _
/-- `cubicTestBracket R` is conformally skew-symmetric. -/
theorem isConformalSkew_cubicTestBracket : IsConformalSkew (cubicTestBracket R) := by
  apply polyBracket_skew_of_neg R
  rw [flipLambda_poly_eq R, map_pow, flipLambdaAlgHom_virasoro R]; ring
end WitnessDefs

/-- `symmTestBracket ℤ` fails skew-symmetry and hence is not a Lie conformal bracket. -/
theorem not_isLieConformalBracket_symmTestBracket :
    ¬ IsLieConformalBracket (symmTestBracket ℤ) := by
  intro h; have hsk := h.skew 1 1
  have h1 : symmTestBracket ℤ 1 1 = (1 : ℤ[X]) ⊗ₜ[ℤ] (1 : ℤ[X]) := by
    simp [symmTestBracket_def, ← Algebra.TensorProduct.one_def]
  rw [h1, flipLambda_one_tmul] at hsk
  have h0 := congrArg (fun p ↦ (evalAtZero ℤ ℤ[X] p).eval 0) hsk; simp at h0
/-- `cubicTestBracket ℤ` fails the conformal Jacobi identity (`4096 ≠ 1216`). -/
theorem not_isLieConformalBracket_cubicTestBracket :
    ¬ IsLieConformalBracket (cubicTestBracket ℤ) := by
  intro h; have hj := h.jacobi 1 1 1
  rw [applyRight₁_def, applyLeftAdd_def, applyLeft₁_def] at hj
  change applySubstTwo ℤ _ _ (polyBracket ℤ _ 1) (polyBracket ℤ _ 1 1) =
    applySubstTwo ℤ _ _ ((polyBracket ℤ _).flip 1) (polyBracket ℤ _ 1 1) +
      applySubstTwo ℤ _ _ (polyBracket ℤ _ 1) (polyBracket ℤ _ 1 1) at hj
  rw [(applySubstTwo_polyBracket_both ℤ _ _ _ 1 1 1).1,
    (applySubstTwo_polyBracket_both ℤ _ _ _ 1 1 1).2,
    (applySubstTwo_polyBracket_both ℤ _ _ _ 1 1 1).1] at hj
  rw [show (1 : ℤ[X]) ⊗ₜ[ℤ] Polynomial.X + (2 : ℤ) • (Polynomial.X ⊗ₜ[ℤ] (1 : ℤ[X])) =
      (1 : ℤ[X]) ⊗ₜ[ℤ] Polynomial.X + Polynomial.X ⊗ₜ[ℤ] (1 : ℤ[X]) +
        Polynomial.X ⊗ₜ[ℤ] (1 : ℤ[X]) by module] at hj
  let ev : (MvPolynomial (Fin 2) ℤ ⊗[ℤ] ℤ[X]) →ₐ[ℤ] ℤ := Algebra.TensorProduct.productMap
    (MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then 2 else 1)) (Polynomial.aeval (0 : ℤ))
  have h0 := congrArg ev hj
  simp only [Polynomial.aeval_one, one_mul, mul_one, map_add, map_mul, map_pow, evalSubstPolyAlg,
    Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply,
    Algebra.TensorProduct.includeRight_apply, tensorRingEvalAlg, Polynomial.aeval_X,
    MvPolynomial.aeval_X, Option.elim_some, map_neg] at h0
  simp only [ev, Algebra.TensorProduct.productMap_apply_tmul, MvPolynomial.aeval_X,
    Polynomial.aeval_X, map_one, ↓reduceIte, Fin.one_eq_zero_iff] at h0
  norm_num at h0
end Witnesses

end LieConformal
