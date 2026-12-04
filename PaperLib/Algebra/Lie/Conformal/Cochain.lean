module

public import PaperLib.Algebra.Lie.Conformal.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Conformal Cochains for Lie Conformal Algebras

This module constructs conformal cochain spaces `C^k(A, M)` for Lie conformal algebras over an
arbitrary commutative ring `R`, under standard Lean axioms.

## Main declarations

* `LieConformal.lambdaTuple`, `LieConformal.permSubstAlgHom`, `LieConformal.applySubstMulti`:
  uniform conformal spectral tuple `(λ_0, …, λ_{k-2}, -∑ λ_r - ∂)`, strict symmetric-group
  substitution cocycle, and multivariate sesquilinear tensor-composition operator.
* `LieConformal.CochainZero`, `LieConformal.cochainSubmodule`, `LieConformal.Cochain`,
  `LieConformal.Cochain.mk`, `LieConformal.Cochain.ofAdjacentSwap`, `LieConformal.Cochain.cast`:
  `0`-cochains `C^0(A, M) = M / ∂M` (`CochainZero`) and conformal `k`-cochains `C^k(A, M)` for
  `k ≥ 1` (`Cochain`), where `Cochain R A M 0` is intentionally set to `0` (rather than `M / ∂M`)
  so that `⨁ k : ℕ, Cochain R A A k` models `⨁_{k ≥ 1} C^k(A, A)`.
* `LieConformal.cochainOneEquiv`, `LieConformal.sesquiSkewBilinearSubmodule`,
  `LieConformal.cochainTwoEquiv`:
  canonical `R`-linear equivalences identifying conformal `1`-cochains with `R[∂]`-linear maps
  and conformal `2`-cochains with conformally sesquilinear skew-symmetric bilinear maps.
-/

public section

open scoped Polynomial TensorProduct BigOperators

namespace LieConformal

private lemma lm_units_smul {R V W : Type*} [Semiring R] [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] (L : V →ₗ[R] W) (u : ℤˣ) (v : V) : L (u • v) = u • L v := by
  rw [Units.smul_def, map_zsmul, Units.smul_def]

/-! ### 1. Uniform spectral tuple, `S_k`-substitution cocycle, and multivariate lift -/

section SpectralTuple
variable (R : Type*) [CommRing R]

/-- The uniform `k`-tuple of conformal spectral parameters in
`MvPolynomial (Option (Fin (k - 1))) R`, sending `a < k - 1` to `X (some a)` and the final slot
`k - 1` to `-∑_r X (some r) - X none`. -/
noncomputable def lambdaTuple (k : ℕ) : Fin k → MvPolynomial (Option (Fin (k - 1))) R :=
  fun a ↦ if h : a.1 < k - 1 then MvPolynomial.X (some ⟨a.1, h⟩)
    else -(∑ r : Fin (k - 1), MvPolynomial.X (some r)) - MvPolynomial.X none

/-- Definitional unfolding of `LieConformal.lambdaTuple`. -/
theorem lambdaTuple_def (k : ℕ) : lambdaTuple R k =
    fun a ↦ if h : a.1 < k - 1 then MvPolynomial.X (some ⟨a.1, h⟩)
      else -(∑ r : Fin (k - 1), MvPolynomial.X (some r)) - MvPolynomial.X none := by rfl

/-- Entrywise evaluation of `LieConformal.lambdaTuple`. -/
@[grind =] theorem lambdaTuple_apply (k : ℕ) (a : Fin k) : lambdaTuple R k a =
    if h : a.1 < k - 1 then MvPolynomial.X (some ⟨a.1, h⟩)
      else -(∑ r : Fin (k - 1), MvPolynomial.X (some r)) - MvPolynomial.X none := by rfl

/-- On indices `a < k - 1`, `LieConformal.lambdaTuple` equals `MvPolynomial.X (some a)`. -/
theorem lambdaTuple_of_lt {k : ℕ} {a : Fin k} (ha : a.1 < k - 1) :
    lambdaTuple R k a = MvPolynomial.X (some ⟨a.1, ha⟩) := by
  simp [lambdaTuple_apply, ha]

/-- On the final index `a = k - 1`, `LieConformal.lambdaTuple` equals
`-∑ r, X (some r) - X none`. -/
theorem lambdaTuple_of_eq {k : ℕ} {a : Fin k} (ha : a.1 = k - 1) :
    lambdaTuple R k a =
      -(∑ r : Fin (k - 1), MvPolynomial.X (some r)) - MvPolynomial.X none := by
  simp [lambdaTuple_apply, show ¬ a.1 < k - 1 by omega]

/-- For `1 ≤ k`, the sum of all `k` entries of `lambdaTuple R k` equals `-X none` (`-∂`). -/
@[simp] theorem sum_lambdaTuple {k : ℕ} (hk : 1 ≤ k) :
    ∑ a : Fin k, lambdaTuple R k a = -MvPolynomial.X none := by
  cases k with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ r : Fin m, lambdaTuple R (m + 1) r.castSucc = MvPolynomial.X (some r) :=
      fun r ↦ by simp [lambdaTuple_apply, r.2]
    have hlast : lambdaTuple R (m + 1) (Fin.last m) =
        -(∑ r : Fin m, MvPolynomial.X (some r)) - MvPolynomial.X none := by
      simp [lambdaTuple_apply]
    simp only [hcast, hlast]; abel

/-- For `1 ≤ k` and any permutation `σ : Equiv.Perm (Fin k)`, the permuted sum of `lambdaTuple`
equals `-X none`. -/
@[simp] theorem sum_lambdaTuple_perm {k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin k)) :
    ∑ a : Fin k, lambdaTuple R k (σ a) = -MvPolynomial.X none := by
  rw [Equiv.sum_comp σ, sum_lambdaTuple R hk]

/-- The `R`-algebra homomorphism substituting `X r ↦ lambdaTuple R k (σ r)` for `σ ∈ S_k`. -/
noncomputable def permSubstAlgHom (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    MvPolynomial (Fin (k - 1)) R →ₐ[R] MvPolynomial (Option (Fin (k - 1))) R :=
  MvPolynomial.aeval (fun r : Fin (k - 1) ↦ lambdaTuple R k (σ ⟨r.1, by omega⟩))

/-- Definitional unfolding of `LieConformal.permSubstAlgHom`. -/
theorem permSubstAlgHom_def (k : ℕ) (σ : Equiv.Perm (Fin k)) : permSubstAlgHom R k σ =
    MvPolynomial.aeval (fun r : Fin (k - 1) ↦ lambdaTuple R k (σ ⟨r.1, by omega⟩)) := by rfl

/-- Action of `LieConformal.permSubstAlgHom` on polynomial generators `MvPolynomial.X r`. -/
@[simp, grind =] theorem permSubstAlgHom_X (k : ℕ) (σ : Equiv.Perm (Fin k)) (r : Fin (k - 1)) :
    permSubstAlgHom R k σ (MvPolynomial.X r) = lambdaTuple R k (σ ⟨r.1, by omega⟩) := by
  simp [permSubstAlgHom_def]

/-- For the identity permutation `1`, `LieConformal.permSubstAlgHom` is `MvPolynomial.rename
some`. -/
@[simp] theorem permSubstAlgHom_one (k : ℕ) :
    permSubstAlgHom R k 1 = MvPolynomial.rename some :=
  MvPolynomial.algHom_ext fun r ↦ by simp [lambdaTuple_apply, r.2]

/-- `substLift` of `permSubstAlgHom R k τ` permutes `lambdaTuple R k a` for every `a : Fin k`. -/
@[simp] theorem substLift_permSubstAlgHom_lambdaTuple (k : ℕ) (τ : Equiv.Perm (Fin k))
    (a : Fin k) :
    substLift R (permSubstAlgHom R k τ) (lambdaTuple R k a) = lambdaTuple R k (τ a) := by
  cases k with
  | zero => exact a.elim0
  | succ m =>
    by_cases ha : a.1 < m
    · rw [lambdaTuple_of_lt R ha, substLift_X_some, permSubstAlgHom_X]
    · have ha_eq : a = Fin.last m := Fin.ext (by simp; omega)
      subst ha_eq; rw [lambdaTuple_of_eq R (by simp)]
      have hsum := sum_lambdaTuple_perm R (by omega : 1 ≤ m + 1) τ
      rw [Fin.sum_univ_castSucc] at hsum
      simp only [map_sub, map_neg, map_sum, substLift_X_some, substLift_X_none, permSubstAlgHom_X]
      calc -(∑ i : Fin m, lambdaTuple R (m + 1) (τ i.castSucc)) - MvPolynomial.X none
          = -((∑ i : Fin m, lambdaTuple R (m + 1) (τ i.castSucc)) +
              lambdaTuple R (m + 1) (τ (Fin.last m))) - MvPolynomial.X none +
            lambdaTuple R (m + 1) (τ (Fin.last m)) := by abel
        _ = lambdaTuple R (m + 1) (τ (Fin.last m)) := by rw [hsum]; abel

/-- Strict cocycle composition law for `permSubstAlgHom`. -/
theorem substLift_permSubstAlgHom_comp (k : ℕ) (τ σ : Equiv.Perm (Fin k)) :
    (substLift R (permSubstAlgHom R k τ)).comp (permSubstAlgHom R k σ) =
      permSubstAlgHom R k (τ * σ) :=
  MvPolynomial.algHom_ext fun r ↦ by
    rw [AlgHom.comp_apply, permSubstAlgHom_X, substLift_permSubstAlgHom_lambdaTuple,
      permSubstAlgHom_X, Equiv.Perm.mul_apply]

section EvalSubstPerm
variable (M : Type*) [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

/-- Evaluation substitution along the identity permutation equals the identity linear map. -/
theorem evalSubst_permSubstAlgHom_one (k : ℕ) :
    evalSubst R M (permSubstAlgHom R k 1) = LinearMap.id := by
  rw [permSubstAlgHom_one, evalSubst_id]

/-- Composition law for `evalSubst` along `permSubstAlgHom`. -/
theorem evalSubst_permSubstAlgHom_comp (k : ℕ) (τ σ : Equiv.Perm (Fin k)) :
    (evalSubst R M (permSubstAlgHom R k τ)).comp (evalSubst R M (permSubstAlgHom R k σ)) =
      evalSubst R M (permSubstAlgHom R k (τ * σ)) := by
  rw [evalSubst_comp, substLift_permSubstAlgHom_comp]

/-- Inverse permutation cancellation for `evalSubst` along `permSubstAlgHom`. -/
@[simp] theorem evalSubst_permSubstAlgHom_inv_apply (k : ℕ) (σ : Equiv.Perm (Fin k))
    (z : MvPolynomial (Fin (k - 1)) R ⊗[R] M) :
    evalSubst R M (permSubstAlgHom R k σ⁻¹) (evalSubst R M (permSubstAlgHom R k σ) z) = z := by
  simpa using LinearMap.congr_fun (evalSubst_permSubstAlgHom_comp R M k σ⁻¹ σ) z
end EvalSubstPerm

section ApplySubstMulti
variable {σ₁ σ₂ τ : Type*} {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Module R[X] N] [IsScalarTower R R[X] N]

/-- Multivariate conformal tensor-composition operator lifting `F : M →ₗ[R] MvPolynomial σ₂ R ⊗ N`
along substitutions `ψ₁` on the inner polynomial factor and `ψ₂` on the outer polynomial
factor. -/
noncomputable def applySubstMulti
    (ψ₁ : MvPolynomial σ₁ R →ₐ[R] MvPolynomial (Option τ) R)
    (ψ₂ : MvPolynomial σ₂ R →ₐ[R] MvPolynomial (Option τ) R)
    (F : M →ₗ[R] (MvPolynomial σ₂ R ⊗[R] N)) :
    (MvPolynomial σ₁ R ⊗[R] M) →ₗ[R] (MvPolynomial τ R ⊗[R] N) :=
  TensorProduct.lift
    { toFun := fun p ↦ (actPoly R τ N (ψ₁ p)).comp ((evalSubst R N ψ₂).comp F)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

/-- Definitional unfolding of `LieConformal.applySubstMulti`. -/
theorem applySubstMulti_def
    (ψ₁ : MvPolynomial σ₁ R →ₐ[R] MvPolynomial (Option τ) R)
    (ψ₂ : MvPolynomial σ₂ R →ₐ[R] MvPolynomial (Option τ) R)
    (F : M →ₗ[R] (MvPolynomial σ₂ R ⊗[R] N)) :
    applySubstMulti R ψ₁ ψ₂ F = TensorProduct.lift
      { toFun := fun p ↦ (actPoly R τ N (ψ₁ p)).comp ((evalSubst R N ψ₂).comp F)
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp } := by rfl

/-- Evaluation of `LieConformal.applySubstMulti` on a pure tensor `p ⊗ₜ[R] m`. -/
@[simp, grind =] theorem applySubstMulti_tmul
    (ψ₁ : MvPolynomial σ₁ R →ₐ[R] MvPolynomial (Option τ) R)
    (ψ₂ : MvPolynomial σ₂ R →ₐ[R] MvPolynomial (Option τ) R)
    (F : M →ₗ[R] (MvPolynomial σ₂ R ⊗[R] N)) (p : MvPolynomial σ₁ R) (m : M) :
    applySubstMulti R ψ₁ ψ₂ F (p ⊗ₜ[R] m) =
      actPoly R τ N (ψ₁ p) (evalSubst R N ψ₂ (F m)) := by rfl

/-- Additivity of `LieConformal.applySubstMulti` in the linear-map argument `F`. -/
theorem applySubstMulti_add_fun
    (ψ₁ : MvPolynomial σ₁ R →ₐ[R] MvPolynomial (Option τ) R)
    (ψ₂ : MvPolynomial σ₂ R →ₐ[R] MvPolynomial (Option τ) R)
    (F₁ F₂ : M →ₗ[R] (MvPolynomial σ₂ R ⊗[R] N)) (z : MvPolynomial σ₁ R ⊗[R] M) :
    applySubstMulti R ψ₁ ψ₂ (F₁ + F₂) z =
      applySubstMulti R ψ₁ ψ₂ F₁ z + applySubstMulti R ψ₁ ψ₂ F₂ z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [map_add]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]; abel

/-- Negation compatibility of `LieConformal.applySubstMulti` in the linear-map argument `F`. -/
theorem applySubstMulti_neg_fun
    (ψ₁ : MvPolynomial σ₁ R →ₐ[R] MvPolynomial (Option τ) R)
    (ψ₂ : MvPolynomial σ₂ R →ₐ[R] MvPolynomial (Option τ) R)
    (F : M →ₗ[R] (MvPolynomial σ₂ R ⊗[R] N)) (z : MvPolynomial σ₁ R ⊗[R] M) :
    applySubstMulti R ψ₁ ψ₂ (-F) z = -applySubstMulti R ψ₁ ψ₂ F z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [map_neg]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, neg_add]

/-- Compatibility of `LieConformal.applySubstMulti` with `ℤˣ`-scalar multiplication on `F`. -/
theorem applySubstMulti_zsmul_fun
    (ψ₁ : MvPolynomial σ₁ R →ₐ[R] MvPolynomial (Option τ) R)
    (ψ₂ : MvPolynomial σ₂ R →ₐ[R] MvPolynomial (Option τ) R) (u : ℤˣ)
    (F : M →ₗ[R] (MvPolynomial σ₂ R ⊗[R] N)) (z : MvPolynomial σ₁ R ⊗[R] M) :
    applySubstMulti R ψ₁ ψ₂ (u • F) z = u • applySubstMulti R ψ₁ ψ₂ F z := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp only [Units.neg_smul, one_smul, applySubstMulti_neg_fun]

/-- Finite-sum compatibility of `LieConformal.applySubstMulti` in the linear-map argument `F`. -/
theorem applySubstMulti_sum_fun {ι : Type*} (s : Finset ι)
    (ψ₁ : MvPolynomial σ₁ R →ₐ[R] MvPolynomial (Option τ) R)
    (ψ₂ : MvPolynomial σ₂ R →ₐ[R] MvPolynomial (Option τ) R)
    (F : ι → M →ₗ[R] (MvPolynomial σ₂ R ⊗[R] N)) (z : MvPolynomial σ₁ R ⊗[R] M) :
    applySubstMulti R ψ₁ ψ₂ (∑ i ∈ s, F i) z =
      ∑ i ∈ s, applySubstMulti R ψ₁ ψ₂ (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, applySubstMulti_add_fun, ih, Finset.sum_insert ha]

/-- Functoriality of `applySubstMulti` under outer `evalSubst`. -/
theorem evalSubst_applySubstMulti {τ' : Type*}
    (α : MvPolynomial τ R →ₐ[R] MvPolynomial (Option τ') R)
    (ψ₁ : MvPolynomial σ₁ R →ₐ[R] MvPolynomial (Option τ) R)
    (ψ₂ : MvPolynomial σ₂ R →ₐ[R] MvPolynomial (Option τ) R)
    (F : M →ₗ[R] (MvPolynomial σ₂ R ⊗[R] N)) (z : MvPolynomial σ₁ R ⊗[R] M) :
    evalSubst R N α (applySubstMulti R ψ₁ ψ₂ F z) =
      applySubstMulti R ((substLift R α).comp ψ₁) ((substLift R α).comp ψ₂) F z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ =>
    rw [applySubstMulti_tmul, evalSubst_actPoly, applySubstMulti_tmul,
      ← LinearMap.comp_apply (evalSubst R N α), evalSubst_comp]; rfl
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

/-- Intertwining of `applySubstMulti` with `actPoly` when `F` is `∂`-sesquilinear with
shift `v`. -/
theorem applySubstMulti_actPoly [Module R[X] M] [IsScalarTower R R[X] M]
    (ψ₁ : MvPolynomial σ₁ R →ₐ[R] MvPolynomial (Option τ) R)
    (ψ₂ : MvPolynomial σ₂ R →ₐ[R] MvPolynomial (Option τ) R)
    (F : M →ₗ[R] (MvPolynomial σ₂ R ⊗[R] N)) (v : MvPolynomial (Option τ) R)
    (hv : ∀ m : M, evalSubst R N ψ₂ (F (partialOp R M m)) =
      actPoly R τ N v (evalSubst R N ψ₂ (F m)))
    (Q : MvPolynomial (Option σ₁) R) (z : MvPolynomial σ₁ R ⊗[R] M) :
    applySubstMulti R ψ₁ ψ₂ F (actPoly R σ₁ M Q z) =
      actPoly R τ N
        (MvPolynomial.aeval (fun o : Option σ₁ ↦ o.elim v (ψ₁ ∘ MvPolynomial.X)) Q)
        (applySubstMulti R ψ₁ ψ₂ F z) := by
  induction Q using MvPolynomial.induction_on generalizing z with
  | C _ => simp [map_smul]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X Q o ih =>
    simp only [map_mul, mul_apply_eq_comp, ih]
    cases o with
    | none =>
      simp only [actPoly_X_none, MvPolynomial.aeval_X, Option.elim_none]; congr 1
      induction z using TensorProduct.inductionOn with
      | tmul _ _ =>
        rw [tensorPartial_tmul, applySubstMulti_tmul, applySubstMulti_tmul, hv,
          ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]
      | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | some _ =>
      simp only [actPoly_X_some, MvPolynomial.aeval_X, Option.elim_some, Function.comp_apply]
      congr 1
      induction z using TensorProduct.inductionOn with
      | tmul _ _ =>
        rw [TensorProduct.smul_tmul', smul_eq_mul, applySubstMulti_tmul, applySubstMulti_tmul,
          map_mul, map_mul, mul_apply_eq_comp]
      | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]

/-- Composition of `applySubstMulti` with an inner `evalSubst` when `F` has `∂`-shift `v`. -/
theorem applySubstMulti_evalSubst {σ₀ : Type*} [Module R[X] M] [IsScalarTower R R[X] M]
    (ψ₁ : MvPolynomial σ₁ R →ₐ[R] MvPolynomial (Option τ) R)
    (ψ₂ : MvPolynomial σ₂ R →ₐ[R] MvPolynomial (Option τ) R)
    (β : MvPolynomial σ₀ R →ₐ[R] MvPolynomial (Option σ₁) R)
    (F : M →ₗ[R] (MvPolynomial σ₂ R ⊗[R] N)) (v : MvPolynomial (Option τ) R)
    (hv : ∀ m : M, evalSubst R N ψ₂ (F (partialOp R M m)) =
      actPoly R τ N v (evalSubst R N ψ₂ (F m)))
    (z : MvPolynomial σ₀ R ⊗[R] M) :
    applySubstMulti R ψ₁ ψ₂ F (evalSubst R M β z) =
      applySubstMulti R
        ((MvPolynomial.aeval (fun o : Option σ₁ ↦ o.elim v (ψ₁ ∘ MvPolynomial.X))).comp β)
        ψ₂ F z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ =>
    rw [evalSubst_tmul, applySubstMulti_actPoly R ψ₁ ψ₂ F v hv, applySubstMulti_tmul,
      map_one, map_one, one_apply_eq_self, applySubstMulti_tmul, AlgHom.comp_apply]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
end ApplySubstMulti
end SpectralTuple

/-! ### 2. Conformal `0`-cochains, conformal `k`-cochains, and `k = 1, 2` equivalences -/

section CochainZeroSec
variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
  [Module R[X] M] [IsScalarTower R R[X] M]

/-- The `0`-cochain `R`-module `C^0(A, M) := M / ∂M` of a Lie conformal module `M` (distinct from
`LieConformal.Cochain R A M 0`, which is intentionally trivial). -/
abbrev CochainZero := M ⧸ LinearMap.range ((partialOp R M).restrictScalars R)

namespace CochainZero
/-- Canonical quotient map `M →ₗ[R] CochainZero R M`. -/
noncomputable def mk : M →ₗ[R] CochainZero R M :=
  (LinearMap.range ((partialOp R M).restrictScalars R)).mkQ

/-- Definitional unfolding of `LieConformal.CochainZero.mk`. -/
theorem mk_def : mk R M = (LinearMap.range ((partialOp R M).restrictScalars R)).mkQ := by rfl

/-- Surjectivity of the quotient map `LieConformal.CochainZero.mk`. -/
theorem mk_surjective : Function.Surjective (mk R M) := Submodule.mkQ_surjective _

/-- The kernel of `LieConformal.CochainZero.mk` is the range of `∂` on `M`. -/
@[simp, grind =] theorem ker_mk :
    LinearMap.ker (mk R M) = LinearMap.range ((partialOp R M).restrictScalars R) :=
  Submodule.ker_mkQ _

/-- An element `m : M` vanishes in `CochainZero R M` iff it lies in the range of `∂`. -/
@[simp, grind =] theorem mk_eq_zero_iff {m : M} :
    mk R M m = 0 ↔ m ∈ LinearMap.range ((partialOp R M).restrictScalars R) :=
  Submodule.Quotient.mk_eq_zero _

/-- The quotient map `LieConformal.CochainZero.mk` annihilates `∂m` for every `m : M`. -/
theorem mk_partialOp (m : M) : mk R M (partialOp R M m) = 0 := by
  rw [mk_eq_zero_iff]; exact ⟨m, rfl⟩

/-- Universal property lifting an `R`-linear map vanishing on `∂M` to `CochainZero R M`. -/
noncomputable def lift {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (hf : ∀ m : M, f (partialOp R M m) = 0) : CochainZero R M →ₗ[R] N :=
  Submodule.liftQ (LinearMap.range ((partialOp R M).restrictScalars R)) f
    (by rintro _ ⟨m, rfl⟩; exact hf m)

/-- Definitional unfolding of `LieConformal.CochainZero.lift`. -/
theorem lift_def {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (hf : ∀ m : M, f (partialOp R M m) = 0) :
    lift R M f hf = Submodule.liftQ (LinearMap.range ((partialOp R M).restrictScalars R)) f
      (by rintro _ ⟨m, rfl⟩; exact hf m) := by rfl

/-- Evaluation of `LieConformal.CochainZero.lift` on `LieConformal.CochainZero.mk m`. -/
@[simp] theorem lift_mk {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (hf : ∀ m : M, f (partialOp R M m) = 0) (m : M) :
    lift R M f hf (mk R M m) = f m := by rfl
end CochainZero
end CochainZeroSec

section CochainDefs
variable (R A M : Type*) [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

/-- The `R`-submodule of conformal `k`-cochains `C^k(A, M)` for `k ≥ 1`. At `k = 0`, this is
intentionally the zero submodule (rather than `C^0(A, M) = CochainZero R M`). -/
noncomputable def cochainSubmodule (k : ℕ) :
    Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ A)
      (MvPolynomial (Fin (k - 1)) R ⊗[R] M)) where
  carrier := {f | (k = 0 → f = 0) ∧
    (∀ (a : Fin k) (x : Fin k → A),
      f (Function.update x a (partialOp R A (x a))) =
        actPoly R (Fin (k - 1)) M (-lambdaTuple R k a) (f x)) ∧
    (∀ (σ : Equiv.Perm (Fin k)) (x : Fin k → A),
      f x = Equiv.Perm.sign σ • evalSubst R M (permSubstAlgHom R k σ) (f (x ∘ σ)))}
  zero_mem' := ⟨fun _ ↦ rfl, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  add_mem' {f g} hf hg :=
    ⟨fun hk ↦ by rw [hf.1 hk, hg.1 hk, add_zero],
     fun a x ↦ by simp only [add_apply, hf.2.1 a x, hg.2.1 a x, map_add],
     fun σ x ↦ by
       simp only [add_apply, map_add, smul_add]
       rw [← hf.2.2 σ x, ← hg.2.2 σ x]⟩
  smul_mem' r {f} hf :=
    ⟨fun hk ↦ by rw [hf.1 hk, smul_zero],
     fun a x ↦ by simp only [smul_apply, hf.2.1 a x, LinearMap.map_smul],
     fun σ x ↦ by
       simp only [smul_apply, map_smul, smul_comm (Equiv.Perm.sign σ) r]
       rw [← hf.2.2 σ x]⟩

section
variable {R A M}

/-- Membership characterization for `LieConformal.cochainSubmodule`. -/
theorem mem_cochainSubmodule {k : ℕ}
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ A) (MvPolynomial (Fin (k - 1)) R ⊗[R] M)} :
    f ∈ cochainSubmodule R A M k ↔
      (k = 0 → f = 0) ∧
      (∀ (a : Fin k) (x : Fin k → A),
        f (Function.update x a (partialOp R A (x a))) =
          actPoly R (Fin (k - 1)) M (-lambdaTuple R k a) (f x)) ∧
      (∀ (σ : Equiv.Perm (Fin k)) (x : Fin k → A),
        f x = Equiv.Perm.sign σ • evalSubst R M (permSubstAlgHom R k σ) (f (x ∘ σ))) :=
  Iff.rfl
end

/-- The `R`-module of conformal `k`-cochains `C^k(A, M)` (`k ≥ 1`), with `Cochain R A M 0`
intentionally trivial (rather than `C^0(A, M) = CochainZero R M`) so that
`⨁ k : ℕ, Cochain R A A k` models `C^*(A, A) = ⨁_{k ≥ 1} C^k(A, A)`. -/
abbrev Cochain (k : ℕ) := ↥(cochainSubmodule R A M k)

namespace Cochain
variable {R A M} {k : ℕ}

/-- Construct a conformal `k`-cochain from a multilinear map satisfying the zero-arity,
translation-equivariance, and conformal skew-symmetry axioms. -/
noncomputable def mk
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ A) (MvPolynomial (Fin (k - 1)) R ⊗[R] M))
    (hzero : k = 0 → f = 0)
    (hpart : ∀ (a : Fin k) (x : Fin k → A),
      f (Function.update x a (partialOp R A (x a))) =
        actPoly R (Fin (k - 1)) M (-lambdaTuple R k a) (f x))
    (hperm : ∀ (σ : Equiv.Perm (Fin k)) (x : Fin k → A),
      f x = Equiv.Perm.sign σ • evalSubst R M (permSubstAlgHom R k σ) (f (x ∘ σ))) :
    Cochain R A M k :=
  ⟨f, mem_cochainSubmodule.mpr ⟨hzero, hpart, hperm⟩⟩

/-- Function-like coercion instance viewing `Cochain R A M k` as maps `(Fin k → A) →
MvPolynomial (Fin (k - 1)) R ⊗[R] M`. -/
instance instFunLike : FunLike (Cochain R A M k) (Fin k → A)
    (MvPolynomial (Fin (k - 1)) R ⊗[R] M) where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext (MultilinearMap.ext (congrFun h))

/-- Evaluating `LieConformal.Cochain.mk f` at a tuple `x` yields `f x`. -/
@[simp, grind =] theorem mk_apply
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ A) (MvPolynomial (Fin (k - 1)) R ⊗[R] M))
    (hzero : k = 0 → f = 0)
    (hpart : ∀ (a : Fin k) (x : Fin k → A),
      f (Function.update x a (partialOp R A (x a))) =
        actPoly R (Fin (k - 1)) M (-lambdaTuple R k a) (f x))
    (hperm : ∀ (σ : Equiv.Perm (Fin k)) (x : Fin k → A),
      f x = Equiv.Perm.sign σ • evalSubst R M (permSubstAlgHom R k σ) (f (x ∘ σ)))
    (x : Fin k → A) :
    mk f hzero hpart hperm x = f x := by rfl

/-- Extensionality for conformal `k`-cochains. -/
@[ext] theorem ext {f g : Cochain R A M k} (h : ∀ x : Fin k → A, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion of the underlying multilinear map value agrees with function application. -/
@[simp, grind =] theorem coe_val (f : Cochain R A M k) (x : Fin k → A) : f.1 x = f x := by rfl

/-- Evaluation of the zero cochain vanishes everywhere. -/
@[simp] theorem zero_apply (x : Fin k → A) : (0 : Cochain R A M k) x = 0 := by rfl

/-- Pointwise additivity of conformal `k`-cochains. -/
@[simp, grind =] theorem add_apply (f g : Cochain R A M k) (x : Fin k → A) :
    (f + g) x = f x + g x := by rfl

/-- Pointwise negation of conformal `k`-cochains. -/
@[simp, grind =] theorem neg_apply (f : Cochain R A M k) (x : Fin k → A) :
    (-f) x = -f x := by rfl

/-- Pointwise subtraction of conformal `k`-cochains. -/
@[simp, grind =] theorem sub_apply (f g : Cochain R A M k) (x : Fin k → A) :
    (f - g) x = f x - g x := by rfl

/-- Pointwise `R`-scalar multiplication of conformal `k`-cochains. -/
@[simp, grind =] theorem smul_apply (r : R) (f : Cochain R A M k) (x : Fin k → A) :
    (r • f) x = r • f x := by rfl

/-- Pointwise `ℤ`-scalar multiplication of conformal `k`-cochains. -/
@[simp, grind =] theorem zsmul_apply (n : ℤ) (f : Cochain R A M k) (x : Fin k → A) :
    (n • f) x = n • f x := by rfl

/-- Pointwise `ℤˣ`-scalar multiplication of conformal `k`-cochains. -/
@[simp, grind =] theorem units_smul_apply (u : ℤˣ) (f : Cochain R A M k) (x : Fin k → A) :
    (u • f) x = u • f x := by rw [Units.smul_def, zsmul_apply, Units.smul_def]

/-- Pointwise finite-sum evaluation of conformal `k`-cochains. -/
@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Cochain R A M k) (x : Fin k → A) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Additivity of a conformal `k`-cochain in each argument slot. -/
theorem map_update_add [DecidableEq (Fin k)] (f : Cochain R A M k) (x : Fin k → A) (i : Fin k)
    (u v : A) : f (Function.update x i (u + v)) =
      f (Function.update x i u) + f (Function.update x i v) :=
  f.1.map_update_add x i u v

/-- `R`-homogeneity of a conformal `k`-cochain in each argument slot. -/
theorem map_update_smul [DecidableEq (Fin k)] (f : Cochain R A M k) (x : Fin k → A) (i : Fin k)
    (r : R) (u : A) : f (Function.update x i (r • u)) = r • f (Function.update x i u) :=
  f.1.map_update_smul x i r u

/-- Conformal sesquilinearity (`∂`-equivariance) of a conformal `k`-cochain in slot `a`. -/
theorem map_partial (f : Cochain R A M k) (a : Fin k) (x : Fin k → A) :
    f (Function.update x a (partialOp R A (x a))) =
      actPoly R (Fin (k - 1)) M (-lambdaTuple R k a) (f x) :=
  (mem_cochainSubmodule.mp f.2).2.1 a x

/-- Conformal skew-symmetry of a conformal `k`-cochain under permutation
`σ : Equiv.Perm (Fin k)`. -/
theorem map_perm (f : Cochain R A M k) (σ : Equiv.Perm (Fin k)) (x : Fin k → A) :
    f x = Equiv.Perm.sign σ • evalSubst R M (permSubstAlgHom R k σ) (f (x ∘ σ)) :=
  (mem_cochainSubmodule.mp f.2).2.2 σ x

/-- Inverted form of conformal skew-symmetry expressing `f (x ∘ σ)` in terms of `f x`. -/
theorem map_comp_perm (f : Cochain R A M k) (σ : Equiv.Perm (Fin k)) (x : Fin k → A) :
    f (x ∘ σ) = Equiv.Perm.sign σ • evalSubst R M (permSubstAlgHom R k σ⁻¹) (f x) := by
  have h := f.map_perm σ⁻¹ (x ∘ ⇑σ)
  rw [show (x ∘ ⇑σ) ∘ ⇑(σ⁻¹) = x from funext fun i ↦ by simp, Equiv.Perm.sign_inv] at h
  exact h

/-- Every degree-`0` cochain evaluates to `0`. -/
@[simp] theorem apply_of_zero (f : Cochain R A M 0) (x : Fin 0 → A) : f x = 0 := by
  rw [← coe_val, (mem_cochainSubmodule.mp f.2).1 rfl]; rfl

/-- Every degree-`0` cochain equals `0`. -/
theorem eq_zero_of_zero (f : Cochain R A M 0) : f = 0 :=
  ext fun x ↦ by rw [apply_of_zero, zero_apply]

/-- `Cochain R A M 0` is a subsingleton. -/
instance instSubsingletonZero : Subsingleton (Cochain R A M 0) where
  allEq f g := (eq_zero_of_zero f).trans (eq_zero_of_zero g).symm

private lemma perm_closure_adjacent {m : ℕ} :
    Subgroup.closure {σ : Equiv.Perm (Fin (m + 1)) |
      ∃ i : Fin m, σ = Equiv.swap i.castSucc i.succ} = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact Subgroup.one_mem _
  | @swap_mul _ x y hne ih =>
    refine Subgroup.mul_mem _ ?_ ih; clear ih
    wlog hlt : x < y generalizing x y
    · rw [Equiv.swap_comm]; exact this y x hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hlt)
    induction d generalizing x y with
    | zero =>
      refine Subgroup.subset_closure ⟨⟨x, by omega⟩, ?_⟩
      congr 1; exact Fin.ext (by simp; omega)
    | succ d ihd =>
      let x₁ : Fin (m + 1) := ⟨(x : ℕ) + 1, by omega⟩
      have hxx1 : x < x₁ := Fin.lt_def.mpr (by simp [x₁])
      have hx1y : x₁ < y := Fin.lt_def.mpr (by simp only [x₁]; omega)
      have h1 : Equiv.swap x x₁ ∈ Subgroup.closure
          {σ : Equiv.Perm (Fin (m + 1)) | ∃ i : Fin m, σ = Equiv.swap i.castSucc i.succ} :=
        Subgroup.subset_closure ⟨⟨x, by omega⟩, rfl⟩
      have h2 := ihd x₁ y hx1y.ne hx1y (by simp only [x₁]; omega)
      have hconj : Equiv.swap x y = Equiv.swap x x₁ * Equiv.swap x₁ y * Equiv.swap x x₁ := by
        ext z; by_cases hzx : z = x <;> by_cases hzy : z = y <;> by_cases hzx1 : z = x₁
        all_goals simp_all [Equiv.swap_apply_def, hxx1.ne, hxx1.ne.symm, hx1y.ne, hx1y.ne.symm,
          hlt.ne, hlt.ne.symm]
      rw [hconj]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h1 h2) h1

/-- Construct a conformal `(m + 1)`-cochain by verifying conformal skew-symmetry only on adjacent
transpositions `Equiv.swap i.castSucc i.succ`. -/
noncomputable def ofAdjacentSwap {m : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) (MvPolynomial (Fin m) R ⊗[R] M))
    (hpart : ∀ (a : Fin (m + 1)) (x : Fin (m + 1) → A),
      f (Function.update x a (partialOp R A (x a))) =
        actPoly R (Fin m) M (-lambdaTuple R (m + 1) a) (f x))
    (hadj : ∀ (i : Fin m) (x : Fin (m + 1) → A),
      f x = -evalSubst R M (permSubstAlgHom R (m + 1) (Equiv.swap i.castSucc i.succ))
        (f (x ∘ Equiv.swap i.castSucc i.succ))) :
    Cochain R A M (m + 1) :=
  mk f (fun hk ↦ by omega) hpart <| by
    let H : Subgroup (Equiv.Perm (Fin (m + 1))) :=
      { carrier := {σ | ∀ x : Fin (m + 1) → A,
          f x = Equiv.Perm.sign σ • evalSubst R M (permSubstAlgHom R (m + 1) σ) (f (x ∘ σ))}
        one_mem' := fun x ↦ by simp
        mul_mem' := fun {σ τ} hσ hτ x ↦ by
          have hcomp : (x ∘ ⇑σ) ∘ ⇑τ = x ∘ ⇑(σ * τ) := rfl
          rw [hσ x, hτ (x ∘ σ), hcomp, lm_units_smul, smul_smul, ← Equiv.Perm.sign_mul,
            ← LinearMap.comp_apply (evalSubst R M (permSubstAlgHom R (m + 1) σ)),
            evalSubst_permSubstAlgHom_comp]
        inv_mem' := fun {σ} hσ x ↦ by
          have h := hσ (x ∘ ⇑(σ⁻¹))
          rw [show (x ∘ ⇑(σ⁻¹)) ∘ ⇑σ = x from funext fun a ↦ by simp] at h
          have h2 := congrArg (fun z ↦ Equiv.Perm.sign σ •
            evalSubst R M (permSubstAlgHom R (m + 1) σ⁻¹) z) h
          rw [lm_units_smul, smul_smul, Int.units_mul_self, one_smul,
            evalSubst_permSubstAlgHom_inv_apply, ← Equiv.Perm.sign_inv σ] at h2
          exact h2.symm }
    have htop : Subgroup.closure {σ : Equiv.Perm (Fin (m + 1)) |
        ∃ i : Fin m, σ = Equiv.swap i.castSucc i.succ} ≤ H := by
      rw [Subgroup.closure_le]; rintro σ ⟨i, rfl⟩ x
      rw [Equiv.Perm.sign_swap (Fin.castSucc_lt_succ (i := i)).ne, Units.neg_smul, one_smul]
      exact hadj i x
    rw [perm_closure_adjacent] at htop
    exact fun σ x ↦ htop (Subgroup.mem_top σ) x

/-- Evaluating `LieConformal.Cochain.ofAdjacentSwap f` at a tuple `x` yields `f x`. -/
@[simp] theorem ofAdjacentSwap_apply {m : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) (MvPolynomial (Fin m) R ⊗[R] M))
    (hpart hadj) (x : Fin (m + 1) → A) : ofAdjacentSwap f hpart hadj x = f x := by rfl

/-- Linear equivalence transporting `Cochain R A M` along an equality of arities `k₁ = k₂`. -/
noncomputable def cast {k₁ k₂ : ℕ} (h : k₁ = k₂) : Cochain R A M k₁ ≃ₗ[R] Cochain R A M k₂ :=
  h ▸ LinearEquiv.refl R (Cochain R A M k₁)

/-- Transporting along `rfl` is the identity on conformal cochains. -/
@[simp] theorem cast_rfl (f : Cochain R A M k) : Cochain.cast rfl f = f := by rfl

/-- Transitivity of `LieConformal.Cochain.cast`. -/
theorem cast_trans {k₁ k₂ k₃ : ℕ} (h₁ : k₁ = k₂) (h₂ : k₂ = k₃) (f : Cochain R A M k₁) :
    Cochain.cast h₂ (Cochain.cast h₁ f) = Cochain.cast (h₁.trans h₂) f := by
  subst h₁; subst h₂; rfl

/-- Symmetry of `LieConformal.Cochain.cast`. -/
@[simp] theorem cast_symm {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    (Cochain.cast (R := R) (A := A) (M := M) h).symm = Cochain.cast h.symm := by subst h; rfl

/-- Cancellation of consecutive `LieConformal.Cochain.cast` transports. -/
@[simp] theorem cast_cast {k₁ k₂ : ℕ} (h₁ : k₁ = k₂) (h₂ : k₂ = k₁) (f : Cochain R A M k₁) :
    Cochain.cast h₂ (Cochain.cast h₁ f) = f := by subst h₁; rfl

/-- Pointwise evaluation of `LieConformal.Cochain.cast h f` at a tuple `x`. -/
theorem cast_apply {k₁ k₂ : ℕ} (h : k₁ = k₂) (f : Cochain R A M k₁) (x : Fin k₂ → A) :
    Cochain.cast h f x =
      TensorProduct.map (MvPolynomial.rename (finCongr (congrArg (· - 1) h))).toLinearMap
        LinearMap.id (f (x ∘ ⇑(finCongr h))) := by subst h; simp
end Cochain

section DegreeOneTwo
variable {R A M}

private noncomputable def mvZeroTensorEquiv : (MvPolynomial (Fin 0) R ⊗[R] M) ≃ₗ[R] M :=
  (TensorProduct.congr (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toLinearEquiv
    (LinearEquiv.refl R M)).trans (TensorProduct.lid R M)

omit [Module R[X] M] [IsScalarTower R R[X] M] in
private lemma mvZeroTensorEquiv_one_tmul (m : M) :
    mvZeroTensorEquiv (R := R) (M := M) (1 ⊗ₜ[R] m) = m := by simp [mvZeroTensorEquiv]

private lemma mvZeroTensorEquiv_tensorPartial (z : MvPolynomial (Fin 0) R ⊗[R] M) :
    mvZeroTensorEquiv (tensorPartial R (Fin 0) M z) = partialOp R M (mvZeroTensorEquiv z) := by
  induction z using TensorProduct.inductionOn with
  | tmul q m =>
    rw [tensorPartial_tmul]; dsimp [mvZeroTensorEquiv]
    rw [partialOp_apply, partialOp_apply, smul_comm]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

section CochainOne
variable (R A M) [IsScalarTower R R[X] A]

/-- Canonical `R`-linear equivalence `C^1(A, M) ≃ₗ[R] (A →ₗ[R[X]] M)`. -/
noncomputable def cochainOneEquiv : Cochain R A M 1 ≃ₗ[R] (A →ₗ[R[X]] M) where
  toFun f :=
    { toFun := fun a ↦ mvZeroTensorEquiv (f (fun _ ↦ a))
      map_add' := fun a₁ a₂ ↦ by
        have h := f.map_update_add (fun _ ↦ a₁) 0 a₁ a₂
        have hu (b : A) : Function.update (fun _ : Fin 1 ↦ a₁) 0 b = (fun _ ↦ b) :=
          funext fun i ↦ by rw [Fin.eq_zero i, Function.update_self]
        rw [hu, hu, hu] at h; rw [h, map_add]
      map_smul' := fun p a ↦ by
        simp only [RingHom.id_apply]
        have hu0 (b c : A) : Function.update (fun _ : Fin 1 ↦ b) 0 c = (fun _ ↦ c) :=
          funext fun i ↦ by rw [Fin.eq_zero i, Function.update_self]
        have hr (r : R) (b : A) :
            mvZeroTensorEquiv (f (fun _ ↦ r • b)) = r • mvZeroTensorEquiv (f (fun _ ↦ b)) := by
          have h := f.map_update_smul (fun _ ↦ b) 0 r b; rw [hu0, hu0] at h; rw [h, map_smul]
        have hx (b : A) : mvZeroTensorEquiv (f (fun _ ↦ (Polynomial.X : R[X]) • b)) =
            (Polynomial.X : R[X]) • mvZeroTensorEquiv (f (fun _ ↦ b)) := by
          have h := f.map_partial 0 (fun _ ↦ b)
          have hl : -lambdaTuple R 1 0 = MvPolynomial.X none := by simp [lambdaTuple_apply]
          rw [hu0, partialOp_apply, hl, actPoly_X_none] at h
          rw [h, mvZeroTensorEquiv_tensorPartial, partialOp_apply]
        induction p using Polynomial.induction_on with
        | C r => rw [Polynomial.C_eq_algebraMap, algebraMap_smul, algebraMap_smul, hr]
        | add p₁ p₂ hp₁ hp₂ =>
          have h := f.map_update_add (fun _ ↦ p₁ • a) 0 (p₁ • a) (p₂ • a)
          rw [hu0, hu0, hu0] at h; rw [add_smul, h, map_add, hp₁, hp₂, add_smul]
        | monomial _ _ ih =>
          rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X, mul_smul, hx, ih, ← mul_smul] }
  invFun φ :=
    Cochain.ofAdjacentSwap
      { toFun := fun x ↦ (1 : MvPolynomial (Fin 0) R) ⊗ₜ[R] φ (x 0)
        map_update_add' := fun x i u v ↦ by
          have hi : i = 0 := Fin.ext (by omega); subst hi; simp [map_add, TensorProduct.tmul_add]
        map_update_smul' := fun x i r u ↦ by
          have hi : i = 0 := Fin.ext (by omega); subst hi
          simp only [Function.update_self, ← LinearMap.restrictScalars_apply R φ, map_smul,
            TensorProduct.tmul_smul, RingHom.id_apply] }
      (fun a x ↦ by
        have ha : a = 0 := Fin.ext (by omega); subst ha
        have hl : -lambdaTuple R 1 0 = MvPolynomial.X none := by simp [lambdaTuple_apply]
        change (1 : MvPolynomial (Fin 0) R) ⊗ₜ[R]
            φ (Function.update x 0 (partialOp R A (x 0)) 0) =
          actPoly R (Fin 0) M (-lambdaTuple R 1 0)
            ((1 : MvPolynomial (Fin 0) R) ⊗ₜ[R] φ (x 0))
        rw [Function.update_self, hl, actPoly_X_none, tensorPartial_tmul, partialOp_apply,
          partialOp_apply, map_smul])
      (fun i ↦ i.elim0)
  map_add' f g := by ext a; simp [map_add]
  map_smul' r f := by ext a; simp [map_smul]
  left_inv f := by
    ext x; have hx : (fun _ : Fin 1 ↦ x 0) = x := funext fun i ↦ by rw [Fin.eq_zero i]
    change (mvZeroTensorEquiv (R := R) (M := M)).symm (mvZeroTensorEquiv (f (fun _ ↦ x 0))) = f x
    rw [LinearEquiv.symm_apply_apply, hx]
  right_inv φ := by ext a; exact mvZeroTensorEquiv_one_tmul (φ a)

/-- Definitional unfolding of `LieConformal.cochainOneEquiv`. -/
theorem cochainOneEquiv_def (f : Cochain R A M 1) (a : A) :
    cochainOneEquiv R A M f a =
      (TensorProduct.lid R M)
        (TensorProduct.map (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toLinearMap LinearMap.id
          (f (fun _ ↦ a))) := by rfl

/-- Forward evaluation of `LieConformal.cochainOneEquiv`. -/
@[simp] theorem cochainOneEquiv_apply (f : Cochain R A M 1) (a : A) :
    cochainOneEquiv R A M f a =
      (TensorProduct.lid R M)
        (TensorProduct.map (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toLinearMap LinearMap.id
          (f (fun _ ↦ a))) := by rfl

/-- Inverse evaluation of `LieConformal.cochainOneEquiv`. -/
@[simp] theorem cochainOneEquiv_symm_apply (φ : A →ₗ[R[X]] M) (x : Fin 1 → A) :
    (cochainOneEquiv R A M).symm φ x = (1 : MvPolynomial (Fin 0) R) ⊗ₜ[R] φ (x 0) := by rfl
end CochainOne

section CochainTwo
variable (R A M)

omit [Module R[X] M] [IsScalarTower R R[X] M] in
private lemma r_smul_comm_poly_smul (r : R) (p : R[X]) (z : R[X] ⊗[R] M) :
    r • (p • z) = p • (r • z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_smul_comm]
  | add _ _ h₁ h₂ => simp [smul_add, h₁, h₂]

/-- The `R`-submodule of conformally sesquilinear, skew-symmetric bilinear maps
`A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] M)`. -/
noncomputable def sesquiSkewBilinearSubmodule :
    Submodule R (A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] M)) where
  carrier := {br | IsConformalSesquilinear br ∧ ∀ a b, br a b = -flipLambda R M (br b a)}
  zero_mem' := ⟨⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
  add_mem' {b₁ b₂} hb₁ hb₂ :=
    ⟨⟨fun a b ↦ by simp only [LinearMap.add_apply, hb₁.1.1, hb₂.1.1, smul_add],
      fun a b ↦ by simp only [LinearMap.add_apply, hb₁.1.2, hb₂.1.2, map_add, smul_add]; abel⟩,
     fun a b ↦ by simp only [LinearMap.add_apply, hb₁.2 a b, hb₂.2 a b, map_add]; abel⟩
  smul_mem' r {br} hbr :=
    ⟨⟨fun a b ↦ by simp only [LinearMap.smul_apply, hbr.1.1, r_smul_comm_poly_smul],
      fun a b ↦ by
        simp only [LinearMap.smul_apply, hbr.1.2, map_smul, smul_add, r_smul_comm_poly_smul]⟩,
     fun a b ↦ by simp only [LinearMap.smul_apply, hbr.2 a b, map_smul, smul_neg]⟩

/-- Membership characterization for `LieConformal.sesquiSkewBilinearSubmodule`. -/
theorem mem_sesquiSkewBilinearSubmodule
    {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] M)} :
    br ∈ sesquiSkewBilinearSubmodule R A M ↔
      IsConformalSesquilinear br ∧ ∀ a b, br a b = -flipLambda R M (br b a) := Iff.rfl

omit [Module R[X] M] [IsScalarTower R R[X] M] in
private lemma polyTensorEquivMvOne_symm_smul_X0 (z : MvPolynomial (Fin 1) R ⊗[R] M) :
    (polyTensorEquivMvOne R M).symm
        ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) • z) =
      (Polynomial.X : R[X]) • (polyTensorEquivMvOne R M).symm z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ =>
    simp [TensorProduct.smul_tmul', polyTensorEquivMvOne_symm_tmul, smul_eq_mul,
      MvPolynomial.uniqueAlgEquiv_apply]
  | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]

private lemma polyTensorEquivMvOne_symm_tensorPartial (z : MvPolynomial (Fin 1) R ⊗[R] M) :
    (polyTensorEquivMvOne R M).symm (tensorPartial R (Fin 1) M z) =
      polyTensorPartial R M ((polyTensorEquivMvOne R M).symm z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

private lemma polyTensorEquivMvOne_symm_permSwap (z : MvPolynomial (Fin 1) R ⊗[R] M) :
    (polyTensorEquivMvOne R M).symm
        (evalSubst R M (permSubstAlgHom R 2 (Equiv.swap 0 1)) z) =
      flipLambda R M ((polyTensorEquivMvOne R M).symm z) := by
  have halg : permSubstAlgHom R 2 (Equiv.swap 0 1) =
      (Polynomial.aeval (-MvPolynomial.X (some (0 : Fin 1)) - MvPolynomial.X none)).comp
        (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toAlgHom := by
    apply MvPolynomial.algHom_ext; intro i
    have hi : i = 0 := Fin.ext (by omega); subst hi
    rw [permSubstAlgHom_X, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      MvPolynomial.uniqueAlgEquiv_apply]; simp [lambdaTuple_apply]
  rw [flipLambda_def, evalSubstOne_def, evalSubstPoly_def, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, halg]

/-- Canonical `R`-linear equivalence between conformal `2`-cochains `C^2(A, M)` and conformally
sesquilinear, skew-symmetric bilinear maps `A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] M)`. -/
noncomputable def cochainTwoEquiv :
    Cochain R A M 2 ≃ₗ[R] sesquiSkewBilinearSubmodule R A M where
  toFun f :=
    ⟨{ toFun := fun a ↦
         { toFun := fun b ↦ (polyTensorEquivMvOne R M).symm (f ![a, b])
           map_add' := fun b₁ b₂ ↦ by
             have hu (c : A) : Function.update ![a, b₁] 1 c = ![a, c] :=
               funext fun i ↦ by fin_cases i <;> rfl
             simpa [hu, map_add] using congrArg (polyTensorEquivMvOne R M).symm
               (f.map_update_add ![a, b₁] 1 b₁ b₂)
           map_smul' := fun r b ↦ by
             have hu (c : A) : Function.update ![a, b] 1 c = ![a, c] :=
               funext fun i ↦ by fin_cases i <;> rfl
             simpa [hu, map_smul] using congrArg (polyTensorEquivMvOne R M).symm
               (f.map_update_smul ![a, b] 1 r b) }
       map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by
         have hu (c : A) : Function.update ![a₁, b] 0 c = ![c, b] :=
           funext fun i ↦ by fin_cases i <;> rfl
         simpa [hu, map_add] using congrArg (polyTensorEquivMvOne R M).symm
           (f.map_update_add ![a₁, b] 0 a₁ a₂)
       map_smul' := fun r a ↦ LinearMap.ext fun b ↦ by
         have hu (c : A) : Function.update ![a, b] 0 c = ![c, b] :=
           funext fun i ↦ by fin_cases i <;> rfl
         simpa [hu, map_smul] using congrArg (polyTensorEquivMvOne R M).symm
           (f.map_update_smul ![a, b] 0 r a) },
     ⟨⟨fun a b ↦ by
         have h := f.map_partial 0 ![a, b]
         have hu : Function.update ![a, b] 0 (partialOp R A (![a, b] 0)) =
             ![partialOp R A a, b] := funext fun i ↦ by fin_cases i <;> rfl
         have hl : -lambdaTuple R 2 0 = -MvPolynomial.X (some 0) := by simp [lambdaTuple_apply]
         rw [hu, hl, map_neg, LinearMap.neg_apply, actPoly_X_some] at h
         simp only [LinearMap.coe_mk, AddHom.coe_mk]
         rw [h, map_neg, polyTensorEquivMvOne_symm_smul_X0, ← neg_smul],
       fun a b ↦ by
         have h := f.map_partial 1 ![a, b]
         have hu : Function.update ![a, b] 1 (partialOp R A (![a, b] 1)) =
             ![a, partialOp R A b] := funext fun i ↦ by fin_cases i <;> rfl
         have hl : -lambdaTuple R 2 1 =
             MvPolynomial.X (some (0 : Fin 1)) + MvPolynomial.X none := by
           simp [lambdaTuple_apply]; abel
         rw [hu, hl, map_add, LinearMap.add_apply, actPoly_X_some, actPoly_X_none] at h
         simp only [LinearMap.coe_mk, AddHom.coe_mk]
         rw [h, map_add, polyTensorEquivMvOne_symm_smul_X0,
           polyTensorEquivMvOne_symm_tensorPartial, add_comm]⟩,
      fun a b ↦ by
        have h := f.map_perm (Equiv.swap 0 1) ![a, b]
        have hcomp : ![a, b] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![b, a] :=
          funext fun i ↦ by fin_cases i <;> rfl
        rw [hcomp, Equiv.Perm.sign_swap (by decide), Units.neg_smul, one_smul] at h
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [h, map_neg, polyTensorEquivMvOne_symm_permSwap]⟩⟩
  invFun br :=
    Cochain.ofAdjacentSwap
      { toFun := fun x ↦ polyTensorEquivMvOne R M (br.1 (x 0) (x 1))
        map_update_add' := fun x i u v ↦ by fin_cases i <;> simp [map_add]
        map_update_smul' := fun x i r u ↦ by fin_cases i <;> simp [map_smul] }
      (fun a x ↦ by
        fin_cases a
        · change polyTensorEquivMvOne R M
              (br.1 (Function.update x 0 (partialOp R A (x 0)) 0)
                (Function.update x 0 (partialOp R A (x 0)) 1)) =
            actPoly R (Fin 1) M (-lambdaTuple R 2 0)
              (polyTensorEquivMvOne R M (br.1 (x 0) (x 1)))
          rw [Function.update_self, Function.update_of_ne (by decide), br.2.1.1]
          have hl : -lambdaTuple R 2 0 = -MvPolynomial.X (some 0) := by simp [lambdaTuple_apply]
          rw [hl, map_neg, LinearMap.neg_apply, actPoly_X_some]
          apply (polyTensorEquivMvOne R M).symm.injective
          rw [LinearEquiv.symm_apply_apply, map_neg, polyTensorEquivMvOne_symm_smul_X0,
            LinearEquiv.symm_apply_apply, neg_smul]
        · change polyTensorEquivMvOne R M
              (br.1 (Function.update x 1 (partialOp R A (x 1)) 0)
                (Function.update x 1 (partialOp R A (x 1)) 1)) =
            actPoly R (Fin 1) M (-lambdaTuple R 2 1)
              (polyTensorEquivMvOne R M (br.1 (x 0) (x 1)))
          rw [Function.update_of_ne (by decide), Function.update_self, br.2.1.2]
          have hl : -lambdaTuple R 2 1 =
              MvPolynomial.X (some (0 : Fin 1)) + MvPolynomial.X none := by
            simp [lambdaTuple_apply]; abel
          conv_rhs => rw [hl, map_add, LinearMap.add_apply, actPoly_X_some, actPoly_X_none]
          apply (polyTensorEquivMvOne R M).symm.injective
          rw [LinearEquiv.symm_apply_apply, map_add, polyTensorEquivMvOne_symm_smul_X0,
            polyTensorEquivMvOne_symm_tensorPartial, LinearEquiv.symm_apply_apply, add_comm])
      (fun i x ↦ by
        rw [Fin.eq_zero i]
        change polyTensorEquivMvOne R M (br.1 (x 0) (x 1)) =
          -evalSubst R M (permSubstAlgHom R 2 (Equiv.swap 0 1))
            (polyTensorEquivMvOne R M (br.1 (x 1) (x 0)))
        apply (polyTensorEquivMvOne R M).symm.injective
        rw [LinearEquiv.symm_apply_apply, map_neg, polyTensorEquivMvOne_symm_permSwap,
          LinearEquiv.symm_apply_apply]
        exact br.2.2 (x 0) (x 1))
  map_add' f g := Subtype.ext <| LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ by simp [map_add]
  map_smul' r f := Subtype.ext <| LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ by simp [map_smul]
  left_inv f := by
    ext x; have hx : ![x 0, x 1] = x := funext fun i ↦ by fin_cases i <;> rfl
    change polyTensorEquivMvOne R M ((polyTensorEquivMvOne R M).symm (f ![x 0, x 1])) = f x
    rw [LinearEquiv.apply_symm_apply, hx]
  right_inv br := Subtype.ext <| LinearMap.ext fun a ↦ LinearMap.ext fun b ↦
    (polyTensorEquivMvOne R M).symm_apply_apply (br.1 a b)

/-- Definitional unfolding of `LieConformal.cochainTwoEquiv`. -/
theorem cochainTwoEquiv_def (f : Cochain R A M 2) (a b : A) :
    (cochainTwoEquiv R A M f).1 a b = (polyTensorEquivMvOne R M).symm (f ![a, b]) := by rfl

/-- Forward evaluation of `LieConformal.cochainTwoEquiv`. -/
@[simp] theorem cochainTwoEquiv_apply (f : Cochain R A M 2) (a b : A) :
    (cochainTwoEquiv R A M f).1 a b = (polyTensorEquivMvOne R M).symm (f ![a, b]) := by rfl

/-- Inverse evaluation of `LieConformal.cochainTwoEquiv`. -/
@[simp] theorem cochainTwoEquiv_symm_apply (br : sesquiSkewBilinearSubmodule R A M)
    (x : Fin 2 → A) :
    (cochainTwoEquiv R A M).symm br x = polyTensorEquivMvOne R M (br.1 (x 0) (x 1)) := by rfl
end CochainTwo
end DegreeOneTwo
end CochainDefs

end LieConformal
