/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularityLifting.AdequateSubgroup.ThorneAdequacy
public import PaperLib.NumberTheory.GaloisDeformation.PolarizedGroup
public import PaperLib.NumberTheory.GaloisDeformation.PolarizedGroupDeformation
public import PaperLib.NumberTheory.Chebotarev.Representation
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Thorne Adequacy, Small-Index Permanence, and Chebotarev Supply of Auxiliary Primes

Following J. Thorne (*J. Inst. Math. Jussieu* **11** (2012), §2, Prop. 4.4) and the Guralnick–
Herzig–Taylor–Thorne Appendix, this module builds on `ThorneAdequacy`, `PolarizedGroup`,
`PolarizedGroupDeformation`, and `Chebotarev.Representation` to formalize Thorne's adequacy theory
over finite fields of characteristic $\ell \ge 2(n+1)$: adjoint $H^1$-splitting, regular-semisimple
spanning, monomial adequacy, explicit corestriction and permanence, Proposition 4.4, Chebotarev
supply of auxiliary Taylor–Wiles primes, polarized even-subgroup transfer, and sharpness examples.
-/

public section

open Polynomial Matrix
open Matrix (GeneralLinearGroup)
open NumberTheory.ModularityLifting.ThorneAdequacy
open PaperLib.GaloisDeformation
open scoped NumberField

namespace PaperLib.GaloisDeformation.ThornePatching

/-! ### Section 1: Characteristic `ℓ ≥ 2(n+1)`, Adjoint `H¹`-Splitting, Distinct Eigenvalues -/
section CharBoundAndSplitting
/-- If $2(n+1) \le \mathrm{ringChar}\,k$, then $\mathrm{ringChar}\,k$ is prime. -/
theorem prime_ringChar_of_two_mul_add_one_le {k : Type*} [Field k] {n : ℕ}
    (hchar : 2 * (n + 1) ≤ ringChar k) : Nat.Prime (ringChar k) :=
  (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right (by omega)
/-- If $1 \le n$ and $2(n+1) \le \mathrm{ringChar}\,k$, then $(n : k) \ne 0$. -/
theorem natCast_ne_zero_of_two_mul_add_one_le_ringChar {k : Type*} [Field k] {n : ℕ}
    (hn : 1 ≤ n) (hchar : 2 * (n + 1) ≤ ringChar k) : (n : k) ≠ 0 := fun h0 ↦ by
  have := Nat.le_of_dvd (by omega) ((ringChar.spec k n).mp h0); omega
/-- If $1 \le n$ and $2(n+1) \le \mathrm{ringChar}\,k$, then $(2 : k) \ne 0$. -/
theorem two_ne_zero_of_two_mul_add_one_le_ringChar {k : Type*} [Field k] {n : ℕ}
    (hn : 1 ≤ n) (hchar : 2 * (n + 1) ≤ ringChar k) : (2 : k) ≠ 0 := fun h0 ↦ by
  have := Nat.le_of_dvd (by decide) ((ringChar.spec k 2).mp (by simpa using h0)); omega
private theorem ringChar_not_dvd_natCard_units {k : Type*} [Field k] [Finite k] :
    ¬ ringChar k ∣ Nat.card kˣ := by
  classical
  let _ := Fintype.ofFinite k
  have hp : Nat.Prime (ringChar k) :=
    (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right fun h0 ↦ by
      let _ : CharP k 0 := h0 ▸ ringChar.charP k
      let _ : CharZero k := CharP.charP_to_charZero k; exact not_finite k
  let _ : Fact (Nat.Prime (ringChar k)) := ⟨hp⟩
  obtain ⟨r, _, hrcard⟩ := FiniteField.card k (ringChar k)
  intro hu; rw [Nat.card_eq_fintype_card] at hu
  have hk : ringChar k ∣ Fintype.card k := hrcard.symm ▸ dvd_pow_self _ r.pos.ne'
  have h1 : Fintype.card k - Fintype.card kˣ = 1 := by
    rw [Fintype.card_units]; have := Fintype.card_pos (α := k); omega
  exact hp.not_dvd_one (h1 ▸ Nat.dvd_sub hk hu)
/-- For any finite field $k$ with $2(n+1) \le \mathrm{ringChar}\,k$, $|k^\times| \ge 2n + 1$. -/
theorem two_mul_add_one_le_natCard_units {k : Type*} [Field k] [Finite k] {n : ℕ}
    (hchar : 2 * (n + 1) ≤ ringChar k) : 2 * n + 1 ≤ Nat.card kˣ := by
  classical
  let _ := Fintype.ofFinite k
  have hp := prime_ringChar_of_two_mul_add_one_le hchar
  let _ : Fact (Nat.Prime (ringChar k)) := ⟨hp⟩
  obtain ⟨r, _, hrcard⟩ := FiniteField.card k (ringChar k)
  have hpow : ringChar k ≤ (ringChar k) ^ (r : ℕ) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos r.pos
  rw [Nat.card_eq_fintype_card]
  have hu : Fintype.card kˣ + 1 = Fintype.card k := by
    rw [Fintype.card_units]; have := Fintype.card_pos (α := k); omega
  omega
/-- Lift an $R$-linear map on $1$-cocycles vanishing on principal coboundaries to $H^1(G, M)$. -/
@[expose] noncomputable def liftH1 {R G M N : Type*} [Ring R] [Monoid G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    [AddCommGroup N] [Module R N] (f : NumberTheory.oneCocycleSubmodule R G M →ₗ[R] N)
    (hf : ∀ m : M, f (NumberTheory.coboundaryToOneCocycleLinearMap R G M m) = 0) :
    NumberTheory.FirstCohomology G M →ₗ[R] N :=
  Submodule.liftQ ((NumberTheory.oneCoboundarySubmodule R G M).comap
    (NumberTheory.oneCocycleSubmodule R G M).subtype) f <| by
      rw [← NumberTheory.range_coboundaryToOneCocycleLinearMap]; rintro _ ⟨m, rfl⟩; exact hf m
/-- Vanishing criterion for `NumberTheory.firstCohomologyLinearMk R G M z`. -/
theorem firstCohomologyLinearMk_eq_zero_iff_exists {R G M : Type*} [Ring R] [Monoid G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    {z : NumberTheory.oneCocycleSubmodule R G M} :
    NumberTheory.firstCohomologyLinearMk R G M z = 0 ↔ ∃ m : M, ∀ g : G, z.1 g = g • m - m := by
  rw [NumberTheory.firstCohomologyLinearMk_apply, NumberTheory.firstCohomologyMk_eq_zero_iff_exists]

section EquivariantH1
variable {R G M N M₁ M₂ : Type*} [Ring R] [Monoid G]
  [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
  [AddCommGroup N] [Module R N] [DistribMulAction G N] [SMulCommClass G R N]
  [AddCommGroup M₁] [Module R M₁] [DistribMulAction G M₁] [SMulCommClass G R M₁]
  [AddCommGroup M₂] [Module R M₂] [DistribMulAction G M₂] [SMulCommClass G R M₂]
/-- Pushforward of $1$-cocycles along a $G$-equivariant $R$-linear map $f : M \to_R N$. -/
@[expose] def mapOneCocycleSubmodule (f : M →ₗ[R] N)
    (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    NumberTheory.oneCocycleSubmodule R G M →ₗ[R] NumberTheory.oneCocycleSubmodule R G N where
  toFun z := ⟨fun g ↦ f (z.1 g), fun g h ↦ by dsimp only; rw [z.2 g h, map_add, hf g (z.1 h)]⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add f _ _
  map_smul' c _ := Subtype.ext <| funext fun _ ↦ map_smul f c _
/-- Pushforward on `FirstCohomology` induced by a $G$-equivariant $R$-linear map. -/
@[expose] noncomputable def mapFirstCohomology (f : M →ₗ[R] N)
    (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    NumberTheory.FirstCohomology G M →ₗ[R] NumberTheory.FirstCohomology G N :=
  liftH1 ((NumberTheory.firstCohomologyLinearMk R G N).comp (mapOneCocycleSubmodule f hf))
    fun m ↦ firstCohomologyLinearMk_eq_zero_iff_exists.mpr ⟨f m, fun g ↦ by
      change f ((NumberTheory.coboundaryToOneCocycleLinearMap R G M m : G → M) g) = _
      rw [NumberTheory.coboundaryToOneCocycleLinearMap_apply_apply, map_sub, hf]⟩
/-- Evaluation of `mapFirstCohomology` on a cocycle class. -/
theorem mapFirstCohomology_mk (f : M →ₗ[R] N)
    (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) (z : NumberTheory.oneCocycleSubmodule R G M) :
    mapFirstCohomology f hf (NumberTheory.firstCohomologyLinearMk R G M z) =
      NumberTheory.firstCohomologyLinearMk R G N (mapOneCocycleSubmodule f hf z) := rfl
/-- $R$-linear isomorphism on `FirstCohomology` induced by a $G$-equivariant `e : M ≃ₗ[R] N`. -/
@[expose] noncomputable def mapFirstCohomologyOfLinearEquiv (e : M ≃ₗ[R] N)
    (he : ∀ (g : G) (m : M), e (g • m) = g • e m) :
    NumberTheory.FirstCohomology G M ≃ₗ[R] NumberTheory.FirstCohomology G N :=
  have he' : ∀ (g : G) (n : N), e.symm (g • n) = g • e.symm n := fun g n ↦
    e.injective <| by rw [e.apply_symm_apply, he, e.apply_symm_apply]
  LinearEquiv.ofLinearMap (mapFirstCohomology e.toLinearMap he)
    (mapFirstCohomology e.symm.toLinearMap he')
    (LinearMap.ext fun ξ ↦ by
      obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := R) ξ
      exact congrArg (NumberTheory.firstCohomologyLinearMk R G N)
        (Subtype.ext <| funext fun g ↦ e.apply_symm_apply (z.1 g)))
    (LinearMap.ext fun ξ ↦ by
      obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := R) ξ
      exact congrArg (NumberTheory.firstCohomologyLinearMk R G M)
        (Subtype.ext <| funext fun g ↦ e.symm_apply_apply (z.1 g)))
/-- Canonical isomorphism $H^1(G, M_1 \times M_2) \simeq_R H^1(G, M_1) \times H^1(G, M_2)$. -/
@[expose] noncomputable def firstCohomologyProdLinearEquiv :
    NumberTheory.FirstCohomology G (M₁ × M₂) ≃ₗ[R]
      NumberTheory.FirstCohomology G M₁ × NumberTheory.FirstCohomology G M₂ :=
  let toF := (mapFirstCohomology (G := G) (LinearMap.fst R M₁ M₂) fun _ _ ↦ rfl).prod
    (mapFirstCohomology (G := G) (LinearMap.snd R M₁ M₂) fun _ _ ↦ rfl)
  let invF := (mapFirstCohomology (G := G) (LinearMap.inl R M₁ M₂)
      fun g _ ↦ Prod.ext rfl (smul_zero g).symm).coprod
    (mapFirstCohomology (G := G) (LinearMap.inr R M₁ M₂)
      fun g _ ↦ Prod.ext (smul_zero g).symm rfl)
  LinearEquiv.ofLinearMap toF invF
    (LinearMap.ext fun ⟨ξ₁, ξ₂⟩ ↦ by
      obtain ⟨z₁, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := R) ξ₁
      obtain ⟨z₂, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := R) ξ₂
      refine Prod.ext ?_ ?_
      all_goals
        simp only [toF, invF, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coprod_apply,
          LinearMap.prod_apply, mapFirstCohomology_mk, ← map_add]
        exact congrArg (NumberTheory.firstCohomologyLinearMk R G _)
          (Subtype.ext <| funext fun g ↦ by simp [mapOneCocycleSubmodule]))
    (LinearMap.ext fun ξ ↦ by
      obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := R) ξ
      change NumberTheory.firstCohomologyLinearMk R G (M₁ × M₂) _ +
        NumberTheory.firstCohomologyLinearMk R G (M₁ × M₂) _ = _
      rw [← map_add]
      exact congrArg (NumberTheory.firstCohomologyLinearMk R G (M₁ × M₂)) (Subtype.ext <| funext
        fun g ↦ Prod.ext (add_zero _) (zero_add _)))
end EquivariantH1

section AdjointSplit
variable {k : Type*} [Field k] {n : ℕ} (H : Subgroup (GeneralLinearGroup (Fin n) k))
/-- $H$-equivariant splitting $\mathrm{Ad}(H) \simeq_k k \times \mathrm{ad}^0_n(k)$ when
$(n : k) \ne 0$. -/
@[expose] noncomputable def adjointModuleSplitEquiv (hn : (n : k) ≠ 0) :
    _root_.GaloisDeformation.AdjointModule H.subtype ≃ₗ[k] TrivialHMod k H × AdZeroHMod k n H where
  toFun X := (⟨X.toMatrix.trace⟩,
    ⟨X.toMatrix - ((n : k)⁻¹ * X.toMatrix.trace) • (1 : Matrix (Fin n) (Fin n) k), by
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        mul_comm ((n : k)⁻¹), mul_assoc, inv_mul_cancel₀ hn, mul_one, sub_self]⟩)
  invFun p := ⟨((n : k)⁻¹ * p.1.val) • (1 : Matrix (Fin n) (Fin n) k) + p.2.val⟩
  map_add' X Y := Prod.ext
    (TrivialHMod.ext <| by simp [_root_.GaloisDeformation.AdjointModule.toMatrix_add])
    (AdZeroHMod.ext <| by
      change (X + Y).toMatrix - ((n : k)⁻¹ * (X + Y).toMatrix.trace) • 1 =
        (X.toMatrix - _) + (Y.toMatrix - _)
      rw [_root_.GaloisDeformation.AdjointModule.toMatrix_add, Matrix.trace_add, mul_add, add_smul]
      abel)
  map_smul' c X := Prod.ext
    (TrivialHMod.ext <| by simp [_root_.GaloisDeformation.AdjointModule.toMatrix_smul])
    (AdZeroHMod.ext <| by
      change (c • X).toMatrix - ((n : k)⁻¹ * (c • X).toMatrix.trace) • 1 = c • (X.toMatrix - _)
      rw [_root_.GaloisDeformation.AdjointModule.toMatrix_smul, Matrix.trace_smul, smul_eq_mul,
        smul_sub, smul_smul, mul_left_comm])
  left_inv X := _root_.GaloisDeformation.AdjointModule.ext <| by
    change ((n : k)⁻¹ * X.toMatrix.trace) • 1 + (X.toMatrix - _) = X.toMatrix; abel
  right_inv p := by
    have htr : (((n : k)⁻¹ * p.1.val) • (1 : Matrix (Fin n) (Fin n) k) + p.2.val).trace = p.1.val :=
      by rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        p.2.trace_eq_zero, add_zero, smul_eq_mul, mul_comm ((n : k)⁻¹), mul_assoc,
        inv_mul_cancel₀ hn, mul_one]
    exact Prod.ext (TrivialHMod.ext htr) (AdZeroHMod.ext <| by
      change (((n : k)⁻¹ * p.1.val) • 1 + p.2.val) - ((n : k)⁻¹ * _) • 1 = p.2.val; rw [htr]; abel)
/-- $H$-equivariance of `adjointModuleSplitEquiv`. -/
theorem adjointModuleSplitEquiv_smul (hn : (n : k) ≠ 0) (h : H)
    (X : _root_.GaloisDeformation.AdjointModule H.subtype) :
    adjointModuleSplitEquiv H hn (h • X) = h • adjointModuleSplitEquiv H hn X := by
  have htr := _root_.GaloisDeformation.AdjointModule.trace_toMatrix_smul h X
  refine Prod.ext (TrivialHMod.ext <| by simp [adjointModuleSplitEquiv, htr]) (AdZeroHMod.ext <| by
    simp only [adjointModuleSplitEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.smul_snd, AdZeroHMod.val_conj_smul]
    rw [htr, _root_.GaloisDeformation.AdjointModule.smul_toMatrix, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Units.mul_inv]; rfl)
/-- **Exact adjoint $H^1$ splitting** $H^1(H, \mathrm{Ad}) \simeq_k H^1(H, k) \times
H^1(H, \mathrm{ad}^0_n(k))$ when $(n : k) \ne 0$. -/
@[expose] noncomputable def firstCohomologyAdjointSplitEquiv (hn : (n : k) ≠ 0) :
    NumberTheory.FirstCohomology H (_root_.GaloisDeformation.AdjointModule H.subtype) ≃ₗ[k]
      NumberTheory.FirstCohomology H (TrivialHMod k H) ×
        NumberTheory.FirstCohomology H (AdZeroHMod k n H) :=
  (mapFirstCohomologyOfLinearEquiv (adjointModuleSplitEquiv H hn)
    (adjointModuleSplitEquiv_smul H hn)).trans firstCohomologyProdLinearEquiv
/-- When $(n : k) \ne 0$, vanishing of $H^1(H, \mathrm{Ad})$ is equivalent to vanishing of
$H^1(H, k)$ and $H^1(H, \mathrm{ad}^0_n(k))$. -/
theorem subsingleton_firstCohomology_adjoint_iff (hn : (n : k) ≠ 0) :
    Subsingleton (NumberTheory.FirstCohomology H
        (_root_.GaloisDeformation.AdjointModule H.subtype)) ↔
      Subsingleton (NumberTheory.FirstCohomology H (TrivialHMod k H)) ∧
        Subsingleton (NumberTheory.FirstCohomology H (AdZeroHMod k n H)) := by
  rw [Equiv.subsingleton_congr (firstCohomologyAdjointSplitEquiv H hn).toEquiv]
  exact ⟨fun _ ↦ ⟨⟨fun a b ↦ congrArg Prod.fst (Subsingleton.elim
        (a, (0 : NumberTheory.FirstCohomology H (AdZeroHMod k n H))) (b, 0))⟩,
      ⟨fun a b ↦ congrArg Prod.snd (Subsingleton.elim
        ((0 : NumberTheory.FirstCohomology H (TrivialHMod k H)), a) (0, b))⟩⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩
end AdjointSplit

section RegularSemisimpleAndProjectors
variable {k : Type*} [Field k] {n : ℕ}
/-- Split regular semisimplicity: $A = P \mathrm{diag}(d) P^{-1}$ with injective $d$. -/
@[expose] def HasDistinctEigenvalues (A : Matrix (Fin n) (Fin n) k) : Prop :=
  ∃ (P : GeneralLinearGroup (Fin n) k) (d : Fin n → k),
    Function.Injective d ∧ A = P.val * Matrix.diagonal d * P⁻¹.val
private theorem separable_prod_X_sub_C (s : Finset k) : (∏ c ∈ s, (X - C c)).Separable := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine Polynomial.Separable.mul Polynomial.separable_X_sub_C ih
      (IsCoprime.prod_right fun c hc ↦ ⟨-C ((a - c)⁻¹), C ((a - c)⁻¹), by
        rw [show -C ((a - c)⁻¹) * (X - C a) + C ((a - c)⁻¹) * (X - C c) =
          C ((a - c)⁻¹ * (a - c)) by rw [map_mul, map_sub]; ring,
          inv_mul_cancel₀ (sub_ne_zero.mpr (fun (h : a = c) ↦ ha (h ▸ hc))), map_one]⟩)
private theorem aeval_conj_diagonal (P : GeneralLinearGroup (Fin n) k) (d : Fin n → k) (f : k[X]) :
    Polynomial.aeval (Matrix.toLin' (P.val * Matrix.diagonal d * P⁻¹.val)) f =
      Matrix.toLin' (P.val * Matrix.diagonal (fun i ↦ Polynomial.eval (d i) f) * P⁻¹.val) := by
  have hpow : ∀ m : ℕ, (P.val * Matrix.diagonal d * P⁻¹.val) ^ m =
      P.val * Matrix.diagonal (fun i ↦ d i ^ m) * P⁻¹.val := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P⁻¹.val P.val, Units.inv_mul, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      congr 3; funext i; exact (pow_succ (d i) m).symm
  refine Polynomial.induction_on' f (fun _ _ hp hq ↦ by
      rw [map_add, hp, hq, ← map_add, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 3; ext r c; by_cases h : r = c <;> simp [h, Polynomial.eval_add])
    fun m a ↦ by
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, ← Matrix.toLin'_pow, hpow m,
        smul_mul_assoc, one_mul, ← map_smul, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 3; ext r c; by_cases h : r = c <;> simp [h, Polynomial.eval_monomial]
/-- Every split diagonalizable matrix $P \mathrm{diag}(d) P^{-1}$ is semisimple. -/
theorem isSemisimple_of_conj_diagonal (P : GeneralLinearGroup (Fin n) k) (d : Fin n → k) :
    Module.End.IsSemisimple (Matrix.toLin' (P.val * Matrix.diagonal d * P⁻¹.val)) := by
  classical
  let s : Finset k := Finset.univ.image d
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (separable_prod_X_sub_C s).squarefree ?_
  rw [aeval_conj_diagonal]
  have hz : (fun i : Fin n ↦ Polynomial.eval (d i) (∏ c ∈ s, (X - C c))) = fun _ ↦ 0 :=
    funext fun i ↦ by
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (sub_self (d i))
  rw [hz, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul, map_zero]
/-- Every matrix with $n$ pairwise distinct eigenvalues over $k$ is semisimple. -/
theorem HasDistinctEigenvalues.isSemisimple {A : Matrix (Fin n) (Fin n) k}
    (hA : HasDistinctEigenvalues A) : Module.End.IsSemisimple (Matrix.toLin' A) := by
  rcases hA with ⟨P, d, _, rfl⟩; exact isSemisimple_of_conj_diagonal P d
/-- Matrices in $H \le \mathrm{GL}_n(k)$ with $n$ pairwise distinct eigenvalues over $k$. -/
@[expose] def regularSemisimpleCarrier (H : Subgroup (GeneralLinearGroup (Fin n) k)) :
    Set (Matrix (Fin n) (Fin n) k) := {A | ∃ h ∈ H, A = h.val ∧ HasDistinctEigenvalues A}
/-- `regularSemisimpleCarrier H` is a subset of `semisimpleSubgroupCarrier k n H`. -/
theorem regularSemisimpleCarrier_subset_semisimpleSubgroupCarrier
    (H : Subgroup (GeneralLinearGroup (Fin n) k)) :
    regularSemisimpleCarrier H ⊆ semisimpleSubgroupCarrier k n H :=
  fun _ ⟨h, hh, hA, hreg⟩ ↦ ⟨h, hh, hA, hreg.isSemisimple⟩
/-- Rank-one spectral projector $e_{P, i} = P E_{ii} P^{-1} \in M_n(k)$. -/
@[expose] def spectralProjector (P : GeneralLinearGroup (Fin n) k) (i : Fin n) :
    Matrix (Fin n) (Fin n) k := P.val * Matrix.single i i (1 : k) * P⁻¹.val
/-- Spectral decomposition $P\,\mathrm{diag}(d)\,P^{-1} = \sum_i d_i \, e_{P, i}$. -/
theorem conj_diagonal_eq_sum_spectralProjector (P : GeneralLinearGroup (Fin n) k)
    (d : Fin n → k) :
    P.val * Matrix.diagonal d * P⁻¹.val = ∑ i : Fin n, d i • spectralProjector P i := by
  have hdiag : Matrix.diagonal d = ∑ i : Fin n, d i • Matrix.single i i (1 : k) := by
    ext r c; rw [Matrix.sum_apply, Finset.sum_eq_single r]
    · by_cases h : r = c <;> simp [h]
    · intro b _ hb; simp [hb]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  rw [hdiag, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [spectralProjector, Matrix.mul_smul, Matrix.smul_mul]
/-- Every `spectralProjector P i` commutes with $P\,\mathrm{diag}(d)\,P^{-1}$. -/
theorem commute_conj_diagonal_spectralProjector (P : GeneralLinearGroup (Fin n) k) (d : Fin n → k)
    (i : Fin n) : (P.val * Matrix.diagonal d * P⁻¹.val) * spectralProjector P i =
      spectralProjector P i * (P.val * Matrix.diagonal d * P⁻¹.val) := by
  have hcomm : Matrix.diagonal d * Matrix.single i i (1 : k) =
      Matrix.single i i (1 : k) * Matrix.diagonal d := by
    ext r c; by_cases hr : r = i <;> by_cases hc : c = i <;>
      simp [Matrix.mul_diagonal, hr, hc, Ne.symm]
  simp only [spectralProjector, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P⁻¹.val P.val, Units.inv_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal d), hcomm, Matrix.mul_assoc,
    ← Matrix.mul_assoc P⁻¹.val P.val, Units.inv_mul, Matrix.one_mul]
/-- **Regular semisimple spanning adequacy criterion** for $H \le \mathrm{GL}_n(k)$. -/
theorem isThorneAdequate_of_span_regularSemisimple {H : Subgroup (GeneralLinearGroup (Fin n) k)}
    (h1 : Subsingleton (NumberTheory.FirstCohomology H (TrivialHMod k H)))
    (h2 : Subsingleton (NumberTheory.FirstCohomology H (AdZeroHMod k n H)))
    (hspan : Submodule.span k (regularSemisimpleCarrier H) = ⊤) : IsThorneAdequate k H where
  h1_trivial := h1; h1_adZero := h2
  span_semisimple_eq_top := eq_top_iff.mpr <| hspan ▸
    Submodule.span_mono (regularSemisimpleCarrier_subset_semisimpleSubgroupCarrier H)
/-- Trace nondegeneracy on $M_n(k)$ against any spanning set $S$. -/
theorem eq_zero_of_trace_mul_eq_zero_of_span_eq_top {S : Set (Matrix (Fin n) (Fin n) k)}
    (hspan : Submodule.span k S = ⊤) {X : Matrix (Fin n) (Fin n) k}
    (horth : ∀ Y ∈ S, (X * Y).trace = 0) : X = 0 := by
  let φ : Matrix (Fin n) (Fin n) k →ₗ[k] k :=
    ⟨⟨fun Y ↦ (X * Y).trace, fun _ _ ↦ by rw [Matrix.mul_add, Matrix.trace_add]⟩,
      fun _ _ ↦ by dsimp only; rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]⟩
  have htop : LinearMap.ker φ = ⊤ := eq_top_iff.mpr (hspan ▸ Submodule.span_le.mpr horth)
  ext i j
  have htr : (X * Matrix.single j i (1 : k)).trace = 0 := by
    change φ (Matrix.single j i (1 : k)) = 0; rw [← LinearMap.mem_ker, htop]; trivial
  rw [Matrix.zero_apply, ← htr, Matrix.trace, Finset.sum_eq_single i]
  · rw [Matrix.diag_apply, Matrix.mul_single_apply_same, mul_one]
  · intro a _ hai; rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hai]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
/-- **Spectral-projector separation**: if `regularSemisimpleCarrier H` spans $M_n(k)$, every
nonzero $X \in M_n(k)$ pairs nontrivially under trace with some `spectralProjector P i`. -/
theorem exists_regularSemisimple_spectralProjector_trace_ne_zero
    {H : Subgroup (GeneralLinearGroup (Fin n) k)}
    (hspan : Submodule.span k (regularSemisimpleCarrier H) = ⊤)
    {X : Matrix (Fin n) (Fin n) k} (hX : X ≠ 0) :
    ∃ (h : H) (P : GeneralLinearGroup (Fin n) k) (d : Fin n → k) (i : Fin n),
      Function.Injective d ∧ h.1.val = P.val * Matrix.diagonal d * P⁻¹.val ∧
        (X * spectralProjector P i).trace ≠ 0 := by
  by_contra hnone; apply hX
  refine eq_zero_of_trace_mul_eq_zero_of_span_eq_top hspan ?_
  rintro _ ⟨h, hh, rfl, ⟨P, d, hinj, hEq⟩⟩
  rw [hEq, conj_diagonal_eq_sum_spectralProjector, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    show (X * spectralProjector P i).trace = 0 by
      by_contra hne; exact hnone ⟨⟨h, hh⟩, P, d, i, hinj, hEq, hne⟩, mul_zero]
end RegularSemisimpleAndProjectors
end CharBoundAndSplitting

/-! ### Section 2: General-Rank `n` Spanning & Adequacy over Finite Fields (`ℓ ≥ 2(n+1)`) -/
section GeneralRankFiniteFields
/-- Diagonal matrix in $\mathrm{GL}_n(R)$ associated to $d : \mathrm{Fin}\,n \to R^\times$. -/
@[expose] def diagGL {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → Rˣ) :
    GeneralLinearGroup (Fin n) R :=
  ⟨Matrix.diagonal (fun i ↦ (d i).val), Matrix.diagonal (fun i ↦ (d i)⁻¹.val),
    by rw [Matrix.diagonal_mul_diagonal]; exact (Matrix.diagonal_one (n := Fin n) (α := R)) ▸
      congrArg Matrix.diagonal (funext fun i ↦ Units.mul_inv (d i)),
    by rw [Matrix.diagonal_mul_diagonal]; exact (Matrix.diagonal_one (n := Fin n) (α := R)) ▸
      congrArg Matrix.diagonal (funext fun i ↦ Units.inv_mul (d i))⟩
/-- Underlying matrix of `diagGL d`. -/
@[simp] theorem diagGL_val {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → Rˣ) :
    (diagGL d).val = Matrix.diagonal (fun i ↦ (d i).val) := rfl
/-- Explicit monomial matrix $P_\sigma \cdot \mathrm{diag}(d) \in \mathrm{GL}_n(R)$. -/
@[expose] def monomialGL {n : ℕ} {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin n))
    (d : Fin n → Rˣ) : GeneralLinearGroup (Fin n) R where
  val := Matrix.of fun i j ↦ if σ j = i then (d j).val else 0
  inv := Matrix.of fun i j ↦ if σ i = j then (d i)⁻¹.val else 0
  val_inv := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases h : i = j <;> simp [h, Units.mul_inv]
    · intro b _ hb
      simp [show σ b ≠ i from fun h ↦ hb (σ.injective (h.trans (σ.apply_symm_apply i).symm))]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  inv_val := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases h : i = j
      · subst h; simp [Units.inv_mul]
      · simp [h, show σ j ≠ σ i from fun h' ↦ h (σ.injective h').symm]
    · intro b _ hb; simp [Ne.symm hb]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
/-- Entry formula for `monomialGL σ d`. -/
@[simp] theorem monomialGL_val_apply {n : ℕ} {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin n))
    (d : Fin n → Rˣ) (i j : Fin n) :
    (monomialGL σ d).val i j = if σ j = i then (d j).val else 0 := rfl
/-- Identity law for `monomialGL`. -/
@[simp] theorem monomialGL_one {n : ℕ} {R : Type*} [CommRing R] :
    monomialGL (1 : Equiv.Perm (Fin n)) (fun _ ↦ (1 : Rˣ)) = 1 :=
  Units.ext <| Matrix.ext fun _ _ ↦ by simp [monomialGL, Matrix.one_apply, eq_comm]
/-- Multiplication law for `monomialGL`. -/
theorem monomialGL_mul {n : ℕ} {R : Type*} [CommRing R]
    (σ₁ σ₂ : Equiv.Perm (Fin n)) (d₁ d₂ : Fin n → Rˣ) :
    monomialGL σ₁ d₁ * monomialGL σ₂ d₂ = monomialGL (σ₁ * σ₂) (fun j ↦ d₁ (σ₂ j) * d₂ j) := by
  apply Units.ext; ext i j
  simp only [Units.val_mul, Matrix.mul_apply, monomialGL_val_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (σ₂ j)]
  · by_cases h : σ₁ (σ₂ j) = i <;> simp [h]
  · intro b _ hb; simp [Ne.symm hb]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))
/-- Inversion law for `monomialGL`. -/
theorem monomialGL_inv {n : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin n)) (d : Fin n → Rˣ) :
    (monomialGL σ d)⁻¹ = monomialGL σ⁻¹ (fun j ↦ (d (σ⁻¹ j))⁻¹) := by
  apply inv_eq_of_mul_eq_one_right; rw [monomialGL_mul]
  have h1 : (fun j ↦ d (σ⁻¹ j) * (d (σ⁻¹ j))⁻¹) = fun _ ↦ 1 := funext fun j ↦ mul_inv_cancel _
  rw [mul_inv_cancel, h1, monomialGL_one]
/-- Full monomial (Weyl–torus) subgroup $W_n(k) = S_n \ltimes (k^\times)^n \le \mathrm{GL}_n(k)$. -/
@[expose] def monomialSubgroup (n : ℕ) (k : Type*) [Field k] :
    Subgroup (GeneralLinearGroup (Fin n) k) where
  carrier := {g | ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → kˣ), g = monomialGL σ d}
  one_mem' := ⟨1, fun _ ↦ 1, monomialGL_one.symm⟩
  mul_mem' := by rintro _ _ ⟨σ₁, d₁, rfl⟩ ⟨σ₂, d₂, rfl⟩; exact ⟨_, _, monomialGL_mul _ _ _ _⟩
  inv_mem' := by rintro _ ⟨σ, d, rfl⟩; exact ⟨_, _, monomialGL_inv _ _⟩
/-- Exact cardinality $|W_n(k)| = n! \cdot |k^\times|^n$ of `monomialSubgroup n k`. -/
theorem natCard_monomialSubgroup {k : Type*} [Field k] [Finite k] (n : ℕ) :
    Nat.card (monomialSubgroup n k) = n.factorial * (Nat.card kˣ) ^ n := by
  classical
  let _ := Fintype.ofFinite k
  let e : Equiv.Perm (Fin n) × (Fin n → kˣ) ≃ monomialSubgroup n k :=
    Equiv.ofBijective (fun p ↦ ⟨monomialGL p.1 p.2, ⟨p.1, p.2, rfl⟩⟩)
      ⟨fun ⟨σ₁, d₁⟩ ⟨σ₂, d₂⟩ h ↦ by
          have hm := congrArg (fun x : monomialSubgroup n k ↦ x.1.val) h
          have hσ : σ₁ = σ₂ := Equiv.ext fun j ↦ by
            have hj := congrFun (congrFun hm (σ₁ j)) j
            simp only [monomialGL_val_apply, ↓reduceIte] at hj
            by_contra hne
            rw [ite_eq_right_iff.mpr (fun he ↦ False.elim (hne he.symm))] at hj
            exact (d₁ j).ne_zero hj
          subst hσ; exact Prod.ext rfl (funext fun j ↦ Units.ext <| by
            simpa only [monomialGL_val_apply, ↓reduceIte] using congrFun (congrFun hm (σ₁ j)) j),
        fun ⟨_, σ, d, h⟩ ↦ ⟨(σ, d), Subtype.ext h.symm⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
/-- Over any finite field $k$ with $2(n+1) \le \mathrm{ringChar}\,k$, $|W_n(k)| \ne 0$ in $k$. -/
theorem card_monomialSubgroup_ne_zero {k : Type*} [Field k] [Finite k] {n : ℕ}
    (hchar : 2 * (n + 1) ≤ ringChar k) : ((Nat.card (monomialSubgroup n k) : ℕ) : k) ≠ 0 := by
  rw [natCard_monomialSubgroup, Nat.cast_mul, Nat.cast_pow]
  have hp := prime_ringChar_of_two_mul_add_one_le hchar
  refine mul_ne_zero (fun h0 ↦ ?_) (pow_ne_zero n fun h0 ↦
    ringChar_not_dvd_natCard_units ((ringChar.spec k _).mp h0))
  exact Nat.not_lt_of_ge ((Nat.Prime.dvd_factorial hp).mp ((ringChar.spec k _).mp h0)) (by omega)
private theorem span_eq_top_of_single_mem {k : Type*} [CommRing k] {n : ℕ}
    {W : Submodule k (Matrix (Fin n) (Fin n) k)}
    (h : ∀ i j : Fin n, Matrix.single i j (1 : k) ∈ W) : W = ⊤ :=
  eq_top_iff.mpr fun A _ ↦ by
    rw [Matrix.matrix_eq_sum_single A]
    refine Submodule.sum_mem W fun i _ ↦ Submodule.sum_mem W fun j _ ↦ ?_
    exact (show A i j • Matrix.single i j (1 : k) = Matrix.single i j (A i j) by
      ext r c; simp [Matrix.single_apply]) ▸ Submodule.smul_mem W (A i j) (h i j)
/-- Over any field $k$ with $(2 : k) \ne 0$, `monomialSubgroup n k` spans $M_n(k)$. -/
theorem span_monomialSubgroup_eq_top {k : Type*} [Field k] {n : ℕ} (h2 : (2 : k) ≠ 0) :
    Submodule.span k
      {A : Matrix (Fin n) (Fin n) k | ∃ h ∈ monomialSubgroup n k, A = h.val} = ⊤ := by
  refine span_eq_top_of_single_mem fun i j ↦ ?_
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  let g₁ := monomialGL σ (fun _ ↦ (1 : kˣ))
  let g₂ := monomialGL σ (Function.update (fun _ ↦ (1 : kˣ)) j (-1))
  have hdiff : g₁.val - g₂.val = (2 : k) • Matrix.single i j (1 : k) := by
    ext r c; simp only [g₁, g₂, σ, Matrix.sub_apply, Matrix.smul_apply, monomialGL_val_apply,
      Matrix.single_apply, smul_eq_mul]
    by_cases hcj : c = j
    · subst hcj; simp only [Equiv.swap_apply_right, Function.update_self, Units.val_one,
        Units.val_neg, and_true]
      by_cases hri : i = r
      · subst hri; simp; ring
      · simp [hri]
    · simp [hcj, Ne.symm hcj]
  exact (show Matrix.single i j (1 : k) = (2 : k)⁻¹ • (g₁.val - g₂.val) by
    rw [hdiff, smul_smul, inv_mul_cancel₀ h2, one_smul]) ▸ Submodule.smul_mem _ _ (sub_mem
    (Submodule.subset_span ⟨g₁, ⟨σ, _, rfl⟩, rfl⟩) (Submodule.subset_span ⟨g₂, ⟨σ, _, rfl⟩, rfl⟩))
/-- **Unconditional Thorne adequacy of `monomialSubgroup n k`** for all $n \ge 1$ and finite
fields $k$ with $2(n+1) \le \mathrm{ringChar}\,k$. -/
theorem isThorneAdequate_monomialSubgroup {k : Type*} [Field k] [Finite k] {n : ℕ}
    (hn : 1 ≤ n) (hchar : 2 * (n + 1) ≤ ringChar k) :
    IsThorneAdequate k (monomialSubgroup n k) := by
  let _ : Fintype (monomialSubgroup n k) := Fintype.ofFinite _
  have hcard : ((Fintype.card (monomialSubgroup n k) : ℕ) : k) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card]; exact card_monomialSubgroup_ne_zero hchar
  exact isThorneAdequate_of_card_ne_zero_of_span_eq_top (monomialSubgroup n k) hcard
    (span_monomialSubgroup_eq_top (two_ne_zero_of_two_mul_add_one_le_ringChar hn hchar))
/-- **General-rank $n$ regular-semisimple spanning of $M_n(k)$ by $\mathrm{GL}_n(k)$** over any
finite field $k$ with $2(n+1) \le \mathrm{ringChar}\,k$. -/
theorem span_regularSemisimple_top_eq_top {k : Type*} [Field k] [Finite k] {n : ℕ}
    (hchar : 2 * (n + 1) ≤ ringChar k) :
    Submodule.span k
      (regularSemisimpleCarrier (⊤ : Subgroup (GeneralLinearGroup (Fin n) k))) = ⊤ := by
  classical
  let _ := Fintype.ofFinite k
  have hcard := two_mul_add_one_le_natCard_units hchar; rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := kˣ)
    (by rw [Fintype.card_fin]; omega)
  let d : Fin n → kˣ := fun r ↦ emb r
  have hval_inj : Function.Injective (fun r ↦ (d r : k)) := fun _ _ h ↦ emb.injective (Units.ext h)
  let D := diagGL d
  have hD_mem : D.val ∈ Submodule.span k
      (regularSemisimpleCarrier (⊤ : Subgroup (GeneralLinearGroup (Fin n) k))) :=
    Submodule.subset_span
      ⟨D, Subgroup.mem_top D, rfl, ⟨1, fun r ↦ (d r : k), hval_inj, by simp [D]⟩⟩
  refine span_eq_top_of_single_mem fun a b ↦ ?_
  by_cases hab : a = b
  · subst hab
    obtain ⟨c, hc_not⟩ : ∃ c : kˣ, c ∉ Finset.univ.image d := by
      by_contra h; push Not at h
      have h1 := Finset.card_le_card (s := Finset.univ) (t := Finset.univ.image d) (fun u _ ↦ h u)
      have h2 : (Finset.univ.image d).card ≤ n := le_trans Finset.card_image_le (by simp)
      rw [Finset.card_univ] at h1; omega
    let d' : Fin n → kˣ := Function.update d a c
    have hd'_inj : Function.Injective (fun r ↦ (d' r : k)) := fun x y hxy ↦ by
      have hu := Units.ext hxy; by_cases hx : x = a <;> by_cases hy : y = a
      · exact hx.trans hy.symm
      · subst hx; simp only [d', Function.update_self, Function.update_of_ne hy] at hu
        exact False.elim (hc_not (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, hu.symm⟩))
      · subst hy; simp only [d', Function.update_self, Function.update_of_ne hx] at hu
        exact False.elim (hc_not (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hu⟩))
      · simp only [d', Function.update_of_ne hx, Function.update_of_ne hy] at hu
        exact emb.injective hu
    have hdiff : (diagGL d').val - D.val = ((c : k) - (d a : k)) • Matrix.single a a (1 : k) := by
      ext r s; simp only [D, diagGL_val, Matrix.sub_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, d']
      by_cases hrs : r = s
      · subst hrs; by_cases hra : r = a <;> simp [hra, Ne.symm]
      · simp [hrs, show ¬ (a = r ∧ a = s) from fun h ↦ hrs (h.1.symm.trans h.2)]
    exact (show Matrix.single a a (1 : k) = ((c : k) - (d a : k))⁻¹ • ((diagGL d').val - D.val) by
      rw [hdiff, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr fun h ↦
        hc_not (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, Units.ext h.symm⟩)), one_smul]) ▸
      Submodule.smul_mem _ _ (sub_mem (Submodule.subset_span ⟨diagGL d', Subgroup.mem_top _, rfl,
        ⟨1, fun r ↦ (d' r : k), hd'_inj, by simp⟩⟩) hD_mem)
  · have hEE : Matrix.single a b (1 : k) * Matrix.single a b (1 : k) = 0 := by
      ext r c; simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with h1 h2
      · exact (hab (h2.1.trans h1.2.symm)).elim
      all_goals simp
    let T : GeneralLinearGroup (Fin n) k :=
      ⟨1 + Matrix.single a b (1 : k), 1 - Matrix.single a b (1 : k),
        by simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hEE]; abel,
        by simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hEE]; abel⟩
    let C := T * D * T⁻¹
    have hDE : D.val * Matrix.single a b (1 : k) = (d a : k) • Matrix.single a b (1 : k) := by
      ext r c; simp only [D, diagGL_val, Matrix.diagonal_mul, Matrix.smul_apply,
        Matrix.single_apply, smul_eq_mul]
      by_cases hr : a = r <;> by_cases hc : b = c <;> simp [hr, hc]
    have hED : Matrix.single a b (1 : k) * D.val = (d b : k) • Matrix.single a b (1 : k) := by
      ext r c; simp only [D, diagGL_val, Matrix.mul_diagonal, Matrix.smul_apply,
        Matrix.single_apply, smul_eq_mul]
      by_cases hr : a = r <;> by_cases hc : b = c <;> simp [hr, hc]
    have hmul : (D.val + ((d b : k) - (d a : k)) • Matrix.single a b (1 : k)) * T.val =
        T.val * D.val := by
      change (D.val + ((d b : k) - (d a : k)) • Matrix.single a b (1 : k)) *
          (1 + Matrix.single a b (1 : k)) = (1 + Matrix.single a b (1 : k)) * D.val
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, hEE, smul_zero, add_zero,
        hDE, hED, add_assoc, ← add_smul, add_sub_cancel]
    have hsub : C.val - D.val = ((d b : k) - (d a : k)) • Matrix.single a b (1 : k) := by
      rw [show C.val = D.val + ((d b : k) - (d a : k)) • Matrix.single a b (1 : k) by
        rw [← Matrix.mul_one C.val, ← Units.mul_inv T, ← Matrix.mul_assoc,
          show C.val * T.val = T.val * D.val from
            congrArg Units.val (inv_mul_cancel_right (T * D) T),
          ← hmul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one], add_sub_cancel_left]
    exact (show Matrix.single a b (1 : k) = ((d b : k) - (d a : k))⁻¹ • (C.val - D.val) by
      rw [hsub, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (hval_inj.ne (Ne.symm hab))),
        one_smul]) ▸ Submodule.smul_mem _ _ (sub_mem
        (Submodule.subset_span ⟨C, Subgroup.mem_top C, rfl, ⟨T, fun r ↦ (d r : k), hval_inj, rfl⟩⟩)
        hD_mem)
end GeneralRankFiniteFields

/-! ### Section 3: Corestriction, Exact Inflation–Restriction, Small-Index Permanence -/
section TransferAndPermanence

section RestrictionCorestriction
variable (R : Type*) {G : Type*} (M : Type*) [Ring R] [Group G]
  [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
/-- Restriction of $1$-cocycles from $G$ to a subgroup $N \le G$. -/
@[expose] def restrictionCocycle (N : Subgroup G) :
    NumberTheory.oneCocycleSubmodule R G M →ₗ[R] NumberTheory.oneCocycleSubmodule R N M where
  toFun z := ⟨fun n ↦ z.1 n.1, fun n₁ n₂ ↦ z.2 n₁.1 n₂.1⟩
  map_add' _ _ := Subtype.ext rfl; map_smul' _ _ := Subtype.ext rfl
/-- Restriction linear map $\mathrm{res}^G_N : H^1(G, M) \to_R H^1(N, M)$ for any $N \le G$. -/
@[expose] noncomputable def restrictionH1 (N : Subgroup G) :
    NumberTheory.FirstCohomology G M →ₗ[R] NumberTheory.FirstCohomology N M :=
  liftH1 ((NumberTheory.firstCohomologyLinearMk R N M).comp (restrictionCocycle R M N)) fun m ↦
    firstCohomologyLinearMk_eq_zero_iff_exists.mpr ⟨m, fun n ↦
      NumberTheory.coboundaryToOneCocycleLinearMap_apply_apply m n.1⟩
/-- Evaluation of `restrictionH1` on a cocycle class. -/
theorem restrictionH1_mk (N : Subgroup G) (z : NumberTheory.oneCocycleSubmodule R G M) :
    restrictionH1 R M N (NumberTheory.firstCohomologyLinearMk R G M z) =
      NumberTheory.firstCohomologyLinearMk R N M (restrictionCocycle R M N z) := rfl
/-- Schreier coset factor $(\overline{g q})^{-1} g \overline{q} \in N$ for $q \in G / N$. -/
@[expose] noncomputable def cosetFactor {N : Subgroup G} (g : G) (q : G ⧸ N) : N :=
  ⟨(Quotient.out (g • q))⁻¹ * g * Quotient.out q, by
    rw [mul_assoc, ← QuotientGroup.eq]
    have h1 : (QuotientGroup.mk (Quotient.out (g • q)) : G ⧸ N) = g • q := Quotient.out_eq' (g • q)
    have h2 : (QuotientGroup.mk (Quotient.out q) : G ⧸ N) = q := Quotient.out_eq' q
    change (QuotientGroup.mk (Quotient.out (g • q)) : G ⧸ N) =
      g • (QuotientGroup.mk (Quotient.out q) : G ⧸ N); rw [h1, h2]⟩
private theorem out_mul_cosetFactor {N : Subgroup G} (g : G) (q : G ⧸ N) :
    Quotient.out (g • q) * (cosetFactor g q : G) = g * Quotient.out q := by
  simp [cosetFactor, mul_assoc]
private theorem cosetFactor_mul {N : Subgroup G} (g₁ g₂ : G) (q : G ⧸ N) :
    cosetFactor (g₁ * g₂) q = cosetFactor g₁ (g₂ • q) * cosetFactor g₂ q :=
  Subtype.ext <| by
    change (Quotient.out ((g₁ * g₂) • q))⁻¹ * (g₁ * g₂) * Quotient.out q = _
    rw [mul_smul]; dsimp [cosetFactor]; group
/-- Transfer (corestriction) on $1$-cocycles $\mathrm{cor}^G_N : Z^1(N, M) \to_R Z^1(G, M)$. -/
@[expose] noncomputable def corestrictionCocycle (N : Subgroup G) [Fintype (G ⧸ N)] :
    NumberTheory.oneCocycleSubmodule R N M →ₗ[R] NumberTheory.oneCocycleSubmodule R G M where
  toFun z := ⟨fun g ↦ ∑ q : G ⧸ N, Quotient.out (g • q) • z.1 (cosetFactor g q), fun g₁ g₂ ↦ by
    dsimp only
    have hsum : (∑ q : G ⧸ N, Quotient.out ((g₁ * g₂) • q) • z.1 (cosetFactor (g₁ * g₂) q)) =
        (∑ q : G ⧸ N, Quotient.out (g₁ • (g₂ • q)) • z.1 (cosetFactor g₁ (g₂ • q))) +
          ∑ q : G ⧸ N, g₁ • (Quotient.out (g₂ • q) • z.1 (cosetFactor g₂ q)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [mul_smul, cosetFactor_mul, z.2, smul_add]; congr 1
      change Quotient.out (g₁ • (g₂ • q)) •
        ((cosetFactor g₁ (g₂ • q) : G) • z.1 (cosetFactor g₂ q)) = _
      rw [← mul_smul, ← mul_smul, mul_smul g₁ g₂ q, out_mul_cosetFactor, mul_smul]
    rw [hsum, ← Finset.smul_sum]; congr 1
    exact Fintype.sum_equiv (MulAction.toPerm g₂) _ _ (fun _ ↦ rfl)⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ by simp [Finset.sum_add_distrib, smul_add]
  map_smul' r _ := Subtype.ext <| funext fun _ ↦ by
    simp only [RingHom.id_apply, Finset.smul_sum, Submodule.coe_smul_of_tower, Pi.smul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ r _
/-- **Explicit corestriction (transfer)** $\mathrm{cor}^G_N : H^1(N, M) \to_R H^1(G, M)$. -/
@[expose] noncomputable def corestrictionH1 (N : Subgroup G) [Fintype (G ⧸ N)] :
    NumberTheory.FirstCohomology N M →ₗ[R] NumberTheory.FirstCohomology G M :=
  liftH1 ((NumberTheory.firstCohomologyLinearMk R G M).comp (corestrictionCocycle R M N)) fun m ↦
    firstCohomologyLinearMk_eq_zero_iff_exists.mpr ⟨∑ q : G ⧸ N, Quotient.out q • m, fun g ↦ by
      have hreidx : ∑ q : G ⧸ N, Quotient.out q • m = ∑ q : G ⧸ N, Quotient.out (g • q) • m :=
        (Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun _ ↦ rfl)).symm
      change ∑ q : G ⧸ N, Quotient.out (g • q) •
          ((NumberTheory.coboundaryToOneCocycleLinearMap R N M m : N → M) (cosetFactor g q)) =
        g • (∑ q : G ⧸ N, Quotient.out q • m) - ∑ q : G ⧸ N, Quotient.out q • m
      nth_rw 2 [hreidx]; rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [NumberTheory.coboundaryToOneCocycleLinearMap_apply_apply]
      change Quotient.out (g • q) • ((cosetFactor g q : G) • m - m) = _
      rw [smul_sub, ← mul_smul, out_mul_cosetFactor, mul_smul]⟩
/-- **Corestriction–Restriction Transfer Formula**:
$\mathrm{cor}^G_N(\mathrm{res}^G_N(\xi)) = [G : N] \cdot \xi$ in $H^1(G, M)$. -/
theorem corestrictionH1_comp_restrictionH1 (N : Subgroup G) [Fintype (G ⧸ N)]
    (ξ : NumberTheory.FirstCohomology G M) :
    corestrictionH1 R M N (restrictionH1 R M N ξ) = ((Fintype.card (G ⧸ N) : ℕ) : R) • ξ := by
  obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := R) ξ
  rw [restrictionH1_mk]
  change NumberTheory.firstCohomologyLinearMk R G M
      (corestrictionCocycle R M N (restrictionCocycle R M N z)) =
    NumberTheory.firstCohomologyLinearMk R G M (((Fintype.card (G ⧸ N) : ℕ) : R) • z)
  rw [← sub_eq_zero, ← map_sub, firstCohomologyLinearMk_eq_zero_iff_exists]
  refine ⟨∑ q : G ⧸ N, z.1 (Quotient.out q), fun g ↦ ?_⟩
  have hreidx : ∑ q : G ⧸ N, z.1 (Quotient.out q) = ∑ q : G ⧸ N, z.1 (Quotient.out (g • q)) :=
    (Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun _ ↦ rfl)).symm
  have hterm : ∀ q : G ⧸ N, Quotient.out (g • q) • z.1 (cosetFactor g q : G) =
      z.1 g + g • z.1 (Quotient.out q) - z.1 (Quotient.out (g • q)) := fun q ↦ by
    have h1 := z.2 (Quotient.out (g • q)) (cosetFactor g q : G)
    rw [out_mul_cosetFactor, z.2 g (Quotient.out q)] at h1; exact eq_sub_of_add_eq' h1.symm
  change (∑ q : G ⧸ N, Quotient.out (g • q) • z.1 (cosetFactor g q : G)) -
      ((Fintype.card (G ⧸ N) : ℕ) : R) • z.1 g =
    g • (∑ q : G ⧸ N, z.1 (Quotient.out q)) - ∑ q : G ⧸ N, z.1 (Quotient.out q)
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul R (Fintype.card (G ⧸ N)) (z.1 g), ← Finset.smul_sum, ← hreidx]; abel
end RestrictionCorestriction

section FieldTransfer
variable {k G M : Type*} [Field k] [Group G]
  [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
/-- **Injectivity of restriction for arbitrary coprime-index subgroups** $N \le G$. -/
theorem injective_restrictionH1_of_index_ne_zero (N : Subgroup G) [Finite (G ⧸ N)]
    (hidx : ((N.index : ℕ) : k) ≠ 0) : Function.Injective (restrictionH1 k M N) := by
  let _ := Fintype.ofFinite (G ⧸ N)
  have hcard : ((Fintype.card (G ⧸ N) : ℕ) : k) ≠ 0 := by
    rwa [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
  intro ξ₁ ξ₂ hEq
  have h1 := congrArg (((Fintype.card (G ⧸ N) : ℕ) : k)⁻¹ • ·)
    (congrArg (corestrictionH1 k M N) hEq)
  rw [corestrictionH1_comp_restrictionH1, corestrictionH1_comp_restrictionH1] at h1
  simpa [smul_smul, inv_mul_cancel₀ hcard] using h1
/-- **Upward permanence of $H^1$-vanishing under arbitrary coprime-index subgroups**. -/
theorem subsingleton_firstCohomology_of_subgroup_index_ne_zero (N : Subgroup G) [Finite (G ⧸ N)]
    (hidx : ((N.index : ℕ) : k) ≠ 0) (hN : Subsingleton (NumberTheory.FirstCohomology N M)) :
    Subsingleton (NumberTheory.FirstCohomology G M) :=
  (injective_restrictionH1_of_index_ne_zero (k := k) (M := M) N hidx).subsingleton
end FieldTransfer

section UpwardAdequacyPermanence
variable {k : Type*} [Field k] {n : ℕ}
private theorem subsingleton_firstCohomology_of_equiv {G₁ G₂ M₁ M₂ : Type*}
    [Group G₁] [Group G₂] [AddCommGroup M₁] [Module k M₁] [DistribMulAction G₁ M₁]
    [SMulCommClass G₁ k M₁] [AddCommGroup M₂] [Module k M₂] [DistribMulAction G₂ M₂]
    [SMulCommClass G₂ k M₂] (eG : G₁ ≃* G₂) (eM : M₁ ≃ₗ[k] M₂)
    (hsmul : ∀ (g : G₁) (m : M₁), eM (g • m) = eG g • eM m)
    [Subsingleton (NumberTheory.FirstCohomology G₂ M₂)] :
    Subsingleton (NumberTheory.FirstCohomology G₁ M₁) :=
  subsingleton_of_forall_eq 0 fun ξ ↦ by
    obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := k) ξ
    let z₂ : NumberTheory.oneCocycleSubmodule k G₂ M₂ :=
      ⟨fun x ↦ eM (z.1 (eG.symm x)), fun x y ↦ by
        dsimp only; rw [map_mul, z.2, map_add, hsmul, eG.apply_symm_apply]⟩
    obtain ⟨m₂, hm₂⟩ := firstCohomologyLinearMk_eq_zero_iff_exists.mp
      (Subsingleton.elim (NumberTheory.firstCohomologyLinearMk k G₂ M₂ z₂) 0)
    refine firstCohomologyLinearMk_eq_zero_iff_exists.mpr ⟨eM.symm m₂, fun g ↦ eM.injective ?_⟩
    rw [map_sub, hsmul, eM.apply_symm_apply]; simpa [z₂, eG.symm_apply_apply] using hm₂ (eG g)
/-- **Upward permanence of Thorne adequacy under arbitrary coprime-index subgroups**. -/
theorem isThorneAdequate_of_le_of_index_ne_zero
    {N H : Subgroup (GeneralLinearGroup (Fin n) k)} (hle : N ≤ H)
    [Finite (H ⧸ N.subgroupOf H)] (hidx : (((N.subgroupOf H).index : ℕ) : k) ≠ 0)
    (hN : IsThorneAdequate k N) : IsThorneAdequate k H := by
  let eNH : N.subgroupOf H ≃* N :=
    ⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x ↦ ⟨⟨x.1, hle x.2⟩, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩
  let eT : TrivialHMod k H ≃ₗ[k] TrivialHMod k N :=
    ⟨⟨⟨fun x ↦ ⟨x.val⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun x ↦ ⟨x.val⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eA : AdZeroHMod k n H ≃ₗ[k] AdZeroHMod k n N :=
    ⟨⟨⟨fun x ↦ ⟨x.val, x.trace_eq_zero⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      fun x ↦ ⟨x.val, x.trace_eq_zero⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have _ := hN.h1_trivial; have _ := hN.h1_adZero
  exact ⟨subsingleton_firstCohomology_of_subgroup_index_ne_zero (N.subgroupOf H) hidx
      (subsingleton_firstCohomology_of_equiv eNH eT fun _ _ ↦ rfl),
    subsingleton_firstCohomology_of_subgroup_index_ne_zero (N.subgroupOf H) hidx
      (subsingleton_firstCohomology_of_equiv eNH eA fun _ _ ↦ rfl),
    eq_top_iff.mpr <| hN.span_semisimple_eq_top ▸
      Submodule.span_mono fun _ ⟨h, hh, hEq, hss⟩ ↦ ⟨h, hle hh, hEq, hss⟩⟩
/-- **Small-index permanence of Thorne adequacy** when $0 < [H : N] < \mathrm{ringChar}\,k$. -/
theorem isThorneAdequate_of_le_of_index_lt_ringChar
    {N H : Subgroup (GeneralLinearGroup (Fin n) k)} (hle : N ≤ H)
    (hpos : 0 < (N.subgroupOf H).index) (hlt : (N.subgroupOf H).index < ringChar k)
    (hN : IsThorneAdequate k N) : IsThorneAdequate k H := by
  let _ : Finite (H ⧸ N.subgroupOf H) :=
    Nat.finite_of_card_ne_zero (by rw [← Subgroup.index_eq_card]; omega)
  exact isThorneAdequate_of_le_of_index_ne_zero hle (fun h0 ↦ by
    have := Nat.le_of_dvd hpos ((ringChar.spec k _).mp h0); omega) hN
end UpwardAdequacyPermanence

section InflationRestriction
variable (R : Type*) {G : Type*} (M : Type*) [Ring R] [Group G]
  [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
/-- Induced action of $G / N$ on the $N$-invariant submodule $M^N$ for $N \trianglelefteq G$. -/
scoped instance quotientFixedPointsAction (N : Subgroup G) [N.Normal] :
    DistribMulAction (G ⧸ N) (NumberTheory.fixedPointsSubmodule R N M) where
  smul q x :=
    ⟨Quotient.liftOn' q (fun g ↦ g • x.1) fun g₁ g₂ h ↦ by
        have hfix : (g₁⁻¹ * g₂) • x.1 = x.1 := x.2 ⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp h⟩
        calc g₁ • x.1 = g₁ • ((g₁⁻¹ * g₂) • x.1) := congrArg (g₁ • ·) hfix.symm
          _ = g₂ • x.1 := by rw [← mul_smul, mul_inv_cancel_left],
     fun n ↦ Quotient.inductionOn' q fun g ↦ by
        have hfix : (g⁻¹ * n.1 * g) • x.1 = x.1 :=
          x.2 ⟨g⁻¹ * n.1 * g, Subgroup.Normal.conj_mem' ‹N.Normal› n.1 n.2 g⟩
        change n.1 • (g • x.1) = g • x.1
        calc n.1 • (g • x.1) = (g * (g⁻¹ * n.1 * g)) • x.1 := by rw [← mul_smul]; congr 1; group
          _ = g • x.1 := by rw [mul_smul, hfix]⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul q₁ q₂ x := Quotient.inductionOn₂' q₁ q₂ fun g₁ g₂ ↦ Subtype.ext (mul_smul g₁ g₂ x.1)
  smul_zero q := Quotient.inductionOn' q fun g ↦ Subtype.ext (smul_zero g)
  smul_add q x y := Quotient.inductionOn' q fun g ↦ Subtype.ext (smul_add g x.1 y.1)
/-- Commutativity of $G / N$ and $R$-scalars on $M^N$. -/
scoped instance quotientFixedPointsSMulCommClass (N : Subgroup G) [N.Normal] :
    SMulCommClass (G ⧸ N) R (NumberTheory.fixedPointsSubmodule R N M) where
  smul_comm q r x := Quotient.inductionOn' q fun g ↦ Subtype.ext (smul_comm g r x.1)
/-- Inflation of $1$-cocycles from $G / N$ with coefficients in $M^N$ to $G$. -/
@[expose] def inflationCocycle (N : Subgroup G) [N.Normal] :
    NumberTheory.oneCocycleSubmodule R (G ⧸ N) (NumberTheory.fixedPointsSubmodule R N M) →ₗ[R]
      NumberTheory.oneCocycleSubmodule R G M where
  toFun z := ⟨fun g ↦ (z.1 (QuotientGroup.mk g)).1, fun g₁ g₂ ↦ by
    have h := congrArg Subtype.val (z.2 (QuotientGroup.mk g₁) (QuotientGroup.mk g₂))
    rw [← QuotientGroup.mk_mul] at h; exact h⟩
  map_add' _ _ := Subtype.ext rfl; map_smul' _ _ := Subtype.ext rfl
/-- **Inflation linear map** $\mathrm{inf} : H^1(G/N, M^N) \to_R H^1(G, M)$. -/
@[expose] noncomputable def inflationH1 (N : Subgroup G) [N.Normal] :
    NumberTheory.FirstCohomology (G ⧸ N) (NumberTheory.fixedPointsSubmodule R N M) →ₗ[R]
      NumberTheory.FirstCohomology G M :=
  liftH1 ((NumberTheory.firstCohomologyLinearMk R G M).comp (inflationCocycle R M N))
    fun m ↦ firstCohomologyLinearMk_eq_zero_iff_exists.mpr ⟨m.1, fun g ↦
      congrArg Subtype.val
        (NumberTheory.coboundaryToOneCocycleLinearMap_apply_apply m (QuotientGroup.mk g))⟩
/-- **Injectivity of inflation**: $\mathrm{inf} : H^1(G/N, M^N) \to H^1(G, M)$ is injective. -/
theorem injective_inflationH1 (N : Subgroup G) [N.Normal] :
    Function.Injective (inflationH1 R M N) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro ξ hξ
  obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := R) ξ
  rw [LinearMap.mem_ker] at hξ
  change NumberTheory.firstCohomologyLinearMk R G M (inflationCocycle R M N z) = 0 at hξ
  obtain ⟨m, hm⟩ := firstCohomologyLinearMk_eq_zero_iff_exists.mp hξ
  have hm_fix : m ∈ NumberTheory.fixedPointsSubmodule R N M := fun n ↦ by
    have hn : (z.1 (QuotientGroup.mk n.1)).1 = n.1 • m - m := hm n.1
    rw [(QuotientGroup.eq_one_iff n.1).mpr n.2, z.2.map_one] at hn; exact sub_eq_zero.mp hn.symm
  rw [firstCohomologyLinearMk_eq_zero_iff_exists]
  exact ⟨⟨m, hm_fix⟩, fun q ↦ Quotient.inductionOn' q fun g ↦ Subtype.ext (hm g)⟩
/-- **Exactness of inflation–restriction**: $\mathrm{range}(\mathrm{inf}) = \ker(\mathrm{res})$. -/
theorem exact_inflationH1_restrictionH1 (N : Subgroup G) [N.Normal] :
    LinearMap.range (inflationH1 R M N) = LinearMap.ker (restrictionH1 R M N) := by
  apply le_antisymm
  · rintro _ ⟨ξ, rfl⟩; obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := R) ξ
    rw [LinearMap.mem_ker]; refine firstCohomologyLinearMk_eq_zero_iff_exists.mpr ⟨0, fun n ↦ ?_⟩
    change (z.1 (QuotientGroup.mk n.1)).1 = n.1 • (0 : M) - 0
    rw [smul_zero, sub_zero, (QuotientGroup.eq_one_iff n.1).mpr n.2, z.2.map_one]; rfl
  · intro ξ hξ; obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := R) ξ
    rw [LinearMap.mem_ker, restrictionH1_mk, firstCohomologyLinearMk_eq_zero_iff_exists] at hξ
    obtain ⟨m, hm⟩ := hξ; let z' := z - NumberTheory.coboundaryToOneCocycleLinearMap R G M m
    have hz'_N : ∀ n : N, z'.1 n.1 = 0 := fun n ↦ by
      change (restrictionCocycle R M N z).1 n -
        (NumberTheory.coboundaryToOneCocycleLinearMap R G M m : G → M) n.1 = 0
      rw [NumberTheory.coboundaryToOneCocycleLinearMap_apply_apply, hm n]; exact sub_self _
    have hz'_inv : ∀ (g : G) (n : N), z'.1 (g * n.1) = z'.1 g := fun g n ↦ by
      rw [z'.2 g n.1, hz'_N n, smul_zero, add_zero]
    have hz'_fix : ∀ g : G, z'.1 g ∈ NumberTheory.fixedPointsSubmodule R N M := fun g n ↦ by
      have h2 := z'.2 n.1 g
      rw [show n.1 * g = g * (g⁻¹ * n.1 * g) by group, hz'_N n, zero_add] at h2
      exact h2.symm.trans (hz'_inv g ⟨_, Subgroup.Normal.conj_mem' ‹N.Normal› n.1 n.2 g⟩)
    let w : NumberTheory.oneCocycleSubmodule R (G ⧸ N) (NumberTheory.fixedPointsSubmodule R N M) :=
      ⟨fun q ↦ Quotient.liftOn' q (fun g ↦ ⟨z'.1 g, hz'_fix g⟩) fun g₁ g₂ h ↦ Subtype.ext <| by
          rw [show g₂ = g₁ * (g₁⁻¹ * g₂) by group]
          exact (hz'_inv g₁ ⟨_, QuotientGroup.leftRel_apply.mp h⟩).symm,
       fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun g₁ g₂ ↦ Subtype.ext (z'.2 g₁ g₂)⟩
    refine ⟨NumberTheory.firstCohomologyLinearMk R (G ⧸ N) _ w, ?_⟩
    change NumberTheory.firstCohomologyLinearMk R G M (inflationCocycle R M N w) = _
    rw [show inflationCocycle R M N w = z' from Subtype.ext <| funext fun _ ↦ rfl, map_sub,
      firstCohomologyLinearMk_eq_zero_iff_exists.mpr ⟨m, fun g ↦
        NumberTheory.coboundaryToOneCocycleLinearMap_apply_apply m g⟩, sub_zero]
/-- **Central abelian extension cohomology vanishing**: if $A \trianglelefteq G$ is central and
acts trivially on $M$, $M^G = 0$, and $H^1(G/A, M^A) = 0$, then $H^1(G, M) = 0$. -/
theorem subsingleton_firstCohomology_of_central_extension (A : Subgroup G) [A.Normal]
    (hcent : A ≤ Subgroup.center G) (htriv : ∀ (a : A) (m : M), a • m = m)
    (hfix : NumberTheory.fixedPointsSubmodule R G M = ⊥)
    (hquot : Subsingleton
      (NumberTheory.FirstCohomology (G ⧸ A) (NumberTheory.fixedPointsSubmodule R A M))) :
    Subsingleton (NumberTheory.FirstCohomology G M) :=
  subsingleton_of_forall_eq 0 fun ξ ↦ by
    obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := R) ξ
    have hres0 : restrictionH1 R M A (NumberTheory.firstCohomologyLinearMk R G M z) = 0 := by
      rw [restrictionH1_mk, firstCohomologyLinearMk_eq_zero_iff_exists]
      refine ⟨0, fun a ↦ ?_⟩; change z.1 a.1 = a • (0 : M) - 0; rw [smul_zero, sub_zero]
      have hmem : z.1 a.1 ∈ NumberTheory.fixedPointsSubmodule R G M := fun g ↦ by
        have h1 := z.2 g a.1; rw [Subgroup.mem_center_iff.mp (hcent a.2) g, z.2 a.1 g] at h1
        change z.1 a.1 + a • z.1 g = z.1 g + g • z.1 a.1 at h1; rw [htriv a (z.1 g)] at h1
        exact add_left_cancel (by rw [← h1, add_comm] : z.1 g + g • z.1 a.1 = z.1 g + z.1 a.1)
      rwa [hfix, Submodule.mem_bot] at hmem
    obtain ⟨η, hη⟩ : NumberTheory.firstCohomologyLinearMk R G M z ∈
        LinearMap.range (inflationH1 R M A) := by rw [exact_inflationH1_restrictionH1]; exact hres0
    rw [← hη, Subsingleton.elim η 0, map_zero]
end InflationRestriction

section PGroupObstruction
private theorem exists_nontrivial_hom_zmod_of_isPGroup {p : ℕ} [Fact p.Prime] :
    ∀ (m : ℕ) {Q : Type*} [Group Q] [Finite Q],
      Nat.card Q = m → 1 < m → IsPGroup p Q → ∃ ψ : Q →* Multiplicative (ZMod p), ψ ≠ 1 := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Q _ _ hm h1lt hQ
    by_cases hsimp : IsSimpleGroup Q
    · have hcardp : Nat.card Q = p := hQ.isSimpleGroup_iff_card_eq.mp hsimp
      obtain ⟨g, hg⟩ := (isCyclic_of_prime_card (α := Q) (p := p) hcardp).exists_generator
      have hex : ∀ q : Q, ∃ k : ℤ, g ^ k = q := fun q ↦ Subgroup.mem_zpowers_iff.mp (hg q)
      have hord : orderOf g = p := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcardp]
      have hmod : ∀ a b : ℤ, g ^ a = g ^ b → (a : ZMod p) = (b : ZMod p) := fun a b h ↦ by
        rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, ← hord]
        exact orderOf_dvd_iff_zpow_eq_one.mpr (by rw [_root_.zpow_sub, h, mul_inv_cancel])
      let ψ : Q →* Multiplicative (ZMod p) :=
        ⟨⟨fun q ↦ Multiplicative.ofAdd ((Classical.choose (hex q) : ℤ) : ZMod p),
          (congrArg Multiplicative.ofAdd (hmod _ 0 ((Classical.choose_spec (hex (1 : Q))).trans
            (zpow_zero g).symm))).trans (by rw [Int.cast_zero]; rfl)⟩, fun x y ↦
          (congrArg Multiplicative.ofAdd (hmod (Classical.choose (hex (x * y)))
            (Classical.choose (hex x) + Classical.choose (hex y)) (by
              rw [_root_.zpow_add, Classical.choose_spec (hex (x * y)),
                Classical.choose_spec (hex x), Classical.choose_spec (hex y)]))).trans
            (by rw [Int.cast_add, ofAdd_add])⟩
      have hne1 : (1 : ZMod p) ≠ 0 := one_ne_zero
      refine ⟨ψ, fun h1 ↦ hne1 (congrArg Multiplicative.toAdd ?_)⟩
      have hval := hmod _ 1 ((Classical.choose_spec (hex g)).trans (zpow_one g).symm)
      simpa [ψ, hval] using DFunLike.congr_fun h1 g
    · have _ : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (hm.symm ▸ h1lt)
      obtain ⟨K, hKN, hKbot, hKtop⟩ : ∃ K : Subgroup Q, K.Normal ∧ K ≠ ⊥ ∧ K ≠ ⊤ := by
        by_contra hno; push Not at hno
        exact hsimp ⟨fun K hK ↦ (em (K = ⊥)).imp_right (hno K hK)⟩
      have hmul : Nat.card K * Nat.card (Q ⧸ K) = Nat.card Q := by
        rw [← Subgroup.index_eq_card, Subgroup.card_mul_index]
      have hK1 : 1 < Nat.card K := K.one_lt_card_iff_ne_bot.mpr hKbot
      have hQ1 : 1 < Nat.card (Q ⧸ K) := by
        rw [← Subgroup.index_eq_card]; have := K.index_pos
        have : K.index ≠ 1 := fun h1 ↦ hKtop (Subgroup.index_eq_one.mp h1); omega
      obtain ⟨ψ, hψ⟩ := ih (Nat.card (Q ⧸ K)) (by nlinarith) rfl hQ1 (hQ.to_quotient K)
      exact ⟨ψ.comp (QuotientGroup.mk' K), fun h1 ↦ hψ <|
        MonoidHom.ext fun q ↦ Quotient.inductionOn' q fun x ↦ DFunLike.congr_fun h1 x⟩
/-- **No nontrivial $\ell$-group quotients** when $\mathrm{Hom}(G, (k, +)) = 0$. -/
theorem eq_top_of_isPGroup_quotient_of_hom_eq_one {k G : Type*} [Field k] [Group G]
    {ℓ : ℕ} [CharP k ℓ] [Fact ℓ.Prime] (htriv : ∀ φ : G →* Multiplicative k, φ = 1)
    {N : Subgroup G} [N.Normal] [Finite (G ⧸ N)] (hP : IsPGroup ℓ (G ⧸ N)) : N = ⊤ := by
  by_contra hne
  let _ : N.FiniteIndex := ⟨by rw [Subgroup.index_eq_card]; exact Nat.card_pos.ne'⟩
  have h1lt : 1 < Nat.card (G ⧸ N) := by
    rw [← Subgroup.index_eq_card]; have := N.index_pos
    have : N.index ≠ 1 := fun h1 ↦ hne (Subgroup.index_eq_one.mp h1); omega
  obtain ⟨ψ, hψ⟩ :=
    exists_nontrivial_hom_zmod_of_isPGroup (p := ℓ) (Nat.card (G ⧸ N)) rfl h1lt hP
  let ι : Multiplicative (ZMod ℓ) →* Multiplicative k :=
    AddMonoidHom.toMultiplicative (ZMod.castHom (dvd_refl ℓ) k).toAddMonoidHom
  have hι : Function.Injective ι := fun _ _ h ↦ Multiplicative.toAdd.injective
    (RingHom.injective (ZMod.castHom (dvd_refl ℓ) k) (congrArg Multiplicative.toAdd h))
  have hφ1 := htriv ((ι.comp ψ).comp (QuotientGroup.mk' N))
  exact hψ <| MonoidHom.ext fun q ↦ Quotient.inductionOn' q fun g ↦
    hι (by simpa using DFunLike.congr_fun hφ1 g)
/-- **Thorne's $\ell$-power-index permanence (Lemma 2.5)**: if $N \trianglelefteq H$ has finite
$\ell$-group quotient and $H$ is adequate, then $N = H$ and $N$ is adequate. -/
theorem isThorneAdequate_of_normal_isPGroup_quotient {k : Type*} [Field k] {n ℓ : ℕ}
    [CharP k ℓ] [Fact ℓ.Prime] {N H : Subgroup (GeneralLinearGroup (Fin n) k)} (hle : N ≤ H)
    [(N.subgroupOf H).Normal] [Finite (H ⧸ N.subgroupOf H)]
    (hP : IsPGroup ℓ (H ⧸ N.subgroupOf H)) (hH : IsThorneAdequate k H) :
    N = H ∧ IsThorneAdequate k N := by
  have htop := eq_top_of_isPGroup_quotient_of_hom_eq_one hH.monoidHom_eq_one hP
  have hEq : N = H := le_antisymm hle fun g hg ↦
    (htop.symm ▸ Subgroup.mem_top (⟨g, hg⟩ : H) : (⟨g, hg⟩ : H) ∈ N.subgroupOf H)
  exact ⟨hEq, hEq ▸ hH⟩
/-- **Automatic linear disjointness from $\ell$-group quotients**: if $\bar{\rho}(\Gamma)$ is
adequate and $\chi(\Gamma)$ is a finite $\ell$-group, $\bar{\rho}(\ker\chi) = \bar{\rho}(\Gamma)$.
-/
theorem range_comp_ker_eq_range_of_isPGroup {k Γ C : Type*} [Field k] [Group Γ] [Group C]
    {n ℓ : ℕ} [CharP k ℓ] [Fact ℓ.Prime] (ρBar : Γ →* GeneralLinearGroup (Fin n) k) (χ : Γ →* C)
    [Finite χ.range] (hP : IsPGroup ℓ χ.range) (hAd : IsThorneAdequate k ρBar.range) :
    (ρBar.comp χ.ker.subtype).range = ρBar.range := by
  let N : Subgroup (GeneralLinearGroup (Fin n) k) := (ρBar.comp χ.ker.subtype).range
  have hle : N ≤ ρBar.range := by rintro _ ⟨⟨γ, _⟩, rfl⟩; exact ⟨γ, rfl⟩
  let _ : (N.subgroupOf ρBar.range).Normal := ⟨fun ⟨g, _⟩ ⟨⟨γ, hγ⟩, hγ_eq⟩ ⟨_, ⟨δ, hδ⟩⟩ ↦ by
    subst hδ; change ρBar γ = g at hγ_eq
    refine ⟨⟨δ * γ * δ⁻¹, (MonoidHom.normal_ker χ).conj_mem _ hγ δ⟩, ?_⟩
    change ρBar (δ * γ * δ⁻¹) = ρBar δ * g * (ρBar δ)⁻¹; rw [map_mul, map_mul, map_inv, hγ_eq]⟩
  let qMap := (QuotientGroup.mk' (N.subgroupOf ρBar.range)).comp ρBar.rangeRestrict
  have hker : χ.ker ≤ qMap.ker := fun γ hγ ↦ by
    rw [MonoidHom.mem_ker]
    exact (QuotientGroup.eq_one_iff (ρBar.rangeRestrict γ)).mpr ⟨⟨γ, hγ⟩, rfl⟩
  let qRange := (QuotientGroup.lift χ.ker qMap hker).comp
    (QuotientGroup.quotientKerEquivRange χ).symm.toMonoidHom
  have hsurj : Function.Surjective qRange := fun q ↦ Quotient.inductionOn' q fun ⟨_, γ, hγ⟩ ↦
    ⟨χ.rangeRestrict γ, by
      have hs : (QuotientGroup.quotientKerEquivRange χ).symm (χ.rangeRestrict γ) =
          QuotientGroup.mk γ := (QuotientGroup.quotientKerEquivRange χ).injective (by
        rw [MulEquiv.apply_symm_apply]; rfl)
      change QuotientGroup.lift χ.ker qMap hker
        ((QuotientGroup.quotientKerEquivRange χ).symm (χ.rangeRestrict γ)) = _
      rw [hs]; exact congrArg QuotientGroup.mk (Subtype.ext hγ)⟩
  let _ : Finite (ρBar.range ⧸ N.subgroupOf ρBar.range) := Finite.of_surjective qRange hsurj
  exact (isThorneAdequate_of_normal_isPGroup_quotient hle (hP.of_surjective qRange hsurj) hAd).1
end PGroupObstruction
end TransferAndPermanence

/-! ### Section 4: Thorne's Proposition 4.4 and Chebotarev Supply of Auxiliary Primes -/
section ThorneProp44AndChebotarev

section TraceEvalAndKilling
variable {k Γ : Type*} [Field k] [Group Γ] {n : ℕ}
  (ρBar : Γ →* GeneralLinearGroup (Fin n) k)
/-- **Taylor–Wiles trace evaluation** $[c] \mapsto \mathrm{tr}(c(\gamma) E)$ on
$H^1(\Gamma, \mathrm{ad}^0(\bar{\rho}))$ whenever $E$ commutes with $\bar{\rho}(\gamma)$. -/
@[expose] noncomputable def twTraceEval (γ : Γ) (E : Matrix (Fin n) (Fin n) k)
    (hcomm : (ρBar γ).val * E = E * (ρBar γ).val) :
    NumberTheory.FirstCohomology Γ
      (_root_.GaloisDeformation.tracelessAdjointSubmodule ρBar) →ₗ[k] k :=
  liftH1
    ⟨⟨fun z ↦ ((z.1 γ).1.toMatrix * E).trace, fun _ _ ↦ by
        change (((_ + _) : Matrix _ _ _) * E).trace = _; rw [Matrix.add_mul, Matrix.trace_add]⟩,
      fun _ _ ↦ by
        change ((_ • _) * E).trace = _
        rw [Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul]⟩
    fun B ↦ by
      change (((NumberTheory.coboundaryToOneCocycleLinearMap k Γ _ B).1 γ).1.toMatrix * E).trace = 0
      rw [show ((NumberTheory.coboundaryToOneCocycleLinearMap k Γ _ B).1 γ).1.toMatrix =
          (ρBar γ).val * B.1.toMatrix * (ρBar γ)⁻¹.val - B.1.toMatrix by
          rw [NumberTheory.coboundaryToOneCocycleLinearMap_apply_apply]; rfl,
        Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc (ρBar γ).val,
        Matrix.mul_assoc (ρBar γ).val, Matrix.trace_mul_comm (ρBar γ).val,
        Matrix.mul_assoc B.1.toMatrix, Matrix.mul_assoc B.1.toMatrix,
        show (ρBar γ)⁻¹.val * E * (ρBar γ).val = E by
          rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul],
        sub_self]
/-- Evaluation of `twTraceEval` on a cocycle class. -/
theorem twTraceEval_mk (γ : Γ) (E : Matrix (Fin n) (Fin n) k)
    (hcomm : (ρBar γ).val * E = E * (ρBar γ).val)
    (z : NumberTheory.oneCocycleSubmodule k Γ
      (_root_.GaloisDeformation.tracelessAdjointSubmodule ρBar)) :
    twTraceEval ρBar γ E hcomm (NumberTheory.firstCohomologyLinearMk k Γ _ z) =
      ((z.1 γ).1.toMatrix * E).trace := rfl
/-- **Conjugacy invariance of `twTraceEval`** under conjugation by $\tau \in \Gamma$. -/
theorem twTraceEval_conj (τ γ : Γ) (E : Matrix (Fin n) (Fin n) k)
    (hcomm : (ρBar γ).val * E = E * (ρBar γ).val)
    (hcomm' : (ρBar (τ * γ * τ⁻¹)).val * ((ρBar τ).val * E * (ρBar τ)⁻¹.val) =
      ((ρBar τ).val * E * (ρBar τ)⁻¹.val) * (ρBar (τ * γ * τ⁻¹)).val)
    (ξ : NumberTheory.FirstCohomology Γ
      (_root_.GaloisDeformation.tracelessAdjointSubmodule ρBar)) :
    twTraceEval ρBar (τ * γ * τ⁻¹) ((ρBar τ).val * E * (ρBar τ)⁻¹.val) hcomm' ξ =
      twTraceEval ρBar γ E hcomm ξ := by
  obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := k) ξ
  rw [twTraceEval_mk, twTraceEval_mk]
  let δ := τ * γ * τ⁻¹; let Eτ := (ρBar τ).val * E * (ρBar τ)⁻¹.val
  have hcoc : z.1 δ = τ • z.1 γ - (δ • z.1 τ - z.1 τ) := by
    have h1 := z.2 τ γ; have h2 := z.2 δ τ
    rw [show δ * τ = τ * γ from inv_mul_cancel_right (τ * γ) τ] at h2
    exact eq_sub_of_add_eq (by
      calc z.1 δ + (δ • z.1 τ - z.1 τ) = (z.1 δ + δ • z.1 τ) - z.1 τ := by abel
        _ = (z.1 τ + τ • z.1 γ) - z.1 τ := by rw [← h2, h1]
        _ = τ • z.1 γ := by abel)
  rw [congrArg (fun x : _root_.GaloisDeformation.tracelessAdjointSubmodule ρBar ↦ x.1.toMatrix)
    hcoc]
  change (((ρBar τ).val * (z.1 γ).1.toMatrix * (ρBar τ)⁻¹.val -
      ((ρBar δ).val * (z.1 τ).1.toMatrix * (ρBar δ)⁻¹.val - (z.1 τ).1.toMatrix)) * Eτ).trace = _
  rw [Matrix.sub_mul, Matrix.trace_sub, show (((ρBar δ).val * (z.1 τ).1.toMatrix * (ρBar δ)⁻¹.val -
      (z.1 τ).1.toMatrix) * Eτ).trace = 0 by
    have h0 : twTraceEval ρBar δ Eτ hcomm' (NumberTheory.firstCohomologyLinearMk k Γ _
        (NumberTheory.coboundaryToOneCocycleLinearMap k Γ _ (z.1 τ))) = 0 := by
      rw [firstCohomologyLinearMk_eq_zero_iff_exists.mpr ⟨z.1 τ, fun g ↦
        NumberTheory.coboundaryToOneCocycleLinearMap_apply_apply (z.1 τ) g⟩, map_zero]
    rw [twTraceEval_mk, NumberTheory.coboundaryToOneCocycleLinearMap_apply_apply] at h0; exact h0,
    sub_zero, show (ρBar τ).val * (z.1 γ).1.toMatrix * (ρBar τ)⁻¹.val * Eτ =
      (ρBar τ).val * ((z.1 γ).1.toMatrix * E) * (ρBar τ)⁻¹.val by
      dsimp only [Eτ]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ρBar τ)⁻¹.val (ρBar τ).val, Units.inv_mul, Matrix.one_mul],
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
/-- **Injectivity of restriction to $\ker(\bar{\rho}) \cap \ker(\chi)$** for any abelian
$\chi : \Gamma \to C$ when $(n : k) \ne 0$ and $\bar{\rho}(\Gamma)$ is adequate. -/
theorem injective_restrictionH1_ker_joint_of_adequate {C : Type*} [CommGroup C] (χ : Γ →* C)
    (hn : (n : k) ≠ 0) (hAd : IsThorneAdequate k ρBar.range) :
    Function.Injective (restrictionH1 k
      (_root_.GaloisDeformation.tracelessAdjointSubmodule ρBar) (ρBar.ker ⊓ χ.ker)) := by
  let K : Subgroup Γ := ρBar.ker ⊓ χ.ker
  rw [← LinearMap.ker_eq_bot, ← exact_inflationH1_restrictionH1]
  have hK_triv : ∀ (x : K) (m : _root_.GaloisDeformation.tracelessAdjointSubmodule ρBar),
      x • m = m := fun x m ↦ Subtype.ext <| _root_.GaloisDeformation.AdjointModule.ext <| by
    change (ρBar x.1).val * m.1.toMatrix * (ρBar x.1)⁻¹.val = m.1.toMatrix
    rw [MonoidHom.mem_ker.mp x.2.1, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  let A : Subgroup (Γ ⧸ K) := ρBar.ker.map (QuotientGroup.mk' K)
  let _ : A.Normal := ⟨fun _ ⟨γ, hγ, hq⟩ q ↦ hq ▸ Quotient.inductionOn' q fun δ ↦
    ⟨δ * γ * δ⁻¹, (MonoidHom.normal_ker ρBar).conj_mem _ hγ δ,
      by simp [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv]⟩⟩
  have hA_cent : A ≤ Subgroup.center (Γ ⧸ K) := by
    rintro _ ⟨γ, hγ, rfl⟩; rw [Subgroup.mem_center_iff]
    intro q; refine Quotient.inductionOn' q fun δ ↦ ?_
    change QuotientGroup.mk (δ * γ) = (QuotientGroup.mk (γ * δ) : Γ ⧸ K); rw [QuotientGroup.eq]
    refine ⟨by simp [map_mul, map_inv, MonoidHom.mem_ker.mp hγ], ?_⟩
    change χ ((δ * γ)⁻¹ * (γ * δ)) = 1
    rw [map_mul, map_inv, map_mul, map_mul, mul_comm (χ γ) (χ δ), inv_mul_cancel]
  have hA_triv : ∀ (a : A) (m : NumberTheory.fixedPointsSubmodule k K
        (_root_.GaloisDeformation.tracelessAdjointSubmodule ρBar)), a • m = m := by
    rintro ⟨_, ⟨γ, hγ, rfl⟩⟩ m
    exact Subtype.ext <| Subtype.ext <| _root_.GaloisDeformation.AdjointModule.ext <| by
      change (ρBar γ).val * m.1.1.toMatrix * (ρBar γ)⁻¹.val = m.1.1.toMatrix
      rw [MonoidHom.mem_ker.mp hγ, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  have hfix : NumberTheory.fixedPointsSubmodule k (Γ ⧸ K) (NumberTheory.fixedPointsSubmodule k K
      (_root_.GaloisDeformation.tracelessAdjointSubmodule ρBar)) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro m hm
    obtain ⟨c, hc⟩ := hAd.commutant_eq_scalar m.1.1.toMatrix fun _ ⟨γ, hγ⟩ ↦ by
      rw [← hγ]
      have h1 : (ρBar γ).val * m.1.1.toMatrix * (ρBar γ)⁻¹.val = m.1.1.toMatrix :=
        congrArg (fun x : NumberTheory.fixedPointsSubmodule k K _ ↦ x.1.1.toMatrix)
          (hm (QuotientGroup.mk γ))
      nth_rw 2 [← h1]; rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    have htr : (n : k) * c = 0 := by
      have h0 : m.1.1.toMatrix.trace = 0 := m.1.2
      rwa [hc, Matrix.scalar_apply, Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h0
    exact Subtype.ext <| Subtype.ext <| _root_.GaloisDeformation.AdjointModule.ext
      (by rw [hc, (mul_eq_zero.mp htr).resolve_left hn, map_zero]; rfl)
  have hquot : Subsingleton (NumberTheory.FirstCohomology ((Γ ⧸ K) ⧸ A)
      (NumberTheory.fixedPointsSubmodule k A (NumberTheory.fixedPointsSubmodule k K
        (_root_.GaloisDeformation.tracelessAdjointSubmodule ρBar)))) := by
    let ψ : (Γ ⧸ K) ⧸ A →* ρBar.range :=
      QuotientGroup.lift A (QuotientGroup.lift K ρBar.rangeRestrict
        fun _ hγ ↦ MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp hγ.1)))
        (by rintro _ ⟨γ, hγ, rfl⟩; exact Subtype.ext (MonoidHom.mem_ker.mp hγ))
    let eQ : (Γ ⧸ K) ⧸ A ≃* ρBar.range := MulEquiv.ofBijective ψ
      ⟨fun x y ↦ Quotient.inductionOn₂' x y fun q₁ q₂ ↦
          Quotient.inductionOn₂' q₁ q₂ fun γ₁ γ₂ hxy ↦ (QuotientGroup.eq).mpr
            ⟨γ₁⁻¹ * γ₂, by
              change ρBar (γ₁⁻¹ * γ₂) = 1
              have hρ : ρBar γ₁ = ρBar γ₂ := congrArg Subtype.val hxy
              rw [map_mul, map_inv, hρ, inv_mul_cancel],
              by change QuotientGroup.mk (γ₁⁻¹ * γ₂) = _; rw [QuotientGroup.mk_mul,
                QuotientGroup.mk_inv]⟩,
        fun ⟨_, γ, rfl⟩ ↦ ⟨QuotientGroup.mk (QuotientGroup.mk γ), rfl⟩⟩
    let eM : NumberTheory.fixedPointsSubmodule k A (NumberTheory.fixedPointsSubmodule k K
        (_root_.GaloisDeformation.tracelessAdjointSubmodule ρBar)) ≃ₗ[k]
        AdZeroHMod k n ρBar.range :=
      ⟨⟨⟨fun v ↦ ⟨v.1.1.1.toMatrix, v.1.1.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
        fun B ↦ ⟨⟨⟨⟨B.val⟩, B.trace_eq_zero⟩, fun x ↦ hK_triv x _⟩, fun a ↦ hA_triv a _⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have _ := hAd.h1_adZero
    exact subsingleton_firstCohomology_of_equiv eQ eM fun q _ ↦
      Quotient.inductionOn' q fun r ↦ Quotient.inductionOn' r fun _ ↦ rfl
  have _ := subsingleton_firstCohomology_of_central_extension k
    (NumberTheory.fixedPointsSubmodule k K
      (_root_.GaloisDeformation.tracelessAdjointSubmodule ρBar)) A hA_cent hA_triv hfix hquot
  rw [Submodule.eq_bot_iff]; rintro _ ⟨η, rfl⟩; rw [Subsingleton.elim η 0, map_zero]
private theorem exists_killing_of_pair {C : Type*} [CommGroup C] (χ : Γ →* C)
    {ℓ : ℕ} [CharP k ℓ] [Fact ℓ.Prime] [Finite χ.range] (hP : IsPGroup ℓ χ.range)
    (hAd : IsThorneAdequate k ρBar.range)
    {z : NumberTheory.oneCocycleSubmodule k Γ
      (_root_.GaloisDeformation.tracelessAdjointSubmodule ρBar)}
    {x : Γ} (hxK : x ∈ ρBar.ker ⊓ χ.ker) {h : GeneralLinearGroup (Fin n) k} (hh : h ∈ ρBar.range)
    {E : Matrix (Fin n) (Fin n) k} (hcomm : h.val * E = E * h.val)
    (htr : ((z.1 x).1.toMatrix * E).trace ≠ 0) :
    ∃ (γ : Γ) (_ : γ ∈ χ.ker) (hEq : ρBar γ = h),
      twTraceEval ρBar γ E (hEq.symm ▸ hcomm)
        (NumberTheory.firstCohomologyLinearMk k Γ _ z) ≠ 0 := by
  obtain ⟨⟨γ₀, hγ₀_ker⟩, hγ₀_eq⟩ : h ∈ (ρBar.comp χ.ker.subtype).range :=
    (range_comp_ker_eq_range_of_isPGroup ρBar χ hP hAd).symm ▸ hh
  change ρBar γ₀ = h at hγ₀_eq
  by_cases h0 : twTraceEval ρBar γ₀ E (hγ₀_eq.symm ▸ hcomm)
      (NumberTheory.firstCohomologyLinearMk k Γ _ z) ≠ 0
  · exact ⟨γ₀, hγ₀_ker, hγ₀_eq, h0⟩
  · push Not at h0
    have hEq : ρBar (γ₀ * x) = h := by rw [map_mul, MonoidHom.mem_ker.mp hxK.1, mul_one, hγ₀_eq]
    refine ⟨γ₀ * x, χ.ker.mul_mem hγ₀_ker hxK.2, hEq, ?_⟩
    rw [twTraceEval_mk]
    have hcoc : (z.1 (γ₀ * x)).1.toMatrix =
        (z.1 γ₀).1.toMatrix + h.val * (z.1 x).1.toMatrix * h⁻¹.val := by
      have h2 := congrArg
        (fun v : _root_.GaloisDeformation.tracelessAdjointSubmodule ρBar ↦ v.1.toMatrix)
        (z.2 γ₀ x)
      rw [Submodule.coe_add, _root_.GaloisDeformation.AdjointModule.toMatrix_add] at h2
      change (z.1 (γ₀ * x)).1.toMatrix =
        (z.1 γ₀).1.toMatrix + (ρBar γ₀).val * (z.1 x).1.toMatrix * (ρBar γ₀)⁻¹.val at h2
      rwa [hγ₀_eq] at h2
    have htr0 : ((z.1 γ₀).1.toMatrix * E).trace = 0 := by rwa [twTraceEval_mk] at h0
    rw [hcoc, Matrix.add_mul, Matrix.trace_add, htr0, zero_add]
    have hinv_comm : h⁻¹.val * E * h.val = E := by
      rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc h.val, Matrix.mul_assoc h.val, Matrix.trace_mul_comm h.val,
      Matrix.mul_assoc (z.1 x).1.toMatrix, Matrix.mul_assoc (z.1 x).1.toMatrix, hinv_comm]
    exact htr
private theorem exists_nonzero_on_ker_joint {C : Type*} [CommGroup C] (χ : Γ →* C)
    (hn : (n : k) ≠ 0) (hAd : IsThorneAdequate k ρBar.range)
    {z : NumberTheory.oneCocycleSubmodule k Γ
      (_root_.GaloisDeformation.tracelessAdjointSubmodule ρBar)}
    (hξ : NumberTheory.firstCohomologyLinearMk k Γ _ z ≠ 0) :
    ∃ x ∈ ρBar.ker ⊓ χ.ker, (z.1 x).1.toMatrix ≠ 0 := by
  by_contra hall; push Not at hall; apply hξ
  refine injective_restrictionH1_ker_joint_of_adequate ρBar χ hn hAd ?_
  rw [map_zero, restrictionH1_mk, firstCohomologyLinearMk_eq_zero_iff_exists]
  exact ⟨0, fun x ↦ Subtype.ext <| _root_.GaloisDeformation.AdjointModule.ext (by
    change (z.1 x.1).1.toMatrix = _ - _; rw [hall x.1 x.2]; simp)⟩
/-- **Thorne's Proposition 4.4 (Group-Theoretic Killing Lemma)** for nonzero classes in
$H^1(\Gamma, \mathrm{ad}^0(\bar{\rho}))$. -/
theorem thorne_prop44_exists_killing_element {C : Type*} [CommGroup C] (χ : Γ →* C)
    {ℓ : ℕ} [CharP k ℓ] [Fact ℓ.Prime] [Finite χ.range] (hP : IsPGroup ℓ χ.range)
    (hn : (n : k) ≠ 0) (hAd : IsThorneAdequate k ρBar.range)
    {ξ : NumberTheory.FirstCohomology Γ
      (_root_.GaloisDeformation.tracelessAdjointSubmodule ρBar)} (hξ : ξ ≠ 0) :
    ∃ γ ∈ χ.ker, Module.End.IsSemisimple (Matrix.toLin' (ρBar γ).val) ∧
      twTraceEval ρBar γ (ρBar γ).val rfl ξ ≠ 0 := by
  obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := k) ξ
  obtain ⟨x, hxK, hzx_ne⟩ := exists_nonzero_on_ker_joint ρBar χ hn hAd hξ
  have hex_h : ∃ h ∈ ρBar.range, Module.End.IsSemisimple (Matrix.toLin' h.val) ∧
      ((z.1 x).1.toMatrix * h.val).trace ≠ 0 := by
    by_contra hall; push Not at hall
    exact hzx_ne (eq_zero_of_trace_mul_eq_zero_of_span_eq_top hAd.span_semisimple_eq_top
      fun A ⟨h, hh, hEq, hss⟩ ↦ hEq ▸ hall h hh (hEq ▸ hss))
  obtain ⟨h, hh_r, hh_ss, htr_ne⟩ := hex_h
  obtain ⟨γ, hγ_ker, hγ_eq, hkill⟩ := exists_killing_of_pair ρBar χ hP hAd hxK hh_r rfl htr_ne
  refine ⟨γ, hγ_ker, hγ_eq.symm ▸ hh_ss, ?_⟩
  rw [twTraceEval_mk] at hkill ⊢; rwa [hγ_eq]
/-- **Regular-semisimple spectral-projector upgrade of Thorne's Proposition 4.4**. -/
theorem thorne_prop44_exists_regular_killing_element {C : Type*} [CommGroup C] (χ : Γ →* C)
    {ℓ : ℕ} [CharP k ℓ] [Fact ℓ.Prime] [Finite χ.range] (hP : IsPGroup ℓ χ.range)
    (hn : (n : k) ≠ 0) (hAd : IsThorneAdequate k ρBar.range)
    (hreg : Submodule.span k (regularSemisimpleCarrier ρBar.range) = ⊤)
    {ξ : NumberTheory.FirstCohomology Γ
      (_root_.GaloisDeformation.tracelessAdjointSubmodule ρBar)} (hξ : ξ ≠ 0) :
    ∃ (γ : Γ) (_ : γ ∈ χ.ker) (P : GeneralLinearGroup (Fin n) k) (d : Fin n → k)
      (i : Fin n) (_ : Function.Injective d)
      (hEq : (ρBar γ).val = P.val * Matrix.diagonal d * P⁻¹.val),
      twTraceEval ρBar γ (spectralProjector P i)
        (hEq.symm ▸ commute_conj_diagonal_spectralProjector P d i) ξ ≠ 0 := by
  obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := k) ξ
  obtain ⟨x, hxK, hzx_ne⟩ := exists_nonzero_on_ker_joint ρBar χ hn hAd hξ
  obtain ⟨⟨h, hh⟩, P, d, i, hd_inj, hEq_h, htr_ne⟩ :=
    exists_regularSemisimple_spectralProjector_trace_ne_zero hreg hzx_ne
  obtain ⟨γ, hγ_ker, hγ_eq, hkill⟩ := exists_killing_of_pair ρBar χ hP hAd hxK hh
    (hEq_h.symm ▸ commute_conj_diagonal_spectralProjector P d i) htr_ne
  refine ⟨γ, hγ_ker, P, d, i, hd_inj, hγ_eq ▸ hEq_h, ?_⟩
  rw [twTraceEval_mk] at hkill ⊢; exact hkill
end TraceEvalAndKilling

section NumberFieldChebotarevSupply
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]
  {k C : Type*} [Field k] [CommGroup C] {n ℓ : ℕ} [CharP k ℓ] [Fact ℓ.Prime]
/-- **Chebotarev supply of infinitely many auxiliary Taylor–Wiles primes** of positive Dirichlet
(and natural) density avoiding any density-zero set $S$. -/
theorem chebotarev_infinite_tw_primes_killing_class
    (ρBar : (L ≃ₐ[K] L) →* GeneralLinearGroup (Fin n) k) (χ : (L ≃ₐ[K] L) →* C)
    (hP : IsPGroup ℓ χ.range) (hn : (n : k) ≠ 0) (hAd : IsThorneAdequate k ρBar.range)
    {ξ : NumberTheory.FirstCohomology (L ≃ₐ[K] L)
      (_root_.GaloisDeformation.tracelessAdjointSubmodule ρBar)} (hξ : ξ ≠ 0)
    {S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))}
    (hS : NumberField.Set.HasDirichletDensity S 0) :
    ∃ Cγ : ConjClasses (L ≃ₐ[K] L),
      (∀ σ ∈ Cγ.carrier, σ ∈ χ.ker ∧ Module.End.IsSemisimple (Matrix.toLin' (ρBar σ).val) ∧
        twTraceEval ρBar σ (ρBar σ).val rfl ξ ≠ 0) ∧
      (NumberField.Chebotarev.frobeniusPrimeSet K L Cγ \ S).Infinite ∧
      NumberField.Set.HasDirichletDensity
        (NumberField.Chebotarev.frobeniusPrimeSet K L Cγ \ S)
        ((Nat.card Cγ.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) ∧
      (NumberField.Set.HasNaturalDensity S 0 →
        NumberField.Set.HasNaturalDensity
          (NumberField.Chebotarev.frobeniusPrimeSet K L Cγ \ S)
          ((Nat.card Cγ.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ))) := by
  let _ : Finite χ.range := Finite.of_surjective χ.rangeRestrict χ.rangeRestrict_surjective
  obtain ⟨γ, hγ_ker, hγ_ss, hγ_kill⟩ := thorne_prop44_exists_killing_element ρBar χ hP hn hAd hξ
  refine ⟨ConjClasses.mk γ, ?_,
    NumberField.Chebotarev.infinite_frobeniusPrimeSet_sdiff_of_zero hS (ConjClasses.mk γ),
    NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet_sdiff_of_zero hS _,
    fun hSnat ↦ NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet_sdiff_of_zero hSnat _⟩
  intro σ hσ
  obtain ⟨τ, hτ⟩ :=
    (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hσ)).symm
  let u : L ≃ₐ[K] L := τ.val
  have hσ_eq : σ = u * γ * u⁻¹ := eq_mul_inv_of_mul_eq hτ.eq.symm
  have hρ_conj : (ρBar σ).val = (ρBar u).val * (ρBar γ).val * (ρBar u)⁻¹.val := by
    rw [hσ_eq, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
  let e : (Fin n → k) ≃ₗ[k] (Fin n → k) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' (ρBar u).val) (Matrix.toLin' (ρBar u)⁻¹.val)
      (by rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one])
  have hσ_ss : Module.End.IsSemisimple (Matrix.toLin' (ρBar σ).val) := by
    refine (LinearEquiv.isSemisimple_iff (Matrix.toLin' (ρBar γ).val)
      (Matrix.toLin' (ρBar σ).val) e ?_).mp hγ_ss
    change (Matrix.toLin' (ρBar u).val).comp (Matrix.toLin' (ρBar γ).val) =
      (Matrix.toLin' (ρBar σ).val).comp (Matrix.toLin' (ρBar u).val)
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hρ_conj, Matrix.mul_assoc, Units.inv_mul,
      Matrix.mul_one]
  have hcomm' : (ρBar (u * γ * u⁻¹)).val * ((ρBar u).val * (ρBar γ).val * (ρBar u)⁻¹.val) =
      ((ρBar u).val * (ρBar γ).val * (ρBar u)⁻¹.val) * (ρBar (u * γ * u⁻¹)).val := by
    rw [← hσ_eq, hρ_conj]
  have hEq_eval : twTraceEval ρBar σ (ρBar σ).val rfl ξ =
      twTraceEval ρBar (u * γ * u⁻¹)
        ((ρBar u).val * (ρBar γ).val * (ρBar u)⁻¹.val) hcomm' ξ := by
    obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := k) ξ
    rw [twTraceEval_mk, twTraceEval_mk, hρ_conj, hσ_eq]
  exact ⟨hσ_eq ▸ (MonoidHom.normal_ker χ).conj_mem _ hγ_ker u, hσ_ss,
    by rw [hEq_eval, twTraceEval_conj ρBar u γ (ρBar γ).val rfl hcomm']; exact hγ_kill⟩
/-- **Inductive Chebotarev Dual-Selmer Killing Theorem**: any $r$-dimensional dual Selmer subspace
$V \le H^1(\mathrm{Gal}(L/K), \mathrm{ad}^0(\bar{\rho}))$ is annihilated by $r$ distinct
auxiliary primes outside any finite set $S$. -/
theorem chebotarev_exists_finite_tw_primes_killing_dual_selmer
    (ρBar : (L ≃ₐ[K] L) →* GeneralLinearGroup (Fin n) k) (χ : (L ≃ₐ[K] L) →* C)
    (hP : IsPGroup ℓ χ.range) (hn : (n : k) ≠ 0) (hAd : IsThorneAdequate k ρBar.range)
    (V : Submodule k (NumberTheory.FirstCohomology (L ≃ₐ[K] L)
      (_root_.GaloisDeformation.tracelessAdjointSubmodule ρBar))) [FiniteDimensional k V]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    ∃ (q : Fin (Module.finrank k V) → IsDedekindDomain.HeightOneSpectrum (𝓞 K))
      (σ : Fin (Module.finrank k V) → (L ≃ₐ[K] L)),
      Function.Injective q ∧ (∀ i, q i ∉ S) ∧
      (∀ i, ∃ hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (q i).asIdeal],
        Algebra.IsUnramifiedAt (𝓞 K) Q,
        NumberField.artinSymbol (q i).asIdeal hur = ConjClasses.mk (σ i)) ∧
      (∀ i, σ i ∈ χ.ker ∧ Module.End.IsSemisimple (Matrix.toLin' (ρBar (σ i)).val)) ∧
      V ⊓ (⨅ i : Fin (Module.finrank k V),
        LinearMap.ker (twTraceEval ρBar (σ i) (ρBar (σ i)).val rfl)) = ⊥ := by
  classical
  generalize hr : Module.finrank k V = r
  revert V S
  induction r with
  | zero =>
    intro W _ S₀ hW0
    exact ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, by rw [Submodule.finrank_eq_zero.mp hW0, bot_inf_eq]⟩
  | succ r ih =>
    intro W _ S₀ hWr
    obtain ⟨ξ, hξW, hξ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show W ≠ ⊥ from fun hbot ↦ by rw [hbot, finrank_bot] at hWr; omega)
    obtain ⟨Cγ, hCγ_spec, hInf, _, _⟩ := chebotarev_infinite_tw_primes_killing_class ρBar χ hP hn
      hAd hξ0 (NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
        (NumberField.Set.hasNaturalDensity_of_finite S₀.finite_toSet))
    obtain ⟨q₀, hq₀_frob, hq₀_notS⟩ := hInf.nonempty
    obtain ⟨hur₀, hArtin₀⟩ := NumberField.Chebotarev.mem_frobeniusPrimeSet_iff.mp hq₀_frob
    obtain ⟨σ₀, hσ₀_mk⟩ := Quot.exists_rep Cγ
    obtain ⟨hσ₀_ker, hσ₀_ss, hσ₀_kill⟩ := hCγ_spec σ₀ (ConjClasses.mem_carrier_iff_mk_eq.mpr hσ₀_mk)
    let φ₀ := twTraceEval ρBar σ₀ (ρBar σ₀).val rfl; let W' : Submodule k _ := W ⊓ LinearMap.ker φ₀
    have hW'_rk : Module.finrank k W' = r := by
      let ψ : W →ₗ[k] k := φ₀.comp W.subtype
      have hsurj : Function.Surjective ψ := fun c ↦
        ⟨(c * (φ₀ ξ)⁻¹) • ⟨ξ, hξW⟩, by
          simp only [ψ, LinearMap.comp_apply, Submodule.coe_subtype, map_smul, smul_eq_mul]
          rw [mul_assoc, inv_mul_cancel₀ hσ₀_kill, mul_one]⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker ψ
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrn
      let eK : LinearMap.ker ψ ≃ₗ[k] W' :=
        ⟨⟨⟨fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
          fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [LinearEquiv.finrank_eq eK, hWr] at hrn; omega
    let _ : FiniteDimensional k W' := Submodule.finiteDimensional_of_le (inf_le_left : W' ≤ W)
    obtain ⟨q', σ', hq'_inj, hq'_notS, hq'_artin, hσ'_props, hW'_kill⟩ :=
      ih W' (insert q₀ S₀) hW'_rk
    refine ⟨Fin.cons q₀ q', Fin.cons σ₀ σ', ?_,
      Fin.cases hq₀_notS fun i' hm ↦ hq'_notS i' (Finset.mem_insert_of_mem hm),
      Fin.cases ⟨hur₀, hArtin₀.trans hσ₀_mk.symm⟩ hq'_artin,
      Fin.cases ⟨hσ₀_ker, hσ₀_ss⟩ hσ'_props, ?_⟩
    · intro a b; refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b <;>
        intro hab
      · rfl
      · simp only [Fin.cons_zero, Fin.cons_succ] at hab
        exact False.elim (hq'_notS b' (hab ▸ Finset.mem_insert_self q₀ S₀))
      · simp only [Fin.cons_zero, Fin.cons_succ] at hab
        exact False.elim (hq'_notS a' (hab.symm ▸ Finset.mem_insert_self q₀ S₀))
      · exact congrArg Fin.succ (hq'_inj (by simpa only [Fin.cons_succ] using hab))
    · rw [Submodule.eq_bot_iff]; intro v ⟨hvW, hvK⟩; rw [SetLike.mem_coe, Submodule.mem_iInf] at hvK
      have hvR : v ∈ ⨅ i : Fin r,
          LinearMap.ker (twTraceEval ρBar (σ' i) (ρBar (σ' i)).val rfl) :=
        (Submodule.mem_iInf _).mpr fun i ↦ hvK i.succ
      exact (Submodule.mem_bot k).mp (hW'_kill ▸ (⟨⟨hvW, hvK 0⟩, hvR⟩ : v ∈ W' ⊓ _))
end NumberFieldChebotarevSupply
end ThorneProp44AndChebotarev

/-! ### Section 5: Polarized Group Even-Subgroup Bridge (`PolarizedGroup` & Deformation) -/
section PolarizedGroupBridge
variable {k : Type*} [Field k] {n : ℕ} {Γ : Type*} [Group Γ]
/-- **Polarized centralizer triviality from Thorne adequacy of `evenRep r₀`**. -/
theorem polarizedCentralizerTrivial_of_isThorneAdequate_evenRep (hn : 1 ≤ n) (h2 : (2 : k) ≠ 0)
    {r₀ : Γ →* CHTGroup (Fin n) k} (hAd : IsThorneAdequate k (evenRep r₀).range)
    (hodd : ∃ γ₀ : Γ, (r₀ γ₀).parity = true) : PolarizedCentralizerTrivial r₀ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact polarizedCentralizerTrivial_of_hasScalarCentralizer_evenRep h2
    (hasScalarCentralizer_of_isThorneAdequate_range hAd) hodd
/-- **Schlessinger Condition `(H_4)` for polarized deformations from Thorne adequacy**. -/
theorem satisfiesH4_polarizedDeformationFunctor_of_isThorneAdequate_evenRep
    {Λ : Type*} [CommRing Λ] [Algebra Λ k] (h2 : (2 : k) ≠ 0)
    {r₀ : Γ →* CHTGroup (Fin n) k} (χ : Γ →* Λˣ) (hAd : IsThorneAdequate k (evenRep r₀).range) :
    TauCeti.Deformation.SatisfiesH4 (polarizedDeformationFunctor (Λ := Λ) r₀ χ) :=
  satisfiesH4_polarizedDeformationFunctor_of_hasScalarCentralizer_evenRep (Λ := Λ) h2 χ
    (hasScalarCentralizer_of_isThorneAdequate_range hAd)
/-- The even subgroup `evenSubgroup r₀` has index dividing $2$ in $\Gamma$. -/
theorem evenSubgroup_index_dvd_two (r₀ : Γ →* CHTGroup (Fin n) k) :
    (evenSubgroup r₀).index ∣ 2 ∧ Finite (Γ ⧸ evenSubgroup r₀) := by
  let e := QuotientGroup.quotientKerEquivRange (CHTGroup.parityHom.comp r₀)
  have hdvd : (evenSubgroup r₀).index ∣ Nat.card (Multiplicative (ZMod 2)) := by
    rw [Subgroup.index_eq_card]; change Nat.card (Γ ⧸ (CHTGroup.parityHom.comp r₀).ker) ∣ _
    rw [Nat.card_congr e.toEquiv]
    exact Subgroup.card_subgroup_dvd_card (CHTGroup.parityHom.comp r₀).range
  have hc2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by rw [Nat.card_eq_fintype_card]; decide
  exact ⟨hc2 ▸ hdvd, Finite.of_equiv _ e.symm.toEquiv⟩
/-- `evenSubgroup r₀`-equivariant isomorphism
`PolarizedAdjointModule r₀ ≃ₗ[k] AdjointModule (evenRep r₀)`. -/
@[expose] def polarizedAdjointEvenLinearEquiv (r₀ : Γ →* CHTGroup (Fin n) k) :
    PolarizedAdjointModule r₀ ≃ₗ[k] _root_.GaloisDeformation.AdjointModule (evenRep r₀) :=
  ⟨⟨⟨fun x ↦ ⟨x.toMatrix⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun x ↦ ⟨x.toMatrix⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- **Index-$2$ even-subgroup transfer for polarized adjoint cohomology**. -/
theorem subsingleton_firstCohomology_polarizedAdjoint_of_evenSubgroup
    (h2 : (2 : k) ≠ 0) (r₀ : Γ →* CHTGroup (Fin n) k)
    (heven : Subsingleton (NumberTheory.FirstCohomology (evenSubgroup r₀)
      (_root_.GaloisDeformation.AdjointModule (evenRep r₀)))) :
    Subsingleton (NumberTheory.FirstCohomology Γ (PolarizedAdjointModule r₀)) := by
  obtain ⟨hdvd, _⟩ := evenSubgroup_index_dvd_two r₀
  let _ : (evenSubgroup r₀).FiniteIndex := ⟨by rw [Subgroup.index_eq_card]; exact Nat.card_pos.ne'⟩
  have hidx_ne : (((evenSubgroup r₀).index : ℕ) : k) ≠ 0 := by
    have hpos := (evenSubgroup r₀).index_pos; have hle := Nat.le_of_dvd (by decide) hdvd
    rcases (by omega : (evenSubgroup r₀).index = 1 ∨ (evenSubgroup r₀).index = 2) with h1 | h2'
    · rw [h1, Nat.cast_one]; exact one_ne_zero
    · rw [h2', Nat.cast_two]; exact h2
  have hsmul : ∀ (γ : evenSubgroup r₀) (x : PolarizedAdjointModule r₀),
      polarizedAdjointEvenLinearEquiv r₀ (γ • x) = γ • polarizedAdjointEvenLinearEquiv r₀ x :=
    fun γ x ↦ _root_.GaloisDeformation.AdjointModule.ext <| by
      change chtAdjointAction (r₀ γ.1) x.toMatrix = _
      rw [chtAdjointAction_of_parity_false (mem_evenSubgroup_iff.mp γ.2)]; rfl
  exact subsingleton_firstCohomology_of_subgroup_index_ne_zero (evenSubgroup r₀) hidx_ne
    (mapFirstCohomologyOfLinearEquiv (G := evenSubgroup r₀)
      (polarizedAdjointEvenLinearEquiv r₀) hsmul).injective.subsingleton
/-- **Polarized deformation tangent vanishing from even-subgroup cohomology**. -/
theorem subsingleton_tangentSpace_polarizedDeformation_of_evenSubgroup
    {Λ : Type*} [CommRing Λ] [Algebra Λ k] (h2 : (2 : k) ≠ 0)
    (r₀ : Γ →* CHTGroup (Fin n) k) (χ : Γ →* Λˣ)
    [Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)]
    (heven : Subsingleton (NumberTheory.FirstCohomology (evenSubgroup r₀)
      (_root_.GaloisDeformation.AdjointModule (evenRep r₀)))) :
    Subsingleton (TauCeti.Deformation.TangentSpace
      (polarizedDeformationFunctor (Λ := Λ) r₀ χ)) := by
  have _ := subsingleton_firstCohomology_polarizedAdjoint_of_evenSubgroup h2 r₀ heven
  exact (polarizedDeformationTangentEquiv (Λ := Λ) r₀ χ).symm.injective.subsingleton
end PolarizedGroupBridge

/-! ### Section 6: Ground Realizations and Sharpness Counterexamples -/
section ConcreteWitnessesAndSharpness
/-- Primality witness `Fact (Nat.Prime 7)` registered locally for `Field (ZMod 7)`. -/
theorem fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩
/-- Primality witness `Fact (Nat.Prime 11)` registered locally for `Field (ZMod 11)`. -/
theorem fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by decide⟩
attribute [local instance] fact_prime_seven fact_prime_eleven
/-- Rank-$2$ adequacy and regular-semisimple spanning witness over $\mathbb{F}_7$. -/
theorem isThorneAdequate_monomialSubgroup_fin2_zmod7 :
    IsThorneAdequate (ZMod 7) (monomialSubgroup 2 (ZMod 7)) ∧
      Submodule.span (ZMod 7)
        (regularSemisimpleCarrier (⊤ : Subgroup (GeneralLinearGroup (Fin 2) (ZMod 7)))) = ⊤ := by
  have hc : 2 * (2 + 1) ≤ ringChar (ZMod 7) := by rw [ZMod.ringChar_zmod_n]; decide
  exact ⟨isThorneAdequate_monomialSubgroup (by decide) hc, span_regularSemisimple_top_eq_top hc⟩
/-- Rank-$3$ adequacy witness over $\mathbb{F}_{11}$. -/
theorem isThorneAdequate_monomialSubgroup_fin3_zmod11 :
    IsThorneAdequate (ZMod 11) (monomialSubgroup 3 (ZMod 11)) :=
  isThorneAdequate_monomialSubgroup (by decide) (by rw [ZMod.ringChar_zmod_n]; decide)
/-- Non-prime finite-field rank-$2$ adequacy witness over $\mathrm{GaloisField}\,7\,2$. -/
theorem isThorneAdequate_monomialSubgroup_galoisField_7_2 :
    IsThorneAdequate (GaloisField 7 2) (monomialSubgroup 2 (GaloisField 7 2)) :=
  isThorneAdequate_monomialSubgroup (by decide) (by rw [ringChar.eq (GaloisField 7 2) 7]; decide)
/-- **Sharpness 1 (Direction of coprime-index transfer)**: for $A_3 \trianglelefteq S_3$ over
$\mathbb{F}_3$, the index $[S_3 : A_3] = 2 \ne 0$ in $\mathbb{F}_3$ and
$\mathrm{Hom}(S_3, \mathbb{F}_3) = 0$ (equivalently $H^1(S_3, \mathbb{F}_3) = 0$), yet
$\mathrm{Hom}(A_3, \mathbb{F}_3) \ne 0$. -/
theorem not_downward_hom_vanishing_alternating_fin3_zmod3 :
    ((alternatingGroup (Fin 3)).index : ZMod 3) ≠ 0 ∧
      (∀ φ : Equiv.Perm (Fin 3) →* Multiplicative (ZMod 3), φ = 1) ∧
      ∃ ψ : alternatingGroup (Fin 3) →* Multiplicative (ZMod 3), ψ ≠ 1 := by
  have hidx : (alternatingGroup (Fin 3)).index = 2 := by
    have hmul := (alternatingGroup (Fin 3)).card_mul_index
    have hc1 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
    have hc2 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
        (s := Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ Equiv.Perm.sign σ = 1))
        (fun _ ↦ by simp [Equiv.Perm.mem_alternatingGroup])]; decide
    rw [hc1, hc2] at hmul; omega
  refine ⟨by rw [hidx]; decide, fun φ ↦ MonoidHom.ext fun σ ↦ ?_, ?_⟩
  · have hsw : ∀ i j : Fin 3, φ (Equiv.swap i j) = 1 := fun i j ↦ Multiplicative.toAdd.injective <|
      (mul_eq_zero.mp (show (2 : ZMod 3) * Multiplicative.toAdd (φ (Equiv.swap i j)) = 0 by
        have hsq : Multiplicative.toAdd (φ (Equiv.swap i j)) +
            Multiplicative.toAdd (φ (Equiv.swap i j)) = 0 := by
          rw [← toAdd_mul, ← map_mul, Equiv.swap_mul_self, map_one]; rfl
        rw [show (2 : ZMod 3) * _ = _ + _ by ring, hsq])).resolve_left (by decide)
    exact Subgroup.closure_induction (p := fun τ _ ↦ φ τ = 1)
      (fun _ hτ ↦ by rcases hτ with ⟨i, j, _, rfl⟩; exact hsw i j) (map_one φ)
      (fun _ _ _ _ ha hb ↦ by rw [map_mul, ha, hb, mul_one])
      (fun _ _ ha ↦ by rw [map_inv, ha, inv_one])
      (Equiv.Perm.closure_isSwap (α := Fin 3) ▸ Subgroup.mem_top σ)
  · have hsh : ∀ (g : Equiv.Perm (Fin 3)) (i : Fin 3), Equiv.Perm.sign g = 1 →
        ((g i : Fin 3).val : ZMod 3) = ((g 0 : Fin 3).val : ZMod 3) + (i.val : ZMod 3) := by decide
    let ψ : alternatingGroup (Fin 3) →* Multiplicative (ZMod 3) :=
      ⟨⟨fun g ↦ Multiplicative.ofAdd ((g.1 0 : Fin 3).val : ZMod 3), rfl⟩, fun x y ↦
        congrArg Multiplicative.ofAdd (hsh x.1 (y.1 0) (Equiv.Perm.mem_alternatingGroup.mp x.2))⟩
    let c3 : alternatingGroup (Fin 3) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    exact ⟨ψ, fun h1 ↦ (by decide : ((c3.1 0 : Fin 3).val : ZMod 3) ≠ 0)
      (congrArg Multiplicative.toAdd (DFunLike.congr_fun h1 c3))⟩
/-- **Sharpness 2 (Characteristic divisibility $\ell \mid n$)**: whenever $1 \le n$ and
$(n : k) = 0$, $\mathrm{tr}(I_n) = 0$ and the trace-zero adjoint invariants are nontrivial. -/
theorem not_isCompl_scalar_traceless_of_natCast_eq_zero {k : Type*} [Field k] {n : ℕ}
    (hn : 1 ≤ n) (h0 : (n : k) = 0) (H : Subgroup (GeneralLinearGroup (Fin n) k)) :
    (1 : Matrix (Fin n) (Fin n) k).trace = 0 ∧
      NumberTheory.fixedPointsSubmodule k H (AdZeroHMod k n H) ≠ ⊥ :=
  ⟨by rw [Matrix.trace_one, Fintype.card_fin, h0],
    fixedPoints_adZero_ne_bot_of_natCast_eq_zero H hn h0⟩
end ConcreteWitnessesAndSharpness

end PaperLib.GaloisDeformation.ThornePatching
