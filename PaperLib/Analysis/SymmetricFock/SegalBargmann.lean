/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import PaperLib.Analysis.SymmetricFock.NumberOperator

import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Holomorphic Segal–Bargmann Realization and Two-Space Second Quantization

Universe-polymorphic two-space functorial symmetric tensor powers `SymmetricFock.symMap₂` and
contraction second quantization `SymmetricFock.secondQuantContraction₂`, the conjugate complex
Hilbert space `SymmetricFock.ConjHilbert` with conjugate symmetric-sector equivalences
`SymmetricFock.conjSymSectorEquiv`, and the holomorphic Segal–Bargmann reproducing kernel Hilbert
space `SymmetricFock.SegalBargmann` over any complex inner product space $H$, complete with
exponential reproducing kernels, normalized kernels, symmetric-tensor power-series isomorphism,
Fréchet holomorphy (entireness), homogeneous sector inclusions, and linear coordinate functions.

## Main declarations

* `SymmetricFock.TensorPow.mapPow₂`, `SymmetricFock.TensorPow.norm_mapPow₂_le`,
  `SymmetricFock.TensorPow.norm_mapPow₂_sub_le`, `SymmetricFock.TensorPow.differentiable_purePow`,
  `SymmetricFock.TensorPow.norm_fderiv_purePow_le`
* `SymmetricFock.symMap₂`, `SymmetricFock.norm_symMap₂_le`, `SymmetricFock.norm_symMap₂_sub_le`,
  `SymmetricFock.symMap₂_adjoint`, `SymmetricFock.instFiniteDimensionalTensorPow`,
  `SymmetricFock.instFiniteDimensionalSymSector`, `SymmetricFock.secondQuantContraction₂`
* `SymmetricFock.ConjHilbert`, `SymmetricFock.toConj`, `SymmetricFock.conjCLM`,
  `SymmetricFock.conjLIE`, `SymmetricFock.conjTensorPowEquiv`, `SymmetricFock.conjSymSectorEquiv`
* `SymmetricFock.SegalBargmann`, `SymmetricFock.SegalBargmann.toSymFockLIE`,
  `SymmetricFock.SegalBargmann.apply_eq_inner_expVec`, `SymmetricFock.SegalBargmann.scalarKer_eq`,
  `SymmetricFock.SegalBargmann.scalarKer_apply_eq`, `SymmetricFock.SegalBargmann.norm_scalarKer`,
  `SymmetricFock.SegalBargmann.dense_span_range_scalarKer`,
  `SymmetricFock.SegalBargmann.normKerFun_apply_eq`,
  `SymmetricFock.SegalBargmann.inner_normKerFun_normKerFun`
* `SymmetricFock.SegalBargmann.coeff`, `SymmetricFock.SegalBargmann.ofPowerSeries`,
  `SymmetricFock.SegalBargmann.hasSum_coeff_eval`,
  `SymmetricFock.SegalBargmann.hasSum_factorial_norm_sq_coeff`,
  `SymmetricFock.SegalBargmann.eq_coeff_of_hasSum_eval`,
  `SymmetricFock.SegalBargmann.differentiable`, `SymmetricFock.SegalBargmann.sectorIncl`,
  `SymmetricFock.SegalBargmann.linearCoord`
-/

@[expose] public section

noncomputable section
open Filter Set Submodule UniformSpace
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace SymmetricFock

open PaperLib.SymmetricFock
universe u u₁ u₂ u₃

/-! ### 1. Two-Space Functorial Symmetric Tensor Powers and Second Quantization -/

namespace TensorPow

open PaperLib.SymmetricFock.TensorPow
section TwoSpace
variable {H₁ : Type u₁} {H₂ : Type u₂} {H₃ : Type u₃}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
variable [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
/-- Two-space functorial $n$-fold completed tensor power $T^{\widehat{\otimes} n}$. -/
def mapPow₂ (T : H₁ →L[ℂ] H₂) : ∀ n : ℕ, TensorPow H₁ n →L[ℂ] TensorPow H₂ n
  | 0 => ((zeroEquiv (H := H₁)).trans
      (zeroEquiv (H := H₂)).symm).toLinearIsometry.toContinuousLinearMap
  | m + 1 => liftSucc m ((succIncl m).toContinuousLinearMap ∘L TensorProduct.mapL T (mapPow₂ T m))

@[simp] theorem mapPow₂_zero (T : H₁ →L[ℂ] H₂) :
    mapPow₂ T 0 = ((zeroEquiv (H := H₁)).trans
      (zeroEquiv (H := H₂)).symm).toLinearIsometry.toContinuousLinearMap := rfl

@[simp] theorem mapPow₂_succ_tmul (T : H₁ →L[ℂ] H₂) (n : ℕ) (v : H₁) (ψ : TensorPow H₁ n) :
    mapPow₂ T (n + 1) (succIncl n (v ⊗ₜ[ℂ] ψ)) = succIncl n (T v ⊗ₜ[ℂ] mapPow₂ T n ψ) := by
  simp [mapPow₂]

@[simp] theorem mapPow₂_purePow (T : H₁ →L[ℂ] H₂) (n : ℕ) (f : H₁) :
    mapPow₂ T n (purePow n f) = purePow n (T f) := by
  induction n with
  | zero => simp [purePow_zero]
  | succ m ih => rw [purePow_succ, mapPow₂_succ_tmul, ih, purePow_succ]

/-- Operator-norm bound `‖mapPow₂ T n‖ ≤ ‖T‖ ^ n`. -/
theorem norm_mapPow₂_le (T : H₁ →L[ℂ] H₂) (n : ℕ) : ‖mapPow₂ T n‖ ≤ ‖T‖ ^ n := by
  induction n with
  | zero => rw [mapPow₂_zero, pow_zero]; exact LinearIsometry.norm_toContinuousLinearMap_le _
  | succ m ih =>
    exact (norm_liftSucc_le m _).trans <| (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _)
        (TensorProduct.norm_mapL_le T (mapPow₂ T m))
        (norm_nonneg (TensorProduct.mapL T (mapPow₂ T m))) zero_le_one).trans <| by
          rw [one_mul, pow_succ']; exact mul_le_mul_of_nonneg_left ih (norm_nonneg T)

private theorem liftSucc_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (n : ℕ) (L₁ L₂ : (H₁ ⊗[ℂ] TensorPow H₁ n) →L[ℂ] F) :
    liftSucc n L₁ - liftSucc n L₂ = liftSucc n (L₁ - L₂) :=
  ContinuousLinearMap.ext fun z ↦ (denseRange_succIncl (H := H₁) n).induction_on z
    (isClosed_eq (by fun_prop) (by fun_prop)) fun _ ↦ by simp

private theorem mapL_sub_mapL {E₁ E₂ G₁ G₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℂ E₂] [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂]
    (S T : E₁ →L[ℂ] E₂) (A B : G₁ →L[ℂ] G₂) :
    TensorProduct.mapL S A - TensorProduct.mapL T B =
      TensorProduct.mapL (S - T) A + TensorProduct.mapL T (A - B) := by
  calc TensorProduct.mapL S A - TensorProduct.mapL T B
      = TensorProduct.mapL (S - T + T) A - TensorProduct.mapL T B := by rw [sub_add_cancel]
    _ = TensorProduct.mapL (S - T) A +
          (TensorProduct.mapL T (A - B + B) - TensorProduct.mapL T B) := by
        rw [TensorProduct.mapL_add_left, add_sub_assoc, sub_add_cancel]
    _ = TensorProduct.mapL (S - T) A + TensorProduct.mapL T (A - B) := by
        rw [TensorProduct.mapL_add_right, add_sub_cancel_right]

/-- Quantitative Lipschitz bound `‖mapPow₂ S n - mapPow₂ T n‖ ≤ n * r ^ (n - 1) * ‖S - T‖`. -/
theorem norm_mapPow₂_sub_le (n : ℕ) (S T : H₁ →L[ℂ] H₂) {r : ℝ}
    (hr : 0 ≤ r) (hS : ‖S‖ ≤ r) (hT : ‖T‖ ≤ r) :
    ‖mapPow₂ S n - mapPow₂ T n‖ ≤ n * r ^ (n - 1) * ‖S - T‖ := by
  induction n with
  | zero => simp [mapPow₂_zero]
  | succ m ih =>
    have hdiff : mapPow₂ S (m + 1) - mapPow₂ T (m + 1) = liftSucc m
        ((succIncl m).toContinuousLinearMap ∘L (TensorProduct.mapL (S - T) (mapPow₂ S m) +
          TensorProduct.mapL T (mapPow₂ S m - mapPow₂ T m))) := by
      change liftSucc m _ - liftSucc m _ = _
      rw [liftSucc_sub, ← ContinuousLinearMap.comp_sub, mapL_sub_mapL]
    have hmS := (norm_mapPow₂_le S m).trans (pow_le_pow_left₀ (norm_nonneg S) hS m)
    have h1 : ‖TensorProduct.mapL (S - T) (mapPow₂ S m)‖ ≤ r ^ m * ‖S - T‖ :=
      (TensorProduct.norm_mapL_le _ _).trans <| by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hmS (norm_nonneg _)
    have h2 := (TensorProduct.norm_mapL_le T (mapPow₂ S m - mapPow₂ T m)).trans
      (mul_le_mul hT ih (norm_nonneg _) hr)
    have hsum : ‖TensorProduct.mapL (S - T) (mapPow₂ S m) +
        TensorProduct.mapL T (mapPow₂ S m - mapPow₂ T m)‖ ≤ (m + 1 : ℕ) * r ^ m * ‖S - T‖ := by
      refine (ContinuousLinearMap.opNorm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]; push_cast
        rw [show r * (((k : ℝ) + 1) * r ^ k * ‖S - T‖) =
          ((k : ℝ) + 1) * (r * r ^ k) * ‖S - T‖ by ring, ← pow_succ']; linarith
    rw [hdiff]
    exact (norm_liftSucc_le m _).trans <| (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _) hsum
        (ContinuousLinearMap.opNorm_nonneg _) zero_le_one).trans (by simp)
end TwoSpace
section PurePowCalculus
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
private theorem exists_hasFDerivAt_purePow_bound (j : ℕ) (z : H) :
    ∃ L : H →L[ℂ] TensorPow H j,
      HasFDerivAt (purePow (H := H) j) L z ∧ ‖L‖ ≤ j * ‖z‖ ^ (j - 1) := by
  induction j with
  | zero =>
    refine ⟨0, ?_, by simp⟩
    rw [show purePow (H := H) 0 = fun _ ↦ zeroEquiv.symm (1 : ℂ) from funext purePow_zero]
    exact hasFDerivAt_const _ z
  | succ m ih =>
    obtain ⟨L, hL, hLnorm⟩ := ih
    let B := TensorProduct.mkL ℂ H (TensorPow H m)
    have hprod := B.hasFDerivAt_of_bilinear (hasFDerivAt_id z) hL
    let L' := (succIncl m).toContinuousLinearMap.comp
      (B.precompR H z L + B.precompL H (.id ℂ H) (purePow m z))
    refine ⟨L', ((succIncl m).toContinuousLinearMap.hasFDerivAt).comp z hprod, ?_⟩
    have hR : ‖B.precompR H z L‖ ≤ ‖z‖ * ‖L‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
        change ‖z ⊗ₜ[ℂ] L v‖ ≤ (‖z‖ * ‖L‖) * ‖v‖; rw [TensorProduct.norm_tmul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg z)
    have hP : ‖B.precompL H (.id ℂ H) (purePow m z)‖ ≤ ‖z‖ ^ m :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
        change ‖v ⊗ₜ[ℂ] purePow m z‖ ≤ ‖z‖ ^ m * ‖v‖
        rw [TensorProduct.norm_tmul, norm_purePow, mul_comm]
    have hsum : ‖B.precompR H z L + B.precompL H (.id ℂ H) (purePow m z)‖ ≤
        (m + 1 : ℕ) * ‖z‖ ^ m := by
      refine (ContinuousLinearMap.opNorm_add_le _ _).trans ((add_le_add
        (hR.trans (mul_le_mul_of_nonneg_left hLnorm (norm_nonneg z))) hP).trans ?_)
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]; push_cast
        rw [show ‖z‖ * (((k : ℝ) + 1) * ‖z‖ ^ k) = ((k : ℝ) + 1) * (‖z‖ * ‖z‖ ^ k) by ring,
          ← pow_succ']; linarith
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _) hsum
        (ContinuousLinearMap.opNorm_nonneg _) zero_le_one).trans (by simp)

/-- The pure tensor power map `purePow j : H → TensorPow H j` is Fréchet complex-differentiable. -/
theorem differentiable_purePow (j : ℕ) : Differentiable ℂ (purePow (H := H) j) := fun z ↦
  (exists_hasFDerivAt_purePow_bound j z).choose_spec.1.differentiableAt

/-- Operator-norm bound `‖fderiv ℂ (purePow j) z‖ ≤ j * ‖z‖ ^ (j - 1)` on `TensorPow H j`. -/
theorem norm_fderiv_purePow_le (j : ℕ) (z : H) :
    ‖fderiv ℂ (purePow (H := H) j) z‖ ≤ j * ‖z‖ ^ (j - 1) := by
  obtain ⟨L, hL, hLnorm⟩ := exists_hasFDerivAt_purePow_bound j z; rwa [hL.fderiv]
end PurePowCalculus
end TensorPow
/-- Continuous semilinear maps sending pure powers into `symSubmodule` preserve `symSubmodule`. -/
theorem mapsTo_symSubmodule_semilinear {E₁ : Type u₁} {E₂ : Type u₂}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℂ E₂] {σ : ℂ →+* ℂ} {m k : ℕ} (L : TensorPow E₁ m →SL[σ] TensorPow E₂ k)
    (h : ∀ z : E₁, L (TensorPow.purePow m z) ∈ symSubmodule E₂ k) :
    ∀ x ∈ symSubmodule E₁ m, L x ∈ symSubmodule E₂ k := by
  have hspan : (Submodule.span ℂ (Set.range (TensorPow.purePow (H := E₁) m)) :
      Set (TensorPow E₁ m)) ⊆ L ⁻¹' (symSubmodule E₂ k : Set (TensorPow E₂ k)) := fun x hx ↦
    Submodule.span_induction (by rintro _ ⟨z, rfl⟩; exact h z)
      (by change L 0 ∈ symSubmodule E₂ k; rw [map_zero]; exact (symSubmodule E₂ k).zero_mem)
      (fun u v _ _ (hu : L u ∈ symSubmodule E₂ k) (hv : L v ∈ symSubmodule E₂ k) ↦ by
        change L (u + v) ∈ symSubmodule E₂ k; rw [map_add]; exact (symSubmodule E₂ k).add_mem hu hv)
      (fun c u _ (hu : L u ∈ symSubmodule E₂ k) ↦ by
        change L (c • u) ∈ symSubmodule E₂ k
        rw [map_smulₛₗ]; exact (symSubmodule E₂ k).smul_mem _ hu) hx
  intro x hx; change x ∈ (symSubmodule E₁ m : Set (TensorPow E₁ m)) at hx
  rw [symSubmodule_def, Submodule.topologicalClosure_coe] at hx
  exact closure_minimal hspan ((instIsClosedSymSubmodule k).preimage L.continuous) hx
section TwoSpaceSymSector
variable {H₁ : Type u₁} {H₂ : Type u₂} {H₃ : Type u₃}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
variable [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
/-- Functorial symmetric $n$-th tensor power $T^{\vee n} : H_1^{\vee n} \to_L H_2^{\vee n}$. -/
def symMap₂ (n : ℕ) (T : H₁ →L[ℂ] H₂) : SymSector H₁ n →L[ℂ] SymSector H₂ n :=
  ((TensorPow.mapPow₂ T n).comp (symSubmodule H₁ n).subtypeL).codRestrict (symSubmodule H₂ n)
    fun ψ ↦ mapsTo_symSubmodule_semilinear (TensorPow.mapPow₂ T n)
      (fun f ↦ by rw [TensorPow.mapPow₂_purePow]; exact purePow_mem_symSubmodule n (T f))
      (ψ : TensorPow H₁ n) ψ.2

/-- Unfolding lemma for `symMap₂ n T` on coercion to `TensorPow H₂ n`. -/
theorem symMap₂_def (n : ℕ) (T : H₁ →L[ℂ] H₂) (ψ : SymSector H₁ n) :
    ((symMap₂ n T ψ : SymSector H₂ n) : TensorPow H₂ n) =
      TensorPow.mapPow₂ T n (ψ : TensorPow H₁ n) := rfl

@[simp, grind =] theorem symMap₂_symPow (n : ℕ) (T : H₁ →L[ℂ] H₂) (f : H₁) :
    symMap₂ n T (symPow n f) = symPow n (T f) := by ext; exact TensorPow.mapPow₂_purePow T n f

@[simp] theorem symMap₂_id (n : ℕ) :
    symMap₂ n (ContinuousLinearMap.id ℂ H₁) = ContinuousLinearMap.id ℂ (SymSector H₁ n) :=
  ext_symSector_clm fun _ ↦ by simp

/-- Functorial composition law `symMap₂ n (S ∘L T) = symMap₂ n S ∘L symMap₂ n T`. -/
theorem symMap₂_comp (n : ℕ) (S : H₂ →L[ℂ] H₃) (T : H₁ →L[ℂ] H₂) :
    symMap₂ n (S ∘L T) = symMap₂ n S ∘L symMap₂ n T := ext_symSector_clm fun _ ↦ by simp

/-- Operator-norm bound `‖symMap₂ n T‖ ≤ ‖T‖ ^ n`. -/
theorem norm_symMap₂_le (n : ℕ) (T : H₁ →L[ℂ] H₂) : ‖symMap₂ n T‖ ≤ ‖T‖ ^ n :=
  (ContinuousLinearMap.opNorm_le_bound (symMap₂ n T) (norm_nonneg (TensorPow.mapPow₂ T n)) fun ψ ↦
    (TensorPow.mapPow₂ T n).le_opNorm (ψ : TensorPow H₁ n)).trans (TensorPow.norm_mapPow₂_le T n)

/-- Quantitative Lipschitz bound `‖symMap₂ n S - symMap₂ n T‖ ≤ n * r ^ (n - 1) * ‖S - T‖`. -/
theorem norm_symMap₂_sub_le (n : ℕ) (S T : H₁ →L[ℂ] H₂) {r : ℝ}
    (hr : 0 ≤ r) (hS : ‖S‖ ≤ r) (hT : ‖T‖ ≤ r) :
    ‖symMap₂ n S - symMap₂ n T‖ ≤ n * r ^ (n - 1) * ‖S - T‖ :=
  (ContinuousLinearMap.opNorm_le_bound (symMap₂ n S - symMap₂ n T)
    (norm_nonneg (TensorPow.mapPow₂ S n - TensorPow.mapPow₂ T n)) fun ψ ↦
      (TensorPow.mapPow₂ S n - TensorPow.mapPow₂ T n).le_opNorm (ψ : TensorPow H₁ n)).trans
    (TensorPow.norm_mapPow₂_sub_le n S T hr hS hT)

@[simp] theorem symMap₂_adjoint [CompleteSpace H₁] [CompleteSpace H₂]
    (n : ℕ) (T : H₁ →L[ℂ] H₂) : (symMap₂ n T).adjoint = symMap₂ n T.adjoint := by
  refine ext_symSector_clm fun f ↦ eq_of_inner_symPow_right fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, symMap₂_symPow, symMap₂_symPow, inner_symPow,
    inner_symPow, ContinuousLinearMap.adjoint_inner_left]

/-- Contraction second quantization $\Gamma(T) : \mathcal{F}_s(H_1) \to_L \mathcal{F}_s(H_2)$. -/
def secondQuantContraction₂ (T : H₁ →L[ℂ] H₂) (hT : ‖T‖ ≤ 1) : SymFock H₁ →L[ℂ] SymFock H₂ :=
  lp.mapCLM 2 (fun n ↦ symMap₂ n T) zero_le_one fun n ↦
    (norm_symMap₂_le n T).trans ((pow_le_pow_left₀ (norm_nonneg T) hT n).trans_eq (one_pow n))

/-- Unfolding lemma for `secondQuantContraction₂ T hT`. -/
theorem secondQuantContraction₂_def (T : H₁ →L[ℂ] H₂) (hT : ‖T‖ ≤ 1) :
    secondQuantContraction₂ T hT = lp.mapCLM 2 (fun n ↦ symMap₂ n T) zero_le_one fun n ↦
      (norm_symMap₂_le n T).trans
        ((pow_le_pow_left₀ (norm_nonneg T) hT n).trans_eq (one_pow n)) := rfl

@[simp, grind =] theorem secondQuantContraction₂_apply (T : H₁ →L[ℂ] H₂) (hT : ‖T‖ ≤ 1)
    (Ψ : SymFock H₁) (n : ℕ) : secondQuantContraction₂ T hT Ψ n = symMap₂ n T (Ψ n) := rfl

@[simp, grind =] theorem secondQuantContraction₂_expVec (T : H₁ →L[ℂ] H₂) (hT : ‖T‖ ≤ 1) (f : H₁) :
    secondQuantContraction₂ T hT (expVec f) = expVec (T f) :=
  lp.ext (funext fun n ↦ by simp [secondQuantContraction₂_apply, expVec_apply, map_smul])

@[simp, grind =] theorem secondQuantContraction₂_sectorIncl (T : H₁ →L[ℂ] H₂) (hT : ‖T‖ ≤ 1)
    (n : ℕ) (ψ : SymSector H₁ n) :
    secondQuantContraction₂ T hT (sectorIncl n ψ) = sectorIncl n (symMap₂ n T ψ) :=
  lp.ext (funext fun m ↦ by
    rcases eq_or_ne m n with rfl | hmn
    · simp
    · rw [secondQuantContraction₂_apply, sectorIncl_apply_of_ne hmn, map_zero,
        sectorIncl_apply_of_ne hmn])

/-- Contraction bound `‖secondQuantContraction₂ T hT‖ ≤ 1`. -/
theorem norm_secondQuantContraction₂_le (T : H₁ →L[ℂ] H₂) (hT : ‖T‖ ≤ 1) :
    ‖secondQuantContraction₂ T hT‖ ≤ 1 := lp.norm_mapCLM_le 2 (fun n ↦ symMap₂ n T) zero_le_one _
end TwoSpaceSymSector
section FiniteDimensionalSectors
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- When `H` is finite-dimensional over `ℂ`, every `TensorPow H n` is finite-dimensional. -/
instance instFiniteDimensionalTensorPow [FiniteDimensional ℂ H] (n : ℕ) :
    FiniteDimensional ℂ (TensorPow H n) := by
  induction n with
  | zero => exact (TensorPow.zeroEquiv (H := H)).symm.toLinearEquiv.finiteDimensional
  | succ m ih =>
    let _ : FiniteDimensional ℂ (TensorPow H m) := ih
    let _ : CompleteSpace (H ⊗[ℂ] TensorPow H m) := FiniteDimensional.completeSpace ℂ _
    let e := TensorPow.succIncl (H := H) m; have hsurj : Function.Surjective e := by
      rw [← Set.range_eq_univ, ← e.isometry.isClosedEmbedding.isClosed_range.closure_eq]
      exact (TensorPow.denseRange_succIncl (H := H) m).closure_eq
    exact (LinearIsometryEquiv.ofSurjective e hsurj).toLinearEquiv.finiteDimensional

/-- When `H` is finite-dimensional over `ℂ`, every `SymSector H n` is finite-dimensional. -/
instance instFiniteDimensionalSymSector [FiniteDimensional ℂ H] (n : ℕ) :
    FiniteDimensional ℂ (SymSector H n) := inferInstance

/-- Fréchet complex differentiability of the homogeneous polynomial `z ↦ ⟪ψ, symPow j z⟫_ℂ`. -/
theorem differentiable_inner_symPow (j : ℕ) (ψ : SymSector H j) :
    Differentiable ℂ (fun z : H ↦ ⟪ψ, symPow j z⟫_ℂ) :=
  (innerSL ℂ (ψ : TensorPow H j)).differentiable.comp (TensorPow.differentiable_purePow j)

/-- Fréchet derivative operator-norm bound for `z ↦ ⟪ψ, symPow j z⟫_ℂ`. -/
theorem norm_fderiv_inner_symPow_le (j : ℕ) (ψ : SymSector H j) (z : H) :
    ‖fderiv ℂ (fun z : H ↦ ⟪ψ, symPow j z⟫_ℂ) z‖ ≤ j * ‖z‖ ^ (j - 1) * ‖ψ‖ := by
  have hd : HasFDerivAt (fun y : H ↦ ⟪ψ, symPow j y⟫_ℂ)
      ((innerSL ℂ (ψ : TensorPow H j)).comp (fderiv ℂ (TensorPow.purePow (H := H) j) z)) z :=
    (innerSL ℂ (ψ : TensorPow H j)).hasFDerivAt.comp z
      (TensorPow.differentiable_purePow j z).hasFDerivAt
  rw [hd.fderiv]; refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [innerSL_apply_norm, Submodule.norm_coe, mul_comm]
  exact mul_le_mul_of_nonneg_right (TensorPow.norm_fderiv_purePow_le j z) (norm_nonneg ψ)
end FiniteDimensionalSectors

/-! ### 2. Conjugate Hilbert Space `ConjHilbert H` and Conjugate Sector Equivalence -/

/-- The complex-conjugate space $\overline{H}$ of $H$, reversing complex scalar multiplication
and inner product while preserving the underlying normed additive group. -/
@[ext]
structure ConjHilbert (H : Type u) : Type u where
  /-- Wrap a vector of `H` in `ConjHilbert H`. -/
  ofRaw ::
  /-- Underlying vector in `H`. -/
  toRaw : H

namespace ConjHilbert
@[simp] theorem toRaw_ofRaw {H : Type u} (x : H) : (ofRaw x).toRaw = x := rfl

@[simp] theorem ofRaw_toRaw {H : Type u} (x : ConjHilbert H) : ofRaw x.toRaw = x := rfl
section AddCommGroup
variable {H : Type u} [AddCommGroup H]
/-- Additive commutative group structure on `ConjHilbert H` transported from `H`. -/
instance instAddCommGroup : AddCommGroup (ConjHilbert H) where
  add x y := ⟨x.toRaw + y.toRaw⟩; zero := ⟨0⟩; neg x := ⟨-x.toRaw⟩; sub x y := ⟨x.toRaw - y.toRaw⟩
  nsmul n x := ⟨n • x.toRaw⟩; zsmul z x := ⟨z • x.toRaw⟩
  add_assoc _ _ _ := ConjHilbert.ext (add_assoc _ _ _); zero_add _ := ConjHilbert.ext (zero_add _)
  add_zero _ := ConjHilbert.ext (add_zero _); neg_add_cancel _ := ConjHilbert.ext (neg_add_cancel _)
  add_comm _ _ := ConjHilbert.ext (add_comm _ _)
  sub_eq_add_neg _ _ := ConjHilbert.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ConjHilbert.ext (zero_nsmul _); nsmul_succ _ _ := ConjHilbert.ext (succ_nsmul _ _)
  zsmul_zero' _ := ConjHilbert.ext (zero_zsmul _)
  zsmul_succ' _ _ := ConjHilbert.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ConjHilbert.ext (SubNegMonoid.zsmul_neg' _ _)

@[simp] theorem toRaw_zero : (0 : ConjHilbert H).toRaw = 0 := rfl

@[simp] theorem toRaw_add (x y : ConjHilbert H) : (x + y).toRaw = x.toRaw + y.toRaw := rfl

@[simp] theorem toRaw_neg (x : ConjHilbert H) : (-x).toRaw = -x.toRaw := rfl

@[simp] theorem toRaw_sub (x y : ConjHilbert H) : (x - y).toRaw = x.toRaw - y.toRaw := rfl
end AddCommGroup
section NormedSpace
variable {H : Type u} [NormedAddCommGroup H]
/-- Normed additive commutative group structure on `ConjHilbert H` with `‖x‖ = ‖x.toRaw‖`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ConjHilbert H) :=
  NormedAddCommGroup.induced (ConjHilbert H) H (AddMonoidHom.mk' toRaw fun _ _ ↦ rfl)
    fun _ _ ↦ ConjHilbert.ext

@[simp] theorem norm_toRaw (x : ConjHilbert H) : ‖x.toRaw‖ = ‖x‖ := rfl

/-- Completeness of `ConjHilbert H` whenever `H` is complete. -/
instance instCompleteSpace [CompleteSpace H] : CompleteSpace (ConjHilbert H) :=
  (completeSpace_congr (UniformEquiv.mk ⟨toRaw, ofRaw, fun _ ↦ rfl, fun _ ↦ rfl⟩
    uniformContinuous_comap (uniformContinuous_comap' uniformContinuous_id)).isUniformEmbedding).mpr
    inferInstance
section Module
variable [NormedSpace ℂ H]
/-- Conjugate complex scalar action `(c • x).toRaw = conj c • x.toRaw` on `ConjHilbert H`. -/
instance instSMulComplex : SMul ℂ (ConjHilbert H) := ⟨fun c x ↦ ⟨conj c • x.toRaw⟩⟩

@[simp] theorem toRaw_smul (c : ℂ) (x : ConjHilbert H) : (c • x).toRaw = conj c • x.toRaw := rfl

/-- Complex module structure on `ConjHilbert H`. -/
instance instModuleComplex : Module ℂ (ConjHilbert H) where
  one_smul _ := ConjHilbert.ext (by simp); mul_smul _ _ _ := ConjHilbert.ext (by simp [mul_smul])
  smul_zero _ := ConjHilbert.ext (by simp); smul_add _ _ _ := ConjHilbert.ext (by simp [smul_add])
  add_smul _ _ _ := ConjHilbert.ext (by simp [add_smul]); zero_smul _ := ConjHilbert.ext (by simp)

/-- Complex normed space structure on `ConjHilbert H`. -/
instance instNormedSpaceComplex : NormedSpace ℂ (ConjHilbert H) where
  norm_smul_le c x := by
    change ‖conj c • x.toRaw‖ ≤ ‖c‖ * ‖x.toRaw‖; rw [norm_smul, Complex.norm_conj]
end Module
section InnerProduct
variable [InnerProductSpace ℂ H]
/-- Complex inner product `⟪x, y⟫_ℂ = ⟪y.toRaw, x.toRaw⟫_ℂ` on `ConjHilbert H`. -/
instance instInnerComplex : Inner ℂ (ConjHilbert H) := ⟨fun x y ↦ ⟪y.toRaw, x.toRaw⟫_ℂ⟩

/-- Unfolding lemma for the inner product on `ConjHilbert H`. -/
theorem inner_def (x y : ConjHilbert H) : ⟪x, y⟫_ℂ = ⟪y.toRaw, x.toRaw⟫_ℂ := rfl

/-- Complex inner product space structure on `ConjHilbert H`. -/
instance instInnerProductSpaceComplex : InnerProductSpace ℂ (ConjHilbert H) where
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := ℂ) x.toRaw
  conj_inner_symm x y := inner_conj_symm y.toRaw x.toRaw
  add_left x y z := inner_add_right z.toRaw x.toRaw y.toRaw
  smul_left x y c := inner_smul_right y.toRaw x.toRaw (conj c)
end InnerProduct
end NormedSpace
end ConjHilbert
section ConjMaps
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {H₁ : Type u₁} {H₂ : Type u₂} {H₃ : Type u₃}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
variable [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
/-- Canonical conjugate-linear isometric equivalence $H \simeq_{\ell i}^* \overline{H}$. -/
def toConj : H ≃ₗᵢ⋆[ℂ] ConjHilbert H :=
  { toFun := ConjHilbert.ofRaw, invFun := ConjHilbert.toRaw, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ ConjHilbert.ext (by simp), left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, norm_map' := fun _ ↦ rfl }

/-- Unfolding lemma for `toConj`. -/
theorem toConj_def (x : H) : toConj x = ConjHilbert.ofRaw x := rfl

@[simp] theorem toRaw_toConj (x : H) : (toConj x).toRaw = x := rfl

@[simp] theorem toConj_symm_apply (y : ConjHilbert H) : toConj.symm y = y.toRaw := rfl

/-- Norm preservation `‖toConj x‖ = ‖x‖`. -/
theorem norm_toConj (x : H) : ‖toConj x‖ = ‖x‖ := toConj.norm_map x

@[simp, grind =] theorem inner_toConj (x y : H) : ⟪toConj x, toConj y⟫_ℂ = ⟪y, x⟫_ℂ := rfl

private theorem inner_conjLIE {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (J : E₁ ≃ₗᵢ⋆[ℂ] E₂) (x y : E₁) : ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ := by
  let L : E₁ →ₗᵢ[ℂ] ConjHilbert E₂ := (toConj (H := E₂)).toLinearIsometry.comp J.toLinearIsometry
  simpa [L] using L.inner_map_map y x

/-- Functorial action $\overline{T} : \overline{H_1} \to_L \overline{H_2}$ of $T$. -/
def conjCLM (T : H₁ →L[ℂ] H₂) : ConjHilbert H₁ →L[ℂ] ConjHilbert H₂ :=
  ((toConj (H := H₂)).toContinuousLinearEquiv.toContinuousLinearMap.comp T).comp
    (toConj (H := H₁)).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Unfolding lemma for `conjCLM T`. -/
theorem conjCLM_def (T : H₁ →L[ℂ] H₂) (y : ConjHilbert H₁) :
    conjCLM T y = toConj (T (toConj.symm y)) := rfl

@[simp, grind =]
theorem conjCLM_toConj (T : H₁ →L[ℂ] H₂) (x : H₁) : conjCLM T (toConj x) = toConj (T x) := rfl

@[simp] theorem norm_conjCLM (T : H₁ →L[ℂ] H₂) : ‖conjCLM T‖ = ‖T‖ :=
  le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y ↦ by
      rw [conjCLM_def, toConj.norm_map]
      exact (T.le_opNorm (toConj.symm y)).trans_eq (by rw [toConj.symm.norm_map]))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (conjCLM T)) fun x ↦ by
      simpa only [conjCLM_toConj, toConj.norm_map] using (conjCLM T).le_opNorm (toConj x))

@[simp] theorem conjCLM_id :
    conjCLM (ContinuousLinearMap.id ℂ H₁) = ContinuousLinearMap.id ℂ (ConjHilbert H₁) :=
  ContinuousLinearMap.ext fun y ↦ toConj.apply_symm_apply y

/-- Functorial composition law `conjCLM (S ∘L T) = conjCLM S ∘L conjCLM T`. -/
theorem conjCLM_comp (S : H₂ →L[ℂ] H₃) (T : H₁ →L[ℂ] H₂) :
    conjCLM (S ∘L T) = conjCLM S ∘L conjCLM T := ContinuousLinearMap.ext fun _ ↦ rfl

@[simp] theorem conjCLM_adjoint [CompleteSpace H₁] [CompleteSpace H₂] (T : H₁ →L[ℂ] H₂) :
    (conjCLM T).adjoint = conjCLM T.adjoint := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [← toConj.apply_symm_apply u, ← toConj.apply_symm_apply v,
    ContinuousLinearMap.adjoint_inner_left, conjCLM_toConj, conjCLM_toConj, inner_toConj,
    inner_toConj, ContinuousLinearMap.adjoint_inner_right]

/-- Unitary action $\overline{U} : \overline{H_1} \simeq_{\ell i} \overline{H_2}$ of $U$. -/
def conjLIE (U : H₁ ≃ₗᵢ[ℂ] H₂) : ConjHilbert H₁ ≃ₗᵢ[ℂ] ConjHilbert H₂ :=
  (toConj (H := H₁)).symm.trans (U.trans (toConj (H := H₂)))

/-- Unfolding lemma for `conjLIE U`. -/
theorem conjLIE_def (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    conjLIE U = (toConj (H := H₁)).symm.trans (U.trans (toConj (H := H₂))) := rfl

@[simp, grind =] theorem conjLIE_toConj (U : H₁ ≃ₗᵢ[ℂ] H₂) (x : H₁) :
    conjLIE U (toConj x) = toConj (U x) := by simp [conjLIE]

@[simp] theorem conjLIE_symm (U : H₁ ≃ₗᵢ[ℂ] H₂) : (conjLIE U).symm = conjLIE U.symm := rfl

/-- Complex conjugation on `ℂ` as a conjugate-linear isometric equivalence `ℂ ≃ₗᵢ⋆[ℂ] ℂ`. -/
def conjComplexLIE : ℂ ≃ₗᵢ⋆[ℂ] ℂ :=
  { toFun := starRingEnd ℂ, invFun := starRingEnd ℂ, map_add' := map_add _,
    map_smul' := fun c z ↦ map_mul _ c z, left_inv := Complex.conj_conj,
    right_inv := Complex.conj_conj, norm_map' := Complex.norm_conj }

/-- Semilinear algebraic tensor equivalence induced by two conjugate-linear isometries. -/
def conjTensorCongr {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℂ E₂] [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] (J₁ : E₁ ≃ₗᵢ⋆[ℂ] E₂) (J₂ : F₁ ≃ₗᵢ⋆[ℂ] F₂) :
    (E₁ ⊗[ℂ] F₁) ≃ₛₗ[starRingEnd ℂ] (E₂ ⊗[ℂ] F₂) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.map J₁.toLinearEquiv.toLinearMap J₂.toLinearEquiv.toLinearMap)
    (TensorProduct.map J₁.symm.toLinearEquiv.toLinearMap J₂.symm.toLinearEquiv.toLinearMap)
    (TensorProduct.ext' fun _ _ ↦ by simp) (TensorProduct.ext' fun _ _ ↦ by simp)

private theorem norm_conjTensorCongr {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℂ E₂] [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] (J₁ : E₁ ≃ₗᵢ⋆[ℂ] E₂) (J₂ : F₁ ≃ₗᵢ⋆[ℂ] F₂)
    (x : E₁ ⊗[ℂ] F₁) : ‖conjTensorCongr J₁ J₂ x‖ = ‖x‖ := by
  have hinner : ∀ u v : E₁ ⊗[ℂ] F₁,
      ⟪conjTensorCongr J₁ J₂ u, conjTensorCongr J₁ J₂ v⟫_ℂ = ⟪v, u⟫_ℂ := fun u v ↦
    TensorProduct.inductionOn u
      (fun a₁ b₁ ↦ TensorProduct.inductionOn v
        (fun a₂ b₂ ↦ by
          change ⟪J₁ a₁ ⊗ₜ[ℂ] J₂ b₁, J₁ a₂ ⊗ₜ[ℂ] J₂ b₂⟫_ℂ = ⟪a₂ ⊗ₜ[ℂ] b₂, a₁ ⊗ₜ[ℂ] b₁⟫_ℂ
          rw [TensorProduct.inner_tmul, TensorProduct.inner_tmul, inner_conjLIE J₁,
            inner_conjLIE J₂])
        fun _ _ hy₁ hy₂ ↦ by rw [map_add, inner_add_right, inner_add_left, hy₁, hy₂])
      fun _ _ hx₁ hx₂ ↦ by rw [map_add, inner_add_left, inner_add_right, hx₁, hx₂]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ), hinner x x]

/-- Canonical conjugate-linear isometric equivalence on completed $n$-fold tensor powers. -/
def conjTensorPowEquiv : ∀ n : ℕ, TensorPow H n ≃ₗᵢ⋆[ℂ] TensorPow (ConjHilbert H) n
  | 0 => ((TensorPow.zeroEquiv (H := H)).trans conjComplexLIE).trans
      (TensorPow.zeroEquiv (H := ConjHilbert H)).symm
  | m + 1 =>
    (conjTensorCongr (toConj (H := H)) (conjTensorPowEquiv m)).extendOfIsometry
      (TensorPow.succIncl (H := H) m).toLinearMap
      (TensorPow.succIncl (H := ConjHilbert H) m).toLinearMap
      (TensorPow.denseRange_succIncl (H := H) m) (TensorPow.denseRange_succIncl (H := _) m)
      fun x ↦ by
        simp only [LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map]
        exact norm_conjTensorCongr _ _ x

@[simp] theorem conjTensorPowEquiv_purePow (n : ℕ) (z : H) :
    conjTensorPowEquiv n (TensorPow.purePow n z) = TensorPow.purePow n (toConj z) := by
  induction n with
  | zero => simp [conjTensorPowEquiv, conjComplexLIE, TensorPow.purePow_zero]
  | succ m ih =>
    simp only [conjTensorPowEquiv, TensorPow.purePow_succ]
    erw [LinearEquiv.extendOfIsometry_eq]; rw [← ih]; rfl

@[simp] theorem conjTensorPowEquiv_symm_purePow (n : ℕ) (w : ConjHilbert H) :
    (conjTensorPowEquiv n).symm (TensorPow.purePow n w) = TensorPow.purePow n (toConj.symm w) := by
  apply (conjTensorPowEquiv n).injective
  rw [LinearIsometryEquiv.apply_symm_apply, conjTensorPowEquiv_purePow, toConj.apply_symm_apply]

@[simp] theorem inner_conjTensorPowEquiv (n : ℕ) (ψ φ : TensorPow H n) :
    ⟪conjTensorPowEquiv n ψ, conjTensorPowEquiv n φ⟫_ℂ = ⟪φ, ψ⟫_ℂ :=
  inner_conjLIE (conjTensorPowEquiv n) ψ φ

/-- Canonical conjugate-linear isometric equivalence on symmetric $n$-particle sectors. -/
def conjSymSectorEquiv (n : ℕ) : SymSector H n ≃ₗᵢ⋆[ℂ] SymSector (ConjHilbert H) n where
  toFun ψ := ⟨conjTensorPowEquiv n (ψ : TensorPow H n),
    mapsTo_symSubmodule_semilinear
      (conjTensorPowEquiv n).toContinuousLinearEquiv.toContinuousLinearMap
      (fun z ↦ by
        rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          conjTensorPowEquiv_purePow]; exact purePow_mem_symSubmodule n _) (ψ : TensorPow H n) ψ.2⟩
  invFun φ := ⟨(conjTensorPowEquiv n).symm (φ : TensorPow (ConjHilbert H) n),
    mapsTo_symSubmodule_semilinear
      (conjTensorPowEquiv n).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (fun w ↦ by
        rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          conjTensorPowEquiv_symm_purePow]; exact purePow_mem_symSubmodule n _)
      (φ : TensorPow (ConjHilbert H) n) φ.2⟩
  map_add' _ _ := Subtype.ext (map_add (conjTensorPowEquiv n) _ _)
  map_smul' c _ := Subtype.ext (map_smulₛₗ (conjTensorPowEquiv n) c _)
  left_inv _ := Subtype.ext ((conjTensorPowEquiv n).symm_apply_apply _)
  right_inv _ := Subtype.ext ((conjTensorPowEquiv n).apply_symm_apply _)
  norm_map' ψ := (conjTensorPowEquiv n).norm_map (ψ : TensorPow H n)

/-- Unfolding lemma for `conjSymSectorEquiv n` on coercion to `TensorPow`. -/
theorem conjSymSectorEquiv_def (n : ℕ) (ψ : SymSector H n) :
    ((conjSymSectorEquiv n ψ : SymSector (ConjHilbert H) n) : TensorPow (ConjHilbert H) n) =
      conjTensorPowEquiv n (ψ : TensorPow H n) := rfl

@[simp, grind =] theorem conjSymSectorEquiv_symPow (n : ℕ) (z : H) :
    conjSymSectorEquiv n (symPow n z) = symPow n (toConj z) := by
  ext; exact conjTensorPowEquiv_purePow n z

@[simp, grind =] theorem conjSymSectorEquiv_symm_symPow (n : ℕ) (w : ConjHilbert H) :
    (conjSymSectorEquiv n).symm (symPow n w) = symPow n (toConj.symm w) := by
  ext; exact conjTensorPowEquiv_symm_purePow n w

/-- Inner-product reversal of `conjSymSectorEquiv n`. -/
@[grind =] theorem inner_conjSymSectorEquiv (n : ℕ) (ψ φ : SymSector H n) :
    ⟪conjSymSectorEquiv n ψ, conjSymSectorEquiv n φ⟫_ℂ = ⟪φ, ψ⟫_ℂ :=
  inner_conjLIE (conjSymSectorEquiv n) ψ φ

/-- Inner-product reversal of `(conjSymSectorEquiv n).symm`. -/
theorem inner_conjSymSectorEquiv_symm (n : ℕ) (ψ φ : SymSector (ConjHilbert H) n) :
    ⟪(conjSymSectorEquiv n).symm ψ, (conjSymSectorEquiv n).symm φ⟫_ℂ = ⟪φ, ψ⟫_ℂ :=
  inner_conjLIE (conjSymSectorEquiv n).symm ψ φ
end ConjMaps

/-! ### 3. Holomorphic Segal–Bargmann Space `SegalBargmann H` -/

/-- The holomorphic Segal–Bargmann Hilbert space $\mathcal{H}(H)$ over a complex inner product
space $H$, realized via evaluation against coherent vectors in $\mathcal{F}_s(\overline{H})$. -/
@[ext]
structure SegalBargmann (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type u where
  /-- Construct an element of `SegalBargmann H` from its vector in `SymFock (ConjHilbert H)`. -/
  ofSymFock ::
  /-- Underlying Fock vector in `SymFock (ConjHilbert H)`. -/
  toSymFock : SymFock (ConjHilbert H)

namespace SegalBargmann
section HilbertAndRKHS
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
@[simp] theorem toSymFock_ofSymFock (Φ : SymFock (ConjHilbert H)) :
    (ofSymFock Φ).toSymFock = Φ := rfl

@[simp] theorem ofSymFock_toSymFock (f : SegalBargmann H) : ofSymFock f.toSymFock = f := rfl

/-- Additive commutative group structure on `SegalBargmann H`. -/
instance instAddCommGroup : AddCommGroup (SegalBargmann H) where
  add f g := ⟨f.toSymFock + g.toSymFock⟩; zero := ⟨0⟩; neg f := ⟨-f.toSymFock⟩
  sub f g := ⟨f.toSymFock - g.toSymFock⟩; nsmul n f := ⟨n • f.toSymFock⟩
  zsmul z f := ⟨z • f.toSymFock⟩
  add_assoc _ _ _ := SegalBargmann.ext (add_assoc _ _ _)
  zero_add _ := SegalBargmann.ext (zero_add _); add_zero _ := SegalBargmann.ext (add_zero _)
  neg_add_cancel _ := SegalBargmann.ext (neg_add_cancel _)
  add_comm _ _ := SegalBargmann.ext (add_comm _ _)
  sub_eq_add_neg _ _ := SegalBargmann.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := SegalBargmann.ext (zero_nsmul _)
  nsmul_succ _ _ := SegalBargmann.ext (succ_nsmul _ _)
  zsmul_zero' _ := SegalBargmann.ext (zero_zsmul _)
  zsmul_succ' _ _ := SegalBargmann.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := SegalBargmann.ext (SubNegMonoid.zsmul_neg' _ _)

/-- Normed additive commutative group structure on `SegalBargmann H`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (SegalBargmann H) :=
  NormedAddCommGroup.induced (SegalBargmann H) (SymFock (ConjHilbert H))
    (AddMonoidHom.mk' toSymFock fun _ _ ↦ rfl) fun _ _ ↦ SegalBargmann.ext

/-- Unconditional completeness of `SegalBargmann H` (inherited from `SymFock (ConjHilbert H)`). -/
instance instCompleteSpace : CompleteSpace (SegalBargmann H) :=
  (completeSpace_congr (UniformEquiv.mk ⟨toSymFock, ofSymFock, fun _ ↦ rfl, fun _ ↦ rfl⟩
    uniformContinuous_comap (uniformContinuous_comap' uniformContinuous_id)).isUniformEmbedding).mpr
    inferInstance

/-- Complex module structure on `SegalBargmann H`. -/
instance instModuleComplex : Module ℂ (SegalBargmann H) where
  smul c f := ⟨c • f.toSymFock⟩; one_smul _ := SegalBargmann.ext (one_smul _ _)
  mul_smul _ _ _ := SegalBargmann.ext (mul_smul _ _ _)
  smul_zero _ := SegalBargmann.ext (smul_zero _)
  smul_add _ _ _ := SegalBargmann.ext (smul_add _ _ _)
  add_smul _ _ _ := SegalBargmann.ext (add_smul _ _ _)
  zero_smul _ := SegalBargmann.ext (zero_smul _ _)

/-- Complex normed space structure on `SegalBargmann H`. -/
instance instNormedSpaceComplex : NormedSpace ℂ (SegalBargmann H) where
  norm_smul_le c f := norm_smul_le c f.toSymFock

/-- Complex inner product on `SegalBargmann H`. -/
instance instInnerComplex : Inner ℂ (SegalBargmann H) := ⟨fun f g ↦ ⟪f.toSymFock, g.toSymFock⟫_ℂ⟩

/-- Complex Hilbert space structure on `SegalBargmann H`. -/
instance instInnerProductSpaceComplex : InnerProductSpace ℂ (SegalBargmann H) where
  norm_sq_eq_re_inner f := norm_sq_eq_re_inner (𝕜 := ℂ) f.toSymFock
  conj_inner_symm f g := inner_conj_symm f.toSymFock g.toSymFock
  add_left f g h := inner_add_left f.toSymFock g.toSymFock h.toSymFock
  smul_left f g c := inner_smul_left f.toSymFock g.toSymFock c

/-- Canonical unitary equivalence $\mathcal{H}(H) \simeq_{\ell i} \mathcal{F}_s(\overline{H})$. -/
def toSymFockLIE : SegalBargmann H ≃ₗᵢ[ℂ] SymFock (ConjHilbert H) :=
  { toFun := toSymFock, invFun := ofSymFock, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    norm_map' := fun _ ↦ rfl }

/-- Unfolding lemma for `toSymFockLIE`. -/
theorem toSymFockLIE_def (f : SegalBargmann H) : toSymFockLIE f = f.toSymFock := rfl

/-- Unfolding lemma for `toSymFockLIE.symm`. -/
theorem toSymFockLIE_symm_def (Φ : SymFock (ConjHilbert H)) :
    toSymFockLIE.symm Φ = ofSymFock Φ := rfl

@[simp] theorem toSymFockLIE_ofSymFock (Φ : SymFock (ConjHilbert H)) :
    toSymFockLIE (ofSymFock Φ) = Φ := rfl

@[simp] theorem toSymFock_toSymFockLIE_symm (Φ : SymFock (ConjHilbert H)) :
    (toSymFockLIE.symm Φ).toSymFock = Φ := rfl

/-- Every Segal–Bargmann space `SegalBargmann H` is nontrivial (`K_0 ≠ 0`). -/
instance instNontrivial : Nontrivial (SegalBargmann H) :=
  ⟨⟨ofSymFock vacuum, 0, fun h ↦ vacuum_ne_zero (congrArg toSymFock h)⟩⟩

/-- Reproducing kernel Hilbert space structure on `SegalBargmann H` via evaluation against
exponential vectors `f z = ⟪expVec (toConj z), f.toSymFock⟫_ℂ`. -/
instance instRKHS : RKHS ℂ (SegalBargmann H) H ℂ where
  coeCLM := ContinuousLinearMap.pi fun z : H ↦
    (innerSL ℂ (expVec (toConj z))).comp toSymFockLIE.toLinearIsometry.toContinuousLinearMap
  coeCLM_injective := (injective_iff_map_eq_zero _).mpr fun f hf ↦ toSymFockLIE.injective <| by
    rw [map_zero]; refine eq_zero_of_forall_inner_expVec_eq_zero fun w ↦ ?_
    have hz : ⟪expVec (toConj (toConj.symm w)), toSymFockLIE f⟫_ℂ = 0 := congrFun hf (toConj.symm w)
    rw [toConj.apply_symm_apply] at hz
    simpa only [map_zero] using (inner_conj_symm (toSymFockLIE f) (expVec w)).symm.trans
      (congrArg conj hz)

/-- Pointwise evaluation of `f : SegalBargmann H` at `z : H` as a coherent-vector inner product. -/
theorem apply_eq_inner_expVec (f : SegalBargmann H) (z : H) :
    f z = ⟪expVec (toConj z), toSymFockLIE f⟫_ℂ := rfl

/-! ### 4. Reproducing Kernel and Normalized Reproducing Kernel API -/

/-- Explicit Fock-space formula for the Segal–Bargmann reproducing kernel `RKHS.scalarKer`. -/
theorem scalarKer_eq (w : H) :
    RKHS.scalarKer (SegalBargmann H) w = toSymFockLIE.symm (expVec (toConj w)) :=
  ext_inner_right ℂ fun f ↦ by
    rw [RKHS.inner_scalarKer_left, apply_eq_inner_expVec,
      ← toSymFockLIE.inner_map_map (toSymFockLIE.symm (expVec (toConj w))) f,
      LinearIsometryEquiv.apply_symm_apply]

@[simp, grind =] theorem toSymFockLIE_scalarKer (w : H) :
    toSymFockLIE (RKHS.scalarKer (SegalBargmann H) w) = expVec (toConj w) := by
  rw [scalarKer_eq, LinearIsometryEquiv.apply_symm_apply]

@[simp] theorem kernel_apply_eq (z w : H) (c : ℂ) :
    RKHS.kernel (SegalBargmann H) z w c = c * Complex.exp ⟪w, z⟫_ℂ := by
  have h1 : RKHS.kernel (SegalBargmann H) z w 1 = Complex.exp ⟪w, z⟫_ℂ := by
    rw [← RKHS.scalarKer_apply, apply_eq_inner_expVec, toSymFockLIE_scalarKer, inner_expVec,
      inner_toConj]
  conv_lhs => rw [← mul_one c, ← smul_eq_mul]
  rw [map_smul, h1, smul_eq_mul]

@[simp high, grind =] theorem scalarKer_apply_eq (w z : H) :
    RKHS.scalarKer (SegalBargmann H) w z = Complex.exp ⟪w, z⟫_ℂ := by
  rw [apply_eq_inner_expVec, toSymFockLIE_scalarKer, inner_expVec, inner_toConj]

@[simp high, grind =] theorem inner_scalarKer_scalarKer (z w : H) :
    ⟪RKHS.scalarKer (SegalBargmann H) z, RKHS.scalarKer (SegalBargmann H) w⟫_ℂ =
      Complex.exp ⟪w, z⟫_ℂ := by rw [RKHS.inner_scalarKer_left, scalarKer_apply_eq]

@[simp, grind =] theorem norm_scalarKer (w : H) :
    ‖RKHS.scalarKer (SegalBargmann H) w‖ = Real.exp (‖w‖ ^ 2 / 2) := by
  rw [scalarKer_eq, LinearIsometryEquiv.norm_map, norm_expVec, toConj.norm_map]

/-- Squared Hilbert norm `‖RKHS.scalarKer (SegalBargmann H) w‖ ^ 2 = Real.exp (‖w‖ ^ 2)`. -/
theorem norm_sq_scalarKer (w : H) :
    ‖RKHS.scalarKer (SegalBargmann H) w‖ ^ 2 = Real.exp (‖w‖ ^ 2) := by
  rw [scalarKer_eq, LinearIsometryEquiv.norm_map, norm_sq_expVec, toConj.norm_map]

@[simp] theorem scalarKer_ne_zero (w : H) : RKHS.scalarKer (SegalBargmann H) w ≠ 0 := fun h ↦
  expVec_ne_zero (toConj w) (by simpa [scalarKer_eq] using congrArg toSymFockLIE h)

/-- Pointwise evaluation `RKHS.scalarKer (SegalBargmann H) 0 z = 1` of the kernel at `0`. -/
theorem scalarKer_zero_apply (z : H) : RKHS.scalarKer (SegalBargmann H) 0 z = 1 := by
  rw [scalarKer_apply_eq, inner_zero_left, Complex.exp_zero]

@[simp high] theorem norm_scalarKer_zero : ‖RKHS.scalarKer (SegalBargmann H) (0 : H)‖ = 1 := by
  rw [norm_scalarKer, norm_zero, sq, zero_mul, zero_div, Real.exp_zero]

/-- The complex linear span of `{RKHS.scalarKer (SegalBargmann H) w | w ∈ H}` is norm-dense. -/
theorem dense_span_range_scalarKer :
    Dense (Submodule.span ℂ (Set.range (RKHS.scalarKer (SegalBargmann H))) :
      Set (SegalBargmann H)) := by
  have hrange : Set.range (RKHS.scalarKer (SegalBargmann H)) =
      toSymFockLIE.symm.toLinearEquiv.toLinearMap '' Set.range (expVec (H := ConjHilbert H)) := by
    ext f; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and, scalarKer_eq]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨toConj w, hw⟩,
      fun ⟨u, hu⟩ ↦ ⟨toConj.symm u, by rw [toConj.apply_symm_apply]; exact hu⟩⟩
  have hcoe : (Submodule.span ℂ (Set.range (RKHS.scalarKer (SegalBargmann H))) :
      Set (SegalBargmann H)) = toSymFockLIE.symm ''
        (Submodule.span ℂ (Set.range (expVec (H := ConjHilbert H))) : Set _) := by
    rw [hrange, ← Submodule.map_span]; ext x; exact Submodule.mem_map
  rw [hcoe]; exact toSymFockLIE.symm.surjective.denseRange.dense_image
    toSymFockLIE.symm.continuous dense_span_range_expVec

/-- Elements of `SegalBargmann H` are determined by inner products with `scalarKer` on the left. -/
theorem eq_of_forall_inner_scalarKer_left {f g : SegalBargmann H}
    (h : ∀ w : H,
      ⟪RKHS.scalarKer (SegalBargmann H) w, f⟫_ℂ = ⟪RKHS.scalarKer (SegalBargmann H) w, g⟫_ℂ) :
    f = g := RKHS.ext fun w ↦ by simpa only [RKHS.inner_scalarKer_left] using h w

/-- Elements of `SegalBargmann H` are determined by inner products with `scalarKer` on the right. -/
theorem eq_of_forall_inner_scalarKer_right {f g : SegalBargmann H}
    (h : ∀ w : H,
      ⟪f, RKHS.scalarKer (SegalBargmann H) w⟫_ℂ = ⟪g, RKHS.scalarKer (SegalBargmann H) w⟫_ℂ) :
    f = g := eq_of_forall_inner_scalarKer_left fun w ↦ by
  simpa only [inner_conj_symm] using congrArg conj (h w)

/-- Continuous semilinear maps out of `SegalBargmann H` agree iff they agree on `scalarKer`. -/
theorem hom_ext_scalarKer {𝕜₂ M : Type*} [Semiring 𝕜₂] {σ : ℂ →+* 𝕜₂}
    [AddCommMonoid M] [Module 𝕜₂ M] [TopologicalSpace M] [T2Space M]
    {F G : SegalBargmann H →SL[σ] M}
    (h : ∀ w : H, F (RKHS.scalarKer (SegalBargmann H) w) =
      G (RKHS.scalarKer (SegalBargmann H) w)) : F = G :=
  ContinuousLinearMap.ext fun x ↦ Set.EqOn.closure
    (fun _ hx ↦ Submodule.span_induction (by rintro _ ⟨w, rfl⟩; exact h w) (by simp)
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hx)
    F.continuous G.continuous (dense_span_range_scalarKer x)

/-- Scalar-multiple formula for the normalized reproducing kernel `RKHS.normKerFun`. -/
theorem normKerFun_eq_smul_scalarKer (w : H) :
    RKHS.normKerFun (SegalBargmann H) w =
      ((Real.exp (-(‖w‖ ^ 2 / 2)) : ℝ) : ℂ) • RKHS.scalarKer (SegalBargmann H) w := by
  rw [RKHS.normKerFun_eq_smul, norm_scalarKer, Real.exp_neg]; simp

@[simp high] theorem norm_normKerFun_eq_one (w : H) : ‖RKHS.normKerFun (SegalBargmann H) w‖ = 1 :=
  RKHS.norm_normKerFun (scalarKer_ne_zero w)

@[simp] theorem normKerFun_ne_zero (w : H) : RKHS.normKerFun (SegalBargmann H) w ≠ 0 := fun h ↦ by
  have hn := norm_normKerFun_eq_one w; rw [h, norm_zero] at hn; norm_num at hn

@[simp, grind =] theorem normKerFun_apply_eq (w z : H) :
    RKHS.normKerFun (SegalBargmann H) w z =
      Complex.exp (⟪w, z⟫_ℂ - ((‖w‖ ^ 2 : ℝ) : ℂ) / 2) := by
  rw [normKerFun_eq_smul_scalarKer, RKHS.coe_smul, Pi.smul_apply, scalarKer_apply_eq, smul_eq_mul,
    Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring

@[simp] theorem normKerFun_zero :
    RKHS.normKerFun (SegalBargmann H) (0 : H) = RKHS.scalarKer (SegalBargmann H) 0 := by
  rw [normKerFun_eq_smul_scalarKer]; simp

/-- Inner product of two normalized Segal–Bargmann kernels. -/
theorem inner_normKerFun_normKerFun (z w : H) :
    ⟪RKHS.normKerFun (SegalBargmann H) z, RKHS.normKerFun (SegalBargmann H) w⟫_ℂ =
      Complex.exp (⟪w, z⟫_ℂ - ((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) / 2) := by
  rw [normKerFun_eq_smul_scalarKer z, normKerFun_eq_smul_scalarKer w, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, inner_scalarKer_scalarKer, Complex.ofReal_exp,
    Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring

/-! ### 5. Symmetric-Tensor Power Series Isomorphism and Entireness -/

/-- The $j$-th symmetric-tensor Taylor coefficient $a_j \in H^{\vee j}$ of $f$. -/
def coeff (f : SegalBargmann H) (j : ℕ) : SymSector H j :=
  (((Real.sqrt (j.factorial : ℝ))⁻¹ : ℝ) : ℂ) • (conjSymSectorEquiv j).symm (toSymFockLIE f j)

/-- Unfolding lemma for `SegalBargmann.coeff`. -/
theorem coeff_def (f : SegalBargmann H) (j : ℕ) :
    coeff f j = (((Real.sqrt (j.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
      (conjSymSectorEquiv j).symm (toSymFockLIE f j) := rfl

/-- Pointwise symmetric-tensor power-series expansion of `f : SegalBargmann H`. -/
theorem hasSum_coeff_eval (f : SegalBargmann H) (z : H) :
    HasSum (fun j : ℕ ↦ ⟪coeff f j, symPow j z⟫_ℂ) (f z) := by
  have hs := (lp.summable_inner (𝕜 := ℂ) (expVec (toConj z)) (toSymFockLIE f)).hasSum
  rw [← lp.inner_eq_tsum, ← apply_eq_inner_expVec] at hs
  exact hs.congr_fun fun j ↦ by
    rw [expVec_apply, coeff_def, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
      ← conjSymSectorEquiv_symPow, ← (conjSymSectorEquiv j).apply_symm_apply (toSymFockLIE f j),
      inner_conjSymSectorEquiv, LinearIsometryEquiv.symm_apply_apply]

/-- Parseval factorial norm identity `‖f‖ ^ 2 = ∑' j, j! * ‖coeff f j‖ ^ 2`. -/
theorem hasSum_factorial_norm_sq_coeff (f : SegalBargmann H) :
    HasSum (fun j : ℕ ↦ (j.factorial : ℝ) * ‖coeff f j‖ ^ 2) (‖f‖ ^ 2) := by
  have hmem := (lp.memℓp (toSymFockLIE f)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hnorm := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (toSymFockLIE f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hmem hnorm
  have hs := hmem.hasSum; rw [← hnorm] at hs; refine hs.congr_fun fun j ↦ ?_
  have hpos : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr j.factorial_pos
  rw [coeff_def, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), LinearIsometryEquiv.norm_map,
    mul_pow, inv_pow, Real.sq_sqrt hpos.le, mul_inv_cancel_left₀ hpos.ne']

/-- Summability of `j ↦ j! * ‖coeff f j‖ ^ 2` for every `f : SegalBargmann H`. -/
theorem summable_factorial_norm_sq_coeff (f : SegalBargmann H) :
    Summable fun j : ℕ ↦ (j.factorial : ℝ) * ‖coeff f j‖ ^ 2 :=
  (hasSum_factorial_norm_sq_coeff f).summable

/-- Construct the element of `SegalBargmann H` with prescribed symmetric-tensor coefficients. -/
def ofPowerSeries (a : ∀ j : ℕ, SymSector H j)
    (ha : Summable fun j : ℕ ↦ (j.factorial : ℝ) * ‖a j‖ ^ 2) : SegalBargmann H :=
  toSymFockLIE.symm (mkFockVec
    (fun j ↦ ((Real.sqrt (j.factorial : ℝ) : ℝ) : ℂ) • conjSymSectorEquiv j (a j))
    (ha.congr fun j ↦ by
      have hpos : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr j.factorial_pos
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        LinearIsometryEquiv.norm_map, mul_pow, Real.sq_sqrt hpos.le]))

/-- Unfolding lemma for `SegalBargmann.ofPowerSeries`. -/
theorem ofPowerSeries_def (a : ∀ j : ℕ, SymSector H j)
    (ha : Summable fun j : ℕ ↦ (j.factorial : ℝ) * ‖a j‖ ^ 2) :
    (toSymFockLIE (ofPowerSeries a ha)) = mkFockVec
      (fun j ↦ ((Real.sqrt (j.factorial : ℝ) : ℝ) : ℂ) • conjSymSectorEquiv j (a j))
      (ha.congr fun j ↦ by
        have hpos : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr j.factorial_pos
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          LinearIsometryEquiv.norm_map, mul_pow, Real.sq_sqrt hpos.le]) :=
  toSymFockLIE.apply_symm_apply _

@[simp, grind =] theorem coeff_ofPowerSeries (a : ∀ j : ℕ, SymSector H j)
    (ha : Summable fun j : ℕ ↦ (j.factorial : ℝ) * ‖a j‖ ^ 2) (j : ℕ) :
    coeff (ofPowerSeries a ha) j = a j := by
  have hne : ((Real.sqrt (j.factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr j.factorial_pos)).ne'
  rw [coeff_def, ofPowerSeries_def, mkFockVec_apply, map_smulₛₗ, Complex.conj_ofReal,
    LinearIsometryEquiv.symm_apply_apply, smul_smul]; push_cast; rw [inv_mul_cancel₀ hne, one_smul]

@[simp, grind =] theorem ofPowerSeries_coeff (f : SegalBargmann H) :
    ofPowerSeries (coeff f) (summable_factorial_norm_sq_coeff f) = f := by
  apply toSymFockLIE.injective; rw [ofPowerSeries_def]; refine lp.ext (funext fun j ↦ ?_)
  have hne : ((Real.sqrt (j.factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr j.factorial_pos)).ne'
  rw [mkFockVec_apply, coeff_def, map_smulₛₗ, Complex.conj_ofReal,
    LinearIsometryEquiv.apply_symm_apply, smul_smul]; push_cast; rw [mul_inv_cancel₀ hne, one_smul]

/-- Pointwise series evaluation of `ofPowerSeries a ha`. -/
theorem hasSum_ofPowerSeries_eval (a : ∀ j : ℕ, SymSector H j)
    (ha : Summable fun j : ℕ ↦ (j.factorial : ℝ) * ‖a j‖ ^ 2) (z : H) :
    HasSum (fun j : ℕ ↦ ⟪a j, symPow j z⟫_ℂ) (ofPowerSeries a ha z) := by
  simpa only [coeff_ofPowerSeries] using hasSum_coeff_eval (ofPowerSeries a ha) z

/-- Factorial norm-squared `HasSum` identity for `ofPowerSeries a ha`. -/
theorem hasSum_factorial_norm_sq_ofPowerSeries (a : ∀ j : ℕ, SymSector H j)
    (ha : Summable fun j : ℕ ↦ (j.factorial : ℝ) * ‖a j‖ ^ 2) :
    HasSum (fun j : ℕ ↦ (j.factorial : ℝ) * ‖a j‖ ^ 2) (‖ofPowerSeries a ha‖ ^ 2) := by
  simpa only [coeff_ofPowerSeries] using hasSum_factorial_norm_sq_coeff (ofPowerSeries a ha)

/-- Squared Hilbert norm `‖ofPowerSeries a ha‖ ^ 2 = ∑' j, j! * ‖a j‖ ^ 2`. -/
theorem norm_sq_ofPowerSeries (a : ∀ j : ℕ, SymSector H j)
    (ha : Summable fun j : ℕ ↦ (j.factorial : ℝ) * ‖a j‖ ^ 2) :
    ‖ofPowerSeries a ha‖ ^ 2 = ∑' j : ℕ, (j.factorial : ℝ) * ‖a j‖ ^ 2 :=
  (hasSum_factorial_norm_sq_ofPowerSeries a ha).tsum_eq.symm

private theorem eq_zero_of_hasSum_real_pow {c : ℕ → ℂ} (hc_sum : Summable fun k : ℕ ↦ ‖c k‖)
    (hsum : ∀ t : ℝ, HasSum (fun k : ℕ ↦ c k * (t : ℂ) ^ k) 0) (m : ℕ) : c m = 0 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have htsum : ∀ t : ℝ, t ≠ 0 → ∑' j : ℕ, c (j + m) * (t : ℂ) ^ j = 0 := fun t ht ↦ by
      have hsplit := (hasSum_nat_add_iff' m).mpr (hsum t)
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul],
        sub_zero] at hsplit
      have hpow_ne : ((t : ℂ) ^ m) ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr ht)
      have hmul := hsplit.mul_right (((t : ℂ) ^ m)⁻¹); rw [zero_mul] at hmul
      exact (hmul.congr_fun fun j ↦ by
        rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hpow_ne, mul_one]).tsum_eq
    have htail_sum : Summable (fun j : ℕ ↦ ‖c (j + 1 + m)‖) :=
      ((summable_nat_add_iff (m + 1)).mpr hc_sum).congr fun j ↦ congrArg (‖c ·‖) (by omega)
    let C : ℝ := ∑' j : ℕ, ‖c (j + 1 + m)‖
    have hle : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖c m‖ ≤ t * C := fun t ht0 ht1 ↦ by
      have h0 := htsum t ht0.ne'; have hsum_j : Summable (fun j : ℕ ↦ c (j + m) * (t : ℂ) ^ j) :=
        Summable.of_norm_bounded ((summable_nat_add_iff m).mpr hc_sum) fun j ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0.le ht1)
      rw [hsum_j.tsum_eq_zero_add] at h0; simp only [Nat.zero_add, pow_zero, mul_one] at h0
      have hbound : ∀ j : ℕ, ‖c (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ ≤ t * ‖c (j + 1 + m)‖ := fun j ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le, pow_succ',
          mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0.le ht1)) ht0.le
      have hshift := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound (htail_sum.mul_left t)
      calc ‖c m‖ = ‖∑' j : ℕ, c (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ := by
            rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
        _ ≤ ∑' j : ℕ, ‖c (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ := norm_tsum_le_tsum_norm hshift
        _ ≤ ∑' j : ℕ, t * ‖c (j + 1 + m)‖ := Summable.tsum_le_tsum hbound hshift
            (htail_sum.mul_left t)
        _ = t * C := tsum_mul_left
    have htend : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) * C) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).mul_const C
    exact norm_le_zero_iff.mp <| le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦
      hle (((k : ℝ) + 1)⁻¹) (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]))

/-- Uniqueness of symmetric-tensor power-series coefficients from pointwise evaluations. -/
theorem eq_coeff_of_hasSum_eval {f : SegalBargmann H} {a : ∀ j : ℕ, SymSector H j}
    (h : ∀ z : H, HasSum (fun j : ℕ ↦ ⟪a j, symPow j z⟫_ℂ) (f z)) : a = coeff f := by
  funext j; rw [← sub_eq_zero]; refine eq_of_inner_symPow_right fun w ↦ ?_; rw [inner_zero_left]
  let c : ℕ → ℂ := fun k ↦ ⟪a k - coeff f k, symPow k w⟫_ℂ
  have hzero : ∀ z : H, HasSum (fun k : ℕ ↦ ⟪a k - coeff f k, symPow k z⟫_ℂ) 0 := fun z ↦ by
    simpa only [inner_sub_left, sub_self] using (h z).sub (hasSum_coeff_eval f z)
  have hsum : ∀ t : ℝ, HasSum (fun k : ℕ ↦ c k * (t : ℂ) ^ k) 0 := fun t ↦
    (hzero ((t : ℂ) • w)).congr_fun fun k ↦ by rw [symPow_smul, inner_smul_right, mul_comm]
  have hc_sum : Summable fun k : ℕ ↦ ‖c k‖ := by
    have hlim : Tendsto (fun k : ℕ ↦ ‖c k * ((2 : ℝ) : ℂ) ^ k‖) atTop (𝓝 0) :=
      tendsto_norm_zero.comp (hsum 2).summable.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    refine (summable_nat_add_iff N).mp ?_
    have hgeom : Summable fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + N) :=
      (summable_nat_add_iff N).mpr (summable_geometric_of_lt_one (by positivity) (by norm_num))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
    have hk := hN (k + N) (Nat.le_add_left N k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg zero_le_two] at hk
    rw [inv_pow, ← one_div]; exact (le_div_iff₀ (by positivity)).mpr hk.le
  exact eq_zero_of_hasSum_real_pow hc_sum hsum j

/-- **Entireness**: every `f : SegalBargmann H` is Fréchet complex-differentiable on `H`. -/
theorem differentiable (f : SegalBargmann H) : Differentiable ℂ (f : H → ℂ) := by
  intro z₀
  let R : ℝ := ‖z₀‖ + 1; have hR_pos : 0 < R := by dsimp [R]; positivity
  let s : Set H := Metric.ball (0 : H) R; let g : ℕ → H → ℂ := fun j z ↦ ⟪coeff f j, symPow j z⟫_ℂ
  let u : ℕ → ℝ := fun j ↦ (j : ℝ) * R ^ (j - 1) * ‖coeff f j‖; have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hs1 := (summable_nat_add_iff 1).mpr (summable_factorial_norm_sq_coeff f)
    have hs2 := (NormedSpace.expSeries_div_hasSum_exp (2 * R ^ 2)).summable
    refine Summable.of_nonneg_of_le (fun k ↦ by dsimp [u]; positivity) (fun k ↦ ?_) (hs1.add hs2)
    dsimp only [u]; simp only [Nat.add_sub_cancel]
    have hfac_pos : (0 : ℝ) < (k + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hsqrt_pos : 0 < Real.sqrt ((k + 1).factorial : ℝ) := Real.sqrt_pos.mpr hfac_pos
    let x : ℝ := Real.sqrt ((k + 1).factorial : ℝ) * ‖coeff f (k + 1)‖
    let y : ℝ := ((k + 1 : ℕ) : ℝ) * R ^ k / Real.sqrt ((k + 1).factorial : ℝ)
    have hxy_eq : ((k + 1 : ℕ) : ℝ) * R ^ k * ‖coeff f (k + 1)‖ = x * y := by
      dsimp [x, y]; field_simp [hsqrt_pos.ne']
    have hxy_le : x * y ≤ x ^ 2 + y ^ 2 := by
      nlinarith [sq_nonneg (x - y), (by positivity : 0 ≤ x), (by positivity : 0 ≤ y)]
    have hx_sq : x ^ 2 = ((k + 1).factorial : ℝ) * ‖coeff f (k + 1)‖ ^ 2 := by
      dsimp [x]; rw [mul_pow, Real.sq_sqrt hfac_pos.le]
    have hy_sq : y ^ 2 ≤ (2 * R ^ 2) ^ k / (k.factorial : ℝ) := by
      have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hk_pow : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast Nat.lt_two_pow_self (n := k)
      dsimp [y]
      rw [div_pow, mul_pow, Real.sq_sqrt hfac_pos.le, Nat.factorial_succ, Nat.cast_mul, ← pow_mul,
        mul_comm k 2, pow_mul, sq ((k + 1 : ℕ) : ℝ), mul_assoc, mul_div_mul_left _ _ hk_pos.ne',
        mul_pow]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk_pow (by positivity)) (Nat.cast_nonneg _)
    linarith
  have hg_diff : ∀ j z, z ∈ s → HasFDerivAt (g j) (fderiv ℂ (g j) z) z := fun j z _ ↦
    (differentiable_inner_symPow j (coeff f j) z).hasFDerivAt
  have hg'_le : ∀ j z, z ∈ s → ‖fderiv ℂ (g j) z‖ ≤ u j := fun j z hz ↦
    (norm_fderiv_inner_symPow_le j (coeff f j) z).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z)
        (le_of_lt (by simpa [s] using hz)) _) (Nat.cast_nonneg j)) (norm_nonneg _)
  have hdf := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : H) R).isPreconnected hg_diff hg'_le (Metric.mem_ball_self hR_pos)
    (hasSum_coeff_eval f 0).summable (by simp [s, R] : z₀ ∈ s)
  rw [show (fun y : H ↦ ∑' j : ℕ, g j y) = (f : H → ℂ) from
    funext fun y ↦ (hasSum_coeff_eval f y).tsum_eq] at hdf
  exact hdf.differentiableAt

/-! ### 6. Homogeneous Sector Inclusions, Linear Coordinates, and Sanity Witnesses -/

/-- Isometric embedding of $\overline{H}^{\vee n}$ into $\mathcal{H}(H)$. -/
def sectorIncl (n : ℕ) : SymSector (ConjHilbert H) n →ₗᵢ[ℂ] SegalBargmann H :=
  toSymFockLIE.symm.toLinearIsometry.comp (PaperLib.SymmetricFock.sectorIncl n)

/-- Unfolding lemma for `SegalBargmann.sectorIncl`. -/
theorem sectorIncl_def (n : ℕ) :
    sectorIncl (H := H) n =
      toSymFockLIE.symm.toLinearIsometry.comp (PaperLib.SymmetricFock.sectorIncl n) := rfl

@[simp, grind =] theorem toSymFockLIE_sectorIncl (n : ℕ) (ψ : SymSector (ConjHilbert H) n) :
    toSymFockLIE (sectorIncl n ψ) = PaperLib.SymmetricFock.sectorIncl n ψ :=
  toSymFockLIE.apply_symm_apply _

/-- Degree-$1$ linear coordinate $\ell_w \in \mathcal{H}(H)$ ($z \mapsto \langle w, z \rangle$). -/
def linearCoord (w : H) : SegalBargmann H :=
  toSymFockLIE.symm (PaperLib.SymmetricFock.sectorIncl 1 (symPow 1 (toConj w)))

/-- Unfolding lemma for `SegalBargmann.linearCoord`. -/
theorem linearCoord_def (w : H) :
    linearCoord w =
      toSymFockLIE.symm (PaperLib.SymmetricFock.sectorIncl 1 (symPow 1 (toConj w))) := rfl

@[simp, grind =] theorem linearCoord_apply (w z : H) : linearCoord w z = ⟪w, z⟫_ℂ := by
  rw [apply_eq_inner_expVec, linearCoord_def, LinearIsometryEquiv.apply_symm_apply,
    inner_sectorIncl_right, expVec_apply, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, inv_one,
    Complex.ofReal_one, one_smul, inner_symPow, pow_one, inner_toConj]

@[simp, grind =] theorem norm_linearCoord (w : H) : ‖linearCoord w‖ = ‖w‖ := by
  rw [linearCoord_def, LinearIsometryEquiv.norm_map, norm_sectorIncl, norm_symPow, pow_one,
    toConj.norm_map]

@[simp, grind =]
theorem inner_linearCoord (u w : H) : ⟪linearCoord u, linearCoord w⟫_ℂ = ⟪w, u⟫_ℂ := by
  rw [linearCoord_def, linearCoord_def, LinearIsometryEquiv.inner_map_map, inner_sectorIncl_left,
    sectorIncl_apply_same, inner_symPow, pow_one, inner_toConj]
end HilbertAndRKHS
section ConcreteWitnesses
/-- Concrete non-vacuity check on `H = ℂ`: `scalarKer (SegalBargmann ℂ) 1 1 = Complex.exp 1`. -/
theorem scalarKer_complex_one_one :
    RKHS.scalarKer (SegalBargmann ℂ) (1 : ℂ) (1 : ℂ) = Complex.exp 1 := by
  rw [scalarKer_apply_eq]; simp

/-- Concrete non-vacuity check on `H = ℂ`: `linearCoord 1 ≠ scalarKer (SegalBargmann ℂ) 0`. -/
theorem linearCoord_one_ne_scalarKer_zero :
    linearCoord (1 : ℂ) ≠ RKHS.scalarKer (SegalBargmann ℂ) (0 : ℂ) := fun h ↦ by
  have h0 := DFunLike.congr_fun h (0 : ℂ); simp at h0
end ConcreteWitnesses
end SegalBargmann
end SymmetricFock
end

