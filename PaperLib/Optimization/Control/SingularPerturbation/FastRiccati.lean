/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.SingularPerturbation.FastPropagator

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.OperatorRiccati
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Global `ε`-Differential Riccati Solutions and `O(ε)` Frozen-Time Closeness

This module establishes global existence, semidefiniteness, and uniform `O(ε)` closeness of the
stabilizing (`P_a(·, ε) ≥ 0`) and anti-stabilizing (`P_b(·, ε) ≤ 0`) solutions to the singularly
perturbed differential Riccati equation on `[0, 1]`:

1. **Global `ε`-DRE solutions `P_b ≤ 0` and `P_a ≥ 0`**:
   - Forward global existence and negative semidefiniteness of `P_b(·, ε)` on `[0, 1]` for every
     `ε > 0` from `P_b(0) = P₀` (`-P₀ ≥ 0`) via Hilbert-space operator Riccati equations
     (`Matrix.exists_negSemidef_epsRiccati_Icc`).
   - Time-reversed backward global existence and positive semidefiniteness of `P_a(·, ε)` on
     `[0, 1]` for every `ε > 0` from `P_a(1) = P_T` (`P_T ≥ 0`)
     (`Matrix.exists_posSemidef_epsRiccati_Icc`).
2. **Uniform `O(ε)` closeness to frozen-time CARE branches**:
   - Variation-of-constants integral representation along the fast closed-loop propagator and
     intermediate-value quadratic bootstrap proving `‖P_b(τ, ε) - P_{b,0}(τ)‖ ≤ C * ε` and
     `‖P_a(τ, ε) - P_{a,0}(τ)‖ ≤ C * ε` uniformly on `[0, 1]` for `0 < ε ≤ ε₀`
     (`Matrix.norm_epsRiccati_negSemidef_sub_le`, `Matrix.norm_epsRiccati_posSemidef_sub_le`).

## Main declarations

- `Matrix.exists_negSemidef_epsRiccati_Icc`, `Matrix.exists_posSemidef_epsRiccati_Icc`.
- `Matrix.norm_epsRiccati_negSemidef_sub_le`, `Matrix.norm_epsRiccati_posSemidef_sub_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Operator MatrixOrder

namespace Matrix

section GlobalEpsRiccati

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

private def matToEuclidCLM {p : Type*} [Fintype p] (M : Matrix p p ℝ) :
    EuclideanSpace ℝ p →L[ℝ] EuclideanSpace ℝ p :=
  let _ := Classical.decEq p
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (M *ᵥ x.ofLp)
      map_add' := fun x y ↦ by ext i; simp [mulVec_add]
      map_smul' := fun c x ↦ by ext i; simp [mulVec_smul] }

private lemma matToEuclidCLM_apply {p : Type*} [Fintype p] (M : Matrix p p ℝ)
    (x : EuclideanSpace ℝ p) :
    matToEuclidCLM M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := by
  simp [matToEuclidCLM]

private lemma inner_matToEuclidCLM {p : Type*} [Fintype p] (M : Matrix p p ℝ)
    (x y : EuclideanSpace ℝ p) :
    ⟪matToEuclidCLM M x, y⟫_ℝ = y.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  simp only [PiLp.inner_apply, matToEuclidCLM_apply, RCLike.inner_apply', starRingEnd_apply,
    star_trivial, dotProduct, mulVec, mul_comm]

private lemma adjoint_matToEuclidCLM {p : Type*} [Fintype p] (M : Matrix p p ℝ) :
    (matToEuclidCLM M).adjoint = matToEuclidCLM Mᵀ := by
  ext x : 1
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_matToEuclidCLM, real_inner_comm,
    inner_matToEuclidCLM, dotProduct_mulVec, ← vecMul_transpose, transpose_transpose,
    dotProduct_comm]

private def matToEuclidEquiv [DecidableEq n] :
    Matrix n n ℝ ≃L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := matToEuclidCLM
      map_add' := fun M N ↦ by ext x i; simp [matToEuclidCLM_apply, add_mulVec]
      map_smul' := fun c M ↦ by ext x i; simp [matToEuclidCLM_apply, smul_mulVec]
      invFun := fun T ↦ Matrix.of fun i j ↦
        (T (WithLp.toLp 2 (Pi.single j 1))).ofLp i
      left_inv := fun M ↦ by
        ext i j; simp [matToEuclidCLM_apply, mulVec_single]
      right_inv := fun T ↦ by
        ext x i
        have hx : x = ∑ j : n, x.ofLp j • WithLp.toLp 2 (Pi.single j (1 : ℝ)) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hx, map_sum]
        simp [matToEuclidCLM_apply, mulVec, dotProduct, mul_comm] }

private lemma matToEuclidEquiv_apply [DecidableEq n] (M : Matrix n n ℝ) :
    matToEuclidEquiv M = matToEuclidCLM M := by
  simp [matToEuclidEquiv]

private def euclidCLMToMat [DecidableEq n] :
    (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) →L[ℝ] Matrix n n ℝ :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ Matrix.of fun i j ↦ (T (WithLp.toLp 2 (Pi.single j (1 : ℝ)))).ofLp i
      map_add' := fun T S ↦ by ext i j; simp
      map_smul' := fun c T ↦ by ext i j; simp }
    (Fintype.card n : ℝ)
    fun T ↦ by
      rw [linfty_opNorm_def]
      have hsup : ((Finset.univ : Finset n).sup fun i : n ↦
          ∑ j : n, ‖(T (WithLp.toLp 2 (Pi.single j (1 : ℝ)))).ofLp i‖₊) ≤
          ((Fintype.card n : ℝ) * ‖T‖).toNNReal := by
        refine Finset.sup_le fun i _ ↦ ?_
        rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ (by positivity)]
        calc ∑ j : n, ‖(T (WithLp.toLp 2 (Pi.single j (1 : ℝ)))).ofLp i‖
            ≤ ∑ _j : n, ‖T‖ := Finset.sum_le_sum fun j _ ↦ by
              have h1 : ‖(T (WithLp.toLp 2 (Pi.single j (1 : ℝ)))).ofLp i‖ ≤
                  ‖T (WithLp.toLp 2 (Pi.single j (1 : ℝ)))‖ :=
                PiLp.norm_apply_le _ i
              have h2 : ‖WithLp.toLp 2 (Pi.single j (1 : ℝ) : n → ℝ)‖ ≤ 1 := by
                have hsq : ‖WithLp.toLp 2 (Pi.single j (1 : ℝ) : n → ℝ)‖ ^ 2 ≤ 1 ^ 2 := by
                  rw [EuclideanSpace.norm_sq_eq]
                  simp [Pi.single_apply]
                nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single j (1 : ℝ) : n → ℝ))]
              exact h1.trans ((T.le_opNorm _).trans
                ((mul_le_mul_of_nonneg_left h2 (norm_nonneg T)).trans_eq (mul_one _)))
          _ = (Fintype.card n : ℝ) * ‖T‖ := by simp [Finset.sum_const, nsmul_eq_mul]
      exact (NNReal.coe_le_coe.mpr hsup).trans_eq (Real.coe_toNNReal _ (by positivity))

private lemma euclidCLMToMat_apply [DecidableEq n]
    (T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :
    euclidCLMToMat T = Matrix.of fun i j ↦ (T (WithLp.toLp 2 (Pi.single j (1 : ℝ)))).ofLp i :=
  rfl

private lemma euclidCLMToMat_matToEuclidCLM [DecidableEq n] (M : Matrix n n ℝ) :
    euclidCLMToMat (matToEuclidCLM M) = M := by
  ext i j
  simp [euclidCLMToMat_apply, matToEuclidCLM_apply, mulVec_single]

private lemma posSemidef_iff_nonneg_matToEuclidCLM (M : Matrix n n ℝ) :
    M.PosSemidef ↔ 0 ≤ matToEuclidCLM M := by
  classical
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨fun hM ↦ ⟨?_, fun x ↦ ?_⟩, fun ⟨hsa, hpos⟩ ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_matToEuclidCLM]
    exact congrArg matToEuclidCLM hM.isHermitian.isSymm.eq
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, inner_matToEuclidCLM]
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x.ofLp
  · have hM_herm : M.IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      apply (matToEuclidEquiv (n := n)).injective
      rw [matToEuclidEquiv_apply, matToEuclidEquiv_apply, ← adjoint_matToEuclidCLM, hsa.adjoint_eq]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun v ↦ ?_
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 v
    have hdot : x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) = (matToEuclidCLM M).reApplyInnerSelf x := by
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, inner_matToEuclidCLM]
    simpa only [star_trivial, x, hdot] using hpos x

private lemma continuousOn_matrix_iff_entries {p q : Type*} [Finite p] [Finite q]
    {M : ℝ → Matrix p q ℝ} {S : Set ℝ} :
    ContinuousOn M S ↔ ∀ i : p, ∀ j : q, ContinuousOn (fun t ↦ M t i j) S := by
  let _ := Fintype.ofFinite p
  let _ := Fintype.ofFinite q
  let e : Matrix p q ℝ ≃L[ℝ] (p → q → ℝ) :=
    ({ toFun := fun A i j ↦ A i j
       invFun := fun f ↦ Matrix.of f
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : Matrix p q ℝ ≃ₗ[ℝ] (p → q → ℝ)).toContinuousLinearEquiv
  rw [← e.comp_continuousOn_iff, continuousOn_pi]
  exact forall_congr' fun _ ↦ continuousOn_pi

private lemma continuousOn_sum_finset {α : Type*} (s : Finset α) {f : α → ℝ → ℝ} {T : Set ℝ}
    (hf : ∀ a ∈ s, ContinuousOn (f a) T) :
    ContinuousOn (fun t ↦ ∑ a ∈ s, f a t) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ b ∈ insert a s, f b t) = fun t ↦ f a t + ∑ b ∈ s, f b t := by
      funext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuousOn_inv_of_posDef {R : ℝ → Matrix m m ℝ}
    (hR_cont : ContinuousOn R (Icc (0 : ℝ) 1)) (hR_pd : ∀ τ ∈ Icc (0 : ℝ) 1, (R τ).PosDef) :
    ContinuousOn (fun τ ↦ (R τ)⁻¹) (Icc (0 : ℝ) 1) := fun τ hτ ↦
  (contDiffAt_inv_of_isUnit (m := 0) (hR_pd τ hτ).isUnit).continuousAt.comp_continuousWithinAt
    (hR_cont τ hτ)

private lemma contDiffOn_inv_of_posDef {R : ℝ → Matrix m m ℝ}
    (hR_diff : ContDiffOn ℝ 1 R (Icc (0 : ℝ) 1)) (hR_pd : ∀ τ ∈ Icc (0 : ℝ) 1, (R τ).PosDef) :
    ContDiffOn ℝ 1 (fun τ ↦ (R τ)⁻¹) (Icc (0 : ℝ) 1) := fun τ hτ ↦
  (contDiffAt_inv_of_isUnit (m := 1) (hR_pd τ hτ).isUnit).contDiffWithinAt.comp τ
    (hR_diff τ hτ) (mapsTo_univ _ _)

private lemma continuousOn_quad_inv {p : Type*} [Finite p]
    {B : ℝ → Matrix p m ℝ} {R : ℝ → Matrix m m ℝ}
    (hB : ContinuousOn B (Icc (0 : ℝ) 1)) (hR : ContinuousOn R (Icc (0 : ℝ) 1))
    (hR_pd : ∀ τ ∈ Icc (0 : ℝ) 1, (R τ).PosDef) :
    ContinuousOn (fun τ ↦ B τ * (R τ)⁻¹ * (B τ)ᵀ) (Icc (0 : ℝ) 1) := by
  have hRinv := continuousOn_inv_of_posDef hR hR_pd
  rw [continuousOn_matrix_iff_entries]
  intro i j
  have hfun : (fun τ ↦ (B τ * (R τ)⁻¹ * (B τ)ᵀ) i j) =
      fun τ ↦ ∑ k : m, ∑ l : m, B τ i k * (R τ)⁻¹ k l * B τ j l := by
    funext τ; simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [hfun]
  exact continuousOn_sum_finset Finset.univ fun k _ ↦
    continuousOn_sum_finset Finset.univ fun l _ ↦
      ((continuousOn_matrix_iff_entries.mp hB i k).mul
        (continuousOn_matrix_iff_entries.mp hRinv k l)).mul
        (continuousOn_matrix_iff_entries.mp hB j l)

private lemma contDiffOn_quad_inv {p : Type*} [Fintype p]
    {B : ℝ → Matrix p m ℝ} {R : ℝ → Matrix m m ℝ}
    (hB : ContDiffOn ℝ 1 B (Icc (0 : ℝ) 1)) (hR : ContDiffOn ℝ 1 R (Icc (0 : ℝ) 1))
    (hR_pd : ∀ τ ∈ Icc (0 : ℝ) 1, (R τ).PosDef) :
    ContDiffOn ℝ 1 (fun τ ↦ B τ * (R τ)⁻¹ * (B τ)ᵀ) (Icc (0 : ℝ) 1) := by
  have hRinv := contDiffOn_inv_of_posDef hR hR_pd
  rw [contDiffOn_matrix_iff_entries]
  intro i j
  have hfun : (fun τ ↦ (B τ * (R τ)⁻¹ * (B τ)ᵀ) i j) =
      fun τ ↦ ∑ k : m, ∑ l : m, B τ i k * (R τ)⁻¹ k l * B τ j l := by
    funext τ; simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [hfun]
  exact ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun l _ ↦
    ((contDiffOn_matrix_iff_entries.mp hB i k).mul
      (contDiffOn_matrix_iff_entries.mp hRinv k l)).mul
      (contDiffOn_matrix_iff_entries.mp hB j l)

private lemma continuousOn_matrix_mul {p q r : Type*} [Finite p] [Fintype q] [Finite r]
    {X : ℝ → Matrix p q ℝ} {Y : ℝ → Matrix q r ℝ} {S : Set ℝ}
    (hX : ContinuousOn X S) (hY : ContinuousOn Y S) :
    ContinuousOn (fun t ↦ X t * Y t) S := by
  rw [continuousOn_matrix_iff_entries]
  intro i k
  have hfun : (fun t ↦ (X t * Y t) i k) = fun t ↦ ∑ j : q, X t i j * Y t j k := by
    funext t; simp [Matrix.mul_apply]
  rw [hfun]
  exact continuousOn_sum_finset Finset.univ fun j _ ↦
    (continuousOn_matrix_iff_entries.mp hX i j).mul (continuousOn_matrix_iff_entries.mp hY j k)

/-- **Global existence and negative semidefiniteness of `P_b(·, ε)`** on `[0, 1]` for every
`ε > 0` from initial condition `P_b(0) = P₀` with `(-P₀).PosSemidef`. -/
theorem exists_negSemidef_epsRiccati_Icc {A Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {R : ℝ → Matrix m m ℝ} {P₀ : Matrix n n ℝ} {ε : ℝ} (hε : 0 < ε)
    (hA : ContinuousOn A (Icc (0 : ℝ) 1)) (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    (hR : ContinuousOn R (Icc (0 : ℝ) 1)) (hQ : ContinuousOn Q (Icc (0 : ℝ) 1))
    (hR_pd : ∀ τ ∈ Icc (0 : ℝ) 1, (R τ).PosDef)
    (hQ_psd : ∀ τ ∈ Icc (0 : ℝ) 1, (Q τ).PosSemidef)
    (hP₀ : (-P₀).PosSemidef) :
    ∃ P_b : ℝ → Matrix n n ℝ,
      P_b 0 = P₀ ∧
      IsDifferentialRiccatiSolOn A B (fun τ ↦ (R τ)⁻¹) Q P_b (Icc 0 1) ε ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, (-P_b τ).PosSemidef := by
  classical
  let S_mat : ℝ → Matrix n n ℝ := fun τ ↦ B τ * (R τ)⁻¹ * (B τ)ᵀ
  have hS_cont : ContinuousOn S_mat (Icc 0 1) := continuousOn_quad_inv hB hR hR_pd
  have hA_tr : ContinuousOn (fun τ ↦ (A τ)ᵀ) (Icc 0 1) := by
    rw [continuousOn_matrix_iff_entries]; intro i j
    exact continuousOn_matrix_iff_entries.mp hA j i
  let A_op : ℝ → EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n := fun τ ↦
    matToEuclidEquiv (TauCeti.extendIcc 0 1 zero_le_one (fun s ↦ -(ε⁻¹ • (A s)ᵀ)) τ)
  let R_op : ℝ → EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n := fun τ ↦
    matToEuclidEquiv (TauCeti.extendIcc 0 1 zero_le_one (fun s ↦ ε⁻¹ • Q s) τ)
  let S_op : ℝ → EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n := fun τ ↦
    matToEuclidEquiv (TauCeti.extendIcc 0 1 zero_le_one (fun s ↦ ε⁻¹ • S_mat s) τ)
  have hA_op : ContinuousOn A_op (Ici 0) :=
    (matToEuclidEquiv.continuous.comp
      (TauCeti.continuous_extendIcc_of_continuousOn zero_le_one
        (hA_tr.const_smul ε⁻¹).neg)).continuousOn
  have hR_op : ContinuousOn R_op (Ici 0) :=
    (matToEuclidEquiv.continuous.comp
      (TauCeti.continuous_extendIcc_of_continuousOn zero_le_one
        (hQ.const_smul ε⁻¹))).continuousOn
  have hS_op : ContinuousOn S_op (Ici 0) :=
    (matToEuclidEquiv.continuous.comp
      (TauCeti.continuous_extendIcc_of_continuousOn zero_le_one
        (hS_cont.const_smul ε⁻¹))).continuousOn
  have hR_pos : ∀ τ ∈ Ici (0 : ℝ), 0 ≤ R_op τ := by
    intro τ _
    let u := Set.projIcc 0 1 zero_le_one τ
    dsimp only [R_op]
    rw [TauCeti.extendIcc_apply, matToEuclidEquiv_apply]
    exact (posSemidef_iff_nonneg_matToEuclidCLM _).mp
      ((hQ_psd u.1 u.2).smul (inv_nonneg.mpr hε.le))
  have hS_pos : ∀ τ ∈ Ici (0 : ℝ), 0 ≤ S_op τ := by
    intro τ _
    let u := Set.projIcc 0 1 zero_le_one τ
    have hSu : (ε⁻¹ • S_mat u.1).PosSemidef :=
      ((hR_pd u.1 u.2).inv.posSemidef.mul_mul_conjTranspose_same (B u.1)).smul
        (inv_nonneg.mpr hε.le)
    dsimp only [S_op]
    rw [TauCeti.extendIcc_apply, matToEuclidEquiv_apply]
    exact (posSemidef_iff_nonneg_matToEuclidCLM _).mp hSu
  have hK₀ : 0 ≤ matToEuclidEquiv (-P₀) := by
    rw [matToEuclidEquiv_apply]
    exact (posSemidef_iff_nonneg_matToEuclidCLM (-P₀)).mp hP₀
  obtain ⟨Y, hY0, hY_sol, hY_nn⟩ :=
    ODE.exists_nonneg_operatorRiccati_Ici hA_op hR_op hS_op hR_pos hS_pos hK₀
  let P_b : ℝ → Matrix n n ℝ := fun τ ↦ -(euclidCLMToMat (Y τ))
  refine ⟨P_b, ?_, ?_, ?_⟩
  · simp [P_b, hY0, matToEuclidEquiv_apply, euclidCLMToMat_matToEuclidCLM]
  · intro τ hτ
    have hYd := (hY_sol τ hτ.1).mono (Icc_subset_Ici_self : Icc (0 : ℝ) 1 ⊆ Ici 0)
    have hmat :=
      ((euclidCLMToMat.isBoundedLinearMap.hasFDerivAt (x := Y τ)).comp_hasDerivWithinAt τ hYd).neg
    refine hmat.congr_deriv ?_
    have hA_eq : A_op τ = matToEuclidCLM (-(ε⁻¹ • (A τ)ᵀ)) := by
      dsimp only [A_op]
      rw [TauCeti.extendIcc_of_mem zero_le_one _ hτ, matToEuclidEquiv_apply]
    have hR_eq : R_op τ = matToEuclidCLM (ε⁻¹ • Q τ) := by
      dsimp only [R_op]
      rw [TauCeti.extendIcc_of_mem zero_le_one _ hτ, matToEuclidEquiv_apply]
    have hS_eq : S_op τ = matToEuclidCLM (ε⁻¹ • S_mat τ) := by
      dsimp only [S_op]
      rw [TauCeti.extendIcc_of_mem zero_le_one _ hτ, matToEuclidEquiv_apply]
    have hA_adj : (A_op τ).adjoint = matToEuclidCLM (-(ε⁻¹ • A τ)) := by
      rw [hA_eq, adjoint_matToEuclidCLM, transpose_neg, transpose_smul, transpose_transpose]
    have hY_eq : Y τ = matToEuclidCLM (-P_b τ) := by
      have hsymm : Y τ = matToEuclidEquiv (matToEuclidEquiv.symm (Y τ)) :=
        (ContinuousLinearEquiv.apply_symm_apply _ _).symm
      have heq : matToEuclidEquiv.symm (Y τ) = -P_b τ := by
        ext i j
        simp [P_b, matToEuclidEquiv, euclidCLMToMat_apply]
      rw [hsymm, heq, matToEuclidEquiv_apply]
    rw [hR_eq, hA_adj, hA_eq, hS_eq, hY_eq]
    have hcomp :
        matToEuclidCLM (ε⁻¹ • Q τ) +
          matToEuclidCLM (-(ε⁻¹ • (A τ)ᵀ)) ∘L matToEuclidCLM (-P_b τ) +
          matToEuclidCLM (-P_b τ) ∘L matToEuclidCLM (-(ε⁻¹ • A τ)) -
          matToEuclidCLM (-P_b τ) ∘L matToEuclidCLM (ε⁻¹ • S_mat τ) ∘L
            matToEuclidCLM (-P_b τ) =
        matToEuclidCLM (ε⁻¹ • careResidual (A τ) (B τ) (R τ)⁻¹ (Q τ) (P_b τ)) := by
      ext x i
      have hmat_eq :
          ε⁻¹ • Q τ + (-(ε⁻¹ • (A τ)ᵀ)) * (-P_b τ) + (-P_b τ) * (-(ε⁻¹ • A τ)) -
            (-P_b τ) * (ε⁻¹ • S_mat τ) * (-P_b τ) =
          ε⁻¹ • careResidual (A τ) (B τ) (R τ)⁻¹ (Q τ) (P_b τ) := by
        simp only [careResidual_def, S_mat, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
          smul_add, smul_sub, neg_mul, mul_neg, Matrix.mul_assoc]
        abel_nf
      have hvec := congrArg (fun M ↦ (M *ᵥ x.ofLp) i) hmat_eq
      simpa only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, matToEuclidCLM_apply,
        WithLp.ofLp_toLp, WithLp.toLp_add, WithLp.toLp_sub, PiLp.add_apply, PiLp.sub_apply,
        Pi.add_apply, Pi.sub_apply, add_mulVec, sub_mulVec, mulVec_mulVec,
        Matrix.mul_assoc] using hvec
    rw [hcomp]
    change -(euclidCLMToMat (matToEuclidCLM _)) = _
    rw [euclidCLMToMat_matToEuclidCLM]
  · intro τ hτ
    have hneg : -P_b τ = matToEuclidEquiv.symm (Y τ) := by
      ext i j
      simp [P_b, matToEuclidEquiv, euclidCLMToMat_apply]
    rw [hneg, posSemidef_iff_nonneg_matToEuclidCLM, ← matToEuclidEquiv_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    exact hY_nn τ hτ.1

/-- **Global existence and positive semidefiniteness of `P_a(·, ε)`** on `[0, 1]` for every
`ε > 0` from terminal condition `P_a(1) = P_T` with `P_T.PosSemidef`. -/
theorem exists_posSemidef_epsRiccati_Icc {A Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {R : ℝ → Matrix m m ℝ} {P_T : Matrix n n ℝ} {ε : ℝ} (hε : 0 < ε)
    (hA : ContinuousOn A (Icc (0 : ℝ) 1)) (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    (hR : ContinuousOn R (Icc (0 : ℝ) 1)) (hQ : ContinuousOn Q (Icc (0 : ℝ) 1))
    (hR_pd : ∀ τ ∈ Icc (0 : ℝ) 1, (R τ).PosDef)
    (hQ_psd : ∀ τ ∈ Icc (0 : ℝ) 1, (Q τ).PosSemidef)
    (hPT : P_T.PosSemidef) :
    ∃ P_a : ℝ → Matrix n n ℝ,
      P_a 1 = P_T ∧
      IsDifferentialRiccatiSolOn A B (fun τ ↦ (R τ)⁻¹) Q P_a (Icc 0 1) ε ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, (P_a τ).PosSemidef := by
  have hmaps : MapsTo (fun s : ℝ ↦ 1 - s) (Icc 0 1) (Icc 0 1) :=
    fun s hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩
  have hA_rev : ContinuousOn (fun s ↦ -A (1 - s)) (Icc 0 1) :=
    (hA.comp (continuous_const.sub continuous_id).continuousOn hmaps).neg
  have hB_rev : ContinuousOn (fun s ↦ -B (1 - s)) (Icc 0 1) :=
    (hB.comp (continuous_const.sub continuous_id).continuousOn hmaps).neg
  have hR_rev : ContinuousOn (fun s ↦ R (1 - s)) (Icc 0 1) :=
    hR.comp (continuous_const.sub continuous_id).continuousOn hmaps
  have hQ_rev : ContinuousOn (fun s ↦ Q (1 - s)) (Icc 0 1) :=
    hQ.comp (continuous_const.sub continuous_id).continuousOn hmaps
  have hPT_neg : (-(-P_T)).PosSemidef := by simpa using hPT
  obtain ⟨P_rev, hPrev0, hPrev_sol, hPrev_psd⟩ := exists_negSemidef_epsRiccati_Icc hε
    hA_rev hB_rev hR_rev hQ_rev (fun s hs ↦ hR_pd (1 - s) (hmaps hs))
    (fun s hs ↦ hQ_psd (1 - s) (hmaps hs)) hPT_neg
  let P_a : ℝ → Matrix n n ℝ := fun τ ↦ -P_rev (1 - τ)
  refine ⟨P_a, by simp [P_a, hPrev0], fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hsub : HasDerivWithinAt (fun r : ℝ ↦ 1 - r) (-1) (Icc 0 1) τ :=
      (((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)).congr_deriv
        (zero_sub 1)).hasDerivWithinAt
    have hd := ((hPrev_sol (1 - τ) (hmaps hτ)).scomp τ hsub hmaps).neg
    refine hd.congr_deriv ?_
    simp only [P_a, sub_sub_cancel, careResidual_def, transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, smul_neg, neg_one_smul]
  · simpa [P_a] using hPrev_psd (1 - τ) (hmaps hτ)

end GlobalEpsRiccati

section FastRiccatiCloseness

open scoped Matrix.Norms.Operator

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

private lemma linfty_opNorm_transpose_le (A : Matrix n n ℝ) :
    ‖Aᵀ‖ ≤ (Fintype.card n : ℝ) * ‖A‖ := by
  rw [linfty_opNorm_def]
  have hsup : ((Finset.univ : Finset n).sup fun i : n ↦ ∑ j : n, ‖Aᵀ i j‖₊) ≤
      ((Fintype.card n : ℝ) * ‖A‖).toNNReal := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ (by positivity)]
    calc ∑ j : n, ‖A j i‖
        ≤ ∑ _j : n, ‖A‖ := Finset.sum_le_sum fun j _ ↦ norm_apply_le_linfty_opNorm A j i
      _ = (Fintype.card n : ℝ) * ‖A‖ := by simp [Finset.sum_const, nsmul_eq_mul]
  exact (NNReal.coe_le_coe.mpr hsup).trans_eq (Real.coe_toNNReal _ (by positivity))

private lemma careResidual_eps_diff_eq {A B_S Q P P₀ : Matrix n n ℝ} {ε : ℝ}
    (hS : B_Sᵀ = B_S) (hP₀_symm : P₀ᵀ = P₀)
    (hres₀ : Aᵀ * P₀ + P₀ * A - P₀ * B_S * P₀ + Q = 0) :
    -(ε⁻¹ • (Aᵀ * P + P * A - P * B_S * P + Q)) -
      (ε⁻¹ • (-(A - B_S * P₀)))ᵀ * (P - P₀) -
      (P - P₀) * (ε⁻¹ • (-(A - B_S * P₀))) =
    ε⁻¹ • ((P - P₀) * B_S * (P - P₀)) := by
  have hcalc :
      -(Aᵀ * P + P * A - P * B_S * P + Q) +
        (Aᵀ * P₀ + P₀ * A - P₀ * B_S * P₀ + Q) -
        (-(A - B_S * P₀))ᵀ * (P - P₀) -
        (P - P₀) * (-(A - B_S * P₀)) =
      (P - P₀) * B_S * (P - P₀) := by
    have ht : (-(A - B_S * P₀))ᵀ = -(Aᵀ - P₀ * B_S) := by
      rw [transpose_neg, transpose_sub, transpose_mul, hP₀_symm, hS]
    rw [ht]
    simp only [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hsmul :
      -(ε⁻¹ • (Aᵀ * P + P * A - P * B_S * P + Q)) -
        (ε⁻¹ • (-(A - B_S * P₀)))ᵀ * (P - P₀) -
        (P - P₀) * (ε⁻¹ • (-(A - B_S * P₀))) =
      ε⁻¹ • (-(Aᵀ * P + P * A - P * B_S * P + Q) + 0 -
        (-(A - B_S * P₀))ᵀ * (P - P₀) -
        (P - P₀) * (-(A - B_S * P₀))) := by
    rw [add_zero, transpose_smul, smul_mul_assoc, mul_smul_comm]
    simp only [smul_sub, smul_neg]
  rw [hsmul, ← hres₀, hcalc]

private lemma conj_deriv_expand (Ψ N E R_term P' : Matrix n n ℝ) :
    ((-(Ψ * Nᵀ)) * E + Ψ * (R_term - P')) * Ψᵀ + (Ψ * E) * (-(N * Ψᵀ)) =
      Ψ * ((R_term - Nᵀ * E - E * N) - P') * Ψᵀ := by
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

private lemma ivt_quadratic_bootstrap {m : ℝ → ℝ} {A B : ℝ}
    (hm_cont : ContinuousOn m (Icc (0 : ℝ) 1)) (hm0 : m 0 = 0)
    (hB : 0 < B) (hsmall : 4 * A * B < 1)
    (hineq : ∀ r ∈ Icc (0 : ℝ) 1, m r ≤ A * m r ^ 2 + B) :
    ∀ r ∈ Icc (0 : ℝ) 1, m r < 2 * B := by
  intro r hr
  by_contra hge
  push Not at hge
  have hmem : 2 * B ∈ Icc (m 0) (m r) := ⟨by rw [hm0]; positivity, hge⟩
  obtain ⟨r_star, hr_star, hval⟩ :=
    intermediate_value_Icc hr.1 (hm_cont.mono (Icc_subset_Icc_right hr.2)) hmem
  have hr01 : r_star ∈ Icc 0 1 := ⟨hr_star.1, hr_star.2.trans hr.2⟩
  have h1 := hineq r_star hr01
  rw [hval] at h1
  have h2 : A * (2 * B) ^ 2 + B = (4 * A * B) * B + B := by ring
  have h3 : (4 * A * B) * B + B < 1 * B + B := by nlinarith
  linarith

private lemma continuousOn_sSup_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ContinuousOn (fun r ↦ sSup (f '' Icc 0 r)) (Icc (0 : ℝ) 1) := by
  let m : ℝ → ℝ := fun r ↦ sSup (f '' Icc 0 r)
  have hbdd : ∀ r ∈ Icc (0 : ℝ) 1, BddAbove (f '' Icc 0 r) := fun r hr ↦
    ((isCompact_Icc (a := 0) (b := r)).image_of_continuousOn
      (hf.mono (Icc_subset_Icc_right hr.2))).bddAbove
  have hm_mono : ∀ (r₁ r₂ : ℝ), r₁ ∈ Icc 0 1 → r₂ ∈ Icc 0 1 → r₁ ≤ r₂ → m r₁ ≤ m r₂ :=
    fun r₁ r₂ hr₁ hr₂ hle ↦ csSup_le_csSup (hbdd r₂ hr₂) (Set.Nonempty.image f ⟨0, le_rfl, hr₁.1⟩)
      (Set.image_mono (Icc_subset_Icc_right hle))
  rw [Metric.continuousOn_iff]
  intro r hr ε hε
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hdiff_le : ∀ {u v : ℝ}, u ∈ Icc 0 1 → v ∈ Icc 0 1 → u ≤ v → |v - u| < δ →
      m v - m u ≤ ε / 2 := by
    intro u v hu hv huv huv_dist
    have hle : m v ≤ m u + ε / 2 := by
      refine csSup_le (Set.Nonempty.image f ⟨0, le_rfl, hv.1⟩) ?_
      rintro _ ⟨t, ht, rfl⟩
      rcases le_total t u with htu | hut
      · have hft : f t ≤ m u := le_csSup (hbdd u hu) ⟨t, ⟨ht.1, htu⟩, rfl⟩
        linarith
      · have hfu : f u ≤ m u := le_csSup (hbdd u hu) ⟨u, ⟨hu.1, le_rfl⟩, rfl⟩
        have ht01 : t ∈ Icc 0 1 := ⟨ht.1, ht.2.trans hv.2⟩
        have htu_dist : dist t u < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hut)]
          have hvu : v - u < δ := by rwa [abs_of_nonneg (sub_nonneg.mpr huv)] at huv_dist
          linarith [ht.2]
        have hftu := hunif t ht01 u hu htu_dist
        rw [Real.dist_eq] at hftu
        linarith [le_abs_self (f t - f u)]
    linarith
  rcases le_total s r with hsr | hrs
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hm_mono s r hs hr hsr))]
    exact (hdiff_le hs hr hsr (by rwa [abs_sub_comm])).trans_lt (half_lt_self hε)
  · rw [abs_of_nonneg (sub_nonneg.mpr (hm_mono r s hr hs hrs))]
    exact (hdiff_le hr hs hrs hdist).trans_lt (half_lt_self hε)

/-- **Uniform `O(ε)` closeness of `P_b(·, ε)` to the frozen-time anti-stabilizing CARE family
`P_{b,0}`**: when `A, B, R, Q, P_{b,0}` are `C¹` on `[0, 1]`, `(R τ).PosDef`, and `P_{b,0}(τ)` is
anti-stabilizing at every `τ ∈ [0, 1]`, there exist `ε₀ > 0` and `C ≥ 0` such that for all
`ε ∈ (0, ε₀]`, any global `ε`-DRE solution `P_b` on `[0, 1]` with `P_b(0) = P_{b,0}(0)` and
`(P_b τ).IsSymm` satisfies `‖P_b τ - P_{b,0} τ‖ ≤ C * ε` for all `τ ∈ [0, 1]`. -/
theorem norm_epsRiccati_negSemidef_sub_le [DecidableEq n] {A Q P_b0 : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    (hA : ContDiffOn ℝ 1 A (Icc (0 : ℝ) 1)) (hB : ContDiffOn ℝ 1 B (Icc (0 : ℝ) 1))
    (hR : ContDiffOn ℝ 1 R (Icc (0 : ℝ) 1)) (_hQ : ContDiffOn ℝ 1 Q (Icc (0 : ℝ) 1))
    (hPb0_diff : ContDiffOn ℝ 1 P_b0 (Icc (0 : ℝ) 1))
    (hR_pd : ∀ τ ∈ Icc (0 : ℝ) 1, (R τ).PosDef)
    (hPb0 : ∀ τ ∈ Icc (0 : ℝ) 1, IsAntiStabilizingCARE (A τ) (B τ) (R τ) (Q τ) (P_b0 τ)) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧
      ∀ {ε : ℝ}, ε ∈ Ioc 0 ε₀ → ∀ {P_b : ℝ → Matrix n n ℝ},
        P_b 0 = P_b0 0 →
        IsDifferentialRiccatiSolOn A B (fun τ ↦ (R τ)⁻¹) Q P_b (Icc 0 1) ε →
        (∀ τ ∈ Icc (0 : ℝ) 1, (P_b τ).IsSymm) →
        ∀ τ ∈ Icc (0 : ℝ) 1, ‖P_b τ - P_b0 τ‖ ≤ C * ε := by
  let S_mat : ℝ → Matrix n n ℝ := fun τ ↦ B τ * (R τ)⁻¹ * (B τ)ᵀ
  have hS_diff : ContDiffOn ℝ 1 S_mat (Icc 0 1) := contDiffOn_quad_inv hB hR hR_pd
  let M : ℝ → Matrix n n ℝ := fun τ ↦ -(careClosedLoop (A τ) (B τ) (R τ) (P_b0 τ))
  have hM_eq : M = fun τ ↦ -(A τ - S_mat τ * P_b0 τ) := by
    funext τ; simp only [M, S_mat, careClosedLoop_def, careGain_def, Matrix.mul_assoc]
  have hM_diff : ContDiffOn ℝ 1 M (Icc 0 1) := by
    rw [hM_eq]; exact (hA.sub (hS_diff.mul hPb0_diff)).neg
  let Mtr : ℝ → Matrix n n ℝ := fun τ ↦ (M τ)ᵀ
  have hMtr_diff : ContDiffOn ℝ 1 Mtr (Icc 0 1) := by
    rw [contDiffOn_matrix_iff_entries]; intro i j
    exact contDiffOn_matrix_iff_entries.mp hM_diff j i
  have hMtr_hur : ∀ τ ∈ Icc (0 : ℝ) 1, (Mtr τ).IsHurwitzStable :=
    fun τ hτ ↦ (hPb0 τ hτ).2.transpose
  obtain ⟨ε₁, K, α, hε₁, hK1, hα, hdecay⟩ := exists_fastPropagator_exp_decay hMtr_diff hMtr_hur
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨hPb0_d, hPb0'_cont⟩ := (contDiffOn_one_iff_derivWithin huniq).mp hPb0_diff
  let P_b0' : ℝ → Matrix n n ℝ := derivWithin P_b0 (Icc 0 1)
  obtain ⟨MS0, hMS0⟩ := isCompact_Icc.exists_bound_of_continuousOn hS_diff.continuousOn
  obtain ⟨MP0, hMP0⟩ := isCompact_Icc.exists_bound_of_continuousOn hPb0'_cont
  let MS : ℝ := max MS0 0
  let MP : ℝ := max MP0 0
  have hMS : ∀ s ∈ Icc (0 : ℝ) 1, ‖S_mat s‖ ≤ MS := fun s hs ↦ (hMS0 s hs).trans (le_max_left _ _)
  have hMP : ∀ s ∈ Icc (0 : ℝ) 1, ‖P_b0' s‖ ≤ MP := fun s hs ↦ (hMP0 s hs).trans (le_max_left _ _)
  let K_tr : ℝ := (Fintype.card n : ℝ) * K
  let A_boot : ℝ := K_tr * K * MS / (2 * α) + 1
  let B_boot : ℝ := K_tr * K * MP / (2 * α) + 1
  have hA_boot : 0 < A_boot := by positivity
  have hB_boot : 0 < B_boot := by positivity
  let ε₀ : ℝ := min ε₁ (1 / (8 * A_boot * B_boot))
  have hε₀ : 0 < ε₀ := lt_min hε₁ (by positivity)
  refine ⟨ε₀, 2 * B_boot, hε₀, by positivity, fun {ε} hε {P_b} hPb_init hPb_sol _ ↦ ?_⟩
  have hεpos : 0 < ε := hε.1
  have hε₁_mem : ε ∈ Ioc 0 ε₁ := ⟨hεpos, hε.2.trans (min_le_left _ _)⟩
  have hsmall_boot : 4 * A_boot * (B_boot * ε) < 1 := by
    have hε_le : ε ≤ 1 / (8 * A_boot * B_boot) := hε.2.trans (min_le_right _ _)
    have h1 : 8 * A_boot * B_boot * ε ≤ 1 := by
      have := (le_div_iff₀' (by positivity : 0 < 8 * A_boot * B_boot)).mp hε_le
      linarith
    linarith [show 0 < A_boot * B_boot * ε by positivity]
  let E : ℝ → Matrix n n ℝ := fun s ↦ P_b s - P_b0 s
  have hPb_diff : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt P_b (-(ε⁻¹ • careResidual (A s) (B s) (R s)⁻¹ (Q s) (P_b s)))
        (Icc 0 1) s := fun s hs ↦ (isDifferentialRiccatiSolOn_iff.mp hPb_sol) s hs
  have hE_diff : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt E
        (-(ε⁻¹ • careResidual (A s) (B s) (R s)⁻¹ (Q s) (P_b s)) - P_b0' s)
        (Icc 0 1) s :=
    fun s hs ↦ (hPb_diff s hs).sub (hPb0_d s hs).hasDerivWithinAt
  have hE_cont : ContinuousOn E (Icc 0 1) :=
    fun s hs ↦ (hE_diff s hs).continuousWithinAt
  let Mtr_ext := TauCeti.extendIcc 0 1 zero_le_one Mtr
  have hMtr_ext : Continuous Mtr_ext :=
    TauCeti.continuous_extendIcc_of_continuousOn zero_le_one hMtr_diff.continuousOn
  let trCLM : Matrix n n ℝ ≃L[ℝ] Matrix n n ℝ :=
    ({ toFun := transpose
       invFun := transpose
       left_inv := transpose_transpose
       right_inv := transpose_transpose
       map_add' := transpose_add
       map_smul' := transpose_smul } : Matrix n n ℝ ≃ₗ[ℝ] Matrix n n ℝ).toContinuousLinearEquiv
  let m : ℝ → ℝ := fun r ↦ sSup ((fun s ↦ ‖E s‖) '' Icc 0 r)
  have hm_cont : ContinuousOn m (Icc 0 1) := continuousOn_sSup_Icc hE_cont.norm
  have hm0 : m 0 = 0 := by
    have himg : ((fun s ↦ ‖E s‖) '' Icc (0 : ℝ) 0) = {0} := by
      ext y; simp [E, hPb_init]
    dsimp only [m]
    rw [himg, csSup_singleton]
  have hm_ineq : ∀ r ∈ Icc (0 : ℝ) 1, m r ≤ A_boot * m r ^ 2 + B_boot * ε := by
    intro r hr
    refine csSup_le (Set.Nonempty.image _ ⟨0, le_rfl, hr.1⟩) ?_
    rintro _ ⟨τ, hτ, rfl⟩
    have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans hr.2⟩
    let Ψ : ℝ → Matrix n n ℝ :=
      fun s ↦ TauCeti.linearPropagator (fun u ↦ ε⁻¹ • Mtr_ext u) τ s
    have hΨ_cont : Continuous Ψ :=
      (TauCeti.continuous_linearPropagator (hMtr_ext.const_smul ε⁻¹)).comp
        (continuous_const.prodMk continuous_id)
    have hΨ_deriv : ∀ s ∈ Icc 0 τ,
        HasDerivWithinAt Ψ (-(Ψ s * (ε⁻¹ • M s)ᵀ)) (Icc 0 τ) s := by
      intro s hs
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hτ01.2⟩
      have hd := TauCeti.hasDerivWithinAt_linearPropagator_extendIcc_right zero_le_one
        (hMtr_diff.continuousOn.const_smul ε⁻¹) τ hs01
      have hgen_eq : TauCeti.extendIcc 0 1 zero_le_one (ε⁻¹ • Mtr) = fun u ↦ ε⁻¹ • Mtr_ext u :=
        TauCeti.extendIcc_comp zero_le_one (fun X ↦ ε⁻¹ • X) Mtr
      rw [hgen_eq] at hd
      refine (hd.mono (Icc_subset_Icc_right hτ01.2)).congr_deriv ?_
      change -(Ψ s * (ε⁻¹ • Mtr s)) = -(Ψ s * (ε⁻¹ • M s)ᵀ)
      simp [Mtr, transpose_smul]
    have hΨtr_deriv : ∀ s ∈ Icc 0 τ,
        HasDerivWithinAt (fun u ↦ (Ψ u)ᵀ) (-((ε⁻¹ • M s) * (Ψ s)ᵀ)) (Icc 0 τ) s := by
      intro s hs
      have hd := trCLM.hasFDerivAt.comp_hasDerivWithinAt s (hΨ_deriv s hs)
      refine hd.congr_deriv ?_
      change (-(Ψ s * (ε⁻¹ • M s)ᵀ))ᵀ = -((ε⁻¹ • M s) * (Ψ s)ᵀ)
      rw [transpose_neg, transpose_mul, transpose_transpose]
    let G : ℝ → Matrix n n ℝ := fun s ↦ Ψ s * E s * (Ψ s)ᵀ
    let G' : ℝ → Matrix n n ℝ := fun s ↦
      Ψ s * (ε⁻¹ • (E s * S_mat s * E s) - P_b0' s) * (Ψ s)ᵀ
    have hG_deriv : ∀ s ∈ Icc 0 τ, HasDerivWithinAt G (G' s) (Icc 0 τ) s := by
      intro s hs
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hτ01.2⟩
      have h1 := (hΨ_deriv s hs).mul ((hE_diff s hs01).mono (Icc_subset_Icc_right hτ01.2))
      have h2 := h1.mul (hΨtr_deriv s hs)
      have hG_eq : G = (Ψ * E) * (fun u ↦ (Ψ u)ᵀ) := rfl
      rw [hG_eq]
      refine h2.congr_deriv ?_
      change ((-(Ψ s * (ε⁻¹ • M s)ᵀ)) * E s +
          Ψ s * (-(ε⁻¹ • careResidual (A s) (B s) (R s)⁻¹ (Q s) (P_b s)) - P_b0' s)) * (Ψ s)ᵀ +
          (Ψ s * E s) * (-((ε⁻¹ • M s) * (Ψ s)ᵀ)) =
        Ψ s * (ε⁻¹ • (E s * S_mat s * E s) - P_b0' s) * (Ψ s)ᵀ
      rw [conj_deriv_expand]
      congr 2
      have hS_symm : (S_mat s)ᵀ = S_mat s := by
        simp only [S_mat, transpose_mul, transpose_transpose,
          (hR_pd s hs01).isHermitian.isSymm.inv.eq, Matrix.mul_assoc]
      have hres0 : (A s)ᵀ * P_b0 s + P_b0 s * A s - P_b0 s * S_mat s * P_b0 s + Q s = 0 := by
        simpa only [careResidual_def, S_mat, Matrix.mul_assoc] using (hPb0 s hs01).1.2
      have hresP : careResidual (A s) (B s) (R s)⁻¹ (Q s) (P_b s) =
          (A s)ᵀ * P_b s + P_b s * A s - P_b s * S_mat s * P_b s + Q s := by
        simp only [careResidual_def, S_mat, Matrix.mul_assoc]
      have hMs : M s = -(A s - S_mat s * P_b0 s) := congrFun hM_eq s
      rw [hresP, hMs]
      exact congrArg (· - P_b0' s)
        (careResidual_eps_diff_eq hS_symm (hPb0 s hs01).1.1.eq hres0)
    have hG_cont : ContinuousOn G (Icc 0 τ) :=
      fun s hs ↦ (hG_deriv s hs).continuousWithinAt
    have hG'_cont : ContinuousOn G' (Icc 0 τ) := by
      have hΨtr_c : ContinuousOn (fun s ↦ (Ψ s)ᵀ) (Icc 0 τ) :=
        (trCLM.continuous.comp hΨ_cont).continuousOn
      have hE_c : ContinuousOn E (Icc 0 τ) := hE_cont.mono (Icc_subset_Icc_right hτ01.2)
      have hS_c : ContinuousOn S_mat (Icc 0 τ) :=
        hS_diff.continuousOn.mono (Icc_subset_Icc_right hτ01.2)
      have hP_c : ContinuousOn P_b0' (Icc 0 τ) := hPb0'_cont.mono (Icc_subset_Icc_right hτ01.2)
      have hESE : ContinuousOn (fun s ↦ E s * S_mat s * E s) (Icc 0 τ) :=
        continuousOn_matrix_mul (continuousOn_matrix_mul hE_c hS_c) hE_c
      have hsmul_ESE : ContinuousOn (fun s ↦ ε⁻¹ • (E s * S_mat s * E s)) (Icc 0 τ) :=
        hESE.const_smul ε⁻¹
      have hmid : ContinuousOn (fun s ↦ ε⁻¹ • (E s * S_mat s * E s) - P_b0' s) (Icc 0 τ) :=
        hsmul_ESE.sub hP_c
      exact continuousOn_matrix_mul (continuousOn_matrix_mul hΨ_cont.continuousOn hmid) hΨtr_c
    have hΨτ : Ψ τ = 1 := TauCeti.linearPropagator_self (hMtr_ext.const_smul ε⁻¹) τ
    have hGτ : G τ = E τ := by simp [G, hΨτ]
    have hG0 : G 0 = 0 := by simp [G, E, hPb_init]
    have hE_entry : ∀ (i j : n), E τ i j = ∫ s in (0 : ℝ)..τ, G' s i j := by
      intro i j
      let entryCLM : Matrix n n ℝ →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X ↦ X i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hGij_cont : ContinuousOn (fun s ↦ G s i j) (Icc 0 τ) :=
        continuousOn_matrix_iff_entries.mp hG_cont i j
      have hG'ij_cont : ContinuousOn (fun s ↦ G' s i j) (Icc 0 τ) :=
        continuousOn_matrix_iff_entries.mp hG'_cont i j
      have hGij_deriv : ∀ s ∈ Ioo 0 τ, HasDerivAt (fun u ↦ G u i j) (G' s i j) s := by
        intro s hs_oo
        have hd_w : HasDerivWithinAt (fun u ↦ G u i j) (G' s i j) (Icc 0 τ) s :=
          entryCLM.hasFDerivAt.comp_hasDerivWithinAt s (hG_deriv s (Ioo_subset_Icc_self hs_oo))
        exact hd_w.hasDerivAt (Icc_mem_nhds hs_oo.1 hs_oo.2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1 hGij_cont
        hGij_deriv (hG'ij_cont.intervalIntegrable_of_Icc hτ.1)
      have h0 : G 0 i j = 0 := by simp [hG0]
      have hτ_ij : G τ i j = E τ i j := by rw [hGτ]
      linarith
    let M_rhs : ℝ := K * K_tr * (ε⁻¹ * MS * m r ^ 2 + MP)
    have hint_rhs : IntervalIntegrable
        (fun s ↦ M_rhs * Real.exp (-(2 * α) * (τ - s) / ε)) volume 0 τ :=
      Continuous.intervalIntegrable (by fun_prop) 0 τ
    have hG'_bound : ∀ s ∈ Icc 0 τ,
        ‖G' s‖ ≤ M_rhs * Real.exp (-(2 * α) * (τ - s) / ε) := by
      intro s hs
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hτ01.2⟩
      have hsr : s ∈ Icc 0 r := ⟨hs.1, hs.2.trans hτ.2⟩
      have hEs : ‖E s‖ ≤ m r :=
        le_csSup ((isCompact_Icc (a := 0) (b := r)).image_of_continuousOn
          (hE_cont.norm.mono (Icc_subset_Icc_right hr.2))).bddAbove ⟨s, hsr, rfl⟩
      have hm_nn : 0 ≤ m r := (norm_nonneg (E s)).trans hEs
      have hΨs : ‖Ψ s‖ ≤ K * Real.exp (-α * (τ - s) / ε) :=
        hdecay ε hε₁_mem s τ hs.1 hs.2 hτ01.2
      have hΨtr_s : ‖(Ψ s)ᵀ‖ ≤ K_tr * Real.exp (-α * (τ - s) / ε) :=
        (linfty_opNorm_transpose_le (Ψ s)).trans <| by
          calc (Fintype.card n : ℝ) * ‖Ψ s‖
              ≤ (Fintype.card n : ℝ) * (K * Real.exp (-α * (τ - s) / ε)) :=
                mul_le_mul_of_nonneg_left hΨs (Nat.cast_nonneg _)
            _ = K_tr * Real.exp (-α * (τ - s) / ε) := by simp only [K_tr]; ring
      have hmid_s : ‖ε⁻¹ • (E s * S_mat s * E s) - P_b0' s‖ ≤ ε⁻¹ * MS * m r ^ 2 + MP := by
        have h1 : ‖ε⁻¹ • (E s * S_mat s * E s)‖ ≤ ε⁻¹ * MS * m r ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hεpos)]
          have hmul : ‖E s * S_mat s * E s‖ ≤ MS * m r ^ 2 := by
            calc ‖E s * S_mat s * E s‖
                ≤ ‖E s * S_mat s‖ * ‖E s‖ := linfty_opNorm_mul _ _
              _ ≤ (‖E s‖ * ‖S_mat s‖) * ‖E s‖ :=
                  mul_le_mul_of_nonneg_right (linfty_opNorm_mul _ _) (norm_nonneg _)
              _ ≤ (m r * MS) * m r :=
                  mul_le_mul (mul_le_mul hEs (hMS s hs01) (norm_nonneg _) hm_nn)
                    hEs (norm_nonneg _) (by positivity)
              _ = MS * m r ^ 2 := by ring
          exact (mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hεpos.le)).trans_eq (by ring)
        exact (norm_sub_le _ _).trans (add_le_add h1 (hMP s hs01))
      calc ‖G' s‖
          ≤ ‖Ψ s * (ε⁻¹ • (E s * S_mat s * E s) - P_b0' s)‖ * ‖(Ψ s)ᵀ‖ := linfty_opNorm_mul _ _
        _ ≤ (‖Ψ s‖ * ‖ε⁻¹ • (E s * S_mat s * E s) - P_b0' s‖) * ‖(Ψ s)ᵀ‖ :=
            mul_le_mul_of_nonneg_right (linfty_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ ((K * Real.exp (-α * (τ - s) / ε)) * (ε⁻¹ * MS * m r ^ 2 + MP)) *
              (K_tr * Real.exp (-α * (τ - s) / ε)) :=
            mul_le_mul (mul_le_mul hΨs hmid_s (norm_nonneg _) (by positivity)) hΨtr_s
              (norm_nonneg _) (by positivity)
        _ = M_rhs * (Real.exp (-α * (τ - s) / ε) * Real.exp (-α * (τ - s) / ε)) := by
            simp only [M_rhs]; ring
        _ = M_rhs * Real.exp (-(2 * α) * (τ - s) / ε) := by
            rw [← Real.exp_add]; congr 2; ring
    have hM_rhs_nn : 0 ≤ M_rhs := by
      have hm_nn : 0 ≤ m r ^ 2 := sq_nonneg (m r)
      dsimp only [M_rhs, K_tr]
      positivity
    have hnorm_le : ‖E τ‖ ≤ ∫ s in (0 : ℝ)..τ, M_rhs * Real.exp (-(2 * α) * (τ - s) / ε) := by
      let B_int : ℝ := ∫ s in (0 : ℝ)..τ, M_rhs * Real.exp (-(2 * α) * (τ - s) / ε)
      have hB_int_nn : 0 ≤ B_int := intervalIntegral.integral_nonneg hτ.1 fun s _ ↦
        mul_nonneg hM_rhs_nn (Real.exp_nonneg _)
      rw [linfty_opNorm_def]
      have hsup : ((Finset.univ : Finset n).sup fun i : n ↦ ∑ j : n, ‖E τ i j‖₊) ≤
          B_int.toNNReal := by
        refine Finset.sup_le fun i _ ↦ ?_
        rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ hB_int_nn]
        have hrow_cont : ContinuousOn (fun s ↦ ∑ j : n, ‖G' s i j‖) (Icc 0 τ) :=
          continuousOn_sum_finset Finset.univ fun j _ ↦
            (continuousOn_matrix_iff_entries.mp hG'_cont i j).norm
        have hsum_int : ∀ S : Finset n,
            ∑ j ∈ S, (∫ s in (0 : ℝ)..τ, ‖G' s i j‖) =
              ∫ s in (0 : ℝ)..τ, ∑ j ∈ S, ‖G' s i j‖ := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            have ha_int : IntervalIntegrable (fun s ↦ ‖G' s i a‖) volume 0 τ :=
              ((continuousOn_matrix_iff_entries.mp hG'_cont i a).norm).intervalIntegrable_of_Icc
                hτ.1
            have hS_int : IntervalIntegrable (fun s ↦ ∑ j ∈ S, ‖G' s i j‖) volume 0 τ :=
              (continuousOn_sum_finset S fun j _ ↦
                (continuousOn_matrix_iff_entries.mp hG'_cont i j).norm).intervalIntegrable_of_Icc
                hτ.1
            have hfun_add : (fun s ↦ ∑ j ∈ insert a S, ‖G' s i j‖) =
                fun s ↦ ‖G' s i a‖ + ∑ j ∈ S, ‖G' s i j‖ := by
              funext s; exact Finset.sum_insert ha
            rw [Finset.sum_insert ha, ih, hfun_add, intervalIntegral.integral_add ha_int hS_int]
        calc ∑ j : n, ‖E τ i j‖
            = ∑ j : n, ‖∫ s in (0 : ℝ)..τ, G' s i j‖ := by
                refine Finset.sum_congr rfl fun j _ ↦ by rw [hE_entry i j]
          _ ≤ ∑ j : n, ∫ s in (0 : ℝ)..τ, ‖G' s i j‖ :=
                Finset.sum_le_sum fun j _ ↦ intervalIntegral.norm_integral_le_integral_norm hτ.1
          _ = ∫ s in (0 : ℝ)..τ, ∑ j : n, ‖G' s i j‖ := hsum_int Finset.univ
          _ ≤ B_int := by
                refine intervalIntegral.integral_mono_on hτ.1
                  (hrow_cont.intervalIntegrable_of_Icc hτ.1) hint_rhs fun s hs ↦ ?_
                have hrow_s : ∑ j : n, ‖G' s i j‖ ≤ ‖G' s‖ := by
                  rw [linfty_opNorm_def]
                  have hle_sup : (∑ j : n, ‖G' s i j‖₊) ≤
                      (Finset.univ : Finset n).sup fun i' : n ↦ ∑ j : n, ‖G' s i' j‖₊ :=
                    Finset.le_sup (f := fun i' : n ↦ ∑ j : n, ‖G' s i' j‖₊) (Finset.mem_univ i)
                  simpa only [NNReal.coe_sum, coe_nnNorm] using NNReal.coe_le_coe.mpr hle_sup
                exact hrow_s.trans (hG'_bound s hs)
      exact (NNReal.coe_le_coe.mpr hsup).trans_eq (Real.coe_toNNReal _ hB_int_nn)
    have hint_exp :
        (∫ s in (0 : ℝ)..τ, Real.exp (-(2 * α) * (τ - s) / ε)) ≤ ε / (2 * α) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) τ,
          HasDerivAt (fun u : ℝ ↦ (ε / (2 * α)) * Real.exp (-(2 * α) * (τ - u) / ε))
            (Real.exp (-(2 * α) * (τ - s) / ε)) s := by
        intro s _
        have hlin : HasDerivAt (fun u : ℝ ↦ -(2 * α) * (τ - u) / ε) ((2 * α) / ε) s := by
          have h1 : HasDerivAt (fun u : ℝ ↦ τ - u) (-1) s :=
            ((hasDerivAt_const s τ).sub (hasDerivAt_id s)).congr_deriv (zero_sub 1)
          exact ((h1.const_mul (-(2 * α))).div_const ε).congr_deriv (by ring)
        have hexp_eq : (ε / (2 * α)) * (Real.exp (-(2 * α) * (τ - s) / ε) * ((2 * α) / ε)) =
            Real.exp (-(2 * α) * (τ - s) / ε) := by
          have hε0 : ε ≠ 0 := hεpos.ne'
          have hα0 : 2 * α ≠ 0 := (mul_pos two_pos hα).ne'
          field_simp
        exact ((hlin.exp).const_mul (ε / (2 * α))).congr_deriv hexp_eq
      have hftc_exp := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 τ)
      rw [hftc_exp]
      simp only [sub_self, mul_zero, zero_div, Real.exp_zero, mul_one, sub_zero]
      have hnn : 0 ≤ (ε / (2 * α)) * Real.exp (-(2 * α) * τ / ε) :=
        mul_nonneg (by positivity) (Real.exp_nonneg _)
      linarith
    refine hnorm_le.trans ?_
    rw [intervalIntegral.integral_const_mul]
    calc M_rhs * (∫ s in (0 : ℝ)..τ, Real.exp (-(2 * α) * (τ - s) / ε))
        ≤ M_rhs * (ε / (2 * α)) := mul_le_mul_of_nonneg_left hint_exp hM_rhs_nn
      _ = (K_tr * K * MS / (2 * α)) * m r ^ 2 + (K_tr * K * MP / (2 * α)) * ε := by
          have hε0 : ε ≠ 0 := hεpos.ne'
          have hα0 : 2 * α ≠ 0 := (mul_pos two_pos hα).ne'
          dsimp only [M_rhs]
          field_simp
      _ ≤ A_boot * m r ^ 2 + B_boot * ε := by
          have h1 : K_tr * K * MS / (2 * α) ≤ A_boot := by simp [A_boot]
          have h2 : K_tr * K * MP / (2 * α) ≤ B_boot := by simp [B_boot]
          nlinarith [sq_nonneg (m r), hεpos]
  have hboot := ivt_quadratic_bootstrap hm_cont hm0 (mul_pos hB_boot hεpos) hsmall_boot hm_ineq
  intro τ hτ
  have hEτ : ‖E τ‖ ≤ m τ :=
    le_csSup ((isCompact_Icc (a := 0) (b := τ)).image_of_continuousOn
      (hE_cont.norm.mono (Icc_subset_Icc_right hτ.2))).bddAbove ⟨τ, ⟨hτ.1, le_rfl⟩, rfl⟩
  linarith [hEτ, (hboot τ hτ).le]

/-- **Uniform `O(ε)` closeness of `P_a(·, ε)` to the frozen-time stabilizing CARE family
`P_{a,0}`**: dual time-reversed counterpart of `Matrix.norm_epsRiccati_negSemidef_sub_le`
for `P_a(1) = P_{a,0}(1)`. -/
theorem norm_epsRiccati_posSemidef_sub_le [DecidableEq n] {A Q P_a0 : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    (hA : ContDiffOn ℝ 1 A (Icc (0 : ℝ) 1)) (hB : ContDiffOn ℝ 1 B (Icc (0 : ℝ) 1))
    (hR : ContDiffOn ℝ 1 R (Icc (0 : ℝ) 1)) (hQ : ContDiffOn ℝ 1 Q (Icc (0 : ℝ) 1))
    (hPa0_diff : ContDiffOn ℝ 1 P_a0 (Icc (0 : ℝ) 1))
    (hR_pd : ∀ τ ∈ Icc (0 : ℝ) 1, (R τ).PosDef)
    (hPa0 : ∀ τ ∈ Icc (0 : ℝ) 1, IsStabilizingCARE (A τ) (B τ) (R τ) (Q τ) (P_a0 τ)) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧
      ∀ {ε : ℝ}, ε ∈ Ioc 0 ε₀ → ∀ {P_a : ℝ → Matrix n n ℝ},
        P_a 1 = P_a0 1 →
        IsDifferentialRiccatiSolOn A B (fun τ ↦ (R τ)⁻¹) Q P_a (Icc 0 1) ε →
        (∀ τ ∈ Icc (0 : ℝ) 1, (P_a τ).IsSymm) →
        ∀ τ ∈ Icc (0 : ℝ) 1, ‖P_a τ - P_a0 τ‖ ≤ C * ε := by
  have hrev_cd : ContDiff ℝ 1 (fun s : ℝ ↦ 1 - s) := contDiff_const.sub contDiff_id
  have hmaps : MapsTo (fun s : ℝ ↦ 1 - s) (Icc 0 1) (Icc 0 1) :=
    fun s hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩
  have hA_rev : ContDiffOn ℝ 1 (fun s ↦ -A (1 - s)) (Icc 0 1) :=
    (hA.comp hrev_cd.contDiffOn hmaps).neg
  have hB_rev : ContDiffOn ℝ 1 (fun s ↦ -B (1 - s)) (Icc 0 1) :=
    (hB.comp hrev_cd.contDiffOn hmaps).neg
  have hR_rev : ContDiffOn ℝ 1 (fun s ↦ R (1 - s)) (Icc 0 1) :=
    hR.comp hrev_cd.contDiffOn hmaps
  have hQ_rev : ContDiffOn ℝ 1 (fun s ↦ Q (1 - s)) (Icc 0 1) :=
    hQ.comp hrev_cd.contDiffOn hmaps
  have hPb0_rev : ContDiffOn ℝ 1 (fun s ↦ -P_a0 (1 - s)) (Icc 0 1) :=
    (hPa0_diff.comp hrev_cd.contDiffOn hmaps).neg
  obtain ⟨ε₀, C, hε₀, hC, hbound⟩ := norm_epsRiccati_negSemidef_sub_le hA_rev hB_rev hR_rev
    hQ_rev hPb0_rev (fun s hs ↦ hR_pd (1 - s) (hmaps hs))
    (fun s hs ↦ by
      rw [isAntiStabilizingCARE_iff_isStabilizingCARE_neg]
      simpa only [neg_neg] using hPa0 (1 - s) (hmaps hs))
  refine ⟨ε₀, C, hε₀, hC, fun {ε} hε {P_a} hPa1 hPa_sol hPa_symm τ hτ ↦ ?_⟩
  let P_rev : ℝ → Matrix n n ℝ := fun s ↦ -P_a (1 - s)
  have hPrev_sol : IsDifferentialRiccatiSolOn (fun s ↦ -A (1 - s)) (fun s ↦ -B (1 - s))
      (fun s ↦ (R (1 - s))⁻¹) (fun s ↦ Q (1 - s)) P_rev (Icc 0 1) ε := by
    intro s hs
    have hsub : HasDerivWithinAt (fun r : ℝ ↦ 1 - r) (-1) (Icc 0 1) s :=
      (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv
        (zero_sub 1)).hasDerivWithinAt
    have hd := ((hPa_sol (1 - s) (hmaps hs)).scomp s hsub hmaps).neg
    refine hd.congr_deriv ?_
    simp only [P_rev, careResidual_def, transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, smul_neg, neg_one_smul]
  have h1τ : 1 - τ ∈ Icc (0 : ℝ) 1 := hmaps hτ
  have hdiff_eq : P_a τ - P_a0 τ = -(P_rev (1 - τ) - (-P_a0 (1 - (1 - τ)))) := by
    simp [P_rev]; abel
  rw [hdiff_eq, norm_neg]
  exact hbound hε (by simp [P_rev, hPa1]) hPrev_sol
    (fun s hs ↦ by simpa [P_rev] using (hPa_symm (1 - s) (hmaps hs)).neg) (1 - τ) h1τ

end FastRiccatiCloseness

end Matrix
