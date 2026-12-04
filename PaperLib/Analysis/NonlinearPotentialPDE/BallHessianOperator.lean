/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeDuality
public import PaperLib.Analysis.NonlinearPotentialPDE.BallRotationGeometry

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The $k$-Hessian Operator on the Space of Bilinear Forms and Trudinger's Gradient Bound

This module develops the functional-analytic and algebraic interface of the $k$-Hessian operator
$F_k(B) := S_k(\mathrm{symMat}(B))^{1/k}$ on the full space of continuous bilinear forms
`Bilin := E →L[ℝ] E →L[ℝ] ℝ` over $E = \mathbb{R}^{n+1}$, together with the coordinate-free
Trudinger interior gradient estimate:

1. **Symmetrized operator on `Bilin`**: `symMat`, open convex cone `kHessianCone k`,
   smoothness `contDiffOn_kHessianRoot`, concavity `concaveOn_kHessianRoot`, orthogonal invariance
   `kHessianRoot_conjBilin`, gradient `gradMat_kHessianRoot`, Euler identity
   `trace_gradMat_kHessianRoot_mul_self`, and trace lower bound `trace_gradMat_kHessianRoot_ge_one`.
2. **Maclaurin deletion bound & uniform ellipticity**: `abs_eigenvalues_le_of_entry_le`,
   `elemSymmMatrix_le_mul_pred`, and `exists_kHessianSubCone_uniformElliptic` on the open convex
   sub-cone `kHessianSubCone k c R`.
3. **Block expansion of $S_k$**: `elemSymmMatrix_subMat0_eq_newtonTensor_zero`,
   `isStrictKAdmissibleMatrix_subMat0`, and the exact bordered-matrix identity
   `elemSymmMatrix_block_decomp` for $2 \le k \le n + 1$.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "Bilin" => (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
  EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)

/-! ### 1. Symmetrized Matrix, Open Gårding Cone, and Smooth Concave $k$-Hessian Operator -/

/-- Symmetrized coordinate matrix of a continuous bilinear form `B : Bilin`. -/
@[expose] def symMat (B : Bilin) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => (1 / 2 : ℝ) *
    (B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))

theorem symMat_apply (B : Bilin) (i j : Fin (n + 1)) :
    symMat B i j = (1 / 2 : ℝ) *
      (B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) := rfl

theorem symMat_isHermitian (B : Bilin) : (symMat B).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, symMat, Matrix.of_apply]
  ring

theorem symMat_apply_of_symm {B : Bilin} (hB : ∀ a b : E, B a b = B b a) (i j : Fin (n + 1)) :
    symMat B i j = B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  simp only [symMat, Matrix.of_apply, hB (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]
  ring

@[simp] theorem symMat_add (B₁ B₂ : Bilin) : symMat (B₁ + B₂) = symMat B₁ + symMat B₂ := by
  ext i j
  simp only [symMat, Matrix.of_apply, Matrix.add_apply, _root_.add_apply]
  ring

@[simp] theorem symMat_smul (c : ℝ) (B : Bilin) : symMat (c • B) = c • symMat B := by
  ext i j
  simp only [symMat, Matrix.of_apply, Matrix.smul_apply, _root_.smul_apply, smul_eq_mul]
  ring

theorem abs_symMat_apply_le (B : Bilin) (i j : Fin (n + 1)) : |symMat B i j| ≤ ‖B‖ := by
  have he : ∀ a : Fin (n + 1), ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := fun a => by
    simp [PiLp.norm_single]
  have h1 : |B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ ‖B‖ := by
    rw [← Real.norm_eq_abs]
    calc ‖B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
        ≤ ‖B (EuclideanSpace.single i 1)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖B‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) * 1 := by
          rw [he j]
          exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) zero_le_one
      _ = ‖B‖ := by rw [he i, mul_one, mul_one]
  have h2 : |B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)| ≤ ‖B‖ := by
    rw [← Real.norm_eq_abs]
    calc ‖B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)‖
        ≤ ‖B (EuclideanSpace.single j 1)‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖B‖ * ‖EuclideanSpace.single j (1 : ℝ)‖) * 1 := by
          rw [he i]
          exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) zero_le_one
      _ = ‖B‖ := by rw [he j, mul_one, mul_one]
  simp only [symMat, Matrix.of_apply]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have htri := abs_add_le (B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))
  linarith only [h1, h2, htri]

theorem symMat_hessianMatrix {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    symMat (_root_.fderiv ℝ (_root_.fderiv ℝ u) x) = euclidHessian u x := by
  ext i j
  have hsym := hu.isSymmSndFDerivAt (by simp)
    (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))
  have h1 : _root_.fderiv ℝ (fun y => _root_.fderiv ℝ u y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) =
      _root_.fderiv ℝ (_root_.fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by
    have hfd : HasFDerivAt (_root_.fderiv ℝ u) (_root_.fderiv ℝ (_root_.fderiv ℝ u) x) x :=
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp := hfd.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) x)
    rw [hcomp.fderiv]
    simp
  rw [symMat, Matrix.of_apply, euclidHessian_apply, h1, hsym]
  ring

/-- Orthogonal matrix representing a linear isometry equivalence `Q : E ≃ₗᵢ[ℝ] E` in the standard
basis. -/
private def orthMat (Q : E ≃ₗᵢ[ℝ] E) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => Q (EuclideanSpace.single j 1) i

private theorem orthMat_transpose_mul (Q : E ≃ₗᵢ[ℝ] E) : (orthMat Q)ᵀ * orthMat Q = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, orthMat, Matrix.of_apply, Matrix.one_apply]
  have h1 : ∑ i : Fin (n + 1), Q (EuclideanSpace.single a 1) i * Q (EuclideanSpace.single b 1) i =
      ⟪Q (EuclideanSpace.single a 1), Q (EuclideanSpace.single b 1)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [h1, Q.inner_map_map]
  by_cases hab : a = b
  · subst hab
    rw [real_inner_self_eq_norm_sq, PiLp.norm_single]
    simp
  · rw [EuclideanSpace.inner_single_left]
    simp [hab]

private theorem symMat_conjBilin (Q : E ≃ₗᵢ[ℝ] E) (B : Bilin) :
    symMat (conjBilin Q B) = (orthMat Q)ᵀ * symMat B * orthMat Q := by
  have hexp : ∀ u v : E, B u v = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      u i * v j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun u v => by
    conv_lhs =>
      rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr u,
        ← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr v]
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, map_sum, map_smul,
      _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  ext a b
  simp only [symMat, Matrix.of_apply, conjBilin_apply, Matrix.mul_apply, Matrix.transpose_apply,
    orthMat]
  rw [hexp (Q (EuclideanSpace.single a 1)) (Q (EuclideanSpace.single b 1)),
    hexp (Q (EuclideanSpace.single b 1)) (Q (EuclideanSpace.single a 1))]
  have hL : (1 / 2 : ℝ) *
      ((∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          Q (EuclideanSpace.single a 1) i * Q (EuclideanSpace.single b 1) j *
            B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          Q (EuclideanSpace.single b 1) i * Q (EuclideanSpace.single a 1) j *
            B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      ∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
        Q (EuclideanSpace.single a 1) i *
          ((1 / 2 : ℝ) * (B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))) *
          Q (EuclideanSpace.single b 1) j := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    conv_lhs =>
      arg 1
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hR : ∑ j : Fin (n + 1),
      (∑ i : Fin (n + 1), Q (EuclideanSpace.single a 1) i *
        ((1 / 2 : ℝ) * (B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)))) *
        Q (EuclideanSpace.single b 1) j =
      ∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
        Q (EuclideanSpace.single a 1) i *
          ((1 / 2 : ℝ) * (B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))) *
          Q (EuclideanSpace.single b 1) j :=
    Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
  exact hL.trans hR.symm

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (t : ℝ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t :=
  map_sum (Polynomial.evalRingHom t) f s

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m :=
  map_sum (Polynomial.lcoeff ℝ m) f s

private lemma prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hih hs0 (ha0.trans hag)

private theorem prod_add_eq_sum_esymm {ι : Type*} (s : Finset ι) (μ : ι → ℝ) (t : ℝ) :
    ∏ j ∈ s, (t + μ j) =
      ∑ m ∈ Finset.range (s.card + 1),
        (∑ u ∈ s.powersetCard m, ∏ j ∈ u, μ j) * t ^ (s.card - m) := by
  classical
  rw [Finset.prod_add]
  have h1 : ∑ u ∈ s.powerset, (∏ _j ∈ u, t) * (∏ j ∈ s \ u, μ j) =
      ∑ u ∈ s.powerset, (∏ j ∈ u, μ j) * t ^ (s.card - u.card) := by
    refine Finset.sum_bij (fun u _ => s \ u) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_powerset.2 Finset.sdiff_subset
    · intro u₁ hu₁ u₂ hu₂ h
      have h1 := Finset.mem_powerset.1 hu₁
      have h2 := Finset.mem_powerset.1 hu₂
      rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, h]
    · intro u hu
      exact ⟨s \ u, Finset.mem_powerset.2 Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hu)⟩
    · intro u hu
      have hsub := Finset.mem_powerset.1 hu
      rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.2 hsub,
        Nat.sub_sub_self (Finset.card_le_card hsub), mul_comm]
  rw [h1]
  have hpart : s.powerset = (Finset.range (s.card + 1)).biUnion (fun m => s.powersetCard m) := by
    ext u
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun hu => ⟨u.card, Nat.lt_succ_of_le (Finset.card_le_card hu), hu, rfl⟩,
      fun ⟨_, _, hu, _⟩ => hu⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_powersetCard.1 hu).2]
  · intro m₁ _ m₂ _ hne
    exact Finset.disjoint_left.2 fun u h₁ h₂ =>
      hne ((Finset.mem_powersetCard.1 h₁).2.symm.trans (Finset.mem_powersetCard.1 h₂).2)

private theorem contDiff_symMat_apply (i j : Fin (n + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun B : Bilin => symMat B i j) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun B : Bilin => B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)))).contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun B : Bilin => B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ)))).contDiff
  exact contDiff_const.mul (h1.add h2)

private theorem contDiff_coeff_finset_prod {ι : Type*} (s : Finset ι)
    (P : ι → Bilin → Polynomial ℝ)
    (hP : ∀ i ∈ s, ∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun B => (P i B).coeff m)) :
    ∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun B => (∏ i ∈ s, P i B).coeff m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m
    simpa using (contDiff_const (c := (1 : Polynomial ℝ).coeff m))
  | @insert a s ha ih =>
    intro m
    have heq : (fun B => (∏ i ∈ insert a s, P i B).coeff m) =
        fun B => ∑ p ∈ Finset.antidiagonal m,
          (P a B).coeff p.1 * (∏ i ∈ s, P i B).coeff p.2 := funext fun B => by
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [heq]
    refine ContDiff.sum fun p _ => (hP a (Finset.mem_insert_self a s) p.1).mul ?_
    exact ih (fun i hi => hP i (Finset.mem_insert_of_mem hi)) p.2

/-- `B ↦ S_k(symMat B)` is `C^∞` on the full space `Bilin`. -/
theorem contDiff_elemSymmMatrix_symMat (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun B : Bilin => elemSymmMatrix k (symMat B)) := by
  by_cases hk : k ≤ n + 1
  · have heq : (fun B : Bilin => elemSymmMatrix k (symMat B)) =
        fun B => (-1 : ℝ) ^ k * ∑ σ : Equiv.Perm (Fin (n + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (∏ i : Fin (n + 1), (symMat B).charmatrix (σ i) i).coeff (n + 1 - k) :=
      funext fun B => by
        rw [elemSymmMatrix_of_le hk, Matrix.charpoly, Matrix.det_apply']
        congr 1
        rw [poly_coeff_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hC : ((Equiv.Perm.sign σ : ℤ) : Polynomial ℝ) =
            Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) := by simp
        rw [hC, Polynomial.coeff_C_mul]
    rw [heq]
    refine contDiff_const.mul (ContDiff.sum fun σ _ => contDiff_const.mul ?_)
    refine contDiff_coeff_finset_prod Finset.univ
      (fun i B => (symMat B).charmatrix (σ i) i) (fun i _ m => ?_) (n + 1 - k)
    have hcm : (fun B : Bilin => ((symMat B).charmatrix (σ i) i).coeff m) =
        fun B => (if σ i = i then (Polynomial.X : Polynomial ℝ).coeff m else 0) -
          (if m = 0 then symMat B (σ i) i else 0) := funext fun B => by
      by_cases hσ : σ i = i
      · rw [hσ, Matrix.charmatrix_apply_eq, Polynomial.coeff_sub, Polynomial.coeff_C]
        simp
      · rw [Matrix.charmatrix_apply_ne (symMat B) (σ i) i hσ, Polynomial.coeff_neg,
          Polynomial.coeff_C]
        simp [hσ]
    rw [hcm]
    refine contDiff_const.sub ?_
    split_ifs
    · exact contDiff_symMat_apply (σ i) i
    · exact contDiff_const
  · have heq : (fun B : Bilin => elemSymmMatrix k (symMat B)) = fun _ => 0 :=
      funext fun B => elemSymmMatrix_of_gt (Nat.lt_of_not_ge hk) (symMat B)
    rw [heq]
    exact contDiff_const

/-- The open Gårding cone `Γ_k` in the full bilinear-form space `Bilin`. -/
@[expose] def kHessianCone (k : ℕ) : Set Bilin :=
  {B : Bilin | IsStrictKAdmPV k (symMat B)}

/-- The concave $1$-homogeneous $k$-Hessian operator `F_k(B) = S_k(symMat B)^{1/k}` on `Bilin`. -/
@[expose] def kHessianRoot (k : ℕ) (B : Bilin) : ℝ :=
  (elemSymmMatrix k (symMat B)) ^ ((1 : ℝ) / k)

@[simp] theorem mem_kHessianCone {k : ℕ} {B : Bilin} :
    B ∈ kHessianCone (n := n) k ↔ IsStrictKAdmPV k (symMat B) := Iff.rfl

@[simp] theorem kHessianRoot_apply (k : ℕ) (B : Bilin) :
    kHessianRoot k B = (elemSymmMatrix k (symMat B)) ^ ((1 : ℝ) / k) := rfl

theorem isOpen_kHessianCone (k : ℕ) : IsOpen (kHessianCone (n := n) k) := by
  have heq : kHessianCone (n := n) k =
      ⋂ j ∈ Finset.Icc 1 k, (fun B : Bilin => elemSymmMatrix j (symMat B)) ⁻¹' Ioi 0 := by
    ext B
    simp only [kHessianCone, Set.mem_ofPred, pv_isStrictKAdm_iff, symMat_isHermitian,
      true_and, Set.mem_iInter, Finset.mem_Icc, Set.mem_preimage, Set.mem_Ioi]
    exact ⟨fun h j hj => h j hj.1 hj.2, fun h j hj1 hjk => h j ⟨hj1, hjk⟩⟩
  rw [heq]
  exact isOpen_biInter_finset fun j _ =>
    isOpen_Ioi.preimage (contDiff_elemSymmMatrix_symMat j).continuous

theorem convex_kHessianCone {k : ℕ} (hkN : k ≤ n + 1) : Convex ℝ (kHessianCone (n := n) k) := by
  intro B₁ hB₁ B₂ hB₂ a b ha hb hab
  change IsStrictKAdmPV k (symMat (a • B₁ + b • B₂))
  rw [symMat_add, symMat_smul, symMat_smul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hB₂
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using hB₁
    · exact (hB₁.smul ha_pos).add hkN (hB₂.smul hb_pos)

theorem kHessianRoot_conjBilin (k : ℕ) (Q : E ≃ₗᵢ[ℝ] E) (B : Bilin) :
    kHessianRoot k (conjBilin Q B) = kHessianRoot k B := by
  simp only [kHessianRoot, symMat_conjBilin]
  rw [elemSymmMatrix_conj_orth k (orthMat_transpose_mul Q)]

theorem kHessianRoot_smul {k : ℕ} (hk1 : 1 ≤ k) {c : ℝ} (hc : 0 ≤ c) {B : Bilin}
    (hB : 0 ≤ elemSymmMatrix k (symMat B)) :
    kHessianRoot k (c • B) = c * kHessianRoot k B := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  simp only [kHessianRoot, symMat_smul, pvElemSymm_smul]
  rw [Real.mul_rpow (pow_nonneg hc k) hB, ← Real.rpow_natCast c k, ← Real.rpow_mul hc,
    mul_one_div_cancel hk_pos.ne', Real.rpow_one]

theorem concaveOn_kHessianRoot {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1) :
    ConcaveOn ℝ (kHessianCone (n := n) k) (kHessianRoot k) := by
  refine ⟨convex_kHessianCone hkN, fun B₁ hB₁ B₂ hB₂ a b ha hb hab => ?_⟩
  have ha_eq : a = 1 - b := by linarith
  have hb1 : b ≤ 1 := by linarith
  simp only [kHessianRoot, smul_eq_mul, symMat_add, symMat_smul, ha_eq]
  exact elemSymmMatrix_rpow_convex_comb hk1 hkN hB₁.isKAdmissible hB₂.isKAdmissible hb hb1

theorem contDiffOn_kHessianRoot {k : ℕ} (hk1 : 1 ≤ k) :
    ContDiffOn ℝ (⊤ : ℕ∞) (kHessianRoot (n := n) k) (kHessianCone k) := fun _ hB =>
  ((contDiff_elemSymmMatrix_symMat k).contDiffAt.rpow_const_of_ne
    (hB.2 k hk1 le_rfl).ne').contDiffWithinAt

theorem continuous_kHessianRoot (k : ℕ) : Continuous (kHessianRoot (n := n) k) :=
  (Real.continuous_rpow_const (by positivity)).comp (contDiff_elemSymmMatrix_symMat k).continuous

/-- Derivative of `B ↦ S_k(symMat B)` in coordinate direction `basisBilin i j` is
`newtonTensor (k - 1) (symMat B) i j`. -/
theorem gradMat_elemSymmMatrix_symMat {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1) (B : Bilin) :
    gradMat (fun M : Bilin => elemSymmMatrix k (symMat M)) B =
      newtonTensor (k - 1) (symMat B) := by
  ext i j
  rw [gradMat_apply]
  have hfd : HasFDerivAt (fun M : Bilin => elemSymmMatrix k (symMat M))
      (_root_.fderiv ℝ (fun M : Bilin => elemSymmMatrix k (symMat M)) B)
      (B + (0 : ℝ) • basisBilin i j) := by
    simpa using ((contDiff_elemSymmMatrix_symMat k).differentiable (by simp) B).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => B + t • basisBilin i j) (basisBilin i j) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) B).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const _)
  have hd1 := hfd.comp_hasDerivAt 0 hline
  have hd2 : HasDerivAt (fun t : ℝ => elemSymmMatrix k (symMat (B + t • basisBilin i j)))
      (newtonTensor (k - 1) (symMat B) * symMat (basisBilin i j)).trace 0 := by
    have heq : (fun t : ℝ => elemSymmMatrix k (symMat (B + t • basisBilin i j))) =
        fun t : ℝ => elemSymmMatrix k (symMat B + t • symMat (basisBilin i j)) :=
      funext fun t => by rw [symMat_add, symMat_smul]
    rw [heq]
    exact hasDerivAt_elemSymmMatrix hk1 hkN (symMat B) (symMat (basisBilin i j))
  have heq_tr := hd1.unique hd2
  rw [heq_tr]
  set T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := newtonTensor (k - 1) (symMat B)
  have hT_sym : ∀ a b : Fin (n + 1), T a b = T b a := fun a b => by
    have hH := newtonTensor_isHermitian (k - 1) (symMat_isHermitian B)
    have := congrFun (congrFun hH b) a
    simpa [Matrix.conjTranspose_apply] using this
  have hsb : ∀ a b : Fin (n + 1), symMat (basisBilin i j) a b =
      (1 / 2 : ℝ) * ((if a = i ∧ b = j then 1 else 0) + (if a = j ∧ b = i then 1 else 0)) := by
    intro a b
    have hs : ∀ p q : Fin (n + 1),
        (EuclideanSpace.single p (1 : ℝ) : E) q = if q = p then 1 else 0 := fun p q => by
      by_cases h : q = p
      · subst h; simp
      · simp [h]
    simp only [symMat, Matrix.of_apply, basisBilin_apply, hs]
    by_cases hai : a = i <;> by_cases hbj : b = j <;>
      by_cases haj : a = j <;> by_cases hbi : b = i
    all_goals simp_all [eq_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hsb]
  have hsum : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      T a b * ((1 / 2 : ℝ) * ((if b = i ∧ a = j then (1 : ℝ) else 0) +
        (if b = j ∧ a = i then (1 : ℝ) else 0))) =
      (1 / 2 : ℝ) * (T j i + T i j) := by
    have hsplit : ∀ a b : Fin (n + 1),
        T a b * ((1 / 2 : ℝ) * ((if b = i ∧ a = j then (1 : ℝ) else 0) +
          (if b = j ∧ a = i then (1 : ℝ) else 0))) =
        (1 / 2 : ℝ) * (if b = i ∧ a = j then T a b else 0) +
          (1 / 2 : ℝ) * (if b = j ∧ a = i then T a b else 0) := fun a b => by
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        (if b = i ∧ a = j then T a b else 0) = T j i := by
      simp [ite_and]
    have h2 : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        (if b = j ∧ a = i then T a b else 0) = T i j := by
      simp [ite_and]
    rw [h1, h2]; ring
  rw [hsum, hT_sym j i]; ring

/-- Explicit formula for the gradient matrix `gradMat (kHessianRoot k) B` on `kHessianCone k`. -/
theorem gradMat_kHessianRoot {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1) {B : Bilin}
    (hB : B ∈ kHessianCone (n := n) k) :
    gradMat (kHessianRoot k) B =
      (((1 : ℝ) / k) * (elemSymmMatrix k (symMat B)) ^ ((1 : ℝ) / k - 1)) •
        newtonTensor (k - 1) (symMat B) := by
  have hSk_pos : 0 < elemSymmMatrix k (symMat B) := hB.2 k hk1 le_rfl
  ext i j
  rw [gradMat_apply, Matrix.smul_apply, smul_eq_mul]
  have hfd_G : HasFDerivAt (kHessianRoot k) (_root_.fderiv ℝ (kHessianRoot k) B)
      (B + (0 : ℝ) • basisBilin i j) := by
    simpa using ((contDiffOn_kHessianRoot hk1).contDiffAt ((isOpen_kHessianCone k).mem_nhds hB)
      |>.differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => B + t • basisBilin i j) (basisBilin i j) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) B).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const _)
  have hd1 := hfd_G.comp_hasDerivAt 0 hline
  have hfd_S : HasFDerivAt (fun M : Bilin => elemSymmMatrix k (symMat M))
      (_root_.fderiv ℝ (fun M : Bilin => elemSymmMatrix k (symMat M)) B)
      (B + (0 : ℝ) • basisBilin i j) := by
    simpa using ((contDiff_elemSymmMatrix_symMat k).differentiable (by simp) B).hasFDerivAt
  have hdS := hfd_S.comp_hasDerivAt 0 hline
  have hrpow : HasDerivAt (fun x : ℝ => x ^ ((1 : ℝ) / k))
      (((1 : ℝ) / k) * (elemSymmMatrix k (symMat B)) ^ ((1 : ℝ) / k - 1))
      (elemSymmMatrix k (symMat (B + (0 : ℝ) • basisBilin i j))) := by
    simpa using Real.hasDerivAt_rpow_const (p := (1 : ℝ) / k) (Or.inl hSk_pos.ne')
  have hd_rpow := hrpow.comp (0 : ℝ) hdS
  have heq := hd1.unique hd_rpow
  have hgradS : _root_.fderiv ℝ (fun M : Bilin => elemSymmMatrix k (symMat M)) B (basisBilin i j) =
      newtonTensor (k - 1) (symMat B) i j := by
    rw [← gradMat_apply, gradMat_elemSymmMatrix_symMat hk1 hkN]
  rw [heq, hgradS]

theorem gradMat_kHessianRoot_isHermitian {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1) {B : Bilin}
    (hB : B ∈ kHessianCone (n := n) k) :
    (gradMat (kHessianRoot k) B).IsHermitian := by
  rw [gradMat_kHessianRoot hk1 hkN hB, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    star_trivial, (newtonTensor_isHermitian (k - 1) (symMat_isHermitian B)).eq]

theorem gradMat_kHessianRoot_posDef {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1) {B : Bilin}
    (hB : B ∈ kHessianCone (n := n) k) :
    (gradMat (kHessianRoot k) B).PosDef := by
  have hHerm := gradMat_kHessianRoot_isHermitian hk1 hkN hB
  rw [gradMat_kHessianRoot hk1 hkN hB] at hHerm ⊢
  have hSk_pos : 0 < elemSymmMatrix k (symMat B) := hB.2 k hk1 le_rfl
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  set c : ℝ := ((1 : ℝ) / k) * (elemSymmMatrix k (symMat B)) ^ ((1 : ℝ) / k - 1)
  have hc_pos : 0 < c :=
    mul_pos (div_pos one_pos hk_pos) (Real.rpow_pos_of_pos hSk_pos _)
  have hpd := newtonTensor_posDef hk1 hkN hB
  refine ⟨hHerm, fun x hx => ?_⟩
  have hsum : (x.sum fun i xi => x.sum fun j xj =>
      star xi * (c • newtonTensor (k - 1) (symMat B)) i j * xj) =
      c * (x.sum fun i xi => x.sum fun j xj =>
        star xi * newtonTensor (k - 1) (symMat B) i j * xj) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  exact mul_pos hc_pos (hpd.2 hx)

/-- Euler $1$-homogeneity identity:
`tr(gradMat (kHessianRoot k) B * symMat B) = kHessianRoot k B`. -/
theorem trace_gradMat_kHessianRoot_mul_self {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1) {B : Bilin}
    (hB : B ∈ kHessianCone (n := n) k) :
    (gradMat (kHessianRoot k) B * symMat B).trace = kHessianRoot k B := by
  have hSk_pos : 0 < elemSymmMatrix k (symMat B) := hB.2 k hk1 le_rfl
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [gradMat_kHessianRoot hk1 hkN hB, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    trace_newtonTensor_mul_self hk1 hkN, kHessianRoot, Real.rpow_sub_one hSk_pos.ne']
  field_simp [hk_ne, hSk_pos.ne']

private theorem elemSymmMatrix_diagonal {m : ℕ} (r : ℕ) (lam : Fin m → ℝ) :
    elemSymmMatrix r (Matrix.diagonal lam) =
      ((Finset.univ : Finset (Fin m)).powersetCard r).sum fun t => t.prod lam := by
  by_cases hr : r ≤ m
  · let p₁ : Polynomial ℝ :=
      ∑ j ∈ Finset.range (m + 1),
        Polynomial.C (elemSymmMatrix j (Matrix.diagonal lam)) * Polynomial.X ^ (m - j)
    let p₂ : Polynomial ℝ :=
      ∑ j ∈ Finset.range (m + 1),
        Polynomial.C (((Finset.univ : Finset (Fin m)).powersetCard j).sum fun t => t.prod lam) *
          Polynomial.X ^ (m - j)
    have heval : ∀ t : ℝ, p₁.eval t = p₂.eval t := fun t => by
      have h1 : p₁.eval t = (t • (1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.diagonal lam).det := by
        simp only [p₁, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        exact (det_smul_one_add_eq_sum (Matrix.diagonal lam) t).symm
      have h2 : p₂.eval t = ∏ j : Fin m, (t + lam j) := by
        simp only [p₂, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        have := prod_add_eq_sum_esymm (Finset.univ : Finset (Fin m)) lam t
        simpa using this.symm
      have hmat : t • (1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.diagonal lam =
          Matrix.diagonal (fun j => t + lam j) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [h1, h2, hmat, Matrix.det_diagonal]
    have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff (m - r)) (Polynomial.funext heval)
    have hcm : ∀ f : ℕ → ℝ,
        (∑ j ∈ Finset.range (m + 1), Polynomial.C (f j) * Polynomial.X ^ (m - j)).coeff (m - r) =
          f r := fun f => by
      rw [poly_coeff_sum, Finset.sum_eq_single r]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro j hj hjr
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hne : m - r ≠ m - j := by omega
        simp [hne]
      · intro hr'; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hr)) hr'
    dsimp only [p₁, p₂] at hcoeff
    rw [hcm, hcm] at hcoeff
    exact hcoeff
  · rw [elemSymmMatrix_of_gt (Nat.lt_of_not_ge hr)]
    have hemp : (Finset.univ : Finset (Fin m)).powersetCard r = ∅ :=
      Finset.powersetCard_eq_empty.2 (by simpa using Nat.lt_of_not_ge hr)
    simp [hemp]

private theorem esymmErase_eq_sum {m : ℕ} (r : ℕ) (lam : Fin m → ℝ) (i : Fin m) :
    esymmErase r lam i = ((Finset.univ.erase i).powersetCard r).sum fun t => t.prod lam := rfl

private theorem esymmErase_zero_eq {m : ℕ} (lam : Fin m → ℝ) (i : Fin m) :
    esymmErase 0 lam i = 1 := by
  have h := congrFun (congrFun (newtonTensor_diagonal 0 lam) i) i
  simpa [newtonTensor_zero] using h.symm

private theorem elemSymmMatrix_diag_succ_eq {m : ℕ} (r : ℕ) (lam : Fin m → ℝ) (i : Fin m) :
    elemSymmMatrix (r + 1) (Matrix.diagonal lam) =
      lam i * esymmErase r lam i + esymmErase (r + 1) lam i := by
  have h := congrFun (congrFun (newtonTensor_succ r (Matrix.diagonal lam)) i) i
  rw [newtonTensor_diagonal, newtonTensor_diagonal, Matrix.diagonal_mul_diagonal] at h
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.diagonal_apply_eq] at h
  linarith only [h]

/-- Universal trace lower bound: `1 ≤ tr(gradMat (kHessianRoot k) B)` for every
`B ∈ kHessianCone k`. -/
theorem trace_gradMat_kHessianRoot_ge_one {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1) {B : Bilin}
    (hB : B ∈ kHessianCone (n := n) k) :
    1 ≤ (gradMat (kHessianRoot k) B).trace := by
  have hSk_pos : 0 < elemSymmMatrix k (symMat B) := hB.2 k hk1 le_rfl
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have h1_adm : IsKAdmissibleMatrix k (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    (pv_isStrictKAdm_one hkN).isKAdmissible
  have hge := trace_newtonTensor_mul_ge_rpow hk1 hkN hB h1_adm
  rw [Matrix.mul_one] at hge
  have hS1_ge : (1 : ℝ) ≤ elemSymmMatrix k (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
    have hdiag :
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = Matrix.diagonal (fun _ => (1 : ℝ)) := by
      ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
    rw [hdiag, elemSymmMatrix_diagonal]
    have heval : ∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard k,
        ∏ _i ∈ s, (1 : ℝ) = (Nat.choose (n + 1) k : ℝ) := by
      simp [Finset.card_powersetCard]
    rw [heval]
    exact_mod_cast Nat.choose_pos hkN
  have hS1_rpow : (1 : ℝ) ≤ (elemSymmMatrix k (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) ^
      ((1 : ℝ) / k) := Real.one_le_rpow hS1_ge (by positivity)
  have hcoeff_pos : 0 < ((1 : ℝ) / k) * (elemSymmMatrix k (symMat B)) ^ ((1 : ℝ) / k - 1) :=
    mul_pos (div_pos one_pos hk_pos) (Real.rpow_pos_of_pos hSk_pos _)
  rw [gradMat_kHessianRoot hk1 hkN hB, Matrix.trace_smul, smul_eq_mul]
  have hexp : ((1 : ℝ) / k - 1) + ((k : ℝ) - 1) / k = 0 := by
    field_simp [hk_pos.ne']; ring
  have hmul_one : (((1 : ℝ) / k) * (elemSymmMatrix k (symMat B)) ^ ((1 : ℝ) / k - 1)) *
      ((k : ℝ) * (elemSymmMatrix k (symMat B)) ^ (((k : ℝ) - 1) / k)) = 1 := by
    calc (((1 : ℝ) / k) * (elemSymmMatrix k (symMat B)) ^ ((1 : ℝ) / k - 1)) *
          ((k : ℝ) * (elemSymmMatrix k (symMat B)) ^ (((k : ℝ) - 1) / k))
        = ((1 : ℝ) / k * k) * ((elemSymmMatrix k (symMat B)) ^ ((1 : ℝ) / k - 1) *
            (elemSymmMatrix k (symMat B)) ^ (((k : ℝ) - 1) / k)) := by ring
      _ = 1 * (elemSymmMatrix k (symMat B)) ^ (((1 : ℝ) / k - 1) + ((k : ℝ) - 1) / k) := by
          rw [one_div_mul_cancel hk_pos.ne', ← Real.rpow_add hSk_pos]
      _ = 1 := by rw [hexp, Real.rpow_zero, mul_one]
  calc (1 : ℝ) ≤ (elemSymmMatrix k (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) ^ ((1 : ℝ) / k) :=
        hS1_rpow
    _ = (((1 : ℝ) / k) * (elemSymmMatrix k (symMat B)) ^ ((1 : ℝ) / k - 1)) *
          ((k : ℝ) * (elemSymmMatrix k (symMat B)) ^ (((k : ℝ) - 1) / k) *
            (elemSymmMatrix k (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) ^ ((1 : ℝ) / k)) := by
        rw [← mul_assoc, hmul_one, one_mul]
    _ ≤ (((1 : ℝ) / k) * (elemSymmMatrix k (symMat B)) ^ ((1 : ℝ) / k - 1)) *
          (newtonTensor (k - 1) (symMat B)).trace :=
        mul_le_mul_of_nonneg_left hge hcoeff_pos.le

/-! ### 2. Spectral Bounds, Maclaurin Deletion Inequality, and Uniform Ellipticity -/

/-- Every eigenvalue of a real symmetric `m × m` matrix with entries bounded by `M` satisfies
`|λ_i| ≤ m * M`. -/
theorem abs_eigenvalues_le_of_entry_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ r c : Fin m, |A r c| ≤ M) (i : Fin m) :
    |hA.eigenvalues i| ≤ (m : ℝ) * M := by
  let v : EuclideanSpace ℝ (Fin m) := hA.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hv_sq : ∑ r : Fin m, (v r) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    simp only [Real.norm_eq_abs, sq_abs, hv_norm, one_pow] at h
    exact h.symm
  have hmul : A *ᵥ v.ofLp = hA.eigenvalues i • v.ofLp := hA.mulVec_eigenvectorBasis i
  have hval : hA.eigenvalues i = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
    rw [hmul, dotProduct_smul, smul_eq_mul]
    have hdot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      simp only [dotProduct, ← sq, hv_sq]
    rw [hdot, mul_one]
  rw [hval]
  have hcs : (∑ r : Fin m, |v r|) ^ 2 ≤ (m : ℝ) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ => (1 : ℝ)) (fun r => |v r|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs, hv_sq] at h
    exact h
  have hquad : |v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)| ≤ M * (∑ r : Fin m, |v r|) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    calc |∑ r : Fin m, ∑ c : Fin m, v r * (A r c * v c)|
        ≤ ∑ r : Fin m, ∑ c : Fin m, |v r * (A r c * v c)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ r : Fin m, ∑ c : Fin m, M * (|v r| * |v c|) := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => ?_
          rw [abs_mul, abs_mul]
          calc |v r| * (|A r c| * |v c|) = |A r c| * (|v r| * |v c|) := by ring
            _ ≤ M * (|v r| * |v c|) :=
                mul_le_mul_of_nonneg_right (hbd r c) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = M * (∑ r : Fin m, |v r|) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  calc |v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)| ≤ M * (∑ r : Fin m, |v r|) ^ 2 := hquad
    _ ≤ M * (m : ℝ) := mul_le_mul_of_nonneg_left hcs hM
    _ = (m : ℝ) * M := mul_comm _ _

/-- **Unified Maclaurin deletion inequality**: if `2 ≤ k`, `k - 1 ≤ m`, `A ∈ Γ_{k-1}(ℝ^m)`, and
every eigenvalue of `A` has `|λ_i| ≤ M` (`0 ≤ M`), then `S_k(A) ≤ m * M * S_{k-1}(A)`. -/
theorem elemSymmMatrix_le_mul_pred {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k - 1 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsStrictKAdmPV (k - 1) A)
    {M : ℝ} (hM : 0 ≤ M) (heig : ∀ i : Fin m, |hA.1.eigenvalues i| ≤ M) :
    elemSymmMatrix k A ≤ (m : ℝ) * M * elemSymmMatrix (k - 1) A := by
  have hSk1_pos : 0 < elemSymmMatrix (k - 1) A := hA.2 (k - 1) (by omega) le_rfl
  by_cases hkm' : k ≤ m
  · by_cases hSk_pos : 0 < elemSymmMatrix k A
    · have hAk : IsStrictKAdmPV k A := by
        refine ⟨hA.1, fun j hj1 hjk => ?_⟩
        rcases eq_or_lt_of_le hjk with rfl | hlt
        · exact hSk_pos
        · exact hA.2 j hj1 (by omega)
      have hCk_pos : (0 : ℝ) < (Nat.choose m k : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hkm')
      have hCk1_pos : (0 : ℝ) < (Nat.choose m (k - 1) : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hkm)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
      set pk : ℝ := elemSymmMatrix k A / (Nat.choose m k : ℝ)
      set pk1 : ℝ := elemSymmMatrix (k - 1) A / (Nat.choose m (k - 1) : ℝ)
      have hpk_pos : 0 < pk := div_pos hSk_pos hCk_pos
      have hpk1_pos : 0 < pk1 := div_pos hSk1_pos hCk1_pos
      have hmac1 : pk ^ ((1 : ℝ) / k) ≤ pk1 ^ ((1 : ℝ) / (k - 1 : ℕ)) :=
        maclaurin_ineq_strict (by omega) (by omega) hkm' hAk
      have hmac2 : pk1 ^ ((1 : ℝ) / (k - 1 : ℕ)) ≤ elemSymmMatrix 1 A / (Nat.choose m 1 : ℝ) := by
        simpa using maclaurin_ineq_strict (j := 1) le_rfl (by omega) hkm hA
      have hS1_le : elemSymmMatrix 1 A / (Nat.choose m 1 : ℝ) ≤ M := by
        rw [Nat.choose_one_right, elemSymmMatrix_eq_esymm_eigenvalues_pub hA.1]
        have hsum : ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard 1,
            ∏ i ∈ s, hA.1.eigenvalues i = ∑ i : Fin m, hA.1.eigenvalues i := by
          rw [Finset.powersetCard_one, Finset.sum_map]
          simp
        rw [hsum, div_le_iff₀ hm_pos]
        calc ∑ i : Fin m, hA.1.eigenvalues i
            ≤ ∑ i : Fin m, |hA.1.eigenvalues i| := Finset.sum_le_sum fun i _ => le_abs_self _
          _ ≤ ∑ _i : Fin m, M := Finset.sum_le_sum fun i _ => heig i
          _ = M * (m : ℝ) := by simp [mul_comm]
      have hpk1_root_le : pk1 ^ ((1 : ℝ) / (k - 1 : ℕ)) ≤ M := hmac2.trans hS1_le
      have hpk_le : pk ≤ pk1 * M := by
        have hpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hpk_pos _).le hmac1
          (Nat.cast_nonneg k)
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have hL : (pk ^ ((1 : ℝ) / k)) ^ (k : ℝ) = pk := by
          rw [← Real.rpow_mul hpk_pos.le, one_div_mul_cancel hk_ne, Real.rpow_one]
        have hR : (pk1 ^ ((1 : ℝ) / (k - 1 : ℕ))) ^ (k : ℝ) =
            pk1 * pk1 ^ ((1 : ℝ) / (k - 1 : ℕ)) := by
          rw [← Real.rpow_mul hpk1_pos.le]
          have hexp : (1 : ℝ) / (k - 1 : ℕ) * (k : ℝ) = 1 + (1 : ℝ) / (k - 1 : ℕ) := by
            have hk1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
            have hcast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ k)]; ring
            rw [hcast]; field_simp [hk1_ne]
          rw [hexp, Real.rpow_add hpk1_pos, Real.rpow_one]
        rw [hL, hR] at hpow
        exact hpow.trans (mul_le_mul_of_nonneg_left hpk1_root_le hpk1_pos.le)
      have hchoose_le : (Nat.choose m k : ℝ) ≤ (m : ℝ) * (Nat.choose m (k - 1) : ℝ) := by
        have hnat : Nat.choose m k ≤ m * Nat.choose m (k - 1) := by
          have hid := Nat.choose_succ_right_eq m (k - 1)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hid
          calc Nat.choose m k ≤ Nat.choose m k * k := Nat.le_mul_of_pos_right _ (by omega)
            _ = Nat.choose m (k - 1) * (m - (k - 1)) := hid
            _ ≤ Nat.choose m (k - 1) * m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            _ = m * Nat.choose m (k - 1) := Nat.mul_comm _ _
        exact_mod_cast hnat
      have hmul := mul_le_mul_of_nonneg_right hpk_le hCk_pos.le
      rw [div_mul_cancel₀ _ hCk_pos.ne'] at hmul
      calc elemSymmMatrix k A ≤ pk1 * M * (Nat.choose m k : ℝ) := hmul
        _ ≤ pk1 * M * ((m : ℝ) * (Nat.choose m (k - 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left hchoose_le (mul_nonneg hpk1_pos.le hM)
        _ = (m : ℝ) * M * elemSymmMatrix (k - 1) A := by
            simp only [pk1]; field_simp [hCk1_pos.ne']
    · have hle0 : elemSymmMatrix k A ≤ 0 := not_lt.1 hSk_pos
      exact hle0.trans (by positivity)
  · rw [elemSymmMatrix_of_gt (Nat.lt_of_not_ge hkm')]
    positivity

/-- Open convex bounded sub-cone of `kHessianCone k` on which `kHessianRoot k` is uniformly
elliptic. -/
@[expose] def kHessianSubCone (k : ℕ) (c R : ℝ) : Set Bilin :=
  {B : Bilin | B ∈ kHessianCone k ∧ c < kHessianRoot k B ∧ ‖B‖ < R}

@[simp] theorem mem_kHessianSubCone {k : ℕ} {c R : ℝ} {B : Bilin} :
    B ∈ kHessianSubCone (n := n) k c R ↔
      B ∈ kHessianCone k ∧ c < kHessianRoot k B ∧ ‖B‖ < R := Iff.rfl

theorem isOpen_kHessianSubCone (k : ℕ) (c R : ℝ) : IsOpen (kHessianSubCone (n := n) k c R) := by
  have heq : kHessianSubCone (n := n) k c R =
      kHessianCone k ∩ ((kHessianRoot k) ⁻¹' Ioi c ∩ Metric.ball (0 : Bilin) R) := by
    ext B
    simp [kHessianSubCone, Metric.mem_ball, dist_zero_right]
  rw [heq]
  exact (isOpen_kHessianCone k).inter
    ((isOpen_Ioi.preimage (continuous_kHessianRoot k)).inter isOpen_ball)

theorem convex_kHessianSubCone {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1) (c R : ℝ) :
    Convex ℝ (kHessianSubCone (n := n) k c R) := by
  intro B₁ hB₁ B₂ hB₂ a b ha hb hab
  refine ⟨convex_kHessianCone hkN hB₁.1 hB₂.1 ha hb hab, ?_, ?_⟩
  · have hconc := (concaveOn_kHessianRoot hk1 hkN).2 hB₁.1 hB₂.1 ha hb hab
    simp only [smul_eq_mul] at hconc
    have hlt : c < a * kHessianRoot k B₁ + b * kHessianRoot k B₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hB₂.2.1
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          subst ha1; simpa using hB₁.2.1
        · calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
            _ < a * kHessianRoot k B₁ + b * kHessianRoot k B₂ :=
                add_lt_add (mul_lt_mul_of_pos_left hB₁.2.1 ha_pos)
                  (mul_lt_mul_of_pos_left hB₂.2.1 hb_pos)
    exact hlt.trans_le hconc
  · calc ‖a • B₁ + b • B₂‖ ≤ ‖a • B₁‖ + ‖b • B₂‖ := norm_add_le _ _
      _ = a * ‖B₁‖ + b * ‖B₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * R + b * R := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            subst hb1; simpa using hB₂.2.2
          · rcases eq_or_lt_of_le hb with rfl | hb_pos
            · have ha1 : a = 1 := by linarith
              subst ha1; simpa using hB₁.2.2
            · exact add_lt_add (mul_lt_mul_of_pos_left hB₁.2.2 ha_pos)
                (mul_lt_mul_of_pos_left hB₂.2.2 hb_pos)
      _ = R := by rw [← add_mul, hab, one_mul]

/-- Uniform ellipticity of `kHessianRoot k` on `kHessianSubCone k c R` for any `c > 0, R > 0`. -/
theorem exists_kHessianSubCone_uniformElliptic {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧
      ∀ B ∈ kHessianSubCone (n := n) k c R,
        (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (gradMat (kHessianRoot k) B).toQuadraticForm' ξ) ∧
        (∀ η ξ : E, |η ⬝ᵥ (gradMat (kHessianRoot k) B *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) := by
  set N : ℝ := (n + 1 : ℝ)
  have hN_pos : 0 < N := by positivity
  set M : ℝ := N * R
  have hM_pos : 0 < M := mul_pos hN_pos hR
  set SkMax : ℝ := (Nat.choose (n + 1) k : ℝ) * M ^ k
  have hCk_pos : (0 : ℝ) < (Nat.choose (n + 1) k : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hkN)
  have hSkMax_pos : 0 < SkMax := mul_pos hCk_pos (pow_pos hM_pos k)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  set αMin : ℝ := ((1 : ℝ) / k) * SkMax ^ ((1 : ℝ) / k - 1)
  set αMax : ℝ := ((1 : ℝ) / k) * (c ^ k) ^ ((1 : ℝ) / k - 1)
  have hαMin_pos : 0 < αMin := mul_pos (div_pos one_pos hk_pos) (Real.rpow_pos_of_pos hSkMax_pos _)
  have hαMax_pos : 0 < αMax :=
    mul_pos (div_pos one_pos hk_pos) (Real.rpow_pos_of_pos (pow_pos hc k) _)
  set μMin : ℝ := min 1 (c ^ k / (N * M))
  have hμMin_pos : 0 < μMin := lt_min one_pos (div_pos (pow_pos hc k) (mul_pos hN_pos hM_pos))
  set μMax : ℝ := (2 : ℝ) ^ (n + 1) * M ^ (k - 1)
  have hμMax_pos : 0 < μMax := by positivity
  set lam : ℝ := αMin * μMin
  set Lam : ℝ := max (αMax * μMax) lam
  refine ⟨lam, Lam, mul_pos hαMin_pos hμMin_pos, le_max_right _ _, fun B hB => ?_⟩
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := symMat B
  have hA_strict : IsStrictKAdmPV k A := hB.1
  have hA_herm : A.IsHermitian := hA_strict.1
  set eig : Fin (n + 1) → ℝ := hA_herm.eigenvalues
  have heig_le : ∀ i : Fin (n + 1), |eig i| ≤ M := fun i => by
    simpa [M, N, Nat.cast_add, Nat.cast_one] using
      abs_eigenvalues_le_of_entry_le hA_herm hR.le
        (fun r c => (abs_symMat_apply_le B r c).trans hB.2.2.le) i
  have hSk_pos : 0 < elemSymmMatrix k A := hA_strict.2 k hk1 le_rfl
  have hSk_gt : c ^ k < elemSymmMatrix k A := by
    have hpow := Real.rpow_lt_rpow hc.le hB.2.1 hk_pos
    rw [kHessianRoot, ← Real.rpow_mul hSk_pos.le, one_div_mul_cancel hk_pos.ne',
      Real.rpow_one, Real.rpow_natCast] at hpow
    exact hpow
  have hSk_le : elemSymmMatrix k A ≤ SkMax := by
    rw [elemSymmMatrix_eq_esymm_eigenvalues_pub hA_herm]
    calc ∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard k, ∏ i ∈ s, eig i
        ≤ ∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard k, |∏ i ∈ s, eig i| :=
          Finset.sum_le_sum fun s _ => le_abs_self _
      _ ≤ ∑ _s ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard k, M ^ k := by
          refine Finset.sum_le_sum fun s hs => ?_
          rw [Finset.abs_prod]
          calc ∏ i ∈ s, |eig i| ≤ ∏ _i ∈ s, M :=
                prod_le_prod_of_nonneg (fun i _ => abs_nonneg _) (fun i _ => heig_le i)
            _ = M ^ k := by rw [Finset.prod_const, (Finset.mem_powersetCard.1 hs).2]
      _ = SkMax := by simp [SkMax, Finset.card_powersetCard]
  set α : ℝ := ((1 : ℝ) / k) * (elemSymmMatrix k A) ^ ((1 : ℝ) / k - 1)
  have hexp_nonpos : (1 : ℝ) / k - 1 ≤ 0 := by
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have h1 : (1 : ℝ) / k ≤ 1 := (div_le_one hk_pos).2 hk1'
    linarith
  have hα_ge : αMin ≤ α :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hSk_pos hSk_le hexp_nonpos) (by positivity)
  have hα_le : α ≤ αMax :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (pow_pos hc k) hSk_gt.le hexp_nonpos) (by positivity)
  have hα_pos : 0 < α := lt_of_lt_of_le hαMin_pos hα_ge
  -- Spectral diagonalization of `newtonTensor (k - 1) A`.
  set U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    (hA_herm.eigenvectorUnitary : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
  have hU_mul : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hA_herm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hU_mul' : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hA_herm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hspec : A = U * Matrix.diagonal eig * Uᵀ := by
    simpa [U, eig, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id]
      using hA_herm.spectral_theorem
  have hD_strict : IsStrictKAdmPV k (Matrix.diagonal eig) := by
    refine ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ rfl, fun j hj1 hjk => ?_⟩
    have hD_eq : Matrix.diagonal eig = Uᵀ * A * U := by
      rw [hspec]
      calc Matrix.diagonal eig
          = (Uᵀ * U) * Matrix.diagonal eig * (Uᵀ * U) := by
            rw [hU_mul', Matrix.one_mul, Matrix.mul_one]
        _ = Uᵀ * (U * Matrix.diagonal eig * Uᵀ) * U := by simp only [Matrix.mul_assoc]
    rw [hD_eq, elemSymmMatrix_conj_orth j hU_mul']
    exact hA_strict.2 j hj1 hjk
  have hT_eq : newtonTensor (k - 1) A =
      U * Matrix.diagonal (fun i => esymmErase (k - 1) eig i) * Uᵀ := by
    conv_lhs => rw [hspec]
    rw [newtonTensor_conj_orth (k - 1) hU_mul, newtonTensor_diagonal]
  have hμ_ge : ∀ i : Fin (n + 1), μMin ≤ esymmErase (k - 1) eig i := fun i => by
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · rw [Nat.sub_self, esymmErase_zero_eq]; exact min_le_left _ _
    · have hkm : k - 1 ≤ n := by omega
      set A' : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (eig ∘ i.succAbove)
      have hA'_herm : A'.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _ rfl
      have hA'_elem : ∀ r : ℕ, elemSymmMatrix r A' = esymmErase r eig i := fun r => by
        rw [elemSymmMatrix_diagonal]
        rw [esymmErase_eq_sum]
        refine Finset.sum_bij (fun s _ => s.map ⟨i.succAbove, i.succAbove_right_injective⟩)
          ?_ ?_ ?_ ?_
        · intro s hs
          rw [Finset.mem_powersetCard] at hs ⊢
          refine ⟨fun x hx => ?_, by simp [hs.2]⟩
          rcases Finset.mem_map.1 hx with ⟨y, _, rfl⟩
          exact Finset.mem_erase.2 ⟨Fin.succAbove_ne i y, Finset.mem_univ _⟩
        · intro s₁ _ s₂ _ hmap
          exact Finset.map_injective _ hmap
        · intro t ht
          rw [Finset.mem_powersetCard] at ht
          refine ⟨t.preimage i.succAbove (fun a _ b _ h => i.succAbove_right_injective h), ?_, ?_⟩
          · rw [Finset.mem_powersetCard]
            refine ⟨Finset.subset_univ _, ?_⟩
            have him : (t.preimage i.succAbove (fun a _ b _ h => i.succAbove_right_injective h)).map
                ⟨i.succAbove, i.succAbove_right_injective⟩ = t := by
              ext x
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
              exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ Finset.mem_preimage.1 hy, fun hx => by
                have hne : x ≠ i := (Finset.mem_erase.1 (ht.1 hx)).1
                obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hne
                exact ⟨y, Finset.mem_preimage.2 hx, rfl⟩⟩
            have hcard := congrArg Finset.card him
            rw [Finset.card_map] at hcard
            rw [hcard, ht.2]
          · ext x
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
            exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ Finset.mem_preimage.1 hy, fun hx => by
              have hne : x ≠ i := (Finset.mem_erase.1 (ht.1 hx)).1
              obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hne
              exact ⟨y, Finset.mem_preimage.2 hx, rfl⟩⟩
        · intro s _
          rw [Finset.prod_map]
          rfl
      have hA'_strict : IsStrictKAdmPV (k - 1) A' := by
        refine ⟨hA'_herm, fun j hj1 hjk => ?_⟩
        rw [hA'_elem j]
        have := esymmErase_pos_of_strict hk1 hkN hD_strict i (j + 1) (by omega) (by omega)
        simpa using this
      have hA'_eig' : ∀ r : Fin n, |hA'_herm.eigenvalues r| ≤ M := by
        intro r
        have hdiag_bd : ∀ a b : Fin n, |A' a b| ≤ M := fun a b => by
          by_cases hab : a = b
          · subst hab; simpa [A'] using heig_le (i.succAbove a)
          · simp [A', hab, hM_pos.le]
        -- Directly from `A' *ᵥ v = λ • v`, `‖A' v‖ ≤ M * ‖v‖` so `|λ| ≤ M`.
        let v : EuclideanSpace ℝ (Fin n) := hA'_herm.eigenvectorBasis r
        have hv_norm : ‖v‖ = 1 := hA'_herm.eigenvectorBasis.orthonormal.1 r
        have hv_sq : ∑ a : Fin n, (v a) ^ 2 = 1 := by
          have h := EuclideanSpace.norm_sq_eq v
          simp only [Real.norm_eq_abs, sq_abs, hv_norm, one_pow] at h
          exact h.symm
        have hval : hA'_herm.eigenvalues r = ∑ a : Fin n, eig (i.succAbove a) * (v a) ^ 2 := by
          have hmul := hA'_herm.mulVec_eigenvectorBasis r
          have hdot : v.ofLp ⬝ᵥ (A' *ᵥ v.ofLp) = hA'_herm.eigenvalues r := by
            rw [hmul, dotProduct_smul, smul_eq_mul]
            have h1 : v.ofLp ⬝ᵥ v.ofLp = 1 := by simp only [dotProduct, ← sq, hv_sq]
            rw [h1, mul_one]
          rw [← hdot]
          simp only [dotProduct, A', Matrix.mulVec_diagonal, Function.comp_apply]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hval]
        calc |∑ a : Fin n, eig (i.succAbove a) * (v a) ^ 2|
            ≤ ∑ a : Fin n, |eig (i.succAbove a) * (v a) ^ 2| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a : Fin n, M * (v a) ^ 2 := Finset.sum_le_sum fun a _ => by
              rw [abs_mul, abs_of_nonneg (sq_nonneg (v a))]
              exact mul_le_mul_of_nonneg_right (heig_le _) (sq_nonneg _)
          _ = M := by rw [← Finset.mul_sum, hv_sq, mul_one]
      have hdel := elemSymmMatrix_le_mul_pred hk2 hkm hA'_strict hM_pos.le hA'_eig'
      rw [hA'_elem k, hA'_elem (k - 1)] at hdel
      have hSk_decomp : elemSymmMatrix k A =
          eig i * esymmErase (k - 1) eig i + esymmErase k eig i := by
        have hA_diag : elemSymmMatrix k A = elemSymmMatrix k (Matrix.diagonal eig) := by
          rw [elemSymmMatrix_eq_esymm_eigenvalues_pub hA_herm, elemSymmMatrix_diagonal]
        rw [hA_diag]
        have h := elemSymmMatrix_diag_succ_eq (k - 1) eig i
        rwa [Nat.sub_add_cancel hk1] at h
      have her_pos : 0 < esymmErase (k - 1) eig i :=
        esymmErase_pos_of_strict hk1 hkN hD_strict i k hk1 le_rfl
      have hbound : c ^ k ≤ N * M * esymmErase (k - 1) eig i := by
        calc c ^ k ≤ elemSymmMatrix k A := hSk_gt.le
          _ = eig i * esymmErase (k - 1) eig i + esymmErase k eig i := hSk_decomp
          _ ≤ M * esymmErase (k - 1) eig i + (n : ℝ) * M * esymmErase (k - 1) eig i :=
              add_le_add
                (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (heig_le i)) her_pos.le) hdel
          _ = N * M * esymmErase (k - 1) eig i := by simp only [N]; ring
      exact (min_le_right _ _).trans ((div_le_iff₀ (mul_pos hN_pos hM_pos)).2 (by linarith))
  have hμ_le : ∀ i : Fin (n + 1), |esymmErase (k - 1) eig i| ≤ μMax := fun i => by
    rw [esymmErase_eq_sum]
    calc |∑ s ∈ (Finset.univ.erase i).powersetCard (k - 1), ∏ j ∈ s, eig j|
        ≤ ∑ s ∈ (Finset.univ.erase i).powersetCard (k - 1), |∏ j ∈ s, eig j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ (Finset.univ.erase i).powersetCard (k - 1), M ^ (k - 1) := by
          refine Finset.sum_le_sum fun s hs => ?_
          rw [Finset.abs_prod]
          calc ∏ j ∈ s, |eig j| ≤ ∏ _j ∈ s, M :=
                prod_le_prod_of_nonneg (fun j _ => abs_nonneg _) (fun j _ => heig_le j)
            _ = M ^ (k - 1) := by rw [Finset.prod_const, (Finset.mem_powersetCard.1 hs).2]
      _ = (((Finset.univ.erase i).powersetCard (k - 1)).card : ℝ) * M ^ (k - 1) := by
          simp
      _ ≤ μMax := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hM_pos.le _)
          have hcard : ((Finset.univ.erase i).powersetCard (k - 1)).card ≤ 2 ^ (n + 1) := by
            calc ((Finset.univ.erase i).powersetCard (k - 1)).card
                ≤ (Finset.univ : Finset (Fin (n + 1))).powerset.card :=
                  Finset.card_le_card fun s hs =>
                    Finset.mem_powerset.2 (Finset.subset_univ s)
              _ = 2 ^ (n + 1) := by simp
          exact_mod_cast hcard
  have hU_norm : ∀ x : E, (Uᵀ *ᵥ x.ofLp) ⬝ᵥ (Uᵀ *ᵥ x.ofLp) = ‖x‖ ^ 2 := fun x => by
    have hvU : x.ofLp ᵥ* U = Uᵀ *ᵥ x.ofLp := (Matrix.mulVec_transpose U x.ofLp).symm
    calc (Uᵀ *ᵥ x.ofLp) ⬝ᵥ (Uᵀ *ᵥ x.ofLp)
        = (x.ofLp ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ x.ofLp) := by rw [hvU]
      _ = x.ofLp ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ x.ofLp)) := (dotProduct_mulVec x.ofLp U (Uᵀ *ᵥ x.ofLp)).symm
      _ = x.ofLp ⬝ᵥ ((U * Uᵀ) *ᵥ x.ofLp) := by rw [mulVec_mulVec]
      _ = x.ofLp ⬝ᵥ x.ofLp := by rw [hU_mul, one_mulVec]
      _ = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  refine ⟨fun ξ => ?_, fun η ξ => ?_⟩
  · rw [Matrix.toQuadraticForm'_apply, gradMat_kHessianRoot hk1 hkN hB.1, smul_mulVec,
      dotProduct_smul, smul_eq_mul, hT_eq]
    have hq : ξ.ofLp ⬝ᵥ ((U * Matrix.diagonal (fun i => esymmErase (k - 1) eig i) * Uᵀ) *ᵥ
        ξ.ofLp) = ∑ i : Fin (n + 1), esymmErase (k - 1) eig i * (Uᵀ *ᵥ ξ.ofLp) i ^ 2 := by
      have hvU : ξ.ofLp ᵥ* U = Uᵀ *ᵥ ξ.ofLp := (Matrix.mulVec_transpose U ξ.ofLp).symm
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hvU]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hq]
    have hsum_ge : μMin * ‖ξ‖ ^ 2 ≤
        ∑ i : Fin (n + 1), esymmErase (k - 1) eig i * (Uᵀ *ᵥ ξ.ofLp) i ^ 2 := by
      calc μMin * ‖ξ‖ ^ 2 = μMin * ((Uᵀ *ᵥ ξ.ofLp) ⬝ᵥ (Uᵀ *ᵥ ξ.ofLp)) := by rw [hU_norm]
        _ = ∑ i : Fin (n + 1), μMin * (Uᵀ *ᵥ ξ.ofLp) i ^ 2 := by
            simp only [dotProduct, Finset.mul_sum, sq]
        _ ≤ ∑ i : Fin (n + 1), esymmErase (k - 1) eig i * (Uᵀ *ᵥ ξ.ofLp) i ^ 2 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hμ_ge i) (sq_nonneg _)
    calc lam * ‖ξ‖ ^ 2 = αMin * (μMin * ‖ξ‖ ^ 2) := by simp only [lam]; ring
      _ ≤ α * (∑ i : Fin (n + 1), esymmErase (k - 1) eig i * (Uᵀ *ᵥ ξ.ofLp) i ^ 2) :=
          mul_le_mul hα_ge hsum_ge (by positivity) hα_pos.le
  · rw [gradMat_kHessianRoot hk1 hkN hB.1, smul_mulVec, dotProduct_smul, smul_eq_mul, hT_eq,
      abs_mul, abs_of_pos hα_pos]
    have hbil : η.ofLp ⬝ᵥ ((U * Matrix.diagonal (fun i => esymmErase (k - 1) eig i) * Uᵀ) *ᵥ
        ξ.ofLp) = ∑ i : Fin (n + 1),
          esymmErase (k - 1) eig i * (Uᵀ *ᵥ η.ofLp) i * (Uᵀ *ᵥ ξ.ofLp) i := by
      have hvU : η.ofLp ᵥ* U = Uᵀ *ᵥ η.ofLp := (Matrix.mulVec_transpose U η.ofLp).symm
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hvU]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hbil]
    have hcs : ∑ i : Fin (n + 1), |(Uᵀ *ᵥ η.ofLp) i| * |(Uᵀ *ᵥ ξ.ofLp) i| ≤ ‖η‖ * ‖ξ‖ := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (n + 1)))
        (fun i => |(Uᵀ *ᵥ η.ofLp) i|) (fun i => |(Uᵀ *ᵥ ξ.ofLp) i|)
      have h1 : ∑ i : Fin (n + 1), |(Uᵀ *ᵥ η.ofLp) i| ^ 2 = ‖η‖ ^ 2 := by
        simpa [dotProduct, sq, sq_abs] using hU_norm η
      have h2 : ∑ i : Fin (n + 1), |(Uᵀ *ᵥ ξ.ofLp) i| ^ 2 = ‖ξ‖ ^ 2 := by
        simpa [dotProduct, sq, sq_abs] using hU_norm ξ
      rw [h1, h2, Real.sqrt_sq (norm_nonneg η), Real.sqrt_sq (norm_nonneg ξ)] at h
      exact h
    have hsum_le : |∑ i : Fin (n + 1),
        esymmErase (k - 1) eig i * (Uᵀ *ᵥ η.ofLp) i * (Uᵀ *ᵥ ξ.ofLp) i| ≤ μMax * (‖η‖ * ‖ξ‖) := by
      calc |∑ i : Fin (n + 1), esymmErase (k - 1) eig i * (Uᵀ *ᵥ η.ofLp) i * (Uᵀ *ᵥ ξ.ofLp) i|
          ≤ ∑ i : Fin (n + 1),
              |esymmErase (k - 1) eig i * (Uᵀ *ᵥ η.ofLp) i * (Uᵀ *ᵥ ξ.ofLp) i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (n + 1), μMax * (|(Uᵀ *ᵥ η.ofLp) i| * |(Uᵀ *ᵥ ξ.ofLp) i|) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_right (hμ_le i) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = μMax * ∑ i : Fin (n + 1), |(Uᵀ *ᵥ η.ofLp) i| * |(Uᵀ *ᵥ ξ.ofLp) i| := by
            rw [Finset.mul_sum]
        _ ≤ μMax * (‖η‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left hcs hμMax_pos.le
    calc α * |∑ i : Fin (n + 1),
            esymmErase (k - 1) eig i * (Uᵀ *ᵥ η.ofLp) i * (Uᵀ *ᵥ ξ.ofLp) i|
        ≤ αMax * (μMax * (‖η‖ * ‖ξ‖)) :=
          mul_le_mul hα_le hsum_le (abs_nonneg _) hαMax_pos.le
      _ = (αMax * μMax) * (‖η‖ * ‖ξ‖) := by ring
      _ ≤ Lam * (‖η‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = Lam * ‖η‖ * ‖ξ‖ := by ring

/-! ### 3. Exact Block Expansion for Bordered Symmetric Matrices -/

/-- Trailing `n × n` principal submatrix deleting row `0` and column `0`. -/
@[expose] def subMat0 (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  M.submatrix Fin.succ Fin.succ

@[simp] theorem subMat0_apply (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i j : Fin n) :
    subMat0 M i j = M i.succ j.succ := rfl

/-- Top off-diagonal row vector `j ↦ M 0 j.succ`. -/
@[expose] def col0 (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ :=
  fun j => M 0 j.succ

@[simp] theorem col0_apply (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (j : Fin n) :
    col0 M j = M 0 j.succ := rfl

/-- Identity `S_m(subMat0 M) = (T_m(M))_{00}` for every `m ≤ n`. -/
theorem elemSymmMatrix_subMat0_eq_newtonTensor_zero {m : ℕ} (hm : m ≤ n)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    elemSymmMatrix m (subMat0 M) = newtonTensor m M 0 0 := by
  let p₁ : Polynomial ℝ :=
    ∑ r ∈ Finset.range (n + 1), Polynomial.C (elemSymmMatrix r (subMat0 M)) * Polynomial.X ^ (n - r)
  let p₂ : Polynomial ℝ :=
    ∑ r ∈ Finset.range (n + 1), Polynomial.C (newtonTensor r M 0 0) * Polynomial.X ^ (n - r)
  have heval : ∀ t : ℝ, p₁.eval t = p₂.eval t := fun t => by
    have hL : p₁.eval t = (t • (1 : Matrix (Fin n) (Fin n) ℝ) + subMat0 M).det := by
      simp only [p₁, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact (det_smul_one_add_eq_sum (subMat0 M) t).symm
    have hR : p₂.eval t =
        ((t • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) + M).adjugate) 0 0 := by
      simp only [p₂, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hadj := congrFun (congrFun (adjugate_smul_one_add_eq_sum M t) 0) 0
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Nat.add_sub_cancel] at hadj
      rw [hadj]
      refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [hL, hR, Matrix.adjugate_apply, Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.updateRow_self, Pi.single_eq_same,
        Fin.succAbove_zero]
      congr 1
      ext i j
      simp [subMat0, Matrix.one_apply]
    · intro j _ hj0
      simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj0]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hp_eq : p₁ = p₂ := Polynomial.funext heval
  have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff (n - m)) hp_eq
  have hcm : ∀ f : ℕ → ℝ,
      (∑ r ∈ Finset.range (n + 1), Polynomial.C (f r) * Polynomial.X ^ (n - r)).coeff (n - m) =
        f m := fun f => by
    rw [poly_coeff_sum, Finset.sum_eq_single m]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro r hr hrm
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hrn : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      have hne : n - m ≠ n - r := by omega
      simp [hne]
    · intro hm'; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hm)) hm'
  dsimp only [p₁, p₂] at hcoeff
  rwa [hcm, hcm] at hcoeff

/-- If `M ∈ Γ_k(ℝ^{n+1})` (`1 ≤ k ≤ n + 1`), then its trailing `n × n` principal submatrix
satisfies `subMat0 M ∈ Γ_{k-1}(ℝ^n)`. -/
theorem isStrictKAdmissibleMatrix_subMat0 {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : IsStrictKAdmPV k M) :
    IsStrictKAdmPV (k - 1) (subMat0 M) := by
  refine ⟨?_, fun j hj1 hjk => ?_⟩
  · ext i j
    have := congrFun (congrFun hM.1 i.succ) j.succ
    simpa [subMat0, Matrix.conjTranspose_apply] using this
  · rw [elemSymmMatrix_subMat0_eq_newtonTensor_zero (by omega)]
    have hMj : IsStrictKAdmPV (j + 1) M :=
      ⟨hM.1, fun r hr1 hrj => hM.2 r hr1 (by omega)⟩
    have hpd := newtonTensor_posDef (k := j + 1) (by omega) (by omega) hMj
    have hquad := hpd.2 (x := Finsupp.single (0 : Fin (n + 1)) (1 : ℝ)) (by simp)
    simpa [Nat.add_sub_cancel] using hquad

private theorem det_bordered_diag (a t : ℝ) (c μ : Fin n → ℝ) :
    (Matrix.of (fun r s : Fin (n + 1) =>
      Fin.cases (Fin.cases (t + a) (fun j => c j) s)
        (fun i => Fin.cases (c i) (fun j => if i = j then t + μ i else 0) s) r)).det =
      (t + a) * (∏ j : Fin n, (t + μ j)) -
        ∑ i : Fin n, (c i) ^ 2 * ∏ j ∈ Finset.univ.erase i, (t + μ j) := by
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of (fun r s : Fin (n + 1) =>
    Fin.cases (Fin.cases (t + a) (fun j => c j) s)
      (fun i => Fin.cases (c i) (fun j => if i = j then t + μ i else 0) s) r)
  have hB00 : B 0 0 = t + a := rfl
  have hB0s : ∀ j : Fin n, B 0 j.succ = c j := fun _ => rfl
  have hBs0 : ∀ i : Fin n, B i.succ 0 = c i := fun _ => rfl
  have hBss : ∀ i j : Fin n, B i.succ j.succ = if i = j then t + μ i else 0 := fun _ _ => rfl
  rw [Matrix.det_apply]
  set S : Finset (Equiv.Perm (Fin (n + 1))) :=
    insert 1 (Finset.univ.image fun i : Fin n => Equiv.swap (0 : Fin (n + 1)) i.succ)
  have hzero : ∀ σ : Equiv.Perm (Fin (n + 1)), σ ∉ S →
      Equiv.Perm.sign σ • ∏ r : Fin (n + 1), B (σ r) r = 0 := fun σ hσ => by
    suffices hprod : ∏ r : Fin (n + 1), B (σ r) r = 0 by simp [hprod]
    by_cases h0 : σ 0 = 0
    · have hne1 : σ ≠ 1 := fun h => hσ (h ▸ Finset.mem_insert_self _ _)
      have hex : ∃ j : Fin n, σ j.succ ≠ j.succ := by
        by_contra hall
        apply hne1
        apply Equiv.ext
        intro r
        refine Fin.cases ?_ (fun j => ?_) r
        · exact h0
        · by_contra hne
          exact hall ⟨j, hne⟩
      rcases hex with ⟨j, hj⟩
      have hσj_ne0 : σ j.succ ≠ 0 := fun h =>
        Fin.succ_ne_zero j (σ.injective (h.trans h0.symm))
      obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 hσj_ne0
      have hij : i ≠ j := fun h => hj (by rw [← hi, h])
      exact Finset.prod_eq_zero (Finset.mem_univ j.succ) (by simp [← hi, hBss, hij])
    · obtain ⟨j₀, hj₀⟩ := Fin.exists_succ_eq.2 h0
      have hinv_ne0 : σ.symm 0 ≠ 0 := fun h =>
        h0 (by simpa [h] using Equiv.apply_symm_apply σ 0)
      obtain ⟨i₀, hi₀⟩ := Fin.exists_succ_eq.2 hinv_ne0
      have hσi₀ : σ i₀.succ = 0 := by rw [hi₀, Equiv.apply_symm_apply]
      by_cases hrest : ∀ j : Fin n, j ≠ i₀ → σ j.succ = j.succ
      · have hji : j₀ = i₀ := by
          by_contra hne
          have h1 := hrest j₀ hne
          have h2 : σ 0 = σ j₀.succ := hj₀.symm.trans h1.symm
          exact (Fin.succ_ne_zero j₀).symm (σ.injective h2)
        subst hji
        have hswap : σ = Equiv.swap (0 : Fin (n + 1)) j₀.succ := by
          apply Equiv.ext
          intro r
          refine Fin.cases ?_ (fun j => ?_) r
          · rw [← hj₀, Equiv.swap_apply_left]
          · by_cases hjj : j = j₀
            · subst hjj; rw [hσi₀, Equiv.swap_apply_right]
            · rw [hrest j hjj, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j)
                (fun h => hjj (Fin.succ_injective _ h))]
        exact absurd (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j₀, Finset.mem_univ _,
          hswap.symm⟩)) hσ
      · obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i₀ ∧ σ j.succ ≠ j.succ := by
          by_contra hall; exact hrest fun j hj => by
            by_contra hne; exact hall ⟨j, hj, hne⟩
        have hσj_ne0 : σ j.succ ≠ 0 := fun h =>
          hj.1 (Fin.succ_injective _ (σ.injective (h.trans hσi₀.symm)))
        obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 hσj_ne0
        have hij : i ≠ j := fun h => hj.2 (by rw [← hi, h])
        exact Finset.prod_eq_zero (Finset.mem_univ j.succ) (by simp [← hi, hBss, hij])
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun σ _ hσ => hzero σ hσ)]
  have h1_notMem : (1 : Equiv.Perm (Fin (n + 1))) ∉
      Finset.univ.image (fun i : Fin n => Equiv.swap (0 : Fin (n + 1)) i.succ) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i h
    have := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0) h
    simp [Fin.succ_ne_zero] at this
  rw [Finset.sum_insert h1_notMem]
  have hterm1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin (n + 1))) •
      ∏ r : Fin (n + 1), B ((1 : Equiv.Perm (Fin (n + 1))) r) r =
      (t + a) * ∏ j : Fin n, (t + μ j) := by
    rw [map_one, one_smul, Fin.prod_univ_succ]
    simp [hB00, hBss]
  have hinj : Set.InjOn (fun i : Fin n => Equiv.swap (0 : Fin (n + 1)) i.succ)
      (↑(Finset.univ : Finset (Fin n))) := by
    intro i₁ _ i₂ _ h
    have := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0) h
    simp only [Equiv.swap_apply_left] at this
    exact Fin.succ_injective _ this
  rw [hterm1, Finset.sum_image hinj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Equiv.Perm.sign_swap (Fin.succ_ne_zero i).symm, Units.smul_def, Units.val_neg,
    Units.val_one, neg_one_zsmul, Fin.prod_univ_succ, Equiv.swap_apply_left, hBs0]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Equiv.swap_apply_right, hB0s]
  have hrest : ∏ j ∈ Finset.univ.erase i, B ((Equiv.swap (0 : Fin (n + 1)) i.succ) j.succ) j.succ =
      ∏ j ∈ Finset.univ.erase i, (t + μ j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) (fun h => hji (Fin.succ_injective _ h)),
      hBss]; simp
  rw [hrest]; ring

/-- **Exact bordered-matrix $k$-Hessian expansion**: for `2 ≤ k ≤ n + 1` and any symmetric
`(n + 1) × (n + 1)` matrix `M`,
`S_k(M) = M_{00} S_{k-1}(M') + S_k(M') - bᵀ T_{k-2}(M') b`, where `M' = subMat0 M` and
`b = col0 M`. -/
theorem elemSymmMatrix_block_decomp {k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ n + 1)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.IsHermitian) :
    elemSymmMatrix k M =
      M 0 0 * elemSymmMatrix (k - 1) (subMat0 M) + elemSymmMatrix k (subMat0 M) -
        col0 M ⬝ᵥ (newtonTensor (k - 2) (subMat0 M) *ᵥ col0 M) := by
  set A' : Matrix (Fin n) (Fin n) ℝ := subMat0 M
  have hA'_herm : A'.IsHermitian := by
    ext i j
    have := congrFun (congrFun hM i.succ) j.succ
    simpa [A', subMat0, Matrix.conjTranspose_apply] using this
  set Q : Matrix (Fin n) (Fin n) ℝ := (hA'_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set μ : Fin n → ℝ := hA'_herm.eigenvalues
  have hQ_mul : Q * Qᵀ = 1 := by
    have := Unitary.coe_mul_star_self hA'_herm.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hQ_mul' : Qᵀ * Q = 1 := by
    have := Unitary.coe_star_mul_self hA'_herm.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hA'_spec : A' = Q * Matrix.diagonal μ * Qᵀ := by
    simpa [Q, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id]
      using hA'_herm.spectral_theorem
  have hQ_diag : Qᵀ * A' * Q = Matrix.diagonal μ := by
    rw [hA'_spec]
    calc Qᵀ * (Q * Matrix.diagonal μ * Qᵀ) * Q
        = (Qᵀ * Q) * Matrix.diagonal μ * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal μ := by rw [hQ_mul', Matrix.one_mul, Matrix.mul_one]
  set P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun r s =>
    Fin.cases (Fin.cases (1 : ℝ) (fun _ => 0) s)
      (fun i => Fin.cases (0 : ℝ) (fun j => Q i j) s) r
  have hP_orth : Pᵀ * P = 1 := by
    ext r s
    refine Fin.cases (Fin.cases ?_ (fun j => ?_) s)
      (fun i => Fin.cases ?_ (fun j => ?_) s) r
    · simp [P, Matrix.mul_apply, Fin.sum_univ_succ, Function.swap]
    · simp [P, Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero j).symm, Function.swap]
    · simp [P, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero i, Function.swap]
    · have h := congrFun (congrFun hQ_mul' i) j
      simpa [P, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Function.swap] using h
  set M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Pᵀ * M * P
  set c : Fin n → ℝ := Qᵀ *ᵥ col0 M
  have hM'_eq : ∀ t : ℝ, t • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) + M' =
      Matrix.of (fun r s : Fin (n + 1) =>
        Fin.cases (Fin.cases (t + M 0 0) (fun j => c j) s)
          (fun i => Fin.cases (c i) (fun j => if i = j then t + μ i else 0) s) r) := fun t => by
    ext r s
    refine Fin.cases (Fin.cases ?_ (fun j => ?_) s)
      (fun i => Fin.cases ?_ (fun j => ?_) s) r
    · simp [M', P, Matrix.mul_apply, Fin.sum_univ_succ, Function.swap]
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (Fin.succ_ne_zero j).symm,
        smul_zero, zero_add, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, M', P,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, one_mul, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add, c, Matrix.mulVec, dotProduct, col0]
      refine Finset.sum_congr rfl fun a _ => mul_comm _ _
    · have hMsym : ∀ a : Fin n, M a.succ 0 = M 0 a.succ := fun a => by
        have := congrFun (congrFun hM 0) a.succ
        simpa [Matrix.conjTranspose_apply] using this
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (Fin.succ_ne_zero i),
        smul_zero, zero_add, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, M', P,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, mul_one, mul_zero,
        zero_mul, Finset.sum_const_zero, add_zero, zero_add, c, Matrix.mulVec, dotProduct, col0]
      refine Finset.sum_congr rfl fun a _ => by rw [hMsym a]
    · have hentry := congrFun (congrFun hQ_diag i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, A', subMat0, Matrix.submatrix_apply,
        Matrix.diagonal_apply] at hentry
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Fin.succ_inj, smul_eq_mul,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, M', P, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_succ, mul_zero, zero_mul, zero_add]
      rw [hentry]
      split_ifs <;> simp
  have hS_conj : elemSymmMatrix k M = elemSymmMatrix k M' :=
    (elemSymmMatrix_conj_orth k hP_orth).symm
  have hS_A' : ∀ r : ℕ, elemSymmMatrix r A' = elemSymmMatrix r (Matrix.diagonal μ) := fun r => by
    rw [← hQ_diag, elemSymmMatrix_conj_orth r hQ_mul']
  have hquad_c : col0 M ⬝ᵥ (newtonTensor (k - 2) A' *ᵥ col0 M) =
      ∑ i : Fin n, (c i) ^ 2 * esymmErase (k - 2) μ i := by
    have hT : newtonTensor (k - 2) A' =
        Q * Matrix.diagonal (fun i => esymmErase (k - 2) μ i) * Qᵀ := by
      conv_lhs => rw [hA'_spec]
      rw [newtonTensor_conj_orth (k - 2) hQ_mul, newtonTensor_diagonal]
    have hvQ : col0 M ᵥ* Q = Qᵀ *ᵥ col0 M := (Matrix.mulVec_transpose Q (col0 M)).symm
    rw [hT, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hvQ]
    simp only [c, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- Compare coefficients of `t ^ (n + 1 - k)` in `(t • 1 + M').det`.
  let pL : Polynomial ℝ :=
    ∑ r ∈ Finset.range (n + 2), Polynomial.C (elemSymmMatrix r M') * Polynomial.X ^ (n + 1 - r)
  let pA : Polynomial ℝ :=
    ∑ r ∈ Finset.range (n + 1),
      Polynomial.C (elemSymmMatrix r (Matrix.diagonal μ)) * Polynomial.X ^ (n - r)
  let pE : Fin n → Polynomial ℝ := fun i =>
    ∑ r ∈ Finset.range n, Polynomial.C (esymmErase r μ i) * Polynomial.X ^ (n - 1 - r)
  let pR : Polynomial ℝ :=
    (Polynomial.X + Polynomial.C (M 0 0)) * pA -
      ∑ i : Fin n, Polynomial.C ((c i) ^ 2) * pE i
  have heval : ∀ t : ℝ, pL.eval t = pR.eval t := fun t => by
    have h1 : pL.eval t = (t • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) + M').det := by
      simp only [pL, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact (det_smul_one_add_eq_sum M' t).symm
    have h2 : pA.eval t = ∏ j : Fin n, (t + μ j) := by
      simp only [pA, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, elemSymmMatrix_diagonal]
      have := prod_add_eq_sum_esymm (Finset.univ : Finset (Fin n)) μ t
      simpa using this.symm
    have h3 : ∀ i : Fin n, (pE i).eval t = ∏ j ∈ Finset.univ.erase i, (t + μ j) := fun i => by
      simp only [pE, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, esymmErase_eq_sum]
      have hcard : (Finset.univ.erase i).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hn1 : 1 ≤ n := by omega
      have := prod_add_eq_sum_esymm (Finset.univ.erase i) μ t
      rw [hcard, Nat.sub_add_cancel hn1] at this
      exact this.symm
    rw [h1, hM'_eq t, det_bordered_diag]
    simp only [pR, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, poly_eval_sum, h2, h3]
  have hp_eq : pL = pR := Polynomial.funext heval
  have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff (n + 1 - k)) hp_eq
  have hcL : pL.coeff (n + 1 - k) = elemSymmMatrix k M' := by
    simp only [pL, poly_coeff_sum]
    rw [Finset.sum_eq_single k]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro r hr hrk
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hrn : r ≤ n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      have hne : n + 1 - k ≠ n + 1 - r := by omega
      simp [hne]
    · intro hk'; exact absurd (Finset.mem_range.2 (by omega)) hk'
  have hcXA : (Polynomial.X * pA).coeff (n + 1 - k) = elemSymmMatrix k (Matrix.diagonal μ) := by
    by_cases hkn : k ≤ n
    · have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, Polynomial.coeff_X_mul]
      simp only [pA, poly_coeff_sum]
      rw [Finset.sum_eq_single k]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro r hr hrk
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hrn : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
        have hne : n - k ≠ n - r := by omega
        simp [hne]
      · intro hk'; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hkn)) hk'
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      rw [Nat.sub_self, Polynomial.coeff_X_mul_zero, elemSymmMatrix_of_gt (Nat.lt_succ_self n)]
  have hcA1 : pA.coeff (n + 1 - k) = elemSymmMatrix (k - 1) (Matrix.diagonal μ) := by
    simp only [pA, poly_coeff_sum]
    rw [Finset.sum_eq_single (k - 1)]
    · have hsub : n - (k - 1) = n + 1 - k := by omega
      simp [hsub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro r hr hrk
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hrn : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      have hne : n + 1 - k ≠ n - r := by omega
      simp [hne]
    · intro hk'; exact absurd (Finset.mem_range.2 (by omega)) hk'
  have hcE : ∀ i : Fin n, (pE i).coeff (n + 1 - k) = esymmErase (k - 2) μ i := fun i => by
    simp only [pE, poly_coeff_sum]
    rw [Finset.sum_eq_single (k - 2)]
    · have hsub : n - 1 - (k - 2) = n + 1 - k := by omega
      simp [hsub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro r hr hrk
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hrn : r ≤ n - 1 := by have := Finset.mem_range.1 hr; omega
      have hne : n + 1 - k ≠ n - 1 - r := by omega
      simp [hne]
    · intro hk'; exact absurd (Finset.mem_range.2 (by omega)) hk'
  have hcR : pR.coeff (n + 1 - k) =
      M 0 0 * elemSymmMatrix (k - 1) (Matrix.diagonal μ) + elemSymmMatrix k (Matrix.diagonal μ) -
        ∑ i : Fin n, (c i) ^ 2 * esymmErase (k - 2) μ i := by
    simp only [pR, add_mul, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      poly_coeff_sum, hcXA, hcA1, hcE]
    ring
  rw [hS_conj, ← hcL, hcoeff, hcR, ← hS_A' (k - 1), ← hS_A' k, ← hquad_c]

end TauCeti.PDE
