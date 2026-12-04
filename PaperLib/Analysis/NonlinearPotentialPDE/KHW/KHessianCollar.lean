/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianMollifier

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rank-1 $k$-Hessian Update, Collar Barriers, and Smooth Regularized Maximum

This module provides the geometric and smooth gluing primitives used to construct global
$C^2(\Omega) \cap \Phi^k(\Omega)$ approximations of $k$-subharmonic functions on uniformly
$(k - 1)$-convex $C^2$ domains:

1. **Rank-1 update identity** (`elemSymmMatrix_add_smul_vecMulVec`):
   $S_j(H + t
u
u^	op) = S_j(H) + t S_{j-1}(P_
u H P_
u)$ for unit $
u$.
2. **Collar barrier** (`exists_kAdmissible_collar_barrier`): for every uniformly $(k - 1)$-convex
   $C^2$ domain $\Omega = \{\rho < 0\}$, $b(x) = e^{A_0 \rho(x)} - 1 \in C^2(\mathbb{R}^N)$
   satisfies $D^2 b(x) \in \Gamma_k$ on a collar $\{-	au_0 \le \rho(x) \le 0\}$ of $\partial\Omega$.
3. **Smooth regularized maximum** (`smoothStep`, `smoothPosPart`, `smoothMax`): preserves $C^2$
   regularity and $D^2 \in \overline{\Gamma}_k$.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Polynomial Set Topology
open scoped CompactlySupported ENNReal NNReal Matrix Matrix.Norms.Operator RealInnerProductSpace

namespace TauCeti.PDE

/-! ### 1. Orthogonal Invariance, Householder Reflection, and Rank-1 Update Identity -/

section RankOneUpdate

variable {N : ℕ}

/-- Orthogonal conjugation invariance of elementary symmetric matrix polynomials:
$S_j(Q^\top A Q) = S_j(A)$ whenever $Q^\top Q = I$. -/
theorem elemSymmMatrix_conj_orthogonal (j : ℕ) {Q A : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Qᵀ * Q = 1) :
    elemSymmMatrix j (Qᵀ * A * Q) = elemSymmMatrix j A := by
  rw [← elemSymmMatrixR_real, ← elemSymmMatrixR_real,
    elemSymmMatrixR_eq_coeff_det, elemSymmMatrixR_eq_coeff_det]
  congr 1
  have hQ_map :
      (Qᵀ.map Polynomial.C) * (Q.map Polynomial.C) = (1 : Matrix (Fin N) (Fin N) ℝ[X]) := by
    rw [← Matrix.map_mul, hQ]
    refine Matrix.ext fun i l ↦ ?_
    by_cases h : i = l <;> simp [h, Matrix.one_apply]
  have hfactor :
      1 + (Polynomial.X : ℝ[X]) • (Qᵀ * A * Q).map Polynomial.C =
        Qᵀ.map Polynomial.C * (1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C) *
          Q.map Polynomial.C := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hQ_map, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    rw [← Matrix.map_mul, ← Matrix.map_mul]
  rw [hfactor, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hQ_map,
    Matrix.det_one, one_mul]

/-- Householder reflection sending the first basis vector $e_0$ to any given unit vector $\nu$. -/
theorem exists_orthogonal_mulVec_single (hN : 1 ≤ N) {ν : Fin N → ℝ} (hν : ν ⬝ᵥ ν = 1) :
    ∃ Q : Matrix (Fin N) (Fin N) ℝ,
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ Q *ᵥ Pi.single ⟨0, hN⟩ (1 : ℝ) = ν := by
  let i₀ : Fin N := ⟨0, hN⟩
  let e₀ : Fin N → ℝ := Pi.single i₀ (1 : ℝ)
  by_cases hEq : ν = e₀
  · refine ⟨1, by simp, by simp, ?_⟩
    rw [Matrix.one_mulVec, hEq]
  · let w : Fin N → ℝ := ν - e₀
    set s : ℝ := w ⬝ᵥ w
    have hs_pos : 0 < s := by
      have hnn : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
      refine lt_of_le_of_ne hnn fun h0 ↦ hEq ?_
      have hall : ∀ i : Fin N, w i * w i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (w j))).mp h0.symm i
          (Finset.mem_univ i)
      ext i
      have hwi : w i = 0 := mul_self_eq_zero.mp (hall i)
      exact sub_eq_zero.mp hwi
    have he₀_dot : e₀ ⬝ᵥ e₀ = 1 := by
      simp [dotProduct, e₀, Pi.single_apply]
    have hνe₀ : ν ⬝ᵥ e₀ = ν i₀ := by
      simp [dotProduct, e₀, Pi.single_apply]
    have hs_val : s = 2 * (1 - ν i₀) := by
      have h1 : s = ν ⬝ᵥ ν - 2 * (ν ⬝ᵥ e₀) + e₀ ⬝ᵥ e₀ := by
        simp only [s, w, dotProduct, Pi.sub_apply]
        calc ∑ i : Fin N, (ν i - e₀ i) * (ν i - e₀ i)
            = ∑ i : Fin N, (ν i * ν i - 2 * (ν i * e₀ i) + e₀ i * e₀ i) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (∑ i, ν i * ν i) - 2 * (∑ i, ν i * e₀ i) + ∑ i, e₀ i * e₀ i := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h1, hν, hνe₀, he₀_dot]; ring
    let Q : Matrix (Fin N) (Fin N) ℝ := 1 - (2 / s) • Matrix.vecMulVec w w
    have hQT : Qᵀ = Q := by
      ext i j
      simp [Q, Matrix.vecMulVec_apply, mul_comm, Matrix.one_apply, eq_comm]
    have hww : Matrix.vecMulVec w w * Matrix.vecMulVec w w = s • Matrix.vecMulVec w w := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
      calc ∑ m : Fin N, w i * w m * (w m * w j)
          = (∑ m : Fin N, w m * w m) * (w i * w j) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
        _ = s * (w i * w j) := rfl
    have hQQ : Q * Q = 1 := by
      simp only [Q, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hww]
      have hc : 2 / s * (2 / s) * s = 2 / s + 2 / s := by field_simp [hs_pos.ne']; ring
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      linear_combination (Matrix.vecMulVec w w i j) * hc
    have hQe₀ : Q *ᵥ e₀ = ν := by
      ext i
      have hwe₀ : w ⬝ᵥ e₀ = -s / 2 := by
        have h1 : w ⬝ᵥ e₀ = w i₀ := by simp [dotProduct, e₀, Pi.single_apply]
        have h2 : w i₀ = ν i₀ - 1 := by simp [w, e₀]
        linarith
      simp only [Q, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      have hmv : (Matrix.vecMulVec w w *ᵥ e₀) i = w i * (w ⬝ᵥ e₀) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmv, hwe₀]
      have hcancel : 2 / s * (w i * (-s / 2)) = -w i := by field_simp [hs_pos.ne']
      rw [hcancel]
      simp [w]
    exact ⟨Q, by rw [hQT, hQQ], by rw [hQT, hQQ], hQe₀⟩

/-- **Rank-1 Update Identity for Elementary Symmetric Matrix Polynomials**: for $N \ge 1$,
$j \ge 1$, any matrix $H \in \mathbb{R}^{N\times N}$, any unit vector $\nu \in \mathbb{R}^N$
($\nu \cdot \nu = 1$), $P = I - \nu\nu^\top$, and $t \in \mathbb{R}$,
$$S_j(H + t \nu\nu^\top) = S_j(H) + t \, S_{j-1}(P H P).$$ -/
theorem elemSymmMatrix_add_smul_vecMulVec (hN : 1 ≤ N) {j : ℕ} (hj : 1 ≤ j)
    (H : Matrix (Fin N) (Fin N) ℝ) {ν : Fin N → ℝ} (hν : ν ⬝ᵥ ν = 1) (t : ℝ) :
    elemSymmMatrix j (H + t • Matrix.vecMulVec ν ν) =
      elemSymmMatrix j H +
        t * elemSymmMatrix (j - 1)
          ((1 - Matrix.vecMulVec ν ν) * H * (1 - Matrix.vecMulVec ν ν)) := by
  let i₀ : Fin N := ⟨0, hN⟩
  let e₀ : Fin N → ℝ := Pi.single i₀ (1 : ℝ)
  obtain ⟨Q, hQTQ, hQQT, hQe₀⟩ := exists_orthogonal_mulVec_single hN hν
  have hQTν : Qᵀ *ᵥ ν = e₀ := by
    rw [← hQe₀, Matrix.mulVec_mulVec, hQTQ, Matrix.one_mulVec]
  set H' : Matrix (Fin N) (Fin N) ℝ := Qᵀ * H * Q
  have hQνQ : Qᵀ * Matrix.vecMulVec ν ν * Q = Matrix.vecMulVec e₀ e₀ := by
    ext i l
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    have h1 : (∑ m : Fin N, (∑ r : Fin N, Qᵀ i r * (ν r * ν m)) * Q m l) =
        (Qᵀ *ᵥ ν) i * (Qᵀ *ᵥ ν) l := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      calc ∑ m : Fin N, (∑ r : Fin N, Q r i * (ν r * ν m)) * Q m l
          = ∑ m : Fin N, (∑ r : Fin N, Q r i * ν r) * (Q m l * ν m) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ = (∑ r : Fin N, Q r i * ν r) * (∑ m : Fin N, Q m l * ν m) := by
            rw [← Finset.mul_sum]
    rw [h1, hQTν]
  let P₀ : Matrix (Fin N) (Fin N) ℝ := 1 - Matrix.vecMulVec e₀ e₀
  have hQPQ : Qᵀ * (1 - Matrix.vecMulVec ν ν) * Q = P₀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQTQ, hQνQ]
  have hconj1 : Qᵀ * (H + t • Matrix.vecMulVec ν ν) * Q = H' + t • Matrix.vecMulVec e₀ e₀ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hQνQ]
  have hconj2 :
      Qᵀ * ((1 - Matrix.vecMulVec ν ν) * H * (1 - Matrix.vecMulVec ν ν)) * Q = P₀ * H' * P₀ := by
    rw [← hQPQ]
    simp only [H', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᵀ, hQQT, Matrix.one_mul, ← Matrix.mul_assoc Q Qᵀ, hQQT,
      Matrix.one_mul]
  rw [← elemSymmMatrix_conj_orthogonal j hQTQ (A := H + t • Matrix.vecMulVec ν ν), hconj1,
    ← elemSymmMatrix_conj_orthogonal j hQTQ (A := H),
    ← elemSymmMatrix_conj_orthogonal (j - 1) hQTQ
      (A := (1 - Matrix.vecMulVec ν ν) * H * (1 - Matrix.vecMulVec ν ν)), hconj2,
    ← elemSymmMatrixR_real, ← elemSymmMatrixR_real, ← elemSymmMatrixR_real,
    elemSymmMatrixR_eq_coeff_det, elemSymmMatrixR_eq_coeff_det, elemSymmMatrixR_eq_coeff_det]
  set M₀ : Matrix (Fin N) (Fin N) ℝ[X] := 1 + (Polynomial.X : ℝ[X]) • H'.map Polynomial.C
  set M₁ : Matrix (Fin N) (Fin N) ℝ[X] :=
    1 + (Polynomial.X : ℝ[X]) • (H' + t • Matrix.vecMulVec e₀ e₀).map Polynomial.C
  set M₂ : Matrix (Fin N) (Fin N) ℝ[X] :=
    1 + (Polynomial.X : ℝ[X]) • (P₀ * H' * P₀).map Polynomial.C
  let e₀P : Fin N → ℝ[X] := Pi.single i₀ (1 : ℝ[X])
  have hM₁_upd : M₁ = M₀.updateRow i₀ (M₀ i₀ + (Polynomial.C t * Polynomial.X) • e₀P) := by
    refine Matrix.ext fun i l ↦ ?_
    by_cases hi : i = i₀
    · subst hi
      by_cases hl : l = i₀
      · subst hl
        simp [M₁, M₀, e₀, e₀P, Matrix.vecMulVec_apply]
        ring
      · simp [M₁, M₀, hl, e₀, e₀P, Matrix.vecMulVec_apply]
    · simp [M₁, M₀, hi, e₀, Matrix.vecMulVec_apply]
  have hdet_upd :
      M₁.det = M₀.det + (Polynomial.C t * Polynomial.X) * (M₀.updateRow i₀ e₀P).det := by
    rw [hM₁_upd, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
  have hP₀H'P₀ : ∀ i l : Fin N,
      (P₀ * H' * P₀) i l = if i = i₀ ∨ l = i₀ then 0 else H' i l := by
    intro i l
    have hP₀_entry : ∀ a b : Fin N, P₀ a b = if a = b ∧ a ≠ i₀ then 1 else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab
        by_cases ha : a = i₀
        · subst ha; simp [P₀, e₀, Matrix.vecMulVec_apply]
        · simp [P₀, e₀, ha, Matrix.vecMulVec_apply]
      · by_cases ha : a = i₀
        · subst ha
          have hb : b ≠ i₀ := Ne.symm hab
          simp [P₀, e₀, hab, hb, Matrix.vecMulVec_apply]
        · simp [P₀, e₀, hab, ha, Matrix.vecMulVec_apply]
    simp only [Matrix.mul_apply, hP₀_entry]
    by_cases hi : i = i₀
    · simp [hi]
    · by_cases hl : l = i₀
      · simp [hl]
      · simp only [hi, hl, or_self, ↓reduceIte]
        rw [Finset.sum_eq_single l
          (fun b _ hbl ↦ by simp [hbl]) (fun h ↦ absurd (Finset.mem_univ l) h)]
        rw [Finset.sum_eq_single i
          (fun a _ hai ↦ by simp [hai.symm]) (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp [hi, hl]
  have hdet_M₂ : (M₀.updateRow i₀ e₀P).det = M₂.det := by
    rw [Matrix.det_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    by_cases hσ : σ i₀ = i₀
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi
        simp only [M₂, hσ, Matrix.updateRow_self, e₀P, Pi.single_eq_same, Matrix.add_apply,
          Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hP₀H'P₀,
          true_or, ↓reduceIte, map_zero, mul_zero, add_zero]
      · have hσi : σ i ≠ i₀ := fun h ↦ hi (σ.injective (h.trans hσ.symm))
        simp only [M₀, M₂, Matrix.updateRow_ne hσi, Matrix.add_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hP₀H'P₀, hσi, hi, or_self, ↓reduceIte]
    · have hne : σ.symm i₀ ≠ i₀ := fun h ↦ hσ (by
        calc σ i₀ = σ (σ.symm i₀) := congrArg σ h.symm
          _ = i₀ := Equiv.apply_symm_apply σ i₀)
      have hlhs0 : ∏ i : Fin N, M₀.updateRow i₀ e₀P (σ i) i = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm i₀)) ?_
        simp only [Equiv.apply_symm_apply, Matrix.updateRow_self, e₀P, Pi.single_eq_of_ne hne]
      have hrhs0 : ∏ i : Fin N, M₂ (σ i) i = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm i₀)) ?_
        simp only [M₂, Equiv.apply_symm_apply, Matrix.add_apply, Matrix.one_apply, hne.symm,
          ↓reduceIte, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hP₀H'P₀, true_or,
          map_zero, mul_zero, add_zero]
      rw [hlhs0, hrhs0]
  rw [hdet_upd, hdet_M₂, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Polynomial.coeff_X_mul]
  rfl

end RankOneUpdate

/-! ### 2. Hessian Chain Rule and Collar Barrier on Uniformly $(k - 1)$-Convex Domains -/

section CollarBarrier

variable {N : ℕ}

/-- Scalar chain rule for the Hessian matrix: for $\varphi \in C^2(\mathbb{R})$ at $f(x)$ and
$f \in C^2$ at $x$,
$$D^2(\varphi \circ f)(x) = \varphi'(f(x)) \, D^2 f(x) +
\varphi''(f(x)) \, (\nabla f(x))(\nabla f(x))^\top.$$ -/
theorem lpv_hessMat_comp_real {φ : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hφ : ContDiffAt ℝ 2 φ (f x)) (hf : ContDiffAt ℝ 2 f x) :
    euclidHessian (φ ∘ f) x =
      deriv φ (f x) • euclidHessian f x +
        deriv (deriv φ) (f x) •
          Matrix.vecMulVec (gradient f x).ofLp (gradient f x).ofLp := by
  have hcomp_cd : ContDiffAt ℝ 2 (φ ∘ f) x := hφ.comp x hf
  have hf_grad_coord : ∀ i : Fin N, fderiv ℝ f x (EuclideanSpace.single i 1) =
      (gradient f x).ofLp i := fun i ↦ by
    have h1 : inner ℝ (gradient f x) (EuclideanSpace.single i 1) =
        fderiv ℝ f x (EuclideanSpace.single i 1) := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [← h1, EuclideanSpace.inner_single_right]
    simp
  have hfderiv_ev : ∀ᶠ y in 𝓝 x, fderiv ℝ (φ ∘ f) y = deriv φ (f y) • fderiv ℝ f y := by
    have hφ_ev : ∀ᶠ z in 𝓝 (f x), DifferentiableAt ℝ φ z :=
      (hφ.eventually (by norm_num)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
    have hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
      (hf.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    filter_upwards [hf.continuousAt.eventually hφ_ev, hf_ev] with y hφy hfy
    have h1 : HasFDerivAt (φ ∘ f)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ (f y))).comp (fderiv ℝ f y)) y :=
      hφy.hasDerivAt.hasFDerivAt.comp y hfy.hasFDerivAt
    rw [h1.fderiv]
    ext v
    simp [mul_comm]
  have hderivφ_cd : ContDiffAt ℝ 1 (deriv φ) (f x) := by
    have h1 := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffAt (f x)
      (hφ.fderiv_right (m := 1) (by norm_num))
    have hfun : ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ φ) = deriv φ :=
      funext fun _ ↦ rfl
    rwa [hfun] at h1
  have hfd_coeff : HasFDerivAt (fun y ↦ deriv φ (f y))
      (deriv (deriv φ) (f x) • fderiv ℝ f x) x := by
    have h1 := (hderivφ_cd.differentiableAt one_ne_zero).hasDerivAt.hasFDerivAt.comp x
      (hf.differentiableAt (by norm_num)).hasFDerivAt
    have hclm :
        ContinuousLinearMap.toSpanSingleton ℝ (deriv (deriv φ) (f x)) ∘SL fderiv ℝ f x =
          deriv (deriv φ) (f x) • fderiv ℝ f x := by
      ext v
      simp [mul_comm]
    simpa [Function.comp_def, hclm] using h1
  have hfd_fderiv : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hfd_prod : HasFDerivAt (fun y ↦ deriv φ (f y) • fderiv ℝ f y)
      (deriv φ (f x) • fderiv ℝ (fderiv ℝ f) x +
        (deriv (deriv φ) (f x) • fderiv ℝ f x).smulRight (fderiv ℝ f x)) x :=
    hfd_coeff.smul hfd_fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ (φ ∘ f)) x =
      deriv φ (f x) • fderiv ℝ (fderiv ℝ f) x +
        (deriv (deriv φ) (f x) • fderiv ℝ f x).smulRight (fderiv ℝ f x) := by
    rw [Filter.EventuallyEq.fderiv_eq hfderiv_ev, hfd_prod.fderiv]
  ext i j
  rw [hessianMatrix_apply_eq_fderiv_fderiv hcomp_cd i j, hfd2]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    hessianMatrix_apply_eq_fderiv_fderiv hf i j, hf_grad_coord]
  ring

/-- Existence of a $C^2(\mathbb{R}^N)$ strictly $k$-admissible collar barrier
$b(x) = e^{A_0\rho(x)} - 1$ for any uniformly $(k - 1)$-convex $C^2$ domain
$\Omega = \{\rho < 0\}$. -/
theorem exists_kAdmissible_collar_barrier {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {ρ : EuclideanSpace ℝ (Fin N) → ℝ} {c : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hρ_cd : ContDiff ℝ 2 ρ) (hc : 0 < c)
    (hΩ_eq : Ω = {x | ρ x < 0}) (hfr_eq : frontier Ω = {x | ρ x = 0})
    (hgrad_ne : ∀ x ∈ frontier Ω, gradient ρ x ≠ 0)
    (hshape : ∀ x ∈ frontier Ω, ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 →
      c ≤ elemSymmMatrix j (tangentialShapeOp ρ x)) :
    ∃ (A₀ τ₀ : ℝ), 0 < A₀ ∧ 0 < τ₀ ∧
      ∀ x ∈ closure Ω, -τ₀ ≤ ρ x →
        IsStrictKAdmKW k
          (euclidHessian (fun y ↦ Real.exp (A₀ * ρ y) - 1) x) := by
  have hN : 1 ≤ N := hk1.trans hkN
  have hcl_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hfr_comp : IsCompact (frontier Ω) := hcl_comp.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  have hgrad_cont : Continuous (gradient ρ) := by
    have hfd_cont : Continuous (fderiv ℝ ρ) := hρ_cd.continuous_fderiv (by norm_num)
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp hfd_cont
  have hhess_cont : Continuous (euclidHessian ρ) := continuous_hessianMatrix_of_contDiff hρ_cd
  -- Choose A₀ > 0 so D²(e^{A₀ ρ} - 1) ∈ Γ_k on frontier Ω
  have hA₀_ex : ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ x ∈ frontier Ω,
      IsStrictKAdmKW k
        (euclidHessian (fun y ↦ Real.exp (A₀ * ρ y) - 1) x) := by
    rcases (frontier Ω).eq_empty_or_nonempty with hfr_emp | hfr_ne
    · exact ⟨1, one_pos, fun x hx ↦ absurd (hfr_emp ▸ hx) (Set.notMem_empty x)⟩
    · obtain ⟨xg, hxg_fr, hmin_g⟩ := hfr_comp.exists_isMinOn hfr_ne
        hgrad_cont.norm.continuousOn
      set δg : ℝ := ‖gradient ρ xg‖
      have hδg_pos : 0 < δg := norm_pos_iff.mpr (hgrad_ne xg hxg_fr)
      have hgrad_ge : ∀ x ∈ frontier Ω, δg ≤ ‖gradient ρ x‖ := fun x hx ↦ hmin_g hx
      have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ j ∈ Finset.Icc 1 k, ∀ x ∈ frontier Ω,
          -M ≤ elemSymmMatrix j (‖gradient ρ x‖⁻¹ • euclidHessian ρ x) := by
        have hMj : ∀ j : Fin (k + 1), ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ x ∈ frontier Ω,
            -Mj ≤ elemSymmMatrix j.1 (‖gradient ρ x‖⁻¹ • euclidHessian ρ x) := by
          intro j
          have hcont_j : ContinuousOn
              (fun x ↦ elemSymmMatrix j.1 (‖gradient ρ x‖⁻¹ • euclidHessian ρ x))
              (frontier Ω) := by
            have hinv : ContinuousOn (fun x ↦ ‖gradient ρ x‖⁻¹) (frontier Ω) :=
              hgrad_cont.norm.continuousOn.inv₀ fun x hx ↦ (norm_pos_iff.mpr (hgrad_ne x hx)).ne'
            have hsmul : ContinuousOn
                (fun x ↦ ‖gradient ρ x‖⁻¹ • euclidHessian ρ x) (frontier Ω) :=
              hinv.smul hhess_cont.continuousOn
            exact (contDiff_elemSymmMatrix (N := N)
              (r := (0 : WithTop ℕ∞)) j.1).continuous.comp_continuousOn hsmul
          obtain ⟨xm, _, hmin_j⟩ := hfr_comp.exists_isMinOn hfr_ne hcont_j
          refine ⟨max (-(elemSymmMatrix j.1 (‖gradient ρ xm‖⁻¹ • euclidHessian ρ xm))) 0,
            le_max_right _ _, fun x hx ↦ ?_⟩
          have h1 : elemSymmMatrix j.1 (‖gradient ρ xm‖⁻¹ • euclidHessian ρ xm) ≤
              elemSymmMatrix j.1 (‖gradient ρ x‖⁻¹ • euclidHessian ρ x) := hmin_j hx
          have h2 : -(elemSymmMatrix j.1 (‖gradient ρ xm‖⁻¹ • euclidHessian ρ xm)) ≤
              max (-(elemSymmMatrix j.1 (‖gradient ρ xm‖⁻¹ • euclidHessian ρ xm))) 0 :=
            le_max_left _ _
          linarith
        choose Mj hMj_nn hMj_bd using hMj
        refine ⟨∑ j : Fin (k + 1), Mj j, Finset.sum_nonneg fun j _ ↦ hMj_nn j,
          fun j hj x hx ↦ ?_⟩
        have hjk : j < k + 1 := Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2
        have hle : Mj ⟨j, hjk⟩ ≤ ∑ m : Fin (k + 1), Mj m :=
          Finset.single_le_sum (fun m _ ↦ hMj_nn m) (Finset.mem_univ (⟨j, hjk⟩ : Fin (k + 1)))
        linarith [hMj_bd ⟨j, hjk⟩ x hx]
      obtain ⟨M, hM_nn, hM_bd⟩ := hM_ex
      set c₀ : ℝ := min c 1
      have hc₀_pos : 0 < c₀ := lt_min hc one_pos
      set A₀ : ℝ := (M + 1) / (δg * c₀)
      have hA₀_pos : 0 < A₀ := by positivity
      refine ⟨A₀, hA₀_pos, fun x hx ↦ ?_⟩
      let φ : ℝ → ℝ := fun t ↦ Real.exp (A₀ * t) - 1
      have hφ_cd : ContDiff ℝ 2 φ :=
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const
      have hφ1 : ∀ t, deriv φ t = A₀ * Real.exp (A₀ * t) := fun t ↦ by
        have h1 : HasDerivAt (fun s ↦ A₀ * s) A₀ t := by
          simpa using (hasDerivAt_id t).const_mul A₀
        have h2 : HasDerivAt φ (Real.exp (A₀ * t) * A₀) t :=
          (h1.exp).sub_const 1
        rw [h2.deriv]; ring
      have hφ2 : ∀ t, deriv (deriv φ) t = A₀ ^ 2 * Real.exp (A₀ * t) := fun t ↦ by
        have hfun : deriv φ = fun s ↦ A₀ * Real.exp (A₀ * s) := funext hφ1
        rw [hfun]
        have h1 : HasDerivAt (fun s ↦ A₀ * s) A₀ t := by
          simpa using (hasDerivAt_id t).const_mul A₀
        have h2 := (h1.exp).const_mul A₀
        rw [h2.deriv]; ring
      have hρx : ρ x = 0 := by rw [hfr_eq] at hx; exact hx
      have hH_eq : euclidHessian (fun y ↦ Real.exp (A₀ * ρ y) - 1) x =
          (A₀ * ‖gradient ρ x‖) •
            (‖gradient ρ x‖⁻¹ • euclidHessian ρ x +
              (A₀ * ‖gradient ρ x‖) •
                Matrix.vecMulVec ((‖gradient ρ x‖⁻¹ • gradient ρ x).ofLp)
                  ((‖gradient ρ x‖⁻¹ • gradient ρ x).ofLp)) := by
        change euclidHessian (φ ∘ ρ) x = _
        rw [lpv_hessMat_comp_real hφ_cd.contDiffAt hρ_cd.contDiffAt, hφ1, hφ2, hρx,
          mul_zero, Real.exp_zero, mul_one, mul_one]
        have hg_ne : ‖gradient ρ x‖ ≠ 0 := (norm_pos_iff.mpr (hgrad_ne x hx)).ne'
        ext i l
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
          PiLp.smul_apply]
        field_simp [hg_ne]
      have hH_herm : (euclidHessian (fun y ↦ Real.exp (A₀ * ρ y) - 1) x).IsHermitian :=
        isHermitian_hessianMatrix_of_contDiffAt (hφ_cd.comp hρ_cd).contDiffAt
      rw [isStrictKAdmKW_iff]
      refine ⟨hH_herm, fun j hj1 hjk ↦ ?_⟩
      rw [hH_eq, kw_elemSymm_smul]
      set g : EuclideanSpace ℝ (Fin N) := gradient ρ x
      set ν : Fin N → ℝ := (‖g‖⁻¹ • g).ofLp
      have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr (hgrad_ne x hx)
      have hν_unit : ν ⬝ᵥ ν = 1 := by
        rw [dotProduct_ofLp_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hg_pos), inv_mul_cancel₀ hg_pos.ne', one_pow]
      rw [elemSymmMatrix_add_smul_vecMulVec hN hj1 _ hν_unit]
      have hP_eq :
          (1 - Matrix.vecMulVec ν ν) * (‖g‖⁻¹ • euclidHessian ρ x) * (1 - Matrix.vecMulVec ν ν) =
            tangentialShapeOp ρ x := by
        rw [tangentialShapeOp_def, Matrix.mul_smul, Matrix.smul_mul]
      rw [hP_eq]
      have hshape_ge : c₀ ≤ elemSymmMatrix (j - 1) (tangentialShapeOp ρ x) := by
        by_cases hj_one : j = 1
        · subst hj_one
          simp only [Nat.sub_self, elemSymmMatrix_zero]
          exact min_le_right c 1
        · exact (min_le_left c 1).trans (hshape x hx (j - 1) (by omega) (by omega))
      have hM_j : -M ≤ elemSymmMatrix j (‖g‖⁻¹ • euclidHessian ρ x) :=
        hM_bd j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩) x hx
      have hterm_pos : 0 < elemSymmMatrix j (‖g‖⁻¹ • euclidHessian ρ x) +
          (A₀ * ‖g‖) * elemSymmMatrix (j - 1) (tangentialShapeOp ρ x) := by
        have h1 : A₀ * δg * c₀ ≤ (A₀ * ‖g‖) * elemSymmMatrix (j - 1) (tangentialShapeOp ρ x) := by
          have h2 : A₀ * δg ≤ A₀ * ‖g‖ :=
            mul_le_mul_of_nonneg_left (hgrad_ge x hx) hA₀_pos.le
          have h3 : 0 ≤ A₀ * δg := by positivity
          exact mul_le_mul h2 hshape_ge hc₀_pos.le (by positivity)
        have h2 : A₀ * δg * c₀ = M + 1 := by
          dsimp only [A₀]; field_simp [hδg_pos.ne', hc₀_pos.ne']
        linarith
      exact mul_pos (pow_pos (mul_pos hA₀_pos hg_pos) j) hterm_pos
  obtain ⟨A₀, hA₀_pos, hfr_adm⟩ := hA₀_ex
  let b : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ Real.exp (A₀ * ρ y) - 1
  have hb_cd : ContDiff ℝ 2 b :=
    (Real.contDiff_exp.comp (contDiff_const.mul hρ_cd)).sub contDiff_const
  have hb_hess_cont : Continuous (euclidHessian b) := continuous_hessianMatrix_of_contDiff hb_cd
  let W : Set (EuclideanSpace ℝ (Fin N)) :=
    ⋂ j ∈ Finset.Icc 1 k, {x | 0 < elemSymmMatrix j (euclidHessian b x)}
  have hWo : IsOpen W := isOpen_biInter_finset fun j _ ↦
    isOpen_lt continuous_const
      ((contDiff_elemSymmMatrix (N := N) (r := (0 : WithTop ℕ∞)) j).continuous.comp hb_hess_cont)
  have hfr_sub_W : frontier Ω ⊆ W := fun x hx ↦ by
    simp only [W, Set.mem_iInter]
    intro j hj
    exact ((isStrictKAdmKW_iff k _).mp (hfr_adm x hx)).2 j
      (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  have hcl_le0 : ∀ x ∈ closure Ω, ρ x ≤ 0 := fun x hx ↦ by
    have hsub : Ω ⊆ {y | ρ y ≤ 0} := fun y hy ↦ by
      rw [hΩ_eq] at hy
      exact le_of_lt (show ρ y < 0 from hy)
    exact closure_minimal hsub (isClosed_le hρ_cd.continuous continuous_const) hx
  let K : Set (EuclideanSpace ℝ (Fin N)) := closure Ω \ W
  have hK_comp : IsCompact K := hcl_comp.diff hWo
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨A₀, 1, hA₀_pos, one_pos, fun x hx _ ↦ ?_⟩
    have hxW : x ∈ W := by
      by_contra hnot
      have : x ∈ K := ⟨hx, hnot⟩
      rw [hK_emp] at this; exact this
    rw [isStrictKAdmKW_iff]
    refine ⟨isHermitian_hessianMatrix_of_contDiffAt hb_cd.contDiffAt, fun j hj1 hjk ↦ ?_⟩
    simp only [W, Set.mem_iInter] at hxW
    exact hxW j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)
  · obtain ⟨xMax, hxMax_K, hmax_ρ⟩ := hK_comp.exists_isMaxOn hK_ne hρ_cd.continuous.continuousOn
    have hxMax_neg : ρ xMax < 0 := by
      have hle : ρ xMax ≤ 0 := hcl_le0 xMax hxMax_K.1
      refine lt_of_le_of_ne hle fun h0 ↦ hxMax_K.2 (hfr_sub_W ?_)
      rw [hfr_eq]; exact h0
    refine ⟨A₀, -ρ xMax / 2, hA₀_pos, by linarith, fun x hx hρx ↦ ?_⟩
    have hxW : x ∈ W := by
      by_contra hnot
      have hle : ρ x ≤ ρ xMax := hmax_ρ ⟨hx, hnot⟩
      linarith
    rw [isStrictKAdmKW_iff]
    refine ⟨isHermitian_hessianMatrix_of_contDiffAt hb_cd.contDiffAt, fun j hj1 hjk ↦ ?_⟩
    simp only [W, Set.mem_iInter] at hxW
    exact hxW j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)

end CollarBarrier

/-! ### 3. Smooth Regularized Maximum Preserving $C^2$ and $D^2 \in \overline{\Gamma}_k$ -/

section SmoothMax

variable {N : ℕ}

/-- Odd-centered smooth step function $s_\eta \in C^\infty(\mathbb{R})$ transitioning from $0$ on
$(-\infty, -\eta]$ to $1$ on $[\eta, \infty)$ with $s_\eta(-u) = 1 - s_\eta(u)$. -/
def smoothStep (η u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + Real.smoothTransition (u / η) - Real.smoothTransition (-u / η))

/-- Smooth regularized positive part $\phi_\eta(t) = \int_{-\eta}^t s_\eta(u)\,du$. -/
def smoothPosPart (η t : ℝ) : ℝ :=
  ∫ u in (-η)..t, smoothStep η u

/-- Smooth regularized maximum $\widetilde{\max}_\eta(a, b) = b + \phi_\eta(a - b)$. -/
def smoothMax (η a b : ℝ) : ℝ :=
  b + smoothPosPart η (a - b)

theorem smoothMax_apply (η a b : ℝ) : smoothMax η a b = b + smoothPosPart η (a - b) := by rfl

@[simp]
theorem smoothStep_zero (η : ℝ) : smoothStep η 0 = 1 / 2 := by
  simp [smoothStep]

@[simp]
theorem smoothPosPart_neg_self (η : ℝ) : smoothPosPart η (-η) = 0 := by
  simp [smoothPosPart]

@[simp]
theorem smoothMax_self (η a : ℝ) : smoothMax η a a = a + smoothPosPart η 0 := by
  simp [smoothMax]

theorem smoothStep_neg (η u : ℝ) : smoothStep η (-u) = 1 - smoothStep η u := by
  unfold smoothStep
  rw [neg_neg]
  ring

theorem contDiff_smoothStep (η : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothStep η) :=
  contDiff_const.mul ((contDiff_const.add
    (Real.smoothTransition.contDiff.comp (contDiff_id.div_const η))).sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.neg.div_const η)))

theorem smoothStep_mem_Icc (η u : ℝ) : 0 ≤ smoothStep η u ∧ smoothStep η u ≤ 1 := by
  unfold smoothStep
  have h1 := Real.smoothTransition.nonneg (u / η)
  have h2 := Real.smoothTransition.le_one (u / η)
  have h3 := Real.smoothTransition.nonneg (-u / η)
  have h4 := Real.smoothTransition.le_one (-u / η)
  constructor <;> linarith

theorem monotone_smoothStep {η : ℝ} (hη : 0 < η) : Monotone (smoothStep η) := by
  intro a b hab
  unfold smoothStep
  have h1 : Real.smoothTransition (a / η) ≤ Real.smoothTransition (b / η) :=
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right hab hη.le)
  have h2 : Real.smoothTransition (-b / η) ≤ Real.smoothTransition (-a / η) :=
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (neg_le_neg hab) hη.le)
  linarith

theorem smoothStep_eq_zero_of_le {η u : ℝ} (hη : 0 < η) (hu : u ≤ -η) :
    smoothStep η u = 0 := by
  unfold smoothStep
  have h1 : u / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  have h2 : 1 ≤ -u / η := (one_le_div hη).mpr (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos h1, Real.smoothTransition.one_of_one_le h2]
  ring

theorem smoothStep_eq_one_of_le {η u : ℝ} (hη : 0 < η) (hu : η ≤ u) :
    smoothStep η u = 1 := by
  have h0 := smoothStep_eq_zero_of_le hη (show -u ≤ -η by linarith)
  linarith [smoothStep_neg η u]

theorem hasDerivAt_smoothPosPart (η t : ℝ) :
    HasDerivAt (smoothPosPart η) (smoothStep η t) t := by
  have hc : Continuous (smoothStep η) := (contDiff_smoothStep η).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem deriv_smoothPosPart (η : ℝ) : deriv (smoothPosPart η) = smoothStep η :=
  funext fun t ↦ (hasDerivAt_smoothPosPart η t).deriv

theorem contDiff_smoothPosPart (η : ℝ) : ContDiff ℝ 2 (smoothPosPart η) := by
  refine (contDiff_succ_iff_deriv (n := (1 : ℕ∞))).mpr ?_
  refine ⟨fun t ↦ (hasDerivAt_smoothPosPart η t).differentiableAt, by simp, ?_⟩
  rw [deriv_smoothPosPart]
  exact (contDiff_smoothStep η).of_le (by simp)

theorem deriv_smoothStep_nonneg {η : ℝ} (hη : 0 < η) (t : ℝ) :
    0 ≤ deriv (smoothStep η) t := by
  have hhas := ((contDiff_smoothStep η).differentiable (by simp) t).hasDerivAt
  have hsub : Tendsto (fun s ↦ s - t) (𝓝[>] t) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have hc : Tendsto (fun s : ℝ ↦ s - t) (𝓝 t) (𝓝 0) := by
          simpa using (tendsto_id.sub (tendsto_const_nhds (x := t)) :
            Tendsto (fun s : ℝ ↦ s - t) (𝓝 t) (𝓝 (t - t)))
        exact hc.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (sub_pos.mpr hs).ne')
  have hslope : Tendsto (fun s ↦ (s - t)⁻¹ * (smoothStep η s - smoothStep η t))
      (𝓝[>] t) (𝓝 (deriv (smoothStep η) t)) := by
    simpa [Function.comp_def, smul_eq_mul, add_sub_cancel] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hhas).comp hsub
  exact ge_of_tendsto hslope (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hts : t < s := Set.mem_Ioi.mp hs
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hts.le))
      (sub_nonneg.mpr (monotone_smoothStep hη hts.le)))

theorem smoothPosPart_eq_zero_of_le {η t : ℝ} (hη : 0 < η) (ht : t ≤ -η) :
    smoothPosPart η t = 0 := by
  unfold smoothPosPart
  rw [intervalIntegral.integral_symm, neg_eq_zero]
  exact (intervalIntegral.integral_congr fun u hu ↦
    smoothStep_eq_zero_of_le hη (by rw [Set.uIcc_of_le ht] at hu; exact hu.2)).trans
    intervalIntegral.integral_zero

theorem smoothPosPart_self (η : ℝ) : smoothPosPart η η = η := by
  have hc : Continuous (smoothStep η) := (contDiff_smoothStep η).continuous
  have h1 : ∫ u in (-η)..η, smoothStep η (-u) = ∫ u in (-η)..η, smoothStep η u := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  have h2 : ∫ u in (-η)..η, smoothStep η (-u) =
      ∫ u in (-η)..η, ((1 : ℝ) - smoothStep η u) :=
    intervalIntegral.integral_congr fun u _ ↦ smoothStep_neg η u
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_neg_eq_add] at h2
  unfold smoothPosPart
  linarith

theorem smoothPosPart_eq_self_of_le {η t : ℝ} (hη : 0 < η) (ht : η ≤ t) :
    smoothPosPart η t = t := by
  have hc : Continuous (smoothStep η) := (contDiff_smoothStep η).continuous
  unfold smoothPosPart
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := η)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have htail : ∫ u in η..t, smoothStep η u = t - η := by
    have hcongr : ∫ u in η..t, smoothStep η u = ∫ _ in η..t, (1 : ℝ) :=
      intervalIntegral.integral_congr fun u hu ↦
        smoothStep_eq_one_of_le hη (by rw [Set.uIcc_of_le ht] at hu; exact hu.1)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  change smoothPosPart η η + ∫ u in η..t, smoothStep η u = t
  rw [smoothPosPart_self, htail]
  ring

theorem smoothPosPart_le_max_add {η t : ℝ} (hη : 0 < η) :
    smoothPosPart η t ≤ max 0 t + η := by
  have hc : Continuous (smoothStep η) := (contDiff_smoothStep η).continuous
  by_cases ht_neg : t ≤ -η
  · rw [smoothPosPart_eq_zero_of_le hη ht_neg]
    linarith [le_max_left (0 : ℝ) t]
  · have hge : -η ≤ t := (lt_of_not_ge ht_neg).le
    have hbound : smoothPosPart η t ≤ t + η := by
      unfold smoothPosPart
      calc ∫ u in (-η)..t, smoothStep η u
          ≤ ∫ _ in (-η)..t, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hge (hc.intervalIntegrable _ _)
              intervalIntegrable_const fun u _ ↦ (smoothStep_mem_Icc η u).2
        _ = t + η := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_neg_eq_add]
    by_cases ht0 : t ≤ 0
    · linarith [le_max_left (0 : ℝ) t]
    · linarith [le_max_right (0 : ℝ) t]

theorem smoothMax_eq_right_of_le {η a b : ℝ} (hη : 0 < η) (h : a ≤ b - η) :
    smoothMax η a b = b := by
  unfold smoothMax
  rw [smoothPosPart_eq_zero_of_le hη (by linarith), add_zero]

theorem smoothMax_eq_left_of_le {η a b : ℝ} (hη : 0 < η) (h : b + η ≤ a) :
    smoothMax η a b = a := by
  unfold smoothMax
  rw [smoothPosPart_eq_self_of_le hη (by linarith)]
  ring

theorem smoothMax_le_max_add {η a b : ℝ} (hη : 0 < η) :
    smoothMax η a b ≤ max a b + η := by
  unfold smoothMax
  have h1 := smoothPosPart_le_max_add (t := a - b) hη
  rcases le_total a b with hab | hba
  · rw [max_eq_left (by linarith : a - b ≤ 0)] at h1
    rw [max_eq_right hab]
    linarith
  · rw [max_eq_right (by linarith : 0 ≤ a - b)] at h1
    rw [max_eq_left hba]
    linarith

/-- Smooth regularized maximum of two $C^2$ $k$-admissible functions has
$D^2 \in \overline{\Gamma}_k$. -/
theorem hessianMatrix_smoothMax_isKAdmissible {k : ℕ} (hkN : k ≤ N) {η : ℝ} (hη : 0 < η)
    {f g : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hf_adm : IsKAdmissibleMatrix k (euclidHessian f x))
    (hg_adm : IsKAdmissibleMatrix k (euclidHessian g x)) :
    IsKAdmissibleMatrix k (euclidHessian (fun y ↦ smoothMax η (f y) (g y)) x) := by
  have hcomp_cd : ContDiffAt ℝ 2 (smoothPosPart η ∘ fun y ↦ f y - g y) x :=
    (contDiff_smoothPosPart η).contDiffAt.comp x (hf.sub hg)
  have hfun : (fun y ↦ smoothMax η (f y) (g y)) =
      fun y ↦ g y + (smoothPosPart η ∘ fun z ↦ f z - g z) y := rfl
  rw [hfun, hessianMatrix_add_of_contDiffAt hg hcomp_cd,
    lpv_hessMat_comp_real (contDiff_smoothPosPart η).contDiffAt (hf.sub hg),
    hessianMatrix_sub_of_contDiffAt hf hg, deriv_smoothPosPart]
  set θ : ℝ := smoothStep η (f x - g x)
  set σ : ℝ := deriv (smoothStep η) (f x - g x)
  have hθ := smoothStep_mem_Icc η (f x - g x)
  have hσ : 0 ≤ σ := deriv_smoothStep_nonneg hη (f x - g x)
  have hrew : euclidHessian g x +
      (θ • (euclidHessian f x - euclidHessian g x) +
        σ • Matrix.vecMulVec (gradient (fun z ↦ f z - g z) x).ofLp
          (gradient (fun z ↦ f z - g z) x).ofLp) =
      ((1 - θ) • euclidHessian g x + θ • euclidHessian f x) +
        σ • Matrix.vecMulVec (gradient (fun z ↦ f z - g z) x).ofLp
          (gradient (fun z ↦ f z - g z) x).ofLp := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hrew]
  set u : Fin N → ℝ := (gradient (fun z ↦ f z - g z) x).ofLp
  set P : Matrix (Fin N) (Fin N) ℝ := σ • Matrix.vecMulVec u u
  have hP_herm : P.IsHermitian := by
    ext i j
    simp [P, Matrix.vecMulVec_apply, mul_comm]
  have hP_psd : ∀ v : Fin N → ℝ, 0 ≤ v ⬝ᵥ (P *ᵥ v) := fun v ↦ by
    simp only [P, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul]
    have hsq : ∑ i : Fin N, v i * ∑ j : Fin N, σ * (u i * u j) * v j =
        σ * (∑ i : Fin N, v i * u i) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq]
    exact mul_nonneg hσ (sq_nonneg _)
  exact isKAdmissibleMatrix_add hkN
    (isKAdmissibleMatrix_add hkN
      (isKAdmissibleMatrix_smul (by linarith [hθ.2]) hg_adm)
      (isKAdmissibleMatrix_smul hθ.1 hf_adm))
    (kw_isKAdm_of_posSemidef k hP_herm hP_psd)

end SmoothMax

end TauCeti.PDE

end
