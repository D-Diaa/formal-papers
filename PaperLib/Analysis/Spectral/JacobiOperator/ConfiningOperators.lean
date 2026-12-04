/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.JacobiOperator.DiscreteEigenbasis
public import PaperLib.Analysis.Spectral.JacobiOperator.Unbounded

import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Confining Half-Line Jacobi Operators, Compact Resolvent, and Spectral Simplicity

Spectral theory of half-line Jacobi operators $J_{\max}(a, b)$ on $\ell^2(\mathbb{N}; \mathbb{C})$
with bounded off-diagonal weights ($|a_n| \le C$) and confining potential ($b_n \to +\infty$ or
$|b_n| \to \infty$).

## References

* G. Teschl, *Jacobi Operators and Completely Integrable Nonlinear Lattices*, AMS (2000), Ch. 2, 4.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I & IV*, Academic Press.
-/

public section

noncomputable section

open Filter Finset Module Submodule
open scoped ENNReal InnerProductSpace LinearPMap Topology

namespace JacobiOperator

private lemma pmap_congr_fun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T S : H →ₗ.[ℂ] H} (h : T = S) {x : H} (hx : x ∈ T.domain) (hx' : x ∈ S.domain) :
    T ⟨x, hx⟩ = S ⟨x, hx'⟩ := by subst h; rfl

/-! ### Bounded Off-Diagonal Jacobi Perturbation and Additive Decomposition -/

private lemma hasSum_lp_norm_sq_nat (ψ : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun n : ℕ ↦ ‖ψ n‖ ^ (2 : ℝ)) (‖ψ‖ ^ (2 : ℝ)) := by
  simpa only [ENNReal.toReal_ofNat] using
    lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ψ

private lemma hasSum_halfLineRightShift (ψ : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun n : ℕ ↦ ‖(match n with | 0 => (0 : ℂ) | k + 1 => ψ k)‖ ^ (2 : ℝ))
      (‖ψ‖ ^ (2 : ℝ)) := by
  rw [← hasSum_nat_add_iff' 1]; simpa using hasSum_lp_norm_sq_nat ψ

private lemma memℓp_halfLineRightShift (ψ : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun n : ℕ ↦ match n with | 0 => (0 : ℂ) | k + 1 => ψ k) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa only [ENNReal.toReal_ofNat] using (hasSum_halfLineRightShift ψ).summable

private def halfLineRightShift :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun ψ := ⟨fun n ↦ match n with | 0 => 0 | k + 1 => ψ k, memℓp_halfLineRightShift ψ⟩
  map_add' φ ψ := by ext n; simp only [lp.coeFn_add, Pi.add_apply]; cases n <;> simp
  map_smul' c ψ := by ext n; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; cases n <;> simp
  norm_map' ψ := by
    let S : lp (fun _ : ℕ ↦ ℂ) 2 :=
      ⟨fun n ↦ match n with | 0 => 0 | k + 1 => ψ k, memℓp_halfLineRightShift ψ⟩
    change ‖S‖ = ‖ψ‖
    have hsq : ‖S‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simpa only [Real.rpow_two] using
        (hasSum_lp_norm_sq_nat S).unique (hasSum_halfLineRightShift ψ)
    exact (sq_eq_sq₀ (norm_nonneg S) (norm_nonneg ψ)).mp hsq

@[simp] private lemma halfLineRightShift_apply_zero (ψ : lp (fun _ : ℕ ↦ ℂ) 2) :
    halfLineRightShift ψ 0 = 0 := by rfl

@[simp] private lemma halfLineRightShift_apply_succ (ψ : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    halfLineRightShift ψ (k + 1) = ψ k := by rfl

private lemma halfLineRightShift_single (n : ℕ) (c : ℂ) :
    halfLineRightShift (lp.single 2 n c) = lp.single 2 (n + 1) c := by
  ext m
  cases m with
  | zero =>
    rw [halfLineRightShift_apply_zero,
      lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 (n + 1) c (Nat.succ_ne_zero n).symm]
  | succ k =>
    rw [halfLineRightShift_apply_succ]
    by_cases hk : k = n
    · subst hk; simp
    · rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 n c hk,
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 (n + 1) c (by omega)]

private def halfLineLeftShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  ContinuousLinearMap.adjoint halfLineRightShift.toContinuousLinearMap

@[simp] private lemma halfLineLeftShift_apply (ψ : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    halfLineLeftShift ψ n = ψ (n + 1) := by
  have h1 : ⟪lp.single 2 n (1 : ℂ), halfLineLeftShift ψ⟫_ℂ = halfLineLeftShift ψ n := by
    simp [lp.inner_single_left]
  rw [← h1, halfLineLeftShift, ContinuousLinearMap.adjoint_inner_right]
  change ⟪halfLineRightShift (lp.single 2 n (1 : ℂ)), ψ⟫_ℂ = _
  rw [halfLineRightShift_single]; simp [lp.inner_single_left]

private lemma norm_halfLineLeftShift_le : ‖halfLineLeftShift‖ ≤ 1 := by
  rw [halfLineLeftShift, LinearIsometryEquiv.norm_map]
  exact halfLineRightShift.norm_toContinuousLinearMap_le

private def boundedDiagLp (c : ℕ → ℂ) {M : ℝ} (hc : ∀ n, ‖c n‖ ≤ M) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2) ⟨c, memℓp_infty ⟨M, by rintro _ ⟨n, rfl⟩; exact hc n⟩⟩

@[simp] private lemma boundedDiagLp_apply (c : ℕ → ℂ) {M : ℝ} (hc : ∀ n, ‖c n‖ ≤ M)
    (ψ : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) : boundedDiagLp c hc ψ n = c n * ψ n := by
  simp [boundedDiagLp]

private lemma memℓp_mul_of_bdd (c : ℕ → ℂ) {M : ℝ} (hc : ∀ n, ‖c n‖ ≤ M)
    (ψ : lp (fun _ : ℕ ↦ ℂ) 2) : Memℓp (fun n ↦ c n * ψ n) 2 := by
  have h2 := (boundedDiagLp c hc ψ).2
  rwa [show (fun n ↦ c n * ψ n) = (boundedDiagLp c hc ψ : ℕ → ℂ) by ext n; simp]

private lemma norm_ofReal_le {a : ℕ → ℝ} {C : ℝ} (hC : ∀ n, |a n| ≤ C) (n : ℕ) :
    ‖(a n : ℂ)‖ ≤ C := by simpa [Complex.norm_real, Real.norm_eq_abs] using hC n

private def jacobiOffDiagCLM (a : ℕ → ℝ) {C : ℝ} (hC : ∀ n, |a n| ≤ C) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  boundedDiagLp (fun n ↦ (a n : ℂ)) (norm_ofReal_le hC) ∘L halfLineLeftShift +
    halfLineRightShift.toContinuousLinearMap ∘L
      boundedDiagLp (fun n ↦ (a n : ℂ)) (norm_ofReal_le hC)

private lemma jacobiOffDiagCLM_apply (a : ℕ → ℝ) {C : ℝ} (hC : ∀ n, |a n| ≤ C)
    (ψ : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    jacobiOffDiagCLM a hC ψ n = match n with
      | 0 => (a 0 : ℂ) * ψ 1
      | k + 1 => (a (k + 1) : ℂ) * ψ (k + 2) + (a k : ℂ) * ψ k := by
  cases n <;> simp [jacobiOffDiagCLM]

private lemma memℓp_jacobiOffDiag (a : ℕ → ℝ) {C : ℝ} (hC : ∀ n, |a n| ≤ C)
    (ψ : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun n : ℕ ↦ match n with
      | 0 => (a 0 : ℂ) * ψ 1
      | k + 1 => (a (k + 1) : ℂ) * ψ (k + 2) + (a k : ℂ) * ψ k) 2 := by
  have h2 := (jacobiOffDiagCLM a hC ψ).2
  rwa [show (fun n : ℕ ↦ match n with
    | 0 => (a 0 : ℂ) * ψ 1 | k + 1 => (a (k + 1) : ℂ) * ψ (k + 2) + (a k : ℂ) * ψ k) =
      (jacobiOffDiagCLM a hC ψ : ℕ → ℂ) by ext n; exact (jacobiOffDiagCLM_apply a hC ψ n).symm]

/-- The bounded off-diagonal Jacobi operator $A_a$ on $\ell^2(\mathbb{N}; \mathbb{C})$
associated with uniformly bounded hopping coefficients $|a_n| \le C$. -/
def jacobiOffDiag (a : ℕ → ℝ) {C : ℝ} (hC : ∀ n, |a n| ≤ C) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toLinearMap :=
    { toFun := fun ψ ↦
        ⟨fun n : ℕ ↦ match n with
          | 0 => (a 0 : ℂ) * ψ 1
          | k + 1 => (a (k + 1) : ℂ) * ψ (k + 2) + (a k : ℂ) * ψ k,
          memℓp_jacobiOffDiag a hC ψ⟩
      map_add' := fun φ ψ ↦ by
        ext n; simp only [lp.coeFn_add, Pi.add_apply]; cases n <;> simp <;> ring
      map_smul' := fun c ψ ↦ by
        ext n; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; cases n <;> simp <;> ring }
  cont := by
    have heq : (fun ψ : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (⟨fun n : ℕ ↦ match n with
        | 0 => (a 0 : ℂ) * ψ 1 | k + 1 => (a (k + 1) : ℂ) * ψ (k + 2) + (a k : ℂ) * ψ k,
        memℓp_jacobiOffDiag a hC ψ⟩ : lp (fun _ : ℕ ↦ ℂ) 2)) = jacobiOffDiagCLM a hC := by
      ext ψ n; exact (jacobiOffDiagCLM_apply a hC ψ n).symm
    dsimp only; rw [heq]; exact (jacobiOffDiagCLM a hC).continuous

private lemma jacobiOffDiag_eq_jacobiOffDiagCLM (a : ℕ → ℝ) {C : ℝ} (hC : ∀ n, |a n| ≤ C) :
    jacobiOffDiag a hC = jacobiOffDiagCLM a hC := by
  ext ψ n; exact (jacobiOffDiagCLM_apply a hC ψ n).symm

/-- Definitional coordinate formula for `jacobiOffDiag`. -/
lemma jacobiOffDiag_def (a : ℕ → ℝ) {C : ℝ} (hC : ∀ n, |a n| ≤ C)
    (ψ : lp (fun _ : ℕ ↦ ℂ) 2) :
    (jacobiOffDiag a hC ψ : ℕ → ℂ) = fun n : ℕ ↦ match n with
      | 0 => (a 0 : ℂ) * ψ 1
      | k + 1 => (a (k + 1) : ℂ) * ψ (k + 2) + (a k : ℂ) * ψ k := by
  unfold jacobiOffDiag; rfl

/-- Boundary evaluation `(jacobiOffDiag a hC ψ) 0 = (a 0 : ℂ) * ψ 1`. -/
@[simp, grind =]
lemma jacobiOffDiag_apply_zero (a : ℕ → ℝ) {C : ℝ} (hC : ∀ n, |a n| ≤ C)
    (ψ : lp (fun _ : ℕ ↦ ℂ) 2) : jacobiOffDiag a hC ψ 0 = (a 0 : ℂ) * ψ 1 := by
  rw [jacobiOffDiag_def]

/-- Interior evaluation `(jacobiOffDiag a hC ψ) (n + 1)`. -/
@[simp, grind =]
lemma jacobiOffDiag_apply_succ (a : ℕ → ℝ) {C : ℝ} (hC : ∀ n, |a n| ≤ C)
    (ψ : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    jacobiOffDiag a hC ψ (n + 1) = (a (n + 1) : ℂ) * ψ (n + 2) + (a n : ℂ) * ψ n := by
  rw [jacobiOffDiag_def]

/-- `jacobiOffDiag a hC` is self-adjoint on $\ell^2(\mathbb{N}; \mathbb{C})$. -/
theorem isSelfAdjoint_jacobiOffDiag (a : ℕ → ℝ) {C : ℝ} (hC : ∀ n, |a n| ≤ C) :
    IsSelfAdjoint (jacobiOffDiag a hC) := by
  rw [jacobiOffDiag_eq_jacobiOffDiagCLM a hC, jacobiOffDiagCLM,
    ContinuousLinearMap.isSelfAdjoint_iff']
  let Ma := boundedDiagLp (fun n ↦ (a n : ℂ)) (norm_ofReal_le hC)
  have hMa : ContinuousLinearMap.adjoint Ma = Ma := by
    refine ((ContinuousLinearMap.eq_adjoint_iff Ma Ma).mpr fun φ ψ ↦ ?_).symm
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; refine tsum_congr fun n ↦ ?_
    simp only [Ma, boundedDiagLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
  have hSL : ContinuousLinearMap.adjoint halfLineLeftShift =
      halfLineRightShift.toContinuousLinearMap := by
    rw [halfLineLeftShift, ContinuousLinearMap.adjoint_adjoint]
  change ContinuousLinearMap.adjoint
      (Ma ∘L halfLineLeftShift + halfLineRightShift.toContinuousLinearMap ∘L Ma) =
    Ma ∘L halfLineLeftShift + halfLineRightShift.toContinuousLinearMap ∘L Ma
  simp only [map_add, ContinuousLinearMap.adjoint_comp, hMa, hSL]
  rw [← halfLineLeftShift, add_comm]

/-- Operator-norm bound `‖jacobiOffDiag a hC‖ ≤ 2 * C`. -/
theorem norm_jacobiOffDiag_le (a : ℕ → ℝ) {C : ℝ} (hC : ∀ n, |a n| ≤ C) :
    ‖jacobiOffDiag a hC‖ ≤ 2 * C := by
  rw [jacobiOffDiag_eq_jacobiOffDiagCLM a hC, jacobiOffDiagCLM]
  let Ma := boundedDiagLp (fun n ↦ (a n : ℂ)) (norm_ofReal_le hC)
  have hC0 : 0 ≤ C := (abs_nonneg (a 0)).trans (hC 0)
  have hMa : ‖Ma‖ ≤ C := by
    dsimp only [Ma, boundedDiagLp]; rw [lp.norm_diagonalCLM]
    exact lp.norm_le_of_forall_le hC0 (norm_ofReal_le hC)
  have h1 : ‖Ma ∘L halfLineLeftShift‖ ≤ C :=
    (ContinuousLinearMap.opNorm_comp_le Ma halfLineLeftShift).trans
      (by simpa [mul_one] using mul_le_mul hMa norm_halfLineLeftShift_le (norm_nonneg _) hC0)
  have h2 : ‖halfLineRightShift.toContinuousLinearMap ∘L Ma‖ ≤ C :=
    (ContinuousLinearMap.opNorm_comp_le _ Ma).trans
      (by
        simpa [one_mul] using mul_le_mul
          halfLineRightShift.norm_toContinuousLinearMap_le hMa (norm_nonneg _) zero_le_one)
  change ‖Ma ∘L halfLineLeftShift + halfLineRightShift.toContinuousLinearMap ∘L Ma‖ ≤ 2 * C
  exact (norm_add_le _ _).trans (by linarith)

private lemma halfLineFormalDiff_eq_diag_add_offDiag (a b : ℕ → ℝ) {C : ℝ}
    (hC : ∀ n, |a n| ≤ C) (ψ : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    halfLineFormalDiff a b (ψ : ℕ → ℂ) n = (b n : ℂ) * ψ n + jacobiOffDiag a hC ψ n := by
  cases n with
  | zero => rw [halfLineFormalDiff_zero, jacobiOffDiag_apply_zero]; ring
  | succ k => rw [halfLineFormalDiff_succ, jacobiOffDiag_apply_succ]; ring

private lemma halfLineFormalDiff_zero_left (b : ℕ → ℝ) (f : ℕ → ℂ) (n : ℕ) :
    halfLineFormalDiff 0 b f n = (b n : ℂ) * f n := by
  cases n <;> simp [halfLineFormalDiff_zero, halfLineFormalDiff_succ]

/-- When `a` is uniformly bounded, `maximalHalfLineJacobi a b` and `LinearPMap.diagLpOp b`
have the same domain. -/
theorem maximalHalfLineJacobi_domain_eq_diagLpOp (a b : ℕ → ℝ) {C : ℝ} (hC : ∀ n, |a n| ≤ C) :
    (maximalHalfLineJacobi a b).domain = (LinearPMap.diagLpOp b).domain := by
  ext ψ; rw [mem_maximalHalfLineJacobi_domain_iff, LinearPMap.mem_diagLpOp_domain]
  have hsplit : halfLineFormalDiff a b (ψ : ℕ → ℂ) =
      (fun n ↦ (b n : ℂ) * ψ n) + (jacobiOffDiag a hC ψ : ℕ → ℂ) :=
    funext (halfLineFormalDiff_eq_diag_add_offDiag a b hC ψ)
  have hoff : Memℓp (jacobiOffDiag a hC ψ : ℕ → ℂ) 2 := (jacobiOffDiag a hC ψ).2
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [hsplit]; exact h.add hoff⟩
  rw [show (fun n ↦ (b n : ℂ) * ψ n) =
    halfLineFormalDiff a b (ψ : ℕ → ℂ) - (jacobiOffDiag a hC ψ : ℕ → ℂ) by
      rw [hsplit, add_sub_cancel_right]]
  exact h.sub hoff

/-- Additive decomposition `J_max(a, b) = D_b + A_a` when `|a_n| ≤ C`. -/
theorem maximalHalfLineJacobi_eq_diagLpOp_add (a b : ℕ → ℝ) {C : ℝ} (hC : ∀ n, |a n| ≤ C) :
    maximalHalfLineJacobi a b =
      LinearPMap.diagLpOp b + (jacobiOffDiag a hC).toLinearMap.toPMap ⊤ := by
  have hdom : (maximalHalfLineJacobi a b).domain =
      (LinearPMap.diagLpOp b + (jacobiOffDiag a hC).toLinearMap.toPMap ⊤).domain := by
    rw [LinearPMap.add_domain, LinearMap.toPMap_domain, inf_top_eq]
    exact maximalHalfLineJacobi_domain_eq_diagLpOp a b hC
  refine LinearPMap.ext hdom fun x hx _ ↦ ?_; ext n
  have hx_diag : x ∈ (LinearPMap.diagLpOp b).domain :=
    (maximalHalfLineJacobi_domain_eq_diagLpOp a b hC) ▸ hx
  rw [maximalHalfLineJacobi_apply, halfLineFormalDiff_eq_diag_add_offDiag a b hC x n]
  change (b n : ℂ) * x n + jacobiOffDiag a hC x n =
    (LinearPMap.diagLpOp b ⟨x, hx_diag⟩ + jacobiOffDiag a hC x) n; simp

/-- For `a = 0`, `maximalHalfLineJacobi 0 b` equals `LinearPMap.diagLpOp b`. -/
theorem maximalHalfLineJacobi_zero_eq_diagLpOp (b : ℕ → ℝ) :
    maximalHalfLineJacobi 0 b = LinearPMap.diagLpOp b := by
  have hdom : (maximalHalfLineJacobi 0 b).domain = (LinearPMap.diagLpOp b).domain := by
    ext ψ; rw [mem_maximalHalfLineJacobi_domain_iff, LinearPMap.mem_diagLpOp_domain,
      show halfLineFormalDiff 0 b (ψ : ℕ → ℂ) = fun n ↦ (b n : ℂ) * ψ n from
        funext (halfLineFormalDiff_zero_left b ψ)]
  refine LinearPMap.ext hdom fun x _ _ ↦ ?_; ext n
  rw [maximalHalfLineJacobi_apply, LinearPMap.diagLpOp_apply]
  exact halfLineFormalDiff_zero_left b x n

/-- `minimalHalfLineJacobi 0 b` is a restriction of `LinearPMap.diagLpOp b`. -/
theorem minimalHalfLineJacobi_zero_le_diagLpOp (b : ℕ → ℝ) :
    minimalHalfLineJacobi 0 b ≤ LinearPMap.diagLpOp b := by
  rw [← maximalHalfLineJacobi_zero_eq_diagLpOp]
  exact minimalHalfLineJacobi_le_maximalHalfLineJacobi 0 b

/-- Additive decomposition `J_min(a, b) = J_min(0, b) + A_a` when `|a_n| ≤ C`. -/
theorem minimalHalfLineJacobi_eq_zero_add (a b : ℕ → ℝ) {C : ℝ} (hC : ∀ n, |a n| ≤ C) :
    minimalHalfLineJacobi a b =
      minimalHalfLineJacobi 0 b + (jacobiOffDiag a hC).toLinearMap.toPMap ⊤ := by
  have hdom : (minimalHalfLineJacobi a b).domain =
      (minimalHalfLineJacobi 0 b + (jacobiOffDiag a hC).toLinearMap.toPMap ⊤).domain := by
    rw [LinearPMap.add_domain, LinearMap.toPMap_domain, inf_top_eq,
      minimalHalfLineJacobi_domain, minimalHalfLineJacobi_domain]
  refine LinearPMap.ext hdom fun x hx _ ↦ ?_; ext n
  have hx0 : x ∈ (minimalHalfLineJacobi 0 b).domain := by
    rw [minimalHalfLineJacobi_domain] at hx ⊢; exact hx
  rw [minimalHalfLineJacobi_apply, halfLineFormalDiff_eq_diag_add_offDiag a b hC x n]
  change (b n : ℂ) * x n + jacobiOffDiag a hC x n =
    (minimalHalfLineJacobi 0 b ⟨x, hx0⟩ + jacobiOffDiag a hC x) n
  rw [lp.coeFn_add, Pi.add_apply, minimalHalfLineJacobi_apply, halfLineFormalDiff_zero_left]

/-! ### Self-Adjointness, Essential Self-Adjointness, and Lower Bounds -/

private lemma norm_ofReal_add_mul_I_ge_one (r s : ℝ) (hs : s = 1 ∨ s = -1) :
    1 ≤ ‖(r : ℂ) + (s : ℂ) * Complex.I‖ := by
  have hsq : 1 ≤ ‖(r : ℂ) + (s : ℂ) * Complex.I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rcases hs with rfl | rfl <;> simp <;> nlinarith [sq_nonneg r]
  nlinarith [norm_nonneg ((r : ℂ) + (s : ℂ) * Complex.I)]

private lemma abs_le_norm_ofReal_add_mul_I (r s : ℝ) : |r| ≤ ‖(r : ℂ) + (s : ℂ) * Complex.I‖ := by
  simpa [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im] using
    Complex.abs_re_le_norm ((r : ℂ) + (s : ℂ) * Complex.I)

private lemma surjective_diagLpOp_add_smul_I (b : ℕ → ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (φ : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∃ ψ : (LinearPMap.diagLpOp b).domain,
      LinearPMap.diagLpOp b ψ + ((s : ℂ) * Complex.I) • (ψ : lp (fun _ : ℕ ↦ ℂ) 2) = φ := by
  let coeff : ℕ → ℂ := fun n ↦ ((b n : ℂ) + (s : ℂ) * Complex.I)⁻¹
  have hcoeff_norm : ∀ n, ‖coeff n‖ ≤ 1 := fun n ↦ by
    simpa only [coeff, norm_inv] using
      inv_le_one_of_one_le₀ (norm_ofReal_add_mul_I_ge_one (b n) s hs)
  have hcoeff_mul : ∀ n, ‖(b n : ℂ) * coeff n‖ ≤ 1 := fun n ↦ by
    have hpos : 0 < ‖(b n : ℂ) + (s : ℂ) * Complex.I‖ :=
      lt_of_lt_of_le zero_lt_one (norm_ofReal_add_mul_I_ge_one (b n) s hs)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv]
    exact (mul_le_mul_of_nonneg_right (abs_le_norm_ofReal_add_mul_I (b n) s)
      (by positivity)).trans (by rw [mul_inv_cancel₀ hpos.ne'])
  let ψ : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ coeff n * φ n, memℓp_mul_of_bdd coeff hcoeff_norm φ⟩
  have hmem : ψ ∈ (LinearPMap.diagLpOp b).domain := by
    rw [LinearPMap.mem_diagLpOp_domain]
    simpa [ψ, mul_assoc] using memℓp_mul_of_bdd (fun n ↦ (b n : ℂ) * coeff n) hcoeff_mul φ
  refine ⟨⟨ψ, hmem⟩, ?_⟩; ext n
  have hne : (b n : ℂ) + (s : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
    have h1 := norm_ofReal_add_mul_I_ge_one (b n) s hs; rw [h0, norm_zero] at h1; linarith
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    LinearPMap.diagLpOp_apply]; dsimp only [ψ]
  rw [← add_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Every diagonal multiplication operator `LinearPMap.diagLpOp b` with real diagonal `b`
is self-adjoint on $\ell^2(\mathbb{N}; \mathbb{C})$. -/
theorem isSelfAdjoint_diagLpOp (b : ℕ → ℝ) : IsSelfAdjoint (LinearPMap.diagLpOp b) := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine (LinearPMap.isFormalAdjoint_diagLpOp b).adjoint_eq_of_smul_sub_surjective
    (c := Complex.I) (fun φ ↦ ?_) (fun φ ↦ ?_)
  · obtain ⟨ψ, hψ⟩ := surjective_diagLpOp_add_smul_I b (-1) (Or.inr rfl) (-φ)
    refine ⟨ψ, ?_⟩
    ext n
    have h := congr_arg (· n) hψ
    simp only [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_neg, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul, LinearPMap.diagLpOp_apply, Complex.ofReal_neg,
      Complex.ofReal_one] at h
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      LinearPMap.diagLpOp_apply]
    linear_combination -h
  · obtain ⟨ψ, hψ⟩ := surjective_diagLpOp_add_smul_I b 1 (Or.inl rfl) (-φ)
    refine ⟨ψ, ?_⟩
    ext n
    have h := congr_arg (· n) hψ
    simp only [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_neg, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul, LinearPMap.diagLpOp_apply, Complex.ofReal_one] at h
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      LinearPMap.diagLpOp_apply, Complex.conj_I]
    linear_combination -h

/-- `minimalHalfLineJacobi 0 b` is essentially self-adjoint for any `b : ℕ → ℝ`. -/
theorem isEssentiallySelfAdjoint_minimalHalfLineJacobi_zero (b : ℕ → ℝ) :
    (minimalHalfLineJacobi 0 b).IsEssentiallySelfAdjoint := by
  have hdense : Dense ((minimalHalfLineJacobi 0 b).domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    rw [minimalHalfLineJacobi_domain]; exact dense_finiteSupportSubmodule
  rw [LinearPMap.isEssentiallySelfAdjoint_iff_isSelfAdjoint_adjoint hdense
    (isFormalAdjoint_minimalHalfLineJacobi 0 b), adjoint_minimalHalfLineJacobi,
    maximalHalfLineJacobi_zero_eq_diagLpOp]
  exact isSelfAdjoint_diagLpOp b

/-- The closure of `minimalHalfLineJacobi 0 b` equals `LinearPMap.diagLpOp b`. -/
theorem closure_minimalHalfLineJacobi_zero_eq_diagLpOp (b : ℕ → ℝ) :
    (minimalHalfLineJacobi 0 b).closure = LinearPMap.diagLpOp b :=
  ((isEssentiallySelfAdjoint_minimalHalfLineJacobi_zero b).closure_eq_adjoint.trans
    (adjoint_minimalHalfLineJacobi 0 b)).trans (maximalHalfLineJacobi_zero_eq_diagLpOp b)

/-- `minimalHalfLineJacobi a b` is essentially self-adjoint when `|a_n| ≤ C`. -/
theorem isEssentiallySelfAdjoint_minimalHalfLineJacobi_of_bounded {a : ℕ → ℝ} (b : ℕ → ℝ)
    {C : ℝ} (hC : ∀ n, |a n| ≤ C) : (minimalHalfLineJacobi a b).IsEssentiallySelfAdjoint := by
  rw [minimalHalfLineJacobi_eq_zero_add a b hC]
  exact (isEssentiallySelfAdjoint_minimalHalfLineJacobi_zero b).add_bounded
    (isSelfAdjoint_jacobiOffDiag a hC)

/-- When `|a_n| ≤ C`, `(minimalHalfLineJacobi a b).closure = maximalHalfLineJacobi a b`. -/
theorem closure_minimalHalfLineJacobi_eq_maximal_of_bounded {a : ℕ → ℝ} (b : ℕ → ℝ)
    {C : ℝ} (hC : ∀ n, |a n| ≤ C) :
    (minimalHalfLineJacobi a b).closure = maximalHalfLineJacobi a b :=
  (isEssentiallySelfAdjoint_minimalHalfLineJacobi_of_bounded b hC).closure_eq_adjoint.trans
    (adjoint_minimalHalfLineJacobi a b)

/-- When `|a_n| ≤ C`, `maximalHalfLineJacobi a b` is self-adjoint for every `b : ℕ → ℝ`. -/
theorem isSelfAdjoint_maximalHalfLineJacobi_of_bounded {a : ℕ → ℝ} (b : ℕ → ℝ)
    {C : ℝ} (hC : ∀ n, |a n| ≤ C) : IsSelfAdjoint (maximalHalfLineJacobi a b) := by
  rw [← adjoint_minimalHalfLineJacobi a b]
  exact (isEssentiallySelfAdjoint_minimalHalfLineJacobi_of_bounded b hC).isSelfAdjoint_adjoint

/-- If `γ ≤ b n` for all `n`, then `LinearPMap.diagLpOp b` has lower bound `γ`. -/
theorem hasLowerBound_diagLpOp_of_forall_le {b : ℕ → ℝ} {γ : ℝ} (hb : ∀ n, γ ≤ b n) :
    (LinearPMap.diagLpOp b).HasLowerBound γ := by
  intro ψ; let x : lp (fun _ : ℕ ↦ ℂ) 2 := ψ
  let y : lp (fun _ : ℕ ↦ ℂ) 2 := LinearPMap.diagLpOp b ψ
  have hsum_x : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
    simpa only [Real.rpow_two] using (hasSum_lp_norm_sq_nat x).summable
  have hsum_y : Summable (fun n : ℕ ↦ ‖y n‖ ^ 2) := by
    simpa only [Real.rpow_two] using (hasSum_lp_norm_sq_nat y).summable
  have hsum_prod : Summable (fun n : ℕ ↦ b n * ‖x n‖ ^ 2) := by
    refine Summable.of_norm ((hsum_x.add hsum_y).mul_left ((1 : ℝ) / 2) |>.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    have hy_norm : ‖y n‖ = |b n| * ‖x n‖ := by
      simp only [y, x, LinearPMap.diagLpOp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [Real.norm_eq_abs, abs_mul, abs_sq,
      show |b n| * ‖x n‖ ^ 2 = ‖y n‖ * ‖x n‖ by rw [hy_norm]; ring]
    nlinarith [sq_nonneg (‖y n‖ - ‖x n‖)]
  have hsum_γ : HasSum (fun n : ℕ ↦ γ * ‖x n‖ ^ 2) (γ * ‖x‖ ^ 2) := by
    simpa only [Real.rpow_two] using (hasSum_lp_norm_sq_nat x).mul_left γ
  have hre : RCLike.re ⟪x, y⟫_ℂ = ∑' n : ℕ, b n * ‖x n‖ ^ 2 := by
    rw [lp.inner_eq_tsum, RCLike.re_to_complex, Complex.re_tsum]
    · refine tsum_congr fun n ↦ ?_; rw [RCLike.inner_apply]; dsimp only [y]
      rw [LinearPMap.diagLpOp_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    · exact (lp.summable_inner x y).congr fun n ↦ by simp [RCLike.inner_apply]
  change γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, y⟫_ℂ; rw [hre, ← hsum_γ.tsum_eq]
  exact hsum_γ.summable.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_right (hb n) (sq_nonneg _))
    hsum_prod

/-- A confining half-line Jacobi operator (`|a_n| ≤ C` and `b_n → +∞`) is lower semibounded. -/
theorem hasLowerBound_maximalHalfLineJacobi_of_bounded_of_tendsto {a b : ℕ → ℝ} {C : ℝ}
    (hC : ∀ n, |a n| ≤ C) (hb : Tendsto b atTop atTop) :
    ∃ γ : ℝ, (maximalHalfLineJacobi a b).HasLowerBound γ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hb.eventually_ge_atTop (b 0))
  let γ₀ : ℝ := (Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ b
  have hb_ge : ∀ n : ℕ, γ₀ ≤ b n := fun n ↦ by
    by_cases hn : n < N + 1
    · exact Finset.inf'_le b (Finset.mem_range.mpr hn)
    · exact (Finset.inf'_le b (Finset.mem_range.mpr (Nat.succ_pos N))).trans (hN n (by omega))
  refine ⟨γ₀ - ‖jacobiOffDiag a hC‖, ?_⟩
  rw [maximalHalfLineJacobi_eq_diagLpOp_add a b hC]
  exact (hasLowerBound_diagLpOp_of_forall_le hb_ge).add_bounded (jacobiOffDiag a hC)

private lemma sum_star_mul_halfLineFormalDiff (a b : ℕ → ℝ) (u : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), star (u k) * halfLineFormalDiff a b u k =
      (a N : ℂ) * star (u N) * u (N + 1) +
        ∑ k ∈ Finset.range (N + 1), (b k : ℂ) * (star (u k) * u k) +
        ∑ k ∈ Finset.range N, (a k : ℂ) * (star (u k) * u (k + 1) + star (u (k + 1)) * u k) := by
  induction N with
  | zero =>
    rw [Nat.zero_add, Finset.sum_range_one, Finset.sum_range_one, Finset.range_zero,
      Finset.sum_empty, halfLineFormalDiff_zero]; ring
  | succ N ih =>
    have hb := Finset.sum_range_succ (fun k ↦ (b k : ℂ) * (star (u k) * u k)) (N + 1)
    have ha := Finset.sum_range_succ
      (fun k ↦ (a k : ℂ) * (star (u k) * u (k + 1) + star (u (k + 1)) * u k)) N
    rw [Finset.sum_range_succ, ih, hb, ha, halfLineFormalDiff_succ]; ring

private lemma abs_re_mul_add_conj_le (x y : ℂ) :
    |(star x * y + star y * x).re| ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hre : (star x * y + star y * x).re = 2 * (star x * y).re := by
    rw [show star y * x = star (star x * y) by simp [mul_comm], Complex.add_re, Complex.star_def,
      Complex.conj_re]; ring
  rw [hre, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hnorm : |(star x * y).re| ≤ ‖x‖ * ‖y‖ :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star])
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- Gershgorin lower bound on `minimalHalfLineJacobi a b`. -/
theorem hasLowerBound_minimalHalfLineJacobi_of_diag_sub (a b : ℕ → ℝ) {γ : ℝ}
    (hγ : ∀ n, γ ≤ b n - |a n| - (if n = 0 then 0 else |a (n - 1)|)) :
    (minimalHalfLineJacobi a b).HasLowerBound γ := by
  intro f; let x : lp (fun _ : ℕ ↦ ℂ) 2 := f
  obtain ⟨M, hM⟩ := ((mem_finiteSupportSubmodule_iff x).mp
    ((minimalHalfLineJacobi_domain a b) ▸ f.2)).bddAbove
  let N : ℕ := M + 1; let u : ℕ → ℂ := (x : ℕ → ℂ)
  have hvan : ∀ n ≥ N, x n = 0 := fun n hn ↦ by
    by_contra hne; have hle : n ≤ M := hM hne; omega
  have hnorm_eq : ‖x‖ ^ 2 = ∑ k ∈ Finset.range (N + 1), ‖u k‖ ^ 2 := by
    have hts : ‖x‖ ^ 2 = ∑' k : ℕ, ‖u k‖ ^ 2 := by
      simpa only [Real.rpow_two, u] using (hasSum_lp_norm_sq_nat x).tsum_eq.symm
    rw [hts, tsum_eq_sum (s := Finset.range (N + 1))]
    intro k hk; rw [Finset.mem_range, not_lt] at hk; simp [u, hvan k (by omega)]
  have hinner_eq : ⟪x, minimalHalfLineJacobi a b f⟫_ℂ =
      ∑ k ∈ Finset.range (N + 1), star (u k) * halfLineFormalDiff a b u k := by
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := Finset.range (N + 1))]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [RCLike.inner_apply, minimalHalfLineJacobi_apply, mul_comm]; rfl
    · intro k hk; rw [Finset.mem_range, not_lt] at hk; simp [RCLike.inner_apply, hvan k (by omega)]
  have hsum_id := sum_star_mul_halfLineFormalDiff a b u N
  rw [show u (N + 1) = 0 from hvan (N + 1) (by omega), mul_zero, zero_add] at hsum_id
  have hre_inner : RCLike.re ⟪x, minimalHalfLineJacobi a b f⟫_ℂ =
      ∑ k ∈ Finset.range (N + 1), b k * ‖u k‖ ^ 2 +
        ∑ k ∈ Finset.range N, a k * (star (u k) * u (k + 1) + star (u (k + 1)) * u k).re := by
    rw [hinner_eq, hsum_id, RCLike.re_to_complex, Complex.add_re, Complex.re_sum, Complex.re_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    · exact Finset.sum_congr rfl fun k _ ↦ by simp [Complex.mul_re]
  have hoff_bound : -∑ k ∈ Finset.range N, |a k| * (‖u k‖ ^ 2 + ‖u (k + 1)‖ ^ 2) ≤
      ∑ k ∈ Finset.range N, a k * (star (u k) * u (k + 1) + star (u (k + 1)) * u k).re := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun k _ ↦ neg_le_of_abs_le ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_re_mul_add_conj_le (u k) (u (k + 1))) (abs_nonneg _)
  have hsplit2 : ∑ k ∈ Finset.range N, |a k| * ‖u (k + 1)‖ ^ 2 =
      ∑ k ∈ Finset.range (N + 1), (if k = 0 then 0 else |a (k - 1)|) * ‖u k‖ ^ 2 := by
    symm; rw [Finset.sum_range_succ' _ N]; simp
  have hsum_off : ∑ k ∈ Finset.range N, |a k| * (‖u k‖ ^ 2 + ‖u (k + 1)‖ ^ 2) ≤
      ∑ k ∈ Finset.range (N + 1), (|a k| + (if k = 0 then 0 else |a (k - 1)|)) * ‖u k‖ ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib, add_mul]; rw [Finset.sum_add_distrib]
    exact add_le_add
      (by rw [Finset.sum_range_succ _ N]; exact le_add_of_nonneg_right (by positivity))
      (le_of_eq hsplit2)
  have hlower_sum : ∑ k ∈ Finset.range (N + 1), γ * ‖u k‖ ^ 2 ≤
      ∑ k ∈ Finset.range (N + 1), b k * ‖u k‖ ^ 2 -
        ∑ k ∈ Finset.range (N + 1), (|a k| + (if k = 0 then 0 else |a (k - 1)|)) * ‖u k‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hgk : γ ≤ b k - (|a k| + (if k = 0 then 0 else |a (k - 1)|)) := by linarith [hγ k]
    nlinarith [sq_nonneg ‖u k‖]
  change γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, minimalHalfLineJacobi a b f⟫_ℂ
  rw [hnorm_eq, Finset.mul_sum]; linarith

/-- Gershgorin lower bound on `maximalHalfLineJacobi a b` when `|a_n| ≤ C`. -/
theorem hasLowerBound_maximalHalfLineJacobi_of_diag_sub {a : ℕ → ℝ} (b : ℕ → ℝ) {C γ : ℝ}
    (hC : ∀ n, |a n| ≤ C) (hγ : ∀ n, γ ≤ b n - |a n| - (if n = 0 then 0 else |a (n - 1)|)) :
    (maximalHalfLineJacobi a b).HasLowerBound γ := by
  rw [← closure_minimalHalfLineJacobi_eq_maximal_of_bounded b hC]
  exact (hasLowerBound_minimalHalfLineJacobi_of_diag_sub a b hγ).closure

/-! ### Compact Resolvent via Second Resolvent Identity and Ordered Eigenbasis -/

private def diagResolventCoeff (b : ℕ → ℝ) (n : ℕ) : ℂ := (Complex.I - (b n : ℂ))⁻¹

private lemma norm_I_sub_ofReal_ge_one (r : ℝ) : 1 ≤ ‖Complex.I - (r : ℂ)‖ := by
  have hsq : 1 ≤ ‖Complex.I - (r : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [sq_nonneg r]
  nlinarith [norm_nonneg (Complex.I - (r : ℂ))]

private lemma abs_le_norm_I_sub_ofReal (r : ℝ) : |r| ≤ ‖Complex.I - (r : ℂ)‖ := by
  simpa [Complex.sub_re, Complex.I_re, Complex.ofReal_re] using
    Complex.abs_re_le_norm (Complex.I - (r : ℂ))

private lemma norm_diagResolventCoeff_le_one (b : ℕ → ℝ) (n : ℕ) :
    ‖diagResolventCoeff b n‖ ≤ 1 := by
  rw [diagResolventCoeff, norm_inv]
  exact inv_le_one_of_one_le₀ (norm_I_sub_ofReal_ge_one (b n))

private lemma norm_diag_mul_diagResolventCoeff_le_one (b : ℕ → ℝ) (n : ℕ) :
    ‖(b n : ℂ) * diagResolventCoeff b n‖ ≤ 1 := by
  have hpos : 0 < ‖Complex.I - (b n : ℂ)‖ :=
    lt_of_lt_of_le zero_lt_one (norm_I_sub_ofReal_ge_one (b n))
  rw [diagResolventCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv]
  exact (mul_le_mul_of_nonneg_right (abs_le_norm_I_sub_ofReal (b n)) (by positivity)).trans
    (by rw [mul_inv_cancel₀ hpos.ne'])

private lemma resolvent_diagLpOp_I_eq (b : ℕ → ℝ) :
    (LinearPMap.diagLpOp b).resolvent Complex.I =
      boundedDiagLp (diagResolventCoeff b) (norm_diagResolventCoeff_le_one b) := by
  have hne : ∀ n, Complex.I - (b n : ℂ) ≠ 0 := fun n h0 ↦ by
    have h1 := norm_I_sub_ofReal_ge_one (b n); rw [h0, norm_zero] at h1; linarith
  refine LinearPMap.resolvent_eq_of_isResolventAt ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [LinearPMap.mem_diagLpOp_domain]
    simpa [boundedDiagLp_apply, mul_assoc] using
      memℓp_mul_of_bdd (fun n ↦ (b n : ℂ) * diagResolventCoeff b n)
        (norm_diag_mul_diagResolventCoeff_le_one b) y
  · ext n; simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      LinearPMap.diagLpOp_apply, boundedDiagLp_apply]
    rw [← sub_mul, ← mul_assoc, diagResolventCoeff, mul_inv_cancel₀ (hne n), one_mul]
  · ext n; let xf : ℂ := (x : lp (fun _ : ℕ ↦ ℂ) 2) n
    simp only [boundedDiagLp_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, LinearPMap.diagLpOp_apply]
    change diagResolventCoeff b n * (Complex.I * xf - (b n : ℂ) * xf) = xf
    rw [← sub_mul, ← mul_assoc, diagResolventCoeff, inv_mul_cancel₀ (hne n), one_mul]

/-- Coordinatewise action of `(LinearPMap.diagLpOp b).resolvent Complex.I`. -/
@[simp, grind =]
theorem resolvent_diagLpOp_I_apply (b : ℕ → ℝ) (ψ : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    (LinearPMap.diagLpOp b).resolvent Complex.I ψ n = (Complex.I - (b n : ℂ))⁻¹ * ψ n := by
  rw [resolvent_diagLpOp_I_eq, boundedDiagLp_apply, diagResolventCoeff]

/-- When `|b n| → ∞`, `(LinearPMap.diagLpOp b).resolvent Complex.I` is compact. -/
theorem isCompactOperator_resolvent_diagLpOp_I {b : ℕ → ℝ}
    (hb : Tendsto (fun n ↦ |b n|) atTop atTop) :
    IsCompactOperator ((LinearPMap.diagLpOp b).resolvent Complex.I) := by
  rw [resolvent_diagLpOp_I_eq, boundedDiagLp]
  refine lp.isCompactOperator_diagonalCLM _ ?_; rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp hb)
  filter_upwards [hb.eventually_ge_atTop 1] with n hn
  change ‖diagResolventCoeff b n‖ ≤ (|b n|)⁻¹; rw [diagResolventCoeff, norm_inv]
  exact inv_anti₀ (lt_of_lt_of_le zero_lt_one hn) (abs_le_norm_I_sub_ofReal (b n))

/-- When `b n → +∞`, `(LinearPMap.diagLpOp b).resolvent Complex.I` is compact. -/
theorem isCompactOperator_resolvent_diagLpOp_I_of_tendsto {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) :
    IsCompactOperator ((LinearPMap.diagLpOp b).resolvent Complex.I) :=
  isCompactOperator_resolvent_diagLpOp_I (tendsto_abs_atTop_atTop.comp hb)

/-- **Second resolvent identity at `Complex.I`** relating the resolvents of
`maximalHalfLineJacobi a b` and `LinearPMap.diagLpOp b`. -/
theorem resolvent_maximalHalfLineJacobi_I {a : ℕ → ℝ} (b : ℕ → ℝ) {C : ℝ}
    (hC : ∀ n, |a n| ≤ C) :
    (maximalHalfLineJacobi a b).resolvent Complex.I =
      (LinearPMap.diagLpOp b).resolvent Complex.I ∘L
        (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) +
          jacobiOffDiag a hC ∘L (maximalHalfLineJacobi a b).resolvent Complex.I) := by
  have hJ_res := (isSelfAdjoint_maximalHalfLineJacobi_of_bounded b hC).I_mem_resolventSet
  have hD_res := (isSelfAdjoint_diagLpOp b).I_mem_resolventSet
  ext y; let x : lp (fun _ : ℕ ↦ ℂ) 2 := (maximalHalfLineJacobi a b).resolvent Complex.I y
  have hx_J := LinearPMap.resolvent_mem_domain hJ_res y
  have hx_D : x ∈ (LinearPMap.diagLpOp b).domain :=
    (maximalHalfLineJacobi_domain_eq_diagLpOp a b hC) ▸ hx_J
  have hdecomp : maximalHalfLineJacobi a b ⟨x, hx_J⟩ =
      LinearPMap.diagLpOp b ⟨x, hx_D⟩ + jacobiOffDiag a hC x := by
    rw [pmap_congr_fun (maximalHalfLineJacobi_eq_diagLpOp_add a b hC) hx_J
      (Submodule.mem_inf.mpr ⟨hx_D, trivial⟩)]; rfl
  have hid : Complex.I • x - LinearPMap.diagLpOp b ⟨x, hx_D⟩ = y + jacobiOffDiag a hC x := by
    rw [← LinearPMap.smul_sub_apply_resolvent hJ_res y, hdecomp]; abel
  have hleft := LinearPMap.resolvent_smul_sub_apply hD_res ⟨x, hx_D⟩
  rw [hid] at hleft; exact congrArg (fun g : lp (fun _ : ℕ ↦ ℂ) 2 ↦ g _) hleft.symm

/-- When `|a_n| ≤ C` and `|b_n| → ∞`, `maximalHalfLineJacobi a b` has compact resolvent. -/
theorem hasCompactResolvent_maximalHalfLineJacobi_of_bounded_of_tendsto_abs {a b : ℕ → ℝ}
    {C : ℝ} (hC : ∀ n, |a n| ≤ C) (hb : Tendsto (fun n ↦ |b n|) atTop atTop) :
    (maximalHalfLineJacobi a b).HasCompactResolvent := by
  have hsa := isSelfAdjoint_maximalHalfLineJacobi_of_bounded b hC
  rw [hsa.hasCompactResolvent_iff_isCompactOperator_resolvent (by simp : RCLike.im Complex.I ≠ 0),
    resolvent_maximalHalfLineJacobi_I b hC, ContinuousLinearMap.coe_comp]
  exact (isCompactOperator_resolvent_diagLpOp_I hb).comp_clm _

/-- A confining half-line Jacobi operator (`|a_n| ≤ C` and `b_n → +∞`) has compact resolvent. -/
theorem hasCompactResolvent_maximalHalfLineJacobi_of_bounded_of_tendsto {a b : ℕ → ℝ} {C : ℝ}
    (hC : ∀ n, |a n| ≤ C) (hb : Tendsto b atTop atTop) :
    (maximalHalfLineJacobi a b).HasCompactResolvent :=
  hasCompactResolvent_maximalHalfLineJacobi_of_bounded_of_tendsto_abs hC
    (tendsto_abs_atTop_atTop.comp hb)

private lemma not_finiteDimensional_l2_nat : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfin; let d := Module.finrank ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
  have hcard := (LinearPMap.lpHilbertBasis.orthonormal.linearIndependent.comp
    (fun i : Fin (d + 1) ↦ (i : ℕ)) Fin.val_injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard; omega

/-- Every confining half-line Jacobi operator admits an ordered discrete eigenbasis. -/
theorem exists_isOrderedEigenbasis_maximalHalfLineJacobi {a b : ℕ → ℝ} {C : ℝ}
    (hC : ∀ n, |a n| ≤ C) (hb : Tendsto b atTop atTop) :
    ∃ (e : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (lam : ℕ → ℝ),
      (maximalHalfLineJacobi a b).IsOrderedEigenbasis e lam := by
  obtain ⟨γ, hlb⟩ := hasLowerBound_maximalHalfLineJacobi_of_bounded_of_tendsto hC hb
  exact LinearPMap.exists_isOrderedEigenbasis not_finiteDimensional_l2_nat
    (isSelfAdjoint_maximalHalfLineJacobi_of_bounded b hC)
    (hasCompactResolvent_maximalHalfLineJacobi_of_bounded_of_tendsto hC hb) hlb

/-- The sorted eigenvalues of a confining half-line Jacobi operator are monotone nondecreasing. -/
theorem monotone_maximalHalfLineJacobi_sortedEigenvalue {a b : ℕ → ℝ} {C : ℝ}
    (hC : ∀ n, |a n| ≤ C) (hb : Tendsto b atTop atTop) :
    Monotone (maximalHalfLineJacobi a b).sortedEigenvalue :=
  LinearPMap.sortedEigenvalue_monotone (exists_isOrderedEigenbasis_maximalHalfLineJacobi hC hb)

/-- The sorted eigenvalues of a confining half-line Jacobi operator diverge to $+\infty$. -/
theorem tendsto_maximalHalfLineJacobi_sortedEigenvalue {a b : ℕ → ℝ} {C : ℝ}
    (hC : ∀ n, |a n| ≤ C) (hb : Tendsto b atTop atTop) :
    Tendsto (maximalHalfLineJacobi a b).sortedEigenvalue atTop atTop :=
  LinearPMap.tendsto_sortedEigenvalue_atTop
    (exists_isOrderedEigenbasis_maximalHalfLineJacobi hC hb)

/-! ### Unreduced Simplicity, Real Eigenbases, and Prepended Spectral Disjointness -/

/-- For an unreduced half-line Jacobi operator (`∀ n, a n ≠ 0`), any nonzero eigenvector has
nonzero value at site `0`. -/
theorem maximalHalfLineJacobi_eigenvector_apply_zero_ne_zero {a : ℕ → ℝ} (b : ℕ → ℝ)
    (ha : ∀ n, a n ≠ 0) {z : ℂ} (u : (maximalHalfLineJacobi a b).domain)
    (hu_ne : (u : lp (fun _ : ℕ ↦ ℂ) 2) ≠ 0)
    (hu : maximalHalfLineJacobi a b u = z • (u : lp (fun _ : ℕ ↦ ℂ) 2)) :
    (u : lp (fun _ : ℕ ↦ ℂ) 2) 0 ≠ 0 := by
  intro h0; apply hu_ne; ext n
  have hdiff : ∀ k : ℕ, halfLineFormalDiff a b ((u : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) k =
      z * (u : lp (fun _ : ℕ ↦ ℂ) 2) k := fun k ↦ by
    simpa [maximalHalfLineJacobi_apply] using congrArg (fun g : lp (fun _ : ℕ ↦ ℂ) 2 ↦ g k) hu
  exact eq_zero_of_halfLineFormalDiff_eq_smul_of_zero ha hdiff h0 n

/-- **Eigenspace simplicity.** For an unreduced half-line Jacobi operator, any two eigenvectors
sharing an eigenvalue are collinear. -/
theorem maximalHalfLineJacobi_eigenvector_collinear {a : ℕ → ℝ} (b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0)
    {z : ℂ} (u v : (maximalHalfLineJacobi a b).domain)
    (hu_ne : (u : lp (fun _ : ℕ ↦ ℂ) 2) ≠ 0)
    (hu : maximalHalfLineJacobi a b u = z • (u : lp (fun _ : ℕ ↦ ℂ) 2))
    (hv : maximalHalfLineJacobi a b v = z • (v : lp (fun _ : ℕ ↦ ℂ) 2)) :
    ∃ c : ℂ, (v : lp (fun _ : ℕ ↦ ℂ) 2) = c • (u : lp (fun _ : ℕ ↦ ℂ) 2) := by
  have hu0 := maximalHalfLineJacobi_eigenvector_apply_zero_ne_zero b ha u hu_ne hu
  let c : ℂ := (v : lp (fun _ : ℕ ↦ ℂ) 2) 0 / (u : lp (fun _ : ℕ ↦ ℂ) 2) 0; refine ⟨c, ?_⟩
  let w : lp (fun _ : ℕ ↦ ℂ) 2 := (v : lp (fun _ : ℕ ↦ ℂ) 2) - c • (u : lp (fun _ : ℕ ↦ ℂ) 2)
  have hw_mem : w ∈ (maximalHalfLineJacobi a b).domain :=
    Submodule.sub_mem _ v.2 (Submodule.smul_mem _ c u.2)
  have hw_eq : maximalHalfLineJacobi a b ⟨w, hw_mem⟩ = z • w := by
    have hsub : (⟨w, hw_mem⟩ : (maximalHalfLineJacobi a b).domain) = v - c • u := by ext; rfl
    rw [hsub, LinearPMap.map_sub, LinearPMap.map_smul, hu, hv]; simp [w, smul_sub, smul_comm c z]
  have hw_diff : ∀ n : ℕ, halfLineFormalDiff a b (w : ℕ → ℂ) n = z * w n := fun n ↦ by
    simpa [maximalHalfLineJacobi_apply] using congrArg (fun g : lp (fun _ : ℕ ↦ ℂ) 2 ↦ g n) hw_eq
  have hw0 : w 0 = 0 := by
    simp only [w, c, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ hu0, sub_self]
  exact sub_eq_zero.mp (by
    ext n; exact eq_zero_of_halfLineFormalDiff_eq_smul_of_zero ha hw_diff hw0 n)

/-- An unreduced confining half-line Jacobi operator has strictly increasing sorted eigenvalues. -/
theorem strictMono_maximalHalfLineJacobi_sortedEigenvalue {a b : ℕ → ℝ} (ha : ∀ n, a n ≠ 0)
    {C : ℝ} (hC : ∀ n, |a n| ≤ C) (hb : Tendsto b atTop atTop) :
    StrictMono (maximalHalfLineJacobi a b).sortedEigenvalue := by
  obtain ⟨e, lam, he⟩ := exists_isOrderedEigenbasis_maximalHalfLineJacobi hC hb
  rw [he.sortedEigenvalue_eq (isSelfAdjoint_maximalHalfLineJacobi_of_bounded b hC).isFormalAdjoint]
  refine strictMono_nat_of_lt_succ fun m ↦ lt_of_le_of_ne (he.monotone (Nat.le_succ m)) fun heq ↦ ?_
  have hem_ne : e m ≠ 0 := fun h0 ↦ by
    have h1 := e.orthonormal.1 m; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  obtain ⟨c, hc⟩ := maximalHalfLineJacobi_eigenvector_collinear b ha
    ⟨e m, he.mem_domain m⟩ ⟨e (m + 1), he.mem_domain (m + 1)⟩
    hem_ne (he.apply_eq m) (by simpa [heq] using he.apply_eq (m + 1))
  dsimp only at hc
  have horth : ⟪e m, e (m + 1)⟫_ℂ = 0 := e.orthonormal.2 (Nat.ne_of_lt (Nat.lt_succ_self m))
  rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 m] at horth
  have hc0 : c = 0 := by simpa using horth
  rw [hc0, zero_smul] at hc
  have hnorm1 := e.orthonormal.1 (m + 1); rw [hc, norm_zero] at hnorm1; exact zero_ne_one hnorm1

/-- Every unreduced confining half-line Jacobi operator admits a real-valued ordered discrete
eigenbasis `(e, lam)` (with `(e m n).im = 0` for all `m, n : ℕ`). -/
theorem exists_real_isOrderedEigenbasis_maximalHalfLineJacobi {a b : ℕ → ℝ} (ha : ∀ n, a n ≠ 0)
    {C : ℝ} (hC : ∀ n, |a n| ≤ C) (hb : Tendsto b atTop atTop) :
    ∃ (e : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (lam : ℕ → ℝ),
      (maximalHalfLineJacobi a b).IsOrderedEigenbasis e lam ∧ ∀ m n : ℕ, (e m n).im = 0 := by
  obtain ⟨e₀, lam, he₀⟩ := exists_isOrderedEigenbasis_maximalHalfLineJacobi hC hb
  have he0_ne : ∀ m : ℕ, e₀ m 0 ≠ 0 := fun m ↦ by
    refine maximalHalfLineJacobi_eigenvector_apply_zero_ne_zero b ha
      ⟨e₀ m, he₀.mem_domain m⟩ ?_ (he₀.apply_eq m)
    intro h0; dsimp only at h0
    have hnorm := e₀.orthonormal.1 m; rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  let u : ℕ → ℂ := fun m ↦ (‖e₀ m 0‖ : ℂ) / e₀ m 0
  have hu_norm : ∀ m : ℕ, ‖u m‖ = 1 := fun m ↦ by
    simp [u, div_self (norm_ne_zero_iff.mpr (he0_ne m))]
  let v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun m ↦ u m • e₀ m
  have hv_ortho : Orthonormal ℂ v := ⟨fun m ↦ by simp [v, norm_smul, hu_norm m, e₀.orthonormal.1 m],
    fun {m k} hmk ↦ by simp [v, inner_smul_left, inner_smul_right, e₀.orthonormal.2 hmk]⟩
  have hv_span : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    have hle : Submodule.span ℂ (Set.range e₀) ≤ Submodule.span ℂ (Set.range v) := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨m, rfl⟩
      have hu_ne : u m ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm m]; exact one_ne_zero)
      rw [show e₀ m = (u m)⁻¹ • v m by simp [v, smul_smul, inv_mul_cancel₀ hu_ne]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    rw [eq_bot_iff]
    exact (Submodule.orthogonal_le hle).trans
      (Submodule.topologicalClosure_eq_top_iff.mp e₀.dense_span).le
  let e := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_span
  have he_eq : ∀ m : ℕ, e m = v m := fun m ↦
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hv_span) m
  have he_ord : (maximalHalfLineJacobi a b).IsOrderedEigenbasis e lam := by
    rw [LinearPMap.isOrderedEigenbasis_def]
    refine ⟨he₀.monotone, he₀.tendsto_atTop, fun m ↦ ?_⟩
    have hmem : e m ∈ (maximalHalfLineJacobi a b).domain := by
      rw [he_eq m]; exact Submodule.smul_mem _ _ (he₀.mem_domain m)
    refine ⟨hmem, ?_⟩
    have hsub : (⟨e m, hmem⟩ : (maximalHalfLineJacobi a b).domain) =
        u m • ⟨e₀ m, he₀.mem_domain m⟩ := Subtype.ext (he_eq m)
    rw [hsub, LinearPMap.map_smul, he₀.apply_eq m, smul_comm (u m)]
    change (lam m : ℂ) • v m = (lam m : ℂ) • e m; rw [he_eq m]
  refine ⟨e, lam, he_ord, fun m n ↦ ?_⟩
  let f : ℕ → ℂ := (e m : ℕ → ℂ); let g : ℕ → ℂ := fun k ↦ starRingEnd ℂ (f k)
  have hf_diff : ∀ k : ℕ, halfLineFormalDiff a b f k = (lam m : ℂ) * f k := fun k ↦ by
    simpa only [f, maximalHalfLineJacobi_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using
      congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x k) (he_ord.apply_eq m)
  have hg_diff : ∀ k : ℕ, halfLineFormalDiff a b g k = (lam m : ℂ) * g k := fun k ↦ by
    dsimp only [g]; rw [halfLineFormalDiff_conj, hf_diff k, map_mul, Complex.conj_ofReal]
  have hfg_diff : ∀ k : ℕ, halfLineFormalDiff a b (f - g) k = (lam m : ℂ) * (f - g) k := fun k ↦ by
    rw [show f - g = f + (-1 : ℂ) • g by
      ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
      halfLineFormalDiff_add, halfLineFormalDiff_smul, hf_diff k, hg_diff k]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hf0_im : (f 0).im = 0 := by
    have h0 : f 0 = (‖e₀ m 0‖ : ℂ) := by
      dsimp only [f]; rw [he_eq m]; simp [v, u, div_mul_cancel₀ _ (he0_ne m)]
    rw [h0, Complex.ofReal_im]
  have hfg0 : (f - g) 0 = 0 := by
    dsimp only [Pi.sub_apply, g]; rw [Complex.conj_eq_iff_im.mpr hf0_im, sub_self]
  exact Complex.conj_eq_iff_im.mp
    (sub_eq_zero.mp (eq_zero_of_halfLineFormalDiff_eq_smul_of_zero ha hfg_diff hfg0 n)).symm

private lemma tendsto_lp_norm_zero (ψ : lp (fun _ : ℕ ↦ ℂ) 2) :
    Tendsto (fun n : ℕ ↦ ‖ψ n‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ ↦ ‖ψ n‖ ^ 2) atTop (𝓝 0) := by
    have hcof := (hasSum_lp_norm_sq_nat ψ).summable.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at hcof; simpa only [Real.rpow_two] using hcof
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- **Prepended spectral disjointness.** If `(a', b')` prepends `(a' 0, b' 0)` with
`a' 0 ≠ 0` to an unreduced bounded-off-diagonal Jacobi pair `(a, b)`, then
`maximalHalfLineJacobi a' b'` and `maximalHalfLineJacobi a b` share no eigenvalue. -/
theorem ne_eigenvalue_prependHalfLineJacobi {a' b' a b : ℕ → ℝ} (ha'0 : a' 0 ≠ 0)
    (ha_shift : ∀ n, a' (n + 1) = a n) (hb_shift : ∀ n, b' (n + 1) = b n)
    (ha : ∀ n, a n ≠ 0) {C : ℝ} (hC : ∀ n, |a n| ≤ C) {z' z : ℂ}
    (u : (maximalHalfLineJacobi a' b').domain)
    (hu_ne : (u : lp (fun _ : ℕ ↦ ℂ) 2) ≠ 0)
    (hu : maximalHalfLineJacobi a' b' u = z' • (u : lp (fun _ : ℕ ↦ ℂ) 2))
    (v : (maximalHalfLineJacobi a b).domain)
    (hv_ne : (v : lp (fun _ : ℕ ↦ ℂ) 2) ≠ 0)
    (hv : maximalHalfLineJacobi a b v = z • (v : lp (fun _ : ℕ ↦ ℂ) 2)) : z' ≠ z := by
  intro hzz; subst hzz
  have ha' : ∀ n : ℕ, a' n ≠ 0 := fun n ↦ by
    cases n with | zero => exact ha'0 | succ k => rw [ha_shift k]; exact ha k
  have hu0 := maximalHalfLineJacobi_eigenvector_apply_zero_ne_zero b' ha' u hu_ne hu
  have hv0 := maximalHalfLineJacobi_eigenvector_apply_zero_ne_zero b ha v hv_ne hv
  let u_s : ℕ → ℂ := fun n ↦ (u : lp (fun _ : ℕ ↦ ℂ) 2) (n + 1)
  let vf : ℕ → ℂ := fun n ↦ (v : lp (fun _ : ℕ ↦ ℂ) 2) n
  have hu_diff : ∀ n : ℕ, halfLineFormalDiff a' b' ((u : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) n =
      z' * (u : lp (fun _ : ℕ ↦ ℂ) 2) n := fun n ↦ by
    simpa [maximalHalfLineJacobi_apply] using congrArg (fun g : lp (fun _ : ℕ ↦ ℂ) 2 ↦ g n) hu
  have hv_diff : ∀ n : ℕ, halfLineFormalDiff a b vf n = z' * vf n := fun n ↦ by
    simpa [vf, maximalHalfLineJacobi_apply] using congrArg (fun g : lp (fun _ : ℕ ↦ ℂ) 2 ↦ g n) hv
  have hus_zero : halfLineFormalDiff a b u_s 0 =
      z' * u_s 0 - (a' 0 : ℂ) * (u : lp (fun _ : ℕ ↦ ℂ) 2) 0 := by
    have h1 := hu_diff 1; rw [halfLineFormalDiff_succ, ha_shift 0, hb_shift 0] at h1
    rw [halfLineFormalDiff_zero]; dsimp only [u_s]; linear_combination h1
  have hus_succ : ∀ k : ℕ, halfLineFormalDiff a b u_s (k + 1) = z' * u_s (k + 1) := fun k ↦ by
    have h2 := hu_diff (k + 2)
    rw [halfLineFormalDiff_succ, ha_shift (k + 1), ha_shift k, hb_shift (k + 1)] at h2
    rw [halfLineFormalDiff_succ]; exact h2
  have hgreen : ∀ N : ℕ,
      (a' 0 : ℂ) * (u : lp (fun _ : ℕ ↦ ℂ) 2) 0 * vf 0 = halfLineWronskian a u_s vf N := fun N ↦ by
    rw [← sum_halfLineFormalDiff_sub a b u_s vf N, Finset.sum_range_succ']
    have htail : ∑ k ∈ Finset.range N,
        (u_s (k + 1) * halfLineFormalDiff a b vf (k + 1) -
          halfLineFormalDiff a b u_s (k + 1) * vf (k + 1)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hv_diff (k + 1), hus_succ k]; ring
    rw [htail, zero_add, hv_diff 0, hus_zero]; ring
  have hconst_zero : (a' 0 : ℂ) * (u : lp (fun _ : ℕ ↦ ℂ) 2) 0 * vf 0 = 0 := by
    have htend : Tendsto (fun N : ℕ ↦ halfLineWronskian a u_s vf N) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hC0 : 0 ≤ C := (abs_nonneg (a 0)).trans (hC 0)
      have hprod : Tendsto (fun N : ℕ ↦
          C * (‖(u : lp (fun _ : ℕ ↦ ℂ) 2) (N + 1)‖ * ‖(v : lp (fun _ : ℕ ↦ ℂ) 2) (N + 1)‖ +
            ‖(u : lp (fun _ : ℕ ↦ ℂ) 2) (N + 2)‖ * ‖(v : lp (fun _ : ℕ ↦ ℂ) 2) N‖))
          atTop (𝓝 0) := by
        have hu1 := (tendsto_lp_norm_zero (u : lp (fun _ : ℕ ↦ ℂ) 2)).comp (tendsto_add_atTop_nat 1)
        have hu2 := (tendsto_lp_norm_zero (u : lp (fun _ : ℕ ↦ ℂ) 2)).comp (tendsto_add_atTop_nat 2)
        have hv1 := (tendsto_lp_norm_zero (v : lp (fun _ : ℕ ↦ ℂ) 2)).comp (tendsto_add_atTop_nat 1)
        simpa using (tendsto_const_nhds (x := C)).mul
          ((hu1.mul hv1).add (hu2.mul (tendsto_lp_norm_zero (v : lp (fun _ : ℕ ↦ ℂ) 2))))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hprod
      rw [halfLineWronskian_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (hC N) ?_ (norm_nonneg _) hC0
      calc ‖u_s N * vf (N + 1) - u_s (N + 1) * vf N‖
          ≤ ‖u_s N * vf (N + 1)‖ + ‖u_s (N + 1) * vf N‖ := norm_sub_le _ _
        _ = ‖(u : lp (fun _ : ℕ ↦ ℂ) 2) (N + 1)‖ * ‖(v : lp (fun _ : ℕ ↦ ℂ) 2) (N + 1)‖ +
              ‖(u : lp (fun _ : ℕ ↦ ℂ) 2) (N + 2)‖ * ‖(v : lp (fun _ : ℕ ↦ ℂ) 2) N‖ := by
            simp [u_s, vf]
    exact tendsto_nhds_unique tendsto_const_nhds (by simpa only [← hgreen] using htend)
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha'0) hu0) hv0 hconst_zero

/-- Under prepending with `a' 0 ≠ 0`, the sorted eigenvalues of `maximalHalfLineJacobi a' b'`
and `maximalHalfLineJacobi a b` are disjoint. -/
theorem ne_sortedEigenvalue_prependHalfLineJacobi {a' b' a b : ℕ → ℝ} (ha'0 : a' 0 ≠ 0)
    (ha_shift : ∀ n, a' (n + 1) = a n) (hb_shift : ∀ n, b' (n + 1) = b n)
    (ha : ∀ n, a n ≠ 0) {C : ℝ} (hC : ∀ n, |a n| ≤ C) (hb : Tendsto b atTop atTop) (j k : ℕ) :
    (maximalHalfLineJacobi a' b').sortedEigenvalue j ≠
      (maximalHalfLineJacobi a b).sortedEigenvalue k := by
  let C' : ℝ := max C |a' 0|
  have hC' : ∀ n, |a' n| ≤ C' := fun n ↦ by
    cases n with
    | zero => exact le_max_right C |a' 0|
    | succ m => rw [ha_shift m]; exact (hC m).trans (le_max_left C |a' 0|)
  have hb' : Tendsto b' atTop atTop := Filter.tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hb M; refine ⟨N + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show N + 1 + m = (N + m) + 1 by omega, hb_shift (N + m)]; exact hN (N + m) (by omega)
  obtain ⟨e', lam', he'⟩ := exists_isOrderedEigenbasis_maximalHalfLineJacobi hC' hb'
  obtain ⟨e, lam, he⟩ := exists_isOrderedEigenbasis_maximalHalfLineJacobi hC hb
  have hsa' := (isSelfAdjoint_maximalHalfLineJacobi_of_bounded b' hC').isFormalAdjoint
  have hsa := (isSelfAdjoint_maximalHalfLineJacobi_of_bounded b hC).isFormalAdjoint
  rw [he'.sortedEigenvalue_eq hsa', he.sortedEigenvalue_eq hsa]; intro heq
  have he'j_ne : e' j ≠ 0 := fun h0 ↦ by
    have h1 := e'.orthonormal.1 j; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hek_ne : e k ≠ 0 := fun h0 ↦ by
    have h1 := e.orthonormal.1 k; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  exact ne_eigenvalue_prependHalfLineJacobi ha'0 ha_shift hb_shift ha hC
    ⟨e' j, he'.mem_domain j⟩ he'j_ne (he'.apply_eq j)
    ⟨e k, he.mem_domain k⟩ hek_ne (he.apply_eq k) (congrArg ((↑) : ℝ → ℂ) heq)

/-! ### Concrete Example and Reduced Counterexample -/

/-- Concrete unreduced confining half-line Jacobi example (`a ≡ 1`, `b_n = n + 1`). -/
theorem confiningJacobi_witness :
    let a : ℕ → ℝ := fun _ ↦ 1
    let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let J := maximalHalfLineJacobi a b
    IsSelfAdjoint J ∧ J.HasLowerBound 0 ∧ J.HasCompactResolvent ∧
      StrictMono J.sortedEigenvalue ∧ Tendsto J.sortedEigenvalue atTop atTop ∧
      ∃ (e : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (lam : ℕ → ℝ),
        J.IsOrderedEigenbasis e lam ∧ ∀ m n : ℕ, (e m n).im = 0 := by
  intro a b J
  have ha : ∀ n : ℕ, a n ≠ 0 := fun _ ↦ one_ne_zero
  have hC : ∀ n : ℕ, |a n| ≤ (1 : ℝ) := fun _ ↦ by simp [a]
  have hb : Tendsto b atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hdiag : ∀ n : ℕ, (0 : ℝ) ≤ b n - |a n| - (if n = 0 then 0 else |a (n - 1)|) := fun n ↦ by
    cases n with
    | zero => simp [a, b]
    | succ k =>
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      simp only [a, b, abs_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.cast_add, Nat.cast_one]; linarith
  exact ⟨isSelfAdjoint_maximalHalfLineJacobi_of_bounded b hC,
    hasLowerBound_maximalHalfLineJacobi_of_diag_sub b hC hdiag,
    hasCompactResolvent_maximalHalfLineJacobi_of_bounded_of_tendsto hC hb,
    strictMono_maximalHalfLineJacobi_sortedEigenvalue ha hC hb,
    tendsto_maximalHalfLineJacobi_sortedEigenvalue hC hb,
    exists_real_isOrderedEigenbasis_maximalHalfLineJacobi ha hC hb⟩

/-- Sharpness counterexample when unreducedness fails (`a ≡ 0`, `b = (0, 0, 1, 2, ...)`):
multiplicity `2` at eigenvalue `0`. -/
theorem reduced_confiningJacobi_counterexample :
    let a : ℕ → ℝ := fun _ ↦ 0
    let b : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | 1 => 0 | k + 2 => (k : ℝ) + 1
    let J := maximalHalfLineJacobi a b
    IsSelfAdjoint J ∧ J.HasCompactResolvent ∧ J.HasLowerBound 0 ∧
      J.sortedEigenvalue 0 = 0 ∧ J.sortedEigenvalue 1 = 0 ∧ ¬ StrictMono J.sortedEigenvalue ∧
      (∃ h0 : LinearPMap.lpHilbertBasis 0 ∈ J.domain, J ⟨LinearPMap.lpHilbertBasis 0, h0⟩ = 0) ∧
      (∃ h1 : LinearPMap.lpHilbertBasis 1 ∈ J.domain, J ⟨LinearPMap.lpHilbertBasis 1, h1⟩ = 0) := by
  intro a b J
  have hJ : J = LinearPMap.diagLpOp b := maximalHalfLineJacobi_zero_eq_diagLpOp b
  have hmono : Monotone b := monotone_nat_of_le_succ fun n ↦ by
    rcases n with _ | _ | k <;> norm_num [b]
  have htend : Tendsto b atTop atTop := Filter.tendsto_atTop_atTop.mpr fun B ↦
    let ⟨N, hN⟩ := exists_nat_gt B
    ⟨N + 2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show N + 2 + k = (N + k) + 2 by omega]
      simpa [b] using (lt_of_lt_of_le hN (Nat.cast_le.mpr (by omega : N ≤ N + k + 1))).le⟩
  have hord : J.IsOrderedEigenbasis LinearPMap.lpHilbertBasis b := by
    rw [hJ]; exact LinearPMap.isOrderedEigenbasis_diagLpOp hmono htend
  have hsa : IsSelfAdjoint J := by rw [hJ]; exact isSelfAdjoint_diagLpOp b
  have hC : ∀ n : ℕ, |a n| ≤ (0 : ℝ) := fun _ ↦ by simp [a]
  have hsort : J.sortedEigenvalue = b := hord.sortedEigenvalue_eq hsa.isFormalAdjoint
  have h01_eq : J.sortedEigenvalue 0 = J.sortedEigenvalue 1 := by simp [hsort, b]
  refine ⟨hsa, hasCompactResolvent_maximalHalfLineJacobi_of_bounded_of_tendsto hC htend,
    ?_, by simp [hsort, b], by simp [hsort, b], fun hst ↦ (hst zero_lt_one).ne h01_eq, ?_, ?_⟩
  · rw [hJ]
    exact hasLowerBound_diagLpOp_of_forall_le fun n ↦ (hmono (Nat.zero_le n)).trans' (by simp [b])
  · refine ⟨hord.mem_domain 0, ?_⟩; simpa [b] using hord.apply_eq 0
  · refine ⟨hord.mem_domain 1, ?_⟩; simpa [b] using hord.apply_eq 1

end JacobiOperator

end
