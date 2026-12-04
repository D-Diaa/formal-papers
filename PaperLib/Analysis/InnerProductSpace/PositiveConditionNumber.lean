/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Extremal Positive Singular Values, Positive-Spectrum Condition Numbers, and Row-Space Invariance

For a linear map $M : E \to_{\mathbb{K}} F$ between finite-dimensional inner product spaces over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, let $\sigma_{\max}(M) = \sigma_0(M)$ denote its
largest singular value and $\sigma_{\min}^+(M) = \sigma_{\mathrm{rank}(M) - 1}(M)$ denote its
smallest positive singular value ($0$ when $M = 0$). This module develops the coordinate-free
calculus of $\sigma_{\max}(M)$, $\sigma_{\min}^+(M)$, the positive-eigenvalue condition number
$\kappa_+(G) = \sigma_{\max}(G) / \sigma_{\min}^+(G)$ for positive semidefinite operators, the
squared singular-value condition number $\kappa(M) = \sigma_{\max}(M)^2 / \sigma_{\min}^+(M)^2$,
the Gram identity $\kappa(M) = \kappa_+(M^\dagger M)$, Rayleigh-quotient condition bounds on
$(\ker M)^\perp$, and row-space invariance $\mathrm{Range}((S M)^\dagger) =
\mathrm{Range}(M^\dagger)$ when $S$ is injective on $\mathrm{Range}(M)$.

## Main definitions

* `LinearMap.maxSingularValue`, `LinearMap.minPosSingularValue`: coordinate-free largest and
  smallest positive singular values of `M : E →ₗ[𝕜] F`.
* `LinearMap.posEigenCondition`, `LinearMap.posSingularCondition`: positive-spectrum condition
  numbers $\kappa_+(T)$ and $\kappa(M) = \sigma_{\max}(M)^2 / \sigma_{\min}^+(M)^2$.
* `LinearMap.diagPlaneMap`: concrete two-dimensional diagonal operator $\mathrm{diag}(s_1, s_2)$
  on `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `LinearMap.maxSingularValue_pos_iff`, `LinearMap.minPosSingularValue_pos_iff`,
  `LinearMap.maxSingularValue_adjoint`, `LinearMap.minPosSingularValue_adjoint`,
  `LinearMap.norm_apply_le_maxSingularValue_mul_norm`,
  `LinearMap.minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker`,
  `LinearMap.le_minPosSingularValue_of_mem_orthogonal_ker`: positivity characterizations, adjoint
  symmetry, scaling, global upper norm bound, and coercivity on `(LinearMap.ker M)ᗮ`.
* `LinearMap.singularValues_adjoint_comp_self`, `LinearMap.posEigenCondition_adjoint_comp_self`,
  `LinearMap.posSingularCondition_adjoint`, `LinearMap.one_le_posSingularCondition`,
  `LinearMap.posSingularCondition_le_of_norm_sq_sandwich`: Gram singular-value squaring,
  condition-number lower bound $1 \le \kappa(M)$ for $M \neq 0$, and Rayleigh-sandwich bound.
* `LinearMap.range_adjoint_eq_orthogonal_ker`, `LinearMap.ker_comp_eq_of_injOn_range`,
  `LinearMap.range_adjoint_comp_eq_of_injOn_range`: row-space duality and left-preconditioning
  row-space invariance.
* `LinearMap.maxSingularValue_diagPlaneMap`, `LinearMap.minPosSingularValue_diagPlaneMap`,
  `LinearMap.posSingularCondition_diagPlaneMap`: explicit singular values and condition number
  $\kappa = s_1^2 / s_2^2$ for `diagPlaneMap s₁ s₂` when $0 < s_2 \le s_1$.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/CBO9781139020411`.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  `doi:10.1017/cbo9780511840371`.
* J. M. Varah, *A lower bound for the smallest singular value of a matrix*, Linear Algebra Appl.
  **11** (1975), 3–5, `doi:10.1016/0024-3795(75)90112-3`.
* C. R. Johnson, *A Gersgorin-type lower bound for the smallest singular value*, Linear Algebra
  Appl. **112** (1989), 1–7, `doi:10.1016/0024-3795(89)90583-1`.

## Tags

singular values, condition number, Gram operator, Rayleigh quotient, row space, inner product space
-/

public section

noncomputable section

namespace LinearMap

open Module
open scoped InnerProductSpace

/-! ### 1. Extremal Positive Singular Values and Condition Numbers -/

section ExtremalSingularValues

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- Largest singular value $\sigma_{\max}(M) = \sigma_0(M)$ of a linear map between
finite-dimensional inner product spaces. -/
@[expose] def maxSingularValue (M : E →ₗ[𝕜] F) : ℝ :=
  M.singularValues 0

/-- Definitional expansion of `LinearMap.maxSingularValue`. -/
theorem maxSingularValue_def (M : E →ₗ[𝕜] F) :
    M.maxSingularValue = M.singularValues 0 := rfl

/-- Smallest positive singular value $\sigma_{\min}^+(M) = \sigma_{\mathrm{rank}(M) - 1}(M)$ of a
linear map between finite-dimensional inner product spaces (evaluating to $0$ when $M = 0$). -/
@[expose] def minPosSingularValue (M : E →ₗ[𝕜] F) : ℝ :=
  M.singularValues (finrank 𝕜 (LinearMap.range M) - 1)

/-- Definitional expansion of `LinearMap.minPosSingularValue`. -/
theorem minPosSingularValue_def (M : E →ₗ[𝕜] F) :
    M.minPosSingularValue = M.singularValues (finrank 𝕜 (LinearMap.range M) - 1) := rfl

/-- Positive-eigenvalue condition ratio $\kappa_+(T) = \sigma_{\max}(T) / \sigma_{\min}^+(T)$ for
an endomorphism $T : E \to_{\mathbb{K}} E$ (coinciding with
$\lambda_{\max}(T) / \lambda_{\min}^+(T)$ when $T$ is positive semidefinite). -/
@[expose] def posEigenCondition (T : E →ₗ[𝕜] E) : ℝ :=
  T.maxSingularValue / T.minPosSingularValue

/-- Definitional expansion of `LinearMap.posEigenCondition`. -/
theorem posEigenCondition_def (T : E →ₗ[𝕜] E) :
    T.posEigenCondition = T.maxSingularValue / T.minPosSingularValue := rfl

/-- Squared positive singular-value condition number
$\kappa(M) = \sigma_{\max}(M)^2 / \sigma_{\min}^+(M)^2$. -/
@[expose] def posSingularCondition (M : E →ₗ[𝕜] F) : ℝ :=
  M.maxSingularValue ^ 2 / M.minPosSingularValue ^ 2

/-- Definitional expansion of `LinearMap.posSingularCondition`. -/
theorem posSingularCondition_def (M : E →ₗ[𝕜] F) :
    M.posSingularCondition = M.maxSingularValue ^ 2 / M.minPosSingularValue ^ 2 := rfl

omit [FiniteDimensional 𝕜 F] in
private theorem finrank_range_pos_iff {M : E →ₗ[𝕜] F} :
    0 < finrank 𝕜 (LinearMap.range M) ↔ M ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]

/-- The largest singular value of the zero map is `0`. -/
@[simp, grind =]
theorem maxSingularValue_zero : (0 : E →ₗ[𝕜] F).maxSingularValue = 0 := by
  simp [maxSingularValue_def]

/-- `LinearMap.maxSingularValue` is nonnegative. -/
theorem maxSingularValue_nonneg (M : E →ₗ[𝕜] F) : 0 ≤ M.maxSingularValue :=
  M.singularValues_nonneg 0

/-- `M.maxSingularValue` dominates every singular value `M.singularValues i`. -/
theorem singularValues_le_maxSingularValue (M : E →ₗ[𝕜] F) (i : ℕ) :
    M.singularValues i ≤ M.maxSingularValue :=
  M.singularValues_antitone (Nat.zero_le i)

/-- `M.maxSingularValue` is strictly positive if and only if `M ≠ 0`. -/
@[simp, grind =]
theorem maxSingularValue_pos_iff {M : E →ₗ[𝕜] F} :
    0 < M.maxSingularValue ↔ M ≠ 0 := by
  rw [maxSingularValue_def, M.singularValues_pos_iff_lt_finrank_range, finrank_range_pos_iff]

/-- `M.maxSingularValue` vanishes if and only if `M = 0`. -/
@[simp]
theorem maxSingularValue_eq_zero_iff {M : E →ₗ[𝕜] F} :
    M.maxSingularValue = 0 ↔ M = 0 := by
  rw [← not_iff_not, ← ne_eq, ← (M.maxSingularValue_nonneg).lt_iff_ne', maxSingularValue_pos_iff]

/-- Taking the adjoint preserves `LinearMap.maxSingularValue`. -/
@[simp]
theorem maxSingularValue_adjoint (M : E →ₗ[𝕜] F) :
    (adjoint M).maxSingularValue = M.maxSingularValue := by
  simp [maxSingularValue_def]

/-- Scaling by `c` multiplies `LinearMap.maxSingularValue` by `‖c‖`. -/
@[simp]
theorem maxSingularValue_smul (c : 𝕜) (M : E →ₗ[𝕜] F) :
    (c • M).maxSingularValue = ‖c‖ * M.maxSingularValue := by
  simp [maxSingularValue_def]

/-- Global operator-norm bound `‖M x‖ ≤ M.maxSingularValue * ‖x‖`. -/
theorem norm_apply_le_maxSingularValue_mul_norm (M : E →ₗ[𝕜] F) (x : E) :
    ‖M x‖ ≤ M.maxSingularValue * ‖x‖ := by
  rw [maxSingularValue_def]
  refine M.norm_apply_le_singularValues_mul_norm ?_
  rw [OrthonormalBasis.mem_spanIndices_iff]
  intro i hi
  exact (hi (Nat.zero_le _)).elim

/-- Any uniform norm bound `‖M x‖ ≤ c * ‖x‖` (`0 ≤ c`) bounds `M.maxSingularValue` above by `c`. -/
theorem maxSingularValue_le_of_norm_apply_le {M : E →ₗ[𝕜] F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : E, ‖M x‖ ≤ c * ‖x‖) : M.maxSingularValue ≤ c :=
  M.singularValues_le_of_norm_apply_le hc h 0

/-- The smallest positive singular value of the zero map is `0`. -/
@[simp, grind =]
theorem minPosSingularValue_zero : (0 : E →ₗ[𝕜] F).minPosSingularValue = 0 := by
  simp [minPosSingularValue_def]

/-- `LinearMap.minPosSingularValue` is nonnegative. -/
theorem minPosSingularValue_nonneg (M : E →ₗ[𝕜] F) : 0 ≤ M.minPosSingularValue :=
  M.singularValues_nonneg _

/-- `M.minPosSingularValue` is strictly positive if and only if `M ≠ 0`. -/
@[simp, grind =]
theorem minPosSingularValue_pos_iff {M : E →ₗ[𝕜] F} :
    0 < M.minPosSingularValue ↔ M ≠ 0 := by
  rw [minPosSingularValue_def, M.singularValues_pos_iff_lt_finrank_range, ← finrank_range_pos_iff]
  omega

/-- `M.minPosSingularValue` vanishes if and only if `M = 0`. -/
@[simp]
theorem minPosSingularValue_eq_zero_iff {M : E →ₗ[𝕜] F} :
    M.minPosSingularValue = 0 ↔ M = 0 := by
  rw [← not_iff_not, ← ne_eq, ← (M.minPosSingularValue_nonneg).lt_iff_ne',
    minPosSingularValue_pos_iff]

/-- `M.minPosSingularValue` never exceeds `M.maxSingularValue`. -/
theorem minPosSingularValue_le_maxSingularValue (M : E →ₗ[𝕜] F) :
    M.minPosSingularValue ≤ M.maxSingularValue :=
  M.singularValues_le_maxSingularValue _

/-- Taking the adjoint preserves `LinearMap.minPosSingularValue`. -/
@[simp]
theorem minPosSingularValue_adjoint (M : E →ₗ[𝕜] F) :
    (adjoint M).minPosSingularValue = M.minPosSingularValue := by
  rw [minPosSingularValue_def, minPosSingularValue_def, M.finrank_range_adjoint,
    M.singularValues_adjoint]

/-- Scaling by `c` multiplies `LinearMap.minPosSingularValue` by `‖c‖`. -/
@[simp]
theorem minPosSingularValue_smul (c : 𝕜) (M : E →ₗ[𝕜] F) :
    (c • M).minPosSingularValue = ‖c‖ * M.minPosSingularValue := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [minPosSingularValue_def, minPosSingularValue_def, LinearMap.range_smul M c hc,
      singularValues_smul, Finsupp.smul_apply, smul_eq_mul]

/-- **Orthogonal-kernel coercivity**: for every $x \in (\ker M)^\perp$,
$\sigma_{\min}^+(M) \|x\| \le \|M x\|$. -/
theorem minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker (M : E →ₗ[𝕜] F) {x : E}
    (hx : x ∈ (LinearMap.ker M)ᗮ) :
    M.minPosSingularValue * ‖x‖ ≤ ‖M x‖ := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have hrank : 0 < finrank 𝕜 (LinearMap.range M) := finrank_range_pos_iff.mpr hM
    rw [minPosSingularValue_def]
    refine M.singularValues_mul_norm_le_norm_apply ?_
    rw [OrthonormalBasis.mem_spanIndices_iff]
    intro i hi
    have hge : finrank 𝕜 (LinearMap.range M) ≤ (i : ℕ) := by
      change ¬ (i : ℕ) ≤ finrank 𝕜 (LinearMap.range M) - 1 at hi
      omega
    have hσ0 : M.singularValues i = 0 := M.singularValues_eq_zero_iff_le_finrank_range.mpr hge
    have hker : M.rightSingularBasis i ∈ LinearMap.ker M := by
      rw [LinearMap.mem_ker, M.apply_rightSingularBasis_eq_zero_iff]
      exact hσ0
    rw [OrthonormalBasis.repr_apply_apply]
    exact (Submodule.mem_orthogonal _ _).mp hx _ hker

/-- Lower coercivity criterion: if $M \neq 0$ and $c \|x\| \le \|M x\|$ for all
$x \in (\ker M)^\perp$, then $c \le \sigma_{\min}^+(M)$. -/
theorem le_minPosSingularValue_of_mem_orthogonal_ker {M : E →ₗ[𝕜] F} (hM : M ≠ 0) {c : ℝ}
    (h : ∀ x ∈ (LinearMap.ker M)ᗮ, c * ‖x‖ ≤ ‖M x‖) :
    c ≤ M.minPosSingularValue := by
  have hrank : 0 < finrank 𝕜 (LinearMap.range M) := finrank_range_pos_iff.mpr hM
  set k : ℕ := finrank 𝕜 (LinearMap.range M) - 1
  have hk_lt_range : k < finrank 𝕜 (LinearMap.range M) := by omega
  have hk_lt_E : k < finrank 𝕜 E := hk_lt_range.trans_le M.finrank_range_le
  let ik : Fin (finrank 𝕜 E) := ⟨k, hk_lt_E⟩
  let vk : E := M.rightSingularBasis ik
  have hσ_pos : 0 < M.singularValues ik :=
    M.singularValues_pos_iff_lt_finrank_range.mpr hk_lt_range
  have hvk_orth : vk ∈ (LinearMap.ker M)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    have hMz : M z = 0 := LinearMap.mem_ker.mp hz
    have hinner := M.inner_apply_rightSingularBasis ik z
    rw [hMz, inner_zero_right] at hinner
    have hsq_ne : ((M.singularValues ik ^ 2 : ℝ) : 𝕜) ≠ 0 := by
      exact_mod_cast (sq_pos_of_pos hσ_pos).ne'
    have hvz0 : ⟪vk, z⟫_𝕜 = 0 := (mul_eq_zero.mp hinner.symm).resolve_left hsq_ne
    exact inner_eq_zero_symm.mp hvz0
  have hvk_norm : ‖vk‖ = 1 := M.rightSingularBasis.orthonormal.1 ik
  have hMvk_norm : ‖M vk‖ = M.minPosSingularValue := by
    simp [vk, ik, k, minPosSingularValue_def]
  have hle := h vk hvk_orth
  rwa [hvk_norm, mul_one, hMvk_norm] at hle

end ExtremalSingularValues

/-! ### 2. Gram Condition Identity and Rayleigh Condition Bounds -/

section GramAndCondition

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The singular values of the Gram operator $M^\dagger M$ are the squared singular values of
$M$. -/
theorem singularValues_adjoint_comp_self (M : E →ₗ[𝕜] F) (i : ℕ) :
    (adjoint M ∘ₗ M).singularValues i = M.singularValues i ^ 2 := by
  set G := adjoint M ∘ₗ M
  rcases lt_or_ge i (finrank 𝕜 E) with hi | hi
  · have hG_adj : adjoint G = G := by simp [G, adjoint_comp]
    have heig : ∀ k : Fin (finrank 𝕜 E),
        (adjoint G ∘ₗ G) (M.rightSingularBasis k) =
          (((M.singularValues k ^ 2) ^ 2 : ℝ) : 𝕜) • M.rightSingularBasis k := fun k ↦ by
      rw [hG_adj, comp_apply, M.adjoint_comp_self_rightSingularBasis k, map_smul,
        M.adjoint_comp_self_rightSingularBasis k, smul_smul]
      norm_cast; ring_nf
    have hant : Antitone fun k : Fin (finrank 𝕜 E) ↦ (M.singularValues k ^ 2) ^ 2 :=
      fun a b hab ↦ pow_le_pow_left₀ (sq_nonneg _) (M.sq_singularValues_antitone hab) 2
    have hsq := G.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis M.rightSingularBasis hant
      heig ⟨i, hi⟩
    exact (sq_eq_sq₀ (G.singularValues_nonneg i) (sq_nonneg _)).mp hsq
  · rw [G.singularValues_of_finrank_le hi, M.singularValues_of_finrank_le hi, zero_pow two_ne_zero]

/-- $\sigma_{\max}(M^\dagger M) = \sigma_{\max}(M)^2$. -/
@[simp]
theorem maxSingularValue_adjoint_comp_self (M : E →ₗ[𝕜] F) :
    (adjoint M ∘ₗ M).maxSingularValue = M.maxSingularValue ^ 2 :=
  M.singularValues_adjoint_comp_self 0

/-- $\sigma_{\min}^+(M^\dagger M) = \sigma_{\min}^+(M)^2$. -/
@[simp]
theorem minPosSingularValue_adjoint_comp_self (M : E →ₗ[𝕜] F) :
    (adjoint M ∘ₗ M).minPosSingularValue = M.minPosSingularValue ^ 2 := by
  rw [minPosSingularValue_def, minPosSingularValue_def, M.range_adjoint_comp_self,
    M.finrank_range_adjoint, M.singularValues_adjoint_comp_self]

/-- **Gram condition-number identity**: $\kappa_+(M^\dagger M) = \kappa(M)$. -/
@[simp]
theorem posEigenCondition_adjoint_comp_self (M : E →ₗ[𝕜] F) :
    (adjoint M ∘ₗ M).posEigenCondition = M.posSingularCondition := by
  rw [posEigenCondition_def, posSingularCondition_def, maxSingularValue_adjoint_comp_self,
    minPosSingularValue_adjoint_comp_self]

/-- Taking the adjoint preserves `LinearMap.posSingularCondition`. -/
@[simp]
theorem posSingularCondition_adjoint (M : E →ₗ[𝕜] F) :
    (adjoint M).posSingularCondition = M.posSingularCondition := by
  simp [posSingularCondition_def]

/-- Every nonzero linear map satisfies `1 ≤ M.posSingularCondition`. -/
theorem one_le_posSingularCondition {M : E →ₗ[𝕜] F} (hM : M ≠ 0) :
    1 ≤ M.posSingularCondition := by
  have hpos : 0 < M.minPosSingularValue ^ 2 :=
    sq_pos_of_pos (minPosSingularValue_pos_iff.mpr hM)
  rw [posSingularCondition_def, one_le_div hpos]
  exact pow_le_pow_left₀ M.minPosSingularValue_nonneg M.minPosSingularValue_le_maxSingularValue 2

/-- Every nonzero linear map has strictly positive `posSingularCondition`. -/
theorem posSingularCondition_pos {M : E →ₗ[𝕜] F} (hM : M ≠ 0) :
    0 < M.posSingularCondition :=
  zero_lt_one.trans_le (one_le_posSingularCondition hM)

/-- **Rayleigh-sandwich condition bound**: if $M \neq 0$, $0 < a$, $a \|x\|^2 \le \|M x\|^2$ on
$(\ker M)^\perp$, and $\|M x\|^2 \le b \|x\|^2$ for all $x \in E$, then
$\kappa(M) \le b / a$. -/
theorem posSingularCondition_le_of_norm_sq_sandwich {M : E →ₗ[𝕜] F} (hM : M ≠ 0) {a b : ℝ}
    (ha : 0 < a) (hlo : ∀ x ∈ (LinearMap.ker M)ᗮ, a * ‖x‖ ^ 2 ≤ ‖M x‖ ^ 2)
    (hhi : ∀ x : E, ‖M x‖ ^ 2 ≤ b * ‖x‖ ^ 2) :
    M.posSingularCondition ≤ b / a := by
  obtain ⟨x₀, hx₀⟩ : ∃ x : E, M x ≠ 0 := by
    by_contra hall; push Not at hall
    exact hM (LinearMap.ext hall)
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ hx₀ (by simp [h])
  have hb_nn : 0 ≤ b := by
    have h1 := hhi x₀
    have hx2 : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀_ne)
    nlinarith [sq_nonneg ‖M x₀‖]
  have hmax_le : M.maxSingularValue ≤ Real.sqrt b := by
    refine maxSingularValue_le_of_norm_apply_le (Real.sqrt_nonneg b) fun x ↦ ?_
    have hsq : ‖M x‖ ^ 2 ≤ (Real.sqrt b * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hb_nn]
      exact hhi x
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  have hmin_ge : Real.sqrt a ≤ M.minPosSingularValue := by
    refine le_minPosSingularValue_of_mem_orthogonal_ker hM fun x hx ↦ ?_
    have hsq : (Real.sqrt a * ‖x‖) ^ 2 ≤ ‖M x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha.le]
      exact hlo x hx
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsq
  have hmax_sq : M.maxSingularValue ^ 2 ≤ b := by
    have h := pow_le_pow_left₀ M.maxSingularValue_nonneg hmax_le 2
    rwa [Real.sq_sqrt hb_nn] at h
  have hmin_sq : a ≤ M.minPosSingularValue ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg a) hmin_ge 2
    rwa [Real.sq_sqrt ha.le] at h
  have hmin_pos : 0 < M.minPosSingularValue ^ 2 := ha.trans_le hmin_sq
  rw [posSingularCondition_def]
  calc M.maxSingularValue ^ 2 / M.minPosSingularValue ^ 2
      ≤ b / M.minPosSingularValue ^ 2 := div_le_div_of_nonneg_right hmax_sq hmin_pos.le
    _ ≤ b / a := div_le_div_of_nonneg_left hb_nn ha hmin_sq

end GramAndCondition

/-! ### 3. Row-Space Duality and Left-Preconditioning Invariance -/

section RowSpaceInvariance

/-- If `S : F →ₗ[𝕜] G` is injective on `LinearMap.range M`, then
`LinearMap.ker (S ∘ₗ M) = LinearMap.ker M`. -/
theorem ker_comp_eq_of_injOn_range {𝕜 E F G : Type*} [Semiring 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F] [AddCommMonoid G] [Module 𝕜 G]
    {M : E →ₗ[𝕜] F} {S : F →ₗ[𝕜] G}
    (hS : Set.InjOn S (LinearMap.range M)) :
    LinearMap.ker (S ∘ₗ M) = LinearMap.ker M := by
  ext x
  simp only [LinearMap.mem_ker, comp_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_zero]⟩
  exact hS ⟨x, rfl⟩ (zero_mem _) (hx.trans (map_zero S).symm)

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

/-- In finite-dimensional inner product spaces, the range of the adjoint (row space) is the
orthogonal complement of the kernel: $\mathrm{Range}(M^\dagger) = (\ker M)^\perp$. -/
theorem range_adjoint_eq_orthogonal_ker (M : E →ₗ[𝕜] F) :
    LinearMap.range (adjoint M) = (LinearMap.ker M)ᗮ :=
  (LinearMap.orthogonal_ker M).symm

/-- **Row-space invariance under left preconditioning**: if $S : F \to_{\mathbb{K}} G$ is injective
on $\mathrm{Range}(M)$, then $\mathrm{Range}((S \circ M)^\dagger) = \mathrm{Range}(M^\dagger)$. -/
theorem range_adjoint_comp_eq_of_injOn_range {M : E →ₗ[𝕜] F} {S : F →ₗ[𝕜] G}
    (hS : Set.InjOn S (LinearMap.range M)) :
    LinearMap.range (adjoint (S ∘ₗ M)) = LinearMap.range (adjoint M) := by
  rw [range_adjoint_eq_orthogonal_ker, range_adjoint_eq_orthogonal_ker,
    ker_comp_eq_of_injOn_range hS]

end RowSpaceInvariance

/-! ### 4. Two-Dimensional Diagonal Operator Witness -/

section DiagonalWitness

/-- Diagonal linear operator $\mathrm{diag}(s_1, s_2)$ on $\mathbb{R}^2$. -/
@[expose] def diagPlaneMap (s₁ s₂ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Matrix.diagonal ![s₁, s₂])

private lemma antitone_norm_vec2 {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂) (hs : s₂ ≤ s₁) :
    Antitone fun k : Fin 2 ↦ ‖(![s₁, s₂] : Fin 2 → ℝ) k‖ := by
  have hs₁ : 0 ≤ s₁ := hs₂.trans hs
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [Real.norm_eq_abs, abs_of_nonneg hs₁, abs_of_nonneg hs₂]

/-- For $0 \le s_2 \le s_1$, `diagPlaneMap s₁ s₂` has largest singular value `s₁`. -/
theorem maxSingularValue_diagPlaneMap {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂) (hs : s₂ ≤ s₁) :
    (diagPlaneMap s₁ s₂).maxSingularValue = s₁ := by
  have hs₁ : 0 ≤ s₁ := hs₂.trans hs
  have h0 := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ)
    ![s₁, s₂] (Equiv.refl (Fin 2)) (antitone_norm_vec2 hs₂ hs) 0
  simpa [diagPlaneMap, maxSingularValue_def, Real.norm_eq_abs, abs_of_nonneg hs₁] using h0

/-- For $0 < s_2 \le s_1$, `diagPlaneMap s₁ s₂` has smallest positive singular value `s₂`. -/
theorem minPosSingularValue_diagPlaneMap {s₁ s₂ : ℝ} (hs₂ : 0 < s₂) (hs : s₂ ≤ s₁) :
    (diagPlaneMap s₁ s₂).minPosSingularValue = s₂ := by
  have h1 := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ)
    ![s₁, s₂] (Equiv.refl (Fin 2)) (antitone_norm_vec2 hs₂.le hs) 1
  have hσ1 : (diagPlaneMap s₁ s₂).singularValues 1 = s₂ := by
    simpa [diagPlaneMap, Real.norm_eq_abs, abs_of_pos hs₂] using h1
  have hpos1 : 0 < (diagPlaneMap s₁ s₂).singularValues 1 := by rwa [hσ1]
  have hlt2 : 1 < finrank ℝ (LinearMap.range (diagPlaneMap s₁ s₂)) :=
    (diagPlaneMap s₁ s₂).singularValues_pos_iff_lt_finrank_range.mp hpos1
  have hle2 : finrank ℝ (LinearMap.range (diagPlaneMap s₁ s₂)) ≤ 2 := by
    calc finrank ℝ (LinearMap.range (diagPlaneMap s₁ s₂))
        ≤ finrank ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.finrank_le _
      _ = 2 := finrank_euclideanSpace_fin
  have hrank : finrank ℝ (LinearMap.range (diagPlaneMap s₁ s₂)) = 2 := by omega
  simpa [minPosSingularValue_def, hrank] using hσ1

/-- For $0 < s_2 \le s_1$, `diagPlaneMap s₁ s₂` has squared positive singular-value condition
number $s_1^2 / s_2^2$. -/
theorem posSingularCondition_diagPlaneMap {s₁ s₂ : ℝ} (hs₂ : 0 < s₂) (hs : s₂ ≤ s₁) :
    (diagPlaneMap s₁ s₂).posSingularCondition = s₁ ^ 2 / s₂ ^ 2 := by
  rw [posSingularCondition_def, maxSingularValue_diagPlaneMap hs₂.le hs,
    minPosSingularValue_diagPlaneMap hs₂ hs]

end DiagonalWitness

end LinearMap
