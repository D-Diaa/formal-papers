/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.SemidefiniteCone

/-!
# Monotone Operator Interpolation, Gram Realizability, and Homogeneous SDP Duality

This module develops five reusable pillars supporting performance estimation problems (PEPs),
operator splitting, and matrix-parametrized Lyapunov analyses on arbitrary real Hilbert spaces
(without finite-dimensionality assumptions on the ambient Hilbert space $H$):

1. **Un-divided inverse-cocoercivity (`MonotoneOperator.IsInvCocoercive`)**: the totalization-safe
   predicate $\|C(x) - C(y)\|^2 \le \beta \langle C(x) - C(y), x - y \rangle$, avoiding `0⁻¹ = 0`
   degeneracies at $\beta = 0$, together with equivalence with `IsCocoercive β⁻¹` for $\beta > 0$,
   constancy at $\beta = 0$, Lipschitz continuity, monotonicity, and maximal monotonicity.
2. **Two-point interpolation on arbitrary real Hilbert spaces**: constructive necessary and
   sufficient conditions for extending two input-output pairs to a maximally monotone set-valued
   operator or to an inverse-cocoercive / cocoercive single-valued operator.
3. **Hilbert-space Gram-matrix realizability**: positive semidefiniteness of Gram matrices,
   existence of $d$-element orthonormal families whenever $d \le \mathrm{rank}_{\mathbb{R}}(H)$,
   and exact Gram realizability of $d \times d$ real positive semidefinite matrices for both
   finite- and infinite-dimensional $H$.
4. **Block PSD Schur complement, zero-corner vanishing, and low-rank PSD factorization**:
   Schur complement equivalence for positive-definite lower-right blocks, vanishing of off-diagonal
   blocks bordering a zero block, and $(n - 1)$-column factorization under a null vector.
5. **Homogeneous inequality SDP Slater strong duality**: derived from conic primal Slater strong
   duality on `ProperCone.psdCone (Fin N)` paired with `ProperCone.nonnegOrthant ι`, together with
   concrete nontrivial sharpness witnesses.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `MonotoneOperator.IsInvCocoercive`: un-divided $\beta$-inverse-cocoercivity for single-valued
  operators on a real inner product space.

## Main results

* `MonotoneOperator.isInvCocoercive_iff_isCocoercive_inv`,
  `MonotoneOperator.isInvCocoercive_zero_iff`, `MonotoneOperator.isInvCocoercive_const`,
  `MonotoneOperator.IsInvCocoercive.lipschitzWith`,
  `MonotoneOperator.IsInvCocoercive.isMonotoneOperator`,
  `MonotoneOperator.IsInvCocoercive.isMaximalMonotone_ofFun`: characterization and regularity
  properties of inverse-cocoercive operators.
* `MonotoneOperator.exists_isMaximalMonotone_zero_mem_and_mem`,
  `MonotoneOperator.exists_isMaximalMonotone_mem_pair`,
  `MonotoneOperator.exists_isInvCocoercive_zero_and_apply`,
  `MonotoneOperator.exists_isCocoercive_zero_and_apply`,
  `MonotoneOperator.exists_isInvCocoercive_apply_pair`: two-point maximal monotone and
  inverse-cocoercive / cocoercive interpolation on arbitrary real Hilbert and inner product spaces.
* `MonotoneOperator.posSemidef_gram`, `MonotoneOperator.exists_orthonormal_of_le_rank`,
  `MonotoneOperator.posSemidef_iff_exists_gram`: Gram-matrix realizability of real positive
  semidefinite matrices.
* `Matrix.posSemidef_fromBlocks_iff_schur_of_posDef`,
  `Matrix.eq_zero_of_posSemidef_fromBlocks_zero`,
  `Matrix.ker_transpose_eq_ker_mul_transpose`,
  `Matrix.exists_mul_transpose_eq_of_posSemidef_of_mulVec_zero`: block PSD Schur complement,
  zero-corner vanishing, and low-rank PSD factorization.
* `Matrix.forall_posSemidef_trace_nonpos_iff_exists_dual_of_slater`: homogeneous inequality SDP
  Slater strong duality.
* `MonotoneOperator.exists_neg_inner_not_isMaximalMonotone_pair`,
  `MonotoneOperator.exists_not_isInvCocoercive_pair`,
  `PaperLib.MonotoneOperator.exists_ne_zero_not_isInvCocoercive_pair`,
  `MonotoneOperator.exists_isInvCocoercive_zero_not_nonconst`,
  `PaperLib.MonotoneOperator.forall_ne_zero_not_isInvCocoercive_zero_self`,
  `Matrix.exists_nonSlater_sdp_duality_failure`: sharpness counterexamples.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, Cham, 2017, `doi:10.1007/978-3-319-48311-5`.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`.
* M. V. Ramana, L. Tunçel, and H. Wolkowicz, *Strong Duality for Semidefinite Programming*,
  SIAM J. Optim. **7** (1997), no. 3, 641–662, `doi:10.1137/s1052623495288350`.
* E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms and Analyses via Monotone
  Operators*, Cambridge University Press, 2022, `doi:10.1017/9781009160865`.
* A. B. Taylor, J. M. Hendrickx, and F. Glineur, *Smooth strongly convex interpolation and exact
  worst-case performance of first-order methods*, Math. Program. **161** (2017), 307–345,
  `doi:10.1007/s10107-016-1009-3`.
* A. B. Taylor, J. M. Hendrickx, and F. Glineur, *Exact Worst-Case Performance of First-Order
  Methods for Composite Convex Optimization*, SIAM J. Optim. **27** (2017), no. 3, 1283–1313,
  `doi:10.1137/16m108104x`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder NNReal

namespace MonotoneOperator

/-! ### Un-Divided Inverse-Cocoercivity -/

section InvCocoercive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Given $\beta \in \mathbb{R}$, a single-valued operator $C : H \to H$ on a real inner product
space is *$\beta$-inverse-cocoercive* if
$\|C(x) - C(y)\|^2 \le \beta \langle C(x) - C(y), x - y \rangle$ for all $x, y \in H$.
This un-divided form agrees with $\beta^{-1}$-cocoercivity for $\beta > 0$ and avoids the
`0⁻¹ = 0` totalization degeneracy at $\beta = 0$ (where it characterizes constant maps). -/
@[expose] def IsInvCocoercive (β : ℝ) (C : H → H) : Prop :=
  ∀ x y : H, ‖C x - C y‖ ^ 2 ≤ β * ⟪C x - C y, x - y⟫_ℝ

/-- Definitional equality for `MonotoneOperator.IsInvCocoercive`. -/
theorem isInvCocoercive_def (β : ℝ) (C : H → H) :
    IsInvCocoercive β C = ∀ x y : H, ‖C x - C y‖ ^ 2 ≤ β * ⟪C x - C y, x - y⟫_ℝ :=
  rfl

/-- Characterization of `MonotoneOperator.IsInvCocoercive` by
$\|C(x) - C(y)\|^2 \le \beta \langle C(x) - C(y), x - y \rangle$. -/
@[simp, grind =]
theorem isInvCocoercive_iff {β : ℝ} {C : H → H} :
    IsInvCocoercive β C ↔ ∀ x y : H, ‖C x - C y‖ ^ 2 ≤ β * ⟪C x - C y, x - y⟫_ℝ :=
  Iff.rfl

/-- For $\beta > 0$, $\beta$-inverse-cocoercivity is equivalent to $\beta^{-1}$-cocoercivity. -/
theorem isInvCocoercive_iff_isCocoercive_inv {β : ℝ} (hβ : 0 < β) {C : H → H} :
    IsInvCocoercive β C ↔ IsCocoercive β⁻¹ C := by
  simp only [isInvCocoercive_iff, isCocoercive_iff]
  refine forall₂_congr fun x y ↦ ?_
  rw [inv_mul_le_iff₀ hβ]

/-- At $\beta = 0$, inverse-cocoercivity characterizes constant maps. -/
theorem isInvCocoercive_zero_iff {C : H → H} :
    IsInvCocoercive 0 C ↔ ∀ x y : H, C x = C y := by
  simp only [isInvCocoercive_iff, zero_mul]
  refine forall₂_congr fun x y ↦ ?_
  constructor
  · intro h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (C x - C y)]))
  · intro h
    simp [h]

/-- Every constant map is $\beta$-inverse-cocoercive for any $\beta \in \mathbb{R}$. -/
theorem isInvCocoercive_const (β : ℝ) (c : H) :
    IsInvCocoercive β (fun _ : H ↦ c) := by
  intro x y
  simp

/-- Every $\beta$-inverse-cocoercive operator with $\beta \ge 0$ is $\beta$-Lipschitz. -/
theorem IsInvCocoercive.lipschitzWith {β : ℝ} (hβ : 0 ≤ β) {C : H → H}
    (hC : IsInvCocoercive β C) : LipschitzWith (Real.toNNReal β) C := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal β hβ, dist_eq_norm, dist_eq_norm]
  rcases eq_or_ne (C x) (C y) with hxy | hxy
  · rw [hxy, sub_self, norm_zero]
    exact mul_nonneg hβ (norm_nonneg _)
  · have hpos : 0 < ‖C x - C y‖ := norm_sub_pos_iff.mpr hxy
    have hcs : ‖C x - C y‖ ^ 2 ≤ β * (‖C x - C y‖ * ‖x - y‖) :=
      (hC x y).trans (mul_le_mul_of_nonneg_left (real_inner_le_norm (C x - C y) (x - y)) hβ)
    exact le_of_mul_le_mul_right (by linarith [sq ‖C x - C y‖]) hpos

/-- Every $\beta$-inverse-cocoercive operator with $\beta \ge 0$ is a monotone operator. -/
theorem IsInvCocoercive.isMonotoneOperator {β : ℝ} (hβ : 0 ≤ β) {C : H → H}
    (hC : IsInvCocoercive β C) : IsMonotoneOperator C := by
  rcases eq_or_lt_of_le hβ with rfl | hpos
  · have hconst := isInvCocoercive_zero_iff.mp hC
    intro x y
    simp [hconst x y]
  · exact ((isInvCocoercive_iff_isCocoercive_inv hpos).mp hC).isMonotoneOperator
      (inv_nonneg.mpr hpos.le)

/-- Every $\beta$-inverse-cocoercive operator with $\beta \ge 0$ defines a maximally monotone
single-valued operator `ofFun C`. -/
theorem IsInvCocoercive.isMaximalMonotone_ofFun {β : ℝ} (hβ : 0 ≤ β) {C : H → H}
    (hC : IsInvCocoercive β C) : IsMaximalMonotone (ofFun C) :=
  isMaximalMonotone_ofFun_of_continuous (hC.isMonotoneOperator hβ)
    (hC.lipschitzWith hβ).continuous

end InvCocoercive

/-! ### Two-Point Maximal Monotone and Inverse-Cocoercive Interpolation -/

section TwoPointInterpolation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Shifted graph operator $(x, u) \mapsto (x + x', u + a')$ preserves maximal monotonicity. -/
private lemma isMaximalMonotone_shift {A : H → Set H} (hA : IsMaximalMonotone A)
    (x₀ a₀ : H) : IsMaximalMonotone (fun y : H ↦ (fun u ↦ u + a₀) '' A (y - x₀)) := by
  refine ⟨?_, fun x u h ↦ ?_⟩
  · rintro x y _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    have hdiff1 : x - y = (x - x₀) - (y - x₀) := by abel
    have hdiff2 : (u + a₀) - (v + a₀) = u - v := by abel
    rw [hdiff1, hdiff2]
    exact hA.isSetMonotone hu hv
  · refine ⟨u - a₀, hA.mem_of_monotone fun y v hv ↦ ?_, sub_add_cancel u a₀⟩
    have hmem : v + a₀ ∈ (fun w ↦ w + a₀) '' A ((y + x₀) - x₀) := by
      refine ⟨v, ?_, rfl⟩
      simpa only [add_sub_cancel_right] using hv
    have hineq := h hmem
    have h1 : x - (y + x₀) = (x - x₀) - y := by abel
    have h2 : u - (v + a₀) = (u - a₀) - v := by abel
    rwa [h1, h2] at hineq

/-- **Two-point maximal monotone interpolation (anchored at `0`)**: on any real Hilbert space $H$,
there exists a maximally monotone operator $A : H \to \mathcal{P}(H)$ with $0 \in A(0)$ and
$a \in A(x)$ if and only if $\langle x, a \rangle \ge 0$. -/
theorem exists_isMaximalMonotone_zero_mem_and_mem [CompleteSpace H] {x a : H} :
    0 ≤ ⟪x, a⟫_ℝ ↔ ∃ A : H → Set H, IsMaximalMonotone A ∧ (0 : H) ∈ A 0 ∧ a ∈ A x := by
  constructor
  · intro hxa
    by_cases hx : x = 0
    · subst hx
      refine ⟨VariationalAnalysis.convexNormalCone ({0} : Set H),
        isMaximalMonotone_convexNormalCone (Set.singleton_nonempty 0) isClosed_singleton
          (convex_singleton 0), ?_, ?_⟩
      · exact ⟨Set.mem_singleton 0, fun y hy ↦ by simp [Set.mem_singleton_iff.mp hy]⟩
      · exact ⟨Set.mem_singleton 0, fun y hy ↦ by simp [Set.mem_singleton_iff.mp hy]⟩
    · have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      let α : ℝ := ⟪a, x⟫_ℝ / ‖x‖ ^ 2
      have hα_nonneg : 0 ≤ α := div_nonneg (by rwa [real_inner_comm]) hnorm_pos.le
      let w : H := a - α • x
      have hwx : ⟪w, x⟫_ℝ = 0 := by
        dsimp only [w, α]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ hnorm_pos.ne', sub_self]
      let B : H →L[ℝ] H :=
        α • ContinuousLinearMap.id ℝ H +
          (‖x‖ ^ 2)⁻¹ • ((innerSL ℝ x).smulRight w - (innerSL ℝ w).smulRight x)
      have hB_apply : ∀ y : H,
          B y = α • y + (‖x‖ ^ 2)⁻¹ • (⟪x, y⟫_ℝ • w - ⟪w, y⟫_ℝ • x) := fun y ↦ by
        simp [B]
      have hB_mono : ∀ y : H, 0 ≤ ⟪y, B y⟫_ℝ := fun y ↦ by
        have hcalc : ⟪y, B y⟫_ℝ = α * ‖y‖ ^ 2 := by
          rw [hB_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
            inner_sub_right, real_inner_smul_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq, real_inner_comm x y, real_inner_comm w y]
          ring
        rw [hcalc]
        exact mul_nonneg hα_nonneg (sq_nonneg _)
      have hBx : B x = a := by
        rw [hB_apply, real_inner_self_eq_norm_sq, hwx, zero_smul, sub_zero, smul_smul,
          inv_mul_cancel₀ hnorm_pos.ne', one_smul]
        dsimp only [w]
        abel
      refine ⟨ofFun B, isMaximalMonotone_ofFun_continuousLinearMap hB_mono, ?_, ?_⟩
      · simp only [mem_ofFun_iff, map_zero]
      · simp only [mem_ofFun_iff, hBx]
  · rintro ⟨A, hA, h0, ha⟩
    have hmono := hA.isSetMonotone ha h0
    simpa only [sub_zero] using hmono

/-- **Two-point maximal monotone interpolation**: on any real Hilbert space $H$, there exists a
maximally monotone operator $A : H \to \mathcal{P}(H)$ with $a \in A(x)$ and $a' \in A(x')$ if and
only if $\langle x - x', a - a' \rangle \ge 0$. -/
theorem exists_isMaximalMonotone_mem_pair [CompleteSpace H] {x x' a a' : H} :
    0 ≤ ⟪x - x', a - a'⟫_ℝ ↔ ∃ A : H → Set H, IsMaximalMonotone A ∧ a ∈ A x ∧ a' ∈ A x' := by
  constructor
  · intro h
    obtain ⟨A₀, hA₀, h0, hdiff⟩ := exists_isMaximalMonotone_zero_mem_and_mem.mp h
    refine ⟨fun y ↦ (fun u ↦ u + a') '' A₀ (y - x'), isMaximalMonotone_shift hA₀ x' a', ?_, ?_⟩
    · exact ⟨a - a', hdiff, sub_add_cancel a a'⟩
    · refine ⟨0, ?_, zero_add a'⟩
      simpa only [sub_self] using h0
  · rintro ⟨A, hA, ha, ha'⟩
    exact hA.isSetMonotone ha ha'

/-- **Two-point inverse-cocoercive interpolation (anchored at `0`)**: on any real inner product
space $H$ and for any $\beta > 0$, there exists a $\beta$-inverse-cocoercive operator $C : H \to H$
with $C(0) = 0$ and $C(y) = u$ if and only if $\|u\|^2 \le \beta \langle u, y \rangle$. -/
theorem exists_isInvCocoercive_zero_and_apply {β : ℝ} (hβ : 0 < β) {y u : H} :
    ‖u‖ ^ 2 ≤ β * ⟪u, y⟫_ℝ ↔ ∃ C : H → H, IsInvCocoercive β C ∧ C 0 = 0 ∧ C y = u := by
  constructor
  · intro huy
    by_cases hu : u = 0
    · subst hu
      exact ⟨fun _ ↦ 0, isInvCocoercive_const β 0, rfl, rfl⟩
    · -- Step 1: Set z = (2 / β) • u - y and bound ‖z‖² ≤ ‖y‖² from ‖u‖² ≤ β ⟪u, y⟫.
      have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
      have hy_ne : y ≠ 0 := by
        intro hy0
        subst hy0
        rw [inner_zero_right, mul_zero] at huy
        linarith
      have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy_ne)
      let z : H := (2 / β) • u - y
      have hz_le : ‖z‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        dsimp only [z]
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_two hβ.le),
          mul_pow, real_inner_smul_left]
        have hβne : β ≠ 0 := hβ.ne'
        have hexp : (2 / β) ^ 2 * ‖u‖ ^ 2 - 2 * (2 / β * ⟪u, y⟫_ℝ) =
            (4 / β ^ 2) * (‖u‖ ^ 2 - β * ⟪u, y⟫_ℝ) := by
          field_simp
          ring
        have hnonpos : (4 / β ^ 2) * (‖u‖ ^ 2 - β * ⟪u, y⟫_ℝ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by norm_num) (sq_nonneg β))
            (sub_nonpos.mpr huy)
        linarith
      -- Step 2: Build the contractive rank-one operator N and C = (β / 2) • (I + N).
      let N : H →L[ℝ] H := (‖y‖ ^ 2)⁻¹ • (innerSL ℝ y).smulRight z
      have hN_apply : ∀ v : H, N v = (⟪y, v⟫_ℝ / ‖y‖ ^ 2) • z := fun v ↦ by
        simp [N, div_eq_inv_mul, mul_smul]
      have hN_le : ∀ v : H, ‖N v‖ ^ 2 ≤ ‖v‖ ^ 2 := fun v ↦ by
        rw [hN_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
        have hcs : ⟪y, v⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 * ‖v‖ ^ 2 := by
          have h1 : |⟪y, v⟫_ℝ| ≤ ‖y‖ * ‖v‖ := abs_real_inner_le_norm y v
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rwa [sq_abs, mul_pow] at h2
        have hden : 0 < (‖y‖ ^ 2) ^ 2 := sq_pos_of_pos hy_pos
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        have h1 : ⟪y, v⟫_ℝ ^ 2 * ‖z‖ ^ 2 ≤ (‖y‖ ^ 2 * ‖v‖ ^ 2) * ‖y‖ ^ 2 :=
          mul_le_mul hcs hz_le (sq_nonneg _) (mul_nonneg hy_pos.le (sq_nonneg _))
        linarith
      -- Step 3: Verify β-inverse-cocoercivity and C y = u.
      let C : H →L[ℝ] H := (β / 2) • (ContinuousLinearMap.id ℝ H + N)
      have hC_inv : IsInvCocoercive β C := by
        intro v₁ v₂
        set v : H := v₁ - v₂
        have hCv : C v₁ - C v₂ = (β / 2) • (v + N v) := by
          rw [← map_sub]
          simp [C, v]
        rw [hCv, norm_smul, Real.norm_of_nonneg (div_nonneg hβ.le zero_le_two), mul_pow,
          real_inner_smul_left, norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq,
          real_inner_comm (N v) v]
        nlinarith [hN_le v]
      have hCy : C y = u := by
        have hNy : N y = z := by
          rw [hN_apply, real_inner_self_eq_norm_sq, div_self hy_pos.ne', one_smul]
        have hC_eval : C y = (β / 2) • (y + N y) := rfl
        rw [hC_eval, hNy]
        dsimp only [z]
        rw [add_sub_cancel, smul_smul]
        have hβne : β ≠ 0 := hβ.ne'
        have h1 : β / 2 * (2 / β) = 1 := by field_simp
        rw [h1, one_smul]
      exact ⟨C, hC_inv, map_zero C, hCy⟩
  · rintro ⟨C, hC, h0, hy⟩
    have h := hC y 0
    simpa only [hy, h0, sub_zero] using h

/-- **Two-point cocoercive interpolation (anchored at `0`)**: on any real inner product space $H$
and for any $\beta > 0$, there exists a $\beta^{-1}$-cocoercive operator $C : H \to H$ with
$C(0) = 0$ and $C(y) = u$ if and only if $\|u\|^2 \le \beta \langle u, y \rangle$. -/
theorem exists_isCocoercive_zero_and_apply {β : ℝ} (hβ : 0 < β) {y u : H} :
    ‖u‖ ^ 2 ≤ β * ⟪u, y⟫_ℝ ↔ ∃ C : H → H, IsCocoercive β⁻¹ C ∧ C 0 = 0 ∧ C y = u := by
  rw [exists_isInvCocoercive_zero_and_apply hβ]
  exact exists_congr fun C ↦ and_congr_left' (isInvCocoercive_iff_isCocoercive_inv hβ)

/-- **Two-point inverse-cocoercive interpolation**: on any real inner product space $H$ and for any
$\beta > 0$, there exists a $\beta$-inverse-cocoercive operator $C : H \to H$ with $C(y) = u$ and
$C(y') = u'$ if and only if $\|u - u'\|^2 \le \beta \langle u - u', y - y' \rangle$. -/
theorem exists_isInvCocoercive_apply_pair {β : ℝ} (hβ : 0 < β) {y y' u u' : H} :
    ‖u - u'‖ ^ 2 ≤ β * ⟪u - u', y - y'⟫_ℝ ↔
      ∃ C : H → H, IsInvCocoercive β C ∧ C y = u ∧ C y' = u' := by
  constructor
  · intro h
    obtain ⟨C₀, hC₀, h0, hdiff⟩ := (exists_isInvCocoercive_zero_and_apply hβ).mp h
    refine ⟨fun v ↦ C₀ (v - y') + u', fun v₁ v₂ ↦ ?_, ?_, ?_⟩
    · have h1 : (C₀ (v₁ - y') + u') - (C₀ (v₂ - y') + u') = C₀ (v₁ - y') - C₀ (v₂ - y') := by abel
      have h2 : v₁ - v₂ = (v₁ - y') - (v₂ - y') := by abel
      rw [h1, h2]
      exact hC₀ (v₁ - y') (v₂ - y')
    · dsimp only
      rw [hdiff, sub_add_cancel]
    · dsimp only
      rw [sub_self, h0, zero_add]
  · rintro ⟨C, hC, hy, hy'⟩
    simpa only [hy, hy'] using hC y y'

end TwoPointInterpolation

/-! ### Real Hilbert-Space Gram-Matrix Realizability -/

section GramRealizability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Gram matrix `(Matrix.of fun i j ↦ ⟪v i, v j⟫_ℝ)` of any finite family `v : Fin d → H` in a
real inner product space is positive semidefinite. -/
theorem posSemidef_gram {d : ℕ} (v : Fin d → H) :
    (Matrix.of fun i j : Fin d ↦ ⟪v i, v j⟫_ℝ).PosSemidef :=
  Matrix.posSemidef_gram ℝ v

/-- Whenever $d \le \mathrm{rank}_{\mathbb{R}}(H)$ (covering both finite- and infinite-dimensional
real inner product spaces), there exists an orthonormal family `e : Fin d → H` of length $d$. -/
theorem exists_orthonormal_of_le_rank {d : ℕ} (hdim : (d : Cardinal) ≤ Module.rank ℝ H) :
    ∃ e : Fin d → H, Orthonormal ℝ e := by
  obtain ⟨v, hv⟩ := Module.le_rank_iff.mp hdim
  exact ⟨InnerProductSpace.gramSchmidtNormed ℝ v,
    InnerProductSpace.gramSchmidtNormed_orthonormal hv⟩

/-- **Real Hilbert-space Gram-matrix realizability**: whenever
$d \le \mathrm{rank}_{\mathbb{R}}(H)$, a $d \times d$ real matrix $G$ is positive semidefinite if
and only if it is the Gram matrix $G_{ij} = \langle v_i, v_j \rangle$ of some family
`v : Fin d → H`. -/
theorem posSemidef_iff_exists_gram {d : ℕ} (hdim : (d : Cardinal) ≤ Module.rank ℝ H)
    {G : Matrix (Fin d) (Fin d) ℝ} :
    G.PosSemidef ↔ ∃ v : Fin d → H, ∀ i j : Fin d, G i j = ⟪v i, v j⟫_ℝ := by
  constructor
  · intro hG
    obtain ⟨e, he⟩ := exists_orthonormal_of_le_rank (H := H) hdim
    let R : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt G
    have hR_herm : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg G)).isHermitian
    have hRR : R * R = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
    have hR_symm : ∀ a b : Fin d, R a b = R b a := fun a b ↦ by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hR_herm b) a
    refine ⟨fun i ↦ ∑ k : Fin d, R i k • e k, fun i j ↦ ?_⟩
    rw [sum_inner]
    have hrow : ∀ k : Fin d, ⟪R i k • e k, ∑ l : Fin d, R j l • e l⟫_ℝ = R i k * R k j := by
      intro k
      rw [inner_sum, Finset.sum_eq_single k]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he.1 k,
          one_pow, mul_one, hR_symm j k]
      · intro l _ hlk
        rw [real_inner_smul_left, real_inner_smul_right, he.2 hlk.symm, mul_zero, mul_zero]
      · intro hk
        exact False.elim (hk (Finset.mem_univ k))
    simp_rw [hrow]
    have hmul := congrFun (congrFun hRR i) j
    simpa only [Matrix.mul_apply] using hmul.symm
  · rintro ⟨v, hv⟩
    have heq : G = Matrix.of fun i j : Fin d ↦ ⟪v i, v j⟫_ℝ := Matrix.ext fun i j ↦ hv i j
    rw [heq]
    exact posSemidef_gram v

end GramRealizability

end MonotoneOperator

/-! ### Block PSD Schur Complement, Zero-Corner Vanishing, and Low-Rank Factorization -/

namespace Matrix

section SchurAndLowRank

/-- **PSD block Schur complement**: for a real matrix $A$ and a positive definite real
matrix $D$, the block matrix $\begin{pmatrix} A & B \\ B^\top & D \end{pmatrix}$ is
positive semidefinite if and only if the Schur complement $A - B D^{-1} B^\top$ is positive
semidefinite. -/
theorem posSemidef_fromBlocks_iff_schur_of_posDef {m n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosSemidef ↔ (A - B * D⁻¹ * Bᵀ).PosSemidef := by
  let _ : Invertible D := hD.isUnit.invertible
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.fromBlocks₂₂ A B hD

private lemma eq_zero_of_forall_two_mul_add_nonneg {b c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ 2 * t * b + c) : b = 0 := by
  by_contra hb
  have hlt := h (-(|c| + 1) / (2 * b))
  have hcancel : 2 * (-(|c| + 1) / (2 * b)) * b = -(|c| + 1) := by
    field_simp [hb]
  rw [hcancel] at hlt
  linarith [le_abs_self c]

/-- **Zero-corner vanishing for PSD block matrices**: if
$\begin{pmatrix} 0 & B \\ B^\top & D \end{pmatrix} \succeq 0$, then $B = 0$. -/
theorem eq_zero_of_posSemidef_fromBlocks_zero {m n : Type*} [Finite m] [Finite n]
    {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (h : (Matrix.fromBlocks (0 : Matrix m m ℝ) B Bᵀ D).PosSemidef) : B = 0 := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  ext i j
  let u : m → ℝ := Pi.single i 1
  let v : n → ℝ := Pi.single j 1
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * B i j + D j j := fun t ↦ by
    have hnn := h.dotProduct_mulVec_nonneg (Sum.elim (t • u) v)
    rw [star_trivial, Matrix.fromBlocks_mulVec] at hnn
    have hsum_dot :
        (Sum.elim (t • u) v) ⬝ᵥ
          Sum.elim ((0 : Matrix m m ℝ) *ᵥ (Sum.elim (t • u) v ∘ Sum.inl) +
              B *ᵥ (Sum.elim (t • u) v ∘ Sum.inr))
            (Bᵀ *ᵥ (Sum.elim (t • u) v ∘ Sum.inl) + D *ᵥ (Sum.elim (t • u) v ∘ Sum.inr)) =
          (t • u) ⬝ᵥ (B *ᵥ v) + v ⬝ᵥ (Bᵀ *ᵥ (t • u) + D *ᵥ v) := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hsum_dot] at hnn
    have htu : t • u = Pi.single i t := by
      ext k
      simp [u, Pi.single_apply]
    have h1 : (t • u) ⬝ᵥ (B *ᵥ v) = t * B i j := by
      rw [htu, single_dotProduct, Matrix.mulVec_single_one]
      rfl
    have h2 : v ⬝ᵥ (Bᵀ *ᵥ (t • u) + D *ᵥ v) = t * B i j + D j j := by
      rw [dotProduct_add, htu, single_dotProduct, single_dotProduct,
        one_mul, one_mul, Matrix.mulVec_single, Matrix.mulVec_single_one]
      simp [mul_comm]
    rw [h1, h2] at hnn
    linarith
  exact eq_zero_of_forall_two_mul_add_nonneg hquad

/-- Kernel equality $\ker(M^\top) = \ker(M M^\top)$ for any real matrix `M : Matrix m k ℝ`. -/
theorem ker_transpose_eq_ker_mul_transpose {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] (M : Matrix m k ℝ) :
    LinearMap.ker Mᵀ.toLin' = LinearMap.ker (M * Mᵀ).toLin' := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.toLin'_apply]
  constructor
  · intro hx
    rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  · intro hx
    have hdot : (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) = 0 := by
      calc (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x)
          = x ⬝ᵥ (M *ᵥ (Mᵀ *ᵥ x)) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
        _ = x ⬝ᵥ ((M * Mᵀ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hx, dotProduct_zero]
    ext j
    have hsum : ∑ i : k, (Mᵀ *ᵥ x) i ^ 2 = 0 := by
      simpa only [dotProduct, sq] using hdot
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum
    exact sq_eq_zero_iff.mp (hsum j (Finset.mem_univ j))

/-- **Low-rank PSD factorization under a null vector**: if $S \in \mathbb{R}^{n \times n}$ is
positive semidefinite and $S w = 0$ for some nonzero $w \in \mathbb{R}^n$, then there exists
$P \in \mathbb{R}^{n \times (n - 1)}$ such that $P P^\top = S$, $P^\top w = 0$, and
$\ker(P^\top) = \ker(S)$. -/
theorem exists_mul_transpose_eq_of_posSemidef_of_mulVec_zero {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {w : Fin n → ℝ} (hw : w ≠ 0)
    (hSw : S *ᵥ w = 0) :
    ∃ P : Matrix (Fin n) (Fin (n - 1)) ℝ,
      P * Pᵀ = S ∧ Pᵀ *ᵥ w = 0 ∧ LinearMap.ker Pᵀ.toLin' = LinearMap.ker S.toLin' := by
  cases n with
  | zero =>
    exact False.elim (hw (Subsingleton.elim w 0))
  | succ m =>
    -- Step 1: Orthogonal eigendecomposition of S with nonnegative eigenvalues.
    have hS_herm : S.IsHermitian := hS.isHermitian
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := hS_herm.eigenvectorUnitary
    let lam : Fin (m + 1) → ℝ := hS_herm.eigenvalues
    have hlam_nn : ∀ i, 0 ≤ lam i := hS.eigenvalues_nonneg
    have hspec : S = U * Matrix.diagonal lam * Uᵀ := by
      have h := hS_herm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      simpa [U, lam, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using h
    have hU_orth : Uᵀ * U = 1 := by
      have h := Unitary.coe_star_mul_self hS_herm.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hU_orth' : U * Uᵀ = 1 := by
      have h := Unitary.coe_mul_star_self hS_herm.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    -- Step 2: Locate an index k₀ with zero eigenvalue from the nonzero null vector w.
    let y : Fin (m + 1) → ℝ := Uᵀ *ᵥ w
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hw
      calc w = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
        _ = (U * Uᵀ) *ᵥ w := by rw [hU_orth']
        _ = U *ᵥ y := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hy0, Matrix.mulVec_zero]
    have hdiag_y : Matrix.diagonal lam *ᵥ y = 0 := by
      calc Matrix.diagonal lam *ᵥ y
          = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ (Matrix.diagonal lam *ᵥ (Uᵀ *ᵥ w)) := by
              rw [Matrix.one_mulVec]
        _ = (Uᵀ * U) *ᵥ (Matrix.diagonal lam *ᵥ (Uᵀ *ᵥ w)) := by rw [hU_orth]
        _ = Uᵀ *ᵥ ((U * Matrix.diagonal lam * Uᵀ) *ᵥ w) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Uᵀ *ᵥ (S *ᵥ w) := by rw [← hspec]
        _ = 0 := by rw [hSw, Matrix.mulVec_zero]
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (m + 1), y k₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hy_ne (funext hall)
    have hlam_k₀ : lam k₀ = 0 := by
      have h0 := congrFun hdiag_y k₀
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at h0
      exact h0.resolve_right hk₀
    -- Step 3: Drop column k₀ from U * diag(√lam) to form the m-column factor P.
    let P : Matrix (Fin (m + 1)) (Fin m) ℝ :=
      Matrix.of fun i j ↦ U i (k₀.succAbove j) * Real.sqrt (lam (k₀.succAbove j))
    have hPP : P * Pᵀ = S := by
      rw [hspec]
      ext i l
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, P,
        Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsum_split := Fin.sum_univ_succAbove
        (fun k : Fin (m + 1) ↦ U i k * lam k * U l k) k₀
      rw [hsum_split, hlam_k₀, mul_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq : Real.sqrt (lam (k₀.succAbove j)) * Real.sqrt (lam (k₀.succAbove j)) =
          lam (k₀.succAbove j) := Real.mul_self_sqrt (hlam_nn _)
      calc U i (k₀.succAbove j) * Real.sqrt (lam (k₀.succAbove j)) *
            (U l (k₀.succAbove j) * Real.sqrt (lam (k₀.succAbove j)))
          = U i (k₀.succAbove j) *
              (Real.sqrt (lam (k₀.succAbove j)) * Real.sqrt (lam (k₀.succAbove j))) *
              U l (k₀.succAbove j) := by ring
        _ = U i (k₀.succAbove j) * lam (k₀.succAbove j) * U l (k₀.succAbove j) := by rw [hsq]
    have hker : LinearMap.ker Pᵀ.toLin' = LinearMap.ker S.toLin' := by
      rw [ker_transpose_eq_ker_mul_transpose, hPP]
    have hPw : Pᵀ *ᵥ w = 0 := by
      have hw_ker : w ∈ LinearMap.ker S.toLin' := by
        simpa only [LinearMap.mem_ker, Matrix.toLin'_apply] using hSw
      rw [← hker, LinearMap.mem_ker, Matrix.toLin'_apply] at hw_ker
      exact hw_ker
    simpa only [Nat.add_sub_cancel] using ⟨P, hPP, hPw, hker⟩

end SchurAndLowRank

/-! ### Homogeneous Inequality SDP Slater Strong Duality -/

section HomogeneousSDPSlater

/-- **Homogeneous inequality SDP Slater strong duality**: let $A$ and $E_i$ ($i \in \iota$, finite)
be real symmetric $N \times N$ matrices, and suppose there exists a strictly feasible matrix
$G_0 \succ 0$ with $\mathrm{tr}(G_0 E_i) > 0$ for all $i \in \iota$. Then
$\mathrm{tr}(G A) \le 0$ for every $G \succeq 0$ satisfying $\mathrm{tr}(G E_i) \ge 0$ ($\forall i$)
if and only if there exist multipliers $\lambda_i \ge 0$ such that
$-(A + \sum_i \lambda_i E_i) \succeq 0$. -/
theorem forall_posSemidef_trace_nonpos_iff_exists_dual_of_slater {N : ℕ} {ι : Type*} [Fintype ι]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    {E : ι → Matrix (Fin N) (Fin N) ℝ} (hE : ∀ i, (E i).IsSymm)
    (hSlater : ∃ G₀ : Matrix (Fin N) (Fin N) ℝ, G₀.PosDef ∧ ∀ i, 0 < (G₀ * E i).trace) :
    (∀ G : Matrix (Fin N) (Fin N) ℝ, G.PosSemidef → (∀ i, 0 ≤ (G * E i).trace) →
        (G * A).trace ≤ 0) ↔
      ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ (-(A + ∑ i, lam i • E i)).PosSemidef := by
  constructor
  · intro hprimal
    -- Step 1: Cast the homogeneous SDP on the self-dual product cone K = S₊^N × ℝ₊^ι.
    let K : ProperCone ℝ (WithLp 2 (SymmFrobenius (Fin N) × EuclideanSpace ℝ ι)) :=
      (ProperCone.psdCone (Fin N)).prodLp (ProperCone.nonnegOrthant ι)
    let Es : ι → SymmFrobenius (Fin N) := fun i ↦ SymmFrobenius.ofIsSymm (E i) (hE i)
    let Φlin : WithLp 2 (SymmFrobenius (Fin N) × EuclideanSpace ℝ ι) →ₗ[ℝ]
        EuclideanSpace ℝ ι :=
      { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ (z.fst.toMatrix * E i).trace - z.snd.ofLp i
        map_add' := fun z₁ z₂ ↦ by
          ext i
          simp only [WithLp.add_fst, WithLp.add_snd, map_add, Matrix.add_mul, Matrix.trace_add,
            WithLp.ofLp_add, Pi.add_apply]
          ring
        map_smul' := fun r z ↦ by
          ext i
          simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul, Matrix.smul_mul, Matrix.trace_smul,
            smul_eq_mul, RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply]
          ring }
    let Φ : WithLp 2 (SymmFrobenius (Fin N) × EuclideanSpace ℝ ι) →L[ℝ] EuclideanSpace ℝ ι :=
      { toLinearMap := Φlin
        cont := LinearMap.continuous_of_finiteDimensional Φlin }
    have hΦ_apply : ∀ z i, (Φ z).ofLp i = (z.fst.toMatrix * E i).trace - z.snd.ofLp i :=
      fun _ _ ↦ rfl
    let c : WithLp 2 (SymmFrobenius (Fin N) × EuclideanSpace ℝ ι) :=
      WithLp.toLp 2 (-SymmFrobenius.ofIsSymm A hA, (0 : EuclideanSpace ℝ ι))
    -- Step 2: Verify primal Slater strict feasibility and nonnegativity of the optimal value.
    obtain ⟨G₀, hG₀_pd, hG₀_pos⟩ := hSlater
    let G₀s : SymmFrobenius (Fin N) :=
      SymmFrobenius.ofIsSymm G₀ (Matrix.isHermitian_iff_isSymm.mp hG₀_pd.isHermitian)
    let s₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ (G₀ * E i).trace
    have hSlaterK : K.HasPrimalSlater Φ 0 := by
      refine ⟨WithLp.toLp 2 (G₀s, s₀), ?_, ?_⟩
      · rw [ProperCone.mem_interior_prodLp_iff]
        refine ⟨?_, ?_⟩
        · rw [ProperCone.mem_interior_psdCone_iff]
          exact hG₀_pd
        · rw [ProperCone.mem_interior_nonnegOrthant_iff]
          exact hG₀_pos
      · ext i
        simp [hΦ_apply, G₀s, s₀]
    have hopt_nonneg : (0 : EReal) ≤ K.primalOptVal Φ 0 c := by
      rw [ProperCone.le_primalOptVal_iff]
      intro z hz
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      have hG_psd : z.fst.toMatrix.PosSemidef := hz.1.1
      have hGE : ∀ i, 0 ≤ (z.fst.toMatrix * E i).trace := fun i ↦ by
        have h0 : (z.fst.toMatrix * E i).trace - z.snd.ofLp i = 0 := by
          simpa only [hΦ_apply, WithLp.ofLp_zero, Pi.zero_apply] using
            congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) hz.2
        have hs : 0 ≤ z.snd.ofLp i := hz.1.2 i
        linarith
      have hGA : (z.fst.toMatrix * A).trace ≤ 0 := hprimal z.fst.toMatrix hG_psd hGE
      have hinner : inner ℝ c z = -(z.fst.toMatrix * A).trace := by
        rw [WithLp.prod_inner_apply]
        simp only [c, inner_zero_left, add_zero, inner_neg_left,
          SymmFrobenius.inner_eq_trace_mul, SymmFrobenius.toMatrix_ofIsSymm,
          Matrix.trace_mul_comm A]
        rfl
      rw [hinner]
      linarith
    -- Step 3: Invoke conic Slater strong duality and compute the adjoint Φ*.
    have hfin : ⊥ < K.primalOptVal Φ 0 c := (EReal.bot_lt_coe 0).trans_le hopt_nonneg
    obtain ⟨y, hyOpt, -⟩ := hSlaterK.exists_isDualOptimal_of_bot_lt_primalOptVal hfin
    have hK_selfDual : ProperCone.innerDual (K : Set _) = K := by
      rw [ProperCone.innerDual_prodLp, ProperCone.innerDual_psdCone,
        (ProperCone.isSelfDual_nonnegOrthant ι).innerDual_eq]
    have hdual_mem : c - Φ.adjoint y ∈ K := by
      have hfeas := hyOpt.1
      rw [ProperCone.mem_dualFeasible_iff, hK_selfDual] at hfeas
      exact hfeas
    have hadj_fst : (Φ.adjoint y).fst = ∑ i : ι, y.ofLp i • Es i := by
      apply ext_inner_left ℝ
      intro X
      have h1 : inner ℝ X (Φ.adjoint y).fst =
          inner ℝ (WithLp.toLp 2 (X, (0 : EuclideanSpace ℝ ι))) (Φ.adjoint y) := by
        rw [WithLp.prod_inner_apply]
        simp
      rw [h1, ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, RCLike.conj_to_real, hΦ_apply, WithLp.toLp_fst, WithLp.toLp_snd,
        WithLp.ofLp_zero, Pi.zero_apply, sub_zero, inner_smul_right,
        SymmFrobenius.inner_eq_trace_mul, SymmFrobenius.toMatrix_ofIsSymm, mul_comm]
    have hadj_snd : (Φ.adjoint y).snd = -y := by
      apply ext_inner_left ℝ
      intro s
      have h1 : inner ℝ s (Φ.adjoint y).snd =
          inner ℝ (WithLp.toLp 2 ((0 : SymmFrobenius (Fin N)), s)) (Φ.adjoint y) := by
        rw [WithLp.prod_inner_apply]
        simp
      rw [h1, ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, inner_neg_right,
        PiLp.inner_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [hΦ_apply, RCLike.inner_apply]
    -- Step 4: Extract nonnegative dual multipliers lam i = y i and PSD slack.
    have hy_nonneg : ∀ i : ι, 0 ≤ y.ofLp i := by
      have hsnd : (c - Φ.adjoint y).snd ∈ ProperCone.nonnegOrthant ι := hdual_mem.2
      intro i
      have hi := hsnd i
      simpa only [WithLp.sub_snd, c, WithLp.toLp_snd, hadj_snd, zero_sub, neg_neg] using hi
    have hpsd : (-(A + ∑ i : ι, y.ofLp i • E i)).PosSemidef := by
      have hfst : (c - Φ.adjoint y).fst.toMatrix.PosSemidef := hdual_mem.1
      have hmat : (c - Φ.adjoint y).fst.toMatrix = -(A + ∑ i : ι, y.ofLp i • E i) := by
        rw [WithLp.sub_fst, map_sub, hadj_fst, map_sum]
        simp only [c, WithLp.toLp_fst, map_neg, map_smul, SymmFrobenius.toMatrix_ofIsSymm, Es]
        abel
      rwa [hmat] at hfst
    exact ⟨fun i ↦ y.ofLp i, hy_nonneg, hpsd⟩
  · rintro ⟨lam, hlam, hpsd⟩ G hG hGE
    have htr_nn : 0 ≤ (G * (-(A + ∑ i, lam i • E i))).trace := hG.trace_mul_nonneg hpsd
    rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_add, Matrix.trace_add, Matrix.mul_sum,
      Matrix.trace_sum] at htr_nn
    have hsum_nn : 0 ≤ ∑ i : ι, (G * (lam i • E i)).trace :=
      Finset.sum_nonneg fun i _ ↦ by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        exact mul_nonneg (hlam i) (hGE i)
    linarith

end HomogeneousSDPSlater

end Matrix

/-! ### Nontrivial Positive and Hypothesis-Sharpness Witnesses -/

section PaperLibWitnesses

open MonotoneOperator

namespace PaperLib.MonotoneOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Non-degenerate sharpness witness for `MonotoneOperator.exists_isInvCocoercive_zero_and_apply`:
on any nontrivial real inner product space $H$ and for any $\beta > 0$, there exist $y, u \in H$
with $y \neq 0$ (explicitly $u = 2\beta y$) satisfying $\beta \langle u, y \rangle < \|u\|^2$ such
that no $\beta$-inverse-cocoercive interpolant satisfies $C(0) = 0$ and $C(y) = u$. -/
theorem exists_ne_zero_not_isInvCocoercive_pair [Nontrivial H] {β : ℝ} (hβ : 0 < β) :
    ∃ y u : H, y ≠ 0 ∧ β * ⟪u, y⟫_ℝ < ‖u‖ ^ 2 ∧
      ¬ ∃ C : H → H, IsInvCocoercive β C ∧ C 0 = 0 ∧ C y = u := by
  obtain ⟨y, hy⟩ := exists_ne (0 : H)
  have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  let u : H := (2 * β) • y
  have hviol : β * ⟪u, y⟫_ℝ < ‖u‖ ^ 2 := by
    dsimp only [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (mul_nonneg zero_le_two hβ.le), mul_pow]
    nlinarith [sq_pos_of_pos hβ]
  exact ⟨y, u, hy, hviol, mt (exists_isInvCocoercive_zero_and_apply hβ).mpr (not_le_of_gt hviol)⟩

/-- Non-degenerate sharpness witness at $\beta = 0$: on any real inner product space $H$, no
$0$-inverse-cocoercive map satisfies $C(0) = 0$ and $C(y) = y$ for any $y \neq 0$. -/
theorem forall_ne_zero_not_isInvCocoercive_zero_self {y : H} (hy : y ≠ 0) :
    ¬ ∃ C : H → H, IsInvCocoercive 0 C ∧ C 0 = 0 ∧ C y = y := by
  rintro ⟨C, hC, h0, hyC⟩
  exact hy (hyC.symm.trans ((isInvCocoercive_zero_iff.mp hC y 0).trans h0))

end PaperLib.MonotoneOperator

end PaperLibWitnesses

namespace MonotoneOperator

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]

/-- Sharpness witness for `exists_isMaximalMonotone_zero_mem_and_mem`: on any nontrivial real
Hilbert space $H$, a pair `(x, -x)` with `x ≠ 0` has strictly negative inner product and cannot be
interpolated by any maximally monotone operator anchored at `(0, 0)`. -/
theorem exists_neg_inner_not_isMaximalMonotone_pair [CompleteSpace H] :
    ∃ x a : H, ⟪x, a⟫_ℝ < 0 ∧
      ¬ ∃ A : H → Set H, IsMaximalMonotone A ∧ (0 : H) ∈ A 0 ∧ a ∈ A x := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hneg : ⟪x, -x⟫_ℝ < 0 := by
    rw [inner_neg_right, real_inner_self_eq_norm_sq]
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hx)]
  exact ⟨x, -x, hneg, mt exists_isMaximalMonotone_zero_mem_and_mem.mpr (not_le_of_gt hneg)⟩

/-- Sharpness witness for `exists_isInvCocoercive_zero_and_apply`: on any nontrivial real inner
product space $H$ and for any $\beta > 0$, choosing $u = 2 \beta y$ with $y \neq 0$ violates
$\|u\|^2 \le \beta \langle u, y \rangle$ and admits no $\beta$-inverse-cocoercive interpolant with
$C(0) = 0$ and $C(y) = u$. -/
theorem exists_not_isInvCocoercive_pair {β : ℝ} (hβ : 0 < β) :
    ∃ y u : H, β * ⟪u, y⟫_ℝ < ‖u‖ ^ 2 ∧
      ¬ ∃ C : H → H, IsInvCocoercive β C ∧ C 0 = 0 ∧ C y = u := by
  obtain ⟨y, u, -, hviol, hnot⟩ :=
    PaperLib.MonotoneOperator.exists_ne_zero_not_isInvCocoercive_pair (H := H) hβ
  exact ⟨y, u, hviol, hnot⟩

/-- Sharpness witness at $\beta = 0$: on any nontrivial real inner product space $H$, a
$0$-inverse-cocoercive map cannot take two distinct values, whereas the zero constant map is
$0$-inverse-cocoercive. -/
theorem exists_isInvCocoercive_zero_not_nonconst :
    IsInvCocoercive 0 (fun _ : H ↦ (0 : H)) ∧
      ∃ y u : H, u ≠ 0 ∧ ¬ ∃ C : H → H, IsInvCocoercive 0 C ∧ C 0 = 0 ∧ C y = u := by
  obtain ⟨y, hy⟩ := exists_ne (0 : H)
  exact ⟨isInvCocoercive_const 0 0, y, y, hy,
    PaperLib.MonotoneOperator.forall_ne_zero_not_isInvCocoercive_zero_self hy⟩

end Witnesses

end MonotoneOperator

namespace Matrix

/-- **Non-Slater $2 \times 2$ SDP duality failure witness**: with
$A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and
$E_0 = \begin{pmatrix} -1 & 0 \\ 0 & 0 \end{pmatrix}$, every $G \succeq 0$ with
$\mathrm{tr}(G E_0) \ge 0$ satisfies $G_{00} = 0$, hence $G_{01} = G_{10} = 0$ and
$\mathrm{tr}(G A) = 0 \le 0$; yet no $\lambda \ge 0$ makes $-(A + \lambda E_0) \succeq 0$. This
shows the strict feasibility (Slater) hypothesis in
`Matrix.forall_posSemidef_trace_nonpos_iff_exists_dual_of_slater` cannot be dropped. -/
theorem exists_nonSlater_sdp_duality_failure :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (E : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ),
      A.IsSymm ∧ (∀ i, (E i).IsSymm) ∧
      (¬ ∃ G₀ : Matrix (Fin 2) (Fin 2) ℝ, G₀.PosDef ∧ ∀ i, 0 < (G₀ * E i).trace) ∧
      (∀ G : Matrix (Fin 2) (Fin 2) ℝ, G.PosSemidef → (∀ i, 0 ≤ (G * E i).trace) →
        (G * A).trace ≤ 0) ∧
      ¬ ∃ lam : Fin 1 → ℝ, (∀ i, 0 ≤ lam i) ∧ (-(A + ∑ i, lam i • E i)).PosSemidef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let E0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else 0
  let E : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ E0
  have hA : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hE : ∀ i, (E i).IsSymm := fun _ ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, E0]
  have htrE : ∀ G : Matrix (Fin 2) (Fin 2) ℝ, (G * E0).trace = -G 0 0 := fun G ↦ by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, E0]
  have htrA : ∀ G : Matrix (Fin 2) (Fin 2) ℝ, (G * A).trace = G 0 1 + G 1 0 := fun G ↦ by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, A]
  have hnoSlater : ¬ ∃ G₀ : Matrix (Fin 2) (Fin 2) ℝ, G₀.PosDef ∧ ∀ i, 0 < (G₀ * E i).trace := by
    rintro ⟨G₀, hpd, hpos⟩
    have h0 := hpos 0
    simp only [E, htrE] at h0
    have hdiag : 0 < G₀ 0 0 := hpd.diag_pos
    linarith
  have hprimal : ∀ G : Matrix (Fin 2) (Fin 2) ℝ, G.PosSemidef → (∀ i, 0 ≤ (G * E i).trace) →
      (G * A).trace ≤ 0 := by
    intro G hG hGE
    have h0 := hGE 0
    simp only [E, htrE] at h0
    have hG00_nn : 0 ≤ G 0 0 := hG.diag_nonneg
    have hG00 : G 0 0 = 0 := le_antisymm (by linarith) hG00_nn
    have hGsymm : G 1 0 = G 0 1 := by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using
        congrFun (congrFun hG.isHermitian (0 : Fin 2)) (1 : Fin 2)
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * G 0 1 + G 1 1 := fun t ↦ by
      have hnn := hG.dotProduct_mulVec_nonneg ![t, 1]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, hG00, hGsymm] at hnn
      linarith
    have hG01 : G 0 1 = 0 := eq_zero_of_forall_two_mul_add_nonneg hquad
    rw [htrA, hGsymm, hG01, add_zero]
  have hnoDual :
      ¬ ∃ lam : Fin 1 → ℝ, (∀ i, 0 ≤ lam i) ∧ (-(A + ∑ i, lam i • E i)).PosSemidef := by
    rintro ⟨lam, -, hpsd⟩
    have hquad_t : ∀ t : ℝ, 0 ≤ lam 0 - 2 * t := fun t ↦ by
      have hnn := hpsd.dotProduct_mulVec_nonneg ![1, t]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_one,
        Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, A, E, E0, Matrix.of_apply] at hnn
      norm_num at hnn
      linarith
    linarith [hquad_t (lam 0 / 2 + 1)]
  exact ⟨A, E, hA, hE, hnoSlater, hprimal, hnoDual⟩

end Matrix
