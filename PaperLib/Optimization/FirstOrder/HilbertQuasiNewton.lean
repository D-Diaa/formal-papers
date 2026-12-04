/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import PaperLib.Optimization.FirstOrder.SemismoothProjection
public import PaperLib.Optimization.FirstOrder.SubspaceGradientDescent

/-!
# Hilbert-Space DFP and BFGS Quasi-Newton Operator Updates and Hybrid Resolvent Kernels

Infinite-dimensional operator theory for Davidon–Fletcher–Powell (DFP) and
Broyden–Fletcher–Goldfarb–Shanno (BFGS) inverse-Hessian / resolvent updates on arbitrary real
inner product spaces and Hilbert spaces `H` (without finite-dimensionality assumptions), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Rank-one adjoint & self-adjoint Cauchy–Schwarz**:
  `Optimization.adjoint_rankOneCLM`, `Optimization.isSelfAdjoint_rankOneCLM`,
  `Optimization.sq_inner_map_le_of_nonneg`, `Optimization.inner_sub_smul_map_eq`.
- **Hilbert-space DFP update**: `Optimization.dfpOpUpdate`, symmetry preservation
  (`Optimization.inner_dfpOpUpdate_comm`, `Optimization.isSelfAdjoint_dfpOpUpdate`), secant
  equation (`Optimization.dfpOpUpdate_secant`), hereditary `IsSPD`
  (`Optimization.isSPD_dfpOpUpdate`), and hereditary uniform coercivity
  (`Optimization.coercive_dfpOpUpdate`).
- **Hilbert-space BFGS update**: `Optimization.bfgsOpUpdate` in symmetric factored form,
  rank-two expansion matching the additive BFGS formula
  (`Optimization.bfgsOpUpdate_eq_add_rankTwo`), symmetry preservation, secant equation
  (`Optimization.bfgsOpUpdate_secant`), hereditary `IsSPD` (`Optimization.isSPD_bfgsOpUpdate`),
  and hereditary uniform coercivity (`Optimization.coercive_bfgsOpUpdate`).
- **Hybrid singular + low-rank resolvent kernels**: `Optimization.hybridRankOp`, rank augmentation,
  exponential damping (`Optimization.dampHybridLeftFactors`), positive-multiplier scaling, and
  rank-2 / rank-3 step representations of DFP/BFGS updates
  (`Optimization.dfpOpUpdate_eq_hybridRankOp_add`, `Optimization.bfgsOpUpdate_eq_hybridRankOp_add`).
- **Infinite-dimensional $\ell^2(\mathbb{N})$ witnesses and curvature-condition sharpness**:
  positive witness (`Optimization.exists_l2_infiniteDimensional_dfp_bfgs_witness`) and explicit
  negative counterexamples when `⟪y, s⟫_ℝ ≤ 0` (`Optimization.exists_l2_neg_curvature_not_isSPD`,
  `Optimization.exists_l2_zero_curvature_secant_fails`).

## Main definitions

- `Optimization.dfpOpUpdate`: DFP rank-two inverse-Hessian operator update.
- `Optimization.bfgsOpUpdate`: BFGS inverse-Hessian operator update in congruence-factored form.
- `Optimization.hybridRankOp`: hybrid singular + finite-rank resolvent kernel
  `R₀ + ∑ j, rankOneCLM (m j) (n j)`.
- `Optimization.dampHybridLeftFactors`: scalar damping of the left low-rank factors.

## Main results

- `Optimization.adjoint_rankOneCLM`, `Optimization.isSelfAdjoint_rankOneCLM`,
  `Optimization.sq_inner_map_le_of_nonneg`: rank-one adjoint identity and weighted Cauchy–Schwarz.
- `Optimization.inner_dfpOpUpdate_comm`, `Optimization.isSelfAdjoint_dfpOpUpdate`,
  `Optimization.dfpOpUpdate_secant`, `Optimization.isSPD_dfpOpUpdate`,
  `Optimization.coercive_dfpOpUpdate`: DFP symmetry, secant, hereditary SPD, and coercivity.
- `Optimization.bfgsOpUpdate_eq_add_rankTwo`, `Optimization.inner_bfgsOpUpdate_comm`,
  `Optimization.isSelfAdjoint_bfgsOpUpdate`, `Optimization.bfgsOpUpdate_secant`,
  `Optimization.isSPD_bfgsOpUpdate`, `Optimization.coercive_bfgsOpUpdate`: BFGS additive expansion,
  symmetry, secant, hereditary SPD, and coercivity.
- `Optimization.hybridRankOp_zero`, `Optimization.hybridRankOp_add_rankOne`,
  `Optimization.hybridRankOp_damp`, `Optimization.isSelfAdjoint_hybridRankOp_of_symm`,
  `Optimization.dfpOpUpdate_eq_hybridRankOp_add`,
  `Optimization.bfgsOpUpdate_eq_hybridRankOp_add`: hybrid resolvent algebra and quasi-Newton
  rank-augmentation identities.
- `Optimization.not_finiteDimensional_l2_nat`,
  `Optimization.exists_l2_infiniteDimensional_dfp_bfgs_witness`,
  `Optimization.exists_l2_neg_curvature_not_isSPD`,
  `Optimization.exists_l2_zero_curvature_secant_fails`: infinite-dimensional `ℓ²(ℕ)` verification
  and curvature-condition sharpness.

## References

- W. C. Davidon, *Variable metric method for minimization*, SIAM J. Optim. **1** (1991), no. 1,
  1–17 (reprint of ANL-5990 Rev., 1959).
- R. Fletcher and M. J. D. Powell, *A rapidly convergent descent method for minimization*, Comput.
  J. **6** (1963), no. 2, 163–168.
- C. G. Broyden, *The convergence of a class of double-rank minimization algorithms*, J. Inst.
  Math. Appl. **6** (1970), 76–90, 222–231.
- R. Fletcher, *A new approach to variable metric algorithms*, Comput. J. **13** (1970), no. 3,
  317–322.
- D. Goldfarb, *A family of variable-metric methods derived by variational means*, Math. Comp.
  **24** (1970), 23–26.
- D. F. Shanno, *Conditioning of quasi-Newton methods for function minimization*, Math. Comp.
  **24** (1970), 647–656.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, New York, 2006,
  Chapter 6.
-/

public section

open scoped InnerProductSpace

namespace Optimization

/-! ### Rank-One Adjoint and Symmetric Positive Semidefinite Cauchy–Schwarz -/

section RankOneAndCauchySchwarz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inner_symm_of_isSelfAdjoint [CompleteSpace H] {R : H →L[ℝ] H}
    (hR : IsSelfAdjoint R) (a b : H) : ⟪a, R b⟫_ℝ = ⟪R a, b⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hR.adjoint_eq]

private lemma norm_sq_le_two_mul_add_two_mul_smul (v y : H) (c : ℝ) :
    ‖v‖ ^ 2 ≤ 2 * ‖v - c • y‖ ^ 2 + 2 * c ^ 2 * ‖y‖ ^ 2 := by
  set z : H := v - c • y
  have htri : ‖v‖ ≤ ‖z‖ + |c| * ‖y‖ := by
    calc ‖v‖ = ‖z + c • y‖ := by simp [z]
      _ ≤ ‖z‖ + ‖c • y‖ := norm_add_le _ _
      _ = ‖z‖ + |c| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hsq := pow_le_pow_left₀ (norm_nonneg v) htri 2
  have h2 : (‖z‖ + |c| * ‖y‖) ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * (|c| * ‖y‖) ^ 2 := by
    nlinarith [sq_nonneg (‖z‖ - |c| * ‖y‖)]
  calc ‖v‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * (|c| * ‖y‖) ^ 2 := hsq.trans h2
    _ = 2 * ‖z‖ ^ 2 + 2 * c ^ 2 * ‖y‖ ^ 2 := by rw [mul_pow, sq_abs]; ring

/-- Symmetry identity for symmetric rank-one sums `⟪u, rankOneCLM x x v⟫_ℝ = ...`. -/
theorem inner_rankOneCLM_comm (x y u v : H) :
    ⟪u, rankOneCLM x y v⟫_ℝ = ⟪rankOneCLM y x u, v⟫_ℝ := by
  simp only [rankOneCLM_apply, real_inner_smul_right, real_inner_smul_left,
    real_inner_comm u x]
  ring

/-- On a real Hilbert space, the adjoint of `rankOneCLM x y` is `rankOneCLM y x`. -/
@[simp]
theorem adjoint_rankOneCLM [CompleteSpace H] (x y : H) :
    ContinuousLinearMap.adjoint (rankOneCLM x y) = rankOneCLM y x := by
  ext u
  refine ext_inner_right ℝ fun v ↦ ?_
  simp only [ContinuousLinearMap.adjoint_inner_left, rankOneCLM_apply,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm u x]
  ring

/-- For any `x : H` on a real Hilbert space, `rankOneCLM x x` is self-adjoint. -/
theorem isSelfAdjoint_rankOneCLM [CompleteSpace H] (x : H) :
    IsSelfAdjoint (rankOneCLM x x) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_rankOneCLM]

/-- Exact quadratic orthogonal projection decomposition for symmetric operators `R`: for any scalar
`c : ℝ`, `⟪v - c • y, R (v - c • y)⟫_ℝ` expands into a quadratic polynomial in `c`. -/
theorem inner_sub_smul_map_eq {R : H →L[ℝ] H} (hR : ∀ u v, ⟪u, R v⟫_ℝ = ⟪R u, v⟫_ℝ)
    (c : ℝ) (v y : H) :
    ⟪v - c • y, R (v - c • y)⟫_ℝ =
      ⟪v, R v⟫_ℝ - 2 * c * ⟪v, R y⟫_ℝ + c ^ 2 * ⟪y, R y⟫_ℝ := by
  have hy : ⟪y, R v⟫_ℝ = ⟪v, R y⟫_ℝ := by rw [hR y v, real_inner_comm]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hy]
  ring

/-- Abstract Cauchy–Schwarz inequality `⟪u, R v⟫_ℝ ^ 2 ≤ ⟪u, R u⟫_ℝ * ⟪v, R v⟫_ℝ` for any
symmetric positive semidefinite bounded linear operator `R : H →L[ℝ] H` on a real inner product
space. -/
theorem sq_inner_map_le_of_nonneg {R : H →L[ℝ] H}
    (hR : ∀ a b, ⟪a, R b⟫_ℝ = ⟪R a, b⟫_ℝ) (hnn : ∀ a, 0 ≤ ⟪a, R a⟫_ℝ) (u v : H) :
    ⟪u, R v⟫_ℝ ^ 2 ≤ ⟪u, R u⟫_ℝ * ⟪v, R v⟫_ℝ := by
  have h1 : 0 ≤ ⟪v, R v⟫_ℝ := hnn v
  rcases eq_or_lt_of_le h1 with h0 | hpos
  · have hlin : ∀ t : ℝ, 0 ≤ ⟪u, R u⟫_ℝ - 2 * t * ⟪u, R v⟫_ℝ := fun t ↦ by
      have ht := hnn (u - t • v)
      rw [inner_sub_smul_map_eq hR t u v, ← h0, mul_zero, add_zero] at ht
      exact ht
    have huv0 : ⟪u, R v⟫_ℝ = 0 := by
      by_contra hne
      have ht := hlin ((⟪u, R u⟫_ℝ + 1) / (2 * ⟪u, R v⟫_ℝ))
      have heq : 2 * ((⟪u, R u⟫_ℝ + 1) / (2 * ⟪u, R v⟫_ℝ)) * ⟪u, R v⟫_ℝ = ⟪u, R u⟫_ℝ + 1 := by
        field_simp [hne]
      linarith
    rw [huv0, ← h0]; norm_num
  · have ht := hnn (u - (⟪u, R v⟫_ℝ / ⟪v, R v⟫_ℝ) • v)
    rw [inner_sub_smul_map_eq hR _ u v] at ht
    have hcalc : ⟪u, R u⟫_ℝ - 2 * (⟪u, R v⟫_ℝ / ⟪v, R v⟫_ℝ) * ⟪u, R v⟫_ℝ +
        (⟪u, R v⟫_ℝ / ⟪v, R v⟫_ℝ) ^ 2 * ⟪v, R v⟫_ℝ =
        (⟪u, R u⟫_ℝ * ⟪v, R v⟫_ℝ - ⟪u, R v⟫_ℝ ^ 2) / ⟪v, R v⟫_ℝ := by
      field_simp [hpos.ne']
      ring
    have hdiv : 0 ≤ (⟪u, R u⟫_ℝ * ⟪v, R v⟫_ℝ - ⟪u, R v⟫_ℝ ^ 2) / ⟪v, R v⟫_ℝ := hcalc ▸ ht
    linarith [(div_nonneg_iff.mp hdiv).resolve_right (fun h ↦ hpos.not_ge h.2)]

end RankOneAndCauchySchwarz

/-! ### Hilbert-Space DFP Update -/

section DFPUpdate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Davidon–Fletcher–Powell (DFP) rank-two inverse-Hessian / resolvent update on a real inner
product space `H`:
`R⁺ = R + (1 / ⟪y, s⟫_ℝ) • (s ⊗ s) - (1 / ⟪y, R y⟫_ℝ) • (R y ⊗ R y)`. -/
@[expose] noncomputable def dfpOpUpdate (R : H →L[ℝ] H) (s y : H) : H →L[ℝ] H :=
  R + (1 / ⟪y, s⟫_ℝ) • rankOneCLM s s - (1 / ⟪y, R y⟫_ℝ) • rankOneCLM (R y) (R y)

/-- Definitional unfolding of `dfpOpUpdate`. -/
theorem dfpOpUpdate_def (R : H →L[ℝ] H) (s y : H) :
    dfpOpUpdate R s y =
      R + (1 / ⟪y, s⟫_ℝ) • rankOneCLM s s - (1 / ⟪y, R y⟫_ℝ) • rankOneCLM (R y) (R y) :=
  rfl

/-- Pointwise application formula for `dfpOpUpdate R s y v`. -/
@[simp, grind =]
theorem dfpOpUpdate_apply (R : H →L[ℝ] H) (s y v : H) :
    dfpOpUpdate R s y v =
      R v + (⟪s, v⟫_ℝ / ⟪y, s⟫_ℝ) • s - (⟪R y, v⟫_ℝ / ⟪y, R y⟫_ℝ) • R y := by
  simp only [dfpOpUpdate_def, sub_apply, add_apply, smul_apply, rankOneCLM_apply, smul_smul,
    one_div, inv_mul_eq_div]

/-- Bilinear form identity for `dfpOpUpdate R s y`. -/
theorem inner_dfpOpUpdate_apply (R : H →L[ℝ] H) (s y u v : H) :
    ⟪u, dfpOpUpdate R s y v⟫_ℝ =
      ⟪u, R v⟫_ℝ + ⟪u, s⟫_ℝ * (⟪s, v⟫_ℝ / ⟪y, s⟫_ℝ) -
        ⟪u, R y⟫_ℝ * (⟪R y, v⟫_ℝ / ⟪y, R y⟫_ℝ) := by
  rw [dfpOpUpdate_apply, inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  ring

/-- `dfpOpUpdate` preserves symmetry of the bilinear form `⟪u, R v⟫_ℝ = ⟪R u, v⟫_ℝ`. -/
theorem inner_dfpOpUpdate_comm {R : H →L[ℝ] H}
    (hR : ∀ u v, ⟪u, R v⟫_ℝ = ⟪R u, v⟫_ℝ) (s y u v : H) :
    ⟪u, dfpOpUpdate R s y v⟫_ℝ = ⟪dfpOpUpdate R s y u, v⟫_ℝ := by
  rw [inner_dfpOpUpdate_apply, real_inner_comm v (dfpOpUpdate R s y u),
    inner_dfpOpUpdate_apply, hR u v, real_inner_comm v (R u),
    real_inner_comm v s, real_inner_comm u s,
    real_inner_comm v (R y), real_inner_comm u (R y)]
  ring

/-- On a real Hilbert space, `dfpOpUpdate` preserves self-adjointness. -/
theorem isSelfAdjoint_dfpOpUpdate [CompleteSpace H] {R : H →L[ℝ] H} (hR : IsSelfAdjoint R)
    (s y : H) : IsSelfAdjoint (dfpOpUpdate R s y) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  ext u
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact inner_dfpOpUpdate_comm (inner_symm_of_isSelfAdjoint hR) s y u v

/-- Secant equation `dfpOpUpdate R s y y = s` under nonvanishing `⟪y, s⟫_ℝ` and `⟪y, R y⟫_ℝ`. -/
theorem dfpOpUpdate_secant (R : H →L[ℝ] H) {s y : H} (hys : ⟪y, s⟫_ℝ ≠ 0)
    (hyRy : ⟪y, R y⟫_ℝ ≠ 0) : dfpOpUpdate R s y y = s := by
  have hsy : ⟪s, y⟫_ℝ = ⟪y, s⟫_ℝ := real_inner_comm y s
  have hRyy : ⟪R y, y⟫_ℝ = ⟪y, R y⟫_ℝ := real_inner_comm y (R y)
  rw [dfpOpUpdate_apply, hsy, hRyy, div_self hys, div_self hyRy, one_smul, one_smul]
  abel

private lemma inner_dfpOpUpdate_self_eq {R : H →L[ℝ] H}
    (hsymm : ∀ a b, ⟪a, R b⟫_ℝ = ⟪R a, b⟫_ℝ) {y : H} (hyRy : ⟪y, R y⟫_ℝ ≠ 0) (s v : H) :
    ⟪v, dfpOpUpdate R s y v⟫_ℝ =
      ⟪v - (⟪v, R y⟫_ℝ / ⟪y, R y⟫_ℝ) • y, R (v - (⟪v, R y⟫_ℝ / ⟪y, R y⟫_ℝ) • y)⟫_ℝ +
        ⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ := by
  have hz_eq :
      ⟪v - (⟪v, R y⟫_ℝ / ⟪y, R y⟫_ℝ) • y, R (v - (⟪v, R y⟫_ℝ / ⟪y, R y⟫_ℝ) • y)⟫_ℝ =
        ⟪v, R v⟫_ℝ - ⟪v, R y⟫_ℝ * (⟪R y, v⟫_ℝ / ⟪y, R y⟫_ℝ) := by
    rw [inner_sub_smul_map_eq hsymm, real_inner_comm (R y) v]
    field_simp [hyRy]
    ring
  rw [inner_dfpOpUpdate_apply, hz_eq, real_inner_comm v s]
  ring

/-- On a real Hilbert space, `dfpOpUpdate` strictly preserves quadratic-form positivity on
nonzero vectors whenever `IsSPD R` and `0 < ⟪y, s⟫_ℝ`. -/
theorem inner_dfpOpUpdate_self_pos [CompleteSpace H] {R : H →L[ℝ] H} (hR : IsSPD R) {s y : H}
    (hys : 0 < ⟪y, s⟫_ℝ) {v : H} (hv : v ≠ 0) :
    0 < ⟪v, dfpOpUpdate R s y v⟫_ℝ := by
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hys; exact lt_irrefl 0 hys
  have hyRy : 0 < ⟪y, R y⟫_ℝ := hR.inner_pos hy_ne
  set c : ℝ := ⟪v, R y⟫_ℝ / ⟪y, R y⟫_ℝ
  set z : H := v - c • y
  rw [inner_dfpOpUpdate_self_eq (fun a b ↦ hR.inner_symm a b) hyRy.ne' s v]
  have hs_nn : 0 ≤ ⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ := div_nonneg (sq_nonneg _) hys.le
  by_cases hz0 : z = 0
  · have hv_eq : v = c • y := sub_eq_zero.mp hz0
    have hc0 : c ≠ 0 := by
      intro hc; apply hv; rw [hv_eq, hc, zero_smul]
    have hsv_ne : ⟪s, v⟫_ℝ ≠ 0 := by
      rw [hv_eq, real_inner_smul_right, real_inner_comm y s]
      exact mul_ne_zero hc0 hys.ne'
    have hs_pos : 0 < ⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ := div_pos (sq_pos_of_ne_zero hsv_ne) hys
    linarith [hR.inner_nonneg z]
  · exact add_pos_of_pos_of_nonneg (hR.inner_pos hz0) hs_nn

/-- On a real Hilbert space, `dfpOpUpdate` preserves `IsSPD` whenever `0 < ⟪y, s⟫_ℝ`. -/
theorem isSPD_dfpOpUpdate [CompleteSpace H] {R : H →L[ℝ] H} (hR : IsSPD R) {s y : H}
    (hys : 0 < ⟪y, s⟫_ℝ) : IsSPD (dfpOpUpdate R s y) :=
  ⟨isSelfAdjoint_dfpOpUpdate hR.isSelfAdjoint s y,
    fun _ hv ↦ inner_dfpOpUpdate_self_pos hR hys hv⟩

/-- Explicit uniform coercivity lower bound for `dfpOpUpdate R s y`: if `R` is self-adjoint and
uniformly coercive (`α * ‖v‖ ^ 2 ≤ ⟪v, R v⟫_ℝ` with `0 < α`) and `0 < ⟪y, s⟫_ℝ`, then
`dfpOpUpdate R s y` is also uniformly coercive on all of `H` (without finite-dimensionality). -/
theorem coercive_dfpOpUpdate [CompleteSpace H] {R : H →L[ℝ] H} (hR : IsSelfAdjoint R)
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ v : H, α * ‖v‖ ^ 2 ≤ ⟪v, R v⟫_ℝ)
    {s y : H} (hys : 0 < ⟪y, s⟫_ℝ) :
    ∃ α' > 0, ∀ v : H, α' * ‖v‖ ^ 2 ≤ ⟪v, dfpOpUpdate R s y v⟫_ℝ := by
  -- Step 1: Establish `0 < ⟪y, R y⟫_ℝ` and define the uniform coercivity constant `α' > 0`.
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hys; exact lt_irrefl 0 hys
  have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hyRy : 0 < ⟪y, R y⟫_ℝ := lt_of_lt_of_le (mul_pos hα (sq_pos_of_pos hy_norm_pos)) (hcoer y)
  set denom : ℝ := 2 + 4 * ‖y‖ ^ 2 * ‖s‖ ^ 2 / ⟪y, s⟫_ℝ ^ 2
  have hdenom : 0 < denom := by positivity
  set α' : ℝ := min (α / denom) (⟪y, s⟫_ℝ / (4 * ‖y‖ ^ 2))
  have hα' : 0 < α' := lt_min (div_pos hα hdenom) (div_pos hys (by positivity))
  refine ⟨α', hα', fun v ↦ ?_⟩
  -- Step 2: Decompose `v = z + c • y` and bound `c ^ 2` via `⟪s, v⟫_ℝ` and `‖z‖`.
  set c : ℝ := ⟪v, R y⟫_ℝ / ⟪y, R y⟫_ℝ
  set z : H := v - c • y
  have hdfp : ⟪v, dfpOpUpdate R s y v⟫_ℝ = ⟪z, R z⟫_ℝ + ⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ :=
    inner_dfpOpUpdate_self_eq (inner_symm_of_isSelfAdjoint hR) hyRy.ne' s v
  have hsy_split : c * ⟪y, s⟫_ℝ = ⟪s, v⟫_ℝ - ⟪s, z⟫_ℝ := by
    dsimp only [z]
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm s y]
    ring
  have hc_abs : |c| * ⟪y, s⟫_ℝ ≤ |⟪s, v⟫_ℝ| + ‖s‖ * ‖z‖ := by
    have h1 : |c * ⟪y, s⟫_ℝ| = |c| * ⟪y, s⟫_ℝ := by rw [abs_mul, abs_of_pos hys]
    rw [← h1, hsy_split]
    calc |⟪s, v⟫_ℝ - ⟪s, z⟫_ℝ| ≤ |⟪s, v⟫_ℝ| + |⟪s, z⟫_ℝ| := abs_sub _ _
      _ ≤ |⟪s, v⟫_ℝ| + ‖s‖ * ‖z‖ := by gcongr; exact abs_real_inner_le_norm s z
  have hc_sq : c ^ 2 * ⟪y, s⟫_ℝ ^ 2 ≤ 2 * ⟪s, v⟫_ℝ ^ 2 + 2 * ‖s‖ ^ 2 * ‖z‖ ^ 2 := by
    have hsq : (|c| * ⟪y, s⟫_ℝ) ^ 2 ≤ (|⟪s, v⟫_ℝ| + ‖s‖ * ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hc_abs 2
    have h2ab : (|⟪s, v⟫_ℝ| + ‖s‖ * ‖z‖) ^ 2 ≤ 2 * ⟪s, v⟫_ℝ ^ 2 + 2 * (‖s‖ * ‖z‖) ^ 2 := by
      nlinarith [sq_nonneg (|⟪s, v⟫_ℝ| - ‖s‖ * ‖z‖), sq_abs ⟪s, v⟫_ℝ]
    calc c ^ 2 * ⟪y, s⟫_ℝ ^ 2 = (|c| * ⟪y, s⟫_ℝ) ^ 2 := by rw [← sq_abs c]; ring
      _ ≤ (|⟪s, v⟫_ℝ| + ‖s‖ * ‖z‖) ^ 2 := hsq
      _ ≤ 2 * ⟪s, v⟫_ℝ ^ 2 + 2 * (‖s‖ * ‖z‖) ^ 2 := h2ab
      _ = 2 * ⟪s, v⟫_ℝ ^ 2 + 2 * ‖s‖ ^ 2 * ‖z‖ ^ 2 := by ring
  -- Step 3: Combine `‖v‖ ^ 2 ≤ 2 ‖z‖ ^ 2 + 2 c ^ 2 ‖y‖ ^ 2` with the coercivity of `R`.
  have hv_norm_sq : ‖v‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * c ^ 2 * ‖y‖ ^ 2 :=
    norm_sq_le_two_mul_add_two_mul_smul v y c
  have hc_y_le : 2 * c ^ 2 * ‖y‖ ^ 2 ≤
      4 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ * (⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ) +
        4 * ‖y‖ ^ 2 * ‖s‖ ^ 2 / ⟪y, s⟫_ℝ ^ 2 * ‖z‖ ^ 2 := by
    have hdiv : c ^ 2 ≤ (2 * ⟪s, v⟫_ℝ ^ 2 + 2 * ‖s‖ ^ 2 * ‖z‖ ^ 2) / ⟪y, s⟫_ℝ ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hys)).mpr hc_sq
    calc 2 * c ^ 2 * ‖y‖ ^ 2
        ≤ 2 * ((2 * ⟪s, v⟫_ℝ ^ 2 + 2 * ‖s‖ ^ 2 * ‖z‖ ^ 2) / ⟪y, s⟫_ℝ ^ 2) * ‖y‖ ^ 2 := by gcongr
      _ = 4 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ * (⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ) +
            4 * ‖y‖ ^ 2 * ‖s‖ ^ 2 / ⟪y, s⟫_ℝ ^ 2 * ‖z‖ ^ 2 := by field_simp [hys.ne']; ring
  have hv_bound :
      ‖v‖ ^ 2 ≤ denom * ‖z‖ ^ 2 + 4 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ * (⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ) := by
    dsimp only [denom]; linarith
  have h1 : α' * denom ≤ α := by
    calc α' * denom ≤ (α / denom) * denom := mul_le_mul_of_nonneg_right (min_le_left _ _) hdenom.le
      _ = α := div_mul_cancel₀ α hdenom.ne'
  have h2 : α' * (4 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ) ≤ 1 := by
    have h4y_nn : 0 ≤ 4 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ := by positivity
    calc α' * (4 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ)
        ≤ (⟪y, s⟫_ℝ / (4 * ‖y‖ ^ 2)) * (4 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) h4y_nn
      _ = 1 := by field_simp [hys.ne', hy_norm_pos.ne']
  calc α' * ‖v‖ ^ 2
      ≤ α' * (denom * ‖z‖ ^ 2 + 4 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ * (⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ)) :=
        mul_le_mul_of_nonneg_left hv_bound hα'.le
    _ = (α' * denom) * ‖z‖ ^ 2 + (α' * (4 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ)) * (⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ) := by
        ring
    _ ≤ α * ‖z‖ ^ 2 + 1 * (⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ) := by gcongr
    _ ≤ ⟪z, R z⟫_ℝ + ⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ := by rw [one_mul]; gcongr; exact hcoer z
    _ = ⟪v, dfpOpUpdate R s y v⟫_ℝ := hdfp.symm

end DFPUpdate

/-! ### Hilbert-Space BFGS Update -/

section BFGSUpdate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Broyden–Fletcher–Goldfarb–Shanno (BFGS) inverse-Hessian / resolvent update on a real inner
product space `H`, written in congruence-factored form:
`R⁺ = (I - ρ s ⊗ y) R (I - ρ y ⊗ s) + ρ s ⊗ s` with `ρ = 1 / ⟪y, s⟫_ℝ`. -/
@[expose] noncomputable def bfgsOpUpdate (R : H →L[ℝ] H) (s y : H) : H →L[ℝ] H :=
  let ρ : ℝ := 1 / ⟪y, s⟫_ℝ
  (ContinuousLinearMap.id ℝ H - ρ • rankOneCLM s y).comp
    (R.comp (ContinuousLinearMap.id ℝ H - ρ • rankOneCLM y s)) +
    ρ • rankOneCLM s s

/-- Definitional unfolding of `bfgsOpUpdate`. -/
theorem bfgsOpUpdate_def (R : H →L[ℝ] H) (s y : H) :
    bfgsOpUpdate R s y =
      let ρ : ℝ := 1 / ⟪y, s⟫_ℝ
      (ContinuousLinearMap.id ℝ H - ρ • rankOneCLM s y).comp
        (R.comp (ContinuousLinearMap.id ℝ H - ρ • rankOneCLM y s)) +
        ρ • rankOneCLM s s :=
  rfl

/-- Rank-two additive expansion of `bfgsOpUpdate` matching the standard BFGS formula
`R + ((1 + ⟪y, R y⟫_ℝ / ⟪y, s⟫_ℝ) / ⟪y, s⟫_ℝ) s ⊗ s - (1 / ⟪y, s⟫_ℝ) (s ⊗ R y + R y ⊗ s)`
whenever `R` is symmetric (`⟪u, R v⟫_ℝ = ⟪R u, v⟫_ℝ`). -/
theorem bfgsOpUpdate_eq_add_rankTwo {R : H →L[ℝ] H}
    (hR : ∀ u v, ⟪u, R v⟫_ℝ = ⟪R u, v⟫_ℝ) (s y : H) :
    bfgsOpUpdate R s y =
      R + ((1 + ⟪y, R y⟫_ℝ / ⟪y, s⟫_ℝ) / ⟪y, s⟫_ℝ) • rankOneCLM s s -
        (1 / ⟪y, s⟫_ℝ) • (rankOneCLM s (R y) + rankOneCLM (R y) s) := by
  ext v
  simp only [bfgsOpUpdate_def, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_apply, rankOneCLM_apply, one_div, inv_mul_eq_div,
    map_sub, map_smul, smul_sub, smul_add, smul_smul]
  rw [hR y v]
  have hs : (1 + ⟪y, R y⟫_ℝ / ⟪y, s⟫_ℝ) / ⟪y, s⟫_ℝ * ⟪s, v⟫_ℝ =
      ⟪s, v⟫_ℝ / ⟪y, s⟫_ℝ + ⟪s, v⟫_ℝ / ⟪y, s⟫_ℝ * (⟪y, R y⟫_ℝ / ⟪y, s⟫_ℝ) := by
    ring
  rw [hs, add_smul]
  abel

/-- Pointwise evaluation of `bfgsOpUpdate R s y` without symmetry hypotheses. -/
@[simp, grind =]
theorem bfgsOpUpdate_apply (R : H →L[ℝ] H) (s y v : H) :
    bfgsOpUpdate R s y v =
      R (v - (⟪s, v⟫_ℝ / ⟪y, s⟫_ℝ) • y) -
        (⟪y, R (v - (⟪s, v⟫_ℝ / ⟪y, s⟫_ℝ) • y)⟫_ℝ / ⟪y, s⟫_ℝ) • s +
        (⟪s, v⟫_ℝ / ⟪y, s⟫_ℝ) • s := by
  simp only [bfgsOpUpdate_def, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_apply, rankOneCLM_apply, smul_smul, one_div,
    inv_mul_eq_div]

/-- Factored quadratic-form identity `⟪u, bfgsOpUpdate R s y v⟫_ℝ = ⟪P u, R (P v)⟫_ℝ + ...`
for `P = I - (1 / ⟪y, s⟫_ℝ) y ⊗ s`. -/
theorem inner_bfgsOpUpdate_eq (R : H →L[ℝ] H) (s y u v : H) :
    ⟪u, bfgsOpUpdate R s y v⟫_ℝ =
      ⟪u - (⟪s, u⟫_ℝ / ⟪y, s⟫_ℝ) • y, R (v - (⟪s, v⟫_ℝ / ⟪y, s⟫_ℝ) • y)⟫_ℝ +
        ⟪u, s⟫_ℝ * ⟪s, v⟫_ℝ / ⟪y, s⟫_ℝ := by
  rw [bfgsOpUpdate_apply, inner_add_right, inner_sub_right, inner_sub_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, real_inner_comm u s]
  ring

/-- `bfgsOpUpdate` preserves symmetry of the bilinear form `⟪u, R v⟫_ℝ = ⟪R u, v⟫_ℝ`. -/
theorem inner_bfgsOpUpdate_comm {R : H →L[ℝ] H}
    (hR : ∀ u v, ⟪u, R v⟫_ℝ = ⟪R u, v⟫_ℝ) (s y u v : H) :
    ⟪u, bfgsOpUpdate R s y v⟫_ℝ = ⟪bfgsOpUpdate R s y u, v⟫_ℝ := by
  rw [inner_bfgsOpUpdate_eq, real_inner_comm v (bfgsOpUpdate R s y u),
    inner_bfgsOpUpdate_eq, hR _ _, real_inner_comm (R _) _,
    real_inner_comm v s, real_inner_comm u s]
  ring

/-- On a real Hilbert space, `bfgsOpUpdate` preserves self-adjointness. -/
theorem isSelfAdjoint_bfgsOpUpdate [CompleteSpace H] {R : H →L[ℝ] H} (hR : IsSelfAdjoint R)
    (s y : H) : IsSelfAdjoint (bfgsOpUpdate R s y) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  ext u
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact inner_bfgsOpUpdate_comm (inner_symm_of_isSelfAdjoint hR) s y u v

/-- Secant equation `bfgsOpUpdate R s y y = s` whenever `⟪y, s⟫_ℝ ≠ 0` (without requiring symmetry
or invertibility of `R`). -/
theorem bfgsOpUpdate_secant (R : H →L[ℝ] H) {s y : H} (hys : ⟪y, s⟫_ℝ ≠ 0) :
    bfgsOpUpdate R s y y = s := by
  have hsy : ⟪s, y⟫_ℝ = ⟪y, s⟫_ℝ := real_inner_comm y s
  rw [bfgsOpUpdate_apply, hsy, div_self hys, one_smul, sub_self, map_zero, inner_zero_right,
    zero_div, zero_smul, sub_zero, zero_add, one_smul]

private lemma inner_bfgsOpUpdate_self_eq (R : H →L[ℝ] H) (s y v : H) :
    ⟪v, bfgsOpUpdate R s y v⟫_ℝ =
      ⟪v - (⟪s, v⟫_ℝ / ⟪y, s⟫_ℝ) • y, R (v - (⟪s, v⟫_ℝ / ⟪y, s⟫_ℝ) • y)⟫_ℝ +
        ⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ := by
  rw [inner_bfgsOpUpdate_eq]
  congr 1
  rw [real_inner_comm v s]
  ring

/-- On a real Hilbert space, `bfgsOpUpdate` strictly preserves quadratic-form positivity on
nonzero vectors whenever `IsSPD R` and `0 < ⟪y, s⟫_ℝ`. -/
theorem inner_bfgsOpUpdate_self_pos [CompleteSpace H] {R : H →L[ℝ] H} (hR : IsSPD R) {s y : H}
    (hys : 0 < ⟪y, s⟫_ℝ) {v : H} (hv : v ≠ 0) :
    0 < ⟪v, bfgsOpUpdate R s y v⟫_ℝ := by
  set z : H := v - (⟪s, v⟫_ℝ / ⟪y, s⟫_ℝ) • y
  rw [inner_bfgsOpUpdate_self_eq]
  by_cases hz0 : z = 0
  · have hv_eq : v = (⟪s, v⟫_ℝ / ⟪y, s⟫_ℝ) • y := sub_eq_zero.mp hz0
    have hsv_ne : ⟪s, v⟫_ℝ ≠ 0 := by
      intro h0
      rw [hv_eq, h0, zero_div, zero_smul] at hv
      exact hv rfl
    have hs_pos : 0 < ⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ := div_pos (sq_pos_of_ne_zero hsv_ne) hys
    linarith [hR.inner_nonneg z]
  · exact add_pos_of_pos_of_nonneg (hR.inner_pos hz0) (div_nonneg (sq_nonneg _) hys.le)

/-- On a real Hilbert space, `bfgsOpUpdate` preserves `IsSPD` whenever `0 < ⟪y, s⟫_ℝ`. -/
theorem isSPD_bfgsOpUpdate [CompleteSpace H] {R : H →L[ℝ] H} (hR : IsSPD R) {s y : H}
    (hys : 0 < ⟪y, s⟫_ℝ) : IsSPD (bfgsOpUpdate R s y) :=
  ⟨isSelfAdjoint_bfgsOpUpdate hR.isSelfAdjoint s y,
    fun _ hv ↦ inner_bfgsOpUpdate_self_pos hR hys hv⟩

/-- Explicit uniform coercivity lower bound for `bfgsOpUpdate R s y`: if `R` is uniformly coercive
with constant `α > 0` and `0 < ⟪y, s⟫_ℝ`, then `bfgsOpUpdate R s y` is also uniformly coercive on
all of `H` (without finite-dimensionality or self-adjointness). -/
theorem coercive_bfgsOpUpdate {R : H →L[ℝ] H} {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : H, α * ‖v‖ ^ 2 ≤ ⟪v, R v⟫_ℝ) {s y : H} (hys : 0 < ⟪y, s⟫_ℝ) :
    ∃ α' > 0, ∀ v : H, α' * ‖v‖ ^ 2 ≤ ⟪v, bfgsOpUpdate R s y v⟫_ℝ := by
  -- Step 1: Establish `0 < ‖y‖` and define `α' = min (α / 2) (⟪y, s⟫_ℝ / (2 * ‖y‖ ^ 2))`.
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hys; exact lt_irrefl 0 hys
  have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  set α' : ℝ := min (α / 2) (⟪y, s⟫_ℝ / (2 * ‖y‖ ^ 2))
  have hα' : 0 < α' := lt_min (half_pos hα) (div_pos hys (by positivity))
  refine ⟨α', hα', fun v ↦ ?_⟩
  -- Step 2: Split `v = z + c • y` and combine the congruence identity with `R`-coercivity.
  set c : ℝ := ⟪s, v⟫_ℝ / ⟪y, s⟫_ℝ
  set z : H := v - c • y
  have hquad : ⟪v, bfgsOpUpdate R s y v⟫_ℝ = ⟪z, R z⟫_ℝ + ⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ :=
    inner_bfgsOpUpdate_self_eq R s y v
  have hv_sq : ‖v‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ * (⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ) := by
    have hnorm := norm_sq_le_two_mul_add_two_mul_smul v y c
    have hcy : 2 * c ^ 2 * ‖y‖ ^ 2 = 2 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ * (⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ) := by
      dsimp only [c]
      field_simp [hys.ne']
    linarith
  have h1 : α' * 2 ≤ α := by linarith [min_le_left (α / 2) (⟪y, s⟫_ℝ / (2 * ‖y‖ ^ 2))]
  have h2 : α' * (2 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ) ≤ 1 := by
    have h2y_nn : 0 ≤ 2 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ := by positivity
    calc α' * (2 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ)
        ≤ (⟪y, s⟫_ℝ / (2 * ‖y‖ ^ 2)) * (2 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) h2y_nn
      _ = 1 := by field_simp [hys.ne', hy_norm_pos.ne']
  calc α' * ‖v‖ ^ 2
      ≤ α' * (2 * ‖z‖ ^ 2 + 2 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ * (⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ)) :=
        mul_le_mul_of_nonneg_left hv_sq hα'.le
    _ = (α' * 2) * ‖z‖ ^ 2 + (α' * (2 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ)) * (⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ) := by
        ring
    _ ≤ α * ‖z‖ ^ 2 + 1 * (⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ) := by gcongr
    _ ≤ ⟪z, R z⟫_ℝ + ⟪s, v⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ := by rw [one_mul]; gcongr; exact hcoer z
    _ = ⟪v, bfgsOpUpdate R s y v⟫_ℝ := hquad.symm

end BFGSUpdate

/-! ### Hybrid Singular + Low-Rank Resolvent Kernels and Damping -/

section HybridKernel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Hybrid resolvent operator combining a base operator `R₀` (for example, a diagonal spatial
weight multiplier) and a rank-`K` outer-product sum `∑ j, rankOneCLM (m j) (n j)`. -/
@[expose] noncomputable def hybridRankOp (R₀ : H →L[ℝ] H) {K : ℕ} (m n : Fin K → H) : H →L[ℝ] H :=
  R₀ + ∑ j : Fin K, rankOneCLM (m j) (n j)

/-- Definitional unfolding of `hybridRankOp`. -/
theorem hybridRankOp_def (R₀ : H →L[ℝ] H) {K : ℕ} (m n : Fin K → H) :
    hybridRankOp R₀ m n = R₀ + ∑ j : Fin K, rankOneCLM (m j) (n j) :=
  rfl

/-- Evaluation formula `hybridRankOp R₀ m n v = R₀ v + ∑ j, ⟪n j, v⟫_ℝ • m j`. -/
@[simp, grind =]
theorem hybridRankOp_apply (R₀ : H →L[ℝ] H) {K : ℕ} (m n : Fin K → H) (v : H) :
    hybridRankOp R₀ m n v = R₀ v + ∑ j : Fin K, ⟪n j, v⟫_ℝ • m j := by
  simp only [hybridRankOp_def, add_apply, sum_apply, rankOneCLM_apply]

/-- A zero-rank hybrid kernel equals its base operator `R₀`. -/
@[simp]
theorem hybridRankOp_zero (R₀ : H →L[ℝ] H) (m n : Fin 0 → H) :
    hybridRankOp R₀ m n = R₀ := by
  simp only [hybridRankOp_def, Finset.univ_eq_empty, Finset.sum_empty, add_zero]

/-- Appending one rank-one outer product `rankOneCLM a b` increases the hybrid rank by `1`. -/
theorem hybridRankOp_add_rankOne (R₀ : H →L[ℝ] H) {K : ℕ} (m n : Fin K → H) (a b : H) :
    hybridRankOp R₀ m n + rankOneCLM a b =
      hybridRankOp R₀ (Fin.snoc m a) (Fin.snoc n b) := by
  ext v
  simp only [FunLike.coe_add, Pi.add_apply, hybridRankOp_apply, rankOneCLM_apply,
    Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, add_assoc]

/-- Damping left factors of a hybrid resolvent kernel by a scalar `λ` (`m j ↦ λ • m j`). -/
@[expose] def dampHybridLeftFactors {K : ℕ} (lam : ℝ) (m : Fin K → H) : Fin K → H :=
  fun j ↦ lam • m j

/-- Damping the left factors scales the entire low-rank correction by `λ`. -/
theorem hybridRankOp_damp (R₀ : H →L[ℝ] H) {K : ℕ} (lam : ℝ) (m n : Fin K → H) :
    hybridRankOp R₀ (dampHybridLeftFactors lam m) n =
      R₀ + lam • ∑ j : Fin K, rankOneCLM (m j) (n j) := by
  ext v
  simp only [hybridRankOp_apply, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, sum_apply, rankOneCLM_apply, dampHybridLeftFactors,
    Finset.smul_sum]
  refine congrArg (R₀ v + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [smul_comm]

/-- A symmetric hybrid resolvent (`n j = (c j) • m j` with self-adjoint `R₀`) is self-adjoint. -/
theorem isSelfAdjoint_hybridRankOp_of_symm [CompleteSpace H] {R₀ : H →L[ℝ] H}
    (hR₀ : IsSelfAdjoint R₀) {K : ℕ} (c : Fin K → ℝ) (m : Fin K → H) :
    IsSelfAdjoint (hybridRankOp R₀ m (fun j ↦ (c j) • m j)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  ext u
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [hybridRankOp_apply, inner_add_left, inner_add_right, inner_sum, sum_inner,
    real_inner_smul_left, real_inner_smul_right]
  rw [inner_symm_of_isSelfAdjoint hR₀]
  refine congrArg (⟪R₀ u, v⟫_ℝ + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [real_inner_comm u (m j), real_inner_comm v (m j)]
  ring

/-- A single DFP update of a rank-`K` hybrid resolvent adds two rank-one terms (`K + 2`). -/
theorem dfpOpUpdate_eq_hybridRankOp_add (R₀ : H →L[ℝ] H) {K : ℕ} (m n : Fin K → H) (s y : H) :
    dfpOpUpdate (hybridRankOp R₀ m n) s y =
      hybridRankOp R₀
        (Fin.snoc (Fin.snoc m ((1 / ⟪y, s⟫_ℝ) • s))
          (-(1 / ⟪y, hybridRankOp R₀ m n y⟫_ℝ) • hybridRankOp R₀ m n y))
        (Fin.snoc (Fin.snoc n s) (hybridRankOp R₀ m n y)) := by
  ext v
  simp only [dfpOpUpdate_apply, hybridRankOp_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, smul_smul]
  set Ry := R₀ y + ∑ j, ⟪n j, y⟫_ℝ • m j
  have hs1 : (⟪s, v⟫_ℝ / ⟪y, s⟫_ℝ) • s = (⟪s, v⟫_ℝ * (1 / ⟪y, s⟫_ℝ)) • s := by
    rw [div_eq_mul_one_div]
  have hRy1 : -((⟪Ry, v⟫_ℝ / ⟪y, Ry⟫_ℝ) • Ry) =
      (⟪Ry, v⟫_ℝ * -(1 / ⟪y, Ry⟫_ℝ)) • Ry := by
    rw [← neg_smul]
    congr 1
    ring
  rw [sub_eq_add_neg, add_assoc, hs1, hRy1]
  abel

/-- A single symmetric BFGS update of a rank-`K` hybrid resolvent adds three rank-one terms
(`K + 3`). -/
theorem bfgsOpUpdate_eq_hybridRankOp_add {R₀ : H →L[ℝ] H} {K : ℕ} {m n : Fin K → H}
    (hR : ∀ u v, ⟪u, hybridRankOp R₀ m n v⟫_ℝ = ⟪hybridRankOp R₀ m n u, v⟫_ℝ) (s y : H) :
    bfgsOpUpdate (hybridRankOp R₀ m n) s y =
      hybridRankOp R₀
        (Fin.snoc (Fin.snoc (Fin.snoc m
          (((1 + ⟪y, hybridRankOp R₀ m n y⟫_ℝ / ⟪y, s⟫_ℝ) / ⟪y, s⟫_ℝ) • s))
          (-(1 / ⟪y, s⟫_ℝ) • s)) (-(1 / ⟪y, s⟫_ℝ) • hybridRankOp R₀ m n y))
        (Fin.snoc (Fin.snoc (Fin.snoc n s) (hybridRankOp R₀ m n y)) s) := by
  rw [bfgsOpUpdate_eq_add_rankTwo hR]
  ext v
  simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, rankOneCLM_apply, hybridRankOp_apply, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, smul_smul]
  set Ry := R₀ y + ∑ j, ⟪n j, y⟫_ℝ • m j
  rw [smul_add, smul_smul, smul_smul, sub_eq_add_neg, neg_add, ← neg_smul, ← neg_smul]
  have hs1 : (((1 + ⟪y, Ry⟫_ℝ / ⟪y, s⟫_ℝ) / ⟪y, s⟫_ℝ) * ⟪s, v⟫_ℝ) • s =
      (⟪s, v⟫_ℝ * ((1 + ⟪y, Ry⟫_ℝ / ⟪y, s⟫_ℝ) / ⟪y, s⟫_ℝ)) • s := by
    rw [mul_comm]
  have hs2 : (-(1 / ⟪y, s⟫_ℝ * ⟪Ry, v⟫_ℝ)) • s = (⟪Ry, v⟫_ℝ * -(1 / ⟪y, s⟫_ℝ)) • s := by
    congr 1; ring
  have hRy2 : (-(1 / ⟪y, s⟫_ℝ * ⟪s, v⟫_ℝ)) • Ry = (⟪s, v⟫_ℝ * -(1 / ⟪y, s⟫_ℝ)) • Ry := by
    congr 1; ring
  rw [hs1, hs2, hRy2]
  abel

end HybridKernel

/-! ### Infinite-Dimensional $\ell^2(\mathbb{N})$ Witnesses and Sharpness Counterexamples -/

section InfiniteDimWitnesses

private lemma lp_single_one_ne_zero (k : ℕ) :
    (lp.single 2 k (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) ≠ 0 := by
  intro h0
  have hv := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f k) h0
  simp [lp.single_apply] at hv

private lemma inner_lp_single_one (j k : ℕ) :
    ⟪(lp.single 2 j (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2),
      (lp.single 2 k (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ = if j = k then 1 else 0 := by
  rw [lp.inner_single_left]
  simp only [lp.single_apply]
  split_ifs <;> simp_all

/-- The sequence Hilbert space `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2` is not finite-dimensional over
`ℝ`. -/
theorem not_finiteDimensional_l2_nat : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have hli : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hcoord := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f i) hc
    simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply, e] at hcoord
    rw [Finset.sum_eq_single i] at hcoord
    · simpa [lp.single_apply] using hcoord
    · intro j _ hji
      simp [lp.single_apply, hji.symm]
    · intro hi'; exact absurd hi hi'
  let k : ℕ := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + 1
  have hli_fin : LinearIndependent ℝ (fun i : Fin k ↦ e i.1) :=
    hli.comp Fin.val Fin.val_injective
  have hcard := hli_fin.fintype_card_le_finrank
  simp only [Fintype.card_fin, k] at hcard
  omega

/-- Positive witness in the infinite-dimensional Hilbert space `ℓ²(ℕ)`: starting from the
non-identity SPD operator `R₀ = I + rankOneCLM e₀ e₀` and vectors `y = e₀ + e₁`, `s = 2 e₀ + e₁`
with positive curvature `⟪y, s⟫_ℝ = 3 > 0`, both `dfpOpUpdate R₀ s y` and `bfgsOpUpdate R₀ s y`
satisfy the secant equation, preserve `IsSPD`, and retain uniform coercivity. -/
theorem exists_l2_infiniteDimensional_dfp_bfgs_witness :
    ∃ (R : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) (s y : lp (fun _ : ℕ ↦ ℝ) 2),
      R ≠ ContinuousLinearMap.id ℝ _ ∧ 0 < ⟪y, s⟫_ℝ ∧ IsSPD R ∧
        IsSPD (dfpOpUpdate R s y) ∧ IsSPD (bfgsOpUpdate R s y) ∧
        dfpOpUpdate R s y y = s ∧ bfgsOpUpdate R s y y = s ∧
        (∃ α > 0, ∀ v, α * ‖v‖ ^ 2 ≤ ⟪v, dfpOpUpdate R s y v⟫_ℝ) ∧
        (∃ β > 0, ∀ v, β * ‖v‖ ^ 2 ≤ ⟪v, bfgsOpUpdate R s y v⟫_ℝ) := by
  -- Step 1: Construct `R₀ = I + e₀ ⊗ e₀`, `s = 2 e₀ + e₁`, `y = e₀ + e₁` and compute `⟪y, s⟫_ℝ`.
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let e₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
  let R : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    ContinuousLinearMap.id ℝ _ + rankOneCLM e₀ e₀
  let s : lp (fun _ : ℕ ↦ ℝ) 2 := (2 : ℝ) • e₀ + e₁
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := e₀ + e₁
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by simpa [e₀, e₁] using inner_lp_single_one 0 1
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, h01]
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by simp [e₁]
  have hR_ne : R ≠ ContinuousLinearMap.id ℝ _ := by
    intro hEq
    have hv := congrArg (fun T ↦ (T e₀) 0) hEq
    have he00 : e₀ 0 = 1 := by simp [e₀, lp.single_apply]
    simp only [R, add_apply, ContinuousLinearMap.id_apply, rankOneCLM_apply, lp.coeFn_add,
      lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
    rw [h00, he00] at hv
    linarith
  have hys : 0 < ⟪y, s⟫_ℝ := by
    have hcalc : ⟪y, s⟫_ℝ = 3 := by
      simp only [y, s, inner_add_left, inner_add_right, real_inner_smul_right,
        h00, h01, h10, h11]
      ring
    rw [hcalc]
    norm_num
  -- Step 2: Verify self-adjointness, `1`-coercivity, and `IsSPD` for `R`, then apply DFP/BFGS.
  have hsa : IsSelfAdjoint R := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_add, ContinuousLinearMap.adjoint_id,
      adjoint_rankOneCLM]
  have hcoer : ∀ v : lp (fun _ : ℕ ↦ ℝ) 2, (1 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, R v⟫_ℝ := fun v ↦ by
    have hquad : ⟪v, R v⟫_ℝ = ‖v‖ ^ 2 + ⟪e₀, v⟫_ℝ ^ 2 := by
      simp only [R, add_apply, ContinuousLinearMap.id_apply, rankOneCLM_apply,
        inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm v e₀,
        ← sq]
    rw [hquad, one_mul]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hSPD : IsSPD R := ⟨hsa, fun v hv ↦ by
    have hvpos : 0 < (1 : ℝ) * ‖v‖ ^ 2 := by
      rw [one_mul]
      exact sq_pos_of_pos (norm_pos_iff.mpr hv)
    exact lt_of_lt_of_le hvpos (hcoer v)⟩
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hys
    exact lt_irrefl 0 hys
  exact ⟨R, s, y, hR_ne, hys, hSPD, isSPD_dfpOpUpdate hSPD hys, isSPD_bfgsOpUpdate hSPD hys,
    dfpOpUpdate_secant R hys.ne' (hSPD.inner_pos hy_ne).ne', bfgsOpUpdate_secant R hys.ne',
    coercive_dfpOpUpdate hsa one_pos hcoer hys,
    coercive_bfgsOpUpdate one_pos hcoer hys⟩

/-- Curvature sharpness counterexample in `ℓ²(ℕ)`: when `⟪y, s⟫_ℝ < 0`, both DFP and BFGS applied
to `I` destroy positive definiteness (`IsSPD` fails). -/
theorem exists_l2_neg_curvature_not_isSPD :
    ∃ (R : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) (s y : lp (fun _ : ℕ ↦ ℝ) 2),
      IsSPD R ∧ ⟪y, s⟫_ℝ < 0 ∧ ¬ IsSPD (dfpOpUpdate R s y) ∧ ¬ IsSPD (bfgsOpUpdate R s y) := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have he0_ne : e₀ ≠ 0 := lp_single_one_ne_zero 0
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  have hys_neg : ⟪e₀, -e₀⟫_ℝ < 0 := by rw [inner_neg_right, h00]; norm_num
  refine ⟨ContinuousLinearMap.id ℝ _, -e₀, e₀, isSPD_id, hys_neg, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpos := h.inner_pos he0_ne
    have hneg : ⟪e₀, dfpOpUpdate (ContinuousLinearMap.id ℝ _) (-e₀) e₀ e₀⟫_ℝ = -1 := by
      rw [inner_dfpOpUpdate_apply]
      simp only [ContinuousLinearMap.id_apply, inner_neg_left, inner_neg_right, h00]
      norm_num
    linarith
  · have hpos := h.inner_pos he0_ne
    have hsec := bfgsOpUpdate_secant (ContinuousLinearMap.id ℝ _) hys_neg.ne
    rw [hsec, inner_neg_right, h00] at hpos
    linarith

/-- Zero-curvature sharpness counterexample in `ℓ²(ℕ)`: when `⟪y, s⟫_ℝ = 0` for nonzero orthogonal
vectors `s, y`, neither DFP nor BFGS satisfies the secant equation `R⁺ y = s`. -/
theorem exists_l2_zero_curvature_secant_fails :
    ∃ (R : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) (s y : lp (fun _ : ℕ ↦ ℝ) 2),
      IsSPD R ∧ s ≠ 0 ∧ y ≠ 0 ∧ ⟪y, s⟫_ℝ = 0 ∧
        dfpOpUpdate R s y y ≠ s ∧ bfgsOpUpdate R s y y ≠ s := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let e₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
  have hs_ne : e₁ ≠ 0 := lp_single_one_ne_zero 1
  have hy_ne : e₀ ≠ 0 := lp_single_one_ne_zero 0
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by simpa [e₀, e₁] using inner_lp_single_one 1 0
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by rw [real_inner_comm, h10]
  refine ⟨ContinuousLinearMap.id ℝ _, e₁, e₀, isSPD_id, hs_ne, hy_ne, h01, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hval : dfpOpUpdate (ContinuousLinearMap.id ℝ _) e₁ e₀ e₀ = 0 := by
      rw [dfpOpUpdate_apply]
      simp only [ContinuousLinearMap.id_apply, h10, h00, zero_div, zero_smul, add_zero, div_one,
        one_smul, sub_self]
    rw [hval] at h
    exact hs_ne h.symm
  · have hval : bfgsOpUpdate (ContinuousLinearMap.id ℝ _) e₁ e₀ e₀ = e₀ := by
      rw [bfgsOpUpdate_apply]
      simp only [h10, h01, div_zero, zero_smul, sub_zero, ContinuousLinearMap.id_apply, add_zero]
    rw [hval] at h
    have hv := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) h
    simp [e₀, e₁, lp.single_apply] at hv

end InfiniteDimWitnesses

end Optimization
