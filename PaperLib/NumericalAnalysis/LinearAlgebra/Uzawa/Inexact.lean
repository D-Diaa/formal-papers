module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Uzawa.Defs

/-!
# Doubly-Inexact Uzawa Iteration and Operator-Norm Contraction

Convergence and spectral contraction analysis for the doubly-inexact Uzawa method on real Hilbert
spaces:

1. **Uzawa error operator**: `ContinuousLinearMap.uzawaErrorOp b τ = id - τ • b.uzawaGram`, with
   unfolding, `@[simp, grind =]` evaluation, adjoint invariance, and self-adjointness.
2. **Operator-norm contraction bound**: sharp quadratic-form and operator-norm estimate
   `‖b.uzawaErrorOp τ‖ ≤ max |1 - τ * m ^ 2| |1 - τ * M ^ 2|` via polarization and the
   parallelogram law, together with the contraction step-size equivalence
   `max |1 - τ * m ^ 2| |1 - τ * M ^ 2| < 1 ↔ 0 < τ ∧ τ < 2 / M ^ 2`.
3. **Doubly-inexact Uzawa convergence**: one-step error recurrence, geometric error decay, and
   primal-residual convergence under controlled relative tolerances on both Riesz inversions,
   including step-size and `rStar = 0` / `IsAdjointNondegenerate` specializations.
4. **Domain-authentic non-vacuity and sharpness witnesses**: concrete doubly-inexact iteration on
   `diagInfSupWitness` (`EuclideanSpace ℝ (Fin 2)` with `m = 1 < 2 = M`, `τ = 2 / 5`,
   `δ = ε = 1 / 10`) and boundary step-size sharpness at `τ = 2 / M ^ 2`.

## Main definitions

- `PaperLib.ContinuousLinearMap.uzawaErrorOp`.

## Main results

- `PaperLib.ContinuousLinearMap.uzawaErrorOp_def`,
  `PaperLib.ContinuousLinearMap.uzawaErrorOp_apply`,
  `PaperLib.ContinuousLinearMap.inner_uzawaErrorOp_comm`,
  `PaperLib.ContinuousLinearMap.adjoint_uzawaErrorOp`,
  `PaperLib.ContinuousLinearMap.isSelfAdjoint_uzawaErrorOp`.
- `PaperLib.ContinuousLinearMap.abs_inner_uzawaErrorOp_le`,
  `PaperLib.ContinuousLinearMap.norm_uzawaErrorOp_le`,
  `PaperLib.ContinuousLinearMap.max_abs_one_sub_lt_one_iff`.
- `PaperLib.ContinuousLinearMap.norm_sub_le_of_inexactUzawa_step`,
  `PaperLib.ContinuousLinearMap.norm_sub_le_of_inexactUzawa`,
  `PaperLib.ContinuousLinearMap.tendsto_of_inexactUzawa`,
  `PaperLib.ContinuousLinearMap.tendsto_of_inexactUzawa_of_stepSize`,
  `PaperLib.ContinuousLinearMap.tendsto_of_inexactUzawa_of_residual_eq_zero`,
  `PaperLib.ContinuousLinearMap.tendsto_of_inexactUzawa_of_isAdjointNondegenerate`.
- `PaperLib.ContinuousLinearMap.exists_inexactUzawa_diagInfSupWitness`,
  `PaperLib.ContinuousLinearMap.not_max_abs_one_sub_lt_one_at_two_div_sq`.

## References

- J. H. Bramble, J. E. Pasciak, and A. T. Vassilev, *Analysis of the inexact Uzawa algorithm for
  saddle point problems*, SIAM J. Numer. Anal. 34 (1997), 1072--1092,
  `doi:10.1137/s0036142994273343`.
- H. C. Elman and G. H. Golub, *Inexact and preconditioned Uzawa algorithms for saddle point
  problems*, SIAM J. Numer. Anal. 31 (1994), 1645--1661, `doi:10.1137/0731085`.
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
  `doi:10.1137/1.9780898718003`.
- A. Greenbaum, *Iterative Methods for Solving Linear Systems*, SIAM, 1997,
  `doi:10.1137/1.9781611970937`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### 1. Uzawa Error Operator and Operator-Norm Contraction -/

section ErrorOperator

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Uzawa error propagation operator `I_U - τ • G : U →L[ℝ] U`, where `G = uzawaGram b`. -/
def uzawaErrorOp (b : U →L[ℝ] StrongDual ℝ V) (τ : ℝ) : U →L[ℝ] U :=
  _root_.ContinuousLinearMap.id ℝ U - τ • uzawaGram b

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.uzawaErrorOp`. -/
lemma uzawaErrorOp_def (b : U →L[ℝ] StrongDual ℝ V) (τ : ℝ) :
    uzawaErrorOp b τ = _root_.ContinuousLinearMap.id ℝ U - τ • uzawaGram b := by rfl

/-- Evaluation formula for `PaperLib.ContinuousLinearMap.uzawaErrorOp`. -/
@[simp, grind =]
lemma uzawaErrorOp_apply (b : U →L[ℝ] StrongDual ℝ V) (τ : ℝ) (u : U) :
    uzawaErrorOp b τ u = u - τ • uzawaGram b u := by rfl

/-- Inner-product symmetry `⟪uzawaErrorOp b τ u, w⟫_ℝ = ⟪u, uzawaErrorOp b τ w⟫_ℝ`. -/
theorem inner_uzawaErrorOp_comm (b : U →L[ℝ] StrongDual ℝ V) (τ : ℝ) (u w : U) :
    ⟪uzawaErrorOp b τ u, w⟫_ℝ = ⟪u, uzawaErrorOp b τ w⟫_ℝ := by
  rw [uzawaErrorOp_apply, uzawaErrorOp_apply, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, conj_trivial, inner_uzawaGram_comm b u w]

/-- Adjoint invariance `(uzawaErrorOp b τ)† = uzawaErrorOp b τ`. -/
@[simp]
theorem adjoint_uzawaErrorOp (b : U →L[ℝ] StrongDual ℝ V) (τ : ℝ) :
    (uzawaErrorOp b τ).adjoint = uzawaErrorOp b τ := by
  ext u
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [adjoint_inner_left, inner_uzawaErrorOp_comm b τ u w]

/-- Self-adjointness of `uzawaErrorOp b τ : U →L[ℝ] U`. -/
theorem isSelfAdjoint_uzawaErrorOp (b : U →L[ℝ] StrongDual ℝ V) (τ : ℝ) :
    IsSelfAdjoint (uzawaErrorOp b τ) :=
  isSelfAdjoint_iff'.mpr (adjoint_uzawaErrorOp b τ)

/-- Quadratic-form bound
`|⟪uzawaErrorOp b τ u, u⟫_ℝ| ≤ max |1 - τ * m ^ 2| |1 - τ * M ^ 2| * ‖u‖ ^ 2`
under `IsInfSupBounded b m M` and `0 ≤ τ`. -/
theorem abs_inner_uzawaErrorOp_le {b : U →L[ℝ] StrongDual ℝ V} {m M τ : ℝ}
    (hb : IsInfSupBounded b m M) (hτ : 0 ≤ τ) (u : U) :
    |⟪uzawaErrorOp b τ u, u⟫_ℝ| ≤ max |1 - τ * m ^ 2| |1 - τ * M ^ 2| * ‖u‖ ^ 2 := by
  have hid : ⟪uzawaErrorOp b τ u, u⟫_ℝ = ‖u‖ ^ 2 - τ * ⟪uzawaGram b u, u⟫_ℝ := by
    rw [uzawaErrorOp_apply, inner_sub_left, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq]
  have hlow : (1 - τ * M ^ 2) * ‖u‖ ^ 2 ≤ ⟪uzawaErrorOp b τ u, u⟫_ℝ := by
    have hG := mul_le_mul_of_nonneg_left (hb.inner_uzawaGram_le_sq_mul_norm_sq u) hτ
    linarith
  have hhigh : ⟪uzawaErrorOp b τ u, u⟫_ℝ ≤ (1 - τ * m ^ 2) * ‖u‖ ^ 2 := by
    have hG := mul_le_mul_of_nonneg_left (hb.sq_mul_norm_sq_le_inner_uzawaGram u) hτ
    linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 : -(max |1 - τ * m ^ 2| |1 - τ * M ^ 2|) ≤ 1 - τ * M ^ 2 :=
      (neg_le_neg (le_max_right _ _)).trans (neg_abs_le _)
    have h1' := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖u‖)
    linarith
  · have h2 : 1 - τ * m ^ 2 ≤ max |1 - τ * m ^ 2| |1 - τ * M ^ 2| :=
      (le_abs_self _).trans (le_max_left _ _)
    exact hhigh.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖u‖))

/-- Operator-norm bound `‖uzawaErrorOp b τ‖ ≤ max |1 - τ * m ^ 2| |1 - τ * M ^ 2|` under
`IsInfSupBounded b m M` and `0 ≤ τ`, proved via polarization and the parallelogram law. -/
theorem norm_uzawaErrorOp_le {b : U →L[ℝ] StrongDual ℝ V} {m M τ : ℝ}
    (hb : IsInfSupBounded b m M) (hτ : 0 ≤ τ) :
    ‖uzawaErrorOp b τ‖ ≤ max |1 - τ * m ^ 2| |1 - τ * M ^ 2| := by
  set T := uzawaErrorOp b τ
  set γ := max |1 - τ * m ^ 2| |1 - τ * M ^ 2|
  have hγ_nn : 0 ≤ γ := le_max_of_le_left (abs_nonneg _)
  have hbilin : ∀ a c : U, 4 * ⟪T a, c⟫_ℝ ≤ 2 * γ * (‖a‖ ^ 2 + ‖c‖ ^ 2) := fun a c ↦ by
    have hpol : 4 * ⟪T a, c⟫_ℝ = ⟪T (a + c), a + c⟫_ℝ - ⟪T (a - c), a - c⟫_ℝ := by
      have hsym : ⟪T c, a⟫_ℝ = ⟪T a, c⟫_ℝ := by
        rw [inner_uzawaErrorOp_comm b τ c a, real_inner_comm]
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, hsym]
      ring
    have h1 : ⟪T (a + c), a + c⟫_ℝ ≤ γ * ‖a + c‖ ^ 2 :=
      (le_abs_self _).trans (abs_inner_uzawaErrorOp_le hb hτ (a + c))
    have h2 : -(γ * ‖a - c‖ ^ 2) ≤ ⟪T (a - c), a - c⟫_ℝ :=
      (neg_le_neg (abs_inner_uzawaErrorOp_le hb hτ (a - c))).trans (neg_abs_le _)
    have hpara : ‖a + c‖ ^ 2 + ‖a - c‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖c‖ ^ 2) := by
      rw [norm_add_sq_real, norm_sub_sq_real]
      ring
    nlinarith
  refine opNorm_le_bound T hγ_nn fun x ↦ ?_
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]
    exact mul_nonneg hγ_nn (norm_nonneg x)
  · have hx : x ≠ 0 := by
      intro hx0
      apply hTx
      rw [hx0, map_zero]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
    have hspec := hbilin (‖T x‖ • x) (‖x‖ • T x)
    have hlhs : ⟪T (‖T x‖ • x), ‖x‖ • T x⟫_ℝ = ‖x‖ * ‖T x‖ ^ 3 := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have hrhs : ‖‖T x‖ • x‖ ^ 2 + ‖‖x‖ • T x‖ ^ 2 = 2 * ‖x‖ ^ 2 * ‖T x‖ ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hTx_pos.le,
        Real.norm_of_nonneg hx_pos.le]
      ring
    rw [hlhs, hrhs] at hspec
    have hden_pos : 0 < 4 * ‖x‖ * ‖T x‖ ^ 2 := by positivity
    exact le_of_mul_le_mul_left (by linarith) hden_pos

end ErrorOperator

/-- Spectral step-size equivalence: for `0 < m ≤ M`,
`max |1 - τ * m ^ 2| |1 - τ * M ^ 2| < 1 ↔ 0 < τ ∧ τ < 2 / M ^ 2`. -/
theorem max_abs_one_sub_lt_one_iff {m M τ : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    max |1 - τ * m ^ 2| |1 - τ * M ^ 2| < 1 ↔ 0 < τ ∧ τ < 2 / M ^ 2 := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hm_sq : 0 < m ^ 2 := sq_pos_of_pos hm
  have hM_sq : 0 < M ^ 2 := sq_pos_of_pos hM
  have hsq_le : m ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hm.le hmM 2
  rw [max_lt_iff, abs_lt, abs_lt]
  constructor
  · rintro ⟨_, hM1, hM2⟩
    refine ⟨?_, ?_⟩
    · have hpos : 0 < τ * M ^ 2 := by linarith
      exact pos_of_mul_pos_left hpos hM_sq.le
    · rw [lt_div_iff₀ hM_sq]
      linarith
  · rintro ⟨hτ_pos, hτ_ub⟩
    have hτM : τ * M ^ 2 < 2 := (lt_div_iff₀ hM_sq).mp hτ_ub
    have hτm_pos : 0 < τ * m ^ 2 := mul_pos hτ_pos hm_sq
    have hτm_ub : τ * m ^ 2 ≤ τ * M ^ 2 := mul_le_mul_of_nonneg_left hsq_le hτ_pos.le
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [mul_pos hτ_pos hM_sq], by linarith⟩⟩

/-! ### 2. Doubly-Inexact Uzawa Convergence -/

section ResidualHelpers

variable {U V : Type*}
  [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private lemma rExact_sub_eq_neg_uzawaForward
    {b : U →L[ℝ] StrongDual ℝ V} {ℓ : StrongDual ℝ V} {rStar : V} {uStar : U}
    (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar)
    {u : U} {rExact : V}
    (hrExact : rExact = (InnerProductSpace.toDual ℝ V).symm (ℓ - b u)) :
    rExact - rStar = -uzawaForward b (u - uStar) := by
  rw [hrExact, hs.eq_toDual_symm, ← map_sub,
    show (ℓ - b u) - (ℓ - b uStar) = -(b (u - uStar)) by rw [map_sub]; abel,
    map_neg, uzawaForward_apply b]

private lemma norm_rExact_sub_le
    {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ} (hb : IsInfSupBounded b m M)
    {ℓ : StrongDual ℝ V} {rStar : V} {uStar : U}
    (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar)
    {u : U} {rExact : V}
    (hrExact : rExact = (InnerProductSpace.toDual ℝ V).symm (ℓ - b u)) :
    ‖rExact - rStar‖ ≤ M * ‖u - uStar‖ := by
  rw [rExact_sub_eq_neg_uzawaForward hs hrExact, norm_neg, norm_uzawaForward_apply b]
  exact hb.norm_apply_le (u - uStar)

private lemma norm_rApprox_sub_le
    {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ} (hb : IsInfSupBounded b m M)
    {ℓ : StrongDual ℝ V} {rStar : V} {uStar : U}
    (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar)
    {δ : ℝ} (hδ : 0 ≤ δ) {u : U} {rExact rApprox : V}
    (hrExact : rExact = (InnerProductSpace.toDual ℝ V).symm (ℓ - b u))
    (hrApprox : ‖rApprox - rExact‖ ≤ δ * ‖rExact - rStar‖) :
    ‖rApprox - rStar‖ ≤ M * (1 + δ) * ‖u - uStar‖ := by
  have hexact := norm_rExact_sub_le hb hs hrExact
  have htri : ‖rApprox - rStar‖ ≤ (1 + δ) * ‖rExact - rStar‖ := by
    calc ‖rApprox - rStar‖ ≤ ‖rApprox - rExact‖ + ‖rExact - rStar‖ :=
          norm_sub_le_norm_sub_add_norm_sub rApprox rExact rStar
      _ ≤ δ * ‖rExact - rStar‖ + ‖rExact - rStar‖ := add_le_add hrApprox le_rfl
      _ = (1 + δ) * ‖rExact - rStar‖ := by ring
  have h1δ : 0 ≤ 1 + δ := by linarith
  calc ‖rApprox - rStar‖ ≤ (1 + δ) * ‖rExact - rStar‖ := htri
    _ ≤ (1 + δ) * (M * ‖u - uStar‖) := mul_le_mul_of_nonneg_left hexact h1δ
    _ = M * (1 + δ) * ‖u - uStar‖ := by ring

end ResidualHelpers

section InexactConvergence

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- One-step primal error bound for the doubly-inexact Uzawa iteration. -/
theorem norm_sub_le_of_inexactUzawa_step
    {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ} (hb : IsInfSupBounded b m M)
    {ℓ : StrongDual ℝ V} {rStar : V} {uStar : U}
    (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar)
    {τ δ ε : ℝ} (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    {uApprox uMid : ℕ → U} {rExact rApprox : ℕ → V}
    (hrExact : ∀ k, rExact k = (InnerProductSpace.toDual ℝ V).symm (ℓ - b (uApprox k)))
    (huMid : ∀ k, uMid k = uApprox k + τ • uzawaAdjoint b (rApprox k))
    (hrApprox : ∀ k, ‖rApprox k - rExact k‖ ≤ δ * ‖rExact k - rStar‖)
    (huApprox : ∀ k, ‖uApprox (k + 1) - uMid k‖ ≤ ε * ‖uApprox k - uMid k‖)
    (k : ℕ) :
    ‖uApprox (k + 1) - uStar‖ ≤
      (‖uzawaErrorOp b τ‖ + τ * M ^ 2 * (δ + ε * (1 + δ))) * ‖uApprox k - uStar‖ := by
  have hr_exact_diff : rExact k - rStar = -uzawaForward b (uApprox k - uStar) :=
    rExact_sub_eq_neg_uzawaForward hs (hrExact k)
  have hmid_eq : uMid k - uStar =
      uzawaErrorOp b τ (uApprox k - uStar) + τ • uzawaAdjoint b (rApprox k - rExact k) := by
    have hr_decomp : rApprox k = (rApprox k - rExact k) + (rExact k - rStar) + rStar := by abel
    have hadj : uzawaAdjoint b (rExact k - rStar) = -uzawaGram b (uApprox k - uStar) := by
      rw [hr_exact_diff, map_neg, uzawaGram_apply b]
    rw [huMid k, hr_decomp, map_add, map_add, hs.uzawaAdjoint_eq_zero, add_zero, hadj,
      smul_add, smul_neg, uzawaErrorOp_apply]
    abel_nf
  have hnext_eq : uApprox (k + 1) - uStar =
      uzawaErrorOp b τ (uApprox k - uStar) + τ • uzawaAdjoint b (rApprox k - rExact k) +
        (uApprox (k + 1) - uMid k) := by
    rw [← hmid_eq]
    abel
  have hterm1 : ‖uzawaErrorOp b τ (uApprox k - uStar)‖ ≤
      ‖uzawaErrorOp b τ‖ * ‖uApprox k - uStar‖ :=
    (uzawaErrorOp b τ).le_opNorm (uApprox k - uStar)
  have hterm2 : ‖τ • uzawaAdjoint b (rApprox k - rExact k)‖ ≤
      τ * M ^ 2 * δ * ‖uApprox k - uStar‖ := by
    have hexact := norm_rExact_sub_le hb hs (hrExact k)
    calc ‖τ • uzawaAdjoint b (rApprox k - rExact k)‖
        = τ * ‖uzawaAdjoint b (rApprox k - rExact k)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hτ]
      _ ≤ τ * (M * ‖rApprox k - rExact k‖) :=
          mul_le_mul_of_nonneg_left (hb.norm_uzawaAdjoint_apply_le _) hτ
      _ ≤ τ * (M * (δ * ‖rExact k - rStar‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hrApprox k) hb.pos_right.le) hτ
      _ ≤ τ * (M * (δ * (M * ‖uApprox k - uStar‖))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexact hδ) hb.pos_right.le) hτ
      _ = τ * M ^ 2 * δ * ‖uApprox k - uStar‖ := by ring
  have hstep_mid : ‖uApprox k - uMid k‖ ≤ τ * M ^ 2 * (1 + δ) * ‖uApprox k - uStar‖ := by
    have hdiff : uApprox k - uMid k = -(τ • uzawaAdjoint b (rApprox k - rStar)) := by
      rw [huMid k, map_sub, hs.uzawaAdjoint_eq_zero, sub_zero]
      abel
    have hr_approx := norm_rApprox_sub_le hb hs hδ (hrExact k) (hrApprox k)
    calc ‖uApprox k - uMid k‖
        = τ * ‖uzawaAdjoint b (rApprox k - rStar)‖ := by
          rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hτ]
      _ ≤ τ * (M * ‖rApprox k - rStar‖) :=
          mul_le_mul_of_nonneg_left (hb.norm_uzawaAdjoint_apply_le _) hτ
      _ ≤ τ * (M * (M * (1 + δ) * ‖uApprox k - uStar‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hr_approx hb.pos_right.le) hτ
      _ = τ * M ^ 2 * (1 + δ) * ‖uApprox k - uStar‖ := by ring
  have hterm3 : ‖uApprox (k + 1) - uMid k‖ ≤
      τ * M ^ 2 * (ε * (1 + δ)) * ‖uApprox k - uStar‖ := by
    calc ‖uApprox (k + 1) - uMid k‖ ≤ ε * ‖uApprox k - uMid k‖ := huApprox k
      _ ≤ ε * (τ * M ^ 2 * (1 + δ) * ‖uApprox k - uStar‖) :=
          mul_le_mul_of_nonneg_left hstep_mid hε
      _ = τ * M ^ 2 * (ε * (1 + δ)) * ‖uApprox k - uStar‖ := by ring
  calc ‖uApprox (k + 1) - uStar‖
      ≤ ‖uzawaErrorOp b τ (uApprox k - uStar) + τ • uzawaAdjoint b (rApprox k - rExact k)‖ +
          ‖uApprox (k + 1) - uMid k‖ := by rw [hnext_eq]; exact norm_add_le _ _
    _ ≤ ‖uzawaErrorOp b τ (uApprox k - uStar)‖ +
          ‖τ • uzawaAdjoint b (rApprox k - rExact k)‖ + ‖uApprox (k + 1) - uMid k‖ :=
          add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖uzawaErrorOp b τ‖ * ‖uApprox k - uStar‖ + τ * M ^ 2 * δ * ‖uApprox k - uStar‖ +
          τ * M ^ 2 * (ε * (1 + δ)) * ‖uApprox k - uStar‖ :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = (‖uzawaErrorOp b τ‖ + τ * M ^ 2 * (δ + ε * (1 + δ))) * ‖uApprox k - uStar‖ := by ring

/-- Geometric primal error decay for the doubly-inexact Uzawa iteration. -/
theorem norm_sub_le_of_inexactUzawa
    {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ} (hb : IsInfSupBounded b m M)
    {ℓ : StrongDual ℝ V} {rStar : V} {uStar : U}
    (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar)
    {τ δ ε : ℝ} (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    {uApprox uMid : ℕ → U} {rExact rApprox : ℕ → V}
    (hrExact : ∀ k, rExact k = (InnerProductSpace.toDual ℝ V).symm (ℓ - b (uApprox k)))
    (huMid : ∀ k, uMid k = uApprox k + τ • uzawaAdjoint b (rApprox k))
    (hrApprox : ∀ k, ‖rApprox k - rExact k‖ ≤ δ * ‖rExact k - rStar‖)
    (huApprox : ∀ k, ‖uApprox (k + 1) - uMid k‖ ≤ ε * ‖uApprox k - uMid k‖)
    (k : ℕ) :
    ‖uApprox k - uStar‖ ≤
      (‖uzawaErrorOp b τ‖ + τ * M ^ 2 * (δ + ε * (1 + δ))) ^ k * ‖uApprox 0 - uStar‖ := by
  set θ := ‖uzawaErrorOp b τ‖ + τ * M ^ 2 * (δ + ε * (1 + δ))
  have hθ_nn : 0 ≤ θ := by
    have _hγ_nn : 0 ≤ ‖uzawaErrorOp b τ‖ := norm_nonneg _
    have _htol_nn : 0 ≤ δ + ε * (1 + δ) := by positivity
    have _hM_sq : 0 ≤ M ^ 2 := sq_nonneg M
    positivity
  induction k with
  | zero => simp
  | succ k ih =>
    calc ‖uApprox (k + 1) - uStar‖
        ≤ θ * ‖uApprox k - uStar‖ :=
          norm_sub_le_of_inexactUzawa_step hb hs hτ hδ hε hrExact huMid hrApprox huApprox k
      _ ≤ θ * (θ ^ k * ‖uApprox 0 - uStar‖) := mul_le_mul_of_nonneg_left ih hθ_nn
      _ = θ ^ (k + 1) * ‖uApprox 0 - uStar‖ := by rw [pow_succ']; ring

/-- **Convergence of the Doubly-Inexact Uzawa Method:** if `IsInfSupBounded b m M`, `(rStar, uStar)`
is a mixed residual saddle point, `0 < τ`, `0 ≤ δ`, `0 ≤ ε`, and the relative tolerances satisfy
`δ + ε * (1 + δ) < (1 - ‖uzawaErrorOp b τ‖) / (τ * M ^ 2)` (which also implies
`‖uzawaErrorOp b τ‖ < 1`), then `uApprox k → uStar` in `U` and `rApprox k → rStar` in `V`. -/
theorem tendsto_of_inexactUzawa
    {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ} (hb : IsInfSupBounded b m M)
    {ℓ : StrongDual ℝ V} {rStar : V} {uStar : U}
    (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar)
    {τ δ ε : ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    {uApprox uMid : ℕ → U} {rExact rApprox : ℕ → V}
    (hrExact : ∀ k, rExact k = (InnerProductSpace.toDual ℝ V).symm (ℓ - b (uApprox k)))
    (huMid : ∀ k, uMid k = uApprox k + τ • uzawaAdjoint b (rApprox k))
    (hrApprox : ∀ k, ‖rApprox k - rExact k‖ ≤ δ * ‖rExact k - rStar‖)
    (huApprox : ∀ k, ‖uApprox (k + 1) - uMid k‖ ≤ ε * ‖uApprox k - uMid k‖)
    (htol : δ + ε * (1 + δ) < (1 - ‖uzawaErrorOp b τ‖) / (τ * M ^ 2)) :
    Filter.Tendsto uApprox Filter.atTop (nhds uStar) ∧
      Filter.Tendsto rApprox Filter.atTop (nhds rStar) := by
  set θ := ‖uzawaErrorOp b τ‖ + τ * M ^ 2 * (δ + ε * (1 + δ))
  have hτM_pos : 0 < τ * M ^ 2 := mul_pos hτ (sq_pos_of_pos hb.pos_right)
  have hθ_nn : 0 ≤ θ := by
    have _hγ_nn : 0 ≤ ‖uzawaErrorOp b τ‖ := norm_nonneg _
    have _htol_nn : 0 ≤ δ + ε * (1 + δ) := by positivity
    positivity
  have hθ_lt : θ < 1 := by
    have hmul : (δ + ε * (1 + δ)) * (τ * M ^ 2) < 1 - ‖uzawaErrorOp b τ‖ :=
      (lt_div_iff₀ hτM_pos).mp htol
    linarith
  have hu_norm_tend : Filter.Tendsto (fun k ↦ ‖uApprox k - uStar‖) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun k ↦ norm_nonneg _)
      (fun k ↦ norm_sub_le_of_inexactUzawa hb hs hτ.le hδ hε hrExact huMid hrApprox huApprox k)
      ?_
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt
    simpa using hpow.mul_const ‖uApprox 0 - uStar‖
  have hu_tend : Filter.Tendsto uApprox Filter.atTop (nhds uStar) :=
    tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr hu_norm_tend)
  have hr_norm_tend : Filter.Tendsto (fun k ↦ ‖rApprox k - rStar‖) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun k ↦ norm_nonneg _)
      (fun k ↦ norm_rApprox_sub_le hb hs hδ (hrExact k) (hrApprox k)) ?_
    simpa using hu_norm_tend.const_mul (M * (1 + δ))
  have hr_tend : Filter.Tendsto rApprox Filter.atTop (nhds rStar) :=
    tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr hr_norm_tend)
  exact ⟨hu_tend, hr_tend⟩

/-- Doubly-inexact Uzawa convergence using the spectral step-size bound
`max |1 - τ * m ^ 2| |1 - τ * M ^ 2| < 1` (which implies `0 < τ < 2 / M ^ 2`). -/
theorem tendsto_of_inexactUzawa_of_stepSize
    {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ} (hb : IsInfSupBounded b m M)
    {ℓ : StrongDual ℝ V} {rStar : V} {uStar : U}
    (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar)
    {τ δ ε : ℝ} (hmax : max |1 - τ * m ^ 2| |1 - τ * M ^ 2| < 1)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    {uApprox uMid : ℕ → U} {rExact rApprox : ℕ → V}
    (hrExact : ∀ k, rExact k = (InnerProductSpace.toDual ℝ V).symm (ℓ - b (uApprox k)))
    (huMid : ∀ k, uMid k = uApprox k + τ • uzawaAdjoint b (rApprox k))
    (hrApprox : ∀ k, ‖rApprox k - rExact k‖ ≤ δ * ‖rExact k - rStar‖)
    (huApprox : ∀ k, ‖uApprox (k + 1) - uMid k‖ ≤ ε * ‖uApprox k - uMid k‖)
    (htol : δ + ε * (1 + δ) < (1 - max |1 - τ * m ^ 2| |1 - τ * M ^ 2|) / (τ * M ^ 2)) :
    Filter.Tendsto uApprox Filter.atTop (nhds uStar) ∧
      Filter.Tendsto rApprox Filter.atTop (nhds rStar) := by
  have hτ : 0 < τ := ((max_abs_one_sub_lt_one_iff hb.pos_left hb.le).mp hmax).1
  have hγ : ‖uzawaErrorOp b τ‖ ≤ max |1 - τ * m ^ 2| |1 - τ * M ^ 2| :=
    norm_uzawaErrorOp_le hb hτ.le
  have hτM_pos : 0 < τ * M ^ 2 := mul_pos hτ (sq_pos_of_pos hb.pos_right)
  have htol' : δ + ε * (1 + δ) < (1 - ‖uzawaErrorOp b τ‖) / (τ * M ^ 2) :=
    htol.trans_le (div_le_div_of_nonneg_right (sub_le_sub_left hγ 1) hτM_pos.le)
  exact tendsto_of_inexactUzawa hb hs hτ hδ hε hrExact huMid hrApprox huApprox htol'

/-- Specialization of doubly-inexact Uzawa convergence when `rStar = 0`, simplifying the residual
tolerance hypothesis to `‖rApprox k - rExact k‖ ≤ δ * ‖rExact k‖`. -/
theorem tendsto_of_inexactUzawa_of_residual_eq_zero
    {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ} (hb : IsInfSupBounded b m M)
    {ℓ : StrongDual ℝ V} {uStar : U}
    (hs : IsMixedResidualSaddlePoint b ℓ (0 : V) uStar)
    {τ δ ε : ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    {uApprox uMid : ℕ → U} {rExact rApprox : ℕ → V}
    (hrExact : ∀ k, rExact k = (InnerProductSpace.toDual ℝ V).symm (ℓ - b (uApprox k)))
    (huMid : ∀ k, uMid k = uApprox k + τ • uzawaAdjoint b (rApprox k))
    (hrApprox : ∀ k, ‖rApprox k - rExact k‖ ≤ δ * ‖rExact k‖)
    (huApprox : ∀ k, ‖uApprox (k + 1) - uMid k‖ ≤ ε * ‖uApprox k - uMid k‖)
    (htol : δ + ε * (1 + δ) < (1 - ‖uzawaErrorOp b τ‖) / (τ * M ^ 2)) :
    Filter.Tendsto uApprox Filter.atTop (nhds uStar) ∧
      Filter.Tendsto rApprox Filter.atTop (nhds (0 : V)) :=
  tendsto_of_inexactUzawa hb hs hτ hδ hε hrExact huMid
    (fun k ↦ by simpa only [sub_zero] using hrApprox k) huApprox htol

/-- Specialization of doubly-inexact Uzawa convergence under `b.IsAdjointNondegenerate`, where
the saddle-point residual vanishes (`rStar = 0`) and the residual tolerance simplifies to
`‖rApprox k - rExact k‖ ≤ δ * ‖rExact k‖`. -/
theorem tendsto_of_inexactUzawa_of_isAdjointNondegenerate
    {b : U →L[ℝ] StrongDual ℝ V} (hnd : b.IsAdjointNondegenerate)
    {m M : ℝ} (hb : IsInfSupBounded b m M)
    {ℓ : StrongDual ℝ V} {rStar : V} {uStar : U}
    (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar)
    {τ δ ε : ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    {uApprox uMid : ℕ → U} {rExact rApprox : ℕ → V}
    (hrExact : ∀ k, rExact k = (InnerProductSpace.toDual ℝ V).symm (ℓ - b (uApprox k)))
    (huMid : ∀ k, uMid k = uApprox k + τ • uzawaAdjoint b (rApprox k))
    (hrApprox : ∀ k, ‖rApprox k - rExact k‖ ≤ δ * ‖rExact k‖)
    (huApprox : ∀ k, ‖uApprox (k + 1) - uMid k‖ ≤ ε * ‖uApprox k - uMid k‖)
    (htol : δ + ε * (1 + δ) < (1 - ‖uzawaErrorOp b τ‖) / (τ * M ^ 2)) :
    Filter.Tendsto uApprox Filter.atTop (nhds uStar) ∧
      Filter.Tendsto rApprox Filter.atTop (nhds (0 : V)) := by
  have hr0 : rStar = 0 := isMixedResidualSaddlePoint_fst_eq_zero_of_isAdjointNondegenerate hnd hs
  rw [hr0] at hs
  exact tendsto_of_inexactUzawa_of_residual_eq_zero hb hs hτ hδ hε hrExact huMid hrApprox
    huApprox htol

end InexactConvergence

/-! ### 3. Domain-Authentic Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `diagInfSupWitness` (`EuclideanSpace ℝ (Fin 2)` with `m = 1 < 2 = M`):
the doubly-inexact Uzawa method with `τ = 2 / 5`, `δ = 1 / 10`, and `ε = 1 / 10` admits a concrete
convergent trajectory with strictly positive tolerances and nonzero solution `uStar`. -/
theorem exists_inexactUzawa_diagInfSupWitness :
    ∃ (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (uStar : EuclideanSpace ℝ (Fin 2))
      (uApprox uMid : ℕ → EuclideanSpace ℝ (Fin 2))
      (rExact rApprox : ℕ → EuclideanSpace ℝ (Fin 2)),
      diagInfSupWitness.IsAdjointNondegenerate ∧
        IsInfSupBounded diagInfSupWitness 1 2 ∧
        IsMixedResidualSaddlePoint diagInfSupWitness ℓ 0 uStar ∧
        uStar ≠ 0 ∧ uApprox 0 ≠ uStar ∧
        max |1 - (2 / 5 : ℝ) * 1 ^ 2| |1 - (2 / 5 : ℝ) * 2 ^ 2| < 1 ∧
        (1 / 10 : ℝ) + (1 / 10 : ℝ) * (1 + (1 / 10 : ℝ)) <
          (1 - max |1 - (2 / 5 : ℝ) * 1 ^ 2| |1 - (2 / 5 : ℝ) * 2 ^ 2|) /
            ((2 / 5 : ℝ) * 2 ^ 2) ∧
        (∀ k, rExact k = (InnerProductSpace.toDual ℝ _).symm (ℓ - diagInfSupWitness (uApprox k))) ∧
        (∀ k, uMid k = uApprox k + (2 / 5 : ℝ) • uzawaAdjoint diagInfSupWitness (rApprox k)) ∧
        (∀ k, ‖rApprox k - rExact k‖ ≤ (1 / 10 : ℝ) * ‖rExact k‖) ∧
        (∀ k, ‖uApprox (k + 1) - uMid k‖ ≤ (1 / 10 : ℝ) * ‖uApprox k - uMid k‖) ∧
        Filter.Tendsto uApprox Filter.atTop (nhds uStar) ∧
        Filter.Tendsto rApprox Filter.atTop (nhds (0 : EuclideanSpace ℝ (Fin 2))) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := diagInfSupWitness e₀
  let τ : ℝ := 2 / 5
  let δ : ℝ := 1 / 10
  let ε : ℝ := 1 / 10
  let rE : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ (InnerProductSpace.toDual ℝ _).symm (ℓ - diagInfSupWitness u)
  let rA : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ (1 + δ) • rE u
  let uM : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ u + τ • uzawaAdjoint diagInfSupWitness (rA u)
  let uStep : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ uM u + ε • (u - uM u)
  let uApprox : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec 0 (fun _ u ↦ uStep u)
  let rExact : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ rE (uApprox k)
  let rApprox : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ rA (uApprox k)
  let uMid : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ uM (uApprox k)
  have hs : IsMixedResidualSaddlePoint diagInfSupWitness ℓ 0 e₀ := by
    rw [isMixedResidualSaddlePoint_iff]
    refine ⟨fun v ↦ ?_, fun w ↦ by simp⟩
    simp [ℓ]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ) = 0 := by simpa [e₀] using congr($h0 0)
    exact one_ne_zero h1
  have hmax : max |1 - τ * 1 ^ 2| |1 - τ * 2 ^ 2| < 1 := by norm_num [τ]
  have htol : δ + ε * (1 + δ) < (1 - max |1 - τ * 1 ^ 2| |1 - τ * 2 ^ 2|) / (τ * 2 ^ 2) := by
    norm_num [τ, δ, ε]
  have hrExact_eq : ∀ k,
      rExact k = (InnerProductSpace.toDual ℝ _).symm (ℓ - diagInfSupWitness (uApprox k)) :=
    fun _ ↦ rfl
  have huMid_eq : ∀ k,
      uMid k = uApprox k + τ • uzawaAdjoint diagInfSupWitness (rApprox k) :=
    fun _ ↦ rfl
  have hrApprox_le : ∀ k, ‖rApprox k - rExact k‖ ≤ δ * ‖rExact k‖ := fun k ↦ by
    have hsub : rApprox k - rExact k = δ • rExact k := by
      dsimp [rApprox, rExact, rA]
      rw [add_smul, one_smul]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num [δ])]
  have huApprox_le : ∀ k, ‖uApprox (k + 1) - uMid k‖ ≤ ε * ‖uApprox k - uMid k‖ := fun k ↦ by
    have hsub : uApprox (k + 1) - uMid k = ε • (uApprox k - uMid k) := by
      change uStep (uApprox k) - uM (uApprox k) = ε • (uApprox k - uM (uApprox k))
      dsimp [uStep]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num [ε])]
  have htend := tendsto_of_inexactUzawa_of_stepSize
    diagInfSupWitness_isInfSupBounded hs hmax (by norm_num [δ]) (by norm_num [ε])
    hrExact_eq huMid_eq (fun k ↦ by simpa only [sub_zero] using hrApprox_le k) huApprox_le htol
  exact ⟨ℓ, e₀, uApprox, uMid, rExact, rApprox,
    diagInfSupWitness_isAdjointNondegenerate, diagInfSupWitness_isInfSupBounded, hs,
    he₀_ne, Ne.symm he₀_ne, hmax, htol, hrExact_eq, huMid_eq, hrApprox_le, huApprox_le,
    htend.1, htend.2⟩

/-- Sharpness witness for `max_abs_one_sub_lt_one_iff`: at the boundary step size `τ = 2 / M ^ 2`
(with `m = 1`, `M = 2`), the spectral contraction bound fails
(`¬ max |1 - τ * m ^ 2| |1 - τ * M ^ 2| < 1`). -/
theorem not_max_abs_one_sub_lt_one_at_two_div_sq :
    ¬ max |1 - (2 / (2 : ℝ) ^ 2) * 1 ^ 2| |1 - (2 / (2 : ℝ) ^ 2) * 2 ^ 2| < 1 := by
  norm_num

end Witnesses

end PaperLib.ContinuousLinearMap

end
