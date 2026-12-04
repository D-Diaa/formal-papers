module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Uzawa.Defs

/-!
# Exact Uzawa Iteration and Convergence

Operator, variational, and Double Ritz formulations of the exact Uzawa iteration in real Hilbert
spaces together with global geometric convergence under two-sided inf–sup and continuity bounds:

1. **Exact Uzawa operators and iteration**: `exactUzawaResidual`, `exactUzawaPrimal`,
   `exactUzawaStep`, and `exactUzawaSeq` with `_def`, `@[simp, grind =] *_apply`, variational
   characterizations, Double Ritz minimization equivalences, and the fixed-point equivalence
   with `IsMixedResidualSaddlePoint`.
2. **Exact Uzawa convergence**: stepwise energy identity and inequality, contraction constant
   bounds on `0 < τ < 2 / M ^ 2`, geometric error decay (`norm_sub_le_of_exactUzawa`,
   `norm_residual_sub_le_of_exactUzawa`), and convergence in `U` and `V` (`tendsto_of_exactUzawa`,
   `tendsto_exactUzawaSeq`, `existsUnique_limit_exactUzawaSeq`).

## Main definitions

- `PaperLib.ContinuousLinearMap.exactUzawaResidual`,
  `PaperLib.ContinuousLinearMap.exactUzawaPrimal`,
  `PaperLib.ContinuousLinearMap.exactUzawaStep`,
  `PaperLib.ContinuousLinearMap.exactUzawaSeq`.

## Main results

- `PaperLib.ContinuousLinearMap.exactUzawaResidual_iff_variational`,
  `PaperLib.ContinuousLinearMap.exactUzawaPrimal_iff_variational`,
  `PaperLib.ContinuousLinearMap.exactUzawaStep_iff_variational`,
  `PaperLib.ContinuousLinearMap.exactUzawaResidual_iff_isMin_residualRitzEnergy`,
  `PaperLib.ContinuousLinearMap.exactUzawaPrimal_iff_isMin_primalRitzEnergy`,
  `PaperLib.ContinuousLinearMap.exactUzawaStep_iff_isMin_doubleRitz`,
  `PaperLib.ContinuousLinearMap.isMixedResidualSaddlePoint_iff_exactUzawa`,
  `PaperLib.ContinuousLinearMap.isMixedResidualSaddlePoint_iff_exactUzawaStep`.
- `PaperLib.ContinuousLinearMap.norm_exactUzawaPrimal_sub_sq_eq`,
  `PaperLib.ContinuousLinearMap.norm_exactUzawaPrimal_sub_sq_le`,
  `PaperLib.ContinuousLinearMap.two_mul_sub_sq_mul_sq_pos`,
  `PaperLib.ContinuousLinearMap.exactUzawa_contractionSq_bounds`,
  `PaperLib.ContinuousLinearMap.exactUzawa_contraction_bounds`,
  `PaperLib.ContinuousLinearMap.norm_sub_sq_le_of_exactUzawa_step`,
  `PaperLib.ContinuousLinearMap.norm_sub_sq_le_contraction_of_exactUzawa_step`,
  `PaperLib.ContinuousLinearMap.norm_sub_sq_le_of_exactUzawa`,
  `PaperLib.ContinuousLinearMap.norm_sub_le_of_exactUzawa`,
  `PaperLib.ContinuousLinearMap.norm_residual_sub_le_of_exactUzawa`,
  `PaperLib.ContinuousLinearMap.tendsto_of_exactUzawa`,
  `PaperLib.ContinuousLinearMap.norm_exactUzawaSeq_sub_le`,
  `PaperLib.ContinuousLinearMap.norm_exactUzawaResidual_sub_le`,
  `PaperLib.ContinuousLinearMap.tendsto_exactUzawaSeq`,
  `PaperLib.ContinuousLinearMap.existsUnique_limit_exactUzawaSeq`.

## References

- J. H. Bramble, J. E. Pasciak, and A. T. Vassilev, *Analysis of the inexact Uzawa algorithm for
  saddle point problems*, SIAM J. Numer. Anal. 34 (1997), 1072--1092,
  `doi:10.1137/s0036142994273343`.
- H. C. Elman and G. H. Golub, *Inexact and preconditioned Uzawa algorithms for saddle point
  problems*, SIAM J. Numer. Anal. 31 (1994), 1645--1661, `doi:10.1137/0731085`.
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
  `doi:10.1137/1.9780898718003`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### 1. Exact Uzawa Residual, Primal Step, and Sequence -/

section TestHilbert

variable {U V : Type*}
  [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Exact Uzawa residual update `r = R_V⁻¹ (ℓ - b u)` solving the residual Riesz problem. -/
def exactUzawaResidual (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (u : U) : V :=
  (InnerProductSpace.toDual ℝ V).symm (ℓ - b u)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.exactUzawaResidual`. -/
lemma exactUzawaResidual_def (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) :
    exactUzawaResidual b ℓ = fun u ↦ (InnerProductSpace.toDual ℝ V).symm (ℓ - b u) := by rfl

/-- Evaluation formula for `PaperLib.ContinuousLinearMap.exactUzawaResidual`. -/
@[simp, grind =]
lemma exactUzawaResidual_apply (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (u : U) :
    exactUzawaResidual b ℓ u = (InnerProductSpace.toDual ℝ V).symm (ℓ - b u) := by rfl

/-- Inner-product identity `⟪exactUzawaResidual b ℓ u, v⟫_ℝ = ℓ v - b u v`. -/
theorem inner_exactUzawaResidual (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V)
    (u : U) (v : V) :
    ⟪exactUzawaResidual b ℓ u, v⟫_ℝ = ℓ v - b u v := by
  rw [exactUzawaResidual_apply, InnerProductSpace.toDual_symm_apply, sub_apply]

/-- Variational characterization of the exact Uzawa residual update `r = R_V⁻¹ (ℓ - b u)`. -/
theorem exactUzawaResidual_iff_variational (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V)
    (u : U) (r : V) :
    r = exactUzawaResidual b ℓ u ↔ ∀ v : V, ⟪r, v⟫_ℝ = ℓ v - b u v := by
  refine ⟨fun hr v ↦ ?_, fun hv ↦ ext_inner_right ℝ fun v ↦ ?_⟩
  · rw [hr, inner_exactUzawaResidual b]
  · rw [hv v, inner_exactUzawaResidual b]

/-- Double Ritz equivalence for the residual step: `r` equals `exactUzawaResidual b ℓ u` if and
only if `r` globally minimizes `residualRitzEnergy b ℓ u`. -/
theorem exactUzawaResidual_iff_isMin_residualRitzEnergy (b : U →L[ℝ] StrongDual ℝ V)
    (ℓ : StrongDual ℝ V) (u : U) (r : V) :
    r = exactUzawaResidual b ℓ u ↔
      ∀ ρ : V, residualRitzEnergy b ℓ u r ≤ residualRitzEnergy b ℓ u ρ := by
  rw [exactUzawaResidual_apply, (residualRitzEnergy_isMin_iff_eq b ℓ u r).symm]

/-- Relation between `exactUzawaResidual` and `uzawaForward` at two primal points:
`exactUzawaResidual b ℓ u₁ - exactUzawaResidual b ℓ u₂ = -uzawaForward b (u₁ - u₂)`. -/
theorem exactUzawaResidual_sub_exactUzawaResidual (b : U →L[ℝ] StrongDual ℝ V)
    (ℓ : StrongDual ℝ V) (u₁ u₂ : U) :
    exactUzawaResidual b ℓ u₁ - exactUzawaResidual b ℓ u₂ = -uzawaForward b (u₁ - u₂) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_sub_left, inner_exactUzawaResidual b, inner_exactUzawaResidual b, inner_neg_left,
    inner_uzawaForward b, map_sub, sub_apply]
  ring

end TestHilbert

section BothHilbert

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Exact Uzawa primal update `u + τ • uzawaAdjoint b (exactUzawaResidual b ℓ u)`. -/
def exactUzawaPrimal (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (τ : ℝ) (u : U) : U :=
  u + τ • uzawaAdjoint b (exactUzawaResidual b ℓ u)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.exactUzawaPrimal`. -/
lemma exactUzawaPrimal_def (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (τ : ℝ) :
    exactUzawaPrimal b ℓ τ = fun u ↦ u + τ • uzawaAdjoint b (exactUzawaResidual b ℓ u) := by
  rfl

/-- Evaluation formula for `PaperLib.ContinuousLinearMap.exactUzawaPrimal`. -/
@[simp, grind =]
lemma exactUzawaPrimal_apply (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (τ : ℝ)
    (u : U) :
    exactUzawaPrimal b ℓ τ u = u + τ • uzawaAdjoint b (exactUzawaResidual b ℓ u) := by rfl

/-- Coupled one-step exact Uzawa map `(exactUzawaResidual b ℓ u, exactUzawaPrimal b ℓ τ u)`. -/
def exactUzawaStep (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (τ : ℝ) (u : U) :
    V × U :=
  (exactUzawaResidual b ℓ u, exactUzawaPrimal b ℓ τ u)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.exactUzawaStep`. -/
lemma exactUzawaStep_def (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (τ : ℝ) :
    exactUzawaStep b ℓ τ = fun u ↦ (exactUzawaResidual b ℓ u, exactUzawaPrimal b ℓ τ u) := by
  rfl

/-- Evaluation formula for `PaperLib.ContinuousLinearMap.exactUzawaStep`. -/
@[simp, grind =]
lemma exactUzawaStep_apply (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (τ : ℝ) (u : U) :
    exactUzawaStep b ℓ τ u = (exactUzawaResidual b ℓ u, exactUzawaPrimal b ℓ τ u) := by rfl

/-- First projection of `exactUzawaStep`: the residual update `exactUzawaResidual b ℓ u`. -/
lemma exactUzawaStep_fst (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (τ : ℝ) (u : U) :
    (exactUzawaStep b ℓ τ u).1 = exactUzawaResidual b ℓ u := by rfl

/-- Second projection of `exactUzawaStep`: the primal update `exactUzawaPrimal b ℓ τ u`. -/
lemma exactUzawaStep_snd (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (τ : ℝ) (u : U) :
    (exactUzawaStep b ℓ τ u).2 = exactUzawaPrimal b ℓ τ u := by rfl

/-- Exact Uzawa primal sequence `k ↦ (exactUzawaPrimal b ℓ τ)^[k] u₀`. -/
def exactUzawaSeq (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (τ : ℝ) (u₀ : U) :
    ℕ → U :=
  fun k ↦ (exactUzawaPrimal b ℓ τ)^[k] u₀

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.exactUzawaSeq`. -/
lemma exactUzawaSeq_def (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (τ : ℝ) (u₀ : U) :
    exactUzawaSeq b ℓ τ u₀ = fun k ↦ (exactUzawaPrimal b ℓ τ)^[k] u₀ := by rfl

/-- Iterate evaluation formula for `PaperLib.ContinuousLinearMap.exactUzawaSeq`. -/
lemma exactUzawaSeq_apply (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (τ : ℝ) (u₀ : U)
    (k : ℕ) :
    exactUzawaSeq b ℓ τ u₀ k = (exactUzawaPrimal b ℓ τ)^[k] u₀ := by rfl

/-- Initial value `exactUzawaSeq b ℓ τ u₀ 0 = u₀`. -/
@[simp, grind =]
lemma exactUzawaSeq_zero (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (τ : ℝ) (u₀ : U) :
    exactUzawaSeq b ℓ τ u₀ 0 = u₀ := by rfl

/-- Recurrence relation `exactUzawaSeq b ℓ τ u₀ (k + 1) = exactUzawaPrimal b ℓ τ (u_k)`. -/
@[simp, grind =]
lemma exactUzawaSeq_succ (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (τ : ℝ) (u₀ : U)
    (k : ℕ) :
    exactUzawaSeq b ℓ τ u₀ (k + 1) = exactUzawaPrimal b ℓ τ (exactUzawaSeq b ℓ τ u₀ k) := by
  rw [exactUzawaSeq_apply, Function.iterate_succ_apply', exactUzawaSeq_apply]

/-- Inner-product characterization of `exactUzawaPrimal b ℓ τ u`. -/
theorem inner_exactUzawaPrimal (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (τ : ℝ)
    (u w : U) :
    ⟪exactUzawaPrimal b ℓ τ u, w⟫_ℝ = ⟪u, w⟫_ℝ + τ * b w (exactUzawaResidual b ℓ u) := by
  rw [exactUzawaPrimal_apply, inner_add_left, inner_smul_left, conj_trivial,
    inner_uzawaAdjoint_left b]

/-- Variational characterization of the exact Uzawa primal update. -/
theorem exactUzawaPrimal_iff_variational (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V)
    (τ : ℝ) (u uNext : U) :
    uNext = exactUzawaPrimal b ℓ τ u ↔
      ∀ w : U, ⟪uNext, w⟫_ℝ = ⟪u, w⟫_ℝ + τ * b w (exactUzawaResidual b ℓ u) := by
  refine ⟨fun hu w ↦ ?_, fun hw ↦ ext_inner_right ℝ fun w ↦ ?_⟩
  · rw [hu, inner_exactUzawaPrimal b]
  · rw [hw w, inner_exactUzawaPrimal b]

/-- Coupled variational characterization of `exactUzawaStep`. -/
theorem exactUzawaStep_iff_variational (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V)
    (τ : ℝ) (u : U) (r : V) (uNext : U) :
    (r, uNext) = exactUzawaStep b ℓ τ u ↔
      (∀ v : V, ⟪r, v⟫_ℝ = ℓ v - b u v) ∧
        ∀ w : U, ⟪uNext, w⟫_ℝ = ⟪u, w⟫_ℝ + τ * b w r := by
  rw [exactUzawaStep_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨hr, hu⟩
    refine ⟨(exactUzawaResidual_iff_variational b ℓ u r).mp hr, ?_⟩
    rw [hr]
    exact (exactUzawaPrimal_iff_variational b ℓ τ u uNext).mp hu
  · rintro ⟨hr, hu⟩
    have hr' : r = exactUzawaResidual b ℓ u := (exactUzawaResidual_iff_variational b ℓ u r).mpr hr
    refine ⟨hr', (exactUzawaPrimal_iff_variational b ℓ τ u uNext).mpr ?_⟩
    rwa [← hr']

/-- Double Ritz equivalence for the primal step: `uNext` equals `exactUzawaPrimal b ℓ τ u` if and
only if `uNext` globally minimizes `primalRitzEnergy b τ u (exactUzawaResidual b ℓ u)`. -/
theorem exactUzawaPrimal_iff_isMin_primalRitzEnergy (b : U →L[ℝ] StrongDual ℝ V)
    (ℓ : StrongDual ℝ V) (τ : ℝ) (u uNext : U) :
    uNext = exactUzawaPrimal b ℓ τ u ↔
      ∀ w : U,
        primalRitzEnergy b τ u (exactUzawaResidual b ℓ u) uNext ≤
          primalRitzEnergy b τ u (exactUzawaResidual b ℓ u) w := by
  rw [exactUzawaPrimal_apply,
    (primalRitzEnergy_isMin_iff_eq_uzawaAdjoint b τ u (exactUzawaResidual b ℓ u) uNext).symm]

/-- Coupled Double Ritz minimization equivalence for `exactUzawaStep`. -/
theorem exactUzawaStep_iff_isMin_doubleRitz (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V)
    (τ : ℝ) (u : U) (r : V) (uNext : U) :
    (r, uNext) = exactUzawaStep b ℓ τ u ↔
      (∀ ρ : V, residualRitzEnergy b ℓ u r ≤ residualRitzEnergy b ℓ u ρ) ∧
        ∀ w : U, primalRitzEnergy b τ u r uNext ≤ primalRitzEnergy b τ u r w := by
  rw [exactUzawaStep_apply, Prod.mk.injEq,
    ← exactUzawaResidual_iff_isMin_residualRitzEnergy b ℓ u r,
    primalRitzEnergy_isMin_iff_eq_uzawaAdjoint b τ u r uNext]
  constructor
  · rintro ⟨hr, hu⟩
    refine ⟨hr, ?_⟩
    rwa [hr, ← exactUzawaPrimal_apply]
  · rintro ⟨hr, hu⟩
    refine ⟨hr, ?_⟩
    rw [exactUzawaPrimal_apply, ← hr]
    exact hu

/-- Mixed residual saddle-point characterization as a fixed point of the exact Uzawa update for
any `τ ≠ 0`. -/
theorem isMixedResidualSaddlePoint_iff_exactUzawa (b : U →L[ℝ] StrongDual ℝ V)
    (ℓ : StrongDual ℝ V) {τ : ℝ} (hτ : τ ≠ 0) (r : V) (u : U) :
    IsMixedResidualSaddlePoint b ℓ r u ↔
      r = exactUzawaResidual b ℓ u ∧ exactUzawaPrimal b ℓ τ u = u := by
  constructor
  · intro h
    have hr : r = exactUzawaResidual b ℓ u := by
      rw [exactUzawaResidual_apply]
      exact h.eq_toDual_symm
    refine ⟨hr, ?_⟩
    rw [exactUzawaPrimal_apply, ← hr, h.uzawaAdjoint_eq_zero, smul_zero, add_zero]
  · rintro ⟨hr, hu⟩
    have hadj_smul : τ • uzawaAdjoint b r = 0 := by
      have hu' : u + τ • uzawaAdjoint b r = u := by
        simpa [exactUzawaPrimal_apply, hr] using hu
      exact add_eq_left.mp hu'
    have hadj : uzawaAdjoint b r = 0 := (smul_eq_zero.mp hadj_smul).resolve_left hτ
    rw [isMixedResidualSaddlePoint_iff]
    refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
    · have hrv : ⟪r, v⟫_ℝ = ℓ v - b u v := by
        rw [hr, inner_exactUzawaResidual b]
      linarith
    · rw [← inner_uzawaAdjoint_left b r w, hadj, inner_zero_left]

/-- Paired `exactUzawaStep` fixed-point characterization of `IsMixedResidualSaddlePoint`. -/
theorem isMixedResidualSaddlePoint_iff_exactUzawaStep (b : U →L[ℝ] StrongDual ℝ V)
    (ℓ : StrongDual ℝ V) {τ : ℝ} (hτ : τ ≠ 0) (r : V) (u : U) :
    IsMixedResidualSaddlePoint b ℓ r u ↔ exactUzawaStep b ℓ τ u = (r, u) := by
  rw [isMixedResidualSaddlePoint_iff_exactUzawa b ℓ hτ r u, exactUzawaStep_apply, Prod.mk.injEq,
    eq_comm (a := exactUzawaResidual b ℓ u) (b := r)]

/-- Stationarity of `exactUzawaSeq` initialized at a mixed residual saddle point `uStar`. -/
theorem exactUzawaSeq_eq_of_isMixedResidualSaddlePoint (b : U →L[ℝ] StrongDual ℝ V)
    (ℓ : StrongDual ℝ V) (τ : ℝ) {rStar : V} {uStar : U}
    (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar) (k : ℕ) :
    exactUzawaSeq b ℓ τ uStar k = uStar := by
  have hstep : exactUzawaPrimal b ℓ τ uStar = uStar := by
    have hr : rStar = exactUzawaResidual b ℓ uStar := by
      rw [exactUzawaResidual_apply]
      exact hs.eq_toDual_symm
    rw [exactUzawaPrimal_apply, ← hr, hs.uzawaAdjoint_eq_zero, smul_zero, add_zero]
  induction k with
  | zero => exact exactUzawaSeq_zero b ℓ τ uStar
  | succ k ih => rw [exactUzawaSeq_succ b, ih, hstep]

/-- Exact one-step squared-norm energy identity around a mixed residual saddle point
`(rStar, uStar)` for the operator exact Uzawa step. -/
theorem norm_exactUzawaPrimal_sub_sq_eq (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V)
    (τ : ℝ) {rStar : V} {uStar : U} (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar)
    (u : U) :
    ‖exactUzawaPrimal b ℓ τ u - uStar‖ ^ 2 =
      ‖u - uStar‖ ^ 2 - 2 * τ * ‖exactUzawaResidual b ℓ u - rStar‖ ^ 2 +
        τ ^ 2 * ‖uzawaAdjoint b (exactUzawaResidual b ℓ u - rStar)‖ ^ 2 := by
  set rDiff : V := exactUzawaResidual b ℓ u - rStar
  have hdiff : exactUzawaPrimal b ℓ τ u - uStar = (u - uStar) + τ • uzawaAdjoint b rDiff := by
    rw [exactUzawaPrimal_apply]
    have hadj : uzawaAdjoint b (exactUzawaResidual b ℓ u) = uzawaAdjoint b rDiff := by
      simp [rDiff, map_sub, hs.uzawaAdjoint_eq_zero]
    rw [hadj]
    abel
  have hcross : ⟪u - uStar, uzawaAdjoint b rDiff⟫_ℝ = -‖rDiff‖ ^ 2 := by
    rw [inner_uzawaAdjoint_right b]
    have hinner : ⟪rDiff, rDiff⟫_ℝ = -b (u - uStar) rDiff := by
      have hb_sub : b (u - uStar) rDiff = b u rDiff - b uStar rDiff := by
        rw [b.map_sub, sub_apply]
      rw [inner_sub_left, inner_exactUzawaResidual b, hb_sub]
      linarith [hs.residual_eq rDiff]
    rw [real_inner_self_eq_norm_sq] at hinner
    linarith
  have hsmul : ‖τ • uzawaAdjoint b rDiff‖ ^ 2 = τ ^ 2 * ‖uzawaAdjoint b rDiff‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hdiff, norm_add_sq_real, inner_smul_right, hcross, hsmul]
  ring

/-- One-step squared-norm energy inequality around a mixed residual saddle point `(rStar, uStar)`
for the operator exact Uzawa step under `IsInfSupBounded b m M`. -/
theorem norm_exactUzawaPrimal_sub_sq_le {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ}
    (hb : IsInfSupBounded b m M) (ℓ : StrongDual ℝ V) (τ : ℝ) {rStar : V} {uStar : U}
    (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar) (u : U) :
    ‖exactUzawaPrimal b ℓ τ u - uStar‖ ^ 2 ≤
      ‖u - uStar‖ ^ 2 - (2 * τ - τ ^ 2 * M ^ 2) * ‖exactUzawaResidual b ℓ u - rStar‖ ^ 2 := by
  have heq := norm_exactUzawaPrimal_sub_sq_eq b ℓ τ hs u
  have hadj := hb.norm_uzawaAdjoint_apply_le (exactUzawaResidual b ℓ u - rStar)
  have hsq : ‖uzawaAdjoint b (exactUzawaResidual b ℓ u - rStar)‖ ^ 2 ≤
      M ^ 2 * ‖exactUzawaResidual b ℓ u - rStar‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hadj 2
    linarith
  have hmul : τ ^ 2 * ‖uzawaAdjoint b (exactUzawaResidual b ℓ u - rStar)‖ ^ 2 ≤
      τ ^ 2 * (M ^ 2 * ‖exactUzawaResidual b ℓ u - rStar‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hsq (sq_nonneg τ)
  linarith

end BothHilbert

/-! ### 2. Contraction Constants and Exact Uzawa Convergence -/

section ContractionBounds

/-- Positivity of `2 * τ - τ ^ 2 * M ^ 2` when `0 < M`, `0 < τ`, and `τ < 2 / M ^ 2`. -/
theorem two_mul_sub_sq_mul_sq_pos {M τ : ℝ} (hM : 0 < M) (hτ0 : 0 < τ) (hτM : τ < 2 / M ^ 2) :
    0 < 2 * τ - τ ^ 2 * M ^ 2 := by
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  have hlt : τ * M ^ 2 < 2 := (lt_div_iff₀ hM2).mp hτM
  have hfac : 2 * τ - τ ^ 2 * M ^ 2 = τ * (2 - τ * M ^ 2) := by ring
  rw [hfac]
  exact mul_pos hτ0 (sub_pos.mpr hlt)

/-- Bounds `0 ≤ 1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2 < 1` on the squared contraction factor
under `0 < m ≤ M` and `0 < τ < 2 / M ^ 2`. -/
theorem exactUzawa_contractionSq_bounds {m M τ : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hτ0 : 0 < τ) (hτM : τ < 2 / M ^ 2) :
    0 ≤ 1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2 ∧
      1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2 < 1 := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hc_pos : 0 < 2 * τ - τ ^ 2 * M ^ 2 := two_mul_sub_sq_mul_sq_pos hM hτ0 hτM
  have hm2 : m ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hm.le hmM 2
  have hmul_le : (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2 ≤ (2 * τ - τ ^ 2 * M ^ 2) * M ^ 2 :=
    mul_le_mul_of_nonneg_left hm2 hc_pos.le
  have hnonneg : 0 ≤ 1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2 := by
    linarith [sq_nonneg (1 - τ * M ^ 2)]
  have hlt_one : 1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2 < 1 := by
    have hm2_pos : 0 < m ^ 2 := sq_pos_of_pos hm
    nlinarith [mul_pos hc_pos hm2_pos]
  exact ⟨hnonneg, hlt_one⟩

/-- Bounds `0 ≤ √(1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2) < 1` on the geometric contraction
factor under `0 < m ≤ M` and `0 < τ < 2 / M ^ 2`. -/
theorem exactUzawa_contraction_bounds {m M τ : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hτ0 : 0 < τ) (hτM : τ < 2 / M ^ 2) :
    0 ≤ Real.sqrt (1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2) ∧
      Real.sqrt (1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2) < 1 := by
  have ⟨_, hlt⟩ := exactUzawa_contractionSq_bounds hm hmM hτ0 hτM
  refine ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' zero_lt_one).mpr ?_⟩
  simpa using hlt

end ContractionBounds

section BothInner

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma residual_sub_norm_bounds_of_variational {b : U →L[ℝ] StrongDual ℝ V}
    {m M : ℝ} (hb : IsInfSupBounded b m M) {ℓ : StrongDual ℝ V} {rStar r : V} {uStar u : U}
    (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar)
    (hr : ∀ v : V, ⟪r, v⟫_ℝ = ℓ v - b u v) :
    m * ‖u - uStar‖ ≤ ‖r - rStar‖ ∧ ‖r - rStar‖ ≤ M * ‖u - uStar‖ := by
  have hrel : ∀ v : V, ⟪r - rStar, v⟫_ℝ = -b (u - uStar) v := fun v ↦ by
    rw [inner_sub_left, hr v, map_sub, sub_apply]
    linarith [hs.residual_eq v]
  have hnorm_b_le : ‖b (u - uStar)‖ ≤ ‖r - rStar‖ := by
    refine (b (u - uStar)).opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
    have hbv : b (u - uStar) v = -⟪r - rStar, v⟫_ℝ := by linarith [hrel v]
    rw [hbv, norm_neg, Real.norm_eq_abs]
    exact abs_real_inner_le_norm (r - rStar) v
  have hlower : m * ‖u - uStar‖ ≤ ‖r - rStar‖ :=
    (hb.mul_norm_le (u - uStar)).trans hnorm_b_le
  have hupper : ‖r - rStar‖ ≤ M * ‖u - uStar‖ := by
    by_cases hr0 : ‖r - rStar‖ = 0
    · rw [hr0]
      exact mul_nonneg hb.pos_right.le (norm_nonneg _)
    · have hrpos : 0 < ‖r - rStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
      have hsq : ‖r - rStar‖ ^ 2 ≤ (M * ‖u - uStar‖) * ‖r - rStar‖ := by
        calc
          ‖r - rStar‖ ^ 2 = ⟪r - rStar, r - rStar⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = -b (u - uStar) (r - rStar) := hrel (r - rStar)
          _ ≤ ‖b (u - uStar) (r - rStar)‖ := (Real.norm_eq_abs _).symm ▸ neg_le_abs _
          _ ≤ ‖b (u - uStar)‖ * ‖r - rStar‖ := (b (u - uStar)).le_opNorm (r - rStar)
          _ ≤ (M * ‖u - uStar‖) * ‖r - rStar‖ :=
              mul_le_mul_of_nonneg_right (hb.norm_apply_le (u - uStar)) (norm_nonneg _)
      nlinarith
  exact ⟨hlower, hupper⟩

/-- Stepwise energy inequality for any variational exact Uzawa step around a mixed residual
saddle point `(rStar, uStar)`:
`‖uNext - uStar‖ ^ 2 ≤ ‖u - uStar‖ ^ 2 - (2 * τ - τ ^ 2 * M ^ 2) * ‖r - rStar‖ ^ 2`. -/
theorem norm_sub_sq_le_of_exactUzawa_step {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ}
    (hb : IsInfSupBounded b m M) {ℓ : StrongDual ℝ V} {rStar r : V} {uStar u uNext : U}
    (τ : ℝ) (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar)
    (hr : ∀ v : V, ⟪r, v⟫_ℝ = ℓ v - b u v)
    (hu : ∀ w : U, ⟪uNext, w⟫_ℝ = ⟪u, w⟫_ℝ + τ * b w r) :
    ‖uNext - uStar‖ ^ 2 ≤ ‖u - uStar‖ ^ 2 - (2 * τ - τ ^ 2 * M ^ 2) * ‖r - rStar‖ ^ 2 := by
  have hrel_r : ∀ v : V, ⟪r - rStar, v⟫_ℝ = -b (u - uStar) v := fun v ↦ by
    rw [inner_sub_left, hr v, map_sub, sub_apply]
    linarith [hs.residual_eq v]
  have hrel_u : ∀ w : U, ⟪uNext - u, w⟫_ℝ = τ * b w (r - rStar) := fun w ↦ by
    rw [inner_sub_left, hu w, map_sub, hs.adjoint_eq_zero w, sub_zero]
    ring
  have hstep_norm : ‖uNext - u‖ ≤ |τ| * M * ‖r - rStar‖ := by
    by_cases h0 : ‖uNext - u‖ = 0
    · rw [h0]
      exact mul_nonneg (mul_nonneg (abs_nonneg τ) hb.pos_right.le) (norm_nonneg _)
    · have hpos : 0 < ‖uNext - u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hsq : ‖uNext - u‖ ^ 2 ≤ (|τ| * M * ‖r - rStar‖) * ‖uNext - u‖ := by
        calc
          ‖uNext - u‖ ^ 2 = ⟪uNext - u, uNext - u⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = τ * b (uNext - u) (r - rStar) := hrel_u (uNext - u)
          _ ≤ |τ * b (uNext - u) (r - rStar)| := le_abs_self _
          _ = |τ| * ‖b (uNext - u) (r - rStar)‖ := by rw [abs_mul, Real.norm_eq_abs]
          _ ≤ |τ| * (‖b (uNext - u)‖ * ‖r - rStar‖) :=
              mul_le_mul_of_nonneg_left ((b (uNext - u)).le_opNorm (r - rStar)) (abs_nonneg τ)
          _ ≤ |τ| * ((M * ‖uNext - u‖) * ‖r - rStar‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg τ)
              exact mul_le_mul_of_nonneg_right (hb.norm_apply_le (uNext - u)) (norm_nonneg _)
          _ = (|τ| * M * ‖r - rStar‖) * ‖uNext - u‖ := by ring
      nlinarith
  have hstep_sq : ‖uNext - u‖ ^ 2 ≤ τ ^ 2 * M ^ 2 * ‖r - rStar‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hstep_norm 2
    rw [mul_pow, mul_pow, sq_abs] at hsq
    exact hsq
  have hcross : ⟪u - uStar, uNext - u⟫_ℝ = -(τ * ‖r - rStar‖ ^ 2) := by
    rw [real_inner_comm, hrel_u (u - uStar)]
    have hbr : b (u - uStar) (r - rStar) = -‖r - rStar‖ ^ 2 := by
      have hrr := hrel_r (r - rStar)
      rw [real_inner_self_eq_norm_sq] at hrr
      linarith
    rw [hbr]
    ring
  have hexpand : ‖uNext - uStar‖ ^ 2 =
      ‖u - uStar‖ ^ 2 + 2 * ⟪u - uStar, uNext - u⟫_ℝ + ‖uNext - u‖ ^ 2 := by
    have hdecomp : uNext - uStar = (u - uStar) + (uNext - u) := by abel
    rw [hdecomp, norm_add_sq_real]
  linarith

/-- One-step squared-norm contraction for any variational exact Uzawa step when
`0 < τ < 2 / M ^ 2`. -/
theorem norm_sub_sq_le_contraction_of_exactUzawa_step {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ}
    (hb : IsInfSupBounded b m M) {ℓ : StrongDual ℝ V} {rStar r : V} {uStar u uNext : U}
    {τ : ℝ} (hτ0 : 0 < τ) (hτM : τ < 2 / M ^ 2)
    (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar)
    (hr : ∀ v : V, ⟪r, v⟫_ℝ = ℓ v - b u v)
    (hu : ∀ w : U, ⟪uNext, w⟫_ℝ = ⟪u, w⟫_ℝ + τ * b w r) :
    ‖uNext - uStar‖ ^ 2 ≤ (1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2) * ‖u - uStar‖ ^ 2 := by
  have hstep := norm_sub_sq_le_of_exactUzawa_step hb τ hs hr hu
  have hc_pos : 0 < 2 * τ - τ ^ 2 * M ^ 2 := two_mul_sub_sq_mul_sq_pos hb.pos_right hτ0 hτM
  have ⟨hlower, _⟩ := residual_sub_norm_bounds_of_variational hb hs hr
  have hsq : m ^ 2 * ‖u - uStar‖ ^ 2 ≤ ‖r - rStar‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (mul_nonneg hb.pos_left.le (norm_nonneg _)) hlower 2
    linarith
  have hmul : (2 * τ - τ ^ 2 * M ^ 2) * (m ^ 2 * ‖u - uStar‖ ^ 2) ≤
      (2 * τ - τ ^ 2 * M ^ 2) * ‖r - rStar‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hc_pos.le
  linarith

/-- Geometric squared-norm decay `‖u k - uStar‖ ^ 2 ≤ (1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2) ^ k
* ‖u 0 - uStar‖ ^ 2` for any sequence satisfying the variational exact Uzawa relations. -/
theorem norm_sub_sq_le_of_exactUzawa {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ}
    (hb : IsInfSupBounded b m M) {ℓ : StrongDual ℝ V} {rStar : V} {uStar : U} {τ : ℝ}
    (hτ0 : 0 < τ) (hτM : τ < 2 / M ^ 2)
    (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar)
    {u : ℕ → U} {r : ℕ → V}
    (hr : ∀ k : ℕ, ∀ v : V, ⟪r k, v⟫_ℝ = ℓ v - b (u k) v)
    (hu : ∀ k : ℕ, ∀ w : U, ⟪u (k + 1), w⟫_ℝ = ⟪u k, w⟫_ℝ + τ * b w (r k))
    (k : ℕ) :
    ‖u k - uStar‖ ^ 2 ≤ (1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2) ^ k * ‖u 0 - uStar‖ ^ 2 := by
  have ⟨hq0, _⟩ := exactUzawa_contractionSq_bounds hb.pos_left hb.le hτ0 hτM
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := norm_sub_sq_le_contraction_of_exactUzawa_step hb hτ0 hτM hs (hr k) (hu k)
    calc
      ‖u (k + 1) - uStar‖ ^ 2 ≤
          (1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2) * ‖u k - uStar‖ ^ 2 := hstep
      _ ≤ (1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2) *
            ((1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2) ^ k * ‖u 0 - uStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih hq0
      _ = (1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2) ^ (k + 1) * ‖u 0 - uStar‖ ^ 2 := by ring

/-- Geometric primal error decay
`‖u k - uStar‖ ≤ (√(1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2)) ^ k * ‖u 0 - uStar‖`
for any sequence satisfying the variational exact Uzawa relations. -/
theorem norm_sub_le_of_exactUzawa {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ}
    (hb : IsInfSupBounded b m M) {ℓ : StrongDual ℝ V} {rStar : V} {uStar : U} {τ : ℝ}
    (hτ0 : 0 < τ) (hτM : τ < 2 / M ^ 2)
    (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar)
    {u : ℕ → U} {r : ℕ → V}
    (hr : ∀ k : ℕ, ∀ v : V, ⟪r k, v⟫_ℝ = ℓ v - b (u k) v)
    (hu : ∀ k : ℕ, ∀ w : U, ⟪u (k + 1), w⟫_ℝ = ⟪u k, w⟫_ℝ + τ * b w (r k))
    (k : ℕ) :
    ‖u k - uStar‖ ≤
      (Real.sqrt (1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2)) ^ k * ‖u 0 - uStar‖ := by
  have ⟨hq0, _⟩ := exactUzawa_contractionSq_bounds hb.pos_left hb.le hτ0 hτM
  have hsq := norm_sub_sq_le_of_exactUzawa hb hτ0 hτM hs hr hu k
  refine le_of_sq_le_sq ?_ (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) k) (norm_nonneg _))
  rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hq0]
  exact hsq

/-- Geometric residual error decay
`‖r k - rStar‖ ≤ M * (√(1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2)) ^ k * ‖u 0 - uStar‖`
for any sequence satisfying the variational exact Uzawa relations. -/
theorem norm_residual_sub_le_of_exactUzawa {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ}
    (hb : IsInfSupBounded b m M) {ℓ : StrongDual ℝ V} {rStar : V} {uStar : U} {τ : ℝ}
    (hτ0 : 0 < τ) (hτM : τ < 2 / M ^ 2)
    (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar)
    {u : ℕ → U} {r : ℕ → V}
    (hr : ∀ k : ℕ, ∀ v : V, ⟪r k, v⟫_ℝ = ℓ v - b (u k) v)
    (hu : ∀ k : ℕ, ∀ w : U, ⟪u (k + 1), w⟫_ℝ = ⟪u k, w⟫_ℝ + τ * b w (r k))
    (k : ℕ) :
    ‖r k - rStar‖ ≤
      M * (Real.sqrt (1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2)) ^ k * ‖u 0 - uStar‖ := by
  have ⟨_, hupper⟩ := residual_sub_norm_bounds_of_variational hb hs (hr k)
  have hu_le := norm_sub_le_of_exactUzawa hb hτ0 hτM hs hr hu k
  calc
    ‖r k - rStar‖ ≤ M * ‖u k - uStar‖ := hupper
    _ ≤ M * ((Real.sqrt (1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2)) ^ k * ‖u 0 - uStar‖) :=
        mul_le_mul_of_nonneg_left hu_le hb.pos_right.le
    _ = M * (Real.sqrt (1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2)) ^ k * ‖u 0 - uStar‖ := by ring

/-- **Convergence of the Exact Uzawa Method** (variational formulation): if `b` satisfies
`IsInfSupBounded b m M`, `(rStar, uStar)` is a mixed residual saddle point, `0 < τ < 2 / M ^ 2`,
and `(u, r)` satisfies the variational exact Uzawa equations, then `u k → uStar` in `U` and
`r k → rStar` in `V`. -/
theorem tendsto_of_exactUzawa {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ}
    (hb : IsInfSupBounded b m M) {ℓ : StrongDual ℝ V} {rStar : V} {uStar : U} {τ : ℝ}
    (hτ0 : 0 < τ) (hτM : τ < 2 / M ^ 2)
    (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar)
    {u : ℕ → U} {r : ℕ → V}
    (hr : ∀ k : ℕ, ∀ v : V, ⟪r k, v⟫_ℝ = ℓ v - b (u k) v)
    (hu : ∀ k : ℕ, ∀ w : U, ⟪u (k + 1), w⟫_ℝ = ⟪u k, w⟫_ℝ + τ * b w (r k)) :
    Filter.Tendsto u Filter.atTop (nhds uStar) ∧ Filter.Tendsto r Filter.atTop (nhds rStar) := by
  have ⟨hρ0, hρ1⟩ := exactUzawa_contraction_bounds hb.pos_left hb.le hτ0 hτM
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (Real.sqrt (1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2)) ^ k)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have hbound_u : Filter.Tendsto
      (fun k : ℕ ↦ (Real.sqrt (1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2)) ^ k * ‖u 0 - uStar‖)
      Filter.atTop (nhds 0) := by
    simpa using hpow.mul_const ‖u 0 - uStar‖
  have hnorm_u : Filter.Tendsto (fun k : ℕ ↦ ‖u k - uStar‖) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_u
      (fun k ↦ norm_nonneg _) (norm_sub_le_of_exactUzawa hb hτ0 hτM hs hr hu)
  have hbound_r : Filter.Tendsto
      (fun k : ℕ ↦ M * (Real.sqrt (1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2)) ^ k * ‖u 0 - uStar‖)
      Filter.atTop (nhds 0) := by
    simpa [mul_assoc] using hbound_u.const_mul M
  have hnorm_r : Filter.Tendsto (fun k : ℕ ↦ ‖r k - rStar‖) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_r
      (fun k ↦ norm_nonneg _) (norm_residual_sub_le_of_exactUzawa hb hτ0 hτM hs hr hu)
  exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_u,
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_r⟩

end BothInner

section BothHilbertConv

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private lemma exactUzawaSeq_variational (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V)
    (τ : ℝ) (u₀ : U) :
    (∀ k : ℕ, ∀ v : V,
        ⟪exactUzawaResidual b ℓ (exactUzawaSeq b ℓ τ u₀ k), v⟫_ℝ =
          ℓ v - b (exactUzawaSeq b ℓ τ u₀ k) v) ∧
      ∀ k : ℕ, ∀ w : U,
        ⟪exactUzawaSeq b ℓ τ u₀ (k + 1), w⟫_ℝ =
          ⟪exactUzawaSeq b ℓ τ u₀ k, w⟫_ℝ +
            τ * b w (exactUzawaResidual b ℓ (exactUzawaSeq b ℓ τ u₀ k)) :=
  ⟨fun k v ↦ inner_exactUzawaResidual b ℓ (exactUzawaSeq b ℓ τ u₀ k) v,
    fun k w ↦ by
      rw [exactUzawaSeq_succ b, inner_exactUzawaPrimal b]⟩

/-- Geometric primal error decay for `exactUzawaSeq b ℓ τ u₀`. -/
theorem norm_exactUzawaSeq_sub_le {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ}
    (hb : IsInfSupBounded b m M) (ℓ : StrongDual ℝ V) {rStar : V} {uStar : U} {τ : ℝ}
    (hτ0 : 0 < τ) (hτM : τ < 2 / M ^ 2)
    (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar) (u₀ : U) (k : ℕ) :
    ‖exactUzawaSeq b ℓ τ u₀ k - uStar‖ ≤
      (Real.sqrt (1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2)) ^ k * ‖u₀ - uStar‖ := by
  have ⟨hr, hu⟩ := exactUzawaSeq_variational b ℓ τ u₀
  simpa only [exactUzawaSeq_zero] using norm_sub_le_of_exactUzawa hb hτ0 hτM hs hr hu k

/-- Geometric residual error decay for `exactUzawaResidual b ℓ (exactUzawaSeq b ℓ τ u₀ k)`. -/
theorem norm_exactUzawaResidual_sub_le {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ}
    (hb : IsInfSupBounded b m M) (ℓ : StrongDual ℝ V) {rStar : V} {uStar : U} {τ : ℝ}
    (hτ0 : 0 < τ) (hτM : τ < 2 / M ^ 2)
    (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar) (u₀ : U) (k : ℕ) :
    ‖exactUzawaResidual b ℓ (exactUzawaSeq b ℓ τ u₀ k) - rStar‖ ≤
      M * (Real.sqrt (1 - (2 * τ - τ ^ 2 * M ^ 2) * m ^ 2)) ^ k * ‖u₀ - uStar‖ := by
  have ⟨hr, hu⟩ := exactUzawaSeq_variational b ℓ τ u₀
  simpa only [exactUzawaSeq_zero] using
    norm_residual_sub_le_of_exactUzawa hb hτ0 hτM hs hr hu k

/-- **Convergence of the Exact Uzawa Method** (operator iteration `exactUzawaSeq`). -/
theorem tendsto_exactUzawaSeq {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ}
    (hb : IsInfSupBounded b m M) (ℓ : StrongDual ℝ V) {rStar : V} {uStar : U} {τ : ℝ}
    (hτ0 : 0 < τ) (hτM : τ < 2 / M ^ 2)
    (hs : IsMixedResidualSaddlePoint b ℓ rStar uStar) (u₀ : U) :
    Filter.Tendsto (exactUzawaSeq b ℓ τ u₀) Filter.atTop (nhds uStar) ∧
      Filter.Tendsto (fun k ↦ exactUzawaResidual b ℓ (exactUzawaSeq b ℓ τ u₀ k))
        Filter.atTop (nhds rStar) := by
  have ⟨hr, hu⟩ := exactUzawaSeq_variational b ℓ τ u₀
  exact tendsto_of_exactUzawa hb hτ0 hτM hs hr hu

/-- Unconditional existence and uniqueness of the mixed residual saddle point as the limit of
`exactUzawaSeq b ℓ τ u₀` whenever `IsInfSupBounded b m M` and `0 < τ < 2 / M ^ 2`. -/
theorem existsUnique_limit_exactUzawaSeq {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ}
    (hb : IsInfSupBounded b m M) (ℓ : StrongDual ℝ V) {τ : ℝ}
    (hτ0 : 0 < τ) (hτM : τ < 2 / M ^ 2) (u₀ : U) :
    ∃! p : V × U, IsMixedResidualSaddlePoint b ℓ p.1 p.2 ∧
      Filter.Tendsto (exactUzawaSeq b ℓ τ u₀) Filter.atTop (nhds p.2) ∧
      Filter.Tendsto (fun k ↦ exactUzawaResidual b ℓ (exactUzawaSeq b ℓ τ u₀ k))
        Filter.atTop (nhds p.1) := by
  obtain ⟨⟨rStar, uStar⟩, hs, huniq⟩ := existsUnique_isMixedResidualSaddlePoint b hb ℓ
  have ⟨htu, htr⟩ := tendsto_exactUzawaSeq hb ℓ hτ0 hτM hs u₀
  exact ⟨(rStar, uStar), ⟨hs, htu, htr⟩, fun _ hp ↦ huniq _ hp.1⟩

/-- Under `IsAdjointNondegenerate`, the exact Uzawa residuals converge to `0` in `V`. -/
theorem tendsto_exactUzawaResidual_eq_zero_of_isAdjointNondegenerate
    {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ} (hb : IsInfSupBounded b m M)
    (hnd : b.IsAdjointNondegenerate) (ℓ : StrongDual ℝ V) {τ : ℝ}
    (hτ0 : 0 < τ) (hτM : τ < 2 / M ^ 2) (u₀ : U) :
    Filter.Tendsto (fun k ↦ exactUzawaResidual b ℓ (exactUzawaSeq b ℓ τ u₀ k))
      Filter.atTop (nhds 0) := by
  obtain ⟨⟨rStar, uStar⟩, hs, _⟩ := existsUnique_isMixedResidualSaddlePoint b hb ℓ
  have hr0 : rStar = 0 := isMixedResidualSaddlePoint_fst_eq_zero_of_isAdjointNondegenerate hnd hs
  have ⟨_, htr⟩ := tendsto_exactUzawaSeq hb ℓ hτ0 hτM hs u₀
  simpa [hr0] using htr

/-- Under `IsAdjointNondegenerate`, the operator images `b (exactUzawaSeq b ℓ τ u₀ k)` converge
to `ℓ` in `StrongDual ℝ V`. -/
theorem tendsto_apply_exactUzawaSeq_of_isAdjointNondegenerate
    {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ} (hb : IsInfSupBounded b m M)
    (hnd : b.IsAdjointNondegenerate) (ℓ : StrongDual ℝ V) {τ : ℝ}
    (hτ0 : 0 < τ) (hτM : τ < 2 / M ^ 2) (u₀ : U) :
    Filter.Tendsto (fun k ↦ b (exactUzawaSeq b ℓ τ u₀ k)) Filter.atTop (nhds ℓ) := by
  obtain ⟨⟨rStar, uStar⟩, hs, _⟩ := existsUnique_isMixedResidualSaddlePoint b hb ℓ
  have hbu : b uStar = ℓ := isMixedResidualSaddlePoint_apply_eq_of_isAdjointNondegenerate hnd hs
  have ⟨htu, _⟩ := tendsto_exactUzawaSeq hb ℓ hτ0 hτM hs u₀
  simpa [Function.comp_def, hbu] using (b.continuous.tendsto uStar).comp htu

end BothHilbertConv

/-! ### 3. Domain-Authentic Non-Vacuity Witness -/

section Witness

/-- Joint non-vacuity witness on `diagInfSupWitness` (`m = 1 < 2 = M`, `τ = 1 / 4 < 2 / 4`):
the exact Uzawa iterates converge globally to the unique mixed residual saddle point with
`rStar = 0` and contraction factor `√(3 / 4) < 1`. -/
theorem exactUzawa_diagInfSupWitness_conv (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
    (u₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ uStar : EuclideanSpace ℝ (Fin 2),
      IsMixedResidualSaddlePoint diagInfSupWitness ℓ 0 uStar ∧
        (∀ k : ℕ, ‖exactUzawaSeq diagInfSupWitness ℓ (1 / 4 : ℝ) u₀ k - uStar‖ ≤
          (Real.sqrt (3 / 4 : ℝ)) ^ k * ‖u₀ - uStar‖) ∧
        Filter.Tendsto (exactUzawaSeq diagInfSupWitness ℓ (1 / 4 : ℝ) u₀)
          Filter.atTop (nhds uStar) ∧
        Filter.Tendsto (fun k ↦ exactUzawaResidual diagInfSupWitness ℓ
          (exactUzawaSeq diagInfSupWitness ℓ (1 / 4 : ℝ) u₀ k)) Filter.atTop (nhds 0) := by
  obtain ⟨⟨rStar, uStar⟩, hs, _⟩ :=
    existsUnique_isMixedResidualSaddlePoint diagInfSupWitness diagInfSupWitness_isInfSupBounded ℓ
  have hr0 : rStar = 0 :=
    isMixedResidualSaddlePoint_fst_eq_zero_of_isAdjointNondegenerate
      diagInfSupWitness_isAdjointNondegenerate hs
  have hs0 : IsMixedResidualSaddlePoint diagInfSupWitness ℓ 0 uStar := hr0 ▸ hs
  have hτ0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hτM : (1 / 4 : ℝ) < 2 / (2 : ℝ) ^ 2 := by norm_num
  have hdecay := norm_exactUzawaSeq_sub_le diagInfSupWitness_isInfSupBounded ℓ hτ0 hτM hs0 u₀
  have hconv := tendsto_exactUzawaSeq diagInfSupWitness_isInfSupBounded ℓ hτ0 hτM hs0 u₀
  refine ⟨uStar, hs0, fun k ↦ ?_, hconv.1, hconv.2⟩
  have hid : (1 - (2 * (1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 2 * (2 : ℝ) ^ 2) * (1 : ℝ) ^ 2 : ℝ) =
      3 / 4 := by
    norm_num
  rw [← hid]
  exact hdecay k

end Witness

end PaperLib.ContinuousLinearMap

end
