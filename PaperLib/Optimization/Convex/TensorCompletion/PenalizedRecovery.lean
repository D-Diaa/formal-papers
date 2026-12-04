module

public import PaperLib.Optimization.Convex.TensorCompletion.GaugeNorm

/-!
# Convex-Penalized Gauge-Ball Completion and Restricted-Stability Recovery

This module develops convex-penalized tensor completion over closed sign-atomic gauge balls,
dynamic penalty weight ratios, stacked Euclidean residual operators, deterministic Frobenius
estimation error bounds under restricted stability, the affine injectivity criterion for global
restricted stability, and missing-slice failure vs cross-slice restoration benchmarks inside
`namespace PaperLib.Matrix`.

## Main declarations

* `PaperLib.Matrix.maskedFrobeniusResidual`, `PaperLib.Matrix.penalizedGaugeObjective`,
  `PaperLib.Matrix.signGaugeBall`, `PaperLib.Matrix.IsPenalizedGaugeOptimal`,
  `PaperLib.Matrix.penaltyWeightRatio`, `PaperLib.Matrix.quadraticResidualPenalty`: masked
  Frobenius data-fidelity loss, static convex-penalized objective, closed gauge ball, global
  optimality predicate, dynamic penalty weight ratio, and quadratic auxiliary residual penalty.
* `PaperLib.Matrix.stackedResidualMap`, `PaperLib.Matrix.stackedTargetVec`,
  `PaperLib.Matrix.signGaugePerturbationSet`, `PaperLib.Matrix.IsRestrictedStableWith`,
  `PaperLib.Matrix.IsRestrictedStable`: column-major stacked observation and auxiliary residual map
  into `EuclideanSpace ℝ (Fin (∏ k, n k) ⊕ Fin q)`, stacked target vector, feasible perturbation
  set, and restricted stability predicates.
* `PaperLib.Matrix.convexOn_maskedFrobeniusResidual`,
  `PaperLib.Matrix.convexOn_quadraticResidualPenalty`,
  `PaperLib.Matrix.convexOn_penalizedGaugeObjective`,
  `PaperLib.Matrix.signGaugeBall_eq_smul_signGaugePolytope_one`,
  `PaperLib.Matrix.isCompact_signGaugeBall`, `PaperLib.Matrix.exists_isPenalizedGaugeOptimal`,
  `PaperLib.Matrix.penaltyWeightRatio_nonneg`, `PaperLib.Matrix.penaltyWeightRatio_le_one`:
  convexity, continuity, compactness of closed gauge balls, Weierstrass global minimizer existence,
  and `[0, 1]` dynamic ratio bounds.
* `PaperLib.Matrix.sq_norm_stackedResidualMap_sub_stackedTargetVec`,
  `PaperLib.Matrix.sq_norm_stackedResidualMap_sub_eq_penalizedGaugeObjective`,
  `PaperLib.Matrix.frobeniusNorm_sub_le_of_isPenalizedGaugeOptimal`,
  `PaperLib.Matrix.eq_of_isPenalizedGaugeOptimal_of_zero_noise_mismatch`,
  `PaperLib.Matrix.exists_restrictedStable_of_affine_injective`: exact stacked squared-norm
  identity, deterministic Frobenius estimation error bound, noiseless exact recovery, and global
  restricted stability from affine joint injectivity.
* `PaperLib.Matrix.not_isRestrictedStable_one_of_zero_entry`,
  `PaperLib.Matrix.not_isRestrictedStable_one_of_unobserved_slice`,
  `PaperLib.Matrix.halfSliceMask22`, `PaperLib.Matrix.crossSliceCouplingLinear22`,
  `PaperLib.Matrix.crossSliceCouplingMap22`,
  `PaperLib.Matrix.isRestrictedStable_crossSliceCoupling22`,
  `PaperLib.Matrix.eq_of_isPenalizedGaugeOptimal_crossSliceCoupling22`: failure of restricted
  stability at `α = 1` under unobserved entries/slices and restoration on `2 × 2` arrays with an
  unobserved column via cross-slice affine coupling for all `α ∈ (0, 1)`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped Pointwise Topology

/-! ### 1. Penalized gauge-ball completion model and stacked residual operator -/

section ModelDefs

/-- Masked Frobenius observation residual `(1 / mObs) * ‖W ⊙ (ψ - Y)‖_F^2` on real multiway
coordinate arrays. -/
@[expose] noncomputable def maskedFrobeniusResidual {d : ℕ} {n : Fin d → ℕ}
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ)
    (ψ : ((k : Fin d) → Fin (n k)) → ℝ) : ℝ :=
  (1 / mObs) * frobeniusNorm (W * (ψ - Y)) ^ 2

/-- Definitional expansion of `PaperLib.Matrix.maskedFrobeniusResidual`. -/
theorem maskedFrobeniusResidual_def {d : ℕ} {n : Fin d → ℕ}
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ)
    (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    maskedFrobeniusResidual W Y mObs ψ =
      (1 / mObs) * frobeniusNorm (W * (ψ - Y)) ^ 2 := rfl

/-- Evaluating `PaperLib.Matrix.maskedFrobeniusResidual` at `Y` gives `0`. -/
@[simp, grind =] theorem maskedFrobeniusResidual_self {d : ℕ} {n : Fin d → ℕ}
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ) :
    maskedFrobeniusResidual W Y mObs Y = 0 := by
  simp [maskedFrobeniusResidual_def]

/-- Weighted objective `α * R(ψ) + (1 - α) * P(ψ)` combining the masked Frobenius observation
residual with an auxiliary penalty `P`. -/
@[expose] noncomputable def penalizedGaugeObjective {d : ℕ} {n : Fin d → ℕ}
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ)
    (P : (((k : Fin d) → Fin (n k)) → ℝ) → ℝ) (α : ℝ)
    (ψ : ((k : Fin d) → Fin (n k)) → ℝ) : ℝ :=
  α * maskedFrobeniusResidual W Y mObs ψ + (1 - α) * P ψ

/-- Definitional expansion of `PaperLib.Matrix.penalizedGaugeObjective`. -/
theorem penalizedGaugeObjective_def {d : ℕ} {n : Fin d → ℕ}
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ)
    (P : (((k : Fin d) → Fin (n k)) → ℝ) → ℝ) (α : ℝ)
    (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    penalizedGaugeObjective W Y mObs P α ψ =
      α * maskedFrobeniusResidual W Y mObs ψ + (1 - α) * P ψ := rfl

/-- At weight `α = 0`, `PaperLib.Matrix.penalizedGaugeObjective` reduces to `P ψ`. -/
@[simp, grind =] theorem penalizedGaugeObjective_zero_weight {d : ℕ} {n : Fin d → ℕ}
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ)
    (P : (((k : Fin d) → Fin (n k)) → ℝ) → ℝ) (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    penalizedGaugeObjective W Y mObs P 0 ψ = P ψ := by
  simp [penalizedGaugeObjective_def]

/-- At weight `α = 1`, `PaperLib.Matrix.penalizedGaugeObjective` reduces to
`PaperLib.Matrix.maskedFrobeniusResidual W Y mObs ψ`. -/
@[simp, grind =] theorem penalizedGaugeObjective_one_weight {d : ℕ} {n : Fin d → ℕ}
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ)
    (P : (((k : Fin d) → Fin (n k)) → ℝ) → ℝ) (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    penalizedGaugeObjective W Y mObs P 1 ψ = maskedFrobeniusResidual W Y mObs ψ := by
  simp [penalizedGaugeObjective_def]

/-- Closed tensor gauge ball `{ψ | PaperLib.Matrix.signGaugeNorm ψ ≤ lam}` of radius `lam`. -/
@[expose] def signGaugeBall (d : ℕ) (n : Fin d → ℕ) (lam : ℝ) :
    Set (((k : Fin d) → Fin (n k)) → ℝ) :=
  { ψ | signGaugeNorm ψ ≤ lam }

/-- Definitional expansion of `PaperLib.Matrix.signGaugeBall`. -/
theorem signGaugeBall_def (d : ℕ) (n : Fin d → ℕ) (lam : ℝ) :
    signGaugeBall d n lam = { ψ | signGaugeNorm ψ ≤ lam } := rfl

/-- Membership characterization for `PaperLib.Matrix.signGaugeBall`. -/
@[simp, grind =] theorem mem_signGaugeBall_iff {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    {ψ : ((k : Fin d) → Fin (n k)) → ℝ} :
    ψ ∈ signGaugeBall d n lam ↔ signGaugeNorm ψ ≤ lam := Iff.rfl

/-- Global optimality predicate for minimizing `PaperLib.Matrix.penalizedGaugeObjective` over
`PaperLib.Matrix.signGaugeBall d n lam`. -/
@[expose] def IsPenalizedGaugeOptimal {d : ℕ} {n : Fin d → ℕ}
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ)
    (P : (((k : Fin d) → Fin (n k)) → ℝ) → ℝ) (α lam : ℝ)
    (ψHat : ((k : Fin d) → Fin (n k)) → ℝ) : Prop :=
  ψHat ∈ signGaugeBall d n lam ∧
    ∀ ψ ∈ signGaugeBall d n lam,
      penalizedGaugeObjective W Y mObs P α ψHat ≤ penalizedGaugeObjective W Y mObs P α ψ

/-- Definitional expansion of `PaperLib.Matrix.IsPenalizedGaugeOptimal`. -/
theorem isPenalizedGaugeOptimal_def {d : ℕ} {n : Fin d → ℕ}
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ)
    (P : (((k : Fin d) → Fin (n k)) → ℝ) → ℝ) (α lam : ℝ)
    (ψHat : ((k : Fin d) → Fin (n k)) → ℝ) :
    IsPenalizedGaugeOptimal W Y mObs P α lam ψHat ↔
      ψHat ∈ signGaugeBall d n lam ∧
        ∀ ψ ∈ signGaugeBall d n lam,
          penalizedGaugeObjective W Y mObs P α ψHat ≤
            penalizedGaugeObjective W Y mObs P α ψ := Iff.rfl

/-- Simplification equivalence for `PaperLib.Matrix.IsPenalizedGaugeOptimal`. -/
@[grind =] theorem isPenalizedGaugeOptimal_iff {d : ℕ} {n : Fin d → ℕ}
    {W Y : ((k : Fin d) → Fin (n k)) → ℝ} {mObs : ℝ}
    {P : (((k : Fin d) → Fin (n k)) → ℝ) → ℝ} {α lam : ℝ}
    {ψHat : ((k : Fin d) → Fin (n k)) → ℝ} :
    IsPenalizedGaugeOptimal W Y mObs P α lam ψHat ↔
      ψHat ∈ signGaugeBall d n lam ∧
        ∀ ψ ∈ signGaugeBall d n lam,
          penalizedGaugeObjective W Y mObs P α ψHat ≤
            penalizedGaugeObjective W Y mObs P α ψ := Iff.rfl

/-- Dynamic penalty weight ratio `r / (r + p)` (evaluating to `0` when `r + p = 0`). -/
@[expose] noncomputable def penaltyWeightRatio (r p : ℝ) : ℝ := r / (r + p)

/-- Definitional expansion of `PaperLib.Matrix.penaltyWeightRatio`. -/
theorem penaltyWeightRatio_def (r p : ℝ) : penaltyWeightRatio r p = r / (r + p) := rfl

/-- `PaperLib.Matrix.penaltyWeightRatio 0 p = 0`. -/
@[simp, grind =] theorem penaltyWeightRatio_zero_left (p : ℝ) :
    penaltyWeightRatio 0 p = 0 := by
  simp [penaltyWeightRatio_def]

/-- Quadratic auxiliary residual penalty `(1 / mPhys) * ‖Φ ψ‖^2` associated with a residual map
`Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q)`. -/
@[expose] noncomputable def quadraticResidualPenalty {d q : ℕ} {n : Fin d → ℕ}
    (Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q))
    (mPhys : ℝ) (ψ : ((k : Fin d) → Fin (n k)) → ℝ) : ℝ :=
  (1 / mPhys) * ‖Φ ψ‖ ^ 2

/-- Definitional expansion of `PaperLib.Matrix.quadraticResidualPenalty`. -/
theorem quadraticResidualPenalty_def {d q : ℕ} {n : Fin d → ℕ}
    (Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q))
    (mPhys : ℝ) (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    quadraticResidualPenalty Φ mPhys ψ = (1 / mPhys) * ‖Φ ψ‖ ^ 2 := rfl

/-- Stacked Euclidean residual map `A_α(ψ)` placing `√(α / mObs) • colMajorVecEquiv ℝ n (W * ψ)` in
the `Sum.inl` block and `√((1 - α) / mPhys) • Φ ψ` in the `Sum.inr` block. -/
@[expose] noncomputable def stackedResidualMap {d q : ℕ} {n : Fin d → ℕ}
    (W : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ)
    (Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q))
    (mPhys α : ℝ) (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    EuclideanSpace ℝ (Fin (∏ k : Fin d, n k) ⊕ Fin q) :=
  WithLp.toLp 2 (Sum.elim
    (Real.sqrt (α / mObs) • colMajorVecEquiv ℝ n (W * ψ))
    ((Real.sqrt ((1 - α) / mPhys) • Φ ψ).ofLp))

/-- Definitional expansion of `PaperLib.Matrix.stackedResidualMap`. -/
theorem stackedResidualMap_def {d q : ℕ} {n : Fin d → ℕ}
    (W : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ)
    (Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q))
    (mPhys α : ℝ) (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    stackedResidualMap W mObs Φ mPhys α ψ =
      WithLp.toLp 2 (Sum.elim
        (Real.sqrt (α / mObs) • colMajorVecEquiv ℝ n (W * ψ))
        ((Real.sqrt ((1 - α) / mPhys) • Φ ψ).ofLp)) := rfl

/-- Evaluation of `PaperLib.Matrix.stackedResidualMap` on `Sum.inl p`. -/
@[simp, grind =] theorem ofLp_stackedResidualMap_inl {d q : ℕ} {n : Fin d → ℕ}
    (W : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ)
    (Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q))
    (mPhys α : ℝ) (ψ : ((k : Fin d) → Fin (n k)) → ℝ) (p : Fin (∏ k : Fin d, n k)) :
    (stackedResidualMap W mObs Φ mPhys α ψ).ofLp (Sum.inl p) =
      Real.sqrt (α / mObs) * colMajorVecEquiv ℝ n (W * ψ) p := rfl

/-- Evaluation of `PaperLib.Matrix.stackedResidualMap` on `Sum.inr j`. -/
@[simp, grind =] theorem ofLp_stackedResidualMap_inr {d q : ℕ} {n : Fin d → ℕ}
    (W : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ)
    (Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q))
    (mPhys α : ℝ) (ψ : ((k : Fin d) → Fin (n k)) → ℝ) (j : Fin q) :
    (stackedResidualMap W mObs Φ mPhys α ψ).ofLp (Sum.inr j) =
      Real.sqrt ((1 - α) / mPhys) * (Φ ψ).ofLp j := rfl

/-- Stacked target vector `b` placing `√(α / mObs) • colMajorVecEquiv ℝ n (W * Y)` in the `Sum.inl`
block and `0` in the `Sum.inr` block. -/
@[expose] noncomputable def stackedTargetVec {d q : ℕ} {n : Fin d → ℕ}
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) (mObs α : ℝ) :
    EuclideanSpace ℝ (Fin (∏ k : Fin d, n k) ⊕ Fin q) :=
  WithLp.toLp 2 (Sum.elim
    (Real.sqrt (α / mObs) • colMajorVecEquiv ℝ n (W * Y))
    0)

/-- Definitional expansion of `PaperLib.Matrix.stackedTargetVec`. -/
theorem stackedTargetVec_def {d q : ℕ} {n : Fin d → ℕ}
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) (mObs α : ℝ) :
    stackedTargetVec (q := q) W Y mObs α =
      WithLp.toLp 2 (Sum.elim
        (Real.sqrt (α / mObs) • colMajorVecEquiv ℝ n (W * Y))
        0) := rfl

/-- Evaluation of `PaperLib.Matrix.stackedTargetVec` on `Sum.inl p`. -/
@[simp, grind =] theorem ofLp_stackedTargetVec_inl {d q : ℕ} {n : Fin d → ℕ}
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) (mObs α : ℝ) (p : Fin (∏ k : Fin d, n k)) :
    (stackedTargetVec (q := q) W Y mObs α).ofLp (Sum.inl p) =
      Real.sqrt (α / mObs) * colMajorVecEquiv ℝ n (W * Y) p := rfl

/-- Evaluation of `PaperLib.Matrix.stackedTargetVec` on `Sum.inr j`. -/
@[simp, grind =] theorem ofLp_stackedTargetVec_inr {d q : ℕ} {n : Fin d → ℕ}
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) (mObs α : ℝ) (j : Fin q) :
    (stackedTargetVec (q := q) W Y mObs α).ofLp (Sum.inr j) = 0 := rfl

/-- Feasible perturbation set
`D(ψStar, lam) := {Δ | PaperLib.Matrix.signGaugeNorm (ψStar + Δ) ≤ lam}` around a reference tensor
`ψStar`. -/
@[expose] def signGaugePerturbationSet {d : ℕ} {n : Fin d → ℕ}
    (ψStar : ((k : Fin d) → Fin (n k)) → ℝ) (lam : ℝ) :
    Set (((k : Fin d) → Fin (n k)) → ℝ) :=
  { Δ | signGaugeNorm (ψStar + Δ) ≤ lam }

/-- Definitional expansion of `PaperLib.Matrix.signGaugePerturbationSet`. -/
theorem signGaugePerturbationSet_def {d : ℕ} {n : Fin d → ℕ}
    (ψStar : ((k : Fin d) → Fin (n k)) → ℝ) (lam : ℝ) :
    signGaugePerturbationSet ψStar lam =
      { Δ | signGaugeNorm (ψStar + Δ) ≤ lam } := rfl

/-- Membership characterization for `PaperLib.Matrix.signGaugePerturbationSet`. -/
@[simp, grind =] theorem mem_signGaugePerturbationSet_iff {d : ℕ} {n : Fin d → ℕ}
    {ψStar Δ : ((k : Fin d) → Fin (n k)) → ℝ} {lam : ℝ} :
    Δ ∈ signGaugePerturbationSet ψStar lam ↔ signGaugeNorm (ψStar + Δ) ≤ lam := Iff.rfl

/-- Restricted stability of `PaperLib.Matrix.stackedResidualMap` over
`PaperLib.Matrix.signGaugePerturbationSet` with explicit positive constant `κ > 0`. -/
@[expose] def IsRestrictedStableWith {d q : ℕ} {n : Fin d → ℕ}
    (W : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ)
    (Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q))
    (mPhys α : ℝ) (ψStar : ((k : Fin d) → Fin (n k)) → ℝ) (lam κ : ℝ) : Prop :=
  0 < κ ∧ ∀ Δ ∈ signGaugePerturbationSet ψStar lam,
    κ * frobeniusNorm Δ ≤
      ‖stackedResidualMap W mObs Φ mPhys α (ψStar + Δ) -
        stackedResidualMap W mObs Φ mPhys α ψStar‖

/-- Definitional expansion of `PaperLib.Matrix.IsRestrictedStableWith`. -/
theorem isRestrictedStableWith_def {d q : ℕ} {n : Fin d → ℕ}
    (W : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ)
    (Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q))
    (mPhys α : ℝ) (ψStar : ((k : Fin d) → Fin (n k)) → ℝ) (lam κ : ℝ) :
    IsRestrictedStableWith W mObs Φ mPhys α ψStar lam κ ↔
      0 < κ ∧ ∀ Δ ∈ signGaugePerturbationSet ψStar lam,
        κ * frobeniusNorm Δ ≤
          ‖stackedResidualMap W mObs Φ mPhys α (ψStar + Δ) -
            stackedResidualMap W mObs Φ mPhys α ψStar‖ := Iff.rfl

/-- Simplification equivalence for `PaperLib.Matrix.IsRestrictedStableWith`. -/
@[grind =] theorem isRestrictedStableWith_iff {d q : ℕ} {n : Fin d → ℕ}
    {W : ((k : Fin d) → Fin (n k)) → ℝ} {mObs : ℝ}
    {Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q)}
    {mPhys α : ℝ} {ψStar : ((k : Fin d) → Fin (n k)) → ℝ} {lam κ : ℝ} :
    IsRestrictedStableWith W mObs Φ mPhys α ψStar lam κ ↔
      0 < κ ∧ ∀ Δ ∈ signGaugePerturbationSet ψStar lam,
        κ * frobeniusNorm Δ ≤
          ‖stackedResidualMap W mObs Φ mPhys α (ψStar + Δ) -
            stackedResidualMap W mObs Φ mPhys α ψStar‖ := Iff.rfl

/-- Existential restricted stability predicate asserting `PaperLib.Matrix.IsRestrictedStableWith`
for some `κ > 0`. -/
@[expose] def IsRestrictedStable {d q : ℕ} {n : Fin d → ℕ}
    (W : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ)
    (Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q))
    (mPhys α : ℝ) (ψStar : ((k : Fin d) → Fin (n k)) → ℝ) (lam : ℝ) : Prop :=
  ∃ κ, IsRestrictedStableWith W mObs Φ mPhys α ψStar lam κ

/-- Definitional expansion of `PaperLib.Matrix.IsRestrictedStable`. -/
theorem isRestrictedStable_def {d q : ℕ} {n : Fin d → ℕ}
    (W : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ)
    (Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q))
    (mPhys α : ℝ) (ψStar : ((k : Fin d) → Fin (n k)) → ℝ) (lam : ℝ) :
    IsRestrictedStable W mObs Φ mPhys α ψStar lam ↔
      ∃ κ, IsRestrictedStableWith W mObs Φ mPhys α ψStar lam κ := Iff.rfl

/-- Simplification equivalence for `PaperLib.Matrix.IsRestrictedStable`. -/
@[grind =] theorem isRestrictedStable_iff {d q : ℕ} {n : Fin d → ℕ}
    {W : ((k : Fin d) → Fin (n k)) → ℝ} {mObs : ℝ}
    {Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q)}
    {mPhys α : ℝ} {ψStar : ((k : Fin d) → Fin (n k)) → ℝ} {lam : ℝ} :
    IsRestrictedStable W mObs Φ mPhys α ψStar lam ↔
      ∃ κ, IsRestrictedStableWith W mObs Φ mPhys α ψStar lam κ := Iff.rfl

end ModelDefs

/-! ### 2. Convexity, gauge-ball compactness, solvability, and dynamic weight bounds -/

section ConvexityAndExistence

private lemma norm_sq_combo_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
    calc ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
      _ = a * ‖u‖ + b * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb]
  have hsq_tri : ‖a • u + b • v‖ ^ 2 ≤ (a * ‖u‖ + b * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : 0 ≤ (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) - (a * ‖u‖ + b * ‖v‖) ^ 2 := by
    have hid : (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) - (a * ‖u‖ + b * ‖v‖) ^ 2 =
        a * b * (‖u‖ - ‖v‖) ^ 2 := by linear_combination (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) * hab.symm
    rw [hid]
    exact mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

private lemma continuous_linearMap_of_pi {ι : Type*} [Finite ι]
    {F : Type*} [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    [ContinuousAdd F] [ContinuousSMul ℝ F]
    (L : (ι → ℝ) →ₗ[ℝ] F) : Continuous L := by
  classical
  let _ := Fintype.ofFinite ι
  have heq : (L : (ι → ℝ) → F) = fun v ↦ ∑ i : ι, v i • L (Pi.single i 1) := by
    ext v
    have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ L.map_smul (v i) (Pi.single i 1)
  rw [heq]
  fun_prop

/-- Nonnegativity of `PaperLib.Matrix.maskedFrobeniusResidual` when `0 ≤ mObs`. -/
theorem maskedFrobeniusResidual_nonneg {d : ℕ} {n : Fin d → ℕ}
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) {mObs : ℝ} (hmObs : 0 ≤ mObs)
    (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    0 ≤ maskedFrobeniusResidual W Y mObs ψ := by
  rw [maskedFrobeniusResidual_def]; positivity

/-- Continuity of `PaperLib.Matrix.maskedFrobeniusResidual`. -/
theorem continuous_maskedFrobeniusResidual {d : ℕ} {n : Fin d → ℕ}
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ) :
    Continuous (maskedFrobeniusResidual W Y mObs) := by
  have heq : maskedFrobeniusResidual W Y mObs =
      fun ψ ↦ (1 / mObs) * ∑ I : (k : Fin d) → Fin (n k),
        (W I * (ψ I - Y I)) * (W I * (ψ I - Y I)) := by
    ext ψ
    rw [maskedFrobeniusResidual_def, sq_frobeniusNorm, frobeniusInner_def]
    rfl
  rw [heq]
  fun_prop

/-- Convexity of `PaperLib.Matrix.maskedFrobeniusResidual` on any convex set `K` when
`0 ≤ mObs`. -/
theorem convexOn_maskedFrobeniusResidual {d : ℕ} {n : Fin d → ℕ}
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) {mObs : ℝ} (hmObs : 0 ≤ mObs)
    {K : Set (((k : Fin d) → Fin (n k)) → ℝ)} (hK : Convex ℝ K) :
    ConvexOn ℝ K (maskedFrobeniusResidual W Y mObs) := by
  refine ⟨hK, fun ψ₁ _ ψ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, maskedFrobeniusResidual_def, frobeniusNorm_eq_norm]
  have haff : W * ((a • ψ₁ + b • ψ₂) - Y) = a • (W * (ψ₁ - Y)) + b • (W * (ψ₂ - Y)) := by
    ext I
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination W I * Y I * hab
  rw [haff, map_add, map_smul, map_smul]
  have hle := norm_sq_combo_le (tensorEuclideanEquiv (W * (ψ₁ - Y)))
    (tensorEuclideanEquiv (W * (ψ₂ - Y))) ha hb hab
  calc (1 / mObs) * ‖a • tensorEuclideanEquiv (W * (ψ₁ - Y)) +
          b • tensorEuclideanEquiv (W * (ψ₂ - Y))‖ ^ 2
      ≤ (1 / mObs) * (a * ‖tensorEuclideanEquiv (W * (ψ₁ - Y))‖ ^ 2 +
          b * ‖tensorEuclideanEquiv (W * (ψ₂ - Y))‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hmObs)
    _ = a * ((1 / mObs) * ‖tensorEuclideanEquiv (W * (ψ₁ - Y))‖ ^ 2) +
          b * ((1 / mObs) * ‖tensorEuclideanEquiv (W * (ψ₂ - Y))‖ ^ 2) := by ring

/-- Nonnegativity of `PaperLib.Matrix.quadraticResidualPenalty` when `0 ≤ mPhys`. -/
theorem quadraticResidualPenalty_nonneg {d q : ℕ} {n : Fin d → ℕ}
    (Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q))
    {mPhys : ℝ} (hmPhys : 0 ≤ mPhys) (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    0 ≤ quadraticResidualPenalty Φ mPhys ψ := by
  rw [quadraticResidualPenalty_def]; positivity

/-- Continuity of `PaperLib.Matrix.quadraticResidualPenalty` when `Φ` is continuous. -/
theorem continuous_quadraticResidualPenalty {d q : ℕ} {n : Fin d → ℕ}
    {Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q)}
    (hΦ : Continuous Φ) (mPhys : ℝ) :
    Continuous (quadraticResidualPenalty Φ mPhys) :=
  continuous_const.mul (hΦ.norm.pow 2)

/-- Convexity of `PaperLib.Matrix.quadraticResidualPenalty` on a convex set `K` whenever
`0 ≤ mPhys` and `Φ` preserves affine combinations on `K`. -/
theorem convexOn_quadraticResidualPenalty {d q : ℕ} {n : Fin d → ℕ}
    {Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q)}
    {mPhys : ℝ} (hmPhys : 0 ≤ mPhys)
    {K : Set (((k : Fin d) → Fin (n k)) → ℝ)} (hK : Convex ℝ K)
    (hAff : ∀ ψ₁ ∈ K, ∀ ψ₂ ∈ K, ∀ a b : ℝ, a + b = 1 →
      Φ (a • ψ₁ + b • ψ₂) = a • Φ ψ₁ + b • Φ ψ₂) :
    ConvexOn ℝ K (quadraticResidualPenalty Φ mPhys) := by
  refine ⟨hK, fun ψ₁ hψ₁ ψ₂ hψ₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, quadraticResidualPenalty_def]
  rw [hAff ψ₁ hψ₁ ψ₂ hψ₂ a b hab]
  have hle := norm_sq_combo_le (Φ ψ₁) (Φ ψ₂) ha hb hab
  calc (1 / mPhys) * ‖a • Φ ψ₁ + b • Φ ψ₂‖ ^ 2
      ≤ (1 / mPhys) * (a * ‖Φ ψ₁‖ ^ 2 + b * ‖Φ ψ₂‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hmPhys)
    _ = a * ((1 / mPhys) * ‖Φ ψ₁‖ ^ 2) + b * ((1 / mPhys) * ‖Φ ψ₂‖ ^ 2) := by ring

/-- When `Φ ψ = L ψ + c` for a linear map `L` and offset `c`,
`PaperLib.Matrix.quadraticResidualPenalty` is continuous and convex on any convex set `K`
(`0 ≤ mPhys`). -/
theorem convexOn_quadraticResidualPenalty_linear {d q : ℕ} {n : Fin d → ℕ}
    (L : (((k : Fin d) → Fin (n k)) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin q))
    (c : EuclideanSpace ℝ (Fin q)) {mPhys : ℝ} (hmPhys : 0 ≤ mPhys)
    {K : Set (((k : Fin d) → Fin (n k)) → ℝ)} (hK : Convex ℝ K) :
    Continuous (quadraticResidualPenalty (fun ψ ↦ L ψ + c) mPhys) ∧
      ConvexOn ℝ K (quadraticResidualPenalty (fun ψ ↦ L ψ + c) mPhys) := by
  refine ⟨continuous_quadraticResidualPenalty
    ((continuous_linearMap_of_pi L).add continuous_const) mPhys, ?_⟩
  refine convexOn_quadraticResidualPenalty hmPhys hK fun ψ₁ _ ψ₂ _ a b hab ↦ ?_
  calc L (a • ψ₁ + b • ψ₂) + c
      = a • L ψ₁ + b • L ψ₂ + (a • c + b • c) := by
        rw [map_add, L.map_smul, L.map_smul, ← add_smul, hab, one_smul]
    _ = a • (L ψ₁ + c) + b • (L ψ₂ + c) := by
        rw [smul_add, smul_add]; abel

/-- Convexity of `PaperLib.Matrix.penalizedGaugeObjective` on `K` for `0 ≤ mObs`, `0 ≤ α`,
`α ≤ 1`, and `ConvexOn ℝ K P`. -/
theorem convexOn_penalizedGaugeObjective {d : ℕ} {n : Fin d → ℕ}
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) {mObs : ℝ} (hmObs : 0 ≤ mObs)
    {P : (((k : Fin d) → Fin (n k)) → ℝ) → ℝ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {K : Set (((k : Fin d) → Fin (n k)) → ℝ)} (hP : ConvexOn ℝ K P) :
    ConvexOn ℝ K (penalizedGaugeObjective W Y mObs P α) :=
  ((convexOn_maskedFrobeniusResidual W Y hmObs hP.1).smul hα0).add
    (hP.smul (sub_nonneg.mpr hα1))

/-- For `0 < d`, `∀ k, 0 < n k`, and `0 ≤ lam`, `PaperLib.Matrix.signGaugeBall d n lam` equals
`lam • PaperLib.Matrix.signGaugePolytope d n 1`. -/
theorem signGaugeBall_eq_smul_signGaugePolytope_one {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (hlam : 0 ≤ lam) :
    signGaugeBall d n lam = lam • signGaugePolytope d n 1 := by
  ext ψ; exact signGaugeNorm_le_iff_mem_smul hd hn hlam

/-- For `0 < d`, `∀ k, 0 < n k`, and `0 < lam`, `PaperLib.Matrix.signGaugeBall d n lam` equals
`PaperLib.Matrix.signGaugePolytope d n lam`. -/
theorem signGaugeBall_eq_signGaugePolytope {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (hlam : 0 < lam) :
    signGaugeBall d n lam = signGaugePolytope d n lam := by
  ext ψ; exact signGaugeNorm_le_iff_mem hd hn hlam

/-- For `0 ≤ lam`, `PaperLib.Matrix.signGaugeBall d n lam` is nonempty (containing `0`). -/
theorem nonempty_signGaugeBall {d : ℕ} {n : Fin d → ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    (signGaugeBall d n lam).Nonempty :=
  ⟨0, by simp [hlam]⟩

/-- For `0 < d`, `∀ k, 0 < n k`, and `0 ≤ lam`, `PaperLib.Matrix.signGaugeBall d n lam` is
convex. -/
theorem convex_signGaugeBall {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (hlam : 0 ≤ lam) :
    Convex ℝ (signGaugeBall d n lam) := by
  rw [signGaugeBall_eq_smul_signGaugePolytope_one hd hn hlam]
  exact (convex_signGaugePolytope d n 1).smul lam

/-- For `0 < d`, `∀ k, 0 < n k`, and `0 ≤ lam`, `PaperLib.Matrix.signGaugeBall d n lam` is
compact. -/
theorem isCompact_signGaugeBall {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (hlam : 0 ≤ lam) :
    IsCompact (signGaugeBall d n lam) := by
  rw [signGaugeBall_eq_smul_signGaugePolytope_one hd hn hlam]
  exact (isCompact_signGaugePolytope d n 1).image
    (by fun_prop : Continuous fun x : ((k : Fin d) → Fin (n k)) → ℝ ↦ lam • x)

/-- Weierstrass global minimizer existence: for `0 < d`, `∀ k, 0 < n k`, `0 ≤ lam`, and any penalty
`P` continuous on `PaperLib.Matrix.signGaugeBall d n lam`, there exists a globally optimal solution
`ψHat` satisfying `PaperLib.Matrix.IsPenalizedGaugeOptimal W Y mObs P α lam ψHat`. -/
theorem exists_isPenalizedGaugeOptimal {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (hlam : 0 ≤ lam)
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ)
    {P : (((k : Fin d) → Fin (n k)) → ℝ) → ℝ}
    (hP : ContinuousOn P (signGaugeBall d n lam)) (α : ℝ) :
    ∃ ψHat, IsPenalizedGaugeOptimal W Y mObs P α lam ψHat := by
  have hcont : ContinuousOn (penalizedGaugeObjective W Y mObs P α) (signGaugeBall d n lam) :=
    (continuous_const.mul (continuous_maskedFrobeniusResidual W Y mObs)).continuousOn.add
      (continuousOn_const.mul hP)
  obtain ⟨ψHat, hmem, hmin⟩ :=
    (isCompact_signGaugeBall hd hn hlam).exists_isMinOn (nonempty_signGaugeBall hlam) hcont
  exact ⟨ψHat, hmem, fun ψ hψ ↦ hmin hψ⟩

/-- Dynamic penalty weight ratio lower bound: `0 ≤ penaltyWeightRatio r p` for `0 ≤ r`, `0 ≤ p`. -/
theorem penaltyWeightRatio_nonneg {r p : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) :
    0 ≤ penaltyWeightRatio r p :=
  div_nonneg hr (add_nonneg hr hp)

/-- Dynamic penalty weight ratio upper bound: `penaltyWeightRatio r p ≤ 1` for `0 ≤ r`, `0 ≤ p`. -/
theorem penaltyWeightRatio_le_one {r p : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) :
    penaltyWeightRatio r p ≤ 1 := by
  rw [penaltyWeightRatio_def]
  rcases (add_nonneg hr hp).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact div_le_one_of_le₀ (le_add_of_nonneg_right hp) hpos.le

/-- Complementary dynamic weight identity `1 - penaltyWeightRatio r p = p / (r + p)` when
`0 < r + p`. -/
theorem one_sub_penaltyWeightRatio {r p : ℝ} (hpos : 0 < r + p) :
    1 - penaltyWeightRatio r p = p / (r + p) := by
  rw [penaltyWeightRatio_def]
  field_simp [hpos.ne']
  ring

end ConvexityAndExistence

/-! ### 3. Stacked objective identity, deterministic error bound, and affine injectivity -/

section ErrorBoundAndStability

/-- Exact squared Euclidean norm identity for `PaperLib.Matrix.stackedResidualMap` minus
`PaperLib.Matrix.stackedTargetVec` (`0 < mObs`, `0 < mPhys`, `0 ≤ α`, `α ≤ 1`). -/
theorem sq_norm_stackedResidualMap_sub_stackedTargetVec {d q : ℕ} {n : Fin d → ℕ}
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) {mObs : ℝ} (hmObs : 0 < mObs)
    (Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q))
    {mPhys α : ℝ} (hmPhys : 0 < mPhys) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    ‖stackedResidualMap W mObs Φ mPhys α ψ - stackedTargetVec W Y mObs α‖ ^ 2 =
      (α / mObs) * frobeniusNorm (W * (ψ - Y)) ^ 2 +
        ((1 - α) / mPhys) * ‖Φ ψ‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  have hinl :
      (∑ p : Fin (∏ k : Fin d, n k),
          ‖(stackedResidualMap W mObs Φ mPhys α ψ -
              stackedTargetVec W Y mObs α).ofLp (Sum.inl p)‖ ^ 2) =
        (α / mObs) * frobeniusNorm (W * (ψ - Y)) ^ 2 := by
    have hterm : ∀ p : Fin (∏ k : Fin d, n k),
        ‖(stackedResidualMap W mObs Φ mPhys α ψ -
            stackedTargetVec W Y mObs α).ofLp (Sum.inl p)‖ ^ 2 =
          (α / mObs) * (colMajorVecEquiv ℝ n (W * (ψ - Y)) p *
            colMajorVecEquiv ℝ n (W * (ψ - Y)) p) := fun p ↦ by
      simp only [WithLp.ofLp_sub, Pi.sub_apply, ofLp_stackedResidualMap_inl,
        ofLp_stackedTargetVec_inl, Real.norm_eq_abs, sq_abs]
      have hvec : colMajorVecEquiv ℝ n (W * ψ) p - colMajorVecEquiv ℝ n (W * Y) p =
          colMajorVecEquiv ℝ n (W * (ψ - Y)) p := by
        rw [mul_sub, map_sub, Pi.sub_apply]
      rw [← mul_sub, hvec, mul_pow, Real.sq_sqrt (div_nonneg hα0 hmObs.le), sq]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    calc ∑ p : Fin (∏ k : Fin d, n k),
          colMajorVecEquiv ℝ n (W * (ψ - Y)) p * colMajorVecEquiv ℝ n (W * (ψ - Y)) p
        = colMajorVecEquiv ℝ n (W * (ψ - Y)) ⬝ᵥ colMajorVecEquiv ℝ n (W * (ψ - Y)) := rfl
      _ = frobeniusInner (W * (ψ - Y)) (W * (ψ - Y)) :=
          dotProduct_colMajorVecEquiv_eq_frobeniusInner n _ _
      _ = frobeniusNorm (W * (ψ - Y)) ^ 2 := (sq_frobeniusNorm _).symm
  have hinr :
      (∑ j : Fin q,
          ‖(stackedResidualMap W mObs Φ mPhys α ψ -
              stackedTargetVec W Y mObs α).ofLp (Sum.inr j)‖ ^ 2) =
        ((1 - α) / mPhys) * ‖Φ ψ‖ ^ 2 := by
    have hterm : ∀ j : Fin q,
        ‖(stackedResidualMap W mObs Φ mPhys α ψ -
            stackedTargetVec W Y mObs α).ofLp (Sum.inr j)‖ ^ 2 =
          ((1 - α) / mPhys) * ‖(Φ ψ).ofLp j‖ ^ 2 := fun j ↦ by
      simp only [WithLp.ofLp_sub, Pi.sub_apply, ofLp_stackedResidualMap_inr,
        ofLp_stackedTargetVec_inr, sub_zero, Real.norm_eq_abs, sq_abs]
      rw [mul_pow, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hα1) hmPhys.le)]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [PiLp.norm_sq_eq_of_L2]
  rw [hinl, hinr]

/-- Equivalence between the squared residual norm `‖A_α(ψ) - b‖_2^2` and
`PaperLib.Matrix.penalizedGaugeObjective` with `PaperLib.Matrix.quadraticResidualPenalty`. -/
theorem sq_norm_stackedResidualMap_sub_eq_penalizedGaugeObjective {d q : ℕ} {n : Fin d → ℕ}
    (W Y : ((k : Fin d) → Fin (n k)) → ℝ) {mObs : ℝ} (hmObs : 0 < mObs)
    (Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q))
    {mPhys α : ℝ} (hmPhys : 0 < mPhys) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    ‖stackedResidualMap W mObs Φ mPhys α ψ - stackedTargetVec W Y mObs α‖ ^ 2 =
      penalizedGaugeObjective W Y mObs (quadraticResidualPenalty Φ mPhys) α ψ := by
  rw [sq_norm_stackedResidualMap_sub_stackedTargetVec W Y hmObs Φ hmPhys hα0 hα1 ψ,
    penalizedGaugeObjective_def, maskedFrobeniusResidual_def, quadraticResidualPenalty_def]
  ring

/-- Deterministic Frobenius estimation error bound for convex-penalized gauge-ball tensor
completion under masked additive noise, ground-truth gauge feasibility, and restricted stability. -/
theorem frobeniusNorm_sub_le_of_isPenalizedGaugeOptimal {d q : ℕ} {n : Fin d → ℕ}
    {W Y ψStar ε ψHat : ((k : Fin d) → Fin (n k)) → ℝ}
    {mObs mPhys α lam κ : ℝ}
    {Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q)}
    (hmObs : 0 < mObs) (hmPhys : 0 < mPhys) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hNoise : W * Y = W * (ψStar + ε))
    (hFeas : signGaugeNorm ψStar ≤ lam)
    (hStab : IsRestrictedStableWith W mObs Φ mPhys α ψStar lam κ)
    (hOpt : IsPenalizedGaugeOptimal W Y mObs (quadraticResidualPenalty Φ mPhys) α lam ψHat) :
    frobeniusNorm (ψHat - ψStar) ≤
      (2 / κ) * Real.sqrt ((α / mObs) * frobeniusNorm (W * ε) ^ 2 +
        ((1 - α) / mPhys) * ‖Φ ψStar‖ ^ 2) := by
  let A := stackedResidualMap W mObs Φ mPhys α
  let b := stackedTargetVec (q := q) W Y mObs α
  have hΔ_mem : ψHat - ψStar ∈ signGaugePerturbationSet ψStar lam := by
    rw [mem_signGaugePerturbationSet_iff, add_sub_cancel]
    exact hOpt.1
  obtain ⟨hκ_pos, hStab_bound⟩ := hStab
  have hlow : κ * frobeniusNorm (ψHat - ψStar) ≤ ‖A ψHat - A ψStar‖ := by
    simpa only [A, add_sub_cancel] using hStab_bound (ψHat - ψStar) hΔ_mem
  have htri : ‖A ψHat - A ψStar‖ ≤ ‖A ψHat - b‖ + ‖A ψStar - b‖ := by
    have hsplit : A ψHat - A ψStar = (A ψHat - b) - (A ψStar - b) := by abel
    rw [hsplit]
    exact norm_sub_le _ _
  have hsq_opt : ‖A ψHat - b‖ ^ 2 ≤ ‖A ψStar - b‖ ^ 2 := by
    rw [sq_norm_stackedResidualMap_sub_eq_penalizedGaugeObjective W Y hmObs Φ hmPhys hα0 hα1,
      sq_norm_stackedResidualMap_sub_eq_penalizedGaugeObjective W Y hmObs Φ hmPhys hα0 hα1]
    exact hOpt.2 ψStar hFeas
  have hnorm_opt : ‖A ψHat - b‖ ≤ ‖A ψStar - b‖ := by
    have hsqrt := Real.sqrt_le_sqrt hsq_opt
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hmask_err : W * (ψStar - Y) = -(W * ε) := by
    rw [mul_sub, hNoise, mul_add]; abel
  have htrue_res :
      ‖A ψStar - b‖ = Real.sqrt ((α / mObs) * frobeniusNorm (W * ε) ^ 2 +
        ((1 - α) / mPhys) * ‖Φ ψStar‖ ^ 2) := by
    have hsq := sq_norm_stackedResidualMap_sub_stackedTargetVec W Y hmObs Φ hmPhys hα0 hα1 ψStar
    rw [hmask_err, frobeniusNorm_neg] at hsq
    have hsqrt := congr_arg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hcomb : κ * frobeniusNorm (ψHat - ψStar) ≤
      2 * Real.sqrt ((α / mObs) * frobeniusNorm (W * ε) ^ 2 +
        ((1 - α) / mPhys) * ‖Φ ψStar‖ ^ 2) := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀' hκ_pos]
  exact hcomb

/-- Exact recovery in the noiseless and zero-mismatch limit (`W * ε = 0` and `Φ ψStar = 0`) under
restricted stability. -/
theorem eq_of_isPenalizedGaugeOptimal_of_zero_noise_mismatch {d q : ℕ} {n : Fin d → ℕ}
    {W Y ψStar ε ψHat : ((k : Fin d) → Fin (n k)) → ℝ}
    {mObs mPhys α lam : ℝ}
    {Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q)}
    (hmObs : 0 < mObs) (hmPhys : 0 < mPhys) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hNoise : W * Y = W * (ψStar + ε))
    (hFeas : signGaugeNorm ψStar ≤ lam)
    (hStab : IsRestrictedStable W mObs Φ mPhys α ψStar lam)
    (hOpt : IsPenalizedGaugeOptimal W Y mObs (quadraticResidualPenalty Φ mPhys) α lam ψHat)
    (hε : W * ε = 0) (hΦ : Φ ψStar = 0) :
    ψHat = ψStar := by
  obtain ⟨κ, hκ⟩ := hStab
  have hbd := frobeniusNorm_sub_le_of_isPenalizedGaugeOptimal
    hmObs hmPhys hα0 hα1 hNoise hFeas hκ hOpt
  rw [hε, hΦ, frobeniusNorm_zero, norm_zero] at hbd
  norm_num at hbd
  have hzero : frobeniusNorm (ψHat - ψStar) = 0 :=
    le_antisymm hbd (frobeniusNorm_nonneg _)
  exact sub_eq_zero.mp ((frobeniusNorm_eq_zero _).mp hzero)

/-- For `0 < mObs`, `0 < mPhys`, `0 < α`, and `α < 1`, injectivity of the joint scaled linear map
`v ↦ (√(α / mObs) • (W * v), √((1 - α) / mPhys) • L v)` is equivalent to trivial intersection of
the mask nullspace and `ker L`. -/
theorem injective_jointAffineMap_iff {d q : ℕ} {n : Fin d → ℕ}
    (W : ((k : Fin d) → Fin (n k)) → ℝ) {mObs mPhys α : ℝ}
    (L : (((k : Fin d) → Fin (n k)) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin q))
    (hmObs : 0 < mObs) (hmPhys : 0 < mPhys) (hα0 : 0 < α) (hα1 : α < 1) :
    Function.Injective (fun v : ((k : Fin d) → Fin (n k)) → ℝ ↦
      (Real.sqrt (α / mObs) • (W * v), Real.sqrt ((1 - α) / mPhys) • L v)) ↔
      ∀ v : ((k : Fin d) → Fin (n k)) → ℝ, W * v = 0 → L v = 0 → v = 0 := by
  have hs1 : Real.sqrt (α / mObs) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hα0 hmObs)).ne'
  have hs2 : Real.sqrt ((1 - α) / mPhys) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hα1) hmPhys)).ne'
  constructor
  · intro hInj v hW hL
    apply hInj
    simp [hW, hL]
  · intro hKer u v huv
    rcases Prod.mk.inj huv with ⟨h1, h2⟩
    have hWu : W * (u - v) = 0 := by
      rw [mul_sub, sub_eq_zero]
      exact smul_right_injective _ hs1 h1
    have hLu : L (u - v) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact smul_right_injective _ hs2 h2
    exact sub_eq_zero.mp (hKer (u - v) hWu hLu)

/-- Affine injectivity criterion: if `Φ ψ = L ψ + c` for a linear map `L` and offset `c`, and
`v ↦ (√(α / mObs) • (W * v), √((1 - α) / mPhys) • L v)` is injective, then there exists `κ > 0`
bounding `‖stackedResidualMap W mObs Φ mPhys α (ψ + Δ) - stackedResidualMap W mObs Φ mPhys α ψ‖`
from below by `κ * frobeniusNorm Δ` uniformly over all `ψ` and `Δ`. -/
theorem exists_restrictedStable_of_affine_injective {d q : ℕ} {n : Fin d → ℕ}
    (W : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ)
    {Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q)}
    (L : (((k : Fin d) → Fin (n k)) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin q))
    (c : EuclideanSpace ℝ (Fin q)) (hΦ : ∀ ψ, Φ ψ = L ψ + c)
    (mPhys α : ℝ)
    (hInj : Function.Injective (fun v : ((k : Fin d) → Fin (n k)) → ℝ ↦
      (Real.sqrt (α / mObs) • (W * v), Real.sqrt ((1 - α) / mPhys) • L v))) :
    ∃ κ > 0, ∀ ψ Δ : ((k : Fin d) → Fin (n k)) → ℝ,
      κ * frobeniusNorm Δ ≤
        ‖stackedResidualMap W mObs Φ mPhys α (ψ + Δ) -
          stackedResidualMap W mObs Φ mPhys α ψ‖ := by
  let T : (((k : Fin d) → Fin (n k)) → ℝ) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (∏ k : Fin d, n k) ⊕ Fin q) :=
    { toFun := stackedResidualMap W mObs L mPhys α
      map_add' := fun u v ↦ by
        ext s; cases s with
        | inl p => simp [mul_add]
        | inr j => simp [mul_add]
      map_smul' := fun r v ↦ by
        ext s; cases s with
        | inl p =>
          simp only [WithLp.ofLp_smul, Pi.smul_apply, ofLp_stackedResidualMap_inl,
            RingHom.id_apply, smul_eq_mul]
          have hmul : W * (r • v) = r • (W * v) := by
            ext I; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hmul, map_smul, Pi.smul_apply, smul_eq_mul]
          ring
        | inr j =>
          simp only [WithLp.ofLp_smul, Pi.smul_apply, ofLp_stackedResidualMap_inr, L.map_smul,
            RingHom.id_apply, smul_eq_mul]
          ring }
  have hdiff_eq : ∀ ψ Δ : ((k : Fin d) → Fin (n k)) → ℝ,
      stackedResidualMap W mObs Φ mPhys α (ψ + Δ) -
        stackedResidualMap W mObs Φ mPhys α ψ = T Δ := by
    intro ψ Δ
    ext s; cases s with
    | inl p =>
      simp only [WithLp.ofLp_sub, Pi.sub_apply, ofLp_stackedResidualMap_inl, T,
        LinearMap.coe_mk, AddHom.coe_mk]
      have hvec : colMajorVecEquiv ℝ n (W * (ψ + Δ)) p - colMajorVecEquiv ℝ n (W * ψ) p =
          colMajorVecEquiv ℝ n (W * Δ) p := by
        rw [mul_add, map_add, Pi.add_apply, add_sub_cancel_left]
      rw [← mul_sub, hvec]
    | inr j =>
      simp only [WithLp.ofLp_sub, Pi.sub_apply, ofLp_stackedResidualMap_inr, hΦ, map_add,
        WithLp.ofLp_add, Pi.add_apply, T, LinearMap.coe_mk, AddHom.coe_mk]
      ring
  by_cases hemp : IsEmpty ((k : Fin d) → Fin (n k))
  · refine ⟨1, zero_lt_one, fun ψ Δ ↦ ?_⟩
    have hΔ0 : Δ = 0 := funext fun I ↦ False.elim (hemp.false I)
    simp [hΔ0]
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨I₀⟩ := hemp
    let S : Set (EuclideanSpace ℝ ((k : Fin d) → Fin (n k))) := Metric.sphere 0 1
    have hS_compact : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      refine ⟨tensorEuclideanEquiv (Pi.single I₀ 1), ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_tensorEuclideanEquiv, frobeniusNorm_def,
        frobeniusInner_def, Finset.sum_eq_single I₀]
      · simp
      · intro I _ hne; simp [Pi.single_eq_of_ne hne]
      · exact fun h ↦ False.elim (h (Finset.mem_univ I₀))
    let f : EuclideanSpace ℝ ((k : Fin d) → Fin (n k)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (∏ k : Fin d, n k) ⊕ Fin q) :=
      T.comp tensorEuclideanEquiv.symm.toLinearMap
    have hf_cont : Continuous (fun u ↦ ‖f u‖) := by
      have heq_f : (f : EuclideanSpace ℝ ((k : Fin d) → Fin (n k)) → _) =
          fun u ↦ ∑ I : (k : Fin d) → Fin (n k), u.ofLp I • f (EuclideanSpace.single I 1) := by
        ext u s
        have hu : u = ∑ I : (k : Fin d) → Fin (n k), u.ofLp I • EuclideanSpace.single I 1 := by
          ext J
          simp [WithLp.ofLp_sum, Pi.single_apply]
        conv_lhs => rw [hu]
        rw [map_sum]
        simp [f.map_smul]
      have hcont_map : Continuous f := by rw [heq_f]; fun_prop
      exact hcont_map.norm
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := hS_compact.exists_isMinOn hS_ne hf_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hu₀S
    have hκ_pos : 0 < ‖f u₀‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ ?_
      have hfu0 : f u₀ = 0 := norm_eq_zero.mp h0.symm
      let v₀ := tensorEuclideanEquiv.symm u₀
      have hTv0 : T v₀ = 0 := hfu0
      have hjv0 : (Real.sqrt (α / mObs) • (W * v₀), Real.sqrt ((1 - α) / mPhys) • L v₀) =
          (Real.sqrt (α / mObs) • (W * 0), Real.sqrt ((1 - α) / mPhys) • L 0) := by
        refine Prod.ext ?_ ?_
        · rw [mul_zero, smul_zero]
          apply (colMajorVecEquiv ℝ n).injective
          rw [map_zero]
          ext p
          have hp := congr_arg (fun z ↦ z.ofLp (Sum.inl p)) hTv0
          simpa [T, map_smul] using hp
        · rw [map_zero, smul_zero]
          ext j
          have hj := congr_arg (fun z ↦ z.ofLp (Sum.inr j)) hTv0
          simpa [T] using hj
      have hv0 : v₀ = 0 := hInj hjv0
      have hu0_zero : u₀ = 0 := by
        rw [← tensorEuclideanEquiv.apply_symm_apply u₀]
        change tensorEuclideanEquiv v₀ = 0
        rw [hv0, map_zero]
      simp [hu0_zero] at hu₀_norm
    refine ⟨‖f u₀‖, hκ_pos, fun ψ Δ ↦ ?_⟩
    rw [hdiff_eq]
    by_cases hΔ : Δ = 0
    · simp [hΔ]
    · have hr_pos : 0 < frobeniusNorm Δ :=
        lt_of_le_of_ne (frobeniusNorm_nonneg Δ)
          (Ne.symm (mt (frobeniusNorm_eq_zero Δ).mp hΔ))
      let u := (frobeniusNorm Δ)⁻¹ • tensorEuclideanEquiv Δ
      have huS : u ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right]
        dsimp only [u]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
          norm_tensorEuclideanEquiv, inv_mul_cancel₀ hr_pos.ne']
      have hmin_u : ‖f u₀‖ ≤ ‖f u‖ := hu₀_min huS
      have hfu_eq : f u = (frobeniusNorm Δ)⁻¹ • T Δ := by
        dsimp only [f, u]
        rw [LinearMap.comp_apply, map_smul, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply, T.map_smul]
      rw [hfu_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)] at hmin_u
      calc ‖f u₀‖ * frobeniusNorm Δ
          ≤ ((frobeniusNorm Δ)⁻¹ * ‖T Δ‖) * frobeniusNorm Δ :=
            mul_le_mul_of_nonneg_right hmin_u hr_pos.le
        _ = ‖T Δ‖ := by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]

/-- Global restricted stability corollary: under the hypotheses of
`PaperLib.Matrix.exists_restrictedStable_of_affine_injective`,
`PaperLib.Matrix.IsRestrictedStable` holds for every reference tensor `ψStar` and every radius
`lam`. -/
theorem isRestrictedStable_of_affine_injective {d q : ℕ} {n : Fin d → ℕ}
    (W : ((k : Fin d) → Fin (n k)) → ℝ) (mObs : ℝ)
    {Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q)}
    (L : (((k : Fin d) → Fin (n k)) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin q))
    (c : EuclideanSpace ℝ (Fin q)) (hΦ : ∀ ψ, Φ ψ = L ψ + c)
    (mPhys α : ℝ)
    (hInj : Function.Injective (fun v : ((k : Fin d) → Fin (n k)) → ℝ ↦
      (Real.sqrt (α / mObs) • (W * v), Real.sqrt ((1 - α) / mPhys) • L v)))
    (ψStar : ((k : Fin d) → Fin (n k)) → ℝ) (lam : ℝ) :
    IsRestrictedStable W mObs Φ mPhys α ψStar lam := by
  obtain ⟨κ, hκ, hbd⟩ := exists_restrictedStable_of_affine_injective W mObs L c hΦ mPhys α hInj
  exact ⟨κ, hκ, fun Δ _ ↦ hbd ψStar Δ⟩

/-- Interior-weight criterion: for `0 < mObs`, `0 < mPhys`, `0 < α`, and `α < 1`, if
`Φ ψ = L ψ + c` and `W * v = 0 ∧ L v = 0 → v = 0`, then `PaperLib.Matrix.IsRestrictedStable` holds
for every `ψStar` and `lam`. -/
theorem isRestrictedStable_of_trivial_inter_ker {d q : ℕ} {n : Fin d → ℕ}
    (W : ((k : Fin d) → Fin (n k)) → ℝ) {mObs mPhys α : ℝ}
    {Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q)}
    (L : (((k : Fin d) → Fin (n k)) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin q))
    (c : EuclideanSpace ℝ (Fin q)) (hΦ : ∀ ψ, Φ ψ = L ψ + c)
    (hmObs : 0 < mObs) (hmPhys : 0 < mPhys) (hα0 : 0 < α) (hα1 : α < 1)
    (hKer : ∀ v : ((k : Fin d) → Fin (n k)) → ℝ, W * v = 0 → L v = 0 → v = 0)
    (ψStar : ((k : Fin d) → Fin (n k)) → ℝ) (lam : ℝ) :
    IsRestrictedStable W mObs Φ mPhys α ψStar lam :=
  isRestrictedStable_of_affine_injective W mObs L c hΦ mPhys α
    ((injective_jointAffineMap_iff W L hmObs hmPhys hα0 hα1).mpr hKer) ψStar lam

end ErrorBoundAndStability

/-! ### 4. Missing-slice failure and cross-slice affine restoration benchmarks -/

section ObservabilityWitnesses

/-- Unobserved-entry failure at `α = 1`: if `0 < d`, `∀ k, 0 < n k`, `W I₀ = 0` at some multi-index
`I₀`, and `PaperLib.Matrix.signGaugeNorm ψStar < lam`, then restricted stability fails at
`α = 1`. -/
theorem not_isRestrictedStable_one_of_zero_entry {d q : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k)
    {W ψStar : ((k : Fin d) → Fin (n k)) → ℝ} {I₀ : (k : Fin d) → Fin (n k)}
    (hW : W I₀ = 0) (mObs : ℝ)
    (Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q))
    (mPhys : ℝ) {lam : ℝ} (hlam : signGaugeNorm ψStar < lam) :
    ¬ IsRestrictedStable W mObs Φ mPhys 1 ψStar lam := by
  rintro ⟨κ, hκ, hStab⟩
  set δ : ℝ := lam - signGaugeNorm ψStar
  have hδ_pos : 0 < δ := sub_pos.mpr hlam
  let Δ : ((k : Fin d) → Fin (n k)) → ℝ := δ • Pi.single I₀ 1
  have hΔ_gauge : signGaugeNorm Δ ≤ δ := by
    rw [signGaugeNorm_smul hd hn, abs_of_pos hδ_pos]
    have he1 : signGaugeNorm (Pi.single I₀ (1 : ℝ)) ≤ 1 :=
      (signGaugeNorm_le_iff_mem hd hn zero_lt_one).mpr
        (single_one_mem_signGaugePolytope_one hd hn I₀)
    exact mul_le_of_le_one_right hδ_pos.le he1
  have hΔ_mem : Δ ∈ signGaugePerturbationSet ψStar lam := by
    rw [mem_signGaugePerturbationSet_iff]
    calc signGaugeNorm (ψStar + Δ)
        ≤ signGaugeNorm ψStar + signGaugeNorm Δ := signGaugeNorm_add_le hd hn ψStar Δ
      _ ≤ signGaugeNorm ψStar + δ := add_le_add_right hΔ_gauge _
      _ = lam := add_sub_cancel _ _
  have hW_add : W * (ψStar + Δ) = W * ψStar := by
    ext I
    simp only [Pi.mul_apply, Pi.add_apply, Δ, Pi.smul_apply, smul_eq_mul]
    by_cases hI : I = I₀
    · subst hI; simp [hW]
    · simp [Pi.single_eq_of_ne hI]
  have hres_zero :
      stackedResidualMap W mObs Φ mPhys 1 (ψStar + Δ) -
        stackedResidualMap W mObs Φ mPhys 1 ψStar = 0 := by
    ext s; cases s with
    | inl p => simp [hW_add]
    | inr j => simp
  have hΔ_frob : frobeniusNorm Δ = δ := by
    rw [frobeniusNorm_smul, abs_of_pos hδ_pos]
    have he1 : frobeniusNorm (Pi.single I₀ (1 : ℝ)) = 1 := by
      rw [frobeniusNorm_def, frobeniusInner_def, Finset.sum_eq_single I₀]
      · simp
      · intro I _ hne; simp [Pi.single_eq_of_ne hne]
      · exact fun h ↦ False.elim (h (Finset.mem_univ I₀))
    rw [he1, mul_one]
  have hle := hStab Δ hΔ_mem
  rw [hres_zero, norm_zero, hΔ_frob] at hle
  nlinarith

/-- Unobserved-slice failure at `α = 1`: if `W` vanishes on an entire mode-`k₀` slice `I k₀ = i₀`
and `PaperLib.Matrix.signGaugeNorm ψStar < lam` (`0 < d`, `∀ k, 0 < n k`), then restricted
stability fails at `α = 1`. -/
theorem not_isRestrictedStable_one_of_unobserved_slice {d q : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k)
    {W ψStar : ((k : Fin d) → Fin (n k)) → ℝ}
    (k₀ : Fin d) (i₀ : Fin (n k₀)) (hSlice : ∀ I, I k₀ = i₀ → W I = 0)
    (mObs : ℝ) (Φ : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ (Fin q))
    (mPhys : ℝ) {lam : ℝ} (hlam : signGaugeNorm ψStar < lam) :
    ¬ IsRestrictedStable W mObs Φ mPhys 1 ψStar lam := by
  let I₀ : (k : Fin d) → Fin (n k) := Function.update (fun k ↦ ⟨0, hn k⟩) k₀ i₀
  have hI₀ : I₀ k₀ = i₀ := by simp [I₀]
  exact not_isRestrictedStable_one_of_zero_entry hd hn (hSlice I₀ hI₀) mObs Φ mPhys hlam

/-- Objective non-identifiability at `α = 1` under an unobserved entry: when `W I₀ = 0` and
`PaperLib.Matrix.signGaugeNorm ψStar < lam`, there exists a distinct feasible tensor `ψ' ≠ ψStar`
in `PaperLib.Matrix.signGaugeBall d n lam` sharing the exact same pure-observation objective
value. -/
theorem exists_ne_mem_signGaugeBall_objective_one_eq {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k)
    {W Y ψStar : ((k : Fin d) → Fin (n k)) → ℝ} {I₀ : (k : Fin d) → Fin (n k)}
    (hW : W I₀ = 0) (mObs : ℝ) (P : (((k : Fin d) → Fin (n k)) → ℝ) → ℝ)
    {lam : ℝ} (hlam : signGaugeNorm ψStar < lam) :
    ∃ ψ' ∈ signGaugeBall d n lam, ψ' ≠ ψStar ∧
      penalizedGaugeObjective W Y mObs P 1 ψ' = penalizedGaugeObjective W Y mObs P 1 ψStar := by
  set δ : ℝ := lam - signGaugeNorm ψStar
  have hδ_pos : 0 < δ := sub_pos.mpr hlam
  let Δ : ((k : Fin d) → Fin (n k)) → ℝ := δ • Pi.single I₀ 1
  refine ⟨ψStar + Δ, ?_, ?_, ?_⟩
  · rw [mem_signGaugeBall_iff]
    have he1 : signGaugeNorm (Pi.single I₀ (1 : ℝ)) ≤ 1 :=
      (signGaugeNorm_le_iff_mem hd hn zero_lt_one).mpr
        (single_one_mem_signGaugePolytope_one hd hn I₀)
    calc signGaugeNorm (ψStar + Δ)
        ≤ signGaugeNorm ψStar + signGaugeNorm Δ := signGaugeNorm_add_le hd hn ψStar Δ
      _ = signGaugeNorm ψStar + δ * signGaugeNorm (Pi.single I₀ 1) := by
          rw [signGaugeNorm_smul hd hn, abs_of_pos hδ_pos]
      _ ≤ signGaugeNorm ψStar + δ * 1 :=
          add_le_add_right (mul_le_mul_of_nonneg_left he1 hδ_pos.le) _
      _ = lam := by rw [mul_one, add_sub_cancel]
  · intro heq
    have h := congr_fun heq I₀
    simp [Δ, hδ_pos.ne'] at h
  · simp only [penalizedGaugeObjective_one_weight, maskedFrobeniusResidual_def]
    have hW_eq : W * (ψStar + Δ - Y) = W * (ψStar - Y) := by
      ext I
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Δ, Pi.smul_apply, smul_eq_mul]
      by_cases hI : I = I₀
      · subst hI; simp [hW]
      · simp [Pi.single_eq_of_ne hI]
    rw [hW_eq]

/-- Two-mode coordinate multi-index `(a, b)` for `2 × 2` arrays
`((k : Fin 2) → Fin (![2, 2] k))`. -/
@[expose] def twoByTwoIdx (a b : Fin 2) : (k : Fin 2) → Fin (![2, 2] k) :=
  fun k ↦ match k with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b

/-- Definitional expansion of `PaperLib.Matrix.twoByTwoIdx`. -/
theorem twoByTwoIdx_def (a b : Fin 2) :
    twoByTwoIdx a b = fun k : Fin 2 ↦ match k with
      | ⟨0, _⟩ => a
      | ⟨1, _⟩ => b := rfl

/-- Mode-`0` evaluation of `PaperLib.Matrix.twoByTwoIdx a b`. -/
@[simp, grind =] theorem twoByTwoIdx_zero (a b : Fin 2) : twoByTwoIdx a b 0 = a := rfl

/-- Mode-`1` evaluation of `PaperLib.Matrix.twoByTwoIdx a b`. -/
@[simp, grind =] theorem twoByTwoIdx_one (a b : Fin 2) : twoByTwoIdx a b 1 = b := rfl

/-- Concrete `2 × 2` observation mask observing column `1` (`(I 1 : ℕ) = 1`) and leaving column `0`
(`(I 1 : ℕ) = 0`) completely unobserved. -/
@[expose] def halfSliceMask22 : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ :=
  fun I ↦ if (I 1 : ℕ) = 1 then 1 else 0

/-- Definitional expansion of `PaperLib.Matrix.halfSliceMask22`. -/
theorem halfSliceMask22_def :
    halfSliceMask22 = fun I : (k : Fin 2) → Fin (![2, 2] k) ↦
      if (I 1 : ℕ) = 1 then (1 : ℝ) else 0 := rfl

/-- Evaluation of `PaperLib.Matrix.halfSliceMask22` at `I`. -/
@[simp, grind =] theorem halfSliceMask22_apply (I : (k : Fin 2) → Fin (![2, 2] k)) :
    halfSliceMask22 I = if (I 1 : ℕ) = 1 then 1 else 0 := rfl

/-- Linear cross-slice coupling operator sending a `2 × 2` array `ψ` to the `Fin 2` residual
`i ↦ ψ(i, 0) - ∑ j, B i j * ψ(j, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def crossSliceCouplingLinear22 (B : Matrix (Fin 2) (Fin 2) ℝ) :
    (((k : Fin 2) → Fin (![2, 2] k)) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun ψ := WithLp.toLp 2 (fun i : Fin 2 ↦
    ψ (twoByTwoIdx i 0) - ∑ j : Fin 2, B i j * ψ (twoByTwoIdx j 1))
  map_add' ψ₁ ψ₂ := by
    ext i
    simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r ψ := by
    ext i
    simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Coordinate evaluation of `PaperLib.Matrix.crossSliceCouplingLinear22 B ψ`. -/
@[simp, grind =] theorem ofLp_crossSliceCouplingLinear22 (B : Matrix (Fin 2) (Fin 2) ℝ)
    (ψ : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ) (i : Fin 2) :
    (crossSliceCouplingLinear22 B ψ).ofLp i =
      ψ (twoByTwoIdx i 0) - ∑ j : Fin 2, B i j * ψ (twoByTwoIdx j 1) := rfl

/-- Affine cross-slice coupling map `ψ ↦ crossSliceCouplingLinear22 B ψ + c` on `2 × 2` arrays. -/
@[expose] noncomputable def crossSliceCouplingMap22 (B : Matrix (Fin 2) (Fin 2) ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) (ψ : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  crossSliceCouplingLinear22 B ψ + c

/-- Definitional expansion of `PaperLib.Matrix.crossSliceCouplingMap22`. -/
theorem crossSliceCouplingMap22_def (B : Matrix (Fin 2) (Fin 2) ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) (ψ : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ) :
    crossSliceCouplingMap22 B c ψ = crossSliceCouplingLinear22 B ψ + c := rfl

/-- At `α = 1`, `PaperLib.Matrix.halfSliceMask22` fails restricted stability whenever
`PaperLib.Matrix.signGaugeNorm ψStar < lam`. -/
theorem not_isRestrictedStable_halfSliceMask22_one
    (B : Matrix (Fin 2) (Fin 2) ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (mObs mPhys : ℝ) {ψStar : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ} {lam : ℝ}
    (hlam : signGaugeNorm ψStar < lam) :
    ¬ IsRestrictedStable halfSliceMask22 mObs (crossSliceCouplingMap22 B c) mPhys 1 ψStar lam := by
  have hd : 0 < 2 := by decide
  have hn : ∀ k : Fin 2, 0 < ![2, 2] k := fun k ↦ by fin_cases k <;> decide
  exact not_isRestrictedStable_one_of_zero_entry hd hn
    (I₀ := twoByTwoIdx 0 0) (by simp) mObs (crossSliceCouplingMap22 B c) mPhys hlam

/-- For every interior weight `α ∈ (0, 1)`, `PaperLib.Matrix.crossSliceCouplingMap22 B c` restores
global restricted stability with `PaperLib.Matrix.halfSliceMask22` despite column `0` being
unobserved. -/
theorem isRestrictedStable_crossSliceCoupling22
    (B : Matrix (Fin 2) (Fin 2) ℝ) (c : EuclideanSpace ℝ (Fin 2))
    {mObs mPhys α : ℝ} (hmObs : 0 < mObs) (hmPhys : 0 < mPhys)
    (hα0 : 0 < α) (hα1 : α < 1)
    (ψStar : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ) (lam : ℝ) :
    IsRestrictedStable halfSliceMask22 mObs (crossSliceCouplingMap22 B c) mPhys α ψStar lam := by
  refine isRestrictedStable_of_trivial_inter_ker halfSliceMask22
    (crossSliceCouplingLinear22 B) c (fun _ ↦ rfl) hmObs hmPhys hα0 hα1 ?_ ψStar lam
  intro v hWv hLv
  have hv1 : ∀ j : Fin 2, v (twoByTwoIdx j 1) = 0 := fun j ↦ by
    have hj := congr_fun hWv (twoByTwoIdx j 1)
    simpa using hj
  have hv0 : ∀ i : Fin 2, v (twoByTwoIdx i 0) = 0 := fun i ↦ by
    have hi := congr_arg (fun z ↦ z.ofLp i) hLv
    simpa [hv1] using hi
  ext I
  let a : Fin 2 := ⟨(I 0 : ℕ), by have := (I 0).isLt; simpa using this⟩
  have hI1 : (I 1 : ℕ) = 0 ∨ (I 1 : ℕ) = 1 := by
    have hlt : (I 1 : ℕ) < 2 := by have := (I 1).isLt; simpa using this
    omega
  rcases hI1 with h0 | h1
  · have hI_eq : I = twoByTwoIdx a 0 := by
      funext k; fin_cases k
      · exact Fin.ext rfl
      · exact Fin.ext h0
    rw [hI_eq, hv0 a, Pi.zero_apply]
  · have hI_eq : I = twoByTwoIdx a 1 := by
      funext k; fin_cases k
      · exact Fin.ext rfl
      · exact Fin.ext h1
    rw [hI_eq, hv1 a, Pi.zero_apply]

/-- Exact noiseless recovery on `2 × 2` arrays with missing column `0` via cross-slice affine
coupling for any `α ∈ (0, 1)`. -/
theorem eq_of_isPenalizedGaugeOptimal_crossSliceCoupling22
    (B : Matrix (Fin 2) (Fin 2) ℝ) (c : EuclideanSpace ℝ (Fin 2))
    {Y ψStar ψHat : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ}
    {mObs mPhys α lam : ℝ} (hmObs : 0 < mObs) (hmPhys : 0 < mPhys)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hObs : halfSliceMask22 * Y = halfSliceMask22 * ψStar)
    (hFeas : signGaugeNorm ψStar ≤ lam)
    (hPhys : crossSliceCouplingMap22 B c ψStar = 0)
    (hOpt : IsPenalizedGaugeOptimal halfSliceMask22 Y mObs
      (quadraticResidualPenalty (crossSliceCouplingMap22 B c) mPhys) α lam ψHat) :
    ψHat = ψStar :=
  eq_of_isPenalizedGaugeOptimal_of_zero_noise_mismatch (ε := 0)
    hmObs hmPhys hα0.le hα1.le (by simpa using hObs) hFeas
    (isRestrictedStable_crossSliceCoupling22 B c hmObs hmPhys hα0 hα1 ψStar lam)
    hOpt (by simp) hPhys

end ObservabilityWitnesses

end PaperLib.Matrix
