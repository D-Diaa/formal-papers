/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Slack-Relaxed Control Barrier Function Quadratic Programs

Textbook-general formulation, strictly convex quadratic programming reduction, well-posedness,
and closed-loop forward-invariance bridge for slack-relaxed control barrier function quadratic
programs (CBF-QPs) over finite-dimensional Euclidean spaces, proved under standard Lean axioms.

Given a nominal reference control `uNom : EuclideanSpace ℝ (Fin d)`, control tracking weight
`ε : ℝ`, slack penalty weight `p : ℝ`, admissible control set `U`, soft affine constraint
`w ≤ ⟪ξ₁, u⟫_ℝ + ξ₂`, and strict safety constraints `0 ≤ ⟪c₁ k, u⟫_ℝ + c₂ k` (`k : κ`), the
slack-relaxed CBF-QP minimizes
$$J_{\varepsilon, p, u_{\mathrm{nom}}}(u, w) := \varepsilon \|u - u_{\mathrm{nom}}\|^2 + p w^2.$$

## Main definitions

- `PaperLib.Optimization.cbfSlackQPObj`: regularized quadratic objective
  `ε * ‖u - uNom‖ ^ 2 + p * w ^ 2`.
- `PaperLib.Optimization.cbfSlackPack`, `PaperLib.Optimization.cbfSlackUnpackU`,
  `PaperLib.Optimization.cbfSlackUnpackW`: packing/unpacking bijection between
  `EuclideanSpace ℝ (Fin d) × ℝ` and `Fin (d + 1) → ℝ`.
- `PaperLib.Optimization.cbfSlackHessian`, `PaperLib.Optimization.cbfSlackLinear`: augmented
  diagonal Hessian `diag(2ε, ..., 2ε, 2p)` and linear cost vector `(-2ε • uNom, 0)`.
- `PaperLib.Optimization.IsCBFSlackQPFeasible`, `PaperLib.Optimization.IsCBFSlackQPOpt`: primal
  feasibility and global optimality predicates for the slack-relaxed CBF-QP.
- `PaperLib.Optimization.cbfSlackQPMatrix`, `PaperLib.Optimization.cbfSlackQPRHS`: augmented
  constraint matrix and right-hand side reducing polyhedral CBF-QPs to standard QP form.

## Main results

- `PaperLib.Optimization.posDef_cbfSlackHessian`: strict positive definiteness of
  `cbfSlackHessian d ε p` for `0 < ε` and `0 < p`.
- `PaperLib.Optimization.qpObj_cbfSlackHessian_add_eq`: exact identification
  `qpObj (cbfSlackHessian d ε p) (cbfSlackLinear ε uNom) (cbfSlackPack u w) + ε * ‖uNom‖ ^ 2 =
  cbfSlackQPObj ε p uNom u w`.
- `PaperLib.Optimization.exists_slack_isCBFSlackQPFeasible_of_strict`,
  `PaperLib.Optimization.exists_isCBFSlackQPFeasible_of_strict`: unconditional feasibility of the
  slack-relaxed CBF-QP whenever a strictly safe admissible control exists.
- `PaperLib.Optimization.isQPFeasible_cbfSlackQPMatrix_iff`,
  `PaperLib.Optimization.isQPPrimalOpt_cbfSlackHessian_iff`: equivalence with standard QP primal
  feasibility and optimality over polyhedral admissible control sets.
- `PaperLib.Optimization.existsUnique_isCBFSlackQPOpt_of_polyhedral`,
  `PaperLib.Optimization.existsUnique_isCBFSlackQPOpt_univ`: existence and uniqueness of the
  optimal CBF-QP control-slack pair when `0 < ε` and `0 < p`.
- `PaperLib.Optimization.isCBFSlackQPFeasible_deriv_iff`,
  `PaperLib.Optimization.isCBFSlackQPOpt_deriv_iff`,
  `PaperLib.Optimization.isCBFSlackQPFeasible_linear_deriv_iff`,
  `PaperLib.Optimization.isCBFSlackQPOpt_linear_deriv_iff`,
  `PaperLib.Optimization.existsUnique_isCBFSlackQPOpt_deriv_univ`: Fréchet-derivative and
  linear-gain characterizations via `HasGradientAt`.
- `PaperLib.Optimization.isCBFSlackQPFeasible_iff_mem_cbfInputSet`,
  `PaperLib.Optimization.isForwardInvariantOn_barrierSafeSet_of_isCBFSlackQPOpt`: control-affine
  bridge to `ODE.cbfInputSet` and closed-loop forward invariance of the superlevel safe set.

## References

- A. D. Ames, X. Xu, J. W. Grizzle, and P. Tabuada, *Control Barrier Function Based Quadratic
  Programs for Safety Critical Systems*, IEEE Trans. Automat. Control 62 (2017), no. 8,
  3861–3876, DOI: 10.1109/TAC.2016.2638961.
- A. D. Ames, S. Coogan, M. Egerstedt, G. Notomista, K. Sreenath, and P. Tabuada, *Control
  Barrier Functions: Theory and Applications*, 2019 18th European Control Conference (ECC),
  3420–3431, DOI: 10.23919/ECC.2019.8796030.
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI: 10.1017/CBO9780511804441.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  DOI: 10.1007/978-0-387-40065-5.

## Tags

control barrier function, quadratic programming, safety filter, slack relaxation, forward
invariance
-/

public section

open Matrix Set
open scoped BigOperators InnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Slack-Relaxed CBF-QP Formulation, Strict Convexity, and QP Identification -/

section CBFSlackQPDefs

/-- Regularized slack-relaxed CBF-QP objective `ε * ‖u - uNom‖ ^ 2 + p * w ^ 2` tracking a nominal
control `uNom` with weight `ε` and penalizing the scalar slack `w` with weight `p`. -/
noncomputable def cbfSlackQPObj {d : ℕ} (ε p : ℝ)
    (uNom u : EuclideanSpace ℝ (Fin d)) (w : ℝ) : ℝ :=
  ε * ‖u - uNom‖ ^ 2 + p * w ^ 2

lemma cbfSlackQPObj_def {d : ℕ} (ε p : ℝ) (uNom u : EuclideanSpace ℝ (Fin d)) (w : ℝ) :
    cbfSlackQPObj ε p uNom u w = ε * ‖u - uNom‖ ^ 2 + p * w ^ 2 := by rfl

@[simp, grind =] lemma cbfSlackQPObj_self {d : ℕ} (ε p : ℝ) (uNom : EuclideanSpace ℝ (Fin d)) :
    cbfSlackQPObj ε p uNom uNom 0 = 0 := by
  simp [cbfSlackQPObj_def]

/-- Nonnegativity of `PaperLib.Optimization.cbfSlackQPObj` when `0 ≤ ε` and `0 ≤ p`. -/
theorem cbfSlackQPObj_nonneg {d : ℕ} {ε p : ℝ} (hε : 0 ≤ ε) (hp : 0 ≤ p)
    (uNom u : EuclideanSpace ℝ (Fin d)) (w : ℝ) : 0 ≤ cbfSlackQPObj ε p uNom u w := by
  rw [cbfSlackQPObj_def]; positivity

/-- When `0 < ε` and `0 < p`, `PaperLib.Optimization.cbfSlackQPObj ε p uNom u w = 0` iff
`u = uNom` and `w = 0`. -/
theorem cbfSlackQPObj_eq_zero_iff {d : ℕ} {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    {uNom u : EuclideanSpace ℝ (Fin d)} {w : ℝ} :
    cbfSlackQPObj ε p uNom u w = 0 ↔ u = uNom ∧ w = 0 := by
  rw [cbfSlackQPObj_def,
    add_eq_zero_iff_of_nonneg (mul_nonneg hε.le (sq_nonneg _)) (mul_nonneg hp.le (sq_nonneg _))]
  simp [hε.ne', hp.ne', sub_eq_zero]

/-- Pack `(u, w) : EuclideanSpace ℝ (Fin d) × ℝ` into `Fin (d + 1) → ℝ` by appending `w`. -/
def cbfSlackPack {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (w : ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc u.ofLp w

lemma cbfSlackPack_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (w : ℝ) :
    cbfSlackPack u w = Fin.snoc u.ofLp w := by rfl

/-- Extract the control vector `u : EuclideanSpace ℝ (Fin d)` from `q : Fin (d + 1) → ℝ`. -/
noncomputable def cbfSlackUnpackU {d : ℕ} (q : Fin (d + 1) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Fin.init q)

lemma cbfSlackUnpackU_def {d : ℕ} (q : Fin (d + 1) → ℝ) :
    cbfSlackUnpackU q = WithLp.toLp 2 (Fin.init q) := by rfl

/-- Extract the scalar slack variable `w : ℝ` from `q : Fin (d + 1) → ℝ`. -/
def cbfSlackUnpackW {d : ℕ} (q : Fin (d + 1) → ℝ) : ℝ :=
  q (Fin.last d)

lemma cbfSlackUnpackW_def {d : ℕ} (q : Fin (d + 1) → ℝ) :
    cbfSlackUnpackW q = q (Fin.last d) := by rfl

@[simp, grind =] lemma cbfSlackPack_castSucc {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (w : ℝ)
    (i : Fin d) : cbfSlackPack u w i.castSucc = u.ofLp i := by
  simp [cbfSlackPack_def]

@[simp, grind =] lemma cbfSlackPack_last {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (w : ℝ) :
    cbfSlackPack u w (Fin.last d) = w := by
  simp [cbfSlackPack_def]

@[simp, grind =] lemma cbfSlackUnpackU_cbfSlackPack {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (w : ℝ) : cbfSlackUnpackU (cbfSlackPack u w) = u := by
  ext i
  simp [cbfSlackUnpackU_def, cbfSlackPack_def]

@[simp, grind =] lemma cbfSlackUnpackW_cbfSlackPack {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (w : ℝ) : cbfSlackUnpackW (cbfSlackPack u w) = w := by
  simp [cbfSlackUnpackW_def, cbfSlackPack_def]

@[simp, grind =] lemma cbfSlackPack_cbfSlackUnpack {d : ℕ} (q : Fin (d + 1) → ℝ) :
    cbfSlackPack (cbfSlackUnpackU q) (cbfSlackUnpackW q) = q := by
  rw [cbfSlackPack_def, cbfSlackUnpackU_def, cbfSlackUnpackW_def, WithLp.ofLp_toLp]
  exact Fin.snoc_init_self q

@[simp, grind =] lemma cbfSlackPack_zero {d : ℕ} :
    cbfSlackPack (0 : EuclideanSpace ℝ (Fin d)) 0 = 0 := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

@[simp, grind =] lemma cbfSlackUnpackU_zero {d : ℕ} :
    cbfSlackUnpackU (0 : Fin (d + 1) → ℝ) = 0 := by
  ext i; simp [cbfSlackUnpackU_def, Fin.init]

@[simp, grind =] lemma cbfSlackUnpackW_zero {d : ℕ} :
    cbfSlackUnpackW (0 : Fin (d + 1) → ℝ) = 0 := by rfl

/-- Equality criterion for packed CBF-QP vectors `PaperLib.Optimization.cbfSlackPack`. -/
theorem cbfSlackPack_eq_iff {d : ℕ} {u₁ u₂ : EuclideanSpace ℝ (Fin d)} {w₁ w₂ : ℝ} :
    cbfSlackPack u₁ w₁ = cbfSlackPack u₂ w₂ ↔ u₁ = u₂ ∧ w₁ = w₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hu, hw⟩ ↦ by rw [hu, hw]⟩
  · simpa using congrArg cbfSlackUnpackU h
  · simpa using congrArg cbfSlackUnpackW h

/-- Augmented diagonal Hessian matrix `Matrix.diagonal (Fin.snoc (fun _ ↦ 2 * ε) (2 * p))`
for the slack-relaxed CBF-QP in standard `_root_.Optimization.qpObj` form. -/
def cbfSlackHessian (d : ℕ) (ε p : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.diagonal (Fin.snoc (fun _ : Fin d ↦ 2 * ε) (2 * p))

lemma cbfSlackHessian_def (d : ℕ) (ε p : ℝ) :
    cbfSlackHessian d ε p = Matrix.diagonal (Fin.snoc (fun _ : Fin d ↦ 2 * ε) (2 * p)) := by rfl

/-- For `0 < ε` and `0 < p`, `PaperLib.Optimization.cbfSlackHessian d ε p` is strictly positive
definite. -/
theorem posDef_cbfSlackHessian {d : ℕ} {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    (cbfSlackHessian d ε p).PosDef := by
  rw [cbfSlackHessian_def]
  let diagVec : Fin (d + 1) → ℝ := Fin.snoc (fun _ : Fin d ↦ 2 * ε) (2 * p)
  have hd_pos : ∀ i : Fin (d + 1), 0 < diagVec i := by
    intro i
    refine Fin.lastCases ?_ (fun _ ↦ ?_) i
    · simpa [diagVec] using mul_pos two_pos hp
    · simpa [diagVec] using mul_pos two_pos hε
  have hherm : (Matrix.diagonal diagVec).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose, Matrix.diagonal_apply]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi_ne : x i ≠ 0 := hi
  have hdot : star x ⬝ᵥ (Matrix.diagonal diagVec *ᵥ x) =
      ∑ j : Fin (d + 1), diagVec j * (x j) ^ 2 := by
    simp only [dotProduct, star_trivial, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  change 0 < star x ⬝ᵥ (Matrix.diagonal diagVec *ᵥ x)
  rw [hdot]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hd_pos j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos (hd_pos i) (sq_pos_of_ne_zero hi_ne)⟩

/-- Augmented linear cost vector `Fin.snoc ((-2 * ε) • uNom.ofLp) 0` representing the linear
cross-term `-2 * ε * ⟪uNom, u⟫_ℝ` in standard `_root_.Optimization.qpObj` form. -/
def cbfSlackLinear {d : ℕ} (ε : ℝ) (uNom : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  Fin.snoc ((-2 * ε) • uNom.ofLp) 0

lemma cbfSlackLinear_def {d : ℕ} (ε : ℝ) (uNom : EuclideanSpace ℝ (Fin d)) :
    cbfSlackLinear ε uNom = Fin.snoc ((-2 * ε) • uNom.ofLp) 0 := by rfl

@[simp, grind =] lemma cbfSlackLinear_castSucc {d : ℕ} (ε : ℝ)
    (uNom : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    cbfSlackLinear ε uNom i.castSucc = -2 * ε * uNom.ofLp i := by
  simp [cbfSlackLinear_def]

@[simp, grind =] lemma cbfSlackLinear_last {d : ℕ} (ε : ℝ) (uNom : EuclideanSpace ℝ (Fin d)) :
    cbfSlackLinear ε uNom (Fin.last d) = 0 := by
  simp [cbfSlackLinear_def]

@[simp, grind =] lemma cbfSlackLinear_zero {d : ℕ} (ε : ℝ) :
    cbfSlackLinear ε (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

private lemma euclidean_norm_sq_eq_sum_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ i : Fin d, (v.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖v.ofLp i‖ ^ 2 = (v.ofLp i) ^ 2
  rw [Real.norm_eq_abs, sq_abs]

/-- Exact identification between `_root_.Optimization.qpObj` for
`(cbfSlackHessian d ε p, cbfSlackLinear ε uNom)` plus the constant shift `ε * ‖uNom‖ ^ 2`
and `PaperLib.Optimization.cbfSlackQPObj ε p uNom u w`. -/
theorem qpObj_cbfSlackHessian_add_eq {d : ℕ} (ε p : ℝ)
    (uNom u : EuclideanSpace ℝ (Fin d)) (w : ℝ) :
    _root_.Optimization.qpObj (cbfSlackHessian d ε p) (cbfSlackLinear ε uNom)
        (cbfSlackPack u w) + ε * ‖uNom‖ ^ 2 =
      cbfSlackQPObj ε p uNom u w := by
  rw [_root_.Optimization.qpObj_def, cbfSlackQPObj_def, cbfSlackHessian_def]
  have hlin : cbfSlackLinear ε uNom ⬝ᵥ cbfSlackPack u w =
      ∑ i : Fin d, (-2 * ε) * uNom.ofLp i * u.ofLp i := by
    simp only [dotProduct, Fin.sum_univ_castSucc, cbfSlackLinear_castSucc, cbfSlackLinear_last,
      cbfSlackPack_castSucc, cbfSlackPack_last, zero_mul, add_zero]
  have hmul : ∀ i : Fin (d + 1),
      (Matrix.diagonal (Fin.snoc (fun _ : Fin d ↦ 2 * ε) (2 * p)) *ᵥ cbfSlackPack u w) i =
        (Fin.snoc (fun _ : Fin d ↦ 2 * ε) (2 * p) : Fin (d + 1) → ℝ) i * cbfSlackPack u w i :=
    fun i ↦ by rw [Matrix.mulVec_diagonal]
  have hquad : cbfSlackPack u w ⬝ᵥ
      (Matrix.diagonal (Fin.snoc (fun _ : Fin d ↦ 2 * ε) (2 * p)) *ᵥ cbfSlackPack u w) =
      (∑ i : Fin d, (2 * ε) * (u.ofLp i) ^ 2) + 2 * p * w ^ 2 := by
    simp only [dotProduct, hmul, Fin.sum_univ_castSucc, cbfSlackPack_castSucc, cbfSlackPack_last,
      Fin.snoc_castSucc, Fin.snoc_last]
    have hsum_eq : (∑ x : Fin d, u.ofLp x * (2 * ε * u.ofLp x)) =
        ∑ i : Fin d, (2 * ε) * (u.ofLp i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq]
    ring
  rw [hlin, hquad, euclidean_norm_sq_eq_sum_sq uNom, euclidean_norm_sq_eq_sum_sq (u - uNom)]
  have hsub : ∑ i : Fin d, ((u - uNom).ofLp i) ^ 2 =
      ∑ i : Fin d, (u.ofLp i - uNom.ofLp i) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsub, Finset.mul_sum, Finset.mul_sum]
  have hhalf : (1 / 2 : ℝ) * ((∑ i : Fin d, 2 * ε * (u.ofLp i) ^ 2) + 2 * p * w ^ 2) =
      (∑ i : Fin d, ε * (u.ofLp i) ^ 2) + p * w ^ 2 := by
    rw [mul_add, Finset.mul_sum]
    have h1 : (∑ i : Fin d, (1 / 2 : ℝ) * (2 * ε * (u.ofLp i) ^ 2)) =
        ∑ i : Fin d, ε * (u.ofLp i) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1]
    ring
  rw [hhalf]
  have hcombine :
      (∑ i : Fin d, -2 * ε * uNom.ofLp i * u.ofLp i) + (∑ i : Fin d, ε * (u.ofLp i) ^ 2) +
          (∑ i : Fin d, ε * (uNom.ofLp i) ^ 2) =
        ∑ i : Fin d, ε * (u.ofLp i - uNom.ofLp i) ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Primal feasibility predicate for the slack-relaxed CBF-QP over admissible set `U`, soft
constraint `w ≤ ⟪ξ₁, u⟫_ℝ + ξ₂`, and strict safety constraints `0 ≤ ⟪c₁ k, u⟫_ℝ + c₂ k`. -/
def IsCBFSlackQPFeasible {d : ℕ} {κ : Type*} (U : Set (EuclideanSpace ℝ (Fin d)))
    (ξ₁ : EuclideanSpace ℝ (Fin d)) (ξ₂ : ℝ)
    (c₁ : κ → EuclideanSpace ℝ (Fin d)) (c₂ : κ → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (w : ℝ) : Prop :=
  u ∈ U ∧ w ≤ ⟪ξ₁, u⟫_ℝ + ξ₂ ∧ ∀ k, 0 ≤ ⟪c₁ k, u⟫_ℝ + c₂ k

lemma isCBFSlackQPFeasible_def {d : ℕ} {κ : Type*} (U : Set (EuclideanSpace ℝ (Fin d)))
    (ξ₁ : EuclideanSpace ℝ (Fin d)) (ξ₂ : ℝ)
    (c₁ : κ → EuclideanSpace ℝ (Fin d)) (c₂ : κ → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (w : ℝ) :
    IsCBFSlackQPFeasible U ξ₁ ξ₂ c₁ c₂ u w =
      (u ∈ U ∧ w ≤ ⟪ξ₁, u⟫_ℝ + ξ₂ ∧ ∀ k, 0 ≤ ⟪c₁ k, u⟫_ℝ + c₂ k) := by rfl

lemma isCBFSlackQPFeasible_iff {d : ℕ} {κ : Type*}
    {U : Set (EuclideanSpace ℝ (Fin d))} {ξ₁ : EuclideanSpace ℝ (Fin d)} {ξ₂ : ℝ}
    {c₁ : κ → EuclideanSpace ℝ (Fin d)} {c₂ : κ → ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {w : ℝ} :
    IsCBFSlackQPFeasible U ξ₁ ξ₂ c₁ c₂ u w ↔
      u ∈ U ∧ w ≤ ⟪ξ₁, u⟫_ℝ + ξ₂ ∧ ∀ k, 0 ≤ ⟪c₁ k, u⟫_ℝ + c₂ k := Iff.rfl

/-- Global optimality predicate for the slack-relaxed CBF-QP with objective
`PaperLib.Optimization.cbfSlackQPObj ε p uNom u w`. -/
def IsCBFSlackQPOpt {d : ℕ} {κ : Type*} (ε p : ℝ) (uNom : EuclideanSpace ℝ (Fin d))
    (U : Set (EuclideanSpace ℝ (Fin d)))
    (ξ₁ : EuclideanSpace ℝ (Fin d)) (ξ₂ : ℝ)
    (c₁ : κ → EuclideanSpace ℝ (Fin d)) (c₂ : κ → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (w : ℝ) : Prop :=
  IsCBFSlackQPFeasible U ξ₁ ξ₂ c₁ c₂ u w ∧
    ∀ u' w', IsCBFSlackQPFeasible U ξ₁ ξ₂ c₁ c₂ u' w' →
      cbfSlackQPObj ε p uNom u w ≤ cbfSlackQPObj ε p uNom u' w'

lemma isCBFSlackQPOpt_def {d : ℕ} {κ : Type*} (ε p : ℝ) (uNom : EuclideanSpace ℝ (Fin d))
    (U : Set (EuclideanSpace ℝ (Fin d)))
    (ξ₁ : EuclideanSpace ℝ (Fin d)) (ξ₂ : ℝ)
    (c₁ : κ → EuclideanSpace ℝ (Fin d)) (c₂ : κ → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (w : ℝ) :
    IsCBFSlackQPOpt ε p uNom U ξ₁ ξ₂ c₁ c₂ u w =
      (IsCBFSlackQPFeasible U ξ₁ ξ₂ c₁ c₂ u w ∧
        ∀ u' w', IsCBFSlackQPFeasible U ξ₁ ξ₂ c₁ c₂ u' w' →
          cbfSlackQPObj ε p uNom u w ≤ cbfSlackQPObj ε p uNom u' w') := by rfl

lemma isCBFSlackQPOpt_iff {d : ℕ} {κ : Type*} {ε p : ℝ} {uNom : EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {ξ₁ : EuclideanSpace ℝ (Fin d)} {ξ₂ : ℝ}
    {c₁ : κ → EuclideanSpace ℝ (Fin d)} {c₂ : κ → ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {w : ℝ} :
    IsCBFSlackQPOpt ε p uNom U ξ₁ ξ₂ c₁ c₂ u w ↔
      IsCBFSlackQPFeasible U ξ₁ ξ₂ c₁ c₂ u w ∧
        ∀ u' w', IsCBFSlackQPFeasible U ξ₁ ξ₂ c₁ c₂ u' w' →
          cbfSlackQPObj ε p uNom u w ≤ cbfSlackQPObj ε p uNom u' w' := Iff.rfl

section SlackQPAPI
variable {d : ℕ} {κ : Type*} {ε p : ℝ} {uNom : EuclideanSpace ℝ (Fin d)}
  {U : Set (EuclideanSpace ℝ (Fin d))} {ξ₁ : EuclideanSpace ℝ (Fin d)} {ξ₂ : ℝ}
  {c₁ : κ → EuclideanSpace ℝ (Fin d)} {c₂ : κ → ℝ} {u u' : EuclideanSpace ℝ (Fin d)} {w w' : ℝ}

/-- Admissible-input membership projection from `PaperLib.Optimization.IsCBFSlackQPFeasible`. -/
theorem IsCBFSlackQPFeasible.mem_admissible (h : IsCBFSlackQPFeasible U ξ₁ ξ₂ c₁ c₂ u w) :
    u ∈ U := h.left

/-- Soft-constraint projection from `PaperLib.Optimization.IsCBFSlackQPFeasible`. -/
theorem IsCBFSlackQPFeasible.soft_le (h : IsCBFSlackQPFeasible U ξ₁ ξ₂ c₁ c₂ u w) :
    w ≤ ⟪ξ₁, u⟫_ℝ + ξ₂ := h.right.left

/-- Strict-constraint projection from `PaperLib.Optimization.IsCBFSlackQPFeasible`. -/
theorem IsCBFSlackQPFeasible.strict_nonneg (h : IsCBFSlackQPFeasible U ξ₁ ξ₂ c₁ c₂ u w)
    (k : κ) : 0 ≤ ⟪c₁ k, u⟫_ℝ + c₂ k := h.right.right k

/-- Feasibility projection from `PaperLib.Optimization.IsCBFSlackQPOpt`. -/
theorem IsCBFSlackQPOpt.feasible (h : IsCBFSlackQPOpt ε p uNom U ξ₁ ξ₂ c₁ c₂ u w) :
    IsCBFSlackQPFeasible U ξ₁ ξ₂ c₁ c₂ u w := h.left

/-- Optimality inequality projection from `PaperLib.Optimization.IsCBFSlackQPOpt`. -/
theorem IsCBFSlackQPOpt.le_of_feasible (h : IsCBFSlackQPOpt ε p uNom U ξ₁ ξ₂ c₁ c₂ u w)
    (h' : IsCBFSlackQPFeasible U ξ₁ ξ₂ c₁ c₂ u' w') :
    cbfSlackQPObj ε p uNom u w ≤ cbfSlackQPObj ε p uNom u' w' := h.right u' w' h'

end SlackQPAPI

/-- Any strictly feasible control `u₀ ∈ U` becomes CBF-QP feasible with slack
`w = ⟪ξ₁, u₀⟫_ℝ + ξ₂`. -/
theorem exists_slack_isCBFSlackQPFeasible_of_strict {d : ℕ} {κ : Type*}
    {U : Set (EuclideanSpace ℝ (Fin d))} (ξ₁ : EuclideanSpace ℝ (Fin d)) (ξ₂ : ℝ)
    {c₁ : κ → EuclideanSpace ℝ (Fin d)} {c₂ : κ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : u₀ ∈ U)
    (hstrict : ∀ k, 0 ≤ ⟪c₁ k, u₀⟫_ℝ + c₂ k) :
    ∃ w : ℝ, IsCBFSlackQPFeasible U ξ₁ ξ₂ c₁ c₂ u₀ w :=
  ⟨⟪ξ₁, u₀⟫_ℝ + ξ₂, hu₀, le_rfl, hstrict⟩

/-- Whenever `∃ u₀ ∈ U, ∀ k, 0 ≤ ⟪c₁ k, u₀⟫_ℝ + c₂ k`, the slack-relaxed CBF-QP is feasible. -/
theorem exists_isCBFSlackQPFeasible_of_strict {d : ℕ} {κ : Type*}
    {U : Set (EuclideanSpace ℝ (Fin d))} (ξ₁ : EuclideanSpace ℝ (Fin d)) (ξ₂ : ℝ)
    {c₁ : κ → EuclideanSpace ℝ (Fin d)} {c₂ : κ → ℝ}
    (hfeas : ∃ u₀ ∈ U, ∀ k, 0 ≤ ⟪c₁ k, u₀⟫_ℝ + c₂ k) :
    ∃ u₀ w, IsCBFSlackQPFeasible U ξ₁ ξ₂ c₁ c₂ u₀ w := by
  obtain ⟨u₀, hu₀, hstrict⟩ := hfeas
  obtain ⟨w, hw⟩ := exists_slack_isCBFSlackQPFeasible_of_strict ξ₁ ξ₂ hu₀ hstrict
  exact ⟨u₀, w, hw⟩

end CBFSlackQPDefs

/-! ### 2. Polyhedral QP Reduction, Existence, and Uniqueness -/

section PolyhedralReduction

private lemma inner_eq_dotProduct_euclidean {d : ℕ} (a u : EuclideanSpace ℝ (Fin d)) :
    ⟪a, u⟫_ℝ = a.ofLp ⬝ᵥ u.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma snoc_dotProduct_cbfSlackPack {d : ℕ} (a : Fin d → ℝ) (b : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (w : ℝ) :
    (Fin.snoc a b : Fin (d + 1) → ℝ) ⬝ᵥ cbfSlackPack u w = a ⬝ᵥ u.ofLp + b * w := by
  simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    cbfSlackPack_castSucc, cbfSlackPack_last]

/-- Constraint matrix for reducing the polyhedral slack-relaxed CBF-QP to standard QP form
`A q ≤ b` over `Unit ⊕ κ ⊕ ν`. -/
def cbfSlackQPMatrix {d : ℕ} {κ ν : Type*} (ξ₁ : EuclideanSpace ℝ (Fin d))
    (c₁ : κ → EuclideanSpace ℝ (Fin d)) (A_U : Matrix ν (Fin d) ℝ) :
    Matrix (Unit ⊕ κ ⊕ ν) (Fin (d + 1)) ℝ :=
  Matrix.of (Sum.elim (fun _ ↦ Fin.snoc (-ξ₁.ofLp) 1)
    (Sum.elim (fun k ↦ Fin.snoc (-((c₁ k).ofLp)) 0) (fun j ↦ Fin.snoc (A_U j) 0)))

lemma cbfSlackQPMatrix_def {d : ℕ} {κ ν : Type*} (ξ₁ : EuclideanSpace ℝ (Fin d))
    (c₁ : κ → EuclideanSpace ℝ (Fin d)) (A_U : Matrix ν (Fin d) ℝ) :
    cbfSlackQPMatrix ξ₁ c₁ A_U = Matrix.of (Sum.elim (fun _ ↦ Fin.snoc (-ξ₁.ofLp) 1)
      (Sum.elim (fun k ↦ Fin.snoc (-((c₁ k).ofLp)) 0) (fun j ↦ Fin.snoc (A_U j) 0))) := by rfl

/-- Right-hand side vector for reducing the polyhedral slack-relaxed CBF-QP to standard QP form
`A q ≤ b` over `Unit ⊕ κ ⊕ ν`. -/
def cbfSlackQPRHS {κ ν : Type*} (ξ₂ : ℝ) (c₂ : κ → ℝ) (b_U : ν → ℝ) :
    Unit ⊕ κ ⊕ ν → ℝ :=
  Sum.elim (fun _ ↦ ξ₂) (Sum.elim c₂ b_U)

lemma cbfSlackQPRHS_def {κ ν : Type*} (ξ₂ : ℝ) (c₂ : κ → ℝ) (b_U : ν → ℝ) :
    cbfSlackQPRHS ξ₂ c₂ b_U = Sum.elim (fun _ ↦ ξ₂) (Sum.elim c₂ b_U) := by rfl

private lemma isQPFeasible_cbfSlackQPMatrix_iff_aux {d : ℕ} {κ ν : Type*}
    (ξ₁ : EuclideanSpace ℝ (Fin d)) (ξ₂ : ℝ)
    (c₁ : κ → EuclideanSpace ℝ (Fin d)) (c₂ : κ → ℝ)
    (A_U : Matrix ν (Fin d) ℝ) (b_U : ν → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (w : ℝ) :
    _root_.Optimization.IsQPFeasible (cbfSlackQPMatrix ξ₁ c₁ A_U)
        (cbfSlackQPRHS ξ₂ c₂ b_U) (cbfSlackPack u w) ↔
      IsCBFSlackQPFeasible {u : EuclideanSpace ℝ (Fin d) | ∀ j : ν, (A_U *ᵥ u.ofLp) j ≤ b_U j}
        ξ₁ ξ₂ c₁ c₂ u w := by
  rw [_root_.Optimization.isQPFeasible_iff, isCBFSlackQPFeasible_iff]
  simp only [Sum.forall, cbfSlackQPRHS_def, Sum.elim_inl, Sum.elim_inr]
  have hsoft : (cbfSlackQPMatrix ξ₁ c₁ A_U *ᵥ cbfSlackPack u w) (Sum.inl ()) ≤ ξ₂ ↔
      w ≤ ⟪ξ₁, u⟫_ℝ + ξ₂ := by
    change (Fin.snoc (-ξ₁.ofLp) (1 : ℝ) : Fin (d + 1) → ℝ) ⬝ᵥ cbfSlackPack u w ≤ ξ₂ ↔ _
    rw [snoc_dotProduct_cbfSlackPack, neg_dotProduct, inner_eq_dotProduct_euclidean]
    constructor <;> intro h <;> linarith
  have hstrict : (∀ k : κ,
      (cbfSlackQPMatrix ξ₁ c₁ A_U *ᵥ cbfSlackPack u w) (Sum.inr (Sum.inl k)) ≤ c₂ k) ↔
      ∀ k : κ, 0 ≤ ⟪c₁ k, u⟫_ℝ + c₂ k :=
    forall_congr' fun k ↦ by
      change (Fin.snoc (-((c₁ k).ofLp)) (0 : ℝ) : Fin (d + 1) → ℝ) ⬝ᵥ
        cbfSlackPack u w ≤ c₂ k ↔ _
      rw [snoc_dotProduct_cbfSlackPack, neg_dotProduct, inner_eq_dotProduct_euclidean]
      constructor <;> intro h <;> linarith
  have hU : (∀ j : ν,
      (cbfSlackQPMatrix ξ₁ c₁ A_U *ᵥ cbfSlackPack u w) (Sum.inr (Sum.inr j)) ≤ b_U j) ↔
      u ∈ {u : EuclideanSpace ℝ (Fin d) | ∀ j : ν, (A_U *ᵥ u.ofLp) j ≤ b_U j} :=
    forall_congr' fun j ↦ by
      change (Fin.snoc (A_U j) (0 : ℝ) : Fin (d + 1) → ℝ) ⬝ᵥ cbfSlackPack u w ≤ b_U j ↔
        A_U j ⬝ᵥ u.ofLp ≤ b_U j
      rw [snoc_dotProduct_cbfSlackPack, zero_mul, add_zero]
  rw [Unique.forall_iff, hsoft, hstrict, hU]
  tauto

/-- Equivalence between `_root_.Optimization.IsQPFeasible` for
`(cbfSlackQPMatrix, cbfSlackQPRHS)` and `PaperLib.Optimization.IsCBFSlackQPFeasible` for a
polyhedral admissible input set. -/
theorem isQPFeasible_cbfSlackQPMatrix_iff {d : ℕ} {κ ν : Type*}
    {U : Set (EuclideanSpace ℝ (Fin d))} (A_U : Matrix ν (Fin d) ℝ) (b_U : ν → ℝ)
    (hU : U = {u : EuclideanSpace ℝ (Fin d) | ∀ j : ν, (A_U *ᵥ u.ofLp) j ≤ b_U j})
    (ξ₁ : EuclideanSpace ℝ (Fin d)) (ξ₂ : ℝ)
    (c₁ : κ → EuclideanSpace ℝ (Fin d)) (c₂ : κ → ℝ) (q : Fin (d + 1) → ℝ) :
    _root_.Optimization.IsQPFeasible (cbfSlackQPMatrix ξ₁ c₁ A_U)
        (cbfSlackQPRHS ξ₂ c₂ b_U) q ↔
      IsCBFSlackQPFeasible U ξ₁ ξ₂ c₁ c₂ (cbfSlackUnpackU q) (cbfSlackUnpackW q) := by
  rw [hU]
  simpa using isQPFeasible_cbfSlackQPMatrix_iff_aux ξ₁ ξ₂ c₁ c₂ A_U b_U
    (cbfSlackUnpackU q) (cbfSlackUnpackW q)

/-- Equivalence between `_root_.Optimization.IsQPPrimalOpt` for
`(cbfSlackHessian d ε p, cbfSlackLinear ε uNom)` and `PaperLib.Optimization.IsCBFSlackQPOpt`
over a polyhedral admissible input set. -/
theorem isQPPrimalOpt_cbfSlackHessian_iff {d : ℕ} {κ ν : Type*}
    {ε p : ℝ} {uNom : EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} (A_U : Matrix ν (Fin d) ℝ) (b_U : ν → ℝ)
    (hU : U = {u : EuclideanSpace ℝ (Fin d) | ∀ j : ν, (A_U *ᵥ u.ofLp) j ≤ b_U j})
    (ξ₁ : EuclideanSpace ℝ (Fin d)) (ξ₂ : ℝ)
    (c₁ : κ → EuclideanSpace ℝ (Fin d)) (c₂ : κ → ℝ) (q : Fin (d + 1) → ℝ) :
    _root_.Optimization.IsQPPrimalOpt (cbfSlackHessian d ε p) (cbfSlackLinear ε uNom)
        (cbfSlackQPMatrix ξ₁ c₁ A_U) (cbfSlackQPRHS ξ₂ c₂ b_U) q ↔
      IsCBFSlackQPOpt ε p uNom U ξ₁ ξ₂ c₁ c₂ (cbfSlackUnpackU q) (cbfSlackUnpackW q) := by
  rw [_root_.Optimization.isQPPrimalOpt_iff, isCBFSlackQPOpt_iff,
    isQPFeasible_cbfSlackQPMatrix_iff A_U b_U hU]
  refine and_congr_right fun _ ↦ ⟨fun hopt u' w' huw ↦ ?_, fun hopt q' hq' ↦ ?_⟩
  · have hq' : _root_.Optimization.IsQPFeasible (cbfSlackQPMatrix ξ₁ c₁ A_U)
        (cbfSlackQPRHS ξ₂ c₂ b_U) (cbfSlackPack u' w') := by
      rw [isQPFeasible_cbfSlackQPMatrix_iff A_U b_U hU]
      simpa using huw
    have hle := hopt (cbfSlackPack u' w') hq'
    have hq_eq := qpObj_cbfSlackHessian_add_eq ε p uNom (cbfSlackUnpackU q) (cbfSlackUnpackW q)
    rw [cbfSlackPack_cbfSlackUnpack] at hq_eq
    have hq'_eq := qpObj_cbfSlackHessian_add_eq ε p uNom u' w'
    linarith
  · have hle := hopt (cbfSlackUnpackU q') (cbfSlackUnpackW q')
      ((isQPFeasible_cbfSlackQPMatrix_iff A_U b_U hU ξ₁ ξ₂ c₁ c₂ q').mp hq')
    have hq_eq := qpObj_cbfSlackHessian_add_eq ε p uNom (cbfSlackUnpackU q) (cbfSlackUnpackW q)
    rw [cbfSlackPack_cbfSlackUnpack] at hq_eq
    have hq'_eq := qpObj_cbfSlackHessian_add_eq ε p uNom (cbfSlackUnpackU q') (cbfSlackUnpackW q')
    rw [cbfSlackPack_cbfSlackUnpack] at hq'_eq
    linarith

/-- **Existence and uniqueness for polyhedral slack-relaxed CBF-QPs**: if `0 < ε`, `0 < p`, `U`
is a polyhedral admissible control set, and there exists `u₀ ∈ U` satisfying the strict safety
constraints, then there exists a unique optimal pair `(u*, w*)` satisfying
`PaperLib.Optimization.IsCBFSlackQPOpt`. -/
theorem existsUnique_isCBFSlackQPOpt_of_polyhedral {d : ℕ} {κ ν : Type*}
    [Finite κ] [Finite ν] {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (uNom : EuclideanSpace ℝ (Fin d))
    {U : Set (EuclideanSpace ℝ (Fin d))} (A_U : Matrix ν (Fin d) ℝ) (b_U : ν → ℝ)
    (hU : U = {u : EuclideanSpace ℝ (Fin d) | ∀ j : ν, (A_U *ᵥ u.ofLp) j ≤ b_U j})
    (ξ₁ : EuclideanSpace ℝ (Fin d)) (ξ₂ : ℝ)
    (c₁ : κ → EuclideanSpace ℝ (Fin d)) (c₂ : κ → ℝ)
    (hfeas : ∃ u₀ ∈ U, ∀ k, 0 ≤ ⟪c₁ k, u₀⟫_ℝ + c₂ k) :
    ∃! z : EuclideanSpace ℝ (Fin d) × ℝ,
      IsCBFSlackQPOpt ε p uNom U ξ₁ ξ₂ c₁ c₂ z.fst z.snd := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : Fintype ν := Fintype.ofFinite ν
  obtain ⟨u₀, w₀, h₀⟩ := exists_isCBFSlackQPFeasible_of_strict ξ₁ ξ₂ hfeas
  have hq₀ : _root_.Optimization.IsQPFeasible (cbfSlackQPMatrix ξ₁ c₁ A_U)
      (cbfSlackQPRHS ξ₂ c₂ b_U) (cbfSlackPack u₀ w₀) := by
    rw [isQPFeasible_cbfSlackQPMatrix_iff A_U b_U hU]
    simpa using h₀
  obtain ⟨qStar, hqStar, huniq⟩ := _root_.Optimization.existsUnique_isQPPrimalOpt_of_posDef
    (posDef_cbfSlackHessian hε hp) (cbfSlackLinear ε uNom)
    (cbfSlackQPMatrix ξ₁ c₁ A_U) (cbfSlackQPRHS ξ₂ c₂ b_U)
    ⟨cbfSlackPack u₀ w₀, hq₀⟩
  refine ⟨(cbfSlackUnpackU qStar, cbfSlackUnpackW qStar),
    (isQPPrimalOpt_cbfSlackHessian_iff A_U b_U hU ξ₁ ξ₂ c₁ c₂ qStar).mp hqStar,
    fun z hz ↦ ?_⟩
  have hz_qp : _root_.Optimization.IsQPPrimalOpt (cbfSlackHessian d ε p) (cbfSlackLinear ε uNom)
      (cbfSlackQPMatrix ξ₁ c₁ A_U) (cbfSlackQPRHS ξ₂ c₂ b_U) (cbfSlackPack z.fst z.snd) := by
    rw [isQPPrimalOpt_cbfSlackHessian_iff A_U b_U hU]
    simpa using hz
  have hqeq := huniq (cbfSlackPack z.fst z.snd) hz_qp
  ext i
  · simpa using congrArg (fun q ↦ (cbfSlackUnpackU q).ofLp i) hqeq
  · simpa using congrArg cbfSlackUnpackW hqeq

/-- **Unconstrained existence and uniqueness for slack-relaxed CBF-QPs** (`U = Set.univ`, via the
empty polyhedral index type `ν = Empty`). -/
theorem existsUnique_isCBFSlackQPOpt_univ {d : ℕ} {κ : Type*} [Finite κ]
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) (uNom : EuclideanSpace ℝ (Fin d))
    (ξ₁ : EuclideanSpace ℝ (Fin d)) (ξ₂ : ℝ)
    (c₁ : κ → EuclideanSpace ℝ (Fin d)) (c₂ : κ → ℝ)
    (hfeas : ∃ u₀ : EuclideanSpace ℝ (Fin d), ∀ k, 0 ≤ ⟪c₁ k, u₀⟫_ℝ + c₂ k) :
    ∃! z : EuclideanSpace ℝ (Fin d) × ℝ,
      IsCBFSlackQPOpt ε p uNom Set.univ ξ₁ ξ₂ c₁ c₂ z.fst z.snd :=
  existsUnique_isCBFSlackQPOpt_of_polyhedral hε hp uNom (0 : Matrix Empty (Fin d) ℝ) 0
    (by ext; simp) ξ₁ ξ₂ c₁ c₂ (let ⟨u₀, hu₀⟩ := hfeas; ⟨u₀, Set.mem_univ _, hu₀⟩)

end PolyhedralReduction

/-! ### 3. Fréchet-Derivative Equivalence and Control-Affine Invariance Bridge -/

section DerivativeAndControlBarrierBridge

/-- Fréchet-derivative equivalence for `PaperLib.Optimization.IsCBFSlackQPFeasible` given
`HasGradientAt` witnesses at `x`. -/
theorem isCBFSlackQPFeasible_deriv_iff {d : ℕ} {κ : Type*}
    {U : Set (EuclideanSpace ℝ (Fin d))} {b₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : κ → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {ξ₁ : EuclideanSpace ℝ (Fin d)} {c₁ : κ → EuclideanSpace ℝ (Fin d)}
    (hb₀ : HasGradientAt b₀ ξ₁ x) (hg : ∀ k, HasGradientAt (g k) (c₁ k) x)
    (b₀dot : ℝ) (α₀ : ℝ → ℝ) (α : κ → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (w : ℝ) :
    (u ∈ U ∧ w ≤ fderiv ℝ b₀ x u + b₀dot + α₀ (b₀ x) ∧
      ∀ k, 0 ≤ fderiv ℝ (g k) x u + α k (g k x)) ↔
      IsCBFSlackQPFeasible U ξ₁ (b₀dot + α₀ (b₀ x)) c₁ (fun k ↦ α k (g k x)) u w := by
  rw [isCBFSlackQPFeasible_iff]
  simp_rw [hb₀.fderiv_apply, (hg _).fderiv_apply, add_assoc]

/-- Fréchet-derivative equivalence for `PaperLib.Optimization.IsCBFSlackQPOpt` given
`HasGradientAt` witnesses at `x`. -/
theorem isCBFSlackQPOpt_deriv_iff {d : ℕ} {κ : Type*} {ε p : ℝ}
    {uNom : EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin d))}
    {b₀ : EuclideanSpace ℝ (Fin d) → ℝ} {g : κ → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {ξ₁ : EuclideanSpace ℝ (Fin d)}
    {c₁ : κ → EuclideanSpace ℝ (Fin d)}
    (hb₀ : HasGradientAt b₀ ξ₁ x) (hg : ∀ k, HasGradientAt (g k) (c₁ k) x)
    (b₀dot : ℝ) (α₀ : ℝ → ℝ) (α : κ → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (w : ℝ) :
    ((u ∈ U ∧ w ≤ fderiv ℝ b₀ x u + b₀dot + α₀ (b₀ x) ∧
      ∀ k, 0 ≤ fderiv ℝ (g k) x u + α k (g k x)) ∧
      ∀ u' w', u' ∈ U → w' ≤ fderiv ℝ b₀ x u' + b₀dot + α₀ (b₀ x) →
        (∀ k, 0 ≤ fderiv ℝ (g k) x u' + α k (g k x)) →
        cbfSlackQPObj ε p uNom u w ≤ cbfSlackQPObj ε p uNom u' w') ↔
      IsCBFSlackQPOpt ε p uNom U ξ₁ (b₀dot + α₀ (b₀ x)) c₁ (fun k ↦ α k (g k x)) u w := by
  rw [isCBFSlackQPOpt_iff]
  refine and_congr (isCBFSlackQPFeasible_deriv_iff hb₀ hg b₀dot α₀ α u w) ?_
  refine forall₂_congr fun u' w' ↦ ?_
  have hiff := isCBFSlackQPFeasible_deriv_iff (U := U) hb₀ hg b₀dot α₀ α u' w'
  exact ⟨fun h hfeas ↦ have ⟨h1, h2, h3⟩ := hiff.mpr hfeas; h h1 h2 h3,
    fun h h1 h2 h3 ↦ h (hiff.mp ⟨h1, h2, h3⟩)⟩

/-- Linear-gain specialization of `PaperLib.Optimization.isCBFSlackQPFeasible_deriv_iff` for
`α₀ r = a₀ * r` and `α k r = a k * r`. -/
theorem isCBFSlackQPFeasible_linear_deriv_iff {d : ℕ} {κ : Type*}
    {U : Set (EuclideanSpace ℝ (Fin d))} {b₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : κ → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {ξ₁ : EuclideanSpace ℝ (Fin d)} {c₁ : κ → EuclideanSpace ℝ (Fin d)}
    (hb₀ : HasGradientAt b₀ ξ₁ x) (hg : ∀ k, HasGradientAt (g k) (c₁ k) x)
    (b₀dot : ℝ) {α₀ : ℝ → ℝ} {α : κ → ℝ → ℝ} {a₀ : ℝ} {a : κ → ℝ}
    (hα₀ : ∀ r, α₀ r = a₀ * r) (hα : ∀ k r, α k r = a k * r)
    (u : EuclideanSpace ℝ (Fin d)) (w : ℝ) :
    (u ∈ U ∧ w ≤ fderiv ℝ b₀ x u + b₀dot + α₀ (b₀ x) ∧
      ∀ k, 0 ≤ fderiv ℝ (g k) x u + α k (g k x)) ↔
      IsCBFSlackQPFeasible U ξ₁ (b₀dot + a₀ * b₀ x) c₁ (fun k ↦ a k * g k x) u w := by
  simpa only [hα₀, hα] using isCBFSlackQPFeasible_deriv_iff hb₀ hg b₀dot α₀ α u w

/-- Linear-gain specialization of `PaperLib.Optimization.isCBFSlackQPOpt_deriv_iff` for
`α₀ r = a₀ * r` and `α k r = a k * r`. -/
theorem isCBFSlackQPOpt_linear_deriv_iff {d : ℕ} {κ : Type*} {ε p : ℝ}
    {uNom : EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin d))}
    {b₀ : EuclideanSpace ℝ (Fin d) → ℝ} {g : κ → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {ξ₁ : EuclideanSpace ℝ (Fin d)}
    {c₁ : κ → EuclideanSpace ℝ (Fin d)}
    (hb₀ : HasGradientAt b₀ ξ₁ x) (hg : ∀ k, HasGradientAt (g k) (c₁ k) x)
    (b₀dot : ℝ) {α₀ : ℝ → ℝ} {α : κ → ℝ → ℝ} {a₀ : ℝ} {a : κ → ℝ}
    (hα₀ : ∀ r, α₀ r = a₀ * r) (hα : ∀ k r, α k r = a k * r)
    (u : EuclideanSpace ℝ (Fin d)) (w : ℝ) :
    ((u ∈ U ∧ w ≤ fderiv ℝ b₀ x u + b₀dot + α₀ (b₀ x) ∧
      ∀ k, 0 ≤ fderiv ℝ (g k) x u + α k (g k x)) ∧
      ∀ u' w', u' ∈ U → w' ≤ fderiv ℝ b₀ x u' + b₀dot + α₀ (b₀ x) →
        (∀ k, 0 ≤ fderiv ℝ (g k) x u' + α k (g k x)) →
        cbfSlackQPObj ε p uNom u w ≤ cbfSlackQPObj ε p uNom u' w') ↔
      IsCBFSlackQPOpt ε p uNom U ξ₁ (b₀dot + a₀ * b₀ x) c₁ (fun k ↦ a k * g k x) u w := by
  simpa only [hα₀, hα] using isCBFSlackQPOpt_deriv_iff hb₀ hg b₀dot α₀ α u w

/-- Unconstrained existence and uniqueness directly for the Fréchet-derivative CBF-QP over
`U = Set.univ`. -/
theorem existsUnique_isCBFSlackQPOpt_deriv_univ {d : ℕ} {κ : Type*} [Finite κ]
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) (uNom : EuclideanSpace ℝ (Fin d))
    {b₀ : EuclideanSpace ℝ (Fin d) → ℝ} {g : κ → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {ξ₁ : EuclideanSpace ℝ (Fin d)}
    {c₁ : κ → EuclideanSpace ℝ (Fin d)}
    (hb₀ : HasGradientAt b₀ ξ₁ x) (hg : ∀ k, HasGradientAt (g k) (c₁ k) x)
    (b₀dot : ℝ) (α₀ : ℝ → ℝ) (α : κ → ℝ → ℝ)
    (hfeas : ∃ u₀ : EuclideanSpace ℝ (Fin d), ∀ k, 0 ≤ fderiv ℝ (g k) x u₀ + α k (g k x)) :
    ∃! z : EuclideanSpace ℝ (Fin d) × ℝ,
      (z.snd ≤ fderiv ℝ b₀ x z.fst + b₀dot + α₀ (b₀ x) ∧
        ∀ k, 0 ≤ fderiv ℝ (g k) x z.fst + α k (g k x)) ∧
      ∀ u' w', w' ≤ fderiv ℝ b₀ x u' + b₀dot + α₀ (b₀ x) →
        (∀ k, 0 ≤ fderiv ℝ (g k) x u' + α k (g k x)) →
        cbfSlackQPObj ε p uNom z.fst z.snd ≤ cbfSlackQPObj ε p uNom u' w' := by
  have hfeas' : ∃ u₀ : EuclideanSpace ℝ (Fin d), ∀ k, 0 ≤ ⟪c₁ k, u₀⟫_ℝ + α k (g k x) := by
    obtain ⟨u₀, hu₀⟩ := hfeas
    exact ⟨u₀, fun k ↦ by simpa [(hg k).fderiv_apply] using hu₀ k⟩
  obtain ⟨z, hz, huniq⟩ := existsUnique_isCBFSlackQPOpt_univ hε hp uNom ξ₁ (b₀dot + α₀ (b₀ x)) c₁
    (fun k ↦ α k (g k x)) hfeas'
  refine ⟨z, ?_, fun z' hz' ↦ huniq z' ?_⟩
  · simpa [Set.mem_univ, true_and] using
      (isCBFSlackQPOpt_deriv_iff hb₀ hg b₀dot α₀ α z.fst z.snd).mpr hz
  · dsimp only
    rw [← isCBFSlackQPOpt_deriv_iff hb₀ hg b₀dot α₀ α z'.fst z'.snd]
    exact ⟨⟨Set.mem_univ _, hz'.left⟩, fun u' w' _ hw' hstrict' ↦ hz'.right u' w' hw' hstrict'⟩

private lemma fderiv_controlAffineField {E : Type*} {d : ℕ} {g : E → ℝ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F₀ : E → E) (B : Fin d → E → E) (x : E) (u : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ g x (ODE.controlAffineField F₀ B u.ofLp x) =
      ⟪WithLp.toLp 2 (fun ℓ ↦ fderiv ℝ g x (B ℓ x)), u⟫_ℝ + fderiv ℝ g x (F₀ x) := by
  rw [ODE.controlAffineField_apply, map_add, map_sum, inner_eq_dotProduct_euclidean]
  simp only [dotProduct, map_smul, smul_eq_mul]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- Equivalence between control-affine superlevel CBF-QP feasibility and membership in
`ODE.cbfInputSet` for the negated sublevel barriers `fun k z ↦ -g k z` together with the soft
slack inequality. -/
theorem isCBFSlackQPFeasible_iff_mem_cbfInputSet {E : Type*} {d : ℕ} {κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F₀ : E → E) (B : Fin d → E → E) (g : κ → E → ℝ) (α : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (x : E)
    (ξ₁ : EuclideanSpace ℝ (Fin d)) (ξ₂ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (w : ℝ) :
    (IsCBFSlackQPFeasible U ξ₁ ξ₂
        (fun k ↦ WithLp.toLp 2 (fun ℓ ↦ fderiv ℝ (g k) x (B ℓ x)))
        (fun k ↦ fderiv ℝ (g k) x (F₀ x) + α * g k x) u w) ↔
      (u.ofLp ∈ ODE.cbfInputSet F₀ B (fun k z ↦ -g k z) (Fin.elim0 : Fin 0 → E → ℝ) α
          (WithLp.ofLp '' U) x ∧ w ≤ ⟪ξ₁, u⟫_ℝ + ξ₂) := by
  rw [isCBFSlackQPFeasible_iff, ODE.mem_cbfInputSet_iff]
  have hmem : u.ofLp ∈ WithLp.ofLp '' U ↔ u ∈ U :=
    ⟨fun ⟨v, hvU, hveq⟩ ↦ (WithLp.ofLp_injective 2 hveq) ▸ hvU,
      fun hu ↦ ⟨u, hu, rfl⟩⟩
  have hstrict : (∀ k, 0 ≤ ⟪WithLp.toLp 2 (fun ℓ ↦ fderiv ℝ (g k) x (B ℓ x)), u⟫_ℝ +
        (fderiv ℝ (g k) x (F₀ x) + α * g k x)) ↔
      (∀ k, fderiv ℝ (fun z ↦ -g k z) x (ODE.controlAffineField F₀ B u.ofLp x) ≤
        -α * (-g k x)) :=
    forall_congr' fun k ↦ by
      rw [show (fun z ↦ -g k z) = -g k from rfl, fderiv_neg, neg_apply,
        fderiv_controlAffineField]
      constructor <;> intro h <;> linarith
  have hEmpty : ∀ j : Fin 0,
      fderiv ℝ (Fin.elim0 j : E → ℝ) x (ODE.controlAffineField F₀ B u.ofLp x) =
        -α * (Fin.elim0 j : E → ℝ) x := fun j ↦ j.elim0
  rw [hmem, hstrict]
  exact ⟨fun ⟨hu, hw, hs⟩ ↦ ⟨⟨hu, hs, hEmpty⟩, hw⟩,
    fun ⟨⟨hu, hs, _⟩, hw⟩ ↦ ⟨hu, hw, hs⟩⟩

/-- **Closed-loop forward invariance from slack-relaxed CBF-QP optimality**: any feedback
controller `k : E → EuclideanSpace ℝ (Fin d)` solving `PaperLib.Optimization.IsCBFSlackQPOpt`
with state-dependent nominal reference `uNom` and weights `ε, p` for the control-affine CBF
constraints on `X` renders the superlevel safe set `{z | ∀ i, 0 ≤ g i z}` forward invariant
on `X`. -/
theorem isForwardInvariantOn_barrierSafeSet_of_isCBFSlackQPOpt {E : Type*} {d : ℕ} {κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε p α : ℝ} {uNom : E → EuclideanSpace ℝ (Fin d)}
    {F₀ : E → E} {B : Fin d → E → E} {g : κ → E → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {X : Set E}
    (hg_diff : ∀ z ∈ X, ∀ i, DifferentiableAt ℝ (g i) z)
    {ξ₁ : E → EuclideanSpace ℝ (Fin d)} {ξ₂ : E → ℝ}
    {k : E → EuclideanSpace ℝ (Fin d)} {w : E → ℝ}
    (hk : ∀ z ∈ X, IsCBFSlackQPOpt ε p (uNom z) U (ξ₁ z) (ξ₂ z)
      (fun i ↦ WithLp.toLp 2 (fun ℓ ↦ fderiv ℝ (g i) z (B ℓ z)))
      (fun i ↦ fderiv ℝ (g i) z (F₀ z) + α * g i z) (k z) (w z)) :
    ODE.IsForwardInvariantOn (fun z ↦ ODE.controlAffineField F₀ B (k z).ofLp z) X
      {z : E | ∀ i, 0 ≤ g i z} := by
  have hsafe : {z : E | ∀ i, 0 ≤ g i z} =
      ODE.barrierSafeSet (fun i z ↦ -g i z) (Fin.elim0 : Fin 0 → E → ℝ) := by
    ext z
    simp [ODE.mem_barrierSafeSet_iff]
  rw [hsafe]
  refine ODE.isForwardInvariantOn_barrierSafeSet_of_fderiv (α := α)
    (fun z hz i ↦ (hg_diff z hz i).neg) (fun _ _ j ↦ j.elim0)
    (fun z hz i ↦ ?_) (fun _ _ j ↦ j.elim0)
  have hmem := ((isCBFSlackQPFeasible_iff_mem_cbfInputSet F₀ B g α U z (ξ₁ z) (ξ₂ z)
    (k z) (w z)).mp (hk z hz).feasible).left
  exact (ODE.mem_cbfInputSet_iff.mp hmem).right.left i

end DerivativeAndControlBarrierBridge

/-! ### 4. Non-Vacuity Check -/

-- Non-vacuity check on `EuclideanSpace ℝ (Fin 2)` with `ε = 1 > 0`, `p = 2 > 0`,
-- nontrivial nominal control `uNom = (2, 0) ≠ 0`, polyhedral input bound `u₀ ≤ 5`,
-- active soft constraint `u₀ - 5 ≥ w`, and active strict safety constraint `u₁ - 1 ≥ 0`,
-- attaining its unique optimum at `(u*, w*) = ((4, 1), -1)`.
example :
    ∃ (uNom uStar : EuclideanSpace ℝ (Fin 2)) (U : Set (EuclideanSpace ℝ (Fin 2)))
      (ξ₁ : EuclideanSpace ℝ (Fin 2)) (ξ₂ : ℝ)
      (c₁ : Unit → EuclideanSpace ℝ (Fin 2)) (c₂ : Unit → ℝ) (wStar : ℝ),
      uNom ≠ 0 ∧ uStar ≠ uNom ∧ wStar ≠ 0 ∧
      IsCBFSlackQPOpt 1 2 uNom U ξ₁ ξ₂ c₁ c₂ uStar wStar := by
  let uNom : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let uStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {u | u.ofLp 0 ≤ 5}
  let ξ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let ξ₂ : ℝ := -5
  let c₁ : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 1]
  let c₂ : Unit → ℝ := fun _ ↦ -1
  let wStar : ℝ := -1
  have hinner : ∀ (a b : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      ⟪WithLp.toLp 2 ![a, b], u⟫_ℝ = a * u.ofLp 0 + b * u.ofLp 1 := fun a b u ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    change u.ofLp 0 * a + u.ofLp 1 * b = _
    ring
  have hobj : ∀ (u : EuclideanSpace ℝ (Fin 2)) (w : ℝ),
      cbfSlackQPObj 1 2 uNom u w = (u.ofLp 0 - 2) ^ 2 + (u.ofLp 1) ^ 2 + 2 * w ^ 2 := by
    intro u w
    rw [cbfSlackQPObj_def, one_mul, euclidean_norm_sq_eq_sum_sq, Fin.sum_univ_two]
    change (u.ofLp 0 - 2) ^ 2 + (u.ofLp 1 - 0) ^ 2 + 2 * w ^ 2 = _
    ring
  have hfeas : IsCBFSlackQPFeasible U ξ₁ ξ₂ c₁ c₂ uStar wStar := by
    rw [isCBFSlackQPFeasible_iff]
    refine ⟨?_, ?_, fun _ ↦ ?_⟩
    · change (4 : ℝ) ≤ 5; norm_num
    · rw [hinner]; change (-1 : ℝ) ≤ 1 * 4 + 0 * 1 + -5; norm_num
    · rw [hinner]; change (0 : ℝ) ≤ 0 * 4 + 1 * 1 + -1; norm_num
  have hopt : IsCBFSlackQPOpt 1 2 uNom U ξ₁ ξ₂ c₁ c₂ uStar wStar := by
    refine ⟨hfeas, fun u w hw ↦ ?_⟩
    have hsoft := hw.soft_le
    have hstrict := hw.strict_nonneg ()
    rw [hinner] at hsoft hstrict
    rw [hobj, hobj]
    change (4 - 2) ^ 2 + (1 : ℝ) ^ 2 + 2 * (-1) ^ 2 ≤ _
    nlinarith [sq_nonneg ((u.ofLp 0 - 2) + 2 * w), sq_nonneg (u.ofLp 1 - 1)]
  refine ⟨uNom, uStar, U, ξ₁, ξ₂, c₁, c₂, wStar, ?_, ?_, ?_, hopt⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    norm_num [uNom] at h0
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    norm_num [uNom, uStar] at h0
  · norm_num [wStar]

end PaperLib.Optimization
