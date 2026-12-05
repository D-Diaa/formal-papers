module

public import PaperLib.Optimization.TrustRegion.CauchyReduction
public import PaperLib.Optimization.TrustRegion.ClusterSet
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.Optimization.TrustRegion.Stationarity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Global Convergence of Trust-Region and Levenberg–Marquardt Methods

Global first-order convergence theory for trust-region algorithms with Cauchy-decrease steps and
nonlinear least-squares / Levenberg–Marquardt optimization (Nocedal & Wright, *Numerical
Optimization*, Ch. 4 and Ch. 10) on normed, inner product, and Hilbert spaces, under standard Lean
axioms.

## Main declarations

- **Predicted decrease & descent**: `Optimization.trustRegionPred`, `Optimization.trustRegionRatio`,
  `Optimization.half_norm_mul_min_le_trustRegionPred_of_isCauchyDecrease`,
  `Optimization.abs_sub_sub_inner_le_half_of_hasFDerivAt`,
  `Optimization.abs_sub_quadraticModel_le_half_add_opNorm_of_hasFDerivAt`.
- **Trust-region global convergence**: `Optimization.IsTrustRegionSequence`,
  `Optimization.isTrustRegionSequence_of_isCauchyDecrease_of_ratio`,
  `Optimization.liminf_norm_grad_eq_zero_of_trustRegion` (Thm. 4.5),
  `Optimization.tendsto_norm_grad_zero_of_trustRegion` (Thm. 4.6),
  `Optimization.tendsto_norm_grad_zero_of_trustRegion_sublevel`,
  `Optimization.clusterSet_nonempty_compact_stationary_of_trustRegion_sublevel`,
  `Optimization.tendsto_iterate_of_trustRegion_posDef_hessian`,
  `Optimization.tendsto_norm_grad_zero_of_not_summable_radius`.
- **Levenberg–Marquardt & least-squares**: `Optimization.hasGradientAt_half_norm_sq_comp`,
  `Optimization.isCauchyDecrease_of_levenbergMarquardt_kkt`,
  `Optimization.lipschitzOnWith_adjoint_fderiv_apply_of_isBounded`,
  `Optimization.tendsto_adjoint_fderiv_apply_residual_zero` (Thm. 10.3),
  `Optimization.tendsto_transpose_mulVec_residual_zero`.
- **Witnesses & counterexamples**: `Optimization.trustRegion_cauchy_quadratic_witness`,
  `Optimization.levenbergMarquardt_nonlinear_leastSquares_witness`,
  `Optimization.trustRegion_geometric_radius_collapse_counterexample`,
  `Optimization.trustRegion_unbounded_sublevel_counterexample`.
-/

public section

open Filter Set
open scoped ContDiff Gradient InnerProductSpace Matrix NNReal Topology

namespace Optimization

section PredictedDecrease

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Predicted reduction `-quadraticModel 0 g B 0 s` of a step `s : E` for gradient `g : E` and
model curvature operator `B : E →L[ℝ] E`. -/
noncomputable def trustRegionPred (g : E) (B : E →L[ℝ] E) (s : E) : ℝ :=
  -quadraticModel 0 g B 0 s

/-- Definitional equality unfolding `Optimization.trustRegionPred`. -/
lemma trustRegionPred_def (g : E) (B : E →L[ℝ] E) (s : E) :
    trustRegionPred g B s = -quadraticModel 0 g B 0 s := (rfl)

/-- Explicit inner-product formula for `Optimization.trustRegionPred`. -/
@[simp, grind =]
lemma trustRegionPred_apply (g : E) (B : E →L[ℝ] E) (s : E) :
    trustRegionPred g B s = -(⟪g, s⟫_ℝ + (1 / 2 : ℝ) * ⟪s, B s⟫_ℝ) := by
  rw [trustRegionPred_def, quadraticModel_def, sub_zero, zero_add]

/-- Zero step gives zero predicted reduction. -/
lemma trustRegionPred_zero (g : E) (B : E →L[ℝ] E) : trustRegionPred g B 0 = 0 := by simp

/-- Actual-to-predicted reduction ratio `(L x - L (x + s)) / trustRegionPred g B s`. Guarded at
zero denominator by `0 < trustRegionPred g B s`. -/
noncomputable def trustRegionRatio (L : E → ℝ) (g : E) (B : E →L[ℝ] E) (x s : E) : ℝ :=
  (L x - L (x + s)) / trustRegionPred g B s

/-- Definitional equality unfolding `Optimization.trustRegionRatio`. -/
lemma trustRegionRatio_def (L : E → ℝ) (g : E) (B : E →L[ℝ] E) (x s : E) :
    trustRegionRatio L g B x s = (L x - L (x + s)) / trustRegionPred g B s := (rfl)

/-- Guarded upper-threshold characterization for `Optimization.trustRegionRatio`. -/
lemma trustRegionRatio_lt_iff {L : E → ℝ} {g : E} {B : E →L[ℝ] E} {x s : E} {η : ℝ}
    (hpos : 0 < trustRegionPred g B s) :
    trustRegionRatio L g B x s < η ↔ L x - L (x + s) < η * trustRegionPred g B s :=
  div_lt_iff₀ hpos

/-- Guarded lower-threshold (`≤`) characterization for `Optimization.trustRegionRatio`. -/
lemma le_trustRegionRatio_iff {L : E → ℝ} {g : E} {B : E →L[ℝ] E} {x s : E} {η : ℝ}
    (hpos : 0 < trustRegionPred g B s) :
    η ≤ trustRegionRatio L g B x s ↔ η * trustRegionPred g B s ≤ L x - L (x + s) :=
  le_div_iff₀ hpos

/-- Guarded strict lower-threshold (`<`) characterization for `Optimization.trustRegionRatio`. -/
lemma lt_trustRegionRatio_iff {L : E → ℝ} {g : E} {B : E →L[ℝ] E} {x s : E} {η : ℝ}
    (hpos : 0 < trustRegionPred g B s) :
    η < trustRegionRatio L g B x s ↔ η * trustRegionPred g B s < L x - L (x + s) :=
  lt_div_iff₀ hpos

/-- **Cauchy-decrease lower bound**: if `0 ≤ Δ`, `‖B‖ ≤ M` with `0 < M`, and `s` satisfies
`IsCauchyDecrease B g Δ s`, then `trustRegionPred g B s ≥ (1 / 2) * ‖g‖ * min Δ (‖g‖ / M)`. -/
theorem half_norm_mul_min_le_trustRegionPred_of_isCauchyDecrease
    {B : E →L[ℝ] E} {g : E} {Δ M : ℝ} (hΔ : 0 ≤ Δ) (hM_pos : 0 < M) (hBM : ‖B‖ ≤ M)
    {s : E} (hs : IsCauchyDecrease B g Δ s) :
    (1 / 2 : ℝ) * ‖g‖ * min Δ (‖g‖ / M) ≤ trustRegionPred g B s := by
  rw [trustRegionPred_def]
  by_cases hg : g = 0
  · subst hg; simpa using neg_nonneg.mpr hs.nonpos
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    let t : ℝ := min (Δ / ‖g‖) (1 / M)
    have ht0 : 0 ≤ t := le_min (div_nonneg hΔ hg_pos.le) (by positivity)
    have htM : t * M ≤ 1 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le).trans_eq
        (one_div_mul_cancel hM_pos.ne')
    have ht_mul : t * ‖g‖ = min Δ (‖g‖ / M) := by
      rw [min_mul_of_nonneg _ _ hg_pos.le, div_mul_cancel₀ Δ hg_pos.ne', one_div_mul_eq_div]
    have htΔ : ‖(-t) • g‖ ≤ Δ := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg ht0, ht_mul]; exact min_le_left _ _
    have hray := hs.le_ray ht0 htΔ
    have hq_ray : quadraticModel 0 g B 0 ((-t) • g) =
        -t * ‖g‖ ^ 2 + (1 / 2 : ℝ) * t ^ 2 * ⟪g, B g⟫_ℝ := by
      simp only [quadraticModel_def, sub_zero, zero_add, map_smul, map_neg,
        inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial]; ring
    have hcurv : ⟪g, B g⟫_ℝ ≤ M * ‖g‖ ^ 2 := by
      have hcs := (le_abs_self _).trans (abs_real_inner_le_norm g (B g))
      have hnb : ‖B g‖ ≤ M * ‖g‖ :=
        (B.le_opNorm g).trans (mul_le_mul_of_nonneg_right hBM hg_pos.le)
      nlinarith [mul_le_mul_of_nonneg_left hnb hg_pos.le]
    have h1 := mul_le_mul_of_nonneg_left hcurv (by positivity : 0 ≤ (1 / 2 : ℝ) * t ^ 2)
    have htm : t * (t * M) ≤ t * 1 := mul_le_mul_of_nonneg_left htM ht0
    have hquad : quadraticModel 0 g B 0 ((-t) • g) ≤ -(1 / 2 : ℝ) * t * ‖g‖ ^ 2 := by
      rw [hq_ray]; nlinarith [sq_nonneg ‖g‖]
    have hrhs : (1 / 2 : ℝ) * ‖g‖ * min Δ (‖g‖ / M) = (1 / 2 : ℝ) * t * ‖g‖ ^ 2 := by
      rw [← ht_mul]; ring
    linarith

/-- Self-contained Cauchy-decrease lower bound using `max 1 ‖B‖` to guard against `B = 0`. -/
theorem half_norm_mul_min_max_one_le_trustRegionPred_of_isCauchyDecrease
    {B : E →L[ℝ] E} {g : E} {Δ : ℝ} (hΔ : 0 ≤ Δ) {s : E} (hs : IsCauchyDecrease B g Δ s) :
    (1 / 2 : ℝ) * ‖g‖ * min Δ (‖g‖ / max 1 ‖B‖) ≤ trustRegionPred g B s :=
  half_norm_mul_min_le_trustRegionPred_of_isCauchyDecrease hΔ (by positivity) (le_max_right 1 ‖B‖)
    hs

end PredictedDecrease

section DescentLemma

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma add_smul_mem_convex {Ω : Set E} (hΩ : Convex ℝ Ω) {x p : E}
    (hx : x ∈ Ω) (hxp : x + p ∈ Ω) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    x + τ • p ∈ Ω := by
  rw [show x + τ • p = (1 - τ) • x + τ • (x + p) by rw [smul_add, sub_smul, one_smul]; abel]
  exact hΩ hx hxp (sub_nonneg.mpr hτ.2) hτ.1 (sub_add_cancel 1 τ)

/-- **Lipschitz-gradient descent lemma** via `HasFDerivAt`: if `g` is `K`-Lipschitz on convex `Ω`
containing `x` and `x + p`, and `L` has Fréchet derivative `innerSL ℝ (g z)` along `[x, x + p]`,
then `|L (x + p) - L x - ⟪g x, p⟫_ℝ| ≤ (1 / 2) * K * ‖p‖ ^ 2`. -/
theorem abs_sub_sub_inner_le_half_of_hasFDerivAt
    {Ω : Set E} {L : E → ℝ} {g : E → E} {K : ℝ≥0} {x p : E}
    (hΩ : Convex ℝ Ω) (hx : x ∈ Ω) (hxp : x + p ∈ Ω) (hg_lip : LipschitzOnWith K g Ω)
    (hL : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt L (innerSL ℝ (g (x + τ • p))) (x + τ • p)) :
    |L (x + p) - L x - ⟪g x, p⟫_ℝ| ≤ (1 / 2 : ℝ) * (K : ℝ) * ‖p‖ ^ 2 := by
  let φ : ℝ → ℝ := fun τ ↦ L (x + τ • p) - L x - τ * ⟪g x, p⟫_ℝ
  let φ' : ℝ → ℝ := fun τ ↦ ⟪g (x + τ • p) - g x, p⟫_ℝ
  have hφ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' τ) τ := fun τ hτ ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • p) p τ := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id τ).smul_const p).const_add x
    have h1 : HasDerivAt (fun t : ℝ ↦ L (x + t • p)) (⟪g (x + τ • p), p⟫_ℝ) τ := by
      simpa only [Function.comp_def, innerSL_apply_apply] using (hL τ hτ).comp_hasDerivAt τ hline
    have h2 : HasDerivAt (fun t : ℝ ↦ L x + t * ⟪g x, p⟫_ℝ) (⟪g x, p⟫_ℝ) τ := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id τ).mul_const ⟪g x, p⟫_ℝ).const_add (L x)
    exact ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only [φ]; simp only [Pi.sub_apply]; ring)).congr_deriv
      (by dsimp only [φ']; rw [inner_sub_left])
  let B : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * (K : ℝ) * ‖p‖ ^ 2 * τ ^ 2
  let B' : ℝ → ℝ := fun τ ↦ (K : ℝ) * ‖p‖ ^ 2 * τ
  have hB : ∀ τ : ℝ, HasDerivAt B (B' τ) τ := fun τ ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * τ) τ := by simpa using hasDerivAt_pow 2 τ
    convert hp.const_mul ((1 / 2 : ℝ) * (K : ℝ) * ‖p‖ ^ 2) using 1; dsimp only [B']; ring
  have hbound : ∀ τ ∈ Set.Ico (0 : ℝ) 1, ‖φ' τ‖ ≤ B' τ := fun τ hτ ↦ by
    have hmem := add_smul_mem_convex hΩ hx hxp (Set.Ico_subset_Icc_self hτ)
    have hdist : ‖g (x + τ • p) - g x‖ ≤ (K : ℝ) * (τ * ‖p‖) := by
      simpa only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1] using
        hg_lip.dist_le_mul (x + τ • p) hmem x hx
    have hcs : ‖φ' τ‖ ≤ ‖g (x + τ • p) - g x‖ * ‖p‖ := by
      simpa only [φ', Real.norm_eq_abs] using abs_real_inner_le_norm (g (x + τ • p) - g x) p
    exact (hcs.trans (mul_le_mul_of_nonneg_right hdist (norm_nonneg p))).trans_eq
      (by dsimp only [B']; ring)
  simpa only [φ, B, one_smul, one_pow, mul_one, one_mul, Real.norm_eq_abs] using
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun τ hτ ↦ (hφ τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hφ τ (Set.Ico_subset_Icc_self hτ)).hasDerivWithinAt)
      (by simp [φ, B]) hB hbound (Set.right_mem_Icc.mpr zero_le_one)

/-- **Lipschitz-gradient descent lemma** in a real Hilbert space via `HasGradientAt`. -/
theorem abs_sub_sub_inner_le_half_lipschitzOnWith [CompleteSpace E]
    {Ω : Set E} {L : E → ℝ} {g : E → E} {K : ℝ≥0} {x p : E}
    (hΩ : Convex ℝ Ω) (hx : x ∈ Ω) (hxp : x + p ∈ Ω) (hg_lip : LipschitzOnWith K g Ω)
    (hL : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasGradientAt L (g (x + τ • p)) (x + τ • p)) :
    |L (x + p) - L x - ⟪g x, p⟫_ℝ| ≤ (1 / 2 : ℝ) * (K : ℝ) * ‖p‖ ^ 2 :=
  abs_sub_sub_inner_le_half_of_hasFDerivAt hΩ hx hxp hg_lip fun τ hτ ↦ (hL τ hτ).hasFDerivAt

/-- Global `LipschitzWith` specialization of the Lipschitz-gradient descent lemma. -/
theorem abs_sub_sub_inner_le_half_lipschitzWith [CompleteSpace E]
    {L : E → ℝ} {g : E → E} {K : ℝ≥0} (hg_lip : LipschitzWith K g)
    (hL : ∀ z : E, HasGradientAt L (g z) z) (x p : E) :
    |L (x + p) - L x - ⟪g x, p⟫_ℝ| ≤ (1 / 2 : ℝ) * (K : ℝ) * ‖p‖ ^ 2 :=
  abs_sub_sub_inner_le_half_lipschitzOnWith convex_univ (mem_univ x) (mem_univ (x + p))
    hg_lip.lipschitzOnWith fun τ _ ↦ hL (x + τ • p)

/-- Quadratic-model error bound under Lipschitz gradient (`HasFDerivAt` form). -/
theorem abs_sub_quadraticModel_le_half_add_opNorm_of_hasFDerivAt
    {Ω : Set E} {L : E → ℝ} {g : E → E} {K : ℝ≥0} (B : E →L[ℝ] E) {x p : E}
    (hΩ : Convex ℝ Ω) (hx : x ∈ Ω) (hxp : x + p ∈ Ω) (hg_lip : LipschitzOnWith K g Ω)
    (hL : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt L (innerSL ℝ (g (x + τ • p))) (x + τ • p)) :
    |L (x + p) - (L x - trustRegionPred (g x) B p)| ≤
      (1 / 2 : ℝ) * ((K : ℝ) + ‖B‖) * ‖p‖ ^ 2 := by
  have h1 := abs_sub_sub_inner_le_half_of_hasFDerivAt hΩ hx hxp hg_lip hL
  have h2 : |(1 / 2 : ℝ) * ⟪p, B p⟫_ℝ| ≤ (1 / 2 : ℝ) * ‖B‖ * ‖p‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hcs : |⟪p, B p⟫_ℝ| ≤ ‖B‖ * ‖p‖ ^ 2 := (abs_real_inner_le_norm p (B p)).trans
      ((mul_le_mul_of_nonneg_left (B.le_opNorm p) (norm_nonneg p)).trans_eq (by ring))
    linarith
  rw [show L (x + p) - (L x - trustRegionPred (g x) B p) =
      (L (x + p) - L x - ⟪g x, p⟫_ℝ) - (1 / 2 : ℝ) * ⟪p, B p⟫_ℝ by
    rw [trustRegionPred_apply]; ring]
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Quadratic-model error bound under Lipschitz gradient (`HasGradientAt` form). -/
theorem abs_sub_quadraticModel_le_half_add_opNorm_of_lipschitzOnWith [CompleteSpace E]
    {Ω : Set E} {L : E → ℝ} {g : E → E} {K : ℝ≥0} (B : E →L[ℝ] E) {x p : E}
    (hΩ : Convex ℝ Ω) (hx : x ∈ Ω) (hxp : x + p ∈ Ω) (hg_lip : LipschitzOnWith K g Ω)
    (hL : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasGradientAt L (g (x + τ • p)) (x + τ • p)) :
    |L (x + p) - (L x - trustRegionPred (g x) B p)| ≤
      (1 / 2 : ℝ) * ((K : ℝ) + ‖B‖) * ‖p‖ ^ 2 :=
  abs_sub_quadraticModel_le_half_add_opNorm_of_hasFDerivAt B hΩ hx hxp hg_lip fun τ hτ ↦
    (hL τ hτ).hasFDerivAt

end DescentLemma

section TrustRegionSequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A sequence `(x, s, Δ)` with model operators `B` satisfies the Cauchy-decrease trust-region
update rules (Nocedal & Wright Alg. 4.1) for objective `L`, gradient `g`, constants
`c₁, c₂, β > 0`, acceptance threshold `0 ≤ η < η₂ < 1`, and shrink factors `0 < γ₁ ≤ γ₂ < 1`. -/
def IsTrustRegionSequence (L : E → ℝ) (g : E → E) (B : ℕ → (E →L[ℝ] E))
    (x s : ℕ → E) (Δ : ℕ → ℝ) (c₁ c₂ η η₂ γ₁ γ₂ β : ℝ) : Prop :=
  0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ η ∧ η < η₂ ∧ η₂ < 1 ∧ 0 < γ₁ ∧ γ₁ ≤ γ₂ ∧ γ₂ < 1 ∧ 0 < β ∧ 0 < Δ 0 ∧
  (∀ k : ℕ, ‖B k‖ ≤ β) ∧ (∀ k : ℕ, ‖s k‖ ≤ c₂ * Δ k) ∧
  (∀ k : ℕ, c₁ * ‖g (x k)‖ * min (Δ k) (‖g (x k)‖ / β) ≤ trustRegionPred (g (x k)) (B k) (s k)) ∧
  (∀ k : ℕ, (x (k + 1) = x k + s k ∧ 0 < trustRegionPred (g (x k)) (B k) (s k) ∧
      η * trustRegionPred (g (x k)) (B k) (s k) ≤ L (x k) - L (x k + s k)) ∨
    (x (k + 1) = x k ∧ (trustRegionPred (g (x k)) (B k) (s k) ≤ 0 ∨
      L (x k) - L (x k + s k) ≤ η * trustRegionPred (g (x k)) (B k) (s k)))) ∧
  (∀ k : ℕ, 0 < trustRegionPred (g (x k)) (B k) (s k) →
    L (x k) - L (x k + s k) < η₂ * trustRegionPred (g (x k)) (B k) (s k) →
    γ₁ * Δ k ≤ Δ (k + 1) ∧ Δ (k + 1) ≤ γ₂ * Δ k) ∧
  (∀ k : ℕ, 0 < trustRegionPred (g (x k)) (B k) (s k) →
    η₂ * trustRegionPred (g (x k)) (B k) (s k) ≤ L (x k) - L (x k + s k) → Δ k ≤ Δ (k + 1)) ∧
  (∀ k : ℕ, trustRegionPred (g (x k)) (B k) (s k) ≤ 0 → γ₁ * Δ k ≤ Δ (k + 1))

/-- Definitional equality unfolding `Optimization.IsTrustRegionSequence`. -/
lemma isTrustRegionSequence_def (L : E → ℝ) (g : E → E) (B : ℕ → (E →L[ℝ] E))
    (x s : ℕ → E) (Δ : ℕ → ℝ) (c₁ c₂ η η₂ γ₁ γ₂ β : ℝ) :
    IsTrustRegionSequence L g B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β =
      (0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ η ∧ η < η₂ ∧ η₂ < 1 ∧ 0 < γ₁ ∧ γ₁ ≤ γ₂ ∧ γ₂ < 1 ∧ 0 < β ∧ 0 < Δ 0 ∧
      (∀ k : ℕ, ‖B k‖ ≤ β) ∧ (∀ k : ℕ, ‖s k‖ ≤ c₂ * Δ k) ∧
      (∀ k : ℕ, c₁ * ‖g (x k)‖ * min (Δ k) (‖g (x k)‖ / β) ≤
        trustRegionPred (g (x k)) (B k) (s k)) ∧
      (∀ k : ℕ, (x (k + 1) = x k + s k ∧ 0 < trustRegionPred (g (x k)) (B k) (s k) ∧
          η * trustRegionPred (g (x k)) (B k) (s k) ≤ L (x k) - L (x k + s k)) ∨
        (x (k + 1) = x k ∧ (trustRegionPred (g (x k)) (B k) (s k) ≤ 0 ∨
          L (x k) - L (x k + s k) ≤ η * trustRegionPred (g (x k)) (B k) (s k)))) ∧
      (∀ k : ℕ, 0 < trustRegionPred (g (x k)) (B k) (s k) →
        L (x k) - L (x k + s k) < η₂ * trustRegionPred (g (x k)) (B k) (s k) →
        γ₁ * Δ k ≤ Δ (k + 1) ∧ Δ (k + 1) ≤ γ₂ * Δ k) ∧
      (∀ k : ℕ, 0 < trustRegionPred (g (x k)) (B k) (s k) →
        η₂ * trustRegionPred (g (x k)) (B k) (s k) ≤ L (x k) - L (x k + s k) → Δ k ≤ Δ (k + 1)) ∧
      (∀ k : ℕ, trustRegionPred (g (x k)) (B k) (s k) ≤ 0 → γ₁ * Δ k ≤ Δ (k + 1))) := (rfl)

/-- Simplification characterization of `Optimization.IsTrustRegionSequence`. -/
@[simp, grind =]
lemma isTrustRegionSequence_iff {L : E → ℝ} {g : E → E} {B : ℕ → (E →L[ℝ] E)}
    {x s : ℕ → E} {Δ : ℕ → ℝ} {c₁ c₂ η η₂ γ₁ γ₂ β : ℝ} :
    IsTrustRegionSequence L g B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β ↔
      0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ η ∧ η < η₂ ∧ η₂ < 1 ∧ 0 < γ₁ ∧ γ₁ ≤ γ₂ ∧ γ₂ < 1 ∧ 0 < β ∧ 0 < Δ 0 ∧
      (∀ k : ℕ, ‖B k‖ ≤ β) ∧ (∀ k : ℕ, ‖s k‖ ≤ c₂ * Δ k) ∧
      (∀ k : ℕ, c₁ * ‖g (x k)‖ * min (Δ k) (‖g (x k)‖ / β) ≤
        trustRegionPred (g (x k)) (B k) (s k)) ∧
      (∀ k : ℕ, (x (k + 1) = x k + s k ∧ 0 < trustRegionPred (g (x k)) (B k) (s k) ∧
          η * trustRegionPred (g (x k)) (B k) (s k) ≤ L (x k) - L (x k + s k)) ∨
        (x (k + 1) = x k ∧ (trustRegionPred (g (x k)) (B k) (s k) ≤ 0 ∨
          L (x k) - L (x k + s k) ≤ η * trustRegionPred (g (x k)) (B k) (s k)))) ∧
      (∀ k : ℕ, 0 < trustRegionPred (g (x k)) (B k) (s k) →
        L (x k) - L (x k + s k) < η₂ * trustRegionPred (g (x k)) (B k) (s k) →
        γ₁ * Δ k ≤ Δ (k + 1) ∧ Δ (k + 1) ≤ γ₂ * Δ k) ∧
      (∀ k : ℕ, 0 < trustRegionPred (g (x k)) (B k) (s k) →
        η₂ * trustRegionPred (g (x k)) (B k) (s k) ≤ L (x k) - L (x k + s k) → Δ k ≤ Δ (k + 1)) ∧
      (∀ k : ℕ, trustRegionPred (g (x k)) (B k) (s k) ≤ 0 → γ₁ * Δ k ≤ Δ (k + 1)) := (Iff.rfl)

section Projections
variable {L : E → ℝ} {g : E → E} {B : ℕ → (E →L[ℝ] E)}
  {x s : ℕ → E} {Δ : ℕ → ℝ} {c₁ c₂ η η₂ γ₁ γ₂ β : ℝ}

/-- Cauchy-decrease constant `c₁` is positive. -/
lemma IsTrustRegionSequence.c₁_pos (h : IsTrustRegionSequence L g B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β) :
    0 < c₁ := h.1

/-- Step-radius multiplier `c₂` is positive. -/
lemma IsTrustRegionSequence.c₂_pos (h : IsTrustRegionSequence L g B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β) :
    0 < c₂ := h.2.1

/-- Model-curvature bound `β` is positive. -/
lemma IsTrustRegionSequence.β_pos (h : IsTrustRegionSequence L g B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β) :
    0 < β := h.2.2.2.2.2.2.2.2.1

/-- Initial trust-region radius `Δ 0` is positive. -/
lemma IsTrustRegionSequence.Δ_zero_pos (h : IsTrustRegionSequence L g B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β) :
    0 < Δ 0 := h.2.2.2.2.2.2.2.2.2.1

/-- Uniform operator-norm bound `‖B k‖ ≤ β`. -/
lemma IsTrustRegionSequence.opNorm_le (h : IsTrustRegionSequence L g B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β)
    (k : ℕ) : ‖B k‖ ≤ β := h.2.2.2.2.2.2.2.2.2.2.1 k

/-- Step-norm bound `‖s k‖ ≤ c₂ * Δ k`. -/
lemma IsTrustRegionSequence.step_norm_le (h : IsTrustRegionSequence L g B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β)
    (k : ℕ) : ‖s k‖ ≤ c₂ * Δ k := h.2.2.2.2.2.2.2.2.2.2.2.1 k

/-- Per-step Cauchy-decrease lower bound on predicted reduction. -/
lemma IsTrustRegionSequence.cauchy_decrease
    (h : IsTrustRegionSequence L g B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β) (k : ℕ) :
    c₁ * ‖g (x k)‖ * min (Δ k) (‖g (x k)‖ / β) ≤ trustRegionPred (g (x k)) (B k) (s k) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1 k

/-- All trust-region radii along an `IsTrustRegionSequence` remain strictly positive. -/
theorem IsTrustRegionSequence.radius_pos
    (hTR : IsTrustRegionSequence L g B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β) (k : ℕ) : 0 < Δ k := by
  rcases hTR with ⟨_, _, _, _, _, hγ₁, _, _, _, hΔ₀, _, _, _, _, hshr, hkeep, hnonpos⟩
  induction k with
  | zero => exact hΔ₀
  | succ k ih =>
    rcases le_or_gt (trustRegionPred (g (x k)) (B k) (s k)) 0 with hp0 | hp_pos
    · exact lt_of_lt_of_le (mul_pos hγ₁ ih) (hnonpos k hp0)
    · rcases lt_or_ge (L (x k) - L (x k + s k))
          (η₂ * trustRegionPred (g (x k)) (B k) (s k)) with hlt | hge
      · exact lt_of_lt_of_le (mul_pos hγ₁ ih) (hshr k hp_pos hlt).1
      · exact lt_of_lt_of_le ih (hkeep k hp_pos hge)

/-- Objective values along an `IsTrustRegionSequence` are monotonically nonincreasing. -/
theorem IsTrustRegionSequence.antitone_eval
    (hTR : IsTrustRegionSequence L g B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β) :
    Antitone (fun k ↦ L (x k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases hTR with ⟨_, _, hη, _, _, _, _, _, _, _, _, _, _, hupd, _, _, _⟩
  rcases hupd k with ⟨hx1, hp, hare⟩ | ⟨hx1, _⟩
  · rw [hx1]; have := mul_nonneg hη hp.le; linarith
  · rw [hx1]

/-- Every iterate of an `IsTrustRegionSequence` stays in the initial sublevel set. -/
theorem IsTrustRegionSequence.eval_le_eval_zero
    (hTR : IsTrustRegionSequence L g B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β) (k : ℕ) :
    L (x k) ≤ L (x 0) := hTR.antitone_eval (Nat.zero_le k)

end Projections

/-- Constructor building `Optimization.IsTrustRegionSequence` from per-step
`Optimization.IsCauchyDecrease` and standard `Optimization.trustRegionRatio` update rules. -/
theorem isTrustRegionSequence_of_isCauchyDecrease_of_ratio
    {L : E → ℝ} {g : E → E} {B : ℕ → (E →L[ℝ] E)}
    {x s : ℕ → E} {Δ : ℕ → ℝ} {η η₂ γ₁ γ₂ β : ℝ}
    (hη : 0 ≤ η) (hη₂ : η < η₂) (hη₂_lt : η₂ < 1)
    (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ₂ : γ₂ < 1) (hβ : 0 < β) (hΔ₀ : 0 < Δ 0)
    (hB : ∀ k : ℕ, ‖B k‖ ≤ β) (hCD : ∀ k : ℕ, IsCauchyDecrease (B k) (g (x k)) (Δ k) (s k))
    (hx_acc : ∀ k : ℕ, η < trustRegionRatio L (g (x k)) (B k) (x k) (s k) →
      x (k + 1) = x k + s k)
    (hx_rej : ∀ k : ℕ, trustRegionRatio L (g (x k)) (B k) (x k) (s k) ≤ η →
      x (k + 1) = x k)
    (hΔ_shr : ∀ k : ℕ, trustRegionRatio L (g (x k)) (B k) (x k) (s k) < η₂ →
      γ₁ * Δ k ≤ Δ (k + 1) ∧ Δ (k + 1) ≤ γ₂ * Δ k)
    (hΔ_keep : ∀ k : ℕ, η₂ ≤ trustRegionRatio L (g (x k)) (B k) (x k) (s k) →
      Δ k ≤ Δ (k + 1)) :
    IsTrustRegionSequence L g B x s Δ (1 / 2) 1 η η₂ γ₁ γ₂ β := by
  refine ⟨by norm_num, zero_lt_one, hη, hη₂, hη₂_lt, hγ₁, hγ₁₂, hγ₂, hβ, hΔ₀, hB,
    fun k ↦ by simpa only [one_mul] using (hCD k).norm_le,
    fun k ↦ half_norm_mul_min_le_trustRegionPred_of_isCauchyDecrease
      (hCD k).nonneg hβ (hB k) (hCD k), fun k ↦ ?_,
    fun k hp ha ↦ hΔ_shr k ((trustRegionRatio_lt_iff hp).mpr ha),
    fun k hp ha ↦ hΔ_keep k ((le_trustRegionRatio_iff hp).mpr ha), fun k hp0 ↦ ?_⟩
  · rcases le_or_gt (trustRegionPred (g (x k)) (B k) (s k)) 0 with hp0 | hp_pos
    · have hpz : trustRegionPred (g (x k)) (B k) (s k) = 0 :=
        le_antisymm hp0 (neg_nonneg.mpr (hCD k).nonpos)
      exact Or.inr ⟨hx_rej k (by rw [trustRegionRatio_def, hpz, div_zero]; exact hη), Or.inl hp0⟩
    · rcases lt_or_ge (trustRegionRatio L (g (x k)) (B k) (x k) (s k)) η with hlt | hge
      · exact Or.inr ⟨hx_rej k hlt.le, Or.inr ((trustRegionRatio_lt_iff hp_pos).mp hlt).le⟩
      · rcases eq_or_lt_of_le hge with heq | hgt
        · exact Or.inr ⟨hx_rej k heq.symm.le,
            Or.inr ((div_eq_iff hp_pos.ne').mp
              (by simpa [trustRegionRatio_def] using heq.symm)).le⟩
        · exact Or.inl ⟨hx_acc k hgt, hp_pos, (le_trustRegionRatio_iff hp_pos).mp hge⟩
  · have hpz : trustRegionPred (g (x k)) (B k) (s k) = 0 :=
      le_antisymm hp0 (neg_nonneg.mpr (hCD k).nonpos)
    exact (hΔ_shr k (by rw [trustRegionRatio_def, hpz, div_zero]; linarith)).1

end TrustRegionSequence

section NormedOnly

variable {E : Type*} [NormedAddCommGroup E]

private lemma liminf_eq_zero_of_frequently_norm_lt {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hfreq : ∀ ε > 0, ∃ᶠ k in atTop, u k < ε) : Filter.liminf u atTop = 0 := by
  have hbd : atTop.IsBoundedUnder (· ≥ ·) u :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall hu)⟩
  have hcob : atTop.IsCoboundedUnder (· ≥ ·) u := ⟨1, fun a ha ↦ by
    obtain ⟨k, hak, hk1⟩ :=
      ((Filter.eventually_map.mp ha).and_frequently (hfreq 1 one_pos)).exists
    exact le_trans hak hk1.le⟩
  refine le_antisymm ?_ (le_liminf_of_le hcob (Eventually.of_forall hu))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]; exact liminf_le_of_frequently_le ((hfreq ε hε).mono fun _ h ↦ h.le) hbd

private lemma continuous_of_local_lipschitzOnWith {f : E → E} (x₀ : E)
    (hloc : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.closedBall x₀ R)) : Continuous f :=
  continuous_iff_continuousAt.mpr fun z ↦ by
    obtain ⟨K₁, hK₁⟩ := hloc (dist z x₀ + 1)
    have hball : Metric.closedBall x₀ (dist z x₀ + 1) ∈ 𝓝 z :=
      Metric.closedBall_mem_nhds_of_mem (by rw [Metric.mem_ball]; linarith)
    exact (hK₁.continuousOn.continuousWithinAt (mem_of_mem_nhds hball)).continuousAt hball

/-- **Excursion convergence theorem** (Nocedal & Wright Thm. 4.6 core): if `0 < η`, `g` is
uniformly continuous on `S`, iterates stay in `S` with monotone bounded-below objective, accepted
steps achieve sufficient Cauchy decrease with `‖x (k + 1) - x k‖ ≤ c₂ * Δ k`, and arbitrarily
small gradients occur infinitely often, then `‖g (x k)‖ → 0`. -/
theorem tendsto_norm_grad_zero_of_frequently_lt
    {S : Set E} {L : E → ℝ} {g : E → E} {x : ℕ → E} {Δ : ℕ → ℝ} {c₁ c₂ η β : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hη : 0 < η) (hβ : 0 < β)
    (hx_mem : ∀ k : ℕ, x k ∈ S) (hg_uc : UniformContinuousOn g S)
    (hmono : Antitone (fun k ↦ L (x k))) (hbdd : BddBelow (Set.range (fun k ↦ L (x k))))
    (hstep : ∀ k : ℕ, x (k + 1) = x k ∨
      (‖x (k + 1) - x k‖ ≤ c₂ * Δ k ∧
        η * (c₁ * ‖g (x k)‖ * min (Δ k) (‖g (x k)‖ / β)) ≤ L (x k) - L (x (k + 1))))
    (hfreq : ∀ ε > 0, ∃ᶠ k in atTop, ‖g (x k)‖ < ε) :
    Tendsto (fun k ↦ ‖g (x k)‖) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]; intro ε hε
  let r : ℝ := ε / 2; have hr : 0 < r := half_pos hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hg_uc r hr
  let κ : ℝ := min (η * c₁ * r * (r / β)) (η * c₁ * r * δ / c₂)
  have hκ : 0 < κ := lt_min (mul_pos (mul_pos (mul_pos hη hc₁) hr) (div_pos hr hβ))
    (div_pos (mul_pos (mul_pos (mul_pos hη hc₁) hr) hδ) hc₂)
  let Linf : ℝ := ⨅ i, L (x i)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop_ciInf hmono hbdd)
    (Iio_mem_nhds (lt_add_of_pos_right Linf hκ)))
  refine eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]; by_contra hnot
  have hgm : 2 * r ≤ ‖g (x m)‖ := by dsimp only [r]; linarith
  have hex : ∃ d : ℕ, 0 < d ∧ ‖g (x (m + d))‖ < r := by
    obtain ⟨l, hml, hgl⟩ := (Filter.frequently_atTop.mp (hfreq r hr)) (m + 1)
    exact ⟨l - m, by omega, by rwa [Nat.add_sub_cancel' (by omega : m ≤ l)]⟩
  let d : ℕ := Nat.find hex; have hgd : ‖g (x (m + d))‖ < r := (Nat.find_spec hex).2
  have hmin_ge : ∀ j : ℕ, j < d → r ≤ ‖g (x (m + j))‖ := fun j hj ↦ by
    rcases eq_or_ne j 0 with rfl | hj0
    · simpa [Nat.add_zero] using (by linarith : r ≤ 2 * r).trans hgm
    · by_contra hlt; exact Nat.find_min hex hj ⟨Nat.pos_of_ne_zero hj0, not_le.mp hlt⟩
  have hLdiff : L (x m) - L (x (m + d)) < κ := by
    have h1 : L (x m) < Linf + κ := hN m hm; have h2 := ciInf_le hbdd (m + d); linarith
  by_cases hbig : ∃ j ∈ Finset.range d, x (m + j + 1) ≠ x (m + j) ∧ r / β ≤ Δ (m + j)
  · obtain ⟨j, hj_mem, hj_ne, hj_Δ⟩ := hbig
    rcases hstep (m + j) with heq | ⟨_, hdec⟩
    · exact absurd heq hj_ne
    · have hgj := hmin_ge j (Finset.mem_range.mp hj_mem)
      have hstep_lb : η * (c₁ * r * (r / β)) ≤
          η * (c₁ * ‖g (x (m + j))‖ * min (Δ (m + j)) (‖g (x (m + j))‖ / β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hgj hc₁.le)
          (le_min hj_Δ (div_le_div_of_nonneg_right hgj hβ.le))
          (div_nonneg hr.le hβ.le) (mul_nonneg hc₁.le (norm_nonneg _))) hη.le
      have hκ_le : κ ≤ η * c₁ * r * (r / β) := min_le_left _ _
      have ha1 := hmono (Nat.le_add_right m j)
      have ha2 := hmono (by have := Finset.mem_range.mp hj_mem; omega : m + j + 1 ≤ m + d)
      linarith
  · push Not at hbig
    have hgrad_dist : r ≤ ‖g (x m) - g (x (m + d))‖ := by
      linarith [norm_le_norm_sub_add (g (x m)) (g (x (m + d)))]
    have hx_dist : δ ≤ ‖x (m + d) - x m‖ := by
      by_contra hlt
      have hgd_lt := huc (x m) (hx_mem m) (x (m + d)) (hx_mem (m + d))
        (by simpa [dist_eq_norm, norm_sub_rev] using not_le.mp hlt)
      rw [dist_eq_norm] at hgd_lt; linarith
    have hterm : ∀ j ∈ Finset.range d, (η * c₁ * r / c₂) * ‖x (m + (j + 1)) - x (m + j)‖ ≤
        L (x (m + j)) - L (x (m + (j + 1))) := fun j hj_mem ↦ by
      rw [show m + (j + 1) = m + j + 1 by omega]
      rcases hstep (m + j) with heq | ⟨hs_bd, hdec⟩
      · rw [heq, sub_self, norm_zero, mul_zero]; exact sub_nonneg.mpr (hmono (by omega))
      · have hΔj_nn : 0 ≤ Δ (m + j) :=
          nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hs_bd) hc₂
        by_cases hne : x (m + j + 1) = x (m + j)
        · rw [hne, sub_self, norm_zero, mul_zero]; exact sub_nonneg.mpr (hmono (by omega))
        · have hgj := hmin_ge j (Finset.mem_range.mp hj_mem)
          rw [min_eq_left ((hbig j hj_mem hne).le.trans
            (div_le_div_of_nonneg_right hgj hβ.le))] at hdec
          have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgj hc₁.le) hΔj_nn) hη.le
          have h1 : (η * c₁ * r) * Δ (m + j) ≤ L (x (m + j)) - L (x (m + j + 1)) := by
            nlinarith [hmul, hdec]
          have h2 : (η * c₁ * r / c₂) * ‖x (m + j + 1) - x (m + j)‖ ≤ (η * c₁ * r) * Δ (m + j) :=
            (mul_le_mul_of_nonneg_left hs_bd
              (div_nonneg (mul_nonneg (mul_nonneg hη.le hc₁.le) hr.le) hc₂.le)).trans_eq
              (by field_simp [hc₂.ne'])
          exact h2.trans h1
    have hsum := Finset.sum_le_sum hterm
    have hrhs_tel : ∑ j ∈ Finset.range d, (L (x (m + j)) - L (x (m + (j + 1)))) =
        L (x m) - L (x (m + d)) := by
      have ht := Finset.sum_range_sub (fun j ↦ -L (x (m + j))) d
      simp only [Nat.add_zero, sub_neg_eq_add] at ht
      simpa only [sub_eq_add_neg, add_comm] using ht
    have hlhs_tel : ‖x (m + d) - x m‖ ≤ ∑ j ∈ Finset.range d, ‖x (m + (j + 1)) - x (m + j)‖ := by
      have ht : ∑ j ∈ Finset.range d, (x (m + (j + 1)) - x (m + j)) = x (m + d) - x m := by
        simpa [Nat.add_zero] using Finset.sum_range_sub (fun j ↦ x (m + j)) d
      rw [← ht]; exact norm_sum_le _ _
    have hcoeff : 0 ≤ η * c₁ * r / c₂ :=
      div_nonneg (mul_nonneg (mul_nonneg hη.le hc₁.le) hr.le) hc₂.le
    rw [← Finset.mul_sum, hrhs_tel] at hsum
    have hlow : κ ≤ (η * c₁ * r / c₂) * ‖x (m + d) - x m‖ := (min_le_right _ _).trans
      ((by ring : η * c₁ * r * δ / c₂ = (η * c₁ * r / c₂) * δ).symm ▸
        mul_le_mul_of_nonneg_left hx_dist hcoeff)
    have hlow2 := mul_le_mul_of_nonneg_left hlhs_tel hcoeff; linarith

/-- Guarded `Filter.liminf = 0` version of `Optimization.tendsto_norm_grad_zero_of_frequently_lt`
(guarded by `IsCoboundedUnder (· ≥ ·)` against `ℝ`'s `sSup univ = 0` totalization). -/
theorem tendsto_norm_grad_zero_of_liminf_zero
    {S : Set E} {L : E → ℝ} {g : E → E} {x : ℕ → E} {Δ : ℕ → ℝ} {c₁ c₂ η β : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hη : 0 < η) (hβ : 0 < β)
    (hx_mem : ∀ k : ℕ, x k ∈ S) (hg_uc : UniformContinuousOn g S)
    (hmono : Antitone (fun k ↦ L (x k))) (hbdd : BddBelow (Set.range (fun k ↦ L (x k))))
    (hstep : ∀ k : ℕ, x (k + 1) = x k ∨
      (‖x (k + 1) - x k‖ ≤ c₂ * Δ k ∧
        η * (c₁ * ‖g (x k)‖ * min (Δ k) (‖g (x k)‖ / β)) ≤ L (x k) - L (x (k + 1))))
    (hcob : atTop.IsCoboundedUnder (· ≥ ·) (fun k ↦ ‖g (x k)‖))
    (hlim : Filter.liminf (fun k ↦ ‖g (x k)‖) atTop = 0) :
    Tendsto (fun k ↦ ‖g (x k)‖) atTop (𝓝 0) :=
  tendsto_norm_grad_zero_of_frequently_lt hc₁ hc₂ hη hβ hx_mem hg_uc hmono hbdd hstep
    fun ε hε ↦ frequently_lt_of_liminf_lt hcob (by rw [hlim]; exact hε)

/-- Every cluster point in a closed set `Ω` of a sequence with `‖g (x k)‖ → 0` and continuous `g`
on `Ω` is stationary (`g xStar = 0`). -/
theorem eq_zero_of_mem_clusterSet_of_tendsto_norm_zero
    {Ω : Set E} {g : E → E} {x : ℕ → E} {xStar : E}
    (hΩ : IsClosed Ω) (hx_mem : ∀ᶠ k in atTop, x k ∈ Ω)
    (hg_cont : ContinuousOn g Ω) (hlim : Tendsto (fun k ↦ ‖g (x k)‖) atTop (𝓝 0))
    (hxStar : xStar ∈ clusterSet x) :
    xStar ∈ Ω ∧ g xStar = 0 := by
  have hxStar_mem : xStar ∈ Ω := hΩ.mem_of_mapClusterPt hxStar hx_mem
  let l : Filter ℕ := atTop ⊓ Filter.comap x (𝓝 xStar)
  have hl_ne : l.NeBot := (Filter.map_neBot_iff x).mp (by
    change (Filter.map x (atTop ⊓ Filter.comap x (𝓝 xStar))).NeBot
    rw [inf_comm, Filter.push_pull']; exact hxStar)
  have hl_g := (hg_cont xStar hxStar_mem).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x
      (Filter.tendsto_comap.mono_left inf_le_right) (hx_mem.filter_mono inf_le_left))
  have hl_0 := (tendsto_zero_iff_norm_tendsto_zero.mpr hlim).mono_left (inf_le_left : l ≤ atTop)
  exact ⟨hxStar_mem, tendsto_nhds_unique hl_g hl_0⟩

private lemma frequently_norm_grad_lt_of_not_summable_radius
    {L : E → ℝ} {g : E → E} {x : ℕ → E} {Δ : ℕ → ℝ} {c₁ β : ℝ}
    (hc₁ : 0 < c₁) (hβ : 0 < β) (hΔ : ∀ k : ℕ, 0 ≤ Δ k) (hnsum : ¬ Summable Δ)
    (hdec : ∀ k : ℕ, c₁ * ‖g (x k)‖ * min (Δ k) (‖g (x k)‖ / β) ≤ L (x k) - L (x (k + 1)))
    (hbdd : BddBelow (Set.range (fun k ↦ L (x k)))) :
    ∀ ε > 0, ∃ᶠ k in atTop, ‖g (x k)‖ < ε := by
  have hmono : Antitone (fun k ↦ L (x k)) := antitone_nat_of_succ_le fun k ↦ by
    have hnn := mul_nonneg (mul_nonneg hc₁.le (norm_nonneg (g (x k))))
      (le_min (hΔ k) (div_nonneg (norm_nonneg (g (x k))) hβ.le))
    linarith [hdec k]
  intro ε hε; by_contra hnot
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (Filter.not_frequently.mp hnot)
  have hge : ∀ k : ℕ, K₀ ≤ k → ε ≤ ‖g (x k)‖ := fun k hk ↦ not_lt.mp (hK₀ k hk)
  have hdiff_tend : Tendsto (fun k ↦ L (x k) - L (x (k + 1))) atTop (𝓝 0) := by
    have hlim := tendsto_atTop_ciInf hmono hbdd
    simpa using hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    (hdiff_tend (Iio_mem_nhds (mul_pos (mul_pos hc₁ hε) (div_pos hε hβ))))
  let M : ℕ := max K₀ K₁
  have hΔ_lt : ∀ k : ℕ, M ≤ k → Δ k < ε / β := fun k hk ↦ by
    by_contra hΔge
    have hmin : ε / β ≤ min (Δ k) (‖g (x k)‖ / β) := le_min (not_lt.mp hΔge)
      (div_le_div_of_nonneg_right (hge k ((le_max_left _ _).trans hk)) hβ.le)
    have h1 : c₁ * ε * (ε / β) ≤ c₁ * ‖g (x k)‖ * min (Δ k) (‖g (x k)‖ / β) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hge k ((le_max_left _ _).trans hk)) hc₁.le)
        hmin (div_nonneg hε.le hβ.le) (mul_nonneg hc₁.le (norm_nonneg _))
    have h2 := h1.trans (hdec k)
    have h3 : L (x k) - L (x (k + 1)) < c₁ * ε * (ε / β) := hK₁ k ((le_max_right _ _).trans hk)
    linarith
  obtain ⟨Lmin, hLmin⟩ := hbdd
  have hsum_bd : ∀ N : ℕ, ∑ j ∈ Finset.range N, Δ (M + j) ≤ (L (x M) - Lmin) / (c₁ * ε) :=
    fun N ↦ by
      have hsum : ∑ j ∈ Finset.range N, (c₁ * ε) * Δ (M + j) ≤
          ∑ j ∈ Finset.range N, (L (x (M + j)) - L (x (M + (j + 1)))) :=
        Finset.sum_le_sum fun j _ ↦ by
          have hMj : M ≤ M + j := Nat.le_add_right M j
          have hmin_eq : min (Δ (M + j)) (‖g (x (M + j))‖ / β) = Δ (M + j) :=
            min_eq_left ((hΔ_lt (M + j) hMj).le.trans
              (div_le_div_of_nonneg_right (hge (M + j) ((le_max_left _ _).trans hMj)) hβ.le))
          have hmul := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hge (M + j) ((le_max_left _ _).trans hMj)) hc₁.le)
            (hΔ (M + j))
          have hd := hdec (M + j); rw [hmin_eq] at hd
          rw [show M + (j + 1) = M + j + 1 by omega]; exact hmul.trans hd
      have htel : ∑ j ∈ Finset.range N, (L (x (M + j)) - L (x (M + (j + 1)))) =
          L (x M) - L (x (M + N)) := by
        have ht := Finset.sum_range_sub (fun j ↦ -L (x (M + j))) N
        simp only [Nat.add_zero, sub_neg_eq_add] at ht
        simpa only [sub_eq_add_neg, add_comm] using ht
      rw [← Finset.mul_sum, htel] at hsum
      have hLx : Lmin ≤ L (x (M + N)) := hLmin ⟨M + N, rfl⟩
      exact (le_div_iff₀' (mul_pos hc₁ hε)).mpr (by linarith)
  exact hnsum ((summable_nat_add_iff M).mp
    (by simpa [add_comm] using summable_of_sum_range_le (fun j ↦ hΔ (M + j)) hsum_bd))

/-- **Conditional non-summable radius convergence (`liminf = 0`)**: when `¬ Summable Δ` and every
step achieves sufficient Cauchy decrease `c₁ * ‖g (x k)‖ * min (Δ k) (‖g (x k)‖ / β)` with
bounded-below objective, `Filter.liminf (fun k ↦ ‖g (x k)‖) atTop = 0`. -/
theorem liminf_norm_grad_eq_zero_of_not_summable_radius
    {L : E → ℝ} {g : E → E} {x : ℕ → E} {Δ : ℕ → ℝ} {c₁ β : ℝ}
    (hc₁ : 0 < c₁) (hβ : 0 < β) (hΔ : ∀ k : ℕ, 0 ≤ Δ k) (hnsum : ¬ Summable Δ)
    (hdec : ∀ k : ℕ, c₁ * ‖g (x k)‖ * min (Δ k) (‖g (x k)‖ / β) ≤ L (x k) - L (x (k + 1)))
    (hbdd : BddBelow (Set.range (fun k ↦ L (x k)))) :
    Filter.liminf (fun k ↦ ‖g (x k)‖) atTop = 0 :=
  liminf_eq_zero_of_frequently_norm_lt (fun _ ↦ norm_nonneg _)
    (frequently_norm_grad_lt_of_not_summable_radius hc₁ hβ hΔ hnsum hdec hbdd)

/-- **Conditional non-summable radius convergence (`Tendsto 0`)**: adding
`‖x (k + 1) - x k‖ ≤ c₂ * Δ k` and `UniformContinuousOn g S` yields `‖g (x k)‖ → 0`. -/
theorem tendsto_norm_grad_zero_of_not_summable_radius
    {S : Set E} {L : E → ℝ} {g : E → E} {x : ℕ → E} {Δ : ℕ → ℝ} {c₁ c₂ β : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hβ : 0 < β) (hΔ : ∀ k : ℕ, 0 ≤ Δ k) (hnsum : ¬ Summable Δ)
    (hx_mem : ∀ k : ℕ, x k ∈ S) (hg_uc : UniformContinuousOn g S)
    (hs : ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤ c₂ * Δ k)
    (hdec : ∀ k : ℕ, c₁ * ‖g (x k)‖ * min (Δ k) (‖g (x k)‖ / β) ≤ L (x k) - L (x (k + 1)))
    (hbdd : BddBelow (Set.range (fun k ↦ L (x k)))) :
    Tendsto (fun k ↦ ‖g (x k)‖) atTop (𝓝 0) := by
  have hmono : Antitone (fun k ↦ L (x k)) := antitone_nat_of_succ_le fun k ↦ by
    have hnn := mul_nonneg (mul_nonneg hc₁.le (norm_nonneg (g (x k))))
      (le_min (hΔ k) (div_nonneg (norm_nonneg (g (x k))) hβ.le))
    linarith [hdec k]
  exact tendsto_norm_grad_zero_of_frequently_lt hc₁ hc₂ one_pos hβ hx_mem hg_uc hmono hbdd
    (fun k ↦ Or.inr ⟨hs k, by simpa only [one_mul] using hdec k⟩)
    (frequently_norm_grad_lt_of_not_summable_radius hc₁ hβ hΔ hnsum hdec hbdd)

end NormedOnly

section GlobalConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma radius_lower_bound_of_grad_ge
    {Ω : Set E} {L : E → ℝ} {g : E → E} {B : ℕ → (E →L[ℝ] E)}
    {x s : ℕ → E} {Δ : ℕ → ℝ} {c₁ c₂ η η₂ γ₁ γ₂ β ε : ℝ} {K : ℝ≥0} {K₀ : ℕ}
    (hTR : IsTrustRegionSequence L g B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β)
    (hΩ : Convex ℝ Ω) (hx_mem : ∀ k : ℕ, x k ∈ Ω) (hxs_mem : ∀ k : ℕ, x k + s k ∈ Ω)
    (hg_lip : LipschitzOnWith K g Ω) (hL : ∀ z ∈ Ω, HasFDerivAt L (innerSL ℝ (g z)) z)
    (hε : 0 < ε) (hge : ∀ k : ℕ, K₀ ≤ k → ε ≤ ‖g (x k)‖) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ (∀ k : ℕ, K₀ ≤ k → δ₀ ≤ Δ k) ∧
      ∀ k : ℕ, K₀ ≤ k → 0 < trustRegionPred (g (x k)) (B k) (s k) := by
  have hTR' := hTR
  rcases hTR with ⟨hc₁, hc₂, _, _, hη₂_lt, hγ₁, hγ₁₂, hγ₂, hβ, _, hB, hs, hCD, _, hshr, hkeep, _⟩
  let Merr : ℝ := (1 / 2 : ℝ) * ((K : ℝ) + β) * c₂ ^ 2
  have hMerr : 0 < Merr := by
    have := add_pos_of_nonneg_of_pos K.coe_nonneg hβ; positivity
  let Rmin : ℝ := min (ε / β) (c₁ * ε * (1 - η₂) / Merr)
  have hRmin : 0 < Rmin := lt_min (div_pos hε hβ)
    (div_pos (mul_pos (mul_pos hc₁ hε) (sub_pos.mpr hη₂_lt)) hMerr)
  have hpred_pos : ∀ k : ℕ, K₀ ≤ k → 0 < trustRegionPred (g (x k)) (B k) (s k) := fun k hk ↦
    lt_of_lt_of_le (mul_pos (mul_pos hc₁ (lt_of_lt_of_le hε (hge k hk)))
      (lt_min (hTR'.radius_pos k) (div_pos (lt_of_lt_of_le hε (hge k hk)) hβ))) (hCD k)
  have hgood : ∀ k : ℕ, K₀ ≤ k → Δ k ≤ Rmin →
      η₂ * trustRegionPred (g (x k)) (B k) (s k) ≤ L (x k) - L (x k + s k) := fun k hk hΔle ↦ by
    have hΔk := hTR'.radius_pos k; have hgk := hge k hk
    have hpred_ge : c₁ * ε * Δ k ≤ trustRegionPred (g (x k)) (B k) (s k) := by
      have hc := hCD k
      rw [min_eq_left
        (hΔle.trans ((min_le_left _ _).trans (div_le_div_of_nonneg_right hgk hβ.le)))] at hc
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgk hc₁.le) hΔk.le).trans hc
    have hmod := abs_sub_quadraticModel_le_half_add_opNorm_of_hasFDerivAt (B k) hΩ
      (hx_mem k) (hxs_mem k) hg_lip
      (fun τ hτ ↦ hL (x k + τ • s k) (add_smul_mem_convex hΩ (hx_mem k) (hxs_mem k) hτ))
    have hsq : ‖s k‖ ^ 2 ≤ (c₂ * Δ k) ^ 2 := by
      have hsk := hs k; nlinarith [norm_nonneg (s k), mul_nonneg hc₂.le hΔk.le]
    have herr : |L (x k + s k) - (L (x k) - trustRegionPred (g (x k)) (B k) (s k))| ≤
        Merr * (Δ k) ^ 2 :=
      hmod.trans ((mul_le_mul (by linarith [hB k] : (1 / 2 : ℝ) * ((K : ℝ) + ‖B k‖) ≤
        (1 / 2 : ℝ) * ((K : ℝ) + β)) hsq (sq_nonneg _) (by positivity)).trans_eq
        (by dsimp only [Merr]; ring))
    have hdiff : trustRegionPred (g (x k)) (B k) (s k) - (L (x k) - L (x k + s k)) ≤
        Merr * (Δ k) ^ 2 := by linarith [(abs_le.mp herr).2]
    have hMerr_Δ := (le_div_iff₀' hMerr).mp (hΔle.trans (min_le_right _ _))
    have hprod : Merr * (Δ k) ^ 2 ≤ (1 - η₂) * trustRegionPred (g (x k)) (B k) (s k) := by
      have h1 : Merr * (Δ k) ^ 2 ≤ (c₁ * ε * (1 - η₂)) * Δ k := by
        nlinarith [mul_le_mul_of_nonneg_right hMerr_Δ hΔk.le]
      have h2 := mul_le_mul_of_nonneg_left hpred_ge (sub_nonneg.mpr hη₂_lt.le)
      linarith
    linarith
  let δ₀ : ℝ := min (Δ K₀) (γ₁ * Rmin); have hγ₁_le_one : γ₁ ≤ 1 := hγ₁₂.trans hγ₂.le
  refine ⟨δ₀, lt_min (hTR'.radius_pos K₀) (mul_pos hγ₁ hRmin), fun k hk ↦ ?_, hpred_pos⟩
  induction k, hk using Nat.le_induction with
  | base => exact min_le_left _ _
  | succ k hk ih =>
    have hp := hpred_pos k hk
    by_cases hΔle : Δ k ≤ Rmin
    · exact ih.trans (hkeep k hp (hgood k hk hΔle))
    · have hRlt : Rmin < Δ k := lt_of_not_ge hΔle
      rcases lt_or_ge (L (x k) - L (x k + s k))
          (η₂ * trustRegionPred (g (x k)) (B k) (s k)) with hlt | hge_r
      · exact (min_le_right _ _).trans
          ((mul_le_mul_of_nonneg_left hRlt.le hγ₁.le).trans (hshr k hp hlt).1)
      · exact (min_le_right _ _).trans
          ((by nlinarith : γ₁ * Rmin ≤ Rmin).trans (hRlt.le.trans (hkeep k hp hge_r)))

/-- **Frequent small-gradient theorem** (key step of Nocedal & Wright Thm. 4.5): for any
`IsTrustRegionSequence` with Lipschitz gradient on convex `Ω` containing all iterates and trial
steps, and objective bounded below along iterates, `∀ ε > 0, ∃ᶠ k in atTop, ‖g (x k)‖ < ε`. -/
theorem frequently_norm_grad_lt_of_trustRegion_of_hasFDerivAt
    {Ω : Set E} {L : E → ℝ} {g : E → E} {B : ℕ → (E →L[ℝ] E)}
    {x s : ℕ → E} {Δ : ℕ → ℝ} {c₁ c₂ η η₂ γ₁ γ₂ β : ℝ} {K : ℝ≥0}
    (hTR : IsTrustRegionSequence L g B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β)
    (hΩ : Convex ℝ Ω) (hx_mem : ∀ k : ℕ, x k ∈ Ω) (hxs_mem : ∀ k : ℕ, x k + s k ∈ Ω)
    (hg_lip : LipschitzOnWith K g Ω) (hL : ∀ z ∈ Ω, HasFDerivAt L (innerSL ℝ (g z)) z)
    (hbdd : BddBelow (Set.range (fun k ↦ L (x k)))) :
    ∀ ε > 0, ∃ᶠ k in atTop, ‖g (x k)‖ < ε := by
  intro ε hε; by_contra hnot
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (Filter.not_frequently.mp hnot)
  have hge : ∀ k : ℕ, K₀ ≤ k → ε ≤ ‖g (x k)‖ := fun k hk ↦ not_lt.mp (hK₀ k hk)
  obtain ⟨δ₀, hδ₀, hlb, hpred⟩ :=
    radius_lower_bound_of_grad_ge hTR hΩ hx_mem hxs_mem hg_lip hL hε hge
  have hTR' := hTR
  rcases hTR with ⟨hc₁, _, hη, hη₂, _, hγ₁, hγ₁₂, hγ₂, hβ, _, _, _, hCD, hupd, hshr, _, _⟩
  have hγ₂_nn : 0 ≤ γ₂ := hγ₁.le.trans hγ₁₂
  have hfreq_good : ∃ᶠ k in atTop,
      K₀ ≤ k ∧ η₂ * trustRegionPred (g (x k)) (B k) (s k) ≤ L (x k) - L (x k + s k) := by
    by_contra hnone; obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (Filter.not_frequently.mp hnone)
    let M₁ : ℕ := max K₀ K₁
    have hdec : ∀ m : ℕ, Δ (M₁ + m) ≤ γ₂ ^ m * Δ M₁ := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hmK₀ := (le_max_left K₀ K₁).trans (Nat.le_add_right M₁ m)
        have hbad : L (x (M₁ + m)) - L (x (M₁ + m) + s (M₁ + m)) <
            η₂ * trustRegionPred (g (x (M₁ + m))) (B (M₁ + m)) (s (M₁ + m)) :=
          lt_of_not_ge fun h ↦ hK₁ (M₁ + m) ((le_max_right K₀ K₁).trans (Nat.le_add_right M₁ m))
            ⟨hmK₀, h⟩
        calc Δ (M₁ + (m + 1)) = Δ (M₁ + m + 1) := by ring_nf
          _ ≤ γ₂ * Δ (M₁ + m) := (hshr (M₁ + m) (hpred (M₁ + m) hmK₀) hbad).2
          _ ≤ γ₂ * (γ₂ ^ m * Δ M₁) := mul_le_mul_of_nonneg_left ih hγ₂_nn
          _ = γ₂ ^ (m + 1) * Δ M₁ := by rw [pow_succ]; ring
    obtain ⟨m, hm⟩ := eventually_atTop.mp
      ((by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₂_nn hγ₂).mul_const (Δ M₁) :
        Tendsto (fun m : ℕ ↦ γ₂ ^ m * Δ M₁) atTop (𝓝 0)) (Iio_mem_nhds hδ₀))
    have hm_le : γ₂ ^ m * Δ M₁ < δ₀ := hm m le_rfl
    have hlt := (hlb (M₁ + m) ((le_max_left K₀ K₁).trans (Nat.le_add_right M₁ m))).trans (hdec m)
    linarith
  have hdiff_tend : Tendsto (fun k ↦ L (x k) - L (x (k + 1))) atTop (𝓝 0) := by
    have hlim := tendsto_atTop_ciInf hTR'.antitone_eval hbdd
    simpa using hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  let d₀ : ℝ := η₂ * (c₁ * ε * min δ₀ (ε / β))
  have hd₀ := mul_pos (lt_of_le_of_lt hη hη₂)
    (mul_pos (mul_pos hc₁ hε) (lt_min hδ₀ (div_pos hε hβ)))
  obtain ⟨k, ⟨hk₀, hk_good⟩, hk_small⟩ :=
    (hfreq_good.and_eventually (hdiff_tend (Iio_mem_nhds hd₀))).exists
  have hk_lt : L (x k) - L (x (k + 1)) < d₀ := hk_small
  have hp_pos := hpred k hk₀
  have hx1 : x (k + 1) = x k + s k := by
    rcases hupd k with ⟨h, _, _⟩ | ⟨_, hbad⟩
    · exact h
    · exfalso; rcases hbad with hle0 | hleη
      · linarith
      · have := mul_lt_mul_of_pos_right hη₂ hp_pos; linarith
  have hmin_ge : min δ₀ (ε / β) ≤ min (Δ k) (‖g (x k)‖ / β) := le_min
    ((min_le_left _ _).trans (hlb k hk₀))
    ((min_le_right _ _).trans (div_le_div_of_nonneg_right (hge k hk₀) hβ.le))
  have hpred_lb := (mul_le_mul (mul_le_mul_of_nonneg_left (hge k hk₀) hc₁.le) hmin_ge
    (le_min hδ₀.le (div_nonneg hε.le hβ.le)) (mul_nonneg hc₁.le (norm_nonneg _))).trans (hCD k)
  have hd_le : d₀ ≤ L (x k) - L (x (k + 1)) := by
    rw [hx1]; exact (mul_le_mul_of_nonneg_left hpred_lb (lt_of_le_of_lt hη hη₂).le).trans hk_good
  linarith

/-- Hilbert-space `HasGradientAt` version of
`Optimization.frequently_norm_grad_lt_of_trustRegion_of_hasFDerivAt`. -/
theorem frequently_norm_grad_lt_of_trustRegion [CompleteSpace E]
    {Ω : Set E} {L : E → ℝ} {g : E → E} {B : ℕ → (E →L[ℝ] E)}
    {x s : ℕ → E} {Δ : ℕ → ℝ} {c₁ c₂ η η₂ γ₁ γ₂ β : ℝ} {K : ℝ≥0}
    (hTR : IsTrustRegionSequence L g B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β)
    (hΩ : Convex ℝ Ω) (hx_mem : ∀ k : ℕ, x k ∈ Ω) (hxs_mem : ∀ k : ℕ, x k + s k ∈ Ω)
    (hg_lip : LipschitzOnWith K g Ω) (hL : ∀ z ∈ Ω, HasGradientAt L (g z) z)
    (hbdd : BddBelow (Set.range (fun k ↦ L (x k)))) :
    ∀ ε > 0, ∃ᶠ k in atTop, ‖g (x k)‖ < ε :=
  frequently_norm_grad_lt_of_trustRegion_of_hasFDerivAt hTR hΩ hx_mem hxs_mem hg_lip
    (fun z hz ↦ (hL z hz).hasFDerivAt) hbdd

/-- **Global `liminf` stationarity**: under `IsTrustRegionSequence` (allowing `η = 0`), Lipschitz
gradient on convex `Ω`, and objective bounded below along iterates,
`Filter.liminf (fun k ↦ ‖g (x k)‖) atTop = 0`. -/
theorem liminf_norm_grad_eq_zero_of_trustRegion [CompleteSpace E]
    {Ω : Set E} {L : E → ℝ} {g : E → E} {B : ℕ → (E →L[ℝ] E)}
    {x s : ℕ → E} {Δ : ℕ → ℝ} {c₁ c₂ η η₂ γ₁ γ₂ β : ℝ} {K : ℝ≥0}
    (hTR : IsTrustRegionSequence L g B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β)
    (hΩ : Convex ℝ Ω) (hx_mem : ∀ k : ℕ, x k ∈ Ω) (hxs_mem : ∀ k : ℕ, x k + s k ∈ Ω)
    (hg_lip : LipschitzOnWith K g Ω) (hL : ∀ z ∈ Ω, HasGradientAt L (g z) z)
    (hbdd : BddBelow (Set.range (fun k ↦ L (x k)))) :
    Filter.liminf (fun k ↦ ‖g (x k)‖) atTop = 0 :=
  liminf_eq_zero_of_frequently_norm_lt (fun _ ↦ norm_nonneg _)
    (frequently_norm_grad_lt_of_trustRegion hTR hΩ hx_mem hxs_mem hg_lip hL hbdd)

/-- **Full gradient convergence**: for an `IsTrustRegionSequence` with strictly positive acceptance
threshold `0 < η`, Lipschitz gradient on convex `Ω` containing all iterates and trial steps, and
objective bounded below along iterates, `‖g (x k)‖ → 0`. -/
theorem tendsto_norm_grad_zero_of_trustRegion_of_hasFDerivAt
    {Ω : Set E} {L : E → ℝ} {g : E → E} {B : ℕ → (E →L[ℝ] E)}
    {x s : ℕ → E} {Δ : ℕ → ℝ} {c₁ c₂ η η₂ γ₁ γ₂ β : ℝ} {K : ℝ≥0}
    (hTR : IsTrustRegionSequence L g B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β) (hη_pos : 0 < η)
    (hΩ : Convex ℝ Ω) (hx_mem : ∀ k : ℕ, x k ∈ Ω) (hxs_mem : ∀ k : ℕ, x k + s k ∈ Ω)
    (hg_lip : LipschitzOnWith K g Ω) (hL : ∀ z ∈ Ω, HasFDerivAt L (innerSL ℝ (g z)) z)
    (hbdd : BddBelow (Set.range (fun k ↦ L (x k)))) :
    Tendsto (fun k ↦ ‖g (x k)‖) atTop (𝓝 0) := by
  have hfreq := frequently_norm_grad_lt_of_trustRegion_of_hasFDerivAt
    hTR hΩ hx_mem hxs_mem hg_lip hL hbdd
  have hTR' := hTR
  rcases hTR with ⟨hc₁, hc₂, _, _, _, _, _, _, hβ, _, _, hs, hCD, hupd, _, _, _⟩
  refine tendsto_norm_grad_zero_of_frequently_lt (Δ := Δ) hc₁ hc₂ hη_pos hβ hx_mem
    hg_lip.uniformContinuousOn hTR'.antitone_eval hbdd (fun k ↦ ?_) hfreq
  rcases hupd k with ⟨hx1, _, hare⟩ | ⟨hx1, _⟩
  · right; rw [hx1, add_sub_cancel_left]
    exact ⟨hs k, hare.trans' (mul_le_mul_of_nonneg_left (hCD k) hη_pos.le)⟩
  · exact Or.inl hx1

/-- Hilbert-space `HasGradientAt` version of
`Optimization.tendsto_norm_grad_zero_of_trustRegion_of_hasFDerivAt`. -/
theorem tendsto_norm_grad_zero_of_trustRegion [CompleteSpace E]
    {Ω : Set E} {L : E → ℝ} {g : E → E} {B : ℕ → (E →L[ℝ] E)}
    {x s : ℕ → E} {Δ : ℕ → ℝ} {c₁ c₂ η η₂ γ₁ γ₂ β : ℝ} {K : ℝ≥0}
    (hTR : IsTrustRegionSequence L g B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β) (hη_pos : 0 < η)
    (hΩ : Convex ℝ Ω) (hx_mem : ∀ k : ℕ, x k ∈ Ω) (hxs_mem : ∀ k : ℕ, x k + s k ∈ Ω)
    (hg_lip : LipschitzOnWith K g Ω) (hL : ∀ z ∈ Ω, HasGradientAt L (g z) z)
    (hbdd : BddBelow (Set.range (fun k ↦ L (x k)))) :
    Tendsto (fun k ↦ ‖g (x k)‖) atTop (𝓝 0) :=
  tendsto_norm_grad_zero_of_trustRegion_of_hasFDerivAt hTR hη_pos hΩ hx_mem hxs_mem hg_lip
    (fun z hz ↦ (hL z hz).hasFDerivAt) hbdd

private lemma closedBall_mem_of_sublevel_step
    {L : E → ℝ} {g : E → E} {B : ℕ → (E →L[ℝ] E)}
    {x s : ℕ → E} {Δ : ℕ → ℝ} {c₁ c₂ η η₂ γ₁ γ₂ β Δ_hat R₀ : ℝ}
    (hTR : IsTrustRegionSequence L g B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β)
    (hR₀ : ∀ {z : E}, L z ≤ L (x 0) → z ∈ Metric.closedBall (x 0) R₀)
    (hΔ_le : ∀ k : ℕ, Δ k ≤ Δ_hat) (k : ℕ) :
    x k ∈ Metric.closedBall (x 0) (R₀ + c₂ * Δ_hat) ∧
      x k + s k ∈ Metric.closedBall (x 0) (R₀ + c₂ * Δ_hat) := by
  have hc₂ := hTR.c₂_pos; have hΔ_hat : 0 ≤ Δ_hat := hTR.Δ_zero_pos.le.trans (hΔ_le 0)
  have hk := hR₀ (hTR.eval_le_eval_zero k); rw [Metric.mem_closedBall] at hk
  have hadd : 0 ≤ c₂ * Δ_hat := mul_nonneg hc₂.le hΔ_hat
  have hsk := (hTR.step_norm_le k).trans (mul_le_mul_of_nonneg_left (hΔ_le k) hc₂.le)
  have hdist : dist (x k + s k) (x 0) ≤ dist (x k) (x 0) + ‖s k‖ := by
    rw [dist_eq_norm, dist_eq_norm, show x k + s k - x 0 = (x k - x 0) + s k by abel]
    exact norm_add_le _ _
  exact ⟨Metric.mem_closedBall.mpr (by linarith), Metric.mem_closedBall.mpr (by linarith)⟩

/-- **Proper-space bounded-sublevel trust-region convergence**: if `[ProperSpace E]`, `L` is
differentiable everywhere with `gradient L` Lipschitz on closed balls, `{z | L z ≤ L (x 0)}` is
bounded, `Δ k ≤ Δ_hat`, and `IsTrustRegionSequence` holds with `0 < η`, then `‖∇ L (x k)‖ → 0`. -/
theorem tendsto_norm_grad_zero_of_trustRegion_sublevel [CompleteSpace E] [ProperSpace E]
    {L : E → ℝ} {B : ℕ → (E →L[ℝ] E)}
    {x s : ℕ → E} {Δ : ℕ → ℝ} {c₁ c₂ η η₂ γ₁ γ₂ β Δ_hat : ℝ}
    (hTR : IsTrustRegionSequence L (gradient L) B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β) (hη_pos : 0 < η)
    (hL_diff : ∀ z : E, DifferentiableAt ℝ L z)
    (hsub_bdd : Bornology.IsBounded {z : E | L z ≤ L (x 0)}) (hΔ_le : ∀ k : ℕ, Δ k ≤ Δ_hat)
    (hloc_lip : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K (gradient L) (Metric.closedBall (x 0) R)) :
    Tendsto (fun k ↦ ‖∇ L (x k)‖) atTop (𝓝 0) := by
  obtain ⟨R₀, hR₀⟩ := hsub_bdd.subset_closedBall (x 0)
  let R : ℝ := R₀ + c₂ * Δ_hat; obtain ⟨K, hK⟩ := hloc_lip R
  have hmem := fun k ↦ closedBall_mem_of_sublevel_step hTR (fun h ↦ hR₀ h) hΔ_le k
  have hL_cont : Continuous L := continuous_iff_continuousAt.mpr fun z ↦ (hL_diff z).continuousAt
  have hbdd : BddBelow (Set.range (fun k ↦ L (x k))) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (x 0) R).bddBelow_image hL_cont.continuousOn
    exact ⟨M, by rintro _ ⟨k, rfl⟩; exact hM ⟨x k, (hmem k).1, rfl⟩⟩
  exact tendsto_norm_grad_zero_of_trustRegion hTR hη_pos (convex_closedBall (x 0) R)
    (fun k ↦ (hmem k).1) (fun k ↦ (hmem k).2) hK (fun z _ ↦ (hL_diff z).hasGradientAt) hbdd

/-- In a proper Hilbert space, a trust-region sequence (`0 < η`) with bounded sublevel set has a
nonempty compact cluster-point set consisting solely of stationary points (`∇ L xStar = 0`). -/
theorem clusterSet_nonempty_compact_stationary_of_trustRegion_sublevel
    [CompleteSpace E] [ProperSpace E]
    {L : E → ℝ} {B : ℕ → (E →L[ℝ] E)}
    {x s : ℕ → E} {Δ : ℕ → ℝ} {c₁ c₂ η η₂ γ₁ γ₂ β Δ_hat : ℝ}
    (hTR : IsTrustRegionSequence L (gradient L) B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β) (hη_pos : 0 < η)
    (hL_diff : ∀ z : E, DifferentiableAt ℝ L z)
    (hsub_bdd : Bornology.IsBounded {z : E | L z ≤ L (x 0)}) (hΔ_le : ∀ k : ℕ, Δ k ≤ Δ_hat)
    (hloc_lip : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K (gradient L) (Metric.closedBall (x 0) R)) :
    (clusterSet x).Nonempty ∧ IsCompact (clusterSet x) ∧
      ∀ xStar ∈ clusterSet x, ∇ L xStar = 0 := by
  have hgrad_lim := tendsto_norm_grad_zero_of_trustRegion_sublevel hTR hη_pos hL_diff
    hsub_bdd hΔ_le hloc_lip
  have hrange_bdd : Bornology.IsBounded (Set.range x) :=
    hsub_bdd.subset (by rintro _ ⟨k, rfl⟩; exact hTR.eval_le_eval_zero k)
  have hgrad_cont := continuous_of_local_lipschitzOnWith (x 0) hloc_lip
  refine ⟨clusterSet_nonempty_of_isBounded_properSpace hrange_bdd,
    isCompact_clusterSet_of_isBounded_properSpace hrange_bdd, fun xStar hxStar ↦ ?_⟩
  exact (eq_zero_of_mem_clusterSet_of_tendsto_norm_zero isClosed_univ
    (Eventually.of_forall fun _ ↦ mem_univ _) hgrad_cont.continuousOn hgrad_lim hxStar).2

/-- **Full-iterate convergence to a positive-definite stationary cluster point** via
`Optimization.tendsto_of_mapClusterPt_ssoc`. -/
theorem tendsto_iterate_of_trustRegion_posDef_hessian
    [FiniteDimensional ℝ E]
    {L : E → ℝ} {B : ℕ → (E →L[ℝ] E)}
    {x s : ℕ → E} {Δ : ℕ → ℝ} {c₁ c₂ η η₂ γ₁ γ₂ β Δ_hat : ℝ} {xStar : E}
    (hTR : IsTrustRegionSequence L (gradient L) B x s Δ c₁ c₂ η η₂ γ₁ γ₂ β) (hη_pos : 0 < η)
    (hL_diff : ∀ z : E, DifferentiableAt ℝ L z)
    (hsub_bdd : Bornology.IsBounded {z : E | L z ≤ L (x 0)}) (hΔ_le : ∀ k : ℕ, Δ k ≤ Δ_hat)
    (hloc_lip : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K (gradient L) (Metric.closedBall (x 0) R))
    (hxStar : xStar ∈ clusterSet x) (hgrad_diff : DifferentiableAt ℝ (gradient L) xStar)
    (hpos : ∃ κ > 0, ∀ v : E, κ * ‖v‖ ^ 2 ≤ ⟪v, gradHessian L xStar v⟫_ℝ)
    (hstep : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 xStar) := by
  have hstat := clusterSet_nonempty_compact_stationary_of_trustRegion_sublevel
    hTR hη_pos hL_diff hsub_bdd hΔ_le hloc_lip
  have hgrad_lim := tendsto_norm_grad_zero_of_trustRegion_sublevel hTR hη_pos hL_diff
    hsub_bdd hΔ_le hloc_lip
  have hnd : IsNonDegenerateCriticalPoint Set.univ (∇ L xStar) xStar :=
    (isNonDegenerateCriticalPoint_iff_eq_zero_of_mem_interior
      (by rw [interior_univ]; trivial)).mpr (hstat.2.2 xStar hxStar)
  have hssoc : ∃ κ > 0, ∀ v ∈ normalConeOrthogonal Set.univ xStar,
      κ * ‖v‖ ^ 2 ≤ ⟪v, gradHessian L xStar v⟫_ℝ :=
    let ⟨κ, hκ, hcoerc⟩ := hpos; ⟨κ, hκ, fun v _ ↦ hcoerc v⟩
  exact tendsto_of_mapClusterPt_ssoc isClosed_univ convex_univ
    (continuous_of_local_lipschitzOnWith (x 0) hloc_lip).continuousOn hgrad_diff hnd hssoc
    (Eventually.of_forall fun _ ↦ mem_univ _) hxStar hstep
    (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_projectedGradient_le_norm convex_univ (mem_univ _) (∇ L (x k))) hgrad_lim)

end GlobalConvergence

section LevenbergMarquardt

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Gradient of the half-squared residual `L z = (1 / 2) * ‖r z‖ ^ 2`: when `HasFDerivAt r J x`,
`HasGradientAt (fun z ↦ (1 / 2) * ‖r z‖ ^ 2) (J.adjoint (r x)) x`. -/
theorem hasGradientAt_half_norm_sq_comp {r : E → F} {J : E →L[ℝ] F} {x : E}
    (hr : HasFDerivAt r J x) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ‖r z‖ ^ 2) (J.adjoint (r x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hr.norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.adjoint_inner_left]
  ring

/-- Explicit gradient formula `∇ (fun z ↦ (1 / 2) * ‖r z‖ ^ 2) x = J.adjoint (r x)`. -/
theorem gradient_half_norm_sq_comp {r : E → F} {J : E →L[ℝ] F} {x : E}
    (hr : HasFDerivAt r J x) :
    ∇ (fun z ↦ (1 / 2 : ℝ) * ‖r z‖ ^ 2) x = J.adjoint (r x) :=
  (hasGradientAt_half_norm_sq_comp hr).gradient

/-- **Levenberg–Marquardt KKT implies Cauchy decrease**: in arbitrary real Hilbert spaces, any
pair `(s, lam)` satisfying `lam ≥ 0`, `‖s‖ ≤ Δ`, `lam * (‖s‖ - Δ) = 0`, and
`(J† ∘ J) s + lam • s = -J† r` satisfies `IsCauchyDecrease (J† ∘ J) (J† r) Δ s`. -/
theorem isCauchyDecrease_of_levenbergMarquardt_kkt
    (J : E →L[ℝ] F) (r : F) {s : E} {Δ lam : ℝ} (hlam : 0 ≤ lam)
    (hs_norm : ‖s‖ ≤ Δ) (hcomp : lam * (‖s‖ - Δ) = 0)
    (hkkt : (J.adjoint.comp J) s + lam • s = -(J.adjoint r)) :
    IsCauchyDecrease (J.adjoint.comp J) (J.adjoint r) Δ s := by
  refine ⟨hs_norm, fun t ht0 htΔ ↦ ?_⟩
  let u : E := (-t) • J.adjoint r; let g : E := J.adjoint r; let B : E →L[ℝ] E := J.adjoint.comp J
  have hg : g = -(B s + lam • s) := by dsimp only [g, B]; rw [← neg_neg (J.adjoint r), ← hkkt]
  have hcomp_sq : lam * ‖s‖ ^ 2 = lam * Δ ^ 2 := by
    have h0 := (show lam * (‖s‖ ^ 2 - Δ ^ 2) = (lam * (‖s‖ - Δ)) * (‖s‖ + Δ) by ring).trans
      (by rw [hcomp, zero_mul])
    linarith
  have hsym : ⟪u, B s⟫_ℝ = ⟪s, B u⟫_ℝ := by
    change ⟪u, J.adjoint (J s)⟫_ℝ = ⟪s, J.adjoint (J u)⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm]
  have hB_norm : ∀ w : E, ⟪w, B w⟫_ℝ = ‖J w‖ ^ 2 := fun w ↦ by
    change ⟪w, J.adjoint (J w)⟫_ℝ = ‖J w‖ ^ 2
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hid : quadraticModel 0 g B 0 u - quadraticModel 0 g B 0 s =
      (1 / 2 : ℝ) * ‖J (u - s)‖ ^ 2 + (1 / 2 : ℝ) * lam * ‖u - s‖ ^ 2 +
        (1 / 2 : ℝ) * lam * (Δ ^ 2 - ‖u‖ ^ 2) := by
    simp only [quadraticModel_def, sub_zero, zero_add]; rw [hg]
    have hJ : ‖J (u - s)‖ ^ 2 = ⟪u, B u⟫_ℝ - 2 * ⟪u, B s⟫_ℝ + ⟪s, B s⟫_ℝ := by
      rw [← hB_norm (u - s), map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym]
      ring
    have hus : ‖u - s‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, s⟫_ℝ + ‖s‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm s u, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    rw [hJ, hus]; simp only [inner_neg_left, inner_add_left, inner_smul_left, conj_trivial]
    rw [real_inner_self_eq_norm_sq, real_inner_comm s u, real_inner_comm (B s) u,
      real_inner_comm (B s) s]; linarith [hcomp_sq]
  have hΔ_sq : 0 ≤ Δ ^ 2 - ‖u‖ ^ 2 := by
    have hΔ0 := (norm_nonneg s).trans hs_norm; nlinarith [norm_nonneg u, htΔ]
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖J (u - s)‖ ^ 2 + (1 / 2 : ℝ) * lam * ‖u - s‖ ^ 2 +
      (1 / 2 : ℝ) * lam * (Δ ^ 2 - ‖u‖ ^ 2) := by positivity
  linarith

/-- On a convex bounded set `Ω`, a Lipschitz Jacobian field `J` (`HasFDerivAt r (J z) z`) yields
uniform operator-norm bounds `‖J z‖ ≤ M_J` and `‖(J z)† ∘ (J z)‖ ≤ M_J ^ 2`, as well as
`LipschitzOnWith` regularity of the normal-equation gradient `z ↦ (J z).adjoint (r z)`. -/
theorem lipschitzOnWith_adjoint_fderiv_apply_of_isBounded
    {Ω : Set E} {r : E → F} {J : E → (E →L[ℝ] F)} {K_J : ℝ≥0}
    (hΩ : Convex ℝ Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (hJ_lip : LipschitzOnWith K_J J Ω) (hr : ∀ z ∈ Ω, HasFDerivAt r (J z) z) :
    ∃ (M_J : ℝ) (K_g : ℝ≥0), 0 < M_J ∧ (∀ z ∈ Ω, ‖J z‖ ≤ M_J) ∧
      (∀ z ∈ Ω, ‖(J z).adjoint.comp (J z)‖ ≤ M_J ^ 2) ∧
      LipschitzOnWith K_g (fun z ↦ (J z).adjoint (r z)) Ω := by
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨C, hC⟩ := hbdd.subset_closedBall x₀
  have hC0 : 0 ≤ C := by simpa [Metric.mem_closedBall, dist_self] using hC hx₀
  let M_J : ℝ := ‖J x₀‖ + (K_J : ℝ) * C + 1; have hMJ_pos : 0 < M_J := by positivity
  have hJ_bd : ∀ z ∈ Ω, ‖J z‖ ≤ M_J := fun z hz ↦ by
    have hdz : ‖z - x₀‖ ≤ C := by simpa [Metric.mem_closedBall, dist_eq_norm] using hC hz
    have hl : ‖J z - J x₀‖ ≤ (K_J : ℝ) * ‖z - x₀‖ := by
      simpa [dist_eq_norm] using hJ_lip.dist_le_mul z hz x₀ hx₀
    have htri : ‖J z‖ ≤ ‖J x₀‖ + ‖J z - J x₀‖ := by
      simpa [add_sub_cancel] using norm_add_le (J x₀) (J z - J x₀)
    have hmul := mul_le_mul_of_nonneg_left hdz K_J.coe_nonneg; linarith
  let K_r : ℝ≥0 := ⟨M_J, hMJ_pos.le⟩; have hKr : (K_r : ℝ) = M_J := rfl
  have hr_lip : LipschitzOnWith K_r r Ω := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    let p : E := x - y; have hxp : y + p ∈ Ω := by simpa [p] using hx
    have hderiv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ r (y + t • p)) (J (y + τ • p) p) τ := fun τ hτ ↦
      (hr _ (add_smul_mem_convex hΩ hy hxp hτ)).comp_hasDerivAt τ
        (by simpa only [id_eq, one_smul] using ((hasDerivAt_id τ).smul_const p).const_add y)
    have hbd : ∀ τ ∈ Set.Ico (0 : ℝ) 1, ‖J (y + τ • p) p‖ ≤ M_J * ‖p‖ := fun τ hτ ↦
      (ContinuousLinearMap.le_opNorm _ p).trans (mul_le_mul_of_nonneg_right
        (hJ_bd _ (add_smul_mem_convex hΩ hy hxp (Set.Ico_subset_Icc_self hτ))) (norm_nonneg p))
    simpa only [p, sub_sub_cancel, add_zero, zero_smul, one_smul, add_sub_cancel,
      dist_eq_norm, hKr] using norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun τ hτ ↦ (hderiv τ hτ).hasDerivWithinAt) hbd
  let M_r : ℝ := ‖r x₀‖ + M_J * C; have hMr0 : 0 ≤ M_r := by positivity
  have hr_bd : ∀ z ∈ Ω, ‖r z‖ ≤ M_r := fun z hz ↦ by
    have hdz : ‖z - x₀‖ ≤ C := by simpa [Metric.mem_closedBall, dist_eq_norm] using hC hz
    have hl : ‖r z - r x₀‖ ≤ M_J * ‖z - x₀‖ := by
      simpa only [dist_eq_norm, hKr] using hr_lip.dist_le_mul z hz x₀ hx₀
    have htri : ‖r z‖ ≤ ‖r x₀‖ + ‖r z - r x₀‖ := by
      simpa [add_sub_cancel] using norm_add_le (r x₀) (r z - r x₀)
    have hmul := mul_le_mul_of_nonneg_left hdz hMJ_pos.le; linarith
  let K_g : ℝ≥0 := ⟨M_J ^ 2 + (K_J : ℝ) * M_r, by positivity⟩
  refine ⟨M_J, K_g, hMJ_pos, hJ_bd, fun z hz ↦ ?_,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (mul_le_mul (hJ_bd z hz) (hJ_bd z hz) (norm_nonneg _) hMJ_pos.le).trans_eq (by ring)
  · rw [dist_eq_norm, dist_eq_norm, show (J x).adjoint (r x) - (J y).adjoint (r y) =
        (J x).adjoint (r x - r y) + (J x - J y).adjoint (r y) by
      rw [map_sub, map_sub, sub_apply]; abel]
    have h1 : ‖(J x).adjoint (r x - r y)‖ ≤ M_J ^ 2 * ‖x - y‖ := by
      have ho := ContinuousLinearMap.le_opNorm (J x).adjoint (r x - r y)
      rw [ContinuousLinearMap.adjoint.norm_map] at ho
      have hrxy : ‖r x - r y‖ ≤ M_J * ‖x - y‖ := by
        simpa only [dist_eq_norm, hKr] using hr_lip.dist_le_mul x hx y hy
      exact (ho.trans (mul_le_mul (hJ_bd x hx) hrxy (norm_nonneg _) hMJ_pos.le)).trans_eq
        (by ring)
    have h2 : ‖(J x - J y).adjoint (r y)‖ ≤ (K_J : ℝ) * M_r * ‖x - y‖ := by
      have ho := ContinuousLinearMap.le_opNorm (J x - J y).adjoint (r y)
      rw [ContinuousLinearMap.adjoint.norm_map] at ho
      have hJxy : ‖J x - J y‖ ≤ (K_J : ℝ) * ‖x - y‖ := by
        simpa [dist_eq_norm] using hJ_lip.dist_le_mul x hx y hy
      exact (ho.trans (mul_le_mul hJxy (hr_bd y hy) (norm_nonneg _)
        (mul_nonneg K_J.coe_nonneg (norm_nonneg _)))).trans_eq (by ring)
    have htri := norm_add_le ((J x).adjoint (r x - r y)) ((J x - J y).adjoint (r y))
    change ‖(J x).adjoint (r x - r y) + (J x - J y).adjoint (r y)‖ ≤
      (M_J ^ 2 + (K_J : ℝ) * M_r) * ‖x - y‖; linarith

/-- **Nonlinear least-squares trust-region convergence in Hilbert spaces**: for
`L z = (1 / 2) * ‖r z‖ ^ 2` under `IsTrustRegionSequence` with `0 < η` and Lipschitz Jacobian `J`
on convex bounded `Ω` containing all iterates and trial steps, `‖(J (x k)).adjoint (r (x k))‖ → 0`.
-/
theorem tendsto_adjoint_fderiv_apply_residual_zero
    {Ω : Set E} {r : E → F} {J : E → (E →L[ℝ] F)} {K_J : ℝ≥0}
    {x s : ℕ → E} {Δ : ℕ → ℝ} {c₁ c₂ η η₂ γ₁ γ₂ β : ℝ}
    (hTR : IsTrustRegionSequence (fun z ↦ (1 / 2 : ℝ) * ‖r z‖ ^ 2)
      (fun z ↦ (J z).adjoint (r z)) (fun k ↦ (J (x k)).adjoint.comp (J (x k)))
      x s Δ c₁ c₂ η η₂ γ₁ γ₂ β)
    (hη_pos : 0 < η) (hΩ : Convex ℝ Ω) (hbdd : Bornology.IsBounded Ω)
    (hx_mem : ∀ k : ℕ, x k ∈ Ω) (hxs_mem : ∀ k : ℕ, x k + s k ∈ Ω)
    (hJ_lip : LipschitzOnWith K_J J Ω) (hr : ∀ z ∈ Ω, HasFDerivAt r (J z) z) :
    Tendsto (fun k ↦ ‖(J (x k)).adjoint (r (x k))‖) atTop (𝓝 0) := by
  obtain ⟨_, K_g, _, _, _, hg_lip⟩ := lipschitzOnWith_adjoint_fderiv_apply_of_isBounded
    hΩ ⟨x 0, hx_mem 0⟩ hbdd hJ_lip hr
  exact tendsto_norm_grad_zero_of_trustRegion hTR hη_pos hΩ hx_mem hxs_mem hg_lip
    (fun z hz ↦ hasGradientAt_half_norm_sq_comp (hr z hz)) ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩

/-- **Bounded-sublevel nonlinear least-squares trust-region convergence**: in any Hilbert space, if
`{z | ‖r z‖ ^ 2 ≤ ‖r (x 0)‖ ^ 2}` is bounded, `Δ k ≤ Δ_hat`, and `J` is locally Lipschitz on
closed balls, then `‖(J (x k)).adjoint (r (x k))‖ → 0`. -/
theorem tendsto_adjoint_fderiv_apply_residual_zero_of_isBounded_sublevel
    {r : E → F} {J : E → (E →L[ℝ] F)}
    {x s : ℕ → E} {Δ : ℕ → ℝ} {c₁ c₂ η η₂ γ₁ γ₂ β Δ_hat : ℝ}
    (hTR : IsTrustRegionSequence (fun z ↦ (1 / 2 : ℝ) * ‖r z‖ ^ 2)
      (fun z ↦ (J z).adjoint (r z)) (fun k ↦ (J (x k)).adjoint.comp (J (x k)))
      x s Δ c₁ c₂ η η₂ γ₁ γ₂ β)
    (hη_pos : 0 < η) (hsub_bdd : Bornology.IsBounded {z : E | ‖r z‖ ^ 2 ≤ ‖r (x 0)‖ ^ 2})
    (hΔ_le : ∀ k : ℕ, Δ k ≤ Δ_hat)
    (hloc_lip : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K J (Metric.closedBall (x 0) R))
    (hr : ∀ z : E, HasFDerivAt r (J z) z) :
    Tendsto (fun k ↦ ‖(J (x k)).adjoint (r (x k))‖) atTop (𝓝 0) := by
  obtain ⟨R₀, hR₀⟩ := hsub_bdd.subset_closedBall (x 0)
  let R : ℝ := R₀ + c₂ * Δ_hat; obtain ⟨K_J, hK_J⟩ := hloc_lip R
  have hmem := fun k ↦ closedBall_mem_of_sublevel_step hTR
    (fun h ↦ hR₀ (by change ‖r _‖ ^ 2 ≤ ‖r (x 0)‖ ^ 2; linarith)) hΔ_le k
  exact tendsto_adjoint_fderiv_apply_residual_zero hTR hη_pos (convex_closedBall (x 0) R)
    Metric.isBounded_closedBall (fun k ↦ (hmem k).1) (fun k ↦ (hmem k).2) hK_J fun z _ ↦ hr z

/-- **Conditional non-summable Levenberg–Marquardt convergence**: when `¬ Summable Δ`,
`‖x (k + 1) - x k‖ ≤ c₂ * Δ k`, and every step satisfies the Cauchy/LM decrease inequality with
`max 1 ‖(J (x k))† ∘ (J (x k))‖`, `‖(J (x k)).adjoint (r (x k))‖ → 0`. -/
theorem tendsto_adjoint_fderiv_apply_residual_zero_of_not_summable
    {Ω : Set E} {r : E → F} {J : E → (E →L[ℝ] F)} {K_J : ℝ≥0}
    {x : ℕ → E} {Δ : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hΔ : ∀ k : ℕ, 0 ≤ Δ k) (hnsum : ¬ Summable Δ)
    (hΩ : Convex ℝ Ω) (hbdd : Bornology.IsBounded Ω) (hx_mem : ∀ k : ℕ, x k ∈ Ω)
    (hJ_lip : LipschitzOnWith K_J J Ω) (hr : ∀ z ∈ Ω, HasFDerivAt r (J z) z)
    (hs : ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤ c₂ * Δ k)
    (hdec : ∀ k : ℕ, c₁ * ‖(J (x k)).adjoint (r (x k))‖ *
      min (Δ k) (‖(J (x k)).adjoint (r (x k))‖ / max 1 ‖(J (x k)).adjoint.comp (J (x k))‖) ≤
        (1 / 2 : ℝ) * ‖r (x k)‖ ^ 2 - (1 / 2 : ℝ) * ‖r (x (k + 1))‖ ^ 2) :
    Tendsto (fun k ↦ ‖(J (x k)).adjoint (r (x k))‖) atTop (𝓝 0) := by
  obtain ⟨M_J, _, _, _, hB_bd, hg_lip⟩ :=
    lipschitzOnWith_adjoint_fderiv_apply_of_isBounded hΩ ⟨x 0, hx_mem 0⟩ hbdd hJ_lip hr
  let β : ℝ := max 1 (M_J ^ 2)
  refine tendsto_norm_grad_zero_of_not_summable_radius
    (L := fun z ↦ (1 / 2 : ℝ) * ‖r z‖ ^ 2) (β := β) hc₁ hc₂ (by positivity) hΔ hnsum hx_mem
    hg_lip.uniformContinuousOn hs (fun k ↦ ?_) ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
  have hdiv_le := div_le_div_of_nonneg_left (norm_nonneg ((J (x k)).adjoint (r (x k))))
    (by positivity) (max_le_max_left 1 (hB_bd (x k) (hx_mem k)) :
      max 1 ‖(J (x k)).adjoint.comp (J (x k))‖ ≤ β)
  exact (mul_le_mul_of_nonneg_left (min_le_min le_rfl hdiv_le)
    (mul_nonneg hc₁.le (norm_nonneg _))).trans (hdec k)

/-- Matrix transpose bridge: the Hilbert-space adjoint of `Matrix.toEuclideanLin A` acts as
`WithLp.toLp 2 (Aᵀ *ᵥ WithLp.ofLp v)`. -/
theorem adjoint_toEuclideanLin_eq_transpose_mulVec
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : EuclideanSpace ℝ m) :
    ((Matrix.toEuclideanLin A).toContinuousLinearMap).adjoint v =
      WithLp.toLp 2 (Aᵀ *ᵥ WithLp.ofLp v) := by
  classical
  refine ext_inner_right ℝ fun u ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪v, Matrix.toEuclideanLin A u⟫_ℝ = ⟪WithLp.toLp 2 (Aᵀ *ᵥ WithLp.ofLp v), u⟫_ℝ
  have h : (Matrix.toEuclideanLin A).adjoint v = Matrix.toEuclideanLin Aᵀ v := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← LinearMap.adjoint_inner_left, h, Matrix.toLpLin_apply]

/-- **Matrix Levenberg–Marquardt global convergence**: on
`EuclideanSpace ℝ n → EuclideanSpace ℝ m` with matrix Jacobian `J`, `‖(J (x k))ᵀ *ᵥ r (x k)‖ → 0`
and componentwise `(J (x k))ᵀ *ᵥ WithLp.ofLp (r (x k)) → 0`. -/
theorem tendsto_transpose_mulVec_residual_zero
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {Ω : Set (EuclideanSpace ℝ n)} {r : EuclideanSpace ℝ n → EuclideanSpace ℝ m}
    {J : EuclideanSpace ℝ n → Matrix m n ℝ} {K_J : ℝ≥0}
    {x s : ℕ → EuclideanSpace ℝ n} {Δ : ℕ → ℝ} {c₁ c₂ η η₂ γ₁ γ₂ β : ℝ}
    (hTR : IsTrustRegionSequence (fun z ↦ (1 / 2 : ℝ) * ‖r z‖ ^ 2)
      (fun z ↦ WithLp.toLp 2 ((J z)ᵀ *ᵥ WithLp.ofLp (r z)))
      (fun k ↦ ((Matrix.toEuclideanLin (J (x k))).toContinuousLinearMap).adjoint.comp
        ((Matrix.toEuclideanLin (J (x k))).toContinuousLinearMap))
      x s Δ c₁ c₂ η η₂ γ₁ γ₂ β)
    (hη_pos : 0 < η) (hΩ : Convex ℝ Ω) (hbdd : Bornology.IsBounded Ω)
    (hx_mem : ∀ k : ℕ, x k ∈ Ω) (hxs_mem : ∀ k : ℕ, x k + s k ∈ Ω)
    (hJ_lip : LipschitzOnWith K_J (fun z ↦ (Matrix.toEuclideanLin (J z)).toContinuousLinearMap) Ω)
    (hr : ∀ z ∈ Ω, HasFDerivAt r ((Matrix.toEuclideanLin (J z)).toContinuousLinearMap) z) :
    Tendsto (fun k ↦ ‖WithLp.toLp 2 ((J (x k))ᵀ *ᵥ WithLp.ofLp (r (x k)))‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (J (x k))ᵀ *ᵥ WithLp.ofLp (r (x k))) atTop (𝓝 0) := by
  let Jclm : EuclideanSpace ℝ n → (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) :=
    fun z ↦ (Matrix.toEuclideanLin (J z)).toContinuousLinearMap
  have heq : (fun z ↦ WithLp.toLp 2 ((J z)ᵀ *ᵥ WithLp.ofLp (r z))) =
      fun z ↦ (Jclm z).adjoint (r z) :=
    funext fun z ↦ (adjoint_toEuclideanLin_eq_transpose_mulVec (J z) (r z)).symm
  rw [heq] at hTR
  have hlim := tendsto_adjoint_fderiv_apply_residual_zero hTR hη_pos hΩ hbdd hx_mem hxs_mem
    hJ_lip hr
  have hlim' : Tendsto (fun k ↦ ‖WithLp.toLp 2 ((J (x k))ᵀ *ᵥ WithLp.ofLp (r (x k)))‖)
      atTop (𝓝 0) := by
    have heq_k : ∀ k : ℕ,
        WithLp.toLp 2 ((J (x k))ᵀ *ᵥ WithLp.ofLp (r (x k))) = (Jclm (x k)).adjoint (r (x k)) :=
      fun k ↦ (adjoint_toEuclideanLin_eq_transpose_mulVec (J (x k)) (r (x k))).symm
    simpa only [heq_k] using hlim
  have hcont : Continuous (WithLp.ofLp : EuclideanSpace ℝ n → (n → ℝ)) :=
    (WithLp.linearEquiv 2 ℝ (n → ℝ)).toContinuousLinearEquiv.continuous
  refine ⟨hlim', ?_⟩
  change Tendsto (WithLp.ofLp ∘ fun k ↦ WithLp.toLp 2 ((J (x k))ᵀ *ᵥ WithLp.ofLp (r (x k))))
    atTop (𝓝 (WithLp.ofLp (0 : EuclideanSpace ℝ n)))
  exact (hcont.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.mpr hlim')

end LevenbergMarquardt

section Witnesses

private lemma norm_sq_toLp2 (a b : ℝ) : ‖WithLp.toLp 2 ![(a : ℝ), b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_vec2 (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma two_smul_id_opNorm :
    ‖(2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ = 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num),
    ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2)), mul_one]

/-- **Positive trust-region Cauchy-point witness on `EuclideanSpace ℝ (Fin 2)`**: for
`L x = (1 / 2) * ‖x‖ ^ 2`, `B k = 2 • id`, `x₀ = (3 / 5, 4 / 5)`, `Δ k = 1`, and Cauchy steps
`s k = cauchyPoint (B k) (x k) 1 = -(1 / 2) • x k`, `IsTrustRegionSequence` holds with
`‖∇ L (x k)‖ = (1 / 2) ^ k → 0`. -/
theorem trustRegion_cauchy_quadratic_witness :
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let B : ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℝ), 4 / 5]
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (1 / 2 : ℝ) ^ k • x₀
    let Δ : ℕ → ℝ := fun _ ↦ 1
    let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ cauchyPoint (B k) (x k) (Δ k)
    (∀ k : ℕ, IsCauchyDecrease (B k) (x k) (Δ k) (s k)) ∧
      IsTrustRegionSequence L id B x s Δ (1 / 2) 1 (1 / 8) (1 / 4) (1 / 4) (1 / 2) 2 ∧
      (∀ k : ℕ, ‖x k‖ = (1 / 2 : ℝ) ^ k) ∧ Tendsto (fun k ↦ ‖x k‖) atTop (𝓝 0) := by
  intro L B x₀ x Δ s
  have hx₀_norm : ‖x₀‖ = 1 := by
    nlinarith [norm_nonneg x₀, show ‖x₀‖ ^ 2 = 1 by dsimp only [x₀]; rw [norm_sq_toLp2]; norm_num]
  have hx_norm : ∀ k : ℕ, ‖x k‖ = (1 / 2 : ℝ) ^ k := fun k ↦ by
    dsimp only [x]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hx₀_norm, mul_one]
  have hx_ne : ∀ k : ℕ, x k ≠ 0 := fun k ↦ norm_pos_iff.mp (by rw [hx_norm k]; positivity)
  have hBk_ip : ∀ k : ℕ, ⟪x k, B k (x k)⟫_ℝ = 2 * ‖x k‖ ^ 2 := fun k ↦ by
    simp [B, inner_smul_right]
  have hcurv : ∀ k : ℕ, ‖x k‖ ^ 3 ≤ 1 * ⟪x k, B k (x k)⟫_ℝ := fun k ↦ by
    have : ‖x k‖ ≤ 2 := (hx_norm k ▸ pow_le_one₀ (by norm_num) (by norm_num)).trans (by norm_num)
    rw [hBk_ip k, one_mul]; nlinarith [sq_nonneg ‖x k‖]
  have hs_eq : ∀ k : ℕ, s k = -(1 / 2 : ℝ) • x k := fun k ↦ by
    dsimp only [s, Δ]; rw [cauchyPoint_of_le zero_lt_one (hx_ne k) (hcurv k), hBk_ip k]
    have hne : ‖x k‖ ≠ 0 := norm_ne_zero_iff.mpr (hx_ne k); congr 1; field_simp
  have hpred : ∀ k : ℕ, trustRegionPred (x k) (B k) (s k) = (1 / 4 : ℝ) * ‖x k‖ ^ 2 := fun k ↦ by
    rw [hs_eq k, trustRegionPred_apply]
    simp only [B, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right, map_smul,
      inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]; ring
  have hnext : ∀ k : ℕ, x (k + 1) = x k + s k := fun k ↦ by
    rw [hs_eq k]; dsimp only [x]; rw [pow_succ]; module
  have hared : ∀ k : ℕ, L (x k) - L (x k + s k) = (3 / 8 : ℝ) * ‖x k‖ ^ 2 := fun k ↦ by
    have hn : ‖x k + s k‖ = (1 / 2 : ℝ) * ‖x k‖ := by
      rw [show x k + s k = (1 / 2 : ℝ) • x k by rw [hs_eq k]; module,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hsub : L (x k) - L (x k + s k) =
        (1 / 2 : ℝ) * ‖x k‖ ^ 2 - (1 / 2 : ℝ) * ‖x k + s k‖ ^ 2 := rfl
    rw [hsub, hn]; ring
  have hCD : ∀ k : ℕ, IsCauchyDecrease (B k) (x k) (Δ k) (s k) := fun k ↦
    isCauchyDecrease_cauchyPoint (B k) (x k) zero_le_one
  have hTR : IsTrustRegionSequence L id B x s Δ (1 / 2) 1 (1 / 8) (1 / 4) (1 / 4) (1 / 2) 2 :=
    isTrustRegionSequence_of_isCauchyDecrease_of_ratio (L := L) (g := id)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun _ ↦ by rw [two_smul_id_opNorm]) hCD (fun k _ ↦ hnext k)
      (fun k hρ ↦ by
        have hp : 0 < trustRegionPred (x k) (B k) (s k) := by rw [hpred k, hx_norm k]; positivity
        have hxsq : 0 < ‖x k‖ ^ 2 := by rw [hx_norm k]; positivity
        have hlt : 1 / 8 < trustRegionRatio L (x k) (B k) (x k) (s k) := by
          rw [lt_trustRegionRatio_iff hp, hpred k, hared k]; nlinarith
        exact absurd hρ hlt.not_ge)
      (fun k hρ ↦ by
        have hp : 0 < trustRegionPred (x k) (B k) (s k) := by rw [hpred k, hx_norm k]; positivity
        have hge : 1 / 4 ≤ trustRegionRatio L (x k) (B k) (x k) (s k) := by
          rw [le_trustRegionRatio_iff hp, hpred k, hared k]; nlinarith [sq_nonneg ‖x k‖]
        dsimp only [id_eq] at hρ; linarith)
      (fun _ _ ↦ le_rfl)
  exact ⟨hCD, hTR, hx_norm, by
    simpa [hx_norm] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)⟩

/-- **Positive nonlinear least-squares / Levenberg–Marquardt witness on
`EuclideanSpace ℝ (Fin 2)`**: the nonlinear residual `r (u, v) = (u, v + u ^ 2)` has bounded
sublevel set `{z | ‖r z‖ ^ 2 ≤ ‖r (x 0)‖ ^ 2}`, globally Lipschitz Jacobian `J`, and satisfies
`IsTrustRegionSequence` along `x k = (0, (1 / 2) ^ k)` with `‖(J (x k))† (r (x k))‖ → 0`. -/
theorem levenbergMarquardt_nonlinear_leastSquares_witness :
    let r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![z 0, z 1 + (z 0) ^ 2]
    let J : EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun z ↦
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 ![v 0, 2 * z 0 * v 0 + v 1]
          map_add' := fun u v ↦ by
            ext i; fin_cases i
            · simp
            · simp; ring
          map_smul' := fun t v ↦ by
            ext i; fin_cases i
            · simp
            · simp; ring }
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![0, (1 / 2 : ℝ) ^ k]
    let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ -(1 / 2 : ℝ) • x k
    let Δ : ℕ → ℝ := fun _ ↦ 1
    r (WithLp.toLp 2 ![2, 0]) ≠ 2 • r (WithLp.toLp 2 ![1, 0]) ∧
      Bornology.IsBounded {z : EuclideanSpace ℝ (Fin 2) | ‖r z‖ ^ 2 ≤ ‖r (x 0)‖ ^ 2} ∧
      (∀ z : EuclideanSpace ℝ (Fin 2), HasFDerivAt r (J z) z) ∧
      IsTrustRegionSequence (fun z ↦ (1 / 2 : ℝ) * ‖r z‖ ^ 2) (fun z ↦ (J z).adjoint (r z))
        (fun k ↦ (J (x k)).adjoint.comp (J (x k))) x s Δ
        (3 / 8) 1 (1 / 8) (1 / 4) (1 / 4) (1 / 2) 1 ∧
      Tendsto (fun k ↦ ‖(J (x k)).adjoint (r (x k))‖) atTop (𝓝 0) := by
  intro r J x s Δ
  have hnonlin : r (WithLp.toLp 2 ![2, 0]) ≠ 2 • r (WithLp.toLp 2 ![1, 0]) := fun h ↦ by
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [r] at h1; norm_num at h1
  have hr_x0 : ‖r (x 0)‖ ^ 2 = 1 := by dsimp only [r, x]; simp [norm_sq_toLp2]
  have hsub_bdd : Bornology.IsBounded
      {z : EuclideanSpace ℝ (Fin 2) | ‖r z‖ ^ 2 ≤ ‖r (x 0)‖ ^ 2} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨3, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]; rw [Set.mem_ofPred_eq] at hz
    have hrz : (z 0) ^ 2 + (z 1 + (z 0) ^ 2) ^ 2 ≤ 1 := by
      have : ‖r z‖ ^ 2 = (z 0) ^ 2 + (z 1 + (z 0) ^ 2) ^ 2 := norm_sq_toLp2 _ _
      linarith
    have hz0 : (z 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z 1 + (z 0) ^ 2)]
    have h1 : (z 1 + (z 0) ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z 0)]
    have h2 : (z 1) ^ 2 ≤ 2 * (z 1 + (z 0) ^ 2) ^ 2 + 2 * ((z 0) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (z 1 + (z 0) ^ 2 + (z 0) ^ 2)]
    have h3 : ((z 0) ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z 0)]
    have hz_sq := norm_sq_vec2 z; nlinarith [norm_nonneg z]
  have hderiv : ∀ z : EuclideanSpace ℝ (Fin 2), HasFDerivAt r (J z) z := fun z ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hdiff : ∀ h : EuclideanSpace ℝ (Fin 2),
        r (z + h) - r z - J z h = WithLp.toLp 2 ![0, (h 0) ^ 2] := fun h ↦ by
      ext i; fin_cases i
      · simp [r, J]
      · simp [r, J]; ring
    simp_rw [hdiff]; refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hn1 : ‖WithLp.toLp 2 ![(0 : ℝ), (h 0) ^ 2]‖ = (h 0) ^ 2 := by
      have : ‖WithLp.toLp 2 ![(0 : ℝ), (h 0) ^ 2]‖ ^ 2 = ((h 0) ^ 2) ^ 2 := by
        rw [norm_sq_toLp2]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), (h 0) ^ 2]), sq_nonneg (h 0)]
    have hh0 : |h 0| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h (0 : Fin 2)
    have hh0_sq : (h 0) ^ 2 ≤ ‖h‖ ^ 2 := by nlinarith [sq_abs (h 0), abs_nonneg (h 0)]
    rw [hn1]; nlinarith [norm_nonneg h]
  have hJx_id : ∀ k : ℕ, J (x k) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ by ext v i; fin_cases i <;> simp [J, x]
  have hrx : ∀ k : ℕ, r (x k) = x k := fun k ↦ by ext i; fin_cases i <;> simp [r, x]
  have hB : ∀ k : ℕ, (J (x k)).adjoint.comp (J (x k)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := fun k ↦ by
    rw [hJx_id k, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_id]
  have hgx : ∀ k : ℕ, (J (x k)).adjoint (r (x k)) = x k := fun k ↦ by
    rw [hJx_id k, hrx k, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  have hx_norm : ∀ k : ℕ, ‖x k‖ = (1 / 2 : ℝ) ^ k := fun k ↦ by
    have : ‖x k‖ ^ 2 = ((1 / 2 : ℝ) ^ k) ^ 2 := by dsimp only [x]; rw [norm_sq_toLp2]; ring
    nlinarith [norm_nonneg (x k), pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  have hpred : ∀ k : ℕ, trustRegionPred ((J (x k)).adjoint (r (x k)))
      ((J (x k)).adjoint.comp (J (x k))) (s k) = (3 / 8 : ℝ) * ‖x k‖ ^ 2 := fun k ↦ by
    rw [hgx k, hB k]; dsimp only [s]; rw [trustRegionPred_apply]
    simp only [ContinuousLinearMap.id_apply, inner_smul_right, map_smul, inner_smul_left,
      real_inner_self_eq_norm_sq, conj_trivial]; ring
  have hnext : ∀ k : ℕ, x (k + 1) = x k + s k := fun k ↦ by
    dsimp only [s]; rw [show x k + -(1 / 2 : ℝ) • x k = (1 / 2 : ℝ) • x k by module]
    ext i; fin_cases i <;> simp [x, pow_succ']
  have hared : ∀ k : ℕ, (1 / 2 : ℝ) * ‖r (x k)‖ ^ 2 - (1 / 2 : ℝ) * ‖r (x k + s k)‖ ^ 2 =
      (3 / 8 : ℝ) * ‖x k‖ ^ 2 := fun k ↦ by
    have hsum : x k + s k = (1 / 2 : ℝ) • x k := by dsimp only [s]; module
    rw [hrx k, ← hnext k, hrx (k + 1), hnext k, hsum, norm_smul,
      Real.norm_of_nonneg (by norm_num)]; ring
  have hTR : IsTrustRegionSequence (fun z ↦ (1 / 2 : ℝ) * ‖r z‖ ^ 2)
      (fun z ↦ (J z).adjoint (r z)) (fun k ↦ (J (x k)).adjoint.comp (J (x k)))
      x s Δ (3 / 8) 1 (1 / 8) (1 / 4) (1 / 4) (1 / 2) 1 := by
    refine ⟨by norm_num, zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, zero_lt_one, zero_lt_one,
      fun k ↦ by dsimp only; rw [hB k, ContinuousLinearMap.norm_id], fun k ↦ by
        dsimp only [s, Δ]
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num), hx_norm k]
        nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)],
      fun k ↦ by
        dsimp only; rw [hpred k, hgx k, div_one,
          min_eq_right (hx_norm k ▸ pow_le_one₀ (by norm_num) (by norm_num))]; linarith,
      fun k ↦ Or.inl ⟨hnext k, by rw [hpred k, hx_norm k]; positivity,
        by rw [hpred k, hared k]; nlinarith [sq_nonneg ‖x k‖]⟩,
      fun k _ hlt ↦ by rw [hpred k, hared k] at hlt; nlinarith [sq_nonneg ‖x k‖],
      fun _ _ _ ↦ le_rfl, fun k hp0 ↦ by
        rw [hpred k, hx_norm k] at hp0; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]⟩
  refine ⟨hnonlin, hsub_bdd, hderiv, hTR, ?_⟩
  rw [show (fun k ↦ ‖(J (x k)).adjoint (r (x k))‖) = fun k ↦ (1 / 2 : ℝ) ^ k from
    funext fun k ↦ by rw [hgx k, hx_norm k]]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- **Sharpness counterexample (geometric radius collapse)**: for `L t = (1 / 2) * t ^ 2` on `ℝ`
(compact sublevel set `[-2, 2]`), exact Cauchy steps `s k = cauchyPoint (id) (x k) (Δ k)` with
`x k = 1 + (1 / 2) ^ k` and `Δ k = (1 / 2) ^ (k + 1)` give exact ratio `ρ_k = 1`, monotone
decrease, and `Summable Δ`, yet `‖∇ L (x k)‖ → 1 ≠ 0` without the radius non-shrink rule. -/
theorem trustRegion_geometric_radius_collapse_counterexample :
    let L : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2
    let x : ℕ → ℝ := fun k ↦ 1 + (1 / 2 : ℝ) ^ k; let Δ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
    let B : ℕ → (ℝ →L[ℝ] ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let s : ℕ → ℝ := fun k ↦ cauchyPoint (B k) (x k) (Δ k)
    IsCompact {t : ℝ | L t ≤ L (x 0)} ∧ (∀ k : ℕ, IsCauchyDecrease (B k) (x k) (Δ k) (s k)) ∧
      (∀ k : ℕ, trustRegionRatio L (x k) (B k) (x k) (s k) = 1) ∧
      (∀ k : ℕ, x (k + 1) = x k + s k ∧ L (x (k + 1)) < L (x k)) ∧
      Summable Δ ∧ Filter.liminf (fun k ↦ ‖x k‖) atTop = 1 ∧
      ¬ Tendsto (fun k ↦ ‖x k‖) atTop (𝓝 0) := by
  intro L x Δ B s
  have hcomp : IsCompact {t : ℝ | L t ≤ L (x 0)} := by
    rw [show {t : ℝ | L t ≤ L (x 0)} = Set.Icc (-2 : ℝ) 2 by
      ext t; have hx0 : L (x 0) = 2 := by dsimp only [L, x]; norm_num
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, hx0, L]
      exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩]
    exact isCompact_Icc
  have hΔ_pos : ∀ k : ℕ, 0 < Δ k := fun k ↦ by dsimp only [Δ]; positivity
  have hΔ1 : ∀ k : ℕ, Δ k < 1 := fun k ↦ by
    dsimp only [Δ]; exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
  have hx_ge : ∀ k : ℕ, 1 < x k := fun k ↦ by
    dsimp only [x]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
  have hcurv : ∀ k : ℕ, Δ k * ⟪x k, B k (x k)⟫_ℝ < ‖x k‖ ^ 3 := fun k ↦ by
    have hn : ‖x k‖ = x k := Real.norm_of_nonneg (by linarith [hx_ge k])
    simp only [B, ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial, hn]
    have hΔk := hΔ1 k; have hx1 := hx_ge k; nlinarith [sq_pos_of_pos (by linarith : 0 < x k)]
  have hs_eq : ∀ k : ℕ, s k = -Δ k := fun k ↦ by
    dsimp only [s]; have hne : x k ≠ 0 := by linarith [hx_ge k]
    rw [cauchyPoint_of_lt (hΔ_pos k) hne (hcurv k), Real.norm_of_nonneg (by linarith [hx_ge k])]
    simp only [smul_eq_mul]; field_simp
  have hpred : ∀ k : ℕ, trustRegionPred (x k) (B k) (s k) = x k * Δ k - (1 / 2 : ℝ) * (Δ k) ^ 2 :=
    fun k ↦ by
      rw [hs_eq k, trustRegionPred_apply]
      simp only [B, ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]; ring
  have hpred_pos : ∀ k : ℕ, 0 < trustRegionPred (x k) (B k) (s k) := fun k ↦ by
    rw [hpred k]; have hΔk := hΔ1 k; nlinarith [hx_ge k, hΔ_pos k]
  have hnext : ∀ k : ℕ, x (k + 1) = x k + s k := fun k ↦ by
    rw [hs_eq k]; dsimp only [x, Δ]; rw [pow_succ]; ring
  have hratio : ∀ k : ℕ, trustRegionRatio L (x k) (B k) (x k) (s k) = 1 := fun k ↦ by
    have hp := hpred_pos k; rw [trustRegionRatio_def, hpred k, hs_eq k]; rw [hpred k] at hp
    rw [show L (x k) - L (x k + -Δ k) = x k * Δ k - (1 / 2 : ℝ) * (Δ k) ^ 2 by
      dsimp only [L]; ring, div_self hp.ne']
  have hL_lt : ∀ k : ℕ, L (x (k + 1)) < L (x k) := fun k ↦ by
    rw [hnext k]; have hp := hpred_pos k
    have heq := (div_eq_one_iff_eq hp.ne').mp (by simpa only [trustRegionRatio_def] using hratio k)
    linarith
  have hsum : Summable Δ :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_right _
  have htend_one : Tendsto (fun k ↦ ‖x k‖) atTop (𝓝 1) := by
    rw [show (fun k ↦ ‖x k‖) = fun k ↦ 1 + (1 / 2 : ℝ) ^ k from
      funext fun k ↦ Real.norm_of_nonneg (by linarith [hx_ge k])]
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  refine ⟨hcomp, fun k ↦ isCauchyDecrease_cauchyPoint (B k) (x k) (hΔ_pos k).le, hratio,
    fun k ↦ ⟨hnext k, hL_lt k⟩, hsum, htend_one.liminf_eq, fun ht0 ↦ ?_⟩
  have h10 := tendsto_nhds_unique htend_one ht0; norm_num at h10

/-- **Sharpness counterexample (unbounded sublevel set / unbounded-below objective)**: for
`L t = t` on `ℝ` with `B k = 0`, `x k = -k`, `s k = -1`, `Δ k = 1`, `IsTrustRegionSequence` holds
with globally `0`-Lipschitz gradient, yet `{t | L t ≤ L (x 0)}` is unbounded, `L ∘ x` is not
bounded below, and `‖∇ L (x k)‖ = 1` does not converge to `0`. -/
theorem trustRegion_unbounded_sublevel_counterexample :
    let L : ℝ → ℝ := id; let g : ℝ → ℝ := fun _ ↦ 1; let B : ℕ → (ℝ →L[ℝ] ℝ) := fun _ ↦ 0
    let x : ℕ → ℝ := fun k ↦ -(k : ℝ); let s : ℕ → ℝ := fun _ ↦ -1; let Δ : ℕ → ℝ := fun _ ↦ 1
    IsTrustRegionSequence L g B x s Δ (1 / 2) 1 (1 / 8) (1 / 4) (1 / 4) (1 / 2) 1 ∧
      LipschitzWith 0 g ∧ (∀ t : ℝ, HasGradientAt L (g t) t) ∧
      ¬ Bornology.IsBounded {t : ℝ | L t ≤ L (x 0)} ∧ ¬ BddBelow (Set.range (fun k ↦ L (x k))) ∧
      (∀ k : ℕ, ‖g (x k)‖ = 1) ∧ ¬ Tendsto (fun k ↦ ‖g (x k)‖) atTop (𝓝 0) := by
  intro L g B x s Δ
  have hTR : IsTrustRegionSequence L g B x s Δ (1 / 2) 1 (1 / 8) (1 / 4) (1 / 4) (1 / 2) 1 :=
    ⟨by norm_num, zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, zero_lt_one, zero_lt_one, fun _ ↦ by simp [B], fun _ ↦ by simp [s, Δ],
      fun _ ↦ by simp only [g, B, s, Δ, trustRegionPred_apply, zero_apply]; norm_num,
      fun _ ↦ Or.inl ⟨by simp only [x, Nat.cast_add, Nat.cast_one, s]; ring,
        by simp only [g, B, s, trustRegionPred_apply, zero_apply]; norm_num,
        by simp only [L, g, B, x, s, trustRegionPred_apply, zero_apply, id_eq]; norm_num⟩,
      fun _ _ hlt ↦ by
        exfalso; simp only [L, g, B, x, s, trustRegionPred_apply, zero_apply, id_eq] at hlt
        norm_num at hlt,
      fun _ _ _ ↦ le_rfl, fun _ hp ↦ by
        exfalso; simp only [g, B, s, trustRegionPred_apply, zero_apply] at hp; norm_num at hp⟩
  have hnot_bdd_sub : ¬ Bornology.IsBounded {t : ℝ | L t ≤ L (x 0)} := fun h ↦ by
    obtain ⟨R, hR⟩ := h.subset_closedBall (0 : ℝ); obtain ⟨k, hk⟩ := exists_nat_gt (|R| + 1)
    have hball := hR (show L (-(k : ℝ)) ≤ L (x 0) by simp [L, x])
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg k)] at hball; linarith [le_abs_self R]
  have hnot_bdd_below : ¬ BddBelow (Set.range (fun k ↦ L (x k))) := fun ⟨M, hM⟩ ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt (-M + 1); have hle : M ≤ -(k : ℝ) := hM ⟨k, rfl⟩; linarith
  have hg1 : ∀ k : ℕ, ‖g (x k)‖ = 1 := fun _ ↦ by simp [g]
  refine ⟨hTR, LipschitzWith.const 1, fun t ↦ (hasDerivAt_id t).hasGradientAt,
    hnot_bdd_sub, hnot_bdd_below, hg1, fun ht ↦ ?_⟩
  simp only [hg1] at ht; have h10 := tendsto_nhds_unique tendsto_const_nhds ht; norm_num at h10

end Witnesses
end Optimization
