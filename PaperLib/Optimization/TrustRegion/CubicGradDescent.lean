/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.TrustRegion.CubicSubproblem
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Probability.Distributions.Arcsine.Cdf
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Gradient Descent Subsolver for Cubic Regularization and Uniform Sphere Anti-Concentration

Gradient descent analysis on cubic-regularized quadratic models (Carmon and Duchi 2019;
Tripuraneni, Stern, Jin, Regier, and Jordan 2018), together with quantitative small-ball
anti-concentration for linear observables on the uniform sphere in dimension `d ≥ 2`:

- **Gradient descent recursion & Cauchy step**: `Optimization.cubicGdStep`,
  `Optimization.cubicGdIter`, `Optimization.cubicCauchyRadius`, `Optimization.cubicCauchyStep`,
  and exact model-value / large-gradient radius lower bounds.
- **Carmon–Duchi invariants**: ball confinement `‖s_k‖ ≤ ‖sStar‖`, positive alignment
  `0 ≤ ⟪s_k, sStar⟫_ℝ`, per-step decrease, objective antitonicity, and monotonicity along any
  minimum eigenvector direction starting from `s_0 = 0` under `η * (‖H‖ + M * ‖sStar‖) ≤ 1 / 4`.
- **Star-convexity and unified convergence rate**:
  `Optimization.inner_cubicModelGrad_sub_isMinOn_ge`, two-phase `2 * γ * ‖sStar‖ ^ 2` convergence
  `Optimization.cubicModel_cubicGdIter_sub_min_le`, and `O(B / (η * ε ^ 2))` gradient stationarity
  `Optimization.exists_cubicGdIter_norm_grad_le`.
- **Uniform sphere anti-concentration**: `Optimization.uniformSphereMeasure_abs_inner_sub_le`
  bounding the probability of `|⟪v, u⟫_ℝ - a| < δ ^ 2 / (2 * √d)` by `ENNReal.ofReal δ`.
- **Non-vacuity witnesses**: `Optimization.exists_cubicGdIter_euclideanTwo_witness` and
  `Optimization.uniformSphereMeasure_abs_inner_sub_le_witness`.
-/

public section

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Topology

namespace Optimization

/-! ### Gradient Descent Recursion on the Cubic Model -/

section GradDescentDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One gradient descent step `s ↦ s - η • cubicModelGrad g H M s` on the cubic-regularized
quadratic model. -/
def cubicGdStep (g : E) (H : E →L[ℝ] E) (M η : ℝ) (s : E) : E :=
  s - η • cubicModelGrad g H M s

/-- Defining formula for `Optimization.cubicGdStep`. -/
theorem cubicGdStep_def (g : E) (H : E →L[ℝ] E) (M η : ℝ) (s : E) :
    cubicGdStep g H M η s = s - η • cubicModelGrad g H M s := by rw [cubicGdStep]

/-- Gradient descent iterate sequence on `cubicRegModel g H M` starting from `s₀` with
stepsize `η`. -/
def cubicGdIter (g : E) (H : E →L[ℝ] E) (M η : ℝ) (s₀ : E) : ℕ → E
  | 0 => s₀
  | k + 1 => cubicGdStep g H M η (cubicGdIter g H M η s₀ k)

/-- Defining recursion for `Optimization.cubicGdIter`. -/
theorem cubicGdIter_def (g : E) (H : E →L[ℝ] E) (M η : ℝ) (s₀ : E) (k : ℕ) :
    cubicGdIter g H M η s₀ k = Nat.rec s₀ (fun _ s ↦ cubicGdStep g H M η s) k := by
  induction k with
  | zero => simp [cubicGdIter]
  | succ n ih => simp [cubicGdIter, ih]

@[simp]
theorem cubicGdIter_zero (g : E) (H : E →L[ℝ] E) (M η : ℝ) (s₀ : E) :
    cubicGdIter g H M η s₀ 0 = s₀ := by rw [cubicGdIter]

@[simp]
theorem cubicGdIter_succ (g : E) (H : E →L[ℝ] E) (M η : ℝ) (s₀ : E) (k : ℕ) :
    cubicGdIter g H M η s₀ (k + 1) = cubicGdStep g H M η (cubicGdIter g H M η s₀ k) := by
  rw [cubicGdIter]

end GradDescentDefs

/-! ### Cauchy Step Closed-Form Bound -/

section CauchyStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive closed-form Cauchy radius minimizing `t ↦ cubicRegModel g H M (-(t / ‖g‖) • g)` over
`t ≥ 0`. -/
def cubicCauchyRadius (g : E) (H : E →L[ℝ] E) (M : ℝ) : ℝ :=
  -(⟪g, H g⟫_ℝ / (M * ‖g‖ ^ 2)) +
    Real.sqrt ((⟪g, H g⟫_ℝ / (M * ‖g‖ ^ 2)) ^ 2 + 2 * ‖g‖ / M)

/-- Defining formula for `Optimization.cubicCauchyRadius`. -/
theorem cubicCauchyRadius_def (g : E) (H : E →L[ℝ] E) (M : ℝ) :
    cubicCauchyRadius g H M = -(⟪g, H g⟫_ℝ / (M * ‖g‖ ^ 2)) +
      Real.sqrt ((⟪g, H g⟫_ℝ / (M * ‖g‖ ^ 2)) ^ 2 + 2 * ‖g‖ / M) := by rw [cubicCauchyRadius]

/-- Closed-form Cauchy step `-(cubicCauchyRadius g H M / ‖g‖) • g` along the negative gradient ray
for the cubic-regularized quadratic model. -/
def cubicCauchyStep (g : E) (H : E →L[ℝ] E) (M : ℝ) : E :=
  -(cubicCauchyRadius g H M / ‖g‖) • g

/-- Defining formula for `Optimization.cubicCauchyStep`. -/
theorem cubicCauchyStep_def (g : E) (H : E →L[ℝ] E) (M : ℝ) :
    cubicCauchyStep g H M = -(cubicCauchyRadius g H M / ‖g‖) • g := by rw [cubicCauchyStep]

/-- When `0 < M` and `g ≠ 0`, the closed-form Cauchy radius is strictly positive. -/
theorem cubicCauchyRadius_pos {g : E} (H : E →L[ℝ] E) {M : ℝ} (hM : 0 < M) (hg : g ≠ 0) :
    0 < cubicCauchyRadius g H M := by
  rw [cubicCauchyRadius_def]
  set q : ℝ := ⟪g, H g⟫_ℝ / (M * ‖g‖ ^ 2)
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hlt : |q| < Real.sqrt (q ^ 2 + 2 * ‖g‖ / M) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg q) (by linarith [show 0 < 2 * ‖g‖ / M by positivity])
  linarith [le_abs_self q]

/-- When `0 < M` and `g ≠ 0`, the norm of `cubicCauchyStep g H M` equals
`cubicCauchyRadius g H M`. -/
theorem norm_cubicCauchyStep {g : E} (H : E →L[ℝ] E) {M : ℝ} (hM : 0 < M) (hg : g ≠ 0) :
    ‖cubicCauchyStep g H M‖ = cubicCauchyRadius g H M := by
  have hr : 0 < cubicCauchyRadius g H M := cubicCauchyRadius_pos H hM hg
  rw [cubicCauchyStep_def, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (div_pos hr (norm_pos_iff.mpr hg)), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hg)]

/-- Exact value of the cubic model at the Cauchy step when `0 < M` and `g ≠ 0`. -/
theorem cubicModel_cubicCauchyStep_eq {g : E} (H : E →L[ℝ] E) {M : ℝ} (hM : 0 < M) (hg : g ≠ 0) :
    cubicRegModel g H M (cubicCauchyStep g H M) =
      -(1 / 2) * ‖g‖ * cubicCauchyRadius g H M - (M / 12) * cubicCauchyRadius g H M ^ 3 := by
  set r : ℝ := cubicCauchyRadius g H M
  have hr : 0 < r := cubicCauchyRadius_pos H hM hg
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  set q : ℝ := ⟪g, H g⟫_ℝ / (M * ‖g‖ ^ 2)
  have hsq_root : (r + q) ^ 2 = q ^ 2 + 2 * ‖g‖ / M := by
    rw [show r + q = Real.sqrt (q ^ 2 + 2 * ‖g‖ / M) by simp [r, q, cubicCauchyRadius_def],
      Real.sq_sqrt (by positivity)]
  have hquad : M * r ^ 2 + 2 * M * q * r = 2 * ‖g‖ := by
    have h1 : r ^ 2 + 2 * q * r = 2 * ‖g‖ / M := by
      linarith [show (r + q) ^ 2 = r ^ 2 + 2 * q * r + q ^ 2 by ring]
    linarith [congrArg (M * ·) h1, mul_div_cancel₀ (2 * ‖g‖) (ne_of_gt hM)]
  have hHg : ⟪H g, g⟫_ℝ = M * ‖g‖ ^ 2 * q := by
    rw [real_inner_comm]; dsimp [q]
    have hden : M * ‖g‖ ^ 2 ≠ 0 := by positivity
    field_simp [hden]
  rw [cubicCauchyStep_def, cubicModel_smul, real_inner_self_eq_norm_sq, hHg,
    show |-(r / ‖g‖)| = r / ‖g‖ by rw [abs_neg, abs_of_pos (div_pos hr hgn)]]
  field_simp [ne_of_gt hgn]; nlinarith [hquad]

/-- Large-gradient lower bound on the Cauchy radius: if `0 < M`, `0 < L`, `‖H‖ ≤ β`,
`β ≤ (201 / 200) * L`, and `L ^ 2 / M ≤ ‖g‖`, then
`(7 / 10) * (L / M) ≤ cubicCauchyRadius g H M`. -/
theorem cubicCauchyRadius_ge_of_norm_ge {g : E} {H : E →L[ℝ] E} {M L β : ℝ}
    (hM : 0 < M) (hL : 0 < L) (hH : ‖H‖ ≤ β) (hβ : β ≤ (201 / 200) * L)
    (hg : L ^ 2 / M ≤ ‖g‖) :
    (7 / 10) * (L / M) ≤ cubicCauchyRadius g H M := by
  have hg_pos : 0 < ‖g‖ := lt_of_lt_of_le (by positivity) hg
  set q : ℝ := ⟪g, H g⟫_ℝ / (M * ‖g‖ ^ 2)
  have hq_le : q ≤ (201 / 200) * (L / M) := by
    have hinner : ⟪g, H g⟫_ℝ ≤ (201 / 200) * L * ‖g‖ ^ 2 := by
      calc ⟪g, H g⟫_ℝ ≤ ‖g‖ * ‖H g‖ := real_inner_le_norm g (H g)
        _ ≤ ‖g‖ * (‖H‖ * ‖g‖) := mul_le_mul_of_nonneg_left (H.le_opNorm g) (norm_nonneg g)
        _ = ‖H‖ * ‖g‖ ^ 2 := by ring
        _ ≤ β * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_right hH (sq_nonneg ‖g‖)
        _ ≤ ((201 / 200) * L) * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_right hβ (sq_nonneg ‖g‖)
    dsimp [q]; rw [div_le_iff₀ (by positivity)]
    exact hinner.trans_eq (by field_simp [ne_of_gt hM])
  have h2g : 2 * (L / M) ^ 2 ≤ 2 * ‖g‖ / M := by
    have h1 : L ^ 2 ≤ ‖g‖ * M := (div_le_iff₀ hM).mp hg
    rw [le_div_iff₀ hM, show 2 * (L / M) ^ 2 * M = 2 * L ^ 2 / M by field_simp [ne_of_gt hM],
      div_le_iff₀ hM]
    nlinarith
  set t : ℝ := (7 / 10) * (L / M)
  have ht_pos : 0 < t := by positivity
  suffices hsq : (t + q) ^ 2 ≤ q ^ 2 + 2 * ‖g‖ / M by
    have hle : t + q ≤ Real.sqrt (q ^ 2 + 2 * ‖g‖ / M) :=
      (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_le_sqrt hsq)
    rw [cubicCauchyRadius_def]; linarith
  have hmul := mul_le_mul_of_nonneg_left hq_le (by positivity : 0 ≤ 2 * t)
  dsimp [t] at hmul ⊢
  nlinarith [sq_pos_of_pos (div_pos hL hM)]

end CauchyStep

/-! ### Carmon–Duchi Norm and Sign-Alignment Invariant -/

section CarmonDuchiInvariant

/-- Single-crossing invariant on `[0, B]` for the Carmon–Duchi residual polynomials `δ_k(a)`:
`δ` is bounded above by `1` on `[0, B]`, nonnegative values decrease to the right, and negative
values persist to the right. -/
private def IsSingleCrossingOn (B : ℝ) (δ : ℝ → ℝ) : Prop :=
  (∀ a : ℝ, 0 ≤ a → a ≤ B → δ a ≤ 1) ∧
    (∀ a₁ a₂ : ℝ, 0 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ B → 0 ≤ δ a₁ → δ a₂ ≤ δ a₁) ∧
    (∀ a₁ a₂ : ℝ, 0 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ B → δ a₁ < 0 → δ a₂ ≤ 0)

/-- One Carmon–Duchi residual update `δ'(a) = (1 - η * a + η * c) * δ(a) - η * c` preserves
`IsSingleCrossingOn B` whenever `0 < η`, `0 ≤ c ≤ B`, and `η * B ≤ 1 / 4`. -/
private lemma isSingleCrossingOn_step {B η c : ℝ} {δ : ℝ → ℝ}
    (hη : 0 < η) (hc0 : 0 ≤ c) (hcB : c ≤ B) (hηB : η * B ≤ 1 / 4)
    (hSC : IsSingleCrossingOn B δ) :
    IsSingleCrossingOn B (fun a ↦ (1 - η * a + η * c) * δ a - η * c) := by
  rcases hSC with ⟨hhi_all, hanti, hneg_persist⟩
  let δ' : ℝ → ℝ := fun a ↦ (1 - η * a + η * c) * δ a - η * c
  have hηc : 0 ≤ η * c := mul_nonneg (le_of_lt hη) hc0
  have hηc_le : η * c ≤ 1 / 4 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro a ha0 haB
    have hhi := hhi_all a ha0 haB
    have hηa : 0 ≤ η * a := mul_nonneg (le_of_lt hη) ha0
    have hηa_le : η * a ≤ 1 / 4 := by nlinarith
    have hcoef_pos : 0 ≤ 1 - η * a + η * c := by linarith
    dsimp [δ']; linarith [mul_le_mul_of_nonneg_left hhi hcoef_pos]
  · intro a₁ a₂ ha₁ ha₁₂ ha₂B hδ'a₁
    have hηa₁_le : η * a₁ ≤ 1 / 4 := by nlinarith
    have hηa₂_le : η * a₂ ≤ 1 / 4 := by nlinarith
    have hcoef₁_pos : 0 < 1 - η * a₁ + η * c := by linarith
    have hcoef₂_nonneg : 0 ≤ 1 - η * a₂ + η * c := by linarith
    have hδa₁_nonneg : 0 ≤ δ a₁ := by
      dsimp [δ'] at hδ'a₁; exact nonneg_of_mul_nonneg_right (by linarith) hcoef₁_pos
    have hδ_le : δ a₂ ≤ δ a₁ := hanti a₁ a₂ ha₁ ha₁₂ ha₂B hδa₁_nonneg
    have hcoef_le : 1 - η * a₂ + η * c ≤ 1 - η * a₁ + η * c := by nlinarith
    dsimp [δ']
    linarith [mul_le_mul_of_nonneg_left hδ_le hcoef₂_nonneg,
      mul_le_mul_of_nonneg_right hcoef_le hδa₁_nonneg]
  · intro a₁ a₂ ha₁ ha₁₂ ha₂B hδ'a₁
    have hηa₁_le : η * a₁ ≤ 1 / 4 := by nlinarith
    have hηa₂_le : η * a₂ ≤ 1 / 4 := by nlinarith
    have hcoef₂_nonneg : 0 ≤ 1 - η * a₂ + η * c := by linarith
    by_cases hδa₁ : 0 ≤ δ a₁
    · have hδ_le : δ a₂ ≤ δ a₁ := hanti a₁ a₂ ha₁ ha₁₂ ha₂B hδa₁
      have hcoef_le : 1 - η * a₂ + η * c ≤ 1 - η * a₁ + η * c := by nlinarith
      dsimp [δ'] at hδ'a₁ ⊢
      linarith [mul_le_mul_of_nonneg_left hδ_le hcoef₂_nonneg,
        mul_le_mul_of_nonneg_right hcoef_le hδa₁]
    · push Not at hδa₁
      have hδa₂ : δ a₂ ≤ 0 := hneg_persist a₁ a₂ ha₁ ha₁₂ ha₂B hδa₁
      dsimp [δ']; linarith [mul_nonpos_of_nonneg_of_nonpos hcoef₂_nonneg hδa₂]

/-- Any function satisfying `IsSingleCrossingOn B δ` admits a crossing threshold `τ ∈ [0, B]`
such that `(a - τ) * δ(a) ≤ 0` for all `a ∈ [0, B]`. -/
private lemma exists_crossing_of_isSingleCrossingOn {B : ℝ} (hB : 0 ≤ B) {δ : ℝ → ℝ}
    (hSC : IsSingleCrossingOn B δ) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ B ∧ ∀ a : ℝ, 0 ≤ a → a ≤ B → (a - τ) * δ a ≤ 0 := by
  rcases hSC with ⟨_, _, hneg_persist⟩
  let N : Set ℝ := {x : ℝ | 0 ≤ x ∧ x ≤ B ∧ δ x < 0}
  by_cases hN : N.Nonempty
  · have hN_bdd : BddBelow N := ⟨0, fun x hx ↦ hx.1⟩
    let τ : ℝ := sInf N
    rcases hN with ⟨x₀, hx₀⟩
    refine ⟨τ, le_csInf ⟨x₀, hx₀⟩ fun x hx ↦ hx.1, (csInf_le hN_bdd hx₀).trans hx₀.2.1,
      fun a ha0 haB ↦ ?_⟩
    rcases lt_trichotomy a τ with haτ | rfl | hτa
    · have hδa : 0 ≤ δ a := by
        by_contra hlt; push Not at hlt
        exact not_le_of_gt haτ (csInf_le hN_bdd ⟨ha0, haB, hlt⟩)
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr haτ.le) hδa
    · simp
    · obtain ⟨x, hxN, hxa⟩ := exists_lt_of_csInf_lt ⟨x₀, hx₀⟩ hτa
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hτa.le)
        (hneg_persist x a hxN.1 hxa.le haB hxN.2.2)
  · rw [Set.not_nonempty_iff_eq_empty] at hN
    refine ⟨B, hB, le_rfl, fun a ha0 haB ↦ ?_⟩
    have hδa : 0 ≤ δ a := by
      by_contra hlt; push Not at hlt
      have haN : a ∈ N := ⟨ha0, haB, hlt⟩
      rwa [hN] at haN
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr haB) hδa

/-- Coordinatewise quadratic step bound for Carmon–Duchi Lemma 2.2: for `a, τ ∈ [0, B]`, `0 < η`,
`0 ≤ c`, `η * B ≤ 1 / 4`, `0 ≤ x`, `0 ≤ y`, and `(a - τ) * (x - y) ≤ 0`, setting
`y' = y + η * (a * (x - y) + c * y)` satisfies
`x ^ 2 - y' ^ 2 ≥ (1 - η * τ) * (x ^ 2 - y ^ 2) - (2 * η * c + 2 * η ^ 2 * c ^ 2) * y ^ 2`. -/
private lemma coord_sq_sub_step_ge {B η c τ a x y : ℝ}
    (hη : 0 < η) (ha0 : 0 ≤ a) (haB : a ≤ B)
    (hηB : η * B ≤ 1 / 4) (hx : 0 ≤ x) (hy : 0 ≤ y) (hcross : (a - τ) * (x - y) ≤ 0) :
    (1 - η * τ) * (x ^ 2 - y ^ 2) - (2 * η * c + 2 * η ^ 2 * c ^ 2) * y ^ 2 ≤
      x ^ 2 - (y + η * (a * (x - y) + c * y)) ^ 2 := by
  have hηa : η * a ≤ 1 / 4 := by nlinarith
  have hsq : (a * (x - y) + c * y) ^ 2 ≤ 2 * a ^ 2 * (x - y) ^ 2 + 2 * c ^ 2 * y ^ 2 := by
    nlinarith [sq_nonneg (a * (x - y) - c * y)]
  have hdiff_ge :
      x ^ 2 - (y + η * (a * (x - y) + c * y)) ^ 2 ≥
        x ^ 2 - y ^ 2 - 2 * η * y * (a * (x - y) + c * y) -
          η ^ 2 * (2 * a ^ 2 * (x - y) ^ 2 + 2 * c ^ 2 * y ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg η)
    linarith [show (y + η * (a * (x - y) + c * y)) ^ 2 =
      y ^ 2 + 2 * η * y * (a * (x - y) + c * y) + η ^ 2 * (a * (x - y) + c * y) ^ 2 by ring]
  have halg :
      (x ^ 2 - y ^ 2 - 2 * η * y * (a * (x - y) + c * y) -
          η ^ 2 * (2 * a ^ 2 * (x - y) ^ 2 + 2 * c ^ 2 * y ^ 2)) -
        ((1 - η * τ) * (x ^ 2 - y ^ 2) - (2 * η * c + 2 * η ^ 2 * c ^ 2) * y ^ 2) =
        -(η * (x + y)) * ((a - τ) * (x - y)) + η * a * (1 - 2 * η * a) * (y - x) ^ 2 := by
    ring
  have hterm1 : 0 ≤ -(η * (x + y)) * ((a - τ) * (x - y)) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) hcross
  have hterm2 : 0 ≤ η * a * (1 - 2 * η * a) * (y - x) ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Core Carmon–Duchi spectral invariant: every gradient descent iterate starting at `0` stays
inside the ball `‖s_k‖ ≤ ‖sStar‖`, satisfies `0 ≤ ⟪s_k, sStar⟫_ℝ`, and along any unit minimum
eigenvector `u₁` with `⟪g, u₁⟫_ℝ ≤ 0` satisfies `0 ≤ ⟪s_k, u₁⟫_ℝ` and
`(lam₁ + M / 2 * ‖sStar‖) * ⟪s_k, u₁⟫_ℝ ≤ |⟪g, u₁⟫_ℝ|`. -/
private theorem cubicGdIter_spectral_invariant [FiniteDimensional ℝ E]
    {g : E} {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {M : ℝ} (hM : 0 < M) {sStar : E} (hmin : IsMinOn (cubicRegModel g H M) Set.univ sStar)
    {η : ℝ} (hη0 : 0 < η) (hη : η * (‖H‖ + M * ‖sStar‖) ≤ 1 / 4) :
    (∀ k : ℕ, ‖cubicGdIter g H M η 0 k‖ ≤ ‖sStar‖ ∧
      0 ≤ ⟪cubicGdIter g H M η 0 k, sStar⟫_ℝ) ∧
    (∀ (u₁ : E) (lam₁ : ℝ), ‖u₁‖ = 1 → H u₁ = lam₁ • u₁ →
      (∀ v : E, lam₁ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) → ⟪g, u₁⟫_ℝ ≤ 0 →
      ∀ k : ℕ, 0 ≤ ⟪cubicGdIter g H M η 0 k, u₁⟫_ℝ ∧
        (lam₁ + (M / 2) * ‖sStar‖) * ⟪cubicGdIter g H M η 0 k, u₁⟫_ℝ ≤ |⟪g, u₁⟫_ℝ|) := by
  classical
  set R : ℝ := ‖sStar‖
  set B : ℝ := ‖H‖ + M * R
  have hR0 : 0 ≤ R := norm_nonneg sStar
  have hB0 : 0 ≤ B := by positivity
  let d : ℕ := Module.finrank ℝ E
  have hd : Module.finrank ℝ E = d := rfl
  let b₀ : OrthonormalBasis (Fin d) ℝ E := hH.eigenvectorBasis hd
  let lam : Fin d → ℝ := hH.eigenvalues hd
  let bVec : Fin d → E := fun i ↦
    if ⟪g, b₀ i⟫_ℝ < 0 then b₀ i
    else if 0 < ⟪g, b₀ i⟫_ℝ then -b₀ i
    else if 0 ≤ ⟪sStar, b₀ i⟫_ℝ then b₀ i else -b₀ i
  have hb_orth : Orthonormal ℝ bVec :=
    b₀.orthonormal.orthonormal_of_forall_eq_or_eq_neg fun i ↦ by dsimp [bVec]; split_ifs <;> simp
  let bBas : Module.Basis (Fin d) ℝ E :=
    Module.Basis.mk hb_orth.linearIndependent (by
      rw [top_le_iff]
      exact Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card hb_orth.linearIndependent).trans (by simp [d])))
  let b : OrthonormalBasis (Fin d) ℝ E := bBas.toOrthonormalBasis (by simpa [bBas] using hb_orth)
  have hb_apply : ∀ i : Fin d, b i = bVec i := fun i ↦ by simp [b, bBas]
  have hb_eig : ∀ i : Fin d, H (b i) = lam i • b i := fun i ↦ by
    have h0 : H (b₀ i) = lam i • b₀ i := hH.apply_eigenvectorBasis hd i
    rw [hb_apply]; dsimp [bVec]; split_ifs <;> simp [h0, smul_neg]
  have hb_g_nonpos : ∀ i : Fin d, ⟪g, b i⟫_ℝ ≤ 0 := fun i ↦ by
    rw [hb_apply]; dsimp [bVec]; split_ifs with h1 h2
    · exact h1.le
    · rw [inner_neg_right]; linarith
    · linarith
    · rw [inner_neg_right]; linarith
  have hb_g_abs : ∀ i : Fin d, -⟪g, b i⟫_ℝ = |⟪g, b i⟫_ℝ| := fun i ↦
    (abs_of_nonpos (hb_g_nonpos i)).symm
  let a : Fin d → ℝ := fun i ↦ lam i + (M / 2) * R
  have ha_nonneg : ∀ i : Fin d, 0 ≤ a i := fun i ↦ by
    have hpsd := inner_hess_add_half_mul_norm_nonneg_of_isMinOn hH hmin (b i)
    rw [hb_eig i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one i,
      one_pow, mul_one] at hpsd
    dsimp [a, R]; linarith
  have ha_le_B : ∀ i : Fin d, a i ≤ B := fun i ↦ by
    have hnorm1 : ‖b i‖ = 1 := b.norm_eq_one i
    have hlam_le : lam i ≤ ‖H‖ := by
      have h1 : ⟪H (b i), b i⟫_ℝ = lam i := by
        rw [hb_eig i, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm1, one_pow, mul_one]
      calc lam i = ⟪H (b i), b i⟫_ℝ := h1.symm
        _ ≤ ‖H (b i)‖ * ‖b i‖ := real_inner_le_norm _ _
        _ ≤ (‖H‖ * ‖b i‖) * ‖b i‖ := mul_le_mul_of_nonneg_right (H.le_opNorm (b i)) (norm_nonneg _)
        _ = ‖H‖ := by rw [hnorm1]; ring
    dsimp [a, B]; nlinarith [hM, hR0]
  have hsStar_eq : ∀ i : Fin d, a i * ⟪sStar, b i⟫_ℝ = |⟪g, b i⟫_ℝ| := fun i ↦ by
    have h0 : ⟪cubicModelGrad g H M sStar, b i⟫_ℝ = 0 := by
      rw [cubicModelGrad_eq_zero_of_isMinOn hH hmin, inner_zero_left]
    have hsym : ⟪H sStar, b i⟫_ℝ = lam i * ⟪sStar, b i⟫_ℝ := by
      have h1 : ⟪H sStar, b i⟫_ℝ = ⟪sStar, H (b i)⟫_ℝ := hH sStar (b i)
      rw [h1, hb_eig i, real_inner_smul_right]
    rw [cubicModelGrad_def, inner_add_left, inner_add_left, real_inner_smul_left, hsym] at h0
    exact (show a i * ⟪sStar, b i⟫_ℝ = -⟪g, b i⟫_ℝ by dsimp [a, R]; linarith).trans (hb_g_abs i)
  have hsStar_coord_nonneg : ∀ i : Fin d, 0 ≤ ⟪sStar, b i⟫_ℝ := fun i ↦ by
    by_cases hai : a i = 0
    · have hg_bi : ⟪g, b i⟫_ℝ = 0 := abs_eq_zero.mp (by rw [← hsStar_eq i, hai, zero_mul])
      have hg_b0 : ⟪g, b₀ i⟫_ℝ = 0 := by
        rw [hb_apply] at hg_bi; dsimp [bVec] at hg_bi; split_ifs at hg_bi <;> simp_all
      rw [hb_apply]; dsimp [bVec]
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
      split_ifs with hs0
      · exact hs0
      · rw [inner_neg_right]; linarith
    · exact nonneg_of_mul_nonneg_right (by rw [hsStar_eq i]; exact abs_nonneg _)
        (lt_of_le_of_ne (ha_nonneg i) (Ne.symm hai))
  let sSeq : ℕ → E := cubicGdIter g H M η 0
  let cSeq : ℕ → ℝ := fun k ↦ (M / 2) * (R - ‖sSeq k‖)
  let qSeq : ℕ → ℝ → ℝ :=
    Nat.rec (fun _ ↦ 0) (fun k q x ↦ (1 - η * (x - cSeq k)) * q x + η)
  let δSeq : ℕ → ℝ → ℝ := fun k x ↦ 1 - x * qSeq k x
  have hδ_rec : ∀ k : ℕ, ∀ x : ℝ,
      δSeq (k + 1) x = (1 - η * x + η * cSeq k) * δSeq k x - η * cSeq k := fun k x ↦ by
    dsimp [δSeq, qSeq]; ring
  have hs_step_eig : ∀ (k : ℕ) (u : E) (lamu : ℝ),
      H u = lamu • u → ⟪g, u⟫_ℝ ≤ 0 →
      ⟪sSeq (k + 1), u⟫_ℝ =
        (1 - η * (lamu + M / 2 * ‖sSeq k‖)) * ⟪sSeq k, u⟫_ℝ + η * |⟪g, u⟫_ℝ| := by
    intro k u lamu hu hgu
    have hstep : sSeq (k + 1) = sSeq k - η • cubicModelGrad g H M (sSeq k) := by
      simp [sSeq, cubicGdStep_def]
    have hsym : ⟪H (sSeq k), u⟫_ℝ = lamu * ⟪sSeq k, u⟫_ℝ := by
      have h1 : ⟪H (sSeq k), u⟫_ℝ = ⟪sSeq k, H u⟫_ℝ := hH (sSeq k) u
      rw [h1, hu, real_inner_smul_right]
    have habs : -⟪g, u⟫_ℝ = |⟪g, u⟫_ℝ| := (abs_of_nonpos hgu).symm
    rw [hstep, inner_sub_left, real_inner_smul_left, cubicModelGrad_def,
      inner_add_left, inner_add_left, real_inner_smul_left, hsym]
    linear_combination η * habs
  have hs_step_coord : ∀ k : ℕ, ∀ i : Fin d,
      ⟪sSeq (k + 1), b i⟫_ℝ =
        ⟪sSeq k, b i⟫_ℝ +
          η * (a i * (⟪sStar, b i⟫_ℝ - ⟪sSeq k, b i⟫_ℝ) + cSeq k * ⟪sSeq k, b i⟫_ℝ) := by
    intro k i
    rw [hs_step_eig k (b i) (lam i) (hb_eig i) (hb_g_nonpos i),
      show lam i + M / 2 * ‖sSeq k‖ = a i - cSeq k by dsimp [a, cSeq, R]; ring]
    linear_combination η * (hsStar_eq i).symm
  have hs_eig_q : ∀ (k : ℕ) (u : E) (lamu : ℝ),
      H u = lamu • u → ⟪g, u⟫_ℝ ≤ 0 →
      ⟪sSeq k, u⟫_ℝ = |⟪g, u⟫_ℝ| * qSeq k (lamu + (M / 2) * R) := by
    intro k u lamu hu hgu
    induction k with
    | zero => simp [sSeq, qSeq]
    | succ k ih =>
      rw [hs_step_eig k u lamu hu hgu, ih,
        show lamu + M / 2 * ‖sSeq k‖ = (lamu + (M / 2) * R) - cSeq k by dsimp [cSeq, R]; ring]
      dsimp [qSeq]; ring
  have hs_coord : ∀ k : ℕ, ∀ i : Fin d, ⟪sSeq k, b i⟫_ℝ = |⟪g, b i⟫_ℝ| * qSeq k (a i) :=
    fun k i ↦ hs_eig_q k (b i) (lam i) (hb_eig i) (hb_g_nonpos i)
  have hs_res : ∀ k : ℕ, ∀ i : Fin d,
      ⟪sStar, b i⟫_ℝ - ⟪sSeq k, b i⟫_ℝ = ⟪sStar, b i⟫_ℝ * δSeq k (a i) := fun k i ↦ by
    rw [hs_coord k i, ← hsStar_eq i]; dsimp [δSeq]; ring
  have hmain : ∀ k : ℕ,
      IsSingleCrossingOn B (δSeq k) ∧
        (∀ x : ℝ, 0 ≤ x → x ≤ B → 0 ≤ qSeq k x) ∧ ‖sSeq k‖ ≤ R := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨fun _ _ _ ↦ by simp [δSeq, qSeq], fun _ _ _ _ _ _ ↦ by simp [δSeq, qSeq],
        fun _ _ _ _ _ hlt ↦ by simp [δSeq, qSeq] at hlt; linarith⟩,
        fun _ _ _ ↦ by simp [qSeq], by simp [sSeq, hR0]⟩
    | succ k ih =>
      rcases ih with ⟨hSC_k, hq_k, hnorm_k⟩
      set r : ℝ := ‖sSeq k‖
      have hc0 : 0 ≤ cSeq k := mul_nonneg (by positivity) (sub_nonneg.mpr hnorm_k)
      have hcB : cSeq k ≤ B := by
        have hH0 : 0 ≤ ‖H‖ := norm_nonneg H
        have h1 : (M / 2) * (R - r) ≤ M * R := by nlinarith [norm_nonneg (sSeq k)]
        exact h1.trans (by dsimp [B]; linarith)
      have hSC_succ : IsSingleCrossingOn B (δSeq (k + 1)) := by
        simpa only [← hδ_rec k] using isSingleCrossingOn_step hη0 hc0 hcB hη hSC_k
      have hq_succ : ∀ x : ℝ, 0 ≤ x → x ≤ B → 0 ≤ qSeq (k + 1) x := by
        intro x hx0 hxB
        have hηx : η * x ≤ 1 / 4 := by nlinarith
        have hηc : 0 ≤ η * cSeq k := mul_nonneg hη0.le hc0
        dsimp [qSeq]; exact add_nonneg (mul_nonneg (by linarith) (hq_k x hx0 hxB)) hη0.le
      refine ⟨hSC_succ, hq_succ, ?_⟩
      obtain ⟨τ, hτ0, hτB, hτ_cross⟩ := exists_crossing_of_isSingleCrossingOn hB0 hSC_k
      have hcoord_ineq : ∀ i : Fin d,
          (1 - η * τ) * (⟪sStar, b i⟫_ℝ ^ 2 - ⟪sSeq k, b i⟫_ℝ ^ 2) -
              (2 * η * cSeq k + 2 * η ^ 2 * cSeq k ^ 2) * ⟪sSeq k, b i⟫_ℝ ^ 2 ≤
            ⟪sStar, b i⟫_ℝ ^ 2 - ⟪sSeq (k + 1), b i⟫_ℝ ^ 2 := by
        intro i
        have hy0 : 0 ≤ ⟪sSeq k, b i⟫_ℝ := by
          rw [hs_coord k i]; exact mul_nonneg (abs_nonneg _) (hq_k (a i) (ha_nonneg i) (ha_le_B i))
        have hcross_i : (a i - τ) * (⟪sStar, b i⟫_ℝ - ⟪sSeq k, b i⟫_ℝ) ≤ 0 := by
          rw [hs_res k i, ← mul_assoc, mul_comm (a i - τ) ⟪sStar, b i⟫_ℝ, mul_assoc]
          exact mul_nonpos_of_nonneg_of_nonpos (hsStar_coord_nonneg i)
            (hτ_cross (a i) (ha_nonneg i) (ha_le_B i))
        rw [hs_step_coord k i]
        exact coord_sq_sub_step_ge hη0 (ha_nonneg i) (ha_le_B i) hη
          (hsStar_coord_nonneg i) hy0 hcross_i
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcoord_ineq i
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, b.sum_sq_inner_left] at hsum
      have hr0 : 0 ≤ r := norm_nonneg _
      have hητ : η * τ ≤ 1 / 4 := by nlinarith
      have hηM : η * M * R ≤ 1 / 4 := by
        have h1 : M * R ≤ B := by dsimp [B]; linarith [norm_nonneg H]
        nlinarith
      have hηc_le_eighth : η * cSeq k ≤ 1 / 8 := by
        have h1 : η * cSeq k = (1 / 2) * (η * M * (R - r)) := by
          change η * ((M / 2) * (R - r)) = (1 / 2) * (η * M * (R - r)); ring
        linarith [mul_le_mul_of_nonneg_left (by linarith : R - r ≤ R) (by positivity : 0 ≤ η * M)]
      have hRr2 : 0 ≤ R ^ 2 - r ^ 2 := by nlinarith
      have h1 := mul_le_mul_of_nonneg_right (by linarith : 3 / 4 ≤ 1 - η * τ) hRr2
      have h2 : (2 * η * cSeq k + 2 * η ^ 2 * cSeq k ^ 2) * r ^ 2 ≤ (3 / 4) * (R ^ 2 - r ^ 2) := by
        set u : ℝ := η * cSeq k
        have hu0 : 0 ≤ u := mul_nonneg hη0.le hc0
        have hstep1 := mul_le_mul_of_nonneg_right (by nlinarith : 2 * u + 2 * u ^ 2 ≤ (9 / 4) * u)
          (sq_nonneg r)
        have hstep2 : ((9 / 4) * u) * r ^ 2 ≤ (3 / 4) * (R ^ 2 - r ^ 2) := by
          have hmul := mul_le_mul_of_nonneg_left (by nlinarith : 2 * r ^ 2 ≤ R * (R + r))
            (by positivity : 0 ≤ (9 / 16) * (η * M) * (R - r))
          have hlhs_eq : (9 / 16) * (η * M) * (R - r) * (2 * r ^ 2) = ((9 / 4) * u) * r ^ 2 := by
            change (9 / 16) * (η * M) * (R - r) * (2 * r ^ 2) =
              ((9 / 4) * (η * ((M / 2) * (R - r)))) * r ^ 2; ring
          have hrhs_eq : (9 / 16) * (η * M) * (R - r) * (R * (R + r)) =
              (9 / 16) * (η * M * R) * (R ^ 2 - r ^ 2) := by ring
          linarith [mul_le_mul_of_nonneg_right (by linarith : (9 / 16) * (η * M * R) ≤ 3 / 4) hRr2]
        rw [show 2 * η * cSeq k + 2 * η ^ 2 * cSeq k ^ 2 = 2 * u + 2 * u ^ 2 by dsimp [u]; ring]
        exact hstep1.trans hstep2
      have hsq_ge : 0 ≤ R ^ 2 - ‖sSeq (k + 1)‖ ^ 2 := by linarith
      nlinarith [norm_nonneg (sSeq (k + 1))]
  refine ⟨fun k ↦ ?_, fun u₁ lam₁ hu₁_norm hu₁_eig hlam₁_min hgu₁ k ↦ ?_⟩
  · obtain ⟨_, hq_k, hnorm_k⟩ := hmain k
    refine ⟨hnorm_k, ?_⟩
    rw [(b.sum_inner_mul_inner (sSeq k) sStar).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ congrArg (⟪sSeq k, b i⟫_ℝ * ·) (real_inner_comm sStar (b i)))]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hsStar_coord_nonneg i)
    rw [hs_coord k i]; exact mul_nonneg (abs_nonneg _) (hq_k (a i) (ha_nonneg i) (ha_le_B i))
  · obtain ⟨hSC_k, hq_k, hnorm_k⟩ := hmain k
    set a₁ : ℝ := lam₁ + (M / 2) * R
    have ha₁_nonneg : 0 ≤ a₁ := by
      have hpsd := inner_hess_add_half_mul_norm_nonneg_of_isMinOn hH hmin u₁
      rw [hu₁_eig, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₁_norm, one_pow, mul_one]
        at hpsd
      dsimp [a₁, R]; linarith
    have ha₁_le_B : a₁ ≤ B := by
      have hlam₁_le : lam₁ ≤ ‖H‖ := by
        have h1 : ⟪H u₁, u₁⟫_ℝ = lam₁ := by
          rw [hu₁_eig, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₁_norm, one_pow, mul_one]
        calc lam₁ = ⟪H u₁, u₁⟫_ℝ := h1.symm
          _ ≤ ‖H u₁‖ * ‖u₁‖ := real_inner_le_norm _ _
          _ ≤ (‖H‖ * ‖u₁‖) * ‖u₁‖ := mul_le_mul_of_nonneg_right (H.le_opNorm u₁) (norm_nonneg _)
          _ = ‖H‖ := by rw [hu₁_norm]; ring
      dsimp [a₁, B]; nlinarith [hM, hR0]
    have ha₁_le_ai : ∀ i : Fin d, a₁ ≤ a i := fun i ↦ by
      have hmin_i := hlam₁_min (b i)
      have hbi : ⟪H (b i), b i⟫_ℝ = lam i := by
        rw [hb_eig i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one i,
          one_pow, mul_one]
      rw [b.norm_eq_one i, one_pow, mul_one, hbi] at hmin_i; dsimp [a₁, a]; linarith
    have hsu₁_eq : ⟪sSeq k, u₁⟫_ℝ = |⟪g, u₁⟫_ℝ| * qSeq k a₁ :=
      hs_eig_q k u₁ lam₁ hu₁_eig hgu₁
    refine ⟨by rw [hsu₁_eq]; exact mul_nonneg (abs_nonneg _) (hq_k a₁ ha₁_nonneg ha₁_le_B), ?_⟩
    by_cases hδ₁ : 0 ≤ δSeq k a₁
    · have hq_bound : a₁ * qSeq k a₁ ≤ 1 := by dsimp [δSeq] at hδ₁; linarith
      rw [hsu₁_eq]
      calc a₁ * (|⟪g, u₁⟫_ℝ| * qSeq k a₁) = |⟪g, u₁⟫_ℝ| * (a₁ * qSeq k a₁) := by ring
        _ ≤ |⟪g, u₁⟫_ℝ| * 1 := mul_le_mul_of_nonneg_left hq_bound (abs_nonneg _)
        _ = |⟪g, u₁⟫_ℝ| := mul_one _
    · push Not at hδ₁
      have hge_star : ∀ i : Fin d, ⟪sStar, b i⟫_ℝ ≤ ⟪sSeq k, b i⟫_ℝ := fun i ↦ by
        have hres := hs_res k i
        have hprod := mul_nonpos_of_nonneg_of_nonpos (hsStar_coord_nonneg i)
          (hSC_k.2.2 a₁ (a i) ha₁_nonneg (ha₁_le_ai i) (ha_le_B i) hδ₁)
        linarith
      have hsq_ge_star : ∀ i : Fin d, ⟪sStar, b i⟫_ℝ ^ 2 ≤ ⟪sSeq k, b i⟫_ℝ ^ 2 := fun i ↦
        pow_le_pow_left₀ (hsStar_coord_nonneg i) (hge_star i) 2
      have hsum_le : ∑ i : Fin d, ⟪sSeq k, b i⟫_ℝ ^ 2 ≤ ∑ i : Fin d, ⟪sStar, b i⟫_ℝ ^ 2 := by
        rw [b.sum_sq_inner_left (sSeq k), b.sum_sq_inner_left sStar]
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm_k 2
      have hdiff_sum : ∑ i : Fin d, (⟪sSeq k, b i⟫_ℝ ^ 2 - ⟪sStar, b i⟫_ℝ ^ 2) = 0 := by
        have h1 : 0 ≤ ∑ i : Fin d, (⟪sSeq k, b i⟫_ℝ ^ 2 - ⟪sStar, b i⟫_ℝ ^ 2) :=
          Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hsq_ge_star i)
        rw [Finset.sum_sub_distrib] at h1 ⊢; linarith
      have h0_iff := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun j : Fin d ↦ ⟪sSeq k, b j⟫_ℝ ^ 2 - ⟪sStar, b j⟫_ℝ ^ 2)
        fun j _ ↦ sub_nonneg.mpr (hsq_ge_star j)).mp hdiff_sum
      have hcoord_eq : ∀ i : Fin d, ⟪sSeq k, b i⟫_ℝ = ⟪sStar, b i⟫_ℝ := fun i ↦ by
        have h0 := h0_iff i (Finset.mem_univ i)
        have hsk0 : 0 ≤ ⟪sSeq k, b i⟫_ℝ := le_trans (hsStar_coord_nonneg i) (hge_star i)
        nlinarith [hsStar_coord_nonneg i]
      have hs_eq_star : sSeq k = sStar := b.repr.injective <| by
        ext i; rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm, hcoord_eq i,
          real_inner_comm]
      have h0 : ⟪cubicModelGrad g H M sStar, u₁⟫_ℝ = 0 := by
        rw [cubicModelGrad_eq_zero_of_isMinOn hH hmin, inner_zero_left]
      have hsym : ⟪H sStar, u₁⟫_ℝ = lam₁ * ⟪sStar, u₁⟫_ℝ := by
        have h1 : ⟪H sStar, u₁⟫_ℝ = ⟪sStar, H u₁⟫_ℝ := hH sStar u₁
        rw [h1, hu₁_eig, real_inner_smul_right]
      have habs : -⟪g, u₁⟫_ℝ = |⟪g, u₁⟫_ℝ| := (abs_of_nonpos hgu₁).symm
      rw [cubicModelGrad_def, inner_add_left, inner_add_left, real_inner_smul_left, hsym] at h0
      change a₁ * ⟪sSeq k, u₁⟫_ℝ ≤ |⟪g, u₁⟫_ℝ|
      rw [hs_eq_star]; dsimp [a₁, R]; linarith

/-- Carmon–Duchi ball confinement invariant: starting from `0` with `0 < η` and
`η * (‖H‖ + M * ‖sStar‖) ≤ 1 / 4`, every gradient descent iterate stays inside the closed ball of
radius `‖sStar‖`. -/
theorem norm_cubicGdIter_le [FiniteDimensional ℝ E]
    {g : E} {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {M : ℝ} (hM : 0 < M) {sStar : E} (hmin : IsMinOn (cubicRegModel g H M) Set.univ sStar)
    {η : ℝ} (hη0 : 0 < η) (hη : η * (‖H‖ + M * ‖sStar‖) ≤ 1 / 4) (k : ℕ) :
    ‖cubicGdIter g H M η 0 k‖ ≤ ‖sStar‖ :=
  ((cubicGdIter_spectral_invariant hH hM hmin hη0 hη).1 k).1

/-- Carmon–Duchi positive alignment invariant: starting from `0` with `0 < η` and
`η * (‖H‖ + M * ‖sStar‖) ≤ 1 / 4`, every gradient descent iterate has nonnegative inner product
with `sStar`. -/
theorem inner_cubicGdIter_isMinOn_nonneg [FiniteDimensional ℝ E]
    {g : E} {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {M : ℝ} (hM : 0 < M) {sStar : E} (hmin : IsMinOn (cubicRegModel g H M) Set.univ sStar)
    {η : ℝ} (hη0 : 0 < η) (hη : η * (‖H‖ + M * ‖sStar‖) ≤ 1 / 4) (k : ℕ) :
    0 ≤ ⟪cubicGdIter g H M η 0 k, sStar⟫_ℝ :=
  ((cubicGdIter_spectral_invariant hH hM hmin hη0 hη).1 k).2

/-- Sufficient single-step objective decrease for gradient descent on `cubicRegModel g H M` starting
from `0` under `0 < η` and `η * (‖H‖ + M * ‖sStar‖) ≤ 1 / 4`. -/
theorem cubicModel_cubicGdIter_succ_le [FiniteDimensional ℝ E]
    {g : E} {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {M : ℝ} (hM : 0 < M) {sStar : E} (hmin : IsMinOn (cubicRegModel g H M) Set.univ sStar)
    {η : ℝ} (hη0 : 0 < η) (hη : η * (‖H‖ + M * ‖sStar‖) ≤ 1 / 4) (k : ℕ) :
    cubicRegModel g H M (cubicGdIter g H M η 0 (k + 1)) ≤
      cubicRegModel g H M (cubicGdIter g H M η 0 k) -
        (η / 2) * ‖cubicModelGrad g H M (cubicGdIter g H M η 0 k)‖ ^ 2 := by
  set sk : E := cubicGdIter g H M η 0 k
  set sk1 : E := cubicGdIter g H M η 0 (k + 1)
  have hball := cubicModel_le_of_ball g hH hM.le
    (norm_cubicGdIter_le hH hM hmin hη0 hη k) (norm_cubicGdIter_le hH hM hmin hη0 hη (k + 1))
  have hdiff : sk1 - sk = -(η • cubicModelGrad g H M sk) := by simp [sk, sk1, cubicGdStep_def]
  rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_eq_abs, abs_of_pos hη0, mul_pow] at hball
  have hcoef :
      ((‖H‖ + M * ‖sStar‖) / 2) * (η ^ 2 * ‖cubicModelGrad g H M sk‖ ^ 2) ≤
        (η / 2) * ‖cubicModelGrad g H M sk‖ ^ 2 := by
    have h1 : ((‖H‖ + M * ‖sStar‖) / 2) * η ^ 2 ≤ η / 2 := by nlinarith
    calc
      ((‖H‖ + M * ‖sStar‖) / 2) * (η ^ 2 * ‖cubicModelGrad g H M sk‖ ^ 2) =
          (((‖H‖ + M * ‖sStar‖) / 2) * η ^ 2) * ‖cubicModelGrad g H M sk‖ ^ 2 := by ring
      _ ≤ (η / 2) * ‖cubicModelGrad g H M sk‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  linarith

/-- Monotonicity of `cubicRegModel` along gradient descent starting from `0` under `0 < η` and
`η * (‖H‖ + M * ‖sStar‖) ≤ 1 / 4`. -/
theorem cubicModel_cubicGdIter_antitone [FiniteDimensional ℝ E]
    {g : E} {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {M : ℝ} (hM : 0 < M) {sStar : E} (hmin : IsMinOn (cubicRegModel g H M) Set.univ sStar)
    {η : ℝ} (hη0 : 0 < η) (hη : η * (‖H‖ + M * ‖sStar‖) ≤ 1 / 4) :
    Antitone (fun k ↦ cubicRegModel g H M (cubicGdIter g H M η 0 k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hdec := cubicModel_cubicGdIter_succ_le hH hM hmin hη0 hη k
  have hnonneg : 0 ≤ (η / 2) * ‖cubicModelGrad g H M (cubicGdIter g H M η 0 k)‖ ^ 2 := by
    positivity
  linarith

/-- Minimum-eigenvector nonnegativity, monotonicity, and exact linear-cubic recursion for gradient
descent iterates starting from `0`. -/
theorem cubicGdIter_minEig_mono [FiniteDimensional ℝ E]
    {g : E} {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {M : ℝ} (hM : 0 < M) {sStar : E} (hmin : IsMinOn (cubicRegModel g H M) Set.univ sStar)
    {η : ℝ} (hη0 : 0 < η) (hη : η * (‖H‖ + M * ‖sStar‖) ≤ 1 / 4)
    {u₁ : E} {lam₁ : ℝ} (hu₁_norm : ‖u₁‖ = 1) (hu₁_eig : H u₁ = lam₁ • u₁)
    (hlam₁_min : ∀ v : E, lam₁ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) (hgu₁ : ⟪g, u₁⟫_ℝ ≤ 0) (k : ℕ) :
    0 ≤ ⟪cubicGdIter g H M η 0 k, u₁⟫_ℝ ∧
      ⟪cubicGdIter g H M η 0 k, u₁⟫_ℝ ≤ ⟪cubicGdIter g H M η 0 (k + 1), u₁⟫_ℝ ∧
      ⟪cubicGdIter g H M η 0 (k + 1), u₁⟫_ℝ =
        (1 - η * (lam₁ + M / 2 * ‖cubicGdIter g H M η 0 k‖)) *
            ⟪cubicGdIter g H M η 0 k, u₁⟫_ℝ +
          η * |⟪g, u₁⟫_ℝ| := by
  obtain ⟨hnonneg, hub⟩ :=
    (cubicGdIter_spectral_invariant hH hM hmin hη0 hη).2 u₁ lam₁ hu₁_norm hu₁_eig hlam₁_min hgu₁ k
  set sk : E := cubicGdIter g H M η 0 k
  have hrec :
      ⟪cubicGdIter g H M η 0 (k + 1), u₁⟫_ℝ =
        (1 - η * (lam₁ + M / 2 * ‖sk‖)) * ⟪sk, u₁⟫_ℝ + η * |⟪g, u₁⟫_ℝ| := by
    have hsym : ⟪H sk, u₁⟫_ℝ = lam₁ * ⟪sk, u₁⟫_ℝ := by
      have h1 : ⟪H sk, u₁⟫_ℝ = ⟪sk, H u₁⟫_ℝ := hH sk u₁
      rw [h1, hu₁_eig, real_inner_smul_right]
    have habs : -⟪g, u₁⟫_ℝ = |⟪g, u₁⟫_ℝ| := (abs_of_nonpos hgu₁).symm
    rw [cubicGdIter_succ, cubicGdStep_def, inner_sub_left, real_inner_smul_left,
      cubicModelGrad_def, inner_add_left, inner_add_left, real_inner_smul_left, hsym]
    linear_combination η * habs
  have hnorm_le : ‖sk‖ ≤ ‖sStar‖ := norm_cubicGdIter_le hH hM hmin hη0 hη k
  have hprod_le : (lam₁ + M / 2 * ‖sk‖) * ⟪sk, u₁⟫_ℝ ≤ |⟪g, u₁⟫_ℝ| :=
    (mul_le_mul_of_nonneg_right (by nlinarith) hnonneg).trans hub
  refine ⟨hnonneg, ?_, hrec⟩
  rw [hrec]
  have hpos : 0 ≤ η * (|⟪g, u₁⟫_ℝ| - (lam₁ + M / 2 * ‖sk‖) * ⟪sk, u₁⟫_ℝ) :=
    mul_nonneg hη0.le (sub_nonneg.mpr hprod_le)
  linarith [show (1 - η * (lam₁ + M / 2 * ‖sk‖)) * ⟪sk, u₁⟫_ℝ + η * |⟪g, u₁⟫_ℝ| - ⟪sk, u₁⟫_ℝ =
    η * (|⟪g, u₁⟫_ℝ| - (lam₁ + M / 2 * ‖sk‖) * ⟪sk, u₁⟫_ℝ) by ring]

end CarmonDuchiInvariant

/-! ### Carmon–Duchi Star-Convexity and Unified Convergence Rate -/

section CarmonDuchiRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Star-convexity lower bound on `⟪cubicModelGrad g H M s, s - sStar⟫_ℝ` for every `s` inside
the optimal ball `‖s‖ ≤ ‖sStar‖` (with symmetric `H` and `0 ≤ M`). -/
theorem inner_cubicModelGrad_sub_isMinOn_ge
    {g : E} {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {M : ℝ} (hM : 0 ≤ M) {sStar : E} (hmin : IsMinOn (cubicRegModel g H M) Set.univ sStar)
    {s : E} (hs : ‖s‖ ≤ ‖sStar‖) :
    (cubicRegModel g H M s - cubicRegModel g H M sStar) +
        (1 / 2) * (⟪H (s - sStar), s - sStar⟫_ℝ + (M / 2 * ‖s‖) * ‖s - sStar‖ ^ 2) ≤
      ⟪cubicModelGrad g H M s, s - sStar⟫_ℝ := by
  have hgrad0 := cubicModelGrad_eq_zero_of_isMinOn hH hmin
  have hsub_min := cubicModel_sub_min_eq hH hmin s
  have hgrad_diff :
      ⟪cubicModelGrad g H M s, s - sStar⟫_ℝ =
        ⟪H (s - sStar), s - sStar⟫_ℝ + (M / 2 * ‖s‖) * ‖s - sStar‖ ^ 2 +
          (M / 2 * (‖s‖ - ‖sStar‖)) * ⟪sStar, s - sStar⟫_ℝ := by
    have h0 : ⟪cubicModelGrad g H M sStar, s - sStar⟫_ℝ = 0 := by rw [hgrad0, inner_zero_left]
    have h1 : ⟪cubicModelGrad g H M s, s - sStar⟫_ℝ =
        ⟪cubicModelGrad g H M s - cubicModelGrad g H M sStar, s - sStar⟫_ℝ := by
      rw [inner_sub_left, h0, sub_zero]
    rw [h1, cubicModelGrad_def, cubicModelGrad_def]
    have hvec :
        (g + H s + (M / 2 * ‖s‖) • s) - (g + H sStar + (M / 2 * ‖sStar‖) • sStar) =
          H (s - sStar) + (M / 2 * ‖s‖) • (s - sStar) +
            (M / 2 * (‖s‖ - ‖sStar‖)) • sStar := by
      rw [map_sub]
      module
    rw [hvec, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  have hinner_id : 2 * ⟪sStar, s - sStar⟫_ℝ = ‖s‖ ^ 2 - ‖sStar‖ ^ 2 - ‖s - sStar‖ ^ 2 := by
    have h := norm_sub_sq_real s sStar
    rw [real_inner_comm] at h
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  have hrem_eq :
      ⟪cubicModelGrad g H M s, s - sStar⟫_ℝ -
          ((cubicRegModel g H M s - cubicRegModel g H M sStar) +
            (1 / 2) * (⟪H (s - sStar), s - sStar⟫_ℝ + (M / 2 * ‖s‖) * ‖s - sStar‖ ^ 2)) =
        (M / 12) * (‖sStar‖ - ‖s‖) ^ 2 * (2 * ‖sStar‖ + ‖s‖) := by
    linear_combination hgrad_diff - hsub_min + (M / 4 * (‖s‖ - ‖sStar‖)) * hinner_id
  have hnonneg : 0 ≤ (M / 12) * (‖sStar‖ - ‖s‖) ^ 2 * (2 * ‖sStar‖ + ‖s‖) := by
    have hsum : 0 ≤ 2 * ‖sStar‖ + ‖s‖ := by linarith [norm_nonneg s, norm_nonneg sStar]
    positivity
  linarith

/-- Elementary growth bound for Phase 1 of Carmon–Duchi: if `0 < t ≤ 2`, `0 < a`, and
`(1 + t) ^ m * a ≤ R`, then `(m : ℝ) ≤ (2 / t) * max 0 (Real.log (R / a))`. -/
private lemma nat_le_two_div_mul_max_log_of_pow_mul_le {t a R : ℝ} {m : ℕ}
    (ht0 : 0 < t) (ht2 : t ≤ 2) (ha : 0 < a) (hle : (1 + t) ^ m * a ≤ R) :
    (m : ℝ) ≤ (2 / t) * max 0 (Real.log (R / a)) := by
  have hpow_le : (1 + t) ^ m ≤ R / a := (le_div_iff₀ ha).mpr hle
  have hdiv_ge_one : 1 ≤ R / a := le_trans (one_le_pow₀ (by linarith)) hpow_le
  rw [max_eq_right (Real.log_nonneg hdiv_ge_one)]
  have hlog_le : (m : ℝ) * Real.log (1 + t) ≤ Real.log (R / a) := by
    simpa [Real.log_pow] using Real.log_le_log (pow_pos (by linarith) m) hpow_le
  have hlog_lb : t / 2 ≤ Real.log (1 + t) := by
    have hfrac : t / 2 ≤ 2 * t / (t + 2) := by rw [le_div_iff₀ (by linarith)]; nlinarith
    exact hfrac.trans (Real.le_log_one_add_of_nonneg ht0.le)
  have hm_mul : (m : ℝ) * (t / 2) ≤ Real.log (R / a) :=
    (mul_le_mul_of_nonneg_left hlog_lb (Nat.cast_nonneg m)).trans hlog_le
  have h2 := mul_le_mul_of_nonneg_left hm_mul (by positivity : 0 ≤ 2 / t)
  have hcancel : (2 / t) * ((m : ℝ) * (t / 2)) = (m : ℝ) := by field_simp [ne_of_gt ht0]
  linarith

/-- Carmon–Duchi unified two-phase convergence rate: under minimum-eigenvector gradient alignment
`0 < g₁ ≤ |⟪g, u₁⟫_ℝ|`, gradient descent starting from `0` with `0 < η` and
`η * (‖H‖ + M * ‖sStar‖) ≤ 1 / 4` achieves
`cubicRegModel g H M (cubicGdIter g H M η 0 K) - cubicRegModel g H M sStar ≤ 2 * γ * ‖sStar‖ ^ 2`
once `(K : ℝ) ≥ 1 + (2 / (η * γ)) * max 0 (Real.log (‖sStar‖ / (η * g₁))) + 8 / (η * γ)`. -/
theorem cubicModel_cubicGdIter_sub_min_le [FiniteDimensional ℝ E]
    {g : E} {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {M : ℝ} (hM : 0 < M) {sStar : E} (hmin : IsMinOn (cubicRegModel g H M) Set.univ sStar)
    {η : ℝ} (hη0 : 0 < η) (hη : η * (‖H‖ + M * ‖sStar‖) ≤ 1 / 4)
    {γ : ℝ} (hγ : 0 < γ)
    {u₁ : E} {lam₁ : ℝ} (hu₁_norm : ‖u₁‖ = 1) (hu₁_eig : H u₁ = lam₁ • u₁)
    (hlam₁_min : ∀ v : E, lam₁ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ)
    {g₁ : ℝ} (hg₁0 : 0 < g₁) (hg₁ : g₁ ≤ |⟪g, u₁⟫_ℝ|)
    {K : ℕ}
    (hK : 1 + (2 / (η * γ)) * max 0 (Real.log (‖sStar‖ / (η * g₁))) + 8 / (η * γ) ≤ (K : ℝ)) :
    cubicRegModel g H M (cubicGdIter g H M η 0 K) - cubicRegModel g H M sStar ≤
      2 * γ * ‖sStar‖ ^ 2 := by
  classical
  let w₁ : E := if ⟪g, u₁⟫_ℝ ≤ 0 then u₁ else -u₁
  have hw₁_norm : ‖w₁‖ = 1 := by dsimp [w₁]; split_ifs <;> simp [hu₁_norm]
  have hw₁_eig : H w₁ = lam₁ • w₁ := by dsimp [w₁]; split_ifs <;> simp [hu₁_eig, smul_neg]
  have hgw₁_nonpos : ⟪g, w₁⟫_ℝ ≤ 0 := by
    dsimp [w₁]; split_ifs with hle; · exact hle
    · rw [inner_neg_right]; linarith
  have hgw₁_abs : |⟪g, w₁⟫_ℝ| = |⟪g, u₁⟫_ℝ| := by
    dsimp [w₁]; split_ifs <;> simp [inner_neg_right]
  have hg₁_w : g₁ ≤ |⟪g, w₁⟫_ℝ| := hgw₁_abs.symm ▸ hg₁
  set R : ℝ := ‖sStar‖
  have hR_pos : 0 < R := by
    by_contra hR_le; push Not at hR_le
    have hsStar0 : sStar = 0 := norm_le_zero_iff.mp hR_le
    have hgrad0 := cubicModelGrad_eq_zero_of_isMinOn hH hmin
    rw [hsStar0, cubicModelGrad_zero] at hgrad0
    rw [hgrad0, inner_zero_left, abs_zero] at hg₁; linarith
  let sSeq : ℕ → E := cubicGdIter g H M η 0
  let P₁ : ℕ → Finset ℕ := fun n ↦
    (Finset.range n).filter (fun k ↦ lam₁ + (M / 2) * ‖sSeq k‖ ≤ -γ)
  let P₂ : ℕ → Finset ℕ := fun n ↦
    (Finset.range n).filter (fun k ↦ ¬ (lam₁ + (M / 2) * ‖sSeq k‖ ≤ -γ))
  have hlam₁_psd : 0 ≤ lam₁ + (M / 2) * R := by
    have hpsd := inner_hess_add_half_mul_norm_nonneg_of_isMinOn hH hmin w₁
    rw [hw₁_eig, real_inner_smul_left, real_inner_self_eq_norm_sq, hw₁_norm, one_pow, mul_one]
      at hpsd
    dsimp [R]; linarith
  have hphase1_growth : ∀ n : ℕ, 1 ≤ (P₁ n).card →
      (1 + η * γ) ^ ((P₁ n).card - 1) * (η * g₁) ≤ ⟪sSeq n, w₁⟫_ℝ := by
    intro n
    induction n with
    | zero => intro hcard; simp [P₁] at hcard
    | succ n ih =>
      obtain ⟨hsk_nonneg, hsk_mono, hsk_rec⟩ :=
        cubicGdIter_minEig_mono hH hM hmin hη0 hη hw₁_norm hw₁_eig hlam₁_min hgw₁_nonpos n
      change 0 ≤ ⟪sSeq n, w₁⟫_ℝ at hsk_nonneg
      change ⟪sSeq n, w₁⟫_ℝ ≤ ⟪sSeq (n + 1), w₁⟫_ℝ at hsk_mono
      change ⟪sSeq (n + 1), w₁⟫_ℝ =
        (1 - η * (lam₁ + M / 2 * ‖sSeq n‖)) * ⟪sSeq n, w₁⟫_ℝ + η * |⟪g, w₁⟫_ℝ| at hsk_rec
      have hP₁_succ : P₁ (n + 1) =
          if lam₁ + (M / 2) * ‖sSeq n‖ ≤ -γ then insert n (P₁ n) else P₁ n := by
        dsimp [P₁]; rw [Finset.range_add_one, Finset.filter_insert]
      intro hcard
      by_cases hcond : lam₁ + (M / 2) * ‖sSeq n‖ ≤ -γ
      · have hcard_succ : (P₁ (n + 1)).card = (P₁ n).card + 1 := by
          rw [hP₁_succ, ite_eq_left hcond, Finset.card_insert_of_notMem (by simp [P₁])]
        have hstep_ge : (1 + η * γ) * ⟪sSeq n, w₁⟫_ℝ + η * g₁ ≤ ⟪sSeq (n + 1), w₁⟫_ℝ := by
          rw [hsk_rec]
          have h1 := mul_le_mul_of_nonneg_right
            (by nlinarith : 1 + η * γ ≤ 1 - η * (lam₁ + M / 2 * ‖sSeq n‖)) hsk_nonneg
          have h2 := mul_le_mul_of_nonneg_left hg₁_w hη0.le
          linarith
        rcases Nat.eq_zero_or_pos (P₁ n).card with hc0 | hc_pos
        · rw [hcard_succ, hc0]; simp only [Nat.add_sub_cancel, pow_zero, one_mul]
          linarith [mul_nonneg (by positivity : 0 ≤ 1 + η * γ) hsk_nonneg]
        · rw [hcard_succ, Nat.add_sub_cancel, ← Nat.sub_add_cancel hc_pos, pow_succ', mul_assoc]
          have hmul := mul_le_mul_of_nonneg_left (ih hc_pos) (by positivity : 0 ≤ 1 + η * γ)
          have hηg_pos : 0 ≤ η * g₁ := by positivity
          linarith
      · have hcard_eq : (P₁ (n + 1)).card = (P₁ n).card := by rw [hP₁_succ, ite_eq_right hcond]
        rw [hcard_eq] at hcard ⊢; exact (ih hcard).trans hsk_mono
  have hn₁_le : ((P₁ K).card : ℝ) ≤
      1 + (2 / (η * γ)) * max 0 (Real.log (R / (η * g₁))) := by
    rcases Nat.eq_zero_or_pos (P₁ K).card with hc0 | hc_pos
    · rw [hc0, Nat.cast_zero]
      linarith [mul_nonneg (by positivity : 0 ≤ 2 / (η * γ))
        (le_max_left 0 (Real.log (R / (η * g₁))))]
    · obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp hc_pos
      have hk₀_cond : lam₁ + (M / 2) * ‖sSeq k₀‖ ≤ -γ := (Finset.mem_filter.mp hk₀).2
      have hγ_le : γ ≤ (M / 2) * R := by
        have h0 : 0 ≤ (M / 2) * ‖sSeq k₀‖ := by positivity
        linarith
      have hηγ_le_two : η * γ ≤ 2 := by
        have hH0 : 0 ≤ ‖H‖ := norm_nonneg H
        have hηMR : η * (M * R) ≤ 1 / 4 := by nlinarith
        nlinarith
      have hsK_le_R : ⟪sSeq K, w₁⟫_ℝ ≤ R := by
        calc
          ⟪sSeq K, w₁⟫_ℝ ≤ ‖sSeq K‖ * ‖w₁‖ := real_inner_le_norm _ _
          _ = ‖sSeq K‖ := by rw [hw₁_norm, mul_one]
          _ ≤ R := norm_cubicGdIter_le hH hM hmin hη0 hη K
      have hm_le := nat_le_two_div_mul_max_log_of_pow_mul_le (mul_pos hη0 hγ) hηγ_le_two
        (mul_pos hη0 hg₁0) ((hphase1_growth K hc_pos).trans hsK_le_R)
      have hcast : (((P₁ K).card - 1 : ℕ) : ℝ) = ((P₁ K).card : ℝ) - 1 := by
        simp [Nat.cast_sub hc_pos]
      linarith
  have hpart_card : (P₁ K).card + (P₂ K).card = K := by
    have h := Finset.card_filter_add_card_filter_not
      (fun k ↦ lam₁ + (M / 2) * ‖sSeq k‖ ≤ -γ) (s := Finset.range K)
    rw [Finset.card_range] at h; simpa [P₁, P₂] using h
  have hn₂_ge : 8 / (η * γ) ≤ ((P₂ K).card : ℝ) := by
    have hcast : ((P₁ K).card : ℝ) + ((P₂ K).card : ℝ) = (K : ℝ) := by exact_mod_cast hpart_card
    linarith
  let Δ : ℕ → ℝ := fun k ↦ cubicRegModel g H M (sSeq k) - cubicRegModel g H M sStar
  change Δ K ≤ 2 * γ * R ^ 2
  by_contra hΔK_gt; push Not at hΔK_gt
  have hΔ_anti : Antitone Δ := fun k₁ k₂ hk₁₂ ↦ by
    have hm := cubicModel_cubicGdIter_antitone hH hM hmin hη0 hη hk₁₂
    dsimp [Δ, sSeq]; linarith
  have hΔ_pos : ∀ k ≤ K, 0 < Δ k := fun k hkK ↦
    lt_of_lt_of_le (by positivity : 0 < 2 * γ * R ^ 2) (hΔK_gt.le.trans (hΔ_anti hkK))
  have hrec_step_nonneg : ∀ k < K, 0 ≤ 1 / Δ (k + 1) - 1 / Δ k := fun k hkK ↦
    sub_nonneg.mpr (one_div_le_one_div_of_le
      (hΔ_pos (k + 1) (Nat.succ_le_of_lt hkK)) (hΔ_anti (Nat.le_succ k)))
  have hrec_step_P₂ : ∀ k ∈ P₂ K, η / (16 * R ^ 2) ≤ 1 / Δ (k + 1) - 1 / Δ k := by
    intro k hkP₂
    have hk_lt : k < K := Finset.mem_range.mp (Finset.mem_filter.mp hkP₂).1
    have hk_gt_negγ : -γ < lam₁ + (M / 2) * ‖sSeq k‖ :=
      lt_of_not_ge (Finset.mem_filter.mp hkP₂).2
    have hnorm_k : ‖sSeq k‖ ≤ R := norm_cubicGdIter_le hH hM hmin hη0 hη k
    have halign_k := inner_cubicGdIter_isMinOn_nonneg hH hM hmin hη0 hη k
    have hdist_sq : ‖sSeq k - sStar‖ ^ 2 ≤ 2 * R ^ 2 := by
      have hsq := norm_sub_sq_real (sSeq k) sStar
      have hsk2 : ‖sSeq k‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_k 2
      linarith
    have hstar := inner_cubicModelGrad_sub_isMinOn_ge hH hM.le hmin hnorm_k
    have hquad_lb : -γ * ‖sSeq k - sStar‖ ^ 2 ≤
        ⟪H (sSeq k - sStar), sSeq k - sStar⟫_ℝ + (M / 2 * ‖sSeq k‖) * ‖sSeq k - sStar‖ ^ 2 := by
      have hmin_v := hlam₁_min (sSeq k - sStar)
      have h1 := mul_le_mul_of_nonneg_right hk_gt_negγ.le (sq_nonneg ‖sSeq k - sStar‖)
      linarith
    have hΔk_gt : 2 * γ * R ^ 2 < Δ k := hΔK_gt.trans_le (hΔ_anti hk_lt.le)
    have hinner_ge : Δ k / 2 ≤ ⟪cubicModelGrad g H M (sSeq k), sSeq k - sStar⟫_ℝ := by
      dsimp [Δ] at hΔk_gt ⊢; nlinarith
    have hgrad_sq : Δ k ^ 2 / (8 * R ^ 2) ≤ ‖cubicModelGrad g H M (sSeq k)‖ ^ 2 := by
      have hΔk0 : 0 < Δ k := hΔ_pos k hk_lt.le
      have hmul_le := hinner_ge.trans
        (real_inner_le_norm (cubicModelGrad g H M (sSeq k)) (sSeq k - sStar))
      have hsq1 : (Δ k / 2) ^ 2 ≤
          ‖cubicModelGrad g H M (sSeq k)‖ ^ 2 * ‖sSeq k - sStar‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hmul_le 2
      have hsq2 := mul_le_mul_of_nonneg_left hdist_sq
        (sq_nonneg ‖cubicModelGrad g H M (sSeq k)‖)
      rw [div_le_iff₀ (by positivity)]; linarith
    have hdec := cubicModel_cubicGdIter_succ_le hH hM hmin hη0 hη k
    have hΔ_diff : (η / (16 * R ^ 2)) * Δ k ^ 2 ≤ Δ k - Δ (k + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hgrad_sq (by positivity : 0 ≤ η / 2)
      have h2 : (η / 2) * (Δ k ^ 2 / (8 * R ^ 2)) = (η / (16 * R ^ 2)) * Δ k ^ 2 := by ring
      dsimp [Δ, sSeq] at hdec ⊢; linarith
    have hk_pos : 0 < Δ k := hΔ_pos k hk_lt.le
    have hk1_pos : 0 < Δ (k + 1) := hΔ_pos (k + 1) (Nat.succ_le_of_lt hk_lt)
    have hprod_le : Δ k * Δ (k + 1) ≤ Δ k ^ 2 := by
      have hle := hΔ_anti (Nat.le_succ k); nlinarith
    have hfrac_id : 1 / Δ (k + 1) - 1 / Δ k = (Δ k - Δ (k + 1)) / (Δ k * Δ (k + 1)) := by
      field_simp [ne_of_gt hk_pos, ne_of_gt hk1_pos]
    rw [hfrac_id, le_div_iff₀ (mul_pos hk_pos hk1_pos)]
    exact (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans hΔ_diff
  have hsum_ge : ((P₂ K).card : ℝ) * (η / (16 * R ^ 2)) ≤ 1 / Δ K - 1 / Δ 0 := by
    calc
      ((P₂ K).card : ℝ) * (η / (16 * R ^ 2))
          = ∑ _ ∈ P₂ K, (η / (16 * R ^ 2)) := by simp
      _ ≤ ∑ k ∈ P₂ K, (1 / Δ (k + 1) - 1 / Δ k) := Finset.sum_le_sum hrec_step_P₂
      _ ≤ ∑ k ∈ Finset.range K, (1 / Δ (k + 1) - 1 / Δ k) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun k hk _ ↦ hrec_step_nonneg k (Finset.mem_range.mp hk))
      _ = 1 / Δ K - 1 / Δ 0 := Finset.sum_range_sub (fun k ↦ 1 / Δ k) K
  have h1_div_Δ0 : 0 < 1 / Δ 0 := one_div_pos.mpr (hΔ_pos 0 (Nat.zero_le K))
  have hinv_ge : 1 / (2 * γ * R ^ 2) ≤ ((P₂ K).card : ℝ) * (η / (16 * R ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_right hn₂_ge (by positivity : 0 ≤ η / (16 * R ^ 2))
    have hsimpl : (8 / (η * γ)) * (η / (16 * R ^ 2)) = 1 / (2 * γ * R ^ 2) := by
      field_simp [ne_of_gt hη0, ne_of_gt hγ, ne_of_gt hR_pos]; ring
    linarith
  have h1_div_lt : 1 / Δ K < 1 / (2 * γ * R ^ 2) :=
    one_div_lt_one_div_of_lt (by positivity) hΔK_gt
  linarith

/-- Subsolver gradient stationarity bound (Tripuraneni et al. 2018): under `0 < η`,
`η * (‖H‖ + M * ‖sStar‖) ≤ 1 / 4`, `0 < ε`, and `-B ≤ cubicRegModel g H M sStar`, there exists an
iterate `k ≤ Nat.floor (8 * B / (η * ε ^ 2))` with
`‖cubicModelGrad g H M (cubicGdIter g H M η 0 k)‖ ≤ ε / 2` and
`‖cubicGdIter g H M η 0 k‖ ≤ ‖sStar‖`. -/
theorem exists_cubicGdIter_norm_grad_le [FiniteDimensional ℝ E]
    {g : E} {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {M : ℝ} (hM : 0 < M) {sStar : E} (hmin : IsMinOn (cubicRegModel g H M) Set.univ sStar)
    {η : ℝ} (hη0 : 0 < η) (hη : η * (‖H‖ + M * ‖sStar‖) ≤ 1 / 4)
    {ε B : ℝ} (hε : 0 < ε) (hB : -B ≤ cubicRegModel g H M sStar) :
    ∃ k ≤ Nat.floor (8 * B / (η * ε ^ 2)),
      ‖cubicModelGrad g H M (cubicGdIter g H M η 0 k)‖ ≤ ε / 2 ∧
        ‖cubicGdIter g H M η 0 k‖ ≤ ‖sStar‖ := by
  let N : ℕ := Nat.floor (8 * B / (η * ε ^ 2))
  by_contra hall; push Not at hall
  have hgt : ∀ k ≤ N, ε / 2 < ‖cubicModelGrad g H M (cubicGdIter g H M η 0 k)‖ := fun k hkN ↦ by
    by_contra hle; push Not at hle
    exact not_le_of_gt (hall k hkN hle) (norm_cubicGdIter_le hH hM hmin hη0 hη k)
  have hstep_gt : ∀ k ∈ Finset.range (N + 1),
      η * ε ^ 2 / 8 <
        cubicRegModel g H M (cubicGdIter g H M η 0 k) -
          cubicRegModel g H M (cubicGdIter g H M η 0 (k + 1)) := by
    intro k hk
    have hsq_gt := pow_lt_pow_left₀ (hgt k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      (by positivity) (by decide : 2 ≠ 0)
    have hmul_gt := mul_lt_mul_of_pos_left hsq_gt (by positivity : 0 < η / 2)
    have hdec := cubicModel_cubicGdIter_succ_le hH hM hmin hη0 hη k
    linarith
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.nonempty_range_add_one hstep_gt
  have htel :=
    Finset.sum_range_sub' (fun k ↦ cubicRegModel g H M (cubicGdIter g H M η 0 k)) (N + 1)
  have hmin_N1 : cubicRegModel g H M sStar ≤ cubicRegModel g H M (cubicGdIter g H M η 0 (N + 1)) :=
    hmin (Set.mem_univ _)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, htel, cubicGdIter_zero,
    cubicRegModel_zero, zero_sub] at hsum_lt
  rw [Nat.cast_succ] at hsum_lt
  have hmul_le := (div_lt_iff₀ (by positivity : 0 < η * ε ^ 2)).mp
    (Nat.lt_floor_add_one (8 * B / (η * ε ^ 2)))
  linarith

end CarmonDuchiRate

/-! ### Uniform Sphere Inner-Product Anti-Concentration (`2 ≤ d`) -/

section SphereAntiConcentration

/-- Elementary arcsine increment bound on `[0, 1]`: for `0 ≤ p ≤ q ≤ 1`,
`(2 / Real.pi) * (Real.arcsin (Real.sqrt q) - Real.arcsin (Real.sqrt p)) ≤ Real.sqrt (q - p)`. -/
private lemma two_div_pi_mul_arcsin_sqrt_sub_le {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    (2 / Real.pi) * (Real.arcsin (Real.sqrt q) - Real.arcsin (Real.sqrt p)) ≤
      Real.sqrt (q - p) := by
  let α : ℝ := Real.arcsin (Real.sqrt p)
  let β : ℝ := Real.arcsin (Real.sqrt q)
  have hα0 : 0 ≤ α := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg p)
  have hβ_le : β ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hαβ : α ≤ β := Real.arcsin_le_arcsin (Real.sqrt_le_sqrt hpq)
  have hsin_diff_ge : (2 / Real.pi) * (β - α) ≤ Real.sin (β - α) :=
    Real.mul_le_sin (sub_nonneg.mpr hαβ) (by linarith)
  have hsin_sum_ge : Real.sin (β - α) ≤ Real.sin (β + α) := by
    rcases le_or_gt (β + α) (Real.pi / 2) with hsum_le | hsum_gt
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) hsum_le (by linarith)
    · rw [← Real.sin_pi_sub (β + α)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hsin_prod : Real.sin (β - α) * Real.sin (β + α) = q - p := by
    have htrig : Real.sin (β - α) * Real.sin (β + α) = Real.sin β ^ 2 - Real.sin α ^ 2 := by
      rw [Real.sin_sub, Real.sin_add]
      nlinarith [Real.sin_sq_add_cos_sq α, Real.sin_sq_add_cos_sq β]
    rw [htrig,
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg q]) (Real.sqrt_le_one.mpr hq1),
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) (Real.sqrt_le_one.mpr (hpq.trans hq1)),
      Real.sq_sqrt (hp0.trans hpq), Real.sq_sqrt hp0]
  have hsq_le : ((2 / Real.pi) * (β - α)) ^ 2 ≤ q - p := by
    have hsin0 : 0 ≤ Real.sin (β - α) := le_trans (by positivity) hsin_diff_ge
    calc ((2 / Real.pi) * (β - α)) ^ 2 ≤ Real.sin (β - α) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsin_diff_ge 2
      _ = Real.sin (β - α) * Real.sin (β - α) := sq _
      _ ≤ Real.sin (β - α) * Real.sin (β + α) := mul_le_mul_of_nonneg_left hsin_sum_ge hsin0
      _ = q - p := hsin_prod
  calc (2 / Real.pi) * (β - α) ≤ |(2 / Real.pi) * (β - α)| := le_abs_self _
    _ = Real.sqrt (((2 / Real.pi) * (β - α)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (q - p) := Real.sqrt_le_sqrt hsq_le

/-- Step-`2` Gamma ratio bound `(Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) - 1) / 2)) ^ 2 ≤
(d : ℝ) - 2` for all integers `d ≥ 3`. -/
private lemma gamma_half_div_sq_le_sub_two :
    ∀ d : ℕ, 3 ≤ d →
      (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) - 1) / 2)) ^ 2 ≤ (d : ℝ) - 2 := by
  have hstrong : ∀ n : ℕ,
      (Real.Gamma (((n + 3 : ℕ) : ℝ) / 2) / Real.Gamma ((((n + 3 : ℕ) : ℝ) - 1) / 2)) ^ 2 ≤
        ((n + 3 : ℕ) : ℝ) - 2 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases n with _ | _ | m
      · rw [show (((0 + 3 : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) + 1 by norm_num,
          show ((((0 + 3 : ℕ) : ℝ) - 1) / 2) = 1 by norm_num,
          Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.Gamma_one,
          show ((1 / 2 : ℝ) * Real.sqrt Real.pi / 1) ^ 2 = Real.pi / 4 by
            rw [div_one, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring]
        norm_num; linarith [Real.pi_le_four]
      · rw [show (((1 + 3 : ℕ) : ℝ) / 2) = 2 by norm_num,
          show ((((1 + 3 : ℕ) : ℝ) - 1) / 2) = (1 / 2 : ℝ) + 1 by norm_num,
          Real.Gamma_two, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
          show (1 / ((1 / 2 : ℝ) * Real.sqrt Real.pi)) ^ 2 = 4 / Real.pi by
            rw [div_pow, one_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring,
          div_le_iff₀ Real.pi_pos]
        norm_num; linarith [Real.two_le_pi]
      · have ihm := ih m (by omega)
        set d' : ℝ := ((m + 3 : ℕ) : ℝ)
        have hd'3 : 3 ≤ d' := by dsimp [d']; exact_mod_cast (by omega : 3 ≤ m + 3)
        rw [show (((m + 2 + 3 : ℕ) : ℝ) / 2) = d' / 2 + 1 by dsimp [d']; push_cast; ring,
          show ((((m + 2 + 3 : ℕ) : ℝ) - 1) / 2) = (d' - 1) / 2 + 1 by dsimp [d']; push_cast; ring,
          show ((m + 2 + 3 : ℕ) : ℝ) - 2 = d' by dsimp [d']; push_cast; ring,
          Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith)]
        set ratio : ℝ := Real.Gamma (d' / 2) / Real.Gamma ((d' - 1) / 2)
        have hfac :
            (d' / 2 * Real.Gamma (d' / 2) / ((d' - 1) / 2 * Real.Gamma ((d' - 1) / 2))) ^ 2 =
              (d' / (d' - 1)) ^ 2 * ratio ^ 2 := by
          dsimp [ratio]
          field_simp [ne_of_gt (by linarith : 0 < d' - 1),
            (Real.Gamma_pos_of_pos (by linarith : 0 < (d' - 1) / 2)).ne']
        rw [hfac]
        have hstep : (d' / (d' - 1)) ^ 2 * (d' - 2) ≤ d' := by
          rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < d' - 1))]
          nlinarith
        exact (mul_le_mul_of_nonneg_left ihm (sq_nonneg _)).trans hstep
  intro d hd
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact hstrong n

/-- Reciprocal Beta normalizing constant bound `1 / beta (1 / 2) (((d : ℝ) - 1) / 2) ≤ √d` for all
integers `d ≥ 3`. -/
private lemma one_div_beta_one_half_le_sqrt {d : ℕ} (hd : 3 ≤ d) :
    1 / ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2) ≤ Real.sqrt (d : ℝ) := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ha_pos : 0 < ((d : ℝ) - 1) / 2 := by linarith
  have hd2_pos : 0 < (d : ℝ) / 2 := by linarith
  have hbeta_inv :
      1 / ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2) =
        (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) - 1) / 2)) / Real.sqrt Real.pi := by
    rw [ProbabilityTheory.beta, show (1 / 2 : ℝ) + ((d : ℝ) - 1) / 2 = (d : ℝ) / 2 by ring,
      Real.Gamma_one_half_eq]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.Gamma_pos_of_pos ha_pos).ne',
      (Real.Gamma_pos_of_pos hd2_pos).ne']
  rw [hbeta_inv, div_le_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
  have hratio_pos : 0 ≤ Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) - 1) / 2) :=
    div_nonneg (Real.Gamma_pos_of_pos hd2_pos).le (Real.Gamma_pos_of_pos ha_pos).le
  have hratio_le :
      Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) - 1) / 2) ≤ Real.sqrt ((d : ℝ) - 2) := by
    rw [← Real.sqrt_sq hratio_pos]; exact Real.sqrt_le_sqrt (gamma_half_div_sq_le_sub_two d hd)
  calc Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) - 1) / 2)
        ≤ Real.sqrt ((d : ℝ) - 2) := hratio_le
    _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt (d : ℝ) * 1 := (mul_one _).symm
    _ ≤ Real.sqrt (d : ℝ) * Real.sqrt Real.pi :=
          mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi]))
            (Real.sqrt_nonneg _)

/-- Quantitative small-ball anti-concentration for linear observables on the uniform unit sphere
in dimension `d ≥ 2`: for any unit vector `v : E`, shift `a : ℝ`, and `0 < δ ≤ 1`,
`uniformSphereMeasure E {u | |⟪v, u⟫_ℝ - a| < δ ^ 2 / (2 * √d)} ≤ ENNReal.ofReal δ`. -/
theorem uniformSphereMeasure_abs_inner_sub_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) {v : E} (hv : ‖v‖ = 1) (a : ℝ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    TauCeti.Probability.uniformSphereMeasure E
        {u : Metric.sphere (0 : E) 1 |
          |⟪v, (u : E)⟫_ℝ - a| < δ ^ 2 / (2 * Real.sqrt (Module.finrank ℝ E : ℝ))} ≤
      ENNReal.ofReal δ := by
  let d : ℕ := Module.finrank ℝ E
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hd)
  have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  set r : ℝ := δ ^ 2 / (2 * Real.sqrt (d : ℝ))
  have hr_pos : 0 < r := by positivity
  let f : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ ⟪v, (u : E)⟫_ℝ
  have hf_meas : Measurable f :=
    (Continuous.inner continuous_const continuous_subtype_val).measurable
  let αd : ℝ := ((d : ℝ) - 1) / 2
  have hαd_pos : 0 < αd := by
    dsimp [αd]
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let μd : Measure ℝ := (ProbabilityTheory.betaMeasure αd αd).map (fun x ↦ -1 + 2 * x)
  have hmap_eq : (TauCeti.Probability.uniformSphereMeasure E).map f = μd := by
    have hm := TauCeti.Probability.map_inner_uniformSphereMeasure hd v
    rw [hv] at hm
    have hfun : (fun x : ℝ ↦ (1 : ℝ) * (-1 + 2 * x)) = fun x ↦ -1 + 2 * x := by ext x; ring
    simpa [f, μd, αd, d, hfun] using hm
  have hevent_sub :
      {u : Metric.sphere (0 : E) 1 | |⟪v, (u : E)⟫_ℝ - a| < r} ⊆ f ⁻¹' Ioo (a - r) (a + r) := by
    intro u hu; simp only [mem_ofPred_eq, f, mem_preimage, mem_Ioo, abs_lt] at hu ⊢
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hmeas_le :
      TauCeti.Probability.uniformSphereMeasure E
          {u : Metric.sphere (0 : E) 1 | |⟪v, (u : E)⟫_ℝ - a| < r} ≤
        μd (Ioo (a - r) (a + r)) :=
    (measure_mono hevent_sub).trans <| by
      rw [← Measure.map_apply hf_meas measurableSet_Ioo, hmap_eq]
  refine hmeas_le.trans ?_
  rcases eq_or_lt_of_le hd with hd2_eq | hd3_lt
  · have hd_eq : d = 2 := hd2_eq.symm
    have hαd_half : αd = 1 / 2 := by dsimp [αd]; rw [hd_eq]; norm_num
    let gAff : ℝ → ℝ := fun z ↦ (z + 1) / 2
    have hgAff_meas : Measurable gAff := by fun_prop
    have hmap_arcsine : μd.map gAff = TauCeti.Probability.arcsineMeasure := by
      dsimp [μd]; rw [Measure.map_map hgAff_meas (by fun_prop),
        show gAff ∘ (fun x : ℝ ↦ -1 + 2 * x) = id by ext x; dsimp [gAff]; ring,
        Measure.map_id, hαd_half, TauCeti.Probability.arcsineMeasure_eq_betaMeasure]
    let xL : ℝ := (a - r + 1) / 2
    let xU : ℝ := (a + r + 1) / 2
    have hxLU : xL ≤ xU := by dsimp [xL, xU]; linarith
    have hμd_le : μd (Ioo (a - r) (a + r)) ≤ TauCeti.Probability.arcsineMeasure (Ioc xL xU) :=
      (measure_mono (t := gAff ⁻¹' Ioc xL xU) fun z hz ↦ by
        simp only [mem_Ioo, mem_preimage, mem_Ioc, gAff, xL, xU] at hz ⊢
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩).trans <| by
        rw [← Measure.map_apply hgAff_meas measurableSet_Ioc, hmap_arcsine]
    have hprob_arcsine : IsProbabilityMeasure TauCeti.Probability.arcsineMeasure := by
      rw [TauCeti.Probability.arcsineMeasure_eq_betaMeasure]
      exact ProbabilityTheory.isProbabilityMeasureBeta (by norm_num) (by norm_num)
    let p : ℝ := min 1 (max 0 xL)
    let q : ℝ := min 1 (max 0 xU)
    have hqp_le_r : q - p ≤ r := by
      have hdiff_x : xU - xL = r := by dsimp [xL, xU]; ring
      have hmax_mono : max 0 xL ≤ max 0 xU := max_le_max le_rfl hxLU
      have hmax_le : max 0 xU - max 0 xL ≤ xU - xL := by
        rcases le_total 0 xL with hL | hL <;> rcases le_total 0 xU with hU | hU
        · rw [max_eq_right hL, max_eq_right hU]
        · linarith
        · rw [max_eq_left hL, max_eq_right hU]; linarith
        · rw [max_eq_left hL, max_eq_left hU]; linarith
      have hmin_le : min 1 (max 0 xU) - min 1 (max 0 xL) ≤ max 0 xU - max 0 xL := by
        rcases le_total 1 (max 0 xL) with hL | hL <;> rcases le_total 1 (max 0 xU) with hU | hU
        · rw [min_eq_left hL, min_eq_left hU]; linarith
        · rw [min_eq_left hL, min_eq_right hU]; linarith
        · rw [min_eq_right hL, min_eq_left hU]; linarith
        · rw [min_eq_right hL, min_eq_right hU]
      dsimp [p, q]; linarith
    have hcdf_clamp : ∀ y : ℝ,
        ProbabilityTheory.cdf TauCeti.Probability.arcsineMeasure y =
          (2 / Real.pi) * Real.arcsin (Real.sqrt (min 1 (max 0 y))) := by
      intro y
      rcases le_or_gt y 0 with hy0 | hy0
      · rw [TauCeti.Probability.cdf_arcsineMeasure_of_nonpos hy0,
          show min 1 (max 0 y) = 0 by rw [max_eq_left hy0, min_eq_right zero_le_one],
          Real.sqrt_zero, Real.arcsin_zero, mul_zero]
      · rcases le_or_gt 1 y with hy1 | hy1
        · rw [TauCeti.Probability.cdf_arcsineMeasure_of_one_le hy1,
            show min 1 (max 0 y) = 1 by rw [max_eq_right hy0.le, min_eq_left hy1],
            Real.sqrt_one, Real.arcsin_one]
          field_simp [Real.pi_pos.ne']
        · rw [show min 1 (max 0 y) = y by rw [max_eq_right hy0.le, min_eq_right hy1.le],
            TauCeti.Probability.cdf_arcsineMeasure_eq]
    have hr_le_δ2 : r ≤ δ ^ 2 := by
      dsimp [r]; rw [hd_eq, Nat.cast_ofNat]
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      exact div_le_self (sq_nonneg δ) (by linarith)
    have hreal_bound : TauCeti.Probability.arcsineMeasure.real (Ioc xL xU) ≤ δ := by
      rw [MeasureTheory.Measure.measureReal_Ioc_eq_cdf_sub _ hxLU, hcdf_clamp xU, hcdf_clamp xL]
      change (2 / Real.pi) * Real.arcsin (Real.sqrt q) -
          (2 / Real.pi) * Real.arcsin (Real.sqrt p) ≤ δ
      rw [← mul_sub]
      calc (2 / Real.pi) * (Real.arcsin (Real.sqrt q) - Real.arcsin (Real.sqrt p))
            ≤ Real.sqrt (q - p) :=
              two_div_pi_mul_arcsin_sqrt_sub_le (le_min zero_le_one (le_max_left 0 xL))
                (min_le_min le_rfl (max_le_max le_rfl hxLU)) (min_le_left 1 _)
        _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hqp_le_r
        _ ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hr_le_δ2
        _ = δ := Real.sqrt_sq hδ0.le
    exact hμd_le.trans <| by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hreal_bound
  · have hd3 : 3 ≤ d := Nat.succ_le_of_lt hd3_lt
    have hαd_ge_one : 1 ≤ αd := by
      dsimp [αd]
      have hd3_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      linarith
    have hdens :
        μd = volume.withDensity ((Ioo (-1 : ℝ) 1).indicator fun z ↦
          ENNReal.ofReal ((1 - z ^ 2) ^ (αd - 1) / ProbabilityTheory.beta (1 / 2) αd)) :=
      TauCeti.Probability.betaMeasure_map_centered_eq_withDensity αd
    have hpw_le :
        ∀ z : ℝ,
          ((Ioo (-1 : ℝ) 1).indicator (fun w ↦
            ENNReal.ofReal ((1 - w ^ 2) ^ (αd - 1) / ProbabilityTheory.beta (1 / 2) αd)) z) ≤
            ENNReal.ofReal (Real.sqrt (d : ℝ)) := by
      intro z
      by_cases hz : z ∈ Ioo (-1 : ℝ) 1
      · rw [indicator_of_mem hz]; apply ENNReal.ofReal_le_ofReal
        have hz_sq_lt : z ^ 2 < 1 := by nlinarith [hz.1, hz.2]
        have hrpow_le : (1 - z ^ 2) ^ (αd - 1) ≤ 1 :=
          Real.rpow_le_one (by linarith) (by nlinarith [sq_nonneg z]) (by linarith)
        have hbeta_pos := ProbabilityTheory.beta_pos (by norm_num : (0 : ℝ) < 1 / 2) hαd_pos
        exact (div_le_div_of_nonneg_right hrpow_le hbeta_pos.le).trans
          (one_div_beta_one_half_le_sqrt hd3)
      · rw [indicator_of_notMem hz]; exact bot_le
    rw [hdens, withDensity_apply _ measurableSet_Ioo]
    calc ∫⁻ z in Ioo (a - r) (a + r),
          (Ioo (-1 : ℝ) 1).indicator (fun w ↦
            ENNReal.ofReal ((1 - w ^ 2) ^ (αd - 1) / ProbabilityTheory.beta (1 / 2) αd)) z ∂volume
          ≤ ∫⁻ _ in Ioo (a - r) (a + r), ENNReal.ofReal (Real.sqrt (d : ℝ)) ∂volume :=
            lintegral_mono hpw_le
      _ = ENNReal.ofReal (Real.sqrt (d : ℝ)) * volume (Ioo (a - r) (a + r)) := by
            rw [setLIntegral_const, mul_comm]
      _ = ENNReal.ofReal (Real.sqrt (d : ℝ)) * ENNReal.ofReal ((a + r) - (a - r)) := by
            rw [Real.volume_Ioo]
      _ = ENNReal.ofReal (Real.sqrt (d : ℝ) * (2 * r)) := by
            rw [show (a + r) - (a - r) = 2 * r by ring, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      _ = ENNReal.ofReal (δ ^ 2) := by
            congr 1; dsimp [r]; field_simp [hsqd_pos.ne']
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (by nlinarith)

end SphereAntiConcentration

/-! ### Non-Vacuity Witnesses -/

section Witnesses

private lemma euclideanTwo_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]

private lemma euclideanTwo_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for `norm_cubicGdIter_le` and
`cubicModel_cubicGdIter_sub_min_le` on a strictly indefinite cubic-regularized quadratic model
(`H = diag(-1, 2)`, `g = (-12, -28)`, `M = 2`, global minimizer `sStar = (3, 4)`). -/
theorem exists_cubicGdIter_euclideanTwo_witness :
    ∃ (g sStar u₁ : EuclideanSpace ℝ (Fin 2))
      (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (M η γ : ℝ) (K : ℕ),
      0 < M ∧ 0 < η ∧ 0 < γ ∧
      (H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧
      ⟪H u₁, u₁⟫_ℝ < 0 ∧
      IsMinOn (cubicRegModel g H M) Set.univ sStar ∧
      η * (‖H‖ + M * ‖sStar‖) ≤ 1 / 4 ∧
      (∀ k : ℕ, ‖cubicGdIter g H M η 0 k‖ ≤ ‖sStar‖) ∧
      cubicRegModel g H M (cubicGdIter g H M η 0 K) - cubicRegModel g H M sStar ≤
        2 * γ * ‖sStar‖ ^ 2 := by
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-12 : ℝ), -28]
  let sStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 4]
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let Hlin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![-(v 0), 2 * v 1]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring }
  let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := Hlin.toContinuousLinearMap
  have hH_apply : ∀ v : EuclideanSpace ℝ (Fin 2),
      H v = WithLp.toLp 2 ![-(v 0), 2 * v 1] := fun _ ↦ rfl
  have hH_sym : (H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
    fun u v ↦ by
      simp only [ContinuousLinearMap.coe_coe, hH_apply, euclideanTwo_inner,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hnorm_sStar : ‖sStar‖ = 5 := by
    nlinarith [norm_nonneg sStar,
      show ‖sStar‖ ^ 2 = 25 by rw [euclideanTwo_norm_sq]; norm_num [sStar]]
  have hH_norm_le : ‖H‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound H (by norm_num) fun v ↦ ?_
    have hsq : ‖H v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
      rw [mul_pow, euclideanTwo_norm_sq, euclideanTwo_norm_sq, hH_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    nlinarith [norm_nonneg (H v), norm_nonneg v]
  have hgrad : cubicModelGrad g H 2 sStar = 0 := by
    rw [cubicModelGrad_def, hnorm_sStar]; ext i; fin_cases i <;> norm_num [g, sStar, hH_apply]
  have hpsd : ∀ v : EuclideanSpace ℝ (Fin 2),
      0 ≤ ⟪H v, v⟫_ℝ + ((2 : ℝ) / 2 * ‖sStar‖) * ‖v‖ ^ 2 := fun v ↦ by
    rw [hnorm_sStar, euclideanTwo_norm_sq, euclideanTwo_inner, hH_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hmin : IsMinOn (cubicRegModel g H 2) Set.univ sStar :=
    (isMinOn_cubicModel_iff hH_sym (by norm_num)).mpr ⟨hgrad, hpsd⟩
  have hu₁_norm : ‖u₁‖ = 1 := by
    nlinarith [norm_nonneg u₁, show ‖u₁‖ ^ 2 = 1 by rw [euclideanTwo_norm_sq]; norm_num [u₁]]
  have hu₁_eig : H u₁ = (-1 : ℝ) • u₁ := by ext i; fin_cases i <;> norm_num [u₁, hH_apply]
  have hlam₁_min : ∀ v : EuclideanSpace ℝ (Fin 2), (-1 : ℝ) * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ := fun v ↦ by
    rw [euclideanTwo_norm_sq, euclideanTwo_inner, hH_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hgu₁_abs : (12 : ℝ) ≤ |⟪g, u₁⟫_ℝ| := by
    rw [show ⟪g, u₁⟫_ℝ = -12 by rw [euclideanTwo_inner]; norm_num [g, u₁]]; norm_num
  have hη_bound : (1 / 48 : ℝ) * (‖H‖ + 2 * ‖sStar‖) ≤ 1 / 4 := by rw [hnorm_sStar]; linarith
  have hK_bound :
      1 + (2 / ((1 / 48 : ℝ) * 1)) * max 0 (Real.log (‖sStar‖ / ((1 / 48 : ℝ) * 12))) +
          8 / ((1 / 48 : ℝ) * 1) ≤ (4800 : ℝ) := by
    rw [hnorm_sStar]
    have hlog20 : Real.log (5 / ((1 / 48 : ℝ) * 12)) ≤ 20 := by
      rw [show (5 : ℝ) / ((1 / 48 : ℝ) * 12) = 20 by norm_num]
      exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith [max_le (by norm_num : (0 : ℝ) ≤ 20) hlog20]
  refine ⟨g, sStar, u₁, H, 2, 1 / 48, 1, 4800, by norm_num, by norm_num, by norm_num, hH_sym,
    ?_, hmin, hη_bound, fun k ↦ norm_cubicGdIter_le hH_sym (by norm_num) hmin (by norm_num)
      hη_bound k,
    cubicModel_cubicGdIter_sub_min_le hH_sym (by norm_num) hmin (by norm_num) hη_bound
      (by norm_num) hu₁_norm hu₁_eig hlam₁_min (by norm_num : (0 : ℝ) < 12) hgu₁_abs hK_bound⟩
  simp only [hH_apply, euclideanTwo_inner, Matrix.cons_val_zero, Matrix.cons_val_one, u₁]; norm_num

/-- Concrete planar (`d = 2`) and three-dimensional (`d = 3`) witnesses for
`uniformSphereMeasure_abs_inner_sub_le` at `v = e₁`, `a = 0`, and `δ = 1 / 2`. -/
theorem uniformSphereMeasure_abs_inner_sub_le_witness :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          |⟪WithLp.toLp 2 ![(1 : ℝ), 0], (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ| <
            1 / (8 * Real.sqrt 2)} ≤ ENNReal.ofReal (1 / 2) ∧
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          |⟪WithLp.toLp 2 ![(1 : ℝ), 0, 0], (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ| <
            1 / (8 * Real.sqrt 3)} ≤ ENNReal.ofReal (1 / 2) := by
  let e2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
  have he2 : ‖e2‖ = 1 := by
    nlinarith [norm_nonneg e2, show ‖e2‖ ^ 2 = 1 by rw [euclideanTwo_norm_sq]; norm_num [e2]]
  have he3 : ‖e3‖ = 1 := by
    nlinarith [norm_nonneg e3, show ‖e3‖ ^ 2 = 1 by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; norm_num [e3]]
  have hfin2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hfin3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  refine ⟨?_, ?_⟩
  · have h := uniformSphereMeasure_abs_inner_sub_le
      (E := EuclideanSpace ℝ (Fin 2)) (by rw [hfin2]) he2 0 (δ := 1 / 2) (by norm_num) (by norm_num)
    have hrad :
        (1 / 2 : ℝ) ^ 2 / (2 * Real.sqrt (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) =
          1 / (8 * Real.sqrt 2) := by rw [hfin2]; push_cast; ring
    simpa only [sub_zero, hrad] using h
  · have h := uniformSphereMeasure_abs_inner_sub_le
      (E := EuclideanSpace ℝ (Fin 3)) (by rw [hfin3]; decide) he3 0
      (δ := 1 / 2) (by norm_num) (by norm_num)
    have hrad :
        (1 / 2 : ℝ) ^ 2 / (2 * Real.sqrt (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)) =
          1 / (8 * Real.sqrt 3) := by rw [hfin3]; push_cast; ring
    simpa only [sub_zero, hrad] using h

end Witnesses

end Optimization
