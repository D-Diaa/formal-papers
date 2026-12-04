module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-!
# Strongly Convex Optimization with $(\delta, L, \mu)$-Inexact Oracles

Devolder--Glineur--Nesterov fast gradient method (FGM) on real inner product spaces with a
$(\delta, L, \mu)$-inexact first-order oracle (`PaperLib.Optimization.IsInexactStrongOracle`):

* `PaperLib.Optimization.IsInexactStrongOracle`: two-sided quadratic bracket
  $\frac{\mu}{2}\|x - y\|^2 \le f(x) - (f_\delta(y) + \langle g_\delta(y), x - y \rangle)
  \le \frac{L}{2}\|x - y\|^2 + \delta$, together with bridges from $\mu$-strongly convex
  $L_1$-smooth potentials with uniform gradient error bounds.
* `PaperLib.Optimization.scInexactFgmAlpha`, `PaperLib.Optimization.scInexactFgmCumWeight`,
  `PaperLib.Optimization.scInexactFgmTau`: accelerated strongly convex step-weight sequence
  $A_0 = \alpha_0 = 1$, $L \alpha_{k+1}^2 = (L + \mu A_k) A_{k+1}$, satisfying both
  $A_k \ge (k + 1)^2 / 4$ and $A_k \ge \exp(\frac{k}{2}\sqrt{\mu / L})$, with cumulative error
  ratio $\sum_{i=0}^k A_i / A_k \le \min(k + 1,\, 1 + \sqrt{L / \mu})$.
* `PaperLib.Optimization.scInexactFgmModel`, `PaperLib.Optimization.scInexactFgmMinimizer`,
  `PaperLib.Optimization.scInexactFgmIter`: strongly convex estimate-sequence FGM iterates
  $(\theta_k, y_k, z_k)$.
* `PaperLib.Optimization.scInexactFgm_sub_opt_le`,
  `PaperLib.Optimization.scInexactFgm_sub_opt_le_eps`:
  accelerated suboptimality bound
  $f(y_k) - f(x^*) \le \min\!\left(\frac{4 L d(x^*)}{(k + 1)^2},\,
  L d(x^*) e^{-\frac{k}{2}\sqrt{\mu / L}}\right) + \min\!\left(k + 1,\, 1 + \sqrt{L / \mu}\right)
  \delta$,
  where $d(x^*) = \frac{1}{2}\|x^* - \theta_0\|^2$, and
  $O(\sqrt{L / \mu}\log(1 / \varepsilon))$ iteration complexity.

## Main declarations

* `PaperLib.Optimization.IsInexactStrongOracle`, `PaperLib.Optimization.isInexactStrongOracle_def`,
  `PaperLib.Optimization.isInexactStrongOracle_iff`,
  `PaperLib.Optimization.IsInexactStrongOracle.of_strongConvexOn_of_hasLipschitzGrad`,
  `PaperLib.Optimization.IsInexactStrongOracle.of_strongConvexOn_of_hasLipschitzGrad_quad`.
* `PaperLib.Optimization.scInexactFgmAlpha`, `PaperLib.Optimization.scInexactFgmCumWeight`,
  `PaperLib.Optimization.scInexactFgmTau`,
  `PaperLib.Optimization.scInexactFgmCumWeight_ge_sq_div_four`,
  `PaperLib.Optimization.scInexactFgmCumWeight_ge_exp`,
  `PaperLib.Optimization.scInexactFgm_sum_weights_le`.
* `PaperLib.Optimization.scInexactFgmModel`, `PaperLib.Optimization.scInexactFgmMinimizer`,
  `PaperLib.Optimization.ScInexactFgmState`, `PaperLib.Optimization.scInexactFgmIter`,
  `PaperLib.Optimization.scInexactFgm_sub_opt_le`,
  `PaperLib.Optimization.scInexactFgm_sub_opt_le_eps`.
* `PaperLib.Optimization.isInexactStrongOracle_half_norm_sq`,
  `PaperLib.Optimization.not_isInexactStrongOracle_unshifted_of_ne`.
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. $(\delta, L, \mu)$-Inexact First-Order Oracles -/

section OracleDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A pair `(fδ, gδ)` is a `(δ, L, μ)`-inexact first-order oracle for `f : E → ℝ` on a real inner
product space `E` if `0 < μ ≤ L`, `0 ≤ δ`, and for all `x, y : E`,
`μ / 2 * ‖x - y‖ ^ 2 ≤ f x - (fδ y + ⟪gδ y, x - y⟫) ≤ L / 2 * ‖x - y‖ ^ 2 + δ`. -/
def IsInexactStrongOracle (δ L μ : ℝ) (f fδ : E → ℝ) (gδ : E → E) : Prop :=
  0 < μ ∧ μ ≤ L ∧ 0 ≤ δ ∧
    ∀ x y : E,
      μ / 2 * ‖x - y‖ ^ 2 ≤ f x - (fδ y + ⟪gδ y, x - y⟫) ∧
        f x - (fδ y + ⟪gδ y, x - y⟫) ≤ L / 2 * ‖x - y‖ ^ 2 + δ

/-- Defining condition for `PaperLib.Optimization.IsInexactStrongOracle`. -/
theorem isInexactStrongOracle_def (δ L μ : ℝ) (f fδ : E → ℝ) (gδ : E → E) :
    IsInexactStrongOracle δ L μ f fδ gδ =
      (0 < μ ∧ μ ≤ L ∧ 0 ≤ δ ∧
        ∀ x y : E,
          μ / 2 * ‖x - y‖ ^ 2 ≤ f x - (fδ y + ⟪gδ y, x - y⟫) ∧
            f x - (fδ y + ⟪gδ y, x - y⟫) ≤ L / 2 * ‖x - y‖ ^ 2 + δ) := by
  rfl

/-- Characterization of `PaperLib.Optimization.IsInexactStrongOracle`. -/
theorem isInexactStrongOracle_iff {δ L μ : ℝ} {f fδ : E → ℝ} {gδ : E → E} :
    IsInexactStrongOracle δ L μ f fδ gδ ↔
      0 < μ ∧ μ ≤ L ∧ 0 ≤ δ ∧
        ∀ x y : E,
          μ / 2 * ‖x - y‖ ^ 2 ≤ f x - (fδ y + ⟪gδ y, x - y⟫) ∧
            f x - (fδ y + ⟪gδ y, x - y⟫) ≤ L / 2 * ‖x - y‖ ^ 2 + δ := Iff.rfl

namespace IsInexactStrongOracle

/-- Positivity `0 < μ` extracted from `IsInexactStrongOracle`. -/
theorem mu_pos {δ L μ : ℝ} {f fδ : E → ℝ} {gδ : E → E}
    (h : IsInexactStrongOracle δ L μ f fδ gδ) : 0 < μ := h.1

/-- Ordering `μ ≤ L` extracted from `IsInexactStrongOracle`. -/
theorem mu_le_lip {δ L μ : ℝ} {f fδ : E → ℝ} {gδ : E → E}
    (h : IsInexactStrongOracle δ L μ f fδ gδ) : μ ≤ L := h.2.1

/-- Positivity `0 < L` extracted from `IsInexactStrongOracle`. -/
theorem lip_pos {δ L μ : ℝ} {f fδ : E → ℝ} {gδ : E → E}
    (h : IsInexactStrongOracle δ L μ f fδ gδ) : 0 < L := h.mu_pos.trans_le h.mu_le_lip

/-- Nonnegativity `0 ≤ δ` extracted from `IsInexactStrongOracle`. -/
theorem delta_nonneg {δ L μ : ℝ} {f fδ : E → ℝ} {gδ : E → E}
    (h : IsInexactStrongOracle δ L μ f fδ gδ) : 0 ≤ δ := h.2.2.1

/-- Lower quadratic curvature bound of `IsInexactStrongOracle`. -/
theorem lower {δ L μ : ℝ} {f fδ : E → ℝ} {gδ : E → E}
    (h : IsInexactStrongOracle δ L μ f fδ gδ) (x y : E) :
    μ / 2 * ‖x - y‖ ^ 2 ≤ f x - (fδ y + ⟪gδ y, x - y⟫) := (h.2.2.2 x y).1

/-- Upper quadratic error bound of `IsInexactStrongOracle`. -/
theorem upper {δ L μ : ℝ} {f fδ : E → ℝ} {gδ : E → E}
    (h : IsInexactStrongOracle δ L μ f fδ gδ) (x y : E) :
    f x - (fδ y + ⟪gδ y, x - y⟫) ≤ L / 2 * ‖x - y‖ ^ 2 + δ := (h.2.2.2 x y).2

/-- Sharp construction of a `(2 * η ^ 2 / μ, L₁ + μ / 2, μ / 2)`-inexact oracle from a
`μ`-strongly convex `L₁`-smooth function `f` and an approximate gradient `gHat` satisfying
`‖gHat y - g y‖ ≤ η`, using shifted value `fδ y = f y - η ^ 2 / μ`. -/
theorem of_strongConvexOn_of_hasLipschitzGrad {μ L₁ η : ℝ} {f : E → ℝ} {g gHat : E → E}
    (hμ : 0 < μ) (hμL : μ ≤ L₁) (hconv : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L₁ f g) (_hη : 0 ≤ η)
    (herr : ∀ y : E, ‖gHat y - g y‖ ≤ η) :
    IsInexactStrongOracle (2 * η ^ 2 / μ) (L₁ + μ / 2) (μ / 2) f
      (fun y ↦ f y - η ^ 2 / μ) gHat := by
  have hμ0 : μ ≠ 0 := hμ.ne'
  refine ⟨by positivity, by linarith, by positivity, fun x y ↦ ?_⟩
  have hcs : |⟪gHat y - g y, x - y⟫| ≤ η ^ 2 / μ + μ / 4 * ‖x - y‖ ^ 2 := by
    have h1 := (abs_real_inner_le_norm (gHat y - g y) (x - y)).trans
      (mul_le_mul_of_nonneg_right (herr y) (norm_nonneg _))
    have hsq := sq_nonneg (η - μ / 2 * ‖x - y‖)
    have ham : η * ‖x - y‖ ≤ η ^ 2 / μ + μ / 4 * ‖x - y‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hsq (one_div_nonneg.2 hμ.le)
      linarith [show 1 / μ * (η - μ / 2 * ‖x - y‖) ^ 2 =
        η ^ 2 / μ + μ / 4 * ‖x - y‖ ^ 2 - η * ‖x - y‖ by field_simp; ring]
    exact h1.trans ham
  obtain ⟨hlo_cs, hhi_cs⟩ := abs_le.1 hcs
  have hsplit : ⟪gHat y, x - y⟫ = ⟪g y, x - y⟫ + ⟪gHat y - g y, x - y⟫ := by
    rw [← inner_add_left, add_sub_cancel]
  have hsc := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt y) x
  have hsm := hsmooth.apply_le_add_inner_add_div_norm_sq y x
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · linarith [show μ / 2 / 2 * ‖x - y‖ ^ 2 = μ / 4 * ‖x - y‖ ^ 2 by ring]
  · linarith [show (L₁ + μ / 2) / 2 * ‖x - y‖ ^ 2 + 2 * η ^ 2 / μ =
      L₁ / 2 * ‖x - y‖ ^ 2 + η ^ 2 / μ + (η ^ 2 / μ + μ / 4 * ‖x - y‖ ^ 2) by ring]

/-- Quadratic-Lipschitz variant constructing a
`((1 + 1 / μ) * η ^ 2, 2 * (L₁ ^ 2 + 2 - μ / 2), μ / 2)`-inexact oracle via Cauchy--Schwarz
and AM--GM `⟪u, v⟫ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2`. -/
theorem of_strongConvexOn_of_hasLipschitzGrad_quad {μ L₁ η : ℝ} {f : E → ℝ} {g gHat : E → E}
    (hμ : 0 < μ) (hμL : μ ≤ L₁) (hconv : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L₁ f g) (hη : 0 ≤ η)
    (herr : ∀ y : E, ‖gHat y - g y‖ ≤ η) :
    IsInexactStrongOracle ((1 + 1 / μ) * η ^ 2) (2 * (L₁ ^ 2 + 2 - μ / 2)) (μ / 2) f
      (fun y ↦ f y - η ^ 2 / μ) gHat := by
  have hμ0 : μ ≠ 0 := hμ.ne'
  refine ⟨by positivity, ?_, by positivity, fun x y ↦ ?_⟩
  · nlinarith [sq_nonneg (L₁ - 1)]
  · have hsplit : ⟪gHat y, x - y⟫ = ⟪g y, x - y⟫ + ⟪gHat y - g y, x - y⟫ := by
      rw [← inner_add_left, add_sub_cancel]
    have hcs1 : ⟪gHat y - g y, x - y⟫ ≤ η ^ 2 / μ + μ / 4 * ‖x - y‖ ^ 2 := by
      have h1 := (real_inner_le_norm (gHat y - g y) (x - y)).trans
        (mul_le_mul_of_nonneg_right (herr y) (norm_nonneg _))
      have hm := mul_le_mul_of_nonneg_left (sq_nonneg (η - μ / 2 * ‖x - y‖))
        (one_div_nonneg.2 hμ.le)
      linarith [show 1 / μ * (η - μ / 2 * ‖x - y‖) ^ 2 =
        η ^ 2 / μ + μ / 4 * ‖x - y‖ ^ 2 - η * ‖x - y‖ by field_simp; ring]
    have hcs2 : -⟪gHat y - g y, x - y⟫ ≤ η ^ 2 + ‖x - y‖ ^ 2 := by
      have h1 := (neg_le_abs _).trans ((abs_real_inner_le_norm (gHat y - g y) (x - y)).trans
        (mul_le_mul_of_nonneg_right (herr y) (norm_nonneg _)))
      have hη_sq : ‖gHat y - g y‖ ^ 2 ≤ η ^ 2 :=
        ((sq_le_sq₀ (norm_nonneg _) hη).2 (herr y))
      nlinarith [sq_nonneg (η - ‖x - y‖)]
    have hsc_xy := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt y) x
    have hsc_yx := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) y
    have hlip_in : -⟪g y - g x, x - y⟫ ≤ L₁ ^ 2 * ‖x - y‖ ^ 2 + ‖x - y‖ ^ 2 := by
      have h1 := (neg_le_abs _).trans ((abs_real_inner_le_norm (g y - g x) (x - y)).trans
        (mul_le_mul_of_nonneg_right (hsmooth.lipschitz y x) (norm_nonneg _)))
      rw [norm_sub_rev y x] at h1
      nlinarith [sq_nonneg (L₁ * ‖x - y‖ - ‖x - y‖)]
    have hyx_inner : ⟪g x, y - x⟫ = -⟪g x, x - y⟫ := by
      rw [show y - x = -(x - y) by abel, inner_neg_right]
    have hdiff_in : ⟪g x, x - y⟫ - ⟪g y, x - y⟫ = -⟪g y - g x, x - y⟫ := by
      rw [inner_sub_left]; ring
    rw [hsplit]
    refine ⟨?_, ?_⟩
    · linarith [show μ / 2 / 2 * ‖x - y‖ ^ 2 = μ / 4 * ‖x - y‖ ^ 2 by ring]
    · rw [hyx_inner, norm_sub_rev y x] at hsc_yx
      have h1 : f x - (f y + (⟪g y, x - y⟫ + ⟪gHat y - g y, x - y⟫)) ≤
          (L₁ ^ 2 + 2 - μ / 2) * ‖x - y‖ ^ 2 + η ^ 2 := by
        linarith [hsc_yx, hcs2, hlip_in, hdiff_in, show 0 ≤ μ / 2 * ‖x - y‖ ^ 2 by positivity]
      linarith [show 2 * (L₁ ^ 2 + 2 - μ / 2) / 2 * ‖x - y‖ ^ 2 + (1 + 1 / μ) * η ^ 2 =
        (L₁ ^ 2 + 2 - μ / 2) * ‖x - y‖ ^ 2 + η ^ 2 + η ^ 2 / μ by field_simp; ring]

end IsInexactStrongOracle

end OracleDefs

/-! ### 2. Accelerated Step-Weight Sequence for Strongly Convex FGM -/

section WeightRecurrence

/-- Auxiliary pair `(α_k, A_k)` defining the strongly convex FGM weight recurrence. -/
@[expose] def scInexactFgmPair (L μ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | k + 1 =>
      let A := (scInexactFgmPair L μ k).2
      let c := 1 + (μ / L) * A
      let α := (c + Real.sqrt (c ^ 2 + 4 * c * A)) / 2
      (α, A + α)

/-- Accelerated step weight `α_k` for Devolder--Glineur--Nesterov strongly convex FGM. -/
def scInexactFgmAlpha (L μ : ℝ) (k : ℕ) : ℝ := (scInexactFgmPair L μ k).1

/-- Cumulative step weight `A_k = ∑_{i=0}^k α_i` for Devolder--Glineur--Nesterov strongly convex
FGM, satisfying `A_0 = 1` and `L * α_{k+1} ^ 2 = (L + μ * A_k) * A_{k+1}`. -/
def scInexactFgmCumWeight (L μ : ℝ) (k : ℕ) : ℝ := (scInexactFgmPair L μ k).2

/-- Convex-combination parameter `τ_k = α_{k+1} / A_{k+1}` for strongly convex FGM. -/
def scInexactFgmTau (L μ : ℝ) (k : ℕ) : ℝ :=
  scInexactFgmAlpha L μ (k + 1) / scInexactFgmCumWeight L μ (k + 1)

/-- Defining formula for `PaperLib.Optimization.scInexactFgmAlpha`. -/
theorem scInexactFgmAlpha_def (L μ : ℝ) (k : ℕ) :
    scInexactFgmAlpha L μ k = (scInexactFgmPair L μ k).1 := by
  rfl

/-- Defining formula for `PaperLib.Optimization.scInexactFgmCumWeight`. -/
theorem scInexactFgmCumWeight_def (L μ : ℝ) (k : ℕ) :
    scInexactFgmCumWeight L μ k = (scInexactFgmPair L μ k).2 := by
  rfl

/-- Initial step weight `scInexactFgmAlpha L μ 0 = 1`. -/
@[simp, grind =]
theorem scInexactFgmAlpha_zero (L μ : ℝ) : scInexactFgmAlpha L μ 0 = 1 := by
  rfl

/-- Initial cumulative weight `scInexactFgmCumWeight L μ 0 = 1`. -/
@[simp, grind =]
theorem scInexactFgmCumWeight_zero (L μ : ℝ) : scInexactFgmCumWeight L μ 0 = 1 := by
  rfl

/-- Additive step recurrence `A_{k+1} = A_k + α_{k+1}`. -/
theorem scInexactFgmCumWeight_succ (L μ : ℝ) (k : ℕ) :
    scInexactFgmCumWeight L μ (k + 1) =
      scInexactFgmCumWeight L μ k + scInexactFgmAlpha L μ (k + 1) := by
  rfl

/-- Step recurrence for `α_{k+1}` in terms of `A_k`. -/
theorem scInexactFgmAlpha_succ (L μ : ℝ) (k : ℕ) :
    scInexactFgmAlpha L μ (k + 1) =
      (1 + μ / L * scInexactFgmCumWeight L μ k +
        Real.sqrt ((1 + μ / L * scInexactFgmCumWeight L μ k) ^ 2 +
          4 * (1 + μ / L * scInexactFgmCumWeight L μ k) *
            scInexactFgmCumWeight L μ k)) / 2 := by
  rfl

/-- Defining formula for `PaperLib.Optimization.scInexactFgmTau`. -/
theorem scInexactFgmTau_def (L μ : ℝ) (k : ℕ) :
    scInexactFgmTau L μ k =
      scInexactFgmAlpha L μ (k + 1) / scInexactFgmCumWeight L μ (k + 1) := by
  rfl

/-- Lower bound `1 ≤ A_k` and positivity `0 < α_k` for all `k : ℕ` when `0 < μ` and `0 < L`. -/
theorem one_le_scInexactFgmCumWeight_and_alpha_pos {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (k : ℕ) :
    1 ≤ scInexactFgmCumWeight L μ k ∧ 0 < scInexactFgmAlpha L μ k := by
  induction k with
  | zero => exact ⟨le_rfl, zero_lt_one⟩
  | succ m ih =>
    obtain ⟨hAm, _⟩ := ih
    have hAm_pos : 0 < scInexactFgmCumWeight L μ m := zero_lt_one.trans_le hAm
    set A := scInexactFgmCumWeight L μ m
    set c := 1 + (μ / L) * A
    have hc_gt : 1 < c := by dsimp [c]; linarith [show 0 < (μ / L) * A by positivity]
    have hdisc : c ^ 2 < c ^ 2 + 4 * c * A := by linarith [show 0 < 4 * c * A by positivity]
    have hsqrt_gt : c < Real.sqrt (c ^ 2 + 4 * c * A) := by
      conv_lhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ c)]
      exact Real.sqrt_lt_sqrt (sq_nonneg c) hdisc
    have hα_gt : 1 < scInexactFgmAlpha L μ (m + 1) := by
      change 1 < (c + Real.sqrt (c ^ 2 + 4 * c * A)) / 2; linarith
    rw [scInexactFgmCumWeight_succ]
    exact ⟨by linarith, zero_lt_one.trans hα_gt⟩

/-- Positivity `0 < scInexactFgmCumWeight L μ k` when `0 < L` and `0 < μ`. -/
theorem scInexactFgmCumWeight_pos {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (k : ℕ) :
    0 < scInexactFgmCumWeight L μ k :=
  zero_lt_one.trans_le (one_le_scInexactFgmCumWeight_and_alpha_pos hL hμ k).1

/-- Positivity `0 < scInexactFgmAlpha L μ k` when `0 < L` and `0 < μ`. -/
theorem scInexactFgmAlpha_pos {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (k : ℕ) :
    0 < scInexactFgmAlpha L μ k :=
  (one_le_scInexactFgmCumWeight_and_alpha_pos hL hμ k).2

/-- Cumulative weight `A_k` equals the finite sum `∑ i ∈ range (k + 1), α_i`. -/
theorem scInexactFgmCumWeight_eq_sum (L μ : ℝ) (k : ℕ) :
    scInexactFgmCumWeight L μ k = ∑ i ∈ range (k + 1), scInexactFgmAlpha L μ i := by
  induction k with
  | zero => simp
  | succ m ih => rw [scInexactFgmCumWeight_succ, sum_range_succ, ih]

/-- Key quadratic weight identity `L * α_{k+1} ^ 2 = (L + μ * A_k) * A_{k+1}`. -/
theorem mul_scInexactFgmAlpha_succ_sq {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (k : ℕ) :
    L * scInexactFgmAlpha L μ (k + 1) ^ 2 =
      (L + μ * scInexactFgmCumWeight L μ k) * scInexactFgmCumWeight L μ (k + 1) := by
  have hAk := scInexactFgmCumWeight_pos hL hμ k
  set A := scInexactFgmCumWeight L μ k
  set c := 1 + (μ / L) * A
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hsq : Real.sqrt (c ^ 2 + 4 * c * A) ^ 2 = c ^ 2 + 4 * c * A :=
    Real.sq_sqrt (by positivity)
  have hα_quad : scInexactFgmAlpha L μ (k + 1) ^ 2 =
      c * (A + scInexactFgmAlpha L μ (k + 1)) := by
    change ((c + Real.sqrt (c ^ 2 + 4 * c * A)) / 2) ^ 2 =
      c * (A + (c + Real.sqrt (c ^ 2 + 4 * c * A)) / 2)
    linear_combination (1 / 4 : ℝ) * hsq
  have hL0 : L ≠ 0 := hL.ne'
  rw [scInexactFgmCumWeight_succ]
  change L * scInexactFgmAlpha L μ (k + 1) ^ 2 = (L + μ * A) * (A + scInexactFgmAlpha L μ (k + 1))
  rw [hα_quad]
  dsimp only [c]
  field_simp

/-- Ratio identity `(L + μ * A_k) / τ_k ^ 2 = L * A_{k+1}`. -/
theorem add_mul_div_scInexactFgmTau_sq {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (k : ℕ) :
    (L + μ * scInexactFgmCumWeight L μ k) / scInexactFgmTau L μ k ^ 2 =
      L * scInexactFgmCumWeight L μ (k + 1) := by
  have hα0 := (scInexactFgmAlpha_pos hL hμ (k + 1)).ne'
  rw [scInexactFgmTau_def, div_pow, div_div_eq_mul_div, div_eq_iff (pow_ne_zero 2 hα0),
    mul_comm L (scInexactFgmCumWeight L μ (k + 1)),
    mul_assoc (scInexactFgmCumWeight L μ (k + 1)),
    mul_scInexactFgmAlpha_succ_sq hL hμ k]
  ring

/-- Step-fraction bounds `0 < τ_k` and `τ_k < 1` (`1 - τ_k = A_k / A_{k+1}`). -/
theorem scInexactFgmTau_bounds {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (k : ℕ) :
    0 < scInexactFgmTau L μ k ∧ scInexactFgmTau L μ k < 1 ∧
      1 - scInexactFgmTau L μ k =
        scInexactFgmCumWeight L μ k / scInexactFgmCumWeight L μ (k + 1) := by
  have hAk := scInexactFgmCumWeight_pos hL hμ k
  have hα := scInexactFgmAlpha_pos hL hμ (k + 1)
  have hA1 := scInexactFgmCumWeight_pos hL hμ (k + 1)
  refine ⟨div_pos hα hA1, ?_, ?_⟩
  · rw [scInexactFgmTau_def, div_lt_one hA1, scInexactFgmCumWeight_succ]; linarith
  · rw [scInexactFgmTau_def, one_sub_div hA1.ne', scInexactFgmCumWeight_succ, add_sub_cancel_right]

/-- Polynomial lower bound `((k + 1 : ℝ) ^ 2) / 4 ≤ A_k` for all `k : ℕ`. -/
theorem scInexactFgmCumWeight_ge_sq_div_four {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (k : ℕ) :
    ((k + 1 : ℝ) ^ 2) / 4 ≤ scInexactFgmCumWeight L μ k := by
  induction k with
  | zero => simp; norm_num
  | succ m ih =>
    have hAm := scInexactFgmCumWeight_pos hL hμ m
    set A := scInexactFgmCumWeight L μ m
    set c := 1 + (μ / L) * A
    have hc_ge : 1 ≤ c := by dsimp [c]; linarith [show 0 < (μ / L) * A by positivity]
    have hsqrt_A : (m + 1 : ℝ) / 2 ≤ Real.sqrt A := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (m + 1 : ℝ) / 2)]
      exact Real.sqrt_le_sqrt
        (by linarith [show ((m + 1 : ℝ) / 2) ^ 2 = ((m + 1 : ℝ) ^ 2) / 4 by ring])
    have hsqrt_c : 2 * Real.sqrt A ≤ Real.sqrt (c ^ 2 + 4 * c * A) := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt hAm.le]
      nlinarith [hc_ge, hAm]
    have hα_ge : (m + 2 : ℝ) / 2 ≤ scInexactFgmAlpha L μ (m + 1) := by
      change (m + 2 : ℝ) / 2 ≤ (c + Real.sqrt (c ^ 2 + 4 * c * A)) / 2; linarith
    rw [scInexactFgmCumWeight_succ]
    push_cast
    nlinarith [show ((m : ℝ) + 1 + 1) ^ 2 / 4 =
      ((m + 1 : ℝ) ^ 2) / 4 + (m + 2 : ℝ) / 2 - 1 / 4 by ring]

/-- Geometric one-step growth `A_{k+1} ≥ (1 + √(μ / L)) * A_k`. -/
theorem scInexactFgmCumWeight_succ_ge {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (k : ℕ) :
    (1 + Real.sqrt (μ / L)) * scInexactFgmCumWeight L μ k ≤ scInexactFgmCumWeight L μ (k + 1) := by
  have hAk := scInexactFgmCumWeight_pos hL hμ k
  have hα := scInexactFgmAlpha_pos hL hμ (k + 1)
  have hquad := mul_scInexactFgmAlpha_succ_sq hL hμ k
  have hA1_ge : scInexactFgmCumWeight L μ k ≤ scInexactFgmCumWeight L μ (k + 1) := by
    rw [scInexactFgmCumWeight_succ]; linarith
  have hα_sq : (Real.sqrt (μ / L) * scInexactFgmCumWeight L μ k) ^ 2 ≤
      scInexactFgmAlpha L μ (k + 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hmul : L * ((μ / L) * scInexactFgmCumWeight L μ k ^ 2) ≤
        L * scInexactFgmAlpha L μ (k + 1) ^ 2 := by
      rw [hquad, show L * ((μ / L) * scInexactFgmCumWeight L μ k ^ 2) =
        (μ * scInexactFgmCumWeight L μ k) * scInexactFgmCumWeight L μ k by field_simp]
      nlinarith [show 0 ≤ μ * scInexactFgmCumWeight L μ k by positivity]
    exact le_of_mul_le_mul_left hmul hL
  have hα_ge : Real.sqrt (μ / L) * scInexactFgmCumWeight L μ k ≤ scInexactFgmAlpha L μ (k + 1) :=
    (sq_le_sq₀ (by positivity) hα.le).1 hα_sq
  rw [scInexactFgmCumWeight_succ]; linarith

/-- Exponential growth `exp ((k : ℝ) / 2 * √(μ / L)) ≤ A_k` when `0 < μ ≤ L`. -/
theorem scInexactFgmCumWeight_ge_exp {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (k : ℕ) :
    Real.exp ((k : ℝ) / 2 * Real.sqrt (μ / L)) ≤ scInexactFgmCumWeight L μ k := by
  have hL : 0 < L := hμ.trans_le hμL
  set s := Real.sqrt (μ / L)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (div_pos hμ hL)
  have hs_le : s ≤ 1 := Real.sqrt_le_one.2 ((div_le_one hL).2 hμL)
  have hexp_step : Real.exp (s / 2) ≤ 1 + s := by
    have h1 : 1 - s / 2 ≤ Real.exp (-s / 2) := by linarith [Real.add_one_le_exp (-s / 2)]
    have hm := mul_le_mul_of_nonneg_right
      ((by nlinarith : 1 ≤ (1 + s) * (1 - s / 2)).trans
        (mul_le_mul_of_nonneg_left h1 (by positivity))) (Real.exp_pos (s / 2)).le
    rwa [one_mul, mul_assoc, ← Real.exp_add, show -s / 2 + s / 2 = 0 by ring, Real.exp_zero,
      mul_one] at hm
  have hpow : (1 + s) ^ k ≤ scInexactFgmCumWeight L μ k := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans
        (scInexactFgmCumWeight_succ_ge hL hμ m)
  have hexp_eq : Real.exp ((k : ℝ) / 2 * Real.sqrt (μ / L)) = Real.exp (s / 2) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [s]
    ring
  exact hexp_eq.trans_le ((pow_le_pow_left₀ (Real.exp_pos _).le hexp_step k).trans hpow)

/-- Cumulative error-sum ratio bound:
`∑ i ∈ range (k + 1), A_i ≤ min (k + 1 : ℝ) (1 + √(L / μ)) * A_k`. -/
theorem scInexactFgm_sum_weights_le {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (k : ℕ) :
    ∑ i ∈ range (k + 1), scInexactFgmCumWeight L μ i ≤
      min (k + 1 : ℝ) (1 + Real.sqrt (L / μ)) * scInexactFgmCumWeight L μ k := by
  have hL : 0 < L := hμ.trans_le hμL
  have hmono : Monotone (scInexactFgmCumWeight L μ) :=
    monotone_nat_of_le_succ fun m ↦ by
      rw [scInexactFgmCumWeight_succ]; linarith [(scInexactFgmAlpha_pos hL hμ (m + 1)).le]
  set s := Real.sqrt (μ / L)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (div_pos hμ hL)
  have hs_inv : 1 / s = Real.sqrt (L / μ) := by
    dsimp only [s]; rw [one_div, Real.sqrt_div hμ.le, inv_div, Real.sqrt_div hL.le]
  have hgeom : ∑ i ∈ range (k + 1), scInexactFgmCumWeight L μ i ≤
      (1 + 1 / s) * scInexactFgmCumWeight L μ k := by
    induction k with
    | zero =>
      rw [Finset.range_one, sum_singleton, scInexactFgmCumWeight_zero, mul_one]
      linarith [show 0 ≤ 1 / s by positivity]
    | succ m ih =>
      rw [sum_range_succ]
      have hstep := scInexactFgmCumWeight_succ_ge hL hμ m
      have hAk := scInexactFgmCumWeight_pos hL hμ m
      have hA1 := scInexactFgmCumWeight_pos hL hμ (m + 1)
      have hs0 : s ≠ 0 := hs_pos.ne'
      have h1s0 : 1 + s ≠ 0 := by linarith
      have hAk_le : scInexactFgmCumWeight L μ m ≤
          (1 / (1 + s)) * scInexactFgmCumWeight L μ (m + 1) := by
        rw [one_div_mul_eq_div, le_div_iff₀ (by linarith), mul_comm]; exact hstep
      have hcoeff : (1 + 1 / s) * (1 / (1 + s)) + 1 = 1 + 1 / s := by field_simp; ring
      nlinarith [show 0 ≤ 1 + 1 / s by positivity]
  have hlin : ∑ i ∈ range (k + 1), scInexactFgmCumWeight L μ i ≤
      (k + 1 : ℝ) * scInexactFgmCumWeight L μ k := by
    have hs : ∑ i ∈ range (k + 1), scInexactFgmCumWeight L μ i ≤
        ∑ _i ∈ range (k + 1), scInexactFgmCumWeight L μ k :=
      sum_le_sum fun i hi ↦ hmono (Nat.lt_succ_iff.1 ((Finset.mem_range (n := k + 1)).1 hi))
    simpa [nsmul_eq_mul] using hs
  rw [min_mul_of_nonneg _ _ (scInexactFgmCumWeight_pos hL hμ k).le]
  exact le_min hlin (hs_inv ▸ hgeom)

end WeightRecurrence

/-! ### 3. Estimate-Sequence FGM Iterates and Accelerated Complexity -/

section EstimateSequenceFgm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Estimate model objective `Ψ_k(z)` for strongly convex FGM with inexact oracle `(fδ, gδ)`. -/
def scInexactFgmModel (L μ : ℝ) (fδ : E → ℝ) (gδ : E → E) (θ : ℕ → E) (k : ℕ) (z : E) : ℝ :=
  L / 2 * ‖z - θ 0‖ ^ 2 + ∑ i ∈ range (k + 1), scInexactFgmAlpha L μ i *
    (fδ (θ i) + ⟪gδ (θ i), z - θ i⟫ + μ / 2 * ‖z - θ i‖ ^ 2)

/-- Defining formula for `PaperLib.Optimization.scInexactFgmModel`. -/
theorem scInexactFgmModel_def (L μ : ℝ) (fδ : E → ℝ) (gδ : E → E) (θ : ℕ → E) (k : ℕ) (z : E) :
    scInexactFgmModel L μ fδ gδ θ k z =
      L / 2 * ‖z - θ 0‖ ^ 2 + ∑ i ∈ range (k + 1), scInexactFgmAlpha L μ i *
        (fδ (θ i) + ⟪gδ (θ i), z - θ i⟫ + μ / 2 * ‖z - θ i‖ ^ 2) := by
  rfl

/-- Closed-form global minimizer `z_k` of the strongly convex quadratic model `Ψ_k`. -/
def scInexactFgmMinimizer (L μ : ℝ) (gδ : E → E) (θ : ℕ → E) (k : ℕ) : E :=
  (1 / (L + μ * scInexactFgmCumWeight L μ k)) •
    (L • θ 0 + ∑ i ∈ range (k + 1), scInexactFgmAlpha L μ i • (μ • θ i - gδ (θ i)))

/-- Defining formula for `PaperLib.Optimization.scInexactFgmMinimizer`. -/
theorem scInexactFgmMinimizer_def (L μ : ℝ) (gδ : E → E) (θ : ℕ → E) (k : ℕ) :
    scInexactFgmMinimizer L μ gδ θ k =
      (1 / (L + μ * scInexactFgmCumWeight L μ k)) •
        (L • θ 0 + ∑ i ∈ range (k + 1), scInexactFgmAlpha L μ i • (μ • θ i - gδ (θ i))) := by
  rfl

/-- Exact quadratic expansion `Ψ_k(z) = Ψ_k(z_k) + (L + μ * A_k) / 2 * ‖z - z_k‖ ^ 2`. -/
theorem scInexactFgmModel_eq_add_norm_sq {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (fδ : E → ℝ) (gδ : E → E) (θ : ℕ → E) (k : ℕ) (z : E) :
    scInexactFgmModel L μ fδ gδ θ k z =
      scInexactFgmModel L μ fδ gδ θ k (scInexactFgmMinimizer L μ gδ θ k) +
        (L + μ * scInexactFgmCumWeight L μ k) / 2 *
          ‖z - scInexactFgmMinimizer L μ gδ θ k‖ ^ 2 := by
  have hAk := scInexactFgmCumWeight_pos hL hμ k
  set zk := scInexactFgmMinimizer L μ gδ θ k
  set γ := L + μ * scInexactFgmCumWeight L μ k
  have hγ : 0 < γ := by dsimp [γ]; linarith [mul_pos hμ hAk]
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hgrad_zero : L • (zk - θ 0) + ∑ i ∈ range (k + 1),
      scInexactFgmAlpha L μ i • (gδ (θ i) + μ • (zk - θ i)) = 0 := by
    have hzk : γ • zk = L • θ 0 +
        ∑ i ∈ range (k + 1), scInexactFgmAlpha L μ i • (μ • θ i - gδ (θ i)) := by
      dsimp only [zk, scInexactFgmMinimizer, γ]
      rw [smul_smul, mul_one_div_cancel hγ0, one_smul]
    have hsum_split : ∑ i ∈ range (k + 1),
        scInexactFgmAlpha L μ i • (gδ (θ i) + μ • (zk - θ i)) =
        (μ * scInexactFgmCumWeight L μ k) • zk -
          ∑ i ∈ range (k + 1), scInexactFgmAlpha L μ i • (μ • θ i - gδ (θ i)) := by
      rw [scInexactFgmCumWeight_eq_sum, Finset.mul_sum, sum_smul, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      module
    rw [smul_sub, hsum_split,
      show L • zk - L • θ 0 + ((μ * scInexactFgmCumWeight L μ k) • zk -
        ∑ i ∈ range (k + 1), scInexactFgmAlpha L μ i • (μ • θ i - gδ (θ i))) =
        γ • zk - (L • θ 0 +
          ∑ i ∈ range (k + 1), scInexactFgmAlpha L μ i • (μ • θ i - gδ (θ i))) by
        dsimp only [γ]; rw [add_smul]; abel, hzk, sub_self]
  have hquad0 : L / 2 * ‖z - θ 0‖ ^ 2 =
      L / 2 * ‖zk - θ 0‖ ^ 2 + L * ⟪z - zk, zk - θ 0⟫ + L / 2 * ‖z - zk‖ ^ 2 := by
    rw [show z - θ 0 = (z - zk) + (zk - θ 0) by abel, norm_add_sq_real]; ring
  have hquad_sum : ∑ i ∈ range (k + 1), scInexactFgmAlpha L μ i *
      (fδ (θ i) + ⟪gδ (θ i), z - θ i⟫ + μ / 2 * ‖z - θ i‖ ^ 2) =
      (∑ i ∈ range (k + 1), scInexactFgmAlpha L μ i *
        (fδ (θ i) + ⟪gδ (θ i), zk - θ i⟫ + μ / 2 * ‖zk - θ i‖ ^ 2)) +
      ⟪z - zk, ∑ i ∈ range (k + 1),
        scInexactFgmAlpha L μ i • (gδ (θ i) + μ • (zk - θ i))⟫ +
      (μ * scInexactFgmCumWeight L μ k) / 2 * ‖z - zk‖ ^ 2 := by
    have h3 : (μ * ∑ i ∈ range (k + 1), scInexactFgmAlpha L μ i) / 2 * ‖z - zk‖ ^ 2 =
        ∑ i ∈ range (k + 1), scInexactFgmAlpha L μ i * (μ / 2 * ‖z - zk‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
      refine sum_congr rfl fun i _ ↦ by ring
    rw [inner_sum, scInexactFgmCumWeight_eq_sum, h3, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show z - θ i = (z - zk) + (zk - θ i) by abel, inner_add_right, norm_add_sq_real,
      real_inner_smul_right, inner_add_right, real_inner_smul_right,
      real_inner_comm (gδ (θ i)) (z - zk)]
    ring
  dsimp only [scInexactFgmModel]
  rw [hquad0, hquad_sum]
  have hcross : L * ⟪z - zk, zk - θ 0⟫ +
      ⟪z - zk, ∑ i ∈ range (k + 1), scInexactFgmAlpha L μ i • (gδ (θ i) + μ • (zk - θ i))⟫ = 0 := by
    rw [← real_inner_smul_right, ← inner_add_right, hgrad_zero, inner_zero_right]
  dsimp only [γ]
  linarith

/-- State `(θ_k, y_k, z_k)` of Devolder--Glineur--Nesterov strongly convex FGM. -/
structure ScInexactFgmState (E : Type*) where
  /-- Extrapolated query point `θ_k`. -/
  theta : E
  /-- Primal descent iterate `y_k = θ_k - (1 / L) • gδ θ_k`. -/
  y : E
  /-- Dual estimate-model minimizer `z_k`. -/
  z : E

/-- Iterate sequence `k ↦ (θ_k, y_k, z_k)` of Devolder--Glineur--Nesterov strongly convex FGM. -/
@[expose] def scInexactFgmIter (L μ : ℝ) (gδ : E → E) (θ₀ : E) : ℕ → ScInexactFgmState E
  | 0 =>
      let y₀ := θ₀ - (1 / L) • gδ θ₀
      let z₀ := (1 / (L + μ * scInexactFgmCumWeight L μ 0)) •
        (L • θ₀ + scInexactFgmAlpha L μ 0 • (μ • θ₀ - gδ θ₀))
      ⟨θ₀, y₀, z₀⟩
  | k + 1 =>
      let prev := scInexactFgmIter L μ gδ θ₀ k
      let τ := scInexactFgmTau L μ k
      let θNext := τ • prev.z + (1 - τ) • prev.y
      let yNext := θNext - (1 / L) • gδ θNext
      let zNext := (1 / (L + μ * scInexactFgmCumWeight L μ (k + 1))) •
        ((L + μ * scInexactFgmCumWeight L μ k) • prev.z +
          scInexactFgmAlpha L μ (k + 1) • (μ • θNext - gδ θNext))
      ⟨θNext, yNext, zNext⟩

private lemma scInexactFgmIter_z_eq {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (gδ : E → E) (θ₀ : E)
    (k : ℕ) :
    (scInexactFgmIter L μ gδ θ₀ k).z =
      scInexactFgmMinimizer L μ gδ (fun i ↦ (scInexactFgmIter L μ gδ θ₀ i).theta) k := by
  induction k with
  | zero =>
    simp [scInexactFgmIter, scInexactFgmMinimizer]
  | succ m ih =>
    have hAm := scInexactFgmCumWeight_pos hL hμ m
    have hγm : L + μ * scInexactFgmCumWeight L μ m ≠ 0 := by linarith [mul_pos hμ hAm]
    have hprev : (L + μ * scInexactFgmCumWeight L μ m) • (scInexactFgmIter L μ gδ θ₀ m).z =
        L • θ₀ + ∑ i ∈ range (m + 1), scInexactFgmAlpha L μ i •
          (μ • (scInexactFgmIter L μ gδ θ₀ i).theta -
            gδ (scInexactFgmIter L μ gδ θ₀ i).theta) := by
      rw [ih]
      dsimp only [scInexactFgmMinimizer]
      rw [smul_smul, mul_one_div_cancel hγm, one_smul]
      rfl
    change (1 / (L + μ * scInexactFgmCumWeight L μ (m + 1))) •
        ((L + μ * scInexactFgmCumWeight L μ m) • (scInexactFgmIter L μ gδ θ₀ m).z +
          scInexactFgmAlpha L μ (m + 1) • (μ • (scInexactFgmIter L μ gδ θ₀ (m + 1)).theta -
            gδ (scInexactFgmIter L μ gδ θ₀ (m + 1)).theta)) =
      (1 / (L + μ * scInexactFgmCumWeight L μ (m + 1))) •
        (L • θ₀ + ∑ i ∈ range (m + 2), scInexactFgmAlpha L μ i •
          (μ • (scInexactFgmIter L μ gδ θ₀ i).theta -
            gδ (scInexactFgmIter L μ gδ θ₀ i).theta))
    rw [hprev, add_assoc, ← sum_range_succ]

private lemma proxQuad_minimizer_le {L : ℝ} (hL : 0 < L) (θ g w : E) :
    ⟪g, θ - (1 / L) • g - θ⟫ + L / 2 * ‖θ - (1 / L) • g - θ‖ ^ 2 ≤
      ⟪g, w - θ⟫ + L / 2 * ‖w - θ‖ ^ 2 := by
  have hL0 : L ≠ 0 := hL.ne'
  have h1 : θ - (1 / L) • g - θ = -((1 / L) • g) := by abel
  rw [h1, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hL.le), mul_pow]
  have hsq : 0 ≤ L / 2 * ‖(w - θ) + (1 / L) • g‖ ^ 2 := by positivity
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg (one_div_nonneg.2 hL.le), mul_pow] at hsq
  linarith [show -(1 / L * ‖g‖ ^ 2) + L / 2 * ((1 / L) ^ 2 * ‖g‖ ^ 2) =
    -(1 / (2 * L) * ‖g‖ ^ 2) by field_simp; ring,
    show L / 2 * (‖w - θ‖ ^ 2 + 2 * (1 / L * ⟪w - θ, g⟫) + (1 / L) ^ 2 * ‖g‖ ^ 2) =
      L / 2 * ‖w - θ‖ ^ 2 + ⟪g, w - θ⟫ + 1 / (2 * L) * ‖g‖ ^ 2 by
      rw [real_inner_comm]; field_simp]

/-- Estimate-sequence invariant `A_k * f (y_k) ≤ Ψ_k(z_k) + (∑_{i=0}^k A_i) * δ` for strongly
convex FGM under a `(δ, L, μ)`-inexact oracle. -/
theorem scInexactFgm_estimate_invariant {δ L μ : ℝ} {f fδ : E → ℝ} {gδ : E → E}
    (horacle : IsInexactStrongOracle δ L μ f fδ gδ) (θ₀ : E) (k : ℕ) :
    scInexactFgmCumWeight L μ k * f (scInexactFgmIter L μ gδ θ₀ k).y ≤
      scInexactFgmModel L μ fδ gδ (fun i ↦ (scInexactFgmIter L μ gδ θ₀ i).theta) k
        (scInexactFgmIter L μ gδ θ₀ k).z +
        (∑ i ∈ range (k + 1), scInexactFgmCumWeight L μ i) * δ := by
  have hL := horacle.lip_pos; have hμ := horacle.mu_pos
  set θSeq : ℕ → E := fun i ↦ (scInexactFgmIter L μ gδ θ₀ i).theta
  set ySeq : ℕ → E := fun i ↦ (scInexactFgmIter L μ gδ θ₀ i).y
  set zSeq : ℕ → E := fun i ↦ (scInexactFgmIter L μ gδ θ₀ i).z
  induction k with
  | zero =>
    have hy0 : ySeq 0 = θ₀ - (1 / L) • gδ θ₀ := rfl
    have hθ0 : θSeq 0 = θ₀ := rfl
    have hup := horacle.upper (ySeq 0) θ₀
    have hprox := proxQuad_minimizer_le hL θ₀ (gδ θ₀) (zSeq 0)
    change scInexactFgmCumWeight L μ 0 * f (ySeq 0) ≤
      scInexactFgmModel L μ fδ gδ θSeq 0 (zSeq 0) +
        (∑ i ∈ Finset.range 1, scInexactFgmCumWeight L μ i) * δ
    rw [hy0] at hup ⊢
    simp only [zero_add, scInexactFgmCumWeight_zero, one_mul, Finset.range_one, sum_singleton,
      scInexactFgmModel, scInexactFgmAlpha_zero, hθ0]
    linarith [show 0 ≤ μ / 2 * ‖zSeq 0 - θ₀‖ ^ 2 by positivity]
  | succ m ih =>
    set Am := scInexactFgmCumWeight L μ m
    set α1 := scInexactFgmAlpha L μ (m + 1)
    set A1 := scInexactFgmCumWeight L μ (m + 1)
    set τ := scInexactFgmTau L μ m
    have hAm_pos := scInexactFgmCumWeight_pos hL hμ m
    have hα1_pos := scInexactFgmAlpha_pos hL hμ (m + 1)
    have hA1_pos := scInexactFgmCumWeight_pos hL hμ (m + 1)
    have hA1_eq : A1 = Am + α1 := scInexactFgmCumWeight_succ L μ m
    obtain ⟨hτ_pos, _, h1τ⟩ := scInexactFgmTau_bounds hL hμ m
    have hθ1 : θSeq (m + 1) = τ • zSeq m + (1 - τ) • ySeq m := rfl
    have hy1 : ySeq (m + 1) = θSeq (m + 1) - (1 / L) • gδ (θSeq (m + 1)) := rfl
    set z1 := zSeq (m + 1)
    set w : E := τ • z1 + (1 - τ) • ySeq m
    have hw_sub : w - θSeq (m + 1) = τ • (z1 - zSeq m) := by
      dsimp only [w]; rw [hθ1]; module
    have hlin_comb : Am • (ySeq m - θSeq (m + 1)) + α1 • (z1 - θSeq (m + 1)) =
        A1 • (w - θSeq (m + 1)) := by
      have hA0 : A1 ≠ 0 := hA1_pos.ne'
      have h1τ_mul : (1 - τ) * A1 = Am := by
        dsimp only [τ]; rw [h1τ, div_mul_cancel₀ _ hA0]
      have hτ_mul : τ * A1 = α1 := by
        dsimp only [τ]; rw [scInexactFgmTau_def, div_mul_cancel₀ _ hA0]
      have h1 : Am • (ySeq m - θSeq (m + 1)) = (Am * τ) • (ySeq m - zSeq m) := by
        rw [hθ1]; module
      have h2 : α1 • (z1 - θSeq (m + 1)) =
          α1 • (z1 - zSeq m) + (α1 * (1 - τ)) • (zSeq m - ySeq m) := by
        rw [hθ1]; module
      have h3 : A1 • (w - θSeq (m + 1)) = (A1 * τ) • (z1 - zSeq m) := by
        rw [hw_sub, smul_smul]
      have hcoeff : Am * τ = α1 * (1 - τ) := by
        calc
          Am * τ = ((1 - τ) * A1) * τ := by rw [h1τ_mul]
          _ = (τ * A1) * (1 - τ) := by ring
          _ = α1 * (1 - τ) := by rw [hτ_mul]
      rw [h1, h2, h3, ← hcoeff, ← neg_sub (ySeq m) (zSeq m), smul_neg,
        add_left_comm, add_neg_cancel, add_zero, mul_comm A1 τ, hτ_mul]
    have hmodel_succ : scInexactFgmModel L μ fδ gδ θSeq (m + 1) z1 =
        scInexactFgmModel L μ fδ gδ θSeq m (zSeq m) +
          (L + μ * Am) / 2 * ‖z1 - zSeq m‖ ^ 2 +
          α1 * (fδ (θSeq (m + 1)) + ⟪gδ (θSeq (m + 1)), z1 - θSeq (m + 1)⟫ +
            μ / 2 * ‖z1 - θSeq (m + 1)‖ ^ 2) := by
      have hstep_m := scInexactFgmModel_eq_add_norm_sq hL hμ fδ gδ θSeq m z1
      rw [← scInexactFgmIter_z_eq hL hμ] at hstep_m
      change scInexactFgmModel L μ fδ gδ θSeq m z1 =
        scInexactFgmModel L μ fδ gδ θSeq m (zSeq m) +
          (L + μ * Am) / 2 * ‖z1 - zSeq m‖ ^ 2 at hstep_m
      dsimp only [scInexactFgmModel] at hstep_m ⊢
      rw [sum_range_succ]; linarith
    have hquad_conv : (L + μ * Am) / 2 * ‖z1 - zSeq m‖ ^ 2 =
        A1 * (L / 2 * ‖w - θSeq (m + 1)‖ ^ 2) := by
      have hτ0 : τ ≠ 0 := hτ_pos.ne'
      rw [hw_sub, norm_smul, Real.norm_of_nonneg hτ_pos.le, mul_pow]
      have hratio := add_mul_div_scInexactFgmTau_sq hL hμ m
      have hratio_mul : L + μ * Am = L * A1 * τ ^ 2 := by
        rw [← hratio, div_mul_cancel₀ _ (pow_ne_zero 2 hτ0)]
      change (L + μ * Am) / 2 * ‖z1 - zSeq m‖ ^ 2 =
        A1 * (L / 2 * (τ ^ 2 * ‖z1 - zSeq m‖ ^ 2))
      rw [hratio_mul]; ring
    have hlo_y := horacle.lower (ySeq m) (θSeq (m + 1))
    have hup_y := horacle.upper (ySeq (m + 1)) (θSeq (m + 1))
    have hprox := proxQuad_minimizer_le hL (θSeq (m + 1)) (gδ (θSeq (m + 1))) w
    rw [← hy1] at hprox
    have hAm_lo : Am * (fδ (θSeq (m + 1)) + ⟪gδ (θSeq (m + 1)), ySeq m - θSeq (m + 1)⟫) ≤
        Am * f (ySeq m) := mul_le_mul_of_nonneg_left
      (by linarith [show 0 ≤ μ / 2 * ‖ySeq m - θSeq (m + 1)‖ ^ 2 by positivity]) hAm_pos.le
    have hinner_comb : Am * ⟪gδ (θSeq (m + 1)), ySeq m - θSeq (m + 1)⟫ +
        α1 * ⟪gδ (θSeq (m + 1)), z1 - θSeq (m + 1)⟫ =
        A1 * ⟪gδ (θSeq (m + 1)), w - θSeq (m + 1)⟫ := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hlin_comb,
        real_inner_smul_right]
    have hA1_prox : A1 * (⟪gδ (θSeq (m + 1)), ySeq (m + 1) - θSeq (m + 1)⟫ +
        L / 2 * ‖ySeq (m + 1) - θSeq (m + 1)‖ ^ 2) ≤
        A1 * (⟪gδ (θSeq (m + 1)), w - θSeq (m + 1)⟫ + L / 2 * ‖w - θSeq (m + 1)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hprox hA1_pos.le
    have hA1_up : A1 * (f (ySeq (m + 1)) -
        (fδ (θSeq (m + 1)) + ⟪gδ (θSeq (m + 1)), ySeq (m + 1) - θSeq (m + 1)⟫)) ≤
        A1 * (L / 2 * ‖ySeq (m + 1) - θSeq (m + 1)‖ ^ 2 + δ) :=
      mul_le_mul_of_nonneg_left hup_y hA1_pos.le
    rw [sum_range_succ, add_mul]
    change A1 * f (ySeq (m + 1)) ≤ scInexactFgmModel L μ fδ gδ θSeq (m + 1) z1 +
      ((∑ i ∈ range (m + 1), scInexactFgmCumWeight L μ i) * δ + A1 * δ)
    rw [hmodel_succ, hquad_conv]
    linarith [show 0 ≤ α1 * (μ / 2 * ‖z1 - θSeq (m + 1)‖ ^ 2) by positivity,
      show A1 * fδ (θSeq (m + 1)) = Am * fδ (θSeq (m + 1)) + α1 * fδ (θSeq (m + 1)) by
        rw [hA1_eq]; ring]

/-- **Devolder--Glineur--Nesterov strongly convex FGM convergence rate:** under a
`(δ, L, μ)`-inexact oracle, for every reference point `xStar : E` and iteration `k : ℕ`,
`f (y_k) - f xStar ≤ min (4 * L * (1 / 2 * ‖xStar - θ₀‖ ^ 2) / (k + 1 : ℝ) ^ 2)
(L * (1 / 2 * ‖xStar - θ₀‖ ^ 2) * exp (-(k : ℝ) / 2 * √(μ / L))) +
min (k + 1 : ℝ) (1 + √(L / μ)) * δ`. -/
theorem scInexactFgm_sub_opt_le {δ L μ : ℝ} {f fδ : E → ℝ} {gδ : E → E}
    (horacle : IsInexactStrongOracle δ L μ f fδ gδ) (θ₀ xStar : E) (k : ℕ) :
    f (scInexactFgmIter L μ gδ θ₀ k).y - f xStar ≤
      min (4 * L * (1 / 2 * ‖xStar - θ₀‖ ^ 2) / (k + 1 : ℝ) ^ 2)
        (L * (1 / 2 * ‖xStar - θ₀‖ ^ 2) *
          Real.exp (-(k : ℝ) / 2 * Real.sqrt (μ / L))) +
      min (k + 1 : ℝ) (1 + Real.sqrt (L / μ)) * δ := by
  have hL := horacle.lip_pos; have hμ := horacle.mu_pos; have hμL := horacle.mu_le_lip
  have hδ := horacle.delta_nonneg
  set θSeq : ℕ → E := fun i ↦ (scInexactFgmIter L μ gδ θ₀ i).theta
  set Ak := scInexactFgmCumWeight L μ k
  have hAk := scInexactFgmCumWeight_pos hL hμ k
  have hmin_le : scInexactFgmModel L μ fδ gδ θSeq k (scInexactFgmIter L μ gδ θ₀ k).z ≤
      scInexactFgmModel L μ fδ gδ θSeq k xStar := by
    rw [scInexactFgmIter_z_eq hL hμ, scInexactFgmModel_eq_add_norm_sq hL hμ fδ gδ θSeq k xStar]
    linarith [show 0 ≤ (L + μ * Ak) / 2 * ‖xStar - scInexactFgmMinimizer L μ gδ θSeq k‖ ^ 2 by
      positivity]
  have hmodel_ub : scInexactFgmModel L μ fδ gδ θSeq k xStar ≤
      L / 2 * ‖xStar - θ₀‖ ^ 2 + Ak * f xStar := by
    dsimp only [scInexactFgmModel]
    have hθ0 : θSeq 0 = θ₀ := rfl
    have hsum : ∑ i ∈ range (k + 1), scInexactFgmAlpha L μ i *
        (fδ (θSeq i) + ⟪gδ (θSeq i), xStar - θSeq i⟫ + μ / 2 * ‖xStar - θSeq i‖ ^ 2) ≤
        Ak * f xStar := by
      dsimp only [Ak]
      rw [scInexactFgmCumWeight_eq_sum, Finset.sum_mul]
      refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (scInexactFgmAlpha_pos hL hμ i).le
      linarith [horacle.lower xStar (θSeq i)]
    rw [hθ0]
    linarith
  have hinv := scInexactFgm_estimate_invariant horacle θ₀ k
  have hdiv : f (scInexactFgmIter L μ gδ θ₀ k).y - f xStar ≤
      L * (1 / 2 * ‖xStar - θ₀‖ ^ 2) / Ak +
        (∑ i ∈ range (k + 1), scInexactFgmCumWeight L μ i) / Ak * δ := by
    dsimp only [Ak] at hAk ⊢
    have hAk0' : scInexactFgmCumWeight L μ k ≠ 0 := hAk.ne'
    have h1 : (f (scInexactFgmIter L μ gδ θ₀ k).y - f xStar) * scInexactFgmCumWeight L μ k ≤
        L * (1 / 2 * ‖xStar - θ₀‖ ^ 2) +
          (∑ i ∈ range (k + 1), scInexactFgmCumWeight L μ i) * δ := by
      linarith [show (f (scInexactFgmIter L μ gδ θ₀ k).y - f xStar) * scInexactFgmCumWeight L μ k =
        scInexactFgmCumWeight L μ k * f (scInexactFgmIter L μ gδ θ₀ k).y -
          scInexactFgmCumWeight L μ k * f xStar by ring]
    have h2 := mul_le_mul_of_nonneg_right h1 (one_div_nonneg.2 hAk.le)
    have hlhs : (f (scInexactFgmIter L μ gδ θ₀ k).y - f xStar) *
        scInexactFgmCumWeight L μ k * (1 / scInexactFgmCumWeight L μ k) =
        f (scInexactFgmIter L μ gδ θ₀ k).y - f xStar := by field_simp
    have hrhs : (L * (1 / 2 * ‖xStar - θ₀‖ ^ 2) +
        (∑ i ∈ range (k + 1), scInexactFgmCumWeight L μ i) * δ) *
        (1 / scInexactFgmCumWeight L μ k) =
        L * (1 / 2 * ‖xStar - θ₀‖ ^ 2) / scInexactFgmCumWeight L μ k +
          (∑ i ∈ range (k + 1), scInexactFgmCumWeight L μ i) /
            scInexactFgmCumWeight L μ k * δ := by field_simp
    rwa [hlhs, hrhs] at h2
  have hnum_nn : 0 ≤ L * (1 / 2 * ‖xStar - θ₀‖ ^ 2) := by positivity
  have hpoly : L * (1 / 2 * ‖xStar - θ₀‖ ^ 2) / Ak ≤
      4 * L * (1 / 2 * ‖xStar - θ₀‖ ^ 2) / (k + 1 : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hAk (by positivity),
      show L * (1 / 2 * ‖xStar - θ₀‖ ^ 2) * (k + 1 : ℝ) ^ 2 =
        4 * L * (1 / 2 * ‖xStar - θ₀‖ ^ 2) * (((k + 1 : ℝ) ^ 2) / 4) by ring]
    exact mul_le_mul_of_nonneg_left (scInexactFgmCumWeight_ge_sq_div_four hL hμ k) (by positivity)
  have hexp : L * (1 / 2 * ‖xStar - θ₀‖ ^ 2) / Ak ≤
      L * (1 / 2 * ‖xStar - θ₀‖ ^ 2) * Real.exp (-(k : ℝ) / 2 * Real.sqrt (μ / L)) := by
    have hexp_ge := scInexactFgmCumWeight_ge_exp hμ hμL k
    rw [div_le_iff₀ hAk, mul_assoc]
    have h1 : 1 ≤ Real.exp (-(k : ℝ) / 2 * Real.sqrt (μ / L)) * Ak := by
      have h0 : 1 ≤ Real.exp (-(k : ℝ) / 2 * Real.sqrt (μ / L)) *
          Real.exp ((k : ℝ) / 2 * Real.sqrt (μ / L)) := by
        rw [← Real.exp_add, show -(k : ℝ) / 2 * Real.sqrt (μ / L) +
          (k : ℝ) / 2 * Real.sqrt (μ / L) = 0 by ring, Real.exp_zero]
      exact h0.trans (mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos _).le)
    simpa [mul_one] using mul_le_mul_of_nonneg_left h1 hnum_nn
  have herr_ratio : (∑ i ∈ range (k + 1), scInexactFgmCumWeight L μ i) / Ak ≤
      min (k + 1 : ℝ) (1 + Real.sqrt (L / μ)) := by
    rw [div_le_iff₀ hAk]; exact scInexactFgm_sum_weights_le hμ hμL k
  exact hdiv.trans (add_le_add (le_min hpoly hexp) (mul_le_mul_of_nonneg_right herr_ratio hδ))

/-- Iteration complexity of Devolder--Glineur--Nesterov strongly convex FGM: if
`δ ≤ ε / (2 * (1 + √(L / μ)))` and `2 * √(L / μ) * log (L * ‖xStar - θ₀‖ ^ 2 / ε) ≤ K`, then
`f (y_K) - f xStar ≤ ε`. -/
theorem scInexactFgm_sub_opt_le_eps {δ L μ ε : ℝ} {f fδ : E → ℝ} {gδ : E → E}
    (horacle : IsInexactStrongOracle δ L μ f fδ gδ) (θ₀ xStar : E) {K : ℕ}
    (hε : 0 < ε) (hδ : δ ≤ ε / (2 * (1 + Real.sqrt (L / μ))))
    (hK : 2 * Real.sqrt (L / μ) * Real.log (L * ‖xStar - θ₀‖ ^ 2 / ε) ≤ (K : ℝ)) :
    f (scInexactFgmIter L μ gδ θ₀ K).y - f xStar ≤ ε := by
  have hL := horacle.lip_pos; have hμ := horacle.mu_pos
  have hrate := scInexactFgm_sub_opt_le horacle θ₀ xStar K
  have hfloor : min (K + 1 : ℝ) (1 + Real.sqrt (L / μ)) * δ ≤ ε / 2 := by
    have h1 : min (K + 1 : ℝ) (1 + Real.sqrt (L / μ)) * δ ≤
        (1 + Real.sqrt (L / μ)) * δ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) horacle.delta_nonneg
    have h2 : (1 + Real.sqrt (L / μ)) * δ ≤
        (1 + Real.sqrt (L / μ)) * (ε / (2 * (1 + Real.sqrt (L / μ)))) :=
      mul_le_mul_of_nonneg_left hδ (by positivity)
    have hden : 1 + Real.sqrt (L / μ) ≠ 0 := by positivity
    rw [show (1 + Real.sqrt (L / μ)) * (ε / (2 * (1 + Real.sqrt (L / μ)))) = ε / 2 by
      field_simp] at h2
    exact h1.trans h2
  have htrans : min (4 * L * (1 / 2 * ‖xStar - θ₀‖ ^ 2) / (K + 1 : ℝ) ^ 2)
      (L * (1 / 2 * ‖xStar - θ₀‖ ^ 2) *
        Real.exp (-(K : ℝ) / 2 * Real.sqrt (μ / L))) ≤ ε / 2 := by
    refine (min_le_right _ _).trans ?_
    rcases eq_or_lt_of_le (norm_nonneg (xStar - θ₀)) with hnorm0 | hnorm_pos
    · rw [← hnorm0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
      positivity
    · have hD_pos : 0 < L * ‖xStar - θ₀‖ ^ 2 := by positivity
      have harg_pos : 0 < L * ‖xStar - θ₀‖ ^ 2 / ε := div_pos hD_pos hε
      have hq_pos : 0 < Real.sqrt (μ / L) := Real.sqrt_pos.2 (div_pos hμ hL)
      have hinv_q : Real.sqrt (μ / L) * Real.sqrt (L / μ) = 1 := by
        rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hL.ne', div_self hμ.ne',
          Real.sqrt_one]
      have hlog_le : Real.log (L * ‖xStar - θ₀‖ ^ 2 / ε) ≤
          (K : ℝ) / 2 * Real.sqrt (μ / L) := by
        have hm := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ Real.sqrt (μ / L) / 2)
        have hlhs : Real.sqrt (μ / L) / 2 *
            (2 * Real.sqrt (L / μ) * Real.log (L * ‖xStar - θ₀‖ ^ 2 / ε)) =
            Real.log (L * ‖xStar - θ₀‖ ^ 2 / ε) := by
          calc
            Real.sqrt (μ / L) / 2 *
                (2 * Real.sqrt (L / μ) * Real.log (L * ‖xStar - θ₀‖ ^ 2 / ε)) =
                (Real.sqrt (μ / L) * Real.sqrt (L / μ)) *
                  Real.log (L * ‖xStar - θ₀‖ ^ 2 / ε) := by ring
            _ = Real.log (L * ‖xStar - θ₀‖ ^ 2 / ε) := by rw [hinv_q, one_mul]
        rw [hlhs] at hm
        linarith [show Real.sqrt (μ / L) / 2 * (K : ℝ) = (K : ℝ) / 2 * Real.sqrt (μ / L) by ring]
      have hexp_le : Real.exp (-(K : ℝ) / 2 * Real.sqrt (μ / L)) ≤
          ε / (L * ‖xStar - θ₀‖ ^ 2) := by
        have h1 := Real.exp_le_exp.2 (neg_le_neg hlog_le)
        rw [← Real.log_inv, Real.exp_log (inv_pos.2 harg_pos), inv_div] at h1
        simpa [neg_div] using h1
      have hm2 := mul_le_mul_of_nonneg_left hexp_le
        (by positivity : 0 ≤ L * (1 / 2 * ‖xStar - θ₀‖ ^ 2))
      have hD0 : L * ‖xStar - θ₀‖ ^ 2 ≠ 0 := hD_pos.ne'
      rw [show L * (1 / 2 * ‖xStar - θ₀‖ ^ 2) * (ε / (L * ‖xStar - θ₀‖ ^ 2)) = ε / 2 by
        field_simp] at hm2
      exact hm2
  linarith

end EstimateSequenceFgm

/-! ### 4. Non-Vacuity and Shift-Sharpness Witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Non-vacuity witness: for `0 < μ`, the quadratic potential `x ↦ (μ / 2) * ‖x‖ ^ 2` admits an
exact `(0, μ, μ)`-inexact oracle with `fδ = f` and `gδ x = μ • x`. -/
theorem isInexactStrongOracle_half_norm_sq {μ : ℝ} (hμ : 0 < μ) :
    IsInexactStrongOracle 0 μ μ (fun x : E ↦ μ / 2 * ‖x‖ ^ 2)
      (fun x : E ↦ μ / 2 * ‖x‖ ^ 2) (fun x : E ↦ μ • x) := by
  refine ⟨hμ, le_rfl, le_rfl, fun x y ↦ ?_⟩
  have hxy : (x - y) + y = x := by abel
  have hnorm : ‖x‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * ⟪x - y, y⟫ + ‖y‖ ^ 2 := by
    conv_lhs => rw [← hxy]
    exact norm_add_sq_real (x - y) y
  have hid : μ / 2 * ‖x‖ ^ 2 - (μ / 2 * ‖y‖ ^ 2 + ⟪μ • y, x - y⟫) =
      μ / 2 * ‖x - y‖ ^ 2 := by
    rw [hnorm, real_inner_smul_left, real_inner_comm y (x - y)]
    ring
  rw [hid, add_zero]
  exact ⟨le_rfl, le_rfl⟩

/-- Sharpness witness: if `gHat y ≠ μ • y` at some `y : E`, then the unshifted pair
`(x ↦ (μ / 2) * ‖x‖ ^ 2, gHat)` fails the `(δ, L, μ)`-inexact oracle lower bound for every
`δ, L : ℝ`. -/
theorem not_isInexactStrongOracle_unshifted_of_ne {μ : ℝ} (_hμ : 0 < μ) {gHat : E → E} {y : E}
    (hne : gHat y ≠ μ • y) (δ L : ℝ) :
    ¬ IsInexactStrongOracle δ L μ (fun x : E ↦ μ / 2 * ‖x‖ ^ 2)
      (fun x : E ↦ μ / 2 * ‖x‖ ^ 2) gHat := by
  intro h
  set v : E := gHat y - μ • y
  have hv0 : v ≠ 0 := sub_ne_zero.2 hne
  have hvn_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hlo := h.lower (y + v) y
  have hid : μ / 2 * ‖y + v‖ ^ 2 -
      (μ / 2 * ‖y‖ ^ 2 + ⟪gHat y, v⟫) =
      μ / 2 * ‖v‖ ^ 2 - ‖v‖ ^ 2 := by
    have hgv : ⟪gHat y, v⟫ = ⟪μ • y, v⟫ + ‖v‖ ^ 2 := by
      dsimp only [v]
      rw [← real_inner_self_eq_norm_sq, inner_sub_left]
      ring
    rw [hgv, norm_add_sq_real, real_inner_smul_left]
    ring
  rw [add_sub_cancel_left, hid] at hlo
  nlinarith [sq_pos_of_pos hvn_pos]

end Witnesses

end PaperLib.Optimization

end
