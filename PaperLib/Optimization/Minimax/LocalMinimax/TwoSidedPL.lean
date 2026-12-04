/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Minimax.LocalMinimax.Optimality

import PaperLib.Optimization.Minimax.DanskinEnvelope
import PaperLib.Optimization.Minimax.InexactDescent
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Sided Polyak–Łojasiewicz Minimax Optimization, Envelope Smoothness, and Alt-GDA Convergence

Global minimax theory under the two-sided Polyak–Łojasiewicz (PL) condition on real Hilbert spaces
under standard Lean axioms, together with internal non-vacuity and separation verifications:

## Main definitions

* `PaperLib.Optimization.HasJointLipschitzGrad`: joint block `L`-smoothness on real inner product
  spaces.
* `PaperLib.Optimization.IsTwoSidedPL`: two-sided Polyak–Łojasiewicz condition for primal slices
  `x ↦ f x y` and dual slices `y ↦ -f x y`.

## Main results

* `PaperLib.Optimization.HasJointLipschitzGrad.hasLipschitzGrad_fst`,
  `PaperLib.Optimization.HasJointLipschitzGrad.hasLipschitzGrad_snd`,
  `PaperLib.Optimization.IsTwoSidedPL.bddBelow_range_supValue`: slice `L`-smoothness projections,
  cross-Lipschitz bounds, and envelope lower boundedness.
* `PaperLib.Optimization.exists_isMinOn_univ_of_isPL`,
  `PaperLib.Optimization.exists_isMaxOn_supValue_of_dualPL`: global PL minimizer and maximizer
  attainment, quadratic growth, and gradient error bounds on real Hilbert spaces.
* `PaperLib.Optimization.hasFDerivAt_supValue_of_dualPL`,
  `PaperLib.Optimization.gradient_supValue_eq_of_isMaxOn`,
  `PaperLib.Optimization.hasLipschitzGrad_supValue_of_dualPL`,
  `PaperLib.Optimization.IsTwoSidedPL.isPolyakLojasiewicz_supValue`: envelope Fréchet
  differentiability, `L + 2 * L ^ 2 / μ₂`-smoothness, and primal PL transfer.
* `PaperLib.Optimization.altGDA_potential_contraction_of_twoSidedPL`,
  `PaperLib.Optimization.altGDA_linear_convergence_of_twoSidedPL`,
  `PaperLib.Optimization.altGDA_log_complexity_of_twoSidedPL`: one-step Lyapunov contraction,
  iterated linear convergence, and logarithmic iteration complexity of Alt-GDA.

Concrete non-vacuity and sharpness examples (coupled quadratic minimax, local minimax without local
Nash saddle, nonconvex-nonconcave two-sided PL, negative Schur-Hessian counterexample, and
nontrivial Hilbert-space minimax) are verified internally via private theorems.

## References

* M. Nouiehed, M. Sanjabi, T. Huang, J. D. Lee, and M. Razaviyayn, *Solving a Class of Non-Convex
  Min-Max Games Using Iterative First Order Methods*, NeurIPS 2019 (arXiv:1902.08297).
* J. Yang, N. Kiyavash, and N. He, *Global Convergence and Variance Reduction for a Class of
  Nonconvex-Nonconcave Minimax Problems*, NeurIPS 2020 (arXiv:2002.09621).
* Y. Nesterov, *Introductory Lectures on Convex Optimization*, Springer, 2004,
  doi:10.1007/978-1-4419-8853-9.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology TauCeti
open scoped ContDiff RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Joint block smoothness and two-sided Polyak–Łojasiewicz definitions -/

section JointSmoothPL

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Joint `L`-smoothness of `f : X → Y → ℝ` with partial gradient fields `(gx, gy)` on real
inner product spaces: `0 ≤ L`, coordinate-wise Fréchet differentiability, and joint squared
Lipschitz gradient condition
`‖gx x₁ y₁ - gx x₂ y₂‖² + ‖gy x₁ y₁ - gy x₂ y₂‖² ≤ L² (‖x₁ - x₂‖² + ‖y₁ - y₂‖²)`. -/
@[expose]
def HasJointLipschitzGrad (L : ℝ) (f : X → Y → ℝ) (gx : X → Y → X) (gy : X → Y → Y) : Prop :=
  0 ≤ L ∧
    (∀ (x : X) (y : Y),
      HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x ∧
      HasFDerivAt (f x) (innerSL ℝ (gy x y)) y) ∧
    ∀ x₁ x₂ : X, ∀ y₁ y₂ : Y,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 + ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤
        L ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)

/-- Definitional formula for `PaperLib.Optimization.HasJointLipschitzGrad`. -/
theorem hasJointLipschitzGrad_def (L : ℝ) (f : X → Y → ℝ) (gx : X → Y → X) (gy : X → Y → Y) :
    HasJointLipschitzGrad L f gx gy =
      (0 ≤ L ∧
        (∀ (x : X) (y : Y),
          HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x ∧
          HasFDerivAt (f x) (innerSL ℝ (gy x y)) y) ∧
        ∀ x₁ x₂ : X, ∀ y₁ y₂ : Y,
          ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 + ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤
            L ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) := rfl

/-- Characterization of `PaperLib.Optimization.HasJointLipschitzGrad`. -/
@[grind =]
theorem hasJointLipschitzGrad_iff {L : ℝ} {f : X → Y → ℝ} {gx : X → Y → X} {gy : X → Y → Y} :
    HasJointLipschitzGrad L f gx gy ↔
      0 ≤ L ∧
        (∀ (x : X) (y : Y),
          HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x ∧
          HasFDerivAt (f x) (innerSL ℝ (gy x y)) y) ∧
        ∀ x₁ x₂ : X, ∀ y₁ y₂ : Y,
          ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 + ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤
            L ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := Iff.rfl

namespace HasJointLipschitzGrad

theorem nonneg {L : ℝ} {f : X → Y → ℝ} {gx : X → Y → X} {gy : X → Y → Y}
    (h : HasJointLipschitzGrad L f gx gy) : 0 ≤ L := h.1

theorem hasFDerivAt_fst {L : ℝ} {f : X → Y → ℝ} {gx : X → Y → X} {gy : X → Y → Y}
    (h : HasJointLipschitzGrad L f gx gy) (x : X) (y : Y) :
    HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x := (h.2.1 x y).1

theorem hasFDerivAt_snd {L : ℝ} {f : X → Y → ℝ} {gx : X → Y → X} {gy : X → Y → Y}
    (h : HasJointLipschitzGrad L f gx gy) (x : X) (y : Y) :
    HasFDerivAt (f x) (innerSL ℝ (gy x y)) y := (h.2.1 x y).2

/-- Cross- and self-Lipschitz bound for `gx`. -/
theorem norm_fst_sub_le {L : ℝ} {f : X → Y → ℝ} {gx : X → Y → X} {gy : X → Y → Y}
    (h : HasJointLipschitzGrad L f gx gy) (x₁ x₂ : X) (y₁ y₂ : Y) :
    ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  have hsq : ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ (L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ^ 2 := by
    have h1 := h.2.2 x₁ x₂ y₁ y₂
    have hnn : 0 ≤ ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 := sq_nonneg _
    have h2 : L ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) ≤
        L ^ 2 * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg L)
      nlinarith [norm_nonneg (x₁ - x₂), norm_nonneg (y₁ - y₂)]
    linarith [show (L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ^ 2 =
      L ^ 2 * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) ^ 2 by ring]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h.1 (add_nonneg (norm_nonneg _) (norm_nonneg _)))).1
    hsq

/-- Cross-Lipschitz bound `‖gx x y₁ - gx x y₂‖ ≤ L * ‖y₁ - y₂‖`. -/
theorem norm_fst_sub_snd_le {L : ℝ} {f : X → Y → ℝ} {gx : X → Y → X} {gy : X → Y → Y}
    (h : HasJointLipschitzGrad L f gx gy) (x : X) (y₁ y₂ : Y) :
    ‖gx x y₁ - gx x y₂‖ ≤ L * ‖y₁ - y₂‖ := by
  simpa using h.norm_fst_sub_le x x y₁ y₂

/-- Cross-Lipschitz bound `‖gy x₁ y - gy x₂ y‖ ≤ L * ‖x₁ - x₂‖`. -/
theorem norm_snd_sub_fst_le {L : ℝ} {f : X → Y → ℝ} {gx : X → Y → X} {gy : X → Y → Y}
    (h : HasJointLipschitzGrad L f gx gy) (x₁ x₂ : X) (y : Y) :
    ‖gy x₁ y - gy x₂ y‖ ≤ L * ‖x₁ - x₂‖ := by
  have hsq : ‖gy x₁ y - gy x₂ y‖ ^ 2 ≤ (L * ‖x₁ - x₂‖) ^ 2 := by
    have h1 := h.2.2 x₁ x₂ y y
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, add_zero] at h1
    nlinarith [sq_nonneg ‖gx x₁ y - gx x₂ y‖]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h.1 (norm_nonneg _))).1 hsq

/-- First-argument `L`-smoothness `HasLipschitzGrad L (fun x' ↦ f x' y) (fun x' ↦ gx x' y)`. -/
theorem hasLipschitzGrad_fst {L : ℝ} {f : X → Y → ℝ} {gx : X → Y → X} {gy : X → Y → Y}
    (h : HasJointLipschitzGrad L f gx gy) (y : Y) :
    HasLipschitzGrad L (fun x' ↦ f x' y) (fun x' ↦ gx x' y) :=
  ⟨h.1, fun x ↦ h.hasFDerivAt_fst x y, fun x₁ x₂ ↦ by simpa using h.norm_fst_sub_le x₁ x₂ y y⟩

/-- Second-argument `L`-smoothness `HasLipschitzGrad L (f x) (gy x)`. -/
theorem hasLipschitzGrad_snd {L : ℝ} {f : X → Y → ℝ} {gx : X → Y → X} {gy : X → Y → Y}
    (h : HasJointLipschitzGrad L f gx gy) (x : X) :
    HasLipschitzGrad L (f x) (gy x) := by
  refine ⟨h.1, fun y ↦ h.hasFDerivAt_snd x y, fun y₁ y₂ ↦ ?_⟩
  have hsq : ‖gy x y₁ - gy x y₂‖ ^ 2 ≤ (L * ‖y₁ - y₂‖) ^ 2 := by
    have h1 := h.2.2 x x y₁ y₂
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at h1
    nlinarith [sq_nonneg ‖gx x y₁ - gx x y₂‖]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h.1 (norm_nonneg _))).1 hsq

end HasJointLipschitzGrad

/-- **Two-sided Polyak–Łojasiewicz (PL) condition** (Yang–Kiyavash–He 2020) for `f : X → Y → ℝ`
with partial gradients `(gx, gy)`: `0 < μ₁`, `0 < μ₂`, each primal slice `x ↦ f x y` is bounded
below and `μ₁`-PL about its infimum, and each dual slice `y ↦ -f x y` is `μ₂`-PL about
`-supValue f x` (with `Set.range (f x)` bounded above). -/
@[expose]
def IsTwoSidedPL (μ₁ μ₂ : ℝ) (f : X → Y → ℝ) (gx : X → Y → X) (gy : X → Y → Y) : Prop :=
  0 < μ₁ ∧ 0 < μ₂ ∧
    (∀ y : Y, BddBelow (Set.range fun x : X ↦ f x y) ∧
      IsPolyakLojasiewicz μ₁ (sInf (Set.range fun x : X ↦ f x y))
        (fun x ↦ f x y) (fun x ↦ gx x y)) ∧
    (∀ x : X, BddAbove (Set.range (f x)) ∧
      IsPolyakLojasiewicz μ₂ (-supValue f x) (-f x) (fun y ↦ -gy x y))

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
/-- Definitional formula for `PaperLib.Optimization.IsTwoSidedPL`. -/
theorem isTwoSidedPL_def (μ₁ μ₂ : ℝ) (f : X → Y → ℝ) (gx : X → Y → X) (gy : X → Y → Y) :
    IsTwoSidedPL μ₁ μ₂ f gx gy =
      (0 < μ₁ ∧ 0 < μ₂ ∧
        (∀ y : Y, BddBelow (Set.range fun x : X ↦ f x y) ∧
          IsPolyakLojasiewicz μ₁ (sInf (Set.range fun x : X ↦ f x y))
            (fun x ↦ f x y) (fun x ↦ gx x y)) ∧
        (∀ x : X, BddAbove (Set.range (f x)) ∧
          IsPolyakLojasiewicz μ₂ (-supValue f x) (-f x) (fun y ↦ -gy x y))) := rfl

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
/-- Characterization of `PaperLib.Optimization.IsTwoSidedPL`. -/
@[grind =]
theorem isTwoSidedPL_iff {μ₁ μ₂ : ℝ} {f : X → Y → ℝ} {gx : X → Y → X} {gy : X → Y → Y} :
    IsTwoSidedPL μ₁ μ₂ f gx gy ↔
      0 < μ₁ ∧ 0 < μ₂ ∧
        (∀ y : Y, BddBelow (Set.range fun x : X ↦ f x y) ∧
          IsPolyakLojasiewicz μ₁ (sInf (Set.range fun x : X ↦ f x y))
            (fun x ↦ f x y) (fun x ↦ gx x y)) ∧
        (∀ x : X, BddAbove (Set.range (f x)) ∧
          IsPolyakLojasiewicz μ₂ (-supValue f x) (-f x) (fun y ↦ -gy x y)) := Iff.rfl

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
/-- Under `IsTwoSidedPL` (with `[Nonempty Y]`), the upper envelope `supValue f` is bounded below
everywhere on `X`. -/
theorem IsTwoSidedPL.bddBelow_range_supValue [Nonempty Y] {μ₁ μ₂ : ℝ} {f : X → Y → ℝ}
    {gx : X → Y → X} {gy : X → Y → Y} (htwo : IsTwoSidedPL μ₁ μ₂ f gx gy) :
    BddBelow (Set.range (supValue f)) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  refine ⟨sInf (Set.range fun x : X ↦ f x y₀), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (csInf_le (htwo.2.2.1 y₀).1 ⟨x, rfl⟩).trans
    (le_supValue_of_bddAbove (htwo.2.2.2 x).1 y₀)

end JointSmoothPL

/-! ### 2. Global PL attainment, quadratic growth, and error bound in Hilbert spaces -/

section PLAttainment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Global PL attainment, quadratic growth, and gradient error bound** on a real Hilbert space:
if `(h, gh)` is `L`-smooth (`0 < L`) and `μ`-PL about `hStar`, then from any `x₀ : E` the
exact `L⁻¹`-gradient-descent sequence converges to a global minimizer `xStar` satisfying
`h xStar = hStar`, `IsMinOn h Set.univ xStar`, `gh xStar = 0`,
`‖x₀ - xStar‖ ^ 2 ≤ (8 / μ) * (h x₀ - hStar)`, and `‖x₀ - xStar‖ ≤ (2 / μ) * ‖gh x₀‖`. -/
theorem exists_isMinOn_univ_of_isPL {L μ hStar : ℝ} {h : E → ℝ} {gh : E → E}
    (hsmooth : HasLipschitzGrad L h gh) (hL : 0 < L)
    (hpl : IsPolyakLojasiewicz μ hStar h gh) (x₀ : E) :
    ∃ xStar : E,
      h xStar = hStar ∧
      IsMinOn h Set.univ xStar ∧
      gh xStar = 0 ∧
      ‖x₀ - xStar‖ ^ 2 ≤ (8 / μ) * (h x₀ - hStar) ∧
      ‖x₀ - xStar‖ ≤ (2 / μ) * ‖gh x₀‖ := by
  have hμ : 0 < μ := hpl.pos
  by_cases h0 : h x₀ = hStar
  · have hmin : IsMinOn h Set.univ x₀ := fun y _ ↦ h0 ▸ hpl.le_apply y
    have hgx : gh x₀ = 0 := hsmooth.grad_eq_zero_of_isMin hmin
    exact ⟨x₀, h0, hmin, hgx, by simp [h0], by simp [hgx]⟩
  let step : E → E := fun x ↦ x - L⁻¹ • gh x
  let u : ℕ → E := fun k ↦ step^[k] x₀
  have hu0 : u 0 = x₀ := rfl
  have hu_step : ∀ k : ℕ, u (k + 1) = u k - L⁻¹ • gh (u k) := fun k ↦
    Function.iterate_succ_apply' step k x₀
  let Δ : ℕ → ℝ := fun k ↦ h (u k) - hStar
  have hΔ_nn : ∀ k : ℕ, 0 ≤ Δ k := fun k ↦ hpl.sub_nonneg (u k)
  have hΔ_dec : ∀ k : ℕ, Δ (k + 1) ≤ Δ k - (2 * L)⁻¹ * ‖gh (u k)‖ ^ 2 := fun k ↦ by
    have hs := _root_.Optimization.exact_descent_inv_le hsmooth hL (u k)
    rw [← hu_step k] at hs
    dsimp only [Δ]; linarith
  have hΔ_contr : ∀ k : ℕ, Δ (k + 1) ≤ (1 - μ / L) * Δ k := fun k ↦ by
    have hp := hpl.two_mul_sub_le_norm_sq (u k)
    have hinv : 0 ≤ (2 * L)⁻¹ := by positivity
    have hmul : (2 * L)⁻¹ * (2 * μ * Δ k) ≤ (2 * L)⁻¹ * ‖gh (u k)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hp hinv
    have hid : (2 * L)⁻¹ * (2 * μ * Δ k) = (μ / L) * Δ k := by field_simp [hL.ne']
    linarith [hΔ_dec k]
  have hΔ0_pos : 0 < Δ 0 :=
    lt_of_le_of_ne (hΔ_nn 0) (fun heq ↦ h0 (by linarith [show Δ 0 = h x₀ - hStar from rfl]))
  have hq_nn : 0 ≤ 1 - μ / L := nonneg_of_mul_nonneg_left ((hΔ_nn 1).trans (hΔ_contr 0)) hΔ0_pos
  have hq_lt1 : 1 - μ / L < 1 := by
    have hpos : 0 < μ / L := div_pos hμ hL
    linarith
  have hΔ_pow : ∀ k : ℕ, Δ k ≤ (1 - μ / L) ^ k * Δ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (hΔ_contr k).trans (mul_le_mul_of_nonneg_left ih hq_nn)
  have hΔ_tend : Tendsto Δ atTop (𝓝 0) :=
    squeeze_zero hΔ_nn hΔ_pow <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).mul_const (Δ 0)
  let C : ℝ := 2 * Real.sqrt (2 / μ)
  have hC_nn : 0 ≤ C := by positivity
  have hstep_sqrt : ∀ k : ℕ, ‖u (k + 1) - u k‖ ≤ C * (Real.sqrt (Δ k) - Real.sqrt (Δ (k + 1))) := by
    intro k
    have hnorm_eq : ‖u (k + 1) - u k‖ = L⁻¹ * ‖gh (u k)‖ := by
      rw [hu_step k, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hL.le)]
    by_cases hgk : ‖gh (u k)‖ = 0
    · rw [hnorm_eq, hgk, mul_zero]
      have hle_Δ : Δ (k + 1) ≤ Δ k := by
        have := hΔ_dec k; rw [hgk, zero_pow two_ne_zero, mul_zero, sub_zero] at this; exact this
      exact mul_nonneg hC_nn (sub_nonneg.2 (Real.sqrt_le_sqrt hle_Δ))
    · have hgk_pos : 0 < ‖gh (u k)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hgk)
      have hle_Δ : Δ (k + 1) ≤ Δ k := by
        have hpos : 0 ≤ (2 * L)⁻¹ * ‖gh (u k)‖ ^ 2 := by positivity
        linarith [hΔ_dec k]
      have hsq_diff :
          (Real.sqrt (Δ k) - Real.sqrt (Δ (k + 1))) *
            (Real.sqrt (Δ k) + Real.sqrt (Δ (k + 1))) = Δ k - Δ (k + 1) := by
        nlinarith [Real.sq_sqrt (hΔ_nn k), Real.sq_sqrt (hΔ_nn (k + 1))]
      have hsum_sqrt :
          Real.sqrt (Δ k) + Real.sqrt (Δ (k + 1)) ≤ 2 * ‖gh (u k)‖ / Real.sqrt (2 * μ) := by
        have h1 : Real.sqrt (Δ (k + 1)) ≤ Real.sqrt (Δ k) := Real.sqrt_le_sqrt hle_Δ
        have h2 : Δ k ≤ ‖gh (u k)‖ ^ 2 / (2 * μ) := by
          rw [le_div_iff₀ (by positivity)]
          linarith [hpl.two_mul_sub_le_norm_sq (u k)]
        have h3 : Real.sqrt (Δ k) ≤ ‖gh (u k)‖ / Real.sqrt (2 * μ) := by
          calc Real.sqrt (Δ k) ≤ Real.sqrt (‖gh (u k)‖ ^ 2 / (2 * μ)) := Real.sqrt_le_sqrt h2
            _ = ‖gh (u k)‖ / Real.sqrt (2 * μ) := by
                rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        linarith [show 2 * (‖gh (u k)‖ / Real.sqrt (2 * μ)) =
          2 * ‖gh (u k)‖ / Real.sqrt (2 * μ) by ring]
      have hdiv_ge : (2 * L)⁻¹ * ‖gh (u k)‖ ^ 2 / (2 * ‖gh (u k)‖ / Real.sqrt (2 * μ)) ≤
          Real.sqrt (Δ k) - Real.sqrt (Δ (k + 1)) := by
        rw [div_le_iff₀ (by positivity)]
        calc (2 * L)⁻¹ * ‖gh (u k)‖ ^ 2 ≤ Δ k - Δ (k + 1) := by linarith [hΔ_dec k]
          _ = (Real.sqrt (Δ k) - Real.sqrt (Δ (k + 1))) *
                (Real.sqrt (Δ k) + Real.sqrt (Δ (k + 1))) := hsq_diff.symm
          _ ≤ (Real.sqrt (Δ k) - Real.sqrt (Δ (k + 1))) *
                (2 * ‖gh (u k)‖ / Real.sqrt (2 * μ)) := by
              refine mul_le_mul_of_nonneg_left hsum_sqrt (sub_nonneg.2 (Real.sqrt_le_sqrt hle_Δ))
      have hC_alt : C = 4 / Real.sqrt (2 * μ) := by
        dsimp only [C]
        rw [Real.sqrt_mul (by norm_num) μ, Real.sqrt_div (by norm_num) μ]
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
        have hsμ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
        rw [← mul_div_assoc, eq_div_iff (mul_ne_zero hs2 hsμ)]
        calc 2 * Real.sqrt 2 / Real.sqrt μ * (Real.sqrt 2 * Real.sqrt μ)
            = 2 * (Real.sqrt 2 * Real.sqrt 2) := by field_simp
          _ = 4 := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
      have hmul_C :
          L⁻¹ * ‖gh (u k)‖ ≤ C * (Real.sqrt (Δ k) - Real.sqrt (Δ (k + 1))) := by
        have hLHS : L⁻¹ * ‖gh (u k)‖ =
            C * ((2 * L)⁻¹ * ‖gh (u k)‖ ^ 2 / (2 * ‖gh (u k)‖ / Real.sqrt (2 * μ))) := by
          have hs2μ : Real.sqrt (2 * μ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
          rw [hC_alt]
          field_simp [hL.ne', hgk_pos.ne', hs2μ]
          ring
        rw [hLHS]
        exact mul_le_mul_of_nonneg_left hdiv_ge hC_nn
      linarith
  have hdist_le : ∀ m n : ℕ, m ≤ n →
      dist (u m) (u n) ≤ C * (Real.sqrt (Δ m) - Real.sqrt (Δ n)) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n _hmn ih =>
      calc dist (u m) (u (n + 1))
          ≤ dist (u m) (u n) + dist (u n) (u (n + 1)) := dist_triangle _ _ _
        _ = dist (u m) (u n) + ‖u (n + 1) - u n‖ := by
            rw [dist_eq_norm (u n), norm_sub_rev (u n)]
        _ ≤ C * (Real.sqrt (Δ m) - Real.sqrt (Δ n)) +
              C * (Real.sqrt (Δ n) - Real.sqrt (Δ (n + 1))) := add_le_add ih (hstep_sqrt n)
        _ = C * (Real.sqrt (Δ m) - Real.sqrt (Δ (n + 1))) := by ring
  have hdist_m : ∀ m n : ℕ, m ≤ n → dist (u m) (u n) ≤ C * Real.sqrt (Δ m) := fun m n hmn ↦
    (hdist_le m n hmn).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _)) hC_nn)
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim : Tendsto (fun m ↦ C * Real.sqrt (Δ m)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul (hΔ_tend.sqrt)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim) ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · have h1 := hdist_m m n hmn
      have h2 : C * Real.sqrt (Δ m) < ε := by
        simpa [Real.dist_eq, abs_of_nonneg hC_nn, abs_of_nonneg (Real.sqrt_nonneg _)] using hN m hm
      exact h1.trans_lt h2
    · have h1 : dist (u m) (u n) = dist (u n) (u m) := dist_comm _ _
      rw [h1]
      have h2 : C * Real.sqrt (Δ n) < ε := by
        simpa [Real.dist_eq, abs_of_nonneg hC_nn, abs_of_nonneg (Real.sqrt_nonneg _)] using hN n hn
      exact (hdist_m n m hnm).trans_lt h2
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hh_lim : Tendsto (fun k ↦ h (u k)) atTop (𝓝 (h xStar)) :=
    hsmooth.continuous.continuousAt.tendsto.comp hxStar
  have hΔ_lim : Tendsto Δ atTop (𝓝 (h xStar - hStar)) := hh_lim.sub tendsto_const_nhds
  have hhStar : h xStar = hStar := sub_eq_zero.1 (tendsto_nhds_unique hΔ_lim hΔ_tend)
  have hmin : IsMinOn h Set.univ xStar := fun y _ ↦ hhStar ▸ hpl.le_apply y
  have hgx : gh xStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  have hdist0 : dist x₀ xStar ≤ C * Real.sqrt (Δ 0) :=
    le_of_tendsto (tendsto_const_nhds.dist hxStar) (Eventually.of_forall fun n ↦ by
      simpa [hu0] using hdist_m 0 n (Nat.zero_le n))
  have hnorm_le : ‖x₀ - xStar‖ ≤ C * Real.sqrt (h x₀ - hStar) := by
    simpa [dist_eq_norm, Δ, hu0] using hdist0
  have hnorm_sq : ‖x₀ - xStar‖ ^ 2 ≤ (8 / μ) * (h x₀ - hStar) := by
    calc ‖x₀ - xStar‖ ^ 2
        ≤ (C * Real.sqrt (h x₀ - hStar)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = 2 ^ 2 * (2 / μ) * (h x₀ - hStar) := by
          dsimp only [C]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (hpl.sub_nonneg x₀)]
      _ = (8 / μ) * (h x₀ - hStar) := by ring
  have hnorm_eb : ‖x₀ - xStar‖ ≤ (2 / μ) * ‖gh x₀‖ := by
    have hΔ0_le : h x₀ - hStar ≤ ‖gh x₀‖ ^ 2 / (2 * μ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [hpl.two_mul_sub_le_norm_sq x₀]
    have hsqrt_le : Real.sqrt (h x₀ - hStar) ≤ ‖gh x₀‖ / Real.sqrt (2 * μ) := by
      calc Real.sqrt (h x₀ - hStar) ≤ Real.sqrt (‖gh x₀‖ ^ 2 / (2 * μ)) :=
            Real.sqrt_le_sqrt hΔ0_le
        _ = ‖gh x₀‖ / Real.sqrt (2 * μ) := by
            rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have hC_div : C * (‖gh x₀‖ / Real.sqrt (2 * μ)) = (2 / μ) * ‖gh x₀‖ := by
      calc C * (‖gh x₀‖ / Real.sqrt (2 * μ))
          = (2 * (Real.sqrt 2 / Real.sqrt μ)) * (‖gh x₀‖ / (Real.sqrt 2 * Real.sqrt μ)) := by
              dsimp only [C]; rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
        _ = (2 / (Real.sqrt μ * Real.sqrt μ)) * ‖gh x₀‖ := by
              have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
              have hsμ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
              field_simp
        _ = (2 / μ) * ‖gh x₀‖ := by rw [Real.mul_self_sqrt hμ.le]
    exact hnorm_le.trans ((mul_le_mul_of_nonneg_left hsqrt_le hC_nn).trans_eq hC_div)
  exact ⟨xStar, hhStar, hmin, hgx, hnorm_sq, hnorm_eb⟩

/-- Dual PL global maximizer attainment, quadratic growth, and gradient error bound for `f x`
on a real Hilbert space `Y`. -/
theorem exists_isMaxOn_supValue_of_dualPL {X Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {L μ₂ : ℝ} {f : X → Y → ℝ} {gy : X → Y → Y} {x : X}
    (hsmooth : HasLipschitzGrad L (f x) (gy x)) (hL : 0 < L)
    (hpl : IsPolyakLojasiewicz μ₂ (-supValue f x) (-f x) (fun y ↦ -gy x y)) (y₀ : Y) :
    ∃ yStar : Y,
      f x yStar = supValue f x ∧
      IsMaxOn (f x) Set.univ yStar ∧
      gy x yStar = 0 ∧
      ‖y₀ - yStar‖ ^ 2 ≤ (8 / μ₂) * (supValue f x - f x y₀) ∧
      ‖y₀ - yStar‖ ≤ (2 / μ₂) * ‖gy x y₀‖ := by
  obtain ⟨yStar, hy_eq, hy_min, hy_g, hsq, heb⟩ :=
    exists_isMinOn_univ_of_isPL hsmooth.neg hL hpl y₀
  refine ⟨yStar, ?_, fun y _ ↦ ?_, by simpa using hy_g, ?_, by simpa using heb⟩
  · simp only [Pi.neg_apply, neg_inj] at hy_eq; exact hy_eq
  · have hm := hy_min (Set.mem_univ y)
    simp only [Pi.neg_apply, neg_le_neg_iff] at hm; exact hm
  · simp only [Pi.neg_apply] at hsq; linarith

end PLAttainment

/-! ### 3. Envelope smoothness and primal PL transfer under two-sided PL -/

section EnvelopeSmoothness

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace X] in
/-- **Envelope Fréchet differentiability under dual PL** (Nouiehed et al. 2019; Yang–Kiyavash–He
2020): if `(f, gx, gy)` is jointly `L`-smooth (`0 < L`) and dual `μ₂`-PL, then at every `x₁` and
every global maximizer `y₁` of `f x₁`, `supValue f` is Fréchet differentiable at `x₁` with
derivative `innerSL ℝ (gx x₁ y₁)` (so `gradient (supValue f) x₁ = gx x₁ y₁`). -/
theorem hasFDerivAt_supValue_of_dualPL {L μ₂ : ℝ} {f : X → Y → ℝ} {gx : X → Y → X}
    {gy : X → Y → Y} (hjoint : HasJointLipschitzGrad L f gx gy) (hL : 0 < L)
    (hpl : ∀ x : X, IsPolyakLojasiewicz μ₂ (-supValue f x) (-f x) (fun y ↦ -gy x y))
    {x₁ : X} {y₁ : Y} (hy₁ : IsMaxOn (f x₁) Set.univ y₁) :
    HasFDerivAt (supValue f) (innerSL ℝ (gx x₁ y₁)) x₁ := by
  have hμ₂ : 0 < μ₂ := (hpl x₁).pos
  have hbdd₁ : BddAbove (Set.range (f x₁)) :=
    ⟨f x₁ y₁, by rintro _ ⟨y, hy⟩; rw [← hy]; exact hy₁ (Set.mem_univ y)⟩
  have hsup₁ : supValue f x₁ = f x₁ y₁ :=
    le_antisymm (csSup_le (Set.range_nonempty (f x₁)) fun _ ⟨y, hy⟩ ↦ hy ▸ hy₁ (Set.mem_univ y))
      (le_supValue_of_bddAbove hbdd₁ y₁)
  have hgy₁ : gy x₁ y₁ = 0 := by
    have h0 := (hjoint.hasLipschitzGrad_snd x₁).neg.grad_eq_zero_of_isMin
      (fun y _ ↦ neg_le_neg (hy₁ (Set.mem_univ y)))
    simpa using h0
  have hquad : ∀ x₂ : X,
      |supValue f x₂ - supValue f x₁ - ⟪gx x₁ y₁, x₂ - x₁⟫_ℝ| ≤
        (L / 2 + 2 * L ^ 2 / μ₂) * ‖x₂ - x₁‖ ^ 2 := by
    intro x₂
    obtain ⟨y₂, hsup₂, hy₂, -, -, heb⟩ :=
      exists_isMaxOn_supValue_of_dualPL (hjoint.hasLipschitzGrad_snd x₂) hL (hpl x₂) y₁
    have hgy_bd : ‖gy x₂ y₁‖ ≤ L * ‖x₂ - x₁‖ := by
      simpa [hgy₁] using hjoint.norm_snd_sub_fst_le x₂ x₁ y₁
    have hy_dist : ‖y₁ - y₂‖ ≤ (2 * L / μ₂) * ‖x₂ - x₁‖ := by
      have h1 := heb.trans (mul_le_mul_of_nonneg_left hgy_bd (by positivity))
      linarith [show (2 / μ₂) * (L * ‖x₂ - x₁‖) = (2 * L / μ₂) * ‖x₂ - x₁‖ by ring]
    have hbdd₂ : BddAbove (Set.range (f x₂)) :=
      ⟨f x₂ y₂, by rintro _ ⟨y, hy⟩; rw [← hy]; exact hy₂ (Set.mem_univ y)⟩
    have hlow : -(L / 2 * ‖x₂ - x₁‖ ^ 2) ≤
        supValue f x₂ - supValue f x₁ - ⟪gx x₁ y₁, x₂ - x₁⟫_ℝ := by
      have hsm := (hjoint.hasLipschitzGrad_fst y₁).abs_sub_sub_inner_le x₁ x₂
      have hle : f x₂ y₁ ≤ supValue f x₂ := le_supValue_of_bddAbove hbdd₂ y₁
      linarith [(abs_le.1 hsm).1]
    have hupp : supValue f x₂ - supValue f x₁ - ⟪gx x₁ y₁, x₂ - x₁⟫_ℝ ≤
        (L / 2 + 2 * L ^ 2 / μ₂) * ‖x₂ - x₁‖ ^ 2 := by
      have h1 : supValue f x₂ - supValue f x₁ ≤ f x₂ y₂ - f x₁ y₂ := by
        have hy₂_le : f x₁ y₂ ≤ f x₁ y₁ := hy₁ (Set.mem_univ y₂)
        linarith
      have h2 : f x₂ y₂ - f x₁ y₂ - ⟪gx x₁ y₂, x₂ - x₁⟫_ℝ ≤ L / 2 * ‖x₂ - x₁‖ ^ 2 :=
        (abs_le.1 ((hjoint.hasLipschitzGrad_fst y₂).abs_sub_sub_inner_le x₁ x₂)).2
      have h3 : ⟪gx x₁ y₂ - gx x₁ y₁, x₂ - x₁⟫_ℝ ≤ (2 * L ^ 2 / μ₂) * ‖x₂ - x₁‖ ^ 2 := by
        calc ⟪gx x₁ y₂ - gx x₁ y₁, x₂ - x₁⟫_ℝ
            ≤ ‖gx x₁ y₂ - gx x₁ y₁‖ * ‖x₂ - x₁‖ := real_inner_le_norm _ _
          _ ≤ (L * ‖y₂ - y₁‖) * ‖x₂ - x₁‖ :=
              mul_le_mul_of_nonneg_right (hjoint.norm_fst_sub_snd_le x₁ y₂ y₁) (norm_nonneg _)
          _ ≤ (L * ((2 * L / μ₂) * ‖x₂ - x₁‖)) * ‖x₂ - x₁‖ := by
              rw [norm_sub_rev y₂ y₁]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hy_dist hL.le) (norm_nonneg _)
          _ = (2 * L ^ 2 / μ₂) * ‖x₂ - x₁‖ ^ 2 := by ring
      have h4 : ⟪gx x₁ y₂, x₂ - x₁⟫_ℝ =
          ⟪gx x₁ y₁, x₂ - x₁⟫_ℝ + ⟪gx x₁ y₂ - gx x₁ y₁, x₂ - x₁⟫_ℝ := by
        rw [← inner_add_left, add_sub_cancel]
      linarith
    refine abs_le.2 ⟨?_, hupp⟩
    have hnn : 0 ≤ (2 * L ^ 2 / μ₂) * ‖x₂ - x₁‖ ^ 2 := by positivity
    linarith
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set M : ℝ := L / 2 + 2 * L ^ 2 / μ₂ + 1
  have hM : 0 < M := by positivity
  refine Metric.eventually_nhds_iff.2 ⟨ε / M, div_pos hε hM, fun x₂ hx₂ ↦ ?_⟩
  have hq := hquad x₂
  simp only [innerSL_apply_apply, Real.norm_eq_abs]
  have hx_lt : ‖x₂ - x₁‖ ≤ ε / M := by simpa [dist_eq_norm] using hx₂.le
  calc |supValue f x₂ - supValue f x₁ - ⟪gx x₁ y₁, x₂ - x₁⟫_ℝ|
      ≤ (L / 2 + 2 * L ^ 2 / μ₂) * ‖x₂ - x₁‖ ^ 2 := hq
    _ ≤ M * ‖x₂ - x₁‖ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (sq_nonneg _)
    _ = (M * ‖x₂ - x₁‖) * ‖x₂ - x₁‖ := by ring
    _ ≤ (M * (ε / M)) * ‖x₂ - x₁‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_lt hM.le) (norm_nonneg _)
    _ = ε * ‖x₂ - x₁‖ := by field_simp [hM.ne']

/-- Gradient formula `gradient (supValue f) x = gx x y*` at any global maximizer `y*` of `f x`. -/
theorem gradient_supValue_eq_of_isMaxOn {L μ₂ : ℝ} {f : X → Y → ℝ} {gx : X → Y → X}
    {gy : X → Y → Y} (hjoint : HasJointLipschitzGrad L f gx gy) (hL : 0 < L)
    (hpl : ∀ x : X, IsPolyakLojasiewicz μ₂ (-supValue f x) (-f x) (fun y ↦ -gy x y))
    {x : X} {y : Y} (hy : IsMaxOn (f x) Set.univ y) :
    gradient (supValue f) x = gx x y :=
  (_root_.Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2
    (hasFDerivAt_supValue_of_dualPL hjoint hL hpl hy)).gradient

/-- **Lipschitz gradient of the upper envelope under dual PL**: `supValue f` satisfies
`HasLipschitzGrad (L + 2 * L ^ 2 / μ₂) (supValue f) (gradient (supValue f))`. -/
theorem hasLipschitzGrad_supValue_of_dualPL {L μ₂ : ℝ} {f : X → Y → ℝ} {gx : X → Y → X}
    {gy : X → Y → Y} (hjoint : HasJointLipschitzGrad L f gx gy) (hL : 0 < L)
    (hpl : ∀ x : X, IsPolyakLojasiewicz μ₂ (-supValue f x) (-f x) (fun y ↦ -gy x y)) :
    HasLipschitzGrad (L + 2 * L ^ 2 / μ₂) (supValue f) (gradient (supValue f)) := by
  have hμ₂ : 0 < μ₂ := (hpl 0).pos
  refine ⟨by positivity, fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · obtain ⟨y, -, hy, -⟩ :=
      exists_isMaxOn_supValue_of_dualPL (hjoint.hasLipschitzGrad_snd x) hL (hpl x) 0
    rw [gradient_supValue_eq_of_isMaxOn hjoint hL hpl hy]
    exact hasFDerivAt_supValue_of_dualPL hjoint hL hpl hy
  · obtain ⟨y₁, -, hy₁, hgy₁, -⟩ :=
      exists_isMaxOn_supValue_of_dualPL (hjoint.hasLipschitzGrad_snd x₁) hL (hpl x₁) 0
    obtain ⟨y₂, -, hy₂, -, -, heb⟩ :=
      exists_isMaxOn_supValue_of_dualPL (hjoint.hasLipschitzGrad_snd x₂) hL (hpl x₂) y₁
    have hgy_bd : ‖gy x₂ y₁‖ ≤ L * ‖x₂ - x₁‖ := by
      simpa [hgy₁] using hjoint.norm_snd_sub_fst_le x₂ x₁ y₁
    have hy_dist : ‖y₁ - y₂‖ ≤ (2 * L / μ₂) * ‖x₂ - x₁‖ := by
      have h1 := heb.trans (mul_le_mul_of_nonneg_left hgy_bd (by positivity))
      linarith [show (2 / μ₂) * (L * ‖x₂ - x₁‖) = (2 * L / μ₂) * ‖x₂ - x₁‖ by ring]
    rw [gradient_supValue_eq_of_isMaxOn hjoint hL hpl hy₁,
      gradient_supValue_eq_of_isMaxOn hjoint hL hpl hy₂]
    calc ‖gx x₁ y₁ - gx x₂ y₂‖
        ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := hjoint.norm_fst_sub_le x₁ x₂ y₁ y₂
      _ ≤ L * (‖x₁ - x₂‖ + (2 * L / μ₂) * ‖x₁ - x₂‖) := by
          rw [norm_sub_rev x₂ x₁] at hy_dist
          exact mul_le_mul_of_nonneg_left (add_le_add_right hy_dist _) hL.le
      _ = (L + 2 * L ^ 2 / μ₂) * ‖x₁ - x₂‖ := by ring

/-- **Primal PL transfer under two-sided PL**: if `(f, gx, gy)` is jointly `L`-smooth (`0 < L`)
and satisfies `IsTwoSidedPL μ₁ μ₂ f gx gy`, then the upper envelope `supValue f` satisfies
`IsPolyakLojasiewicz μ₁ (sInf (Set.range (supValue f))) (supValue f) (gradient (supValue f))`. -/
theorem IsTwoSidedPL.isPolyakLojasiewicz_supValue [Nonempty Y] {L μ₁ μ₂ : ℝ} {f : X → Y → ℝ}
    {gx : X → Y → X} {gy : X → Y → Y} (hjoint : HasJointLipschitzGrad L f gx gy) (hL : 0 < L)
    (htwo : IsTwoSidedPL μ₁ μ₂ f gx gy) :
    IsPolyakLojasiewicz μ₁ (sInf (Set.range (supValue f)))
      (supValue f) (gradient (supValue f)) := by
  have hbdd := htwo.bddBelow_range_supValue
  refine ⟨htwo.1, fun x ↦ ⟨csInf_le hbdd ⟨x, rfl⟩, ?_⟩⟩
  obtain ⟨y, hy_eq, hy_max, -⟩ :=
    exists_isMaxOn_supValue_of_dualPL (hjoint.hasLipschitzGrad_snd x) hL (htwo.2.2.2 x).2 0
  have hgrad := gradient_supValue_eq_of_isMaxOn hjoint hL (fun z ↦ (htwo.2.2.2 z).2) hy_max
  have hsInf_le : sInf (Set.range fun x' : X ↦ f x' y) ≤ sInf (Set.range (supValue f)) := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨x', rfl⟩
    exact (csInf_le (htwo.2.2.1 y).1 ⟨x', rfl⟩).trans
      (le_supValue_of_bddAbove (htwo.2.2.2 x').1 y)
  have hpl_y := (htwo.2.2.1 y).2.two_mul_sub_le_norm_sq x
  rw [hgrad]
  have hmul : 2 * μ₁ * (supValue f x - sInf (Set.range (supValue f))) ≤
      2 * μ₁ * (f x y - sInf (Set.range fun x' : X ↦ f x' y)) := by
    rw [hy_eq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [htwo.1])
  exact hmul.trans hpl_y

end EnvelopeSmoothness

/-! ### 4. Linear convergence of Alternating Gradient Descent–Ascent (Alt-GDA) -/

section AltGDA

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **One-step Lyapunov potential contraction for Alt-GDA under two-sided PL**
(Yang–Kiyavash–He 2020, Theorem 3.1): for `Φ := supValue f`, `ΦStar := sInf (Set.range Φ)`, and
Lyapunov potential `V x y := (Φ x - ΦStar) + (1 / 12) * (Φ x - f x y)`, one alternating step
`x' = x - η₁ • gx x y`, `y' = y + η₂ • gy x' y` satisfies
`V x' y' ≤ max (1 - η₁ * μ₁ / 2) (1 - η₂ * μ₂ / 2) * V x y`. -/
theorem altGDA_potential_contraction_of_twoSidedPL [Nonempty Y] {L μ₁ μ₂ η₁ η₂ : ℝ}
    {f : X → Y → ℝ} {gx : X → Y → X} {gy : X → Y → Y}
    (hjoint : HasJointLipschitzGrad L f gx gy) (hL : 0 < L)
    (htwo : IsTwoSidedPL μ₁ μ₂ f gx gy)
    (hη₂_pos : 0 < η₂) (hη₂_L : η₂ * L ≤ 1) (hη₂_μ : η₂ * μ₂ ≤ 1)
    (hη₁_pos : 0 < η₁) (hη₁_LΦ : η₁ * (L + 2 * L ^ 2 / μ₂) ≤ 1)
    (hscale : 192 * η₁ * L ^ 2 ≤ η₂ * μ₂ ^ 2)
    (x : X) (y : Y) :
    let Φ := supValue f
    let ΦStar := sInf (Set.range Φ)
    let x' := x - η₁ • gx x y
    let y' := y + η₂ • gy x' y
    (Φ x' - ΦStar) + (1 / 12 : ℝ) * (Φ x' - f x' y') ≤
      max (1 - η₁ * μ₁ / 2) (1 - η₂ * μ₂ / 2) *
        ((Φ x - ΦStar) + (1 / 12 : ℝ) * (Φ x - f x y)) := by
  intro Φ ΦStar x' y'
  have hμ₂ : 0 < μ₂ := htwo.2.1
  have hpl_y : ∀ z : X, IsPolyakLojasiewicz μ₂ (-Φ z) (-f z) (fun w ↦ -gy z w) :=
    fun z ↦ (htwo.2.2.2 z).2
  have hsm_Φ := hasLipschitzGrad_supValue_of_dualPL hjoint hL hpl_y
  have hpl_Φ := htwo.isPolyakLojasiewicz_supValue hjoint hL
  obtain ⟨yStar, -, hyStar_max, -, hy_qg, -⟩ :=
    exists_isMaxOn_supValue_of_dualPL (hjoint.hasLipschitzGrad_snd x) hL (hpl_y x) y
  have hgrad_Φ : gradient Φ x = gx x yStar :=
    gradient_supValue_eq_of_isMaxOn hjoint hL hpl_y hyStar_max
  have herr_sq : ‖gradient Φ x - gx x y‖ ^ 2 ≤ (8 * L ^ 2 / μ₂) * (Φ x - f x y) := by
    rw [hgrad_Φ]
    calc ‖gx x yStar - gx x y‖ ^ 2
        ≤ (L * ‖yStar - y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hjoint.norm_fst_sub_snd_le x yStar y) 2
      _ = L ^ 2 * ‖y - yStar‖ ^ 2 := by rw [norm_sub_rev yStar y]; ring
      _ ≤ L ^ 2 * ((8 / μ₂) * (Φ x - f x y)) :=
          mul_le_mul_of_nonneg_left hy_qg (sq_nonneg L)
      _ = (8 * L ^ 2 / μ₂) * (Φ x - f x y) := by ring
  have hΦ_desc : Φ x' - Φ x ≤
      -(η₁ / 2) * ‖gradient Φ x‖ ^ 2 + (η₁ / 2) * ‖gradient Φ x - gx x y‖ ^ 2 := by
    have hs := _root_.Optimization.inexact_descent_step_le hsm_Φ η₁ x (gx x y)
    have hid : 2 * ⟪gradient Φ x, gx x y⟫_ℝ =
        ‖gradient Φ x‖ ^ 2 + ‖gx x y‖ ^ 2 - ‖gradient Φ x - gx x y‖ ^ 2 := by
      rw [norm_sub_sq_real]; ring
    have hquad : (L + 2 * L ^ 2 / μ₂) / 2 * η₁ ^ 2 ≤ η₁ / 2 := by nlinarith
    have hmul : (L + 2 * L ^ 2 / μ₂) / 2 * η₁ ^ 2 * ‖gx x y‖ ^ 2 ≤ (η₁ / 2) * ‖gx x y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hquad (sq_nonneg _)
    change Φ x' ≤ Φ x - η₁ * ⟪gradient Φ x, gx x y⟫_ℝ +
      (L + 2 * L ^ 2 / μ₂) / 2 * η₁ ^ 2 * ‖gx x y‖ ^ 2 at hs
    rw [show η₁ * ⟪gradient Φ x, gx x y⟫_ℝ = (η₁ / 2) * (2 * ⟪gradient Φ x, gx x y⟫_ℝ) by ring,
      hid] at hs
    linarith
  have hdual_contr : Φ x' - f x' y' ≤ (1 - η₂ * μ₂) * (Φ x' - f x' y) := by
    have hpl' := hpl_y x'
    have hpl_gap : 2 * μ₂ * (Φ x' - f x' y) ≤ ‖gy x' y‖ ^ 2 := by
      have h := hpl'.two_mul_sub_le_norm_sq y
      simp only [Pi.neg_apply, norm_neg] at h
      linarith
    have hstep := _root_.Optimization.exact_ascent_step_ge (hjoint.hasLipschitzGrad_snd x') η₂ y
    have hcoef : η₂ / 2 * ‖gy x' y‖ ^ 2 ≤ η₂ * (2 - η₂ * L) / 2 * ‖gy x' y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hpl_gap (by linarith : 0 ≤ η₂ / 2)
    have hid : η₂ / 2 * (2 * μ₂ * (Φ x' - f x' y)) = η₂ * μ₂ * (Φ x' - f x' y) := by ring
    change f x' y + η₂ * (2 - η₂ * L) / 2 * ‖gy x' y‖ ^ 2 ≤ f x' y' at hstep
    linarith [hid, hcoef, hmul, hstep]
  have hfx_diff : f x y - f x' y ≤ 3 * (η₁ / 2) * ‖gx x y‖ ^ 2 := by
    have hs := (hjoint.hasLipschitzGrad_fst y).neg.apply_le_add_inner_add_div_norm_sq x x'
    simp only [Pi.neg_apply, inner_neg_left] at hs
    have hx_sub : x' - x = -(η₁ • gx x y) := by simp [x']
    rw [hx_sub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg hη₁_pos.le] at hs
    have hLη₁ : η₁ * L ≤ 1 := hη₁_LΦ.trans' <| by
      nlinarith [show 0 ≤ η₁ * (2 * L ^ 2 / μ₂) by positivity]
    have hcoef : η₁ + L / 2 * η₁ ^ 2 ≤ 3 * (η₁ / 2) := by nlinarith
    have hmul : (η₁ + L / 2 * η₁ ^ 2) * ‖gx x y‖ ^ 2 ≤ 3 * (η₁ / 2) * ‖gx x y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    have hid : -(η₁ * ‖gx x y‖ ^ 2) + L / 2 * (η₁ * ‖gx x y‖) ^ 2 =
        -((η₁ - L / 2 * η₁ ^ 2) * ‖gx x y‖ ^ 2) := by ring
    linarith [hid, hmul, hs]
  have hgx_split : ‖gx x y‖ ^ 2 ≤ 2 * ‖gradient Φ x‖ ^ 2 + 2 * ‖gradient Φ x - gx x y‖ ^ 2 := by
    have hsub : gx x y = gradient Φ x - (gradient Φ x - gx x y) := by abel
    have hn : ‖gx x y‖ ≤ ‖gradient Φ x‖ + ‖gradient Φ x - gx x y‖ := by
      calc ‖gx x y‖ = ‖gradient Φ x - (gradient Φ x - gx x y)‖ := by rw [← hsub]
        _ ≤ ‖gradient Φ x‖ + ‖gradient Φ x - gx x y‖ := norm_sub_le _ _
    have hsq : ‖gx x y‖ ^ 2 ≤ (‖gradient Φ x‖ + ‖gradient Φ x - gx x y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖gradient Φ x‖ - ‖gradient Φ x - gx x y‖)]
  have h1η₂ : 0 ≤ 1 - η₂ * μ₂ := by linarith
  have hgap_x' : Φ x' - f x' y ≤
      (Φ x - f x y) + (5 / 2 : ℝ) * η₁ * ‖gradient Φ x‖ ^ 2 +
        (7 / 2 : ℝ) * η₁ * ‖gradient Φ x - gx x y‖ ^ 2 := by
    have hsplit : Φ x' - f x' y = (Φ x' - Φ x) + (Φ x - f x y) + (f x y - f x' y) := by ring
    have hmul_g : 3 * (η₁ / 2) * ‖gx x y‖ ^ 2 ≤
        3 * η₁ * ‖gradient Φ x‖ ^ 2 + 3 * η₁ * ‖gradient Φ x - gx x y‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hgx_split (by positivity : 0 ≤ 3 * (η₁ / 2))
      linarith
    linarith [hsplit, hΦ_desc, hfx_diff, hmul_g]
  have hdual_comb : (1 / 12 : ℝ) * (Φ x' - f x' y') ≤
      (1 / 12 : ℝ) * (1 - η₂ * μ₂) * (Φ x - f x y) +
        (5 / 24 : ℝ) * η₁ * ‖gradient Φ x‖ ^ 2 +
        (7 / 24 : ℝ) * η₁ * ‖gradient Φ x - gx x y‖ ^ 2 := by
    have h1 : (1 / 12 : ℝ) * (Φ x' - f x' y') ≤
        (1 / 12 : ℝ) * ((1 - η₂ * μ₂) * (Φ x' - f x' y)) := by linarith
    have h2 : (1 - η₂ * μ₂) * (Φ x' - f x' y) ≤
        (1 - η₂ * μ₂) * ((Φ x - f x y) + (5 / 2 : ℝ) * η₁ * ‖gradient Φ x‖ ^ 2 +
          (7 / 2 : ℝ) * η₁ * ‖gradient Φ x - gx x y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hgap_x' h1η₂
    have h3 : (1 - η₂ * μ₂) * ((5 / 2 : ℝ) * η₁ * ‖gradient Φ x‖ ^ 2 +
          (7 / 2 : ℝ) * η₁ * ‖gradient Φ x - gx x y‖ ^ 2) ≤
        1 * ((5 / 2 : ℝ) * η₁ * ‖gradient Φ x‖ ^ 2 +
          (7 / 2 : ℝ) * η₁ * ‖gradient Φ x - gx x y‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [mul_pos hη₂_pos hμ₂]) (by positivity)
    linarith [h1, h2, h3]
  have hV_step : (Φ x' - ΦStar) + (1 / 12 : ℝ) * (Φ x' - f x' y') ≤
      (Φ x - ΦStar) - (η₁ / 4) * ‖gradient Φ x‖ ^ 2 +
        (1 / 12 : ℝ) * (1 - η₂ * μ₂) * (Φ x - f x y) +
        (19 / 24 : ℝ) * η₁ * ‖gradient Φ x - gx x y‖ ^ 2 := by
    have hnn_g : 0 ≤ η₁ * ‖gradient Φ x‖ ^ 2 := by positivity
    linarith [hΦ_desc, hdual_comb]
  have hpl_Φx : 2 * μ₁ * (Φ x - ΦStar) ≤ ‖gradient Φ x‖ ^ 2 := hpl_Φ.two_mul_sub_le_norm_sq x
  have hterm_x : -(η₁ / 4) * ‖gradient Φ x‖ ^ 2 ≤ -(η₁ * μ₁ / 2) * (Φ x - ΦStar) := by
    have hm : (η₁ / 4) * (2 * μ₁ * (Φ x - ΦStar)) ≤ (η₁ / 4) * ‖gradient Φ x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hpl_Φx (by positivity)
    linarith
  have hterm_y : (19 / 24 : ℝ) * η₁ * ‖gradient Φ x - gx x y‖ ^ 2 ≤
      (1 / 24 : ℝ) * (η₂ * μ₂) * (Φ x - f x y) := by
    have h1 : (19 / 24 : ℝ) * η₁ * ‖gradient Φ x - gx x y‖ ^ 2 ≤
        (19 / 24 : ℝ) * η₁ * ((8 * L ^ 2 / μ₂) * (Φ x - f x y)) :=
      mul_le_mul_of_nonneg_left herr_sq (by positivity)
    have h2 : (19 / 24 : ℝ) * η₁ * (8 * L ^ 2 / μ₂) ≤ (1 / 24 : ℝ) * (η₂ * μ₂) := by
      have hmul : 152 * η₁ * L ^ 2 ≤ η₂ * μ₂ ^ 2 := by
        nlinarith [show 0 ≤ η₁ * L ^ 2 by positivity]
      rw [show (19 / 24 : ℝ) * η₁ * (8 * L ^ 2 / μ₂) = (152 * η₁ * L ^ 2) / (24 * μ₂) by ring,
        show (1 / 24 : ℝ) * (η₂ * μ₂) = (η₂ * μ₂ ^ 2) / (24 * μ₂) by field_simp [hμ₂.ne']]
      exact div_le_div_of_nonneg_right hmul (by positivity)
    have hgap_nn : 0 ≤ Φ x - f x y := by
      have h := (hpl_y x).sub_nonneg y
      simp only [Pi.neg_apply] at h; linarith
    exact h1.trans (by linarith [mul_le_mul_of_nonneg_right h2 hgap_nn])
  set ρ := max (1 - η₁ * μ₁ / 2) (1 - η₂ * μ₂ / 2)
  have hΦ_nn : 0 ≤ Φ x - ΦStar := hpl_Φ.sub_nonneg x
  have hgap_nn : 0 ≤ Φ x - f x y := by
    have h := (hpl_y x).sub_nonneg y
    simp only [Pi.neg_apply] at h; linarith
  have h1 : (1 - η₁ * μ₁ / 2) * (Φ x - ΦStar) ≤ ρ * (Φ x - ΦStar) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hΦ_nn
  have h2 : (1 - η₂ * μ₂ / 2) * ((1 / 12 : ℝ) * (Φ x - f x y)) ≤
      ρ * ((1 / 12 : ℝ) * (Φ x - f x y)) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  linarith

/-- **Iterated linear convergence of Alt-GDA under two-sided PL**:
for `V t := (supValue f (x t) - ΦStar) + (1 / 12) * (supValue f (x t) - f (x t) (y t))`,
every `t : ℕ` satisfies `supValue f (x t) - ΦStar ≤ V t ≤ ρ ^ t * V 0` where
`ρ = max (1 - η₁ * μ₁ / 2) (1 - η₂ * μ₂ / 2) ∈ (0, 1)`. -/
theorem altGDA_linear_convergence_of_twoSidedPL [Nonempty Y] {L μ₁ μ₂ η₁ η₂ : ℝ}
    {f : X → Y → ℝ} {gx : X → Y → X} {gy : X → Y → Y}
    (hjoint : HasJointLipschitzGrad L f gx gy) (hL : 0 < L)
    (htwo : IsTwoSidedPL μ₁ μ₂ f gx gy)
    (hη₂_pos : 0 < η₂) (hη₂_L : η₂ * L ≤ 1) (hη₂_μ : η₂ * μ₂ ≤ 1)
    (hη₁_pos : 0 < η₁) (hη₁_LΦ : η₁ * (L + 2 * L ^ 2 / μ₂) ≤ 1)
    (hη₁_μ : η₁ * μ₁ ≤ 1) (hscale : 192 * η₁ * L ^ 2 ≤ η₂ * μ₂ ^ 2)
    {x : ℕ → X} {y : ℕ → Y}
    (hx : ∀ t : ℕ, x (t + 1) = x t - η₁ • gx (x t) (y t))
    (hy : ∀ t : ℕ, y (t + 1) = y t + η₂ • gy (x (t + 1)) (y t)) (t : ℕ) :
    let Φ := supValue f
    let ΦStar := sInf (Set.range Φ)
    let V : ℕ → ℝ := fun k ↦ (Φ (x k) - ΦStar) + (1 / 12 : ℝ) * (Φ (x k) - f (x k) (y k))
    let ρ := max (1 - η₁ * μ₁ / 2) (1 - η₂ * μ₂ / 2)
    0 < ρ ∧ ρ < 1 ∧ Φ (x t) - ΦStar ≤ V t ∧ V t ≤ ρ ^ t * V 0 := by
  intro Φ ΦStar V ρ
  have hμ₁ : 0 < μ₁ := htwo.1
  have hμ₂ : 0 < μ₂ := htwo.2.1
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hρ_lt1 : ρ < 1 :=
    max_lt (by linarith [mul_pos hη₁_pos hμ₁]) (by linarith [mul_pos hη₂_pos hμ₂])
  have hgap_nn : ∀ k : ℕ, 0 ≤ Φ (x k) - f (x k) (y k) := fun k ↦ by
    have h := (htwo.2.2.2 (x k)).2.sub_nonneg (y k)
    simp only [Pi.neg_apply] at h; linarith
  have hV_le : ∀ k : ℕ, V k ≤ ρ ^ k * V 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := altGDA_potential_contraction_of_twoSidedPL hjoint hL htwo
        hη₂_pos hη₂_L hη₂_μ hη₁_pos hη₁_LΦ hscale (x k) (y k)
      dsimp only [V, ρ]
      rw [hx k, hy k, hx k, pow_succ', mul_assoc]
      exact hstep.trans (mul_le_mul_of_nonneg_left ih hρ_pos.le)
  exact ⟨hρ_pos, hρ_lt1, by dsimp [V]; linarith [hgap_nn t], hV_le t⟩

/-- **Logarithmic iteration complexity of Alt-GDA under two-sided PL**:
for any accuracy `0 < δ` and iteration count `T ≥ 1` exceeding `log (V 0 / δ) / log ρ⁻¹`,
`supValue f (x T) - ΦStar ≤ δ`. -/
theorem altGDA_log_complexity_of_twoSidedPL [Nonempty Y] {L μ₁ μ₂ η₁ η₂ δ : ℝ}
    {f : X → Y → ℝ} {gx : X → Y → X} {gy : X → Y → Y}
    (hjoint : HasJointLipschitzGrad L f gx gy) (hL : 0 < L)
    (htwo : IsTwoSidedPL μ₁ μ₂ f gx gy)
    (hη₂_pos : 0 < η₂) (hη₂_L : η₂ * L ≤ 1) (hη₂_μ : η₂ * μ₂ ≤ 1)
    (hη₁_pos : 0 < η₁) (hη₁_LΦ : η₁ * (L + 2 * L ^ 2 / μ₂) ≤ 1)
    (hη₁_μ : η₁ * μ₁ ≤ 1) (hscale : 192 * η₁ * L ^ 2 ≤ η₂ * μ₂ ^ 2)
    (hδ : 0 < δ) {x : ℕ → X} {y : ℕ → Y}
    (hx : ∀ t : ℕ, x (t + 1) = x t - η₁ • gx (x t) (y t))
    (hy : ∀ t : ℕ, y (t + 1) = y t + η₂ • gy (x (t + 1)) (y t)) {T : ℕ} (hT1 : 1 ≤ T)
    (hT : 0 < (supValue f (x 0) - sInf (Set.range (supValue f))) +
          (1 / 12 : ℝ) * (supValue f (x 0) - f (x 0) (y 0)) →
        Real.log (((supValue f (x 0) - sInf (Set.range (supValue f))) +
          (1 / 12 : ℝ) * (supValue f (x 0) - f (x 0) (y 0))) / δ) /
            Real.log (max (1 - η₁ * μ₁ / 2) (1 - η₂ * μ₂ / 2))⁻¹ ≤ T) :
    supValue f (x T) - sInf (Set.range (supValue f)) ≤ δ := by
  obtain ⟨hρ_pos, hρ_lt1, hΦ_le, hV_le⟩ := altGDA_linear_convergence_of_twoSidedPL
    hjoint hL htwo hη₂_pos hη₂_L hη₂_μ hη₁_pos hη₁_LΦ hη₁_μ hscale hx hy T
  have hpl_Φ := htwo.isPolyakLojasiewicz_supValue hjoint hL
  have hgap_nn : 0 ≤ supValue f (x 0) - f (x 0) (y 0) := by
    have h := (htwo.2.2.2 (x 0)).2.sub_nonneg (y 0)
    simp only [Pi.neg_apply] at h; linarith
  have hV0_nn : 0 ≤ (supValue f (x 0) - sInf (Set.range (supValue f))) +
      (1 / 12 : ℝ) * (supValue f (x 0) - f (x 0) (y 0)) := by
    linarith [hpl_Φ.sub_nonneg (x 0)]
  exact hΦ_le.trans (hV_le.trans
    (_root_.Optimization.pow_mul_le_of_nonneg_of_log_ceil hρ_pos.le hρ_lt1 hV0_nn hδ hT1
      (fun _ hV0_pos ↦ hT hV0_pos)))

end AltGDA

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma hasFDerivAt_innerSL_real {g : ℝ → ℝ} {a x : ℝ} (hd : HasDerivAt g a x) :
    HasFDerivAt g (innerSL ℝ a) x := by
  convert hd.hasFDerivAt using 1
  ext
  simp [RCLike.inner_apply, mul_comm]

private lemma hasFDerivAt_mul_real (c : ℝ) :
    HasFDerivAt (fun x : ℝ ↦ c * x) (c • ContinuousLinearMap.id ℝ ℝ) 0 := by
  have hd : HasDerivAt (fun x : ℝ ↦ c * x) c 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  convert hd.hasFDerivAt using 1
  ext
  simp [smul_eq_mul]

private lemma gradFst_real_eq {f : ℝ → ℝ → ℝ} {x y a : ℝ}
    (hd : HasDerivAt (fun x' ↦ f x' y) a x) : gradFst f x y = a := by
  rw [gradFst_def,
    (_root_.Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2
      (hasFDerivAt_innerSL_real hd)).gradient]

private lemma gradSnd_real_eq {f : ℝ → ℝ → ℝ} {x y a : ℝ}
    (hd : HasDerivAt (f x) a y) : gradSnd f x y = a := by
  rw [gradSnd_def,
    (_root_.Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2
      (hasFDerivAt_innerSL_real hd)).gradient]

/-- **Coupled quadratic minimax witness** (`f x y = x² / 2 - y² / 2 + 2xy` on `ℝ → ℝ → ℝ`):
demonstrates nontrivial off-diagonal Schur correction (`schurHessian f 0 0 = 5 • id ≠ id`),
strict second-order optimality (`IsLocalMinimax f 0 0`), and `IsTwoSidedPL`. -/
private theorem exists_coupled_quadratic_localMinimax_witness :
    let f : ℝ → ℝ → ℝ := fun x y ↦ x ^ 2 / 2 - y ^ 2 / 2 + 2 * x * y
    let gx : ℝ → ℝ → ℝ := fun x y ↦ x + 2 * y
    let gy : ℝ → ℝ → ℝ := fun x y ↦ 2 * x - y
    gradFst f 0 0 = 0 ∧
      gradSnd f 0 0 = 0 ∧
      hessFstFst f 0 0 = ContinuousLinearMap.id ℝ ℝ ∧
      hessSndSnd f 0 0 = -(ContinuousLinearMap.id ℝ ℝ) ∧
      schurHessian f 0 0 = (5 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∧
      IsNegDefOp (hessSndSnd f 0 0) ∧
      IsPosDefOp (schurHessian f 0 0) ∧
      IsLocalMinimax f 0 0 ∧
      HasJointLipschitzGrad 3 f gx gy ∧
      IsTwoSidedPL 1 1 f gx gy := by
  intro f gx gy
  have hgx_f : ∀ x y : ℝ, HasDerivAt (fun x' ↦ f x' y) (gx x y) x := fun x y ↦ by
    have hd := (((hasDerivAt_pow 2 x).div_const 2).sub_const (y ^ 2 / 2)).add
      (((hasDerivAt_id x).const_mul 2).mul_const y)
    refine hd.congr_deriv ?_
    simp [gx]
  have hgy_f : ∀ x y : ℝ, HasDerivAt (f x) (gy x y) y := fun x y ↦ by
    have hd := ((hasDerivAt_const y (x ^ 2 / 2)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_id y).const_mul (2 * x))
    refine (hd.congr_of_eventuallyEq (.of_forall fun z ↦ by dsimp [f])).congr_deriv ?_
    simp [gy]; ring
  have hgx_eq : ∀ x y : ℝ, gradFst f x y = gx x y := fun x y ↦ gradFst_real_eq (hgx_f x y)
  have hgy_eq : ∀ x y : ℝ, gradSnd f x y = gy x y := fun x y ↦ gradSnd_real_eq (hgy_f x y)
  have hxx : hessFstFst f 0 0 = ContinuousLinearMap.id ℝ ℝ := by
    rw [hessFstFst_def]
    have hd : HasFDerivAt (fun x' : ℝ ↦ gradFst f x' 0) (ContinuousLinearMap.id ℝ ℝ) 0 := by
      simp only [hgx_eq, gx, mul_zero, add_zero]
      exact hasFDerivAt_id (0 : ℝ)
    exact hd.fderiv
  have hyy : hessSndSnd f 0 0 = -(ContinuousLinearMap.id ℝ ℝ) := by
    rw [hessSndSnd_def]
    have hd : HasFDerivAt (fun y' : ℝ ↦ gradSnd f 0 y') (-(ContinuousLinearMap.id ℝ ℝ)) 0 := by
      simp only [hgy_eq, gy, mul_zero, zero_sub]
      exact (hasFDerivAt_id (0 : ℝ)).neg
    exact hd.fderiv
  have hxy : hessFstSnd f 0 0 = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [hessFstSnd_def]
    have heq : (fun y' : ℝ ↦ gradFst f 0 y') = fun y' : ℝ ↦ 2 * y' := by
      ext y'; simp only [hgx_eq, gx, zero_add]
    rw [heq]
    exact (hasFDerivAt_mul_real 2).fderiv
  have hyx : hessSndFst f 0 0 = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [hessSndFst_def]
    have heq : (fun x' : ℝ ↦ gradSnd f x' 0) = fun x' : ℝ ↦ 2 * x' := by
      ext x'; simp only [hgy_eq, gy, sub_zero]
    rw [heq]
    exact (hasFDerivAt_mul_real 2).fderiv
  have hschur : schurHessian f 0 0 = (5 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [schurHessian_def, hxx, hyy, hxy, hyx]
    have hinv : (-(ContinuousLinearMap.id ℝ ℝ)).inverse = -(ContinuousLinearMap.id ℝ ℝ) := by
      have hi : (-(ContinuousLinearMap.id ℝ ℝ)).IsInvertible :=
        ContinuousLinearMap.IsInvertible.of_inverse (g := -(ContinuousLinearMap.id ℝ ℝ))
          (by ext; simp) (by ext; simp)
      ext
      calc (-(ContinuousLinearMap.id ℝ ℝ)).inverse (1 : ℝ)
          = (-(ContinuousLinearMap.id ℝ ℝ)).inverse ((-(ContinuousLinearMap.id ℝ ℝ)) (-1)) := by
            simp
        _ = (-1 : ℝ) := hi.inverse_apply_self (-1)
        _ = (-(ContinuousLinearMap.id ℝ ℝ)) 1 := by simp
    rw [hinv]
    ext
    simp [smul_eq_mul]; ring
  have hneg_yy : IsNegDefOp (hessSndSnd f 0 0) := fun v hv ↦ by
    rw [hyy]
    simp only [neg_apply, ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]
    nlinarith [mul_self_pos.2 hv]
  have hpos_s : IsPosDefOp (schurHessian f 0 0) := fun v hv ↦ by
    rw [hschur]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    nlinarith [mul_self_pos.2 hv]
  have hcd : ContDiffAt ℝ 2 (Function.uncurry f) (0, 0) := by
    have hfun : Function.uncurry f = fun p : ℝ × ℝ ↦ p.1 ^ 2 / 2 - p.2 ^ 2 / 2 + 2 * p.1 * p.2 :=
      rfl
    rw [hfun]
    exact ((((contDiff_fst.pow 2).div_const 2).sub ((contDiff_snd.pow 2).div_const 2)).add
      ((contDiff_const.mul contDiff_fst).mul contDiff_snd)).contDiffAt
  have hlmm : IsLocalMinimax f 0 0 :=
    isLocalMinimax_of_second_order hcd (by simp [hgx_eq, gx]) (by simp [hgy_eq, gy]) hneg_yy hpos_s
  have hjoint : HasJointLipschitzGrad 3 f gx gy := by
    refine ⟨by norm_num, fun x y ↦ ⟨hasFDerivAt_innerSL_real (hgx_f x y),
      hasFDerivAt_innerSL_real (hgy_f x y)⟩, fun x₁ x₂ y₁ y₂ ↦ ?_⟩
    simp only [gx, gy, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (y₁ - y₂)]
  have htwo : IsTwoSidedPL 1 1 f gx gy := by
    refine ⟨one_pos, one_pos, fun y ↦ ?_, fun x ↦ ?_⟩
    · have hmin : ∀ x : ℝ, -(5 / 2 * y ^ 2) ≤ f x y := fun x ↦ by
        dsimp only [f]; nlinarith [sq_nonneg (x + 2 * y)]
      have hmin_att : f (-2 * y) y = -(5 / 2 * y ^ 2) := by dsimp only [f]; ring
      have hbdd : BddBelow (Set.range fun x : ℝ ↦ f x y) :=
        ⟨-(5 / 2 * y ^ 2), by rintro _ ⟨x, hx⟩; rw [← hx]; exact hmin x⟩
      have hinf : sInf (Set.range fun x : ℝ ↦ f x y) = -(5 / 2 * y ^ 2) :=
        le_antisymm (csInf_le hbdd ⟨-2 * y, hmin_att⟩)
          (le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ hmin x)
      refine ⟨hbdd, one_pos, fun x ↦ ⟨csInf_le hbdd ⟨x, rfl⟩, ?_⟩⟩
      rw [hinf]; simp only [gx, Real.norm_eq_abs, sq_abs]; dsimp only [f]; nlinarith
    · have hmax : ∀ y : ℝ, f x y ≤ 5 / 2 * x ^ 2 := fun y ↦ by
        dsimp only [f]; nlinarith [sq_nonneg (y - 2 * x)]
      have hmax_att : f x (2 * x) = 5 / 2 * x ^ 2 := by dsimp only [f]; ring
      have hbdd : BddAbove (Set.range (f x)) :=
        ⟨5 / 2 * x ^ 2, by rintro _ ⟨y, hy⟩; rw [← hy]; exact hmax y⟩
      have hsup : supValue f x = 5 / 2 * x ^ 2 := by
        rw [supValue_def]
        exact le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ hy ▸ hmax y)
          (le_csSup hbdd ⟨2 * x, hmax_att⟩)
      refine ⟨hbdd, one_pos, fun y ↦ ⟨by
        simp only [Pi.neg_apply, neg_le_neg_iff]
        exact le_supValue_of_bddAbove hbdd y, ?_⟩⟩
      rw [hsup]
      simp only [Pi.neg_apply, gy, norm_neg, Real.norm_eq_abs, sq_abs]
      dsimp only [f]; nlinarith
  exact ⟨by simp [hgx_eq, gx], by simp [hgy_eq, gy], hxx, hyy, hschur, hneg_yy, hpos_s,
    hlmm, hjoint, htwo⟩

/-- **Local minimax without local Nash saddle** (Jin–Netrapalli–Jordan 2020, Example 1):
for `f x y = -x² / 2 + 2xy - y²`, `(0, 0)` has `hessFstFst < 0` (so `0` is a strict local maximum,
NOT a local minimum, of `x ↦ f x 0`), yet the Schur complement turns positive (`schurHessian = id`)
and `(0, 0)` is a genuine local minimax point. -/
private theorem exists_localMinimax_not_localSaddle_witness :
    let f : ℝ → ℝ → ℝ := fun x y ↦ -(x ^ 2 / 2) + 2 * x * y - y ^ 2
    IsLocalMinimax f 0 0 ∧ ¬ IsLocalMin (fun x ↦ f x 0) 0 := by
  intro f
  have hgx_eq : ∀ x y : ℝ, gradFst f x y = -x + 2 * y := fun x y ↦ gradFst_real_eq <| by
    have hd := ((((hasDerivAt_pow 2 x).div_const 2).neg).add
      (((hasDerivAt_id x).const_mul 2).mul_const y)).sub_const (y ^ 2)
    refine (hd.congr_of_eventuallyEq (.of_forall fun z ↦ by dsimp [f])).congr_deriv ?_
    simp
  have hgy_eq : ∀ x y : ℝ, gradSnd f x y = 2 * x - 2 * y := fun x y ↦ gradSnd_real_eq <| by
    have hd := ((hasDerivAt_const y (-(x ^ 2 / 2))).add
      ((hasDerivAt_id y).const_mul (2 * x))).sub (hasDerivAt_pow 2 y)
    refine (hd.congr_of_eventuallyEq (.of_forall fun z ↦ by dsimp [f])).congr_deriv ?_
    simp
  have hxx : hessFstFst f 0 0 = -(ContinuousLinearMap.id ℝ ℝ) := by
    rw [hessFstFst_def]
    have hd : HasFDerivAt (fun x' : ℝ ↦ gradFst f x' 0) (-(ContinuousLinearMap.id ℝ ℝ)) 0 := by
      simp only [hgx_eq, mul_zero, add_zero]
      exact (hasFDerivAt_id (0 : ℝ)).neg
    exact hd.fderiv
  have hyy : hessSndSnd f 0 0 = (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [hessSndSnd_def]
    have heq : (fun y' : ℝ ↦ gradSnd f 0 y') = fun y' : ℝ ↦ (-2 : ℝ) * y' := by
      ext y'; simp only [hgy_eq, mul_zero, zero_sub]; ring
    rw [heq]
    exact (hasFDerivAt_mul_real (-2)).fderiv
  have hxy : hessFstSnd f 0 0 = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [hessFstSnd_def]
    have heq : (fun y' : ℝ ↦ gradFst f 0 y') = fun y' : ℝ ↦ 2 * y' := by
      ext y'; simp only [hgx_eq, neg_zero, zero_add]
    rw [heq]
    exact (hasFDerivAt_mul_real 2).fderiv
  have hyx : hessSndFst f 0 0 = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [hessSndFst_def]
    have heq : (fun x' : ℝ ↦ gradSnd f x' 0) = fun x' : ℝ ↦ 2 * x' := by
      ext x'; simp only [hgy_eq, mul_zero, sub_zero]
    rw [heq]
    exact (hasFDerivAt_mul_real 2).fderiv
  have hschur : schurHessian f 0 0 = ContinuousLinearMap.id ℝ ℝ := by
    rw [schurHessian_def, hxx, hyy, hxy, hyx]
    have hinv : ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).inverse =
        (-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
      have hi : ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).IsInvertible :=
        ContinuousLinearMap.IsInvertible.of_inverse
          (g := (-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
          (by ext; simp [smul_eq_mul]) (by ext; simp [smul_eq_mul]; norm_num)
      ext
      calc ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).inverse (1 : ℝ)
          = ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).inverse
              (((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (-1 / 2 : ℝ)) := by
            congr 1; simp [smul_eq_mul]; ring
        _ = (-1 / 2 : ℝ) := hi.inverse_apply_self (-1 / 2 : ℝ)
        _ = ((-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 := by simp
    rw [hinv]
    ext
    simp [smul_eq_mul]; ring
  have hneg_yy : IsNegDefOp (hessSndSnd f 0 0) := fun v hv ↦ by
    rw [hyy]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    nlinarith [mul_self_pos.2 hv]
  have hpos_s : IsPosDefOp (schurHessian f 0 0) := fun v hv ↦ by
    rw [hschur]
    simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]
    exact mul_self_pos.2 hv
  have hcd : ContDiffAt ℝ 2 (Function.uncurry f) (0, 0) := by
    have hfun : Function.uncurry f = fun p : ℝ × ℝ ↦ -(p.1 ^ 2 / 2) + 2 * p.1 * p.2 - p.2 ^ 2 :=
      rfl
    rw [hfun]
    exact (((((contDiff_fst.pow 2).div_const 2).neg).add
      ((contDiff_const.mul contDiff_fst).mul contDiff_snd)).sub (contDiff_snd.pow 2)).contDiffAt
  refine ⟨isLocalMinimax_of_second_order hcd
    (by simp [hgx_eq]) (by simp [hgy_eq]) hneg_yy hpos_s, ?_⟩
  intro hmin
  obtain ⟨r, hr, hr_min⟩ := Metric.eventually_nhds_iff.1 hmin
  have hlt : dist (r / 2) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hle := hr_min hlt
  simp only [f, zero_pow two_ne_zero, zero_div, neg_zero, mul_zero, add_zero, sub_zero] at hle
  linarith [sq_pos_of_pos (half_pos hr)]

/-- **Genuinely nonconvex-nonconcave two-sided PL witness**:
`f x y = (x² + 3 sin² x) - (y² + 3 sin² y)` is neither convex in `x` nor concave in `y`, yet
satisfies `IsTwoSidedPL (1 / 32) (1 / 32) f gx gy` and `HasJointLipschitzGrad 8 f gx gy`. -/
private theorem exists_nonconvex_nonconcave_twoSidedPL_witness :
    let f : ℝ → ℝ → ℝ := fun x y ↦ (x ^ 2 + 3 * Real.sin x ^ 2) - (y ^ 2 + 3 * Real.sin y ^ 2)
    let gx : ℝ → ℝ → ℝ := fun x _ ↦ 2 * x + 3 * Real.sin (2 * x)
    let gy : ℝ → ℝ → ℝ := fun _ y ↦ -(2 * y + 3 * Real.sin (2 * y))
    HasJointLipschitzGrad 8 f gx gy ∧
      IsTwoSidedPL (1 / 32) (1 / 32) f gx gy ∧
      ¬ ConvexOn ℝ Set.univ (fun x ↦ f x 0) ∧
      ¬ ConcaveOn ℝ Set.univ (f 0) := by
  intro f gx gy
  have hsin_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 + 3 * Real.sin s ^ 2)
      (2 * t + 3 * Real.sin (2 * t)) t := fun t ↦ by
    have hd := (hasDerivAt_pow 2 t).add
      (((hasDerivAt_pow 2 (Real.sin t)).comp t (Real.hasDerivAt_sin t)).const_mul 3)
    refine hd.congr_deriv ?_
    rw [Real.sin_two_mul]; ring
  have hsin_lip : ∀ a b : ℝ, |2 * a + 3 * Real.sin (2 * a) - (2 * b + 3 * Real.sin (2 * b))| ≤
      8 * |a - b| := fun a b ↦ by
    have h1 : |Real.sin (2 * a) - Real.sin (2 * b)| ≤ |2 * a - 2 * b| :=
      Real.abs_sin_sub_sin_le (2 * a) (2 * b)
    have h2 : |2 * a - 2 * b| = 2 * |a - b| := by
      rw [show 2 * a - 2 * b = 2 * (a - b) by ring, abs_mul, abs_of_pos (by norm_num)]
    calc |2 * a + 3 * Real.sin (2 * a) - (2 * b + 3 * Real.sin (2 * b))|
        = |2 * (a - b) + 3 * (Real.sin (2 * a) - Real.sin (2 * b))| := by ring_nf
      _ ≤ |2 * (a - b)| + |3 * (Real.sin (2 * a) - Real.sin (2 * b))| := abs_add_le _ _
      _ = 2 * |a - b| + 3 * |Real.sin (2 * a) - Real.sin (2 * b)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ 2 * |a - b| + 3 * (2 * |a - b|) := by linarith
      _ = 8 * |a - b| := by ring
  have hjoint : HasJointLipschitzGrad 8 f gx gy := by
    refine ⟨by norm_num, fun x y ↦ ⟨?_, ?_⟩, fun x₁ x₂ y₁ y₂ ↦ ?_⟩
    · exact hasFDerivAt_innerSL_real ((hsin_deriv x).sub_const _)
    · exact hasFDerivAt_innerSL_real (((hasDerivAt_const y _).sub (hsin_deriv y)).congr_deriv
        (by simp [gy]))
    · simp only [gx, gy, neg_sub_neg, Real.norm_eq_abs, sq_abs]
      have hx := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))).2
        (hsin_lip x₁ x₂)
      have hy := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))).2
        (hsin_lip y₁ y₂)
      rw [sq_abs, mul_pow, sq_abs] at hx hy
      nlinarith
  have hpl_1d : IsPolyakLojasiewicz (1 / 32) 0 (fun t : ℝ ↦ t ^ 2 + 3 * Real.sin t ^ 2)
      (fun t : ℝ ↦ 2 * t + 3 * Real.sin (2 * t)) :=
    isPolyakLojasiewicz_plNonconvexWitness
  have htwo : IsTwoSidedPL (1 / 32) (1 / 32) f gx gy := by
    refine ⟨by norm_num, by norm_num, fun y ↦ ?_, fun x ↦ ?_⟩
    · set c := -(y ^ 2 + 3 * Real.sin y ^ 2)
      have hge : ∀ x : ℝ, c ≤ f x y := fun x ↦ by
        dsimp only [f, c]; linarith [sq_nonneg x, sq_nonneg (Real.sin x)]
      have hatt : f 0 y = c := by simp [f, c]
      have hbdd : BddBelow (Set.range fun x : ℝ ↦ f x y) :=
        ⟨c, by rintro _ ⟨x, hx⟩; rw [← hx]; exact hge x⟩
      have hinf : sInf (Set.range fun x : ℝ ↦ f x y) = c :=
        le_antisymm (csInf_le hbdd ⟨0, hatt⟩)
          (le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ hge x)
      refine ⟨hbdd, by norm_num, fun x ↦ ⟨csInf_le hbdd ⟨x, rfl⟩, ?_⟩⟩
      rw [hinf]
      have hp := hpl_1d.two_mul_sub_le_norm_sq x
      dsimp only [f, c, gx] at *; linarith [hp]
    · set c := x ^ 2 + 3 * Real.sin x ^ 2
      have hle : ∀ y : ℝ, f x y ≤ c := fun y ↦ by
        dsimp only [f, c]; linarith [sq_nonneg y, sq_nonneg (Real.sin y)]
      have hatt : f x 0 = c := by simp [f, c]
      have hbdd : BddAbove (Set.range (f x)) :=
        ⟨c, by rintro _ ⟨y, hy⟩; rw [← hy]; exact hle y⟩
      have hsup : supValue f x = c := by
        rw [supValue_def]
        exact le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ hy ▸ hle y)
          (le_csSup hbdd ⟨0, hatt⟩)
      refine ⟨hbdd, by norm_num, fun y ↦ ⟨by
        simp only [Pi.neg_apply, neg_le_neg_iff]
        exact le_supValue_of_bddAbove hbdd y, ?_⟩⟩
      rw [hsup]
      have hp := hpl_1d.two_mul_sub_le_norm_sq y
      simp only [Pi.neg_apply, gy, neg_neg] at hp ⊢
      dsimp only [f, c] at *; linarith [hp]
  have hncvx : ¬ ConvexOn ℝ Set.univ (fun x ↦ f x 0) := by
    intro hcvx
    have h0 : f 0 0 = 0 := by simp [f]
    have hpi : f Real.pi 0 = Real.pi ^ 2 := by simp [f]
    have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • Real.pi = Real.pi / 2 := by simp; ring
    have hle := hcvx.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ Real.pi)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp only at hle
    rw [hmid, h0, hpi] at hle
    have hval : f (Real.pi / 2) 0 = (Real.pi / 2) ^ 2 + 3 := by simp [f, Real.sin_pi_div_two]
    rw [hval] at hle
    simp only [smul_eq_mul] at hle
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hncav : ¬ ConcaveOn ℝ Set.univ (f 0) := by
    intro hcav
    exact hncvx <| by
      have hcvx := hcav.neg
      convert hcvx using 1
      ext x; simp [f]
  exact ⟨hjoint, htwo, hncvx, hncav⟩

/-- **Sharpness counterexample**: `f x y = -x² - y²` at `(0, 0)` has zero gradients and
`hessSndSnd < 0`, yet `schurHessian < 0` and `(0, 0)` is NOT a local minimax point. -/
private theorem not_isLocalMinimax_neg_schurHessian_witness :
    let f : ℝ → ℝ → ℝ := fun x y ↦ -(x ^ 2) - y ^ 2
    gradFst f 0 0 = 0 ∧ gradSnd f 0 0 = 0 ∧
      IsNegDefOp (hessSndSnd f 0 0) ∧ IsNegDefOp (schurHessian f 0 0) ∧
      ¬ IsLocalMinimax f 0 0 := by
  intro f
  have hgx_eq : ∀ x y : ℝ, gradFst f x y = -2 * x := fun x y ↦ gradFst_real_eq <| by
    have hd := (hasDerivAt_pow 2 x).neg.sub_const (y ^ 2)
    refine (hd.congr_of_eventuallyEq (.of_forall fun z ↦ by dsimp [f])).congr_deriv ?_
    simp
  have hgy_eq : ∀ x y : ℝ, gradSnd f x y = -2 * y := fun x y ↦ gradSnd_real_eq <| by
    have hd := (hasDerivAt_const y (-(x ^ 2))).sub (hasDerivAt_pow 2 y)
    refine (hd.congr_of_eventuallyEq (.of_forall fun z ↦ by dsimp [f])).congr_deriv ?_
    simp
  have hxx : hessFstFst f 0 0 = (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [hessFstFst_def]
    have heq : (fun x' : ℝ ↦ gradFst f x' 0) = fun x' : ℝ ↦ (-2 : ℝ) * x' := by
      ext x'; simp [hgx_eq]
    rw [heq]
    exact (hasFDerivAt_mul_real (-2)).fderiv
  have hyy : hessSndSnd f 0 0 = (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [hessSndSnd_def]
    have heq : (fun y' : ℝ ↦ gradSnd f 0 y') = fun y' : ℝ ↦ (-2 : ℝ) * y' := by
      ext y'; simp [hgy_eq]
    rw [heq]
    exact (hasFDerivAt_mul_real (-2)).fderiv
  have hxy : hessFstSnd f 0 0 = 0 := by
    rw [hessFstSnd_def]
    have heq : (fun y' : ℝ ↦ gradFst f 0 y') = fun y' : ℝ ↦ (0 : ℝ) * y' := by
      ext y'; simp [hgx_eq]
    rw [heq, (hasFDerivAt_mul_real 0).fderiv]
    simp
  have hschur : schurHessian f 0 0 = (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [schurHessian_def, hxx, hxy]; simp
  have hneg_yy : IsNegDefOp (hessSndSnd f 0 0) := fun v hv ↦ by
    rw [hyy]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    nlinarith [mul_self_pos.2 hv]
  have hneg_s : IsNegDefOp (schurHessian f 0 0) := fun v hv ↦ by
    rw [hschur]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    nlinarith [mul_self_pos.2 hv]
  refine ⟨by simp [hgx_eq], by simp [hgy_eq], hneg_yy, hneg_s, fun hlmm ↦ ?_⟩
  obtain ⟨-, δ₀, hδ₀, _, _, hprop⟩ := hlmm
  let δ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀ one_pos
  obtain ⟨y, -, hygt⟩ := hprop δ ⟨hδ_pos, min_le_left _ _⟩ δ
    (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hδ_pos])
    (δ ^ 2 / 2) (by positivity)
  have hf0 : f 0 0 = 0 := by simp [f]
  have hfy : f δ y ≤ -(δ ^ 2) := by dsimp only [f]; linarith [sq_nonneg y]
  linarith [sq_pos_of_pos hδ_pos, hf0, hfy, hygt]

/-- **Infinite-dimensional Hilbert-space witness** on arbitrary `[Nontrivial X] [Nontrivial Y]`:
`f x y = ‖x‖² / 2 - ‖y‖² / 2` satisfies `IsLocalMinimax f 0 0`,
`HasJointLipschitzGrad 1 f id (-id)`, and `IsTwoSidedPL 1 1 f id (-id)`. -/
private theorem exists_hilbert_twoSidedPL_and_localMinimax_witness
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Nontrivial X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [Nontrivial Y] :
    let f : X → Y → ℝ := fun x y ↦ ‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2
    IsLocalMinimax f 0 0 ∧
      HasJointLipschitzGrad 1 f (fun x _ ↦ x) (fun _ y ↦ -y) ∧
      IsTwoSidedPL 1 1 f (fun x _ ↦ x) (fun _ y ↦ -y) := by
  intro f
  have hlmm : IsLocalMinimax f 0 0 := isLocalMinimax_of_localSaddle ⟨1, one_pos, fun x _ y _ ↦ by
    dsimp only [f]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      zero_sub, sub_self, Left.neg_nonpos_iff, sub_zero]
    exact ⟨by positivity, by positivity⟩⟩
  have hjoint : HasJointLipschitzGrad 1 f (fun x _ ↦ x) (fun _ y ↦ -y) := by
    refine ⟨zero_le_one, fun x y ↦ ⟨?_, ?_⟩, fun x₁ x₂ y₁ y₂ ↦ ?_⟩
    · exact (hasLipschitzGrad_half_norm_sq.hasFDerivAt x).sub_const (‖y‖ ^ 2 / 2)
    · have h1 := (hasLipschitzGrad_half_norm_sq (E := Y)).hasFDerivAt y
      exact ((hasFDerivAt_const (‖x‖ ^ 2 / 2) y).sub h1).congr_fderiv (by ext v; simp)
    · simp only [one_pow, one_mul, neg_sub_neg, norm_sub_rev]
      exact le_rfl
  have htwo : IsTwoSidedPL 1 1 f (fun x _ ↦ x) (fun _ y ↦ -y) := by
    refine ⟨one_pos, one_pos, fun y ↦ ?_, fun x ↦ ?_⟩
    · have hge : ∀ x : X, -(‖y‖ ^ 2 / 2) ≤ f x y := fun x ↦ by
        dsimp only [f]; linarith [sq_nonneg ‖x‖]
      have hbdd : BddBelow (Set.range fun x : X ↦ f x y) :=
        ⟨-(‖y‖ ^ 2 / 2), by rintro _ ⟨x, hx⟩; rw [← hx]; exact hge x⟩
      have hinf : sInf (Set.range fun x : X ↦ f x y) = -(‖y‖ ^ 2 / 2) :=
        le_antisymm (csInf_le hbdd ⟨0, by simp [f]⟩)
          (le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ hge x)
      refine ⟨hbdd, one_pos, fun x ↦ ⟨csInf_le hbdd ⟨x, rfl⟩, ?_⟩⟩
      rw [hinf]; dsimp only [f]; linarith
    · have hle : ∀ y : Y, f x y ≤ ‖x‖ ^ 2 / 2 := fun y ↦ by
        dsimp only [f]; linarith [sq_nonneg ‖y‖]
      have hbdd : BddAbove (Set.range (f x)) :=
        ⟨‖x‖ ^ 2 / 2, by rintro _ ⟨y, hy⟩; rw [← hy]; exact hle y⟩
      have hsup : supValue f x = ‖x‖ ^ 2 / 2 := by
        rw [supValue_def]
        exact le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ hy ▸ hle y)
          (le_csSup hbdd ⟨0, by simp [f]⟩)
      refine ⟨hbdd, one_pos, fun y ↦ ⟨by
        simp only [Pi.neg_apply, neg_le_neg_iff]
        exact le_supValue_of_bddAbove hbdd y, ?_⟩⟩
      rw [hsup]; simp only [Pi.neg_apply, norm_neg]; dsimp only [f]; linarith
  exact ⟨hlmm, hjoint, htwo⟩

end Witnesses

end PaperLib.Optimization

end
