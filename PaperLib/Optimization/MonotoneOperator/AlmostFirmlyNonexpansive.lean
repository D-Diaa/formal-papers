/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Optimization.QuasiFejer.Averaged
public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Almost $\alpha$-Firmly Nonexpansive Operators

Transport discrepancy, pointwise and global almost $\alpha$-firmly nonexpansive
($a\alpha$-fne) operators on pseudometric and real inner product spaces, bridges to
averagedness, firm nonexpansiveness, and convex metric projections, calculus under weighted
convex combinations, binary and finite list compositions, and iterates, steepest descent and
submonotone resolvent bounds, and sharpness witnesses.

## Main declarations

- **Transport discrepancy**: `MonotoneOperator.transportDiscrepancy`,
  `MonotoneOperator.transportDiscrepancy_def`, `MonotoneOperator.transportDiscrepancy_apply`,
  `MonotoneOperator.transportDiscrepancy_comm`, `MonotoneOperator.transportDiscrepancy_swap`,
  `MonotoneOperator.transportDiscrepancy_self_fst`,
  `MonotoneOperator.transportDiscrepancy_self_snd`,
  `MonotoneOperator.transportDiscrepancy_diag`, `MonotoneOperator.transportDiscrepancy_self_eq`,
  `MonotoneOperator.transportDiscrepancy_inner_eq`,
  `MonotoneOperator.transportDiscrepancy_nonneg`.
- **Pointwise and global $a\alpha$-fne mappings**:
  `MonotoneOperator.IsPointwiseAlmostFirmlyNonexpansiveAt`,
  `MonotoneOperator.isPointwiseAlmostFirmlyNonexpansiveAt_def`,
  `MonotoneOperator.isPointwiseAlmostFirmlyNonexpansiveAt_iff`,
  `MonotoneOperator.IsAlmostFirmlyNonexpansiveOn`,
  `MonotoneOperator.isAlmostFirmlyNonexpansiveOn_def`,
  `MonotoneOperator.isAlmostFirmlyNonexpansiveOn_iff`, monotonicity in $\varepsilon$,
  $\alpha$, and domain, inner-product characterizations, Lipschitz bounds, and bridges to
  `IsFirmlyNonexpansive`, `IsAveraged`, and `TauCeti.IsConvexProj`.
- **Calculus**: `MonotoneOperator.norm_sum_sq_le_card_mul_sum_norm_sq`,
  `MonotoneOperator.isPointwiseAlmostFirmlyNonexpansiveAt_sum_smul`,
  `MonotoneOperator.isAlmostFirmlyNonexpansiveOn_sum_smul`,
  `MonotoneOperator.isAlmostFirmlyNonexpansiveOn_sum_smul_same_alpha`,
  `MonotoneOperator.isAlmostFirmlyNonexpansiveOn_uniform_avg`,
  `MonotoneOperator.isAlmostFirmlyNonexpansiveOn_uniform_avg_same_eps`,
  `MonotoneOperator.isPointwiseAlmostFirmlyNonexpansiveAt_comp_tight`,
  `MonotoneOperator.isAlmostFirmlyNonexpansiveOn_comp_tight`,
  `MonotoneOperator.isAlmostFirmlyNonexpansiveOn_comp`,
  `MonotoneOperator.comp_eps_lt_one_iff`,
  `MonotoneOperator.isAlmostFirmlyNonexpansiveOn_opCompose`,
  `MonotoneOperator.isAlmostFirmlyNonexpansiveOn_iterate`,
  `MonotoneOperator.iterate_eps_lt_one_of_pow_lt_two`.
- **Steepest descent and submonotone resolvents**:
  `MonotoneOperator.isAlmostFirmlyNonexpansiveOn_steepestDescent`,
  `MonotoneOperator.steepestDescent_eps_lt_alpha`,
  `MonotoneOperator.steepestDescent_eps_lt_one`,
  `MonotoneOperator.isAlmostFirmlyNonexpansiveOn_gradStep_of_convex`,
  `MonotoneOperator.IsSetSubmonotone`, `MonotoneOperator.isSetSubmonotone_def`,
  `MonotoneOperator.isSetSubmonotone_iff`,
  `MonotoneOperator.isAlmostFirmlyNonexpansiveOn_of_sub_mem_of_isSetSubmonotone`,
  `MonotoneOperator.isAlmostFirmlyNonexpansiveOn_of_mem_setResolvent_of_isSetSubmonotone`,
  `MonotoneOperator.isAlmostFirmlyNonexpansiveOn_of_hasSingleValuedResolvent_of_isSetSubmonotone`,
  `MonotoneOperator.isAlmostFirmlyNonexpansiveOn_of_mem_setResolvent_of_isSetCohypomonotone`,
  `MonotoneOperator.isAlmostFirmlyNonexpansiveOn_of_mem_setResolvent_of_isSetHypomonotone`.
- **Non-vacuity and sharpness witnesses**:
  `MonotoneOperator.isAlmostFirmlyNonexpansiveOn_steepestDescent_neg_half_norm_sq`,
  `MonotoneOperator.not_isAlmostFirmlyNonexpansiveOn_steepestDescent_neg_half_norm_sq_of_lt`,
  `MonotoneOperator.isAlmostFirmlyNonexpansiveOn_steepestDescent_sin`,
  `MonotoneOperator.not_isAlmostFirmlyNonexpansiveOn_steepestDescent_sin_zero`,
  `MonotoneOperator.not_isAlmostFirmlyNonexpansiveOn_half_mul_norm_sq_of_gt`,
  `MonotoneOperator.exists_isSetSubmonotone_resolvent_sharp`.
-/

public section

open Set
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Transport Discrepancy -/

section TransportDiscrepancy

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- The four-point transport discrepancy
$\psi(x, x_0, y, y_0) = d(y, x)^2 + d(y_0, x_0)^2 + d(y, y_0)^2 + d(x, x_0)^2
- d(y, x_0)^2 - d(x, y_0)^2$ on a pseudometric space. -/
def transportDiscrepancy (x x₀ y y₀ : X) : ℝ :=
  dist y x ^ 2 + dist y₀ x₀ ^ 2 + dist y y₀ ^ 2 + dist x x₀ ^ 2 -
    dist y x₀ ^ 2 - dist x y₀ ^ 2

/-- Definitional unfolding of `MonotoneOperator.transportDiscrepancy`. -/
theorem transportDiscrepancy_def :
    (transportDiscrepancy : X → X → X → X → ℝ) = fun x x₀ y y₀ ↦
      dist y x ^ 2 + dist y₀ x₀ ^ 2 + dist y y₀ ^ 2 + dist x x₀ ^ 2 -
        dist y x₀ ^ 2 - dist x y₀ ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `MonotoneOperator.transportDiscrepancy`. -/
@[grind =]
theorem transportDiscrepancy_apply (x x₀ y y₀ : X) :
    transportDiscrepancy x x₀ y y₀ =
      dist y x ^ 2 + dist y₀ x₀ ^ 2 + dist y y₀ ^ 2 + dist x x₀ ^ 2 -
        dist y x₀ ^ 2 - dist x y₀ ^ 2 := by
  rfl

/-- Symmetry of `transportDiscrepancy` under simultaneously swapping `(x, y)` and `(x₀, y₀)`. -/
theorem transportDiscrepancy_comm (x x₀ y y₀ : X) :
    transportDiscrepancy x x₀ y y₀ = transportDiscrepancy x₀ x y₀ y := by
  simp only [transportDiscrepancy_apply]
  rw [dist_comm y y₀, dist_comm x x₀, dist_comm y x₀, dist_comm x y₀]
  ring

/-- Symmetry of `transportDiscrepancy` under swapping `(x, x₀)` and `(y, y₀)`. -/
theorem transportDiscrepancy_swap (x x₀ y y₀ : X) :
    transportDiscrepancy x x₀ y y₀ = transportDiscrepancy y y₀ x x₀ := by
  simp only [transportDiscrepancy_apply]
  rw [dist_comm y x, dist_comm y₀ x₀, dist_comm y x₀, dist_comm x y₀]
  ring

/-- Transport discrepancy when `x₀ = x` simplifies to `dist y y₀ ^ 2`. -/
theorem transportDiscrepancy_self_fst (x y y₀ : X) :
    transportDiscrepancy x x y y₀ = dist y y₀ ^ 2 := by
  simp only [transportDiscrepancy_apply, dist_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  rw [dist_comm y₀ x]
  ring

/-- Transport discrepancy when `y₀ = y` simplifies to `dist x x₀ ^ 2`. -/
theorem transportDiscrepancy_self_snd (x x₀ y : X) :
    transportDiscrepancy x x₀ y y = dist x x₀ ^ 2 := by
  rw [transportDiscrepancy_swap, transportDiscrepancy_self_fst]

/-- Transport discrepancy vanishes when `y = x` and `y₀ = x₀`. -/
theorem transportDiscrepancy_diag (x x₀ : X) :
    transportDiscrepancy x x₀ x x₀ = 0 := by
  simp only [transportDiscrepancy_apply, dist_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, add_zero]
  ring

/-- Transport discrepancy vanishes when `x₀ = x` and `y₀ = y`. -/
theorem transportDiscrepancy_self_eq (x y : X) :
    transportDiscrepancy x x y y = 0 := by
  rw [transportDiscrepancy_self_fst, dist_self]
  norm_num

end PseudoMetric

section InnerProduct

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a real inner product space, `transportDiscrepancy x x₀ y y₀` equals
`‖(x - y) - (x₀ - y₀)‖ ^ 2`. -/
theorem transportDiscrepancy_inner_eq (x x₀ y y₀ : H) :
    transportDiscrepancy x x₀ y y₀ = ‖(x - y) - (x₀ - y₀)‖ ^ 2 := by
  simp only [transportDiscrepancy_apply, dist_eq_norm]
  have h1 : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x⟫_ℝ + ‖x‖ ^ 2 := norm_sub_sq_real y x
  have h2 : ‖y₀ - x₀‖ ^ 2 = ‖y₀‖ ^ 2 - 2 * ⟪y₀, x₀⟫_ℝ + ‖x₀‖ ^ 2 := norm_sub_sq_real y₀ x₀
  have h3 : ‖y - y₀‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, y₀⟫_ℝ + ‖y₀‖ ^ 2 := norm_sub_sq_real y y₀
  have h4 : ‖x - x₀‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, x₀⟫_ℝ + ‖x₀‖ ^ 2 := norm_sub_sq_real x x₀
  have h5 : ‖y - x₀‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x₀⟫_ℝ + ‖x₀‖ ^ 2 := norm_sub_sq_real y x₀
  have h6 : ‖x - y₀‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y₀⟫_ℝ + ‖y₀‖ ^ 2 := norm_sub_sq_real x y₀
  have h7 : ‖(x - y) - (x₀ - y₀)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * ⟪x - y, x₀ - y₀⟫_ℝ + ‖x₀ - y₀‖ ^ 2 := norm_sub_sq_real (x - y) (x₀ - y₀)
  have hxy : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have hx0y0 : ‖x₀ - y₀‖ ^ 2 = ‖x₀‖ ^ 2 - 2 * ⟪x₀, y₀⟫_ℝ + ‖y₀‖ ^ 2 := norm_sub_sq_real x₀ y₀
  have hcross : ⟪x - y, x₀ - y₀⟫_ℝ =
      ⟪x, x₀⟫_ℝ - ⟪x, y₀⟫_ℝ - ⟪y, x₀⟫_ℝ + ⟪y, y₀⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  rw [real_inner_comm x y] at h1
  rw [real_inner_comm x₀ y₀] at h2
  linarith

/-- In a real inner product space, `transportDiscrepancy x x₀ y y₀` is nonnegative. -/
theorem transportDiscrepancy_nonneg (x x₀ y y₀ : H) :
    0 ≤ transportDiscrepancy x x₀ y y₀ := by
  rw [transportDiscrepancy_inner_eq]
  exact sq_nonneg _

end InnerProduct

end TransportDiscrepancy

/-! ### Pointwise and Global Almost $\alpha$-Firmly Nonexpansive Mappings -/

section AlmostFirmlyNonexpansiveDefs

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- A mapping $F : X \to X$ is *pointwise almost $\alpha$-firmly nonexpansive at $x_0$ on $D$*
with violation $\varepsilon \ge 0$ if $\alpha \in (0, 1)$, $\varepsilon \ge 0$, and for every
$x \in D$,
$\mathrm{dist}(F x, F x_0)^2 \le (1 + \varepsilon)\,\mathrm{dist}(x, x_0)^2
- \frac{1 - \alpha}{\alpha}\,\psi(x, x_0, F x, F x_0)$. -/
def IsPointwiseAlmostFirmlyNonexpansiveAt (D : Set X) (F : X → X) (x₀ : X) (α ε : ℝ) : Prop :=
  0 < α ∧ α < 1 ∧ 0 ≤ ε ∧ ∀ x ∈ D, dist (F x) (F x₀) ^ 2 ≤
    (1 + ε) * dist x x₀ ^ 2 - ((1 - α) / α) * transportDiscrepancy x x₀ (F x) (F x₀)

/-- Definitional unfolding of `MonotoneOperator.IsPointwiseAlmostFirmlyNonexpansiveAt`. -/
theorem isPointwiseAlmostFirmlyNonexpansiveAt_def (D : Set X) (F : X → X) (x₀ : X) (α ε : ℝ) :
    IsPointwiseAlmostFirmlyNonexpansiveAt D F x₀ α ε ↔
      0 < α ∧ α < 1 ∧ 0 ≤ ε ∧ ∀ x ∈ D, dist (F x) (F x₀) ^ 2 ≤
        (1 + ε) * dist x x₀ ^ 2 - ((1 - α) / α) * transportDiscrepancy x x₀ (F x) (F x₀) :=
  Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsPointwiseAlmostFirmlyNonexpansiveAt`. -/
@[grind =]
theorem isPointwiseAlmostFirmlyNonexpansiveAt_iff {D : Set X} {F : X → X} {x₀ : X}
    {α ε : ℝ} :
    IsPointwiseAlmostFirmlyNonexpansiveAt D F x₀ α ε ↔
      0 < α ∧ α < 1 ∧ 0 ≤ ε ∧ ∀ x ∈ D, dist (F x) (F x₀) ^ 2 ≤
        (1 + ε) * dist x x₀ ^ 2 - ((1 - α) / α) * transportDiscrepancy x x₀ (F x) (F x₀) :=
  Iff.rfl

/-- A mapping $F : X \to X$ is *almost $\alpha$-firmly nonexpansive on $D$* with violation
$\varepsilon \ge 0$ if it is pointwise almost $\alpha$-firmly nonexpansive at every $x_0 \in D$
with constants $(\alpha, \varepsilon)$. -/
def IsAlmostFirmlyNonexpansiveOn (D : Set X) (F : X → X) (α ε : ℝ) : Prop :=
  ∀ x₀ ∈ D, IsPointwiseAlmostFirmlyNonexpansiveAt D F x₀ α ε

/-- Definitional unfolding of `MonotoneOperator.IsAlmostFirmlyNonexpansiveOn`. -/
theorem isAlmostFirmlyNonexpansiveOn_def (D : Set X) (F : X → X) (α ε : ℝ) :
    IsAlmostFirmlyNonexpansiveOn D F α ε ↔
      ∀ x₀ ∈ D, IsPointwiseAlmostFirmlyNonexpansiveAt D F x₀ α ε :=
  Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsAlmostFirmlyNonexpansiveOn`. -/
@[grind =]
theorem isAlmostFirmlyNonexpansiveOn_iff {D : Set X} {F : X → X} {α ε : ℝ} :
    IsAlmostFirmlyNonexpansiveOn D F α ε ↔
      ∀ x₀ ∈ D, IsPointwiseAlmostFirmlyNonexpansiveAt D F x₀ α ε :=
  Iff.rfl

namespace IsPointwiseAlmostFirmlyNonexpansiveAt

/-- Positivity of $\alpha$ extracted from `IsPointwiseAlmostFirmlyNonexpansiveAt`. -/
theorem alpha_pos {D : Set X} {F : X → X} {x₀ : X} {α ε : ℝ}
    (h : IsPointwiseAlmostFirmlyNonexpansiveAt D F x₀ α ε) : 0 < α := h.1

/-- Strict upper bound $\alpha < 1$ extracted from `IsPointwiseAlmostFirmlyNonexpansiveAt`. -/
theorem alpha_lt_one {D : Set X} {F : X → X} {x₀ : X} {α ε : ℝ}
    (h : IsPointwiseAlmostFirmlyNonexpansiveAt D F x₀ α ε) : α < 1 := h.2.1

/-- Nonnegativity of $\varepsilon$ extracted from `IsPointwiseAlmostFirmlyNonexpansiveAt`. -/
theorem eps_nonneg {D : Set X} {F : X → X} {x₀ : X} {α ε : ℝ}
    (h : IsPointwiseAlmostFirmlyNonexpansiveAt D F x₀ α ε) : 0 ≤ ε := h.2.2.1

/-- Pointwise squared-distance inequality extracted from
`IsPointwiseAlmostFirmlyNonexpansiveAt`. -/
theorem dist_sq_le {D : Set X} {F : X → X} {x₀ : X} {α ε : ℝ}
    (h : IsPointwiseAlmostFirmlyNonexpansiveAt D F x₀ α ε) {x : X} (hx : x ∈ D) :
    dist (F x) (F x₀) ^ 2 ≤
      (1 + ε) * dist x x₀ ^ 2 - ((1 - α) / α) * transportDiscrepancy x x₀ (F x) (F x₀) :=
  h.2.2.2 x hx

/-- Monotonicity of `IsPointwiseAlmostFirmlyNonexpansiveAt` in the violation $\varepsilon$. -/
theorem mono_eps {D : Set X} {F : X → X} {x₀ : X} {α ε₁ ε₂ : ℝ}
    (h : IsPointwiseAlmostFirmlyNonexpansiveAt D F x₀ α ε₁) (hε : ε₁ ≤ ε₂) :
    IsPointwiseAlmostFirmlyNonexpansiveAt D F x₀ α ε₂ := by
  refine ⟨h.alpha_pos, h.alpha_lt_one, h.eps_nonneg.trans hε, fun x hx ↦ ?_⟩
  have hle := h.dist_sq_le hx
  have hmul : (1 + ε₁) * dist x x₀ ^ 2 ≤ (1 + ε₂) * dist x x₀ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- Domain restriction monotonicity for `IsPointwiseAlmostFirmlyNonexpansiveAt`. -/
theorem mono_domain {D D' : Set X} {F : X → X} {x₀ : X} {α ε : ℝ}
    (h : IsPointwiseAlmostFirmlyNonexpansiveAt D F x₀ α ε) (hD : D' ⊆ D) :
    IsPointwiseAlmostFirmlyNonexpansiveAt D' F x₀ α ε :=
  ⟨h.alpha_pos, h.alpha_lt_one, h.eps_nonneg, fun _ hx ↦ h.dist_sq_le (hD hx)⟩

end IsPointwiseAlmostFirmlyNonexpansiveAt

namespace IsAlmostFirmlyNonexpansiveOn

/-- Extracting the pointwise condition at $x_0 \in D$ from `IsAlmostFirmlyNonexpansiveOn`. -/
theorem pointwise {D : Set X} {F : X → X} {α ε : ℝ} (h : IsAlmostFirmlyNonexpansiveOn D F α ε)
    {x₀ : X} (hx₀ : x₀ ∈ D) : IsPointwiseAlmostFirmlyNonexpansiveAt D F x₀ α ε :=
  h x₀ hx₀

/-- Monotonicity of `IsAlmostFirmlyNonexpansiveOn` in the violation $\varepsilon$. -/
theorem mono_eps {D : Set X} {F : X → X} {α ε₁ ε₂ : ℝ}
    (h : IsAlmostFirmlyNonexpansiveOn D F α ε₁) (hε : ε₁ ≤ ε₂) :
    IsAlmostFirmlyNonexpansiveOn D F α ε₂ :=
  fun x₀ hx₀ ↦ (h x₀ hx₀).mono_eps hε

/-- Domain restriction monotonicity for `IsAlmostFirmlyNonexpansiveOn`. -/
theorem mono_domain {D D' : Set X} {F : X → X} {α ε : ℝ}
    (h : IsAlmostFirmlyNonexpansiveOn D F α ε) (hD : D' ⊆ D) :
    IsAlmostFirmlyNonexpansiveOn D' F α ε :=
  fun x₀ hx₀ ↦ (h x₀ (hD hx₀)).mono_domain hD

end IsAlmostFirmlyNonexpansiveOn

/-- The identity map is $(\alpha, \varepsilon)$-almost firmly nonexpansive on any set $D$ for
all $\alpha \in (0, 1)$ and $\varepsilon \ge 0$. -/
theorem isAlmostFirmlyNonexpansiveOn_id (D : Set X) {α ε : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hε : 0 ≤ ε) : IsAlmostFirmlyNonexpansiveOn D id α ε := by
  intro x₀ _
  refine ⟨hα₀, hα₁, hε, fun x _ ↦ ?_⟩
  rw [id_eq, id_eq, transportDiscrepancy_diag, mul_zero, sub_zero]
  exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)

end PseudoMetric

section InnerProductBasic

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma one_sub_div_antitone {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (hle : α₁ ≤ α₂) :
    (1 - α₂) / α₂ ≤ (1 - α₁) / α₁ := by
  have h₂ : 0 < α₂ := h₁.trans_le hle
  rw [div_le_div_iff₀ h₂ h₁]
  nlinarith

private lemma one_sub_div_pos {α : ℝ} (h₀ : 0 < α) (h₁ : α < 1) : 0 < (1 - α) / α :=
  div_pos (sub_pos.mpr h₁) h₀

/-- In a real inner product space, `IsPointwiseAlmostFirmlyNonexpansiveAt` is equivalent to the
squared-norm inequality with `‖(x - F x) - (x₀ - F x₀)‖ ^ 2`. -/
theorem isPointwiseAlmostFirmlyNonexpansiveAt_iff_norm_sq {D : Set H} {F : H → H} {x₀ : H}
    {α ε : ℝ} :
    IsPointwiseAlmostFirmlyNonexpansiveAt D F x₀ α ε ↔
      0 < α ∧ α < 1 ∧ 0 ≤ ε ∧ ∀ x ∈ D,
        ‖F x - F x₀‖ ^ 2 + ((1 - α) / α) * ‖(x - F x) - (x₀ - F x₀)‖ ^ 2 ≤
          (1 + ε) * ‖x - x₀‖ ^ 2 := by
  rw [isPointwiseAlmostFirmlyNonexpansiveAt_iff]
  refine and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <|
    forall₂_congr fun x _ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, transportDiscrepancy_inner_eq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- In a real inner product space, `IsAlmostFirmlyNonexpansiveOn` is equivalent to the
universal squared-norm inequality on $D$. -/
theorem isAlmostFirmlyNonexpansiveOn_iff_norm_sq {D : Set H} {F : H → H} {α ε : ℝ} :
    IsAlmostFirmlyNonexpansiveOn D F α ε ↔
      ∀ x₀ ∈ D, 0 < α ∧ α < 1 ∧ 0 ≤ ε ∧ ∀ x ∈ D,
        ‖F x - F x₀‖ ^ 2 + ((1 - α) / α) * ‖(x - F x) - (x₀ - F x₀)‖ ^ 2 ≤
          (1 + ε) * ‖x - x₀‖ ^ 2 := by
  simp only [isAlmostFirmlyNonexpansiveOn_iff, isPointwiseAlmostFirmlyNonexpansiveAt_iff_norm_sq]

/-- Monotonicity of `IsPointwiseAlmostFirmlyNonexpansiveAt` in $\alpha \in (0, 1)$ on a real
inner product space: increasing $\alpha$ to $\alpha_2 < 1$ weakens the inequality. -/
theorem IsPointwiseAlmostFirmlyNonexpansiveAt.mono_alpha {D : Set H} {F : H → H} {x₀ : H}
    {α₁ α₂ ε : ℝ} (h : IsPointwiseAlmostFirmlyNonexpansiveAt D F x₀ α₁ ε)
    (hα : α₁ ≤ α₂) (hα₂ : α₂ < 1) :
    IsPointwiseAlmostFirmlyNonexpansiveAt D F x₀ α₂ ε := by
  rw [isPointwiseAlmostFirmlyNonexpansiveAt_iff_norm_sq] at h ⊢
  refine ⟨h.1.trans_le hα, hα₂, h.2.2.1, fun x hx ↦ ?_⟩
  have hc : (1 - α₂) / α₂ ≤ (1 - α₁) / α₁ := one_sub_div_antitone h.1 hα
  have hmul : ((1 - α₂) / α₂) * ‖(x - F x) - (x₀ - F x₀)‖ ^ 2 ≤
      ((1 - α₁) / α₁) * ‖(x - F x) - (x₀ - F x₀)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  linarith [h.2.2.2 x hx]

/-- Monotonicity of `IsAlmostFirmlyNonexpansiveOn` in $\alpha \in (0, 1)$ on a real inner
product space. -/
theorem IsAlmostFirmlyNonexpansiveOn.mono_alpha {D : Set H} {F : H → H} {α₁ α₂ ε : ℝ}
    (h : IsAlmostFirmlyNonexpansiveOn D F α₁ ε) (hα : α₁ ≤ α₂) (hα₂ : α₂ < 1) :
    IsAlmostFirmlyNonexpansiveOn D F α₂ ε :=
  fun x₀ hx₀ ↦ (h x₀ hx₀).mono_alpha hα hα₂

/-- Pointwise squared-norm bound `‖F x - F x₀‖ ^ 2 ≤ (1 + ε) * ‖x - x₀‖ ^ 2` for an
$a\alpha$-fne operator on a real inner product space. -/
theorem IsPointwiseAlmostFirmlyNonexpansiveAt.norm_sub_sq_le {D : Set H} {F : H → H} {x₀ : H}
    {α ε : ℝ} (h : IsPointwiseAlmostFirmlyNonexpansiveAt D F x₀ α ε) {x : H} (hx : x ∈ D) :
    ‖F x - F x₀‖ ^ 2 ≤ (1 + ε) * ‖x - x₀‖ ^ 2 := by
  rw [isPointwiseAlmostFirmlyNonexpansiveAt_iff_norm_sq] at h
  have hnn : 0 ≤ ((1 - α) / α) * ‖(x - F x) - (x₀ - F x₀)‖ ^ 2 :=
    mul_nonneg (one_sub_div_pos h.1 h.2.1).le (sq_nonneg _)
  linarith [h.2.2.2 x hx]

/-- Pointwise norm Lipschitz bound `‖F x - F x₀‖ ≤ √(1 + ε) * ‖x - x₀‖` for an $a\alpha$-fne
operator on a real inner product space. -/
theorem IsPointwiseAlmostFirmlyNonexpansiveAt.norm_sub_le {D : Set H} {F : H → H} {x₀ : H}
    {α ε : ℝ} (h : IsPointwiseAlmostFirmlyNonexpansiveAt D F x₀ α ε) {x : H} (hx : x ∈ D) :
    ‖F x - F x₀‖ ≤ Real.sqrt (1 + ε) * ‖x - x₀‖ := by
  have hsq : ‖F x - F x₀‖ ^ 2 ≤ (Real.sqrt (1 + ε) * ‖x - x₀‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith [h.eps_nonneg])]
    exact h.norm_sub_sq_le hx
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- Any $(\alpha, 0)$-almost firmly nonexpansive operator on $D$ is $1$-Lipschitz on $D$. -/
theorem IsAlmostFirmlyNonexpansiveOn.lipschitzOnWith_one_of_zero {D : Set H} {F : H → H}
    {α : ℝ} (h : IsAlmostFirmlyNonexpansiveOn D F α 0) : LipschitzOnWith 1 F D := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hle := (h y hy).norm_sub_le hx
  simpa using hle

/-- Any $(\alpha, \varepsilon)$-almost firmly nonexpansive operator on `Set.univ` is globally
`√(1 + ε)`-Lipschitz. -/
theorem IsAlmostFirmlyNonexpansiveOn.lipschitzWith_of_univ {F : H → H} {α ε : ℝ}
    (h : IsAlmostFirmlyNonexpansiveOn Set.univ F α ε) :
    LipschitzWith (Real.toNNReal (Real.sqrt (1 + ε))) F := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm, dist_eq_norm]
  exact (h y (mem_univ y)).norm_sub_le (mem_univ x)

/-- On `Set.univ`, $(1 / 2, 0)$-almost firm nonexpansiveness coincides with firm
nonexpansiveness. -/
theorem isAlmostFirmlyNonexpansiveOn_univ_half_zero_iff_isFirmlyNonexpansive {F : H → H} :
    IsAlmostFirmlyNonexpansiveOn Set.univ F (1 / 2) 0 ↔ IsFirmlyNonexpansive F := by
  rw [isAlmostFirmlyNonexpansiveOn_iff_norm_sq, isFirmlyNonexpansive_iff]
  have hconst : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
  constructor
  · intro h x y
    have hxy := (h y (mem_univ y)).2.2.2 x (mem_univ x)
    rwa [hconst, one_mul, add_zero, one_mul] at hxy
  · intro h x₀ _
    refine ⟨by norm_num, by norm_num, le_rfl, fun x _ ↦ ?_⟩
    rw [hconst, one_mul, add_zero, one_mul]
    exact h x x₀

end InnerProductBasic

section Bridges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On `Set.univ`, $(\alpha, 0)$-almost firm nonexpansiveness coincides with $\alpha$-averagedness
`IsAveraged α F`. -/
theorem isAlmostFirmlyNonexpansiveOn_univ_zero_iff_isAveraged {F : H → H} {α : ℝ} :
    IsAlmostFirmlyNonexpansiveOn Set.univ F α 0 ↔ IsAveraged α F := by
  rw [isAlmostFirmlyNonexpansiveOn_iff_norm_sq]
  constructor
  · intro h
    obtain ⟨hα₀, hα₁, -, -⟩ := h 0 (mem_univ 0)
    rw [isAveraged_iff]
    refine ⟨⟨hα₀, hα₁⟩, fun x ↦ (1 - α⁻¹) • x + α⁻¹ • F x, ?_, fun x ↦ ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      have hineq := (h y (mem_univ y)).2.2.2 x (mem_univ x)
      rw [add_zero, one_mul] at hineq
      set d : H := x - y
      set u : H := (x - F x) - (y - F y)
      have hFx : F x - F y = d - u := by dsimp only [d, u]; abel
      have hN : ((1 - α⁻¹) • x + α⁻¹ • F x) - ((1 - α⁻¹) • y + α⁻¹ • F y) =
          d - α⁻¹ • u := by
        dsimp only [d, u]
        module
      have hexpF : ‖d - u‖ ^ 2 = ‖d‖ ^ 2 - 2 * ⟪d, u⟫_ℝ + ‖u‖ ^ 2 := norm_sub_sq_real d u
      have hexpN : ‖d - α⁻¹ • u‖ ^ 2 =
          ‖d‖ ^ 2 - 2 * α⁻¹ * ⟪d, u⟫_ℝ + (α⁻¹) ^ 2 * ‖u‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg
          (inv_nonneg.mpr hα₀.le), mul_pow]
        ring
      rw [hFx, hexpF] at hineq
      have hcomb : -2 * ⟪d, u⟫_ℝ + α⁻¹ * ‖u‖ ^ 2 ≤ 0 := by
        have hcoef : 1 + (1 - α) / α = α⁻¹ := by field_simp [hα₀.ne']; ring
        nlinarith [hineq, hcoef]
      have hmul : α⁻¹ * (-2 * ⟪d, u⟫_ℝ + α⁻¹ * ‖u‖ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hα₀.le) hcomb
      have hNsq : ‖d - α⁻¹ • u‖ ^ 2 ≤ ‖d‖ ^ 2 := by
        rw [hexpN]
        linarith
      rw [hN]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hNsq
    · calc F x
          = ((1 - α) + α * (1 - α⁻¹)) • x + (α * α⁻¹) • F x := by
            have h1 : (1 - α) + α * (1 - α⁻¹) = 0 := by field_simp [hα₀.ne']; ring
            have h2 : α * α⁻¹ = 1 := mul_inv_cancel₀ hα₀.ne'
            rw [h1, h2, zero_smul, zero_add, one_smul]
        _ = (1 - α) • x + α • ((1 - α⁻¹) • x + α⁻¹ • F x) := by module
  · intro havg x₀ _
    obtain ⟨⟨hα₀, hα₁⟩, -⟩ := isAveraged_iff.mp havg
    refine ⟨hα₀, hα₁, le_rfl, fun x _ ↦ ?_⟩
    rw [add_zero, one_mul]
    exact havg.norm_sub_sq_add_div_le x x₀

/-- Every convex metric projection `TauCeti.IsConvexProj C P` is $(1 / 2, 0)$-almost firmly
nonexpansive on `Set.univ`. -/
theorem isAlmostFirmlyNonexpansiveOn_univ_of_isConvexProj {C : Set H} {P : H → H}
    (hP : TauCeti.IsConvexProj C P) : IsAlmostFirmlyNonexpansiveOn Set.univ P (1 / 2) 0 :=
  isAlmostFirmlyNonexpansiveOn_univ_half_zero_iff_isFirmlyNonexpansive.mpr hP.firmlyNonexpansive

/-- Every convex metric projection `TauCeti.IsConvexProj C P` is $(1 / 2, 0)$-almost firmly
nonexpansive on any subset $D \subseteq H$. -/
theorem isAlmostFirmlyNonexpansiveOn_of_isConvexProj (D : Set H) {C : Set H} {P : H → H}
    (hP : TauCeti.IsConvexProj C P) : IsAlmostFirmlyNonexpansiveOn D P (1 / 2) 0 :=
  (isAlmostFirmlyNonexpansiveOn_univ_of_isConvexProj hP).mono_domain (subset_univ D)

end Bridges

end AlmostFirmlyNonexpansiveDefs

/-! ### Calculus: Convex Combinations, Compositions, and Iterates -/

section Calculus

open Optimization (opCompose opCompose_singleton opCompose_cons mapsTo_opCompose)

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_sum_smul_sq_le {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1) (v : ι → H) :
    ‖∑ i ∈ s, w i • v i‖ ^ 2 ≤ ∑ i ∈ s, w i * ‖v i‖ ^ 2 := by
  have h := Finset.sum_mul_norm_sub_sq_eq s hw₁ (0 : H) v
  simp only [zero_sub, norm_neg] at h
  have hnn : 0 ≤ ∑ i ∈ s, w i * ‖∑ j ∈ s, w j • v j - v i‖ ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw₀ i hi) (sq_nonneg _)
  linarith

/-- Cauchy--Schwarz squared-norm bound for finite sums in a real inner product space:
$\|\sum_{i \in s} v_i\|^2 \le |s| \sum_{i \in s} \|v_i\|^2$. -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (s : Finset ι) (v : ι → H) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    have hsum : ∑ i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
    have hj := norm_sum_smul_sq_le (s := s) (w := fun _ ↦ (s.card : ℝ)⁻¹)
      (fun _ _ ↦ inv_nonneg.mpr hpos.le) hsum v
    rw [← Finset.smul_sum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), mul_pow,
      ← Finset.mul_sum] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (sq_nonneg (s.card : ℝ))
    have hsq : (s.card : ℝ) ^ 2 * ((s.card : ℝ)⁻¹ ^ 2 * ‖∑ i ∈ s, v i‖ ^ 2) =
        ‖∑ i ∈ s, v i‖ ^ 2 := by field_simp [hpos.ne']
    have hrhs : (s.card : ℝ) ^ 2 * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖v i‖ ^ 2) =
        (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by field_simp [hpos.ne']
    linarith

/-- Weighted convex combinations preserve pointwise almost firm nonexpansiveness at $x_0$:
if $\sum_{i \in s} w_i = 1$ with $w_i \ge 0$ and each $T_i$ is pointwise
$(\alpha_i, \varepsilon_i)$-afne at $x_0$ on $D$ with $\alpha_i \le \bar{\alpha} < 1$, then
$\sum_{i \in s} w_i T_i$ is pointwise $(\bar{\alpha}, \sum_{i \in s} w_i \varepsilon_i)$-afne
at $x_0$ on $D$. -/
theorem isPointwiseAlmostFirmlyNonexpansiveAt_sum_smul {ι : Type*} {s : Finset ι}
    {w α ε : ι → ℝ} {T : ι → H → H} {D : Set H} {x₀ : H} {αbar : ℝ}
    (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1) (hα : ∀ i ∈ s, α i ≤ αbar)
    (hαbar : αbar < 1)
    (hT : ∀ i ∈ s, IsPointwiseAlmostFirmlyNonexpansiveAt D (T i) x₀ (α i) (ε i)) :
    IsPointwiseAlmostFirmlyNonexpansiveAt D (fun x ↦ ∑ i ∈ s, w i • T i x) x₀ αbar
      (∑ i ∈ s, w i * ε i) := by
  have hs : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hw₁
    norm_num at hw₁
  obtain ⟨i₀, hi₀⟩ := hs
  have hαbar₀ : 0 < αbar := (hT i₀ hi₀).alpha_pos.trans_le (hα i₀ hi₀)
  have hε_nn : 0 ≤ ∑ i ∈ s, w i * ε i :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw₀ i hi) (hT i hi).eps_nonneg
  rw [isPointwiseAlmostFirmlyNonexpansiveAt_iff_norm_sq]
  refine ⟨hαbar₀, hαbar, hε_nn, fun x hx ↦ ?_⟩
  have hTbar : ∀ i ∈ s, ‖T i x - T i x₀‖ ^ 2 +
      ((1 - αbar) / αbar) * ‖(x - T i x) - (x₀ - T i x₀)‖ ^ 2 ≤
      (1 + ε i) * ‖x - x₀‖ ^ 2 := fun i hi ↦
    (isPointwiseAlmostFirmlyNonexpansiveAt_iff_norm_sq.mp
      ((hT i hi).mono_alpha (hα i hi) hαbar)).2.2.2 x hx
  have hsum_le : ∑ i ∈ s, w i * (‖T i x - T i x₀‖ ^ 2 +
      ((1 - αbar) / αbar) * ‖(x - T i x) - (x₀ - T i x₀)‖ ^ 2) ≤
      ∑ i ∈ s, w i * ((1 + ε i) * ‖x - x₀‖ ^ 2) :=
    Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hTbar i hi) (hw₀ i hi)
  have hF_diff : (∑ i ∈ s, w i • T i x) - (∑ i ∈ s, w i • T i x₀) =
      ∑ i ∈ s, w i • (T i x - T i x₀) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
  have hres_diff :
      (x - ∑ i ∈ s, w i • T i x) - (x₀ - ∑ i ∈ s, w i • T i x₀) =
        ∑ i ∈ s, w i • ((x - T i x) - (x₀ - T i x₀)) := by
    have hx_sum : ∑ i ∈ s, w i • x = x := by rw [← Finset.sum_smul, hw₁, one_smul]
    have hx₀_sum : ∑ i ∈ s, w i • x₀ = x₀ := by rw [← Finset.sum_smul, hw₁, one_smul]
    calc (x - ∑ i ∈ s, w i • T i x) - (x₀ - ∑ i ∈ s, w i • T i x₀)
        = (∑ i ∈ s, w i • x - ∑ i ∈ s, w i • T i x) -
            (∑ i ∈ s, w i • x₀ - ∑ i ∈ s, w i • T i x₀) := by rw [hx_sum, hx₀_sum]
      _ = ∑ i ∈ s, w i • ((x - T i x) - (x₀ - T i x₀)) := by
          simp_rw [← Finset.sum_sub_distrib, smul_sub]
  have hj1 := norm_sum_smul_sq_le hw₀ hw₁ (fun i ↦ T i x - T i x₀)
  have hj2 := norm_sum_smul_sq_le hw₀ hw₁ (fun i ↦ (x - T i x) - (x₀ - T i x₀))
  have hc_pos : 0 < (1 - αbar) / αbar := one_sub_div_pos hαbar₀ hαbar
  have hsplit_lhs : ∑ i ∈ s, w i * (‖T i x - T i x₀‖ ^ 2 +
      ((1 - αbar) / αbar) * ‖(x - T i x) - (x₀ - T i x₀)‖ ^ 2) =
      ∑ i ∈ s, w i * ‖T i x - T i x₀‖ ^ 2 +
        ((1 - αbar) / αbar) * ∑ i ∈ s, w i * ‖(x - T i x) - (x₀ - T i x₀)‖ ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsplit_rhs : ∑ i ∈ s, w i * ((1 + ε i) * ‖x - x₀‖ ^ 2) =
      (1 + ∑ i ∈ s, w i * ε i) * ‖x - x₀‖ ^ 2 := by
    have h1 : ∀ i : ι, w i * ((1 + ε i) * ‖x - x₀‖ ^ 2) =
        (w i + w i * ε i) * ‖x - x₀‖ ^ 2 := fun _ ↦ by ring
    simp_rw [h1, ← Finset.sum_mul, Finset.sum_add_distrib, hw₁]
  rw [hF_diff, hres_diff]
  nlinarith

/-- Weighted convex combinations preserve almost firm nonexpansiveness on $D$ with parameter
$\bar{\alpha} < 1$ bounding $\alpha_i$ and weighted violation $\sum_{i \in s} w_i \varepsilon_i$.
-/
theorem isAlmostFirmlyNonexpansiveOn_sum_smul {ι : Type*} {s : Finset ι}
    {w α ε : ι → ℝ} {T : ι → H → H} {D : Set H} {αbar : ℝ}
    (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1) (hα : ∀ i ∈ s, α i ≤ αbar)
    (hαbar : αbar < 1) (hT : ∀ i ∈ s, IsAlmostFirmlyNonexpansiveOn D (T i) (α i) (ε i)) :
    IsAlmostFirmlyNonexpansiveOn D (fun x ↦ ∑ i ∈ s, w i • T i x) αbar
      (∑ i ∈ s, w i * ε i) :=
  fun x₀ hx₀ ↦
    isPointwiseAlmostFirmlyNonexpansiveAt_sum_smul hw₀ hw₁ hα hαbar fun i hi ↦ hT i hi x₀ hx₀

/-- Weighted convex combinations of operators sharing the same parameter $\alpha$ preserve
almost firm nonexpansiveness with parameter $\alpha$ and violation
$\sum_{i \in s} w_i \varepsilon_i$. -/
theorem isAlmostFirmlyNonexpansiveOn_sum_smul_same_alpha {ι : Type*} {s : Finset ι}
    {w ε : ι → ℝ} {T : ι → H → H} {D : Set H} {α : ℝ}
    (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1) (hα : α < 1)
    (hT : ∀ i ∈ s, IsAlmostFirmlyNonexpansiveOn D (T i) α (ε i)) :
    IsAlmostFirmlyNonexpansiveOn D (fun x ↦ ∑ i ∈ s, w i • T i x) α (∑ i ∈ s, w i * ε i) :=
  isAlmostFirmlyNonexpansiveOn_sum_smul hw₀ hw₁ (fun _ _ ↦ le_rfl) hα hT

/-- Uniform averages `fun x ↦ (s.card : ℝ)⁻¹ • ∑ i ∈ s, T i x` preserve almost firm
nonexpansiveness on $D$ with averaged violation `(s.card : ℝ)⁻¹ * ∑ i ∈ s, ε i`. -/
theorem isAlmostFirmlyNonexpansiveOn_uniform_avg {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {ε : ι → ℝ} {T : ι → H → H} {D : Set H} {α : ℝ} (hα : α < 1)
    (hT : ∀ i ∈ s, IsAlmostFirmlyNonexpansiveOn D (T i) α (ε i)) :
    IsAlmostFirmlyNonexpansiveOn D (fun x ↦ (s.card : ℝ)⁻¹ • ∑ i ∈ s, T i x) α
      ((s.card : ℝ)⁻¹ * ∑ i ∈ s, ε i) := by
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hsum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  have hmain := isAlmostFirmlyNonexpansiveOn_sum_smul_same_alpha (s := s)
    (w := fun _ ↦ (s.card : ℝ)⁻¹) (fun _ _ ↦ inv_nonneg.mpr hpos.le) hsum hα hT
  simpa only [Finset.smul_sum, Finset.mul_sum] using hmain

/-- Uniform averages of $(\alpha, \varepsilon)$-afne operators remain
$(\alpha, \varepsilon)$-afne. -/
theorem isAlmostFirmlyNonexpansiveOn_uniform_avg_same_eps {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {T : ι → H → H} {D : Set H} {α ε : ℝ} (hα : α < 1)
    (hT : ∀ i ∈ s, IsAlmostFirmlyNonexpansiveOn D (T i) α ε) :
    IsAlmostFirmlyNonexpansiveOn D (fun x ↦ (s.card : ℝ)⁻¹ • ∑ i ∈ s, T i x) α ε := by
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have havg := isAlmostFirmlyNonexpansiveOn_uniform_avg hs hα hT
  have heps : (s.card : ℝ)⁻¹ * ∑ _i ∈ s, ε = ε := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  rwa [heps] at havg

private lemma tightCompAlpha_props {α₁ α₂ : ℝ} (h1₀ : 0 < α₁) (h1₁ : α₁ < 1)
    (h2₀ : 0 < α₂) (h2₁ : α₂ < 1) :
    let αc := (α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)
    0 < αc ∧ αc < 1 ∧
      (1 - αc) / αc =
        ((1 - α₁) / α₁ * ((1 - α₂) / α₂)) / ((1 - α₁) / α₁ + (1 - α₂) / α₂) := by
  intro αc
  have hden : 0 < 1 - α₁ * α₂ := by nlinarith
  have hnum : 0 < α₁ + α₂ - 2 * α₁ * α₂ := by nlinarith
  have h1c : 1 - αc = (1 - α₁) * (1 - α₂) / (1 - α₁ * α₂) := by
    dsimp only [αc]; field_simp [hden.ne']; ring
  have hc₀ : 0 < αc := div_pos hnum hden
  have hc₁ : αc < 1 :=
    sub_pos.mp (h1c ▸ div_pos (mul_pos (sub_pos.mpr h1₁) (sub_pos.mpr h2₁)) hden)
  have hdiv : (1 - αc) / αc =
      ((1 - α₁) / α₁ * ((1 - α₂) / α₂)) / ((1 - α₁) / α₁ + (1 - α₂) / α₂) := by
    rw [h1c]
    dsimp only [αc]
    rw [div_div_div_cancel_right₀ hden.ne']
    have hnum_r : (1 - α₁) / α₁ * ((1 - α₂) / α₂) = ((1 - α₁) * (1 - α₂)) / (α₁ * α₂) :=
      div_mul_div_comm _ _ _ _
    have hden_r : (1 - α₁) / α₁ + (1 - α₂) / α₂ = (α₁ + α₂ - 2 * α₁ * α₂) / (α₁ * α₂) := by
      field_simp [h1₀.ne', h2₀.ne']
      ring
    rw [hnum_r, hden_r, div_div_div_cancel_right₀ (mul_pos h1₀ h2₀).ne']
  exact ⟨hc₀, hc₁, hdiv⟩

/-- Pointwise tight composition of two $a\alpha$-fne operators: if `F₁` is pointwise
$(\alpha_1, \varepsilon_1)$-afne at `F₂ x₀` on `D₂`, `F₂` is pointwise
$(\alpha_2, \varepsilon_2)$-afne at `x₀` on `D₁`, and `Set.MapsTo F₂ D₁ D₂`, then `F₁ ∘ F₂`
is pointwise $(\alpha_{\mathrm{comp}}, (1 + \varepsilon_1)(1 + \varepsilon_2) - 1)$-afne at
`x₀` on `D₁` with $\alpha_{\mathrm{comp}} = (\alpha_1 + \alpha_2 - 2\alpha_1\alpha_2) /
(1 - \alpha_1\alpha_2)$. -/
theorem isPointwiseAlmostFirmlyNonexpansiveAt_comp_tight {D₁ D₂ : Set H} {F₁ F₂ : H → H}
    {x₀ : H} {α₁ α₂ ε₁ ε₂ : ℝ} (hMaps : Set.MapsTo F₂ D₁ D₂)
    (hF₁ : IsPointwiseAlmostFirmlyNonexpansiveAt D₂ F₁ (F₂ x₀) α₁ ε₁)
    (hF₂ : IsPointwiseAlmostFirmlyNonexpansiveAt D₁ F₂ x₀ α₂ ε₂) :
    IsPointwiseAlmostFirmlyNonexpansiveAt D₁ (F₁ ∘ F₂) x₀
      ((α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)) ((1 + ε₁) * (1 + ε₂) - 1) := by
  obtain ⟨h1₀, h1₁, hε₁, hle₁⟩ := isPointwiseAlmostFirmlyNonexpansiveAt_iff_norm_sq.mp hF₁
  obtain ⟨h2₀, h2₁, hε₂, hle₂⟩ := isPointwiseAlmostFirmlyNonexpansiveAt_iff_norm_sq.mp hF₂
  obtain ⟨hc₀, hc₁, hc_eq⟩ := tightCompAlpha_props h1₀ h1₁ h2₀ h2₁
  have hεc : 0 ≤ (1 + ε₁) * (1 + ε₂) - 1 := by nlinarith
  rw [isPointwiseAlmostFirmlyNonexpansiveAt_iff_norm_sq]
  refine ⟨hc₀, hc₁, hεc, fun x hx ↦ ?_⟩
  have h1 := hle₁ (F₂ x) (hMaps hx)
  have h2 := hle₂ x hx
  set c₁ : ℝ := (1 - α₁) / α₁
  set c₂ : ℝ := (1 - α₂) / α₂
  have hc₁_pos : 0 < c₁ := one_sub_div_pos h1₀ h1₁
  have hc₂_pos : 0 < c₂ := one_sub_div_pos h2₀ h2₁
  set u₁ : H := (F₂ x - F₁ (F₂ x)) - (F₂ x₀ - F₁ (F₂ x₀))
  set u₂ : H := (x - F₂ x) - (x₀ - F₂ x₀)
  have hsum : u₁ + u₂ = (x - (F₁ ∘ F₂) x) - (x₀ - (F₁ ∘ F₂) x₀) := by
    dsimp only [u₁, u₂, Function.comp_apply]
    abel
  have hcs := TauCeti.mul_norm_sq_add_mul_norm_sub_sq (a := c₁) (b := c₂)
    (add_pos hc₁_pos hc₂_pos).ne' (u₁ + u₂) u₁
  rw [add_sub_cancel_left] at hcs
  have hcs_ge : (c₁ * c₂ / (c₁ + c₂)) * ‖u₁ + u₂‖ ^ 2 ≤ c₁ * ‖u₁‖ ^ 2 + c₂ * ‖u₂‖ ^ 2 := by
    have hnn : 0 ≤ (c₁ + c₂) * ‖u₁ - (c₂ / (c₁ + c₂)) • (u₁ + u₂)‖ ^ 2 :=
      mul_nonneg (add_pos hc₁_pos hc₂_pos).le (sq_nonneg _)
    linarith
  have hmul₂ : (1 + ε₁) * (‖F₂ x - F₂ x₀‖ ^ 2 + c₂ * ‖u₂‖ ^ 2) ≤
      (1 + ε₁) * ((1 + ε₂) * ‖x - x₀‖ ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have hdrop : c₂ * ‖u₂‖ ^ 2 ≤ (1 + ε₁) * c₂ * ‖u₂‖ ^ 2 := by
    nlinarith [mul_nonneg hc₂_pos.le (sq_nonneg ‖u₂‖)]
  rw [hc_eq, ← hsum]
  change ‖F₁ (F₂ x) - F₁ (F₂ x₀)‖ ^ 2 +
      (c₁ * c₂ / (c₁ + c₂)) * ‖u₁ + u₂‖ ^ 2 ≤
      (1 + ((1 + ε₁) * (1 + ε₂) - 1)) * ‖x - x₀‖ ^ 2
  nlinarith

/-- Global tight composition of two $a\alpha$-fne operators: if `F₁` is
$(\alpha_1, \varepsilon_1)$-afne on `D₂`, `F₂` is $(\alpha_2, \varepsilon_2)$-afne on `D₁`,
and `Set.MapsTo F₂ D₁ D₂`, then `F₁ ∘ F₂` is
$(\alpha_{\mathrm{comp}}, (1 + \varepsilon_1)(1 + \varepsilon_2) - 1)$-afne on `D₁` with
$\alpha_{\mathrm{comp}} = (\alpha_1 + \alpha_2 - 2\alpha_1\alpha_2) / (1 - \alpha_1\alpha_2)$. -/
theorem isAlmostFirmlyNonexpansiveOn_comp_tight {D₁ D₂ : Set H} {F₁ F₂ : H → H}
    {α₁ α₂ ε₁ ε₂ : ℝ} (hMaps : Set.MapsTo F₂ D₁ D₂)
    (hF₁ : IsAlmostFirmlyNonexpansiveOn D₂ F₁ α₁ ε₁)
    (hF₂ : IsAlmostFirmlyNonexpansiveOn D₁ F₂ α₂ ε₂) :
    IsAlmostFirmlyNonexpansiveOn D₁ (F₁ ∘ F₂)
      ((α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)) ((1 + ε₁) * (1 + ε₂) - 1) :=
  fun x₀ hx₀ ↦
    isPointwiseAlmostFirmlyNonexpansiveAt_comp_tight hMaps (hF₁ (F₂ x₀) (hMaps hx₀)) (hF₂ x₀ hx₀)

private lemma tightCompAlpha_le_max_comp {α₁ α₂ : ℝ} (h1₀ : 0 < α₁) (h1₁ : α₁ < 1) (h2₁ : α₂ < 1) :
    (α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂) ≤ 2 / (1 + 1 / max α₁ α₂) ∧
      2 / (1 + 1 / max α₁ α₂) < 1 := by
  set αm := max α₁ α₂
  have hm₀ : 0 < αm := lt_max_of_lt_left h1₀
  have hm₁ : αm < 1 := max_lt h1₁ h2₁
  have h1m : α₁ ≤ αm := le_max_left α₁ α₂
  have h2m : α₂ ≤ αm := le_max_right α₁ α₂
  have hden_m : 0 < 1 + 1 / αm := by positivity
  have hlt1 : 2 / (1 + 1 / αm) < 1 := by
    rw [div_lt_one hden_m]
    have hgt1 : 1 < 1 / αm := (one_lt_div hm₀).mpr hm₁
    linarith
  have hden_t : 0 < 1 - α₁ * α₂ := by nlinarith
  have hle : (α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂) ≤ 2 / (1 + 1 / αm) := by
    rw [div_le_div_iff₀ hden_t hden_m]
    have hdiff : (1 + 1 / αm) * (α₁ + α₂ - 2 * α₁ * α₂) ≤ 2 * (1 - α₁ * α₂) := by
      have hm_ne : αm ≠ 0 := hm₀.ne'
      rw [← sub_nonneg]
      have hid : 2 * (1 - α₁ * α₂) - (1 + 1 / αm) * (α₁ + α₂ - 2 * α₁ * α₂) =
          ((αm - α₁) * (1 - α₂) + (αm - α₂) * (1 - α₁)) / αm := by
        field_simp [hm_ne]
        ring
      rw [hid]
      exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr h1m) (sub_pos.mpr h2₁).le)
        (mul_nonneg (sub_nonneg.mpr h2m) (sub_pos.mpr h1₁).le)) hm₀.le
    linarith
  exact ⟨hle, hlt1⟩

/-- Binary composition of $a\alpha$-fne operators (Luke--Nguyen--Tam Proposition 2.4): if
`F₁` is $(\alpha_1, \varepsilon_1)$-afne on `D₂`, `F₂` is $(\alpha_2, \varepsilon_2)$-afne on
`D₁`, and `Set.MapsTo F₂ D₁ D₂`, then `F₁ ∘ F₂` is
`(2 / (1 + 1 / max α₁ α₂), (1 + ε₁) * (1 + ε₂) - 1)`-afne on `D₁`. -/
theorem isAlmostFirmlyNonexpansiveOn_comp {D₁ D₂ : Set H} {F₁ F₂ : H → H}
    {α₁ α₂ ε₁ ε₂ : ℝ} (hMaps : Set.MapsTo F₂ D₁ D₂)
    (hF₁ : IsAlmostFirmlyNonexpansiveOn D₂ F₁ α₁ ε₁)
    (hF₂ : IsAlmostFirmlyNonexpansiveOn D₁ F₂ α₂ ε₂) :
    IsAlmostFirmlyNonexpansiveOn D₁ (F₁ ∘ F₂)
      (2 / (1 + 1 / max α₁ α₂)) ((1 + ε₁) * (1 + ε₂) - 1) := by
  intro x₀ hx₀
  have h1 := hF₁ (F₂ x₀) (hMaps hx₀)
  have h2 := hF₂ x₀ hx₀
  obtain ⟨hle, hlt⟩ := tightCompAlpha_le_max_comp h1.alpha_pos h1.alpha_lt_one h2.alpha_lt_one
  exact (isPointwiseAlmostFirmlyNonexpansiveAt_comp_tight hMaps h1 h2).mono_alpha hle hlt

/-- Composition violation `(1 + ε₁) * (1 + ε₂) - 1` stays below `1` iff
`(1 + ε₁) * (1 + ε₂) < 2`. -/
theorem comp_eps_lt_one_iff {ε₁ ε₂ : ℝ} :
    (1 + ε₁) * (1 + ε₂) - 1 < 1 ↔ (1 + ε₁) * (1 + ε₂) < 2 := by
  constructor <;> intro h <;> linarith

private lemma list_comp_alpha_eq {αmax : ℝ} {k : ℕ} (hk : 1 ≤ k) (hα₀ : 0 < αmax)
    (hα₁ : αmax < 1) :
    let α' : ℝ := (k : ℝ) / ((k : ℝ) - 1 + 1 / αmax)
    0 < α' ∧ α' < 1 ∧
      (αmax + α' - 2 * αmax * α') / (1 - αmax * α') =
        ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - 1 + 1 / αmax) := by
  intro α'
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1_α : 1 < 1 / αmax := (one_lt_div hα₀).mpr hα₁
  have hden : 0 < (k : ℝ) - 1 + 1 / αmax := by linarith
  have hα'₀ : 0 < α' := div_pos hk_pos hden
  have hα'₁ : α' < 1 := (div_lt_one hden).mpr (by linarith)
  have heq : (αmax + α' - 2 * αmax * α') / (1 - αmax * α') =
      ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - 1 + 1 / αmax) := by
    have hnum_id : αmax + α' - 2 * αmax * α' =
        ((k + 1 : ℝ) * (1 - αmax)) / ((k : ℝ) - 1 + 1 / αmax) := by
      dsimp only [α']
      field_simp [hα₀.ne', hden.ne']
      ring
    have hden_id : 1 - αmax * α' =
        ((1 - αmax) * ((k : ℝ) + 1 / αmax)) / ((k : ℝ) - 1 + 1 / αmax) := by
      dsimp only [α']
      field_simp [hα₀.ne', hden.ne']
      ring
    rw [hnum_id, hden_id, div_div_div_cancel_right₀ hden.ne', mul_comm ((k : ℝ) + 1) (1 - αmax),
      mul_div_mul_left _ _ (sub_pos.mpr hα₁).ne']
    push_cast
    rw [add_sub_cancel_right]
  exact ⟨hα'₀, hα'₁, heq⟩

/-- Finite list composition of $a\alpha$-fne self-maps: if $L$ is a nonempty list of self-maps
of $D$ (so $K = L.\mathrm{length} \ge 1$) and each $T \in L$ is
$(\alpha_{\max}, \varepsilon_T)$-afne on $D$, then `opCompose L` is
$(K / (K - 1 + 1 / \alpha_{\max}), \prod_{T \in L}(1 + \varepsilon_T) - 1)$-afne on $D$. -/
theorem isAlmostFirmlyNonexpansiveOn_opCompose {D : Set H} {L : List (H → H)} (hL : L ≠ [])
    {αmax : ℝ} {ε : (H → H) → ℝ} (hMaps : ∀ T ∈ L, Set.MapsTo T D D)
    (hT : ∀ T ∈ L, IsAlmostFirmlyNonexpansiveOn D T αmax (ε T)) :
    IsAlmostFirmlyNonexpansiveOn D (opCompose L)
      ((L.length : ℝ) / ((L.length : ℝ) - 1 + 1 / αmax))
      ((L.map fun T ↦ 1 + ε T).prod - 1) := by
  induction L with
  | nil => exact False.elim (hL rfl)
  | cons T ts ih =>
    cases ts with
    | nil =>
      intro x₀ hx₀
      have hTx := hT T (List.mem_singleton.mpr rfl) x₀ hx₀
      have h1 : ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) - 1 + 1 / αmax) = αmax := by
        rw [Nat.cast_one, sub_self, zero_add, one_div_one_div]
      rw [opCompose_singleton, List.length_singleton, h1, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, add_sub_cancel_left]
      exact hTx
    | cons S ss =>
      set L' : List (H → H) := S :: ss
      have hL' : L' ≠ [] := List.cons_ne_nil S ss
      have hMaps' : ∀ R ∈ L', Set.MapsTo R D D := fun R hR ↦
        hMaps R (List.mem_cons_of_mem T hR)
      have hT' : ∀ R ∈ L', IsAlmostFirmlyNonexpansiveOn D R αmax (ε R) := fun R hR ↦
        hT R (List.mem_cons_of_mem T hR)
      have ihL' := ih hL' hMaps' hT'
      have hMaps_L' : Set.MapsTo (opCompose L') D D := mapsTo_opCompose hMaps'
      have hcomp := isAlmostFirmlyNonexpansiveOn_comp_tight hMaps_L'
        (hT T (List.mem_cons_self)) ihL'
      intro x₀ hx₀
      have hTx := hT T (List.mem_cons_self) x₀ hx₀
      obtain ⟨_, _, heq_α⟩ := list_comp_alpha_eq (k := L'.length)
        (Nat.succ_le_of_lt (List.length_pos_of_ne_nil hL')) hTx.alpha_pos hTx.alpha_lt_one
      have hlen : (T :: L').length = L'.length + 1 := List.length_cons
      have hprod : ((T :: L').map fun R ↦ 1 + ε R).prod - 1 =
          (1 + ε T) * (1 + ((L'.map fun R ↦ 1 + ε R).prod - 1)) - 1 := by
        simp only [List.map_cons, List.prod_cons]
        ring
      rw [opCompose_cons, hlen, hprod, ← heq_α]
      exact hcomp x₀ hx₀

private lemma opCompose_replicate {α : Type*} (q : ℕ) (F : α → α) :
    opCompose (List.replicate q F) = F^[q] := by
  induction q with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, opCompose_cons, ih, Function.iterate_succ']

/-- Iterates $F^{[q]}$ ($q \ge 1$) of an $(\alpha, \varepsilon)$-afne self-map of $D$ are
$(q / (q - 1 + 1 / \alpha), (1 + \varepsilon)^q - 1)$-afne on $D$. -/
theorem isAlmostFirmlyNonexpansiveOn_iterate {D : Set H} {F : H → H} {α ε : ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hMaps : Set.MapsTo F D D) (hF : IsAlmostFirmlyNonexpansiveOn D F α ε) :
    IsAlmostFirmlyNonexpansiveOn D (F^[q])
      ((q : ℝ) / ((q : ℝ) - 1 + 1 / α)) ((1 + ε) ^ q - 1) := by
  have hL : List.replicate q F ≠ [] := by simp [Nat.ne_of_gt hq]
  have hmain := isAlmostFirmlyNonexpansiveOn_opCompose hL (ε := fun _ ↦ ε)
    (fun T hT ↦ (List.mem_replicate.mp hT).2 ▸ hMaps)
    (fun T hT ↦ (List.mem_replicate.mp hT).2 ▸ hF)
  simpa only [opCompose_replicate, List.length_replicate, List.map_replicate,
    List.prod_replicate] using hmain

/-- Iterate violation `(1 + ε) ^ q - 1` stays below `1` whenever `(1 + ε) ^ q < 2`. -/
theorem iterate_eps_lt_one_of_pow_lt_two {ε : ℝ} {q : ℕ} (h : (1 + ε) ^ q < 2) :
    (1 + ε) ^ q - 1 < 1 := by
  linarith

end Calculus

/-! ### Steepest Descent and Submonotone Resolvents -/

section SteepestDescentAndResolvent

section SteepestDescent

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Steepest-descent $a\alpha$-fne bound**: if $g : H \to H$ is $L$-Lipschitz and
$\tau$-hypomonotone ($-\tau \|x - y\|^2 \le \langle g x - g y, x - y \rangle$, $\tau \ge 0$),
then for $\alpha \in (0, 1)$ and $t \ge 0$ the gradient step $x \mapsto x - t\,g(x)$ is
$(\alpha, 2 t \tau + t^2 L^2 / \alpha)$-almost firmly nonexpansive on `Set.univ`. -/
theorem isAlmostFirmlyNonexpansiveOn_steepestDescent {g : H → H} {L τ α t : ℝ}
    (hLip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hhypo : ∀ x y : H, -τ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ)
    (hτ : 0 ≤ τ) (hα₀ : 0 < α) (hα₁ : α < 1) (ht : 0 ≤ t) :
    IsAlmostFirmlyNonexpansiveOn Set.univ (fun x ↦ x - t • g x) α
      (2 * t * τ + t ^ 2 * L ^ 2 / α) := by
  rw [isAlmostFirmlyNonexpansiveOn_iff_norm_sq]
  intro x₀ _
  refine ⟨hα₀, hα₁, by positivity, fun x _ ↦ ?_⟩
  set d : H := x - x₀
  set δ : H := g x - g x₀
  have hF_diff : (x - t • g x) - (x₀ - t • g x₀) = d - t • δ := by
    dsimp only [d, δ]
    rw [smul_sub]
    abel
  have hres_diff : (x - (x - t • g x)) - (x₀ - (x₀ - t • g x₀)) = t • δ := by
    dsimp only [δ]
    rw [sub_sub_cancel, sub_sub_cancel, ← smul_sub]
  have hnorm_F : ‖d - t • δ‖ ^ 2 = ‖d‖ ^ 2 - 2 * t * ⟪δ, d⟫_ℝ + t ^ 2 * ‖δ‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm d δ, norm_smul,
      Real.norm_of_nonneg ht, mul_pow]
    ring
  have hnorm_res : ‖t • δ‖ ^ 2 = t ^ 2 * ‖δ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht, mul_pow]
  have hsum_norm : ‖d - t • δ‖ ^ 2 + ((1 - α) / α) * ‖t • δ‖ ^ 2 =
      ‖d‖ ^ 2 - 2 * t * ⟪δ, d⟫_ℝ + (t ^ 2 / α) * ‖δ‖ ^ 2 := by
    rw [hnorm_F, hnorm_res]
    have hcoef : t ^ 2 * ‖δ‖ ^ 2 + (1 - α) / α * (t ^ 2 * ‖δ‖ ^ 2) =
        (t ^ 2 / α) * ‖δ‖ ^ 2 := by
      field_simp [hα₀.ne']
      ring
    linarith
  have hinner_bd : -2 * t * ⟪δ, d⟫_ℝ ≤ 2 * t * τ * ‖d‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hhypo x x₀) (by linarith : 0 ≤ 2 * t)
    linarith
  have hlip_sq : ‖δ‖ ^ 2 ≤ L ^ 2 * ‖d‖ ^ 2 := by
    have hle := hLip x x₀
    have hsq := mul_le_mul hle hle (norm_nonneg _) (le_trans (norm_nonneg _) hle)
    linarith [show ‖δ‖ ^ 2 = ‖δ‖ * ‖δ‖ by ring,
      show L ^ 2 * ‖d‖ ^ 2 = (L * ‖d‖) * (L * ‖d‖) by ring]
  have hlip_bd : (t ^ 2 / α) * ‖δ‖ ^ 2 ≤ (t ^ 2 * L ^ 2 / α) * ‖d‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlip_sq (div_nonneg (sq_nonneg t) hα₀.le)
    linarith [show (t ^ 2 / α) * (L ^ 2 * ‖d‖ ^ 2) = (t ^ 2 * L ^ 2 / α) * ‖d‖ ^ 2 by ring]
  rw [hF_diff, hres_diff, hsum_norm]
  linarith

/-- Step-size bound ensuring the steepest-descent violation is strictly below $\alpha$:
if $0 \le t < (\alpha \sqrt{\tau^2 + L^2} - \alpha \tau) / L^2$ ($L > 0$, $\tau \ge 0$,
$\alpha > 0$), then $2 t \tau + t^2 L^2 / \alpha < \alpha$. -/
theorem steepestDescent_eps_lt_alpha {τ L α t : ℝ} (hτ : 0 ≤ τ) (hL : 0 < L) (hα₀ : 0 < α)
    (ht₀ : 0 ≤ t) (ht₁ : t < (α * Real.sqrt (τ ^ 2 + L ^ 2) - α * τ) / L ^ 2) :
    2 * t * τ + t ^ 2 * L ^ 2 / α < α := by
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  have hmul : t * L ^ 2 + α * τ < α * Real.sqrt (τ ^ 2 + L ^ 2) := by
    linarith [(lt_div_iff₀ hL2).mp ht₁]
  have hsq : (t * L ^ 2 + α * τ) ^ 2 < (α * Real.sqrt (τ ^ 2 + L ^ 2)) ^ 2 :=
    sq_lt_sq' (by nlinarith) hmul
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hdiff : t ^ 2 * L ^ 4 + 2 * α * τ * L ^ 2 * t < α ^ 2 * L ^ 2 := by linarith
  have hdiv : (t ^ 2 * L ^ 4 + 2 * α * τ * L ^ 2 * t) / (α * L ^ 2) <
      (α ^ 2 * L ^ 2) / (α * L ^ 2) :=
    div_lt_div_of_pos_right hdiff (mul_pos hα₀ hL2)
  have hlhs : (t ^ 2 * L ^ 4 + 2 * α * τ * L ^ 2 * t) / (α * L ^ 2) =
      2 * t * τ + t ^ 2 * L ^ 2 / α := by field_simp [hα₀.ne', hL.ne']; ring
  have hrhs : (α ^ 2 * L ^ 2) / (α * L ^ 2) = α := by field_simp [hα₀.ne', hL.ne']
  linarith

/-- Step-size bound ensuring strict violation $< 1$ for steepest descent when $\alpha \le 1$:
if $0 \le t < (\alpha \sqrt{\tau^2 + L^2} - \alpha \tau) / L^2$, then
$2 t \tau + t^2 L^2 / \alpha < 1$. -/
theorem steepestDescent_eps_lt_one {τ L α t : ℝ} (hτ : 0 ≤ τ) (hL : 0 < L) (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (ht₀ : 0 ≤ t)
    (ht₁ : t < (α * Real.sqrt (τ ^ 2 + L ^ 2) - α * τ) / L ^ 2) :
    2 * t * τ + t ^ 2 * L ^ 2 / α < 1 :=
  (steepestDescent_eps_lt_alpha hτ hL hα₀ ht₀ ht₁).trans_le hα₁

end SteepestDescent

section ConvexSmoothGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Convex $L$-smooth gradient descent**: if $f : H \to \mathbb{R}$ is convex and
$L$-smooth (`HasLipschitzGrad L f g`, $L > 0$), then for every $\alpha \in (0, 1)$ and step size
$0 \le t \le 2\alpha / L$, the gradient step $x \mapsto x - t\,g(x)$ is $(\alpha, 0)$-almost
firmly nonexpansive on `Set.univ`. -/
theorem isAlmostFirmlyNonexpansiveOn_gradStep_of_convex {L α t : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g)
    (hα₀ : 0 < α) (hα₁ : α < 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 2 * α / L) :
    IsAlmostFirmlyNonexpansiveOn Set.univ (fun x ↦ x - t • g x) α 0 := by
  rw [isAlmostFirmlyNonexpansiveOn_iff_norm_sq]
  intro x₀ _
  refine ⟨hα₀, hα₁, le_rfl, fun x _ ↦ ?_⟩
  set d : H := x - x₀
  set δ : H := g x - g x₀
  have hF_diff : (x - t • g x) - (x₀ - t • g x₀) = d - t • δ := by
    dsimp only [d, δ]
    rw [smul_sub]
    abel
  have hres_diff : (x - (x - t • g x)) - (x₀ - (x₀ - t • g x₀)) = t • δ := by
    dsimp only [δ]
    rw [sub_sub_cancel, sub_sub_cancel, ← smul_sub]
  have hnorm_F : ‖d - t • δ‖ ^ 2 = ‖d‖ ^ 2 - 2 * t * ⟪δ, d⟫_ℝ + t ^ 2 * ‖δ‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm d δ, norm_smul,
      Real.norm_of_nonneg ht₀, mul_pow]
    ring
  have hnorm_res : ‖t • δ‖ ^ 2 = t ^ 2 * ‖δ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht₀, mul_pow]
  have hsum_norm : ‖d - t • δ‖ ^ 2 + ((1 - α) / α) * ‖t • δ‖ ^ 2 =
      ‖d‖ ^ 2 - 2 * t * ⟪δ, d⟫_ℝ + (t ^ 2 / α) * ‖δ‖ ^ 2 := by
    rw [hnorm_F, hnorm_res]
    have hcoef : t ^ 2 * ‖δ‖ ^ 2 + (1 - α) / α * (t ^ 2 * ‖δ‖ ^ 2) =
        (t ^ 2 / α) * ‖δ‖ ^ 2 := by
      field_simp [hα₀.ne']
      ring
    linarith
  have hbh := hLip.norm_grad_sub_sq_le_mul_inner hf x₀ x
  have hinner_ge : (1 / L) * ‖δ‖ ^ 2 ≤ ⟪δ, d⟫_ℝ := by
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀' hL).mpr hbh
  have hstep1 : -2 * t * ⟪δ, d⟫_ℝ ≤ -(2 * t / L) * ‖δ‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hinner_ge (by linarith : 0 ≤ 2 * t)
    linarith [show 2 * t * ((1 / L) * ‖δ‖ ^ 2) = (2 * t / L) * ‖δ‖ ^ 2 by ring]
  have htL : t / α ≤ 2 / L := (div_le_div_iff₀ hα₀ hL).mpr (by linarith [(le_div_iff₀ hL).mp ht₁])
  have hcoef_le : -(2 * t / L) + t ^ 2 / α ≤ 0 := by
    have heq : -(2 * t / L) + t ^ 2 / α = t * (t / α - 2 / L) := by ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos ht₀ (sub_nonpos.mpr htL)
  have htail : -(2 * t / L) * ‖δ‖ ^ 2 + (t ^ 2 / α) * ‖δ‖ ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg ‖δ‖]
  rw [hF_diff, hres_diff, hsum_norm, add_zero, one_mul]
  linarith

end ConvexSmoothGradient

section SubmonotoneAndResolvent

section SubmonotoneDefs

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is *$\tau$-submonotone* in the resolvent
sense (Luke--Nguyen--Tam) if
$-\frac{\tau}{2} \|(u + z) - (v + w)\|^2 \le \langle z - w, u - v \rangle$ for all
$(u, z), (v, w) \in \mathrm{gra}(A)$. -/
def IsSetSubmonotone (τ : ℝ) (A : H → Set H) : Prop :=
  ∀ ⦃u v z w : H⦄, z ∈ A u → w ∈ A v →
    -(τ / 2) * ‖(u + z) - (v + w)‖ ^ 2 ≤ ⟪z - w, u - v⟫_ℝ

/-- Definitional unfolding of `MonotoneOperator.IsSetSubmonotone`. -/
theorem isSetSubmonotone_def (τ : ℝ) (A : H → Set H) :
    IsSetSubmonotone τ A ↔
      ∀ ⦃u v z w : H⦄, z ∈ A u → w ∈ A v →
        -(τ / 2) * ‖(u + z) - (v + w)‖ ^ 2 ≤ ⟪z - w, u - v⟫_ℝ :=
  Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsSetSubmonotone`. -/
@[grind =]
theorem isSetSubmonotone_iff {τ : ℝ} {A : H → Set H} :
    IsSetSubmonotone τ A ↔
      ∀ ⦃u v z w : H⦄, z ∈ A u → w ∈ A v →
        -(τ / 2) * ‖(u + z) - (v + w)‖ ^ 2 ≤ ⟪z - w, u - v⟫_ℝ :=
  Iff.rfl

/-- Monotonicity of `IsSetSubmonotone` in the parameter $\tau$. -/
theorem IsSetSubmonotone.mono {τ₁ τ₂ : ℝ} {A : H → Set H} (hA : IsSetSubmonotone τ₁ A)
    (hτ : τ₁ ≤ τ₂) : IsSetSubmonotone τ₂ A := fun _ _ _ _ hz hw ↦
  (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans (hA hz hw)

/-- **Resolvent of a submonotone operator** (Luke--Nguyen--Tam Proposition 2.3): if
$A : H \to \mathcal{P}(H)$ is $\tau$-submonotone with $\tau \ge 0$ and $J : H \to H$ satisfies
$p - J(p) \in A(J(p))$ for all $p \in D$, then $J$ is $(1 / 2, \tau)$-almost firmly
nonexpansive on $D$. -/
theorem isAlmostFirmlyNonexpansiveOn_of_sub_mem_of_isSetSubmonotone {D : Set H}
    {A : H → Set H} {J : H → H} {τ : ℝ} (hτ : 0 ≤ τ) (hA : IsSetSubmonotone τ A)
    (hJ : ∀ p ∈ D, p - J p ∈ A (J p)) :
    IsAlmostFirmlyNonexpansiveOn D J (1 / 2) τ := by
  rw [isAlmostFirmlyNonexpansiveOn_iff_norm_sq]
  intro q hq
  refine ⟨by norm_num, by norm_num, hτ, fun p hp ↦ ?_⟩
  have hsub := hA (hJ p hp) (hJ q hq)
  rw [add_sub_cancel, add_sub_cancel] at hsub
  have hsplit : p - q = (J p - J q) + ((p - J p) - (q - J q)) := by abel
  have hexp : ‖p - q‖ ^ 2 =
      ‖J p - J q‖ ^ 2 + 2 * ⟪(p - J p) - (q - J q), J p - J q⟫_ℝ +
        ‖(p - J p) - (q - J q)‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, real_inner_comm (J p - J q)]
  have hconst : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
  rw [hconst, one_mul]
  linarith

end SubmonotoneDefs

section NormedResolventBridges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- $0$-submonotonicity coincides with set-valued monotonicity `IsSetMonotone`. -/
theorem isSetSubmonotone_zero_iff {A : H → Set H} :
    IsSetSubmonotone 0 A ↔ IsSetMonotone A := by
  simp only [isSetSubmonotone_iff, isSetMonotone_iff, zero_div, neg_zero, zero_mul]
  exact ⟨fun h x y u v hu hv ↦ by rw [real_inner_comm]; exact h hu hv,
    fun h x y u v hu hv ↦ by rw [real_inner_comm]; exact h hu hv⟩

/-- Every monotone set-valued operator is $\tau$-submonotone for all $\tau \ge 0$. -/
theorem IsSetMonotone.isSetSubmonotone {A : H → Set H} (hA : IsSetMonotone A) {τ : ℝ}
    (hτ : 0 ≤ τ) : IsSetSubmonotone τ A :=
  (isSetSubmonotone_zero_iff.mpr hA).mono hτ

/-- Set-valued resolvent selection form of Luke--Nguyen--Tam Proposition 2.3: if `opSmul t A`
is $\tau$-submonotone ($\tau \ge 0$) and $J(p) \in J_{t A}(p)$ for all $p \in D$, then $J$ is
$(1 / 2, \tau)$-afne on $D$. -/
theorem isAlmostFirmlyNonexpansiveOn_of_mem_setResolvent_of_isSetSubmonotone {D : Set H}
    {A : H → Set H} {J : H → H} {t τ : ℝ} (hτ : 0 ≤ τ)
    (hA : IsSetSubmonotone τ (opSmul t A)) (hJ : ∀ p ∈ D, J p ∈ setResolvent A t p) :
    IsAlmostFirmlyNonexpansiveOn D J (1 / 2) τ := by
  refine isAlmostFirmlyNonexpansiveOn_of_sub_mem_of_isSetSubmonotone hτ hA fun p hp ↦ ?_
  obtain ⟨z, hz, hpz⟩ := mem_setResolvent_iff.mp (hJ p hp)
  refine mem_opSmul_iff.mpr ⟨z, hz, ?_⟩
  exact eq_sub_of_add_eq' hpz

/-- Single-valued resolvent form of Luke--Nguyen--Tam Proposition 2.3: if `opSmul t A` is
$\tau$-submonotone ($\tau \ge 0$) and `HasSingleValuedResolvent A t J`, then `J` is
$(1 / 2, \tau)$-afne on `Set.univ`. -/
theorem isAlmostFirmlyNonexpansiveOn_of_hasSingleValuedResolvent_of_isSetSubmonotone
    {A : H → Set H} {J : H → H} {t τ : ℝ} (hτ : 0 ≤ τ)
    (hA : IsSetSubmonotone τ (opSmul t A)) (hJ : HasSingleValuedResolvent A t J) :
    IsAlmostFirmlyNonexpansiveOn Set.univ J (1 / 2) τ :=
  isAlmostFirmlyNonexpansiveOn_of_mem_setResolvent_of_isSetSubmonotone hτ hA
    fun p _ ↦ hJ.mem_setResolvent p

/-- Resolvent selection of a $\nu$-co-hypomonotone operator at step $\eta > \max(0, 2\nu)$ is
$(\eta / (2(\eta - \nu)), 0)$-almost firmly nonexpansive. -/
theorem isAlmostFirmlyNonexpansiveOn_of_mem_setResolvent_of_isSetCohypomonotone {D : Set H}
    {A : H → Set H} {J : H → H} {ν η : ℝ} (hη : 0 < η) (hνη : 2 * ν < η)
    (hA : IsSetCohypomonotone ν A) (hJ : ∀ p ∈ D, J p ∈ setResolvent A η p) :
    IsAlmostFirmlyNonexpansiveOn D J (η / (2 * (η - ν))) 0 := by
  have hη_ν : 0 < η - ν := by
    by_cases hν : 0 ≤ ν <;> linarith
  have hα₀ : 0 < η / (2 * (η - ν)) := div_pos hη (by linarith)
  have hα₁ : η / (2 * (η - ν)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rw [isAlmostFirmlyNonexpansiveOn_iff_norm_sq]
  intro q hq
  refine ⟨hα₀, hα₁, le_rfl, fun p hp ↦ ?_⟩
  obtain ⟨zp, hzp, hpz⟩ := mem_setResolvent_iff.mp (hJ p hp)
  obtain ⟨zq, hzq, hqz⟩ := mem_setResolvent_iff.mp (hJ q hq)
  have hp_sub : p - J p = η • zp := (eq_sub_of_add_eq' hpz).symm
  have hq_sub : q - J q = η • zq := (eq_sub_of_add_eq' hqz).symm
  have hres_diff : (p - J p) - (q - J q) = η • (zp - zq) := by
    rw [hp_sub, hq_sub, smul_sub]
  have hco := hA hzp hzq
  have hsplit : p - q = (J p - J q) + η • (zp - zq) := by
    rw [← hres_diff]
    abel
  have hexp : ‖p - q‖ ^ 2 =
      ‖J p - J q‖ ^ 2 + 2 * η * ⟪zp - zq, J p - J q⟫_ℝ + η ^ 2 * ‖zp - zq‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, real_inner_smul_right, real_inner_comm (J p - J q),
      norm_smul, Real.norm_of_nonneg hη.le, mul_pow]
    ring
  have hmul : 2 * η * (-ν * ‖zp - zq‖ ^ 2) ≤ 2 * η * ⟪zp - zq, J p - J q⟫_ℝ :=
    mul_le_mul_of_nonneg_left hco (by linarith)
  have hcoef : ((1 - η / (2 * (η - ν))) / (η / (2 * (η - ν)))) * ‖(p - J p) - (q - J q)‖ ^ 2 =
      (η ^ 2 - 2 * η * ν) * ‖zp - zq‖ ^ 2 := by
    rw [hres_diff, norm_smul, Real.norm_of_nonneg hη.le, mul_pow]
    field_simp [hη.ne', hη_ν.ne']
    ring
  rw [hcoef, add_zero, one_mul]
  linarith

/-- Resolvent selection of a $\mu$-hypomonotone operator ($\mu \ge 0$) at step $\eta > 0$ with
$2 \eta \mu < 1$ is $(1 / 2, 2\eta\mu / (1 - 2\eta\mu))$-almost firmly nonexpansive. -/
theorem isAlmostFirmlyNonexpansiveOn_of_mem_setResolvent_of_isSetHypomonotone {D : Set H}
    {A : H → Set H} {J : H → H} {μ η : ℝ} (hμ : 0 ≤ μ) (hη : 0 < η) (hμη : 2 * η * μ < 1)
    (hA : IsSetHypomonotone μ A) (hJ : ∀ p ∈ D, J p ∈ setResolvent A η p) :
    IsAlmostFirmlyNonexpansiveOn D J (1 / 2) ((2 * η * μ) / (1 - 2 * η * μ)) := by
  have hden : 0 < 1 - 2 * η * μ := sub_pos.mpr hμη
  have hε_nn : 0 ≤ (2 * η * μ) / (1 - 2 * η * μ) := div_nonneg (by positivity) hden.le
  rw [isAlmostFirmlyNonexpansiveOn_iff_norm_sq]
  intro q hq
  refine ⟨by norm_num, by norm_num, hε_nn, fun p hp ↦ ?_⟩
  obtain ⟨zp, hzp, hpz⟩ := mem_setResolvent_iff.mp (hJ p hp)
  obtain ⟨zq, hzq, hqz⟩ := mem_setResolvent_iff.mp (hJ q hq)
  have hres_diff : (p - J p) - (q - J q) = η • (zp - zq) := by
    have hp_sub : p - J p = η • zp := (eq_sub_of_add_eq' hpz).symm
    have hq_sub : q - J q = η • zq := (eq_sub_of_add_eq' hqz).symm
    rw [hp_sub, hq_sub, smul_sub]
  have hhypo := hA hzp hzq
  have hsplit : p - q = (J p - J q) + ((p - J p) - (q - J q)) := by abel
  have hexp : ‖p - q‖ ^ 2 =
      ‖J p - J q‖ ^ 2 + 2 * η * ⟪J p - J q, zp - zq⟫_ℝ +
        ‖(p - J p) - (q - J q)‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, hres_diff, real_inner_smul_right, ← hres_diff, mul_assoc]
  have hmul : 2 * η * (-μ * ‖J p - J q‖ ^ 2) ≤ 2 * η * ⟪J p - J q, zp - zq⟫_ℝ :=
    mul_le_mul_of_nonneg_left hhypo (by linarith)
  have hbound : (1 - 2 * η * μ) * ‖J p - J q‖ ^ 2 + ‖(p - J p) - (q - J q)‖ ^ 2 ≤
      ‖p - q‖ ^ 2 := by linarith
  have hdiv : ‖J p - J q‖ ^ 2 + (1 - 2 * η * μ)⁻¹ * ‖(p - J p) - (q - J q)‖ ^ 2 ≤
      (1 - 2 * η * μ)⁻¹ * ‖p - q‖ ^ 2 := by
    have hmul_inv := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hden.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hden.ne', one_mul] at hmul_inv
    exact hmul_inv
  have hinv_ge : (1 : ℝ) ≤ (1 - 2 * η * μ)⁻¹ := by
    rw [one_le_inv₀ hden]
    linarith [show 0 ≤ 2 * η * μ by positivity]
  have h1_eps : 1 + (2 * η * μ) / (1 - 2 * η * μ) = (1 - 2 * η * μ)⁻¹ := by
    field_simp [hden.ne']; ring
  have hconst : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
  rw [hconst, one_mul, h1_eps]
  nlinarith [sq_nonneg ‖(p - J p) - (q - J q)‖]

end NormedResolventBridges

end SubmonotoneAndResolvent

end SteepestDescentAndResolvent

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

section InnerProductWitnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Nonconvex quadratic steepest-descent witness: for $g(x) = -x$ (the gradient of
$f(x) = -\frac{1}{2}\|x\|^2$, with $L = 1$ and $\tau = 1$), every step $x \mapsto x - t\,g(x)$
with $t \ge 0$ and $\alpha \in (0, 1)$ is $(\alpha, 2t + t^2 / \alpha)$-almost firmly
nonexpansive on `Set.univ`. -/
theorem isAlmostFirmlyNonexpansiveOn_steepestDescent_neg_half_norm_sq {α t : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (ht : 0 ≤ t) :
    IsAlmostFirmlyNonexpansiveOn Set.univ (fun x : H ↦ x - t • (-x)) α
      (2 * t + t ^ 2 / α) := by
  have hmain := isAlmostFirmlyNonexpansiveOn_steepestDescent (g := fun x : H ↦ -x)
    (L := 1) (τ := 1)
    (fun x y ↦ by rw [one_mul, show -x - (-y) = -(x - y) by abel, norm_neg])
    (fun x y ↦ by
      rw [show -x - (-y) = -(x - y) by abel, inner_neg_left, real_inner_self_eq_norm_sq,
        neg_one_mul])
    zero_le_one hα₀ hα₁ ht
  simpa only [mul_one, one_pow] using hmain

/-- Sharpness of the nonconvex quadratic steepest-descent violation at $\alpha = 1 / 2$: on any
nontrivial real inner product space, $x \mapsto x - t(-x)$ ($t \ge 0$) is NOT
$(1/2, \varepsilon)$-afne for any $\varepsilon < 2t + 2t^2$, and for $t > 0$ it is NOT
$(\alpha, 0)$-afne for any $\alpha \in \mathbb{R}$. -/
theorem not_isAlmostFirmlyNonexpansiveOn_steepestDescent_neg_half_norm_sq_of_lt [Nontrivial H]
    {t : ℝ} (ht : 0 ≤ t) :
    (∀ ε < 2 * t + 2 * t ^ 2,
      ¬ IsAlmostFirmlyNonexpansiveOn Set.univ (fun x : H ↦ x - t • (-x)) (1 / 2) ε) ∧
    (0 < t → ∀ α : ℝ,
      ¬ IsAlmostFirmlyNonexpansiveOn Set.univ (fun x : H ↦ x - t • (-x)) α 0) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  refine ⟨fun ε hε h ↦ ?_, fun ht_pos α h ↦ ?_⟩
  · have hle := (isAlmostFirmlyNonexpansiveOn_iff_norm_sq.mp h 0 (mem_univ 0)).2.2.2 v
      (mem_univ v)
    simp only [sub_zero, smul_neg, sub_neg_eq_add, neg_zero, smul_zero, sub_add_cancel_left,
      norm_neg] at hle
    have h1 : ‖v + t • v‖ ^ 2 = (1 + t) ^ 2 * ‖v‖ ^ 2 := by
      rw [show v + t • v = (1 + t) • v by module, norm_smul, Real.norm_of_nonneg (by linarith),
        mul_pow]
    have h2 : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht, mul_pow]
    have hconst : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
    rw [h1, h2, hconst, one_mul] at hle
    have hcoef : (1 + t) ^ 2 + t ^ 2 ≤ 1 + ε := by nlinarith
    linarith
  · rw [isAlmostFirmlyNonexpansiveOn_iff_norm_sq] at h
    obtain ⟨hα₀, hα₁, -, hle⟩ := h 0 (mem_univ 0)
    have hv_ineq := hle v (mem_univ v)
    simp only [sub_zero, smul_neg, sub_neg_eq_add, neg_zero, smul_zero, add_zero,
      sub_add_cancel_left, norm_neg, one_mul] at hv_ineq
    have h1 : ‖v + t • v‖ ^ 2 = (1 + t) ^ 2 * ‖v‖ ^ 2 := by
      rw [show v + t • v = (1 + t) • v by module, norm_smul, Real.norm_of_nonneg (by linarith),
        mul_pow]
    have hc_pos : 0 ≤ (1 - α) / α := (one_sub_div_pos hα₀ hα₁).le
    have hnn : 0 ≤ ((1 - α) / α) * ‖t • v‖ ^ 2 := mul_nonneg hc_pos (sq_nonneg _)
    rw [h1] at hv_ineq
    have hcoef : (1 + t) ^ 2 ≤ 1 := by nlinarith
    nlinarith

/-- Sharpness counterexample for convex $L$-smooth gradient descent
(`f x = (L / 2) * ‖x‖ ^ 2`): on any nontrivial real inner product space, for $L > 0$,
$\alpha \in (0, 1)$, and $t > 2\alpha / L$, the gradient step $x \mapsto x - t (L x)$ fails
$(\alpha, 0)$-almost firm nonexpansiveness on `Set.univ`. -/
theorem not_isAlmostFirmlyNonexpansiveOn_half_mul_norm_sq_of_gt [Nontrivial H]
    {L α t : ℝ} (hL : 0 < L) (hα₀ : 0 < α) (ht : 2 * α / L < t) :
    ¬ IsAlmostFirmlyNonexpansiveOn Set.univ (fun x : H ↦ x - t • (L • x)) α 0 := by
  rw [isAlmostFirmlyNonexpansiveOn_iff_norm_sq]
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hle := (h 0 (mem_univ 0)).2.2.2 v (mem_univ v)
  simp only [smul_zero, sub_zero, sub_sub_cancel, add_zero, one_mul] at hle
  have h1 : ‖v - t • (L • v)‖ ^ 2 = (1 - t * L) ^ 2 * ‖v‖ ^ 2 := by
    rw [show v - t • (L • v) = (1 - t * L) • v by module, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have h2 : ‖t • (L • v)‖ ^ 2 = (t * L) ^ 2 * ‖v‖ ^ 2 := by
    rw [smul_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h1, h2] at hle
  have hcoef : (1 - t * L) ^ 2 + ((1 - α) / α) * (t * L) ^ 2 ≤ 1 := by nlinarith
  have hgt : 2 * α < t * L := (div_lt_iff₀ hL).mp ht
  have hexp : (1 - t * L) ^ 2 + ((1 - α) / α) * (t * L) ^ 2 - 1 =
      t * L * (t * L - 2 * α) / α := by
    field_simp [hα₀.ne']; ring
  have hpos : 0 < t * L * (t * L - 2 * α) / α :=
    div_pos (mul_pos (by linarith) (sub_pos.mpr hgt)) hα₀
  linarith

/-- Sharpness witness for submonotone resolvent violation (Luke--Nguyen--Tam Proposition 2.3):
on any nontrivial real inner product space and for every $\tau \ge 0$, there exist a
$\tau$-submonotone operator $A : H \to \mathcal{P}(H)$ and its single-valued unit-step resolvent
$J : H \to H$ such that $J$ is $(1 / 2, \tau)$-afne on `Set.univ` yet fails
$(1 / 2, \varepsilon)$-afne on `Set.univ` for every $\varepsilon < \tau$. -/
theorem exists_isSetSubmonotone_resolvent_sharp [Nontrivial H] {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ (A : H → Set H) (J : H → H),
      IsSetSubmonotone τ A ∧
      HasSingleValuedResolvent A 1 J ∧
      IsAlmostFirmlyNonexpansiveOn Set.univ J (1 / 2) τ ∧
      ∀ ε < τ, ¬ IsAlmostFirmlyNonexpansiveOn Set.univ J (1 / 2) ε := by
  let c : ℝ := (1 + Real.sqrt (1 + 2 * τ)) / 2
  let k : ℝ := (1 - c) / c
  have hrad : 1 ≤ Real.sqrt (1 + 2 * τ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hc_ge : 1 ≤ c := by dsimp only [c]; linarith
  have hc_pos : 0 < c := by linarith
  have hsq_rad : Real.sqrt (1 + 2 * τ) ^ 2 = 1 + 2 * τ := Real.sq_sqrt (by linarith)
  have hc_quad : 2 * c ^ 2 - 2 * c = τ := by
    dsimp only [c]
    nlinarith [hsq_rad]
  have hk_add : 1 + k = 1 / c := by
    dsimp only [k]; field_simp [hc_pos.ne']; ring
  have hsub_id : -(τ / 2) * (1 + k) ^ 2 = k := by
    rw [hk_add]
    dsimp only [k]
    field_simp [hc_pos.ne']
    linarith [hc_quad]
  let A : H → Set H := ofFun fun u ↦ k • u
  let J : H → H := fun p ↦ c • p
  have hA : IsSetSubmonotone τ A := by
    rintro u v _ _ rfl rfl
    have h1 : (u + k • u) - (v + k • v) = (1 + k) • (u - v) := by module
    have h2 : k • u - k • v = k • (u - v) := (smul_sub k u v).symm
    rw [h1, h2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ← mul_assoc, hsub_id]
  have hJ_res : HasSingleValuedResolvent A 1 J := by
    intro p
    ext x
    rw [mem_setResolvent_one_iff, Set.mem_singleton_iff, mem_ofFun_iff]
    constructor
    · intro hpx
      have hc_eq : (1 + k) • x = p := by
        calc (1 + k) • x = x + k • x := by module
          _ = x + (p - x) := by rw [← hpx]
          _ = p := add_sub_cancel x p
      rw [hk_add] at hc_eq
      calc x = c • ((1 / c) • x) := by rw [smul_smul, mul_one_div_cancel hc_pos.ne', one_smul]
        _ = c • p := by rw [hc_eq]
    · rintro rfl
      change p - c • p = k • (c • p)
      rw [smul_smul]
      have hkc : k * c = 1 - c := by dsimp only [k]; field_simp [hc_pos.ne']
      rw [hkc]
      module
  have hJ_afne : IsAlmostFirmlyNonexpansiveOn Set.univ J (1 / 2) τ :=
    isAlmostFirmlyNonexpansiveOn_of_hasSingleValuedResolvent_of_isSetSubmonotone hτ
      (by simpa only [opSmul_one] using hA) hJ_res
  refine ⟨A, J, hA, hJ_res, hJ_afne, fun ε hε hbad ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hle := (isAlmostFirmlyNonexpansiveOn_iff_norm_sq.mp hbad 0 (mem_univ 0)).2.2.2 v
    (mem_univ v)
  simp only [J, smul_zero, sub_zero, norm_smul, Real.norm_of_nonneg hc_pos.le] at hle
  have hres : ‖v - c • v‖ ^ 2 = (1 - c) ^ 2 * ‖v‖ ^ 2 := by
    rw [show v - c • v = (1 - c) • v by module, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hconst : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
  rw [hconst, one_mul, mul_pow, hres] at hle
  have hc_sum : c ^ 2 + (1 - c) ^ 2 = 1 + τ := by linarith [hc_quad]
  have hcoef : c ^ 2 + (1 - c) ^ 2 ≤ 1 + ε := by nlinarith
  linarith

end InnerProductWitnesses

section RealSinWitness

/-- Nonconvex sinusoidal steepest-descent witness on `ℝ`: for $f(x) = \sin(x)$ ($g(x) = \cos(x)$,
$L = 1$, $\tau = 1$), the gradient step $x \mapsto x - t \cos(x)$ is
$(\alpha, 2t + t^2 / \alpha)$-almost firmly nonexpansive for all $\alpha \in (0, 1)$ and $t \ge 0$
(in particular $(1 / 2, 9 / 32)$-afne at $t = 1 / 8$, with $9 / 32 < 1$). -/
theorem isAlmostFirmlyNonexpansiveOn_steepestDescent_sin {α t : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (ht : 0 ≤ t) :
    IsAlmostFirmlyNonexpansiveOn Set.univ (fun x : ℝ ↦ x - t * Real.cos x) α
      (2 * t + t ^ 2 / α) := by
  have hLip : ∀ x y : ℝ, ‖Real.cos x - Real.cos y‖ ≤ 1 * ‖x - y‖ := fun x y ↦
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (Real.hasDerivAt_cos z).differentiableAt)
      (fun z _ ↦ by
        rw [Real.deriv_cos, norm_neg, Real.norm_eq_abs]
        exact Real.abs_sin_le_one z)
      convex_univ (mem_univ y) (mem_univ x)
  have hhypo : ∀ x y : ℝ, -(1 : ℝ) * ‖x - y‖ ^ 2 ≤ ⟪Real.cos x - Real.cos y, x - y⟫_ℝ :=
    fun x y ↦ by
      have hcs : |⟪Real.cos x - Real.cos y, x - y⟫_ℝ| ≤
          ‖Real.cos x - Real.cos y‖ * ‖x - y‖ :=
        abs_real_inner_le_norm _ _
      have h1 := hLip x y
      rw [one_mul] at h1
      have hle : |⟪Real.cos x - Real.cos y, x - y⟫_ℝ| ≤ ‖x - y‖ ^ 2 :=
        hcs.trans (by nlinarith [norm_nonneg (x - y)])
      linarith [(abs_le.mp hle).1]
  have hmain := isAlmostFirmlyNonexpansiveOn_steepestDescent (g := Real.cos) (L := 1) (τ := 1)
    hLip hhypo zero_le_one hα₀ hα₁ ht
  simpa only [smul_eq_mul, mul_one, one_pow] using hmain

/-- For $t = 1 / 8$, the sinusoidal steepest-descent map $x \mapsto x - \frac{1}{8}\cos(x)$ is
$(1 / 2, 9 / 32)$-almost firmly nonexpansive (with $9 / 32 < 1$), yet fails $(\alpha, 0)$-almost
firm nonexpansiveness on `Set.univ` for every $\alpha \in \mathbb{R}$. -/
theorem not_isAlmostFirmlyNonexpansiveOn_steepestDescent_sin_zero :
    IsAlmostFirmlyNonexpansiveOn Set.univ (fun x : ℝ ↦ x - (1 / 8 : ℝ) * Real.cos x)
      (1 / 2) (9 / 32) ∧
    ∀ α : ℝ, ¬ IsAlmostFirmlyNonexpansiveOn Set.univ
      (fun x : ℝ ↦ x - (1 / 8 : ℝ) * Real.cos x) α 0 := by
  refine ⟨?_, fun α h ↦ ?_⟩
  · have hsin := isAlmostFirmlyNonexpansiveOn_steepestDescent_sin (α := 1 / 2) (t := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num)
    rwa [show (2 : ℝ) * (1 / 8) + (1 / 8) ^ 2 / (1 / 2) = 9 / 32 by norm_num] at hsin
  · have hle := (h 0 (mem_univ 0)).norm_sub_sq_le (mem_univ Real.pi)
    simp only [Real.cos_pi, mul_neg, mul_one, sub_neg_eq_add, Real.cos_zero, zero_sub, add_zero,
      one_mul, Real.norm_eq_abs, sq_abs] at hle
    nlinarith [Real.pi_pos]

end RealSinWitness

end Witnesses

end MonotoneOperator
