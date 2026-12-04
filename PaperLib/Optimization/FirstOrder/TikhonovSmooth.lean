/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.GameTheory.InverseVariationalInequality
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tikhonov Regularization of Smooth Convex Objectives in Hilbert Spaces

Coordinate-free descent inequalities, Tikhonov regularization, parameter-variation Lipschitz
bounds, minimal-norm minimizer selection, and strong Hilbert-space convergence as `ε → 0⁺` for
convex `L`-smooth objectives on real inner product and Hilbert spaces.

## Main declarations

* `TauCeti.HasLipschitzGrad.bregman_ge_div_two_mul_of_convexOn`,
  `TauCeti.HasLipschitzGrad.apply_sub_smul_le_of_convexOn`,
  `TauCeti.HasLipschitzGrad.apply_sub_smul_le_half_of_convexOn`,
  `TauCeti.HasLipschitzGrad.apply_sub_smul_le_half_of_le_one_div`: smooth-convex Bregman gradient
  lower bound and modified one-step descent inequalities.
* `Optimization.tikhonovQuadObj`, `Optimization.tikhonovGrad`,
  `Optimization.strongConvexOn_tikhonovQuadObj`, `Optimization.hasFDerivAt_tikhonovQuadObj`,
  `Optimization.hasLipschitzGrad_tikhonovQuadObj`,
  `Optimization.tikhonovQuadObj_sub_ge_inner_add_half`,
  `Optimization.tikhonovQuadObj_sub_ge_half_of_isMin`,
  `Optimization.sub_le_tikhonovQuadObj_sub_add_half`: Tikhonov-regularized objective and gradient
  calculus.
* `Optimization.existsUnique_isMinOn_tikhonovQuadObj`, `Optimization.tikhonovMin`,
  `Optimization.isMinOn_tikhonovMin`, `Optimization.eq_tikhonovMin_of_isMinOn`,
  `Optimization.tikhonovGrad_tikhonovMin_eq_zero`, `Optimization.norm_tikhonovMin_le_of_le`,
  `Optimization.norm_tikhonovMin_sub_le_left`, `Optimization.norm_tikhonovMin_sub_le_right`,
  `Optimization.norm_tikhonovMin_sub_le_min`: existence, uniqueness, Fermat stationarity, and
  parameter-variation bounds for Tikhonov minimizers on complete real inner product spaces.
* `Optimization.argminSet`, `Optimization.isClosed_argminSet`, `Optimization.convex_argminSet`,
  `Optimization.existsUnique_minNormMinimizer`, `Optimization.minNormMinimizer`,
  `Optimization.minNormMinimizer_mem_argminSet`, `Optimization.isMinOn_minNormMinimizer`,
  `Optimization.norm_minNormMinimizer_le`, `Optimization.eq_minNormMinimizer_of_isMinOn`,
  `Optimization.inner_minNormMinimizer_le_norm_sq`,
  `Optimization.norm_tikhonovMin_le_of_mem_argminSet`,
  `Optimization.norm_tikhonovMin_le_minNormMinimizer`,
  `Optimization.tendsto_tikhonovMin_minNormMinimizer`,
  `Optimization.tendsto_tikhonovMin_minNormMinimizer_nhdsWithin`: minimal-norm minimizer
  selection and strong Tikhonov convergence as `ε → 0⁺`.
* `Optimization.rankOneQuad_fin2_tikhonov_witness`: nontrivial `EuclideanSpace ℝ (Fin 2)` witness
  with a non-singleton minimizer line, nonzero minimal-norm minimizer, closed-form Tikhonov
  trajectory, and verified strong convergence.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

/-! ### 1. Smooth-Convex Bregman Gradient Inequality and Modified Descent Lemma -/

namespace TauCeti.HasLipschitzGrad

section ModifiedDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Smooth-convex Bregman gradient lower bound: for `0 < L`, `ConvexOn ℝ univ f`, and
`HasLipschitzGrad L f g`, `1 / (2 * L) * ‖g y - g x‖ ^ 2 + ⟪g y, x - y⟫_ℝ + f y ≤ f x`. -/
theorem bregman_ge_div_two_mul_of_convexOn {L : ℝ} {f : H → ℝ} {g : H → H}
    (h : HasLipschitzGrad L f g) (hL : 0 < L) (hf : ConvexOn ℝ univ f) (x y : H) :
    1 / (2 * L) * ‖g y - g x‖ ^ 2 + ⟪g y, x - y⟫_ℝ + f y ≤ f x := by
  have hb := div_two_mul_norm_grad_sub_sq_le_bregman hL hf h.hasFDerivAt
    h.apply_le_add_inner_add_div_norm_sq y x
  rw [norm_sub_rev (g x) (g y)] at hb
  linarith

/-- General-step modified descent inequality for convex `L`-smooth functions (`0 < L`):
for any `s : ℝ` and `x, y : H`,
`f (y - s • g y) ≤ f x + ⟪g y, y - x⟫_ℝ + (L / 2 * s ^ 2 - s) * ‖g y‖ ^ 2 -
1 / (2 * L) * ‖g y - g x‖ ^ 2`. -/
theorem apply_sub_smul_le_of_convexOn {L : ℝ} {f : H → ℝ} {g : H → H}
    (h : HasLipschitzGrad L f g) (hL : 0 < L) (hf : ConvexOn ℝ univ f) (s : ℝ) (x y : H) :
    f (y - s • g y) ≤
      f x + ⟪g y, y - x⟫_ℝ + (L / 2 * s ^ 2 - s) * ‖g y‖ ^ 2 - 1 / (2 * L) * ‖g y - g x‖ ^ 2 := by
  have hdesc := h.apply_le_add_inner_add_div_norm_sq y (y - s • g y)
  have hbreg := h.bregman_ge_div_two_mul_of_convexOn hL hf x y
  have hstep : (y - s • g y) - y = -(s • g y) := by abel
  have hin_step : ⟪g y, (y - s • g y) - y⟫_ℝ = -s * ‖g y‖ ^ 2 := by
    rw [hstep, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hnorm_step : ‖(y - s • g y) - y‖ ^ 2 = s ^ 2 * ‖g y‖ ^ 2 := by
    rw [hstep, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hin_opp : ⟪g y, x - y⟫_ℝ = -⟪g y, y - x⟫_ℝ := by
    rw [show x - y = -(y - x) by abel, inner_neg_right]
  rw [hin_step, hnorm_step] at hdesc
  rw [hin_opp] at hbreg
  linarith

/-- Half-step modified descent inequality for convex `L`-smooth functions with `0 < s` and
`L * s ≤ 1` (valid for all `0 ≤ L`, including `L = 0`):
`f (y - s • g y) ≤ f x + ⟪g y, y - x⟫_ℝ - s / 2 * ‖g y‖ ^ 2 - s / 2 * ‖g y - g x‖ ^ 2`. -/
theorem apply_sub_smul_le_half_of_convexOn {L : ℝ} {f : H → ℝ} {g : H → H}
    (h : HasLipschitzGrad L f g) (hf : ConvexOn ℝ univ f) {s : ℝ} (hs : 0 < s)
    (hLs : L * s ≤ 1) (x y : H) :
    f (y - s • g y) ≤ f x + ⟪g y, y - x⟫_ℝ - s / 2 * ‖g y‖ ^ 2 - s / 2 * ‖g y - g x‖ ^ 2 := by
  rcases h.nonneg.eq_or_lt with hL0 | hLpos
  · have hlip := h.lipschitz y x
    rw [← hL0, zero_mul, norm_le_zero_iff] at hlip
    have hdesc := h.apply_le_add_inner_add_div_norm_sq y (y - s • g y)
    have hconv := hf.add_inner_le_of_hasFDerivAt (h.hasFDerivAt y) x
    have hstep : (y - s • g y) - y = -(s • g y) := by abel
    have hin_step : ⟪g y, (y - s • g y) - y⟫_ℝ = -s * ‖g y‖ ^ 2 := by
      rw [hstep, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have hin_opp : ⟪g y, x - y⟫_ℝ = -⟪g y, y - x⟫_ℝ := by
      rw [show x - y = -(y - x) by abel, inner_neg_right]
    rw [← hL0, zero_div, zero_mul, add_zero, hin_step] at hdesc
    rw [hin_opp] at hconv
    have hgy_nn : 0 ≤ s / 2 * ‖g y‖ ^ 2 := by positivity
    rw [hlip, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
    linarith
  · have hgen := h.apply_sub_smul_le_of_convexOn hLpos hf s x y
    have hs_le : s ≤ 1 / L := (le_div_iff₀' hLpos).2 hLs
    have hdiv_le : s / 2 ≤ 1 / (2 * L) := by
      have hhalf : s / 2 ≤ (1 / L) / 2 := div_le_div_of_nonneg_right hs_le (by norm_num)
      rwa [div_div, mul_comm L 2] at hhalf
    have hcoeff1 : L / 2 * s ^ 2 - s ≤ -(s / 2) := by
      have hfac : L / 2 * s ^ 2 - s + s / 2 = (L * s - 1) * (s / 2) := by ring
      have hneg : (L * s - 1) * (s / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hLs) (by positivity)
      linarith
    have h1 : (L / 2 * s ^ 2 - s) * ‖g y‖ ^ 2 ≤ -(s / 2) * ‖g y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff1 (sq_nonneg _)
    have h2 : s / 2 * ‖g y - g x‖ ^ 2 ≤ 1 / (2 * L) * ‖g y - g x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)
    linarith

/-- Convenience form of `TauCeti.HasLipschitzGrad.apply_sub_smul_le_half_of_convexOn` for
`0 < L`, `0 < s`, and `s ≤ 1 / L`. -/
theorem apply_sub_smul_le_half_of_le_one_div {L : ℝ} {f : H → ℝ} {g : H → H}
    (h : HasLipschitzGrad L f g) (hL : 0 < L) (hf : ConvexOn ℝ univ f) {s : ℝ} (hs : 0 < s)
    (hsL : s ≤ 1 / L) (x y : H) :
    f (y - s • g y) ≤ f x + ⟪g y, y - x⟫_ℝ - s / 2 * ‖g y‖ ^ 2 - s / 2 * ‖g y - g x‖ ^ 2 :=
  h.apply_sub_smul_le_half_of_convexOn hf hs ((le_div_iff₀' hL).1 hsL) x y

end ModifiedDescent

end TauCeti.HasLipschitzGrad

namespace Optimization

open TauCeti

/-! ### 2. Tikhonov-Regularized Smooth Convex Objective -/

section TikhonovObjDefs

variable {H : Type*} [Norm H]

/-- Tikhonov-regularized objective `f x + ε / 2 * ‖x‖ ^ 2`. -/
def tikhonovQuadObj (f : H → ℝ) (ε : ℝ) (x : H) : ℝ :=
  f x + ε / 2 * ‖x‖ ^ 2

/-- Definitional formula for `Optimization.tikhonovQuadObj`. -/
theorem tikhonovQuadObj_def (f : H → ℝ) (ε : ℝ) (x : H) :
    tikhonovQuadObj f ε x = f x + ε / 2 * ‖x‖ ^ 2 := rfl

/-- At regularization parameter `ε = 0`, `tikhonovQuadObj` reduces to `f`. -/
@[simp, grind =]
theorem tikhonovQuadObj_zero (f : H → ℝ) (x : H) : tikhonovQuadObj f 0 x = f x := by
  simp [tikhonovQuadObj_def]

/-- Tikhonov regularization of the zero objective equals `ε / 2 * ‖x‖ ^ 2`. -/
@[simp, grind =]
theorem tikhonovQuadObj_zero_fun (ε : ℝ) (x : H) :
    tikhonovQuadObj (0 : H → ℝ) ε x = ε / 2 * ‖x‖ ^ 2 := by
  simp [tikhonovQuadObj_def]

/-- Unregularized difference bound at a global minimizer `xbar` of `tikhonovQuadObj f ε` (`0 ≤ ε`):
`f x - f y ≤ tikhonovQuadObj f ε x - tikhonovQuadObj f ε xbar + ε / 2 * ‖y‖ ^ 2`. -/
theorem sub_le_tikhonovQuadObj_sub_add_half {ε : ℝ} {f : H → ℝ} (hε : 0 ≤ ε) {xbar : H}
    (hmin : IsMinOn (tikhonovQuadObj f ε) univ xbar) (x y : H) :
    f x - f y ≤ tikhonovQuadObj f ε x - tikhonovQuadObj f ε xbar + ε / 2 * ‖y‖ ^ 2 := by
  have hxy : tikhonovQuadObj f ε xbar ≤ tikhonovQuadObj f ε y := isMinOn_univ_iff.1 hmin y
  have hx_nn : 0 ≤ ε / 2 * ‖x‖ ^ 2 := by positivity
  rw [tikhonovQuadObj_def f ε y] at hxy
  rw [tikhonovQuadObj_def f ε x]
  linarith

end TikhonovObjDefs

section TikhonovObjZeroPoint

variable {H : Type*} [SeminormedAddCommGroup H]

/-- At the origin `x = 0`, `tikhonovQuadObj f ε 0` equals `f 0`. -/
@[simp, grind =]
theorem tikhonovQuadObj_apply_zero (f : H → ℝ) (ε : ℝ) : tikhonovQuadObj f ε 0 = f 0 := by
  simp [tikhonovQuadObj_def]

end TikhonovObjZeroPoint

section TikhonovGradDefs

variable {H : Type*} [AddCommMonoid H] [Module ℝ H]

/-- Tikhonov-regularized gradient `g x + ε • x`. -/
def tikhonovGrad (g : H → H) (ε : ℝ) (x : H) : H :=
  g x + ε • x

/-- Definitional formula for `Optimization.tikhonovGrad`. -/
theorem tikhonovGrad_def (g : H → H) (ε : ℝ) (x : H) :
    tikhonovGrad g ε x = g x + ε • x := rfl

/-- At regularization parameter `ε = 0`, `tikhonovGrad` reduces to `g`. -/
@[simp, grind =]
theorem tikhonovGrad_zero (g : H → H) (x : H) : tikhonovGrad g 0 x = g x := by
  simp [tikhonovGrad_def]

/-- Tikhonov gradient of the zero field equals `ε • x`. -/
@[simp, grind =]
theorem tikhonovGrad_zero_fun (ε : ℝ) (x : H) : tikhonovGrad (0 : H → H) ε x = ε • x := by
  simp [tikhonovGrad_def]

/-- At the origin `x = 0`, `tikhonovGrad g ε 0` equals `g 0`. -/
@[simp, grind =]
theorem tikhonovGrad_apply_zero (g : H → H) (ε : ℝ) : tikhonovGrad g ε 0 = g 0 := by
  simp [tikhonovGrad_def]

end TikhonovGradDefs

section TikhonovObjCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `f` is convex on `Set.univ`, then `tikhonovQuadObj f ε` is `ε`-strongly convex on `Set.univ`
for any `ε : ℝ`. -/
theorem strongConvexOn_tikhonovQuadObj {f : H → ℝ} (ε : ℝ) (hf : ConvexOn ℝ univ f) :
    StrongConvexOn univ ε (tikhonovQuadObj f ε) := by
  rw [strongConvexOn_iff_convex]
  simpa only [tikhonovQuadObj_def, add_sub_cancel_right] using hf

/-- Fréchet derivative of `tikhonovQuadObj f ε` at `x` when `f` has gradient `g x` at `x`. -/
theorem hasFDerivAt_tikhonovQuadObj {f : H → ℝ} {g : H → H} {x : H}
    (hd : HasFDerivAt f (innerSL ℝ (g x)) x) (ε : ℝ) :
    HasFDerivAt (tikhonovQuadObj f ε) (innerSL ℝ (tikhonovGrad g ε x)) x := by
  have hq : HasFDerivAt (fun z : H ↦ ε / 2 * ‖z‖ ^ 2) ((ε / 2) • (2 • innerSL ℝ x)) x := by
    convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (ε / 2) using 1
  have hsum : HasFDerivAt (tikhonovQuadObj f ε) (innerSL ℝ (g x) + (ε / 2) • (2 • innerSL ℝ x)) x :=
    hd.add hq
  refine hsum.congr_fderiv ?_
  ext v
  simp only [tikhonovGrad_def, add_apply, smul_apply, innerSL_apply_apply, inner_add_left,
    real_inner_smul_left, nsmul_eq_mul, smul_eq_mul]
  ring

/-- If `f` has `L`-Lipschitz gradient `g` and `0 ≤ ε`, then `tikhonovQuadObj f ε` has
`(L + ε)`-Lipschitz gradient `tikhonovGrad g ε`. -/
theorem hasLipschitzGrad_tikhonovQuadObj {L ε : ℝ} {f : H → ℝ} {g : H → H}
    (h : HasLipschitzGrad L f g) (hε : 0 ≤ ε) :
    HasLipschitzGrad (L + ε) (tikhonovQuadObj f ε) (tikhonovGrad g ε) := by
  refine ⟨add_nonneg h.nonneg hε, fun x ↦ hasFDerivAt_tikhonovQuadObj (h.hasFDerivAt x) ε,
    fun x y ↦ ?_⟩
  have hdiff : tikhonovGrad g ε x - tikhonovGrad g ε y = (g x - g y) + ε • (x - y) := by
    simp only [tikhonovGrad_def, smul_sub]
    abel
  rw [hdiff]
  calc
    ‖(g x - g y) + ε • (x - y)‖ ≤ ‖g x - g y‖ + ‖ε • (x - y)‖ := norm_add_le _ _
    _ = ‖g x - g y‖ + ε * ‖x - y‖ := by rw [norm_smul, Real.norm_of_nonneg hε]
    _ ≤ L * ‖x - y‖ + ε * ‖x - y‖ := by gcongr; exact h.lipschitz x y
    _ = (L + ε) * ‖x - y‖ := by ring

/-- First-order quadratic lower bound for `tikhonovQuadObj f ε`:
`⟪tikhonovGrad g ε x, y - x⟫_ℝ + ε / 2 * ‖x - y‖ ^ 2 ≤
tikhonovQuadObj f ε y - tikhonovQuadObj f ε x`. -/
theorem tikhonovQuadObj_sub_ge_inner_add_half {L ε : ℝ} {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (h : HasLipschitzGrad L f g) (x y : H) :
    ⟪tikhonovGrad g ε x, y - x⟫_ℝ + ε / 2 * ‖x - y‖ ^ 2 ≤
      tikhonovQuadObj f ε y - tikhonovQuadObj f ε x := by
  have hle := (strongConvexOn_tikhonovQuadObj ε hf).add_inner_add_half_le_of_hasFDerivAt
    (hasFDerivAt_tikhonovQuadObj (h.hasFDerivAt x) ε) y
  rw [norm_sub_rev y x] at hle
  linarith

/-- Quadratic lower growth at any global minimizer `xbar` of `tikhonovQuadObj f ε` when `f` is
convex on `Set.univ`:
`ε / 2 * ‖x - xbar‖ ^ 2 ≤ tikhonovQuadObj f ε x - tikhonovQuadObj f ε xbar`. -/
theorem tikhonovQuadObj_sub_ge_half_of_isMin {ε : ℝ} {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    {xbar : H} (hmin : IsMinOn (tikhonovQuadObj f ε) univ xbar) (x : H) :
    ε / 2 * ‖x - xbar‖ ^ 2 ≤ tikhonovQuadObj f ε x - tikhonovQuadObj f ε xbar :=
  (strongConvexOn_tikhonovQuadObj ε hf).half_mul_norm_sub_sq_le_of_isMin hmin x

end TikhonovObjCalculus

/-! ### 3. Existence, Uniqueness, and Parameter-Variation Bounds for Tikhonov Minimizers -/

section TikhonovMinComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Existence and uniqueness of the global minimizer of `tikhonovQuadObj f ε` (`0 < ε`) on any
complete real inner product space for a convex `L`-smooth objective `f`. -/
theorem existsUnique_isMinOn_tikhonovQuadObj [CompleteSpace H] {L ε : ℝ} {f : H → ℝ} {g : H → H}
    (hε : 0 < ε) (hf : ConvexOn ℝ univ f) (h : HasLipschitzGrad L f g) :
    ∃! xbar : H, IsMinOn (tikhonovQuadObj f ε) univ xbar := by
  let F : H → ℝ := tikhonovQuadObj f ε
  have hbdd : BddBelow (range F) := by
    refine ⟨f 0 - ‖g 0‖ ^ 2 / (2 * ε), forall_mem_range.2 fun x ↦ ?_⟩
    have htan := hf.add_inner_le_of_hasFDerivAt (h.hasFDerivAt 0) x
    rw [sub_zero] at htan
    have hcs : -(‖g 0‖ * ‖x‖) ≤ ⟪g 0, x⟫_ℝ := by
      have hneg := real_inner_le_norm (-g 0) x
      rw [inner_neg_left, norm_neg] at hneg
      linarith
    have hsq : 0 ≤ ε / 2 * (‖x‖ - ‖g 0‖ / ε) ^ 2 := by positivity
    have halg : ε / 2 * (‖x‖ - ‖g 0‖ / ε) ^ 2 =
        ε / 2 * ‖x‖ ^ 2 - ‖g 0‖ * ‖x‖ + ‖g 0‖ ^ 2 / (2 * ε) := by
      have hε0 : ε ≠ 0 := hε.ne'
      field_simp
      ring
    dsimp only [F]
    rw [tikhonovQuadObj_def]
    linarith
  let d : ℝ := ⨅ x : H, F x
  have hd_le : ∀ x : H, d ≤ F x := fun x ↦ ciInf_le hbdd x
  have hex_seq : ∀ n : ℕ, ∃ x : H, F x < d + 1 / ((n : ℝ) + 1) := fun n ↦
    exists_lt_of_ciInf_lt (lt_add_of_le_of_pos le_rfl Nat.one_div_pos_of_nat)
  let u : ℕ → H := fun n ↦ (hex_seq n).choose
  have hu_lt : ∀ n : ℕ, F (u n) < d + 1 / ((n : ℝ) + 1) := fun n ↦ (hex_seq n).choose_spec
  have hsc := strongConvexOn_tikhonovQuadObj ε hf
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 8 * δ ^ 2 by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmid := hsc.2 (mem_univ (u m)) (mem_univ (u n)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have hd_mid : d ≤ F ((1 / 2 : ℝ) • u m + (1 / 2 : ℝ) • u n) := hd_le _
    have hm_lt : F (u m) < d + 1 / ((N : ℝ) + 1) := by
      have hdiv : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := Nat.one_div_le_one_div hm
      linarith [hu_lt m]
    have hn_lt : F (u n) < d + 1 / ((N : ℝ) + 1) := by
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := Nat.one_div_le_one_div hn
      linarith [hu_lt n]
    have hsq_lt : ε / 8 * ‖u m - u n‖ ^ 2 < ε / 8 * δ ^ 2 := by
      have hhalf : (1 / 2 : ℝ) * F (u m) + (1 / 2 : ℝ) * F (u n) < d + 1 / ((N : ℝ) + 1) := by
        linarith
      linarith
    have hnorm_sq : ‖u m - u n‖ ^ 2 < δ ^ 2 := by
      have hpos : 0 < ε / 8 := by positivity
      exact lt_of_mul_lt_mul_left hsq_lt hpos.le
    rw [dist_eq_norm]
    by_contra hge
    push Not at hge
    nlinarith [norm_nonneg (u m - u n), hδ]
  obtain ⟨xbar, hxbar_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hF_cont : Continuous F := h.continuous.add (continuous_const.mul (continuous_norm.pow 2))
  have hF_lim_xbar : Tendsto (fun n ↦ F (u n)) atTop (𝓝 (F xbar)) :=
    (hF_cont.continuousAt.tendsto).comp hxbar_lim
  have hF_lim_d : Tendsto (fun n ↦ F (u n)) atTop (𝓝 d) := by
    have hup : Tendsto (fun n : ℕ ↦ d + 1 / ((n : ℝ) + 1)) atTop (𝓝 d) := by
      have hlim := (tendsto_const_nhds (x := d)).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n ↦ hd_le (u n)) (fun n ↦ (hu_lt n).le)
  have hFxbar : F xbar = d := tendsto_nhds_unique hF_lim_xbar hF_lim_d
  have hmin : IsMinOn F univ xbar := fun y _ ↦ hFxbar.symm ▸ hd_le y
  refine ⟨xbar, hmin, fun y hy ↦ ?_⟩
  have hgrow := tikhonovQuadObj_sub_ge_half_of_isMin hf hmin y
  have hy_le : F y ≤ F xbar := hy (mem_univ xbar)
  have hsq_nonpos : ε / 2 * ‖y - xbar‖ ^ 2 ≤ 0 := by
    change ε / 2 * ‖y - xbar‖ ^ 2 ≤ F y - F xbar at hgrow
    linarith
  have hnorm0 : ‖y - xbar‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hsq_nonpos (by positivity)
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hnorm0 (sq_nonneg _))))

end TikhonovMinComplete

section TikhonovMinDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- Canonical global minimizer of `tikhonovQuadObj f ε` on `Set.univ` when one exists (and `0`
otherwise). -/
def tikhonovMin (f : H → ℝ) (ε : ℝ) : H := by
  classical
  exact if h : ∃ x : H, IsMinOn (tikhonovQuadObj f ε) univ x then h.choose else 0

/-- Unfolded `dite` definition of `Optimization.tikhonovMin`. -/
theorem tikhonovMin_def (f : H → ℝ) (ε : ℝ) :
    tikhonovMin f ε =
      @dite H (∃ x : H, IsMinOn (tikhonovQuadObj f ε) univ x) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

end TikhonovMinDefs

section TikhonovMinProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- When `0 < ε`, `f` is convex on `Set.univ`, and `f` has `L`-Lipschitz gradient `g` on a
complete space `H`, `tikhonovMin f ε` globally minimizes `tikhonovQuadObj f ε`. -/
theorem isMinOn_tikhonovMin [CompleteSpace H] {L ε : ℝ} {f : H → ℝ} {g : H → H}
    (hε : 0 < ε) (hf : ConvexOn ℝ univ f) (h : HasLipschitzGrad L f g) :
    IsMinOn (tikhonovQuadObj f ε) univ (tikhonovMin f ε) := by
  classical
  have hex : ∃ x : H, IsMinOn (tikhonovQuadObj f ε) univ x :=
    (existsUnique_isMinOn_tikhonovQuadObj hε hf h).exists
  have hval : tikhonovMin f ε = hex.choose := by
    rw [tikhonovMin_def]
    simp only [hex, ↓reduceDIte]
  rw [hval]
  exact hex.choose_spec

/-- Uniqueness characterization of `Optimization.tikhonovMin`: any global minimizer of
`tikhonovQuadObj f ε` equals `tikhonovMin f ε`. -/
theorem eq_tikhonovMin_of_isMinOn [CompleteSpace H] {L ε : ℝ} {f : H → ℝ} {g : H → H}
    (hε : 0 < ε) (hf : ConvexOn ℝ univ f) (h : HasLipschitzGrad L f g) {x : H}
    (hmin : IsMinOn (tikhonovQuadObj f ε) univ x) :
    x = tikhonovMin f ε :=
  (existsUnique_isMinOn_tikhonovQuadObj hε hf h).unique hmin (isMinOn_tikhonovMin hε hf h)

/-- First-order stationarity of `tikhonovMin f ε`:
`g (tikhonovMin f ε) + ε • tikhonovMin f ε = 0`. -/
theorem tikhonovGrad_tikhonovMin_eq_zero [CompleteSpace H] {L ε : ℝ} {f : H → ℝ} {g : H → H}
    (hε : 0 < ε) (hf : ConvexOn ℝ univ f) (h : HasLipschitzGrad L f g) :
    g (tikhonovMin f ε) + ε • tikhonovMin f ε = 0 :=
  (hasLipschitzGrad_tikhonovQuadObj h hε.le).grad_eq_zero_of_isMin (isMinOn_tikhonovMin hε hf h)

private lemma inner_tikhonovMin_sub_nonneg [CompleteSpace H] {L ε₁ ε₂ : ℝ} {f : H → ℝ} {g : H → H}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hf : ConvexOn ℝ univ f) (h : HasLipschitzGrad L f g) :
    0 ≤ ⟪(-(ε₂ • tikhonovMin f ε₂)) + ε₁ • tikhonovMin f ε₁,
      tikhonovMin f ε₂ - tikhonovMin f ε₁⟫_ℝ := by
  set x₁ : H := tikhonovMin f ε₁
  set x₂ : H := tikhonovMin f ε₂
  have h1 : f x₁ + ⟪g x₁, x₂ - x₁⟫_ℝ ≤ f x₂ := hf.add_inner_le_of_hasFDerivAt (h.hasFDerivAt x₁) x₂
  have h2 : f x₂ + ⟪g x₂, x₁ - x₂⟫_ℝ ≤ f x₁ := hf.add_inner_le_of_hasFDerivAt (h.hasFDerivAt x₂) x₁
  have hmono : 0 ≤ ⟪g x₂ - g x₁, x₂ - x₁⟫_ℝ := by
    have hin : ⟪g x₂ - g x₁, x₂ - x₁⟫_ℝ = -⟪g x₁, x₂ - x₁⟫_ℝ - ⟪g x₂, x₁ - x₂⟫_ℝ := by
      rw [inner_sub_left, show x₁ - x₂ = -(x₂ - x₁) by abel, inner_neg_right]
      ring
    linarith
  have hg1 : g x₁ = -(ε₁ • x₁) :=
    eq_neg_of_add_eq_zero_left (tikhonovGrad_tikhonovMin_eq_zero hε₁ hf h)
  have hg2 : g x₂ = -(ε₂ • x₂) :=
    eq_neg_of_add_eq_zero_left (tikhonovGrad_tikhonovMin_eq_zero hε₂ hf h)
  simpa only [hg1, hg2, sub_neg_eq_add] using hmono

/-- Monotonicity of Tikhonov-minimizer norms in the regularization parameter:
for `0 < ε₂ ≤ ε₁`, `‖tikhonovMin f ε₁‖ ≤ ‖tikhonovMin f ε₂‖`. -/
theorem norm_tikhonovMin_le_of_le [CompleteSpace H] {L ε₁ ε₂ : ℝ} {f : H → ℝ} {g : H → H}
    (hε₂ : 0 < ε₂) (hε₁₂ : ε₂ ≤ ε₁) (hf : ConvexOn ℝ univ f) (h : HasLipschitzGrad L f g) :
    ‖tikhonovMin f ε₁‖ ≤ ‖tikhonovMin f ε₂‖ := by
  rcases hε₁₂.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hε₁ : 0 < ε₁ := hε₂.trans hlt
    have hm1 : tikhonovQuadObj f ε₁ (tikhonovMin f ε₁) ≤ tikhonovQuadObj f ε₁ (tikhonovMin f ε₂) :=
      isMinOn_univ_iff.1 (isMinOn_tikhonovMin hε₁ hf h) (tikhonovMin f ε₂)
    have hm2 : tikhonovQuadObj f ε₂ (tikhonovMin f ε₂) ≤ tikhonovQuadObj f ε₂ (tikhonovMin f ε₁) :=
      isMinOn_univ_iff.1 (isMinOn_tikhonovMin hε₂ hf h) (tikhonovMin f ε₁)
    rw [tikhonovQuadObj_def, tikhonovQuadObj_def] at hm1 hm2
    have hdiff : 0 < (ε₁ - ε₂) / 2 := by linarith
    have hmul : (ε₁ - ε₂) / 2 * ‖tikhonovMin f ε₁‖ ^ 2 ≤
        (ε₁ - ε₂) / 2 * ‖tikhonovMin f ε₂‖ ^ 2 := by
      linarith
    have hsq : ‖tikhonovMin f ε₁‖ ^ 2 ≤ ‖tikhonovMin f ε₂‖ ^ 2 :=
      le_of_mul_le_mul_left hmul hdiff
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Left parameter-variation Lipschitz bound: for `0 < ε₂ ≤ ε₁`,
`‖tikhonovMin f ε₂ - tikhonovMin f ε₁‖ ≤ (ε₁ - ε₂) / ε₂ * ‖tikhonovMin f ε₁‖`. -/
theorem norm_tikhonovMin_sub_le_left [CompleteSpace H] {L ε₁ ε₂ : ℝ} {f : H → ℝ} {g : H → H}
    (hε₂ : 0 < ε₂) (hε₁₂ : ε₂ ≤ ε₁) (hf : ConvexOn ℝ univ f) (h : HasLipschitzGrad L f g) :
    ‖tikhonovMin f ε₂ - tikhonovMin f ε₁‖ ≤ (ε₁ - ε₂) / ε₂ * ‖tikhonovMin f ε₁‖ := by
  have hε₁ : 0 < ε₁ := hε₂.trans_le hε₁₂
  set x₁ : H := tikhonovMin f ε₁
  set x₂ : H := tikhonovMin f ε₂
  have hmono := inner_tikhonovMin_sub_nonneg hε₁ hε₂ hf h
  have hdecomp : -(ε₂ • x₂) + ε₁ • x₁ = (ε₁ - ε₂) • x₁ - ε₂ • (x₂ - x₁) := by
    rw [sub_smul, smul_sub]
    abel
  rw [hdecomp, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hmono
  have hcs : ε₂ * ‖x₂ - x₁‖ ^ 2 ≤ (ε₁ - ε₂) * (‖x₁‖ * ‖x₂ - x₁‖) := by
    have hle := mul_le_mul_of_nonneg_left (real_inner_le_norm x₁ (x₂ - x₁)) (sub_nonneg.2 hε₁₂)
    linarith
  by_cases h0 : ‖x₂ - x₁‖ = 0
  · rw [h0]
    have hnn1 : 0 ≤ (ε₁ - ε₂) / ε₂ := div_nonneg (sub_nonneg.2 hε₁₂) hε₂.le
    exact mul_nonneg hnn1 (norm_nonneg _)
  · have hpos : 0 < ‖x₂ - x₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : ε₂ * ‖x₂ - x₁‖ ≤ (ε₁ - ε₂) * ‖x₁‖ := by
      refine le_of_mul_le_mul_right ?_ hpos
      nlinarith
    exact (le_div_iff₀' hε₂).2 (by simpa [mul_comm, mul_assoc, div_mul_eq_mul_div] using hmul)
      |>.trans_eq (by ring)

/-- Right parameter-variation Lipschitz bound: for `0 < ε₂ ≤ ε₁`,
`‖tikhonovMin f ε₂ - tikhonovMin f ε₁‖ ≤ (ε₁ - ε₂) / ε₁ * ‖tikhonovMin f ε₂‖`. -/
theorem norm_tikhonovMin_sub_le_right [CompleteSpace H] {L ε₁ ε₂ : ℝ} {f : H → ℝ} {g : H → H}
    (hε₂ : 0 < ε₂) (hε₁₂ : ε₂ ≤ ε₁) (hf : ConvexOn ℝ univ f) (h : HasLipschitzGrad L f g) :
    ‖tikhonovMin f ε₂ - tikhonovMin f ε₁‖ ≤ (ε₁ - ε₂) / ε₁ * ‖tikhonovMin f ε₂‖ := by
  have hε₁ : 0 < ε₁ := hε₂.trans_le hε₁₂
  set x₁ : H := tikhonovMin f ε₁
  set x₂ : H := tikhonovMin f ε₂
  have hmono := inner_tikhonovMin_sub_nonneg hε₁ hε₂ hf h
  have hdecomp : -(ε₂ • x₂) + ε₁ • x₁ = (ε₁ - ε₂) • x₂ - ε₁ • (x₂ - x₁) := by
    rw [sub_smul, smul_sub]
    abel
  rw [hdecomp, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hmono
  have hcs : ε₁ * ‖x₂ - x₁‖ ^ 2 ≤ (ε₁ - ε₂) * (‖x₂‖ * ‖x₂ - x₁‖) := by
    have hle := mul_le_mul_of_nonneg_left (real_inner_le_norm x₂ (x₂ - x₁)) (sub_nonneg.2 hε₁₂)
    linarith
  by_cases h0 : ‖x₂ - x₁‖ = 0
  · rw [h0]
    have hnn1 : 0 ≤ (ε₁ - ε₂) / ε₁ := div_nonneg (sub_nonneg.2 hε₁₂) hε₁.le
    exact mul_nonneg hnn1 (norm_nonneg _)
  · have hpos : 0 < ‖x₂ - x₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : ε₁ * ‖x₂ - x₁‖ ≤ (ε₁ - ε₂) * ‖x₂‖ := by
      refine le_of_mul_le_mul_right ?_ hpos
      nlinarith
    exact (le_div_iff₀' hε₁).2 (by simpa [mul_comm, mul_assoc, div_mul_eq_mul_div] using hmul)
      |>.trans_eq (by ring)

/-- Combined minimum parameter-variation bound for Tikhonov minimizers (`0 < ε₂ ≤ ε₁`). -/
theorem norm_tikhonovMin_sub_le_min [CompleteSpace H] {L ε₁ ε₂ : ℝ} {f : H → ℝ} {g : H → H}
    (hε₂ : 0 < ε₂) (hε₁₂ : ε₂ ≤ ε₁) (hf : ConvexOn ℝ univ f) (h : HasLipschitzGrad L f g) :
    ‖tikhonovMin f ε₂ - tikhonovMin f ε₁‖ ≤
      min ((ε₁ - ε₂) / ε₂ * ‖tikhonovMin f ε₁‖) ((ε₁ - ε₂) / ε₁ * ‖tikhonovMin f ε₂‖) :=
  le_min (norm_tikhonovMin_sub_le_left hε₂ hε₁₂ hf h)
    (norm_tikhonovMin_sub_le_right hε₂ hε₁₂ hf h)

end TikhonovMinProps

/-! ### 4. Minimal-Norm Minimizer and Strong Tikhonov Convergence -/

section ArgminSet

/-- Global minimizer set `{x : H | IsMinOn f Set.univ x}` of a real-valued function `f`. -/
def argminSet {H : Type*} (f : H → ℝ) : Set H :=
  {x : H | IsMinOn f univ x}

/-- Definitional formula for `Optimization.argminSet`. -/
theorem argminSet_def {H : Type*} (f : H → ℝ) : argminSet f = {x : H | IsMinOn f univ x} := rfl

/-- Membership characterization for `Optimization.argminSet`. -/
@[simp, grind =]
theorem mem_argminSet {H : Type*} {f : H → ℝ} {x : H} : x ∈ argminSet f ↔ IsMinOn f univ x :=
  Iff.rfl

/-- If `f` is continuous, then `argminSet f` is closed. -/
theorem isClosed_argminSet {H : Type*} [TopologicalSpace H] {f : H → ℝ} (hcont : Continuous f) :
    IsClosed (argminSet f) := by
  have heq : argminSet f = ⋂ y : H, {x : H | f x ≤ f y} := by
    ext x
    simp [mem_argminSet, isMinOn_univ_iff]
  rw [heq]
  exact isClosed_iInter fun _ ↦ isClosed_le hcont continuous_const

/-- If `f` is convex on `Set.univ`, then `argminSet f` is convex. -/
theorem convex_argminSet {H : Type*} [AddCommMonoid H] [Module ℝ H] {f : H → ℝ}
    (hf : ConvexOn ℝ univ f) : Convex ℝ (argminSet f) := by
  intro x hx y hy a b ha hb hab
  rw [mem_argminSet, isMinOn_univ_iff] at hx hy ⊢
  intro z
  have hconv := hf.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hxz : a * f x ≤ a * f z := mul_le_mul_of_nonneg_left (hx z) ha
  have hyz : b * f y ≤ b * f z := mul_le_mul_of_nonneg_left (hy z) hb
  have hsum : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
  linarith

end ArgminSet

section MinNormAndConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Existence and uniqueness of the minimal-norm global minimizer of a continuous convex function
with nonempty minimizer set in a complete real inner product space. -/
theorem existsUnique_minNormMinimizer [CompleteSpace H] {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hcont : Continuous f) (hne : (argminSet f).Nonempty) :
    ∃! xStar : H, xStar ∈ argminSet f ∧ ∀ y ∈ argminSet f, ‖xStar‖ ≤ ‖y‖ := by
  have hclosed : IsClosed (argminSet f) := isClosed_argminSet hcont
  have hconv : Convex ℝ (argminSet f) := convex_argminSet hf
  obtain ⟨xStar, hxStar, hinf⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv (0 : H)
  have hle : ∀ y ∈ argminSet f, ‖xStar‖ ≤ ‖y‖ := fun y hy ↦ by
    have hbdd : BddBelow (range fun w : argminSet f ↦ ‖(0 : H) - (w : H)‖) :=
      ⟨0, forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
    have hci := ciInf_le hbdd (⟨y, hy⟩ : argminSet f)
    rw [← hinf] at hci
    simpa only [zero_sub, norm_neg] using hci
  refine ⟨xStar, ⟨hxStar, hle⟩, fun y ⟨hy, hy_le⟩ ↦ ?_⟩
  have hinf_x : ‖(0 : H) - xStar‖ = ⨅ w : argminSet f, ‖(0 : H) - (w : H)‖ := hinf
  have hinf_y : ‖(0 : H) - y‖ = ⨅ w : argminSet f, ‖(0 : H) - (w : H)‖ := by
    have hxy : ‖(0 : H) - y‖ = ‖(0 : H) - xStar‖ := by
      simpa only [zero_sub, norm_neg] using le_antisymm (hy_le xStar hxStar) (hle y hy)
    exact hxy.trans hinf_x
  have hproj_x := (norm_eq_iInf_iff_real_inner_le_zero hconv hxStar).1 hinf_x y hy
  have hproj_y := (norm_eq_iInf_iff_real_inner_le_zero hconv hy).1 hinf_y xStar hxStar
  have hx_le : ‖xStar‖ ^ 2 ≤ ⟪xStar, y⟫_ℝ := by
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hproj_x
    linarith
  have hy_le' : ‖y‖ ^ 2 ≤ ⟪xStar, y⟫_ℝ := by
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm] at hproj_y
    linarith
  have hdiff_sq : ‖y - xStar‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_comm]
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hdiff_sq (sq_nonneg _))))

end MinNormAndConvergence

section MinNormDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- Canonical minimal-norm global minimizer of `f` when one exists (and `0` otherwise). -/
def minNormMinimizer (f : H → ℝ) : H := by
  classical
  exact if h : ∃ x : H, x ∈ argminSet f ∧ ∀ y ∈ argminSet f, ‖x‖ ≤ ‖y‖ then h.choose else 0

/-- Unfolded `dite` definition of `Optimization.minNormMinimizer`. -/
theorem minNormMinimizer_def (f : H → ℝ) :
    minNormMinimizer f =
      @dite H (∃ x : H, x ∈ argminSet f ∧ ∀ y ∈ argminSet f, ‖x‖ ≤ ‖y‖)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

end MinNormDefs

section MinNormAndConvergenceProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- When `f` is convex, continuous, and attains its minimum on a complete inner product space,
`minNormMinimizer f` lies in `argminSet f`. -/
theorem minNormMinimizer_mem_argminSet [CompleteSpace H] {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hcont : Continuous f) (hne : (argminSet f).Nonempty) :
    minNormMinimizer f ∈ argminSet f := by
  classical
  have hex : ∃ x : H, x ∈ argminSet f ∧ ∀ y ∈ argminSet f, ‖x‖ ≤ ‖y‖ :=
    (existsUnique_minNormMinimizer hf hcont hne).exists
  have hval : minNormMinimizer f = hex.choose := by
    rw [minNormMinimizer_def]
    simp only [hex, ↓reduceDIte]
  rw [hval]
  exact hex.choose_spec.1

/-- `minNormMinimizer f` is a global minimizer of `f` when `f` is convex, continuous, and
attains its minimum on a complete inner product space. -/
theorem isMinOn_minNormMinimizer [CompleteSpace H] {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hcont : Continuous f) (hne : (argminSet f).Nonempty) :
    IsMinOn f univ (minNormMinimizer f) :=
  mem_argminSet.1 (minNormMinimizer_mem_argminSet hf hcont hne)

/-- `minNormMinimizer f` minimizes the norm over `argminSet f`. -/
theorem norm_minNormMinimizer_le [CompleteSpace H] {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hcont : Continuous f) (hne : (argminSet f).Nonempty) :
    ∀ y ∈ argminSet f, ‖minNormMinimizer f‖ ≤ ‖y‖ := by
  classical
  have hex : ∃ x : H, x ∈ argminSet f ∧ ∀ y ∈ argminSet f, ‖x‖ ≤ ‖y‖ :=
    (existsUnique_minNormMinimizer hf hcont hne).exists
  have hval : minNormMinimizer f = hex.choose := by
    rw [minNormMinimizer_def]
    simp only [hex, ↓reduceDIte]
  rw [hval]
  exact hex.choose_spec.2

/-- Uniqueness of `minNormMinimizer f`: any minimal-norm global minimizer of a continuous convex
function equals `minNormMinimizer f`. -/
theorem eq_minNormMinimizer_of_isMinOn [CompleteSpace H] {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hcont : Continuous f) {x : H} (hx : IsMinOn f univ x)
    (hnorm : ∀ y ∈ argminSet f, ‖x‖ ≤ ‖y‖) :
    x = minNormMinimizer f := by
  have hne : (argminSet f).Nonempty := ⟨x, mem_argminSet.2 hx⟩
  exact (existsUnique_minNormMinimizer hf hcont hne).unique ⟨mem_argminSet.2 hx, hnorm⟩
    ⟨minNormMinimizer_mem_argminSet hf hcont hne, norm_minNormMinimizer_le hf hcont hne⟩

/-- Variational projection inequality characterizing `minNormMinimizer f`:
`‖minNormMinimizer f‖ ^ 2 ≤ ⟪minNormMinimizer f, y⟫_ℝ` for all `y ∈ argminSet f`. -/
theorem inner_minNormMinimizer_le_norm_sq [CompleteSpace H] {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hcont : Continuous f) (hne : (argminSet f).Nonempty) :
    ∀ y ∈ argminSet f, ‖minNormMinimizer f‖ ^ 2 ≤ ⟪minNormMinimizer f, y⟫_ℝ := by
  intro y hy
  set xStar : H := minNormMinimizer f
  have hxStar : xStar ∈ argminSet f := minNormMinimizer_mem_argminSet hf hcont hne
  have hle : ∀ w ∈ argminSet f, ‖xStar‖ ≤ ‖w‖ := norm_minNormMinimizer_le hf hcont hne
  have hinf : ‖(0 : H) - xStar‖ = ⨅ w : argminSet f, ‖(0 : H) - (w : H)‖ := by
    have hbdd : BddBelow (range fun w : argminSet f ↦ ‖(0 : H) - (w : H)‖) :=
      ⟨0, forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
    have h1 : ⨅ w : argminSet f, ‖(0 : H) - (w : H)‖ ≤ ‖(0 : H) - xStar‖ :=
      ciInf_le hbdd ⟨xStar, hxStar⟩
    have : Nonempty (argminSet f) := hne.to_subtype
    have h2 : ‖(0 : H) - xStar‖ ≤ ⨅ w : argminSet f, ‖(0 : H) - (w : H)‖ :=
      le_ciInf fun w ↦ by simpa only [zero_sub, norm_neg] using hle w.1 w.2
    exact le_antisymm h2 h1
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero (convex_argminSet hf) hxStar).1 hinf y hy
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hproj
  linarith

/-- For `0 < ε`, the Tikhonov minimizer norm is bounded by the norm of any global minimizer of
`f`: `‖tikhonovMin f ε‖ ≤ ‖y‖` for all `y ∈ argminSet f`. -/
theorem norm_tikhonovMin_le_of_mem_argminSet [CompleteSpace H] {L ε : ℝ} {f : H → ℝ} {g : H → H}
    (hε : 0 < ε) (hf : ConvexOn ℝ univ f) (h : HasLipschitzGrad L f g)
    {y : H} (hy : y ∈ argminSet f) :
    ‖tikhonovMin f ε‖ ≤ ‖y‖ := by
  have hmin_tik : tikhonovQuadObj f ε (tikhonovMin f ε) ≤ tikhonovQuadObj f ε y :=
    isMinOn_tikhonovMin hε hf h (mem_univ y)
  have hmin_f : f y ≤ f (tikhonovMin f ε) := (mem_argminSet.1 hy) (mem_univ _)
  rw [tikhonovQuadObj_def, tikhonovQuadObj_def] at hmin_tik
  have hmul : ε / 2 * ‖tikhonovMin f ε‖ ^ 2 ≤ ε / 2 * ‖y‖ ^ 2 := by linarith
  have hsq : ‖tikhonovMin f ε‖ ^ 2 ≤ ‖y‖ ^ 2 := le_of_mul_le_mul_left hmul (by positivity)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- For `0 < ε`, `‖tikhonovMin f ε‖ ≤ ‖minNormMinimizer f‖`. -/
theorem norm_tikhonovMin_le_minNormMinimizer [CompleteSpace H] {L ε : ℝ} {f : H → ℝ} {g : H → H}
    (hε : 0 < ε) (hf : ConvexOn ℝ univ f) (h : HasLipschitzGrad L f g)
    (hne : (argminSet f).Nonempty) :
    ‖tikhonovMin f ε‖ ≤ ‖minNormMinimizer f‖ :=
  norm_tikhonovMin_le_of_mem_argminSet hε hf h
    (minNormMinimizer_mem_argminSet hf h.continuous hne)

/-- **Strong Tikhonov convergence in Hilbert spaces:** if `f` is convex and `L`-smooth with
nonempty minimizer set `argminSet f`, and `ε : ℕ → ℝ` is eventually positive with `ε k → 0`, then
`tikhonovMin f (ε k) → minNormMinimizer f` strongly in `H`. -/
theorem tendsto_tikhonovMin_minNormMinimizer [CompleteSpace H] {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (h : HasLipschitzGrad L f g) (hne : (argminSet f).Nonempty)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ k in atTop, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ tikhonovMin f (ε k)) atTop (𝓝 (minNormMinimizer f)) := by
  let u : ℕ → H := fun k ↦ tikhonovMin f (ε k)
  let xStar : H := minNormMinimizer f
  obtain ⟨K, hK⟩ := eventually_atTop.1 hε_pos
  have hu_le_xStar : ∀ k, K ≤ k → ‖u k‖ ≤ ‖xStar‖ := fun k hk ↦
    norm_tikhonovMin_le_minNormMinimizer (hK k hk) hf h hne
  have hu_bdd : Bornology.IsBounded (range u) := by
    let R : ℝ := ‖xStar‖ + ∑ k ∈ Finset.range K, ‖u k‖
    refine (Metric.isBounded_closedBall (x := (0 : H)) (r := R)).subset ?_
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hk : K ≤ k
    · have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K, ‖u j‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      exact (hu_le_xStar k hk).trans (le_add_of_nonneg_right hsum_nn)
    · have hk_lt : k < K := lt_of_not_ge hk
      have hsingle : ‖u k‖ ≤ ∑ j ∈ Finset.range K, ‖u j‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (u j)) (Finset.mem_range.2 hk_lt)
      exact hsingle.trans (le_add_of_nonneg_left (norm_nonneg xStar))
  have hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine _root_.tendsto_toWeakSpace_of_isBounded_of_subseq_eq hu_bdd fun φ hφ z hz_weak ↦ ?_
    have hφ_pos : ∀ᶠ k in atTop, 0 < ε (φ k) := hφ.tendsto_atTop.eventually hε_pos
    have hφ_lim : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 0) := hε_lim.comp hφ.tendsto_atTop
    have hz_min : z ∈ argminSet f := by
      rw [mem_argminSet, isMinOn_univ_iff]
      intro y
      have hev : ∀ᶠ k in atTop,
          f z + ⟪g z, u (φ k)⟫_ℝ - ⟪g z, z⟫_ℝ ≤ f y + ε (φ k) / 2 * ‖y‖ ^ 2 := by
        filter_upwards [hφ_pos] with k hk
        have htan := hf.add_inner_le_of_hasFDerivAt (h.hasFDerivAt z) (u (φ k))
        have hsub := sub_le_tikhonovQuadObj_sub_add_half hk.le
          (isMinOn_tikhonovMin hk hf h) (u (φ k)) y
        rw [sub_self, zero_add] at hsub
        rw [inner_sub_right] at htan
        linarith
      have hinner : Tendsto (fun k ↦ ⟪g z, u (φ k)⟫_ℝ) atTop (𝓝 ⟪g z, z⟫_ℝ) :=
        (_root_.tendsto_toWeakSpace_iff_forall_inner_tendsto.1 hz_weak) (g z)
      have hlhs : Tendsto (fun k ↦ f z + ⟪g z, u (φ k)⟫_ℝ - ⟪g z, z⟫_ℝ) atTop (𝓝 (f z)) := by
        have hlim := ((tendsto_const_nhds (x := f z)).add hinner).sub
          (tendsto_const_nhds (x := ⟪g z, z⟫_ℝ))
        simpa only [add_sub_cancel_right] using hlim
      have hrhs : Tendsto (fun k ↦ f y + ε (φ k) / 2 * ‖y‖ ^ 2) atTop (𝓝 (f y)) := by
        have hlim := (tendsto_const_nhds (x := f y)).add
          ((hφ_lim.div_const 2).mul (tendsto_const_nhds (x := ‖y‖ ^ 2)))
        simpa only [zero_div, zero_mul, add_zero] using hlim
      exact le_of_tendsto_of_tendsto hlhs hrhs hev
    have hz_norm : ‖z‖ ≤ ‖xStar‖ := by
      have hev_in : ∀ᶠ k in atTop, ⟪z, u (φ k)⟫_ℝ ≤ ‖z‖ * ‖xStar‖ := by
        filter_upwards [hφ_pos] with k hk
        have hnb := norm_tikhonovMin_le_minNormMinimizer hk hf h hne
        exact (real_inner_le_norm z (u (φ k))).trans
          (mul_le_mul_of_nonneg_left hnb (norm_nonneg z))
      have hinner_z : Tendsto (fun k ↦ ⟪z, u (φ k)⟫_ℝ) atTop (𝓝 ⟪z, z⟫_ℝ) :=
        (_root_.tendsto_toWeakSpace_iff_forall_inner_tendsto.1 hz_weak) z
      have hsq : ‖z‖ ^ 2 ≤ ‖z‖ * ‖xStar‖ := by
        rw [← real_inner_self_eq_norm_sq z]
        exact le_of_tendsto hinner_z hev_in
      rcases (norm_nonneg z).eq_or_lt with hz0 | hzpos
      · rw [← hz0]; exact norm_nonneg _
      · exact le_of_mul_le_mul_left (by simpa [sq] using hsq) hzpos
    have hz_minNorm : ∀ y ∈ argminSet f, ‖z‖ ≤ ‖y‖ := fun y hy ↦
      hz_norm.trans (norm_minNormMinimizer_le hf h.continuous hne y hy)
    exact eq_minNormMinimizer_of_isMinOn hf h.continuous hz_min hz_minNorm
  have hinner_xStar : Tendsto (fun k ↦ ⟪xStar, u k⟫_ℝ) atTop (𝓝 ⟪xStar, xStar⟫_ℝ) :=
    (_root_.tendsto_toWeakSpace_iff_forall_inner_tendsto.1 hu_weak) xStar
  have hdiff_sq_ub : ∀ᶠ k in atTop, ‖u k - xStar‖ ^ 2 ≤ 2 * ‖xStar‖ ^ 2 - 2 * ⟪xStar, u k⟫_ℝ := by
    filter_upwards [eventually_ge_atTop K] with k hk
    have hnb := hu_le_xStar k hk
    have hsq_le : ‖u k‖ ^ 2 ≤ ‖xStar‖ ^ 2 := by
      have hnn := norm_nonneg (u k)
      nlinarith
    rw [norm_sub_sq_real, real_inner_comm (u k) xStar]
    linarith
  have hrhs_zero : Tendsto (fun k ↦ 2 * ‖xStar‖ ^ 2 - 2 * ⟪xStar, u k⟫_ℝ) atTop (𝓝 0) := by
    have hlim := (tendsto_const_nhds (x := 2 * ‖xStar‖ ^ 2)).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hinner_xStar)
    rw [real_inner_self_eq_norm_sq] at hlim
    simpa only [sub_self] using hlim
  have hsq_zero : Tendsto (fun k ↦ ‖u k - xStar‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_zero
      (Eventually.of_forall fun k ↦ sq_nonneg _) hdiff_sq_ub
  have hnorm_zero : Tendsto (fun k ↦ ‖u k - xStar‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq_zero
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm_zero

/-- Continuous-parameter strong Tikhonov convergence along `𝓝[>] 0`:
`Tendsto (tikhonovMin f) (𝓝[>] 0) (𝓝 (minNormMinimizer f))`. -/
theorem tendsto_tikhonovMin_minNormMinimizer_nhdsWithin [CompleteSpace H] {L : ℝ} {f : H → ℝ}
    {g : H → H} (hf : ConvexOn ℝ univ f) (h : HasLipschitzGrad L f g)
    (hne : (argminSet f).Nonempty) :
    Tendsto (tikhonovMin f) (𝓝[>] 0) (𝓝 (minNormMinimizer f)) := by
  refine tendsto_of_seq_tendsto fun ε hε ↦ ?_
  rw [tendsto_nhdsWithin_iff] at hε
  exact tendsto_tikhonovMin_minNormMinimizer hf h hne hε.2 hε.1

end MinNormAndConvergenceProps

/-! ### 5. Concrete Nontrivial Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma convexOn_rankOneQuad_fin2 :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 + x 1 - 2) ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have hlin : a * x 0 + b * y 0 + (a * x 1 + b * y 1) - 2 =
      a * (x 0 + x 1 - 2) + b * (y 0 + y 1 - 2) := by
    calc
      a * x 0 + b * y 0 + (a * x 1 + b * y 1) - 2
        = a * (x 0 + x 1) + b * (y 0 + y 1) - 2 * (a + b) := by rw [hab]; ring
      _ = a * (x 0 + x 1 - 2) + b * (y 0 + y 1 - 2) := by ring
  rw [hlin]
  have hsq : 0 ≤ a * b * ((x 0 + x 1 - 2) - (y 0 + y 1 - 2)) ^ 2 := by positivity
  have hident : a * ((x 0 + x 1 - 2) ^ 2 / 2) + b * ((y 0 + y 1 - 2) ^ 2 / 2) -
      (a * (x 0 + x 1 - 2) + b * (y 0 + y 1 - 2)) ^ 2 / 2 =
      a * b * ((x 0 + x 1 - 2) - (y 0 + y 1 - 2)) ^ 2 / 2 := by
    calc
      a * ((x 0 + x 1 - 2) ^ 2 / 2) + b * ((y 0 + y 1 - 2) ^ 2 / 2) -
          (a * (x 0 + x 1 - 2) + b * (y 0 + y 1 - 2)) ^ 2 / 2
        = (a * (a + b) * (x 0 + x 1 - 2) ^ 2 + b * (a + b) * (y 0 + y 1 - 2) ^ 2 -
            (a * (x 0 + x 1 - 2) + b * (y 0 + y 1 - 2)) ^ 2) / 2 := by
          rw [hab]; ring
      _ = a * b * ((x 0 + x 1 - 2) - (y 0 + y 1 - 2)) ^ 2 / 2 := by ring
  linarith

private lemma hasLipschitzGrad_rankOneQuad_fin2 :
    let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    HasLipschitzGrad 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 + x 1 - 2) ^ 2 / 2)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 + x 1 - 2) • e) := by
  dsimp only
  set e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have he_inner : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪e, x⟫_ℝ = x 0 + x 1 := fun x ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have he0 : e 0 = (1 : ℝ) := rfl
    have he1 : e 1 = (1 : ℝ) := rfl
    rw [he0, he1]
    simp [mul_one]
  have he_norm_sq : ‖e‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, he_inner]
    have he0 : e 0 = (1 : ℝ) := rfl
    have he1 : e 1 = (1 : ℝ) := rfl
    rw [he0, he1]
    norm_num
  have he_norm : ‖e‖ = Real.sqrt 2 := by
    rw [← he_norm_sq, Real.sqrt_sq (norm_nonneg e)]
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪e, z⟫_ℝ - 2) (innerSL ℝ e) x := by
      simpa using ((innerSL ℝ e).hasFDerivAt).sub_const (2 : ℝ)
    have hmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 + z 1 - 2) ^ 2 / 2)
        (((1 : ℝ) / 2) • ((⟪e, x⟫_ℝ - 2) • innerSL ℝ e + (⟪e, x⟫_ℝ - 2) • innerSL ℝ e)) x := by
      refine ((hlin.mul hlin).const_mul ((1 : ℝ) / 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ ?_)
      simp only [Pi.mul_apply, he_inner]
      ring
    refine hmul.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, add_apply, innerSL_apply_apply, real_inner_smul_left,
      he_inner]
    ring
  · have hdiff : (x 0 + x 1 - 2) • e - (y 0 + y 1 - 2) • e = ⟪e, x - y⟫_ℝ • e := by
      rw [← sub_smul, he_inner]
      congr 1
      simp only [PiLp.sub_apply]
      ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, he_norm]
    calc
      |⟪e, x - y⟫_ℝ| * Real.sqrt 2 ≤ (‖e‖ * ‖x - y‖) * Real.sqrt 2 := by
        gcongr
        exact abs_real_inner_le_norm e (x - y)
      _ = (Real.sqrt 2 * Real.sqrt 2) * ‖x - y‖ := by rw [he_norm]; ring
      _ = 2 * ‖x - y‖ := by rw [Real.mul_self_sqrt (by norm_num)]

/-- **Concrete nontrivial witness on `EuclideanSpace ℝ (Fin 2)`:**
for `f x = (x 0 + x 1 - 2) ^ 2 / 2` with gradient `g x = (x 0 + x 1 - 2) • (1, 1)`:
`f` is convex with `2`-Lipschitz gradient, `argminSet f` contains distinct points `(2, 0)` and
`(0, 2)` and excludes `(0, 0)`, `minNormMinimizer f = (1, 1) ≠ 0`, `tikhonovMin f ε` has the
explicit closed form `(2 / (2 + ε)) • (1, 1)` for all `0 < ε`, and
`tikhonovMin f (1 / (k + 1)) → (1, 1)` strongly as `k → ∞`. -/
theorem rankOneQuad_fin2_tikhonov_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0 + x 1 - 2) ^ 2 / 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (x 0 + x 1 - 2) • WithLp.toLp 2 ![1, 1]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    ConvexOn ℝ univ f ∧
      HasLipschitzGrad 2 f g ∧
      (WithLp.toLp 2 ![2, 0] ∈ argminSet f ∧ WithLp.toLp 2 ![0, 2] ∈ argminSet f ∧
        (WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![0, 2]) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ argminSet f ∧
      minNormMinimizer f = xStar ∧ xStar ≠ 0 ∧
      (∀ ε : ℝ, 0 < ε → tikhonovMin f ε = (2 / (2 + ε)) • xStar) ∧
      Tendsto (fun k : ℕ ↦ tikhonovMin f (1 / ((k : ℝ) + 1))) atTop (𝓝 xStar) := by
  dsimp only
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0 + x 1 - 2) ^ 2 / 2
  set xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ (x 0 + x 1 - 2) • xStar
  have hx0 : xStar 0 = (1 : ℝ) := rfl
  have hx1 : xStar 1 = (1 : ℝ) := rfl
  have hconv : ConvexOn ℝ univ f := convexOn_rankOneQuad_fin2
  have hsmooth : HasLipschitzGrad 2 f g := hasLipschitzGrad_rankOneQuad_fin2
  have hmem_of_sum : ∀ z : EuclideanSpace ℝ (Fin 2), z 0 + z 1 = 2 → z ∈ argminSet f := by
    intro z hz
    rw [mem_argminSet, isMinOn_univ_iff]
    intro y
    dsimp only [f]
    rw [hz, sub_self, zero_pow two_ne_zero, zero_div]
    positivity
  have hp20 : WithLp.toLp 2 ![2, 0] ∈ argminSet f := hmem_of_sum _ (by norm_num)
  have hp02 : WithLp.toLp 2 ![0, 2] ∈ argminSet f := hmem_of_sum _ (by norm_num)
  have hne_pts : (WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![0, 2] := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    have hv0 : (WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2)) 0 = (2 : ℝ) := rfl
    have hw0 : (WithLp.toLp 2 ![0, 2] : EuclideanSpace ℝ (Fin 2)) 0 = (0 : ℝ) := rfl
    rw [hv0, hw0] at h0
    norm_num at h0
  have h0_not_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∉ argminSet f := by
    intro h0
    have hle := isMinOn_univ_iff.1 (mem_argminSet.1 h0) xStar
    have hz0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have hz1 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    dsimp only [f] at hle
    rw [hx0, hx1, hz0, hz1] at hle
    norm_num at hle
  have hxStar_mem : xStar ∈ argminSet f := hmem_of_sum xStar (by rw [hx0, hx1]; norm_num)
  have hxStar_minNorm : ∀ y ∈ argminSet f, ‖xStar‖ ≤ ‖y‖ := by
    intro y hy
    have hy_sum : y 0 + y 1 = 2 := by
      have hle := isMinOn_univ_iff.1 (mem_argminSet.1 hy) xStar
      dsimp only [f] at hle
      rw [hx0, hx1] at hle
      have hsq : (y 0 + y 1 - 2) ^ 2 ≤ 0 := by linarith
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))
    have hnorm_x : ‖xStar‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two, hx0, hx1]
      simp only [RCLike.inner_apply, conj_trivial]
      norm_num
    have hnorm_y : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have hsq_le : ‖xStar‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have hid : 2 * (y 0 ^ 2 + y 1 ^ 2) - (y 0 + y 1) ^ 2 = (y 0 - y 1) ^ 2 := by ring
      have hnn : 0 ≤ (y 0 - y 1) ^ 2 := sq_nonneg _
      rw [hnorm_x, hnorm_y]
      rw [hy_sum] at hid
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq_le
  have hminNorm_eq : minNormMinimizer f = xStar :=
    (eq_minNormMinimizer_of_isMinOn hconv hsmooth.continuous (mem_argminSet.1 hxStar_mem)
      hxStar_minNorm).symm
  have hxStar_ne : xStar ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    have hz0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    rw [hx0, hz0] at h00
    norm_num at h00
  have hclosed_form : ∀ ε : ℝ, 0 < ε → tikhonovMin f ε = (2 / (2 + ε)) • xStar := by
    intro ε hε
    set xε : EuclideanSpace ℝ (Fin 2) := (2 / (2 + ε)) • xStar
    have hgrad0 : tikhonovGrad g ε xε = 0 := by
      have hcoord : xε 0 + xε 1 - 2 = -(2 * ε) / (2 + ε) := by
        dsimp only [xε]
        simp only [PiLp.smul_apply, smul_eq_mul, hx0, hx1, mul_one]
        have h2ε : 2 + ε ≠ 0 := by linarith
        field_simp
        ring
      rw [tikhonovGrad_def]
      dsimp only [g]
      rw [hcoord, smul_smul, ← add_smul]
      have hcoeff : -(2 * ε) / (2 + ε) + ε * (2 / (2 + ε)) = 0 := by
        have h2ε : 2 + ε ≠ 0 := by linarith
        field_simp
        ring
      rw [hcoeff, zero_smul]
    have hxε_min : IsMinOn (tikhonovQuadObj f ε) univ xε := by
      rw [isMinOn_univ_iff]
      intro y
      have hq := tikhonovQuadObj_sub_ge_inner_add_half (ε := ε) hconv hsmooth xε y
      rw [hgrad0, inner_zero_left, zero_add] at hq
      have hnn : 0 ≤ ε / 2 * ‖xε - y‖ ^ 2 := by positivity
      linarith
    exact (eq_tikhonovMin_of_isMinOn hε hconv hsmooth hxε_min).symm
  have htend : Tendsto (fun k : ℕ ↦ tikhonovMin f (1 / ((k : ℝ) + 1))) atTop (𝓝 xStar) := by
    have hpos : ∀ᶠ k : ℕ in atTop, 0 < (1 : ℝ) / ((k : ℝ) + 1) :=
      Eventually.of_forall fun k ↦ Nat.one_div_pos_of_nat
    have hlim := tendsto_tikhonovMin_minNormMinimizer hconv hsmooth ⟨xStar, hxStar_mem⟩
      hpos tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [hminNorm_eq] using hlim
  exact ⟨hconv, hsmooth, ⟨hp20, hp02, hne_pts⟩, h0_not_mem, hminNorm_eq, hxStar_ne,
    hclosed_form, htend⟩

end Witnesses

end Optimization

end
