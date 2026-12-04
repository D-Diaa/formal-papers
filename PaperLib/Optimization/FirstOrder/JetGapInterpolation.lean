/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.Module

/-!
# Smooth Strongly and Weakly Convex 1-Jet Gap Interpolation

Coordinate-free Taylor–Hendrickx–Glineur `1`-jet gap interpolation theory on arbitrary real inner
product spaces (without completeness or finite-dimensionality assumptions), proved under standard
Lean axioms: pairwise interpolation gap functionals on `1`-jets `E × ℝ × E`
(`Optimization.smoothConvexGap`, `Optimization.smoothStrongConvexGap`), exact quadratic
shift-and-scale equivalence (`μ < L`, allowing `μ < 0` weak convexity), gradient cocoercivity,
Lipschitzness, single-valuedness, finite pointwise extension via `Convexity.StdSimplex`, global
function-class characterizations, and `[Nontrivial E]` separation and parameter-sharpness
witnesses.

## Main declarations

* `Optimization.smoothConvexGap`, `Optimization.smoothConvexGap_def`,
  `Optimization.smoothConvexGap_self`, `Optimization.smoothStrongConvexGap`,
  `Optimization.smoothStrongConvexGap_def`, `Optimization.smoothStrongConvexGap_self`,
  `Optimization.smoothStrongConvexGap_zero_one`.
* `Optimization.rescaleSmoothStrongJet`, `Optimization.rescaleSmoothStrongJet_def`,
  `Optimization.unscaleSmoothStrongJet`, `Optimization.unscaleSmoothStrongJet_def`,
  `Optimization.unscaleSmoothStrongJet_rescaleSmoothStrongJet`,
  `Optimization.rescaleSmoothStrongJet_unscaleSmoothStrongJet`,
  `Optimization.smoothStrongConvexGap_eq_mul_smoothConvexGap`,
  `Optimization.smoothStrongConvexGap_nonneg_iff`.
* `Optimization.norm_sub_sq_le_inner_of_smoothConvexGap_nonneg`,
  `Optimization.norm_sub_le_of_smoothConvexGap_nonneg`,
  `Optimization.eq_of_smoothConvexGap_nonneg_of_fst_eq`,
  `Optimization.norm_sub_smul_le_of_smoothStrongConvexGap_nonneg`,
  `Optimization.norm_sub_le_of_smoothStrongConvexGap_nonneg`,
  `Optimization.eq_of_smoothStrongConvexGap_nonneg_of_fst_eq`.
* `Optimization.exists_extension_smoothConvexGap`,
  `Optimization.exists_extension_smoothStrongConvexGap`,
  `Optimization.smoothStrongConvexGap_quadratic_lower_bound`,
  `Optimization.forall_smoothConvexGap_nonneg_iff`,
  `Optimization.forall_smoothStrongConvexGap_nonneg_iff`,
  `Optimization.forall_smoothStrongConvexGap_nonneg_iff_hasLipschitzGrad`.
* `Optimization.smoothStrongConvexGap_half_mul_norm_sq`,
  `Optimization.exists_nontrivial_smoothConvexGap_interpolation_separation`,
  `Optimization.exists_nontrivial_smoothStrongConvexGap_witnesses`.
-/

public section

noncomputable section

open Filter Set
open scoped RealInnerProductSpace

namespace Optimization

/-! ### Constraint gap functions -/

section GapDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pairwise `1`-smooth convex interpolation gap from `b` to `a`:
`a.2.1 - b.2.1 - ⟪b.2.2, a.1 - b.1⟫ - (1 / 2) * ‖a.2.2 - b.2.2‖ ^ 2`. -/
def smoothConvexGap (a b : E × ℝ × E) : ℝ :=
  a.2.1 - b.2.1 - ⟪b.2.2, a.1 - b.1⟫ - (1 / 2) * ‖a.2.2 - b.2.2‖ ^ 2

/-- Defining formula for `Optimization.smoothConvexGap`. -/
theorem smoothConvexGap_def (a b : E × ℝ × E) :
    smoothConvexGap a b = a.2.1 - b.2.1 - ⟪b.2.2, a.1 - b.1⟫ - (1 / 2) * ‖a.2.2 - b.2.2‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem smoothConvexGap_self (a : E × ℝ × E) : smoothConvexGap a a = 0 := by
  simp [smoothConvexGap_def]

/-- Pairwise `(μ, L)`-smooth strongly convex interpolation gap from `b` to `a`:
`a.2.1 - b.2.1 - ⟪L • b.2.2 - μ • a.2.2, a.1 - b.1⟫ / (L - μ)` minus
`‖a.2.2 - b.2.2‖ ^ 2 / (2 * (L - μ))` and `(μ * L * ‖a.1 - b.1‖ ^ 2) / (2 * (L - μ))`. -/
def smoothStrongConvexGap (μ L : ℝ) (a b : E × ℝ × E) : ℝ :=
  a.2.1 - b.2.1 - ⟪L • b.2.2 - μ • a.2.2, a.1 - b.1⟫ / (L - μ) -
    ‖a.2.2 - b.2.2‖ ^ 2 / (2 * (L - μ)) - (μ * L * ‖a.1 - b.1‖ ^ 2) / (2 * (L - μ))

/-- Defining formula for `Optimization.smoothStrongConvexGap`. -/
theorem smoothStrongConvexGap_def (μ L : ℝ) (a b : E × ℝ × E) :
    smoothStrongConvexGap μ L a b =
      a.2.1 - b.2.1 - ⟪L • b.2.2 - μ • a.2.2, a.1 - b.1⟫ / (L - μ) -
        ‖a.2.2 - b.2.2‖ ^ 2 / (2 * (L - μ)) - (μ * L * ‖a.1 - b.1‖ ^ 2) / (2 * (L - μ)) := by
  rfl

@[simp, grind =]
theorem smoothStrongConvexGap_self (μ L : ℝ) (a : E × ℝ × E) :
    smoothStrongConvexGap μ L a a = 0 := by
  simp [smoothStrongConvexGap_def]

/-- At `μ = 0` and `L = 1`, `smoothStrongConvexGap` coincides with `smoothConvexGap`. -/
theorem smoothStrongConvexGap_zero_one (a b : E × ℝ × E) :
    smoothStrongConvexGap 0 1 a b = smoothConvexGap a b := by
  simp [smoothStrongConvexGap_def, smoothConvexGap_def]; ring

end GapDefinitions

/-! ### Quadratic shift-and-scale reduction -/

section Rescaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic shift-and-scale transformation reducing `(μ, L)`-smooth strongly convex `1`-jets
to `(0, 1)`-smooth convex `1`-jets. -/
@[expose]
def rescaleSmoothStrongJet (μ L : ℝ) (a : E × ℝ × E) : E × ℝ × E :=
  (a.1, (a.2.1 - (μ / 2) * ‖a.1‖ ^ 2) / (L - μ), (1 / (L - μ)) • (a.2.2 - μ • a.1))

/-- Defining formula for `Optimization.rescaleSmoothStrongJet`. -/
theorem rescaleSmoothStrongJet_def (μ L : ℝ) (a : E × ℝ × E) :
    rescaleSmoothStrongJet μ L a =
      (a.1, (a.2.1 - (μ / 2) * ‖a.1‖ ^ 2) / (L - μ), (1 / (L - μ)) • (a.2.2 - μ • a.1)) := rfl

/-- Inverse quadratic shift-and-scale transformation recovering `(μ, L)`-smooth strongly convex
`1`-jets from `(0, 1)`-smooth convex `1`-jets. -/
@[expose]
def unscaleSmoothStrongJet (μ L : ℝ) (a : E × ℝ × E) : E × ℝ × E :=
  (a.1, (L - μ) * a.2.1 + (μ / 2) * ‖a.1‖ ^ 2, (L - μ) • a.2.2 + μ • a.1)

/-- Defining formula for `Optimization.unscaleSmoothStrongJet`. -/
theorem unscaleSmoothStrongJet_def (μ L : ℝ) (a : E × ℝ × E) :
    unscaleSmoothStrongJet μ L a =
      (a.1, (L - μ) * a.2.1 + (μ / 2) * ‖a.1‖ ^ 2, (L - μ) • a.2.2 + μ • a.1) := rfl

@[simp]
theorem unscaleSmoothStrongJet_rescaleSmoothStrongJet {μ L : ℝ} (h : L - μ ≠ 0)
    (a : E × ℝ × E) :
    unscaleSmoothStrongJet μ L (rescaleSmoothStrongJet μ L a) = a := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp [unscaleSmoothStrongJet_def, rescaleSmoothStrongJet_def, mul_div_cancel₀ _ h]
  · simp only [unscaleSmoothStrongJet_def, rescaleSmoothStrongJet_def, smul_smul, one_div]
    rw [mul_inv_cancel₀ h, one_smul, sub_add_cancel]

@[simp]
theorem rescaleSmoothStrongJet_unscaleSmoothStrongJet {μ L : ℝ} (h : L - μ ≠ 0)
    (a : E × ℝ × E) :
    rescaleSmoothStrongJet μ L (unscaleSmoothStrongJet μ L a) = a := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp [rescaleSmoothStrongJet_def, unscaleSmoothStrongJet_def, mul_div_cancel_left₀ _ h]
  · simp only [rescaleSmoothStrongJet_def, unscaleSmoothStrongJet_def, add_sub_cancel_right,
      smul_smul, one_div]
    rw [inv_mul_cancel₀ h, one_smul]

private lemma norm_sq_sub_norm_sq_eq (x y : E) :
    ‖x‖ ^ 2 - ‖y‖ ^ 2 = 2 * ⟪y, x - y⟫ + ‖x - y‖ ^ 2 := by
  have hexp : ‖x‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, x - y⟫ + ‖x - y‖ ^ 2 := by
    simpa only [add_sub_cancel] using norm_add_sq_real y (x - y)
  linarith

/-- Exact shift-and-scale identity expressing `smoothStrongConvexGap μ L` (`μ < L`) as
`(L - μ)` times `smoothConvexGap` on the rescaled `1`-jets. -/
theorem smoothStrongConvexGap_eq_mul_smoothConvexGap {μ L : ℝ} (h : μ < L)
    (a b : E × ℝ × E) :
    smoothStrongConvexGap μ L a b =
      (L - μ) * smoothConvexGap (rescaleSmoothStrongJet μ L a) (rescaleSmoothStrongJet μ L b) := by
  have hs : L - μ ≠ 0 := (sub_pos.2 h).ne'
  rw [smoothStrongConvexGap_def, smoothConvexGap_def, rescaleSmoothStrongJet_def,
    rescaleSmoothStrongJet_def]
  have hgnorm :
      ‖(1 / (L - μ)) • (a.2.2 - μ • a.1) - (1 / (L - μ)) • (b.2.2 - μ • b.1)‖ ^ 2 =
        (1 / (L - μ)) ^ 2 * (‖a.2.2 - b.2.2‖ ^ 2 -
          2 * μ * (⟪a.2.2, a.1 - b.1⟫ - ⟪b.2.2, a.1 - b.1⟫) + μ ^ 2 * ‖a.1 - b.1‖ ^ 2) := by
    rw [show (1 / (L - μ)) • (a.2.2 - μ • a.1) - (1 / (L - μ)) • (b.2.2 - μ • b.1) =
        (1 / (L - μ)) • ((a.2.2 - b.2.2) - μ • (a.1 - b.1)) by module,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_smul_right, inner_sub_left]
    ring
  dsimp only
  rw [hgnorm, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    show (a.2.1 - μ / 2 * ‖a.1‖ ^ 2) / (L - μ) - (b.2.1 - μ / 2 * ‖b.1‖ ^ 2) / (L - μ) =
      (a.2.1 - b.2.1 - μ / 2 * (‖a.1‖ ^ 2 - ‖b.1‖ ^ 2)) / (L - μ) by ring,
    norm_sq_sub_norm_sq_eq a.1 b.1]
  field_simp; ring

@[simp]
theorem smoothStrongConvexGap_nonneg_iff {μ L : ℝ} (h : μ < L) (a b : E × ℝ × E) :
    0 ≤ smoothStrongConvexGap μ L a b ↔
      0 ≤ smoothConvexGap (rescaleSmoothStrongJet μ L a) (rescaleSmoothStrongJet μ L b) := by
  rw [smoothStrongConvexGap_eq_mul_smoothConvexGap h, mul_nonneg_iff_of_pos_left (sub_pos.2 h)]

end Rescaling

/-! ### Taylor–Hendrickx–Glineur cocoercivity, extension, and global characterizations -/

section SmoothStrongInterpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Symmetric nonnegativity of `smoothConvexGap` implies gradient cocoercivity
`‖a.2.2 - b.2.2‖ ^ 2 ≤ ⟪a.2.2 - b.2.2, a.1 - b.1⟫`. -/
theorem norm_sub_sq_le_inner_of_smoothConvexGap_nonneg {a b : E × ℝ × E}
    (hab : 0 ≤ smoothConvexGap a b) (hba : 0 ≤ smoothConvexGap b a) :
    ‖a.2.2 - b.2.2‖ ^ 2 ≤ ⟪a.2.2 - b.2.2, a.1 - b.1⟫ := by
  rw [smoothConvexGap_def] at hab hba
  rw [norm_sub_rev b.2.2 a.2.2, show b.1 - a.1 = -(a.1 - b.1) by abel, inner_neg_right] at hba
  rw [inner_sub_left]
  linarith

/-- Symmetric nonnegativity of `smoothConvexGap` implies `1`-Lipschitzness of the gradient
component: `‖a.2.2 - b.2.2‖ ≤ ‖a.1 - b.1‖`. -/
theorem norm_sub_le_of_smoothConvexGap_nonneg {a b : E × ℝ × E}
    (hab : 0 ≤ smoothConvexGap a b) (hba : 0 ≤ smoothConvexGap b a) :
    ‖a.2.2 - b.2.2‖ ≤ ‖a.1 - b.1‖ := by
  have hsq : ‖a.2.2 - b.2.2‖ ^ 2 ≤ ‖a.2.2 - b.2.2‖ * ‖a.1 - b.1‖ :=
    (norm_sub_sq_le_inner_of_smoothConvexGap_nonneg hab hba).trans
      (real_inner_le_norm (a.2.2 - b.2.2) (a.1 - b.1))
  by_cases h0 : ‖a.2.2 - b.2.2‖ = 0
  · rw [h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by simpa [sq] using hsq)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- Single-valuedness for `smoothConvexGap`: mutually nonnegative gaps at equal base points
force equality of both values and gradients. -/
theorem eq_of_smoothConvexGap_nonneg_of_fst_eq {a b : E × ℝ × E}
    (hab : 0 ≤ smoothConvexGap a b) (hba : 0 ≤ smoothConvexGap b a) (hfst : a.1 = b.1) :
    a = b := by
  have hgnorm : ‖a.2.2 - b.2.2‖ ≤ 0 := by
    simpa [hfst] using norm_sub_le_of_smoothConvexGap_nonneg hab hba
  have hg : a.2.2 = b.2.2 := sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hgnorm (norm_nonneg _)))
  simp only [smoothConvexGap_def, hfst, hg, sub_self, norm_zero, inner_zero_right,
    sub_zero] at hab hba
  exact Prod.ext hfst (Prod.ext (by linarith) hg)

/-- Symmetric nonnegativity of `smoothStrongConvexGap μ L` (`μ < L`) implies the shifted
gradient Lipschitz bound `‖(a.2.2 - b.2.2) - μ • (a.1 - b.1)‖ ≤ (L - μ) * ‖a.1 - b.1‖`. -/
theorem norm_sub_smul_le_of_smoothStrongConvexGap_nonneg {μ L : ℝ} (h : μ < L)
    {a b : E × ℝ × E} (hab : 0 ≤ smoothStrongConvexGap μ L a b)
    (hba : 0 ≤ smoothStrongConvexGap μ L b a) :
    ‖(a.2.2 - b.2.2) - μ • (a.1 - b.1)‖ ≤ (L - μ) * ‖a.1 - b.1‖ := by
  have hs : 0 < L - μ := sub_pos.2 h
  have hlip := norm_sub_le_of_smoothConvexGap_nonneg
    ((smoothStrongConvexGap_nonneg_iff h a b).1 hab)
    ((smoothStrongConvexGap_nonneg_iff h b a).1 hba)
  have hdiff : (rescaleSmoothStrongJet μ L a).2.2 - (rescaleSmoothStrongJet μ L b).2.2 =
      (1 / (L - μ)) • ((a.2.2 - b.2.2) - μ • (a.1 - b.1)) := by
    simp only [rescaleSmoothStrongJet_def]; module
  rw [hdiff, rescaleSmoothStrongJet_def, rescaleSmoothStrongJet_def, norm_smul,
    Real.norm_of_nonneg (one_div_nonneg.2 hs.le)] at hlip
  dsimp only at hlip
  rwa [one_div, inv_mul_le_iff₀ hs] at hlip

/-- Symmetric nonnegativity of `smoothStrongConvexGap μ L` (`μ < L`) implies Lipschitz
gradient variation `‖a.2.2 - b.2.2‖ ≤ (|μ| + (L - μ)) * ‖a.1 - b.1‖`. -/
theorem norm_sub_le_of_smoothStrongConvexGap_nonneg {μ L : ℝ} (h : μ < L)
    {a b : E × ℝ × E} (hab : 0 ≤ smoothStrongConvexGap μ L a b)
    (hba : 0 ≤ smoothStrongConvexGap μ L b a) :
    ‖a.2.2 - b.2.2‖ ≤ (|μ| + (L - μ)) * ‖a.1 - b.1‖ := by
  have hshift := norm_sub_smul_le_of_smoothStrongConvexGap_nonneg h hab hba
  calc ‖a.2.2 - b.2.2‖
      = ‖((a.2.2 - b.2.2) - μ • (a.1 - b.1)) + μ • (a.1 - b.1)‖ := by congr 1; abel
    _ ≤ ‖(a.2.2 - b.2.2) - μ • (a.1 - b.1)‖ + ‖μ • (a.1 - b.1)‖ := norm_add_le _ _
    _ ≤ (L - μ) * ‖a.1 - b.1‖ + |μ| * ‖a.1 - b.1‖ := by
        gcongr; rw [norm_smul, Real.norm_eq_abs]
    _ = (|μ| + (L - μ)) * ‖a.1 - b.1‖ := by ring

/-- Single-valuedness for `smoothStrongConvexGap` (`μ < L`): mutually nonnegative gaps at equal
base points force equality of both values and gradients. -/
theorem eq_of_smoothStrongConvexGap_nonneg_of_fst_eq {μ L : ℝ} (h : μ < L)
    {a b : E × ℝ × E} (hab : 0 ≤ smoothStrongConvexGap μ L a b)
    (hba : 0 ≤ smoothStrongConvexGap μ L b a) (hfst : a.1 = b.1) :
    a = b := by
  have heq := eq_of_smoothConvexGap_nonneg_of_fst_eq
    ((smoothStrongConvexGap_nonneg_iff h a b).1 hab)
    ((smoothStrongConvexGap_nonneg_iff h b a).1 hba)
    (by simpa [rescaleSmoothStrongJet_def] using hfst)
  simpa [(sub_pos.2 h).ne'] using congrArg (unscaleSmoothStrongJet μ L) heq

/-- **Pointwise extension for `smoothConvexGap`**: any finite family `pts : ι → E × ℝ × E`
satisfying all pairwise `smoothConvexGap` constraints can be consistently extended at any query
point `z : E` without finite-dimensionality or completeness assumptions. -/
theorem exists_extension_smoothConvexGap {ι : Type*} [Finite ι] (pts : ι → E × ℝ × E)
    (hpts : ∀ i j : ι, 0 ≤ smoothConvexGap (pts i) (pts j)) (z : E) :
    ∃ (f_z : ℝ) (g_z : E),
      ∀ i : ι, 0 ≤ smoothConvexGap (z, f_z, g_z) (pts i) ∧
        0 ≤ smoothConvexGap (pts i) (z, f_z, g_z) := by
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, 0, fun i ↦ isEmptyElim i⟩
  · let c : ι → ℝ := fun i ↦
      (pts i).2.1 + ⟪(pts i).2.2, z - (pts i).1⟫ + (1 / 2) * ‖(pts i).2.2‖ ^ 2
    let g : Convexity.StdSimplex ℝ ι → E := fun w ↦ ∑ i : ι, w.weights i • (pts i).2.2
    let q : Convexity.StdSimplex ℝ ι → ℝ :=
      fun w ↦ (∑ i : ι, w.weights i * c i) - (1 / 2) * ‖g w‖ ^ 2
    have hq_cont : Continuous q := by dsimp only [q, g]; fun_prop
    obtain ⟨wStar, _, hwStar⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hq_cont.continuousOn
    let g_z : E := g wStar
    let f_z : ℝ := q wStar
    refine ⟨f_z, g_z, fun k ↦ ⟨?_, ?_⟩⟩
    · have hslope : c k - (∑ i : ι, wStar.weights i * c i) - ⟪g_z, (pts k).2.2 - g_z⟫ ≤ 0 := by
        have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
            c k - (∑ i : ι, wStar.weights i * c i) - ⟪g_z, (pts k).2.2 - g_z⟫ ≤
              (t / 2) * ‖(pts k).2.2 - g_z‖ ^ 2 := by
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
          let w_t : Convexity.StdSimplex ℝ ι := Convexity.convexCombPair (1 - t) t
            (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t) wStar
            (Convexity.StdSimplex.single k)
          have hw_t : ∀ i : ι, w_t.weights i =
              (1 - t) * wStar.weights i + (Finsupp.single k t) i := fun i ↦ by simp [w_t]
          have hsc_t : ∑ i : ι, (Finsupp.single k t) i * c i = t * c k := by
            rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Finsupp.single_eq_of_ne hjk])
              (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp
          have hsg_t : ∑ i : ι, (Finsupp.single k t) i • (pts i).2.2 = t • (pts k).2.2 := by
            rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Finsupp.single_eq_of_ne hjk])
              (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp
          have hlin : ∑ i : ι, w_t.weights i * c i =
              (1 - t) * (∑ i : ι, wStar.weights i * c i) + t * c k := by
            simp_rw [hw_t, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hsc_t]
          have hg_t : g w_t = g_z + t • ((pts k).2.2 - g_z) := by
            dsimp only [g, g_z]
            simp_rw [hw_t, add_smul, ← smul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hsg_t]
            module
          have hnorm_t : ‖g w_t‖ ^ 2 =
              ‖g_z‖ ^ 2 + 2 * t * ⟪g_z, (pts k).2.2 - g_z⟫ + t ^ 2 * ‖(pts k).2.2 - g_z‖ ^ 2 := by
            rw [hg_t, norm_add_sq_real, real_inner_smul_right, norm_smul,
              Real.norm_of_nonneg ht.1.le, mul_pow]; ring
          have hmax : q w_t ≤ q wStar := hwStar (mem_univ w_t)
          dsimp only [q] at hmax; rw [hlin, hnorm_t] at hmax
          exact le_of_mul_le_mul_left (by linarith) ht.1
        have hlim : Tendsto (fun t : ℝ ↦ (t / 2) * ‖(pts k).2.2 - g_z‖ ^ 2)
            (nhdsWithin 0 (Ioi 0)) (nhds ((0 / 2) * ‖(pts k).2.2 - g_z‖ ^ 2)) :=
          (by fun_prop : Continuous _).continuousWithinAt
        simpa using ge_of_tendsto hlim hev
      rw [smoothConvexGap_def]
      have hgnorm := norm_sub_sq_real g_z (pts k).2.2
      have hin : ⟪g_z, (pts k).2.2 - g_z⟫ = ⟪g_z, (pts k).2.2⟫ - ‖g_z‖ ^ 2 := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
      dsimp only [f_z, q, c] at hslope ⊢; linarith
    · have hptwise : ∀ i : ι, wStar.weights i * c i ≤
          wStar.weights i * ((pts k).2.1 - (1 / 2) * ‖(pts k).2.2‖ ^ 2) +
            wStar.weights i * ⟪(pts i).2.2, z - (pts k).1⟫ +
            wStar.weights i * ⟪(pts k).2.2, (pts i).2.2⟫ := fun i ↦ by
        have hij := hpts k i; rw [smoothConvexGap_def] at hij
        have hsub_in : ⟪(pts i).2.2, z - (pts i).1⟫ - ⟪(pts i).2.2, (pts k).1 - (pts i).1⟫ =
            ⟪(pts i).2.2, z - (pts k).1⟫ := by rw [← inner_sub_right]; congr 1; abel
        have hnorm_ki := norm_sub_sq_real (pts k).2.2 (pts i).2.2
        linarith [mul_le_mul_of_nonneg_left (by dsimp only [c]; linarith :
          c i ≤ (pts k).2.1 - (1 / 2) * ‖(pts k).2.2‖ ^ 2 +
            ⟪(pts i).2.2, z - (pts k).1⟫ + ⟪(pts k).2.2, (pts i).2.2⟫)
          (wStar.weights_nonneg i)]
      have hsum : ∑ i : ι, wStar.weights i * c i ≤
          ∑ i : ι, (wStar.weights i * ((pts k).2.1 - (1 / 2) * ‖(pts k).2.2‖ ^ 2) +
            wStar.weights i * ⟪(pts i).2.2, z - (pts k).1⟫ +
            wStar.weights i * ⟪(pts k).2.2, (pts i).2.2⟫) :=
        Finset.sum_le_sum fun i _ ↦ hptwise i
      have hconst : ∑ i : ι, wStar.weights i * ((pts k).2.1 - (1 / 2) * ‖(pts k).2.2‖ ^ 2) =
          (pts k).2.1 - (1 / 2) * ‖(pts k).2.2‖ ^ 2 := by
        rw [← Finset.sum_mul, wStar.total_of_fintype, one_mul]
      have hin1 : ∑ i : ι, wStar.weights i * ⟪(pts i).2.2, z - (pts k).1⟫ =
          ⟪g_z, z - (pts k).1⟫ := by simp_rw [← real_inner_smul_left, ← sum_inner]; rfl
      have hin2 : ∑ i : ι, wStar.weights i * ⟪(pts k).2.2, (pts i).2.2⟫ =
          ⟪(pts k).2.2, g_z⟫ := by simp_rw [← real_inner_smul_right, ← inner_sum]; rfl
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hconst, hin1, hin2] at hsum
      rw [smoothConvexGap_def]
      have hgnorm := norm_sub_sq_real (pts k).2.2 g_z
      have hin_rev : ⟪g_z, (pts k).1 - z⟫ = -⟪g_z, z - (pts k).1⟫ := by
        rw [show (pts k).1 - z = -(z - (pts k).1) by abel, inner_neg_right]
      dsimp only [f_z, q] at hsum ⊢; linarith

/-- **Pointwise extension for `smoothStrongConvexGap`** (`μ < L`): any finite family
`pts : ι → E × ℝ × E` satisfying all pairwise `(μ, L)`-smooth strongly convex interpolation gaps
extends consistently to any point `z : E`. -/
theorem exists_extension_smoothStrongConvexGap {ι : Type*} [Finite ι] {μ L : ℝ} (h : μ < L)
    (pts : ι → E × ℝ × E)
    (hpts : ∀ i j : ι, 0 ≤ smoothStrongConvexGap μ L (pts i) (pts j)) (z : E) :
    ∃ (f_z : ℝ) (g_z : E),
      ∀ i : ι, 0 ≤ smoothStrongConvexGap μ L (z, f_z, g_z) (pts i) ∧
        0 ≤ smoothStrongConvexGap μ L (pts i) (z, f_z, g_z) := by
  let qpts : ι → E × ℝ × E := fun i ↦ rescaleSmoothStrongJet μ L (pts i)
  obtain ⟨f', g', h'⟩ := exists_extension_smoothConvexGap qpts
    (fun i j ↦ (smoothStrongConvexGap_nonneg_iff h (pts i) (pts j)).1 (hpts i j)) z
  let u := unscaleSmoothStrongJet μ L (z, f', g')
  have hres : rescaleSmoothStrongJet μ L (z, u.2.1, u.2.2) = (z, f', g') :=
    rescaleSmoothStrongJet_unscaleSmoothStrongJet (sub_pos.2 h).ne' (z, f', g')
  exact ⟨u.2.1, u.2.2, fun i ↦
    ⟨(smoothStrongConvexGap_nonneg_iff h (z, u.2.1, u.2.2) (pts i)).2 (hres ▸ (h' i).1),
     (smoothStrongConvexGap_nonneg_iff h (pts i) (z, u.2.1, u.2.2)).2 (hres ▸ (h' i).2)⟩⟩

/-- **Quadratic lower bound** implied by `0 ≤ smoothStrongConvexGap μ L a b` when `μ < L`. -/
theorem smoothStrongConvexGap_quadratic_lower_bound {μ L : ℝ} (h : μ < L)
    {a b : E × ℝ × E} (hab : 0 ≤ smoothStrongConvexGap μ L a b) :
    b.2.1 + ⟪b.2.2, a.1 - b.1⟫ + (μ / 2) * ‖a.1 - b.1‖ ^ 2 ≤ a.2.1 := by
  have hs : 0 < L - μ := sub_pos.2 h
  have hconv := (smoothStrongConvexGap_nonneg_iff h a b).1 hab
  rw [smoothConvexGap_def] at hconv
  have hmul := mul_le_mul_of_nonneg_left (by
    linarith [sq_nonneg ‖(rescaleSmoothStrongJet μ L a).2.2 -
      (rescaleSmoothStrongJet μ L b).2.2‖] :
    0 ≤ (rescaleSmoothStrongJet μ L a).2.1 - (rescaleSmoothStrongJet μ L b).2.1 -
      ⟪(rescaleSmoothStrongJet μ L b).2.2,
        (rescaleSmoothStrongJet μ L a).1 - (rescaleSmoothStrongJet μ L b).1⟫) hs.le
  simp only [mul_zero, rescaleSmoothStrongJet_def, real_inner_smul_left, inner_sub_left] at hmul
  have hne : L - μ ≠ 0 := hs.ne'
  rw [show (L - μ) * ((a.2.1 - μ / 2 * ‖a.1‖ ^ 2) / (L - μ) -
        (b.2.1 - μ / 2 * ‖b.1‖ ^ 2) / (L - μ) -
        1 / (L - μ) * (⟪b.2.2, a.1 - b.1⟫ - μ * ⟪b.1, a.1 - b.1⟫)) =
      a.2.1 - b.2.1 - ⟪b.2.2, a.1 - b.1⟫ -
        (μ / 2) * (‖a.1‖ ^ 2 - ‖b.1‖ ^ 2 - 2 * ⟪b.1, a.1 - b.1⟫) by field_simp; ring,
    norm_sq_sub_norm_sq_eq a.1 b.1] at hmul
  linarith [show (μ / 2) * (2 * ⟪b.1, a.1 - b.1⟫ + ‖a.1 - b.1‖ ^ 2 - 2 * ⟪b.1, a.1 - b.1⟫) =
    (μ / 2) * ‖a.1 - b.1‖ ^ 2 by ring]

private lemma convexOn_univ_of_forall_add_inner_le {f : E → ℝ} {g : E → E}
    (hle : ∀ x y : E, f x + ⟪g x, y - x⟫ ≤ f y) :
    ConvexOn ℝ univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let z : E := a • x + b • y
  have hlin : a * ⟪g z, x - z⟫ + b * ⟪g z, y - z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      show a • (x - z) + b • (y - z) = 0 by
        dsimp only [z]
        calc a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
            = (a • x + b • y) - (a + b) • (a • x + b • y) := by module
          _ = 0 := by rw [hab, one_smul, sub_self],
      inner_zero_right]
  have hsum : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
  simpa only [smul_eq_mul] using (by
    linarith [mul_le_mul_of_nonneg_left (hle z x) ha, mul_le_mul_of_nonneg_left (hle z y) hb] :
      f z ≤ a * f x + b * f y)

private lemma hasFDerivAt_of_norm_sub_le_sq {f : E → ℝ} {g : E → E} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x y : E, ‖f y - f x - ⟪g x, y - x⟫‖ ≤ C * ‖y - x‖ ^ 2) (x : E) :
    HasFDerivAt f (innerSL ℝ (g x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  by_cases hC0 : C = 0
  · refine Filter.Eventually.of_forall fun v ↦ ?_
    have hb := hbound x (x + v)
    simp only [hC0, zero_mul, add_sub_cancel_left, norm_le_zero_iff] at hb
    simpa [hb] using mul_nonneg hc.le (norm_nonneg v)
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hc hCpos)] with v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hb := hbound x (x + v); simp only [add_sub_cancel_left] at hb
    calc ‖f (x + v) - f x - (innerSL ℝ (g x)) v‖
        = ‖f (x + v) - f x - ⟪g x, v⟫‖ := by simp
      _ ≤ C * ‖v‖ ^ 2 := hb
      _ = (C * ‖v‖) * ‖v‖ := by ring
      _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right ((lt_div_iff₀' hCpos).1 hv).le (norm_nonneg v)

/-- **Global characterization of `smoothConvexGap`**: a pair `(f, g)` satisfies
`0 ≤ smoothConvexGap (x, f x, g x) (y, f y, g y)` for all `x, y : E` if and only if `f` is
globally convex and `1`-smooth with gradient `g`. -/
theorem forall_smoothConvexGap_nonneg_iff {f : E → ℝ} {g : E → E} :
    (∀ x y : E, 0 ≤ smoothConvexGap (x, f x, g x) (y, f y, g y)) ↔
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g := by
  constructor
  · intro hgap
    have htan : ∀ x y : E, f x + ⟪g x, y - x⟫ ≤ f y := fun x y ↦ by
      have h := hgap y x; rw [smoothConvexGap_def] at h; linarith [sq_nonneg ‖g y - g x‖]
    have hlip : ∀ x y : E, ‖g x - g y‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by
      simpa only [one_mul] using norm_sub_le_of_smoothConvexGap_nonneg (hgap x y) (hgap y x)
    have hbound : ∀ x y : E, ‖f y - f x - ⟪g x, y - x⟫‖ ≤ 1 * ‖y - x‖ ^ 2 := fun x y ↦ by
      have hlow : 0 ≤ f y - f x - ⟪g x, y - x⟫ := by linarith [htan x y]
      have hyx := hgap x y; rw [smoothConvexGap_def] at hyx
      have hin : ⟪g y, x - y⟫ = -⟪g y, y - x⟫ := by
        rw [show x - y = -(y - x) by abel, inner_neg_right]
      have hcs : ⟪g y - g x, y - x⟫ ≤ ‖y - x‖ ^ 2 := (real_inner_le_norm _ _).trans
        (by nlinarith [hlip y x, norm_nonneg (y - x)])
      rw [inner_sub_left] at hcs
      rw [Real.norm_eq_abs, abs_of_nonneg hlow, one_mul]
      linarith [sq_nonneg ‖g x - g y‖]
    exact ⟨convexOn_univ_of_forall_add_inner_le htan,
      ⟨zero_le_one, hasFDerivAt_of_norm_sub_le_sq zero_le_one hbound, hlip⟩⟩
  · rintro ⟨hf, hsm⟩ x y
    have hbreg := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman zero_lt_one hf hsm.hasFDerivAt
      hsm.apply_le_add_inner_add_div_norm_sq y x
    rw [smoothConvexGap_def]; linarith

private lemma strongConvexOn_neg_of_quad_upper_bound {L : ℝ} {f : E → ℝ} {g : E → E}
    (hub : ∀ x y : E, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2) :
    StrongConvexOn univ (-L) (-f) := by
  rw [strongConvexOn_iff_convex, show (fun x : E ↦ (-f) x - (-L) / 2 * ‖x‖ ^ 2) =
    fun x : E ↦ L / 2 * ‖x‖ ^ 2 - f x by ext x; simp only [Pi.neg_apply]; ring]
  refine convexOn_univ_of_forall_add_inner_le (g := fun x ↦ L • x - g x) fun x y ↦ ?_
  have hxy := hub x y
  have hLnorm : L / 2 * ‖y‖ ^ 2 - L / 2 * ‖x‖ ^ 2 = L * ⟪x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
    linear_combination (L / 2) * norm_sq_sub_norm_sq_eq y x
  rw [inner_sub_left, real_inner_smul_left]; linarith

/-- **Global characterization of `smoothStrongConvexGap`** (`μ < L`):
`0 ≤ smoothStrongConvexGap μ L (x, f x, g x) (y, f y, g y)` for all `x, y : E` if and only if
`f` is `μ`-strongly convex, `-f` is `(-L)`-strongly convex, and `f` has Fréchet derivative
`innerSL ℝ (g x)` everywhere. -/
theorem forall_smoothStrongConvexGap_nonneg_iff {μ L : ℝ} (h : μ < L)
    {f : E → ℝ} {g : E → E} :
    (∀ x y : E, 0 ≤ smoothStrongConvexGap μ L (x, f x, g x) (y, f y, g y)) ↔
      StrongConvexOn univ μ f ∧ StrongConvexOn univ (-L) (-f) ∧
        (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) := by
  have hs : 0 < L - μ := sub_pos.2 h
  let φ : E → ℝ := fun x ↦ (f x - (μ / 2) * ‖x‖ ^ 2) / (L - μ)
  let hgrad : E → E := fun x ↦ (1 / (L - μ)) • (g x - μ • x)
  have hres : ∀ x : E, rescaleSmoothStrongJet μ L (x, f x, g x) = (x, φ x, hgrad x) := fun _ ↦ rfl
  have hshift_eq : (fun x : E ↦ f x - μ / 2 * ‖x‖ ^ 2) = fun x : E ↦ (L - μ) * φ x := by
    ext x; dsimp only [φ]; rw [mul_div_cancel₀ _ hs.ne']
  have hφ_smul : φ = (L - μ)⁻¹ • fun x : E ↦ f x - μ / 2 * ‖x‖ ^ 2 := by
    ext x; simp [φ, div_eq_inv_mul]
  constructor
  · intro hgap
    obtain ⟨hφ_conv, hφ_sm⟩ := forall_smoothConvexGap_nonneg_iff.1 fun x y ↦ by
      simpa only [hres] using
        (smoothStrongConvexGap_nonneg_iff h (x, f x, g x) (y, f y, g y)).1 (hgap x y)
    have hsc : StrongConvexOn univ μ f := by
      rw [strongConvexOn_iff_convex, hshift_eq]; exact hφ_conv.smul hs.le
    have hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x := fun x ↦ by
      have hd2 : HasFDerivAt (fun z ↦ f z - μ / 2 * ‖z‖ ^ 2) (innerSL ℝ (g x - μ • x)) x := by
        rw [hshift_eq]
        refine ((hφ_sm.hasFDerivAt x).const_smul (L - μ)).congr_fderiv ?_
        ext v; simp [hgrad, mul_inv_cancel_left₀ hs.ne']
      simpa only [neg_div, neg_mul, sub_neg_eq_add, sub_add_cancel, neg_smul] using
        TauCeti.hasFDerivAt_sub_half_mul_norm_sq (m := -μ)
          (f := fun z ↦ f z - μ / 2 * ‖z‖ ^ 2) (g := fun z ↦ g z - μ • z) hd2
    have hub : ∀ x y : E, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := fun x y ↦ by
      have hmul := mul_le_mul_of_nonneg_left (hφ_sm.apply_le_add_inner_add_div_norm_sq x y) hs.le
      have hne : L - μ ≠ 0 := hs.ne'
      have hin : (L - μ) * ⟪hgrad x, y - x⟫ = ⟪g x, y - x⟫ - μ * ⟪x, y - x⟫ := by
        simp only [hgrad, real_inner_smul_left, inner_sub_left]; field_simp
      have hmnorm : μ / 2 * ‖y‖ ^ 2 - μ / 2 * ‖x‖ ^ 2 = μ * ⟪x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 := by
        linear_combination (μ / 2) * norm_sq_sub_norm_sq_eq y x
      dsimp only [φ] at hmul
      rw [mul_add, mul_add, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne, hin] at hmul; linarith
    exact ⟨hsc, strongConvexOn_neg_of_quad_upper_bound hub, hd⟩
  · rintro ⟨hf_sc, hf_neg_sc, hd⟩ x y
    have hφ_conv : ConvexOn ℝ univ φ := by
      rw [hφ_smul]; exact (strongConvexOn_iff_convex.1 hf_sc).smul (inv_nonneg.2 hs.le)
    have hφ_hd : ∀ z : E, HasFDerivAt φ (innerSL ℝ (hgrad z)) z := fun z ↦ by
      rw [hφ_smul]
      refine ((TauCeti.hasFDerivAt_sub_half_mul_norm_sq (m := μ)
        (hd z)).const_smul (L - μ)⁻¹).congr_fderiv ?_
      ext v; simp [hgrad, one_div]
    have hφ_ub : ∀ u v : E, φ v ≤ φ u + ⟪hgrad u, v - u⟫ + (1 : ℝ) / 2 * ‖v - u‖ ^ 2 :=
      fun u v ↦ by
        have hd_neg : HasFDerivAt (-f) (innerSL ℝ ((-g) u)) u := by
          simpa only [Pi.neg_apply, map_neg] using (hd u).neg
        have hlow := hf_neg_sc.add_inner_add_half_le_of_hasFDerivAt hd_neg v
        simp only [Pi.neg_apply, inner_neg_left] at hlow
        have hmnorm : μ / 2 * ‖v‖ ^ 2 - μ / 2 * ‖u‖ ^ 2 = μ * ⟪u, v - u⟫ + μ / 2 * ‖v - u‖ ^ 2 := by
          linear_combination (μ / 2) * norm_sq_sub_norm_sq_eq v u
        have hdiv := div_le_div_of_nonneg_right (by linarith :
          f v - μ / 2 * ‖v‖ ^ 2 ≤ f u - μ / 2 * ‖u‖ ^ 2 + (⟪g u, v - u⟫ - μ * ⟪u, v - u⟫) +
            ((L - μ) / 2) * ‖v - u‖ ^ 2) hs.le
        have hne : L - μ ≠ 0 := hs.ne'
        dsimp only [φ, hgrad]
        rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left]
        rwa [show (f u - μ / 2 * ‖u‖ ^ 2 + (⟪g u, v - u⟫ - μ * ⟪u, v - u⟫) +
              (L - μ) / 2 * ‖v - u‖ ^ 2) / (L - μ) = (f u - μ / 2 * ‖u‖ ^ 2) / (L - μ) +
              1 / (L - μ) * (⟪g u, v - u⟫ - μ * ⟪u, v - u⟫) + 1 / 2 * ‖v - u‖ ^ 2 by
            field_simp] at hdiv
    have hbreg := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman zero_lt_one hφ_conv hφ_hd
      hφ_ub y x
    rw [smoothStrongConvexGap_nonneg_iff h, hres, hres, smoothConvexGap_def]; linarith

/-- **Global characterization in terms of `TauCeti.HasLipschitzGrad`** (`0 ≤ μ < L`):
`0 ≤ smoothStrongConvexGap μ L (x, f x, g x) (y, f y, g y)` for all `x, y : E` if and only if
`f` is `μ`-strongly convex and `L`-smooth with gradient `g`. -/
theorem forall_smoothStrongConvexGap_nonneg_iff_hasLipschitzGrad {μ L : ℝ} (hμ : 0 ≤ μ)
    (h : μ < L) {f : E → ℝ} {g : E → E} :
    (∀ x y : E, 0 ≤ smoothStrongConvexGap μ L (x, f x, g x) (y, f y, g y)) ↔
      StrongConvexOn univ μ f ∧ TauCeti.HasLipschitzGrad L f g := by
  constructor
  · intro hgap
    obtain ⟨hsc, _, hd⟩ := (forall_smoothStrongConvexGap_nonneg_iff h).1 hgap
    refine ⟨hsc, hμ.trans h.le, hd, fun x y ↦ ?_⟩
    have hlip := norm_sub_le_of_smoothStrongConvexGap_nonneg h (hgap x y) (hgap y x)
    rwa [abs_of_nonneg hμ, add_sub_cancel] at hlip
  · rintro ⟨hsc, hsm⟩
    exact (forall_smoothStrongConvexGap_nonneg_iff h).2
      ⟨hsc, strongConvexOn_neg_of_quad_upper_bound hsm.apply_le_add_inner_add_div_norm_sq,
        hsm.hasFDerivAt⟩

end SmoothStrongInterpolation

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact evaluation of `smoothStrongConvexGap μ L` (`μ < L`) on the quadratic family
`x ↦ (α / 2) * ‖x‖ ^ 2` with gradient `x ↦ α • x`. -/
theorem smoothStrongConvexGap_half_mul_norm_sq {μ L : ℝ} (h : μ < L) (α : ℝ) (x y : E) :
    smoothStrongConvexGap μ L (x, (α / 2) * ‖x‖ ^ 2, α • x)
        (y, (α / 2) * ‖y‖ ^ 2, α • y) =
      ((L - α) * (α - μ) / (2 * (L - μ))) * ‖x - y‖ ^ 2 := by
  have hs : L - μ ≠ 0 := (sub_pos.2 h).ne'
  rw [smoothStrongConvexGap_def]
  have hin : ⟪L • (α • y) - μ • (α • x), x - y⟫ =
      (L - μ) * α * ⟪y, x - y⟫ - μ * α * ‖x - y‖ ^ 2 := by
    rw [show L • (α • y) - μ • (α • x) = ((L - μ) * α) • y - (μ * α) • (x - y) by module,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hgnorm : ‖α • x - α • y‖ ^ 2 = α ^ 2 * ‖x - y‖ ^ 2 := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  dsimp only
  rw [hin, hgnorm, show (α / 2) * ‖x‖ ^ 2 - (α / 2) * ‖y‖ ^ 2 =
    (α / 2) * (‖x‖ ^ 2 - ‖y‖ ^ 2) by ring, norm_sq_sub_norm_sq_eq x y]
  field_simp; ring

/-- **Interpolation separation witness** on any nontrivial real inner product space: there exist
distinct `1`-jets satisfying all pairwise tangent lower bounds, `1`-smooth upper bounds, and
`‖a.2.2 - b.2.2‖ ≤ ‖a.1 - b.1‖`, yet violating `0 ≤ smoothConvexGap b a`. -/
theorem exists_nontrivial_smoothConvexGap_interpolation_separation [Nontrivial E] :
    ∃ a b : E × ℝ × E, a.1 ≠ b.1 ∧
      a.2.1 + ⟪a.2.2, b.1 - a.1⟫ ≤ b.2.1 ∧ b.2.1 + ⟪b.2.2, a.1 - b.1⟫ ≤ a.2.1 ∧
      b.2.1 ≤ a.2.1 + ⟪a.2.2, b.1 - a.1⟫ + (1 / 2) * ‖b.1 - a.1‖ ^ 2 ∧
      a.2.1 ≤ b.2.1 + ⟪b.2.2, a.1 - b.1⟫ + (1 / 2) * ‖a.1 - b.1‖ ^ 2 ∧
      ‖a.2.2 - b.2.2‖ ≤ ‖a.1 - b.1‖ ∧ smoothConvexGap b a < 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  refine ⟨(0, 0, 0), (v, (1 / 4) * ‖v‖ ^ 2, (3 / 4 : ℝ) • v), hv.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sub_zero, inner_zero_left, add_zero]; positivity
  · simp only [zero_sub, inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  · simp only [sub_zero, inner_zero_left, add_zero]; linarith
  · simp only [zero_sub, inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_neg]; linarith
  · simp only [zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4)]
    linarith [norm_nonneg v]
  · rw [smoothConvexGap_def]
    simp only [sub_zero, inner_zero_left, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4)]; nlinarith

/-- **Non-vacuity and parameter-sharpness witnesses** for `smoothStrongConvexGap μ L` (`μ < L`)
on any nontrivial real inner product space: boundary quadratics (`α = μ, L`) vanish identically,
the midpoint (`α = (μ + L) / 2`) is strictly positive, and `α = L + 1` or `μ - 1` yields a
strictly negative gap. -/
theorem exists_nontrivial_smoothStrongConvexGap_witnesses [Nontrivial E] {μ L : ℝ} (h : μ < L) :
    (∀ x y : E,
      smoothStrongConvexGap μ L (x, (μ / 2) * ‖x‖ ^ 2, μ • x)
        (y, (μ / 2) * ‖y‖ ^ 2, μ • y) = 0 ∧
      smoothStrongConvexGap μ L (x, (L / 2) * ‖x‖ ^ 2, L • x)
        (y, (L / 2) * ‖y‖ ^ 2, L • y) = 0) ∧
    (∃ x y : E, x ≠ y ∧
      0 < smoothStrongConvexGap μ L (x, (((μ + L) / 2) / 2) * ‖x‖ ^ 2, ((μ + L) / 2) • x)
        (y, (((μ + L) / 2) / 2) * ‖y‖ ^ 2, ((μ + L) / 2) • y) ∧
      smoothStrongConvexGap μ L (x, ((L + 1) / 2) * ‖x‖ ^ 2, (L + 1) • x)
        (y, ((L + 1) / 2) * ‖y‖ ^ 2, (L + 1) • y) < 0 ∧
      smoothStrongConvexGap μ L (x, ((μ - 1) / 2) * ‖x‖ ^ 2, (μ - 1) • x)
        (y, ((μ - 1) / 2) * ‖y‖ ^ 2, (μ - 1) • y) < 0) := by
  have hs : 0 < L - μ := sub_pos.2 h
  refine ⟨fun x y ↦ ⟨by simp [smoothStrongConvexGap_half_mul_norm_sq h],
      by simp [smoothStrongConvexGap_half_mul_norm_sq h]⟩, ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v - 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (by simpa using hv))
  refine ⟨v, 0, hv, ?_, ?_, ?_⟩ <;> rw [smoothStrongConvexGap_half_mul_norm_sq h]
  · exact mul_pos (div_pos (mul_pos (by linarith) (by linarith)) (by positivity)) hvn
  · exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by nlinarith) (by positivity)) hvn
  · exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by nlinarith) (by positivity)) hvn

end Witnesses

end Optimization

end
