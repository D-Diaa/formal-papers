/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Generalized Convexity Classes and Yang's Fractal Real Line

Reusable foundations for classical generalized convexity classes on real intervals and Yang's
local-fractional ordered-field model `ℝ^α` (`0 < α ≤ 1`), proved under standard Lean axioms:

1. **Interval characterization of classical convexity**:
   `PaperLib.Convex.convexOn_iff_interval_ineq` expresses `ConvexOn ℝ V G` on a convex set `V ⊆ ℝ`
   via the one-parameter segment inequality
   `G (ζ * m₁ + (1 - ζ) * m₂) ≤ ζ * G m₁ + (1 - ζ) * G m₂` for `ζ ∈ [0, 1]`.
2. **Godunova–Levin functions (`Q(V)`) and `P`-functions (`P(V)`)**:
   `PaperLib.Convex.IsGodunovaLevinOn`, `PaperLib.Convex.IsPFunctionOn`, the inclusion
   `P(V) ⊆ Q(V)` (`PaperLib.Convex.IsPFunctionOn.isGodunovaLevinOn`), the inclusions of nonnegative
   convex and monotone functions into `P(V)` (`PaperLib.ConvexOn.isPFunctionOn_of_nonneg`,
   `PaperLib.MonotoneOn.isPFunctionOn_of_nonneg`), and the Dragomir–Pečarić–Persson midpoint-spike
   example `PaperLib.Convex.godunovaLevinSpike`
   (`PaperLib.Convex.isGodunovaLevinOn_godunovaLevinSpike`).
3. **`s`-Convex functions in the second sense (`K_s^2`, Breckner / Hudzik–Maligranda)**:
   `PaperLib.Convex.IsSConvexSecondOn`, identification with `ConvexOn ℝ V G` at `s = 1`,
   Hudzik–Maligranda nonnegativity for `0 < s < 1`, the `G 0 = 0` characterization for sub-convex
   combinations `ζ₁ + ζ₂ ≤ 1`, the power-offset family `PaperLib.Convex.powerOffsetFun`, and
   Pinheiro's bent-chord majorization `PaperLib.Convex.sConvexBentChord`.
4. **`s`-Godunova–Levin functions (`Q_{s_2}(V)`, Dragomir)**:
   `PaperLib.Convex.IsSGodunovaLevinOn`, boundary identifications `Q_0(V) = P(V)` and
   `Q_1(V) = Q(V)`, and exponent monotonicity `Q_{s₁}(V) ⊆ Q_{s₂}(V)` for `0 ≤ s₁ ≤ s₂ ≤ 1`.
5. **Yang's fractal real line `ℝ^α` (`0 < α ≤ 1`) and generalized `s`-convexity (`GK_s^2`)**:
   the ordered-ring model `PaperLib.Convex.FractalReal α` with canonical embedding
   `PaperLib.Convex.FractalReal.ofReal`, generalized convexity `PaperLib.Convex.IsFractalConvexOn`,
   and generalized `s`-convexity `PaperLib.Convex.IsFractalSConvexSecondOn`.

## Main definitions

* `PaperLib.Convex.IsGodunovaLevinOn`: Godunova–Levin function class `Q(V)`.
* `PaperLib.Convex.godunovaLevinSpike`: Dragomir–Pečarić–Persson midpoint-spike function.
* `PaperLib.Convex.IsPFunctionOn`: `P`-function class `P(V)`.
* `PaperLib.Convex.IsSConvexSecondOn`: `s`-convex functions in the second sense `K_s^2(V)`.
* `PaperLib.Convex.powerOffsetFun`: Hudzik–Maligranda power-offset family on `[0, ∞)`.
* `PaperLib.Convex.sConvexBentChord`: Pinheiro's bent-chord interpolant on `[a, b]`.
* `PaperLib.Convex.IsSGodunovaLevinOn`: `s`-Godunova–Levin function class `Q_{s_2}(V)`.
* `PaperLib.Convex.FractalReal`, `PaperLib.Convex.FractalReal.ofReal`: Yang's ordered fractal
  real line `ℝ^α` and its canonical embedding from `ℝ`.
* `PaperLib.Convex.IsFractalConvexOn`: generalized convexity `GK_α(V)` for `ℝ^α`-valued functions.
* `PaperLib.Convex.IsFractalSConvexSecondOn`: generalized `s`-convexity `GK_s^2(V)` for
  `ℝ^α`-valued functions.

## Main results

* `PaperLib.Convex.convexOn_iff_interval_ineq`: one-parameter interval characterization of
  `ConvexOn ℝ V G`.
* `PaperLib.Convex.isGodunovaLevinOn_godunovaLevinSpike`: the midpoint-spike function belongs to
  `Q([m₁, m₂])`.
* `PaperLib.Convex.IsPFunctionOn.isGodunovaLevinOn`, `PaperLib.ConvexOn.isPFunctionOn_of_nonneg`,
  `PaperLib.MonotoneOn.isPFunctionOn_of_nonneg`: inclusions between convex, monotone, `P`-, and
  Godunova–Levin classes.
* `PaperLib.Convex.isSConvexSecondOn_one_iff_convexOn`,
  `PaperLib.Convex.IsSConvexSecondOn.nonneg_of_lt_one`,
  `PaperLib.Convex.IsSConvexSecondOn.subconvex_iff_apply_zero_eq_zero`,
  `PaperLib.Convex.sConvexSecond_power_offset_mem`,
  `PaperLib.Convex.not_sConvexSecond_power_offset_of_neg`,
  `PaperLib.Convex.IsSConvexSecondOn.le_sConvexBentChord`: Hudzik–Maligranda theorems,
  power-offset sharpness, and Pinheiro's bent-chord bound.
* `PaperLib.Convex.isSGodunovaLevinOn_zero_iff_isPFunctionOn`,
  `PaperLib.Convex.isSGodunovaLevinOn_one_iff_isGodunovaLevinOn`,
  `PaperLib.Convex.IsSGodunovaLevinOn.mono`: boundary identifications and exponent monotonicity
  for `Q_{s_2}(V)`.
* `PaperLib.Convex.isFractalConvexOn_iff_convexOn`,
  `PaperLib.Convex.isFractalSConvexSecondOn_iff_isSConvexSecondOn`,
  `PaperLib.Convex.IsFractalSConvexSecondOn.subconvex_iff_apply_zero_eq_zero`,
  `PaperLib.Convex.IsFractalSConvexSecondOn.nonneg_of_lt_one`,
  `PaperLib.Convex.IsFractalSConvexSecondOn.mono_exponent`,
  `PaperLib.Convex.IsFractalSConvexSecondOn.mono_exponent_of_nonneg`,
  `PaperLib.Convex.fractalSConvexSecond_power_offset_mem`,
  `PaperLib.Convex.not_fractalSConvexSecond_power_offset_of_neg`: coordinate equivalences,
  nonnegativity, exponent monotonicity, and sharpness for `GK_α` and `GK_s^2`.

## References

* C. P. Niculescu and L.-E. Persson, *Convex Functions and Their Applications*, Springer (2018),
  doi:10.1007/978-3-319-78337-6.
* J. E. Pečarić, F. Proschan, and Y. L. Tong, *Convex Functions, Partial Orderings, and
  Statistical Applications*, Academic Press (1992), doi:10.1016/s0076-5392(08)x6162-4.
* C. E. M. Pearce and A. M. Rubinov, *P-functions, Quasi-convex Functions, and Hadamard-type
  Inequalities*, J. Math. Anal. Appl. 240(1) (1999), 92–104, doi:10.1006/jmaa.1999.6593.
* M. Rădulescu, S. Rădulescu, and P. Alexandrescu, *On the Godunova–Levin–Schur class of
  functions*, Math. Inequal. Appl. 12(4) (2009), 853–862, doi:10.7153/mia-12-69.
* S. S. Dragomir and B. Mond, *Integral Inequalities of Hadamard Type for Log-Convex Functions*,
  Demonstratio Math. 31(2) (1998), doi:10.1515/dema-1998-0214.
* H. Mo, X. Sui, and D. Yu, *Generalized Convex Functions on Fractal Sets and Two Related
  Inequalities*, Abstr. Appl. Anal. 2014 (2014), 636751, doi:10.1155/2014/636751.

## Tags

convexity, Godunova-Levin, P-function, s-convexity, fractal real line, local fractional calculus
-/

public section

namespace PaperLib

namespace Convex

open Set

/-! ### 1. Interval Characterization of Real Convexity -/

section ClassicalConvexity

/-- Characterization of `ConvexOn ℝ V G` on a convex subset `V ⊆ ℝ` via the one-parameter
segment inequality `G (ζ * m₁ + (1 - ζ) * m₂) ≤ ζ * G m₁ + (1 - ζ) * G m₂` for `ζ ∈ [0, 1]`. -/
theorem convexOn_iff_interval_ineq {V : Set ℝ} (hV : Convex ℝ V) {G : ℝ → ℝ} :
    ConvexOn ℝ V G ↔
      ∀ ⦃m₁⦄, m₁ ∈ V → ∀ ⦃m₂⦄, m₂ ∈ V → ∀ ⦃ζ : ℝ⦄, ζ ∈ Icc (0 : ℝ) 1 →
        G (ζ * m₁ + (1 - ζ) * m₂) ≤ ζ * G m₁ + (1 - ζ) * G m₂ := by
  refine ⟨fun hG m₁ hm₁ m₂ hm₂ ζ hζ ↦ ?_, fun hG ↦ ⟨hV, fun m₁ hm₁ m₂ hm₂ a b ha hb hab ↦ ?_⟩⟩
  · simpa only [smul_eq_mul] using hG.2 hm₁ hm₂ hζ.1 (sub_nonneg.mpr hζ.2) (add_sub_cancel ζ 1)
  · have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    have ha1 : a ≤ 1 := by linarith
    subst hb_eq
    simpa only [smul_eq_mul] using hG hm₁ hm₂ ⟨ha, ha1⟩

end ClassicalConvexity

/-! ### 2. Godunova–Levin Functions and P-Functions -/

section GodunovaLevinAndP

/-- A nonnegative function `G : ℝ → ℝ` is a Godunova–Levin function on `V ⊆ ℝ` (`G ∈ Q(V)`) if
`G (ζ * m₁ + (1 - ζ) * m₂) ≤ (1 / ζ) * G m₁ + (1 / (1 - ζ)) * G m₂` for all `m₁, m₂ ∈ V` and
`ζ ∈ (0, 1)`. -/
@[expose] def IsGodunovaLevinOn (V : Set ℝ) (G : ℝ → ℝ) : Prop :=
  (∀ x ∈ V, 0 ≤ G x) ∧
    ∀ ⦃m₁⦄, m₁ ∈ V → ∀ ⦃m₂⦄, m₂ ∈ V → ∀ ⦃ζ : ℝ⦄, ζ ∈ Ioo (0 : ℝ) 1 →
      G (ζ * m₁ + (1 - ζ) * m₂) ≤ (1 / ζ) * G m₁ + (1 / (1 - ζ)) * G m₂

/-- Characterization of `IsGodunovaLevinOn`. -/
theorem isGodunovaLevinOn_iff {V : Set ℝ} {G : ℝ → ℝ} :
    IsGodunovaLevinOn V G ↔
      (∀ x ∈ V, 0 ≤ G x) ∧
        ∀ ⦃m₁⦄, m₁ ∈ V → ∀ ⦃m₂⦄, m₂ ∈ V → ∀ ⦃ζ : ℝ⦄, ζ ∈ Ioo (0 : ℝ) 1 →
          G (ζ * m₁ + (1 - ζ) * m₂) ≤ (1 / ζ) * G m₁ + (1 / (1 - ζ)) * G m₂ :=
  Iff.rfl

/-- Dragomir–Pečarić–Persson midpoint-spike function on `[m₁, m₂]`: takes value `4` at
`(m₁ + m₂) / 2` and `1` elsewhere. -/
@[expose] noncomputable def godunovaLevinSpike (m₁ m₂ x : ℝ) : ℝ :=
  if x = (m₁ + m₂) / 2 then 4 else 1

/-- Definitional unfolding of `godunovaLevinSpike`. -/
theorem godunovaLevinSpike_def (m₁ m₂ x : ℝ) :
    godunovaLevinSpike m₁ m₂ x = if x = (m₁ + m₂) / 2 then 4 else 1 := rfl

/-- At the midpoint `(m₁ + m₂) / 2`, `godunovaLevinSpike m₁ m₂` equals `4`. -/
@[simp] theorem godunovaLevinSpike_midpoint (m₁ m₂ : ℝ) :
    godunovaLevinSpike m₁ m₂ ((m₁ + m₂) / 2) = 4 := by
  simp [godunovaLevinSpike_def]

/-- Away from the midpoint `(m₁ + m₂) / 2`, `godunovaLevinSpike m₁ m₂` equals `1`. -/
theorem godunovaLevinSpike_of_ne {m₁ m₂ x : ℝ} (hx : x ≠ (m₁ + m₂) / 2) :
    godunovaLevinSpike m₁ m₂ x = 1 := by
  simp [godunovaLevinSpike_def, hx]

/-- The Dragomir–Pečarić–Persson midpoint-spike function belongs to `Q([m₁, m₂])`. -/
theorem isGodunovaLevinOn_godunovaLevinSpike (m₁ m₂ : ℝ) :
    IsGodunovaLevinOn (Icc m₁ m₂) (godunovaLevinSpike m₁ m₂) := by
  refine ⟨fun x _ ↦ ?_, fun x₁ _ x₂ _ ζ hζ ↦ ?_⟩
  · rw [godunovaLevinSpike_def]; split_ifs <;> norm_num
  · have hζ0 : 0 < ζ := hζ.1
    have h1ζ0 : 0 < 1 - ζ := sub_pos.mpr hζ.2
    have hge1 : ∀ y, 1 ≤ godunovaLevinSpike m₁ m₂ y := fun y ↦ by
      rw [godunovaLevinSpike_def]; split_ifs <;> norm_num
    have hle4 : godunovaLevinSpike m₁ m₂ (ζ * x₁ + (1 - ζ) * x₂) ≤ 4 := by
      rw [godunovaLevinSpike_def]; split_ifs <;> norm_num
    have hsum : 4 ≤ 1 / ζ + 1 / (1 - ζ) := by
      have hprod : 0 < ζ * (1 - ζ) := mul_pos hζ0 h1ζ0
      rw [div_add_div _ _ hζ0.ne' h1ζ0.ne', le_div_iff₀ hprod]
      nlinarith [sq_nonneg (1 - 2 * ζ)]
    have h1 : 1 / ζ * 1 ≤ 1 / ζ * godunovaLevinSpike m₁ m₂ x₁ :=
      mul_le_mul_of_nonneg_left (hge1 x₁) (by positivity)
    have h2 : 1 / (1 - ζ) * 1 ≤ 1 / (1 - ζ) * godunovaLevinSpike m₁ m₂ x₂ :=
      mul_le_mul_of_nonneg_left (hge1 x₂) (by positivity)
    linarith

/-- A nonnegative function `G : ℝ → ℝ` is a `P`-function on `V ⊆ ℝ` (`G ∈ P(V)`) if
`G (ζ * m₁ + (1 - ζ) * m₂) ≤ G m₁ + G m₂` for all `m₁, m₂ ∈ V` and `ζ ∈ [0, 1]`. -/
@[expose] def IsPFunctionOn (V : Set ℝ) (G : ℝ → ℝ) : Prop :=
  (∀ x ∈ V, 0 ≤ G x) ∧
    ∀ ⦃m₁⦄, m₁ ∈ V → ∀ ⦃m₂⦄, m₂ ∈ V → ∀ ⦃ζ : ℝ⦄, ζ ∈ Icc (0 : ℝ) 1 →
      G (ζ * m₁ + (1 - ζ) * m₂) ≤ G m₁ + G m₂

/-- Characterization of `IsPFunctionOn`. -/
theorem isPFunctionOn_iff {V : Set ℝ} {G : ℝ → ℝ} :
    IsPFunctionOn V G ↔
      (∀ x ∈ V, 0 ≤ G x) ∧
        ∀ ⦃m₁⦄, m₁ ∈ V → ∀ ⦃m₂⦄, m₂ ∈ V → ∀ ⦃ζ : ℝ⦄, ζ ∈ Icc (0 : ℝ) 1 →
          G (ζ * m₁ + (1 - ζ) * m₂) ≤ G m₁ + G m₂ :=
  Iff.rfl

/-- Every `P`-function on `V` is a Godunova–Levin function on `V` (`P(V) ⊆ Q(V)`). -/
theorem IsPFunctionOn.isGodunovaLevinOn {V : Set ℝ} {G : ℝ → ℝ} (hG : IsPFunctionOn V G) :
    IsGodunovaLevinOn V G := by
  refine ⟨hG.1, fun m₁ hm₁ m₂ hm₂ ζ hζ ↦ ?_⟩
  have h1 : 1 ≤ 1 / ζ := (one_le_div hζ.1).mpr hζ.2.le
  have h2 : 1 ≤ 1 / (1 - ζ) := (one_le_div (sub_pos.mpr hζ.2)).mpr (by linarith [hζ.1])
  calc
    G (ζ * m₁ + (1 - ζ) * m₂) ≤ G m₁ + G m₂ := hG.2 hm₁ hm₂ ⟨hζ.1.le, hζ.2.le⟩
    _ ≤ (1 / ζ) * G m₁ + (1 / (1 - ζ)) * G m₂ := by
      nlinarith [hG.1 m₁ hm₁, hG.1 m₂ hm₂]

end GodunovaLevinAndP

end Convex

section MathlibPFunctionBridges

open Set

namespace ConvexOn

/-- Every nonnegative convex function on `V` is a `P`-function on `V`. -/
theorem isPFunctionOn_of_nonneg {V : Set ℝ} {G : ℝ → ℝ}
    (hG : _root_.ConvexOn ℝ V G) (hnonneg : ∀ x ∈ V, 0 ≤ G x) : Convex.IsPFunctionOn V G := by
  refine ⟨hnonneg, fun m₁ hm₁ m₂ hm₂ ζ hζ ↦ ?_⟩
  have hconv := hG.2 hm₁ hm₂ hζ.1 (sub_nonneg.mpr hζ.2) (add_sub_cancel ζ 1)
  simp only [smul_eq_mul] at hconv
  nlinarith [hnonneg m₁ hm₁, hnonneg m₂ hm₂, hζ.1, hζ.2]

end ConvexOn

namespace MonotoneOn

/-- Every nonnegative monotone function on a convex subset `V ⊆ ℝ` is a `P`-function on `V`. -/
theorem isPFunctionOn_of_nonneg {V : Set ℝ} (hV : _root_.Convex ℝ V) {G : ℝ → ℝ}
    (hG : _root_.MonotoneOn G V) (hnonneg : ∀ x ∈ V, 0 ≤ G x) : Convex.IsPFunctionOn V G := by
  refine ⟨hnonneg, fun m₁ hm₁ m₂ hm₂ ζ hζ ↦ ?_⟩
  have hmem : ζ * m₁ + (1 - ζ) * m₂ ∈ V := by
    simpa only [smul_eq_mul] using hV hm₁ hm₂ hζ.1 (sub_nonneg.mpr hζ.2) (add_sub_cancel ζ 1)
  rcases le_total m₁ m₂ with h12 | h21
  · have hle : ζ * m₁ + (1 - ζ) * m₂ ≤ m₂ := by nlinarith [hζ.1, hζ.2]
    linarith [hG hmem hm₂ hle, hnonneg m₁ hm₁]
  · have hle : ζ * m₁ + (1 - ζ) * m₂ ≤ m₁ := by nlinarith [hζ.1, hζ.2]
    linarith [hG hmem hm₁ hle, hnonneg m₂ hm₂]

end MonotoneOn

end MathlibPFunctionBridges

namespace Convex

open Set

/-! ### 3. s-Convex Functions in the Second Sense (Breckner / Hudzik–Maligranda) -/

section SConvexSecond

/-- A function `G : ℝ → ℝ` is `s`-convex in the second sense on `V ⊆ [0, ∞)` (`G ∈ K_s^2`,
`0 < s ≤ 1`) if `G (ζ₁ * m₁ + ζ₂ * m₂) ≤ ζ₁ ^ s * G m₁ + ζ₂ ^ s * G m₂` for all `m₁, m₂ ∈ V` and
`ζ₁, ζ₂ ≥ 0` with `ζ₁ + ζ₂ = 1`. -/
@[expose] def IsSConvexSecondOn (s : ℝ) (V : Set ℝ) (G : ℝ → ℝ) : Prop :=
  0 < s ∧ s ≤ 1 ∧ V ⊆ Ici (0 : ℝ) ∧
    ∀ ⦃m₁⦄, m₁ ∈ V → ∀ ⦃m₂⦄, m₂ ∈ V → ∀ ⦃ζ₁ ζ₂ : ℝ⦄, 0 ≤ ζ₁ → 0 ≤ ζ₂ → ζ₁ + ζ₂ = 1 →
      G (ζ₁ * m₁ + ζ₂ * m₂) ≤ ζ₁ ^ s * G m₁ + ζ₂ ^ s * G m₂

/-- Characterization of `IsSConvexSecondOn`. -/
theorem isSConvexSecondOn_iff {s : ℝ} {V : Set ℝ} {G : ℝ → ℝ} :
    IsSConvexSecondOn s V G ↔
      0 < s ∧ s ≤ 1 ∧ V ⊆ Ici (0 : ℝ) ∧
        ∀ ⦃m₁⦄, m₁ ∈ V → ∀ ⦃m₂⦄, m₂ ∈ V → ∀ ⦃ζ₁ ζ₂ : ℝ⦄, 0 ≤ ζ₁ → 0 ≤ ζ₂ → ζ₁ + ζ₂ = 1 →
          G (ζ₁ * m₁ + ζ₂ * m₂) ≤ ζ₁ ^ s * G m₁ + ζ₂ ^ s * G m₂ :=
  Iff.rfl

/-- At `s = 1`, `s`-convexity in the second sense on a convex subset `V ⊆ [0, ∞)` coincides with
ordinary convexity `ConvexOn ℝ V G`. -/
theorem isSConvexSecondOn_one_iff_convexOn {V : Set ℝ} (hV : _root_.Convex ℝ V)
    (hV0 : V ⊆ Ici (0 : ℝ)) {G : ℝ → ℝ} :
    IsSConvexSecondOn 1 V G ↔ _root_.ConvexOn ℝ V G := by
  refine ⟨fun hG ↦ ⟨hV, fun m₁ hm₁ m₂ hm₂ a b ha hb hab ↦ ?_⟩,
    fun hG ↦ ⟨zero_lt_one, le_rfl, hV0, fun m₁ hm₁ m₂ hm₂ ζ₁ ζ₂ hζ₁ hζ₂ hζ ↦ ?_⟩⟩
  · simpa [Real.rpow_one, smul_eq_mul] using hG.2.2.2 hm₁ hm₂ ha hb hab
  · simpa [Real.rpow_one, smul_eq_mul] using hG.2 hm₁ hm₂ hζ₁ hζ₂ hζ

/-- Hudzik–Maligranda nonnegativity theorem: if `G ∈ K_s^2` on `[0, ∞)` with `0 < s < 1`, then
`G x ≥ 0` for all `x ≥ 0`. -/
theorem IsSConvexSecondOn.nonneg_of_lt_one {s : ℝ} {G : ℝ → ℝ}
    (hG : IsSConvexSecondOn s (Ici (0 : ℝ)) G) (hs1 : s < 1) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ G x := by
  have hhalf : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * x = x := by ring
  have hineq := hG.2.2.2 hx hx (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [hhalf] at hineq
  have h2pow : 1 < (2 : ℝ) ^ (1 - s) := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hs1)
  have hcoeff : (1 / 2 : ℝ) ^ s + (1 / 2 : ℝ) ^ s = (2 : ℝ) ^ (1 - s) := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_one,
      div_eq_mul_inv]
    ring
  rw [← add_mul, hcoeff] at hineq
  by_contra hneg
  push Not at hneg
  have hlt : (2 : ℝ) ^ (1 - s) * G x < 1 * G x :=
    mul_lt_mul_of_neg_right h2pow hneg
  linarith

/-- Hudzik–Maligranda sub-convex combination characterization: for `G ∈ K_s^2` on `[0, ∞)` with
`0 < s < 1`, the defining inequality extends to all `ζ₁, ζ₂ ≥ 0` with `ζ₁ + ζ₂ ≤ 1` if and only if
`G 0 = 0`. -/
theorem IsSConvexSecondOn.subconvex_iff_apply_zero_eq_zero {s : ℝ} {G : ℝ → ℝ}
    (hG : IsSConvexSecondOn s (Ici (0 : ℝ)) G) (hs1 : s < 1) :
    (∀ ⦃m₁⦄, 0 ≤ m₁ → ∀ ⦃m₂⦄, 0 ≤ m₂ → ∀ ⦃ζ₁ ζ₂ : ℝ⦄, 0 ≤ ζ₁ → 0 ≤ ζ₂ → ζ₁ + ζ₂ ≤ 1 →
      G (ζ₁ * m₁ + ζ₂ * m₂) ≤ ζ₁ ^ s * G m₁ + ζ₂ ^ s * G m₂) ↔ G 0 = 0 := by
  have hs0 : 0 < s := hG.1
  constructor
  · -- Step 1: Forward direction evaluates at m₁ = m₂ = 0 and ζ₁ = ζ₂ = 0.
    intro hsub
    have h0 := hsub (le_rfl : (0 : ℝ) ≤ 0) (le_rfl : (0 : ℝ) ≤ 0) (le_rfl : (0 : ℝ) ≤ 0)
      (le_rfl : (0 : ℝ) ≤ 0) (by norm_num)
    simp only [mul_zero, add_zero, Real.zero_rpow hs0.ne'] at h0
    have hnonneg : 0 ≤ G 0 := hG.nonneg_of_lt_one hs1 le_rfl
    linarith
  · -- Step 2: Converse splits ζ₁ + ζ₂ = 0 vs σ = ζ₁ + ζ₂ ∈ (0, 1] and applies K_s^2 twice.
    intro hG0 m₁ hm₁ m₂ hm₂ ζ₁ ζ₂ hζ₁ hζ₂ hζ
    rcases eq_or_lt_of_le hζ with heq | hlt
    · exact hG.2.2.2 hm₁ hm₂ hζ₁ hζ₂ heq
    · let ζ₃ : ℝ := 1 - ζ₁ - ζ₂
      have hζ₃ : 0 ≤ ζ₃ := by dsimp [ζ₃]; linarith [hlt]
      by_cases h12 : ζ₁ + ζ₂ = 0
      · have h1 : ζ₁ = 0 := by linarith
        have h2 : ζ₂ = 0 := by linarith
        simp [h1, h2, hG0, Real.zero_rpow hs0.ne']
      · have h12pos : 0 < ζ₁ + ζ₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        let w : ℝ := (ζ₁ * m₁ + ζ₂ * m₂) / (ζ₁ + ζ₂)
        have hw : 0 ≤ w := div_nonneg (by positivity) h12pos.le
        have hstep1 := hG.2.2.2 hw (le_rfl : (0 : ℝ) ≤ 0) h12pos.le hζ₃ (by dsimp [ζ₃]; ring)
        have harg : (ζ₁ + ζ₂) * w + ζ₃ * 0 = ζ₁ * m₁ + ζ₂ * m₂ := by
          dsimp [w]
          rw [mul_div_cancel₀ _ h12pos.ne', mul_zero, add_zero]
        rw [harg, hG0, mul_zero, add_zero] at hstep1
        let a₁ : ℝ := ζ₁ / (ζ₁ + ζ₂)
        let a₂ : ℝ := ζ₂ / (ζ₁ + ζ₂)
        have ha₁ : 0 ≤ a₁ := div_nonneg hζ₁ h12pos.le
        have ha₂ : 0 ≤ a₂ := div_nonneg hζ₂ h12pos.le
        have hasum : a₁ + a₂ = 1 := by
          dsimp [a₁, a₂]; rw [← add_div, div_self h12pos.ne']
        have hw_eq : a₁ * m₁ + a₂ * m₂ = w := by
          dsimp [a₁, a₂, w]; ring
        have hstep2 := hG.2.2.2 hm₁ hm₂ ha₁ ha₂ hasum
        rw [hw_eq] at hstep2
        have hpow_nonneg : 0 ≤ (ζ₁ + ζ₂) ^ s := Real.rpow_nonneg h12pos.le s
        calc
          G (ζ₁ * m₁ + ζ₂ * m₂) ≤ (ζ₁ + ζ₂) ^ s * G w := hstep1
          _ ≤ (ζ₁ + ζ₂) ^ s * (a₁ ^ s * G m₁ + a₂ ^ s * G m₂) :=
            mul_le_mul_of_nonneg_left hstep2 hpow_nonneg
          _ = ζ₁ ^ s * G m₁ + ζ₂ ^ s * G m₂ := by
            dsimp [a₁, a₂]
            rw [mul_add, ← mul_assoc, ← mul_assoc,
              ← Real.mul_rpow h12pos.le (div_nonneg hζ₁ h12pos.le),
              ← Real.mul_rpow h12pos.le (div_nonneg hζ₂ h12pos.le),
              mul_div_cancel₀ _ h12pos.ne', mul_div_cancel₀ _ h12pos.ne']

/-- Hudzik–Maligranda power-offset family on `[0, ∞)`: `G 0 = c₁` and `G m = c₂ * m ^ s + c₃` for
`m > 0`, with `0 < s < 1`. -/
@[expose] noncomputable def powerOffsetFun (s c₁ c₂ c₃ m : ℝ) : ℝ :=
  if m = 0 then c₁ else c₂ * m ^ s + c₃

/-- Definitional unfolding of `powerOffsetFun`. -/
theorem powerOffsetFun_def (s c₁ c₂ c₃ m : ℝ) :
    powerOffsetFun s c₁ c₂ c₃ m = if m = 0 then c₁ else c₂ * m ^ s + c₃ := rfl

/-- Value of `powerOffsetFun` at `0`. -/
@[simp] theorem powerOffsetFun_zero (s c₁ c₂ c₃ : ℝ) :
    powerOffsetFun s c₁ c₂ c₃ 0 = c₁ := by
  simp [powerOffsetFun_def]

/-- Value of `powerOffsetFun` at any nonzero `m`. -/
theorem powerOffsetFun_of_ne_zero {s c₁ c₂ c₃ m : ℝ} (hm : m ≠ 0) :
    powerOffsetFun s c₁ c₂ c₃ m = c₂ * m ^ s + c₃ := by
  simp [powerOffsetFun_def, hm]

private lemma rpow_le_rpow_of_exponent_ge_of_nonneg {x s₁ s₂ : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) :
    x ^ s₂ ≤ x ^ s₁ := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp [Real.zero_rpow hs₁.ne', Real.zero_rpow (hs₁.trans_le hs₁₂).ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hpos hx1 hs₁₂

private lemma rpow_add_le_rpow_add_rpow {s u v : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ s ≤ u ^ s + v ^ s := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [Real.zero_rpow hs0.ne']
  · rcases eq_or_lt_of_le hv with rfl | hv_pos
    · simp [Real.zero_rpow hs0.ne']
    · have huv : 0 < u + v := add_pos hu_pos hv_pos
      have h1 : (u / (u + v)) ^ (1 : ℝ) ≤ (u / (u + v)) ^ s :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos hu_pos huv)
          ((div_le_one huv).mpr (by linarith)) hs1
      have h2 : (v / (u + v)) ^ (1 : ℝ) ≤ (v / (u + v)) ^ s :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos hv_pos huv)
          ((div_le_one huv).mpr (by linarith)) hs1
      rw [Real.rpow_one, Real.div_rpow hu_pos.le huv.le] at h1
      rw [Real.rpow_one, Real.div_rpow hv_pos.le huv.le] at h2
      have hsum : 1 ≤ (u ^ s + v ^ s) / (u + v) ^ s := by
        calc
          (1 : ℝ) = u / (u + v) + v / (u + v) := by rw [← add_div, div_self huv.ne']
          _ ≤ u ^ s / (u + v) ^ s + v ^ s / (u + v) ^ s := add_le_add h1 h2
          _ = (u ^ s + v ^ s) / (u + v) ^ s := by rw [add_div]
      exact (one_le_div (Real.rpow_pos_of_pos huv s)).mp hsum

/-- Hudzik–Maligranda Example (i): if `0 < s < 1`, `0 ≤ c₂`, and `0 ≤ c₃ ≤ c₁`, then
`powerOffsetFun s c₁ c₂ c₃ ∈ K_s^2` on `[0, ∞)`. -/
theorem sConvexSecond_power_offset_mem {s c₁ c₂ c₃ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₃₁ : c₃ ≤ c₁) :
    IsSConvexSecondOn s (Ici (0 : ℝ)) (powerOffsetFun s c₁ c₂ c₃) := by
  refine ⟨hs0, hs1.le, Subset.rfl, fun m₁ hm₁ m₂ hm₂ ζ₁ ζ₂ hζ₁ hζ₂ hζ ↦ ?_⟩
  have h2pow : 1 ≤ ζ₁ ^ s + ζ₂ ^ s := by
    have h1 : ζ₁ ^ (1 : ℝ) ≤ ζ₁ ^ s :=
      rpow_le_rpow_of_exponent_ge_of_nonneg hζ₁ (by linarith) hs0 hs1.le
    have h2 : ζ₂ ^ (1 : ℝ) ≤ ζ₂ ^ s :=
      rpow_le_rpow_of_exponent_ge_of_nonneg hζ₂ (by linarith) hs0 hs1.le
    rw [Real.rpow_one] at h1 h2
    linarith
  have h1_nonneg : 0 ≤ ζ₁ * m₁ := mul_nonneg hζ₁ hm₁
  have h2_nonneg : 0 ≤ ζ₂ * m₂ := mul_nonneg hζ₂ hm₂
  by_cases harg0 : ζ₁ * m₁ + ζ₂ * m₂ = 0
  · -- Step 1: Boundary case where the convex combination hits `0`.
    have h10 : ζ₁ * m₁ = 0 := by linarith
    have h20 : ζ₂ * m₂ = 0 := by linarith
    rw [harg0, powerOffsetFun_zero]
    rcases mul_eq_zero.mp h10 with rfl | rfl
    · have hζ₂1 : ζ₂ = 1 := by linarith
      subst hζ₂1
      simp only [one_mul] at h20 ⊢
      subst h20
      simp [Real.zero_rpow hs0.ne']
    · rcases mul_eq_zero.mp h20 with rfl | rfl
      · have hζ₁1 : ζ₁ = 1 := by linarith
        subst hζ₁1
        simp [Real.zero_rpow hs0.ne']
      · simp only [powerOffsetFun_zero]
        nlinarith
  · -- Step 2: Positive argument case using subadditivity of `t ↦ t ^ s`.
    rw [powerOffsetFun_of_ne_zero harg0]
    have hsub : (ζ₁ * m₁ + ζ₂ * m₂) ^ s ≤ ζ₁ ^ s * m₁ ^ s + ζ₂ ^ s * m₂ ^ s := by
      calc
        (ζ₁ * m₁ + ζ₂ * m₂) ^ s ≤ (ζ₁ * m₁) ^ s + (ζ₂ * m₂) ^ s :=
          rpow_add_le_rpow_add_rpow hs0 hs1.le h1_nonneg h2_nonneg
        _ = ζ₁ ^ s * m₁ ^ s + ζ₂ ^ s * m₂ ^ s := by
          rw [Real.mul_rpow hζ₁ hm₁, Real.mul_rpow hζ₂ hm₂]
    have hc₃_bound : c₃ ≤ ζ₁ ^ s * c₃ + ζ₂ ^ s * c₃ := by nlinarith
    have hterm : ∀ m, c₂ * m ^ s + c₃ ≤ powerOffsetFun s c₁ c₂ c₃ m := fun m ↦ by
      by_cases hm0 : m = 0
      · subst hm0; simp [Real.zero_rpow hs0.ne', hc₃₁]
      · rw [powerOffsetFun_of_ne_zero hm0]
    calc
      c₂ * (ζ₁ * m₁ + ζ₂ * m₂) ^ s + c₃
          ≤ c₂ * (ζ₁ ^ s * m₁ ^ s + ζ₂ ^ s * m₂ ^ s) + (ζ₁ ^ s * c₃ + ζ₂ ^ s * c₃) :=
        add_le_add (mul_le_mul_of_nonneg_left hsub hc₂) hc₃_bound
      _ = ζ₁ ^ s * (c₂ * m₁ ^ s + c₃) + ζ₂ ^ s * (c₂ * m₂ ^ s + c₃) := by ring
      _ ≤ ζ₁ ^ s * powerOffsetFun s c₁ c₂ c₃ m₁ + ζ₂ ^ s * powerOffsetFun s c₁ c₂ c₃ m₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (hterm m₁) (Real.rpow_nonneg hζ₁ s))
          (mul_le_mul_of_nonneg_left (hterm m₂) (Real.rpow_nonneg hζ₂ s))

/-- Hudzik–Maligranda Example (ii): if `0 < s < 1`, `0 < c₂`, and `c₃ < 0`, then
`powerOffsetFun s c₁ c₂ c₃ ∉ K_s^2` on `[0, ∞)` since it takes negative values for small `m > 0`. -/
theorem not_sConvexSecond_power_offset_of_neg {s c₁ c₂ c₃ : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hc₂ : 0 < c₂) (hc₃ : c₃ < 0) :
    ¬ IsSConvexSecondOn s (Ici (0 : ℝ)) (powerOffsetFun s c₁ c₂ c₃) := by
  intro hG
  have hnum : 0 < (-c₃) / (2 * c₂) := div_pos (neg_pos.mpr hc₃) (mul_pos two_pos hc₂)
  let m : ℝ := ((-c₃) / (2 * c₂)) ^ (1 / s)
  have hm_pos : 0 < m := Real.rpow_pos_of_pos hnum _
  have hm_pow : m ^ s = (-c₃) / (2 * c₂) := by
    dsimp [m]
    rw [← Real.rpow_mul hnum.le, one_div_mul_cancel hs0.ne', Real.rpow_one]
  have hnonneg := hG.nonneg_of_lt_one hs1 hm_pos.le
  rw [powerOffsetFun_of_ne_zero hm_pos.ne', hm_pow] at hnonneg
  have hval : c₂ * ((-c₃) / (2 * c₂)) + c₃ = c₃ / 2 := by
    field_simp [hc₂.ne']; ring
  linarith

/-- Pinheiro's bent-chord interpolant on `[a, b]`:
`((b - x) / (b - a)) ^ s * G a + ((x - a) / (b - a)) ^ s * G b`. -/
@[expose] noncomputable def sConvexBentChord (s : ℝ) (G : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  ((b - x) / (b - a)) ^ s * G a + ((x - a) / (b - a)) ^ s * G b

/-- Definitional unfolding of `sConvexBentChord`. -/
theorem sConvexBentChord_def (s : ℝ) (G : ℝ → ℝ) (a b x : ℝ) :
    sConvexBentChord s G a b x =
      ((b - x) / (b - a)) ^ s * G a + ((x - a) / (b - a)) ^ s * G b :=
  rfl

/-- On `[a, b]` (`a < b`), an `s`-convex function `G` satisfies `G x ≤ sConvexBentChord s G a b x`
for all `x ∈ [a, b]`. -/
theorem IsSConvexSecondOn.le_sConvexBentChord {s : ℝ} {V : Set ℝ} {G : ℝ → ℝ}
    (hG : IsSConvexSecondOn s V G) {a b x : ℝ} (ha : a ∈ V) (hb : b ∈ V) (hab : a < b)
    (hx : x ∈ Icc a b) :
    G x ≤ sConvexBentChord s G a b x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let ζ₁ : ℝ := (b - x) / (b - a)
  let ζ₂ : ℝ := (x - a) / (b - a)
  have hζ₁ : 0 ≤ ζ₁ := div_nonneg (sub_nonneg.mpr hx.2) hba.le
  have hζ₂ : 0 ≤ ζ₂ := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have hsum : ζ₁ + ζ₂ = 1 := by
    dsimp [ζ₁, ζ₂]; rw [← add_div, sub_add_sub_cancel, div_self hba.ne']
  have harg : ζ₁ * a + ζ₂ * b = x := by
    dsimp [ζ₁, ζ₂]; field_simp [hba.ne']; ring
  have hineq := hG.2.2.2 ha hb hζ₁ hζ₂ hsum
  rwa [harg] at hineq

end SConvexSecond

/-! ### 4. s-Godunova–Levin Functions and Nested Inclusion Chain -/

section SGodunovaLevin

/-- A nonnegative function `G : ℝ → ℝ` is an `s`-Godunova–Levin function on `V ⊆ ℝ`
(`G ∈ Q_{s₂}(V)`, `0 ≤ s ≤ 1`) if
`G (ζ * m₁ + (1 - ζ) * m₂) ≤ (1 / ζ ^ s) * G m₁ + (1 / (1 - ζ) ^ s) * G m₂` for all `m₁, m₂ ∈ V`
and `ζ ∈ (0, 1)`. -/
@[expose] def IsSGodunovaLevinOn (s : ℝ) (V : Set ℝ) (G : ℝ → ℝ) : Prop :=
  0 ≤ s ∧ s ≤ 1 ∧ (∀ x ∈ V, 0 ≤ G x) ∧
    ∀ ⦃m₁⦄, m₁ ∈ V → ∀ ⦃m₂⦄, m₂ ∈ V → ∀ ⦃ζ : ℝ⦄, ζ ∈ Ioo (0 : ℝ) 1 →
      G (ζ * m₁ + (1 - ζ) * m₂) ≤ (1 / ζ ^ s) * G m₁ + (1 / (1 - ζ) ^ s) * G m₂

/-- Characterization of `IsSGodunovaLevinOn`. -/
theorem isSGodunovaLevinOn_iff {s : ℝ} {V : Set ℝ} {G : ℝ → ℝ} :
    IsSGodunovaLevinOn s V G ↔
      0 ≤ s ∧ s ≤ 1 ∧ (∀ x ∈ V, 0 ≤ G x) ∧
        ∀ ⦃m₁⦄, m₁ ∈ V → ∀ ⦃m₂⦄, m₂ ∈ V → ∀ ⦃ζ : ℝ⦄, ζ ∈ Ioo (0 : ℝ) 1 →
          G (ζ * m₁ + (1 - ζ) * m₂) ≤ (1 / ζ ^ s) * G m₁ + (1 / (1 - ζ) ^ s) * G m₂ :=
  Iff.rfl

/-- At `s = 0`, `s`-Godunova–Levin functions on `V` coincide with `P`-functions
(`Q₀(V) = P(V)`). -/
theorem isSGodunovaLevinOn_zero_iff_isPFunctionOn {V : Set ℝ} {G : ℝ → ℝ} :
    IsSGodunovaLevinOn 0 V G ↔ IsPFunctionOn V G := by
  refine ⟨fun hG ↦ ⟨hG.2.2.1, fun m₁ hm₁ m₂ hm₂ ζ hζ ↦ ?_⟩,
    fun hG ↦ ⟨le_rfl, zero_le_one, hG.1, fun m₁ hm₁ m₂ hm₂ ζ hζ ↦ ?_⟩⟩
  · rcases eq_or_lt_of_le hζ.1 with rfl | h0
    · simp only [zero_mul, sub_zero, one_mul, zero_add]
      linarith [hG.2.2.1 m₁ hm₁]
    · rcases eq_or_lt_of_le hζ.2 with rfl | h1
      · simp only [one_mul, sub_self, zero_mul, add_zero]
        linarith [hG.2.2.1 m₂ hm₂]
      · simpa [Real.rpow_zero] using hG.2.2.2 hm₁ hm₂ ⟨h0, h1⟩
  · simpa [Real.rpow_zero] using hG.2 hm₁ hm₂ ⟨hζ.1.le, hζ.2.le⟩

/-- At `s = 1`, `s`-Godunova–Levin functions coincide with Godunova–Levin functions
(`Q₁(V) = Q(V)`). -/
theorem isSGodunovaLevinOn_one_iff_isGodunovaLevinOn {V : Set ℝ} {G : ℝ → ℝ} :
    IsSGodunovaLevinOn 1 V G ↔ IsGodunovaLevinOn V G := by
  refine ⟨fun hG ↦ ⟨hG.2.2.1, fun m₁ hm₁ m₂ hm₂ ζ hζ ↦ ?_⟩,
    fun hG ↦ ⟨zero_le_one, le_rfl, hG.1, fun m₁ hm₁ m₂ hm₂ ζ hζ ↦ ?_⟩⟩
  · simpa [Real.rpow_one] using hG.2.2.2 hm₁ hm₂ hζ
  · simpa [Real.rpow_one] using hG.2 hm₁ hm₂ hζ

/-- Monotonicity in the exponent `s`: for `0 ≤ s₁ ≤ s₂ ≤ 1`, `Q_{s₁}(V) ⊆ Q_{s₂}(V)`. -/
theorem IsSGodunovaLevinOn.mono {s₁ s₂ : ℝ} {V : Set ℝ} {G : ℝ → ℝ}
    (hG : IsSGodunovaLevinOn s₁ V G) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) :
    IsSGodunovaLevinOn s₂ V G := by
  refine ⟨hG.1.trans hs₁₂, hs₂, hG.2.2.1, fun m₁ hm₁ m₂ hm₂ ζ hζ ↦ ?_⟩
  have h1 : ζ ^ s₂ ≤ ζ ^ s₁ := Real.rpow_le_rpow_of_exponent_ge hζ.1 hζ.2.le hs₁₂
  have h2 : (1 - ζ) ^ s₂ ≤ (1 - ζ) ^ s₁ :=
    Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hζ.2) (by linarith [hζ.1]) hs₁₂
  have hd1 : 1 / ζ ^ s₁ ≤ 1 / ζ ^ s₂ :=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hζ.1 _) h1
  have hd2 : 1 / (1 - ζ) ^ s₁ ≤ 1 / (1 - ζ) ^ s₂ :=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos (sub_pos.mpr hζ.2) _) h2
  calc
    G (ζ * m₁ + (1 - ζ) * m₂) ≤ (1 / ζ ^ s₁) * G m₁ + (1 / (1 - ζ) ^ s₁) * G m₂ :=
      hG.2.2.2 hm₁ hm₂ hζ
    _ ≤ (1 / ζ ^ s₂) * G m₁ + (1 / (1 - ζ) ^ s₂) * G m₂ :=
      add_le_add (mul_le_mul_of_nonneg_right hd1 (hG.2.2.1 m₁ hm₁))
        (mul_le_mul_of_nonneg_right hd2 (hG.2.2.1 m₂ hm₂))

end SGodunovaLevin

/-! ### 5. Yang's Fractal Real Line `ℝ^α` and Generalized s-Convexity (`GK_s^2`) -/

section FractalConvexity

/-- Yang's fractal real line `ℝ^α` (`0 < α ≤ 1`): elements represent `a ^ α` for `a ∈ ℝ` and form
an ordered ring isomorphic to `ℝ` via `FractalReal.ofReal` and `FractalReal.toReal`, with addition
`a ^ α + b ^ α = (a + b) ^ α` and multiplication `a ^ α * b ^ α = (a * b) ^ α`. -/
@[ext]
structure FractalReal (α : ℝ) where
  /-- Underlying real coordinate `a` representing the fractal number `a ^ α`. -/
  toReal : ℝ

namespace FractalReal

/-- Canonical embedding `a ↦ a ^ α` of `ℝ` into `FractalReal α`. -/
@[expose] def ofReal (α : ℝ) (a : ℝ) : FractalReal α := ⟨a⟩

/-- Projecting `ofReal α a` to `ℝ` recovers `a`. -/
@[simp] theorem toReal_ofReal (α a : ℝ) : (ofReal α a).toReal = a := rfl

/-- Embedding `x.toReal` back into `FractalReal α` recovers `x`. -/
@[simp] theorem ofReal_toReal {α : ℝ} (x : FractalReal α) : ofReal α x.toReal = x := rfl

instance (α : ℝ) : Zero (FractalReal α) := ⟨⟨0⟩⟩

instance (α : ℝ) : Inhabited (FractalReal α) := ⟨0⟩

instance (α : ℝ) : One (FractalReal α) := ⟨⟨1⟩⟩

instance (α : ℝ) : Add (FractalReal α) := ⟨fun x y ↦ ⟨x.toReal + y.toReal⟩⟩

instance (α : ℝ) : Neg (FractalReal α) := ⟨fun x ↦ ⟨-x.toReal⟩⟩

instance (α : ℝ) : Sub (FractalReal α) := ⟨fun x y ↦ ⟨x.toReal - y.toReal⟩⟩

instance (α : ℝ) : Mul (FractalReal α) := ⟨fun x y ↦ ⟨x.toReal * y.toReal⟩⟩

instance (α : ℝ) : LE (FractalReal α) := ⟨fun x y ↦ x.toReal ≤ y.toReal⟩

instance (α : ℝ) : LT (FractalReal α) := ⟨fun x y ↦ x.toReal < y.toReal⟩

/-- Real coordinate of `0 : FractalReal α`. -/
@[simp] theorem zero_toReal (α : ℝ) : (0 : FractalReal α).toReal = 0 := rfl

/-- Real coordinate of `1 : FractalReal α`. -/
@[simp] theorem one_toReal (α : ℝ) : (1 : FractalReal α).toReal = 1 := rfl

/-- Real coordinate of `x + y` in `FractalReal α`. -/
@[simp] theorem add_toReal {α : ℝ} (x y : FractalReal α) :
    (x + y).toReal = x.toReal + y.toReal := rfl

/-- Real coordinate of `-x` in `FractalReal α`. -/
@[simp] theorem neg_toReal {α : ℝ} (x : FractalReal α) : (-x).toReal = -x.toReal := rfl

/-- Real coordinate of `x - y` in `FractalReal α`. -/
@[simp] theorem sub_toReal {α : ℝ} (x y : FractalReal α) :
    (x - y).toReal = x.toReal - y.toReal := rfl

/-- Real coordinate of `x * y` in `FractalReal α`. -/
@[simp] theorem mul_toReal {α : ℝ} (x y : FractalReal α) :
    (x * y).toReal = x.toReal * y.toReal := rfl

/-- Order `≤` on `FractalReal α` in terms of `toReal`. -/
@[simp] theorem le_iff_toReal {α : ℝ} (x y : FractalReal α) : x ≤ y ↔ x.toReal ≤ y.toReal := Iff.rfl

/-- Strict order `<` on `FractalReal α` in terms of `toReal`. -/
@[simp] theorem lt_iff_toReal {α : ℝ} (x y : FractalReal α) : x < y ↔ x.toReal < y.toReal := Iff.rfl

end FractalReal

/-- A fractal-valued function `G : ℝ → FractalReal α` (`0 < α ≤ 1`) is generalized convex on
`V ⊆ ℝ` if `G (ζ * m₁ + (1 - ζ) * m₂) ≤ ofReal α ζ * G m₁ + ofReal α (1 - ζ) * G m₂` for all
`m₁, m₂ ∈ V` and `ζ ∈ [0, 1]`. -/
@[expose] def IsFractalConvexOn (α : ℝ) (V : Set ℝ) (G : ℝ → FractalReal α) : Prop :=
  0 < α ∧ α ≤ 1 ∧
    ∀ ⦃m₁⦄, m₁ ∈ V → ∀ ⦃m₂⦄, m₂ ∈ V → ∀ ⦃ζ : ℝ⦄, ζ ∈ Icc (0 : ℝ) 1 →
      G (ζ * m₁ + (1 - ζ) * m₂) ≤
        FractalReal.ofReal α ζ * G m₁ + FractalReal.ofReal α (1 - ζ) * G m₂

/-- Characterization of `IsFractalConvexOn`. -/
theorem isFractalConvexOn_iff {α : ℝ} {V : Set ℝ} {G : ℝ → FractalReal α} :
    IsFractalConvexOn α V G ↔
      0 < α ∧ α ≤ 1 ∧
        ∀ ⦃m₁⦄, m₁ ∈ V → ∀ ⦃m₂⦄, m₂ ∈ V → ∀ ⦃ζ : ℝ⦄, ζ ∈ Icc (0 : ℝ) 1 →
          G (ζ * m₁ + (1 - ζ) * m₂) ≤
            FractalReal.ofReal α ζ * G m₁ + FractalReal.ofReal α (1 - ζ) * G m₂ :=
  Iff.rfl

/-- `IsFractalConvexOn α V G` on a convex set `V` is equivalent to `ConvexOn ℝ V (toReal ∘ G)`. -/
theorem isFractalConvexOn_iff_convexOn {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {V : Set ℝ} (hV : _root_.Convex ℝ V) {G : ℝ → FractalReal α} :
    IsFractalConvexOn α V G ↔ _root_.ConvexOn ℝ V (fun x ↦ (G x).toReal) := by
  rw [isFractalConvexOn_iff, convexOn_iff_interval_ineq hV]
  simp only [FractalReal.le_iff_toReal, FractalReal.add_toReal, FractalReal.mul_toReal,
    FractalReal.toReal_ofReal]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hα0, hα1, h⟩⟩

/-- A fractal-valued function `G : ℝ → FractalReal α` (`0 < α ≤ 1`) is generalized `s`-convex in
the second sense on `V ⊆ [0, ∞)` (`G ∈ GK_s^2`, `0 < s ≤ 1`) if
`G (ζ₁ * m₁ + ζ₂ * m₂) ≤ ofReal α (ζ₁ ^ s) * G m₁ + ofReal α (ζ₂ ^ s) * G m₂` for all `m₁, m₂ ∈ V`
and `ζ₁, ζ₂ ≥ 0` with `ζ₁ + ζ₂ = 1`. -/
@[expose] def IsFractalSConvexSecondOn (α s : ℝ) (V : Set ℝ) (G : ℝ → FractalReal α) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 0 < s ∧ s ≤ 1 ∧ V ⊆ Ici (0 : ℝ) ∧
    ∀ ⦃m₁⦄, m₁ ∈ V → ∀ ⦃m₂⦄, m₂ ∈ V → ∀ ⦃ζ₁ ζ₂ : ℝ⦄, 0 ≤ ζ₁ → 0 ≤ ζ₂ → ζ₁ + ζ₂ = 1 →
      G (ζ₁ * m₁ + ζ₂ * m₂) ≤
        FractalReal.ofReal α (ζ₁ ^ s) * G m₁ + FractalReal.ofReal α (ζ₂ ^ s) * G m₂

/-- Characterization of `IsFractalSConvexSecondOn`. -/
theorem isFractalSConvexSecondOn_iff {α s : ℝ} {V : Set ℝ} {G : ℝ → FractalReal α} :
    IsFractalSConvexSecondOn α s V G ↔
      0 < α ∧ α ≤ 1 ∧ 0 < s ∧ s ≤ 1 ∧ V ⊆ Ici (0 : ℝ) ∧
        ∀ ⦃m₁⦄, m₁ ∈ V → ∀ ⦃m₂⦄, m₂ ∈ V → ∀ ⦃ζ₁ ζ₂ : ℝ⦄, 0 ≤ ζ₁ → 0 ≤ ζ₂ → ζ₁ + ζ₂ = 1 →
          G (ζ₁ * m₁ + ζ₂ * m₂) ≤
            FractalReal.ofReal α (ζ₁ ^ s) * G m₁ + FractalReal.ofReal α (ζ₂ ^ s) * G m₂ :=
  Iff.rfl

/-- `IsFractalSConvexSecondOn α s V G` is equivalent to `IsSConvexSecondOn s V (toReal ∘ G)`. -/
theorem isFractalSConvexSecondOn_iff_isSConvexSecondOn {α s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {V : Set ℝ} {G : ℝ → FractalReal α} :
    IsFractalSConvexSecondOn α s V G ↔ IsSConvexSecondOn s V (fun x ↦ (G x).toReal) := by
  rw [isFractalSConvexSecondOn_iff, isSConvexSecondOn_iff]
  simp only [FractalReal.le_iff_toReal, FractalReal.add_toReal, FractalReal.mul_toReal,
    FractalReal.toReal_ofReal]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hα0, hα1, h⟩⟩

/-- Mo et al. sub-convex characterization for `GK_s^2`: `G ∈ GK_s^2` on `[0, ∞)` with `0 < s < 1`
extends to `ζ₁ + ζ₂ ≤ 1` (and `ζ₁ + ζ₂ < 1`) if and only if `G 0 = 0`. -/
theorem IsFractalSConvexSecondOn.subconvex_iff_apply_zero_eq_zero {α s : ℝ}
    {G : ℝ → FractalReal α} (hG : IsFractalSConvexSecondOn α s (Ici (0 : ℝ)) G) (hs1 : s < 1) :
    (∀ ⦃m₁⦄, 0 ≤ m₁ → ∀ ⦃m₂⦄, 0 ≤ m₂ → ∀ ⦃ζ₁ ζ₂ : ℝ⦄, 0 ≤ ζ₁ → 0 ≤ ζ₂ → ζ₁ + ζ₂ ≤ 1 →
      G (ζ₁ * m₁ + ζ₂ * m₂) ≤
        FractalReal.ofReal α (ζ₁ ^ s) * G m₁ + FractalReal.ofReal α (ζ₂ ^ s) * G m₂) ↔
      G 0 = 0 := by
  have hG' : IsSConvexSecondOn s (Ici (0 : ℝ)) (fun x ↦ (G x).toReal) :=
    (isFractalSConvexSecondOn_iff_isSConvexSecondOn hG.1 hG.2.1).mp hG
  have hiff := hG'.subconvex_iff_apply_zero_eq_zero hs1
  simp only [FractalReal.le_iff_toReal, FractalReal.add_toReal, FractalReal.mul_toReal,
    FractalReal.toReal_ofReal, FractalReal.ext_iff, FractalReal.zero_toReal]
  exact hiff

/-- Mo et al. nonnegativity theorem for `GK_s^2`: if `0 < s < 1` and `G ∈ GK_s^2` on `[0, ∞)`, then
`0 ≤ G x` for all `x ≥ 0`. -/
theorem IsFractalSConvexSecondOn.nonneg_of_lt_one {α s : ℝ} {G : ℝ → FractalReal α}
    (hG : IsFractalSConvexSecondOn α s (Ici (0 : ℝ)) G) (hs1 : s < 1) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ G x := by
  have hG' : IsSConvexSecondOn s (Ici (0 : ℝ)) (fun y ↦ (G y).toReal) :=
    (isFractalSConvexSecondOn_iff_isSConvexSecondOn hG.1 hG.2.1).mp hG
  exact hG'.nonneg_of_lt_one hs1 hx

/-- Exponent monotonicity for `GK_s^2` up to `s₂ ≤ 1` when `G` is nonnegative on `V`. -/
theorem IsFractalSConvexSecondOn.mono_exponent_of_nonneg {α s₁ s₂ : ℝ} {V : Set ℝ}
    {G : ℝ → FractalReal α} (hG : IsFractalSConvexSecondOn α s₂ V G)
    (hs₁0 : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) (hnonneg : ∀ x ∈ V, 0 ≤ G x) :
    IsFractalSConvexSecondOn α s₁ V G := by
  refine ⟨hG.1, hG.2.1, hs₁0, hs₁₂.trans hG.2.2.2.1, hG.2.2.2.2.1,
    fun m₁ hm₁ m₂ hm₂ ζ₁ ζ₂ hζ₁ hζ₂ hζ ↦ ?_⟩
  simp only [FractalReal.le_iff_toReal, FractalReal.add_toReal, FractalReal.mul_toReal,
    FractalReal.toReal_ofReal]
  have hpow1 : ζ₁ ^ s₂ ≤ ζ₁ ^ s₁ :=
    rpow_le_rpow_of_exponent_ge_of_nonneg hζ₁ (by linarith) hs₁0 hs₁₂
  have hpow2 : ζ₂ ^ s₂ ≤ ζ₂ ^ s₁ :=
    rpow_le_rpow_of_exponent_ge_of_nonneg hζ₂ (by linarith) hs₁0 hs₁₂
  calc
    (G (ζ₁ * m₁ + ζ₂ * m₂)).toReal
        ≤ ζ₁ ^ s₂ * (G m₁).toReal + ζ₂ ^ s₂ * (G m₂).toReal :=
      hG.2.2.2.2.2 hm₁ hm₂ hζ₁ hζ₂ hζ
    _ ≤ ζ₁ ^ s₁ * (G m₁).toReal + ζ₂ ^ s₁ * (G m₂).toReal :=
      add_le_add (mul_le_mul_of_nonneg_right hpow1 (hnonneg m₁ hm₁))
        (mul_le_mul_of_nonneg_right hpow2 (hnonneg m₂ hm₂))

/-- Mo et al. exponent monotonicity theorem for `GK_s^2`: if `0 < s₁ ≤ s₂ < 1` and
`G ∈ GK_{s₂}^2` on `[0, ∞)`, then `G ∈ GK_{s₁}^2`. (When `s₂ = 1`, nonnegativity of `G` is also
required; see `IsFractalSConvexSecondOn.mono_exponent_of_nonneg`.) -/
theorem IsFractalSConvexSecondOn.mono_exponent {α s₁ s₂ : ℝ} {G : ℝ → FractalReal α}
    (hG : IsFractalSConvexSecondOn α s₂ (Ici (0 : ℝ)) G) (hs₁0 : 0 < s₁) (hs₁₂ : s₁ ≤ s₂)
    (hs₂1 : s₂ < 1) :
    IsFractalSConvexSecondOn α s₁ (Ici (0 : ℝ)) G :=
  hG.mono_exponent_of_nonneg hs₁0 hs₁₂ (fun _ hx ↦ hG.nonneg_of_lt_one hs₂1 hx)

/-- Fractal power-offset family `G m = ofReal α (powerOffsetFun s a₁ a₂ a₃ m)` belongs to
`GK_s^2` on `[0, ∞)` when `0 ≤ a₂` and `0 ≤ a₃ ≤ a₁`. -/
theorem fractalSConvexSecond_power_offset_mem {α s a₁ a₂ a₃ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hs0 : 0 < s) (hs1 : s < 1) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₃₁ : a₃ ≤ a₁) :
    IsFractalSConvexSecondOn α s (Ici (0 : ℝ))
      (fun m ↦ FractalReal.ofReal α (powerOffsetFun s a₁ a₂ a₃ m)) :=
  (isFractalSConvexSecondOn_iff_isSConvexSecondOn hα0 hα1).mpr
    (sConvexSecond_power_offset_mem hs0 hs1 ha₂ ha₃ ha₃₁)

/-- Negative sharpness branch for the fractal power-offset family: when `0 < a₂` and `a₃ < 0`,
`G m = ofReal α (powerOffsetFun s a₁ a₂ a₃ m)` fails to belong to `GK_s^2` on `[0, ∞)`. -/
theorem not_fractalSConvexSecond_power_offset_of_neg {α s a₁ a₂ a₃ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hs0 : 0 < s) (hs1 : s < 1) (ha₂ : 0 < a₂) (ha₃ : a₃ < 0) :
    ¬ IsFractalSConvexSecondOn α s (Ici (0 : ℝ))
      (fun m ↦ FractalReal.ofReal α (powerOffsetFun s a₁ a₂ a₃ m)) := by
  intro hG
  exact not_sConvexSecond_power_offset_of_neg hs0 hs1 ha₂ ha₃
    ((isFractalSConvexSecondOn_iff_isSConvexSecondOn hα0 hα1).mp hG)

end FractalConvexity

end Convex

end PaperLib
