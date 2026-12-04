/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.Dual

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Quasar-Convex Functions and Convex Subgradients on Real Normed Spaces

Reusable foundations for `γ`-quasar-convex and star-convex minimization and finite-maxima convex
subgradient calculus on arbitrary real normed vector spaces.

## Main definitions

- `PaperLib.Optimization.IsSubgradQuasarConvexOn`: `γ`-quasar-convexity (`0 < γ ≤ 1`,
  `xStar ∈ Q`, `IsMinOn f Q xStar`, and `f x + (1 / γ) * gradF x (xStar - x) ≤ f xStar` on `Q`).
- `PaperLib.Optimization.IsStarConvexOn`: star-convexity on `Q` at `xStar`, defined as
  `1`-quasar-convexity.
- `PaperLib.Optimization.IsConvexSubgradOn`: convex subgradient selections on `Q`.

## Main results

- `PaperLib.Optimization.IsSubgradQuasarConvexOn.tangent_le`: tangent inequality
  `f x + (1 / γ) * gradF x (xStar - x) ≤ f xStar`.
- `PaperLib.Optimization.IsSubgradQuasarConvexOn.sub_le_pairing`: dual-pairing rearrangement
  `γ * (f x - f xStar) ≤ gradF x (x - xStar)`.
- `PaperLib.Optimization.IsSubgradQuasarConvexOn.eq_of_grad_eq_zero`: every stationary point
  attains the global minimum value `f xStar`.
- `PaperLib.Optimization.IsConvexSubgradOn.convexOn`,
  `PaperLib.Optimization.IsConvexSubgradOn.isSubgradQuasarConvexOn`, and
  `PaperLib.Optimization.IsConvexSubgradOn.isStarConvexOn`: convexity bridges via convex
  subgradient selections.
- `PaperLib.Optimization.convexOn_finset_sup'`,
  `PaperLib.Optimization.isConvexSubgradOn_finset_sup'`, and
  `PaperLib.Optimization.abs_finset_sup'_sub_le`: preservation of convexity, active-index
  subgradients, and pairwise Lipschitz bounds under finite pointwise maxima.
- `PaperLib.Optimization.isSubgradQuasarConvexOn_div_one_add_sq`: explicit globally `1`-Lipschitz
  `(1 / 2)`-quasar-convex function on `Set.Icc (-1 : ℝ) 1` that is non-convex.

## References

- Moritz Hardt, Tengyu Ma, and Benjamin Recht, *Gradient Descent Learns Linear Dynamical Systems*,
  Journal of Machine Learning Research 19 (2018), no. 29, 1–44.
- R. Tyrrell Rockafellar, *Convex Analysis*, Princeton Mathematical Series, vol. 28,
  Princeton University Press, 1970, DOI: 10.1515/9781400873173.
- Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer Optimization and Its
  Applications, vol. 137, Springer, 2018, DOI: 10.1007/978-3-319-91578-4.
-/

public section

namespace PaperLib.Optimization

section QuasarConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Quasar-convexity and star-convexity -/

/-- A function `f : E → ℝ` is `γ`-quasar-convex on `Q : Set E` with respect to a dual vector
field `gradF : E → StrongDual ℝ E` at `xStar` when `0 < γ ≤ 1`, `xStar ∈ Q`, `IsMinOn f Q xStar`,
and `f x + (1 / γ) * gradF x (xStar - x) ≤ f xStar` for all `x ∈ Q`. -/
def IsSubgradQuasarConvexOn (Q : Set E) (γ : ℝ) (f : E → ℝ) (gradF : E → StrongDual ℝ E)
    (xStar : E) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧ xStar ∈ Q ∧ IsMinOn f Q xStar ∧
    ∀ x ∈ Q, f x + (1 / γ) * gradF x (xStar - x) ≤ f xStar

/-- Definitional unfolding of `PaperLib.Optimization.IsSubgradQuasarConvexOn`. -/
theorem isSubgradQuasarConvexOn_def (Q : Set E) (γ : ℝ) (f : E → ℝ) (gradF : E → StrongDual ℝ E)
    (xStar : E) :
    IsSubgradQuasarConvexOn Q γ f gradF xStar =
      (0 < γ ∧ γ ≤ 1 ∧ xStar ∈ Q ∧ IsMinOn f Q xStar ∧
        ∀ x ∈ Q, f x + (1 / γ) * gradF x (xStar - x) ≤ f xStar) := by
  rfl

/-- Characterization of `PaperLib.Optimization.IsSubgradQuasarConvexOn`. -/
theorem isSubgradQuasarConvexOn_iff {Q : Set E} {γ : ℝ} {f : E → ℝ} {gradF : E → StrongDual ℝ E}
    {xStar : E} :
    IsSubgradQuasarConvexOn Q γ f gradF xStar ↔
      0 < γ ∧ γ ≤ 1 ∧ xStar ∈ Q ∧ IsMinOn f Q xStar ∧
        ∀ x ∈ Q, f x + (1 / γ) * gradF x (xStar - x) ≤ f xStar := by
  rfl

/-- Positivity of the quasar-convexity parameter `γ`. -/
theorem IsSubgradQuasarConvexOn.pos {Q : Set E} {γ : ℝ} {f : E → ℝ} {gradF : E → StrongDual ℝ E}
    {xStar : E} (h : IsSubgradQuasarConvexOn Q γ f gradF xStar) : 0 < γ :=
  h.1

/-- Upper bound `γ ≤ 1` on the quasar-convexity parameter. -/
theorem IsSubgradQuasarConvexOn.le_one {Q : Set E} {γ : ℝ} {f : E → ℝ} {gradF : E → StrongDual ℝ E}
    {xStar : E} (h : IsSubgradQuasarConvexOn Q γ f gradF xStar) : γ ≤ 1 :=
  h.2.1

/-- Domain membership of the reference minimizer `xStar`. -/
theorem IsSubgradQuasarConvexOn.mem {Q : Set E} {γ : ℝ} {f : E → ℝ} {gradF : E → StrongDual ℝ E}
    {xStar : E} (h : IsSubgradQuasarConvexOn Q γ f gradF xStar) : xStar ∈ Q :=
  h.2.2.1

/-- Global minimality of `xStar` on `Q` from quasar-convexity. -/
theorem IsSubgradQuasarConvexOn.isMinOn {Q : Set E} {γ : ℝ} {f : E → ℝ} {gradF : E → StrongDual ℝ E}
    {xStar : E} (h : IsSubgradQuasarConvexOn Q γ f gradF xStar) : IsMinOn f Q xStar :=
  h.2.2.2.1

/-- Tangent inequality `f x + (1 / γ) * gradF x (xStar - x) ≤ f xStar` for `x ∈ Q`. -/
theorem IsSubgradQuasarConvexOn.tangent_le {Q : Set E} {γ : ℝ} {f : E → ℝ}
    {gradF : E → StrongDual ℝ E} {xStar : E} (h : IsSubgradQuasarConvexOn Q γ f gradF xStar)
    {x : E} (hx : x ∈ Q) :
    f x + (1 / γ) * gradF x (xStar - x) ≤ f xStar :=
  h.2.2.2.2 x hx

/-- Dual-pairing form of quasar-convexity: `γ * (f x - f xStar) ≤ gradF x (x - xStar)` for
all `x ∈ Q`. -/
theorem IsSubgradQuasarConvexOn.sub_le_pairing {Q : Set E} {γ : ℝ} {f : E → ℝ}
    {gradF : E → StrongDual ℝ E} {xStar : E} (h : IsSubgradQuasarConvexOn Q γ f gradF xStar) {x : E}
    (hx : x ∈ Q) :
    γ * (f x - f xStar) ≤ gradF x (x - xStar) := by
  have htan := h.tangent_le hx
  have hγ : 0 < γ := h.pos
  have hmul := mul_le_mul_of_nonneg_left htan hγ.le
  have hneg : xStar - x = -(x - xStar) := by abel
  rw [mul_add, ← mul_assoc, mul_one_div_cancel hγ.ne', one_mul, hneg, map_neg] at hmul
  linarith

/-- Any stationary point `x ∈ Q` (`gradF x = 0`) of a quasar-convex function attains the
minimum value `f xStar`. -/
theorem IsSubgradQuasarConvexOn.eq_of_grad_eq_zero {Q : Set E} {γ : ℝ} {f : E → ℝ}
    {gradF : E → StrongDual ℝ E} {xStar : E} (h : IsSubgradQuasarConvexOn Q γ f gradF xStar) {x : E}
    (hx : x ∈ Q) (hgrad : gradF x = 0) :
    f x = f xStar := by
  have htan := h.tangent_le hx
  rw [hgrad, zero_apply, mul_zero, add_zero] at htan
  exact le_antisymm htan (h.isMinOn hx)

/-- Star-convexity on `Q` at `xStar`, defined as `1`-quasar-convexity. -/
def IsStarConvexOn (Q : Set E) (f : E → ℝ) (gradF : E → StrongDual ℝ E) (xStar : E) :
    Prop :=
  IsSubgradQuasarConvexOn Q 1 f gradF xStar

/-- Definitional unfolding of `PaperLib.Optimization.IsStarConvexOn`. -/
theorem isStarConvexOn_def (Q : Set E) (f : E → ℝ) (gradF : E → StrongDual ℝ E) (xStar : E) :
    IsStarConvexOn Q f gradF xStar = IsSubgradQuasarConvexOn Q 1 f gradF xStar := by
  rfl

/-- Characterization of star-convexity `PaperLib.Optimization.IsStarConvexOn`. -/
theorem isStarConvexOn_iff {Q : Set E} {f : E → ℝ} {gradF : E → StrongDual ℝ E} {xStar : E} :
    IsStarConvexOn Q f gradF xStar ↔
      xStar ∈ Q ∧ IsMinOn f Q xStar ∧ ∀ x ∈ Q, f x + gradF x (xStar - x) ≤ f xStar := by
  rw [isStarConvexOn_def, isSubgradQuasarConvexOn_iff]
  simp only [zero_lt_one, le_refl, div_one, one_mul, true_and]

end QuasarConvex

section SubgradAndMax

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Convex subgradients and finite pointwise maxima -/

/-- A dual vector field `gradG : E → StrongDual ℝ E` is a convex subgradient selection for
`g : E → ℝ` on `Q : Set E` when `g x + gradG x (y - x) ≤ g y` for all `x, y ∈ Q`. -/
def IsConvexSubgradOn (Q : Set E) (g : E → ℝ) (gradG : E → StrongDual ℝ E) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, g x + gradG x (y - x) ≤ g y

/-- Definitional unfolding of `PaperLib.Optimization.IsConvexSubgradOn`. -/
theorem isConvexSubgradOn_def (Q : Set E) (g : E → ℝ) (gradG : E → StrongDual ℝ E) :
    IsConvexSubgradOn Q g gradG = ∀ x ∈ Q, ∀ y ∈ Q, g x + gradG x (y - x) ≤ g y := by
  rfl

/-- Characterization of `PaperLib.Optimization.IsConvexSubgradOn`. -/
theorem isConvexSubgradOn_iff {Q : Set E} {g : E → ℝ} {gradG : E → StrongDual ℝ E} :
    IsConvexSubgradOn Q g gradG ↔ ∀ x ∈ Q, ∀ y ∈ Q, g x + gradG x (y - x) ≤ g y := by
  rfl

/-- Tangent subgradient inequality `g x + gradG x (y - x) ≤ g y` at points `x, y ∈ Q`. -/
theorem IsConvexSubgradOn.le {Q : Set E} {g : E → ℝ} {gradG : E → StrongDual ℝ E}
    (hg : IsConvexSubgradOn Q g gradG) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) :
    g x + gradG x (y - x) ≤ g y :=
  hg x hx y hy

/-- If `Q` is convex and `f` admits a convex subgradient selection on `Q`, then `f` is convex on
`Q`. -/
theorem IsConvexSubgradOn.convexOn {Q : Set E} {f : E → ℝ} {gradF : E → StrongDual ℝ E}
    (hgrad : IsConvexSubgradOn Q f gradF) (hQ : Convex ℝ Q) :
    ConvexOn ℝ Q f := by
  refine ⟨hQ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set w : E := a • x + b • y
  have hw : w ∈ Q := hQ hx hy ha hb hab
  have h1 := hgrad.le hw hx
  have h2 := hgrad.le hw hy
  have hcomb : a • (x - w) + b • (y - w) = 0 := by
    calc
      a • (x - w) + b • (y - w) = (a • x + b • y) - (a + b) • w := by module
      _ = w - w := by rw [hab, one_smul]
      _ = 0 := sub_self w
  have hlin : a * gradF w (x - w) + b * gradF w (y - w) = 0 := by
    calc
      a * gradF w (x - w) + b * gradF w (y - w)
          = gradF w (a • (x - w) + b • (y - w)) := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      _ = 0 := by rw [hcomb, map_zero]
  have hfw : a * f w + b * f w = f w := by
    rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  have ha1 := mul_le_mul_of_nonneg_left h1 ha
  have hb1 := mul_le_mul_of_nonneg_left h2 hb
  linarith

/-- If `Q` is convex and `gradF` satisfies the convex subgradient inequality across `Q`, then `f`
is convex on `Q`. -/
theorem IsSubgradQuasarConvexOn.convexOn_of_forall {Q : Set E} {f : E → ℝ}
    {gradF : E → StrongDual ℝ E} (hQ : Convex ℝ Q)
    (hgrad : ∀ x ∈ Q, ∀ y ∈ Q, f x + gradF x (y - x) ≤ f y) :
    ConvexOn ℝ Q f :=
  IsConvexSubgradOn.convexOn hgrad hQ

/-- A function with a convex subgradient selection on `Q` and minimizer `xStar ∈ Q` is
`1`-quasar-convex at `xStar`. -/
theorem IsConvexSubgradOn.isSubgradQuasarConvexOn {Q : Set E} {f : E → ℝ}
    {gradF : E → StrongDual ℝ E} {xStar : E} (hgrad : IsConvexSubgradOn Q f gradF)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar) :
    IsSubgradQuasarConvexOn Q 1 f gradF xStar :=
  ⟨zero_lt_one, le_rfl, hxStar, hmin, fun x hx ↦ by
    simpa only [div_one, one_mul] using hgrad.le hx hxStar⟩

/-- A function with a convex subgradient selection on `Q` and minimizer `xStar ∈ Q` is
star-convex at `xStar`. -/
theorem IsConvexSubgradOn.isStarConvexOn {Q : Set E} {f : E → ℝ} {gradF : E → StrongDual ℝ E}
    {xStar : E} (hgrad : IsConvexSubgradOn Q f gradF) (hxStar : xStar ∈ Q)
    (hmin : IsMinOn f Q xStar) :
    IsStarConvexOn Q f gradF xStar :=
  hgrad.isSubgradQuasarConvexOn hxStar hmin

/-- A function with a convex subgradient selection on `Q` and minimizer `xStar ∈ Q` is
`1`-quasar-convex (star-convex) at `xStar`. -/
theorem ConvexOn.isSubgradQuasarConvexOn {Q : Set E} {f : E → ℝ} {gradF : E → StrongDual ℝ E}
    {xStar : E} (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar)
    (hgrad : ∀ x ∈ Q, ∀ y ∈ Q, f x + gradF x (y - x) ≤ f y) :
    IsSubgradQuasarConvexOn Q 1 f gradF xStar :=
  IsConvexSubgradOn.isSubgradQuasarConvexOn hgrad hxStar hmin

/-- Finite pointwise maximum of convex functions on `Q` is convex on `Q`. -/
theorem convexOn_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {Q : Set E}
    {g : ι → E → ℝ} (hg : ∀ i ∈ s, ConvexOn ℝ Q (g i)) :
    ConvexOn ℝ Q (fun x ↦ s.sup' hs (fun i ↦ g i x)) := by
  have hQ : Convex ℝ Q := by
    let ⟨i₀, hi₀⟩ := hs
    exact (hg i₀ hi₀).1
  refine ⟨hQ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [Finset.sup'_le_iff]
  intro i hi
  have hconv := (hg i hi).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  have hx_le : g i x ≤ s.sup' hs (fun j ↦ g j x) := Finset.le_sup' (fun j ↦ g j x) hi
  have hy_le : g i y ≤ s.sup' hs (fun j ↦ g j y) := Finset.le_sup' (fun j ↦ g j y) hi
  nlinarith

/-- Active-index subgradient selection for a finite pointwise maximum of functions admitting
convex subgradients on `Q`. -/
theorem isConvexSubgradOn_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {Q : Set E}
    {g : ι → E → ℝ} {gradG : ι → E → StrongDual ℝ E} {sel : E → ι}
    (hg : ∀ i ∈ s, IsConvexSubgradOn Q (g i) (gradG i))
    (hsel : ∀ x ∈ Q, sel x ∈ s ∧ g (sel x) x = s.sup' hs (fun i ↦ g i x)) :
    IsConvexSubgradOn Q (fun x ↦ s.sup' hs (fun i ↦ g i x)) (fun x ↦ gradG (sel x) x) := by
  intro x hx y hy
  obtain ⟨hsel_mem, hsel_eq⟩ := hsel x hx
  have hsub := hg (sel x) hsel_mem x hx y hy
  have hle : g (sel x) y ≤ s.sup' hs (fun i ↦ g i y) :=
    Finset.le_sup' (fun i ↦ g i y) hsel_mem
  linarith

omit [NormedSpace ℝ E] in
/-- Finite pointwise maximum preserves pairwise Lipschitz bounds on `Q` with constant
`s.sup' hs M`. -/
theorem abs_finset_sup'_sub_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {Q : Set E}
    {g : ι → E → ℝ} {M : ι → ℝ}
    (hg : ∀ i ∈ s, ∀ x ∈ Q, ∀ y ∈ Q, |g i x - g i y| ≤ M i * ‖x - y‖) :
    ∀ x ∈ Q, ∀ y ∈ Q,
      |s.sup' hs (fun i ↦ g i x) - s.sup' hs (fun i ↦ g i y)| ≤ (s.sup' hs M) * ‖x - y‖ := by
  have hle : ∀ u ∈ Q, ∀ v ∈ Q,
      s.sup' hs (fun i ↦ g i u) - s.sup' hs (fun i ↦ g i v) ≤ (s.sup' hs M) * ‖u - v‖ := by
    intro u hu v hv
    rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro i hi
    have hdiff := (abs_le.mp (hg i hi u hu v hv)).2
    have hv_le : g i v ≤ s.sup' hs (fun j ↦ g j v) := Finset.le_sup' (fun j ↦ g j v) hi
    have hM_le : M i * ‖u - v‖ ≤ s.sup' hs M * ‖u - v‖ :=
      mul_le_mul_of_nonneg_right (Finset.le_sup' M hi) (norm_nonneg (u - v))
    linarith
  intro x hx y hy
  rw [abs_sub_le_iff]
  exact ⟨hle x hx y hy, by simpa only [norm_sub_rev] using hle y hy x hx⟩

end SubgradAndMax

section Witness

/-! ### Positive non-convex quasar-convex separation witness -/

/-- Positive separation witness: `f x = x ^ 2 / (1 + x ^ 2)` on `Set.Icc (-1 : ℝ) 1` is
`(1 / 2)`-quasar-convex at `0` with Fréchet derivative
`gradF x = (2 * x / (1 + x ^ 2) ^ 2) • ContinuousLinearMap.id ℝ ℝ`, is globally `1`-Lipschitz
on `ℝ`, and fails to be convex on `Set.Icc (-1 : ℝ) 1`. -/
theorem isSubgradQuasarConvexOn_div_one_add_sq :
    let Q : Set ℝ := Set.Icc (-1) 1
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / (1 + x ^ 2)
    let gradF : ℝ → StrongDual ℝ ℝ :=
      fun x ↦ (2 * x / (1 + x ^ 2) ^ 2) • ContinuousLinearMap.id ℝ ℝ
    IsSubgradQuasarConvexOn Q (1 / 2) f gradF 0 ∧
      (∀ x : ℝ, HasFDerivAt f (gradF x) x ∧ fderiv ℝ f x = gradF x) ∧
      (∀ x y : ℝ, |f x - f y| ≤ |x - y|) ∧
      ¬ ConvexOn ℝ Q f := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, fun x _ ↦ ?_, fun x hx ↦ ?_⟩
    · change (0 : ℝ) ^ 2 / (1 + (0 : ℝ) ^ 2) ≤ x ^ 2 / (1 + x ^ 2)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      positivity
    · rw [Set.mem_Icc] at hx
      have hx2 : x ^ 2 ≤ 1 := by nlinarith
      have hden : 0 < (1 + x ^ 2) ^ 2 := by positivity
      simp only [one_div, inv_inv, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, zero_sub, zero_pow (by decide : 2 ≠ 0), zero_div]
      have hid : x ^ 2 / (1 + x ^ 2) + 2 * (2 * x / (1 + x ^ 2) ^ 2 * -x) =
          x ^ 2 * (x ^ 2 - 3) / (1 + x ^ 2) ^ 2 := by
        have h1 : 1 + x ^ 2 ≠ 0 := by positivity
        field_simp
        ring
      rw [hid]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x)
        (by linarith)) hden.le
  · intro x
    have hden : 1 + x ^ 2 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hden_d : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
    have hdiv := hnum.div hden_d hden
    have hderiv_eq : (2 * x * (1 + x ^ 2) - x ^ 2 * (2 * x)) / (1 + x ^ 2) ^ 2 =
        2 * x / (1 + x ^ 2) ^ 2 := by
      field_simp
      ring
    rw [hderiv_eq] at hdiv
    have hfderiv : HasFDerivAt (fun t : ℝ ↦ t ^ 2 / (1 + t ^ 2))
        ((2 * x / (1 + x ^ 2) ^ 2) • ContinuousLinearMap.id ℝ ℝ) x := by
      convert hdiv.hasFDerivAt using 1
      apply ContinuousLinearMap.ext_ring
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    exact ⟨hfderiv, hfderiv.fderiv⟩
  · intro x y
    have hden : 0 < (1 + x ^ 2) * (1 + y ^ 2) := by positivity
    have hid : x ^ 2 / (1 + x ^ 2) - y ^ 2 / (1 + y ^ 2) =
        (x - y) * ((x + y) / ((1 + x ^ 2) * (1 + y ^ 2))) := by
      have hx1 : 1 + x ^ 2 ≠ 0 := by positivity
      have hy1 : 1 + y ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    have hax : 2 * |x| ≤ 1 + x ^ 2 := by
      have hsq : 0 ≤ (1 - |x|) ^ 2 := sq_nonneg _
      have hxsq : |x| ^ 2 = x ^ 2 := sq_abs x
      linarith
    have hay : 2 * |y| ≤ 1 + y ^ 2 := by
      have hsq : 0 ≤ (1 - |y|) ^ 2 := sq_nonneg _
      have hysq : |y| ^ 2 = y ^ 2 := sq_abs y
      linarith
    have hx_ge : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
    have hy_ge : 1 ≤ 1 + y ^ 2 := by linarith [sq_nonneg y]
    have hxy_abs : |x + y| ≤ (1 + x ^ 2) * (1 + y ^ 2) := by
      have h1 : 2 * |x| ≤ (1 + x ^ 2) * (1 + y ^ 2) :=
        hax.trans (le_mul_of_one_le_right (by positivity) hy_ge)
      have h2 : 2 * |y| ≤ (1 + x ^ 2) * (1 + y ^ 2) :=
        hay.trans (le_mul_of_one_le_left (by positivity) hx_ge)
      linarith [abs_add_le x y]
    have hratio : |(x + y) / ((1 + x ^ 2) * (1 + y ^ 2))| ≤ 1 := by
      rw [abs_div, abs_of_pos hden, div_le_one hden]
      exact hxy_abs
    rw [hid, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hratio
  · intro hconv
    have h35 : (3 / 5 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hineq := hconv.2 h35 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hineq
    norm_num at hineq

end Witness

end PaperLib.Optimization
