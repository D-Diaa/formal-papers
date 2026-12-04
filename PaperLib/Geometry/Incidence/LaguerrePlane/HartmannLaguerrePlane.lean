module

public import PaperLib.Geometry.Incidence.LaguerrePlane.ElationDerivedAffine
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Hartmann's Real Piecewise-Parabola Non-Elation Laguerre Plane

This module constructs Hartmann's real piecewise-parabola Laguerre plane on
$(\mathbb{R} \cup \{\infty\}) \times \mathbb{R}$, proves differentiability of its piecewise
quadratic profile, verifies all Laguerre plane axioms and carrier nondegeneracy properties, and
proves that its kernel subgroup fails to act transitively on circles (providing a concrete
non-elation Laguerre plane).

## Main declarations

* `LaguerrePlane.nonElationCoeff`, `LaguerrePlane.nonElationQuad`,
  `LaguerrePlane.nonElationQuadDeriv`, `LaguerrePlane.hasDerivAt_nonElationQuad`,
  `LaguerrePlane.nonElationCircleEval`: piecewise slope and quadratic profile with global
  `HasDerivAt` bridge and circle evaluation on $\mathbb{R} \cup \{\infty\}$.
* `LaguerrePlane.nonElationLaguerrePlane`,
  `LaguerrePlane.isLaguerrePlane_nonElationLaguerrePlane`,
  `LaguerrePlane.not_nonElationLaguerrePlane_hasOrder`,
  `LaguerrePlane.nonElationLaguerrePlane_circleSet_injective`,
  `LaguerrePlane.nonElationLaguerrePlane_not_isElationLaguerrePlane`: Hartmann's real Laguerre
  plane, satisfaction of `LaguerrePlane.IsLaguerrePlane`, infinite order, circle-set injectivity,
  and refutation of `LaguerrePlane.IsElationLaguerrePlane`.
-/

@[expose] public section

section NonElationPiecewiseParabolaModel

namespace LaguerrePlane

/-- Piecewise slope function $\phi(a) = a$ ($a \ge 0$) and $2a$ ($a < 0$) in the Hartmann model. -/
noncomputable def nonElationCoeff (a : ℝ) : ℝ := if 0 ≤ a then a else 2 * a

lemma nonElationCoeff_def (a : ℝ) : nonElationCoeff a = if 0 ≤ a then a else 2 * a := rfl

@[simp, grind =] lemma nonElationCoeff_of_nonneg {a : ℝ} (ha : 0 ≤ a) : nonElationCoeff a = a := by
  simp [nonElationCoeff_def, ha]

@[simp, grind =] lemma nonElationCoeff_of_neg {a : ℝ} (ha : a < 0) : nonElationCoeff a = 2 * a := by
  simp [nonElationCoeff_def, ha.not_ge]

/-- The piecewise slope function `nonElationCoeff` is strictly monotonic. -/
lemma nonElationCoeff_strictMono : StrictMono nonElationCoeff := by
  intro a b hab; rw [nonElationCoeff_def, nonElationCoeff_def]; split_ifs <;> linarith

/-- Piecewise quadratic profile $F(a, x)$: $a x^2$ ($x \ge 0$) or $\phi(a)x^2$ ($x < 0$). -/
noncomputable def nonElationQuad (a x : ℝ) : ℝ :=
  (if 0 ≤ x then a else nonElationCoeff a) * x ^ 2

lemma nonElationQuad_def (a x : ℝ) :
    nonElationQuad a x = (if 0 ≤ x then a else nonElationCoeff a) * x ^ 2 := rfl

@[simp, grind =] lemma nonElationQuad_of_nonneg (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    nonElationQuad a x = a * x ^ 2 := by simp [nonElationQuad_def, hx]

@[simp, grind =] lemma nonElationQuad_of_neg (a : ℝ) {x : ℝ} (hx : x < 0) :
    nonElationQuad a x = nonElationCoeff a * x ^ 2 := by simp [nonElationQuad_def, hx.not_ge]

/-- Piecewise $x$-derivative $F_x(a, x)$ of `LaguerrePlane.nonElationQuad` at $x$. -/
noncomputable def nonElationQuadDeriv (a x : ℝ) : ℝ :=
  2 * (if 0 ≤ x then a else nonElationCoeff a) * x

lemma nonElationQuadDeriv_def (a x : ℝ) :
    nonElationQuadDeriv a x = 2 * (if 0 ≤ x then a else nonElationCoeff a) * x := rfl

@[simp, grind =] lemma nonElationQuadDeriv_of_nonneg (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    nonElationQuadDeriv a x = 2 * a * x := by simp [nonElationQuadDeriv_def, hx]

@[simp, grind =] lemma nonElationQuadDeriv_of_neg (a : ℝ) {x : ℝ} (hx : x < 0) :
    nonElationQuadDeriv a x = 2 * nonElationCoeff a * x := by
  simp [nonElationQuadDeriv_def, hx.not_ge]

/-- For every parameter $a \in \mathbb{R}$ and point $x \in \mathbb{R}$ (including $x = 0$),
`LaguerrePlane.nonElationQuad` has derivative `LaguerrePlane.nonElationQuadDeriv` at $x$. -/
theorem hasDerivAt_nonElationQuad (a x : ℝ) :
    HasDerivAt (nonElationQuad a) (nonElationQuadDeriv a x) x := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · have h : HasDerivAt (fun y : ℝ ↦ a * y ^ 2) (nonElationQuadDeriv a x) x := by
      simpa [nonElationQuadDeriv_def, hx.le, mul_comm, mul_left_comm, mul_assoc] using
        (hasDerivAt_pow 2 x).const_mul a
    exact h.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
      simp [(Set.mem_Ioi.mp hy).le])
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [nonElationQuadDeriv_def, le_refl, ↓reduceIte, mul_zero, zero_add,
      nonElationQuad_def, sq, sub_zero, smul_eq_mul]
    refine squeeze_zero_norm (fun t ↦ ?_) (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.norm.const_mul (|a| + |nonElationCoeff a|)).tendsto' 0 0 (by simp)))
    by_cases ht : t = 0; · subst ht; simp
    have hmul : t⁻¹ * ((if 0 ≤ t then a else nonElationCoeff a) * (t * t)) =
        (if 0 ≤ t then a else nonElationCoeff a) * t := by field_simp [ht]
    dsimp only [Function.comp_apply, id]; rw [hmul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    split_ifs <;> nlinarith [abs_nonneg a, abs_nonneg (nonElationCoeff a), abs_nonneg t]
  · have h : HasDerivAt (fun y : ℝ ↦ nonElationCoeff a * y ^ 2) (nonElationQuadDeriv a x) x := by
      simpa [nonElationQuadDeriv_def, not_le.mpr hx, mul_comm, mul_left_comm, mul_assoc] using
        (hasDerivAt_pow 2 x).const_mul (nonElationCoeff a)
    exact h.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ by
      simp [nonElationQuad_def, not_le.mpr (Set.mem_Iio.mp hy)])

/-- Evaluation of a circle $c = (a, b, d) \in \mathbb{R}^3$ along a generator line in
$\mathbb{R} \cup \{\infty\}$ for `LaguerrePlane.nonElationLaguerrePlane`. -/
noncomputable def nonElationCircleEval (c : ℝ × ℝ × ℝ) : Option ℝ → ℝ
  | none => c.1
  | some x => nonElationQuad c.1 x + c.2.1 * x + c.2.2

lemma nonElationCircleEval_def (c : ℝ × ℝ × ℝ) (l : Option ℝ) : nonElationCircleEval c l =
    match l with
    | none => c.1
    | some x => nonElationQuad c.1 x + c.2.1 * x + c.2.2 := rfl

@[simp, grind =] lemma nonElationCircleEval_none (c : ℝ × ℝ × ℝ) :
    nonElationCircleEval c none = c.1 := rfl

@[simp, grind =] lemma nonElationCircleEval_some (c : ℝ × ℝ × ℝ) (x : ℝ) :
    nonElationCircleEval c (some x) = nonElationQuad c.1 x + c.2.1 * x + c.2.2 := rfl

private lemma existsUnique_piecewiseLinear_of_pos {k₁ k₂ y : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    ∃! a : ℝ, (if 0 ≤ a then k₁ * a else k₂ * a) = y := by
  by_cases hy : 0 ≤ y
  · refine ⟨y / k₁, by dsimp only; simp [div_nonneg hy hk₁.le, mul_div_cancel₀ _ hk₁.ne'],
      fun a' ha' ↦ ?_⟩
    dsimp only at ha'; split_ifs at ha'; · exact eq_div_of_mul_eq hk₁.ne' (by linarith)
    exfalso; nlinarith
  · have ha : ¬ 0 ≤ y / k₂ := not_le.mpr (div_neg_of_neg_of_pos (not_le.mp hy) hk₂)
    refine ⟨y / k₂, by dsimp only; simp [ha, mul_div_cancel₀ _ hk₂.ne'], fun a' ha' ↦ ?_⟩
    dsimp only at ha'; split_ifs at ha'; · exfalso; nlinarith
    exact eq_div_of_mul_eq hk₂.ne' (by linarith)

private lemma existsUnique_nonElationCircle_none_some_some {a₀ x₁ y₁ x₂ y₂ : ℝ} (hx : x₁ ≠ x₂) :
    ∃! c : ℝ × ℝ × ℝ, a₀ = nonElationCircleEval c none ∧
      y₁ = nonElationCircleEval c (some x₁) ∧ y₂ = nonElationCircleEval c (some x₂) := by
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  let r₁ := y₁ - nonElationQuad a₀ x₁; let r₂ := y₂ - nonElationQuad a₀ x₂
  let b := (r₁ - r₂) / (x₁ - x₂); let d := r₁ - b * x₁
  refine ⟨(a₀, b, d), ⟨rfl, by simp only [nonElationCircleEval_some]; dsimp [d, r₁]; ring,
    by simp only [nonElationCircleEval_some]; dsimp [d, b, r₁, r₂]; field_simp [hsub]; ring⟩, ?_⟩
  rintro ⟨a', b', d'⟩ ⟨ha', hy₁', hy₂'⟩
  simp only [nonElationCircleEval_none, nonElationCircleEval_some] at ha' hy₁' hy₂'; subst a'
  obtain rfl : b' = b := eq_div_of_mul_eq hsub (by dsimp [r₁, r₂]; linarith)
  exact Prod.ext rfl (Prod.ext rfl (by dsimp [d, r₁]; linarith))

private lemma nonElationQuad_eq_piecewise {a x : ℝ} : nonElationQuad a x =
    if 0 ≤ a then x ^ 2 * a else (if 0 ≤ x then x ^ 2 else 2 * x ^ 2) * a := by
  rw [nonElationQuad_def, nonElationCoeff_def]; split_ifs <;> ring

private lemma existsUnique_nonElationCircle_of_lt {x₁ x₂ x₃ : ℝ} (h₁₂ : x₁ < x₂) (h₂₃ : x₂ < x₃)
    (y₁ y₂ y₃ : ℝ) : ∃! c : ℝ × ℝ × ℝ, y₁ = nonElationCircleEval c (some x₁) ∧
      y₂ = nonElationCircleEval c (some x₂) ∧ y₃ = nonElationCircleEval c (some x₃) := by
  let g (x : ℝ) := if 0 ≤ x then x ^ 2 else 2 * x ^ 2
  let g' (x : ℝ) := if 0 ≤ x then 2 * x else 4 * x
  let k₂ : ℝ := (g x₃ - g x₂) / (x₃ - x₂) - (g x₂ - g x₁) / (x₂ - x₁)
  have hd₁₂ : 0 < x₂ - x₁ := sub_pos.mpr h₁₂; have hd₂₃ : 0 < x₃ - x₂ := sub_pos.mpr h₂₃
  have hsec₁ : (g x₂ - g x₁) / (x₂ - x₁) < g' x₂ := by
    rw [div_lt_iff₀ hd₁₂]; dsimp [g, g']; split_ifs <;> nlinarith
  have hsec₂ : g' x₂ < (g x₃ - g x₂) / (x₃ - x₂) := by
    rw [lt_div_iff₀ hd₂₃]; dsimp [g, g']; split_ifs <;> nlinarith
  let rhs : ℝ := (y₃ - y₂) / (x₃ - x₂) - (y₂ - y₁) / (x₂ - x₁)
  obtain ⟨a₀, ha₀, huniq_a⟩ := existsUnique_piecewiseLinear_of_pos (by linarith : 0 < x₃ - x₁)
    (by dsimp [k₂]; linarith : 0 < k₂) (y := rhs)
  have hrel (c : ℝ × ℝ × ℝ) :
      (nonElationCircleEval c (some x₃) - nonElationCircleEval c (some x₂)) / (x₃ - x₂) -
        (nonElationCircleEval c (some x₂) - nonElationCircleEval c (some x₁)) / (x₂ - x₁) =
        if 0 ≤ c.1 then (x₃ - x₁) * c.1 else k₂ * c.1 := by
    rcases c with ⟨a, b, d⟩; simp only [nonElationCircleEval_some, nonElationQuad_eq_piecewise]
    dsimp [k₂, g]; split_ifs <;> (field_simp [hd₁₂.ne', hd₂₃.ne']; ring)
  obtain ⟨c₀, ⟨hc₀_none, hc₀_1, hc₀_2⟩, huniq_c⟩ :=
    existsUnique_nonElationCircle_none_some_some (a₀ := a₀) (y₁ := y₁) (y₂ := y₂) h₁₂.ne
  have hc₀_a : c₀.1 = a₀ := hc₀_none.symm
  refine ⟨c₀, ⟨hc₀_1, hc₀_2, ?_⟩, fun c ⟨hc₁, hc₂, hc₃⟩ ↦ huniq_c c ⟨(huniq_a c.1
    (by have h := hrel c; rw [← hc₁, ← hc₂, ← hc₃] at h; exact h.symm)).symm, hc₁, hc₂⟩⟩
  have h := (hrel c₀).trans (by rw [hc₀_a, ha₀]); rw [← hc₀_1, ← hc₀_2] at h
  have hdiv : (y₃ - y₂) / (x₃ - x₂) = (nonElationCircleEval c₀ (some x₃) - y₂) / (x₃ - x₂) := by
    have hrhs : rhs = (y₃ - y₂) / (x₃ - x₂) - (y₂ - y₁) / (x₂ - x₁) := rfl; linarith
  have hmul := (div_eq_div_iff hd₂₃.ne' hd₂₃.ne').mp hdiv; nlinarith

private lemma nonElationLaguerrePlane_existsUnique_circle {p₁ p₂ p₃ : Option ℝ × ℝ}
    (h₁₂ : ∀ l : Option ℝ, ¬ (p₁.1 = l ∧ p₂.1 = l)) (h₁₃ : ∀ l : Option ℝ, ¬ (p₁.1 = l ∧ p₃.1 = l))
    (h₂₃ : ∀ l : Option ℝ, ¬ (p₂.1 = l ∧ p₃.1 = l)) :
    ∃! c : ℝ × ℝ × ℝ, p₁.2 = nonElationCircleEval c p₁.1 ∧
      p₂.2 = nonElationCircleEval c p₂.1 ∧ p₃.2 = nonElationCircleEval c p₃.1 := by
  have hn₁₂ : p₁.1 ≠ p₂.1 := fun h ↦ h₁₂ p₁.1 ⟨rfl, h.symm⟩
  have hn₁₃ : p₁.1 ≠ p₃.1 := fun h ↦ h₁₃ p₁.1 ⟨rfl, h.symm⟩
  have hn₂₃ : p₂.1 ≠ p₃.1 := fun h ↦ h₂₃ p₂.1 ⟨rfl, h.symm⟩
  let e2 := @existsUnique_nonElationCircle_none_some_some
  rcases p₁ with ⟨_ | x₁, y₁⟩ <;> rcases p₂ with ⟨_ | x₂, y₂⟩ <;> rcases p₃ with ⟨_ | x₃, y₃⟩
  · exact absurd rfl hn₁₂
  · exact absurd rfl hn₁₂
  · exact absurd rfl hn₁₃
  · exact e2 (Option.some_injective ℝ |>.ne_iff.mp hn₂₃)
  · exact absurd rfl hn₂₃
  · simpa [and_left_comm, and_comm] using e2 (a₀ := y₂) (Option.some_injective ℝ |>.ne_iff.mp hn₁₃)
  · simpa [and_assoc, and_left_comm, and_comm] using
      e2 (a₀ := y₃) (Option.some_injective ℝ |>.ne_iff.mp hn₁₂)
  · let eu := @existsUnique_nonElationCircle_of_lt
    rcases lt_or_gt_of_ne (Option.some_injective ℝ |>.ne_iff.mp hn₁₂) with h12 | h21 <;>
      rcases lt_or_gt_of_ne (Option.some_injective ℝ |>.ne_iff.mp hn₁₃) with h13 | h31 <;>
      rcases lt_or_gt_of_ne (Option.some_injective ℝ |>.ne_iff.mp hn₂₃) with h23 | h32
    · exact eu h12 h23 y₁ y₂ y₃
    · simpa [and_assoc, and_left_comm, and_comm] using eu h13 h32 y₁ y₃ y₂
    · exfalso; linarith
    · simpa [and_assoc, and_left_comm, and_comm] using eu h31 h12 y₃ y₁ y₂
    · simpa [and_assoc, and_left_comm, and_comm] using eu h21 h13 y₂ y₁ y₃
    · exfalso; linarith
    · simpa [and_assoc, and_left_comm, and_comm] using eu h23 h31 y₂ y₃ y₁
    · simpa [and_assoc, and_left_comm, and_comm] using eu h32 h21 y₃ y₂ y₁

private lemma piecewiseQuad_pos_of_slope_eq_zero {α₁ α₂ β γ x₀ x : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (hx₀ : (if 0 ≤ x₀ then α₁ else α₂) * x₀ ^ 2 + β * x₀ + γ = 0)
    (hs : 2 * (if 0 ≤ x₀ then α₁ else α₂) * x₀ + β = 0) (hne : x ≠ x₀) :
    0 < (if 0 ≤ x then α₁ else α₂) * x ^ 2 + β * x + γ := by
  have hd : 0 < (x - x₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  by_cases hx_nn : 0 ≤ x <;> by_cases hx₀_nn : 0 ≤ x₀ <;>
    simp only [hx_nn, hx₀_nn, ↓reduceIte] at hx₀ hs ⊢
  · nlinarith [mul_pos h₁ hd]
  · have hx₀_neg : x₀ < 0 := not_le.mp hx₀_nn
    nlinarith [mul_nonneg h₁.le (sq_nonneg x), mul_pos h₂ (sq_pos_of_ne_zero hx₀_neg.ne),
      mul_nonneg (mul_nonneg h₂.le (by linarith : 0 ≤ -x₀)) hx_nn]
  · have hx_neg : x < 0 := not_le.mp hx_nn
    nlinarith [mul_pos h₂ (sq_pos_of_ne_zero hx_neg.ne), mul_nonneg h₁.le (sq_nonneg x₀),
      mul_nonneg (mul_nonneg h₁.le hx₀_nn) (by linarith : 0 ≤ -x)]
  · nlinarith [mul_pos h₂ hd]

private lemma exists_other_root_piecewiseQuad_of_nonneg {α₁ α₂ β γ x₀ : ℝ}
    (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hx₀_nn : 0 ≤ x₀)
    (hx₀ : (if 0 ≤ x₀ then α₁ else α₂) * x₀ ^ 2 + β * x₀ + γ = 0)
    (hs : 2 * (if 0 ≤ x₀ then α₁ else α₂) * x₀ + β ≠ 0) :
    ∃ x, x ≠ x₀ ∧ (if 0 ≤ x then α₁ else α₂) * x ^ 2 + β * x + γ = 0 := by
  simp only [hx₀_nn, ↓reduceIte] at hx₀ hs; let x₁ : ℝ := x₀ - (2 * α₁ * x₀ + β) / α₁
  have hx₁_ne : x₁ ≠ x₀ := fun h ↦ div_ne_zero hs h₁.ne' (by dsimp [x₁] at h; linarith)
  by_cases hx₁_nn : 0 ≤ x₁
  · exact ⟨x₁, hx₁_ne, by
      simp only [hx₁_nn, ↓reduceIte]; dsimp [x₁]; field_simp [h₁.ne']; nlinarith⟩
  · have hx₁_neg : x₁ < 0 := not_le.mp hx₁_nn; rcases hx₀_nn.eq_or_lt with rfl | hx₀_pos
    · have hβ : 0 < β := by
        have hm := mul_pos (by simpa [x₁] using hx₁_neg) h₁; rwa [div_mul_cancel₀ β h₁.ne'] at hm
      have hx₂_neg : -β / α₂ < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hβ) h₂
      exact ⟨-β / α₂, hx₂_neg.ne, by
        simp only [not_le.mpr hx₂_neg, ↓reduceIte, (by nlinarith : γ = 0), add_zero]
        field_simp [h₂.ne']; ring⟩
    · have hγ_neg : γ < 0 := (by dsimp [x₁]; field_simp [h₁.ne']; linarith : γ = α₁ * x₀ * x₁) ▸
        mul_neg_of_pos_of_neg (mul_pos h₁ hx₀_pos) hx₁_neg
      let disc : ℝ := β ^ 2 - 4 * α₂ * γ; have hdisc : β ^ 2 < disc := by dsimp [disc]; nlinarith
      have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt (by nlinarith)
      let x₂ : ℝ := (-β - Real.sqrt disc) / (2 * α₂)
      have hx₂_neg : x₂ < 0 :=
        div_neg_of_neg_of_pos (by nlinarith [Real.sqrt_nonneg disc]) (by linarith)
      exact ⟨x₂, (hx₂_neg.trans hx₀_pos).ne,
        by simp only [not_le.mpr hx₂_neg, ↓reduceIte]; dsimp [x₂]; field_simp [h₂.ne']; nlinarith⟩

private lemma piecewiseQuad_unique_root_iff {α₁ α₂ β γ x₀ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (hx₀ : (if 0 ≤ x₀ then α₁ else α₂) * x₀ ^ 2 + β * x₀ + γ = 0) :
    (∀ x : ℝ, (if 0 ≤ x then α₁ else α₂) * x ^ 2 + β * x + γ = 0 → x = x₀) ↔
      2 * (if 0 ≤ x₀ then α₁ else α₂) * x₀ + β = 0 := by
  refine ⟨fun huniq ↦ by_contra fun hs ↦ ?_,
    fun hs x hx ↦ by_contra fun hne ↦ (piecewiseQuad_pos_of_slope_eq_zero h₁ h₂ hx₀ hs hne).ne' hx⟩
  rcases le_or_gt 0 x₀ with hx₀_nn | hx₀_neg
  · obtain ⟨x, hne, hx⟩ := exists_other_root_piecewiseQuad_of_nonneg h₁ h₂ hx₀_nn hx₀ hs
    exact hne (huniq x hx)
  · have hflip (u : ℝ) : (if 0 ≤ u then α₂ else α₁) * u ^ 2 + (-β) * u + γ =
        (if 0 ≤ -u then α₁ else α₂) * (-u) ^ 2 + β * (-u) + γ := by
      split_ifs <;> first | ring1 | (exfalso; linarith) | simp [(by linarith : u = 0)]
    have hx₀' : (if 0 ≤ -x₀ then α₂ else α₁) * (-x₀) ^ 2 + (-β) * (-x₀) + γ = 0 :=
      (hflip (-x₀)).trans (by simpa [neg_neg] using hx₀)
    have hs' : 2 * (if 0 ≤ -x₀ then α₂ else α₁) * (-x₀) + (-β) ≠ 0 := by
      simp only [(by linarith : 0 ≤ -x₀), not_le.mpr hx₀_neg, ↓reduceIte] at hs ⊢
      exact fun h ↦ hs (by linarith)
    obtain ⟨u, hne, hu⟩ := exists_other_root_piecewiseQuad_of_nonneg h₂ h₁ (by linarith) hx₀' hs'
    have := huniq (-u) ((hflip u).symm.trans hu); exact hne (by linarith)

private lemma nonElationCircleEval_unique_eq_iff_of_lt {d₁ d₂ : ℝ × ℝ × ℝ} {x₀ : ℝ}
    (hlt : d₁.1 < d₂.1)
    (hd₀ : nonElationCircleEval d₁ (some x₀) = nonElationCircleEval d₂ (some x₀)) :
    (∀ x : ℝ, nonElationCircleEval d₂ (some x) = nonElationCircleEval d₁ (some x) → x = x₀) ↔
      nonElationQuadDeriv d₂.1 x₀ + d₂.2.1 = nonElationQuadDeriv d₁.1 x₀ + d₁.2.1 := by
  have hdiff (x : ℝ) : nonElationCircleEval d₂ (some x) - nonElationCircleEval d₁ (some x) =
      (if 0 ≤ x then d₂.1 - d₁.1 else nonElationCoeff d₂.1 - nonElationCoeff d₁.1) * x ^ 2 +
        (d₂.2.1 - d₁.2.1) * x + (d₂.2.2 - d₁.2.2) := by
    dsimp [nonElationCircleEval, nonElationQuad]; split_ifs <;> ring
  have hs_diff : (nonElationQuadDeriv d₂.1 x₀ + d₂.2.1) - (nonElationQuadDeriv d₁.1 x₀ + d₁.2.1) =
      2 * (if 0 ≤ x₀ then d₂.1 - d₁.1 else nonElationCoeff d₂.1 - nonElationCoeff d₁.1) * x₀ +
        (d₂.2.1 - d₁.2.1) := by dsimp [nonElationQuadDeriv]; split_ifs <;> ring
  have h0 : (if 0 ≤ x₀ then d₂.1 - d₁.1 else nonElationCoeff d₂.1 - nonElationCoeff d₁.1) * x₀ ^ 2 +
      (d₂.2.1 - d₁.2.1) * x₀ + (d₂.2.2 - d₁.2.2) = 0 := by rw [← hdiff x₀, hd₀, sub_self]
  have hiff := piecewiseQuad_unique_root_iff (sub_pos.mpr hlt)
    (sub_pos.mpr (nonElationCoeff_strictMono hlt)) h0
  exact ⟨fun hu ↦ by have := hiff.mp fun x hx ↦ hu x (by linarith [hdiff x]); linarith,
    fun hs x hx ↦ hiff.mpr (by linarith) x (by linarith [hdiff x])⟩

private lemma nonElationCircle_inter_eq_singleton_some_iff {c' c : ℝ × ℝ × ℝ} {x₀ y₀ : ℝ}
    (hpc : y₀ = nonElationCircleEval c (some x₀)) :
    ({r : Option ℝ × ℝ | r.2 = nonElationCircleEval c' r.1} ∩
        {r : Option ℝ × ℝ | r.2 = nonElationCircleEval c r.1} = {(some x₀, y₀)}) ↔
      c'.1 ≠ c.1 ∧ y₀ = nonElationCircleEval c' (some x₀) ∧
        nonElationQuadDeriv c'.1 x₀ + c'.2.1 = nonElationQuadDeriv c.1 x₀ + c.2.1 := by
  let S (d : ℝ × ℝ × ℝ) : Set (Option ℝ × ℝ) := {r | r.2 = nonElationCircleEval d r.1}
  refine ⟨fun hinter ↦ ?_, fun ⟨hne, hp', hslope⟩ ↦ ?_⟩
  · have hp' : (some x₀, y₀) ∈ S c' ∩ S c := hinter ▸ Set.mem_singleton _
    have hne : c'.1 ≠ c.1 := fun heq ↦ by
      have hnone : ((none : Option ℝ), c.1) ∈ S c' ∩ S c := ⟨heq.symm, rfl⟩
      rw [hinter, Set.mem_singleton_iff] at hnone; simp at hnone
    have hu (x) (hx : nonElationCircleEval c' (some x) = nonElationCircleEval c (some x)) :
        x = x₀ := by
      have hm : (some x, nonElationCircleEval c (some x)) ∈ S c' ∩ S c := ⟨hx.symm, rfl⟩
      rw [hinter, Set.mem_singleton_iff] at hm; exact Option.some_injective ℝ (Prod.ext_iff.mp hm).1
    refine ⟨hne, hp'.1, ?_⟩; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((nonElationCircleEval_unique_eq_iff_of_lt hlt (hp'.1.symm.trans hpc)).mp
        fun x hx ↦ hu x hx.symm).symm
    · exact (nonElationCircleEval_unique_eq_iff_of_lt hgt (hpc.symm.trans hp'.1)).mp hu
  · have hu (x) (hx : nonElationCircleEval c' (some x) = nonElationCircleEval c (some x)) :
        x = x₀ := (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ (nonElationCircleEval_unique_eq_iff_of_lt hlt (hp'.symm.trans hpc)).mpr
        hslope.symm x hx.symm)
      (fun hgt ↦
        (nonElationCircleEval_unique_eq_iff_of_lt hgt (hpc.symm.trans hp')).mpr hslope x hx)
    ext ⟨_ | x, y⟩
    · simp only [Set.mem_inter_iff, Set.mem_ofPred, nonElationCircleEval_none,
        Set.mem_singleton_iff, Prod.mk.injEq, reduceCtorEq, false_and, iff_false]
      rintro ⟨rfl, h⟩; exact hne h
    · simp only [Set.mem_inter_iff, Set.mem_ofPred, Set.mem_singleton_iff, Prod.mk.injEq,
        Option.some.injEq]
      exact ⟨fun ⟨hy', hy⟩ ↦ by
        obtain rfl := hu x (hy'.symm.trans hy); exact ⟨rfl, hy.trans hpc.symm⟩,
        fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ ⟨hp', hpc⟩⟩

private lemma eq_of_nonElationCircle_inter_singleton_some {c c' : ℝ × ℝ × ℝ} {x_p y_p : ℝ}
    (hpc : y_p = nonElationCircleEval c (some x_p)) (hi : {r | r.2 = nonElationCircleEval c' r.1} ∩
      {r | r.2 = nonElationCircleEval c r.1} = {(some x_p, y_p)}) :
    c' = (c'.1, nonElationQuadDeriv c.1 x_p + c.2.1 - nonElationQuadDeriv c'.1 x_p,
      y_p - nonElationQuad c'.1 x_p -
        (nonElationQuadDeriv c.1 x_p + c.2.1 - nonElationQuadDeriv c'.1 x_p) * x_p) := by
  rcases c' with ⟨a', b', d'⟩
  obtain ⟨_, hp', hs⟩ := (nonElationCircle_inter_eq_singleton_some_iff hpc).mp hi
  simp only [nonElationCircleEval_some] at hp' hs
  have hb : b' = nonElationQuadDeriv c.1 x_p + c.2.1 - nonElationQuadDeriv a' x_p := by linarith
  refine Prod.ext rfl (Prod.ext hb ?_); dsimp only; rw [← hb]; linarith

private lemma nonElationLaguerrePlane_existsUnique_tangentCircle {c : ℝ × ℝ × ℝ}
    {p q : Option ℝ × ℝ}
    (hpc : p.2 = nonElationCircleEval c p.1) (hpq : ∀ l : Option ℝ, ¬ (p.1 = l ∧ q.1 = l))
    (hqc : q.2 ≠ nonElationCircleEval c q.1) :
    ∃! c' : ℝ × ℝ × ℝ, p.2 = nonElationCircleEval c' p.1 ∧ q.2 = nonElationCircleEval c' q.1 ∧
      {r | r.2 = nonElationCircleEval c' r.1} ∩ {r | r.2 = nonElationCircleEval c r.1} = {p} := by
  have hn : p.1 ≠ q.1 := fun h ↦ hpq p.1 ⟨rfl, h.symm⟩
  rcases p with ⟨_ | x_p, y_p⟩ <;> rcases q with ⟨_ | x_q, y_q⟩
  · exact absurd rfl hn
  · simp only [nonElationCircleEval_none, nonElationCircleEval_some] at hpc hqc
    let d₀ : ℝ := y_q - nonElationQuad c.1 x_q - c.2.1 * x_q
    refine ⟨(c.1, c.2.1, d₀), ⟨hpc, by simp only [nonElationCircleEval_some]; dsimp [d₀]; ring,
      ?_⟩, fun ⟨a, b, d⟩ ⟨hp, hq, hi⟩ ↦ ?_⟩
    · ext ⟨_ | x, y⟩; · simp [hpc]
      exact iff_of_false (fun ⟨h₁, h₂⟩ ↦ hqc (by
        simp only [Set.mem_ofPred, nonElationCircleEval_some, d₀] at h₁ h₂; linarith)) (by simp)
    · simp only [nonElationCircleEval_none, nonElationCircleEval_some] at hp hq
      obtain rfl : a = c.1 := hp.symm.trans hpc; obtain rfl : b = c.2.1 := by_contra fun hb ↦ by
        let x₀ : ℝ := -(d - c.2.2) / (b - c.2.1)
        have hm : (some x₀, nonElationCircleEval c (some x₀)) ∈ {r | r.2 =
            nonElationCircleEval (c.1, b, d) r.1} ∩ {r | r.2 = nonElationCircleEval c r.1} :=
          ⟨by simp only [Set.mem_ofPred, nonElationCircleEval_some]; dsimp [x₀]
              field_simp [sub_ne_zero.mpr hb]; ring, rfl⟩
        rw [hi, Set.mem_singleton_iff] at hm; simp at hm
      exact Prod.ext rfl (Prod.ext rfl (by dsimp [d₀]; linarith))
  · simp only [nonElationCircleEval_none] at hqc
    let b₀ := nonElationQuadDeriv c.1 x_p + c.2.1 - nonElationQuadDeriv y_q x_p
    let d₀ := y_p - nonElationQuad y_q x_p - b₀ * x_p
    have hp₀ : y_p = nonElationCircleEval (y_q, b₀, d₀) (some x_p) := by
      simp only [nonElationCircleEval_some]; dsimp [d₀]; ring
    refine ⟨(y_q, b₀, d₀), ⟨hp₀, rfl, (nonElationCircle_inter_eq_singleton_some_iff hpc).mpr
      ⟨hqc, hp₀, by dsimp [b₀]; ring⟩⟩, fun c' ⟨_, hq', hi⟩ ↦ ?_⟩
    have hc := eq_of_nonElationCircle_inter_singleton_some hpc hi
    rwa [← (by simpa using hq' : y_q = c'.1)] at hc
  · have hx : x_p ≠ x_q := Option.some_injective ℝ |>.ne_iff.mp hn
    let s₀ := nonElationQuadDeriv c.1 x_p + c.2.1; let bf a := s₀ - nonElationQuadDeriv a x_p
    let df a := y_p - nonElationQuad a x_p - bf a * x_p
    let g (x : ℝ) := if 0 ≤ x then x ^ 2 else 2 * x ^ 2
    let g' (x : ℝ) := if 0 ≤ x then 2 * x else 4 * x
    have hk₂ : 0 < g x_q - g x_p - g' x_p * (x_q - x_p) := by
      convert piecewiseQuad_pos_of_slope_eq_zero (α₁ := 1) (α₂ := 2) (β := -g' x_p)
        (γ := g' x_p * x_p - g x_p) (x₀ := x_p) (x := x_q) zero_lt_one zero_lt_two
        (by dsimp [g, g']; split_ifs <;> ring) (by dsimp [g']; split_ifs <;> ring) hx.symm using 1
      dsimp [g, g']; split_ifs <;> ring
    have heval_q (a) : nonElationCircleEval (a, bf a, df a) (some x_q) = y_p + s₀ * (x_q - x_p) +
        if 0 ≤ a then (x_q - x_p) ^ 2 * a else (g x_q - g x_p - g' x_p * (x_q - x_p)) * a := by
      dsimp [nonElationCircleEval, bf, df, nonElationQuad, nonElationQuadDeriv,
        nonElationCoeff, g, g']; split_ifs <;> ring
    obtain ⟨a₀, ha₀, huniq_a⟩ := existsUnique_piecewiseLinear_of_pos
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.symm)) hk₂ (y := y_q - y_p - s₀ * (x_q - x_p))
    have hp₀ : y_p = nonElationCircleEval (a₀, bf a₀, df a₀) (some x_p) := by
      simp only [nonElationCircleEval_some]; dsimp [df]; ring
    have hq₀ : y_q = nonElationCircleEval (a₀, bf a₀, df a₀) (some x_q) := by linarith [heval_q a₀]
    have ha₀_ne : a₀ ≠ c.1 := fun he ↦ hqc <| by
      have hb : bf a₀ = c.2.1 := by dsimp [bf, s₀]; rw [he]; ring
      have hd : df a₀ = c.2.2 := by
        simp only [nonElationCircleEval_some] at hpc; dsimp [df]; rw [hb, he]; linarith
      exact (Prod.ext he (Prod.ext hb hd) : (a₀, bf a₀, df a₀) = c) ▸ hq₀
    refine ⟨(a₀, bf a₀, df a₀), ⟨hp₀, hq₀, (nonElationCircle_inter_eq_singleton_some_iff hpc).mpr
      ⟨ha₀_ne, hp₀, by dsimp [bf, s₀]; ring⟩⟩, fun c' ⟨_, hq', hi⟩ ↦ ?_⟩
    have hc' : c' = (c'.1, bf c'.1, df c'.1) := eq_of_nonElationCircle_inter_singleton_some hpc hi
    rw [hc'] at hq' ⊢; rw [(huniq_a c'.1 (by have := heval_q c'.1; linarith) : c'.1 = a₀)]

/-- Hartmann-type real piecewise-parabola Laguerre plane on $(\mathbb{R} \cup \{\infty\}) \times
\mathbb{R}$, generator lines $\mathbb{R} \cup \{\infty\}$, and circle space $\mathbb{R}^3$. -/
noncomputable def nonElationLaguerrePlane : LaguerrePlane (Option ℝ × ℝ) (Option ℝ) (ℝ × ℝ × ℝ) :=
  ⟨fun l ↦ {p | p.1 = l}, fun c ↦ {p | p.2 = nonElationCircleEval c p.1}⟩

lemma nonElationLaguerrePlane_def : nonElationLaguerrePlane =
    ⟨fun l ↦ {p | p.1 = l}, fun c ↦ {p | p.2 = nonElationCircleEval c p.1}⟩ := rfl

@[simp, grind =] lemma mem_nonElationLaguerrePlane_lineSet {l : Option ℝ} {p : Option ℝ × ℝ} :
    p ∈ nonElationLaguerrePlane.lineSet l ↔ p.1 = l := Iff.rfl

@[simp, grind =] lemma mem_nonElationLaguerrePlane_circleSet {c : ℝ × ℝ × ℝ} {p : Option ℝ × ℝ} :
    p ∈ nonElationLaguerrePlane.circleSet c ↔ p.2 = nonElationCircleEval c p.1 := Iff.rfl

/-- `LaguerrePlane.nonElationLaguerrePlane` has at least three pairwise distinct lines. -/
theorem nonElationLaguerrePlane_exists_three_lines :
    ∃ l₁ l₂ l₃ : Option ℝ, l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ := ⟨none, some 0, some 1, by simp⟩

/-- `LaguerrePlane.nonElationLaguerrePlane` satisfies `LaguerrePlane.IsLaguerrePlane`. -/
theorem isLaguerrePlane_nonElationLaguerrePlane : nonElationLaguerrePlane.IsLaguerrePlane :=
  nonElationLaguerrePlane.isLaguerrePlane_iff.mpr
    ⟨fun p ↦ ⟨p.1, rfl, fun _ hl ↦ hl.symm⟩, fun c l ↦ ⟨(l, nonElationCircleEval c l), ⟨rfl, rfl⟩,
        fun _ ⟨hc, hl⟩ ↦ Prod.ext hl (hc.trans (congrArg (nonElationCircleEval c) hl))⟩,
      fun {_ _ _} ↦ nonElationLaguerrePlane_existsUnique_circle,
      fun {_ _ _} ↦ nonElationLaguerrePlane_existsUnique_tangentCircle,
      ⟨(0, 0, 0), (none, 1), by simp⟩, nonElationLaguerrePlane_exists_three_lines⟩

/-- `LaguerrePlane.nonElationLaguerrePlane` is infinite and has no finite order $s$. -/
theorem not_nonElationLaguerrePlane_hasOrder (s : ℕ) : ¬ nonElationLaguerrePlane.HasOrder s :=
  fun hs ↦ @not_finite (Option ℝ) _ (hs.finite_line isLaguerrePlane_nonElationLaguerrePlane)

/-- Point carrier nontriviality for `LaguerrePlane.nonElationLaguerrePlane`. -/
theorem nonElationPoint_nontrivial : Nontrivial (Option ℝ × ℝ) := ⟨(none, 0), (none, 1), by simp⟩

/-- Generator line carrier nontriviality for `LaguerrePlane.nonElationLaguerrePlane`. -/
theorem nonElationLine_nontrivial : Nontrivial (Option ℝ) := ⟨none, some 0, by simp⟩

/-- Circle carrier nontriviality for `LaguerrePlane.nonElationLaguerrePlane`. -/
theorem nonElationCircle_nontrivial : Nontrivial (ℝ × ℝ × ℝ) := ⟨(0, 0, 0), (1, 0, 0), by simp⟩

/-- Distinct circle parameters in `LaguerrePlane.nonElationLaguerrePlane` give distinct sets. -/
theorem nonElationLaguerrePlane_circleSet_injective :
    Function.Injective nonElationLaguerrePlane.circleSet := by
  rintro ⟨a₁, b₁, d₁⟩ ⟨a₂, b₂, d₂⟩ h; have hm (p) :
      p ∈ nonElationLaguerrePlane.circleSet (a₁, b₁, d₁) ↔
        p ∈ nonElationLaguerrePlane.circleSet (a₂, b₂, d₂) := by rw [h]
  obtain rfl : a₁ = a₂ := by simpa using (hm (none, a₁)).mp rfl
  obtain rfl : d₁ = d₂ := by
    simpa [nonElationQuad_def] using
      (hm (some 0, nonElationCircleEval (a₁, b₁, d₁) (some 0))).mp rfl
  have h1 := (hm (some 1, nonElationCircleEval (a₁, b₁, d₁) (some 1))).mp rfl
  simp only [mem_nonElationLaguerrePlane_circleSet, nonElationCircleEval_some] at h1
  exact Prod.ext rfl (Prod.ext (by linarith) rfl)

/-- `LaguerrePlane.nonElationLaguerrePlane` is not an elation Laguerre plane. -/
theorem nonElationLaguerrePlane_not_isElationLaguerrePlane :
    ¬ nonElationLaguerrePlane.IsElationLaguerrePlane := by
  rw [nonElationLaguerrePlane.isElationLaguerrePlane_iff]
  intro hEl; obtain ⟨g, hg, hc0⟩ := hEl (0, 0, 0) (1, 0, 0)
  rw [nonElationLaguerrePlane.mem_kernel_iff] at hg
  have hline (p) : (g.pointEquiv p).1 = p.1 := hg.2 p.1 ▸ (hg.1.mem_lineSet_iff p p.1).mpr rfl
  have heval (l c) : (g.pointEquiv (l, nonElationCircleEval c l)).2 =
      nonElationCircleEval (g.circleEquiv c) l :=
    ((hg.1.mem_circleSet_iff (l, nonElationCircleEval c l) c).mpr rfl).trans (congrArg _ (hline _))
  let η (x y : ℝ) : ℝ := (g.pointEquiv (some x, y)).2; let σ (x y : ℝ) : ℝ := η x y - x ^ 2
  have hinj (x : ℝ) : Function.Injective (η x) := fun y₁ y₂ hy ↦ (Prod.ext_iff.mp <|
    g.pointEquiv.injective <| Prod.ext ((hline (some x, y₁)).trans (hline (some x, y₂)).symm) hy).2
  have hc_fst (b d : ℝ) : (g.circleEquiv (0, b, d)).1 = 1 := (heval none (0, b, d)).symm.trans
    (by simpa [hc0] using heval none (0, 0, 0))
  have hσ_aff (b d x : ℝ) :
      σ x (b * x + d) = (g.circleEquiv (0, b, d)).2.1 * x + (g.circleEquiv (0, b, d)).2.2 := by
    have h := heval (some x) (0, b, d)
    simp only [nonElationCircleEval_some, hc_fst, nonElationQuad_def, nonElationCoeff_def, le_refl,
      zero_le_one, ↓reduceIte, ite_self, zero_mul, one_mul, zero_add] at h; dsimp [σ, η]; linarith
  have hσ_zero (x : ℝ) : σ x 0 = 0 := by simpa [hc0] using hσ_aff 0 0 x
  have hσ_indep (x y : ℝ) : σ x y = σ 0 y := by
    by_cases hy : y = 0; · subst hy; rw [hσ_zero, hσ_zero]
    let B := (g.circleEquiv (0, 0, y)).2.1; let D := (g.circleEquiv (0, 0, y)).2.2
    have hB : B = 0 := by_contra fun hB_ne ↦ hy <| hinj (-D / B) <| by
      have h := hσ_aff 0 y (-D / B); simp only [zero_mul, zero_add] at h
      have h1 : σ (-D / B) y = 0 := by rw [h]; dsimp [B, D] at hB_ne ⊢; field_simp [hB_ne]; ring
      have hz := hσ_zero (-D / B); dsimp [σ] at h1 hz; linarith
    have hx := hσ_aff 0 y x; have h0 := hσ_aff 0 y 0
    simp only [zero_mul, zero_add] at hx h0; dsimp only [B] at hB; rw [hB] at hx h0; linarith
  let lam : ℝ := (g.circleEquiv (0, 1, 0)).2.1; have hη (x y : ℝ) : η x y = lam * y + x ^ 2 := by
    have h1 := hσ_indep x y; have h2 := hσ_indep y y
    have h4 := hσ_aff 1 0 y; have h5 := hσ_aff 1 0 0; have h6 := hσ_zero 0
    simp only [one_mul, mul_zero, add_zero] at h4 h5; dsimp [σ, lam] at h1 h2 h4 h5 h6 ⊢; linarith
  have hlam_ne : lam ≠ 0 := fun h0 ↦ one_ne_zero (hinj 0 (by rw [hη, hη, h0]; ring))
  have hcoeff (a : ℝ) : lam * nonElationCoeff a + 1 = nonElationCoeff (lam * a + 1) := by
    let c' := g.circleEquiv (a, 0, 0); have hgen (x : ℝ) :
        lam * nonElationQuad a x + x ^ 2 = nonElationQuad c'.1 x + c'.2.1 * x + c'.2.2 :=
      (hη x _).symm.trans (by simpa [nonElationCircleEval_some] using heval (some x) (a, 0, 0))
    have hx0 : 0 = c'.2.2 := by simpa [nonElationQuad_def] using hgen 0
    have hx1 : lam * a + 1 = c'.1 + c'.2.1 + c'.2.2 := by simpa [nonElationQuad_def] using hgen 1
    have hx2 := hgen 2; have hxm1 := hgen (-1)
    simp only [nonElationQuad_def, (by norm_num : (0 : ℝ) ≤ 2), (by norm_num : ¬ (0 : ℝ) ≤ -1),
      ↓reduceIte] at hx2 hxm1; rw [(by nlinarith : c'.1 = lam * a + 1)] at hxm1; nlinarith
  rcases lt_trichotomy lam 0 with hneg | hzero | hpos
  · have hc := hcoeff (-2 / lam)
    rw [nonElationCoeff_def, nonElationCoeff_def] at hc
    rw [(by field_simp [hlam_ne]; ring : lam * (-2 / lam) + 1 = -1)] at hc
    simp only [div_nonneg_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0) hneg.le,
      (by norm_num : ¬ (0 : ℝ) ≤ -1), ↓reduceIte] at hc; field_simp [hlam_ne] at hc; linarith
  · exact hlam_ne hzero
  · have hc := hcoeff (-1 / (2 * lam))
    rw [nonElationCoeff_def, nonElationCoeff_def] at hc
    rw [(by field_simp [hlam_ne]; ring : lam * (-1 / (2 * lam)) + 1 = 1 / 2)] at hc
    simp only [not_le.mpr (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0)
      (by linarith : (0 : ℝ) < 2 * lam)), (by norm_num : (0 : ℝ) ≤ 1 / 2), ↓reduceIte] at hc
    field_simp [hlam_ne] at hc; linarith

end LaguerrePlane

end NonElationPiecewiseParabolaModel
