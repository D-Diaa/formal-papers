/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.GroupSparse
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Subdifferential

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Pinball Loss: Regularity, Subdifferential, Fenchel Conjugate, and Proximal Shrinkage

This module develops the convex-analytic and variational theory of the scalar pinball (quantile)
loss `PaperLib.Optimization.pinballLoss` on $\mathbb{R}$, together with the Legendre--Fenchel
conjugate and sign-form proximal operator of the weighted coordinate $\ell_1$ regularizer
`Optimization.weightedL1` on `EuclideanSpace ℝ ι`:

- **Pinball loss and regularity**: piecewise definition `PaperLib.Optimization.pinballLoss`, branch
  lemmas, variational maximum representation `pinballLoss_eq_max`, symmetric
  linear-plus-absolute-value decomposition `pinballLoss_eq_linear_add_half_abs`,
  reflection/complementarity identities, positive homogeneity, nonnegativity for $\tau \in [0, 1]$,
  global convexity `convexOn_pinballLoss`, continuity `continuous_pinballLoss`, and extended-real
  properness, lower semicontinuity, and epigraphical convexity.
- **Convex subdifferential**: exact piecewise characterization `mem_subdifferential_pinballLoss_iff`
  and branch sets `subdifferential_pinballLoss_pos`, `subdifferential_pinballLoss_zero`, and
  `subdifferential_pinballLoss_neg`.
- **Legendre--Fenchel conjugates**: indicator characterizations `fenchelConjugate_pinballLoss_*`
  of `pinballLoss` on $[\tau - 1, \tau]$ and `fenchelConjugate_weightedL1_*` of `weightedL1 ω` on
  the $\ell_\infty$ ball $[-\omega, \omega]^\iota$.
- **Proximal shrinkage and sign representation**: asymmetric shrinkage
  `PaperLib.Optimization.pinballProx`, dual clamping onto $[\tau - 1, \tau]$, strong quadratic
  proximal gap `proximal_gap_pinballProx`, global minimality `isMinOn_pinballProx`, singleton
  Moreau--Yosida resolvent and proximal identifications
  (`moreauYosidaResolvent_pinballLoss_eq_singleton`, `proximalMap_pinballLoss`,
  `proximalOp_pinballLoss`, plus arbitrary positive step-size variants), the sign-product formula
  `PaperLib.Real.softThreshold_eq_max_sub_mul_sign`, and
  `PaperLib.Optimization.proximalOp_weightedL1`.

## Main declarations

- `PaperLib.Optimization.pinballLoss`, `PaperLib.Optimization.pinballLoss_def`,
  `PaperLib.Optimization.pinballLoss_pos`, `PaperLib.Optimization.pinballLoss_nonpos`,
  `PaperLib.Optimization.pinballLoss_zero`, `PaperLib.Optimization.pinballLoss_eq_max`,
  `PaperLib.Optimization.pinballLoss_nonneg`, `PaperLib.Optimization.convexOn_pinballLoss`,
  `PaperLib.Optimization.continuous_pinballLoss`,
  `PaperLib.Optimization.isProper_pinballLoss_ereal`,
  `PaperLib.Optimization.lowerSemicontinuous_pinballLoss_ereal`,
  `PaperLib.Optimization.convex_epigraph_pinballLoss_ereal`.
- `PaperLib.Optimization.mem_subdifferential_pinballLoss_iff`,
  `PaperLib.Optimization.subdifferential_pinballLoss_pos`,
  `PaperLib.Optimization.subdifferential_pinballLoss_zero`,
  `PaperLib.Optimization.subdifferential_pinballLoss_neg`.
- `PaperLib.Optimization.fenchelConjugate_pinballLoss_eq_zero`,
  `PaperLib.Optimization.fenchelConjugate_pinballLoss_eq_top`,
  `PaperLib.Optimization.fenchelConjugate_pinballLoss_eq_ite`,
  `PaperLib.Optimization.fenchelConjugate_weightedL1_eq_zero`,
  `PaperLib.Optimization.fenchelConjugate_weightedL1_eq_top`,
  `PaperLib.Optimization.fenchelConjugate_weightedL1_eq_ite`.
- `PaperLib.Optimization.pinballProx`, `PaperLib.Optimization.pinballProx_def`,
  `PaperLib.Optimization.pinballProx_of_le`, `PaperLib.Optimization.pinballProx_of_le_sub_one`,
  `PaperLib.Optimization.pinballProx_of_lt_of_lt`,
  `PaperLib.Optimization.sub_pinballProx_mem_subdifferential`,
  `PaperLib.Optimization.isMinOn_pinballProx`,
  `PaperLib.Optimization.moreauYosidaResolvent_pinballLoss_eq_singleton`,
  `PaperLib.Optimization.proximalMap_pinballLoss`, `PaperLib.Optimization.proximalOp_pinballLoss`.
- `PaperLib.Real.softThreshold_eq_max_sub_mul_sign`,
  `PaperLib.Optimization.proximalOp_weightedL1`,
  `PaperLib.Optimization.proximalOp_weightedL1_apply`.
-/

public section

open Set Optimization
open scoped NNReal RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Pinball loss definition, identities, and convex regularity -/

section PinballLossBasic

/-- The pinball (quantile) loss $\rho_\tau(\xi) = \max(\tau \xi, (\tau - 1)\xi)$ for quantile
level $\tau \in \mathbb{R}$ and residual $\xi \in \mathbb{R}$, equal to $\tau \xi$ when
$\xi > 0$ and $(\tau - 1)\xi$ when $\xi \le 0$. -/
@[expose] noncomputable def pinballLoss (τ ξ : ℝ) : ℝ :=
  if 0 < ξ then τ * ξ else (τ - 1) * ξ

/-- Definitional formula for `PaperLib.Optimization.pinballLoss`. -/
lemma pinballLoss_def (τ ξ : ℝ) :
    pinballLoss τ ξ = if 0 < ξ then τ * ξ else (τ - 1) * ξ := rfl

/-- Positive branch of `PaperLib.Optimization.pinballLoss`: for `0 < ξ`,
`pinballLoss τ ξ = τ * ξ`. -/
@[simp, grind =]
lemma pinballLoss_pos (τ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    pinballLoss τ ξ = τ * ξ := by
  rw [pinballLoss_def, ite_eq_left hξ]

/-- Nonpositive branch of `PaperLib.Optimization.pinballLoss`: for `ξ ≤ 0`,
`pinballLoss τ ξ = (τ - 1) * ξ`. -/
@[simp, grind =]
lemma pinballLoss_nonpos (τ : ℝ) {ξ : ℝ} (hξ : ξ ≤ 0) :
    pinballLoss τ ξ = (τ - 1) * ξ := by
  rw [pinballLoss_def, ite_eq_right (not_lt.mpr hξ)]

/-- Evaluating `PaperLib.Optimization.pinballLoss τ` at `0` gives `0`. -/
lemma pinballLoss_zero (τ : ℝ) : pinballLoss τ 0 = 0 := by
  rw [pinballLoss_nonpos τ le_rfl, mul_zero]

/-- Strict negative branch of `PaperLib.Optimization.pinballLoss`: for `ξ < 0`,
`pinballLoss τ ξ = (τ - 1) * ξ`. -/
lemma pinballLoss_neg (τ : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    pinballLoss τ ξ = (τ - 1) * ξ :=
  pinballLoss_nonpos τ hξ.le

/-- Pointwise maximum representation `pinballLoss τ ξ = max (τ * ξ) ((τ - 1) * ξ)` valid for all
real parameters `τ` and `ξ`. -/
theorem pinballLoss_eq_max (τ ξ : ℝ) :
    pinballLoss τ ξ = max (τ * ξ) ((τ - 1) * ξ) := by
  rcases lt_or_ge 0 ξ with hξ | hξ
  · rw [pinballLoss_pos τ hξ, max_eq_left (by linarith)]
  · rw [pinballLoss_nonpos τ hξ, max_eq_right (by linarith)]

/-- Symmetric linear-plus-absolute-value decomposition of `PaperLib.Optimization.pinballLoss`:
`pinballLoss τ ξ = (τ - 1 / 2) * ξ + |ξ| / 2`. -/
theorem pinballLoss_eq_linear_add_half_abs (τ ξ : ℝ) :
    pinballLoss τ ξ = (τ - 1 / 2) * ξ + |ξ| / 2 := by
  rcases lt_or_ge 0 ξ with hξ | hξ
  · rw [pinballLoss_pos τ hξ, abs_of_pos hξ]
    ring
  · rw [pinballLoss_nonpos τ hξ, abs_of_nonpos hξ]
    ring

/-- Reflection symmetry of `PaperLib.Optimization.pinballLoss`: negating the residual reflects `τ`
to `1 - τ`. -/
theorem pinballLoss_neg_arg (τ ξ : ℝ) :
    pinballLoss τ (-ξ) = pinballLoss (1 - τ) ξ := by
  rw [pinballLoss_eq_linear_add_half_abs, pinballLoss_eq_linear_add_half_abs, abs_neg]
  ring

/-- Complementarity identity: summing `pinballLoss τ ξ` and `pinballLoss (1 - τ) ξ` recovers
`|ξ|`. -/
theorem pinballLoss_add_one_sub (τ ξ : ℝ) :
    pinballLoss τ ξ + pinballLoss (1 - τ) ξ = |ξ| := by
  rw [pinballLoss_eq_linear_add_half_abs, pinballLoss_eq_linear_add_half_abs]
  ring

/-- Positive homogeneity of `PaperLib.Optimization.pinballLoss`: for `0 ≤ c`,
`pinballLoss τ (c * ξ) = c * pinballLoss τ ξ`. -/
theorem pinballLoss_smul_of_nonneg (τ : ℝ) {c : ℝ} (hc : 0 ≤ c) (ξ : ℝ) :
    pinballLoss τ (c * ξ) = c * pinballLoss τ ξ := by
  rw [pinballLoss_eq_linear_add_half_abs, pinballLoss_eq_linear_add_half_abs, abs_mul,
    abs_of_nonneg hc]
  ring

/-- Nonnegativity of `PaperLib.Optimization.pinballLoss` when `τ ∈ [0, 1]`. -/
theorem pinballLoss_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (ξ : ℝ) :
    0 ≤ pinballLoss τ ξ := by
  rcases lt_or_ge 0 ξ with hξ | hξ
  · rw [pinballLoss_pos τ hξ]
    exact mul_nonneg hτ0 hξ.le
  · rw [pinballLoss_nonpos τ hξ]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hτ1) hξ

/-- Global convexity of `pinballLoss τ` on `Set.univ` for every `τ : ℝ`. -/
theorem convexOn_pinballLoss (τ : ℝ) :
    ConvexOn ℝ Set.univ (pinballLoss τ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul, pinballLoss_eq_max]
  refine max_le ?_ ?_
  · calc
      τ * (a * x + b * y) = a * (τ * x) + b * (τ * y) := by ring
      _ ≤ a * max (τ * x) ((τ - 1) * x) + b * max (τ * y) ((τ - 1) * y) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  · calc
      (τ - 1) * (a * x + b * y) = a * ((τ - 1) * x) + b * ((τ - 1) * y) := by ring
      _ ≤ a * max (τ * x) ((τ - 1) * x) + b * max (τ * y) ((τ - 1) * y) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

/-- Continuity of `pinballLoss τ` on `ℝ` for every `τ : ℝ`. -/
@[continuity, fun_prop]
theorem continuous_pinballLoss (τ : ℝ) : Continuous (pinballLoss τ) := by
  rw [show pinballLoss τ = fun ξ ↦ max (τ * ξ) ((τ - 1) * ξ) from
    funext (pinballLoss_eq_max τ)]
  fun_prop

/-- The extended-real coercion of `pinballLoss τ` is proper for every `τ : ℝ`. -/
theorem isProper_pinballLoss_ereal (τ : ℝ) :
    TauCeti.IsProper (fun x : ℝ ↦ (pinballLoss τ x : EReal)) :=
  TauCeti.isProper_coe (pinballLoss τ)

/-- The extended-real coercion of `pinballLoss τ` is lower semicontinuous for every `τ : ℝ`. -/
theorem lowerSemicontinuous_pinballLoss_ereal (τ : ℝ) :
    LowerSemicontinuous (fun x : ℝ ↦ (pinballLoss τ x : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_pinballLoss τ)).lowerSemicontinuous

/-- The extended-real coercion of `pinballLoss τ` has convex real epigraph for every `τ : ℝ`. -/
theorem convex_epigraph_pinballLoss_ereal (τ : ℝ) :
    Convex ℝ {p : ℝ × ℝ | (pinballLoss τ p.1 : EReal) ≤ p.2} := by
  have h := (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := (Set.univ : Set ℝ))
    (u := pinballLoss τ)).mp (convexOn_pinballLoss τ)
  simpa only [Set.mem_univ, ↓reduceIte] using h

end PinballLossBasic

/-! ### 2. Convex subdifferential of the pinball loss -/

section PinballSubdifferential

/-- **Subdifferential characterization of `PaperLib.Optimization.pinballLoss`**: for all
`τ, ξ, g : ℝ`, `g ∈ ∂(pinballLoss τ)(ξ)` if and only if `g = τ` when `0 < ξ`, `g ∈ [τ - 1, τ]`
when `ξ = 0`, and `g = τ - 1` when `ξ < 0`. -/
theorem mem_subdifferential_pinballLoss_iff (τ ξ g : ℝ) :
    g ∈ TauCeti.subdifferential (innerₗ ℝ) (fun x : ℝ ↦ (pinballLoss τ x : EReal)) ξ ↔
      (0 < ξ → g = τ) ∧ (ξ = 0 → τ - 1 ≤ g ∧ g ≤ τ) ∧ (ξ < 0 → g = τ - 1) := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  constructor
  · intro h
    refine ⟨fun hξ ↦ ?_, fun hξ ↦ ?_, fun hξ ↦ ?_⟩
    · have h1 := h (2 * ξ)
      have h2 := h (ξ / 2)
      rw [pinballLoss_pos τ hξ, pinballLoss_pos τ (by linarith)] at h1
      rw [pinballLoss_pos τ hξ, pinballLoss_pos τ (by linarith)] at h2
      have hle : g * ξ ≤ τ * ξ := by linarith
      have hge : τ * (ξ / 2) ≤ g * (ξ / 2) := by linarith
      exact le_antisymm (le_of_mul_le_mul_right hle hξ)
        (le_of_mul_le_mul_right hge (half_pos hξ))
    · subst hξ
      have h1 := h 1
      have h2 := h (-1)
      rw [pinballLoss_zero, pinballLoss_pos τ zero_lt_one] at h1
      rw [pinballLoss_zero, pinballLoss_nonpos τ (by norm_num)] at h2
      exact ⟨by linarith, by linarith⟩
    · have h1 := h (2 * ξ)
      have h2 := h (ξ / 2)
      rw [pinballLoss_nonpos τ hξ.le, pinballLoss_nonpos τ (by linarith)] at h1
      rw [pinballLoss_nonpos τ hξ.le, pinballLoss_nonpos τ (by linarith)] at h2
      have hpos : 0 < -ξ := neg_pos.mpr hξ
      have hle1 : (-g) * (-ξ) ≤ (-(τ - 1)) * (-ξ) := by linarith
      have hle2 : (-(τ - 1)) * (-ξ / 2) ≤ (-g) * (-ξ / 2) := by linarith
      have hg1 : τ - 1 ≤ g := by linarith [le_of_mul_le_mul_right hle1 hpos]
      have hg2 : g ≤ τ - 1 := by linarith [le_of_mul_le_mul_right hle2 (half_pos hpos)]
      exact le_antisymm hg2 hg1
  · rintro ⟨hpos, hzero, hneg⟩ x'
    have hupper_pos : τ * x' ≤ pinballLoss τ x' := by
      rw [pinballLoss_eq_max]
      exact le_max_left _ _
    have hupper_neg : (τ - 1) * x' ≤ pinballLoss τ x' := by
      rw [pinballLoss_eq_max]
      exact le_max_right _ _
    rcases lt_trichotomy ξ 0 with hξ | rfl | hξ
    · rw [hneg hξ, pinballLoss_nonpos τ hξ.le]
      linarith
    · obtain ⟨hg1, hg2⟩ := hzero rfl
      rw [pinballLoss_zero, zero_add, sub_zero]
      rcases le_total 0 x' with hx' | hx'
      · have hmul : g * x' ≤ τ * x' := mul_le_mul_of_nonneg_right hg2 hx'
        linarith
      · have hmul : g * x' ≤ (τ - 1) * x' := mul_le_mul_of_nonpos_right hg1 hx'
        linarith
    · rw [hpos hξ, pinballLoss_pos τ hξ]
      linarith

/-- On `(0, ∞)`, the subdifferential of `pinballLoss τ` is the singleton `{τ}`. -/
theorem subdifferential_pinballLoss_pos (τ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    TauCeti.subdifferential (innerₗ ℝ) (fun x : ℝ ↦ (pinballLoss τ x : EReal)) ξ = {τ} := by
  ext g
  rw [mem_subdifferential_pinballLoss_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1 hξ,
    fun h ↦ ⟨fun _ ↦ h, fun h0 ↦ absurd h0 hξ.ne', fun hn ↦ absurd hξ hn.asymm⟩⟩

/-- At the kink `ξ = 0`, the subdifferential of `pinballLoss τ` is `Set.Icc (τ - 1) τ`. -/
theorem subdifferential_pinballLoss_zero (τ : ℝ) :
    TauCeti.subdifferential (innerₗ ℝ) (fun x : ℝ ↦ (pinballLoss τ x : EReal)) 0 =
      Set.Icc (τ - 1) τ := by
  ext g
  rw [mem_subdifferential_pinballLoss_iff, Set.mem_Icc]
  simp

/-- On `(-∞, 0)`, the subdifferential of `pinballLoss τ` is the singleton `{τ - 1}`. -/
theorem subdifferential_pinballLoss_neg (τ : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    TauCeti.subdifferential (innerₗ ℝ) (fun x : ℝ ↦ (pinballLoss τ x : EReal)) ξ = {τ - 1} := by
  ext g
  rw [mem_subdifferential_pinballLoss_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.2.2 hξ,
    fun h ↦ ⟨fun hp ↦ absurd hp hξ.asymm, fun h0 ↦ absurd h0 hξ.ne, fun _ ↦ h⟩⟩

end PinballSubdifferential

/-! ### 3. Legendre–Fenchel conjugates of `pinballLoss` and `weightedL1` -/

section Conjugates

private lemma ereal_eq_top_of_forall_coe_le {a : EReal} (h : ∀ r : ℝ, (r : EReal) ≤ a) :
    a = ⊤ := by
  induction a using EReal.rec with
  | bot => exact absurd (h 0) (by simp)
  | coe s =>
    have hlt := EReal.coe_le_coe_iff.mp (h (s + 1))
    linarith
  | top => rfl

/-- On the dual interval `τ - 1 ≤ ν ≤ τ`, the Legendre--Fenchel conjugate of `pinballLoss τ`
vanishes. -/
theorem fenchelConjugate_pinballLoss_eq_zero {τ ν : ℝ} (hlo : τ - 1 ≤ ν) (hhi : ν ≤ τ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ (pinballLoss τ x : EReal)) ν = 0 := by
  have hν_sub :
      ν ∈ TauCeti.subdifferential (innerₗ ℝ) (fun x : ℝ ↦ (pinballLoss τ x : EReal)) 0 :=
    (mem_subdifferential_pinballLoss_iff τ 0 ν).mpr
      ⟨fun h ↦ absurd h (lt_irrefl 0), fun _ ↦ ⟨hlo, hhi⟩, fun h ↦ absurd h (lt_irrefl 0)⟩
  simpa only [map_zero, LinearMap.zero_apply, EReal.coe_zero, pinballLoss_zero, sub_zero] using
    TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ ℝ) hν_sub

/-- Strictly outside `[τ - 1, τ]`, the Legendre--Fenchel conjugate of `pinballLoss τ` is `⊤`. -/
theorem fenchelConjugate_pinballLoss_eq_top {τ ν : ℝ} (hν : ν < τ - 1 ∨ τ < ν) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ (pinballLoss τ x : EReal)) ν = ⊤ := by
  refine ereal_eq_top_of_forall_coe_le fun r ↦ ?_
  rcases hν with hlt | hgt
  · set δ : ℝ := (τ - 1) - ν
    have hδ : 0 < δ := sub_pos.mpr hlt
    set x : ℝ := -max ((r + 1) / δ) 1
    have hx_neg : x ≤ -1 := neg_le_neg (le_max_right _ 1)
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
      (fun u : ℝ ↦ (pinballLoss τ u : EReal)) x ν
    refine le_trans ?_ hsub
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, pinballLoss_nonpos τ (by linarith)]
    have hx_bound : (r + 1) / δ ≤ -x := by simp [x]
    have hmul : r + 1 ≤ (-x) * δ := (div_le_iff₀ hδ).mp hx_bound
    have hid : ν * x - (τ - 1) * x = (-x) * δ := by
      dsimp only [δ]
      ring
    linarith
  · set δ : ℝ := ν - τ
    have hδ : 0 < δ := sub_pos.mpr hgt
    set x : ℝ := max ((r + 1) / δ) 1
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
      (fun u : ℝ ↦ (pinballLoss τ u : EReal)) x ν
    refine le_trans ?_ hsub
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, pinballLoss_pos τ hx_pos]
    have hx_bound : (r + 1) / δ ≤ x := le_max_left _ 1
    have hmul : r + 1 ≤ x * δ := (div_le_iff₀ hδ).mp hx_bound
    have hid : ν * x - τ * x = x * δ := by
      dsimp only [δ]
      ring
    linarith

/-- Indicator formula for the Legendre--Fenchel conjugate of `PaperLib.Optimization.pinballLoss`. -/
theorem fenchelConjugate_pinballLoss_eq_ite (τ ν : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ (pinballLoss τ x : EReal)) ν =
      if τ - 1 ≤ ν ∧ ν ≤ τ then (0 : EReal) else ⊤ := by
  by_cases h : τ - 1 ≤ ν ∧ ν ≤ τ
  · rw [ite_eq_left h]
    exact fenchelConjugate_pinballLoss_eq_zero h.1 h.2
  · rw [ite_eq_right h]
    rw [not_and_or, not_le, not_le] at h
    exact fenchelConjugate_pinballLoss_eq_top h

/-- On the $\ell_\infty$ ball `∀ k, |w k| ≤ ω`, the Legendre--Fenchel conjugate of `weightedL1 ω`
vanishes (`0 ≤ ω`). -/
theorem fenchelConjugate_weightedL1_eq_zero {ι : Type*} [Fintype ι] {ω : ℝ} (hω : 0 ≤ ω)
    {w : EuclideanSpace ℝ ι} (hw : ∀ k : ι, |w k| ≤ ω) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
        (fun x : EuclideanSpace ℝ ι ↦ (weightedL1 ω x : EReal)) w = 0 := by
  have hw_sub :
      w ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
        (fun x : EuclideanSpace ℝ ι ↦ (weightedL1 ω x : EReal)) 0 :=
    (mem_subdifferential_weightedL1_iff hω 0 w).mpr
      ⟨hw, fun k hk ↦ absurd hk (by simp), fun k hk ↦ absurd hk (by simp)⟩
  simpa only [map_zero, LinearMap.zero_apply, EReal.coe_zero, weightedL1_zero, sub_zero] using
    TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ ι)) hw_sub

/-- Strictly outside the $\ell_\infty$ ball (`∃ k, ω < |w k|`), the Legendre--Fenchel conjugate of
`weightedL1 ω` is `⊤` (`0 ≤ ω`). -/
theorem fenchelConjugate_weightedL1_eq_top {ι : Type*} [Fintype ι] {ω : ℝ} (hω : 0 ≤ ω)
    {w : EuclideanSpace ℝ ι} (hw : ∃ k : ι, ω < |w k|) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
        (fun x : EuclideanSpace ℝ ι ↦ (weightedL1 ω x : EReal)) w = ⊤ := by
  classical
  obtain ⟨k₀, hk₀⟩ := hw
  set δ : ℝ := |w k₀| - ω
  have hδ : 0 < δ := sub_pos.mpr hk₀
  have hwk_ne : w k₀ ≠ 0 := abs_pos.mp (lt_of_le_of_lt hω hk₀)
  refine ereal_eq_top_of_forall_coe_le fun r ↦ ?_
  set t : ℝ := max ((r + 1) / δ) 1
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  let x : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 (fun j ↦ if j = k₀ then t * Real.sign (w k₀) else 0)
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
    (fun u : EuclideanSpace ℝ ι ↦ (weightedL1 ω u : EReal)) x w
  refine le_trans ?_ hsub
  change (r : EReal) ≤ ((innerₗ (EuclideanSpace ℝ ι) x w : ℝ) : EReal) -
    ((ω * ∑ j : ι, |x j| : ℝ) : EReal)
  rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have hinner : ∑ j : ι, w j * x j = t * |w k₀| := by
    rw [Finset.sum_eq_single k₀]
    · simp only [x, ↓reduceIte]
      rcases lt_trichotomy (w k₀) 0 with hw_neg | hw_zero | hw_pos
      · rw [Real.sign_of_neg hw_neg, abs_of_neg hw_neg]
        ring
      · exact absurd hw_zero hwk_ne
      · rw [Real.sign_of_pos hw_pos, abs_of_pos hw_pos]
        ring
    · intro j _ hjk
      simp [x, hjk]
    · intro hk_mem
      exact absurd (Finset.mem_univ k₀) hk_mem
  have hnorm1 : ∑ j : ι, |x j| = t := by
    rw [Finset.sum_eq_single k₀]
    · simp only [x, ↓reduceIte, abs_mul, abs_of_pos ht_pos]
      rcases lt_trichotomy (w k₀) 0 with hw_neg | hw_zero | hw_pos
      · rw [Real.sign_of_neg hw_neg, abs_neg, abs_one, mul_one]
      · exact absurd hw_zero hwk_ne
      · rw [Real.sign_of_pos hw_pos, abs_one, mul_one]
    · intro j _ hjk
      simp [x, hjk]
    · intro hk_mem
      exact absurd (Finset.mem_univ k₀) hk_mem
  rw [hinner, hnorm1]
  have ht_bound : (r + 1) / δ ≤ t := le_max_left _ 1
  have hmul : r + 1 ≤ t * δ := (div_le_iff₀ hδ).mp ht_bound
  have hid : t * |w k₀| - ω * t = t * δ := by
    dsimp only [δ]
    ring
  linarith

/-- Indicator formula for the Legendre--Fenchel conjugate of `Optimization.weightedL1` when
`0 ≤ ω`. -/
theorem fenchelConjugate_weightedL1_eq_ite {ι : Type*} [Fintype ι] {ω : ℝ} (hω : 0 ≤ ω)
    (w : EuclideanSpace ℝ ι) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
        (fun x : EuclideanSpace ℝ ι ↦ (weightedL1 ω x : EReal)) w =
      if ∀ k : ι, |w k| ≤ ω then (0 : EReal) else ⊤ := by
  by_cases h : ∀ k : ι, |w k| ≤ ω
  · rw [ite_eq_left h]
    exact fenchelConjugate_weightedL1_eq_zero hω h
  · rw [ite_eq_right h]
    push Not at h
    exact fenchelConjugate_weightedL1_eq_top hω h

end Conjugates

/-! ### 4. Proximal mapping of the pinball loss -/

section PinballProximal

/-- Asymmetric proximal shrinkage operator `PaperLib.Optimization.pinballProx` of `pinballLoss τ`
at unit step: `ξ - τ` for `τ ≤ ξ`, `ξ - (τ - 1)` for `ξ ≤ τ - 1`, and `0` on `(τ - 1, τ)`. -/
@[expose] noncomputable def pinballProx (τ ξ : ℝ) : ℝ :=
  if τ ≤ ξ then ξ - τ else if ξ ≤ τ - 1 then ξ - (τ - 1) else 0

/-- Definitional formula for `PaperLib.Optimization.pinballProx`. -/
lemma pinballProx_def (τ ξ : ℝ) :
    pinballProx τ ξ = if τ ≤ ξ then ξ - τ else if ξ ≤ τ - 1 then ξ - (τ - 1) else 0 := rfl

/-- Upper active branch of `PaperLib.Optimization.pinballProx`: for `τ ≤ ξ`,
`pinballProx τ ξ = ξ - τ`. -/
@[simp, grind =]
lemma pinballProx_of_le (τ : ℝ) {ξ : ℝ} (hξ : τ ≤ ξ) :
    pinballProx τ ξ = ξ - τ := by
  rw [pinballProx_def, ite_eq_left hξ]

/-- Lower active branch of `PaperLib.Optimization.pinballProx`: for `ξ ≤ τ - 1`,
`pinballProx τ ξ = ξ - (τ - 1)`. -/
@[simp, grind =]
lemma pinballProx_of_le_sub_one (τ : ℝ) {ξ : ℝ} (hξ : ξ ≤ τ - 1) :
    pinballProx τ ξ = ξ - (τ - 1) := by
  rw [pinballProx_def, ite_eq_right (by linarith), ite_eq_left hξ]

/-- Deadzone branch of `PaperLib.Optimization.pinballProx`: for `τ - 1 < ξ` and `ξ < τ`,
`pinballProx τ ξ = 0`. -/
@[simp, grind =]
lemma pinballProx_of_lt_of_lt {τ ξ : ℝ} (hlo : τ - 1 < ξ) (hhi : ξ < τ) :
    pinballProx τ ξ = 0 := by
  rw [pinballProx_def, ite_eq_right (not_le.mpr hhi), ite_eq_right (not_le.mpr hlo)]

/-- Dual clamping representation (Moreau decomposition): `ξ - pinballProx τ ξ` equals the
Euclidean projection `max (τ - 1) (min ξ τ)` onto `[τ - 1, τ]`. -/
theorem sub_pinballProx_eq_max_min (τ ξ : ℝ) :
    ξ - pinballProx τ ξ = max (τ - 1) (min ξ τ) := by
  rcases le_total τ ξ with hhi | hhi
  · rw [pinballProx_of_le τ hhi, min_eq_right hhi, max_eq_right (by linarith)]
    ring
  · rcases le_total ξ (τ - 1) with hlo | hlo
    · rw [pinballProx_of_le_sub_one τ hlo, min_eq_left hhi, max_eq_left hlo]
      ring
    · rcases eq_or_lt_of_le hhi with rfl | hhi'
      · rw [pinballProx_of_le ξ le_rfl, min_eq_right le_rfl, max_eq_right (by linarith)]
        ring
      · rcases eq_or_lt_of_le hlo with hlo' | hlo'
        · rw [← hlo', pinballProx_of_le_sub_one τ le_rfl, min_eq_left (by linarith),
            max_eq_left le_rfl]
          ring
        · rw [pinballProx_of_lt_of_lt hlo' hhi', sub_zero, min_eq_left hhi, max_eq_right hlo]

/-- The proximal residual `ξ - pinballProx τ ξ` always belongs to `[τ - 1, τ]`. -/
theorem sub_pinballProx_mem_Icc (τ ξ : ℝ) :
    ξ - pinballProx τ ξ ∈ Set.Icc (τ - 1) τ := by
  rw [sub_pinballProx_eq_max_min, Set.mem_Icc]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- **Exact 1D pinball proximal subgradient inclusion**: for all `τ, ξ : ℝ`,
`ξ - pinballProx τ ξ ∈ ∂(pinballLoss τ)(pinballProx τ ξ)`. -/
theorem sub_pinballProx_mem_subdifferential (τ ξ : ℝ) :
    (ξ - pinballProx τ ξ) ∈
      TauCeti.subdifferential (innerₗ ℝ) (fun u : ℝ ↦ (pinballLoss τ u : EReal))
        (pinballProx τ ξ) := by
  rw [mem_subdifferential_pinballLoss_iff]
  rcases le_total τ ξ with hhi | hhi
  · rw [pinballProx_of_le τ hhi]
    refine ⟨fun _ ↦ by ring, fun _ ↦ ⟨by linarith, by linarith⟩, fun h ↦ absurd h (by linarith)⟩
  · rcases le_total ξ (τ - 1) with hlo | hlo
    · rw [pinballProx_of_le_sub_one τ hlo]
      refine ⟨fun h ↦ absurd h (by linarith), fun _ ↦ ⟨by linarith, by linarith⟩,
        fun _ ↦ by ring⟩
    · rcases eq_or_lt_of_le hhi with rfl | hhi'
      · rw [pinballProx_of_le ξ le_rfl]
        refine ⟨fun h ↦ absurd h (by linarith), fun _ ↦ ⟨by linarith, by linarith⟩,
          fun h ↦ absurd h (by linarith)⟩
      · rcases eq_or_lt_of_le hlo with hlo' | hlo'
        · rw [← hlo', pinballProx_of_le_sub_one τ le_rfl]
          refine ⟨fun h ↦ absurd h (by linarith), fun _ ↦ ⟨by linarith, by linarith⟩,
            fun h ↦ absurd h (by linarith)⟩
        · rw [pinballProx_of_lt_of_lt hlo' hhi', sub_zero]
          exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun _ ↦ ⟨hlo, hhi⟩,
            fun h ↦ absurd h (lt_irrefl 0)⟩

/-- **Strong quadratic proximal gap for `PaperLib.Optimization.pinballProx`**: for all
`τ, ξ, u : ℝ`,
`pinballLoss τ (pinballProx τ ξ) + (1 / 2) * (pinballProx τ ξ - ξ) ^ 2 +
  (1 / 2) * (u - pinballProx τ ξ) ^ 2 ≤ pinballLoss τ u + (1 / 2) * (u - ξ) ^ 2`. -/
theorem proximal_gap_pinballProx (τ ξ u : ℝ) :
    pinballLoss τ (pinballProx τ ξ) + (1 / 2) * (pinballProx τ ξ - ξ) ^ 2 +
        (1 / 2) * (u - pinballProx τ ξ) ^ 2 ≤
      pinballLoss τ u + (1 / 2) * (u - ξ) ^ 2 := by
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ ℝ) (pinballLoss τ)).mp
    (sub_pinballProx_mem_subdifferential τ ξ) u
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hsub
  nlinarith

/-- **Global proximal optimality of `PaperLib.Optimization.pinballProx`**: `pinballProx τ ξ`
minimizes `u ↦ pinballLoss τ u + (1 / 2) * (u - ξ) ^ 2` globally on `Set.univ`. -/
theorem isMinOn_pinballProx (τ ξ : ℝ) :
    IsMinOn (fun u : ℝ ↦ pinballLoss τ u + (1 / 2) * (u - ξ) ^ 2) Set.univ
      (pinballProx τ ξ) := fun u _ ↦
  le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _)))
    (proximal_gap_pinballProx τ ξ u)

/-- Closed-form Moreau--Yosida resolvent of `pinballLoss τ` for any positive step size
`0 < lam : ℝ≥0`. -/
theorem moreauYosidaResolvent_pinballLoss_eq_singleton_of_pos (τ : ℝ) {lam : ℝ≥0} (hlam : 0 < lam)
    (ξ : ℝ) :
    TauCeti.moreauYosidaResolvent (fun u : ℝ ↦ (pinballLoss τ u : EReal)) lam ξ =
      {(lam : ℝ) * pinballProx τ (ξ / lam)} := by
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  set q : ℝ := pinballProx τ (ξ / lam)
  set p : ℝ := (lam : ℝ) * q
  have hsub : ((lam : ℝ)⁻¹ • (ξ - p)) ∈
      TauCeti.subdifferential (innerₗ ℝ) (fun u : ℝ ↦ (pinballLoss τ u : EReal)) p := by
    have hq_sub := sub_pinballProx_mem_subdifferential τ (ξ / lam)
    rw [mem_subdifferential_pinballLoss_iff] at hq_sub ⊢
    have hinv_eq : ((lam : ℝ)⁻¹ • (ξ - p)) = ξ / lam - q := by
      simp only [p, smul_eq_mul]
      field_simp [hlam_pos.ne']
    rw [hinv_eq]
    refine ⟨fun hp ↦ hq_sub.1 ((mul_pos_iff_of_pos_left hlam_pos).mp hp),
      fun hp ↦ hq_sub.2.1 ((mul_eq_zero_iff_left hlam_pos.ne').mp hp),
      fun hp ↦ hq_sub.2.2 (by nlinarith)⟩
  have hp_mem : p ∈ TauCeti.moreauYosidaResolvent (fun u : ℝ ↦ (pinballLoss τ u : EReal)) lam ξ :=
    (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
      (isProper_pinballLoss_ereal τ) (convex_epigraph_pinballLoss_ereal τ) hlam).mpr hsub
  have hsubsing := TauCeti.subsingleton_moreauYosidaResolvent
    (isProper_pinballLoss_ereal τ) (convex_epigraph_pinballLoss_ereal τ) hlam ξ
  ext y
  rw [Set.mem_singleton_iff]
  exact ⟨fun hy ↦ hsubsing hy hp_mem, fun hy ↦ hy ▸ hp_mem⟩

/-- Closed-form Moreau--Yosida resolvent of `pinballLoss τ` at unit step size `1`. -/
theorem moreauYosidaResolvent_pinballLoss_eq_singleton (τ ξ : ℝ) :
    TauCeti.moreauYosidaResolvent (fun u : ℝ ↦ (pinballLoss τ u : EReal)) 1 ξ =
      {pinballProx τ ξ} := by
  simpa using moreauYosidaResolvent_pinballLoss_eq_singleton_of_pos τ zero_lt_one ξ

/-- Closed-form `TauCeti.proximalMap` of `pinballLoss τ` for any positive step size
`0 < lam : ℝ≥0`. -/
theorem proximalMap_pinballLoss_of_pos (τ : ℝ) {lam : ℝ≥0} (hlam : 0 < lam) (ξ : ℝ) :
    TauCeti.proximalMap (fun u : ℝ ↦ (pinballLoss τ u : EReal)) lam ξ =
      (lam : ℝ) * pinballProx τ (ξ / lam) := by
  have hne :
      (TauCeti.moreauYosidaResolvent (fun u : ℝ ↦ (pinballLoss τ u : EReal)) lam ξ).Nonempty := by
    rw [moreauYosidaResolvent_pinballLoss_eq_singleton_of_pos τ hlam ξ]
    exact Set.singleton_nonempty _
  have hmem := TauCeti.proximalMap_mem_of_nonempty hne
  rwa [moreauYosidaResolvent_pinballLoss_eq_singleton_of_pos τ hlam ξ,
    Set.mem_singleton_iff] at hmem

/-- Closed-form `TauCeti.proximalMap` of `pinballLoss τ` at unit step size `1`. -/
theorem proximalMap_pinballLoss (τ ξ : ℝ) :
    TauCeti.proximalMap (fun u : ℝ ↦ (pinballLoss τ u : EReal)) 1 ξ = pinballProx τ ξ := by
  simpa using proximalMap_pinballLoss_of_pos τ zero_lt_one ξ

/-- Closed-form `VariationalAnalysis.proximalOp` of `pinballLoss τ` for any positive step size
`0 < lam : ℝ≥0`. -/
theorem proximalOp_pinballLoss_of_pos (τ : ℝ) {lam : ℝ≥0} (hlam : 0 < lam) (ξ : ℝ) :
    VariationalAnalysis.proximalOp (fun u : ℝ ↦ (pinballLoss τ u : EReal)) lam ξ =
      (lam : ℝ) * pinballProx τ (ξ / lam) :=
  VariationalAnalysis.proximalOp_eq_of_moreauYosidaResolvent_eq_singleton
    (moreauYosidaResolvent_pinballLoss_eq_singleton_of_pos τ hlam ξ)

/-- Closed-form `VariationalAnalysis.proximalOp` of `pinballLoss τ` at unit step size `1`. -/
theorem proximalOp_pinballLoss (τ ξ : ℝ) :
    VariationalAnalysis.proximalOp (fun u : ℝ ↦ (pinballLoss τ u : EReal)) 1 ξ =
      pinballProx τ ξ :=
  VariationalAnalysis.proximalOp_eq_of_moreauYosidaResolvent_eq_singleton
    (moreauYosidaResolvent_pinballLoss_eq_singleton τ ξ)

end PinballProximal

end PaperLib.Optimization

/-! ### 5. Sign-product soft thresholding and `proximalOp` for `weightedL1` -/

section RealSoftThreshold

open Real

namespace PaperLib.Real

/-- Sign-product representation of scalar soft thresholding: for `0 ≤ lam` and `x : ℝ`,
`Real.softThreshold lam x = max (|x| - lam) 0 * Real.sign x`. -/
theorem softThreshold_eq_max_sub_mul_sign {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    softThreshold lam x = max (|x| - lam) 0 * _root_.Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [_root_.Real.sign_of_neg hx, abs_of_neg hx]
    rcases le_or_gt (-x) lam with hle | hgt
    · have habs : |x| ≤ lam := by rwa [abs_of_neg hx]
      rw [softThreshold_of_abs_le habs, max_eq_right (by linarith), zero_mul]
    · rw [softThreshold_of_le_neg hlam (by linarith), max_eq_left (by linarith)]
      ring
  · rw [_root_.Real.sign_zero, mul_zero, softThreshold_zero_right_of_nonneg hlam]
  · rw [_root_.Real.sign_of_pos hx, mul_one, abs_of_pos hx]
    rcases le_or_gt x lam with hle | hgt
    · have habs : |x| ≤ lam := by rwa [abs_of_pos hx]
      rw [softThreshold_of_abs_le habs, max_eq_right (by linarith)]
    · rw [softThreshold_of_ge hlam hgt.le, max_eq_left (by linarith)]

end PaperLib.Real

end RealSoftThreshold

namespace PaperLib.Optimization

section WeightedL1ProximalOp

/-- **Exact `VariationalAnalysis.proximalOp` formula for `weightedL1`**: for `0 ≤ ω` and
`0 < τ`, the Hilbert proximal operator of `weightedL1 ω` with step `τ` is coordinatewise soft
thresholding with threshold `τ * ω`. -/
theorem proximalOp_weightedL1 {ι : Type*} [Fintype ι] {ω : ℝ} (hω : 0 ≤ ω)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : EuclideanSpace ℝ ι) :
    VariationalAnalysis.proximalOp
        (fun z : EuclideanSpace ℝ ι ↦ (weightedL1 ω z : EReal)) τ x =
      EuclideanSpace.softThreshold ((τ : ℝ) * ω) x := by
  let φ : EuclideanSpace ℝ ι → EReal := fun z ↦ (weightedL1 ω z : EReal)
  have hres : TauCeti.moreauYosidaResolvent φ τ x =
      {EuclideanSpace.softThreshold ((τ : ℝ) * ω) x} := by
    rw [@TauCeti.moreauYosidaResolvent_eq_singleton_proximalMap (EuclideanSpace ℝ ι) _ _ _ φ τ
      (isProper_weightedL1_ereal ω) (convex_epigraph_weightedL1_ereal hω)
      (lowerSemicontinuous_weightedL1_ereal ω) hτ x, proximalMap_weightedL1 hω hτ x]
  exact VariationalAnalysis.proximalOp_eq_of_moreauYosidaResolvent_eq_singleton hres

/-- Coordinatewise sign-product formula for `VariationalAnalysis.proximalOp` applied to
`weightedL1 ω` (`0 ≤ ω`, `0 < τ`). -/
theorem proximalOp_weightedL1_apply {ι : Type*} [Fintype ι] {ω : ℝ} (hω : 0 ≤ ω)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : EuclideanSpace ℝ ι) (k : ι) :
    VariationalAnalysis.proximalOp
        (fun z : EuclideanSpace ℝ ι ↦ (weightedL1 ω z : EReal)) τ x k =
      max (|x k| - (τ : ℝ) * ω) 0 * Real.sign (x k) := by
  rw [proximalOp_weightedL1 hω hτ x, EuclideanSpace.softThreshold_apply,
    PaperLib.Real.softThreshold_eq_max_sub_mul_sign (mul_nonneg (NNReal.coe_nonneg τ) hω)]

end WeightedL1ProximalOp

/-! ### 6. Nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive and negative subdifferential witnesses for `PaperLib.Optimization.pinballLoss` at the
interior median quantile level `τ = 1 / 2` and kink `ξ = 0`. -/
private theorem exists_pinballLoss_subdifferential_witness :
    ∃ τ g₁ g₂ : ℝ, 0 < τ ∧ τ < 1 ∧
      g₁ ∈ TauCeti.subdifferential (innerₗ ℝ) (fun x : ℝ ↦ (pinballLoss τ x : EReal)) 0 ∧
      g₂ ∉ TauCeti.subdifferential (innerₗ ℝ) (fun x : ℝ ↦ (pinballLoss τ x : EReal)) 0 := by
  refine ⟨1 / 2, 1 / 4, 1, by norm_num, by norm_num, ?_, ?_⟩
  · rw [mem_subdifferential_pinballLoss_iff]
    refine ⟨fun h ↦ absurd h (lt_irrefl 0), fun _ ↦ ⟨by norm_num, by norm_num⟩,
      fun h ↦ absurd h (lt_irrefl 0)⟩
  · rw [mem_subdifferential_pinballLoss_iff]
    intro h
    have hle := (h.2.1 rfl).2
    norm_num at hle

/-- Positive and negative Fenchel-conjugate witnesses for `PaperLib.Optimization.pinballLoss` at
the interior median quantile level `τ = 1 / 2`, separating the dual interval `[-1 / 2, 1 / 2]` from
its complement. -/
private theorem exists_pinballLoss_conjugate_witness :
    ∃ τ ν₁ ν₂ : ℝ, 0 < τ ∧ τ < 1 ∧
      TauCeti.fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ (pinballLoss τ x : EReal)) ν₁ = 0 ∧
      TauCeti.fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ (pinballLoss τ x : EReal)) ν₂ = ⊤ := by
  refine ⟨1 / 2, 0, 1, by norm_num, by norm_num, ?_, ?_⟩
  · exact fenchelConjugate_pinballLoss_eq_zero (by norm_num) (by norm_num)
  · exact fenchelConjugate_pinballLoss_eq_top (Or.inr (by norm_num))

end Witnesses

end PaperLib.Optimization
