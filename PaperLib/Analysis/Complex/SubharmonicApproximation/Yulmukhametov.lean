/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SubharmonicApproximation.Order
import PaperLib.Meta.Megatheorem

/-!
# Yulmukhametov's Subharmonic Atomization Pillar and Corollaries

This module declares the canonical missing-pillar megatheorem for R. S. Yulmukhametov's (1985)
subharmonic atomization theorem on `ℂ` together with its unconditional `@[megatheorem_corollary]`
specializations:

* **Canonical Yulmukhametov subharmonic atomization pillar
  (`thm:yulmukhametov-subharmonic-approximation`)**:
  * `PaperLib.Complex.yulmukhametov_subharmonic_approximation`: for any subharmonic function
    `u : ℂ → EReal` on `ℂ` (`Complex.IsPlurisubharmonicOn u Set.univ`) that is not identically `-∞`
    (`∃ z₀ : ℂ, ⊥ < u z₀`) and has finite subharmonic growth order at most `ρ`
    (`Complex.SubharmonicOrderLe u ρ`), there exists a single entire function `F : ℂ → ℂ`
    (`Differentiable ℂ F`) that approximates `u` in the Yulmukhametov sense at `(β, ρ)` for every
    `β > ρ` (`Complex.HasYulmukhametovApprox u F β ρ`).
* **Unconditional `@[megatheorem_corollary]` consequences
  (`cor:yulmukhametov-subharmonic-corollaries`)**:
  * `PaperLib.Complex.yulmukhametov_subharmonic_approximation_ge` and
    `PaperLib.Complex.yulmukhametov_subharmonic_approximation_all`: inclusive `β ≥ ρ` (and arbitrary
    `β : ℝ`) forms deduced under standard Lean axioms via `HasYulmukhametovApprox.mono_exponent` at
    `max β (ρ + 1) > ρ`.
  * `PaperLib.Complex.IsPlanarSubharmonic.exists_entire_yulmukhametov_approx_ge` and
    `PaperLib.Complex.IsPlanarSubharmonic.exists_entire_exceptionalSet_approx_ge`: `β ≥ ρ`
    formulations packaged over `Complex.IsPlanarSubharmonic`, including the explicit exceptional-set
    `E ⊆ ⋃ j, Metric.ball (z j) (r j)` specialization.
  * `PaperLib.Complex.yulmukhametov_subharmonic_approximation_continuous` and
    `PaperLib.Complex.yulmukhametov_subharmonic_approximation_continuous_ge`: specialization to
    continuous real-valued potentials `φ : ℂ → ℝ` satisfying the radial circle-average inequality
    `φ z ≤ Real.circleAverage (fun ζ ↦ φ (z + ζ)) 0 r` (`r > 0`).

Base cases (under standard Lean axioms) (`Complex.isPlanarSubharmonic_coe_re_mul_add_const`,
`Complex.hasYulmukhametovApprox_re_affine`, `Complex.isPlanarSubharmonic_log_norm_polynomial`,
`Complex.hasYulmukhametovApprox_log_norm_polynomial`) and hypothesis-sharpness counterexamples
(`Complex.not_isPlanarSubharmonic_bot`, `Complex.not_exists_hasYulmukhametovApprox_bot`,
`Complex.isPlanarSubharmonic_exp_norm`, `Complex.not_subharmonicOrderLe_exp_norm`,
`Complex.not_isTailRadiusLittleO_inv_sq_neg_one`) live in
`PaperLib.Analysis.Complex.SubharmonicApproximation.Order`.

## Main declarations

* `PaperLib.Complex.yulmukhametov_subharmonic_approximation`: canonical Yulmukhametov (1985,
  Theorem 4) `megatheorem`.
* `PaperLib.Complex.yulmukhametov_subharmonic_approximation_ge`,
  `PaperLib.Complex.yulmukhametov_subharmonic_approximation_all`: inclusive exponent
  `@[megatheorem_corollary]` consequences.
* `PaperLib.Complex.IsPlanarSubharmonic.exists_entire_yulmukhametov_approx_ge`,
  `PaperLib.Complex.IsPlanarSubharmonic.exists_entire_exceptionalSet_approx_ge`:
  `IsPlanarSubharmonic` and explicit exceptional-set `@[megatheorem_corollary]` consequences.
* `PaperLib.Complex.yulmukhametov_subharmonic_approximation_continuous`,
  `PaperLib.Complex.yulmukhametov_subharmonic_approximation_continuous_ge`: continuous real-valued
  circle-average `@[megatheorem_corollary]` specializations.
-/

public section

open Complex Metric Set

namespace PaperLib.Complex

/-! ### 1. Canonical Yulmukhametov subharmonic atomization pillar -/

section Pillar

/-- **Yulmukhametov's Subharmonic Atomization Theorem (Yulmukhametov, 1985)**: let `u : ℂ → EReal`
be subharmonic on `ℂ`, not identically `-∞`, and of finite subharmonic growth order at most `ρ`.
Then there exists an entire function `F : ℂ → ℂ` such that for every `β > ρ`, `F` approximates `u`
up to `C_β * Real.log ‖w‖` outside a countable union of open discs with `o(R ^ (ρ - β))` exterior
tail radius sum.

Reference: R. S. Yulmukhametov, *Approximation of subharmonic functions*, Anal. Math. 11 (1985),
257–282. -/
megatheorem yulmukhametov_subharmonic_approximation
    (u : ℂ → EReal) (ρ : ℝ)
    (hu_psh : IsPlurisubharmonicOn u univ)
    (hu_nontriv : ∃ z₀ : ℂ, ⊥ < u z₀)
    (hu_ord : SubharmonicOrderLe u ρ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ β : ℝ, ρ < β → HasYulmukhametovApprox u F β ρ

end Pillar

/-! ### 2. Unconditional inclusive-exponent and continuous specializations -/

section Corollaries

/-- **Yulmukhametov's Subharmonic Atomization Theorem (arbitrary real exponent `β`)**: because
`HasYulmukhametovApprox u F β ρ` is antitone in `β`, evaluating
`yulmukhametov_subharmonic_approximation` at `max β (ρ + 1) > ρ` yields approximation for every
`β : ℝ`. -/
@[megatheorem_corollary]
theorem yulmukhametov_subharmonic_approximation_all
    (u : ℂ → EReal) (ρ : ℝ)
    (hu_psh : IsPlurisubharmonicOn u univ)
    (hu_nontriv : ∃ z₀ : ℂ, ⊥ < u z₀)
    (hu_ord : SubharmonicOrderLe u ρ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ β : ℝ, HasYulmukhametovApprox u F β ρ := by
  obtain ⟨F, hF, happrox⟩ :=
    yulmukhametov_subharmonic_approximation u ρ hu_psh hu_nontriv hu_ord
  refine ⟨F, hF, fun β ↦ ?_⟩
  have hlt : ρ < max β (ρ + 1) := (lt_add_one ρ).trans_le (le_max_right β (ρ + 1))
  exact (happrox (max β (ρ + 1)) hlt).mono_exponent (le_max_left β (ρ + 1))

/-- **Yulmukhametov's Subharmonic Atomization Theorem (`β ≥ ρ` formulation)**: for any subharmonic
function `u : ℂ → EReal` on `ℂ` with `∃ z₀, ⊥ < u z₀` and `SubharmonicOrderLe u ρ`, there exists an
entire function `F : ℂ → ℂ` approximating `u` in the Yulmukhametov sense at `(β, ρ)` for every
`β ≥ ρ`. -/
@[megatheorem_corollary]
theorem yulmukhametov_subharmonic_approximation_ge
    (u : ℂ → EReal) (ρ : ℝ)
    (hu_psh : IsPlurisubharmonicOn u univ)
    (hu_nontriv : ∃ z₀ : ℂ, ⊥ < u z₀)
    (hu_ord : SubharmonicOrderLe u ρ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ β : ℝ, ρ ≤ β → HasYulmukhametovApprox u F β ρ := by
  obtain ⟨F, hF, happrox⟩ :=
    yulmukhametov_subharmonic_approximation_all u ρ hu_psh hu_nontriv hu_ord
  exact ⟨F, hF, fun β _ ↦ happrox β⟩

/-- **Planar subharmonic Yulmukhametov atomization (`β ≥ ρ`)**: any planar subharmonic function
`u : ℂ → EReal` of finite growth order at most `ρ` admits a single entire approximant `F : ℂ → ℂ`
in the Yulmukhametov sense at `(β, ρ)` for every `β ≥ ρ`. -/
@[megatheorem_corollary]
theorem IsPlanarSubharmonic.exists_entire_yulmukhametov_approx_ge
    {u : ℂ → EReal} {ρ : ℝ}
    (hu : IsPlanarSubharmonic u) (hu_ord : SubharmonicOrderLe u ρ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ β : ℝ, ρ ≤ β → HasYulmukhametovApprox u F β ρ :=
  yulmukhametov_subharmonic_approximation_ge u ρ hu.isPlurisubharmonicOn hu.exists_bot_lt hu_ord

/-- **Exceptional-set Yulmukhametov atomization (`β ≥ ρ`)**: for any planar subharmonic function
`u : ℂ → EReal` of finite growth order at most `ρ`, there exists an entire function `F : ℂ → ℂ`
such that for every `β ≥ ρ`, there exist `C > 0` and an exceptional set `E : Set ℂ` covered by open
discs `⋃ j, Metric.ball (z j) (r j)` of tail radius `o(R ^ (ρ - β))` outside which `1 < ‖w‖`,
`⊥ < u w < ⊤`, `F w ≠ 0`, and `|Real.log ‖F w‖ - (u w).toReal| ≤ C * Real.log ‖w‖`. -/
@[megatheorem_corollary]
theorem IsPlanarSubharmonic.exists_entire_exceptionalSet_approx_ge
    {u : ℂ → EReal} {ρ : ℝ}
    (hu : IsPlanarSubharmonic u) (hu_ord : SubharmonicOrderLe u ρ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ β : ℝ, ρ ≤ β →
      ∃ (C : ℝ) (E : Set ℂ), 0 < C ∧
        (∃ (z : ℕ → ℂ) (r : ℕ → ℝ),
          E ⊆ ⋃ j : ℕ, ball (z j) (r j) ∧ IsTailRadiusLittleO z r (ρ - β)) ∧
        ∀ w : ℂ, w ∉ E →
          1 < ‖w‖ ∧ ⊥ < u w ∧ u w < ⊤ ∧ F w ≠ 0 ∧
            |Real.log ‖F w‖ - (u w).toReal| ≤ C * Real.log ‖w‖ := by
  obtain ⟨F, hF, happrox⟩ :=
    IsPlanarSubharmonic.exists_entire_yulmukhametov_approx_ge hu hu_ord
  refine ⟨F, hF, fun β hβ ↦ ?_⟩
  obtain ⟨C, hC, z, r, htail, hout⟩ := hasYulmukhametovApprox_iff.1 (happrox β hβ)
  exact ⟨C, ⋃ j : ℕ, ball (z j) (r j), hC, ⟨z, r, Subset.rfl, htail⟩, hout⟩

/-- **Continuous real-valued Yulmukhametov atomization (`β > ρ`)**: let `φ : ℂ → ℝ` be continuous,
satisfy `φ z ≤ Real.circleAverage (fun ζ ↦ φ (z + ζ)) 0 r` for all `z : ℂ` and `0 < r`, and have
subharmonic growth order at most `ρ`. Then there exists an entire function `F : ℂ → ℂ` such that
for every `β > ρ`, there exist `C > 0` and an `o(R ^ (ρ - β))` open-disc covering `(z_j, r_j)`
outside which `1 < ‖w‖`, `F w ≠ 0`, and `|Real.log ‖F w‖ - φ w| ≤ C * Real.log ‖w‖`. -/
@[megatheorem_corollary]
theorem yulmukhametov_subharmonic_approximation_continuous
    (φ : ℂ → ℝ) (ρ : ℝ)
    (hφ_cont : Continuous φ)
    (hφ_avg : ∀ z : ℂ, ∀ r : ℝ, 0 < r → φ z ≤ Real.circleAverage (fun ζ ↦ φ (z + ζ)) 0 r)
    (hφ_ord : SubharmonicOrderLe (fun z : ℂ ↦ (φ z : EReal)) ρ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ β : ℝ, ρ < β →
      ∃ C : ℝ, 0 < C ∧ ∃ (z : ℕ → ℂ) (r : ℕ → ℝ),
        IsTailRadiusLittleO z r (ρ - β) ∧
          ∀ w : ℂ, w ∉ ⋃ j : ℕ, ball (z j) (r j) →
            1 < ‖w‖ ∧ F w ≠ 0 ∧ |Real.log ‖F w‖ - φ w| ≤ C * Real.log ‖w‖ := by
  have hu_psh : IsPlurisubharmonicOn (fun z : ℂ ↦ (φ z : EReal)) univ :=
    (isPlurisubharmonicOn_coe_univ_iff hφ_cont).2 hφ_avg
  have hu_nontriv : ∃ z₀ : ℂ, ⊥ < (φ z₀ : EReal) := ⟨0, EReal.bot_lt_coe (φ 0)⟩
  obtain ⟨F, hF, happrox⟩ :=
    yulmukhametov_subharmonic_approximation _ ρ hu_psh hu_nontriv hφ_ord
  refine ⟨F, hF, fun β hβ ↦ ?_⟩
  obtain ⟨C, hC, z, r, htail, hout⟩ := hasYulmukhametovApprox_iff.1 (happrox β hβ)
  refine ⟨C, hC, z, r, htail, fun w hw ↦ ?_⟩
  obtain ⟨hw1, _, _, hFw, hineq⟩ := hout w hw
  rw [EReal.toReal_coe] at hineq
  exact ⟨hw1, hFw, hineq⟩

/-- **Continuous real-valued Yulmukhametov atomization (`β ≥ ρ`)**: inclusive-exponent counterpart
of `yulmukhametov_subharmonic_approximation_continuous`. -/
@[megatheorem_corollary]
theorem yulmukhametov_subharmonic_approximation_continuous_ge
    (φ : ℂ → ℝ) (ρ : ℝ)
    (hφ_cont : Continuous φ)
    (hφ_avg : ∀ z : ℂ, ∀ r : ℝ, 0 < r → φ z ≤ Real.circleAverage (fun ζ ↦ φ (z + ζ)) 0 r)
    (hφ_ord : SubharmonicOrderLe (fun z : ℂ ↦ (φ z : EReal)) ρ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ β : ℝ, ρ ≤ β →
      ∃ C : ℝ, 0 < C ∧ ∃ (z : ℕ → ℂ) (r : ℕ → ℝ),
        IsTailRadiusLittleO z r (ρ - β) ∧
          ∀ w : ℂ, w ∉ ⋃ j : ℕ, ball (z j) (r j) →
            1 < ‖w‖ ∧ F w ≠ 0 ∧ |Real.log ‖F w‖ - φ w| ≤ C * Real.log ‖w‖ := by
  have hu_psh : IsPlurisubharmonicOn (fun z : ℂ ↦ (φ z : EReal)) univ :=
    (isPlurisubharmonicOn_coe_univ_iff hφ_cont).2 hφ_avg
  have hu_nontriv : ∃ z₀ : ℂ, ⊥ < (φ z₀ : EReal) := ⟨0, EReal.bot_lt_coe (φ 0)⟩
  obtain ⟨F, hF, happrox⟩ :=
    yulmukhametov_subharmonic_approximation_ge _ ρ hu_psh hu_nontriv hφ_ord
  refine ⟨F, hF, fun β hβ ↦ ?_⟩
  obtain ⟨C, hC, z, r, htail, hout⟩ := hasYulmukhametovApprox_iff.1 (happrox β hβ)
  refine ⟨C, hC, z, r, htail, fun w hw ↦ ?_⟩
  obtain ⟨hw1, _, _, hFw, hineq⟩ := hout w hw
  rw [EReal.toReal_coe] at hineq
  exact ⟨hw1, hFw, hineq⟩

end Corollaries

end PaperLib.Complex
