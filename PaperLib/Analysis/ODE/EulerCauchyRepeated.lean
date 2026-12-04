/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Repeated-Root Second-Order Euler–Cauchy Equations

Reusable Layer 3 theory for the repeated-root second-order Euler–Cauchy ordinary differential
equation
`u² Q''(u) + (1 - 2r) u Q'(u) + r² Q(u) = 0` (`r : ℤ`)
on subsets `I ⊆ ℝ \ {0}` (equivalently `Q''(u) = ((2r - 1) / u) Q'(u) - (r² / u²) Q(u)`),
together with its `r = 1` specialization `Q''(u) - Q'(u) / u + Q(u) / u² = 0`, exact quotient
reduction `v(u) = Q(u) / u^r`, complete classification and parameter uniqueness on open convex
subsets of `ℝ \ {0}`, the canonical logarithmic coordinate antiderivative
`(β⁻¹ * log |u|)' = (β * u)⁻¹`, and domain-authentic positive, negative, and connectedness
sharpness witnesses.

## Main definitions

* `ODE.IsRepeatedEulerCauchySolOn`: classical `C²` solution predicate for
  `Q''(u) = ((2r - 1) / u) Q'(u) - (r² / u²) Q(u)` on `I ⊆ ℝ`, with
  `ODE.isRepeatedEulerCauchySolOn_def`, `ODE.isRepeatedEulerCauchySolOn_iff`,
  `ODE.isRepeatedEulerCauchySolOn_empty`, `ODE.isRepeatedEulerCauchySolOn_zero`,
  `ODE.IsRepeatedEulerCauchySolOn.mono`, `ODE.IsRepeatedEulerCauchySolOn.congr_of_isOpen`,
  `ODE.IsRepeatedEulerCauchySolOn.add`, `ODE.IsRepeatedEulerCauchySolOn.neg`,
  `ODE.IsRepeatedEulerCauchySolOn.sub`, `ODE.IsRepeatedEulerCauchySolOn.smul`, and the `r = 1`
  specialization `ODE.isRepeatedEulerCauchySolOn_one_iff`.
* `ODE.repeatedEulerCauchyMode`: canonical fundamental mode `(β + B * log |u|) * u ^ r`, with
  `ODE.repeatedEulerCauchyMode_def`, `ODE.repeatedEulerCauchyMode_apply`,
  `ODE.repeatedEulerCauchyMode_one`, `ODE.repeatedEulerCauchyMode_zero_log`,
  `ODE.hasDerivAt_repeatedEulerCauchyMode`, `ODE.hasDerivAt_deriv_repeatedEulerCauchyMode`, and
  `ODE.isRepeatedEulerCauchySolOn_repeatedEulerCauchyMode`.

## Main results

* `ODE.hasDerivAt_mul_deriv_div_zpow_eq_zero`: exact quotient reduction showing that for any
  solution `Q` on an open set `I ⊆ ℝ \ {0}`, the function `u ↦ u * deriv (fun t ↦ Q t / t ^ r) u`
  has zero derivative at every `u ∈ I`.
* `ODE.isRepeatedEulerCauchySolOn_iff_exists_mode`,
  `ODE.isRepeatedEulerCauchySolOn_one_iff_exists_mode`: complete classification of solutions on
  open convex sets `I ⊆ ℝ \ {0}` (general `r : ℤ` and `r = 1`).
* `ODE.eq_of_eqOn_repeatedEulerCauchyMode`,
  `ODE.isRepeatedEulerCauchySolOn_iff_existsUnique_mode`: uniqueness of the mode parameters
  `(β, B)` on convex sets `I ⊆ ℝ \ {0}` with two distinct points, and unique representation on
  nonempty open convex subsets of `ℝ \ {0}`.
* `ODE.hasDerivAt_inv_mul_log_abs`: canonical logarithmic coordinate antiderivative
  `HasDerivAt (fun t ↦ β⁻¹ * Real.log |t|) (β * u)⁻¹ u` for `β ≠ 0` and `u ≠ 0`.
* `ODE.isRepeatedEulerCauchySolOn_witness_Ioi`, `ODE.isRepeatedEulerCauchySolOn_witness_Iio`,
  `ODE.not_isRepeatedEulerCauchySolOn_sq`, `ODE.not_isRepeatedEulerCauchySolOn_const_one`,
  `ODE.isRepeatedEulerCauchySolOn_piecewise_compl_zero`,
  `ODE.not_exists_mode_piecewise_compl_zero`: positive witnesses on `(0, ∞)` and `(-∞, 0)`,
  negative witnesses (`u ↦ u ^ 2` and `u ↦ 1`), and connectedness sharpness witness on `{0}ᶜ`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace ODE

/-! ### 1. Solution Predicate and Linear Structure -/

section Predicate

/-- Classical `C²` solution predicate on `I ⊆ ℝ` for the repeated-root second-order Euler–Cauchy
equation `u² Q''(u) + (1 - 2r) u Q'(u) + r² Q(u) = 0`, written in normal form
`Q''(u) = ((2r - 1) / u) Q'(u) - (r² / u²) Q(u)`. -/
def IsRepeatedEulerCauchySolOn (I : Set ℝ) (r : ℤ) (Q : ℝ → ℝ) : Prop :=
  ∀ u ∈ I, DifferentiableAt ℝ Q u ∧
    HasDerivAt (deriv Q) (((2 * (r : ℝ) - 1) / u) * deriv Q u - ((r : ℝ) ^ 2 / u ^ 2) * Q u) u

/-- Explicit defining formula for `ODE.IsRepeatedEulerCauchySolOn`. -/
theorem isRepeatedEulerCauchySolOn_def (I : Set ℝ) (r : ℤ) (Q : ℝ → ℝ) :
    IsRepeatedEulerCauchySolOn I r Q =
      (∀ u ∈ I, DifferentiableAt ℝ Q u ∧
        HasDerivAt (deriv Q)
          (((2 * (r : ℝ) - 1) / u) * deriv Q u - ((r : ℝ) ^ 2 / u ^ 2) * Q u) u) := rfl

@[grind =]
theorem isRepeatedEulerCauchySolOn_iff {I : Set ℝ} {r : ℤ} {Q : ℝ → ℝ} :
    IsRepeatedEulerCauchySolOn I r Q ↔
      ∀ u ∈ I, DifferentiableAt ℝ Q u ∧
        HasDerivAt (deriv Q)
          (((2 * (r : ℝ) - 1) / u) * deriv Q u - ((r : ℝ) ^ 2 / u ^ 2) * Q u) u :=
  Iff.rfl

@[simp]
theorem isRepeatedEulerCauchySolOn_empty (r : ℤ) (Q : ℝ → ℝ) :
    IsRepeatedEulerCauchySolOn ∅ r Q :=
  fun _ hu ↦ hu.elim

@[simp]
theorem isRepeatedEulerCauchySolOn_zero (I : Set ℝ) (r : ℤ) :
    IsRepeatedEulerCauchySolOn I r 0 := fun u _ ↦ by
  have hd : deriv (0 : ℝ → ℝ) = fun _ ↦ 0 := funext fun _ ↦ by simp
  refine ⟨differentiableAt_const (0 : ℝ), ?_⟩
  rw [hd]
  simpa using hasDerivAt_const u (0 : ℝ)

/-- Restriction of a repeated-root Euler–Cauchy solution to a subset `J ⊆ I`. -/
theorem IsRepeatedEulerCauchySolOn.mono {I J : Set ℝ} (hJI : J ⊆ I) {r : ℤ} {Q : ℝ → ℝ}
    (hQ : IsRepeatedEulerCauchySolOn I r Q) : IsRepeatedEulerCauchySolOn J r Q :=
  fun u hu ↦ hQ u (hJI hu)

/-- Two functions agreeing on an open set `I` simultaneously solve the repeated-root Euler–Cauchy
equation on `I`. -/
theorem IsRepeatedEulerCauchySolOn.congr_of_isOpen {I : Set ℝ} (hI : IsOpen I) {r : ℤ}
    {Q₁ Q₂ : ℝ → ℝ} (hEq : Set.EqOn Q₁ Q₂ I) (hQ : IsRepeatedEulerCauchySolOn I r Q₁) :
    IsRepeatedEulerCauchySolOn I r Q₂ := fun u hu ↦ by
  have hev : Q₂ =ᶠ[𝓝 u] Q₁ :=
    Filter.mem_of_superset (hI.mem_nhds hu) fun t ht ↦ (hEq ht).symm
  have hev' : deriv Q₂ =ᶠ[𝓝 u] deriv Q₁ := by
    filter_upwards [hI.mem_nhds hu] with t ht
    exact (show Q₂ =ᶠ[𝓝 t] Q₁ from
      Filter.mem_of_superset (hI.mem_nhds ht) fun s hs ↦ (hEq hs).symm).deriv_eq
  refine ⟨(hQ u hu).1.hasDerivAt.congr_of_eventuallyEq hev |>.differentiableAt, ?_⟩
  rw [← hEq hu, hev.deriv_eq]
  exact (hQ u hu).2.congr_of_eventuallyEq hev'

/-- Sum of two repeated-root Euler–Cauchy solutions on an open set `I`. -/
theorem IsRepeatedEulerCauchySolOn.add {I : Set ℝ} (hI : IsOpen I) {r : ℤ} {Q₁ Q₂ : ℝ → ℝ}
    (h₁ : IsRepeatedEulerCauchySolOn I r Q₁) (h₂ : IsRepeatedEulerCauchySolOn I r Q₂) :
    IsRepeatedEulerCauchySolOn I r (Q₁ + Q₂) := fun u hu ↦ by
  have hev : deriv (Q₁ + Q₂) =ᶠ[𝓝 u] fun t ↦ deriv Q₁ t + deriv Q₂ t := by
    filter_upwards [hI.mem_nhds hu] with t ht
    exact deriv_add (h₁ t ht).1 (h₂ t ht).1
  refine ⟨(h₁ u hu).1.add (h₂ u hu).1, ?_⟩
  have hsum := ((h₁ u hu).2.add (h₂ u hu).2).congr_of_eventuallyEq hev
  rw [deriv_add (h₁ u hu).1 (h₂ u hu).1]
  refine hsum.congr_deriv ?_
  simp only [Pi.add_apply]
  ring

/-- Negation of a repeated-root Euler–Cauchy solution on `I`. -/
theorem IsRepeatedEulerCauchySolOn.neg {I : Set ℝ} {r : ℤ} {Q : ℝ → ℝ}
    (hQ : IsRepeatedEulerCauchySolOn I r Q) : IsRepeatedEulerCauchySolOn I r (-Q) := fun u hu ↦ by
  have hd : deriv (-Q) = fun t ↦ -deriv Q t := funext fun t ↦ by
    simp [Pi.neg_def]
  refine ⟨(hQ u hu).1.neg, ?_⟩
  rw [hd]
  refine (hQ u hu).2.neg.congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-- Difference of two repeated-root Euler–Cauchy solutions on an open set `I`. -/
theorem IsRepeatedEulerCauchySolOn.sub {I : Set ℝ} (hI : IsOpen I) {r : ℤ} {Q₁ Q₂ : ℝ → ℝ}
    (h₁ : IsRepeatedEulerCauchySolOn I r Q₁) (h₂ : IsRepeatedEulerCauchySolOn I r Q₂) :
    IsRepeatedEulerCauchySolOn I r (Q₁ - Q₂) := by
  simpa [sub_eq_add_neg] using h₁.add hI h₂.neg

/-- Scalar multiple of a repeated-root Euler–Cauchy solution on `I`. -/
theorem IsRepeatedEulerCauchySolOn.smul {I : Set ℝ} {r : ℤ} (c : ℝ) {Q : ℝ → ℝ}
    (hQ : IsRepeatedEulerCauchySolOn I r Q) : IsRepeatedEulerCauchySolOn I r (c • Q) :=
  fun u hu ↦ by
    have hd : deriv (c • Q) = fun t ↦ c * deriv Q t := funext fun t ↦ by
      simp [Pi.smul_def, smul_eq_mul]
    refine ⟨(hQ u hu).1.const_smul c, ?_⟩
    rw [hd]
    refine ((hQ u hu).2.const_mul c).congr_deriv ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- Specialization of `ODE.IsRepeatedEulerCauchySolOn` at `r = 1`:
`Q''(u) = Q'(u) / u - Q(u) / u²`. -/
theorem isRepeatedEulerCauchySolOn_one_iff {I : Set ℝ} {Q : ℝ → ℝ} :
    IsRepeatedEulerCauchySolOn I 1 Q ↔
      ∀ u ∈ I, DifferentiableAt ℝ Q u ∧
        HasDerivAt (deriv Q) (deriv Q u / u - Q u / u ^ 2) u := by
  constructor
  · intro hQ u hu
    refine ⟨(hQ u hu).1, (hQ u hu).2.congr_deriv ?_⟩
    norm_num
    ring
  · intro hQ u hu
    refine ⟨(hQ u hu).1, (hQ u hu).2.congr_deriv ?_⟩
    norm_num
    ring

end Predicate

/-! ### 2. Canonical Fundamental Mode and Direct Differentiation -/

section Mode

/-- Canonical fundamental mode `(β + B * log |u|) * u ^ r` of the repeated-root Euler–Cauchy
equation with repeated indicial root `r : ℤ`. -/
noncomputable def repeatedEulerCauchyMode (r : ℤ) (β B : ℝ) (u : ℝ) : ℝ :=
  (β + B * Real.log |u|) * u ^ r

/-- Explicit defining formula for `ODE.repeatedEulerCauchyMode`. -/
theorem repeatedEulerCauchyMode_def (r : ℤ) (β B u : ℝ) :
    repeatedEulerCauchyMode r β B u = (β + B * Real.log |u|) * u ^ r := rfl

@[simp, grind =]
theorem repeatedEulerCauchyMode_apply (r : ℤ) (β B u : ℝ) :
    repeatedEulerCauchyMode r β B u = (β + B * Real.log |u|) * u ^ r := rfl

/-- Specialization of `ODE.repeatedEulerCauchyMode` at `r = 1`. -/
theorem repeatedEulerCauchyMode_one (β B u : ℝ) :
    repeatedEulerCauchyMode 1 β B u = (β + B * Real.log |u|) * u := by
  simp

/-- Specialization of `ODE.repeatedEulerCauchyMode` with zero logarithmic coefficient `B = 0`. -/
theorem repeatedEulerCauchyMode_zero_log (r : ℤ) (β u : ℝ) :
    repeatedEulerCauchyMode r β 0 u = β * u ^ r := by
  simp

/-- Derivative of `u ↦ Real.log |u|` at any nonzero `u : ℝ`. -/
private theorem hasDerivAt_log_abs {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log |t|) u⁻¹ u := by
  simpa only [Real.log_abs] using Real.hasDerivAt_log hu

/-- First derivative of `ODE.repeatedEulerCauchyMode r β B` at any `u ≠ 0`:
`((r * β + B) + r * B * log |u|) * u ^ (r - 1)`. -/
theorem hasDerivAt_repeatedEulerCauchyMode (r : ℤ) (β B : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (repeatedEulerCauchyMode r β B)
      ((B + (r : ℝ) * (β + B * Real.log |u|)) * u ^ (r - 1)) u := by
  have hlog : HasDerivAt (fun t ↦ β + B * Real.log |t|) (B * u⁻¹) u :=
    ((hasDerivAt_log_abs hu).const_mul B).const_add β
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ r) ((r : ℝ) * u ^ (r - 1)) u :=
    hasDerivAt_zpow r u (Or.inl hu)
  have hprod : HasDerivAt (repeatedEulerCauchyMode r β B)
      (B * u⁻¹ * u ^ r + (β + B * Real.log |u|) * ((r : ℝ) * u ^ (r - 1))) u :=
    hlog.mul hpow
  refine hprod.congr_deriv ?_
  have hzr : u ^ r = u * u ^ (r - 1) := by
    rw [← zpow_one_add₀ hu, add_sub_cancel]
  rw [hzr]
  field_simp [hu]

/-- Second derivative of `ODE.repeatedEulerCauchyMode r β B` at any `u ≠ 0`, matching the
repeated-root Euler–Cauchy normal form. -/
theorem hasDerivAt_deriv_repeatedEulerCauchyMode (r : ℤ) (β B : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (deriv (repeatedEulerCauchyMode r β B))
      (((2 * (r : ℝ) - 1) / u) * deriv (repeatedEulerCauchyMode r β B) u -
        ((r : ℝ) ^ 2 / u ^ 2) * repeatedEulerCauchyMode r β B u) u := by
  have hev : deriv (repeatedEulerCauchyMode r β B) =ᶠ[𝓝 u]
      fun t ↦ (B + (r : ℝ) * (β + B * Real.log |t|)) * t ^ (r - 1) := by
    filter_upwards [eventually_ne_nhds hu] with t ht
    exact (hasDerivAt_repeatedEulerCauchyMode r β B ht).deriv
  have hlog : HasDerivAt (fun t ↦ B + (r : ℝ) * (β + B * Real.log |t|))
      ((r : ℝ) * (B * u⁻¹)) u := by
    have h1 : HasDerivAt (fun t ↦ β + B * Real.log |t|) (B * u⁻¹) u :=
      ((hasDerivAt_log_abs hu).const_mul B).const_add β
    exact (h1.const_mul (r : ℝ)).const_add B
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (r - 1))
      (((r - 1 : ℤ) : ℝ) * u ^ (r - 1 - 1)) u :=
    hasDerivAt_zpow (r - 1) u (Or.inl hu)
  have h2 := (hlog.mul hpow).congr_of_eventuallyEq hev
  rw [(hasDerivAt_repeatedEulerCauchyMode r β B hu).deriv, repeatedEulerCauchyMode_def]
  refine h2.congr_deriv ?_
  have hz1 : u ^ (r - 1) = u * u ^ (r - 1 - 1) := by
    rw [← zpow_one_add₀ hu, add_sub_cancel]
  have hz0 : u ^ r = u ^ 2 * u ^ (r - 1 - 1) := by
    have hr : r = (2 : ℤ) + (r - 1 - 1) := by omega
    conv_lhs => rw [hr, zpow_add₀ hu]
    norm_cast
  rw [hz0, hz1]
  push_cast
  field_simp [hu]
  ring

/-- Every fundamental mode `ODE.repeatedEulerCauchyMode r β B` solves the repeated-root
Euler–Cauchy equation on any subset `I ⊆ ℝ \ {0}`. -/
theorem isRepeatedEulerCauchySolOn_repeatedEulerCauchyMode {I : Set ℝ}
    (hI_ne : ∀ u ∈ I, u ≠ 0) (r : ℤ) (β B : ℝ) :
    IsRepeatedEulerCauchySolOn I r (repeatedEulerCauchyMode r β B) := fun u hu ↦
  ⟨(hasDerivAt_repeatedEulerCauchyMode r β B (hI_ne u hu)).differentiableAt,
    hasDerivAt_deriv_repeatedEulerCauchyMode r β B (hI_ne u hu)⟩

end Mode

/-! ### 3. Quotient Reduction and Complete Classification on Open Convex `I ⊆ ℝ \ {0}` -/

section Classification

/-- **Exact quotient reduction**: if `Q` solves the repeated-root Euler–Cauchy equation of root
`r : ℤ` on an open set `I ⊆ ℝ \ {0}`, then setting `v(t) = Q(t) / t ^ r`, the weighted first
derivative `u ↦ u * deriv v u` has derivative `0` at every `u ∈ I`. -/
theorem hasDerivAt_mul_deriv_div_zpow_eq_zero {I : Set ℝ} (hI : IsOpen I)
    (hI_ne : ∀ u ∈ I, u ≠ 0) {r : ℤ} {Q : ℝ → ℝ} (hQ : IsRepeatedEulerCauchySolOn I r Q)
    {u : ℝ} (hu : u ∈ I) :
    HasDerivAt (fun t ↦ t * deriv (fun s ↦ Q s / s ^ r) t) 0 u := by
  have hu0 : u ≠ 0 := hI_ne u hu
  have hdv : ∀ t ∈ I, HasDerivAt (fun s ↦ Q s / s ^ r)
      ((deriv Q t * t ^ r - Q t * ((r : ℝ) * t ^ (r - 1))) / (t ^ r) ^ 2) t := fun t ht ↦
    (hQ t ht).1.hasDerivAt.div (hasDerivAt_zpow r t (Or.inl (hI_ne t ht)))
      (zpow_ne_zero r (hI_ne t ht))
  have hev : (fun t ↦ t * deriv (fun s ↦ Q s / s ^ r) t) =ᶠ[𝓝 u]
      fun t ↦ (t * deriv Q t - (r : ℝ) * Q t) * t ^ (-r) := by
    filter_upwards [hI.mem_nhds hu] with t ht
    have ht0 : t ≠ 0 := hI_ne t ht
    rw [(hdv t ht).deriv]
    have htr : t ^ r = t * t ^ (r - 1) := by
      rw [← zpow_one_add₀ ht0, add_sub_cancel]
    have hinv : t ^ (-r) = (t ^ r)⁻¹ := zpow_neg t r
    have htr0 : t ^ r ≠ 0 := zpow_ne_zero r ht0
    rw [hinv, htr]
    field_simp [ht0, htr0]
  have hnum : HasDerivAt (fun t ↦ t * deriv Q t - (r : ℝ) * Q t)
      ((1 * deriv Q u + u * (((2 * (r : ℝ) - 1) / u) * deriv Q u -
        ((r : ℝ) ^ 2 / u ^ 2) * Q u)) - (r : ℝ) * deriv Q u) u :=
    ((hasDerivAt_id u).mul (hQ u hu).2).sub ((hQ u hu).1.hasDerivAt.const_mul (r : ℝ))
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (-r)) (((-r : ℤ) : ℝ) * u ^ (-r - 1)) u :=
    hasDerivAt_zpow (-r) u (Or.inl hu0)
  have hprod := (hnum.mul hpow).congr_of_eventuallyEq hev
  refine hprod.congr_deriv ?_
  have hzu : u ^ (-r) = u * u ^ (-r - 1) := by
    rw [← zpow_one_add₀ hu0, add_sub_cancel]
  rw [hzu]
  push_cast
  field_simp [hu0]
  ring

/-- **Complete classification** of repeated-root Euler–Cauchy solutions on any open convex subset
`I ⊆ ℝ \ {0}`: `Q` is a solution on `I` if and only if `Q` agrees on `I` with
`ODE.repeatedEulerCauchyMode r β B` for some `(β, B) : ℝ × ℝ`. -/
theorem isRepeatedEulerCauchySolOn_iff_exists_mode {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : ∀ u ∈ I, u ≠ 0) {r : ℤ} {Q : ℝ → ℝ} :
    IsRepeatedEulerCauchySolOn I r Q ↔
      ∃ β B : ℝ, ∀ u ∈ I, Q u = repeatedEulerCauchyMode r β B u := by
  constructor
  · intro hQ
    let v : ℝ → ℝ := fun t ↦ Q t / t ^ r
    have hv_diff : ∀ u ∈ I, DifferentiableAt ℝ v u := fun u hu ↦
      (hQ u hu).1.div ((hasDerivAt_zpow r u (Or.inl (hI_ne u hu))).differentiableAt)
        (zpow_ne_zero r (hI_ne u hu))
    have hw_deriv : ∀ u ∈ I, HasDerivAt (fun t ↦ t * deriv v t) 0 u := fun u hu ↦
      hasDerivAt_mul_deriv_div_zpow_eq_zero hI_open hI_ne hQ hu
    obtain ⟨B, hB⟩ := hI_open.exists_is_const_of_deriv_eq_zero hI_conv.isPreconnected
      (fun u hu ↦ (hw_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hw_deriv u hu).deriv)
    have hv_sub_deriv : ∀ u ∈ I, HasDerivAt (fun t ↦ v t - B * Real.log |t|) 0 u := fun u hu ↦ by
      have hu0 : u ≠ 0 := hI_ne u hu
      have hdv_eq : deriv v u = B * u⁻¹ := by
        have hBu : u * deriv v u = B := hB u hu
        field_simp [hu0]
        linarith
      have h1 : HasDerivAt v (B * u⁻¹) u := hdv_eq ▸ (hv_diff u hu).hasDerivAt
      have h2 : HasDerivAt (fun t ↦ B * Real.log |t|) (B * u⁻¹) u :=
        (hasDerivAt_log_abs hu0).const_mul B
      have hsub : HasDerivAt (fun t ↦ v t - B * Real.log |t|) (B * u⁻¹ - B * u⁻¹) u :=
        h1.sub h2
      rwa [sub_self] at hsub
    obtain ⟨β, hβ⟩ := hI_open.exists_is_const_of_deriv_eq_zero hI_conv.isPreconnected
      (fun u hu ↦ (hv_sub_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hv_sub_deriv u hu).deriv)
    refine ⟨β, B, fun u hu ↦ ?_⟩
    have hvu : v u = β + B * Real.log |u| := by
      have h : v u - B * Real.log |u| = β := hβ u hu
      linarith
    have hzr : u ^ r ≠ 0 := zpow_ne_zero r (hI_ne u hu)
    rw [repeatedEulerCauchyMode_def, ← hvu]
    exact (div_mul_cancel₀ (Q u) hzr).symm
  · rintro ⟨β, B, hEq⟩
    exact (isRepeatedEulerCauchySolOn_repeatedEulerCauchyMode hI_ne r β B).congr_of_isOpen hI_open
      (fun u hu ↦ (hEq u hu).symm)

/-- Complete classification at `r = 1`: on any open convex subset `I ⊆ ℝ \ {0}`,
`Q''(u) = Q'(u) / u - Q(u) / u²` holds on `I` if and only if
`Q(u) = (β + B * log |u|) * u` on `I` for some `β, B : ℝ`. -/
theorem isRepeatedEulerCauchySolOn_one_iff_exists_mode {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : ∀ u ∈ I, u ≠ 0) {Q : ℝ → ℝ} :
    IsRepeatedEulerCauchySolOn I 1 Q ↔
      ∃ β B : ℝ, ∀ u ∈ I, Q u = (β + B * Real.log |u|) * u := by
  simpa [repeatedEulerCauchyMode_one] using
    isRepeatedEulerCauchySolOn_iff_exists_mode hI_open hI_conv hI_ne (r := 1) (Q := Q)

/-- Two points in a convex subset of `ℝ \ {0}` have the same sign, hence distinct points have
distinct absolute values. -/
private theorem abs_ne_abs_of_convex_ne_zero {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_ne : ∀ u ∈ I, u ≠ 0) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ I) (hu₂ : u₂ ∈ I) (hne : u₁ ≠ u₂) :
    |u₁| ≠ |u₂| := by
  intro habs
  have hneg : u₁ = -u₂ := by
    rcases abs_eq_abs.mp habs with rfl | h
    · exact (hne rfl).elim
    · exact h
  have hmid : (0 : ℝ) ∈ I := by
    have h := hI_conv hu₁ hu₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [smul_eq_mul, smul_eq_mul, hneg] at h
    convert h using 1
    ring
  exact hI_ne 0 hmid rfl

/-- **Parameter uniqueness** for `ODE.repeatedEulerCauchyMode`: on any convex subset `I ⊆ ℝ \ {0}`
containing at least two distinct points `u₁ ≠ u₂`, agreement of two fundamental modes on `I`
forces `(β₁, B₁) = (β₂, B₂)`. -/
theorem eq_of_eqOn_repeatedEulerCauchyMode {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_ne : ∀ u ∈ I, u ≠ 0) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ I) (hu₂ : u₂ ∈ I) (hne : u₁ ≠ u₂)
    {r : ℤ} {β₁ B₁ β₂ B₂ : ℝ}
    (hEq : Set.EqOn (repeatedEulerCauchyMode r β₁ B₁) (repeatedEulerCauchyMode r β₂ B₂) I) :
    β₁ = β₂ ∧ B₁ = B₂ := by
  have hlin : ∀ u ∈ I, β₁ + B₁ * Real.log |u| = β₂ + B₂ * Real.log |u| := fun u hu ↦
    mul_right_cancel₀ (zpow_ne_zero r (hI_ne u hu)) (hEq hu)
  have h1 := hlin u₁ hu₁
  have h2 := hlin u₂ hu₂
  have hlog_ne : Real.log |u₁| ≠ Real.log |u₂| := by
    intro hlog
    have hpos₁ : 0 < |u₁| := abs_pos.mpr (hI_ne u₁ hu₁)
    have hpos₂ : 0 < |u₂| := abs_pos.mpr (hI_ne u₂ hu₂)
    exact abs_ne_abs_of_convex_ne_zero hI_conv hI_ne hu₁ hu₂ hne
      (Real.log_injOn_pos hpos₁ hpos₂ hlog)
  have hB_mul : (B₁ - B₂) * (Real.log |u₁| - Real.log |u₂|) = 0 := by linarith
  have hB : B₁ = B₂ := sub_eq_zero.mp <|
    (mul_eq_zero.mp hB_mul).resolve_right (sub_ne_zero.mpr hlog_ne)
  subst hB
  exact ⟨by linarith, rfl⟩

/-- **Unique mode representation** on any nonempty open convex subset `I ⊆ ℝ \ {0}`:
`Q` solves the repeated-root Euler–Cauchy equation on `I` if and only if there exists a unique
pair `p = (β, B) : ℝ × ℝ` representing `Q` as `ODE.repeatedEulerCauchyMode r p.1 p.2` on `I`. -/
theorem isRepeatedEulerCauchySolOn_iff_existsUnique_mode {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : ∀ u ∈ I, u ≠ 0) (hI_nonempty : I.Nonempty)
    {r : ℤ} {Q : ℝ → ℝ} :
    IsRepeatedEulerCauchySolOn I r Q ↔
      ∃! p : ℝ × ℝ, ∀ u ∈ I, Q u = repeatedEulerCauchyMode r p.1 p.2 u := by
  rw [isRepeatedEulerCauchySolOn_iff_exists_mode hI_open hI_conv hI_ne]
  constructor
  · rintro ⟨β, B, hEq⟩
    refine ⟨(β, B), hEq, ?_⟩
    rintro ⟨β', B'⟩ hEq'
    obtain ⟨u₁, hu₁⟩ := hI_nonempty
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI_open u₁ hu₁
    have hu₂ : u₁ + ε / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith)
    have hne : u₁ ≠ u₁ + ε / 2 := by linarith
    have hmodeEq : Set.EqOn (repeatedEulerCauchyMode r β' B')
        (repeatedEulerCauchyMode r β B) I := fun u hu ↦ (hEq' u hu).symm.trans (hEq u hu)
    obtain ⟨hβ, hB⟩ := eq_of_eqOn_repeatedEulerCauchyMode hI_conv hI_ne hu₁ hu₂ hne hmodeEq
    exact Prod.ext hβ hB
  · rintro ⟨⟨β, B⟩, hEq, _⟩
    exact ⟨β, B, hEq⟩

end Classification

/-! ### 4. Canonical Logarithmic Coordinate Antiderivative -/

section Antiderivative

/-- Canonical logarithmic coordinate antiderivative: for nonzero `β` and `u`, the function
`t ↦ β⁻¹ * Real.log |t|` has derivative `(β * u)⁻¹` at `u`. -/
theorem hasDerivAt_inv_mul_log_abs {β u : ℝ} (hβ : β ≠ 0) (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ β⁻¹ * Real.log |t|) (β * u)⁻¹ u := by
  refine ((hasDerivAt_log_abs hu).const_mul β⁻¹).congr_deriv ?_
  field_simp [hβ, hu]

end Antiderivative

/-! ### 5. Domain-Authentic Positive, Negative, and Sharpness Witnesses -/

section Witnesses

/-- Positive witness on `(0, ∞)`: `u ↦ (2 + 3 * log |u|) * u` solves the `r = 1` repeated-root
Euler–Cauchy equation on `Set.Ioi 0`. -/
theorem isRepeatedEulerCauchySolOn_witness_Ioi :
    IsRepeatedEulerCauchySolOn (Set.Ioi (0 : ℝ)) 1 (fun u ↦ (2 + 3 * Real.log |u|) * u) := by
  have hmode : (fun u ↦ (2 + 3 * Real.log |u|) * u) = repeatedEulerCauchyMode 1 2 3 :=
    funext fun u ↦ (repeatedEulerCauchyMode_one 2 3 u).symm
  rw [hmode]
  exact isRepeatedEulerCauchySolOn_repeatedEulerCauchyMode (fun u hu ↦ ne_of_gt hu) 1 2 3

/-- Positive witness on `(-∞, 0)`: `u ↦ (2 + 3 * log |u|) * u` solves the `r = 1` repeated-root
Euler–Cauchy equation on `Set.Iio 0`. -/
theorem isRepeatedEulerCauchySolOn_witness_Iio :
    IsRepeatedEulerCauchySolOn (Set.Iio (0 : ℝ)) 1 (fun u ↦ (2 + 3 * Real.log |u|) * u) := by
  have hmode : (fun u ↦ (2 + 3 * Real.log |u|) * u) = repeatedEulerCauchyMode 1 2 3 :=
    funext fun u ↦ (repeatedEulerCauchyMode_one 2 3 u).symm
  rw [hmode]
  exact isRepeatedEulerCauchySolOn_repeatedEulerCauchyMode (fun u hu ↦ ne_of_lt hu) 1 2 3

/-- Negative witness: `u ↦ u ^ 2` does not solve the `r = 1` repeated-root Euler–Cauchy equation
on `(0, ∞)`. -/
theorem not_isRepeatedEulerCauchySolOn_sq :
    ¬ IsRepeatedEulerCauchySolOn (Set.Ioi (0 : ℝ)) 1 (fun u ↦ u ^ 2) := by
  intro hQ
  have h1 := (isRepeatedEulerCauchySolOn_one_iff.mp hQ 1 (by norm_num)).2
  have hd : deriv (fun u : ℝ ↦ u ^ 2) = fun u ↦ 2 * u := funext fun u ↦ by
    simp
  rw [hd] at h1
  have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 (1 : ℝ) := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul (2 : ℝ)
  have heq : (2 : ℝ) = (2 * (1 : ℝ)) / 1 - (1 : ℝ) ^ 2 / 1 ^ 2 := h2.unique h1
  norm_num at heq

/-- Negative witness: the nonzero constant function `u ↦ 1` does not solve the `r = 1`
repeated-root Euler–Cauchy equation on `(0, ∞)`. -/
theorem not_isRepeatedEulerCauchySolOn_const_one :
    ¬ IsRepeatedEulerCauchySolOn (Set.Ioi (0 : ℝ)) 1 (fun _ ↦ 1) := by
  intro hQ
  have h1 := (isRepeatedEulerCauchySolOn_one_iff.mp hQ 1 (by norm_num)).2
  have hd : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
  rw [hd] at h1
  have h2 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (1 : ℝ) := hasDerivAt_const (1 : ℝ) (0 : ℝ)
  have heq : (0 : ℝ) = (0 : ℝ) / 1 - (1 : ℝ) / 1 ^ 2 := h2.unique h1
  norm_num at heq

/-- Connectedness sharpness witness (part 1): the piecewise-linear function
`u ↦ if 0 < u then u else 2 * u` solves the `r = 1` repeated-root Euler–Cauchy equation on the
disconnected domain `{0}ᶜ`. -/
theorem isRepeatedEulerCauchySolOn_piecewise_compl_zero :
    IsRepeatedEulerCauchySolOn ({(0 : ℝ)}ᶜ) 1 (fun u ↦ if 0 < u then u else 2 * u) := by
  intro u hu
  have hu0 : u ≠ 0 := hu
  rcases lt_or_gt_of_ne hu0 with hlt | hgt
  · have hsol : IsRepeatedEulerCauchySolOn (Set.Iio (0 : ℝ)) 1
        (fun t ↦ if 0 < t then t else 2 * t) := by
      refine (isRepeatedEulerCauchySolOn_repeatedEulerCauchyMode
        (I := Set.Iio (0 : ℝ)) (fun t ht ↦ ne_of_lt ht) 1 2 0).congr_of_isOpen isOpen_Iio ?_
      intro t ht
      have hnot : ¬ (0 < t) := not_lt_of_gt ht
      simp [hnot]
    exact hsol u hlt
  · have hsol : IsRepeatedEulerCauchySolOn (Set.Ioi (0 : ℝ)) 1
        (fun t ↦ if 0 < t then t else 2 * t) := by
      refine (isRepeatedEulerCauchySolOn_repeatedEulerCauchyMode
        (I := Set.Ioi (0 : ℝ)) (fun t ht ↦ ne_of_gt ht) 1 1 0).congr_of_isOpen isOpen_Ioi ?_
      intro t ht
      have hpos : (0 : ℝ) < t := ht
      simp [hpos]
    exact hsol u hgt

/-- Connectedness sharpness witness (part 2): `u ↦ if 0 < u then u else 2 * u` cannot be
represented by a single fundamental mode `ODE.repeatedEulerCauchyMode 1 β B` across all of `{0}ᶜ`,
demonstrating that convexity (connectedness) of `I` in
`ODE.isRepeatedEulerCauchySolOn_iff_exists_mode` is sharp. -/
theorem not_exists_mode_piecewise_compl_zero :
    ¬ ∃ β B : ℝ, ∀ u ∈ ({(0 : ℝ)}ᶜ : Set ℝ),
      (if 0 < u then u else 2 * u) = repeatedEulerCauchyMode 1 β B u := by
  rintro ⟨β, B, hEq⟩
  have h1 := hEq 1 (by simp)
  have hm1 := hEq (-1) (by simp)
  have hnot : ¬ ((0 : ℝ) < -1) := by norm_num
  simp only [show (0 : ℝ) < 1 by norm_num, ↓reduceIte, repeatedEulerCauchyMode_one, abs_one,
    Real.log_one, mul_zero, add_zero, mul_one] at h1
  simp only [hnot, ↓reduceIte, repeatedEulerCauchyMode_one, abs_neg, abs_one, Real.log_one,
    mul_zero, add_zero] at hm1
  linarith

end Witnesses

end ODE
