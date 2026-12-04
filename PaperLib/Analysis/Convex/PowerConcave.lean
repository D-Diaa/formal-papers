/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Beta

import PaperLib.Analysis.Convex.DirectionalDerivative
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Power-Concave Profiles, Beta Power Integrals, and Layer-Cake Superlevel Bounds

This module develops three reusable analytic tools for `1/n`-concave and general `p`-concave
functions (`p > 0`) on intervals and measure spaces:

1. **Convexity, positivity, and beta integrals of `(1 - θ ^ p) ^ n`**: convexity and
   monotonicity of `θ ↦ (1 - θ ^ p) ^ n` on `[0, 1]` for `0 ≤ p ≤ 1`, interval integrability
   on `[0, 1]` for `0 < p`, exact beta evaluation `Β(p⁻¹, n + 1) / p`, and the binomial
   reciprocal identity `∫ θ in 0..1, (1 - θ ^ (1 / m)) ^ n = ((m + n).choose n : ℝ)⁻¹` for
   `1 ≤ m`.
2. **Layer-cake superlevel volume formulas**: representations of `(∫ x in S, f x ∂μ) / M` and
   `(∫ x, f x ∂μ) / M` as `∫ θ in 0..1, μ.real {x ∈ S | θ * M ≤ f x}` and
   `∫ θ in 0..1, μ.real {x | θ * M ≤ f x}` (via congruence on `(0, 1]` to handle the
   infinite-measure totalization at `θ = 0`), proved first for general `IntegrableOn` functions
   and specialized to compact sets with continuous profiles under finite-on-compacts measures.
3. **First-order regularity and slope bounds for power-concave functions**: convexity of
   superlevel sets, existence of right-hand derivatives `HasDerivWithinAt f d (Ici 0) 0` for
   locally `p`-concave / `1/n`-concave functions via `TauCeti.tendsto_rightDirDerivOn`,
   nonpositivity of right derivatives at maxima on `[0, R]`, and the Schmuckenschläger slope
   bound `R * |d| ≤ n * (1 - θ ^ (1 / n)) * f 0` (together with its real-exponent version
   `R * |d| ≤ p⁻¹ * (1 - θ ^ p) * f 0`), accompanied by exact sharpness and counterexample
   witnesses.

## Main declarations

* `TauCeti.one_sub_rpow_mem_Ioo`, `TauCeti.one_sub_rpow_mem_Icc`, `TauCeti.convexOn_one_sub_rpow`,
  `TauCeti.strictConvexOn_one_sub_rpow`, `TauCeti.convexOn_one_sub_rpow_pow`,
  `TauCeti.convexOn_one_sub_rpow_inv_nat_pow`, `TauCeti.antitoneOn_one_sub_rpow_pow`.
* `TauCeti.intervalIntegrable_one_sub_rpow_pow`,
  `TauCeti.intervalIntegrable_one_sub_rpow_inv_nat_pow`, `TauCeti.integral_one_sub_rpow_pow`,
  `TauCeti.integral_one_sub_rpow_inv_nat_pow_eq_inv_choose`.
* `TauCeti.antitone_measureReal_superlevel_restricted`,
  `TauCeti.intervalIntegrable_measureReal_superlevel_restricted`,
  `TauCeti.intervalIntegrable_measureReal_superlevel`,
  `TauCeti.intervalIntegral_measureReal_superlevel_restricted_eq_of_integrableOn`,
  `TauCeti.intervalIntegral_measureReal_superlevel_eq_of_integrableOn`,
  `TauCeti.intervalIntegral_measureReal_superlevel_restricted_eq`,
  `TauCeti.intervalIntegral_measureReal_superlevel_eq`.
* `TauCeti.convex_superlevel_of_rpow_concaveOn`,
  `TauCeti.exists_hasDerivWithinAt_of_pos_rpow_concaveOn`,
  `TauCeti.exists_hasDerivWithinAt_of_rpow_concaveOn`,
  `TauCeti.hasDerivWithinAt_nonpos_of_isMaxOn_Icc`,
  `TauCeti.neg_hasDerivWithinAt_le_of_pos_rpow_concaveOn`,
  `TauCeti.neg_hasDerivWithinAt_le_of_rpow_concaveOn`,
  `TauCeti.mul_abs_deriv_le_of_pos_rpow_concaveOn`,
  `TauCeti.mul_abs_deriv_le_of_rpow_concaveOn`.
* `TauCeti.not_integral_one_sub_rpow_inv_zero`,
  `TauCeti.exists_superlevel_volume_nontrivial`,
  `TauCeti.mul_abs_deriv_eq_witness_quad`,
  `TauCeti.exists_not_rpow_concaveOn_mul_abs_deriv_gt`.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti

/-! ### Beta binomial power integrals and convexity of `1 - θ ^ p` -/

section BetaPower

/-- For `θ ∈ (0, 1)` and `0 < p`, the quantity `1 - θ ^ p` lies strictly in `(0, 1)`. -/
theorem one_sub_rpow_mem_Ioo {θ p : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hp : 0 < p) :
    1 - θ ^ p ∈ Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.2 (Real.rpow_lt_one hθ.1.le hθ.2 hp), sub_lt_self 1 (Real.rpow_pos_of_pos hθ.1 p)⟩

/-- For `θ ∈ [0, 1]` and `0 ≤ p`, the quantity `1 - θ ^ p` lies in `[0, 1]`. -/
theorem one_sub_rpow_mem_Icc {θ p : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hp : 0 ≤ p) :
    1 - θ ^ p ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.rpow_le_one hθ.1 hθ.2 hp), sub_le_self 1 (Real.rpow_nonneg hθ.1 p)⟩

/-- For `0 ≤ p ≤ 1`, the map `θ ↦ 1 - θ ^ p` is convex on `[0, +∞)`. -/
theorem convexOn_one_sub_rpow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun θ : ℝ ↦ 1 - θ ^ p) := by
  have h : ConvexOn ℝ (Ici (0 : ℝ)) (fun θ : ℝ ↦ 1 + -(θ ^ p)) :=
    (convexOn_const 1 (convex_Ici (0 : ℝ))).add (Real.concaveOn_rpow hp0 hp1).neg
  simpa only [sub_eq_add_neg] using h

/-- For `0 < p < 1`, the map `θ ↦ 1 - θ ^ p` is strictly convex on `[0, +∞)`. -/
theorem strictConvexOn_one_sub_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictConvexOn ℝ (Ici (0 : ℝ)) (fun θ : ℝ ↦ 1 - θ ^ p) := by
  have h : StrictConvexOn ℝ (Ici (0 : ℝ)) (fun θ : ℝ ↦ 1 + -(θ ^ p)) :=
    (convexOn_const 1 (convex_Ici (0 : ℝ))).add_strictConvexOn
      (Real.strictConcaveOn_rpow hp0 hp1).neg
  simpa only [sub_eq_add_neg] using h

/-- For `0 ≤ p ≤ 1` and `n : ℕ`, the power `θ ↦ (1 - θ ^ p) ^ n` is convex on `[0, 1]`. -/
theorem convexOn_one_sub_rpow_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun θ : ℝ ↦ (1 - θ ^ p) ^ n) :=
  ((convexOn_one_sub_rpow hp0 hp1).subset Icc_subset_Ici_self (convex_Icc 0 1)).pow
    (fun _ hθ ↦ (one_sub_rpow_mem_Icc hθ hp0).1) n

/-- For all `m n : ℕ`, the power `θ ↦ (1 - θ ^ (1 / (m : ℝ))) ^ n` is convex on `[0, 1]`. -/
theorem convexOn_one_sub_rpow_inv_nat_pow (m n : ℕ) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun θ : ℝ ↦ (1 - θ ^ (1 / (m : ℝ))) ^ n) := by
  refine convexOn_one_sub_rpow_pow (by positivity) ?_ n
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · norm_num
  · exact div_le_one_of_le₀ (by exact_mod_cast hm) (by positivity)

/-- For `0 ≤ p` and `n : ℕ`, `θ ↦ (1 - θ ^ p) ^ n` is antitone on `[0, 1]`. -/
theorem antitoneOn_one_sub_rpow_pow {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    AntitoneOn (fun θ : ℝ ↦ (1 - θ ^ p) ^ n) (Icc (0 : ℝ) 1) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  have hbase : 1 - θ₂ ^ p ≤ 1 - θ₁ ^ p :=
    sub_le_sub_left (Real.rpow_le_rpow hθ₁.1 hle hp) 1
  exact pow_le_pow_left₀ (one_sub_rpow_mem_Icc hθ₂ hp).1 hbase n

/-- For `0 < p` and `n : ℕ`, `θ ↦ (1 - θ ^ p) ^ n` is interval integrable on `[0, 1]`. -/
theorem intervalIntegrable_one_sub_rpow_pow {p : ℝ} (hp : 0 < p) (n : ℕ) :
    IntervalIntegrable (fun θ : ℝ ↦ (1 - θ ^ p) ^ n) volume 0 1 := by
  have heq : (fun θ : ℝ ↦ (1 - θ ^ p) ^ (((n : ℝ) + 1) - 1)) =
      fun θ : ℝ ↦ (1 - θ ^ p) ^ n := by
    ext θ
    rw [add_sub_cancel_right, Real.rpow_natCast]
  rw [← heq]
  exact TauCeti.intervalIntegrable_one_sub_rpow_rpow hp (by positivity)

/-- For `1 ≤ m` and `n : ℕ`, `θ ↦ (1 - θ ^ (1 / (m : ℝ))) ^ n` is interval integrable on
`[0, 1]`. (The guard `1 ≤ m` prevents the degenerate `1 / 0 = 0` exponent.) -/
theorem intervalIntegrable_one_sub_rpow_inv_nat_pow (m n : ℕ) (hm : 1 ≤ m) :
    IntervalIntegrable (fun θ : ℝ ↦ (1 - θ ^ (1 / (m : ℝ))) ^ n) volume 0 1 :=
  intervalIntegrable_one_sub_rpow_pow
    (one_div_pos.2 (Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hm))) n

/-- **Beta evaluation of `(1 - θ ^ p) ^ n`**: for `0 < p` and `n : ℕ`,
`∫ θ in 0..1, (1 - θ ^ p) ^ n = Β(p⁻¹, n + 1) / p`. -/
theorem integral_one_sub_rpow_pow {p : ℝ} (hp : 0 < p) (n : ℕ) :
    ∫ θ in (0 : ℝ)..1, (1 - θ ^ p) ^ n = ProbabilityTheory.beta p⁻¹ ((n : ℝ) + 1) / p := by
  have heq : (fun θ : ℝ ↦ (1 - θ ^ p) ^ (((n : ℝ) + 1) - 1)) =
      fun θ : ℝ ↦ (1 - θ ^ p) ^ n := by
    ext θ
    rw [add_sub_cancel_right, Real.rpow_natCast]
  rw [← heq]
  exact TauCeti.integral_one_sub_rpow_rpow hp (by positivity)

/-- **Beta binomial power integral**: for `1 ≤ m` and `n : ℕ`,
`∫ θ in 0..1, (1 - θ ^ (1 / (m : ℝ))) ^ n = ((m + n).choose n : ℝ)⁻¹`. -/
theorem integral_one_sub_rpow_inv_nat_pow_eq_inv_choose (m n : ℕ) (hm : 1 ≤ m) :
    ∫ θ in (0 : ℝ)..1, (1 - θ ^ (1 / (m : ℝ))) ^ n = ((m + n).choose n : ℝ)⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hm)
  rw [integral_one_sub_rpow_pow (one_div_pos.2 hm_pos) n, one_div, inv_inv, div_inv_eq_mul,
    mul_comm _ (m : ℝ), ProbabilityTheory.beta]
  have hm_gamma : (m : ℝ) * Real.Gamma (m : ℝ) = ((m.factorial : ℕ) : ℝ) := by
    rw [← Real.Gamma_add_one hm_pos.ne', Real.Gamma_nat_eq_factorial]
  have hn_gamma : Real.Gamma ((n : ℝ) + 1) = ((n.factorial : ℕ) : ℝ) :=
    Real.Gamma_nat_eq_factorial n
  have hmn_gamma : Real.Gamma ((m : ℝ) + ((n : ℝ) + 1)) = (((m + n).factorial : ℕ) : ℝ) := by
    rw [← add_assoc, ← Nat.cast_add, Real.Gamma_nat_eq_factorial]
  rw [mul_div_assoc', ← mul_assoc, hm_gamma, hn_gamma, hmn_gamma]
  have hchoose : (((m + n).factorial : ℕ) : ℝ) =
      ((m + n).choose n : ℝ) * (m.factorial : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial m n).symm
  have hm_fac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hn_fac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hch_ne : ((m + n).choose n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left n m)).ne'
  rw [hchoose]
  field_simp

end BetaPower

/-! ### Layer-cake superlevel volume formulas -/

section Layercake

/-- For `S` of finite measure and `0 ≤ M`, `θ ↦ μ.real {x ∈ S | θ * M ≤ f x}` is antitone
on `ℝ`. (Finiteness of `μ S` avoids the totalized default `μ.real ⊤ = 0`.) -/
theorem antitone_measureReal_superlevel_restricted {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {S : Set E} (hS : μ S ≠ ⊤) {f : E → ℝ} {M : ℝ} (hM : 0 ≤ M) :
    Antitone (fun θ : ℝ ↦ μ.real {x ∈ S | θ * M ≤ f x}) := by
  intro θ₁ θ₂ hθ
  refine measureReal_mono (fun x hx ↦ ⟨hx.1, (mul_le_mul_of_nonneg_right hθ hM).trans hx.2⟩) ?_
  exact ne_top_of_le_ne_top hS (measure_mono fun _ hx ↦ hx.1)

/-- For `S` of finite measure and `0 ≤ M`, `θ ↦ μ.real {x ∈ S | θ * M ≤ f x}` is interval
integrable on `[0, 1]`. -/
theorem intervalIntegrable_measureReal_superlevel_restricted {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {S : Set E} (hS : μ S ≠ ⊤) {f : E → ℝ} {M : ℝ} (hM : 0 ≤ M) :
    IntervalIntegrable (fun θ : ℝ ↦ μ.real {x ∈ S | θ * M ≤ f x}) volume 0 1 :=
  ((antitone_measureReal_superlevel_restricted hS hM).antitoneOn _).intervalIntegrable

/-- When `μ S ≠ ⊤`, `0 < M`, and `f` vanishes outside `S`, `θ ↦ μ.real {x | θ * M ≤ f x}` is
interval integrable on `[0, 1]` because it agrees with `μ.real {x ∈ S | θ * M ≤ f x}` on
`(0, 1]`. -/
theorem intervalIntegrable_measureReal_superlevel {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {S : Set E} (hS : μ S ≠ ⊤) {f : E → ℝ} (hf_out : ∀ x ∉ S, f x = 0)
    {M : ℝ} (hM : 0 < M) :
    IntervalIntegrable (fun θ : ℝ ↦ μ.real {x | θ * M ≤ f x}) volume 0 1 := by
  have hbase := intervalIntegrable_measureReal_superlevel_restricted (f := f) hS hM.le
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hbase ⊢
  refine hbase.congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioc
  have hset : {x | θ * M ≤ f x} = {x ∈ S | θ * M ≤ f x} := by
    ext x
    refine ⟨fun hx ↦ ⟨?_, hx⟩, fun hx ↦ hx.2⟩
    by_contra hxS
    have hpos : 0 < θ * M := mul_pos hθ.1 hM
    have hle : θ * M ≤ f x := hx
    rw [hf_out x hxS] at hle
    linarith
  rw [hset]

/-- **Layer-cake superlevel integral on a measurable domain**: for `S` null-measurable,
`IntegrableOn f S μ`, `0 ≤ f ≤ M` almost everywhere on `S` (`0 < M`),
`∫ θ in 0..1, μ.real {x ∈ S | θ * M ≤ f x} = (∫ x in S, f x ∂μ) / M`. -/
theorem intervalIntegral_measureReal_superlevel_restricted_eq_of_integrableOn
    {E : Type*} [MeasurableSpace E] (μ : Measure E) {S : Set E} (hS : NullMeasurableSet S μ)
    {f : E → ℝ} (hf_int : IntegrableOn f S μ) (hf_nonneg : ∀ᵐ x ∂μ.restrict S, 0 ≤ f x)
    {M : ℝ} (hM : 0 < M) (hf_le : ∀ᵐ x ∂μ.restrict S, f x ≤ M) :
    ∫ θ in (0 : ℝ)..1, μ.real {x ∈ S | θ * M ≤ f x} = (∫ x in S, f x ∂μ) / M := by
  have hIoc := hf_int.integral_eq_integral_Ioc_meas_le hf_nonneg hf_le
  have hmeas : ∀ t : ℝ, (μ.restrict S).real {x | t ≤ f x} = μ.real {x ∈ S | t ≤ f x} := fun t ↦ by
    simp only [measureReal_def, Measure.restrict_apply₀' hS]
    congr 2
    ext x
    simp [and_comm]
  simp_rw [hmeas, ← intervalIntegral.integral_of_le hM.le] at hIoc
  rw [intervalIntegral.integral_comp_mul_right (fun t : ℝ ↦ μ.real {x ∈ S | t ≤ f x}) hM.ne',
    zero_mul, one_mul, smul_eq_mul, ← hIoc, div_eq_inv_mul]

/-- **Global layer-cake superlevel integral for functions supported in `S`**: if `f` vanishes
outside `S` and `0 ≤ f ≤ M` almost everywhere on `S` (`0 < M`), then
`∫ θ in 0..1, μ.real {x | θ * M ≤ f x} = (∫ x, f x ∂μ) / M`, even when `μ Set.univ = ⊤`. -/
theorem intervalIntegral_measureReal_superlevel_eq_of_integrableOn
    {E : Type*} [MeasurableSpace E] (μ : Measure E) {S : Set E} (hS : NullMeasurableSet S μ)
    {f : E → ℝ} (hf_int : IntegrableOn f S μ) (hf_nonneg : ∀ᵐ x ∂μ.restrict S, 0 ≤ f x)
    (hf_out : ∀ x ∉ S, f x = 0) {M : ℝ} (hM : 0 < M)
    (hf_le : ∀ᵐ x ∂μ.restrict S, f x ≤ M) :
    ∫ θ in (0 : ℝ)..1, μ.real {x | θ * M ≤ f x} = (∫ x, f x ∂μ) / M := by
  have hcongr : ∫ θ in (0 : ℝ)..1, μ.real {x | θ * M ≤ f x} =
      ∫ θ in (0 : ℝ)..1, μ.real {x ∈ S | θ * M ≤ f x} := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
    congr 2
    ext x
    refine ⟨fun hx ↦ ⟨?_, hx⟩, fun hx ↦ hx.2⟩
    by_contra hxS
    have hpos : 0 < θ * M := mul_pos hθ.1 hM
    have hle : θ * M ≤ f x := hx
    rw [hf_out x hxS] at hle
    linarith
  rw [hcongr, intervalIntegral_measureReal_superlevel_restricted_eq_of_integrableOn
    μ hS hf_int hf_nonneg hM hf_le, setIntegral_eq_integral_of_forall_compl_eq_zero hf_out]

/-- **Layer-cake superlevel integral on a compact set**: for compact `S` in a Hausdorff space
with an open-measurable finite-on-compacts measure `μ` (in particular, any `BorelSpace` with
`IsLocallyFiniteMeasure`), and `f` continuous on `S` satisfying `0 ≤ f ≤ M` on `S` (`0 < M`),
`∫ θ in 0..1, μ.real {x ∈ S | θ * M ≤ f x} = (∫ x in S, f x ∂μ) / M`. -/
theorem intervalIntegral_measureReal_superlevel_restricted_eq
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {S : Set E} (hS : IsCompact S)
    {f : E → ℝ} (hf : ContinuousOn f S) (hf_nonneg : ∀ x ∈ S, 0 ≤ f x) {M : ℝ}
    (hM : 0 < M) (hf_le : ∀ x ∈ S, f x ≤ M) :
    ∫ θ in (0 : ℝ)..1, μ.real {x ∈ S | θ * M ≤ f x} = (∫ x in S, f x ∂μ) / M :=
  intervalIntegral_measureReal_superlevel_restricted_eq_of_integrableOn μ
    hS.measurableSet.nullMeasurableSet (hf.integrableOn_compact hS)
    (ae_restrict_of_forall_mem hS.measurableSet hf_nonneg) hM
    (ae_restrict_of_forall_mem hS.measurableSet hf_le)

/-- **Global layer-cake superlevel integral for a compactly supported profile**: for compact `S`,
`f` continuous on `S`, `0 ≤ f ≤ M` on `S` (`0 < M`), and `f x = 0` for `x ∉ S`,
`∫ θ in 0..1, μ.real {x | θ * M ≤ f x} = (∫ x, f x ∂μ) / M`. -/
theorem intervalIntegral_measureReal_superlevel_eq
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {S : Set E} (hS : IsCompact S)
    {f : E → ℝ} (hf : ContinuousOn f S) (hf_nonneg : ∀ x ∈ S, 0 ≤ f x)
    (hf_out : ∀ x ∉ S, f x = 0) {M : ℝ} (hM : 0 < M) (hf_le : ∀ x ∈ S, f x ≤ M) :
    ∫ θ in (0 : ℝ)..1, μ.real {x | θ * M ≤ f x} = (∫ x, f x ∂μ) / M :=
  intervalIntegral_measureReal_superlevel_eq_of_integrableOn μ
    hS.measurableSet.nullMeasurableSet (hf.integrableOn_compact hS)
    (ae_restrict_of_forall_mem hS.measurableSet hf_nonneg) hf_out hM
    (ae_restrict_of_forall_mem hS.measurableSet hf_le)

end Layercake

/-! ### Power-concave profiles, right derivatives, and Schmuckenschläger slope bounds -/

section PowerConcave

/-- If `x ↦ (f x) ^ p` (`0 < p`) is concave on `S` and `0 ≤ f x` on `S`, then every superlevel
set `{x ∈ S | c ≤ f x}` with `0 ≤ c` is convex. -/
theorem convex_superlevel_of_rpow_concaveOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {f : E → ℝ} {p : ℝ} (hp : 0 < p) (hf_nonneg : ∀ x ∈ S, 0 ≤ f x)
    (hf_conc : ConcaveOn ℝ S (fun x ↦ (f x) ^ p)) {c : ℝ} (hc : 0 ≤ c) :
    Convex ℝ {x ∈ S | c ≤ f x} := by
  have heq : {x ∈ S | c ≤ f x} = {x ∈ S | c ^ p ≤ (f x) ^ p} := by
    ext x
    refine ⟨fun hx ↦ ⟨hx.1, Real.rpow_le_rpow hc hx.2 hp.le⟩, fun hx ↦ ⟨hx.1, ?_⟩⟩
    exact (Real.rpow_le_rpow_iff hc (hf_nonneg x hx.1) hp).1 hx.2
  rw [heq]
  exact hf_conc.convex_ge (c ^ p)

private lemma hasDerivWithinAt_rpow_of_concaveOn {S : Set ℝ} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hS : Icc (-δ) R ⊆ S) {g : ℝ → ℝ} (hg : ConcaveOn ℝ S g) :
    HasDerivWithinAt g (-TauCeti.rightDirDerivOn (-g) S 0 1) (Ici 0) 0 := by
  let δ' : ℝ := min δ R
  have hδ' : 0 < δ' := lt_min hδ hR
  have h0 : (0 : ℝ) ∈ S := hS ⟨by linarith, hR.le⟩
  have hneg : (0 : ℝ) - δ' • (1 : ℝ) ∈ S := by
    refine hS ⟨?_, ?_⟩
    · simp only [smul_eq_mul, mul_one, zero_sub, neg_le_neg_iff]
      exact min_le_left δ R
    · simp only [smul_eq_mul, mul_one, zero_sub]
      linarith
  have hpos : (0 : ℝ) + δ' • (1 : ℝ) ∈ S := by
    refine hS ⟨?_, ?_⟩
    · simp only [smul_eq_mul, mul_one, zero_add]
      linarith
    · simp only [smul_eq_mul, mul_one, zero_add]
      exact min_le_right δ R
  have hlim := (TauCeti.tendsto_rightDirDerivOn hg.neg h0 ⟨δ', hδ', hneg, hpos⟩).neg
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  refine hlim.congr' (Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.neg_apply, smul_eq_mul, mul_one, zero_add, slope_def_field, sub_zero]
  ring

/-- **Right-derivative existence for `p`-concave functions (`p > 0`)**: if `0 < p`, `0 < R`,
`0 < δ`, `Icc (-δ) R ⊆ S`, `f ≥ 0` on `Icc 0 R`, `0 < f 0`, and `t ↦ (f t) ^ p` is concave on `S`,
then `f` admits a right-hand derivative at `0`. -/
theorem exists_hasDerivWithinAt_of_pos_rpow_concaveOn {p R δ : ℝ} (hp : 0 < p) (hR : 0 < R)
    (hδ : 0 < δ) {S : Set ℝ} (hS : Icc (-δ) R ⊆ S) {f : ℝ → ℝ}
    (hf_nonneg : ∀ t ∈ Icc 0 R, 0 ≤ f t) (hf0 : 0 < f 0)
    (hf_conc : ConcaveOn ℝ S (fun t ↦ (f t) ^ p)) :
    ∃ d : ℝ, HasDerivWithinAt f d (Ici 0) 0 := by
  let g : ℝ → ℝ := fun t ↦ (f t) ^ p
  have hg_deriv := hasDerivWithinAt_rpow_of_concaveOn hR hδ hS hf_conc
  have hg0 : g 0 ≠ 0 := (Real.rpow_pos_of_pos hf0 p).ne'
  have hpow := (Real.hasDerivAt_rpow_const (Or.inl hg0) (p := p⁻¹)).comp_hasDerivWithinAt 0 hg_deriv
  refine ⟨p⁻¹ * (g 0) ^ (p⁻¹ - 1) * (-TauCeti.rightDirDerivOn (-g) S 0 1), ?_⟩
  refine hpow.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Icc_mem_nhdsGE hR] with t ht
    dsimp only [Function.comp_apply, g]
    rw [← Real.rpow_mul (hf_nonneg t ht), mul_inv_cancel₀ hp.ne', Real.rpow_one]
  · dsimp only [Function.comp_apply, g]
    rw [← Real.rpow_mul hf0.le, mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- **Right-derivative existence for `1/n`-concave functions**: if `1 ≤ n`, `0 < R`, `0 < δ`,
`Icc (-δ) R ⊆ S`, `f ≥ 0` on `Icc 0 R`, and `t ↦ (f t) ^ (1 / (n : ℝ))` is concave on `S`,
then `f` admits a right-hand derivative at `0`. -/
theorem exists_hasDerivWithinAt_of_rpow_concaveOn {n : ℕ} (hn : 1 ≤ n) {R δ : ℝ} (hR : 0 < R)
    (hδ : 0 < δ) {S : Set ℝ} (hS : Icc (-δ) R ⊆ S) {f : ℝ → ℝ}
    (hf_nonneg : ∀ t ∈ Icc 0 R, 0 ≤ f t)
    (hf_conc : ConcaveOn ℝ S (fun t ↦ (f t) ^ (1 / (n : ℝ)))) :
    ∃ d : ℝ, HasDerivWithinAt f d (Ici 0) 0 := by
  let g : ℝ → ℝ := fun t ↦ (f t) ^ (1 / (n : ℝ))
  have hg_deriv := hasDerivWithinAt_rpow_of_concaveOn hR hδ hS hf_conc
  have hpow := hg_deriv.pow n
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(n : ℝ) * g 0 ^ (n - 1) * (-TauCeti.rightDirDerivOn (-g) S 0 1), ?_⟩
  refine hpow.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Icc_mem_nhdsGE hR] with t ht
    dsimp only [Pi.pow_apply, g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf_nonneg t ht), one_div_mul_cancel hn_ne,
      Real.rpow_one]
  · dsimp only [Pi.pow_apply, g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf_nonneg 0 ⟨le_rfl, hR.le⟩),
      one_div_mul_cancel hn_ne, Real.rpow_one]

/-- If `f` has a right-hand derivative `d` at `0` and attains a maximum on `[0, R]` (`0 < R`) at
`0`, then `d ≤ 0`. -/
theorem hasDerivWithinAt_nonpos_of_isMaxOn_Icc {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivWithinAt f d (Ici 0) 0) (hmax : ∀ t ∈ Icc 0 R, f t ≤ f 0) : d ≤ 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hd
  refine le_of_tendsto hd ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  rw [slope_def_field, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hmax t ⟨ht.1.le, ht.2.le⟩)) ht.1.le

/-- **One-sided slope bound for `p`-concave profiles (`p > 0`)**: if `0 < p`, `0 < R`, `0 ≤ θ`,
`0 < f 0`, `t ↦ (f t) ^ p` is concave on `[0, R]`, `θ * f 0 ≤ f R`, and
`HasDerivWithinAt f d (Ici 0) 0`, then `-d ≤ p⁻¹ * (1 - θ ^ p) * f 0 / R`. -/
theorem neg_hasDerivWithinAt_le_of_pos_rpow_concaveOn {p R θ : ℝ} (hp : 0 < p) (hR : 0 < R)
    (hθ : 0 ≤ θ) {f : ℝ → ℝ} (hf0 : 0 < f 0)
    (hf_conc : ConcaveOn ℝ (Icc 0 R) (fun t ↦ (f t) ^ p)) (hfR : θ * f 0 ≤ f R) {d : ℝ}
    (hd : HasDerivWithinAt f d (Ici 0) 0) :
    -d ≤ p⁻¹ * (1 - θ ^ p) * f 0 / R := by
  let g : ℝ → ℝ := fun t ↦ (f t) ^ p
  have hg_deriv : HasDerivWithinAt g (p * (f 0) ^ (p - 1) * d) (Ici 0) 0 :=
    (Real.hasDerivAt_rpow_const (Or.inl hf0.ne')).comp_hasDerivWithinAt 0 hd
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hg_deriv
  have hgR : θ ^ p * g 0 ≤ g R := by
    calc θ ^ p * g 0 = (θ * f 0) ^ p := (Real.mul_rpow hθ hf0.le).symm
      _ ≤ g R := Real.rpow_le_rpow (mul_nonneg hθ hf0.le) hfR hp.le
  have hlower : -(1 - θ ^ p) * g 0 / R ≤ p * (f 0) ^ (p - 1) * d := by
    refine ge_of_tendsto hg_deriv ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with t ht
    have ht0 : 0 < t := ht.1
    have htR : t < R := ht.2
    have ha : 0 ≤ 1 - t / R := sub_nonneg.2 ((div_le_one hR).2 htR.le)
    have hb : 0 ≤ t / R := div_nonneg ht0.le hR.le
    have hab : (1 - t / R) + t / R = 1 := sub_add_cancel 1 (t / R)
    have hcomb : (1 - t / R) • (0 : ℝ) + (t / R) • R = t := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ t hR.ne'
    have hconc := hf_conc.2 ⟨le_rfl, hR.le⟩ ⟨hR.le, le_rfl⟩ ha hb hab
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
    have hgap : (t / R) * (θ ^ p * g 0 - g 0) ≤ g t - g 0 := by
      have h1 : (t / R) * (g R - g 0) ≤ g t - g 0 := by linarith
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hgR (g 0)) hb).trans h1
    rw [slope_def_field, sub_zero, le_div_iff₀ ht0]
    have hrewrite : -(1 - θ ^ p) * g 0 / R * t = t / R * (θ ^ p * g 0 - g 0) := by ring
    linarith [hgap, hrewrite]
  have hf0_pow : g 0 = (f 0) ^ (p - 1) * f 0 := by
    dsimp only [g]
    conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hf0, Real.rpow_one]
  have hf0_pos : 0 < (f 0) ^ (p - 1) := Real.rpow_pos_of_pos hf0 (p - 1)
  rw [hf0_pow] at hlower
  have hmul : -d * (p * (f 0) ^ (p - 1)) ≤ (1 - θ ^ p) * f 0 / R * (f 0) ^ (p - 1) := by
    linarith [show -(1 - θ ^ p) * ((f 0) ^ (p - 1) * f 0) / R =
      -((1 - θ ^ p) * f 0 / R * (f 0) ^ (p - 1)) by ring]
  have hmul' : -d * p ≤ (1 - θ ^ p) * f 0 / R := le_of_mul_le_mul_right (by linarith) hf0_pos
  have hdiv : -d ≤ ((1 - θ ^ p) * f 0 / R) / p := (le_div_iff₀ hp).2 hmul'
  refine hdiv.trans_eq ?_
  ring

/-- **One-sided slope bound for `1/n`-concave profiles**: if `1 ≤ n`, `0 < R`, `0 ≤ θ`, `0 < f 0`,
`t ↦ (f t) ^ (1 / (n : ℝ))` is concave on `[0, R]`, `θ * f 0 ≤ f R`, and
`HasDerivWithinAt f d (Ici 0) 0`, then `-d ≤ (n : ℝ) * (1 - θ ^ (1 / (n : ℝ))) * f 0 / R`. -/
theorem neg_hasDerivWithinAt_le_of_rpow_concaveOn {n : ℕ} (hn : 1 ≤ n) {R θ : ℝ} (hR : 0 < R)
    (hθ : 0 ≤ θ) {f : ℝ → ℝ} (hf0 : 0 < f 0)
    (hf_conc : ConcaveOn ℝ (Icc 0 R) (fun t ↦ (f t) ^ (1 / (n : ℝ)))) (hfR : θ * f 0 ≤ f R)
    {d : ℝ} (hd : HasDerivWithinAt f d (Ici 0) 0) :
    -d ≤ (n : ℝ) * (1 - θ ^ (1 / (n : ℝ))) * f 0 / R := by
  have hp : 0 < 1 / (n : ℝ) := one_div_pos.2 (Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hn))
  simpa only [one_div, inv_inv] using
    neg_hasDerivWithinAt_le_of_pos_rpow_concaveOn hp hR hθ hf0 hf_conc hfR hd

/-- **Schmuckenschläger slope bound for `p`-concave profiles (`p > 0`)**: if `0 < p`, `0 < R`,
`0 ≤ θ`, `0 < f 0`, `t ↦ (f t) ^ p` is concave on `[0, R]`, `θ * f 0 ≤ f R`,
`HasDerivWithinAt f d (Ici 0) 0`, and `f t ≤ f 0` on `[0, R]`, then
`R * |d| ≤ p⁻¹ * (1 - θ ^ p) * f 0`. -/
theorem mul_abs_deriv_le_of_pos_rpow_concaveOn {p R θ : ℝ} (hp : 0 < p) (hR : 0 < R)
    (hθ : 0 ≤ θ) {f : ℝ → ℝ} (hf0 : 0 < f 0)
    (hf_conc : ConcaveOn ℝ (Icc 0 R) (fun t ↦ (f t) ^ p)) (hfR : θ * f 0 ≤ f R) {d : ℝ}
    (hd : HasDerivWithinAt f d (Ici 0) 0) (hmax : ∀ t ∈ Icc 0 R, f t ≤ f 0) :
    R * |d| ≤ p⁻¹ * (1 - θ ^ p) * f 0 := by
  have hd_nonpos : d ≤ 0 := hasDerivWithinAt_nonpos_of_isMaxOn_Icc hR hd hmax
  have hneg := neg_hasDerivWithinAt_le_of_pos_rpow_concaveOn hp hR hθ hf0 hf_conc hfR hd
  rw [abs_of_nonpos hd_nonpos, mul_comm R (-d)]
  exact (le_div_iff₀ hR).1 hneg

/-- **Schmuckenschläger slope bound for `1/n`-concave profiles**: if `1 ≤ n`, `0 < R`, `0 ≤ θ`,
`0 < f 0`, `t ↦ (f t) ^ (1 / (n : ℝ))` is concave on `[0, R]`, `θ * f 0 ≤ f R`,
`HasDerivWithinAt f d (Ici 0) 0`, and `f t ≤ f 0` on `[0, R]`, then
`R * |d| ≤ (n : ℝ) * (1 - θ ^ (1 / (n : ℝ))) * f 0`. -/
theorem mul_abs_deriv_le_of_rpow_concaveOn {n : ℕ} (hn : 1 ≤ n) {R θ : ℝ} (hR : 0 < R)
    (hθ : 0 ≤ θ) {f : ℝ → ℝ} (hf0 : 0 < f 0)
    (hf_conc : ConcaveOn ℝ (Icc 0 R) (fun t ↦ (f t) ^ (1 / (n : ℝ)))) (hfR : θ * f 0 ≤ f R)
    {d : ℝ} (hd : HasDerivWithinAt f d (Ici 0) 0) (hmax : ∀ t ∈ Icc 0 R, f t ≤ f 0) :
    R * |d| ≤ (n : ℝ) * (1 - θ ^ (1 / (n : ℝ))) * f 0 := by
  have hp : 0 < 1 / (n : ℝ) := one_div_pos.2 (Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hn))
  simpa only [one_div, inv_inv] using
    mul_abs_deriv_le_of_pos_rpow_concaveOn hp hR hθ hf0 hf_conc hfR hd hmax

end PowerConcave

/-! ### Sharpness witnesses and counterexamples -/

section Witnesses

/-- Guard sharpness for the beta binomial integral: at `m = 0` (`1 / (0 : ℝ) = 0`) and `n = 1`,
`∫ θ in 0..1, (1 - θ ^ (1 / (0 : ℝ))) ^ 1 = 0 ≠ ((0 + 1).choose 1 : ℝ)⁻¹ = 1`, showing why
`1 ≤ m` cannot be dropped. -/
theorem not_integral_one_sub_rpow_inv_zero :
    ∫ θ in (0 : ℝ)..1, (1 - θ ^ (1 / (0 : ℝ))) ^ 1 ≠ (((0 + 1).choose 1 : ℝ)⁻¹) := by
  have hzero : ∫ θ in (0 : ℝ)..1, (1 - θ ^ (1 / (0 : ℝ))) ^ 1 = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hcongr : ∀ θ ∈ Ioc (0 : ℝ) 1, (1 - θ ^ (1 / (0 : ℝ))) ^ 1 = 0 := fun θ _ ↦ by
      simp
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_zero]
  rw [hzero]
  norm_num

/-- Non-vacuity witness for the layer-cake superlevel formula on `ℝ` with `volume`: for
`f t = 1 - t` on `S = [0, 1]` and `0` outside, `∫ θ in 0..1, volume.real {t | θ ≤ f t} = 1 / 2`. -/
theorem exists_superlevel_volume_nontrivial :
    ∃ (S : Set ℝ) (f : ℝ → ℝ) (M : ℝ),
      IsCompact S ∧ ContinuousOn f S ∧ (∀ x ∈ S, 0 ≤ f x) ∧ (∀ x ∉ S, f x = 0) ∧
        0 < M ∧ (∀ x ∈ S, f x ≤ M) ∧
        ∫ θ in (0 : ℝ)..1, volume.real {x | θ * M ≤ f x} = 1 / 2 := by
  let S : Set ℝ := Icc 0 1
  let f : ℝ → ℝ := fun x ↦ if x ∈ S then 1 - x else 0
  have hf_cont : ContinuousOn f S :=
    ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) S).sub continuousOn_id).congr
      fun x hx ↦ by simp [f, hx]
  have hf_out : ∀ x ∉ S, f x = 0 := fun x hx ↦ by simp only [f]; split_ifs; rfl
  have hf_nn : ∀ x ∈ S, 0 ≤ f x := fun x hx ↦ by simp only [f]; split_ifs; linarith [hx.2]
  have hf_le : ∀ x ∈ S, f x ≤ 1 := fun x hx ↦ by simp only [f]; split_ifs; linarith [hx.1]
  refine ⟨S, f, 1, isCompact_Icc, hf_cont, hf_nn, hf_out, zero_lt_one, hf_le, ?_⟩
  rw [intervalIntegral_measureReal_superlevel_eq volume isCompact_Icc hf_cont hf_nn hf_out
      zero_lt_one hf_le, div_one, ← setIntegral_eq_integral_of_forall_compl_eq_zero hf_out]
  have hIcc : ∫ x in S, f x = ∫ x in (0 : ℝ)..1, (1 - x) := by
    rw [show S = Icc (0 : ℝ) 1 from rfl, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    simp [f, S, hx.1.le, hx.2]
  rw [hIcc, intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_id]
  norm_num

/-- **Sharpness witness for the `1/2`-concave slope bound**: `f(t) = (1 - t) ^ 2` satisfies all
hypotheses on `[0, 1]` for `n = 2`, has right derivative `d = -2` at `0`, and attains equality
`R * |d| = 2 * (1 - θ ^ (1 / 2)) * f 0` both at `θ = 0, R = 1` and at `θ = 1 / 4, R = 1 / 2`. -/
theorem mul_abs_deriv_eq_witness_quad :
    let f : ℝ → ℝ := fun t ↦ (1 - t) ^ 2
    ConcaveOn ℝ (Icc (-1 : ℝ) 1) (fun t ↦ (f t) ^ (1 / (2 : ℝ))) ∧
      HasDerivWithinAt f (-2) (Ici 0) 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t ∧ f t ≤ f 0) ∧
      (1 : ℝ) * |(-2 : ℝ)| = (2 : ℝ) * (1 - (0 : ℝ) ^ (1 / (2 : ℝ))) * f 0 ∧
      (1 / 2 : ℝ) * |(-2 : ℝ)| = (2 : ℝ) * (1 - (1 / 4 : ℝ) ^ (1 / (2 : ℝ))) * f 0 := by
  let f : ℝ → ℝ := fun t ↦ (1 - t) ^ 2
  have hconc : ConcaveOn ℝ (Icc (-1 : ℝ) 1) (fun t ↦ (f t) ^ (1 / (2 : ℝ))) := by
    have haff : ConcaveOn ℝ (Icc (-1 : ℝ) 1) (fun t : ℝ ↦ 1 - t) :=
      ((concaveOn_const (1 : ℝ) (convex_Icc (-1) 1)).sub (convexOn_id (convex_Icc (-1) 1)))
    refine haff.congr ?_
    intro t ht
    dsimp only [f]
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1t]
    norm_num
  have hderiv : HasDerivWithinAt f (-2) (Ici 0) 0 := by
    have h1 : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) (Ici 0) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).const_sub 1
    convert h1.pow 2 using 1
    norm_num
  have hsqrt : (1 / 4 : ℝ) ^ (1 / (2 : ℝ)) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  refine ⟨hconc, hderiv, fun t ht ↦ ⟨sq_nonneg _, ?_⟩, ?_, ?_⟩
  · dsimp only [f]
    have h1 : 1 - t ≤ 1 := by linarith [ht.1]
    have h0 : 0 ≤ 1 - t := by linarith [ht.2]
    nlinarith
  · dsimp only [f]
    simp only [sub_zero, one_pow, mul_one]
    norm_num
  · dsimp only [f]
    simp only [sub_zero, one_pow, mul_one, hsqrt]
    norm_num

/-- **Counterexample showing concavity of `f ^ (1 / n)` cannot be omitted**: `f(t) = (1 - t) ^ 4`
satisfies `0 ≤ f t ≤ f 0`, `0 * f 0 ≤ f 1`, and `HasDerivWithinAt f (-4) (Ici 0) 0`, yet fails
the `n = 2` slope bound `1 * |-4| ≤ 2 * (1 - 0 ^ (1 / 2)) * 1` because `t ↦ (f t) ^ (1 / 2) =
(1 - t) ^ 2` is not concave on `[0, 1]`. -/
theorem exists_not_rpow_concaveOn_mul_abs_deriv_gt :
    ∃ (f : ℝ → ℝ) (d : ℝ),
      0 < f 0 ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t ∧ f t ≤ f 0) ∧
        (0 : ℝ) * f 0 ≤ f 1 ∧ HasDerivWithinAt f d (Ici 0) 0 ∧
        ¬ ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ (f t) ^ (1 / (2 : ℝ))) ∧
        (2 : ℝ) * (1 - (0 : ℝ) ^ (1 / (2 : ℝ))) * f 0 < 1 * |d| := by
  let f : ℝ → ℝ := fun t ↦ (1 - t) ^ 4
  refine ⟨f, -4, by norm_num [f], fun t ht ↦ ⟨by positivity, ?_⟩, by norm_num [f], ?_, ?_, ?_⟩
  · dsimp only [f]
    have h1 : 1 - t ≤ 1 := by linarith [ht.1]
    have h0 : 0 ≤ 1 - t := by linarith [ht.2]
    have hsq : (1 - t) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (1 - t)]
  · have h1 : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) (Ici 0) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).const_sub 1
    convert h1.pow 4 using 1
    norm_num
  · intro hconc
    have hmid := hconc.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [f, smul_eq_mul, mul_zero, mul_one, zero_add, sub_zero, sub_self, one_pow,
      zero_pow (by norm_num : 4 ≠ 0)] at hmid
    have hhalf : (1 - (1 / 2 : ℝ)) ^ 4 = ((1 / 4 : ℝ)) ^ 2 := by norm_num
    have hsq : ((1 / 4 : ℝ) ^ 2) ^ (1 / (2 : ℝ)) = 1 / 4 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    rw [hhalf, hsq] at hmid
    norm_num at hmid
  · norm_num [f]

end Witnesses

end TauCeti

end
