module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ingham's Nonharmonic Trigonometric Inequality on Hilbert Spaces

This module develops Ingham's (1936) nonharmonic trigonometric inequality and companion uniform
Bessel upper bounds for Hilbert-space-valued exponential sums under standard Lean axioms, together
with infinite series transfers under uniform convergence and observability inequalities along
unitary and bounded eigenbasis orbits.

Given a frequency family `s : ι → ℝ` satisfying the uniform separation condition
`Fourier.IsUniformlySeparated δ s` (`∀ j ≠ k, δ ≤ |s j - s k|`, `δ > 0`) and an interval of length
`τ > 2π / δ`, Ingham's inequality bounds the finite exponential energy on `[a, a + τ]` from below
by `Fourier.inghamIntervalLowerConst τ δ * ∑ k ∈ F, ‖u k‖ ^ 2`, while for every `τ > 0` a
companion Bessel estimate bounds the energy from above by
`Fourier.inghamIntervalUpperConst τ δ * ∑ k ∈ F, ‖u k‖ ^ 2`.

## Main declarations

- **Uniform frequency separation** (`Fourier`): `IsUniformlySeparated`,
  `isUniformlySeparated_def`, `isUniformlySeparated_iff`, `IsUniformlySeparated.le_abs_sub`,
  `IsUniformlySeparated.mono`, `isUniformlySeparated_of_nonpos`,
  `isUniformlySeparated_of_subsingleton`, `IsUniformlySeparated.comp_injective`,
  `isUniformlySeparated_comp_equiv_iff`, `IsUniformlySeparated.add_const`,
  `isUniformlySeparated_add_const_iff`, `IsUniformlySeparated.const_add`,
  `isUniformlySeparated_const_add_iff`, `IsUniformlySeparated.sub_const`,
  `isUniformlySeparated_sub_const_iff`, `IsUniformlySeparated.neg`,
  `isUniformlySeparated_neg_iff`, `IsUniformlySeparated.const_mul`,
  `isUniformlySeparated_const_mul_iff`, `IsUniformlySeparated.mul_const`,
  `IsUniformlySeparated.injective`, `IsUniformlySeparated.countable`,
  `isUniformlySeparated_intCast`, `not_isUniformlySeparated_const`,
  `not_isUniformlySeparated_zero_finTwo`.
- **Ingham constants** (`Fourier`): `inghamIntervalLowerConst`, `inghamIntervalLowerConst_def`,
  `inghamIntervalLowerConst_pos`, `inghamIntervalLowerConst_eq_zero`,
  `inghamIntervalLowerConst_neg`, `inghamIntervalUpperConst`, `inghamIntervalUpperConst_def`,
  `inghamIntervalUpperConst_pos`, `inghamIntervalLowerConst_lt_inghamIntervalUpperConst`.
- **Cosine kernel & finite-sum Hilbert-space bounds** (`Fourier`):
  `integral_cos_mul_cexp_of_ne`, `integral_cos_mul_cexp_zero`,
  `ingham_lower_bound_finset`, `ingham_upper_bound_finset`, `ingham_bounds_finset`.
- **Infinite-series & eigenbasis orbit observability transfers** (`Fourier`):
  `continuousOn_of_tendstoUniformlyOn_exp_sum`,
  `ingham_lower_bound_tsum_of_tendstoUniformlyOn`,
  `ingham_upper_bound_tsum_of_tendstoUniformlyOn`,
  `ingham_bounds_tsum_of_tendstoUniformlyOn`,
  `summable_norm_inner_sq_mul_norm_apply_sq`,
  `tendstoUniformlyOn_orbit_hilbertBasis`, `continuousOn_orbit_hilbertBasis`,
  `ingham_orbit_lower_bound`, `ingham_orbit_upper_bound`, `ingham_orbit_bounds`,
  `continuousOn_realOrbit_hilbertBasis`, `ingham_realOrbit_lower_bound`,
  `ingham_realOrbit_upper_bound`, `ingham_realOrbit_bounds`.
- **Nontrivial witnesses & sharpness** (`Fourier`):
  `inghamIntervalLowerConst_three_pi_one`, `inghamIntervalUpperConst_three_pi_one`,
  `ingham_bounds_intCast_three_pi`, `exists_ingham_witness_int_complex`,
  `ingham_counterexample_unseparated_finTwo`.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ComplexConjugate

namespace Fourier

/-! ### 1. Uniform frequency separation -/

section Separation

/-- A family of real frequencies `s : ι → ℝ` is `δ`-uniformly separated if any two distinct indices
`j ≠ k` satisfy `δ ≤ |s j - s k|`. -/
def IsUniformlySeparated {ι : Type*} (δ : ℝ) (s : ι → ℝ) : Prop :=
  ∀ ⦃j k : ι⦄, j ≠ k → δ ≤ |s j - s k|

/-- Definitional equation for `Fourier.IsUniformlySeparated`. -/
theorem isUniformlySeparated_def {ι : Type*} (δ : ℝ) (s : ι → ℝ) :
    IsUniformlySeparated δ s = (∀ ⦃j k : ι⦄, j ≠ k → δ ≤ |s j - s k|) := by rfl

/-- Characterization of `Fourier.IsUniformlySeparated`. -/
@[simp, grind =]
theorem isUniformlySeparated_iff {ι : Type*} {δ : ℝ} {s : ι → ℝ} :
    IsUniformlySeparated δ s ↔ ∀ ⦃j k : ι⦄, j ≠ k → δ ≤ |s j - s k| := Iff.rfl

/-- Pairwise distance bound extracted from `Fourier.IsUniformlySeparated`. -/
theorem IsUniformlySeparated.le_abs_sub {ι : Type*} {δ : ℝ} {s : ι → ℝ}
    (hs : IsUniformlySeparated δ s) {j k : ι} (hjk : j ≠ k) : δ ≤ |s j - s k| := hs hjk

/-- Monotonicity of `Fourier.IsUniformlySeparated` in decreasing separation threshold `δ`. -/
theorem IsUniformlySeparated.mono {ι : Type*} {δ δ' : ℝ} {s : ι → ℝ}
    (hs : IsUniformlySeparated δ s) (hδ : δ' ≤ δ) : IsUniformlySeparated δ' s :=
  fun _ _ hjk ↦ hδ.trans (hs hjk)

/-- Every real family is `δ`-uniformly separated for nonpositive `δ ≤ 0`. -/
theorem isUniformlySeparated_of_nonpos {ι : Type*} {δ : ℝ} (hδ : δ ≤ 0) (s : ι → ℝ) :
    IsUniformlySeparated δ s :=
  fun j k _ ↦ hδ.trans (abs_nonneg (s j - s k))

/-- Every real family indexed by a subsingleton type is `δ`-uniformly separated. -/
theorem isUniformlySeparated_of_subsingleton {ι : Type*} [Subsingleton ι] (δ : ℝ) (s : ι → ℝ) :
    IsUniformlySeparated δ s :=
  fun _ _ hjk ↦ False.elim (hjk (Subsingleton.elim _ _))

/-- Precomposing a `δ`-uniformly separated frequency family with an injective map preserves
`δ`-uniform separation. -/
theorem IsUniformlySeparated.comp_injective {ι κ : Type*} {δ : ℝ} {s : ι → ℝ}
    (hs : IsUniformlySeparated δ s) {f : κ → ι} (hf : Function.Injective f) :
    IsUniformlySeparated δ (s ∘ f) :=
  fun _ _ hjk ↦ hs (hf.ne hjk)

/-- Equivalence invariance of `δ`-uniform frequency separation. -/
theorem isUniformlySeparated_comp_equiv_iff {ι κ : Type*} {δ : ℝ} {s : ι → ℝ} (e : κ ≃ ι) :
    IsUniformlySeparated δ (s ∘ e) ↔ IsUniformlySeparated δ s :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_injective e.symm.injective,
    fun h ↦ h.comp_injective e.injective⟩

/-- Shifting a frequency family by a constant preserves `δ`-uniform separation. -/
theorem IsUniformlySeparated.add_const {ι : Type*} {δ : ℝ} {s : ι → ℝ}
    (hs : IsUniformlySeparated δ s) (c : ℝ) : IsUniformlySeparated δ (fun k ↦ s k + c) :=
  fun _ _ hjk ↦ by simpa only [add_sub_add_right_eq_sub] using hs hjk

/-- Right-shift invariance of `δ`-uniform frequency separation. -/
theorem isUniformlySeparated_add_const_iff {ι : Type*} {δ c : ℝ} {s : ι → ℝ} :
    IsUniformlySeparated δ (fun k ↦ s k + c) ↔ IsUniformlySeparated δ s :=
  ⟨fun h ↦ by simpa using h.add_const (-c), fun h ↦ h.add_const c⟩

/-- Left-adding a constant to a frequency family preserves `δ`-uniform separation. -/
theorem IsUniformlySeparated.const_add {ι : Type*} {δ : ℝ} {s : ι → ℝ}
    (hs : IsUniformlySeparated δ s) (c : ℝ) : IsUniformlySeparated δ (fun k ↦ c + s k) := by
  simpa only [add_comm c] using hs.add_const c

/-- Left-shift invariance of `δ`-uniform frequency separation. -/
theorem isUniformlySeparated_const_add_iff {ι : Type*} {δ c : ℝ} {s : ι → ℝ} :
    IsUniformlySeparated δ (fun k ↦ c + s k) ↔ IsUniformlySeparated δ s := by
  simp only [add_comm c, isUniformlySeparated_add_const_iff]

/-- Subtracting a constant from a frequency family preserves `δ`-uniform separation. -/
theorem IsUniformlySeparated.sub_const {ι : Type*} {δ : ℝ} {s : ι → ℝ}
    (hs : IsUniformlySeparated δ s) (c : ℝ) : IsUniformlySeparated δ (fun k ↦ s k - c) := by
  simpa only [sub_eq_add_neg] using hs.add_const (-c)

/-- Subtraction-shift invariance of `δ`-uniform frequency separation. -/
theorem isUniformlySeparated_sub_const_iff {ι : Type*} {δ c : ℝ} {s : ι → ℝ} :
    IsUniformlySeparated δ (fun k ↦ s k - c) ↔ IsUniformlySeparated δ s := by
  simp only [sub_eq_add_neg, isUniformlySeparated_add_const_iff]

/-- Negating a frequency family preserves `δ`-uniform separation. -/
theorem IsUniformlySeparated.neg {ι : Type*} {δ : ℝ} {s : ι → ℝ}
    (hs : IsUniformlySeparated δ s) : IsUniformlySeparated δ (fun k ↦ -s k) := fun _ _ hjk ↦ by
  rw [neg_sub_neg, abs_sub_comm]; exact hs hjk

/-- Negation invariance of `δ`-uniform frequency separation. -/
theorem isUniformlySeparated_neg_iff {ι : Type*} {δ : ℝ} {s : ι → ℝ} :
    IsUniformlySeparated δ (fun k ↦ -s k) ↔ IsUniformlySeparated δ s :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- Scaling a `δ`-uniformly separated frequency family by `c : ℝ` yields a `(|c| * δ)`-uniformly
separated family. -/
theorem IsUniformlySeparated.const_mul {ι : Type*} {δ : ℝ} {s : ι → ℝ}
    (hs : IsUniformlySeparated δ s) (c : ℝ) :
    IsUniformlySeparated (|c| * δ) (fun k ↦ c * s k) := fun _ _ hjk ↦ by
  rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (hs hjk) (abs_nonneg c)

/-- Equivalence of uniform separation under scaling by a nonzero real constant `c ≠ 0`. -/
theorem isUniformlySeparated_const_mul_iff {ι : Type*} {δ c : ℝ} {s : ι → ℝ} (hc : c ≠ 0) :
    IsUniformlySeparated (|c| * δ) (fun k ↦ c * s k) ↔ IsUniformlySeparated δ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_mul c⟩
  have hinv := h.const_mul c⁻¹
  rw [abs_inv, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hc), one_mul] at hinv
  simpa [← mul_assoc, inv_mul_cancel₀ hc] using hinv

/-- Right-scaling a `δ`-uniformly separated frequency family by `c : ℝ` yields a `(δ * |c|)`-
uniformly separated family. -/
theorem IsUniformlySeparated.mul_const {ι : Type*} {δ : ℝ} {s : ι → ℝ}
    (hs : IsUniformlySeparated δ s) (c : ℝ) : IsUniformlySeparated (δ * |c|) (fun k ↦ s k * c) := by
  simpa only [mul_comm _ c, mul_comm δ |c|] using hs.const_mul c

/-- Any `δ`-uniformly separated real family with `0 < δ` is injective. -/
theorem IsUniformlySeparated.injective {ι : Type*} {δ : ℝ} {s : ι → ℝ}
    (hδ : 0 < δ) (hs : IsUniformlySeparated δ s) : Function.Injective s := by
  intro j k hjk
  by_contra hne
  have h := hs hne
  rw [hjk, sub_self, abs_zero] at h; linarith

/-- Any index type `ι` admitting a `δ`-uniformly separated map `s : ι → ℝ` with `0 < δ` is
countable, as `k ↦ ⌊s k / (δ / 2)⌋ : ι → ℤ` is injective. -/
theorem IsUniformlySeparated.countable {ι : Type*} {δ : ℝ} {s : ι → ℝ}
    (hδ : 0 < δ) (hs : IsUniformlySeparated δ s) : Countable ι := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  refine Function.Injective.countable (f := fun k : ι ↦ ⌊s k / (δ / 2)⌋) ?_
  intro j k (hfl : ⌊s j / (δ / 2)⌋ = ⌊s k / (δ / 2)⌋)
  by_contra hne
  have h1 : (⌊s j / (δ / 2)⌋ : ℝ) ≤ s j / (δ / 2) := Int.floor_le _
  have h2 : s j / (δ / 2) < (⌊s j / (δ / 2)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h3 : (⌊s j / (δ / 2)⌋ : ℝ) ≤ s k / (δ / 2) := by rw [hfl]; exact Int.floor_le _
  have h4 : s k / (δ / 2) < (⌊s j / (δ / 2)⌋ : ℝ) + 1 := by rw [hfl]; exact Int.lt_floor_add_one _
  have hlt : |s j / (δ / 2) - s k / (δ / 2)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [← sub_div, abs_div, abs_of_pos hδ2, div_lt_one hδ2] at hlt
  linarith [hs hne]

/-- Positive witness: the integer lattice `k ↦ (k : ℝ)` on `ℤ` is `1`-uniformly separated. -/
theorem isUniformlySeparated_intCast : IsUniformlySeparated 1 (fun k : ℤ ↦ (k : ℝ)) := by
  intro j k hjk
  have hcast : ((1 : ℤ) : ℝ) ≤ ((|j - k| : ℤ) : ℝ) :=
    Int.cast_le.mpr (Int.one_le_abs (sub_ne_zero.mpr hjk))
  simpa only [Int.cast_one, Int.cast_abs, Int.cast_sub] using hcast

/-- Negative witness: on any `[Nontrivial ι]`, a constant frequency map fails `δ`-uniform
separation for every `0 < δ`. -/
theorem not_isUniformlySeparated_const {ι : Type*} [Nontrivial ι] {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    ¬ IsUniformlySeparated δ (fun _ : ι ↦ c) := by
  intro hs
  obtain ⟨j, k, hjk⟩ := exists_pair_ne ι
  have h := hs hjk
  simp only [sub_self, abs_zero] at h; linarith

/-- Concrete negative witness on `Fin 2`: the constant zero frequency map `0 : Fin 2 → ℝ` is not
`1`-uniformly separated. -/
theorem not_isUniformlySeparated_zero_finTwo :
    ¬ IsUniformlySeparated 1 (fun _ : Fin 2 ↦ (0 : ℝ)) :=
  not_isUniformlySeparated_const one_pos 0

end Separation

/-! ### 2. Ingham lower and upper constants -/

section Constants

/-- Ingham's sharp lower constant `(2 * τ / π) * (1 - 4 * π ^ 2 / (τ ^ 2 * δ ^ 2))` for interval
length `τ` and uniform frequency gap `δ`. -/
def inghamIntervalLowerConst (τ δ : ℝ) : ℝ :=
  (2 * τ / Real.pi) * (1 - 4 * Real.pi ^ 2 / (τ ^ 2 * δ ^ 2))

/-- Definitional equation for `Fourier.inghamIntervalLowerConst`. -/
theorem inghamIntervalLowerConst_def (τ δ : ℝ) :
    inghamIntervalLowerConst τ δ = (2 * τ / Real.pi) * (1 - 4 * Real.pi ^ 2 / (τ ^ 2 * δ ^ 2)) := by
      rfl

/-- Strict positivity of `Fourier.inghamIntervalLowerConst τ δ` above the critical threshold
`2 * π / δ < τ` for `0 < δ`. -/
theorem inghamIntervalLowerConst_pos {τ δ : ℝ} (hδ : 0 < δ) (hτ : 2 * Real.pi / δ < τ) :
    0 < inghamIntervalLowerConst τ δ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  have hmul : 2 * Real.pi < τ * δ := (div_lt_iff₀ hδ).mp hτ
  have hdiv : 4 * Real.pi ^ 2 / (τ ^ 2 * δ ^ 2) < 1 :=
    (div_lt_one (by positivity)).mpr (by nlinarith [hmul, hpi])
  rw [inghamIntervalLowerConst_def]
  exact mul_pos (by positivity) (sub_pos.mpr hdiv)

/-- At the critical threshold `τ = 2 * π / δ` (`0 < δ`),
`Fourier.inghamIntervalLowerConst` vanishes. -/
theorem inghamIntervalLowerConst_eq_zero {δ : ℝ} (hδ : 0 < δ) :
    inghamIntervalLowerConst (2 * Real.pi / δ) δ = 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hδ0 : δ ≠ 0 := hδ.ne'
  rw [inghamIntervalLowerConst_def]
  have h1 : 4 * Real.pi ^ 2 / ((2 * Real.pi / δ) ^ 2 * δ ^ 2) = 1 := by field_simp; ring
  rw [h1, sub_self, mul_zero]

/-- Subcritical negativity witness: for `0 < δ` and `0 < τ < 2 * π / δ`,
`Fourier.inghamIntervalLowerConst τ δ < 0`. -/
theorem inghamIntervalLowerConst_neg {τ δ : ℝ} (hδ : 0 < δ) (hτ₀ : 0 < τ) (hτ : τ < 2 * Real.pi / δ)
    :
    inghamIntervalLowerConst τ δ < 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul : τ * δ < 2 * Real.pi := (lt_div_iff₀ hδ).mp hτ
  have hdiv : 1 < 4 * Real.pi ^ 2 / (τ ^ 2 * δ ^ 2) :=
    (one_lt_div (by positivity)).mpr (by nlinarith [hmul, mul_pos hτ₀ hδ])
  rw [inghamIntervalLowerConst_def]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hdiv)

/-- Explicit upper Bessel constant `12 * τ / π + 16 / δ` for nonharmonic exponential sums of
`δ`-uniformly separated frequencies over any interval of length `τ`. -/
def inghamIntervalUpperConst (τ δ : ℝ) : ℝ :=
  12 * τ / Real.pi + 16 / δ

/-- Definitional equation for `Fourier.inghamIntervalUpperConst`. -/
theorem inghamIntervalUpperConst_def (τ δ : ℝ) : inghamIntervalUpperConst τ δ =
    12 * τ / Real.pi + 16 / δ := by rfl

/-- Strict positivity of `Fourier.inghamIntervalUpperConst τ δ` for all `0 < δ` and `0 < τ`. -/
theorem inghamIntervalUpperConst_pos {τ δ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) :
    0 < inghamIntervalUpperConst τ δ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [inghamIntervalUpperConst_def]; positivity

/-- For every `0 < δ` and `0 < τ`, `inghamIntervalLowerConst τ δ < inghamIntervalUpperConst τ δ`. -/
theorem inghamIntervalLowerConst_lt_inghamIntervalUpperConst {τ δ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) :
    inghamIntervalLowerConst τ δ < inghamIntervalUpperConst τ δ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnonneg : 0 ≤ (2 * τ / Real.pi) * (4 * Real.pi ^ 2 / (τ ^ 2 * δ ^ 2)) := by positivity
  have hle : inghamIntervalLowerConst τ δ ≤ 2 * τ / Real.pi := by
    rw [inghamIntervalLowerConst_def]; linarith
  have h1 : 2 * τ / Real.pi < 12 * τ / Real.pi := div_lt_div_of_pos_right (by linarith) hpi
  have h2 : 0 < 16 / δ := by positivity
  rw [inghamIntervalUpperConst_def]; linarith

end Constants

/-! ### 3. Cosine kernel Fourier transform and finite-sum Hilbert-space bounds -/

section CosineKernel

private lemma cos_pi_mul_div_nonneg {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Set.Icc (-τ / 2) (τ / 2)) :
    0 ≤ Real.cos (Real.pi * t / τ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
  · have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.1 hpi.le) hτ.le
    have h3 : Real.pi * (-τ / 2) / τ = -(Real.pi / 2) := by field_simp [hτ.ne']
    linarith
  · have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hpi.le) hτ.le
    have h3 : Real.pi * (τ / 2) / τ = Real.pi / 2 := by field_simp [hτ.ne']
    linarith

private lemma one_le_two_mul_cos_pi_mul_div {L t : ℝ} (hL : 0 < L) (ht : |t| ≤ L / 3) :
    1 ≤ 2 * Real.cos (Real.pi * t / L) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : |Real.pi * t / L| ≤ Real.pi / 3 := by
    rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hL]
    have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hpi.le) hL.le
    have h3 : Real.pi * (L / 3) / L = Real.pi / 3 := by field_simp [hL.ne']
    linarith
  have hcos := Real.antitoneOn_cos ⟨abs_nonneg _, by linarith⟩ ⟨by positivity, by linarith⟩ habs
  rw [Real.cos_abs, Real.cos_pi_div_three] at hcos; linarith

private lemma integral_cos_mul_const {α a : ℝ} (hα : α ≠ 0) :
    ∫ t in (-a)..a, Real.cos (α * t) = 2 * Real.sin (α * a) / α := by
  have hderiv : ∀ t ∈ Set.uIcc (-a) a,
      HasDerivAt (fun s : ℝ ↦ Real.sin (α * s) / α) (Real.cos (α * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
    convert h1.sin.div_const α using 1; field_simp [hα]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _), mul_neg, Real.sin_neg]
  ring

private lemma integral_cos_pi_mul_div_mul_cos {τ ξ : ℝ} (hτ : 0 < τ) (hξ : τ * |ξ| ≠ Real.pi) :
    ∫ t in (-τ / 2)..(τ / 2), Real.cos (Real.pi * t / τ) * Real.cos (ξ * t) =
      2 * Real.pi * τ * Real.cos (ξ * τ / 2) / (Real.pi ^ 2 - τ ^ 2 * ξ ^ 2) := by
  set ω : ℝ := Real.pi / τ
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hωm : ω - ξ ≠ 0 := fun h0 ↦ by
    have hξeq : ξ = Real.pi / τ := by linarith
    exact hξ (by rw [abs_of_pos (hξeq ▸ div_pos Real.pi_pos hτ), hξeq]; field_simp [hτ0])
  have hωp : ω + ξ ≠ 0 := fun h0 ↦ by
    have hξeq : ξ = -(Real.pi / τ) := by linarith
    have hneg : ξ < 0 := hξeq ▸ neg_neg_of_pos (div_pos Real.pi_pos hτ)
    exact hξ (by rw [abs_of_neg hneg, hξeq, neg_neg]; field_simp [hτ0])
  have hprod : (fun t : ℝ ↦ Real.cos (Real.pi * t / τ) * Real.cos (ξ * t)) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos ((ω - ξ) * t) + (1 / 2 : ℝ) * Real.cos ((ω + ξ) * t) := by
    ext t
    have h1 := Real.cos_sub (ω * t) (ξ * t)
    have h2 := Real.cos_add (ω * t) (ξ * t)
    rw [show Real.pi * t / τ = ω * t by dsimp [ω]; ring,
      show (ω - ξ) * t = ω * t - ξ * t by ring, show (ω + ξ) * t = ω * t + ξ * t by ring]
    linarith
  rw [hprod, show (-τ / 2 : ℝ) = -(τ / 2) by ring,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_mul_const hωm, integral_cos_mul_const hωp,
    show (ω - ξ) * (τ / 2) = Real.pi / 2 - ξ * τ / 2 by dsimp [ω]; field_simp [hτ0],
    show (ω + ξ) * (τ / 2) = ξ * τ / 2 + Real.pi / 2 by dsimp [ω]; field_simp [hτ0]; ring,
    Real.sin_pi_div_two_sub, Real.sin_add_pi_div_two]
  have hden : Real.pi ^ 2 - τ ^ 2 * ξ ^ 2 ≠ 0 := by
    rw [show Real.pi ^ 2 - τ ^ 2 * ξ ^ 2 = τ ^ 2 * (ω - ξ) * (ω + ξ) by
      dsimp [ω]; field_simp [hτ0]; ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hτ0) hωm) hωp
  have hm_den : Real.pi - τ * ξ ≠ 0 := fun h0 ↦ hωm (by dsimp [ω]; field_simp [hτ0]; linarith)
  have hp_den : Real.pi + τ * ξ ≠ 0 := fun h0 ↦ hωp (by dsimp [ω]; field_simp [hτ0]; linarith)
  set c : ℝ := Real.cos (ξ * τ / 2)
  have h1 : 1 / 2 * (2 * c / (ω - ξ)) = τ * c / (Real.pi - τ * ξ) := by
    dsimp [ω]; field_simp [hτ0, hωm, hm_den]
  have h2 : 1 / 2 * (2 * c / (ω + ξ)) = τ * c / (Real.pi + τ * ξ) := by
    dsimp [ω]; field_simp [hτ0, hωp, hp_den]
  rw [h1, h2]; field_simp [hm_den, hp_den, hden]; ring

private lemma integral_cos_pi_mul_div_mul_sin {τ ξ : ℝ} :
    ∫ t in (-τ / 2)..(τ / 2), Real.cos (Real.pi * t / τ) * Real.sin (ξ * t) = 0 := by
  set f : ℝ → ℝ := fun t ↦ Real.cos (Real.pi * t / τ) * Real.sin (ξ * t)
  rw [show (-τ / 2 : ℝ) = -(τ / 2) by ring]
  have hcomp := intervalIntegral.integral_comp_neg (f := f) (a := -(τ / 2)) (b := τ / 2)
  have hodd : (fun x : ℝ ↦ f (-x)) = fun x : ℝ ↦ -f x := by
    ext x; dsimp [f]; rw [mul_neg, neg_div, Real.cos_neg, mul_neg, Real.sin_neg, mul_neg]
  rw [neg_neg, hodd, intervalIntegral.integral_neg] at hcomp; linarith

private lemma integral_cos_pi_mul_div {τ : ℝ} (hτ : 0 < τ) :
    ∫ t in (-τ / 2)..(τ / 2), Real.cos (Real.pi * t / τ) = 2 * τ / Real.pi := by
  have hξ : τ * |(0 : ℝ)| ≠ Real.pi := by rw [abs_zero, mul_zero]; exact Real.pi_ne_zero.symm
  have h := integral_cos_pi_mul_div_mul_cos hτ hξ
  simp only [zero_mul, zero_div, Real.cos_zero, mul_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero] at h
  rw [h]; field_simp [Real.pi_ne_zero]

/-- Explicit cosine-kernel Fourier integral at every non-resonant frequency `τ * |ξ| ≠ π`:
`∫_{-τ/2}^{τ/2} cos(π t / τ) e^{i ξ t} dt = 2 π τ cos(ξ τ / 2) / (π^2 - τ^2 ξ^2)`. -/
theorem integral_cos_mul_cexp_of_ne {τ ξ : ℝ} (hτ : 0 < τ) (hξ : τ * |ξ| ≠ Real.pi) :
    (∫ t in (-τ / 2)..(τ / 2),
      (Real.cos (Real.pi * t / τ) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) =
      ((2 * Real.pi * τ * Real.cos (ξ * τ / 2) / (Real.pi ^ 2 - τ ^ 2 * ξ ^ 2) : ℝ) : ℂ) := by
  have hfun : (fun t : ℝ ↦
      (Real.cos (Real.pi * t / τ) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ ((Real.cos (Real.pi * t / τ) * Real.cos (ξ * t) : ℝ) : ℂ) +
        Complex.I * ((Real.cos (Real.pi * t / τ) * Real.sin (ξ * t) : ℝ) : ℂ) := by
    ext t
    rw [show Complex.I * (ξ : ℂ) * (t : ℂ) = ((ξ * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
    push_cast; ring
  rw [hfun,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul]
  have hre := Complex.ofRealCLM.intervalIntegral_comp_comm (μ := volume) (a := -τ / 2) (b := τ / 2)
    (f := fun t : ℝ ↦ Real.cos (Real.pi * t / τ) * Real.cos (ξ * t))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have him := Complex.ofRealCLM.intervalIntegral_comp_comm (μ := volume) (a := -τ / 2) (b := τ / 2)
    (f := fun t : ℝ ↦ Real.cos (Real.pi * t / τ) * Real.sin (ξ * t))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  dsimp at hre him
  rw [hre, him, integral_cos_pi_mul_div_mul_cos hτ hξ, integral_cos_pi_mul_div_mul_sin]
  simp

/-- Cosine-kernel Fourier integral at zero frequency `ξ = 0`:
`∫_{-τ/2}^{τ/2} cos(π t / τ) e^{i · 0 · t} dt = 2 τ / π`. -/
theorem integral_cos_mul_cexp_zero {τ : ℝ} (hτ : 0 < τ) :
    (∫ t in (-τ / 2)..(τ / 2),
      (Real.cos (Real.pi * t / τ) : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (t : ℂ))) =
      ((2 * τ / Real.pi : ℝ) : ℂ) := by
  have hξ : τ * |(0 : ℝ)| ≠ Real.pi := by rw [abs_zero, mul_zero]; exact Real.pi_ne_zero.symm
  rw [integral_cos_mul_cexp_of_ne hτ hξ]
  congr 1
  simp only [zero_mul, zero_div, Real.cos_zero, mul_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero]
  field_simp [Real.pi_ne_zero]

private lemma abs_cosineKernel_le {L δ ξ : ℝ} {n : ℕ}
    (hδ : 0 < δ) (hL : 2 * Real.pi / δ < L) (hn : 1 ≤ n) (hξ : (n : ℝ) * δ ≤ |ξ|) :
    |2 * Real.pi * L * Real.cos (ξ * L / 2) / (Real.pi ^ 2 - L ^ 2 * ξ ^ 2)| ≤
      (2 * L / Real.pi) * (1 / ((L * δ / Real.pi) ^ 2 * (n : ℝ) ^ 2 - 1)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL_pos : 0 < L := lt_trans (by positivity) hL
  have hmul : 2 * Real.pi < L * δ := (div_lt_iff₀ hδ).mp hL
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLnd : 2 * Real.pi < L * ((n : ℝ) * δ) := by nlinarith
  have hLξ : 2 * Real.pi < L * |ξ| := lt_of_lt_of_le hLnd (mul_le_mul_of_nonneg_left hξ hL_pos.le)
  have hden_xi : 0 < L ^ 2 * ξ ^ 2 - Real.pi ^ 2 := by
    have hsq : 4 * Real.pi ^ 2 < L ^ 2 * |ξ| ^ 2 := by nlinarith
    rw [sq_abs] at hsq; linarith [sq_nonneg Real.pi]
  have hden_nd : 0 < L ^ 2 * ((n : ℝ) * δ) ^ 2 - Real.pi ^ 2 := by nlinarith
  have hden_le : L ^ 2 * ((n : ℝ) * δ) ^ 2 - Real.pi ^ 2 ≤ L ^ 2 * ξ ^ 2 - Real.pi ^ 2 := by
    have hsq : ((n : ℝ) * δ) ^ 2 ≤ |ξ| ^ 2 := pow_le_pow_left₀ (by positivity) hξ 2
    rw [sq_abs] at hsq; nlinarith
  calc |2 * Real.pi * L * Real.cos (ξ * L / 2) / (Real.pi ^ 2 - L ^ 2 * ξ ^ 2)|
      = 2 * Real.pi * L * |Real.cos (ξ * L / 2)| / (L ^ 2 * ξ ^ 2 - Real.pi ^ 2) := by
        rw [abs_div, abs_mul, abs_of_nonneg (by positivity),
          abs_of_neg (by linarith : Real.pi ^ 2 - L ^ 2 * ξ ^ 2 < 0), neg_sub]
    _ ≤ 2 * Real.pi * L * 1 / (L ^ 2 * ξ ^ 2 - Real.pi ^ 2) := by
        gcongr; exact Real.abs_cos_le_one _
    _ ≤ 2 * Real.pi * L * 1 / (L ^ 2 * ((n : ℝ) * δ) ^ 2 - Real.pi ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hden_nd hden_le
    _ = (2 * L / Real.pi) * (1 / ((L * δ / Real.pi) ^ 2 * (n : ℝ) ^ 2 - 1)) := by
        have hγ_den : (L * δ / Real.pi) ^ 2 * (n : ℝ) ^ 2 - 1 ≠ 0 := fun hz ↦ by
          have h1 : Real.pi ^ 2 * ((L * δ / Real.pi) ^ 2 * (n : ℝ) ^ 2 - 1) =
              L ^ 2 * ((n : ℝ) * δ) ^ 2 - Real.pi ^ 2 := by field_simp [hpi.ne']
          rw [hz, mul_zero] at h1; linarith
        field_simp [hpi.ne', hden_nd.ne', hγ_den]

private lemma sum_range_inv_gamma_sq_mul_sq_sub_one_le {γ : ℝ} (hγ : 2 < γ) (N : ℕ) :
    (∑ k ∈ Finset.range N, 1 / (γ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)) ≤ 2 / γ ^ 2 := by
  have hγ_sq : 4 < γ ^ 2 := by nlinarith
  have hterm : ∀ k : ℕ,
      1 / (γ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) ≤
        (2 / γ ^ 2) * (1 / (2 * (k : ℝ) + 1) - 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1)) := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hd1 : 0 < γ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    have hd2 : 0 < 4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    have hstep1 : 1 / (γ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) ≤
        (4 / γ ^ 2) * (1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
      rw [mul_one_div, div_div, div_le_div_iff₀ hd1 (mul_pos (by positivity) hd2)]; nlinarith
    have ha : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have hb : 2 * ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hγ2_ne : γ ^ 2 ≠ 0 := by positivity
    refine hstep1.trans_eq ?_
    rw [show 4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 =
      (2 * (k : ℝ) + 1) * (2 * ((k + 1 : ℕ) : ℝ) + 1) by push_cast; ring]
    field_simp [ha, hb, hγ2_ne]; push_cast; ring
  calc ∑ k ∈ Finset.range N, 1 / (γ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)
      ≤ ∑ k ∈ Finset.range N,
          (2 / γ ^ 2) * (1 / (2 * (k : ℝ) + 1) - 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (2 / γ ^ 2) * (1 - 1 / (2 * (N : ℝ) + 1)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1)) N]; simp
    _ ≤ 2 / γ ^ 2 := mul_le_of_le_one_right (by positivity)
        (by linarith [show (0 : ℝ) ≤ 1 / (2 * (N : ℝ) + 1) by positivity])

private lemma strictMono_gap_of_isUniformlySeparated {N : ℕ} {δ : ℝ} {s : Fin N → ℝ}
    (hs : IsUniformlySeparated δ s) (hmono : StrictMono s) {m r : Fin N} (hmr : m ≤ r) :
    ((r.val - m.val : ℕ) : ℝ) * δ ≤ s r - s m := by
  suffices ∀ (d : ℕ) (r : Fin N), r.val = m.val + d → (d : ℝ) * δ ≤ s r - s m from
    this (r.val - m.val) r (Nat.add_sub_of_le (Fin.le_def.mp hmr)).symm
  intro d
  induction d with
  | zero => intro r hr; obtain rfl : m = r := Fin.ext (by omega); simp
  | succ d ih =>
    intro r hr
    let r' : Fin N := ⟨m.val + d, by omega⟩
    have hr'r : r' < r := Fin.lt_def.mpr (by dsimp [r']; omega)
    have hstep : δ ≤ s r - s r' := by
      have hsep := hs hr'r.ne'; rwa [abs_of_pos (sub_pos.mpr (hmono hr'r))] at hsep
    push_cast; linarith [ih r' rfl]

private lemma half_row_sum_cosineKernel_le {N : ℕ} {L δ : ℝ} {s : Fin N → ℝ}
    (hδ : 0 < δ) (hL : 2 * Real.pi / δ < L) (m : Fin N)
    (S : Finset (Fin N)) (f : Fin N → ℕ)
    (hinj : Set.InjOn f S) (hsub : S.image f ⊆ Finset.range N)
    (hgap : ∀ r ∈ S, ((f r + 1 : ℕ) : ℝ) * δ ≤ |s r - s m|) :
    (∑ r ∈ S,
      |2 * Real.pi * L * Real.cos ((s r - s m) * L / 2) /
        (Real.pi ^ 2 - L ^ 2 * (s r - s m) ^ 2)|) ≤
      (2 * L / Real.pi) * (2 / (L * δ / Real.pi) ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL_pos : 0 < L := lt_trans (by positivity) hL
  set γ : ℝ := L * δ / Real.pi
  have hγ : 2 < γ := by dsimp [γ]; rw [lt_div_iff₀ hpi]; linarith [(div_lt_iff₀ hδ).mp hL]
  have hγ_sq : 4 < γ ^ 2 := by nlinarith
  let g : ℕ → ℝ := fun k ↦ 1 / (γ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦ by
    dsimp [g]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hd : 0 < γ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith [sq_nonneg (k : ℝ)]
    positivity
  calc (∑ r ∈ S,
        |2 * Real.pi * L * Real.cos ((s r - s m) * L / 2) /
          (Real.pi ^ 2 - L ^ 2 * (s r - s m) ^ 2)|)
      ≤ ∑ r ∈ S, (2 * L / Real.pi) * g (f r) := Finset.sum_le_sum fun r hr ↦
          abs_cosineKernel_le hδ hL (Nat.succ_le_succ (Nat.zero_le _)) (hgap r hr)
    _ = (2 * L / Real.pi) * ∑ k ∈ S.image f, g k := by rw [← Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ (2 * L / Real.pi) * ∑ k ∈ Finset.range N, g k :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hg_nonneg k) (by positivity)
    _ ≤ (2 * L / Real.pi) * (2 / γ ^ 2) := by
        gcongr; exact sum_range_inv_gamma_sq_mul_sq_sub_one_le hγ N

private lemma row_sum_cosineKernel_le {N : ℕ} {L δ : ℝ} {s : Fin N → ℝ}
    (hδ : 0 < δ) (hL : 2 * Real.pi / δ < L)
    (hs : IsUniformlySeparated δ s) (hmono : StrictMono s) (m : Fin N) :
    (∑ r ∈ Finset.univ.erase m,
      |2 * Real.pi * L * Real.cos ((s r - s m) * L / 2) /
        (Real.pi ^ 2 - L ^ 2 * (s r - s m) ^ 2)|) ≤
      (2 * L / Real.pi) * (4 * Real.pi ^ 2 / (L ^ 2 * δ ^ 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL_pos : 0 < L := lt_trans (by positivity) hL
  let S₁ : Finset (Fin N) := Finset.univ.filter (fun r : Fin N ↦ r < m)
  let S₂ : Finset (Fin N) := Finset.univ.filter (fun r : Fin N ↦ m < r)
  have hunion : Finset.univ.erase m = S₁ ∪ S₂ := by
    ext r
    simp only [S₁, S₂, Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
      Finset.mem_filter, ne_eq]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
    exact lt_asymm hr1 hr2
  have hS1 := half_row_sum_cosineKernel_le hδ hL m S₁ (fun r ↦ m.val - 1 - r.val)
    (fun r₁ hr₁ r₂ hr₂ heq ↦ by
      simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.lt_def] at hr₁ hr₂
      dsimp only at heq; exact Fin.ext (by omega))
    (fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
      rw [Finset.mem_range]; omega)
    (fun r hr ↦ by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hf1 : m.val - 1 - r.val + 1 = m.val - r.val := by have : r.val < m.val := hr; omega
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono.monotone hr.le)), hf1]
      exact strictMono_gap_of_isUniformlySeparated hs hmono hr.le)
  have hS2 := half_row_sum_cosineKernel_le hδ hL m S₂ (fun r ↦ r.val - 1 - m.val)
    (fun r₁ hr₁ r₂ hr₂ heq ↦ by
      simp only [S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.lt_def] at hr₁ hr₂
      dsimp only at heq; exact Fin.ext (by omega))
    (fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
      rw [Finset.mem_range]; omega)
    (fun r hr ↦ by
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hf2 : r.val - 1 - m.val + 1 = r.val - m.val := by have : m.val < r.val := hr; omega
      rw [abs_of_nonneg (sub_nonneg.mpr (hmono.monotone hr.le)), hf2]
      exact strictMono_gap_of_isUniformlySeparated hs hmono hr.le)
  rw [hunion, Finset.sum_union hdisj]
  have hγ_eq : 4 / (L * δ / Real.pi) ^ 2 = 4 * Real.pi ^ 2 / (L ^ 2 * δ ^ 2) := by
    field_simp [hpi.ne', hL_pos.ne', hδ.ne']
  linarith [hS1, hS2,
    show (2 * L / Real.pi) * (2 / (L * δ / Real.pi) ^ 2) +
        (2 * L / Real.pi) * (2 / (L * δ / Real.pi) ^ 2) =
      (2 * L / Real.pi) * (4 * Real.pi ^ 2 / (L ^ 2 * δ ^ 2)) by
      rw [← mul_add, ← add_div, show (2 : ℝ) + 2 = 4 by norm_num, hγ_eq]]

end CosineKernel

section FiniteSumBounds

variable {ι : Type*} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

private lemma norm_exp_sum_sq_eq (F : Finset ι) (s : ι → ℝ) (w : ι → U) (t : ℝ) :
    ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • w k‖ ^ 2 =
      ∑ j ∈ F, ∑ k ∈ F,
        (Real.cos ((s k - s j) * t) * (⟪w j, w k⟫_ℂ).re -
          Real.sin ((s k - s j) * t) * (⟪w j, w k⟫_ℂ).im) := by
  let v : ι → U := fun k ↦ Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • w k
  have hsq : ‖∑ k ∈ F, v k‖ ^ 2 = (⟪∑ j ∈ F, v j, ∑ k ∈ F, v k⟫_ℂ).re := by
    simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (∑ k ∈ F, v k)).symm
  rw [hsq, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [v]
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.exp_conj, map_mul, map_mul,
    Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_add,
    show -Complex.I * (s j : ℂ) * (t : ℂ) + Complex.I * (s k : ℂ) * (t : ℂ) =
      (((s k - s j) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.mul_im]
  ring

private lemma abs_weighted_norm_exp_sum_sq_sub_le_fin {N : ℕ} {L δ : ℝ} {s' : Fin N → ℝ}
    (hδ : 0 < δ) (hL : 2 * Real.pi / δ < L) (hs'_sep : IsUniformlySeparated δ s')
    (hmono : StrictMono s') (w' : Fin N → U) :
    |(∫ t in (-L / 2)..(L / 2),
        Real.cos (Real.pi * t / L) *
          ‖∑ m : Fin N, Complex.exp (Complex.I * (s' m : ℂ) * (t : ℂ)) • w' m‖ ^ 2) -
      (2 * L / Real.pi) * ∑ m : Fin N, ‖w' m‖ ^ 2| ≤
      (2 * L / Real.pi) * (4 * Real.pi ^ 2 / (L ^ 2 * δ ^ 2)) * ∑ m : Fin N, ‖w' m‖ ^ 2 := by
  have hL_pos : 0 < L := lt_trans (by positivity) hL
  let H : ℝ → ℝ := fun ξ ↦
    2 * Real.pi * L * Real.cos (ξ * L / 2) / (Real.pi ^ 2 - L ^ 2 * ξ ^ 2)
  have hH_even : ∀ ξ : ℝ, H (-ξ) = H ξ := fun ξ ↦ by
    dsimp [H]; rw [neg_mul, neg_div, Real.cos_neg, neg_sq]
  have hterm_int : ∀ m r : Fin N,
      (∫ t in (-L / 2)..(L / 2),
        Real.cos (Real.pi * t / L) *
          (Real.cos ((s' r - s' m) * t) * (⟪w' m, w' r⟫_ℂ).re -
            Real.sin ((s' r - s' m) * t) * (⟪w' m, w' r⟫_ℂ).im)) =
        if r = m then (2 * L / Real.pi) * ‖w' m‖ ^ 2
        else H (s' r - s' m) * (⟪w' m, w' r⟫_ℂ).re := fun m r ↦ by
    rw [show (fun t : ℝ ↦ Real.cos (Real.pi * t / L) *
          (Real.cos ((s' r - s' m) * t) * (⟪w' m, w' r⟫_ℂ).re -
            Real.sin ((s' r - s' m) * t) * (⟪w' m, w' r⟫_ℂ).im)) =
        fun t : ℝ ↦
          (⟪w' m, w' r⟫_ℂ).re * (Real.cos (Real.pi * t / L) * Real.cos ((s' r - s' m) * t)) -
            (⟪w' m, w' r⟫_ℂ).im * (Real.cos (Real.pi * t / L) * Real.sin ((s' r - s' m) * t)) by
        ext t; ring,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_pi_mul_div_mul_sin, mul_zero, sub_zero]
    by_cases hrm : r = m
    · subst hrm
      simp only [↓reduceIte, sub_self, zero_mul, Real.cos_zero, mul_one]
      rw [integral_cos_pi_mul_div hL_pos,
        show (⟪w' r, w' r⟫_ℂ).re = ‖w' r‖ ^ 2 by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (w' r),
        mul_comm]
    · simp only [hrm, ↓reduceIte]
      have hne_pi : L * |s' r - s' m| ≠ Real.pi := by
        have hmul : 2 * Real.pi < L * δ := (div_lt_iff₀ hδ).mp hL
        linarith [Real.pi_pos, mul_le_mul_of_nonneg_left (hs'_sep hrm) hL_pos.le]
      rw [integral_cos_pi_mul_div_mul_cos hL_pos hne_pi, mul_comm]
  have hint_expand :
      (∫ t in (-L / 2)..(L / 2),
        Real.cos (Real.pi * t / L) *
          ‖∑ m : Fin N, Complex.exp (Complex.I * (s' m : ℂ) * (t : ℂ)) • w' m‖ ^ 2) =
        (2 * L / Real.pi) * ∑ m : Fin N, ‖w' m‖ ^ 2 +
          ∑ m : Fin N, ∑ r ∈ Finset.univ.erase m, H (s' r - s' m) * (⟪w' m, w' r⟫_ℂ).re := by
    rw [show (fun t : ℝ ↦ Real.cos (Real.pi * t / L) *
          ‖∑ m : Fin N, Complex.exp (Complex.I * (s' m : ℂ) * (t : ℂ)) • w' m‖ ^ 2) =
        fun t : ℝ ↦ ∑ m : Fin N, ∑ r : Fin N,
          Real.cos (Real.pi * t / L) *
            (Real.cos ((s' r - s' m) * t) * (⟪w' m, w' r⟫_ℂ).re -
              Real.sin ((s' r - s' m) * t) * (⟪w' m, w' r⟫_ℂ).im) by
        ext t; rw [norm_exp_sum_sq_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _,
      intervalIntegral.integral_finsetSum (fun _ _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _)]
    trans ∑ m : Fin N, ((2 * L / Real.pi) * ‖w' m‖ ^ 2 +
        ∑ r ∈ Finset.univ.erase m, H (s' r - s' m) * (⟪w' m, w' r⟫_ℂ).re)
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum (fun _ _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp_rw [hterm_int m]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      simp only [↓reduceIte]; congr 1
      exact Finset.sum_congr rfl fun r hr ↦ by simp only [Finset.ne_of_mem_erase hr, ↓reduceIte]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hint_expand, add_sub_cancel_left]
  have hinner_le : ∀ m r : Fin N,
      |(⟪w' m, w' r⟫_ℂ).re| ≤ (‖w' m‖ ^ 2 + ‖w' r‖ ^ 2) / 2 := fun m r ↦
    (Complex.abs_re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <| by
      nlinarith [sq_nonneg (‖w' m‖ - ‖w' r‖)]
  have hsymm :
      (∑ m : Fin N, ∑ r ∈ Finset.univ.erase m, |H (s' r - s' m)| * ‖w' r‖ ^ 2) =
        ∑ r : Fin N, ∑ m ∈ Finset.univ.erase r, |H (s' m - s' r)| * ‖w' r‖ ^ 2 := by
    have h1 : ∀ (a : Fin N) (g : Fin N → ℝ),
        ∑ b ∈ Finset.univ.erase a, g b = ∑ b : Fin N, if b = a then 0 else g b := fun a g ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun b ↦ if b = a then 0 else g b) (Finset.mem_univ a)]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun b hb ↦ by simp only [Finset.ne_of_mem_erase hb, ↓reduceIte]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hmr : r = m
    · subst hmr; simp
    · simp only [hmr, Ne.symm hmr, ↓reduceIte]
      rw [show s' r - s' m = -(s' m - s' r) by ring, hH_even]
  set C_row : ℝ := (2 * L / Real.pi) * (4 * Real.pi ^ 2 / (L ^ 2 * δ ^ 2))
  have hrow : ∀ m : Fin N, ∑ r ∈ Finset.univ.erase m, |H (s' r - s' m)| ≤ C_row :=
    row_sum_cosineKernel_le hδ hL hs'_sep hmono
  calc |∑ m : Fin N, ∑ r ∈ Finset.univ.erase m, H (s' r - s' m) * (⟪w' m, w' r⟫_ℂ).re|
      ≤ ∑ m : Fin N, ∑ r ∈ Finset.univ.erase m, |H (s' r - s' m) * (⟪w' m, w' r⟫_ℂ).re| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ m : Fin N, ∑ r ∈ Finset.univ.erase m,
          |H (s' r - s' m)| * ((‖w' m‖ ^ 2 + ‖w' r‖ ^ 2) / 2) :=
        Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun r _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hinner_le m r) (abs_nonneg _)
    _ = (1 / 2) * ∑ m : Fin N, (∑ r ∈ Finset.univ.erase m, |H (s' r - s' m)|) * ‖w' m‖ ^ 2 +
          (1 / 2) * ∑ r : Fin N, (∑ m ∈ Finset.univ.erase r, |H (s' m - s' r)|) * ‖w' r‖ ^ 2 := by
        have hsplit2 : ∀ m : Fin N,
            ∑ r ∈ Finset.univ.erase m, |H (s' r - s' m)| * ((‖w' m‖ ^ 2 + ‖w' r‖ ^ 2) / 2) =
              (1 / 2) * ((∑ r ∈ Finset.univ.erase m, |H (s' r - s' m)|) * ‖w' m‖ ^ 2) +
                (1 / 2) * ∑ r ∈ Finset.univ.erase m, |H (s' r - s' m)| * ‖w' r‖ ^ 2 := fun m ↦ by
          trans ∑ r ∈ Finset.univ.erase m,
              ((1 / 2) * (|H (s' r - s' m)| * ‖w' m‖ ^ 2) +
                (1 / 2) * (|H (s' r - s' m)| * ‖w' r‖ ^ 2))
          · exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [hsplit2, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hsymm]; congr 2
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ (1 / 2) * ∑ m : Fin N, C_row * ‖w' m‖ ^ 2 +
          (1 / 2) * ∑ r : Fin N, C_row * ‖w' r‖ ^ 2 := by
        gcongr with m _ r _
        · exact hrow m
        · exact hrow r
    _ = C_row * ∑ m : Fin N, ‖w' m‖ ^ 2 := by rw [← Finset.mul_sum]; ring

private lemma abs_weighted_norm_exp_sum_sq_sub_le {L δ : ℝ} {s : ι → ℝ}
    (hδ : 0 < δ) (hL : 2 * Real.pi / δ < L) (hs : IsUniformlySeparated δ s)
    (w : ι → U) (F : Finset ι) :
    |(∫ t in (-L / 2)..(L / 2),
        Real.cos (Real.pi * t / L) *
          ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • w k‖ ^ 2) -
      (2 * L / Real.pi) * ∑ k ∈ F, ‖w k‖ ^ 2| ≤
      (2 * L / Real.pi) * (4 * Real.pi ^ 2 / (L ^ 2 * δ ^ 2)) * ∑ k ∈ F, ‖w k‖ ^ 2 := by
  classical
  set N : ℕ := F.card
  let hcard : (F.image s).card = N := Finset.card_image_of_injective F (hs.injective hδ)
  let σ : Fin N ↪o ℝ := (F.image s).orderEmbOfFin hcard
  have hmem : ∀ m : Fin N, σ m ∈ F.image s := Finset.orderEmbOfFin_mem (F.image s) hcard
  let eFun : Fin N → {k : ι // k ∈ F} := fun m ↦
    ⟨Classical.choose (Finset.mem_image.mp (hmem m)),
      (Classical.choose_spec (Finset.mem_image.mp (hmem m))).1⟩
  have hs_eFun : ∀ m : Fin N, s (eFun m).1 = σ m := fun m ↦
    (Classical.choose_spec (Finset.mem_image.mp (hmem m))).2
  have he_inj : Function.Injective eFun := fun m₁ m₂ heq ↦ by
    have h1 := congrArg (fun x : {k : ι // k ∈ F} ↦ s x.1) heq
    rw [hs_eFun, hs_eFun] at h1; exact σ.injective h1
  let e : Fin N ≃ {k : ι // k ∈ F} :=
    Equiv.ofBijective eFun
      ((Fintype.bijective_iff_injective_and_card eFun).mpr ⟨he_inj, by simp [N]⟩)
  let s' : Fin N → ℝ := fun m ↦ s (e m).1
  let w' : Fin N → U := fun m ↦ w (e m).1
  have hmono : StrictMono s' := fun m₁ m₂ hlt ↦ by
    change s (eFun m₁).1 < s (eFun m₂).1; rw [hs_eFun, hs_eFun]; exact σ.strictMono hlt
  have hs'_sep : IsUniformlySeparated δ s' := fun _ _ hne ↦
    hs (Subtype.coe_injective.ne (e.injective.ne hne))
  have hsum_exp : ∀ t : ℝ,
      ∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • w k =
        ∑ m : Fin N, Complex.exp (Complex.I * (s' m : ℂ) * (t : ℂ)) • w' m := fun t ↦ by
    rw [← Finset.sum_attach F]
    exact (Equiv.sum_comp e fun x : {k : ι // k ∈ F} ↦
      Complex.exp (Complex.I * (s x.1 : ℂ) * (t : ℂ)) • w x.1).symm
  have hsum_norm : ∑ k ∈ F, ‖w k‖ ^ 2 = ∑ m : Fin N, ‖w' m‖ ^ 2 := by
    rw [← Finset.sum_attach F]
    exact (Equiv.sum_comp e fun x : {k : ι // k ∈ F} ↦ ‖w x.1‖ ^ 2).symm
  simp_rw [hsum_exp, hsum_norm]
  exact abs_weighted_norm_exp_sum_sq_sub_le_fin hδ hL hs'_sep hmono w'

private lemma integral_shift_center (a τ : ℝ) (s : ι → ℝ) (u : ι → U) (F : Finset ι) :
    (∫ t in a..(a + τ),
      ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k‖ ^ 2) =
      ∫ t in (-τ / 2)..(τ / 2),
        ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) •
          (Complex.exp (Complex.I * (s k : ℂ) * ((a + τ / 2 : ℝ) : ℂ)) • u k)‖ ^ 2 := by
  set c : ℝ := a + τ / 2
  have hcomp := intervalIntegral.integral_comp_add_right
    (f := fun t : ℝ ↦ ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k‖ ^ 2)
    (a := -τ / 2) (b := τ / 2) c
  rw [show -τ / 2 + c = a by dsimp [c]; ring, show τ / 2 + c = a + τ by dsimp [c]; ring] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma sum_norm_phase_shift_sq (c : ℝ) (s : ι → ℝ) (u : ι → U) (F : Finset ι) :
    (∑ k ∈ F, ‖Complex.exp (Complex.I * (s k : ℂ) * (c : ℂ)) • u k‖ ^ 2) =
      ∑ k ∈ F, ‖u k‖ ^ 2 := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_smul, show Complex.I * (s k : ℂ) * (c : ℂ) = ((s k * c : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Ingham's sharp lower bound for finite Hilbert-space exponential sums** (Ingham 1936):
for any `a : ℝ`, `0 < δ`, `2 * π / δ < τ`, `δ`-uniformly separated frequencies `s : ι → ℝ`,
Hilbert-space vectors `u : ι → U`, and finite index set `F : Finset ι`,
`inghamIntervalLowerConst τ δ * ∑ k ∈ F, ‖u k‖ ^ 2` bounds
`∫ t in a..(a + τ), ‖∑ k ∈ F, e^{i s_k t} • u_k‖ ^ 2` from below. -/
theorem ingham_lower_bound_finset {τ δ : ℝ} {s : ι → ℝ} (a : ℝ)
    (hδ : 0 < δ) (hτ : 2 * Real.pi / δ < τ) (hs : IsUniformlySeparated δ s)
    (u : ι → U) (F : Finset ι) :
    inghamIntervalLowerConst τ δ * ∑ k ∈ F, ‖u k‖ ^ 2 ≤
      ∫ t in a..(a + τ),
        ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k‖ ^ 2 := by
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  let w : ι → U := fun k ↦ Complex.exp (Complex.I * (s k : ℂ) * ((a + τ / 2 : ℝ) : ℂ)) • u k
  rw [integral_shift_center a τ s u F, ← sum_norm_phase_shift_sq (a + τ / 2) s u F]
  have hcore := (abs_sub_le_iff.mp (abs_weighted_norm_exp_sum_sq_sub_le hδ hτ hs w F)).2
  have hlow : inghamIntervalLowerConst τ δ * ∑ k ∈ F, ‖w k‖ ^ 2 ≤
      ∫ t in (-τ / 2)..(τ / 2),
        Real.cos (Real.pi * t / τ) *
          ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • w k‖ ^ 2 := by
    rw [inghamIntervalLowerConst_def]; linarith
  refine hlow.trans (intervalIntegral.integral_mono_on (by linarith)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun _ _ ↦ ?_)
  exact mul_le_of_le_one_left (sq_nonneg _) (Real.cos_le_one _)

/-- **Uniform Bessel upper bound for finite Hilbert-space exponential sums**:
for any `a : ℝ`, `0 < δ`, `0 < τ`, `δ`-uniformly separated frequencies `s : ι → ℝ`, Hilbert-space
vectors `u : ι → U`, and `F : Finset ι`, `inghamIntervalUpperConst τ δ * ∑ k ∈ F, ‖u k‖ ^ 2`
bounds `∫ t in a..(a + τ), ‖∑ k ∈ F, e^{i s_k t} • u_k‖ ^ 2` from above. -/
theorem ingham_upper_bound_finset {τ δ : ℝ} {s : ι → ℝ} (a : ℝ)
    (hδ : 0 < δ) (hτ : 0 < τ) (hs : IsUniformlySeparated δ s)
    (u : ι → U) (F : Finset ι) :
    (∫ t in a..(a + τ),
      ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k‖ ^ 2) ≤
      inghamIntervalUpperConst τ δ * ∑ k ∈ F, ‖u k‖ ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let w : ι → U := fun k ↦ Complex.exp (Complex.I * (s k : ℂ) * ((a + τ / 2 : ℝ) : ℂ)) • u k
  rw [integral_shift_center a τ s u F, ← sum_norm_phase_shift_sq (a + τ / 2) s u F]
  set L : ℝ := 3 * τ / 2 + 2 * Real.pi / δ
  have hL : 2 * Real.pi / δ < L := by dsimp [L]; linarith
  have hL_pos : 0 < L := lt_trans (by positivity) hL
  let Φ : ℝ → ℝ := fun t ↦
    Real.cos (Real.pi * t / L) *
      ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • w k‖ ^ 2
  have hΦ_cont : Continuous Φ := by fun_prop
  have hstep1 :
      (∫ t in (-τ / 2)..(τ / 2),
        ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • w k‖ ^ 2) ≤
        2 * ∫ t in (-τ / 2)..(τ / 2), Φ t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ ?_
    have ht_abs : |t| ≤ L / 3 := (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩).trans
      (by dsimp [L]; linarith [div_pos (mul_pos two_pos hpi) hδ])
    have hcos := one_le_two_mul_cos_pi_mul_div hL_pos ht_abs
    dsimp [Φ]; nlinarith [sq_nonneg ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • w k‖]
  have hstep2 : (∫ t in (-τ / 2)..(τ / 2), Φ t) ≤ ∫ t in (-L / 2)..(L / 2), Φ t := by
    have htauL : τ < L := by dsimp [L]; linarith [div_pos (mul_pos two_pos hpi) hδ]
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (f := Φ) (a := -L / 2) (b := -τ / 2) (c := τ / 2)
      (hΦ_cont.intervalIntegrable _ _) (hΦ_cont.intervalIntegrable _ _)).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (f := Φ) (a := -L / 2) (b := τ / 2) (c := L / 2)
      (hΦ_cont.intervalIntegrable _ _) (hΦ_cont.intervalIntegrable _ _)).symm
    have hnonneg_left : 0 ≤ ∫ t in (-L / 2)..(-τ / 2), Φ t :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
        mul_nonneg (cos_pi_mul_div_nonneg hL_pos ⟨ht.1, by linarith [ht.2]⟩) (sq_nonneg _)
    have hnonneg_right : 0 ≤ ∫ t in (τ / 2)..(L / 2), Φ t :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
        mul_nonneg (cos_pi_mul_div_nonneg hL_pos ⟨by linarith [ht.1], ht.2⟩) (sq_nonneg _)
    linarith
  have hcore : (∫ t in (-L / 2)..(L / 2), Φ t) - (2 * L / Real.pi) * ∑ k ∈ F, ‖w k‖ ^ 2 ≤
      (2 * L / Real.pi) * (4 * Real.pi ^ 2 / (L ^ 2 * δ ^ 2)) * ∑ k ∈ F, ‖w k‖ ^ 2 :=
    (abs_sub_le_iff.mp (abs_weighted_norm_exp_sum_sq_sub_le hδ hL hs w F)).1
  have hfrac_le : 4 * Real.pi ^ 2 / (L ^ 2 * δ ^ 2) ≤ 1 := by
    have hmul : 2 * Real.pi < L * δ := (div_lt_iff₀ hδ).mp hL
    exact (div_le_one (by positivity)).mpr (by nlinarith)
  have hstep3 : (∫ t in (-L / 2)..(L / 2), Φ t) ≤ (4 * L / Real.pi) * ∑ k ∈ F, ‖w k‖ ^ 2 := by
    have hsum_nonneg : 0 ≤ ∑ k ∈ F, ‖w k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : (2 * L / Real.pi) * (4 * Real.pi ^ 2 / (L ^ 2 * δ ^ 2)) * ∑ k ∈ F, ‖w k‖ ^ 2 ≤
        (2 * L / Real.pi) * 1 * ∑ k ∈ F, ‖w k‖ ^ 2 := by gcongr
    have htwo : (2 * L / Real.pi) * ∑ k ∈ F, ‖w k‖ ^ 2 +
        (2 * L / Real.pi) * 1 * ∑ k ∈ F, ‖w k‖ ^ 2 =
        (4 * L / Real.pi) * ∑ k ∈ F, ‖w k‖ ^ 2 := by ring
    linarith
  have hconst_eq : 2 * (4 * L / Real.pi) = inghamIntervalUpperConst τ δ := by
    rw [inghamIntervalUpperConst_def]; dsimp [L]; field_simp [hpi.ne', hδ.ne']; ring
  calc (∫ t in (-τ / 2)..(τ / 2),
        ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • w k‖ ^ 2)
      ≤ 2 * ∫ t in (-τ / 2)..(τ / 2), Φ t := hstep1
    _ ≤ 2 * ∫ t in (-L / 2)..(L / 2), Φ t := by linarith
    _ ≤ 2 * ((4 * L / Real.pi) * ∑ k ∈ F, ‖w k‖ ^ 2) := by linarith
    _ = inghamIntervalUpperConst τ δ * ∑ k ∈ F, ‖w k‖ ^ 2 := by rw [← mul_assoc, hconst_eq]

/-- Combined two-sided Ingham inequality for finite Hilbert-space exponential sums when
`0 < δ` and `2 * π / δ < τ`. -/
theorem ingham_bounds_finset {τ δ : ℝ} {s : ι → ℝ} (a : ℝ)
    (hδ : 0 < δ) (hτ : 2 * Real.pi / δ < τ) (hs : IsUniformlySeparated δ s)
    (u : ι → U) (F : Finset ι) :
    inghamIntervalLowerConst τ δ * ∑ k ∈ F, ‖u k‖ ^ 2 ≤
        (∫ t in a..(a + τ),
          ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k‖ ^ 2) ∧
      (∫ t in a..(a + τ),
        ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k‖ ^ 2) ≤
        inghamIntervalUpperConst τ δ * ∑ k ∈ F, ‖u k‖ ^ 2 :=
  ⟨ingham_lower_bound_finset a hδ hτ hs u F,
    ingham_upper_bound_finset a hδ (lt_trans (by positivity) hτ) hs u F⟩

end FiniteSumBounds

/-! ### 4. Infinite-series uniform-limit and eigenbasis orbit observability transfers -/

section UniformLimitTransfer

variable {ι : Type*} {U : Type*} [NormedAddCommGroup U]

private lemma tendsto_integral_norm_sq_of_tendstoUniformlyOn {a τ : ℝ} (hτ : 0 ≤ τ)
    {S : Finset ι → ℝ → U} {g : ℝ → U} (hS : ∀ F : Finset ι, Continuous (S F))
    (hunif : TendstoUniformlyOn S g Filter.atTop (Set.Icc a (a + τ))) :
    Tendsto (fun F : Finset ι ↦ ∫ t in a..(a + τ), ‖S F t‖ ^ 2)
      Filter.atTop (𝓝 (∫ t in a..(a + τ), ‖g t‖ ^ 2)) := by
  have hab : a ≤ a + τ := by linarith
  have hg : ContinuousOn g (Set.Icc a (a + τ)) :=
    hunif.continuousOn (Eventually.of_forall fun F ↦ (hS F).continuousOn).frequently
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hg.norm).bddAbove
  set B : ℝ := max M 0
  have hB0 : 0 ≤ B := le_max_right M 0
  have hg_le : ∀ t ∈ Set.Icc a (a + τ), ‖g t‖ ≤ B := fun t ht ↦
    (hM ⟨t, ht, rfl⟩).trans (le_max_left M 0)
  have hg_sq_cont : ContinuousOn (fun t : ℝ ↦ ‖g t‖ ^ 2) (Set.uIcc a (a + τ)) := by
    rw [Set.uIcc_of_le hab]; exact hg.norm.pow 2
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  set η : ℝ := ε / ((2 * B + 1) * (τ + 1))
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) 1 one_pos,
    (Metric.tendstoUniformlyOn_iff.mp hunif) η (by positivity)] with F hF1 hF2
  have hdiff_le : ∀ t ∈ Set.Icc a (a + τ), |‖S F t‖ ^ 2 - ‖g t‖ ^ 2| ≤ ε / (τ + 1) := by
    intro t ht
    have hd1 : ‖S F t - g t‖ < 1 := by simpa [dist_eq_norm, norm_sub_rev] using hF1 t ht
    have hd2 : ‖S F t - g t‖ < η := by simpa [dist_eq_norm, norm_sub_rev] using hF2 t ht
    have hSF_le : ‖S F t‖ ≤ B + 1 := by
      have htri : ‖S F t‖ ≤ ‖g t‖ + ‖S F t - g t‖ := by
        simpa using norm_add_le (g t) (S F t - g t)
      linarith [hg_le t ht]
    calc |‖S F t‖ ^ 2 - ‖g t‖ ^ 2|
        = |‖S F t‖ - ‖g t‖| * |‖S F t‖ + ‖g t‖| := by rw [← abs_mul]; congr 1; ring
      _ ≤ ‖S F t - g t‖ * (2 * B + 1) := by
          have h2 : |‖S F t‖ + ‖g t‖| ≤ 2 * B + 1 := by
            rw [abs_of_nonneg (by positivity)]; linarith [hg_le t ht]
          exact mul_le_mul (abs_norm_sub_norm_le _ _) h2 (abs_nonneg _) (norm_nonneg _)
      _ ≤ η * (2 * B + 1) := mul_le_mul_of_nonneg_right hd2.le (by positivity)
      _ = ε / (τ + 1) := by
          dsimp [η]
          have h2B1 : 2 * B + 1 ≠ 0 := by positivity
          have hτ1 : τ + 1 ≠ 0 := by positivity
          field_simp [h2B1, hτ1]
  have hSF_int : IntervalIntegrable (fun t : ℝ ↦ ‖S F t‖ ^ 2) volume a (a + τ) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hg_int : IntervalIntegrable (fun t : ℝ ↦ ‖g t‖ ^ 2) volume a (a + τ) :=
    hg_sq_cont.intervalIntegrable
  have hsub_int := hSF_int.sub hg_int
  have hup : (∫ t in a..(a + τ), (‖S F t‖ ^ 2 - ‖g t‖ ^ 2)) ≤ τ * (ε / (τ + 1)) :=
    (intervalIntegral.integral_mono_on hab hsub_int intervalIntegrable_const fun t ht ↦
      (abs_le.mp (hdiff_le t ht)).2).trans_eq (by simp [mul_div_assoc])
  have hlow : -(τ * (ε / (τ + 1))) ≤ ∫ t in a..(a + τ), (‖S F t‖ ^ 2 - ‖g t‖ ^ 2) :=
    (show -(τ * (ε / (τ + 1))) = ∫ _ in a..(a + τ), -(ε / (τ + 1)) by
      simp [mul_div_assoc]).trans_le
      (intervalIntegral.integral_mono_on hab intervalIntegrable_const hsub_int fun t ht ↦
        (abs_le.mp (hdiff_le t ht)).1)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hSF_int hg_int]
  refine (abs_le.mpr ⟨hlow, hup⟩).trans_lt ?_
  have hτ1 : 0 < τ + 1 := by positivity
  calc τ * (ε / (τ + 1)) < (τ + 1) * (ε / (τ + 1)) := by gcongr; linarith
    _ = ε := mul_div_cancel₀ ε hτ1.ne'

/-- Any uniform limit on `[a, b]` of finite Hilbert-space exponential sums is continuous on
`[a, b]`. -/
theorem continuousOn_of_tendstoUniformlyOn_exp_sum [NormedSpace ℂ U] {a b : ℝ} {s : ι → ℝ}
    {u : ι → U} {g : ℝ → U}
    (hunif : TendstoUniformlyOn
      (fun (F : Finset ι) (t : ℝ) ↦ ∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k)
      g Filter.atTop (Set.Icc a b)) :
    ContinuousOn g (Set.Icc a b) :=
  hunif.continuousOn
    (Eventually.of_forall fun _ ↦ (Continuous.continuousOn (by fun_prop))).frequently

section InnerProductU

variable [InnerProductSpace ℂ U]

/-- **Infinite-series Ingham lower bound under uniform convergence**:
if `0 < δ`, `2 * π / δ < τ`, `s : ι → ℝ` is `δ`-uniformly separated, `∑' k, ‖u k‖ ^ 2` is summable,
and the finite exponential partial sums converge uniformly on `[a, a + τ]` to `g : ℝ → U`, then
`inghamIntervalLowerConst τ δ * (∑' k : ι, ‖u k‖ ^ 2) ≤ ∫ t in a..(a + τ), ‖g t‖ ^ 2`. -/
theorem ingham_lower_bound_tsum_of_tendstoUniformlyOn {a τ δ : ℝ} {s : ι → ℝ} {u : ι → U}
    {g : ℝ → U} (hδ : 0 < δ) (hτ : 2 * Real.pi / δ < τ) (hs : IsUniformlySeparated δ s)
    (hu : Summable (fun k : ι ↦ ‖u k‖ ^ 2))
    (hunif : TendstoUniformlyOn
      (fun (F : Finset ι) (t : ℝ) ↦ ∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k)
      g Filter.atTop (Set.Icc a (a + τ))) :
    inghamIntervalLowerConst τ δ * (∑' k : ι, ‖u k‖ ^ 2) ≤ ∫ t in a..(a + τ), ‖g t‖ ^ 2 := by
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  have hlim_lhs : Tendsto (fun F : Finset ι ↦ inghamIntervalLowerConst τ δ * ∑ k ∈ F, ‖u k‖ ^ 2)
      Filter.atTop (𝓝 (inghamIntervalLowerConst τ δ * ∑' k : ι, ‖u k‖ ^ 2)) :=
    hu.hasSum.const_mul (inghamIntervalLowerConst τ δ)
  exact le_of_tendsto_of_tendsto hlim_lhs
    (tendsto_integral_norm_sq_of_tendstoUniformlyOn hτ_pos.le (fun _ ↦ by fun_prop) hunif)
    (Eventually.of_forall fun F ↦ ingham_lower_bound_finset a hδ hτ hs u F)

/-- **Infinite-series Bessel upper bound under uniform convergence**:
if `0 < δ`, `0 < τ`, `s : ι → ℝ` is `δ`-uniformly separated, `∑' k, ‖u k‖ ^ 2` is summable, and the
finite exponential partial sums converge uniformly on `[a, a + τ]` to `g : ℝ → U`, then
`∫ t in a..(a + τ), ‖g t‖ ^ 2 ≤ inghamIntervalUpperConst τ δ * (∑' k : ι, ‖u k‖ ^ 2)`. -/
theorem ingham_upper_bound_tsum_of_tendstoUniformlyOn {a τ δ : ℝ} {s : ι → ℝ} {u : ι → U}
    {g : ℝ → U} (hδ : 0 < δ) (hτ : 0 < τ) (hs : IsUniformlySeparated δ s)
    (hu : Summable (fun k : ι ↦ ‖u k‖ ^ 2))
    (hunif : TendstoUniformlyOn
      (fun (F : Finset ι) (t : ℝ) ↦ ∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k)
      g Filter.atTop (Set.Icc a (a + τ))) :
    (∫ t in a..(a + τ), ‖g t‖ ^ 2) ≤ inghamIntervalUpperConst τ δ * (∑' k : ι, ‖u k‖ ^ 2) := by
  have hlim_rhs : Tendsto (fun F : Finset ι ↦ inghamIntervalUpperConst τ δ * ∑ k ∈ F, ‖u k‖ ^ 2)
      Filter.atTop (𝓝 (inghamIntervalUpperConst τ δ * ∑' k : ι, ‖u k‖ ^ 2)) :=
    hu.hasSum.const_mul (inghamIntervalUpperConst τ δ)
  exact le_of_tendsto_of_tendsto
    (tendsto_integral_norm_sq_of_tendstoUniformlyOn hτ.le (fun _ ↦ by fun_prop) hunif) hlim_rhs
    (Eventually.of_forall fun F ↦ ingham_upper_bound_finset a hδ hτ hs u F)

/-- Combined two-sided infinite-series Ingham inequality under uniform convergence on `[a, a + τ]`
for `0 < δ` and `2 * π / δ < τ`. -/
theorem ingham_bounds_tsum_of_tendstoUniformlyOn {a τ δ : ℝ} {s : ι → ℝ} {u : ι → U}
    {g : ℝ → U} (hδ : 0 < δ) (hτ : 2 * Real.pi / δ < τ) (hs : IsUniformlySeparated δ s)
    (hu : Summable (fun k : ι ↦ ‖u k‖ ^ 2))
    (hunif : TendstoUniformlyOn
      (fun (F : Finset ι) (t : ℝ) ↦ ∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k)
      g Filter.atTop (Set.Icc a (a + τ))) :
    inghamIntervalLowerConst τ δ * (∑' k : ι, ‖u k‖ ^ 2) ≤ (∫ t in a..(a + τ), ‖g t‖ ^ 2) ∧
      (∫ t in a..(a + τ), ‖g t‖ ^ 2) ≤ inghamIntervalUpperConst τ δ * (∑' k : ι, ‖u k‖ ^ 2) :=
  ⟨ingham_lower_bound_tsum_of_tendstoUniformlyOn hδ hτ hs hu hunif,
    ingham_upper_bound_tsum_of_tendstoUniformlyOn hδ (lt_trans (by positivity) hτ) hs hu hunif⟩

end InnerProductU

end UniformLimitTransfer

section OrbitTransfer

variable {ι : Type*} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {U : Type*} [NormedAddCommGroup U]

section NormedU

variable [NormedSpace ℂ U]

/-- Summability of the weighted Fourier-coefficient series `k ↦ ‖⟪e k, x₀⟫_ℂ‖ ^ 2 * ‖C (e k)‖ ^ 2`
for any Hilbert basis `e : HilbertBasis ι ℂ X` and bounded linear observation map
`C : X →L[ℂ] U`. -/
theorem summable_norm_inner_sq_mul_norm_apply_sq
    (e : HilbertBasis ι ℂ X) (C : X →L[ℂ] U) (x₀ : X) :
    Summable (fun k : ι ↦ ‖⟪e k, x₀⟫_ℂ‖ ^ 2 * ‖C (e k)‖ ^ 2) := by
  have h1 : Summable (fun k : ι ↦ ‖⟪e k, x₀⟫_ℂ‖ ^ 2) := by
    refine (e.summable_inner_mul_inner x₀ x₀).norm.congr fun k ↦ ?_
    rw [norm_mul, norm_inner_symm, sq]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (h1.mul_right (‖C‖ ^ 2))
  have hCe : ‖C (e k)‖ ≤ ‖C‖ := by simpa [e.orthonormal.1 k] using C.le_opNorm (e k)
  gcongr

/-- Uniform convergence on `[0, τ]` of the finite eigenbasis exponential expansion of `C (T t x₀)`
when `T : ℝ → X →L[ℂ] X` is uniformly norm-bounded on `[0, τ]` and acts on `e k` by
`e^{i s_k t}`. -/
theorem tendstoUniformlyOn_orbit_hilbertBasis
    (e : HilbertBasis ι ℂ X) (T : ℝ → X →L[ℂ] X) (C : X →L[ℂ] U) {τ : ℝ} {s : ι → ℝ} (x₀ : X)
    (hM : ∃ M : ℝ, ∀ t ∈ Set.Icc 0 τ, ‖T t‖ ≤ M)
    (hTe : ∀ k : ι, ∀ t ∈ Set.Icc 0 τ,
      T t (e k) = Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • e k) :
    TendstoUniformlyOn
      (fun (F : Finset ι) (t : ℝ) ↦
        ∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • (⟪e k, x₀⟫_ℂ • C (e k)))
      (fun t : ℝ ↦ C (T t x₀)) Filter.atTop (Set.Icc 0 τ) := by
  obtain ⟨M, hM⟩ := hM
  set K : ℝ := ‖C‖ * max M 0 + 1
  have hK : 0 < K := by positivity
  have hrepr : HasSum (fun k : ι ↦ ⟪e k, x₀⟫_ℂ • e k) x₀ := by
    simpa [e.repr_apply_apply] using e.hasSum_repr x₀
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [(Metric.tendsto_nhds.mp hrepr) (ε / K) (div_pos hε hK)] with F hF t ht
  have hsum_eq :
      C (T t (∑ k ∈ F, ⟪e k, x₀⟫_ℂ • e k)) =
        ∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • (⟪e k, x₀⟫_ℂ • C (e k)) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, hTe k t ht, map_smul, smul_comm]
  rw [dist_eq_norm, ← hsum_eq, ← map_sub, ← map_sub]
  have hrem_lt : ‖x₀ - ∑ k ∈ F, ⟪e k, x₀⟫_ℂ • e k‖ < ε / K := by
    simpa [dist_eq_norm, norm_sub_rev] using hF
  have hT_le : ‖T t‖ ≤ max M 0 := (hM t ht).trans (le_max_left M 0)
  calc ‖C (T t (x₀ - ∑ k ∈ F, ⟪e k, x₀⟫_ℂ • e k))‖
      ≤ ‖C‖ * (‖T t‖ * ‖x₀ - ∑ k ∈ F, ⟪e k, x₀⟫_ℂ • e k‖) :=
        (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((T t).le_opNorm _) (norm_nonneg C))
    _ ≤ ‖C‖ * (max M 0 * ‖x₀ - ∑ k ∈ F, ⟪e k, x₀⟫_ℂ • e k‖) := by gcongr
    _ ≤ K * ‖x₀ - ∑ k ∈ F, ⟪e k, x₀⟫_ℂ • e k‖ := by
        dsimp [K]; nlinarith [norm_nonneg (x₀ - ∑ k ∈ F, ⟪e k, x₀⟫_ℂ • e k)]
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hrem_lt hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Continuity of the observed orbit `t ↦ C (T t x₀)` on `[0, τ]` for any uniformly norm-bounded
family `T : ℝ → X →L[ℂ] X` acting diagonally by `e^{i s_k t}` on a Hilbert basis `e`. -/
theorem continuousOn_orbit_hilbertBasis
    (e : HilbertBasis ι ℂ X) (T : ℝ → X →L[ℂ] X) (C : X →L[ℂ] U) {τ : ℝ} {s : ι → ℝ} (x₀ : X)
    (hM : ∃ M : ℝ, ∀ t ∈ Set.Icc 0 τ, ‖T t‖ ≤ M)
    (hTe : ∀ k : ι, ∀ t ∈ Set.Icc 0 τ,
      T t (e k) = Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • e k) :
    ContinuousOn (fun t : ℝ ↦ C (T t x₀)) (Set.Icc 0 τ) :=
  continuousOn_of_tendstoUniformlyOn_exp_sum (tendstoUniformlyOn_orbit_hilbertBasis e T C x₀ hM hTe)

private def promoteRealOrbit (T : ℝ → X →L[ℝ] X) {τ : ℝ}
    (hT_smul : ∀ t ∈ Set.Icc 0 τ, ∀ (z : ℂ) (x : X), T t (z • x) = z • T t x) (t : ℝ) :
    X →L[ℂ] X := by
  classical
  exact if ht : t ∈ Set.Icc 0 τ then
    { toFun := T t, map_add' := (T t).map_add, map_smul' := hT_smul t ht, cont := (T t).continuous }
  else 0

private lemma promoteRealOrbit_apply_of_mem (T : ℝ → X →L[ℝ] X) {τ : ℝ}
    (hT_smul : ∀ t ∈ Set.Icc 0 τ, ∀ (z : ℂ) (x : X), T t (z • x) = z • T t x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) (x : X) :
    promoteRealOrbit T hT_smul t x = T t x := by
  classical
  simp [promoteRealOrbit, ht]

private lemma norm_promoteRealOrbit_le (T : ℝ → X →L[ℝ] X) {τ : ℝ}
    (hT_smul : ∀ t ∈ Set.Icc 0 τ, ∀ (z : ℂ) (x : X), T t (z • x) = z • T t x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    ‖promoteRealOrbit T hT_smul t‖ ≤ ‖T t‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (T t)) fun x ↦ ?_
  rw [promoteRealOrbit_apply_of_mem T hT_smul ht x]
  exact (T t).le_opNorm x

/-- Continuity of `t ↦ C (T t x₀)` on `[0, τ]` for an `ℝ`-linear operator family
`T : ℝ → X →L[ℝ] X` commuting with complex scalar multiplication (such as
`StronglyContinuousSemigroup.realOperator`). -/
theorem continuousOn_realOrbit_hilbertBasis
    (e : HilbertBasis ι ℂ X) (T : ℝ → X →L[ℝ] X) (C : X →L[ℂ] U) {τ : ℝ} {s : ι → ℝ} (x₀ : X)
    (hT_smul : ∀ t ∈ Set.Icc 0 τ, ∀ (z : ℂ) (x : X), T t (z • x) = z • T t x)
    (hM : ∃ M : ℝ, ∀ t ∈ Set.Icc 0 τ, ‖T t‖ ≤ M)
    (hTe : ∀ k : ι, ∀ t ∈ Set.Icc 0 τ,
      T t (e k) = Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • e k) :
    ContinuousOn (fun t : ℝ ↦ C (T t x₀)) (Set.Icc 0 τ) := by
  obtain ⟨M, hM⟩ := hM
  have hc := continuousOn_orbit_hilbertBasis e (promoteRealOrbit T hT_smul) C x₀
    ⟨M, fun t ht ↦ (norm_promoteRealOrbit_le T hT_smul ht).trans (hM t ht)⟩
    (fun k t ht ↦ by rw [promoteRealOrbit_apply_of_mem T hT_smul ht, hTe k t ht])
  exact hc.congr fun t ht ↦ by dsimp only; rw [promoteRealOrbit_apply_of_mem T hT_smul ht]

end NormedU

section InnerProductOrbit

variable [InnerProductSpace ℂ U]

/-- **Eigenbasis orbit Ingham observability lower bound** (`ℂ`-linear operators):
for a Hilbert basis `e : HilbertBasis ι ℂ X`, bounded family `T : ℝ → X →L[ℂ] X` acting on `e k`
by `e^{i s_k t}` on `[0, τ]`, observation operator `C : X →L[ℂ] U`, and `δ`-uniformly separated
frequencies `s` with `0 < δ` and `2 * π / δ < τ`,
`inghamIntervalLowerConst τ δ * ∑' k, ‖⟪e k, x₀⟫_ℂ‖ ^ 2 * ‖C (e k)‖ ^ 2` bounds
`∫ t in 0..τ, ‖C (T t x₀)‖ ^ 2` from below. -/
theorem ingham_orbit_lower_bound
    (e : HilbertBasis ι ℂ X) (T : ℝ → X →L[ℂ] X) (C : X →L[ℂ] U) {τ δ : ℝ} {s : ι → ℝ}
    (hδ : 0 < δ) (hτ : 2 * Real.pi / δ < τ) (hs : IsUniformlySeparated δ s) (x₀ : X)
    (hM : ∃ M : ℝ, ∀ t ∈ Set.Icc 0 τ, ‖T t‖ ≤ M)
    (hTe : ∀ k : ι, ∀ t ∈ Set.Icc 0 τ,
      T t (e k) = Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • e k) :
    inghamIntervalLowerConst τ δ * (∑' k : ι, ‖⟪e k, x₀⟫_ℂ‖ ^ 2 * ‖C (e k)‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..τ, ‖C (T t x₀)‖ ^ 2 := by
  let u : ι → U := fun k ↦ ⟪e k, x₀⟫_ℂ • C (e k)
  have hu_eq : (fun k : ι ↦ ‖u k‖ ^ 2) = fun k : ι ↦ ‖⟪e k, x₀⟫_ℂ‖ ^ 2 * ‖C (e k)‖ ^ 2 := by
    ext k; dsimp [u]; rw [norm_smul, mul_pow]
  have hu : Summable (fun k : ι ↦ ‖u k‖ ^ 2) := by
    rw [hu_eq]; exact summable_norm_inner_sq_mul_norm_apply_sq e C x₀
  have hunif : TendstoUniformlyOn
      (fun (F : Finset ι) (t : ℝ) ↦ ∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k)
      (fun t : ℝ ↦ C (T t x₀)) Filter.atTop (Set.Icc 0 (0 + τ)) := by
    simpa only [zero_add] using tendstoUniformlyOn_orbit_hilbertBasis e T C x₀ hM hTe
  simpa only [hu_eq, zero_add] using ingham_lower_bound_tsum_of_tendstoUniformlyOn hδ hτ hs hu hunif

/-- **Eigenbasis orbit Bessel observability upper bound** (`ℂ`-linear operators):
for `0 < δ`, `0 < τ`, and `δ`-uniformly separated frequencies `s : ι → ℝ`,
`∫ t in 0..τ, ‖C (T t x₀)‖ ^ 2` is bounded above by
`inghamIntervalUpperConst τ δ * ∑' k, ‖⟪e k, x₀⟫_ℂ‖ ^ 2 * ‖C (e k)‖ ^ 2`. -/
theorem ingham_orbit_upper_bound
    (e : HilbertBasis ι ℂ X) (T : ℝ → X →L[ℂ] X) (C : X →L[ℂ] U) {τ δ : ℝ} {s : ι → ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ) (hs : IsUniformlySeparated δ s) (x₀ : X)
    (hM : ∃ M : ℝ, ∀ t ∈ Set.Icc 0 τ, ‖T t‖ ≤ M)
    (hTe : ∀ k : ι, ∀ t ∈ Set.Icc 0 τ,
      T t (e k) = Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • e k) :
    (∫ t in (0 : ℝ)..τ, ‖C (T t x₀)‖ ^ 2) ≤
      inghamIntervalUpperConst τ δ * (∑' k : ι, ‖⟪e k, x₀⟫_ℂ‖ ^ 2 * ‖C (e k)‖ ^ 2) := by
  let u : ι → U := fun k ↦ ⟪e k, x₀⟫_ℂ • C (e k)
  have hu_eq : (fun k : ι ↦ ‖u k‖ ^ 2) = fun k : ι ↦ ‖⟪e k, x₀⟫_ℂ‖ ^ 2 * ‖C (e k)‖ ^ 2 := by
    ext k; dsimp [u]; rw [norm_smul, mul_pow]
  have hu : Summable (fun k : ι ↦ ‖u k‖ ^ 2) := by
    rw [hu_eq]; exact summable_norm_inner_sq_mul_norm_apply_sq e C x₀
  have hunif : TendstoUniformlyOn
      (fun (F : Finset ι) (t : ℝ) ↦ ∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k)
      (fun t : ℝ ↦ C (T t x₀)) Filter.atTop (Set.Icc 0 (0 + τ)) := by
    simpa only [zero_add] using tendstoUniformlyOn_orbit_hilbertBasis e T C x₀ hM hTe
  simpa only [hu_eq, zero_add] using ingham_upper_bound_tsum_of_tendstoUniformlyOn hδ hτ hs hu hunif

/-- Combined summability and two-sided Ingham observability bounds along a `ℂ`-linear eigenbasis
orbit on `[0, τ]` for `0 < δ` and `2 * π / δ < τ`. -/
theorem ingham_orbit_bounds
    (e : HilbertBasis ι ℂ X) (T : ℝ → X →L[ℂ] X) (C : X →L[ℂ] U) {τ δ : ℝ} {s : ι → ℝ}
    (hδ : 0 < δ) (hτ : 2 * Real.pi / δ < τ) (hs : IsUniformlySeparated δ s) (x₀ : X)
    (hM : ∃ M : ℝ, ∀ t ∈ Set.Icc 0 τ, ‖T t‖ ≤ M)
    (hTe : ∀ k : ι, ∀ t ∈ Set.Icc 0 τ,
      T t (e k) = Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • e k) :
    Summable (fun k : ι ↦ ‖⟪e k, x₀⟫_ℂ‖ ^ 2 * ‖C (e k)‖ ^ 2) ∧
      inghamIntervalLowerConst τ δ * (∑' k : ι, ‖⟪e k, x₀⟫_ℂ‖ ^ 2 * ‖C (e k)‖ ^ 2) ≤
        (∫ t in (0 : ℝ)..τ, ‖C (T t x₀)‖ ^ 2) ∧
      (∫ t in (0 : ℝ)..τ, ‖C (T t x₀)‖ ^ 2) ≤
        inghamIntervalUpperConst τ δ * (∑' k : ι, ‖⟪e k, x₀⟫_ℂ‖ ^ 2 * ‖C (e k)‖ ^ 2) :=
  ⟨summable_norm_inner_sq_mul_norm_apply_sq e C x₀,
    ingham_orbit_lower_bound e T C hδ hτ hs x₀ hM hTe,
    ingham_orbit_upper_bound e T C hδ (lt_trans (by positivity) hτ) hs x₀ hM hTe⟩

/-- **Eigenbasis orbit Ingham observability lower bound** for `ℝ`-linear operator families
`T : ℝ → X →L[ℝ] X` commuting with `ℂ`-scalar multiplication (directly compatible with
`StronglyContinuousSemigroup.realOperator`). -/
theorem ingham_realOrbit_lower_bound
    (e : HilbertBasis ι ℂ X) (T : ℝ → X →L[ℝ] X) (C : X →L[ℂ] U) {τ δ : ℝ} {s : ι → ℝ}
    (hδ : 0 < δ) (hτ : 2 * Real.pi / δ < τ) (hs : IsUniformlySeparated δ s) (x₀ : X)
    (hT_smul : ∀ t ∈ Set.Icc 0 τ, ∀ (z : ℂ) (x : X), T t (z • x) = z • T t x)
    (hM : ∃ M : ℝ, ∀ t ∈ Set.Icc 0 τ, ‖T t‖ ≤ M)
    (hTe : ∀ k : ι, ∀ t ∈ Set.Icc 0 τ,
      T t (e k) = Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • e k) :
    inghamIntervalLowerConst τ δ * (∑' k : ι, ‖⟪e k, x₀⟫_ℂ‖ ^ 2 * ‖C (e k)‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..τ, ‖C (T t x₀)‖ ^ 2 := by
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  obtain ⟨M, hM⟩ := hM
  have h := ingham_orbit_lower_bound e (promoteRealOrbit T hT_smul) C hδ hτ hs x₀
    ⟨M, fun t ht ↦ (norm_promoteRealOrbit_le T hT_smul ht).trans (hM t ht)⟩
    (fun k t ht ↦ by rw [promoteRealOrbit_apply_of_mem T hT_smul ht, hTe k t ht])
  refine h.trans_eq (intervalIntegral.integral_congr fun t ht ↦ ?_)
  rw [Set.uIcc_of_le hτ_pos.le] at ht
  rw [promoteRealOrbit_apply_of_mem T hT_smul ht]

/-- **Eigenbasis orbit Bessel observability upper bound** for `ℝ`-linear operator families
`T : ℝ → X →L[ℝ] X` commuting with `ℂ`-scalar multiplication. -/
theorem ingham_realOrbit_upper_bound
    (e : HilbertBasis ι ℂ X) (T : ℝ → X →L[ℝ] X) (C : X →L[ℂ] U) {τ δ : ℝ} {s : ι → ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ) (hs : IsUniformlySeparated δ s) (x₀ : X)
    (hT_smul : ∀ t ∈ Set.Icc 0 τ, ∀ (z : ℂ) (x : X), T t (z • x) = z • T t x)
    (hM : ∃ M : ℝ, ∀ t ∈ Set.Icc 0 τ, ‖T t‖ ≤ M)
    (hTe : ∀ k : ι, ∀ t ∈ Set.Icc 0 τ,
      T t (e k) = Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • e k) :
    (∫ t in (0 : ℝ)..τ, ‖C (T t x₀)‖ ^ 2) ≤
      inghamIntervalUpperConst τ δ * (∑' k : ι, ‖⟪e k, x₀⟫_ℂ‖ ^ 2 * ‖C (e k)‖ ^ 2) := by
  obtain ⟨M, hM⟩ := hM
  have h := ingham_orbit_upper_bound e (promoteRealOrbit T hT_smul) C hδ hτ hs x₀
    ⟨M, fun t ht ↦ (norm_promoteRealOrbit_le T hT_smul ht).trans (hM t ht)⟩
    (fun k t ht ↦ by rw [promoteRealOrbit_apply_of_mem T hT_smul ht, hTe k t ht])
  refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans_le h
  rw [Set.uIcc_of_le hτ.le] at ht
  rw [promoteRealOrbit_apply_of_mem T hT_smul ht]

/-- Combined summability and two-sided Ingham observability bounds along an `ℝ`-linear eigenbasis
orbit commuting with complex scalar multiplication on `[0, τ]` for `0 < δ` and `2 * π / δ < τ`. -/
theorem ingham_realOrbit_bounds
    (e : HilbertBasis ι ℂ X) (T : ℝ → X →L[ℝ] X) (C : X →L[ℂ] U) {τ δ : ℝ} {s : ι → ℝ}
    (hδ : 0 < δ) (hτ : 2 * Real.pi / δ < τ) (hs : IsUniformlySeparated δ s) (x₀ : X)
    (hT_smul : ∀ t ∈ Set.Icc 0 τ, ∀ (z : ℂ) (x : X), T t (z • x) = z • T t x)
    (hM : ∃ M : ℝ, ∀ t ∈ Set.Icc 0 τ, ‖T t‖ ≤ M)
    (hTe : ∀ k : ι, ∀ t ∈ Set.Icc 0 τ,
      T t (e k) = Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • e k) :
    Summable (fun k : ι ↦ ‖⟪e k, x₀⟫_ℂ‖ ^ 2 * ‖C (e k)‖ ^ 2) ∧
      inghamIntervalLowerConst τ δ * (∑' k : ι, ‖⟪e k, x₀⟫_ℂ‖ ^ 2 * ‖C (e k)‖ ^ 2) ≤
        (∫ t in (0 : ℝ)..τ, ‖C (T t x₀)‖ ^ 2) ∧
      (∫ t in (0 : ℝ)..τ, ‖C (T t x₀)‖ ^ 2) ≤
        inghamIntervalUpperConst τ δ * (∑' k : ι, ‖⟪e k, x₀⟫_ℂ‖ ^ 2 * ‖C (e k)‖ ^ 2) :=
  ⟨summable_norm_inner_sq_mul_norm_apply_sq e C x₀,
    ingham_realOrbit_lower_bound e T C hδ hτ hs x₀ hT_smul hM hTe,
    ingham_realOrbit_upper_bound e T C hδ (lt_trans (by positivity) hτ) hs x₀ hT_smul hM hTe⟩

end InnerProductOrbit

end OrbitTransfer

/-! ### 5. Nontrivial witnesses and hypothesis-sharpness counterexamples -/

section Witnesses

/-- Evaluation of `Fourier.inghamIntervalLowerConst` at `τ = 3 * π` and `δ = 1`:
`inghamIntervalLowerConst (3 * π) 1 = 10 / 3`. -/
theorem inghamIntervalLowerConst_three_pi_one : inghamIntervalLowerConst (3 * Real.pi) 1 =
    10 / 3 := by
  rw [inghamIntervalLowerConst_def]; field_simp [Real.pi_ne_zero]; ring

/-- Evaluation of `Fourier.inghamIntervalUpperConst` at `τ = 3 * π` and `δ = 1`:
`inghamIntervalUpperConst (3 * π) 1 = 52`. -/
theorem inghamIntervalUpperConst_three_pi_one : inghamIntervalUpperConst (3 * Real.pi) 1 = 52 := by
  rw [inghamIntervalUpperConst_def]; field_simp [Real.pi_ne_zero]; ring

/-- Concrete two-sided Ingham inequality on `ℂ` for integer frequencies `s (k : ℤ) = k` (`δ = 1`)
over `[a, a + 3 * π]`. -/
theorem ingham_bounds_intCast_three_pi (a : ℝ) (u : ℤ → ℂ) (F : Finset ℤ) :
    (10 / 3 : ℝ) * ∑ k ∈ F, ‖u k‖ ^ 2 ≤
        (∫ t in a..(a + 3 * Real.pi),
          ‖∑ k ∈ F, Complex.exp (Complex.I * ((k : ℝ) : ℂ) * (t : ℂ)) • u k‖ ^ 2) ∧
      (∫ t in a..(a + 3 * Real.pi),
        ‖∑ k ∈ F, Complex.exp (Complex.I * ((k : ℝ) : ℂ) * (t : ℂ)) • u k‖ ^ 2) ≤
        52 * ∑ k ∈ F, ‖u k‖ ^ 2 := by
  have hτ : 2 * Real.pi / 1 < 3 * Real.pi := by linarith [Real.pi_pos]
  have hb := ingham_bounds_finset a one_pos hτ isUniformlySeparated_intCast u F
  rwa [inghamIntervalLowerConst_three_pi_one, inghamIntervalUpperConst_three_pi_one] at hb

/-- Active `[Nontrivial]` witness on `U = ℂ` with `ι = ℤ`, `s k = k`, `δ = 1`, and `τ = 3 * π`:
for `F = {0, 1}` and unit amplitudes `u = 1`, `∑ k ∈ F, ‖u k‖ ^ 2 = 2` and the exponential energy
on `[0, 3 * π]` lies in `[20 / 3, 104]`. -/
theorem exists_ingham_witness_int_complex :
    ∃ (F : Finset ℤ) (u : ℤ → ℂ),
      ∑ k ∈ F, ‖u k‖ ^ 2 = 2 ∧
      (20 / 3 : ℝ) ≤
        (∫ t in (0 : ℝ)..(3 * Real.pi),
          ‖∑ k ∈ F, Complex.exp (Complex.I * ((k : ℝ) : ℂ) * (t : ℂ)) • u k‖ ^ 2) ∧
      (∫ t in (0 : ℝ)..(3 * Real.pi),
        ‖∑ k ∈ F, Complex.exp (Complex.I * ((k : ℝ) : ℂ) * (t : ℂ)) • u k‖ ^ 2) ≤ 104 := by
  refine ⟨({0, 1} : Finset ℤ), fun _ ↦ (1 : ℂ), by norm_num, ?_⟩
  have hb := ingham_bounds_intCast_three_pi 0 (fun _ : ℤ ↦ (1 : ℂ)) ({0, 1} : Finset ℤ)
  have hsum : ∑ k ∈ ({0, 1} : Finset ℤ), ‖(1 : ℂ)‖ ^ 2 = 2 := by norm_num
  rw [zero_add, hsum] at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- **Sharpness counterexample when frequency separation is dropped**:
for `s : Fin 2 → ℝ := 0` and `u : Fin 2 → ℂ` given by `u 0 = 1` and `u 1 = -1`,
`∑ k : Fin 2, ‖u k‖ ^ 2 = 2`, whereas for every `a τ : ℝ` the exponential sum vanishes identically
and its `L^2` integral over `[a, a + τ]` is `0`. -/
theorem ingham_counterexample_unseparated_finTwo (a τ : ℝ) :
    let s : Fin 2 → ℝ := fun _ ↦ 0
    let u : Fin 2 → ℂ := ![1, -1]
    (∑ k : Fin 2, ‖u k‖ ^ 2 = 2) ∧
      (∫ t in a..(a + τ),
        ‖∑ k : Fin 2, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k‖ ^ 2 = 0) := by
  dsimp only
  refine ⟨by rw [Fin.sum_univ_two]; norm_num, ?_⟩
  rw [show (fun t : ℝ ↦
      ‖∑ k : Fin 2, Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (t : ℂ)) • (![1, -1] k : ℂ)‖ ^ 2) =
      fun _ ↦ 0 by ext t; rw [Fin.sum_univ_two]; simp]
  simp

end Witnesses

end Fourier
