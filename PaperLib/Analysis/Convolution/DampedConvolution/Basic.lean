/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecificLimits.StolzCesaro

import PaperLib.Probability.StochasticApproximation.StepSize

/-!
# Exponentially Damped Geometric Convolutions and Polyak's Contractive Inequality

This module develops discrete exponentially damped geometric convolutions, Toeplitz regularity of
the associated geometric damping kernel (Sundhar Ram–Nedić–Veeravalli Lemma 3), and Polyak's
contractive recursive linear inequality (Polyak Lemma 3):

1. **Exponentially damped geometric convolutions and shifted variants** (`PaperLib.Filter.geomConv`,
   `PaperLib.Filter.geomConvShiftOne`, `PaperLib.Filter.geomConvShiftTwo`): basic recursive, linear,
   and nonnegativity APIs for `∑ l ∈ Finset.range (k + 1), τ ^ (k - l) • γ l` and its `1`- and
   `2`-step shifted forms.
2. **Sundhar Ram–Nedić–Veeravalli (2010) Lemma 3 (a) & (b)** (`PaperLib.Filter.geomKernel`,
   `PaperLib.Filter.isRegularMatrix_geomKernel`, `PaperLib.Filter.tendsto_geomConv_of_tendsto`,
   `PaperLib.Real.summable_geomConv_of_summable`): Toeplitz regularity of
   `(1 - τ) * τ ^ (n - 1 - l)` for `0 ≤ τ < 1`, vector-valued and scalar limit preservation
   (`γ k → l` implies `geomConv τ γ k → (1 - τ)⁻¹ • l`), shifted limit corollaries, and exact
   series summability and evaluation `∑' k, geomConv τ γ k = (1 - τ)⁻¹ * ∑' k, γ k` for
   nonnegative summable `γ`.
3. **Polyak (1987) Lemma 3** (`PaperLib.Real.tendsto_zero_of_contractive_ratio_le`,
   `PaperLib.Real.tendsto_zero_of_contractive_le_mul`): convergence `u k → 0` for nonnegative
   sequences satisfying `u (k + 1) ≤ q k * u k + ν k` with `0 ≤ q k ≤ 1` and
   `¬ Summable (fun k ↦ 1 - q k)`, both in ratio-guarded form (`∀ᶠ k, q k < 1` and
   `ν k / (1 - q k) → 0`) and in division-free multiplicative form (`ν k ≤ (1 - q k) * β k` with
   `β k → 0`), deduced from `ProbabilityTheory.tendsto_zero_of_contraction_perturbation`.
4. **Witnesses and sharpness counterexamples**: concrete convergent and summable geometric
   convolution witnesses (`τ = 1 / 2`), divergence at the critical boundary `τ = 1`, failure of
   Polyak's lemma when `Summable (fun k ↦ 1 - q k)`, and necessity of `∀ᶠ k in atTop, q k < 1`
   against Lean's totalized division `x / 0 = 0`.

## Main definitions

* `PaperLib.Filter.geomConv`, `PaperLib.Filter.geomConvShiftOne`,
  `PaperLib.Filter.geomConvShiftTwo`: discrete exponentially damped geometric convolution and its
  `1`- and `2`-step shifted versions.
* `PaperLib.Filter.geomKernel`: the geometric damping kernel `(1 - τ) * τ ^ (n - 1 - l)`.

## Main results

* `PaperLib.Filter.isRegularMatrix_geomKernel`, `PaperLib.Filter.tendsto_geomConv_of_tendsto`,
  `PaperLib.Filter.tendsto_geomConv_zero_of_tendsto_zero`,
  `PaperLib.Filter.tendsto_geomConvShiftOne_of_tendsto`,
  `PaperLib.Filter.tendsto_geomConvShiftTwo_of_tendsto`,
  `PaperLib.Real.tendsto_geomConv_of_tendsto`: Toeplitz regularity and limit preservation for
  geometric convolutions and shifts.
* `PaperLib.Real.summable_geomConv_of_summable`,
  `PaperLib.Real.summable_geomConvShiftOne_of_summable`,
  `PaperLib.Real.summable_geomConvShiftTwo_of_summable`: summability and exact series formula for
  nonnegative summable inputs.
* `PaperLib.Real.tendsto_zero_of_contractive_ratio_le`,
  `PaperLib.Real.tendsto_zero_of_contractive_le_mul`: ratio-guarded and division-free
  multiplicative forms of Polyak's contractive recursive inequality.
* `PaperLib.Filter.tendsto_geomConv_half_const_one`,
  `PaperLib.Real.summable_geomConv_half_inv_three_pow`,
  `PaperLib.Filter.exists_not_tendsto_geomConv_one`,
  `PaperLib.Real.exists_summable_contractive_not_tendsto_zero`,
  `PaperLib.Real.exists_contractive_div_zero_not_tendsto_zero`: active witnesses and sharpness
  counterexamples.

## References

* S. Sundhar Ram, A. Nedić, and V. V. Veeravalli, "Distributed Stochastic Subgradient Projection
  Algorithms for Convex Optimization", *J. Optim. Theory Appl.* **147** (2010), 516–545,
  doi:10.1007/s10957-010-9737-7, Lemma 3.
* A. Nedić, A. Olshevsky, A. Ozdaglar, and J. N. Tsitsiklis, "Distributed subgradient methods and
  quantization effects", *Proc. 47th IEEE CDC* (2008), 4177–4184,
  doi:10.1109/CDC.2008.4738860.
* B. T. Polyak, *Introduction to Optimization*, Optimization Software, Inc., New York, 1987,
  Ch. 2, Lemma 3.
-/

public section

open Filter Finset Topology

namespace PaperLib.Filter

/-! ### Exponentially damped geometric convolutions and shifted variants -/

section GeomConvMonoid

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The discrete exponentially damped geometric convolution
`∑ l ∈ Finset.range (k + 1), τ ^ (k - l) • γ l` of a sequence `γ : ℕ → E` with damping factor
`τ : ℝ`. -/
def geomConv (τ : ℝ) (γ : ℕ → E) (k : ℕ) : E :=
  ∑ l ∈ Finset.range (k + 1), τ ^ (k - l) • γ l

/-- Definitional formula for `PaperLib.Filter.geomConv`. -/
theorem geomConv_def (τ : ℝ) (γ : ℕ → E) (k : ℕ) :
    geomConv τ γ k = ∑ l ∈ Finset.range (k + 1), τ ^ (k - l) • γ l := by rfl

/-- At `k = 0`, `PaperLib.Filter.geomConv τ γ 0` equals `γ 0`. -/
@[simp, grind =] theorem geomConv_zero (τ : ℝ) (γ : ℕ → E) :
    geomConv τ γ 0 = γ 0 := by
  simp [geomConv]

/-- The geometric convolution of the zero sequence vanishes identically. -/
@[simp, grind =] theorem geomConv_zero_right (τ : ℝ) (k : ℕ) :
    geomConv τ (0 : ℕ → E) k = 0 := by
  simp [geomConv]

/-- At damping factor `τ = 0`, the geometric convolution selects `γ k`. -/
@[simp, grind =] theorem zero_geomConv (γ : ℕ → E) (k : ℕ) :
    geomConv 0 γ k = γ k := by
  rw [geomConv_def, Finset.sum_range_succ]
  have hzero : ∑ l ∈ Finset.range k, (0 : ℝ) ^ (k - l) • γ l = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      have hne : k - l ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hl)
      simp [zero_pow hne]
  simp [hzero]

/-- One-step recurrence `geomConv τ γ (k + 1) = τ • geomConv τ γ k + γ (k + 1)`. -/
theorem geomConv_succ (τ : ℝ) (γ : ℕ → E) (k : ℕ) :
    geomConv τ γ (k + 1) = τ • geomConv τ γ k + γ (k + 1) := by
  rw [geomConv_def, geomConv_def, Finset.sum_range_succ, Finset.smul_sum]
  simp only [Nat.sub_self, pow_zero, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hle : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [Nat.succ_sub hle, pow_succ', smul_smul]

/-- Additivity of `PaperLib.Filter.geomConv` in the input sequence. -/
theorem geomConv_add (τ : ℝ) (γ₁ γ₂ : ℕ → E) (k : ℕ) :
    geomConv τ (γ₁ + γ₂) k = geomConv τ γ₁ k + geomConv τ γ₂ k := by
  simp [geomConv, smul_add, Finset.sum_add_distrib]

/-- Real scalar homogeneity of `PaperLib.Filter.geomConv` in the input sequence. -/
theorem geomConv_smul (τ c : ℝ) (γ : ℕ → E) (k : ℕ) :
    geomConv τ (c • γ) k = c • geomConv τ γ k := by
  simp only [geomConv, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- One-step shifted exponentially damped geometric convolution
`∑ s ∈ Finset.Icc 1 k, τ ^ (k - s) • γ (s - 1)`. -/
def geomConvShiftOne (τ : ℝ) (γ : ℕ → E) (k : ℕ) : E :=
  ∑ s ∈ Finset.Icc 1 k, τ ^ (k - s) • γ (s - 1)

/-- Definitional formula for `PaperLib.Filter.geomConvShiftOne`. -/
theorem geomConvShiftOne_def (τ : ℝ) (γ : ℕ → E) (k : ℕ) :
    geomConvShiftOne τ γ k = ∑ s ∈ Finset.Icc 1 k, τ ^ (k - s) • γ (s - 1) := by rfl

/-- At `k = 0`, `PaperLib.Filter.geomConvShiftOne` vanishes. -/
@[simp, grind =] theorem geomConvShiftOne_zero (τ : ℝ) (γ : ℕ → E) :
    geomConvShiftOne τ γ 0 = 0 := by
  simp [geomConvShiftOne]

private lemma sum_Icc_shift_eq_geomConv (a : ℕ) (τ : ℝ) (γ : ℕ → E) (k : ℕ) :
    ∑ s ∈ Finset.Icc a (k + a), τ ^ (k + a - s) • γ (s - a) = geomConv τ γ k := by
  rw [geomConv_def]
  refine Finset.sum_bij (fun s _ ↦ s - a) ?_ ?_ ?_ ?_
  · intro s hs; rw [Finset.mem_Icc] at hs; exact Finset.mem_range.mpr (by omega)
  · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Icc] at hs₁ hs₂; omega
  · intro l hl; rw [Finset.mem_range] at hl
    exact ⟨l + a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro s hs; rw [Finset.mem_Icc] at hs; congr 2; omega

/-- At `k + 1`, `PaperLib.Filter.geomConvShiftOne τ γ (k + 1)` equals
`PaperLib.Filter.geomConv τ γ k`. -/
@[simp, grind =] theorem geomConvShiftOne_succ (τ : ℝ) (γ : ℕ → E) (k : ℕ) :
    geomConvShiftOne τ γ (k + 1) = geomConv τ γ k := by
  rw [geomConvShiftOne_def]
  exact sum_Icc_shift_eq_geomConv 1 τ γ k

/-- For `k ≥ 1`, `PaperLib.Filter.geomConvShiftOne τ γ k` equals
`PaperLib.Filter.geomConv τ γ (k - 1)`. -/
theorem geomConvShiftOne_of_one_le (τ : ℝ) (γ : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    geomConvShiftOne τ γ k = geomConv τ γ (k - 1) := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  simp

/-- One-step recurrence `geomConvShiftOne τ γ (k + 1) = τ • geomConvShiftOne τ γ k + γ k`. -/
theorem geomConvShiftOne_succ_rec (τ : ℝ) (γ : ℕ → E) (k : ℕ) :
    geomConvShiftOne τ γ (k + 1) = τ • geomConvShiftOne τ γ k + γ k := by
  cases k with
  | zero => simp
  | succ m => rw [geomConvShiftOne_succ, geomConvShiftOne_succ, geomConv_succ]

/-- Two-step shifted exponentially damped geometric convolution
`∑ s ∈ Finset.Icc 2 k, τ ^ (k - s) • γ (s - 2)`. -/
def geomConvShiftTwo (τ : ℝ) (γ : ℕ → E) (k : ℕ) : E :=
  ∑ s ∈ Finset.Icc 2 k, τ ^ (k - s) • γ (s - 2)

/-- Definitional formula for `PaperLib.Filter.geomConvShiftTwo`. -/
theorem geomConvShiftTwo_def (τ : ℝ) (γ : ℕ → E) (k : ℕ) :
    geomConvShiftTwo τ γ k = ∑ s ∈ Finset.Icc 2 k, τ ^ (k - s) • γ (s - 2) := by rfl

/-- At `k = 0`, `PaperLib.Filter.geomConvShiftTwo` vanishes. -/
@[simp, grind =] theorem geomConvShiftTwo_zero (τ : ℝ) (γ : ℕ → E) :
    geomConvShiftTwo τ γ 0 = 0 := by
  simp [geomConvShiftTwo]

/-- At `k = 1`, `PaperLib.Filter.geomConvShiftTwo` vanishes. -/
theorem geomConvShiftTwo_one (τ : ℝ) (γ : ℕ → E) :
    geomConvShiftTwo τ γ 1 = 0 := by
  simp [geomConvShiftTwo]

/-- For `k ≤ 1`, `PaperLib.Filter.geomConvShiftTwo τ γ k` vanishes. -/
theorem geomConvShiftTwo_of_le_one (τ : ℝ) (γ : ℕ → E) {k : ℕ} (hk : k ≤ 1) :
    geomConvShiftTwo τ γ k = 0 := by
  rw [geomConvShiftTwo_def, Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]

/-- At `k + 2`, `PaperLib.Filter.geomConvShiftTwo τ γ (k + 2)` equals
`PaperLib.Filter.geomConv τ γ k`. -/
theorem geomConvShiftTwo_add_two (τ : ℝ) (γ : ℕ → E) (k : ℕ) :
    geomConvShiftTwo τ γ (k + 2) = geomConv τ γ k := by
  rw [geomConvShiftTwo_def]
  exact sum_Icc_shift_eq_geomConv 2 τ γ k

/-- For `k ≥ 2`, `PaperLib.Filter.geomConvShiftTwo τ γ k` equals
`PaperLib.Filter.geomConv τ γ (k - 2)`. -/
theorem geomConvShiftTwo_of_two_le (τ : ℝ) (γ : ℕ → E) {k : ℕ} (hk : 2 ≤ k) :
    geomConvShiftTwo τ γ k = geomConv τ γ (k - 2) := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  simpa using geomConvShiftTwo_add_two τ γ m

/-- For all `k : ℕ`,
`PaperLib.Filter.geomConvShiftTwo τ γ k = PaperLib.Filter.geomConvShiftOne τ γ (k - 1)`. -/
theorem geomConvShiftTwo_eq_geomConvShiftOne_sub (τ : ℝ) (γ : ℕ → E) (k : ℕ) :
    geomConvShiftTwo τ γ k = geomConvShiftOne τ γ (k - 1) := by
  rcases k with _ | _ | k
  · simp
  · simp [geomConvShiftTwo_one]
  · simpa [Nat.add_sub_cancel] using geomConvShiftTwo_add_two τ γ k

/-- At `k + 1`, `PaperLib.Filter.geomConvShiftTwo τ γ (k + 1)` equals
`PaperLib.Filter.geomConvShiftOne τ γ k`. -/
@[simp, grind =] theorem geomConvShiftTwo_succ (τ : ℝ) (γ : ℕ → E) (k : ℕ) :
    geomConvShiftTwo τ γ (k + 1) = geomConvShiftOne τ γ k := by
  simpa [Nat.add_sub_cancel] using geomConvShiftTwo_eq_geomConvShiftOne_sub τ γ (k + 1)

end GeomConvMonoid

section GeomConvGroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Subtraction compatibility of `PaperLib.Filter.geomConv` in a real module with negation. -/
theorem geomConv_sub (τ : ℝ) (γ₁ γ₂ : ℕ → E) (k : ℕ) :
    geomConv τ (γ₁ - γ₂) k = geomConv τ γ₁ k - geomConv τ γ₂ k := by
  simp [geomConv, smul_sub, Finset.sum_sub_distrib]

end GeomConvGroup

section GeomConvOrder

variable {E : Type*} [AddCommMonoid E] [PartialOrder E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- Nonnegativity of `PaperLib.Filter.geomConv τ γ k` for `0 ≤ τ` and pointwise nonnegative `γ`. -/
theorem geomConv_nonneg {τ : ℝ} {γ : ℕ → E} (hτ : 0 ≤ τ) (hγ : ∀ l, 0 ≤ γ l) (k : ℕ) :
    0 ≤ geomConv τ γ k :=
  Finset.sum_nonneg fun l _ ↦ smul_nonneg (pow_nonneg hτ _) (hγ l)

end GeomConvOrder

/-! ### Sundhar Ram–Nedić–Veeravalli (2010) Lemma 3: Toeplitz regularity and limits -/

/-- The normalized geometric damping Toeplitz kernel `W n l = (1 - τ) * τ ^ (n - 1 - l)`. -/
def geomKernel (τ : ℝ) (n l : ℕ) : ℝ :=
  (1 - τ) * τ ^ (n - 1 - l)

/-- Definitional formula for `PaperLib.Filter.geomKernel`. -/
theorem geomKernel_def (τ : ℝ) (n l : ℕ) :
    geomKernel τ n l = (1 - τ) * τ ^ (n - 1 - l) := by rfl

/-- At `n = 0`, `PaperLib.Filter.geomKernel τ 0 l` evaluates to `1 - τ`. -/
@[simp, grind =] theorem geomKernel_zero (τ : ℝ) (l : ℕ) :
    geomKernel τ 0 l = 1 - τ := by
  simp [geomKernel]

/-- Evaluation of `PaperLib.Filter.geomKernel` at `n + 1`. -/
theorem geomKernel_succ (τ : ℝ) (n l : ℕ) :
    geomKernel τ (n + 1) l = (1 - τ) * τ ^ (n - l) := by rfl

/-- Identification of `Filter.toeplitzTransform (PaperLib.Filter.geomKernel τ) γ (k + 1)` with
`(1 - τ) • Filter.geomConv τ γ k`. -/
theorem toeplitzTransform_geomKernel {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (τ : ℝ) (γ : ℕ → E) (k : ℕ) :
    toeplitzTransform (geomKernel τ) γ (k + 1) = (1 - τ) • geomConv τ γ k := by
  rw [toeplitzTransform_def, geomConv_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [geomKernel_succ, mul_smul]

private lemma sum_range_geomKernel_succ (τ : ℝ) (m : ℕ) :
    ∑ l ∈ Finset.range (m + 1), geomKernel τ (m + 1) l = 1 - τ ^ (m + 1) := by
  calc
    ∑ l ∈ Finset.range (m + 1), geomKernel τ (m + 1) l
      = ∑ l ∈ Finset.range (m + 1), (1 - τ) * τ ^ (m - l) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [geomKernel_succ]
    _ = ∑ l ∈ Finset.range (m + 1), (1 - τ) * τ ^ ((m + 1) - 1 - l) := by
          simp only [Nat.add_sub_cancel]
    _ = ∑ j ∈ Finset.range (m + 1), (1 - τ) * τ ^ j :=
          Finset.sum_range_reflect (fun j ↦ (1 - τ) * τ ^ j) (m + 1)
    _ = ∑ j ∈ Finset.range (m + 1), (τ ^ j - τ ^ (j + 1)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_succ']
          ring
    _ = τ ^ 0 - τ ^ (m + 1) := Finset.sum_range_sub' (fun j ↦ τ ^ j) (m + 1)
    _ = 1 - τ ^ (m + 1) := by rw [pow_zero]

/-- For `0 ≤ τ` and `τ < 1`, the geometric damping kernel `PaperLib.Filter.geomKernel τ` is Toeplitz
regular. -/
theorem isRegularMatrix_geomKernel {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    IsRegularMatrix (geomKernel τ) := by
  have hpow0 : Tendsto (fun n : ℕ ↦ τ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hτ0 hτ1
  refine ⟨⟨1, fun n ↦ ?_⟩, fun l ↦ ?_, ?_⟩
  · cases n with
    | zero => simp
    | succ m =>
      have hterm : ∀ l ∈ Finset.range (m + 1), |geomKernel τ (m + 1) l| = geomKernel τ (m + 1) l :=
        fun l _ ↦ abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hτ1.le) (pow_nonneg hτ0 _))
      rw [Finset.sum_congr rfl hterm, sum_range_geomKernel_succ]
      linarith [pow_nonneg hτ0 (m + 1)]
  · have hshift : Tendsto (fun n : ℕ ↦ τ ^ (n - 1 - l)) atTop (𝓝 0) :=
      hpow0.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + (l + 1), fun n hn ↦ by omega⟩)
    simpa only [mul_zero] using (hshift.const_mul (1 - τ)).congr fun n ↦ (geomKernel_def τ n l).symm
  · have hlim : Tendsto (fun n : ℕ ↦ 1 - τ ^ n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hpow0
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (sum_range_geomKernel_succ τ m).symm

section GeomConvLimits

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Sundhar Ram–Nedić–Veeravalli (2010) Lemma 3(a), vector-valued form.** If `0 ≤ τ < 1` and
`γ k → l` in a real seminormed space `E`, then `PaperLib.Filter.geomConv τ γ k → (1 - τ)⁻¹ • l` as
`k → ∞`. -/
theorem tendsto_geomConv_of_tendsto {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {γ : ℕ → E} {l : E} (hγ : Tendsto γ atTop (𝓝 l)) :
    Tendsto (geomConv τ γ) atTop (𝓝 ((1 - τ)⁻¹ • l)) := by
  have : IsRegularMatrix (geomKernel τ) := isRegularMatrix_geomKernel hτ0 hτ1
  have htoep : Tendsto (toeplitzTransform (geomKernel τ) γ) atTop (𝓝 l) :=
    IsRegularMatrix.tendsto_toeplitzTransform hγ
  have hshift : Tendsto (fun k ↦ toeplitzTransform (geomKernel τ) γ (k + 1)) atTop (𝓝 l) :=
    htoep.comp (tendsto_add_atTop_nat 1)
  have hne : 1 - τ ≠ 0 := sub_ne_zero.mpr hτ1.ne'
  exact (hshift.const_smul (1 - τ)⁻¹).congr fun k ↦ by
    rw [toeplitzTransform_geomKernel, inv_smul_smul₀ hne]

/-- Null-limit specialization of `PaperLib.Filter.tendsto_geomConv_of_tendsto`: if `0 ≤ τ < 1` and
`γ k → 0`, then `PaperLib.Filter.geomConv τ γ k → 0`. -/
theorem tendsto_geomConv_zero_of_tendsto_zero {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {γ : ℕ → E} (hγ : Tendsto γ atTop (𝓝 0)) :
    Tendsto (geomConv τ γ) atTop (𝓝 0) := by
  simpa only [smul_zero] using tendsto_geomConv_of_tendsto hτ0 hτ1 hγ

/-- Shifted limit preservation for `PaperLib.Filter.geomConvShiftOne`: if `0 ≤ τ < 1` and `γ k → l`,
then `PaperLib.Filter.geomConvShiftOne τ γ k → (1 - τ)⁻¹ • l`. -/
theorem tendsto_geomConvShiftOne_of_tendsto {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {γ : ℕ → E} {l : E} (hγ : Tendsto γ atTop (𝓝 l)) :
    Tendsto (geomConvShiftOne τ γ) atTop (𝓝 ((1 - τ)⁻¹ • l)) :=
  (tendsto_add_atTop_iff_nat 1).mp <|
    (tendsto_geomConv_of_tendsto hτ0 hτ1 hγ).congr fun k ↦ (geomConvShiftOne_succ τ γ k).symm

/-- Null-limit specialization for `PaperLib.Filter.geomConvShiftOne`. -/
theorem tendsto_geomConvShiftOne_zero_of_tendsto_zero {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {γ : ℕ → E} (hγ : Tendsto γ atTop (𝓝 0)) :
    Tendsto (geomConvShiftOne τ γ) atTop (𝓝 0) := by
  simpa only [smul_zero] using tendsto_geomConvShiftOne_of_tendsto hτ0 hτ1 hγ

/-- Shifted limit preservation for `PaperLib.Filter.geomConvShiftTwo`: if `0 ≤ τ < 1` and `γ k → l`,
then `PaperLib.Filter.geomConvShiftTwo τ γ k → (1 - τ)⁻¹ • l`. -/
theorem tendsto_geomConvShiftTwo_of_tendsto {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {γ : ℕ → E} {l : E} (hγ : Tendsto γ atTop (𝓝 l)) :
    Tendsto (geomConvShiftTwo τ γ) atTop (𝓝 ((1 - τ)⁻¹ • l)) :=
  (tendsto_add_atTop_iff_nat 2).mp <|
    (tendsto_geomConv_of_tendsto hτ0 hτ1 hγ).congr fun k ↦ (geomConvShiftTwo_add_two τ γ k).symm

/-- Null-limit specialization for `PaperLib.Filter.geomConvShiftTwo`. -/
theorem tendsto_geomConvShiftTwo_zero_of_tendsto_zero {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {γ : ℕ → E} (hγ : Tendsto γ atTop (𝓝 0)) :
    Tendsto (geomConvShiftTwo τ γ) atTop (𝓝 0) := by
  simpa only [smul_zero] using tendsto_geomConvShiftTwo_of_tendsto hτ0 hτ1 hγ

end GeomConvLimits

end PaperLib.Filter

namespace PaperLib.Real

/-! ### Scalar convolution limits and summability (Sundhar Ram–Nedić–Veeravalli Lemma 3(b)) -/

/-- Scalar specialization of `PaperLib.Filter.tendsto_geomConv_of_tendsto`: if `0 ≤ τ < 1` and
`γ k → l` in `ℝ`, then `PaperLib.Filter.geomConv τ γ k → l / (1 - τ)`. -/
theorem tendsto_geomConv_of_tendsto {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {γ : ℕ → ℝ} {l : ℝ} (hγ : Tendsto γ atTop (𝓝 l)) :
    Tendsto (Filter.geomConv τ γ) atTop (𝓝 (l / (1 - τ))) := by
  simpa only [smul_eq_mul, inv_mul_eq_div] using Filter.tendsto_geomConv_of_tendsto hτ0 hτ1 hγ

/-- Scalar null-limit specialization of `PaperLib.Real.tendsto_geomConv_of_tendsto`. -/
theorem tendsto_geomConv_zero_of_tendsto_zero {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {γ : ℕ → ℝ} (hγ : Tendsto γ atTop (𝓝 0)) :
    Tendsto (Filter.geomConv τ γ) atTop (𝓝 0) :=
  Filter.tendsto_geomConv_zero_of_tendsto_zero hτ0 hτ1 hγ

/-- Scalar limit preservation for `PaperLib.Filter.geomConvShiftOne`. -/
theorem tendsto_geomConvShiftOne_of_tendsto {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {γ : ℕ → ℝ} {l : ℝ} (hγ : Tendsto γ atTop (𝓝 l)) :
    Tendsto (Filter.geomConvShiftOne τ γ) atTop (𝓝 (l / (1 - τ))) := by
  simpa only [smul_eq_mul, inv_mul_eq_div] using
    Filter.tendsto_geomConvShiftOne_of_tendsto hτ0 hτ1 hγ

/-- Scalar limit preservation for `PaperLib.Filter.geomConvShiftTwo`. -/
theorem tendsto_geomConvShiftTwo_of_tendsto {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {γ : ℕ → ℝ} {l : ℝ} (hγ : Tendsto γ atTop (𝓝 l)) :
    Tendsto (Filter.geomConvShiftTwo τ γ) atTop (𝓝 (l / (1 - τ))) := by
  simpa only [smul_eq_mul, inv_mul_eq_div] using
    Filter.tendsto_geomConvShiftTwo_of_tendsto hτ0 hτ1 hγ

private lemma sum_range_geomConv_eq (τ : ℝ) (γ : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, Filter.geomConv τ γ k =
      ∑ l ∈ Finset.range N, γ l * ∑ j ∈ Finset.range (N - l), τ ^ j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Nat.add_sub_cancel_left,
      Finset.sum_range_one, pow_zero, mul_one]
    have hsplit :
        ∑ l ∈ Finset.range N, γ l * ∑ j ∈ Finset.range (N + 1 - l), τ ^ j =
          ∑ l ∈ Finset.range N, γ l * ∑ j ∈ Finset.range (N - l), τ ^ j +
            ∑ l ∈ Finset.range N, τ ^ (N - l) * γ l := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlN : l < N := Finset.mem_range.mp hl
      have hsub : N + 1 - l = (N - l) + 1 := by omega
      rw [hsub, Finset.sum_range_succ, mul_add]
      ring
    rw [hsplit, Filter.geomConv_def, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, smul_eq_mul, one_mul]
    ring

/-- **Sundhar Ram–Nedić–Veeravalli (2010) Lemma 3(b).** If `0 ≤ τ < 1`, `γ : ℕ → ℝ` is
pointwise nonnegative, and `Summable γ`, then `PaperLib.Filter.geomConv τ γ` is summable and
`∑' k, Filter.geomConv τ γ k = (1 - τ)⁻¹ * ∑' k, γ k`. -/
theorem summable_geomConv_of_summable {τ : ℝ} {γ : ℕ → ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hγ : ∀ k, 0 ≤ γ k) (hsum : Summable γ) :
    Summable (Filter.geomConv τ γ) ∧
      ∑' k, Filter.geomConv τ γ k = (1 - τ)⁻¹ * ∑' k, γ k := by
  have hgeom_sum : HasSum (fun j : ℕ ↦ τ ^ j) (1 - τ)⁻¹ := hasSum_geometric_of_lt_one hτ0 hτ1
  have hgeom_le : ∀ m : ℕ, ∑ j ∈ Finset.range m, τ ^ j ≤ (1 - τ)⁻¹ := fun m ↦
    sum_le_hasSum (Finset.range m) (fun j _ ↦ pow_nonneg hτ0 j) hgeom_sum
  have hconv_nn : ∀ k, 0 ≤ Filter.geomConv τ γ k := Filter.geomConv_nonneg hτ0 hγ
  have hpartial_le : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, Filter.geomConv τ γ k ≤ (1 - τ)⁻¹ * ∑' k, γ k := by
    intro N
    rw [sum_range_geomConv_eq]
    calc
      ∑ l ∈ Finset.range N, γ l * ∑ j ∈ Finset.range (N - l), τ ^ j
        ≤ ∑ l ∈ Finset.range N, γ l * (1 - τ)⁻¹ :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hgeom_le (N - l)) (hγ l)
      _ = (1 - τ)⁻¹ * ∑ l ∈ Finset.range N, γ l := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ (1 - τ)⁻¹ * ∑' k, γ k :=
            mul_le_mul_of_nonneg_left (hsum.sum_le_tsum (Finset.range N) fun k _ ↦ hγ k)
              (inv_nonneg.mpr (sub_nonneg.mpr hτ1.le))
  have hs : Summable (Filter.geomConv τ γ) := summable_of_sum_range_le hconv_nn hpartial_le
  refine ⟨hs, le_antisymm ?_ ?_⟩
  · exact le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall hpartial_le)
  · have hM_le : ∀ M : ℕ,
        (1 - τ)⁻¹ * ∑ l ∈ Finset.range M, γ l ≤ ∑' k, Filter.geomConv τ γ k := by
      intro M
      have hterm_lim : ∀ l ∈ Finset.range M,
          Tendsto (fun N : ℕ ↦ γ l * ∑ j ∈ Finset.range (N - l), τ ^ j) atTop
            (𝓝 (γ l * (1 - τ)⁻¹)) := fun l _ ↦ by
        have hsub : Tendsto (fun N : ℕ ↦ N - l) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b ↦ ⟨b + l, fun N hN ↦ by omega⟩
        exact (hgeom_sum.tendsto_sum_nat.comp hsub).const_mul (γ l)
      have hlhs :
          Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.range M, γ l * ∑ j ∈ Finset.range (N - l), τ ^ j)
            atTop (𝓝 ((1 - τ)⁻¹ * ∑ l ∈ Finset.range M, γ l)) := by
        simpa only [← Finset.sum_mul, mul_comm] using tendsto_finsetSum (Finset.range M) hterm_lim
      refine le_of_tendsto_of_tendsto' hlhs hs.hasSum.tendsto_sum_nat fun N ↦ ?_
      rcases le_or_gt M N with hMN | hNM
      · rw [sum_range_geomConv_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun l _ _ ↦
          mul_nonneg (hγ l) (Finset.sum_nonneg fun j _ ↦ pow_nonneg hτ0 j)
      · have h0 : ∑ l ∈ Finset.range M, γ l * ∑ j ∈ Finset.range (N - l), τ ^ j =
            ∑ l ∈ Finset.range N, γ l * ∑ j ∈ Finset.range (N - l), τ ^ j := by
          symm
          refine Finset.sum_subset (Finset.range_mono hNM.le) fun l hl hln ↦ ?_
          have hlN : N ≤ l := Nat.le_of_not_lt (Finset.mem_range.not.mp hln)
          simp [Nat.sub_eq_zero_of_le hlN]
        rw [h0, ← sum_range_geomConv_eq]
    have hm_lim : Tendsto (fun M : ℕ ↦ (1 - τ)⁻¹ * ∑ l ∈ Finset.range M, γ l) atTop
        (𝓝 ((1 - τ)⁻¹ * ∑' k, γ k)) :=
      hsum.hasSum.tendsto_sum_nat.const_mul (1 - τ)⁻¹
    exact le_of_tendsto hm_lim (Eventually.of_forall hM_le)

/-- Summability and series identity for `PaperLib.Filter.geomConvShiftOne`. -/
theorem summable_geomConvShiftOne_of_summable {τ : ℝ} {γ : ℕ → ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hγ : ∀ k, 0 ≤ γ k) (hsum : Summable γ) :
    Summable (Filter.geomConvShiftOne τ γ) ∧
      ∑' k, Filter.geomConvShiftOne τ γ k = (1 - τ)⁻¹ * ∑' k, γ k := by
  obtain ⟨hs, htsum⟩ := summable_geomConv_of_summable hτ0 hτ1 hγ hsum
  have hs_shift : Summable (fun k ↦ Filter.geomConvShiftOne τ γ (k + 1)) := by
    simpa only [Filter.geomConvShiftOne_succ] using hs
  have hs1 : Summable (Filter.geomConvShiftOne τ γ) := (summable_nat_add_iff 1).mp hs_shift
  refine ⟨hs1, ?_⟩
  rw [hs1.tsum_eq_zero_add, Filter.geomConvShiftOne_zero, zero_add]
  simpa only [Filter.geomConvShiftOne_succ] using htsum

/-- Summability and series identity for `PaperLib.Filter.geomConvShiftTwo`. -/
theorem summable_geomConvShiftTwo_of_summable {τ : ℝ} {γ : ℕ → ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hγ : ∀ k, 0 ≤ γ k) (hsum : Summable γ) :
    Summable (Filter.geomConvShiftTwo τ γ) ∧
      ∑' k, Filter.geomConvShiftTwo τ γ k = (1 - τ)⁻¹ * ∑' k, γ k := by
  obtain ⟨hs, htsum⟩ := summable_geomConv_of_summable hτ0 hτ1 hγ hsum
  have hs_shift : Summable (fun k ↦ Filter.geomConvShiftTwo τ γ (k + 2)) := by
    simpa only [Filter.geomConvShiftTwo_add_two] using hs
  have hs2 : Summable (Filter.geomConvShiftTwo τ γ) := (summable_nat_add_iff 2).mp hs_shift
  refine ⟨hs2, ?_⟩
  rw [hs2.tsum_eq_zero_add, Filter.geomConvShiftTwo_zero, zero_add]
  have hs2' : Summable (fun k ↦ Filter.geomConvShiftTwo τ γ (k + 1)) :=
    (summable_nat_add_iff 1).mpr hs2
  rw [hs2'.tsum_eq_zero_add, Filter.geomConvShiftTwo_one, zero_add]
  simpa only [Filter.geomConvShiftTwo_add_two] using htsum

/-! ### Polyak (1987) Lemma 3: Contractive recursive linear inequalities -/

/-- **Polyak (1987) Lemma 3 (ratio-guarded form).** Let `u q ν : ℕ → ℝ` be nonnegative sequences
with `0 ≤ q k ≤ 1` and `u (k + 1) ≤ q k * u k + ν k` for all `k : ℕ`. If
`¬ Summable (fun k ↦ 1 - q k)`, `q k < 1` eventually as `k → ∞`, and
`ν k / (1 - q k) → 0`, then `u k → 0` as `k → ∞`. -/
theorem tendsto_zero_of_contractive_ratio_le {u q ν : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1) (hν : ∀ k, 0 ≤ ν k)
    (hrec : ∀ k, u (k + 1) ≤ q k * u k + ν k)
    (hq_ns : ¬ Summable (fun k ↦ 1 - q k))
    (hq_lt : ∀ᶠ k in atTop, q k < 1)
    (hdiv : Tendsto (fun k ↦ ν k / (1 - q k)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  let α : ℕ → ℝ := fun k ↦ 1 - q k
  let β : ℕ → ℝ := fun k ↦ ν k / (1 - q k)
  let γ : ℕ → ℝ := fun k ↦ if q k < 1 then 0 else ν k
  have hα : ∀ k, 0 ≤ α k := fun k ↦ sub_nonneg.mpr (hq k).2
  have hγ : ∀ k, 0 ≤ γ k := fun k ↦ by
    dsimp [γ]
    split_ifs
    · exact le_rfl
    · exact hν k
  have hα_le : ∀ᶠ k in atTop, α k ≤ 1 := Eventually.of_forall fun k ↦ by
    dsimp [α]
    linarith [(hq k).1]
  have hγ_sum : Summable γ := by
    refine summable_zero.congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hq_lt] with k hk
    simp [γ, hk]
  have hrec' : ∀ᶠ k in atTop, u (k + 1) ≤ (1 - α k) * u k + α k * β k + γ k := by
    refine Eventually.of_forall fun k ↦ ?_
    dsimp [α, β, γ]
    by_cases hk : q k < 1
    · have hne : 1 - q k ≠ 0 := sub_ne_zero.mpr hk.ne'
      simp only [hk, ↓reduceIte]
      rw [mul_div_cancel₀ _ hne]
      linarith [hrec k]
    · have hq1 : q k = 1 := le_antisymm (hq k).2 (not_lt.mp hk)
      simp only [hk, ↓reduceIte]
      have hrec_k := hrec k
      rw [hq1] at hrec_k ⊢
      linarith
  exact ProbabilityTheory.tendsto_zero_of_contraction_perturbation
    hu hα hγ hq_ns hα_le hdiv hγ_sum hrec'

/-- **Polyak (1987) Lemma 3 (division-free multiplicative form).** Let `u q ν β : ℕ → ℝ` satisfy
`0 ≤ u k`, `0 ≤ q k ≤ 1`, `u (k + 1) ≤ q k * u k + ν k`, and `ν k ≤ (1 - q k) * β k` for all
`k : ℕ`. If `¬ Summable (fun k ↦ 1 - q k)` and `β k → 0`, then `u k → 0` as `k → ∞`. -/
theorem tendsto_zero_of_contractive_le_mul {u q ν β : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1)
    (hrec : ∀ k, u (k + 1) ≤ q k * u k + ν k)
    (hq_ns : ¬ Summable (fun k ↦ 1 - q k))
    (hν_le : ∀ k, ν k ≤ (1 - q k) * β k)
    (hβ : Tendsto β atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  refine ProbabilityTheory.tendsto_zero_of_contraction_perturbation
    (α := fun k ↦ 1 - q k) (β := β) (γ := fun _ ↦ 0)
    hu (fun k ↦ sub_nonneg.mpr (hq k).2) (fun _ ↦ le_rfl)
    hq_ns (Eventually.of_forall fun k ↦ by linarith [(hq k).1]) hβ summable_zero ?_
  refine Eventually.of_forall fun k ↦ ?_
  linarith [hrec k, hν_le k]

end PaperLib.Real

/-! ### Active witnesses and hypothesis-sharpness counterexamples -/

namespace PaperLib.Filter

/-- Exact closed form `geomConv (1 / 2) (fun _ ↦ 1) k = 2 - (2⁻¹ : ℝ) ^ k`. -/
theorem geomConv_half_const_one_eq (k : ℕ) :
    geomConv (1 / 2 : ℝ) (fun _ : ℕ ↦ (1 : ℝ)) k = 2 - (2⁻¹ : ℝ) ^ k := by
  induction k with
  | zero => simp only [geomConv_zero, pow_zero]; norm_num
  | succ k ih =>
    rw [geomConv_succ, smul_eq_mul, ih, pow_succ']
    ring

/-- Concrete convergent geometric convolution witness: at `τ = 1 / 2` and `γ ≡ 1`,
`PaperLib.Filter.geomConv (1 / 2) (fun _ ↦ 1)` converges to `2`. -/
theorem tendsto_geomConv_half_const_one :
    Tendsto (geomConv (1 / 2 : ℝ) (fun _ : ℕ ↦ (1 : ℝ))) atTop (𝓝 2) := by
  have h := Real.tendsto_geomConv_of_tendsto (τ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (l := (1 : ℝ)) tendsto_const_nhds
  rw [show (1 : ℝ) / (1 - 1 / 2 : ℝ) = 2 by norm_num] at h
  exact h

/-- Sharpness counterexample at the boundary `τ = 1`:
`PaperLib.Filter.geomConv 1 (fun _ ↦ 1) k = k + 1` diverges to `+∞` and fails to converge to any
real limit. -/
theorem exists_not_tendsto_geomConv_one :
    (∀ k : ℕ, geomConv (1 : ℝ) (fun _ : ℕ ↦ (1 : ℝ)) k = (k : ℝ) + 1) ∧
      ¬ ∃ l : ℝ, Tendsto (geomConv (1 : ℝ) (fun _ : ℕ ↦ (1 : ℝ))) atTop (𝓝 l) := by
  have heq : ∀ k : ℕ, geomConv (1 : ℝ) (fun _ : ℕ ↦ (1 : ℝ)) k = (k : ℝ) + 1 := fun k ↦ by
    simp [geomConv_def]
  refine ⟨heq, fun ⟨l, hl⟩ ↦ ?_⟩
  have hnat : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact not_tendsto_nhds_of_tendsto_atTop hnat l (hl.congr heq)

end PaperLib.Filter

namespace PaperLib.Real

/-- Active summable witness for `PaperLib.Real.summable_geomConv_of_summable`: for `τ = 1 / 2`
and `γ k = (3⁻¹ : ℝ) ^ k`, `PaperLib.Filter.geomConv (1 / 2) γ` is summable with total sum
`3`. -/
theorem summable_geomConv_half_inv_three_pow :
    Summable (Filter.geomConv (1 / 2 : ℝ) (fun k : ℕ ↦ (3⁻¹ : ℝ) ^ k)) ∧
      ∑' k, Filter.geomConv (1 / 2 : ℝ) (fun k : ℕ ↦ (3⁻¹ : ℝ) ^ k) k = 3 := by
  have hsum : Summable (fun k : ℕ ↦ (3⁻¹ : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨hs, htsum⟩ := summable_geomConv_of_summable (τ := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num) (fun k ↦ pow_nonneg (by norm_num) k) hsum
  refine ⟨hs, ?_⟩
  rw [htsum, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma one_sub_sum_le_prod_one_sub {s : Finset ℕ} {a : ℕ → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hax : 0 ≤ a x ∧ a x ≤ 1 := ha x (Finset.mem_insert_self x s)
    have ih' : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) :=
      ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi ↦ (ha i (Finset.mem_insert_of_mem hi)).1
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hax.2)
    nlinarith [mul_nonneg hax.1 hsum_nn]

/-- Sharpness counterexample showing necessity of `¬ Summable (fun k ↦ 1 - q k)` in Polyak's
contractive inequality: with `q k = 1 - (2⁻¹ : ℝ) ^ (k + 1)` and `ν ≡ 0`, all other hypotheses
hold and `1 ≤ u k` for all `k`, so `u k ↛ 0`. -/
theorem exists_summable_contractive_not_tendsto_zero :
    ∃ u q ν : ℕ → ℝ,
      (∀ k, 0 ≤ u k) ∧ (∀ k, 0 ≤ q k ∧ q k ≤ 1) ∧ (∀ k, 0 ≤ ν k) ∧
      (∀ k, u (k + 1) ≤ q k * u k + ν k) ∧ Summable (fun k ↦ 1 - q k) ∧
      (∀ k, q k < 1) ∧ Tendsto (fun k ↦ ν k / (1 - q k)) atTop (𝓝 0) ∧
      (∀ k, 1 ≤ u k) ∧ ¬ Tendsto u atTop (𝓝 0) := by
  let q : ℕ → ℝ := fun k ↦ 1 - (2⁻¹ : ℝ) ^ (k + 1)
  let ν : ℕ → ℝ := fun _ ↦ 0
  let u : ℕ → ℝ := fun k ↦ 4 * ∏ j ∈ Finset.range k, q j
  have hpow_le : ∀ k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) ≤ 1 / 2 := fun k ↦ by
    have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) ≤ 1)
      (Nat.le_add_left 1 k)
    simpa only [pow_one, one_div] using h
  have hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1 := fun k ↦ by
    dsimp [q]
    have hp0 : 0 ≤ (2⁻¹ : ℝ) ^ (k + 1) := pow_nonneg (by norm_num) _
    exact ⟨by linarith [hpow_le k], by linarith⟩
  have hq_lt : ∀ k, q k < 1 := fun k ↦ by
    dsimp [q]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (k + 1)]
  have hu_ge : ∀ k, 1 ≤ u k := fun k ↦ by
    cases k with
    | zero => simp [u]
    | succ m =>
      have hprod_split : ∏ j ∈ Finset.range (m + 1), q j =
          q 0 * ∏ j ∈ Finset.range m, (1 - (2⁻¹ : ℝ) ^ (j + 2)) := by
        rw [Finset.prod_range_succ']
        simp only [q, mul_comm, Nat.add_assoc]
      have hweier : 1 - ∑ j ∈ Finset.range m, (2⁻¹ : ℝ) ^ (j + 2) ≤
          ∏ j ∈ Finset.range m, (1 - (2⁻¹ : ℝ) ^ (j + 2)) :=
        one_sub_sum_le_prod_one_sub fun j _ ↦ by
          have hp0 : 0 ≤ (2⁻¹ : ℝ) ^ (j + 2) := pow_nonneg (by norm_num) _
          have hp1 : (2⁻¹ : ℝ) ^ (j + 2) ≤ 1 := by
            have := hpow_le (j + 1)
            linarith
          exact ⟨hp0, hp1⟩
      have hsum_le : ∑ j ∈ Finset.range m, (2⁻¹ : ℝ) ^ (j + 2) ≤ 1 / 2 := by
        have hgeom_sum : HasSum (fun j : ℕ ↦ (2⁻¹ : ℝ) ^ j) 2 := by
          simpa [show (1 - (2⁻¹ : ℝ))⁻¹ = 2 by norm_num] using
            hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)
        have hsum_shift : ∑ j ∈ Finset.range m, (2⁻¹ : ℝ) ^ (j + 2) =
            (1 / 4 : ℝ) * ∑ j ∈ Finset.range m, (2⁻¹ : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_add]
          ring
        have hle2 : ∑ j ∈ Finset.range m, (2⁻¹ : ℝ) ^ j ≤ 2 :=
          sum_le_hasSum (Finset.range m) (fun j _ ↦ pow_nonneg (by norm_num) j) hgeom_sum
        linarith
      have hq0 : q 0 = 1 / 2 := by norm_num [q]
      dsimp [u]
      rw [hprod_split, hq0]
      linarith
  refine ⟨u, q, ν, fun k ↦ by linarith [hu_ge k], hq, fun _ ↦ le_rfl, fun k ↦ ?_, ?_,
    hq_lt, ?_, hu_ge, ?_⟩
  · dsimp [u, ν]
    rw [Finset.prod_range_succ]
    linarith
  · have heq : (fun k ↦ 1 - q k) = fun k ↦ (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ k := by
      ext k
      dsimp [q]
      rw [pow_succ']
      ring
    rw [heq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  · simp [ν]
  · intro hu0
    have hge := ge_of_tendsto hu0 (Eventually.of_forall hu_ge)
    linarith

/-- Sharpness counterexample showing necessity of `∀ᶠ k in atTop, q k < 1` against Lean's
totalized division `x / 0 = 0`: alternating `q (2 * k) = 1, ν (2 * k) = 1` and
`q (2 * k + 1) = 1 / 2, ν (2 * k + 1) = 0` yields `ν k / (1 - q k) = 0` identically and
`¬ Summable (fun k ↦ 1 - q k)`, yet `1 ≤ u (2 * k + 1)` for all `k` so `u k ↛ 0`. -/
theorem exists_contractive_div_zero_not_tendsto_zero :
    ∃ u q ν : ℕ → ℝ,
      (∀ k, 0 ≤ u k) ∧ (∀ k, 0 ≤ q k ∧ q k ≤ 1) ∧ (∀ k, 0 ≤ ν k) ∧
      (∀ k, u (k + 1) ≤ q k * u k + ν k) ∧ ¬ Summable (fun k ↦ 1 - q k) ∧
      (∀ k, ν k / (1 - q k) = 0) ∧ Tendsto (fun k ↦ ν k / (1 - q k)) atTop (𝓝 0) ∧
      (∀ k, 1 ≤ u (2 * k + 1)) ∧ ¬ Tendsto u atTop (𝓝 0) := by
  let q : ℕ → ℝ := fun k ↦ if Even k then 1 else 1 / 2
  let ν : ℕ → ℝ := fun k ↦ if Even k then 1 else 0
  let u : ℕ → ℝ := Nat.rec 0 fun k uk ↦ q k * uk + ν k
  have hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1 := fun k ↦ by
    dsimp [q]
    split_ifs <;> norm_num
  have hν : ∀ k, 0 ≤ ν k := fun k ↦ by
    dsimp [ν]
    split_ifs <;> norm_num
  have hu : ∀ k, 0 ≤ u k := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact add_nonneg (mul_nonneg (hq k).1 ih) (hν k)
  have hns : ¬ Summable (fun k ↦ 1 - q k) := by
    intro hs
    have h0 := hs.tendsto_atTop_zero
    have hodd_top : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ by dsimp only [id_eq]; omega) tendsto_id
    have hval : ∀ k : ℕ, 1 - q (2 * k + 1) = 1 / 2 := fun k ↦ by
      have hnot : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
      simp only [q, hnot, ↓reduceIte]
      norm_num
    have hlim := (h0.comp hodd_top).congr fun k ↦ hval k
    linarith [tendsto_nhds_unique hlim tendsto_const_nhds]
  have hdiv_zero : ∀ k, ν k / (1 - q k) = 0 := fun k ↦ by
    dsimp [q, ν]
    split_ifs <;> simp
  have hodd_ge : ∀ k, 1 ≤ u (2 * k + 1) := fun k ↦ by
    have hev : Even (2 * k) := even_two_mul k
    have hstep : u (2 * k + 1) = q (2 * k) * u (2 * k) + ν (2 * k) := rfl
    rw [hstep]
    simp only [q, ν, hev, ↓reduceIte, one_mul]
    linarith [hu (2 * k)]
  refine ⟨u, q, ν, hu, hq, hν, fun _ ↦ le_rfl, hns, hdiv_zero,
    by simpa only [hdiv_zero] using tendsto_const_nhds, hodd_ge, ?_⟩
  intro hu0
  have hodd_top : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by dsimp only [id_eq]; omega) tendsto_id
  have hlim := hu0.comp hodd_top
  have hge := ge_of_tendsto hlim (Eventually.of_forall hodd_ge)
  linarith

end PaperLib.Real
