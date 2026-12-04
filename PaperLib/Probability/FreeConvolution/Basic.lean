module

public import PaperLib.Probability.FreeConvolution.Subordination

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Algebraic, Scaling, Convolution Power, and Continuity API for Free Additive Convolution

This module develops the algebraic, affine/dilation, convolution-power, and weak-continuity
properties of the analytic free additive convolution `freeAddConv` (`μ ⊞ ν`) on Borel
probability measures on `ℝ`.

## Main declarations

* `ProbabilityTheory.freeAddConv_comm`, `ProbabilityTheory.freeAddConv_assoc`
* `ProbabilityTheory.freeAddConv_dirac`, `ProbabilityTheory.dirac_freeAddConv`,
  `ProbabilityTheory.freeAddConv_map_mul`, `ProbabilityTheory.freeAddConv_map_add`,
  `ProbabilityTheory.freeAddConv_map_add_const`,
  `ProbabilityTheory.freeAddConv_map_add_const_right`
* `ProbabilityTheory.freeAddConvPow`, `ProbabilityTheory.freeAddConvPow_def`,
  `ProbabilityTheory.freeAddConvPow_zero`, `ProbabilityTheory.freeAddConvPow_succ`,
  `ProbabilityTheory.isProbabilityMeasure_freeAddConvPow`,
  `ProbabilityTheory.freeAddConvPow_one`, `ProbabilityTheory.freeAddConvPow_dirac`,
  `ProbabilityTheory.freeAddConvPow_dirac_zero`, `ProbabilityTheory.freeAddConvPow_zero_meas`,
  `ProbabilityTheory.freeAddConvPow_add`, `ProbabilityTheory.freeAddConvPow_mul`,
  `ProbabilityTheory.voiculescuTransform_freeAddConvPow`,
  `ProbabilityTheory.freeAddConvPow_map_mul`, `ProbabilityTheory.freeAddConvPow_map_add_const`
* `ProbabilityTheory.tendsto_cauchyTransform_freeAddConv`,
  `ProbabilityTheory.tendsto_freeAddConv_of_tendsto`
-/

public section

noncomputable section

open MeasureTheory Complex Filter Metric Set
open PaperLib.ProbabilityTheory
open scoped Topology ComplexConjugate ENNReal NNReal

namespace ProbabilityTheory

/-! ### Algebraic, affine, power, and weak-continuity properties -/

/-- Commutativity of free additive convolution: `μ ⊞ ν = ν ⊞ μ`. -/
theorem freeAddConv_comm (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    freeAddConv μ ν = freeAddConv ν μ := by
  obtain ⟨β, _, hlin⟩ := voiculescuTransform_freeAddConv ν μ one_pos
  refine (eq_freeAddConv_of_voiculescuTransform_eq (μ := μ) (ν := ν) (τ := freeAddConv ν μ)
    (β := max β 0) fun y hy ↦ ?_).symm
  rw [hlin _ (mul_I_mem_uhpTruncCone one_pos (lt_of_le_of_lt (le_max_right _ _) hy)
    (lt_of_le_of_lt (le_max_left _ _) hy)), add_comm]

/-- Associativity of free additive convolution: `(μ ⊞ ν) ⊞ ρ = μ ⊞ (ν ⊞ ρ)`. -/
theorem freeAddConv_assoc (μ ν ρ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    freeAddConv (freeAddConv μ ν) ρ = freeAddConv μ (freeAddConv ν ρ) := by
  obtain ⟨β₁, _, h1⟩ := voiculescuTransform_freeAddConv (freeAddConv μ ν) ρ one_pos
  obtain ⟨β₂, _, h2⟩ := voiculescuTransform_freeAddConv μ ν one_pos
  obtain ⟨β₃, _, h3⟩ := voiculescuTransform_freeAddConv ν ρ one_pos
  obtain ⟨β₄, _, h4⟩ := voiculescuTransform_freeAddConv μ (freeAddConv ν ρ) one_pos
  refine Measure.ext_of_voiculescuTransform_imag
    (β := max (max β₁ β₂) (max β₃ (max β₄ 0))) fun y hy ↦ ?_
  have hmem : ∀ {b}, b ≤ max (max β₁ β₂) (max β₃ (max β₄ 0)) →
      (y : ℂ) * I ∈ uhpTruncCone 1 b := fun hb ↦
    mul_I_mem_uhpTruncCone one_pos
      (lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hy)
      (lt_of_le_of_lt hb hy)
  rw [h1 _ (hmem ((le_max_left _ _).trans (le_max_left _ _))),
    h2 _ (hmem ((le_max_right _ _).trans (le_max_left _ _))),
    h4 _ (hmem ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
    h3 _ (hmem ((le_max_left _ _).trans (le_max_right _ _))), add_assoc]

/-- Free additive convolution with a point mass `δ_a` shifts the measure by `+ a`. -/
@[simp, grind =]
theorem freeAddConv_dirac (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    freeAddConv μ (Measure.dirac a) = μ.map (fun x : ℝ ↦ x + a) := by
  have hm : Measurable (fun x : ℝ ↦ x + a) := measurable_add_const a
  have : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ x + a)) :=
    ⟨by rw [Measure.map_apply hm .univ]; simp⟩
  obtain ⟨β, _, hadd⟩ := voiculescuTransform_map_add_const μ a one_pos
  refine (eq_freeAddConv_of_voiculescuTransform_eq (μ := μ) (ν := Measure.dirac a)
    (τ := μ.map (fun x : ℝ ↦ x + a)) (β := max β (4 * |a| + 1)) fun y hy ↦ ?_).symm
  have hy0 : 0 < y := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ 4 * |a| + 1)
    (lt_of_le_of_lt (le_max_right _ _) hy)
  rw [hadd _ (mul_I_mem_uhpTruncCone one_pos hy0 (lt_of_le_of_lt (le_max_left _ _) hy)),
    voiculescuTransform_dirac a (by simp [hy0])
      (by simpa using (by linarith [le_max_right β (4 * |a| + 1)] : 4 * |a| ≤ y))]

/-- Free additive convolution with `δ_a` on the left shifts the measure by `+ a`. -/
@[simp, grind =]
theorem dirac_freeAddConv (a : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    freeAddConv (Measure.dirac a) μ = μ.map (fun x : ℝ ↦ x + a) := by
  rw [freeAddConv_comm, freeAddConv_dirac]

/-- Scaling equivariance of `freeAddConv` under dilation `x ↦ c * x` (`c ≠ 0`). -/
theorem freeAddConv_map_mul (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ} (hc : c ≠ 0) :
    freeAddConv (μ.map (fun x : ℝ ↦ c * x)) (ν.map (fun x : ℝ ↦ c * x)) =
      (freeAddConv μ ν).map (fun x : ℝ ↦ c * x) := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  have : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      IsProbabilityMeasure (ρ.map (fun x : ℝ ↦ c * x)) :=
    fun ρ _ ↦ ⟨by rw [Measure.map_apply hm .univ]; simp⟩
  obtain ⟨β₄, _, h4⟩ := voiculescuTransform_freeAddConv μ ν one_pos
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · obtain ⟨β₁, _, h1⟩ := voiculescuTransform_map_mul_neg μ hc_neg one_pos
    obtain ⟨β₂, _, h2⟩ := voiculescuTransform_map_mul_neg ν hc_neg one_pos
    obtain ⟨β₃, _, h3⟩ := voiculescuTransform_map_mul_neg (freeAddConv μ ν) hc_neg one_pos
    refine (eq_freeAddConv_of_voiculescuTransform_eq
      (τ := (freeAddConv μ ν).map (fun x : ℝ ↦ c * x))
      (β := max (max β₁ β₂) (max β₃ ((-c) * max β₄ 0))) fun y hy ↦ ?_).symm
    have hc' : 0 < -c := neg_pos.2 hc_neg
    have hy4 : (-c) * max β₄ 0 < y :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hy
    have hy0 : 0 < y := lt_of_le_of_lt (mul_nonneg hc'.le (le_max_right β₄ 0)) hy4
    have hconj : conj (((y : ℂ) * I) / (c : ℂ)) = ((y / (-c) : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [div_eq_mul_inv]
    rw [h3 _ (mul_I_mem_uhpTruncCone one_pos hy0
        (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hy)),
      h1 _ (mul_I_mem_uhpTruncCone one_pos hy0
        (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hy)),
      h2 _ (mul_I_mem_uhpTruncCone one_pos hy0
        (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hy)),
      hconj, h4 _ (mul_I_mem_uhpTruncCone one_pos (div_pos hy0 hc')
        ((le_max_left β₄ 0).trans_lt ((lt_div_iff₀ hc').2 (by rwa [mul_comm])))), map_add, mul_add]
  · exact absurd rfl hc
  · obtain ⟨β₁, _, h1⟩ := voiculescuTransform_map_mul_pos μ hc_pos one_pos
    obtain ⟨β₂, _, h2⟩ := voiculescuTransform_map_mul_pos ν hc_pos one_pos
    obtain ⟨β₃, _, h3⟩ := voiculescuTransform_map_mul_pos (freeAddConv μ ν) hc_pos one_pos
    refine (eq_freeAddConv_of_voiculescuTransform_eq
      (τ := (freeAddConv μ ν).map (fun x : ℝ ↦ c * x))
      (β := max (max β₁ β₂) (max β₃ (c * max β₄ 0))) fun y hy ↦ ?_).symm
    have hy4 : c * max β₄ 0 < y := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hy
    have hy0 : 0 < y := lt_of_le_of_lt (mul_nonneg hc_pos.le (le_max_right β₄ 0)) hy4
    rw [h3 _ (mul_I_mem_uhpTruncCone one_pos hy0
        (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hy)),
      h1 _ (mul_I_mem_uhpTruncCone one_pos hy0
        (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hy)),
      h2 _ (mul_I_mem_uhpTruncCone one_pos hy0
        (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hy)),
      show ((y : ℂ) * I) / (c : ℂ) = ((y / c : ℝ) : ℂ) * I by push_cast; ring,
      h4 _ (mul_I_mem_uhpTruncCone one_pos (div_pos hy0 hc_pos)
        ((le_max_left β₄ 0).trans_lt ((lt_div_iff₀ hc_pos).2 (by rwa [mul_comm])))), mul_add]

/-- Translation equivariance of `freeAddConv`: `(μ * δ_a) ⊞ (ν * δ_b) = (μ ⊞ ν) * δ_{a + b}`. -/
theorem freeAddConv_map_add (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a b : ℝ) :
    freeAddConv (μ.map (fun x : ℝ ↦ x + a)) (ν.map (fun x : ℝ ↦ x + b)) =
      (freeAddConv μ ν).map (fun x : ℝ ↦ x + (a + b)) := by
  have hd : freeAddConv (Measure.dirac a) (Measure.dirac b) = Measure.dirac (a + b) := by
    rw [freeAddConv_dirac, Measure.map_dirac' (measurable_add_const b) a]
  rw [← freeAddConv_dirac μ a, ← freeAddConv_dirac ν b,
    ← freeAddConv_dirac (freeAddConv μ ν) (a + b), freeAddConv_assoc,
    ← freeAddConv_assoc (Measure.dirac a) ν (Measure.dirac b), freeAddConv_comm (Measure.dirac a) ν,
    freeAddConv_assoc ν (Measure.dirac a) (Measure.dirac b), hd, ← freeAddConv_assoc]

/-- Translation equivariance of `freeAddConv` under shifting the first measure by `+ a`. -/
theorem freeAddConv_map_add_const (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a : ℝ) :
    freeAddConv (μ.map (fun x : ℝ ↦ x + a)) ν =
      (freeAddConv μ ν).map (fun x : ℝ ↦ x + a) := by
  simpa using freeAddConv_map_add μ ν a 0

/-- Translation equivariance of `freeAddConv` under shifting the second measure by `+ a`. -/
theorem freeAddConv_map_add_const_right (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a : ℝ) :
    freeAddConv μ (ν.map (fun x : ℝ ↦ x + a)) =
      (freeAddConv μ ν).map (fun x : ℝ ↦ x + a) := by
  simpa using freeAddConv_map_add μ ν 0 a

/-- The `n`-fold free additive convolution power `μ^{⊞ n}` of a probability measure `μ`. -/
def freeAddConvPow (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => freeAddConv (freeAddConvPow μ n) μ

/-- Definitional recursion formula for `freeAddConvPow`. -/
theorem freeAddConvPow_def (μ : Measure ℝ) (n : ℕ) :
    freeAddConvPow μ n = Nat.rec (Measure.dirac 0) (fun _ acc ↦ freeAddConv acc μ) n := by
  induction n with
  | zero => rw [freeAddConvPow]; rfl
  | succ n ih => rw [freeAddConvPow, ih]

/-- `μ^{⊞ 0} = δ_0`. -/
@[simp, grind =]
theorem freeAddConvPow_zero (μ : Measure ℝ) : freeAddConvPow μ 0 = Measure.dirac 0 := by
  rw [freeAddConvPow]

/-- `μ^{⊞ (n + 1)} = μ^{⊞ n} ⊞ μ`. -/
theorem freeAddConvPow_succ (μ : Measure ℝ) (n : ℕ) :
    freeAddConvPow μ (n + 1) = freeAddConv (freeAddConvPow μ n) μ := by
  rw [freeAddConvPow]

/-- `μ^{⊞ n}` is a probability measure whenever `μ` is. -/
instance isProbabilityMeasure_freeAddConvPow (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (freeAddConvPow μ n) := by
  induction n with
  | zero => rw [freeAddConvPow_zero]; infer_instance
  | succ n _ => rw [freeAddConvPow_succ]; infer_instance

/-- `μ^{⊞ 1} = μ`. -/
@[simp, grind =]
theorem freeAddConvPow_one (μ : Measure ℝ) [IsProbabilityMeasure μ] : freeAddConvPow μ 1 = μ := by
  rw [freeAddConvPow_succ, freeAddConvPow_zero, freeAddConv_dirac_zero_left]

/-- Free additive convolution power of a point mass `δ_a` is `δ_{n * a}`. -/
@[simp, grind =]
theorem freeAddConvPow_dirac (a : ℝ) (n : ℕ) :
    freeAddConvPow (Measure.dirac a) n = Measure.dirac ((n : ℝ) * a) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [freeAddConvPow_succ, ih, freeAddConv_dirac,
        Measure.map_dirac' (measurable_add_const a)]
      push_cast
      ring_nf

/-- Every free additive convolution power of `δ_0` is `δ_0`. -/
@[simp high, grind =]
theorem freeAddConvPow_dirac_zero (n : ℕ) :
    freeAddConvPow (Measure.dirac 0) n = Measure.dirac 0 := by
  rw [freeAddConvPow_dirac, mul_zero]

/-- For the zero measure, `freeAddConvPow 0 n = Measure.dirac 0`. -/
@[simp, grind =]
theorem freeAddConvPow_zero_meas (n : ℕ) : freeAddConvPow 0 n = Measure.dirac 0 := by
  cases n with
  | zero => simp
  | succ n => rw [freeAddConvPow_succ, freeAddConv_zero_right]

/-- Semigroup law for free additive convolution powers: `μ^{⊞ (m + n)} = μ^{⊞ m} ⊞ μ^{⊞ n}`. -/
theorem freeAddConvPow_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (m n : ℕ) :
    freeAddConvPow μ (m + n) = freeAddConv (freeAddConvPow μ m) (freeAddConvPow μ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, freeAddConvPow_succ, ih, freeAddConvPow_succ, freeAddConv_assoc]

/-- Multiplicativity of free additive convolution powers: `(μ^{⊞ m})^{⊞ n} = μ^{⊞ (m * n)}`. -/
theorem freeAddConvPow_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] (m n : ℕ) :
    freeAddConvPow (freeAddConvPow μ m) n = freeAddConvPow μ (m * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [freeAddConvPow_succ, ih, ← freeAddConvPow_add, Nat.mul_succ]

/-- Voiculescu transform of `μ^{⊞ n}` on truncated Stolz cones: `φ_{μ^{⊞ n}}(z) = n φ_μ(z)`. -/
theorem voiculescuTransform_freeAddConvPow (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
      voiculescuTransform (freeAddConvPow μ n) z = (n : ℂ) * voiculescuTransform μ z := by
  induction n with
  | zero => exact ⟨1, one_pos, fun z _ ↦ by simp⟩
  | succ n ih =>
      obtain ⟨β₁, hβ₁, h1⟩ := ih
      obtain ⟨β₂, _, h2⟩ := voiculescuTransform_freeAddConv (freeAddConvPow μ n) μ hα
      refine ⟨max β₁ β₂, lt_max_of_lt_left hβ₁, fun z hz ↦ ?_⟩
      rw [freeAddConvPow_succ,
        h2 z (uhpTruncCone_mono le_rfl (le_max_right _ _) (lt_max_of_lt_left hβ₁).le hz),
        h1 z (uhpTruncCone_mono le_rfl (le_max_left _ _) (lt_max_of_lt_left hβ₁).le hz)]
      push_cast; ring

/-- Scaling equivariance of free additive convolution powers under dilation `x ↦ c * x`
(`c ≠ 0`). -/
theorem freeAddConvPow_map_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    {c : ℝ} (hc : c ≠ 0) :
    freeAddConvPow (μ.map (fun x : ℝ ↦ c * x)) n =
      (freeAddConvPow μ n).map (fun x : ℝ ↦ c * x) := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  have : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ c * x)) :=
    ⟨by rw [Measure.map_apply hm .univ]; simp⟩
  induction n with
  | zero => simp [Measure.map_dirac' hm]
  | succ n ih => rw [freeAddConvPow_succ, freeAddConvPow_succ, ih, freeAddConv_map_mul _ _ hc]

/-- Translation equivariance of free additive convolution powers under `x ↦ x + a`. -/
theorem freeAddConvPow_map_add_const (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    (a : ℝ) :
    freeAddConvPow (μ.map (fun x : ℝ ↦ x + a)) n =
      (freeAddConvPow μ n).map (fun x : ℝ ↦ x + (n : ℝ) * a) := by
  have hm : Measurable (fun x : ℝ ↦ x + a) := measurable_add_const a
  have : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ x + a)) :=
    ⟨by rw [Measure.map_apply hm .univ]; simp⟩
  induction n with
  | zero => simp
  | succ n ih =>
      rw [freeAddConvPow_succ, ih, freeAddConvPow_succ, freeAddConv_map_add]
      push_cast
      simp only [add_mul, one_mul]

/-- Continuity of `freeAddConv` in the Cauchy transform on `ℂ⁺` along sequences of probability
measures. -/
theorem tendsto_cauchyTransform_freeAddConv
    {μs νs : ℕ → Measure ℝ}
    [∀ n, IsProbabilityMeasure (μs n)] [∀ n, IsProbabilityMeasure (νs n)]
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun n ↦ cauchyTransform (μs n) z) atTop (𝓝 (cauchyTransform μ z)))
    (hν : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun n ↦ cauchyTransform (νs n) z) atTop (𝓝 (cauchyTransform ν z)))
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun n ↦ cauchyTransform (freeAddConv (μs n) (νs n)) z) atTop
      (𝓝 (cauchyTransform (freeAddConv μ ν) z)) := by
  have ht : ∀ {ρs : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ρs n)] {ρ : Measure ℝ}
      [IsProbabilityMeasure ρ], (∀ w : ℂ, 0 < w.im →
        Tendsto (fun n ↦ cauchyTransform (ρs n) w) atTop (𝓝 (cauchyTransform ρ w))) →
      IsTightMeasureSet (Set.range ρs) :=
    fun {ρs} _ {ρ} _ hρ ↦
      isTightMeasureSet_range_of_tendsto_resolventTransform (g := fun w ↦ -cauchyTransform ρ w)
        (by simpa only [cauchyTransform_def, neg_neg, probReal_univ, Complex.ofReal_one]
          using tendsto_mul_I_mul_resolventTransform (μ := ρ))
        fun y hy ↦ by simpa [cauchyTransform_def] using (hρ ((y : ℂ) * I) (by simpa using hy)).neg
  obtain ⟨ω₁, _, hω₁_diff, _, hω_props, hω₁_lim, hω₁_conv⟩ :=
    exists_freeSubord_limit_of_tendsto_cauchyTransform μs νs μ ν (ht hμ) (ht hν) hμ hν
      (fun n ↦ freeSubordLeft (μs n) (νs n)) (fun n ↦ freeSubordRight (μs n) (νs n))
      (fun n ↦ differentiableOn_freeSubordLeft (μs n) (νs n))
      (fun n w hw ↦ ⟨im_freeSubordLeft_ge hw, im_freeSubordRight_ge hw,
        (recipCauchyTransform_freeAddConv_eq_left (μs n) (νs n) hw).symm.trans
          (recipCauchyTransform_freeAddConv_eq_add_sub (μs n) (νs n) hw),
        (recipCauchyTransform_freeAddConv_eq_right (μs n) (νs n) hw).symm.trans
          (recipCauchyTransform_freeAddConv_eq_add_sub (μs n) (νs n) hw)⟩)
      (fun n ↦ tendsto_freeSubordLeft_div_mul_I (μs n) (νs n))
  have heq_sub := (eq_freeSubord_of_props μ ν hω₁_diff hω_props hω₁_lim
    (differentiableOn_freeSubordLeft μ ν)
    (fun w hw ↦ ⟨im_freeSubordLeft_ge hw, im_freeSubordRight_ge hw,
      (recipCauchyTransform_freeAddConv_eq_left μ ν hw).symm.trans
        (recipCauchyTransform_freeAddConv_eq_add_sub μ ν hw),
      (recipCauchyTransform_freeAddConv_eq_right μ ν hw).symm.trans
        (recipCauchyTransform_freeAddConv_eq_add_sub μ ν hw)⟩)
    (tendsto_freeSubordLeft_div_mul_I μ ν)).1 hz
  have hG_lim : Tendsto (fun n ↦ recipCauchyTransform (freeAddConv (μs n) (νs n)) z) atTop
      (𝓝 (recipCauchyTransform (freeAddConv μ ν) z)) := by
    rw [show (fun n ↦ recipCauchyTransform (freeAddConv (μs n) (νs n)) z) =
        fun n ↦ recipCauchyTransform (μs n) (freeSubordLeft (μs n) (νs n) z) from
      funext fun n ↦ recipCauchyTransform_freeAddConv_eq_left (μs n) (νs n) hz,
      recipCauchyTransform_freeAddConv_eq_left μ ν hz, ← heq_sub]
    simpa only [recipCauchyTransform_def] using
      (tendsto_cauchyTransform_comp hμ (hz.trans_le (hω_props z hz).1) (hω₁_conv z hz)
        fun n ↦ hz.trans_le (im_freeSubordLeft_ge hz)).inv₀
        (cauchyTransform_ne_zero (IsProbabilityMeasure.ne_zero μ) (hz.trans_le (hω_props z hz).1))
  simpa only [recipCauchyTransform_def, inv_inv] using hG_lim.inv₀
    (by rw [recipCauchyTransform_def]; exact inv_ne_zero (cauchyTransform_ne_zero
      (IsProbabilityMeasure.ne_zero _) hz))

/-- Weak continuity of free additive convolution on `ProbabilityMeasure ℝ`. -/
theorem tendsto_freeAddConv_of_tendsto {ι : Type*} {l : Filter ι}
    {μs νs : ι → ProbabilityMeasure ℝ} {μ ν : ProbabilityMeasure ℝ}
    (hμ : Tendsto μs l (𝓝 μ)) (hν : Tendsto νs l (𝓝 ν)) :
    Tendsto (fun i ↦ (freeAddConv (μs i : Measure ℝ) (νs i : Measure ℝ)).toProbabilityMeasure) l
      (𝓝 (freeAddConv (μ : Measure ℝ) (ν : Measure ℝ)).toProbabilityMeasure) := by
  let f : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ → ProbabilityMeasure ℝ :=
    fun p ↦ (freeAddConv (p.1 : Measure ℝ) (p.2 : Measure ℝ)).toProbabilityMeasure
  have hf : Continuous f := continuous_iff_seqContinuous.mpr fun p q hpq ↦ by
    rw [ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform]
    intro z hz
    have hc := tendsto_cauchyTransform_freeAddConv
      (μs := fun n ↦ (p n).1) (νs := fun n ↦ (p n).2)
      (fun w hw ↦ by simpa [cauchyTransform_def] using
        ((ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform.mp
          ((continuous_fst.tendsto q).comp hpq) w hw).neg))
      (fun w hw ↦ by simpa [cauchyTransform_def] using
        ((ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform.mp
          ((continuous_snd.tendsto q).comp hpq) w hw).neg)) hz
    simpa [cauchyTransform_def, f] using hc.neg
  exact (hf.continuousAt.tendsto).comp (hμ.prodMk_nhds hν)

end ProbabilityTheory

end
