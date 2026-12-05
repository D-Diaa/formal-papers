module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Complex.Hadamard
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Multilinear Riesz–Thorin Complex Interpolation on Finite Probability Spaces

This module develops normalized finite-space $L^p$ norms on a finite type `X` equipped with the
normalized counting probability measure `MeasureTheory.normCountingMeasure`, together with full
multilinear and linear Riesz–Thorin complex interpolation across `1 ≤ p_i ≤ ∞` (including `∞`)
and convex-hull interpolation corollaries for nonnegative kernels and linear operators.

## Main declarations

- `MeasureTheory.normCountingMeasure`, `MeasureTheory.instIsProbabilityMeasureNormCountingMeasure`:
  normalized counting probability measure `(|X| : ℝ≥0∞)⁻¹ • Measure.count` on a finite type.
- `MeasureTheory.probLpNorm`: finite probability $L^p$ norm with algebraic, nesting, duality, and
  binary/ternary/quaternary Hölder API (`probLpNorm_eq_rpow_sum`, `probLpNorm_one_eq_avg`,
  `probLpNorm_two_sq`, `probLpNorm_top_eq_sup'`, `probLpNorm_indicator_set`, `probLpNorm_single`,
  `probLpNorm_add_le`, `probLpNorm_mono_le`, `probLpNorm_mono_exponent`, `probLpNorm_mul_le`,
  `avg_mul_le_probLpNorm`, `avg_mul₃_le_probLpNorm`, `avg_mul₄_le_probLpNorm`,
  `probLpNorm_comp_equiv`, `probLpNorm_le_of_forall_avg_mul_le`).
- `MeasureTheory.one_le_inv_ofReal_of_mem_Icc`, `MeasureTheory.inv_inv_ofReal_toReal`: reciprocal
  exponent conversion helpers between `[0, 1]` and `[1, ∞]`.
- `MeasureTheory.multilinear_rieszThorin_finite`,
  `MeasureTheory.kernel_multilinear_rieszThorin_finite`,
  `MeasureTheory.kernel_multilinear_convexHull_interp`: multilinear Riesz–Thorin complex
  interpolation, nonnegative-kernel specialization, and convex-hull interpolation.
- `MeasureTheory.linear_rieszThorin_finite`, `MeasureTheory.linear_convexHull_interp`: linear
  operator Riesz–Thorin and convex-hull interpolation over all `1 ≤ p, q ≤ ∞`.
- `MeasureTheory.multilinear_rieszThorin_zmod3_witness`,
  `MeasureTheory.linear_rieszThorin_fin2_sharp`: positive trilinear witness on `ZMod 3` and exact
  constant-sharpness witness on `Fin 2`.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Normalized Counting Measure and Finite Probability $L^p$ Norms -/

section NormCountingMeasure

variable (X : Type*) [Fintype X] [MeasurableSpace X]

/-- The normalized counting measure `(|X| : ℝ≥0∞)⁻¹ • Measure.count` on a finite type `X`. -/
def normCountingMeasure : Measure X := (Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional unfolding of `normCountingMeasure`. -/
theorem normCountingMeasure_def :
    normCountingMeasure X = (Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count := by rfl

@[simp, grind =]
theorem normCountingMeasure_apply (s : Set X) :
    normCountingMeasure X s = (Fintype.card X : ℝ≥0∞)⁻¹ * Measure.count s := by
  simp [normCountingMeasure]

/-- `normCountingMeasure X` is always a finite measure on a finite type `X`. -/
instance instIsFiniteMeasureNormCountingMeasure : IsFiniteMeasure (normCountingMeasure X) where
  measure_univ_lt_top := by
    rw [normCountingMeasure_apply, Measure.count_apply MeasurableSet.univ, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
    by_cases h : Fintype.card X = 0
    · simp [h]
    · rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 h) (ENNReal.natCast_ne_top _)]
      exact ENNReal.one_lt_top

/-- On a nonempty finite type `X`, `normCountingMeasure X` is a probability measure. -/
instance instIsProbabilityMeasureNormCountingMeasure [Nonempty X] :
    IsProbabilityMeasure (normCountingMeasure X) where
  measure_univ := by
    rw [normCountingMeasure_apply, Measure.count_apply MeasurableSet.univ, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]

end NormCountingMeasure

section ProbLpNorm

variable {X Y E F : Type*} [Fintype X] [Fintype Y]
  [NormedAddCommGroup E] [NormedAddCommGroup F]

private theorem ae_normCountingMeasure_iff {α : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {p : α → Prop} :
    (∀ᵐ x ∂(normCountingMeasure α), p x) ↔ ∀ x, p x := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ae_of_all _ h⟩
  by_contra hx
  have hle : normCountingMeasure α {x} ≤ normCountingMeasure α {y | ¬ p y} :=
    measure_mono (Set.singleton_subset_iff.2 hx)
  rw [ae_iff.1 h, nonpos_iff_eq_zero] at hle
  have hpos : 0 < normCountingMeasure α {x} := by
    rw [normCountingMeasure_apply, Measure.count_singleton' MeasurableSet.of_discrete, mul_one]
    exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
  exact hpos.ne' hle

private theorem eLpNorm_normCountingMeasure_ne_top {α G : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [NormedAddCommGroup G]
    (f : α → G) (p : ℝ≥0∞) : eLpNorm f p (normCountingMeasure α) ≠ ⊤ := by
  rcases isEmpty_or_nonempty α with hα | hα
  · have hμ : normCountingMeasure α = 0 := by ext s _; rw [Set.eq_empty_of_isEmpty s]; simp
    simp [hμ]
  · refine ne_top_of_le_ne_top ?_
      (eLpNorm_le_eLpNorm_of_exponent_le (f := f) (μ := normCountingMeasure α) le_top)
    rw [eLpNorm_exponent_top .of_discrete]
    exact ne_top_of_le_ne_top
      ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun x _ ↦ eNorm_lt_top).ne
      (eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦
        Finset.le_sup (f := fun y ↦ ‖f y‖ₑ) (Finset.mem_univ x)))

private theorem rpow_one_sub_mul_rpow_self {M θ : ℝ} (hM : 0 ≤ M)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : M ^ (1 - θ) * M ^ θ = M := by
  rcases hM.eq_or_lt with rfl | hMpos
  · rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
    · simp
    · rw [Real.zero_rpow hθ0.ne', mul_zero]
  · rw [← Real.rpow_add hMpos, sub_add_cancel, Real.rpow_one]

private theorem inv_ofReal_toReal_inv {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (ENNReal.ofReal (p⁻¹).toReal)⁻¹ = p := by
  rw [ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hp).ne'), inv_inv]

/-- The real-valued $L^p$ norm of `f : X → E` on a finite type `X` with respect to the normalized
counting probability measure `normCountingMeasure X`. -/
def probLpNorm (f : X → E) (p : ℝ≥0∞) : ℝ :=
  let _ : MeasurableSpace X := ⊤; (eLpNorm f p (normCountingMeasure X)).toReal

/-- Definitional unfolding of `probLpNorm`. -/
theorem probLpNorm_def (f : X → E) (p : ℝ≥0∞) :
    probLpNorm f p =
      let _ : MeasurableSpace X := ⊤; (eLpNorm f p (normCountingMeasure X)).toReal := by rfl

private theorem ofReal_probLpNorm (f : X → E) (p : ℝ≥0∞) :
    let _ : MeasurableSpace X := ⊤
    ENNReal.ofReal (probLpNorm f p) = eLpNorm f p (normCountingMeasure X) := by
  let _ : MeasurableSpace X := ⊤
  exact ENNReal.ofReal_toReal (eLpNorm_normCountingMeasure_ne_top f p)

/-- The finite probability $L^p$ norm is nonnegative. -/
theorem probLpNorm_nonneg (f : X → E) (p : ℝ≥0∞) : 0 ≤ probLpNorm f p := ENNReal.toReal_nonneg

@[simp, grind =]
theorem probLpNorm_zero (p : ℝ≥0∞) : probLpNorm (0 : X → E) p = 0 := by simp [probLpNorm]

@[simp]
theorem probLpNorm_zero_exponent (f : X → E) : probLpNorm f 0 = 0 := by
  let _ : MeasurableSpace X := ⊤; change (eLpNorm f 0 (normCountingMeasure X)).toReal = 0
  rw [eLpNorm_exponent_zero .of_discrete]; simp

@[simp, grind =]
theorem probLpNorm_neg (f : X → E) (p : ℝ≥0∞) : probLpNorm (-f) p = probLpNorm f p := by
  let _ : MeasurableSpace X := ⊤; simp [probLpNorm, eLpNorm_neg]

@[simp, grind =]
theorem probLpNorm_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (c : 𝕜) (f : X → E) (p : ℝ≥0∞) : probLpNorm (c • f) p = ‖c‖ * probLpNorm f p := by
  let _ : MeasurableSpace X := ⊤; simp [probLpNorm, eLpNorm_const_smul, ENNReal.toReal_mul]

@[simp]
theorem probLpNorm_const [Nonempty X] (c : E) {p : ℝ≥0∞} (hp : p ≠ 0) :
    probLpNorm (fun _ : X ↦ c) p = ‖c‖ := by
  let _ : MeasurableSpace X := ⊤
  simp [probLpNorm, eLpNorm_const c hp (IsProbabilityMeasure.ne_zero (normCountingMeasure X))]

@[simp]
theorem probLpNorm_norm (f : X → E) (p : ℝ≥0∞) :
    probLpNorm (fun x ↦ ‖f x‖) p = probLpNorm f p := by
  let _ : MeasurableSpace X := ⊤
  change (eLpNorm (fun x ↦ ‖f x‖) p (normCountingMeasure X)).toReal =
    (eLpNorm f p (normCountingMeasure X)).toReal
  congr 1; exact eLpNorm_norm (f := f) (p := p) (μ := normCountingMeasure X) .of_discrete

/-- For `p ≠ 0`, `probLpNorm f p = 0` if and only if `f = 0`. -/
theorem probLpNorm_eq_zero_iff {f : X → E} {p : ℝ≥0∞} (hp : p ≠ 0) :
    probLpNorm f p = 0 ↔ f = 0 := by
  let _ : MeasurableSpace X := ⊤
  rw [probLpNorm, ENNReal.toReal_eq_zero_iff]
  simp only [eLpNorm_normCountingMeasure_ne_top f p, or_false]
  rw [eLpNorm_eq_zero_iff hp]
  change (∀ᵐ x ∂(normCountingMeasure X), f x = 0) ↔ f = 0
  rw [ae_normCountingMeasure_iff, funext_iff]; rfl

/-- Explicit finite-sum formula for `probLpNorm f p` when `0 < p < ∞`. -/
theorem probLpNorm_eq_rpow_sum {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (f : X → E) :
    probLpNorm f p = ((Fintype.card X : ℝ)⁻¹ * ∑ x : X, ‖f x‖ ^ p.toReal) ^ p.toReal⁻¹ := by
  let _ : MeasurableSpace X := ⊤
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [probLpNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp .of_discrete, one_div,
    normCountingMeasure_def, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul,
    ← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun x _ ↦ ENNReal.rpow_ne_top_of_nonneg hpr.le eNorm_ne_top)]
  congr 2; exact Finset.sum_congr rfl fun x _ ↦ by rw [← ENNReal.toReal_rpow, toReal_eNorm]

/-- The $L^1$ norm on a finite type is the uniform average of pointwise norms. -/
theorem probLpNorm_one_eq_avg (f : X → E) :
    probLpNorm f 1 = (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ‖f x‖ := by
  rw [probLpNorm_eq_rpow_sum one_ne_zero ENNReal.one_ne_top]; simp

/-- The squared $L^2$ norm on a finite type is the uniform average of squared pointwise norms. -/
theorem probLpNorm_two_sq (f : X → E) :
    probLpNorm f 2 ^ 2 = (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ‖f x‖ ^ 2 := by
  rw [probLpNorm_eq_rpow_sum (by norm_num) (by simp), show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  have hnn : 0 ≤ (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ‖f x‖ ^ (2 : ℝ) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num

/-- Pointwise norms are bounded by the $L^\infty$ norm on a finite type. -/
theorem norm_le_probLpNorm_top (f : X → E) (x : X) : ‖f x‖ ≤ probLpNorm f ∞ := by
  let _ : MeasurableSpace X := ⊤
  rw [probLpNorm, eLpNorm_exponent_top .of_discrete]
  have hfin : eLpNormEssSup f (normCountingMeasure X) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top .of_discrete]; exact eLpNorm_normCountingMeasure_ne_top f ∞
  simpa [toReal_eNorm] using ENNReal.toReal_mono hfin
    ((ae_normCountingMeasure_iff.1 ae_le_eLpNormEssSup) x)

/-- Characterization of upper bounds on the $L^\infty$ norm on a finite type. -/
theorem probLpNorm_top_le_iff {f : X → E} {c : ℝ} (hc : 0 ≤ c) :
    probLpNorm f ∞ ≤ c ↔ ∀ x, ‖f x‖ ≤ c := by
  refine ⟨fun h x ↦ (norm_le_probLpNorm_top f x).trans h, fun h ↦ ?_⟩
  let _ : MeasurableSpace X := ⊤
  rw [probLpNorm, eLpNorm_exponent_top .of_discrete]
  have hle : eLpNormEssSup f (normCountingMeasure X) ≤ ENNReal.ofReal c :=
    eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h x))
  simpa [ENNReal.toReal_ofReal hc] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- On a nonempty finite type, the $L^\infty$ norm is the finite maximum of pointwise norms. -/
theorem probLpNorm_top_eq_sup' [Nonempty X] (f : X → E) :
    probLpNorm f ∞ = Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ‖f x‖) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun x _ ↦ norm_le_probLpNorm_top f x)
  rw [probLpNorm_top_le_iff (Finset.le_sup'_of_le (fun y ↦ ‖f y‖)
    (Finset.mem_univ (Classical.arbitrary X)) (norm_nonneg _))]
  exact fun x ↦ Finset.le_sup' (fun y ↦ ‖f y‖) (Finset.mem_univ x)

/-- The $L^p$ norm of the indicator of a nonempty finite subset `s : Finset X`. -/
theorem probLpNorm_indicator_set [DecidableEq X] {s : Finset X} (hs : s.Nonempty)
    {p : ℝ≥0∞} (hp : p ≠ 0) :
    probLpNorm (fun x ↦ if x ∈ s then (1 : ℝ) else 0) p =
      ((s.card : ℝ) / Fintype.card X) ^ (p⁻¹).toReal := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero]
    refine le_antisymm ((probLpNorm_top_le_iff zero_le_one).2 fun x ↦ by split_ifs <;> simp) ?_
    obtain ⟨x₀, hx₀⟩ := hs
    simpa [hx₀] using norm_le_probLpNorm_top (fun x ↦ if x ∈ s then (1 : ℝ) else 0) x₀
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp hp_top
    rw [probLpNorm_eq_rpow_sum hp hp_top, ENNReal.toReal_inv,
      Finset.sum_congr rfl fun x _ ↦ show ‖if x ∈ s then (1 : ℝ) else 0‖ ^ p.toReal =
        if x ∈ s then (1 : ℝ) else 0 by split_ifs <;> simp [Real.zero_rpow hpr.ne']]
    simp [div_eq_inv_mul]

/-- The $L^p$ norm of a single-point indicator on a finite type `X`. -/
theorem probLpNorm_single [DecidableEq X] (x₀ : X) {p : ℝ≥0∞} (hp : p ≠ 0) :
    probLpNorm (fun x ↦ if x = x₀ then (1 : ℝ) else 0) p =
      (Fintype.card X : ℝ) ^ (-(p⁻¹).toReal) := by
  have h := probLpNorm_indicator_set (s := {x₀}) (Finset.singleton_nonempty x₀) hp
  simp only [Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, one_div] at h
  rw [h, Real.inv_rpow (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]

/-- Minkowski's triangle inequality for `probLpNorm` when `1 ≤ p`. -/
theorem probLpNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) (f g : X → E) :
    probLpNorm (f + g) p ≤ probLpNorm f p + probLpNorm g p := by
  let _ : MeasurableSpace X := ⊤
  rw [probLpNorm, probLpNorm, probLpNorm, ← ENNReal.toReal_add
    (eLpNorm_normCountingMeasure_ne_top f p) (eLpNorm_normCountingMeasure_ne_top g p)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨eLpNorm_normCountingMeasure_ne_top f p, eLpNorm_normCountingMeasure_ne_top g p⟩)
    (eLpNorm_add_le hp)

/-- Pointwise monotonicity of `probLpNorm`. -/
theorem probLpNorm_mono_le {f : X → E} {g : X → F} {p : ℝ≥0∞} (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    probLpNorm f p ≤ probLpNorm g p := by
  let _ : MeasurableSpace X := ⊤
  exact ENNReal.toReal_mono (eLpNorm_normCountingMeasure_ne_top g p)
    (eLpNorm_mono (μ := normCountingMeasure X) .of_discrete h)

/-- Monotonicity (nesting) of `probLpNorm` in the exponent `p ≤ q`. -/
theorem probLpNorm_mono_exponent {f : X → E} {p q : ℝ≥0∞} (hpq : p ≤ q) :
    probLpNorm f p ≤ probLpNorm f q := by
  let _ : MeasurableSpace X := ⊤
  rcases isEmpty_or_nonempty X with hX | hX
  · have hμ : normCountingMeasure X = 0 := by ext s _; rw [Set.eq_empty_of_isEmpty s]; simp
    simp [probLpNorm, hμ]
  · exact ENNReal.toReal_mono (eLpNorm_normCountingMeasure_ne_top f q)
      (eLpNorm_le_eLpNorm_of_exponent_le hpq)

/-- Invariance of `probLpNorm` under reindexing by a bijection `e : X ≃ Y`. -/
theorem probLpNorm_comp_equiv (e : X ≃ Y) (f : Y → E) (p : ℝ≥0∞) :
    probLpNorm (f ∘ e) p = probLpNorm f p := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact le_antisymm
      ((probLpNorm_top_le_iff (probLpNorm_nonneg f ∞)).2 fun x ↦ norm_le_probLpNorm_top f (e x))
      ((probLpNorm_top_le_iff (probLpNorm_nonneg (f ∘ e) ∞)).2 fun y ↦ by
        simpa [Function.comp_apply] using norm_le_probLpNorm_top (f ∘ e) (e.symm y))
  · rw [probLpNorm_eq_rpow_sum hp0 hp_top, probLpNorm_eq_rpow_sum hp0 hp_top, Fintype.card_congr e]
    congr 2; exact Equiv.sum_comp e (fun y ↦ ‖f y‖ ^ p.toReal)

/-- Reciprocal conversion: if `u ∈ [0, 1]`, then `1 ≤ (ENNReal.ofReal u)⁻¹`. -/
theorem one_le_inv_ofReal_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ (ENNReal.ofReal u)⁻¹ := ENNReal.one_le_inv.2 (ENNReal.ofReal_le_one.2 hu.2)

/-- Reciprocal conversion: if `u ∈ [0, 1]`, then `((ENNReal.ofReal u)⁻¹)⁻¹.toReal = u`. -/
theorem inv_inv_ofReal_toReal {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ((ENNReal.ofReal u)⁻¹)⁻¹.toReal = u := by rw [inv_inv, ENNReal.toReal_ofReal hu.1]

end ProbLpNorm

/-! ### 2. Hölder Inequalities and Duality on Finite Probability Spaces -/

section HolderAndDuality

variable {X : Type*} [Fintype X]

/-- Exact binary Hölder inequality for `probLpNorm` when `1/p + 1/q = 1/r` (covering `∞`). -/
theorem probLpNorm_mul_le_of_inv_add_eq {𝕜 : Type*} [NonUnitalNormedRing 𝕜]
    (f g : X → 𝕜) {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (h : (p⁻¹).toReal + (q⁻¹).toReal = (r⁻¹).toReal) :
    probLpNorm (f * g) r ≤ probLpNorm f p * probLpNorm g q := by
  let _ : MeasurableSpace X := ⊤
  have htriple : ENNReal.HolderTriple p q r := ⟨by
    rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hp),
      ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hq),
      ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hr),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, h]⟩
  have hle : eLpNorm (f * g) r (normCountingMeasure X) ≤
      eLpNorm f p (normCountingMeasure X) * eLpNorm g q (normCountingMeasure X) := by
    simpa [Pi.mul_def] using
      eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := normCountingMeasure X)
        (b := fun a b : 𝕜 ↦ a * b) (c := 1) continuous_mul .of_discrete .of_discrete
        (ae_of_all _ fun x ↦ by simpa using norm_mul_le (f x) (g x)) (p := p) (q := q) (r := r)
  rw [probLpNorm, probLpNorm, probLpNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (eLpNorm_normCountingMeasure_ne_top f p)
    (eLpNorm_normCountingMeasure_ne_top g q)) hle

/-- Binary Hölder inequality for `probLpNorm` on a finite probability space when
`1/p + 1/q ≤ 1/r` (including `∞`), combining exact Hölder with exponent nesting. -/
theorem probLpNorm_mul_le {𝕜 : Type*} [NonUnitalNormedRing 𝕜]
    (f g : X → 𝕜) {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (h : (p⁻¹).toReal + (q⁻¹).toReal ≤ (r⁻¹).toReal) :
    probLpNorm (f * g) r ≤ probLpNorm f p * probLpNorm g q := by
  have hp' : p⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hp
  have hq' : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hq
  set r' : ℝ≥0∞ := (p⁻¹ + q⁻¹)⁻¹
  have hr'0 : r' ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨hp', hq'⟩)
  have hrr' : r ≤ r' := by
    rw [← inv_inv r, ENNReal.inv_le_inv, ← ENNReal.ofReal_toReal hp', ← ENNReal.ofReal_toReal hq',
      ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hr),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal h
  exact (probLpNorm_mono_exponent hrr').trans
    (probLpNorm_mul_le_of_inv_add_eq f g hp hq hr'0 (by simp [r', ENNReal.toReal_add hp' hq']))

/-- Average-of-product Hölder inequality on a finite probability space for `1/p + 1/q ≤ 1`. -/
theorem avg_mul_le_probLpNorm {𝕜 : Type*} [NonUnitalNormedRing 𝕜]
    (f g : X → 𝕜) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : (p⁻¹).toReal + (q⁻¹).toReal ≤ 1) :
    (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ‖f x * g x‖ ≤ probLpNorm f p * probLpNorm g q := by
  simpa [probLpNorm_one_eq_avg, Pi.mul_apply] using
    probLpNorm_mul_le f g (zero_lt_one.trans_le hp).ne' (zero_lt_one.trans_le hq).ne'
      one_ne_zero (by simpa using h)

/-- Real-valued average-of-product Hölder inequality without norms for `1/p + 1/q ≤ 1`. -/
theorem avg_mul_le_probLpNorm_real (f g : X → ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : (p⁻¹).toReal + (q⁻¹).toReal ≤ 1) :
    (Fintype.card X : ℝ)⁻¹ * ∑ x : X, f x * g x ≤ probLpNorm f p * probLpNorm g q :=
  (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ ↦ le_abs_self (f x * g x)) (by positivity)).trans
    (avg_mul_le_probLpNorm f g hp hq h)

private theorem pair_holder_exponent {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (h12 : (p₁⁻¹).toReal + (p₂⁻¹).toReal ≤ 1) :
    let r : ℝ≥0∞ := (p₁⁻¹ + p₂⁻¹)⁻¹
    1 ≤ r ∧ r ≠ 0 ∧ (p₁⁻¹).toReal + (p₂⁻¹).toReal = (r⁻¹).toReal := by
  have hp₁' : p₁⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hp₁).ne'
  have hp₂' : p₂⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hp₂).ne'
  refine ⟨?_, ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨hp₁', hp₂'⟩),
    by simp [ENNReal.toReal_add hp₁' hp₂']⟩
  rw [ENNReal.one_le_inv, ← ENNReal.ofReal_toReal hp₁', ← ENNReal.ofReal_toReal hp₂',
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_one.2 h12

/-- Three-factor Hölder inequality on a finite probability space for `1/p₁ + 1/p₂ + 1/p₃ ≤ 1`. -/
theorem avg_mul₃_le_probLpNorm {𝕜 : Type*} [NonUnitalNormedRing 𝕜]
    (f₁ f₂ f₃ : X → 𝕜) {p₁ p₂ p₃ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hp₃ : 1 ≤ p₃)
    (h : (p₁⁻¹).toReal + (p₂⁻¹).toReal + (p₃⁻¹).toReal ≤ 1) :
    (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ‖f₁ x * f₂ x * f₃ x‖ ≤
      probLpNorm f₁ p₁ * probLpNorm f₂ p₂ * probLpNorm f₃ p₃ := by
  obtain ⟨hr1, hr0, hrinv⟩ := pair_holder_exponent hp₁ hp₂
    (by linarith [ENNReal.toReal_nonneg (a := p₃⁻¹)])
  exact (avg_mul_le_probLpNorm (f₁ * f₂) f₃ hr1 hp₃ (by linarith)).trans
    (mul_le_mul_of_nonneg_right (probLpNorm_mul_le_of_inv_add_eq f₁ f₂
      (zero_lt_one.trans_le hp₁).ne' (zero_lt_one.trans_le hp₂).ne' hr0 hrinv)
      (probLpNorm_nonneg f₃ p₃))

/-- Real-valued three-factor Hölder inequality without norms for `1/p₁ + 1/p₂ + 1/p₃ ≤ 1`. -/
theorem avg_mul₃_le_probLpNorm_real (f₁ f₂ f₃ : X → ℝ) {p₁ p₂ p₃ : ℝ≥0∞}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hp₃ : 1 ≤ p₃)
    (h : (p₁⁻¹).toReal + (p₂⁻¹).toReal + (p₃⁻¹).toReal ≤ 1) :
    (Fintype.card X : ℝ)⁻¹ * ∑ x : X, f₁ x * f₂ x * f₃ x ≤
      probLpNorm f₁ p₁ * probLpNorm f₂ p₂ * probLpNorm f₃ p₃ :=
  (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ ↦ le_abs_self (f₁ x * f₂ x * f₃ x)) (by positivity)).trans
    (avg_mul₃_le_probLpNorm f₁ f₂ f₃ hp₁ hp₂ hp₃ h)

/-- Four-factor Hölder inequality on a finite probability space for
`1/p₁ + 1/p₂ + 1/p₃ + 1/p₄ ≤ 1`. -/
theorem avg_mul₄_le_probLpNorm {𝕜 : Type*} [NonUnitalNormedRing 𝕜]
    (f₁ f₂ f₃ f₄ : X → 𝕜) {p₁ p₂ p₃ p₄ : ℝ≥0∞}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hp₃ : 1 ≤ p₃) (hp₄ : 1 ≤ p₄)
    (h : (p₁⁻¹).toReal + (p₂⁻¹).toReal + (p₃⁻¹).toReal + (p₄⁻¹).toReal ≤ 1) :
    (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ‖f₁ x * f₂ x * f₃ x * f₄ x‖ ≤
      probLpNorm f₁ p₁ * probLpNorm f₂ p₂ * probLpNorm f₃ p₃ * probLpNorm f₄ p₄ := by
  obtain ⟨hr1, hr0, hrinv⟩ := pair_holder_exponent hp₁ hp₂
    (by linarith [ENNReal.toReal_nonneg (a := p₃⁻¹), ENNReal.toReal_nonneg (a := p₄⁻¹)])
  exact (avg_mul₃_le_probLpNorm (f₁ * f₂) f₃ f₄ hr1 hp₃ hp₄ (by linarith)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (probLpNorm_mul_le_of_inv_add_eq f₁ f₂
      (zero_lt_one.trans_le hp₁).ne' (zero_lt_one.trans_le hp₂).ne' hr0 hrinv)
      (probLpNorm_nonneg f₃ p₃)) (probLpNorm_nonneg f₄ p₄))

/-- Real-valued four-factor Hölder inequality without norms for
`1/p₁ + 1/p₂ + 1/p₃ + 1/p₄ ≤ 1`. -/
theorem avg_mul₄_le_probLpNorm_real (f₁ f₂ f₃ f₄ : X → ℝ) {p₁ p₂ p₃ p₄ : ℝ≥0∞}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hp₃ : 1 ≤ p₃) (hp₄ : 1 ≤ p₄)
    (h : (p₁⁻¹).toReal + (p₂⁻¹).toReal + (p₃⁻¹).toReal + (p₄⁻¹).toReal ≤ 1) :
    (Fintype.card X : ℝ)⁻¹ * ∑ x : X, f₁ x * f₂ x * f₃ x * f₄ x ≤
      probLpNorm f₁ p₁ * probLpNorm f₂ p₂ * probLpNorm f₃ p₃ * probLpNorm f₄ p₄ :=
  (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ ↦ le_abs_self (f₁ x * f₂ x * f₃ x * f₄ x)) (by positivity)).trans
    (avg_mul₄_le_probLpNorm f₁ f₂ f₃ f₄ hp₁ hp₂ hp₃ hp₄ h)

/-- Finite probability space $L^q$–$L^{q'}$ duality: if every pairing against `h : X → ℂ`
is bounded by `C * probLpNorm h q'`, then `probLpNorm g q ≤ C`. -/
theorem probLpNorm_le_of_forall_avg_mul_le (g : X → ℂ)
    {q q' : ℝ≥0∞} [ENNReal.HolderConjugate q q'] {C : ℝ} (hC : 0 ≤ C)
    (hpair : ∀ h : X → ℂ,
      ‖(Fintype.card X : ℂ)⁻¹ * ∑ x : X, g x * h x‖ ≤ C * probLpNorm h q') :
    probLpNorm g q ≤ C := by
  let _ : MeasurableSpace X := ⊤
  have hg : MemLp g q (normCountingMeasure X) :=
    memLp_iff.2 (eLpNorm_normCountingMeasure_ne_top g q).lt_top
  have hduality : eLpNorm g q (normCountingMeasure X) ≤ ENNReal.ofReal C := by
    refine hg.eLpNorm_le_of_forall_enorm_integral_mul_le (q' := q') fun h _ ↦ ?_
    rw [integral_fintype (f := fun x ↦ g x * h x) (μ := normCountingMeasure X) Integrable.of_finite]
    have hsum : (∑ x : X, (normCountingMeasure X).real {x} • (g x * h x)) =
        (Fintype.card X : ℂ)⁻¹ * ∑ x : X, g x * h x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [Measure.real, normCountingMeasure_apply,
          Measure.count_singleton' MeasurableSet.of_discrete, mul_one, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [hsum, ← ofReal_norm, ← ofReal_probLpNorm (⇑h) q', ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hpair h)
  simpa [probLpNorm, ENNReal.toReal_ofReal hC] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hduality

end HolderAndDuality

/-! ### 3. Analytic Family and Multilinear Riesz–Thorin Complex Interpolation -/

section MultilinearRieszThorin

private def rtPowSign (w c : ℂ) : ℂ := c / (‖c‖ : ℂ) * Complex.exp (w * (Real.log ‖c‖ : ℂ))

private def rtSlope (a₀ a₁ θ : ℝ) : ℝ := (a₁ - a₀) / ((1 - θ) * a₀ + θ * a₁)

private def rtExpo (a₀ a₁ θ : ℝ) (z : ℂ) : ℂ := 1 + (z - θ) * (rtSlope a₀ a₁ θ : ℂ)

private theorem rtPowSign_one (c : ℂ) : rtPowSign 1 c = c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [rtPowSign]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [rtPowSign, one_mul, ← Complex.ofReal_exp, Real.exp_log hpos,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hpos.ne')]

private theorem norm_rtPowSign_le (w c : ℂ) : ‖rtPowSign w c‖ ≤ ‖c‖ ^ w.re := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [rtPowSign, Real.rpow_nonneg]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [rtPowSign, norm_mul, norm_div, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, div_self hpos.ne', one_mul, Real.rpow_def_of_pos hpos]
    simp [mul_comm]

private theorem norm_rtPowSign_rtExpo_le {a₀ a₁ θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1) (c : ℂ) :
    ‖rtPowSign (rtExpo a₀ a₁ θ z) c‖ ≤ Real.exp ((1 + |rtSlope a₀ a₁ θ|) * |Real.log ‖c‖|) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [rtPowSign]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [rtPowSign, norm_mul, norm_div, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, div_self hpos.ne', one_mul]
    refine Real.exp_le_exp.2 ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      rtExpo, Complex.add_re, Complex.one_re, Complex.sub_re]
    have h1 : |z.re - θ| ≤ 1 := abs_le.2 ⟨by linarith [hz.1, hθ.2], by linarith [hz.2, hθ.1]⟩
    have h2 : |1 + (z.re - θ) * rtSlope a₀ a₁ θ| ≤ 1 + |rtSlope a₀ a₁ θ| :=
      calc |1 + (z.re - θ) * rtSlope a₀ a₁ θ|
          ≤ |(1 : ℝ)| + |(z.re - θ) * rtSlope a₀ a₁ θ| := abs_add_le _ _
        _ ≤ 1 + 1 * |rtSlope a₀ a₁ θ| := by rw [abs_one, abs_mul]; gcongr
        _ = 1 + |rtSlope a₀ a₁ θ| := by ring
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)))

private theorem re_rtExpo_props {a₀ a₁ θ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (rtExpo a₀ a₁ θ z).re ∧
    (rtExpo a₀ a₁ θ z).re * ((1 - θ) * a₀ + θ * a₁) = (1 - z.re) * a₀ + z.re * a₁ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hmul : (rtExpo a₀ a₁ θ z).re * ((1 - θ) * a₀ + θ * a₁) = (1 - z.re) * a₀ + z.re * a₁ := by
    simp only [rtExpo, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, rtSlope]
    rcases eq_or_ne ((1 - θ) * a₀ + θ * a₁) 0 with ha | ha
    · obtain ⟨rfl, rfl⟩ : a₀ = 0 ∧ a₁ = 0 :=
        ⟨by nlinarith [mul_nonneg (sub_pos.2 hθ1).le ha₀, mul_nonneg hθ0.le ha₁],
         by nlinarith [mul_nonneg (sub_pos.2 hθ1).le ha₀, mul_nonneg hθ0.le ha₁]⟩
      simp
    · rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ ha]; ring
  refine ⟨?_, hmul⟩
  have ha : 0 ≤ (1 - θ) * a₀ + θ * a₁ := by have := sub_pos.2 hθ1; positivity
  rcases ha.eq_or_lt with ha | ha
  · obtain ⟨rfl, rfl⟩ : a₀ = 0 ∧ a₁ = 0 :=
      ⟨by nlinarith [mul_nonneg (sub_pos.2 hθ1).le ha₀, mul_nonneg hθ0.le ha₁],
       by nlinarith [mul_nonneg (sub_pos.2 hθ1).le ha₀, mul_nonneg hθ0.le ha₁]⟩
    simp [rtExpo, rtSlope]
  · have : 0 ≤ (1 - z.re) * a₀ + z.re * a₁ := by
      have := hz.1; have := sub_nonneg.2 hz.2; positivity
    nlinarith

private theorem differentiable_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) : Differentiable ℂ (fun z ↦ ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [show (fun z ↦ ∏ i ∈ insert a t, f i z) = fun z ↦ f a z * ∏ i ∈ t, f i z from
      funext fun z ↦ Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem probLpNorm_rtPowSign_le_one {X : Type*} [Fintype X]
    {p₀ p₁ p s : ℝ≥0∞} (hp : 1 ≤ p) (hs : 1 ≤ s) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hexp : (p⁻¹).toReal = (1 - θ) * (p₀⁻¹).toReal + θ * (p₁⁻¹).toReal)
    {g : X → ℂ} (hg : probLpNorm g p ≤ 1) {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1)
    (hs_eq : (1 - z.re) * (p₀⁻¹).toReal + z.re * (p₁⁻¹).toReal = (s⁻¹).toReal) :
    probLpNorm (fun x ↦ rtPowSign (rtExpo (p₀⁻¹).toReal (p₁⁻¹).toReal θ z) (g x)) s ≤ 1 := by
  let _ : MeasurableSpace X := ⊤
  set w : ℂ := rtExpo (p₀⁻¹).toReal (p₁⁻¹).toReal θ z
  obtain ⟨hw, hmul⟩ := re_rtExpo_props ENNReal.toReal_nonneg ENNReal.toReal_nonneg hθ hz
  have hinv_eq : s⁻¹ = ENNReal.ofReal w.re * p⁻¹ := by
    rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hs).ne'),
      ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hp).ne'),
      ← ENNReal.ofReal_mul hw, hexp, hmul, hs_eq]
  have hge : eLpNorm g p (normCountingMeasure X) ≤ 1 := by
    rw [← ofReal_probLpNorm g p]; exact ENNReal.ofReal_le_one.2 hg
  simpa [probLpNorm] using ENNReal.toReal_mono ENNReal.one_ne_top
    ((TauCeti.eLpNorm_le_eLpNorm_rpow hw .of_discrete hinv_eq
      (ae_of_all _ fun x ↦ norm_rtPowSign_le w (g x))).trans (ENNReal.rpow_le_one hge hw))

private theorem multilinear_rieszThorin_finite_unit
    {m : ℕ} {X : Fin m → Type*} [∀ i, Fintype (X i)]
    (Λ : MultilinearMap (RingHom.id ℂ) (fun i ↦ X i → ℂ) ℂ)
    {p₀ p₁ p : Fin m → ℝ≥0∞} (hp₀ : ∀ i, 1 ≤ p₀ i) (hp₁ : ∀ i, 1 ≤ p₁ i) (hp : ∀ i, 1 ≤ p i)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hexp : ∀ i, (p i)⁻¹.toReal = (1 - θ) * (p₀ i)⁻¹.toReal + θ * (p₁ i)⁻¹.toReal)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h0 : ∀ f, ‖Λ f‖ ≤ M₀ * ∏ i, probLpNorm (f i) (p₀ i))
    (h1 : ∀ f, ‖Λ f‖ ≤ M₁ * ∏ i, probLpNorm (f i) (p₁ i))
    {g : ∀ i, X i → ℂ} (hg : ∀ i, probLpNorm (g i) (p i) ≤ 1) :
    ‖Λ g‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ := by
  classical
  let E : Fin m → ℂ → ℂ := fun i ↦ rtExpo ((p₀ i)⁻¹).toReal ((p₁ i)⁻¹).toReal θ
  let G : ℂ → ∀ i, X i → ℂ := fun z i x ↦ rtPowSign (E i z) (g i x)
  let Φ : ℂ → ℂ := fun z ↦ Λ (G z)
  have hΦ_sum : ∀ z : ℂ, Φ z = ∑ x : ∀ i, X i,
      (∏ i, rtPowSign (E i z) (g i (x i))) * Λ (fun i ↦ Pi.single (x i) (1 : ℂ)) := fun z ↦ by
    have hGz : G z = fun i ↦ ∑ a ∈ (Finset.univ : Finset (X i)),
        G z i a • Pi.single a (1 : ℂ) := by ext i b; simp [Finset.sum_apply, Pi.single_apply]
    change Λ (G z) = _; rw [hGz, Λ.map_sum_finset, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun x _ ↦ by
      simp only [Λ.map_smul_univ, RingHom.id_apply, smul_eq_mul, G]
  have hdiff : Differentiable ℂ Φ := by
    rw [show Φ = fun z ↦ ∑ x : ∀ i, X i,
      (∏ i, rtPowSign (E i z) (g i (x i))) * Λ (fun i ↦ Pi.single (x i) (1 : ℂ)) from
      funext hΦ_sum]
    refine Differentiable.fun_sum fun x _ ↦ Differentiable.mul ?_ (differentiable_const _)
    exact differentiable_finset_prod Finset.univ (fun i z ↦ rtPowSign (E i z) (g i (x i)))
      fun i _ ↦ by simp only [rtPowSign, E, rtExpo]; fun_prop
  have hbdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ x : ∀ i, X i,
      (∏ i, Real.exp ((1 + |rtSlope ((p₀ i)⁻¹).toReal ((p₁ i)⁻¹).toReal θ|) *
        |Real.log ‖g i (x i)‖|)) * ‖Λ (fun i ↦ Pi.single (x i) (1 : ℂ))‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change ‖Φ z‖ ≤ _; rw [hΦ_sum z]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [norm_mul, norm_prod]; gcongr; exact norm_rtPowSign_rtExpo_le hθ hz (g _ _)
  have hb₀ : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖Φ z‖ ≤ M₀ := fun z hz ↦ by
    have hzr : z.re = 0 := hz
    have hprod : ∏ i, probLpNorm (G z i) (p₀ i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ probLpNorm_nonneg _ _) fun i _ ↦
        probLpNorm_rtPowSign_le_one (hp i) (hp₀ i) hθ (hexp i) (hg i)
          (by simp [hzr]) (by simp [hzr])
    exact (h0 (G z)).trans (by simpa using mul_le_mul_of_nonneg_left hprod hM₀)
  have hb₁ : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖Φ z‖ ≤ M₁ := fun z hz ↦ by
    have hzr : z.re = 1 := hz
    have hprod : ∏ i, probLpNorm (G z i) (p₁ i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ probLpNorm_nonneg _ _) fun i _ ↦
        probLpNorm_rtPowSign_le_one (hp i) (hp₁ i) hθ (hexp i) (hg i)
          (by simp [hzr]) (by simp [hzr])
    exact (h1 (G z)).trans (by simpa using mul_le_mul_of_nonneg_left hprod hM₁)
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (z := (θ : ℂ)) zero_lt_one
    (by simp [Complex.HadamardThreeLines.verticalClosedStrip, hθ.1.le, hθ.2.le])
    hdiff.diffContOnCl hbdd hb₀ hb₁
  simpa [Φ, show G θ = g by ext i x; simp [G, E, rtExpo, rtPowSign_one]] using key

/-- **Multilinear Riesz–Thorin complex interpolation on finite probability spaces.**
Covers all exponents `1 ≤ p₀ i, p₁ i, p i ≤ ∞` (including `∞`) and all `θ ∈ [0, 1]`. -/
theorem multilinear_rieszThorin_finite
    {m : ℕ} {X : Fin m → Type*} [∀ i, Fintype (X i)]
    (Λ : MultilinearMap (RingHom.id ℂ) (fun i ↦ X i → ℂ) ℂ)
    {p₀ p₁ p : Fin m → ℝ≥0∞}
    (hp₀ : ∀ i, 1 ≤ p₀ i) (hp₁ : ∀ i, 1 ≤ p₁ i) (hp : ∀ i, 1 ≤ p i)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hexp : ∀ i, (p i)⁻¹.toReal = (1 - θ) * (p₀ i)⁻¹.toReal + θ * (p₁ i)⁻¹.toReal)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h0 : ∀ f, ‖Λ f‖ ≤ M₀ * ∏ i, probLpNorm (f i) (p₀ i))
    (h1 : ∀ f, ‖Λ f‖ ≤ M₁ * ∏ i, probLpNorm (f i) (p₁ i)) :
    ∀ f, ‖Λ f‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ∏ i, probLpNorm (f i) (p i) := by
  intro f
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · have hp_eq : p = p₀ := funext fun i ↦ by
      have hi := hexp i; simp only [sub_zero, one_mul, zero_mul, add_zero] at hi
      rw [← inv_ofReal_toReal_inv (hp i), hi, inv_ofReal_toReal_inv (hp₀ i)]
    subst hp_eq; simpa using h0 f
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
  · have hp_eq : p = p₁ := funext fun i ↦ by
      have hi := hexp i; simp only [sub_self, zero_mul, one_mul, zero_add] at hi
      rw [← inv_ofReal_toReal_inv (hp i), hi, inv_ofReal_toReal_inv (hp₁ i)]
    subst hp_eq; simpa using h1 f
  by_cases hzero : ∃ i, probLpNorm (f i) (p i) = 0
  · obtain ⟨i, hi⟩ := hzero
    rw [Λ.map_coord_zero i ((probLpNorm_eq_zero_iff (zero_lt_one.trans_le (hp i)).ne').1 hi),
      norm_zero]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hM₀ _) (Real.rpow_nonneg hM₁ _))
      (Finset.prod_nonneg fun j _ ↦ probLpNorm_nonneg _ _)
  · push Not at hzero
    have hpos : ∀ i, 0 < probLpNorm (f i) (p i) := fun i ↦
      (probLpNorm_nonneg _ _).lt_of_ne' (hzero i)
    let c : Fin m → ℂ := fun i ↦ ((probLpNorm (f i) (p i))⁻¹ : ℂ)
    let g : ∀ i, X i → ℂ := fun i ↦ c i • f i
    have hc : ∀ i, ‖c i‖ = (probLpNorm (f i) (p i))⁻¹ := fun i ↦ by
      simp [c, Real.norm_of_nonneg (probLpNorm_nonneg _ _)]
    have hg : ∀ i, probLpNorm (g i) (p i) ≤ 1 := fun i ↦ by
      rw [probLpNorm_smul, hc i, inv_mul_cancel₀ (hpos i).ne']
    have key := multilinear_rieszThorin_finite_unit Λ hp₀ hp₁ hp ⟨hθ0, hθ1⟩ hexp hM₀ hM₁ h0 h1 hg
    have hscale : ‖Λ g‖ = (∏ i, probLpNorm (f i) (p i))⁻¹ * ‖Λ f‖ := by
      change ‖Λ (fun i ↦ c i • f i)‖ = _
      simp only [Λ.map_smul_univ, RingHom.id_apply, smul_eq_mul, norm_mul, norm_prod]
      congr 1; rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun i _ ↦ hc i
    rw [hscale] at key
    rwa [inv_mul_le_iff₀ (Finset.prod_pos fun i _ ↦ hpos i), mul_comm (∏ i, _)] at key

/-- Real nonnegative-kernel specialization of multilinear Riesz–Thorin complex interpolation on
finite probability spaces. -/
theorem kernel_multilinear_rieszThorin_finite
    {m : ℕ} {X : Fin m → Type*} [∀ i, Fintype (X i)]
    (K : (∀ i, X i) → ℝ) (hK : ∀ x, 0 ≤ K x)
    {p₀ p₁ p : Fin m → ℝ≥0∞}
    (hp₀ : ∀ i, 1 ≤ p₀ i) (hp₁ : ∀ i, 1 ≤ p₁ i) (hp : ∀ i, 1 ≤ p i)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hexp : ∀ i, (p i)⁻¹.toReal = (1 - θ) * (p₀ i)⁻¹.toReal + θ * (p₁ i)⁻¹.toReal)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h0 : ∀ f : ∀ i, X i → ℝ, (∀ i x, 0 ≤ f i x) →
      ∑ x : ∀ i, X i, K x * ∏ i, f i (x i) ≤ M₀ * ∏ i, probLpNorm (f i) (p₀ i))
    (h1 : ∀ f : ∀ i, X i → ℝ, (∀ i x, 0 ≤ f i x) →
      ∑ x : ∀ i, X i, K x * ∏ i, f i (x i) ≤ M₁ * ∏ i, probLpNorm (f i) (p₁ i)) :
    ∀ f : ∀ i, X i → ℝ, (∀ i x, 0 ≤ f i x) →
      ∑ x : ∀ i, X i, K x * ∏ i, f i (x i) ≤
        M₀ ^ (1 - θ) * M₁ ^ θ * ∏ i, probLpNorm (f i) (p i) := by
  let Λ : MultilinearMap (RingHom.id ℂ) (fun i ↦ X i → ℂ) ℂ :=
    { toFun := fun g ↦ ∑ x : ∀ i, X i, (K x : ℂ) * ∏ i, g i (x i)
      map_update_add' := fun g i u v ↦ by
        classical
        simp only [← Finset.sum_add_distrib, ← mul_add]
        refine Finset.sum_congr rfl fun x _ ↦ congrArg _ ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hr : ∀ w : X i → ℂ, ∏ j ∈ Finset.univ.erase i, Function.update g i w j (x j) =
            ∏ j ∈ Finset.univ.erase i, g j (x j) := fun w ↦ Finset.prod_congr rfl fun j hj ↦ by
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        simp only [Function.update_self, Pi.add_apply, hr, add_mul]
      map_update_smul' := fun g i c u ↦ by
        classical
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hr : ∀ w : X i → ℂ, ∏ j ∈ Finset.univ.erase i, Function.update g i w j (x j) =
            ∏ j ∈ Finset.univ.erase i, g j (x j) := fun w ↦ Finset.prod_congr rfl fun j hj ↦ by
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, hr]; ring }
  have hlift : ∀ {q : Fin m → ℝ≥0∞} {M : ℝ},
      (∀ f : ∀ i, X i → ℝ, (∀ i x, 0 ≤ f i x) →
        ∑ x : ∀ i, X i, K x * ∏ i, f i (x i) ≤ M * ∏ i, probLpNorm (f i) (q i)) →
      ∀ g : ∀ i, X i → ℂ, ‖Λ g‖ ≤ M * ∏ i, probLpNorm (g i) (q i) := fun {q M} hM g ↦
    calc ‖Λ g‖
        ≤ ∑ x : ∀ i, X i, ‖(K x : ℂ) * ∏ i, g i (x i)‖ := norm_sum_le _ _
      _ = ∑ x : ∀ i, X i, K x * ∏ i, ‖g i (x i)‖ := Finset.sum_congr rfl fun x _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK x), norm_prod]
      _ ≤ M * ∏ i, probLpNorm (fun y ↦ ‖g i y‖) (q i) := hM _ (fun _ _ ↦ norm_nonneg _)
      _ = M * ∏ i, probLpNorm (g i) (q i) := by simp [probLpNorm_norm]
  have hinterp := multilinear_rieszThorin_finite Λ hp₀ hp₁ hp hθ hexp hM₀ hM₁ (hlift h0) (hlift h1)
  intro f hf
  let g : ∀ i, X i → ℂ := fun i y ↦ (f i y : ℂ)
  have hnorm_sum : ‖Λ g‖ = ∑ x : ∀ i, X i, K x * ∏ i, f i (x i) := by
    rw [show Λ g = ((∑ x : ∀ i, X i, K x * ∏ i, f i (x i) : ℝ) : ℂ) by simp [Λ, g],
      Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hK x) (Finset.prod_nonneg fun i _ ↦ hf i (x i)))]
  have hgnorm : ∀ i, probLpNorm (g i) (p i) = probLpNorm (f i) (p i) := fun i ↦ by
    rw [← probLpNorm_norm (g i), ← probLpNorm_norm (f i)]; simp [g]
  simpa [hnorm_sum, hgnorm] using hinterp g

/-- Convex-hull multilinear interpolation for a nonnegative kernel on finite probability spaces:
if a uniform constant `M` bounds the multilinear form at every reciprocal-exponent vertex `v ∈ V`,
then the same bound holds at every point `u ∈ convexHull ℝ V`. -/
theorem kernel_multilinear_convexHull_interp
    {m : ℕ} {X : Fin m → Type*} [∀ i, Fintype (X i)]
    (K : (∀ i, X i) → ℝ) (hK : ∀ x, 0 ≤ K x)
    (V : Set (Fin m → ℝ)) (hV : ∀ v ∈ V, ∀ i, v i ∈ Set.Icc (0 : ℝ) 1)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ v ∈ V, ∀ f : ∀ i, X i → ℝ, (∀ i x, 0 ≤ f i x) →
      ∑ x : ∀ i, X i, K x * ∏ i, f i (x i) ≤
        M * ∏ i, probLpNorm (f i) (ENNReal.ofReal (v i))⁻¹)
    {u : Fin m → ℝ} (hu : u ∈ convexHull ℝ V)
    {p : Fin m → ℝ≥0∞} (hp : ∀ i, 1 ≤ p i) (hpu : ∀ i, (p i)⁻¹.toReal = u i) :
    ∀ f : ∀ i, X i → ℝ, (∀ i x, 0 ≤ f i x) →
      ∑ x : ∀ i, X i, K x * ∏ i, f i (x i) ≤ M * ∏ i, probLpNorm (f i) (p i) := by
  let S : Set (Fin m → ℝ) := {w | (∀ i, w i ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ f : ∀ i, X i → ℝ, (∀ i x, 0 ≤ f i x) →
      ∑ x : ∀ i, X i, K x * ∏ i, f i (x i) ≤ M * ∏ i, probLpNorm (f i) (ENNReal.ofReal (w i))⁻¹}
  have hSconv : Convex ℝ S := fun w₀ hw₀ w₁ hw₁ a b ha hb hab ↦ by
    have ha_eq : a = 1 - b := by linarith
    have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have hw_mem : ∀ i, (a • w₀ + b • w₁) i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [(hw₀.1 i).1, (hw₁.1 i).1], by nlinarith [(hw₀.1 i).2, (hw₁.1 i).2]⟩
    refine ⟨hw_mem, fun f hf ↦ ?_⟩
    have key := kernel_multilinear_rieszThorin_finite K hK
      (fun i ↦ one_le_inv_ofReal_of_mem_Icc (hw₀.1 i))
      (fun i ↦ one_le_inv_ofReal_of_mem_Icc (hw₁.1 i))
      (fun i ↦ one_le_inv_ofReal_of_mem_Icc (hw_mem i)) hb_mem
      (fun i ↦ by rw [inv_inv_ofReal_toReal (hw_mem i), inv_inv_ofReal_toReal (hw₀.1 i),
        inv_inv_ofReal_toReal (hw₁.1 i)]; simp [ha_eq])
      hM hM hw₀.2 hw₁.2 f hf
    rwa [rpow_one_sub_mul_rpow_self hM hb_mem] at key
  have hVS : V ⊆ S := fun v hv ↦ ⟨hV v hv, hbound v hv⟩
  have huS : u ∈ S := convexHull_min hVS hSconv hu
  intro f hf
  simpa [fun i ↦ show (ENNReal.ofReal (u i))⁻¹ = p i by
    rw [← hpu i, inv_ofReal_toReal_inv (hp i)]] using huS.2 f hf

end MultilinearRieszThorin

/-! ### 4. Linear Riesz–Thorin and Convex-Hull Interpolation on Finite Probability Spaces -/

section LinearRieszThorin

private theorem inv_conjExponent_toReal_interp {q₀ q₁ q : ℝ≥0∞}
    (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) (hq : 1 ≤ q) {θ : ℝ}
    (hexp : (q⁻¹).toReal = (1 - θ) * (q₀⁻¹).toReal + θ * (q₁⁻¹).toReal) :
    (q.conjExponent⁻¹).toReal =
      (1 - θ) * (q₀.conjExponent⁻¹).toReal + θ * (q₁.conjExponent⁻¹).toReal := by
  have hsub : ∀ {r : ℝ≥0∞}, 1 ≤ r → (r.conjExponent⁻¹).toReal = 1 - (r⁻¹).toReal := fun {r} hr ↦ by
    have hconj := ENNReal.HolderConjugate.conjExponent hr
    have hsum : (r⁻¹).toReal + (r.conjExponent⁻¹).toReal = 1 := by
      rw [← ENNReal.toReal_add (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hr).ne')
        (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hconj.symm.one_le).ne'),
        hconj.inv_add_inv_eq_one, ENNReal.toReal_one]
    linarith
  rw [hsub hq, hsub hq₀, hsub hq₁, hexp]; ring

/-- **Linear Riesz–Thorin complex interpolation on finite probability spaces.**
Covers all exponents `1 ≤ p₀, p₁, p, q₀, q₁, q ≤ ∞` (including `∞`) and all `θ ∈ [0, 1]`. -/
theorem linear_rieszThorin_finite.{u, v}
    {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (T : (X → ℂ) →ₗ[ℂ] (Y → ℂ))
    {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hp : 1 ≤ p)
    (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) (hq : 1 ≤ q)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hexp_p : (p⁻¹).toReal = (1 - θ) * (p₀⁻¹).toReal + θ * (p₁⁻¹).toReal)
    (hexp_q : (q⁻¹).toReal = (1 - θ) * (q₀⁻¹).toReal + θ * (q₁⁻¹).toReal)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h0 : ∀ f, probLpNorm (T f) q₀ ≤ M₀ * probLpNorm f p₀)
    (h1 : ∀ f, probLpNorm (T f) q₁ ≤ M₁ * probLpNorm f p₁) :
    ∀ f, probLpNorm (T f) q ≤ M₀ ^ (1 - θ) * M₁ ^ θ * probLpNorm f p := by
  have hcj₀ := ENNReal.HolderConjugate.conjExponent hq₀
  have hcj₁ := ENNReal.HolderConjugate.conjExponent hq₁
  have hcj := ENNReal.HolderConjugate.conjExponent hq
  let Z : Fin 2 → Type (max u v) | ⟨0, _⟩ => ULift.{v, u} X | ⟨1, _⟩ => ULift.{u, v} Y
  let hZ_fin : ∀ i, Fintype (Z i) | ⟨0, _⟩ => ULift.fintype X | ⟨1, _⟩ => ULift.fintype Y
  let eX : ULift.{v, u} X ≃ X := Equiv.ulift
  let eY : ULift.{u, v} Y ≃ Y := Equiv.ulift
  let Λ : MultilinearMap (RingHom.id ℂ) (fun i : Fin 2 ↦ Z i → ℂ) ℂ :=
    { toFun := fun g ↦
        (Fintype.card Y : ℂ)⁻¹ * ∑ y : Y, T (fun x ↦ g 0 (eX.symm x)) y * g 1 (eY.symm y)
      map_update_add' := fun g i u v ↦ by
        match i with
        | ⟨0, _⟩ =>
          simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm]
          rw [show (fun x ↦ (u + v) (eX.symm x)) = (fun x ↦ u (eX.symm x)) + fun x ↦ v (eX.symm x)
            from rfl, map_add]; simp [add_mul, Finset.sum_add_distrib, mul_add]
        | ⟨1, _⟩ =>
          simp only [Fin.mk_one, Function.update_self, Function.update_of_ne Fin.zero_ne_one]
          simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_update_smul' := fun g i c u ↦ by
        match i with
        | ⟨0, _⟩ =>
          simp only [Fin.zero_eta, Function.update_self,
            Function.update_of_ne Fin.zero_ne_one.symm, RingHom.id_apply, smul_eq_mul]
          rw [show (fun x ↦ (c • u) (eX.symm x)) = c • fun x ↦ u (eX.symm x) from rfl, map_smul]
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
        | ⟨1, _⟩ =>
          simp only [Fin.mk_one, Function.update_self, Function.update_of_ne Fin.zero_ne_one,
            RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by ring }
  have hpair_bound : ∀ {r s : ℝ≥0∞} {M : ℝ} (hs : 1 ≤ s),
      (∀ f, probLpNorm (T f) s ≤ M * probLpNorm f r) →
      ∀ g : ∀ i : Fin 2, Z i → ℂ,
        ‖Λ g‖ ≤ M * ∏ i : Fin 2, probLpNorm (g i) (![r, s.conjExponent] i) := by
    intro r s M hs hT g
    have hcs := ENNReal.HolderConjugate.conjExponent hs
    have hsum_inv : (s⁻¹).toReal + (s.conjExponent⁻¹).toReal ≤ 1 := by
      rw [← ENNReal.toReal_add (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hs).ne')
        (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hcs.symm.one_le).ne'),
        hcs.inv_add_inv_eq_one, ENNReal.toReal_one]
    have h1' : ‖Λ g‖ ≤ (Fintype.card Y : ℝ)⁻¹ *
        ∑ y : Y, ‖T (fun x ↦ g 0 (eX.symm x)) y * g 1 (eY.symm y)‖ := by
      change ‖(Fintype.card Y : ℂ)⁻¹ * _‖ ≤ _
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    have h3' := (h1'.trans (avg_mul_le_probLpNorm
      (T (fun x ↦ g 0 (eX.symm x))) (fun y ↦ g 1 (eY.symm y)) hs hcs.symm.one_le hsum_inv)).trans
      (mul_le_mul_of_nonneg_right (hT _) (probLpNorm_nonneg _ _))
    have hXeq : probLpNorm (fun x ↦ g 0 (eX.symm x)) r = probLpNorm (g 0) r :=
      probLpNorm_comp_equiv eX.symm (g 0) r
    have hYeq : probLpNorm (fun y ↦ g 1 (eY.symm y)) s.conjExponent =
        probLpNorm (g 1) s.conjExponent := probLpNorm_comp_equiv eY.symm (g 1) s.conjExponent
    simpa [Fin.prod_univ_two, hXeq, hYeq, mul_assoc] using h3'
  have hinterp := @multilinear_rieszThorin_finite 2 Z hZ_fin Λ
    ![p₀, q₀.conjExponent] ![p₁, q₁.conjExponent] ![p, q.conjExponent]
    (fun i ↦ by fin_cases i <;> simp [hp₀, hcj₀.symm.one_le])
    (fun i ↦ by fin_cases i <;> simp [hp₁, hcj₁.symm.one_le])
    (fun i ↦ by fin_cases i <;> simp [hp, hcj.symm.one_le])
    θ hθ (fun i ↦ by
      fin_cases i
      · exact hexp_p
      · exact inv_conjExponent_toReal_interp hq₀ hq₁ hq hexp_q)
    M₀ M₁ hM₀ hM₁ (hpair_bound hq₀ h0) (hpair_bound hq₁ h1)
  intro f
  refine probLpNorm_le_of_forall_avg_mul_le (T f) (q := q) (q' := q.conjExponent)
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg hM₀ _) (Real.rpow_nonneg hM₁ _))
      (probLpNorm_nonneg f p)) fun h ↦ ?_
  let g : ∀ i : Fin 2, Z i → ℂ | ⟨0, _⟩ => fun x ↦ f (eX x) | ⟨1, _⟩ => fun y ↦ h (eY y)
  have hg0 : probLpNorm (g 0) p = probLpNorm f p := probLpNorm_comp_equiv eX f p
  have hg1 : probLpNorm (g 1) q.conjExponent = probLpNorm h q.conjExponent :=
    probLpNorm_comp_equiv eY h q.conjExponent
  have hΛg : Λ g = (Fintype.card Y : ℂ)⁻¹ * ∑ y : Y, T f y * h y := by simp [Λ, g]
  simpa [hΛg, Fin.prod_univ_two, hg0, hg1, mul_assoc] using hinterp g

/-- Convex-hull linear Riesz–Thorin interpolation on finite probability spaces:
if `T` satisfies the uniform bound `M` at every reciprocal-exponent pair `(1/p, 1/q) ∈ V`,
then it satisfies the same bound at every `(u, v) ∈ convexHull ℝ V`. -/
theorem linear_convexHull_interp
    {X Y : Type*} [Fintype X] [Fintype Y]
    (T : (X → ℂ) →ₗ[ℂ] (Y → ℂ))
    (V : Set (ℝ × ℝ))
    (hV : ∀ w ∈ V, w.1 ∈ Set.Icc (0 : ℝ) 1 ∧ w.2 ∈ Set.Icc (0 : ℝ) 1)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ w ∈ V, ∀ f : X → ℂ,
      probLpNorm (T f) (ENNReal.ofReal w.2)⁻¹ ≤ M * probLpNorm f (ENNReal.ofReal w.1)⁻¹)
    {u v : ℝ} (huv : (u, v) ∈ convexHull ℝ V)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpu : (p⁻¹).toReal = u) (hqv : (q⁻¹).toReal = v) :
    ∀ f : X → ℂ, probLpNorm (T f) q ≤ M * probLpNorm f p := by
  let S : Set (ℝ × ℝ) := {w | (w.1 ∈ Set.Icc (0 : ℝ) 1 ∧ w.2 ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ f : X → ℂ,
      probLpNorm (T f) (ENNReal.ofReal w.2)⁻¹ ≤ M * probLpNorm f (ENNReal.ofReal w.1)⁻¹}
  have hSconv : Convex ℝ S := fun w₀ hw₀ w₁ hw₁ a b ha hb hab ↦ by
    have ha_eq : a = 1 - b := by linarith
    have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have hw1 : (a • w₀ + b • w₁).1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp; nlinarith [hw₀.1.1.1, hw₁.1.1.1], by dsimp; nlinarith [hw₀.1.1.2, hw₁.1.1.2]⟩
    have hw2 : (a • w₀ + b • w₁).2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp; nlinarith [hw₀.1.2.1, hw₁.1.2.1], by dsimp; nlinarith [hw₀.1.2.2, hw₁.1.2.2]⟩
    refine ⟨⟨hw1, hw2⟩, fun f ↦ ?_⟩
    have key := linear_rieszThorin_finite T
      (one_le_inv_ofReal_of_mem_Icc hw₀.1.1) (one_le_inv_ofReal_of_mem_Icc hw₁.1.1)
      (one_le_inv_ofReal_of_mem_Icc hw1)
      (one_le_inv_ofReal_of_mem_Icc hw₀.1.2) (one_le_inv_ofReal_of_mem_Icc hw₁.1.2)
      (one_le_inv_ofReal_of_mem_Icc hw2) hb_mem
      (by rw [inv_inv_ofReal_toReal hw1, inv_inv_ofReal_toReal hw₀.1.1,
        inv_inv_ofReal_toReal hw₁.1.1]; simp [ha_eq])
      (by rw [inv_inv_ofReal_toReal hw2, inv_inv_ofReal_toReal hw₀.1.2,
        inv_inv_ofReal_toReal hw₁.1.2]; simp [ha_eq])
      hM hM hw₀.2 hw₁.2 f
    rwa [rpow_one_sub_mul_rpow_self hM hb_mem] at key
  have hVS : V ⊆ S := fun w hw ↦ ⟨hV w hw, hbound w hw⟩
  have huvS : (u, v) ∈ S := convexHull_min hVS hSconv huv
  intro f; rw [← inv_ofReal_toReal_inv hp, ← inv_ofReal_toReal_inv hq, hpu, hqv]; exact huvS.2 f

end LinearRieszThorin

/-! ### 5. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive trilinear witness on `ZMod 3`**: the normalized cyclic convolution kernel
`K x = (if x 0 + x 1 + x 2 = 0 then 9⁻¹ else 0)` satisfies the Young convolution estimate
with sharp constant `1` at `(3, 3, 3)` by convex-hull interpolation from the three endpoint
vertices `(1, ∞, ∞)`, `(∞, 1, ∞)`, and `(∞, ∞, 1)`, with equality at constant functions. -/
theorem multilinear_rieszThorin_zmod3_witness :
    let K : (Fin 3 → ZMod 3) → ℝ := fun x ↦ if x 0 + x 1 + x 2 = 0 then (9 : ℝ)⁻¹ else 0
    (∀ f : Fin 3 → ZMod 3 → ℝ, (∀ i a, 0 ≤ f i a) →
      ∑ x : Fin 3 → ZMod 3, K x * ∏ i, f i (x i) ≤ ∏ i, probLpNorm (f i) 3) ∧
    (∑ x : Fin 3 → ZMod 3, K x * ∏ _i : Fin 3, (1 : ℝ) =
      ∏ _i : Fin 3, probLpNorm (fun _ : ZMod 3 ↦ (1 : ℝ)) 3) := by
  intro K
  have hK : ∀ x, 0 ≤ K x := fun x ↦ by dsimp [K]; split_ifs <;> positivity
  have hcard_fib : ∀ (k : Fin 3) (a : ZMod 3),
      (Finset.univ.filter fun x : Fin 3 → ZMod 3 ↦ x k = a ∧ x 0 + x 1 + x 2 = 0).card = 3 := by
    intro k a; fin_cases k <;> fin_cases a <;> decide
  have hsum_coord : ∀ (k : Fin 3) (f : Fin 3 → ZMod 3 → ℝ), (∀ i a, 0 ≤ f i a) →
      ∑ x : Fin 3 → ZMod 3, K x * ∏ i, f i (x i) ≤
        probLpNorm (f k) 1 * ∏ i ∈ Finset.univ.erase k, probLpNorm (f i) ∞ := fun k f hf ↦ by
    have hpt : ∀ x : Fin 3 → ZMod 3, K x * ∏ i, f i (x i) ≤
        K x * f k (x k) * ∏ i ∈ Finset.univ.erase k, probLpNorm (f i) ∞ := fun x ↦ by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hf k (x k))) (hK x)
      exact Finset.prod_le_prod₀ (fun i _ ↦ hf i (x i)) fun i _ ↦ by
        simpa [Real.norm_of_nonneg (hf i (x i))] using norm_le_probLpNorm_top (f i) (x i)
    refine (Finset.sum_le_sum fun x _ ↦ hpt x).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ ↦ probLpNorm_nonneg _ _)
    rw [probLpNorm_one_eq_avg, show (Fintype.card (ZMod 3) : ℝ) = 3 by simp]
    have hfib : ∑ x : Fin 3 → ZMod 3, K x * f k (x k) = (3 : ℝ)⁻¹ * ∑ a : ZMod 3, f k a := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin 3 → ZMod 3 ↦ x k)
        (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hfilt : ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → ZMod 3 ↦ x k = a), K x * f k (x k) =
          ∑ _x ∈ Finset.univ.filter (fun x : Fin 3 → ZMod 3 ↦ x k = a ∧ x 0 + x 1 + x 2 = 0),
            (9 : ℝ)⁻¹ * f k a := by
        rw [Finset.sum_filter, Finset.sum_filter]
        exact Finset.sum_congr rfl fun x _ ↦ by
          by_cases h1 : x k = a <;> by_cases h2 : x 0 + x 1 + x 2 = 0 <;> simp [K, h1, h2]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, hcard_fib k a]; norm_num; ring
    rw [hfib]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun a _ ↦ by rw [Real.norm_of_nonneg (hf k a)]) (by positivity)
  let e : Fin 3 → Fin 3 → ℝ := fun k i ↦ if i = k then 1 else 0
  let V : Set (Fin 3 → ℝ) := {e 0, e 1, e 2}
  have hV : ∀ v ∈ V, ∀ i, v i ∈ Set.Icc (0 : ℝ) 1 := fun v hv i ↦ by
    rcases hv with rfl | rfl | rfl <;> fin_cases i <;> simp [e]
  have hbound : ∀ v ∈ V, ∀ f : Fin 3 → ZMod 3 → ℝ, (∀ i a, 0 ≤ f i a) →
      ∑ x : Fin 3 → ZMod 3, K x * ∏ i, f i (x i) ≤
        1 * ∏ i, probLpNorm (f i) (ENNReal.ofReal (v i))⁻¹ := fun v hv f hf ↦ by
    rw [one_mul]
    have hvertex : ∀ k : Fin 3,
        ∑ x : Fin 3 → ZMod 3, K x * ∏ i, f i (x i) ≤
          ∏ i, probLpNorm (f i) (ENNReal.ofReal (e k i))⁻¹ := fun k ↦ by
      refine (hsum_coord k f hf).trans_eq ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      congr 1
      · simp [e]
      · exact Finset.prod_congr rfl fun i hi ↦ by simp [e, Finset.ne_of_mem_erase hi]
    rcases hv with rfl | rfl | rfl <;> exact hvertex _
  have hu : (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) ∈ convexHull ℝ V := by
    have hv0 : e 0 ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hv1 : e 1 ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hv2 : e 2 ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have h01 := convex_convexHull ℝ V hv0 hv1 (a := (2 : ℝ)⁻¹) (b := (2 : ℝ)⁻¹)
      (by positivity) (by positivity) (by norm_num)
    have h012 := convex_convexHull ℝ V h01 hv2 (a := (2 / 3 : ℝ)) (b := (1 / 3 : ℝ))
      (by positivity) (by positivity) (by norm_num)
    convert h012 using 1; ext i; fin_cases i <;> simp [e] <;> ring
  constructor
  · intro f hf
    simpa using kernel_multilinear_convexHull_interp K hK V hV zero_le_one hbound hu
      (fun _ ↦ by norm_num) (fun _ ↦ by rw [ENNReal.toReal_inv]; norm_num) f hf
  · have hconst : probLpNorm (fun _ : ZMod 3 ↦ (1 : ℝ)) 3 = 1 := by
      rw [probLpNorm_const (1 : ℝ) (by norm_num), norm_one]
    simp only [Finset.prod_const_one, mul_one, hconst]
    have hcount : (Finset.univ.filter fun x : Fin 3 → ZMod 3 ↦ x 0 + x 1 + x 2 = 0).card = 9 := by
      decide
    rw [show ∑ x : Fin 3 → ZMod 3, K x =
      ∑ _x ∈ Finset.univ.filter (fun x : Fin 3 → ZMod 3 ↦ x 0 + x 1 + x 2 = 0), (9 : ℝ)⁻¹ by
      rw [Finset.sum_filter], Finset.sum_const, nsmul_eq_mul, hcount]
    norm_num

/-- **Exact sharpness witness on `Fin 2`**: for the rank-1 projection `T f _ = f 0` on `Fin 2`,
`T` has sharp endpoint bounds `M₀ = 2` on `L¹ → L¹` and `M₁ = 1` on `L^∞ → L^∞`, and for every
`θ ∈ [0, 1]` the interpolated bound `2 ^ (1 - θ) * 1 ^ θ` is attained with equality by the
single-point indicator at `0`. -/
theorem linear_rieszThorin_fin2_sharp (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    let T : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun f _ ↦ f 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let p : ℝ≥0∞ := (ENNReal.ofReal (1 - θ))⁻¹
    let f₀ : Fin 2 → ℂ := fun x ↦ if x = 0 then 1 else 0
    (∀ f, probLpNorm (T f) p ≤ (2 : ℝ) ^ (1 - θ) * (1 : ℝ) ^ θ * probLpNorm f p) ∧
    probLpNorm (T f₀) p = (2 : ℝ) ^ (1 - θ) * (1 : ℝ) ^ θ * probLpNorm f₀ p := by
  intro T p f₀
  have hmem : 1 - θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hp1 : 1 ≤ p := one_le_inv_ofReal_of_mem_Icc hmem
  have hp_inv : (p⁻¹).toReal = (1 - θ) * ((1 : ℝ≥0∞)⁻¹).toReal + θ * ((∞ : ℝ≥0∞)⁻¹).toReal := by
    rw [inv_inv_ofReal_toReal hmem]; simp
  have h0 : ∀ f, probLpNorm (T f) 1 ≤ (2 : ℝ) * probLpNorm f 1 := fun f ↦ by
    change probLpNorm (fun _ : Fin 2 ↦ f 0) 1 ≤ 2 * probLpNorm f 1
    rw [probLpNorm_const (f 0) one_ne_zero, probLpNorm_one_eq_avg, Fin.sum_univ_two]
    simp only [Fintype.card_fin, Nat.cast_ofNat]; linarith [norm_nonneg (f 1)]
  have h1 : ∀ f, probLpNorm (T f) ∞ ≤ (1 : ℝ) * probLpNorm f ∞ := fun f ↦ by
    change probLpNorm (fun _ : Fin 2 ↦ f 0) ∞ ≤ 1 * probLpNorm f ∞
    rw [one_mul, probLpNorm_const (f 0) ENNReal.top_ne_zero]; exact norm_le_probLpNorm_top f 0
  refine ⟨linear_rieszThorin_finite T le_rfl le_top hp1 le_rfl le_top hp1 hθ hp_inv hp_inv
    (by norm_num) zero_le_one h0 h1, ?_⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hTf₀ : probLpNorm (T f₀) p = 1 := by
    change probLpNorm (fun _ : Fin 2 ↦ f₀ 0) p = 1; rw [probLpNorm_const _ hp0]; simp [f₀]
  have hf₀ : probLpNorm f₀ p = (2 : ℝ) ^ (-(1 - θ)) := by
    have hnorm : probLpNorm f₀ p = probLpNorm (fun x : Fin 2 ↦ if x = 0 then (1 : ℝ) else 0) p := by
      rw [← probLpNorm_norm f₀, ← probLpNorm_norm (fun x : Fin 2 ↦ if x = 0 then (1 : ℝ) else 0)]
      congr 1; ext x; by_cases hx : x = 0 <;> simp [f₀, hx]
    rw [hnorm, probLpNorm_single (0 : Fin 2) hp0, inv_inv_ofReal_toReal hmem]; simp
  rw [hTf₀, hf₀, Real.one_rpow, mul_one, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]

end Witnesses

end MeasureTheory


