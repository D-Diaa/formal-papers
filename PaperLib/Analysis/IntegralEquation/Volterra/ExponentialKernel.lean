module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential–Polynomial and Weakly Singular Volterra Convolution Inequalities

This module establishes real-variable convolution inequalities for
exponentially damped kernels and weakly singular power-law kernels on `[0, ∞)`:

1. **Exponential–polynomial convolution (`MeasureTheory.integral_exp_neg_mul_one_add_rpow_le`)**:
   For `c > 0`, `α ∈ ℝ`, and `t ≥ 0`,
   `∫ s in (0 : ℝ)..t, exp (-c * (t - s)) * (1 + s) ^ (-α) ≤ C(c, α) * (1 + t) ^ (-α)`.
2. **Weakly singular fractional memory convolution (`MeasureTheory.fracMemoryKernelIntegral`)**:
   For `γ ∈ (0, 1)`, `β > 0` (`β ≠ 1`), and `τ ≥ 0`,
   `∫ s in (0 : ℝ)..τ, (τ - s) ^ (-γ) * (1 + s) ^ (-β)` is bounded by
   `C(γ, β) * (1 + τ) ^ (-γ)` when `β > 1` and by `C(γ, β) * (1 + τ) ^ (1 - γ - β)` when
   `0 < β < 1`.
3. **Iterated exponential–fractional Volterra convolution
   (`MeasureTheory.iteratedExpFracMemoryIntegral`)**:
   Combining the two bounds yields explicit decay bounds for
   `∫ τ in (0 : ℝ)..t, exp (-c * (t - τ)) * (∫ s in (0 : ℝ)..τ, (τ - s) ^ (-γ) * (1 + s) ^ (-β))`
   both for `β > 1` (`O((1 + t) ^ (-γ))`) and `0 < β < 1` (`O((1 + t) ^ (1 - γ - β))`).
4. **Polynomial–exponential absorption (`MeasureTheory.one_add_rpow_mul_exp_neg_le`)**:
   For `0 ≤ γ ≤ 1`, `c > 0`, and `t ≥ 0`, `(1 + t) ^ γ * exp (-c * t) ≤ 1 + c⁻¹`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace MeasureTheory

open Set Filter
open scoped Topology

private theorem intervalIntegral_le_of_nonneg_of_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, 0 ≤ f x) (hg : IntervalIntegrable g volume a b)
    (hle : ∀ x ∈ Icc a b, f x ≤ g x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine integral_mono_of_nonneg ?_ hg.1 ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx ↦ ?_)
    exact hf x ⟨hx.1.le, hx.2⟩
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx ↦ ?_)
    exact hle x ⟨hx.1.le, hx.2⟩

private theorem mul_exp_neg_le_inv {c t : ℝ} (hc : 0 < c) :
    t * Real.exp (-c * t) ≤ c⁻¹ := by
  have h1 : c * t + 1 ≤ Real.exp (c * t) := Real.add_one_le_exp (c * t)
  have h2 : c * t ≤ Real.exp (c * t) := by linarith
  have hexp : Real.exp (-c * t) = (Real.exp (c * t))⁻¹ := by
    rw [← Real.exp_neg, neg_mul]
  rw [hexp, mul_inv_le_iff₀ (Real.exp_pos _)]
  exact (le_inv_mul_iff₀ hc).mpr h2

/-- Polynomial–exponential absorption bound: for `0 ≤ γ ≤ 1`, `c > 0`, and `t ≥ 0`,
`(1 + t) ^ γ * exp (-c * t) ≤ 1 + c⁻¹`. -/
theorem one_add_rpow_mul_exp_neg_le {c γ t : ℝ} (hc : 0 < c) (_hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ht : 0 ≤ t) :
    (1 + t) ^ γ * Real.exp (-c * t) ≤ 1 + c⁻¹ := by
  have h1t : (1 + t) ^ γ ≤ 1 + t := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) hγ1
  have hexp1 : Real.exp (-c * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hte : t * Real.exp (-c * t) ≤ c⁻¹ := mul_exp_neg_le_inv hc
  calc (1 + t) ^ γ * Real.exp (-c * t)
      ≤ (1 + t) * Real.exp (-c * t) :=
        mul_le_mul_of_nonneg_right h1t (Real.exp_pos _).le
    _ = Real.exp (-c * t) + t * Real.exp (-c * t) := by ring
    _ ≤ 1 + c⁻¹ := add_le_add hexp1 hte

/-! ### 1. Exponential–Polynomial Convolution Inequality -/

/-- Explicit positive constant `C(c, α) > 0` for the exponential–polynomial convolution
inequality. -/
def expPolyConvConst (c α : ℝ) : ℝ :=
  if α ≤ 0 then c⁻¹
  else (2 : ℝ) ^ α * c⁻¹ + (1 + 2 * (α + 1) / c) ^ (α + 1)

/-- Definitional formula for `MeasureTheory.expPolyConvConst`. -/
theorem expPolyConvConst_def (c α : ℝ) :
    expPolyConvConst c α =
      if α ≤ 0 then c⁻¹ else (2 : ℝ) ^ α * c⁻¹ + (1 + 2 * (α + 1) / c) ^ (α + 1) := by
  rfl

/-- Positivity of `MeasureTheory.expPolyConvConst c α` for `c > 0`. -/
theorem expPolyConvConst_pos {c : ℝ} (hc : 0 < c) (α : ℝ) :
    0 < expPolyConvConst c α := by
  rw [expPolyConvConst_def]
  split_ifs with hα
  · positivity
  · push Not at hα
    have h1 : 0 < (2 : ℝ) ^ α * c⁻¹ := by positivity
    have h2 : 0 < 1 + 2 * (α + 1) / c := by positivity
    have h3 : 0 < (1 + 2 * (α + 1) / c) ^ (α + 1) := Real.rpow_pos_of_pos h2 _
    linarith

private theorem continuousOn_exp_mul_one_add_rpow (c α t : ℝ) :
    ContinuousOn (fun s : ℝ ↦ Real.exp (-c * (t - s)) * (1 + s) ^ (-α)) (Ici 0) := by
  refine ContinuousOn.mul ?_ ?_
  · exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  · refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_
    intro s (hs : 0 ≤ s)
    left
    linarith

private theorem intervalIntegrable_exp_mul_one_add_rpow (c α t : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s : ℝ ↦ Real.exp (-c * (t - s)) * (1 + s) ^ (-α)) volume a b := by
  refine ((continuousOn_exp_mul_one_add_rpow c α t).mono ?_).intervalIntegrable
  intro s hs
  rw [uIcc] at hs
  change 0 ≤ s
  exact (le_min ha hb).trans hs.1

private theorem integral_exp_neg_mul_sub_le {c a b : ℝ} (hc : 0 < c) :
    (∫ s in a..b, Real.exp (-c * (b - s))) ≤ c⁻¹ := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-c * (b - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun x : ℝ ↦ c⁻¹ * Real.exp (-c * (b - x)))
        (Real.exp (-c * (b - s))) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ ↦ -c * (b - x)) c s := by
      simpa using ((hasDerivAt_id s).const_sub b).const_mul (-c)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-c * (b - x)))
        (Real.exp (-c * (b - s)) * c) s := h1.exp
    have h3 : HasDerivAt (fun x : ℝ ↦ c⁻¹ * Real.exp (-c * (b - x)))
        (c⁻¹ * (Real.exp (-c * (b - s)) * c)) s := h2.const_mul c⁻¹
    have heq : c⁻¹ * (Real.exp (-c * (b - s)) * c) = Real.exp (-c * (b - s)) := by
      field_simp [hc.ne']
    rwa [heq] at h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  have hexp_b : Real.exp (-c * (b - b)) = 1 := by simp
  have hexp_a : 0 ≤ c⁻¹ * Real.exp (-c * (b - a)) := by positivity
  rw [hexp_b, mul_one]
  linarith

private theorem one_add_mul_exp_neg_half_le {c α t : ℝ} (hc : 0 < c) (hα : 0 < α) (ht : 0 ≤ t) :
    (1 + t) * Real.exp (-c * t / 2) ≤
      (1 + 2 * (α + 1) / c) ^ (α + 1) * (1 + t) ^ (-α) := by
  have hα1 : 0 < α + 1 := by linarith
  have hbase_pos : 0 < 1 + t := by linarith
  have hu_nn : 0 ≤ c * t / (2 * (α + 1)) := by positivity
  have hexp_u : c * t / (2 * (α + 1)) + 1 ≤ Real.exp (c * t / (2 * (α + 1))) :=
    Real.add_one_le_exp _
  have ht_bound : 1 + t ≤ (1 + 2 * (α + 1) / c) * Real.exp (c * t / (2 * (α + 1))) := by
    have h1 : t ≤ (2 * (α + 1) / c) * Real.exp (c * t / (2 * (α + 1))) := by
      have hmul : (2 * (α + 1) / c) * (c * t / (2 * (α + 1))) = t := by
        field_simp [hc.ne', hα1.ne']
      calc t = (2 * (α + 1) / c) * (c * t / (2 * (α + 1))) := hmul.symm
        _ ≤ (2 * (α + 1) / c) * (c * t / (2 * (α + 1)) + 1) := by gcongr; linarith
        _ ≤ (2 * (α + 1) / c) * Real.exp (c * t / (2 * (α + 1))) := by gcongr
    have h2 : (1 : ℝ) ≤ 1 * Real.exp (c * t / (2 * (α + 1))) := by
      rw [one_mul]; exact Real.one_le_exp hu_nn
    linarith
  have hrpow := Real.rpow_le_rpow hbase_pos.le ht_bound hα1.le
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul] at hrpow
  have hexp_eq : c * t / (2 * (α + 1)) * (α + 1) = c * t / 2 := by
    field_simp [hα1.ne']
  rw [hexp_eq] at hrpow
  have hsplit : (1 + t) * Real.exp (-c * t / 2) =
      (1 + t) ^ (α + 1) * Real.exp (-c * t / 2) * (1 + t) ^ (-α) := by
    rw [mul_right_comm, ← Real.rpow_add hbase_pos]
    have hexp1 : α + 1 + -α = 1 := by ring
    rw [hexp1, Real.rpow_one]
  rw [hsplit]
  have hprod : (1 + t) ^ (α + 1) * Real.exp (-c * t / 2) ≤ (1 + 2 * (α + 1) / c) ^ (α + 1) := by
    calc (1 + t) ^ (α + 1) * Real.exp (-c * t / 2)
        ≤ (1 + 2 * (α + 1) / c) ^ (α + 1) * Real.exp (c * t / 2) * Real.exp (-c * t / 2) := by
          gcongr
      _ = (1 + 2 * (α + 1) / c) ^ (α + 1) * (Real.exp (c * t / 2) * Real.exp (-c * t / 2)) := by
          ring
      _ = (1 + 2 * (α + 1) / c) ^ (α + 1) := by
          rw [← Real.exp_add]
          have hzero : c * t / 2 + -c * t / 2 = 0 := by ring
          rw [hzero, Real.exp_zero, mul_one]
  exact mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hbase_pos.le _)

/-- Exponential–polynomial convolution inequality: for `c > 0`, `α ∈ ℝ`, and `t ≥ 0`,
`∫ s in (0 : ℝ)..t, exp (-c * (t - s)) * (1 + s) ^ (-α) ≤ expPolyConvConst c α * (1 + t) ^ (-α)`. -/
theorem integral_exp_neg_mul_one_add_rpow_le {c : ℝ} (hc : 0 < c) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s)) * (1 + s) ^ (-α)) ≤
      expPolyConvConst c α * (1 + t) ^ (-α) := by
  have hcont_exp : Continuous (fun s : ℝ ↦ Real.exp (-c * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  rw [expPolyConvConst_def]
  split_ifs with hα
  · have hmono : ∀ s ∈ Icc (0 : ℝ) t,
        Real.exp (-c * (t - s)) * (1 + s) ^ (-α) ≤
          Real.exp (-c * (t - s)) * (1 + t) ^ (-α) := by
      intro s hs
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact Real.rpow_le_rpow (by linarith [hs.1]) (by linarith [hs.2]) (by linarith)
    calc (∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s)) * (1 + s) ^ (-α))
        ≤ ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s)) * (1 + t) ^ (-α) := by
          refine intervalIntegral.integral_mono_on ht
            (intervalIntegrable_exp_mul_one_add_rpow c α t le_rfl ht)
            ((hcont_exp.intervalIntegrable 0 t).mul_const _) hmono
      _ = (∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s))) * (1 + t) ^ (-α) := by
          rw [intervalIntegral.integral_mul_const]
      _ ≤ c⁻¹ * (1 + t) ^ (-α) := by
          exact mul_le_mul_of_nonneg_right (integral_exp_neg_mul_sub_le hc)
            (Real.rpow_nonneg (by linarith) _)
  · push Not at hα
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := t / 2) (c := t)
      (intervalIntegrable_exp_mul_one_add_rpow c α t le_rfl (by linarith))
      (intervalIntegrable_exp_mul_one_add_rpow c α t (by linarith) ht)).symm
    rw [hsplit, add_comm ((2 : ℝ) ^ α * c⁻¹), add_mul]
    refine add_le_add ?_ ?_
    · have h1 : ∀ s ∈ Icc (0 : ℝ) (t / 2),
          Real.exp (-c * (t - s)) * (1 + s) ^ (-α) ≤ Real.exp (-c * t / 2) := by
        intro s hs
        have hrpow_le : (1 + s) ^ (-α) ≤ 1 := by
          rw [Real.rpow_neg (by linarith [hs.1])]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [hs.1]) hα.le)
        have hexp_le : Real.exp (-c * (t - s)) ≤ Real.exp (-c * t / 2) := by
          apply Real.exp_le_exp.mpr
          nlinarith [hs.2]
        calc Real.exp (-c * (t - s)) * (1 + s) ^ (-α)
            ≤ Real.exp (-c * (t - s)) * 1 :=
              mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos _).le
          _ = Real.exp (-c * (t - s)) := mul_one _
          _ ≤ Real.exp (-c * t / 2) := hexp_le
      calc (∫ s in (0 : ℝ)..(t / 2), Real.exp (-c * (t - s)) * (1 + s) ^ (-α))
          ≤ ∫ _ in (0 : ℝ)..(t / 2), Real.exp (-c * t / 2) := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (intervalIntegrable_exp_mul_one_add_rpow c α t le_rfl (by linarith))
              intervalIntegrable_const h1
        _ = (t / 2) * Real.exp (-c * t / 2) := by simp [sub_zero]
        _ ≤ (1 + t) * Real.exp (-c * t / 2) := by
            refine mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ ≤ (1 + 2 * (α + 1) / c) ^ (α + 1) * (1 + t) ^ (-α) :=
            one_add_mul_exp_neg_half_le hc hα ht
    · have h2 : ∀ s ∈ Icc (t / 2) t,
          Real.exp (-c * (t - s)) * (1 + s) ^ (-α) ≤
            Real.exp (-c * (t - s)) * ((2 : ℝ) ^ α * (1 + t) ^ (-α)) := by
        intro s hs
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hbase : (1 + t) / 2 ≤ 1 + s := by linarith [hs.1]
        have hpos1 : 0 < (1 + t) / 2 := by linarith
        have hrpow := inv_anti₀ (Real.rpow_pos_of_pos hpos1 α)
          (Real.rpow_le_rpow hpos1.le hbase hα.le)
        rw [← Real.rpow_neg (by linarith [hs.1]), ← Real.rpow_neg hpos1.le,
          Real.div_rpow (by linarith) zero_le_two, div_eq_mul_inv,
          Real.rpow_neg zero_le_two, inv_inv, mul_comm] at hrpow
        exact hrpow
      calc (∫ s in (t / 2)..t, Real.exp (-c * (t - s)) * (1 + s) ^ (-α))
          ≤ ∫ s in (t / 2)..t, Real.exp (-c * (t - s)) * ((2 : ℝ) ^ α * (1 + t) ^ (-α)) := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (intervalIntegrable_exp_mul_one_add_rpow c α t (by linarith) ht)
              ((hcont_exp.intervalIntegrable (t / 2) t).mul_const _) h2
        _ = (∫ s in (t / 2)..t, Real.exp (-c * (t - s))) * ((2 : ℝ) ^ α * (1 + t) ^ (-α)) := by
            rw [intervalIntegral.integral_mul_const]
        _ ≤ c⁻¹ * ((2 : ℝ) ^ α * (1 + t) ^ (-α)) := by
            exact mul_le_mul_of_nonneg_right (integral_exp_neg_mul_sub_le hc)
              (by positivity)
        _ = (2 : ℝ) ^ α * c⁻¹ * (1 + t) ^ (-α) := by ring

/-- Existential form of the exponential–polynomial convolution inequality: for `c > 0` and
`α ∈ ℝ`, there exists `C > 0` such that
`∫ s in (0 : ℝ)..t, exp (-c * (t - s)) * (1 + s) ^ (-α) ≤ C * (1 + t) ^ (-α)` for all `t ≥ 0`. -/
theorem exists_pos_integral_exp_neg_mul_one_add_rpow_le {c : ℝ} (hc : 0 < c) (α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s)) * (1 + s) ^ (-α)) ≤ C * (1 + t) ^ (-α) :=
  ⟨expPolyConvConst c α, expPolyConvConst_pos hc α,
    fun _ ht ↦ integral_exp_neg_mul_one_add_rpow_le hc α ht⟩

/-! ### 2. Weakly Singular Fractional Memory Convolution Inequality -/

/-- The weakly singular fractional memory convolution integral
`∫ s in (0 : ℝ)..τ, (τ - s) ^ (-γ) * (1 + s) ^ (-β)`. -/
def fracMemoryKernelIntegral (γ β τ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..τ, (τ - s) ^ (-γ) * (1 + s) ^ (-β)

/-- Definitional formula for `MeasureTheory.fracMemoryKernelIntegral`. -/
theorem fracMemoryKernelIntegral_def (γ β τ : ℝ) :
    fracMemoryKernelIntegral γ β τ = ∫ s in (0 : ℝ)..τ, (τ - s) ^ (-γ) * (1 + s) ^ (-β) := by
  rfl

/-- Nonnegativity of `MeasureTheory.fracMemoryKernelIntegral γ β τ` for `τ ≥ 0`. -/
theorem fracMemoryKernelIntegral_nonneg (γ β : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ fracMemoryKernelIntegral γ β τ := by
  rw [fracMemoryKernelIntegral_def]
  refine intervalIntegral.integral_nonneg hτ fun s hs ↦ ?_
  exact mul_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)
    (Real.rpow_nonneg (by linarith [hs.1]) _)

private theorem intervalIntegrable_sub_rpow {γ a b : ℝ} (hγ : γ < 1) :
    IntervalIntegrable (fun s : ℝ ↦ (b - s) ^ (-γ)) volume a b := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (-γ)) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 := h1.comp_sub_left b
  simpa [sub_self] using h2.symm

private theorem integral_sub_rpow_eq {γ a b : ℝ} (hγ : γ < 1) :
    (∫ s in a..b, (b - s) ^ (-γ)) = (b - a) ^ (1 - γ) / (1 - γ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (-γ)) b,
    sub_self, integral_rpow (Or.inl (by linarith))]
  have h0 : (0 : ℝ) ^ (-γ + 1) = 0 := Real.zero_rpow (by linarith)
  have heq : -γ + 1 = 1 - γ := by ring
  rw [h0, sub_zero, heq]

private theorem intervalIntegrable_one_add_rpow (β : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s : ℝ ↦ (1 + s) ^ (-β)) volume a b := by
  have hcont : ContinuousOn (fun s : ℝ ↦ (1 + s) ^ (-β)) (Ici (0 : ℝ)) := by
    refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_
    intro s (hs : 0 ≤ s); left; linarith
  refine (hcont.mono ?_).intervalIntegrable
  intro s hs; rw [uIcc] at hs; change 0 ≤ s; exact (le_min ha hb).trans hs.1

private theorem integral_one_add_rpow_le_of_one_lt {β b : ℝ} (hβ : 1 < β) (hb : 0 ≤ b) :
    (∫ s in (0 : ℝ)..b, (1 + s) ^ (-β)) ≤ (β - 1)⁻¹ := by
  have hcont : ContinuousOn (fun s : ℝ ↦ (1 + s) ^ (-β)) (uIcc 0 b) := by
    refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_
    intro s hs; rw [uIcc_of_le hb] at hs; left; linarith [hs.1]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) b,
      HasDerivAt (fun x : ℝ ↦ -((β - 1)⁻¹ * (1 + x) ^ (1 - β))) ((1 + s) ^ (-β)) s := by
    intro s hs
    rw [uIcc_of_le hb] at hs
    have hpos : 0 < 1 + s := by linarith [hs.1]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := by
      simpa using (hasDerivAt_id s).const_add 1
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (1 - β))
        (1 * (1 - β) * (1 + s) ^ (1 - β - 1)) s :=
      h1.rpow_const (p := 1 - β) (Or.inl hpos.ne')
    have h3 : HasDerivAt (fun x : ℝ ↦ -((β - 1)⁻¹ * (1 + x) ^ (1 - β)))
        (-((β - 1)⁻¹ * (1 * (1 - β) * (1 + s) ^ (1 - β - 1)))) s :=
      (h2.const_mul (β - 1)⁻¹).neg
    have heq : -((β - 1)⁻¹ * (1 * (1 - β) * (1 + s) ^ (1 - β - 1))) = (1 + s) ^ (-β) := by
      have hexp : 1 - β - 1 = -β := by ring
      have hne : β - 1 ≠ 0 := by linarith
      rw [hexp]
      field_simp [hne]
      ring
    rwa [heq] at h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h0 : (1 + (0 : ℝ)) ^ (1 - β) = 1 := by simp
  have hb_nn : 0 ≤ (β - 1)⁻¹ * (1 + b) ^ (1 - β) :=
    mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg (by linarith) _)
  rw [h0, mul_one]
  linarith

private theorem integral_one_add_rpow_le_of_lt_one {β b : ℝ} (hβ : β < 1) (hb : 0 ≤ b) :
    (∫ s in (0 : ℝ)..b, (1 + s) ^ (-β)) ≤ (1 - β)⁻¹ * (1 + b) ^ (1 - β) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ (1 + s) ^ (-β)) (uIcc 0 b) := by
    refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_
    intro s hs; rw [uIcc_of_le hb] at hs; left; linarith [hs.1]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) b,
      HasDerivAt (fun x : ℝ ↦ (1 - β)⁻¹ * (1 + x) ^ (1 - β)) ((1 + s) ^ (-β)) s := by
    intro s hs
    rw [uIcc_of_le hb] at hs
    have hpos : 0 < 1 + s := by linarith [hs.1]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := by
      simpa using (hasDerivAt_id s).const_add 1
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (1 - β))
        (1 * (1 - β) * (1 + s) ^ (1 - β - 1)) s :=
      h1.rpow_const (p := 1 - β) (Or.inl hpos.ne')
    have h3 : HasDerivAt (fun x : ℝ ↦ (1 - β)⁻¹ * (1 + x) ^ (1 - β))
        ((1 - β)⁻¹ * (1 * (1 - β) * (1 + s) ^ (1 - β - 1))) s :=
      h2.const_mul (1 - β)⁻¹
    have heq : (1 - β)⁻¹ * (1 * (1 - β) * (1 + s) ^ (1 - β - 1)) = (1 + s) ^ (-β) := by
      have hexp : 1 - β - 1 = -β := by ring
      have hne : 1 - β ≠ 0 := by linarith
      rw [hexp]
      field_simp [hne]
    rwa [heq] at h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h0 : 0 ≤ (1 - β)⁻¹ * (1 + (0 : ℝ)) ^ (1 - β) := by positivity
  linarith

private theorem intervalIntegrable_fracMemoryKernel_left (γ β : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    IntervalIntegrable (fun s : ℝ ↦ (τ - s) ^ (-γ) * (1 + s) ^ (-β)) volume 0 (τ / 2) := by
  refine (ContinuousOn.mul ?_ ?_).intervalIntegrable
  · refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) ?_
    intro s hs; rw [uIcc_of_le (by linarith)] at hs; left; linarith [hs.2]
  · refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_
    intro s hs; rw [uIcc_of_le (by linarith)] at hs; left; linarith [hs.1]

private theorem intervalIntegrable_fracMemoryKernel_right {γ : ℝ} (β : ℝ) {τ : ℝ}
    (hγ : γ < 1) (hτ : 0 ≤ τ) :
    IntervalIntegrable (fun s : ℝ ↦ (τ - s) ^ (-γ) * (1 + s) ^ (-β)) volume (τ / 2) τ := by
  refine (intervalIntegrable_sub_rpow (a := τ / 2) (b := τ) hγ).mul_continuousOn ?_
  refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_
  intro s hs; rw [uIcc_of_le (by linarith)] at hs; left; linarith [hs.1]

/-- Interval integrability of the weakly singular fractional memory integrand
`s ↦ (τ - s) ^ (-γ) * (1 + s) ^ (-β)` on `[0, τ]` for `γ < 1` and `0 ≤ τ`. -/
theorem intervalIntegrable_fracMemoryKernel {γ : ℝ} (β : ℝ) {τ : ℝ} (hγ : γ < 1) (hτ : 0 ≤ τ) :
    IntervalIntegrable (fun s : ℝ ↦ (τ - s) ^ (-γ) * (1 + s) ^ (-β)) volume 0 τ := by
  refine (intervalIntegrable_sub_rpow (a := 0) (b := τ) hγ).mul_continuousOn ?_
  refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_
  intro s hs
  rw [uIcc_of_le hτ] at hs
  left
  linarith [hs.1]

/-- Explicit constant `C(γ, β) > 0` for `MeasureTheory.fracMemoryKernelIntegral` when `β > 1`. -/
def fracMemoryKernelConstGtOne (γ β : ℝ) : ℝ :=
  (4 : ℝ) ^ γ * (β - 1)⁻¹ + (2 : ℝ) ^ max β γ * (1 - γ)⁻¹

/-- Definitional formula for `MeasureTheory.fracMemoryKernelConstGtOne`. -/
theorem fracMemoryKernelConstGtOne_def (γ β : ℝ) :
    fracMemoryKernelConstGtOne γ β =
      (4 : ℝ) ^ γ * (β - 1)⁻¹ + (2 : ℝ) ^ max β γ * (1 - γ)⁻¹ := by
  rfl

/-- Positivity of `MeasureTheory.fracMemoryKernelConstGtOne γ β` for `β > 1` and `γ < 1`. -/
theorem fracMemoryKernelConstGtOne_pos {γ β : ℝ} (hβ : 1 < β) (hγ1 : γ < 1) :
    0 < fracMemoryKernelConstGtOne γ β := by
  rw [fracMemoryKernelConstGtOne_def]
  have h1 : 0 < β - 1 := by linarith
  have h2 : 0 < 1 - γ := by linarith
  positivity

/-- Weakly singular fractional memory bound for `β > 1`: for `0 < γ < 1`, `β > 1`, and `τ ≥ 0`,
`fracMemoryKernelIntegral γ β τ ≤ fracMemoryKernelConstGtOne γ β * (1 + τ) ^ (-γ)`. -/
theorem fracMemoryKernelIntegral_le_of_one_lt {γ β : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ : 1 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    fracMemoryKernelIntegral γ β τ ≤ fracMemoryKernelConstGtOne γ β * (1 + τ) ^ (-γ) := by
  rw [fracMemoryKernelIntegral_def, fracMemoryKernelConstGtOne_def]
  by_cases hτ1 : τ ≤ 1
  · have hle1 : ∀ s ∈ Icc (0 : ℝ) τ,
        (τ - s) ^ (-γ) * (1 + s) ^ (-β) ≤ (τ - s) ^ (-γ) := by
      intro s hs
      have hr : (1 + s) ^ (-β) ≤ 1 := by
        rw [Real.rpow_neg (by linarith [hs.1])]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [hs.1]) (by linarith))
      calc (τ - s) ^ (-γ) * (1 + s) ^ (-β)
          ≤ (τ - s) ^ (-γ) * 1 :=
            mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg (by linarith [hs.2]) _)
        _ = (τ - s) ^ (-γ) := mul_one _
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ γ * (1 + τ) ^ (-γ) := by
      have h1τ : (1 + τ) ^ γ ≤ (2 : ℝ) ^ γ :=
        Real.rpow_le_rpow (by linarith) (by linarith) hγ0.le
      have hpos : 0 < (1 + τ) ^ γ := Real.rpow_pos_of_pos (by linarith) γ
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, one_le_div hpos]
      exact h1τ
    have hint : (∫ s in (0 : ℝ)..τ, (τ - s) ^ (-γ) * (1 + s) ^ (-β)) ≤
        (2 : ℝ) ^ max β γ * (1 - γ)⁻¹ * (1 + τ) ^ (-γ) := by
      calc (∫ s in (0 : ℝ)..τ, (τ - s) ^ (-γ) * (1 + s) ^ (-β))
          ≤ ∫ s in (0 : ℝ)..τ, (τ - s) ^ (-γ) := by
            refine intervalIntegral_le_of_nonneg_of_le hτ
              (fun s hs ↦ mul_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)
                (Real.rpow_nonneg (by linarith [hs.1]) _))
              (intervalIntegrable_sub_rpow hγ1) hle1
        _ = (τ - 0) ^ (1 - γ) / (1 - γ) := integral_sub_rpow_eq hγ1
        _ ≤ 1 / (1 - γ) := by
            rw [sub_zero]
            exact div_le_div_of_nonneg_right
              (Real.rpow_le_one hτ hτ1 (by linarith)) (by linarith)
        _ = (1 - γ)⁻¹ * 1 := by rw [one_div, mul_one]
        _ ≤ (1 - γ)⁻¹ * ((2 : ℝ) ^ γ * (1 + τ) ^ (-γ)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by linarith))
        _ = (2 : ℝ) ^ γ * (1 - γ)⁻¹ * (1 + τ) ^ (-γ) := by ring
        _ ≤ (2 : ℝ) ^ max β γ * (1 - γ)⁻¹ * (1 + τ) ^ (-γ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (by linarith))
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_right _ _)
    have hpos1 : 0 ≤ (4 : ℝ) ^ γ * (β - 1)⁻¹ * (1 + τ) ^ (-γ) := by
      have : 0 < β - 1 := by linarith
      positivity
    linarith
  · push Not at hτ1
    have hτ_pos : 0 < τ := by linarith
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := τ / 2) (c := τ)
      (intervalIntegrable_fracMemoryKernel_left γ β hτ_pos)
      (intervalIntegrable_fracMemoryKernel_right β hγ1 hτ)).symm
    rw [hsplit, add_mul]
    refine add_le_add ?_ ?_
    · have hleft : ∀ s ∈ Icc (0 : ℝ) (τ / 2),
          (τ - s) ^ (-γ) * (1 + s) ^ (-β) ≤
            (4 : ℝ) ^ γ * (1 + τ) ^ (-γ) * (1 + s) ^ (-β) := by
        intro s hs
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith [hs.1]) _)
        have hsub_ge : (1 + τ) / 4 ≤ τ - s := by linarith [hs.2]
        have hpos4 : 0 < (1 + τ) / 4 := by linarith
        have hr := inv_anti₀ (Real.rpow_pos_of_pos hpos4 γ)
          (Real.rpow_le_rpow hpos4.le hsub_ge hγ0.le)
        rw [← Real.rpow_neg (by linarith [hs.2]), ← Real.rpow_neg hpos4.le,
          Real.div_rpow (by linarith) (by norm_num), div_eq_mul_inv,
          Real.rpow_neg (x := 4) (by norm_num), inv_inv, mul_comm] at hr
        exact hr
      calc (∫ s in (0 : ℝ)..(τ / 2), (τ - s) ^ (-γ) * (1 + s) ^ (-β))
          ≤ ∫ s in (0 : ℝ)..(τ / 2), ((4 : ℝ) ^ γ * (1 + τ) ^ (-γ)) * (1 + s) ^ (-β) := by
            refine intervalIntegral_le_of_nonneg_of_le (by linarith)
              (fun s hs ↦ mul_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)
                (Real.rpow_nonneg (by linarith [hs.1]) _))
              ((intervalIntegrable_one_add_rpow β le_rfl (by linarith)).const_mul _) hleft
        _ = ((4 : ℝ) ^ γ * (1 + τ) ^ (-γ)) * ∫ s in (0 : ℝ)..(τ / 2), (1 + s) ^ (-β) := by
            rw [intervalIntegral.integral_const_mul]
        _ ≤ ((4 : ℝ) ^ γ * (1 + τ) ^ (-γ)) * (β - 1)⁻¹ := by
            refine mul_le_mul_of_nonneg_left
              (integral_one_add_rpow_le_of_one_lt hβ (by linarith)) (by positivity)
        _ = (4 : ℝ) ^ γ * (β - 1)⁻¹ * (1 + τ) ^ (-γ) := by ring
    · have hright : ∀ s ∈ Icc (τ / 2) τ,
          (τ - s) ^ (-γ) * (1 + s) ^ (-β) ≤
            (τ - s) ^ (-γ) * ((2 : ℝ) ^ β * (1 + τ) ^ (-β)) := by
        intro s hs
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith [hs.2]) _)
        have hge : (1 + τ) / 2 ≤ 1 + s := by linarith [hs.1]
        have hpos2 : 0 < (1 + τ) / 2 := by linarith
        have hr := inv_anti₀ (Real.rpow_pos_of_pos hpos2 β)
          (Real.rpow_le_rpow hpos2.le hge (by linarith))
        rw [← Real.rpow_neg (by linarith [hs.1]), ← Real.rpow_neg hpos2.le,
          Real.div_rpow (by linarith) zero_le_two, div_eq_mul_inv,
          Real.rpow_neg (x := 2) zero_le_two, inv_inv, mul_comm] at hr
        exact hr
      have hpow_le : (τ - τ / 2) ^ (1 - γ) * (1 + τ) ^ (-β) ≤ (1 + τ) ^ (-γ) := by
        have hsub : τ - τ / 2 ≤ 1 + τ := by linarith
        calc (τ - τ / 2) ^ (1 - γ) * (1 + τ) ^ (-β)
            ≤ (1 + τ) ^ (1 - γ) * (1 + τ) ^ (-β) := by
              refine mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (by linarith) hsub (by linarith))
                (Real.rpow_nonneg (by linarith) _)
          _ = (1 + τ) ^ (1 - γ + -β) := by rw [← Real.rpow_add (by linarith)]
          _ ≤ (1 + τ) ^ (-γ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      calc (∫ s in (τ / 2)..τ, (τ - s) ^ (-γ) * (1 + s) ^ (-β))
          ≤ ∫ s in (τ / 2)..τ, (τ - s) ^ (-γ) * ((2 : ℝ) ^ β * (1 + τ) ^ (-β)) := by
            refine intervalIntegral_le_of_nonneg_of_le (by linarith)
              (fun s hs ↦ mul_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)
                (Real.rpow_nonneg (by linarith [hs.1]) _))
              ((intervalIntegrable_sub_rpow hγ1).mul_const _) hright
        _ = (∫ s in (τ / 2)..τ, (τ - s) ^ (-γ)) * ((2 : ℝ) ^ β * (1 + τ) ^ (-β)) := by
            rw [intervalIntegral.integral_mul_const]
        _ = ((τ - τ / 2) ^ (1 - γ) / (1 - γ)) * ((2 : ℝ) ^ β * (1 + τ) ^ (-β)) := by
            rw [integral_sub_rpow_eq hγ1]
        _ = (2 : ℝ) ^ β * (1 - γ)⁻¹ * ((τ - τ / 2) ^ (1 - γ) * (1 + τ) ^ (-β)) := by ring
        _ ≤ (2 : ℝ) ^ max β γ * (1 - γ)⁻¹ * (1 + τ) ^ (-γ) := by
            have : 0 < 1 - γ := by linarith
            have : 0 ≤ τ - τ / 2 := by linarith
            refine mul_le_mul ?_ hpow_le (by positivity) (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (by linarith))
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_left _ _)

/-- Explicit constant `C(γ, β) > 0` for `MeasureTheory.fracMemoryKernelIntegral` when
`0 < β < 1`. -/
def fracMemoryKernelConstLtOne (γ β : ℝ) : ℝ :=
  (4 : ℝ) ^ γ * (1 - β)⁻¹ + (2 : ℝ) ^ (β + γ) * (1 - γ)⁻¹

/-- Definitional formula for `MeasureTheory.fracMemoryKernelConstLtOne`. -/
theorem fracMemoryKernelConstLtOne_def (γ β : ℝ) :
    fracMemoryKernelConstLtOne γ β =
      (4 : ℝ) ^ γ * (1 - β)⁻¹ + (2 : ℝ) ^ (β + γ) * (1 - γ)⁻¹ := by
  rfl

/-- Positivity of `MeasureTheory.fracMemoryKernelConstLtOne γ β` for `β < 1` and `γ < 1`. -/
theorem fracMemoryKernelConstLtOne_pos {γ β : ℝ} (hβ1 : β < 1) (hγ1 : γ < 1) :
    0 < fracMemoryKernelConstLtOne γ β := by
  rw [fracMemoryKernelConstLtOne_def]
  have h1 : 0 < 1 - β := by linarith
  have h2 : 0 < 1 - γ := by linarith
  positivity

/-- Weakly singular fractional memory bound for `0 < β < 1`: for `0 < γ < 1`, `0 < β < 1`, and
`τ ≥ 0`, `fracMemoryKernelIntegral γ β τ` is bounded by
`fracMemoryKernelConstLtOne γ β * (1 + τ) ^ (1 - γ - β)`. -/
theorem fracMemoryKernelIntegral_le_of_lt_one {γ β : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    fracMemoryKernelIntegral γ β τ ≤ fracMemoryKernelConstLtOne γ β * (1 + τ) ^ (1 - γ - β) := by
  rw [fracMemoryKernelIntegral_def, fracMemoryKernelConstLtOne_def]
  by_cases hτ1 : τ ≤ 1
  · have hle1 : ∀ s ∈ Icc (0 : ℝ) τ,
        (τ - s) ^ (-γ) * (1 + s) ^ (-β) ≤ (τ - s) ^ (-γ) := by
      intro s hs
      have hr : (1 + s) ^ (-β) ≤ 1 := by
        rw [Real.rpow_neg (by linarith [hs.1])]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [hs.1]) hβ0.le)
      calc (τ - s) ^ (-γ) * (1 + s) ^ (-β)
          ≤ (τ - s) ^ (-γ) * 1 :=
            mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg (by linarith [hs.2]) _)
        _ = (τ - s) ^ (-γ) := mul_one _
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (β + γ) * (1 + τ) ^ (1 - γ - β) := by
      have h2 : (1 + τ) ^ (β + γ - 1) ≤ (2 : ℝ) ^ (β + γ) := by
        calc (1 + τ) ^ (β + γ - 1)
            ≤ (1 + τ) ^ (β + γ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ ≤ (2 : ℝ) ^ (β + γ) :=
              Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      have heq : 1 - γ - β = -(β + γ - 1) := by ring
      have hpos : 0 < (1 + τ) ^ (β + γ - 1) := Real.rpow_pos_of_pos (by linarith) _
      rw [heq, Real.rpow_neg (by linarith), ← div_eq_mul_inv, one_le_div hpos]
      exact h2
    have hint : (∫ s in (0 : ℝ)..τ, (τ - s) ^ (-γ) * (1 + s) ^ (-β)) ≤
        (2 : ℝ) ^ (β + γ) * (1 - γ)⁻¹ * (1 + τ) ^ (1 - γ - β) := by
      calc (∫ s in (0 : ℝ)..τ, (τ - s) ^ (-γ) * (1 + s) ^ (-β))
          ≤ ∫ s in (0 : ℝ)..τ, (τ - s) ^ (-γ) := by
            refine intervalIntegral_le_of_nonneg_of_le hτ
              (fun s hs ↦ mul_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)
                (Real.rpow_nonneg (by linarith [hs.1]) _))
              (intervalIntegrable_sub_rpow hγ1) hle1
        _ = (τ - 0) ^ (1 - γ) / (1 - γ) := integral_sub_rpow_eq hγ1
        _ ≤ 1 / (1 - γ) := by
            rw [sub_zero]
            exact div_le_div_of_nonneg_right
              (Real.rpow_le_one hτ hτ1 (by linarith)) (by linarith)
        _ = (1 - γ)⁻¹ * 1 := by rw [one_div, mul_one]
        _ ≤ (1 - γ)⁻¹ * ((2 : ℝ) ^ (β + γ) * (1 + τ) ^ (1 - γ - β)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by linarith))
        _ = (2 : ℝ) ^ (β + γ) * (1 - γ)⁻¹ * (1 + τ) ^ (1 - γ - β) := by ring
    have hpos1 : 0 ≤ (4 : ℝ) ^ γ * (1 - β)⁻¹ * (1 + τ) ^ (1 - γ - β) := by
      have : 0 < 1 - β := by linarith
      positivity
    linarith
  · push Not at hτ1
    have hτ_pos : 0 < τ := by linarith
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := τ / 2) (c := τ)
      (intervalIntegrable_fracMemoryKernel_left γ β hτ_pos)
      (intervalIntegrable_fracMemoryKernel_right β hγ1 hτ)).symm
    rw [hsplit, add_mul]
    refine add_le_add ?_ ?_
    · have hleft : ∀ s ∈ Icc (0 : ℝ) (τ / 2),
          (τ - s) ^ (-γ) * (1 + s) ^ (-β) ≤
            (4 : ℝ) ^ γ * (1 + τ) ^ (-γ) * (1 + s) ^ (-β) := by
        intro s hs
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith [hs.1]) _)
        have hsub_ge : (1 + τ) / 4 ≤ τ - s := by linarith [hs.2]
        have hpos4 : 0 < (1 + τ) / 4 := by linarith
        have hr := inv_anti₀ (Real.rpow_pos_of_pos hpos4 γ)
          (Real.rpow_le_rpow hpos4.le hsub_ge hγ0.le)
        rw [← Real.rpow_neg (by linarith [hs.2]), ← Real.rpow_neg hpos4.le,
          Real.div_rpow (by linarith) (by norm_num), div_eq_mul_inv,
          Real.rpow_neg (x := 4) (by norm_num), inv_inv, mul_comm] at hr
        exact hr
      have hpow_le : (1 + τ) ^ (-γ) * (1 + τ / 2) ^ (1 - β) ≤ (1 + τ) ^ (1 - γ - β) := by
        calc (1 + τ) ^ (-γ) * (1 + τ / 2) ^ (1 - β)
            ≤ (1 + τ) ^ (-γ) * (1 + τ) ^ (1 - β) := by
              refine mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
                (Real.rpow_nonneg (by linarith) _)
          _ = (1 + τ) ^ (1 - γ - β) := by
              rw [← Real.rpow_add (by linarith)]
              have hexp : -γ + (1 - β) = 1 - γ - β := by ring
              rw [hexp]
      calc (∫ s in (0 : ℝ)..(τ / 2), (τ - s) ^ (-γ) * (1 + s) ^ (-β))
          ≤ ∫ s in (0 : ℝ)..(τ / 2), ((4 : ℝ) ^ γ * (1 + τ) ^ (-γ)) * (1 + s) ^ (-β) := by
            refine intervalIntegral_le_of_nonneg_of_le (by linarith)
              (fun s hs ↦ mul_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)
                (Real.rpow_nonneg (by linarith [hs.1]) _))
              ((intervalIntegrable_one_add_rpow β le_rfl (by linarith)).const_mul _) hleft
        _ = ((4 : ℝ) ^ γ * (1 + τ) ^ (-γ)) * ∫ s in (0 : ℝ)..(τ / 2), (1 + s) ^ (-β) := by
            rw [intervalIntegral.integral_const_mul]
        _ ≤ ((4 : ℝ) ^ γ * (1 + τ) ^ (-γ)) * ((1 - β)⁻¹ * (1 + τ / 2) ^ (1 - β)) := by
            refine mul_le_mul_of_nonneg_left
              (integral_one_add_rpow_le_of_lt_one hβ1 (by linarith)) (by positivity)
        _ = (4 : ℝ) ^ γ * (1 - β)⁻¹ * ((1 + τ) ^ (-γ) * (1 + τ / 2) ^ (1 - β)) := by ring
        _ ≤ (4 : ℝ) ^ γ * (1 - β)⁻¹ * (1 + τ) ^ (1 - γ - β) := by
            have : 0 < 1 - β := by linarith
            exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    · have hright : ∀ s ∈ Icc (τ / 2) τ,
          (τ - s) ^ (-γ) * (1 + s) ^ (-β) ≤
            (τ - s) ^ (-γ) * ((2 : ℝ) ^ β * (1 + τ) ^ (-β)) := by
        intro s hs
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith [hs.2]) _)
        have hge : (1 + τ) / 2 ≤ 1 + s := by linarith [hs.1]
        have hpos2 : 0 < (1 + τ) / 2 := by linarith
        have hr := inv_anti₀ (Real.rpow_pos_of_pos hpos2 β)
          (Real.rpow_le_rpow hpos2.le hge hβ0.le)
        rw [← Real.rpow_neg (by linarith [hs.1]), ← Real.rpow_neg hpos2.le,
          Real.div_rpow (by linarith) zero_le_two, div_eq_mul_inv,
          Real.rpow_neg (x := 2) zero_le_two, inv_inv, mul_comm] at hr
        exact hr
      have hpow_le : (τ - τ / 2) ^ (1 - γ) * (1 + τ) ^ (-β) ≤ (1 + τ) ^ (1 - γ - β) := by
        calc (τ - τ / 2) ^ (1 - γ) * (1 + τ) ^ (-β)
            ≤ (1 + τ) ^ (1 - γ) * (1 + τ) ^ (-β) := by
              refine mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
                (Real.rpow_nonneg (by linarith) _)
          _ = (1 + τ) ^ (1 - γ - β) := by
              rw [← Real.rpow_add (by linarith)]
              have hexp : 1 - γ + -β = 1 - γ - β := by ring
              rw [hexp]
      calc (∫ s in (τ / 2)..τ, (τ - s) ^ (-γ) * (1 + s) ^ (-β))
          ≤ ∫ s in (τ / 2)..τ, (τ - s) ^ (-γ) * ((2 : ℝ) ^ β * (1 + τ) ^ (-β)) := by
            refine intervalIntegral_le_of_nonneg_of_le (by linarith)
              (fun s hs ↦ mul_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)
                (Real.rpow_nonneg (by linarith [hs.1]) _))
              ((intervalIntegrable_sub_rpow hγ1).mul_const _) hright
        _ = (∫ s in (τ / 2)..τ, (τ - s) ^ (-γ)) * ((2 : ℝ) ^ β * (1 + τ) ^ (-β)) := by
            rw [intervalIntegral.integral_mul_const]
        _ = ((τ - τ / 2) ^ (1 - γ) / (1 - γ)) * ((2 : ℝ) ^ β * (1 + τ) ^ (-β)) := by
            rw [integral_sub_rpow_eq hγ1]
        _ = (2 : ℝ) ^ β * (1 - γ)⁻¹ * ((τ - τ / 2) ^ (1 - γ) * (1 + τ) ^ (-β)) := by ring
        _ ≤ (2 : ℝ) ^ (β + γ) * (1 - γ)⁻¹ * (1 + τ) ^ (1 - γ - β) := by
            have : 0 < 1 - γ := by linarith
            have : 0 ≤ τ - τ / 2 := by linarith
            refine mul_le_mul ?_ hpow_le (by positivity) (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (by linarith))
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-! ### 3. Iterated Exponential–Fractional Volterra Convolution Inequality -/

/-- The iterated exponential–fractional Volterra convolution integral
`∫ τ in (0 : ℝ)..t, exp (-c * (t - τ)) * fracMemoryKernelIntegral γ β τ`. -/
def iteratedExpFracMemoryIntegral (c γ β t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, Real.exp (-c * (t - τ)) * fracMemoryKernelIntegral γ β τ

/-- Definitional formula for `MeasureTheory.iteratedExpFracMemoryIntegral`. -/
theorem iteratedExpFracMemoryIntegral_def (c γ β t : ℝ) :
    iteratedExpFracMemoryIntegral c γ β t =
      ∫ τ in (0 : ℝ)..t, Real.exp (-c * (t - τ)) * fracMemoryKernelIntegral γ β τ := by
  rfl

/-- Explicit positive constant `C(c, γ, β) > 0` for `MeasureTheory.iteratedExpFracMemoryIntegral`
in the regime `β > 1`. -/
def iteratedExpFracMemoryConstGtOne (c γ β : ℝ) : ℝ :=
  fracMemoryKernelConstGtOne γ β * expPolyConvConst c γ

/-- Definitional formula for `MeasureTheory.iteratedExpFracMemoryConstGtOne`. -/
theorem iteratedExpFracMemoryConstGtOne_def (c γ β : ℝ) :
    iteratedExpFracMemoryConstGtOne c γ β =
      fracMemoryKernelConstGtOne γ β * expPolyConvConst c γ := by
  rfl

/-- Positivity of `MeasureTheory.iteratedExpFracMemoryConstGtOne c γ β` for `c > 0`, `γ < 1`,
and `β > 1`. -/
theorem iteratedExpFracMemoryConstGtOne_pos {c γ β : ℝ} (hc : 0 < c) (hγ1 : γ < 1) (hβ : 1 < β) :
    0 < iteratedExpFracMemoryConstGtOne c γ β := by
  rw [iteratedExpFracMemoryConstGtOne_def]
  exact mul_pos (fracMemoryKernelConstGtOne_pos hβ hγ1) (expPolyConvConst_pos hc γ)

/-- Iterated exponential–fractional Volterra convolution bound for `β > 1`: for `c > 0`,
`0 < γ < 1`, `β > 1`, and `t ≥ 0`,
`iteratedExpFracMemoryIntegral c γ β t ≤ iteratedExpFracMemoryConstGtOne c γ β * (1 + t) ^ (-γ)`. -/
theorem iteratedExpFracMemoryIntegral_le_of_one_lt {c γ β : ℝ} (hc : 0 < c)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ : 1 < β) {t : ℝ} (ht : 0 ≤ t) :
    iteratedExpFracMemoryIntegral c γ β t ≤
      iteratedExpFracMemoryConstGtOne c γ β * (1 + t) ^ (-γ) := by
  rw [iteratedExpFracMemoryIntegral_def, iteratedExpFracMemoryConstGtOne_def]
  calc (∫ τ in (0 : ℝ)..t, Real.exp (-c * (t - τ)) * fracMemoryKernelIntegral γ β τ)
      ≤ ∫ τ in (0 : ℝ)..t,
          fracMemoryKernelConstGtOne γ β * (Real.exp (-c * (t - τ)) * (1 + τ) ^ (-γ)) := by
        refine intervalIntegral_le_of_nonneg_of_le ht
          (fun τ hτ ↦ mul_nonneg (Real.exp_pos _).le (fracMemoryKernelIntegral_nonneg γ β hτ.1))
          ((intervalIntegrable_exp_mul_one_add_rpow c γ t le_rfl ht).const_mul _) ?_
        intro τ hτ
        calc Real.exp (-c * (t - τ)) * fracMemoryKernelIntegral γ β τ
            ≤ Real.exp (-c * (t - τ)) * (fracMemoryKernelConstGtOne γ β * (1 + τ) ^ (-γ)) :=
              mul_le_mul_of_nonneg_left
                (fracMemoryKernelIntegral_le_of_one_lt hγ0 hγ1 hβ hτ.1) (Real.exp_pos _).le
          _ = fracMemoryKernelConstGtOne γ β * (Real.exp (-c * (t - τ)) * (1 + τ) ^ (-γ)) := by
              ring
    _ = fracMemoryKernelConstGtOne γ β *
          ∫ τ in (0 : ℝ)..t, Real.exp (-c * (t - τ)) * (1 + τ) ^ (-γ) := by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ fracMemoryKernelConstGtOne γ β * (expPolyConvConst c γ * (1 + t) ^ (-γ)) := by
        exact mul_le_mul_of_nonneg_left
          (integral_exp_neg_mul_one_add_rpow_le hc γ ht)
          (fracMemoryKernelConstGtOne_pos hβ hγ1).le
    _ = fracMemoryKernelConstGtOne γ β * expPolyConvConst c γ * (1 + t) ^ (-γ) := by ring

/-- Explicit positive constant `C(c, γ, β) > 0` for `MeasureTheory.iteratedExpFracMemoryIntegral`
in the regime `0 < β < 1`. -/
def iteratedExpFracMemoryConstLtOne (c γ β : ℝ) : ℝ :=
  fracMemoryKernelConstLtOne γ β * expPolyConvConst c (γ + β - 1)

/-- Definitional formula for `MeasureTheory.iteratedExpFracMemoryConstLtOne`. -/
theorem iteratedExpFracMemoryConstLtOne_def (c γ β : ℝ) :
    iteratedExpFracMemoryConstLtOne c γ β =
      fracMemoryKernelConstLtOne γ β * expPolyConvConst c (γ + β - 1) := by
  rfl

/-- Positivity of `MeasureTheory.iteratedExpFracMemoryConstLtOne c γ β` for `c > 0`, `γ < 1`,
and `β < 1`. -/
theorem iteratedExpFracMemoryConstLtOne_pos {c γ β : ℝ} (hc : 0 < c) (hγ1 : γ < 1) (hβ1 : β < 1) :
    0 < iteratedExpFracMemoryConstLtOne c γ β := by
  rw [iteratedExpFracMemoryConstLtOne_def]
  exact mul_pos (fracMemoryKernelConstLtOne_pos hβ1 hγ1) (expPolyConvConst_pos hc (γ + β - 1))

/-- Iterated exponential–fractional Volterra convolution bound for `0 < β < 1`: for `c > 0`,
`0 < γ < 1`, `0 < β < 1`, and `t ≥ 0`,
`iteratedExpFracMemoryIntegral c γ β t ≤
  iteratedExpFracMemoryConstLtOne c γ β * (1 + t) ^ (1 - γ - β)`. -/
theorem iteratedExpFracMemoryIntegral_le_of_lt_one {c γ β : ℝ} (hc : 0 < c)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {t : ℝ} (ht : 0 ≤ t) :
    iteratedExpFracMemoryIntegral c γ β t ≤
      iteratedExpFracMemoryConstLtOne c γ β * (1 + t) ^ (1 - γ - β) := by
  rw [iteratedExpFracMemoryIntegral_def, iteratedExpFracMemoryConstLtOne_def]
  have hexp : -(γ + β - 1) = 1 - γ - β := by ring
  calc (∫ τ in (0 : ℝ)..t, Real.exp (-c * (t - τ)) * fracMemoryKernelIntegral γ β τ)
      ≤ ∫ τ in (0 : ℝ)..t,
          fracMemoryKernelConstLtOne γ β *
            (Real.exp (-c * (t - τ)) * (1 + τ) ^ (-(γ + β - 1))) := by
        refine intervalIntegral_le_of_nonneg_of_le ht
          (fun τ hτ ↦ mul_nonneg (Real.exp_pos _).le (fracMemoryKernelIntegral_nonneg γ β hτ.1))
          ((intervalIntegrable_exp_mul_one_add_rpow c (γ + β - 1) t le_rfl ht).const_mul _) ?_
        intro τ hτ
        rw [hexp]
        calc Real.exp (-c * (t - τ)) * fracMemoryKernelIntegral γ β τ
            ≤ Real.exp (-c * (t - τ)) *
                (fracMemoryKernelConstLtOne γ β * (1 + τ) ^ (1 - γ - β)) :=
              mul_le_mul_of_nonneg_left
                (fracMemoryKernelIntegral_le_of_lt_one hγ0 hγ1 hβ0 hβ1 hτ.1) (Real.exp_pos _).le
          _ = fracMemoryKernelConstLtOne γ β *
                (Real.exp (-c * (t - τ)) * (1 + τ) ^ (1 - γ - β)) := by ring
    _ = fracMemoryKernelConstLtOne γ β *
          ∫ τ in (0 : ℝ)..t, Real.exp (-c * (t - τ)) * (1 + τ) ^ (-(γ + β - 1)) := by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ fracMemoryKernelConstLtOne γ β *
          (expPolyConvConst c (γ + β - 1) * (1 + t) ^ (-(γ + β - 1))) := by
        exact mul_le_mul_of_nonneg_left
          (integral_exp_neg_mul_one_add_rpow_le hc (γ + β - 1) ht)
          (fracMemoryKernelConstLtOne_pos hβ1 hγ1).le
    _ = fracMemoryKernelConstLtOne γ β * expPolyConvConst c (γ + β - 1) *
          (1 + t) ^ (1 - γ - β) := by
        rw [hexp]; ring

/-- Unified existential bound for `MeasureTheory.iteratedExpFracMemoryIntegral` covering both
`β > 1` and `0 < β < 1`. -/
theorem exists_pos_iteratedExpFracMemoryIntegral_le {c γ β : ℝ} (hc : 0 < c)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      iteratedExpFracMemoryIntegral c γ β t ≤
        C * (if 1 < β then (1 + t) ^ (-γ) else (1 + t) ^ (1 - γ - β)) := by
  rcases lt_or_gt_of_ne hβ1 with hlt | hgt
  · refine ⟨iteratedExpFracMemoryConstLtOne c γ β, iteratedExpFracMemoryConstLtOne_pos hc hγ1 hlt,
      fun t ht ↦ ?_⟩
    split_ifs with h
    · linarith
    · exact iteratedExpFracMemoryIntegral_le_of_lt_one hc hγ0 hγ1 hβ0 hlt ht
  · refine ⟨iteratedExpFracMemoryConstGtOne c γ β, iteratedExpFracMemoryConstGtOne_pos hc hγ1 hgt,
      fun t ht ↦ ?_⟩
    split_ifs with h
    · exact iteratedExpFracMemoryIntegral_le_of_one_lt hc hγ0 hγ1 hgt ht
    · exact absurd hgt h

end MeasureTheory
