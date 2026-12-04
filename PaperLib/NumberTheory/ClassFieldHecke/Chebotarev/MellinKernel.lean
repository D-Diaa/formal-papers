/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.ZeroRepulsion
import Mathlib.Analysis.Fourier.Inversion

/-!
# Smooth compactly supported Mellin kernels for the explicit formula

We construct a two-parameter family of nonnegative, continuous, compactly supported weights
`pairWeight ω₁ ω₂ m₁ m₂ u = exp (-u) * (iterConv ω₁ m₁ * iterConv ω₂ m₂)(u)` together with their
entire Mellin transforms `pairKernel ω₁ ω₂ m₁ m₂ s = chebKernel ω₁ m₁ s * chebKernel ω₂ m₂ s`,
where `chebKernel ω m s = ((exp (2 ω (s - 1)) - exp (ω (s - 1))) / (ω (s - 1))) ^ m`.

The first factor `(ω₁, m₁)` (with `ω₁ ~ A₁ L₀`, `m₁ = 4`) localizes the zero sum in `‖1 - ρ‖` on
scale `1 / L₀`, while the second factor `(ω₂, m₂)` (with `ω₂ = 4`, `m₂ ~ A₂ L₀`) forces exponential
decay `4^(-m₂)` on all far zeros `‖1 - ρ‖ > 2` — making the combined kernel beat even an
exceptional Siegel zero lower bound `1 - β₁ ≥ exp (-C_* L₀)` with absolute `A₁, A₂`.

Main exports:
* `pairWeight_nonneg`, `pairWeight_eq_zero_of_notMem`, `pairWeight_le`
* `differentiable_pairKernel`, `pairKernel_one`, `integrable_pairKernel_vertical`
* `pairWeight_eq_mellin_integral`, `pairWeight_log_eq_mellin_integral`
* `norm_pairKernel_le_exp`, `norm_pairKernel_le_near`, `norm_pairKernel_le_far`,
  `norm_pairKernel_le_strip`, `one_sub_re_pairKernel_ge`
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped FourierTransform

namespace TauCeti.LFunctions

/-! ### 1. Box kernel, iterated convolutions, and pair convolution -/

/-- Normalized indicator of `[ω, 2 * ω]` with unit integral for `ω > 0`. -/
def boxKernel (ω x : ℝ) : ℝ :=
  if x ∈ Icc ω (2 * ω) then ω⁻¹ else 0

/-- `m`-fold self-convolution of `boxKernel ω` (`0` for `m = 0`). -/
def iterConv (ω : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, x => boxKernel ω x
  | m + 2, x => ∫ y : ℝ, iterConv ω (m + 1) y * boxKernel ω (x - y)

/-- Convolution of `iterConv ω₁ m₁` and `iterConv ω₂ m₂`. -/
def pairConv (ω₁ ω₂ : ℝ) (m₁ m₂ : ℕ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, iterConv ω₁ m₁ (x - y) * iterConv ω₂ m₂ y

/-- Exponentially weighted smooth test function `u ↦ exp (-u) * pairConv ω₁ ω₂ m₁ m₂ u`. -/
def pairWeight (ω₁ ω₂ : ℝ) (m₁ m₂ : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-u) * pairConv ω₁ ω₂ m₁ m₂ u

theorem boxKernel_nonneg {ω : ℝ} (hω : 0 < ω) (x : ℝ) : 0 ≤ boxKernel ω x := by
  unfold boxKernel
  split_ifs
  · positivity
  · exact le_rfl

theorem boxKernel_le_inv {ω : ℝ} (hω : 0 < ω) (x : ℝ) : boxKernel ω x ≤ ω⁻¹ := by
  unfold boxKernel
  split_ifs
  · exact le_rfl
  · positivity

theorem boxKernel_eq_zero_of_notMem {ω x : ℝ} (hx : x ∉ Icc ω (2 * ω)) :
    boxKernel ω x = 0 := by
  simp [boxKernel, hx]

theorem measurable_boxKernel (ω : ℝ) : Measurable (boxKernel ω) :=
  measurable_const.ite measurableSet_Icc measurable_const

theorem boxKernel_eq_indicator (ω : ℝ) :
    boxKernel ω = (Icc ω (2 * ω)).indicator (fun _ ↦ ω⁻¹) := by
  funext x
  simp [boxKernel, Set.indicator]

theorem integrable_boxKernel (ω : ℝ) : Integrable (boxKernel ω) := by
  rw [boxKernel_eq_indicator]
  exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

theorem integral_boxKernel {ω : ℝ} (hω : 0 < ω) : ∫ x : ℝ, boxKernel ω x = 1 := by
  rw [boxKernel_eq_indicator, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  field_simp [hω.ne']
  ring

theorem iterConv_nonneg {ω : ℝ} (hω : 0 < ω) : ∀ (m : ℕ) (x : ℝ), 0 ≤ iterConv ω m x
  | 0, _ => le_rfl
  | 1, x => boxKernel_nonneg hω x
  | m + 2, x => integral_nonneg fun y ↦
      mul_nonneg (iterConv_nonneg hω (m + 1) y) (boxKernel_nonneg hω (x - y))

theorem iterConv_eq_zero_of_notMem {ω : ℝ} (hω : 0 < ω) :
    ∀ (m : ℕ) {x : ℝ}, x ∉ Icc ((m : ℝ) * ω) (2 * (m : ℝ) * ω) → iterConv ω m x = 0
  | 0, _, _ => rfl
  | 1, x, hx => boxKernel_eq_zero_of_notMem (by simpa using hx)
  | m + 2, x, hx => by
    simp only [iterConv]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.zero_apply]
    by_cases hy : y ∈ Icc (((m + 1 : ℕ) : ℝ) * ω) (2 * ((m + 1 : ℕ) : ℝ) * ω)
    · have hxy : x - y ∉ Icc ω (2 * ω) := by
        intro hmem
        apply hx
        refine ⟨?_, ?_⟩ <;> push_cast at hy ⊢ <;> linarith [hy.1, hy.2, hmem.1, hmem.2]
      rw [boxKernel_eq_zero_of_notMem hxy, mul_zero]
    · rw [iterConv_eq_zero_of_notMem hω (m + 1) hy, zero_mul]

/-- Rewrite `iterConv ω (m + 2) x` as an interval integral over `[x - 2ω, x - ω]`. -/
theorem iterConv_succ_eq_intervalIntegral {ω : ℝ} (hω : 0 < ω) (m : ℕ) (x : ℝ) :
    iterConv ω (m + 2) x = ω⁻¹ * ∫ y in (x - 2 * ω)..(x - ω), iterConv ω (m + 1) y := by
  simp only [iterConv]
  have hfun : (fun y : ℝ ↦ iterConv ω (m + 1) y * boxKernel ω (x - y)) =
      (Icc (x - 2 * ω) (x - ω)).indicator (fun y ↦ iterConv ω (m + 1) y * ω⁻¹) := by
    funext y
    simp only [boxKernel, Set.indicator, mem_Icc]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 ⟨by linarith [h1.2], by linarith [h1.1]⟩
    · exfalso; exact h1 ⟨by linarith [h2.2], by linarith [h2.1]⟩
    · rw [mul_zero]
  rw [hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : x - 2 * ω ≤ x - ω),
    intervalIntegral.integral_mul_const, mul_comm]

theorem iterConv_le_and_integral {ω : ℝ} (hω : 0 < ω) :
    ∀ (m : ℕ), 1 ≤ m →
      Measurable (iterConv ω m) ∧
      Integrable (iterConv ω m) ∧
      (∀ x, iterConv ω m x ≤ ω⁻¹) ∧
      ∫ x : ℝ, iterConv ω m x = 1
  | 0, hm => by omega
  | 1, _ => ⟨measurable_boxKernel ω, integrable_boxKernel ω, boxKernel_le_inv hω,
      integral_boxKernel hω⟩
  | m + 2, _ => by
    obtain ⟨hmeas, hint, hle, hint1⟩ := iterConv_le_and_integral hω (m + 1) (by omega)
    have hcont : Continuous (iterConv ω (m + 2)) := by
      let F : ℝ → ℝ := fun t ↦ ∫ y in (0 : ℝ)..t, iterConv ω (m + 1) y
      have hF : Continuous F :=
        intervalIntegral.continuous_primitive (fun a b ↦ hint.intervalIntegrable) 0
      have heq : iterConv ω (m + 2) = fun x ↦ ω⁻¹ * (F (x - ω) - F (x - 2 * ω)) := by
        funext x
        rw [iterConv_succ_eq_intervalIntegral hω m x]
        congr 1
        have hsub := intervalIntegral.integral_add_adjacent_intervals
          (hint.intervalIntegrable (a := 0) (b := x - 2 * ω))
          (hint.intervalIntegrable (a := x - 2 * ω) (b := x - ω))
        dsimp only [F]
        linarith
      rw [heq]
      exact continuous_const.mul ((hF.comp (continuous_id.sub continuous_const)).sub
        (hF.comp (continuous_id.sub continuous_const)))
    have hle' : ∀ x, iterConv ω (m + 2) x ≤ ω⁻¹ := fun x ↦ by
      simp only [iterConv]
      calc ∫ y : ℝ, iterConv ω (m + 1) y * boxKernel ω (x - y)
          ≤ ∫ y : ℝ, iterConv ω (m + 1) y * ω⁻¹ := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y ↦
              mul_nonneg (iterConv_nonneg hω (m + 1) y) (boxKernel_nonneg hω (x - y)))
              (hint.mul_const ω⁻¹) (Filter.Eventually.of_forall fun y ↦
                mul_le_mul_of_nonneg_left (boxKernel_le_inv hω _) (iterConv_nonneg hω (m + 1) y))
        _ = (∫ y : ℝ, iterConv ω (m + 1) y) * ω⁻¹ := integral_mul_const _ _
        _ = ω⁻¹ := by rw [hint1, one_mul]
    have hint' : Integrable (iterConv ω (m + 2)) := by
      have hdom : Integrable
          ((Icc (((m + 2 : ℕ) : ℝ) * ω) (2 * ((m + 2 : ℕ) : ℝ) * ω)).indicator (fun _ ↦ ω⁻¹)) :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (iterConv_nonneg hω (m + 2) x)]
      by_cases hx : x ∈ Icc (((m + 2 : ℕ) : ℝ) * ω) (2 * ((m + 2 : ℕ) : ℝ) * ω)
      · rw [Set.indicator_of_mem hx]; exact hle' x
      · rw [Set.indicator_of_notMem hx, iterConv_eq_zero_of_notMem hω (m + 2) hx]
    have hprod_int : Integrable (Function.uncurry fun x y : ℝ ↦
        iterConv ω (m + 1) y * boxKernel ω (x - y)) (volume.prod volume) := by
      set A : Set (ℝ × ℝ) :=
        Icc (((m + 2 : ℕ) : ℝ) * ω) (2 * ((m + 2 : ℕ) : ℝ) * ω) ×ˢ
          Icc (((m + 1 : ℕ) : ℝ) * ω) (2 * ((m + 1 : ℕ) : ℝ) * ω)
      have hA_meas : MeasurableSet A := measurableSet_Icc.prod measurableSet_Icc
      have hA_fin : (volume.prod volume) A ≠ ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
      have hdom : Integrable (A.indicator (fun _ : ℝ × ℝ ↦ ω⁻¹ * ω⁻¹)) (volume.prod volume) :=
        (integrableOn_const (hs := hA_fin)).integrable_indicator hA_meas
      have hfm : AEStronglyMeasurable
          (Function.uncurry fun x y : ℝ ↦ iterConv ω (m + 1) y * boxKernel ω (x - y))
          (volume.prod volume) :=
        ((hmeas.comp measurable_snd).mul
          ((measurable_boxKernel ω).comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
      refine hdom.mono' hfm (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [Function.uncurry, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (iterConv_nonneg hω (m + 1) p.2)
          (boxKernel_nonneg hω (p.1 - p.2)))]
      by_cases hp : p ∈ A
      · rw [Set.indicator_of_mem hp]
        exact mul_le_mul (hle p.2) (boxKernel_le_inv hω _) (boxKernel_nonneg hω _) (by positivity)
      · rw [Set.indicator_of_notMem hp]
        by_cases hy : p.2 ∈ Icc (((m + 1 : ℕ) : ℝ) * ω) (2 * ((m + 1 : ℕ) : ℝ) * ω)
        · have hxy : p.1 - p.2 ∉ Icc ω (2 * ω) := by
            intro hmem
            apply hp
            refine ⟨⟨?_, ?_⟩, hy⟩ <;> push_cast at hy ⊢ <;> linarith [hy.1, hy.2, hmem.1, hmem.2]
          rw [boxKernel_eq_zero_of_notMem hxy, mul_zero]
        · rw [iterConv_eq_zero_of_notMem hω (m + 1) hy, zero_mul]
    have hint1' : ∫ x : ℝ, iterConv ω (m + 2) x = 1 := by
      simp only [iterConv]
      rw [integral_integral_swap hprod_int]
      have hinner : ∀ y : ℝ, ∫ x : ℝ, iterConv ω (m + 1) y * boxKernel ω (x - y) =
          iterConv ω (m + 1) y := fun y ↦ by
        rw [integral_const_mul, integral_sub_right_eq_self (boxKernel ω) y, integral_boxKernel hω,
          mul_one]
      simp_rw [hinner]
      exact hint1
    exact ⟨hcont.measurable, hint', hle', hint1'⟩

theorem measurable_iterConv {ω : ℝ} (hω : 0 < ω) : ∀ (m : ℕ), Measurable (iterConv ω m)
  | 0 => measurable_const
  | m + 1 => (iterConv_le_and_integral hω (m + 1) (by omega)).1

theorem integrable_iterConv {ω : ℝ} (hω : 0 < ω) : ∀ (m : ℕ), Integrable (iterConv ω m)
  | 0 => integrable_zero _ _ _
  | m + 1 => (iterConv_le_and_integral hω (m + 1) (by omega)).2.1

theorem iterConv_le_inv {ω : ℝ} (hω : 0 < ω) {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    iterConv ω m x ≤ ω⁻¹ :=
  (iterConv_le_and_integral hω m hm).2.2.1 x

theorem integral_iterConv {ω : ℝ} (hω : 0 < ω) {m : ℕ} (hm : 1 ≤ m) :
    ∫ x : ℝ, iterConv ω m x = 1 :=
  (iterConv_le_and_integral hω m hm).2.2.2

theorem continuous_iterConv {ω : ℝ} (hω : 0 < ω) {m : ℕ} (hm : 2 ≤ m) :
    Continuous (iterConv ω m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hint := integrable_iterConv hω (k + 1)
  let F : ℝ → ℝ := fun t ↦ ∫ y in (0 : ℝ)..t, iterConv ω (k + 1) y
  have hF : Continuous F :=
    intervalIntegral.continuous_primitive (fun a b ↦ hint.intervalIntegrable) 0
  have heq : iterConv ω (k + 2) = fun x ↦ ω⁻¹ * (F (x - ω) - F (x - 2 * ω)) := by
    funext x
    rw [iterConv_succ_eq_intervalIntegral hω k x]
    congr 1
    have hsub := intervalIntegral.integral_add_adjacent_intervals
      (hint.intervalIntegrable (a := 0) (b := x - 2 * ω))
      (hint.intervalIntegrable (a := x - 2 * ω) (b := x - ω))
    dsimp only [F]
    linarith
  rw [heq]
  exact continuous_const.mul ((hF.comp (continuous_id.sub continuous_const)).sub
    (hF.comp (continuous_id.sub continuous_const)))

theorem pairConv_nonneg {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (m₁ m₂ : ℕ) (x : ℝ) :
    0 ≤ pairConv ω₁ ω₂ m₁ m₂ x :=
  integral_nonneg fun y ↦ mul_nonneg (iterConv_nonneg hω₁ m₁ (x - y)) (iterConv_nonneg hω₂ m₂ y)

theorem pairConv_eq_zero_of_notMem {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (m₁ m₂ : ℕ)
    {x : ℝ} (hx : x ∉ Icc ((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂)
      (2 * (m₁ : ℝ) * ω₁ + 2 * (m₂ : ℝ) * ω₂)) :
    pairConv ω₁ ω₂ m₁ m₂ x = 0 := by
  unfold pairConv
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hy : y ∈ Icc ((m₂ : ℝ) * ω₂) (2 * (m₂ : ℝ) * ω₂)
  · have hxy : x - y ∉ Icc ((m₁ : ℝ) * ω₁) (2 * (m₁ : ℝ) * ω₁) := fun hmem ↦
      hx ⟨by linarith [hy.1, hmem.1], by linarith [hy.2, hmem.2]⟩
    rw [iterConv_eq_zero_of_notMem hω₁ m₁ hxy, zero_mul]
  · rw [iterConv_eq_zero_of_notMem hω₂ m₂ hy, mul_zero]

theorem pairConv_le_inv {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (x : ℝ) :
    pairConv ω₁ ω₂ m₁ m₂ x ≤ ω₁⁻¹ := by
  unfold pairConv
  calc ∫ y : ℝ, iterConv ω₁ m₁ (x - y) * iterConv ω₂ m₂ y
      ≤ ∫ y : ℝ, ω₁⁻¹ * iterConv ω₂ m₂ y := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y ↦
          mul_nonneg (iterConv_nonneg hω₁ m₁ (x - y)) (iterConv_nonneg hω₂ m₂ y))
          ((integrable_iterConv hω₂ m₂).const_mul ω₁⁻¹) (Filter.Eventually.of_forall fun y ↦
            mul_le_mul_of_nonneg_right (iterConv_le_inv hω₁ hm₁ _) (iterConv_nonneg hω₂ m₂ y))
    _ = ω₁⁻¹ * ∫ y : ℝ, iterConv ω₂ m₂ y := integral_const_mul _ _
    _ = ω₁⁻¹ := by rw [integral_iterConv hω₂ hm₂, mul_one]

theorem continuous_pairConv {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) {m₁ m₂ : ℕ}
    (hm₁ : 2 ≤ m₁) : Continuous (pairConv ω₁ ω₂ m₁ m₂) := by
  have hc₁ := continuous_iterConv hω₁ hm₁
  refine MeasureTheory.continuous_of_dominated
    (bound := fun y ↦ ω₁⁻¹ * iterConv ω₂ m₂ y) ?_ ?_
    ((integrable_iterConv hω₂ m₂).const_mul ω₁⁻¹) ?_
  · intro x
    exact ((hc₁.comp (continuous_const.sub continuous_id)).measurable.mul
      (measurable_iterConv hω₂ m₂)).aestronglyMeasurable
  · intro x
    refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (iterConv_nonneg hω₁ m₁ _)
      (iterConv_nonneg hω₂ m₂ y))]
    exact mul_le_mul_of_nonneg_right (iterConv_le_inv hω₁ (by omega) _)
      (iterConv_nonneg hω₂ m₂ y)
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    exact (hc₁.comp (continuous_id.sub continuous_const)).mul continuous_const

theorem integrable_pairConv {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) {m₁ m₂ : ℕ}
    (hm₁ : 2 ≤ m₁) (hm₂ : 1 ≤ m₂) : Integrable (pairConv ω₁ ω₂ m₁ m₂) := by
  set a : ℝ := (m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂
  set b : ℝ := 2 * (m₁ : ℝ) * ω₁ + 2 * (m₂ : ℝ) * ω₂
  have hdom : Integrable ((Icc a b).indicator (fun _ ↦ ω₁⁻¹)) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  refine hdom.mono' (continuous_pairConv hω₁ hω₂ hm₁).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pairConv_nonneg hω₁ hω₂ m₁ m₂ x)]
  by_cases hx : x ∈ Icc a b
  · rw [Set.indicator_of_mem hx]; exact pairConv_le_inv hω₁ hω₂ (by omega) hm₂ x
  · rw [Set.indicator_of_notMem hx, pairConv_eq_zero_of_notMem hω₁ hω₂ m₁ m₂ hx]

theorem pairWeight_nonneg {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (m₁ m₂ : ℕ) (u : ℝ) :
    0 ≤ pairWeight ω₁ ω₂ m₁ m₂ u :=
  mul_nonneg (Real.exp_pos _).le (pairConv_nonneg hω₁ hω₂ m₁ m₂ u)

theorem pairWeight_eq_zero_of_notMem {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (m₁ m₂ : ℕ)
    {u : ℝ} (hu : u ∉ Icc ((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂)
      (2 * (m₁ : ℝ) * ω₁ + 2 * (m₂ : ℝ) * ω₂)) :
    pairWeight ω₁ ω₂ m₁ m₂ u = 0 := by
  rw [pairWeight, pairConv_eq_zero_of_notMem hω₁ hω₂ m₁ m₂ hu, mul_zero]

theorem pairWeight_le {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (u : ℝ) :
    pairWeight ω₁ ω₂ m₁ m₂ u ≤ ω₁⁻¹ * Real.exp (-u) := by
  rw [pairWeight, mul_comm]
  exact mul_le_mul_of_nonneg_right (pairConv_le_inv hω₁ hω₂ hm₁ hm₂ u) (Real.exp_pos _).le

/-! ### 2. Entire Mellin kernels and Laplace transform identities -/

/-- Entire Laplace transform of `boxKernel ω`:
`(exp (2 ω s) - exp (ω s)) / (ω s)` (`1` at `0`). -/
def mellinBox (ω : ℝ) (s : ℂ) : ℂ :=
  if s = 0 then 1
  else (Complex.exp (2 * (ω : ℂ) * s) - Complex.exp ((ω : ℂ) * s)) / ((ω : ℂ) * s)

/-- `m`-th power of `mellinBox ω`. -/
def boxMellinKernel (ω : ℝ) (m : ℕ) (s : ℂ) : ℂ :=
  mellinBox ω s ^ m

/-- Shifted Mellin kernel `s ↦ boxMellinKernel ω m (s - 1)` normalized so `chebKernel ω m 1 = 1`. -/
def chebKernel (ω : ℝ) (m : ℕ) (s : ℂ) : ℂ :=
  boxMellinKernel ω m (s - 1)

/-- Product Mellin kernel `chebKernel ω₁ m₁ s * chebKernel ω₂ m₂ s`. -/
def pairKernel (ω₁ ω₂ : ℝ) (m₁ m₂ : ℕ) (s : ℂ) : ℂ :=
  chebKernel ω₁ m₁ s * chebKernel ω₂ m₂ s

@[simp]
theorem mellinBox_zero (ω : ℝ) : mellinBox ω 0 = 1 := by
  simp [mellinBox]

@[simp]
theorem chebKernel_one (ω : ℝ) (m : ℕ) : chebKernel ω m 1 = 1 := by
  simp [chebKernel, boxMellinKernel]

@[simp]
theorem pairKernel_one (ω₁ ω₂ : ℝ) (m₁ m₂ : ℕ) : pairKernel ω₁ ω₂ m₁ m₂ 1 = 1 := by
  simp [pairKernel]

/-- Exact integral representation `mellinBox ω s = ω⁻¹ * ∫ x in ω..(2ω), exp (s * x)`. -/
theorem mellinBox_eq_intervalIntegral {ω : ℝ} (hω : 0 < ω) (s : ℂ) :
    mellinBox ω s = ((ω : ℂ)⁻¹) * ∫ x in ω..(2 * ω), Complex.exp (s * (x : ℂ)) := by
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  by_cases hs : s = 0
  · subst hs
    simp only [mellinBox_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, mul_one]
    have hsub : ((2 * ω - ω : ℝ) : ℂ) = (ω : ℂ) := by push_cast; ring
    rw [hsub, inv_mul_cancel₀ hωc]
  · simp only [mellinBox, hs, ↓reduceIte]
    have hderiv : ∀ x ∈ uIcc ω (2 * ω),
        HasDerivAt (fun y : ℝ ↦ Complex.exp (s * (y : ℂ)) / s) (Complex.exp (s * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ ↦ s * (y : ℂ)) s x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul s
      have h2 := h1.cexp.div_const s
      simpa [mul_div_cancel_right₀ _ hs] using h2
    have hcont : Continuous (fun y : ℝ ↦ Complex.exp (s * (y : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable ω (2 * ω))]
    have h2 : s * ((2 * ω : ℝ) : ℂ) = 2 * (ω : ℂ) * s := by push_cast; ring
    have h1 : s * (ω : ℂ) = (ω : ℂ) * s := by ring
    rw [h2, h1]
    field_simp [hωc, hs]

/-- Exact Lebesgue integral representation `mellinBox ω s = ∫ x, boxKernel ω x * exp (s * x)`. -/
theorem mellinBox_eq_integral {ω : ℝ} (hω : 0 < ω) (s : ℂ) :
    mellinBox ω s = ∫ x : ℝ, (boxKernel ω x : ℂ) * Complex.exp (s * (x : ℂ)) := by
  rw [mellinBox_eq_intervalIntegral hω s,
    intervalIntegral.integral_of_le (by linarith : ω ≤ 2 * ω), ← integral_Icc_eq_integral_Ioc,
    ← integral_const_mul, ← integral_indicator measurableSet_Icc]
  congr 1; funext x
  simp only [boxKernel, Set.indicator]
  split_ifs <;> simp

theorem differentiable_mellinBox {ω : ℝ} (hω : 0 < ω) : Differentiable ℂ (mellinBox ω) := by
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  let f : ℂ → ℂ := fun z ↦ Complex.exp ((ω : ℂ) * z)
  have hf_diff : Differentiable ℂ f :=
    Complex.differentiable_exp.comp (differentiable_id.const_mul _)
  have hd_diff : Differentiable ℂ (dslope f 0) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf_diff.differentiableOn
  have heq : mellinBox ω = fun s ↦ (ω : ℂ)⁻¹ * Complex.exp ((ω : ℂ) * s) * dslope f 0 s := by
    funext s
    by_cases hs : s = 0
    · subst hs
      have hderiv : deriv f 0 = (ω : ℂ) := by
        have h1 : HasDerivAt f (Complex.exp ((ω : ℂ) * 0) * (ω : ℂ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (ω : ℂ)).cexp
        simpa using h1.deriv
      simp [mellinBox, dslope_same, hderiv, inv_mul_cancel₀ hωc]
    · simp only [mellinBox, hs, ↓reduceIte, dslope_of_ne _ hs, slope_def_field, sub_zero, f,
        mul_zero, Complex.exp_zero]
      have hexp2 : Complex.exp ((ω : ℂ) * s) * Complex.exp ((ω : ℂ) * s) =
          Complex.exp (2 * (ω : ℂ) * s) := by
        rw [← Complex.exp_add]; congr 1; ring
      field_simp [hωc, hs]
      linear_combination -hexp2
  rw [heq]
  exact ((differentiable_const _).mul hf_diff).mul hd_diff

theorem differentiable_boxMellinKernel {ω : ℝ} (hω : 0 < ω) (m : ℕ) :
    Differentiable ℂ (boxMellinKernel ω m) :=
  (differentiable_mellinBox hω).pow m

theorem differentiable_chebKernel {ω : ℝ} (hω : 0 < ω) (m : ℕ) :
    Differentiable ℂ (chebKernel ω m) :=
  (differentiable_boxMellinKernel hω m).comp (differentiable_id.sub (differentiable_const 1))

theorem differentiable_pairKernel {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (m₁ m₂ : ℕ) :
    Differentiable ℂ (pairKernel ω₁ ω₂ m₁ m₂) :=
  (differentiable_chebKernel hω₁ m₁).mul (differentiable_chebKernel hω₂ m₂)

/-- Laplace transform of `iterConv ω m` equals `boxMellinKernel ω m` for `m ≥ 1`. -/
theorem integral_iterConv_mul_cexp {ω : ℝ} (hω : 0 < ω) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ s : ℂ,
      ∫ x : ℝ, (iterConv ω m x : ℂ) * Complex.exp (s * (x : ℂ)) = boxMellinKernel ω m s
  | 0, hm, _ => by omega
  | 1, _, s => by
    simp only [iterConv, boxMellinKernel, pow_one]
    exact (mellinBox_eq_integral hω s).symm
  | m + 2, _, s => by
    have ih := integral_iterConv_mul_cexp hω (m := m + 1) (by omega) s
    set A : Set (ℝ × ℝ) :=
      Icc (((m + 2 : ℕ) : ℝ) * ω) (2 * ((m + 2 : ℕ) : ℝ) * ω) ×ˢ
        Icc (((m + 1 : ℕ) : ℝ) * ω) (2 * ((m + 1 : ℕ) : ℝ) * ω)
    set M : ℝ := Real.exp (|s.re| * (2 * ((m + 2 : ℕ) : ℝ) * ω))
    have hprod_int : Integrable (Function.uncurry fun x y : ℝ ↦
        (iterConv ω (m + 1) y : ℂ) * (boxKernel ω (x - y) : ℂ) * Complex.exp (s * (x : ℂ)))
        (volume.prod volume) := by
      have hA_meas : MeasurableSet A := measurableSet_Icc.prod measurableSet_Icc
      have hA_fin : (volume.prod volume) A ≠ ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
      have hdom : Integrable (A.indicator (fun _ : ℝ × ℝ ↦ ω⁻¹ * ω⁻¹ * M))
          (volume.prod volume) :=
        (integrableOn_const (hs := hA_fin)).integrable_indicator hA_meas
      have hfm : AEStronglyMeasurable (Function.uncurry fun x y : ℝ ↦
          (iterConv ω (m + 1) y : ℂ) * (boxKernel ω (x - y) : ℂ) * Complex.exp (s * (x : ℂ)))
          (volume.prod volume) :=
        (((Complex.continuous_ofReal.measurable.comp ((measurable_iterConv hω (m + 1)).comp
          measurable_snd)).mul (Complex.continuous_ofReal.measurable.comp
          ((measurable_boxKernel ω).comp (measurable_fst.sub measurable_snd)))).mul
          (Complex.continuous_exp.measurable.comp (measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp measurable_fst)))).aestronglyMeasurable
      refine hdom.mono' hfm (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [Function.uncurry, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (iterConv_nonneg hω (m + 1) p.2),
        abs_of_nonneg (boxKernel_nonneg hω (p.1 - p.2)),
        Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      by_cases hp : p ∈ A
      · rw [Set.indicator_of_mem hp]
        have hx0 : 0 ≤ p.1 := le_trans (by positivity) hp.1.1
        have hre : s.re * p.1 ≤ |s.re| * (2 * ((m + 2 : ℕ) : ℝ) * ω) := by
          calc s.re * p.1 ≤ |s.re| * p.1 :=
                mul_le_mul_of_nonneg_right (le_abs_self s.re) hx0
            _ ≤ |s.re| * (2 * ((m + 2 : ℕ) : ℝ) * ω) :=
                mul_le_mul_of_nonneg_left hp.1.2 (abs_nonneg _)
        have hexp : Real.exp (s.re * p.1) ≤ M := Real.exp_le_exp.mpr hre
        have h1 : iterConv ω (m + 1) p.2 * boxKernel ω (p.1 - p.2) ≤ ω⁻¹ * ω⁻¹ :=
          mul_le_mul (iterConv_le_inv hω (by omega) _) (boxKernel_le_inv hω _)
            (boxKernel_nonneg hω _) (by positivity)
        exact mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
      · rw [Set.indicator_of_notMem hp]
        by_cases hy : p.2 ∈ Icc (((m + 1 : ℕ) : ℝ) * ω) (2 * ((m + 1 : ℕ) : ℝ) * ω)
        · have hxy : p.1 - p.2 ∉ Icc ω (2 * ω) := fun hmem ↦
            hp ⟨⟨by push_cast at hy ⊢; linarith [hy.1, hmem.1],
              by push_cast at hy ⊢; linarith [hy.2, hmem.2]⟩, hy⟩
          rw [boxKernel_eq_zero_of_notMem hxy, mul_zero, zero_mul]
        · rw [iterConv_eq_zero_of_notMem hω (m + 1) hy, zero_mul, zero_mul]
    have hstep1 : ∫ x : ℝ, (iterConv ω (m + 2) x : ℂ) * Complex.exp (s * (x : ℂ)) =
        ∫ x : ℝ, ∫ y : ℝ, (iterConv ω (m + 1) y : ℂ) * (boxKernel ω (x - y) : ℂ) *
          Complex.exp (s * (x : ℂ)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [iterConv]
      have hof : ((∫ y : ℝ, iterConv ω (m + 1) y * boxKernel ω (x - y) : ℝ) : ℂ) =
          ∫ y : ℝ, ((iterConv ω (m + 1) y * boxKernel ω (x - y) : ℝ) : ℂ) :=
        (integral_ofReal (𝕜 := ℂ)).symm
      rw [hof, ← integral_mul_const]
      congr 1; funext y; push_cast; rfl
    rw [hstep1, integral_integral_swap hprod_int]
    have hinner : ∀ y : ℝ,
        ∫ x : ℝ, (iterConv ω (m + 1) y : ℂ) * (boxKernel ω (x - y) : ℂ) *
            Complex.exp (s * (x : ℂ)) =
          (iterConv ω (m + 1) y : ℂ) * Complex.exp (s * (y : ℂ)) * mellinBox ω s := fun y ↦ by
      have hrew : (fun x : ℝ ↦ (iterConv ω (m + 1) y : ℂ) * (boxKernel ω (x - y) : ℂ) *
            Complex.exp (s * (x : ℂ))) =
          fun x : ℝ ↦ ((iterConv ω (m + 1) y : ℂ) * Complex.exp (s * (y : ℂ))) *
            ((boxKernel ω (x - y) : ℂ) * Complex.exp (s * ((x - y : ℝ) : ℂ))) := by
        funext x
        have hexp : Complex.exp (s * (x : ℂ)) =
            Complex.exp (s * (y : ℂ)) * Complex.exp (s * ((x - y : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      rw [hrew, integral_const_mul,
        integral_sub_right_eq_self (fun z : ℝ ↦ (boxKernel ω z : ℂ) * Complex.exp (s * (z : ℂ))) y,
        ← mellinBox_eq_integral hω s]
    simp_rw [hinner, integral_mul_const, ih, boxMellinKernel, pow_succ]

/-- Laplace transform of `pairConv ω₁ ω₂ m₁ m₂` equals
`boxMellinKernel ω₁ m₁ s * boxMellinKernel ω₂ m₂ s`. -/
theorem integral_pairConv_mul_cexp {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (s : ℂ) :
    ∫ x : ℝ, (pairConv ω₁ ω₂ m₁ m₂ x : ℂ) * Complex.exp (s * (x : ℂ)) =
      boxMellinKernel ω₁ m₁ s * boxMellinKernel ω₂ m₂ s := by
  set a : ℝ := (m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂
  set b : ℝ := 2 * (m₁ : ℝ) * ω₁ + 2 * (m₂ : ℝ) * ω₂
  set A : Set (ℝ × ℝ) := Icc a b ×ˢ Icc ((m₂ : ℝ) * ω₂) (2 * (m₂ : ℝ) * ω₂)
  set M : ℝ := Real.exp (|s.re| * b)
  have hprod_int : Integrable (Function.uncurry fun x y : ℝ ↦
      (iterConv ω₁ m₁ (x - y) : ℂ) * (iterConv ω₂ m₂ y : ℂ) * Complex.exp (s * (x : ℂ)))
      (volume.prod volume) := by
    have hA_meas : MeasurableSet A := measurableSet_Icc.prod measurableSet_Icc
    have hA_fin : (volume.prod volume) A ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
    have hdom : Integrable (A.indicator (fun _ : ℝ × ℝ ↦ ω₁⁻¹ * ω₂⁻¹ * M))
        (volume.prod volume) :=
      (integrableOn_const (hs := hA_fin)).integrable_indicator hA_meas
    have hfm : AEStronglyMeasurable (Function.uncurry fun x y : ℝ ↦
        (iterConv ω₁ m₁ (x - y) : ℂ) * (iterConv ω₂ m₂ y : ℂ) * Complex.exp (s * (x : ℂ)))
        (volume.prod volume) :=
      (((Complex.continuous_ofReal.measurable.comp ((measurable_iterConv hω₁ m₁).comp
        (measurable_fst.sub measurable_snd))).mul (Complex.continuous_ofReal.measurable.comp
        ((measurable_iterConv hω₂ m₂).comp measurable_snd))).mul
        (Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp measurable_fst)))).aestronglyMeasurable
    refine hdom.mono' hfm (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Function.uncurry, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (iterConv_nonneg hω₁ m₁ (p.1 - p.2)),
      abs_of_nonneg (iterConv_nonneg hω₂ m₂ p.2),
      Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    by_cases hp : p ∈ A
    · rw [Set.indicator_of_mem hp]
      have hx0 : 0 ≤ p.1 := le_trans (by positivity) hp.1.1
      have hre : s.re * p.1 ≤ |s.re| * b :=
        (mul_le_mul_of_nonneg_right (le_abs_self s.re) hx0).trans
          (mul_le_mul_of_nonneg_left hp.1.2 (abs_nonneg _))
      have h1 : iterConv ω₁ m₁ (p.1 - p.2) * iterConv ω₂ m₂ p.2 ≤ ω₁⁻¹ * ω₂⁻¹ :=
        mul_le_mul (iterConv_le_inv hω₁ hm₁ _) (iterConv_le_inv hω₂ hm₂ _)
          (iterConv_nonneg hω₂ m₂ _) (by positivity)
      exact mul_le_mul h1 (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (by positivity)
    · rw [Set.indicator_of_notMem hp]
      by_cases hy : p.2 ∈ Icc ((m₂ : ℝ) * ω₂) (2 * (m₂ : ℝ) * ω₂)
      · have hxy : p.1 - p.2 ∉ Icc ((m₁ : ℝ) * ω₁) (2 * (m₁ : ℝ) * ω₁) := fun hmem ↦
          hp ⟨⟨by dsimp only [a]; linarith [hy.1, hmem.1],
            by dsimp only [b]; linarith [hy.2, hmem.2]⟩, hy⟩
        rw [iterConv_eq_zero_of_notMem hω₁ m₁ hxy, zero_mul, zero_mul]
      · rw [iterConv_eq_zero_of_notMem hω₂ m₂ hy, mul_zero, zero_mul]
  have hstep1 : ∫ x : ℝ, (pairConv ω₁ ω₂ m₁ m₂ x : ℂ) * Complex.exp (s * (x : ℂ)) =
      ∫ x : ℝ, ∫ y : ℝ, (iterConv ω₁ m₁ (x - y) : ℂ) * (iterConv ω₂ m₂ y : ℂ) *
        Complex.exp (s * (x : ℂ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    unfold pairConv
    have hof : ((∫ y : ℝ, iterConv ω₁ m₁ (x - y) * iterConv ω₂ m₂ y : ℝ) : ℂ) =
        ∫ y : ℝ, ((iterConv ω₁ m₁ (x - y) * iterConv ω₂ m₂ y : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    rw [hof, ← integral_mul_const]
    congr 1; funext y; push_cast; rfl
  rw [hstep1, integral_integral_swap hprod_int]
  have hinner : ∀ y : ℝ,
      ∫ x : ℝ, (iterConv ω₁ m₁ (x - y) : ℂ) * (iterConv ω₂ m₂ y : ℂ) *
          Complex.exp (s * (x : ℂ)) =
        (iterConv ω₂ m₂ y : ℂ) * Complex.exp (s * (y : ℂ)) * boxMellinKernel ω₁ m₁ s := fun y ↦ by
    have hrew : (fun x : ℝ ↦ (iterConv ω₁ m₁ (x - y) : ℂ) * (iterConv ω₂ m₂ y : ℂ) *
          Complex.exp (s * (x : ℂ))) =
        fun x : ℝ ↦ ((iterConv ω₂ m₂ y : ℂ) * Complex.exp (s * (y : ℂ))) *
          ((iterConv ω₁ m₁ (x - y) : ℂ) * Complex.exp (s * ((x - y : ℝ) : ℂ))) := by
      funext x
      have hexp : Complex.exp (s * (x : ℂ)) =
          Complex.exp (s * (y : ℂ)) * Complex.exp (s * ((x - y : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [hrew, integral_const_mul,
      integral_sub_right_eq_self (fun z : ℝ ↦ (iterConv ω₁ m₁ z : ℂ) * Complex.exp (s * (z : ℂ))) y,
      integral_iterConv_mul_cexp hω₁ hm₁ s]
  simp_rw [hinner, integral_mul_const, integral_iterConv_mul_cexp hω₂ hm₂ s]
  ring

/-! ### 3. Norm bounds and vertical integrability -/

theorem norm_mellinBox_le_exp_of_re_nonpos {ω : ℝ} (hω : 0 < ω) {z : ℂ} (hz : z.re ≤ 0) :
    ‖mellinBox ω z‖ ≤ Real.exp (ω * z.re) := by
  rw [mellinBox_eq_intervalIntegral hω z, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hω]
  have hle : ω ≤ 2 * ω := by linarith
  have hbound : ‖∫ x in ω..(2 * ω), Complex.exp (z * (x : ℂ))‖ ≤
      Real.exp (ω * z.re) * (2 * ω - ω) := by
    have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := ω) (b := 2 * ω)
      (f := fun x : ℝ ↦ Complex.exp (z * (x : ℂ))) (C := Real.exp (ω * z.re)) (by
        intro x hx
        rw [Set.uIoc_of_le hle] at hx
        rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [hx.1]))
    rwa [abs_of_nonneg (by linarith)] at h0
  calc ω⁻¹ * ‖∫ x in ω..(2 * ω), Complex.exp (z * (x : ℂ))‖
      ≤ ω⁻¹ * (Real.exp (ω * z.re) * (2 * ω - ω)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = Real.exp (ω * z.re) := by field_simp [hω.ne']; ring

theorem norm_mellinBox_le_two_div_of_re_nonpos {ω : ℝ} (hω : 0 < ω) {z : ℂ} (hz : z.re ≤ 0)
    (hne : z ≠ 0) :
    ‖mellinBox ω z‖ ≤ 2 * Real.exp (ω * z.re) / (ω * ‖z‖) := by
  simp only [mellinBox, hne, ↓reduceIte, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hω]
  have hnum : ‖Complex.exp (2 * (ω : ℂ) * z) - Complex.exp ((ω : ℂ) * z)‖ ≤
      2 * Real.exp (ω * z.re) := by
    calc ‖Complex.exp (2 * (ω : ℂ) * z) - Complex.exp ((ω : ℂ) * z)‖
        ≤ ‖Complex.exp (2 * (ω : ℂ) * z)‖ + ‖Complex.exp ((ω : ℂ) * z)‖ := norm_sub_le _ _
      _ = Real.exp (2 * ω * z.re) + Real.exp (ω * z.re) := by
          rw [Complex.norm_exp, Complex.norm_exp]
          have h1 : (2 * (ω : ℂ) * z).re = 2 * ω * z.re := by simp [mul_assoc]
          have h2 : ((ω : ℂ) * z).re = ω * z.re := by simp
          rw [h1, h2]
      _ ≤ Real.exp (ω * z.re) + Real.exp (ω * z.re) :=
          add_le_add (Real.exp_le_exp.mpr (by nlinarith)) le_rfl
      _ = 2 * Real.exp (ω * z.re) := by ring
  exact div_le_div_of_nonneg_right hnum (by positivity)

theorem norm_mellinBox_le_exp_max {ω : ℝ} (hω : 0 < ω) (z : ℂ) :
    ‖mellinBox ω z‖ ≤ Real.exp (2 * ω * max z.re 0) := by
  rw [mellinBox_eq_intervalIntegral hω z, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hω]
  have hle : ω ≤ 2 * ω := by linarith
  have hbound : ‖∫ x in ω..(2 * ω), Complex.exp (z * (x : ℂ))‖ ≤
      Real.exp (2 * ω * max z.re 0) * (2 * ω - ω) := by
    have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := ω) (b := 2 * ω)
      (f := fun x : ℝ ↦ Complex.exp (z * (x : ℂ))) (C := Real.exp (2 * ω * max z.re 0)) (by
        intro x hx
        rw [Set.uIoc_of_le hle] at hx
        rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero]
        have hx0 : 0 ≤ x := by linarith [hx.1]
        have h1 : z.re * x ≤ max z.re 0 * (2 * ω) :=
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0).trans
            (mul_le_mul_of_nonneg_left hx.2 (le_max_right _ _))
        exact Real.exp_le_exp.mpr (by linarith))
    rwa [abs_of_nonneg (by linarith)] at h0
  calc ω⁻¹ * ‖∫ x in ω..(2 * ω), Complex.exp (z * (x : ℂ))‖
      ≤ ω⁻¹ * (Real.exp (2 * ω * max z.re 0) * (2 * ω - ω)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = Real.exp (2 * ω * max z.re 0) := by field_simp [hω.ne']; ring

theorem norm_mellinBox_le_two_div {ω : ℝ} (hω : 0 < ω) {z : ℂ} (hne : z ≠ 0) :
    ‖mellinBox ω z‖ ≤ 2 * Real.exp (2 * ω * max z.re 0) / (ω * ‖z‖) := by
  simp only [mellinBox, hne, ↓reduceIte, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hω]
  have hnum : ‖Complex.exp (2 * (ω : ℂ) * z) - Complex.exp ((ω : ℂ) * z)‖ ≤
      2 * Real.exp (2 * ω * max z.re 0) := by
    calc ‖Complex.exp (2 * (ω : ℂ) * z) - Complex.exp ((ω : ℂ) * z)‖
        ≤ ‖Complex.exp (2 * (ω : ℂ) * z)‖ + ‖Complex.exp ((ω : ℂ) * z)‖ := norm_sub_le _ _
      _ = Real.exp (2 * ω * z.re) + Real.exp (ω * z.re) := by
          rw [Complex.norm_exp, Complex.norm_exp]
          have h1 : (2 * (ω : ℂ) * z).re = 2 * ω * z.re := by simp [mul_assoc]
          have h2 : ((ω : ℂ) * z).re = ω * z.re := by simp
          rw [h1, h2]
      _ ≤ Real.exp (2 * ω * max z.re 0) + Real.exp (2 * ω * max z.re 0) := by
          have h1 : 2 * ω * z.re ≤ 2 * ω * max z.re 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
          have h2 : ω * z.re ≤ 2 * ω * max z.re 0 := by
            have ha : ω * z.re ≤ ω * max z.re 0 :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) hω.le
            have hb : 0 ≤ ω * max z.re 0 := mul_nonneg hω.le (le_max_right _ _)
            linarith
          exact add_le_add (Real.exp_le_exp.mpr h1) (Real.exp_le_exp.mpr h2)
      _ = 2 * Real.exp (2 * ω * max z.re 0) := by ring
  exact div_le_div_of_nonneg_right hnum (by positivity)

/-- Pointwise bound on a vertical line `σ + i t`: `‖boxMellinKernel ω m (σ + i t)‖ ≤ C / (1 + t^2)`
for `m ≥ 2`. -/
theorem norm_boxMellinKernel_vertical_le {ω : ℝ} (hω : 0 < ω) {m : ℕ} (hm : 2 ≤ m) (σ t : ℝ) :
    ‖boxMellinKernel ω m ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      2 * (2 * Real.exp (2 * ω * max σ 0)) ^ m * (1 + (ω⁻¹) ^ m) * (1 + t ^ 2)⁻¹ := by
  set E : ℝ := Real.exp (2 * ω * max σ 0)
  have hE_ge1 : 1 ≤ E := Real.one_le_exp (mul_nonneg (by positivity) (le_max_right _ _))
  set z : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hz_re : z.re = σ := by simp [z]
  rw [boxMellinKernel, norm_pow]
  by_cases ht : |t| ≤ 1
  · have h1 : ‖mellinBox ω z‖ ≤ E := by
      have h0 := norm_mellinBox_le_exp_max hω z
      rwa [hz_re] at h0
    have h2 : 1 + t ^ 2 ≤ 2 := by nlinarith [sq_abs t, abs_nonneg t]
    have h3 : (1 / 2 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
      have := inv_anti₀ (by positivity : (0 : ℝ) < 1 + t ^ 2) h2
      simpa [one_div] using this
    have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    calc ‖mellinBox ω z‖ ^ m ≤ E ^ m := pow_le_pow_left₀ (norm_nonneg _) h1 m
      _ = E ^ m * 2 * (1 / 2) := by ring
      _ ≤ E ^ m * (2 : ℝ) ^ m * (1 + t ^ 2)⁻¹ := by gcongr
      _ = 1 * (2 * E) ^ m * 1 * (1 + t ^ 2)⁻¹ := by rw [mul_pow]; ring
      _ ≤ 2 * (2 * E) ^ m * (1 + (ω⁻¹) ^ m) * (1 + t ^ 2)⁻¹ := by
          gcongr
          · norm_num
          · linarith [show (0 : ℝ) ≤ (ω⁻¹) ^ m by positivity]
  · push Not at ht
    have ht_pos : 0 < |t| := by linarith
    have hz_ne : z ≠ 0 := fun h ↦ by
      have him : t = 0 := by simpa [z] using congrArg Complex.im h
      rw [him, abs_zero] at ht; linarith
    have hnorm_ge : |t| ≤ ‖z‖ := by
      have := Complex.abs_im_le_norm z; simpa [z] using this
    have h1 : ‖mellinBox ω z‖ ≤ 2 * E / (ω * |t|) := by
      have h0 := norm_mellinBox_le_two_div hω hz_ne
      rw [hz_re] at h0
      exact h0.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hnorm_ge hω.le))
    have htm : |t| ^ 2 ≤ |t| ^ m := pow_le_pow_right₀ ht.le hm
    have hsq : 1 + t ^ 2 ≤ 2 * |t| ^ 2 := by nlinarith [sq_abs t]
    have hinv_t : (|t| ^ m)⁻¹ ≤ 2 * (1 + t ^ 2)⁻¹ := by
      have h1' : (|t| ^ m)⁻¹ ≤ (|t| ^ 2)⁻¹ := inv_anti₀ (by positivity) htm
      have h2' : (|t| ^ 2)⁻¹ ≤ 2 * (1 + t ^ 2)⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have : 2 * (1 + t ^ 2)⁻¹ * |t| ^ 2 = (2 * |t| ^ 2) / (1 + t ^ 2) := by ring
        rw [this, one_le_div (by positivity)]
        exact hsq
      exact h1'.trans h2'
    calc ‖mellinBox ω z‖ ^ m ≤ (2 * E / (ω * |t|)) ^ m :=
          pow_le_pow_left₀ (norm_nonneg _) h1 m
      _ = (2 * E) ^ m * (ω⁻¹) ^ m * (|t| ^ m)⁻¹ := by
          rw [div_pow, mul_pow ω |t| m, div_eq_mul_inv, mul_inv, inv_pow]; ring
      _ ≤ (2 * E) ^ m * (ω⁻¹) ^ m * (2 * (1 + t ^ 2)⁻¹) := by gcongr
      _ = 2 * (2 * E) ^ m * (ω⁻¹) ^ m * (1 + t ^ 2)⁻¹ := by ring
      _ ≤ 2 * (2 * E) ^ m * (1 + (ω⁻¹) ^ m) * (1 + t ^ 2)⁻¹ := by
          gcongr; linarith

theorem integrable_boxMellinKernel_vertical {ω : ℝ} (hω : 0 < ω) {m : ℕ} (hm : 2 ≤ m) (σ : ℝ) :
    Integrable (fun t : ℝ ↦ boxMellinKernel ω m ((σ : ℂ) + (t : ℂ) * I)) := by
  set C : ℝ := 2 * (2 * Real.exp (2 * ω * max σ 0)) ^ m * (1 + (ω⁻¹) ^ m)
  have hcont : Continuous (fun t : ℝ ↦ boxMellinKernel ω m ((σ : ℂ) + (t : ℂ) * I)) :=
    (differentiable_boxMellinKernel hω m).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  simpa [C] using norm_boxMellinKernel_vertical_le hω hm σ t

theorem integrable_pairKernel_vertical {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) {m₁ m₂ : ℕ}
    (hm₁ : 2 ≤ m₁) (σ : ℝ) :
    Integrable (fun t : ℝ ↦ pairKernel ω₁ ω₂ m₁ m₂ ((σ : ℂ) + (t : ℂ) * I)) := by
  set C₁ : ℝ := 2 * (2 * Real.exp (2 * ω₁ * max (σ - 1) 0)) ^ m₁ * (1 + (ω₁⁻¹) ^ m₁)
  set C₂ : ℝ := Real.exp (2 * ω₂ * max (σ - 1) 0) ^ m₂
  have hcont : Continuous (fun t : ℝ ↦ pairKernel ω₁ ω₂ m₁ m₂ ((σ : ℂ) + (t : ℂ) * I)) :=
    (differentiable_pairKernel hω₁ hω₂ m₁ m₂).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  refine (integrable_inv_one_add_sq.const_mul (C₁ * C₂)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have hshift : ((σ : ℂ) + (t : ℂ) * I) - 1 = ((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I := by
    push_cast; ring
  rw [pairKernel, chebKernel, chebKernel, hshift, norm_mul]
  have h1 : ‖boxMellinKernel ω₁ m₁ (((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ C₁ * (1 + t ^ 2)⁻¹ :=
    norm_boxMellinKernel_vertical_le hω₁ hm₁ (σ - 1) t
  have h2 : ‖boxMellinKernel ω₂ m₂ (((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ C₂ := by
    rw [boxMellinKernel, norm_pow]
    have hre : (((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I).re = σ - 1 := by simp
    have hbox := norm_mellinBox_le_exp_max hω₂ (((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I)
    rw [hre] at hbox
    exact pow_le_pow_left₀ (norm_nonneg _) hbox m₂
  calc ‖boxMellinKernel ω₁ m₁ (((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I)‖ *
        ‖boxMellinKernel ω₂ m₂ (((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I)‖
      ≤ (C₁ * (1 + t ^ 2)⁻¹) * C₂ :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * (1 + t ^ 2)⁻¹ := by ring

theorem integrable_pairKernel_vertical_mul_cexp {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂)
    {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (σ u : ℝ) :
    Integrable (fun t : ℝ ↦ pairKernel ω₁ ω₂ m₁ m₂ ((σ : ℂ) + (t : ℂ) * I) *
      Complex.exp (-((σ : ℂ) + (t : ℂ) * I) * (u : ℂ))) := by
  have hbase := (integrable_pairKernel_vertical hω₁ hω₂ (m₂ := m₂) hm₁ σ).norm.mul_const
    (Real.exp (-σ * u))
  have hcont : Continuous (fun t : ℝ ↦ pairKernel ω₁ ω₂ m₁ m₂ ((σ : ℂ) + (t : ℂ) * I) *
      Complex.exp (-((σ : ℂ) + (t : ℂ) * I) * (u : ℂ))) :=
    ((differentiable_pairKernel hω₁ hω₂ m₁ m₂).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).mul
      (Complex.continuous_exp.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg.mul
          continuous_const))
  refine hbase.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : (-((σ : ℂ) + (t : ℂ) * I) * (u : ℂ)).re = -σ * u := by simp
  rw [hre]

/-! ### 4. Exact Mellin/Fourier inversion for `pairWeight` -/

/-- Exact Mellin inversion formula for `pairWeight`: for any vertical abscissa `σ : ℝ`,
`pairWeight ω₁ ω₂ m₁ m₂ u = (2π)⁻¹ ∫_ℝ pairKernel ω₁ ω₂ m₁ m₂ (σ + i t) * exp (-(σ + i t) u) dt`. -/
theorem pairWeight_eq_mellin_integral {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) {m₁ m₂ : ℕ}
    (hm₁ : 2 ≤ m₁) (hm₂ : 1 ≤ m₂) (σ u : ℝ) :
    (pairWeight ω₁ ω₂ m₁ m₂ u : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, pairKernel ω₁ ω₂ m₁ m₂ ((σ : ℂ) + (t : ℂ) * I) *
          Complex.exp (-((σ : ℂ) + (t : ℂ) * I) * (u : ℂ)) := by
  let f : ℝ → ℂ := fun y ↦
    (pairConv ω₁ ω₂ m₁ m₂ y : ℂ) * Complex.exp (((σ - 1 : ℝ) : ℂ) * (y : ℂ))
  have hf_cont : Continuous f :=
    (Complex.continuous_ofReal.comp (continuous_pairConv hω₁ hω₂ hm₁)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hf_int : Integrable f := by
    set a : ℝ := (m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂
    set b : ℝ := 2 * (m₁ : ℝ) * ω₁ + 2 * (m₂ : ℝ) * ω₂
    set M : ℝ := Real.exp (|σ - 1| * b)
    have hdom : Integrable ((Icc a b).indicator (fun _ : ℝ ↦ ω₁⁻¹ * M)) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    refine hdom.mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pairConv_nonneg hω₁ hω₂ m₁ m₂ y), Complex.norm_exp]
    have hre : (((σ - 1 : ℝ) : ℂ) * (y : ℂ)).re = (σ - 1) * y := by simp
    rw [hre]
    by_cases hy : y ∈ Icc a b
    · rw [Set.indicator_of_mem hy]
      have hy0 : 0 ≤ y := le_trans (by positivity) hy.1
      have h1 : (σ - 1) * y ≤ |σ - 1| * b :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) hy0).trans
          (mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _))
      exact mul_le_mul (pairConv_le_inv hω₁ hω₂ (by omega) hm₂ y) (Real.exp_le_exp.mpr h1)
        (Real.exp_pos _).le (by positivity)
    · rw [Set.indicator_of_notMem hy, pairConv_eq_zero_of_notMem hω₁ hω₂ m₁ m₂ hy, zero_mul]
  have hFf_eq : ∀ w : ℝ,
      𝓕 f w = pairKernel ω₁ ω₂ m₁ m₂ ((σ : ℂ) + ((-2 * Real.pi * w : ℝ) : ℂ) * I) := by
    intro w
    rw [Real.fourier_real_eq_integral_exp_smul]
    set s : ℂ := ((σ - 1 : ℝ) : ℂ) + ((-2 * Real.pi * w : ℝ) : ℂ) * I
    have hrew : (fun y : ℝ ↦ Complex.exp (((-2 * Real.pi * y * w : ℝ) : ℂ) * I) • f y) =
        fun y : ℝ ↦ (pairConv ω₁ ω₂ m₁ m₂ y : ℂ) * Complex.exp (s * (y : ℂ)) := by
      funext y
      simp only [smul_eq_mul, f]
      have hexp : Complex.exp (((-2 * Real.pi * y * w : ℝ) : ℂ) * I) *
            Complex.exp (((σ - 1 : ℝ) : ℂ) * (y : ℂ)) =
          Complex.exp (s * (y : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; simp only [s]; push_cast; ring
      calc Complex.exp (((-2 * Real.pi * y * w : ℝ) : ℂ) * I) *
            ((pairConv ω₁ ω₂ m₁ m₂ y : ℂ) * Complex.exp (((σ - 1 : ℝ) : ℂ) * (y : ℂ)))
          = (pairConv ω₁ ω₂ m₁ m₂ y : ℂ) *
              (Complex.exp (((-2 * Real.pi * y * w : ℝ) : ℂ) * I) *
                Complex.exp (((σ - 1 : ℝ) : ℂ) * (y : ℂ))) := by ring
        _ = (pairConv ω₁ ω₂ m₁ m₂ y : ℂ) * Complex.exp (s * (y : ℂ)) := by rw [hexp]
    rw [hrew, integral_pairConv_mul_cexp hω₁ hω₂ (by omega) hm₂ s]
    have hshift : ((σ : ℂ) + ((-2 * Real.pi * w : ℝ) : ℂ) * I) - 1 = s := by
      simp only [s]; push_cast; ring
    rw [pairKernel, chebKernel, chebKernel, hshift]
  have hFf_int : Integrable (𝓕 f) := by
    have hfun : 𝓕 f = fun w : ℝ ↦
        pairKernel ω₁ ω₂ m₁ m₂ ((σ : ℂ) + (((-2 * Real.pi) * w : ℝ) : ℂ) * I) := by
      funext w; exact hFf_eq w
    rw [hfun]
    have hne : (-2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact (integrable_pairKernel_vertical hω₁ hω₂ (m₂ := m₂) hm₁ σ).comp_mul_left' hne
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) u
  rw [Real.fourierInv_eq'] at hinv
  have hchange : ∫ w : ℝ, Complex.exp (((2 * Real.pi * inner ℝ w u : ℝ) : ℂ) * I) • 𝓕 f w =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, pairKernel ω₁ ω₂ m₁ m₂ ((σ : ℂ) + (t : ℂ) * I) *
          Complex.exp (-((t : ℂ) * I) * (u : ℂ)) := by
    let g : ℝ → ℂ := fun t ↦
      pairKernel ω₁ ω₂ m₁ m₂ ((σ : ℂ) + (t : ℂ) * I) * Complex.exp (-((t : ℂ) * I) * (u : ℂ))
    have hrew : (fun w : ℝ ↦ Complex.exp (((2 * Real.pi * inner ℝ w u : ℝ) : ℂ) * I) • 𝓕 f w) =
        fun w : ℝ ↦ g ((-2 * Real.pi) * w) := by
      funext w
      rw [hFf_eq w, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      dsimp only [g]
      have hexp : Complex.exp (((2 * Real.pi * (u * w) : ℝ) : ℂ) * I) =
          Complex.exp (-((((-2 * Real.pi) * w : ℝ) : ℂ) * I) * (u : ℂ)) := by
        congr 1; push_cast; ring
      rw [hexp, mul_comm]
    rw [hrew, Measure.integral_comp_mul_left g (-2 * Real.pi)]
    have habs : |(-2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ := by
      rw [abs_inv, show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, abs_neg,
        abs_of_pos (by positivity)]
    rw [habs, Complex.real_smul]
    push_cast; rfl
  rw [hchange] at hinv
  have hmul := congrArg (fun z : ℂ ↦ Complex.exp (-((σ : ℂ) * (u : ℂ))) * z) hinv.symm
  dsimp only [f] at hmul
  have hlhs : Complex.exp (-((σ : ℂ) * (u : ℂ))) *
      ((pairConv ω₁ ω₂ m₁ m₂ u : ℂ) * Complex.exp (((σ - 1 : ℝ) : ℂ) * (u : ℂ))) =
      (pairWeight ω₁ ω₂ m₁ m₂ u : ℂ) := by
    rw [pairWeight, Complex.ofReal_mul, Complex.ofReal_exp]
    have hexp : Complex.exp (-((σ : ℂ) * (u : ℂ))) *
        Complex.exp (((σ - 1 : ℝ) : ℂ) * (u : ℂ)) = Complex.exp (-(u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (-((σ : ℂ) * (u : ℂ))) *
          ((pairConv ω₁ ω₂ m₁ m₂ u : ℂ) * Complex.exp (((σ - 1 : ℝ) : ℂ) * (u : ℂ)))
        = (Complex.exp (-((σ : ℂ) * (u : ℂ))) *
            Complex.exp (((σ - 1 : ℝ) : ℂ) * (u : ℂ))) * (pairConv ω₁ ω₂ m₁ m₂ u : ℂ) := by ring
      _ = Complex.exp (-(u : ℂ)) * (pairConv ω₁ ω₂ m₁ m₂ u : ℂ) := by rw [hexp]
      _ = Complex.exp ((-u : ℝ) : ℂ) * (pairConv ω₁ ω₂ m₁ m₂ u : ℂ) := by push_cast; rfl
  have hrhs : Complex.exp (-((σ : ℂ) * (u : ℂ))) *
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, pairKernel ω₁ ω₂ m₁ m₂ ((σ : ℂ) + (t : ℂ) * I) *
          Complex.exp (-((t : ℂ) * I) * (u : ℂ))) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, pairKernel ω₁ ω₂ m₁ m₂ ((σ : ℂ) + (t : ℂ) * I) *
          Complex.exp (-((σ : ℂ) + (t : ℂ) * I) * (u : ℂ)) := by
    rw [mul_left_comm, ← integral_const_mul]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    have hexp : Complex.exp (-((σ : ℂ) * (u : ℂ))) * Complex.exp (-((t : ℂ) * I) * (u : ℂ)) =
        Complex.exp (-((σ : ℂ) + (t : ℂ) * I) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc Complex.exp (-((σ : ℂ) * (u : ℂ))) *
          (pairKernel ω₁ ω₂ m₁ m₂ ((σ : ℂ) + (t : ℂ) * I) *
            Complex.exp (-((t : ℂ) * I) * (u : ℂ)))
        = pairKernel ω₁ ω₂ m₁ m₂ ((σ : ℂ) + (t : ℂ) * I) *
            (Complex.exp (-((σ : ℂ) * (u : ℂ))) * Complex.exp (-((t : ℂ) * I) * (u : ℂ))) := by
          ring
      _ = _ := by rw [hexp]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- Mellin inversion evaluated at `u = Real.log n` (`1 ≤ n`),
rewriting `exp (-s log n) = n^(-s)`. -/
theorem pairWeight_log_eq_mellin_integral {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) {m₁ m₂ : ℕ}
    (hm₁ : 2 ≤ m₁) (hm₂ : 1 ≤ m₂) (σ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (pairWeight ω₁ ω₂ m₁ m₂ (Real.log n) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, pairKernel ω₁ ω₂ m₁ m₂ ((σ : ℂ) + (t : ℂ) * I) *
          ((n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I))⁻¹ := by
  rw [pairWeight_eq_mellin_integral hω₁ hω₂ hm₁ hm₂ σ (Real.log n)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcpow : ((n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I))⁻¹ =
      Complex.exp (-((σ : ℂ) + (t : ℂ) * I) * (Real.log n : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)), ← Complex.exp_neg,
      ← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
    congr 1; ring
  rw [hcpow]

/-! ### 5. Analytic estimates on `chebKernel` and `pairKernel` -/

theorem norm_chebKernel_le_exp {ω : ℝ} (hω : 0 < ω) (m : ℕ) {s : ℂ} (hs : s.re ≤ 1) :
    ‖chebKernel ω m s‖ ≤ Real.exp (-((m : ℝ) * ω * (1 - s.re))) := by
  rw [chebKernel, boxMellinKernel, norm_pow]
  have hre : (s - 1).re ≤ 0 := by simp; linarith
  have h1 := norm_mellinBox_le_exp_of_re_nonpos hω hre
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 m
  rw [← Real.exp_nat_mul] at h2
  refine h2.trans_eq ?_
  congr 1; simp; ring

theorem norm_chebKernel_le_exp_mul_div {ω : ℝ} (hω : 0 < ω) (m : ℕ) {s : ℂ} (hs : s.re ≤ 1)
    (hne : s ≠ 1) :
    ‖chebKernel ω m s‖ ≤
      Real.exp (-((m : ℝ) * ω * (1 - s.re))) * (2 / (ω * ‖1 - s‖)) ^ m := by
  rw [chebKernel, boxMellinKernel, norm_pow]
  have hre : (s - 1).re ≤ 0 := by simp; linarith
  have hne' : s - 1 ≠ 0 := sub_ne_zero.mpr hne
  have h1 := norm_mellinBox_le_two_div_of_re_nonpos hω hre hne'
  rw [norm_sub_rev] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 m
  refine h2.trans_eq ?_
  have hmul : 2 * Real.exp (ω * (s - 1).re) / (ω * ‖1 - s‖) =
      Real.exp (ω * (s - 1).re) * (2 / (ω * ‖1 - s‖)) := by ring
  rw [hmul, mul_pow, ← Real.exp_nat_mul]
  congr 2; simp; ring

theorem norm_pairKernel_le_exp {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (m₁ m₂ : ℕ)
    {s : ℂ} (hs : s.re ≤ 1) :
    ‖pairKernel ω₁ ω₂ m₁ m₂ s‖ ≤
      Real.exp (-(((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂) * (1 - s.re))) := by
  rw [pairKernel, norm_mul]
  calc ‖chebKernel ω₁ m₁ s‖ * ‖chebKernel ω₂ m₂ s‖
      ≤ Real.exp (-((m₁ : ℝ) * ω₁ * (1 - s.re))) *
          Real.exp (-((m₂ : ℝ) * ω₂ * (1 - s.re))) :=
        mul_le_mul (norm_chebKernel_le_exp hω₁ m₁ hs) (norm_chebKernel_le_exp hω₂ m₂ hs)
          (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (-(((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂) * (1 - s.re))) := by
        rw [← Real.exp_add]; congr 1; ring

theorem norm_pairKernel_le_near {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (m₁ m₂ : ℕ)
    {s : ℂ} (hs : s.re ≤ 1) (hne : s ≠ 1) :
    ‖pairKernel ω₁ ω₂ m₁ m₂ s‖ ≤
      Real.exp (-((m₁ : ℝ) * ω₁ * (1 - s.re))) * (2 / (ω₁ * ‖1 - s‖)) ^ m₁ := by
  rw [pairKernel, norm_mul]
  have h2 : ‖chebKernel ω₂ m₂ s‖ ≤ 1 :=
    (norm_chebKernel_le_exp hω₂ m₂ hs).trans
      (Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ (m₂ : ℝ) * ω₂ by positivity]))
  calc ‖chebKernel ω₁ m₁ s‖ * ‖chebKernel ω₂ m₂ s‖
      ≤ (Real.exp (-((m₁ : ℝ) * ω₁ * (1 - s.re))) * (2 / (ω₁ * ‖1 - s‖)) ^ m₁) * 1 :=
        mul_le_mul (norm_chebKernel_le_exp_mul_div hω₁ m₁ hs hne) h2 (norm_nonneg _) (by positivity)
    _ = Real.exp (-((m₁ : ℝ) * ω₁ * (1 - s.re))) * (2 / (ω₁ * ‖1 - s‖)) ^ m₁ := mul_one _

/-- Far-zero bound for `m₁ = 4`, `ω₂ = 4`: for any `s` with `s.re ≤ 1` and `2 < ‖1 - s‖`,
`‖pairKernel ω₁ 4 4 m₂ s‖ ≤ (8 / ω₁^4) * (1 / 4)^m₂ * (1 + s.im^2)⁻¹`. -/
theorem norm_pairKernel_le_far {ω₁ : ℝ} (hω₁ : 0 < ω₁) (m₂ : ℕ) {s : ℂ} (hs : s.re ≤ 1)
    (hfar : 2 < ‖1 - s‖) :
    ‖pairKernel ω₁ 4 4 m₂ s‖ ≤
      (8 / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ * (1 + s.im ^ 2)⁻¹ := by
  have hne : s ≠ 1 := fun h ↦ by subst h; simp at hfar; linarith
  have hnorm_pos : 0 < ‖1 - s‖ := by linarith
  rw [pairKernel, norm_mul]
  have h1 : ‖chebKernel ω₁ 4 s‖ ≤ (2 / (ω₁ * ‖1 - s‖)) ^ 4 := by
    have h0 := norm_chebKernel_le_exp_mul_div hω₁ 4 hs hne
    have hexp : Real.exp (-(((4 : ℕ) : ℝ) * ω₁ * (1 - s.re))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by push_cast; nlinarith)
    calc ‖chebKernel ω₁ 4 s‖
        ≤ Real.exp (-(((4 : ℕ) : ℝ) * ω₁ * (1 - s.re))) * (2 / (ω₁ * ‖1 - s‖)) ^ 4 := h0
      _ ≤ 1 * (2 / (ω₁ * ‖1 - s‖)) ^ 4 :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = (2 / (ω₁ * ‖1 - s‖)) ^ 4 := one_mul _
  have h2 : ‖chebKernel 4 m₂ s‖ ≤ (1 / 4 : ℝ) ^ m₂ := by
    have h0 := norm_chebKernel_le_exp_mul_div (by norm_num : (0 : ℝ) < 4) m₂ hs hne
    have hexp : Real.exp (-((m₂ : ℝ) * 4 * (1 - s.re))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ (m₂ : ℝ) * 4 by positivity])
    have hfrac : 2 / (4 * ‖1 - s‖) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc ‖chebKernel 4 m₂ s‖
        ≤ Real.exp (-((m₂ : ℝ) * 4 * (1 - s.re))) * (2 / (4 * ‖1 - s‖)) ^ m₂ := h0
      _ ≤ 1 * (1 / 4 : ℝ) ^ m₂ :=
          mul_le_mul hexp (pow_le_pow_left₀ (by positivity) hfrac m₂) (by positivity) (by norm_num)
      _ = (1 / 4 : ℝ) ^ m₂ := one_mul _
  have him_le : |s.im| ≤ ‖1 - s‖ := by
    have := Complex.abs_im_le_norm (1 - s)
    simpa using this
  have hsq_im : s.im ^ 2 ≤ ‖1 - s‖ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg s.im) him_le 2
    rwa [sq_abs] at this
  have h4_le : 2 * (1 + s.im ^ 2) ≤ ‖1 - s‖ ^ 4 := by
    have hnsq : 4 < ‖1 - s‖ ^ 2 := by nlinarith
    nlinarith
  have hpow4 : (2 / (ω₁ * ‖1 - s‖)) ^ 4 ≤ (8 / ω₁ ^ 4) * (1 + s.im ^ 2)⁻¹ := by
    rw [div_pow, mul_pow]
    have hinv : (‖1 - s‖ ^ 4)⁻¹ ≤ (1 / 2) * (1 + s.im ^ 2)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have : (1 / 2) * (1 + s.im ^ 2)⁻¹ * ‖1 - s‖ ^ 4 = ‖1 - s‖ ^ 4 / (2 * (1 + s.im ^ 2)) := by
        field_simp
      rw [this, one_le_div (by positivity)]
      exact h4_le
    calc (2 : ℝ) ^ 4 / (ω₁ ^ 4 * ‖1 - s‖ ^ 4)
        = (16 / ω₁ ^ 4) * (‖1 - s‖ ^ 4)⁻¹ := by ring
      _ ≤ (16 / ω₁ ^ 4) * ((1 / 2) * (1 + s.im ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (8 / ω₁ ^ 4) * (1 + s.im ^ 2)⁻¹ := by ring
  calc ‖chebKernel ω₁ 4 s‖ * ‖chebKernel 4 m₂ s‖
      ≤ ((8 / ω₁ ^ 4) * (1 + s.im ^ 2)⁻¹) * (1 / 4 : ℝ) ^ m₂ :=
        mul_le_mul (h1.trans hpow4) h2 (norm_nonneg _) (by positivity)
    _ = (8 / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ * (1 + s.im ^ 2)⁻¹ := by ring

/-- Uniform bound on horizontal segments `Re s ≤ 2` with `s.im ≠ 0`. -/
theorem norm_pairKernel_le_horiz {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (m₁ m₂ : ℕ)
    {s : ℂ} (hs : s.re ≤ 2) (him : s.im ≠ 0) :
    ‖pairKernel ω₁ ω₂ m₁ m₂ s‖ ≤
      (2 * Real.exp (2 * ω₁) / ω₁) ^ m₁ * Real.exp (2 * (m₂ : ℝ) * ω₂) / |s.im| ^ m₁ := by
  have hne : s - 1 ≠ 0 := fun h ↦ him (by
    have := congrArg Complex.im h; simpa using this)
  have hmax : max (s - 1).re 0 ≤ 1 := by
    simp only [Complex.sub_re, Complex.one_re, max_le_iff]
    exact ⟨by linarith, by norm_num⟩
  have him_le : |s.im| ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1); simpa using this
  have h1 : ‖chebKernel ω₁ m₁ s‖ ≤ (2 * Real.exp (2 * ω₁) / (ω₁ * |s.im|)) ^ m₁ := by
    rw [chebKernel, boxMellinKernel, norm_pow]
    have hbox : ‖mellinBox ω₁ (s - 1)‖ ≤ 2 * Real.exp (2 * ω₁) / (ω₁ * |s.im|) := by
      have h0 := norm_mellinBox_le_two_div hω₁ hne
      have hexp : Real.exp (2 * ω₁ * max (s - 1).re 0) ≤ Real.exp (2 * ω₁) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have habs_pos : 0 < |s.im| := abs_pos.mpr him
      calc ‖mellinBox ω₁ (s - 1)‖
          ≤ 2 * Real.exp (2 * ω₁ * max (s - 1).re 0) / (ω₁ * ‖s - 1‖) := h0
        _ ≤ 2 * Real.exp (2 * ω₁) / (ω₁ * |s.im|) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity)
              (mul_le_mul_of_nonneg_left him_le hω₁.le)
    exact pow_le_pow_left₀ (norm_nonneg _) hbox m₁
  have h2 : ‖chebKernel ω₂ m₂ s‖ ≤ Real.exp (2 * (m₂ : ℝ) * ω₂) := by
    rw [chebKernel, boxMellinKernel, norm_pow]
    have hbox : ‖mellinBox ω₂ (s - 1)‖ ≤ Real.exp (2 * ω₂) :=
      (norm_mellinBox_le_exp_max hω₂ (s - 1)).trans (Real.exp_le_exp.mpr (by nlinarith))
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hbox m₂
    rw [← Real.exp_nat_mul] at hpow
    refine hpow.trans_eq ?_; congr 1; ring
  rw [pairKernel, norm_mul]
  calc ‖chebKernel ω₁ m₁ s‖ * ‖chebKernel ω₂ m₂ s‖
      ≤ (2 * Real.exp (2 * ω₁) / (ω₁ * |s.im|)) ^ m₁ * Real.exp (2 * (m₂ : ℝ) * ω₂) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (2 * Real.exp (2 * ω₁) / ω₁) ^ m₁ * Real.exp (2 * (m₂ : ℝ) * ω₂) / |s.im| ^ m₁ := by
        rw [div_pow, mul_pow, div_pow]; ring

/-- Vertical-line bound along `Re s = -1 / 2` for `m₁ ≥ 3`: gives `((1 + t^2) * (1 + |t|))⁻¹`
decay together with the exponential factor `exp (-(3/2) * (m₁ ω₁ + m₂ ω₂))`. -/
theorem norm_pairKernel_neg_half_le {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) {m₁ : ℕ}
    (hm₁ : 3 ≤ m₁) (m₂ : ℕ) (t : ℝ) :
    ‖pairKernel ω₁ ω₂ m₁ m₂ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂)) *
        (4 + 4 * (2 / ω₁) ^ m₁) * ((1 + t ^ 2) * (1 + |t|))⁻¹ := by
  set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I
  have hs_re : s.re = -1 / 2 := by simp [s]
  have hs_le : s.re ≤ 1 := by linarith
  have h1sub : 1 - s.re = 3 / 2 := by linarith
  have h2 : ‖chebKernel ω₂ m₂ s‖ ≤ Real.exp (-(3 / 2 : ℝ) * ((m₂ : ℝ) * ω₂)) := by
    have h0 := norm_chebKernel_le_exp hω₂ m₂ hs_le
    rw [h1sub] at h0
    refine h0.trans_eq ?_; congr 1; ring
  have h1 : ‖chebKernel ω₁ m₁ s‖ ≤
      Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁)) *
        (4 + 4 * (2 / ω₁) ^ m₁) * ((1 + t ^ 2) * (1 + |t|))⁻¹ := by
    by_cases ht : |t| ≤ 1
    · have h0 := norm_chebKernel_le_exp hω₁ m₁ hs_le
      rw [h1sub] at h0
      have hden : (1 + t ^ 2) * (1 + |t|) ≤ 4 := by
        have hsq : 1 + t ^ 2 ≤ 2 := by nlinarith [sq_abs t, abs_nonneg t]
        have hab : 1 + |t| ≤ 2 := by linarith
        nlinarith [show 0 ≤ 1 + t ^ 2 by positivity]
      have h4inv : 1 ≤ 4 * ((1 + t ^ 2) * (1 + |t|))⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (by positivity)]
        exact hden
      have h0' : ‖chebKernel ω₁ m₁ s‖ ≤ Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁)) :=
        h0.trans_eq (by congr 1; ring)
      calc ‖chebKernel ω₁ m₁ s‖
          ≤ Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁)) * 1 := by linarith
        _ ≤ Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁)) *
              (4 * ((1 + t ^ 2) * (1 + |t|))⁻¹) :=
            mul_le_mul_of_nonneg_left h4inv (Real.exp_pos _).le
        _ = Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁)) * 4 *
              ((1 + t ^ 2) * (1 + |t|))⁻¹ := by ring
        _ ≤ Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁)) *
              (4 + 4 * (2 / ω₁) ^ m₁) * ((1 + t ^ 2) * (1 + |t|))⁻¹ := by
            gcongr; linarith [show (0 : ℝ) ≤ 4 * (2 / ω₁) ^ m₁ by positivity]
    · push Not at ht
      have hne : s ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp [s] at this; linarith
      have h0 := norm_chebKernel_le_exp_mul_div hω₁ m₁ hs_le hne
      rw [h1sub] at h0
      have him_le : |t| ≤ ‖1 - s‖ := by
        have := Complex.abs_im_le_norm (1 - s); simpa [s] using this
      have ht_pos : 0 < |t| := by linarith
      have hfrac : 2 / (ω₁ * ‖1 - s‖) ≤ (2 / ω₁) * |t|⁻¹ := by
        calc 2 / (ω₁ * ‖1 - s‖) ≤ 2 / (ω₁ * |t|) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (mul_le_mul_of_nonneg_left him_le hω₁.le)
          _ = (2 / ω₁) * |t|⁻¹ := by ring
      have hpow : (2 / (ω₁ * ‖1 - s‖)) ^ m₁ ≤ (2 / ω₁) ^ m₁ * (|t| ^ m₁)⁻¹ := by
        rw [← inv_pow, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hfrac m₁
      have hden : (1 + t ^ 2) * (1 + |t|) ≤ 4 * |t| ^ m₁ := by
        have hsq : 1 + t ^ 2 ≤ 2 * |t| ^ 2 := by nlinarith [sq_abs t]
        have hab : 1 + |t| ≤ 2 * |t| := by linarith
        have h3 : (1 + t ^ 2) * (1 + |t|) ≤ 4 * |t| ^ 3 := by
          calc (1 + t ^ 2) * (1 + |t|) ≤ (2 * |t| ^ 2) * (2 * |t|) :=
                mul_le_mul hsq hab (by positivity) (by positivity)
            _ = 4 * |t| ^ 3 := by ring
        have h3m : |t| ^ 3 ≤ |t| ^ m₁ := pow_le_pow_right₀ ht.le hm₁
        linarith
      have hinv : (|t| ^ m₁)⁻¹ ≤ 4 * ((1 + t ^ 2) * (1 + |t|))⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have : 4 * ((1 + t ^ 2) * (1 + |t|))⁻¹ * |t| ^ m₁ =
            (4 * |t| ^ m₁) / ((1 + t ^ 2) * (1 + |t|)) := by ring
        rw [this, one_le_div (by positivity)]
        exact hden
      have h0' : ‖chebKernel ω₁ m₁ s‖ ≤
          Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁)) * (2 / (ω₁ * ‖1 - s‖)) ^ m₁ :=
        h0.trans_eq (by congr 2; ring)
      calc ‖chebKernel ω₁ m₁ s‖
          ≤ Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁)) * ((2 / ω₁) ^ m₁ * (|t| ^ m₁)⁻¹) :=
            h0'.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)
        _ ≤ Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁)) *
              ((2 / ω₁) ^ m₁ * (4 * ((1 + t ^ 2) * (1 + |t|))⁻¹)) := by gcongr
        _ = Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁)) * (4 * (2 / ω₁) ^ m₁) *
              ((1 + t ^ 2) * (1 + |t|))⁻¹ := by ring
        _ ≤ Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁)) *
              (4 + 4 * (2 / ω₁) ^ m₁) * ((1 + t ^ 2) * (1 + |t|))⁻¹ := by
            gcongr; linarith
  rw [pairKernel, norm_mul]
  calc ‖chebKernel ω₁ m₁ s‖ * ‖chebKernel ω₂ m₂ s‖
      ≤ (Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁)) *
          (4 + 4 * (2 / ω₁) ^ m₁) * ((1 + t ^ 2) * (1 + |t|))⁻¹) *
          Real.exp (-(3 / 2 : ℝ) * ((m₂ : ℝ) * ω₂)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁)) *
          Real.exp (-(3 / 2 : ℝ) * ((m₂ : ℝ) * ω₂))) *
          (4 + 4 * (2 / ω₁) ^ m₁) * ((1 + t ^ 2) * (1 + |t|))⁻¹ := by ring
    _ = Real.exp (-(3 / 2 : ℝ) * ((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂)) *
          (4 + 4 * (2 / ω₁) ^ m₁) * ((1 + t ^ 2) * (1 + |t|))⁻¹ := by
        rw [← Real.exp_add]; congr 3; ring

/-- On real arguments, `mellinBox ω x` is real and strictly positive. -/
theorem mellinBox_ofReal_eq {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    mellinBox ω (x : ℂ) = ((ω⁻¹ * ∫ t in ω..(2 * ω), Real.exp (x * t) : ℝ) : ℂ) := by
  rw [mellinBox_eq_intervalIntegral hω (x : ℂ)]
  have hint : ∫ t in ω..(2 * ω), Complex.exp ((x : ℂ) * (t : ℂ)) =
      ((∫ t in ω..(2 * ω), Real.exp (x * t) : ℝ) : ℂ) := by
    have hfun : (fun t : ℝ ↦ Complex.exp ((x : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ ((Real.exp (x * t) : ℝ) : ℂ) := by
      funext t; rw [Complex.ofReal_exp, Complex.ofReal_mul]
    rw [hfun, intervalIntegral.integral_ofReal]
  rw [hint]
  push_cast; rfl

theorem mellinBox_ofReal_re_pos {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    0 < (mellinBox ω (x : ℂ)).re := by
  rw [mellinBox_ofReal_eq hω x, Complex.ofReal_re]
  refine mul_pos (inv_pos.mpr hω) ?_
  have hle : ω ≤ 2 * ω := by linarith
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (x * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hpos : 0 < Real.exp (-|x| * (2 * ω)) := Real.exp_pos _
  have hmono : ∫ t in ω..(2 * ω), Real.exp (-|x| * (2 * ω)) ≤
      ∫ t in ω..(2 * ω), Real.exp (x * t) := by
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (hcont.intervalIntegrable ω (2 * ω)) fun t ht ↦ Real.exp_le_exp.mpr ?_
    have h1 : -|x| ≤ x := neg_abs_le x
    have h2 : -|x| * (2 * ω) ≤ -|x| * t := by nlinarith [abs_nonneg x, ht.2]
    have h3 : -|x| * t ≤ x * t := mul_le_mul_of_nonneg_right h1 (by linarith [ht.1])
    linarith
  have hconst : ∫ _ in ω..(2 * ω), Real.exp (-|x| * (2 * ω)) =
      (2 * ω - ω) * Real.exp (-|x| * (2 * ω)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hlb : 0 < (2 * ω - ω) * Real.exp (-|x| * (2 * ω)) := mul_pos (by linarith) hpos
  linarith

theorem mellinBox_ofReal_im_eq_zero {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    (mellinBox ω (x : ℂ)).im = 0 := by
  rw [mellinBox_ofReal_eq hω x, Complex.ofReal_im]

theorem pairKernel_ofReal_im_eq_zero {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (m₁ m₂ : ℕ)
    (β : ℝ) : (pairKernel ω₁ ω₂ m₁ m₂ (β : ℂ)).im = 0 := by
  have h1 : chebKernel ω₁ m₁ (β : ℂ) = (((mellinBox ω₁ ((β - 1 : ℝ) : ℂ)).re ^ m₁ : ℝ) : ℂ) := by
    rw [chebKernel, boxMellinKernel]
    have hsub : (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hsub, Complex.ofReal_pow]
    congr 1
    exact Complex.ext rfl (mellinBox_ofReal_im_eq_zero hω₁ (β - 1))
  have h2 : chebKernel ω₂ m₂ (β : ℂ) = (((mellinBox ω₂ ((β - 1 : ℝ) : ℂ)).re ^ m₂ : ℝ) : ℂ) := by
    rw [chebKernel, boxMellinKernel]
    have hsub : (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hsub, Complex.ofReal_pow]
    congr 1
    exact Complex.ext rfl (mellinBox_ofReal_im_eq_zero hω₂ (β - 1))
  rw [pairKernel, h1, h2, ← Complex.ofReal_mul, Complex.ofReal_im]

theorem pairKernel_ofReal_re_pos {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (m₁ m₂ : ℕ)
    (β : ℝ) : 0 < (pairKernel ω₁ ω₂ m₁ m₂ (β : ℂ)).re := by
  have h1 : chebKernel ω₁ m₁ (β : ℂ) = (((mellinBox ω₁ ((β - 1 : ℝ) : ℂ)).re ^ m₁ : ℝ) : ℂ) := by
    rw [chebKernel, boxMellinKernel]
    have hsub : (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hsub, Complex.ofReal_pow]
    congr 1
    exact Complex.ext rfl (mellinBox_ofReal_im_eq_zero hω₁ (β - 1))
  have h2 : chebKernel ω₂ m₂ (β : ℂ) = (((mellinBox ω₂ ((β - 1 : ℝ) : ℂ)).re ^ m₂ : ℝ) : ℂ) := by
    rw [chebKernel, boxMellinKernel]
    have hsub : (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hsub, Complex.ofReal_pow]
    congr 1
    exact Complex.ext rfl (mellinBox_ofReal_im_eq_zero hω₂ (β - 1))
  rw [pairKernel, h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos (pow_pos (mellinBox_ofReal_re_pos hω₁ (β - 1)) m₁)
    (pow_pos (mellinBox_ofReal_re_pos hω₂ (β - 1)) m₂)

/-- Lower bound on `1 - Re (pairKernel ω₁ ω₂ m₁ m₂ β)` for real `β < 1`, controlling the
cancellation between the pole at `s = 1` and a real Siegel zero `β₁`. -/
theorem one_sub_re_pairKernel_ge {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (m₁ m₂ : ℕ)
    {β : ℝ} (hβ : β < 1) :
    min (1 / 2 : ℝ) (((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂) * (1 - β) / 2) ≤
      1 - (pairKernel ω₁ ω₂ m₁ m₂ (β : ℂ)).re := by
  set y : ℝ := ((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂) * (1 - β)
  have hy : 0 ≤ y := mul_nonneg (by positivity) (by linarith)
  have hre_le : (pairKernel ω₁ ω₂ m₁ m₂ (β : ℂ)).re ≤ Real.exp (-y) := by
    have h1 := Complex.re_le_norm (pairKernel ω₁ ω₂ m₁ m₂ (β : ℂ))
    have h2 := norm_pairKernel_le_exp hω₁ hω₂ m₁ m₂ (s := (β : ℂ)) (by simpa using hβ.le)
    simpa [y] using h1.trans h2
  have hexp_gap : min (1 / 2 : ℝ) (y / 2) ≤ 1 - Real.exp (-y) := by
    by_cases hy1 : 1 ≤ y
    · have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hinv : Real.exp (-y) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        calc (Real.exp y)⁻¹ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) (Real.exp_le_exp.mpr hy1)
          _ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hexp1
          _ = 1 / 2 := by norm_num
      exact (min_le_left _ _).trans (by linarith)
    · push Not at hy1
      have h1y : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
      have hinv : Real.exp (-y) ≤ (1 + y)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by linarith) h1y
      have hgap : y / 2 ≤ 1 - (1 + y)⁻¹ := by
        have hpos : 0 < 1 + y := by linarith
        have hsub : 1 - (1 + y)⁻¹ = y / (1 + y) := by field_simp [hpos.ne']; ring
        rw [hsub]
        exact div_le_div_of_nonneg_left hy hpos (by linarith)
      exact (min_le_right _ _).trans (by linarith)
  linarith

end TauCeti.LFunctions

end

