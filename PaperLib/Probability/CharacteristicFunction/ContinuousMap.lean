/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Characteristic-Function Uniqueness on Continuous Function Spaces and $L^2$ Stability

This module establishes, under standard Lean axioms, finite-dimensional characteristic-function
uniqueness for Borel probability measures on continuous function spaces `C(Y, ℝ)` and curried
continuous map spaces `C(X, C(Z, ℝ))`, together with a pointwise Lipschitz bound for `u ↦ e^{iu}`
and the resulting $L^2$ stability estimate for complex exponential expectations.

## Main results

* `PaperLib.ProbabilityTheory.measure_eq_of_charFun_eval`: two Borel probability measures on
  `C(Y, ℝ)` (for locally compact, second-countable `Y`) coincide whenever all their
  finite-dimensional evaluation characteristic functions agree.
* `PaperLib.ProbabilityTheory.measure_eq_of_charFun_eval_curry`: extension of the uniqueness
  theorem via `Homeomorph.curry` to Borel probability measures on `C(X, C(Z, ℝ))` for locally
  compact, second-countable `X` and `Z`.
* `PaperLib.ProbabilityTheory.norm_cexp_ofReal_mul_I_sub_le`: pointwise Lipschitz estimate
  `‖Complex.exp (↑u * Complex.I) - Complex.exp (↑v * Complex.I)‖ ≤ |u - v|`.
* `PaperLib.ProbabilityTheory.norm_integral_cexp_sub_le`: $L^2$ stability bound
  `‖∫ ω, e^{i f(ω)} dμ - ∫ ω, e^{i g(ω)} dμ‖ ≤ √(∫ ω, (f ω - g ω)^2 dμ)` on any probability space.

## References

* Patrick Billingsley, *Convergence of Probability Measures*, 2nd ed., John Wiley & Sons (1999),
  DOI `10.1002/9780470316962`.
* Olav Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021),
  DOI `10.1007/978-3-030-61871-1`.
-/

open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal InnerProductSpace

public section

namespace PaperLib.ProbabilityTheory

/-! ### Uniqueness on continuous function spaces -/

/-- Two Borel probability measures on `C(Y, ℝ)` (for any locally compact, second-countable space
`Y`) coincide whenever their finite-dimensional evaluation characteristic functions agree. -/
theorem measure_eq_of_charFun_eval {Y : Type*} [TopologicalSpace Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y]
    {ν₁ ν₂ : Measure C(Y, ℝ)} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hcf : ∀ (k : ℕ) (p : Fin k → Y) (ξ : Fin k → ℝ),
      ∫ f, Complex.exp (↑(∑ i : Fin k, ξ i * f (p i)) * Complex.I) ∂ν₁ =
        ∫ f, Complex.exp (↑(∑ i : Fin k, ξ i * f (p i)) * Complex.I) ∂ν₂) :
    ν₁ = ν₂ := by
  let C : Set (Set C(Y, ℝ)) :=
    {S | ∃ (k : ℕ) (p : Fin k → Y) (B : Set (Fin k → ℝ)),
      MeasurableSet B ∧ S = (fun f : C(Y, ℝ) ↦ fun i ↦ f (p i)) ⁻¹' B}
  have hpi : IsPiSystem C := by
    rintro S₁ ⟨k₁, p₁, B₁, hB₁, rfl⟩ S₂ ⟨k₂, p₂, B₂, hB₂, rfl⟩ _
    refine ⟨k₁ + k₂, Fin.addCases p₁ p₂,
      {v : Fin (k₁ + k₂) → ℝ |
        (fun i : Fin k₁ ↦ v (Fin.castAdd k₂ i)) ∈ B₁ ∧
          (fun j : Fin k₂ ↦ v (Fin.natAdd k₁ j)) ∈ B₂}, ?_, ?_⟩
    · have hm₁ : Measurable (fun v : Fin (k₁ + k₂) → ℝ ↦
          fun i : Fin k₁ ↦ v (Fin.castAdd k₂ i)) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply _
      have hm₂ : Measurable (fun v : Fin (k₁ + k₂) → ℝ ↦
          fun j : Fin k₂ ↦ v (Fin.natAdd k₁ j)) :=
        Measurable.of_eval fun j ↦ measurable_pi_apply _
      exact (hB₁.preimage hm₁).inter (hB₂.preimage hm₂)
    · ext f
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Fin.addCases_left, Fin.addCases_right]
  have hgen : (inferInstance : MeasurableSpace C(Y, ℝ)) = MeasurableSpace.generateFrom C := by
    rw [BorelSpace.measurable_eq (α := C(Y, ℝ))]
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.borel_eq_iSup_comap_eval, iSup_le_iff]
      intro y
      rintro S ⟨A, hA, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨1, fun _ ↦ y,
        {v : Fin 1 → ℝ | v 0 ∈ A}, hA.preimage (measurable_pi_apply 0), ?_⟩
      ext f
      rfl
    · refine MeasurableSpace.generateFrom_le ?_
      rintro S ⟨k, p, B, hB, rfl⟩
      have hcont : Continuous (fun f : C(Y, ℝ) ↦ fun i : Fin k ↦ f (p i)) :=
        continuous_pi fun i ↦ continuous_eval_const (p i)
      rw [← BorelSpace.measurable_eq (α := C(Y, ℝ))]
      exact hB.preimage hcont.measurable
  have hmap_eq : ∀ (k : ℕ) (p : Fin k → Y),
      ν₁.map (fun f : C(Y, ℝ) ↦ fun i ↦ f (p i)) =
        ν₂.map (fun f : C(Y, ℝ) ↦ fun i ↦ f (p i)) := fun k p ↦ by
    let ev : C(Y, ℝ) → (Fin k → ℝ) := fun f i ↦ f (p i)
    have hev_cont : Continuous ev :=
      continuous_pi fun i ↦ continuous_eval_const (p i)
    let φ : C(Y, ℝ) → EuclideanSpace ℝ (Fin k) := fun f ↦ WithLp.toLp 2 (ev f)
    have hφ_cont : Continuous φ := (PiLp.continuous_toLp 2 _).comp hev_cont
    have hφ_eq : ν₁.map φ = ν₂.map φ := by
      refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
      have hcont_exp : Continuous (fun x : EuclideanSpace ℝ (Fin k) ↦
          Complex.exp (↑⟪x, ξ⟫_ℝ * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)
      rw [charFun_apply, charFun_apply,
        integral_map hφ_cont.measurable.aemeasurable hcont_exp.aestronglyMeasurable,
        integral_map hφ_cont.measurable.aemeasurable hcont_exp.aestronglyMeasurable]
      have hinner : ∀ f : C(Y, ℝ), ⟪φ f, ξ⟫_ℝ = ∑ i : Fin k, ξ.ofLp i * f (p i) := fun f ↦ by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        rfl
      simp_rw [hinner]
      exact hcf k p ξ.ofLp
    have hback : (ν₁.map φ).map WithLp.ofLp = (ν₂.map φ).map WithLp.ofLp := by rw [hφ_eq]
    rw [Measure.map_map (PiLp.continuous_ofLp 2 _).measurable hφ_cont.measurable,
      Measure.map_map (PiLp.continuous_ofLp 2 _).measurable hφ_cont.measurable] at hback
    exact hback
  refine ext_of_generate_finite C hgen hpi (fun S hS ↦ ?_) (by simp)
  rcases hS with ⟨k, p, B, hB, rfl⟩
  have hev_m : Measurable (fun f : C(Y, ℝ) ↦ fun i : Fin k ↦ f (p i)) :=
    (continuous_pi fun i ↦ continuous_eval_const (p i)).measurable
  have h1 := Measure.map_apply hev_m hB (μ := ν₁)
  have h2 := Measure.map_apply hev_m hB (μ := ν₂)
  rw [← h1, ← h2, hmap_eq k p]

/-- Two Borel probability measures on the curried continuous function space `C(X, C(Z, ℝ))` (for
locally compact, second-countable spaces `X` and `Z`) coincide whenever their finite-dimensional
evaluation characteristic functions agree. -/
theorem measure_eq_of_charFun_eval_curry {X Z : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    [TopologicalSpace Z] [LocallyCompactSpace Z] [SecondCountableTopology Z]
    {μ₁ μ₂ : Measure C(X, C(Z, ℝ))} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hcf : ∀ (r : ℕ) (t : Fin r → X) (x : Fin r → Z) (ξ : Fin r → ℝ),
      ∫ F, Complex.exp (↑(∑ q : Fin r, ξ q * F (t q) (x q)) * Complex.I) ∂μ₁ =
        ∫ F, Complex.exp (↑(∑ q : Fin r, ξ q * F (t q) (x q)) * Complex.I) ∂μ₂) :
    μ₁ = μ₂ := by
  let e : C(X × Z, ℝ) ≃ₜ C(X, C(Z, ℝ)) := Homeomorph.curry
  have hmap : μ₁.map e.symm = μ₂.map e.symm := by
    refine measure_eq_of_charFun_eval fun r p ξ ↦ ?_
    have hcont : Continuous (fun f : C(X × Z, ℝ) ↦
        Complex.exp (↑(∑ q : Fin r, ξ q * f (p q)) * Complex.I)) := by
      refine Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
      fun_prop
    rw [integral_map e.symm.continuous.measurable.aemeasurable hcont.aestronglyMeasurable,
      integral_map e.symm.continuous.measurable.aemeasurable hcont.aestronglyMeasurable]
    exact hcf r (fun q ↦ (p q).fst) (fun q ↦ (p q).snd) ξ
  have hback : (μ₁.map e.symm).map e = (μ₂.map e.symm).map e := by rw [hmap]
  rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable,
    Measure.map_map e.continuous.measurable e.symm.continuous.measurable] at hback
  have hid : (e ∘ e.symm) = id := funext e.apply_symm_apply
  simpa only [hid, Measure.map_id] using hback

/-! ### Pointwise Lipschitz and $L^2$ stability bounds -/

/-- The map `u ↦ exp (i u)` on `ℝ` is 1-Lipschitz: `‖e^{iu} - e^{iv}‖ ≤ |u - v|`. -/
theorem norm_cexp_ofReal_mul_I_sub_le (u v : ℝ) :
    ‖Complex.exp (↑u * Complex.I) - Complex.exp (↑v * Complex.I)‖ ≤ |u - v| := by
  have hfac : Complex.exp (↑u * Complex.I) - Complex.exp (↑v * Complex.I) =
      Complex.exp (↑v * Complex.I) * (Complex.exp (↑(u - v) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set θ : ℝ := u - v
  have hsq : ‖Complex.exp (↑θ * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2, Real.cos_sq'] at h
      linarith
    have hsin : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    rw [mul_pow, sq_abs]
    nlinarith
  have hnorm : ‖Complex.exp (↑θ * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    have h1 : 0 ≤ ‖Complex.exp (↑θ * Complex.I) - 1‖ := norm_nonneg _
    have h2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
    nlinarith
  rw [hnorm]
  calc
    2 * |Real.sin (θ / 2)| ≤ 2 * |θ / 2| :=
      mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
    _ = |θ| := by
      rw [abs_div, abs_two]
      ring

/-- $L^2$ stability for complex exponential expectations on a probability space:
`‖∫ ω, e^{i f(ω)} dμ - ∫ ω, e^{i g(ω)} dμ‖ ≤ √(∫ ω, (f ω - g ω)^2 dμ)`. -/
theorem norm_integral_cexp_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ om, Complex.exp (↑(f om) * Complex.I) ∂μ -
        ∫ om, Complex.exp (↑(g om) * Complex.I) ∂μ‖ ≤
      √(∫ om, (f om - g om) ^ 2 ∂μ) := by
  have hint_exp : ∀ {h : Ω → ℝ}, MemLp h 2 μ →
      Integrable (fun om ↦ Complex.exp (↑(h om) * Complex.I)) μ := fun {h} hh ↦ by
    refine Integrable.of_bound
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal).mul continuous_const)).comp_aestronglyMeasurable
        hh.aestronglyMeasurable) 1 (Filter.Eventually.of_forall fun om ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hint_f : Integrable (fun om ↦ Complex.exp (↑(f om) * Complex.I)) μ := hint_exp hf
  have hint_g : Integrable (fun om ↦ Complex.exp (↑(g om) * Complex.I)) μ := hint_exp hg
  have hfg2 : MemLp (fun om ↦ f om - g om) 2 μ := hf.sub hg
  have hfg1 : Integrable (fun om ↦ |f om - g om|) μ :=
    (hfg2.integrable one_le_two).abs
  have hstep1 :
      ‖∫ om, Complex.exp (↑(f om) * Complex.I) ∂μ -
          ∫ om, Complex.exp (↑(g om) * Complex.I) ∂μ‖ ≤
        ∫ om, |f om - g om| ∂μ := by
    rw [← integral_sub hint_f hint_g]
    calc
      ‖∫ om, (Complex.exp (↑(f om) * Complex.I) - Complex.exp (↑(g om) * Complex.I)) ∂μ‖ ≤
          ∫ om, ‖Complex.exp (↑(f om) * Complex.I) - Complex.exp (↑(g om) * Complex.I)‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ om, |f om - g om| ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          hfg1 (Filter.Eventually.of_forall fun om ↦ norm_cexp_ofReal_mul_I_sub_le (f om) (g om))
  have hfg2_abs : MemLp (fun om ↦ |f om - g om|) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]
    exact hfg2.abs.ae_eq (Filter.Eventually.of_forall fun om ↦ Pi.abs_apply _ om)
  have hstep2 : ∫ om, |f om - g om| ∂μ ≤ √(∫ om, (f om - g om) ^ 2 ∂μ) := by
    have hmul := integral_mul_le_Lp_mul_Lq_of_nonneg
      Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun _ : Ω ↦ (zero_le_one : (0 : ℝ) ≤ 1))
      (Filter.Eventually.of_forall fun om ↦ abs_nonneg (f om - g om))
      (memLp_const (1 : ℝ)) hfg2_abs
    have h1 : (∫ _ : Ω, (1 : ℝ) ∂μ) = 1 := by
      simp [Measure.real]
    have hsq : ∀ om, |f om - g om| ^ (2 : ℝ) = (f om - g om) ^ 2 := fun om ↦ by
      rw [Real.rpow_two, sq_abs]
    simp only [one_mul, Real.one_rpow, h1, hsq, Real.sqrt_eq_rpow] at hmul ⊢
    exact hmul
  exact hstep1.trans hstep2

/-! ### Non-vacuity witnesses -/

example :
    let f₁ : C(ℝ, ℝ) := ContinuousMap.const ℝ 0
    let f₂ : C(ℝ, ℝ) := ContinuousMap.id ℝ
    (1 / 2 : ℝ≥0∞) • Measure.dirac f₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac f₂ =
      (1 / 2 : ℝ≥0∞) • Measure.dirac f₂ + (1 / 2 : ℝ≥0∞) • Measure.dirac f₁ := by
  intro f₁ f₂
  have hprob : ∀ a b : C(ℝ, ℝ),
      IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
    fun a b ↦ ⟨by
      simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.add_halves 1⟩
  have : IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac f₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac f₂) := hprob f₁ f₂
  have : IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac f₂ + (1 / 2 : ℝ≥0∞) • Measure.dirac f₁) := hprob f₂ f₁
  refine measure_eq_of_charFun_eval fun k p ξ ↦ ?_
  have ha : Integrable (fun f : C(ℝ, ℝ) ↦ Complex.exp (↑(∑ i : Fin k, ξ i * f (p i)) * Complex.I))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac f₁) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hb : Integrable (fun f : C(ℝ, ℝ) ↦ Complex.exp (↑(∑ i : Fin k, ξ i * f (p i)) * Complex.I))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac f₂) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [integral_add_measure ha hb, integral_add_measure hb ha, add_comm]

example :
    let F₁ : C(ℝ, C(ℝ, ℝ)) := ContinuousMap.const ℝ (ContinuousMap.const ℝ 0)
    let F₂ : C(ℝ, C(ℝ, ℝ)) :=
      Homeomorph.curry ⟨fun p : ℝ × ℝ ↦ p.fst + p.snd, continuous_fst.add continuous_snd⟩
    (1 / 2 : ℝ≥0∞) • Measure.dirac F₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac F₂ =
      (1 / 2 : ℝ≥0∞) • Measure.dirac F₂ + (1 / 2 : ℝ≥0∞) • Measure.dirac F₁ := by
  intro F₁ F₂
  have hprob : ∀ a b : C(ℝ, C(ℝ, ℝ)),
      IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
    fun a b ↦ ⟨by
      simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.add_halves 1⟩
  have : IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac F₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac F₂) := hprob F₁ F₂
  have : IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac F₂ + (1 / 2 : ℝ≥0∞) • Measure.dirac F₁) := hprob F₂ F₁
  refine measure_eq_of_charFun_eval_curry fun r t x ξ ↦ ?_
  have ha : Integrable
      (fun F : C(ℝ, C(ℝ, ℝ)) ↦ Complex.exp (↑(∑ q : Fin r, ξ q * F (t q) (x q)) * Complex.I))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac F₁) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hb : Integrable
      (fun F : C(ℝ, C(ℝ, ℝ)) ↦ Complex.exp (↑(∑ q : Fin r, ξ q * F (t q) (x q)) * Complex.I))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac F₂) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [integral_add_measure ha hb, integral_add_measure hb ha, add_comm]

example : ‖Complex.exp ((1 : ℝ) * Complex.I) - Complex.exp ((0 : ℝ) * Complex.I)‖ ≤ |(1 : ℝ) - 0| :=
  norm_cexp_ofReal_mul_I_sub_le 1 0

example :
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false +
      (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let f : Bool → ℝ := fun b ↦ if b then 1 else 0
    let g : Bool → ℝ := fun b ↦ if b then 2 else 0
    ‖∫ b, Complex.exp (↑(f b) * Complex.I) ∂μ -
        ∫ b, Complex.exp (↑(g b) * Complex.I) ∂μ‖ ≤
      √(∫ b, (f b - g b) ^ 2 ∂μ) := by
  intro μ f g
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1
  exact norm_integral_cexp_sub_le
    (MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun b ↦ by cases b <;> norm_num [f]))
    (MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) 2
      (Filter.Eventually.of_forall fun b ↦ by cases b <;> norm_num [g]))

end PaperLib.ProbabilityTheory
