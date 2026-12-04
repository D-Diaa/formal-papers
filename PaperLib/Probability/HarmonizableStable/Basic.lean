module

public import TauCeti.Probability.Distributions.Stable.Basic

import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Stable.Asymptotics
import TauCeti.Probability.Distributions.Stable.Moments

/-!
# Complex Isotropic `α`-Stable Stochastic Integrals and HFSM Basics

Canonical Layer 3 API for complex-valued rotationally invariant `α`-stable stochastic integrals
with Lebesgue control measure, two-sided power-law tail bounds for standard symmetric `α`-stable
laws, and the Harmonizable Fractional Stable Motion (HFSM) kernel, process predicate, and uniform
modulus supremum.

## Main declarations

- `ProbabilityTheory.IsLAlphaIntegrand` with closure under `0`, negation, scalar multiplication,
  addition, subtraction, finite sums, and a.e. equality.
- `ProbabilityTheory.IsComplexIsotropicStableIntegral` and its complete API:
  `charFun_re`, `hasLaw_re_stableMeasure`, `charFun_fin_re_im`, `iIndepFun_re_of_ae_disjoint`,
  `tendstoInMeasure_of_tendsto_lalpha`, `map_finset_eq`, `map_countable_eq`, and
  `not_isComplexIsotropicStableIntegral_zero`.
- `ProbabilityTheory.stable_abs_tail_bounds`: two-sided power-law tail bounds on `[1, ∞)` for
  standard symmetric `α`-stable laws (`0 < α < 2`).
- `ProbabilityTheory.hfsmKernel`, `ProbabilityTheory.isLAlphaIntegrand_hfsmKernel`,
  `ProbabilityTheory.IsHarmonizableFractionalStableMotion`, and
  `ProbabilityTheory.hfsmUniformModulusSup`.

## Source correspondence

Foundational Layer 3 infrastructure for complex isotropic `α`-stable integrals and HFSM.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Complex `L^α(ℝ)` Integrands -/

/-- A complex-valued function on `ℝ` is an `L^α(ℝ)` integrand (with respect to Lebesgue measure)
when it is a.e. strongly measurable and `ξ ↦ ‖f ξ‖ ^ α` is Lebesgue integrable. -/
def IsLAlphaIntegrand (α : ℝ) (f : ℝ → ℂ) : Prop :=
  AEStronglyMeasurable f volume ∧ Integrable (fun ξ : ℝ ↦ ‖f ξ‖ ^ α) volume

theorem isLAlphaIntegrand_def (α : ℝ) (f : ℝ → ℂ) :
    IsLAlphaIntegrand α f ↔
      AEStronglyMeasurable f volume ∧ Integrable (fun ξ : ℝ ↦ ‖f ξ‖ ^ α) volume :=
  Iff.rfl

theorem IsLAlphaIntegrand.aestronglyMeasurable {α : ℝ} {f : ℝ → ℂ}
    (hf : IsLAlphaIntegrand α f) : AEStronglyMeasurable f volume :=
  hf.1

theorem IsLAlphaIntegrand.integrable {α : ℝ} {f : ℝ → ℂ}
    (hf : IsLAlphaIntegrand α f) : Integrable (fun ξ : ℝ ↦ ‖f ξ‖ ^ α) volume :=
  hf.2

/-- The zero function is an `L^α(ℝ)` integrand for every `α > 0`. -/
theorem isLAlphaIntegrand_zero {α : ℝ} (hα : 0 < α) : IsLAlphaIntegrand α 0 := by
  refine ⟨aestronglyMeasurable_zero, ?_⟩
  simp [Real.zero_rpow hα.ne']

/-- Negation preserves `L^α(ℝ)` integrands. -/
theorem isLAlphaIntegrand_neg {α : ℝ} {f : ℝ → ℂ} (hf : IsLAlphaIntegrand α f) :
    IsLAlphaIntegrand α (fun ξ ↦ -f ξ) :=
  ⟨hf.1.neg, by simpa only [norm_neg] using hf.2⟩

@[simp]
theorem isLAlphaIntegrand_neg_iff {α : ℝ} {f : ℝ → ℂ} :
    IsLAlphaIntegrand α (fun ξ ↦ -f ξ) ↔ IsLAlphaIntegrand α f :=
  ⟨fun h ↦ by simpa only [neg_neg] using isLAlphaIntegrand_neg h, isLAlphaIntegrand_neg⟩

/-- Scalar multiplication by a complex constant preserves `L^α(ℝ)` integrands for `α > 0`. -/
theorem isLAlphaIntegrand_const_mul {α : ℝ} (hα : 0 < α) (c : ℂ) {f : ℝ → ℂ}
    (hf : IsLAlphaIntegrand α f) : IsLAlphaIntegrand α (fun ξ ↦ c * f ξ) := by
  by_cases hc : c = 0
  · subst hc
    have hz : (fun ξ : ℝ ↦ (0 : ℂ) * f ξ) = 0 := by ext ξ; simp
    rw [hz]
    exact isLAlphaIntegrand_zero hα
  refine ⟨hf.1.const_mul c, ?_⟩
  have h : (fun ξ : ℝ ↦ ‖c * f ξ‖ ^ α) = fun ξ : ℝ ↦ ‖c‖ ^ α * ‖f ξ‖ ^ α := by
    ext ξ
    rw [norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg (f ξ))]
  rw [h]
  exact hf.2.const_mul (‖c‖ ^ α)

/-- Sum of two `L^α(ℝ)` integrands is an `L^α(ℝ)` integrand for `α > 0`. -/
theorem isLAlphaIntegrand_add {α : ℝ} (hα : 0 < α) {f g : ℝ → ℂ}
    (hf : IsLAlphaIntegrand α f) (hg : IsLAlphaIntegrand α g) :
    IsLAlphaIntegrand α (fun ξ ↦ f ξ + g ξ) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ ‖f ξ + g ξ‖ ^ α) volume :=
    (hf.1.add hg.1).norm.aemeasurable.pow_const α |>.aestronglyMeasurable
  have hdom : Integrable (fun ξ : ℝ ↦ (2 : ℝ) ^ α * (‖f ξ‖ ^ α + ‖g ξ‖ ^ α)) volume :=
    (hf.2.add hg.2).const_mul ((2 : ℝ) ^ α)
  refine hdom.mono' hmeas (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)]
  have h1 : ‖f ξ + g ξ‖ ≤ 2 * max ‖f ξ‖ ‖g ξ‖ := by
    calc ‖f ξ + g ξ‖ ≤ ‖f ξ‖ + ‖g ξ‖ := norm_add_le _ _
      _ ≤ max ‖f ξ‖ ‖g ξ‖ + max ‖f ξ‖ ‖g ξ‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖f ξ‖ ‖g ξ‖ := by ring
  calc ‖f ξ + g ξ‖ ^ α ≤ (2 * max ‖f ξ‖ ‖g ξ‖) ^ α :=
        Real.rpow_le_rpow (norm_nonneg _) h1 hα.le
    _ = 2 ^ α * (max ‖f ξ‖ ‖g ξ‖) ^ α :=
        Real.mul_rpow (by norm_num) (le_max_iff.mpr (Or.inl (norm_nonneg _)))
    _ ≤ 2 ^ α * (‖f ξ‖ ^ α + ‖g ξ‖ ^ α) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) α)
        rcases le_total ‖f ξ‖ ‖g ξ‖ with hfg | hgf
        · rw [max_eq_right hfg]
          exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) α)
        · rw [max_eq_left hgf]
          exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) α)

/-- Difference of two `L^α(ℝ)` integrands is an `L^α(ℝ)` integrand for `α > 0`. -/
theorem isLAlphaIntegrand_sub {α : ℝ} (hα : 0 < α) {f g : ℝ → ℂ}
    (hf : IsLAlphaIntegrand α f) (hg : IsLAlphaIntegrand α g) :
    IsLAlphaIntegrand α (fun ξ ↦ f ξ - g ξ) := by
  simpa only [sub_eq_add_neg] using isLAlphaIntegrand_add hα hf (isLAlphaIntegrand_neg hg)

/-- Finite sum of `L^α(ℝ)` integrands is an `L^α(ℝ)` integrand for `α > 0`. -/
theorem isLAlphaIntegrand_finset_sum {ι : Type*} {α : ℝ} (hα : 0 < α) (s : Finset ι)
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, IsLAlphaIntegrand α (f i)) :
    IsLAlphaIntegrand α (fun ξ ↦ ∑ i ∈ s, f i ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isLAlphaIntegrand_zero hα
  | insert i s hi ih =>
    have hf' : ∀ j ∈ s, IsLAlphaIntegrand α (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using
      isLAlphaIntegrand_add hα (hf i (Finset.mem_insert_self i s)) (ih hf')

/-- Congruence modulo Lebesgue-null sets preserves `L^α(ℝ)` integrands. -/
theorem isLAlphaIntegrand_congr_ae {α : ℝ} {f g : ℝ → ℂ} (hfg : f =ᵐ[volume] g)
    (hf : IsLAlphaIntegrand α f) : IsLAlphaIntegrand α g :=
  ⟨hf.1.congr hfg, hf.2.congr (hfg.mono fun _ hx ↦ by dsimp only; rw [hx])⟩

/-! ### 2. Complex Rotationally Invariant `α`-Stable Stochastic Integrals -/

/-- A complex-valued rotationally invariant `α`-stable stochastic integral `I` with Lebesgue control
measure on `(Ω, P)`: `P` is a probability measure, `I f` is measurable with characteristic
functional `E[exp(i Re(I f))] = exp(- ∫ |f(ξ)|^α dξ)` for every `L^α(ℝ)` integrand `f`, and `I`
is `ℂ`-linear almost surely. -/
def IsComplexIsotropicStableIntegral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (I : (ℝ → ℂ) → Ω → ℂ) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ f : ℝ → ℂ, IsLAlphaIntegrand α f →
    Measurable (I f) ∧
    ∫ ω, Complex.exp (Complex.I * ((I f ω).re : ℂ)) ∂P =
      ((Real.exp (- ∫ ξ : ℝ, ‖f ξ‖ ^ α) : ℝ) : ℂ)) ∧
  (∀ (a b : ℂ) (f g : ℝ → ℂ), IsLAlphaIntegrand α f → IsLAlphaIntegrand α g →
    I (fun ξ ↦ a * f ξ + b * g ξ) =ᵐ[P] fun ω ↦ a * I f ω + b * I g ω)

theorem isComplexIsotropicStableIntegral_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (I : (ℝ → ℂ) → Ω → ℂ) :
    IsComplexIsotropicStableIntegral P α I ↔
      IsProbabilityMeasure P ∧
      (∀ f : ℝ → ℂ, IsLAlphaIntegrand α f →
        Measurable (I f) ∧
        ∫ ω, Complex.exp (Complex.I * ((I f ω).re : ℂ)) ∂P =
          ((Real.exp (- ∫ ξ : ℝ, ‖f ξ‖ ^ α) : ℝ) : ℂ)) ∧
      (∀ (a b : ℂ) (f g : ℝ → ℂ), IsLAlphaIntegrand α f → IsLAlphaIntegrand α g →
        I (fun ξ ↦ a * f ξ + b * g ξ) =ᵐ[P] fun ω ↦ a * I f ω + b * I g ω) :=
  Iff.rfl

namespace IsComplexIsotropicStableIntegral

section Core

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℝ} {I : (ℝ → ℂ) → Ω → ℂ}

theorem isProbabilityMeasure (hI : IsComplexIsotropicStableIntegral P α I) :
    IsProbabilityMeasure P :=
  hI.1

theorem measurable (hI : IsComplexIsotropicStableIntegral P α I)
    {f : ℝ → ℂ} (hf : IsLAlphaIntegrand α f) : Measurable (I f) :=
  (hI.2.1 f hf).1

theorem integral_exp_re (hI : IsComplexIsotropicStableIntegral P α I)
    {f : ℝ → ℂ} (hf : IsLAlphaIntegrand α f) :
    ∫ ω, Complex.exp (Complex.I * ((I f ω).re : ℂ)) ∂P =
      ((Real.exp (- ∫ ξ : ℝ, ‖f ξ‖ ^ α) : ℝ) : ℂ) :=
  (hI.2.1 f hf).2

theorem linear_ae (hI : IsComplexIsotropicStableIntegral P α I)
    (a b : ℂ) {f g : ℝ → ℂ} (hf : IsLAlphaIntegrand α f) (hg : IsLAlphaIntegrand α g) :
    I (fun ξ ↦ a * f ξ + b * g ξ) =ᵐ[P] fun ω ↦ a * I f ω + b * I g ω :=
  hI.2.2 a b f g hf hg

private theorem zero_ae (hI : IsComplexIsotropicStableIntegral P α I) (hα : 0 < α) :
    I 0 =ᵐ[P] 0 := by
  have hz := isLAlphaIntegrand_zero hα
  have hlin := hI.linear_ae 0 0 hz hz
  simpa [show (fun _ : ℝ ↦ (0 : ℂ)) = 0 from rfl,
    show (fun _ : Ω ↦ (0 : ℂ)) = 0 from rfl] using hlin

private theorem const_mul_ae (hI : IsComplexIsotropicStableIntegral P α I) (hα : 0 < α)
    (c : ℂ) {f : ℝ → ℂ} (hf : IsLAlphaIntegrand α f) :
    I (fun ξ ↦ c * f ξ) =ᵐ[P] fun ω ↦ c * I f ω := by
  have hz := isLAlphaIntegrand_zero hα
  simpa using hI.linear_ae c 0 hf hz

/-- Finite `ℂ`-linearity of a complex isotropic `α`-stable integral almost surely. -/
theorem finset_linear_ae {ι : Type*} (hI : IsComplexIsotropicStableIntegral P α I)
    (hα : α ∈ Ioc 0 2) (s : Finset ι) (c : ι → ℂ) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, IsLAlphaIntegrand α (f i)) :
    I (fun ξ ↦ ∑ i ∈ s, c i * f i ξ) =ᵐ[P] fun ω ↦ ∑ i ∈ s, c i * I (f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hI.zero_ae hα.1
  | insert i s hi ih =>
    have hfs : ∀ j ∈ s, IsLAlphaIntegrand α (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfi := hf i (Finset.mem_insert_self i s)
    have hsum : IsLAlphaIntegrand α (fun ξ ↦ ∑ j ∈ s, c j * f j ξ) :=
      isLAlphaIntegrand_finset_sum hα.1 s fun j hj ↦
        isLAlphaIntegrand_const_mul hα.1 (c j) (hfs j hj)
    have hlin := hI.linear_ae (c i) 1 hfi hsum
    filter_upwards [hlin, ih hfs] with ω hω1 hω2
    simp only [Finset.sum_insert hi]
    simpa [one_mul, hω2] using hω1

/-- Characteristic function of the real part `ω ↦ (I f ω).re`. -/
theorem charFun_re (hI : IsComplexIsotropicStableIntegral P α I) (hα : α ∈ Ioc 0 2)
    {f : ℝ → ℂ} (hf : IsLAlphaIntegrand α f) (t : ℝ) :
    charFun (P.map (fun ω ↦ (I f ω).re)) t =
      ((Real.exp (- |t| ^ α * ∫ ξ : ℝ, ‖f ξ‖ ^ α) : ℝ) : ℂ) := by
  have hmeas_re : Measurable (fun ω ↦ (I f ω).re) :=
    Complex.continuous_re.measurable.comp (hI.measurable hf)
  have hcf : IsLAlphaIntegrand α (fun ξ ↦ (t : ℂ) * f ξ) :=
    isLAlphaIntegrand_const_mul hα.1 (t : ℂ) hf
  rw [charFun_apply_real, integral_map hmeas_re.aemeasurable (by fun_prop)]
  have hae : (fun ω ↦ Complex.exp ((t : ℂ) * ((I f ω).re : ℂ) * Complex.I)) =ᵐ[P]
      fun ω ↦ Complex.exp (Complex.I * ((I (fun ξ ↦ (t : ℂ) * f ξ) ω).re : ℂ)) := by
    filter_upwards [hI.const_mul_ae hα.1 (t : ℂ) hf] with ω hω
    rw [hω, Complex.re_ofReal_mul]
    push_cast
    ring_nf
  rw [integral_congr_ae hae, hI.integral_exp_re hcf]
  congr 2
  have hint : (fun ξ : ℝ ↦ ‖(t : ℂ) * f ξ‖ ^ α) = fun ξ : ℝ ↦ |t| ^ α * ‖f ξ‖ ^ α := by
    ext ξ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg t) (norm_nonneg (f ξ))]
  rw [hint, integral_const_mul]
  ring

/-- The real part `ω ↦ (I f ω).re` has symmetric `α`-stable law `stableMeasure α 0 σ 0` with
scale `σ = (∫ ξ, ‖f ξ‖ ^ α) ^ (1 / α)`. -/
theorem hasLaw_re_stableMeasure (hI : IsComplexIsotropicStableIntegral P α I) (hα : α ∈ Ioc 0 2)
    {f : ℝ → ℂ} (hf : IsLAlphaIntegrand α f) :
    HasLaw (fun ω ↦ (I f ω).re)
      (TauCeti.Probability.stableMeasure α 0
        (Real.toNNReal ((∫ ξ : ℝ, ‖f ξ‖ ^ α) ^ (1 / α))) 0) P := by
  have hmeas : Measurable (fun ω ↦ (I f ω).re) :=
    Complex.continuous_re.measurable.comp (hI.measurable hf)
  refine ⟨hmeas.aemeasurable, ?_⟩
  let _ := hI.isProbabilityMeasure
  have hβ : |(0 : ℝ)| ≤ 1 := by norm_num
  let _ := TauCeti.Probability.isProbabilityMeasure_stableMeasure hα hβ
    (Real.toNNReal ((∫ ξ : ℝ, ‖f ξ‖ ^ α) ^ (1 / α))) 0
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [hI.charFun_re hα hf t]
  have hψ : TauCeti.Probability.stableCharacteristicExponent α 0
      ((Real.toNNReal ((∫ ξ : ℝ, ‖f ξ‖ ^ α) ^ (1 / α)) : ℝ) * t) =
      ((-|(Real.toNNReal ((∫ ξ : ℝ, ‖f ξ‖ ^ α) ^ (1 / α)) : ℝ) * t| ^ α : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [hα.1.ne']
    · rw [TauCeti.Probability.stableCharacteristicExponent_im_eq_mul]
      simp
  rw [TauCeti.Probability.charFun_stableMeasure hα hβ, hψ]
  simp only [zero_mul, Complex.ofReal_zero, zero_add, Complex.ofReal_exp]
  congr 2
  have hint_nn : 0 ≤ ∫ ξ : ℝ, ‖f ξ‖ ^ α :=
    integral_nonneg fun ξ ↦ Real.rpow_nonneg (norm_nonneg (f ξ)) α
  have hpow_nn : 0 ≤ (∫ ξ : ℝ, ‖f ξ‖ ^ α) ^ (1 / α) := Real.rpow_nonneg hint_nn _
  rw [Real.coe_toNNReal _ hpow_nn, abs_mul, abs_of_nonneg hpow_nn,
    Real.mul_rpow hpow_nn (abs_nonneg t), one_div, Real.rpow_inv_rpow hint_nn hα.1.ne']
  ring

private theorem charFun_fintype_re_im {ι : Type*} [Fintype ι]
    (hI : IsComplexIsotropicStableIntegral P α I) (hα : α ∈ Ioc 0 2)
    {f : ι → ℝ → ℂ} (hf : ∀ j, IsLAlphaIntegrand α (f j)) (u v : ι → ℝ) :
    ∫ ω, Complex.exp (Complex.I * (∑ j : ι,
      (u j * (I (f j) ω).re + v j * (I (f j) ω).im) : ℝ)) ∂P =
      ((Real.exp (- ∫ ξ : ℝ,
        ‖∑ j : ι, (Complex.mk (u j) (-v j)) * f j ξ‖ ^ α) : ℝ) : ℂ) := by
  let c : ι → ℂ := fun j ↦ ⟨u j, -v j⟩
  let g : ℝ → ℂ := fun ξ ↦ ∑ j : ι, c j * f j ξ
  have hg : IsLAlphaIntegrand α g :=
    isLAlphaIntegrand_finset_sum hα.1 Finset.univ fun j _ ↦
      isLAlphaIntegrand_const_mul hα.1 (c j) (hf j)
  have hae : (fun ω ↦ Complex.exp (Complex.I * ((∑ j : ι,
      (u j * (I (f j) ω).re + v j * (I (f j) ω).im) : ℝ) : ℂ))) =ᵐ[P]
      fun ω ↦ Complex.exp (Complex.I * ((I g ω).re : ℂ)) := by
    filter_upwards [hI.finset_linear_ae hα Finset.univ c (fun j _ ↦ hf j)] with ω hω
    congr 2
    norm_cast
    rw [hω, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [c, Complex.mul_re]
  rw [integral_congr_ae hae, hI.integral_exp_re hg]

/-- Joint characteristic function of finite real and imaginary parts
`(I (f j)).re` and `(I (f j)).im`. -/
theorem charFun_fin_re_im (hI : IsComplexIsotropicStableIntegral P α I) (hα : α ∈ Ioc 0 2)
    {n : ℕ} {f : Fin n → ℝ → ℂ} (hf : ∀ j, IsLAlphaIntegrand α (f j)) (u v : Fin n → ℝ) :
    ∫ ω, Complex.exp (Complex.I * (∑ j : Fin n,
      (u j * (I (f j) ω).re + v j * (I (f j) ω).im) : ℝ)) ∂P =
      ((Real.exp (- ∫ ξ : ℝ,
        ‖∑ j : Fin n, (Complex.mk (u j) (-v j)) * f j ξ‖ ^ α) : ℝ) : ℂ) :=
  hI.charFun_fintype_re_im hα hf u v

/-- Real parts of integrals of integrands with pairwise a.e. disjoint supports are mutually
independent. -/
theorem iIndepFun_re_of_ae_disjoint (hI : IsComplexIsotropicStableIntegral P α I)
    (hα : α ∈ Ioc 0 2) {f : ℕ → ℝ → ℂ} (hf : ∀ n, IsLAlphaIntegrand α (f n))
    (hdisj : ∀ i j, i ≠ j → ∀ᵐ ξ ∂volume, f i ξ = 0 ∨ f j ξ = 0) :
    iIndepFun (fun n ω ↦ (I (f n) ω).re) P := by
  classical
  let _ := hI.isProbabilityMeasure
  rw [iIndepFun_iff_finset]
  intro s
  have hmeas : ∀ j : s, AEMeasurable (fun ω ↦ (I (f j.1) ω).re) P := fun j ↦
    (Complex.continuous_re.measurable.comp (hI.measurable (hf j.1))).aemeasurable
  change iIndepFun (fun (j : s) ω ↦ (I (f j.1) ω).re) P
  rw [iIndepFun_iff_charFun_pi hmeas]
  intro t
  have hLHS : charFun (P.map (fun ω ↦ WithLp.toLp 2 (fun j : s ↦ (I (f j.1) ω).re))) t =
      ∫ ω, Complex.exp (Complex.I * (∑ j : s,
        (t.ofLp j * (I (f j.1) ω).re + 0 * (I (f j.1) ω).im) : ℝ)) ∂P := by
    have hmeas_lp : Measurable (fun ω ↦ WithLp.toLp 2 (fun j : s ↦ (I (f j.1) ω).re)) :=
      (PiLp.continuous_toLp 2 (fun _ : s ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun j ↦
          Complex.continuous_re.measurable.comp (hI.measurable (hf j.1)))
    rw [charFun_apply, integral_map hmeas_lp.aemeasurable (by fun_prop)]
    congr 1 with ω
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [mul_comm Complex.I]
    congr 1
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hLHS,
    hI.charFun_fintype_re_im hα (fun j : s ↦ hf j.1) (fun j ↦ t.ofLp j) (fun _ ↦ 0)]
  have hdisj_s : ∀ᵐ ξ ∂volume, ∀ i j : s, i ≠ j → f i.1 ξ = 0 ∨ f j.1 ξ = 0 := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact ae_of_all _ fun _ h ↦ absurd hij h
    · exact (hdisj i.1 j.1 (fun h ↦ hij (Subtype.ext h))).mono fun _ h _ ↦ h
  have hint_eq : ∫ ξ : ℝ, ‖∑ j : s, (Complex.mk (t.ofLp j) (-0)) * f j.1 ξ‖ ^ α =
      ∑ j : s, |t.ofLp j| ^ α * ∫ ξ : ℝ, ‖f j.1 ξ‖ ^ α := by
    have hae_sum :
        (fun ξ : ℝ ↦ ‖∑ j : s, (Complex.mk (t.ofLp j) (-0)) * f j.1 ξ‖ ^ α) =ᵐ[volume]
        fun ξ : ℝ ↦ ∑ j : s, |t.ofLp j| ^ α * ‖f j.1 ξ‖ ^ α := by
      filter_upwards [hdisj_s] with ξ hξ
      have hterm :
          ∀ j : s, (Complex.mk (t.ofLp j) (-0)) * f j.1 ξ = (t.ofLp j : ℂ) * f j.1 ξ := by
        intro j
        apply Complex.ext <;> simp
      simp_rw [hterm]
      by_cases hex : ∃ j₀ : s, f j₀.1 ξ ≠ 0
      · obtain ⟨j₀, hj₀⟩ := hex
        have hzero : ∀ j : s, j ≠ j₀ → f j.1 ξ = 0 := fun j hj ↦
          (hξ j j₀ hj).resolve_right hj₀
        rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hzero j hj]) (by simp),
          Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hzero j hj, Real.zero_rpow hα.1.ne'])
            (by simp)]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
      · push Not at hex
        simp [hex, Real.zero_rpow hα.1.ne']
    rw [integral_congr_ae hae_sum, integral_finsetSum _ (fun j _ ↦
      (hf j.1).integrable.const_mul (|t.ofLp j| ^ α))]
    refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  rw [hint_eq, ← Finset.sum_neg_distrib, Real.exp_sum, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hI.charFun_re hα (hf j.1) (t.ofLp j)]
  ring_nf

private theorem measureReal_abs_re_ge_le (hI : IsComplexIsotropicStableIntegral P α I)
    (hα : α ∈ Ioc 0 2) {h : ℝ → ℂ} (hh : IsLAlphaIntegrand α h) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |(I h ω).re|} ≤
      ((∫ ξ : ℝ, ‖h ξ‖ ^ α) ^ (1 / 2 : ℝ) * 2 ^ (α / 2) *
        Gamma ((α / 2 + 1) / 2) * Gamma (1 - (α / 2) / α) /
        (√π * Gamma (1 - (α / 2) / 2))) / ε ^ (α / 2) := by
  let _ := hI.isProbabilityMeasure
  let σ : ℝ≥0 := Real.toNNReal ((∫ ξ : ℝ, ‖h ξ‖ ^ α) ^ (1 / α))
  have hlaw : HasLaw (fun ω ↦ (I h ω).re) (TauCeti.Probability.stableMeasure α 0 σ 0) P :=
    hI.hasLaw_re_stableMeasure hα hh
  have hq0 : 0 < α / 2 := half_pos hα.1
  have hqα : α / 2 < α := half_lt_self hα.1
  have hint : Integrable (fun ω ↦ |(I h ω).re| ^ (α / 2)) P :=
    (hlaw.integrable_abs_rpow_iff_stableMeasure hα (by simp) hq0).2 (Or.inr (Or.inr hqα))
  have hmom := hlaw.integral_abs_sub_rpow_stableMeasure hα hq0 hqα
  simp only [sub_zero] at hmom
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (f := fun ω ↦ |(I h ω).re| ^ (α / 2))
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint (ε ^ (α / 2))
  have hsub : {ω | ε ≤ |(I h ω).re|} ⊆ {ω | ε ^ (α / 2) ≤ |(I h ω).re| ^ (α / 2)} :=
    fun ω hω ↦ Real.rpow_le_rpow hε.le hω hq0.le
  have hεq : 0 < ε ^ (α / 2) := Real.rpow_pos_of_pos hε _
  have hint_nn : 0 ≤ ∫ ξ : ℝ, ‖h ξ‖ ^ α :=
    integral_nonneg fun ξ ↦ Real.rpow_nonneg (norm_nonneg (h ξ)) α
  have hpow_nn : 0 ≤ (∫ ξ : ℝ, ‖h ξ‖ ^ α) ^ (1 / α) := Real.rpow_nonneg hint_nn _
  have hσ_eq : (σ : ℝ) ^ (α / 2) = (∫ ξ : ℝ, ‖h ξ‖ ^ α) ^ (1 / 2 : ℝ) := by
    simp only [σ, Real.coe_toNNReal _ hpow_nn, ← Real.rpow_mul hint_nn]
    congr 1
    field_simp [hα.1.ne']
  rw [measureReal_def]
  calc P.real {ω | ε ≤ |(I h ω).re|}
      ≤ P.real {ω | ε ^ (α / 2) ≤ |(I h ω).re| ^ (α / 2)} := measureReal_mono hsub
    _ ≤ (∫ ω, |(I h ω).re| ^ (α / 2) ∂P) / ε ^ (α / 2) := (le_div_iff₀' hεq).mpr hmarkov
    _ = ((∫ ξ : ℝ, ‖h ξ‖ ^ α) ^ (1 / 2 : ℝ) * 2 ^ (α / 2) *
          Gamma ((α / 2 + 1) / 2) * Gamma (1 - (α / 2) / α) /
          (√π * Gamma (1 - (α / 2) / 2))) / ε ^ (α / 2) := by rw [hmom, hσ_eq]

/-- Convergence in `L^α(ℝ)` implies convergence in probability of the stochastic integrals. -/
theorem tendstoInMeasure_of_tendsto_lalpha (hI : IsComplexIsotropicStableIntegral P α I)
    (hα : α ∈ Ioc 0 2) {f : ℕ → ℝ → ℂ} (hf : ∀ n, IsLAlphaIntegrand α (f n))
    {g : ℝ → ℂ} (hg : IsLAlphaIntegrand α g)
    (htend : Tendsto (fun n ↦ ∫ ξ : ℝ, ‖f n ξ - g ξ‖ ^ α) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ↦ I (f n)) atTop (I g) := by
  let _ := hI.isProbabilityMeasure
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  have hC : ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, P.real {ω | ε ≤ ‖I (f n) ω - I g ω‖} ≤
      M * (∫ ξ : ℝ, ‖f n ξ - g ξ‖ ^ α) ^ (1 / 2 : ℝ) := by
    let C₀ : ℝ :=
      (2 ^ (α / 2) * Gamma ((α / 2 + 1) / 2) * Gamma (1 - (α / 2) / α) /
        (√π * Gamma (1 - (α / 2) / 2))) / (ε / 2) ^ (α / 2)
    refine ⟨2 * max C₀ 1, by positivity, fun n ↦ ?_⟩
    let h : ℝ → ℂ := fun ξ ↦ f n ξ - g ξ
    have hh : IsLAlphaIntegrand α h := isLAlphaIntegrand_sub hα.1 (hf n) hg
    have hhi : IsLAlphaIntegrand α (fun ξ ↦ -Complex.I * h ξ) :=
      isLAlphaIntegrand_const_mul hα.1 (-Complex.I) hh
    have hae_sub : (fun ω ↦ I (f n) ω - I g ω) =ᵐ[P] fun ω ↦ I h ω := by
      filter_upwards [hI.linear_ae 1 (-1) (hf n) hg] with ω hω
      simpa [h, sub_eq_add_neg] using hω.symm
    have hae_im : (fun ω ↦ (I h ω).im) =ᵐ[P] fun ω ↦ (I (fun ξ ↦ -Complex.I * h ξ) ω).re := by
      filter_upwards [hI.const_mul_ae hα.1 (-Complex.I) hh] with ω hω
      rw [hω]
      simp
    have hle : P.real {ω | ε ≤ ‖I (f n) ω - I g ω‖} ≤
        P.real {ω | ε / 2 ≤ |(I h ω).re|} +
          P.real {ω | ε / 2 ≤ |(I (fun ξ ↦ -Complex.I * h ξ) ω).re|} := by
      have hset : {ω | ε ≤ ‖I (f n) ω - I g ω‖} ≤ᵐ[P]
          ({ω | ε / 2 ≤ |(I h ω).re|} ∪
            {ω | ε / 2 ≤ |(I (fun ξ ↦ -Complex.I * h ξ) ω).re|} : Set Ω) := by
        filter_upwards [hae_sub, hae_im] with ω hω1 hω2
        intro hmem
        change ε ≤ ‖I (f n) ω - I g ω‖ at hmem
        rw [hω1] at hmem
        by_contra hnot
        simp only [mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
        have hnorm : ‖I h ω‖ ≤ |(I h ω).re| + |(I h ω).im| := Complex.norm_le_abs_re_add_abs_im _
        rw [hω2] at hnorm
        linarith
      calc P.real {ω | ε ≤ ‖I (f n) ω - I g ω‖}
          ≤ P.real ({ω | ε / 2 ≤ |(I h ω).re|} ∪
              {ω | ε / 2 ≤ |(I (fun ξ ↦ -Complex.I * h ξ) ω).re|}) := by
            rw [measureReal_def, measureReal_def]
            exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hset)
        _ ≤ P.real {ω | ε / 2 ≤ |(I h ω).re|} +
              P.real {ω | ε / 2 ≤ |(I (fun ξ ↦ -Complex.I * h ξ) ω).re|} :=
            measureReal_union_le _ _
    have hb1 := hI.measureReal_abs_re_ge_le hα hh (half_pos hε)
    have hb2 := hI.measureReal_abs_re_ge_le hα hhi (half_pos hε)
    have hnorm_i : ∫ ξ : ℝ, ‖-Complex.I * h ξ‖ ^ α = ∫ ξ : ℝ, ‖h ξ‖ ^ α := by
      congr 1 with ξ
      simp
    rw [hnorm_i] at hb2
    have hC0_le : C₀ ≤ max C₀ 1 := le_max_left _ _
    have hpow_nn : 0 ≤ (∫ ξ : ℝ, ‖h ξ‖ ^ α) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (integral_nonneg fun ξ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
    calc P.real {ω | ε ≤ ‖I (f n) ω - I g ω‖}
        ≤ P.real {ω | ε / 2 ≤ |(I h ω).re|} +
            P.real {ω | ε / 2 ≤ |(I (fun ξ ↦ -Complex.I * h ξ) ω).re|} := hle
      _ ≤ ((∫ ξ : ℝ, ‖h ξ‖ ^ α) ^ (1 / 2 : ℝ) * 2 ^ (α / 2) *
            Gamma ((α / 2 + 1) / 2) * Gamma (1 - (α / 2) / α) /
            (√π * Gamma (1 - (α / 2) / 2))) / (ε / 2) ^ (α / 2) +
          ((∫ ξ : ℝ, ‖h ξ‖ ^ α) ^ (1 / 2 : ℝ) * 2 ^ (α / 2) *
            Gamma ((α / 2 + 1) / 2) * Gamma (1 - (α / 2) / α) /
            (√π * Gamma (1 - (α / 2) / 2))) / (ε / 2) ^ (α / 2) := add_le_add hb1 hb2
      _ = 2 * C₀ * (∫ ξ : ℝ, ‖h ξ‖ ^ α) ^ (1 / 2 : ℝ) := by simp only [C₀]; ring
      _ ≤ 2 * max C₀ 1 * (∫ ξ : ℝ, ‖h ξ‖ ^ α) ^ (1 / 2 : ℝ) := by
          gcongr
  obtain ⟨M, hMpos, hM⟩ := hC
  have hrpow : Tendsto (fun n ↦ M * (∫ ξ : ℝ, ‖f n ξ - g ξ‖ ^ α) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ (∫ ξ : ℝ, ‖f n ξ - g ξ‖ ^ α) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      rw [← Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp
        htend
    simpa using h0.const_mul M
  rcases eq_or_ne δ ⊤ with rfl | hδtop
  · exact ⟨0, fun n _ ↦ le_trans (measure_mono (subset_univ _)) (by simp)⟩
  have hδpos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hrpow δ.toReal hδpos
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hMpos.le
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _))] at hdist
  have hle : P.real {ω | ε ≤ ‖I (f n) ω - I g ω‖} ≤ δ.toReal := (hM n).trans hdist.le
  rw [measureReal_def] at hle
  calc P {ω | ε ≤ ‖I (f n) ω - I g ω‖}
      = ENNReal.ofReal (P {ω | ε ≤ ‖I (f n) ω - I g ω‖}).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    _ ≤ ENNReal.ofReal δ.toReal := ENNReal.ofReal_le_ofReal hle
    _ = δ := ENNReal.ofReal_toReal hδtop

/-- Two realizations of the complex isotropic `α`-stable integral have identical finite-dimensional
marginal distributions. -/
theorem map_finset_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {I₁ : (ℝ → ℂ) → Ω₁ → ℂ} {I₂ : (ℝ → ℂ) → Ω₂ → ℂ}
    (hI₁ : IsComplexIsotropicStableIntegral P₁ α I₁)
    (hI₂ : IsComplexIsotropicStableIntegral P₂ α I₂)
    (hα : α ∈ Ioc 0 2) {ι : Type*} {f : ι → ℝ → ℂ}
    (hf : ∀ i, IsLAlphaIntegrand α (f i)) (F : Finset ι) :
    P₁.map (fun ω (i : F) ↦ I₁ (f i) ω) = P₂.map (fun ω (i : F) ↦ I₂ (f i) ω) := by
  classical
  let _ := hI₁.isProbabilityMeasure
  let _ := hI₂.isProbabilityMeasure
  have hm₁ : Measurable (fun ω (i : F) ↦ I₁ (f i) ω) :=
    measurable_pi_iff.mpr fun i ↦ hI₁.measurable (hf i)
  have hm₂ : Measurable (fun ω (i : F) ↦ I₂ (f i) ω) :=
    measurable_pi_iff.mpr fun i ↦ hI₂.measurable (hf i)
  let _ : IsProbabilityMeasure (P₁.map (fun ω (i : F) ↦ I₁ (f i) ω)) :=
    (Measure.isProbabilityMeasure_map_iff hm₁.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (P₂.map (fun ω (i : F) ↦ I₂ (f i) ω)) :=
    (Measure.isProbabilityMeasure_map_iff hm₂.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  let u : F → ℝ := fun j ↦ L (Pi.single j (1 : ℂ))
  let v : F → ℝ := fun j ↦ L (Pi.single j Complex.I)
  have hL_eq : ∀ x : F → ℂ, L x = ∑ j : F, (u j * (x j).re + v j * (x j).im) := by
    intro x
    have hx : x = ∑ j : F,
        ((x j).re • (Pi.single j (1 : ℂ) : F → ℂ) +
          (x j).im • (Pi.single j Complex.I : F → ℂ)) := by
      ext k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (by simp)]
      simp [Complex.re_add_im]
    nth_rw 1 [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm (x j).re, mul_comm (x j).im]
  have hchar₁ : charFunDual (P₁.map (fun ω (i : F) ↦ I₁ (f i) ω)) L =
      ((Real.exp (- ∫ ξ : ℝ,
        ‖∑ j : F, (Complex.mk (u j) (-v j)) * f j.1 ξ‖ ^ α) : ℝ) : ℂ) := by
    rw [charFunDual_apply, integral_map hm₁.aemeasurable (by fun_prop)]
    have hcongr : ∫ ω, Complex.exp ((L (fun i : F ↦ I₁ (f i) ω) : ℂ) * Complex.I) ∂P₁ =
        ∫ ω, Complex.exp (Complex.I * ((∑ j : F,
          (u j * (I₁ (f j.1) ω).re + v j * (I₁ (f j.1) ω).im) : ℝ) : ℂ)) ∂P₁ := by
      congr 1 with ω
      rw [hL_eq, mul_comm Complex.I]
    rw [hcongr, hI₁.charFun_fintype_re_im hα (fun j : F ↦ hf j.1) u v]
  have hchar₂ : charFunDual (P₂.map (fun ω (i : F) ↦ I₂ (f i) ω)) L =
      ((Real.exp (- ∫ ξ : ℝ,
        ‖∑ j : F, (Complex.mk (u j) (-v j)) * f j.1 ξ‖ ^ α) : ℝ) : ℂ) := by
    rw [charFunDual_apply, integral_map hm₂.aemeasurable (by fun_prop)]
    have hcongr : ∫ ω, Complex.exp ((L (fun i : F ↦ I₂ (f i) ω) : ℂ) * Complex.I) ∂P₂ =
        ∫ ω, Complex.exp (Complex.I * ((∑ j : F,
          (u j * (I₂ (f j.1) ω).re + v j * (I₂ (f j.1) ω).im) : ℝ) : ℂ)) ∂P₂ := by
      congr 1 with ω
      rw [hL_eq, mul_comm Complex.I]
    rw [hcongr, hI₂.charFun_fintype_re_im hα (fun j : F ↦ hf j.1) u v]
  exact hchar₁.trans hchar₂.symm

/-- Two realizations of the complex isotropic `α`-stable integral have identical joint laws on any
family of `L^α(ℝ)` integrands. -/
theorem map_countable_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {I₁ : (ℝ → ℂ) → Ω₁ → ℂ} {I₂ : (ℝ → ℂ) → Ω₂ → ℂ}
    (hI₁ : IsComplexIsotropicStableIntegral P₁ α I₁)
    (hI₂ : IsComplexIsotropicStableIntegral P₂ α I₂)
    (hα : α ∈ Ioc 0 2) {ι : Type*} {f : ι → ℝ → ℂ}
    (hf : ∀ i, IsLAlphaIntegrand α (f i)) :
    P₁.map (fun ω (i : ι) ↦ I₁ (f i) ω) = P₂.map (fun ω (i : ι) ↦ I₂ (f i) ω) := by
  let _ := hI₁.isProbabilityMeasure
  let _ := hI₂.isProbabilityMeasure
  let Q : ∀ F : Finset ι, Measure (∀ i : F, ℂ) := fun F ↦ P₁.map (fun ω (i : F) ↦ I₁ (f i) ω)
  have hQ_fin : ∀ F : Finset ι, IsFiniteMeasure (Q F) := fun F ↦ by
    have hm : Measurable (fun ω (i : F) ↦ I₁ (f i) ω) :=
      measurable_pi_iff.mpr fun i ↦ hI₁.measurable (hf i)
    let _ : IsProbabilityMeasure (P₁.map (fun ω (i : F) ↦ I₁ (f i) ω)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    infer_instance
  have hm₁ : Measurable (fun ω (i : ι) ↦ I₁ (f i) ω) :=
    measurable_pi_iff.mpr fun i ↦ hI₁.measurable (hf i)
  have hm₂ : Measurable (fun ω (i : ι) ↦ I₂ (f i) ω) :=
    measurable_pi_iff.mpr fun i ↦ hI₂.measurable (hf i)
  have hlim₁ : IsProjectiveLimit (P₁.map (fun ω (i : ι) ↦ I₁ (f i) ω)) Q := by
    intro F
    rw [Measure.map_map (Finset.measurable_restrict F) hm₁]
    rfl
  have hlim₂ : IsProjectiveLimit (P₂.map (fun ω (i : ι) ↦ I₂ (f i) ω)) Q := by
    intro F
    rw [Measure.map_map (Finset.measurable_restrict F) hm₂]
    exact (hI₁.map_finset_eq hI₂ hα hf F).symm
  exact hlim₁.unique hlim₂

end Core

end IsComplexIsotropicStableIntegral

/-- The zero map cannot realize a complex isotropic `α`-stable stochastic integral for `α ≠ 0`. -/
theorem not_isComplexIsotropicStableIntegral_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {α : ℝ} (hα : α ≠ 0) :
    ¬ IsComplexIsotropicStableIntegral P α 0 := by
  intro hI
  let _ := hI.isProbabilityMeasure
  let f : ℝ → ℂ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
  have hf_meas : AEStronglyMeasurable f volume :=
    (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable
  have hf_rpow : (fun ξ : ℝ ↦ ‖f ξ‖ ^ α) = Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) := by
    ext ξ
    by_cases hξ : ξ ∈ Set.Icc (0 : ℝ) 1
    · simp [f, hξ]
    · simp [f, hξ, Real.zero_rpow hα]
  have hf_int : Integrable (fun ξ : ℝ ↦ ‖f ξ‖ ^ α) volume := by
    rw [hf_rpow]
    exact integrableOn_const (hs := by simp) |>.integrable_indicator measurableSet_Icc
  have heq := hI.integral_exp_re ⟨hf_meas, hf_int⟩
  have hint : ∫ ξ : ℝ, ‖f ξ‖ ^ α = 1 := by
    rw [hf_rpow, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one]
  simp only [Pi.zero_apply, Complex.zero_re, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    integral_const, probReal_univ, one_smul, hint, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_one] at heq
  have hre := congrArg Complex.re heq
  rw [Complex.one_re, ← Complex.ofReal_one, ← Complex.ofReal_neg, Complex.exp_ofReal_re] at hre
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-! ### 3. Two-Sided Tail Bounds for Standard Symmetric `α`-Stable Laws -/

/-- Two-sided power-law tail bounds on `[1, ∞)` for any random variable with standard symmetric
`α`-stable law `stableMeasure α 0 1 0` (`0 < α < 2`). -/
theorem stable_abs_tail_bounds {α : ℝ} (hα : α ∈ Ioo 0 2) :
    ∃ c₂ c₃ : ℝ, 0 < c₂ ∧ c₂ < c₃ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ},
        HasLaw Z (TauCeti.Probability.stableMeasure α 0 1 0) P →
        ∀ z : ℝ, 1 ≤ z →
          c₂ * z ^ (-α) ≤ P.real {ω | z < |Z ω|} ∧
          P.real {ω | z < |Z ω|} ≤ c₃ * z ^ (-α) := by
  let μ := TauCeti.Probability.stableMeasure α 0 1 0
  have hβ : |(0 : ℝ)| ≤ 1 := by norm_num
  let _ := TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα.1, hα.2.le⟩ hβ 1 0
  have hright := TauCeti.Probability.tendsto_rpow_mul_stableMeasure_real_Ioi hα hβ (s := 1) (m := 0)
  have hleft :=
    TauCeti.Probability.tendsto_rpow_mul_stableMeasure_real_Iio_neg hα hβ (s := 1) (m := 0)
  let c : ℝ := TauCeti.Probability.stableTailConstant α
  have hc_pos : 0 < c := TauCeti.Probability.stableTailConstant_pos hα
  have hsum : Tendsto (fun x : ℝ ↦ x ^ α * (μ.real (Ioi x) + μ.real (Iio (-x)))) atTop
      (𝓝 (2 * c)) := by
    have hadd := hright.add hleft
    simp only [NNReal.coe_one, Real.one_rpow, mul_one, add_zero, sub_zero] at hadd
    rw [show TauCeti.Probability.stableTailConstant α +
        TauCeti.Probability.stableTailConstant α = 2 * c by dsimp [c]; ring] at hadd
    exact hadd.congr fun x ↦ by dsimp [μ]; ring
  have hIcc : ∀ᶠ x in atTop, x ^ α * (μ.real (Ioi x) + μ.real (Iio (-x))) ∈ Icc c (3 * c) :=
    hsum.eventually (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hIcc
  let R : ℝ := max R₀ 1
  have hR_ge_one : 1 ≤ R := le_max_right R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge_one
  have hR_bound : ∀ z : ℝ, R ≤ z →
      c * z ^ (-α) ≤ μ.real {x : ℝ | z < |x|} ∧ μ.real {x : ℝ | z < |x|} ≤ (3 * c) * z ^ (-α) := by
    intro z hz
    have hz_pos : 0 < z := lt_of_lt_of_le hR_pos hz
    have hsplit : {x : ℝ | z < |x|} = Ioi z ∪ Iio (-z) := by
      ext x
      simp [lt_abs, lt_neg]
    have hdisj : Disjoint (Ioi z) (Iio (-z)) := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [mem_Ioi, mem_Iio] at hx1 hx2
      linarith
    have hmeas_eq : μ.real {x : ℝ | z < |x|} = μ.real (Ioi z) + μ.real (Iio (-z)) := by
      rw [hsplit, measureReal_union hdisj measurableSet_Iio]
    have hb := hR₀ z (le_trans (le_max_left R₀ 1) hz)
    have hzr : 0 < z ^ α := Real.rpow_pos_of_pos hz_pos α
    rw [← hmeas_eq] at hb
    rw [Real.rpow_neg hz_pos.le, mul_inv_le_iff₀ hzr, le_mul_inv_iff₀ hzr]
    constructor
    · exact hb.1.trans_eq (by ring)
    · exact (mul_comm _ _).trans_le hb.2
  refine ⟨c * R ^ (-α), max (3 * c + 1) (R ^ α),
    mul_pos hc_pos (Real.rpow_pos_of_pos hR_pos _), ?_, ?_⟩
  · have hR_neg_le : R ^ (-α) ≤ 1 := by
      rw [Real.rpow_neg hR_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hR_ge_one hα.1.le)
    calc c * R ^ (-α) ≤ c * 1 := mul_le_mul_of_nonneg_left hR_neg_le hc_pos.le
      _ = c := mul_one c
      _ < 3 * c + 1 := by linarith
      _ ≤ max (3 * c + 1) (R ^ α) := le_max_left _ _
  · intro Ω _ P Z hZ z hz1
    have hprob : P.real {ω | z < |Z ω|} = μ.real {x : ℝ | z < |x|} :=
      hZ.measureReal_eq (p := fun x : ℝ ↦ z < |x|)
        (measurableSet_lt measurable_const continuous_abs.measurable)
    rw [hprob]
    have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz1
    rcases le_or_gt R z with hzR | hzR
    · obtain ⟨hlo, hhi⟩ := hR_bound z hzR
      have hR_neg_le : R ^ (-α) ≤ 1 := by
        rw [Real.rpow_neg hR_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hR_ge_one hα.1.le)
      refine ⟨?_, hhi.trans ?_⟩
      · calc c * R ^ (-α) * z ^ (-α) ≤ c * 1 * z ^ (-α) := by
              gcongr
          _ = c * z ^ (-α) := by ring
          _ ≤ μ.real {x : ℝ | z < |x|} := hlo
      · exact mul_le_mul_of_nonneg_right
          ((by linarith : 3 * c ≤ 3 * c + 1).trans (le_max_left _ _))
          (Real.rpow_nonneg hz_pos.le _)
    · obtain ⟨hloR, _⟩ := hR_bound R le_rfl
      have hz_neg_le : z ^ (-α) ≤ 1 := by
        rw [Real.rpow_neg hz_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hz1 hα.1.le)
      have hmono : μ.real {x : ℝ | R < |x|} ≤ μ.real {x : ℝ | z < |x|} :=
        measureReal_mono fun x hx ↦ lt_trans hzR hx
      have hle_one : μ.real {x : ℝ | z < |x|} ≤ 1 :=
        (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      refine ⟨?_, ?_⟩
      · calc c * R ^ (-α) * z ^ (-α) ≤ c * R ^ (-α) * 1 := by gcongr
          _ = c * R ^ (-α) := mul_one _
          _ ≤ μ.real {x : ℝ | R < |x|} := hloR
          _ ≤ μ.real {x : ℝ | z < |x|} := hmono
      · have hzα_le : z ^ α ≤ R ^ α := Real.rpow_le_rpow hz_pos.le hzR.le hα.1.le
        have h1 : (1 : ℝ) = z ^ α * z ^ (-α) := by
          rw [Real.rpow_neg hz_pos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hz_pos α).ne']
        calc μ.real {x : ℝ | z < |x|} ≤ 1 := hle_one
          _ = z ^ α * z ^ (-α) := h1
          _ ≤ R ^ α * z ^ (-α) := by gcongr
          _ ≤ max (3 * c + 1) (R ^ α) * z ^ (-α) := by
              gcongr
              exact le_max_right _ _

/-! ### 4. Canonical HFSM Kernel, Predicate, and Uniform Modulus Supremum -/

/-- The spectral kernel of Harmonizable Fractional Stable Motion at time `t` and frequency `ξ`:
`(exp(i t ξ) - 1) / |ξ| ^ (H + 1 / α)`. -/
def hfsmKernel (α H t ξ : ℝ) : ℂ :=
  (Complex.exp (Complex.I * t * ξ) - 1) / ((|ξ| ^ (H + 1 / α) : ℝ) : ℂ)

theorem hfsmKernel_def (α H t ξ : ℝ) :
    hfsmKernel α H t ξ =
      (Complex.exp (Complex.I * t * ξ) - 1) / ((|ξ| ^ (H + 1 / α) : ℝ) : ℂ) :=
  rfl

@[simp]
theorem hfsmKernel_zero (α H ξ : ℝ) : hfsmKernel α H 0 ξ = 0 := by simp [hfsmKernel]

@[simp]
theorem hfsmKernel_apply_zero (α H t : ℝ) : hfsmKernel α H t 0 = 0 := by simp [hfsmKernel]

/-- For `α ∈ (0, 2]` and `H ∈ (0, 1)`, the HFSM kernel `hfsmKernel α H t` belongs to `L^α(ℝ)`. -/
theorem isLAlphaIntegrand_hfsmKernel {α H : ℝ} (hα : α ∈ Ioc 0 2) (hH : H ∈ Ioo 0 1) (t : ℝ) :
    IsLAlphaIntegrand α (hfsmKernel α H t) := by
  have hm : Measurable (hfsmKernel α H t) := by
    unfold hfsmKernel
    fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hmeas_rpow : AEStronglyMeasurable (fun ξ : ℝ ↦ ‖hfsmKernel α H t ξ‖ ^ α) volume :=
    (hm.norm.pow_const α).aestronglyMeasurable
  have heven : ∀ ξ : ℝ, ‖hfsmKernel α H t (-ξ)‖ ^ α = ‖hfsmKernel α H t ξ‖ ^ α := by
    intro ξ
    congr 1
    simp only [hfsmKernel, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    congr 1
    have hconj : Complex.exp (Complex.I * t * (-ξ : ℝ)) - 1 =
        starRingEnd ℂ (Complex.exp (Complex.I * t * (ξ : ℝ)) - 1) := by
      simp only [map_sub, map_one, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, Complex.ofReal_neg]
      ring_nf
    rw [hconj, Complex.norm_conj]
  have hint_Ioc : IntegrableOn (fun ξ : ℝ ↦ ‖hfsmKernel α H t ξ‖ ^ α) (Ioc 0 1) volume := by
    have hr : -1 < α * (1 - H) - 1 := by
      have h1 : 0 < α * (1 - H) := mul_pos hα.1 (sub_pos.mpr hH.2)
      linarith
    have hpow : IntegrableOn (fun ξ : ℝ ↦ |t| ^ α * ξ ^ (α * (1 - H) - 1)) (Ioc 0 1) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hr)).const_mul (|t| ^ α)
    refine hpow.mono' (hmeas_rpow.restrict) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun ξ hξ ↦ ?_
    have hξ0 : 0 < ξ := hξ.1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)]
    simp only [hfsmKernel, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hξ0]
    rw [abs_of_pos (Real.rpow_pos_of_pos hξ0 _)]
    have hnum : ‖Complex.exp (Complex.I * t * ξ) - 1‖ ≤ |t| * ξ := by
      have hle := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * ξ)
      simpa [mul_assoc, Complex.ofReal_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hξ0] using hle
    have hdiv : ‖Complex.exp (Complex.I * t * ξ) - 1‖ / ξ ^ (H + 1 / α) ≤
        (|t| * ξ) / ξ ^ (H + 1 / α) :=
      div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hξ0.le _)
    have hrpow_div : ((|t| * ξ) / ξ ^ (H + 1 / α)) ^ α = |t| ^ α * ξ ^ (α * (1 - H) - 1) := by
      rw [Real.div_rpow (mul_nonneg (abs_nonneg t) hξ0.le) (Real.rpow_nonneg hξ0.le _),
        Real.mul_rpow (abs_nonneg t) hξ0.le, ← Real.rpow_mul hξ0.le, mul_div_assoc,
        ← Real.rpow_sub hξ0]
      congr 2
      have hα0 : α ≠ 0 := hα.1.ne'
      field_simp [hα0]
      ring
    rw [← hrpow_div]
    exact Real.rpow_le_rpow (div_nonneg (norm_nonneg _) (Real.rpow_nonneg hξ0.le _)) hdiv hα.1.le
  have hint_Ioi : IntegrableOn (fun ξ : ℝ ↦ ‖hfsmKernel α H t ξ‖ ^ α) (Ioi 1) volume := by
    have hr : -(α * H + 1) < -1 := by
      have h1 : 0 < α * H := mul_pos hα.1 hH.1
      linarith
    have hpow : IntegrableOn (fun ξ : ℝ ↦ (2 : ℝ) ^ α * ξ ^ (-(α * H + 1))) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt hr zero_lt_one).const_mul ((2 : ℝ) ^ α)
    refine hpow.mono' (hmeas_rpow.restrict) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ ↦ ?_
    have hξ0 : 0 < ξ := lt_trans zero_lt_one hξ
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)]
    simp only [hfsmKernel, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hξ0]
    rw [abs_of_pos (Real.rpow_pos_of_pos hξ0 _)]
    have hnum : ‖Complex.exp (Complex.I * t * ξ) - 1‖ ≤ 2 := by
      calc ‖Complex.exp (Complex.I * t * ξ) - 1‖
          ≤ ‖Complex.exp (Complex.I * t * ξ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by
            have hexp : ‖Complex.exp (Complex.I * ((t * ξ : ℝ) : ℂ))‖ = 1 :=
              Complex.norm_exp_I_mul_ofReal (t * ξ)
            simp [mul_assoc, ← Complex.ofReal_mul, hexp]
        _ = 2 := by norm_num
    have hdiv : ‖Complex.exp (Complex.I * t * ξ) - 1‖ / ξ ^ (H + 1 / α) ≤
        2 / ξ ^ (H + 1 / α) :=
      div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hξ0.le _)
    have hrpow_div : (2 / ξ ^ (H + 1 / α)) ^ α = (2 : ℝ) ^ α * ξ ^ (-(α * H + 1)) := by
      rw [Real.div_rpow (by norm_num) (Real.rpow_nonneg hξ0.le _), ← Real.rpow_mul hξ0.le,
        div_eq_mul_inv, ← Real.rpow_neg hξ0.le]
      congr 2
      have hα0 : α ≠ 0 := hα.1.ne'
      field_simp [hα0]
    rw [← hrpow_div]
    exact Real.rpow_le_rpow (div_nonneg (norm_nonneg _) (Real.rpow_nonneg hξ0.le _)) hdiv hα.1.le
  have hint_pos : IntegrableOn (fun ξ : ℝ ↦ ‖hfsmKernel α H t ξ‖ ^ α) (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one)]
    exact hint_Ioc.union hint_Ioi
  have hint_neg : IntegrableOn (fun ξ : ℝ ↦ ‖hfsmKernel α H t ξ‖ ^ α) (Iio 0) volume := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' (Ioi (0 : ℝ)) = Iio 0 := by ext x; simp
    have hcomp := (hmp.integrableOn_comp_preimage measurableEmbedding_neg (s := Ioi 0)).mpr hint_pos
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun ξ _ ↦ heven ξ) measurableSet_Iio
  have hunion : IntegrableOn (fun ξ : ℝ ↦ ‖hfsmKernel α H t ξ‖ ^ α) (Iio 0 ∪ Ioi 0) volume :=
    hint_neg.union hint_pos
  rw [← integrableOn_univ]
  refine hunion.congr_set_ae ?_
  have hcompl : (Iio (0 : ℝ) ∪ Ioi 0) = ({0}ᶜ : Set ℝ) := by
    ext x
    simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    exact lt_or_lt_iff_ne
  rw [hcompl]
  exact (ae_eq_univ.mpr (by simp)).symm

/-- Predicate stating that `X` is a continuous Harmonizable Fractional Stable Motion of indices
`(α, H)` driven by the complex rotationally invariant `α`-stable stochastic integral `I` on
`(Ω, P)`. -/
def IsHarmonizableFractionalStableMotion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α H : ℝ) (I : (ℝ → ℂ) → Ω → ℂ) (X : ℝ → Ω → ℝ) : Prop :=
  IsComplexIsotropicStableIntegral P α I ∧
  (∀ᵐ ω ∂P, Continuous (fun t : ℝ ↦ X t ω)) ∧
  (∀ t : ℝ, X t =ᵐ[P] fun ω ↦ (I (hfsmKernel α H t) ω).re)

theorem isHarmonizableFractionalStableMotion_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α H : ℝ) (I : (ℝ → ℂ) → Ω → ℂ) (X : ℝ → Ω → ℝ) :
    IsHarmonizableFractionalStableMotion P α H I X ↔
      IsComplexIsotropicStableIntegral P α I ∧
      (∀ᵐ ω ∂P, Continuous (fun t : ℝ ↦ X t ω)) ∧
      (∀ t : ℝ, X t =ᵐ[P] fun ω ↦ (I (hfsmKernel α H t) ω).re) :=
  Iff.rfl

/-- The uniform modulus supremum of a process `X` on `[u, v]` with gauge
`|s - t|^H (log(1 + |s - t|⁻¹))^(1/α + δ)`. -/
def hfsmUniformModulusSup {Ω : Type*} (X : ℝ → Ω → ℝ) (H α δ u v : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ p : {p : ℝ × ℝ // u ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ v},
    ENNReal.ofReal (|X p.1.1 ω - X p.1.2 ω| /
      (|p.1.1 - p.1.2| ^ H * (Real.log (1 + |p.1.1 - p.1.2|⁻¹)) ^ (1 / α + δ)))

theorem hfsmUniformModulusSup_def {Ω : Type*} (X : ℝ → Ω → ℝ) (H α δ u v : ℝ) (ω : Ω) :
    hfsmUniformModulusSup X H α δ u v ω =
      ⨆ p : {p : ℝ × ℝ // u ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ v},
        ENNReal.ofReal (|X p.1.1 ω - X p.1.2 ω| /
          (|p.1.1 - p.1.2| ^ H * (Real.log (1 + |p.1.1 - p.1.2|⁻¹)) ^ (1 / α + δ))) :=
  rfl

/-- The uniform modulus supremum is finite iff the scaled increment ratios are uniformly bounded
by some real constant `C`. -/
theorem hfsmUniformModulusSup_lt_top_iff {Ω : Type*} (X : ℝ → Ω → ℝ) (H α δ u v : ℝ) (ω : Ω) :
    hfsmUniformModulusSup X H α δ u v ω < ⊤ ↔
      ∃ C : ℝ, ∀ p : {p : ℝ × ℝ // u ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ v},
        |X p.1.1 ω - X p.1.2 ω| /
          (|p.1.1 - p.1.2| ^ H * (Real.log (1 + |p.1.1 - p.1.2|⁻¹)) ^ (1 / α + δ)) ≤ C := by
  let g : {p : ℝ × ℝ // u ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ v} → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (|X p.1.1 ω - X p.1.2 ω| /
      (|p.1.1 - p.1.2| ^ H * (Real.log (1 + |p.1.1 - p.1.2|⁻¹)) ^ (1 / α + δ)))
  change (⨆ p, g p) < ⊤ ↔ _
  constructor
  · intro hlt
    refine ⟨(⨆ p, g p).toReal, fun p ↦ ?_⟩
    exact ENNReal.ofReal_le_iff_le_toReal hlt.ne |>.mp (le_iSup g p)
  · rintro ⟨C, hC⟩
    have hle : (⨆ p, g p) ≤ ENNReal.ofReal C := iSup_le fun p ↦ ENNReal.ofReal_le_ofReal (hC p)
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

/-- The uniform modulus supremum is `⊤` iff the scaled increment ratios are unbounded. -/
theorem hfsmUniformModulusSup_eq_top_iff {Ω : Type*} (X : ℝ → Ω → ℝ) (H α δ u v : ℝ) (ω : Ω) :
    hfsmUniformModulusSup X H α δ u v ω = ⊤ ↔
      ∀ C : ℝ, ∃ p : {p : ℝ × ℝ // u ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ v},
        C < |X p.1.1 ω - X p.1.2 ω| /
          (|p.1.1 - p.1.2| ^ H * (Real.log (1 + |p.1.1 - p.1.2|⁻¹)) ^ (1 / α + δ)) := by
  rw [← top_le_iff, ← not_lt, hfsmUniformModulusSup_lt_top_iff]
  push Not
  rfl

end ProbabilityTheory
