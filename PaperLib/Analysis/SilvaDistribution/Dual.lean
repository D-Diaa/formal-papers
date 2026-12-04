module

public import PaperLib.Analysis.SilvaDistribution.TestSpace
public import PaperLib.Probability.LevyProcess.LevySupport.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Sebastião e Silva Dual Spaces `𝒦_β'`, Embeddings, and Exponential Growth Criteria

This module develops the dual spaces `PowerExpDistribution β F` (`𝒦_β'`) and
`ExpDistribution F` (`𝒦'`) of Sebastião e Silva's test spaces `PowerExpTest β ℝ` and
`ExpTest ℝ`, establishing their canonical embedding into classical distributions
`𝓓'((⊤ : Opens ℝ), F)`, full derivative invariance (`0 < β`), bridges with tempered
distributions, density of `𝒦'` in `𝓓'((⊤ : Opens ℝ), ℝ)`, exponential growth criteria for
locally integrable functions and càdlàg half-line paths, and strict separation witnesses
between `𝓢'`, `𝒦'`, and `𝒦_3'`.

## Main declarations

* `Distribution.PowerExpDistribution`, `Distribution.ExpDistribution`,
  `Distribution.PowerExpDistribution.toDistributionLM`,
  `Distribution.PowerExpDistribution.toDistributionLM_injective`.
* `Distribution.IsPowerExpDistribution`, `Distribution.IsExpDistribution`,
  `Distribution.isPowerExpDistribution_iff_mem_range`.
* `Distribution.PowerExpDistribution.derivCLM`,
  `Distribution.PowerExpDistribution.toDistributionLM_derivCLM`,
  `Distribution.IsPowerExpDistribution.lineDerivOp`,
  `Distribution.isPowerExpDistribution_lineDerivOp_iff`.
* `PaperLib.ProbabilityTheory.IsTemperedDistribution.isPowerExpDistribution`,
  `PaperLib.ProbabilityTheory.IsTemperedDistribution.isExpDistribution`,
  `Distribution.IsPowerExpDistribution.mono`,
  `Distribution.dense_setOf_isExpDistribution`.
* `Distribution.isPowerExpDistribution_of_locallyIntegrable_exp_bound`,
  `Distribution.isPowerExpDistribution_cadlagHalfLineDistribution_of_exp_bound`.
* `Distribution.PowerExpDistribution.delta`, `Distribution.PowerExpDistribution.instNontrivial`,
  `Distribution.isExpDistribution_exp_two_abs`,
  `Distribution.not_isTemperedDistribution_exp_two_abs`,
  `Distribution.isPowerExpDistribution_three_exp_sq`,
  `Distribution.not_isExpDistribution_exp_sq`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv NNReal SchwartzMap Topology Uniformity

namespace Distribution

/-! ### Dual spaces `PowerExpDistribution` and canonical embedding into `𝓓'` -/

section DualDef

variable (β : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Sebastião e Silva's dual space `𝒦_β'(ℝ, F)` of continuous `ℝ`-linear functionals/operators on
`PowerExpTest β ℝ`. -/
abbrev PowerExpDistribution := PowerExpTest β ℝ →L[ℝ] F

/-- Sebastião e Silva's space `𝒦'(ℝ, F)` (`β = 1`) of distributions of exponential type. -/
abbrev ExpDistribution := PowerExpDistribution 1 F

end DualDef

namespace PowerExpDistribution

section ToDistribution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Canonical `ℝ`-linear restriction map `PowerExpDistribution β F →ₗ[ℝ] 𝓓'((⊤ : Opens ℝ), F)`
for `0 ≤ β`, given by precomposing with `TestFunction.toPowerExpTestCLM β hβ`. -/
def toDistributionLM (β : ℝ) (hβ : 0 ≤ β) :
    PowerExpDistribution β F →ₗ[ℝ] 𝓓'((⊤ : Opens ℝ), F) where
  toFun U := ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) F _
    (U.comp (TestFunction.toPowerExpTestCLM β hβ))
  map_add' _ _ := by ext φ; rfl
  map_smul' _ _ := by ext φ; rfl

/-- Definitional unfolding of `PowerExpDistribution.toDistributionLM`. -/
theorem toDistributionLM_def (β : ℝ) (hβ : 0 ≤ β) (U : PowerExpDistribution β F)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    toDistributionLM β hβ U φ = U (TestFunction.toPowerExpTestCLM β hβ φ) := rfl

@[simp, grind =]
theorem toDistributionLM_apply (β : ℝ) (hβ : 0 ≤ β) (U : PowerExpDistribution β F)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    toDistributionLM β hβ U φ = U (TestFunction.toPowerExpTestCLM β hβ φ) := rfl

/-- For `0 < β`, `PowerExpDistribution.toDistributionLM` is injective by density of `𝓓(ℝ, ℝ)` in
`PowerExpTest β ℝ`. -/
theorem toDistributionLM_injective {β : ℝ} (hβ : 0 < β) :
    Function.Injective (toDistributionLM (F := F) β hβ.le) := fun U V hUV ↦
  ContinuousLinearMap.coeFn_injective
    ((TestFunction.denseRange_toPowerExpTestCLM hβ).equalizer U.continuous V.continuous
      (funext fun φ ↦ by
        simpa only [Function.comp_apply, toDistributionLM_apply] using DFunLike.congr_fun hUV φ))

variable (F) in
/-- Distributional differentiation `U ↦ -(U ∘ PowerExpTest.derivCLM)` on
`PowerExpDistribution β F`. -/
def derivCLM (β : ℝ) :
    PowerExpDistribution β F →L[ℝ] PowerExpDistribution β F :=
  -((PowerExpTest.derivCLM ℝ β ℝ).precomp F)

/-- Definitional unfolding of `PowerExpDistribution.derivCLM`. -/
theorem derivCLM_def (β : ℝ) (U : PowerExpDistribution β F) (φ : PowerExpTest β ℝ) :
    derivCLM F β U φ = -U (PowerExpTest.derivCLM ℝ β ℝ φ) := rfl

@[simp, grind =]
theorem derivCLM_apply (β : ℝ) (U : PowerExpDistribution β F) (φ : PowerExpTest β ℝ) :
    derivCLM F β U φ = -U (PowerExpTest.derivCLM ℝ β ℝ φ) := rfl

/-- `PowerExpDistribution.toDistributionLM` intertwines `derivCLM` with `∂_{(1 : ℝ)}`. -/
theorem toDistributionLM_derivCLM {β : ℝ} (hβ : 0 ≤ β) (U : PowerExpDistribution β F) :
    toDistributionLM β hβ (derivCLM F β U) = ∂_{(1 : ℝ)} (toDistributionLM β hβ U) := by
  ext φ
  rw [toDistributionLM_apply, derivCLM_apply, Distribution.lineDerivOp_apply_apply, map_neg,
    toDistributionLM_apply]
  have harg : PowerExpTest.derivCLM ℝ β ℝ (TestFunction.toPowerExpTestCLM β hβ φ) =
      TestFunction.toPowerExpTestCLM β hβ (∂_{(1 : ℝ)} φ) := PowerExpTest.ext fun x ↦ by
    rw [PowerExpTest.derivCLM_apply, TestFunction.toPowerExpTestCLM_apply,
      show ⇑(TestFunction.toPowerExpTestCLM β hβ φ) = (φ : ℝ → ℝ) from
        funext (TestFunction.toPowerExpTestCLM_apply β hβ φ),
      TestFunction.lineDerivOp_one_apply_eq_deriv]
  rw [harg]

end ToDistribution

end PowerExpDistribution

/-! ### Predicate `IsPowerExpDistribution` and algebraic/derivative closure -/

section Predicate

/-- A real distribution `T : 𝓓'((⊤ : Opens ℝ), ℝ)` belongs to `𝒦_β'` if it extends to a
continuous linear functional on `PowerExpTest β ℝ`. -/
def IsPowerExpDistribution (β : ℝ) (T : 𝓓'((⊤ : Opens ℝ), ℝ)) : Prop :=
  ∃ S : PowerExpDistribution β ℝ,
    ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (ψ : PowerExpTest β ℝ), (∀ x, ψ x = φ x) → S ψ = T φ

/-- Definitional unfolding of `Distribution.IsPowerExpDistribution`. -/
theorem isPowerExpDistribution_def (β : ℝ) (T : 𝓓'((⊤ : Opens ℝ), ℝ)) :
    IsPowerExpDistribution β T =
      (∃ S : PowerExpDistribution β ℝ,
        ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (ψ : PowerExpTest β ℝ), (∀ x, ψ x = φ x) → S ψ = T φ) :=
  rfl

/-- A real distribution `T : 𝓓'((⊤ : Opens ℝ), ℝ)` is of **exponential type** (`T ∈ 𝒦'`) if
`IsPowerExpDistribution 1 T` holds. -/
abbrev IsExpDistribution (T : 𝓓'((⊤ : Opens ℝ), ℝ)) : Prop := IsPowerExpDistribution 1 T

/-- Definitional unfolding of `Distribution.IsExpDistribution`. -/
theorem isExpDistribution_def (T : 𝓓'((⊤ : Opens ℝ), ℝ)) :
    IsExpDistribution T = IsPowerExpDistribution 1 T := rfl

/-- For `0 ≤ β`, `IsPowerExpDistribution β T` holds iff `T` lies in the range of
`PowerExpDistribution.toDistributionLM β hβ`. -/
theorem isPowerExpDistribution_iff_mem_range {β : ℝ} (hβ : 0 ≤ β)
    (T : 𝓓'((⊤ : Opens ℝ), ℝ)) :
    IsPowerExpDistribution β T ↔
      T ∈ Set.range (PowerExpDistribution.toDistributionLM (F := ℝ) β hβ) := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨S, by ext φ; exact hS φ _ (TestFunction.toPowerExpTestCLM_apply β hβ φ)⟩
  · rintro ⟨S, rfl⟩
    refine ⟨S, fun φ ψ hψ ↦ ?_⟩
    have heq : ψ = TestFunction.toPowerExpTestCLM β hβ φ := PowerExpTest.ext fun x ↦ by
      rw [hψ, TestFunction.toPowerExpTestCLM_apply]
    rw [heq, PowerExpDistribution.toDistributionLM_apply]

/-- The zero distribution belongs to `𝒦_β'`. -/
theorem isPowerExpDistribution_zero (β : ℝ) :
    IsPowerExpDistribution β (0 : 𝓓'((⊤ : Opens ℝ), ℝ)) := ⟨0, fun _ _ _ ↦ rfl⟩

/-- Sums of distributions in `𝒦_β'` remain in `𝒦_β'`. -/
theorem IsPowerExpDistribution.add {β : ℝ} {T₁ T₂ : 𝓓'((⊤ : Opens ℝ), ℝ)}
    (h₁ : IsPowerExpDistribution β T₁) (h₂ : IsPowerExpDistribution β T₂) :
    IsPowerExpDistribution β (T₁ + T₂) := by
  obtain ⟨S₁, hS₁⟩ := h₁; obtain ⟨S₂, hS₂⟩ := h₂
  exact ⟨S₁ + S₂, fun φ ψ hψ ↦ by simp [hS₁ φ ψ hψ, hS₂ φ ψ hψ]⟩

/-- Scalar multiples of distributions in `𝒦_β'` remain in `𝒦_β'`. -/
theorem IsPowerExpDistribution.smul {β : ℝ} {T : 𝓓'((⊤ : Opens ℝ), ℝ)}
    (h : IsPowerExpDistribution β T) (c : ℝ) : IsPowerExpDistribution β (c • T) := by
  obtain ⟨S, hS⟩ := h; exact ⟨c • S, fun φ ψ hψ ↦ by simp [hS φ ψ hψ]⟩

/-- Negations of distributions in `𝒦_β'` remain in `𝒦_β'`. -/
theorem IsPowerExpDistribution.neg {β : ℝ} {T : 𝓓'((⊤ : Opens ℝ), ℝ)}
    (h : IsPowerExpDistribution β T) : IsPowerExpDistribution β (-T) := by
  simpa using h.smul (-1 : ℝ)

/-- Differences of distributions in `𝒦_β'` remain in `𝒦_β'`. -/
theorem IsPowerExpDistribution.sub {β : ℝ} {T₁ T₂ : 𝓓'((⊤ : Opens ℝ), ℝ)}
    (h₁ : IsPowerExpDistribution β T₁) (h₂ : IsPowerExpDistribution β T₂) :
    IsPowerExpDistribution β (T₁ - T₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Distributional differentiation preserves `IsPowerExpDistribution β`. -/
theorem IsPowerExpDistribution.lineDerivOp {β : ℝ} {T : 𝓓'((⊤ : Opens ℝ), ℝ)}
    (hT : IsPowerExpDistribution β T) : IsPowerExpDistribution β (∂_{(1 : ℝ)} T) := by
  obtain ⟨S, hS⟩ := hT
  refine ⟨PowerExpDistribution.derivCLM ℝ β S, fun φ ψ hψ ↦ ?_⟩
  rw [PowerExpDistribution.derivCLM_apply, Distribution.lineDerivOp_apply_apply, map_neg]
  congr 1
  refine hS (∂_{(1 : ℝ)} φ) (PowerExpTest.derivCLM ℝ β ℝ ψ) fun x ↦ ?_
  rw [PowerExpTest.derivCLM_apply, TestFunction.lineDerivOp_one_apply_eq_deriv, funext hψ]

end Predicate

/-! ### Derivative invariance of `IsPowerExpDistribution` (`0 < β`) -/

section DerivInvariance

private lemma integrable_exp_neg_rpow {β : ℝ} (hβ : 0 < β) :
    Integrable (fun t : ℝ ↦ Real.exp (-|t| ^ β)) volume := by
  let C₀ : ℝ := 1 + (Nat.factorial ⌈(2 : ℝ) / β⌉₊ : ℝ)
  refine (integrable_inv_one_add_sq.const_mul C₀).mono'
    (Real.continuous_exp.comp (continuous_abs.rpow_const
      (fun _ ↦ Or.inr hβ.le)).neg).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, le_mul_inv_iff₀ (by positivity), mul_comm,
    add_mul, one_mul]
  have h0 : Real.exp (-|t| ^ β) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg t) β))
  have h2 : t ^ 2 * Real.exp (-|t| ^ β) ≤ (Nat.factorial ⌈(2 : ℝ) / β⌉₊ : ℝ) := by
    rw [← sq_abs t]; exact PowerExpTest.rpow_mul_exp_neg_rpow_le hβ 2 (abs_nonneg t)
  exact add_le_add h0 h2

private lemma powerExpTest_integrable {β : ℝ} (hβ : 0 < β) (ψ : PowerExpTest β ℝ) :
    Integrable (ψ : ℝ → ℝ) volume := by
  refine ((integrable_exp_neg_rpow hβ).const_mul (PowerExpTest.seminorm ℝ β 1 ψ)).mono'
    ψ.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hle := PowerExpTest.exp_mul_norm_iteratedDeriv_le_seminorm ℝ 1 ψ (Nat.zero_le 1) x
  rw [Nat.cast_one, one_mul, iteratedDeriv_zero, Real.norm_eq_abs] at hle
  rw [Real.norm_eq_abs]
  calc |ψ x| = Real.exp (-|x| ^ β) * (Real.exp (|x| ^ β) * |ψ x|) := by
        rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
    _ ≤ PowerExpTest.seminorm ℝ β 1 ψ * Real.exp (-|x| ^ β) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

private lemma abs_integral_powerExpTest_le {β : ℝ} (hβ : 0 < β) (ψ : PowerExpTest β ℝ) :
    |∫ x : ℝ, ψ x| ≤ (∫ t : ℝ, Real.exp (-|t| ^ β)) * PowerExpTest.seminorm ℝ β 1 ψ := by
  calc |∫ x : ℝ, ψ x| ≤ ∫ x : ℝ, |ψ x| := abs_integral_le_integral_abs
    _ ≤ ∫ x : ℝ, PowerExpTest.seminorm ℝ β 1 ψ * Real.exp (-|x| ^ β) := by
        refine integral_mono (powerExpTest_integrable hβ ψ).abs
          ((integrable_exp_neg_rpow hβ).const_mul _) fun x ↦ ?_
        have hle := PowerExpTest.exp_mul_norm_iteratedDeriv_le_seminorm ℝ 1 ψ (Nat.zero_le 1) x
        rw [Nat.cast_one, one_mul, iteratedDeriv_zero, Real.norm_eq_abs] at hle
        calc |ψ x| = (Real.exp (|x| ^ β) * |ψ x|) * Real.exp (-|x| ^ β) := by
              rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
          _ ≤ PowerExpTest.seminorm ℝ β 1 ψ * Real.exp (-|x| ^ β) :=
              mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = (∫ t : ℝ, Real.exp (-|t| ^ β)) * PowerExpTest.seminorm ℝ β 1 ψ := by
        rw [integral_const_mul, mul_comm]

private def powerExpTestIntegralCLM {β : ℝ} (hβ : 0 < β) : PowerExpTest β ℝ →L[ℝ] ℝ :=
  let L : PowerExpTest β ℝ →ₗ[ℝ] ℝ :=
    { toFun ψ := ∫ x : ℝ, ψ x
      map_add' ψ₁ ψ₂ :=
        integral_add (powerExpTest_integrable hβ ψ₁) (powerExpTest_integrable hβ ψ₂)
      map_smul' c ψ := by simp [integral_const_mul] }
  let I₀ : ℝ≥0 := ⟨∫ t : ℝ, Real.exp (-|t| ^ β), integral_nonneg fun _ ↦ (Real.exp_pos _).le⟩
  { toLinearMap := L
    cont := WithSeminorms.continuous_normedSpace_rng ℝ (PowerExpTest.withSeminorms (𝕜 := ℝ)) L
      ⟨({1} : Finset ℕ), I₀, fun ψ ↦ by
        change |L ψ| ≤ (I₀ : ℝ) * (({1} : Finset ℕ).sup (powerExpTestSeminormFamily ℝ β ℝ)) ψ
        rw [Finset.sup_singleton, powerExpTestSeminormFamily_apply]
        exact abs_integral_powerExpTest_le hβ ψ⟩ }

private lemma setIntegral_exp_mul_abs_le {β : ℝ} (hβ : 0 < β) (g : PowerExpTest β ℝ)
    (p : ℕ) (x : ℝ) {s : Set ℝ} (hs : MeasurableSet s) (hxt : ∀ t ∈ s, |x| ≤ |t|) :
    Real.exp ((p : ℝ) * |x| ^ β) * |∫ t in s, g t| ≤
      (∫ t : ℝ, Real.exp (-|t| ^ β)) * PowerExpTest.seminorm ℝ β (p + 1) g := by
  have hint_rhs : Integrable (fun t : ℝ ↦
      PowerExpTest.seminorm ℝ β (p + 1) g * Real.exp (-|t| ^ β)) volume :=
    (integrable_exp_neg_rpow hβ).const_mul _
  calc Real.exp ((p : ℝ) * |x| ^ β) * |∫ t in s, g t|
      ≤ Real.exp ((p : ℝ) * |x| ^ β) * ∫ t in s, |g t| :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Real.exp_pos _).le
    _ = ∫ t in s, Real.exp ((p : ℝ) * |x| ^ β) * |g t| := (integral_const_mul _ _).symm
    _ ≤ ∫ t in s, PowerExpTest.seminorm ℝ β (p + 1) g * Real.exp (-|t| ^ β) := by
        refine setIntegral_mono_on ((powerExpTest_integrable hβ g).abs.const_mul _).integrableOn
          hint_rhs.integrableOn hs fun t ht ↦ ?_
        have hexp1 : Real.exp ((p : ℝ) * |x| ^ β) ≤ Real.exp ((p : ℝ) * |t| ^ β) :=
          Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg x) (hxt t ht) hβ.le)
              (Nat.cast_nonneg p))
        have hexp2 : Real.exp ((p : ℝ) * |t| ^ β) =
            Real.exp (-|t| ^ β) * Real.exp (((p + 1 : ℕ) : ℝ) * |t| ^ β) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have hg_le := PowerExpTest.exp_mul_norm_iteratedDeriv_le_seminorm ℝ (p + 1) g
          (Nat.zero_le _) t
        rw [iteratedDeriv_zero, Real.norm_eq_abs] at hg_le
        calc Real.exp ((p : ℝ) * |x| ^ β) * |g t|
            ≤ Real.exp ((p : ℝ) * |t| ^ β) * |g t| :=
              mul_le_mul_of_nonneg_right hexp1 (abs_nonneg _)
          _ = Real.exp (-|t| ^ β) * (Real.exp (((p + 1 : ℕ) : ℝ) * |t| ^ β) * |g t|) := by
              rw [hexp2]; ring
          _ ≤ PowerExpTest.seminorm ℝ β (p + 1) g * Real.exp (-|t| ^ β) := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right hg_le (Real.exp_pos _).le
    _ ≤ ∫ t : ℝ, PowerExpTest.seminorm ℝ β (p + 1) g * Real.exp (-|t| ^ β) :=
        setIntegral_le_integral hint_rhs (ae_of_all _ fun _ ↦
          mul_nonneg (apply_nonneg _ _) (Real.exp_pos _).le)
    _ = (∫ t : ℝ, Real.exp (-|t| ^ β)) * PowerExpTest.seminorm ℝ β (p + 1) g := by
        rw [integral_const_mul, mul_comm]

private lemma powerExpTestZeroMeanPrimitive_aux {β : ℝ} (hβ : 0 < β) (g : PowerExpTest β ℝ)
    (hg0 : ∫ t : ℝ, g t = 0) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ ∫ t in Iic x, g t) ∧
      (∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ ∫ t in Iic y, g t) (g x) x) ∧
      (∀ p q : ℕ, q ≤ p → ∀ x : ℝ,
        Real.exp ((p : ℝ) * |x| ^ β) *
            ‖iteratedDeriv q (fun y : ℝ ↦ ∫ t in Iic y, g t) x‖ ≤
          max 1 (∫ t : ℝ, Real.exp (-|t| ^ β)) * PowerExpTest.seminorm ℝ β (p + 1) g) := by
  have hgint : Integrable (g : ℝ → ℝ) volume := powerExpTest_integrable hβ g
  let P : ℝ → ℝ := fun x ↦ ∫ t in Iic x, g t
  have hP_eq (x : ℝ) : P x = (∫ t in Iic (0 : ℝ), g t) + ∫ t in (0 : ℝ)..x, g t := by
    have hsub := intervalIntegral.integral_Iic_sub_Iic (f := (g : ℝ → ℝ))
      hgint.integrableOn hgint.integrableOn (a := 0) (b := x)
    linarith
  have hP_deriv (x : ℝ) : HasDerivAt P (g x) x :=
    ((intervalIntegral.integral_hasDerivAt_right (g.continuous.intervalIntegrable (0 : ℝ) x)
      (g.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) g.continuous.continuousAt).const_add
        _).congr_of_eventuallyEq (Eventually.of_forall hP_eq)
  have hderivP : deriv P = (g : ℝ → ℝ) := funext fun x ↦ (hP_deriv x).deriv
  have hPsmooth : ContDiff ℝ ∞ P := contDiff_infty_iff_deriv.mpr
    ⟨fun x ↦ (hP_deriv x).differentiableAt, by rw [hderivP]; exact g.smooth ⊤⟩
  refine ⟨hPsmooth, hP_deriv, fun p q hq x ↦ ?_⟩
  cases q with
  | zero =>
    rw [iteratedDeriv_zero, Real.norm_eq_abs]
    have hI : ∫ t : ℝ, Real.exp (-|t| ^ β) ≤ max (1 : ℝ) (∫ t : ℝ, Real.exp (-|t| ^ β)) :=
      le_max_right _ _
    rcases le_or_gt x 0 with hx | hx
    · exact (setIntegral_exp_mul_abs_le hβ g p x measurableSet_Iic fun t ht ↦ by
        rw [abs_of_nonpos hx, abs_of_nonpos ((mem_Iic.mp ht).trans hx)]
        linarith [mem_Iic.mp ht]).trans (mul_le_mul_of_nonneg_right hI (apply_nonneg _ _))
    · have hP_Ioi : (∫ t in Iic x, g t) = -∫ t in Ioi x, g t := by
        have hadd := intervalIntegral.integral_Iic_add_Ioi (f := (g : ℝ → ℝ))
          hgint.integrableOn hgint.integrableOn (b := x)
        linarith
      rw [hP_Ioi, abs_neg]
      exact (setIntegral_exp_mul_abs_le hβ g p x measurableSet_Ioi fun t ht ↦ by
        rw [abs_of_pos hx, abs_of_pos (hx.trans (mem_Ioi.mp ht))]; exact (mem_Ioi.mp ht).le).trans
          (mul_le_mul_of_nonneg_right hI (apply_nonneg _ _))
  | succ k =>
    change Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv (k + 1) P x‖ ≤ _
    rw [iteratedDeriv_succ', hderivP]
    have hexp : Real.exp ((p : ℝ) * |x| ^ β) ≤ Real.exp (((p + 1 : ℕ) : ℝ) * |x| ^ β) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ p))
        (Real.rpow_nonneg (abs_nonneg x) β))
    calc Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv k g x‖
        ≤ Real.exp (((p + 1 : ℕ) : ℝ) * |x| ^ β) * ‖iteratedDeriv k g x‖ :=
          mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ ≤ PowerExpTest.seminorm ℝ β (p + 1) g :=
          PowerExpTest.exp_mul_norm_iteratedDeriv_le_seminorm ℝ (p + 1) g (by omega) x
      _ ≤ max 1 (∫ t : ℝ, Real.exp (-|t| ^ β)) * PowerExpTest.seminorm ℝ β (p + 1) g :=
          le_mul_of_one_le_left (apply_nonneg _ _) (le_max_left _ _)

private def powerExpTestPrimitiveCLM {β : ℝ} (hβ : 0 < β) (χ₀ : 𝓓((⊤ : Opens ℝ), ℝ))
    (hχ₀ : ∫ t : ℝ, χ₀ t = 1) : PowerExpTest β ℝ →L[ℝ] PowerExpTest β ℝ :=
  let gFun : PowerExpTest β ℝ →L[ℝ] PowerExpTest β ℝ :=
    ContinuousLinearMap.id ℝ (PowerExpTest β ℝ) -
      (powerExpTestIntegralCLM hβ).smulRight (TestFunction.toPowerExpTestCLM β hβ.le χ₀)
  let hg0 (ψ : PowerExpTest β ℝ) : ∫ t : ℝ, gFun ψ t = 0 := by
    have h1 : (gFun ψ : ℝ → ℝ) = fun t ↦ ψ t - (∫ s : ℝ, ψ s) * χ₀ t := rfl
    rw [h1, integral_sub (powerExpTest_integrable hβ ψ)
      ((χ₀.continuous.integrable_of_hasCompactSupport χ₀.hasCompactSupport).const_mul _),
      integral_const_mul, hχ₀, mul_one, sub_self]
  let C₁ : ℝ := max 1 (∫ t : ℝ, Real.exp (-|t| ^ β))
  let I₀ : ℝ := ∫ t : ℝ, Real.exp (-|t| ^ β)
  let L : PowerExpTest β ℝ →ₗ[ℝ] PowerExpTest β ℝ :=
    { toFun ψ :=
        { toFun x := ∫ t in Iic x, gFun ψ t
          smooth' := (powerExpTestZeroMeanPrimitive_aux hβ (gFun ψ) (hg0 ψ)).1
          decay' p q hq := ⟨C₁ * PowerExpTest.seminorm ℝ β (p + 1) (gFun ψ),
            (powerExpTestZeroMeanPrimitive_aux hβ (gFun ψ) (hg0 ψ)).2.2 p q hq⟩ }
      map_add' ψ₁ ψ₂ := PowerExpTest.ext fun x ↦ by
        have hadd : (gFun (ψ₁ + ψ₂) : ℝ → ℝ) = (gFun ψ₁ : ℝ → ℝ) + (gFun ψ₂ : ℝ → ℝ) := by
          ext t; simp [gFun]; ring
        change ∫ t in Iic x, gFun (ψ₁ + ψ₂) t = (∫ t in Iic x, gFun ψ₁ t) + ∫ t in Iic x, gFun ψ₂ t
        rw [hadd]; exact integral_add (powerExpTest_integrable hβ _).integrableOn
          (powerExpTest_integrable hβ _).integrableOn
      map_smul' c ψ := PowerExpTest.ext fun x ↦ by
        have hsm : (gFun (c • ψ) : ℝ → ℝ) = c • (gFun ψ : ℝ → ℝ) := by
          ext t; simp [gFun]
        change ∫ t in Iic x, gFun (c • ψ) t = c * ∫ t in Iic x, gFun ψ t
        rw [hsm]; exact integral_smul c _ }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded (PowerExpTest.withSeminorms (𝕜 := ℝ))
      (PowerExpTest.withSeminorms (𝕜 := ℝ)) L (.of_real fun p ↦ by
        let χp : ℝ := PowerExpTest.seminorm ℝ β (p + 1) (TestFunction.toPowerExpTestCLM β hβ.le χ₀)
        let s : Finset ℕ := {1, p + 1}
        have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
        have hC₁ : 0 ≤ C₁ := le_trans zero_le_one (le_max_left _ _)
        have hχp : 0 ≤ χp := apply_nonneg _ _
        refine ⟨s, C₁ * (1 + I₀ * χp), fun ψ ↦ ?_⟩
        rw [powerExpTestSeminormFamily_apply]
        have hg_le : PowerExpTest.seminorm ℝ β (p + 1) (gFun ψ) ≤
            (1 + I₀ * χp) * (s.sup (powerExpTestSeminormFamily ℝ β ℝ)) ψ := by
          have h1 : PowerExpTest.seminorm ℝ β 1 ψ ≤ (s.sup (powerExpTestSeminormFamily ℝ β ℝ)) ψ :=
            Seminorm.le_def.mp (Finset.le_sup (by simp [s])) ψ
          have hp1 : PowerExpTest.seminorm ℝ β (p + 1) ψ ≤
              (s.sup (powerExpTestSeminormFamily ℝ β ℝ)) ψ :=
            Seminorm.le_def.mp (Finset.le_sup (by simp [s])) ψ
          calc PowerExpTest.seminorm ℝ β (p + 1) (gFun ψ)
              ≤ PowerExpTest.seminorm ℝ β (p + 1) ψ +
                  PowerExpTest.seminorm ℝ β (p + 1)
                    ((∫ s : ℝ, ψ s) • TestFunction.toPowerExpTestCLM β hβ.le χ₀) :=
                  map_sub_le_add (PowerExpTest.seminorm ℝ β (p + 1)) _ _
            _ = PowerExpTest.seminorm ℝ β (p + 1) ψ + |∫ s : ℝ, ψ s| * χp := by
                  rw [map_smul_eq_mul, Real.norm_eq_abs]
            _ ≤ (s.sup (powerExpTestSeminormFamily ℝ β ℝ)) ψ +
                  (I₀ * PowerExpTest.seminorm ℝ β 1 ψ) * χp :=
                  add_le_add hp1
                    (mul_le_mul_of_nonneg_right (abs_integral_powerExpTest_le hβ ψ) hχp)
            _ ≤ (s.sup (powerExpTestSeminormFamily ℝ β ℝ)) ψ +
                  (I₀ * (s.sup (powerExpTestSeminormFamily ℝ β ℝ)) ψ) * χp :=
                  add_le_add le_rfl (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left h1 hI₀) hχp)
            _ = (1 + I₀ * χp) * (s.sup (powerExpTestSeminormFamily ℝ β ℝ)) ψ := by ring
        have hKp_nonneg : 0 ≤ (C₁ * (1 + I₀ * χp)) *
            (s.sup (powerExpTestSeminormFamily ℝ β ℝ)) ψ :=
          mul_nonneg (mul_nonneg hC₁ (add_nonneg zero_le_one (mul_nonneg hI₀ hχp)))
            (apply_nonneg _ _)
        refine PowerExpTest.seminorm_le_bound ℝ p (L ψ) hKp_nonneg fun q hq x ↦ ?_
        calc Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q (L ψ) x‖
            ≤ C₁ * PowerExpTest.seminorm ℝ β (p + 1) (gFun ψ) :=
              (powerExpTestZeroMeanPrimitive_aux hβ (gFun ψ) (hg0 ψ)).2.2 p q hq x
          _ ≤ (C₁ * (1 + I₀ * χp)) * (s.sup (powerExpTestSeminormFamily ℝ β ℝ)) ψ := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hg_le hC₁) }

/-- **Derivative invariance of `IsPowerExpDistribution` (`0 < β`)**: a real distribution `T` on
`ℝ` belongs to `𝒦_β'` if and only if its distributional derivative `∂_{(1 : ℝ)} T` belongs to
`𝒦_β'`. -/
theorem isPowerExpDistribution_lineDerivOp_iff {β : ℝ} (hβ : 0 < β)
    (T : 𝓓'((⊤ : Opens ℝ), ℝ)) :
    IsPowerExpDistribution β (∂_{(1 : ℝ)} T) ↔ IsPowerExpDistribution β T := by
  refine ⟨fun hderiv ↦ ?_, IsPowerExpDistribution.lineDerivOp⟩
  obtain ⟨S, hS⟩ := hderiv
  let ρ₀ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let χ₀ : 𝓓((⊤ : Opens ℝ), ℝ) :=
    ⟨ρ₀.normed volume, ρ₀.contDiff_normed, ρ₀.hasCompactSupport_normed, fun _ _ ↦ trivial⟩
  have hχ₀ : ∫ t : ℝ, χ₀ t = 1 := ρ₀.integral_normed
  let P := powerExpTestPrimitiveCLM hβ χ₀ hχ₀
  refine ⟨-(S.comp P) + (T χ₀) • (powerExpTestIntegralCLM hβ), fun φ ψ hψ ↦ ?_⟩
  let gφ : 𝓓((⊤ : Opens ℝ), ℝ) := φ - (∫ t : ℝ, φ t) • χ₀
  have hgφ_int : ∫ t : ℝ, gφ t = 0 := by
    have h1 : (gφ : ℝ → ℝ) = fun t ↦ φ t - (∫ s : ℝ, φ s) * χ₀ t := rfl
    rw [h1, integral_sub (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
      ((χ₀.continuous.integrable_of_hasCompactSupport χ₀.hasCompactSupport).const_mul _),
      integral_const_mul, hχ₀, mul_one, sub_self]
  obtain ⟨R, hR⟩ := gφ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R₀ : ℝ := max R 0 + 1
  have hgφ_supp : ∀ x : ℝ, R₀ ≤ |x| → gφ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hxb := hR hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hxb; linarith [le_max_left R 0]
  have hPψ_eq (x : ℝ) : P ψ x = ∫ t in Iic x, gφ t := by
    have hInt : (∫ s : ℝ, ψ s) = ∫ s : ℝ, φ s := integral_congr_ae (ae_of_all _ hψ)
    change ∫ t in Iic x, (ψ t - (∫ s : ℝ, ψ s) * χ₀ t) = ∫ t in Iic x, gφ t
    exact setIntegral_congr_fun measurableSet_Iic fun t _ ↦ by simp [gφ, hψ t, hInt]
  have hPψ_supp : HasCompactSupport (P ψ : ℝ → ℝ) := by
    refine HasCompactSupport.intro (K := Icc (-R₀) R₀) isCompact_Icc fun x hx ↦ ?_
    rw [hPψ_eq x]
    have hgφ_int_on : Integrable (gφ : ℝ → ℝ) volume :=
      gφ.continuous.integrable_of_hasCompactSupport gφ.hasCompactSupport
    rw [mem_Icc, not_and_or] at hx
    rcases hx with hlt | hgt
    · refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hgφ_supp t ?_
      have ht_le : t < -R₀ := (mem_Iic.mp ht).trans_lt (not_le.mp hlt)
      rw [abs_of_neg (by linarith [show 0 < R₀ by positivity])]; linarith
    · have hadd := intervalIntegral.integral_Iic_add_Ioi (f := (gφ : ℝ → ℝ))
        hgφ_int_on.integrableOn hgφ_int_on.integrableOn (b := x)
      have hIoi : ∫ t in Ioi x, gφ t = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hgφ_supp t ?_
        have htx : R₀ < t := (not_le.mp hgt).trans (mem_Ioi.mp ht)
        rw [abs_of_pos (by linarith [show 0 < R₀ by positivity])]; linarith
      linarith
  let Φ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨P ψ, (P ψ).smooth ⊤, hPψ_supp, fun _ _ ↦ trivial⟩
  have hΦ_deriv : ∂_{(1 : ℝ)} Φ = gφ := by
    ext x; rw [TestFunction.lineDerivOp_one_apply_eq_deriv]
    change deriv (P ψ : ℝ → ℝ) x = gφ x
    rw [show (P ψ : ℝ → ℝ) = fun y ↦ ∫ t in Iic y, gφ t from funext hPψ_eq]
    exact ((powerExpTestZeroMeanPrimitive_aux hβ
      (TestFunction.toPowerExpTestCLM β hβ.le gφ) hgφ_int).2.1 x).deriv
  have hS_eq : S (P ψ) = (∂_{(1 : ℝ)} T) Φ := hS Φ (P ψ) (fun _ ↦ rfl)
  have hT_eq : (∂_{(1 : ℝ)} T) Φ = -T φ + (∫ t : ℝ, φ t) * T χ₀ := by
    rw [Distribution.lineDerivOp_apply_apply, map_neg, hΦ_deriv]; simp [gφ, map_sub, map_smul]; ring
  have hInt_eq : powerExpTestIntegralCLM hβ ψ = ∫ t : ℝ, φ t :=
    integral_congr_ae (ae_of_all _ hψ)
  change -S (P ψ) + (T χ₀) * powerExpTestIntegralCLM hβ ψ = T φ
  rw [hS_eq, hT_eq, hInt_eq]; ring

end DerivInvariance

/-! ### Bridges with `TemperedDistribution`, parameter monotonicity, and density in `𝒟'` -/

end Distribution

namespace PaperLib.ProbabilityTheory

/-- Every tempered distribution on `ℝ` belongs to `𝒦_β'` for every `0 < β`. -/
theorem IsTemperedDistribution.isPowerExpDistribution {β : ℝ} (hβ : 0 < β)
    {T : 𝓓'((⊤ : Opens ℝ), ℝ)} (hT : IsTemperedDistribution T) :
    Distribution.IsPowerExpDistribution β T := by
  obtain ⟨S, hS⟩ := (isTemperedDistribution_iff_exists_schwartz_clm T).mp hT
  refine ⟨S.comp (Distribution.PowerExpTest.toSchwartzCLM hβ), fun φ ψ hψ ↦ ?_⟩
  have harg : Distribution.PowerExpTest.toSchwartzCLM hβ ψ =
      TestFunction.toSchwartzMapCLMOneDimDistribution φ := by
    ext x
    rw [Distribution.PowerExpTest.toSchwartzCLM_apply,
      TestFunction.toSchwartzMapCLM_apply_one_dim_distribution, hψ]
  rw [ContinuousLinearMap.comp_apply, harg, hS φ]

/-- Every tempered distribution on `ℝ` is a distribution of exponential type (`𝒦'`). -/
theorem IsTemperedDistribution.isExpDistribution
    {T : 𝓓'((⊤ : Opens ℝ), ℝ)} (hT : IsTemperedDistribution T) :
    Distribution.IsExpDistribution T :=
  hT.isPowerExpDistribution zero_lt_one

end PaperLib.ProbabilityTheory

namespace Distribution

section Bridges

/-- Monotonicity of `IsPowerExpDistribution` in `β`: for `0 < β₁ ≤ β₂`, `𝒦_{β₁}' ⊆ 𝒦_{β₂}'`. -/
theorem IsPowerExpDistribution.mono {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    {T : 𝓓'((⊤ : Opens ℝ), ℝ)} (hT : IsPowerExpDistribution β₁ T) :
    IsPowerExpDistribution β₂ T := by
  obtain ⟨S, hS⟩ := hT
  exact ⟨S.comp (PowerExpTest.ofLeCLM hβ₁ hβ), fun φ ψ hψ ↦
    hS φ (PowerExpTest.ofLeCLM hβ₁ hβ ψ) fun x ↦ by rw [PowerExpTest.ofLeCLM_apply, hψ]⟩

/-- Cutting off any distribution `T ∈ 𝓓'((⊤ : Opens ℝ), ℝ)` by `χ ∈ 𝓓((⊤ : Opens ℝ), ℝ)` yields a
distribution in `𝒦_β'` for all `0 < β`. -/
theorem isPowerExpDistribution_cutoff {β : ℝ} (hβ : 0 < β) (χ : 𝓓((⊤ : Opens ℝ), ℝ))
    (T : 𝓓'((⊤ : Opens ℝ), ℝ)) :
    IsPowerExpDistribution β (Distribution.smulLeftCLM χ.contDiff T) := by
  have htemp : PaperLib.ProbabilityTheory.IsTemperedDistribution
      (Distribution.smulLeftCLM χ.contDiff T) := by
    rw [PaperLib.ProbabilityTheory.isTemperedDistribution_iff]
    refine ⟨Distribution.cutoffToTempered χ (Distribution.mapCLM Complex.ofRealCLM T), ?_⟩
    rw [Distribution.toDistributionLM_cutoffToTempered]
    ext φ; simp [Distribution.smulLeftCLM_apply, Distribution.mapCLM_apply]
  exact htemp.isPowerExpDistribution hβ

private lemma exists_tsupport_subset_closedBall_of_isCompact
    {K : Set 𝓓((⊤ : Opens ℝ), ℝ)} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ φ ∈ K, tsupport (φ : ℝ → ℝ) ⊆ Metric.closedBall (0 : ℝ) R := by
  by_contra hnot; push Not at hnot
  have hex : ∀ R : ℝ, 0 ≤ R → ∃ φ ∈ K, ∃ x : ℝ, R < |x| ∧ φ x ≠ 0 := fun R hR ↦ by
    obtain ⟨φ, hφK, hsub⟩ := hnot R hR
    have hns : ¬ (Function.support (φ : ℝ → ℝ) ⊆ Metric.closedBall (0 : ℝ) R) := fun hs ↦
      hsub (closure_minimal hs Metric.isClosed_closedBall)
    obtain ⟨x, hxsup, hxnot⟩ := Set.not_subset.mp hns
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hxnot
    exact ⟨φ, hφK, x, hxnot, hxsup⟩
  let step : {p : 𝓓((⊤ : Opens ℝ), ℝ) × ℝ // p.1 ∈ K ∧ p.1 p.2 ≠ 0} → ℝ →
      {p : 𝓓((⊤ : Opens ℝ), ℝ) × ℝ // p.1 ∈ K ∧ p.1 p.2 ≠ 0} := fun _ R ↦
    let hR := hex (max R 0) (le_max_right _ _)
    ⟨(Classical.choose hR, Classical.choose (Classical.choose_spec hR).2),
      (Classical.choose_spec hR).1,
      (Classical.choose_spec (Classical.choose_spec hR).2).2⟩
  have hstep_gt (u : {p : 𝓓((⊤ : Opens ℝ), ℝ) × ℝ // p.1 ∈ K ∧ p.1 p.2 ≠ 0}) (R : ℝ) :
      R < |(step u R).1.2| := (le_max_left R 0).trans_lt
    (Classical.choose_spec (Classical.choose_spec (hex (max R 0) (le_max_right _ _))).2).1
  let rad (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ :=
    max (Classical.choose (φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ))) 0
  have hrad (φ : 𝓓((⊤ : Opens ℝ), ℝ)) {x : ℝ} (hx : rad φ < |x|) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have hxb := Classical.choose_spec
        (φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)) hm
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hxb
      linarith [le_max_left (Classical.choose
        (φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ))) 0]
  obtain ⟨φ₀, hφ₀K, x₀, _, hφ₀x₀⟩ := hex 0 le_rfl
  let seq : ℕ → {p : 𝓓((⊤ : Opens ℝ), ℝ) × ℝ // p.1 ∈ K ∧ p.1 p.2 ≠ 0} :=
    Nat.rec ⟨(φ₀, x₀), hφ₀K, hφ₀x₀⟩ fun k u ↦ step u (max |(u.1.2)| (rad u.1.1) + 1)
  let φ_seq (k : ℕ) : 𝓓((⊤ : Opens ℝ), ℝ) := (seq k).1.1
  let x_seq (k : ℕ) : ℝ := (seq k).1.2
  have hx_mono : StrictMono (fun k : ℕ ↦ |x_seq k|) := strictMono_nat_of_lt_succ fun k ↦ by
    have hgt := hstep_gt (seq k) (max |x_seq k| (rad (φ_seq k)) + 1)
    have hle : |x_seq k| ≤ max |x_seq k| (rad (φ_seq k)) := le_max_left _ _
    linarith
  have hx_ge (k : ℕ) : (k : ℝ) ≤ |x_seq k| := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hgt := hstep_gt (seq k) (max |x_seq k| (rad (φ_seq k)) + 1)
      have hle : |x_seq k| ≤ max |x_seq k| (rad (φ_seq k)) := le_max_left _ _
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
      rw [hcast]; linarith
  have hvan_gt {j k : ℕ} (hjk : j < k) : φ_seq j (x_seq k) = 0 := by
    refine hrad (φ_seq j) ?_
    have h1 : rad (φ_seq j) < |x_seq (j + 1)| := by
      have hgt := hstep_gt (seq j) (max |x_seq j| (rad (φ_seq j)) + 1)
      have hle : rad (φ_seq j) ≤ max |x_seq j| (rad (φ_seq j)) := le_max_right _ _
      linarith
    exact h1.trans_le (hx_mono.monotone (Nat.succ_le_of_lt hjk))
  let cStage : ℕ → ℕ → ℝ := Nat.rec (fun _ ↦ 0) fun k prev i ↦
    if i = k then
      (((k : ℝ) + 1) - ∑ j ∈ Finset.range k, prev j * φ_seq k (x_seq j)) / φ_seq k (x_seq k)
    else prev i
  have hcStage_prefix {i m : ℕ} (hi : i < m) : cStage (m + 1) i = cStage m i :=
    ite_eq_right hi.ne
  let c (k : ℕ) : ℝ := cStage (k + 1) k
  have hcStage_get {i n : ℕ} (hi : i < n) : cStage n i = c i := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · rfl
      · rw [hcStage_prefix hlt, ih hlt]
  have hc_eq (k : ℕ) :
      c k = (((k : ℝ) + 1) - ∑ i ∈ Finset.range k, c i * φ_seq k (x_seq i)) /
        φ_seq k (x_seq k) := by
    change (if k = k then (((k : ℝ) + 1) - ∑ i ∈ Finset.range k, cStage k i * φ_seq k (x_seq i)) /
        φ_seq k (x_seq k) else cStage k k) = _
    rw [ite_eq_left rfl]
    congr 2
    exact Finset.sum_congr rfl fun i hi ↦
      congrArg (· * φ_seq k (x_seq i)) (hcStage_get (Finset.mem_range.mp hi))
  have hsum (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : Summable (fun n : ℕ ↦ c n * φ (x_seq n)) :=
    summable_of_ne_finset_zero (s := Finset.range (⌈rad φ⌉₊ + 1)) fun n hn ↦ by
      have hn_ge : ⌈rad φ⌉₊ + 1 ≤ n := by simpa [Finset.mem_range] using hn
      have hn_gt : rad φ < |x_seq n| := (Nat.le_ceil _).trans_lt
        ((by exact_mod_cast (by omega : ⌈rad φ⌉₊ < n) : (⌈rad φ⌉₊ : ℝ) < n).trans_le (hx_ge n))
      simp [hrad φ hn_gt]
  let L_fun : 𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] ℝ :=
    TestFunction.mkCLM ℝ (fun φ ↦ ∑' n : ℕ, c n * φ (x_seq n))
      (fun φ ψ ↦ by
        rw [← (hsum φ).tsum_add (hsum ψ)]
        exact tsum_congr fun n ↦ by change c n * (φ (x_seq n) + ψ (x_seq n)) = _; ring)
      (fun r φ ↦ by
        rw [smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun n ↦ by change c n * (r * φ (x_seq n)) = _; ring)
      (fun C hC ↦ by
        obtain ⟨R, hR⟩ := C.isCompact.isBounded.subset_closedBall (0 : ℝ)
        let N : ℕ := ⌈max R 0⌉₊ + 1
        let stageCLM (n : ℕ) : 𝓓_{C}(ℝ, ℝ) →L[ℝ] ℝ :=
          c n • ((BoundedContinuousFunction.evalCLM ℝ (x_seq n)).comp
            (ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ))
        have heq : (fun f : 𝓓_{C}(ℝ, ℝ) ↦
            ∑' n : ℕ, c n * (TestFunction.ofSupportedIn hC f) (x_seq n)) =
            ⇑(∑ n ∈ Finset.range N, stageCLM n) := funext fun f ↦ by
          rw [FunLike.coe_sum, Finset.sum_apply]
          refine (tsum_eq_sum fun n hn ↦ ?_).trans (Finset.sum_congr rfl fun n _ ↦ rfl)
          have hn_ge : N ≤ n := by simpa [Finset.mem_range] using hn
          have hn_gt : R < (n : ℝ) := (le_max_left R 0).trans_lt ((Nat.le_ceil _).trans_lt
            (by exact_mod_cast (by omega : ⌈max R 0⌉₊ < n)))
          have hxC : x_seq n ∉ (C : Set ℝ) := fun hxmem ↦ by
            have hxb := hR hxmem; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hxb
            linarith [hx_ge n]
          change c n * f (x_seq n) = 0; simp [f.zero_on_compl hxC]
        change Continuous (fun f : 𝓓_{C}(ℝ, ℝ) ↦
          ∑' n : ℕ, c n * (TestFunction.ofSupportedIn hC f) (x_seq n))
        rw [heq]
        exact (∑ n ∈ Finset.range N, stageCLM n).continuous)
  have hL_val (k : ℕ) : L_fun (φ_seq k) = (k : ℝ) + 1 := by
    change (∑' n : ℕ, c n * φ_seq k (x_seq n)) = (k : ℝ) + 1
    rw [tsum_eq_sum (s := Finset.range (k + 1)) fun n hn ↦ by
      have hgt : k < n := by simp only [Finset.mem_range, not_lt] at hn; omega
      simp [hvan_gt hgt]]
    rw [Finset.sum_range_succ, hc_eq k, div_mul_cancel₀ _ (seq k).2.2]
    ring
  obtain ⟨M, hM⟩ := (hK.image L_fun.continuous).bddAbove
  let N : ℕ := ⌈max M 0⌉₊ + 1
  have hleM : L_fun (φ_seq N) ≤ M := hM ⟨φ_seq N, (seq N).2.1, rfl⟩
  rw [hL_val N] at hleM
  have hN_gt : M < (N : ℝ) := (le_max_left M 0).trans_lt
    ((Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _))
  linarith

/-- **Density of `𝒦'` in `𝓓'`**: the subspace `{T : 𝓓'((⊤ : Opens ℝ), ℝ) | IsExpDistribution T}`
is dense in `𝓓'((⊤ : Opens ℝ), ℝ)` equipped with the compact-convergence topology. -/
theorem dense_setOf_isExpDistribution :
    Dense {T : 𝓓'((⊤ : Opens ℝ), ℝ) | IsExpDistribution T} := by
  intro T; rw [mem_closure_iff_nhds]; intro U hU
  have hU0 : (fun S : 𝓓'((⊤ : Opens ℝ), ℝ) ↦ T + S) ⁻¹' U ∈ 𝓝 (0 : 𝓓'((⊤ : Opens ℝ), ℝ)) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨⟨K, V⟩, ⟨hK, hV⟩, hsub⟩ := CompactConvergenceCLM.hasBasis_nhds_zero.mem_iff.mp hU0
  obtain ⟨R, _, hKR⟩ := exists_tsupport_subset_closedBall_of_isCompact hK
  let ρ : ContDiffBump (0 : ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let χ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨ρ, ρ.contDiff, ρ.hasCompactSupport, fun _ _ ↦ trivial⟩
  let S : 𝓓'((⊤ : Opens ℝ), ℝ) := Distribution.smulLeftCLM χ.contDiff T
  refine ⟨S, ?_, isPowerExpDistribution_cutoff zero_lt_one χ T⟩
  have hmem : S - T ∈ (fun D : 𝓓'((⊤ : Opens ℝ), ℝ) ↦ T + D) ⁻¹' U := hsub (by
    change ∀ φ ∈ K, (S - T) φ ∈ V
    intro φ hφK
    have hEq : TestFunction.smulLeftCLM χ.contDiff φ = φ := by
      ext x; rw [TestFunction.smulLeftCLM_apply]
      by_cases hx : x ∈ tsupport (φ : ℝ → ℝ)
      · have hxb : x ∈ Metric.closedBall (0 : ℝ) ρ.rIn := by
          have hxr := hKR φ hφK hx; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hxr ⊢
          change |x| ≤ R + 1; linarith
        rw [show χ x = ρ x from rfl, ρ.one_of_mem_closedBall hxb, one_smul]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hST : (S - T) φ = 0 := by
      change S φ - T φ = 0; rw [Distribution.smulLeftCLM_apply, hEq, sub_self]
    rw [hST]; exact mem_of_mem_nhds hV)
  simpa [add_sub_cancel] using hmem

end Bridges

/-! ### Exponential growth criteria for locally integrable and càdlàg half-line functions -/

section GrowthCriteria

/-- Any locally integrable function `g : ℝ → ℝ` satisfying `|g x| ≤ C * exp (c * |x| ^ β)`
(`0 < β`) defines an element of `𝒦_β'`. -/
theorem isPowerExpDistribution_of_locallyIntegrable_exp_bound {β : ℝ} (hβ : 0 < β) {g : ℝ → ℝ}
    (hg : LocallyIntegrable g volume) {C c : ℝ}
    (hbound : ∀ x : ℝ, |g x| ≤ C * Real.exp (c * |x| ^ β)) :
    IsPowerExpDistribution β (Distribution.ofFun (⊤ : Opens ℝ) g volume ⊤) := by
  have hC0 : 0 ≤ C := by
    have h0 := (abs_nonneg (g 0)).trans (hbound 0)
    rwa [abs_zero, Real.zero_rpow hβ.ne', mul_zero, Real.exp_zero, mul_one] at h0
  let p : ℕ := ⌈max c 0⌉₊ + 1
  have hp_ge : c + 1 ≤ (p : ℝ) := by
    have h1 : max c 0 ≤ (⌈max c 0⌉₊ : ℝ) := Nat.le_ceil _
    dsimp [p]; push_cast; linarith [le_max_left c 0]
  let I₀ : ℝ := ∫ t : ℝ, Real.exp (-|t| ^ β)
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let K : ℝ≥0 := ⟨C * I₀, mul_nonneg hC0 hI₀⟩
  have hpt (ψ : PowerExpTest β ℝ) (x : ℝ) :
      ‖ψ x * g x‖ ≤ (C * PowerExpTest.seminorm ℝ β p ψ) * Real.exp (-|x| ^ β) := by
    rw [Real.norm_eq_abs, abs_mul]
    have hψ := PowerExpTest.exp_mul_norm_iteratedDeriv_le_seminorm ℝ p ψ (Nat.zero_le p) x
    rw [iteratedDeriv_zero, Real.norm_eq_abs] at hψ
    have hψ' : |ψ x| ≤ PowerExpTest.seminorm ℝ β p ψ * Real.exp (-((p : ℝ) * |x| ^ β)) := by
      rw [Real.exp_neg]
      calc |ψ x| = (Real.exp ((p : ℝ) * |x| ^ β) * |ψ x|) *
            (Real.exp ((p : ℝ) * |x| ^ β))⁻¹ := by field_simp [(Real.exp_pos _).ne']
        _ ≤ PowerExpTest.seminorm ℝ β p ψ * (Real.exp ((p : ℝ) * |x| ^ β))⁻¹ :=
            mul_le_mul_of_nonneg_right hψ (inv_nonneg.mpr (Real.exp_pos _).le)
    have hexp_cmp : Real.exp (-((p : ℝ) * |x| ^ β)) * Real.exp (c * |x| ^ β) ≤
        Real.exp (-|x| ^ β) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hxpow : 0 ≤ |x| ^ β := Real.rpow_nonneg (abs_nonneg x) β
      have hlin : -((p : ℝ) * |x| ^ β) + c * |x| ^ β = (c - (p : ℝ)) * |x| ^ β := by ring
      rw [hlin]; nlinarith
    calc |ψ x| * |g x|
        ≤ (PowerExpTest.seminorm ℝ β p ψ * Real.exp (-((p : ℝ) * |x| ^ β))) *
            (C * Real.exp (c * |x| ^ β)) :=
          mul_le_mul hψ' (hbound x) (abs_nonneg _)
            (mul_nonneg (apply_nonneg _ _) (Real.exp_pos _).le)
      _ = (C * PowerExpTest.seminorm ℝ β p ψ) *
            (Real.exp (-((p : ℝ) * |x| ^ β)) * Real.exp (c * |x| ^ β)) := by ring
      _ ≤ (C * PowerExpTest.seminorm ℝ β p ψ) * Real.exp (-|x| ^ β) :=
          mul_le_mul_of_nonneg_left hexp_cmp (mul_nonneg hC0 (apply_nonneg _ _))
  have hint (ψ : PowerExpTest β ℝ) : Integrable (fun x : ℝ ↦ ψ x * g x) volume :=
    ((integrable_exp_neg_rpow hβ).const_mul (C * PowerExpTest.seminorm ℝ β p ψ)).mono'
      (ψ.continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ (hpt ψ))
  let L : PowerExpTest β ℝ →ₗ[ℝ] ℝ :=
    { toFun ψ := ∫ x : ℝ, ψ x * g x
      map_add' ψ₁ ψ₂ := by simp only [add_apply, add_mul]; exact integral_add (hint ψ₁) (hint ψ₂)
      map_smul' r ψ := by
        simp only [smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, RingHom.id_apply] }
  let S : PowerExpDistribution β ℝ :=
    { toLinearMap := L
      cont := WithSeminorms.continuous_normedSpace_rng ℝ (PowerExpTest.withSeminorms (𝕜 := ℝ)) L
        ⟨({p} : Finset ℕ), K, fun ψ ↦ by
          change |L ψ| ≤ (K : ℝ) * (({p} : Finset ℕ).sup (powerExpTestSeminormFamily ℝ β ℝ)) ψ
          rw [Finset.sup_singleton, powerExpTestSeminormFamily_apply]
          calc |L ψ| ≤ ∫ x : ℝ, ‖ψ x * g x‖ := abs_integral_le_integral_abs
            _ ≤ ∫ x : ℝ, (C * PowerExpTest.seminorm ℝ β p ψ) * Real.exp (-|x| ^ β) :=
                integral_mono (hint ψ).norm ((integrable_exp_neg_rpow hβ).const_mul _) (hpt ψ)
            _ = (C * I₀) * PowerExpTest.seminorm ℝ β p ψ := by rw [integral_const_mul]; ring⟩ }
  refine ⟨S, fun φ ψ hψ ↦ ?_⟩
  rw [Distribution.ofFun_apply (hg.locallyIntegrableOn (⊤ : Opens ℝ))]
  change ∫ x : ℝ, ψ x * g x = ∫ x : ℝ, φ x • g x
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [hψ x, smul_eq_mul])

/-- Every càdlàg path `f : ℝ → ℝ` on `[0, ∞)` satisfying `|f t| ≤ C * exp (c * t ^ β)` for `t ≥ 0`
(`0 < β`) has half-line distribution in `𝒦_β'`. -/
theorem isPowerExpDistribution_cadlagHalfLineDistribution_of_exp_bound {β : ℝ} (hβ : 0 < β)
    {f : ℝ → ℝ} (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) {C c : ℝ}
    (hbound : ∀ t : ℝ, 0 ≤ t → |f t| ≤ C * Real.exp (c * t ^ β)) :
    IsPowerExpDistribution β (PaperLib.ProbabilityTheory.cadlagHalfLineDistribution f) := by
  have hC0 : 0 ≤ C := by
    have h0 := (abs_nonneg (f 0)).trans (hbound 0 le_rfl)
    rwa [Real.zero_rpow hβ.ne', mul_zero, Real.exp_zero, mul_one] at h0
  rw [PaperLib.ProbabilityTheory.cadlagHalfLineDistribution_def]
  refine isPowerExpDistribution_of_locallyIntegrable_exp_bound hβ
    (PaperLib.ProbabilityTheory.locallyIntegrable_zero_ite_of_isCadlag hf)
    (C := C) (c := c) fun t ↦ ?_
  by_cases ht : 0 ≤ t
  · simpa [ht, abs_of_nonneg ht] using hbound t ht
  · simp only [ht, ↓reduceIte, abs_zero]; positivity

end GrowthCriteria

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Point-evaluation functional `φ ↦ φ a` on `PowerExpTest β ℝ`, defining the Dirac mass
in `𝒦_β'`. -/
def PowerExpDistribution.delta (β : ℝ) (a : ℝ) : PowerExpDistribution β ℝ :=
  let L : PowerExpTest β ℝ →ₗ[ℝ] ℝ :=
    { toFun φ := φ a
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  { toLinearMap := L
    cont := WithSeminorms.continuous_normedSpace_rng ℝ (PowerExpTest.withSeminorms (𝕜 := ℝ)) L
      ⟨({0} : Finset ℕ), 1, fun φ ↦ by
        change |φ a| ≤ (1 : ℝ) * (({0} : Finset ℕ).sup (powerExpTestSeminormFamily ℝ β ℝ)) φ
        rw [Finset.sup_singleton, powerExpTestSeminormFamily_apply, one_mul]
        simpa [iteratedDeriv_zero] using
          PowerExpTest.exp_mul_norm_iteratedDeriv_le_seminorm ℝ 0 φ le_rfl a⟩ }

@[simp, grind =]
theorem PowerExpDistribution.delta_apply (β a : ℝ) (φ : PowerExpTest β ℝ) :
    PowerExpDistribution.delta β a φ = φ a := rfl

instance PowerExpDistribution.instNontrivial {β : ℝ} : Nontrivial (PowerExpDistribution β ℝ) := by
  obtain ⟨φ, hφ0⟩ := exists_ne (0 : PowerExpTest β ℝ)
  have hpt : ∃ a : ℝ, φ a ≠ 0 := by
    by_contra hnot; push Not at hnot; exact hφ0 (PowerExpTest.ext hnot)
  obtain ⟨a, ha⟩ := hpt
  exact ⟨⟨PowerExpDistribution.delta β a, 0, fun h ↦ ha (DFunLike.congr_fun h φ)⟩⟩

private def shiftedBumpTestFun (N : ℝ) : 𝓓((⊤ : Opens ℝ), ℝ) :=
  let ρ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  ⟨fun x ↦ ρ (x - N), ρ.contDiff.comp (contDiff_id.sub contDiff_const),
    HasCompactSupport.intro (K := Icc (N - 1 / 2) (N + 1 / 2)) isCompact_Icc fun x hx ↦ by
      refine ρ.zero_of_le_dist ?_
      rw [Real.dist_eq, sub_zero]
      change (1 / 2 : ℝ) ≤ |x - N|
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hlt | hgt
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _),
    fun _ _ ↦ trivial⟩

private lemma shiftedBumpTestFun_props (N : ℝ) :
    (∀ x : ℝ, 0 ≤ shiftedBumpTestFun N x) ∧
      (∀ x ∈ Icc (N - 1 / 4) (N + 1 / 4), shiftedBumpTestFun N x = 1) ∧
      tsupport (shiftedBumpTestFun N : ℝ → ℝ) ⊆ Icc (N - 1 / 2) (N + 1 / 2) := by
  let ρ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun x ↦ ρ.nonneg, fun x hx ↦ ρ.one_of_mem_closedBall ?_, ?_⟩
  · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    change -(1 / 4 : ℝ) ≤ x - N ∧ x - N ≤ 1 / 4; constructor <;> linarith [hx.1, hx.2]
  · refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
    by_contra hxnot; apply hx; refine ρ.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero]
    change (1 / 2 : ℝ) ≤ |x - N|
    rw [mem_Icc, not_and_or, not_le, not_le] at hxnot
    rcases hxnot with hlt | hgt
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)

private lemma shiftedBumpTestFun_lower_bound {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ x : ℝ, 0 ≤ g x) {N L : ℝ}
    (hL : ∀ x ∈ Icc (N - 1 / 4) (N + 1 / 4), L ≤ g x) :
    (1 / 2 : ℝ) * L ≤
      Distribution.ofFun (⊤ : Opens ℝ) g volume ⊤ (shiftedBumpTestFun N) := by
  rw [Distribution.ofFun_apply (hg_cont.locallyIntegrable.locallyIntegrableOn _)]
  have hint : Integrable (fun x : ℝ ↦ shiftedBumpTestFun N x • g x) volume :=
    ((shiftedBumpTestFun N).continuous.smul hg_cont).integrable_of_hasCompactSupport
      (shiftedBumpTestFun N).hasCompactSupport.smul_right
  have h1 : (1 / 2 : ℝ) * L = ∫ x in Icc (N - 1 / 4) (N + 1 / 4), L := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
  rw [h1]
  have hint_const : IntegrableOn (fun _ : ℝ ↦ L) (Icc (N - 1 / 4) (N + 1 / 4)) volume :=
    integrableOn_const (by simp)
  refine (setIntegral_mono_on hint_const hint.integrableOn measurableSet_Icc fun x hx ↦ ?_).trans
    (setIntegral_le_integral hint (ae_of_all _ fun x ↦ by
      change 0 ≤ shiftedBumpTestFun N x • g x
      rw [smul_eq_mul]; exact mul_nonneg ((shiftedBumpTestFun_props N).1 x) (hg_nonneg x)))
  rw [smul_eq_mul, (shiftedBumpTestFun_props N).2.1 x hx, one_mul]; exact hL x hx

/-- Non-vacuity witness: `x ↦ exp (2 * |x|)` defines a distribution in `𝒦'`. -/
theorem isExpDistribution_exp_two_abs :
    IsExpDistribution
      (Distribution.ofFun (⊤ : Opens ℝ) (fun x : ℝ ↦ Real.exp (2 * |x|)) volume ⊤) :=
  isPowerExpDistribution_of_locallyIntegrable_exp_bound zero_lt_one
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).locallyIntegrable
    (C := 1) (c := 2) fun x ↦ by rw [abs_of_pos (Real.exp_pos _), Real.rpow_one, one_mul]

/-- Separation witness: `x ↦ exp (2 * |x|)` is in `𝒦'` yet not tempered (`∉ 𝓢'`). -/
theorem not_isTemperedDistribution_exp_two_abs :
    ¬ PaperLib.ProbabilityTheory.IsTemperedDistribution
      (Distribution.ofFun (⊤ : Opens ℝ) (fun x : ℝ ↦ Real.exp (2 * |x|)) volume ⊤) := by
  intro htemp
  obtain ⟨s, C, hC0, hbound⟩ :=
    (PaperLib.ProbabilityTheory.isTemperedDistribution_iff_seminorm_bound _).mp htemp
  let ρ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let nMax : ℕ := s.sup Prod.snd
  let kMax : ℕ := s.sup Prod.fst
  choose B hB0 hB using fun j : ℕ ↦ ρ.hasCompactSupport.exists_bound_iteratedFDeriv ρ.contDiff j
  let Bmax : ℝ := ∑ j ∈ Finset.Iic nMax, B j
  have hBmax : 0 ≤ Bmax := Finset.sum_nonneg fun j _ ↦ hB0 j
  have hsem_le (N : ℕ) :
      s.sup (schwartzSeminormFamily ℝ ℝ ℝ)
        (TestFunction.toSchwartzMapCLMOneDimDistribution (shiftedBumpTestFun N)) ≤
        ((N : ℝ) + 1) ^ kMax * Bmax := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun ⟨k, n⟩ hkn ↦ ?_
    rw [SchwartzMap.schwartzSeminormFamily_apply]
    refine SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) fun x ↦ ?_
    rw [Real.norm_eq_abs]
    have hcomp : iteratedFDeriv ℝ n
        (fun y : ℝ ↦ (TestFunction.toSchwartzMapCLMOneDimDistribution (shiftedBumpTestFun N)) y) x =
        iteratedFDeriv ℝ n (ρ : ℝ → ℝ) (x - (N : ℝ)) := by
      have heq : (⇑(TestFunction.toSchwartzMapCLMOneDimDistribution
          (shiftedBumpTestFun N)) : ℝ → ℝ) = fun y ↦ ρ (y - (N : ℝ)) := rfl
      rw [heq, iteratedFDeriv_comp_sub]
    rw [hcomp]
    by_cases hx : x ∈ Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)
    · have hxk : |x| ^ k ≤ ((N : ℝ) + 1) ^ kMax :=
        (pow_le_pow_left₀ (abs_nonneg x)
          (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) k).trans
          (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
            (Finset.le_sup (f := Prod.fst) hkn))
      have hBn : ‖iteratedFDeriv ℝ n (ρ : ℝ → ℝ) (x - (N : ℝ))‖ ≤ Bmax :=
        (hB n n le_rfl _).trans (Finset.single_le_sum (fun j _ ↦ hB0 j)
          (Finset.mem_Iic.mpr (Finset.le_sup (f := Prod.snd) hkn)))
      exact mul_le_mul hxk hBn (norm_nonneg _) (by positivity)
    · have hzero : iteratedFDeriv ℝ n (ρ : ℝ → ℝ) (x - (N : ℝ)) = 0 := by
        rw [← hcomp]
        refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hx ?_
        have hfun : (fun y : ℝ ↦ (TestFunction.toSchwartzMapCLMOneDimDistribution
            (shiftedBumpTestFun N)) y) = (shiftedBumpTestFun N : ℝ → ℝ) := rfl
        rw [hfun] at hmem
        exact (shiftedBumpTestFun_props (N : ℝ)).2.2 (tsupport_iteratedFDeriv_subset n hmem)
      rw [hzero, norm_zero, mul_zero]; positivity
  have hlow (N : ℕ) (hN : 1 ≤ N) :
      (1 / 2 : ℝ) * Real.exp (N : ℝ) ≤
        Distribution.ofFun (⊤ : Opens ℝ) (fun x : ℝ ↦ Real.exp (2 * |x|)) volume ⊤
          (shiftedBumpTestFun N) := by
    refine shiftedBumpTestFun_lower_bound
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
      (fun _ ↦ (Real.exp_pos _).le) fun x hx ↦ Real.exp_le_exp.mpr ?_
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    change (N : ℝ) ≤ 2 * |x|
    rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
  let M₀ : ℝ := 2 * C * Bmax * 2 ^ kMax * (Nat.factorial (kMax + 1) : ℝ)
  let N : ℕ := max 1 (Nat.ceil M₀ + 1)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_gt : M₀ < (N : ℝ) := (Nat.le_ceil M₀).trans_lt
    (by exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right 1 _))
  have hpow_le : ((N : ℝ) + 1) ^ kMax ≤ 2 ^ kMax * (N : ℝ) ^ kMax :=
    (pow_le_pow_left₀ (by positivity)
      (by linarith [(by exact_mod_cast hN1 : (1 : ℝ) ≤ N)]) kMax).trans_eq (mul_pow 2 (N : ℝ) kMax)
  have hfac := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) (kMax + 1)
  have hgrowth : (1 / 2 : ℝ) * Real.exp (N : ℝ) ≤ C * (((N : ℝ) + 1) ^ kMax * Bmax) :=
    ((hlow N hN1).trans (le_abs_self _)).trans
      ((hbound (shiftedBumpTestFun N)).trans (mul_le_mul_of_nonneg_left (hsem_le N) hC0))
  have hfac_pos : (0 : ℝ) < (Nat.factorial (kMax + 1) : ℝ) := by positivity
  have h3 : C * (((N : ℝ) + 1) ^ kMax * Bmax) ≤
      (M₀ / 2) * ((N : ℝ) ^ kMax / (Nat.factorial (kMax + 1) : ℝ)) := by
    calc C * (((N : ℝ) + 1) ^ kMax * Bmax) ≤ C * ((2 ^ kMax * (N : ℝ) ^ kMax) * Bmax) := by gcongr
      _ = (M₀ / 2) * ((N : ℝ) ^ kMax / (Nat.factorial (kMax + 1) : ℝ)) := by
          dsimp [M₀]; field_simp [hfac_pos.ne']
  have h4 : (M₀ / 2) * ((N : ℝ) ^ kMax / (Nat.factorial (kMax + 1) : ℝ)) <
      (1 / 2 : ℝ) * ((N : ℝ) ^ (kMax + 1) / (Nat.factorial (kMax + 1) : ℝ)) := by
    have hpow_pos : 0 < (N : ℝ) ^ kMax / (Nat.factorial (kMax + 1) : ℝ) := by
      have : (0 : ℝ) < N := by exact_mod_cast hN1
      positivity
    calc (M₀ / 2) * ((N : ℝ) ^ kMax / (Nat.factorial (kMax + 1) : ℝ))
        < ((N : ℝ) / 2) * ((N : ℝ) ^ kMax / (Nat.factorial (kMax + 1) : ℝ)) := by nlinarith
      _ = (1 / 2 : ℝ) * ((N : ℝ) ^ (kMax + 1) / (Nat.factorial (kMax + 1) : ℝ)) := by
          rw [pow_succ']; ring
  linarith

/-- Non-vacuity witness: `x ↦ exp (x ^ 2)` belongs to `𝒦_3'`. -/
theorem isPowerExpDistribution_three_exp_sq :
    IsPowerExpDistribution 3
      (Distribution.ofFun (⊤ : Opens ℝ) (fun x : ℝ ↦ Real.exp (x ^ 2)) volume ⊤) := by
  refine isPowerExpDistribution_of_locallyIntegrable_exp_bound (by norm_num : (0 : ℝ) < 3)
    (Real.continuous_exp.comp (continuous_pow 2)).locallyIntegrable
    (C := Real.exp 1) (c := 1) fun x ↦ ?_
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add, one_mul,
    show |x| ^ (3 : ℝ) = |x| ^ 3 by norm_cast]
  refine Real.exp_le_exp.mpr ?_
  rcases le_or_gt |x| 1 with hx | hx
  · have h1 : x ^ 2 ≤ 1 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
    linarith [pow_nonneg (abs_nonneg x) 3]
  · have h2 : x ^ 2 ≤ |x| ^ 3 := by rw [← sq_abs x]; nlinarith
    linarith

/-- Strict separation witness: `x ↦ exp (x ^ 2)` belongs to `𝒦_3'` yet not to `𝒦'`. -/
theorem not_isExpDistribution_exp_sq :
    ¬ IsExpDistribution
      (Distribution.ofFun (⊤ : Opens ℝ) (fun x : ℝ ↦ Real.exp (x ^ 2)) volume ⊤) := by
  rintro ⟨S, hS⟩
  obtain ⟨s, C₀, -, hC₀⟩ := Seminorm.bound_of_continuous (PowerExpTest.withSeminorms (𝕜 := ℝ))
    ((normSeminorm ℝ ℝ).comp S.toLinearMap) (continuous_norm.comp S.continuous)
  let p : ℕ := s.sup id
  let ρ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  choose B hB0 hB using fun j : ℕ ↦ ρ.hasCompactSupport.exists_bound_iteratedFDeriv ρ.contDiff j
  let Bmax : ℝ := ∑ j ∈ Finset.Iic p, B j
  have hBmax : 0 ≤ Bmax := Finset.sum_nonneg fun j _ ↦ hB0 j
  have hsem_le (N : ℕ) :
      PowerExpTest.seminorm ℝ 1 p (TestFunction.toPowerExpTestCLM 1 zero_le_one
        (shiftedBumpTestFun N)) ≤ Real.exp ((p : ℝ) * ((N : ℝ) + 1)) * Bmax := by
    refine PowerExpTest.seminorm_le_bound ℝ p _ (by positivity) fun q hq x ↦ ?_
    rw [Real.norm_eq_abs, Real.rpow_one]
    have hcomp : iteratedDeriv q
        (fun y : ℝ ↦ (TestFunction.toPowerExpTestCLM 1 zero_le_one (shiftedBumpTestFun N)) y) x =
        iteratedDeriv q (ρ : ℝ → ℝ) (x - (N : ℝ)) := by
      have heq : (⇑(TestFunction.toPowerExpTestCLM 1 zero_le_one (shiftedBumpTestFun N)) : ℝ → ℝ) =
          fun y ↦ ρ (y - (N : ℝ)) := rfl
      rw [heq, iteratedDeriv_comp_sub_const]
    rw [hcomp]
    by_cases hx : x ∈ Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)
    · have hexp : Real.exp ((p : ℝ) * |x|) ≤ Real.exp ((p : ℝ) * ((N : ℝ) + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) (Nat.cast_nonneg p))
      have hBq : |iteratedDeriv q (ρ : ℝ → ℝ) (x - (N : ℝ))| ≤ Bmax := by
        rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact (hB q q le_rfl _).trans (Finset.single_le_sum (fun j _ ↦ hB0 j)
          (Finset.mem_Iic.mpr hq))
      exact mul_le_mul hexp hBq (abs_nonneg _) (Real.exp_pos _).le
    · have hzero : iteratedFDeriv ℝ q (ρ : ℝ → ℝ) (x - (N : ℝ)) = 0 := by
        have hcomp_f : iteratedFDeriv ℝ q (ρ : ℝ → ℝ) (x - (N : ℝ)) =
            iteratedFDeriv ℝ q (shiftedBumpTestFun N : ℝ → ℝ) x := by
          have heq : (shiftedBumpTestFun N : ℝ → ℝ) = fun y ↦ ρ (y - (N : ℝ)) := rfl
          rw [heq, iteratedFDeriv_comp_sub]
        rw [hcomp_f]
        refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hx ?_
        exact (shiftedBumpTestFun_props (N : ℝ)).2.2 (tsupport_iteratedFDeriv_subset q hmem)
      have hzero_d : ‖iteratedDeriv q (ρ : ℝ → ℝ) (x - (N : ℝ))‖ = 0 := by
        rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hzero, norm_zero]
      rw [← Real.norm_eq_abs (iteratedDeriv q (ρ : ℝ → ℝ) (x - (N : ℝ))), hzero_d, mul_zero]
      positivity
  have hS_bnd (N : ℕ) :
      Distribution.ofFun (⊤ : Opens ℝ) (fun x : ℝ ↦ Real.exp (x ^ 2)) volume ⊤
        (shiftedBumpTestFun N) ≤ (C₀ : ℝ) * (Real.exp ((p : ℝ) * ((N : ℝ) + 1)) * Bmax) := by
    have heq := hS (shiftedBumpTestFun N)
      (TestFunction.toPowerExpTestCLM 1 zero_le_one (shiftedBumpTestFun N)) (fun _ ↦ rfl)
    rw [← heq]
    refine (le_abs_self _).trans ?_
    have h1 : |S (TestFunction.toPowerExpTestCLM 1 zero_le_one (shiftedBumpTestFun N))| ≤
        (C₀ : ℝ) * (s.sup (powerExpTestSeminormFamily ℝ 1 ℝ))
          (TestFunction.toPowerExpTestCLM 1 zero_le_one (shiftedBumpTestFun N)) := by
      simpa [Seminorm.comp_apply, Real.norm_eq_abs, smul_apply, NNReal.smul_def,
        smul_eq_mul] using hC₀ _
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ C₀.2)
    exact (Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun q hq ↦ by
      rw [powerExpTestSeminormFamily_apply]
      exact PowerExpTest.seminorm_mono (Finset.le_sup (f := id) hq) _).trans (hsem_le N)
  have hlow (N : ℕ) (hN : 1 ≤ N) :
      (1 / 2 : ℝ) * Real.exp (((N : ℝ) - 1 / 4) ^ 2) ≤
        Distribution.ofFun (⊤ : Opens ℝ) (fun x : ℝ ↦ Real.exp (x ^ 2)) volume ⊤
          (shiftedBumpTestFun N) := by
    refine shiftedBumpTestFun_lower_bound (Real.continuous_exp.comp (continuous_pow 2))
      (fun _ ↦ (Real.exp_pos _).le) fun x hx ↦ Real.exp_le_exp.mpr ?_
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [hx.1]
  let M₀ : ℝ := max (2 * (C₀ : ℝ) * Bmax) 1
  let N : ℕ := max 1 (p + 2 + Nat.ceil M₀)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_ge : (p : ℝ) + 2 + M₀ ≤ (N : ℝ) := by
    have h1 : (p + 2 + Nat.ceil M₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 1 _
    linarith [Nat.le_ceil M₀]
  have hlin_lt : (p : ℝ) * ((N : ℝ) + 1) + M₀ < ((N : ℝ) - 1 / 4) ^ 2 := by
    have hM1 : 1 ≤ M₀ := le_max_right _ _
    have hN_pos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  have hexp_lt : M₀ * Real.exp ((p : ℝ) * ((N : ℝ) + 1)) < Real.exp (((N : ℝ) - 1 / 4) ^ 2) :=
    calc M₀ * Real.exp ((p : ℝ) * ((N : ℝ) + 1))
        ≤ Real.exp M₀ * Real.exp ((p : ℝ) * ((N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp M₀]) (Real.exp_pos _).le
      _ = Real.exp ((p : ℝ) * ((N : ℝ) + 1) + M₀) := by rw [← Real.exp_add, add_comm]
      _ < Real.exp (((N : ℝ) - 1 / 4) ^ 2) := Real.exp_lt_exp.mpr hlin_lt
  have hcontra : (C₀ : ℝ) * (Real.exp ((p : ℝ) * ((N : ℝ) + 1)) * Bmax) <
      (1 / 2 : ℝ) * Real.exp (((N : ℝ) - 1 / 4) ^ 2) := by
    calc (C₀ : ℝ) * (Real.exp ((p : ℝ) * ((N : ℝ) + 1)) * Bmax)
        = (1 / 2 : ℝ) * ((2 * (C₀ : ℝ) * Bmax) * Real.exp ((p : ℝ) * ((N : ℝ) + 1))) := by ring
      _ ≤ (1 / 2 : ℝ) * (M₀ * Real.exp ((p : ℝ) * ((N : ℝ) + 1))) := by
          gcongr; exact le_max_left _ _
      _ < (1 / 2 : ℝ) * Real.exp (((N : ℝ) - 1 / 4) ^ 2) := by gcongr
  linarith [hlow N hN1, hS_bnd N]

end Witnesses

end Distribution

end
