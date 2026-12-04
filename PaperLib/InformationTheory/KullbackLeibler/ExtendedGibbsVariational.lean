module

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.ConditionalProbability
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Tilted

/-!
# Extended Gibbs Measures and the Extended-Real Gibbs Variational Principle

This module develops exponentially tilted Gibbs probability measures for extended-valued
potentials `h : Ω → ℝ≥0∞` and `h : Ω → EReal` (with `∀ x, h x ≠ ⊥`) on an arbitrary measurable
space `Ω`, together with the unconditional extended-real Gibbs variational principle:

1. **Extended-nonnegative Gibbs measures (`InformationTheory.gibbsMeasureENNReal`)**: for a
   potential `h : Ω → ℝ≥0∞` and reference measure `π`, the normalizing factor
   `Z = ∫⁻ x, (-(h x : EReal)).exp ∂π` lies in `[0, 1]` when `π` is a probability measure. When
   `0 < Z`, reducing via conditioning `π` on `{x | h x ≠ ⊤}` to
   `TauCeti.klDiv_tilted_neg_add_ofReal_neg_log` yields the exact unconditional identity in
   `ℝ≥0∞`:
   `klDiv ρ π + ∫⁻ x, h x ∂ρ =`
   `ENNReal.ofReal (-Real.log Z.toReal) + klDiv ρ (gibbsMeasureENNReal π h)`.
   When `Z = 0`, `klDiv ρ π + ∫⁻ x, h x ∂ρ = ⊤` for every probability measure `ρ`.
2. **Extended-real Gibbs measures (`InformationTheory.gibbsMeasureWithTop`) and lower-bounded
   extended integrals (`InformationTheory.lowerBoundedEIntegral`)**: for measurable `h : Ω → EReal`
   with `∀ x, h x ≠ ⊥` (representing `WithTop ℝ`-valued potentials in `EReal`), the lower-truncated
   integral for a probability measure `ρ`,
   `lowerBoundedEIntegral ρ f η =`
   `(∫⁻ x, (max (f x) (η : EReal) - (η : EReal)).toENNReal ∂ρ : EReal) + (η : EReal)`,
   represents the extended integral of `max (f x) η` and avoids Bochner `0`-junk values when `f`
   is non-integrable. Whenever `0 < Z < ⊤`,
   `⨅ η : ℤ, ((klDiv ρ π : EReal) + lowerBoundedEIntegral ρ h η) =`
   `((-Real.log Z.toReal : ℝ) : EReal) + (klDiv ρ (gibbsMeasureWithTop π h) : EReal)`
   holds whenever `klDiv ρ π ≠ ⊤ ∨ Integrable (fun x ↦ max (-(h x).toReal) 0) ρ`. Without any
   integrability or finite-divergence restriction on `ρ`, the double infimum over
   `ρ : ProbabilityMeasure Ω` and `η : ℤ` equals `((-Real.log Z.toReal : ℝ) : EReal)`, and is
   attained at `gibbsMeasureWithTop π h` when `klDiv (gibbsMeasureWithTop π h) π ≠ ⊤`.
3. **Sharpness and attainment witnesses**: on `ℕ` with `π = ∑ 2^{-(n+1)} δ_n` and
   `ρ = ∑ (6 / π²) (n+1)^{-2} δ_n`, an explicit upper-bounded potential `h` satisfies `Z = 1`,
   `gibbsMeasureWithTop π h = ρ`, and `Integrable (fun n ↦ max (h n).toReal η) ρ` for all `η`,
   yet `klDiv ρ π = ⊤`, demonstrating sharpness of the finite-KL / integrable-negative-part
   condition alongside an explicit attainment witness.

## Main declarations

* `InformationTheory.gibbsMeasureENNReal`, `InformationTheory.gibbsMeasureENNReal_def`,
  `InformationTheory.isProbabilityMeasure_gibbsMeasureENNReal`,
  `InformationTheory.gibbsMeasureENNReal_absolutelyContinuous`.
* `InformationTheory.klDiv_add_lintegral_eq_top_of_lintegral_exp_eq_zero`,
  `InformationTheory.klDiv_add_lintegral_eq_ofReal_neg_log_add_klDiv_gibbsMeasureENNReal`,
  `InformationTheory.iInf_klDiv_add_lintegral_eq_ofReal_neg_log`.
* `InformationTheory.gibbsMeasureWithTop`, `InformationTheory.gibbsMeasureWithTop_def`,
  `InformationTheory.isProbabilityMeasure_gibbsMeasureWithTop`,
  `InformationTheory.gibbsMeasureWithTop_absolutelyContinuous`,
  `InformationTheory.lowerBoundedEIntegral`, `InformationTheory.lowerBoundedEIntegral_def`.
* `InformationTheory.iInf_klDiv_add_lowerBoundedEIntegral_eq_neg_log_add_klDiv`,
  `InformationTheory.iInf_klDiv_add_lowerBoundedEIntegral_eq_neg_log`,
  `InformationTheory.iInf_klDiv_add_lowerBoundedEIntegral_gibbsMeasureWithTop`.
* `InformationTheory.exists_nat_gibbsMeasureWithTop_klDiv_eq_top`,
  `InformationTheory.exists_bool_gibbsMeasureWithTop_attained`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace InformationTheory

private lemma measurable_erealExp : Measurable EReal.exp :=
  EReal.exp_monotone.measurable

private lemma measurable_erealNeg : Measurable (fun x : EReal ↦ -x) :=
  Antitone.measurable fun _ _ h ↦ EReal.neg_le_neg_iff.mpr h

private lemma erealExp_neg_coe_ennreal_le_one (x : ℝ≥0∞) : (-(x : EReal)).exp ≤ 1 := by
  refine EReal.exp_le_one_iff.mpr ?_
  have hx0 : (0 : EReal) ≤ (x : EReal) := EReal.coe_ennreal_nonneg x
  simpa using EReal.neg_le_neg_iff.mpr hx0

private lemma erealExp_neg_coe_ennreal_eq_ofReal {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    (-(x : EReal)).exp = ENNReal.ofReal (Real.exp (-x.toReal)) := by
  conv_lhs => rw [← EReal.coe_ennreal_toReal hx, ← EReal.coe_neg, EReal.exp_coe]

private lemma erealExp_neg_eq_ofReal {x : EReal} (hbot : x ≠ ⊥) (htop : x ≠ ⊤) :
    (-x).exp = ENNReal.ofReal (Real.exp (-x.toReal)) := by
  conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_neg, EReal.exp_coe]

private lemma coe_max_real_ereal (a b : ℝ) :
    ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h <;> simp [h]

private lemma ereal_sub_nonneg {x y : EReal} (h : y ≤ x) (hbot : x ≠ ⊥ ∨ y ≠ ⊥)
    (htop : x ≠ ⊤ ∨ y ≠ ⊤) : 0 ≤ x - y :=
  (EReal.sub_nonneg htop hbot).mpr h

/-! ### Extended-nonnegative Gibbs measures and variational identity -/

section ENNRealGibbs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The **extended-nonnegative Gibbs measure** associated with reference measure `π` and potential
`h : Ω → ℝ≥0∞`, defined as `π.withDensity (fun x ↦ (-(h x : EReal)).exp / Z)` where
`Z = ∫⁻ y, (-(h y : EReal)).exp ∂π`. Points where `h x = ⊤` receive zero density, and `Z = ⊤`
is handled automatically by `ℝ≥0∞` division (`a / ⊤ = 0`). -/
noncomputable def gibbsMeasureENNReal (π : Measure Ω) (h : Ω → ℝ≥0∞) : Measure Ω :=
  π.withDensity fun x ↦ (-(h x : EReal)).exp / ∫⁻ y, (-(h y : EReal)).exp ∂π

/-- Definitional unfolding of `InformationTheory.gibbsMeasureENNReal`. -/
theorem gibbsMeasureENNReal_def (π : Measure Ω) (h : Ω → ℝ≥0∞) :
    gibbsMeasureENNReal π h =
      π.withDensity fun x ↦ (-(h x : EReal)).exp / ∫⁻ y, (-(h y : EReal)).exp ∂π := by
  rfl

/-- The extended-nonnegative Gibbs measure of the zero measure is `0`. -/
@[simp, grind =]
theorem gibbsMeasureENNReal_zero_measure (h : Ω → ℝ≥0∞) :
    gibbsMeasureENNReal (0 : Measure Ω) h = 0 := by
  simp [gibbsMeasureENNReal_def]

/-- The extended-nonnegative Gibbs measure of the zero potential under a probability measure `π`
equals `π`. -/
@[simp, grind =]
theorem gibbsMeasureENNReal_zero_fun (π : Measure Ω) [IsProbabilityMeasure π] :
    gibbsMeasureENNReal π 0 = π := by
  simp [gibbsMeasureENNReal_def]

/-- The extended-nonnegative Gibbs measure of a finite constant potential under a probability
measure `π` equals `π`. -/
theorem gibbsMeasureENNReal_const (π : Measure Ω) [IsProbabilityMeasure π]
    {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    gibbsMeasureENNReal π (fun _ ↦ c) = π := by
  have hpos : (-(c : EReal)).exp ≠ 0 :=
    (EReal.zero_lt_exp_iff.mpr (by
      rw [← EReal.coe_ennreal_toReal hc, ← EReal.coe_neg]
      exact EReal.bot_lt_coe _)).ne'
  have htop : (-(c : EReal)).exp ≠ ⊤ :=
    (EReal.exp_lt_top_iff.mpr (by
      rw [← EReal.coe_ennreal_toReal hc, ← EReal.coe_neg]
      exact EReal.coe_lt_top _)).ne
  rw [gibbsMeasureENNReal_def, lintegral_const, measure_univ, mul_one,
    ENNReal.div_self hpos htop]
  exact withDensity_one

/-- The extended-nonnegative Gibbs measure of the constant `⊤` potential is `0`. -/
@[simp, grind =]
theorem gibbsMeasureENNReal_top (π : Measure Ω) :
    gibbsMeasureENNReal π (fun _ ↦ ⊤) = 0 := by
  simp [gibbsMeasureENNReal_def]

/-- `gibbsMeasureENNReal π h` depends on `h` only up to `π`-almost everywhere equality. -/
theorem gibbsMeasureENNReal_congr_ae {π : Measure Ω} {h₁ h₂ : Ω → ℝ≥0∞} (h : h₁ =ᵐ[π] h₂) :
    gibbsMeasureENNReal π h₁ = gibbsMeasureENNReal π h₂ := by
  have hZ : ∫⁻ y, (-(h₁ y : EReal)).exp ∂π = ∫⁻ y, (-(h₂ y : EReal)).exp ∂π :=
    lintegral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])
  rw [gibbsMeasureENNReal_def, gibbsMeasureENNReal_def]
  refine withDensity_congr_ae (h.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, hZ]

/-- Every extended-nonnegative Gibbs measure is absolutely continuous with respect to `π`. -/
theorem gibbsMeasureENNReal_absolutelyContinuous (π : Measure Ω) (h : Ω → ℝ≥0∞) :
    gibbsMeasureENNReal π h ≪ π :=
  withDensity_absolutelyContinuous _ _

/-- Evaluation of `gibbsMeasureENNReal π h` on a measurable set. -/
theorem gibbsMeasureENNReal_apply' (π : Measure Ω) (h : Ω → ℝ≥0∞) {s : Set Ω}
    (hs : MeasurableSet s) :
    gibbsMeasureENNReal π h s =
      ∫⁻ x in s, (-(h x : EReal)).exp / ∫⁻ y, (-(h y : EReal)).exp ∂π ∂π := by
  rw [gibbsMeasureENNReal_def, withDensity_apply _ hs]

/-- Evaluation of `gibbsMeasureENNReal π h` on an arbitrary set when `π` is `s`-finite. -/
theorem gibbsMeasureENNReal_apply (π : Measure Ω) [SFinite π] (h : Ω → ℝ≥0∞) (s : Set Ω) :
    gibbsMeasureENNReal π h s =
      ∫⁻ x in s, (-(h x : EReal)).exp / ∫⁻ y, (-(h y : EReal)).exp ∂π ∂π := by
  rw [gibbsMeasureENNReal_def, withDensity_apply' _ s]

/-- Lower Lebesgue integration against `gibbsMeasureENNReal π h` when `h` is `π`-a.e.
measurable. -/
theorem lintegral_gibbsMeasureENNReal {π : Measure Ω} {h : Ω → ℝ≥0∞} (hh : AEMeasurable h π)
    {g : Ω → ℝ≥0∞} (hg : AEMeasurable g π) :
    ∫⁻ x, g x ∂(gibbsMeasureENNReal π h) =
      ∫⁻ x, (-(h x : EReal)).exp / (∫⁻ y, (-(h y : EReal)).exp ∂π) * g x ∂π := by
  have hm : AEMeasurable (fun x ↦ (-(h x : EReal)).exp / ∫⁻ y, (-(h y : EReal)).exp ∂π) π :=
    ((measurable_erealExp.comp (measurable_erealNeg.comp
      continuous_coe_ennreal_ereal.measurable)).comp_aemeasurable hh).div_const _
  rw [gibbsMeasureENNReal_def, lintegral_withDensity_eq_lintegral_mul₀ hm hg]
  simp only [Pi.mul_apply]

/-- When `0 < Z` and `Z ≠ ⊤` (automatic for finite measures `π`), `gibbsMeasureENNReal π h` is a
probability measure. -/
theorem isProbabilityMeasure_gibbsMeasureENNReal {π : Measure Ω} {h : Ω → ℝ≥0∞}
    (hZ0 : 0 < ∫⁻ x, (-(h x : EReal)).exp ∂π)
    (hZtop : ∫⁻ x, (-(h x : EReal)).exp ∂π ≠ ⊤) :
    IsProbabilityMeasure (gibbsMeasureENNReal π h) := by
  refine ⟨?_⟩
  rw [gibbsMeasureENNReal_apply' _ _ MeasurableSet.univ, setLIntegral_univ]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hZ0.ne'),
    ENNReal.mul_inv_cancel hZ0.ne' hZtop]

private lemma lintegral_erealExp_neg_le_measure_univ (π : Measure Ω) (h : Ω → ℝ≥0∞) :
    ∫⁻ x, (-(h x : EReal)).exp ∂π ≤ π Set.univ := by
  calc ∫⁻ x, (-(h x : EReal)).exp ∂π
      ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂π := lintegral_mono fun x ↦ erealExp_neg_coe_ennreal_le_one (h x)
    _ = π Set.univ := by simp

private lemma lintegral_erealExp_neg_ne_top (π : Measure Ω) [IsFiniteMeasure π] (h : Ω → ℝ≥0∞) :
    ∫⁻ x, (-(h x : EReal)).exp ∂π ≠ ⊤ :=
  ((lintegral_erealExp_neg_le_measure_univ π h).trans_lt (measure_lt_top π Set.univ)).ne

/-- Under a finite reference measure `π`, `0 < ∫⁻ x, (-(h x : EReal)).exp ∂π` suffices for
`gibbsMeasureENNReal π h` to be a probability measure. -/
theorem isProbabilityMeasure_gibbsMeasureENNReal_of_isFiniteMeasure {π : Measure Ω}
    [IsFiniteMeasure π] {h : Ω → ℝ≥0∞} (hZ0 : 0 < ∫⁻ x, (-(h x : EReal)).exp ∂π) :
    IsProbabilityMeasure (gibbsMeasureENNReal π h) :=
  isProbabilityMeasure_gibbsMeasureENNReal hZ0 (lintegral_erealExp_neg_ne_top π h)

private lemma aemeasurable_erealExp_neg {π : Measure Ω} {h : Ω → ℝ≥0∞} (hh : AEMeasurable h π) :
    AEMeasurable (fun x ↦ (-(h x : EReal)).exp) π :=
  (measurable_erealExp.comp (measurable_erealNeg.comp
    continuous_coe_ennreal_ereal.measurable)).comp_aemeasurable hh

/-- **Degenerate `Z = 0` Gibbs variational identity**: when `Z = ∫⁻ x, (-(h x : EReal)).exp ∂π = 0`,
`klDiv ρ π + ∫⁻ x, h x ∂ρ = ⊤` for every probability measure `ρ`. -/
theorem klDiv_add_lintegral_eq_top_of_lintegral_exp_eq_zero {ρ π : Measure Ω}
    [IsProbabilityMeasure ρ] {h : Ω → ℝ≥0∞} (hh : AEMeasurable h π)
    (hZ : ∫⁻ x, (-(h x : EReal)).exp ∂π = 0) :
    klDiv ρ π + ∫⁻ x, h x ∂ρ = ⊤ := by
  by_cases hρπ : ρ ≪ π
  swap
  · rw [klDiv_of_not_ac hρπ, top_add]
  have hae_exp : (fun x ↦ (-(h x : EReal)).exp) =ᵐ[π] 0 :=
    (lintegral_eq_zero_iff' (aemeasurable_erealExp_neg hh)).mp hZ
  have hae_top : ∀ᵐ x ∂ρ, h x = ⊤ := by
    filter_upwards [hρπ.ae_le hae_exp] with x hx
    simpa [EReal.exp_eq_zero_iff] using hx
  have hint_top : ∫⁻ x, h x ∂ρ = ⊤ := by
    calc ∫⁻ x, h x ∂ρ = ∫⁻ _, (⊤ : ℝ≥0∞) ∂ρ := lintegral_congr_ae hae_top
      _ = ⊤ := by simp
  rw [hint_top, add_top]

private lemma klDiv_add_lintegral_eq_ofReal_neg_log_add_klDiv_gibbsMeasureENNReal_measurable
    {ρ π : Measure Ω} [IsProbabilityMeasure ρ] [IsProbabilityMeasure π]
    {h : Ω → ℝ≥0∞} (hh : Measurable h) (hZ0 : 0 < ∫⁻ x, (-(h x : EReal)).exp ∂π) :
    klDiv ρ π + ∫⁻ x, h x ∂ρ =
      ENNReal.ofReal (-Real.log (∫⁻ x, (-(h x : EReal)).exp ∂π).toReal) +
        klDiv ρ (gibbsMeasureENNReal π h) := by
  set Z := ∫⁻ x, (-(h x : EReal)).exp ∂π
  have hZtop : Z ≠ ⊤ := lintegral_erealExp_neg_ne_top π h
  have hZ1 : Z ≤ 1 := by simpa using lintegral_erealExp_neg_le_measure_univ π h
  have : IsProbabilityMeasure (gibbsMeasureENNReal π h) :=
    isProbabilityMeasure_gibbsMeasureENNReal hZ0 hZtop
  let S : Set Ω := {x | h x ≠ ⊤}
  have hS : MeasurableSet S := (hh (measurableSet_singleton ⊤)).compl
  have hcompl_exp : ∀ x ∈ Sᶜ, (-(h x : EReal)).exp = 0 := fun x hx ↦ by
    have hxt : h x = ⊤ := by simpa [S] using hx
    simp [hxt]
  have hZ_eq_S : Z = ∫⁻ x in S, (-(h x : EReal)).exp ∂π := by
    conv_lhs => rw [show Z = ∫⁻ x, (-(h x : EReal)).exp ∂π from rfl,
      ← lintegral_add_compl (fun x ↦ (-(h x : EReal)).exp) hS]
    have hzero : ∫⁻ x in Sᶜ, (-(h x : EReal)).exp ∂π = ∫⁻ _ in Sᶜ, (0 : ℝ≥0∞) ∂π :=
      setLIntegral_congr_fun hS.compl fun x hx ↦ hcompl_exp x hx
    rw [hzero, lintegral_zero, add_zero]
  have hπS_ne : π S ≠ 0 := by
    intro h0
    have hZ0' : Z = 0 := by
      rw [hZ_eq_S, Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
    exact hZ0.ne' hZ0'
  have hπS_pos : 0 < (π S).toReal := ENNReal.toReal_pos hπS_ne (measure_ne_top π S)
  have hπS_le1 : (π S).toReal ≤ 1 := by
    have hle : π S ≤ π Set.univ := measure_mono (subset_univ S)
    rw [measure_univ] at hle
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have hG_compl : gibbsMeasureENNReal π h Sᶜ = 0 := by
    rw [gibbsMeasureENNReal_apply' π h hS.compl]
    have hzero : ∫⁻ x in Sᶜ, (-(h x : EReal)).exp / Z ∂π = ∫⁻ _ in Sᶜ, (0 : ℝ≥0∞) ∂π :=
      setLIntegral_congr_fun hS.compl fun x hx ↦ by rw [hcompl_exp x hx, ENNReal.zero_div]
    rw [hzero, lintegral_zero]
  by_cases hρπ : ρ ≪ π
  swap
  · have hρG : ¬ ρ ≪ gibbsMeasureENNReal π h :=
      fun h' ↦ hρπ (h'.trans (gibbsMeasureENNReal_absolutelyContinuous π h))
    rw [klDiv_of_not_ac hρπ, klDiv_of_not_ac hρG, top_add, add_top]
  by_cases hρSc : ρ Sᶜ = 0
  · let πS : Measure Ω := π[|S]
    have hπS_prob : IsProbabilityMeasure πS := cond_isProbabilityMeasure hπS_ne
    let f : Ω → ℝ := fun x ↦ (h x).toReal
    have hf_meas : Measurable f := hh.ennreal_toReal
    have hf0 : ∀ x, 0 ≤ f x := fun _ ↦ ENNReal.toReal_nonneg
    have hf_exp_int : Integrable (fun x ↦ Real.exp (-f x)) πS :=
      (integrable_const (1 : ℝ)).mono' (hf_meas.neg.exp.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 x)))
    have hZf_pos : 0 < ∫ x, Real.exp (-f x) ∂πS := integral_exp_pos hf_exp_int
    have hZf_ennreal : ENNReal.ofReal (∫ x, Real.exp (-f x) ∂πS) = Z / π S := by
      rw [ofReal_integral_eq_lintegral_ofReal hf_exp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      simp only [πS, ProbabilityTheory.cond, lintegral_smul_measure]
      rw [setLIntegral_congr_fun hS (fun x hx ↦ (erealExp_neg_coe_ennreal_eq_ofReal hx).symm),
        ← hZ_eq_S, smul_eq_mul, div_eq_mul_inv, mul_comm]
    have hZf_toReal : ∫ x, Real.exp (-f x) ∂πS = Z.toReal / (π S).toReal := by
      have h' := congrArg ENNReal.toReal hZf_ennreal
      rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le),
        ENNReal.toReal_div] at h'
      exact h'
    have hZf_le1 : ∫ x, Real.exp (-f x) ∂πS ≤ 1 := by
      rw [hZf_toReal, div_le_one hπS_pos]
      exact ENNReal.toReal_mono (measure_ne_top π S) (by
        rw [hZ_eq_S]
        calc ∫⁻ x in S, (-(h x : EReal)).exp ∂π
            ≤ ∫⁻ _ in S, (1 : ℝ≥0∞) ∂π :=
              setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun x _ ↦
                erealExp_neg_coe_ennreal_le_one (h x))
          _ = π S := by simp)
    have hG_eq_tilted : gibbsMeasureENNReal π h = πS.tilted (fun x ↦ -f x) := by
      ext A hA
      rw [gibbsMeasureENNReal_apply' π h hA, tilted_apply' πS _ hA]
      simp only [πS, ProbabilityTheory.cond, Measure.restrict_smul, lintegral_smul_measure,
        Measure.restrict_restrict hA]
      rw [← lintegral_indicator (hA.inter hS), ← lintegral_indicator hA]
      have hLHS_S : ∫⁻ x, A.indicator (fun x ↦ (-(h x : EReal)).exp / Z) x ∂π =
          ∫⁻ x, (A ∩ S).indicator (fun x ↦ (-(h x : EReal)).exp / Z) x ∂π := by
        refine lintegral_congr fun x ↦ ?_
        by_cases hxA : x ∈ A
        · by_cases hxS : x ∈ S
          · simp [hxA, hxS]
          · simp [hxA, hxS, hcompl_exp x hxS]
        · simp [hxA]
      have h_rhs_meas : Measurable ((A ∩ S).indicator fun a ↦
          ENNReal.ofReal (Real.exp (-f a) / ∫ x, Real.exp (-f x) ∂((π S)⁻¹ • π.restrict S))) :=
        ((hf_meas.neg.exp.div_const _).ennreal_ofReal).indicator (hA.inter hS)
      rw [hLHS_S, smul_eq_mul, ← lintegral_const_mul _ h_rhs_meas]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ A ∩ S
      · simp only [Set.indicator_of_mem hx]
        have hxS : h x ≠ ⊤ := hx.2
        have hexp_fx : ENNReal.ofReal (Real.exp (-f x)) = (-(h x : EReal)).exp := by
          dsimp only [f]
          exact (erealExp_neg_coe_ennreal_eq_ofReal hxS).symm
        change (-(h x : EReal)).exp / Z =
          (π S)⁻¹ * ENNReal.ofReal (Real.exp (-f x) / ∫ x, Real.exp (-f x) ∂πS)
        have h_inv_cancel : (π S)⁻¹ * (Z⁻¹ * π S) = Z⁻¹ := by
          rw [mul_left_comm, ENNReal.inv_mul_cancel hπS_ne (measure_ne_top π S), mul_one]
        rw [ENNReal.ofReal_div_of_pos hZf_pos, hexp_fx, hZf_ennreal,
          div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl hZ0.ne') (Or.inl hZtop), inv_inv,
          mul_left_comm ((π S)⁻¹), h_inv_cancel]
      · simp [hx]
    have hπS_wd : πS = π.withDensity (S.indicator fun _ ↦ (π S)⁻¹) := by
      ext A hA
      simp only [πS, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
        Measure.restrict_apply hA, withDensity_apply _ hA,
        ← lintegral_indicator hA]
      rw [show (fun x ↦ A.indicator (S.indicator fun _ ↦ (π S)⁻¹) x) =
          (A ∩ S).indicator (fun _ ↦ (π S)⁻¹) by
        ext x; by_cases hxA : x ∈ A <;> by_cases hxS : x ∈ S <;> simp [hxA, hxS]]
      rw [lintegral_indicator (hA.inter hS), setLIntegral_const, mul_comm]
    have hρπS : ρ ≪ πS := by
      refine Measure.AbsolutelyContinuous.mk fun A hA hπSA ↦ ?_
      simp only [πS, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
        Measure.restrict_apply hA, mul_eq_zero, ENNReal.inv_eq_zero,
        measure_ne_top π S, false_or] at hπSA
      have h1 : ρ (A ∩ S) = 0 := hρπ hπSA
      have h2 : ρ (A ∩ Sᶜ) = 0 := measure_mono_null inter_subset_right hρSc
      have hunion : A = (A ∩ S) ∪ (A ∩ Sᶜ) := (inter_union_compl A S).symm
      rw [hunion, measure_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
        (hA.inter hS.compl), h1, h2, zero_add]
    have hrn_πS : πS.rnDeriv π =ᵐ[π] S.indicator fun _ ↦ (π S)⁻¹ := by
      rw [hπS_wd]
      exact Measure.rnDeriv_withDensity π (measurable_const.indicator hS)
    have hllr_eq : llr ρ π =ᵐ[ρ] fun x ↦ llr ρ πS x - Real.log (π S).toReal := by
      have hae_S : ∀ᵐ x ∂ρ, x ∈ S := ae_iff.mpr (by
        rw [show {a | ¬a ∈ S} = Sᶜ from rfl]
        exact hρSc)
      have hchain := Measure.rnDeriv_mul_rnDeriv (μ := ρ) (ν := πS) (κ := π) hρπS
      filter_upwards [hae_S, hρπ.ae_le hchain, hρπ.ae_le hrn_πS,
        Measure.rnDeriv_pos hρπS, hρπS.ae_le (Measure.rnDeriv_lt_top ρ πS)]
        with x hxS hmul hrn hpos htop
      have hrn_val : πS.rnDeriv π x = (π S)⁻¹ := by rw [hrn, Set.indicator_of_mem hxS]
      have hρπ_val : ρ.rnDeriv π x = ρ.rnDeriv πS x * (π S)⁻¹ := by
        rw [← hmul, Pi.mul_apply, hrn_val]
      have h_pos_real : 0 < (ρ.rnDeriv πS x).toReal := ENNReal.toReal_pos hpos.ne' htop.ne
      change Real.log (ρ.rnDeriv π x).toReal =
        Real.log (ρ.rnDeriv πS x).toReal - Real.log (π S).toReal
      rw [hρπ_val, ENNReal.toReal_mul, ENNReal.toReal_inv,
        Real.log_mul h_pos_real.ne' (inv_ne_zero hπS_pos.ne'), Real.log_inv]
      ring
    have hkl_split : klDiv ρ π = klDiv ρ πS + ENNReal.ofReal (-Real.log (π S).toReal) := by
      have hneg_log_nn : 0 ≤ -Real.log (π S).toReal :=
        neg_nonneg.mpr (Real.log_nonpos hπS_pos.le hπS_le1)
      by_cases hintS : Integrable (llr ρ πS) ρ
      · have hintπ : Integrable (llr ρ π) ρ :=
          (integrable_congr hllr_eq).mpr (hintS.sub (integrable_const _))
        rw [klDiv_of_ac_of_integrable hρπ hintπ, klDiv_of_ac_of_integrable hρπS hintS,
          ← ENNReal.ofReal_add (integral_llr_add_sub_measure_univ_nonneg hρπS hintS) hneg_log_nn,
          integral_congr_ae hllr_eq, integral_sub hintS (integrable_const _),
          integral_const, probReal_univ, smul_eq_mul, one_mul]
        congr 1; simp only [probReal_univ, add_sub_cancel_right]; ring
      · have hintπ : ¬ Integrable (llr ρ π) ρ := fun hπ ↦
          hintS (((integrable_congr hllr_eq).mp hπ).add (integrable_const _) |>.congr
            (ae_of_all _ fun x ↦ by rw [Pi.add_apply]; ring))
        rw [klDiv_of_not_integrable hintπ, klDiv_of_not_integrable hintS, top_add]
    have htau := TauCeti.klDiv_tilted_neg_add_ofReal_neg_log (μ := ρ) (ν := πS)
      hf_meas.aemeasurable (ae_of_all _ hf0)
    rw [← hG_eq_tilted] at htau
    have h_f_eq_h : ∫⁻ x, ENNReal.ofReal (f x) ∂ρ = ∫⁻ x, h x ∂ρ := by
      have hae_S : ∀ᵐ x ∂ρ, x ∈ S := ae_iff.mpr (by
        rw [show {a | ¬a ∈ S} = Sᶜ from rfl]
        exact hρSc)
      refine lintegral_congr_ae (hae_S.mono fun x hxS ↦ ?_)
      exact ENNReal.ofReal_toReal hxS
    have hlog_add : ENNReal.ofReal (-Real.log (∫ x, Real.exp (-f x) ∂πS)) +
        ENNReal.ofReal (-Real.log (π S).toReal) = ENNReal.ofReal (-Real.log Z.toReal) := by
      rw [← ENNReal.ofReal_add (neg_nonneg.mpr (Real.log_nonpos hZf_pos.le hZf_le1))
        (neg_nonneg.mpr (Real.log_nonpos hπS_pos.le hπS_le1)), hZf_toReal]
      have hZ_pos_real : 0 < Z.toReal := ENNReal.toReal_pos hZ0.ne' hZtop
      rw [Real.log_div hZ_pos_real.ne' hπS_pos.ne']
      congr 1; ring
    calc klDiv ρ π + ∫⁻ x, h x ∂ρ
        = (klDiv ρ πS + ENNReal.ofReal (-Real.log (π S).toReal)) +
            ∫⁻ x, ENNReal.ofReal (f x) ∂ρ := by rw [hkl_split, h_f_eq_h]
      _ = (∫⁻ x, ENNReal.ofReal (f x) ∂ρ + klDiv ρ πS) +
            ENNReal.ofReal (-Real.log (π S).toReal) := by ac_rfl
      _ = (klDiv ρ (gibbsMeasureENNReal π h) +
            ENNReal.ofReal (-Real.log (∫ x, Real.exp (-f x) ∂πS))) +
            ENNReal.ofReal (-Real.log (π S).toReal) := by rw [htau]
      _ = ENNReal.ofReal (-Real.log Z.toReal) + klDiv ρ (gibbsMeasureENNReal π h) := by
          rw [add_assoc, hlog_add, add_comm]
  · have hρG : ¬ ρ ≪ gibbsMeasureENNReal π h := fun h' ↦ hρSc (h' hG_compl)
    have h_int_top : ∫⁻ x, h x ∂ρ = ⊤ := by
      have h_ge : ∫⁻ x in Sᶜ, (⊤ : ℝ≥0∞) ∂ρ ≤ ∫⁻ x, h x ∂ρ := by
        calc ∫⁻ x in Sᶜ, (⊤ : ℝ≥0∞) ∂ρ
            = ∫⁻ x in Sᶜ, h x ∂ρ := setLIntegral_congr_fun hS.compl fun x hx ↦ by
              have hxt : h x = ⊤ := by simpa [S] using hx
              simp [hxt]
          _ ≤ ∫⁻ x, h x ∂ρ := setLIntegral_le_lintegral _ _
      rw [setLIntegral_const, ENNReal.top_mul hρSc] at h_ge
      exact top_unique h_ge
    rw [h_int_top, add_top, klDiv_of_not_ac hρG, add_top]

/-- **Unconditional extended Gibbs variational identity in `ℝ≥0∞`**: for probability measures `ρ`
and `π`, any `π`-a.e. measurable potential `h : Ω → ℝ≥0∞` with
`0 < Z = ∫⁻ x, (-(h x : EReal)).exp ∂π`,
`klDiv ρ π + ∫⁻ x, h x ∂ρ =`
`ENNReal.ofReal (-Real.log Z.toReal) + klDiv ρ (gibbsMeasureENNReal π h)`. -/
theorem klDiv_add_lintegral_eq_ofReal_neg_log_add_klDiv_gibbsMeasureENNReal
    {ρ π : Measure Ω} [IsProbabilityMeasure ρ] [IsProbabilityMeasure π]
    {h : Ω → ℝ≥0∞} (hh : AEMeasurable h π)
    (hZ0 : 0 < ∫⁻ x, (-(h x : EReal)).exp ∂π) :
    klDiv ρ π + ∫⁻ x, h x ∂ρ =
      ENNReal.ofReal (-Real.log (∫⁻ x, (-(h x : EReal)).exp ∂π).toReal) +
        klDiv ρ (gibbsMeasureENNReal π h) := by
  let h' : Ω → ℝ≥0∞ := hh.mk h
  have h_ae : h =ᵐ[π] h' := hh.ae_eq_mk
  have hZ_eq : ∫⁻ x, (-(h x : EReal)).exp ∂π = ∫⁻ x, (-(h' x : EReal)).exp ∂π :=
    lintegral_congr_ae (h_ae.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hG_eq : gibbsMeasureENNReal π h = gibbsMeasureENNReal π h' :=
    gibbsMeasureENNReal_congr_ae h_ae
  by_cases hρπ : ρ ≪ π
  · have h_lint_eq : ∫⁻ x, h x ∂ρ = ∫⁻ x, h' x ∂ρ := lintegral_congr_ae (hρπ.ae_le h_ae)
    rw [h_lint_eq, hZ_eq, hG_eq]
    exact klDiv_add_lintegral_eq_ofReal_neg_log_add_klDiv_gibbsMeasureENNReal_measurable
      hh.measurable_mk (hZ_eq ▸ hZ0)
  · have hρG : ¬ ρ ≪ gibbsMeasureENNReal π h :=
      fun h0 ↦ hρπ (h0.trans (gibbsMeasureENNReal_absolutelyContinuous π h))
    rw [klDiv_of_not_ac hρπ, klDiv_of_not_ac hρG, top_add, add_top]

/-- **Extended-nonnegative Gibbs variational principle**: for any probability measure `π` and
`π`-a.e. measurable `h : Ω → ℝ≥0∞` with `0 < Z`, the infimum of `klDiv ρ π + ∫⁻ x, h x ∂ρ` over
probability measures `ρ` is `ENNReal.ofReal (-Real.log Z.toReal)` and is attained at
`gibbsMeasureENNReal π h`. -/
theorem iInf_klDiv_add_lintegral_eq_ofReal_neg_log {π : Measure Ω} [IsProbabilityMeasure π]
    {h : Ω → ℝ≥0∞} (hh : AEMeasurable h π) (hZ0 : 0 < ∫⁻ x, (-(h x : EReal)).exp ∂π) :
    (⨅ ρ : ProbabilityMeasure Ω,
        (klDiv (ρ : Measure Ω) π + ∫⁻ x, h x ∂(ρ : Measure Ω))) =
      ENNReal.ofReal (-Real.log (∫⁻ x, (-(h x : EReal)).exp ∂π).toReal) := by
  have hZtop : ∫⁻ x, (-(h x : EReal)).exp ∂π ≠ ⊤ := lintegral_erealExp_neg_ne_top π h
  have hprob : IsProbabilityMeasure (gibbsMeasureENNReal π h) :=
    isProbabilityMeasure_gibbsMeasureENNReal hZ0 hZtop
  refine le_antisymm ?_ (le_iInf fun ρ ↦ ?_)
  · refine (iInf_le _ ((gibbsMeasureENNReal π h).toProbabilityMeasure)).trans_eq ?_
    rw [Measure.coe_toProbabilityMeasure,
      klDiv_add_lintegral_eq_ofReal_neg_log_add_klDiv_gibbsMeasureENNReal hh hZ0,
      klDiv_self, add_zero]
  · rw [klDiv_add_lintegral_eq_ofReal_neg_log_add_klDiv_gibbsMeasureENNReal hh hZ0]
    exact le_self_add

end ENNRealGibbs

/-! ### Extended-real Gibbs measures, lower-bounded integrals, and variational principle -/

section ERealGibbs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The **extended-real Gibbs measure** associated with reference measure `π` and potential
`h : Ω → EReal`, defined as `π.withDensity (fun x ↦ (-h x).exp / ∫⁻ y, (-h y).exp ∂π)`.
Intended for potentials with `∀ x, h x ≠ ⊥` (i.e., `WithTop ℝ`-valued potentials in `EReal`). -/
noncomputable def gibbsMeasureWithTop (π : Measure Ω) (h : Ω → EReal) : Measure Ω :=
  π.withDensity fun x ↦ (-h x).exp / ∫⁻ y, (-h y).exp ∂π

/-- Definitional unfolding of `InformationTheory.gibbsMeasureWithTop`. -/
theorem gibbsMeasureWithTop_def (π : Measure Ω) (h : Ω → EReal) :
    gibbsMeasureWithTop π h = π.withDensity fun x ↦ (-h x).exp / ∫⁻ y, (-h y).exp ∂π := by
  rfl

/-- The extended-real Gibbs measure of the zero measure is `0`. -/
@[simp, grind =]
theorem gibbsMeasureWithTop_zero_measure (h : Ω → EReal) :
    gibbsMeasureWithTop (0 : Measure Ω) h = 0 := by
  simp [gibbsMeasureWithTop_def]

/-- The extended-real Gibbs measure of the zero potential under a probability measure `π` equals
`π`. -/
@[simp, grind =]
theorem gibbsMeasureWithTop_zero_fun (π : Measure Ω) [IsProbabilityMeasure π] :
    gibbsMeasureWithTop π 0 = π := by
  simp [gibbsMeasureWithTop_def]

/-- The extended-real Gibbs measure of a finite real constant potential under a probability measure
`π` equals `π`. -/
theorem gibbsMeasureWithTop_const (π : Measure Ω) [IsProbabilityMeasure π] (c : ℝ) :
    gibbsMeasureWithTop π (fun _ ↦ (c : EReal)) = π := by
  have hpos : (-(c : EReal)).exp ≠ 0 := by rw [← EReal.coe_neg]; exact (EReal.zero_lt_exp_iff.mpr
    (EReal.bot_lt_coe _)).ne'
  have htop : (-(c : EReal)).exp ≠ ⊤ := by rw [← EReal.coe_neg]; exact (EReal.exp_lt_top_iff.mpr
    (EReal.coe_lt_top _)).ne
  rw [gibbsMeasureWithTop_def, lintegral_const, measure_univ, mul_one,
    ENNReal.div_self hpos htop]
  exact withDensity_one

/-- The extended-real Gibbs measure of the constant `⊤` potential is `0`. -/
@[simp, grind =]
theorem gibbsMeasureWithTop_top (π : Measure Ω) :
    gibbsMeasureWithTop π (fun _ ↦ ⊤) = 0 := by
  simp [gibbsMeasureWithTop_def]

/-- `gibbsMeasureWithTop` coincides with `gibbsMeasureENNReal` on `ℝ≥0∞`-valued potentials. -/
theorem gibbsMeasureWithTop_coe_ennreal (π : Measure Ω) (h : Ω → ℝ≥0∞) :
    gibbsMeasureWithTop π (fun x ↦ (h x : EReal)) = gibbsMeasureENNReal π h := by
  rw [gibbsMeasureWithTop_def, gibbsMeasureENNReal_def]

/-- `gibbsMeasureWithTop π h` depends on `h` only up to `π`-almost everywhere equality. -/
theorem gibbsMeasureWithTop_congr_ae {π : Measure Ω} {h₁ h₂ : Ω → EReal} (h : h₁ =ᵐ[π] h₂) :
    gibbsMeasureWithTop π h₁ = gibbsMeasureWithTop π h₂ := by
  have hZ : ∫⁻ y, (-h₁ y).exp ∂π = ∫⁻ y, (-h₂ y).exp ∂π :=
    lintegral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])
  rw [gibbsMeasureWithTop_def, gibbsMeasureWithTop_def]
  refine withDensity_congr_ae (h.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, hZ]

/-- Every extended-real Gibbs measure is absolutely continuous with respect to `π`. -/
theorem gibbsMeasureWithTop_absolutelyContinuous (π : Measure Ω) (h : Ω → EReal) :
    gibbsMeasureWithTop π h ≪ π :=
  withDensity_absolutelyContinuous _ _

/-- Evaluation of `gibbsMeasureWithTop π h` on a measurable set. -/
theorem gibbsMeasureWithTop_apply' (π : Measure Ω) (h : Ω → EReal) {s : Set Ω}
    (hs : MeasurableSet s) :
    gibbsMeasureWithTop π h s =
      ∫⁻ x in s, (-h x).exp / ∫⁻ y, (-h y).exp ∂π ∂π := by
  rw [gibbsMeasureWithTop_def, withDensity_apply _ hs]

/-- Evaluation of `gibbsMeasureWithTop π h` on an arbitrary set when `π` is `s`-finite. -/
theorem gibbsMeasureWithTop_apply (π : Measure Ω) [SFinite π] (h : Ω → EReal) (s : Set Ω) :
    gibbsMeasureWithTop π h s =
      ∫⁻ x in s, (-h x).exp / ∫⁻ y, (-h y).exp ∂π ∂π := by
  rw [gibbsMeasureWithTop_def, withDensity_apply' _ s]

/-- When `0 < Z` and `Z < ⊤`, `gibbsMeasureWithTop π h` is a probability measure. -/
theorem isProbabilityMeasure_gibbsMeasureWithTop {π : Measure Ω} {h : Ω → EReal}
    (hZ0 : 0 < ∫⁻ x, (-h x).exp ∂π) (hZtop : ∫⁻ x, (-h x).exp ∂π < ⊤) :
    IsProbabilityMeasure (gibbsMeasureWithTop π h) := by
  refine ⟨?_⟩
  rw [gibbsMeasureWithTop_apply' _ _ MeasurableSet.univ, setLIntegral_univ]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hZ0.ne'),
    ENNReal.mul_inv_cancel hZ0.ne' hZtop.ne]

/-- The **lower-bounded extended-real integral** of `f : Ω → EReal` at threshold `η : ℝ` against
a measure `ρ`:
`lowerBoundedEIntegral ρ f η =`
`(∫⁻ x, (max (f x) (η : EReal) - (η : EReal)).toENNReal ∂ρ : EReal) + (η : EReal)`.
Intended for probability measures `ρ`, where adding the unscaled offset `(η : EReal)` matches the
extended integral of `max (f x) η` and avoids Bochner `0`-junk values when `f` fails to be
integrable. -/
noncomputable def lowerBoundedEIntegral (ρ : Measure Ω) (f : Ω → EReal) (η : ℝ) : EReal :=
  (∫⁻ x, (max (f x) (η : EReal) - (η : EReal)).toENNReal ∂ρ : EReal) + (η : EReal)

/-- Definitional unfolding of `InformationTheory.lowerBoundedEIntegral`. -/
theorem lowerBoundedEIntegral_def (ρ : Measure Ω) (f : Ω → EReal) (η : ℝ) :
    lowerBoundedEIntegral ρ f η =
      (∫⁻ x, (max (f x) (η : EReal) - (η : EReal)).toENNReal ∂ρ : EReal) + (η : EReal) := by
  rfl

/-- `lowerBoundedEIntegral` never takes the value `⊥`. -/
theorem lowerBoundedEIntegral_ne_bot (ρ : Measure Ω) (f : Ω → EReal) (η : ℝ) :
    lowerBoundedEIntegral ρ f η ≠ ⊥ := by
  rw [lowerBoundedEIntegral_def]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ennreal_ne_bot _, EReal.coe_ne_bot η⟩

/-- Lower bound on `lowerBoundedEIntegral ρ f η` by `(η : EReal)`. -/
theorem coe_le_lowerBoundedEIntegral (ρ : Measure Ω) (f : Ω → EReal) (η : ℝ) :
    (η : EReal) ≤ lowerBoundedEIntegral ρ f η := by
  rw [lowerBoundedEIntegral_def]
  exact le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)

/-- Evaluation of `lowerBoundedEIntegral` on a constant `⊤` potential under a nonzero measure. -/
@[simp, grind =]
theorem lowerBoundedEIntegral_top (ρ : Measure Ω) [NeZero ρ] (η : ℝ) :
    lowerBoundedEIntegral ρ (fun _ ↦ ⊤) η = ⊤ := by
  rw [lowerBoundedEIntegral_def]
  have h1 : (fun _ : Ω ↦ (max (⊤ : EReal) (η : EReal) - (η : EReal)).toENNReal) =
      fun _ ↦ (⊤ : ℝ≥0∞) := by
    ext _; simp
  rw [h1, lintegral_const, ENNReal.top_mul (NeZero.ne (ρ Set.univ))]
  simp

/-- Evaluation of `lowerBoundedEIntegral` on a real constant under a probability measure. -/
theorem lowerBoundedEIntegral_const (ρ : Measure Ω) [IsProbabilityMeasure ρ] (c η : ℝ) :
    lowerBoundedEIntegral ρ (fun _ ↦ (c : EReal)) η = ((max c η : ℝ) : EReal) := by
  rw [lowerBoundedEIntegral_def]
  have h1 :
      (max (c : EReal) (η : EReal) - (η : EReal)).toENNReal = ENNReal.ofReal (max c η - η) := by
    rw [← coe_max_real_ereal, ← EReal.coe_sub, EReal.real_coe_toENNReal]
  rw [h1, lintegral_const, measure_univ, mul_one, EReal.coe_ennreal_ofReal,
    max_eq_left (sub_nonneg.mpr (le_max_right c η)), ← EReal.coe_add]
  congr 1; ring

/-- Evaluation of `lowerBoundedEIntegral` on the zero potential under a probability measure. -/
@[simp, grind =]
theorem lowerBoundedEIntegral_zero (ρ : Measure Ω) [IsProbabilityMeasure ρ] (η : ℝ) :
    lowerBoundedEIntegral ρ 0 η = ((max (0 : ℝ) η : ℝ) : EReal) :=
  lowerBoundedEIntegral_const ρ 0 η

/-- Congruence of `lowerBoundedEIntegral` under `ρ`-almost everywhere equality. -/
theorem lowerBoundedEIntegral_congr_ae {ρ : Measure Ω} {f₁ f₂ : Ω → EReal}
    (h : f₁ =ᵐ[ρ] f₂) (η : ℝ) :
    lowerBoundedEIntegral ρ f₁ η = lowerBoundedEIntegral ρ f₂ η := by
  rw [lowerBoundedEIntegral_def, lowerBoundedEIntegral_def]
  congr 2
  exact lintegral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Monotonicity of `lowerBoundedEIntegral` in the integrand. -/
theorem lowerBoundedEIntegral_mono {ρ : Measure Ω} {f₁ f₂ : Ω → EReal}
    (h : f₁ ≤ᵐ[ρ] f₂) (η : ℝ) :
    lowerBoundedEIntegral ρ f₁ η ≤ lowerBoundedEIntegral ρ f₂ η := by
  rw [lowerBoundedEIntegral_def, lowerBoundedEIntegral_def]
  refine add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_) le_rfl
  refine lintegral_mono_ae (h.mono fun x hx ↦ EReal.toENNReal_le_toENNReal ?_)
  exact EReal.sub_le_sub (max_le_max hx le_rfl) le_rfl

/-- Monotonicity of `lowerBoundedEIntegral ρ f η` in the truncation threshold `η` for a
probability measure `ρ`. -/
theorem lowerBoundedEIntegral_mono_threshold (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (f : Ω → EReal) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    lowerBoundedEIntegral ρ f η₁ ≤ lowerBoundedEIntegral ρ f η₂ := by
  have hpt : ∀ x : Ω,
      (max (f x) (η₁ : EReal) - (η₁ : EReal)).toENNReal ≤
        (max (f x) (η₂ : EReal) - (η₂ : EReal)).toENNReal + ENNReal.ofReal (η₂ - η₁) := fun x ↦ by
    rw [← EReal.real_coe_toENNReal (η₂ - η₁), ← EReal.toENNReal_add]
    · refine EReal.toENNReal_le_toENNReal ?_
      rw [EReal.sub_coe_add_eq_add_sub]
      induction f x using EReal.rec with
      | bot =>
        simp only [max_eq_right bot_le]
        rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
      | top =>
        rw [max_eq_left le_top, max_eq_left le_top, EReal.top_sub_coe, EReal.top_add_coe,
          EReal.top_sub_coe]
      | coe r =>
        rw [← coe_max_real_ereal, ← coe_max_real_ereal, ← EReal.coe_sub, ← EReal.coe_add,
          ← EReal.coe_sub, EReal.coe_le_coe_iff]
        rcases le_total r η₂ with hr2 | hr2
        · rw [max_eq_right hr2]; linarith [le_max_right r η₁, max_le (hr2.trans (le_refl _)) hη]
        · rw [max_eq_left (hη.trans hr2), max_eq_left hr2]; linarith
    · exact ereal_sub_nonneg (le_max_right _ _) (.inr (EReal.coe_ne_bot _))
        (.inr (EReal.coe_ne_top _))
    · exact EReal.coe_nonneg.mpr (sub_nonneg.mpr hη)
  have hint_le : ∫⁻ x, (max (f x) (η₁ : EReal) - (η₁ : EReal)).toENNReal ∂ρ ≤
      ∫⁻ x, (max (f x) (η₂ : EReal) - (η₂ : EReal)).toENNReal ∂ρ + ENNReal.ofReal (η₂ - η₁) := by
    calc ∫⁻ x, (max (f x) (η₁ : EReal) - (η₁ : EReal)).toENNReal ∂ρ
        ≤ ∫⁻ x, ((max (f x) (η₂ : EReal) - (η₂ : EReal)).toENNReal +
            ENNReal.ofReal (η₂ - η₁)) ∂ρ := lintegral_mono hpt
      _ = ∫⁻ x, (max (f x) (η₂ : EReal) - (η₂ : EReal)).toENNReal ∂ρ +
            ENNReal.ofReal (η₂ - η₁) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  calc lowerBoundedEIntegral ρ f η₁
      = (∫⁻ x, (max (f x) (η₁ : EReal) - (η₁ : EReal)).toENNReal ∂ρ : EReal) + (η₁ : EReal) := rfl
    _ ≤ ((∫⁻ x, (max (f x) (η₂ : EReal) - (η₂ : EReal)).toENNReal ∂ρ +
            ENNReal.ofReal (η₂ - η₁) : ℝ≥0∞) : EReal) + (η₁ : EReal) :=
        add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hint_le) le_rfl
    _ = lowerBoundedEIntegral ρ f η₂ := by
        rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left (sub_nonneg.mpr hη),
          add_assoc, ← EReal.coe_add, sub_add_cancel]
        rfl

private lemma lowerBoundedEIntegral_eq_integral_max {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {f : Ω → EReal} (hae : ∀ᵐ x ∂ρ, f x ≠ ⊥ ∧ f x ≠ ⊤) {φ : Ω → ℝ}
    (hφ : ∀ᵐ x ∂ρ, f x = (φ x : EReal)) (hφ_int : Integrable φ ρ) (η : ℝ) :
    lowerBoundedEIntegral ρ f η = ((∫ x, max (φ x) η ∂ρ : ℝ) : EReal) := by
  have hint_max : Integrable (fun x ↦ max (φ x) η - η) ρ :=
    (hφ_int.sup (integrable_const η)).sub (integrable_const η)
  have h_ae_eq : (fun x ↦ (max (f x) (η : EReal) - (η : EReal)).toENNReal) =ᵐ[ρ]
      fun x ↦ ENNReal.ofReal (max (φ x) η - η) := by
    filter_upwards [hae, hφ] with x _ hxφ
    rw [hxφ, ← coe_max_real_ereal, ← EReal.coe_sub, EReal.real_coe_toENNReal]
  have h_sub : ∫ x, (max (φ x) η - η) ∂ρ = ∫ x, max (φ x) η ∂ρ - η := by
    have := integral_sub (f := fun x ↦ max (φ x) η) (g := fun _ ↦ η)
      (hφ_int.sup (integrable_const η)) (integrable_const η)
    simpa [integral_const, probReal_univ, smul_eq_mul] using this
  have h_nn : 0 ≤ ∫ x, max (φ x) η ∂ρ - η :=
    sub_nonneg.mpr (by
      simpa [integral_const, probReal_univ, smul_eq_mul] using
        integral_mono (integrable_const η) (hφ_int.sup (integrable_const η))
          fun _ ↦ le_max_right _ _)
  rw [lowerBoundedEIntegral_def, lintegral_congr_ae h_ae_eq,
    ← ofReal_integral_eq_lintegral_ofReal hint_max
      (ae_of_all _ fun _ ↦ sub_nonneg.mpr (le_max_right _ _)),
    EReal.coe_ennreal_ofReal, h_sub, max_eq_left h_nn, ← EReal.coe_add, sub_add_cancel]

private lemma ac_and_llr_gibbsMeasureWithTop {ρ π : Measure Ω} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure π] {h : Ω → EReal} (hh : Measurable h) (hbot : ∀ x, h x ≠ ⊥)
    (hZ0 : 0 < ∫⁻ x, (-h x).exp ∂π) (hZtop : ∫⁻ x, (-h x).exp ∂π < ⊤)
    (hργ : ρ ≪ gibbsMeasureWithTop π h) :
    ρ {x | h x ≠ ⊤}ᶜ = 0 ∧
      llr ρ (gibbsMeasureWithTop π h) =ᵐ[ρ]
        fun x ↦ llr ρ π x + (h x).toReal + Real.log (∫⁻ y, (-h y).exp ∂π).toReal := by
  set Z := ∫⁻ x, (-h x).exp ∂π
  set γ : Measure Ω := gibbsMeasureWithTop π h
  have hγ_prob : IsProbabilityMeasure γ := isProbabilityMeasure_gibbsMeasureWithTop hZ0 hZtop
  let S : Set Ω := {x | h x ≠ ⊤}
  have hS : MeasurableSet S := (hh (measurableSet_singleton ⊤)).compl
  have hG_Sc : γ Sᶜ = 0 := by
    rw [gibbsMeasureWithTop_apply' π h hS.compl]
    have hzero : ∫⁻ x in Sᶜ, (-h x).exp / Z ∂π = ∫⁻ _ in Sᶜ, (0 : ℝ≥0∞) ∂π :=
      setLIntegral_congr_fun hS.compl fun x hx ↦ by
        have hxt : h x = ⊤ := by simpa [S] using hx
        rw [hxt, EReal.neg_top, EReal.exp_bot, ENNReal.zero_div]
    rw [hzero, lintegral_zero]
  have hρSc : ρ Sᶜ = 0 := hργ hG_Sc
  refine ⟨hρSc, ?_⟩
  have hρπ : ρ ≪ π := hργ.trans (gibbsMeasureWithTop_absolutelyContinuous π h)
  have hae_S : ∀ᵐ x ∂ρ, x ∈ S := ae_iff.mpr (by rw [show {a | ¬a ∈ S} = Sᶜ from rfl]; exact hρSc)
  have hrn_γπ : γ.rnDeriv π =ᵐ[π] fun x ↦ (-h x).exp / Z :=
    Measure.rnDeriv_withDensity π
      ((measurable_erealExp.comp (measurable_erealNeg.comp hh)).div_const _)
  have hchain := Measure.rnDeriv_mul_rnDeriv (μ := ρ) (ν := γ) (κ := π) hργ
  filter_upwards [hae_S, hρπ.ae_le hchain, hρπ.ae_le hrn_γπ,
    Measure.rnDeriv_pos hρπ, hρπ.ae_le (Measure.rnDeriv_lt_top ρ π),
    Measure.rnDeriv_pos hργ, hργ.ae_le (Measure.rnDeriv_lt_top ρ γ)]
    with x hxS hmul hrn hρπ_pos hρπ_top hργ_pos hργ_top
  have hZpos : 0 < Z.toReal := ENNReal.toReal_pos hZ0.ne' hZtop.ne
  have hx_eq : (-h x).exp / Z = ENNReal.ofReal (Real.exp (-(h x).toReal) / Z.toReal) := by
    rw [erealExp_neg_eq_ofReal (hbot x) hxS, ENNReal.ofReal_div_of_pos hZpos,
      ENNReal.ofReal_toReal hZtop.ne]
  have hmul_val : ρ.rnDeriv π x =
      ρ.rnDeriv γ x * ENNReal.ofReal (Real.exp (-(h x).toReal) / Z.toReal) := by
    rw [← hmul, Pi.mul_apply, hrn, hx_eq]
  have hr2 : 0 < (ρ.rnDeriv γ x).toReal := ENNReal.toReal_pos hργ_pos.ne' hργ_top.ne
  have hdiv_pos : 0 < Real.exp (-(h x).toReal) / Z.toReal := div_pos (Real.exp_pos _) hZpos
  have hlog := congrArg Real.log (congrArg ENNReal.toReal hmul_val)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hdiv_pos.le,
    Real.log_mul hr2.ne' hdiv_pos.ne', Real.log_div (Real.exp_pos _).ne' hZpos.ne',
    Real.log_exp] at hlog
  change Real.log (ρ.rnDeriv γ x).toReal =
    Real.log (ρ.rnDeriv π x).toReal + (h x).toReal + Real.log Z.toReal
  linarith

private lemma ac_gibbsMeasureWithTop_of_ac {ρ π : Measure Ω} {h : Ω → EReal}
    (hh : Measurable h) (hbot : ∀ x, h x ≠ ⊥) (hZtop : ∫⁻ x, (-h x).exp ∂π < ⊤)
    (hρπ : ρ ≪ π) (hSc : ρ {x | h x ≠ ⊤}ᶜ = 0) :
    ρ ≪ gibbsMeasureWithTop π h := by
  let S : Set Ω := {x | h x ≠ ⊤}
  have hS : MeasurableSet S := (hh (measurableSet_singleton ⊤)).compl
  refine Measure.AbsolutelyContinuous.mk fun A hA hγA ↦ ?_
  rw [gibbsMeasureWithTop_apply' π h hA] at hγA
  have h_ae_zero : ∀ᵐ x ∂(π.restrict A), (-h x).exp / ∫⁻ y, (-h y).exp ∂π = 0 :=
    (lintegral_eq_zero_iff
      ((measurable_erealExp.comp (measurable_erealNeg.comp hh)).div_const _)).mp hγA
  have h_AS_zero : π (A ∩ S) = 0 := by
    have h_restrict := (ae_restrict_iff' hA).mp h_ae_zero
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h_restrict] with x hx ⟨hxA, hxS⟩
    have hpos : 0 < (-h x).exp := EReal.zero_lt_exp_iff.mpr (by
      rw [← EReal.coe_toReal hxS (hbot x), ← EReal.coe_neg]
      exact EReal.bot_lt_coe _)
    exact (ENNReal.div_pos hpos.ne' hZtop.ne).ne' (hx hxA)
  have h1 : ρ (A ∩ S) = 0 := hρπ h_AS_zero
  have h2 : ρ (A ∩ Sᶜ) = 0 := measure_mono_null inter_subset_right hSc
  rw [(inter_union_compl A S).symm,
    measure_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
      (hA.inter hS.compl), h1, h2, zero_add]

private lemma integrable_max_neg_of_klDiv_ne_top {ρ π : Measure Ω} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure π] {h : Ω → EReal} (hh : Measurable h) (hbot : ∀ x, h x ≠ ⊥)
    (hZ0 : 0 < ∫⁻ x, (-h x).exp ∂π) (hZtop : ∫⁻ x, (-h x).exp ∂π < ⊤)
    (hkl : klDiv ρ π ≠ ⊤) (hSc : ρ {x | h x ≠ ⊤}ᶜ = 0) :
    Integrable (fun x ↦ max (-(h x).toReal) 0) ρ := by
  set γ : Measure Ω := gibbsMeasureWithTop π h
  have hγ_prob : IsProbabilityMeasure γ := isProbabilityMeasure_gibbsMeasureWithTop hZ0 hZtop
  obtain ⟨hρπ, hllrπ⟩ := klDiv_ne_top_iff.mp hkl
  have hργ : ρ ≪ γ := ac_gibbsMeasureWithTop_of_ac hh hbot hZtop hρπ hSc
  have hllr_eq := (ac_and_llr_gibbsMeasureWithTop hh hbot hZ0 hZtop hργ).2
  have hneg_bd : ∀ᵐ x ∂ρ, -(h x).toReal ≤
      llr ρ π x + Real.log (∫⁻ y, (-h y).exp ∂π).toReal - 1 + (γ.rnDeriv ρ x).toReal := by
    filter_upwards [hllr_eq, Measure.inv_rnDeriv hργ, Measure.rnDeriv_pos hργ,
      hργ.ae_le (Measure.rnDeriv_lt_top ρ γ)] with x hx hinv hpos hlt
    have h1 := Real.one_sub_inv_le_log_of_pos (ENNReal.toReal_pos hpos.ne' hlt.ne)
    have hinv_x : (ρ.rnDeriv γ x)⁻¹ = γ.rnDeriv ρ x := hinv
    rw [← ENNReal.toReal_inv, hinv_x] at h1
    change 1 - (γ.rnDeriv ρ x).toReal ≤ llr ρ γ x at h1
    linarith
  have hdom : Integrable (fun x ↦
      max (llr ρ π x + Real.log (∫⁻ y, (-h y).exp ∂π).toReal - 1 +
        (γ.rnDeriv ρ x).toReal) 0) ρ :=
    (((hllrπ.add (integrable_const _)).sub (integrable_const _)).add
      (Measure.integrable_toReal_rnDeriv (μ := γ) (ν := ρ))).sup (integrable_const 0)
  exact hdom.mono' ((hh.ereal_toReal.neg.sup measurable_const).aestronglyMeasurable)
    (hneg_bd.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le_max hx le_rfl)

/-- **Extended-real Gibbs variational identity for a single measure**: when `0 < Z < ⊤` and either
`klDiv ρ π ≠ ⊤` or `max (-(h x).toReal) 0` is `ρ`-integrable,
`⨅ η : ℤ, ((klDiv ρ π : EReal) + lowerBoundedEIntegral ρ h η) =`
`((-Real.log Z.toReal : ℝ) : EReal) + (klDiv ρ (gibbsMeasureWithTop π h) : EReal)`. -/
theorem iInf_klDiv_add_lowerBoundedEIntegral_eq_neg_log_add_klDiv {ρ π : Measure Ω}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure π] {h : Ω → EReal}
    (hh : Measurable h) (hbot : ∀ x, h x ≠ ⊥)
    (hZ0 : 0 < ∫⁻ x, (-h x).exp ∂π) (hZtop : ∫⁻ x, (-h x).exp ∂π < ⊤)
    (hcond : klDiv ρ π ≠ ⊤ ∨ Integrable (fun x ↦ max (-(h x).toReal) 0) ρ) :
    (⨅ η : ℤ, ((klDiv ρ π : EReal) + lowerBoundedEIntegral ρ h η)) =
      ((-Real.log (∫⁻ x, (-h x).exp ∂π).toReal : ℝ) : EReal) +
        (klDiv ρ (gibbsMeasureWithTop π h) : EReal) := by
  set Z := ∫⁻ x, (-h x).exp ∂π
  set γ : Measure Ω := gibbsMeasureWithTop π h
  have hγ_prob : IsProbabilityMeasure γ := isProbabilityMeasure_gibbsMeasureWithTop hZ0 hZtop
  let S : Set Ω := {x | h x ≠ ⊤}
  have hS : MeasurableSet S := (hh (measurableSet_singleton ⊤)).compl
  have hG_Sc : γ Sᶜ = 0 := by
    rw [gibbsMeasureWithTop_apply' π h hS.compl]
    have hzero : ∫⁻ x in Sᶜ, (-h x).exp / Z ∂π = ∫⁻ _ in Sᶜ, (0 : ℝ≥0∞) ∂π :=
      setLIntegral_congr_fun hS.compl fun x hx ↦ by
        have hxt : h x = ⊤ := by simpa [S] using hx
        rw [hxt, EReal.neg_top, EReal.exp_bot, ENNReal.zero_div]
    rw [hzero, lintegral_zero]
  by_cases hkl : klDiv ρ π = ⊤
  · have hint_neg : Integrable (fun x ↦ max (-(h x).toReal) 0) ρ :=
      hcond.resolve_left (not_not.mpr hkl)
    have hLHS : (⨅ η : ℤ, ((klDiv ρ π : EReal) + lowerBoundedEIntegral ρ h η)) = ⊤ := by
      have h_eq : ∀ η : ℤ, (klDiv ρ π : EReal) + lowerBoundedEIntegral ρ h η = ⊤ := fun η ↦ by
        rw [hkl, EReal.coe_ennreal_top,
          EReal.top_add_of_ne_bot (lowerBoundedEIntegral_ne_bot _ _ _)]
      simp_rw [h_eq, iInf_const]
    have hkl_γ : klDiv ρ γ = ⊤ := by
      by_contra hne
      obtain ⟨hργ, hllrγ⟩ := klDiv_ne_top_iff.mp hne
      have hρπ : ρ ≪ π := hργ.trans (gibbsMeasureWithTop_absolutelyContinuous π h)
      have hllr_eq := (ac_and_llr_gibbsMeasureWithTop hh hbot hZ0 hZtop hργ).2
      have hllr_ub : ∀ᵐ x ∂ρ, llr ρ π x ≤
          llr ρ γ x + max (-(h x).toReal) 0 - Real.log Z.toReal :=
        hllr_eq.mono fun x hx ↦ by linarith [le_max_left (-(h x).toReal) 0]
      have hllrπ : Integrable (llr ρ π) ρ :=
        TauCeti.integrable_llr_of_ae_le hρπ
          ((hllrγ.add hint_neg).sub (integrable_const _)) hllr_ub
      exact absurd (klDiv_ne_top hρπ hllrπ) (not_not.mpr hkl)
    rw [hLHS, hkl_γ, EReal.coe_ennreal_top, EReal.coe_add_top]
  by_cases hρSc : ρ Sᶜ = 0
  swap
  · have hρG : ¬ ρ ≪ γ := fun h0 ↦ hρSc (h0 hG_Sc)
    have h_lbe_top : ∀ η : ℤ, lowerBoundedEIntegral ρ h η = ⊤ := fun η ↦ by
      rw [lowerBoundedEIntegral_def]
      have h_ge : ∫⁻ x in Sᶜ, (⊤ : ℝ≥0∞) ∂ρ ≤
          ∫⁻ x, (max (h x) ((η : ℝ) : EReal) - ((η : ℝ) : EReal)).toENNReal ∂ρ := by
        calc ∫⁻ x in Sᶜ, (⊤ : ℝ≥0∞) ∂ρ
            = ∫⁻ x in Sᶜ, (max (h x) ((η : ℝ) : EReal) - ((η : ℝ) : EReal)).toENNReal ∂ρ :=
              setLIntegral_congr_fun hS.compl fun x hx ↦ by
                have hxt : h x = ⊤ := by simpa [S] using hx
                simp [hxt]
          _ ≤ _ := setLIntegral_le_lintegral _ _
      rw [setLIntegral_const, ENNReal.top_mul hρSc, top_le_iff] at h_ge
      rw [h_ge, EReal.coe_ennreal_top, EReal.top_add_coe]
    have h_eq : ∀ η : ℤ, (klDiv ρ π : EReal) + lowerBoundedEIntegral ρ h η = ⊤ := fun η ↦ by
      rw [h_lbe_top η, EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
    simp_rw [h_eq, iInf_const]
    rw [klDiv_of_not_ac hρG, EReal.coe_ennreal_top, EReal.coe_add_top]
  obtain ⟨hρπ, hllrπ⟩ := klDiv_ne_top_iff.mp hkl
  have hae_S : ∀ᵐ x ∂ρ, x ∈ S := ae_iff.mpr (by rw [show {a | ¬a ∈ S} = Sᶜ from rfl]; exact hρSc)
  have hργ : ρ ≪ γ := ac_gibbsMeasureWithTop_of_ac hh hbot hZtop hρπ hρSc
  have hllr_eq := (ac_and_llr_gibbsMeasureWithTop hh hbot hZ0 hZtop hργ).2
  let φ : Ω → ℝ := fun x ↦ (h x).toReal
  have hφ_meas : Measurable φ := hh.ereal_toReal
  have hφ_eq : ∀ᵐ x ∂ρ, h x = (φ x : EReal) :=
    hae_S.mono fun x hxS ↦ (EReal.coe_toReal hxS (hbot x)).symm
  have h_neg_int : Integrable (fun x ↦ max (-φ x) 0) ρ :=
    integrable_max_neg_of_klDiv_ne_top hh hbot hZ0 hZtop hkl hρSc
  by_cases h_pos_int : Integrable (fun x ↦ max (φ x) 0) ρ
  · have hφ_int : Integrable φ ρ := by
      have h_split : φ = fun x ↦ max (φ x) 0 - max (-φ x) 0 := by
        ext x; rcases le_total (φ x) 0 with h0 | h0
        · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
        · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
      rw [h_split]
      exact h_pos_int.sub h_neg_int
    have hllrγ_int : Integrable (llr ρ γ) ρ :=
      (integrable_congr hllr_eq).mpr ((hllrπ.add hφ_int).add (integrable_const _))
    have hklγ_ne : klDiv ρ γ ≠ ⊤ := klDiv_ne_top hργ hllrγ_int
    have h_real_eq : (klDiv ρ π).toReal + ∫ x, φ x ∂ρ =
        -Real.log Z.toReal + (klDiv ρ γ).toReal := by
      have h_add_const : ∫ x, (llr ρ π x + φ x + Real.log Z.toReal) ∂ρ =
          ∫ x, (llr ρ π x + φ x) ∂ρ + Real.log Z.toReal := by
        have := integral_add (f := fun x ↦ llr ρ π x + φ x) (g := fun _ ↦ Real.log Z.toReal)
          (hllrπ.add hφ_int) (integrable_const _)
        simpa [integral_const, probReal_univ, smul_eq_mul] using this
      have h_add_llr : ∫ x, (llr ρ π x + φ x) ∂ρ = ∫ x, llr ρ π x ∂ρ + ∫ x, φ x ∂ρ :=
        integral_add hllrπ hφ_int
      rw [toReal_klDiv_of_measure_eq hρπ (by simp), toReal_klDiv_of_measure_eq hργ (by simp),
        integral_congr_ae hllr_eq, h_add_const, h_add_llr]
      ring
    have hae_both : ∀ᵐ x ∂ρ, h x ≠ ⊥ ∧ h x ≠ ⊤ := hae_S.mono fun x hxS ↦ ⟨hbot x, hxS⟩
    have hlbe_eq : ∀ η : ℤ, lowerBoundedEIntegral ρ h η = ((∫ x, max (φ x) η ∂ρ : ℝ) : EReal) :=
      fun η ↦ lowerBoundedEIntegral_eq_integral_max hae_both hφ_eq hφ_int η
    refine le_antisymm ?_ (le_iInf fun η ↦ ?_)
    · conv_rhs =>
        rw [← EReal.coe_ennreal_toReal hklγ_ne, ← EReal.coe_add, ← h_real_eq]
      have htend : Tendsto (fun n : ℕ ↦ (klDiv ρ π).toReal + ∫ x, max (φ x) (-(n : ℝ)) ∂ρ)
          atTop (𝓝 ((klDiv ρ π).toReal + ∫ x, φ x ∂ρ)) := by
        refine tendsto_const_nhds.add ?_
        refine tendsto_integral_of_dominated_convergence (fun x ↦ |φ x|)
          (fun n ↦ (hφ_meas.sup measurable_const).aestronglyMeasurable) hφ_int.abs
          (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
        · rw [Real.norm_eq_abs]
          rcases le_total (φ x) 0 with h0 | h0
          · have hn0 : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
            rw [abs_of_nonpos (max_le h0 hn0), abs_of_nonpos h0]
            exact neg_le_neg (le_max_left _ _)
          · rw [max_eq_left (le_trans (neg_nonpos.mpr (Nat.cast_nonneg n)) h0)]
        · refine tendsto_const_nhds.congr' ?_
          obtain ⟨N, hN⟩ := exists_nat_ge (-φ x)
          filter_upwards [eventually_ge_atTop N] with n hn
          have hle : -(n : ℝ) ≤ φ x := by
            have : -φ x ≤ n := hN.trans (Nat.cast_le.mpr hn)
            linarith
          exact (max_eq_left hle).symm
      have htend_ereal : Tendsto (fun n : ℕ ↦ ((klDiv ρ π).toReal : EReal) +
            ((∫ x, max (φ x) (-(n : ℝ)) ∂ρ : ℝ) : EReal))
          atTop (𝓝 (((klDiv ρ π).toReal + ∫ x, φ x ∂ρ : ℝ) : EReal)) := by
        simpa only [Function.comp_def, id_eq, ← EReal.coe_add] using
          (EReal.continuous_coe_iff.mpr continuous_id).tendsto _ |>.comp htend
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend_ereal fun n ↦ ?_
      let ηz : ℤ := -(n : ℤ)
      have hle := iInf_le (fun η : ℤ ↦ ((klDiv ρ π : EReal) + lowerBoundedEIntegral ρ h η)) ηz
      have h_cast : (ηz : ℝ) = -(n : ℝ) := by simp [ηz]
      have hrw : (klDiv ρ π : EReal) + lowerBoundedEIntegral ρ h ηz =
          ((klDiv ρ π).toReal : EReal) + ((∫ x, max (φ x) (-(n : ℝ)) ∂ρ : ℝ) : EReal) := by
        rw [hlbe_eq ηz, h_cast, ← EReal.coe_ennreal_toReal hkl]
      exact hle.trans_eq hrw
    · rw [hlbe_eq η, ← EReal.coe_ennreal_toReal hkl, ← EReal.coe_ennreal_toReal hklγ_ne,
        ← EReal.coe_add, ← h_real_eq, EReal.coe_add]
      exact add_le_add_right (EReal.coe_le_coe_iff.mpr
        (integral_mono hφ_int (hφ_int.sup (integrable_const _)) fun x ↦ le_max_left _ _)) _
  · have h_not_int_φ : ¬ Integrable φ ρ := fun hφi ↦
      h_pos_int (hφi.sup (integrable_const 0))
    have h_not_int_γ : ¬ Integrable (llr ρ γ) ρ := fun hγi ↦ by
      have h1 : Integrable (fun x ↦ llr ρ π x + φ x + Real.log Z.toReal) ρ :=
        (integrable_congr hllr_eq).mp hγi
      have h2 : Integrable φ ρ := by
        have hsub := ((h1.sub (integrable_const (Real.log Z.toReal))).sub hllrπ)
        exact hsub.congr (ae_of_all _ fun x ↦ by simp)
      exact h_not_int_φ h2
    have hklγ : klDiv ρ γ = ⊤ := klDiv_of_not_integrable h_not_int_γ
    have hlbe_top : ∀ η : ℤ, lowerBoundedEIntegral ρ h η = ⊤ := fun η ↦ by
      have h_pos_lint_top : ∫⁻ x, ENNReal.ofReal (max (φ x) 0) ∂ρ = ⊤ := by
        by_contra hne
        have h_int : Integrable (fun x ↦ max (φ x) 0) ρ :=
          (integrable_toReal_of_lintegral_ne_top
            (ENNReal.measurable_ofReal.comp (hφ_meas.sup measurable_const)).aemeasurable
            hne).congr (ae_of_all _ fun x ↦ ENNReal.toReal_ofReal (le_max_right _ _))
        exact h_pos_int h_int
      have h_le : ∀ x : Ω, ENNReal.ofReal (max (φ x) 0) ≤
          ENNReal.ofReal (max (φ x) (η : ℝ) - η) + ENNReal.ofReal (max (η : ℝ) 0) := fun x ↦ by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr (le_max_right _ _)) (le_max_right _ _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases le_total (φ x) 0 with h0 | h0
        · rw [max_eq_right h0]
          linarith [le_max_right (φ x) (η : ℝ), le_max_right (η : ℝ) 0]
        · rw [max_eq_left h0]
          linarith [le_max_left (φ x) (η : ℝ), le_max_left (η : ℝ) 0]
      have h_lint_ge : ∫⁻ x, ENNReal.ofReal (max (φ x) 0) ∂ρ ≤
          ∫⁻ x, (max (h x) ((η : ℝ) : EReal) - ((η : ℝ) : EReal)).toENNReal ∂ρ +
            ENNReal.ofReal (max (η : ℝ) 0) := by
        have h_ae : (fun x ↦ (max (h x) ((η : ℝ) : EReal) - ((η : ℝ) : EReal)).toENNReal) =ᵐ[ρ]
            fun x ↦ ENNReal.ofReal (max (φ x) (η : ℝ) - η) := by
          filter_upwards [hae_S, hφ_eq] with x _ hxφ
          rw [hxφ, ← coe_max_real_ereal, ← EReal.coe_sub, EReal.real_coe_toENNReal]
        rw [lintegral_congr_ae h_ae]
        calc ∫⁻ x, ENNReal.ofReal (max (φ x) 0) ∂ρ
            ≤ ∫⁻ x, (ENNReal.ofReal (max (φ x) (η : ℝ) - η) +
                ENNReal.ofReal (max (η : ℝ) 0)) ∂ρ := lintegral_mono h_le
          _ = ∫⁻ x, ENNReal.ofReal (max (φ x) (η : ℝ) - η) ∂ρ +
                ENNReal.ofReal (max (η : ℝ) 0) := by
              rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      rw [h_pos_lint_top, top_le_iff, ENNReal.add_eq_top] at h_lint_ge
      have h_top : ∫⁻ x, (max (h x) ((η : ℝ) : EReal) - ((η : ℝ) : EReal)).toENNReal ∂ρ = ⊤ :=
        h_lint_ge.resolve_right ENNReal.ofReal_ne_top
      rw [lowerBoundedEIntegral_def, h_top, EReal.coe_ennreal_top, EReal.top_add_coe]
    have h_eq : ∀ η : ℤ, (klDiv ρ π : EReal) + lowerBoundedEIntegral ρ h η = ⊤ := fun η ↦ by
      rw [hlbe_top η, EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
    simp_rw [h_eq, iInf_const]
    rw [hklγ, EReal.coe_ennreal_top, EReal.coe_add_top]

private lemma iInf_klDiv_add_lowerBoundedEIntegral_le_neg_log_trunc {π : Measure Ω}
    [IsProbabilityMeasure π] {h : Ω → EReal} (hh : Measurable h) (n : ℕ)
    {W_n : ℝ≥0∞} (hW_eq : W_n = ∫⁻ x, (-max (h x) ((-(n : ℝ) : ℝ) : EReal)).exp ∂π)
    (hWn_pos : 0 < W_n) (hWn_top : W_n < ⊤) :
    (⨅ (ρ : ProbabilityMeasure Ω) (η : ℤ),
        ((klDiv (ρ : Measure Ω) π : EReal) + lowerBoundedEIntegral (ρ : Measure Ω) h η)) ≤
      ((-Real.log W_n.toReal : ℝ) : EReal) := by
  let ηn : ℝ := -(n : ℝ)
  obtain ⟨gn, hgn_eq⟩ : ∃ gn : Ω → ℝ≥0∞,
      gn = fun x ↦ (max (h x) (ηn : EReal) - (ηn : EReal)).toENNReal := ⟨_, rfl⟩
  have hgn_meas : Measurable gn := by
    rw [hgn_eq]
    exact ((hh.max measurable_const).sub measurable_const).ereal_toENNReal
  have hgn_coe : ∀ x, (gn x : EReal) = max (h x) (ηn : EReal) - (ηn : EReal) := fun x ↦ by
    rw [hgn_eq]
    exact EReal.coe_toENNReal (ereal_sub_nonneg (le_max_right _ _) (.inr (EReal.coe_ne_bot _))
      (.inr (EReal.coe_ne_top _)))
  have hexp_eq : ∀ x, (-(gn x : EReal)).exp =
      ENNReal.ofReal (Real.exp ηn) * (-max (h x) (ηn : EReal)).exp := fun x ↦ by
    rw [hgn_coe x, EReal.neg_sub_coe, sub_eq_add_neg, EReal.exp_add, EReal.exp_coe]
  have hZn_eq : ∫⁻ x, (-(gn x : EReal)).exp ∂π = ENNReal.ofReal (Real.exp ηn) * W_n := by
    simp_rw [hexp_eq, hW_eq]
    exact lintegral_const_mul _ (measurable_erealExp.comp (measurable_erealNeg.comp
      (hh.max measurable_const)))
  have hZn_pos : 0 < ∫⁻ x, (-(gn x : EReal)).exp ∂π := by
    rw [hZn_eq]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hWn_pos.ne'
  have hZn_top : ∫⁻ x, (-(gn x : EReal)).exp ∂π ≠ ⊤ := lintegral_erealExp_neg_ne_top π gn
  have hγn_prob : IsProbabilityMeasure (gibbsMeasureENNReal π gn) :=
    isProbabilityMeasure_gibbsMeasureENNReal hZn_pos hZn_top
  have hid := klDiv_add_lintegral_eq_ofReal_neg_log_add_klDiv_gibbsMeasureENNReal
    (ρ := gibbsMeasureENNReal π gn) hgn_meas.aemeasurable hZn_pos
  rw [klDiv_self, add_zero] at hid
  have hZn_toReal : (∫⁻ x, (-(gn x : EReal)).exp ∂π).toReal = Real.exp ηn * W_n.toReal := by
    rw [hZn_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hWn_pos_real : 0 < W_n.toReal := ENNReal.toReal_pos hWn_pos.ne' hWn_top.ne
  have hlog_eq : -Real.log (∫⁻ x, (-(gn x : EReal)).exp ∂π).toReal =
      -ηn - Real.log W_n.toReal := by
    rw [hZn_toReal, Real.log_mul (Real.exp_pos _).ne' hWn_pos_real.ne', Real.log_exp]
    ring
  have hZ_le1 : ∫⁻ x, (-(gn x : EReal)).exp ∂π ≤ 1 := by
    simpa using lintegral_erealExp_neg_le_measure_univ π gn
  have hneg_log_nn : 0 ≤ -Real.log (∫⁻ x, (-(gn x : EReal)).exp ∂π).toReal :=
    neg_nonneg.mpr (Real.log_nonpos (ENNReal.toReal_pos hZn_pos.ne' hZn_top).le
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hZ_le1)))
  obtain ⟨ρn, hρn_eq⟩ : ∃ ρn : ProbabilityMeasure Ω, (ρn : Measure Ω) = gibbsMeasureENNReal π gn :=
    ⟨⟨gibbsMeasureENNReal π gn, hγn_prob⟩, rfl⟩
  let ηz : ℤ := -(n : ℤ)
  have h_eta_cast : (ηz : ℝ) = ηn := by simp [ηz, ηn]
  have h_lbe_gn : lowerBoundedEIntegral (ρn : Measure Ω) h ηz =
      ((∫⁻ x, gn x ∂(ρn : Measure Ω) : ℝ≥0∞) : EReal) + (ηn : EReal) := by
    rw [lowerBoundedEIntegral_def, h_eta_cast]
    simp_rw [← hgn_eq]
  have h_kl_sum : klDiv (ρn : Measure Ω) π + ∫⁻ x, gn x ∂(ρn : Measure Ω) =
      ENNReal.ofReal (-Real.log (∫⁻ x, (-(gn x : EReal)).exp ∂π).toReal) := by
    rw [hρn_eq]
    exact hid
  have h_eval : (klDiv (ρn : Measure Ω) π : EReal) + lowerBoundedEIntegral (ρn : Measure Ω) h ηz =
      ((-Real.log W_n.toReal : ℝ) : EReal) := by
    rw [h_lbe_gn, ← add_assoc, ← EReal.coe_ennreal_add, h_kl_sum,
      EReal.coe_ennreal_ofReal, max_eq_left hneg_log_nn, hlog_eq, ← EReal.coe_add]
    exact congrArg (fun r : ℝ ↦ (r : EReal)) (by ring)
  have h_le1 : (⨅ (ρ : ProbabilityMeasure Ω) (η : ℤ),
      ((klDiv (ρ : Measure Ω) π : EReal) + lowerBoundedEIntegral (ρ : Measure Ω) h η)) ≤
      ⨅ η : ℤ, ((klDiv (ρn : Measure Ω) π : EReal) + lowerBoundedEIntegral (ρn : Measure Ω) h η) :=
    iInf_le (fun ρ : ProbabilityMeasure Ω ↦
      ⨅ η : ℤ, ((klDiv (ρ : Measure Ω) π : EReal) + lowerBoundedEIntegral (ρ : Measure Ω) h η)) ρn
  have h_le2 : (⨅ η : ℤ,
      ((klDiv (ρn : Measure Ω) π : EReal) + lowerBoundedEIntegral (ρn : Measure Ω) h η)) ≤
      (klDiv (ρn : Measure Ω) π : EReal) + lowerBoundedEIntegral (ρn : Measure Ω) h ηz :=
    iInf_le (fun η : ℤ ↦
      ((klDiv (ρn : Measure Ω) π : EReal) + lowerBoundedEIntegral (ρn : Measure Ω) h η)) ηz
  exact (h_le1.trans h_le2).trans_eq h_eval

/-- **Unconditional extended-real Gibbs variational principle**: for any probability measure `π`
and measurable potential `h : Ω → EReal` with `∀ x, h x ≠ ⊥`, `0 < Z`, and `Z < ⊤`,
`⨅ (ρ : ProbabilityMeasure Ω) (η : ℤ),`
`((klDiv (ρ : Measure Ω) π : EReal) + lowerBoundedEIntegral ρ h η) =`
`((-Real.log Z.toReal : ℝ) : EReal)`. -/
theorem iInf_klDiv_add_lowerBoundedEIntegral_eq_neg_log {π : Measure Ω} [IsProbabilityMeasure π]
    {h : Ω → EReal} (hh : Measurable h) (hbot : ∀ x, h x ≠ ⊥)
    (hZ0 : 0 < ∫⁻ x, (-h x).exp ∂π) (hZtop : ∫⁻ x, (-h x).exp ∂π < ⊤) :
    (⨅ (ρ : ProbabilityMeasure Ω) (η : ℤ),
        ((klDiv (ρ : Measure Ω) π : EReal) + lowerBoundedEIntegral (ρ : Measure Ω) h η)) =
      ((-Real.log (∫⁻ x, (-h x).exp ∂π).toReal : ℝ) : EReal) := by
  set Z := ∫⁻ x, (-h x).exp ∂π
  refine le_antisymm ?_ (le_iInf fun ρ ↦ ?_)
  swap
  · by_cases hkl : klDiv (ρ : Measure Ω) π = ⊤
    · refine le_iInf fun η ↦ ?_
      rw [hkl, EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (lowerBoundedEIntegral_ne_bot _ _ _)]
      exact le_top
    · rw [iInf_klDiv_add_lowerBoundedEIntegral_eq_neg_log_add_klDiv hh hbot hZ0 hZtop
        (Or.inl hkl)]
      exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
  let W : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ x, (-max (h x) ((-(n : ℝ) : ℝ) : EReal)).exp ∂π
  have hW_mono : Monotone W := fun m n hmn ↦ lintegral_mono fun x ↦
    EReal.exp_monotone (EReal.neg_le_neg_iff.mpr (max_le_max le_rfl
      (EReal.coe_le_coe_iff.mpr (neg_le_neg (Nat.cast_le.mpr hmn)))))
  have hW_sup : ⨆ n : ℕ, W n = Z := by
    have hsup_pt : (fun x ↦ ⨆ n : ℕ, (-max (h x) ((-(n : ℝ) : ℝ) : EReal)).exp) =
        fun x ↦ (-h x).exp := by
      ext x
      refine le_antisymm (iSup_le fun n ↦
        EReal.exp_monotone (EReal.neg_le_neg_iff.mpr (le_max_left _ _))) ?_
      induction hx : h x using EReal.rec with
      | bot => exact absurd hx (hbot x)
      | top => simp
      | coe r =>
        obtain ⟨n, hn⟩ := exists_nat_ge (-r)
        refine le_iSup_of_le n ?_
        have hr : -(n : ℝ) ≤ r := by linarith
        rw [max_eq_left (EReal.coe_le_coe_iff.mpr hr)]
    calc ⨆ n : ℕ, W n = ∫⁻ x, ⨆ n : ℕ, (-max (h x) ((-(n : ℝ) : ℝ) : EReal)).exp ∂π :=
          (lintegral_iSup (fun n ↦ measurable_erealExp.comp (measurable_erealNeg.comp
            (hh.max measurable_const))) (fun m n hmn x ↦ EReal.exp_monotone
            (EReal.neg_le_neg_iff.mpr (max_le_max le_rfl
              (EReal.coe_le_coe_iff.mpr (neg_le_neg (Nat.cast_le.mpr hmn))))))).symm
      _ = Z := by simp_rw [hsup_pt]; rfl
  have hW_le_Z : ∀ n : ℕ, W n ≤ Z := fun n ↦ hW_sup ▸ le_iSup W n
  have hW_tend : Tendsto (fun n : ℕ ↦ (W n).toReal) atTop (𝓝 Z.toReal) :=
    (ENNReal.tendsto_toReal hZtop.ne).comp (hW_sup ▸ tendsto_atTop_iSup hW_mono)
  have hZ_pos_real : 0 < Z.toReal := ENNReal.toReal_pos hZ0.ne' hZtop.ne
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 0 < W N := by
    by_contra h0
    push Not at h0
    have hZ0' : Z = 0 := by
      rw [← hW_sup]
      simp [fun n ↦ le_antisymm (h0 n) bot_le]
    exact hZ0.ne' hZ0'
  have hW_pos : ∀ n ≥ N, 0 < W n := fun n hn ↦ lt_of_lt_of_le hN (hW_mono hn)
  have hW_lt_top : ∀ n : ℕ, W n < ⊤ := fun n ↦ lt_of_le_of_lt (hW_le_Z n) hZtop
  have hlog_tend : Tendsto (fun n : ℕ ↦ ((-Real.log (W n).toReal : ℝ) : EReal)) atTop
      (𝓝 ((-Real.log Z.toReal : ℝ) : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).tendsto _ |>.comp
      ((Real.continuousAt_log hZ_pos_real.ne').tendsto.neg.comp hW_tend)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlog_tend ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact iInf_klDiv_add_lowerBoundedEIntegral_le_neg_log_trunc hh n rfl (hW_pos n hn)
    (hW_lt_top n)

/-- **Attainment at `gibbsMeasureWithTop π h`**: whenever `0 < Z < ⊤` and
`klDiv (gibbsMeasureWithTop π h) π ≠ ⊤`, the extended-real Gibbs measure attains the infimum
value `((-Real.log Z.toReal : ℝ) : EReal)`. -/
theorem iInf_klDiv_add_lowerBoundedEIntegral_gibbsMeasureWithTop {π : Measure Ω}
    [IsProbabilityMeasure π] {h : Ω → EReal} (hh : Measurable h) (hbot : ∀ x, h x ≠ ⊥)
    (hZ0 : 0 < ∫⁻ x, (-h x).exp ∂π) (hZtop : ∫⁻ x, (-h x).exp ∂π < ⊤)
    (hkl : klDiv (gibbsMeasureWithTop π h) π ≠ ⊤) :
    (⨅ η : ℤ, ((klDiv (gibbsMeasureWithTop π h) π : EReal) +
        lowerBoundedEIntegral (gibbsMeasureWithTop π h) h η)) =
      ((-Real.log (∫⁻ x, (-h x).exp ∂π).toReal : ℝ) : EReal) := by
  have hprob : IsProbabilityMeasure (gibbsMeasureWithTop π h) :=
    isProbabilityMeasure_gibbsMeasureWithTop hZ0 hZtop
  rw [iInf_klDiv_add_lowerBoundedEIntegral_eq_neg_log_add_klDiv hh hbot hZ0 hZtop (Or.inl hkl),
    klDiv_self, EReal.coe_ennreal_zero, add_zero]

end ERealGibbs

/-! ### Sharpness and attainment witnesses -/

section Witnesses

private noncomputable def geoRefNat : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac n

private lemma isProbabilityMeasure_geoRefNat : IsProbabilityMeasure geoRefNat := by
  refine ⟨?_⟩
  rw [geoRefNat, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  have hsum : HasSum (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) 1 := by
    have hg := hasSum_geometric_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
    have hmul := hg.mul_left (2⁻¹ : ℝ)
    convert hmul using 1
    · ext n; ring
    · norm_num
  have henn : ENNReal.ofReal (∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1)) =
      ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable]
    refine tsum_congr fun n ↦ ?_
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  rw [← henn, hsum.tsum_eq, ENNReal.ofReal_one]

private noncomputable def invSqProbNat : Measure ℕ :=
  Measure.sum fun n : ℕ ↦
    ENNReal.ofReal ((6 / Real.pi ^ 2) / ((n : ℝ) + 1) ^ 2) • Measure.dirac n

private lemma isProbabilityMeasure_invSqProbNat : IsProbabilityMeasure invSqProbNat := by
  refine ⟨?_⟩
  rw [invSqProbNat, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  have hzeta : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have hz := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at hz
    simpa [one_div, add_comm] using hz
  have hsum : HasSum (fun n : ℕ ↦ (6 / Real.pi ^ 2) / ((n : ℝ) + 1) ^ 2) 1 := by
    have hmul := hzeta.mul_left (6 / Real.pi ^ 2)
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    convert hmul using 1
    · ext n; ring
    · field_simp [hpi]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_one]

private lemma geoRefNat_singleton (n : ℕ) :
    geoRefNat {n} = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
  rw [geoRefNat, Measure.sum_apply _ (measurableSet_singleton n)]
  refine (tsum_eq_single n fun m hm ↦ ?_).trans (by simp)
  simp [Measure.dirac_apply' _ (measurableSet_singleton n), hm]

private lemma invSqProbNat_singleton (n : ℕ) :
    invSqProbNat {n} = ENNReal.ofReal ((6 / Real.pi ^ 2) / ((n : ℝ) + 1) ^ 2) := by
  rw [invSqProbNat, Measure.sum_apply _ (measurableSet_singleton n)]
  refine (tsum_eq_single n fun m hm ↦ ?_).trans (by simp)
  simp [Measure.dirac_apply' _ (measurableSet_singleton n), hm]

/-- **Sharpness witness on `ℕ`**: with `π = ∑ 2^{-(n+1)} δ_n` and `ρ = ∑ (6 / π²)(n+1)^{-2} δ_n`,
the explicit potential `h(n) = -log((6 / π²) 2^{n+1} / (n+1)^2)` is real-valued and bounded above,
satisfies `Z = 1` and `gibbsMeasureWithTop π h = ρ`, makes `n ↦ max (h n).toReal η` integrable
against `ρ` for every `η : ℝ`, and yet has `klDiv ρ π = ⊤`, witnessing sharpness of the condition
`klDiv ρ π ≠ ⊤ ∨ Integrable (fun x ↦ max (-(h x).toReal) 0) ρ`. -/
theorem exists_nat_gibbsMeasureWithTop_klDiv_eq_top :
    ∃ (π ρ : Measure ℕ) (h : ℕ → EReal) (C : ℝ),
      IsProbabilityMeasure π ∧ IsProbabilityMeasure ρ ∧
      Measurable h ∧ (∀ n, h n ≠ ⊥) ∧ (∀ n, h n ≤ (C : EReal)) ∧
      (∀ η : ℝ, Integrable (fun n ↦ max (h n).toReal η) ρ) ∧
      ∫⁻ n, (-h n).exp ∂π = 1 ∧
      gibbsMeasureWithTop π h = ρ ∧
      klDiv ρ π = ⊤ ∧
      (⨅ η : ℤ, ((klDiv ρ π : EReal) + lowerBoundedEIntegral ρ h η)) ≠
        ((-Real.log (∫⁻ n, (-h n).exp ∂π).toReal : ℝ) : EReal) +
          (klDiv ρ (gibbsMeasureWithTop π h) : EReal) := by
  have : IsProbabilityMeasure geoRefNat := isProbabilityMeasure_geoRefNat
  have : IsProbabilityMeasure invSqProbNat := isProbabilityMeasure_invSqProbNat
  let r : ℕ → ℝ := fun n ↦ (6 / Real.pi ^ 2) * (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2
  let h : ℕ → EReal := fun n ↦ ((-Real.log (r n) : ℝ) : EReal)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by positivity
  have hpow_ge : ∀ n : ℕ, (8 / 9 : ℝ) ≤ (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    rcases n with _ | _ | _ | n
    · norm_num
    · norm_num
    · norm_num
    · have hbase : ∀ k : ℕ, (k + 4 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (k + 4) := fun k ↦ by
        induction k with
        | zero => norm_num
        | succ k ih =>
          have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          calc ((k + 1 : ℕ) + 4 : ℝ) ^ 2 = (k + 4 : ℝ) ^ 2 + 2 * (k + 4) + 1 := by push_cast; ring
            _ ≤ 2 * (k + 4 : ℝ) ^ 2 := by nlinarith
            _ ≤ 2 * (2 : ℝ) ^ (k + 4) := by linarith
            _ = (2 : ℝ) ^ ((k + 1 : ℕ) + 4) := by push_cast [pow_succ]; ring
      have h1 := hbase n
      have hden : (0 : ℝ) < ((n + 3 : ℕ) + 1 : ℝ) ^ 2 := by positivity
      calc (8 / 9 : ℝ) ≤ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (n + 4) / (n + 4 : ℝ) ^ 2 := (one_le_div (by positivity)).mpr h1
        _ = (2 : ℝ) ^ ((n + 3) + 1) / (((n + 3 : ℕ) : ℝ) + 1) ^ 2 := by
            push_cast; ring_nf
  let c₀ : ℝ := (6 / Real.pi ^ 2) * (8 / 9)
  have hc₀_pos : 0 < c₀ := by positivity
  have hr_ge : ∀ n : ℕ, c₀ ≤ r n := fun n ↦ by
    dsimp [c₀, r]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hpow_ge n) (by positivity)
  let C : ℝ := -Real.log c₀
  have hh_le : ∀ n : ℕ, h n ≤ (C : EReal) := fun n ↦
    EReal.coe_le_coe_iff.mpr (neg_le_neg (Real.log_le_log hc₀_pos (hr_ge n)))
  have hmax_int : ∀ η : ℝ, Integrable (fun n ↦ max (h n).toReal η) invSqProbNat := fun η ↦
    (integrable_const (max |C| |η|)).mono' .of_discrete (ae_of_all _ fun n ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have h1 : (h n).toReal ≤ C := EReal.coe_le_coe_iff.mp (hh_le n)
      exact ⟨by linarith [neg_abs_le η, le_max_right |C| |η|, le_max_right (h n).toReal η],
        max_le (h1.trans ((le_abs_self C).trans (le_max_left _ _)))
          ((le_abs_self η).trans (le_max_right _ _))⟩)
  have hexp_mul_geo : ∀ n : ℕ, (-h n).exp * geoRefNat {n} = invSqProbNat {n} := fun n ↦ by
    rw [geoRefNat_singleton, invSqProbNat_singleton]
    have h_exp : (-h n).exp = ENNReal.ofReal (r n) := by
      rw [show -h n = ((Real.log (r n) : ℝ) : EReal) by simp [h], EReal.exp_coe,
        Real.exp_log (hr_pos n)]
    have h_geo : (2⁻¹ : ℝ≥0∞) ^ (n + 1) = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (n + 1)) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    rw [h_exp, h_geo, ← ENNReal.ofReal_mul (hr_pos n).le]
    congr 1
    dsimp [r]
    rw [show (2⁻¹ : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1))⁻¹ by rw [inv_pow]]
    field_simp [pow_ne_zero (n + 1) (two_ne_zero)]
  have hZ_eq : ∫⁻ n, (-h n).exp ∂geoRefNat = 1 := by
    rw [lintegral_countable' (μ := geoRefNat) (fun n ↦ (-h n).exp)]
    simp_rw [hexp_mul_geo]
    have h1 := lintegral_countable' (μ := invSqProbNat) (fun _ ↦ (1 : ℝ≥0∞))
    simp only [one_mul, lintegral_const, measure_univ] at h1
    exact h1.symm
  have hG_eq : gibbsMeasureWithTop geoRefNat h = invSqProbNat := by
    ext A _
    rw [gibbsMeasureWithTop_apply' geoRefNat h (MeasurableSet.of_discrete),
      hZ_eq, ← lintegral_indicator (MeasurableSet.of_discrete),
      lintegral_countable' (μ := geoRefNat)]
    have h_sum_A : ∑' n : ℕ, A.indicator (fun x ↦ (-h x).exp / 1) n * geoRefNat {n} =
        ∑' n : ℕ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) n * invSqProbNat {n} := by
      refine tsum_congr fun n ↦ ?_
      by_cases hn : n ∈ A
      · simp [hn, hexp_mul_geo n]
      · simp [hn]
    rw [h_sum_A, ← lintegral_countable' (μ := invSqProbNat) (A.indicator fun _ ↦ (1 : ℝ≥0∞)),
      lintegral_indicator (MeasurableSet.of_discrete), setLIntegral_one]
  have h_ac : invSqProbNat ≪ geoRefNat := hG_eq ▸ gibbsMeasureWithTop_absolutelyContinuous _ _
  have hkl_top : klDiv invSqProbNat geoRefNat = ⊤ := by
    by_contra hne
    obtain ⟨_, hllr⟩ := klDiv_ne_top_iff.mp hne
    have h_int_pos : Integrable (fun n ↦ llr invSqProbNat geoRefNat n) invSqProbNat := hllr
    have h_log_bound : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ Real.log 2 / 4 * ‖x‖ :=
      Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < Real.log 2 / 4 by positivity)
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually h_log_bound)
    have hrn_ae : invSqProbNat.rnDeriv geoRefNat =ᵐ[geoRefNat] fun n ↦ (-h n).exp := by
      have h_wd : invSqProbNat = geoRefNat.withDensity fun n ↦ (-h n).exp := by
        rw [← hG_eq, gibbsMeasureWithTop_def, hZ_eq]
        simp_rw [div_one]
      rw [h_wd]
      exact Measure.rnDeriv_withDensity geoRefNat .of_discrete
    have h_llr_val : ∀ n : ℕ, llr invSqProbNat geoRefNat n = Real.log (r n) := fun n ↦ by
      have hgeo0 : geoRefNat {n} ≠ 0 := by
        rw [geoRefNat_singleton]; exact pow_ne_zero _ (by simp)
      have hn_eq : invSqProbNat.rnDeriv geoRefNat n = (-h n).exp := by
        by_contra hne'
        have hnull : geoRefNat {n} = 0 :=
          measure_mono_null (fun x hx ↦ by simpa [Set.mem_singleton_iff.mp hx] using hne')
            (ae_iff.mp hrn_ae)
        exact hgeo0 hnull
      have h_exp : (-h n).exp = ENNReal.ofReal (r n) := by
        rw [show -h n = ((Real.log (r n) : ℝ) : EReal) by simp [h], EReal.exp_coe,
          Real.exp_log (hr_pos n)]
      change Real.log (invSqProbNat.rnDeriv geoRefNat n).toReal = Real.log (r n)
      rw [hn_eq, h_exp, ENNReal.toReal_ofReal (hr_pos n).le]
    have h_c_pos : 0 < (6 / Real.pi ^ 2) * (Real.log 2 / 4) := by positivity
    obtain ⟨M₁, hM₁⟩ := exists_nat_ge (4 * |Real.log (6 / Real.pi ^ 2)| / Real.log 2 + 1)
    let M := max M₀ M₁
    have h_bound : ∀ n ≥ M,
        ((6 / Real.pi ^ 2) * (Real.log 2 / 4)) * (1 / ((n : ℝ) + 1)) ≤
          invSqProbNat.real {n} * ‖llr invSqProbNat geoRefNat n‖ := fun n hn ↦ by
      have hM₀n : ‖Real.log ((n : ℝ) + 1)‖ ≤ (Real.log 2 / 4) * ‖(n : ℝ) + 1‖ :=
        hM₀ n (le_trans (le_max_left _ _) hn)
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [Real.norm_of_nonneg hn1_pos.le, Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
        at hM₀n
      have hM₁n : 4 * |Real.log (6 / Real.pi ^ 2)| / Real.log 2 + 1 ≤ (n : ℝ) :=
        hM₁.trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
      have hlog_ge : (Real.log 2 / 4) * ((n : ℝ) + 1) ≤ Real.log (r n) := by
        have h_split : Real.log (r n) = Real.log (6 / Real.pi ^ 2) +
            ((n : ℝ) + 1) * Real.log 2 - 2 * Real.log ((n : ℝ) + 1) := by
          dsimp [r]
          rw [Real.log_div (by positivity) (pow_ne_zero 2 hn1_pos.ne'),
            Real.log_mul (by positivity) (pow_ne_zero _ two_ne_zero),
            Real.log_pow, Real.log_pow]
          push_cast; ring
        have h_abs : -Real.log (6 / Real.pi ^ 2) ≤ |Real.log (6 / Real.pi ^ 2)| := neg_le_abs _
        have h_log2 : |Real.log (6 / Real.pi ^ 2)| ≤ (Real.log 2 / 4) * ((n : ℝ) + 1) := by
          have h1 : 4 * |Real.log (6 / Real.pi ^ 2)| ≤ (n : ℝ) * Real.log 2 := by
            have hle : 4 * |Real.log (6 / Real.pi ^ 2)| / Real.log 2 ≤ (n : ℝ) := by linarith
            exact (div_le_iff₀ (Real.log_pos one_lt_two)).mp hle
          nlinarith [Real.log_pos one_lt_two]
        linarith
      rw [h_llr_val n, Real.norm_of_nonneg (le_trans (by positivity) hlog_ge)]
      have hmass : invSqProbNat.real {n} = (6 / Real.pi ^ 2) / ((n : ℝ) + 1) ^ 2 := by
        rw [Measure.real, invSqProbNat_singleton, ENNReal.toReal_ofReal (by positivity)]
      rw [hmass]
      have hmul := mul_le_mul_of_nonneg_left hlog_ge
        (show (0 : ℝ) ≤ (6 / Real.pi ^ 2) / ((n : ℝ) + 1) ^ 2 by positivity)
      refine le_trans (le_of_eq ?_) hmul
      field_simp [hn1_pos.ne']
    have hsum_llr : Summable (fun n ↦ invSqProbNat.real {n} * ‖llr invSqProbNat geoRefNat n‖) := by
      have h_lt : ∫⁻ n, ENNReal.ofReal ‖llr invSqProbNat geoRefNat n‖ ∂invSqProbNat ≠ ⊤ :=
        h_int_pos.norm.lintegral_lt_top.ne
      rw [lintegral_countable' (μ := invSqProbNat)] at h_lt
      let f_nn : ℕ → ℝ := fun n ↦ invSqProbNat.real {n} * ‖llr invSqProbNat geoRefNat n‖
      have hf_nn : ∀ n, 0 ≤ f_nn n := fun n ↦ mul_nonneg measureReal_nonneg (norm_nonneg _)
      let g_nn : ℕ → ℝ≥0 := fun n ↦ (f_nn n).toNNReal
      have h_term : ∀ n : ℕ, ENNReal.ofReal ‖llr invSqProbNat geoRefNat n‖ * invSqProbNat {n} =
          (g_nn n : ℝ≥0∞) := fun n ↦ by
        change ENNReal.ofReal ‖llr invSqProbNat geoRefNat n‖ * invSqProbNat {n} =
          ENNReal.ofReal (f_nn n)
        dsimp only [f_nn, Measure.real]
        conv_lhs =>
          rw [← ENNReal.ofReal_toReal (measure_ne_top invSqProbNat {n}), mul_comm,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      simp_rw [h_term] at h_lt
      rw [ENNReal.tsum_coe_ne_top_iff_summable] at h_lt
      exact (NNReal.summable_coe.mpr h_lt).congr fun n ↦ Real.coe_toNNReal _ (hf_nn n)
    have hsum_tail : Summable (fun k : ℕ ↦ ((6 / Real.pi ^ 2) * (Real.log 2 / 4)) *
        (1 / (((k + M : ℕ) : ℝ) + 1))) := by
      refine .of_nonneg_of_le (fun _ ↦ by positivity)
        (fun k ↦ h_bound (k + M) (Nat.le_add_left _ _))
        (hsum_llr.comp_injective (add_left_injective M))
    have hsum_inv : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + (M + 1))) := by
      have h1 := hsum_tail.mul_left (((6 / Real.pi ^ 2) * (Real.log 2 / 4))⁻¹)
      refine h1.congr fun k ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ h_c_pos.ne', one_mul]
      push_cast; ring_nf
    have hsum_harm : Summable (fun n : ℕ ↦ 1 / (n : ℝ)) := by
      rw [← summable_nat_add_iff (M + 1)]
      exact hsum_inv.congr fun k ↦ by push_cast; ring_nf
    exact Real.not_summable_one_div_natCast hsum_harm
  refine ⟨geoRefNat, invSqProbNat, h, C, inferInstance, inferInstance, .of_discrete,
    fun n ↦ EReal.coe_ne_bot _, hh_le, hmax_int, hZ_eq, hG_eq, hkl_top, ?_⟩
  have hLHS : (⨅ η : ℤ, ((klDiv invSqProbNat geoRefNat : EReal) +
      lowerBoundedEIntegral invSqProbNat h η)) = ⊤ := by
    have h_eq : ∀ η : ℤ, (klDiv invSqProbNat geoRefNat : EReal) +
        lowerBoundedEIntegral invSqProbNat h η = ⊤ := fun η ↦ by
      rw [hkl_top, EReal.coe_ennreal_top,
        EReal.top_add_of_ne_bot (lowerBoundedEIntegral_ne_bot _ _ _)]
    simp_rw [h_eq, iInf_const]
  rw [hLHS, hZ_eq, hG_eq, klDiv_self]
  simp

/-- **Attainment witness on `Bool`**: explicit nontrivial two-point prior and non-constant
potential attaining the extended-real Gibbs variational minimum at `gibbsMeasureWithTop π h`. -/
theorem exists_bool_gibbsMeasureWithTop_attained :
    ∃ (π : Measure Bool) (h : Bool → EReal),
      IsProbabilityMeasure π ∧ Measurable h ∧ (∀ b, h b ≠ ⊥) ∧
      h true ≠ h false ∧
      0 < ∫⁻ b, (-h b).exp ∂π ∧ ∫⁻ b, (-h b).exp ∂π < ⊤ ∧
      klDiv (gibbsMeasureWithTop π h) π ≠ ⊤ ∧
      (⨅ η : ℤ, ((klDiv (gibbsMeasureWithTop π h) π : EReal) +
        lowerBoundedEIntegral (gibbsMeasureWithTop π h) h η)) =
        ((-Real.log (∫⁻ b, (-h b).exp ∂π).toReal : ℝ) : EReal) := by
  let π : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
  have hπ : IsProbabilityMeasure π := ⟨by
    simp only [π, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let h : Bool → EReal := fun b ↦ if b then ((1 : ℝ) : EReal) else ((0 : ℝ) : EReal)
  have hZ0 : 0 < ∫⁻ b, (-h b).exp ∂π := by
    rw [lintegral_countable' (μ := π)]
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹) ?_
    refine le_trans ?_ (le_tsum (fun b ↦ (-h b).exp * π {b}) false)
    have hπf : π {false} = (2 : ℝ≥0∞)⁻¹ := by simp [π]
    simp [h, hπf]
  have hZtop : ∫⁻ b, (-h b).exp ∂π < ⊤ := by
    have hle : ∀ b : Bool, (-h b).exp ≤ 1 := fun b ↦ by
      cases b <;> simp [h, EReal.exp_le_one_iff]
    calc ∫⁻ b, (-h b).exp ∂π ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂π := lintegral_mono hle
      _ = π Set.univ := by simp
      _ = 1 := measure_univ
      _ < ⊤ := ENNReal.one_lt_top
  have hγ_prob : IsProbabilityMeasure (gibbsMeasureWithTop π h) :=
    isProbabilityMeasure_gibbsMeasureWithTop hZ0 hZtop
  have hkl : klDiv (gibbsMeasureWithTop π h) π ≠ ⊤ := by
    refine klDiv_ne_top (gibbsMeasureWithTop_absolutelyContinuous π h) Integrable.of_finite
  have hne : h true ≠ h false := fun heq ↦ by simp [h] at heq
  have hbot : ∀ b, h b ≠ ⊥ := fun b ↦ by
    cases b
    · exact EReal.coe_ne_bot 0
    · exact EReal.coe_ne_bot 1
  refine ⟨π, h, hπ, .of_discrete, hbot, hne, hZ0, hZtop, hkl,
    iInf_klDiv_add_lowerBoundedEIntegral_gibbsMeasureWithTop .of_discrete
      hbot hZ0 hZtop hkl⟩

end Witnesses

end InformationTheory
