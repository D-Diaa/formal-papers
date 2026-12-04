module

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.Concentration.ProductEntropyMethod.EfronSteinSteele
public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Probability.LogSobolev.Entropy

import PaperLib.Probability.Concentration.EntropyMethod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.SubgaussianTail

/-!
# Functional Entropy, Modified Log-Sobolev Inequalities, and the Herbst Method

This module develops the entropy method for concentration on finite product probability spaces,
combining functional entropy and its variational duality, tensorization, one-coordinate modified
log-Sobolev inequalities, the Herbst differential-inequality framework (sub-Gaussian, Poissonian,
and sub-gamma regimes), and McDiarmid's bounded-differences concentration via entropy tensorization.

## Main declarations

* `funcEntropy` (with `_def`, `_eq_measure_entropy`, `_congr_ae`, `_zero`, `_zero_measure`,
  `_const`, `_nonneg`, `_const_mul`, `_eq_zero_iff`), `nonempty_variational_set`,
  `bddAbove_variational_set`, `funcEntropy_variational_duality`: functional entropy API and
  Donsker--Varadhan variational duality over sub-unit exponential moments.
* `funcEntropy_tensorization_le`, `funcEntropy_exp_tensorization_le`,
  `funcEntropy_exp_le_bennettPhi_const`, `funcEntropy_exp_le_sq_div_eight_of_osc`: product-measure
  tensorization and one-coordinate modified log-Sobolev inequalities (Rothaus--Holley--Stroock and
  Hoeffding oscillation bounds).
* `herbst_log_mgf_le_of_entropy_le`, `herbst_mgf_le_of_modifiedLSI_oneSided`,
  `herbst_subgaussian_of_modifiedLSI`, `herbst_subgaussian_upper_tail`,
  `herbst_subgaussian_lower_tail`, `herbst_subgaussian_abs_tail`, `herbst_poisson_mgf_le`,
  `herbst_poisson_tail_le`, `herbst_subGamma_of_linear_modifiedLSI`:
  Herbst differential-inequality arguments in the sub-Gaussian, Poissonian, and sub-gamma regimes.
* `mcdiarmid_modifiedLSI_of_boundedDiff`, `mcdiarmid_subgaussian_via_herbst`,
  `mcdiarmid_tail_via_herbst`: McDiarmid's inequality via entropy tensorization and Herbst.
-/

universe u

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory.ProductEntropyMethod

/-! ### 0. Private Helpers -/

private lemma measurable_update_second_h {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} [∀ j, MeasurableSpace (α j)] (x : ∀ j, α j) (i : ι) :
    Measurable (fun y : α i ↦ Function.update x i y) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self]; exact measurable_id
  · simp [Function.update_of_ne hji]

private lemma integrable_mul_and_exp_of_abs_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {g u : α → ℝ} {C : ℝ}
    (hg : Integrable g μ) (hu : Measurable u) (hC : ∀ x, |u x| ≤ C) :
    Integrable (fun x ↦ g x * u x) μ ∧ Integrable (fun x ↦ Real.exp (u x)) μ := by
  refine ⟨(hg.norm.const_mul C).mono' (hg.aestronglyMeasurable.mul hu.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_),
    Integrable.of_bound hu.exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ fun x ↦ ?_)⟩
  · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
  · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC x))

private lemma integrable_exp_and_mul_log_of_abs_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ} {M : ℝ}
    (hf : Measurable f) (hM : ∀ x, |f x| ≤ M) (lam : ℝ) :
    Integrable (fun x ↦ Real.exp (lam * f x)) P ∧
      Integrable (fun x ↦ Real.exp (lam * f x) * Real.log (Real.exp (lam * f x))) P := by
  have hE_meas : Measurable (fun x ↦ Real.exp (lam * f x)) := (hf.const_mul lam).exp
  have hE_bdd : ∀ x, Real.exp (lam * f x) ≤ Real.exp (|lam| * M) := fun x ↦
    Real.exp_le_exp.mpr ((le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg lam)))
  refine ⟨Integrable.of_bound hE_meas.aestronglyMeasurable (Real.exp (|lam| * M))
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hE_bdd x), ?_⟩
  rw [show (fun x ↦ Real.exp (lam * f x) * Real.log (Real.exp (lam * f x))) =
      fun x ↦ Real.exp (lam * f x) * (lam * f x) from funext fun x ↦ by rw [Real.log_exp]]
  exact Integrable.of_bound (hE_meas.mul (hf.const_mul lam)).aestronglyMeasurable
    (Real.exp (|lam| * M) * (|lam| * M)) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_mul]
      exact mul_le_mul (hE_bdd x) (mul_le_mul_of_nonneg_left (hM x) (abs_nonneg lam))
        (by positivity) (Real.exp_nonneg _))

private lemma integrable_exp_mul_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hInt : ∀ s : ℝ, Integrable (fun ω ↦ Real.exp (s * Z ω)) P) (lam c : ℝ) :
    Integrable (fun ω ↦ Real.exp (lam * (Z ω - c))) P := by
  rw [show (fun ω ↦ Real.exp (lam * (Z ω - c))) =
      fun ω ↦ Real.exp (-(lam * c)) * Real.exp (lam * Z ω) from
    funext fun ω ↦ by rw [← Real.exp_add]; congr 1; ring]
  exact (hInt lam).const_mul _

private lemma integrableExpSet_eq_univ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hexp : ∀ s : ℝ, Integrable (fun ω ↦ Real.exp (s * Z ω)) P) :
    integrableExpSet Z P = Set.univ := by
  ext s; simp only [integrableExpSet, Set.mem_ofPred_eq, mem_univ, iff_true]; exact hexp s

/-! ### 1. Functional Entropy & Variational Duality -/

section FunctionalEntropy

/-- The **functional entropy**
`Ent_μ(g) = ∫ g log g dμ - (∫ g dμ) log (∫ g dμ)` of a real-valued observable `g` with respect to
a measure `μ` (using the `0 log 0 = 0` convention of `Real.log`). -/
noncomputable def funcEntropy {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ) : ℝ :=
  μ.entropy g

/-- Definitional expansion of `funcEntropy` as `∫ g log g dμ - (∫ g dμ) log (∫ g dμ)`. -/
theorem funcEntropy_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ) :
    funcEntropy μ g =
      ∫ x, g x * Real.log (g x) ∂μ - (∫ x, g x ∂μ) * Real.log (∫ x, g x ∂μ) :=
  Measure.entropy_def μ g

/-- Bridge identity between `funcEntropy μ g` and `Measure.entropy μ g`. -/
theorem funcEntropy_eq_measure_entropy {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) :
    funcEntropy μ g = μ.entropy g := by rfl

/-- Almost-everywhere equal observables have identical functional entropy. -/
theorem funcEntropy_congr_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (h : f =ᵐ[μ] g) :
    funcEntropy μ f = funcEntropy μ g :=
  Measure.entropy_congr_ae h

/-- The functional entropy of the zero function is `0`. -/
@[simp, grind =]
theorem funcEntropy_zero {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    funcEntropy μ (fun _ ↦ (0 : ℝ)) = 0 :=
  Measure.entropy_zero μ

/-- The functional entropy with respect to the zero measure is `0`. -/
@[simp, grind =]
theorem funcEntropy_zero_measure {α : Type*} [MeasurableSpace α] (g : α → ℝ) :
    funcEntropy (0 : Measure α) g = 0 :=
  Measure.entropy_zero_measure g

/-- The functional entropy of a constant function on a probability space is `0`. -/
@[simp]
theorem funcEntropy_const {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (c : ℝ) :
    funcEntropy μ (fun _ ↦ c) = 0 :=
  Measure.entropy_const c

/-- Nonnegativity of functional entropy for `μ`-a.e. nonnegative integrable observables on a
probability space. -/
theorem funcEntropy_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * Real.log (g x)) μ) :
    0 ≤ funcEntropy μ g :=
  Measure.entropy_nonneg hg0 hg hglog

/-- Positive homogeneity of functional entropy: `Ent_μ(c * g) = c * Ent_μ(g)` for `c ≥ 0`. -/
theorem funcEntropy_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * Real.log (g x)) μ) :
    funcEntropy μ (fun x ↦ c * g x) = c * funcEntropy μ g :=
  Measure.entropy_const_mul hc hg hglog

/-- Vanishing characterization of functional entropy: `Ent_μ(g) = 0` iff `g` is `μ`-a.e. equal to
its mean. -/
theorem funcEntropy_eq_zero_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * Real.log (g x)) μ) :
    funcEntropy μ g = 0 ↔ g =ᵐ[μ] fun _ ↦ ∫ y, g y ∂μ :=
  Measure.entropy_eq_zero_iff_ae_eq_integral hg0 hg hglog

/-- The variational test set for functional entropy is nonempty (witnessed by `u = 0`). -/
theorem nonempty_variational_set {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (g : α → ℝ) :
    {r : ℝ | ∃ u : α → ℝ, Measurable u ∧ (∃ C, ∀ x, |u x| ≤ C) ∧
      ∫ x, Real.exp (u x) ∂μ ≤ 1 ∧ r = ∫ x, g x * u x ∂μ}.Nonempty :=
  ⟨0, fun _ ↦ 0, measurable_const, ⟨0, fun _ ↦ by simp⟩, by simp, by simp⟩

/-- The variational test set for functional entropy is bounded above by `funcEntropy μ g`. -/
theorem bddAbove_variational_set {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * Real.log (g x)) μ) :
    BddAbove {r : ℝ | ∃ u : α → ℝ, Measurable u ∧ (∃ C, ∀ x, |u x| ≤ C) ∧
      ∫ x, Real.exp (u x) ∂μ ≤ 1 ∧ r = ∫ x, g x * u x ∂μ} := by
  refine ⟨funcEntropy μ g, ?_⟩
  rintro r ⟨u, hu_meas, ⟨C, hC⟩, hle, rfl⟩
  obtain ⟨hgu, huexp⟩ := integrable_mul_and_exp_of_abs_le μ hg hu_meas hC
  exact Measure.integral_mul_le_entropy_of_integral_exp_le_one hg0 hg hglog hgu huexp hle

/-- **Variational duality for functional entropy**: on any probability space `(α, μ)`,
`funcEntropy μ g` equals the supremum of `∫ g * u dμ` over all bounded measurable `u : α → ℝ`
with `∫ exp u dμ ≤ 1`. -/
theorem funcEntropy_variational_duality {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * Real.log (g x)) μ) :
    funcEntropy μ g =
      sSup {r : ℝ | ∃ u : α → ℝ, Measurable u ∧ (∃ C, ∀ x, |u x| ≤ C) ∧
        ∫ x, Real.exp (u x) ∂μ ≤ 1 ∧ r = ∫ x, g x * u x ∂μ} := by
  set S : Set ℝ := {r : ℝ | ∃ u : α → ℝ, Measurable u ∧ (∃ C, ∀ x, |u x| ≤ C) ∧
    ∫ x, Real.exp (u x) ∂μ ≤ 1 ∧ r = ∫ x, g x * u x ∂μ}
  have hne : S.Nonempty := nonempty_variational_set μ g
  have hbdd : BddAbove S := bddAbove_variational_set hg0 hg hglog
  have hge : sSup S ≤ funcEntropy μ g := csSup_le hne fun r ⟨u, hu, ⟨C, hC⟩, hle, hr⟩ ↦ by
    obtain ⟨h1, h2⟩ := integrable_mul_and_exp_of_abs_le μ hg hu hC
    exact hr ▸ Measure.integral_mul_le_entropy_of_integral_exp_le_one hg0 hg hglog h1 h2 hle
  have h0_mem : (0 : ℝ) ∈ S := ⟨fun _ ↦ 0, measurable_const, ⟨0, fun _ ↦ by simp⟩,
    by simp, by simp⟩
  have hle : funcEntropy μ g ≤ sSup S := by
    rw [← ENNReal.ofReal_le_ofReal_iff (le_csSup hbdd h0_mem), funcEntropy_eq_measure_entropy,
      Measure.ofReal_entropy_eq_iSup_bounded_measurable hg0 hg hglog]
    refine iSup₂_le fun v hv_meas ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
    obtain ⟨hgv, hvexp⟩ := integrable_mul_and_exp_of_abs_le μ hg hv_meas hC
    have hv_pos : 0 < ∫ x, Real.exp (v x) ∂μ := integral_exp_pos hvexp
    set c : ℝ := Real.log (∫ x, Real.exp (v x) ∂μ)
    let u : α → ℝ := fun x ↦ v x - c
    have hu_exp : ∫ x, Real.exp (u x) ∂μ ≤ 1 := by
      rw [show (fun x ↦ Real.exp (u x)) = fun x ↦ Real.exp (v x) * (∫ y, Real.exp (v y) ∂μ)⁻¹ from
        funext fun x ↦ by dsimp only [u, c]; rw [Real.exp_sub, Real.exp_log hv_pos, div_eq_mul_inv],
        integral_mul_const, mul_inv_cancel₀ hv_pos.ne']
    have hgu_eq : ∫ x, g x * u x ∂μ =
        ∫ x, g x * v x ∂μ - (∫ x, g x ∂μ) * Real.log (∫ x, Real.exp (v x) ∂μ) := by
      rw [show (fun x ↦ g x * u x) = fun x ↦ g x * v x - g x * c from
        funext fun x ↦ by dsimp only [u]; ring, integral_sub hgv (hg.mul_const c),
        integral_mul_const]
    exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨u, hv_meas.sub measurable_const,
      ⟨C + |c|, fun x ↦ (abs_sub (v x) c).trans (add_le_add (hC x) le_rfl)⟩,
      hu_exp, hgu_eq.symm⟩)
  exact le_antisymm hle hge

end FunctionalEntropy

/-! ### 2. Product Tensorization & One-Coordinate Modified Log-Sobolev Inequalities -/

section TensorizationAndOneCoord

/-- **Tensorization of functional entropy on finite product probability spaces**: for any
nonnegative integrable observable `g` with `g * log g` integrable,
`Ent_P(g) ≤ ∑ i, ∫ Ent_{μ_i}(y ↦ g (update x i y)) dP(x)`. -/
theorem funcEntropy_tensorization_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {g : (∀ i, α i) → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g (Measure.pi μ))
    (hglog : Integrable (fun x ↦ g x * Real.log (g x)) (Measure.pi μ)) :
    funcEntropy (Measure.pi μ) g ≤
      ∑ i : ι, ∫ x, funcEntropy (μ i) (fun y ↦ g (Function.update x i y)) ∂Measure.pi μ :=
  Measure.entropy_pi_le μ hg_nonneg hg hglog

/-- **Exponential entropy tensorization**: for any bounded measurable observable `f` on a finite
product probability space and any `lam : ℝ`,
`Ent_P(exp (lam * f)) ≤ ∑ i, ∫ Ent_{μ_i}(y ↦ exp (lam * f (update x i y))) dP(x)`. -/
theorem funcEntropy_exp_tensorization_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {M : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M) (lam : ℝ) :
    funcEntropy (Measure.pi μ) (fun x ↦ Real.exp (lam * f x)) ≤
      ∑ i : ι, ∫ x, funcEntropy (μ i) (fun y ↦ Real.exp (lam * f (Function.update x i y)))
        ∂Measure.pi μ := by
  obtain ⟨hg, hglog⟩ := integrable_exp_and_mul_log_of_abs_le (Measure.pi μ) hf hM lam
  exact funcEntropy_tensorization_le μ (fun _ ↦ (Real.exp_pos _).le) hg hglog

/-- **One-coordinate modified log-Sobolev inequality (Rothaus--Holley--Stroock)**: for any bounded
measurable observable `g : β → ℝ` on a probability space `(β, ν)`, any `lam : ℝ`, and any constant
`a : ℝ`,
`Ent_ν(exp (lam * g)) ≤ ∫ exp (lam * g y) * bennettPhi (-lam * (g y - a)) dν(y)`. -/
theorem funcEntropy_exp_le_bennettPhi_const {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [IsProbabilityMeasure ν] {g : β → ℝ} {M : ℝ}
    (hg : Measurable g) (hM : ∀ y, |g y| ≤ M) (lam a : ℝ) :
    funcEntropy ν (fun y ↦ Real.exp (lam * g y)) ≤
      ∫ y, Real.exp (lam * g y) * bennettPhi (-lam * (g y - a)) ∂ν := by
  obtain ⟨hE, hElog⟩ := integrable_exp_and_mul_log_of_abs_le ν hg hM lam
  have hle := Measure.entropy_le_integral_entropyDefect (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    hE hElog (Real.exp_pos (lam * a))
  refine hle.trans_eq (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  dsimp only
  rw [entropyDefect_apply, Real.log_exp, Real.log_exp, bennettPhi_def]
  have hexp : Real.exp (lam * g y) * Real.exp (-lam * (g y - a)) = Real.exp (lam * a) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination -hexp

/-- **One-coordinate Hoeffding modified log-Sobolev inequality**: if a measurable observable
`g : β → ℝ` on `(β, ν)` has oscillation at most `c` (`∀ y y', |g y - g y'| ≤ c`),
then for every `lam : ℝ`,
`Ent_ν(exp (lam * g)) ≤ (c ^ 2 * lam ^ 2 / 8) * ∫ exp (lam * g y) dν(y)`. -/
theorem funcEntropy_exp_le_sq_div_eight_of_osc {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [IsProbabilityMeasure ν] {g : β → ℝ} {c : ℝ}
    (hg : Measurable g) (hosc : ∀ y y', |g y - g y'| ≤ c) (lam : ℝ) :
    funcEntropy ν (fun y ↦ Real.exp (lam * g y)) ≤
      (c ^ 2 * lam ^ 2 / 8) * ∫ y, Real.exp (lam * g y) ∂ν := by
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hbdd_below : BddBelow (Set.range g) := ⟨g y₀ - c, by
    rintro _ ⟨y, rfl⟩; linarith [(abs_le.mp (hosc y₀ y)).2]⟩
  set m : ℝ := sInf (Set.range g) + c / 2
  let g₀ : β → ℝ := fun y ↦ g y - m
  have hg₀_meas : Measurable g₀ := hg.sub measurable_const
  have hg₀_bdd : ∀ y, |g₀ y| ≤ c / 2 := fun y ↦ by
    have hlow : sInf (Set.range g) ≤ g y := csInf_le hbdd_below ⟨y, rfl⟩
    have hhigh : g y - c ≤ sInf (Set.range g) := le_csInf ⟨g y₀, ⟨y₀, rfl⟩⟩ (by
      rintro _ ⟨y', rfl⟩; linarith [(abs_le.mp (hosc y y')).2])
    exact abs_le.mpr ⟨by dsimp only [g₀, m]; linarith, by dsimp only [g₀, m]; linarith⟩
  obtain ⟨hE₀, hE₀log⟩ := integrable_exp_and_mul_log_of_abs_le ν hg₀_meas hg₀_bdd lam
  rw [show (fun y ↦ Real.exp (lam * g y)) =
      fun y ↦ Real.exp (lam * m) * Real.exp (lam * g₀ y) from
    funext fun y ↦ by dsimp only [g₀]; rw [← Real.exp_add]; congr 1; ring,
    funcEntropy_const_mul (Real.exp_nonneg _) hE₀ hE₀log, integral_const_mul]
  suffices hmain : funcEntropy ν (fun y ↦ Real.exp (lam * g₀ y)) ≤
      (c ^ 2 * lam ^ 2 / 8) * ∫ y, Real.exp (lam * g₀ y) ∂ν by
    nlinarith [Real.exp_pos (lam * m)]
  have hE_int : ∀ s : ℝ, Integrable (fun y ↦ Real.exp (s * g₀ y)) ν := fun s ↦
    (integrable_exp_and_mul_log_of_abs_le ν hg₀_meas hg₀_bdd s).1
  have hmem : ∀ s : ℝ, s ∈ interior (integrableExpSet g₀ ν) := fun s ↦ by
    rw [integrableExpSet_eq_univ hE_int, interior_univ]; trivial
  let φ : ℝ → ℝ := fun s ↦ mgf g₀ ν s
  let φ₁ : ℝ → ℝ := fun s ↦ iteratedDeriv 1 (mgf g₀ ν) s
  let F : ℝ → ℝ := fun s ↦ Real.log (φ s)
  have hφ_pos : ∀ s : ℝ, 0 < φ s := fun s ↦ integral_exp_pos (hE_int s)
  have hφ₁_eq : ∀ s : ℝ, φ₁ s = ∫ y, g₀ y * Real.exp (s * g₀ y) ∂ν := fun s ↦ by
    simpa [φ₁] using iteratedDeriv_mgf (hmem s) 1
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ₁ s) s := fun s ↦ by
    rw [hφ₁_eq s]; exact hasDerivAt_mgf (hmem s)
  have hφ₁_deriv : ∀ s : ℝ, HasDerivAt φ₁ (∫ y, g₀ y ^ 2 * Real.exp (s * g₀ y) ∂ν) s := fun s ↦
    hasDerivAt_iteratedDeriv_mgf (hmem s) 1
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (φ₁ s / φ s) s := fun s ↦
    (hφ_deriv s).log (hφ_pos s).ne'
  have hF'_deriv : ∀ s : ℝ, HasDerivAt (fun t ↦ φ₁ t / φ t)
      (((∫ y, g₀ y ^ 2 * Real.exp (s * g₀ y) ∂ν) * φ s - φ₁ s ^ 2) / φ s ^ 2) s := fun s ↦ by
    convert (hφ₁_deriv s).div (hφ_deriv s) (hφ_pos s).ne' using 1; ring
  have hF''_le : ∀ s : ℝ, ((∫ y, g₀ y ^ 2 * Real.exp (s * g₀ y) ∂ν) * φ s - φ₁ s ^ 2) /
      φ s ^ 2 ≤ c ^ 2 / 4 := fun s ↦ by
    have hsq_le : ∀ y, g₀ y ^ 2 * Real.exp (s * g₀ y) ≤ (c / 2) ^ 2 * Real.exp (s * g₀ y) :=
      fun y ↦ mul_le_mul_of_nonneg_right
        (by rw [← sq_abs (g₀ y)]; exact pow_le_pow_left₀ (abs_nonneg _) (hg₀_bdd y) 2)
        (Real.exp_nonneg _)
    have hsq_int : Integrable (fun y ↦ g₀ y ^ 2 * Real.exp (s * g₀ y)) ν :=
      ((hE_int s).const_mul ((c / 2) ^ 2)).mono'
        (((hg₀_meas.pow_const 2).mul (hg₀_meas.const_mul s).exp).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]; exact hsq_le y)
    have hφ₂_le : ∫ y, g₀ y ^ 2 * Real.exp (s * g₀ y) ∂ν ≤ (c ^ 2 / 4) * φ s := by
      have h1 := integral_mono hsq_int ((hE_int s).const_mul ((c / 2) ^ 2)) hsq_le
      rw [integral_const_mul] at h1; dsimp only [φ, mgf]; linarith
    rw [div_le_iff₀ (sq_pos_of_pos (hφ_pos s))]
    nlinarith [sq_nonneg (φ₁ s), hφ_pos s]
  let k : ℝ → ℝ := fun s ↦ s * (φ₁ s / φ s) - F s - c ^ 2 * s ^ 2 / 8
  have hk_deriv : ∀ s : ℝ, HasDerivAt k (s * (((∫ y, g₀ y ^ 2 * Real.exp (s * g₀ y) ∂ν) * φ s -
      φ₁ s ^ 2) / φ s ^ 2 - c ^ 2 / 4)) s := fun s ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ c ^ 2 * t ^ 2 / 8) (c ^ 2 * s / 4) s :=
      (((hasDerivAt_pow 2 s).const_mul (c ^ 2)).div_const 8).congr_deriv (by ring)
    exact (((hasDerivAt_id s).mul (hF'_deriv s)).sub (hF_deriv s)).sub h2 |>.congr_deriv
      (by simp only [id_eq]; ring)
  have hk0 : k 0 = 0 := by simp [k, F, φ, mgf]
  have hk_nonpos : k lam ≤ 0 := by
    rcases le_total 0 lam with hlam | hlam
    · have hanti : AntitoneOn k (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ ↦ (hk_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hk_deriv s).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hk_deriv s).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (interior_subset hs) (sub_nonpos.mpr (hF''_le s)))
      simpa [hk0] using hanti (le_rfl : (0 : ℝ) ∈ Ici 0) hlam hlam
    · have hmono : MonotoneOn k (Iic 0) := monotoneOn_of_deriv_nonneg (convex_Iic 0)
        (fun s _ ↦ (hk_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hk_deriv s).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hk_deriv s).deriv]
          exact mul_nonneg_of_nonpos_of_nonpos (interior_subset hs) (sub_nonpos.mpr (hF''_le s)))
      simpa [hk0] using hmono hlam (le_rfl : (0 : ℝ) ∈ Iic 0) hlam
  have hent_eq : funcEntropy ν (fun y ↦ Real.exp (lam * g₀ y)) =
      φ lam * (lam * (φ₁ lam / φ lam) - F lam) := by
    rw [funcEntropy_def]
    simp_rw [show ∀ y, Real.exp (lam * g₀ y) * Real.log (Real.exp (lam * g₀ y)) =
      lam * (g₀ y * Real.exp (lam * g₀ y)) from fun y ↦ by rw [Real.log_exp]; ring,
      integral_const_mul, ← hφ₁_eq lam]
    change lam * φ₁ lam - φ lam * F lam = φ lam * (lam * (φ₁ lam / φ lam) - F lam)
    field_simp [(hφ_pos lam).ne']
  rw [hent_eq]
  have hmul := mul_le_mul_of_nonneg_left hk_nonpos (hφ_pos lam).le
  dsimp only [k, φ, mgf] at hmul ⊢; linarith

end TensorizationAndOneCoord

/-! ### 3. The Herbst Differential-Inequality Argument -/

section HerbstArgument

private lemma tendsto_const_mul_sq_div_self (c : ℝ) :
    Tendsto (fun s : ℝ ↦ (c * s ^ 2) / s) (𝓝[>] 0) (𝓝 0) := by
  have hc : Tendsto (fun s : ℝ ↦ c * s) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (fun s : ℝ ↦ s) (𝓝 0) (𝓝 0)).const_mul c).mono_left
      nhdsWithin_le_nhds
  exact hc.congr' (eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ by
    dsimp; field_simp [hs.ne'])

/-- **General Herbst differential inequality on `(0, T]`**: if `Z` has finite exponential moments
of all orders, `ψ` is differentiable on `(0, T]` with `ψ s / s → 0` as `s → 0⁺`, and
`Ent_P(exp (s * Z)) ≤ (s * ψ' s - ψ s) * ∫ exp (s * Z) dP` for all `s ∈ (0, T)`, then
`Real.log (∫ exp (T * (Z - E[Z])) dP) ≤ ψ T`. -/
theorem herbst_log_mgf_le_of_entropy_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hexp : ∀ s : ℝ, Integrable (fun ω ↦ Real.exp (s * Z ω)) P)
    {T : ℝ} (hT : 0 < T) {ψ ψ' : ℝ → ℝ}
    (hψ_deriv : ∀ s ∈ Ioc (0 : ℝ) T, HasDerivAt ψ (ψ' s) s)
    (hψ_tend : Tendsto (fun s ↦ ψ s / s) (𝓝[>] 0) (𝓝 0))
    (hLSI : ∀ s ∈ Ioo (0 : ℝ) T,
      funcEntropy P (fun ω ↦ Real.exp (s * Z ω)) ≤
        (s * ψ' s - ψ s) * ∫ ω, Real.exp (s * Z ω) ∂P) :
    Real.log (∫ ω, Real.exp (T * (Z ω - ∫ y, Z y ∂P)) ∂P) ≤ ψ T := by
  set μZ : ℝ := ∫ y, Z y ∂P
  let φ : ℝ → ℝ := fun s ↦ mgf Z P s
  let F : ℝ → ℝ := fun s ↦ Real.log (φ s)
  have hmem : ∀ s : ℝ, s ∈ interior (integrableExpSet Z P) := fun s ↦ by
    rw [integrableExpSet_eq_univ hexp, interior_univ]; trivial
  have hφ_pos : ∀ s : ℝ, 0 < φ s := fun s ↦ integral_exp_pos (hexp s)
  have hF_deriv : ∀ s : ℝ, HasDerivAt F ((∫ ω, Z ω * Real.exp (s * Z ω) ∂P) / φ s) s :=
    fun s ↦ (hasDerivAt_mgf (hmem s)).log (hφ_pos s).ne'
  let h : ℝ → ℝ := fun s ↦ (F s - ψ s) / s - μZ
  have hh_deriv : ∀ s ∈ Ioc (0 : ℝ) T, HasDerivAt h
      ((((∫ ω, Z ω * Real.exp (s * Z ω) ∂P) / φ s - ψ' s) * s - (F s - ψ s) * 1) / s ^ 2) s :=
    fun s hs ↦ (((hF_deriv s).sub (hψ_deriv s hs)).div (hasDerivAt_id s) hs.1.ne').sub_const μZ
  have hh_deriv_nonpos : ∀ s ∈ Ioo (0 : ℝ) T, deriv h s ≤ 0 := fun s hs ↦ by
    rw [(hh_deriv s ⟨hs.1, hs.2.le⟩).deriv]
    have hlsi := hLSI s hs
    rw [funcEntropy_def] at hlsi
    simp_rw [show ∀ ω, Real.exp (s * Z ω) * Real.log (Real.exp (s * Z ω)) =
      s * (Z ω * Real.exp (s * Z ω)) from fun ω ↦ by rw [Real.log_exp]; ring,
      integral_const_mul] at hlsi
    set I : ℝ := ∫ ω, Z ω * Real.exp (s * Z ω) ∂P
    rw [show (((I / φ s - ψ' s) * s - (F s - ψ s) * 1) / s ^ 2) =
        (s * I - φ s * F s - (s * ψ' s - ψ s) * φ s) / (s ^ 2 * φ s) from by
      field_simp [hs.1.ne', (hφ_pos s).ne']; ring]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_nonneg (sq_nonneg s) (hφ_pos s).le)
    dsimp only [F, φ, mgf] at hlsi ⊢; linarith
  have hh_anti : AntitoneOn h (Ioc 0 T) := antitoneOn_of_deriv_nonpos (convex_Ioc 0 T)
    (fun s hs ↦ (hh_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ by
      rw [interior_Ioc] at hs
      exact (hh_deriv s ⟨hs.1, hs.2.le⟩).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [interior_Ioc] at hs; exact hh_deriv_nonpos s hs)
  have hF0 : F 0 = 0 := by simp [F, φ, mgf]
  have hdiv_tend : Tendsto (fun s ↦ F s / s) (𝓝[>] 0) (𝓝 μZ) :=
    ((hasDerivAt_iff_tendsto_slope.mp (by simpa [φ, mgf, μZ] using hF_deriv 0)).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hs ↦ ne_of_gt hs)).congr
      fun s ↦ by simp [slope_def_field, hF0]
  have hh_tend : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    have hsub := (hdiv_tend.sub hψ_tend).sub (tendsto_const_nhds (x := μZ))
    rw [sub_zero, sub_self] at hsub; exact hsub.congr fun s ↦ by dsimp only [h]; ring
  have hh_le : h T ≤ 0 := ge_of_tendsto hh_tend <|
    eventually_of_mem (Ioo_mem_nhdsGT hT) fun s hs ↦ hh_anti ⟨hs.1, hs.2.le⟩ ⟨hT, le_rfl⟩ hs.2.le
  have hFT : F T - T * μZ ≤ ψ T := by
    have hmul := mul_le_mul_of_nonneg_left hh_le hT.le
    have hrew : T * h T = F T - T * μZ - ψ T := by dsimp only [h]; field_simp [hT.ne']; ring
    linarith
  rw [show (fun ω ↦ Real.exp (T * (Z ω - μZ))) =
      fun ω ↦ Real.exp (-(T * μZ)) * Real.exp (T * Z ω) from
    funext fun ω ↦ by rw [← Real.exp_add]; congr 1; ring, integral_const_mul]
  change Real.log (Real.exp (-(T * μZ)) * φ T) ≤ ψ T
  rw [Real.log_mul (Real.exp_pos _).ne' (hφ_pos T).ne', Real.log_exp]
  dsimp only [F] at hFT; linarith

/-- **One-sided Herbst MGF bound**: if `Z` has finite exponential moments of all orders and
satisfies the one-sided quadratic modified log-Sobolev inequality
`Ent_P(exp (s * Z)) ≤ (v * s ^ 2 / 2) * ∫ exp (s * Z) dP` for all `s > 0`, then for every
`lam ≥ 0`, `∫ exp (lam * (Z - E[Z])) dP ≤ exp (v * lam ^ 2 / 2)`. -/
theorem herbst_mgf_le_of_modifiedLSI_oneSided {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {v : ℝ}
    (_hZ : Measurable Z) (hexp : ∀ s : ℝ, Integrable (fun ω ↦ Real.exp (s * Z ω)) P)
    (_hv : 0 ≤ v)
    (hLSI : ∀ s : ℝ, 0 < s →
      funcEntropy P (fun ω ↦ Real.exp (s * Z ω)) ≤
        (v * s ^ 2 / 2) * ∫ ω, Real.exp (s * Z ω) ∂P)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, Real.exp (lam * (Z ω - ∫ y, Z y ∂P)) ∂P ≤ Real.exp (v * lam ^ 2 / 2) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp
  have hlog := herbst_log_mgf_le_of_entropy_le hexp hlam_pos
    (ψ := fun s ↦ (v / 2) * s ^ 2) (ψ' := fun s ↦ v * s)
    (fun s _ ↦ ((hasDerivAt_pow 2 s).const_mul (v / 2)).congr_deriv (by ring))
    (tendsto_const_mul_sq_div_self (v / 2))
    (fun s hs ↦ (hLSI s hs.1).trans_eq (by congr 1; ring))
  rw [← Real.exp_log (integral_exp_pos (integrable_exp_mul_sub_const hexp lam (∫ y, Z y ∂P)))]
  exact Real.exp_le_exp.mpr (hlog.trans_eq (by ring))

/-- **Two-sided Herbst sub-Gaussian theorem**: if `Z` has finite exponential moments of all orders
and satisfies the two-sided quadratic modified log-Sobolev inequality
`Ent_P(exp (s * Z)) ≤ (v * s ^ 2 / 2) * ∫ exp (s * Z) dP` for all `s : ℝ` (`v ≥ 0`), then
`Z - E[Z]` has sub-Gaussian MGF with variance proxy `v.toNNReal`. -/
theorem herbst_subgaussian_of_modifiedLSI {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {v : ℝ}
    (hZ : Measurable Z) (hexp : ∀ s : ℝ, Integrable (fun ω ↦ Real.exp (s * Z ω)) P)
    (hv : 0 ≤ v)
    (hLSI : ∀ s : ℝ,
      funcEntropy P (fun ω ↦ Real.exp (s * Z ω)) ≤
        (v * s ^ 2 / 2) * ∫ ω, Real.exp (s * Z ω) ∂P) :
    HasSubgaussianMGF (fun ω ↦ Z ω - ∫ y, Z y ∂P) v.toNNReal P := by
  set μZ : ℝ := ∫ y, Z y ∂P
  refine ⟨fun t ↦ integrable_exp_mul_sub_const hexp t μZ, fun t ↦ ?_⟩
  rw [mgf, Real.coe_toNNReal v hv]
  rcases le_total 0 t with ht | ht
  · exact herbst_mgf_le_of_modifiedLSI_oneSided hZ hexp hv (fun s _ ↦ hLSI s) ht
  · have hneg_mgf := herbst_mgf_le_of_modifiedLSI_oneSided hZ.neg
      (fun s ↦ by simpa [mul_neg, neg_mul] using hexp (-s)) hv
      (fun s _ ↦ by
        rw [show (fun ω ↦ Real.exp (s * (-Z) ω)) = fun ω ↦ Real.exp ((-s) * Z ω) from
          funext fun ω ↦ by simp only [Pi.neg_apply]; ring_nf]
        simpa [neg_sq] using hLSI (-s))
      (neg_nonneg.mpr ht)
    rwa [show (fun ω ↦ Real.exp ((-t) * ((-Z) ω - ∫ y, (-Z) y ∂P))) =
        fun ω ↦ Real.exp (t * (Z ω - μZ)) from
      funext fun ω ↦ by simp only [Pi.neg_apply, integral_neg, μZ]; ring_nf,
      neg_sq] at hneg_mgf

/-- Sub-Gaussian upper-tail bound from a two-sided quadratic modified log-Sobolev inequality. -/
theorem herbst_subgaussian_upper_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {v t : ℝ}
    (hZ : Measurable Z) (hexp : ∀ s : ℝ, Integrable (fun ω ↦ Real.exp (s * Z ω)) P)
    (hv : 0 ≤ v)
    (hLSI : ∀ s : ℝ,
      funcEntropy P (fun ω ↦ Real.exp (s * Z ω)) ≤
        (v * s ^ 2 / 2) * ∫ ω, Real.exp (s * Z ω) ∂P)
    (ht : 0 ≤ t) :
    P.real {ω | t ≤ Z ω - ∫ y, Z y ∂P} ≤ Real.exp (-t ^ 2 / (2 * v)) := by
  simpa [Real.coe_toNNReal v hv] using
    (herbst_subgaussian_of_modifiedLSI hZ hexp hv hLSI).measure_ge_le ht

/-- Sub-Gaussian lower-tail bound from a two-sided quadratic modified log-Sobolev inequality. -/
theorem herbst_subgaussian_lower_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {v t : ℝ}
    (hZ : Measurable Z) (hexp : ∀ s : ℝ, Integrable (fun ω ↦ Real.exp (s * Z ω)) P)
    (hv : 0 ≤ v)
    (hLSI : ∀ s : ℝ,
      funcEntropy P (fun ω ↦ Real.exp (s * Z ω)) ≤
        (v * s ^ 2 / 2) * ∫ ω, Real.exp (s * Z ω) ∂P)
    (ht : 0 ≤ t) :
    P.real {ω | Z ω - ∫ y, Z y ∂P ≤ -t} ≤ Real.exp (-t ^ 2 / (2 * v)) := by
  rw [show {ω | Z ω - ∫ y, Z y ∂P ≤ -t} = {ω | t ≤ -(Z ω - ∫ y, Z y ∂P)} from by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith]
  simpa [Real.coe_toNNReal v hv] using
    (herbst_subgaussian_of_modifiedLSI hZ hexp hv hLSI).neg.measure_ge_le ht

/-- Two-sided sub-Gaussian tail bound from a two-sided quadratic modified log-Sobolev
inequality. -/
theorem herbst_subgaussian_abs_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {v t : ℝ}
    (hZ : Measurable Z) (hexp : ∀ s : ℝ, Integrable (fun ω ↦ Real.exp (s * Z ω)) P)
    (hv : 0 ≤ v)
    (hLSI : ∀ s : ℝ,
      funcEntropy P (fun ω ↦ Real.exp (s * Z ω)) ≤
        (v * s ^ 2 / 2) * ∫ ω, Real.exp (s * Z ω) ∂P)
    (ht : 0 ≤ t) :
    P.real {ω | t ≤ |Z ω - ∫ y, Z y ∂P|} ≤ 2 * Real.exp (-t ^ 2 / (2 * v)) := by
  rw [show {ω | t ≤ |Z ω - ∫ y, Z y ∂P|} =
      {ω | t ≤ Z ω - ∫ y, Z y ∂P} ∪ {ω | Z ω - ∫ y, Z y ∂P ≤ -t} from by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
    exact ⟨fun h ↦ h.imp id (fun h' ↦ by linarith), fun h ↦ h.imp id (fun h' ↦ by linarith)⟩]
  exact (measureReal_union_le _ _).trans ((add_le_add
    (herbst_subgaussian_upper_tail hZ hexp hv hLSI ht)
    (herbst_subgaussian_lower_tail hZ hexp hv hLSI ht)).trans_eq (by ring))

/-- **Poissonian Herbst MGF bound**: if `Z` has finite exponential moments of all orders and
satisfies `Ent_P(exp (s * Z)) ≤ v * (s * exp s - exp s + 1) * ∫ exp (s * Z) dP` for all `s > 0`
(`v ≥ 0`), then `∫ exp (lam * (Z - E[Z])) dP ≤ exp (v * bennettPhi lam)` for all `lam ≥ 0`. -/
theorem herbst_poisson_mgf_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {v : ℝ}
    (_hZ : Measurable Z) (hexp : ∀ s : ℝ, Integrable (fun ω ↦ Real.exp (s * Z ω)) P)
    (_hv : 0 ≤ v)
    (hLSI : ∀ s : ℝ, 0 < s →
      funcEntropy P (fun ω ↦ Real.exp (s * Z ω)) ≤
        v * (s * Real.exp s - Real.exp s + 1) * ∫ ω, Real.exp (s * Z ω) ∂P)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, Real.exp (lam * (Z ω - ∫ y, Z y ∂P)) ∂P ≤ Real.exp (v * bennettPhi lam) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp
  have hb_deriv : ∀ s : ℝ, HasDerivAt bennettPhi (Real.exp s - 1) s := fun s ↦ by
    rw [show bennettPhi = fun x ↦ Real.exp x - 1 - x from funext bennettPhi_def]
    exact ((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id s)
  have hlog := herbst_log_mgf_le_of_entropy_le hexp hlam_pos
    (ψ := fun s ↦ v * bennettPhi s) (ψ' := fun s ↦ v * (Real.exp s - 1))
    (fun s _ ↦ (hb_deriv s).const_mul v)
    (by
      have hb_tend : Tendsto (fun s ↦ bennettPhi s / s) (𝓝[>] 0) (𝓝 0) :=
        ((hasDerivAt_iff_tendsto_slope.mp (by simpa using hb_deriv 0)).mono_left
          (nhdsWithin_mono (0 : ℝ) fun _ hs ↦ ne_of_gt hs)).congr
          fun s ↦ by simp [slope_def_field]
      simpa [mul_div_assoc] using hb_tend.const_mul v)
    (fun s hs ↦ (hLSI s hs.1).trans_eq (by congr 1; rw [bennettPhi_def]; ring))
  rw [← Real.exp_log (integral_exp_pos (integrable_exp_mul_sub_const hexp lam (∫ y, Z y ∂P)))]
  exact Real.exp_le_exp.mpr hlog

/-- **Poissonian Herbst tail bound**: under the Poissonian modified log-Sobolev inequality with
`v > 0`, `P.real {ω | t ≤ Z ω - E[Z]} ≤ exp (-v * bennettRate (t / v))` for every `t ≥ 0`. -/
theorem herbst_poisson_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {v t : ℝ}
    (hZ : Measurable Z) (hexp : ∀ s : ℝ, Integrable (fun ω ↦ Real.exp (s * Z ω)) P)
    (hv : 0 < v)
    (hLSI : ∀ s : ℝ, 0 < s →
      funcEntropy P (fun ω ↦ Real.exp (s * Z ω)) ≤
        v * (s * Real.exp s - Real.exp s + 1) * ∫ ω, Real.exp (s * Z ω) ∂P)
    (ht : 0 ≤ t) :
    P.real {ω | t ≤ Z ω - ∫ y, Z y ∂P} ≤ Real.exp (-v * bennettRate (t / v)) := by
  set μZ : ℝ := ∫ y, Z y ∂P
  set lam : ℝ := Real.log (1 + t / v)
  have hlam : 0 ≤ lam := Real.log_nonneg (by linarith [div_nonneg ht hv.le])
  have hchernoff := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω ↦ Z ω - μZ) t hlam
    (integrable_exp_mul_sub_const hexp lam μZ)
  refine hchernoff.trans
    ((mul_le_mul_of_nonneg_left (herbst_poisson_mgf_le hZ hexp hv.le hLSI hlam)
      (Real.exp_nonneg _)).trans_eq ?_)
  rw [← Real.exp_add]; congr 1
  have hleg := mul_sub_bennettPhi_log_one_add (by linarith [div_nonneg ht hv.le] : -1 < t / v)
  rw [show -lam * t + v * bennettPhi lam = -v * (lam * (t / v) - bennettPhi lam) from by
    field_simp [hv.ne']; ring, hleg]

/-- **Sub-gamma Herbst differential inequality**: if a bounded measurable random variable `Z`
satisfies the sharp `s ^ 2 / 2` linear modified log-Sobolev inequality
`Ent_P(exp (s * Z)) ≤ (s ^ 2 / 2) * ∫ exp (s * Z) * (a * Z + b) dP` for all `s ∈ (0, 2 / a)`,
then `Z - E[Z]` satisfies `HasSubGammaMGF` with variance factor `(a * E[Z] + b).toNNReal` and
scale parameter `(a / 2).toNNReal`. -/
theorem herbst_subGamma_of_linear_modifiedLSI {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {M a b : ℝ}
    (hZ : Measurable Z) (hM : ∀ ω, |Z ω| ≤ M) (ha : 0 < a)
    (hv : 0 ≤ a * (∫ y, Z y ∂P) + b)
    (hLSI : ∀ s : ℝ, 0 < s → s < 2 / a →
      funcEntropy P (fun ω ↦ Real.exp (s * Z ω)) ≤
        (s ^ 2 / 2) * ∫ ω, Real.exp (s * Z ω) * (a * Z ω + b) ∂P) :
    HasSubGammaMGF (fun ω ↦ Z ω - ∫ y, Z y ∂P)
      (Real.toNNReal (a * (∫ y, Z y ∂P) + b)) (Real.toNNReal (a / 2)) P := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hv2 : 0 ≤ (a / 2) * (∫ y, Z y ∂P) + (b / 2) := by linarith
  have hsg := PaperLib.ProbabilityTheory.hasSubGammaMGF_sub_integral_of_entropy_exp_le
    hZ hM ha2 hv2 fun lam h0 hlt ↦ by
      have h1 := hLSI lam h0 (hlt.trans_eq (by field_simp [ha.ne']))
      rw [funcEntropy_eq_measure_entropy] at h1
      refine h1.trans_eq ?_
      rw [show (fun ω ↦ Real.exp (lam * Z ω) * ((a / 2) * Z ω + b / 2)) =
          fun ω ↦ (1 / 2 : ℝ) * (Real.exp (lam * Z ω) * (a * Z ω + b)) from
        funext fun ω ↦ by ring, integral_const_mul]
      ring
  have hveq : (⟨2 * ((a / 2) * (∫ y, Z y ∂P) + b / 2), by linarith⟩ : ℝ≥0) =
      Real.toNNReal (a * (∫ y, Z y ∂P) + b) := by
    ext; simp [Real.coe_toNNReal _ hv]; ring
  have hceq : (⟨a / 2, ha2.le⟩ : ℝ≥0) = Real.toNNReal (a / 2) := by
    ext; simp [Real.coe_toNNReal _ ha2.le]
  rwa [hveq, hceq] at hsg

end HerbstArgument

/-! ### 4. McDiarmid's Inequality via Entropy Tensorization + Herbst -/

section McDiarmidViaHerbst

/-- **McDiarmid modified log-Sobolev inequality**: if `f` is measurable on a finite product
probability space and satisfies `HasBoundedDifferences f c`, then for every `s : ℝ`,
`Ent_P(exp (s * f)) ≤ (((∑ i, c i ^ 2) / 4) * s ^ 2 / 2) * ∫ exp (s * f) dP`. -/
theorem mcdiarmid_modifiedLSI_of_boundedDiff {ι : Type*} [Fintype ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {c : ι → ℝ} (hf : Measurable f) (hbd : HasBoundedDifferences f c)
    (s : ℝ) :
    funcEntropy (Measure.pi μ) (fun x ↦ Real.exp (s * f x)) ≤
      (((∑ i : ι, c i ^ 2) / 4) * s ^ 2 / 2) * ∫ x, Real.exp (s * f x) ∂Measure.pi μ := by
  classical
  set P := Measure.pi μ
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure P
  have hM : ∀ x, |f x| ≤ (∑ i : ι, c i) + |f x₀| := fun x ↦ hbd.abs_le_sum_add_abs x₀ x
  obtain ⟨hE_int, hElog_int⟩ := integrable_exp_and_mul_log_of_abs_le P hf hM s
  have hslice_int : ∀ i : ι,
      Integrable (fun x ↦ funcEntropy (μ i)
        (fun y ↦ Real.exp (s * f (Function.update x i y)))) P := fun i ↦
    Measure.integrable_entropy_update_pi μ (fun _ ↦ (Real.exp_pos _).le) hE_int hElog_int i
  have hcoord_int : ∀ i : ι,
      Integrable (fun x ↦ (c i ^ 2 * s ^ 2 / 8) *
        ∫ y, Real.exp (s * f (Function.update x i y)) ∂μ i) P := fun i ↦
    ((TauCeti.measurePreserving_update_prod_pi μ i).integrable_comp_of_integrable
      hE_int).integral_prod_left.const_mul _
  calc funcEntropy P (fun x ↦ Real.exp (s * f x))
      ≤ ∑ i : ι, ∫ x, funcEntropy (μ i)
          (fun y ↦ Real.exp (s * f (Function.update x i y))) ∂P :=
        funcEntropy_exp_tensorization_le μ hf hM s
    _ ≤ ∑ i : ι, ∫ x, (c i ^ 2 * s ^ 2 / 8) *
          ∫ y, Real.exp (s * f (Function.update x i y)) ∂μ i ∂P := by
        refine Finset.sum_le_sum fun i _ ↦ integral_mono (hslice_int i) (hcoord_int i) fun x ↦ ?_
        exact funcEntropy_exp_le_sq_div_eight_of_osc
          (hf.comp (measurable_update_second_h x i)) (fun y y' ↦
            hasBoundedDifferences_iff.mp hbd i (Function.update x i y)
              (Function.update x i y') fun j hji ↦ by simp [Function.update_of_ne hji]) s
    _ = ∑ i : ι, (c i ^ 2 * s ^ 2 / 8) * ∫ x, Real.exp (s * f x) ∂P := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_const_mul, TauCeti.integral_integral_update_pi μ i hE_int]
    _ = (((∑ i : ι, c i ^ 2) / 4) * s ^ 2 / 2) * ∫ x, Real.exp (s * f x) ∂P := by
        rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul]; ring

/-- **McDiarmid's sub-Gaussian MGF bound via entropy tensorization and Herbst**: if `f` is
measurable with `HasBoundedDifferences f c`, then `f - E[f]` has sub-Gaussian MGF with variance
proxy `((∑ i, c i ^ 2) / 4).toNNReal`. -/
theorem mcdiarmid_subgaussian_via_herbst {ι : Type*} [Fintype ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {c : ι → ℝ} (hf : Measurable f) (hbd : HasBoundedDifferences f c) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi μ)
      (((∑ i : ι, c i ^ 2) / 4).toNNReal) (Measure.pi μ) := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (Measure.pi μ)
  have hM : ∀ x, |f x| ≤ (∑ i : ι, c i) + |f x₀| := fun x ↦ hbd.abs_le_sum_add_abs x₀ x
  exact herbst_subgaussian_of_modifiedLSI hf
    (fun s ↦ (integrable_exp_and_mul_log_of_abs_le (Measure.pi μ) hf hM s).1)
    (div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)) (by norm_num))
    (fun s ↦ mcdiarmid_modifiedLSI_of_boundedDiff μ hf hbd s)

/-- **McDiarmid's one-sided and two-sided concentration inequalities via the entropy method**:
if `f` is measurable with `HasBoundedDifferences f c` and `t ≥ 0`, then upper, lower, and two-sided
deviations satisfy the classical `exp (-2 * t ^ 2 / ∑ i, c i ^ 2)` bounds. -/
theorem mcdiarmid_tail_via_herbst {ι : Type*} [Fintype ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {c : ι → ℝ} (hf : Measurable f) (hbd : HasBoundedDifferences f c)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤
        Real.exp (-2 * t ^ 2 / ∑ i : ι, c i ^ 2) ∧
      (Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -t} ≤
        Real.exp (-2 * t ^ 2 / ∑ i : ι, c i ^ 2) ∧
      (Measure.pi μ).real {x | t ≤ |f x - ∫ y, f y ∂Measure.pi μ|} ≤
        2 * Real.exp (-2 * t ^ 2 / ∑ i : ι, c i ^ 2) := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (Measure.pi μ)
  have hM : ∀ x, |f x| ≤ (∑ i : ι, c i) + |f x₀| := fun x ↦ hbd.abs_le_sum_add_abs x₀ x
  have hexp : ∀ s : ℝ, Integrable (fun x ↦ Real.exp (s * f x)) (Measure.pi μ) := fun s ↦
    (integrable_exp_and_mul_log_of_abs_le (Measure.pi μ) hf hM s).1
  have hv : 0 ≤ (∑ i : ι, c i ^ 2) / 4 :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)) (by norm_num)
  have hlsi := fun s ↦ mcdiarmid_modifiedLSI_of_boundedDiff μ hf hbd s
  have harg : -t ^ 2 / (2 * ((∑ i : ι, c i ^ 2) / 4)) = -2 * t ^ 2 / ∑ i : ι, c i ^ 2 := by
    by_cases hsum : ∑ i : ι, c i ^ 2 = 0
    · simp [hsum]
    · field_simp [hsum]; ring
  exact ⟨by simpa [harg] using herbst_subgaussian_upper_tail hf hexp hv hlsi ht,
    by simpa [harg] using herbst_subgaussian_lower_tail hf hexp hv hlsi ht,
    by simpa [harg] using herbst_subgaussian_abs_tail hf hexp hv hlsi ht⟩

end McDiarmidViaHerbst

end ProbabilityTheory.ProductEntropyMethod
