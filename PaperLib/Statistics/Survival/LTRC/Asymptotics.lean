module

public import PaperLib.Statistics.Survival.LTRC.Basic
public import PaperLib.Statistics.Survival.LTRC.UniformRates

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Moments.Pi

/-!
# Uniform Consistency and Duhamel Linear Representations for LTRC Estimators

Asymptotic theory for left-truncated and right-censored (LTRC) counting processes and product-limit
estimators on a compact observation window $[a, \tau]$:

1. **Window LTRC Counting Process Integrals and Martingale Centering**:
   population at-risk function `ltrcAtRiskProb`, empirical at-risk proportion `ltrcEmpAtRisk`,
   cumulative hazard `ltrcCumHazard`, window survival `ltrcWindowSurvival`, centered
   counting-process integral `ltrcCenteredIntegral`, influence function `ltrcSurvivalInfluence`,
   Duhamel linear representation remainder `ltrcWindowPLRemainder`, uniform
   $O_{\mathbb{P}}(n^{-7/24})$ convergence of `ltrcEmpAtRisk`, and martingale centering and
   uniform convergence of centered counting-process averages `ltrcCenteredIntegral`.
2. **Gill–Duhamel Nelson–Aalen Decomposition and Exponential Taylor Bounds**:
   exact algebraic decomposition `ltrcWindowNelsonAalen_sub_eq`, uniform
   $O_{\mathbb{P}}(n^{-7/24})$ convergence `isUniformRateOn_ltrc_nelsonAalen` for the window
   Nelson–Aalen estimator, and quantitative exponential Lipschitz and quadratic Taylor remainder
   bounds `exp_neg_sub_le_of_nonneg` and `exp_neg_quadratic_taylor`.

## Main declarations

- `ProbabilityTheory.ltrcAtRiskProb`, `ProbabilityTheory.ltrcEmpAtRisk`,
  `ProbabilityTheory.ltrcCumHazard`, `ProbabilityTheory.ltrcWindowSurvival`,
  `ProbabilityTheory.ltrcCenteredIntegral`, `ProbabilityTheory.ltrcSurvivalInfluence`,
  `ProbabilityTheory.ltrcWindowPLRemainder`: population and empirical LTRC asymptotic objects.
- `ProbabilityTheory.isUniformRateOn_ltrcEmpAtRisk`,
  `ProbabilityTheory.integral_ltrcCenteredIntegral_eq_zero`,
  `ProbabilityTheory.isUniformRateOn_ltrcCenteredIntegral_avg`,
  `ProbabilityTheory.ltrcWindowNelsonAalen_sub_eq`,
  `ProbabilityTheory.isUniformRateOn_ltrc_nelsonAalen`: uniform risk-set convergence, martingale
  centering, and Gill–Duhamel Nelson–Aalen decomposition.
-/

@[expose] public section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Window LTRC Counting Process Integrals and Duhamel Linear Representation -/

section WindowLTRCAsymptotics

/-- Population strict-entry LTRC at-risk probability `y(u) = P.real {ω | E ω < u ∧ u ≤ T ω}`. -/
noncomputable def ltrcAtRiskProb {Ω : Type*} [MeasurableSpace Ω]
    (E T : Ω → ℝ) (P : Measure Ω) (u : ℝ) : ℝ :=
  P.real {ω | E ω < u ∧ u ≤ T ω}

/-- Definitional expansion of `ProbabilityTheory.ltrcAtRiskProb`. -/
theorem ltrcAtRiskProb_def {Ω : Type*} [MeasurableSpace Ω]
    (E T : Ω → ℝ) (P : Measure Ω) (u : ℝ) :
    ltrcAtRiskProb E T P u = P.real {ω | E ω < u ∧ u ≤ T ω} := rfl

@[simp]
theorem ltrcAtRiskProb_apply {Ω : Type*} [MeasurableSpace Ω]
    (E T : Ω → ℝ) (P : Measure Ω) (u : ℝ) :
    ltrcAtRiskProb E T P u = P.real {ω | E ω < u ∧ u ≤ T ω} := rfl

/-- Empirical LTRC at-risk proportion `Y(u) / n` on sample `z : Fin n → Ω`. -/
noncomputable def ltrcEmpAtRisk {Ω : Type*} {n : ℕ}
    (E T : Ω → ℝ) (z : Fin n → Ω) (u : ℝ) : ℝ :=
  (ltrcAtRiskCount (fun k ↦ E (z k)) (fun k ↦ T (z k)) u : ℝ) / (n : ℝ)

/-- Definitional expansion of `ProbabilityTheory.ltrcEmpAtRisk`. -/
theorem ltrcEmpAtRisk_def {Ω : Type*} {n : ℕ}
    (E T : Ω → ℝ) (z : Fin n → Ω) (u : ℝ) :
    ltrcEmpAtRisk E T z u =
      (ltrcAtRiskCount (fun k ↦ E (z k)) (fun k ↦ T (z k)) u : ℝ) / (n : ℝ) := rfl

@[simp]
theorem ltrcEmpAtRisk_apply {Ω : Type*} {n : ℕ}
    (E T : Ω → ℝ) (z : Fin n → Ω) (u : ℝ) :
    ltrcEmpAtRisk E T z u =
      (ltrcAtRiskCount (fun k ↦ E (z k)) (fun k ↦ T (z k)) u : ℝ) / (n : ℝ) := rfl

/-- Window cumulative hazard `Λ(x) = ∫ u in a..x, haz u`. -/
noncomputable def ltrcCumHazard (a : ℝ) (haz : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in a..x, haz u

/-- Definitional expansion of `ProbabilityTheory.ltrcCumHazard`. -/
theorem ltrcCumHazard_def (a : ℝ) (haz : ℝ → ℝ) (x : ℝ) :
    ltrcCumHazard a haz x = ∫ u in a..x, haz u := rfl

@[simp]
theorem ltrcCumHazard_apply (a : ℝ) (haz : ℝ → ℝ) (x : ℝ) :
    ltrcCumHazard a haz x = ∫ u in a..x, haz u := rfl

/-- Window survival function `S(x) = exp (-Λ(x))`. -/
noncomputable def ltrcWindowSurvival (a : ℝ) (haz : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-ltrcCumHazard a haz x)

/-- Definitional expansion of `ProbabilityTheory.ltrcWindowSurvival`. -/
theorem ltrcWindowSurvival_def (a : ℝ) (haz : ℝ → ℝ) (x : ℝ) :
    ltrcWindowSurvival a haz x = Real.exp (-ltrcCumHazard a haz x) := rfl

@[simp]
theorem ltrcWindowSurvival_apply (a : ℝ) (haz : ℝ → ℝ) (x : ℝ) :
    ltrcWindowSurvival a haz x = Real.exp (-ltrcCumHazard a haz x) := rfl

/-- Centered LTRC counting-process integral `I_k(f; x)` on `(a, x]`:
`1_{E < T ∈ (a, x], δ = true} f(T) - ∫ u in a..x, 1_{E < u ≤ T} f(u) haz(u)`. -/
noncomputable def ltrcCenteredIntegral {Ω : Type*}
    (E T : Ω → ℝ) (δ : Ω → Bool) (haz f : ℝ → ℝ) (a x : ℝ) (ω : Ω) : ℝ :=
  (if E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true then f (T ω) else 0) -
    ∫ u in a..x, (if E ω < u ∧ u ≤ T ω then f u * haz u else 0)

/-- Definitional expansion of `ProbabilityTheory.ltrcCenteredIntegral`. -/
theorem ltrcCenteredIntegral_def {Ω : Type*}
    (E T : Ω → ℝ) (δ : Ω → Bool) (haz f : ℝ → ℝ) (a x : ℝ) (ω : Ω) :
    ltrcCenteredIntegral E T δ haz f a x ω =
      (if E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true then f (T ω) else 0) -
        ∫ u in a..x, (if E ω < u ∧ u ≤ T ω then f u * haz u else 0) := rfl

@[simp]
theorem ltrcCenteredIntegral_apply {Ω : Type*}
    (E T : Ω → ℝ) (δ : Ω → Bool) (haz f : ℝ → ℝ) (a x : ℝ) (ω : Ω) :
    ltrcCenteredIntegral E T δ haz f a x ω =
      (if E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true then f (T ω) else 0) -
        ∫ u in a..x, (if E ω < u ∧ u ≤ T ω then f u * haz u else 0) := rfl

/-- Product-limit linear influence function `ξ_k(x) = I_k(1 / y; x)` on `(a, x]`. -/
noncomputable def ltrcSurvivalInfluence {Ω : Type*} [MeasurableSpace Ω]
    (E T : Ω → ℝ) (P : Measure Ω) (δ : Ω → Bool) (haz : ℝ → ℝ) (a x : ℝ) (ω : Ω) : ℝ :=
  ltrcCenteredIntegral E T δ haz (fun u ↦ (ltrcAtRiskProb E T P u)⁻¹) a x ω

/-- Definitional expansion of `ProbabilityTheory.ltrcSurvivalInfluence`. -/
theorem ltrcSurvivalInfluence_def {Ω : Type*} [MeasurableSpace Ω]
    (E T : Ω → ℝ) (P : Measure Ω) (δ : Ω → Bool) (haz : ℝ → ℝ) (a x : ℝ) (ω : Ω) :
    ltrcSurvivalInfluence E T P δ haz a x ω =
      ltrcCenteredIntegral E T δ haz (fun u ↦ (ltrcAtRiskProb E T P u)⁻¹) a x ω := rfl

@[simp]
theorem ltrcSurvivalInfluence_apply {Ω : Type*} [MeasurableSpace Ω]
    (E T : Ω → ℝ) (P : Measure Ω) (δ : Ω → Bool) (haz : ℝ → ℝ) (a x : ℝ) (ω : Ω) :
    ltrcSurvivalInfluence E T P δ haz a x ω =
      ltrcCenteredIntegral E T δ haz (fun u ↦ (ltrcAtRiskProb E T P u)⁻¹) a x ω := rfl

/-- Duhamel linear representation remainder
`R_n(x) = (S_hat^{(a)}(x) - S(x)) + S(x) * n⁻¹ ∑ k, ξ_k(x)`. -/
noncomputable def ltrcWindowPLRemainder {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (E T : Ω → ℝ) (P : Measure Ω) (δ : Ω → Bool) (haz : ℝ → ℝ) (a x : ℝ) (z : Fin n → Ω) : ℝ :=
  (ltrcWindowProductLimit a (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
      ltrcWindowSurvival a haz x) +
    ltrcWindowSurvival a haz x *
      ((n : ℝ)⁻¹ * ∑ k : Fin n, ltrcSurvivalInfluence E T P δ haz a x (z k))

/-- Definitional expansion of `ProbabilityTheory.ltrcWindowPLRemainder`. -/
theorem ltrcWindowPLRemainder_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (E T : Ω → ℝ) (P : Measure Ω) (δ : Ω → Bool) (haz : ℝ → ℝ) (a x : ℝ) (z : Fin n → Ω) :
    ltrcWindowPLRemainder E T P δ haz a x z =
      (ltrcWindowProductLimit a (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
          ltrcWindowSurvival a haz x) +
        ltrcWindowSurvival a haz x *
          ((n : ℝ)⁻¹ * ∑ k : Fin n, ltrcSurvivalInfluence E T P δ haz a x (z k)) := rfl

@[simp]
theorem ltrcWindowPLRemainder_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (E T : Ω → ℝ) (P : Measure Ω) (δ : Ω → Bool) (haz : ℝ → ℝ) (a x : ℝ) (z : Fin n → Ω) :
    ltrcWindowPLRemainder E T P δ haz a x z =
      (ltrcWindowProductLimit a (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
          ltrcWindowSurvival a haz x) +
        ltrcWindowSurvival a haz x *
          ((n : ℝ)⁻¹ * ∑ k : Fin n, ltrcSurvivalInfluence E T P δ haz a x (z k)) := rfl

private lemma ite_one_zero_le {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then (1 : ℝ) else 0) ≤ (if q then (1 : ℝ) else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

private lemma ite_sub_ite_and (p q : Prop) [Decidable p] [Decidable q] :
    (if p then (1 : ℝ) else 0) - (if p ∧ q then 1 else 0) = if p ∧ ¬ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private lemma probReal_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Set Ω) :
    P.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s) (measure_ne_top _ _)).trans_eq probReal_univ

private lemma integral_ite_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (p : Ω → Prop) [DecidablePred p] (hp : MeasurableSet {ω | p ω}) :
    (∫ ω, (if p ω then (1 : ℝ) else 0) ∂P) = P.real {ω | p ω} := by
  have hpt : (fun ω ↦ if p ω then (1 : ℝ) else 0) =
      ({ω | p ω}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases h : p ω <;> simp [h]
  rw [hpt, integral_indicator hp, integral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter]

/-- Pointwise decomposition of `ltrcEmpAtRisk` as the difference of two monotone `[0, 1]`-valued
empirical averages. -/
theorem ltrcEmpAtRisk_eq_diff_monotone {Ω : Type*} {n : ℕ}
    (E T : Ω → ℝ) (z : Fin n → Ω) (u : ℝ) :
    ltrcEmpAtRisk E T z u =
      ((n : ℝ)⁻¹ * ∑ k : Fin n, if E (z k) < u then (1 : ℝ) else 0) -
        ((n : ℝ)⁻¹ * ∑ k : Fin n, if E (z k) < u ∧ T (z k) < u then (1 : ℝ) else 0) := by
  rw [ltrcEmpAtRisk_def, ltrcAtRiskCount_def, div_eq_inv_mul, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h1 : E (z k) < u <;> by_cases h2 : T (z k) < u <;> simp [h1, h2]

/-- Population decomposition of `ltrcAtRiskProb` as the difference of two monotone `[0, 1]`-valued
probabilities. -/
theorem ltrcAtRiskProb_eq_diff_monotone {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hE : Measurable E) (hT : Measurable T) (u : ℝ) :
    ltrcAtRiskProb E T P u =
      P.real {ω | E ω < u} - P.real {ω | E ω < u ∧ T ω < u} := by
  have h2 : MeasurableSet {ω | E ω < u ∧ T ω < u} :=
    (measurableSet_lt hE measurable_const).inter (measurableSet_lt hT measurable_const)
  have hsub : {ω | E ω < u ∧ T ω < u} ⊆ {ω | E ω < u} := fun _ h ↦ h.1
  have hsdiff : {ω | E ω < u} \ {ω | E ω < u ∧ T ω < u} = {ω | E ω < u ∧ u ≤ T ω} := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩
  rw [ltrcAtRiskProb_def, ← hsdiff, measureReal_sdiff hsub h2 (measure_ne_top _ _)]

/-- Measurability of `ltrcAtRiskProb E T P` via monotone decomposition. -/
theorem measurable_ltrcAtRiskProb {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} (P : Measure Ω) [IsFiniteMeasure P] (hE : Measurable E) (hT : Measurable T) :
    Measurable (ltrcAtRiskProb E T P) := by
  have hmono1 : Monotone (fun u : ℝ ↦ P.real {ω | E ω < u}) := fun u v huv ↦
    measureReal_mono (fun ω (h : E ω < u) ↦ lt_of_lt_of_le h huv) (measure_ne_top _ _)
  have hmono2 : Monotone (fun u : ℝ ↦ P.real {ω | E ω < u ∧ T ω < u}) := fun u v huv ↦
    measureReal_mono
      (fun ω (h : E ω < u ∧ T ω < u) ↦ ⟨lt_of_lt_of_le h.1 huv, lt_of_lt_of_le h.2 huv⟩)
      (measure_ne_top _ _)
  have heq : ltrcAtRiskProb E T P =
      fun u : ℝ ↦ P.real {ω | E ω < u} - P.real {ω | E ω < u ∧ T ω < u} :=
    funext (ltrcAtRiskProb_eq_diff_monotone hE hT)
  rw [heq]
  exact hmono1.measurable.sub hmono2.measurable

/-- Uniform $O_{\mathbb{P}}(n^{-7/24})$ convergence of `ltrcEmpAtRisk E T` to `ltrcAtRiskProb E T P`
on `[a, τ]` under (A2). -/
theorem isUniformRateOn_ltrcEmpAtRisk {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hE : Measurable E) (hT : Measurable T)
    {a τ Ly : ℝ} (haτ : a ≤ τ) (hLy : 0 ≤ Ly)
    (hLipE : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | E ω < v} - P.real {ω | E ω < u} ≤ Ly * (v - u))
    (hLipT : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | T ω < v} - P.real {ω | T ω < u} ≤ Ly * (v - u)) :
    IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (u : ℝ) ↦ ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u)
      (Set.Icc a τ) (7 / 24 : ℝ) := by
  let φ₁ : Ω → ℝ → ℝ := fun ω u ↦ if E ω < u then 1 else 0
  let φ₂ : Ω → ℝ → ℝ := fun ω u ↦ if E ω < u ∧ T ω < u then 1 else 0
  have h1 : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (u : ℝ) ↦
        (n : ℝ)⁻¹ * ∑ k : Fin n, φ₁ (z k) u - ∫ ω, φ₁ ω u ∂P)
      (Set.Icc a τ) (7 / 24 : ℝ) := by
    refine IsUniformRateOn.mono_exponent (α₂ := 1 / 3) (by norm_num) ?_
    refine isUniformRateOn_monotone_emp_avg haτ 1 hLy
      (fun ω u _ ↦ by dsimp only [φ₁]; split_ifs <;> norm_num)
      (fun ω u₁ _ u₂ _ hle ↦ ite_one_zero_le fun h ↦ lt_of_lt_of_le h hle)
      (fun u _ ↦ Measurable.ite (measurableSet_lt hE measurable_const)
        measurable_const measurable_const)
      fun u v hu hv huv ↦ ?_
    dsimp only [φ₁]
    rw [integral_ite_one P _ (measurableSet_lt hE measurable_const),
      integral_ite_one P _ (measurableSet_lt hE measurable_const)]
    exact hLipE u v hu hv huv
  have h2 : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (u : ℝ) ↦
        (n : ℝ)⁻¹ * ∑ k : Fin n, φ₂ (z k) u - ∫ ω, φ₂ ω u ∂P)
      (Set.Icc a τ) (7 / 24 : ℝ) := by
    refine IsUniformRateOn.mono_exponent (α₂ := 1 / 3) (by norm_num) ?_
    refine isUniformRateOn_monotone_emp_avg haτ 1 (mul_nonneg zero_le_two hLy)
      (fun ω u _ ↦ by dsimp only [φ₂]; split_ifs <;> norm_num)
      (fun ω u₁ _ u₂ _ hle ↦
        ite_one_zero_le fun ⟨h1, h2⟩ ↦ ⟨lt_of_lt_of_le h1 hle, lt_of_lt_of_le h2 hle⟩)
      (fun u _ ↦ Measurable.ite
        ((measurableSet_lt hE measurable_const).inter (measurableSet_lt hT measurable_const))
        measurable_const measurable_const)
      fun u v hu hv huv ↦ ?_
    have hA_meas : MeasurableSet {ω | E ω < u ∧ T ω < u} :=
      (measurableSet_lt hE measurable_const).inter (measurableSet_lt hT measurable_const)
    have hB_meas : MeasurableSet {ω | E ω < v ∧ T ω < v} :=
      (measurableSet_lt hE measurable_const).inter (measurableSet_lt hT measurable_const)
    dsimp only [φ₂]
    rw [integral_ite_one P _ hB_meas, integral_ite_one P _ hA_meas]
    have hA_sub : {ω | E ω < u ∧ T ω < u} ⊆ {ω | E ω < v ∧ T ω < v} :=
      fun ω ⟨h1, h2⟩ ↦ ⟨lt_of_lt_of_le h1 huv, lt_of_lt_of_le h2 huv⟩
    rw [← measureReal_sdiff hA_sub hA_meas (measure_ne_top _ _)]
    have hsdiff_sub : ({ω | E ω < v ∧ T ω < v} \ {ω | E ω < u ∧ T ω < u}) ⊆
        ({ω | E ω < v} \ {ω | E ω < u}) ∪ ({ω | T ω < v} \ {ω | T ω < u}) := by
      intro ω ⟨⟨hEv, hTv⟩, hnot⟩
      by_cases hEu : E ω < u
      · right; exact ⟨hTv, fun hTu ↦ hnot ⟨hEu, hTu⟩⟩
      · left; exact ⟨hEv, hEu⟩
    have hE_sub : {ω | E ω < u} ⊆ {ω | E ω < v} := fun ω h ↦ lt_of_lt_of_le h huv
    have hT_sub : {ω | T ω < u} ⊆ {ω | T ω < v} := fun ω h ↦ lt_of_lt_of_le h huv
    have hE_meas : MeasurableSet {ω | E ω < u} := measurableSet_lt hE measurable_const
    have hT_meas : MeasurableSet {ω | T ω < u} := measurableSet_lt hT measurable_const
    calc P.real ({ω | E ω < v ∧ T ω < v} \ {ω | E ω < u ∧ T ω < u})
        ≤ P.real (({ω | E ω < v} \ {ω | E ω < u}) ∪ ({ω | T ω < v} \ {ω | T ω < u})) :=
          measureReal_mono hsdiff_sub (measure_ne_top _ _)
      _ ≤ P.real ({ω | E ω < v} \ {ω | E ω < u}) + P.real ({ω | T ω < v} \ {ω | T ω < u}) :=
          measureReal_union_le _ _
      _ = (P.real {ω | E ω < v} - P.real {ω | E ω < u}) +
            (P.real {ω | T ω < v} - P.real {ω | T ω < u}) := by
          rw [measureReal_sdiff hE_sub hE_meas (measure_ne_top _ _),
            measureReal_sdiff hT_sub hT_meas (measure_ne_top _ _)]
      _ ≤ Ly * (v - u) + Ly * (v - u) :=
          add_le_add (hLipE u v hu hv huv) (hLipT u v hu hv huv)
      _ = 2 * Ly * (v - u) := by ring
  refine (h1.sub h2).congr_on fun n z u _ ↦ ?_
  dsimp only [φ₁, φ₂]
  rw [integral_ite_one P (fun ω ↦ E ω < u) (measurableSet_lt hE measurable_const),
    integral_ite_one P (fun ω ↦ E ω < u ∧ T ω < u)
      ((measurableSet_lt hE measurable_const).inter (measurableSet_lt hT measurable_const)),
    ltrcEmpAtRisk_eq_diff_monotone, ltrcAtRiskProb_eq_diff_monotone hE hT]
  ring

/-- Pointwise bound and measurability of `ltrcCenteredIntegral E T δ haz f a x`. -/
theorem measurable_and_abs_ltrcCenteredIntegral_le {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz f : ℝ → ℝ} {a τ Cf Mhaz : ℝ} (haτ : a ≤ τ)
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ)
    (hhaz_meas : Measurable haz) (hf_meas : Measurable f)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hf_bd : ∀ u ∈ Set.Icc a τ, |f u| ≤ Cf)
    {x : ℝ} (hx : x ∈ Set.Icc a τ) :
    Measurable (ltrcCenteredIntegral E T δ haz f a x) ∧
      ∀ ω, |ltrcCenteredIntegral E T δ haz f a x ω| ≤ Cf * (1 + Mhaz * (τ - a)) := by
  have hCf_nonneg : 0 ≤ Cf := (abs_nonneg (f a)).trans (hf_bd a ⟨le_rfl, haτ⟩)
  have hMhaz_nonneg : 0 ≤ Mhaz := (hhaz_bd a ⟨le_rfl, haτ⟩).1.trans (hhaz_bd a ⟨le_rfl, haτ⟩).2
  have hset1 : MeasurableSet {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true} :=
    (measurableSet_lt hE hT).inter
      ((measurableSet_lt measurable_const hT).inter
        ((measurableSet_le hT measurable_const).inter (hδ (measurableSet_singleton true))))
  have hm1 : Measurable (fun ω ↦
      if E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true then f (T ω) else 0) :=
    Measurable.ite hset1 (hf_meas.comp hT) measurable_const
  have hjoint : Measurable (fun p : Ω × ℝ ↦
      if E p.1 < p.2 ∧ p.2 ≤ T p.1 then f p.2 * haz p.2 else 0) :=
    Measurable.ite
      ((measurableSet_lt (hE.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hT.comp measurable_fst)))
      ((hf_meas.comp measurable_snd).mul (hhaz_meas.comp measurable_snd)) measurable_const
  have hm2 : Measurable (fun ω ↦ ∫ u in a..x, (if E ω < u ∧ u ≤ T ω then f u * haz u else 0)) := by
    simp_rw [intervalIntegral.integral_of_le hx.1]
    exact (hjoint.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Ioc a x))).measurable
  refine ⟨hm1.sub hm2, fun ω ↦ ?_⟩
  rw [ltrcCenteredIntegral_def]
  have hb1 : |if E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true then f (T ω) else 0| ≤ Cf := by
    split_ifs with h
    · exact hf_bd (T ω) ⟨h.2.1.le, h.2.2.1.trans hx.2⟩
    · simpa only [abs_zero] using hCf_nonneg
  have hb2 : |∫ u in a..x, (if E ω < u ∧ u ≤ T ω then f u * haz u else 0)| ≤
      Cf * (Mhaz * (τ - a)) := by
    have hnorm : ∀ u ∈ Set.uIoc a x,
        ‖if E ω < u ∧ u ≤ T ω then f u * haz u else 0‖ ≤ Cf * Mhaz := by
      intro u hu
      rw [Set.uIoc_of_le hx.1] at hu
      have hu_mem : u ∈ Set.Icc a τ := ⟨hu.1.le, hu.2.trans hx.2⟩
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [abs_mul, abs_of_nonneg (hhaz_bd u hu_mem).1]
        exact mul_le_mul (hf_bd u hu_mem) (hhaz_bd u hu_mem).2 (hhaz_bd u hu_mem).1 hCf_nonneg
      · rw [abs_zero]; exact mul_nonneg hCf_nonneg hMhaz_nonneg
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hint
    refine hint.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a)
      (mul_nonneg hCf_nonneg hMhaz_nonneg)
  calc |(if E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true then f (T ω) else 0) -
          ∫ u in a..x, (if E ω < u ∧ u ≤ T ω then f u * haz u else 0)|
      ≤ |if E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true then f (T ω) else 0| +
          |∫ u in a..x, (if E ω < u ∧ u ≤ T ω then f u * haz u else 0)| := abs_sub _ _
    _ ≤ Cf + Cf * (Mhaz * (τ - a)) := add_le_add hb1 hb2
    _ = Cf * (1 + Mhaz * (τ - a)) := by ring

/-- Under (A3), the centered counting-process integral `ltrcCenteredIntegral E T δ haz f a x` has
expectation `0` for every bounded measurable `f` and `x ∈ [a, τ]`. -/
theorem integral_ltrcCenteredIntegral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz f : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ Cf Mhaz : ℝ} (haτ : a ≤ τ)
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ)
    (hhaz_meas : Measurable haz) (hf_meas : Measurable f)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hf_bd : ∀ u ∈ Set.Icc a τ, |f u| ≤ Cf)
    (hA3 : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | E ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ δ ω = true} =
        ∫ u in s..t, ltrcAtRiskProb E T P u * haz u)
    {x : ℝ} (hx : x ∈ Set.Icc a τ) :
    ∫ ω, ltrcCenteredIntegral E T δ haz f a x ω ∂P = 0 := by
  have hCf_nonneg : 0 ≤ Cf := (abs_nonneg (f a)).trans (hf_bd a ⟨le_rfl, haτ⟩)
  have hMhaz_nonneg : 0 ≤ Mhaz := (hhaz_bd a ⟨le_rfl, haτ⟩).1.trans (hhaz_bd a ⟨le_rfl, haτ⟩).2
  have hy_meas : Measurable (ltrcAtRiskProb E T P) := measurable_ltrcAtRiskProb P hE hT
  have hy_bd : ∀ u : ℝ, 0 ≤ ltrcAtRiskProb E T P u ∧ ltrcAtRiskProb E T P u ≤ 1 := fun u ↦ by
    rw [ltrcAtRiskProb_def]
    exact ⟨measureReal_nonneg, probReal_le_one P _⟩
  let A_ev : Set Ω := {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ τ ∧ δ ω = true}
  have hA_ev : MeasurableSet A_ev :=
    (measurableSet_lt hE hT).inter
      ((measurableSet_lt measurable_const hT).inter
        ((measurableSet_le hT measurable_const).inter (hδ (measurableSet_singleton true))))
  let μ₁ : Measure ℝ := (P.restrict A_ev).map T
  let g_dens : ℝ → ℝ := fun u ↦ ltrcAtRiskProb E T P u * haz u
  have hg_meas : Measurable g_dens := hy_meas.mul hhaz_meas
  let μ₂ : Measure ℝ :=
    (volume.restrict (Set.Ioc a τ)).withDensity (fun u ↦ ENNReal.ofReal (g_dens u))
  have hμ₁_eq_μ₂ : μ₁ = μ₂ := by
    refine Measure.ext_of_Iic μ₁ μ₂ fun t ↦ ?_
    have hsplit (μ : Measure ℝ) :
        μ (Set.Iic t) = μ (Set.Iic t ∩ Set.Ioc a τ) + μ (Set.Iic t \ Set.Ioc a τ) := by
      have hdisj : Disjoint (Set.Iic t ∩ Set.Ioc a τ) (Set.Iic t \ Set.Ioc a τ) :=
        Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ h2 h1
      rw [← measure_union hdisj (measurableSet_Iic.diff measurableSet_Ioc),
        Set.inter_union_sdiff]
    have hμ₁_out : μ₁ (Set.Iic t \ Set.Ioc a τ) = 0 := by
      rw [Measure.map_apply hT (measurableSet_Iic.diff measurableSet_Ioc),
        Measure.restrict_apply (hT (measurableSet_Iic.diff measurableSet_Ioc))]
      have hempty : T ⁻¹' (Set.Iic t \ Set.Ioc a τ) ∩ A_ev = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc,
          Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, A_ev]
        tauto
      rw [hempty, measure_empty]
    have hμ₂_out : μ₂ (Set.Iic t \ Set.Ioc a τ) = 0 := by
      rw [withDensity_apply _ (measurableSet_Iic.diff measurableSet_Ioc)]
      have hrestrict_zero :
          (volume.restrict (Set.Ioc a τ)).restrict (Set.Iic t \ Set.Ioc a τ) = 0 := by
        ext s hs
        rw [Measure.restrict_apply hs,
          Measure.restrict_apply (hs.inter (measurableSet_Iic.diff measurableSet_Ioc))]
        have hempty : (s ∩ (Set.Iic t \ Set.Ioc a τ)) ∩ Set.Ioc a τ = ∅ := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
          tauto
        rw [hempty, measure_empty]
        rfl
      rw [hrestrict_zero, lintegral_zero_measure]
    rw [hsplit μ₁, hsplit μ₂, hμ₁_out, hμ₂_out, add_zero, add_zero]
    have hIoc_eq : ∀ b : ℝ, a ≤ b → b ≤ τ → μ₁ (Set.Ioc a b) = μ₂ (Set.Ioc a b) :=
      fun b hab hbτ ↦ by
        have h1 : μ₁ (Set.Ioc a b) =
            ENNReal.ofReal (P.real {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ b ∧ δ ω = true}) := by
          rw [Measure.map_apply hT measurableSet_Ioc, Measure.restrict_apply (hT measurableSet_Ioc),
            ← ofReal_measureReal]
          congr 2
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_ofPred_eq, A_ev]
          exact ⟨fun ⟨⟨haT, hTb⟩, ⟨hET, _, _, hδt⟩⟩ ↦ ⟨hET, haT, hTb, hδt⟩,
            fun ⟨hET, haT, hTb, hδt⟩ ↦ ⟨⟨haT, hTb⟩, ⟨hET, haT, hTb.trans hbτ, hδt⟩⟩⟩
        have h2 : μ₂ (Set.Ioc a b) = ENNReal.ofReal (∫ u in a..b, g_dens u) := by
          rw [withDensity_apply _ measurableSet_Ioc,
            Measure.restrict_restrict measurableSet_Ioc,
            Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc_right hbτ)]
          have hnonneg : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioc a b)] g_dens := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            exact mul_nonneg (hy_bd u).1 (hhaz_bd u ⟨hu.1.le, hu.2.trans hbτ⟩).1
          have hint_g : IntegrableOn g_dens (Set.Ioc a b) volume := by
            refine IntegrableOn.of_bound measure_Ioc_lt_top hg_meas.aestronglyMeasurable Mhaz ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            have hu_mem : u ∈ Set.Icc a τ := ⟨hu.1.le, hu.2.trans hbτ⟩
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hy_bd u).1 (hhaz_bd u hu_mem).1)]
            exact (mul_le_mul (hy_bd u).2 (hhaz_bd u hu_mem).2 (hhaz_bd u hu_mem).1
              zero_le_one).trans_eq (one_mul Mhaz)
          rw [← ofReal_integral_eq_lintegral_ofReal hint_g hnonneg,
            intervalIntegral.integral_of_le hab]
        rw [h1, h2, hA3 a b le_rfl hab hbτ]
    rcases le_or_gt t a with hta | hat
    · have hempty : Set.Iic t ∩ Set.Ioc a τ = ∅ := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false,
          iff_false]
        intro ⟨hut, hau, _⟩; linarith
      rw [hempty, measure_empty, measure_empty]
    · rcases le_or_gt t τ with htτ | hτt
      · have hinter : Set.Iic t ∩ Set.Ioc a τ = Set.Ioc a t := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
          exact ⟨fun ⟨hut, hau, _⟩ ↦ ⟨hau, hut⟩, fun ⟨hau, hut⟩ ↦ ⟨hut, hau, hut.trans htτ⟩⟩
        rw [hinter]
        exact hIoc_eq t hat.le htτ
      · have hinter : Set.Iic t ∩ Set.Ioc a τ = Set.Ioc a τ := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
          exact ⟨fun ⟨_, hau, huτ⟩ ↦ ⟨hau, huτ⟩, fun ⟨hau, huτ⟩ ↦ ⟨huτ.trans hτt.le, hau, huτ⟩⟩
        rw [hinter]
        exact hIoc_eq τ haτ le_rfl
  have hterm1 :
      (∫ ω, (if E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true then f (T ω) else 0) ∂P) =
        ∫ u in a..x, ltrcAtRiskProb E T P u * (f u * haz u) := by
    let F_ind : ℝ → ℝ := (Set.Ioc a x).indicator f
    have hF_meas : Measurable F_ind := hf_meas.indicator measurableSet_Ioc
    have hpt1 :
        (fun ω ↦ if E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true then f (T ω) else 0) =
        A_ev.indicator (fun ω ↦ F_ind (T ω)) := by
      ext ω
      have hle : T ω ≤ x → T ω ≤ τ := fun h ↦ h.trans hx.2
      simp only [A_ev, F_ind, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioc]
      split_ifs <;> tauto
    have hstep1 :
        (∫ ω, (if E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true then f (T ω) else 0) ∂P) =
          ∫ u, F_ind u ∂μ₁ := by
      rw [hpt1, integral_indicator hA_ev]
      exact (integral_map hT.aemeasurable hF_meas.aestronglyMeasurable).symm
    rw [hstep1, hμ₁_eq_μ₂]
    have hdens_meas : Measurable (fun u ↦ ENNReal.ofReal (g_dens u)) := hg_meas.ennreal_ofReal
    have hdens_lt_top : ∀ᵐ u ∂(volume.restrict (Set.Ioc a τ)), ENNReal.ofReal (g_dens u) < ∞ :=
      .of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt_top]
    have hpt_dens :
        (fun u ↦ (ENNReal.ofReal (g_dens u)).toReal • F_ind u) =ᵐ[volume.restrict (Set.Ioc a τ)]
        (Set.Ioc a x).indicator (fun u ↦ ltrcAtRiskProb E T P u * (f u * haz u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu_mem : u ∈ Set.Icc a τ := ⟨hu.1.le, hu.2⟩
      have hg_nonneg : 0 ≤ g_dens u := mul_nonneg (hy_bd u).1 (hhaz_bd u hu_mem).1
      rw [smul_eq_mul, ENNReal.toReal_ofReal hg_nonneg]
      by_cases hux : u ∈ Set.Ioc a x
      · simp only [F_ind, Set.indicator_of_mem hux, g_dens]
        ring
      · simp only [F_ind, Set.indicator_of_notMem hux, mul_zero]
    rw [integral_congr_ae hpt_dens, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc_right hx.2),
      ← intervalIntegral.integral_of_le hx.1]
  have hterm2 :
      (∫ ω, (∫ u in a..x, (if E ω < u ∧ u ≤ T ω then f u * haz u else 0)) ∂P) =
        ∫ u in a..x, ltrcAtRiskProb E T P u * (f u * haz u) := by
    let Φ : Ω → ℝ → ℝ := fun ω u ↦ if E ω < u ∧ u ≤ T ω then f u * haz u else 0
    have hΦ_meas : Measurable (Function.uncurry Φ) :=
      Measurable.ite
        ((measurableSet_lt (hE.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd (hT.comp measurable_fst)))
        ((hf_meas.comp measurable_snd).mul (hhaz_meas.comp measurable_snd)) measurable_const
    have hΦ_int : Integrable (Function.uncurry Φ) (P.prod (volume.restrict (Set.Ioc a x))) := by
      refine Integrable.of_bound hΦ_meas.aestronglyMeasurable (Cf * Mhaz) ?_
      have hae_snd :
          ∀ᵐ p : Ω × ℝ ∂(P.prod (volume.restrict (Set.Ioc a x))), p.2 ∈ Set.Ioc a x :=
        (Measure.quasiMeasurePreserving_snd
          (μ := P) (ν := volume.restrict (Set.Ioc a x))).ae
          (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae_snd] with ⟨ω, u⟩ hu
      have hu_mem : u ∈ Set.Icc a τ := ⟨hu.1.le, hu.2.trans hx.2⟩
      dsimp only [Function.uncurry, Φ]
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [abs_mul, abs_of_nonneg (hhaz_bd u hu_mem).1]
        exact mul_le_mul (hf_bd u hu_mem) (hhaz_bd u hu_mem).2 (hhaz_bd u hu_mem).1 hCf_nonneg
      · rw [abs_zero]; exact mul_nonneg hCf_nonneg hMhaz_nonneg
    simp_rw [intervalIntegral.integral_of_le hx.1]
    rw [integral_integral_swap hΦ_int]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    have hset : MeasurableSet {ω | E ω < u ∧ u ≤ T ω} :=
      (measurableSet_lt hE measurable_const).inter (measurableSet_le measurable_const hT)
    have hpt : (fun ω ↦ Φ ω u) = ({ω | E ω < u ∧ u ≤ T ω}).indicator (fun _ ↦ f u * haz u) := by
      ext ω; by_cases h : E ω < u ∧ u ≤ T ω <;> simp [Φ, h]
    rw [hpt, integral_indicator hset, integral_const, smul_eq_mul, ltrcAtRiskProb_def,
      measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hint1 : Integrable
      (fun ω ↦ if E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true then f (T ω) else 0) P := by
    have hset1' : MeasurableSet {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true} :=
      (measurableSet_lt hE hT).inter
        ((measurableSet_lt measurable_const hT).inter
          ((measurableSet_le hT measurable_const).inter (hδ (measurableSet_singleton true))))
    refine Integrable.of_bound
      (Measurable.ite hset1' (hf_meas.comp hT) measurable_const).aestronglyMeasurable Cf
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    split_ifs with h
    · exact hf_bd (T ω) ⟨h.2.1.le, h.2.2.1.trans hx.2⟩
    · simpa only [abs_zero] using hCf_nonneg
  have hint2 : Integrable
      (fun ω ↦ ∫ u in a..x, (if E ω < u ∧ u ≤ T ω then f u * haz u else 0)) P := by
    have hjoint' : Measurable (fun p : Ω × ℝ ↦
        if E p.1 < p.2 ∧ p.2 ≤ T p.1 then f p.2 * haz p.2 else 0) :=
      Measurable.ite
        ((measurableSet_lt (hE.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd (hT.comp measurable_fst)))
        ((hf_meas.comp measurable_snd).mul (hhaz_meas.comp measurable_snd)) measurable_const
    have hm2' : Measurable (fun ω ↦
        ∫ u in a..x, (if E ω < u ∧ u ≤ T ω then f u * haz u else 0)) := by
      simp_rw [intervalIntegral.integral_of_le hx.1]
      exact (hjoint'.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Set.Ioc a x))).measurable
    refine Integrable.of_bound hm2'.aestronglyMeasurable (Cf * (Mhaz * (τ - a)))
      (.of_forall fun ω ↦ ?_)
    have hnorm : ∀ u ∈ Set.uIoc a x,
        ‖if E ω < u ∧ u ≤ T ω then f u * haz u else 0‖ ≤ Cf * Mhaz := by
      intro u hu
      rw [Set.uIoc_of_le hx.1] at hu
      have hu_mem : u ∈ Set.Icc a τ := ⟨hu.1.le, hu.2.trans hx.2⟩
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [abs_mul, abs_of_nonneg (hhaz_bd u hu_mem).1]
        exact mul_le_mul (hf_bd u hu_mem) (hhaz_bd u hu_mem).2 (hhaz_bd u hu_mem).1 hCf_nonneg
      · rw [abs_zero]; exact mul_nonneg hCf_nonneg hMhaz_nonneg
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hint
    refine hint.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a)
      (mul_nonneg hCf_nonneg hMhaz_nonneg)
  simp_rw [ltrcCenteredIntegral_def]
  rw [integral_sub hint1 hint2, hterm1, hterm2, sub_self]

/-- Linearity of `ltrcCenteredIntegral` under subtraction of `f₁ - f₂` for bounded measurable
functions on `[a, τ]`. -/
private lemma ltrcCenteredIntegral_sub_fun {Ω : Type*}
    (E T : Ω → ℝ) (δ : Ω → Bool) (haz f₁ f₂ : ℝ → ℝ) {a τ C₁ C₂ Mhaz : ℝ} (haτ : a ≤ τ)
    (hhaz_meas : Measurable haz) (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hf₁_bd : ∀ u ∈ Set.Icc a τ, |f₁ u| ≤ C₁)
    (hf₂_bd : ∀ u ∈ Set.Icc a τ, |f₂ u| ≤ C₂)
    {x : ℝ} (hx : x ∈ Set.Icc a τ) (ω : Ω) :
    ltrcCenteredIntegral E T δ haz (fun u ↦ f₁ u - f₂ u) a x ω =
      ltrcCenteredIntegral E T δ haz f₁ a x ω - ltrcCenteredIntegral E T δ haz f₂ a x ω := by
  have hC₁ : 0 ≤ C₁ := (abs_nonneg (f₁ a)).trans (hf₁_bd a ⟨le_rfl, haτ⟩)
  have hC₂ : 0 ≤ C₂ := (abs_nonneg (f₂ a)).trans (hf₂_bd a ⟨le_rfl, haτ⟩)
  have hMhaz : 0 ≤ Mhaz := (hhaz_bd a ⟨le_rfl, haτ⟩).1.trans (hhaz_bd a ⟨le_rfl, haτ⟩).2
  have hint_piece : ∀ f : ℝ → ℝ, ∀ Cf : ℝ, 0 ≤ Cf → Measurable f →
      (∀ u ∈ Set.Icc a τ, |f u| ≤ Cf) →
      IntervalIntegrable (fun u ↦ if E ω < u ∧ u ≤ T ω then f u * haz u else 0) volume a x := by
    intro f Cf hCf hf_m hf_b
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1]
    have hm : Measurable (fun u ↦ if E ω < u ∧ u ≤ T ω then f u * haz u else 0) :=
      Measurable.ite
        ((measurableSet_lt measurable_const measurable_id).inter
          (measurableSet_le measurable_id measurable_const))
        (hf_m.mul hhaz_meas) measurable_const
    refine IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable (Cf * Mhaz) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_mem : u ∈ Set.Icc a τ := ⟨hu.1.le, hu.2.trans hx.2⟩
    rw [Real.norm_eq_abs]
    split_ifs
    · rw [abs_mul, abs_of_nonneg (hhaz_bd u hu_mem).1]
      exact mul_le_mul (hf_b u hu_mem) (hhaz_bd u hu_mem).2 (hhaz_bd u hu_mem).1 hCf
    · rw [abs_zero]; exact mul_nonneg hCf hMhaz
  have hi1 := hint_piece f₁ C₁ hC₁ hf₁_meas hf₁_bd
  have hi2 := hint_piece f₂ C₂ hC₂ hf₂_meas hf₂_bd
  have hpt : (fun u ↦ if E ω < u ∧ u ≤ T ω then (f₁ u - f₂ u) * haz u else 0) =
      fun u ↦ (if E ω < u ∧ u ≤ T ω then f₁ u * haz u else 0) -
        (if E ω < u ∧ u ≤ T ω then f₂ u * haz u else 0) := by
    ext u; split_ifs <;> ring
  simp_rw [ltrcCenteredIntegral_def, hpt, intervalIntegral.integral_sub hi1 hi2]
  split_ifs <;> ring

/-- Uniform $O_{\mathbb{P}}(n^{-7/24})$ convergence of the centered counting-process average
`n⁻¹ ∑ k, I_k(f; x)` on `[a, τ]` for any bounded measurable `f` under (A3). -/
theorem isUniformRateOn_ltrcCenteredIntegral_avg {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz f : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ Cf Mhaz : ℝ} (haτ : a ≤ τ)
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ)
    (hhaz_meas : Measurable haz) (hf_meas : Measurable f)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hf_bd : ∀ u ∈ Set.Icc a τ, |f u| ≤ Cf)
    (hA3 : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | E ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ δ ω = true} =
        ∫ u in s..t, ltrcAtRiskProb E T P u * haz u) :
    IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        (n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz f a x (z k))
      (Set.Icc a τ) (7 / 24 : ℝ) := by
  have hCf_nonneg : 0 ≤ Cf := (abs_nonneg (f a)).trans (hf_bd a ⟨le_rfl, haτ⟩)
  have hMhaz_nonneg : 0 ≤ Mhaz := (hhaz_bd a ⟨le_rfl, haτ⟩).1.trans (hhaz_bd a ⟨le_rfl, haτ⟩).2
  have hnonneg_case : ∀ g : ℝ → ℝ, Measurable g → (∀ u ∈ Set.Icc a τ, 0 ≤ g u ∧ g u ≤ Cf) →
      IsUniformRateOn P
        (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
          (n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz g a x (z k))
        (Set.Icc a τ) (7 / 24 : ℝ) := by
    intro g hg_meas hg_bd
    let φ₁ : Ω → ℝ → ℝ :=
      fun ω x ↦ if E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true then g (T ω) else 0
    let φ₂ : Ω → ℝ → ℝ :=
      fun ω x ↦ ∫ u in a..x, (if E ω < u ∧ u ≤ T ω then g u * haz u else 0)
    have hset1 : ∀ x, MeasurableSet {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true} := fun x ↦
      (measurableSet_lt hE hT).inter
        ((measurableSet_lt measurable_const hT).inter
          ((measurableSet_le hT measurable_const).inter (hδ (measurableSet_singleton true))))
    have h1 : IsUniformRateOn P
        (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
          (n : ℝ)⁻¹ * ∑ k : Fin n, φ₁ (z k) x - ∫ ω, φ₁ ω x ∂P)
        (Set.Icc a τ) (7 / 24 : ℝ) := by
      refine IsUniformRateOn.mono_exponent (α₂ := 1 / 3) (by norm_num) ?_
      refine isUniformRateOn_monotone_emp_avg haτ Cf
        (mul_nonneg hCf_nonneg hMhaz_nonneg) ?_ ?_ ?_ ?_
      · intro ω x hx
        dsimp only [φ₁]
        split_ifs with h
        · have hb := hg_bd (T ω) ⟨h.2.1.le, h.2.2.1.trans hx.2⟩
          rw [abs_of_nonneg hb.1]
          exact hb.2
        · rw [abs_zero]; exact hCf_nonneg
      · intro ω x₁ _ x₂ hx₂ hle
        dsimp only [φ₁]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exfalso; exact h2 ⟨h1.1, h1.2.1, h1.2.2.1.trans hle, h1.2.2.2⟩
        · exact (hg_bd (T ω) ⟨h2.2.1.le, h2.2.2.1.trans hx₂.2⟩).1
        · exact le_rfl
      · intro x _
        exact Measurable.ite (hset1 x) (hg_meas.comp hT) measurable_const
      · intro u v hu hv huv
        have hint1 : Integrable (fun ω ↦ φ₁ ω v) P :=
          Integrable.of_bound
            (Measurable.ite (hset1 v) (hg_meas.comp hT) measurable_const).aestronglyMeasurable Cf
            (.of_forall fun ω ↦ by
              dsimp only [φ₁]; rw [Real.norm_eq_abs]
              split_ifs with h
              · rw [abs_of_nonneg (hg_bd _ ⟨h.2.1.le, h.2.2.1.trans hv.2⟩).1]
                exact (hg_bd _ ⟨h.2.1.le, h.2.2.1.trans hv.2⟩).2
              · simpa only [abs_zero] using hCf_nonneg)
        have hint2 : Integrable (fun ω ↦ φ₁ ω u) P :=
          Integrable.of_bound
            (Measurable.ite (hset1 u) (hg_meas.comp hT) measurable_const).aestronglyMeasurable Cf
            (.of_forall fun ω ↦ by
              dsimp only [φ₁]; rw [Real.norm_eq_abs]
              split_ifs with h
              · rw [abs_of_nonneg (hg_bd _ ⟨h.2.1.le, h.2.2.1.trans hu.2⟩).1]
                exact (hg_bd _ ⟨h.2.1.le, h.2.2.1.trans hu.2⟩).2
              · simpa only [abs_zero] using hCf_nonneg)
        rw [← integral_sub hint1 hint2]
        have hdiff_le : (fun ω ↦ φ₁ ω v - φ₁ ω u) ≤
            ({ω | E ω < T ω ∧ u < T ω ∧ T ω ≤ v ∧ δ ω = true}).indicator (fun _ ↦ Cf) := by
          intro ω
          dsimp only [φ₁]
          split_ifs with h1 h2 h2
          · rw [sub_self]
            exact Set.indicator_nonneg (fun _ _ ↦ hCf_nonneg) ω
          · have huT : u < T ω := by
              by_contra hnot
              exact h2 ⟨h1.1, h1.2.1, not_lt.mp hnot, h1.2.2.2⟩
            have hmem : ω ∈ ({ω | E ω < T ω ∧ u < T ω ∧ T ω ≤ v ∧ δ ω = true} : Set Ω) :=
              ⟨h1.1, huT, h1.2.2.1, h1.2.2.2⟩
            rw [sub_zero, Set.indicator_of_mem hmem]
            exact (hg_bd (T ω) ⟨h1.2.1.le, h1.2.2.1.trans hv.2⟩).2
          · exfalso
            exact h1 ⟨h2.1, h2.2.1, h2.2.2.1.trans huv, h2.2.2.2⟩
          · rw [sub_zero]
            exact Set.indicator_nonneg (fun _ _ ↦ hCf_nonneg) ω
        have hset_uv : MeasurableSet {ω | E ω < T ω ∧ u < T ω ∧ T ω ≤ v ∧ δ ω = true} :=
          (measurableSet_lt hE hT).inter
            ((measurableSet_lt measurable_const hT).inter
              ((measurableSet_le hT measurable_const).inter (hδ (measurableSet_singleton true))))
        refine (integral_mono (hint1.sub hint2) ((integrable_const Cf).indicator hset_uv)
          hdiff_le).trans ?_
        rw [integral_indicator hset_uv, integral_const, smul_eq_mul,
          measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
          hA3 u v hu.1 huv hv.2, mul_comm _ Cf]
        have hbound : ∀ w ∈ Set.uIoc u v, ‖ltrcAtRiskProb E T P w * haz w‖ ≤ Mhaz := by
          intro w hw
          rw [Set.uIoc_of_le huv] at hw
          have hw_mem : w ∈ Set.Icc a τ := ⟨hu.1.trans hw.1.le, hw.2.trans hv.2⟩
          rw [ltrcAtRiskProb_def, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg measureReal_nonneg (hhaz_bd w hw_mem).1)]
          exact (mul_le_mul (probReal_le_one P _) (hhaz_bd w hw_mem).2
            (hhaz_bd w hw_mem).1 zero_le_one).trans_eq (one_mul Mhaz)
        have hint_uv := intervalIntegral.norm_integral_le_of_norm_le_const hbound
        simp_rw [Real.norm_eq_abs] at hint_uv
        rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hint_uv
        calc Cf * ∫ w in u..v, ltrcAtRiskProb E T P w * haz w
            ≤ Cf * |∫ w in u..v, ltrcAtRiskProb E T P w * haz w| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hCf_nonneg
          _ ≤ Cf * (Mhaz * (v - u)) := mul_le_mul_of_nonneg_left hint_uv hCf_nonneg
          _ = Cf * Mhaz * (v - u) := by ring
    have hint_sub : ∀ ω u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
        IntervalIntegrable (fun w ↦ if E ω < w ∧ w ≤ T ω then g w * haz w else 0) volume u v := by
      intro ω u v hu hv huv
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
      have hm_sub : Measurable (fun w ↦ if E ω < w ∧ w ≤ T ω then g w * haz w else 0) :=
        Measurable.ite
          ((measurableSet_lt measurable_const measurable_id).inter
            (measurableSet_le measurable_id measurable_const))
          (hg_meas.mul hhaz_meas) measurable_const
      refine IntegrableOn.of_bound measure_Ioc_lt_top hm_sub.aestronglyMeasurable (Cf * Mhaz) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      have hw_mem : w ∈ Set.Icc a τ := ⟨hu.1.trans hw.1.le, hw.2.trans hv.2⟩
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [abs_mul, abs_of_nonneg (hg_bd w hw_mem).1, abs_of_nonneg (hhaz_bd w hw_mem).1]
        exact mul_le_mul (hg_bd w hw_mem).2 (hhaz_bd w hw_mem).2 (hhaz_bd w hw_mem).1 hCf_nonneg
      · rw [abs_zero]; exact mul_nonneg hCf_nonneg hMhaz_nonneg
    have h2 : IsUniformRateOn P
        (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
          (n : ℝ)⁻¹ * ∑ k : Fin n, φ₂ (z k) x - ∫ ω, φ₂ ω x ∂P)
        (Set.Icc a τ) (7 / 24 : ℝ) := by
      have hjoint : Measurable (fun p : Ω × ℝ ↦
          if E p.1 < p.2 ∧ p.2 ≤ T p.1 then g p.2 * haz p.2 else 0) :=
        Measurable.ite
          ((measurableSet_lt (hE.comp measurable_fst) measurable_snd).inter
            (measurableSet_le measurable_snd (hT.comp measurable_fst)))
          ((hg_meas.comp measurable_snd).mul (hhaz_meas.comp measurable_snd)) measurable_const
      refine IsUniformRateOn.mono_exponent (α₂ := 1 / 3) (by norm_num) ?_
      refine isUniformRateOn_monotone_emp_avg haτ (Cf * Mhaz * (τ - a))
        (mul_nonneg hCf_nonneg hMhaz_nonneg) ?_ ?_ ?_ ?_
      · intro ω x hx
        dsimp only [φ₂]
        have hnn : 0 ≤ ∫ u in a..x, (if E ω < u ∧ u ≤ T ω then g u * haz u else 0) := by
          refine intervalIntegral.integral_nonneg hx.1 fun u hu ↦ ?_
          split_ifs
          · exact mul_nonneg (hg_bd u ⟨hu.1, hu.2.trans hx.2⟩).1
              (hhaz_bd u ⟨hu.1, hu.2.trans hx.2⟩).1
          · exact le_rfl
        have hle_b : (∫ u in a..x, (if E ω < u ∧ u ≤ T ω then g u * haz u else 0)) ≤
            Cf * Mhaz * (τ - a) := by
          have hnorm : ∀ u ∈ Set.uIoc a x,
              ‖if E ω < u ∧ u ≤ T ω then g u * haz u else 0‖ ≤ Cf * Mhaz := by
            intro u hu
            rw [Set.uIoc_of_le hx.1] at hu
            have hu_mem : u ∈ Set.Icc a τ := ⟨hu.1.le, hu.2.trans hx.2⟩
            rw [Real.norm_eq_abs]
            split_ifs
            · rw [abs_mul, abs_of_nonneg (hg_bd u hu_mem).1, abs_of_nonneg (hhaz_bd u hu_mem).1]
              exact mul_le_mul (hg_bd u hu_mem).2 (hhaz_bd u hu_mem).2 (hhaz_bd u hu_mem).1
                hCf_nonneg
            · rw [abs_zero]; exact mul_nonneg hCf_nonneg hMhaz_nonneg
          have hi := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
          simp_rw [Real.norm_eq_abs] at hi
          rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hi
          exact hi.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) (by positivity))
        exact (abs_of_nonneg hnn).trans_le hle_b
      · intro ω x₁ hx₁ x₂ hx₂ hle
        dsimp only [φ₂]
        have hsub_eq := intervalIntegral.integral_add_adjacent_intervals
          (hint_sub ω a x₁ ⟨le_rfl, haτ⟩ hx₁ hx₁.1) (hint_sub ω x₁ x₂ hx₁ hx₂ hle)
        have hnn : 0 ≤ ∫ u in x₁..x₂, (if E ω < u ∧ u ≤ T ω then g u * haz u else 0) := by
          refine intervalIntegral.integral_nonneg hle fun u hu ↦ ?_
          split_ifs
          · exact mul_nonneg (hg_bd u ⟨hx₁.1.trans hu.1, hu.2.trans hx₂.2⟩).1
              (hhaz_bd u ⟨hx₁.1.trans hu.1, hu.2.trans hx₂.2⟩).1
          · exact le_rfl
        linarith
      · intro x hx
        simp_rw [φ₂, intervalIntegral.integral_of_le hx.1]
        exact (hjoint.stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict (Set.Ioc a x))).measurable
      · intro u v hu hv huv
        have hint_v : Integrable (fun ω ↦ φ₂ ω v) P := by
          refine Integrable.of_bound ?_ (Cf * Mhaz * (τ - a)) (.of_forall fun ω ↦ ?_)
          · simp_rw [φ₂, intervalIntegral.integral_of_le hv.1]
            exact (hjoint.stronglyMeasurable.integral_prod_right'
              (ν := volume.restrict (Set.Ioc a v))).aestronglyMeasurable
          · dsimp only [φ₂]
            have hnorm : ∀ w ∈ Set.uIoc a v,
                ‖if E ω < w ∧ w ≤ T ω then g w * haz w else 0‖ ≤ Cf * Mhaz := by
              intro w hw
              rw [Set.uIoc_of_le hv.1] at hw
              have hw_mem : w ∈ Set.Icc a τ := ⟨hw.1.le, hw.2.trans hv.2⟩
              rw [Real.norm_eq_abs]
              split_ifs
              · rw [abs_mul, abs_of_nonneg (hg_bd w hw_mem).1, abs_of_nonneg (hhaz_bd w hw_mem).1]
                exact mul_le_mul (hg_bd w hw_mem).2 (hhaz_bd w hw_mem).2 (hhaz_bd w hw_mem).1
                  hCf_nonneg
              · rw [abs_zero]; exact mul_nonneg hCf_nonneg hMhaz_nonneg
            have hi := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
            simp_rw [Real.norm_eq_abs] at hi
            rw [abs_of_nonneg (sub_nonneg.mpr hv.1)] at hi
            exact hi.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hv.2 a) (by positivity))
        have hint_u : Integrable (fun ω ↦ φ₂ ω u) P := by
          refine Integrable.of_bound ?_ (Cf * Mhaz * (τ - a)) (.of_forall fun ω ↦ ?_)
          · simp_rw [φ₂, intervalIntegral.integral_of_le hu.1]
            exact (hjoint.stronglyMeasurable.integral_prod_right'
              (ν := volume.restrict (Set.Ioc a u))).aestronglyMeasurable
          · dsimp only [φ₂]
            have hnorm : ∀ w ∈ Set.uIoc a u,
                ‖if E ω < w ∧ w ≤ T ω then g w * haz w else 0‖ ≤ Cf * Mhaz := by
              intro w hw
              rw [Set.uIoc_of_le hu.1] at hw
              have hw_mem : w ∈ Set.Icc a τ := ⟨hw.1.le, hw.2.trans hu.2⟩
              rw [Real.norm_eq_abs]
              split_ifs
              · rw [abs_mul, abs_of_nonneg (hg_bd w hw_mem).1, abs_of_nonneg (hhaz_bd w hw_mem).1]
                exact mul_le_mul (hg_bd w hw_mem).2 (hhaz_bd w hw_mem).2 (hhaz_bd w hw_mem).1
                  hCf_nonneg
              · rw [abs_zero]; exact mul_nonneg hCf_nonneg hMhaz_nonneg
            have hi := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
            simp_rw [Real.norm_eq_abs] at hi
            rw [abs_of_nonneg (sub_nonneg.mpr hu.1)] at hi
            exact hi.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2 a) (by positivity))
        rw [← integral_sub hint_v hint_u]
        have hle_pt : (fun ω ↦ φ₂ ω v - φ₂ ω u) ≤ fun _ ↦ Cf * Mhaz * (v - u) := by
          intro ω
          dsimp only [φ₂]
          have hsub_eq := intervalIntegral.integral_add_adjacent_intervals
            (hint_sub ω a u ⟨le_rfl, haτ⟩ hu hu.1) (hint_sub ω u v hu hv huv)
          have hnorm : ∀ w ∈ Set.uIoc u v,
              ‖if E ω < w ∧ w ≤ T ω then g w * haz w else 0‖ ≤ Cf * Mhaz := by
            intro w hw
            rw [Set.uIoc_of_le huv] at hw
            have hw_mem : w ∈ Set.Icc a τ := ⟨hu.1.trans hw.1.le, hw.2.trans hv.2⟩
            rw [Real.norm_eq_abs]
            split_ifs
            · rw [abs_mul, abs_of_nonneg (hg_bd w hw_mem).1, abs_of_nonneg (hhaz_bd w hw_mem).1]
              exact mul_le_mul (hg_bd w hw_mem).2 (hhaz_bd w hw_mem).2 (hhaz_bd w hw_mem).1
                hCf_nonneg
            · rw [abs_zero]; exact mul_nonneg hCf_nonneg hMhaz_nonneg
          have hi := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
          simp_rw [Real.norm_eq_abs] at hi
          rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hi
          linarith [(le_abs_self _).trans hi]
        refine (integral_mono (hint_v.sub hint_u) (integrable_const _) hle_pt).trans ?_
        rw [integral_const, probReal_univ, one_smul]
    refine (h1.sub h2).congr_on fun n z x hx_mem ↦ ?_
    have hzero := integral_ltrcCenteredIntegral_eq_zero haτ hE hT hδ hhaz_meas hg_meas
      hhaz_bd (fun u hu ↦ by rw [abs_of_nonneg (hg_bd u hu).1]; exact (hg_bd u hu).2)
      hA3 hx_mem
    have hint1 : Integrable (fun ω ↦ φ₁ ω x) P :=
      Integrable.of_bound
        (Measurable.ite (hset1 x) (hg_meas.comp hT) measurable_const).aestronglyMeasurable
        Cf (.of_forall fun ω ↦ by
          dsimp only [φ₁]; rw [Real.norm_eq_abs]
          split_ifs with h
          · rw [abs_of_nonneg (hg_bd _ ⟨h.2.1.le, h.2.2.1.trans hx_mem.2⟩).1]
            exact (hg_bd _ ⟨h.2.1.le, h.2.2.1.trans hx_mem.2⟩).2
          · simpa only [abs_zero] using hCf_nonneg)
    have hint2 : Integrable (fun ω ↦ φ₂ ω x) P := by
      have hjoint : Measurable (fun p : Ω × ℝ ↦
          if E p.1 < p.2 ∧ p.2 ≤ T p.1 then g p.2 * haz p.2 else 0) :=
        Measurable.ite
          ((measurableSet_lt (hE.comp measurable_fst) measurable_snd).inter
            (measurableSet_le measurable_snd (hT.comp measurable_fst)))
          ((hg_meas.comp measurable_snd).mul (hhaz_meas.comp measurable_snd)) measurable_const
      refine Integrable.of_bound ?_ (Cf * Mhaz * (τ - a)) (.of_forall fun ω ↦ ?_)
      · simp_rw [φ₂, intervalIntegral.integral_of_le hx_mem.1]
        exact (hjoint.stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict (Set.Ioc a x))).aestronglyMeasurable
      · dsimp only [φ₂]
        have hnorm : ∀ w ∈ Set.uIoc a x,
            ‖if E ω < w ∧ w ≤ T ω then g w * haz w else 0‖ ≤ Cf * Mhaz := by
          intro w hw
          rw [Set.uIoc_of_le hx_mem.1] at hw
          have hw_mem : w ∈ Set.Icc a τ := ⟨hw.1.le, hw.2.trans hx_mem.2⟩
          rw [Real.norm_eq_abs]
          split_ifs
          · rw [abs_mul, abs_of_nonneg (hg_bd w hw_mem).1, abs_of_nonneg (hhaz_bd w hw_mem).1]
            exact mul_le_mul (hg_bd w hw_mem).2 (hhaz_bd w hw_mem).2 (hhaz_bd w hw_mem).1
              hCf_nonneg
          · rw [abs_zero]; exact mul_nonneg hCf_nonneg hMhaz_nonneg
        have hi := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
        simp_rw [Real.norm_eq_abs] at hi
        rw [abs_of_nonneg (sub_nonneg.mpr hx_mem.1)] at hi
        exact hi.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx_mem.2 a) (by positivity))
    simp_rw [ltrcCenteredIntegral_def] at hzero
    rw [integral_sub hint1 hint2] at hzero
    simp only [ltrcCenteredIntegral_def, φ₁, φ₂, Finset.sum_sub_distrib, mul_sub]
    linarith
  let fPlus : ℝ → ℝ := fun u ↦ max (f u) 0
  let fMinus : ℝ → ℝ := fun u ↦ max (-f u) 0
  have hfP_meas : Measurable fPlus := hf_meas.max measurable_const
  have hfM_meas : Measurable fMinus := hf_meas.neg.max measurable_const
  have hfP_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ fPlus u ∧ fPlus u ≤ Cf := fun u hu ↦
    ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hf_bd u hu)) hCf_nonneg⟩
  have hfM_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ fMinus u ∧ fMinus u ≤ Cf := fun u hu ↦
    ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hf_bd u hu)) hCf_nonneg⟩
  have hrP := hnonneg_case fPlus hfP_meas hfP_bd
  have hrM := hnonneg_case fMinus hfM_meas hfM_bd
  refine (hrP.sub hrM).congr_on fun n z x hx_mem ↦ ?_
  have hf_eq : f = fun u ↦ fPlus u - fMinus u := by
    ext u; dsimp only [fPlus, fMinus]
    rcases le_total (f u) 0 with h | h
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  have hterm : ∀ k : Fin n,
      ltrcCenteredIntegral E T δ haz f a x (z k) =
        ltrcCenteredIntegral E T δ haz fPlus a x (z k) -
          ltrcCenteredIntegral E T δ haz fMinus a x (z k) := fun k ↦ by
    conv_lhs => rw [hf_eq]
    exact ltrcCenteredIntegral_sub_fun E T δ haz fPlus fMinus haτ hhaz_meas hfP_meas hfM_meas
      hhaz_bd (fun u hu ↦ by rw [abs_of_nonneg (hfP_bd u hu).1]; exact (hfP_bd u hu).2)
      (fun u hu ↦ by rw [abs_of_nonneg (hfM_bd u hu).1]; exact (hfM_bd u hu).2)
      hx_mem (z k)
  simp_rw [hterm, Finset.sum_sub_distrib, mul_sub]

end WindowLTRCAsymptotics

/-! ### 2. Gill–Duhamel Martingale Decomposition and Breslow Quadratic Remainder -/

section GillDuhamelBreslow

/-- Interval integrability of the LTRC at-risk hazard indicator integrand on `[s, t] ⊆ [a, τ]`. -/
theorem intervalIntegrable_ltrc_indicator {Ω : Type*}
    (E T : Ω → ℝ) (haz f : ℝ → ℝ) {a τ Cf Mhaz : ℝ} (hCf : 0 ≤ Cf) (hMhaz : 0 ≤ Mhaz)
    (hhaz_meas : Measurable haz) (hf_meas : Measurable f)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hf_bd : ∀ u ∈ Set.Icc a τ, |f u| ≤ Cf)
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htτ : t ≤ τ) (ω : Ω) :
    IntervalIntegrable (fun u ↦ if E ω < u ∧ u ≤ T ω then f u * haz u else 0) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  have hm : Measurable (fun u ↦ if E ω < u ∧ u ≤ T ω then f u * haz u else 0) :=
    Measurable.ite
      ((measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_le measurable_id measurable_const))
      (hf_meas.mul hhaz_meas) measurable_const
  refine IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable (Cf * Mhaz) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu_mem : u ∈ Set.Icc a τ := ⟨has.trans hu.1.le, hu.2.trans htτ⟩
  rw [Real.norm_eq_abs]
  split_ifs
  · rw [abs_mul, abs_of_nonneg (hhaz_bd u hu_mem).1]
    exact mul_le_mul (hf_bd u hu_mem) (hhaz_bd u hu_mem).2 (hhaz_bd u hu_mem).1 hCf
  · rw [abs_zero]; exact mul_nonneg hCf hMhaz

/-- Time-measurability of the empirical LTRC at-risk proportion `ltrcEmpAtRisk E T z`. -/
theorem measurable_ltrcEmpAtRisk_time {Ω : Type*} {n : ℕ}
    (E T : Ω → ℝ) (z : Fin n → Ω) :
    Measurable (ltrcEmpAtRisk E T z) := by
  have h1 : (fun u : ℝ ↦ ltrcEmpAtRisk E T z u) =
      (fun u : ℝ ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, if E (z j) < u then (1 : ℝ) else 0) -
        (fun u : ℝ ↦ (n : ℝ)⁻¹ * ∑ j : Fin n,
          if E (z j) < u ∧ T (z j) < u then (1 : ℝ) else 0) :=
    funext (ltrcEmpAtRisk_eq_diff_monotone E T z)
  have hmA : Monotone (fun u : ℝ ↦
      (n : ℝ)⁻¹ * ∑ j : Fin n, if E (z j) < u then (1 : ℝ) else 0) :=
    fun u v huv ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦ ite_one_zero_le fun h ↦ lt_of_lt_of_le h huv) (by positivity)
  have hmB : Monotone (fun u : ℝ ↦
      (n : ℝ)⁻¹ * ∑ j : Fin n, if E (z j) < u ∧ T (z j) < u then (1 : ℝ) else 0) :=
    fun u v huv ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦
        ite_one_zero_le fun ⟨h1, h2⟩ ↦ ⟨lt_of_lt_of_le h1 huv, lt_of_lt_of_le h2 huv⟩)
      (by positivity)
  change Measurable (fun u : ℝ ↦ ltrcEmpAtRisk E T z u)
  rw [h1]
  exact hmA.measurable.sub hmB.measurable

lemma ltrcCenteredIntegral_avg_eq {Ω : Type*}
    (E T : Ω → ℝ) (δ : Ω → Bool) (haz f : ℝ → ℝ) {a τ Cf Mhaz : ℝ} (haτ : a ≤ τ)
    (hhaz_meas : Measurable haz) (hf_meas : Measurable f)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hf_bd : ∀ u ∈ Set.Icc a τ, |f u| ≤ Cf)
    {x : ℝ} (hx : x ∈ Set.Icc a τ) (n : ℕ) (z : Fin n → Ω) :
    (n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz f a x (z k) =
      (n : ℝ)⁻¹ *
        ∑ u ∈ (ltrcEventTimeFinset (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k))).filter
          (fun u ↦ a < u ∧ u ≤ x),
        (ltrcEventCountAt (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) u : ℝ) * f u -
      ∫ u in a..x, ltrcEmpAtRisk E T z u * (f u * haz u) := by
  have hCf : 0 ≤ Cf := (abs_nonneg (f a)).trans (hf_bd a ⟨le_rfl, haτ⟩)
  have hMhaz : 0 ≤ Mhaz := (hhaz_bd a ⟨le_rfl, haτ⟩).1.trans (hhaz_bd a ⟨le_rfl, haτ⟩).2
  let E' : Fin n → ℝ := fun k ↦ E (z k)
  let T' : Fin n → ℝ := fun k ↦ T (z k)
  let δ' : Fin n → Bool := fun k ↦ δ (z k)
  let S : Finset (Fin n) :=
    Finset.univ.filter fun k ↦ E' k < T' k ∧ a < T' k ∧ T' k ≤ x ∧ δ' k = true
  let F : Finset ℝ := (ltrcEventTimeFinset E' T' δ').filter (fun u ↦ a < u ∧ u ≤ x)
  have hsum1 :
      (∑ k : Fin n, if E' k < T' k ∧ a < T' k ∧ T' k ≤ x ∧ δ' k = true then f (T' k) else 0) =
        ∑ u ∈ F, (ltrcEventCountAt E' T' δ' u : ℝ) * f u := by
    rw [← Finset.sum_filter (p := fun k : Fin n ↦ E' k < T' k ∧ a < T' k ∧ T' k ≤ x ∧ δ' k = true)]
    change ∑ k ∈ S, f (T' k) = _
    have hmaps : ∀ k ∈ S, T' k ∈ F := fun k hk ↦ by
      obtain ⟨_, hET, haT, hTx, hδt⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr
        ⟨mem_ltrcEventTimeFinset_iff.mpr ⟨k, hET, hδt, rfl⟩, haT, hTx⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := T') hmaps]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    obtain ⟨_, hau, hux⟩ := Finset.mem_filter.mp hu
    have hfib : S.filter (fun k ↦ T' k = u) =
        Finset.univ.filter fun k ↦ E' k < T' k ∧ T' k = u ∧ δ' k = true := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact ⟨fun ⟨⟨hET, _, _, hδt⟩, hTu⟩ ↦ ⟨hET, hTu, hδt⟩,
        fun ⟨hET, hTu, hδt⟩ ↦ ⟨⟨hET, hTu ▸ hau, hTu ▸ hux, hδt⟩, hTu⟩⟩
    rw [hfib, Finset.sum_congr rfl fun k hk ↦ congrArg f (Finset.mem_filter.mp hk).2.2.1,
      Finset.sum_const, nsmul_eq_mul, ← ltrcEventCountAt_def]
  have hint_k : ∀ k : Fin n,
      IntervalIntegrable (fun u ↦ if E' k < u ∧ u ≤ T' k then f u * haz u else 0) volume a x :=
    fun k ↦ intervalIntegrable_ltrc_indicator E T haz f hCf hMhaz hhaz_meas hf_meas hhaz_bd hf_bd
      le_rfl hx.1 hx.2 (z k)
  have hsum2 :
      (n : ℝ)⁻¹ * (∑ k : Fin n, ∫ u in a..x, if E' k < u ∧ u ≤ T' k then f u * haz u else 0) =
        ∫ u in a..x, ltrcEmpAtRisk E T z u * (f u * haz u) := by
    rw [← intervalIntegral.integral_finsetSum fun k _ ↦ hint_k k,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (.of_forall fun u _ ↦ ?_)
    dsimp only [ltrcEmpAtRisk, E', T']
    rw [ltrcAtRiskCount_def, div_eq_inv_mul, Finset.card_filter, Nat.cast_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  simp_rw [ltrcCenteredIntegral_def, Finset.sum_sub_distrib, mul_sub]
  rw [hsum1, hsum2]

/-- Exact Gill–Duhamel martingale representation for `ltrcWindowNelsonAalen - ltrcCumHazard`. -/
theorem ltrcWindowNelsonAalen_sub_eq {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ c Mhaz : ℝ} (haτ : a ≤ τ) (hc : 0 < c)
    (hE : Measurable E) (hT : Measurable T) (hhaz_meas : Measurable haz)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hy_lb : ∀ u ∈ Set.Icc a τ, c ≤ ltrcAtRiskProb E T P u)
    {n : ℕ} (hn : 0 < n) {z : Fin n → Ω}
    (hyhat_lb : ∀ u ∈ Set.Icc a τ, c / 2 ≤ ltrcEmpAtRisk E T z u)
    {x : ℝ} (hx : x ∈ Set.Icc a τ) :
    ltrcWindowNelsonAalen a (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
        ltrcCumHazard a haz x =
      (n : ℝ)⁻¹ * ∑ k : Fin n, ltrcSurvivalInfluence E T P δ haz a x (z k) +
        (n : ℝ)⁻¹ * ∑ k : Fin n,
          ltrcCenteredIntegral E T δ haz
            (fun u ↦ (ltrcEmpAtRisk E T z u)⁻¹ - (ltrcAtRiskProb E T P u)⁻¹) a x (z k) := by
  have hMhaz : 0 ≤ Mhaz := (hhaz_bd a ⟨le_rfl, haτ⟩).1.trans (hhaz_bd a ⟨le_rfl, haτ⟩).2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hy_meas : Measurable (ltrcAtRiskProb E T P) := measurable_ltrcAtRiskProb P hE hT
  have hm_emp : Measurable (ltrcEmpAtRisk E T z) := measurable_ltrcEmpAtRisk_time E T z
  let Fset : Finset ℝ :=
    (ltrcEventTimeFinset (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k))).filter
      (fun u ↦ a < u ∧ u ≤ x)
  have hy_bd : ∀ u ∈ Set.Icc a τ, |(ltrcAtRiskProb E T P u)⁻¹| ≤ c⁻¹ := fun u hu ↦ by
    have hcu : 0 < ltrcAtRiskProb E T P u := hc.trans_le (hy_lb u hu)
    rw [abs_of_nonneg (inv_nonneg.mpr hcu.le)]
    exact inv_anti₀ hc (hy_lb u hu)
  have havg_xi := ltrcCenteredIntegral_avg_eq E T δ haz (fun u ↦ (ltrcAtRiskProb E T P u)⁻¹)
    haτ hhaz_meas hy_meas.inv hhaz_bd hy_bd hx n z
  have hterm_split : ∀ k : Fin n,
      ltrcCenteredIntegral E T δ haz
          (fun u ↦ (ltrcEmpAtRisk E T z u)⁻¹ - (ltrcAtRiskProb E T P u)⁻¹) a x (z k) =
        ltrcCenteredIntegral E T δ haz (fun u ↦ (ltrcEmpAtRisk E T z u)⁻¹) a x (z k) -
          ltrcSurvivalInfluence E T P δ haz a x (z k) := fun k ↦ by
    rw [ltrcSurvivalInfluence_def]
    simp_rw [ltrcCenteredIntegral_def]
    have hi1 : IntervalIntegrable
        (fun u ↦ if E (z k) < u ∧ u ≤ T (z k) then (ltrcEmpAtRisk E T z u)⁻¹ * haz u else 0)
        volume a x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1]
      refine IntegrableOn.of_bound measure_Ioc_lt_top
        (Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
          (measurableSet_le measurable_id measurable_const))
          (hm_emp.inv.mul hhaz_meas) measurable_const).aestronglyMeasurable
        ((c / 2)⁻¹ * Mhaz) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu_mem : u ∈ Set.Icc a τ := ⟨hu.1.le, hu.2.trans hx.2⟩
      rw [Real.norm_eq_abs]
      split_ifs
      · have hcu : 0 < ltrcEmpAtRisk E T z u := (half_pos hc).trans_le (hyhat_lb u hu_mem)
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hcu.le), abs_of_nonneg (hhaz_bd u hu_mem).1]
        exact mul_le_mul (inv_anti₀ (half_pos hc) (hyhat_lb u hu_mem)) (hhaz_bd u hu_mem).2
          (hhaz_bd u hu_mem).1 (by positivity)
      · rw [abs_zero]; positivity
    have hi2 := intervalIntegrable_ltrc_indicator E T haz (fun u ↦ (ltrcAtRiskProb E T P u)⁻¹)
      (inv_nonneg.mpr hc.le) hMhaz hhaz_meas hy_meas.inv hhaz_bd hy_bd le_rfl hx.1 hx.2 (z k)
    have hpt_int :
        (fun u ↦ if E (z k) < u ∧ u ≤ T (z k) then
            ((ltrcEmpAtRisk E T z u)⁻¹ - (ltrcAtRiskProb E T P u)⁻¹) * haz u else 0) =
        fun u ↦ (if E (z k) < u ∧ u ≤ T (z k) then (ltrcEmpAtRisk E T z u)⁻¹ * haz u else 0) -
          (if E (z k) < u ∧ u ≤ T (z k) then (ltrcAtRiskProb E T P u)⁻¹ * haz u else 0) := by
      ext u; split_ifs <;> ring
    rw [hpt_int, intervalIntegral.integral_sub hi1 hi2]
    split_ifs <;> ring
  have hyhat_bd : ∀ u ∈ Set.Icc a τ, |(ltrcEmpAtRisk E T z u)⁻¹| ≤ (c / 2)⁻¹ := fun u hu ↦ by
    have hcu : 0 < ltrcEmpAtRisk E T z u := (half_pos hc).trans_le (hyhat_lb u hu)
    rw [abs_of_nonneg (inv_nonneg.mpr hcu.le)]
    exact inv_anti₀ (half_pos hc) (hyhat_lb u hu)
  have havg_emp := ltrcCenteredIntegral_avg_eq E T δ haz (fun u ↦ (ltrcEmpAtRisk E T z u)⁻¹)
    haτ hhaz_meas hm_emp.inv hhaz_bd hyhat_bd hx n z
  have hna_eq :
      ltrcWindowNelsonAalen a (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x =
        (n : ℝ)⁻¹ * ∑ u ∈ Fset,
          (ltrcEventCountAt (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) u : ℝ) *
            (ltrcEmpAtRisk E T z u)⁻¹ := by
    rw [ltrcWindowNelsonAalen_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_mem : u ∈ Set.Icc a τ :=
      ⟨(Finset.mem_filter.mp hu).2.1.le, (Finset.mem_filter.mp hu).2.2.trans hx.2⟩
    have hyhat_ne : ltrcEmpAtRisk E T z u ≠ 0 := ((half_pos hc).trans_le (hyhat_lb u hu_mem)).ne'
    have hcnt :
        (ltrcAtRiskCount (fun k ↦ E (z k)) (fun k ↦ T (z k)) u : ℝ) =
          (n : ℝ) * ltrcEmpAtRisk E T z u := by
      dsimp only [ltrcEmpAtRisk]
      rw [mul_div_cancel₀ _ hn_pos.ne']
    rw [hcnt]
    field_simp [hn_pos.ne', hyhat_ne]
  have hcum_eq :
      ltrcCumHazard a haz x =
        ∫ u in a..x, ltrcEmpAtRisk E T z u * ((ltrcEmpAtRisk E T z u)⁻¹ * haz u) := by
    rw [ltrcCumHazard_def]
    refine intervalIntegral.integral_congr_ae (.of_forall fun u hu ↦ ?_)
    rw [Set.uIoc_of_le hx.1] at hu
    have hu_mem : u ∈ Set.Icc a τ := ⟨hu.1.le, hu.2.trans hx.2⟩
    have hyhat_ne : ltrcEmpAtRisk E T z u ≠ 0 := ((half_pos hc).trans_le (hyhat_lb u hu_mem)).ne'
    rw [← mul_assoc, mul_inv_cancel₀ hyhat_ne, one_mul]
  simp_rw [hterm_split, Finset.sum_sub_distrib, mul_sub]
  rw [havg_emp, ← hna_eq, ← hcum_eq]
  ring

/-- Uniform $O_{\mathbb{P}}(n^{-7/24})$ rate for the window LTRC Nelson–Aalen estimator. -/
theorem isUniformRateOn_ltrc_nelsonAalen {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ c Mhaz : ℝ} (haτ : a ≤ τ) (hc : 0 < c)
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ)
    (hhaz_meas : Measurable haz)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hy_lb : ∀ u ∈ Set.Icc a τ, c ≤ ltrcAtRiskProb E T P u)
    (hy_rate : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (u : ℝ) ↦ ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u)
      (Set.Icc a τ) (7 / 24 : ℝ))
    (hxi_rate : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        (n : ℝ)⁻¹ * ∑ k : Fin n, ltrcSurvivalInfluence E T P δ haz a x (z k))
      (Set.Icc a τ) (7 / 24 : ℝ)) :
    IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        ltrcWindowNelsonAalen a (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
          ltrcCumHazard a haz x)
      (Set.Icc a τ) (7 / 24 : ℝ) := by
  have hMhaz : 0 ≤ Mhaz := (hhaz_bd a ⟨le_rfl, haτ⟩).1.trans (hhaz_bd a ⟨le_rfl, haτ⟩).2
  have hy_meas : Measurable (ltrcAtRiskProb E T P) := measurable_ltrcAtRiskProb P hE hT
  let C_rem : ℝ := (2 / c ^ 2) * (1 + Mhaz * (τ - a))
  have hC_pos : 0 < C_rem := by positivity
  intro δ₀ hδ₀
  obtain ⟨M₁, hM₁, N₁, hN₁⟩ := hxi_rate (δ₀ / 3) (by positivity)
  obtain ⟨M₂, hM₂, N₂, hN₂⟩ := hy_rate (δ₀ / 3) (by positivity)
  have hev_lb : ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ¬ ∀ u ∈ Set.Icc a τ,
          |ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u| ≤ c / 2} ≤ δ₀ / 3 :=
    hy_rate.eventually_measureReal_le_of_pos (by norm_num) (half_pos hc) (by positivity)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hev_lb
  refine ⟨M₁ + C_rem * M₂, by positivity, max (max N₁ N₂) (max N₃ 1), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  let E₁ : Set (Fin n → Ω) := {z | ¬ ∀ x ∈ Set.Icc a τ,
    |(n : ℝ)⁻¹ * ∑ k : Fin n, ltrcSurvivalInfluence E T P δ haz a x (z k)| ≤
      M₁ * (n : ℝ) ^ (-(7 / 24 : ℝ))}
  let E₂ : Set (Fin n → Ω) := {z | ¬ ∀ u ∈ Set.Icc a τ,
    |ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u| ≤ M₂ * (n : ℝ) ^ (-(7 / 24 : ℝ))}
  let E₃ : Set (Fin n → Ω) := {z | ¬ ∀ u ∈ Set.Icc a τ,
    |ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u| ≤ c / 2}
  have hsub : {z : Fin n → Ω | ¬ ∀ x ∈ Set.Icc a τ,
      |ltrcWindowNelsonAalen a (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
        ltrcCumHazard a haz x| ≤ (M₁ + C_rem * M₂) * (n : ℝ) ^ (-(7 / 24 : ℝ))} ⊆
      E₁ ∪ (E₂ ∪ E₃) := by
    intro z hz
    by_contra hnot
    rw [Set.mem_union, Set.mem_union, not_or, not_or] at hnot
    have hok1 : ∀ x ∈ Set.Icc a τ,
        |(n : ℝ)⁻¹ * ∑ k : Fin n, ltrcSurvivalInfluence E T P δ haz a x (z k)| ≤
          M₁ * (n : ℝ) ^ (-(7 / 24 : ℝ)) := by
      by_contra hbad; exact hnot.1 hbad
    have hok2 : ∀ u ∈ Set.Icc a τ,
        |ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u| ≤ M₂ * (n : ℝ) ^ (-(7 / 24 : ℝ)) := by
      by_contra hbad; exact hnot.2.1 hbad
    have hok3 : ∀ u ∈ Set.Icc a τ,
        |ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u| ≤ c / 2 := by
      by_contra hbad; exact hnot.2.2 hbad
    have hyhat_lb : ∀ u ∈ Set.Icc a τ, c / 2 ≤ ltrcEmpAtRisk E T z u := fun u hu ↦ by
      linarith [(abs_le.mp (hok3 u hu)).1, hy_lb u hu]
    refine hz fun x hx ↦ ?_
    have hdecomp := ltrcWindowNelsonAalen_sub_eq (δ := δ) haτ hc hE hT hhaz_meas hhaz_bd hy_lb hn1
      hyhat_lb hx
    let g_diff : ℝ → ℝ := fun u ↦ (ltrcEmpAtRisk E T z u)⁻¹ - (ltrcAtRiskProb E T P u)⁻¹
    have hg_meas : Measurable g_diff := (measurable_ltrcEmpAtRisk_time E T z).inv.sub hy_meas.inv
    have hg_bd : ∀ u ∈ Set.Icc a τ, |g_diff u| ≤ (2 / c ^ 2) * (M₂ * (n : ℝ) ^ (-(7 / 24 : ℝ))) :=
      fun u hu ↦ by
        have hyu : 0 < ltrcAtRiskProb E T P u := hc.trans_le (hy_lb u hu)
        have hyhatu : 0 < ltrcEmpAtRisk E T z u := (half_pos hc).trans_le (hyhat_lb u hu)
        dsimp only [g_diff]
        rw [inv_sub_inv hyhatu.ne' hyu.ne', abs_div,
          abs_of_pos (mul_pos hyhatu hyu), abs_sub_comm]
        have hdenom : c ^ 2 / 2 ≤ ltrcEmpAtRisk E T z u * ltrcAtRiskProb E T P u := by
          nlinarith [hyhat_lb u hu, hy_lb u hu]
        calc |ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u| /
              (ltrcEmpAtRisk E T z u * ltrcAtRiskProb E T P u)
            ≤ (M₂ * (n : ℝ) ^ (-(7 / 24 : ℝ))) / (c ^ 2 / 2) :=
              div_le_div₀ (by positivity) (hok2 u hu) (by positivity) hdenom
          _ = (2 / c ^ 2) * (M₂ * (n : ℝ) ^ (-(7 / 24 : ℝ))) := by ring
    have hpt_bd := (measurable_and_abs_ltrcCenteredIntegral_le haτ hE hT hδ hhaz_meas hg_meas
      hhaz_bd hg_bd hx).2
    have havg_rem :
        |(n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_diff a x (z k)| ≤
          (C_rem * M₂) * (n : ℝ) ^ (-(7 / 24 : ℝ)) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      have hsum_le : |∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_diff a x (z k)| ≤
          (n : ℝ) * ((2 / c ^ 2) * (M₂ * (n : ℝ) ^ (-(7 / 24 : ℝ))) * (1 + Mhaz * (τ - a))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun k _ ↦ hpt_bd (z k)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
      rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      dsimp only [C_rem]; ring
    rw [hdecomp]
    calc |(n : ℝ)⁻¹ * ∑ k : Fin n, ltrcSurvivalInfluence E T P δ haz a x (z k) +
            (n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_diff a x (z k)|
        ≤ |(n : ℝ)⁻¹ * ∑ k : Fin n, ltrcSurvivalInfluence E T P δ haz a x (z k)| +
            |(n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_diff a x (z k)| :=
          abs_add_le _ _
      _ ≤ M₁ * (n : ℝ) ^ (-(7 / 24 : ℝ)) + (C_rem * M₂) * (n : ℝ) ^ (-(7 / 24 : ℝ)) :=
          add_le_add (hok1 x hx) havg_rem
      _ = (M₁ + C_rem * M₂) * (n : ℝ) ^ (-(7 / 24 : ℝ)) := by ring
  have hu1 := measureReal_union_le (μ := Measure.pi fun _ : Fin n ↦ P) E₁ (E₂ ∪ E₃)
  have hu2 := measureReal_union_le (μ := Measure.pi fun _ : Fin n ↦ P) E₂ E₃
  have h1 := hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  have h2 := hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have h3 := hN₃ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  linarith

/-- Global $1$-Lipschitz bound `|exp (-x) - exp (-y)| ≤ |x - y|` on `[0, ∞)`. -/
theorem exp_neg_sub_le_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hxy)
  have hexp_le : Real.exp (-x) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (neg_le_neg hxy)
  have hexp_eq : Real.exp (-y) * Real.exp (-(x - y)) = Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hexp_le), abs_of_nonneg (sub_nonneg.mpr hxy)]
  have h1 : Real.exp (-y) - Real.exp (-x) = Real.exp (-y) * (1 - Real.exp (-(x - y))) := by
    calc Real.exp (-y) - Real.exp (-x)
        = Real.exp (-y) - Real.exp (-y) * Real.exp (-(x - y)) := by rw [hexp_eq]
      _ = Real.exp (-y) * (1 - Real.exp (-(x - y))) := by ring
  have h2 : 1 - Real.exp (-(x - y)) ≤ x - y := by linarith [Real.add_one_le_exp (-(x - y))]
  have h3 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  rw [h1]
  exact (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans
    (mul_le_of_le_one_left (sub_nonneg.mpr hxy) h3)

/-- Quadratic Taylor remainder bound `|exp (-x) - exp (-y) + exp (-y) * (x - y)| ≤ (x - y)^2`
for `0 ≤ y` and `|x - y| ≤ 1`. -/
theorem exp_neg_quadratic_taylor {x y : ℝ} (hy : 0 ≤ y) (hxy : |x - y| ≤ 1) :
    |Real.exp (-x) - Real.exp (-y) + Real.exp (-y) * (x - y)| ≤ (x - y) ^ 2 := by
  have hb := Real.exp_bound (x := -(x - y)) (by simpa only [abs_neg] using hxy) (n := 2)
    (by norm_num)
  have hsum : (∑ m ∈ Finset.range 2, (-(x - y)) ^ m / (Nat.factorial m : ℝ)) = 1 - (x - y) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp; ring
  have hfac : (|-(x - y)| : ℝ) ^ 2 * ((Nat.succ 2 : ℝ) / ((Nat.factorial 2 : ℕ) * (2 : ℝ))) ≤
      (x - y) ^ 2 := by
    rw [abs_neg, sq_abs]
    have hcoeff : ((Nat.succ 2 : ℝ) / ((Nat.factorial 2 : ℕ) * (2 : ℝ))) = 3 / 4 := by
      norm_num [Nat.factorial]
    rw [hcoeff]
    nlinarith [sq_nonneg (x - y)]
  have hinner : |Real.exp (-(x - y)) - 1 + (x - y)| ≤ (x - y) ^ 2 := by
    have heq : Real.exp (-(x - y)) - (1 - (x - y)) = Real.exp (-(x - y)) - 1 + (x - y) := by ring
    rw [hsum, heq] at hb
    exact hb.trans hfac
  have hexp_eq : Real.exp (-y) * Real.exp (-(x - y)) = Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hout :
      Real.exp (-x) - Real.exp (-y) + Real.exp (-y) * (x - y) =
        Real.exp (-y) * (Real.exp (-(x - y)) - 1 + (x - y)) := by
    calc Real.exp (-x) - Real.exp (-y) + Real.exp (-y) * (x - y)
        = Real.exp (-y) * Real.exp (-(x - y)) - Real.exp (-y) + Real.exp (-y) * (x - y) := by
          rw [hexp_eq]
      _ = Real.exp (-y) * (Real.exp (-(x - y)) - 1 + (x - y)) := by ring
  rw [hout, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy))).trans
    hinner

end GillDuhamelBreslow

end ProbabilityTheory
