module

public import PaperLib.Statistics.Survival.Defs
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.GeneralizedPareto.Basic
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Probability.Distributions.Beta.Quantile
import TauCeti.Probability.Distributions.GeneralizedPareto.Quantile
import TauCeti.Probability.Distributions.Pareto.Quantile
import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Distributions Memoryless Up to Scaling, Gnedenko Families, and Extreme-Order Sums

Functional characterization of distributions that are *memoryless up to scaling*, bridging the
three Gnedenko extreme-value families (`expMeasure`, `uniformMeasure` / `betaMeasure 1 β`,
`generalizedParetoMeasure`, and `paretoMeasure`) to `TauCeti`'s distribution and quantile APIs,
together with closed-form and asymptotic sum identities for harmonic numbers, logarithmic
factorials, independent exponential-maximum variances, and Pareto power sums.

## Main declarations

- `ProbabilityTheory.IsMemorylessUpToScaling`,
  `ProbabilityTheory.IsMemorylessUpToScalingMeasure`: functional and measure-level memorylessness
  up to a scaling function `g`.
- `ProbabilityTheory.IsMemorylessUpToScaling.symm_eq`,
  `ProbabilityTheory.IsMemorylessUpToScaling.scale_eq_one_add_mul`,
  `ProbabilityTheory.IsMemorylessUpToScaling.scale_zero_eq_one`: symmetry and affine rigidity
  `g x = 1 + c * x` of the scaling function on the positive-survival half-line.
- `ProbabilityTheory.IsMemorylessUpToScaling.upperQuantile_mul`,
  `ProbabilityTheory.IsMemorylessUpToScaling.upperQuantile_div_nat`,
  `ProbabilityTheory.IsMemorylessUpToScalingMeasure.quantile_one_sub_mul`,
  `ProbabilityTheory.IsMemorylessUpToScalingMeasure.quantile_one_sub_div_nat`: exact affine
  scaling identities for upper quantiles at `u * v` and `u / j`.
- `ProbabilityTheory.isMemorylessUpToScalingMeasure_expMeasure`,
  `ProbabilityTheory.isMemorylessUpToScalingMeasure_uniformMeasure`,
  `ProbabilityTheory.isMemorylessUpToScalingMeasure_betaMeasure_one_left`,
  `ProbabilityTheory.isMemorylessUpToScalingMeasure_generalizedParetoMeasure`,
  `ProbabilityTheory.quantile_one_sub_div_expMeasure_one`,
  `ProbabilityTheory.quantile_one_sub_paretoMeasure_one`,
  `ProbabilityTheory.quantile_one_sub_div_paretoMeasure`: Gnedenko family bridges to `TauCeti`.
- `ProbabilityTheory.not_isMemorylessUpToScalingMeasure_uniformMeasure_one_two`,
  `ProbabilityTheory.exists_isMemorylessUpToScaling`,
  `ProbabilityTheory.exists_not_isMemorylessUpToScaling`: positive and negative witnesses.
- `ProbabilityTheory.sum_log_Icc_eq_log_factorial`,
  `ProbabilityTheory.sum_harmonic_Icc_eq`,
  `ProbabilityTheory.sum_div_add_one_Icc_eq`,
  `ProbabilityTheory.iidExpMaxVar`, `ProbabilityTheory.iidExpMaxVar_le`,
  `ProbabilityTheory.tendsto_iidExpMaxVar_div_sq`,
  `ProbabilityTheory.paretoPowerSum`,
  `ProbabilityTheory.tendsto_paretoPowerSum_div_rpow`,
  `ProbabilityTheory.tendsto_centralParetoRatio`: exact and asymptotic extreme-order sum
  identities.
-/

public section

open Filter Function MeasureTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Memoryless-Up-To-Scaling Functional Equation and Affine Characterization -/

section FunctionalEquation

/-- A survival-type function `S : ℝ → ℝ` is *memoryless up to scaling* with scaling function
`g : ℝ → ℝ` if for all `x, s ≥ 0` with `0 < S x` and `0 < S s`,
`S (x + g x * s) = S x * S s`. -/
def IsMemorylessUpToScaling (S g : ℝ → ℝ) : Prop :=
  ∀ x s : ℝ, 0 ≤ x → 0 ≤ s → 0 < S x → 0 < S s → S (x + g x * s) = S x * S s

/-- Definitional expansion of `IsMemorylessUpToScaling`. -/
theorem isMemorylessUpToScaling_def (S g : ℝ → ℝ) :
    IsMemorylessUpToScaling S g ↔
      ∀ x s : ℝ, 0 ≤ x → 0 ≤ s → 0 < S x → 0 < S s → S (x + g x * s) = S x * S s :=
  Iff.rfl

/-- Characterization of `IsMemorylessUpToScaling`. -/
@[simp, grind =]
theorem isMemorylessUpToScaling_iff (S g : ℝ → ℝ) :
    IsMemorylessUpToScaling S g ↔
      ∀ x s : ℝ, 0 ≤ x → 0 ≤ s → 0 < S x → 0 < S s → S (x + g x * s) = S x * S s :=
  Iff.rfl

/-- Evaluation of `IsMemorylessUpToScaling` at nonnegative points of positive survival. -/
theorem IsMemorylessUpToScaling.apply {S g : ℝ → ℝ} (hS : IsMemorylessUpToScaling S g)
    {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hSx : 0 < S x) (hSs : 0 < S s) :
    S (x + g x * s) = S x * S s :=
  hS x s hx hs hSx hSs

/-- Congruence of `IsMemorylessUpToScaling` under agreement of the scaling function on the
positive-survival half-line `{x | 0 ≤ x ∧ 0 < S x}`. -/
theorem IsMemorylessUpToScaling.congr {S g₁ g₂ : ℝ → ℝ} (hS : IsMemorylessUpToScaling S g₁)
    (hg : ∀ x, 0 ≤ x → 0 < S x → g₁ x = g₂ x) : IsMemorylessUpToScaling S g₂ :=
  fun x s hx hs hSx hSs ↦ by rw [← hg x hx hSx]; exact hS x s hx hs hSx hSs

/-- Symmetric form of memorylessness up to an affine scale `g x = 1 + c * x`:
`S (x + s + c * x * s) = S x * S s`. -/
theorem isMemorylessUpToScaling_affine_iff (S : ℝ → ℝ) (c : ℝ) :
    IsMemorylessUpToScaling S (fun x ↦ 1 + c * x) ↔
      ∀ x s : ℝ, 0 ≤ x → 0 ≤ s → 0 < S x → 0 < S s → S (x + s + c * x * s) = S x * S s := by
  rw [isMemorylessUpToScaling_def]
  refine forall_congr' fun x ↦ forall_congr' fun s ↦ ?_
  have harg : x + (1 + c * x) * s = x + s + c * x * s := by ring
  rw [harg]

/-- A real measure `μ` is *memoryless up to scaling* with scaling function `g : ℝ → ℝ` if its
survival function `survivalFun μ` satisfies `IsMemorylessUpToScaling`. -/
def IsMemorylessUpToScalingMeasure (μ : Measure ℝ) (g : ℝ → ℝ) : Prop :=
  IsMemorylessUpToScaling (survivalFun μ) g

/-- Definitional expansion of `IsMemorylessUpToScalingMeasure`. -/
theorem isMemorylessUpToScalingMeasure_def (μ : Measure ℝ) (g : ℝ → ℝ) :
    IsMemorylessUpToScalingMeasure μ g ↔ IsMemorylessUpToScaling (survivalFun μ) g :=
  Iff.rfl

/-- Characterization of `IsMemorylessUpToScalingMeasure` in terms of `survivalFun μ`. -/
@[simp, grind =]
theorem isMemorylessUpToScalingMeasure_iff (μ : Measure ℝ) (g : ℝ → ℝ) :
    IsMemorylessUpToScalingMeasure μ g ↔
      ∀ x s : ℝ, 0 ≤ x → 0 ≤ s → 0 < survivalFun μ x → 0 < survivalFun μ s →
        survivalFun μ (x + g x * s) = survivalFun μ x * survivalFun μ s :=
  Iff.rfl

/-- Evaluation of `IsMemorylessUpToScalingMeasure` at nonnegative points of positive survival. -/
theorem IsMemorylessUpToScalingMeasure.apply {μ : Measure ℝ} {g : ℝ → ℝ}
    (hμ : IsMemorylessUpToScalingMeasure μ g) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s)
    (hSx : 0 < survivalFun μ x) (hSs : 0 < survivalFun μ s) :
    survivalFun μ (x + g x * s) = survivalFun μ x * survivalFun μ s :=
  hμ x s hx hs hSx hSs

/-- Congruence of `IsMemorylessUpToScalingMeasure` under agreement of the scaling function on the
positive-survival half-line. -/
theorem IsMemorylessUpToScalingMeasure.congr {μ : Measure ℝ} {g₁ g₂ : ℝ → ℝ}
    (hμ : IsMemorylessUpToScalingMeasure μ g₁)
    (hg : ∀ x, 0 ≤ x → 0 < survivalFun μ x → g₁ x = g₂ x) :
    IsMemorylessUpToScalingMeasure μ g₂ :=
  IsMemorylessUpToScaling.congr hμ hg

/-- Symmetry of the argument `x + g x * s = s + g s * x` when `S` is memoryless up to scaling and
injective on `{t | 0 ≤ t ∧ 0 < S t}`, for nonnegative scaling values `g x, g s ≥ 0`. -/
theorem IsMemorylessUpToScaling.symm_eq {S g : ℝ → ℝ} (hS : IsMemorylessUpToScaling S g)
    (hinj : InjOn S {t : ℝ | 0 ≤ t ∧ 0 < S t}) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s)
    (hSx : 0 < S x) (hSs : 0 < S s) (hgx : 0 ≤ g x) (hgs : 0 ≤ g s) :
    x + g x * s = s + g s * x := by
  have h1 : S (x + g x * s) = S x * S s := hS x s hx hs hSx hSs
  have h2 : S (s + g s * x) = S s * S x := hS s x hs hx hSs hSx
  have hmem1 : x + g x * s ∈ {t : ℝ | 0 ≤ t ∧ 0 < S t} :=
    ⟨add_nonneg hx (mul_nonneg hgx hs), h1 ▸ mul_pos hSx hSs⟩
  have hmem2 : s + g s * x ∈ {t : ℝ | 0 ≤ t ∧ 0 < S t} :=
    ⟨add_nonneg hs (mul_nonneg hgs hx), h2 ▸ mul_pos hSs hSx⟩
  exact hinj hmem1 hmem2 (h1.trans (mul_comm (S x) (S s) ▸ h2.symm))

/-- Affine rigidity of the scaling function: if `S` is memoryless up to scaling with nonnegative
scale `g` and injective on `{t | 0 ≤ t ∧ 0 < S t}`, and `0 < S x₀` at some `0 < x₀`, then
`g x = 1 + ((g x₀ - 1) / x₀) * x` for all `x ≥ 0` with `0 < S x`. -/
theorem IsMemorylessUpToScaling.scale_eq_one_add_mul {S g : ℝ → ℝ}
    (hS : IsMemorylessUpToScaling S g) (hinj : InjOn S {t : ℝ | 0 ≤ t ∧ 0 < S t})
    (hg : ∀ t, 0 ≤ t → 0 < S t → 0 ≤ g t) {x₀ : ℝ} (hx₀ : 0 < x₀) (hSx₀ : 0 < S x₀)
    {x : ℝ} (hx : 0 ≤ x) (hSx : 0 < S x) :
    g x = 1 + ((g x₀ - 1) / x₀) * x := by
  have hsym := hS.symm_eq hinj hx hx₀.le hSx hSx₀ (hg x hx hSx) (hg x₀ hx₀.le hSx₀)
  have hx₀ne : x₀ ≠ 0 := hx₀.ne'
  field_simp [hx₀ne]
  linarith

/-- Normalization `g 0 = 1` deduced from affine rigidity whenever `0 < S 0` and `0 < S x₀` for
some `0 < x₀`. -/
theorem IsMemorylessUpToScaling.scale_zero_eq_one {S g : ℝ → ℝ}
    (hS : IsMemorylessUpToScaling S g) (hinj : InjOn S {t : ℝ | 0 ≤ t ∧ 0 < S t})
    (hg : ∀ t, 0 ≤ t → 0 < S t → 0 ≤ g t) {x₀ : ℝ} (hx₀ : 0 < x₀) (hSx₀ : 0 < S x₀)
    (hS0 : 0 < S 0) : g 0 = 1 := by
  simpa using hS.scale_eq_one_add_mul hinj hg hx₀ hSx₀ le_rfl hS0

/-- Upper-quantile affine scaling identity: if `S` is antitone with `S 0 = 1` and memoryless up to
affine scaling `g x = 1 + c * x`, and `Q` inverts `S` between `(0, 1]` and `{x ≥ 0 | 0 < S x}`,
then `Q (u * v) = Q u + (1 + c * Q u) * Q v` for all `u, v ∈ (0, 1]`. -/
theorem IsMemorylessUpToScaling.upperQuantile_mul {S Q : ℝ → ℝ} {c : ℝ}
    (hS : IsMemorylessUpToScaling S (fun x ↦ 1 + c * x)) (hS_anti : Antitone S)
    (hS0 : S 0 = 1) (hQ_nonneg : ∀ w ∈ Ioc (0 : ℝ) 1, 0 ≤ Q w)
    (hSQ : ∀ w ∈ Ioc (0 : ℝ) 1, S (Q w) = w)
    (hQS : ∀ x, 0 ≤ x → 0 < S x → Q (S x) = x)
    {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) :
    Q (u * v) = Q u + (1 + c * Q u) * Q v := by
  rcases eq_or_lt_of_le hv.2 with rfl | hv_lt
  · have hQ1 : Q 1 = 0 := by simpa [hS0] using hQS 0 le_rfl (by linarith)
    rw [mul_one, hQ1, mul_zero, add_zero]
  · have hQu : 0 ≤ Q u := hQ_nonneg u hu
    have hQv : 0 ≤ Q v := hQ_nonneg v hv
    have hSQu : S (Q u) = u := hSQ u hu
    have hSQv : S (Q v) = v := hSQ v hv
    have heq : S (Q u + (1 + c * Q u) * Q v) = u * v := by
      have h := hS (Q u) (Q v) hQu hQv (hSQu.symm ▸ hu.1) (hSQv.symm ▸ hv.1)
      rwa [hSQu, hSQv] at h
    have hlt : S (Q u + (1 + c * Q u) * Q v) < S (Q u) := by
      rw [heq, hSQu]; exact mul_lt_of_lt_one_right hu.1 hv_lt
    have hgt : Q u < Q u + (1 + c * Q u) * Q v := by
      by_contra hle
      exact hlt.not_ge (hS_anti (not_lt.mp hle))
    have harg_nonneg : 0 ≤ Q u + (1 + c * Q u) * Q v := hQu.trans hgt.le
    have harg_pos : 0 < S (Q u + (1 + c * Q u) * Q v) := heq ▸ mul_pos hu.1 hv.1
    rw [← heq, hQS _ harg_nonneg harg_pos]

/-- Symmetric form of `IsMemorylessUpToScaling.upperQuantile_mul`. -/
theorem IsMemorylessUpToScaling.upperQuantile_mul_comm {S Q : ℝ → ℝ} {c : ℝ}
    (hS : IsMemorylessUpToScaling S (fun x ↦ 1 + c * x)) (hS_anti : Antitone S)
    (hS0 : S 0 = 1) (hQ_nonneg : ∀ w ∈ Ioc (0 : ℝ) 1, 0 ≤ Q w)
    (hSQ : ∀ w ∈ Ioc (0 : ℝ) 1, S (Q w) = w)
    (hQS : ∀ x, 0 ≤ x → 0 < S x → Q (S x) = x)
    {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) :
    Q (u * v) = Q v + (1 + c * Q v) * Q u := by
  rw [mul_comm]; exact hS.upperQuantile_mul hS_anti hS0 hQ_nonneg hSQ hQS hv hu

/-- Upper-quantile affine scaling identity at `v = 1 / j` (`1 ≤ j`):
`Q (u / j) = (1 + c * Q (1 / j)) * Q u + Q (1 / j)` (equivalently
`Q u + Q (1 / j) * (1 + c * Q u)`). -/
theorem IsMemorylessUpToScaling.upperQuantile_div_nat {S Q : ℝ → ℝ} {c : ℝ}
    (hS : IsMemorylessUpToScaling S (fun x ↦ 1 + c * x)) (hS_anti : Antitone S)
    (hS0 : S 0 = 1) (hQ_nonneg : ∀ w ∈ Ioc (0 : ℝ) 1, 0 ≤ Q w)
    (hSQ : ∀ w ∈ Ioc (0 : ℝ) 1, S (Q w) = w)
    (hQS : ∀ x, 0 ≤ x → 0 < S x → Q (S x) = x)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) {j : ℕ} (hj : 1 ≤ j) :
    Q (u / (j : ℝ)) = (1 + c * Q (1 / (j : ℝ))) * Q u + Q (1 / (j : ℝ)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hj_ge : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hv : (1 / (j : ℝ)) ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos one_pos hj_pos, div_le_one_of_le₀ hj_ge hj_pos.le⟩
  rw [div_eq_mul_one_div, hS.upperQuantile_mul hS_anti hS0 hQ_nonneg hSQ hQS hu hv]
  ring

/-- Measure-level upper-quantile affine scaling identity: if `μ` is memoryless up to affine scaling
`g x = 1 + c * x`, with continuous `cdf μ`, `cdf μ 0 = 0`, and `survivalFun μ` injective on
`{t | 0 ≤ t ∧ 0 < survivalFun μ t}`, then for all `u, v ∈ (0, 1]`,
`μ.quantile (1 - u * v) = μ.quantile (1 - u) + (1 + c * μ.quantile (1 - u)) * μ.quantile (1 - v)`.
-/
theorem IsMemorylessUpToScalingMeasure.quantile_one_sub_mul {μ : Measure ℝ} {c : ℝ}
    (hμ : IsMemorylessUpToScalingMeasure μ (fun x ↦ 1 + c * x)) (hcont : Continuous (cdf μ))
    (hcdf0 : cdf μ 0 = 0) (hinj : InjOn (survivalFun μ) {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t})
    {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) :
    μ.quantile (1 - u * v) =
      μ.quantile (1 - u) + (1 + c * μ.quantile (1 - u)) * μ.quantile (1 - v) := by
  have hS0 : survivalFun μ 0 = 1 := by rw [survivalFun_def, hcdf0, sub_zero]
  have hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := by
      by_contra hlt
      exact ha.1.not_ge (hcdf0 ▸ monotone_cdf μ (not_le.mp hlt).le)
    have hb0 : 0 ≤ b := ha0.trans hab.le
    have hSa : 0 < survivalFun μ a := survivalFun_pos_iff_cdf_lt_one.mpr ha.2
    have hSb : 0 < survivalFun μ b := survivalFun_pos_iff_cdf_lt_one.mpr hb.2
    refine (monotone_cdf μ hab.le).lt_of_ne fun heq ↦ hab.ne ?_
    exact hinj ⟨ha0, hSa⟩ ⟨hb0, hSb⟩ (by rw [survivalFun_def, survivalFun_def, heq])
  refine IsMemorylessUpToScaling.upperQuantile_mul (S := survivalFun μ)
    (Q := fun w ↦ μ.quantile (1 - w)) hμ (antitone_survivalFun μ) hS0 ?_ ?_ ?_ hu hv
  · intro w hw
    rcases eq_or_lt_of_le hw.2 with rfl | hw1
    · simp
    · exact ((Measure.lt_quantile_iff μ (sub_pos.mpr hw1) (by linarith [hw.1])).mpr
        (hcdf0.symm ▸ sub_pos.mpr hw1)).le
  · intro w hw
    rcases eq_or_lt_of_le hw.2 with rfl | hw1
    · simpa [sub_self] using hS0
    · rw [survivalFun_def, Measure.cdf_quantile μ hcont (sub_pos.mpr hw1) (by linarith [hw.1])]
      ring
  · intro x hx hSx
    rcases eq_or_lt_of_le (survivalFun_le_one μ x) with h1 | hlt1
    · have hx0 : x = 0 := hinj ⟨hx, hSx⟩ ⟨le_rfl, hS0 ▸ one_pos⟩ (h1.trans hS0.symm)
      subst hx0; simp [hS0]
    · have hcdf_eq : 1 - survivalFun μ x = cdf μ x := by rw [survivalFun_def]; ring
      rw [hcdf_eq]
      exact Measure.quantile_cdf μ hmono
        ⟨by linarith [survivalFun_def μ x], survivalFun_pos_iff_cdf_lt_one.mp hSx⟩

/-- Measure-level upper-quantile affine scaling identity at `v = 1 / j` (`1 ≤ j`):
`μ.quantile (1 - u / j) = (1 + c * μ.quantile (1 - 1 / j)) * μ.quantile (1 - u) +`
`μ.quantile (1 - 1 / j)`. -/
theorem IsMemorylessUpToScalingMeasure.quantile_one_sub_div_nat {μ : Measure ℝ} {c : ℝ}
    (hμ : IsMemorylessUpToScalingMeasure μ (fun x ↦ 1 + c * x)) (hcont : Continuous (cdf μ))
    (hcdf0 : cdf μ 0 = 0) (hinj : InjOn (survivalFun μ) {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t})
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) {j : ℕ} (hj : 1 ≤ j) :
    μ.quantile (1 - u / (j : ℝ)) =
      (1 + c * μ.quantile (1 - 1 / (j : ℝ))) * μ.quantile (1 - u) +
        μ.quantile (1 - 1 / (j : ℝ)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hj_ge : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hv : (1 / (j : ℝ)) ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos one_pos hj_pos, div_le_one_of_le₀ hj_ge hj_pos.le⟩
  rw [div_eq_mul_one_div, hμ.quantile_one_sub_mul hcont hcdf0 hinj hu hv]
  ring

end FunctionalEquation

/-! ### 2. Gnedenko Canonical Families Bridged to `TauCeti` Measures -/

section GnedenkoFamilies

/-! #### Exponential family (Gnedenko Gumbel class, `c = 0`) -/

/-- Piecewise closed form of `survivalFun (expMeasure θ)` for positive rate `θ`. -/
theorem survivalFun_expMeasure {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    survivalFun (expMeasure θ) x = if 0 ≤ x then Real.exp (-θ * x) else 1 := by
  split_ifs with hx
  · exact survivalFun_expMeasure_of_nonneg hθ hx
  · exact survivalFun_expMeasure_of_neg hθ (not_le.mp hx)

/-- Every positive-rate exponential law is memoryless up to unit scaling (`g x = 1`, `c = 0`). -/
theorem isMemorylessUpToScalingMeasure_expMeasure {θ : ℝ} (hθ : 0 < θ) :
    IsMemorylessUpToScalingMeasure (expMeasure θ) (fun _ ↦ 1) := by
  intro x s hx hs _ _
  simpa [one_mul] using survivalFun_expMeasure_add hθ hx hs

/-- Upper quantile `(expMeasure θ).quantile (1 - u) = -Real.log u / θ` for `0 < θ` and
`u ∈ (0, 1)`. -/
theorem quantile_one_sub_expMeasure {θ u : ℝ} (hθ : 0 < θ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (expMeasure θ).quantile (1 - u) = -Real.log u / θ := by
  have h1u : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩
  rw [quantile_expMeasure hθ h1u, sub_sub_cancel]

/-- Additive shift identity for exponential upper quantiles at `u / j` (`1 ≤ j`):
`(expMeasure θ).quantile (1 - u / j) = (expMeasure θ).quantile (1 - u) + Real.log j / θ`. -/
theorem quantile_one_sub_div_expMeasure {θ u : ℝ} {j : ℕ} (hθ : 0 < θ) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hj : 1 ≤ j) :
    (expMeasure θ).quantile (1 - u / (j : ℝ)) =
      (expMeasure θ).quantile (1 - u) + Real.log (j : ℝ) / θ := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hj_ge : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have huj : u / (j : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hu.1 hj_pos, (div_lt_one hj_pos).mpr (hu.2.trans_le hj_ge)⟩
  rw [quantile_one_sub_expMeasure hθ huj, quantile_one_sub_expMeasure hθ hu,
    Real.log_div hu.1.ne' hj_pos.ne']
  ring

/-- Unit-rate specialization of `quantile_one_sub_div_expMeasure`:
`(expMeasure 1).quantile (1 - u / j) = (expMeasure 1).quantile (1 - u) + Real.log j`. -/
theorem quantile_one_sub_div_expMeasure_one {u : ℝ} {j : ℕ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hj : 1 ≤ j) :
    (expMeasure 1).quantile (1 - u / (j : ℝ)) =
      (expMeasure 1).quantile (1 - u) + Real.log (j : ℝ) := by
  simpa using quantile_one_sub_div_expMeasure one_pos hu hj

/-! #### Uniform family (Gnedenko Reversed Weibull class, `β = 1`, `c = -1 / b`) -/

/-- Piecewise closed form of `survivalFun (uniformMeasure a b)` for `a < b`. -/
theorem survivalFun_uniformMeasure {a b : ℝ} (hab : a < b) (x : ℝ) :
    survivalFun (uniformMeasure a b) x =
      if x ≤ a then 1 else if b ≤ x then 0 else (b - x) / (b - a) := by
  rw [survivalFun_def, cdf_uniformMeasure hab]
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [hba]; ring

/-- Every uniform law on `(0, b]` (`0 < b`) is memoryless up to affine scaling
`g x = 1 - x / b` (`c = -1 / b`). -/
theorem isMemorylessUpToScalingMeasure_uniformMeasure {b : ℝ} (hb : 0 < b) :
    IsMemorylessUpToScalingMeasure (uniformMeasure 0 b) (fun x ↦ 1 - x / b) := by
  intro x s hx hs hSx hSs
  have hxb : x < b := by
    by_contra hle
    rw [survivalFun_uniformMeasure hb, ite_eq_right (not_le.mpr (hb.trans_le (not_lt.mp hle))),
      ite_eq_left (not_lt.mp hle)] at hSx
    exact lt_irrefl 0 hSx
  have hsb : s < b := by
    by_contra hle
    rw [survivalFun_uniformMeasure hb, ite_eq_right (not_le.mpr (hb.trans_le (not_lt.mp hle))),
      ite_eq_left (not_lt.mp hle)] at hSs
    exact lt_irrefl 0 hSs
  have hS_eq : ∀ t : ℝ, 0 ≤ t → t < b → survivalFun (uniformMeasure 0 b) t = (b - t) / b := by
    intro t ht0 htb
    rw [survivalFun_uniformMeasure hb]
    rcases ht0.eq_or_lt with rfl | htpos
    · simp [hb.ne']
    · rw [ite_eq_right htpos.not_ge, ite_eq_right htb.not_ge, sub_zero]
  have hgx : 0 < 1 - x / b := by
    rw [sub_pos, div_lt_one hb]; exact hxb
  have harg0 : 0 ≤ x + (1 - x / b) * s := add_nonneg hx (mul_nonneg hgx.le hs)
  have hargb : x + (1 - x / b) * s < b := by
    have hdiff : b - (x + (1 - x / b) * s) = (b - x) * (b - s) / b := by
      field_simp [hb.ne']; ring
    linarith [div_pos (mul_pos (sub_pos.mpr hxb) (sub_pos.mpr hsb)) hb]
  rw [hS_eq _ harg0 hargb, hS_eq x hx hxb, hS_eq s hs hsb]
  field_simp [hb.ne']; ring

/-- Upper quantile `(uniformMeasure a b).quantile (1 - u) = b - (b - a) * u` for `a < b` and
`u ∈ (0, 1)`. -/
theorem quantile_one_sub_uniformMeasure {a b u : ℝ} (hab : a < b) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (uniformMeasure a b).quantile (1 - u) = b - (b - a) * u := by
  have h1u : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩
  rw [quantile_uniformMeasure hab h1u]; ring

/-- Standard uniform upper quantile at `u / j` (`1 ≤ j`):
`(uniformMeasure 0 1).quantile (1 - u / j) = 1 - u / j`. -/
theorem quantile_one_sub_div_uniformMeasure_zero_one {u : ℝ} {j : ℕ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hj : 1 ≤ j) :
    (uniformMeasure 0 1).quantile (1 - u / (j : ℝ)) = 1 - u / (j : ℝ) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hj_ge : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have huj : u / (j : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hu.1 hj_pos, (div_lt_one hj_pos).mpr (hu.2.trans_le hj_ge)⟩
  simpa using quantile_one_sub_uniformMeasure zero_lt_one huj

/-! #### Beta(1, β) family (Gnedenko Reversed Weibull class, `c = -1`) -/

/-- Survival function of `betaMeasure 1 β` (`0 < β`) on `[0, 1]`: `(1 - x) ^ β`. -/
theorem survivalFun_betaMeasure_one_left {β x : ℝ} (hβ : 0 < β) (hx : x ∈ Icc (0 : ℝ) 1) :
    survivalFun (betaMeasure 1 β) x = (1 - x) ^ β := by
  rw [survivalFun_def, cdf_betaMeasure_eq one_pos hβ,
    TauCeti.regularizedIncompleteBeta_symm one_pos hβ, sub_sub_cancel,
    TauCeti.regularizedIncompleteBeta_one_right hβ (by linarith [hx.2]) (by linarith [hx.1])]

/-- Every `betaMeasure 1 β` (`0 < β`) is memoryless up to affine scaling `g x = 1 - x` (`c = -1`).
-/
theorem isMemorylessUpToScalingMeasure_betaMeasure_one_left {β : ℝ} (hβ : 0 < β) :
    IsMemorylessUpToScalingMeasure (betaMeasure 1 β) (fun x ↦ 1 - x) := by
  intro x s hx hs hSx hSs
  have hx1 : x < 1 := by
    rw [survivalFun_pos_iff_cdf_lt_one, cdf_betaMeasure_eq one_pos hβ,
      TauCeti.regularizedIncompleteBeta_lt_one_iff one_pos hβ] at hSx
    exact hSx
  have hs1 : s < 1 := by
    rw [survivalFun_pos_iff_cdf_lt_one, cdf_betaMeasure_eq one_pos hβ,
      TauCeti.regularizedIncompleteBeta_lt_one_iff one_pos hβ] at hSs
    exact hSs
  have harg0 : 0 ≤ x + (1 - x) * s := add_nonneg hx (mul_nonneg (sub_pos.mpr hx1).le hs)
  have harg1 : x + (1 - x) * s ≤ 1 := by nlinarith
  rw [survivalFun_betaMeasure_one_left hβ ⟨harg0, harg1⟩,
    survivalFun_betaMeasure_one_left hβ ⟨hx, hx1.le⟩,
    survivalFun_betaMeasure_one_left hβ ⟨hs, hs1.le⟩,
    show 1 - (x + (1 - x) * s) = (1 - x) * (1 - s) by ring,
    Real.mul_rpow (sub_pos.mpr hx1).le (sub_pos.mpr hs1).le]

/-- Upper quantile of `betaMeasure 1 β` (`0 < β`) at `u ∈ (0, 1)`: `1 - u ^ β⁻¹`. -/
theorem quantile_one_sub_betaMeasure_one_left {β u : ℝ} (hβ : 0 < β) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (betaMeasure 1 β).quantile (1 - u) = 1 - u ^ β⁻¹ := by
  have hp : IsProbabilityMeasure (betaMeasure 1 β) := isProbabilityMeasureBeta one_pos hβ
  have h1u : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩
  have hupow : u ^ β⁻¹ ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hu.1 _, Real.rpow_lt_one hu.1.le hu.2 (inv_pos.mpr hβ)⟩
  have hmem : 1 - u ^ β⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hupow.2], by linarith [hupow.1]⟩
  have hcdf_eq : cdf (betaMeasure 1 β) (1 - u ^ β⁻¹) = 1 - u := by
    have hS := survivalFun_betaMeasure_one_left hβ hmem
    rw [survivalFun_def, sub_sub_cancel, ← Real.rpow_mul hu.1.le, inv_mul_cancel₀ hβ.ne',
      Real.rpow_one] at hS
    linarith
  have hstrict : StrictMonoOn (cdf (betaMeasure 1 β)) (Icc (0 : ℝ) 1) := by
    intro a ha b hb hab
    rw [cdf_betaMeasure_eq one_pos hβ, cdf_betaMeasure_eq one_pos hβ]
    exact TauCeti.strictMonoOn_regularizedIncompleteBeta one_pos hβ ha hb hab
  have hae : ∀ᵐ x ∂betaMeasure 1 β, x ∈ Icc (0 : ℝ) 1 := by
    have h1 : betaMeasure 1 β (Iio 0) = 0 := by
      have h0 : (betaMeasure 1 β).real (Iic 0) = 0 := by
        rw [measureReal_Iic_betaMeasure one_pos hβ,
          TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos one_ne_zero β le_rfl]
      exact measure_mono_null Iio_subset_Iic_self
        ((measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp h0)
    have h2 : betaMeasure 1 β (Ioi 1) = 0 := by
      have h1' : (betaMeasure 1 β).real (Ioi 1) = 0 := by
        rw [measureReal_Ioi_betaMeasure one_pos hβ,
          TauCeti.regularizedIncompleteBeta_eq_one_of_one_le zero_le_one hβ le_rfl, sub_self]
      exact (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp h1'
    have hcompl : (Icc (0 : ℝ) 1)ᶜ = Iio 0 ∪ Ioi 1 := by
      ext x; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi]
      by_cases hx : x < 0
      · simp [hx, hx.not_ge]
      · simp [hx, not_lt.mp hx]
    rw [ae_iff]
    change betaMeasure 1 β (Icc (0 : ℝ) 1)ᶜ = 0
    rw [hcompl]
    exact measure_union_null h1 h2
  exact (Measure.quantile_eq_iff_of_ae_mem_of_strictMonoOn (betaMeasure 1 β) ordConnected_Icc hae
    (continuous_cdf_betaMeasure one_pos hβ) hstrict h1u).mpr ⟨hmem, hcdf_eq⟩

/-! #### Generalized Pareto family (unifying all three Gnedenko classes, `c = ξ / s`) -/

/-- Piecewise closed form of `survivalFun (generalizedParetoMeasure s ξ)` for `0 < s`. -/
theorem survivalFun_generalizedParetoMeasure {s : ℝ} (hs : 0 < s) (ξ x : ℝ) :
    survivalFun (generalizedParetoMeasure s ξ) x =
      if x ≤ 0 then 1 else if ξ = 0 then Real.exp (-x / s)
      else if 0 < 1 + ξ * x / s then (1 + ξ * x / s) ^ (-1 / ξ) else 0 := by
  rw [survivalFun_def, cdf_generalizedParetoMeasure_eq hs]
  split_ifs <;> ring

/-- Every generalized Pareto law `generalizedParetoMeasure s ξ` (`0 < s`, any `ξ : ℝ`) is
memoryless up to affine scaling `g x = 1 + (ξ / s) * x`, unifying all three Gnedenko classes:
Reversed Weibull (`ξ < 0`), Gumbel / Exponential (`ξ = 0`), and shifted Fréchet / Pareto
(`ξ > 0`). -/
theorem isMemorylessUpToScalingMeasure_generalizedParetoMeasure {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    IsMemorylessUpToScalingMeasure (generalizedParetoMeasure s ξ) (fun x ↦ 1 + (ξ / s) * x) := by
  intro x t hx ht hSx hSt
  have hwx : 0 < 1 + ξ * x / s := by
    have h := (cdf_generalizedParetoMeasure_lt_one_iff hs hx).mp
      (survivalFun_pos_iff_cdf_lt_one.mp hSx)
    have hpos := div_pos h hs
    simpa [add_div, hs.ne'] using hpos
  have hwt : 0 < 1 + ξ * t / s := by
    have h := (cdf_generalizedParetoMeasure_lt_one_iff hs ht).mp
      (survivalFun_pos_iff_cdf_lt_one.mp hSt)
    have hpos := div_pos h hs
    simpa [add_div, hs.ne'] using hpos
  have harg_nonneg : 0 ≤ x + (1 + (ξ / s) * x) * t := by
    have h1 : 0 < 1 + (ξ / s) * x := by simpa [div_mul_eq_mul_div] using hwx
    exact add_nonneg hx (mul_nonneg h1.le ht)
  by_cases hξ : ξ = 0
  · subst hξ
    have hS0 : ∀ y : ℝ, 0 ≤ y →
        survivalFun (generalizedParetoMeasure s 0) y = Real.exp (-y / s) := by
      intro y hy
      rw [survivalFun_generalizedParetoMeasure hs]
      rcases hy.eq_or_lt with rfl | hypos
      · simp
      · simp [hypos.not_ge]
    rw [hS0 _ harg_nonneg, hS0 x hx, hS0 t ht, ← Real.exp_add]
    congr 1; field_simp [hs.ne']; ring
  · have hS_nz : ∀ y : ℝ, 0 ≤ y → 0 < 1 + ξ * y / s →
        survivalFun (generalizedParetoMeasure s ξ) y = (1 + ξ * y / s) ^ (-1 / ξ) := by
      intro y hy hwy
      rw [survivalFun_generalizedParetoMeasure hs]
      rcases hy.eq_or_lt with rfl | hypos
      · simp
      · simp [hypos.not_ge, hξ, hwy]
    have hprod : 1 + ξ * (x + (1 + (ξ / s) * x) * t) / s =
        (1 + ξ * x / s) * (1 + ξ * t / s) := by
      field_simp [hs.ne']; ring
    have hw_arg : 0 < 1 + ξ * (x + (1 + (ξ / s) * x) * t) / s := hprod ▸ mul_pos hwx hwt
    rw [hS_nz _ harg_nonneg hw_arg, hS_nz x hx hwx, hS_nz t ht hwt, hprod,
      Real.mul_rpow hwx.le hwt.le]

/-- Upper quantile of `generalizedParetoMeasure s ξ` (`0 < s`, `u ∈ (0, 1)`). -/
theorem quantile_one_sub_generalizedParetoMeasure {s u : ℝ} (hs : 0 < s) (ξ : ℝ)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    (generalizedParetoMeasure s ξ).quantile (1 - u) =
      if ξ = 0 then -s * Real.log u else s * (u ^ (-ξ) - 1) / ξ := by
  have h1u : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩
  rw [quantile_generalizedParetoMeasure hs ξ h1u, sub_sub_cancel]

/-! #### Pareto family (Gnedenko Fréchet class, shifted by threshold `t`) -/

/-- Piecewise closed form of `survivalFun (paretoMeasure t α)` for `0 < t`, `0 < α`. -/
theorem survivalFun_paretoMeasure {t α : ℝ} (ht : 0 < t) (hα : 0 < α) (x : ℝ) :
    survivalFun (paretoMeasure t α) x = if x < t then 1 else (t / x) ^ α := by
  rw [survivalFun_def, cdf_paretoMeasure_eq ht hα]
  split_ifs <;> ring

/-- Upper quantile `(paretoMeasure t α).quantile (1 - u) = t * u ^ (-1 / α)` for `0 < t`, `0 < α`,
and `u ∈ (0, 1)`. -/
theorem quantile_one_sub_paretoMeasure {t α u : ℝ} (ht : 0 < t) (hα : 0 < α)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    (paretoMeasure t α).quantile (1 - u) = t * u ^ (-1 / α) := by
  have h1u : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩
  rw [quantile_paretoMeasure ht hα h1u, sub_sub_cancel]

/-- Unit-threshold specialization: `(paretoMeasure 1 α).quantile (1 - u) = u ^ (-1 / α)`. -/
theorem quantile_one_sub_paretoMeasure_one {α u : ℝ} (hα : 0 < α) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (paretoMeasure 1 α).quantile (1 - u) = u ^ (-1 / α) := by
  simpa using quantile_one_sub_paretoMeasure one_pos hα hu

/-- Exact multiplicative scaling identity for Pareto upper quantiles at `u / j` (`1 ≤ j`):
`(paretoMeasure t α).quantile (1 - u / j) =`
`(j : ℝ) ^ (1 / α) * (paretoMeasure t α).quantile (1 - u)`. -/
theorem quantile_one_sub_div_paretoMeasure {t α u : ℝ} {j : ℕ} (ht : 0 < t) (hα : 0 < α)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hj : 1 ≤ j) :
    (paretoMeasure t α).quantile (1 - u / (j : ℝ)) =
      (j : ℝ) ^ (1 / α) * (paretoMeasure t α).quantile (1 - u) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hj_ge : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have huj : u / (j : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hu.1 hj_pos, (div_lt_one hj_pos).mpr (hu.2.trans_le hj_ge)⟩
  rw [quantile_one_sub_paretoMeasure ht hα huj, quantile_one_sub_paretoMeasure ht hα hu,
    Real.div_rpow hu.1.le hj_pos.le, div_eq_mul_inv, ← Real.rpow_neg hj_pos.le,
    show -(-1 / α) = 1 / α by ring]
  ring

/-! #### Positive and negative non-vacuity witnesses -/

/-- `uniformMeasure 0 1` is not memoryless under constant unit scaling `g x = 1`. -/
theorem not_isMemorylessUpToScalingMeasure_uniformMeasure_zero_one_const_one :
    ¬ IsMemorylessUpToScalingMeasure (uniformMeasure 0 1) (fun _ ↦ 1) := by
  intro h
  have hS : survivalFun (uniformMeasure 0 1) (1 / 2) = 1 / 2 := by
    rw [survivalFun_uniformMeasure zero_lt_one]; norm_num
  have h1 : survivalFun (uniformMeasure 0 1) 1 = 0 := by
    rw [survivalFun_uniformMeasure zero_lt_one]; norm_num
  have heq := h (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by linarith) (by linarith)
  rw [show (1 / 2 : ℝ) + 1 * (1 / 2) = 1 by norm_num, h1, hS] at heq
  norm_num at heq

/-- The shifted uniform law `uniformMeasure 1 2` is not memoryless up to scaling for *any*
scaling function `g : ℝ → ℝ`. -/
theorem not_isMemorylessUpToScalingMeasure_uniformMeasure_one_two (g : ℝ → ℝ) :
    ¬ IsMemorylessUpToScalingMeasure (uniformMeasure 1 2) g := by
  intro h
  have hab : (1 : ℝ) < 2 := by norm_num
  have hS_half : survivalFun (uniformMeasure 1 2) (1 / 2) = 1 := by
    rw [survivalFun_uniformMeasure hab]; norm_num
  have hS_three_halves : survivalFun (uniformMeasure 1 2) (3 / 2) = 1 / 2 := by
    rw [survivalFun_uniformMeasure hab]; norm_num
  have hS_five_fourths : survivalFun (uniformMeasure 1 2) (5 / 4) = 3 / 4 := by
    rw [survivalFun_uniformMeasure hab]; norm_num
  have h1 := h (1 / 2) (3 / 2) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  rw [hS_half, hS_three_halves, one_mul, survivalFun_uniformMeasure hab] at h1
  have hg : g (1 / 2) = 2 / 3 := by
    split_ifs at h1 with ha hb
    · norm_num at h1
    · norm_num at h1
    · linarith
  have h2 := h (1 / 2) (5 / 4) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  rw [hg, hS_half, hS_five_fourths, one_mul,
    show (1 / 2 : ℝ) + 2 / 3 * (5 / 4) = 4 / 3 by norm_num,
    survivalFun_uniformMeasure hab] at h2
  norm_num at h2

/-- Positive witness for `IsMemorylessUpToScalingMeasure`: `expMeasure 1` with unit scaling. -/
theorem exists_isMemorylessUpToScalingMeasure :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∃ g : ℝ → ℝ, IsMemorylessUpToScalingMeasure μ g :=
  ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos, fun _ ↦ 1,
    isMemorylessUpToScalingMeasure_expMeasure one_pos⟩

/-- Negative witness for `IsMemorylessUpToScalingMeasure`: `uniformMeasure 1 2` fails for every
scaling function `g`. -/
theorem exists_not_isMemorylessUpToScalingMeasure :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ g : ℝ → ℝ, ¬ IsMemorylessUpToScalingMeasure μ g :=
  ⟨uniformMeasure 1 2, isProbabilityMeasure_uniformMeasure (by norm_num),
    not_isMemorylessUpToScalingMeasure_uniformMeasure_one_two⟩

/-- Positive witness for `IsMemorylessUpToScaling`. -/
theorem exists_isMemorylessUpToScaling :
    ∃ S g : ℝ → ℝ, IsMemorylessUpToScaling S g :=
  ⟨survivalFun (expMeasure 1), fun _ ↦ 1, isMemorylessUpToScalingMeasure_expMeasure one_pos⟩

/-- Negative witness for `IsMemorylessUpToScaling`. -/
theorem exists_not_isMemorylessUpToScaling :
    ∃ S : ℝ → ℝ, ∀ g : ℝ → ℝ, ¬ IsMemorylessUpToScaling S g :=
  ⟨survivalFun (uniformMeasure 1 2), not_isMemorylessUpToScalingMeasure_uniformMeasure_one_two⟩

end GnedenkoFamilies

/-! ### 3. Harmonic Sums, Pareto Power Sums, and Extreme Order-Statistic Identities -/

section ExtremeOrderSums

/-- Sum of logarithms over `1..N`: `∑ j ∈ Finset.Icc 1 N, Real.log j = Real.log (N!)`. -/
theorem sum_log_Icc_eq_log_factorial (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, Real.log (j : ℝ) = Real.log (Nat.factorial N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), add_comm]

/-- Partial-summation identity for harmonic numbers:
`∑ j ∈ Finset.Icc 1 N, (harmonic j : ℝ) = (N + 1) * (harmonic N : ℝ) - N`. -/
theorem sum_harmonic_Icc_eq (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (harmonic j : ℝ) = ((N : ℝ) + 1) * (harmonic N : ℝ) - (N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih, harmonic_succ]
    push_cast
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
    ring

/-- Mean of independent uniform anti-diagonal maxima:
`∑ j ∈ Finset.Icc 1 N, j / (j + 1) = (N + 1) - (harmonic (N + 1) : ℝ)`. -/
theorem sum_div_add_one_Icc_eq (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (j : ℝ) / ((j : ℝ) + 1) =
      ((N : ℝ) + 1) - (harmonic (N + 1) : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih, harmonic_succ (n + 1)]
    push_cast
    have hne : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp [hne]
    ring

/-- Variance of the sum of `N` independent anti-diagonal maxima of i.i.d. `Exp(1)` weights:
`∑_{j=1}^N ∑_{i=1}^j 1 / i²`. -/
noncomputable def iidExpMaxVar (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc 1 j, ((i : ℝ) ^ 2)⁻¹

/-- Definitional expansion of `iidExpMaxVar`. -/
theorem iidExpMaxVar_def (N : ℕ) :
    iidExpMaxVar N = ∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc 1 j, ((i : ℝ) ^ 2)⁻¹ := by
  rfl

/-- At `N = 0`, `iidExpMaxVar 0 = 0`. -/
@[simp, grind =]
theorem iidExpMaxVar_zero : iidExpMaxVar 0 = 0 := by
  simp [iidExpMaxVar_def]

/-- Recurrence for `iidExpMaxVar` at `N + 1`. -/
theorem iidExpMaxVar_succ (N : ℕ) :
    iidExpMaxVar (N + 1) = iidExpMaxVar N + ∑ i ∈ Finset.Icc 1 (N + 1), ((i : ℝ) ^ 2)⁻¹ := by
  rw [iidExpMaxVar_def, iidExpMaxVar_def, Finset.sum_Icc_succ_top (Nat.succ_pos N)]

/-- Nonnegativity of `iidExpMaxVar N`. -/
theorem iidExpMaxVar_nonneg (N : ℕ) : 0 ≤ iidExpMaxVar N :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)

/-- Elementary telescoping bound `∑ i ∈ Finset.Icc 1 n, (i : ℝ)⁻² ≤ 2 - n⁻¹` for `1 ≤ n`. -/
private theorem sum_inv_sq_Icc_le_two_sub_inv {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, ((i : ℝ) ^ 2)⁻¹ ≤ 2 - (n : ℝ)⁻¹ := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hstep : (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast
      have hdiff : (k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹ = ((k : ℝ) * ((k : ℝ) + 1))⁻¹ := by
        rw [inv_sub_inv hk_pos.ne' hk1_pos.ne', add_sub_cancel_left, one_div]
      rw [hdiff]
      exact inv_anti₀ (mul_pos hk_pos hk1_pos) (by nlinarith)
    linarith

/-- Uniform upper bound `∑ i ∈ Finset.Icc 1 n, (i : ℝ)⁻² ≤ 2` for every `n : ℕ`. -/
theorem sum_inv_sq_Icc_le (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, ((i : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have h := sum_inv_sq_Icc_le_two_sub_inv hn
    have hinv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    linarith

/-- Linear upper bound on `iidExpMaxVar`: `iidExpMaxVar N ≤ 2 * N` for every `N : ℕ`. -/
theorem iidExpMaxVar_le (N : ℕ) : iidExpMaxVar N ≤ 2 * (N : ℝ) := by
  rw [iidExpMaxVar_def]
  calc ∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc 1 j, ((i : ℝ) ^ 2)⁻¹
      ≤ ∑ _j ∈ Finset.Icc 1 N, (2 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ sum_inv_sq_Icc_le j
    _ = 2 * (N : ℝ) := by
        simp [Finset.sum_const, Nat.card_Icc, mul_comm]

/-- The variance of the `N`-normalized i.i.d. `Exp(1)` complete-LPP time tends to `0`:
`iidExpMaxVar N / N² → 0` as `N → ∞`. -/
theorem tendsto_iidExpMaxVar_div_sq :
    Tendsto (fun N : ℕ ↦ iidExpMaxVar N / (N : ℝ) ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero (g := fun N : ℕ ↦ 2 / (N : ℝ))
    (fun N ↦ div_nonneg (iidExpMaxVar_nonneg N) (sq_nonneg _)) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hle : iidExpMaxVar N / (N : ℝ) ^ 2 ≤ (2 * (N : ℝ)) / (N : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (iidExpMaxVar_le N) (sq_nonneg _)
    rwa [show (2 * (N : ℝ)) / (N : ℝ) ^ 2 = 2 / (N : ℝ) by field_simp [hNpos.ne']] at hle

/-- The `N * (log N)²`-normalized variance `iidExpMaxVar N / (N * (log N)²)` tends to `0`. -/
theorem tendsto_iidExpMaxVar_div_mul_log_sq :
    Tendsto (fun N : ℕ ↦ iidExpMaxVar N / ((N : ℝ) * (Real.log (N : ℝ)) ^ 2)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ 2) atTop atTop := by
    have hl : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    simpa [sq] using hl.atTop_mul_atTop₀ hl
  have hupper : Tendsto (fun N : ℕ ↦ 2 / (Real.log (N : ℝ)) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  refine squeeze_zero' (Eventually.of_forall fun N ↦
      div_nonneg (iidExpMaxVar_nonneg N) (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _))) ?_ hupper
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  calc iidExpMaxVar N / ((N : ℝ) * (Real.log (N : ℝ)) ^ 2)
      ≤ (2 * (N : ℝ)) / ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
        div_le_div_of_nonneg_right (iidExpMaxVar_le N) (mul_nonneg hNpos.le (sq_nonneg _))
    _ = 2 / (Real.log (N : ℝ)) ^ 2 := by
        field_simp [hNpos.ne', hlog_pos.ne']

/-- Pareto power sum `K_n(α) = ∑_{j=1}^n j^{1/α}` governing convex-bound complete-LPP scaling
under Pareto weights of tail index `α`. -/
noncomputable def paretoPowerSum (α : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (1 / α)

/-- Definitional expansion of `paretoPowerSum`. -/
theorem paretoPowerSum_def (α : ℝ) (n : ℕ) :
    paretoPowerSum α n = ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (1 / α) := by
  rfl

/-- At `n = 0`, `paretoPowerSum α 0 = 0`. -/
@[simp, grind =]
theorem paretoPowerSum_zero (α : ℝ) : paretoPowerSum α 0 = 0 := by
  simp [paretoPowerSum_def]

/-- Recurrence for `paretoPowerSum` at `n + 1`. -/
theorem paretoPowerSum_succ (α : ℝ) (n : ℕ) :
    paretoPowerSum α (n + 1) = paretoPowerSum α n + ((n + 1 : ℕ) : ℝ) ^ (1 / α) := by
  rw [paretoPowerSum_def, paretoPowerSum_def, Finset.sum_Icc_succ_top (Nat.succ_pos n)]

/-- Nonnegativity of `paretoPowerSum α n`. -/
theorem paretoPowerSum_nonneg (α : ℝ) (n : ℕ) : 0 ≤ paretoPowerSum α n :=
  Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg j) _

/-- Strict positivity of `paretoPowerSum α n` for `1 ≤ n`. -/
theorem paretoPowerSum_pos {α : ℝ} {n : ℕ} (hn : 1 ≤ n) : 0 < paretoPowerSum α n := by
  rw [paretoPowerSum_def]
  refine Finset.sum_pos (fun j hj ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1) _

private theorem paretoPowerSum_eq_sum_range (α : ℝ) (n : ℕ) :
    paretoPowerSum α n = ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ (1 / α) := by
  rw [paretoPowerSum_def, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; push_cast; ring

/-- Integral lower bound on `paretoPowerSum`:
`M ^ (1 + 1 / α) / (1 + 1 / α) ≤ paretoPowerSum α M` for `0 < α`. -/
theorem rpow_div_le_paretoPowerSum {α : ℝ} (hα : 0 < α) (M : ℕ) :
    (M : ℝ) ^ (1 + 1 / α) / (1 + 1 / α) ≤ paretoPowerSum α M := by
  have hp : 0 < 1 / α := one_div_pos.mpr hα
  have hmono : MonotoneOn (fun x : ℝ ↦ x ^ (1 / α)) (Icc 0 (0 + (M : ℝ))) :=
    fun x hx y hy hxy ↦ Real.rpow_le_rpow hx.1 hxy hp.le
  have hint := hmono.integral_le_sum
  simp only [zero_add] at hint
  rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
    add_comm (1 / α) 1] at hint
  rwa [paretoPowerSum_eq_sum_range]

/-- Integral upper bound on `paretoPowerSum`:
`paretoPowerSum α M ≤ (M + 1) ^ (1 + 1 / α) / (1 + 1 / α)` for `0 < α`. -/
theorem paretoPowerSum_le_rpow_div {α : ℝ} (hα : 0 < α) (M : ℕ) :
    paretoPowerSum α M ≤ ((M + 1 : ℕ) : ℝ) ^ (1 + 1 / α) / (1 + 1 / α) := by
  have hp : 0 < 1 / α := one_div_pos.mpr hα
  have hmono : MonotoneOn (fun x : ℝ ↦ x ^ (1 / α)) (Icc 0 (0 + ((M + 1 : ℕ) : ℝ))) :=
    fun x hx y hy hxy ↦ Real.rpow_le_rpow hx.1 hxy hp.le
  have hint := hmono.sum_le_integral
  simp only [zero_add] at hint
  rw [Finset.sum_range_succ', Nat.cast_zero, Real.zero_rpow hp.ne', add_zero,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
    add_comm (1 / α) 1] at hint
  rwa [paretoPowerSum_eq_sum_range]

/-- Asymptotic growth of the Pareto power sum: for `0 < α`,
`paretoPowerSum α M / M ^ (1 + 1 / α) → 1 / (1 + 1 / α)` as `M → ∞`. -/
theorem tendsto_paretoPowerSum_div_rpow {α : ℝ} (hα : 0 < α) :
    Tendsto (fun M : ℕ ↦ paretoPowerSum α M / (M : ℝ) ^ (1 + 1 / α))
      atTop (𝓝 (1 / (1 + 1 / α))) := by
  have hp : 0 < 1 / α := one_div_pos.mpr hα
  have h1p : 0 < 1 + 1 / α := by linarith
  have hupper : Tendsto (fun M : ℕ ↦ (1 + 1 / (M : ℝ)) ^ (1 + 1 / α) / (1 + 1 / α))
      atTop (𝓝 (1 / (1 + 1 / α))) := by
    have hbase : Tendsto (fun M : ℕ ↦ (1 : ℝ) + 1 / (M : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    have hpow : Tendsto (fun M : ℕ ↦ (1 + 1 / (M : ℝ)) ^ (1 + 1 / α)) atTop (𝓝 1) := by
      have h := (Real.continuousAt_rpow_const 1 (1 + 1 / α) (Or.inl one_ne_zero)).tendsto.comp
        hbase
      simpa [Function.comp_def] using h
    exact hpow.div_const (1 + 1 / α)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hMp : 0 < (M : ℝ) ^ (1 + 1 / α) := Real.rpow_pos_of_pos hMpos _
    have hlo := rpow_div_le_paretoPowerSum hα M
    rw [le_div_iff₀ hMp]
    calc (1 / (1 + 1 / α)) * (M : ℝ) ^ (1 + 1 / α)
        = (M : ℝ) ^ (1 + 1 / α) / (1 + 1 / α) := by ring
      _ ≤ paretoPowerSum α M := hlo
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hMp : 0 < (M : ℝ) ^ (1 + 1 / α) := Real.rpow_pos_of_pos hMpos _
    have hhi := paretoPowerSum_le_rpow_div hα M
    have hratio : ((M + 1 : ℕ) : ℝ) ^ (1 + 1 / α) / (M : ℝ) ^ (1 + 1 / α) =
        (1 + 1 / (M : ℝ)) ^ (1 + 1 / α) := by
      rw [← Real.div_rpow (Nat.cast_nonneg _) hMpos.le]
      congr 1; push_cast; field_simp [hMpos.ne']
    calc paretoPowerSum α M / (M : ℝ) ^ (1 + 1 / α)
        ≤ (((M + 1 : ℕ) : ℝ) ^ (1 + 1 / α) / (1 + 1 / α)) / (M : ℝ) ^ (1 + 1 / α) :=
          div_le_div_of_nonneg_right hhi hMp.le
      _ = (((M + 1 : ℕ) : ℝ) ^ (1 + 1 / α) / (M : ℝ) ^ (1 + 1 / α)) / (1 + 1 / α) :=
          div_right_comm _ _ _
      _ = (1 + 1 / (M : ℝ)) ^ (1 + 1 / α) / (1 + 1 / α) := by rw [hratio]

/-- Asymptotic central point-to-point vs. point-to-line Pareto LPP ratio: for `0 < α`,
`(2 * paretoPowerSum α M) / paretoPowerSum α (2 * M) → 2 ^ (-1 / α)` as `M → ∞`. -/
theorem tendsto_centralParetoRatio {α : ℝ} (hα : 0 < α) :
    Tendsto (fun M : ℕ ↦ (2 * paretoPowerSum α M) / paretoPowerSum α (2 * M))
      atTop (𝓝 ((2 : ℝ) ^ (-1 / α))) := by
  have h1p : 0 < 1 + 1 / α := by linarith [one_div_pos.mpr hα]
  have hL : 0 < 1 / (1 + 1 / α) := one_div_pos.mpr h1p
  have hnum := tendsto_paretoPowerSum_div_rpow hα
  have h2M : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hden := hnum.comp h2M
  have hquot : Tendsto (fun M : ℕ ↦
      (2 : ℝ) ^ (-1 / α) *
        ((paretoPowerSum α M / (M : ℝ) ^ (1 + 1 / α)) /
          (paretoPowerSum α (2 * M) / ((2 * M : ℕ) : ℝ) ^ (1 + 1 / α))))
      atTop (𝓝 ((2 : ℝ) ^ (-1 / α))) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ) ^ (-1 / α))).mul (hnum.div hden hL.ne')
    rw [div_self hL.ne', mul_one] at h
    exact h
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMp : (M : ℝ) ^ (1 + 1 / α) ≠ 0 := (Real.rpow_pos_of_pos hMpos _).ne'
  have h2pow : ((2 * M : ℕ) : ℝ) ^ (1 + 1 / α) =
      (2 : ℝ) ^ (1 + 1 / α) * (M : ℝ) ^ (1 + 1 / α) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hMpos.le]
  have h2cancel : (2 : ℝ) ^ (-1 / α) * (2 : ℝ) ^ (1 + 1 / α) = 2 := by
    rw [← Real.rpow_add two_pos, show -1 / α + (1 + 1 / α) = 1 by ring, Real.rpow_one]
  rw [h2pow, div_div_div_eq, mul_div_assoc']
  calc (2 : ℝ) ^ (-1 / α) *
        (paretoPowerSum α M * ((2 : ℝ) ^ (1 + 1 / α) * (M : ℝ) ^ (1 + 1 / α))) /
        ((M : ℝ) ^ (1 + 1 / α) * paretoPowerSum α (2 * M))
      = ((2 : ℝ) ^ (-1 / α) * (2 : ℝ) ^ (1 + 1 / α) * paretoPowerSum α M *
          (M : ℝ) ^ (1 + 1 / α)) /
        (paretoPowerSum α (2 * M) * (M : ℝ) ^ (1 + 1 / α)) := by ring
    _ = (2 * paretoPowerSum α M) / paretoPowerSum α (2 * M) := by
        rw [mul_div_mul_right _ _ hMp, h2cancel]

end ExtremeOrderSums

end ProbabilityTheory
