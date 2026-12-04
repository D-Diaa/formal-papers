module

public import PaperLib.InformationTheory.Renyi.Salicru
public import PaperLib.InformationTheory.Renyi.Monotonicity
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Skewed Bhattacharyya Coefficients and Divergences

Measure-theoretic and finite-alphabet (`PMF`) skewed Bhattacharyya coefficients
$C_\beta(\mu \Vert \nu)$ and skewed Bhattacharyya divergences
$\mathcal{B}_\beta(\mu \Vert \nu) = -\log C_\beta(\mu \Vert \nu)$ of skew order
$\beta \in (0, 1)$, together with their order-reflection symmetry
$\mathcal{B}_{1 - \beta}(\mu \Vert \nu) = \mathcal{B}_\beta(\nu \Vert \mu)$, identification
with the classical symmetric Bhattacharyya distance at $\beta = 1/2$, scaling relation
$\mathcal{B}_\beta(\mu \Vert \nu) = (1 - \beta)\, D_\beta(\mu \Vert \nu)$ with Rényi
divergence, and upper bound
$\mathcal{B}_\beta(\mu \Vert \nu) \le (1 - \beta)\, D_{\mathrm{KL}}(\mu \Vert \nu)$
in terms of Kullback–Leibler divergence.

## Main declarations

* `InformationTheory.skewedBhattacharyyaCoeff`, `InformationTheory.skewedBhattacharyyaDiv`:
  measure-level skewed Bhattacharyya coefficient and divergence in `ℝ≥0∞`.
* `InformationTheory.skewedBhattacharyyaDiv_half`: agreement with `bhattacharyyaDist` at
  $\beta = 1/2$.
* `InformationTheory.skewedBhattacharyyaDiv_one_sub`: skew reflection
  $\mathcal{B}_{1-\beta}(\mu \Vert \nu) = \mathcal{B}_\beta(\nu \Vert \mu)$ for $\sigma$-finite
  measures and $\beta \in (0, 1)$.
* `InformationTheory.skewedBhattacharyyaDiv_eq_mul_renyiDiv`: exact identity
  $\mathcal{B}_\beta(\mu \Vert \nu) = (1 - \beta)\, D_\beta(\mu \Vert \nu)$ for probability
  measures and $\beta \in (0, 1)$.
* `InformationTheory.skewedBhattacharyyaDiv_le_mul_klDiv`: upper bound
  $\mathcal{B}_\beta(\mu \Vert \nu) \le (1 - \beta)\, D_{\mathrm{KL}}(\mu \Vert \nu)$ for
  probability measures and $\beta \in (0, 1)$.
* `InformationTheory.pmfSkewedBhattacharyyaCoeff`, `InformationTheory.pmfSkewedBhattacharyyaDiv`,
  `InformationTheory.ofReal_pmfSkewedBhattacharyyaCoeff`,
  `InformationTheory.ofReal_pmfSkewedBhattacharyyaDiv`, and
  `InformationTheory.pmfSkewedBhattacharyyaDiv_le_mul_toReal_klDiv`: finite-alphabet `PMF`
  counterparts and measure-level bridges.
* `InformationTheory.exists_bool_skewedBhattacharyyaDiv_strict_lt_mul_klDiv`: concrete non-vacuity
  and strict inequality witness on `Bool`.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Measure-level skewed Bhattacharyya coefficient and divergence -/

section MeasureLevel

variable {X : Type*} [MeasurableSpace X]

/-- The **skewed Bhattacharyya coefficient** $C_\beta(\mu \Vert \nu) \in [0, \infty]$ of skew
order $\beta \in \mathbb{R}$, given by the Hellinger integral
$H_\beta(\mu \Vert \nu) = \int (\mathrm{d}\mu / \mathrm{d}\nu)^\beta\,\mathrm{d}\nu$. -/
noncomputable def skewedBhattacharyyaCoeff (β : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  hellingerIntegral β μ ν

theorem skewedBhattacharyyaCoeff_def (β : ℝ) (μ ν : Measure X) :
    skewedBhattacharyyaCoeff β μ ν = hellingerIntegral β μ ν := rfl

theorem skewedBhattacharyyaCoeff_half (μ ν : Measure X) :
    skewedBhattacharyyaCoeff (1 / 2) μ ν = ehellingerAffinity μ ν := by
  rw [skewedBhattacharyyaCoeff_def, ehellingerAffinity_def]

theorem skewedBhattacharyyaCoeff_one_sub {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    skewedBhattacharyyaCoeff (1 - β) μ ν = skewedBhattacharyyaCoeff β ν μ :=
  hellingerIntegral_one_sub hβ₀ hβ₁

theorem skewedBhattacharyyaCoeff_self (μ : Measure X) [SigmaFinite μ] {β : ℝ} (hβ : 0 ≤ β) :
    skewedBhattacharyyaCoeff β μ μ = μ Set.univ :=
  hellingerIntegral_self μ hβ

theorem skewedBhattacharyyaCoeff_le_one {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {β : ℝ} (hβ : β ≤ 1) :
    skewedBhattacharyyaCoeff β μ ν ≤ 1 :=
  hellingerIntegral_le_one hβ

/-- The **skewed Bhattacharyya divergence**
$\mathcal{B}_\beta(\mu \Vert \nu) = -\log C_\beta(\mu \Vert \nu) \in [0, \infty]$ of skew order
$\beta \in \mathbb{R}$, taking the value $+\infty$ when $C_\beta(\mu \Vert \nu) = 0$. -/
noncomputable def skewedBhattacharyyaDiv (β : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  if skewedBhattacharyyaCoeff β μ ν = 0 then ∞
  else ENNReal.ofReal (-Real.log (skewedBhattacharyyaCoeff β μ ν).toReal)

theorem skewedBhattacharyyaDiv_def (β : ℝ) (μ ν : Measure X) :
    skewedBhattacharyyaDiv β μ ν =
      if skewedBhattacharyyaCoeff β μ ν = 0 then ∞
      else ENNReal.ofReal (-Real.log (skewedBhattacharyyaCoeff β μ ν).toReal) := rfl

theorem skewedBhattacharyyaDiv_of_coeff_eq_zero {β : ℝ} {μ ν : Measure X}
    (h : skewedBhattacharyyaCoeff β μ ν = 0) :
    skewedBhattacharyyaDiv β μ ν = ∞ := by
  rw [skewedBhattacharyyaDiv_def, ite_eq_left h]

theorem skewedBhattacharyyaDiv_of_coeff_ne_zero {β : ℝ} {μ ν : Measure X}
    (h : skewedBhattacharyyaCoeff β μ ν ≠ 0) :
    skewedBhattacharyyaDiv β μ ν =
      ENNReal.ofReal (-Real.log (skewedBhattacharyyaCoeff β μ ν).toReal) := by
  rw [skewedBhattacharyyaDiv_def, ite_eq_right h]

theorem skewedBhattacharyyaDiv_half (μ ν : Measure X) :
    skewedBhattacharyyaDiv (1 / 2) μ ν = bhattacharyyaDist μ ν := by
  rw [skewedBhattacharyyaDiv_def, skewedBhattacharyyaCoeff_half, bhattacharyyaDist_def]

theorem skewedBhattacharyyaDiv_one_sub {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    skewedBhattacharyyaDiv (1 - β) μ ν = skewedBhattacharyyaDiv β ν μ := by
  simp only [skewedBhattacharyyaDiv_def, skewedBhattacharyyaCoeff_one_sub hβ₀ hβ₁]

theorem skewedBhattacharyyaDiv_self (μ : Measure X) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 0 ≤ β) :
    skewedBhattacharyyaDiv β μ μ = 0 := by
  rw [skewedBhattacharyyaDiv_of_coeff_ne_zero, skewedBhattacharyyaCoeff_self μ hβ, measure_univ]
  · simp
  · rw [skewedBhattacharyyaCoeff_self μ hβ, measure_univ]
    exact one_ne_zero

@[simp]
theorem skewedBhattacharyyaDiv_zero_self (μ : Measure X) [IsProbabilityMeasure μ] :
    skewedBhattacharyyaDiv 0 μ μ = 0 :=
  skewedBhattacharyyaDiv_self μ le_rfl

private lemma skewedBhattacharyyaDiv_eq_neg_log (β : ℝ) (μ ν : Measure X) :
    skewedBhattacharyyaDiv β μ ν = (-ENNReal.log (skewedBhattacharyyaCoeff β μ ν)).toENNReal := by
  by_cases h0 : skewedBhattacharyyaCoeff β μ ν = 0
  · rw [skewedBhattacharyyaDiv_of_coeff_eq_zero h0, h0, ENNReal.log_zero]
    simp
  · rw [skewedBhattacharyyaDiv_of_coeff_ne_zero h0]
    by_cases htop : skewedBhattacharyyaCoeff β μ ν = ∞
    · rw [htop, ENNReal.toReal_top, Real.log_zero, neg_zero, ENNReal.ofReal_zero, ENNReal.log_top]
      simp
    · conv_rhs => rw [← ENNReal.ofReal_toReal htop]
      rw [ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos h0 htop),
        ← EReal.coe_neg, EReal.real_coe_toENNReal]

/-- Exact scaling relation $\mathcal{B}_\beta(\mu \Vert \nu) = (1 - \beta)\, D_\beta(\mu \Vert \nu)$
between skewed Bhattacharyya divergence and Rényi divergence for probability measures and
$\beta \in (0, 1)$. -/
theorem skewedBhattacharyyaDiv_eq_mul_renyiDiv {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    skewedBhattacharyyaDiv β μ ν =
      ENNReal.ofReal (1 - β) * renyiDiv (ENNReal.ofReal β) μ ν := by
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  have hβ1_ne : β - 1 ≠ 0 := sub_ne_zero.2 hβ₁.ne
  have hcoeff_le : hellingerIntegral β μ ν ≤ 1 := hellingerIntegral_le_one hβ₁.le
  have hcoeff_ne_top : hellingerIntegral β μ ν ≠ ∞ :=
    (hcoeff_le.trans_lt ENNReal.one_lt_top).ne
  rcases eq_or_ne (hellingerIntegral β μ ν) 0 with h0 | h0
  · rw [skewedBhattacharyyaDiv_of_coeff_eq_zero h0, renyiDiv_ofReal hβ₀ hβ₁.ne, h0]
    have hlog : ENNReal.log (0 : ℝ≥0∞) = (⊥ : EReal) := by simp
    rw [hlog]
    have hmul : (((β - 1)⁻¹ : ℝ) : EReal) * (⊥ : EReal) = (⊤ : EReal) := by
      rw [EReal.coe_mul_bot_of_neg (inv_lt_zero.2 (sub_neg.2 hβ₁))]
    rw [hmul, EReal.toENNReal_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 h1β).ne']
  · have hH_pos : 0 < (hellingerIntegral β μ ν).toReal := ENNReal.toReal_pos h0 hcoeff_ne_top
    have hH_le_one : (hellingerIntegral β μ ν).toReal ≤ 1 := by
      simpa using (ENNReal.toReal_le_toReal hcoeff_ne_top ENNReal.one_ne_top).2 hcoeff_le
    have hlog_nonpos : Real.log (hellingerIntegral β μ ν).toReal ≤ 0 :=
      Real.log_nonpos hH_pos.le hH_le_one
    rw [skewedBhattacharyyaDiv_of_coeff_ne_zero h0, skewedBhattacharyyaCoeff_def,
      renyiDiv_ofReal hβ₀ hβ₁.ne]
    conv_rhs =>
      rw [← ENNReal.ofReal_toReal hcoeff_ne_top, ENNReal.log_ofReal_of_pos hH_pos]
    have hcast :
        (((β - 1)⁻¹ : ℝ) : EReal) * ((Real.log (hellingerIntegral β μ ν).toReal : ℝ) : EReal) =
          (((β - 1)⁻¹ * Real.log (hellingerIntegral β μ ν).toReal : ℝ) : EReal) :=
      (EReal.coe_mul _ _).symm
    rw [hcast, EReal.real_coe_toENNReal, ← ENNReal.ofReal_mul h1β.le]
    congr 1
    have hsub_eq : 1 - β = -(β - 1) := by ring
    rw [hsub_eq]
    field_simp [hβ1_ne]

/-- Positive definiteness of skewed Bhattacharyya divergence on probability measures for
$\beta \in (0, 1)$: $\mathcal{B}_\beta(\mu \Vert \nu) = 0 \iff \mu = \nu$. -/
theorem skewedBhattacharyyaDiv_eq_zero_iff {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    skewedBhattacharyyaDiv β μ ν = 0 ↔ μ = ν := by
  have h1β : ENNReal.ofReal (1 - β) ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 hβ₁)).ne'
  have hβ_ne : (ENNReal.ofReal β : ℝ≥0∞) ≠ 0 := (ENNReal.ofReal_pos.2 hβ₀).ne'
  rw [skewedBhattacharyyaDiv_eq_mul_renyiDiv hβ₀ hβ₁, mul_eq_zero,
    renyiDiv_eq_zero_iff hβ_ne]
  simp [h1β]

/-- Singularity characterization of skewed Bhattacharyya divergence on probability measures for
$\beta \in (0, 1)$: $\mathcal{B}_\beta(\mu \Vert \nu) = \infty \iff \mu \perp \nu$. -/
theorem skewedBhattacharyyaDiv_eq_top_iff_mutuallySingular {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    skewedBhattacharyyaDiv β μ ν = ∞ ↔ μ ⟂ₘ ν := by
  have h1β_ne0 : ENNReal.ofReal (1 - β) ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 hβ₁)).ne'
  have h1β_netop : ENNReal.ofReal (1 - β) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [skewedBhattacharyyaDiv_eq_mul_renyiDiv hβ₀ hβ₁, ENNReal.mul_eq_top,
    renyiDiv_eq_top_iff_mutuallySingular (ENNReal.ofReal_lt_one.2 hβ₁)]
  simp [h1β_ne0, h1β_netop]

/-- **Skewed Bhattacharyya–KL upper bound**: for probability measures $\mu, \nu$ and
$\beta \in (0, 1)$,
$\mathcal{B}_\beta(\mu \Vert \nu) \le (1 - \beta)\, D_{\mathrm{KL}}(\mu \Vert \nu)$. -/
theorem skewedBhattacharyyaDiv_le_mul_klDiv {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    skewedBhattacharyyaDiv β μ ν ≤ ENNReal.ofReal (1 - β) * klDiv μ ν := by
  rw [skewedBhattacharyyaDiv_eq_mul_renyiDiv hβ₀ hβ₁, ← renyiDiv_one (μ := μ) (ν := ν)]
  exact mul_le_mul_right (renyiDiv_mono (ENNReal.ofReal_le_one.2 hβ₁.le)) _

end MeasureLevel

/-! ### Finite-alphabet `PMF` skewed Bhattacharyya coefficient and divergence -/

section FinitePMF

variable {X : Type*} [Fintype X]

/-- The real-valued **skewed Bhattacharyya coefficient**
$C_\beta(p \Vert q) = \sum_{x \in X} p(x)^\beta q(x)^{1 - \beta}$ for probability mass functions
$p, q \in \mathrm{PMF}(X)$ and $\beta \in \mathbb{R}$. -/
noncomputable def pmfSkewedBhattacharyyaCoeff (β : ℝ) (p q : PMF X) : ℝ :=
  ∑ x : X, (p x).toReal ^ β * (q x).toReal ^ (1 - β)

theorem pmfSkewedBhattacharyyaCoeff_def (β : ℝ) (p q : PMF X) :
    pmfSkewedBhattacharyyaCoeff β p q =
      ∑ x : X, (p x).toReal ^ β * (q x).toReal ^ (1 - β) := rfl

theorem pmfSkewedBhattacharyyaCoeff_nonneg (β : ℝ) (p q : PMF X) :
    0 ≤ pmfSkewedBhattacharyyaCoeff β p q := by
  rw [pmfSkewedBhattacharyyaCoeff_def]
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)

theorem pmfSkewedBhattacharyyaCoeff_one_sub (β : ℝ) (p q : PMF X) :
    pmfSkewedBhattacharyyaCoeff (1 - β) p q = pmfSkewedBhattacharyyaCoeff β q p := by
  simp only [pmfSkewedBhattacharyyaCoeff_def, sub_sub_cancel]
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

theorem pmfSkewedBhattacharyyaCoeff_self {β : ℝ} (hβ₀ : β ≠ 0) (p : PMF X) :
    pmfSkewedBhattacharyyaCoeff β p p = 1 := by
  rw [pmfSkewedBhattacharyyaCoeff_def]
  have hterm : ∀ x : X, (p x).toReal ^ β * (p x).toReal ^ (1 - β) = (p x).toReal := by
    intro x
    rcases eq_or_ne (p x).toReal 0 with hx | hx
    · simp [hx, Real.zero_rpow hβ₀]
    · rw [← Real.rpow_add (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx))]
      ring_nf
      exact Real.rpow_one _
  simp_rw [hterm]
  have hsum_enn : ∑ x : X, p x = 1 := by
    simpa [tsum_fintype] using p.tsum_coe
  have hsum_real := congrArg ENNReal.toReal hsum_enn
  rwa [ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), ENNReal.toReal_one] at hsum_real

@[simp]
theorem pmfSkewedBhattacharyyaCoeff_one_self (p : PMF X) :
    pmfSkewedBhattacharyyaCoeff 1 p p = 1 :=
  pmfSkewedBhattacharyyaCoeff_self one_ne_zero p

theorem pmfSkewedBhattacharyyaCoeff_pos_of_pos {β : ℝ} (p q : PMF X)
    (hq : ∀ x, 0 < q x) :
    0 < pmfSkewedBhattacharyyaCoeff β p q := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  rw [pmfSkewedBhattacharyyaCoeff_def]
  refine Finset.sum_pos' (fun x _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)) ⟨x₀, Finset.mem_univ x₀, ?_⟩
  have hp₀ : 0 < (p x₀).toReal :=
    ENNReal.toReal_pos ((p.mem_support_iff x₀).1 hx₀) (p.apply_ne_top x₀)
  have hq₀ : 0 < (q x₀).toReal := ENNReal.toReal_pos (hq x₀).ne' (q.apply_ne_top x₀)
  exact mul_pos (Real.rpow_pos_of_pos hp₀ _) (Real.rpow_pos_of_pos hq₀ _)

/-- Bridge from `pmfSkewedBhattacharyyaCoeff` to measure-level `skewedBhattacharyyaCoeff`. -/
theorem ofReal_pmfSkewedBhattacharyyaCoeff [MeasurableSpace X] [MeasurableSingletonClass X]
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (p q : PMF X) :
    ENNReal.ofReal (pmfSkewedBhattacharyyaCoeff β p q) =
      skewedBhattacharyyaCoeff β p.toMeasure q.toMeasure := by
  rw [skewedBhattacharyyaCoeff_def, hellingerIntegral_fintype p.toMeasure hβ₀ hβ₁,
    pmfSkewedBhattacharyyaCoeff_def,
    ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ mul_nonneg
      (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [p.toMeasure_apply_singleton x (measurableSet_singleton x),
    q.toMeasure_apply_singleton x (measurableSet_singleton x),
    ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hβ₀.le,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hβ₁.le),
    ENNReal.ofReal_toReal (p.apply_ne_top x), ENNReal.ofReal_toReal (q.apply_ne_top x)]

theorem pmfSkewedBhattacharyyaCoeff_le_one {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (p q : PMF X) :
    pmfSkewedBhattacharyyaCoeff β p q ≤ 1 := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have h := ofReal_pmfSkewedBhattacharyyaCoeff hβ₀ hβ₁ p q
  have hle : ENNReal.ofReal (pmfSkewedBhattacharyyaCoeff β p q) ≤ ENNReal.ofReal 1 := by
    rw [h, ENNReal.ofReal_one]
    exact skewedBhattacharyyaCoeff_le_one hβ₁.le
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hle

/-- The real-valued **skewed Bhattacharyya divergence**
$\mathcal{B}_\beta(p \Vert q) = -\log C_\beta(p \Vert q)$ for probability mass functions
$p, q \in \mathrm{PMF}(X)$ and $\beta \in \mathbb{R}$. -/
noncomputable def pmfSkewedBhattacharyyaDiv (β : ℝ) (p q : PMF X) : ℝ :=
  -Real.log (pmfSkewedBhattacharyyaCoeff β p q)

theorem pmfSkewedBhattacharyyaDiv_def (β : ℝ) (p q : PMF X) :
    pmfSkewedBhattacharyyaDiv β p q = -Real.log (pmfSkewedBhattacharyyaCoeff β p q) := rfl

theorem pmfSkewedBhattacharyyaDiv_one_sub (β : ℝ) (p q : PMF X) :
    pmfSkewedBhattacharyyaDiv (1 - β) p q = pmfSkewedBhattacharyyaDiv β q p := by
  simp only [pmfSkewedBhattacharyyaDiv_def, pmfSkewedBhattacharyyaCoeff_one_sub]

theorem pmfSkewedBhattacharyyaDiv_self {β : ℝ} (hβ₀ : β ≠ 0) (p : PMF X) :
    pmfSkewedBhattacharyyaDiv β p p = 0 := by
  simp [pmfSkewedBhattacharyyaDiv_def, pmfSkewedBhattacharyyaCoeff_self hβ₀]

@[simp]
theorem pmfSkewedBhattacharyyaDiv_one_self (p : PMF X) :
    pmfSkewedBhattacharyyaDiv 1 p p = 0 :=
  pmfSkewedBhattacharyyaDiv_self one_ne_zero p

theorem pmfSkewedBhattacharyyaDiv_nonneg {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) {p q : PMF X}
    (hpos : 0 < pmfSkewedBhattacharyyaCoeff β p q) :
    0 ≤ pmfSkewedBhattacharyyaDiv β p q := by
  rw [pmfSkewedBhattacharyyaDiv_def, neg_nonneg]
  exact Real.log_nonpos hpos.le (pmfSkewedBhattacharyyaCoeff_le_one hβ₀ hβ₁ p q)

/-- Bridge from `pmfSkewedBhattacharyyaDiv` to measure-level `skewedBhattacharyyaDiv`. -/
theorem ofReal_pmfSkewedBhattacharyyaDiv [MeasurableSpace X] [MeasurableSingletonClass X]
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) {p q : PMF X}
    (hpos : 0 < pmfSkewedBhattacharyyaCoeff β p q) :
    ENNReal.ofReal (pmfSkewedBhattacharyyaDiv β p q) =
      skewedBhattacharyyaDiv β p.toMeasure q.toMeasure := by
  have hcoeff := ofReal_pmfSkewedBhattacharyyaCoeff hβ₀ hβ₁ p q
  have hne0 : skewedBhattacharyyaCoeff β p.toMeasure q.toMeasure ≠ 0 := by
    rw [← hcoeff]
    exact (ENNReal.ofReal_pos.2 hpos).ne'
  rw [skewedBhattacharyyaDiv_of_coeff_ne_zero hne0, pmfSkewedBhattacharyyaDiv_def, ← hcoeff,
    ENNReal.toReal_ofReal hpos.le]

/-- **PMF skewed Bhattacharyya–KL inequality**: for `p, q : PMF X` with full support on `q` and
$\beta \in (0, 1)$,
$\mathcal{B}_\beta(p \Vert q) \le (1 - \beta)\, D_{\mathrm{KL}}(p \Vert q)$. -/
theorem pmfSkewedBhattacharyyaDiv_le_mul_toReal_klDiv
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) {p q : PMF X} (hq : ∀ x, 0 < q x) :
    pmfSkewedBhattacharyyaDiv β p q ≤
      (1 - β) * (klDiv p.toMeasure q.toMeasure).toReal := by
  have hpos := pmfSkewedBhattacharyyaCoeff_pos_of_pos (β := β) p q hq
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  have hkl_ne_top : klDiv p.toMeasure q.toMeasure ≠ ∞ := by
    refine klDiv_ne_top (Measure.AbsolutelyContinuous.mk fun s _ hqs ↦ ?_) Integrable.of_finite
    have hq_empty : s = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hxs
      have hle : q.toMeasure {x} ≤ q.toMeasure s := measure_mono (Set.singleton_subset_iff.2 hxs)
      rw [hqs, nonpos_iff_eq_zero,
        q.toMeasure_apply_singleton x (measurableSet_singleton x)] at hle
      exact (hq x).ne' hle
    simp [hq_empty]
  have hmeas := skewedBhattacharyyaDiv_le_mul_klDiv (μ := p.toMeasure) (ν := q.toMeasure) hβ₀ hβ₁
  rw [← ofReal_pmfSkewedBhattacharyyaDiv hβ₀ hβ₁ hpos] at hmeas
  have htoReal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl_ne_top)).2 hmeas
  rw [ENNReal.toReal_ofReal (pmfSkewedBhattacharyyaDiv_nonneg hβ₀ hβ₁ hpos),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal h1β.le] at htoReal
  exact htoReal

end FinitePMF

/-! ### Non-vacuity and strict inequality witness -/

section Witness

private noncomputable def boolBiasPMF (a : ℝ≥0) (ha : a ≤ 1) : PMF Bool :=
  ⟨fun b : Bool ↦ if b then (a : ℝ≥0∞) else ((1 - a : ℝ≥0) : ℝ≥0∞), by
    convert hasSum_fintype _
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le ha, ENNReal.coe_one]⟩

private lemma boolBiasPMF_apply_true (a : ℝ≥0) (ha : a ≤ 1) :
    boolBiasPMF a ha true = (a : ℝ≥0∞) := rfl

private lemma boolBiasPMF_apply_false (a : ℝ≥0) (ha : a ≤ 1) :
    boolBiasPMF a ha false = ((1 - a : ℝ≥0) : ℝ≥0∞) := rfl

/-- Concrete witness on `Bool` showing that for distinct non-degenerate probability mass functions
and $\beta = 1/2$, both $\mathcal{B}_\beta(p \Vert q)$ and $(1 - \beta)\,D_{\mathrm{KL}}(p \Vert q)$
are strictly positive and finite, with strict inequality
$\mathcal{B}_\beta(p \Vert q) < (1 - \beta)\, D_{\mathrm{KL}}(p \Vert q)$. -/
theorem exists_bool_skewedBhattacharyyaDiv_strict_lt_mul_klDiv :
    ∃ (p q : PMF Bool),
      0 < pmfSkewedBhattacharyyaDiv (1 / 2) p q ∧
      pmfSkewedBhattacharyyaDiv (1 / 2) p q <
        (1 - (1 / 2 : ℝ)) * (klDiv p.toMeasure q.toMeasure).toReal := by
  have h14 : (1 / 4 : ℝ≥0) ≤ 1 := by exact_mod_cast (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have h34 : (3 / 4 : ℝ≥0) ≤ 1 := by exact_mod_cast (by norm_num : (3 / 4 : ℝ) ≤ 1)
  let p : PMF Bool := boolBiasPMF (1 / 4) h14
  let q : PMF Bool := boolBiasPMF (3 / 4) h34
  have hp_true : (p true).toReal = 1 / 4 := by
    rw [boolBiasPMF_apply_true]; norm_num
  have hp_false : (p false).toReal = 3 / 4 := by
    rw [boolBiasPMF_apply_false, ENNReal.coe_toReal, NNReal.coe_sub h14]; norm_num
  have hq_true : (q true).toReal = 3 / 4 := by
    rw [boolBiasPMF_apply_true]; norm_num
  have hq_false : (q false).toReal = 1 / 4 := by
    rw [boolBiasPMF_apply_false, ENNReal.coe_toReal, NNReal.coe_sub h34]; norm_num
  have hcoeff : pmfSkewedBhattacharyyaCoeff (1 / 2) p q = Real.sqrt 3 / 2 := by
    rw [pmfSkewedBhattacharyyaCoeff_def, Fintype.sum_bool, hp_true, hp_false, hq_true, hq_false]
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [h12, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]
    have h1 : (1 / 4 : ℝ) * (3 / 4) = 3 / 16 := by norm_num
    have h2 : (3 / 4 : ℝ) * (1 / 4) = 3 / 16 := by norm_num
    rw [h1, h2, Real.sqrt_div (by norm_num)]
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h16]
    ring
  have hdiv : pmfSkewedBhattacharyyaDiv (1 / 2) p q = -Real.log (Real.sqrt 3 / 2) := by
    rw [pmfSkewedBhattacharyyaDiv_def, hcoeff]
  have hkl : (klDiv p.toMeasure q.toMeasure).toReal = (1 / 2 : ℝ) * Real.log 3 := by
    have hac : p.toMeasure ≪ q.toMeasure :=
      Measure.AbsolutelyContinuous.mk fun s _ hqs ↦ by
        have hemp : s = ∅ := by
          ext b
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hbs
          have hle : q.toMeasure {b} ≤ q.toMeasure s :=
            measure_mono (Set.singleton_subset_iff.2 hbs)
          rw [hqs, nonpos_iff_eq_zero,
            q.toMeasure_apply_singleton b (measurableSet_singleton b)] at hle
          cases b
          · rw [boolBiasPMF_apply_false] at hle
            have h0 : (1 - (3 / 4 : ℝ≥0)) = 0 := ENNReal.coe_eq_zero.1 hle
            exact (by norm_num : ¬ ((1 : ℝ≥0) ≤ 3 / 4)) (tsub_eq_zero_iff_le.1 h0)
          · rw [boolBiasPMF_apply_true] at hle
            norm_num at hle
        simp [hemp]
    have hrn (b : Bool) :
        (p.toMeasure.rnDeriv q.toMeasure b).toReal = (p b).toReal / (q b).toReal := by
      have hqb : q.toMeasure {b} ≠ 0 := by
        rw [q.toMeasure_apply_singleton b (measurableSet_singleton b)]
        cases b
        · rw [boolBiasPMF_apply_false]
          intro h0
          have : (1 - (3 / 4 : ℝ≥0)) = 0 := ENNReal.coe_eq_zero.1 h0
          exact (by norm_num : ¬ ((1 : ℝ≥0) ≤ 3 / 4)) (tsub_eq_zero_iff_le.1 this)
        · rw [boolBiasPMF_apply_true]
          norm_num
      rw [Measure.rnDeriv_eq_measure_singleton_div hqb (measure_ne_top _ _),
        p.toMeasure_apply_singleton b (measurableSet_singleton b),
        q.toMeasure_apply_singleton b (measurableSet_singleton b), ENNReal.toReal_div]
    rw [toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ]),
      integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [Measure.real, p.toMeasure_apply_singleton _ (measurableSet_singleton _),
      smul_eq_mul, llr_def, hrn, hp_true, hp_false, hq_true, hq_false]
    have hdiv1 : (1 / 4 : ℝ) / (3 / 4) = 3⁻¹ := by norm_num
    have hdiv2 : (3 / 4 : ℝ) / (1 / 4) = 3 := by norm_num
    rw [hdiv1, hdiv2, Real.log_inv]
    ring
  refine ⟨p, q, ?_, ?_⟩
  · rw [hdiv, neg_pos]
    refine Real.log_neg (by positivity) ?_
    have hsqrt : Real.sqrt 3 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · rw [hdiv, hkl]
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hlog_half : Real.log (Real.sqrt 3 / 2) = (1 / 2 : ℝ) * Real.log 3 - Real.log 2 := by
      rw [Real.log_div hsqrt_pos.ne' (by norm_num), Real.sqrt_eq_rpow,
        Real.log_rpow (by norm_num)]
    have hlog_cmp : 4 * Real.log 2 < 3 * Real.log 3 := by
      have h1 : (4 : ℝ) * Real.log 2 = Real.log (2 ^ (4 : ℕ)) := by
        rw [Real.log_pow]; norm_num
      have h2 : (3 : ℝ) * Real.log 3 = Real.log (3 ^ (3 : ℕ)) := by
        rw [Real.log_pow]; norm_num
      rw [h1, h2]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    linarith

end Witness

end InformationTheory
