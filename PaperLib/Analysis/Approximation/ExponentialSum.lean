/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Band-Accurate Approximate Inverses and Sinc-Quadrature Exponential Sums

Scalar approximate-inverse theory on $[1, \Lambda]$ ($\Lambda \in [1, \infty]$ modeled via
`WithTop ℝ`) for functional-calculus inversion of positive operators with spectrum in
$\{0\} \cup [1, \infty)$.

## Main declarations

* `Analysis.invBandRpow`: inverse band-cutoff power $\Lambda^{-p}$ for `Λ : WithTop ℝ` (with
  `⊤ ↦ 0`), together with monotonicity and exponent-antitonicity lemmas.
* `Analysis.IsBandApproxInv`: band-accurate approximate inverse predicate on $[1, \Lambda]$ with
  relative tolerance `δ`, uniform upper bound `0 ≤ lam * r lam ≤ 1 + δ` on $[1, \infty)$, and
  `r 0 = 0`, together with scalar error and quadratic energy bounds.
* `Analysis.resolventApproxInv`, `Analysis.isBandApproxInv_resolventApproxInv`: single-resolvent
  damped approximate inverse `(1 - exp (-T * lam)) * (s / (1 + s * lam))` achieving infinite band
  `Λ = ⊤` with error `exp (-T) + 1 / (1 + s)`.
* `Analysis.sincStep`, `Analysis.sincLowerIndex`, `Analysis.sincUpperIndex`,
  `Analysis.sincCutoffTime`, `Analysis.sincExpSum`, `Analysis.sincApproxInv`,
  `Analysis.sincTermCount`: explicit sinc-quadrature exponential-sum approximate inverse
  parameters and evaluation.
* `Analysis.summable_sincExpTerm`, `Analysis.abs_sinc_poisson_sub_one_le`,
  `Analysis.sincApproxInv_truncation_upper`, `Analysis.sincApproxInv_truncation_lower`,
  `Analysis.isBandApproxInv_sincApproxInv`, `Analysis.sincTermCount_le`,
  `Analysis.sinc_minTime_gt`, `Analysis.sinc_minTime_le`: complete Poisson summation error analysis,
  two-sided tail truncation bounds, band-accuracy theorem, explicit term count bound, and smallest
  time bounds.
* `Analysis.exists_isBandApproxInv_witness`, `Analysis.not_isBandApproxInv_zero`,
  `Analysis.not_isBandApproxInv_const_one`: nontrivial positive and negative witnesses.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Filter Set
open scoped Topology ComplexConjugate FourierTransform

namespace Analysis

/-! ### 1. Inverse Band Power and Band-Accurate Approximate Inverses -/

section BandApproxInv

/-- Inverse band-cutoff power `Λ ^ (-p)` for `Λ : WithTop ℝ`, taking the value `0` at `Λ = ⊤`. -/
def invBandRpow (Λ : WithTop ℝ) (p : ℝ) : ℝ :=
  match Λ with
  | ⊤ => 0
  | (L : ℝ) => L ^ (-p)

/-- Definitional equation for `Analysis.invBandRpow`. -/
theorem invBandRpow_def (Λ : WithTop ℝ) (p : ℝ) :
    invBandRpow Λ p = match Λ with | ⊤ => 0 | (L : ℝ) => L ^ (-p) := rfl

@[simp, grind =]
theorem invBandRpow_top (p : ℝ) : invBandRpow ⊤ p = 0 := rfl

@[simp, grind =]
theorem invBandRpow_coe (L p : ℝ) : invBandRpow (L : WithTop ℝ) p = L ^ (-p) := rfl

/-- `invBandRpow Λ p` is nonnegative whenever `0 ≤ Λ`. -/
theorem invBandRpow_nonneg {Λ : WithTop ℝ} (hΛ : (0 : WithTop ℝ) ≤ Λ) (p : ℝ) :
    0 ≤ invBandRpow Λ p := by
  cases Λ with
  | top => simp
  | coe L => exact Real.rpow_nonneg (WithTop.coe_le_coe.mp hΛ) _

/-- `invBandRpow Λ p` is antitone in `Λ > 0` for `0 ≤ p`. -/
theorem invBandRpow_le_of_le {Λ₁ Λ₂ : WithTop ℝ} {p : ℝ} (hΛ₁ : (0 : WithTop ℝ) < Λ₁)
    (hΛ : Λ₁ ≤ Λ₂) (hp : 0 ≤ p) : invBandRpow Λ₂ p ≤ invBandRpow Λ₁ p := by
  cases Λ₁ with
  | top => simp [top_unique hΛ]
  | coe L₁ =>
    have hL₁ : 0 < L₁ := WithTop.coe_lt_coe.mp hΛ₁
    cases Λ₂ with
    | top => exact Real.rpow_nonneg hL₁.le _
    | coe L₂ => exact Real.rpow_le_rpow_of_nonpos hL₁ (WithTop.coe_le_coe.mp hΛ) (neg_nonpos.mpr hp)

/-- For a band cutoff `Λ ≥ 1`, `invBandRpow Λ p` is antitone in the exponent `p`. -/
theorem invBandRpow_anti_exponent {Λ : WithTop ℝ} (hΛ : (1 : WithTop ℝ) ≤ Λ) {p q : ℝ}
    (hpq : p ≤ q) : invBandRpow Λ q ≤ invBandRpow Λ p := by
  cases Λ with
  | top => simp
  | coe L => exact Real.rpow_le_rpow_of_exponent_le (WithTop.coe_le_coe.mp hΛ) (neg_le_neg hpq)

/-- A scalar function `r : ℝ → ℝ` is a `(δ, Λ)`-band-accurate approximate inverse if `r 0 = 0`,
`|lam * r lam - 1| ≤ δ` on `[1, Λ]`, and `0 ≤ lam * r lam ≤ 1 + δ` for all `lam ≥ 1`. -/
def IsBandApproxInv (δ : ℝ) (Λ : WithTop ℝ) (r : ℝ → ℝ) : Prop :=
  r 0 = 0 ∧
    (∀ lam : ℝ, 1 ≤ lam → (lam : WithTop ℝ) ≤ Λ → |lam * r lam - 1| ≤ δ) ∧
    (∀ lam : ℝ, 1 ≤ lam → 0 ≤ lam * r lam ∧ lam * r lam ≤ 1 + δ)

/-- Definitional equation for `Analysis.IsBandApproxInv`. -/
theorem isBandApproxInv_def (δ : ℝ) (Λ : WithTop ℝ) (r : ℝ → ℝ) :
    IsBandApproxInv δ Λ r ↔
      r 0 = 0 ∧
        (∀ lam : ℝ, 1 ≤ lam → (lam : WithTop ℝ) ≤ Λ → |lam * r lam - 1| ≤ δ) ∧
        (∀ lam : ℝ, 1 ≤ lam → 0 ≤ lam * r lam ∧ lam * r lam ≤ 1 + δ) := Iff.rfl

@[simp, grind =]
theorem isBandApproxInv_iff (δ : ℝ) (Λ : WithTop ℝ) (r : ℝ → ℝ) :
    IsBandApproxInv δ Λ r ↔
      r 0 = 0 ∧
        (∀ lam : ℝ, 1 ≤ lam → (lam : WithTop ℝ) ≤ Λ → |lam * r lam - 1| ≤ δ) ∧
        (∀ lam : ℝ, 1 ≤ lam → 0 ≤ lam * r lam ∧ lam * r lam ≤ 1 + δ) := Iff.rfl

namespace IsBandApproxInv

variable {δ δ' : ℝ} {Λ Λ' : WithTop ℝ} {r : ℝ → ℝ}

/-- A band-accurate approximate inverse vanishes at `0`. -/
theorem map_zero (hr : IsBandApproxInv δ Λ r) : r 0 = 0 := hr.1

/-- Inside the accuracy band `[1, Λ]`, `|lam * r lam - 1| ≤ δ`. -/
theorem abs_mul_sub_one_le (hr : IsBandApproxInv δ Λ r) {lam : ℝ} (h1 : 1 ≤ lam)
    (hΛ : (lam : WithTop ℝ) ≤ Λ) : |lam * r lam - 1| ≤ δ := hr.2.1 lam h1 hΛ

/-- For all `lam ≥ 1`, `0 ≤ lam * r lam`. -/
theorem mul_nonneg (hr : IsBandApproxInv δ Λ r) {lam : ℝ} (h1 : 1 ≤ lam) :
    0 ≤ lam * r lam := (hr.2.2 lam h1).1

/-- For all `lam ≥ 1`, `lam * r lam ≤ 1 + δ`. -/
theorem mul_le_one_add (hr : IsBandApproxInv δ Λ r) {lam : ℝ} (h1 : 1 ≤ lam) :
    lam * r lam ≤ 1 + δ := (hr.2.2 lam h1).2

/-- Monotonicity of `IsBandApproxInv` in the error tolerance `δ`. -/
theorem mono_delta (hr : IsBandApproxInv δ Λ r) (hδ : δ ≤ δ') : IsBandApproxInv δ' Λ r :=
  ⟨hr.1, fun lam h1 hΛ ↦ (hr.2.1 lam h1 hΛ).trans hδ,
    fun lam h1 ↦ ⟨(hr.2.2 lam h1).1, (hr.2.2 lam h1).2.trans (by linarith)⟩⟩

/-- Antitonicity of `IsBandApproxInv` in the band cutoff `Λ`. -/
theorem anti_band (hr : IsBandApproxInv δ Λ r) (hΛ : Λ' ≤ Λ) : IsBandApproxInv δ Λ' r :=
  ⟨hr.1, fun lam h1 hlam ↦ hr.2.1 lam h1 (hlam.trans hΛ), hr.2.2⟩

/-- Sharp pointwise inverse-approximation error on `[1, ∞)` with indicator jump `1` outside
`[1, Λ]`. -/
theorem abs_sub_inv_le_one (hr : IsBandApproxInv δ Λ r) (hδ0 : 0 ≤ δ) {lam : ℝ} (h1 : 1 ≤ lam) :
    |r lam - lam⁻¹| ≤ lam⁻¹ * (δ + if (lam : WithTop ℝ) ≤ Λ then 0 else 1) := by
  have hpos : 0 < lam := by linarith
  rw [show r lam - lam⁻¹ = lam⁻¹ * (lam * r lam - 1) by field_simp,
    abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  gcongr
  by_cases hle : (lam : WithTop ℝ) ≤ Λ
  · simp only [hle, ↓reduceIte, add_zero]; exact hr.abs_mul_sub_one_le h1 hle
  · simp only [hle, ↓reduceIte]
    have hlow := hr.mul_nonneg h1; have hhi := hr.mul_le_one_add h1
    rw [abs_le]; constructor <;> linarith

/-- Pointwise inverse-approximation error on `[1, ∞)` with indicator jump `2` outside `[1, Λ]`. -/
theorem abs_sub_inv_le (hr : IsBandApproxInv δ Λ r) (hδ0 : 0 ≤ δ) {lam : ℝ} (h1 : 1 ≤ lam) :
    |r lam - lam⁻¹| ≤ lam⁻¹ * (δ + if (lam : WithTop ℝ) ≤ Λ then 0 else 2) := by
  have hpos : 0 < lam := by linarith
  refine (hr.abs_sub_inv_le_one hδ0 h1).trans ?_
  gcongr; split_ifs <;> linarith

/-- Pointwise upper bound `|r lam| ≤ (1 + δ) * lam⁻¹` for all `lam ≥ 1`. -/
theorem abs_le (hr : IsBandApproxInv δ Λ r) {lam : ℝ} (h1 : 1 ≤ lam) :
    |r lam| ≤ (1 + δ) * lam⁻¹ := by
  have hpos : 0 < lam := by linarith
  have hr0 : 0 ≤ r lam := nonneg_of_mul_nonneg_right (hr.mul_nonneg h1) hpos
  rw [abs_of_nonneg hr0, mul_comm, ← div_eq_inv_mul]
  exact (le_div_iff₀' hpos).mpr (hr.mul_le_one_add h1)

/-- Energy-norm scalar error bound `lam * (r lam - lam⁻¹) ^ 2 ≤ (δ + 2 * invBandRpow Λ (1 / 2)) ^ 2`
for all `lam ≥ 1`. -/
theorem mul_sub_inv_sq_le (hr : IsBandApproxInv δ Λ r) (hδ0 : 0 ≤ δ)
    (hΛ : (1 : WithTop ℝ) ≤ Λ) {lam : ℝ} (h1 : 1 ≤ lam) :
    lam * (r lam - lam⁻¹) ^ 2 ≤ (δ + 2 * invBandRpow Λ (1 / 2)) ^ 2 := by
  have hpos : 0 < lam := by linarith
  have hinv_nn : 0 ≤ invBandRpow Λ (1 / 2) :=
    invBandRpow_nonneg (le_trans (WithTop.coe_le_coe.mpr zero_le_one) hΛ) (1 / 2)
  have hsq : lam * (r lam - lam⁻¹) ^ 2 ≤
      lam⁻¹ * (δ + if (lam : WithTop ℝ) ≤ Λ then 0 else 2) ^ 2 := by
    have h1' : (r lam - lam⁻¹) ^ 2 ≤
        (lam⁻¹ * (δ + if (lam : WithTop ℝ) ≤ Λ then 0 else 2)) ^ 2 := by
      rw [← sq_abs (r lam - lam⁻¹)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hr.abs_sub_inv_le hδ0 h1) 2
    calc lam * (r lam - lam⁻¹) ^ 2
        ≤ lam * (lam⁻¹ * (δ + if (lam : WithTop ℝ) ≤ Λ then 0 else 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left h1' hpos.le
      _ = lam⁻¹ * (δ + if (lam : WithTop ℝ) ≤ Λ then 0 else 2) ^ 2 := by field_simp
  refine hsq.trans ?_
  by_cases hle : (lam : WithTop ℝ) ≤ Λ
  · simp only [hle, ↓reduceIte, add_zero]
    calc lam⁻¹ * δ ^ 2 ≤ 1 * δ ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h1) (sq_nonneg δ)
      _ = δ ^ 2 := one_mul _
      _ ≤ (δ + 2 * invBandRpow Λ (1 / 2)) ^ 2 := pow_le_pow_left₀ hδ0 (by linarith) 2
  · simp only [hle, ↓reduceIte]
    cases Λ with
    | top => exact False.elim (hle le_top)
    | coe L =>
      have hLpos : 0 < L := by linarith [WithTop.coe_le_coe.mp hΛ]
      have hLlt : L < lam := WithTop.coe_lt_coe.mp (lt_of_not_ge hle)
      have hprod : (lam⁻¹) ^ (1 / 2 : ℝ) ≤ L ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one lam, ← Real.rpow_mul hpos.le]; norm_num
        exact Real.rpow_le_rpow_of_nonpos hLpos hLlt.le (by norm_num)
      have hsqrt_sq : ((lam⁻¹) ^ (1 / 2 : ℝ)) ^ 2 = lam⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hpos.le)]; norm_num
      have hsqrt_le_one : (lam⁻¹) ^ (1 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one (inv_nonneg.mpr hpos.le) (inv_le_one_of_one_le₀ h1) (by norm_num)
      have hcomb : (lam⁻¹) ^ (1 / 2 : ℝ) * (δ + 2) ≤ δ + 2 * L ^ (-(1 / 2 : ℝ)) := by
        have h1a := mul_le_mul_of_nonneg_right hsqrt_le_one hδ0
        have h2a := mul_le_mul_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 2)
        linarith
      simp only [invBandRpow_coe]
      calc lam⁻¹ * (δ + 2) ^ 2 = ((lam⁻¹) ^ (1 / 2 : ℝ) * (δ + 2)) ^ 2 := by rw [mul_pow, hsqrt_sq]
        _ ≤ (δ + 2 * L ^ (-(1 / 2 : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) hcomb 2

/-- Energy-norm stability bound `lam * (r lam) ^ 2 ≤ (1 + δ) ^ 2 * lam⁻¹` for all `lam ≥ 1`. -/
theorem mul_sq_le (hr : IsBandApproxInv δ Λ r) {lam : ℝ} (h1 : 1 ≤ lam) :
    lam * (r lam) ^ 2 ≤ (1 + δ) ^ 2 * lam⁻¹ := by
  have hpos : 0 < lam := by linarith
  have hsq := pow_le_pow_left₀ (hr.mul_nonneg h1) (hr.mul_le_one_add h1) 2
  rw [show lam * (r lam) ^ 2 = (lam * r lam) ^ 2 * lam⁻¹ by field_simp]
  exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hpos.le)

end IsBandApproxInv

end BandApproxInv

/-! ### 2. Single-Resolvent Approximate Inverse -/

section ResolventApproxInv

/-- Damped resolvent approximate inverse `(1 - exp (-T * lam)) * (s / (1 + s * lam))`. -/
def resolventApproxInv (s T : ℝ) (lam : ℝ) : ℝ :=
  (1 - Real.exp (-T * lam)) * (s / (1 + s * lam))

/-- Definitional equation for `Analysis.resolventApproxInv`. -/
theorem resolventApproxInv_def (s T : ℝ) :
    resolventApproxInv s T = fun lam ↦ (1 - Real.exp (-T * lam)) * (s / (1 + s * lam)) := rfl

@[simp, grind =]
theorem resolventApproxInv_apply (s T lam : ℝ) :
    resolventApproxInv s T lam = (1 - Real.exp (-T * lam)) * (s / (1 + s * lam)) := rfl

/-- `resolventApproxInv s T` vanishes at `0`. -/
theorem resolventApproxInv_zero (s T : ℝ) : resolventApproxInv s T 0 = 0 := by
  simp [resolventApproxInv_apply]

/-- Continuity of `resolventApproxInv s T` on `[0, ∞)` for `s > 0`. -/
theorem continuousOn_resolventApproxInv_Ici {s : ℝ} (hs : 0 < s) (T : ℝ) :
    ContinuousOn (resolventApproxInv s T) (Set.Ici 0) := by
  have hc1 : Continuous (fun lam : ℝ ↦ 1 - Real.exp (-T * lam)) := by fun_prop
  refine hc1.continuousOn.mul
    (continuousOn_const.div (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun lam hlam ↦ ?_)
  have h0 : 0 ≤ lam := hlam; positivity

/-- Borel measurability of `resolventApproxInv s T`. -/
theorem measurable_resolventApproxInv (s T : ℝ) : Measurable (resolventApproxInv s T) := by
  unfold resolventApproxInv; fun_prop

/-- The damped resolvent approximate inverse satisfies `IsBandApproxInv` on the infinite band
`Λ = ⊤` with error `Real.exp (-T) + 1 / (1 + s)` for all `s > 0`, `T > 0`. -/
theorem isBandApproxInv_resolventApproxInv {s T : ℝ} (hs : 0 < s) (hT : 0 < T) :
    IsBandApproxInv (Real.exp (-T) + 1 / (1 + s)) ⊤ (resolventApproxInv s T) := by
  have hprod : ∀ lam : ℝ, 1 ≤ lam →
      1 - (Real.exp (-T) + 1 / (1 + s)) ≤ lam * resolventApproxInv s T lam ∧
        lam * resolventApproxInv s T lam ≤ 1 := by
    intro lam hlam
    have hden : 0 < 1 + s * lam := by nlinarith
    have hden1 : 0 < 1 + s := by linarith
    rw [show lam * resolventApproxInv s T lam =
      (1 - Real.exp (-T * lam)) * (1 - 1 / (1 + s * lam)) by
        rw [resolventApproxInv_apply]; field_simp; ring]
    have hexp_le : Real.exp (-T * lam) ≤ Real.exp (-T) := Real.exp_le_exp.mpr (by nlinarith)
    have hexp_lt1 : Real.exp (-T) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-T * lam) := Real.exp_pos _
    have hfrac_le : 1 / (1 + s * lam) ≤ 1 / (1 + s) :=
      one_div_le_one_div_of_le hden1 (by nlinarith)
    have hfrac_pos : 0 < 1 / (1 + s * lam) := by positivity
    have hfrac_lt1 : 1 / (1 + s) < 1 := by rw [div_lt_one hden1]; linarith
    constructor
    · have hmul := mul_le_mul (show 1 - Real.exp (-T) ≤ 1 - Real.exp (-T * lam) by linarith)
        (show 1 - 1 / (1 + s) ≤ 1 - 1 / (1 + s * lam) by linarith) (by linarith) (by linarith)
      have : 0 ≤ Real.exp (-T) * (1 / (1 + s)) := by positivity
      linarith
    · nlinarith
  have hδpos : 0 ≤ Real.exp (-T) + 1 / (1 + s) := by positivity
  refine ⟨resolventApproxInv_zero s T, fun lam hlam _ ↦ ?_, fun lam hlam ↦ ?_⟩
  · obtain ⟨hlow, hhi⟩ := hprod lam hlam; rw [abs_le]; constructor <;> linarith
  · obtain ⟨_, hhi⟩ := hprod lam hlam
    have hden : 0 < 1 + s * lam := by nlinarith
    have h1 : 0 ≤ 1 - Real.exp (-T * lam) := by
      linarith [Real.exp_le_one_iff.mpr (show -T * lam ≤ 0 by nlinarith)]
    have h2 : 0 ≤ s / (1 + s * lam) := by positivity
    exact ⟨by rw [resolventApproxInv_apply]; positivity, hhi.trans (by linarith)⟩

end ResolventApproxInv

/-! ### 3. Sinc-Quadrature Exponential-Sum Approximate Inverse -/

section SincDefinitions

/-- Sinc-quadrature step size `h = π² / (π² + 2 * log (1 / δ₀))`. -/
def sincStep (δ₀ : ℝ) : ℝ :=
  Real.pi ^ 2 / (Real.pi ^ 2 + 2 * Real.log (1 / δ₀))

/-- Definitional equation for `Analysis.sincStep`. -/
theorem sincStep_def (δ₀ : ℝ) :
    sincStep δ₀ = Real.pi ^ 2 / (Real.pi ^ 2 + 2 * Real.log (1 / δ₀)) := rfl

/-- Lower truncation index `M = ⌈log (8 * Λ / δ₀) / h⌉₊ - 1` for the sinc-quadrature sum. -/
def sincLowerIndex (δ₀ Λ : ℝ) : ℕ :=
  ⌈Real.log (8 * Λ / δ₀) / sincStep δ₀⌉₊ - 1

/-- Definitional equation for `Analysis.sincLowerIndex`. -/
theorem sincLowerIndex_def (δ₀ Λ : ℝ) :
    sincLowerIndex δ₀ Λ = ⌈Real.log (8 * Λ / δ₀) / sincStep δ₀⌉₊ - 1 := rfl

/-- Upper truncation index `N = ⌈log (2 * log (8 / (h * δ₀))) / h⌉₊ - 1` for the sinc-quadrature
sum. -/
def sincUpperIndex (δ₀ : ℝ) : ℕ :=
  ⌈Real.log (2 * Real.log (8 / (sincStep δ₀ * δ₀))) / sincStep δ₀⌉₊ - 1

/-- Definitional equation for `Analysis.sincUpperIndex`. -/
theorem sincUpperIndex_def (δ₀ : ℝ) :
    sincUpperIndex δ₀ = ⌈Real.log (2 * Real.log (8 / (sincStep δ₀ * δ₀))) / sincStep δ₀⌉₊ - 1 := rfl

/-- Cutoff time `T = log (5 / δ₀)` ensuring `r 0 = 0`. -/
def sincCutoffTime (δ₀ : ℝ) : ℝ :=
  Real.log (5 / δ₀)

/-- Definitional equation for `Analysis.sincCutoffTime`. -/
theorem sincCutoffTime_def (δ₀ : ℝ) : sincCutoffTime δ₀ = Real.log (5 / δ₀) := rfl

/-- Truncated sinc-quadrature exponential sum
`h * ∑ j ∈ Icc (-M) N, exp (j * h) * exp (-lam * exp (j * h))`. -/
def sincExpSum (h : ℝ) (M N : ℕ) (lam : ℝ) : ℝ :=
  h * ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
    Real.exp ((j : ℝ) * h) * Real.exp (-lam * Real.exp ((j : ℝ) * h))

/-- Definitional equation for `Analysis.sincExpSum`. -/
theorem sincExpSum_def (h : ℝ) (M N : ℕ) (lam : ℝ) :
    sincExpSum h M N lam = h * ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      Real.exp ((j : ℝ) * h) * Real.exp (-lam * Real.exp ((j : ℝ) * h)) := rfl

@[simp, grind =]
theorem sincExpSum_apply (h : ℝ) (M N : ℕ) (lam : ℝ) :
    sincExpSum h M N lam = h * ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      Real.exp ((j : ℝ) * h) * Real.exp (-lam * Real.exp ((j : ℝ) * h)) := rfl

/-- Damped sinc-quadrature exponential-sum approximate inverse with explicit parameters. -/
def sincApproxInv (δ₀ Λ : ℝ) (lam : ℝ) : ℝ :=
  (1 - Real.exp (-sincCutoffTime δ₀ * lam)) *
    sincExpSum (sincStep δ₀) (sincLowerIndex δ₀ Λ) (sincUpperIndex δ₀) lam

/-- Definitional equation for `Analysis.sincApproxInv`. -/
theorem sincApproxInv_def (δ₀ Λ : ℝ) :
    sincApproxInv δ₀ Λ = fun lam ↦ (1 - Real.exp (-sincCutoffTime δ₀ * lam)) *
      sincExpSum (sincStep δ₀) (sincLowerIndex δ₀ Λ) (sincUpperIndex δ₀) lam := rfl

@[simp, grind =]
theorem sincApproxInv_apply (δ₀ Λ lam : ℝ) :
    sincApproxInv δ₀ Λ lam = (1 - Real.exp (-sincCutoffTime δ₀ * lam)) *
      sincExpSum (sincStep δ₀) (sincLowerIndex δ₀ Λ) (sincUpperIndex δ₀) lam := rfl

/-- `sincApproxInv δ₀ Λ` vanishes at `0`. -/
theorem sincApproxInv_zero (δ₀ Λ : ℝ) : sincApproxInv δ₀ Λ 0 = 0 := by
  simp [sincApproxInv_apply]

/-- Number of exponential terms `M + N + 1` in `sincApproxInv δ₀ Λ`. -/
def sincTermCount (δ₀ Λ : ℝ) : ℕ :=
  sincLowerIndex δ₀ Λ + sincUpperIndex δ₀ + 1

/-- Definitional equation for `Analysis.sincTermCount`. -/
theorem sincTermCount_def (δ₀ Λ : ℝ) :
    sincTermCount δ₀ Λ = sincLowerIndex δ₀ Λ + sincUpperIndex δ₀ + 1 := rfl

/-- Continuity of `sincExpSum h M N`. -/
theorem continuous_sincExpSum (h : ℝ) (M N : ℕ) : Continuous (sincExpSum h M N) := by
  unfold sincExpSum; fun_prop

/-- Continuity of `sincApproxInv δ₀ Λ`. -/
theorem continuous_sincApproxInv (δ₀ Λ : ℝ) : Continuous (sincApproxInv δ₀ Λ) := by
  unfold sincApproxInv
  exact (continuous_const.sub (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))).mul (continuous_sincExpSum _ _ _)

/-- For `0 < δ₀ ≤ 1`, the sinc step size satisfies `0 < sincStep δ₀ ≤ 1`. -/
theorem sincStep_pos_and_le_one {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1) :
    0 < sincStep δ₀ ∧ sincStep δ₀ ≤ 1 := by
  have hlog : 0 ≤ Real.log (1 / δ₀) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hpi2 : 0 < Real.pi ^ 2 := by positivity
  rw [sincStep_def]
  exact ⟨div_pos hpi2 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

private lemma inv_sincStep (δ₀ : ℝ) :
    (sincStep δ₀)⁻¹ = 1 + 2 / Real.pi ^ 2 * Real.log (1 / δ₀) := by
  rw [sincStep_def, inv_div, add_div, div_self (by positivity), mul_div_right_comm]

private lemma two_lt_log_eight_div_sincStep_mul {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1) :
    2 < Real.log (8 / (sincStep δ₀ * δ₀)) := by
  have ⟨hh0, hh1⟩ := sincStep_pos_and_le_one hδ0 hδ1
  have hprod_le : sincStep δ₀ * δ₀ ≤ 1 := (mul_le_of_le_one_left hδ0.le hh1).trans hδ1
  have h8le : (8 : ℝ) ≤ 8 / (sincStep δ₀ * δ₀) := by rw [le_div_iff₀ (mul_pos hh0 hδ0)]; linarith
  have hlog8 : Real.log 8 ≤ Real.log (8 / (sincStep δ₀ * δ₀)) := Real.log_le_log (by norm_num) h8le
  have h8eq : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_two_gt_d9]

/-- For `0 < δ₀ ≤ 1` and `1 ≤ Λ`, the lower-index ceiling is at least `1`. -/
theorem one_le_ceil_sincLower {δ₀ Λ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hΛ : 1 ≤ Λ) :
    1 ≤ ⌈Real.log (8 * Λ / δ₀) / sincStep δ₀⌉₊ := by
  have ⟨hh0, _⟩ := sincStep_pos_and_le_one hδ0 hδ1
  have hpos : 0 < Real.log (8 * Λ / δ₀) / sincStep δ₀ :=
    div_pos (Real.log_pos (by rw [one_lt_div hδ0]; linarith)) hh0
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'

/-- For `0 < δ₀ ≤ 1`, the upper-index ceiling is at least `1`. -/
theorem one_le_ceil_sincUpper {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1) :
    1 ≤ ⌈Real.log (2 * Real.log (8 / (sincStep δ₀ * δ₀))) / sincStep δ₀⌉₊ := by
  have ⟨hh0, _⟩ := sincStep_pos_and_le_one hδ0 hδ1
  have hpos : 0 < Real.log (2 * Real.log (8 / (sincStep δ₀ * δ₀))) / sincStep δ₀ :=
    div_pos (Real.log_pos (by linarith [two_lt_log_eight_div_sincStep_mul hδ0 hδ1])) hh0
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'

/-- Exact ceiling recovery `(sincLowerIndex δ₀ Λ + 1 : ℕ) = ⌈log (8 * Λ / δ₀) / h⌉₊`. -/
theorem sincLowerIndex_add_one {δ₀ Λ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hΛ : 1 ≤ Λ) :
    sincLowerIndex δ₀ Λ + 1 = ⌈Real.log (8 * Λ / δ₀) / sincStep δ₀⌉₊ :=
  Nat.sub_add_cancel (one_le_ceil_sincLower hδ0 hδ1 hΛ)

/-- Exact ceiling recovery `(sincUpperIndex δ₀ + 1 : ℕ) = ⌈log (2 * log (8 / (h * δ₀))) / h⌉₊`. -/
theorem sincUpperIndex_add_one {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1) :
    sincUpperIndex δ₀ + 1 =
      ⌈Real.log (2 * Real.log (8 / (sincStep δ₀ * δ₀))) / sincStep δ₀⌉₊ :=
  Nat.sub_add_cancel (one_le_ceil_sincUpper hδ0 hδ1)

end SincDefinitions

/-! ### 4. Step 1: Poisson Summation Bound via Euler's Gamma Function -/

section PoissonStep

private def gumbelPhi (s : ℝ) : ℝ := Real.exp (s - Real.exp s)

private lemma gumbelPhi_eq (s : ℝ) : gumbelPhi s = Real.exp s * Real.exp (-Real.exp s) := by
  rw [gumbelPhi, sub_eq_add_neg, Real.exp_add]

private lemma gumbelPhi_pos (s : ℝ) : 0 < gumbelPhi s := Real.exp_pos _

private lemma gumbelPhi_shift (lam s : ℝ) (hlam : 0 < lam) :
    lam * Real.exp s * Real.exp (-lam * Real.exp s) = gumbelPhi (s + Real.log lam) := by
  rw [gumbelPhi_eq, Real.exp_add, Real.exp_log hlam]; ring_nf

private lemma sq_div_two_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have h3 := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one] at h3
  linarith

private lemma gumbelPhi_le_exp_neg_abs (s : ℝ) : gumbelPhi s ≤ Real.exp (-|s|) := by
  rw [gumbelPhi]
  apply Real.exp_le_exp.mpr
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs]
    have h3 := Real.sum_le_exp_of_nonneg hs 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one] at h3
    nlinarith [sq_nonneg (s - 1)]
  · push Not at hs; rw [abs_of_neg hs]; linarith [Real.exp_pos s]

private def sincPoissonFn (h σ : ℝ) (x : ℝ) : ℂ := ((h * gumbelPhi (h * x + σ) : ℝ) : ℂ)

private lemma continuous_sincPoissonFn (h σ : ℝ) : Continuous (sincPoissonFn h σ) := by
  unfold sincPoissonFn gumbelPhi; fun_prop

private lemma isBigO_exp_neg_abs_rpow_neg_two {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ ↦ Real.exp (-a * |x|)) =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-(2 : ℝ))) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨2 / a ^ 2, ?_⟩
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
  have hbound : ∀ x : ℝ, x ≠ 0 →
      ‖Real.exp (-a * |x|)‖ ≤ (2 / a ^ 2) * ‖|x| ^ (-(2 : ℝ))‖ := by
    intro x hx
    have hxpos : 0 < |x| := abs_pos.mpr hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _),
      show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hxpos.le, Real.rpow_natCast,
      neg_mul, Real.exp_neg]
    calc (Real.exp (a * |x|))⁻¹ ≤ ((a * |x|) ^ 2 / 2)⁻¹ :=
          inv_anti₀ (by positivity) (sq_div_two_le_exp (mul_nonneg ha.le hxpos.le))
      _ = (2 / a ^ 2) * (|x| ^ 2)⁻¹ := by field_simp
  exact ⟨(Filter.eventually_lt_atBot (0 : ℝ)).mono fun x hx ↦ hbound x hx.ne,
    (Filter.eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ hbound x hx.ne'⟩

private lemma isBigO_sincPoissonFn {h : ℝ} (hh : 0 < h) (σ : ℝ) :
    sincPoissonFn h σ =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-(2 : ℝ))) := by
  have h1 : sincPoissonFn h σ =O[cocompact ℝ] (fun x : ℝ ↦ Real.exp (-h * |x|)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨h * Real.exp |σ|, Filter.Eventually.of_forall fun x ↦ ?_⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, sincPoissonFn, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hh.le (gumbelPhi_pos _).le)]
    have htri : h * |x| - |σ| ≤ |h * x + σ| := by
      have hsub := abs_sub_abs_le_abs_sub (h * x) (-σ)
      rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos hh] at hsub; exact hsub
    calc h * gumbelPhi (h * x + σ)
        ≤ h * Real.exp (-|h * x + σ|) :=
          mul_le_mul_of_nonneg_left (gumbelPhi_le_exp_neg_abs _) hh.le
      _ ≤ h * Real.exp (|σ| - h * |x|) := by gcongr; linarith
      _ = (h * Real.exp |σ|) * Real.exp (-h * |x|) := by
          rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
  exact h1.trans (isBigO_exp_neg_abs_rpow_neg_two hh)

private lemma fourier_sincPoissonFn {h : ℝ} (hh : 0 < h) (σ ξ : ℝ) :
    𝓕 (sincPoissonFn h σ) ξ =
      Complex.exp ((2 * Real.pi * ξ * σ / h : ℝ) * Complex.I) *
        Complex.Gamma (1 - Complex.I * ((2 * Real.pi * ξ / h : ℝ) : ℂ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hsubst1 :
      ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) • sincPoissonFn h σ x =
      ∫ y : ℝ, Complex.exp (↑(-2 * Real.pi * ((y - σ) / h) * ξ) * Complex.I) *
        ((gumbelPhi y : ℝ) : ℂ) := by
    have hstep :
        ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) • sincPoissonFn h σ x =
        ∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * (u / h) * ξ) * Complex.I) *
          ((gumbelPhi (u + σ) : ℝ) : ℂ) := by
      have hm := Measure.integral_comp_mul_left
        (fun u : ℝ ↦ Complex.exp (↑(-2 * Real.pi * (u / h) * ξ) * Complex.I) *
          ((gumbelPhi (u + σ) : ℝ) : ℂ)) h
      rw [abs_of_pos (inv_pos.mpr hh), Complex.real_smul, Complex.ofReal_inv] at hm
      have hmul :
          (h : ℂ) * ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * (h * x / h) * ξ) * Complex.I) *
            ((gumbelPhi (h * x + σ) : ℝ) : ℂ) =
          ∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * (u / h) * ξ) * Complex.I) *
            ((gumbelPhi (u + σ) : ℝ) : ℂ) := by
        have hm' := congr_arg (fun z : ℂ ↦ (h : ℂ) * z) hm
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne'), one_mul] at hm'
        exact hm'
      rw [← hmul, ← integral_const_mul]
      congr 1 with x
      simp only [sincPoissonFn, smul_eq_mul, mul_div_cancel_left₀ x hh.ne', Complex.ofReal_mul]
      ring
    rw [hstep, ← integral_add_right_eq_self
      (fun y : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ((y - σ) / h) * ξ) * Complex.I) *
        ((gumbelPhi y : ℝ) : ℂ)) σ]
    congr 1 with u; rw [add_sub_cancel_right]
  rw [hsubst1]
  let ω : ℝ := 2 * Real.pi * ξ / h
  have hfactor :
      (fun y : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ((y - σ) / h) * ξ) * Complex.I) *
        ((gumbelPhi y : ℝ) : ℂ)) =
      fun y : ℝ ↦ Complex.exp ((2 * Real.pi * ξ * σ / h : ℝ) * Complex.I) *
        (Real.exp y • (Complex.exp (↑(-ω * y) * Complex.I) *
          ((Real.exp (-Real.exp y) : ℝ) : ℂ))) := by
    ext y
    have hexp_eq :
        Complex.exp (↑(-2 * Real.pi * ((y - σ) / h) * ξ) * Complex.I) =
        Complex.exp ((2 * Real.pi * ξ * σ / h : ℝ) * Complex.I) *
          Complex.exp (↑(-ω * y) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1
      dsimp only [ω]; push_cast
      have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
      field_simp; ring
    rw [hexp_eq, gumbelPhi_eq, Complex.real_smul,
      Complex.ofReal_mul (Real.exp y) (Real.exp (-Real.exp y))]
    ring
  rw [hfactor, integral_const_mul]; congr 1
  have hcomp :
      ∫ y : ℝ, Real.exp y • (Complex.exp (↑(-ω * y) * Complex.I) *
        ((Real.exp (-Real.exp y) : ℝ) : ℂ)) =
      ∫ x in Set.Ioi (0 : ℝ),
        ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ ((1 - Complex.I * (ω : ℂ)) - 1) := by
    rw [← MeasureTheory.integral_comp_exp
      (fun x : ℝ ↦ ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ ((1 - Complex.I * (ω : ℂ)) - 1))]
    congr 1 with y
    have hcpow : ((Real.exp y : ℝ) : ℂ) ^ ((1 - Complex.I * (ω : ℂ)) - 1) =
        Complex.exp (↑(-ω * y) * Complex.I) := by
      rw [sub_sub_cancel_left, Complex.cpow_def_of_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'),
        ← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp]
      congr 1; push_cast; ring
    rw [hcpow, mul_comm]
  rw [hcomp, Complex.Gamma_eq_integral (by simp), Complex.GammaIntegral]

private lemma norm_gamma_one_sub_I_mul_sq {ω : ℝ} (hω : ω ≠ 0) :
    ‖Complex.Gamma (1 - Complex.I * (ω : ℂ))‖ ^ 2 =
      Real.pi * ω / Real.sinh (Real.pi * ω) := by
  have hconj : conj (Complex.Gamma (1 - Complex.I * (ω : ℂ))) =
      Complex.Gamma (1 + Complex.I * (ω : ℂ)) := by
    rw [← Complex.Gamma_conj]; simp [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hprod :
      Complex.Gamma (1 - Complex.I * (ω : ℂ)) * Complex.Gamma (1 + Complex.I * (ω : ℂ)) =
      (Complex.I * (ω : ℂ)) * (Complex.Gamma (Complex.I * (ω : ℂ)) *
        Complex.Gamma (1 - Complex.I * (ω : ℂ))) := by
    have hne : Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
    have hrec := Complex.Gamma_add_one (Complex.I * (ω : ℂ)) hne
    rw [add_comm] at hrec; rw [hrec]; ring
  rw [Complex.Gamma_mul_Gamma_one_sub (Complex.I * (ω : ℂ))] at hprod
  have hsin : Complex.sin ((Real.pi : ℂ) * (Complex.I * (ω : ℂ))) =
      ((Real.sinh (Real.pi * ω) : ℝ) : ℂ) * Complex.I := by
    rw [show (Real.pi : ℂ) * (Complex.I * (ω : ℂ)) = ((Real.pi * ω : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.sin_mul_I, ← Complex.ofReal_sinh]
  rw [hsin] at hprod
  have hsinh_ne : Real.sinh (Real.pi * ω) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hω)
  have hprod_val :
      Complex.Gamma (1 - Complex.I * (ω : ℂ)) * Complex.Gamma (1 + Complex.I * (ω : ℂ)) =
      ((Real.pi * ω / Real.sinh (Real.pi * ω) : ℝ) : ℂ) := by
    rw [hprod]; push_cast
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hsh : ((Real.sinh (Real.pi * ω) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinh_ne
    field_simp
  have hnorm_sq : ((‖Complex.Gamma (1 - Complex.I * (ω : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      Complex.Gamma (1 - Complex.I * (ω : ℂ)) * conj (Complex.Gamma (1 - Complex.I * (ω : ℂ))) := by
    rw [Complex.mul_conj']; push_cast; rfl
  rw [hconj, hprod_val] at hnorm_sq
  exact Complex.ofReal_injective hnorm_sq

private lemma norm_fourier_sincPoissonFn_le {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (σ : ℝ) {n : ℤ} (hn : n ≠ 0) :
    ‖𝓕 (sincPoissonFn h σ) (n : ℝ)‖ ≤
      (4.0008 * Real.pi ^ 2 * (|n| : ℝ) / h) ^ (1 / 2 : ℝ) *
        Real.exp (-Real.pi ^ 2 * (|n| : ℝ) / h) := by
  rw [fourier_sincPoissonFn hh0 σ (n : ℝ), norm_mul]
  have hphase : ‖Complex.exp ((2 * Real.pi * (n : ℝ) * σ / h : ℝ) * Complex.I)‖ = 1 := by
    simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (n : ℝ) * σ / h)
  rw [hphase, one_mul]
  let ω : ℝ := 2 * Real.pi * (n : ℝ) / h
  have hω_ne : ω ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)) hh0.ne'
  have hsq := norm_gamma_one_sub_I_mul_sq hω_ne
  let x : ℝ := 2 * Real.pi ^ 2 * (|n| : ℝ) / h
  have habs_n : (1 : ℝ) ≤ (|n| : ℝ) := by exact_mod_cast Int.one_le_abs hn
  have hpi2_gt : (9.86 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4]
  have hx_ge : (19.72 : ℝ) ≤ x := by dsimp only [x]; rw [le_div_iff₀ hh0]; nlinarith
  have hpi_ω_abs : |Real.pi * ω| = x := by
    dsimp only [ω, x]
    rw [show Real.pi * (2 * Real.pi * (n : ℝ) / h) = 2 * Real.pi ^ 2 * (n : ℝ) / h by ring,
      abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi ^ 2),
      abs_of_pos hh0, ← Int.cast_abs]
  have hratio_eq : Real.pi * ω / Real.sinh (Real.pi * ω) = x / Real.sinh x := by
    have h_even : Real.pi * ω / Real.sinh (Real.pi * ω) =
        |Real.pi * ω| / Real.sinh |Real.pi * ω| := by
      rcases le_or_gt 0 (Real.pi * ω) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.sinh_neg, neg_div_neg_eq]
    rw [h_even, hpi_ω_abs]
  have hsinh_lb : 0.49995 * Real.exp x ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    have h10 : (2.7 : ℝ) ^ 10 ≤ Real.exp 10 := by
      have := pow_le_pow_left₀ (by norm_num) (show (2.7 : ℝ) ≤ Real.exp 1 by
        linarith [Real.exp_one_gt_d9]) 10
      rwa [← Real.exp_nat_mul, mul_one] at this
    have hexp_ge : (10000 : ℝ) ≤ Real.exp (2 * x) :=
      (by norm_num at h10; linarith : (10000 : ℝ) ≤ Real.exp 10).trans
        (Real.exp_le_exp.mpr (by linarith))
    have hexp_neg2x : Real.exp (-2 * x) ≤ 0.0001 := by
      rw [show (-2 * x : ℝ) = -(2 * x) by ring, Real.exp_neg]
      linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 10000) hexp_ge]
    have hmul := mul_le_mul_of_nonneg_right hexp_neg2x (Real.exp_pos x).le
    rw [← Real.exp_add, show -2 * x + x = -x by ring] at hmul; linarith
  have hsq_le : ‖Complex.Gamma (1 - Complex.I * (ω : ℂ))‖ ^ 2 ≤
      (4.0008 * Real.pi ^ 2 * (|n| : ℝ) / h) * Real.exp (-2 * (Real.pi ^ 2 * (|n| : ℝ) / h)) := by
    rw [hsq, hratio_eq]
    have hdiv_le : x / Real.sinh x ≤ x / (0.49995 * Real.exp x) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hsinh_lb
    refine hdiv_le.trans ?_
    have hexp_eq : (Real.exp x)⁻¹ = Real.exp (-2 * (Real.pi ^ 2 * (|n| : ℝ) / h)) := by
      rw [← Real.exp_neg]; congr 1; dsimp only [x]; ring
    rw [div_mul_eq_div_div, div_eq_mul_inv (x / 0.49995), hexp_eq]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    dsimp only [x]
    have hfac : 0 ≤ Real.pi ^ 2 * (|n| : ℝ) / h := by positivity
    rw [show 2 * Real.pi ^ 2 * (|n| : ℝ) / h / 0.49995 =
      (2 / 0.49995) * (Real.pi ^ 2 * (|n| : ℝ) / h) by ring,
      show 4.0008 * Real.pi ^ 2 * (|n| : ℝ) / h =
      4.0008 * (Real.pi ^ 2 * (|n| : ℝ) / h) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) hfac
  have hrhs_nn : 0 ≤ (4.0008 * Real.pi ^ 2 * (|n| : ℝ) / h) ^ (1 / 2 : ℝ) *
      Real.exp (-Real.pi ^ 2 * (|n| : ℝ) / h) := by positivity
  have hrhs_sq :
      ((4.0008 * Real.pi ^ 2 * (|n| : ℝ) / h) ^ (1 / 2 : ℝ) *
        Real.exp (-Real.pi ^ 2 * (|n| : ℝ) / h)) ^ 2 =
      (4.0008 * Real.pi ^ 2 * (|n| : ℝ) / h) *
        Real.exp (-2 * (Real.pi ^ 2 * (|n| : ℝ) / h)) := by
    rw [mul_pow, ← Real.rpow_natCast ((4.0008 * Real.pi ^ 2 * (|n| : ℝ) / h) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (by positivity), ← Real.exp_nat_mul]
    rw [show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    congr 2; push_cast; ring
  have hgnn := norm_nonneg (Complex.Gamma (1 - Complex.I * (ω : ℂ)))
  nlinarith [sq_nonneg (‖Complex.Gamma (1 - Complex.I * (ω : ℂ))‖ -
    (4.0008 * Real.pi ^ 2 * (|n| : ℝ) / h) ^ (1 / 2 : ℝ) *
      Real.exp (-Real.pi ^ 2 * (|n| : ℝ) / h))]

private lemma norm_fourier_sincPoissonFn_le_geom {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (σ : ℝ) (k : ℕ) (sgn : ℤ) (hsgn : |sgn| = 1) :
    ‖𝓕 (sincPoissonFn h σ) ((sgn * ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ)‖ ≤
      (4.0008 * Real.pi ^ 2 / h) ^ (1 / 2 : ℝ) *
        (((k + 1 : ℕ) : ℝ) * (Real.exp (-Real.pi ^ 2 / h)) ^ (k + 1)) := by
  have hne : sgn * ((k + 1 : ℕ) : ℤ) ≠ 0 := by
    intro h0; rcases mul_eq_zero.mp h0 with h1 | h2
    · rw [h1, abs_zero] at hsgn; omega
    · omega
  have hle := norm_fourier_sincPoissonFn_le hh0 hh1 σ hne
  have habs_int : |sgn * ((k + 1 : ℕ) : ℤ)| = ((k + 1 : ℕ) : ℤ) := by
    rw [abs_mul, hsgn, one_mul, Int.abs_natCast]
  have habs : ((|sgn * ((k + 1 : ℕ) : ℤ)| : ℤ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    rw [habs_int, Int.cast_natCast]
  rw [← Int.cast_abs, habs] at hle
  refine hle.trans ?_
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hsqrt_le : ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hk1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have hsplit : (4.0008 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) / h) ^ (1 / 2 : ℝ) =
      (4.0008 * Real.pi ^ 2 / h) ^ (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show 4.0008 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) / h =
      (4.0008 * Real.pi ^ 2 / h) * ((k + 1 : ℕ) : ℝ) by ring,
      Real.mul_rpow (by positivity) (by positivity)]
  have hexp_pow : Real.exp (-Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) / h) =
      (Real.exp (-Real.pi ^ 2 / h)) ^ (k + 1) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hsplit, hexp_pow, mul_assoc]; gcongr

private lemma summable_fourier_sincPoissonFn {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (σ : ℝ) :
    Summable (fun n : ℤ ↦ 𝓕 (sincPoissonFn h σ) (n : ℝ)) := by
  let r : ℝ := Real.exp (-Real.pi ^ 2 / h)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos Real.pi_pos)) hh0)
  have hgeom : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) := by
    have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (show ‖r‖ < 1 by
      rw [Real.norm_of_nonneg hr_pos.le]; exact hr_lt1)).summable.mul_left r
    have h2 := (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left r
    simpa [Nat.cast_add, Nat.cast_one, add_mul, pow_succ, mul_assoc, mul_left_comm, mul_comm] using
      h1.add h2
  have hpos_succ : Summable (fun k : ℕ ↦ ‖𝓕 (sincPoissonFn h σ) ((k + 1 : ℕ) : ℝ)‖) :=
    (hgeom.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      simpa using norm_fourier_sincPoissonFn_le_geom hh0 hh1 σ k 1 (by decide)
  have hneg_succ : Summable (fun k : ℕ ↦ ‖𝓕 (sincPoissonFn h σ) ((-(k + 1 : ℕ) : ℤ) : ℝ)‖) :=
    (hgeom.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      simpa [neg_mul] using norm_fourier_sincPoissonFn_le_geom hh0 hh1 σ k (-1) (by decide)
  have hnat : Summable (fun k : ℕ ↦ ‖𝓕 (sincPoissonFn h σ) (k : ℝ)‖) :=
    (summable_nat_add_iff 1).mp (by simpa using hpos_succ)
  have hneg : Summable (fun k : ℕ ↦ ‖𝓕 (sincPoissonFn h σ) ((-(k : ℤ) : ℤ) : ℝ)‖) :=
    (summable_nat_add_iff 1).mp (by simpa [Int.cast_neg] using hneg_succ)
  exact (summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hnat, hneg⟩).of_norm

/-- Summability of the bi-infinite sinc-quadrature exponential series for any `h > 0`, `lam > 0`. -/
theorem summable_sincExpTerm {h lam : ℝ} (hh : 0 < h) (hlam : 0 < lam) :
    Summable (fun j : ℤ ↦ Real.exp ((j : ℝ) * h) * Real.exp (-lam * Real.exp ((j : ℝ) * h))) := by
  have h1 : Summable (fun j : ℤ ↦ lam * (Real.exp ((j : ℝ) * h) *
      Real.exp (-lam * Real.exp ((j : ℝ) * h)))) := by
    have hdom : ∀ j : ℤ,
        0 ≤ lam * (Real.exp ((j : ℝ) * h) * Real.exp (-lam * Real.exp ((j : ℝ) * h))) ∧
        lam * (Real.exp ((j : ℝ) * h) * Real.exp (-lam * Real.exp ((j : ℝ) * h))) ≤
          Real.exp |Real.log lam| * (Real.exp (-h)) ^ j.natAbs := by
      intro j
      refine ⟨by positivity, ?_⟩
      rw [← mul_assoc, gumbelPhi_shift lam ((j : ℝ) * h) hlam]
      have htri : (j.natAbs : ℝ) * h - |Real.log lam| ≤ |(j : ℝ) * h + Real.log lam| := by
        have hsub := abs_sub_abs_le_abs_sub ((j : ℝ) * h) (-Real.log lam)
        rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos hh, ← Int.cast_abs, Int.abs_eq_natAbs,
          Int.cast_natCast] at hsub; exact hsub
      calc gumbelPhi ((j : ℝ) * h + Real.log lam)
          ≤ Real.exp (-|(j : ℝ) * h + Real.log lam|) := gumbelPhi_le_exp_neg_abs _
        _ ≤ Real.exp (|Real.log lam| - (j.natAbs : ℝ) * h) := by gcongr; linarith
        _ = Real.exp |Real.log lam| * (Real.exp (-h)) ^ j.natAbs := by
            rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_nat_mul]; congr 2; ring
    have hgeom : Summable (fun k : ℕ ↦ Real.exp |Real.log lam| * (Real.exp (-h)) ^ k) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
    have hgeom_int : Summable (fun j : ℤ ↦ Real.exp |Real.log lam| * (Real.exp (-h)) ^ j.natAbs) :=
      summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hgeom, by simpa using hgeom⟩
    exact hgeom_int.of_nonneg_of_le (fun j ↦ (hdom j).1) (fun j ↦ (hdom j).2)
  simpa [inv_mul_cancel_left₀ hlam.ne'] using h1.mul_left lam⁻¹

private lemma exp_neg_pi_sq_le : Real.exp (-Real.pi ^ 2) ≤ 0.000055 := by
  have hpi2_gt : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4]
  have h1 : Real.exp (-Real.pi ^ 2) ≤ Real.exp (-9.869) := Real.exp_le_exp.mpr (by linarith)
  have he10 : (2.7182 : ℝ) ^ 10 ≤ Real.exp 10 := by
    have := pow_le_pow_left₀ (by norm_num)
      (show (2.7182 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 10
    rwa [← Real.exp_nat_mul, mul_one] at this
  have he_sub : Real.exp 0.131 ≤ 1.15 := by
    have h := Real.exp_bound (x := (0.131 : ℝ)) (by norm_num) (n := 3) (by norm_num)
    rw [abs_le] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one, Nat.cast_ofNat] at h
    norm_num at h; linarith
  have he9869 : (19000 : ℝ) ≤ Real.exp 9.869 := by
    have hprod : Real.exp 9.869 * Real.exp 0.131 = Real.exp 10 := by rw [← Real.exp_add]; norm_num
    have h10gt : (21900 : ℝ) ≤ Real.exp 10 := by norm_num at he10; linarith
    nlinarith [Real.exp_pos 9.869]
  have hinv : Real.exp (-9.869) ≤ (19000 : ℝ)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) he9869
  linarith

private lemma tsum_int_fourier_sub_one {f : ℤ → ℂ} (hf : Summable f) (h0 : f 0 = 1) :
    ∑' n : ℤ, f n - 1 = ∑' k : ℕ, (f ((k + 1 : ℕ) : ℤ) + f (-((k + 1 : ℕ) : ℤ))) := by
  have hint := tsum_int_eq_zero_add_tsum_pnat hf
  rw [h0, add_assoc] at hint; rw [hint, add_sub_cancel_left]
  have hpos_s : Summable (fun k : ℕ ↦ f ((k + 1 : ℕ) : ℤ)) :=
    (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hf).1
  have hneg_s : Summable (fun k : ℕ ↦ f (-((k + 1 : ℕ) : ℤ))) :=
    (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hf).2
  have hp1 : ∑' n : ℕ+, f (n : ℤ) = ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) :=
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f (n : ℤ))
  have hp2 : ∑' n : ℕ+, f (-(n : ℤ)) = ∑' k : ℕ, f (-((k + 1 : ℕ) : ℤ)) :=
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f (-(n : ℤ)))
  rw [hp1, hp2, ← hpos_s.tsum_add hneg_s]

/-- **Step 1 (Poisson summation bound)**: for `0 < h ≤ 1` and `lam > 0`,
`|lam * h * ∑' j : ℤ, exp (j * h) * exp (-lam * exp (j * h)) - 1|` is at most
`13 * h ^ (-1/2) * exp (-π² / h)`. -/
theorem abs_sinc_poisson_sub_one_le {h lam : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hlam : 0 < lam) :
    |lam * h * (∑' j : ℤ, Real.exp ((j : ℝ) * h) *
      Real.exp (-lam * Real.exp ((j : ℝ) * h))) - 1| ≤
      13 * h ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi ^ 2 / h) := by
  let σ : ℝ := Real.log lam
  have hpoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (continuous_sincPoissonFn h σ) one_lt_two (isBigO_sincPoissonFn hh0 σ)
    (summable_fourier_sincPoissonFn hh0 hh1 σ) 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hpoisson
  have hlhs_eq :
      ∑' n : ℤ, sincPoissonFn h σ (n : ℝ) =
      ((lam * h * (∑' j : ℤ, Real.exp ((j : ℝ) * h) *
        Real.exp (-lam * Real.exp ((j : ℝ) * h))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_tsum, ← tsum_mul_left]
    congr 1 with j
    rw [sincPoissonFn, ← Complex.ofReal_mul]; congr 1
    have hshift := gumbelPhi_shift lam ((j : ℝ) * h) hlam
    dsimp only [σ]; rw [mul_comm h (j : ℝ), ← hshift]; ring
  have hzero : 𝓕 (sincPoissonFn h σ) (0 : ℝ) = 1 := by
    rw [fourier_sincPoissonFn hh0 σ 0]; simp [Complex.Gamma_one]
  have hsplit := tsum_int_fourier_sub_one (summable_fourier_sincPoissonFn hh0 hh1 σ)
    (by simpa using hzero)
  have hdiff_norm :
      |lam * h * (∑' j : ℤ, Real.exp ((j : ℝ) * h) *
        Real.exp (-lam * Real.exp ((j : ℝ) * h))) - 1| =
      ‖∑' k : ℕ, (𝓕 (sincPoissonFn h σ) (((k + 1 : ℕ) : ℤ) : ℝ) +
        𝓕 (sincPoissonFn h σ) ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ))‖ := by
    rw [← hsplit, ← hpoisson, hlhs_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hdiff_norm]
  let ρ : ℝ := Real.exp (-Real.pi ^ 2 / h)
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_le : ρ ≤ 0.000055 := by
    have hdiv : -Real.pi ^ 2 / h ≤ -Real.pi ^ 2 := by
      rw [div_le_iff₀ hh0]; nlinarith [sq_pos_of_pos Real.pi_pos]
    exact (Real.exp_le_exp.mpr hdiv).trans exp_neg_pi_sq_le
  have hterm_le : ∀ k : ℕ,
      ‖𝓕 (sincPoissonFn h σ) (((k + 1 : ℕ) : ℤ) : ℝ) +
        𝓕 (sincPoissonFn h σ) ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ)‖ ≤
      2 * (4.0008 * Real.pi ^ 2 / h) ^ (1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) * ρ ^ (k + 1)) := by
    intro k
    have hp : ‖𝓕 (sincPoissonFn h σ) (((k + 1 : ℕ) : ℤ) : ℝ)‖ ≤
        (4.0008 * Real.pi ^ 2 / h) ^ (1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) * ρ ^ (k + 1)) := by
      simpa [ρ] using norm_fourier_sincPoissonFn_le_geom hh0 hh1 σ k 1 (by decide)
    have hm : ‖𝓕 (sincPoissonFn h σ) ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ)‖ ≤
        (4.0008 * Real.pi ^ 2 / h) ^ (1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) * ρ ^ (k + 1)) := by
      simpa [ρ, neg_mul] using norm_fourier_sincPoissonFn_le_geom hh0 hh1 σ k (-1) (by decide)
    linarith [norm_add_le (𝓕 (sincPoissonFn h σ) (((k + 1 : ℕ) : ℤ) : ℝ))
      (𝓕 (sincPoissonFn h σ) ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ))]
  have hsum_kρ : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ρ ^ (k + 1)) (ρ / (1 - ρ) ^ 2) := by
    have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (show ‖ρ‖ < 1 by
      rw [Real.norm_of_nonneg hρ_pos.le]; linarith)).mul_left ρ
    have hgeom := (hasSum_geometric_of_lt_one hρ_pos.le (by linarith : ρ < 1)).mul_left ρ
    have h3 : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ρ ^ (k + 1)) =
        fun k : ℕ ↦ ρ * ((k : ℝ) * ρ ^ k) + ρ * ρ ^ k := by ext k; push_cast; ring
    rw [h3]; convert h1.add hgeom using 1
    have hne : 1 - ρ ≠ 0 := by linarith
    field_simp; ring
  have hsum_dom := hsum_kρ.summable.mul_left (2 * (4.0008 * Real.pi ^ 2 / h) ^ (1 / 2 : ℝ))
  have hnorm_tsum :
      ‖∑' k : ℕ, (𝓕 (sincPoissonFn h σ) (((k + 1 : ℕ) : ℤ) : ℝ) +
        𝓕 (sincPoissonFn h σ) ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ))‖ ≤
      2 * (4.0008 * Real.pi ^ 2 / h) ^ (1 / 2 : ℝ) * (ρ / (1 - ρ) ^ 2) := by
    have hsub := hsum_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    refine (norm_tsum_le_tsum_norm hsub).trans ?_
    have h2 := Summable.tsum_le_tsum hterm_le hsub hsum_dom
    rwa [tsum_mul_left, hsum_kρ.tsum_eq] at h2
  refine hnorm_tsum.trans ?_
  have hrpow_split : (4.0008 * Real.pi ^ 2 / h) ^ (1 / 2 : ℝ) =
      (4.0008 : ℝ) ^ (1 / 2 : ℝ) * Real.pi * h ^ (-(1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hh0.le),
      Real.mul_rpow (by norm_num) (sq_nonneg _), Real.inv_rpow hh0.le, ← Real.rpow_neg hh0.le,
      show (Real.pi ^ 2) ^ (1 / 2 : ℝ) = Real.pi by
        rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; norm_num]
  rw [hrpow_split]
  have h40008 : (4.0008 : ℝ) ^ (1 / 2 : ℝ) ≤ 2.0002 := by
    have hsq1 : ((4.0008 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 4.0008 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4.0008) (1 / 2 : ℝ)]
  have hρ_div : ρ / (1 - ρ) ^ 2 ≤ (1 / 0.9998) * ρ := by
    rw [div_eq_mul_inv, mul_comm ρ, ← one_div]
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by norm_num) (by nlinarith : (0.9998 : ℝ) ≤ (1 - ρ) ^ 2)) hρ_pos.le
  have hconst : 2 * ((4.0008 : ℝ) ^ (1 / 2 : ℝ) * Real.pi) * (1 / 0.9998) ≤ 13 := by
    have hprod1 := mul_le_mul h40008 Real.pi_lt_d4.le Real.pi_pos.le (by norm_num)
    linarith
  calc 2 * ((4.0008 : ℝ) ^ (1 / 2 : ℝ) * Real.pi * h ^ (-(1 / 2 : ℝ))) * (ρ / (1 - ρ) ^ 2)
      ≤ 2 * ((4.0008 : ℝ) ^ (1 / 2 : ℝ) * Real.pi * h ^ (-(1 / 2 : ℝ))) * ((1 / 0.9998) * ρ) :=
        mul_le_mul_of_nonneg_left hρ_div (by positivity)
    _ = (2 * ((4.0008 : ℝ) ^ (1 / 2 : ℝ) * Real.pi) * (1 / 0.9998)) *
          (h ^ (-(1 / 2 : ℝ)) * ρ) := by ring
    _ ≤ 13 * (h ^ (-(1 / 2 : ℝ)) * ρ) := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = 13 * h ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi ^ 2 / h) := by ring

end PoissonStep

/-! ### 5. Step 2: Two-Sided Truncation Bounds -/

section TruncationStep

private lemma sinc_lower_tail_le {h lam : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (M : ℕ)
    (hlam : 0 < lam) :
    h * (∑' k : ℕ, lam * Real.exp (-((M + 1 + k : ℕ) : ℝ) * h) *
      Real.exp (-lam * Real.exp (-((M + 1 + k : ℕ) : ℝ) * h))) ≤
      2 * lam * Real.exp (-((M + 1 : ℕ) : ℝ) * h) := by
  have hgeom : HasSum (fun k : ℕ ↦ (Real.exp (-h)) ^ k) (1 / (1 - Real.exp (-h))) := by
    simpa [one_div] using hasSum_geometric_of_lt_one (Real.exp_pos (-h)).le
      (Real.exp_lt_one_iff.mpr (by linarith))
  have hdom : ∀ k : ℕ,
      lam * Real.exp (-((M + 1 + k : ℕ) : ℝ) * h) *
        Real.exp (-lam * Real.exp (-((M + 1 + k : ℕ) : ℝ) * h)) ≤
      (lam * Real.exp (-((M + 1 : ℕ) : ℝ) * h)) * (Real.exp (-h)) ^ k := by
    intro k
    have hexp_le1 : Real.exp (-lam * Real.exp (-((M + 1 + k : ℕ) : ℝ) * h)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ lam * Real.exp (-((M + 1 + k : ℕ) : ℝ) * h) := by positivity
        linarith)
    have hsplit : Real.exp (-((M + 1 + k : ℕ) : ℝ) * h) =
        Real.exp (-((M + 1 : ℕ) : ℝ) * h) * (Real.exp (-h)) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    calc lam * Real.exp (-((M + 1 + k : ℕ) : ℝ) * h) *
          Real.exp (-lam * Real.exp (-((M + 1 + k : ℕ) : ℝ) * h))
        ≤ lam * Real.exp (-((M + 1 + k : ℕ) : ℝ) * h) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
      _ = (lam * Real.exp (-((M + 1 : ℕ) : ℝ) * h)) * (Real.exp (-h)) ^ k := by
          rw [mul_one, hsplit]; ring
  have hsum_dom := hgeom.summable.mul_left (lam * Real.exp (-((M + 1 : ℕ) : ℝ) * h))
  have hsum_lhs := hsum_dom.of_nonneg_of_le (fun _ ↦ by positivity) hdom
  have htsum_le := Summable.tsum_le_tsum hdom hsum_lhs hsum_dom
  rw [tsum_mul_left, hgeom.tsum_eq] at htsum_le
  have hfac : h / (1 - Real.exp (-h)) ≤ 2 := by
    have hden_pos : 0 < 1 - Real.exp (-h) := by
      linarith [Real.exp_lt_one_iff.mpr (show -h < 0 by linarith)]
    rw [div_le_iff₀ hden_pos]
    have h2 : 1 + h ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
    have h1 : Real.exp (-h) * Real.exp h = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-h)]
  calc h * (∑' k : ℕ, lam * Real.exp (-((M + 1 + k : ℕ) : ℝ) * h) *
        Real.exp (-lam * Real.exp (-((M + 1 + k : ℕ) : ℝ) * h)))
      ≤ h * ((lam * Real.exp (-((M + 1 : ℕ) : ℝ) * h)) * (1 / (1 - Real.exp (-h)))) :=
        mul_le_mul_of_nonneg_left htsum_le hh0.le
    _ = (h / (1 - Real.exp (-h))) * (lam * Real.exp (-((M + 1 : ℕ) : ℝ) * h)) := by ring
    _ ≤ 2 * (lam * Real.exp (-((M + 1 : ℕ) : ℝ) * h)) :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = 2 * lam * Real.exp (-((M + 1 : ℕ) : ℝ) * h) := by ring

private lemma antitoneOn_mul_exp_neg_Ici_one :
    AntitoneOn (fun u : ℝ ↦ u * Real.exp (-u)) (Set.Ici 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
    (differentiable_id.mul (Real.differentiable_exp.comp differentiable_neg)).differentiableOn
    fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  have hd : HasDerivAt (fun u : ℝ ↦ u * Real.exp (-u)) ((1 - x) * Real.exp (-x)) x := by
    have h : HasDerivAt (fun u : ℝ ↦ u * Real.exp (-u))
        (1 * Real.exp (-x) + x * (Real.exp (-x) * -1)) x :=
      (hasDerivAt_id x).mul (hasDerivAt_neg x).exp
    rwa [show (1 : ℝ) * Real.exp (-x) + x * (Real.exp (-x) * -1) =
      (1 - x) * Real.exp (-x) by ring] at h
  rw [hd.deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le

private lemma antitoneOn_linear_exp_neg_Ici_one {h : ℝ} (hh0 : 0 < h) :
    AntitoneOn (fun x : ℝ ↦ (h * x + 1) * Real.exp (-x)) (Set.Ici 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (((continuous_const.mul continuous_id).add continuous_const).mul
      (Real.continuous_exp.comp continuous_neg)).continuousOn
    ((((differentiable_const h).mul differentiable_id).add (differentiable_const 1)).mul
      (Real.differentiable_exp.comp differentiable_neg)).differentiableOn fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  have hd : HasDerivAt (fun u : ℝ ↦ (h * u + 1) * Real.exp (-u))
      ((h - h * x - 1) * Real.exp (-x)) x := by
    have h1 : HasDerivAt (fun u : ℝ ↦ h * u + 1) h x := by
      simpa using ((hasDerivAt_id x).const_mul h).add_const (1 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ (h * u + 1) * Real.exp (-u))
        (h * Real.exp (-x) + (h * x + 1) * (Real.exp (-x) * -1)) x :=
      h1.mul (hasDerivAt_neg x).exp
    rwa [show h * Real.exp (-x) + (h * x + 1) * (Real.exp (-x) * -1) =
      (h - h * x - 1) * Real.exp (-x) by ring] at h2
  rw [hd.deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_pos _).le

private lemma sinc_upper_tail_le {h lam : ℝ} (hh0 : 0 < h) (N : ℕ) (hlam : 1 ≤ lam) :
    h * (∑' k : ℕ, lam * Real.exp (((N + 1 + k : ℕ) : ℝ) * h) *
      Real.exp (-lam * Real.exp (((N + 1 + k : ℕ) : ℝ) * h))) ≤
      (h * Real.exp (((N + 1 : ℕ) : ℝ) * h) + 1) *
        Real.exp (-Real.exp (((N + 1 : ℕ) : ℝ) * h)) := by
  let X : ℝ := Real.exp (((N + 1 : ℕ) : ℝ) * h)
  let xstar : ℝ := lam * X
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have hxstar_ge_X : X ≤ xstar := by dsimp only [xstar]; nlinarith
  have hxstar1 : 1 ≤ xstar := hX1.trans hxstar_ge_X
  have hxstar_pos : 0 < xstar := by linarith
  let G : ℝ → ℝ := fun s ↦ xstar * Real.exp (s * h) * Real.exp (-xstar * Real.exp (s * h))
  have hG_anti : AntitoneOn G (Set.Ici 0) := by
    intro s hs t ht hst
    have hu1 : 1 ≤ xstar * Real.exp (s * h) := by
      have := Real.one_le_exp (mul_nonneg hs hh0.le); nlinarith
    have hu2 : xstar * Real.exp (s * h) ≤ xstar * Real.exp (t * h) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst hh0.le))
        hxstar_pos.le
    simpa [G, neg_mul] using antitoneOn_mul_exp_neg_Ici_one hu1 (hu1.trans hu2) hu2
  have hG_int_eq : h * ∫ s in Set.Ioi (0 : ℝ), G s = Real.exp (-xstar) := by
    have h1 := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ xstar * Real.exp u * Real.exp (-xstar * Real.exp u)) 0 hh0
    simp only [mul_zero, smul_eq_mul] at h1
    have h2 : ∫ s in Set.Ioi (0 : ℝ), G s =
        h⁻¹ * ∫ u in Set.Ioi (0 : ℝ), xstar * Real.exp u * Real.exp (-xstar * Real.exp u) := by
      rw [← h1]; congr 1 with s; dsimp only [G]; rw [mul_comm s h]
    rw [h2, mul_inv_cancel_left₀ hh0.ne']
    have h3 := MeasureTheory.integral_comp_exp_Ioi (fun y : ℝ ↦ xstar * Real.exp (-xstar * y)) 0
    simp only [Real.exp_zero, smul_eq_mul] at h3
    have h4 : ∫ u in Set.Ioi (0 : ℝ), xstar * Real.exp u * Real.exp (-xstar * Real.exp u) =
        ∫ y in Set.Ioi (1 : ℝ), xstar * Real.exp (-xstar * y) := by
      rw [← h3]; congr 1 with u; ring
    rw [h4, integral_const_mul]
    have h5 := MeasureTheory.integral_comp_mul_left_Ioi (fun v : ℝ ↦ Real.exp (-v)) 1 hxstar_pos
    simp only [mul_one, smul_eq_mul, ← neg_mul] at h5
    rw [h5, mul_inv_cancel_left₀ hxstar_pos.ne']
    exact integral_exp_neg_Ioi xstar
  have hG_integrable : IntegrableOn G (Set.Ioi 0) := by
    have hbase : IntegrableOn (fun y : ℝ ↦ xstar * Real.exp (-xstar * y)) (Set.Ioi 1) := by
      have h1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-(xstar * y))) (Set.Ioi 1) :=
        (integrableOn_Ioi_comp_mul_left_iff (fun v : ℝ ↦ Real.exp (-v)) 1 hxstar_pos).mpr
          (by simpa [mul_one] using integrableOn_exp_neg_Ioi xstar)
      have h2 : IntegrableOn (fun y : ℝ ↦ xstar * Real.exp (-(xstar * y))) (Set.Ioi 1) :=
        h1.const_mul xstar
      simpa [neg_mul] using h2
    have hce := (MeasureTheory.integrableOn_comp_exp_Ioi
      (fun y : ℝ ↦ xstar * Real.exp (-xstar * y)) 0).mpr (by simpa [Real.exp_zero] using hbase)
    have hmul := (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ xstar * Real.exp u * Real.exp (-xstar * Real.exp u)) 0 hh0).mpr
      (by simpa [mul_zero, smul_eq_mul, mul_assoc, mul_left_comm] using hce)
    simpa [G, mul_comm _ h] using hmul
  have hG_nn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ G s := fun _ _ ↦ by dsimp only [G]; positivity
  have hsum_G := hG_anti.summable_of_integrableOn_Ioi_zero hG_integrable hG_nn
  have hshift_le : ∑' k : ℕ, G ((k : ℝ) + 1) ≤ ∫ s in Set.Ioi (0 : ℝ), G s := by
    simpa [Nat.cast_add, Nat.cast_one] using hG_anti.tsum_add_one_le_integral hG_integrable hG_nn
  have hterm_eq : ∀ k : ℕ,
      lam * Real.exp (((N + 1 + k : ℕ) : ℝ) * h) *
        Real.exp (-lam * Real.exp (((N + 1 + k : ℕ) : ℝ) * h)) = G (k : ℝ) := by
    intro k
    dsimp only [G, xstar, X]
    have hexp : Real.exp (((N + 1 + k : ℕ) : ℝ) * h) =
        Real.exp (((N + 1 : ℕ) : ℝ) * h) * Real.exp ((k : ℝ) * h) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring_nf
  simp_rw [hterm_eq]
  rw [hsum_G.tsum_eq_zero_add]
  have hG0 : G 0 = xstar * Real.exp (-xstar) := by dsimp only [G]; simp
  calc h * (G (0 : ℕ) + ∑' k : ℕ, G ((k + 1 : ℕ) : ℝ))
      = h * G 0 + h * ∑' k : ℕ, G ((k : ℝ) + 1) := by simp [mul_add]
    _ ≤ h * (xstar * Real.exp (-xstar)) + h * ∫ s in Set.Ioi (0 : ℝ), G s := by rw [hG0]; gcongr
    _ = (h * xstar + 1) * Real.exp (-xstar) := by rw [hG_int_eq]; ring
    _ ≤ (h * X + 1) * Real.exp (-X) := antitoneOn_linear_exp_neg_Ici_one hh0 hX1 hxstar1 hxstar_ge_X

private lemma tsum_int_eq_sum_Icc_add_tails {f : ℤ → ℝ} (hf : Summable f) (M N : ℕ) :
    ∑' j : ℤ, f j =
      (∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), f j) +
      (∑' k : ℕ, f (-((M + 1 + k : ℕ) : ℤ))) +
      (∑' k : ℕ, f (((N + 1 + k : ℕ) : ℤ))) := by
  have hpos : Summable (fun n : ℕ ↦ f (n : ℤ)) := (summable_int_iff_summable_nat_and_neg.mp hf).1
  have hneg : Summable (fun n : ℕ ↦ f (-((n + 1 : ℕ) : ℤ))) :=
    (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hf).2
  have hint := tsum_int_eq_zero_add_tsum_pnat hf
  have hp1 : ∑' n : ℕ+, f (n : ℤ) = ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) :=
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f (n : ℤ))
  have hp2 : ∑' n : ℕ+, f (-(n : ℤ)) = ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) :=
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f (-(n : ℤ)))
  rw [hp1, hp2] at hint
  have hpos_full : f 0 + ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) = ∑' n : ℕ, f (n : ℤ) := by
    rw [hpos.tsum_eq_zero_add]; simp
  have hpos_tsum : ∑' n : ℕ, f (n : ℤ) =
      (∑ n ∈ Finset.range (N + 1), f (n : ℤ)) + ∑' k : ℕ, f (((N + 1 + k : ℕ) : ℤ)) := by
    have h := (hpos.sum_add_tsum_nat_add (N + 1)).symm
    have htail : ∑' k : ℕ, f (((k + (N + 1) : ℕ) : ℤ)) = ∑' k : ℕ, f (((N + 1 + k : ℕ) : ℤ)) := by
      congr 1 with k; ring_nf
    rwa [htail] at h
  have hneg_tsum : ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) =
      (∑ n ∈ Finset.range M, f (-((n + 1 : ℕ) : ℤ))) + ∑' k : ℕ, f (-((M + 1 + k : ℕ) : ℤ)) := by
    have h := (hneg.sum_add_tsum_nat_add M).symm
    have htail : ∑' k : ℕ, f (-((k + M + 1 : ℕ) : ℤ)) = ∑' k : ℕ, f (-((M + 1 + k : ℕ) : ℤ)) := by
      congr 1 with k; ring_nf
    rwa [htail] at h
  have hIcc : ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), f j =
      (∑ n ∈ Finset.range (N + 1), f (n : ℤ)) +
      (∑ n ∈ Finset.range M, f (-((n + 1 : ℕ) : ℤ))) := by
    have hdisj : Disjoint
        (Finset.image (fun n : ℕ ↦ (n : ℤ)) (Finset.range (N + 1)))
        (Finset.image (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ)) (Finset.range M)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, _, hb⟩; omega
    have hunion : Finset.Icc (-(M : ℤ)) (N : ℤ) =
        (Finset.image (fun n : ℕ ↦ (n : ℤ)) (Finset.range (N + 1))) ∪
        (Finset.image (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ)) (Finset.range M)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨hlo, hhi⟩
        by_cases hj : 0 ≤ j
        · exact Or.inl ⟨j.toNat, by omega, by omega⟩
        · exact Or.inr ⟨(-j - 1).toNat, by omega, by omega⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> omega
    rw [hunion, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h ↦ by omega),
      Finset.sum_image (fun a _ b _ h ↦ by omega)]
  linarith

/-- **Step 2 (Upper truncation bound)**: for `0 < h ≤ 1`, `M N : ℕ`, `0 < T`, `1 ≤ lam`:
`0 ≤ lam * ((1 - exp (-T * lam)) * sincExpSum h M N lam) ≤ 1 + 13 * h ^ (-1/2) * exp (-π² / h)`. -/
theorem sincApproxInv_truncation_upper {h T lam : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (M N : ℕ) (hT : 0 < T) (hlam : 1 ≤ lam) :
    0 ≤ lam * ((1 - Real.exp (-T * lam)) * sincExpSum h M N lam) ∧
      lam * ((1 - Real.exp (-T * lam)) * sincExpSum h M N lam) ≤
        1 + 13 * h ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi ^ 2 / h) := by
  have hlam_pos : 0 < lam := by linarith
  have hwin_le :
      ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
        Real.exp ((j : ℝ) * h) * Real.exp (-lam * Real.exp ((j : ℝ) * h)) ≤
      ∑' j : ℤ, Real.exp ((j : ℝ) * h) * Real.exp (-lam * Real.exp ((j : ℝ) * h)) :=
    (summable_sincExpTerm hh0 hlam_pos).sum_le_tsum _ (fun _ _ ↦ by positivity)
  have hpois := (abs_le.mp (abs_sinc_poisson_sub_one_le hh0 hh1 hlam_pos)).2
  have hs_nn : 0 ≤ sincExpSum h M N lam :=
    mul_nonneg hh0.le (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hcut_nn : 0 ≤ 1 - Real.exp (-T * lam) := by
    linarith [Real.exp_le_one_iff.mpr (show -T * lam ≤ 0 by nlinarith)]
  have hcut_le : 1 - Real.exp (-T * lam) ≤ 1 := by linarith [Real.exp_pos (-T * lam)]
  refine ⟨by positivity, ?_⟩
  calc lam * ((1 - Real.exp (-T * lam)) * sincExpSum h M N lam)
      ≤ lam * (1 * sincExpSum h M N lam) := by gcongr
    _ = lam * h * ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
          Real.exp ((j : ℝ) * h) * Real.exp (-lam * Real.exp ((j : ℝ) * h)) := by
        rw [one_mul, sincExpSum_apply]; ring
    _ ≤ lam * h * ∑' j : ℤ, Real.exp ((j : ℝ) * h) *
          Real.exp (-lam * Real.exp ((j : ℝ) * h)) :=
        mul_le_mul_of_nonneg_left hwin_le (by positivity)
    _ ≤ 1 + 13 * h ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi ^ 2 / h) := by linarith

/-- **Step 2 (Lower truncation bound)**: for `0 < h ≤ 1`, `M N : ℕ`, `0 < T`, `1 ≤ lam ≤ Λ`,
with `ρ = 13 * h ^ (-1/2) * exp (-π² / h)` and `X = exp ((N + 1) * h)`:
`1 - ρ - 2 * Λ * exp (-(M + 1) * h) - (h * X + 1) * exp (-X) - (1 + ρ) * exp (-T) ≤ lam * r lam`. -/
theorem sincApproxInv_truncation_lower {h T Λ lam : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (M N : ℕ) (hT : 0 < T) (hlam1 : 1 ≤ lam) (hlamΛ : lam ≤ Λ) :
    let ρ := 13 * h ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi ^ 2 / h)
    let X := Real.exp (((N + 1 : ℕ) : ℝ) * h)
    1 - ρ - 2 * Λ * Real.exp (-((M + 1 : ℕ) : ℝ) * h) - (h * X + 1) * Real.exp (-X) -
        (1 + ρ) * Real.exp (-T) ≤
      lam * ((1 - Real.exp (-T * lam)) * sincExpSum h M N lam) := by
  intro ρ X
  have hlam_pos : 0 < lam := by linarith
  have hsplit := tsum_int_eq_sum_Icc_add_tails
    ((summable_sincExpTerm hh0 hlam_pos).mul_left lam) M N
  have hpois := abs_le.mp (abs_sinc_poisson_sub_one_le hh0 hh1 hlam_pos)
  have hfull_eq :
      h * ∑' j : ℤ, lam * (Real.exp ((j : ℝ) * h) * Real.exp (-lam * Real.exp ((j : ℝ) * h))) =
      lam * h * ∑' j : ℤ, Real.exp ((j : ℝ) * h) * Real.exp (-lam * Real.exp ((j : ℝ) * h)) := by
    rw [tsum_mul_left]; ring
  have hwin_eq :
      h * ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
        lam * (Real.exp ((j : ℝ) * h) * Real.exp (-lam * Real.exp ((j : ℝ) * h))) =
      lam * sincExpSum h M N lam := by rw [sincExpSum_apply, ← Finset.mul_sum]; ring
  have hlow' :
      h * ∑' k : ℕ, lam * (Real.exp (((-((M + 1 + k : ℕ) : ℤ) : ℤ) : ℝ) * h) *
        Real.exp (-lam * Real.exp (((-((M + 1 + k : ℕ) : ℤ) : ℤ) : ℝ) * h))) ≤
      2 * Λ * Real.exp (-((M + 1 : ℕ) : ℝ) * h) := by
    have heq : ∀ k : ℕ,
        lam * (Real.exp (((-((M + 1 + k : ℕ) : ℤ) : ℤ) : ℝ) * h) *
          Real.exp (-lam * Real.exp (((-((M + 1 + k : ℕ) : ℤ) : ℤ) : ℝ) * h))) =
        lam * Real.exp (-((M + 1 + k : ℕ) : ℝ) * h) *
          Real.exp (-lam * Real.exp (-((M + 1 + k : ℕ) : ℝ) * h)) := fun k ↦ by simp [mul_assoc]
    simp_rw [heq]; exact (sinc_lower_tail_le hh0 hh1 M hlam_pos).trans (by gcongr)
  have hup' :
      h * ∑' k : ℕ, lam * (Real.exp ((((N + 1 + k : ℕ) : ℤ) : ℝ) * h) *
        Real.exp (-lam * Real.exp ((((N + 1 + k : ℕ) : ℤ) : ℝ) * h))) ≤
      (h * X + 1) * Real.exp (-X) := by
    have heq : ∀ k : ℕ,
        lam * (Real.exp ((((N + 1 + k : ℕ) : ℤ) : ℝ) * h) *
          Real.exp (-lam * Real.exp ((((N + 1 + k : ℕ) : ℤ) : ℝ) * h))) =
        lam * Real.exp (((N + 1 + k : ℕ) : ℝ) * h) *
          Real.exp (-lam * Real.exp (((N + 1 + k : ℕ) : ℝ) * h)) := fun k ↦ by simp [mul_assoc]
    simp_rw [heq]; exact sinc_upper_tail_le hh0 N hlam1
  have hlam_s_ge : 1 - ρ - 2 * Λ * Real.exp (-((M + 1 : ℕ) : ℝ) * h) -
      (h * X + 1) * Real.exp (-X) ≤ lam * sincExpSum h M N lam := by
    have hmul_split := congr_arg (fun z : ℝ ↦ h * z) hsplit
    rw [mul_add, mul_add, hfull_eq, hwin_eq] at hmul_split; linarith
  have hlam_s_le : lam * sincExpSum h M N lam ≤ 1 + ρ := by
    have hwin_le := (summable_sincExpTerm hh0 hlam_pos).sum_le_tsum
      (Finset.Icc (-(M : ℤ)) (N : ℤ)) (fun _ _ ↦ by positivity)
    calc lam * sincExpSum h M N lam
        = lam * h * ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
            Real.exp ((j : ℝ) * h) * Real.exp (-lam * Real.exp ((j : ℝ) * h)) := by
          rw [sincExpSum_apply]; ring
      _ ≤ lam * h * ∑' j : ℤ, Real.exp ((j : ℝ) * h) *
            Real.exp (-lam * Real.exp ((j : ℝ) * h)) :=
          mul_le_mul_of_nonneg_left hwin_le (by positivity)
      _ ≤ 1 + ρ := by linarith [hpois.2]
  have hcut : (lam * sincExpSum h M N lam) * Real.exp (-T * lam) ≤ (1 + ρ) * Real.exp (-T) := by
    have hs_nn : 0 ≤ sincExpSum h M N lam :=
      mul_nonneg hh0.le (Finset.sum_nonneg fun _ _ ↦ by positivity)
    exact mul_le_mul hlam_s_le (Real.exp_le_exp.mpr (by nlinarith))
      (Real.exp_pos _).le (by linarith)
  rw [show lam * ((1 - Real.exp (-T * lam)) * sincExpSum h M N lam) =
    lam * sincExpSum h M N lam - (lam * sincExpSum h M N lam) * Real.exp (-T * lam) by ring]
  linarith

end TruncationStep

/-! ### 6. Step 3: Parameter Choice, Main Theorem, and Complexity Bounds -/

section MainSincTheorem

private lemma mul_log_inv_le_point37 {δ₀ : ℝ} (hδ0 : 0 < δ₀) :
    δ₀ * Real.log (1 / δ₀) ≤ 0.37 := by
  have h := Real.add_one_le_exp (Real.log (1 / δ₀) - 1)
  rw [sub_add_cancel, Real.exp_sub, Real.exp_log (one_div_pos.mpr hδ0)] at h
  have h1 := mul_le_mul_of_nonneg_left h hδ0.le
  rw [show δ₀ * (1 / δ₀ / Real.exp 1) = (Real.exp 1)⁻¹ by field_simp] at h1
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2.71)
    (show (2.71 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9])
  linarith

private lemma sinc_poisson_err_le {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1) :
    13 * (sincStep δ₀) ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi ^ 2 / sincStep δ₀) ≤
      0.001 * δ₀ := by
  have ⟨hh0, _⟩ := sincStep_pos_and_le_one hδ0 hδ1
  have hlog_nn : 0 ≤ Real.log (1 / δ₀) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hexp_eq : Real.exp (-Real.pi ^ 2 / sincStep δ₀) = Real.exp (-Real.pi ^ 2) * δ₀ ^ 2 := by
    rw [sincStep_def]
    have harg : -Real.pi ^ 2 / (Real.pi ^ 2 / (Real.pi ^ 2 + 2 * Real.log (1 / δ₀))) =
        -Real.pi ^ 2 + (-2 * Real.log (1 / δ₀)) := by
      have hne : Real.pi ^ 2 ≠ 0 := by positivity
      field_simp; ring
    rw [harg, Real.exp_add]; congr 1
    rw [one_div, Real.log_inv, show -2 * -Real.log δ₀ = ((2 : ℕ) : ℝ) * Real.log δ₀ by
      push_cast; ring, ← Real.log_pow, Real.exp_log (by positivity)]
  have hpi2_gt : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4]
  have hinv_h_le : (sincStep δ₀)⁻¹ ≤ 1 + 0.21 * Real.log (1 / δ₀) := by
    rw [inv_sincStep]
    have hcoeff : 2 / Real.pi ^ 2 ≤ 0.21 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    nlinarith
  have hδ2_log : δ₀ ^ 2 * Real.log (1 / δ₀) ≤ 0.37 := by
    calc δ₀ ^ 2 * Real.log (1 / δ₀) = δ₀ * (δ₀ * Real.log (1 / δ₀)) := by ring
      _ ≤ 1 * 0.37 := mul_le_mul hδ1 (mul_log_inv_le_point37 hδ0) (by positivity) zero_le_one
      _ = 0.37 := one_mul _
  have hsq_bound : δ₀ ^ 2 * (sincStep δ₀)⁻¹ ≤ 1.1 := by
    calc δ₀ ^ 2 * (sincStep δ₀)⁻¹ ≤ δ₀ ^ 2 * (1 + 0.21 * Real.log (1 / δ₀)) :=
          mul_le_mul_of_nonneg_left hinv_h_le (sq_nonneg δ₀)
      _ = δ₀ ^ 2 + 0.21 * (δ₀ ^ 2 * Real.log (1 / δ₀)) := by ring
      _ ≤ 1.1 := by nlinarith
  have hδ_rpow_le : δ₀ * (sincStep δ₀) ^ (-(1 / 2 : ℝ)) ≤ 1.1 := by
    have h1 : (δ₀ * (sincStep δ₀) ^ (-(1 / 2 : ℝ))) ^ 2 = δ₀ ^ 2 * (sincStep δ₀)⁻¹ := by
      rw [mul_pow, ← Real.rpow_natCast ((sincStep δ₀) ^ (-(1 / 2 : ℝ))) 2,
        ← Real.rpow_mul hh0.le]
      rw [show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    nlinarith [mul_nonneg hδ0.le (Real.rpow_nonneg hh0.le (-(1 / 2 : ℝ)))]
  rw [hexp_eq]
  calc 13 * (sincStep δ₀) ^ (-(1 / 2 : ℝ)) * (Real.exp (-Real.pi ^ 2) * δ₀ ^ 2)
      = 13 * Real.exp (-Real.pi ^ 2) * (δ₀ * (sincStep δ₀) ^ (-(1 / 2 : ℝ))) * δ₀ := by ring
    _ ≤ 13 * 0.000055 * 1.1 * δ₀ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith [exp_neg_pi_sq_le]) hδ_rpow_le (by positivity) (by norm_num))
          hδ0.le
    _ ≤ 0.001 * δ₀ := by nlinarith

/-- **Main Sinc-Quadrature Theorem**: for `0 < δ₀ ≤ 1` and `1 ≤ Λ`, the damped sinc-quadrature
exponential sum `sincApproxInv δ₀ Λ` satisfies `IsBandApproxInv δ₀ (Λ : WithTop ℝ)`. -/
theorem isBandApproxInv_sincApproxInv {δ₀ Λ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hΛ : 1 ≤ Λ) :
    IsBandApproxInv δ₀ (Λ : WithTop ℝ) (sincApproxInv δ₀ Λ) := by
  have ⟨hh0, hh1⟩ := sincStep_pos_and_le_one hδ0 hδ1
  have hT_pos : 0 < sincCutoffTime δ₀ := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hρ_le := sinc_poisson_err_le hδ0 hδ1
  have hupper_all : ∀ lam : ℝ, 1 ≤ lam →
      0 ≤ lam * sincApproxInv δ₀ Λ lam ∧ lam * sincApproxInv δ₀ Λ lam ≤ 1 + δ₀ := by
    intro lam hlam
    obtain ⟨h0, h1⟩ := sincApproxInv_truncation_upper hh0 hh1
      (sincLowerIndex δ₀ Λ) (sincUpperIndex δ₀) hT_pos hlam
    exact ⟨h0, h1.trans (by linarith)⟩
  refine ⟨sincApproxInv_zero δ₀ Λ, fun lam hlam1 hlamΛ_top ↦ ?_, hupper_all⟩
  have hlamΛ : lam ≤ Λ := WithTop.coe_le_coe.mp hlamΛ_top
  obtain ⟨_, hup⟩ := sincApproxInv_truncation_upper hh0 hh1
    (sincLowerIndex δ₀ Λ) (sincUpperIndex δ₀) hT_pos hlam1
  have hlow := sincApproxInv_truncation_lower hh0 hh1
    (sincLowerIndex δ₀ Λ) (sincUpperIndex δ₀) hT_pos hlam1 hlamΛ
  dsimp only at hlow
  have hM_ge : Real.log (8 * Λ / δ₀) ≤ ((sincLowerIndex δ₀ Λ + 1 : ℕ) : ℝ) * sincStep δ₀ := by
    rw [sincLowerIndex_add_one hδ0 hδ1 hΛ]; exact (div_le_iff₀ hh0).mp (Nat.le_ceil _)
  have hterm2 :
      2 * Λ * Real.exp (-((sincLowerIndex δ₀ Λ + 1 : ℕ) : ℝ) * sincStep δ₀) ≤ δ₀ / 4 := by
    have hexp_le :
        Real.exp (-((sincLowerIndex δ₀ Λ + 1 : ℕ) : ℝ) * sincStep δ₀) ≤ δ₀ / (8 * Λ) := by
      calc Real.exp (-((sincLowerIndex δ₀ Λ + 1 : ℕ) : ℝ) * sincStep δ₀)
          ≤ Real.exp (-Real.log (8 * Λ / δ₀)) := Real.exp_le_exp.mpr (by linarith)
        _ = (8 * Λ / δ₀)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ₀ / (8 * Λ) := by field_simp
    calc 2 * Λ * Real.exp (-((sincLowerIndex δ₀ Λ + 1 : ℕ) : ℝ) * sincStep δ₀)
        ≤ 2 * Λ * (δ₀ / (8 * Λ)) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = δ₀ / 4 := by field_simp; ring
  let h : ℝ := sincStep δ₀
  let L' : ℝ := Real.log (8 / (h * δ₀))
  let X : ℝ := Real.exp (((sincUpperIndex δ₀ + 1 : ℕ) : ℝ) * h)
  have hL'_gt2 : 2 < L' := two_lt_log_eight_div_sincStep_mul hδ0 hδ1
  have hX_ge : 2 * L' ≤ X := by
    have hN_ge : Real.log (2 * L') ≤ ((sincUpperIndex δ₀ + 1 : ℕ) : ℝ) * h := by
      rw [sincUpperIndex_add_one hδ0 hδ1]; exact (div_le_iff₀ hh0).mp (Nat.le_ceil _)
    calc 2 * L' = Real.exp (Real.log (2 * L')) := (Real.exp_log (by linarith)).symm
      _ ≤ X := Real.exp_le_exp.mpr hN_ge
  have hterm3 : (h * X + 1) * Real.exp (-X) ≤ δ₀ / 4 := by
    have h1 : (h * X + 1) * Real.exp (-X) ≤ (h * (2 * L') + 1) * Real.exp (-(2 * L')) :=
      antitoneOn_linear_exp_neg_Ici_one hh0 (Set.mem_Ici.mpr (by linarith))
        (Set.mem_Ici.mpr (by linarith)) hX_ge
    have hexp_2L' : Real.exp (-(2 * L')) = (h * δ₀ / 8) ^ 2 := by
      rw [Real.exp_neg, show 2 * L' = ((2 : ℕ) : ℝ) * L' by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity), ← inv_pow, inv_div]
    have hL'δ_le : L' * δ₀ ≤ 2.6 := by
      have hL'_split : L' = Real.log 8 + Real.log (1 / δ₀) + Real.log (1 / h) := by
        dsimp only [L']
        rw [show 8 / (h * δ₀) = 8 * (1 / δ₀) * (1 / h) by field_simp,
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity)]
      have hlog8_le : Real.log 8 ≤ 2.08 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_lt_d9]
      have hδ_log := mul_log_inv_le_point37 hδ0
      have hlog_invh : Real.log (1 / h) ≤ (2 / Real.pi ^ 2) * Real.log (1 / δ₀) := by
        rw [one_div, inv_sincStep]
        have hnn : 0 ≤ Real.log (1 / δ₀) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 2 / Real.pi ^ 2 * Real.log (1 / δ₀) by
          positivity)]
      have hcoeff : 2 / Real.pi ^ 2 ≤ 0.21 :=
        (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_gt_d4])
      have hδ_logh : δ₀ * Real.log (1 / h) ≤ 0.21 * 0.37 := by
        calc δ₀ * Real.log (1 / h) ≤ δ₀ * ((2 / Real.pi ^ 2) * Real.log (1 / δ₀)) :=
              mul_le_mul_of_nonneg_left hlog_invh hδ0.le
          _ = (2 / Real.pi ^ 2) * (δ₀ * Real.log (1 / δ₀)) := by ring
          _ ≤ 0.21 * 0.37 := mul_le_mul hcoeff hδ_log
              (mul_nonneg hδ0.le (Real.log_nonneg ((one_le_div hδ0).mpr hδ1))) (by norm_num)
      have h8δ : Real.log 8 * δ₀ ≤ 2.08 := by
        have hlog8_nn : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
        nlinarith
      rw [hL'_split]; linarith
    refine h1.trans ?_
    rw [hexp_2L']
    have hsq : (h * δ₀ / 8) ^ 2 ≤ δ₀ ^ 2 / 64 := by
      have : (h * δ₀) ^ 2 ≤ δ₀ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hδ0.le hh1) 2
      linarith
    calc (h * (2 * L') + 1) * (h * δ₀ / 8) ^ 2
        ≤ (2 * L' + 1) * (δ₀ ^ 2 / 64) :=
          mul_le_mul (by nlinarith) hsq (sq_nonneg _) (by linarith)
      _ = (2 * (L' * δ₀) + δ₀) * (δ₀ / 64) := by ring
      _ ≤ (2 * 2.6 + 1) * (δ₀ / 64) := by nlinarith
      _ ≤ δ₀ / 4 := by linarith
  have hterm4 :
      (1 + 13 * (sincStep δ₀) ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi ^ 2 / sincStep δ₀)) *
        Real.exp (-sincCutoffTime δ₀) ≤ δ₀ / 4 := by
    rw [sincCutoffTime_def, Real.exp_neg, Real.exp_log (by positivity), inv_div]; nlinarith
  rw [abs_le, sincApproxInv_apply]
  constructor <;> linarith

/-- Explicit upper bound on the number of exponential terms `sincTermCount δ₀ Λ = M + N + 1`. -/
theorem sincTermCount_le {δ₀ Λ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hΛ : 1 ≤ Λ) :
    (sincTermCount δ₀ Λ : ℝ) ≤
      (1 + 2 / Real.pi ^ 2 * Real.log (1 / δ₀)) *
        (Real.log (8 * Λ / δ₀) +
          Real.log (2 * Real.log (8 / (sincStep δ₀ * δ₀)))) + 1 := by
  have ⟨hh0, _⟩ := sincStep_pos_and_le_one hδ0 hδ1
  have hM_arg_pos : 0 < Real.log (8 * Λ / δ₀) / sincStep δ₀ :=
    div_pos (Real.log_pos (by rw [one_lt_div hδ0]; linarith)) hh0
  have hN_arg_pos : 0 < Real.log (2 * Real.log (8 / (sincStep δ₀ * δ₀))) / sincStep δ₀ :=
    div_pos (Real.log_pos (by linarith [two_lt_log_eight_div_sincStep_mul hδ0 hδ1])) hh0
  have hM_lt : ((sincLowerIndex δ₀ Λ + 1 : ℕ) : ℝ) < Real.log (8 * Λ / δ₀) / sincStep δ₀ + 1 := by
    rw [sincLowerIndex_add_one hδ0 hδ1 hΛ]; exact Nat.ceil_lt_add_one hM_arg_pos.le
  have hN_lt : ((sincUpperIndex δ₀ + 1 : ℕ) : ℝ) <
      Real.log (2 * Real.log (8 / (sincStep δ₀ * δ₀))) / sincStep δ₀ + 1 := by
    rw [sincUpperIndex_add_one hδ0 hδ1]; exact Nat.ceil_lt_add_one hN_arg_pos.le
  have hcount_eq : (sincTermCount δ₀ Λ : ℝ) =
      ((sincLowerIndex δ₀ Λ + 1 : ℕ) : ℝ) + ((sincUpperIndex δ₀ + 1 : ℕ) : ℝ) - 1 := by
    rw [sincTermCount_def]; push_cast; ring
  rw [hcount_eq]
  have hsum : ((sincLowerIndex δ₀ Λ + 1 : ℕ) : ℝ) + ((sincUpperIndex δ₀ + 1 : ℕ) : ℝ) - 1 ≤
      Real.log (8 * Λ / δ₀) / sincStep δ₀ +
        Real.log (2 * Real.log (8 / (sincStep δ₀ * δ₀))) / sincStep δ₀ + 1 := by linarith
  exact hsum.trans_eq (by rw [← add_div, div_eq_mul_inv, inv_sincStep, mul_comm])

/-- Strict lower bound on the smallest exponential-sum time:
`δ₀ / (8 * Λ) < exp (-sincLowerIndex δ₀ Λ * sincStep δ₀)`. -/
theorem sinc_minTime_gt {δ₀ Λ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hΛ : 1 ≤ Λ) :
    δ₀ / (8 * Λ) < Real.exp (-(sincLowerIndex δ₀ Λ : ℝ) * sincStep δ₀) := by
  have ⟨hh0, _⟩ := sincStep_pos_and_le_one hδ0 hδ1
  have hM_arg_pos : 0 < Real.log (8 * Λ / δ₀) / sincStep δ₀ :=
    div_pos (Real.log_pos (by rw [one_lt_div hδ0]; linarith)) hh0
  have hM_lt : ((sincLowerIndex δ₀ Λ + 1 : ℕ) : ℝ) < Real.log (8 * Λ / δ₀) / sincStep δ₀ + 1 := by
    rw [sincLowerIndex_add_one hδ0 hδ1 hΛ]; exact Nat.ceil_lt_add_one hM_arg_pos.le
  have hMh_lt : (sincLowerIndex δ₀ Λ : ℝ) * sincStep δ₀ < Real.log (8 * Λ / δ₀) :=
    (lt_div_iff₀ hh0).mp (by push_cast at hM_lt; linarith)
  calc δ₀ / (8 * Λ) = (8 * Λ / δ₀)⁻¹ := by field_simp
    _ = Real.exp (-Real.log (8 * Λ / δ₀)) := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    _ < Real.exp (-(sincLowerIndex δ₀ Λ : ℝ) * sincStep δ₀) := Real.exp_lt_exp.mpr (by linarith)

/-- Upper bound on the smallest exponential-sum time:
`exp (-sincLowerIndex δ₀ Λ * sincStep δ₀) ≤ exp 1 * (δ₀ / (8 * Λ))`. -/
theorem sinc_minTime_le {δ₀ Λ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hΛ : 1 ≤ Λ) :
    Real.exp (-(sincLowerIndex δ₀ Λ : ℝ) * sincStep δ₀) ≤ Real.exp 1 * (δ₀ / (8 * Λ)) := by
  have ⟨hh0, hh1⟩ := sincStep_pos_and_le_one hδ0 hδ1
  have hM_ge : Real.log (8 * Λ / δ₀) ≤ ((sincLowerIndex δ₀ Λ + 1 : ℕ) : ℝ) * sincStep δ₀ := by
    rw [sincLowerIndex_add_one hδ0 hδ1 hΛ]; exact (div_le_iff₀ hh0).mp (Nat.le_ceil _)
  have hMh_ge : Real.log (8 * Λ / δ₀) - 1 ≤ (sincLowerIndex δ₀ Λ : ℝ) * sincStep δ₀ := by
    push_cast at hM_ge; nlinarith
  calc Real.exp (-(sincLowerIndex δ₀ Λ : ℝ) * sincStep δ₀)
      ≤ Real.exp (1 - Real.log (8 * Λ / δ₀)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 1 * (8 * Λ / δ₀)⁻¹ := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
    _ = Real.exp 1 * (δ₀ / (8 * Λ)) := by field_simp

end MainSincTheorem

/-! ### 7. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `resolventApproxInv 2 2` is a band-accurate approximate inverse on `[1, ⊤]`
with tolerance `exp (-2) + 1 / 3 < 1`. -/
theorem exists_isBandApproxInv_witness :
    ∃ r : ℝ → ℝ, IsBandApproxInv (Real.exp (-2) + 1 / 3) ⊤ r ∧ Real.exp (-2) + 1 / 3 < 1 := by
  refine ⟨resolventApproxInv 2 2, ?_, ?_⟩
  · simpa [show (1 : ℝ) + 2 = 3 by norm_num] using
      isBandApproxInv_resolventApproxInv (s := 2) (T := 2) (by norm_num) (by norm_num)
  · have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (4 : ℝ) < Real.exp 2 := by
      have hsq : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
      rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
    linarith [show Real.exp (-2) < 1 / 4 by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) he2]

/-- Negative witness: `0` fails `IsBandApproxInv δ Λ` for `δ < 1` and `1 ≤ Λ`. -/
theorem not_isBandApproxInv_zero {δ : ℝ} (hδ : δ < 1) {Λ : WithTop ℝ}
    (hΛ : (1 : WithTop ℝ) ≤ Λ) : ¬ IsBandApproxInv δ Λ (fun _ ↦ 0) := fun h ↦ by
  have h1 := h.abs_mul_sub_one_le le_rfl hΛ; norm_num at h1; linarith

/-- Negative witness: `fun _ ↦ 1` fails `IsBandApproxInv δ Λ` because it is nonzero at `0`. -/
theorem not_isBandApproxInv_const_one (δ : ℝ) (Λ : WithTop ℝ) :
    ¬ IsBandApproxInv δ Λ (fun _ ↦ 1) := fun h ↦ by
  have h0 := h.map_zero; norm_num at h0

end Witnesses

end Analysis
