/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import PaperLib.NumberTheory.Height.Resultant
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.EReal.BigOperators
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Extended Logarithmic Potentials, Coprime Resultants, and Uniform Cell Potentials

Potential-theoretic and arithmetic infrastructure for integer Chebyshev problems on compact real
intervals in extended real arithmetic $[-\infty, \infty)$: extended logarithmic norms and potentials
with affine linearity in finite measures and exact $L^1(\mu)$-integrability characterization of
$U_\mu(z) > -\infty$; the Fubini root-average identity, orthogonal projection contraction onto
$[a, b]$, and circle-average harmonicity off $[a, b]$; nonvanishing and logarithmic Poisson bounds
for resultants of non-associated irreducible integer polynomials; and the closed-form unimodal
potential of the normalized uniform Lebesgue measure on $[a, b]$.

## Main declarations

* `PaperLib.IntegerChebyshev.erealLogNorm`, `PaperLib.IntegerChebyshev.posLogNorm`,
  `PaperLib.IntegerChebyshev.negLogNorm`, `PaperLib.IntegerChebyshev.extLogPotential`,
  `PaperLib.IntegerChebyshev.realLogPotential`,
  `PaperLib.IntegerChebyshev.integrable_log_norm_sub_and_eq_of_extLogPotential_ne_bot`,
  `PaperLib.IntegerChebyshev.extLogPotential_eq_coe_realLogPotential_of_integrable`,
  `PaperLib.IntegerChebyshev.extLogPotential_eq_coe_realLogPotential_of_notMem`.
* `PaperLib.IntegerChebyshev.normLogLead`, `PaperLib.IntegerChebyshev.rootPotentialAvg`,
  `PaperLib.IntegerChebyshev.rootLogEvalAvg`,
  `PaperLib.IntegerChebyshev.extLogIntegral_poly_eq`,
  `PaperLib.IntegerChebyshev.mul_normLogLead_add_rootPotentialAvg_le_log`,
  `PaperLib.IntegerChebyshev.mul_normLogLead_add_rootPotentialAvg_prod_pow`.
* `PaperLib.IntegerChebyshev.projIccReal`,
  `PaperLib.IntegerChebyshev.norm_projIccReal_sub_le`,
  `PaperLib.IntegerChebyshev.norm_sub_projIccReal_le_norm_sub`,
  `PaperLib.IntegerChebyshev.extLogPotential_projIccReal_le`,
  `PaperLib.IntegerChebyshev.continuousOn_realLogPotential`,
  `PaperLib.IntegerChebyshev.circleAverage_realLogPotential_eq`.
* `PaperLib.IntegerChebyshev.resultant_ne_zero_of_irreducible_not_associated`,
  `PaperLib.IntegerChebyshev.one_le_abs_resultant_of_irreducible_not_associated`,
  `PaperLib.IntegerChebyshev.eval_map_ne_zero_of_irreducible_not_associated`,
  `PaperLib.IntegerChebyshev.mul_normLogLead_add_rootLogEvalAvg_eq_log_resultant`,
  `PaperLib.IntegerChebyshev.zero_le_mul_normLogLead_add_rootLogEvalAvg`.
* `PaperLib.IntegerChebyshev.uniformCellMeasure`, `PaperLib.IntegerChebyshev.cellPotentialAux`,
  `PaperLib.IntegerChebyshev.cellPotential`,
  `PaperLib.IntegerChebyshev.extLogPotential_uniformCellMeasure_ne_bot`,
  `PaperLib.IntegerChebyshev.extLogPotential_uniformCellMeasure_ofReal`,
  `PaperLib.IntegerChebyshev.realLogPotential_uniformCellMeasure_ofReal`,
  `PaperLib.IntegerChebyshev.strictAntiOn_cellPotential_Iic`,
  `PaperLib.IntegerChebyshev.strictMonoOn_cellPotential_Ici`,
  `PaperLib.IntegerChebyshev.cellPotential_midpoint`,
  `PaperLib.IntegerChebyshev.cellPotential_clamp_le`,
  `PaperLib.IntegerChebyshev.isLeast_cellPotential_Icc`.

## Formalization notes

None.
-/

public section

open Filter Finset MeasureTheory Metric Polynomial Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.IntegerChebyshev

/-! ### 1. Extended Logarithmic Norm, Potential, and Root Averages -/

section ERealLogNorm

/-- Extended real logarithm $\log\|z\| \in [-\infty, \infty)$ sending elements of norm zero to
$\bot = -\infty$ and elements of positive norm to $(\log\|z\| : \mathrm{EReal})$. -/
noncomputable def erealLogNorm {α : Type*} [Norm α] (z : α) : EReal :=
  if ‖z‖ = 0 then ⊥ else ((Real.log ‖z‖ : ℝ) : EReal)

theorem erealLogNorm_def {α : Type*} [Norm α] (z : α) :
    erealLogNorm z = if ‖z‖ = 0 then ⊥ else ((Real.log ‖z‖ : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem erealLogNorm_zero {α : Type*} [SeminormedAddCommGroup α] :
    erealLogNorm (0 : α) = ⊥ := by simp [erealLogNorm]

/-- When $\|z\| \ne 0$, `erealLogNorm z` coincides with the coerced real logarithm $\log\|z\|$. -/
theorem erealLogNorm_of_ne_zero {α : Type*} [Norm α] {z : α} (hz : ‖z‖ ≠ 0) :
    erealLogNorm z = ((Real.log ‖z‖ : ℝ) : EReal) := by rw [erealLogNorm, ite_eq_right hz]

/-- On a normed group, `erealLogNorm z` equals $(\log\|z\| : \mathrm{EReal})$ for nonzero $z$. -/
theorem erealLogNorm_eq_coe_log {α : Type*} [NormedAddCommGroup α] {z : α} (hz : z ≠ 0) :
    erealLogNorm z = ((Real.log ‖z‖ : ℝ) : EReal) :=
  erealLogNorm_of_ne_zero (norm_ne_zero_iff.mpr hz)

@[simp, grind =]
theorem erealLogNorm_one : erealLogNorm (1 : ℂ) = 0 := by simp [erealLogNorm]

/-- The extended logarithmic norm never takes the value $+\infty$. -/
@[simp]
theorem erealLogNorm_ne_top {α : Type*} [Norm α] (z : α) : erealLogNorm z ≠ ⊤ := by
  rw [erealLogNorm]; split_ifs <;> simp

/-- Monotonicity of `erealLogNorm`: $\|w\| \le \|z\|$ implies $\log\|w\| \le \log\|z\|$. -/
theorem erealLogNorm_mono {α β : Type*} [SeminormedAddCommGroup α] [SeminormedAddCommGroup β]
    {w : α} {z : β} (h : ‖w‖ ≤ ‖z‖) : erealLogNorm w ≤ erealLogNorm z := by
  by_cases hw : ‖w‖ = 0
  · simp [erealLogNorm, hw]
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    rw [erealLogNorm_of_ne_zero hw, erealLogNorm_of_ne_zero (hw_pos.trans_le h).ne',
      EReal.coe_le_coe_iff]
    exact Real.log_le_log hw_pos h

/-- Multiplicativity $\log|z w| = \log|z| + \log|w|$ in $\mathrm{EReal}$ on $\mathbb{C}$. -/
theorem erealLogNorm_mul (z w : ℂ) :
    erealLogNorm (z * w) = erealLogNorm z + erealLogNorm w := by
  by_cases hz : z = 0
  · simp [hz]
  · by_cases hw : w = 0
    · simp [hw]
    · rw [erealLogNorm_eq_coe_log (mul_ne_zero hz hw), erealLogNorm_eq_coe_log hz,
        erealLogNorm_eq_coe_log hw, norm_mul,
        Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hw), EReal.coe_add]

/-- Extended logarithmic norm of a multiset product over $\mathbb{C}$ equals the sum of extended
logarithmic norms. -/
theorem erealLogNorm_multiset_prod (s : Multiset ℂ) :
    erealLogNorm s.prod = (s.map erealLogNorm).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, erealLogNorm_mul, Multiset.map_cons, Multiset.sum_cons, ih]

end ERealLogNorm

section PosNegLogNorm

/-- Nonnegative positive part $\log^+ u = \max(0, \log u) \in [0, \infty]$ of the logarithm. -/
noncomputable def posLogNorm (u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (max 0 (Real.log u))

theorem posLogNorm_def (u : ℝ) : posLogNorm u = ENNReal.ofReal (max 0 (Real.log u)) := by rfl

@[simp, grind =] theorem posLogNorm_zero : posLogNorm 0 = 0 := by simp [posLogNorm]

@[simp, grind =] theorem posLogNorm_one : posLogNorm 1 = 0 := by simp [posLogNorm]

/-- Nonnegative negative part $\log^- u \in [0, \infty]$ of the logarithm, taking $+\infty$ for
$u \le 0$ and $\max(0, -\log u)$ for $u > 0$. -/
noncomputable def negLogNorm (u : ℝ) : ℝ≥0∞ :=
  if u ≤ 0 then ⊤ else ENNReal.ofReal (max 0 (-Real.log u))

theorem negLogNorm_def (u : ℝ) :
    negLogNorm u = if u ≤ 0 then ⊤ else ENNReal.ofReal (max 0 (-Real.log u)) := by rfl

@[simp, grind =] theorem negLogNorm_zero : negLogNorm 0 = ⊤ := by simp [negLogNorm]

@[simp, grind =] theorem negLogNorm_one : negLogNorm 1 = 0 := by simp [negLogNorm]

private lemma posLogNorm_eq_ofReal_log (u : ℝ) : posLogNorm u = ENNReal.ofReal (Real.log u) := by
  rw [posLogNorm]
  rcases le_total 0 (Real.log u) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]

private lemma negLogNorm_of_pos {u : ℝ} (hu : 0 < u) :
    negLogNorm u = ENNReal.ofReal (-Real.log u) := by
  rw [negLogNorm, ite_eq_right hu.not_ge]
  rcases le_total 0 (-Real.log u) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]

private lemma measurable_posLogNorm : Measurable posLogNorm :=
  ENNReal.measurable_ofReal.comp (measurable_const.max Real.measurable_log)

private lemma measurable_negLogNorm : Measurable negLogNorm :=
  Measurable.ite measurableSet_Iic measurable_const
    (ENNReal.measurable_ofReal.comp (measurable_const.max Real.measurable_log.neg))

private lemma posLogNorm_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    posLogNorm u ≤ posLogNorm v := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp
  · rw [posLogNorm_eq_ofReal_log, posLogNorm_eq_ofReal_log]
    exact ENNReal.ofReal_le_ofReal (Real.log_le_log hu_pos huv)

private lemma negLogNorm_anti {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    negLogNorm v ≤ negLogNorm u := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp
  · rw [negLogNorm_of_pos (hu_pos.trans_le huv), negLogNorm_of_pos hu_pos]
    exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hu_pos huv))

private lemma enorm_log_le_posLogNorm_add_negLogNorm (u : ℝ) :
    ‖Real.log u‖ₑ ≤ posLogNorm u + negLogNorm u := by
  rcases le_or_gt u 0 with hu | hu
  · simp [negLogNorm, hu]
  · rw [posLogNorm_eq_ofReal_log, negLogNorm_of_pos hu, Real.eNorm_eq_ofReal_abs]
    rcases le_total 0 (Real.log u) with h | h
    · rw [abs_of_nonneg h]; exact le_self_add
    · rw [abs_of_nonpos h]; exact le_add_self

end PosNegLogNorm

section Potential

/-- Extended logarithmic potential
$U_\mu(z) = \int \log^+|z - t|\, d\mu(t) - \int \log^-|z - t|\, d\mu(t)$ of $\mu$ at $z$. -/
noncomputable def extLogPotential (μ : Measure ℝ) (z : ℂ) : EReal :=
  (∫⁻ t : ℝ, posLogNorm ‖z - (t : ℂ)‖ ∂μ).toEReal -
    (∫⁻ t : ℝ, negLogNorm ‖z - (t : ℂ)‖ ∂μ).toEReal

theorem extLogPotential_def (μ : Measure ℝ) (z : ℂ) :
    extLogPotential μ z =
      (∫⁻ t : ℝ, posLogNorm ‖z - (t : ℂ)‖ ∂μ).toEReal -
        (∫⁻ t : ℝ, negLogNorm ‖z - (t : ℂ)‖ ∂μ).toEReal := by rfl

@[simp, grind =]
theorem extLogPotential_zero_measure (z : ℂ) : extLogPotential 0 z = 0 := by simp [extLogPotential]

private lemma ae_mem_Icc_of_compl_eq_zero {a b : ℝ} {μ : Measure ℝ} (hsupp : μ (Icc a b)ᶜ = 0) :
    ∀ᵐ (t : ℝ) ∂μ, t ∈ Icc a b :=
  ae_iff.mpr hsupp

private lemma ae_ne_zero_of_setOf_eq_zero {μ : Measure ℝ} {g : ℝ → ℂ}
    (hzero : μ {t : ℝ | g t = 0} = 0) : ∀ᵐ (t : ℝ) ∂μ, g t ≠ 0 := by
  rw [ae_iff]; convert hzero using 2; ext t; simp

private lemma lintegral_posLogNorm_of_continuous_ne_top {a b : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) {g : ℝ → ℂ} (hg : Continuous g) :
    (∫⁻ t : ℝ, posLogNorm ‖g t‖ ∂μ) ≠ ⊤ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hg.norm.continuousOn
  let M : ℝ := max 1 C
  have hM_ne : posLogNorm M ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle : ∀ᵐ (t : ℝ) ∂μ, posLogNorm ‖g t‖ ≤ posLogNorm M := by
    filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with t ht
    exact posLogNorm_mono (norm_nonneg _)
      ((Real.le_norm_self _).trans ((hC t ht).trans (le_max_right 1 C)))
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hM_ne (measure_ne_top μ univ))
    ((lintegral_mono_ae hle).trans_eq (lintegral_const (posLogNorm M)))

private lemma lintegral_posLogNorm_sub_ne_top {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0) (z : ℂ) : (∫⁻ t : ℝ, posLogNorm ‖z - (t : ℂ)‖ ∂μ) ≠ ⊤ :=
  lintegral_posLogNorm_of_continuous_ne_top hsupp (continuous_const.sub Complex.continuous_ofReal)

/-- For a finite Borel measure $\mu$ vanishing outside $[a, b]$, $U_\mu(z) \ne \top$. -/
theorem extLogPotential_ne_top {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0) (z : ℂ) : extLogPotential μ z ≠ ⊤ :=
  EReal.add_ne_top
    (EReal.coe_ennreal_eq_top_iff.not.mpr (lintegral_posLogNorm_sub_ne_top hsupp z)) (by simp)

private lemma ereal_ofReal_mul_ennreal_sub (c : ℝ) (hc : 0 ≤ c) (x y : ℝ≥0∞) :
    ((ENNReal.ofReal c * x).toEReal - (ENNReal.ofReal c * y).toEReal) =
      (c : EReal) * (x.toEReal - y.toEReal) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · have hcoe : (ENNReal.ofReal c : EReal) = (c : EReal) := by simp [hc_pos.le]
    have hc_nz : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
    cases x <;> cases y
    · rw [ENNReal.mul_top hc_nz, EReal.coe_ennreal_top, EReal.sub_top,
        EReal.coe_mul_bot_of_pos hc_pos]
    · rename_i y
      have hcy := ENNReal.mul_ne_top (a := ENNReal.ofReal c) (b := y)
        ENNReal.ofReal_ne_top ENNReal.coe_ne_top
      rw [ENNReal.mul_top hc_nz, EReal.coe_ennreal_top,
        EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hcy),
        EReal.top_sub (EReal.coe_nnreal_ne_top y), EReal.coe_mul_top_of_pos hc_pos]
    · rw [ENNReal.mul_top hc_nz, EReal.coe_ennreal_top, EReal.sub_top, EReal.sub_top,
        EReal.coe_mul_bot_of_pos hc_pos]
    · rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_mul, hcoe, EReal.coe_nnreal_eq_coe_real,
        EReal.coe_nnreal_eq_coe_real]
      norm_cast; ring

/-- Nonnegative scalar homogeneity $U_{c \mu}(z) = c\, U_\mu(z)$ for all $c \ge 0$. -/
theorem extLogPotential_smul {c : ℝ} (hc : 0 ≤ c) (μ : Measure ℝ) (z : ℂ) :
    extLogPotential (ENNReal.ofReal c • μ) z = (c : EReal) * extLogPotential μ z := by
  simp only [extLogPotential, lintegral_smul_measure]
  exact ereal_ofReal_mul_ennreal_sub c hc _ _

private lemma ereal_ennreal_add_sub_add {x₁ x₂ y₁ y₂ : ℝ≥0∞} (hx₁ : x₁ ≠ ⊤) (hx₂ : x₂ ≠ ⊤) :
    (x₁ + x₂).toEReal - (y₁ + y₂).toEReal =
      (x₁.toEReal - y₁.toEReal) + (x₂.toEReal - y₂.toEReal) := by
  lift x₁ to ℝ≥0 using hx₁; lift x₂ to ℝ≥0 using hx₂
  cases y₁
  · simp
  · cases y₂
    · simp
    · simp only [← ENNReal.coe_add, EReal.coe_nnreal_eq_coe_real, NNReal.coe_add,
        ← EReal.coe_sub, ← EReal.coe_add]
      congr 1; ring

/-- Additivity $U_{\mu_1 + \mu_2}(z) = U_{\mu_1}(z) + U_{\mu_2}(z)$ for finite Borel measures
vanishing outside $[a, b]$. -/
theorem extLogPotential_add {a b : ℝ} {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] (hsupp₁ : μ₁ (Icc a b)ᶜ = 0) (hsupp₂ : μ₂ (Icc a b)ᶜ = 0) (z : ℂ) :
    extLogPotential (μ₁ + μ₂) z = extLogPotential μ₁ z + extLogPotential μ₂ z := by
  simp only [extLogPotential, lintegral_add_measure]
  exact ereal_ennreal_add_sub_add (lintegral_posLogNorm_sub_ne_top hsupp₁ z)
    (lintegral_posLogNorm_sub_ne_top hsupp₂ z)

/-- Finite-sum barycenter linearity of `extLogPotential` for nonnegative weights $w_i \ge 0$ and
finite measures $\mu_i$ vanishing outside $[a, b]$. -/
theorem extLogPotential_finset_sum_smul {ι : Type*} {a b : ℝ} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) {μ : ι → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)]
    (hsupp : ∀ i ∈ s, (μ i) (Icc a b)ᶜ = 0) (z : ℂ) :
    extLogPotential (∑ i ∈ s, ENNReal.ofReal (w i) • μ i) z =
      ∑ i ∈ s, ((w i : ℝ) : EReal) * extLogPotential (μ i) z := by
  classical
  have haux : ∀ t : Finset ι, (∀ i ∈ t, 0 ≤ w i) → (∀ i ∈ t, (μ i) (Icc a b)ᶜ = 0) →
      IsFiniteMeasure (∑ i ∈ t, ENNReal.ofReal (w i) • μ i) ∧
        (∑ i ∈ t, ENNReal.ofReal (w i) • μ i) (Icc a b)ᶜ = 0 ∧
        extLogPotential (∑ i ∈ t, ENNReal.ofReal (w i) • μ i) z =
          ∑ i ∈ t, ((w i : ℝ) : EReal) * extLogPotential (μ i) z := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ _; rw [Finset.sum_empty, Finset.sum_empty]; exact ⟨inferInstance, by simp, by simp⟩
    | insert j t hj ih =>
      intro hwt hsuppt
      obtain ⟨hfin_t, hnull_t, heq_t⟩ := ih (fun i hi ↦ hwt i (mem_insert_of_mem hi))
        (fun i hi ↦ hsuppt i (mem_insert_of_mem hi))
      let νj : Measure ℝ := ENNReal.ofReal (w j) • μ j
      let νt : Measure ℝ := ∑ i ∈ t, ENNReal.ofReal (w i) • μ i
      have _ : IsFiniteMeasure νj :=
        ⟨by simp [νj, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (μ j) univ)]⟩
      have _ : IsFiniteMeasure νt := hfin_t
      have hnull_j : νj (Icc a b)ᶜ = 0 := by simp [νj, hsuppt j (mem_insert_self j t)]
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      refine ⟨inferInstance, by simp [νj, hnull_j, hnull_t], ?_⟩
      change extLogPotential (νj + νt) z = _
      rw [extLogPotential_add hnull_j hnull_t z,
        extLogPotential_smul (hwt j (mem_insert_self j t)), heq_t]
  exact (haux s hw hsupp).2.2

/-- Real-valued Bochner logarithmic potential $\int_{\mathbb{R}} \log|z - t|\, d\mu(t)$. -/
noncomputable def realLogPotential (μ : Measure ℝ) (z : ℂ) : ℝ :=
  ∫ t : ℝ, Real.log ‖z - (t : ℂ)‖ ∂μ

theorem realLogPotential_def (μ : Measure ℝ) (z : ℂ) :
    realLogPotential μ z = ∫ t : ℝ, Real.log ‖z - (t : ℂ)‖ ∂μ := by rfl

@[simp, grind =]
theorem realLogPotential_zero_measure (z : ℂ) : realLogPotential 0 z = 0 := by
  simp [realLogPotential]

private lemma extLogIntegral_eq_coe_integral {μ : Measure ℝ} {g : ℝ → ℂ}
    (hint : Integrable (fun t : ℝ ↦ Real.log ‖g t‖) μ) (hzero : μ {t : ℝ | g t = 0} = 0) :
    (∫⁻ t : ℝ, posLogNorm ‖g t‖ ∂μ).toEReal - (∫⁻ t : ℝ, negLogNorm ‖g t‖ ∂μ).toEReal =
      ((∫ t : ℝ, Real.log ‖g t‖ ∂μ : ℝ) : EReal) := by
  have hpos_eq : (∫⁻ t : ℝ, posLogNorm ‖g t‖ ∂μ) =
      ∫⁻ t : ℝ, ENNReal.ofReal (Real.log ‖g t‖) ∂μ :=
    lintegral_congr fun t ↦ posLogNorm_eq_ofReal_log ‖g t‖
  have hneg_eq : (∫⁻ t : ℝ, negLogNorm ‖g t‖ ∂μ) =
      ∫⁻ t : ℝ, ENNReal.ofReal (-Real.log ‖g t‖) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_ne_zero_of_setOf_eq_zero hzero] with t ht
    exact negLogNorm_of_pos (norm_pos_iff.mpr ht)
  have hpos_lt : (∫⁻ t : ℝ, ENNReal.ofReal (Real.log ‖g t‖) ∂μ) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) hint.hasFiniteIntegral
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hneg_lt : (∫⁻ t : ℝ, ENNReal.ofReal (-Real.log ‖g t‖) ∂μ) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) hint.hasFiniteIntegral
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  rw [hpos_eq, hneg_eq, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
    EReal.coe_sub, EReal.coe_ennreal_toReal hpos_lt.ne, EReal.coe_ennreal_toReal hneg_lt.ne]

/-- Whenever $t \mapsto \log|z - t|$ is $\mu$-integrable and $\mu(\{t : t = z\}) = 0$, $U_\mu(z)$
equals the coerced Bochner potential `realLogPotential μ z`. -/
theorem extLogPotential_eq_coe_realLogPotential_of_integrable {μ : Measure ℝ} {z : ℂ}
    (hint : Integrable (fun t : ℝ ↦ Real.log ‖z - (t : ℂ)‖) μ)
    (hzero : μ {t : ℝ | (t : ℂ) = z} = 0) :
    extLogPotential μ z = (realLogPotential μ z : EReal) := by
  have hz' : μ {t : ℝ | z - (t : ℂ) = 0} = 0 := by
    convert hzero using 2; ext t; simp [sub_eq_zero, eq_comm]
  exact extLogIntegral_eq_coe_integral hint hz'

/-- Under $\mu$-integrability of $t \mapsto \log|z - t|$ and $\mu(\{t : t = z\}) = 0$,
$U_\mu(z) \ne \bot$. -/
theorem extLogPotential_ne_bot_of_integrable {μ : Measure ℝ} {z : ℂ}
    (hint : Integrable (fun t : ℝ ↦ Real.log ‖z - (t : ℂ)‖) μ)
    (hzero : μ {t : ℝ | (t : ℂ) = z} = 0) : extLogPotential μ z ≠ ⊥ := by
  rw [extLogPotential_eq_coe_realLogPotential_of_integrable hint hzero]
  exact EReal.coe_ne_bot _

/-- Characterization of $U_\mu(z) > -\infty$ for a finite Borel measure $\mu$ vanishing outside
$[a, b]$: if $U_\mu(z) \ne \bot$, then $t \mapsto \log|z - t|$ is $L^1(\mu)$-integrable,
$\mu(\{t : t = z\}) = 0$, and $U_\mu(z)$ equals the coerced Bochner potential. -/
theorem integrable_log_norm_sub_and_eq_of_extLogPotential_ne_bot {a b : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) {z : ℂ} (h : extLogPotential μ z ≠ ⊥) :
    Integrable (fun t : ℝ ↦ Real.log ‖z - (t : ℂ)‖) μ ∧
      μ {t : ℝ | (t : ℂ) = z} = 0 ∧
      extLogPotential μ z = (realLogPotential μ z : EReal) := by
  have hpos_ne : (∫⁻ t : ℝ, posLogNorm ‖z - (t : ℂ)‖ ∂μ) ≠ ⊤ :=
    lintegral_posLogNorm_sub_ne_top hsupp z
  have hneg_ne : (∫⁻ t : ℝ, negLogNorm ‖z - (t : ℂ)‖ ∂μ) ≠ ⊤ := fun htop ↦
    h (by rw [extLogPotential, htop, EReal.coe_ennreal_top, EReal.sub_top])
  have hmeas_norm : Measurable fun t : ℝ ↦ ‖z - (t : ℂ)‖ :=
    (continuous_const.sub Complex.continuous_ofReal).norm.measurable
  have hmeas_pos : Measurable fun t : ℝ ↦ posLogNorm ‖z - (t : ℂ)‖ :=
    measurable_posLogNorm.comp hmeas_norm
  have hmeas_neg : Measurable fun t : ℝ ↦ negLogNorm ‖z - (t : ℂ)‖ :=
    measurable_negLogNorm.comp hmeas_norm
  have hae_lt : ∀ᵐ (t : ℝ) ∂μ, negLogNorm ‖z - (t : ℂ)‖ < ⊤ := ae_lt_top hmeas_neg hneg_ne
  have hzero : μ {t : ℝ | (t : ℂ) = z} = 0 := by
    have hae_ne : ∀ᵐ (t : ℝ) ∂μ, (t : ℂ) ≠ z := by
      filter_upwards [hae_lt] with t ht htz; simp [htz] at ht
    rw [ae_iff] at hae_ne; convert hae_ne using 2; ext t; simp
  have hint : Integrable (fun t : ℝ ↦ Real.log ‖z - (t : ℂ)‖) μ := by
    refine ⟨(Real.measurable_log.comp hmeas_norm).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ enorm_log_le_posLogNorm_add_negLogNorm _) ?_
    rw [lintegral_add_left hmeas_pos]
    exact ENNReal.add_lt_top.mpr ⟨hpos_ne.lt_top, hneg_ne.lt_top⟩
  exact ⟨hint, hzero, extLogPotential_eq_coe_realLogPotential_of_integrable hint hzero⟩

private lemma integrable_log_norm_sub_of_notMem {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0) {z : ℂ} (hz : ∀ t ∈ Icc a b, z ≠ (t : ℂ)) :
    Integrable (fun t : ℝ ↦ Real.log ‖z - (t : ℂ)‖) μ ∧ μ {t : ℝ | (t : ℂ) = z} = 0 := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.log ‖z - (t : ℂ)‖) (Icc a b) :=
    ContinuousOn.log (continuous_const.sub Complex.continuous_ofReal).norm.continuousOn
      fun t ht ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz t ht))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hcont
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.log ‖z - (t : ℂ)‖) μ :=
    (Real.measurable_log.comp
      (continuous_const.sub Complex.continuous_ofReal).norm.measurable).aestronglyMeasurable
  have hae : ∀ᵐ (t : ℝ) ∂μ, ‖Real.log ‖z - (t : ℂ)‖‖ ≤ C := by
    filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with t ht using hC t ht
  have hsub : {t : ℝ | (t : ℂ) = z} ⊆ (Icc a b)ᶜ := fun t (ht : (t : ℂ) = z) hmem ↦
    hz t hmem ht.symm
  exact ⟨Integrable.mono' (integrable_const C) hmeas hae, measure_mono_null hsub hsupp⟩

/-- For $z \in \mathbb{C} \setminus [a, b]$ and finite $\mu$ vanishing outside $[a, b]$,
$U_\mu(z)$ agrees with the coerced Bochner potential. -/
theorem extLogPotential_eq_coe_realLogPotential_of_notMem {a b : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) {z : ℂ} (hz : ∀ t ∈ Icc a b, z ≠ (t : ℂ)) :
    extLogPotential μ z = (realLogPotential μ z : EReal) := by
  obtain ⟨hint, hzero⟩ := integrable_log_norm_sub_of_notMem hsupp hz
  exact extLogPotential_eq_coe_realLogPotential_of_integrable hint hzero

/-- For $z \in \mathbb{C} \setminus [a, b]$ and finite $\mu$ vanishing outside $[a, b]$,
$U_\mu(z) \ne \bot$. -/
theorem extLogPotential_ne_bot_of_notMem {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0) {z : ℂ} (hz : ∀ t ∈ Icc a b, z ≠ (t : ℂ)) :
    extLogPotential μ z ≠ ⊥ := by
  rw [extLogPotential_eq_coe_realLogPotential_of_notMem hsupp hz]; exact EReal.coe_ne_bot _

end Potential

section RootAverages

/-- Normalized logarithmic leading coefficient $L(R) = (\log|a_d|)/d$ of $R \in \mathbb{C}[X]$
($0$ when $\deg R = 0$). -/
noncomputable def normLogLead (R : ℂ[X]) : ℝ :=
  if R.natDegree = 0 then 0 else Real.log ‖R.leadingCoeff‖ / (R.natDegree : ℝ)

theorem normLogLead_def (R : ℂ[X]) :
    normLogLead R =
      if R.natDegree = 0 then 0 else Real.log ‖R.leadingCoeff‖ / (R.natDegree : ℝ) := by rfl

@[simp, grind =]
theorem normLogLead_of_natDegree_eq_zero {R : ℂ[X]} (hR : R.natDegree = 0) :
    normLogLead R = 0 := by rw [normLogLead, ite_eq_left hR]

/-- Multiplying `normLogLead R` by $\deg R \ge 1$ recovers $\log|a_d|$. -/
theorem mul_normLogLead {R : ℂ[X]} (hd : 1 ≤ R.natDegree) :
    (R.natDegree : ℝ) * normLogLead R = Real.log ‖R.leadingCoeff‖ := by
  have hd0 : R.natDegree ≠ 0 := by omega
  rw [normLogLead, ite_eq_right hd0, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd0)]

/-- Root potential average $\int U_\mu\, d\nu_R = \frac{1}{d} \sum_{\alpha \in \mathcal{Z}(R)}
U_\mu(\alpha) \in [-\infty, \infty]$ of $R \in \mathbb{C}[X]$ ($0$ when $\deg R = 0$). -/
noncomputable def rootPotentialAvg (μ : Measure ℝ) (R : ℂ[X]) : EReal :=
  if R.natDegree = 0 then 0
  else (((R.natDegree : ℝ)⁻¹ : ℝ) : EReal) * (R.roots.map (extLogPotential μ)).sum

theorem rootPotentialAvg_def (μ : Measure ℝ) (R : ℂ[X]) :
    rootPotentialAvg μ R =
      if R.natDegree = 0 then 0
      else (((R.natDegree : ℝ)⁻¹ : ℝ) : EReal) * (R.roots.map (extLogPotential μ)).sum := by rfl

@[simp, grind =]
theorem rootPotentialAvg_zero_measure (R : ℂ[X]) : rootPotentialAvg 0 R = 0 := by
  simp [rootPotentialAvg]

/-- Multiplying `rootPotentialAvg μ R` by $\deg R \ge 1$ recovers
$\sum_{\alpha \in \mathcal{Z}(R)} U_\mu(\alpha)$. -/
theorem mul_rootPotentialAvg {μ : Measure ℝ} {R : ℂ[X]} (hd : 1 ≤ R.natDegree) :
    ((R.natDegree : ℝ) : EReal) * rootPotentialAvg μ R =
      (R.roots.map (extLogPotential μ)).sum := by
  have hd0 : R.natDegree ≠ 0 := by omega
  rw [rootPotentialAvg, ite_eq_right hd0, ← mul_assoc, ← EReal.coe_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd0), EReal.coe_one, one_mul]

private lemma multiset_sum_ne_top {s : Multiset EReal} (hs : ∀ x ∈ s, x ≠ ⊤) : s.sum ≠ ⊤ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact EReal.add_ne_top (hs a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))

private lemma ereal_coe_mul_ne_top {c : ℝ} {x : EReal} (hc : 0 ≤ c) (hx : x ≠ ⊤) :
    (c : EReal) * x ≠ ⊤ := by
  cases x with
  | bot =>
    rcases hc.eq_or_lt with rfl | hpos
    · simp
    · simp [EReal.coe_mul_bot_of_pos hpos]
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
  | top => exact (hx rfl).elim

private lemma multiset_sum_map_coe_mul {α : Type*} (s : Multiset α) {c : ℝ} (hc : 0 ≤ c)
    (f : α → EReal) :
    (s.map fun x ↦ (c : EReal) * f x).sum = (c : EReal) * (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ih,
      EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc) (EReal.coe_ne_top c)]

/-- For finite $\mu$ vanishing outside $[a, b]$, `rootPotentialAvg μ R` is never $+\infty$. -/
theorem rootPotentialAvg_ne_top {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0) (R : ℂ[X]) : rootPotentialAvg μ R ≠ ⊤ := by
  rw [rootPotentialAvg]
  split_ifs
  · simp
  · refine ereal_coe_mul_ne_top (by positivity) (multiset_sum_ne_top fun x hx ↦ ?_)
    obtain ⟨α, _, rfl⟩ := Multiset.mem_map.mp hx
    exact extLogPotential_ne_top hsupp α

/-- Finite-sum barycenter linearity of `rootPotentialAvg` in $\mu$. -/
theorem rootPotentialAvg_finset_sum_smul {ι : Type*} {a b : ℝ} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) {μ : ι → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)]
    (hsupp : ∀ i ∈ s, (μ i) (Icc a b)ᶜ = 0) (R : ℂ[X]) :
    rootPotentialAvg (∑ i ∈ s, ENNReal.ofReal (w i) • μ i) R =
      ∑ i ∈ s, ((w i : ℝ) : EReal) * rootPotentialAvg (μ i) R := by
  classical
  by_cases hd : R.natDegree = 0
  · simp [rootPotentialAvg, hd]
  · simp only [rootPotentialAvg, ite_eq_right hd]
    have hmap : R.roots.map (extLogPotential (∑ i ∈ s, ENNReal.ofReal (w i) • μ i)) =
        R.roots.map (fun α ↦ ∑ i ∈ s, ((w i : ℝ) : EReal) * extLogPotential (μ i) α) := by
      congr 1 with α; exact extLogPotential_finset_sum_smul s hw hsupp α
    have hsum_comm : ∀ t : Finset ι, (∀ i ∈ t, 0 ≤ w i) →
        (R.roots.map (fun α ↦ ∑ i ∈ t, ((w i : ℝ) : EReal) * extLogPotential (μ i) α)).sum =
          ∑ i ∈ t, ((w i : ℝ) : EReal) * (R.roots.map (extLogPotential (μ i))).sum := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | insert j t hj ih =>
        intro hwt; simp only [Finset.sum_insert hj]
        rw [Multiset.sum_map_add, ih (fun i hi ↦ hwt i (mem_insert_of_mem hi)),
          multiset_sum_map_coe_mul _ (hwt j (mem_insert_self j t))]
    rw [hmap, hsum_comm s hw,
      EReal.mul_sum_of_nonneg_of_ne_top (by positivity) (EReal.coe_ne_top _)]
    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

/-- Normalized root average $\int \log|Q|\, d\nu_R = \frac{1}{\deg R}
\sum_{\alpha \in \mathcal{Z}(R)} \log|Q(\alpha)| \in [-\infty, \infty)$ ($0$ when $\deg R = 0$). -/
noncomputable def rootLogEvalAvg (Q R : ℂ[X]) : EReal :=
  if R.natDegree = 0 then 0
  else (((R.natDegree : ℝ)⁻¹ : ℝ) : EReal) * (R.roots.map (fun α ↦ erealLogNorm (Q.eval α))).sum

theorem rootLogEvalAvg_def (Q R : ℂ[X]) :
    rootLogEvalAvg Q R =
      if R.natDegree = 0 then 0
      else (((R.natDegree : ℝ)⁻¹ : ℝ) : EReal) *
        (R.roots.map (fun α ↦ erealLogNorm (Q.eval α))).sum := by rfl

/-- Multiplying `rootLogEvalAvg Q R` by $\deg R \ge 1$ recovers
$\sum_{\alpha \in \mathcal{Z}(R)} \log|Q(\alpha)|$. -/
theorem mul_rootLogEvalAvg {Q R : ℂ[X]} (hd : 1 ≤ R.natDegree) :
    ((R.natDegree : ℝ) : EReal) * rootLogEvalAvg Q R =
      (R.roots.map (fun α ↦ erealLogNorm (Q.eval α))).sum := by
  have hd0 : R.natDegree ≠ 0 := by omega
  rw [rootLogEvalAvg, ite_eq_right hd0, ← mul_assoc, ← EReal.coe_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd0), EReal.coe_one, one_mul]

/-- The root evaluation average `rootLogEvalAvg Q R` never takes the value $+\infty$. -/
theorem rootLogEvalAvg_ne_top (Q R : ℂ[X]) : rootLogEvalAvg Q R ≠ ⊤ := by
  rw [rootLogEvalAvg]
  split_ifs
  · simp
  · refine ereal_coe_mul_ne_top (by positivity) (multiset_sum_ne_top fun x hx ↦ ?_)
    obtain ⟨α, _, rfl⟩ := Multiset.mem_map.mp hx
    exact erealLogNorm_ne_top _

private lemma multiset_sum_coe_real (s : Multiset ℝ) :
    (s.map (fun x : ℝ ↦ (x : EReal))).sum = ((s.sum : ℝ) : EReal) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons, EReal.coe_add]

/-- When $Q(\alpha) \ne 0$ at all complex roots of $R$ and $\deg R \ge 1$, `rootLogEvalAvg Q R`
equals the coerced real average. -/
theorem rootLogEvalAvg_eq_coe_of_forall_ne_zero {Q R : ℂ[X]} (hd : 1 ≤ R.natDegree)
    (hne : ∀ α ∈ R.roots, Q.eval α ≠ 0) :
    rootLogEvalAvg Q R =
      ((((R.natDegree : ℝ)⁻¹ * (R.roots.map (fun α ↦ Real.log ‖Q.eval α‖)).sum : ℝ)) : EReal) := by
  have hd0 : R.natDegree ≠ 0 := by omega
  rw [rootLogEvalAvg, ite_eq_right hd0]
  have hmap : R.roots.map (fun α ↦ erealLogNorm (Q.eval α)) =
      (R.roots.map (fun α ↦ Real.log ‖Q.eval α‖)).map (fun x : ℝ ↦ (x : EReal)) := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun α hα ↦ erealLogNorm_eq_coe_log (hne α hα)
  rw [hmap, multiset_sum_coe_real, ← EReal.coe_mul]

end RootAverages

/-! ### 2. Fubini Identity, Projection Monotonicity, and Circle-Average Harmonicity -/

section Fubini

private lemma multiset_sum_eq_bot_of_mem_bot {s : Multiset EReal} (h : ⊥ ∈ s) : s.sum = ⊥ := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h; simp

private lemma multiset_norm_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]

private lemma multiset_log_prod_pos {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 < x) :
    Real.log s.prod = (s.map Real.log).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Real.log_mul (hs a (Multiset.mem_cons_self a s)).ne'
      (Multiset.prod_pos fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)).ne',
      ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx), Multiset.map_cons, Multiset.sum_cons]

private lemma negLogNorm_le_add_of_mul {u v K : ℝ} (hu : 0 ≤ u) (hK : 1 ≤ K) (huv : u ≤ K * v) :
    negLogNorm v ≤ negLogNorm u + ENNReal.ofReal (Real.log K) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp
  · have hK_pos : 0 < K := zero_lt_one.trans_le hK
    have hv_pos : 0 < v := pos_of_mul_pos_right (hu_pos.trans_le huv) hK_pos.le
    rw [negLogNorm_of_pos hv_pos, negLogNorm, ite_eq_right hu_pos.not_ge]
    have hlog : -Real.log v ≤ max 0 (-Real.log u) + Real.log K := by
      have h1 := Real.log_le_log hu_pos huv
      rw [Real.log_mul hK_pos.ne' hv_pos.ne'] at h1
      linarith [le_max_right 0 (-Real.log u)]
    exact (ENNReal.ofReal_le_ofReal hlog).trans_eq
      (ENNReal.ofReal_add (le_max_left 0 _) (Real.log_nonneg hK))

private lemma multiset_integrable_and_integral_sum {μ : Measure ℝ} (s : Multiset ℂ)
    (hint : ∀ α ∈ s, Integrable (fun t : ℝ ↦ Real.log ‖α - (t : ℂ)‖) μ) :
    Integrable (fun t : ℝ ↦ (s.map (fun α ↦ Real.log ‖α - (t : ℂ)‖)).sum) μ ∧
      (∫ t : ℝ, (s.map (fun α ↦ Real.log ‖α - (t : ℂ)‖)).sum ∂μ) =
        (s.map (realLogPotential μ)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun β hβ ↦ hint β (Multiset.mem_cons_of_mem hβ)
    have hint_α := hint α (Multiset.mem_cons_self α s)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ⟨hint_α.add hint_s, by rw [integral_add hint_α hint_s, heq_s, realLogPotential]⟩

private lemma poly_eval_log_ae_and_integrable {a b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0) {P : ℂ[X]} (hd : 1 ≤ P.natDegree)
    (hnbot : ∀ α ∈ P.roots, extLogPotential μ α ≠ ⊥) :
    Integrable (fun t : ℝ ↦ Real.log ‖P.eval (t : ℂ)‖) μ ∧
      μ {t : ℝ | P.eval (t : ℂ) = 0} = 0 ∧
      (∫ t : ℝ, Real.log ‖P.eval (t : ℂ)‖ ∂μ) =
        Real.log ‖P.leadingCoeff‖ + (P.roots.map (realLogPotential μ)).sum := by
  have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hd
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hinfo := fun α hα ↦
    integrable_log_norm_sub_and_eq_of_extLogPotential_ne_bot hsupp (hnbot α hα)
  have hzero : μ {t : ℝ | P.eval (t : ℂ) = 0} = 0 := by
    have hsub : {t : ℝ | P.eval (t : ℂ) = 0} ⊆
        ⋃ α ∈ P.roots.toFinset, {t : ℝ | (t : ℂ) = α} := fun t ht ↦
      mem_biUnion (Multiset.mem_toFinset.mpr ((mem_roots hP0).mpr ht)) rfl
    exact measure_mono_null hsub ((measure_biUnion_null_iff P.roots.toFinset.countable_toSet).mpr
      fun α hα ↦ (hinfo α (Multiset.mem_toFinset.mp hα)).2.1)
  obtain ⟨hint_sum, heq_sum⟩ :=
    multiset_integrable_and_integral_sum P.roots fun α hα ↦ (hinfo α hα).1
  let rhsFn : ℝ → ℝ := fun t ↦
    Real.log ‖P.leadingCoeff‖ + (P.roots.map fun α ↦ Real.log ‖α - (t : ℂ)‖).sum
  have hae_eq : rhsFn =ᵐ[μ] fun t : ℝ ↦ Real.log ‖P.eval (t : ℂ)‖ := by
    filter_upwards [ae_ne_zero_of_setOf_eq_zero hzero] with t ht
    have heval : P.eval (t : ℂ) =
        P.leadingCoeff * (P.roots.map fun α ↦ (t : ℂ) - α).prod :=
      (IsAlgClosed.splits P).eval_eq_prod_roots (t : ℂ)
    have hprod_nz : (P.roots.map fun α ↦ (t : ℂ) - α).prod ≠ 0 :=
      fun hp ↦ ht (by rw [heval, hp, mul_zero])
    have hnorm_prod : ‖(P.roots.map fun α ↦ (t : ℂ) - α).prod‖ =
        (P.roots.map fun α ↦ ‖α - (t : ℂ)‖).prod := by
      rw [multiset_norm_prod, Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun α _ ↦ norm_sub_rev (t : ℂ) α)
    have hfac_pos : ∀ x ∈ P.roots.map (fun α ↦ ‖α - (t : ℂ)‖), 0 < x := fun x hx ↦ by
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx
      rw [norm_sub_rev]
      exact norm_pos_iff.mpr fun h0 ↦
        hprod_nz (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨α, hα, h0⟩))
    dsimp only [rhsFn]
    rw [heval, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hlc) (norm_ne_zero_iff.mpr hprod_nz),
      hnorm_prod, multiset_log_prod_pos hfac_pos, Multiset.map_map, Function.comp_def]
  have hint_P : Integrable (fun t : ℝ ↦ Real.log ‖P.eval (t : ℂ)‖) μ :=
    ((integrable_const _).add hint_sum).congr hae_eq
  refine ⟨hint_P, hzero, ?_⟩
  rw [← integral_congr_ae hae_eq, integral_add (integrable_const _) hint_sum, integral_const,
    probReal_univ, one_smul, heq_sum]

/-- Fubini root-average identity: for a Borel probability measure $\mu$ vanishing outside $[a, b]$
and $P \in \mathbb{C}[X]$ of degree $n = \deg P \ge 1$, the extended integral of $\log|P(t)|$
equals $n (L(P) + \int U_\mu\, d\nu_P)$. -/
theorem extLogIntegral_poly_eq {a b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0) {P : ℂ[X]} (hd : 1 ≤ P.natDegree) :
    (∫⁻ t : ℝ, posLogNorm ‖P.eval (t : ℂ)‖ ∂μ).toEReal -
        (∫⁻ t : ℝ, negLogNorm ‖P.eval (t : ℂ)‖ ∂μ).toEReal =
      ((P.natDegree : ℝ) : EReal) * ((normLogLead P : EReal) + rootPotentialAvg μ P) := by
  have hrhs : ((P.natDegree : ℝ) : EReal) * ((normLogLead P : EReal) + rootPotentialAvg μ P) =
      (Real.log ‖P.leadingCoeff‖ : EReal) + (P.roots.map (extLogPotential μ)).sum := by
    rw [EReal.left_distrib_of_nonneg_of_ne_top
        (EReal.coe_nonneg.mpr (Nat.cast_nonneg _)) (EReal.coe_ne_top _),
      ← EReal.coe_mul, mul_normLogLead hd, mul_rootPotentialAvg hd]
  rw [hrhs]
  by_cases hbot : ∃ α ∈ P.roots, extLogPotential μ α = ⊥
  · obtain ⟨α, hα, hα_bot⟩ := hbot
    have hrhs_bot : (Real.log ‖P.leadingCoeff‖ : EReal) +
        (P.roots.map (extLogPotential μ)).sum = ⊥ := by
      rw [multiset_sum_eq_bot_of_mem_bot (Multiset.mem_map.mpr ⟨α, hα, hα_bot⟩), EReal.add_bot]
    have hneg_α : (∫⁻ t : ℝ, negLogNorm ‖α - (t : ℂ)‖ ∂μ) = ⊤ := by
      by_contra hne
      have hpos_α := lintegral_posLogNorm_sub_ne_top hsupp α
      have hfin : extLogPotential μ α =
          (((∫⁻ t : ℝ, posLogNorm ‖α - (t : ℂ)‖ ∂μ).toReal -
            (∫⁻ t : ℝ, negLogNorm ‖α - (t : ℂ)‖ ∂μ).toReal : ℝ) : EReal) := by
        rw [extLogPotential, EReal.coe_sub, EReal.coe_ennreal_toReal hpos_α,
          EReal.coe_ennreal_toReal hne]
      exact EReal.coe_ne_bot _ (hfin.symm.trans hα_bot)
    have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hd
    obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr ((mem_roots hP0).mp hα)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      (Q.continuous.comp Complex.continuous_ofReal).norm.continuousOn
    let K : ℝ := max 1 C
    have hae_le : ∀ᵐ (t : ℝ) ∂μ,
        negLogNorm ‖α - (t : ℂ)‖ ≤
          negLogNorm ‖P.eval (t : ℂ)‖ + ENNReal.ofReal (Real.log K) := by
      filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with t ht
      refine negLogNorm_le_add_of_mul (norm_nonneg _) (le_max_left 1 C) ?_
      have hev : ‖P.eval (t : ℂ)‖ = ‖Q.eval (t : ℂ)‖ * ‖α - (t : ℂ)‖ := by
        rw [hQ, eval_mul, eval_sub, eval_X, eval_C, norm_mul, norm_sub_rev, mul_comm]
      rw [hev]
      exact mul_le_mul_of_nonneg_right
        ((Real.le_norm_self _).trans ((hC t ht).trans (le_max_right 1 C))) (norm_nonneg _)
    have hneg_P : (∫⁻ t : ℝ, negLogNorm ‖P.eval (t : ℂ)‖ ∂μ) = ⊤ := by
      have hineq := lintegral_mono_ae hae_le
      rw [hneg_α, lintegral_add_right _ measurable_const, lintegral_const, top_le_iff,
        ENNReal.add_eq_top] at hineq
      exact hineq.resolve_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ))
    rw [hrhs_bot, hneg_P, EReal.coe_ennreal_top, EReal.sub_top]
  · push Not at hbot
    obtain ⟨hint_P, hzero_P, heq_P⟩ := poly_eval_log_ae_and_integrable hsupp hd hbot
    rw [extLogIntegral_eq_coe_integral hint_P hzero_P, heq_P, EReal.coe_add,
      ← multiset_sum_coe_real, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun α hα ↦
      (integrable_log_norm_sub_and_eq_of_extLogPotential_ne_bot hsupp (hbot α hα)).2.2.symm

/-- Upper bound $n (L(P) + \int U_\mu\, d\nu_P) \le \log M$ whenever $\mu$ is a Borel probability
measure vanishing outside $[a, b]$ and $|P(t)| \le M$ on $[a, b]$ ($M > 0$, $\deg P \ge 1$). -/
theorem mul_normLogLead_add_rootPotentialAvg_le_log {a b : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) {P : ℂ[X]} (hd : 1 ≤ P.natDegree)
    {M : ℝ} (hM : 0 < M) (hbound : ∀ t ∈ Icc a b, ‖P.eval (t : ℂ)‖ ≤ M) :
    ((P.natDegree : ℝ) : EReal) * ((normLogLead P : EReal) + rootPotentialAvg μ P) ≤
      (Real.log M : EReal) := by
  by_cases hbot : ∃ α ∈ P.roots, extLogPotential μ α = ⊥
  · obtain ⟨α, hα, hα_bot⟩ := hbot
    rw [EReal.left_distrib_of_nonneg_of_ne_top
        (EReal.coe_nonneg.mpr (Nat.cast_nonneg _)) (EReal.coe_ne_top _),
      ← EReal.coe_mul, mul_normLogLead hd, mul_rootPotentialAvg hd,
      multiset_sum_eq_bot_of_mem_bot (Multiset.mem_map.mpr ⟨α, hα, hα_bot⟩), EReal.add_bot]
    exact bot_le
  · push Not at hbot
    obtain ⟨hint_P, hzero_P, _⟩ := poly_eval_log_ae_and_integrable hsupp hd hbot
    rw [← extLogIntegral_poly_eq hsupp hd, extLogIntegral_eq_coe_integral hint_P hzero_P,
      EReal.coe_le_coe_iff]
    have hae_log : ∀ᵐ (t : ℝ) ∂μ, Real.log ‖P.eval (t : ℂ)‖ ≤ Real.log M := by
      filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp,
        ae_ne_zero_of_setOf_eq_zero hzero_P] with t ht hnz
      exact Real.strictMonoOn_log.monotoneOn (norm_pos_iff.mpr hnz) hM (hbound t ht)
    calc (∫ t : ℝ, Real.log ‖P.eval (t : ℂ)‖ ∂μ)
        ≤ ∫ _t : ℝ, Real.log M ∂μ := integral_mono_ae hint_P (integrable_const _) hae_log
      _ = Real.log M := by rw [integral_const, probReal_univ, one_smul]

private noncomputable def unnormRootPotential (μ : Measure ℝ) (Q : ℂ[X]) : EReal :=
  (Real.log ‖Q.leadingCoeff‖ : EReal) + (Q.roots.map (extLogPotential μ)).sum

private lemma unnormRootPotential_one (μ : Measure ℝ) : unnormRootPotential μ 1 = 0 := by
  simp [unnormRootPotential]

private lemma unnormRootPotential_eq_mul (μ : Measure ℝ) {Q : ℂ[X]} (hd : 1 ≤ Q.natDegree) :
    unnormRootPotential μ Q =
      ((Q.natDegree : ℝ) : EReal) * ((normLogLead Q : EReal) + rootPotentialAvg μ Q) := by
  rw [EReal.left_distrib_of_nonneg_of_ne_top
      (EReal.coe_nonneg.mpr (Nat.cast_nonneg _)) (EReal.coe_ne_top _),
    ← EReal.coe_mul, mul_normLogLead hd, mul_rootPotentialAvg hd, unnormRootPotential]

private lemma ereal_coe_add_comm_four (r₁ r₂ : ℝ) {s₁ s₂ : EReal} (hs₁ : s₁ ≠ ⊤) (hs₂ : s₂ ≠ ⊤) :
    ((r₁ + r₂ : ℝ) : EReal) + (s₁ + s₂) = ((r₁ : EReal) + s₁) + ((r₂ : EReal) + s₂) := by
  cases s₁
  · simp
  · cases s₂
    · simp
    · norm_cast; ring
    · exact (hs₂ rfl).elim
  · exact (hs₁ rfl).elim

private lemma unnormRootPotential_mul {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0) {Q₁ Q₂ : ℂ[X]} (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) :
    unnormRootPotential μ (Q₁ * Q₂) = unnormRootPotential μ Q₁ + unnormRootPotential μ Q₂ := by
  have hlc₁ : ‖Q₁.leadingCoeff‖ ≠ 0 := norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hQ₁)
  have hlc₂ : ‖Q₂.leadingCoeff‖ ≠ 0 := norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hQ₂)
  have hs₁ : (Q₁.roots.map (extLogPotential μ)).sum ≠ ⊤ := multiset_sum_ne_top fun x hx ↦ by
    obtain ⟨α, _, rfl⟩ := Multiset.mem_map.mp hx; exact extLogPotential_ne_top hsupp α
  have hs₂ : (Q₂.roots.map (extLogPotential μ)).sum ≠ ⊤ := multiset_sum_ne_top fun x hx ↦ by
    obtain ⟨α, _, rfl⟩ := Multiset.mem_map.mp hx; exact extLogPotential_ne_top hsupp α
  rw [unnormRootPotential, leadingCoeff_mul, norm_mul, Real.log_mul hlc₁ hlc₂,
    Polynomial.roots_mul (mul_ne_zero hQ₁ hQ₂), Multiset.map_add, Multiset.sum_add]
  exact ereal_coe_add_comm_four _ _ hs₁ hs₂

private lemma unnormRootPotential_pow {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0) {Q : ℂ[X]} (hQ : Q ≠ 0) (e : ℕ) :
    unnormRootPotential μ (Q ^ e) = ((e : ℝ) : EReal) * unnormRootPotential μ Q := by
  induction e with
  | zero => simp [unnormRootPotential_one]
  | succ e ih =>
    rw [pow_succ', unnormRootPotential_mul hsupp hQ (pow_ne_zero e hQ), ih, Nat.cast_succ,
      EReal.coe_add, EReal.coe_one,
      EReal.right_distrib_of_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg e)) zero_le_one,
      one_mul, add_comm]

/-- Multiplicative factorization of $n(L(P) + \int U_\mu\, d\nu_P)$ over
$P = \prod_{i \in s} F_i^{e_i}$ with $e_i \ge 1$ and $\deg F_i \ge 1$. -/
theorem mul_normLogLead_add_rootPotentialAvg_prod_pow {ι : Type*} {a b : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) (s : Finset ι) {F : ι → ℂ[X]} {e : ι → ℕ}
    (he : ∀ i ∈ s, 1 ≤ e i) (hF : ∀ i ∈ s, 1 ≤ (F i).natDegree) {P : ℂ[X]}
    (hP : P = ∏ i ∈ s, F i ^ e i) :
    ((P.natDegree : ℝ) : EReal) * ((normLogLead P : EReal) + rootPotentialAvg μ P) =
      ∑ i ∈ s, (((e i * (F i).natDegree : ℕ) : ℝ) : EReal) *
        ((normLogLead (F i) : EReal) + rootPotentialAvg μ (F i)) := by
  classical
  subst hP
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hFnz : ∀ i ∈ s, F i ≠ 0 := fun i hi h0 ↦ by have := hF i hi; simp [h0] at this
    have hdeg_pos : 1 ≤ (∏ i ∈ s, F i ^ e i).natDegree := by
      rw [Polynomial.natDegree_prod _ _ fun i hi ↦ pow_ne_zero _ (hFnz i hi)]
      obtain ⟨i₀, hi₀⟩ := hne
      refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ Nat.zero_le _) hi₀)
      rw [Polynomial.natDegree_pow]; exact Nat.mul_le_mul (he i₀ hi₀) (hF i₀ hi₀)
    rw [← unnormRootPotential_eq_mul μ hdeg_pos]
    have hprod_eq : ∀ t : Finset ι, (∀ i ∈ t, F i ≠ 0) →
        unnormRootPotential μ (∏ i ∈ t, F i ^ e i) =
          ∑ i ∈ t, unnormRootPotential μ (F i ^ e i) := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp [unnormRootPotential_one]
      | insert j t hj ih =>
        intro hFt
        rw [Finset.prod_insert hj, Finset.sum_insert hj,
          unnormRootPotential_mul hsupp (pow_ne_zero _ (hFt j (mem_insert_self j t)))
            (Finset.prod_ne_zero_iff.mpr fun i hi ↦
              pow_ne_zero _ (hFt i (mem_insert_of_mem hi))),
          ih fun i hi ↦ hFt i (mem_insert_of_mem hi)]
    rw [hprod_eq s hFnz]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [unnormRootPotential_pow hsupp (hFnz i hi), unnormRootPotential_eq_mul μ (hF i hi),
      Nat.cast_mul, EReal.coe_mul, mul_assoc]

end Fubini

section ProjectionAndHarmonicity

/-- Orthogonal projection $\mathrm{proj}_{[a, b]}(z) = \min(b, \max(a, \mathrm{Re}\, z))$ onto
$[a, b]$. -/
def projIccReal (a b : ℝ) (z : ℂ) : ℝ := min b (max a z.re)

theorem projIccReal_def (a b : ℝ) (z : ℂ) : projIccReal a b z = min b (max a z.re) := by rfl

/-- Whenever $a \le b$, `projIccReal a b z` belongs to $[a, b]$. -/
theorem projIccReal_mem_Icc {a b : ℝ} (hab : a ≤ b) (z : ℂ) : projIccReal a b z ∈ Icc a b :=
  ⟨le_min hab (le_max_left a z.re), min_le_left b (max a z.re)⟩

@[simp, grind =]
theorem projIccReal_ofReal_of_mem {a b x : ℝ} (hx : x ∈ Icc a b) :
    projIccReal a b (x : ℂ) = x := by simp [projIccReal, max_eq_right hx.1, min_eq_right hx.2]

private lemma sq_norm_sub_projIccReal_add_le {a b : ℝ} (hab : a ≤ b) (z : ℂ) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ‖z - (projIccReal a b z : ℂ)‖ ^ 2 + ‖(projIccReal a b z : ℂ) - (t : ℂ)‖ ^ 2 ≤
      ‖z - (t : ℂ)‖ ^ 2 := by
  let p := projIccReal a b z
  have hprod : 0 ≤ (z.re - p) * (p - t) := by
    dsimp [p, projIccReal]
    rcases le_total a z.re with ha | ha
    · rw [max_eq_right ha]
      rcases le_total b z.re with hb | hb
      · rw [min_eq_left hb]; exact mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ht.2)
      · rw [min_eq_right hb]; simp
    · rw [max_eq_left ha, min_eq_right hab]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha) (sub_nonpos.mpr ht.1)
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hsq (z - (p : ℂ)), hsq ((p : ℂ) - (t : ℂ)), hsq (z - (t : ℂ))]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  nlinarith

/-- Orthogonal projection onto $[a, b]$ contracts distances to every $t \in [a, b]$:
$|\mathrm{proj}_{[a, b]}(z) - t| \le |z - t|$. -/
theorem norm_projIccReal_sub_le {a b : ℝ} (hab : a ≤ b) (z : ℂ) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖(projIccReal a b z : ℂ) - (t : ℂ)‖ ≤ ‖z - (t : ℂ)‖ := by
  nlinarith [sq_norm_sub_projIccReal_add_le hab z ht, sq_nonneg ‖z - (projIccReal a b z : ℂ)‖,
    norm_nonneg (z - (t : ℂ))]

/-- Distance from $z \in \mathbb{C}$ to its projection on $[a, b]$ is at most $|z - t|$ for all
$t \in [a, b]$. -/
theorem norm_sub_projIccReal_le_norm_sub {a b : ℝ} (hab : a ≤ b) (z : ℂ) {t : ℝ}
    (ht : t ∈ Icc a b) : ‖z - (projIccReal a b z : ℂ)‖ ≤ ‖z - (t : ℂ)‖ := by
  nlinarith [sq_norm_sub_projIccReal_add_le hab z ht,
    sq_nonneg ‖(projIccReal a b z : ℂ) - (t : ℂ)‖, norm_nonneg (z - (t : ℂ))]

/-- Projection monotonicity: for any Borel measure $\mu$ vanishing outside $[a, b]$ ($a \le b$),
$U_\mu(\mathrm{proj}_{[a, b]}(z)) \le U_\mu(z)$. -/
theorem extLogPotential_projIccReal_le {a b : ℝ} (hab : a ≤ b) {μ : Measure ℝ}
    (hsupp : μ (Icc a b)ᶜ = 0) (z : ℂ) :
    extLogPotential μ (projIccReal a b z : ℂ) ≤ extLogPotential μ z := by
  have hae := ae_mem_Icc_of_compl_eq_zero hsupp
  have hpos : (∫⁻ t : ℝ, posLogNorm ‖(projIccReal a b z : ℂ) - (t : ℂ)‖ ∂μ) ≤
      ∫⁻ t : ℝ, posLogNorm ‖z - (t : ℂ)‖ ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with t ht using posLogNorm_mono (norm_nonneg _)
      (norm_projIccReal_sub_le hab z ht)
  have hneg : (∫⁻ t : ℝ, negLogNorm ‖z - (t : ℂ)‖ ∂μ) ≤
      ∫⁻ t : ℝ, negLogNorm ‖(projIccReal a b z : ℂ) - (t : ℂ)‖ ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with t ht using negLogNorm_anti (norm_nonneg _)
      (norm_projIccReal_sub_le hab z ht)
  exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos)
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hneg)

private lemma abs_log_le_of_Icc {δ M u : ℝ} (hδ : 0 < δ) (hu₁ : δ ≤ u) (hu₂ : u ≤ M) :
    ‖Real.log u‖ ≤ max |Real.log δ| |Real.log M| := by
  rw [Real.norm_eq_abs, abs_le]
  have hlo := Real.log_le_log hδ hu₁
  have hhi := Real.log_le_log (hδ.trans_le hu₁) hu₂
  exact ⟨by linarith [neg_abs_le (Real.log δ), le_max_left |Real.log δ| |Real.log M|],
    by linarith [le_abs_self (Real.log M), le_max_right |Real.log δ| |Real.log M|]⟩

/-- Continuity of `realLogPotential μ` on $\mathbb{C} \setminus [a, b]$ for any finite Borel
measure $\mu$ vanishing outside $[a, b]$. -/
theorem continuousOn_realLogPotential {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0) :
    ContinuousOn (realLogPotential μ) {z : ℂ | ∀ t ∈ Icc a b, z ≠ (t : ℂ)} := by
  intro z₀ hz₀
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_or_ge b a with hba | hab
  · have hμ : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero]; simpa [Icc_eq_empty hba.not_ge] using hsupp
    subst hμ
    rw [show realLogPotential (0 : Measure ℝ) = fun _ : ℂ ↦ (0 : ℝ) from
      funext realLogPotential_zero_measure]
    exact continuous_const.continuousAt
  · let p₀ := projIccReal a b z₀
    have hp₀ : p₀ ∈ Icc a b := projIccReal_mem_Icc hab z₀
    let δ : ℝ := ‖z₀ - (p₀ : ℂ)‖ / 2
    have hδ : 0 < δ := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz₀ p₀ hp₀)))
    let M : ℝ := ‖z₀‖ + δ + max |a| |b| + 1
    let C : ℝ := max |Real.log δ| |Real.log M|
    have hae_mem := ae_mem_Icc_of_compl_eq_zero hsupp
    refine continuousAt_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
    · exact Eventually.of_forall fun _ ↦
        (Real.measurable_log.comp
          (continuous_const.sub Complex.continuous_ofReal).norm.measurable).aestronglyMeasurable
    · filter_upwards [closedBall_mem_nhds z₀ hδ] with w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      filter_upwards [hae_mem] with t ht
      have hzt : 2 * δ ≤ ‖z₀ - (t : ℂ)‖ := by
        have := norm_sub_projIccReal_le_norm_sub hab z₀ ht; dsimp [δ, p₀]; linarith
      have htri : ‖z₀ - (t : ℂ)‖ ≤ ‖w - z₀‖ + ‖w - (t : ℂ)‖ := by
        have h := norm_add_le (z₀ - w) (w - (t : ℂ))
        rwa [sub_add_sub_cancel, norm_sub_rev z₀ w] at h
      have ht_abs : ‖(t : ℂ)‖ ≤ max |a| |b| := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ht.1],
          by linarith [le_abs_self b, le_max_right |a| |b|, ht.2]⟩
      have hhi : ‖w - (t : ℂ)‖ ≤ M := by
        have h1 := norm_add_le (w - z₀) (z₀ - (t : ℂ))
        have h2 := norm_sub_le z₀ (t : ℂ)
        rw [sub_add_sub_cancel] at h1; dsimp [M]; linarith
      exact abs_log_le_of_Icc hδ (by linarith) hhi
    · filter_upwards [hae_mem] with t ht
      exact ContinuousAt.log (continuous_id.sub continuous_const).norm.continuousAt
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz₀ t ht)))

/-- Circle-average harmonicity of `realLogPotential μ`: when $\mu$ is a finite Borel measure
vanishing outside $[a, b]$, $R > 0$, and $|c - t| > R$ for all $t \in [a, b]$, the circle average
of `realLogPotential μ` on $\partial B(c, R)$ equals `realLogPotential μ c`. -/
theorem circleAverage_realLogPotential_eq {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hdisj : ∀ t ∈ Icc a b, R < ‖c - (t : ℂ)‖) :
    Real.circleAverage (realLogPotential μ) c R = realLogPotential μ c := by
  rcases lt_or_ge b a with hba | hab
  · have hμ : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero]; simpa [Icc_eq_empty hba.not_ge] using hsupp
    subst hμ; simp [realLogPotential_zero_measure, Real.circleAverage_def]
  · let ν : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
    have _ : IsFiniteMeasure ν :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    let p := projIccReal a b c
    let δ : ℝ := ‖c - (p : ℂ)‖ - R
    have hδ : 0 < δ := sub_pos.mpr (hdisj p (projIccReal_mem_Icc hab c))
    let M : ℝ := ‖c‖ + R + max |a| |b| + 1
    let C : ℝ := max |Real.log δ| |Real.log M|
    let F : ℝ → ℝ → ℝ := fun θ t ↦ Real.log ‖circleMap c R θ - (t : ℂ)‖
    have hF_meas : Measurable (Function.uncurry F) :=
      Real.measurable_log.comp ((((continuous_circleMap c R).comp continuous_fst).sub
        (Complex.continuous_ofReal.comp continuous_snd)).norm.measurable)
    have hae_mem := ae_mem_Icc_of_compl_eq_zero hsupp
    have hae_prod : ∀ᵐ x : ℝ × ℝ ∂(ν.prod μ), x.2 ∈ Icc a b :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hae_mem
    have hF_int : Integrable (Function.uncurry F) (ν.prod μ) := by
      refine Integrable.mono' (integrable_const C) hF_meas.aestronglyMeasurable ?_
      filter_upwards [hae_prod] with ⟨θ, t⟩ ht
      have hct : R + δ ≤ ‖c - (t : ℂ)‖ := by
        have := norm_sub_projIccReal_le_norm_sub hab c ht; dsimp [δ, p]; linarith
      have hcm : ‖circleMap c R θ - c‖ = R := by
        rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR]
      have htri : ‖c - (t : ℂ)‖ ≤ R + ‖circleMap c R θ - (t : ℂ)‖ := by
        have h := norm_add_le (c - circleMap c R θ) (circleMap c R θ - (t : ℂ))
        rwa [sub_add_sub_cancel, norm_sub_rev c (circleMap c R θ), hcm] at h
      have ht_abs : ‖(t : ℂ)‖ ≤ max |a| |b| := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ht.1],
          by linarith [le_abs_self b, le_max_right |a| |b|, ht.2]⟩
      have hhi : ‖circleMap c R θ - (t : ℂ)‖ ≤ M := by
        have h1 := norm_add_le (circleMap c R θ - c) (c - (t : ℂ))
        have h2 := norm_sub_le c (t : ℂ)
        rw [sub_add_sub_cancel, hcm] at h1; dsimp [M]; linarith
      exact abs_log_le_of_Icc hδ (by linarith) hhi
    rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    change (2 * Real.pi)⁻¹ * ∫ θ, (∫ t, F θ t ∂μ) ∂ν = realLogPotential μ c
    rw [MeasureTheory.integral_integral_swap hF_int, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae_mem] with t ht
    have havg : (2 * Real.pi)⁻¹ * ∫ θ, F θ t ∂ν =
        Real.circleAverage (fun z ↦ Real.log ‖z - (t : ℂ)‖) c R := by
      rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [havg, circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hR.ne']
    have hgt1 : 1 < R⁻¹ * ‖c - (t : ℂ)‖ := (one_lt_inv_mul₀ hR).mpr (hdisj t ht)
    have hpos_prod : 0 < R⁻¹ * ‖c - (t : ℂ)‖ := zero_lt_one.trans hgt1
    rw [Real.posLog_eq_log (by rw [abs_of_pos hpos_prod]; exact hgt1.le),
      Real.log_mul (inv_ne_zero hR.ne') ((hR.trans (hdisj t ht)).ne'), Real.log_inv]
    ring

end ProjectionAndHarmonicity

/-! ### 3. Coprime Integer Resultant Lower Bound -/

section CoprimeResultant

private lemma isPrimitive_of_irreducible_of_pos_natDegree {P : ℤ[X]} (hP : Irreducible P)
    (hd : 1 ≤ P.natDegree) : P.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  rintro r ⟨S, hS⟩
  rcases hP.isUnit_or_isUnit hS with hu | hu
  · exact Polynomial.isUnit_C.mp hu
  · exfalso
    have hdegP : P.natDegree ≤ (C r).natDegree + S.natDegree := hS ▸ Polynomial.natDegree_mul_le
    rw [Polynomial.natDegree_C, Polynomial.natDegree_eq_zero_of_isUnit hu, add_zero] at hdegP
    omega

/-- Non-associated irreducible polynomials $R, Q \in \mathbb{Z}[X]$ of positive degrees have
nonzero Sylvester resultant $\mathrm{Res}(R, Q) \ne 0$. -/
theorem resultant_ne_zero_of_irreducible_not_associated {R Q : ℤ[X]} (hR : Irreducible R)
    (hQ : Irreducible Q) (hdR : 1 ≤ R.natDegree) (hdQ : 1 ≤ Q.natDegree)
    (hnotAssoc : ¬ Associated R Q) : R.resultant Q ≠ 0 := by
  have hprimR : R.IsPrimitive := isPrimitive_of_irreducible_of_pos_natDegree hR hdR
  have hprimQ : Q.IsPrimitive := isPrimitive_of_irreducible_of_pos_natDegree hQ hdQ
  have hirrR : Irreducible (R.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprimR).mp hR
  have hirrQ : Irreducible (Q.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprimQ).mp hQ
  have hndvd : ¬ R.map (Int.castRingHom ℚ) ∣ Q.map (Int.castRingHom ℚ) := fun hdvdQ ↦ by
    have hassocQ := hirrR.associated_of_dvd hirrQ hdvdQ
    exact hnotAssoc (dvd_dvd_iff_associated.mp
      ⟨(IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast R Q hprimR).mpr hassocQ.dvd,
       (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q R hprimQ).mpr hassocQ.symm.dvd⟩)
  have hresQ : (R.map (Int.castRingHom ℚ)).resultant (Q.map (Int.castRingHom ℚ)) ≠ 0 :=
    Polynomial.resultant_ne_zero _ _ (hirrR.coprime_iff_not_dvd.mpr hndvd)
  rw [Polynomial.resultant_map_of_natDegree_eq (Int.castRingHom ℚ)
    (natDegree_map_eq_of_injective (RingHom.injective_int _) R)
    (natDegree_map_eq_of_injective (RingHom.injective_int _) Q), Int.coe_castRingHom] at hresQ
  exact Int.cast_ne_zero.mp hresQ

/-- Integrality lower bound $|\mathrm{Res}(R, Q)| \ge 1$ for non-associated irreducible polynomials
$R, Q \in \mathbb{Z}[X]$ of positive degrees. -/
theorem one_le_abs_resultant_of_irreducible_not_associated {R Q : ℤ[X]} (hR : Irreducible R)
    (hQ : Irreducible Q) (hdR : 1 ≤ R.natDegree) (hdQ : 1 ≤ Q.natDegree)
    (hnotAssoc : ¬ Associated R Q) : (1 : ℤ) ≤ |R.resultant Q| :=
  Int.one_le_abs (resultant_ne_zero_of_irreducible_not_associated hR hQ hdR hdQ hnotAssoc)

private lemma multiset_prod_eval_norm_eq (Q : ℂ[X]) (s : Multiset ℂ) :
    (s.map fun α ↦ ‖Q.eval α‖).prod =
      ‖Q.leadingCoeff‖ ^ Multiset.card s * ((s ×ˢ Q.roots).map fun pq ↦ ‖pq.1 - pq.2‖).prod := by
  have heval_norm : ∀ α : ℂ,
      ‖Q.eval α‖ = ‖Q.leadingCoeff‖ * (Q.roots.map fun β ↦ ‖α - β‖).prod := fun α ↦ by
    rw [(IsAlgClosed.splits Q).eval_eq_prod_roots α, norm_mul, multiset_norm_prod,
      Multiset.map_map]
    rfl
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.cons_product, Multiset.map_add,
      Multiset.prod_add, Multiset.card_cons, pow_succ', heval_norm α, Multiset.map_map]
    have hhead : (Q.roots.map ((fun pq : ℂ × ℂ ↦ ‖pq.1 - pq.2‖) ∘ Prod.mk α)).prod =
        (Q.roots.map fun β ↦ ‖α - β‖).prod := rfl
    rw [hhead]; ring

private lemma norm_resultant_eq_leadingCoeff_pow_mul_prod_eval {R Q : ℂ[X]} (hR : R ≠ 0)
    (hQ : Q ≠ 0) :
    ‖R.resultant Q‖ =
      ‖R.leadingCoeff‖ ^ Q.natDegree * (R.roots.map fun α ↦ ‖Q.eval α‖).prod := by
  rw [Polynomial.norm_resultant_eq_prod_roots_sub hR hQ, multiset_prod_eval_norm_eq Q R.roots,
    ← (IsAlgClosed.splits R).natDegree_eq_card_roots, ← mul_assoc]

/-- For non-associated irreducible polynomials $R, Q \in \mathbb{Z}[X]$ of positive degrees,
$Q(\alpha) \ne 0$ at every complex root $\alpha$ of $R$. -/
theorem eval_map_ne_zero_of_irreducible_not_associated {R Q : ℤ[X]} (hR : Irreducible R)
    (hQ : Irreducible Q) (hdR : 1 ≤ R.natDegree) (hdQ : 1 ≤ Q.natDegree)
    (hnotAssoc : ¬ Associated R Q) :
    ∀ α ∈ (R.map (algebraMap ℤ ℂ)).roots, (Q.map (algebraMap ℤ ℂ)).eval α ≠ 0 := by
  intro α hα hev
  have hdegR : (R.map (algebraMap ℤ ℂ)).natDegree = R.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) R
  have hdegQ : (Q.map (algebraMap ℤ ℂ)).natDegree = Q.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) Q
  have hRc0 : R.map (algebraMap ℤ ℂ) ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hdegR; omega
  have hQc0 : Q.map (algebraMap ℤ ℂ) ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hdegQ; omega
  have hresZ := resultant_ne_zero_of_irreducible_not_associated hR hQ hdR hdQ hnotAssoc
  have hresC : ‖(R.map (algebraMap ℤ ℂ)).resultant (Q.map (algebraMap ℤ ℂ))‖ ≠ 0 := by
    rw [Polynomial.resultant_map_of_natDegree_eq (algebraMap ℤ ℂ) hdegR hdegQ,
      show algebraMap ℤ ℂ (R.resultant Q) = (R.resultant Q : ℂ) from rfl, Complex.norm_intCast]
    exact_mod_cast abs_ne_zero.mpr hresZ
  rw [norm_resultant_eq_leadingCoeff_pow_mul_prod_eval hRc0 hQc0] at hresC
  apply hresC
  have hnorm0 : ‖(Q.map (algebraMap ℤ ℂ)).eval α‖ = 0 := by rw [hev, norm_zero]
  rw [Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨α, hα, hnorm0⟩), mul_zero]

/-- Logarithmic Poisson resultant identity for non-associated irreducible polynomials
$R, Q \in \mathbb{Z}[X]$ of positive degrees:
$d_Q\, L(R) + \int \log|Q|\, d\nu_R = (\log|\mathrm{Res}(R, Q)|) / d_R$. -/
theorem mul_normLogLead_add_rootLogEvalAvg_eq_log_resultant {R Q : ℤ[X]} (hR : Irreducible R)
    (hQ : Irreducible Q) (hdR : 1 ≤ R.natDegree) (hdQ : 1 ≤ Q.natDegree)
    (hnotAssoc : ¬ Associated R Q) :
    (((Q.natDegree : ℝ) * normLogLead (R.map (algebraMap ℤ ℂ)) : ℝ) : EReal) +
        rootLogEvalAvg (Q.map (algebraMap ℤ ℂ)) (R.map (algebraMap ℤ ℂ)) =
      ((Real.log |(R.resultant Q : ℝ)| / (R.natDegree : ℝ) : ℝ) : EReal) := by
  have hdegR : (R.map (algebraMap ℤ ℂ)).natDegree = R.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) R
  have hdegQ : (Q.map (algebraMap ℤ ℂ)).natDegree = Q.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) Q
  have hdRc : 1 ≤ (R.map (algebraMap ℤ ℂ)).natDegree := by omega
  have hRc0 : R.map (algebraMap ℤ ℂ) ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hdegR; omega
  have hQc0 : Q.map (algebraMap ℤ ℂ) ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hdegQ; omega
  have hne := eval_map_ne_zero_of_irreducible_not_associated hR hQ hdR hdQ hnotAssoc
  rw [rootLogEvalAvg_eq_coe_of_forall_ne_zero hdRc hne, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  have hnorm_res : |(R.resultant Q : ℝ)| =
      ‖(R.map (algebraMap ℤ ℂ)).resultant (Q.map (algebraMap ℤ ℂ))‖ := by
    rw [Polynomial.resultant_map_of_natDegree_eq (algebraMap ℤ ℂ) hdegR hdegQ,
      show algebraMap ℤ ℂ (R.resultant Q) = (R.resultant Q : ℂ) from rfl, Complex.norm_intCast]
  have hlc_pos : 0 < ‖(R.map (algebraMap ℤ ℂ)).leadingCoeff‖ :=
    norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hRc0)
  have hprod_pos : 0 < ((R.map (algebraMap ℤ ℂ)).roots.map
      fun α ↦ ‖(Q.map (algebraMap ℤ ℂ)).eval α‖).prod :=
    Multiset.prod_pos fun x hx ↦ by
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx; exact norm_pos_iff.mpr (hne α hα)
  rw [hnorm_res, norm_resultant_eq_leadingCoeff_pow_mul_prod_eval hRc0 hQc0,
    Real.log_mul (pow_pos hlc_pos _).ne' hprod_pos.ne', Real.log_pow, hdegQ,
    multiset_log_prod_pos fun x hx ↦ by
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx; exact norm_pos_iff.mpr (hne α hα),
    Multiset.map_map, Function.comp_def, normLogLead,
    ite_eq_right (by omega : (R.map (algebraMap ℤ ℂ)).natDegree ≠ 0), hdegR]
  have hdr_ne : (R.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hdr_ne]

/-- Nonnegativity $0 \le d_Q\, L(R) + \int \log|Q|\, d\nu_R$ for non-associated irreducible
polynomials $R, Q \in \mathbb{Z}[X]$ of positive degrees. -/
theorem zero_le_mul_normLogLead_add_rootLogEvalAvg {R Q : ℤ[X]} (hR : Irreducible R)
    (hQ : Irreducible Q) (hdR : 1 ≤ R.natDegree) (hdQ : 1 ≤ Q.natDegree)
    (hnotAssoc : ¬ Associated R Q) :
    (0 : EReal) ≤
      (((Q.natDegree : ℝ) * normLogLead (R.map (algebraMap ℤ ℂ)) : ℝ) : EReal) +
        rootLogEvalAvg (Q.map (algebraMap ℤ ℂ)) (R.map (algebraMap ℤ ℂ)) := by
  rw [mul_normLogLead_add_rootLogEvalAvg_eq_log_resultant hR hQ hdR hdQ hnotAssoc,
    ← EReal.coe_zero, EReal.coe_le_coe_iff]
  have h1 : (1 : ℝ) ≤ |(R.resultant Q : ℝ)| := by
    exact_mod_cast one_le_abs_resultant_of_irreducible_not_associated hR hQ hdR hdQ hnotAssoc
  exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)

end CoprimeResultant

/-! ### 4. Uniform Cell Measure and Unimodal Closed-Form Cell Potential -/

section CellPotential

/-- Normalized uniform Lebesgue measure $(b - a)^{-1} \mathrm{vol}|_{[a, b]}$ on $[a, b]$. -/
noncomputable def uniformCellMeasure (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((b - a)⁻¹) • volume.restrict (Icc a b)

theorem uniformCellMeasure_def (a b : ℝ) :
    uniformCellMeasure a b = ENNReal.ofReal ((b - a)⁻¹) • volume.restrict (Icc a b) := by rfl

/-- `uniformCellMeasure a b` is a finite Borel measure for all $a, b \in \mathbb{R}$. -/
instance instIsFiniteMeasureUniformCellMeasure (a b : ℝ) :
    IsFiniteMeasure (uniformCellMeasure a b) where
  measure_univ_lt_top := by
    simp [uniformCellMeasure, Real.volume_Icc,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top]

/-- When $a < b$, `uniformCellMeasure a b` is a Borel probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_uniformCellMeasure {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (uniformCellMeasure a b) where
  measure_univ := by
    have hsub : 0 < b - a := sub_pos.mpr hab
    rw [uniformCellMeasure, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
      smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hsub.le), inv_mul_cancel₀ hsub.ne',
      ENNReal.ofReal_one]

/-- The uniform cell measure on $[a, b]$ assigns measure zero to $[a, b]^c$. -/
@[simp, grind =]
theorem uniformCellMeasure_compl_Icc (a b : ℝ) : (uniformCellMeasure a b) (Icc a b)ᶜ = 0 := by
  simp [uniformCellMeasure, Measure.restrict_apply measurableSet_Icc.compl]

/-- Auxiliary primitive $g(u) = u \log|u| - u$ ($g(0) = 0$) for the uniform cell potential. -/
noncomputable def cellPotentialAux (u : ℝ) : ℝ :=
  if u = 0 then 0 else u * Real.log |u| - u

theorem cellPotentialAux_def (u : ℝ) :
    cellPotentialAux u = if u = 0 then 0 else u * Real.log |u| - u := by rfl

@[simp, grind =]
theorem cellPotentialAux_zero : cellPotentialAux 0 = 0 := by simp [cellPotentialAux]

private lemma cellPotentialAux_eq (u : ℝ) : cellPotentialAux u = u * Real.log u - u := by
  by_cases hu : u = 0 <;> simp [cellPotentialAux, hu, Real.log_abs]

/-- Odd symmetry $g(-u) = -g(u)$ of `cellPotentialAux`. -/
@[simp, grind =]
theorem cellPotentialAux_neg (u : ℝ) : cellPotentialAux (-u) = -cellPotentialAux u := by
  simp only [cellPotentialAux_eq, Real.log_neg_eq_log]; ring

/-- Continuity of $g(u) = u \log|u| - u$ ($g(0) = 0$) on $\mathbb{R}$. -/
theorem continuous_cellPotentialAux : Continuous cellPotentialAux := by
  rw [show cellPotentialAux = fun u : ℝ ↦ u * Real.log u - u from funext cellPotentialAux_eq]
  exact Real.continuous_mul_log.sub continuous_id

/-- Differentiability of `cellPotentialAux` at $u \ne 0$, with derivative $g'(u) = \log|u|$. -/
theorem hasDerivAt_cellPotentialAux {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt cellPotentialAux (Real.log |u|) u := by
  rw [show cellPotentialAux = fun x : ℝ ↦ x * Real.log x - x from funext cellPotentialAux_eq,
    Real.log_abs]
  simpa using! (Real.hasDerivAt_mul_log hu).sub (hasDerivAt_id u)

/-- Closed-form uniform cell potential $\psi_{[a, b]}(x) = (g(x - a) - g(x - b)) / (b - a)$. -/
noncomputable def cellPotential (a b x : ℝ) : ℝ :=
  (cellPotentialAux (x - a) - cellPotentialAux (x - b)) / (b - a)

theorem cellPotential_def (a b x : ℝ) :
    cellPotential a b x = (cellPotentialAux (x - a) - cellPotentialAux (x - b)) / (b - a) := by
  rfl

/-- Lebesgue integrability of $t \mapsto \log|x - t|$ on every compact interval $[a, b]$. -/
theorem integrableOn_log_abs_sub_Icc (a b x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.log |x - t|) (Icc a b) volume := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty hba.not_ge]
  · have hint : IntervalIntegrable (fun t : ℝ ↦ Real.log (x - t)) volume a b := by
      simpa only [sub_sub_cancel] using
        (intervalIntegral.intervalIntegrable_log' (a := x - a) (b := x - b)).comp_sub_left x
    simpa only [Real.log_abs] using (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hint

/-- Integrability of $t \mapsto \log|x - t|$ with respect to `uniformCellMeasure a b`. -/
theorem integrable_log_norm_sub_uniformCellMeasure (a b x : ℝ) :
    Integrable (fun t : ℝ ↦ Real.log ‖(x : ℂ) - (t : ℂ)‖) (uniformCellMeasure a b) := by
  have hfun : (fun t : ℝ ↦ Real.log ‖(x : ℂ) - (t : ℂ)‖) = fun t : ℝ ↦ Real.log |x - t| := by
    ext t; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hfun, uniformCellMeasure]
  exact (integrableOn_log_abs_sub_Icc a b x).integrable.smul_measure ENNReal.ofReal_ne_top

/-- Closed-form evaluation `realLogPotential (uniformCellMeasure a b) x = cellPotential a b x`
when $a < b$. -/
theorem realLogPotential_uniformCellMeasure_ofReal {a b : ℝ} (hab : a < b) (x : ℝ) :
    realLogPotential (uniformCellMeasure a b) (x : ℂ) = cellPotential a b x := by
  have hsub : 0 < b - a := sub_pos.mpr hab
  have hfun : (fun t : ℝ ↦ Real.log ‖(x : ℂ) - (t : ℂ)‖) = fun t : ℝ ↦ Real.log (x - t) := by
    ext t; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
  rw [realLogPotential, hfun, uniformCellMeasure, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hsub.le), MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_comp_sub_left Real.log x, integral_log, cellPotential,
    cellPotentialAux_eq, cellPotentialAux_eq, div_eq_inv_mul]
  ring

/-- Closed-form evaluation
`extLogPotential (uniformCellMeasure a b) x = (cellPotential a b x : EReal)` when $a < b$. -/
theorem extLogPotential_uniformCellMeasure_ofReal {a b : ℝ} (hab : a < b) (x : ℝ) :
    extLogPotential (uniformCellMeasure a b) (x : ℂ) = (cellPotential a b x : EReal) := by
  have hzero : (uniformCellMeasure a b) {t : ℝ | (t : ℂ) = (x : ℂ)} = 0 := by
    have hset : {t : ℝ | (t : ℂ) = (x : ℂ)} = {x} := by ext t; simp
    rw [hset, uniformCellMeasure, smul_apply, smul_eq_mul]
    exact mul_eq_zero_of_right _
      (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ {x}).trans_eq Real.volume_singleton))
  rw [extLogPotential_eq_coe_realLogPotential_of_integrable
    (integrable_log_norm_sub_uniformCellMeasure a b x) hzero,
    realLogPotential_uniformCellMeasure_ofReal hab x]

/-- For $a < b$, `extLogPotential (uniformCellMeasure a b) z ≠ ⊥` for every $z \in \mathbb{C}$. -/
theorem extLogPotential_uniformCellMeasure_ne_bot {a b : ℝ} (hab : a < b) (z : ℂ) :
    extLogPotential (uniformCellMeasure a b) z ≠ ⊥ := by
  have hle := extLogPotential_projIccReal_le hab.le (uniformCellMeasure_compl_Icc a b) z
  rw [extLogPotential_uniformCellMeasure_ofReal hab (projIccReal a b z)] at hle
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle

/-- Continuity of `cellPotential a b` on $\mathbb{R}$ when $a < b$. -/
theorem continuous_cellPotential {a b : ℝ} (hab : a < b) : Continuous (cellPotential a b) := by
  unfold cellPotential
  exact ((continuous_cellPotentialAux.comp (continuous_id.sub continuous_const)).sub
    (continuous_cellPotentialAux.comp (continuous_id.sub continuous_const))).div
      continuous_const fun _ ↦ sub_ne_zero.mpr hab.ne'

/-- Midpoint reflection symmetry $\psi_{[a, b]}(a + b - x) = \psi_{[a, b]}(x)$ when $a < b$. -/
theorem cellPotential_symm {a b : ℝ} (hab : a < b) (x : ℝ) :
    cellPotential a b (a + b - x) = cellPotential a b x := by
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have h1 : a + b - x - a = -(x - b) := by ring
  have h2 : a + b - x - b = -(x - a) := by ring
  rw [cellPotential, cellPotential, h1, h2, cellPotentialAux_neg, cellPotentialAux_neg]
  field_simp [hsub]; ring

private lemma hasDerivAt_cellPotential {a b x : ℝ} (hxa : x ≠ a) (hxb : x ≠ b) :
    HasDerivAt (cellPotential a b) ((Real.log |x - a| - Real.log |x - b|) / (b - a)) x := by
  have ha : HasDerivAt (fun y : ℝ ↦ cellPotentialAux (y - a)) (Real.log |x - a|) x := by
    simpa [Function.comp_def] using! (hasDerivAt_cellPotentialAux (sub_ne_zero.mpr hxa)).comp x
      ((hasDerivAt_id x).sub_const a)
  have hb : HasDerivAt (fun y : ℝ ↦ cellPotentialAux (y - b)) (Real.log |x - b|) x := by
    simpa [Function.comp_def] using! (hasDerivAt_cellPotentialAux (sub_ne_zero.mpr hxb)).comp x
      ((hasDerivAt_id x).sub_const b)
  simpa using! (ha.sub hb).div_const (b - a)

/-- Strict monotonicity of `cellPotential a b` on $[(a + b)/2, \infty)$ for $a < b$. -/
theorem strictMonoOn_cellPotential_Ici {a b : ℝ} (hab : a < b) :
    StrictMonoOn (cellPotential a b) (Ici ((a + b) / 2)) := by
  have hsub : 0 < b - a := sub_pos.mpr hab
  have hcont : Continuous (cellPotential a b) := continuous_cellPotential hab
  have hmono₁ : StrictMonoOn (cellPotential a b) (Icc ((a + b) / 2) b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hxa : x ≠ a := by linarith [hx.1]
    have hxb : x ≠ b := hx.2.ne
    rw [(hasDerivAt_cellPotential hxa hxb).deriv]
    refine div_pos (sub_pos.mpr ?_) hsub
    refine Real.log_lt_log (abs_pos.mpr (sub_ne_zero.mpr hxb)) ?_
    rw [abs_of_neg (sub_neg.mpr hx.2), abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
  have hmono₂ : StrictMonoOn (cellPotential a b) (Ici b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici b) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hxa : x ≠ a := by linarith [mem_Ioi.mp hx]
    have hxb : x ≠ b := (mem_Ioi.mp hx).ne'
    rw [(hasDerivAt_cellPotential hxa hxb).deriv]
    refine div_pos (sub_pos.mpr ?_) hsub
    refine Real.log_lt_log (abs_pos.mpr (sub_ne_zero.mpr hxb)) ?_
    rw [abs_of_pos (sub_pos.mpr hx), abs_of_pos (by linarith [mem_Ioi.mp hx])]; linarith
  intro x hx y hy hxy
  rcases le_or_gt y b with hyb | hby
  · exact hmono₁ ⟨hx, hxy.le.trans hyb⟩ ⟨hy, hyb⟩ hxy
  · rcases le_or_gt b x with hbx | hxb
    · exact hmono₂ hbx hby.le hxy
    · exact (hmono₁ ⟨hx, hxb.le⟩ ⟨by linarith, le_rfl⟩ hxb).trans (hmono₂ le_rfl hby.le hby)

/-- Strict antitonicity of `cellPotential a b` on $(-\infty, (a + b)/2]$ for $a < b$. -/
theorem strictAntiOn_cellPotential_Iic {a b : ℝ} (hab : a < b) :
    StrictAntiOn (cellPotential a b) (Iic ((a + b) / 2)) := by
  intro x hx y hy hxy
  have hx' : a + b - x ∈ Ici ((a + b) / 2) := by
    change (a + b) / 2 ≤ a + b - x; linarith [mem_Iic.mp hx]
  have hy' : a + b - y ∈ Ici ((a + b) / 2) := by
    change (a + b) / 2 ≤ a + b - y; linarith [mem_Iic.mp hy]
  rw [← cellPotential_symm hab x, ← cellPotential_symm hab y]
  exact strictMonoOn_cellPotential_Ici hab hy' hx' (by linarith)

/-- Midpoint value $\psi_{[a, b]}((a + b)/2) = \log((b - a)/2) - 1$ for $a < b$. -/
theorem cellPotential_midpoint {a b : ℝ} (hab : a < b) :
    cellPotential a b ((a + b) / 2) = Real.log ((b - a) / 2) - 1 := by
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hr : (b - a) / 2 ≠ 0 := div_ne_zero hsub two_ne_zero
  have hr_pos : 0 < (b - a) / 2 := div_pos (sub_pos.mpr hab) zero_lt_two
  have h1 : (a + b) / 2 - a = (b - a) / 2 := by ring
  have h2 : (a + b) / 2 - b = -((b - a) / 2) := by ring
  rw [cellPotential, h1, h2, cellPotentialAux_neg, sub_neg_eq_add, ← two_mul, cellPotentialAux,
    ite_eq_right hr, abs_of_pos hr_pos]
  field_simp [hsub]

private lemma cellPotential_mono_abs_sub_midpoint {a b x y : ℝ} (hab : a < b)
    (h : |x - (a + b) / 2| ≤ |y - (a + b) / 2|) :
    cellPotential a b x ≤ cellPotential a b y := by
  have heq : ∀ z : ℝ,
      cellPotential a b ((a + b) / 2 + |z - (a + b) / 2|) = cellPotential a b z := fun z ↦ by
    rcases le_or_gt ((a + b) / 2) z with hz | hz
    · rw [abs_of_nonneg (sub_nonneg.mpr hz), add_sub_cancel]
    · rw [abs_of_neg (sub_neg.mpr hz),
        show (a + b) / 2 + -(z - (a + b) / 2) = a + b - z by ring, cellPotential_symm hab z]
  rw [← heq x, ← heq y]
  refine (strictMonoOn_cellPotential_Ici hab).monotoneOn ?_ ?_ (by linarith)
  · change (a + b) / 2 ≤ _; linarith [abs_nonneg (x - (a + b) / 2)]
  · change (a + b) / 2 ≤ _; linarith [abs_nonneg (y - (a + b) / 2)]

/-- The midpoint $(a + b)/2$ is the global minimizer of `cellPotential a b` on $\mathbb{R}$. -/
theorem cellPotential_midpoint_le {a b : ℝ} (hab : a < b) (x : ℝ) :
    cellPotential a b ((a + b) / 2) ≤ cellPotential a b x :=
  cellPotential_mono_abs_sub_midpoint hab (by simp)

/-- On $[t - H, t + H]$ ($H \ge 0$), `cellPotential a b` is minimized at the clamped midpoint
$\min(t + H, \max(t - H, (a + b)/2))$. -/
theorem cellPotential_clamp_le {a b : ℝ} (hab : a < b) {t H : ℝ} (hH : 0 ≤ H) {x : ℝ}
    (hx : x ∈ Icc (t - H) (t + H)) :
    cellPotential a b (min (t + H) (max (t - H) ((a + b) / 2))) ≤ cellPotential a b x := by
  refine cellPotential_mono_abs_sub_midpoint hab ?_
  let m := (a + b) / 2
  change |min (t + H) (max (t - H) m) - m| ≤ |x - m|
  rcases le_total (t - H) m with hlo | hlo
  · rw [max_eq_right hlo]
    rcases le_total (t + H) m with hhi | hhi
    · rw [min_eq_left hhi, abs_of_nonpos (sub_nonpos.mpr hhi),
        abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hhi))]
      linarith [hx.2]
    · rw [min_eq_right hhi, sub_self, abs_zero]; exact abs_nonneg _
  · rw [max_eq_left hlo, min_eq_right (by linarith), abs_of_nonneg (sub_nonneg.mpr hlo),
      abs_of_nonneg (sub_nonneg.mpr (hlo.trans hx.1))]
    linarith [hx.1]

/-- The image of $[t - H, t + H]$ ($H \ge 0$) under `cellPotential a b` ($a < b$) has least element
attained at $\min(t + H, \max(t - H, (a + b)/2))$. -/
theorem isLeast_cellPotential_Icc {a b : ℝ} (hab : a < b) {t H : ℝ} (hH : 0 ≤ H) :
    IsLeast (cellPotential a b '' Icc (t - H) (t + H))
      (cellPotential a b (min (t + H) (max (t - H) ((a + b) / 2)))) := by
  refine ⟨⟨min (t + H) (max (t - H) ((a + b) / 2)),
    ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact cellPotential_clamp_le hab hH hx

end CellPotential

end PaperLib.IntegerChebyshev
