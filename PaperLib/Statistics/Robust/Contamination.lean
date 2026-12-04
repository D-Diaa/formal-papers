/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Cdf.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Huber Contamination Neighborhoods, Measure Trimming Sets, and Total Variation Overlap

This module develops Huber's $\alpha$-contamination neighborhoods $\mathcal{V}_\alpha(P_0)$, the
dual $\alpha$-trimming sets $R_\alpha(P)$ on general measurable spaces, their total variation
overlap characterization on Mathlib's `MeasureTheory.tvDist`, and their cumulative distribution
function counterparts on `ℝ` built directly on `ProbabilityTheory.IsCdf`:

1. **Huber $\alpha$-contamination neighborhoods**: `ProbabilityTheory.contaminationNeighborhood`,
   probability inheritance, reflexivity, zero-measure exclusion, $\alpha = 0$ reduction,
   monotonicity, convex combination closure, and `[Nontrivial]` witnesses on `ℝ`.
2. **$\alpha$-trimming sets $R_\alpha(P)$**: setwise domination
   (`ProbabilityTheory.measureTrimmingSet`), Radon–Nikodym
   (`ProbabilityTheory.IsMeasureTrimmingRN`), and down-weighting
   (`ProbabilityTheory.IsMeasureTrimmingWeight`), with full three-way equivalence, set equalities,
   $\alpha = 0$ reduction, monotonicity, convex combination closure, and witnesses on `ℝ`.
3. **Huber–trimming duality and total variation overlap**:
   $P \in \mathcal{V}_\alpha(P_0) \iff P_0 \in R_\alpha(P)$, four-way `List.TFAE`, and
   `tvDist P Q ≤ 2 * α` (Mathlib normalization `tvDist P Q = 2 * sup_A |P A - Q A|`) characterized
   by overlapping contamination neighborhoods and nonemptiness of $R_\alpha(P) \cap R_\alpha(Q)$.
4. **CDF-level contamination and domination sets**:
   `ProbabilityTheory.cdfContaminationNeighborhood` and `ProbabilityTheory.cdfDominationSet` on
   `ProbabilityTheory.IsCdf`, `ProbabilityTheory.IsCdf.comb`, convexity, monotonicity,
   measure-to-CDF correspondences, CDF Huber–domination duality, and `[Nontrivial]` witnesses.

## Main declarations

- `ProbabilityTheory.contaminationNeighborhood`, `ProbabilityTheory.contaminationNeighborhood_zero`,
  `ProbabilityTheory.contaminationNeighborhood_mono`,
  `ProbabilityTheory.mem_contaminationNeighborhood_smul_add_smul`: Huber's $\alpha$-contamination
  neighborhoods on general measurable spaces.
- `ProbabilityTheory.measureTrimmingSet`, `ProbabilityTheory.IsMeasureTrimmingRN`,
  `ProbabilityTheory.IsMeasureTrimmingWeight`, `ProbabilityTheory.tfae_mem_measureTrimmingSet`,
  `ProbabilityTheory.measureTrimmingSet_zero`, `ProbabilityTheory.measureTrimmingSet_mono`,
  `ProbabilityTheory.mem_measureTrimmingSet_smul_add_smul`: setwise, Radon–Nikodym, and
  down-weighting characterizations of $\alpha$-trimming sets.
- `ProbabilityTheory.mem_contaminationNeighborhood_iff_mem_measureTrimmingSet`,
  `ProbabilityTheory.tfae_mem_contaminationNeighborhood_and_trimming`,
  `ProbabilityTheory.tvDist_le_of_mem_contaminationNeighborhood`,
  `ProbabilityTheory.tvDist_le_of_mem_contaminationNeighborhood_of_mem`,
  `ProbabilityTheory.tvDist_le_iff_exists_mem_contaminationNeighborhood`,
  `ProbabilityTheory.tvDist_le_iff_nonempty_inter_measureTrimmingSet`: Huber–trimming duality and
  total variation overlap characterization.
- `ProbabilityTheory.cdfContaminationNeighborhood`, `ProbabilityTheory.cdfDominationSet`,
  `ProbabilityTheory.IsCdf.comb`, `ProbabilityTheory.convex_cdfContaminationNeighborhood`,
  `ProbabilityTheory.mem_contaminationNeighborhood_iff_cdf_mem_cdfContaminationNeighborhood`,
  `ProbabilityTheory.mem_cdfDominationSet_iff_mem_cdfContaminationNeighborhood`,
  `ProbabilityTheory.mem_measureTrimmingSet_iff_cdf_mem_cdfDominationSet`,
  `ProbabilityTheory.image_cdf_measureTrimmingSet_eq_cdfDominationSet`: CDF-level contamination,
  domination, and measure-to-CDF correspondence.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Private arithmetic and measure-combination helpers -/

private lemma ofReal_mul_ofReal_inv {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r * ENNReal.ofReal r⁻¹ = 1 := by
  rw [← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]

private lemma isProbabilityMeasure_ofReal_smul_add_smul {Ω : Type*} [MeasurableSpace Ω]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (ENNReal.ofReal a • P + ENNReal.ofReal b • Q) := by
  refine ⟨?_⟩
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

private lemma cdf_ofReal_smul_add_smul {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (P₀ Q : Measure ℝ) [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q] (x : ℝ) :
    cdf (ENNReal.ofReal (1 - α) • P₀ + ENNReal.ofReal α • Q) x =
      (1 - α) * cdf P₀ x + α * cdf Q x := by
  have : IsProbabilityMeasure (ENNReal.ofReal (1 - α) • P₀ + ENNReal.ofReal α • Q) :=
    isProbabilityMeasure_ofReal_smul_add_smul (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 α) P₀ Q
  rw [cdf_eq_real, cdf_eq_real, cdf_eq_real]
  simp only [Measure.real, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₀ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2),
    ENNReal.toReal_ofReal hα.1]

/-! ### Huber $\alpha$-contamination neighborhoods on measurable spaces -/

section ContaminationNeighborhood

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Huber's $\alpha$-contamination neighborhood $\mathcal{V}_\alpha(P_0)$ of a measure $P_0$ on
`Ω`, consisting of all probability measures of the form $(1 - \alpha) P_0 + \alpha Q$ with $Q$ a
probability measure on `Ω`. -/
def contaminationNeighborhood (α : ℝ) (P₀ : Measure Ω) : Set (Measure Ω) :=
  {P | IsProbabilityMeasure P ∧ ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧
    P = ENNReal.ofReal (1 - α) • P₀ + ENNReal.ofReal α • Q}

/-- Set-level unfolding of `ProbabilityTheory.contaminationNeighborhood`. -/
theorem contaminationNeighborhood_def (α : ℝ) (P₀ : Measure Ω) :
    contaminationNeighborhood α P₀ =
      {P | IsProbabilityMeasure P ∧ ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧
        P = ENNReal.ofReal (1 - α) • P₀ + ENNReal.ofReal α • Q} :=
  (rfl)

/-- Definitional unfolding of membership in `ProbabilityTheory.contaminationNeighborhood`. -/
@[simp, grind =]
theorem mem_contaminationNeighborhood_iff {α : ℝ} {P₀ P : Measure Ω} :
    P ∈ contaminationNeighborhood α P₀ ↔
      IsProbabilityMeasure P ∧ ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧
        P = ENNReal.ofReal (1 - α) • P₀ + ENNReal.ofReal α • Q :=
  Iff.rfl

/-- Every measure belonging to `contaminationNeighborhood α P₀` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_contaminationNeighborhood {α : ℝ} {P₀ P : Measure Ω}
    (hP : P ∈ contaminationNeighborhood α P₀) : IsProbabilityMeasure P :=
  hP.1

/-- Every probability measure $P_0$ belongs to its own $\alpha$-contamination neighborhood
$\mathcal{V}_\alpha(P_0)$ for every $\alpha \in [0, 1]$. -/
theorem self_mem_contaminationNeighborhood {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀] :
    P₀ ∈ contaminationNeighborhood α P₀ := by
  refine ⟨inferInstance, P₀, inferInstance, ?_⟩
  ext B _
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ← add_mul]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα.2) hα.1, sub_add_cancel, ENNReal.ofReal_one, one_mul]

/-- The zero measure never belongs to `contaminationNeighborhood α P₀`. -/
theorem not_mem_contaminationNeighborhood_zero (α : ℝ) (P₀ : Measure Ω) :
    (0 : Measure Ω) ∉ contaminationNeighborhood α P₀ := fun h ↦ by
  have h1 := h.1.measure_univ; simp at h1

/-- At contamination level $\alpha = 0$, $P \in \mathcal{V}_0(P_0)$ if and only if $P = P_0$ for
any probability measure $P_0$. -/
theorem mem_contaminationNeighborhood_zero_iff {P₀ P : Measure Ω} [IsProbabilityMeasure P₀] :
    P ∈ contaminationNeighborhood 0 P₀ ↔ P = P₀ :=
  ⟨fun ⟨_, _, _, hP_eq⟩ ↦ by simpa using hP_eq,
    by rintro rfl; exact self_mem_contaminationNeighborhood ⟨le_rfl, zero_le_one⟩ P⟩

/-- At contamination level $\alpha = 0$, Huber's contamination neighborhood of a probability measure
$P_0$ reduces to the singleton $\{P_0\}$. -/
@[simp]
theorem contaminationNeighborhood_zero (P₀ : Measure Ω) [IsProbabilityMeasure P₀] :
    contaminationNeighborhood 0 P₀ = {P₀} :=
  Set.ext fun _ ↦ mem_contaminationNeighborhood_zero_iff

/-- Monotonicity of Huber's contamination neighborhoods in the contamination level: for a
probability measure $P_0$ and $0 \le \alpha \le \beta \le 1$,
$\mathcal{V}_\alpha(P_0) \subseteq \mathcal{V}_\beta(P_0)$. -/
theorem contaminationNeighborhood_mono {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀] :
    contaminationNeighborhood α P₀ ⊆ contaminationNeighborhood β P₀ := by
  rintro P ⟨hP_prob, Q, hQ_prob, hP_eq⟩
  have : IsProbabilityMeasure Q := hQ_prob
  rcases eq_or_lt_of_le (hα0.trans hαβ) with hβ0 | hβ_pos
  · obtain rfl : α = 0 := le_antisymm (hαβ.trans hβ0.symm.le) hα0
    exact hβ0 ▸ ⟨hP_prob, Q, hQ_prob, hP_eq⟩
  · have hc_sum : (β - α) / β + α / β = 1 := by
      rw [← add_div, sub_add_cancel, div_self hβ_pos.ne']
    let Q' : Measure Ω := ENNReal.ofReal ((β - α) / β) • P₀ + ENNReal.ofReal (α / β) • Q
    refine ⟨hP_prob, Q', isProbabilityMeasure_ofReal_smul_add_smul
      (div_nonneg (sub_nonneg.mpr hαβ) hβ_pos.le) (div_nonneg hα0 hβ_pos.le) hc_sum P₀ Q, ?_⟩
    rw [hP_eq]; ext B _
    simp only [Q', _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hβ_pos.le,
      ← ENNReal.ofReal_mul hβ_pos.le, mul_div_cancel₀ (β - α) hβ_pos.ne',
      mul_div_cancel₀ α hβ_pos.ne', ← add_assoc, ← add_mul,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hβ1) (sub_nonneg.mpr hαβ), sub_add_sub_cancel]

/-- Closure of Huber's contamination neighborhood under convex combinations of measures: if
$P_1, P_2 \in \mathcal{V}_\alpha(P_0)$ and $a, b \ge 0$ with $a + b = 1$, then
$a P_1 + b P_2 \in \mathcal{V}_\alpha(P_0)$. -/
theorem mem_contaminationNeighborhood_smul_add_smul {α a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {P₀ P₁ P₂ : Measure Ω}
    (hP₁ : P₁ ∈ contaminationNeighborhood α P₀) (hP₂ : P₂ ∈ contaminationNeighborhood α P₀) :
    ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂ ∈ contaminationNeighborhood α P₀ := by
  rcases hP₁ with ⟨hP₁_prob, Q₁, hQ₁_prob, hP₁_eq⟩
  rcases hP₂ with ⟨hP₂_prob, Q₂, hQ₂_prob, hP₂_eq⟩
  have : IsProbabilityMeasure P₁ := hP₁_prob
  have : IsProbabilityMeasure P₂ := hP₂_prob
  have : IsProbabilityMeasure Q₁ := hQ₁_prob
  have : IsProbabilityMeasure Q₂ := hQ₂_prob
  refine ⟨isProbabilityMeasure_ofReal_smul_add_smul ha hb hab P₁ P₂,
    ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂,
    isProbabilityMeasure_ofReal_smul_add_smul ha hb hab Q₁ Q₂, ?_⟩
  rw [hP₁_eq, hP₂_eq]; ext B _
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have hab_enn : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  calc
    ENNReal.ofReal a * (ENNReal.ofReal (1 - α) * P₀ B + ENNReal.ofReal α * Q₁ B) +
        ENNReal.ofReal b * (ENNReal.ofReal (1 - α) * P₀ B + ENNReal.ofReal α * Q₂ B)
      = ENNReal.ofReal (1 - α) * ((ENNReal.ofReal a + ENNReal.ofReal b) * P₀ B) +
          ENNReal.ofReal α * (ENNReal.ofReal a * Q₁ B + ENNReal.ofReal b * Q₂ B) := by ring
    _ = ENNReal.ofReal (1 - α) * P₀ B +
          ENNReal.ofReal α * (ENNReal.ofReal a * Q₁ B + ENNReal.ofReal b * Q₂ B) := by
        rw [hab_enn, one_mul]

/-- Positive non-vacuity witness for `ProbabilityTheory.contaminationNeighborhood` on `ℝ`, realized
by `Measure.dirac 0` at $\alpha = 1 / 2$. -/
theorem exists_mem_contaminationNeighborhood :
    ∃ P : Measure ℝ, P ∈ contaminationNeighborhood (1 / 2) (Measure.dirac (0 : ℝ)) :=
  ⟨Measure.dirac (0 : ℝ),
    self_mem_contaminationNeighborhood ⟨by norm_num, by norm_num⟩ (Measure.dirac (0 : ℝ))⟩

private lemma dirac_one_not_mem_contaminationNeighborhood_dirac_zero :
    Measure.dirac (1 : ℝ) ∉ contaminationNeighborhood (1 / 2) (Measure.dirac (0 : ℝ)) := by
  rintro ⟨_, Q, _, hEq⟩
  have h0 := congrArg (fun μ : Measure ℝ ↦ μ ({0} : Set ℝ)) hEq
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)),
    Set.indicator_of_mem (mem_singleton (0 : ℝ)),
    Set.indicator_of_notMem (show (1 : ℝ) ∉ ({0} : Set ℝ) by simp), Pi.one_apply, mul_one] at h0
  exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 - 1 / 2)).not_ge
    (le_self_add.trans_eq h0.symm)

/-- Negative non-tautology witness for `ProbabilityTheory.contaminationNeighborhood` on `ℝ`,
realized by the probability measure `Measure.dirac 1` outside
`contaminationNeighborhood (1 / 2) (Measure.dirac 0)`. -/
theorem exists_not_mem_contaminationNeighborhood :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
      P ∉ contaminationNeighborhood (1 / 2) (Measure.dirac (0 : ℝ)) :=
  ⟨Measure.dirac (1 : ℝ), inferInstance, dirac_one_not_mem_contaminationNeighborhood_dirac_zero⟩

end ContaminationNeighborhood

/-! ### $\alpha$-trimming sets $R_\alpha(P)$ on measurable spaces -/

section MeasureTrimming

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Setwise $\alpha$-trimming set $R_\alpha(P)$ of a measure $P$ on `Ω`: all probability measures
$P'$ on `Ω` satisfying $(1 - \alpha) P'(B) \le P(B)$ for every measurable set $B$. -/
def measureTrimmingSet (α : ℝ) (P : Measure Ω) : Set (Measure Ω) :=
  {P' | IsProbabilityMeasure P' ∧
    ∀ B, MeasurableSet B → ENNReal.ofReal (1 - α) * P' B ≤ P B}

/-- Set-level unfolding of `ProbabilityTheory.measureTrimmingSet`. -/
theorem measureTrimmingSet_def (α : ℝ) (P : Measure Ω) :
    measureTrimmingSet α P =
      {P' | IsProbabilityMeasure P' ∧
        ∀ B, MeasurableSet B → ENNReal.ofReal (1 - α) * P' B ≤ P B} :=
  (rfl)

/-- Definitional unfolding of membership in `ProbabilityTheory.measureTrimmingSet`. -/
@[simp, grind =]
theorem mem_measureTrimmingSet_iff {α : ℝ} {P P' : Measure Ω} :
    P' ∈ measureTrimmingSet α P ↔
      IsProbabilityMeasure P' ∧
        ∀ B, MeasurableSet B → ENNReal.ofReal (1 - α) * P' B ≤ P B :=
  Iff.rfl

/-- Radon–Nikodym characterization of an $\alpha$-trimming $P'$ of $P$: $P'$ is a probability
measure, $P' \ll P$, and $\frac{dP'}{dP} \le (1 - \alpha)^{-1}$ $P$-a.e. -/
def IsMeasureTrimmingRN (α : ℝ) (P P' : Measure Ω) : Prop :=
  IsProbabilityMeasure P' ∧ P' ≪ P ∧ ∀ᵐ x ∂P, P'.rnDeriv P x ≤ ENNReal.ofReal (1 - α)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.IsMeasureTrimmingRN`. -/
@[simp, grind =]
theorem isMeasureTrimmingRN_iff {α : ℝ} {P P' : Measure Ω} :
    IsMeasureTrimmingRN α P P' ↔
      IsProbabilityMeasure P' ∧ P' ≪ P ∧
        ∀ᵐ x ∂P, P'.rnDeriv P x ≤ ENNReal.ofReal (1 - α)⁻¹ :=
  Iff.rfl

/-- Down-weighting characterization of an $\alpha$-trimming $P'$ of $P$: $P'$ is a probability
measure and there exists a measurable weight function $w : \Omega \to [0, 1]$ such that
$P'(B) = (1 - \alpha)^{-1} \int_B w \, dP$ for every measurable set $B$. -/
def IsMeasureTrimmingWeight (α : ℝ) (P P' : Measure Ω) : Prop :=
  IsProbabilityMeasure P' ∧
    ∃ w : Ω → ℝ, Measurable w ∧ (∀ x, w x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ B, MeasurableSet B →
        P' B = ENNReal.ofReal (1 - α)⁻¹ * ∫⁻ x in B, ENNReal.ofReal (w x) ∂P

/-- Definitional unfolding of `ProbabilityTheory.IsMeasureTrimmingWeight`. -/
@[simp, grind =]
theorem isMeasureTrimmingWeight_iff {α : ℝ} {P P' : Measure Ω} :
    IsMeasureTrimmingWeight α P P' ↔
      IsProbabilityMeasure P' ∧
        ∃ w : Ω → ℝ, Measurable w ∧ (∀ x, w x ∈ Set.Icc (0 : ℝ) 1) ∧
          ∀ B, MeasurableSet B →
            P' B = ENNReal.ofReal (1 - α)⁻¹ * ∫⁻ x in B, ENNReal.ofReal (w x) ∂P :=
  Iff.rfl

/-- Every measure belonging to `measureTrimmingSet α P` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_measureTrimmingSet {α : ℝ} {P P' : Measure Ω}
    (hP' : P' ∈ measureTrimmingSet α P) : IsProbabilityMeasure P' :=
  hP'.1

/-- Every probability measure $P$ is an $\alpha$-trimming of itself for every $\alpha \ge 0$. -/
theorem self_mem_measureTrimmingSet {α : ℝ} (hα : 0 ≤ α) (P : Measure Ω)
    [IsProbabilityMeasure P] : P ∈ measureTrimmingSet α P := by
  refine ⟨inferInstance, fun B _ ↦ ?_⟩
  have hle : ENNReal.ofReal (1 - α) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  simpa only [one_mul] using mul_le_mul_left hle (P B)

/-- The zero measure never belongs to `measureTrimmingSet α P`. -/
theorem not_mem_measureTrimmingSet_zero (α : ℝ) (P : Measure Ω) :
    (0 : Measure Ω) ∉ measureTrimmingSet α P := by
  intro h
  have h1 := h.1.measure_univ
  simp at h1

/-- Equivalence between setwise domination $P' \in R_\alpha(P)$ and the Radon–Nikodym
characterization `IsMeasureTrimmingRN α P P'` for $\alpha \in [0, 1)$ and any probability measure
$P$. -/
theorem mem_measureTrimmingSet_iff_isMeasureTrimmingRN {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (P P' : Measure Ω) [IsProbabilityMeasure P] :
    P' ∈ measureTrimmingSet α P ↔ IsMeasureTrimmingRN α P P' := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hc_ne0 : ENNReal.ofReal (1 - α) ≠ 0 := (ENNReal.ofReal_pos.mpr h1α).ne'
  have hc_inv := ofReal_mul_ofReal_inv h1α
  constructor
  · rintro ⟨hP'_prob, hdom⟩
    have : IsProbabilityMeasure P' := hP'_prob
    have hac : P' ≪ P := Measure.AbsolutelyContinuous.mk fun B hB hPB ↦
      (mul_eq_zero.mp (le_antisymm ((hdom B hB).trans_eq hPB) bot_le)).resolve_left hc_ne0
    refine ⟨hP'_prob, hac,
      ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv P' P) fun B hB _ ↦
        ?_⟩
    rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
    calc
      P' B = ENNReal.ofReal (1 - α)⁻¹ * (ENNReal.ofReal (1 - α) * P' B) := by
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (1 - α)⁻¹), hc_inv, one_mul]
      _ ≤ ENNReal.ofReal (1 - α)⁻¹ * P B := mul_le_mul_right (hdom B hB) _
  · rintro ⟨hP'_prob, hac, hrn⟩
    have : IsProbabilityMeasure P' := hP'_prob
    refine ⟨hP'_prob, fun B hB ↦ ?_⟩
    have hle : P' B ≤ ENNReal.ofReal (1 - α)⁻¹ * P B := by
      rw [← Measure.setLIntegral_rnDeriv hac, ← setLIntegral_const B (ENNReal.ofReal (1 - α)⁻¹)]
      exact setLIntegral_mono_ae' hB (hrn.mono fun _ hx _ ↦ hx)
    simpa only [← mul_assoc, hc_inv, one_mul] using mul_le_mul_right hle (ENNReal.ofReal (1 - α))

/-- Equivalence between the Radon–Nikodym characterization `IsMeasureTrimmingRN α P P'` and the
down-weighting characterization `IsMeasureTrimmingWeight α P P'` for $\alpha \in [0, 1)$ and any
probability measure $P$. -/
theorem isMeasureTrimmingRN_iff_isMeasureTrimmingWeight {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (P P' : Measure Ω) [IsProbabilityMeasure P] :
    IsMeasureTrimmingRN α P P' ↔ IsMeasureTrimmingWeight α P P' := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hc_inv := ofReal_mul_ofReal_inv h1α
  constructor
  · rintro ⟨hP'_prob, hac, hrn⟩
    have : IsProbabilityMeasure P' := hP'_prob
    let w : Ω → ℝ := fun x ↦ min 1 ((1 - α) * (P'.rnDeriv P x).toReal)
    have hw_meas : Measurable w :=
      measurable_const.min (measurable_const.mul (Measure.measurable_rnDeriv P' P).ennreal_toReal)
    have hw_mem : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨le_min zero_le_one (mul_nonneg h1α.le ENNReal.toReal_nonneg), min_le_left _ _⟩
    refine ⟨hP'_prob, w, hw_meas, hw_mem, fun B hB ↦ ?_⟩
    rw [← Measure.setLIntegral_rnDeriv hac, ← lintegral_const_mul _ hw_meas.ennreal_ofReal]
    refine setLIntegral_congr_fun_ae hB ?_
    filter_upwards [hrn] with x hx _
    have hx_ne_top : P'.rnDeriv P x ≠ ∞ := (hx.trans_lt ENNReal.ofReal_lt_top).ne
    have htoReal : (P'.rnDeriv P x).toReal ≤ (1 - α)⁻¹ := by
      simpa only [ENNReal.toReal_ofReal (inv_nonneg.mpr h1α.le)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
    have hmul_le : (1 - α) * (P'.rnDeriv P x).toReal ≤ 1 := by
      simpa only [mul_inv_cancel₀ h1α.ne'] using mul_le_mul_of_nonneg_left htoReal h1α.le
    rw [show w x = (1 - α) * (P'.rnDeriv P x).toReal from min_eq_right hmul_le,
      ENNReal.ofReal_mul h1α.le, ENNReal.ofReal_toReal hx_ne_top, ← mul_assoc,
      mul_comm (ENNReal.ofReal (1 - α)⁻¹), hc_inv, one_mul]
  · rintro ⟨hP'_prob, w, hw_meas, hw_mem, hP'_eq⟩
    refine (mem_measureTrimmingSet_iff_isMeasureTrimmingRN hα P P').mp ⟨hP'_prob, fun B hB ↦ ?_⟩
    rw [hP'_eq B hB, ← mul_assoc, hc_inv, one_mul, ← setLIntegral_one B]
    exact setLIntegral_mono' hB fun x _ ↦ by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hw_mem x).2

/-- Equivalence between setwise domination $P' \in R_\alpha(P)$ and the down-weighting
characterization `IsMeasureTrimmingWeight α P P'` for $\alpha \in [0, 1)$ and any probability
measure $P$. -/
theorem mem_measureTrimmingSet_iff_isMeasureTrimmingWeight {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (P P' : Measure Ω) [IsProbabilityMeasure P] :
    P' ∈ measureTrimmingSet α P ↔ IsMeasureTrimmingWeight α P P' :=
  (mem_measureTrimmingSet_iff_isMeasureTrimmingRN hα P P').trans
    (isMeasureTrimmingRN_iff_isMeasureTrimmingWeight hα P P')

/-- Three-way equivalence (`List.TFAE`) between the setwise, Radon–Nikodym, and down-weighting
characterizations of $\alpha$-trimmings for $\alpha \in [0, 1)$ and a probability measure $P$. -/
theorem tfae_mem_measureTrimmingSet {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (P P' : Measure Ω) [IsProbabilityMeasure P] :
    List.TFAE [P' ∈ measureTrimmingSet α P,
      IsMeasureTrimmingRN α P P',
      IsMeasureTrimmingWeight α P P'] := by
  tfae_have 1 ↔ 2 := mem_measureTrimmingSet_iff_isMeasureTrimmingRN hα P P'
  tfae_have 2 ↔ 3 := isMeasureTrimmingRN_iff_isMeasureTrimmingWeight hα P P'
  tfae_finish

/-- Set equality between `measureTrimmingSet α P` and `{P' | IsMeasureTrimmingRN α P P'}` for
$\alpha \in [0, 1)$ and a probability measure $P$. -/
theorem measureTrimmingSet_eq_setOf_isMeasureTrimmingRN {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    measureTrimmingSet α P = {P' | IsMeasureTrimmingRN α P P'} :=
  Set.ext fun P' ↦ mem_measureTrimmingSet_iff_isMeasureTrimmingRN hα P P'

/-- Set equality between `measureTrimmingSet α P` and `{P' | IsMeasureTrimmingWeight α P P'}` for
$\alpha \in [0, 1)$ and a probability measure $P$. -/
theorem measureTrimmingSet_eq_setOf_isMeasureTrimmingWeight {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    measureTrimmingSet α P = {P' | IsMeasureTrimmingWeight α P P'} :=
  Set.ext fun P' ↦ mem_measureTrimmingSet_iff_isMeasureTrimmingWeight hα P P'

/-- At trimming level $\alpha = 0$, $P' \in R_0(P)$ if and only if $P' = P$ for any probability
measure $P$. -/
theorem mem_measureTrimmingSet_zero_iff {P P' : Measure Ω} [IsProbabilityMeasure P] :
    P' ∈ measureTrimmingSet 0 P ↔ P' = P := by
  constructor
  · rintro ⟨hP'_prob, hdom⟩
    have : IsProbabilityMeasure P' := hP'_prob
    have hle : ∀ B, MeasurableSet B → P' B ≤ P B := fun B hB ↦ by simpa using hdom B hB
    ext B hB
    refine le_antisymm (hle B hB) ?_
    have hcompl := hle Bᶜ hB.compl
    rw [prob_compl_eq_one_sub hB, prob_compl_eq_one_sub hB] at hcompl
    have hle_add : P B + (1 - P' B) ≤ P' B + (1 - P' B) :=
      (add_le_add_right hcompl (P B)).trans_eq
        ((add_tsub_cancel_of_le prob_le_one).trans (add_tsub_cancel_of_le prob_le_one).symm)
    exact (ENNReal.add_le_add_iff_right (ENNReal.sub_ne_top ENNReal.one_ne_top)).mp hle_add
  · rintro rfl
    exact self_mem_measureTrimmingSet le_rfl P'

/-- At trimming level $\alpha = 0$, the trimming set $R_0(P)$ of a probability measure $P$ reduces
to the singleton $\{P\}$. -/
@[simp]
theorem measureTrimmingSet_zero (P : Measure Ω) [IsProbabilityMeasure P] :
    measureTrimmingSet 0 P = {P} :=
  Set.ext fun _ ↦ mem_measureTrimmingSet_zero_iff

/-- At trimming level $\alpha = 0$, `IsMeasureTrimmingRN 0 P P'` holds if and only if $P' = P$. -/
theorem isMeasureTrimmingRN_zero_iff {P P' : Measure Ω} [IsProbabilityMeasure P] :
    IsMeasureTrimmingRN 0 P P' ↔ P' = P := by
  rw [← mem_measureTrimmingSet_iff_isMeasureTrimmingRN ⟨le_rfl, zero_lt_one⟩ P P',
    mem_measureTrimmingSet_zero_iff]

/-- At trimming level $\alpha = 0$, `IsMeasureTrimmingWeight 0 P P'` holds if and only if
$P' = P$. -/
theorem isMeasureTrimmingWeight_zero_iff {P P' : Measure Ω} [IsProbabilityMeasure P] :
    IsMeasureTrimmingWeight 0 P P' ↔ P' = P := by
  rw [← mem_measureTrimmingSet_iff_isMeasureTrimmingWeight ⟨le_rfl, zero_lt_one⟩ P P',
    mem_measureTrimmingSet_zero_iff]

/-- Monotonicity of `measureTrimmingSet` in the trimming level: for $\alpha \le \beta$,
$R_\alpha(P) \subseteq R_\beta(P)$. -/
theorem measureTrimmingSet_mono {α β : ℝ} (hαβ : α ≤ β) (P : Measure Ω) :
    measureTrimmingSet α P ⊆ measureTrimmingSet β P := by
  rintro P' ⟨hP'_prob, hdom⟩
  have hle : ENNReal.ofReal (1 - β) ≤ ENNReal.ofReal (1 - α) :=
    ENNReal.ofReal_le_ofReal (sub_le_sub_left hαβ 1)
  exact ⟨hP'_prob, fun B hB ↦ (mul_le_mul_left hle (P' B)).trans (hdom B hB)⟩

/-- Monotonicity of `IsMeasureTrimmingRN` in the trimming level: for $0 \le \alpha \le \beta < 1$,
`IsMeasureTrimmingRN α P P'` implies `IsMeasureTrimmingRN β P P'`. -/
theorem IsMeasureTrimmingRN.mono {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β < 1)
    {P P' : Measure Ω} [IsProbabilityMeasure P] (h : IsMeasureTrimmingRN α P P') :
    IsMeasureTrimmingRN β P P' := by
  rw [← mem_measureTrimmingSet_iff_isMeasureTrimmingRN ⟨hα0.trans hαβ, hβ1⟩ P P']
  exact measureTrimmingSet_mono hαβ P
    ((mem_measureTrimmingSet_iff_isMeasureTrimmingRN ⟨hα0, hαβ.trans_lt hβ1⟩ P P').mpr h)

/-- Monotonicity of `IsMeasureTrimmingWeight` in the trimming level: for
$0 \le \alpha \le \beta < 1$, `IsMeasureTrimmingWeight α P P'` implies
`IsMeasureTrimmingWeight β P P'`. -/
theorem IsMeasureTrimmingWeight.mono {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β < 1)
    {P P' : Measure Ω} [IsProbabilityMeasure P] (h : IsMeasureTrimmingWeight α P P') :
    IsMeasureTrimmingWeight β P P' := by
  rw [← mem_measureTrimmingSet_iff_isMeasureTrimmingWeight ⟨hα0.trans hαβ, hβ1⟩ P P']
  exact measureTrimmingSet_mono hαβ P
    ((mem_measureTrimmingSet_iff_isMeasureTrimmingWeight ⟨hα0, hαβ.trans_lt hβ1⟩ P P').mpr h)

/-- Closure of `measureTrimmingSet α P` under convex combinations of measures: if
$P_1, P_2 \in R_\alpha(P)$ and $a, b \ge 0$ with $a + b = 1$, then
$a P_1 + b P_2 \in R_\alpha(P)$. -/
theorem mem_measureTrimmingSet_smul_add_smul {α a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {P P₁ P₂ : Measure Ω}
    (hP₁ : P₁ ∈ measureTrimmingSet α P) (hP₂ : P₂ ∈ measureTrimmingSet α P) :
    ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂ ∈ measureTrimmingSet α P := by
  have : IsProbabilityMeasure P₁ := hP₁.1
  have : IsProbabilityMeasure P₂ := hP₂.1
  refine ⟨isProbabilityMeasure_ofReal_smul_add_smul ha hb hab P₁ P₂, fun B hB ↦ ?_⟩
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have hab_enn : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  calc
    ENNReal.ofReal (1 - α) * (ENNReal.ofReal a * P₁ B + ENNReal.ofReal b * P₂ B)
      = ENNReal.ofReal a * (ENNReal.ofReal (1 - α) * P₁ B) +
          ENNReal.ofReal b * (ENNReal.ofReal (1 - α) * P₂ B) := by ring
    _ ≤ ENNReal.ofReal a * P B + ENNReal.ofReal b * P B :=
        add_le_add (mul_le_mul_right (hP₁.2 B hB) _) (mul_le_mul_right (hP₂.2 B hB) _)
    _ = (ENNReal.ofReal a + ENNReal.ofReal b) * P B := by rw [add_mul]
    _ = P B := by rw [hab_enn, one_mul]

/-- Positive non-vacuity witness for `ProbabilityTheory.measureTrimmingSet` on `ℝ`, realized by
`Measure.dirac 0` at $\alpha = 1 / 2$. -/
theorem exists_mem_measureTrimmingSet :
    ∃ P' : Measure ℝ, P' ∈ measureTrimmingSet (1 / 2) (Measure.dirac (0 : ℝ)) :=
  ⟨Measure.dirac (0 : ℝ), self_mem_measureTrimmingSet (by norm_num) (Measure.dirac (0 : ℝ))⟩

private lemma dirac_one_not_mem_measureTrimmingSet_dirac_zero :
    Measure.dirac (1 : ℝ) ∉ measureTrimmingSet (1 / 2) (Measure.dirac (0 : ℝ)) := by
  rintro ⟨_, hdom⟩
  have h1 := hdom ({1} : Set ℝ) (measurableSet_singleton (1 : ℝ))
  simp only [Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)),
    Set.indicator_of_mem (mem_singleton (1 : ℝ)),
    Set.indicator_of_notMem (show (0 : ℝ) ∉ ({1} : Set ℝ) by simp), Pi.one_apply, mul_one] at h1
  exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 - 1 / 2)).not_ge h1

/-- Negative non-tautology witness for `ProbabilityTheory.measureTrimmingSet` on `ℝ`, realized by
the probability measure `Measure.dirac 1` outside `measureTrimmingSet (1 / 2) (Measure.dirac 0)`. -/
theorem exists_not_mem_measureTrimmingSet :
    ∃ P' : Measure ℝ, IsProbabilityMeasure P' ∧
      P' ∉ measureTrimmingSet (1 / 2) (Measure.dirac (0 : ℝ)) :=
  ⟨Measure.dirac (1 : ℝ), inferInstance, dirac_one_not_mem_measureTrimmingSet_dirac_zero⟩

/-- Positive non-vacuity witness for `ProbabilityTheory.IsMeasureTrimmingRN` on `ℝ`. -/
theorem exists_isMeasureTrimmingRN :
    ∃ P' : Measure ℝ, IsMeasureTrimmingRN (1 / 2) (Measure.dirac (0 : ℝ)) P' :=
  ⟨Measure.dirac (0 : ℝ), (mem_measureTrimmingSet_iff_isMeasureTrimmingRN
    ⟨by norm_num, by norm_num⟩ (Measure.dirac 0) (Measure.dirac 0)).mp
    (self_mem_measureTrimmingSet (by norm_num) (Measure.dirac 0))⟩

/-- Negative non-tautology witness for `ProbabilityTheory.IsMeasureTrimmingRN` on `ℝ`. -/
theorem exists_not_isMeasureTrimmingRN :
    ∃ P' : Measure ℝ, IsProbabilityMeasure P' ∧
      ¬ IsMeasureTrimmingRN (1 / 2) (Measure.dirac (0 : ℝ)) P' :=
  ⟨Measure.dirac (1 : ℝ), inferInstance, fun h ↦ dirac_one_not_mem_measureTrimmingSet_dirac_zero
    ((mem_measureTrimmingSet_iff_isMeasureTrimmingRN ⟨by norm_num, by norm_num⟩ _ _).mpr h)⟩

/-- Positive non-vacuity witness for `ProbabilityTheory.IsMeasureTrimmingWeight` on `ℝ`. -/
theorem exists_isMeasureTrimmingWeight :
    ∃ P' : Measure ℝ, IsMeasureTrimmingWeight (1 / 2) (Measure.dirac (0 : ℝ)) P' :=
  ⟨Measure.dirac (0 : ℝ), (mem_measureTrimmingSet_iff_isMeasureTrimmingWeight
    ⟨by norm_num, by norm_num⟩ (Measure.dirac 0) (Measure.dirac 0)).mp
    (self_mem_measureTrimmingSet (by norm_num) (Measure.dirac 0))⟩

/-- Negative non-tautology witness for `ProbabilityTheory.IsMeasureTrimmingWeight` on `ℝ`. -/
theorem exists_not_isMeasureTrimmingWeight :
    ∃ P' : Measure ℝ, IsProbabilityMeasure P' ∧
      ¬ IsMeasureTrimmingWeight (1 / 2) (Measure.dirac (0 : ℝ)) P' :=
  ⟨Measure.dirac (1 : ℝ), inferInstance, fun h ↦ dirac_one_not_mem_measureTrimmingSet_dirac_zero
    ((mem_measureTrimmingSet_iff_isMeasureTrimmingWeight ⟨by norm_num, by norm_num⟩ _ _).mpr h)⟩

end MeasureTrimming

/-! ### Huber–trimming duality and total variation overlap characterization -/

section DualityAndTotalVariation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Huber–trimming duality: for $\alpha \in [0, 1)$ and probability measures $P, P_0$ on `Ω`,
$P \in \mathcal{V}_\alpha(P_0)$ if and only if $P_0 \in R_\alpha(P)$. -/
theorem mem_contaminationNeighborhood_iff_mem_measureTrimmingSet
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (P P₀ : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] :
    P ∈ contaminationNeighborhood α P₀ ↔ P₀ ∈ measureTrimmingSet α P := by
  constructor
  · rintro ⟨_, Q, _, hP_eq⟩
    refine ⟨inferInstance, fun B _ ↦ ?_⟩
    rw [hP_eq]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    exact le_self_add
  · intro htrim
    rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
    · obtain rfl := mem_measureTrimmingSet_zero_iff.mp htrim
      exact self_mem_contaminationNeighborhood ⟨le_rfl, zero_le_one⟩ P₀
    · have hle_meas : ENNReal.ofReal (1 - α) • P₀ ≤ P :=
        Measure.le_iff.mpr fun B hB ↦ by
          simpa only [_root_.smul_apply, smul_eq_mul] using htrim.2 B hB
      have : IsFiniteMeasure (ENNReal.ofReal (1 - α) • P₀) := ⟨by
        simp only [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
        exact ENNReal.ofReal_lt_top⟩
      let Q : Measure Ω := ENNReal.ofReal α⁻¹ • (P - ENNReal.ofReal (1 - α) • P₀)
      have hα_inv_mul := ofReal_mul_ofReal_inv hα_pos
      have hR_univ : (P - ENNReal.ofReal (1 - α) • P₀) Set.univ = ENNReal.ofReal α := by
        rw [Measure.sub_apply MeasurableSet.univ hle_meas]
        simp only [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hα.2.le), sub_sub_cancel]
      have hQ_prob : IsProbabilityMeasure Q := ⟨by
        simp only [Q, _root_.smul_apply, smul_eq_mul, hR_univ, mul_comm (ENNReal.ofReal α⁻¹),
          hα_inv_mul]⟩
      refine ⟨inferInstance, Q, hQ_prob, ?_⟩
      ext B hB
      simp only [Q, _root_.add_apply, _root_.smul_apply, smul_eq_mul, ← mul_assoc, hα_inv_mul,
        one_mul]
      rw [Measure.sub_apply hB hle_meas]
      simp only [_root_.smul_apply, smul_eq_mul]
      rw [add_comm, tsub_add_cancel_of_le (htrim.2 B hB)]

/-- Four-way equivalence (`List.TFAE`) uniting Huber's contamination neighborhood
$\mathcal{V}_\alpha(P_0)$ and all three characterizations of the $\alpha$-trimming set $R_\alpha(P)$
for probability measures $P, P_0$ on `Ω` and $\alpha \in [0, 1)$. -/
theorem tfae_mem_contaminationNeighborhood_and_trimming
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (P P₀ : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] :
    List.TFAE [P ∈ contaminationNeighborhood α P₀,
      P₀ ∈ measureTrimmingSet α P,
      IsMeasureTrimmingRN α P P₀,
      IsMeasureTrimmingWeight α P P₀] := by
  tfae_have 1 ↔ 2 := mem_contaminationNeighborhood_iff_mem_measureTrimmingSet hα P P₀
  tfae_have 2 ↔ 3 := mem_measureTrimmingSet_iff_isMeasureTrimmingRN hα P P₀
  tfae_have 3 ↔ 4 := isMeasureTrimmingRN_iff_isMeasureTrimmingWeight hα P P₀
  tfae_finish

/-- Any two probability measures $P, Q \in \mathcal{V}_\alpha(P_0)$ in the same
$\alpha$-contamination neighborhood with $\alpha \in [0, 1]$ satisfy `tvDist P Q ≤ 2 * α`. -/
theorem tvDist_le_of_mem_contaminationNeighborhood_of_mem {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {P₀ P Q : Measure Ω}
    (hP : P ∈ contaminationNeighborhood α P₀) (hQ : Q ∈ contaminationNeighborhood α P₀) :
    tvDist P Q ≤ 2 * α := by
  rcases hP with ⟨hP_prob, Q₁, hQ₁_prob, hP_eq⟩
  rcases hQ with ⟨hQ_prob, Q₂, hQ₂_prob, hQ_eq⟩
  have : IsProbabilityMeasure P := hP_prob
  have : IsProbabilityMeasure Q := hQ_prob
  have : IsProbabilityMeasure Q₁ := hQ₁_prob
  have : IsProbabilityMeasure Q₂ := hQ₂_prob
  have hetv : etvDist P Q ≤ 2 * ENNReal.ofReal α := by
    rw [etvDist_le_two_mul_iff (by simp)]
    intro A _
    rw [hP_eq, hQ_eq]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    have hQ₁_le : ENNReal.ofReal α * Q₁ A ≤ ENNReal.ofReal α := by
      simpa only [mul_one] using
        mul_le_mul_right (prob_le_one (μ := Q₁) (s := A)) (ENNReal.ofReal α)
    exact (add_le_add_right hQ₁_le _).trans (add_le_add_left le_self_add _)
  simpa only [tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hα.1] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv

/-- Every probability measure $P \in \mathcal{V}_\alpha(P_0)$ with $\alpha \in [0, 1]$ satisfies
`tvDist P P₀ ≤ 2 * α` under Mathlib's normalization `tvDist P P₀ = 2 * sup_A |P A - P₀ A|`. -/
theorem tvDist_le_of_mem_contaminationNeighborhood {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {P₀ P : Measure Ω} [IsProbabilityMeasure P₀] (hP : P ∈ contaminationNeighborhood α P₀) :
    tvDist P P₀ ≤ 2 * α :=
  tvDist_le_of_mem_contaminationNeighborhood_of_mem hα hP (self_mem_contaminationNeighborhood hα P₀)

/-- Total variation overlap characterization: for $\alpha \in [0, 1)$ and probability measures
$P, Q$ on `Ω`, `tvDist P Q ≤ 2 * α` (equivalently `sup_A |P A - Q A| ≤ α`) if and only if there
exists a probability measure $P_0$ such that $P, Q \in \mathcal{V}_\alpha(P_0)$. -/
theorem tvDist_le_iff_exists_mem_contaminationNeighborhood
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvDist P Q ≤ 2 * α ↔
      ∃ P₀ : Measure Ω, IsProbabilityMeasure P₀ ∧
        P ∈ contaminationNeighborhood α P₀ ∧ Q ∈ contaminationNeighborhood α P₀ := by
  constructor
  · intro htv
    obtain ⟨s, hs⟩ := exists_isHahnDecomposition P Q
    let μ : Measure Ω := P.restrict s + Q.restrict sᶜ
    have hμ_le_P : μ ≤ P :=
      (add_le_add_right hs.ge_on_compl _).trans_eq
        (Measure.restrict_add_restrict_compl hs.measurableSet)
    have hμ_le_Q : μ ≤ Q :=
      (add_le_add_left hs.le_on _).trans_eq (Measure.restrict_add_restrict_compl hs.measurableSet)
    have : IsFiniteMeasure μ := isFiniteMeasure_of_le P hμ_le_P
    have hμ_univ : μ Set.univ = ENNReal.ofReal (1 - tvDist P Q / 2) := by
      have hPsum : P.real s + P.real sᶜ = 1 := by
        rw [measureReal_compl hs.measurableSet, probReal_univ]; ring
      have hQsum : Q.real s + Q.real sᶜ = 1 := by
        rw [measureReal_compl hs.measurableSet, probReal_univ]; ring
      have htv_eq := hs.tvDist_eq
      have hsum : μ.real Set.univ = P.real s + Q.real sᶜ := by
        simp only [μ, Measure.real, _root_.add_apply, Measure.restrict_apply_univ]
        exact ENNReal.toReal_add (measure_ne_top P s) (measure_ne_top Q sᶜ)
      rw [← show μ.real Set.univ = 1 - tvDist P Q / 2 by linarith, ofReal_measureReal]
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
    have hmass_ge : 1 - α ≤ 1 - tvDist P Q / 2 := by linarith
    have hmass_pos : 0 < 1 - tvDist P Q / 2 := h1α_pos.trans_le hmass_ge
    let c : ℝ := 1 - tvDist P Q / 2
    let P₀ : Measure Ω := ENNReal.ofReal c⁻¹ • μ
    have hc_inv : ENNReal.ofReal c⁻¹ * ENNReal.ofReal c = 1 := by
      rw [mul_comm]; exact ofReal_mul_ofReal_inv hmass_pos
    have hP₀_prob : IsProbabilityMeasure P₀ := ⟨by
      simp only [P₀, _root_.smul_apply, smul_eq_mul, hμ_univ, c, hc_inv]⟩
    have hscale_le : ENNReal.ofReal (1 - α) * ENNReal.ofReal c⁻¹ ≤ 1 := by
      rw [← ENNReal.ofReal_mul h1α_pos.le, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (by rw [← div_eq_mul_inv]; exact (div_le_one hmass_pos).mpr hmass_ge)
    have htrim : ∀ R : Measure Ω, μ ≤ R → P₀ ∈ measureTrimmingSet α R := fun R hR ↦
      ⟨hP₀_prob, fun B _ ↦ by
        simp only [P₀, _root_.smul_apply, smul_eq_mul, ← mul_assoc]
        exact (mul_le_mul_left hscale_le (μ B)).trans (by simpa only [one_mul] using hR B)⟩
    exact ⟨P₀, hP₀_prob,
      (mem_contaminationNeighborhood_iff_mem_measureTrimmingSet hα P P₀).mpr (htrim P hμ_le_P),
      (mem_contaminationNeighborhood_iff_mem_measureTrimmingSet hα Q P₀).mpr (htrim Q hμ_le_Q)⟩
  · rintro ⟨P₀, hP₀_prob, hP, hQ⟩
    have : IsProbabilityMeasure P₀ := hP₀_prob
    exact tvDist_le_of_mem_contaminationNeighborhood_of_mem ⟨hα.1, hα.2.le⟩ hP hQ

/-- Total variation characterization via intersecting $\alpha$-trimming sets: for
$\alpha \in [0, 1)$ and probability measures $P, Q$ on `Ω`, `tvDist P Q ≤ 2 * α` if and only if
$R_\alpha(P) \cap R_\alpha(Q)$ is nonempty. -/
theorem tvDist_le_iff_nonempty_inter_measureTrimmingSet
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvDist P Q ≤ 2 * α ↔ (measureTrimmingSet α P ∩ measureTrimmingSet α Q).Nonempty := by
  rw [tvDist_le_iff_exists_mem_contaminationNeighborhood hα P Q]
  exact ⟨fun ⟨P₀, hP₀, hP, hQ⟩ ↦ by
      have : IsProbabilityMeasure P₀ := hP₀
      exact ⟨P₀, (mem_contaminationNeighborhood_iff_mem_measureTrimmingSet hα P P₀).mp hP,
        (mem_contaminationNeighborhood_iff_mem_measureTrimmingSet hα Q P₀).mp hQ⟩,
    fun ⟨P₀, hP, hQ⟩ ↦ by
      have : IsProbabilityMeasure P₀ := hP.1
      exact ⟨P₀, hP.1, (mem_contaminationNeighborhood_iff_mem_measureTrimmingSet hα P P₀).mpr hP,
        (mem_contaminationNeighborhood_iff_mem_measureTrimmingSet hα Q P₀).mpr hQ⟩⟩

end DualityAndTotalVariation

/-! ### CDF-level contamination and domination sets -/

section CdfContaminationAndDomination

/-- CDF-level Huber $\alpha$-contamination neighborhood $\mathcal{V}_\alpha(F_0)$: all functions
of the form $x \mapsto (1 - \alpha) F_0(x) + \alpha Q(x)$ where $Q$ satisfies
`ProbabilityTheory.IsCdf`. -/
def cdfContaminationNeighborhood (α : ℝ) (F₀ : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {F | ∃ Q : ℝ → ℝ, IsCdf Q ∧ F = fun x ↦ (1 - α) * F₀ x + α * Q x}

/-- Set-level unfolding of `ProbabilityTheory.cdfContaminationNeighborhood`. -/
theorem cdfContaminationNeighborhood_def (α : ℝ) (F₀ : ℝ → ℝ) :
    cdfContaminationNeighborhood α F₀ =
      {F | ∃ Q : ℝ → ℝ, IsCdf Q ∧ F = fun x ↦ (1 - α) * F₀ x + α * Q x} :=
  (rfl)

/-- Definitional unfolding of membership in `ProbabilityTheory.cdfContaminationNeighborhood`. -/
@[simp, grind =]
theorem mem_cdfContaminationNeighborhood_iff {α : ℝ} {F₀ F : ℝ → ℝ} :
    F ∈ cdfContaminationNeighborhood α F₀ ↔
      ∃ Q : ℝ → ℝ, IsCdf Q ∧ F = fun x ↦ (1 - α) * F₀ x + α * Q x :=
  Iff.rfl

/-- CDF-level $\alpha$-domination set $\mathcal{D}_\alpha(F)$: all cumulative distribution
functions $G$ satisfying $(1 - \alpha)(G(y) - G(x)) \le F(y) - F(x)$ for all $x \le y$. -/
def cdfDominationSet (α : ℝ) (F : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {G | IsCdf G ∧ ∀ x y, x ≤ y → (1 - α) * (G y - G x) ≤ F y - F x}

/-- Set-level unfolding of `ProbabilityTheory.cdfDominationSet`. -/
theorem cdfDominationSet_def (α : ℝ) (F : ℝ → ℝ) :
    cdfDominationSet α F =
      {G | IsCdf G ∧ ∀ x y, x ≤ y → (1 - α) * (G y - G x) ≤ F y - F x} :=
  (rfl)

/-- Definitional unfolding of membership in `ProbabilityTheory.cdfDominationSet`. -/
@[simp, grind =]
theorem mem_cdfDominationSet_iff {α : ℝ} {F G : ℝ → ℝ} :
    G ∈ cdfDominationSet α F ↔
      IsCdf G ∧ ∀ x y, x ≤ y → (1 - α) * (G y - G x) ≤ F y - F x :=
  Iff.rfl

/-- A convex combination $a F_1 + b F_2$ of two cumulative distribution functions with $a, b \ge 0$
and $a + b = 1$ satisfies `ProbabilityTheory.IsCdf`. -/
theorem IsCdf.comb {F₁ F₂ : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hF₁ : IsCdf F₁) (hF₂ : IsCdf F₂) : IsCdf (fun x ↦ a * F₁ x + b * F₂ x) where
  monotone _ _ hxy := add_le_add (mul_le_mul_of_nonneg_left (hF₁.monotone hxy) ha)
    (mul_le_mul_of_nonneg_left (hF₂.monotone hxy) hb)
  continuousWithinAt_Ici t := (continuousWithinAt_const.mul (hF₁.continuousWithinAt_Ici t)).add
    (continuousWithinAt_const.mul (hF₂.continuousWithinAt_Ici t))
  tendsto_atBot := by
    have h : Tendsto (fun x ↦ a * F₁ x + b * F₂ x) atBot (𝓝 (a * 0 + b * 0)) :=
      (tendsto_const_nhds.mul hF₁.tendsto_atBot).add (tendsto_const_nhds.mul hF₂.tendsto_atBot)
    simpa only [mul_zero, add_zero] using h
  tendsto_atTop := by
    have h : Tendsto (fun x ↦ a * F₁ x + b * F₂ x) atTop (𝓝 (a * 1 + b * 1)) :=
      (tendsto_const_nhds.mul hF₁.tendsto_atTop).add (tendsto_const_nhds.mul hF₂.tendsto_atTop)
    simpa only [mul_one, hab] using h

/-- For $\alpha \in [0, 1]$ and `IsCdf F₀`, every function in `cdfContaminationNeighborhood α F₀`
satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_of_mem_cdfContaminationNeighborhood {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {F₀ F : ℝ → ℝ} (hF₀ : IsCdf F₀) (hF : F ∈ cdfContaminationNeighborhood α F₀) :
    IsCdf F := by
  rcases hF with ⟨Q, hQ, rfl⟩
  exact hF₀.comb (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 α) hQ

/-- Every cumulative distribution function $F_0$ belongs to `cdfContaminationNeighborhood α F₀`
for every $\alpha \in \mathbb{R}$. -/
theorem self_mem_cdfContaminationNeighborhood (α : ℝ) {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀) :
    F₀ ∈ cdfContaminationNeighborhood α F₀ :=
  ⟨F₀, hF₀, funext fun _ ↦ by ring⟩

/-- At contamination level $\alpha = 0$, $F \in \mathcal{V}_0(F_0)$ if and only if $F = F_0$ for
any cumulative distribution function $F_0$. -/
theorem mem_cdfContaminationNeighborhood_zero_iff {F₀ F : ℝ → ℝ} (hF₀ : IsCdf F₀) :
    F ∈ cdfContaminationNeighborhood 0 F₀ ↔ F = F₀ :=
  ⟨fun ⟨_, _, h⟩ ↦ h.trans (funext fun _ ↦ by ring),
    by rintro rfl; exact self_mem_cdfContaminationNeighborhood 0 hF₀⟩

/-- At contamination level $\alpha = 0$, the CDF contamination neighborhood of a cumulative
distribution function $F_0$ reduces to the singleton $\{F_0\}$. -/
theorem cdfContaminationNeighborhood_zero {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀) :
    cdfContaminationNeighborhood 0 F₀ = {F₀} :=
  Set.ext fun _ ↦ mem_cdfContaminationNeighborhood_zero_iff hF₀

/-- Monotonicity of `cdfContaminationNeighborhood` in the contamination level: for
$0 \le \alpha \le \beta$ and `IsCdf F₀`,
$\mathcal{V}_\alpha(F_0) \subseteq \mathcal{V}_\beta(F_0)$. -/
theorem cdfContaminationNeighborhood_mono {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β)
    {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀) :
    cdfContaminationNeighborhood α F₀ ⊆ cdfContaminationNeighborhood β F₀ := by
  rintro F ⟨Q, hQ, rfl⟩
  rcases eq_or_lt_of_le (hα0.trans hαβ) with hβ0 | hβ_pos
  · obtain rfl : α = 0 := le_antisymm (hαβ.trans hβ0.symm.le) hα0
    exact hβ0 ▸ ⟨Q, hQ, rfl⟩
  · have hc_sum : (β - α) / β + α / β = 1 := by
      rw [← add_div, sub_add_cancel, div_self hβ_pos.ne']
    refine ⟨fun x ↦ (β - α) / β * F₀ x + α / β * Q x,
      hF₀.comb (div_nonneg (sub_nonneg.mpr hαβ) hβ_pos.le) (div_nonneg hα0 hβ_pos.le) hc_sum hQ,
      funext fun x ↦ ?_⟩
    have hβ_ne : β ≠ 0 := hβ_pos.ne'
    field_simp [hβ_ne]; ring

/-- For any $\alpha \in \mathbb{R}$ and $F_0 : \mathbb{R} \to \mathbb{R}$,
`cdfContaminationNeighborhood α F₀` is convex. -/
theorem convex_cdfContaminationNeighborhood (α : ℝ) (F₀ : ℝ → ℝ) :
    Convex ℝ (cdfContaminationNeighborhood α F₀) := by
  rintro _ ⟨Q₁, hQ₁, rfl⟩ _ ⟨Q₂, hQ₂, rfl⟩ a b ha hb hab
  refine ⟨fun x ↦ a * Q₁ x + b * Q₂ x, hQ₁.comb ha hb hab hQ₂, funext fun x ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    a * ((1 - α) * F₀ x + α * Q₁ x) + b * ((1 - α) * F₀ x + α * Q₂ x)
      = (a + b) * (1 - α) * F₀ x + α * (a * Q₁ x + b * Q₂ x) := by ring
    _ = (1 - α) * F₀ x + α * (a * Q₁ x + b * Q₂ x) := by rw [hab, one_mul]

/-- Measure-to-CDF correspondence for Huber contamination neighborhoods on `ℝ`: for probability
measures $P, P_0$ on `ℝ` and $\alpha \in [0, 1]$, $P \in \mathcal{V}_\alpha(P_0)$ if and only if
`cdf P ∈ cdfContaminationNeighborhood α (cdf P₀)`. -/
theorem mem_contaminationNeighborhood_iff_cdf_mem_cdfContaminationNeighborhood
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (P P₀ : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] :
    P ∈ contaminationNeighborhood α P₀ ↔
      (cdf P : ℝ → ℝ) ∈ cdfContaminationNeighborhood α (cdf P₀) := by
  constructor
  · rintro ⟨_, Q, hQ_prob, hP_eq⟩
    have : IsProbabilityMeasure Q := hQ_prob
    exact ⟨cdf Q, isCdf_cdf Q, funext fun x ↦ by rw [hP_eq, cdf_ofReal_smul_add_smul hα P₀ Q x]⟩
  · rintro ⟨Q_F, hQ_F, h_cdf_eq⟩
    let Q : Measure ℝ := hQ_F.toStieltjesFunction.measure
    have hQ_prob : IsProbabilityMeasure Q := hQ_F.isProbabilityMeasure_measure
    have : IsProbabilityMeasure (ENNReal.ofReal (1 - α) • P₀ + ENNReal.ofReal α • Q) :=
      isProbabilityMeasure_ofReal_smul_add_smul (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 α) P₀ Q
    refine ⟨inferInstance, Q, hQ_prob, Measure.eq_of_cdf _ _ ?_⟩
    ext x
    rw [congrFun h_cdf_eq x, cdf_ofReal_smul_add_smul hα P₀ Q x, hQ_F.cdf_measure]

/-- CDF-level Huber–domination duality: for $\alpha \in [0, 1)$ and cumulative distribution
functions $F, F_0$, $F_0 \in \mathcal{D}_\alpha(F)$ if and only if
$F \in \mathcal{V}_\alpha(F_0)$. -/
theorem mem_cdfDominationSet_iff_mem_cdfContaminationNeighborhood
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {F F₀ : ℝ → ℝ} (hF : IsCdf F) (hF₀ : IsCdf F₀) :
    F₀ ∈ cdfDominationSet α F ↔ F ∈ cdfContaminationNeighborhood α F₀ := by
  constructor
  · rintro ⟨_, hdom⟩
    rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
    · refine ⟨F₀, hF₀, funext fun x ↦ ?_⟩
      have hbot : Tendsto (fun w ↦ F w - F₀ w) atBot (𝓝 0) := by
        simpa using hF.tendsto_atBot.sub hF₀.tendsto_atBot
      have htop : Tendsto (fun w ↦ F w - F₀ w) atTop (𝓝 0) := by
        simpa using hF.tendsto_atTop.sub hF₀.tendsto_atTop
      have hnonneg : 0 ≤ F x - F₀ x :=
        le_of_tendsto hbot (eventually_atBot.mpr ⟨x, fun w hw ↦ by linarith [hdom w x hw]⟩)
      have hnonpos : F x - F₀ x ≤ 0 :=
        ge_of_tendsto htop (eventually_atTop.mpr ⟨x, fun w hw ↦ by linarith [hdom x w hw]⟩)
      linarith
    · let Q : ℝ → ℝ := fun x ↦ (F x - (1 - α) * F₀ x) / α
      have hQ : IsCdf Q :=
        ⟨fun x y hxy ↦ div_le_div_of_nonneg_right (by linarith [hdom x y hxy]) hα_pos.le,
          fun x ↦ ((hF.continuousWithinAt_Ici x).sub
            (continuousWithinAt_const.mul (hF₀.continuousWithinAt_Ici x))).div_const α,
          by
            have hbot : Tendsto Q atBot (𝓝 ((0 - (1 - α) * 0) / α)) :=
              (hF.tendsto_atBot.sub (tendsto_const_nhds.mul hF₀.tendsto_atBot)).div_const α
            simpa only [mul_zero, sub_zero, zero_div] using hbot,
          by
            have htop : Tendsto Q atTop (𝓝 ((1 - (1 - α) * 1) / α)) :=
              (hF.tendsto_atTop.sub (tendsto_const_nhds.mul hF₀.tendsto_atTop)).div_const α
            have h1 : (1 - (1 - α) * 1) / α = 1 := by field_simp [hα_pos.ne']; ring
            simpa only [h1] using htop⟩
      refine ⟨Q, hQ, funext fun x ↦ ?_⟩
      dsimp only [Q]; field_simp [hα_pos.ne']; ring
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨hF₀, fun x y hxy ↦ ?_⟩
    linarith [mul_nonneg hα.1 (sub_nonneg.mpr (hQ.monotone hxy))]

/-- Equivalence between measure-level $\alpha$-trimming $P_0 \in R_\alpha(P)$ and CDF-level
domination `cdf P₀ ∈ cdfDominationSet α (cdf P)` for probability measures $P, P_0$ on `ℝ` and
$\alpha \in [0, 1)$. -/
theorem mem_measureTrimmingSet_iff_cdf_mem_cdfDominationSet
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (P P₀ : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] :
    P₀ ∈ measureTrimmingSet α P ↔ (cdf P₀ : ℝ → ℝ) ∈ cdfDominationSet α (cdf P) := by
  rw [← mem_contaminationNeighborhood_iff_mem_measureTrimmingSet hα P P₀,
    mem_contaminationNeighborhood_iff_cdf_mem_cdfContaminationNeighborhood ⟨hα.1, hα.2.le⟩ P P₀,
    mem_cdfDominationSet_iff_mem_cdfContaminationNeighborhood hα (isCdf_cdf P) (isCdf_cdf P₀)]

/-- The image of `measureTrimmingSet α P` under `μ ↦ (cdf μ : ℝ → ℝ)` equals
`cdfDominationSet α (cdf P)` for any probability measure $P$ on `ℝ` and $\alpha \in [0, 1)$. -/
theorem image_cdf_measureTrimmingSet_eq_cdfDominationSet
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (P : Measure ℝ) [IsProbabilityMeasure P] :
    (fun μ : Measure ℝ ↦ (cdf μ : ℝ → ℝ)) '' measureTrimmingSet α P =
      cdfDominationSet α (cdf P) := by
  ext F₀
  refine ⟨fun ⟨P₀, hP₀, hEq⟩ ↦ ?_, fun hF₀ ↦ ?_⟩
  · have : IsProbabilityMeasure P₀ := hP₀.1
    exact hEq ▸ (mem_measureTrimmingSet_iff_cdf_mem_cdfDominationSet hα P P₀).mp hP₀
  · let P₀ : Measure ℝ := hF₀.1.toStieltjesFunction.measure
    have : IsProbabilityMeasure P₀ := hF₀.1.isProbabilityMeasure_measure
    refine ⟨P₀, ?_, hF₀.1.cdf_measure⟩
    rwa [mem_measureTrimmingSet_iff_cdf_mem_cdfDominationSet hα P P₀, hF₀.1.cdf_measure]

/-- Positive non-vacuity witness for `ProbabilityTheory.cdfContaminationNeighborhood` on `ℝ`. -/
theorem exists_mem_cdfContaminationNeighborhood :
    ∃ F : ℝ → ℝ, F ∈ cdfContaminationNeighborhood (1 / 2) (cdf (Measure.dirac (0 : ℝ))) :=
  ⟨cdf (Measure.dirac 0), self_mem_cdfContaminationNeighborhood _ (isCdf_cdf _)⟩

/-- Negative non-tautology witness for `ProbabilityTheory.cdfContaminationNeighborhood` on `ℝ`,
realized by the CDF of `Measure.dirac 1` outside
`cdfContaminationNeighborhood (1 / 2) (cdf (Measure.dirac 0))`. -/
theorem exists_not_mem_cdfContaminationNeighborhood :
    ∃ F : ℝ → ℝ, IsCdf F ∧
      F ∉ cdfContaminationNeighborhood (1 / 2) (cdf (Measure.dirac (0 : ℝ))) :=
  ⟨cdf (Measure.dirac 1), isCdf_cdf _, fun hmem ↦
    dirac_one_not_mem_contaminationNeighborhood_dirac_zero
      ((mem_contaminationNeighborhood_iff_cdf_mem_cdfContaminationNeighborhood
        ⟨by norm_num, by norm_num⟩ (Measure.dirac 1) (Measure.dirac 0)).mpr hmem)⟩

/-- Positive non-vacuity witness for `ProbabilityTheory.cdfDominationSet` on `ℝ`. -/
theorem exists_mem_cdfDominationSet :
    ∃ G : ℝ → ℝ, G ∈ cdfDominationSet (1 / 2) (cdf (Measure.dirac (0 : ℝ))) :=
  ⟨cdf (Measure.dirac 0), isCdf_cdf _, fun x y hxy ↦ by
    linarith [sub_nonneg.mpr (monotone_cdf (Measure.dirac (0 : ℝ)) hxy)]⟩

/-- Negative non-tautology witness for `ProbabilityTheory.cdfDominationSet` on `ℝ`, realized by the
CDF of `Measure.dirac 1` outside `cdfDominationSet (1 / 2) (cdf (Measure.dirac 0))`. -/
theorem exists_not_mem_cdfDominationSet :
    ∃ G : ℝ → ℝ, IsCdf G ∧ G ∉ cdfDominationSet (1 / 2) (cdf (Measure.dirac (0 : ℝ))) :=
  ⟨cdf (Measure.dirac 1), isCdf_cdf _, fun hmem ↦
    dirac_one_not_mem_measureTrimmingSet_dirac_zero
      ((mem_measureTrimmingSet_iff_cdf_mem_cdfDominationSet
        ⟨by norm_num, by norm_num⟩ (Measure.dirac 0) (Measure.dirac 1)).mpr hmem)⟩

end CdfContaminationAndDomination

end ProbabilityTheory
