module

public import PaperLib.Probability.Malliavin.Rademacher.SteinDecomposition

import PaperLib.Probability.Malliavin.Rademacher.ResolventBounds
import PaperLib.Probability.Malliavin.Rademacher.SkorokhodIsometry
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Rademacher Second-Order Poincaré Inequalities

Discrete second-order Poincaré quantities `B₁..B₅`, unconditional second-order `L²` bounds on
`1 - W_p(F)` and the Malliavin–Stein divergence remainder `δ(u_F)`, and uniform, tail-concentration,
and polynomial-moment Kolmogorov Berry–Esseen corollaries on `(ℕ → ℝ, rademacherSeqLaw p)`,
proved under standard Lean axioms following Eichelsbacher, Rednoß, Thäle, and Zheng (2023),
*Ann. Inst. H. Poincaré Probab. Stat.* 59(1), 271–302, Theorem 4.1.

## Main declarations

* `ProbabilityTheory.rademacherSecondOrderB1ENN`–`ProbabilityTheory.rademacherSecondOrderB5ENN`,
  `ProbabilityTheory.rademacherSecondOrderB1`–`ProbabilityTheory.rademacherSecondOrderB5`,
  `ProbabilityTheory.eLpNorm_two_eq_ofReal_sqrt_integral_sq`:
  canonical `ℝ≥0∞` and `ℝ` second-order discrete Poincaré quantities and `L²`-norm conversion.
* `ProbabilityTheory.rademacher_eLpNorm_one_sub_steinWeight_le_secondOrderPoincare`,
  `ProbabilityTheory.rademacher_eLpNorm_div_le_secondOrderPoincare`, and consequences
  `ProbabilityTheory.memLp_one_sub_rademacherSteinWeight`,
  `ProbabilityTheory.sqrt_integral_one_sub_rademacherSteinWeight_sq_le`,
  `ProbabilityTheory.sqrt_integral_rademacherDiv_sq_le`,
  `ProbabilityTheory.rademacher_secondOrderPoincare_uniform`,
  `ProbabilityTheory.HasLaw.rademacher_secondOrderPoincare_uniform`,
  `ProbabilityTheory.rademacher_secondOrderPoincare_of_tail_le`,
  `ProbabilityTheory.rademacher_secondOrderPoincare_of_integral_pow_le`.
* `ProbabilityTheory.rademacherSecondOrder_stdCoord_witness`,
  `ProbabilityTheory.rademacherSecondOrder_sharpness_without_variance_one`,
  `ProbabilityTheory.not_rademacher_eLpNorm_one_sub_steinWeight_le_without_variance_one`,
  `ProbabilityTheory.rademacherSecondOrder_asymmetric_stdCoord_div`:
  base-case and sharpness counterexamples under standard Lean axioms.

## References

* P. Eichelsbacher, B. Rednoß, C. Thäle, and G. Zheng, *A simplified second-order Gaussian
  Poincaré inequality in discrete setting with applications*, Ann. Inst. H. Poincaré Probab. Stat.
  59(1), 271–302 (2023), Theorem 4.1.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

private lemma sobolev_memLp {p : ℕ → ℝ} {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F) :
    MemLp F 2 (rademacherSeqLaw p) := ((inRademacherSobolev_iff p F).mp hF).1

private lemma div_memLp_K {p : ℕ → ℝ} {u : ℕ → (ℕ → ℝ) → ℝ} {K : (ℕ → ℝ) → ℝ}
    (h : HasRademacherDiv p u K) : MemLp K 2 (rademacherSeqLaw p) :=
  ((hasRademacherDiv_iff p u K).mp h).2.2.1

private lemma div_eq {p : ℕ → ℝ} {u : ℕ → (ℕ → ℝ) → ℝ} {K : (ℕ → ℝ) → ℝ}
    (h : HasRademacherDiv p u K) {G : (ℕ → ℝ) → ℝ} (hG : InRademacherSobolev p G) :
    ∫ x, (∑' k : ℕ, rademacherGrad p k G x * u k x) ∂(rademacherSeqLaw p) =
      ∫ x, G x * K x ∂(rademacherSeqLaw p) :=
  ((hasRademacherDiv_iff p u K).mp h).2.2.2 G hG

/-! ### 1. Second-Order Poincaré Quantities `B₁..B₅` and `L²` Bounds -/

section SecondOrderQuantities

/-- First second-order Rademacher Poincaré quantity `B₁` in `ℝ≥0∞`. -/
def rademacherSecondOrderB1ENN (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, ∑' k : ℕ, ∑' l : ℕ,
    (∫⁻ x, ENNReal.ofReal ((rademacherGrad p j F x) ^ 2 * (rademacherGrad p k F x) ^ 2)
      ∂(rademacherSeqLaw p)) ^ (1 / 2 : ℝ) *
    (∫⁻ x, ENNReal.ofReal ((rademacherGrad2 p l j F x) ^ 2 * (rademacherGrad2 p l k F x) ^ 2)
      ∂(rademacherSeqLaw p)) ^ (1 / 2 : ℝ)

/-- Definitional expansion of `ProbabilityTheory.rademacherSecondOrderB1ENN`. -/
theorem rademacherSecondOrderB1ENN_def (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) :
    rademacherSecondOrderB1ENN p F = ∑' j : ℕ, ∑' k : ℕ, ∑' l : ℕ,
      (∫⁻ x, ENNReal.ofReal ((rademacherGrad p j F x) ^ 2 * (rademacherGrad p k F x) ^ 2)
        ∂(rademacherSeqLaw p)) ^ (1 / 2 : ℝ) *
      (∫⁻ x, ENNReal.ofReal ((rademacherGrad2 p l j F x) ^ 2 * (rademacherGrad2 p l k F x) ^ 2)
        ∂(rademacherSeqLaw p)) ^ (1 / 2 : ℝ) := by rfl

/-- Second second-order Rademacher Poincaré quantity `B₂` in `ℝ≥0∞`. -/
def rademacherSecondOrderB2ENN (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, ∑' k : ℕ, ∑' l : ℕ, (ENNReal.ofReal (p l * (1 - p l)))⁻¹ *
    ∫⁻ x, ENNReal.ofReal ((rademacherGrad2 p l j F x) ^ 2 * (rademacherGrad2 p l k F x) ^ 2)
      ∂(rademacherSeqLaw p)

/-- Definitional expansion of `ProbabilityTheory.rademacherSecondOrderB2ENN`. -/
theorem rademacherSecondOrderB2ENN_def (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) :
    rademacherSecondOrderB2ENN p F = ∑' j : ℕ, ∑' k : ℕ, ∑' l : ℕ,
      (ENNReal.ofReal (p l * (1 - p l)))⁻¹ *
        ∫⁻ x, ENNReal.ofReal ((rademacherGrad2 p l j F x) ^ 2 * (rademacherGrad2 p l k F x) ^ 2)
          ∂(rademacherSeqLaw p) := by rfl

/-- Third second-order Rademacher Poincaré quantity `B₃` in `ℝ≥0∞`. -/
def rademacherSecondOrderB3ENN (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, (ENNReal.ofReal (p k * (1 - p k)))⁻¹ *
    ∫⁻ x, ENNReal.ofReal ((rademacherGrad p k F x) ^ 4) ∂(rademacherSeqLaw p)

/-- Definitional expansion of `ProbabilityTheory.rademacherSecondOrderB3ENN`. -/
theorem rademacherSecondOrderB3ENN_def (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) :
    rademacherSecondOrderB3ENN p F = ∑' k : ℕ, (ENNReal.ofReal (p k * (1 - p k)))⁻¹ *
      ∫⁻ x, ENNReal.ofReal ((rademacherGrad p k F x) ^ 4) ∂(rademacherSeqLaw p) := by rfl

/-- Fourth second-order Rademacher Poincaré quantity `B₄` in `ℝ≥0∞`. -/
def rademacherSecondOrderB4ENN (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ∑' l : ℕ, (ENNReal.ofReal (p k * (1 - p k)))⁻¹ *
    (∫⁻ x, ENNReal.ofReal ((rademacherGrad p k F x) ^ 4)
      ∂(rademacherSeqLaw p)) ^ (1 / 2 : ℝ) *
    (∫⁻ x, ENNReal.ofReal ((rademacherGrad2 p l k F x) ^ 4)
      ∂(rademacherSeqLaw p)) ^ (1 / 2 : ℝ)

/-- Definitional expansion of `ProbabilityTheory.rademacherSecondOrderB4ENN`. -/
theorem rademacherSecondOrderB4ENN_def (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) :
    rademacherSecondOrderB4ENN p F = ∑' k : ℕ, ∑' l : ℕ, (ENNReal.ofReal (p k * (1 - p k)))⁻¹ *
      (∫⁻ x, ENNReal.ofReal ((rademacherGrad p k F x) ^ 4)
        ∂(rademacherSeqLaw p)) ^ (1 / 2 : ℝ) *
      (∫⁻ x, ENNReal.ofReal ((rademacherGrad2 p l k F x) ^ 4)
        ∂(rademacherSeqLaw p)) ^ (1 / 2 : ℝ) := by rfl

/-- Fifth second-order Rademacher Poincaré quantity `B₅` in `ℝ≥0∞`. -/
def rademacherSecondOrderB5ENN (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ∑' l : ℕ, (ENNReal.ofReal (p k * (1 - p k) * (p l * (1 - p l))))⁻¹ *
    ∫⁻ x, ENNReal.ofReal ((rademacherGrad2 p l k F x) ^ 4) ∂(rademacherSeqLaw p)

/-- Definitional expansion of `ProbabilityTheory.rademacherSecondOrderB5ENN`. -/
theorem rademacherSecondOrderB5ENN_def (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) :
    rademacherSecondOrderB5ENN p F = ∑' k : ℕ, ∑' l : ℕ,
      (ENNReal.ofReal (p k * (1 - p k) * (p l * (1 - p l))))⁻¹ *
        ∫⁻ x, ENNReal.ofReal ((rademacherGrad2 p l k F x) ^ 4) ∂(rademacherSeqLaw p) := by rfl

/-- Real-valued first second-order Rademacher Poincaré quantity `B₁` (via `.toReal`). -/
def rademacherSecondOrderB1 (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) : ℝ :=
  (rademacherSecondOrderB1ENN p F).toReal

/-- Definitional expansion of `ProbabilityTheory.rademacherSecondOrderB1`. -/
theorem rademacherSecondOrderB1_def (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) :
    rademacherSecondOrderB1 p F = (rademacherSecondOrderB1ENN p F).toReal := by rfl

/-- Nonnegativity of `rademacherSecondOrderB1`. -/
@[simp] theorem rademacherSecondOrderB1_nonneg (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) :
    0 ≤ rademacherSecondOrderB1 p F := ENNReal.toReal_nonneg

/-- Exact `ℝ≥0∞` conversion for `rademacherSecondOrderB1` when finite. -/
theorem ofReal_rademacherSecondOrderB1 {p : ℕ → ℝ} {F : (ℕ → ℝ) → ℝ}
    (h : rademacherSecondOrderB1ENN p F ≠ ⊤) :
    ENNReal.ofReal (rademacherSecondOrderB1 p F) = rademacherSecondOrderB1ENN p F :=
  ENNReal.ofReal_toReal h

/-- Real-valued second second-order Rademacher Poincaré quantity `B₂` (via `.toReal`). -/
def rademacherSecondOrderB2 (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) : ℝ :=
  (rademacherSecondOrderB2ENN p F).toReal

/-- Definitional expansion of `ProbabilityTheory.rademacherSecondOrderB2`. -/
theorem rademacherSecondOrderB2_def (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) :
    rademacherSecondOrderB2 p F = (rademacherSecondOrderB2ENN p F).toReal := by rfl

/-- Nonnegativity of `rademacherSecondOrderB2`. -/
@[simp] theorem rademacherSecondOrderB2_nonneg (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) :
    0 ≤ rademacherSecondOrderB2 p F := ENNReal.toReal_nonneg

/-- Exact `ℝ≥0∞` conversion for `rademacherSecondOrderB2` when finite. -/
theorem ofReal_rademacherSecondOrderB2 {p : ℕ → ℝ} {F : (ℕ → ℝ) → ℝ}
    (h : rademacherSecondOrderB2ENN p F ≠ ⊤) :
    ENNReal.ofReal (rademacherSecondOrderB2 p F) = rademacherSecondOrderB2ENN p F :=
  ENNReal.ofReal_toReal h

/-- Real-valued third second-order Rademacher Poincaré quantity `B₃` (via `.toReal`). -/
def rademacherSecondOrderB3 (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) : ℝ :=
  (rademacherSecondOrderB3ENN p F).toReal

/-- Definitional expansion of `ProbabilityTheory.rademacherSecondOrderB3`. -/
theorem rademacherSecondOrderB3_def (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) :
    rademacherSecondOrderB3 p F = (rademacherSecondOrderB3ENN p F).toReal := by rfl

/-- Nonnegativity of `rademacherSecondOrderB3`. -/
@[simp] theorem rademacherSecondOrderB3_nonneg (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) :
    0 ≤ rademacherSecondOrderB3 p F := ENNReal.toReal_nonneg

/-- Exact `ℝ≥0∞` conversion for `rademacherSecondOrderB3` when finite. -/
theorem ofReal_rademacherSecondOrderB3 {p : ℕ → ℝ} {F : (ℕ → ℝ) → ℝ}
    (h : rademacherSecondOrderB3ENN p F ≠ ⊤) :
    ENNReal.ofReal (rademacherSecondOrderB3 p F) = rademacherSecondOrderB3ENN p F :=
  ENNReal.ofReal_toReal h

/-- Real-valued fourth second-order Rademacher Poincaré quantity `B₄` (via `.toReal`). -/
def rademacherSecondOrderB4 (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) : ℝ :=
  (rademacherSecondOrderB4ENN p F).toReal

/-- Definitional expansion of `ProbabilityTheory.rademacherSecondOrderB4`. -/
theorem rademacherSecondOrderB4_def (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) :
    rademacherSecondOrderB4 p F = (rademacherSecondOrderB4ENN p F).toReal := by rfl

/-- Nonnegativity of `rademacherSecondOrderB4`. -/
@[simp] theorem rademacherSecondOrderB4_nonneg (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) :
    0 ≤ rademacherSecondOrderB4 p F := ENNReal.toReal_nonneg

/-- Exact `ℝ≥0∞` conversion for `rademacherSecondOrderB4` when finite. -/
theorem ofReal_rademacherSecondOrderB4 {p : ℕ → ℝ} {F : (ℕ → ℝ) → ℝ}
    (h : rademacherSecondOrderB4ENN p F ≠ ⊤) :
    ENNReal.ofReal (rademacherSecondOrderB4 p F) = rademacherSecondOrderB4ENN p F :=
  ENNReal.ofReal_toReal h

/-- Real-valued fifth second-order Rademacher Poincaré quantity `B₅` (via `.toReal`). -/
def rademacherSecondOrderB5 (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) : ℝ :=
  (rademacherSecondOrderB5ENN p F).toReal

/-- Definitional expansion of `ProbabilityTheory.rademacherSecondOrderB5`. -/
theorem rademacherSecondOrderB5_def (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) :
    rademacherSecondOrderB5 p F = (rademacherSecondOrderB5ENN p F).toReal := by rfl

/-- Nonnegativity of `rademacherSecondOrderB5`. -/
@[simp] theorem rademacherSecondOrderB5_nonneg (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) :
    0 ≤ rademacherSecondOrderB5 p F := ENNReal.toReal_nonneg

/-- Exact `ℝ≥0∞` conversion for `rademacherSecondOrderB5` when finite. -/
theorem ofReal_rademacherSecondOrderB5 {p : ℕ → ℝ} {F : (ℕ → ℝ) → ℝ}
    (h : rademacherSecondOrderB5ENN p F ≠ ⊤) :
    ENNReal.ofReal (rademacherSecondOrderB5 p F) = rademacherSecondOrderB5ENN p F :=
  ENNReal.ofReal_toReal h

/-- `rademacherSecondOrderB1ENN` vanishes on constant functions. -/
@[simp] theorem rademacherSecondOrderB1ENN_const (p : ℕ → ℝ) (c : ℝ) :
    rademacherSecondOrderB1ENN p (fun _ ↦ c) = 0 := by simp [rademacherSecondOrderB1ENN_def]

/-- `rademacherSecondOrderB2ENN` vanishes on constant functions. -/
@[simp] theorem rademacherSecondOrderB2ENN_const (p : ℕ → ℝ) (c : ℝ) :
    rademacherSecondOrderB2ENN p (fun _ ↦ c) = 0 := by simp [rademacherSecondOrderB2ENN_def]

/-- `rademacherSecondOrderB3ENN` vanishes on constant functions. -/
@[simp] theorem rademacherSecondOrderB3ENN_const (p : ℕ → ℝ) (c : ℝ) :
    rademacherSecondOrderB3ENN p (fun _ ↦ c) = 0 := by simp [rademacherSecondOrderB3ENN_def]

/-- `rademacherSecondOrderB4ENN` vanishes on constant functions. -/
@[simp] theorem rademacherSecondOrderB4ENN_const (p : ℕ → ℝ) (c : ℝ) :
    rademacherSecondOrderB4ENN p (fun _ ↦ c) = 0 := by simp [rademacherSecondOrderB4ENN_def]

/-- `rademacherSecondOrderB5ENN` vanishes on constant functions. -/
@[simp] theorem rademacherSecondOrderB5ENN_const (p : ℕ → ℝ) (c : ℝ) :
    rademacherSecondOrderB5ENN p (fun _ ↦ c) = 0 := by simp [rademacherSecondOrderB5ENN_def]

/-- `rademacherSecondOrderB1` vanishes on constant functions. -/
@[simp] theorem rademacherSecondOrderB1_const (p : ℕ → ℝ) (c : ℝ) :
    rademacherSecondOrderB1 p (fun _ ↦ c) = 0 := by simp [rademacherSecondOrderB1_def]

/-- `rademacherSecondOrderB2` vanishes on constant functions. -/
@[simp] theorem rademacherSecondOrderB2_const (p : ℕ → ℝ) (c : ℝ) :
    rademacherSecondOrderB2 p (fun _ ↦ c) = 0 := by simp [rademacherSecondOrderB2_def]

/-- `rademacherSecondOrderB3` vanishes on constant functions. -/
@[simp] theorem rademacherSecondOrderB3_const (p : ℕ → ℝ) (c : ℝ) :
    rademacherSecondOrderB3 p (fun _ ↦ c) = 0 := by simp [rademacherSecondOrderB3_def]

/-- `rademacherSecondOrderB4` vanishes on constant functions. -/
@[simp] theorem rademacherSecondOrderB4_const (p : ℕ → ℝ) (c : ℝ) :
    rademacherSecondOrderB4 p (fun _ ↦ c) = 0 := by simp [rademacherSecondOrderB4_def]

/-- `rademacherSecondOrderB5` vanishes on constant functions. -/
@[simp] theorem rademacherSecondOrderB5_const (p : ℕ → ℝ) (c : ℝ) :
    rademacherSecondOrderB5 p (fun _ ↦ c) = 0 := by simp [rademacherSecondOrderB5_def]

/-- Exact conversion `eLpNorm g 2 μ = ENNReal.ofReal (√(∫ x, g x ^ 2 ∂μ))` for `g ∈ L²(μ)`. -/
theorem eLpNorm_two_eq_ofReal_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : MemLp g 2 μ) :
    eLpNorm g 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, g x ^ 2 ∂μ)) := by
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hg.aestronglyMeasurable]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hpt (x : α) : ‖g x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (g x ^ 2) := by
    rw [Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
  simp_rw [h2, hpt, ← ofReal_integral_eq_lintegral_ofReal hg.integrable_sq
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  rw [ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_eq_rpow]

end SecondOrderQuantities

section SecondOrderProofHelpers

private lemma ennreal_rpow_half_of_ne_top {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    b ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt b.toReal) := by
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
    (by norm_num : (0 : ℝ) ≤ 1 / 2), ENNReal.ofReal_toReal hb]

private lemma ennreal_tsum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    (∑' l : ℕ, ∑ i ∈ s, f i l) = ∑ i ∈ s, ∑' l : ℕ, f i l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp_rw [Finset.sum_insert ha, tsum_add, ih]

private lemma ennreal_le_tsum (f : ℕ → ℝ≥0∞) (i : ℕ) : f i ≤ ∑' j, f j := le_tsum f i

private lemma ennreal_le_tsum2 (f : ℕ → ℕ → ℝ≥0∞) (k l : ℕ) : f k l ≤ ∑' a, ∑' b, f a b :=
  (ennreal_le_tsum (f k) l).trans (ennreal_le_tsum (fun a ↦ ∑' b, f a b) k)

private lemma ennreal_le_tsum3 (f : ℕ → ℕ → ℕ → ℝ≥0∞) (j k l : ℕ) :
    f j k l ≤ ∑' a, ∑' b, ∑' c, f a b c :=
  (ennreal_le_tsum2 (f j) k l).trans (ennreal_le_tsum (fun a ↦ ∑' b, ∑' c, f a b c) j)

private lemma ne_top_of_mul_le_ne_top {a b c : ℝ≥0∞} (hb : b ≠ ⊤) (ha : a ≠ 0) (hle : a * c ≤ b) :
    c ≠ ⊤ := fun htop ↦ ne_top_of_le_ne_top hb hle (by rw [htop, ENNReal.mul_top ha])

private lemma real_sum_le_toReal_tsum {f : ℕ → ℝ} {g : ℕ → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hnn : ∀ k, 0 ≤ f k) (heq : ∀ k, ENNReal.ofReal (f k) = g k) (hB_eq : B = ∑' k, g k)
    (N : ℕ) : ∑ k ∈ Finset.range N, f k ≤ B.toReal := by
  refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_
  rw [ENNReal.ofReal_toReal hB, hB_eq, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hnn k]
  simpa only [heq] using sum_le_tsum (Finset.range N) (f := g)

private lemma real_sum2_le_toReal_tsum2 {f : ℕ → ℕ → ℝ} {g : ℕ → ℕ → ℝ≥0∞} {B : ℝ≥0∞}
    (hB : B ≠ ⊤) (hnn : ∀ k l, 0 ≤ f k l) (heq : ∀ k l, ENNReal.ofReal (f k l) = g k l)
    (hB_eq : B = ∑' k, ∑' l, g k l) (N : ℕ) :
    ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, f k l ≤ B.toReal := by
  refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_
  rw [ENNReal.ofReal_toReal hB, hB_eq,
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hnn k l]
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (sum_le_tsum _)
  rw [ENNReal.ofReal_sum_of_nonneg fun l _ ↦ hnn k l]
  simpa only [heq] using sum_le_tsum (Finset.range N) (f := g k)

private lemma memLp_four_of_lintegral_pow_four_ne_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hfin : (∫⁻ x, ENNReal.ofReal (f x ^ 4) ∂μ) ≠ ⊤) : MemLp f 4 μ := by
  rw [MemLp, MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  have hpt (x : α) : ‖f x‖ₑ ^ (4 : ℝ) = ENNReal.ofReal (f x ^ 4) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  simp_rw [h4, hpt]; exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin

private lemma integrable_pow_four_of_memLp_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 4 μ) : Integrable (fun x ↦ f x ^ 4) μ := by
  have h := hf.integrable_norm_rpow (by norm_num) (by norm_num)
  rwa [show (fun x ↦ ‖f x‖ ^ (4 : ℝ≥0∞).toReal) = fun x ↦ f x ^ 4 from funext fun x ↦ by
    rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
      show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]] at h

private lemma memLp_sq_two_of_memLp_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 4 μ) : MemLp (fun x ↦ f x ^ 2) 2 μ :=
  (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)).mpr <| by
    simpa only [Pi.pow_apply, ← pow_mul] using integrable_pow_four_of_memLp_four hf

private lemma integrable_sq_mul_sq_of_memLp_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    Integrable (fun x ↦ f x ^ 2 * g x ^ 2) μ :=
  (memLp_sq_two_of_memLp_four hf).integrable_mul (memLp_sq_two_of_memLp_four hg)

private lemma memLp_mul_two_of_memLp_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) : MemLp (fun x ↦ f x * g x) 2 μ :=
  (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)).mpr <| by
    simpa only [Pi.mul_apply, mul_pow] using integrable_sq_mul_sq_of_memLp_four hf hg

private lemma integral_sq_mul_sq_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    ∫ x, f x ^ 2 * g x ^ 2 ∂μ ≤ Real.sqrt (∫ x, f x ^ 4 ∂μ) * Real.sqrt (∫ x, g x ^ 4 ∂μ) := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_sq_two_of_memLp_four hf) (memLp_sq_two_of_memLp_four hg)
  rw [show (fun x ↦ (f x ^ 2) ^ 2) = fun x ↦ f x ^ 4 from funext fun x ↦ by ring,
    show (fun x ↦ (g x ^ 2) ^ 2) = fun x ↦ g x ^ 4 from funext fun x ↦ by ring] at hcs
  rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ by positivity)]; exact Real.le_sqrt_of_sq_le hcs

private lemma ofReal_sqrt_integral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : Integrable g μ) (hnn : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (Real.sqrt (∫ x, g x ∂μ)) = (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hnn) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall hnn)]

private lemma integral_sub_const_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : MemLp g 2 μ) (a : ℝ) :
    ∫ x, (a - g x) ^ 2 ∂μ = Var[g; μ] + (a - ∫ x, g x ∂μ) ^ 2 := by
  have hi1 : Integrable (fun _ : α ↦ a ^ 2) μ := integrable_const _
  have hi2 : Integrable (fun x ↦ (2 * a) * g x) μ := (hg.integrable one_le_two).const_mul _
  have hi12 : Integrable (fun x ↦ a ^ 2 - (2 * a) * g x) μ := hi1.sub hi2
  rw [show (fun x ↦ (a - g x) ^ 2) = fun x ↦ (a ^ 2 - (2 * a) * g x) + g x ^ 2 from
      funext fun x ↦ by ring,
    integral_add hi12 hg.integrable_sq, integral_sub hi1 hi2, integral_const,
    probReal_univ, one_smul, integral_const_mul, variance_eq_sub hg]
  simp only [Pi.pow_apply]; ring

private lemma memLp_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) q μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) q μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_range_sum_fun {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℕ → α → ℝ) (hf : ∀ k, Integrable (f k) μ) (N : ℕ) :
    Integrable (fun x ↦ ∑ k ∈ Finset.range N, f k x) μ ∧
      ∫ x, (∑ k ∈ Finset.range N, f k x) ∂μ = ∑ k ∈ Finset.range N, ∫ x, f k x ∂μ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show (fun x ↦ ∑ k ∈ Finset.range (N + 1), f k x) =
      fun x ↦ (∑ k ∈ Finset.range N, f k x) + f N x from funext fun x ↦ Finset.sum_range_succ _ N]
    exact ⟨ih.1.add (hf N), by rw [integral_add ih.1 (hf N), ih.2, Finset.sum_range_succ]⟩

private lemma rademacherGrad2_aestronglyMeasurable {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F) (l k : ℕ) :
    AEStronglyMeasurable (rademacherGrad2 p l k F) (rademacherSeqLaw p) := by
  rw [show rademacherGrad2 p l k F = rademacherGrad p l (rademacherGrad p k F) from
    funext (rademacherGrad2_apply p l k F)]
  exact (memLp_rademacherGrad hp l
    (memLp_rademacherGrad hp k (sobolev_memLp hF))).aestronglyMeasurable

private lemma rademacher_memLp_grad2_four_of_B2 {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hB2 : rademacherSecondOrderB2ENN p F ≠ ⊤) (l k : ℕ) :
    MemLp (rademacherGrad2 p l k F) 4 (rademacherSeqLaw p) := by
  refine memLp_four_of_lintegral_pow_four_ne_top (rademacherGrad2_aestronglyMeasurable hp hF l k)
    (ne_top_of_mul_le_ne_top (a := (ENNReal.ofReal (p l * (1 - p l)))⁻¹) hB2
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) ?_)
  rw [rademacherSecondOrderB2ENN_def, show (fun x ↦ ENNReal.ofReal (rademacherGrad2 p l k F x ^ 4))
    = fun x ↦ ENNReal.ofReal (rademacherGrad2 p l k F x ^ 2 * rademacherGrad2 p l k F x ^ 2) from
      funext fun x ↦ by ring_nf]
  exact ennreal_le_tsum3 (fun j k' l' ↦ (ENNReal.ofReal (p l' * (1 - p l')))⁻¹ *
    ∫⁻ x, ENNReal.ofReal (rademacherGrad2 p l' j F x ^ 2 * rademacherGrad2 p l' k' F x ^ 2)
      ∂(rademacherSeqLaw p)) k k l

private lemma rademacher_memLp_grad_four_of_B1 {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hB1 : rademacherSecondOrderB1ENN p F ≠ ⊤) (k : ℕ) :
    MemLp (rademacherGrad p k F) 4 (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hDk2 := memLp_rademacherGrad hp k (sobolev_memLp hF)
  by_cases hex : ∃ l : ℕ,
      ∫⁻ x, ENNReal.ofReal (rademacherGrad2 p l k F x ^ 4) ∂(rademacherSeqLaw p) ≠ 0
  · obtain ⟨l, hl⟩ := hex
    refine memLp_four_of_lintegral_pow_four_ne_top hDk2.aestronglyMeasurable fun htop ↦ ?_
    have hle : (∫⁻ x, ENNReal.ofReal (rademacherGrad p k F x ^ 4) ∂(rademacherSeqLaw p)) ^
          (1 / 2 : ℝ) * (∫⁻ x, ENNReal.ofReal (rademacherGrad2 p l k F x ^ 4)
          ∂(rademacherSeqLaw p)) ^ (1 / 2 : ℝ) ≤ rademacherSecondOrderB1ENN p F := by
      rw [show (fun x ↦ ENNReal.ofReal (rademacherGrad p k F x ^ 4)) =
            fun x ↦ ENNReal.ofReal (rademacherGrad p k F x ^ 2 * rademacherGrad p k F x ^ 2) from
              funext fun x ↦ by ring_nf,
        show (fun x ↦ ENNReal.ofReal (rademacherGrad2 p l k F x ^ 4)) =
            fun x ↦ ENNReal.ofReal (rademacherGrad2 p l k F x ^ 2 * rademacherGrad2 p l k F x ^ 2)
              from funext fun x ↦ by ring_nf, rademacherSecondOrderB1ENN_def]
      exact ennreal_le_tsum3 (fun j k' l' ↦
        (∫⁻ x, ENNReal.ofReal (rademacherGrad p j F x ^ 2 * rademacherGrad p k' F x ^ 2)
          ∂(rademacherSeqLaw p)) ^ (1 / 2 : ℝ) *
        (∫⁻ x, ENNReal.ofReal (rademacherGrad2 p l' j F x ^ 2 * rademacherGrad2 p l' k' F x ^ 2)
          ∂(rademacherSeqLaw p)) ^ (1 / 2 : ℝ)) k k l
    have hl_rpow : (∫⁻ x, ENNReal.ofReal (rademacherGrad2 p l k F x ^ 4)
        ∂(rademacherSeqLaw p)) ^ (1 / 2 : ℝ) ≠ 0 := by
      intro h0; rw [ENNReal.rpow_eq_zero_iff] at h0
      rcases h0 with ⟨h0, _⟩ | ⟨_, hneg⟩ <;> [exact hl h0; norm_num at hneg]
    exact ne_top_of_le_ne_top hB1 hle
      (by rw [htop, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.top_mul hl_rpow])
  · push Not at hex
    have hint_zero (l : ℕ) :
        ∫ x, (rademacherGrad p l (rademacherGrad p k F) x) ^ 2 ∂(rademacherSeqLaw p) = 0 := by
      have hae : (fun x ↦ (rademacherGrad p l (rademacherGrad p k F) x) ^ 2) =ᵐ[
          rademacherSeqLaw p] fun _ ↦ 0 := by
        filter_upwards [(lintegral_eq_zero_iff' (((rademacherGrad2_aestronglyMeasurable hp hF l
          k).pow 4).aemeasurable).ennreal_ofReal).mp (hex l)] with x hx
        rw [← rademacherGrad2_apply, eq_zero_of_pow_eq_zero
          (le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (by positivity)), zero_pow two_ne_zero]
      rw [integral_congr_ae hae, integral_zero]
    have hvar0 : Var[rademacherGrad p k F; rademacherSeqLaw p] = 0 := by
      have hle := variance_le_tsum_integral_rademacherGrad_sq hp
        ((inRademacherSobolev_iff p _).mpr ⟨hDk2, by simp_rw [hint_zero]; exact summable_zero⟩)
      simp_rw [hint_zero, tsum_zero] at hle; exact le_antisymm hle (variance_nonneg _ _)
    let c : ℝ := ∫ x, rademacherGrad p k F x ∂(rademacherSeqLaw p)
    have hsq_eq : ∫ x, (c - rademacherGrad p k F x) ^ 2 ∂(rademacherSeqLaw p) = 0 := by
      rw [integral_sub_const_sq hDk2 c, hvar0, sub_self, zero_pow two_ne_zero, add_zero]
    refine (memLp_const c).ae_eq (Filter.EventuallyEq.symm ?_)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      ((memLp_const c).sub hDk2).integrable_sq).mp hsq_eq] with x hx
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hx)).symm

private lemma rademacher_trunc_steinWeight_sq_bound {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (hB1 : rademacherSecondOrderB1ENN p F ≠ ⊤) (hB2 : rademacherSecondOrderB2ENN p F ≠ ⊤)
    (N : ℕ) :
    let W : (ℕ → ℝ) → ℝ := fun x ↦ ∑ k ∈ Finset.range N,
      rademacherGrad p k F x * (-rademacherGrad p k (rademacherPseudoInvOU p F) x)
    MemLp W 2 (rademacherSeqLaw p) ∧
      ∫ x, (1 - W x) ^ 2 ∂(rademacherSeqLaw p) ≤
        (15 / 4 : ℝ) * rademacherSecondOrderB1 p F + (3 / 4 : ℝ) * rademacherSecondOrderB2 p F +
          (1 - ∫ x, W x ∂(rademacherSeqLaw p)) ^ 2 := by
  dsimp only
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hD1 := rademacher_memLp_grad_four_of_B1 hp hF hB1
  have hD2 := rademacher_memLp_grad2_four_of_B2 hp hF hB2
  let W : (ℕ → ℝ) → ℝ := fun x ↦ ∑ k ∈ Finset.range N,
    rademacherGrad p k F x * (-rademacherGrad p k (rademacherPseudoInvOU p F) x)
  have hW_mem : MemLp W 2 (rademacherSeqLaw p) := memLp_finset_sum_fun (Finset.range N) fun k _ ↦
    memLp_mul_two_of_memLp_four (hD1 k)
      (memLp_neg_rademacherGrad_pseudoInvOU_four hp (sobolev_memLp hF) hmean k (hD1 k))
  have hB1_nn := rademacherSecondOrderB1_nonneg p F
  have hB2_nn := rademacherSecondOrderB2_nonneg p F
  let M : ℝ := (15 / 4 : ℝ) * rademacherSecondOrderB1 p F +
    (3 / 4 : ℝ) * rademacherSecondOrderB2 p F
  let t1 : ℕ → ℕ → ℕ → ℝ≥0∞ := fun j k l ↦
    (∫⁻ x, ENNReal.ofReal (rademacherGrad p j F x ^ 2 * rademacherGrad p k F x ^ 2)
      ∂(rademacherSeqLaw p)) ^ (1 / 2 : ℝ) *
    (∫⁻ x, ENNReal.ofReal (rademacherGrad2 p l j F x ^ 2 * rademacherGrad2 p l k F x ^ 2)
      ∂(rademacherSeqLaw p)) ^ (1 / 2 : ℝ)
  let t2 : ℕ → ℕ → ℕ → ℝ≥0∞ := fun j k l ↦ (ENNReal.ofReal (p l * (1 - p l)))⁻¹ *
    ∫⁻ x, ENNReal.ofReal (rademacherGrad2 p l j F x ^ 2 * rademacherGrad2 p l k F x ^ 2)
      ∂(rademacherSeqLaw p)
  have hgrad_le (l : ℕ) : ENNReal.ofReal (∫ x, (rademacherGrad p l W x) ^ 2 ∂(rademacherSeqLaw p)) ≤
      ENNReal.ofReal (15 / 4 : ℝ) * (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, t1 j k l) +
      ENNReal.ofReal (3 / 4 : ℝ) * (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, t2 j k l) := by
    have hpos : 0 < p l * (1 - p l) := mul_pos (hp l).1 (sub_pos.mpr (hp l).2)
    have hnn_sq : ∀ {f g : (ℕ → ℝ) → ℝ} (x), 0 ≤ f x ^ 2 * g x ^ 2 := fun _ ↦ by positivity
    refine (ENNReal.ofReal_le_ofReal (integral_rademacherGrad_sum_steinWeight_sq_le hp
      (sobolev_memLp hF) hmean l (Finset.range N) (fun k _ ↦ hD1 k) (fun k _ ↦ hD2 l k))).trans_eq
      ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), mul_assoc,
      ENNReal.ofReal_inv_of_pos hpos,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg hnn_sq)]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ofReal_sqrt_integral_eq (integrable_sq_mul_sq_of_memLp_four (hD1 j) (hD1 k)) hnn_sq,
          ofReal_sqrt_integral_eq (integrable_sq_mul_sq_of_memLp_four (hD2 l j) (hD2 l k)) hnn_sq]
    · congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ integral_nonneg hnn_sq), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [ofReal_integral_eq_lintegral_ofReal (integrable_sq_mul_sq_of_memLp_four (hD2 l j)
          (hD2 l k)) (Filter.Eventually.of_forall hnn_sq)]
  have htsum_enn : (∑' l : ℕ, ENNReal.ofReal (∫ x, (rademacherGrad p l W x) ^ 2
      ∂(rademacherSeqLaw p))) ≤ ENNReal.ofReal M := by
    calc _ ≤ ∑' l : ℕ, (ENNReal.ofReal (15 / 4 : ℝ) * (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
              t1 j k l) + ENNReal.ofReal (3 / 4 : ℝ) * (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
              t2 j k l)) := tsum_le_tsum hgrad_le
      _ = ENNReal.ofReal (15 / 4 : ℝ) * (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑' l, t1 j k l)
            + ENNReal.ofReal (3 / 4 : ℝ) * (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑' l,
              t2 j k l) := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
            ennreal_tsum_finset_sum, ennreal_tsum_finset_sum]
          congr 2 <;> exact Finset.sum_congr rfl fun _ _ ↦ ennreal_tsum_finset_sum _ _
      _ ≤ ENNReal.ofReal (15 / 4 : ℝ) * rademacherSecondOrderB1ENN p F +
            ENNReal.ofReal (3 / 4 : ℝ) * rademacherSecondOrderB2ENN p F := by
          gcongr
          · rw [rademacherSecondOrderB1ENN_def]
            exact (Finset.sum_le_sum fun _ _ ↦ sum_le_tsum _).trans (sum_le_tsum _)
          · rw [rademacherSecondOrderB2ENN_def]
            exact (Finset.sum_le_sum fun _ _ ↦ sum_le_tsum _).trans (sum_le_tsum _)
      _ = ENNReal.ofReal M := by
          rw [← ofReal_rademacherSecondOrderB1 hB1, ← ofReal_rademacherSecondOrderB2 hB2,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hsum_W : Summable (fun l : ℕ ↦ ∫ x, (rademacherGrad p l W x) ^ 2 ∂(rademacherSeqLaw p)) := by
    simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] using
      ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_enn)
  have hvar_W : Var[W; rademacherSeqLaw p] ≤ M :=
    (variance_le_tsum_integral_rademacherGrad_sq hp
      ((inRademacherSobolev_iff p W).mpr ⟨hW_mem, hsum_W⟩)).trans <|
        (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ M)).mp <| by
          rwa [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum_W]
  have hsq_eq := integral_sub_const_sq hW_mem 1
  exact ⟨hW_mem, by dsimp only [W, M] at hvar_W hsq_eq ⊢; linarith⟩

private lemma rademacher_tendsto_integral_trunc_steinWeight {p : ℕ → ℝ}
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) (hvar : Var[F; rademacherSeqLaw p] = 1) :
    Tendsto (fun N : ℕ ↦ ∫ x, (∑ k ∈ Finset.range N,
      rademacherGrad p k F x * (-rademacherGrad p k (rademacherPseudoInvOU p F) x))
        ∂(rademacherSeqLaw p)) atTop (𝓝 1) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hF_m := sobolev_memLp hF
  have hL_sob := inRademacherSobolev_rademacherPseudoInvOU hp hF_m
  have hL_m := sobolev_memLp hL_sob
  have hterm_int (k : ℕ) := (memLp_rademacherGrad hp k hF_m).integrable_mul
    ((memLp_rademacherGrad hp k hL_m).neg)
  have hsum : Summable (fun k : ℕ ↦ ∫ x, rademacherGrad p k F x *
      (-rademacherGrad p k (rademacherPseudoInvOU p F) x) ∂(rademacherSeqLaw p)) := by
    refine Summable.of_norm_bounded ((((inRademacherSobolev_iff p F).mp hF).2.add
      ((inRademacherSobolev_iff p _).mp hL_sob).2).mul_left (1 / 2 : ℝ)) fun k ↦ ?_
    have hi1 := (memLp_rademacherGrad hp k hF_m).integrable_sq
    have hi2 := (memLp_rademacherGrad hp k hL_m).integrable_sq
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_add hi1 hi2, ← integral_const_mul]
    refine integral_mono (hterm_int k).norm ((hi1.add hi2).const_mul _) fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    nlinarith [sq_nonneg (|rademacherGrad p k F x| -
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|),
      sq_abs (rademacherGrad p k F x),
      sq_abs (rademacherGrad p k (rademacherPseudoInvOU p F) x)]
  have htsum_eq : (∑' k : ℕ, ∫ x, rademacherGrad p k F x *
      (-rademacherGrad p k (rademacherPseudoInvOU p F) x) ∂(rademacherSeqLaw p)) = 1 := by
    rw [← integral_mul_eq_tsum_rademacherPseudoInvOU hp hF_m hmean hF,
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (sq (F x)).symm)]
    have hv := variance_eq_sub hF_m
    rw [hvar, hmean, zero_pow two_ne_zero, sub_zero] at hv
    simpa only [Pi.pow_apply] using hv.symm
  rw [show (fun N : ℕ ↦ ∫ x, (∑ k ∈ Finset.range N, rademacherGrad p k F x *
        (-rademacherGrad p k (rademacherPseudoInvOU p F) x)) ∂(rademacherSeqLaw p)) =
      fun N : ℕ ↦ ∑ k ∈ Finset.range N, ∫ x, rademacherGrad p k F x *
        (-rademacherGrad p k (rademacherPseudoInvOU p F) x) ∂(rademacherSeqLaw p) from
    funext fun N ↦ (integral_range_sum_fun _ hterm_int N).2, ← htsum_eq]
  exact hsum.hasSum.tendsto_sum_nat

private lemma rademacher_memLp_grad_four_of_B3 {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hB3 : rademacherSecondOrderB3ENN p F ≠ ⊤) (k : ℕ) :
    MemLp (rademacherGrad p k F) 4 (rademacherSeqLaw p) :=
  memLp_four_of_lintegral_pow_four_ne_top
    (memLp_rademacherGrad hp k (sobolev_memLp hF)).aestronglyMeasurable
    (ne_top_of_mul_le_ne_top (a := (ENNReal.ofReal (p k * (1 - p k)))⁻¹) hB3
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (by
        rw [rademacherSecondOrderB3ENN_def]
        exact ennreal_le_tsum (fun j ↦ (ENNReal.ofReal (p j * (1 - p j)))⁻¹ *
          ∫⁻ x, ENNReal.ofReal (rademacherGrad p j F x ^ 4) ∂(rademacherSeqLaw p)) k))

private lemma rademacher_memLp_grad2_four_of_B5 {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hB5 : rademacherSecondOrderB5ENN p F ≠ ⊤) (l k : ℕ) :
    MemLp (rademacherGrad2 p l k F) 4 (rademacherSeqLaw p) :=
  memLp_four_of_lintegral_pow_four_ne_top (rademacherGrad2_aestronglyMeasurable hp hF l k)
    (ne_top_of_mul_le_ne_top (a := (ENNReal.ofReal (p k * (1 - p k) * (p l * (1 - p l))))⁻¹) hB5
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (by
        rw [rademacherSecondOrderB5ENN_def]
        exact ennreal_le_tsum2 (fun k' l' ↦
          (ENNReal.ofReal (p k' * (1 - p k') * (p l' * (1 - p l'))))⁻¹ *
            ∫⁻ x, ENNReal.ofReal (rademacherGrad2 p l' k' F x ^ 4) ∂(rademacherSeqLaw p)) k l))

private lemma rademacher_div_field_sq_le {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) (k : ℕ)
    (hD1 : MemLp (rademacherGrad p k F) 4 (rademacherSeqLaw p)) :
    ∫ x, ((Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|) ^ 2 ∂(rademacherSeqLaw p) ≤
      (p k * (1 - p k))⁻¹ * ∫ x, rademacherGrad p k F x ^ 4 ∂(rademacherSeqLaw p) := by
  have hpos : 0 < p k * (1 - p k) := mul_pos (hp k).1 (sub_pos.mpr (hp k).2)
  let B : (ℕ → ℝ) → ℝ := fun x ↦ -rademacherGrad p k (rademacherPseudoInvOU p F) x
  have hB4 := memLp_neg_rademacherGrad_pseudoInvOU_four hp (sobolev_memLp hF) hmean k hD1
  have heq : (fun x ↦ ((Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|) ^ 2) =
      fun x ↦ (p k * (1 - p k))⁻¹ * (rademacherGrad p k F x ^ 2 * B x ^ 2) := funext fun x ↦ by
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hpos.le, sq_abs]; simp only [B, neg_sq]; ring
  rw [heq, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpos.le)
  have hres := integral_neg_rademacherGrad_pseudoInvOU_pow_four_le hp (sobolev_memLp hF) hmean k hD1
  exact (integral_sq_mul_sq_le_sqrt_mul_sqrt hD1 hB4).trans <|
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hres) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (integral_nonneg fun _ ↦ by positivity))

private lemma rademacher_grad_div_field_sq_le {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) (k l : ℕ)
    (hD1 : MemLp (rademacherGrad p k F) 4 (rademacherSeqLaw p))
    (hD2 : MemLp (rademacherGrad2 p l k F) 4 (rademacherSeqLaw p)) :
    ∫ x, (rademacherGrad p l (fun y ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ *
        rademacherGrad p k F y * |rademacherGrad p k (rademacherPseudoInvOU p F) y|) x) ^ 2
        ∂(rademacherSeqLaw p) ≤
      (15 / 4 : ℝ) * (p k * (1 - p k))⁻¹ *
          Real.sqrt (∫ x, rademacherGrad p k F x ^ 4 ∂(rademacherSeqLaw p)) *
          Real.sqrt (∫ x, rademacherGrad2 p l k F x ^ 4 ∂(rademacherSeqLaw p)) +
        (3 / 4 : ℝ) * (p k * (1 - p k) * (p l * (1 - p l)))⁻¹ *
          ∫ x, rademacherGrad2 p l k F x ^ 4 ∂(rademacherSeqLaw p) := by
  let μ := rademacherSeqLaw p
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hpk : 0 < p k * (1 - p k) := mul_pos (hp k).1 (sub_pos.mpr (hp k).2)
  have hpl : 0 < p l * (1 - p l) := mul_pos (hp l).1 (sub_pos.mpr (hp l).2)
  let ck : ℝ := (Real.sqrt (p k * (1 - p k)))⁻¹
  let cl : ℝ := (Real.sqrt (p l * (1 - p l)))⁻¹
  let A := rademacherGrad p k F
  let B : (ℕ → ℝ) → ℝ := fun x ↦ -rademacherGrad p k (rademacherPseudoInvOU p F) x
  let absB : (ℕ → ℝ) → ℝ := fun x ↦ |B x|
  let D2A := rademacherGrad2 p l k F
  let DB := rademacherGrad p l B
  have hB4 := memLp_neg_rademacherGrad_pseudoInvOU_four hp (sobolev_memLp hF) hmean k hD1
  have hDB4 := memLp_rademacherGrad2_neg_pseudoInvOU_four hp (sobolev_memLp hF) hmean l k hD2
  have hrew : (fun x ↦ (rademacherGrad p l (fun y ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ *
        rademacherGrad p k F y * |rademacherGrad p k (rademacherPseudoInvOU p F) y|) x) ^ 2) =
      fun x ↦ (p k * (1 - p k))⁻¹ * (rademacherGrad p l (fun y ↦ A y * absB y) x) ^ 2 := by
    ext x
    rw [show (fun y ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F y *
          |rademacherGrad p k (rademacherPseudoInvOU p F) y|) = fun y ↦ ck * (A y * absB y) from
        funext fun y ↦ by simp only [ck, A, absB, B, abs_neg]; ring,
      rademacherGrad_const_mul, mul_pow]
    dsimp only [ck]; rw [inv_pow, Real.sq_sqrt hpk.le]
  rw [hrew, integral_const_mul]
  have hLHS_int : Integrable (fun x ↦ (rademacherGrad p l (fun y ↦ A y * absB y) x) ^ 2) μ :=
    (memLp_rademacherGrad hp l (memLp_mul_two_of_memLp_four hD1 hB4.abs)).integrable_sq
  have hi1 : Integrable (fun x ↦ 3 * (A x ^ 2 * DB x ^ 2)) μ :=
    (integrable_sq_mul_sq_of_memLp_four hD1 hDB4).const_mul 3
  have hi2 : Integrable (fun x ↦ 3 * (B x ^ 2 * D2A x ^ 2)) μ :=
    (integrable_sq_mul_sq_of_memLp_four hB4 hD2).const_mul 3
  have hi12 : Integrable (fun x ↦ 3 * (A x ^ 2 * DB x ^ 2) + 3 * (B x ^ 2 * D2A x ^ 2)) μ :=
    hi1.add hi2
  have hi3 : Integrable (fun x ↦ 3 * (p l * (1 - p l))⁻¹ * (D2A x ^ 2 * DB x ^ 2)) μ :=
    (integrable_sq_mul_sq_of_memLp_four hD2 hDB4).const_mul _
  have hi123 : Integrable (fun x ↦ (3 * (A x ^ 2 * DB x ^ 2) + 3 * (B x ^ 2 * D2A x ^ 2)) +
      3 * (p l * (1 - p l))⁻¹ * (D2A x ^ 2 * DB x ^ 2)) μ := hi12.add hi3
  have hstep1 : ∫ x, (rademacherGrad p l (fun y ↦ A y * absB y) x) ^ 2 ∂μ ≤
      3 * ∫ x, A x ^ 2 * DB x ^ 2 ∂μ + 3 * ∫ x, B x ^ 2 * D2A x ^ 2 ∂μ +
        3 * (p l * (1 - p l))⁻¹ * ∫ x, D2A x ^ 2 * DB x ^ 2 ∂μ := by
    refine (integral_mono_ae hLHS_int hi123 ?_).trans_eq ?_
    · filter_upwards [ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc l] with x hx
      rw [rademacherGrad_mul_of_eq_one_or_neg_one (hp l) A absB hx,
        (rademacherGrad2_apply p l k F x).symm]
      have hxsq : x l ^ 2 = 1 := by rcases hx with h | h <;> simp [h]
      have habs_sq : (rademacherGrad p l absB x) ^ 2 ≤ DB x ^ 2 := by
        simpa only [← sq, sq_abs] using
          mul_self_le_mul_self (abs_nonneg _) (abs_rademacherGrad_abs_le p l B x)
      set a1 := A x * rademacherGrad p l absB x; set a2 := absB x * D2A x
      set a3 := x l * cl * D2A x * rademacherGrad p l absB x
      have h3 : (a1 + a2 - a3) ^ 2 ≤ 3 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := by
        nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a2 + a3), sq_nonneg (a1 + a3)]
      have ht1 : a1 ^ 2 ≤ A x ^ 2 * DB x ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left habs_sq (sq_nonneg _)
      have ht2 : a2 ^ 2 = B x ^ 2 * D2A x ^ 2 := by
        rw [mul_pow]; dsimp only [absB]; rw [sq_abs]
      have ht3 : a3 ^ 2 ≤ (p l * (1 - p l))⁻¹ * (D2A x ^ 2 * DB x ^ 2) := by
        rw [show a3 ^ 2 = (p l * (1 - p l))⁻¹ * (D2A x ^ 2 * (rademacherGrad p l absB x) ^ 2) by
          dsimp only [a3, cl]; rw [mul_pow, mul_pow, mul_pow, hxsq, one_mul, inv_pow,
            Real.sq_sqrt hpl.le]; ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs_sq (sq_nonneg _))
          (inv_nonneg.mpr hpl.le)
      linarith
    · rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
        integral_const_mul]
  have hres1 := integral_neg_rademacherGrad_pseudoInvOU_pow_four_le hp (sobolev_memLp hF) hmean k
    hD1
  have hres2 := integral_rademacherGrad2_neg_pseudoInvOU_pow_four_le hp (sobolev_memLp hF) hmean l
    k hD2
  have hsqrt16 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb1 : ∫ x, A x ^ 2 * DB x ^ 2 ∂μ ≤
      (1 / 4 : ℝ) * Real.sqrt (∫ x, A x ^ 4 ∂μ) * Real.sqrt (∫ x, D2A x ^ 4 ∂μ) :=
    (integral_sq_mul_sq_le_sqrt_mul_sqrt hD1 hDB4).trans <|
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hres2) (Real.sqrt_nonneg _)).trans_eq
        (by rw [Real.sqrt_mul (by norm_num), hsqrt16]; ring)
  have hb2 : ∫ x, B x ^ 2 * D2A x ^ 2 ∂μ ≤
      Real.sqrt (∫ x, A x ^ 4 ∂μ) * Real.sqrt (∫ x, D2A x ^ 4 ∂μ) :=
    (integral_sq_mul_sq_le_sqrt_mul_sqrt hB4 hD2).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hres1) (Real.sqrt_nonneg _))
  have hb3 : ∫ x, D2A x ^ 2 * DB x ^ 2 ∂μ ≤ (1 / 4 : ℝ) * ∫ x, D2A x ^ 4 ∂μ :=
    (integral_sq_mul_sq_le_sqrt_mul_sqrt hD2 hDB4).trans <|
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hres2) (Real.sqrt_nonneg _)).trans_eq
        (by rw [Real.sqrt_mul (by norm_num), hsqrt16, ← mul_assoc, mul_comm _ (1 / 4 : ℝ),
          mul_assoc, Real.mul_self_sqrt (integral_nonneg fun _ ↦ by positivity)])
  have hinner : ∫ x, (rademacherGrad p l (fun y ↦ A y * absB y) x) ^ 2 ∂μ ≤
      (15 / 4 : ℝ) * Real.sqrt (∫ x, A x ^ 4 ∂μ) * Real.sqrt (∫ x, D2A x ^ 4 ∂μ) +
        (3 / 4 : ℝ) * (p l * (1 - p l))⁻¹ * ∫ x, D2A x ^ 4 ∂μ := by
    have h3 := mul_le_mul_of_nonneg_left hb3 (by positivity : 0 ≤ 3 * (p l * (1 - p l))⁻¹)
    linarith
  refine (mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hpk.le)).trans_eq ?_
  have hinv : (p k * (1 - p k) * (p l * (1 - p l)))⁻¹ =
      (p k * (1 - p k))⁻¹ * (p l * (1 - p l))⁻¹ := mul_inv _ _
  rw [hinv]; dsimp only [μ, A, D2A]; ring

end SecondOrderProofHelpers

/-- **Discrete Rademacher Second-Order Poincaré Inequality (Stein-Weight `L²` Bound)**:
for every centered, unit-variance `F ∈ 𝔻^{1,2}(rademacherSeqLaw p)` under `∀ k, p k ∈ (0, 1)`,
`‖1 - W_p(F)‖_{L²} ≤ (√15 / 2) √B₁ + (√3 / 2) √B₂` in `ℝ≥0∞`.
Reference: Eichelsbacher, Rednoß, Thäle, and Zheng (2023), *Ann. Inst. H. Poincaré Probab. Stat.*
59(1), 271–302, Theorem 4.1. -/
theorem rademacher_eLpNorm_one_sub_steinWeight_le_secondOrderPoincare
    {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1) {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (hvar : Var[F; rademacherSeqLaw p] = 1) :
    eLpNorm (fun x ↦ 1 - rademacherSteinWeight p F x) 2 (rademacherSeqLaw p) ≤
      ENNReal.ofReal (Real.sqrt 15 / 2) * (rademacherSecondOrderB1ENN p F) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (Real.sqrt 3 / 2) * (rademacherSecondOrderB2ENN p F) ^ (1 / 2 : ℝ) := by
  by_cases hB1 : rademacherSecondOrderB1ENN p F = ⊤
  · rw [hB1, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', top_add]; exact le_top
  by_cases hB2 : rademacherSecondOrderB2ENN p F = ⊤
  · rw [hB2, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', add_top]; exact le_top
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  let μ := rademacherSeqLaw p
  let W : ℕ → (ℕ → ℝ) → ℝ := fun N x ↦ ∑ k ∈ Finset.range N,
    rademacherGrad p k F x * (-rademacherGrad p k (rademacherPseudoInvOU p F) x)
  have hB1_nn := rademacherSecondOrderB1_nonneg p F
  have hB2_nn := rademacherSecondOrderB2_nonneg p F
  let M : ℝ := (15 / 4 : ℝ) * rademacherSecondOrderB1 p F +
    (3 / 4 : ℝ) * rademacherSecondOrderB2 p F
  have hW_mem (N : ℕ) : MemLp (W N) 2 μ :=
    (rademacher_trunc_steinWeight_sq_bound hp hF hmean hB1 hB2 N).1
  have hW_sq (N : ℕ) : ∫ x, (1 - W N x) ^ 2 ∂μ ≤ M + (1 - ∫ x, W N x ∂μ) ^ 2 :=
    (rademacher_trunc_steinWeight_sq_bound hp hF hmean hB1 hB2 N).2
  have hae_lim : ∀ᵐ x ∂μ, ENNReal.ofReal ((1 - rademacherSteinWeight p F x) ^ 2) =
      Filter.liminf (fun N ↦ ENNReal.ofReal ((1 - W N x) ^ 2)) atTop := by
    filter_upwards [ae_summable_abs_rademacherSteinWeight hp hF] with x hx
    have ht1 : Tendsto (fun N ↦ W N x) atTop (𝓝 (rademacherSteinWeight p F x)) := by
      rw [rademacherSteinWeight_apply]; exact (Summable.of_abs hx).hasSum.tendsto_sum_nat
    exact ((ENNReal.continuous_ofReal.tendsto _).comp
      (((continuous_pow 2).tendsto _).comp (tendsto_const_nhds.sub ht1))).liminf_eq.symm
  have hlim_rhs : Tendsto (fun N ↦ ENNReal.ofReal (M + (1 - ∫ x, W N x ∂μ) ^ 2)) atTop
      (𝓝 (ENNReal.ofReal M)) := by
    have h2 : Tendsto (fun N ↦ M + (1 - ∫ x, W N x ∂μ) ^ 2) atTop (𝓝 (M + (1 - 1) ^ 2)) :=
      tendsto_const_nhds.add (((continuous_pow 2).tendsto _).comp (tendsto_const_nhds.sub
        (rademacher_tendsto_integral_trunc_steinWeight hp hF hmean hvar)))
    simpa only [Function.comp_def, sub_self, zero_pow two_ne_zero, add_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp h2
  have hlint_le : ∫⁻ x, ENNReal.ofReal ((1 - rademacherSteinWeight p F x) ^ 2) ∂μ ≤
      ENNReal.ofReal M := by
    calc _ = ∫⁻ x, Filter.liminf (fun N ↦ ENNReal.ofReal ((1 - W N x) ^ 2)) atTop ∂μ :=
          lintegral_congr_ae hae_lim
      _ ≤ Filter.liminf (fun N ↦ ∫⁻ x, ENNReal.ofReal ((1 - W N x) ^ 2) ∂μ) atTop :=
          MeasureTheory.lintegral_liminf_le' fun N ↦
            (((aestronglyMeasurable_const.sub (hW_mem N).aestronglyMeasurable).pow
              2).aemeasurable).ennreal_ofReal
      _ ≤ Filter.liminf (fun N ↦ ENNReal.ofReal (M + (1 - ∫ x, W N x ∂μ) ^ 2)) atTop := by
          refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun N ↦ ?_)
          have hmem1 : MemLp (fun x ↦ 1 - W N x) 2 μ := (memLp_const 1).sub (hW_mem N)
          rw [← ofReal_integral_eq_lintegral_ofReal hmem1.integrable_sq
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hW_sq N)
      _ = ENNReal.ofReal M := hlim_rhs.liminf_eq
  have hmeas : AEStronglyMeasurable (fun x ↦ 1 - rademacherSteinWeight p F x) μ :=
    aestronglyMeasurable_const.sub (aestronglyMeasurable_rademacherSteinWeight hp hF)
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hpt (x : ℕ → ℝ) : ‖1 - rademacherSteinWeight p F x‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal ((1 - rademacherSteinWeight p F x) ^ 2) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  simp_rw [h2, hpt]
  calc _ ≤ (ENNReal.ofReal M) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hlint_le (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt M) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
    _ ≤ ENNReal.ofReal ((Real.sqrt 15 / 2) * Real.sqrt (rademacherSecondOrderB1 p F) +
          (Real.sqrt 3 / 2) * Real.sqrt (rademacherSecondOrderB2 p F)) := by
        refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
        have h15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hb1 := Real.sq_sqrt hB1_nn; have hb2 := Real.sq_sqrt hB2_nn
        have hc : 0 ≤ (Real.sqrt 15 / 2) * Real.sqrt (rademacherSecondOrderB1 p F) *
            ((Real.sqrt 3 / 2) * Real.sqrt (rademacherSecondOrderB2 p F)) := by positivity
        dsimp only [M]; nlinarith
    _ = ENNReal.ofReal (Real.sqrt 15 / 2) * (rademacherSecondOrderB1ENN p F) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (Real.sqrt 3 / 2) * (rademacherSecondOrderB2ENN p F) ^ (1 / 2 : ℝ) := by
        rw [ennreal_rpow_half_of_ne_top hB1, ennreal_rpow_half_of_ne_top hB2,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]; rfl

/-- **Discrete Rademacher Second-Order Poincaré Inequality (Divergence `L²` Bound)**:
for every centered, unit-variance `F ∈ 𝔻^{1,2}(rademacherSeqLaw p)` under `∀ k, p k ∈ (0, 1)`,
any adjoint divergence `K` of `k x ↦ (√(p_k (1 - p_k)))⁻¹ D_k F(x) |D_k L⁻¹ F(x)|` satisfies
`‖K‖_{L²} ≤ 2 √B₃ + 2 √6 √B₄ + 2 √3 √B₅` in `ℝ≥0∞`.
Reference: Eichelsbacher, Rednoß, Thäle, and Zheng (2023), *Ann. Inst. H. Poincaré Probab. Stat.*
59(1), 271–302, Theorem 4.1. -/
theorem rademacher_eLpNorm_div_le_secondOrderPoincare
    {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1) {F K : (ℕ → ℝ) → ℝ}
    (hF : InRademacherSobolev p F) (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (_hvar : Var[F; rademacherSeqLaw p] = 1)
    (hdiv : HasRademacherDiv p
      (fun k x ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|) K) :
    eLpNorm K 2 (rademacherSeqLaw p) ≤
      2 * (rademacherSecondOrderB3ENN p F) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (2 * Real.sqrt 6) * (rademacherSecondOrderB4ENN p F) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (2 * Real.sqrt 3) * (rademacherSecondOrderB5ENN p F) ^ (1 / 2 : ℝ) := by
  by_cases hB3 : rademacherSecondOrderB3ENN p F = ⊤
  · rw [hB3, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (by norm_num),
      top_add, top_add]; exact le_top
  by_cases hB4 : rademacherSecondOrderB4ENN p F = ⊤
  · rw [hB4, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', add_top, top_add]; exact le_top
  by_cases hB5 : rademacherSecondOrderB5ENN p F = ⊤
  · rw [hB5, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', add_top]; exact le_top
  let μ := rademacherSeqLaw p
  have hD1 := rademacher_memLp_grad_four_of_B3 hp hF hB3
  have hD2 := rademacher_memLp_grad2_four_of_B5 hp hF hB5
  let u : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ *
    rademacherGrad p k F x * |rademacherGrad p k (rademacherPseudoInvOU p F) x|
  let C : ℝ := 2 * Real.sqrt (rademacherSecondOrderB3 p F) +
    2 * Real.sqrt 6 * Real.sqrt (rademacherSecondOrderB4 p F) +
    2 * Real.sqrt 3 * Real.sqrt (rademacherSecondOrderB5 p F)
  have hbound (N : ℕ) : (∑ k ∈ Finset.range N, ∫ x, u k x ^ 2 ∂μ) +
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, ∫ x, rademacherGrad p l (u k) x ^ 2 ∂μ ≤
        C ^ 2 := by
    have hpk (k : ℕ) : 0 < p k * (1 - p k) := mul_pos (hp k).1 (sub_pos.mpr (hp k).2)
    have hpow4 : ∀ {f : (ℕ → ℝ) → ℝ}, MemLp f 4 μ →
        ENNReal.ofReal (∫ x, f x ^ 4 ∂μ) = ∫⁻ x, ENNReal.ofReal (f x ^ 4) ∂μ := fun hf ↦
      ofReal_integral_eq_lintegral_ofReal (integrable_pow_four_of_memLp_four hf)
        (Filter.Eventually.of_forall fun _ ↦ by positivity)
    have hsqrt4 : ∀ {f : (ℕ → ℝ) → ℝ}, MemLp f 4 μ →
        ENNReal.ofReal (Real.sqrt (∫ x, f x ^ 4 ∂μ)) =
          (∫⁻ x, ENNReal.ofReal (f x ^ 4) ∂μ) ^ (1 / 2 : ℝ) := fun hf ↦
      ofReal_sqrt_integral_eq (integrable_pow_four_of_memLp_four hf) (fun _ ↦ by positivity)
    let g4 (k : ℕ) : ℝ := ∫ x, rademacherGrad p k F x ^ 4 ∂μ
    let g24 (k l : ℕ) : ℝ := ∫ x, rademacherGrad2 p l k F x ^ 4 ∂μ
    have hS3 : ∑ k ∈ Finset.range N, ∫ x, u k x ^ 2 ∂μ ≤ rademacherSecondOrderB3 p F :=
      (Finset.sum_le_sum fun k _ ↦ rademacher_div_field_sq_le hp hF hmean k (hD1 k)).trans <|
        real_sum_le_toReal_tsum hB3
          (fun k ↦ mul_nonneg (inv_nonneg.mpr (hpk k).le) (integral_nonneg fun _ ↦ by positivity))
          (fun k ↦ by rw [ENNReal.ofReal_mul (inv_nonneg.mpr (hpk k).le),
            ENNReal.ofReal_inv_of_pos (hpk k), hpow4 (hD1 k)])
          (rademacherSecondOrderB3ENN_def p F) N
    have hS4 : ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
        (p k * (1 - p k))⁻¹ * Real.sqrt (g4 k) * Real.sqrt (g24 k l) ≤
          rademacherSecondOrderB4 p F :=
      real_sum2_le_toReal_tsum2 hB4 (fun k _ ↦ by have := hpk k; positivity)
        (fun k l ↦ by
          have hpk' := hpk k
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (inv_nonneg.mpr hpk'.le),
            ENNReal.ofReal_inv_of_pos hpk', hsqrt4 (hD1 k), hsqrt4 (hD2 l k)])
        (rademacherSecondOrderB4ENN_def p F) N
    have hS5 : ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
        (p k * (1 - p k) * (p l * (1 - p l)))⁻¹ * g24 k l ≤ rademacherSecondOrderB5 p F :=
      real_sum2_le_toReal_tsum2 hB5
        (fun k l ↦ mul_nonneg (inv_nonneg.mpr (mul_pos (hpk k) (hpk l)).le)
          (integral_nonneg fun _ ↦ by positivity))
        (fun k l ↦ by rw [ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos (hpk k) (hpk l)).le),
          ENNReal.ofReal_inv_of_pos (mul_pos (hpk k) (hpk l)), hpow4 (hD2 l k)])
        (rademacherSecondOrderB5ENN_def p F) N
    have hgrad_sum : ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
        ∫ x, rademacherGrad p l (u k) x ^ 2 ∂μ ≤
        (15 / 4 : ℝ) * rademacherSecondOrderB4 p F + (3 / 4 : ℝ) * rademacherSecondOrderB5 p F := by
      have hle := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦
        Finset.sum_le_sum fun l (_ : l ∈ Finset.range N) ↦
          rademacher_grad_div_field_sq_le hp hF hmean k l (hD1 k) (hD2 l k)
      have hrew : (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
          ((15 / 4 : ℝ) * (p k * (1 - p k))⁻¹ * Real.sqrt (g4 k) * Real.sqrt (g24 k l) +
            (3 / 4 : ℝ) * (p k * (1 - p k) * (p l * (1 - p l)))⁻¹ * g24 k l)) =
          (15 / 4 : ℝ) * (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
            (p k * (1 - p k))⁻¹ * Real.sqrt (g4 k) * Real.sqrt (g24 k l)) +
          (3 / 4 : ℝ) * (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
            (p k * (1 - p k) * (p l * (1 - p l)))⁻¹ * g24 k l) := by
        simp_rw [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hrew] at hle; linarith
    have hC_sq : rademacherSecondOrderB3 p F + (15 / 4 : ℝ) * rademacherSecondOrderB4 p F +
        (3 / 4 : ℝ) * rademacherSecondOrderB5 p F ≤ C ^ 2 := by
      have hB3_nn := rademacherSecondOrderB3_nonneg p F
      have hB4_nn := rademacherSecondOrderB4_nonneg p F
      have hB5_nn := rademacherSecondOrderB5_nonneg p F
      have ha : rademacherSecondOrderB3 p F ≤
          (2 * Real.sqrt (rademacherSecondOrderB3 p F)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hB3_nn]; linarith
      have hb : (15 / 4 : ℝ) * rademacherSecondOrderB4 p F ≤
          (2 * Real.sqrt 6 * Real.sqrt (rademacherSecondOrderB4 p F)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hB4_nn]; linarith
      have hc : (3 / 4 : ℝ) * rademacherSecondOrderB5 p F ≤
          (2 * Real.sqrt 3 * Real.sqrt (rademacherSecondOrderB5 p F)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hB5_nn]; linarith
      have h12 : 0 ≤ (2 * Real.sqrt (rademacherSecondOrderB3 p F)) *
          (2 * Real.sqrt 6 * Real.sqrt (rademacherSecondOrderB4 p F)) := by positivity
      have h13 : 0 ≤ (2 * Real.sqrt (rademacherSecondOrderB3 p F)) *
          (2 * Real.sqrt 3 * Real.sqrt (rademacherSecondOrderB5 p F)) := by positivity
      have h23 : 0 ≤ (2 * Real.sqrt 6 * Real.sqrt (rademacherSecondOrderB4 p F)) *
          (2 * Real.sqrt 3 * Real.sqrt (rademacherSecondOrderB5 p F)) := by positivity
      dsimp only [C]; nlinarith
    linarith
  have hsqrt := sqrt_integral_rademacherDiv_sq_le_of_trunc_bound hp hdiv
    (fun k x c ↦ by simp only [rademacherGrad_update_self]) (by positivity) hbound
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq (div_memLp_K hdiv),
    ennreal_rpow_half_of_ne_top hB3, ennreal_rpow_half_of_ne_top hB4,
    ennreal_rpow_half_of_ne_top hB5, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hsqrt

section SecondOrderCorollaries

private lemma integral_abs_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : MemLp g 2 μ) :
    ∫ x, |g x| ∂μ ≤ Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hg.norm (memLp_const (1 : ℝ))
  simp only [Real.norm_eq_abs, mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul,
    sq_abs] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- When `B₁ < ⊤` and `B₂ < ⊤`, `1 - rademacherSteinWeight p F` belongs to
`L²(rademacherSeqLaw p)`. -/
theorem memLp_one_sub_rademacherSteinWeight {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) (hvar : Var[F; rademacherSeqLaw p] = 1)
    (hB1 : rademacherSecondOrderB1ENN p F ≠ ⊤) (hB2 : rademacherSecondOrderB2ENN p F ≠ ⊤) :
    MemLp (fun x ↦ 1 - rademacherSteinWeight p F x) 2 (rademacherSeqLaw p) := by
  have hbd := rademacher_eLpNorm_one_sub_steinWeight_le_secondOrderPoincare hp hF hmean hvar
  refine hbd.trans_lt ?_
  rw [ennreal_rpow_half_of_ne_top hB1, ennreal_rpow_half_of_ne_top hB2]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

/-- `ℝ`-valued second-order Poincaré `L²` bound on `1 - rademacherSteinWeight p F` when
`B₁ < ⊤` and `B₂ < ⊤`. -/
theorem sqrt_integral_one_sub_rademacherSteinWeight_sq_le {p : ℕ → ℝ}
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) (hvar : Var[F; rademacherSeqLaw p] = 1)
    (hB1 : rademacherSecondOrderB1ENN p F ≠ ⊤) (hB2 : rademacherSecondOrderB2ENN p F ≠ ⊤) :
    Real.sqrt (∫ x, (1 - rademacherSteinWeight p F x) ^ 2 ∂(rademacherSeqLaw p)) ≤
      (Real.sqrt 15 / 2) * Real.sqrt (rademacherSecondOrderB1 p F) +
        (Real.sqrt 3 / 2) * Real.sqrt (rademacherSecondOrderB2 p F) := by
  have hmem := memLp_one_sub_rademacherSteinWeight hp hF hmean hvar hB1 hB2
  have hbd := rademacher_eLpNorm_one_sub_steinWeight_le_secondOrderPoincare hp hF hmean hvar
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hmem, ennreal_rpow_half_of_ne_top hB1,
    ennreal_rpow_half_of_ne_top hB2, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    at hbd
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbd

/-- `ℝ`-valued second-order Poincaré `L²` bound on the divergence remainder `K` when
`B₃, B₄, B₅ < ⊤`. -/
theorem sqrt_integral_rademacherDiv_sq_le {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F K : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) (hvar : Var[F; rademacherSeqLaw p] = 1)
    (hdiv : HasRademacherDiv p
      (fun k x ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|) K)
    (hB3 : rademacherSecondOrderB3ENN p F ≠ ⊤) (hB4 : rademacherSecondOrderB4ENN p F ≠ ⊤)
    (hB5 : rademacherSecondOrderB5ENN p F ≠ ⊤) :
    Real.sqrt (∫ x, K x ^ 2 ∂(rademacherSeqLaw p)) ≤
      2 * Real.sqrt (rademacherSecondOrderB3 p F) +
        2 * Real.sqrt 6 * Real.sqrt (rademacherSecondOrderB4 p F) +
        2 * Real.sqrt 3 * Real.sqrt (rademacherSecondOrderB5 p F) := by
  have hbd := rademacher_eLpNorm_div_le_secondOrderPoincare hp hF hmean hvar hdiv
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq (div_memLp_K hdiv),
    ennreal_rpow_half_of_ne_top hB3, ennreal_rpow_half_of_ne_top hB4,
    ennreal_rpow_half_of_ne_top hB5, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hbd
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbd

/-- **Uniform Rademacher Second-Order Poincaré Kolmogorov Bound**:
under `∀ k, p k ∈ (0, 1)`, `F ∈ 𝔻^{1,2}`, `E[F] = 0`, `Var[F] = 1`, `K = δ(u_F)`, and finite
`B₁..B₅`, for every `z : ℝ`,
`|μ_p({F ≤ z}) - Φ(z)| ≤ (√15/2) √B₁ + (√3/2) √B₂ + 4 √B₃ + 4√6 √B₄ + 4√3 √B₅`. -/
theorem rademacher_secondOrderPoincare_uniform {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F K : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) (hvar : Var[F; rademacherSeqLaw p] = 1)
    (hdiv : HasRademacherDiv p
      (fun k x ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|) K)
    (hB1 : rademacherSecondOrderB1ENN p F ≠ ⊤) (hB2 : rademacherSecondOrderB2ENN p F ≠ ⊤)
    (hB3 : rademacherSecondOrderB3ENN p F ≠ ⊤) (hB4 : rademacherSecondOrderB4ENN p F ≠ ⊤)
    (hB5 : rademacherSecondOrderB5ENN p F ≠ ⊤) (z : ℝ) :
    |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (Real.sqrt 15 / 2) * Real.sqrt (rademacherSecondOrderB1 p F) +
        (Real.sqrt 3 / 2) * Real.sqrt (rademacherSecondOrderB2 p F) +
        4 * Real.sqrt (rademacherSecondOrderB3 p F) +
        4 * Real.sqrt 6 * Real.sqrt (rademacherSecondOrderB4 p F) +
        4 * Real.sqrt 3 * Real.sqrt (rademacherSecondOrderB5 p F) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hunif := abs_measureReal_le_sub_cdf_le_rademacher_uniform hp hF hmean hdiv z
  have h1 := (integral_abs_le_sqrt_integral_sq
    (memLp_one_sub_rademacherSteinWeight hp hF hmean hvar hB1 hB2)).trans
    (sqrt_integral_one_sub_rademacherSteinWeight_sq_le hp hF hmean hvar hB1 hB2)
  have h2 := (integral_abs_le_sqrt_integral_sq (div_memLp_K hdiv)).trans
    (sqrt_integral_rademacherDiv_sq_le hp hF hmean hvar hdiv hB3 hB4 hB5)
  linarith

/-- Law-transfer form of `rademacher_secondOrderPoincare_uniform` for any random sequence
`X : Ω → ℕ → ℝ` with law `rademacherSeqLaw p`. -/
theorem HasLaw.rademacher_secondOrderPoincare_uniform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1) {X : Ω → ℕ → ℝ}
    (hX : HasLaw X (rademacherSeqLaw p) P) {F K : (ℕ → ℝ) → ℝ}
    (hF : InRademacherSobolev p F) (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (hvar : Var[F; rademacherSeqLaw p] = 1)
    (hdiv : HasRademacherDiv p
      (fun k x ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|) K)
    (hB1 : rademacherSecondOrderB1ENN p F ≠ ⊤) (hB2 : rademacherSecondOrderB2ENN p F ≠ ⊤)
    (hB3 : rademacherSecondOrderB3ENN p F ≠ ⊤) (hB4 : rademacherSecondOrderB4ENN p F ≠ ⊤)
    (hB5 : rademacherSecondOrderB5ENN p F ≠ ⊤) (z : ℝ) :
    |P.real {ω | F (X ω) ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (Real.sqrt 15 / 2) * Real.sqrt (rademacherSecondOrderB1 p F) +
        (Real.sqrt 3 / 2) * Real.sqrt (rademacherSecondOrderB2 p F) +
        4 * Real.sqrt (rademacherSecondOrderB3 p F) +
        4 * Real.sqrt 6 * Real.sqrt (rademacherSecondOrderB4 p F) +
        4 * Real.sqrt 3 * Real.sqrt (rademacherSecondOrderB5 p F) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hunif := hX.abs_measureReal_comp_le_sub_cdf_le_rademacher_uniform hp hF hmean hdiv z
  have h1 := (integral_abs_le_sqrt_integral_sq
    (memLp_one_sub_rademacherSteinWeight hp hF hmean hvar hB1 hB2)).trans
    (sqrt_integral_one_sub_rademacherSteinWeight_sq_le hp hF hmean hvar hB1 hB2)
  have h2 := (integral_abs_le_sqrt_integral_sq (div_memLp_K hdiv)).trans
    (sqrt_integral_rademacherDiv_sq_le hp hF hmean hvar hdiv hB3 hB4 hB5)
  linarith

/-- Non-uniform tail-concentration second-order Rademacher Poincaré bound. -/
theorem rademacher_secondOrderPoincare_of_tail_le {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F K : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) (hvar : Var[F; rademacherSeqLaw p] = 1)
    (hdiv : HasRademacherDiv p
      (fun k x ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|) K)
    (hB1 : rademacherSecondOrderB1ENN p F ≠ ⊤) (hB2 : rademacherSecondOrderB2ENN p F ≠ ⊤)
    (hB3 : rademacherSecondOrderB3ENN p F ≠ ⊤) (hB4 : rademacherSecondOrderB4ENN p F ≠ ⊤)
    (hB5 : rademacherSecondOrderB5ENN p F ≠ ⊤)
    {B : ℝ} (z : ℝ) (htail : (rademacherSeqLaw p).real {x | |z| / 2 ≤ |F x|} ≤ B) :
    |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (2 * Real.exp (-z ^ 2 / 4) + Real.sqrt B) *
          ((Real.sqrt 15 / 2) * Real.sqrt (rademacherSecondOrderB1 p F) +
            (Real.sqrt 3 / 2) * Real.sqrt (rademacherSecondOrderB2 p F)) +
        (3 * Real.exp (-z ^ 2 / 4) + 3 * Real.sqrt B) *
          (2 * Real.sqrt (rademacherSecondOrderB3 p F) +
            2 * Real.sqrt 6 * Real.sqrt (rademacherSecondOrderB4 p F) +
            2 * Real.sqrt 3 * Real.sqrt (rademacherSecondOrderB5 p F)) := by
  have hmemW := memLp_one_sub_rademacherSteinWeight hp hF hmean hvar hB1 hB2
  have hbase := abs_measureReal_le_sub_cdf_le_rademacher_of_tail_le hp hF hmean hmemW hdiv z htail
  have h1 := sqrt_integral_one_sub_rademacherSteinWeight_sq_le hp hF hmean hvar hB1 hB2
  have h2 := sqrt_integral_rademacherDiv_sq_le hp hF hmean hvar hdiv hB3 hB4 hB5
  exact hbase.trans (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left h2 (by positivity)))

/-- Non-uniform moment-to-polynomial second-order Rademacher Poincaré bound under
`∫ F ^ (2 * k) ≤ M`. -/
theorem rademacher_secondOrderPoincare_of_integral_pow_le {p : ℕ → ℝ}
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) {F K : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) (hvar : Var[F; rademacherSeqLaw p] = 1)
    (hdiv : HasRademacherDiv p
      (fun k x ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|) K)
    (hB1 : rademacherSecondOrderB1ENN p F ≠ ⊤) (hB2 : rademacherSecondOrderB2ENN p F ≠ ⊤)
    (hB3 : rademacherSecondOrderB3ENN p F ≠ ⊤) (hB4 : rademacherSecondOrderB4ENN p F ≠ ⊤)
    (hB5 : rademacherSecondOrderB5ENN p F ≠ ⊤)
    {k : ℕ} {M : ℝ} (hint : Integrable (fun x ↦ F x ^ (2 * k)) (rademacherSeqLaw p))
    (hM : ∫ x, F x ^ (2 * k) ∂(rademacherSeqLaw p) ≤ M) (z : ℝ) :
    |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k) *
          ((Real.sqrt 15 / 2) * Real.sqrt (rademacherSecondOrderB1 p F) +
            (Real.sqrt 3 / 2) * Real.sqrt (rademacherSecondOrderB2 p F)) +
        (steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k) *
          (2 * Real.sqrt (rademacherSecondOrderB3 p F) +
            2 * Real.sqrt 6 * Real.sqrt (rademacherSecondOrderB4 p F) +
            2 * Real.sqrt 3 * Real.sqrt (rademacherSecondOrderB5 p F)) := by
  have hmemW := memLp_one_sub_rademacherSteinWeight hp hF hmean hvar hB1 hB2
  have hbase := abs_measureReal_le_sub_cdf_le_rademacher_of_integral_pow_le
    hp hF hmean hmemW hdiv hint hM z
  have h1 := sqrt_integral_one_sub_rademacherSteinWeight_sq_le hp hF hmean hvar hB1 hB2
  have h2 := sqrt_integral_rademacherDiv_sq_le hp hF hmean hvar hdiv hB3 hB4 hB5
  exact hbase.trans (add_le_add
    (mul_le_mul_of_nonneg_left h1 (div_nonneg (steinIndicatorDerivMomentConst_nonneg k M)
      (by positivity)))
    (mul_le_mul_of_nonneg_left h2 (div_nonneg (steinIndicatorFactorMomentConst_nonneg k M)
      (by positivity))))

end SecondOrderCorollaries

/-! ### 2. Unmarked Base-Case and Sharpness Theorems (Standard Lean Axioms) -/

section BaseCasesAndSharpness

private lemma rademacherGrad2_const_mul_stdCoord {p : ℕ → ℝ} {j : ℕ} (hpj : p j ∈ Set.Ioo 0 1)
    (c : ℝ) (l k : ℕ) (x : ℕ → ℝ) :
    rademacherGrad2 p l k (fun y ↦ c * rademacherStdCoord p j y) x = 0 := by
  rw [rademacherGrad2_apply, rademacherGrad_apply, rademacherFlipPos_apply,
    rademacherFlipNeg_apply, rademacherGrad_const_mul, rademacherGrad_const_mul,
    rademacherGrad_rademacherStdCoord hpj, rademacherGrad_rademacherStdCoord hpj, sub_self,
    mul_zero]

private lemma b1ENN_const_mul_stdCoord {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1) (j : ℕ)
    (c : ℝ) : rademacherSecondOrderB1ENN p (fun y ↦ c * rademacherStdCoord p j y) = 0 := by
  rw [rademacherSecondOrderB1ENN_def]; simp_rw [rademacherGrad2_const_mul_stdCoord (hp j)]; simp

private lemma b2ENN_const_mul_stdCoord {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1) (j : ℕ)
    (c : ℝ) : rademacherSecondOrderB2ENN p (fun y ↦ c * rademacherStdCoord p j y) = 0 := by
  rw [rademacherSecondOrderB2ENN_def]; simp_rw [rademacherGrad2_const_mul_stdCoord (hp j)]; simp

private lemma b4ENN_const_mul_stdCoord {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1) (j : ℕ)
    (c : ℝ) : rademacherSecondOrderB4ENN p (fun y ↦ c * rademacherStdCoord p j y) = 0 := by
  rw [rademacherSecondOrderB4ENN_def]; simp_rw [rademacherGrad2_const_mul_stdCoord (hp j)]; simp

private lemma b5ENN_const_mul_stdCoord {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1) (j : ℕ)
    (c : ℝ) : rademacherSecondOrderB5ENN p (fun y ↦ c * rademacherStdCoord p j y) = 0 := by
  rw [rademacherSecondOrderB5ENN_def]; simp_rw [rademacherGrad2_const_mul_stdCoord (hp j)]; simp

private lemma b3ENN_stdCoord {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1) (j : ℕ) :
    rademacherSecondOrderB3ENN p (rademacherStdCoord p j) =
      (ENNReal.ofReal (p j * (1 - p j)))⁻¹ := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  rw [rademacherSecondOrderB3ENN_def, tsum_eq_single j]
  · simp_rw [rademacherGrad_rademacherStdCoord (hp j)]; simp
  · intro k hk
    have hzero : (fun x ↦ ENNReal.ofReal (rademacherGrad p k (rademacherStdCoord p j) x ^ 4)) =
        fun _ ↦ 0 := by
      ext x
      rw [rademacherGrad_rademacherStdCoord (hp j) k x, ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
      simp
    rw [hzero]; simp

private lemma rademacherPseudoInvOU_const_mul_ae_eq {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) (c : ℝ) :
    rademacherPseudoInvOU p (fun x ↦ c * F x) =ᵐ[rademacherSeqLaw p]
      fun x ↦ c * rademacherPseudoInvOU p F x := by
  have hF_m := sobolev_memLp hF
  have hL := inRademacherSobolev_rademacherPseudoInvOU hp hF_m
  refine rademacherPseudoInvOU_ae_eq_of_duality hp (hF_m.const_mul c)
    (by rw [integral_const_mul, hmean, mul_zero]) (hL.const_mul c)
    (by rw [integral_const_mul, integral_rademacherPseudoInvOU_eq_zero hp hF_m, mul_zero])
    fun G hG ↦ ?_
  have h1 := integral_mul_eq_tsum_rademacherPseudoInvOU hp hF_m hmean hG
  rw [show (fun x ↦ G x * (c * F x)) = fun x ↦ c * (G x * F x) from funext fun _ ↦ by ring,
    integral_const_mul, h1, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [rademacherGrad_const_mul]; ring)

private lemma rademacherSteinWeight_const_mul_stdCoord {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    (j : ℕ) (c : ℝ) :
    rademacherSteinWeight p (fun x ↦ c * rademacherStdCoord p j x) =ᵐ[rademacherSeqLaw p]
      fun _ ↦ c ^ 2 := by
  have hY := inRademacherSobolev_rademacherStdCoord hp j
  have hOU : rademacherPseudoInvOU p (fun x ↦ c * rademacherStdCoord p j x) =ᵐ[
      rademacherSeqLaw p] fun x ↦ -(c * rademacherStdCoord p j x) := by
    filter_upwards [rademacherPseudoInvOU_const_mul_ae_eq hp hY
        (integral_rademacherStdCoord_eq_zero hp j) c,
      rademacherPseudoInvOU_rademacherStdCoord_ae_eq hp j] with x hx1 hx2
    rw [hx1, hx2]; ring
  have hall : ∀ᵐ x ∂(rademacherSeqLaw p), ∀ k : ℕ,
      rademacherGrad p k (rademacherPseudoInvOU p (fun y ↦ c * rademacherStdCoord p j y)) x =
        if k = j then -c else 0 := by
    rw [ae_all_iff]; intro k
    filter_upwards [rademacherGrad_ae_eq hp k hOU] with x hx
    rw [hx, rademacherGrad_neg, rademacherGrad_const_mul,
      rademacherGrad_rademacherStdCoord (hp j) k x]
    split_ifs <;> simp
  filter_upwards [hall] with x hx
  rw [rademacherSteinWeight_apply, tsum_eq_single j]
  · rw [rademacherGrad_const_mul, rademacherGrad_rademacherStdCoord (hp j) j x, hx j]; simp; ring
  · intro k hne
    rw [rademacherGrad_const_mul, rademacherGrad_rademacherStdCoord (hp j) k x,
      ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero, zero_mul]

/-- **Unconditional Base Case (`p ≡ 1/2`, `F = Y₀`) under standard Lean axioms**:
all second-order quantities `B₁, B₂, B₄, B₅` vanish, `B₃ = 4`, `‖1 - W_p(F)‖₂ = 0 ≤ 0`,
`δ(u_F) = 2 Y₀` has `‖δ(u_F)‖₂ = 2 ≤ 4`, and the uniform Kolmogorov discrepancy bound holds
unconditionally. -/
theorem rademacherSecondOrder_stdCoord_witness :
    let p : ℕ → ℝ := fun _ ↦ 1 / 2
    let F : (ℕ → ℝ) → ℝ := rademacherStdCoord p 0
    let u : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦
      (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|
    let K : (ℕ → ℝ) → ℝ := rademacherDiv p u
    (∀ k, p k ∈ Set.Ioo 0 1) ∧ InRademacherSobolev p F ∧
      ∫ x, F x ∂(rademacherSeqLaw p) = 0 ∧ Var[F; rademacherSeqLaw p] = 1 ∧
      rademacherSecondOrderB1ENN p F = 0 ∧ rademacherSecondOrderB2ENN p F = 0 ∧
      rademacherSecondOrderB3ENN p F = 4 ∧ rademacherSecondOrderB4ENN p F = 0 ∧
      rademacherSecondOrderB5ENN p F = 0 ∧
      rademacherSecondOrderB1 p F = 0 ∧ rademacherSecondOrderB2 p F = 0 ∧
      rademacherSecondOrderB3 p F = 4 ∧ rademacherSecondOrderB4 p F = 0 ∧
      rademacherSecondOrderB5 p F = 0 ∧
      eLpNorm (fun x ↦ 1 - rademacherSteinWeight p F x) 2 (rademacherSeqLaw p) = 0 ∧
      eLpNorm (fun x ↦ 1 - rademacherSteinWeight p F x) 2 (rademacherSeqLaw p) ≤
        ENNReal.ofReal (Real.sqrt 15 / 2) * (rademacherSecondOrderB1ENN p F) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (Real.sqrt 3 / 2) * (rademacherSecondOrderB2ENN p F) ^ (1 / 2 : ℝ) ∧
      HasRademacherDiv p u K ∧ (K =ᵐ[rademacherSeqLaw p] fun x ↦ 2 * F x) ∧
      eLpNorm K 2 (rademacherSeqLaw p) = 2 ∧
      eLpNorm K 2 (rademacherSeqLaw p) ≤
        2 * (rademacherSecondOrderB3ENN p F) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (2 * Real.sqrt 6) * (rademacherSecondOrderB4ENN p F) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (2 * Real.sqrt 3) * (rademacherSecondOrderB5ENN p F) ^ (1 / 2 : ℝ) ∧
      (∀ z : ℝ, |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤ 4) := by
  dsimp only
  let p : ℕ → ℝ := fun _ ↦ 1 / 2
  let F : (ℕ → ℝ) → ℝ := rademacherStdCoord p 0
  let u : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦
    (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
      |rademacherGrad p k (rademacherPseudoInvOU p F) x|
  let K : (ℕ → ℝ) → ℝ := rademacherDiv p u
  rcases exists_nontrivial_rademacher_stein_and_div with ⟨hp, hF, hW, hdom, hdiv_ae⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0 := integral_rademacherStdCoord_eq_zero hp 0
  have hvar : Var[F; rademacherSeqLaw p] = 1 := variance_rademacherStdCoord_eq_one hp 0
  have h1F : F = fun y ↦ 1 * rademacherStdCoord p 0 y := funext fun _ ↦ (one_mul _).symm
  have hB1 : rademacherSecondOrderB1ENN p F = 0 := h1F ▸ b1ENN_const_mul_stdCoord hp 0 1
  have hB2 : rademacherSecondOrderB2ENN p F = 0 := h1F ▸ b2ENN_const_mul_stdCoord hp 0 1
  have hB3 : rademacherSecondOrderB3ENN p F = 4 := by
    rw [b3ENN_stdCoord hp 0, show p 0 * (1 - p 0) = (4 : ℝ)⁻¹ by norm_num [p],
      ENNReal.ofReal_inv_of_pos (by norm_num), inv_inv]; norm_num
  have hB4 : rademacherSecondOrderB4ENN p F = 0 := h1F ▸ b4ENN_const_mul_stdCoord hp 0 1
  have hB5 : rademacherSecondOrderB5ENN p F = 0 := h1F ▸ b5ENN_const_mul_stdCoord hp 0 1
  have heLpW :
      eLpNorm (fun x ↦ 1 - rademacherSteinWeight p F x) 2 (rademacherSeqLaw p) = 0 := by
    have hae0 : (fun x ↦ 1 - rademacherSteinWeight p F x) =ᵐ[rademacherSeqLaw p] 0 := by
      filter_upwards [hW] with x hx
      have hx' : rademacherSteinWeight p F x = 1 := hx
      rw [hx', sub_self]; rfl
    rw [eLpNorm_congr_ae hae0, eLpNorm_zero]
  have hdiv : HasRademacherDiv p u K := hdom.hasRademacherDiv
  have hK_mem : MemLp K 2 (rademacherSeqLaw p) := div_memLp_K hdiv
  have hK_sq : ∫ x, K x ^ 2 ∂(rademacherSeqLaw p) = 4 := by
    have hae : (fun x ↦ K x ^ 2) =ᵐ[rademacherSeqLaw p] fun x ↦ 4 * F x ^ 2 := by
      filter_upwards [hdiv_ae] with x hx
      have hx' : K x = 2 * F x := hx; rw [hx']; ring
    rw [integral_congr_ae hae, integral_const_mul, integral_rademacherStdCoord_sq_eq_one hp 0,
      mul_one]
  have heLpK : eLpNorm K 2 (rademacherSeqLaw p) = 2 := by
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hK_mem, hK_sq, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hleW : eLpNorm (fun x ↦ 1 - rademacherSteinWeight p F x) 2 (rademacherSeqLaw p) ≤
      ENNReal.ofReal (Real.sqrt 15 / 2) * (rademacherSecondOrderB1ENN p F) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (Real.sqrt 3 / 2) * (rademacherSecondOrderB2ENN p F) ^ (1 / 2 : ℝ) := by
    rw [heLpW]; exact zero_le
  have hleK : eLpNorm K 2 (rademacherSeqLaw p) ≤
      2 * (rademacherSecondOrderB3ENN p F) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (2 * Real.sqrt 6) * (rademacherSecondOrderB4ENN p F) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (2 * Real.sqrt 3) * (rademacherSecondOrderB5ENN p F) ^ (1 / 2 : ℝ) := by
    rw [heLpK, hB3, hB4, hB5, show (4 : ℝ≥0∞) = ENNReal.ofReal (2 ^ 2) by norm_num,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hkol (z : ℝ) :
      |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤ 4 := by
    have hunif := abs_measureReal_le_sub_cdf_le_rademacher_uniform hp hF hmean hdiv z
    have h1 : ∫ x, |1 - rademacherSteinWeight p F x| ∂(rademacherSeqLaw p) = 0 := by
      have hae : (fun x ↦ |1 - rademacherSteinWeight p F x|) =ᵐ[rademacherSeqLaw p]
          fun _ ↦ 0 := by
        filter_upwards [hW] with x hx
        have hx' : rademacherSteinWeight p F x = 1 := hx
        rw [hx', sub_self, abs_zero]
      rw [integral_congr_ae hae, integral_zero]
    have h2 : ∫ x, |K x| ∂(rademacherSeqLaw p) ≤ 2 := by
      have hle := integral_abs_le_sqrt_integral_sq hK_mem
      rwa [hK_sq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hle
    linarith
  refine ⟨hp, hF, hmean, hvar, hB1, hB2, hB3, hB4, hB5, ?_, ?_, ?_, ?_, ?_,
    heLpW, hleW, hdiv, hdiv_ae, heLpK, hleK, hkol⟩
  · rw [rademacherSecondOrderB1_def, hB1, ENNReal.toReal_zero]
  · rw [rademacherSecondOrderB2_def, hB2, ENNReal.toReal_zero]
  · rw [rademacherSecondOrderB3_def, hB3]; norm_num
  · rw [rademacherSecondOrderB4_def, hB4, ENNReal.toReal_zero]
  · rw [rademacherSecondOrderB5_def, hB5, ENNReal.toReal_zero]

/-- **Sharpness Witness for `Var[F] = 1` (under standard Lean axioms)**:
for `p ≡ 1/2` and `F = √2 * rademacherStdCoord p 0`, we have `F ∈ 𝔻^{1,2}`, `E[F] = 0`,
`Var[F] = 2 ≠ 1`, `B₁ = B₂ = 0`, while `W_p(F) = 2` almost everywhere so `‖1 - W_p(F)‖₂ = 1 > 0`.
-/
theorem rademacherSecondOrder_sharpness_without_variance_one :
    let p : ℕ → ℝ := fun _ ↦ 1 / 2
    let F : (ℕ → ℝ) → ℝ := fun x ↦ Real.sqrt 2 * rademacherStdCoord p 0 x
    (∀ k, p k ∈ Set.Ioo 0 1) ∧ InRademacherSobolev p F ∧
      ∫ x, F x ∂(rademacherSeqLaw p) = 0 ∧ Var[F; rademacherSeqLaw p] = 2 ∧
      rademacherSecondOrderB1ENN p F = 0 ∧ rademacherSecondOrderB2ENN p F = 0 ∧
      (rademacherSteinWeight p F =ᵐ[rademacherSeqLaw p] fun _ ↦ (2 : ℝ)) ∧
      eLpNorm (fun x ↦ 1 - rademacherSteinWeight p F x) 2 (rademacherSeqLaw p) = 1 := by
  dsimp only
  let p : ℕ → ℝ := fun _ ↦ 1 / 2
  let F : (ℕ → ℝ) → ℝ := fun x ↦ Real.sqrt 2 * rademacherStdCoord p 0 x
  have hp : ∀ k, p k ∈ Set.Ioo 0 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hY := inRademacherSobolev_rademacherStdCoord hp 0
  have hF : InRademacherSobolev p F := hY.const_mul (Real.sqrt 2)
  have hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0 := by
    rw [integral_const_mul, integral_rademacherStdCoord_eq_zero hp 0, mul_zero]
  have hvar : Var[F; rademacherSeqLaw p] = 2 := by
    rw [variance_eq_sub (sobolev_memLp hF), hmean, zero_pow two_ne_zero, sub_zero]
    simp only [F, Pi.pow_apply, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [integral_const_mul, integral_rademacherStdCoord_sq_eq_one hp 0, mul_one]
  have hW : rademacherSteinWeight p F =ᵐ[rademacherSeqLaw p] fun _ ↦ (2 : ℝ) := by
    filter_upwards [rademacherSteinWeight_const_mul_stdCoord hp 0 (Real.sqrt 2)] with x hx
    rw [hx, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have heLpW :
      eLpNorm (fun x ↦ 1 - rademacherSteinWeight p F x) 2 (rademacherSeqLaw p) = 1 := by
    have hae : (fun x ↦ 1 - rademacherSteinWeight p F x) =ᵐ[rademacherSeqLaw p]
        fun _ ↦ (-1 : ℝ) := by
      filter_upwards [hW] with x hx
      have hx' : rademacherSteinWeight p F x = 2 := hx; linarith
    rw [eLpNorm_congr_ae hae, eLpNorm_const' (-1 : ℝ) (by norm_num) (by norm_num),
      measure_univ, ENNReal.one_rpow, mul_one]; simp
  exact ⟨hp, hF, hmean, hvar, b1ENN_const_mul_stdCoord hp 0 (Real.sqrt 2),
    b2ENN_const_mul_stdCoord hp 0 (Real.sqrt 2), hW, heLpW⟩

/-- **Sharpness Refutation of the Stein-Weight Second-Order Poincaré Inequality without
`Var[F] = 1` (under standard Lean axioms)**. -/
theorem not_rademacher_eLpNorm_one_sub_steinWeight_le_without_variance_one :
    ¬ ∀ (p : ℕ → ℝ), (∀ k, p k ∈ Set.Ioo 0 1) → ∀ (F : (ℕ → ℝ) → ℝ),
      InRademacherSobolev p F → ∫ x, F x ∂(rademacherSeqLaw p) = 0 →
      eLpNorm (fun x ↦ 1 - rademacherSteinWeight p F x) 2 (rademacherSeqLaw p) ≤
        ENNReal.ofReal (Real.sqrt 15 / 2) * (rademacherSecondOrderB1ENN p F) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (Real.sqrt 3 / 2) * (rademacherSecondOrderB2ENN p F) ^ (1 / 2 : ℝ) := by
  intro hall
  obtain ⟨hp, hF, hmean, _, hB1, hB2, _, heLp⟩ :=
    rademacherSecondOrder_sharpness_without_variance_one
  have hle := hall (fun _ ↦ 1 / 2) hp _ hF hmean
  rw [heLp, hB1, hB2] at hle; simp at hle

/-- **Asymmetric First-Chaos Sharpness for `B₃` (under standard Lean axioms)**:
for every `p₀ ∈ (0, 1)` (`p ≡ p₀`), `F = rademacherStdCoord p 0` has `Var[F] = 1`,
`B₃ = (p₀ (1 - p₀))⁻¹`, and `‖δ(u_F)‖₂ = (p₀ (1 - p₀))^(-1/2) = √B₃`, demonstrating that
`(p_k(1 - p_k))⁻¹` cannot be omitted from `B₃`. -/
theorem rademacherSecondOrder_asymmetric_stdCoord_div {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo 0 1) :
    let p : ℕ → ℝ := fun _ ↦ p₀
    let F : (ℕ → ℝ) → ℝ := rademacherStdCoord p 0
    let u : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦
      (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|
    let K : (ℕ → ℝ) → ℝ := fun x ↦ (Real.sqrt (p₀ * (1 - p₀)))⁻¹ * F x
    InRademacherSobolev p F ∧ ∫ x, F x ∂(rademacherSeqLaw p) = 0 ∧
      Var[F; rademacherSeqLaw p] = 1 ∧
      rademacherSecondOrderB3ENN p F = (ENNReal.ofReal (p₀ * (1 - p₀)))⁻¹ ∧
      HasRademacherDiv p u K ∧
      ∫ x, K x ^ 2 ∂(rademacherSeqLaw p) = (p₀ * (1 - p₀))⁻¹ ∧
      eLpNorm K 2 (rademacherSeqLaw p) = (rademacherSecondOrderB3ENN p F) ^ (1 / 2 : ℝ) := by
  dsimp only
  let p : ℕ → ℝ := fun _ ↦ p₀
  let F : (ℕ → ℝ) → ℝ := rademacherStdCoord p 0
  let u : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦
    (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
      |rademacherGrad p k (rademacherPseudoInvOU p F) x|
  let K : (ℕ → ℝ) → ℝ := fun x ↦ (Real.sqrt (p₀ * (1 - p₀)))⁻¹ * F x
  have hp : ∀ k, p k ∈ Set.Ioo 0 1 := fun _ ↦ hp₀
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hF := inRademacherSobolev_rademacherStdCoord hp 0
  have hmean := integral_rademacherStdCoord_eq_zero hp 0
  have hvar := variance_rademacherStdCoord_eq_one hp 0
  have hB3 := b3ENN_stdCoord hp 0
  have hpos : 0 < p₀ * (1 - p₀) := mul_pos hp₀.1 (sub_pos.mpr hp₀.2)
  let c : ℝ := (Real.sqrt (p₀ * (1 - p₀)))⁻¹
  have hu0 : u 0 =ᵐ[rademacherSeqLaw p] fun _ ↦ c := by
    filter_upwards [rademacherGrad_ae_eq hp 0
      (rademacherPseudoInvOU_rademacherStdCoord_ae_eq hp 0)] with x hx
    simp only [u, F, c, hx, rademacherGrad_neg, rademacherGrad_rademacherStdCoord (hp 0) 0]
    simp [p]
  have hbase := hasRademacherDiv_single_of_indep_coord hp 0 (memLp_const c) (fun _ _ ↦ rfl)
  have hK_mem : MemLp K 2 (rademacherSeqLaw p) := (sobolev_memLp hF).const_mul c
  have hu_zero {k : ℕ} (hk : k ≠ 0) : u k = 0 := by
    ext x
    simp only [u, F, Pi.zero_apply, rademacherGrad_rademacherStdCoord (hp 0) k x,
      ite_eq_right_iff.mpr fun h ↦ (hk h).elim, mul_zero, zero_mul]
  have hu_mem : ∀ k, MemLp (u k) 2 (rademacherSeqLaw p) := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; exact (memLp_const c).ae_eq hu0.symm
    · rw [hu_zero hk]; exact memLp_const 0
  have hu_sum : Summable (fun k : ℕ ↦ ∫ x, (u k x) ^ 2 ∂(rademacherSeqLaw p)) := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rw [hu_zero (Finset.notMem_singleton.mp hk)]; simp
  have hdiv : HasRademacherDiv p u K := by
    refine (hasRademacherDiv_iff p u K).mpr ⟨hu_mem, hu_sum, hK_mem, fun G hG ↦ ?_⟩
    have hae : ∀ᵐ x ∂(rademacherSeqLaw p), ∀ k, u k x = if k = 0 then c else 0 := by
      rw [ae_all_iff]; intro k
      by_cases hk : k = 0
      · subst hk; filter_upwards [hu0] with x hx; simpa using hx
      · filter_upwards with x; rw [hu_zero hk]; simp [hk]
    rw [integral_congr_ae (hae.mono fun x hx ↦ tsum_congr fun k ↦ by rw [hx k])]
    exact div_eq hbase hG
  have hK_sq : ∫ x, K x ^ 2 ∂(rademacherSeqLaw p) = (p₀ * (1 - p₀))⁻¹ := by
    simp only [K, mul_pow, inv_pow, Real.sq_sqrt hpos.le]
    rw [integral_const_mul, integral_rademacherStdCoord_sq_eq_one hp 0, mul_one]
  have heLp :
      eLpNorm K 2 (rademacherSeqLaw p) = (rademacherSecondOrderB3ENN p F) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hK_mem, hK_sq, hB3,
      ← ENNReal.ofReal_inv_of_pos hpos, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hpos.le) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact ⟨hF, hmean, hvar, hB3, hdiv, hK_sq, heLp⟩

end BaseCasesAndSharpness

end ProbabilityTheory

end
