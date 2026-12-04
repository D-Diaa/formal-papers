module

public import PaperLib.Analysis.Harmonic.Muckenhoupt.PowerWeights
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.PowerWeights
import TauCeti.MeasureTheory.Integral.Average

/-!
# Multilinear Muckenhoupt Weights $A_{\vec{p}, \vec{q}}$ and Coordinate Decomposition

This module defines multilinear Muckenhoupt exponent tuples, induced weights, dual weights,
auxiliary convex-combination exponents, the multilinear Muckenhoupt characteristic
$[w]_{A_{\vec{p}, \vec{q}}}$, and the weight class $A_{\vec{p}, \vec{q}}(\mu)$ on pseudometric
measure spaces. It establishes generalized H\"older's inequality for integral averages, exact dual
product cancellation, unit lower bounds, constant-weight membership, the coordinatewise scalar
Muckenhoupt reduction showing $\sigma_0 \in A_{1/\alpha_0}(\mu)$ and
$\sigma_j \in A_{1/\alpha_j}(\mu)$, and nontrivial positive and negative witnesses on $\mathbb{R}$.

## Main declarations

* `MeasureTheory.multilinearHarmonicExp`, `MeasureTheory.IsMultilinearExponentTuple`,
  `MeasureTheory.multilinearTheta`, `MeasureTheory.multilinearAlphaZero`,
  `MeasureTheory.multilinearAlphaCoord`: harmonic exponent, admissible multilinear exponent tuples,
  auxiliary scaling parameter $\theta$, and convex exponents $\alpha_0, \alpha_j$.
* `MeasureTheory.multilinearWeight`, `MeasureTheory.multilinearSigmaZero`,
  `MeasureTheory.multilinearSigmaCoord`,
  `MeasureTheory.multilinearSigmaZero_rpow_mul_prod_sigmaCoord_rpow`: induced multilinear weight,
  dual weights $\sigma_0, \sigma_j$, and exact product cancellation.
* `MeasureTheory.multilinearMuckenhouptConst`, `MeasureTheory.IsMultilinearMuckenhoupt`,
  `MeasureTheory.one_le_multilinearMuckenhouptConst`,
  `MeasureTheory.isMultilinearMuckenhoupt_const`,
  `MeasureTheory.IsMultilinearMuckenhoupt.congr_ae`: multilinear Muckenhoupt characteristic and
  weight class API.
* `MeasureTheory.setLAverage_prod_rpow_le`: generalized H\"older inequality for integral averages.
* `MeasureTheory.IsMultilinearMuckenhoupt.muckenhouptConst_sigmaZero_le`,
  `MeasureTheory.IsMultilinearMuckenhoupt.isMuckenhouptWeight_sigmaZero`,
  `MeasureTheory.IsMultilinearMuckenhoupt.muckenhouptConst_sigmaCoord_le`,
  `MeasureTheory.IsMultilinearMuckenhoupt.isMuckenhouptWeight_sigmaCoord`: coordinatewise reduction
  of multilinear Muckenhoupt weights to scalar $A_{1/\alpha_0}$ and $A_{1/\alpha_j}$ weights.
* `MeasureTheory.isMultilinearExponentTuple_four_two`,
  `MeasureTheory.not_isMultilinearExponentTuple_three_half`,
  `MeasureTheory.exists_isMultilinearMuckenhoupt_real`,
  `MeasureTheory.exists_isMultilinearMuckenhoupt_realPowerWeight`,
  `MeasureTheory.exists_not_isMultilinearMuckenhoupt_real`: positive and negative witnesses on
  $\mathbb{R}$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Power Helpers and Generalized H\"older for Averages -/

section PowAndHolder

private lemma rpow_pos_lt_top {a : ℝ≥0∞} (ha0 : 0 < a) (hatop : a < ∞) (r : ℝ) :
    0 < a ^ r ∧ a ^ r < ∞ := by
  refine ⟨ENNReal.rpow_pos ha0 hatop.ne, ?_⟩
  rcases le_or_gt 0 r with hr | hr
  · exact ENNReal.rpow_lt_top_of_nonneg hr hatop.ne
  · rw [show r = -(-r) by ring, ENNReal.rpow_neg]
    exact ENNReal.inv_lt_top.mpr (ENNReal.rpow_pos ha0 hatop.ne)

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {r : ℝ} (hr : 0 ≤ r) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hr, ih, Finset.prod_insert ha]

private lemma finset_prod_pos_lt_top {ι : Type*} (s : Finset ι) {f : ι → ℝ≥0∞}
    (hf : ∀ i ∈ s, 0 < f i ∧ f i < ∞) :
    0 < (∏ i ∈ s, f i) ∧ (∏ i ∈ s, f i) < ∞ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ha' := hf a (Finset.mem_insert_self a t)
    have ht' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha]
    exact ⟨ENNReal.mul_pos ha'.1.ne' ht'.1.ne', ENNReal.mul_lt_top ha'.2 ht'.2⟩

private lemma rpow_sum_eq_prod_rpow {ι : Type*} (s : Finset ι) {a : ℝ≥0∞} (ha0 : a ≠ 0)
    (hatop : a ≠ ∞) (β : ι → ℝ) :
    a ^ (∑ i ∈ s, β i) = ∏ i ∈ s, a ^ β i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, ENNReal.rpow_add _ _ ha0 hatop, ih, Finset.prod_insert hx]

private lemma lintegral_prod_rpow_le {α ι : Type*} [MeasurableSpace α] (ν : Measure α)
    (s : Finset ι) {β : ι → ℝ} (hβ_pos : ∀ i ∈ s, 0 < β i) (hβ_sum : ∑ i ∈ s, β i = 1)
    {g : ι → α → ℝ≥0∞} (hg : ∀ i ∈ s, AEMeasurable (g i) ν) :
    ∫⁻ x, ∏ i ∈ s, g i x ^ β i ∂ν ≤ ∏ i ∈ s, (∫⁻ x, g i x ∂ν) ^ β i := by
  classical
  induction s using Finset.induction_on generalizing β with
  | empty => simp at hβ_sum
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht_ne
    · rw [Finset.sum_insert ha, Finset.sum_empty, add_zero] at hβ_sum
      simp [hβ_sum]
    · set c : ℝ := ∑ i ∈ t, β i
      have hc_pos : 0 < c :=
        Finset.sum_pos (fun i hi ↦ hβ_pos i (Finset.mem_insert_of_mem hi)) ht_ne
      have ha_pos : 0 < β a := hβ_pos a (Finset.mem_insert_self a t)
      have hac : β a + c = 1 := by simpa [c, Finset.sum_insert ha] using hβ_sum
      have hpq : (β a)⁻¹.HolderConjugate c⁻¹ := by
        rw [Real.holderConjugate_iff]
        exact ⟨(one_lt_inv₀ ha_pos).mpr (by linarith), by simp [hac]⟩
      have hmeas₁ : AEMeasurable (fun x ↦ g a x ^ β a) ν :=
        (hg a (Finset.mem_insert_self a t)).pow_const (β a)
      have hmeas₂ : AEMeasurable (fun x ↦ ∏ i ∈ t, g i x ^ β i) ν :=
        Finset.aemeasurable_fun_prod t fun i hi ↦
          (hg i (Finset.mem_insert_of_mem hi)).pow_const (β i)
      have hsplit : ∫⁻ x, ∏ i ∈ insert a t, g i x ^ β i ∂ν ≤
          (∫⁻ x, g a x ∂ν) ^ β a * (∫⁻ x, ∏ i ∈ t, g i x ^ (β i / c) ∂ν) ^ c := by
        calc ∫⁻ x, ∏ i ∈ insert a t, g i x ^ β i ∂ν
          _ = ∫⁻ x, g a x ^ β a * ∏ i ∈ t, g i x ^ β i ∂ν :=
            lintegral_congr fun x ↦ Finset.prod_insert ha
          _ ≤ (∫⁻ x, (g a x ^ β a) ^ (β a)⁻¹ ∂ν) ^ (1 / (β a)⁻¹) *
                (∫⁻ x, (∏ i ∈ t, g i x ^ β i) ^ c⁻¹ ∂ν) ^ (1 / c⁻¹) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hmeas₁ hmeas₂
          _ = (∫⁻ x, g a x ∂ν) ^ β a * (∫⁻ x, ∏ i ∈ t, g i x ^ (β i / c) ∂ν) ^ c := by
            simp_rw [one_div, inv_inv, ← ENNReal.rpow_mul, mul_inv_cancel₀ ha_pos.ne',
              ENNReal.rpow_one]
            congr 2
            refine lintegral_congr fun x ↦ ?_
            rw [finset_prod_rpow_of_nonneg t _ (inv_nonneg.mpr hc_pos.le)]
            exact Finset.prod_congr rfl fun i _ ↦ by rw [← ENNReal.rpow_mul, div_eq_mul_inv]
      have hih : ∫⁻ x, ∏ i ∈ t, g i x ^ (β i / c) ∂ν ≤
          ∏ i ∈ t, (∫⁻ x, g i x ∂ν) ^ (β i / c) :=
        ih (fun i hi ↦ div_pos (hβ_pos i (Finset.mem_insert_of_mem hi)) hc_pos)
          (by rw [← Finset.sum_div, div_self hc_pos.ne'])
          (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      refine hsplit.trans ?_
      rw [Finset.prod_insert ha]
      refine mul_le_mul_right ((ENNReal.rpow_le_rpow hih hc_pos.le).trans_eq ?_) _
      rw [finset_prod_rpow_of_nonneg t _ hc_pos.le]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hc_pos.ne']

/-- **Generalized H\"older inequality for integral averages**: for any finite index set `s` with
positive weights `β i > 0` summing to `1` and `μ.restrict B`-almost everywhere measurable
functions `g i : α → ℝ≥0∞`,
`⨍⁻ x in B, ∏ i ∈ s, g i x ^ β i ∂μ ≤ ∏ i ∈ s, (⨍⁻ x in B, g i x ∂μ) ^ β i`. -/
theorem setLAverage_prod_rpow_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (B : Set α)
    (s : Finset ι) {β : ι → ℝ} (hβ_pos : ∀ i ∈ s, 0 < β i) (hβ_sum : ∑ i ∈ s, β i = 1)
    {g : ι → α → ℝ≥0∞} (hg : ∀ i ∈ s, AEMeasurable (g i) (μ.restrict B)) :
    ⨍⁻ x in B, ∏ i ∈ s, g i x ^ β i ∂μ ≤ ∏ i ∈ s, (⨍⁻ x in B, g i x ∂μ) ^ β i := by
  rcases eq_or_ne (μ B) 0 with hB0 | hB0
  · rw [setLAverage_eq, setLIntegral_measure_zero _ _ hB0, ENNReal.zero_div]; exact zero_le
  rcases eq_or_ne (μ B) ∞ with hBtop | hBtop
  · rw [setLAverage_eq, hBtop, ENNReal.div_top]; exact zero_le
  have hinv_prod : (μ B)⁻¹ = ∏ i ∈ s, ((μ B)⁻¹) ^ β i := by
    conv_lhs => rw [← ENNReal.rpow_one (μ B)⁻¹, ← hβ_sum]
    exact rpow_sum_eq_prod_rpow s (ENNReal.inv_ne_zero.mpr hBtop) (ENNReal.inv_ne_top.mpr hB0) β
  simp_rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
  calc (μ B)⁻¹ * ∫⁻ x in B, ∏ i ∈ s, g i x ^ β i ∂μ
    _ ≤ (μ B)⁻¹ * ∏ i ∈ s, (∫⁻ x in B, g i x ∂μ) ^ β i :=
      mul_le_mul_right (lintegral_prod_rpow_le (μ.restrict B) s hβ_pos hβ_sum hg) _
    _ = (∏ i ∈ s, ((μ B)⁻¹) ^ β i) * ∏ i ∈ s, (∫⁻ x in B, g i x ∂μ) ^ β i := by rw [← hinv_prod]
    _ = ∏ i ∈ s, ((μ B)⁻¹ * ∫⁻ x in B, g i x ∂μ) ^ β i := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i hi ↦ (ENNReal.mul_rpow_of_nonneg _ _ (hβ_pos i hi).le).symm

end PowAndHolder

/-! ### 2. Multilinear Exponent Tuples and Auxiliary Parameters -/

section Exponents

variable {m : ℕ}

/-- The harmonic-sum exponent $r = \bigl(\sum_{j=1}^m p_j^{-1}\bigr)^{-1}$ associated to an
$m$-tuple of exponents `p : Fin m → ℝ`. -/
noncomputable def multilinearHarmonicExp (p : Fin m → ℝ) : ℝ :=
  (∑ j : Fin m, (p j)⁻¹)⁻¹

/-- Definitional unfolding of `MeasureTheory.multilinearHarmonicExp`. -/
theorem multilinearHarmonicExp_def (p : Fin m → ℝ) :
    multilinearHarmonicExp p = (∑ j : Fin m, (p j)⁻¹)⁻¹ := rfl

@[simp, grind =]
theorem inv_multilinearHarmonicExp (p : Fin m → ℝ) :
    (multilinearHarmonicExp p)⁻¹ = ∑ j : Fin m, (p j)⁻¹ :=
  inv_inv _

/-- Strict positivity of `multilinearHarmonicExp p` when `0 < m` and `∀ j, 0 < p j`. -/
theorem multilinearHarmonicExp_pos (hm : 0 < m) {p : Fin m → ℝ} (hp : ∀ j, 0 < p j) :
    0 < multilinearHarmonicExp p := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [multilinearHarmonicExp_def]
  exact inv_pos.mpr (Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hp j)) Finset.univ_nonempty)

/-- Monotonicity of `multilinearHarmonicExp` in coordinatewise nondecreasing positive tuples. -/
theorem multilinearHarmonicExp_mono (hm : 0 < m) {p p' : Fin m → ℝ} (hp : ∀ j, 0 < p j)
    (hle : ∀ j, p j ≤ p' j) :
    multilinearHarmonicExp p ≤ multilinearHarmonicExp p' := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hsum' : 0 < ∑ j : Fin m, (p' j)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr ((hp j).trans_le (hle j))) Finset.univ_nonempty
  rw [multilinearHarmonicExp_def, multilinearHarmonicExp_def]
  exact inv_anti₀ hsum' (Finset.sum_le_sum fun j _ ↦ inv_anti₀ (hp j) (hle j))

/-- Strict monotonicity of `multilinearHarmonicExp` when one coordinate strictly increases. -/
theorem multilinearHarmonicExp_lt_of_le_of_lt {p p' : Fin m → ℝ} (hp : ∀ j, 0 < p j)
    (hle : ∀ j, p j ≤ p' j) {i₀ : Fin m} (hlt : p i₀ < p' i₀) :
    multilinearHarmonicExp p < multilinearHarmonicExp p' := by
  have hsum' : 0 < ∑ j : Fin m, (p' j)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr ((hp j).trans_le (hle j))) ⟨i₀, Finset.mem_univ i₀⟩
  rw [multilinearHarmonicExp_def, multilinearHarmonicExp_def]
  exact inv_strictAnti₀ hsum' (Finset.sum_lt_sum (fun j _ ↦ inv_anti₀ (hp j) (hle j))
    ⟨i₀, Finset.mem_univ i₀, inv_strictAnti₀ (hp i₀) hlt⟩)

/-- Admissibility predicate for a multilinear Muckenhoupt exponent tuple `(p, q, rMax)`:
`0 < m`, `0 < rMax`, `0 < q j < p j` for every `j : Fin m`, and `multilinearHarmonicExp p < rMax`.
-/
def IsMultilinearExponentTuple (p q : Fin m → ℝ) (rMax : ℝ) : Prop :=
  0 < m ∧ 0 < rMax ∧ (∀ j : Fin m, 0 < q j ∧ q j < p j) ∧ multilinearHarmonicExp p < rMax

/-- Definitional unfolding of `MeasureTheory.IsMultilinearExponentTuple`. -/
theorem isMultilinearExponentTuple_def (p q : Fin m → ℝ) (rMax : ℝ) :
    IsMultilinearExponentTuple p q rMax =
      (0 < m ∧ 0 < rMax ∧ (∀ j : Fin m, 0 < q j ∧ q j < p j) ∧
        multilinearHarmonicExp p < rMax) := rfl

@[simp, grind =]
theorem isMultilinearExponentTuple_iff {p q : Fin m → ℝ} {rMax : ℝ} :
    IsMultilinearExponentTuple p q rMax ↔
      0 < m ∧ 0 < rMax ∧ (∀ j : Fin m, 0 < q j ∧ q j < p j) ∧
        multilinearHarmonicExp p < rMax := Iff.rfl

/-- The auxiliary scaling parameter
$\theta = \bigl(\sum_{j=1}^m q_j^{-1} - r_{\max}^{-1}\bigr)^{-1}$,
depending only on `q` and `rMax`. -/
noncomputable def multilinearTheta (q : Fin m → ℝ) (rMax : ℝ) : ℝ :=
  ((∑ j : Fin m, (q j)⁻¹) - rMax⁻¹)⁻¹

/-- Definitional unfolding of `MeasureTheory.multilinearTheta`. -/
theorem multilinearTheta_def (q : Fin m → ℝ) (rMax : ℝ) :
    multilinearTheta q rMax = ((∑ j : Fin m, (q j)⁻¹) - rMax⁻¹)⁻¹ := rfl

/-- The output convex-combination exponent $\alpha_0 = \theta (r^{-1} - r_{\max}^{-1})$. -/
noncomputable def multilinearAlphaZero (p q : Fin m → ℝ) (rMax : ℝ) : ℝ :=
  multilinearTheta q rMax * ((multilinearHarmonicExp p)⁻¹ - rMax⁻¹)

/-- Definitional unfolding of `MeasureTheory.multilinearAlphaZero`. -/
theorem multilinearAlphaZero_def (p q : Fin m → ℝ) (rMax : ℝ) :
    multilinearAlphaZero p q rMax =
      multilinearTheta q rMax * ((multilinearHarmonicExp p)⁻¹ - rMax⁻¹) := rfl

/-- The $j$-th coordinate convex-combination exponent $\alpha_j = \theta (q_j^{-1} - p_j^{-1})$. -/
noncomputable def multilinearAlphaCoord (p q : Fin m → ℝ) (rMax : ℝ) (j : Fin m) : ℝ :=
  multilinearTheta q rMax * ((q j)⁻¹ - (p j)⁻¹)

/-- Definitional unfolding of `MeasureTheory.multilinearAlphaCoord`. -/
theorem multilinearAlphaCoord_def (p q : Fin m → ℝ) (rMax : ℝ) (j : Fin m) :
    multilinearAlphaCoord p q rMax j = multilinearTheta q rMax * ((q j)⁻¹ - (p j)⁻¹) := rfl

namespace IsMultilinearExponentTuple

variable {p q : Fin m → ℝ} {rMax : ℝ}

/-- Positivity of `m` from `IsMultilinearExponentTuple`. -/
theorem pos_m (h : IsMultilinearExponentTuple p q rMax) : 0 < m := h.1

/-- Positivity of `rMax` from `IsMultilinearExponentTuple`. -/
theorem pos_rMax (h : IsMultilinearExponentTuple p q rMax) : 0 < rMax := h.2.1

/-- Positivity of `q j` from `IsMultilinearExponentTuple`. -/
theorem pos_q (h : IsMultilinearExponentTuple p q rMax) (j : Fin m) : 0 < q j := (h.2.2.1 j).1

/-- Strict inequality `q j < p j` from `IsMultilinearExponentTuple`. -/
theorem q_lt_p (h : IsMultilinearExponentTuple p q rMax) (j : Fin m) : q j < p j := (h.2.2.1 j).2

/-- Positivity of `p j` from `IsMultilinearExponentTuple`. -/
theorem pos_p (h : IsMultilinearExponentTuple p q rMax) (j : Fin m) : 0 < p j :=
  (h.pos_q j).trans (h.q_lt_p j)

/-- Positivity of `multilinearHarmonicExp p` from `IsMultilinearExponentTuple`. -/
theorem pos_harmonicExp (h : IsMultilinearExponentTuple p q rMax) : 0 < multilinearHarmonicExp p :=
  multilinearHarmonicExp_pos h.pos_m h.pos_p

/-- Strict inequality `multilinearHarmonicExp p < rMax` from `IsMultilinearExponentTuple`. -/
theorem harmonicExp_lt_rMax (h : IsMultilinearExponentTuple p q rMax) :
    multilinearHarmonicExp p < rMax := h.2.2.2

/-- Strict positivity of `(multilinearHarmonicExp p)⁻¹ - rMax⁻¹`. -/
theorem inv_harmonicExp_sub_inv_rMax_pos (h : IsMultilinearExponentTuple p q rMax) :
    0 < (multilinearHarmonicExp p)⁻¹ - rMax⁻¹ :=
  sub_pos.mpr (inv_strictAnti₀ h.pos_harmonicExp h.harmonicExp_lt_rMax)

/-- Strict positivity of `(q j)⁻¹ - (p j)⁻¹`. -/
theorem inv_q_sub_inv_p_pos (h : IsMultilinearExponentTuple p q rMax) (j : Fin m) :
    0 < (q j)⁻¹ - (p j)⁻¹ :=
  sub_pos.mpr (inv_strictAnti₀ (h.pos_q j) (h.q_lt_p j))

/-- Strict positivity of `(∑ j, (q j)⁻¹) - rMax⁻¹`. -/
theorem sum_inv_q_sub_inv_rMax_pos (h : IsMultilinearExponentTuple p q rMax) :
    0 < (∑ j : Fin m, (q j)⁻¹) - rMax⁻¹ := by
  have : Nonempty (Fin m) := ⟨⟨0, h.pos_m⟩⟩
  have h1 : ∑ j : Fin m, (p j)⁻¹ < ∑ j : Fin m, (q j)⁻¹ :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
      inv_strictAnti₀ (h.pos_q j) (h.q_lt_p j)
  have h2 : rMax⁻¹ < ∑ j : Fin m, (p j)⁻¹ := by
    rw [← inv_multilinearHarmonicExp]
    exact inv_strictAnti₀ h.pos_harmonicExp h.harmonicExp_lt_rMax
  linarith

/-- Strict positivity of `multilinearTheta q rMax`. -/
theorem theta_pos (h : IsMultilinearExponentTuple p q rMax) : 0 < multilinearTheta q rMax :=
  inv_pos.mpr h.sum_inv_q_sub_inv_rMax_pos

/-- Strict positivity of `multilinearAlphaZero p q rMax`. -/
theorem alphaZero_pos (h : IsMultilinearExponentTuple p q rMax) :
    0 < multilinearAlphaZero p q rMax :=
  mul_pos h.theta_pos h.inv_harmonicExp_sub_inv_rMax_pos

/-- Strict positivity of `multilinearAlphaCoord p q rMax j`. -/
theorem alphaCoord_pos (h : IsMultilinearExponentTuple p q rMax) (j : Fin m) :
    0 < multilinearAlphaCoord p q rMax j :=
  mul_pos h.theta_pos (h.inv_q_sub_inv_p_pos j)

/-- Exact partition of unity: `α₀ + ∑ j, α_j = 1`. -/
theorem alphaZero_add_sum_alphaCoord (h : IsMultilinearExponentTuple p q rMax) :
    multilinearAlphaZero p q rMax + ∑ j : Fin m, multilinearAlphaCoord p q rMax j = 1 := by
  rw [multilinearAlphaZero_def]
  simp_rw [multilinearAlphaCoord_def, ← Finset.mul_sum, ← mul_add, Finset.sum_sub_distrib,
    inv_multilinearHarmonicExp]
  have hsum : (∑ j : Fin m, (p j)⁻¹) - rMax⁻¹ +
      ((∑ j : Fin m, (q j)⁻¹) - ∑ j : Fin m, (p j)⁻¹) =
      (∑ j : Fin m, (q j)⁻¹) - rMax⁻¹ := by ring
  rw [hsum, multilinearTheta_def, inv_mul_cancel₀ h.sum_inv_q_sub_inv_rMax_pos.ne']

/-- Strict upper bound `multilinearAlphaZero p q rMax < 1`. -/
theorem alphaZero_lt_one (h : IsMultilinearExponentTuple p q rMax) :
    multilinearAlphaZero p q rMax < 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, h.pos_m⟩⟩
  have hsum_pos : 0 < ∑ j : Fin m, multilinearAlphaCoord p q rMax j :=
    Finset.sum_pos (fun j _ ↦ h.alphaCoord_pos j) Finset.univ_nonempty
  linarith [h.alphaZero_add_sum_alphaCoord]

/-- Strict upper bound `multilinearAlphaCoord p q rMax j < 1`. -/
theorem alphaCoord_lt_one (h : IsMultilinearExponentTuple p q rMax) (j : Fin m) :
    multilinearAlphaCoord p q rMax j < 1 := by
  have hle : multilinearAlphaCoord p q rMax j ≤
      ∑ i : Fin m, multilinearAlphaCoord p q rMax i :=
    Finset.single_le_sum (fun i _ ↦ (h.alphaCoord_pos i).le) (Finset.mem_univ j)
  linarith [h.alphaZero_pos, h.alphaZero_add_sum_alphaCoord]

/-- Strict inequality `1 < 1 / multilinearAlphaZero p q rMax`. -/
theorem one_lt_inv_alphaZero (h : IsMultilinearExponentTuple p q rMax) :
    1 < 1 / multilinearAlphaZero p q rMax :=
  (one_lt_div h.alphaZero_pos).mpr h.alphaZero_lt_one

/-- Strict inequality `1 < 1 / multilinearAlphaCoord p q rMax j`. -/
theorem one_lt_inv_alphaCoord (h : IsMultilinearExponentTuple p q rMax) (j : Fin m) :
    1 < 1 / multilinearAlphaCoord p q rMax j :=
  (one_lt_div (h.alphaCoord_pos j)).mpr (h.alphaCoord_lt_one j)

end IsMultilinearExponentTuple

end Exponents

/-! ### 3. Induced Multilinear Weights, Dual Weights, and Exact Cancellation -/

section Weights

variable {m : ℕ} {X : Type*}

/-- The induced multilinear output weight
$v(x) = \bigl(\prod_{j=1}^m w_j(x)^{1 / p_j}\bigr)^r$. -/
noncomputable def multilinearWeight (p : Fin m → ℝ) (w : Fin m → X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  (∏ j : Fin m, w j x ^ (1 / p j)) ^ multilinearHarmonicExp p

/-- Definitional unfolding of `MeasureTheory.multilinearWeight`. -/
theorem multilinearWeight_def (p : Fin m → ℝ) (w : Fin m → X → ℝ≥0∞) :
    multilinearWeight p w =
      fun x ↦ (∏ j : Fin m, w j x ^ (1 / p j)) ^ multilinearHarmonicExp p := rfl

@[simp, grind =]
theorem multilinearWeight_apply (p : Fin m → ℝ) (w : Fin m → X → ℝ≥0∞) (x : X) :
    multilinearWeight p w x = (∏ j : Fin m, w j x ^ (1 / p j)) ^ multilinearHarmonicExp p := rfl

/-- The output dual weight $\sigma_0(x) = v(x)^{r_{\max} / (r_{\max} - r)}$. -/
noncomputable def multilinearSigmaZero (p : Fin m → ℝ) (rMax : ℝ) (w : Fin m → X → ℝ≥0∞)
    (x : X) : ℝ≥0∞ :=
  multilinearWeight p w x ^ (rMax / (rMax - multilinearHarmonicExp p))

/-- Definitional unfolding of `MeasureTheory.multilinearSigmaZero`. -/
theorem multilinearSigmaZero_def (p : Fin m → ℝ) (rMax : ℝ) (w : Fin m → X → ℝ≥0∞) :
    multilinearSigmaZero p rMax w =
      fun x ↦ multilinearWeight p w x ^ (rMax / (rMax - multilinearHarmonicExp p)) := rfl

@[simp, grind =]
theorem multilinearSigmaZero_apply (p : Fin m → ℝ) (rMax : ℝ) (w : Fin m → X → ℝ≥0∞) (x : X) :
    multilinearSigmaZero p rMax w x =
      multilinearWeight p w x ^ (rMax / (rMax - multilinearHarmonicExp p)) := rfl

/-- The $j$-th coordinate dual weight $\sigma_j(x) = w_j(x)^{-q_j / (p_j - q_j)}$. -/
noncomputable def multilinearSigmaCoord (p q : Fin m → ℝ) (w : Fin m → X → ℝ≥0∞)
    (j : Fin m) (x : X) : ℝ≥0∞ :=
  w j x ^ (-(q j / (p j - q j)))

/-- Definitional unfolding of `MeasureTheory.multilinearSigmaCoord`. -/
theorem multilinearSigmaCoord_def (p q : Fin m → ℝ) (w : Fin m → X → ℝ≥0∞) (j : Fin m) :
    multilinearSigmaCoord p q w j = fun x ↦ w j x ^ (-(q j / (p j - q j))) := rfl

@[simp, grind =]
theorem multilinearSigmaCoord_apply (p q : Fin m → ℝ) (w : Fin m → X → ℝ≥0∞)
    (j : Fin m) (x : X) :
    multilinearSigmaCoord p q w j x = w j x ^ (-(q j / (p j - q j))) := rfl

/-- Exact pointwise product cancellation $\sigma_0(x)^{\alpha_0} \prod_j \sigma_j(x)^{\alpha_j} = 1$
whenever `0 < w j x < ∞` for all `j : Fin m`. -/
theorem multilinearSigmaZero_rpow_mul_prod_sigmaCoord_rpow {p q : Fin m → ℝ} {rMax : ℝ}
    (hpq : IsMultilinearExponentTuple p q rMax) {w : Fin m → X → ℝ≥0∞} {x : X}
    (hwx : ∀ j : Fin m, 0 < w j x ∧ w j x < ∞) :
    multilinearSigmaZero p rMax w x ^ multilinearAlphaZero p q rMax *
      ∏ j : Fin m, multilinearSigmaCoord p q w j x ^ multilinearAlphaCoord p q rMax j = 1 := by
  have hr_pos : 0 < multilinearHarmonicExp p := hpq.pos_harmonicExp
  have hrMax_pos : 0 < rMax := hpq.pos_rMax
  have hsub_pos : 0 < rMax - multilinearHarmonicExp p := sub_pos.mpr hpq.harmonicExp_lt_rMax
  have hθ_pos : 0 < multilinearTheta q rMax := hpq.theta_pos
  have hexp0 : multilinearHarmonicExp p *
      (rMax / (rMax - multilinearHarmonicExp p) * multilinearAlphaZero p q rMax) =
      multilinearTheta q rMax := by
    rw [multilinearAlphaZero_def]
    field_simp [hr_pos.ne', hrMax_pos.ne', hsub_pos.ne']
  have hσ0 : multilinearSigmaZero p rMax w x ^ multilinearAlphaZero p q rMax =
      ∏ j : Fin m, w j x ^ (multilinearTheta q rMax / p j) := by
    rw [multilinearSigmaZero_apply, multilinearWeight_apply, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, hexp0, finset_prod_rpow_of_nonneg Finset.univ _ hθ_pos.le]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
  have hσj : ∀ j : Fin m,
      multilinearSigmaCoord p q w j x ^ multilinearAlphaCoord p q rMax j =
        w j x ^ (-(multilinearTheta q rMax / p j)) := fun j ↦ by
    have hqj : 0 < q j := hpq.pos_q j
    have hpj : 0 < p j := hpq.pos_p j
    have hdiff : 0 < p j - q j := sub_pos.mpr (hpq.q_lt_p j)
    rw [multilinearSigmaCoord_apply, multilinearAlphaCoord_def, ← ENNReal.rpow_mul]
    congr 1; field_simp [hqj.ne', hpj.ne', hdiff.ne']
  rw [hσ0]; simp_rw [hσj]; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  obtain ⟨h0, htop⟩ := hwx j
  rw [← ENNReal.rpow_add _ _ h0.ne' htop.ne, add_neg_cancel, ENNReal.rpow_zero]

section Measurable

variable [MeasurableSpace X] {μ : Measure X}

/-- Almost-everywhere measurability of `multilinearWeight p w`. -/
theorem aemeasurable_multilinearWeight {p : Fin m → ℝ} {w : Fin m → X → ℝ≥0∞}
    (hw : ∀ j, AEMeasurable (w j) μ) :
    AEMeasurable (multilinearWeight p w) μ :=
  (Finset.aemeasurable_fun_prod Finset.univ fun j _ ↦ (hw j).pow_const (1 / p j)).pow_const _

/-- Almost-everywhere positivity and finiteness of `multilinearWeight p w`. -/
theorem ae_pos_lt_top_multilinearWeight {p : Fin m → ℝ} {w : Fin m → X → ℝ≥0∞}
    (hw : ∀ j, ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞) :
    ∀ᵐ x ∂μ, 0 < multilinearWeight p w x ∧ multilinearWeight p w x < ∞ := by
  filter_upwards [ae_all_iff.mpr hw] with x hx
  have hprod := finset_prod_pos_lt_top Finset.univ fun j _ ↦
    rpow_pos_lt_top (hx j).1 (hx j).2 (1 / p j)
  exact rpow_pos_lt_top hprod.1 hprod.2 _

/-- Almost-everywhere congruence of `multilinearWeight p`. -/
theorem multilinearWeight_congr_ae {p : Fin m → ℝ} {w₁ w₂ : Fin m → X → ℝ≥0∞}
    (heq : ∀ j, w₁ j =ᵐ[μ] w₂ j) :
    multilinearWeight p w₁ =ᵐ[μ] multilinearWeight p w₂ := by
  filter_upwards [ae_all_iff.mpr heq] with x hx
  simp only [multilinearWeight_apply]
  exact congrArg (· ^ multilinearHarmonicExp p) (Finset.prod_congr rfl fun j _ ↦ by rw [hx j])

/-- Almost-everywhere measurability of `multilinearSigmaZero p rMax w`. -/
theorem aemeasurable_multilinearSigmaZero {p : Fin m → ℝ} {rMax : ℝ} {w : Fin m → X → ℝ≥0∞}
    (hw : ∀ j, AEMeasurable (w j) μ) :
    AEMeasurable (multilinearSigmaZero p rMax w) μ :=
  (aemeasurable_multilinearWeight hw).pow_const _

/-- Almost-everywhere positivity and finiteness of `multilinearSigmaZero p rMax w`. -/
theorem ae_pos_lt_top_multilinearSigmaZero {p : Fin m → ℝ} {rMax : ℝ} {w : Fin m → X → ℝ≥0∞}
    (hw : ∀ j, ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞) :
    ∀ᵐ x ∂μ, 0 < multilinearSigmaZero p rMax w x ∧ multilinearSigmaZero p rMax w x < ∞ := by
  filter_upwards [ae_pos_lt_top_multilinearWeight (p := p) hw] with x ⟨h0, htop⟩
  exact rpow_pos_lt_top h0 htop _

/-- Almost-everywhere congruence of `multilinearSigmaZero p rMax`. -/
theorem multilinearSigmaZero_congr_ae {p : Fin m → ℝ} {rMax : ℝ} {w₁ w₂ : Fin m → X → ℝ≥0∞}
    (heq : ∀ j, w₁ j =ᵐ[μ] w₂ j) :
    multilinearSigmaZero p rMax w₁ =ᵐ[μ] multilinearSigmaZero p rMax w₂ := by
  filter_upwards [multilinearWeight_congr_ae (p := p) heq] with x hx
  rw [multilinearSigmaZero_apply, multilinearSigmaZero_apply, hx]

/-- Almost-everywhere measurability of `multilinearSigmaCoord p q w j`. -/
theorem aemeasurable_multilinearSigmaCoord {p q : Fin m → ℝ} {w : Fin m → X → ℝ≥0∞}
    {j : Fin m} (hw : AEMeasurable (w j) μ) :
    AEMeasurable (multilinearSigmaCoord p q w j) μ :=
  hw.pow_const _

/-- Almost-everywhere positivity and finiteness of `multilinearSigmaCoord p q w j`. -/
theorem ae_pos_lt_top_multilinearSigmaCoord {p q : Fin m → ℝ} {w : Fin m → X → ℝ≥0∞}
    {j : Fin m} (hw : ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞) :
    ∀ᵐ x ∂μ, 0 < multilinearSigmaCoord p q w j x ∧ multilinearSigmaCoord p q w j x < ∞ := by
  filter_upwards [hw] with x ⟨h0, htop⟩
  exact rpow_pos_lt_top h0 htop _

/-- Almost-everywhere congruence of `multilinearSigmaCoord p q`. -/
theorem multilinearSigmaCoord_congr_ae {p q : Fin m → ℝ} {w₁ w₂ : Fin m → X → ℝ≥0∞}
    {j : Fin m} (heq : w₁ j =ᵐ[μ] w₂ j) :
    multilinearSigmaCoord p q w₁ j =ᵐ[μ] multilinearSigmaCoord p q w₂ j := by
  filter_upwards [heq] with x hx
  simp [multilinearSigmaCoord_apply, hx]

/-- Almost-everywhere product cancellation $\sigma_0^{\alpha_0} \prod_j \sigma_j^{\alpha_j} = 1$. -/
theorem ae_multilinearSigmaZero_rpow_mul_prod_sigmaCoord_rpow {p q : Fin m → ℝ} {rMax : ℝ}
    (hpq : IsMultilinearExponentTuple p q rMax) {w : Fin m → X → ℝ≥0∞}
    (hw : ∀ j, ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞) :
    ∀ᵐ x ∂μ,
      multilinearSigmaZero p rMax w x ^ multilinearAlphaZero p q rMax *
        ∏ j : Fin m, multilinearSigmaCoord p q w j x ^ multilinearAlphaCoord p q rMax j = 1 := by
  filter_upwards [ae_all_iff.mpr hw] with x hx
  exact multilinearSigmaZero_rpow_mul_prod_sigmaCoord_rpow hpq hx

end Measurable

end Weights

/-! ### 4. Multilinear Muckenhoupt Characteristic, Class, and Coordinate Reduction -/

section MultilinearClass

variable {m : ℕ} {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The multilinear Muckenhoupt characteristic $[w]_{A_{\vec{p}, \vec{q}}(\mu)}$:
the supremum over all open balls $B(x, \rho)$ ($\rho > 0$) of
$\bigl(\fint_B \sigma_0\,\mathrm{d}\mu\bigr)^{r^{-1} - r_{\max}^{-1}}
\prod_{j=1}^m \bigl(\fint_B \sigma_j\,\mathrm{d}\mu\bigr)^{q_j^{-1} - p_j^{-1}}$. -/
noncomputable def multilinearMuckenhouptConst (μ : Measure X) (p q : Fin m → ℝ) (rMax : ℝ)
    (w : Fin m → X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (x : X) (ρ : ℝ) (_ : 0 < ρ),
    (⨍⁻ y in ball x ρ, multilinearSigmaZero p rMax w y ∂μ) ^
        ((multilinearHarmonicExp p)⁻¹ - rMax⁻¹) *
      ∏ j : Fin m,
        (⨍⁻ y in ball x ρ, multilinearSigmaCoord p q w j y ∂μ) ^ ((q j)⁻¹ - (p j)⁻¹)

/-- Definitional unfolding of `MeasureTheory.multilinearMuckenhouptConst`. -/
theorem multilinearMuckenhouptConst_def (μ : Measure X) (p q : Fin m → ℝ) (rMax : ℝ)
    (w : Fin m → X → ℝ≥0∞) :
    multilinearMuckenhouptConst μ p q rMax w =
      ⨆ (x : X) (ρ : ℝ) (_ : 0 < ρ),
        (⨍⁻ y in ball x ρ, multilinearSigmaZero p rMax w y ∂μ) ^
            ((multilinearHarmonicExp p)⁻¹ - rMax⁻¹) *
          ∏ j : Fin m,
            (⨍⁻ y in ball x ρ, multilinearSigmaCoord p q w j y ∂μ) ^ ((q j)⁻¹ - (p j)⁻¹) := rfl

/-- Every open ball `ball x ρ` (`0 < ρ`) has multilinear $A_{\vec{p}, \vec{q}}$ average product
bounded by `multilinearMuckenhouptConst μ p q rMax w`. -/
theorem mul_prod_rpow_setLAverage_le_multilinearMuckenhouptConst (μ : Measure X)
    (p q : Fin m → ℝ) (rMax : ℝ) (w : Fin m → X → ℝ≥0∞) (x : X) {ρ : ℝ} (hρ : 0 < ρ) :
    (⨍⁻ y in ball x ρ, multilinearSigmaZero p rMax w y ∂μ) ^
        ((multilinearHarmonicExp p)⁻¹ - rMax⁻¹) *
      ∏ j : Fin m,
        (⨍⁻ y in ball x ρ, multilinearSigmaCoord p q w j y ∂μ) ^ ((q j)⁻¹ - (p j)⁻¹) ≤
      multilinearMuckenhouptConst μ p q rMax w :=
  le_iSup₂_of_le x ρ (le_iSup
    (fun _ : 0 < ρ ↦
      (⨍⁻ y in ball x ρ, multilinearSigmaZero p rMax w y ∂μ) ^
          ((multilinearHarmonicExp p)⁻¹ - rMax⁻¹) *
        ∏ j : Fin m,
          (⨍⁻ y in ball x ρ, multilinearSigmaCoord p q w j y ∂μ) ^ ((q j)⁻¹ - (p j)⁻¹)) hρ)

/-- Universal ball-product bound characterization of `multilinearMuckenhouptConst`. -/
theorem multilinearMuckenhouptConst_le_iff {μ : Measure X} {p q : Fin m → ℝ} {rMax : ℝ}
    {w : Fin m → X → ℝ≥0∞} {K : ℝ≥0∞} :
    multilinearMuckenhouptConst μ p q rMax w ≤ K ↔
      ∀ (x : X) {ρ : ℝ}, 0 < ρ →
        (⨍⁻ y in ball x ρ, multilinearSigmaZero p rMax w y ∂μ) ^
            ((multilinearHarmonicExp p)⁻¹ - rMax⁻¹) *
          ∏ j : Fin m,
            (⨍⁻ y in ball x ρ, multilinearSigmaCoord p q w j y ∂μ) ^ ((q j)⁻¹ - (p j)⁻¹) ≤ K :=
  ⟨fun h x _ hρ ↦
      (mul_prod_rpow_setLAverage_le_multilinearMuckenhouptConst μ p q rMax w x hρ).trans h,
    fun h ↦ iSup₂_le fun x _ ↦ iSup_le fun hρ ↦ h x hρ⟩

/-- Convex-exponent form of the ball bound:
`(⨍⁻_B σ₀)^α₀ * ∏ j, (⨍⁻_B σ_j)^α_j ≤ [w]_{A_{p, q}}^θ`. -/
theorem rpow_setLAverage_sigmaZero_mul_prod_le {μ : Measure X} {p q : Fin m → ℝ} {rMax : ℝ}
    (hpq : IsMultilinearExponentTuple p q rMax) (w : Fin m → X → ℝ≥0∞)
    (x : X) {ρ : ℝ} (hρ : 0 < ρ) :
    (⨍⁻ y in ball x ρ, multilinearSigmaZero p rMax w y ∂μ) ^ multilinearAlphaZero p q rMax *
      ∏ j : Fin m,
        (⨍⁻ y in ball x ρ, multilinearSigmaCoord p q w j y ∂μ) ^
          multilinearAlphaCoord p q rMax j ≤
      multilinearMuckenhouptConst μ p q rMax w ^ multilinearTheta q rMax := by
  have hθ : 0 < multilinearTheta q rMax := hpq.theta_pos
  refine (Eq.le ?_).trans (ENNReal.rpow_le_rpow
    (mul_prod_rpow_setLAverage_le_multilinearMuckenhouptConst μ p q rMax w x hρ) hθ.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.le, ← ENNReal.rpow_mul,
    finset_prod_rpow_of_nonneg Finset.univ _ hθ.le]
  congr 1
  · rw [multilinearAlphaZero_def, mul_comm]
  · exact Finset.prod_congr rfl fun j _ ↦ by
      rw [← ENNReal.rpow_mul, multilinearAlphaCoord_def, mul_comm]

/-- Almost-everywhere congruence of `multilinearMuckenhouptConst`. -/
theorem multilinearMuckenhouptConst_congr_ae {μ : Measure X} {p q : Fin m → ℝ} {rMax : ℝ}
    {w₁ w₂ : Fin m → X → ℝ≥0∞} (heq : ∀ j, w₁ j =ᵐ[μ] w₂ j) :
    multilinearMuckenhouptConst μ p q rMax w₁ = multilinearMuckenhouptConst μ p q rMax w₂ := by
  rw [multilinearMuckenhouptConst_def, multilinearMuckenhouptConst_def]
  refine iSup_congr fun x ↦ iSup_congr fun ρ ↦ iSup_congr fun _ ↦ ?_
  rw [laverage_congr (ae_restrict_of_ae (multilinearSigmaZero_congr_ae heq))]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [laverage_congr (ae_restrict_of_ae (multilinearSigmaCoord_congr_ae (heq j)))]

/-- A weight vector `w : Fin m → X → ℝ≥0∞` belongs to the multilinear Muckenhoupt class
$A_{\vec{p}, \vec{q}}(\mu)$ if each `w j` is `μ`-almost everywhere measurable,
`0 < w j x < ∞` `μ`-almost everywhere, and `multilinearMuckenhouptConst μ p q rMax w < ∞`. -/
def IsMultilinearMuckenhoupt (μ : Measure X) (p q : Fin m → ℝ) (rMax : ℝ)
    (w : Fin m → X → ℝ≥0∞) : Prop :=
  (∀ j : Fin m, AEMeasurable (w j) μ ∧ ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞) ∧
    multilinearMuckenhouptConst μ p q rMax w < ∞

/-- Definitional unfolding of `MeasureTheory.IsMultilinearMuckenhoupt`. -/
theorem isMultilinearMuckenhoupt_def (μ : Measure X) (p q : Fin m → ℝ) (rMax : ℝ)
    (w : Fin m → X → ℝ≥0∞) :
    IsMultilinearMuckenhoupt μ p q rMax w =
      ((∀ j : Fin m, AEMeasurable (w j) μ ∧ ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞) ∧
        multilinearMuckenhouptConst μ p q rMax w < ∞) := rfl

@[simp, grind =]
theorem isMultilinearMuckenhoupt_iff {μ : Measure X} {p q : Fin m → ℝ} {rMax : ℝ}
    {w : Fin m → X → ℝ≥0∞} :
    IsMultilinearMuckenhoupt μ p q rMax w ↔
      (∀ j : Fin m, AEMeasurable (w j) μ ∧ ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞) ∧
        multilinearMuckenhouptConst μ p q rMax w < ∞ := Iff.rfl

/-- Almost-everywhere congruence of `IsMultilinearMuckenhoupt`. -/
theorem IsMultilinearMuckenhoupt.congr_ae {μ : Measure X} {p q : Fin m → ℝ} {rMax : ℝ}
    {w₁ w₂ : Fin m → X → ℝ≥0∞} (hw : IsMultilinearMuckenhoupt μ p q rMax w₁)
    (heq : ∀ j, w₁ j =ᵐ[μ] w₂ j) :
    IsMultilinearMuckenhoupt μ p q rMax w₂ := by
  refine ⟨fun j ↦ ⟨(hw.1 j).1.congr (heq j), ?_⟩,
    multilinearMuckenhouptConst_congr_ae heq ▸ hw.2⟩
  filter_upwards [(hw.1 j).2, heq j] with x hx hxj; rwa [← hxj]

/-- Unit lower bound `1 ≤ multilinearMuckenhouptConst μ p q rMax w` when an open ball of positive
finite `μ`-measure exists on which every `w j` is almost everywhere positive and finite. -/
theorem one_le_multilinearMuckenhouptConst {μ : Measure X} {p q : Fin m → ℝ} {rMax : ℝ}
    (hpq : IsMultilinearExponentTuple p q rMax) {w : Fin m → X → ℝ≥0∞}
    (hw_meas : ∀ j, AEMeasurable (w j) μ) {x₀ : X} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hB₀ : 0 < μ (ball x₀ ρ₀)) (hB_top : μ (ball x₀ ρ₀) < ∞)
    (hw_pos : ∀ j, ∀ᵐ y ∂μ.restrict (ball x₀ ρ₀), 0 < w j y ∧ w j y < ∞) :
    1 ≤ multilinearMuckenhouptConst μ p q rMax w := by
  let B := ball x₀ ρ₀
  let α : Option (Fin m) → ℝ :=
    Option.elim' (multilinearAlphaZero p q rMax) (multilinearAlphaCoord p q rMax)
  let σ : Option (Fin m) → X → ℝ≥0∞ :=
    Option.elim' (multilinearSigmaZero p rMax w) (multilinearSigmaCoord p q w)
  have hα_pos : ∀ k ∈ (Finset.univ : Finset (Option (Fin m))), 0 < α k := fun k _ ↦ by
    cases k with | none => exact hpq.alphaZero_pos | some j => exact hpq.alphaCoord_pos j
  have hα_sum : ∑ k : Option (Fin m), α k = 1 := by
    rw [Fintype.sum_option]; exact hpq.alphaZero_add_sum_alphaCoord
  have hσ_meas : ∀ k ∈ (Finset.univ : Finset (Option (Fin m))),
      AEMeasurable (σ k) (μ.restrict B) := fun k _ ↦ by
    cases k with
    | none => exact (aemeasurable_multilinearSigmaZero hw_meas).restrict
    | some j => exact (aemeasurable_multilinearSigmaCoord (hw_meas j)).restrict
  have h1_ae : (fun _ : X ↦ (1 : ℝ≥0∞)) =ᵐ[μ.restrict B]
      fun y ↦ ∏ k : Option (Fin m), σ k y ^ α k := by
    filter_upwards [ae_all_iff.mpr hw_pos] with y hy
    rw [Fintype.prod_option]
    exact (multilinearSigmaZero_rpow_mul_prod_sigmaCoord_rpow hpq hy).symm
  have h1_le_θ : 1 ≤ multilinearMuckenhouptConst μ p q rMax w ^ multilinearTheta q rMax := calc
    (1 : ℝ≥0∞) = ⨍⁻ _ in B, (1 : ℝ≥0∞) ∂μ := by
      rw [setLAverage_eq, setLIntegral_one, ENNReal.div_self hB₀.ne' hB_top.ne]
    _ = ⨍⁻ y in B, ∏ k : Option (Fin m), σ k y ^ α k ∂μ := laverage_congr h1_ae
    _ ≤ ∏ k : Option (Fin m), (⨍⁻ y in B, σ k y ∂μ) ^ α k :=
      setLAverage_prod_rpow_le μ B Finset.univ hα_pos hα_sum hσ_meas
    _ = (⨍⁻ y in B, multilinearSigmaZero p rMax w y ∂μ) ^ multilinearAlphaZero p q rMax *
          ∏ j : Fin m,
            (⨍⁻ y in B, multilinearSigmaCoord p q w j y ∂μ) ^
              multilinearAlphaCoord p q rMax j := Fintype.prod_option _
    _ ≤ multilinearMuckenhouptConst μ p q rMax w ^ multilinearTheta q rMax :=
      rpow_setLAverage_sigmaZero_mul_prod_le hpq w x₀ hρ₀
  have hθ : 0 < multilinearTheta q rMax := hpq.theta_pos
  have hpow := ENNReal.rpow_le_rpow h1_le_θ (inv_nonneg.mpr hθ.le)
  rwa [ENNReal.one_rpow, ← ENNReal.rpow_mul, mul_inv_cancel₀ hθ.ne', ENNReal.rpow_one] at hpow

/-- Every tuple of positive finite constant weights belongs to $A_{\vec{p}, \vec{q}}(\mu)$ with
characteristic at most `1`. -/
theorem isMultilinearMuckenhoupt_const (μ : Measure X) {p q : Fin m → ℝ} {rMax : ℝ}
    (hpq : IsMultilinearExponentTuple p q rMax) {c : Fin m → ℝ≥0∞}
    (hc : ∀ j, 0 < c j ∧ c j < ∞) :
    IsMultilinearMuckenhoupt μ p q rMax (fun j _ ↦ c j) := by
  refine isMultilinearMuckenhoupt_iff.mpr
    ⟨fun j ↦ ⟨aemeasurable_const, .of_forall fun _ ↦ hc j⟩, ?_⟩
  have hle : multilinearMuckenhouptConst μ p q rMax (fun j _ ↦ c j) ≤ 1 := by
    refine multilinearMuckenhouptConst_le_iff.mpr fun x ρ _ ↦ ?_
    have hθ : 0 < multilinearTheta q rMax := hpq.theta_pos
    have havg_const : ∀ a : ℝ≥0∞, ⨍⁻ _ in ball x ρ, a ∂μ ≤ a := fun a ↦ by
      rw [setLAverage_eq, setLIntegral_const]
      rcases eq_or_ne (μ (ball x ρ)) 0 with h0 | h0
      · simp [h0]
      rcases eq_or_ne (μ (ball x ρ)) ∞ with htop | htop
      · simp [htop]
      · rw [ENNReal.mul_div_cancel_right h0 htop]
    have hball_θ :
        ((⨍⁻ y in ball x ρ, multilinearSigmaZero p rMax (fun j _ ↦ c j) y ∂μ) ^
            ((multilinearHarmonicExp p)⁻¹ - rMax⁻¹) *
          ∏ j : Fin m,
            (⨍⁻ y in ball x ρ, multilinearSigmaCoord p q (fun j _ ↦ c j) j y ∂μ) ^
              ((q j)⁻¹ - (p j)⁻¹)) ^ multilinearTheta q rMax ≤ 1 := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.le, ← ENNReal.rpow_mul,
        finset_prod_rpow_of_nonneg Finset.univ _ hθ.le]
      have h0 : (⨍⁻ y in ball x ρ, multilinearSigmaZero p rMax (fun j _ ↦ c j) y ∂μ) ^
            (((multilinearHarmonicExp p)⁻¹ - rMax⁻¹) * multilinearTheta q rMax) ≤
          multilinearSigmaZero p rMax (fun j _ ↦ c j) x ^ multilinearAlphaZero p q rMax := by
        rw [mul_comm, ← multilinearAlphaZero_def]
        refine ENNReal.rpow_le_rpow ?_ hpq.alphaZero_pos.le
        simpa only [multilinearSigmaZero_apply, multilinearWeight_apply] using
          havg_const (multilinearSigmaZero p rMax (fun j _ ↦ c j) x)
      have hj : ∀ j : Fin m,
          ((⨍⁻ y in ball x ρ, multilinearSigmaCoord p q (fun j _ ↦ c j) j y ∂μ) ^
              ((q j)⁻¹ - (p j)⁻¹)) ^ multilinearTheta q rMax ≤
            multilinearSigmaCoord p q (fun j _ ↦ c j) j x ^
              multilinearAlphaCoord p q rMax j := fun j ↦ by
        rw [← ENNReal.rpow_mul, mul_comm, ← multilinearAlphaCoord_def]
        refine ENNReal.rpow_le_rpow ?_ (hpq.alphaCoord_pos j).le
        simpa only [multilinearSigmaCoord_apply] using
          havg_const (multilinearSigmaCoord p q (fun j _ ↦ c j) j x)
      exact (mul_le_mul h0 (Finset.prod_le_prod fun j _ ↦ hj j) zero_le zero_le).trans_eq
        (multilinearSigmaZero_rpow_mul_prod_sigmaCoord_rpow hpq hc)
    have hpow := ENNReal.rpow_le_rpow hball_θ (inv_nonneg.mpr hθ.le)
    rwa [ENNReal.one_rpow, ← ENNReal.rpow_mul, mul_inv_cancel₀ hθ.ne', ENNReal.rpow_one] at hpow
  exact hle.trans_lt ENNReal.one_lt_top

/-! ### 5. Coordinatewise Scalar Muckenhoupt Reduction -/

private lemma muckenhouptConst_option_le {μ : Measure X} {p q : Fin m → ℝ} {rMax : ℝ}
    (hpq : IsMultilinearExponentTuple p q rMax) {w : Fin m → X → ℝ≥0∞}
    (hw_meas : ∀ j, AEMeasurable (w j) μ)
    (hw_pos : ∀ j, ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞)
    (k₀ : Option (Fin m)) :
    let α : Option (Fin m) → ℝ :=
      Option.elim' (multilinearAlphaZero p q rMax) (multilinearAlphaCoord p q rMax)
    let σ : Option (Fin m) → X → ℝ≥0∞ :=
      Option.elim' (multilinearSigmaZero p rMax w) (multilinearSigmaCoord p q w)
    muckenhouptConst μ (1 / α k₀) (σ k₀) ≤
      multilinearMuckenhouptConst μ p q rMax w ^ (multilinearTheta q rMax / α k₀) := by
  classical
  intro α σ
  have hα_pos : ∀ k : Option (Fin m), 0 < α k := fun k ↦ by
    cases k with | none => exact hpq.alphaZero_pos | some j => exact hpq.alphaCoord_pos j
  have hα_sum : ∑ k : Option (Fin m), α k = 1 := by
    rw [Fintype.sum_option]; exact hpq.alphaZero_add_sum_alphaCoord
  have hα₀_pos : 0 < α k₀ := hα_pos k₀
  have hα₀_lt : α k₀ < 1 := by
    cases k₀ with | none => exact hpq.alphaZero_lt_one | some j => exact hpq.alphaCoord_lt_one j
  have hrem_pos : 0 < 1 - α k₀ := sub_pos.mpr hα₀_lt
  have hrem_sum : ∑ k ∈ Finset.univ.erase k₀, α k = 1 - α k₀ := by
    have := Finset.add_sum_erase Finset.univ α (Finset.mem_univ k₀); linarith
  have hβ_sum : ∑ k ∈ Finset.univ.erase k₀, (α k / (1 - α k₀)) = 1 := by
    rw [← Finset.sum_div, hrem_sum, div_self hrem_pos.ne']
  have hσ_meas : ∀ k : Option (Fin m), AEMeasurable (σ k) μ := fun k ↦ by
    cases k with
    | none => exact aemeasurable_multilinearSigmaZero hw_meas
    | some j => exact aemeasurable_multilinearSigmaCoord (hw_meas j)
  have hσ_pos : ∀ k : Option (Fin m), ∀ᵐ x ∂μ, 0 < σ k x ∧ σ k x < ∞ := fun k ↦ by
    cases k with
    | none => exact ae_pos_lt_top_multilinearSigmaZero hw_pos
    | some j => exact ae_pos_lt_top_multilinearSigmaCoord (hw_pos j)
  have hdual_ae : (fun y ↦ σ k₀ y ^ (-(1 / (1 / α k₀ - 1)))) =ᵐ[μ]
      fun y ↦ ∏ k ∈ Finset.univ.erase k₀, σ k y ^ (α k / (1 - α k₀)) := by
    filter_upwards [ae_all_iff.mpr hw_pos, ae_all_iff.mpr hσ_pos] with y hy hσy
    have hprod1 : ∏ k : Option (Fin m), σ k y ^ α k = 1 := by
      rw [Fintype.prod_option]; exact multilinearSigmaZero_rpow_mul_prod_sigmaCoord_rpow hpq hy
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)] at hprod1
    have hpow_neg : σ k₀ y ^ (-α k₀) = ∏ k ∈ Finset.univ.erase k₀, σ k y ^ α k := by
      have hmul : σ k₀ y ^ (-α k₀) * (σ k₀ y ^ α k₀ *
          ∏ k ∈ Finset.univ.erase k₀, σ k y ^ α k) = σ k₀ y ^ (-α k₀) * 1 := by rw [hprod1]
      rw [mul_one, ← mul_assoc, ← ENNReal.rpow_add _ _ (hσy k₀).1.ne' (hσy k₀).2.ne,
        neg_add_cancel, ENNReal.rpow_zero, one_mul] at hmul
      exact hmul.symm
    have hexp : -(1 / (1 / α k₀ - 1)) = (-α k₀) * (1 - α k₀)⁻¹ := by
      field_simp [hα₀_pos.ne', hrem_pos.ne']
    rw [hexp, ENNReal.rpow_mul, hpow_neg,
      finset_prod_rpow_of_nonneg _ _ (inv_nonneg.mpr hrem_pos.le)]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [← ENNReal.rpow_mul, div_eq_mul_inv]
  refine muckenhouptConst_le_iff.mpr fun x ρ hρ ↦ ?_
  have hsub1 : 1 / α k₀ - 1 = (1 - α k₀) / α k₀ := by field_simp [hα₀_pos.ne']
  have hhold : ⨍⁻ y in ball x ρ, σ k₀ y ^ (-(1 / (1 / α k₀ - 1))) ∂μ ≤
      ∏ k ∈ Finset.univ.erase k₀, (⨍⁻ y in ball x ρ, σ k y ∂μ) ^ (α k / (1 - α k₀)) := by
    rw [laverage_congr (ae_restrict_of_ae hdual_ae)]
    exact setLAverage_prod_rpow_le μ (ball x ρ) (Finset.univ.erase k₀)
      (fun k _ ↦ div_pos (hα_pos k) hrem_pos) hβ_sum (fun k _ ↦ (hσ_meas k).restrict)
  have hpow_hold :
      (⨍⁻ y in ball x ρ, σ k₀ y ^ (-(1 / (1 / α k₀ - 1))) ∂μ) ^ (1 / α k₀ - 1) ≤
        (∏ k ∈ Finset.univ.erase k₀,
          (⨍⁻ y in ball x ρ, σ k y ∂μ) ^ (α k / (1 - α k₀))) ^ ((1 - α k₀) / α k₀) := by
    rw [← hsub1]
    exact ENNReal.rpow_le_rpow hhold (by rw [hsub1]; positivity)
  calc (⨍⁻ y in ball x ρ, σ k₀ y ∂μ) *
        (⨍⁻ y in ball x ρ, σ k₀ y ^ (-(1 / (1 / α k₀ - 1))) ∂μ) ^ (1 / α k₀ - 1)
    _ ≤ (⨍⁻ y in ball x ρ, σ k₀ y ∂μ) *
          (∏ k ∈ Finset.univ.erase k₀,
            (⨍⁻ y in ball x ρ, σ k y ∂μ) ^ (α k / (1 - α k₀))) ^ ((1 - α k₀) / α k₀) :=
      mul_le_mul_right hpow_hold _
    _ = (∏ k : Option (Fin m), (⨍⁻ y in ball x ρ, σ k y ∂μ) ^ α k) ^ (1 / α k₀) := by
      rw [finset_prod_rpow_of_nonneg _ _ (div_pos hrem_pos hα₀_pos).le,
        finset_prod_rpow_of_nonneg Finset.univ _ (one_div_pos.mpr hα₀_pos).le,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
        ← ENNReal.rpow_mul, mul_one_div_cancel hα₀_pos.ne', ENNReal.rpow_one]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; congr 1; field_simp [hrem_pos.ne', hα₀_pos.ne']
    _ ≤ (multilinearMuckenhouptConst μ p q rMax w ^ multilinearTheta q rMax) ^ (1 / α k₀) := by
      refine ENNReal.rpow_le_rpow ?_ (one_div_pos.mpr hα₀_pos).le
      rw [Fintype.prod_option]; exact rpow_setLAverage_sigmaZero_mul_prod_le hpq w x hρ
    _ = multilinearMuckenhouptConst μ p q rMax w ^ (multilinearTheta q rMax / α k₀) := by
      rw [← ENNReal.rpow_mul, mul_one_div]

/-- Quantitative scalar $A_{1/\alpha_0}(\mu)$ bound for the output dual weight $\sigma_0$. -/
theorem IsMultilinearMuckenhoupt.muckenhouptConst_sigmaZero_le {μ : Measure X}
    {p q : Fin m → ℝ} {rMax : ℝ} (hpq : IsMultilinearExponentTuple p q rMax)
    {w : Fin m → X → ℝ≥0∞} (hw : IsMultilinearMuckenhoupt μ p q rMax w) :
    muckenhouptConst μ (1 / multilinearAlphaZero p q rMax) (multilinearSigmaZero p rMax w) ≤
      multilinearMuckenhouptConst μ p q rMax w ^
        (multilinearTheta q rMax / multilinearAlphaZero p q rMax) :=
  muckenhouptConst_option_le hpq (fun j ↦ (hw.1 j).1) (fun j ↦ (hw.1 j).2) none

/-- Scalar $A_{1/\alpha_0}(\mu)$ membership of the output dual weight $\sigma_0$. -/
theorem IsMultilinearMuckenhoupt.isMuckenhouptWeight_sigmaZero {μ : Measure X}
    {p q : Fin m → ℝ} {rMax : ℝ} (hpq : IsMultilinearExponentTuple p q rMax)
    {w : Fin m → X → ℝ≥0∞} (hw : IsMultilinearMuckenhoupt μ p q rMax w) :
    IsMuckenhouptWeight μ (1 / multilinearAlphaZero p q rMax) (multilinearSigmaZero p rMax w) :=
  ⟨aemeasurable_multilinearSigmaZero (fun j ↦ (hw.1 j).1),
    ae_pos_lt_top_multilinearSigmaZero (fun j ↦ (hw.1 j).2),
    (hw.muckenhouptConst_sigmaZero_le hpq).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (div_pos hpq.theta_pos hpq.alphaZero_pos).le hw.2.ne)⟩

/-- Quantitative scalar $A_{1/\alpha_j}(\mu)$ bound for the $j$-th coordinate dual weight
$\sigma_j$. -/
theorem IsMultilinearMuckenhoupt.muckenhouptConst_sigmaCoord_le {μ : Measure X}
    {p q : Fin m → ℝ} {rMax : ℝ} (hpq : IsMultilinearExponentTuple p q rMax)
    {w : Fin m → X → ℝ≥0∞} (hw : IsMultilinearMuckenhoupt μ p q rMax w) (j : Fin m) :
    muckenhouptConst μ (1 / multilinearAlphaCoord p q rMax j)
        (multilinearSigmaCoord p q w j) ≤
      multilinearMuckenhouptConst μ p q rMax w ^
        (multilinearTheta q rMax / multilinearAlphaCoord p q rMax j) :=
  muckenhouptConst_option_le hpq (fun i ↦ (hw.1 i).1) (fun i ↦ (hw.1 i).2) (some j)

/-- Scalar $A_{1/\alpha_j}(\mu)$ membership of the $j$-th coordinate dual weight $\sigma_j$. -/
theorem IsMultilinearMuckenhoupt.isMuckenhouptWeight_sigmaCoord {μ : Measure X}
    {p q : Fin m → ℝ} {rMax : ℝ} (hpq : IsMultilinearExponentTuple p q rMax)
    {w : Fin m → X → ℝ≥0∞} (hw : IsMultilinearMuckenhoupt μ p q rMax w) (j : Fin m) :
    IsMuckenhouptWeight μ (1 / multilinearAlphaCoord p q rMax j)
      (multilinearSigmaCoord p q w j) :=
  ⟨aemeasurable_multilinearSigmaCoord (hw.1 j).1,
    ae_pos_lt_top_multilinearSigmaCoord (hw.1 j).2,
    (hw.muckenhouptConst_sigmaCoord_le hpq j).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (div_pos hpq.theta_pos (hpq.alphaCoord_pos j)).le hw.2.ne)⟩

end MultilinearClass

/-! ### 6. Nontrivial Positive and Negative Witnesses on `ℝ` -/

section RealWitnesses

/-- Positive witness: `p = ![4, 4, 4]`, `q = fun _ ↦ 2`, and `rMax = 2` form an admissible
3-linear Muckenhoupt exponent tuple (`r = 4 / 3 < 2`). -/
theorem isMultilinearExponentTuple_four_two :
    IsMultilinearExponentTuple (![4, 4, 4] : Fin 3 → ℝ) (fun _ ↦ 2) 2 := by
  rw [isMultilinearExponentTuple_iff, multilinearHarmonicExp_def, Fin.sum_univ_three]
  refine ⟨by norm_num, by norm_num, fun j ↦ ?_, by norm_num⟩
  fin_cases j <;> norm_num

/-- Negative witness: `p = ![3, 3, 3]`, `q = fun _ ↦ 2`, and `rMax = 1 / 2` do not form an
admissible 3-linear Muckenhoupt exponent tuple (`r = 1 > 1 / 2`). -/
theorem not_isMultilinearExponentTuple_three_half :
    ¬ IsMultilinearExponentTuple (![3, 3, 3] : Fin 3 → ℝ) (fun _ ↦ 2) (1 / 2) := by
  rw [isMultilinearExponentTuple_iff, multilinearHarmonicExp_def, Fin.sum_univ_three]
  rintro ⟨_, _, _, hlt⟩
  norm_num at hlt

private lemma ae_pos_lt_top_realPowerWeight_local (γ : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), 0 < realPowerWeight γ x ∧ realPowerWeight γ x < ∞ := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
  exact rpow_pos_lt_top (pos_iff_ne_zero.mpr (eNorm_ne_zero.mpr hx)) eNorm_lt_top γ

/-- Positive witness on `ℝ`: for every admissible multilinear exponent tuple `(p, q, rMax)`,
there exists a weight tuple in $A_{\vec{p}, \vec{q}}(\mathrm{d}x)$. -/
theorem exists_isMultilinearMuckenhoupt_real {m : ℕ} {p q : Fin m → ℝ} {rMax : ℝ}
    (hpq : IsMultilinearExponentTuple p q rMax) :
    ∃ w : Fin m → ℝ → ℝ≥0∞, IsMultilinearMuckenhoupt (volume : Measure ℝ) p q rMax w :=
  ⟨fun _ _ ↦ 1, isMultilinearMuckenhoupt_const volume hpq
    (fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩)⟩

/-- Non-constant power-weight witness on `ℝ`: for `m = 2`, `p = ![4, 4]`, `q = ![2, 2]`, and
`rMax = 4`, the pair `![realPowerWeight (1 / 2), realPowerWeight (-1 / 2)]` belongs to
$A_{\vec{p}, \vec{q}}(\mathrm{d}x)$. -/
theorem exists_isMultilinearMuckenhoupt_realPowerWeight :
    let p : Fin 2 → ℝ := ![4, 4]
    let q : Fin 2 → ℝ := ![2, 2]
    let w : Fin 2 → ℝ → ℝ≥0∞ := ![realPowerWeight (1 / 2), realPowerWeight (-1 / 2)]
    IsMultilinearExponentTuple p q 4 ∧
      IsMultilinearMuckenhoupt (volume : Measure ℝ) p q 4 w := by
  intro p q w
  have hr : multilinearHarmonicExp p = 2 := by
    rw [multilinearHarmonicExp_def, Fin.sum_univ_two]; norm_num [p]
  have hpq : IsMultilinearExponentTuple p q 4 := by
    rw [isMultilinearExponentTuple_iff, hr]
    refine ⟨by norm_num, by norm_num, fun j ↦ ?_, by norm_num⟩
    fin_cases j <;> norm_num [p, q]
  refine ⟨hpq, isMultilinearMuckenhoupt_iff.mpr ⟨fun j ↦ ?_, ?_⟩⟩
  · fin_cases j <;>
      exact ⟨(measurable_realPowerWeight _).aemeasurable, ae_pos_lt_top_realPowerWeight_local _⟩
  · have hA2 : IsMuckenhouptWeight (volume : Measure ℝ) 2 (realPowerWeight (1 / 2)) :=
      isMuckenhouptWeight_realPowerWeight one_lt_two (by norm_num) (by norm_num)
    have hσ0_ae : multilinearSigmaZero p 4 w =ᵐ[volume] fun _ : ℝ ↦ (1 : ℝ≥0∞) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
      have hx0 : 0 < ‖x‖ₑ := pos_iff_ne_zero.mpr (eNorm_ne_zero.mpr hx)
      rw [multilinearSigmaZero_apply, multilinearWeight_apply, Fin.prod_univ_two]
      simp only [p, w, Matrix.cons_val_zero, Matrix.cons_val_one, realPowerWeight_apply,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ hx0.ne' eNorm_ne_top]
      norm_num
    have hσc0 : multilinearSigmaCoord p q w 0 =
        fun y ↦ realPowerWeight (1 / 2) y ^ (-(1 / ((2 : ℝ) - 1))) := by
      ext y
      simp only [multilinearSigmaCoord_apply, p, q, w, Matrix.cons_val_zero, realPowerWeight_apply,
        ← ENNReal.rpow_mul]
      norm_num
    have hσc1 : multilinearSigmaCoord p q w 1 = realPowerWeight (1 / 2) := by
      ext y
      simp only [multilinearSigmaCoord_apply, p, q, w, Matrix.cons_val_one, Matrix.cons_val_zero,
        realPowerWeight_apply]
      rw [← ENNReal.rpow_mul]; norm_num
    have hle : multilinearMuckenhouptConst (volume : Measure ℝ) p q 4 w ≤
        muckenhouptConst (volume : Measure ℝ) 2 (realPowerWeight (1 / 2)) ^ (1 / 4 : ℝ) := by
      refine multilinearMuckenhouptConst_le_iff.mpr fun x ρ hρ ↦ ?_
      rw [Fin.prod_univ_two, laverage_congr (ae_restrict_of_ae hσ0_ae), hσc0, hσc1, hr]
      have havg1 : ⨍⁻ _ in ball x ρ, (1 : ℝ≥0∞) ∂volume = 1 := by
        rw [setLAverage_eq, setLIntegral_one, Real.volume_ball,
          ENNReal.div_self (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top]
      rw [havg1, ENNReal.one_rpow, one_mul]
      simp only [p, q, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (2 : ℝ)⁻¹ - 4⁻¹ = 1 / 4 by norm_num,
        ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [mul_comm]
      simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
        mul_rpow_setLAverage_le_muckenhouptConst (volume : Measure ℝ) 2
          (realPowerWeight (1 / 2)) x hρ
    exact hle.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA2.2.2.ne)

/-- Negative witness on `ℝ`: for every admissible multilinear exponent tuple `(p, q, rMax)`,
there exists a tuple of measurable, almost-everywhere positive and finite weights on `ℝ` that
does not belong to $A_{\vec{p}, \vec{q}}(\mathrm{d}x)$. -/
theorem exists_not_isMultilinearMuckenhoupt_real {m : ℕ} {p q : Fin m → ℝ} {rMax : ℝ}
    (hpq : IsMultilinearExponentTuple p q rMax) :
    ∃ w : Fin m → ℝ → ℝ≥0∞,
      (∀ j : Fin m, AEMeasurable (w j) volume ∧ ∀ᵐ x ∂(volume : Measure ℝ), 0 < w j x ∧ w j x < ∞) ∧
        ¬ IsMultilinearMuckenhoupt (volume : Measure ℝ) p q rMax w := by
  let w : Fin m → ℝ → ℝ≥0∞ := fun j ↦ realPowerWeight ((p j - q j) / q j)
  refine ⟨w, fun j ↦ ⟨(measurable_realPowerWeight _).aemeasurable,
    ae_pos_lt_top_realPowerWeight_local _⟩, fun hw ↦ ?_⟩
  let j₀ : Fin m := ⟨0, hpq.pos_m⟩
  have hwt := hw.isMuckenhouptWeight_sigmaCoord hpq j₀
  have hσ_eq : multilinearSigmaCoord p q w j₀ = realPowerWeight (-1) := by
    ext x
    have hq0 : 0 < q j₀ := hpq.pos_q j₀
    have hdiff : 0 < p j₀ - q j₀ := sub_pos.mpr (hpq.q_lt_p j₀)
    simp only [multilinearSigmaCoord_apply, w, realPowerWeight_apply, ← ENNReal.rpow_mul]
    congr 1; field_simp [hq0.ne', hdiff.ne']
  rw [hσ_eq] at hwt
  exact not_isMuckenhouptWeight_realPowerWeight_of_le_neg_one (hpq.one_lt_inv_alphaCoord j₀)
    le_rfl hwt

end RealWitnesses

end MeasureTheory

end
