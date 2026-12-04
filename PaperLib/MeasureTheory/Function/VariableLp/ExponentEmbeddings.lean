/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Measure.Atomless
public import PaperLib.MeasureTheory.Function.VariableLp.Completeness
public import PaperLib.MeasureTheory.Function.VariableLp.Defs
public import PaperLib.MeasureTheory.Function.VariableLp.HolderInclusions

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Defect-Integrability Criteria for Atomless Variable Lebesgue and Nakano Spaces

Exact necessity-and-sufficiency characterizations of set-theoretic inclusions between variable
Lebesgue spaces on atomless measure spaces and Nakano sequence spaces:

1. **Atomless defect-integrability characterization**:
   `PaperLib.MeasureTheory.forall_memVariableLp_imp_iff_ae_le_and_exists_lintegral_lt_top`,
   `PaperLib.MeasureTheory.forall_memVariableLp_imp_iff_ae_le_and_exists_one_lt_lintegral_lt_top`,
   finite-measure specialization
   `PaperLib.MeasureTheory.forall_memVariableLp_imp_iff_ae_le`, and
   `PaperLib.MeasureTheory.forall_memVariableLp_iff_ae_eq`.
2. **Nakano sequence space summability criteria**:
   `PaperLib.MeasureTheory.forall_memNakanoSeq_imp_iff`,
   `PaperLib.MeasureTheory.forall_memNakanoSeq_iff`,
   `PaperLib.MeasureTheory.forall_memNakanoSeq_iff_exists_pos`, and
   `PaperLib.MeasureTheory.NakanoSeq.inclusionCLM`.
3. **Concrete non-vacuity witnesses**:
   `PaperLib.MeasureTheory.exists_infinite_atomless_defect_inclusion`,
   `PaperLib.MeasureTheory.exists_nonconst_nakanoSeq_inclusionCLM`.

## Main declarations

* `PaperLib.MeasureTheory.forall_memVariableLp_imp_iff_ae_le_and_exists_lintegral_lt_top`
* `PaperLib.MeasureTheory.forall_memVariableLp_imp_iff_ae_le_and_exists_one_lt_lintegral_lt_top`
* `PaperLib.MeasureTheory.forall_memVariableLp_imp_iff_ae_le`
* `PaperLib.MeasureTheory.forall_memVariableLp_iff_ae_eq`
* `PaperLib.MeasureTheory.forall_memNakanoSeq_imp_iff`,
  `PaperLib.MeasureTheory.forall_memNakanoSeq_iff`
* `PaperLib.MeasureTheory.forall_memNakanoSeq_iff_exists_pos`,
  `PaperLib.MeasureTheory.NakanoSeq.inclusionCLM`
* `PaperLib.MeasureTheory.exists_infinite_atomless_defect_inclusion`
* `PaperLib.MeasureTheory.exists_nonconst_nakanoSeq_inclusionCLM`
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### 1. Atomless Defect-Integrability Characterization -/

section DefectIntegrability

private lemma aestronglyMeasurable_tsum_indicator {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → Set α} (hFm : ∀ k, MeasurableSet (F k))
    (hF : Pairwise fun i j ↦ Disjoint (F i) (F j)) {g : ℕ → α → ℝ}
    (hg : ∀ k, Measurable (g k)) :
    AEStronglyMeasurable (fun t ↦ ∑' k : ℕ, (F k).indicator (g k) t) μ := by
  have htend : ∀ t, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (F k).indicator (g k) t)
      atTop (𝓝 (∑' k : ℕ, (F k).indicator (g k) t)) := fun t ↦ by
    by_cases ht : t ∈ ⋃ k, F k
    · obtain ⟨k, hk⟩ := mem_iUnion.mp ht
      have heq : (∑' j : ℕ, (F j).indicator (g j) t) = g k t := by
        have hterm : ∀ j : ℕ, (F j).indicator (g j) t = if j = k then g k t else 0 := fun j ↦ by
          by_cases hjk : j = k
          · subst hjk; simp [hk]
          · simp [show t ∉ F j from fun hjt ↦ (hF hjk).le_bot ⟨hjt, hk⟩, hjk]
        simp only [hterm, tsum_ite_eq]
      rw [heq]
      refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro j _ hjk; simp [show t ∉ F j from fun hjt ↦ (hF hjk).le_bot ⟨hjt, hk⟩]
      · intro hkN; exact absurd (Finset.mem_range.mpr hN) hkN
    · have h0 : ∀ k, (F k).indicator (g k) t = 0 := fun k ↦ by
        simp [show t ∉ F k from fun hkt ↦ ht (mem_iUnion.mpr ⟨k, hkt⟩)]
      simp only [h0, tsum_zero]
      exact tendsto_const_nhds.congr fun N ↦ (Finset.sum_const_zero (s := Finset.range N)).symm
  exact (measurable_of_tendsto_metrizable (fun N ↦
    Finset.measurable_sum _ fun k _ ↦ (hg k).indicator (hFm k))
    (tendsto_pi_nhds.mpr htend)).aestronglyMeasurable

private lemma exists_disjoint_half_pow_subsets {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsAtomless μ] {E₀ : Set α} (hE₀ : MeasurableSet E₀) (hfin : μ E₀ < ∞) :
    ∃ A : ℕ → Set α, (∀ k, MeasurableSet (A k)) ∧ (∀ k, A k ⊆ E₀) ∧
      (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧
      ∀ k, μ (A k) = ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) * μ E₀ := by
  have hgeom_sum : ∀ n : ℕ,
      ∑ j ∈ Finset.range n, ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) * μ E₀ + ((2 : ℝ≥0∞)⁻¹) ^ n * μ E₀ =
        μ E₀ := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, add_assoc]
        have hhalf : ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) * μ E₀ + ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) * μ E₀ =
            ((2 : ℝ≥0∞)⁻¹) ^ k * μ E₀ := by
          rw [← add_mul, ← two_mul, pow_succ', ← mul_assoc,
            ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        rw [hhalf, ih]
  let St : Type _ := {U : Set α // MeasurableSet U ∧ U ⊆ E₀ ∧ μ U ≤ μ E₀}
  let step : ∀ (k : ℕ) (U : St),
      μ U.1 ≤ ∑ j ∈ Finset.range k, ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) * μ E₀ →
        {B : Set α // MeasurableSet B ∧ B ⊆ E₀ \ U.1 ∧
          μ B = ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) * μ E₀} := fun k U hU ↦ by
    have hrem_ge : ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) * μ E₀ ≤ μ (E₀ \ U.1) := by
      have hU_fin : μ U.1 ≠ ∞ := (U.2.2.2.trans_lt hfin).ne
      rw [measure_sdiff U.2.2.1 U.2.1.nullMeasurableSet hU_fin]
      have hsum_le : ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) * μ E₀ + μ U.1 ≤ μ E₀ := by
        calc ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) * μ E₀ + μ U.1
            ≤ ((2 : ℝ≥0∞)⁻¹) ^ k * μ E₀ +
                ∑ j ∈ Finset.range k, ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) * μ E₀ := by
                refine add_le_add ?_ hU
                rw [pow_succ', mul_assoc]
                exact mul_le_of_le_one_left zero_le (by norm_num)
          _ = μ E₀ := by rw [add_comm]; exact hgeom_sum k
      exact ENNReal.le_sub_of_add_le_right hU_fin hsum_le
    exact Classical.indefiniteDescription _
      (IsAtomless.exists_subset_measure_eq (hE₀.diff U.2.1) hrem_ge)
  let seq : ∀ n : ℕ, {A : Fin n → Set α // (∀ j, MeasurableSet (A j)) ∧ (∀ j, A j ⊆ E₀) ∧
      (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧
      ∀ j, μ (A j) = ((2 : ℝ≥0∞)⁻¹) ^ (j.1 + 1) * μ E₀} := by
    intro n
    induction n with
    | zero => exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
        fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
    | succ k ih =>
        let U : Set α := ⋃ j : Fin k, ih.1 j
        have hUm : MeasurableSet U := MeasurableSet.iUnion fun j ↦ ih.2.1 j
        have hUsub : U ⊆ E₀ := iUnion_subset fun j ↦ ih.2.2.1 j
        have hU_le : μ U ≤ ∑ j ∈ Finset.range k, ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) * μ E₀ := by
          rw [measure_iUnion ih.2.2.2.1 fun j ↦ ih.2.1 j, tsum_fintype,
            ← Fin.sum_univ_eq_sum_range (fun j ↦ ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) * μ E₀)]
          exact Finset.sum_le_sum fun j _ ↦ (ih.2.2.2.2 j).le
        let Bk := step k ⟨U, hUm, hUsub, measure_mono hUsub⟩ hU_le
        refine ⟨Fin.snoc ih.1 Bk.1, ?_, ?_, ?_, ?_⟩
        · intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;>
            [simpa using Bk.2.1; simpa using ih.2.1 i]
        · intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simpa using Bk.2.2.1.trans sdiff_subset
          · simpa using ih.2.2.1 i
        · intro i j hij
          refine Fin.lastCases (fun hij' ↦ ?_) (fun i' hij' ↦ ?_) i hij <;>
            refine Fin.lastCases (fun hij'' ↦ ?_) (fun j' hij'' ↦ ?_) j hij'
          · exact (hij'' rfl).elim
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact (disjoint_sdiff_right.mono (subset_iUnion _ j') Bk.2.2.1).symm
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact disjoint_sdiff_right.mono (subset_iUnion _ i') Bk.2.2.1
          · simp only [Fin.snoc_castSucc]
            exact ih.2.2.2.1 (fun heq ↦ hij'' (congrArg Fin.castSucc heq))
        · intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;>
            [simp [Bk.2.2.2]; simpa using ih.2.2.2.2 i]
  refine ⟨fun k ↦ (seq (k + 1)).1 (Fin.last k),
    fun k ↦ (seq (k + 1)).2.1 _, fun k ↦ (seq (k + 1)).2.2.1 _, ?_,
    fun k ↦ by simpa using (seq (k + 1)).2.2.2.2 (Fin.last k)⟩
  have hcompat : ∀ (m n : ℕ) (hmn : m ≤ n) (i : Fin m),
      (seq n).1 (Fin.castLE hmn i) = (seq m).1 i := by
    intro m n hmn
    induction hmn with
    | refl => intro i; rfl
    | @step n hmn ih =>
        intro i
        change (seq (n + 1)).1 (Fin.castSucc (Fin.castLE hmn i)) = (seq m).1 i
        rw [show (seq (n + 1)).1 = Fin.snoc (seq n).1 _ from rfl, Fin.snoc_castSucc]
        exact ih i
  refine Pairwise.of_lt fun i j hij ↦ ?_
  have hi_eq : (seq (j + 1)).1 (Fin.castLE (Nat.succ_le_succ hij.le) (Fin.last i)) =
      (seq (i + 1)).1 (Fin.last i) :=
    hcompat (i + 1) (j + 1) (Nat.succ_le_succ hij.le) (Fin.last i)
  change Disjoint ((seq (i + 1)).1 (Fin.last i)) ((seq (j + 1)).1 (Fin.last j))
  rw [← hi_eq]
  exact (seq (j + 1)).2.2.2.1 (Fin.ne_of_lt (show Fin.castLE (Nat.succ_le_succ hij.le)
    (Fin.last i) < Fin.last j from by simpa [Fin.lt_def] using hij))

private lemma two_pow_mul_rpow_le_div_rpow {lam r p q : ℝ} {k : ℕ}
    (hlam0 : 0 < lam) (hr0 : 0 < r) (hq1 : 1 ≤ q) (hlt : q < p)
    (hK : lam * r ≤ (2 : ℝ)⁻¹ ^ (k + 2)) :
    (2 : ℝ) ^ (k + 2) * lam ^ (p * q / (p - q)) ≤ (lam ^ (q / (p - q)) / r) ^ q := by
  have hsub_ne : p - q ≠ 0 := (sub_pos.mpr hlt).ne'
  have hq0 : 0 ≤ q := zero_le_one.trans hq1
  rw [Real.div_rpow (Real.rpow_nonneg hlam0.le _) hr0.le, ← Real.rpow_mul hlam0.le,
    div_eq_mul_inv _ (r ^ q), ← Real.inv_rpow hr0.le]
  have hsplit_exp : (q / (p - q)) * q = p * q / (p - q) - q := by field_simp [hsub_ne]; ring
  rw [hsplit_exp, Real.rpow_sub hlam0, div_eq_mul_inv (lam ^ (p * q / (p - q))),
    ← Real.inv_rpow hlam0.le]
  have hinv_ge : (2 : ℝ) ^ (k + 2) ≤ (lam * r)⁻¹ := by
    rw [← one_div, le_div_iff₀ (mul_pos hlam0 hr0)]
    calc (2 : ℝ) ^ (k + 2) * (lam * r) ≤ (2 : ℝ) ^ (k + 2) * (2 : ℝ)⁻¹ ^ (k + 2) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have hpow_ge : (2 : ℝ) ^ (k + 2) ≤ (lam * r)⁻¹ ^ q :=
    calc (2 : ℝ) ^ (k + 2) = ((2 : ℝ) ^ (k + 2)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((2 : ℝ) ^ (k + 2)) ^ q := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) hq1
      _ ≤ (lam * r)⁻¹ ^ q := Real.rpow_le_rpow (by positivity) hinv_ge hq0
  calc (2 : ℝ) ^ (k + 2) * lam ^ (p * q / (p - q))
      ≤ (lam * r)⁻¹ ^ q * lam ^ (p * q / (p - q)) :=
          mul_le_mul_of_nonneg_right hpow_ge (Real.rpow_nonneg hlam0.le _)
    _ = (lam ^ (p * q / (p - q)) * lam⁻¹ ^ q) * r⁻¹ ^ q := by
          rw [mul_inv, Real.mul_rpow (inv_nonneg.mpr hlam0.le) (inv_nonneg.mpr hr0.le)]; ring

private lemma exists_rat_interval_of_measure_lt_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : α → ℝ} [IsExponent p]
    (hpos : 0 < μ {t | p t < q t}) :
    ∃ (a b : ℚ), 1 ≤ (a : ℝ) ∧ (a : ℝ) < b ∧
      0 < μ {t | p t ≤ a ∧ (b : ℝ) ≤ q t} := by
  have hcov : {t | p t < q t} =
      ⋃ (pq : {ab : ℚ × ℚ // (1 : ℚ) ≤ ab.1 ∧ ab.1 < ab.2}),
        {t | p t ≤ pq.1.1 ∧ (pq.1.2 : ℝ) ≤ q t} := by
    ext t
    simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists]
    constructor
    · intro hlt
      obtain ⟨b, hpb, hbq⟩ := exists_rat_btwn hlt
      obtain ⟨a, hpa, hab⟩ := exists_rat_btwn hpb
      have ha1 : (1 : ℚ) ≤ a := by exact_mod_cast (IsExponent.one_le t).trans hpa.le
      exact ⟨(a, b), ⟨ha1, Rat.cast_lt.mp hab⟩, hpa.le, hbq.le⟩
    · rintro ⟨⟨a, b⟩, ⟨_, hab⟩, hpa, hbq⟩
      exact hpa.trans_lt ((Rat.cast_lt.mpr hab).trans_le hbq)
  by_contra hno
  push Not at hno
  have hnull : μ {t | p t < q t} = 0 := by
    rw [hcov, measure_iUnion_null_iff]
    rintro ⟨⟨a, b⟩, ha1, hab⟩
    exact nonpos_iff_eq_zero.mp
      (hno a b (by exact_mod_cast ha1) (by exact_mod_cast hab))
  exact hpos.ne' hnull

private lemma not_memVariableLp_of_measure_lt_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsAtomless μ] {p q : α → ℝ} [IsExponent p] [IsExponent q]
    (hpos : 0 < μ {t | p t < q t}) :
    ¬ ∀ f : α → ℝ, MemVarLp p f μ → MemVarLp q f μ := by
  intro hsub
  obtain ⟨a, b, ha1, hab, hE_pos⟩ := exists_rat_interval_of_measure_lt_pos hpos
  let E : Set α := {t | p t ≤ a ∧ (b : ℝ) ≤ q t}
  have hE_meas : MeasurableSet E :=
    (measurableSet_le IsExponent.measurable measurable_const).inter
      (measurableSet_le measurable_const IsExponent.measurable)
  obtain ⟨E₀, hE₀_meas, hE₀_sub, hE₀_pos, hE₀_fin⟩ :=
    IsSemifinite.exists_pos_lt_top hE_meas hE_pos
  have hE₀_pos_val : 0 < (μ E₀).toReal := ENNReal.toReal_pos hE₀_pos.ne' hE₀_fin.ne
  obtain ⟨A, hAm, hAsub, hAdisj, hAeq⟩ := exists_disjoint_half_pow_subsets hE₀_meas hE₀_fin
  let μA : ℕ → ℝ := fun k ↦ (μ (A k)).toReal
  have hμA_eq : ∀ k, μA k = (1 / 2 : ℝ) ^ (k + 1) * (μ E₀).toReal := fun k ↦ by
    dsimp [μA]
    rw [hAeq k, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    simp [one_div]
  have hμA_pos : ∀ k, 0 < μA k := fun k ↦ by rw [hμA_eq k]; positivity
  let c : ℕ → ℝ := fun k ↦ (((((k : ℝ) + 1) ^ 2)⁻¹) / μA k) ^ (1 / (a : ℝ))
  have ha0 : (0 : ℝ) < a := zero_lt_one.trans_le ha1
  have hc_pos : ∀ k, 0 < c k := fun k ↦ Real.rpow_pos_of_pos (div_pos (by positivity) (hμA_pos k)) _
  let f : α → ℝ := fun t ↦ ∑' k : ℕ, (A k).indicator (fun _ ↦ c k) t
  have hf_eq_on : ∀ (k : ℕ) {t : α}, t ∈ A k → f t = c k := fun k {t} ht ↦ by
    have hterm : ∀ j : ℕ, (A j).indicator (fun _ ↦ c j) t = if j = k then c k else 0 := by
      intro j
      by_cases hjk : j = k
      · subst hjk; simp [ht]
      · have hnot : t ∉ A j := fun hjt ↦ (hAdisj hjk).le_bot ⟨hjt, ht⟩
        simp [hjk, hnot]
    simp only [f, hterm, tsum_ite_eq]
  have hf_eq_zero : ∀ {t : α}, t ∉ ⋃ k, A k → f t = 0 := fun {t} ht ↦ by
    have hterm : ∀ k : ℕ, (A k).indicator (fun _ ↦ c k) t = 0 := fun k ↦ by
      have hnot : t ∉ A k := fun hkt ↦ ht (mem_iUnion.mpr ⟨k, hkt⟩)
      simp [hnot]
    simp [f, hterm]
  have hf_meas : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_tsum_indicator hAm hAdisj fun _ ↦ measurable_const
  have hpow_c : ∀ k : ℕ, (c k) ^ (a : ℝ) * μA k = (((k : ℝ) + 1) ^ 2)⁻¹ := fun k ↦ by
    dsimp [c]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ha0.ne', Real.rpow_one,
      div_mul_cancel₀ _ (hμA_pos k).ne']
  have hc_tend : Tendsto c atTop atTop := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
      have hexp : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
        have hlo := isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt 2
          (r₁ := (1 / 2 : ℝ)) (r₂ := (3 / 4 : ℝ)) (by norm_num)
        have h34 : Tendsto (fun k : ℕ ↦ (3 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_iff.mpr (by norm_num)
        have hmain := hlo.tendsto_zero_of_tendsto h34
        have hshift : Tendsto (fun k : ℕ ↦ (k + 1 : ℕ) ^ 2 * (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
          hmain.comp (tendsto_add_atTop_nat 1)
        exact hshift.congr fun k ↦ by push_cast; ring
      exact hexp.congr fun k ↦ by ring
    have hbase : Tendsto (fun k : ℕ ↦ (((((k : ℝ) + 1) ^ 2)⁻¹) / μA k)) atTop atTop := by
      have hpos_ev : ∀ k : ℕ, 0 < (1 / 2 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) ^ 2 * (μ E₀).toReal :=
        fun k ↦ by positivity
      have heq : (fun k : ℕ ↦ (((((k : ℝ) + 1) ^ 2)⁻¹) / μA k)) =
          fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) ^ 2 * (μ E₀).toReal)⁻¹ := by
        ext k; rw [hμA_eq k]; field_simp
      rw [heq]
      exact Tendsto.inv_tendsto_nhdsGT_zero <| tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using hinv.mul_const (μ E₀).toReal, Eventually.of_forall hpos_ev⟩
    exact (tendsto_rpow_atTop (one_div_pos.mpr ha0)).comp hbase
  obtain ⟨K₀, hK₀⟩ := (hc_tend.eventually (Filter.Ici_mem_atTop (1 : ℝ))).exists_forall_of_atTop
  have hf_mod : eVarLpModular p f μ < ∞ := by
    rw [eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg]
    have hU_meas : MeasurableSet (⋃ k, A k) := MeasurableSet.iUnion hAm
    have hsupp : ∫⁻ t, ENNReal.ofReal (|f t| ^ p t) ∂μ =
        ∑' k : ℕ, ∫⁻ t in A k, ENNReal.ofReal (|f t| ^ p t) ∂μ := by
      have hcongr : (fun t ↦ ENNReal.ofReal (|f t| ^ p t)) =
          (⋃ k, A k).indicator fun t ↦ ENNReal.ofReal (|f t| ^ p t) := by
        ext t
        by_cases ht : t ∈ ⋃ k, A k
        · simp [ht]
        · simp [ht, hf_eq_zero ht, Real.zero_rpow (IsExponent.ne_zero t)]
      rw [hcongr, lintegral_indicator hU_meas, lintegral_iUnion hAm hAdisj]
      refine tsum_congr fun k ↦ lintegral_congr_ae ((ae_restrict_mem (hAm k)).mono fun t ht ↦ ?_)
      simp [mem_iUnion.mpr ⟨k, ht⟩]
    rw [hsupp]
    have hterm_le : ∀ k : ℕ, ∫⁻ t in A k, ENNReal.ofReal (|f t| ^ p t) ∂μ ≤
        ENNReal.ofReal
          (if k < K₀ then (c k) ^ (a : ℝ) * μA k + μA k else (((k : ℝ) + 1) ^ 2)⁻¹) := by
      intro k
      have hk_ae : ∀ᵐ t ∂(μ.restrict (A k)),
          ENNReal.ofReal (|f t| ^ p t) ≤
            ENNReal.ofReal (if k < K₀ then (c k) ^ (a : ℝ) + 1 else (c k) ^ (a : ℝ)) := by
        filter_upwards [ae_restrict_mem (hAm k)] with t ht
        rw [hf_eq_on k ht, abs_of_pos (hc_pos k)]
        have hpa : p t ≤ (a : ℝ) := (hE₀_sub (hAsub k ht)).1
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hk : k < K₀
        · simp only [hk, ↓reduceIte]
          rcases le_total (c k) 1 with hc1 | hc1
          · exact (Real.rpow_le_one (hc_pos k).le hc1 (IsExponent.nonneg t)).trans
              (le_add_of_nonneg_left (by positivity))
          · exact (Real.rpow_le_rpow_of_exponent_le hc1 hpa).trans
              (le_add_of_nonneg_right zero_le_one)
        · simp only [hk, ↓reduceIte]
          have hc1 : 1 ≤ c k := hK₀ k (not_lt.mp hk)
          exact Real.rpow_le_rpow_of_exponent_le hc1 hpa
      refine (lintegral_mono_ae hk_ae).trans ?_
      rw [lintegral_const, Measure.restrict_apply_univ]
      have hμ_fin : μ (A k) ≠ ∞ := ((measure_mono (hAsub k)).trans_lt hE₀_fin).ne
      rw [← ENNReal.ofReal_toReal hμ_fin, ← ENNReal.ofReal_mul (by split_ifs <;> positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      change _ * μA k ≤ _
      by_cases hk : k < K₀
      · simp only [hk, ↓reduceIte]; linarith
      · simp only [hk, ↓reduceIte]; rw [hpow_c k]
    have hsum_real : Summable (fun k : ℕ ↦
        if k < K₀ then (c k) ^ (a : ℝ) * μA k + μA k else (((k : ℝ) + 1) ^ 2)⁻¹) := by
      have hbase : Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹) := by
        have h : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
          Real.summable_one_div_nat_pow.mpr (by norm_num)
        exact ((summable_nat_add_iff 1).mpr h).congr fun n ↦ by push_cast; ring
      exact hbase.congr_cofinite (Filter.eventually_cofinite.mpr
        ((Set.finite_lt_nat K₀).subset fun k hk ↦ by
          simpa using not_imp_not.mp (fun hnot ↦ by simp [hnot]) hk))
    exact (tsum_le_tsum hterm_le).trans_lt hsum_real.tsum_ofReal_lt_top
  have hf_mem : MemVarLp p f μ :=
    memVarLp_iff_exists_modular_lt_top.mpr ⟨hf_meas, 1, zero_lt_one, by simpa using hf_mod⟩
  obtain ⟨_, r, hr0, hmod_q⟩ := memVarLp_iff_exists_modular_lt_top.mp (hsub f hf_mem)
  have hdiv_tend : Tendsto (fun k : ℕ ↦ (c k / r) ^ (b : ℝ) * μA k) atTop atTop := by
    have hba : (0 : ℝ) < (b : ℝ) / a - 1 := sub_pos.mpr ((one_lt_div ha0).mpr hab)
    have hpow_form : (fun k : ℕ ↦ (c k / r) ^ (b : ℝ) * μA k) =
        fun k : ℕ ↦ (r ^ (-(b : ℝ)) * (μ E₀).toReal ^ (1 - (b : ℝ) / a)) *
          (((2 : ℝ) ^ (k + 1)) ^ ((b : ℝ) / a - 1) / ((k : ℝ) + 1) ^ (2 * (b : ℝ) / a)) := by
      ext k
      have hc_eq : (c k) ^ (b : ℝ) = (((((k : ℝ) + 1) ^ 2)⁻¹) / μA k) ^ ((b : ℝ) / a) := by
        dsimp [c]; rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div]
      have hμ_comb : μA k / (μA k) ^ ((b : ℝ) / a) = (μA k) ^ (1 - (b : ℝ) / a) := by
        calc μA k / (μA k) ^ ((b : ℝ) / a)
            = (μA k) ^ (1 : ℝ) / (μA k) ^ ((b : ℝ) / a) := by rw [Real.rpow_one]
          _ = (μA k) ^ (1 - (b : ℝ) / a) := (Real.rpow_sub (hμA_pos k) 1 _).symm
      have hμ_comb2 : (μA k) ^ (1 - (b : ℝ) / a) =
          (μ E₀).toReal ^ (1 - (b : ℝ) / a) * ((2 : ℝ) ^ (k + 1)) ^ ((b : ℝ) / a - 1) := by
        rw [hμA_eq k, Real.mul_rpow (by positivity) hE₀_pos_val.le, mul_comm]
        congr 1
        rw [one_div, ← Real.rpow_natCast ((2 : ℝ)⁻¹) (k + 1), ← Real.rpow_mul (by positivity),
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by positivity)]
        congr 1; ring
      have hden_eq : ((((k : ℝ) + 1) ^ 2)⁻¹) ^ ((b : ℝ) / a) =
          (((k : ℝ) + 1) ^ (2 * (b : ℝ) / a))⁻¹ := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast ((k : ℝ) + 1) 2,
          ← Real.rpow_mul (by positivity)]
        congr 2; push_cast; ring
      rw [Real.div_rpow (hc_pos k).le hr0.le, div_eq_mul_inv, ← Real.rpow_neg hr0.le,
        hc_eq, Real.div_rpow (by positivity) (hμA_pos k).le]
      calc (((((k : ℝ) + 1) ^ 2)⁻¹) ^ ((b : ℝ) / a) * ((μA k) ^ ((b : ℝ) / a))⁻¹) *
              r ^ (-(b : ℝ)) * μA k
          = r ^ (-(b : ℝ)) * (((((k : ℝ) + 1) ^ 2)⁻¹) ^ ((b : ℝ) / a) *
              (μA k / (μA k) ^ ((b : ℝ) / a))) := by ring
        _ = (r ^ (-(b : ℝ)) * (μ E₀).toReal ^ (1 - (b : ℝ) / a)) *
              (((2 : ℝ) ^ (k + 1)) ^ ((b : ℝ) / a - 1) /
                ((k : ℝ) + 1) ^ (2 * (b : ℝ) / a)) := by
              rw [hμ_comb, hμ_comb2, hden_eq, div_eq_mul_inv]; ring
    rw [hpow_form]
    refine Tendsto.const_mul_atTop (by positivity) ?_
    have hexp_tend : Tendsto (fun k : ℕ ↦
        ((k : ℝ) + 1) ^ (2 * (b : ℝ) / a) *
          Real.exp (-(((b : ℝ) / a - 1) * Real.log 2) * ((k : ℝ) + 1)))
        atTop (𝓝 0) :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * (b : ℝ) / a)
        (((b : ℝ) / a - 1) * Real.log 2) (mul_pos hba (Real.log_pos one_lt_two))).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hpos_ev : ∀ k : ℕ, 0 < ((k : ℝ) + 1) ^ (2 * (b : ℝ) / a) *
        Real.exp (-(((b : ℝ) / a - 1) * Real.log 2) * ((k : ℝ) + 1)) := fun k ↦ by positivity
    have heq_exp : (fun k : ℕ ↦
        ((2 : ℝ) ^ (k + 1)) ^ ((b : ℝ) / a - 1) / ((k : ℝ) + 1) ^ (2 * (b : ℝ) / a)) =
        fun k : ℕ ↦ (((k : ℝ) + 1) ^ (2 * (b : ℝ) / a) *
          Real.exp (-(((b : ℝ) / a - 1) * Real.log 2) * ((k : ℝ) + 1)))⁻¹ := by
      ext k
      have h2eq : ((2 : ℝ) ^ (k + 1)) ^ ((b : ℝ) / a - 1) =
          (Real.exp (-(((b : ℝ) / a - 1) * Real.log 2) * ((k : ℝ) + 1)))⁻¹ := by
        rw [← Real.exp_neg, ← Real.rpow_natCast (2 : ℝ) (k + 1), Real.rpow_def_of_pos zero_lt_two,
          ← Real.exp_mul]
        congr 1; push_cast; ring
      rw [h2eq, div_eq_mul_inv, mul_inv, mul_comm]
    rw [heq_exp]
    exact Tendsto.inv_tendsto_nhdsGT_zero <|
      tendsto_nhdsWithin_iff.mpr ⟨hexp_tend, Eventually.of_forall hpos_ev⟩
  obtain ⟨K₁, hK₁⟩ :=
    ((hc_tend.atTop_div_const hr0).eventually (Filter.Ici_mem_atTop (1 : ℝ))).exists_forall_of_atTop
  obtain ⟨K₂, hK₂⟩ := (hdiv_tend.eventually (Filter.Ici_mem_atTop (1 : ℝ))).exists_forall_of_atTop
  let K : ℕ := max K₁ K₂
  have hterm_ge : ∀ k ≥ K, 1 ≤ ∫⁻ t in A k, ENNReal.ofReal (|f t / r| ^ q t) ∂μ := fun k hk ↦ by
    have hk_ae : ∀ᵐ t ∂(μ.restrict (A k)),
        ENNReal.ofReal ((c k / r) ^ (b : ℝ)) ≤ ENNReal.ofReal (|f t / r| ^ q t) := by
      filter_upwards [ae_restrict_mem (hAm k)] with t ht
      rw [hf_eq_on k ht, abs_div, abs_of_pos (hc_pos k), abs_of_pos hr0]
      have h1 : 1 ≤ c k / r := hK₁ k (le_trans (le_max_left K₁ K₂) hk)
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h1 (hE₀_sub (hAsub k ht)).2)
    have hint_ge := lintegral_mono_ae hk_ae
    rw [lintegral_const, Measure.restrict_apply_univ] at hint_ge
    have hμ_fin : μ (A k) ≠ ∞ := ((measure_mono (hAsub k)).trans_lt hE₀_fin).ne
    rw [← ENNReal.ofReal_toReal hμ_fin, ← ENNReal.ofReal_mul (by positivity)] at hint_ge
    change ENNReal.ofReal ((c k / r) ^ (b : ℝ) * μA k) ≤ _ at hint_ge
    exact (ENNReal.one_le_ofReal.mpr (hK₂ k (le_trans (le_max_right K₁ K₂) hk))).trans hint_ge
  have hmod_ge : ∀ N : ℕ, (N : ℝ≥0∞) ≤ eVarLpModular q (fun t ↦ f t / r) μ := fun N ↦ by
    rw [eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg]
    let U : Set α := ⋃ k ∈ Finset.Ico K (K + N), A k
    calc (N : ℝ≥0∞)
        = ∑ _ ∈ Finset.Ico K (K + N), (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ k ∈ Finset.Ico K (K + N), ∫⁻ t in A k, ENNReal.ofReal (|f t / r| ^ q t) ∂μ :=
          Finset.sum_le_sum fun k hk ↦ hterm_ge k (Finset.mem_Ico.mp hk).1
      _ = ∫⁻ t in U, ENNReal.ofReal (|f t / r| ^ q t) ∂μ :=
          (lintegral_biUnion_finset (fun i _ j _ hij ↦ hAdisj hij) (fun k _ ↦ hAm k) _).symm
      _ ≤ ∫⁻ t, ENNReal.ofReal (|f t / r| ^ q t) ∂μ := setLIntegral_le_lintegral _ _
  have htop : eVarLpModular q (fun t ↦ f t / r) μ = ∞ :=
    eq_top_iff.mpr <| ENNReal.le_of_forall_pos_nnreal_lt fun M _ _ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (M : ℝ)
      exact ((ENNReal.coe_lt_coe.mpr (by exact_mod_cast hN)).le).trans (hmod_ge N)
  exact hmod_q.ne htop

private lemma not_memVariableLp_of_forall_lintegral_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsAtomless μ] {p q : α → ℝ} [IsExponent p] [IsExponent q]
    (hinf : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫⁻ t in {t | q t < p t}, ENNReal.ofReal (r ^ (p t * q t / (p t - q t))) ∂μ = ∞) :
    ¬ ∀ f : α → ℝ, MemVarLp p f μ → MemVarLp q f μ := by
  intro hsub
  let D : Set α := {t | q t < p t}
  have hDm : MeasurableSet D := measurableSet_lt IsExponent.measurable IsExponent.measurable
  let lam : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ (k + 1)
  have hlam0 : ∀ k, 0 < lam k := fun k ↦ by dsimp [lam]; positivity
  have hlam1 : ∀ k, lam k < 1 :=
    fun k ↦ pow_lt_one₀ (by positivity) (by norm_num) (Nat.succ_ne_zero k)
  let h : ℕ → α → ℝ≥0∞ := fun k ↦
    D.indicator fun t ↦ ENNReal.ofReal ((lam k) ^ (p t * q t / (p t - q t)))
  have hm_h : ∀ k, Measurable (h k) := fun k ↦ by
    refine Measurable.indicator ?_ hDm
    exact (measurable_const.pow ((IsExponent.measurable.mul IsExponent.measurable).div
      (IsExponent.measurable.sub IsExponent.measurable))).ennreal_ofReal
  have hanti_h : ∀ k₁ k₂, k₁ ≤ k₂ → ∀ t, h k₂ t ≤ h k₁ t := fun k₁ k₂ hk t ↦ by
    by_cases ht : t ∈ D
    · simp only [h, Set.indicator_of_mem ht]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp_nn : 0 ≤ p t * q t / (p t - q t) := by
        have hsub_pos : 0 < p t - q t := sub_pos.mpr ht
        exact div_nonneg (mul_nonneg (IsExponent.nonneg t) (IsExponent.nonneg t)) hsub_pos.le
      exact Real.rpow_le_rpow (hlam0 k₂).le
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hk 1)) hexp_nn
    · simp [h, ht]
  have hle_one : ∀ k t, h k t ≤ 1 := fun k t ↦ by
    by_cases ht : t ∈ D
    · simp only [h, Set.indicator_of_mem ht]
      refine ENNReal.ofReal_le_one.mpr ?_
      have hexp_nn : 0 ≤ p t * q t / (p t - q t) := by
        have hsub_pos : 0 < p t - q t := sub_pos.mpr ht
        exact div_nonneg (mul_nonneg (IsExponent.nonneg t) (IsExponent.nonneg t)) hsub_pos.le
      exact Real.rpow_le_one (hlam0 k).le (hlam1 k).le hexp_nn
    · simp [h, ht]
  have hstep : ∀ (k : ℕ) (U : Set α), MeasurableSet U → U ⊆ D →
      (∑ j ∈ Finset.range k, ((2 : ℝ≥0∞)⁻¹) ^ (j + 2)) ≥ ∫⁻ t in U, h k t ∂μ →
      {F : Set α // MeasurableSet F ∧ F ⊆ D \ U ∧
        ∫⁻ t in F, h k t ∂μ = ((2 : ℝ≥0∞)⁻¹) ^ (k + 2)} := fun k U hUm hUD hU_le ↦ by
    let R : Set α := D \ U
    have hRm : MeasurableSet R := hDm.diff hUm
    have hR_top : ∫⁻ t in R, h k t ∂μ = ∞ := by
      have hU_lt : ∫⁻ t in U, h k t ∂μ < ∞ :=
        hU_le.trans_lt (ENNReal.sum_lt_top.mpr fun j _ ↦ by finiteness)
      have hsplit : ∫⁻ t in D, h k t ∂μ = ∫⁻ t in U, h k t ∂μ + ∫⁻ t in R, h k t ∂μ := by
        rw [← lintegral_union hRm disjoint_sdiff_self_right, union_sdiff_cancel hUD]
      have hD_top : ∫⁻ t in D, h k t ∂μ = ∞ := by
        have h1 : ∫⁻ t in D, h k t ∂μ =
            ∫⁻ t in D, ENNReal.ofReal ((lam k) ^ (p t * q t / (p t - q t))) ∂μ :=
          setLIntegral_congr_fun hDm fun t ht ↦ by simp [h, ht]
        rw [h1]
        exact hinf (lam k) ⟨hlam0 k, hlam1 k⟩
      rw [hD_top] at hsplit
      by_contra hR_ne
      exact ENNReal.add_ne_top.mpr ⟨hU_lt.ne, hR_ne⟩ hsplit.symm
    have hex_fin : ∃ E : Set α, MeasurableSet E ∧ E ⊆ R ∧ μ E < ∞ ∧
        ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) ≤ ∫⁻ t in E, h k t ∂μ := by
      let S : ℕ → Set α := fun n ↦ R ∩ {t | ((n : ℝ≥0∞) + 1)⁻¹ ≤ h k t}
      have hSm : ∀ n, MeasurableSet (S n) := fun n ↦
        hRm.inter (measurableSet_le measurable_const (hm_h k))
      have hcov : R = ⋃ n : ℕ, S n := by
        ext t
        simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, S]
        constructor
        · intro ht
          have htD : t ∈ D := ht.1
          have hpos : 0 < h k t := by
            simp only [h, Set.indicator_of_mem htD, ENNReal.ofReal_pos]
            exact Real.rpow_pos_of_pos (hlam0 k) _
          obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr hpos.ne')
          refine ⟨n, ht, ?_⟩
          rw [← inv_inv (h k t)]
          exact ENNReal.inv_le_inv.mpr (hn.le.trans le_self_add)
        · rintro ⟨n, ht, _⟩; exact ht
      have hex_k : ∃ n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) < ∫⁻ t in S n, h k t ∂μ := by
        have hdir : Directed (· ⊆ ·) S := (monotone_nat_of_le_succ fun n t ht ↦
          ⟨ht.1, (ENNReal.inv_le_inv.mpr (by
            exact_mod_cast Nat.succ_le_succ (Nat.le_succ n))).trans ht.2⟩).directed_le
        have hsup : ∫⁻ t in R, h k t ∂μ = ⨆ n, ∫⁻ t in S n, h k t ∂μ := by
          rw [hcov]; exact setLIntegral_iUnion_of_directed (h k) hdir
        rw [hR_top] at hsup
        by_contra hno
        push Not at hno
        have hle : (∞ : ℝ≥0∞) ≤ ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) := hsup ▸ iSup_le hno
        exact hle.not_gt (by finiteness)
      obtain ⟨n, hn⟩ := hex_k
      rcases lt_or_eq_of_le (le_top : μ (S n) ≤ ∞) with hSn_fin | hSn_top
      · exact ⟨S n, hSm n, inter_subset_left, hSn_fin, hn.le⟩
      · let target : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹) ^ (k + 2)
        have hM_lt : ((n : ℝ≥0∞) + 1) * (target + 1) < ∞ := by finiteness
        obtain ⟨E, hEm, hES, hM_lt_E, hE_fin⟩ :=
          IsSemifinite.exists_lt_measure_lt_top (hSm n) hSn_top hM_lt
        refine ⟨E, hEm, hES.trans inter_subset_left, hE_fin, ?_⟩
        have hpt : ∀ᵐ t ∂(μ.restrict E), ((n : ℝ≥0∞) + 1)⁻¹ ≤ h k t :=
          (ae_restrict_mem hEm).mono fun t ht ↦ (hES ht).2
        have hint_ge := lintegral_mono_ae hpt
        rw [lintegral_const, Measure.restrict_apply_univ] at hint_ge
        have hle_M : target ≤ ((n : ℝ≥0∞) + 1)⁻¹ * (((n : ℝ≥0∞) + 1) * (target + 1)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]
          exact le_self_add
        exact hle_M.trans ((mul_le_mul_of_nonneg_left hM_lt_E.le zero_le).trans hint_ge)
    let E_wit := Classical.indefiniteDescription _ hex_fin
    let E := E_wit.1
    obtain ⟨hEm, hER, hE_fin, hE_int⟩ := E_wit.2
    let μE : Measure α := μ.restrict E
    have hμE_fin : IsFiniteMeasure μE := ⟨by simpa [μE] using hE_fin⟩
    let ν : Measure α := μE.withDensity (h k)
    have hν_univ : ν univ < ∞ := by
      rw [withDensity_apply _ MeasurableSet.univ]
      calc ∫⁻ t in univ, h k t ∂μE
          ≤ ∫⁻ _ in univ, (1 : ℝ≥0∞) ∂μE :=
              setLIntegral_mono' MeasurableSet.univ fun t _ ↦ hle_one k t
        _ = μE univ := by simp
        _ = μ E := by simp [μE]
        _ < ∞ := hE_fin
    have hν_fin : IsFiniteMeasure ν := ⟨hν_univ⟩
    have hμE_atom : IsAtomless μE := IsAtomless.restrict hEm
    have hν_atom : IsAtomless ν :=
      IsAtomless.of_absolutelyContinuous (withDensity_absolutelyContinuous μE (h k))
    have hν_E : ν E = ∫⁻ t in E, h k t ∂μ := by
      rw [withDensity_apply _ hEm, Measure.restrict_restrict hEm, inter_self]
    let F_wit := Classical.indefiniteDescription _
      (IsAtomless.exists_subset_measure_eq (μ := ν) hEm (hν_E ▸ hE_int))
    let F := F_wit.1
    obtain ⟨hFm, hFE, hνF⟩ := F_wit.2
    have hF_int : ∫⁻ t in F, h k t ∂μ = ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) := by
      rw [← hνF, withDensity_apply _ hFm, Measure.restrict_restrict hFm, inter_eq_left.mpr hFE]
    exact ⟨F, hFm, hFE.trans hER, hF_int⟩
  have hgeom_le : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((2 : ℝ≥0∞)⁻¹) ^ (j + 2) ≤ (1 / 2 : ℝ≥0∞) := by
    intro n
    have hsum : ∑ j ∈ Finset.range n, ((2 : ℝ≥0∞)⁻¹) ^ (j + 2) + ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) =
        (2 : ℝ≥0∞)⁻¹ := by
      induction n with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, add_assoc]
          have hhalf : ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) + ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) =
              ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := by
            rw [← two_mul, pow_succ', ← mul_assoc,
              ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
          rw [hhalf, ih]
    calc ∑ j ∈ Finset.range n, ((2 : ℝ≥0∞)⁻¹) ^ (j + 2)
        ≤ ∑ j ∈ Finset.range n, ((2 : ℝ≥0∞)⁻¹) ^ (j + 2) + ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) :=
            le_self_add
      _ = (2 : ℝ≥0∞)⁻¹ := hsum
      _ = 1 / 2 := by simp [one_div]
  let seq : ∀ n : ℕ, {F : Fin n → Set α // (∀ j, MeasurableSet (F j)) ∧ (∀ j, F j ⊆ D) ∧
      (Pairwise fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ j, ∫⁻ t in F j, h j.1 t ∂μ = ((2 : ℝ≥0∞)⁻¹) ^ (j.1 + 2)} := by
    intro n
    induction n with
    | zero => exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
        fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
    | succ k ih =>
        let U : Set α := ⋃ j : Fin k, ih.1 j
        have hUm : MeasurableSet U := MeasurableSet.iUnion fun j ↦ ih.2.1 j
        have hUD : U ⊆ D := iUnion_subset fun j ↦ ih.2.2.1 j
        have hU_le : ∫⁻ t in U, h k t ∂μ ≤
            ∑ j ∈ Finset.range k, ((2 : ℝ≥0∞)⁻¹) ^ (j + 2) := by
          rw [lintegral_iUnion (fun j ↦ ih.2.1 j) ih.2.2.2.1, tsum_fintype,
            ← Fin.sum_univ_eq_sum_range (fun j ↦ ((2 : ℝ≥0∞)⁻¹) ^ (j + 2))]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          calc ∫⁻ t in ih.1 j, h k t ∂μ
              ≤ ∫⁻ t in ih.1 j, h j.1 t ∂μ :=
                  setLIntegral_mono' (ih.2.1 j) fun t _ ↦ hanti_h j.1 k (Nat.le_of_lt j.2) t
            _ = ((2 : ℝ≥0∞)⁻¹) ^ (j.1 + 2) := ih.2.2.2.2 j
        let Fk := hstep k U hUm hUD hU_le
        refine ⟨Fin.snoc ih.1 Fk.1, ?_, ?_, ?_, ?_⟩
        · intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;>
            [simpa using Fk.2.1; simpa using ih.2.1 i]
        · intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simpa using Fk.2.2.1.trans sdiff_subset
          · simpa using ih.2.2.1 i
        · intro i j hij
          refine Fin.lastCases (fun hij' ↦ ?_) (fun i' hij' ↦ ?_) i hij <;>
            refine Fin.lastCases (fun hij'' ↦ ?_) (fun j' hij'' ↦ ?_) j hij'
          · exact (hij'' rfl).elim
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact (disjoint_sdiff_right.mono (subset_iUnion _ j') Fk.2.2.1).symm
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact disjoint_sdiff_right.mono (subset_iUnion _ i') Fk.2.2.1
          · simp only [Fin.snoc_castSucc]
            exact ih.2.2.2.1 (fun heq ↦ hij'' (congrArg Fin.castSucc heq))
        · intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;>
            [simp [Fk.2.2.2]; simpa using ih.2.2.2.2 i]
  let F : ℕ → Set α := fun k ↦ (seq (k + 1)).1 (Fin.last k)
  have hFm : ∀ k, MeasurableSet (F k) := fun k ↦ (seq (k + 1)).2.1 _
  have hFD : ∀ k, F k ⊆ D := fun k ↦ (seq (k + 1)).2.2.1 _
  have hF_int : ∀ k, ∫⁻ t in F k, h k t ∂μ = ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) := fun k ↦ by
    simpa using (seq (k + 1)).2.2.2.2 (Fin.last k)
  have hF_disj : (Pairwise fun i j ↦ Disjoint (F i) (F j)) := by
    have hcompat : ∀ (m n : ℕ) (hmn : m ≤ n) (i : Fin m),
        (seq n).1 (Fin.castLE hmn i) = (seq m).1 i := by
      intro m n hmn
      induction hmn with
      | refl => intro i; rfl
      | @step n hmn ih =>
          intro i
          change (seq (n + 1)).1 (Fin.castSucc (Fin.castLE hmn i)) = (seq m).1 i
          rw [show (seq (n + 1)).1 = Fin.snoc (seq n).1 _ from rfl, Fin.snoc_castSucc]
          exact ih i
    refine Pairwise.of_lt fun i j hij ↦ ?_
    have hi_eq : (seq (j + 1)).1 (Fin.castLE (Nat.succ_le_succ hij.le) (Fin.last i)) =
        (seq (i + 1)).1 (Fin.last i) :=
      hcompat (i + 1) (j + 1) (Nat.succ_le_succ hij.le) (Fin.last i)
    change Disjoint ((seq (i + 1)).1 (Fin.last i)) ((seq (j + 1)).1 (Fin.last j))
    rw [← hi_eq]
    exact (seq (j + 1)).2.2.2.1
      (Fin.ne_of_lt (show Fin.castLE _ (Fin.last i) < Fin.last j from by
        simpa [Fin.lt_def] using hij))
  let g_k : ℕ → α → ℝ := fun k t ↦ (lam k) ^ (q t / (p t - q t))
  have hm_gk : ∀ k, Measurable (g_k k) := fun k ↦
    measurable_const.pow (IsExponent.measurable.div
      (IsExponent.measurable.sub IsExponent.measurable))
  let f : α → ℝ := fun t ↦ ∑' k : ℕ, (F k).indicator (g_k k) t
  have hf_eq_on : ∀ (k : ℕ) {t : α}, t ∈ F k → f t = g_k k t := fun k {t} ht ↦ by
    have hterm : ∀ j : ℕ, (F j).indicator (g_k j) t = if j = k then g_k k t else 0 := by
      intro j
      by_cases hjk : j = k
      · subst hjk; simp [ht]
      · have hnot : t ∉ F j := fun hjt ↦ (hF_disj hjk).le_bot ⟨hjt, ht⟩
        simp [hjk, hnot]
    simp only [f, hterm, tsum_ite_eq]
  have hf_eq_zero : ∀ {t : α}, t ∉ ⋃ k, F k → f t = 0 := fun {t} ht ↦ by
    have hterm : ∀ k : ℕ, (F k).indicator (g_k k) t = 0 := fun k ↦ by
      have hnot : t ∉ F k := fun hkt ↦ ht (mem_iUnion.mpr ⟨k, hkt⟩)
      simp [hnot]
    simp [f, hterm]
  have hf_meas : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_tsum_indicator hFm hF_disj hm_gk
  have hf_mod : eVarLpModular p f μ ≤ 1 / 2 := by
    rw [eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg]
    have hU_meas : MeasurableSet (⋃ k, F k) := MeasurableSet.iUnion hFm
    have hcongr : (fun t ↦ ENNReal.ofReal (|f t| ^ p t)) =
        (⋃ k, F k).indicator fun t ↦ ENNReal.ofReal (|f t| ^ p t) := by
      ext t
      by_cases ht : t ∈ ⋃ k, F k
      · simp [ht]
      · simp [ht, hf_eq_zero ht, Real.zero_rpow (IsExponent.ne_zero t)]
    rw [hcongr, lintegral_indicator hU_meas, lintegral_iUnion hFm hF_disj]
    have hterm_eq : ∀ k : ℕ, ∫⁻ t in F k, ENNReal.ofReal (|f t| ^ p t) ∂μ =
        ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) := fun k ↦ by
      have hk_ae : ∀ᵐ t ∂(μ.restrict (F k)), ENNReal.ofReal (|f t| ^ p t) = h k t :=
        (ae_restrict_mem (hFm k)).mono fun t ht ↦ by
          have htD : t ∈ D := hFD k ht
          rw [hf_eq_on k ht]
          dsimp only [g_k, h]
          rw [Set.indicator_of_mem htD, abs_of_pos (Real.rpow_pos_of_pos (hlam0 k) _),
            ← Real.rpow_mul (hlam0 k).le]
          congr 2; ring
      rw [lintegral_congr_ae hk_ae]
      exact hF_int k
    rw [tsum_congr hterm_eq, ENNReal.tsum_eq_iSup_nat]
    exact iSup_le hgeom_le
  have hf_mem : MemVarLp p f μ :=
    memVarLp_iff_exists_modular_lt_top.mpr
      ⟨hf_meas, 1, zero_lt_one, by simpa using hf_mod.trans_lt (by norm_num)⟩
  obtain ⟨_, r, hr0, hmod_q⟩ := memVarLp_iff_exists_modular_lt_top.mp (hsub f hf_mem)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ k ≥ K, lam k * r ≤ (2 : ℝ)⁻¹ ^ (k + 2) := by
    obtain ⟨K₀, hK₀⟩ := pow_unbounded_of_one_lt r one_lt_two
    refine ⟨K₀, fun k hk ↦ ?_⟩
    have hr_le : r ≤ 2 ^ k := hK₀.le.trans (pow_le_pow_right₀ one_le_two hk)
    calc lam k * r = (4 : ℝ)⁻¹ ^ (k + 1) * r := by simp [lam, one_div]
      _ ≤ (4 : ℝ)⁻¹ ^ (k + 1) * 2 ^ k := mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (k + 2) := by
          rw [show (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ 2 by norm_num, ← pow_mul,
            show 2 * (k + 1) = (k + 2) + k by omega, pow_add, mul_assoc,
            ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]
  have hterm_ge : ∀ k ≥ K, 1 ≤ ∫⁻ t in F k, ENNReal.ofReal (|f t / r| ^ q t) ∂μ := fun k hk ↦ by
    have hk_ae : ∀ᵐ t ∂(μ.restrict (F k)),
        (2 : ℝ≥0∞) ^ (k + 2) * h k t ≤ ENNReal.ofReal (|f t / r| ^ q t) := by
      filter_upwards [ae_restrict_mem (hFm k)] with t ht
      have htD : t ∈ D := hFD k ht
      rw [hf_eq_on k ht]
      simp only [h, Set.indicator_of_mem htD, g_k]
      rw [show (2 : ℝ≥0∞) ^ (k + 2) = ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_pos (div_pos (Real.rpow_pos_of_pos (hlam0 k) _) hr0)]
      exact two_pow_mul_rpow_le_div_rpow (hlam0 k) hr0 (IsExponent.one_le t) htD (hK k hk)
    have hint_ge := lintegral_mono_ae hk_ae
    rw [lintegral_const_mul' _ _ (by finiteness), hF_int k] at hint_ge
    have hid : (2 : ℝ≥0∞) ^ (k + 2) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) = 1 := by
      rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
    exact hid ▸ hint_ge
  have hmod_ge : ∀ N : ℕ, (N : ℝ≥0∞) ≤ eVarLpModular q (fun t ↦ f t / r) μ := fun N ↦ by
    rw [eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg]
    let U : Set α := ⋃ k ∈ Finset.Ico K (K + N), F k
    calc (N : ℝ≥0∞)
        = ∑ _ ∈ Finset.Ico K (K + N), (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ k ∈ Finset.Ico K (K + N), ∫⁻ t in F k, ENNReal.ofReal (|f t / r| ^ q t) ∂μ :=
          Finset.sum_le_sum fun k hk ↦ hterm_ge k (Finset.mem_Ico.mp hk).1
      _ = ∫⁻ t in U, ENNReal.ofReal (|f t / r| ^ q t) ∂μ :=
          (lintegral_biUnion_finset (fun i _ j _ hij ↦ hF_disj hij) (fun k _ ↦ hFm k) _).symm
      _ ≤ ∫⁻ t, ENNReal.ofReal (|f t / r| ^ q t) ∂μ := setLIntegral_le_lintegral _ _
  have htop : eVarLpModular q (fun t ↦ f t / r) μ = ∞ :=
    eq_top_iff.mpr <| ENNReal.le_of_forall_pos_nnreal_lt fun M _ _ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (M : ℝ)
      exact ((ENNReal.coe_lt_coe.mpr (by exact_mod_cast hN)).le).trans (hmod_ge N)
  exact hmod_q.ne htop

/-- **Exact characterization of variable Lebesgue inclusions on atomless measure spaces**: when
`[IsAtomless μ]`, `∀ f, MemVarLp p f μ → MemVarLp q f μ` holds if and only if
`q ≤ᵐ[μ] p` and there exists `r ∈ (0, 1)` such that
`∫⁻ t in {t | q t < p t}, ENNReal.ofReal (r ^ (p t * q t / (p t - q t))) ∂μ < ∞`. -/
theorem forall_memVariableLp_imp_iff_ae_le_and_exists_lintegral_lt_top
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsAtomless μ] {p q : α → ℝ}
    [IsExponent p] [IsExponent q] :
    (∀ f : α → ℝ, MemVarLp p f μ → MemVarLp q f μ) ↔
      q ≤ᵐ[μ] p ∧ ∃ r ∈ Ioo (0 : ℝ) 1,
        ∫⁻ t in {t | q t < p t}, ENNReal.ofReal (r ^ (p t * q t / (p t - q t))) ∂μ < ∞ := by
  refine ⟨fun hsub ↦ ?_, fun ⟨hle, r, hr, hint⟩ f hf ↦
    MemVariableLp.of_ae_le_of_lintegral_lt_top hle hr.1 hr.2 hint hf⟩
  have hle : q ≤ᵐ[μ] p := by
    by_contra hnot
    have hpos : 0 < μ {t | p t < q t} := by
      change ¬ ∀ᵐ t ∂μ, q t ≤ p t at hnot
      rw [ae_iff] at hnot
      simpa [not_le] using pos_iff_ne_zero.mpr hnot
    exact not_memVariableLp_of_measure_lt_pos hpos hsub
  refine ⟨hle, ?_⟩
  by_contra hno
  push Not at hno
  have hinf : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫⁻ t in {t | q t < p t}, ENNReal.ofReal (r ^ (p t * q t / (p t - q t))) ∂μ = ∞ :=
    fun r hr ↦ eq_top_iff.mpr (hno r hr)
  exact not_memVariableLp_of_forall_lintegral_top hinf hsub

/-- **Inverted-parameter (`λ > 1`) characterization** of variable Lebesgue inclusions on atomless
measure spaces. -/
theorem forall_memVariableLp_imp_iff_ae_le_and_exists_one_lt_lintegral_lt_top
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsAtomless μ] {p q : α → ℝ}
    [IsExponent p] [IsExponent q] :
    (∀ f : α → ℝ, MemVarLp p f μ → MemVarLp q f μ) ↔
      q ≤ᵐ[μ] p ∧ ∃ lam : ℝ, 1 < lam ∧
        ∫⁻ t in {t | q t < p t}, ENNReal.ofReal (lam ^ (-(p t * q t / (p t - q t)))) ∂μ < ∞ := by
  rw [forall_memVariableLp_imp_iff_ae_le_and_exists_lintegral_lt_top]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨r, ⟨hr0, hr1⟩, hint⟩
    refine ⟨r⁻¹, one_lt_inv₀ hr0 |>.mpr hr1, ?_⟩
    simpa [Real.inv_rpow hr0.le, Real.rpow_neg hr0.le] using hint
  · rintro ⟨lam, hlam, hint⟩
    have hlam0 : 0 < lam := zero_lt_one.trans hlam
    refine ⟨lam⁻¹, ⟨inv_pos.mpr hlam0, inv_lt_one_of_one_lt₀ hlam⟩, ?_⟩
    simpa [Real.inv_rpow hlam0.le, Real.rpow_neg hlam0.le] using hint

/-- **Finite atomless measure inclusion criterion**: when `[IsAtomless μ]` and
`[IsFiniteMeasure μ]`, `∀ f, MemVarLp p f μ → MemVarLp q f μ` holds if and only if
`q ≤ᵐ[μ] p`. -/
theorem forall_memVariableLp_imp_iff_ae_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsAtomless μ] [IsFiniteMeasure μ] {p q : α → ℝ} [IsExponent p] [IsExponent q] :
    (∀ f : α → ℝ, MemVarLp p f μ → MemVarLp q f μ) ↔ q ≤ᵐ[μ] p :=
  ⟨fun hsub ↦ (forall_memVariableLp_imp_iff_ae_le_and_exists_lintegral_lt_top.mp hsub).1,
    fun hle _ hf ↦ MemVariableLp.mono_exponent hle hf⟩

/-- **Finite atomless measure equality criterion**: when `[IsAtomless μ]` and
`[IsFiniteMeasure μ]`, `∀ f, MemVarLp p f μ ↔ MemVarLp q f μ` holds if and only if
`p =ᵐ[μ] q`. -/
theorem forall_memVariableLp_iff_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsAtomless μ] [IsFiniteMeasure μ] {p q : α → ℝ} [IsExponent p] [IsExponent q] :
    (∀ f : α → ℝ, MemVarLp p f μ ↔ MemVarLp q f μ) ↔ p =ᵐ[μ] q := by
  constructor
  · intro heq
    have hqp : q ≤ᵐ[μ] p := forall_memVariableLp_imp_iff_ae_le.mp fun f hf ↦ (heq f).mp hf
    have hpq : p ≤ᵐ[μ] q := forall_memVariableLp_imp_iff_ae_le.mp fun f hf ↦ (heq f).mpr hf
    filter_upwards [hqp, hpq] with t h1 h2; exact le_antisymm h2 h1
  · intro heq f
    have hqp : q ≤ᵐ[μ] p := heq.mono fun _ ht ↦ ht.ge
    have hpq : p ≤ᵐ[μ] q := heq.mono fun _ ht ↦ ht.le
    exact ⟨fun hf ↦ MemVariableLp.mono_exponent hqp hf,
      fun hf ↦ MemVariableLp.mono_exponent hpq hf⟩

end DefectIntegrability

/-! ### 5. Nakano Sequence Space Summability Criteria -/

section NakanoCriteria

private lemma exp_ratio_gt_one_of_lt {p q : ℝ} (hq : 1 ≤ q) (hlt : q < p) :
    1 < p * q / (p - q) := by
  have hsub : 0 < p - q := sub_pos.mpr hlt
  rw [one_lt_div hsub]
  nlinarith [sub_nonneg.mpr hq]

private lemma nakano_defect_suff {p q : ℕ → ℝ} [IsExponent p] [IsExponent q] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hsum : Summable (fun n : {n : ℕ // q n < p n} ↦ r ^ (p n * q n / (p n - q n))))
    {x : ℕ → ℝ} (hx : MemNakanoSeq p x) : MemNakanoSeq q x := by
  rw [memNakanoSeq_iff_memVariableLp_count] at hx ⊢
  have hx_meas : AEStronglyMeasurable x Measure.count := hx.1
  rcases eq_or_ne (eVarLpNorm p x Measure.count) 0 with hx0 | hx0
  · have hae : x =ᵐ[Measure.count] 0 :=
      (eVarLpNorm_eq_zero_iff_of_isExponent hx_meas).mp hx0
    exact ⟨hx_meas, (eVarLpNorm_congr_ae hae).trans_lt
      (by simp [eVarLpNorm_zero IsExponent.ae_pos])⟩
  have hfin : eVarLpNorm p x Measure.count ≠ ∞ := hx.2.ne
  set a : ℝ := (eVarLpNorm p x Measure.count).toReal
  have ha0 : 0 < a := ENNReal.toReal_pos hx0 hfin
  have hmod_a : eVarLpModular p (fun n ↦ x n / a) Measure.count ≤ 1 :=
    eVarLpModular_div_eVarLpNorm_le_one_of_isExponent hx_meas hx0 hfin
  rw [eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg, lintegral_count] at hmod_a
  have hterm_le_one : ∀ n : ℕ, |x n / a| ≤ 1 := fun n ↦ by
    have hn_le : ENNReal.ofReal (|x n / a| ^ p n) ≤ 1 := (le_tsum _ n).trans hmod_a
    have hpow_le : |x n / a| ^ p n ≤ 1 := ENNReal.ofReal_le_one.mp hn_le
    by_contra! hgt
    have hp1 : 1 ≤ p n := IsExponent.one_le n
    have hpow_gt : 1 < |x n / a| ^ p n := by
      calc (1 : ℝ) < |x n / a| := hgt
        _ = |x n / a| ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ |x n / a| ^ p n := Real.rpow_le_rpow_of_exponent_le hgt.le hp1
    linarith
  let defFun : ℕ → ℝ := fun n ↦
    if _ : q n < p n then r ^ (p n * q n / (p n - q n)) else 0
  have hdef_sum : Summable defFun := by
    have h_ind : Summable (({n : ℕ | q n < p n}).indicator
        (fun n ↦ r ^ (p n * q n / (p n - q n)))) := by
      rwa [← summable_subtype_iff_indicator]
    refine h_ind.congr fun n ↦ ?_
    by_cases hlt : q n < p n <;> simp [defFun, hlt]
  have hpt : ∀ n : ℕ, ENNReal.ofReal (|x n / (a / r)| ^ q n) ≤
      ENNReal.ofReal (|x n / a| ^ p n) + ENNReal.ofReal (defFun n) := fun n ↦ by
    have hdiv_rew : |x n / (a / r)| = r * |x n / a| := by
      simp only [abs_div, abs_of_pos ha0, abs_of_pos hr0]; field_simp
    rw [hdiv_rew]
    by_cases hlt : q n < p n
    · have hp0 : 0 < p n := IsExponent.pos n
      set w₁ : ℝ := q n / p n
      set w₂ : ℝ := (p n - q n) / p n
      have hq0 : 0 < q n := IsExponent.pos n
      have hw₁ : 0 ≤ w₁ := by positivity
      have hw₂ : 0 ≤ w₂ := div_nonneg (sub_pos.mpr hlt).le hp0.le
      have hw : w₁ + w₂ = 1 := by
        dsimp [w₁, w₂]; rw [← add_div, add_sub_cancel, div_self hp0.ne']
      have hw₁_le : w₁ ≤ 1 := by linarith
      have hw₂_le : w₂ ≤ 1 := by linarith
      have hpow1 : (|x n / a| ^ p n) ^ w₁ = |x n / a| ^ q n := by
        dsimp [w₁]; rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne']
      have hpow2 : (r ^ (p n * q n / (p n - q n))) ^ w₂ = r ^ q n := by
        dsimp [w₂]; rw [← Real.rpow_mul hr0.le]; congr 1; field_simp
      have hxp_nn : 0 ≤ |x n / a| ^ p n := Real.rpow_nonneg (abs_nonneg _) _
      have hrp_nn : 0 ≤ r ^ (p n * q n / (p n - q n)) := Real.rpow_nonneg hr0.le _
      have hyoung : (r * |x n / a|) ^ q n ≤
          |x n / a| ^ p n + r ^ (p n * q n / (p n - q n)) := by
        calc (r * |x n / a|) ^ q n
            = |x n / a| ^ q n * r ^ q n := by
                rw [Real.mul_rpow hr0.le (abs_nonneg _), mul_comm]
          _ = (|x n / a| ^ p n) ^ w₁ * (r ^ (p n * q n / (p n - q n))) ^ w₂ := by
                rw [hpow1, hpow2]
          _ ≤ w₁ * |x n / a| ^ p n + w₂ * r ^ (p n * q n / (p n - q n)) :=
                Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
                  (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hr0.le _) hw
          _ ≤ 1 * |x n / a| ^ p n + 1 * r ^ (p n * q n / (p n - q n)) :=
                add_le_add (mul_le_mul_of_nonneg_right hw₁_le (Real.rpow_nonneg (abs_nonneg _) _))
                  (mul_le_mul_of_nonneg_right hw₂_le (Real.rpow_nonneg hr0.le _))
          _ = |x n / a| ^ p n + r ^ (p n * q n / (p n - q n)) := by ring
      simp only [defFun, hlt, ↓reduceDIte]
      exact (ENNReal.ofReal_le_ofReal hyoung).trans_eq (ENNReal.ofReal_add hxp_nn hrp_nn)
    · have hpq : p n ≤ q n := not_lt.mp hlt
      simp only [defFun, hlt, ↓reduceDIte, ENNReal.ofReal_zero, add_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (r * |x n / a|) ^ q n
          ≤ |x n / a| ^ q n := Real.rpow_le_rpow (by positivity)
              (mul_le_of_le_one_left (abs_nonneg _) hr1.le) (IsExponent.nonneg n)
        _ ≤ |x n / a| ^ p n := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (hterm_le_one n)
              (IsExponent.nonneg n) hpq
  have hmod_q : eVarLpModular q (fun n ↦ x n / (a / r)) Measure.count < ∞ := by
    rw [eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg, lintegral_count]
    calc ∑' n, ENNReal.ofReal (|x n / (a / r)| ^ q n)
        ≤ ∑' n, (ENNReal.ofReal (|x n / a| ^ p n) + ENNReal.ofReal (defFun n)) :=
            tsum_le_tsum hpt
      _ = (∑' n, ENNReal.ofReal (|x n / a| ^ p n)) + ∑' n, ENNReal.ofReal (defFun n) :=
            tsum_add
      _ < ∞ := ENNReal.add_lt_top.mpr
          ⟨hmod_a.trans_lt ENNReal.one_lt_top, hdef_sum.tsum_ofReal_lt_top⟩
  exact ⟨hx_meas, eVarLpNorm_lt_top_of_modular_div_lt_top (div_pos ha0 hr0) hmod_q⟩

private lemma exists_disjoint_finite_blocks_sum_ge {a : ℕ → ℕ → ℝ} (ha0 : ∀ k n, 0 ≤ a k n)
    (habd : ∀ k n, a k n ≤ (2 : ℝ)⁻¹ ^ (k + 2))
    (hinf : ∀ k, ¬ Summable (a k)) :
    ∃ F : ℕ → Finset ℕ, (Pairwise fun i j ↦ Disjoint (F i) (F j)) ∧
      (∀ k, (2 : ℝ)⁻¹ ^ (k + 2) ≤ ∑ n ∈ F k, a k n) ∧
      (∀ k, ∑ n ∈ F k, a k n ≤ (2 : ℝ)⁻¹ ^ (k + 1)) := by
  let nextBlock : ∀ k N₀ : ℕ, {p : Finset ℕ × ℕ // N₀ ≤ p.2 ∧ (∀ n ∈ p.1, N₀ ≤ n ∧ n < p.2) ∧
      (2 : ℝ)⁻¹ ^ (k + 2) ≤ ∑ n ∈ p.1, a k n ∧ ∑ n ∈ p.1, a k n ≤ (2 : ℝ)⁻¹ ^ (k + 1)} := by
    intro k N₀
    have hnot : ¬ Summable (fun m ↦ a k (N₀ + m)) := fun h ↦
      hinf k ((summable_nat_add_iff N₀).mp (h.congr fun m ↦ by simp [add_comm]))
    have hunb : ∃ M : ℕ, (2 : ℝ)⁻¹ ^ (k + 2) ≤ ∑ m ∈ Finset.range M, a k (N₀ + m) := by
      by_contra hno; push Not at hno
      exact hnot (summable_of_sum_range_le (fun m ↦ ha0 k (N₀ + m)) fun m ↦ (hno m).le)
    let M₀ : ℕ := Nat.find hunb
    have hM₀_ge : (2 : ℝ)⁻¹ ^ (k + 2) ≤ ∑ m ∈ Finset.range M₀, a k (N₀ + m) :=
      Nat.find_spec hunb
    have hM₀_pos : 0 < M₀ := by
      by_contra h0; have hM0 : M₀ = 0 := by omega
      rw [hM0, Finset.range_zero, Finset.sum_empty] at hM₀_ge
      linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) by positivity]
    have hpred : ∑ m ∈ Finset.range (M₀ - 1), a k (N₀ + m) < (2 : ℝ)⁻¹ ^ (k + 2) :=
      not_le.mp (Nat.find_min hunb (Nat.sub_lt hM₀_pos zero_lt_one))
    have hsum_le : ∑ m ∈ Finset.range M₀, a k (N₀ + m) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
      rw [show M₀ = (M₀ - 1) + 1 from (Nat.sub_add_cancel hM₀_pos).symm, Finset.sum_range_succ]
      have hadd : (2 : ℝ)⁻¹ ^ (k + 2) + (2 : ℝ)⁻¹ ^ (k + 2) = (2 : ℝ)⁻¹ ^ (k + 1) := by
        rw [← two_mul, pow_succ', ← mul_assoc]; norm_num
      linarith [habd k (N₀ + (M₀ - 1))]
    let F : Finset ℕ := (Finset.range M₀).image (N₀ + ·)
    let N₁ : ℕ := (F.sup id) + 1
    have hF_ge : ∀ n ∈ F, N₀ ≤ n := fun n hn ↦ by
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hn; exact Nat.le_add_right N₀ m
    have hF_lt : ∀ n ∈ F, n < N₁ := fun n hn ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
    have hF_sum_ge : (2 : ℝ)⁻¹ ^ (k + 2) ≤ ∑ n ∈ F, a k n := by
      rwa [Finset.sum_image (fun _ _ _ _ hxy ↦ add_left_cancel hxy)]
    have hF_sum_le : ∑ n ∈ F, a k n ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
      rwa [Finset.sum_image (fun _ _ _ _ hxy ↦ add_left_cancel hxy)]
    have hN₀_le : N₀ ≤ N₁ := by
      have hne : F.Nonempty := by
        by_contra hmt
        rw [Finset.not_nonempty_iff_eq_empty.mp hmt, Finset.sum_empty] at hF_sum_ge
        linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) by positivity]
      obtain ⟨n, hn⟩ := hne; exact (hF_ge n hn).trans (hF_lt n hn).le
    exact ⟨(F, N₁), hN₀_le, fun n hn ↦ ⟨hF_ge n hn, hF_lt n hn⟩, hF_sum_ge, hF_sum_le⟩
  let recSeq : ℕ → Σ (_ : Finset ℕ), ℕ :=
    Nat.rec ⟨(nextBlock 0 0).1.1, (nextBlock 0 0).1.2⟩ fun k prev ↦
      ⟨(nextBlock (k + 1) prev.2).1.1, (nextBlock (k + 1) prev.2).1.2⟩
  have hrec_spec : ∀ k : ℕ,
      (∀ n ∈ (recSeq k).1, n < (recSeq k).2) ∧ (∀ m ≤ k, (recSeq m).2 ≤ (recSeq k).2) ∧
      (∀ n ∈ (recSeq (k + 1)).1, (recSeq k).2 ≤ n) ∧
      ((2 : ℝ)⁻¹ ^ (k + 2) ≤ ∑ n ∈ (recSeq k).1, a k n) ∧
      (∑ n ∈ (recSeq k).1, a k n ≤ (2 : ℝ)⁻¹ ^ (k + 1)) := by
    intro k
    induction k with
    | zero =>
        have h0 := (nextBlock 0 0).2
        have h1 := (nextBlock 1 (nextBlock 0 0).1.2).2
        exact ⟨fun n hn ↦ (h0.2.1 n hn).2,
          fun m hm ↦ by obtain rfl : m = 0 := Nat.le_zero.mp hm; rfl,
          fun n hn ↦ (h1.2.1 n hn).1, h0.2.2.1, h0.2.2.2⟩
    | succ k ih =>
        have hk1 := (nextBlock (k + 1) (recSeq k).2).2
        have hk2 := (nextBlock (k + 2) (recSeq (k + 1)).2).2
        refine ⟨fun n hn ↦ (hk1.2.1 n hn).2, fun m hm ↦ ?_, fun n hn ↦ (hk2.2.1 n hn).1,
          hk1.2.2.1, hk1.2.2.2⟩
        rcases Nat.le_succ_iff.mp hm with hmk | rfl <;>
          [exact (ih.2.1 m hmk).trans hk1.1; rfl]
  have hbound_mono : ∀ {i j : ℕ}, i < j → ∀ n ∈ (recSeq i).1, ∀ m ∈ (recSeq j).1, n < m := by
    intro i j hij n hn m hm
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 :=
      ⟨j - 1, (Nat.sub_add_cancel (Nat.zero_lt_of_lt hij)).symm⟩
    exact (((hrec_spec i).1 n hn).trans_le ((hrec_spec j').2.1 i (Nat.lt_succ_iff.mp hij))).trans_le
      ((hrec_spec j').2.2.1 m hm)
  refine ⟨fun k ↦ (recSeq k).1, Pairwise.of_lt fun i j hij ↦
    Finset.disjoint_left.mpr fun x hxi hxj ↦ (hbound_mono hij x hxi x hxj).ne rfl,
    fun k ↦ (hrec_spec k).2.2.2.1, fun k ↦ (hrec_spec k).2.2.2.2⟩

/-- **Exact summability criterion for Nakano sequence space inclusions**:
`∀ x, MemNakanoSeq p x → MemNakanoSeq q x` if and only if there exists `r ∈ (0, 1)` such that
`∑' n : {n // q n < p n}, r ^ (p n * q n / (p n - q n))` converges. -/
theorem forall_memNakanoSeq_imp_iff {p q : ℕ → ℝ} [IsExponent p] [IsExponent q] :
    (∀ x : ℕ → ℝ, MemNakanoSeq p x → MemNakanoSeq q x) ↔
      ∃ r ∈ Ioo (0 : ℝ) 1,
        Summable (fun n : {n : ℕ // q n < p n} ↦ r ^ (p n * q n / (p n - q n))) := by
  refine ⟨fun hsub ↦ ?_, fun ⟨r, hr0, hsum⟩ _ hx ↦ nakano_defect_suff hr0.1 hr0.2 hsum hx⟩
  by_contra hno
  push Not at hno
  let lam : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ (k + 1)
  have hlam0 : ∀ k, 0 < lam k := fun k ↦ by dsimp [lam]; positivity
  have hlam1 : ∀ k, lam k < 1 :=
    fun k ↦ pow_lt_one₀ (by positivity) (by norm_num) (Nat.succ_ne_zero k)
  let a : ℕ → ℕ → ℝ := fun k n ↦
    if _ : q n < p n then (lam k) ^ (p n * q n / (p n - q n)) else 0
  have ha0 : ∀ k n, 0 ≤ a k n := fun k n ↦ by
    dsimp [a]; split_ifs
    · exact Real.rpow_nonneg (hlam0 k).le _
    · exact le_rfl
  have habd : ∀ k n, a k n ≤ (2 : ℝ)⁻¹ ^ (k + 2) := fun k n ↦ by
    dsimp [a]; split_ifs with hlt
    · have hexp1 : 1 < p n * q n / (p n - q n) :=
        exp_ratio_gt_one_of_lt (IsExponent.one_le n) hlt
      have hle_lam : (lam k) ^ (p n * q n / (p n - q n)) ≤ lam k := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (hlam0 k) (hlam1 k).le hexp1.le
      have hlam_le : lam k ≤ (2 : ℝ)⁻¹ ^ (k + 2) := by
        dsimp [lam]
        rw [show (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ 2 by norm_num, ← pow_mul]
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      exact hle_lam.trans hlam_le
    · positivity
  have hinf : ∀ k, ¬ Summable (a k) := fun k hsum_k ↦ by
    have hsub_k : Summable (fun n : {n : ℕ // q n < p n} ↦
        (lam k) ^ (p n * q n / (p n - q n))) := by
      have hsub' := hsum_k.subtype (fun n : ℕ ↦ q n < p n)
      exact hsub'.congr fun ⟨n, hn⟩ ↦ by simp only [Function.comp_apply, a, hn, ↓reduceDIte]
    exact hno (lam k) ⟨hlam0 k, hlam1 k⟩ hsub_k
  obtain ⟨F₀, hF₀_disj, hF₀_ge, hF₀_le⟩ := exists_disjoint_finite_blocks_sum_ge ha0 habd hinf
  let F : ℕ → Finset ℕ := fun k ↦ (F₀ k).filter (fun n ↦ q n < p n)
  have hF_disj : (Pairwise fun i j ↦ Disjoint (F i) (F j)) := fun i j hij ↦
    (hF₀_disj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hF_mem : ∀ k n, n ∈ F k → q n < p n := fun k n hn ↦ (Finset.mem_filter.mp hn).2
  have hF_sum_eq : ∀ k, ∑ n ∈ F k, a k n = ∑ n ∈ F₀ k, a k n := fun k ↦ by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn₀ hnF ↦ ?_
    have hnot : ¬ q n < p n := fun hlt ↦ hnF (Finset.mem_filter.mpr ⟨hn₀, hlt⟩)
    simp [a, hnot]
  have hF_ge : ∀ k, (2 : ℝ)⁻¹ ^ (k + 2) ≤ ∑ n ∈ F k, a k n := fun k ↦
    (hF₀_ge k).trans_eq (hF_sum_eq k).symm
  have hF_le : ∀ k, ∑ n ∈ F k, a k n ≤ (2 : ℝ)⁻¹ ^ (k + 1) := fun k ↦
    (hF_sum_eq k).le.trans (hF₀_le k)
  classical
  let x : ℕ → ℝ := fun n ↦
    if h : ∃ k, n ∈ F k then (lam h.choose) ^ (q n / (p n - q n)) else 0
  have hx_eq : ∀ (k n : ℕ), n ∈ F k → x n = (lam k) ^ (q n / (p n - q n)) := fun k n hn ↦ by
    have hex : ∃ j, n ∈ F j := ⟨k, hn⟩
    have hk_eq : hex.choose = k := by
      by_contra hne
      exact Finset.disjoint_left.mp (hF_disj hne) hex.choose_spec hn
    simp [x, hex, hk_eq]
  have hx_zero : ∀ n : ℕ, (∀ k, n ∉ F k) → x n = 0 := fun n hn ↦ by
    have hno_ex : ¬ ∃ k, n ∈ F k := fun ⟨k, hk⟩ ↦ hn k hk
    simp [x, hno_ex]
  have hmod_x_le : ∑' n : ℕ, ENNReal.ofReal (|x n| ^ p n) ≤ 1 := by
    have hsum_range : ∀ N : ℕ, ∑ n ∈ Finset.range N, |x n| ^ p n ≤ 1 := fun N ↦ by
      let ks : Finset ℕ := (Finset.range N).biUnion fun n ↦
        if h : ∃ k, n ∈ F k then {h.choose} else ∅
      have hsub_union : Finset.range N ⊆ ks.biUnion F ∪ (Finset.range N \ ks.biUnion F) :=
        fun n hn ↦ by
          by_cases hmem : n ∈ ks.biUnion F
          · exact Finset.mem_union_left _ hmem
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hn, hmem⟩)
      have hzero_off : ∀ n ∈ Finset.range N \ ks.biUnion F, |x n| ^ p n = 0 := fun n hn ↦ by
        have hnot_F : ∀ k, n ∉ F k := fun k hk ↦ by
          have hex : ∃ j, n ∈ F j := ⟨k, hk⟩
          have hk_eq : hex.choose = k := by
            by_contra hne; exact Finset.disjoint_left.mp (hF_disj hne) hex.choose_spec hk
          have hn_range : n ∈ Finset.range N := (Finset.mem_sdiff.mp hn).1
          have hmem_ks : k ∈ ks := Finset.mem_biUnion.mpr ⟨n, hn_range, by simp [hex, hk_eq]⟩
          exact (Finset.mem_sdiff.mp hn).2 (Finset.mem_biUnion.mpr ⟨k, hmem_ks, hk⟩)
        rw [hx_zero n hnot_F, abs_zero, Real.zero_rpow (IsExponent.ne_zero n)]
      have hdisj_ks : (ks : Set ℕ).PairwiseDisjoint F := fun i _ j _ hij ↦ hF_disj hij
      calc ∑ n ∈ Finset.range N, |x n| ^ p n
          ≤ ∑ n ∈ ks.biUnion F ∪ (Finset.range N \ ks.biUnion F), |x n| ^ p n :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun _ _ _ ↦ by positivity
        _ = ∑ n ∈ ks.biUnion F, |x n| ^ p n +
              ∑ n ∈ Finset.range N \ ks.biUnion F, |x n| ^ p n :=
              Finset.sum_union disjoint_sdiff_self_right
        _ = ∑ n ∈ ks.biUnion F, |x n| ^ p n := by
              rw [Finset.sum_eq_zero hzero_off, add_zero]
        _ = ∑ k ∈ ks, ∑ n ∈ F k, |x n| ^ p n := Finset.sum_biUnion hdisj_ks
        _ = ∑ k ∈ ks, ∑ n ∈ F k, a k n := by
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n hn ↦ ?_
              have hlt : q n < p n := hF_mem k n hn
              rw [hx_eq k n hn, abs_of_pos (Real.rpow_pos_of_pos (hlam0 k) _),
                ← Real.rpow_mul (hlam0 k).le]
              simp only [a, hlt, ↓reduceDIte]
              congr 1; ring_nf
        _ ≤ ∑ k ∈ ks, (2 : ℝ)⁻¹ ^ (k + 1) := Finset.sum_le_sum fun k _ ↦ hF_le k
        _ ≤ 1 := by
              let M : ℕ := (ks.sup id) + 1
              have hks_sub : ks ⊆ Finset.range M := fun k hk ↦
                Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
              calc ∑ k ∈ ks, (2 : ℝ)⁻¹ ^ (k + 1)
                  ≤ ∑ k ∈ Finset.range M, (2 : ℝ)⁻¹ ^ (k + 1) :=
                      Finset.sum_le_sum_of_subset_of_nonneg hks_sub fun _ _ _ ↦ by positivity
                _ = 1 - (2 : ℝ)⁻¹ ^ M := by
                      induction M with
                      | zero => simp
                      | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
                _ ≤ 1 := sub_le_self _ (by positivity)
    exact ENNReal.tsum_le_of_sum_range_le fun N ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      exact (ENNReal.ofReal_le_ofReal (hsum_range N)).trans_eq ENNReal.ofReal_one
  have hx_mem : MemNakanoSeq p x := by
    rw [memNakanoSeq_iff_memVariableLp_count]
    refine memVarLp_iff_exists_modular_lt_top.mpr
      ⟨(measurable_of_countable x).aestronglyMeasurable, 1, zero_lt_one, ?_⟩
    rw [show (fun n ↦ x n / (1 : ℝ)) = x by ext n; simp,
      eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg, lintegral_count]
    exact hmod_x_le.trans_lt ENNReal.one_lt_top
  obtain ⟨_, r, hr0, hmod_q⟩ := memVarLp_iff_exists_modular_lt_top.mp
    ((memNakanoSeq_iff_memVariableLp_count q x).mp (hsub x hx_mem))
  rw [eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg, lintegral_count] at hmod_q
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ k ≥ K, lam k * r ≤ (2 : ℝ)⁻¹ ^ (k + 2) := by
    obtain ⟨K₀, hK₀⟩ := pow_unbounded_of_one_lt r one_lt_two
    refine ⟨K₀, fun k hk ↦ ?_⟩
    have hr_le : r ≤ 2 ^ k := hK₀.le.trans (pow_le_pow_right₀ one_le_two hk)
    calc lam k * r = (4 : ℝ)⁻¹ ^ (k + 1) * r := by simp [lam, one_div]
      _ ≤ (4 : ℝ)⁻¹ ^ (k + 1) * 2 ^ k := mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (k + 2) := by
          rw [show (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ 2 by norm_num, ← pow_mul,
            show 2 * (k + 1) = (k + 2) + k by omega, pow_add, mul_assoc,
            ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]
  have hsum_r : Summable (fun n : ℕ ↦ |x n / r| ^ q n) :=
    (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hmod_q.ne)).congr fun n ↦
      Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _)
  have hblock_ge : ∀ k ≥ K, 1 ≤ ∑ n ∈ F k, |x n / r| ^ q n := fun k hk ↦ by
    have hpt : ∀ n ∈ F k, (2 : ℝ) ^ (k + 2) * a k n ≤ |x n / r| ^ q n := fun n hn ↦ by
      have hlt : q n < p n := hF_mem k n hn
      rw [hx_eq k n hn]
      simp only [a, hlt, ↓reduceDIte]
      rw [abs_of_pos (div_pos (Real.rpow_pos_of_pos (hlam0 k) _) hr0)]
      exact two_pow_mul_rpow_le_div_rpow (hlam0 k) hr0 (IsExponent.one_le n) hlt (hK k hk)
    calc (1 : ℝ) = (2 : ℝ) ^ (k + 2) * (2 : ℝ)⁻¹ ^ (k + 2) := by rw [← mul_pow]; norm_num
      _ ≤ (2 : ℝ) ^ (k + 2) * ∑ n ∈ F k, a k n :=
          mul_le_mul_of_nonneg_left (hF_ge k) (by positivity)
      _ = ∑ n ∈ F k, (2 : ℝ) ^ (k + 2) * a k n := Finset.mul_sum _ _ _
      _ ≤ ∑ n ∈ F k, |x n / r| ^ q n := Finset.sum_le_sum hpt
  have hsum_ge_nat : ∀ N : ℕ, (N : ℝ) ≤ ∑' n : ℕ, |x n / r| ^ q n := fun N ↦ by
    let U : Finset ℕ := (Finset.Ico K (K + N)).biUnion F
    have hdisj_U : (Finset.Ico K (K + N) : Set ℕ).PairwiseDisjoint F :=
      fun i _ j _ hij ↦ hF_disj hij
    calc (N : ℝ) = ∑ _ ∈ Finset.Ico K (K + N), (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.Ico K (K + N), ∑ n ∈ F k, |x n / r| ^ q n :=
          Finset.sum_le_sum fun k hk ↦ hblock_ge k (Finset.mem_Ico.mp hk).1
      _ = ∑ n ∈ U, |x n / r| ^ q n := (Finset.sum_biUnion hdisj_U).symm
      _ ≤ ∑' n : ℕ, |x n / r| ^ q n := hsum_r.sum_le_tsum U fun _ _ ↦ by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (∑' n : ℕ, |x n / r| ^ q n)
  exact hN.not_ge (hsum_ge_nat N)

/-- **Exact summability criterion for Nakano sequence space equality**:
`∀ x, MemNakanoSeq p x ↔ MemNakanoSeq q x` if and only if there exists `r ∈ (0, 1)` such that
`∑' n : {n // p n ≠ q n}, r ^ (p n * q n / |p n - q n|)` converges. -/
theorem forall_memNakanoSeq_iff {p q : ℕ → ℝ} [IsExponent p] [IsExponent q] :
    (∀ x : ℕ → ℝ, MemNakanoSeq p x ↔ MemNakanoSeq q x) ↔
      ∃ r ∈ Ioo (0 : ℝ) 1,
        Summable (fun n : {n : ℕ // p n ≠ q n} ↦ r ^ (p n * q n / |p n - q n|)) := by
  constructor
  · intro heq
    obtain ⟨r₁, hr₁, hsum₁⟩ := forall_memNakanoSeq_imp_iff.mp fun x hx ↦ (heq x).mp hx
    obtain ⟨r₂, hr₂, hsum₂⟩ := forall_memNakanoSeq_imp_iff.mp fun x hx ↦ (heq x).mpr hx
    let r : ℝ := min r₁ r₂
    have hr0 : 0 < r := lt_min hr₁.1 hr₂.1
    have hr1 : r < 1 := (min_le_left _ _).trans_lt hr₁.2
    refine ⟨r, ⟨hr0, hr1⟩, ?_⟩
    let f : {n : ℕ // p n ≠ q n} → ℝ := fun n ↦ r ^ (p n * q n / |p n - q n|)
    let s₁ : Set {n : ℕ // p n ≠ q n} := {n | q n < p n}
    let s₂ : Set {n : ℕ // p n ≠ q n} := {n | p n < q n}
    have hcov : s₁ ∪ s₂ = univ := by
      ext n; simp only [s₁, s₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      exact lt_or_gt_of_ne n.2.symm
    have hs₁ : Summable (fun n : s₁ ↦ f n) := by
      let e : {n : ℕ // q n < p n} ≃ s₁ :=
        { toFun := fun ⟨n, h⟩ ↦ ⟨⟨n, h.ne'⟩, h⟩
          invFun := fun ⟨⟨n, _⟩, h⟩ ↦ ⟨n, h⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Equiv.summable_iff e]
      refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg hr0.le _) (fun n ↦ ?_) hsum₁
      dsimp [f, e]
      have hsub : 0 < p n - q n := sub_pos.mpr n.2
      rw [abs_of_pos hsub]
      exact Real.rpow_le_rpow hr0.le (min_le_left _ _)
        (div_nonneg (mul_nonneg (IsExponent.nonneg _) (IsExponent.nonneg _)) hsub.le)
    have hs₂ : Summable (fun n : s₂ ↦ f n) := by
      let e : {n : ℕ // p n < q n} ≃ s₂ :=
        { toFun := fun ⟨n, h⟩ ↦ ⟨⟨n, h.ne⟩, h⟩
          invFun := fun ⟨⟨n, _⟩, h⟩ ↦ ⟨n, h⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Equiv.summable_iff e]
      refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg hr0.le _) (fun n ↦ ?_) hsum₂
      dsimp [f, e]
      have hsub : 0 < q n - p n := sub_pos.mpr n.2
      rw [abs_sub_comm, abs_of_pos hsub, mul_comm (p n) (q n)]
      exact Real.rpow_le_rpow hr0.le (min_le_right _ _)
        (div_nonneg (mul_nonneg (IsExponent.nonneg _) (IsExponent.nonneg _)) hsub.le)
    have hsum_ind : Summable (univ.indicator f) := by
      have h1 : Summable (s₁.indicator f) := summable_subtype_iff_indicator.mp hs₁
      have h2 : Summable (s₂.indicator f) := summable_subtype_iff_indicator.mp hs₂
      have hdisj : Disjoint s₁ s₂ := Set.disjoint_left.mpr fun n h1 h2 ↦
        lt_asymm (show q n.1 < p n.1 from h1) (show p n.1 < q n.1 from h2)
      simpa [← hcov, indicator_union_of_disjoint hdisj] using h1.add h2
    exact hsum_ind.congr fun n ↦ indicator_of_mem (mem_univ n) f
  · rintro ⟨r, hr, hsum⟩ x
    have hsum₁ : Summable (fun n : {n : ℕ // q n < p n} ↦ r ^ (p n * q n / (p n - q n))) := by
      let e : {n : ℕ // q n < p n} ≃ {n : {n : ℕ // p n ≠ q n} // q n.1 < p n.1} :=
        { toFun := fun ⟨n, h⟩ ↦ ⟨⟨n, h.ne'⟩, h⟩
          invFun := fun ⟨⟨n, _⟩, h⟩ ↦ ⟨n, h⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hsub := (hsum.subtype (fun n : {n : ℕ // p n ≠ q n} ↦ q n.1 < p n.1)).comp_injective
        e.injective
      exact hsub.congr fun ⟨n, h⟩ ↦
        congrArg (r ^ ·) (by dsimp [e]; rw [abs_of_pos (sub_pos.mpr h)])
    have hsum₂ : Summable (fun n : {n : ℕ // p n < q n} ↦ r ^ (q n * p n / (q n - p n))) := by
      let e : {n : ℕ // p n < q n} ≃ {n : {n : ℕ // p n ≠ q n} // p n.1 < q n.1} :=
        { toFun := fun ⟨n, h⟩ ↦ ⟨⟨n, h.ne⟩, h⟩
          invFun := fun ⟨⟨n, _⟩, h⟩ ↦ ⟨n, h⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hsub := (hsum.subtype (fun n : {n : ℕ // p n ≠ q n} ↦ p n.1 < q n.1)).comp_injective
        e.injective
      exact hsub.congr fun ⟨n, h⟩ ↦
        congrArg (r ^ ·) (by dsimp [e]; rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h), mul_comm])
    exact ⟨fun hx ↦ nakano_defect_suff hr.1 hr.2 hsum₁ hx,
      fun hx ↦ nakano_defect_suff hr.1 hr.2 hsum₂ hx⟩

/-- **Positive-parameter (`α > 0`) variant** of the Nakano sequence space equality criterion:
`∀ x, MemNakanoSeq p x ↔ MemNakanoSeq q x` if and only if there exists `α > 0` such that
`∑' n : {n // p n ≠ q n}, α ^ (p n * q n / |p n - q n|)` converges. -/
theorem forall_memNakanoSeq_iff_exists_pos {p q : ℕ → ℝ} [IsExponent p] [IsExponent q] :
    (∀ x : ℕ → ℝ, MemNakanoSeq p x ↔ MemNakanoSeq q x) ↔
      ∃ α : ℝ, 0 < α ∧
        Summable (fun n : {n : ℕ // p n ≠ q n} ↦ α ^ (p n * q n / |p n - q n|)) := by
  rw [forall_memNakanoSeq_iff]
  constructor
  · rintro ⟨r, hr, hsum⟩; exact ⟨r, hr.1, hsum⟩
  · rintro ⟨α, hα0, hsum⟩
    rcases lt_or_ge α 1 with hα1 | hα1
    · exact ⟨α, ⟨hα0, hα1⟩, hsum⟩
    · rcases finite_or_infinite {n : ℕ // p n ≠ q n} with hfin | hinf
      · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Summable.of_finite⟩
      · exfalso
        have htend : Tendsto (fun n : {n : ℕ // p n ≠ q n} ↦
            α ^ (p n * q n / |p n - q n|)) cofinite (𝓝 0) :=
          hsum.tendsto_cofinite_zero
        have hge_one : ∀ n : {n : ℕ // p n ≠ q n}, 1 ≤ α ^ (p n * q n / |p n - q n|) := by
          intro n
          have hexp_nn : 0 ≤ p n * q n / |p n - q n| :=
            div_nonneg (mul_nonneg (IsExponent.nonneg _) (IsExponent.nonneg _)) (abs_nonneg _)
          exact Real.one_le_rpow hα1 hexp_nn
        obtain ⟨n₀, hn₀⟩ := ((htend.eventually (Iio_mem_nhds one_pos)).and
          (Filter.Eventually.of_forall hge_one)).exists
        linarith

namespace NakanoSeq

/-- Continuous linear inclusion `NakanoSeq p →L[ℝ] NakanoSeq q` induced by a set-theoretic
inclusion `∀ x, MemNakanoSeq p x → MemNakanoSeq q x`. -/
def inclusionCLM {p q : ℕ → ℝ} [IsExponent p] [IsExponent q]
    (h : ∀ x : ℕ → ℝ, MemNakanoSeq p x → MemNakanoSeq q x) :
    NakanoSeq p →L[ℝ] NakanoSeq q :=
  let hvar : ∀ f : ℕ → ℝ, MemVarLp p f Measure.count → MemVarLp q f Measure.count :=
    fun f hf ↦ (memNakanoSeq_iff_memVariableLp_count q f).mp
      (h f ((memNakanoSeq_iff_memVariableLp_count p f).mpr hf))
  ((VariableExponentLp.countEquivNakanoSeq q).toLinearIsometry.toContinuousLinearMap.comp
    (VariableExponentLp.inclusionCLM hvar)).comp
    (VariableExponentLp.countEquivNakanoSeq p).symm.toLinearIsometry.toContinuousLinearMap

@[simp, grind =]
theorem inclusionCLM_apply {p q : ℕ → ℝ} [IsExponent p] [IsExponent q]
    (h : ∀ x : ℕ → ℝ, MemNakanoSeq p x → MemNakanoSeq q x) (x : NakanoSeq p) (n : ℕ) :
    inclusionCLM h x n = x n := by
  change (VariableExponentLp.countEquivNakanoSeq q (VariableExponentLp.inclusionCLM _
    ((VariableExponentLp.countEquivNakanoSeq p).symm x))) n = x n
  rw [VariableExponentLp.countEquivNakanoSeq_apply]
  have h1 : (VariableExponentLp.inclusionCLM (p := p) (q := q)
      (fun f hf ↦ (memNakanoSeq_iff_memVariableLp_count q f).mp
        (h f ((memNakanoSeq_iff_memVariableLp_count p f).mpr hf)))
      ((VariableExponentLp.countEquivNakanoSeq p).symm x) : ℕ → ℝ) n =
      ((VariableExponentLp.countEquivNakanoSeq p).symm x : ℕ → ℝ) n :=
    Measure.ae_count_iff.mp (VariableExponentLp.coeFn_inclusionCLM _ _) n
  rw [h1, VariableExponentLp.coe_countEquivNakanoSeq_symm_apply]

end NakanoSeq

end NakanoCriteria

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section NonVacuity

private def concreteExpP (t : ℝ) : ℝ := (2 * max t 0 + 3) / (max t 0 + 1)

private def concreteExpQ (t : ℝ) : ℝ := (2 * max t 0 + 3) / (max t 0 + 2)

private lemma isExponent_concreteExpP : IsExponent concreteExpP := by
  refine ⟨?_, fun t ↦ ?_⟩
  · exact ((measurable_const.mul (measurable_id.max measurable_const)).add measurable_const).div
      ((measurable_id.max measurable_const).add measurable_const)
  · have ht : 0 ≤ max t 0 := le_max_right _ _
    dsimp [concreteExpP]; rw [le_div_iff₀ (by positivity)]; linarith

private lemma isExponent_concreteExpQ : IsExponent concreteExpQ := by
  refine ⟨?_, fun t ↦ ?_⟩
  · exact ((measurable_const.mul (measurable_id.max measurable_const)).add measurable_const).div
      ((measurable_id.max measurable_const).add measurable_const)
  · have ht : 0 ≤ max t 0 := le_max_right _ _
    dsimp [concreteExpQ]; rw [le_div_iff₀ (by positivity)]; linarith

/-- **Non-vacuity witness on `(ℝ, volume.restrict (Ioi 0))`**: for the non-constant exponents
`p(t) = (2t + 3)/(t + 1)` and `q(t) = (2t + 3)/(t + 2)` on `(0, ∞)` (where `p(t) - q(t) → 0`
as `t → ∞`), `p(t) * q(t) / (p(t) - q(t)) = 2t + 3`, so the defect integral with `r = 1 / 2`
converges and `∀ f, MemVarLp p f μ → MemVarLp q f μ` holds on this infinite atomless
measure space. -/
theorem exists_infinite_atomless_defect_inclusion :
    let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    let p : ℝ → ℝ := fun t ↦ (2 * max t 0 + 3) / (max t 0 + 1)
    let q : ℝ → ℝ := fun t ↦ (2 * max t 0 + 3) / (max t 0 + 2)
    ∃ (_ : IsAtomless μ) (_ : IsExponent p) (_ : IsExponent q),
      (∀ t ∈ Set.Ioi (0 : ℝ), q t < p t) ∧
      (∀ f : ℝ → ℝ, MemVarLp p f μ → MemVarLp q f μ) := by
  intro μ p q
  change ∃ (_ : IsAtomless μ) (_ : IsExponent concreteExpP) (_ : IsExponent concreteExpQ),
    (∀ t ∈ Set.Ioi (0 : ℝ), concreteExpQ t < concreteExpP t) ∧
    (∀ f : ℝ → ℝ, MemVarLp concreteExpP f μ → MemVarLp concreteExpQ f μ)
  have hμ_atom : IsAtomless μ := IsAtomless.restrict measurableSet_Ioi
  have hp : IsExponent concreteExpP := isExponent_concreteExpP
  have hq : IsExponent concreteExpQ := isExponent_concreteExpQ
  have hlt_Ioi : ∀ t ∈ Set.Ioi (0 : ℝ), concreteExpQ t < concreteExpP t := fun t ht ↦ by
    have ht0 : 0 < t := ht
    dsimp [concreteExpP, concreteExpQ]
    rw [max_eq_left ht0.le]
    exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  have hle : concreteExpQ ≤ᵐ[μ] concreteExpP :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hlt_Ioi t ht).le
  have hint_lt : ∫⁻ t in {t | concreteExpQ t < concreteExpP t},
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (concreteExpP t * concreteExpQ t /
        (concreteExpP t - concreteExpQ t))) ∂μ < ∞ := by
    have hbound : ∫⁻ t in {t | concreteExpQ t < concreteExpP t},
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (concreteExpP t * concreteExpQ t /
          (concreteExpP t - concreteExpQ t))) ∂μ ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-Real.log 2 * t)) ∂volume := by
      rw [Measure.restrict_restrict (measurableSet_lt IsExponent.measurable IsExponent.measurable)]
      calc ∫⁻ t in {t | concreteExpQ t < concreteExpP t} ∩ Set.Ioi (0 : ℝ),
              ENNReal.ofReal ((1 / 2 : ℝ) ^ (concreteExpP t * concreteExpQ t /
                (concreteExpP t - concreteExpQ t))) ∂volume
          ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
              ENNReal.ofReal ((1 / 2 : ℝ) ^ (concreteExpP t * concreteExpQ t /
                (concreteExpP t - concreteExpQ t))) ∂volume :=
              lintegral_mono_set inter_subset_right
        _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-Real.log 2 * t)) ∂volume := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              have ht0 : 0 < t := ht
              have hcalc : concreteExpP t * concreteExpQ t /
                  (concreteExpP t - concreteExpQ t) = 2 * t + 3 := by
                dsimp [concreteExpP, concreteExpQ]
                rw [max_eq_left ht0.le]
                have h1 : t + 1 ≠ 0 := by positivity
                have h2 : t + 2 ≠ 0 := by positivity
                have h3 : 2 * t + 3 ≠ 0 := by positivity
                field_simp; ring
              rw [hcalc]
              refine ENNReal.ofReal_le_ofReal ?_
              have hle_exp : (1 / 2 : ℝ) ^ (2 * t + 3) ≤ (1 / 2 : ℝ) ^ t :=
                Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) (by linarith)
              have hexp_eq : (1 / 2 : ℝ) ^ t = Real.exp (-Real.log 2 * t) := by
                rw [Real.rpow_def_of_pos (by positivity), one_div, Real.log_inv, neg_mul]
              exact hle_exp.trans_eq hexp_eq
    have hlin_lt :
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-Real.log 2 * t)) ∂volume < ∞ := by
      have hcov : Set.Ioi (0 : ℝ) ⊆ ⋃ n : ℕ, Set.Ico (n : ℝ) ((n : ℝ) + 1) := fun t ht ↦
        mem_iUnion.mpr ⟨Nat.floor t, Nat.floor_le ht.le, Nat.lt_floor_add_one t⟩
      have hterm_le : ∀ n : ℕ, ∫⁻ t in Set.Ico (n : ℝ) ((n : ℝ) + 1),
          ENNReal.ofReal (Real.exp (-Real.log 2 * t)) ∂volume ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := fun n ↦ by
        have hpt : ∀ᵐ t ∂(volume.restrict (Set.Ico (n : ℝ) ((n : ℝ) + 1))),
            ENNReal.ofReal (Real.exp (-Real.log 2 * t)) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
          (ae_restrict_mem measurableSet_Ico).mono fun t ht ↦ ENNReal.ofReal_le_ofReal <| by
            have hexp_eq : (1 / 2 : ℝ) ^ n = Real.exp (-Real.log 2 * (n : ℝ)) := by
              rw [← Real.rpow_natCast (1 / 2 : ℝ) n, Real.rpow_def_of_pos (by positivity),
                one_div, Real.log_inv, neg_mul]
            rw [hexp_eq]
            exact Real.exp_le_exp.mpr
              (mul_le_mul_of_nonpos_left ht.1 (by linarith [Real.log_pos one_lt_two]))
        refine (lintegral_mono_ae hpt).trans ?_
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, add_sub_cancel_left,
          ENNReal.ofReal_one, mul_one]
      have hsum_top : ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) < ∞ :=
        (summable_geometric_of_lt_one (by positivity) (by norm_num)).tsum_ofReal_lt_top
      exact (lintegral_mono_set hcov).trans_lt
        ((lintegral_iUnion_le _ _).trans_lt ((tsum_le_tsum hterm_le).trans_lt hsum_top))
    exact hbound.trans_lt hlin_lt
  exact ⟨hμ_atom, hp, hq, hlt_Ioi, fun f hf ↦
    MemVariableLp.of_ae_le_of_lintegral_lt_top hle (by norm_num) (by norm_num) hint_lt hf⟩

/-- **Non-vacuity witness for Nakano sequence space inclusion**: for `p(n) = 2 + (n + 1)⁻¹` and
`q(n) = 2`, `p(n) > q(n)` everywhere, `p(n) * q(n) / (p(n) - q(n)) = 4 * (n + 1) + 2`, so every
`MemNakanoSeq p x` belongs to `MemNakanoSeq q x` and `NakanoSeq.inclusionCLM` is nontrivial. -/
theorem exists_nonconst_nakanoSeq_inclusionCLM :
    let p : ℕ → ℝ := fun n ↦ 2 + ((n : ℝ) + 1)⁻¹
    let q : ℕ → ℝ := fun _ ↦ 2
    ∃ (hp : IsExponent p) (hq : IsExponent q)
      (h : ∀ x : ℕ → ℝ, MemNakanoSeq p x → MemNakanoSeq q x),
      @NakanoSeq.inclusionCLM p q hp hq h (NakanoSeq.single p 0) ≠ 0 := by
  intro p q
  have hp : IsExponent p := ⟨measurable_of_countable _, fun n ↦ by
    dsimp [p]; linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]⟩
  have hq : IsExponent q := IsExponent.const (by norm_num)
  have hsub : ∀ x : ℕ → ℝ, MemNakanoSeq p x → MemNakanoSeq q x := by
    refine forall_memNakanoSeq_imp_iff.mpr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (4 * (n : ℝ) + 6)) := by
      have heq : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (4 * (n : ℝ) + 6)) =
          fun n ↦ (1 / 2 : ℝ) ^ 6 * ((1 / 16 : ℝ) ^ n) := by
        ext n
        calc (1 / 2 : ℝ) ^ (4 * (n : ℝ) + 6)
            = (1 / 2 : ℝ) ^ (4 * (n : ℝ)) * (1 / 2 : ℝ) ^ (6 : ℝ) :=
                Real.rpow_add (by positivity) _ _
          _ = (1 / 2 : ℝ) ^ 6 * ((1 / 2 : ℝ) ^ 4) ^ n := by
                rw [mul_comm (4 : ℝ) (n : ℝ), Real.rpow_mul (by positivity),
                  Real.rpow_natCast, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast, show (1 / 2 : ℝ) ^ (6 : ℝ) = (1 / 2 : ℝ) ^ 6 by norm_num,
                  ← pow_mul, ← pow_mul, mul_comm n 4, mul_comm]
          _ = (1 / 2 : ℝ) ^ 6 * ((1 / 16 : ℝ) ^ n) := by
                rw [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num]
      rw [heq]
      exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    refine (hgeom.subtype _).congr fun n ↦ ?_
    have hn_ne : ((n.1 : ℝ) + 1) ≠ 0 := by positivity
    have hcalc : p n.1 * q n.1 / (p n.1 - q n.1) = 4 * (n.1 : ℝ) + 6 := by
      dsimp [p, q]; field_simp [hn_ne]; ring
    exact (congrArg ((1 / 2 : ℝ) ^ ·) hcalc).symm
  refine ⟨hp, hq, hsub, fun h0 ↦ ?_⟩
  have hval := DFunLike.congr_fun h0 0
  rw [NakanoSeq.inclusionCLM_apply hsub (NakanoSeq.single p 0) 0,
    NakanoSeq.single_apply_self, NakanoSeq.coe_zero] at hval
  norm_num at hval

end NonVacuity

end PaperLib.MeasureTheory

end
