module

public import PaperLib.Probability.Distributions.Perpetuity.Basic

import PaperLib.Probability.BorelCantelli.Conditional
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Independence.InfinitePi

/-!
# Perpetuity Support Endpoints and Goldie–Maller Contraction

This module develops two structural components of perpetuity theory built upon
`PaperLib.Probability.Distributions.Perpetuity.Basic`:

1. **Conditional essential supremum formula and sharpness**
   (`essSup_ofReal_eq_cond_of_isPerpetuityFun`,
   `essSup_ofReal_eq_of_isPerpetuityFun_ae_lt_one`,
   `exists_isPerpetuityFun_essSup_ne_of_not_le_one`,
   `exists_isPerpetuityFun_essSup_ne_of_le_one_not_zero_at_one`): for a sub-unit nonnegative
   perpetuity triple `(A, B, X)` (`0 ≤ A ≤ 1`, `A = 1 → B = 0`, `P {A < 1} ≠ 0`),
   `essSup (ofReal ∘ X) P = essSup (fun ω ↦ ofReal (B ω / (1 - A ω))) (P[|{ω | A ω < 1}])`;
   fair-Bernoulli sharpness counterexamples show that neither `A ≤ 1` (`A ∈ {1/8, 2}`, `B = 1`)
   nor `A = 1 → B = 0` (`A ∈ {0, 1}`, `B = 1`) can be omitted.
2. **Goldie–Maller contraction**
   (`isStochasticallyDominated_perpetuityPartialSum_of_isPerpetuityFun`,
   `ae_summable_perpetuity_of_isPerpetuityFun`, `ae_tendsto_prod_zero_of_isPerpetuityFun`):
   existence of any nonnegative perpetuity `(A, B, X)` with `0 ≤ A`, `0 ≤ B`, `0 ≤ X` a.e. and
   `P {0 < B} ≠ 0` forces `perpetuityPartialSum ≤_st X`, almost-sure summability of the perpetuity
   series, and almost-sure multiplicative contraction `∏ j < n, A_j → 0` via Lévy's conditional
   Borel–Cantelli dichotomy.

The subsequence Cesàro limit-superior lower bound is established in
`PaperLib.Probability.Distributions.Perpetuity.Cesaro`.

## Main declarations

* `PaperLib.ProbabilityTheory.essSup_ofReal_eq_cond_of_isPerpetuityFun`
* `PaperLib.ProbabilityTheory.essSup_ofReal_eq_of_isPerpetuityFun_ae_lt_one`
* `PaperLib.ProbabilityTheory.exists_isPerpetuityFun_essSup_ne_of_not_le_one`
* `PaperLib.ProbabilityTheory.exists_isPerpetuityFun_essSup_ne_of_le_one_not_zero_at_one`
* `PaperLib.ProbabilityTheory.isStochasticallyDominated_perpetuityPartialSum_of_isPerpetuityFun`
* `PaperLib.ProbabilityTheory.ae_summable_perpetuity_of_isPerpetuityFun`
* `PaperLib.ProbabilityTheory.ae_tendsto_prod_zero_of_isPerpetuityFun`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace PaperLib.ProbabilityTheory

/-! ### 1. Conditional Essential Supremum Formula and Sharpness -/

section EssSupFormula

private lemma essSup_ofReal_le_of_isPerpetuityFun_sub_unit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B X : Ω → ℝ}
    (hPerp : IsPerpetuityFun A B X P)
    (hA_01 : ∀ᵐ ω ∂P, 0 ≤ A ω ∧ A ω ≤ 1)
    (hA_one : ∀ᵐ ω ∂P, A ω = 1 → B ω = 0)
    (hB_nn : ∀ᵐ ω ∂P, 0 ≤ B ω)
    (hA_lt : P {ω | A ω < 1} ≠ 0) :
    essSup (fun ω ↦ ENNReal.ofReal (X ω)) P ≤
      essSup (fun ω ↦ ENNReal.ofReal (B ω / (1 - A ω))) (P[|{ω | A ω < 1}]) := by
  obtain ⟨hA, hB, hX, _, hLaw⟩ := isPerpetuityFun_iff_isPerpetuityLaw.mp hPerp
  have hDrift : HasNegLogDrift A P := hasNegLogDrift_of_ae_nonneg_le_one hA hA_01 hA_lt
  let S : Set Ω := {ω | A ω < 1}
  set R : ℝ≥0∞ := essSup (fun ω ↦ ENNReal.ofReal (B ω / (1 - A ω))) (P[|S])
  by_cases hR_top : R = ⊤
  · rw [hR_top]; exact le_top
  · set L : ℝ := R.toReal
    have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
    have hcond_ae : ∀ᵐ ω ∂P[|S], ENNReal.ofReal (B ω / (1 - A ω)) ≤ R := ae_le_essSup
    have hinv_ne_zero : (P S)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top P S)
    have hae_S : ∀ᵐ ω ∂P.restrict S, B ω / (1 - A ω) ≤ L := by
      have hae_res : ∀ᵐ ω ∂P.restrict S, ENNReal.ofReal (B ω / (1 - A ω)) ≤ R := by
        simpa only [ProbabilityTheory.cond, Measure.ae_ennreal_smul_measure_eq hinv_ne_zero] using
          hcond_ae
      filter_upwards [hae_res] with ω hω
      exact (ENNReal.ofReal_le_iff_le_toReal hR_top).mp hω
    have hS_meas : NullMeasurableSet S P :=
      (hA.nullMeasurableSet_preimage measurableSet_Iio : NullMeasurableSet (A ⁻¹' Iio 1) P)
    have hae_imp : ∀ᵐ ω ∂P, ω ∈ S → B ω / (1 - A ω) ≤ L :=
      (ae_restrict_iff'₀ hS_meas).mp hae_S
    have hB_le_L : ∀ᵐ ω ∂P, B ω ≤ L * (1 - A ω) ∧ B ω ≤ L := by
      filter_upwards [hA_01, hA_one, hB_nn, hae_imp] with ω ⟨_, hA1⟩ h1 _ hS_imp
      rcases eq_or_lt_of_le hA1 with h_eq | h_lt
      · have hB0' := h1 h_eq
        rw [h_eq, sub_self, mul_zero, hB0']
        exact ⟨le_rfl, hL_nn⟩
      · have h1mA : 0 < 1 - A ω := sub_pos.mpr h_lt
        have hBL : B ω ≤ L * (1 - A ω) := (div_le_iff₀ h1mA).mp (hS_imp h_lt)
        exact ⟨hBL, hBL.trans (mul_le_of_le_one_right hL_nn (by linarith))⟩
    have hMom : HasFinitePosLogMoment B P := by
      rw [hasFinitePosLogMoment_iff]
      refine ⟨hB_nn, ?_⟩
      have hbd : ∀ᵐ ω ∂P, ENNReal.ofReal (max (Real.log (B ω)) 0) ≤
          ENNReal.ofReal (max (Real.log L) 0) := by
        filter_upwards [hB_nn, hB_le_L] with ω hB0 ⟨_, hBL⟩
        apply ENNReal.ofReal_le_ofReal
        by_cases hB_pos : 0 < B ω
        · exact max_le_max (Real.log_le_log hB_pos hBL) le_rfl
        · have hB_eq0 : B ω = 0 := le_antisymm (not_lt.mp hB_pos) hB0
          simp [hB_eq0]
      exact (lintegral_mono_ae hbd).trans_lt (by simp [lintegral_const])
    let μAB := P.map (fun ω ↦ (A ω, B ω))
    have hidAB : IdentDistrib (fun ω ↦ (A ω, B ω)) id P μAB :=
      ⟨hA.prodMk hB, measurable_id.aemeasurable, Measure.map_id.symm⟩
    have hDrift' := (IdentDistrib.hasNegLogDrift_iff (hidAB.comp measurable_fst)).mp hDrift
    have hMom' := (IdentDistrib.hasFinitePosLogMoment_iff (hidAB.comp measurable_snd)).mp hMom
    have hmapX : P.map X = perpetuityLaw μAB := hLaw.eq_perpetuityLaw hDrift' hMom'
    let Q := Measure.infinitePi fun _ : ℕ ↦ μAB
    have hm_set :
        MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ L * (1 - p.1)} :=
      (measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_le measurable_fst measurable_const).inter
          ((measurableSet_le measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd
              (measurable_const.mul (measurable_const.sub measurable_fst)))))
    have hae_coord : ∀ᵐ p ∂μAB, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ L * (1 - p.1) := by
      rw [ae_map_iff (hA.prodMk hB) hm_set]
      filter_upwards [hA_01, hB_nn, hB_le_L] with ω ⟨h0, h1⟩ hBn ⟨hBL, _⟩
      exact ⟨h0, h1, hBn, hBL⟩
    have hae_Q_coords : ∀ᵐ z ∂Q, ∀ k : ℕ,
        0 ≤ (z k).1 ∧ (z k).1 ≤ 1 ∧ 0 ≤ (z k).2 ∧ (z k).2 ≤ L * (1 - (z k).1) := by
      rw [ae_all_iff]; intro k
      have hidk : IdentDistrib (fun z : ℕ → ℝ × ℝ ↦ z k) id Q μAB :=
        ⟨(measurable_pi_apply k).aemeasurable, measurable_id.aemeasurable,
          (Measure.infinitePi_map_eval _ k).trans Measure.map_id.symm⟩
      exact hidk.symm.ae_snd hm_set hae_coord
    have hIndep_can := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μAB)
    have hIdent_can : ∀ k, IdentDistrib (fun z : ℕ → ℝ × ℝ ↦ ((z k).1, (z k).2))
        (fun z ↦ ((z 0).1, (z 0).2)) Q Q := fun k ↦ Measure.identDistrib_eval_infinitePi μAB k 0
    have hid0 : IdentDistrib (fun z : ℕ → ℝ × ℝ ↦ z 0) id Q μAB :=
      ⟨(measurable_pi_apply 0).aemeasurable, measurable_id.aemeasurable,
        (Measure.infinitePi_map_eval _ 0).trans Measure.map_id.symm⟩
    have hSum : ∀ᵐ z ∂Q,
        Summable (fun k : ℕ ↦ (z k).2 * ∏ j ∈ Finset.range k, (z j).1) :=
      ae_summable_perpetuity_of_hasNegLogDrift
        (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
        (measurable_snd.comp (measurable_pi_apply 0)).aemeasurable
        ((IdentDistrib.hasNegLogDrift_iff (hid0.comp measurable_fst)).mpr hDrift')
        ((IdentDistrib.hasFinitePosLogMoment_iff (hid0.comp measurable_snd)).mpr hMom')
        hIndep_can hIdent_can
    have hS_le : ∀ᵐ z ∂Q,
        perpetuitySeries (fun k z' ↦ (z' k).1) (fun k z' ↦ (z' k).2) z ≤ L := by
      filter_upwards [hae_Q_coords, hSum] with z hz hsum
      have hpart : ∀ n : ℕ,
          ∑ k ∈ Finset.range n, (z k).2 * ∏ j ∈ Finset.range k, (z j).1 ≤ L := fun n ↦ by
        have hterm : ∀ k ∈ Finset.range n,
            (z k).2 * ∏ j ∈ Finset.range k, (z j).1 ≤
              L * (∏ j ∈ Finset.range k, (z j).1 - ∏ j ∈ Finset.range (k + 1), (z j).1) := by
          intro k _
          have hp_nn := Finset.prod_nonneg (s := Finset.range k) fun j _ ↦ (hz j).1
          rw [Finset.prod_range_succ]
          calc (z k).2 * ∏ j ∈ Finset.range k, (z j).1
            _ ≤ (L * (1 - (z k).1)) * ∏ j ∈ Finset.range k, (z j).1 :=
              mul_le_mul_of_nonneg_right (hz k).2.2.2 hp_nn
            _ = L * (∏ j ∈ Finset.range k, (z j).1 -
                  (∏ j ∈ Finset.range k, (z j).1) * (z k).1) := by ring
        calc ∑ k ∈ Finset.range n, (z k).2 * ∏ j ∈ Finset.range k, (z j).1
          _ ≤ ∑ k ∈ Finset.range n,
                L * (∏ j ∈ Finset.range k, (z j).1 - ∏ j ∈ Finset.range (k + 1), (z j).1) :=
            Finset.sum_le_sum hterm
          _ = L * ∑ k ∈ Finset.range n,
                (∏ j ∈ Finset.range k, (z j).1 - ∏ j ∈ Finset.range (k + 1), (z j).1) := by
            rw [← Finset.mul_sum]
          _ = L * (1 - ∏ j ∈ Finset.range n, (z j).1) := by
            rw [Finset.sum_range_sub' (fun k ↦ ∏ j ∈ Finset.range k, (z j).1) n,
              Finset.range_zero, Finset.prod_empty]
          _ ≤ L * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hL_nn
            linarith [Finset.prod_nonneg (s := Finset.range n) (fun j _ ↦ (hz j).1)]
          _ = L := mul_one L
      rw [perpetuitySeries_def]
      exact le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hpart)
    have hX_le_L : ∀ᵐ ω ∂P, X ω ≤ L := by
      have hS_meas : Measurable (perpetuitySeries (fun k (z : ℕ → ℝ × ℝ) ↦ (z k).1)
          (fun k z ↦ (z k).2)) := measurable_perpetuitySeries
        (fun k ↦ measurable_fst.comp (measurable_pi_apply k))
        (fun k ↦ measurable_snd.comp (measurable_pi_apply k))
      have h_law_le : ∀ᵐ x ∂perpetuityLaw μAB, x ≤ L := by
        rw [perpetuityLaw_def, ae_map_iff hS_meas.aemeasurable measurableSet_Iic]
        exact hS_le
      rw [← hmapX, ae_map_iff hX measurableSet_Iic] at h_law_le
      exact h_law_le
    refine essSup_le_of_ae_le R ?_
    filter_upwards [hX_le_L] with ω hω
    exact (ENNReal.ofReal_le_iff_le_toReal hR_top).mpr hω

private lemma cond_essSup_ofReal_le_of_isPerpetuityFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B X : Ω → ℝ}
    (hPerp : IsPerpetuityFun A B X P)
    (hA_01 : ∀ᵐ ω ∂P, 0 ≤ A ω ∧ A ω ≤ 1)
    (hX_nn : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    essSup (fun ω ↦ ENNReal.ofReal (B ω / (1 - A ω))) (P[|{ω | A ω < 1}]) ≤
      essSup (fun ω ↦ ENNReal.ofReal (X ω)) P := by
  let S : Set Ω := {ω | A ω < 1}
  set M : ℝ≥0∞ := essSup (fun ω ↦ ENNReal.ofReal (X ω)) P
  by_cases hM_top : M = ⊤
  · rw [hM_top]; exact le_top
  · set m : ℝ := M.toReal
    have hm_nn : 0 ≤ m := ENNReal.toReal_nonneg
    have hX_le_m : ∀ᵐ ω ∂P, X ω ≤ m := by
      have hae : ∀ᵐ ω ∂P, ENNReal.ofReal (X ω) ≤ M := ae_le_essSup
      filter_upwards [hae] with ω hω
      exact (ENNReal.ofReal_le_iff_le_toReal hM_top).mp hω
    have hinv_ne_zero : (P S)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top P S)
    suffices h_ae_S : ∀ᵐ ω ∂P.restrict S, B ω / (1 - A ω) ≤ m by
      refine essSup_le_of_ae_le M ?_
      have h_res : ∀ᵐ ω ∂P.restrict S, ENNReal.ofReal (B ω / (1 - A ω)) ≤ M := by
        filter_upwards [h_ae_S] with ω hω
        exact (ENNReal.ofReal_le_iff_le_toReal hM_top).mpr hω
      change (fun ω ↦ ENNReal.ofReal (B ω / (1 - A ω))) ≤ᵐ[(P S)⁻¹ • P.restrict S] fun _ ↦ M
      rwa [Measure.ae_ennreal_smul_measure_eq hinv_ne_zero]
    obtain ⟨hA, hB, hX, _, hLaw⟩ := isPerpetuityFun_iff_isPerpetuityLaw.mp hPerp
    have hId : IdentDistrib X (fun ω ↦ A ω * X ω + B ω) P P :=
      (isPerpetuityFun_iff.mp hPerp).2.2.2.2
    let μAB := P.map (fun ω ↦ (A ω, B ω))
    let μX := P.map X
    have hS_meas : NullMeasurableSet S P :=
      (hA.nullMeasurableSet_preimage measurableSet_Iio : NullMeasurableSet (A ⁻¹' Iio 1) P)
    rw [ae_restrict_iff'₀ hS_meas]
    by_cases hm0 : m = 0
    · have hX_eq0 : ∀ᵐ ω ∂P, X ω = 0 := by
        filter_upwards [hX_nn, hX_le_m] with ω h0 hm
        linarith [hm0]
      have hId_X0 : ∀ᵐ ω ∂P, A ω * X ω + B ω = 0 :=
        hId.ae_snd (measurableSet_singleton 0) hX_eq0
      have hB_eq0 : ∀ᵐ ω ∂P, B ω = 0 := by
        filter_upwards [hId_X0, hX_eq0] with ω hsum hx0
        simpa [hx0] using hsum
      filter_upwards [hB_eq0] with ω hb0 _
      rw [hb0, zero_div, hm0]
    · have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (Ne.symm hm0)
      have hμX_gt_m : μX (Ioi m) = 0 := by
        rw [Measure.map_apply_of_aemeasurable hX measurableSet_Ioi]
        refine measure_mono_null (t := {ω | ¬ X ω ≤ m}) ?_ (ae_iff.mp hX_le_m)
        intro ω hω hle
        rw [Set.mem_preimage, Set.mem_Ioi] at hω
        exact hle.not_gt hω
      have h_forall_q : ∀ q : ℕ, ∀ᵐ ω ∂P, ω ∈ S → B ω / (1 - A ω) ≤ m + 1 / ((q : ℝ) + 1) := by
        intro q
        set c : ℝ := m + 1 / ((q : ℝ) + 1)
        have hc_gt : m < c := by
          dsimp [c]; linarith [show (0 : ℝ) < 1 / ((q : ℝ) + 1) by positivity]
        have hE_k : ∀ k : ℕ,
            μAB {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 - 1 / ((k : ℝ) + 1) ∧ c * (1 - p.1) < p.2} = 0 := by
          intro k
          set δ : ℝ := 1 / ((k : ℝ) + 1)
          have hδ_pos : 0 < δ := by dsimp [δ]; positivity
          set ε : ℝ := min (m / 2) ((c - m) * δ)
          have hε_pos : 0 < ε := lt_min (half_pos hm_pos) (mul_pos (sub_pos.mpr hc_gt) hδ_pos)
          have hmε_pos : 0 < m - ε := by linarith [min_le_left (m / 2) ((c - m) * δ)]
          have hμX_pos : μX (Ioi (m - ε)) ≠ 0 := by
            intro hzero
            have hle_mε : M ≤ ENNReal.ofReal (m - ε) := by
              refine essSup_le_of_ae_le _ ?_
              have hpre : P {ω | m - ε < X ω} = 0 := by
                change P (X ⁻¹' Ioi (m - ε)) = 0
                rwa [← Measure.map_apply_of_aemeasurable hX measurableSet_Ioi]
              have hae_le : ∀ᵐ ω ∂P, X ω ≤ m - ε := by
                rw [ae_iff]; simpa only [not_le] using hpre
              exact hae_le.mono fun _ hω ↦ ENNReal.ofReal_le_ofReal hω
            have hm_le : m ≤ m - ε := by
              have h1 := ENNReal.ofReal_toReal hM_top
              rw [← h1] at hle_mε
              exact (ENNReal.ofReal_le_ofReal_iff hmε_pos.le).mp hle_mε
            linarith
          let Ek : Set (ℝ × ℝ) :=
            {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 - δ ∧ c * (1 - p.1) < p.2}
          by_contra hEk_pos
          have hsub : Ek ×ˢ Ioi (m - ε) ⊆
              {r : (ℝ × ℝ) × ℝ | m < r.1.1 * r.2 + r.1.2} := by
            rintro ⟨⟨a, b⟩, x⟩ ⟨⟨ha0, haδ, hbc⟩, hx⟩
            rw [Set.mem_ofPred_eq]
            have ha1 : a ≤ 1 := by linarith
            have h1ma : δ ≤ 1 - a := by linarith
            have hstep1 : a * (m - ε) ≤ a * x :=
              mul_le_mul_of_nonneg_left (le_of_lt hx) ha0
            have hstep2 : (c - m) * δ ≤ (c - m) * (1 - a) :=
              mul_le_mul_of_nonneg_left h1ma (sub_pos.mpr hc_gt).le
            have hstep3 : a * ε ≤ ε := mul_le_of_le_one_left hε_pos.le ha1
            have hstep4 : ε ≤ (c - m) * δ := min_le_right _ _
            nlinarith
          have hφ : Measurable (fun r : (ℝ × ℝ) × ℝ ↦ r.1.1 * r.2 + r.1.2) := by fun_prop
          have hprod_le : (μAB.prod μX) (Ek ×ˢ Ioi (m - ε)) ≤ μX (Ioi m) := by
            calc (μAB.prod μX) (Ek ×ˢ Ioi (m - ε))
              _ ≤ (μAB.prod μX) ((fun r : (ℝ × ℝ) × ℝ ↦ r.1.1 * r.2 + r.1.2) ⁻¹' Ioi m) :=
                measure_mono hsub
              _ = ((μAB.prod μX).map (fun r : (ℝ × ℝ) × ℝ ↦ r.1.1 * r.2 + r.1.2)) (Ioi m) :=
                (Measure.map_apply hφ measurableSet_Ioi).symm
              _ = μX (Ioi m) := by rw [← hLaw.map_eq]
          rw [Measure.prod_prod, hμX_gt_m] at hprod_le
          exact mul_ne_zero hEk_pos hμX_pos (nonpos_iff_eq_zero.mp hprod_le)
        have hE_union : μAB {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < 1 ∧ c * (1 - p.1) < p.2} = 0 := by
          have hunion : {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < 1 ∧ c * (1 - p.1) < p.2} ⊆
              ⋃ k : ℕ, {p : ℝ × ℝ |
                0 ≤ p.1 ∧ p.1 ≤ 1 - 1 / ((k : ℝ) + 1) ∧ c * (1 - p.1) < p.2} := by
            rintro ⟨a, b⟩ ⟨ha0, ha1, hbc⟩
            obtain ⟨k, _⟩ := exists_nat_one_div_lt (sub_pos.mpr ha1)
            refine Set.mem_iUnion.mpr ⟨k, ha0, by linarith, hbc⟩
          exact measure_mono_null hunion (measure_iUnion_null hE_k)
        have hP_pre : P {ω | 0 ≤ A ω ∧ A ω < 1 ∧ c * (1 - A ω) < B ω} = 0 := by
          have hmE :
              MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < 1 ∧ c * (1 - p.1) < p.2} :=
            (measurableSet_le measurable_const measurable_fst).inter
              ((measurableSet_lt measurable_fst measurable_const).inter
                (measurableSet_lt (measurable_const.mul (measurable_const.sub measurable_fst))
                  measurable_snd))
          change P ((fun ω ↦ (A ω, B ω)) ⁻¹'
            {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < 1 ∧ c * (1 - p.1) < p.2}) = 0
          rwa [← Measure.map_apply_of_aemeasurable (hA.prodMk hB) hmE]
        have hnull : P {ω | ω ∈ S ∧ c < B ω / (1 - A ω)} = 0 := by
          have hsub : {ω | ω ∈ S ∧ c < B ω / (1 - A ω)} ⊆
              {ω | ¬ (0 ≤ A ω)} ∪ {ω | 0 ≤ A ω ∧ A ω < 1 ∧ c * (1 - A ω) < B ω} := by
            intro ω ⟨hS, hdiv⟩
            by_cases h0 : 0 ≤ A ω
            · exact Or.inr ⟨h0, hS, (lt_div_iff₀ (sub_pos.mpr hS)).mp hdiv⟩
            · exact Or.inl h0
          exact measure_mono_null hsub
            (measure_union_null (ae_iff.mp (hA_01.mono fun _ h ↦ h.1)) hP_pre)
        have hae_not : ∀ᵐ ω ∂P, ¬ (ω ∈ S ∧ c < B ω / (1 - A ω)) := by
          rw [ae_iff]; simpa only [not_not] using hnull
        filter_upwards [hae_not] with ω hω hS
        exact not_lt.mp fun hlt ↦ hω ⟨hS, hlt⟩
      filter_upwards [ae_all_iff.2 h_forall_q] with ω hω hS
      have htend : Tendsto (fun q : ℕ ↦ m + 1 / ((q : ℝ) + 1)) atTop (𝓝 m) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun q : ℕ ↦ 1 / ((q : ℝ) + 1)) atTop (𝓝 0))
      exact le_of_tendsto_of_tendsto' (tendsto_const_nhds (f := atTop)) htend (fun q ↦ hω q hS)

/-- Conditional essential supremum formula for a sub-unit nonnegative perpetuity triple
`(A, B, X)`:
`essSup (ofReal ∘ X) P = essSup (fun ω ↦ ofReal (B ω / (1 - A ω))) (P[|{ω | A ω < 1}])`. -/
theorem essSup_ofReal_eq_cond_of_isPerpetuityFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B X : Ω → ℝ}
    (hPerp : IsPerpetuityFun A B X P)
    (hA_01 : ∀ᵐ ω ∂P, 0 ≤ A ω ∧ A ω ≤ 1)
    (hA_one : ∀ᵐ ω ∂P, A ω = 1 → B ω = 0)
    (hB_nn : ∀ᵐ ω ∂P, 0 ≤ B ω)
    (hX_nn : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (hA_lt : P {ω | A ω < 1} ≠ 0) :
    essSup (fun ω ↦ ENNReal.ofReal (X ω)) P =
      essSup (fun ω ↦ ENNReal.ofReal (B ω / (1 - A ω))) (P[|{ω | A ω < 1}]) :=
  le_antisymm (essSup_ofReal_le_of_isPerpetuityFun_sub_unit hPerp hA_01 hA_one hB_nn hA_lt)
    (cond_essSup_ofReal_le_of_isPerpetuityFun hPerp hA_01 hX_nn)

/-- Unconditional essential supremum formula when `0 ≤ A < 1` almost surely. -/
theorem essSup_ofReal_eq_of_isPerpetuityFun_ae_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B X : Ω → ℝ}
    (hPerp : IsPerpetuityFun A B X P)
    (hA_01 : ∀ᵐ ω ∂P, 0 ≤ A ω ∧ A ω < 1)
    (hB_nn : ∀ᵐ ω ∂P, 0 ≤ B ω)
    (hX_nn : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    essSup (fun ω ↦ ENNReal.ofReal (X ω)) P =
      essSup (fun ω ↦ ENNReal.ofReal (B ω / (1 - A ω))) P := by
  have hS_null : P {ω | ¬ A ω < 1} = 0 := ae_iff.mp (hA_01.mono fun _ h ↦ h.2)
  have hS_univ : ({ω | A ω < 1} : Set Ω) =ᵐ[P] univ := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun _ ⟨_, hne⟩ ↦ hne (Set.mem_univ _)) measure_empty, ?_⟩
    exact measure_mono_null (fun ω ⟨_, hnot⟩ ↦ hnot) hS_null
  have hP_S : P {ω | A ω < 1} = 1 := by rw [measure_congr hS_univ, measure_univ]
  have hcond_eq : P[|{ω | A ω < 1}] = P := by
    rw [ProbabilityTheory.cond, hP_S, inv_one, one_smul, Measure.restrict_congr_set hS_univ,
      Measure.restrict_univ]
  have hmain := essSup_ofReal_eq_cond_of_isPerpetuityFun hPerp
    (hA_01.mono fun _ h ↦ ⟨h.1, h.2.le⟩) (hA_01.mono fun _ h h_eq ↦ absurd h_eq h.2.ne)
    hB_nn hX_nn (by rw [hP_S]; exact one_ne_zero)
  rwa [hcond_eq] at hmain

private lemma bernoulliHalf_apply_true :
    bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ {true} = 1 / 2 := by
  have ht := bernoulliMeasure_apply_of_mem_of_notMem (x := true) (y := false)
    (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) (measurableSet_singleton true) rfl
    (by simp)
  rw [ht, ENNReal.coe_nnreal_eq]
  change ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2
  rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private lemma bernoulliHalf_apply_false :
    bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ {false} = 1 / 2 := by
  have hf := bernoulliMeasure_apply_of_notMem_of_mem (x := true) (y := false)
    (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) (measurableSet_singleton false) (by simp) rfl
  rw [hf, ENNReal.coe_nnreal_eq]
  change ENNReal.ofReal (1 - 1 / 2 : ℝ) = 1 / 2
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private lemma bernoulliShift_isPerpetuityFun (a : Bool → ℝ)
    (hDrift : HasNegLogDrift (fun z : ℕ → Bool ↦ a (z 0))
      (Measure.infinitePi fun _ : ℕ ↦
        bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)) :
    let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ μ₀
    let A : (ℕ → Bool) → ℝ := fun z ↦ a (z 0)
    let B : (ℕ → Bool) → ℝ := fun _ ↦ 1
    let X : (ℕ → Bool) → ℝ := perpetuitySeries (fun k z ↦ a (z (k + 1))) (fun _ _ ↦ 1)
    IsPerpetuityFun A B X P ∧ HasFinitePosLogMoment B P := by
  intro μ₀ P A B X
  have hμ₀ : IsProbabilityMeasure μ₀ := by dsimp [μ₀]; infer_instance
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have ha_meas : Measurable a := Measurable.of_discrete
  have hA_meas : Measurable A := ha_meas.comp (measurable_pi_apply 0)
  have hB_meas : Measurable B := measurable_const
  have hX_meas : Measurable X :=
    measurable_perpetuitySeries (fun k ↦ ha_meas.comp (measurable_pi_apply (k + 1)))
      (fun _ ↦ measurable_const)
  have hMom : HasFinitePosLogMoment B P := by
    rw [hasFinitePosLogMoment_iff]
    exact ⟨ae_of_all _ fun _ ↦ zero_le_one, by simp [B, Real.log_one]⟩
  have hdisj : Disjoint (Set.range (fun _ : Unit ↦ (0 : ℕ))) (Set.range Nat.succ) := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨⟩, rfl⟩ ⟨m, hm⟩; exact Nat.succ_ne_zero m hm
  have hpair_unit := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ μ₀)
    Nat.succ_injective hdisj
  let θ : (ℕ → Bool) → (ℕ → Bool) := fun z k ↦ z (k + 1)
  have hθ_meas : Measurable θ := measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k + 1)
  have hθ_mp : MeasurePreserving θ P P := by
    refine ⟨hθ_meas, ?_⟩
    have hcompθ : θ = Prod.snd ∘ fun z : ℕ → Bool ↦ (fun _ : Unit ↦ z 0, θ z) := rfl
    rw [hcompθ, ← Measure.map_map measurable_snd
      ((measurable_pi_iff.2 fun _ ↦ measurable_pi_apply 0).prodMk hθ_meas),
      hpair_unit]
    exact Measure.snd_prod
  have hind0 : IndepFun (fun z : ℕ → Bool ↦ z 0) θ P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
      hθ_meas.aemeasurable]
    let eu : (Unit → Bool) → Bool := fun u ↦ u ()
    have heu : Measurable eu := measurable_pi_apply ()
    have hcomp : (fun z : ℕ → Bool ↦ (z 0, θ z)) =
        Prod.map eu id ∘ fun z : ℕ → Bool ↦ (fun _ : Unit ↦ z 0, θ z) := rfl
    have hmap_0 : P.map (fun z : ℕ → Bool ↦ z 0) = (P.map fun z (_ : Unit) ↦ z 0).map eu := by
      rw [Measure.map_map heu (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply 0)]; rfl
    rw [hcomp, ← Measure.map_map (heu.prodMap measurable_id)
      ((measurable_pi_iff.2 fun _ ↦ measurable_pi_apply 0).prodMk hθ_meas),
      hpair_unit, ← Measure.map_prod_map _ _ heu measurable_id, Measure.map_id, hmap_0,
      hθ_mp.map_eq]
  have hIndep_ABX : IndepFun (fun z ↦ (A z, B z)) X P := by
    let S0 : (ℕ → Bool) → ℝ := perpetuitySeries (fun k z ↦ a (z k)) (fun _ _ ↦ 1)
    have hS0_meas : Measurable S0 :=
      measurable_perpetuitySeries (fun k ↦ ha_meas.comp (measurable_pi_apply k))
        (fun _ ↦ measurable_const)
    have hcomp_L : (fun z ↦ (A z, B z)) =
        (fun b ↦ (a b, (1 : ℝ))) ∘ (fun z : ℕ → Bool ↦ z 0) := rfl
    have hcomp_R : X = S0 ∘ θ := by
      ext z
      change perpetuitySeries (fun k z' ↦ a (z' (k + 1))) (fun _ _ ↦ 1) z =
        perpetuitySeries (fun k z' ↦ a (z' k)) (fun _ _ ↦ 1) (θ z)
      simp_rw [perpetuitySeries_def]; rfl
    rw [hcomp_L, hcomp_R]
    exact hind0.comp (ha_meas.prodMk measurable_const) hS0_meas
  have hIndep_X_shift : iIndepFun (fun k (z : ℕ → Bool) ↦ (a (z (k + 1)), (1 : ℝ))) P :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ₀)).comp
      (fun _ b ↦ (a b, (1 : ℝ))) fun _ ↦ ha_meas.prodMk measurable_const).precomp
      Nat.succ_injective
  refine ⟨?_, hMom⟩
  rw [isPerpetuityFun_iff]
  refine ⟨hA_meas.aemeasurable, hB_meas.aemeasurable, hX_meas.aemeasurable, hIndep_ABX, ?_⟩
  have hmapX_law : P.map X = perpetuityLaw (P.map (fun z ↦ (A z, B z))) := by
    let W : (ℕ → Bool) → ℕ → ℝ × ℝ := fun z k ↦ (a (z (k + 1)), 1)
    have hW_meas : ∀ k, Measurable (W · k) :=
      fun k ↦ (ha_meas.comp (measurable_pi_apply (k + 1))).prodMk measurable_const
    have hW_map : P.map W =
        Measure.infinitePi (fun _ : ℕ ↦ P.map (fun z ↦ (A z, B z))) := by
      rw [hIndep_X_shift.map_fun_eq_infinitePi_map hW_meas]
      congr 1; funext k
      exact ((Measure.identDistrib_eval_infinitePi μ₀ (k + 1) 0).comp
        (ha_meas.prodMk measurable_const)).map_eq
    have hS_can : Measurable (perpetuitySeries (fun k (u : ℕ → ℝ × ℝ) ↦ (u k).1)
        (fun k u ↦ (u k).2)) := measurable_perpetuitySeries
      (fun k ↦ measurable_fst.comp (measurable_pi_apply k))
      (fun k ↦ measurable_snd.comp (measurable_pi_apply k))
    have hcompX : X =
        perpetuitySeries (fun k (u : ℕ → ℝ × ℝ) ↦ (u k).1) (fun k u ↦ (u k).2) ∘ W := by
      ext z
      change perpetuitySeries (fun k z' ↦ a (z' (k + 1))) (fun _ _ ↦ 1) z =
        perpetuitySeries (fun k u ↦ (u k).1) (fun k u ↦ (u k).2) (fun k ↦ (a (z (k + 1)), 1))
      simp_rw [perpetuitySeries_def]
    rw [hcompX, ← Measure.map_map hS_can (measurable_pi_iff.2 hW_meas), hW_map,
      ← perpetuityLaw_def]
  have hidAB : IdentDistrib (fun z ↦ (A z, B z)) id P (P.map (fun z ↦ (A z, B z))) :=
    ⟨(hA_meas.prodMk hB_meas).aemeasurable, measurable_id.aemeasurable, Measure.map_id.symm⟩
  have hLaw_can := isPerpetuityLaw_perpetuityLaw (P.map (fun z ↦ (A z, B z)))
    ((IdentDistrib.hasNegLogDrift_iff (hidAB.comp measurable_fst)).mp hDrift)
    ((IdentDistrib.hasFinitePosLogMoment_iff (hidAB.comp measurable_snd)).mp hMom)
  rw [← hmapX_law] at hLaw_can
  exact (isPerpetuityFun_iff.mp ((isPerpetuityFun_iff_isPerpetuityLaw).mpr
    ⟨hA_meas.aemeasurable, hB_meas.aemeasurable, hX_meas.aemeasurable,
      hIndep_ABX, hLaw_can⟩)).2.2.2.2

private lemma bernoulliShift_essSup_top (a : Bool → ℝ)
    (ha_nn : ∀ b, 0 ≤ a b) (ha_true : 1 ≤ a true)
    (hDrift : HasNegLogDrift (fun z : ℕ → Bool ↦ a (z 0))
      (Measure.infinitePi fun _ : ℕ ↦
        bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)) :
    let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ μ₀
    let X : (ℕ → Bool) → ℝ := perpetuitySeries (fun k z ↦ a (z (k + 1))) (fun _ _ ↦ 1)
    essSup (fun z ↦ ENNReal.ofReal (X z)) P = ⊤ := by
  intro μ₀ P X
  have hμ₀ : IsProbabilityMeasure μ₀ := by dsimp [μ₀]; infer_instance
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have ha_meas : Measurable a := Measurable.of_discrete
  have hA_meas : Measurable (fun z : ℕ → Bool ↦ a (z 0)) :=
    ha_meas.comp (measurable_pi_apply 0)
  have hMom : HasFinitePosLogMoment (fun _ : ℕ → Bool ↦ (1 : ℝ)) P := by
    rw [hasFinitePosLogMoment_iff]; exact ⟨ae_of_all _ fun _ ↦ zero_le_one, by simp [Real.log_one]⟩
  have hIndep_seq : iIndepFun (fun k (z : ℕ → Bool) ↦ (a (z k), (1 : ℝ))) P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ₀)).comp
      (fun _ b ↦ (a b, (1 : ℝ))) fun _ ↦ ha_meas.prodMk measurable_const
  have hSum_X :
      ∀ᵐ z ∂P, Summable (fun k : ℕ ↦ (1 : ℝ) * ∏ j ∈ Finset.range k, a (z (j + 1))) := by
    have hdisj : Disjoint (Set.range (fun _ : Unit ↦ (0 : ℕ))) (Set.range Nat.succ) := by
      rw [Set.disjoint_left]; rintro _ ⟨⟨⟩, rfl⟩ ⟨m, hm⟩; exact Nat.succ_ne_zero m hm
    have hpair_unit := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ μ₀)
      Nat.succ_injective hdisj
    let θ : (ℕ → Bool) → (ℕ → Bool) := fun z k ↦ z (k + 1)
    have hθ_meas : Measurable θ := measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k + 1)
    have hθ_mp : MeasurePreserving θ P P := by
      refine ⟨hθ_meas, ?_⟩
      have hcompθ : θ = Prod.snd ∘ fun z : ℕ → Bool ↦ (fun _ : Unit ↦ z 0, θ z) := rfl
      rw [hcompθ, ← Measure.map_map measurable_snd
        ((measurable_pi_iff.2 fun _ ↦ measurable_pi_apply 0).prodMk hθ_meas),
        hpair_unit]
      exact Measure.snd_prod
    have hSum_seq := ae_summable_perpetuity_of_hasNegLogDrift hA_meas.aemeasurable
      measurable_const.aemeasurable hDrift hMom hIndep_seq (fun k ↦
        (Measure.identDistrib_eval_infinitePi μ₀ k 0).comp (ha_meas.prodMk measurable_const))
    exact hθ_mp.quasiMeasurePreserving.ae hSum_seq
  rw [eq_top_iff, essSup_eq_sInf]
  refine le_sInf fun b hb ↦ ?_
  rw [Set.mem_ofPred_eq] at hb
  by_contra hbt
  have hb_top : b < ⊤ := lt_top_iff_ne_top.mpr fun heq ↦ hbt (by rw [heq])
  obtain ⟨N, hN⟩ := exists_nat_gt b.toReal
  let CN : Set (ℕ → Bool) := {z | ∀ j ∈ Finset.range N, z (j + 1) = true}
  have hCN_pos : P CN ≠ 0 := by
    let fN : (ℕ → Bool) → (Fin N → Bool) := fun z j ↦ z (j.1 + 1)
    have hfN_inj : Function.Injective (fun j : Fin N ↦ j.1 + 1) := fun j₁ j₂ h ↦
      Fin.ext (Nat.succ.inj h)
    have hmap_fN : P.map fN = Measure.pi (fun _ : Fin N ↦ μ₀) := by
      rw [((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ₀)).precomp
        hfN_inj).map_fun_eq_pi_map (fun _ ↦ (measurable_pi_apply _).aemeasurable)]
      congr 1; funext j; exact Measure.infinitePi_map_eval _ _
    have hCN_eq : CN = fN ⁻¹' (Set.univ.pi fun _ : Fin N ↦ ({true} : Set Bool)) := by
      ext z
      rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi]
      refine ⟨fun hz j _ ↦ hz j.1 (Finset.mem_range.mpr j.2), fun hz j hj ↦
        hz ⟨j, Finset.mem_range.mp hj⟩ (Set.mem_univ _)⟩
    rw [hCN_eq, ← Measure.map_apply (measurable_pi_iff.2 fun j ↦ measurable_pi_apply (j.1 + 1))
      (.univ_pi fun _ ↦ measurableSet_singleton true), hmap_fN, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_fin]
    change μ₀ {true} ^ N ≠ 0
    rw [bernoulliHalf_apply_true]
    exact pow_ne_zero N (by norm_num)
  have hCN_sub : CN ∩ {z | Summable (fun k : ℕ ↦ (1 : ℝ) * ∏ j ∈ Finset.range k, a (z (j + 1)))} ⊆
      {z | b < ENNReal.ofReal (X z)} := by
    intro z ⟨hzCN, hzSum⟩
    rw [Set.mem_ofPred_eq]
    have hpart : (N : ℝ) ≤ X z := by
      have hsum_ge :
          ∑ k ∈ Finset.range N, ((1 : ℝ) * ∏ j ∈ Finset.range k, a (z (j + 1))) ≤ X z := by
        change ∑ k ∈ Finset.range N, ((1 : ℝ) * ∏ j ∈ Finset.range k, a (z (j + 1))) ≤
          perpetuitySeries (fun k z ↦ a (z (k + 1))) (fun _ _ ↦ 1) z
        rw [perpetuitySeries_def]
        exact hzSum.sum_le_tsum (Finset.range N) fun k _ ↦ mul_nonneg zero_le_one
          (Finset.prod_nonneg fun j _ ↦ ha_nn _)
      have hterm_ge : ∑ _k ∈ Finset.range N, (1 : ℝ) ≤
          ∑ k ∈ Finset.range N, ((1 : ℝ) * ∏ j ∈ Finset.range k, a (z (j + 1))) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkN := Finset.mem_range.mp hk
        have hprod_ge : (1 : ℝ) ≤ ∏ j ∈ Finset.range k, a (z (j + 1)) := by
          have hmem : ∀ j ∈ Finset.range k, (1 : ℝ) ≤ a (z (j + 1)) := fun j hj ↦ by
            have hjN : j ∈ Finset.range N :=
              Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans hkN)
            rw [Set.mem_ofPred_eq] at hzCN
            rw [hzCN j hjN]
            exact ha_true
          have haux : ∀ m : ℕ, (∀ j ∈ Finset.range m, (1 : ℝ) ≤ a (z (j + 1))) →
              (1 : ℝ) ≤ ∏ j ∈ Finset.range m, a (z (j + 1)) := by
            intro m hm; induction m with
            | zero => simp
            | succ m ih =>
              rw [Finset.prod_range_succ]
              have h1 := ih fun j hj ↦ hm j (Finset.mem_range.mpr
                (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
              have h2 := hm m (Finset.self_mem_range_succ m)
              nlinarith
          exact haux k hmem
        linarith
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hterm_ge
      exact hterm_ge.trans hsum_ge
    have hbt_lt : b < ENNReal.ofReal (N : ℝ) :=
      (ENNReal.lt_ofReal_iff_toReal_lt hb_top.ne).mpr hN
    exact hbt_lt.trans_le (ENNReal.ofReal_le_ofReal hpart)
  have h_inter_pos :
      P (CN ∩ {z | Summable (fun k : ℕ ↦ (1 : ℝ) * ∏ j ∈ Finset.range k, a (z (j + 1)))}) ≠ 0 := by
    have hnull_compl : P {z : ℕ → Bool |
        ¬ Summable (fun k : ℕ ↦ (1 : ℝ) * ∏ j ∈ Finset.range k, a (z (j + 1)))} = 0 :=
      ae_iff.mp hSum_X
    intro h0_zero
    have hsub_u : CN ⊆
        (CN ∩ {z | Summable (fun k : ℕ ↦ (1 : ℝ) * ∏ j ∈ Finset.range k, a (z (j + 1)))}) ∪
          {z | ¬ Summable (fun k : ℕ ↦ (1 : ℝ) * ∏ j ∈ Finset.range k, a (z (j + 1)))} :=
      fun z hz ↦ by
        by_cases hs : Summable fun k : ℕ ↦ (1 : ℝ) * ∏ j ∈ Finset.range k, a (z (j + 1))
        · exact Or.inl ⟨hz, hs⟩
        · exact Or.inr hs
    have hle : P CN ≤ 0 := calc P CN
      _ ≤ P ((CN ∩ {z | Summable (fun k : ℕ ↦ (1 : ℝ) * ∏ j ∈ Finset.range k, a (z (j + 1)))}) ∪
          {z | ¬ Summable (fun k : ℕ ↦ (1 : ℝ) * ∏ j ∈ Finset.range k, a (z (j + 1)))}) :=
        measure_mono hsub_u
      _ ≤ P (CN ∩ {z | Summable (fun k : ℕ ↦ (1 : ℝ) * ∏ j ∈ Finset.range k, a (z (j + 1)))}) +
          P {z | ¬ Summable (fun k : ℕ ↦ (1 : ℝ) * ∏ j ∈ Finset.range k, a (z (j + 1)))} :=
        measure_union_le _ _
      _ = 0 := by rw [h0_zero, hnull_compl, add_zero]
    exact hCN_pos (nonpos_iff_eq_zero.mp hle)
  exact h_inter_pos (measure_mono_null hCN_sub hb)

/-- Sharpness counterexample for `essSup_ofReal_eq_cond_of_isPerpetuityFun`: without `A ≤ 1`,
there exists a contracting nonnegative perpetuity `(A, B, X)` with `0 < A` and `0 ≤ B` everywhere,
`P {A < 1} ≠ 0`, and `essSup (ofReal ∘ X) P = ⊤` while both the conditional and unconditional
essential suprema of `ofReal (B / (1 - A))` equal `ENNReal.ofReal (8 / 7)`. -/
theorem exists_isPerpetuityFun_essSup_ne_of_not_le_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A B X : Ω → ℝ),
      IsPerpetuityFun A B X P ∧ HasNegLogDrift A P ∧ HasFinitePosLogMoment B P ∧
        (∀ ω, 0 < A ω) ∧ (∀ ω, 0 ≤ B ω) ∧ (∀ ω, 0 ≤ X ω) ∧ P {ω | A ω < 1} ≠ 0 ∧
        essSup (fun ω ↦ ENNReal.ofReal (B ω / (1 - A ω))) (P[|{ω | A ω < 1}]) =
          ENNReal.ofReal (8 / 7) ∧
        essSup (fun ω ↦ ENNReal.ofReal (B ω / (1 - A ω))) P = ENNReal.ofReal (8 / 7) ∧
        essSup (fun ω ↦ ENNReal.ofReal (X ω)) P = ⊤ ∧
        essSup (fun ω ↦ ENNReal.ofReal (X ω)) P ≠
          essSup (fun ω ↦ ENNReal.ofReal (B ω / (1 - A ω))) (P[|{ω | A ω < 1}]) := by
  let Ω := ℕ → Bool
  let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  have hμ₀ : IsProbabilityMeasure μ₀ := by dsimp [μ₀]; infer_instance
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ μ₀
  have hP : IsProbabilityMeasure P := inferInstance
  let a : Bool → ℝ := fun b ↦ if b then 2 else 1 / 8
  let A : Ω → ℝ := fun z ↦ a (z 0)
  let B : Ω → ℝ := fun _ ↦ 1
  let X : Ω → ℝ := perpetuitySeries (fun k z ↦ a (z (k + 1))) (fun _ _ ↦ 1)
  have ha_meas : Measurable a := Measurable.of_discrete
  have hA_meas : Measurable A := ha_meas.comp (measurable_pi_apply 0)
  have ha_nn : ∀ b, 0 ≤ a b := fun b ↦ by dsimp [a]; cases b <;> norm_num
  have hA_pos : ∀ z : Ω, 0 < A z := fun z ↦ by dsimp [A, a]; cases z 0 <;> norm_num
  have hB_nn : ∀ z : Ω, 0 ≤ B z := fun _ ↦ zero_le_one
  have hX_nn : ∀ z : Ω, 0 ≤ X z := fun z ↦ by
    dsimp only [X]; rw [perpetuitySeries_def]
    exact tsum_nonneg fun k ↦ mul_nonneg zero_le_one (Finset.prod_nonneg fun j _ ↦ ha_nn _)
  have hlogA_int : Integrable (fun z ↦ Real.log (A z)) P := by
    refine Integrable.of_mem_Icc (Real.log (1 / 8)) (Real.log 2)
      (Real.measurable_log.comp hA_meas).aemeasurable (ae_of_all _ fun z ↦ ?_)
    dsimp [A, a]; cases z 0 <;> constructor <;> exact Real.log_le_log (by norm_num) (by norm_num)
  have hlog_integral : ∫ z, Real.log (A z) ∂P < 0 := by
    have heval0 : P.map (fun z : Ω ↦ z 0) = μ₀ := Measure.infinitePi_map_eval _ 0
    have hint_eq : ∫ z, Real.log (A z) ∂P = ∫ b, Real.log (a b) ∂μ₀ := by
      calc ∫ z, Real.log (A z) ∂P
        _ = ∫ b, Real.log (a b) ∂(P.map (fun z : Ω ↦ z 0)) :=
          (integral_map (μ := P) (φ := fun z : Ω ↦ z 0)
            (measurable_pi_apply 0).aemeasurable
            (Real.measurable_log.comp ha_meas).aestronglyMeasurable).symm
        _ = ∫ b, Real.log (a b) ∂μ₀ := by rw [heval0]
    rw [hint_eq, integral_fintype Integrable.of_finite]
    simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, smul_eq_mul, measureReal_def]
    change (μ₀ {true}).toReal * Real.log (a true) + (μ₀ {false}).toReal * Real.log (a false) < 0
    rw [bernoulliHalf_apply_true, bernoulliHalf_apply_false]
    have hhalf : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
    rw [hhalf]
    dsimp [a]; norm_num
    have h18 : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) := by norm_num
    have hlog_calc : (1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log (1 / 8) =
        -(Real.log 2) := by
      rw [h18, Real.log_rpow zero_lt_two]; ring
    linarith [Real.log_pos one_lt_two]
  have hDrift : HasNegLogDrift A P :=
    (hasNegLogDrift_iff_integral_log_neg (ae_of_all _ hA_pos) hlogA_int).mpr hlog_integral
  obtain ⟨hPerp, hMom⟩ := bernoulliShift_isPerpetuityFun a hDrift
  have hS_prob : P {z | A z < 1} = 1 / 2 := by
    have hset : {z : Ω | A z < 1} = (fun z : Ω ↦ z 0) ⁻¹' {false} := by
      ext z
      change (a (z 0) < 1) ↔ z 0 = false
      dsimp [a]; cases z 0 <;> norm_num
    rw [hset, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton false),
      Measure.infinitePi_map_eval _ 0, bernoulliHalf_apply_false]
  have hS_ne_zero : P {z | A z < 1} ≠ 0 := by rw [hS_prob]; norm_num
  have hcond_eq : essSup (fun z ↦ ENNReal.ofReal (B z / (1 - A z))) (P[|{z | A z < 1}]) =
      ENNReal.ofReal (8 / 7) := by
    have hval : ∀ᵐ z ∂P[|{z | A z < 1}], ENNReal.ofReal (B z / (1 - A z)) =
        ENNReal.ofReal (8 / 7) := by
      have hinv : (P {z | A z < 1})⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top P _)
      have hset : {z : Ω | A z < 1} = A ⁻¹' Iio 1 := rfl
      rw [ProbabilityTheory.cond, Measure.ae_ennreal_smul_measure_eq hinv, hset,
        ae_restrict_iff' (hA_meas measurableSet_Iio)]
      refine ae_of_all _ fun z hz ↦ ?_
      have hz0 : z 0 = false := by
        dsimp [A, a] at hz
        cases h : z 0 <;> simp_all
      dsimp [B, A, a]; rw [hz0]; norm_num
    rw [essSup_congr_ae hval]
    have hne : (P[|{z | A z < 1}]) ≠ 0 := by
      intro h0
      have h1 : (P[|{z | A z < 1}]) univ = 0 := by rw [h0]; rfl
      rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at h1
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top P _)) hS_ne_zero h1
    exact essSup_const _ hne
  have huncond_eq : essSup (fun z ↦ ENNReal.ofReal (B z / (1 - A z))) P =
      ENNReal.ofReal (8 / 7) := by
    refine le_antisymm ?_ ?_
    · refine essSup_le_of_ae_le _ (ae_of_all _ fun z ↦ ?_)
      dsimp [B, A, a]
      cases z 0 with
      | false => norm_num
      | true => norm_num
    · rw [essSup_eq_sInf]
      refine le_sInf fun b hb ↦ ?_
      rw [Set.mem_ofPred_eq] at hb
      by_contra hlt
      push Not at hlt
      have hsub : {z : Ω | A z < 1} ⊆ {z : Ω | b < ENNReal.ofReal (B z / (1 - A z))} := by
        intro z hz
        have hz0 : z 0 = false := by
          dsimp [A, a] at hz
          cases h : z 0 <;> simp_all
        have hval : ENNReal.ofReal (B z / (1 - A z)) = ENNReal.ofReal (8 / 7) := by
          dsimp [B, A, a]; rw [hz0]; norm_num
        rwa [Set.mem_ofPred_eq, hval]
      exact hS_ne_zero (measure_mono_null hsub hb)
  have hX_top : essSup (fun z ↦ ENNReal.ofReal (X z)) P = ⊤ :=
    bernoulliShift_essSup_top a ha_nn (by dsimp [a]; norm_num) hDrift
  exact ⟨Ω, inferInstance, P, hP, A, B, X, hPerp, hDrift, hMom, hA_pos, hB_nn, hX_nn,
    hS_ne_zero, hcond_eq, huncond_eq, hX_top, by rw [hX_top, hcond_eq]; exact ENNReal.top_ne_ofReal⟩

/-- Sharpness counterexample for `essSup_ofReal_eq_cond_of_isPerpetuityFun`: even when
`0 ≤ A ≤ 1` holds everywhere, omitting `A = 1 → B = 0` allows a contracting nonnegative perpetuity
`(A, B, X)` (`A ∈ {0, 1}` fair Bernoulli, `B = 1`) with `P {A < 1} ≠ 0`, conditional essential
supremum `1`, and `essSup (ofReal ∘ X) P = ⊤`. -/
theorem exists_isPerpetuityFun_essSup_ne_of_le_one_not_zero_at_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A B X : Ω → ℝ),
      IsPerpetuityFun A B X P ∧ HasNegLogDrift A P ∧ HasFinitePosLogMoment B P ∧
        (∀ ω, 0 ≤ A ω ∧ A ω ≤ 1) ∧ (∀ ω, 0 ≤ B ω) ∧ (∀ ω, 0 ≤ X ω) ∧ P {ω | A ω < 1} ≠ 0 ∧
        essSup (fun ω ↦ ENNReal.ofReal (B ω / (1 - A ω))) (P[|{ω | A ω < 1}]) = 1 ∧
        essSup (fun ω ↦ ENNReal.ofReal (X ω)) P = ⊤ ∧
        essSup (fun ω ↦ ENNReal.ofReal (X ω)) P ≠
          essSup (fun ω ↦ ENNReal.ofReal (B ω / (1 - A ω))) (P[|{ω | A ω < 1}]) := by
  let Ω := ℕ → Bool
  let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  have hμ₀ : IsProbabilityMeasure μ₀ := by dsimp [μ₀]; infer_instance
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ μ₀
  have hP : IsProbabilityMeasure P := inferInstance
  let a : Bool → ℝ := fun b ↦ if b then 1 else 0
  let A : Ω → ℝ := fun z ↦ a (z 0)
  let B : Ω → ℝ := fun _ ↦ 1
  let X : Ω → ℝ := perpetuitySeries (fun k z ↦ a (z (k + 1))) (fun _ _ ↦ 1)
  have ha_meas : Measurable a := Measurable.of_discrete
  have hA_meas : Measurable A := ha_meas.comp (measurable_pi_apply 0)
  have ha_nn : ∀ b, 0 ≤ a b := fun b ↦ by dsimp [a]; cases b <;> norm_num
  have hA_01 : ∀ z : Ω, 0 ≤ A z ∧ A z ≤ 1 := fun z ↦ by
    dsimp [A, a]; cases z 0 <;> constructor <;> norm_num
  have hB_nn : ∀ z : Ω, 0 ≤ B z := fun _ ↦ zero_le_one
  have hX_nn : ∀ z : Ω, 0 ≤ X z := fun z ↦ by
    dsimp only [X]; rw [perpetuitySeries_def]
    exact tsum_nonneg fun k ↦ mul_nonneg zero_le_one (Finset.prod_nonneg fun j _ ↦ ha_nn _)
  have hS_prob : P {z | A z < 1} = 1 / 2 := by
    have hset : {z : Ω | A z < 1} = (fun z : Ω ↦ z 0) ⁻¹' {false} := by
      ext z
      change (a (z 0) < 1) ↔ z 0 = false
      dsimp [a]; cases z 0 <;> norm_num
    rw [hset, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton false),
      Measure.infinitePi_map_eval _ 0, bernoulliHalf_apply_false]
  have hS_ne_zero : P {z | A z < 1} ≠ 0 := by rw [hS_prob]; norm_num
  have hDrift : HasNegLogDrift A P :=
    hasNegLogDrift_of_ae_nonneg_le_one hA_meas.aemeasurable (ae_of_all _ hA_01) hS_ne_zero
  obtain ⟨hPerp, hMom⟩ := bernoulliShift_isPerpetuityFun a hDrift
  have hcond_eq : essSup (fun z ↦ ENNReal.ofReal (B z / (1 - A z))) (P[|{z | A z < 1}]) = 1 := by
    have hval : ∀ᵐ z ∂P[|{z | A z < 1}], ENNReal.ofReal (B z / (1 - A z)) = 1 := by
      have hinv : (P {z | A z < 1})⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top P _)
      have hset : {z : Ω | A z < 1} = A ⁻¹' Iio 1 := rfl
      rw [ProbabilityTheory.cond, Measure.ae_ennreal_smul_measure_eq hinv, hset,
        ae_restrict_iff' (hA_meas measurableSet_Iio)]
      refine ae_of_all _ fun z hz ↦ ?_
      have hz0 : z 0 = false := by
        dsimp [A, a] at hz
        cases h : z 0 <;> simp_all
      dsimp [B, A, a]; rw [hz0]; norm_num
    rw [essSup_congr_ae hval]
    have hne : (P[|{z | A z < 1}]) ≠ 0 := by
      intro h0
      have h1 : (P[|{z | A z < 1}]) univ = 0 := by rw [h0]; rfl
      rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at h1
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top P _)) hS_ne_zero h1
    exact essSup_const _ hne
  have hX_top : essSup (fun z ↦ ENNReal.ofReal (X z)) P = ⊤ :=
    bernoulliShift_essSup_top a ha_nn (by dsimp [a]; exact le_rfl) hDrift
  exact ⟨Ω, inferInstance, P, hP, A, B, X, hPerp, hDrift, hMom, hA_01, hB_nn, hX_nn,
    hS_ne_zero, hcond_eq, hX_top, by rw [hX_top, hcond_eq]; exact ENNReal.top_ne_one⟩

end EssSupFormula

/-! ### 2. Goldie–Maller Contraction Theorem -/

section GoldieMaller

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma isStochasticallyDominated_perpetuityPartialSum_of_isPerpetuityLaw
    {μAB : Measure (ℝ × ℝ)} {μX : Measure ℝ}
    (hLaw : IsPerpetuityLaw μAB μX)
    (hA_nn : ∀ᵐ p ∂μAB, 0 ≤ p.1)
    (hX_nn : ∀ᵐ x ∂μX, 0 ≤ x) :
    let Q := Measure.infinitePi fun _ : ℕ ↦ μAB
    ∀ n : ℕ, IsStochasticallyDominated
      (Q.map (perpetuityPartialSum (fun k (z : ℕ → ℝ × ℝ) ↦ (z k).1) (fun k z ↦ (z k).2) n))
      μX := by
  intro Q n
  let _ : IsProbabilityMeasure μAB := hLaw.isProbabilityMeasure_left
  let _ : IsProbabilityMeasure μX := hLaw.isProbabilityMeasure_right
  let Ω' := ℝ × (ℕ → ℝ × ℝ)
  let P' : Measure Ω' := μX.prod Q
  let X₀ : Ω' → ℝ := Prod.fst
  let Aseq : ℕ → Ω' → ℝ := fun k r ↦ (r.2 k).1
  let Bseq : ℕ → Ω' → ℝ := fun k r ↦ (r.2 k).2
  have hX₀ : AEMeasurable X₀ P' := measurable_fst.aemeasurable
  have hAB_meas : ∀ k, Measurable (fun r : Ω' ↦ (Aseq k r, Bseq k r)) := fun k ↦
    (measurable_pi_apply k).comp (measurable_snd : Measurable (Prod.snd : Ω' → ℕ → ℝ × ℝ))
  have hIndep : iIndepFun (fun k r ↦ (Aseq k r, Bseq k r)) P' := by
    have hQ_indep : iIndepFun (fun k (z : ℕ → ℝ × ℝ) ↦ ((z k).1, (z k).2)) Q :=
      TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μAB)
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hAB_meas]
    have hcomp : (fun r : Ω' ↦ fun k ↦ (Aseq k r, Bseq k r)) = Prod.snd := rfl
    rw [hcomp, Measure.map_snd_prod, measure_univ, one_smul]
    have hid_eq : (fun k ↦ Measure.map (fun r : Ω' ↦ (Aseq k r, Bseq k r)) P') =
        fun k ↦ Measure.map (fun z : ℕ → ℝ × ℝ ↦ ((z k).1, (z k).2)) Q := by
      funext k
      have hk_comp : (fun r : Ω' ↦ (Aseq k r, Bseq k r)) =
          (fun z : ℕ → ℝ × ℝ ↦ z k) ∘ Prod.snd := rfl
      rw [hk_comp, ← Measure.map_map (measurable_pi_apply k) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul]
    rw [hid_eq]
    have hQ_pi := hQ_indep.map_fun_eq_infinitePi_map (fun k ↦ measurable_pi_apply k)
    simpa [id] using hQ_pi
  have hIdent : ∀ k, IdentDistrib (fun r ↦ (Aseq k r, Bseq k r)) (fun r ↦ (Aseq 0 r, Bseq 0 r))
      P' P' := by
    intro k
    refine ⟨(hAB_meas k).aemeasurable, (hAB_meas 0).aemeasurable, ?_⟩
    have hk_comp : (fun r : Ω' ↦ (Aseq k r, Bseq k r)) = (fun z : ℕ → ℝ × ℝ ↦ z k) ∘ Prod.snd :=
      rfl
    have h0_comp : (fun r : Ω' ↦ (Aseq 0 r, Bseq 0 r)) = (fun z : ℕ → ℝ × ℝ ↦ z 0) ∘ Prod.snd :=
      rfl
    rw [hk_comp, h0_comp,
      ← Measure.map_map (measurable_pi_apply k) measurable_snd,
      ← Measure.map_map (measurable_pi_apply 0) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul,
      Measure.infinitePi_map_eval _ k, Measure.infinitePi_map_eval _ 0]
  have hX₀_indep : IndepFun X₀ (fun r k ↦ (Aseq k r, Bseq k r)) P' := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hX₀ (aemeasurable_pi_iff.2 fun k ↦
      (hAB_meas k).aemeasurable)]
    have h1 : (fun r : Ω' ↦ (X₀ r, fun k ↦ (Aseq k r, Bseq k r))) = id := by ext r <;> rfl
    have h2 : P'.map X₀ = μX := by
      change P'.map Prod.fst = μX; rw [Measure.map_fst_prod, measure_univ, one_smul]
    have h3 : P'.map (fun r k ↦ (Aseq k r, Bseq k r)) = Q := by
      change P'.map Prod.snd = Q; rw [Measure.map_snd_prod, measure_univ, one_smul]
    rw [h1, Measure.map_id, h2, h3]
  have hAB_map : ∀ k, P'.map (fun r ↦ (Aseq k r, Bseq k r)) = μAB := fun k ↦ by
    have hk_comp : (fun r : Ω' ↦ (Aseq k r, Bseq k r)) = (fun z : ℕ → ℝ × ℝ ↦ z k) ∘ Prod.snd :=
      rfl
    rw [hk_comp, ← Measure.map_map (measurable_pi_apply k) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval _ k]
  have hX₀_map : P'.map X₀ = μX := by
    change P'.map Prod.fst = μX; rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hstat : P'.map (affineRecursion Aseq Bseq X₀ n) = μX :=
    map_affineRecursion_eq_of_isPerpetuityLaw hLaw (fun k ↦ (hAB_meas k).aemeasurable) hAB_map
      hIndep hX₀ hX₀_map hX₀_indep n
  have hid_rec := identDistrib_affineRecursion_mul_add_perpetuityPartialSum hIndep hIdent hX₀
    hX₀_indep n
  have hae_A_P' : ∀ᵐ r ∂P', ∀ j, 0 ≤ Aseq j r := by
    rw [ae_all_iff]; intro j
    have hm : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1} :=
      measurableSet_le measurable_const measurable_fst
    have hj_id : IdentDistrib (fun r ↦ (Aseq j r, Bseq j r)) id P' μAB :=
      ⟨(hAB_meas j).aemeasurable, measurable_id.aemeasurable,
        (hAB_map j).trans Measure.map_id.symm⟩
    exact hj_id.symm.ae_snd hm hA_nn
  have hae_X₀_P' : ∀ᵐ r ∂P', 0 ≤ X₀ r := by
    have hm : MeasurableSet {x : ℝ | 0 ≤ x} := measurableSet_Ici
    have hid_X₀ : IdentDistrib X₀ id P' μX :=
      ⟨hX₀, measurable_id.aemeasurable, hX₀_map.trans Measure.map_id.symm⟩
    exact hid_X₀.symm.ae_snd hm hX_nn
  have hae_le : ∀ᵐ r ∂P', perpetuityPartialSum Aseq Bseq n r ≤
      (∏ j ∈ Finset.range n, Aseq j r) * X₀ r + perpetuityPartialSum Aseq Bseq n r := by
    filter_upwards [hae_A_P', hae_X₀_P'] with r hrA hrX
    have hprod_nn : 0 ≤ (∏ j ∈ Finset.range n, Aseq j r) * X₀ r :=
      mul_nonneg (Finset.prod_nonneg fun j _ ↦ hrA j) hrX
    linarith
  have hdom_P' : IsStochasticallyDominated (P'.map (perpetuityPartialSum Aseq Bseq n))
      (P'.map (fun r ↦ (∏ j ∈ Finset.range n, Aseq j r) * X₀ r +
        perpetuityPartialSum Aseq Bseq n r)) := by
    let gL : Ω' → ℝ := perpetuityPartialSum Aseq Bseq n
    let gR : Ω' → ℝ := fun r ↦ (∏ j ∈ Finset.range n, Aseq j r) * X₀ r + gL r
    have h_meas_L : Measurable gL :=
      measurable_perpetuityPartialSum (fun k ↦ measurable_fst.comp (hAB_meas k))
        (fun k ↦ measurable_snd.comp (hAB_meas k)) n
    have h_meas_R : Measurable gR :=
      ((Finset.measurable_prod _ fun j _ ↦ measurable_fst.comp (hAB_meas j)).mul
        (measurable_fst : Measurable (Prod.fst : Ω' → ℝ))).add h_meas_L
    rw [isStochasticallyDominated_iff_Ioi_le]
    intro x
    rw [Measure.map_apply h_meas_L measurableSet_Ioi, Measure.map_apply h_meas_R measurableSet_Ioi]
    have hsub : gL ⁻¹' Ioi x ⊆ gR ⁻¹' Ioi x ∪ {r : Ω' | ¬ gL r ≤ gR r} := fun r hr ↦ by
      by_cases hle : gL r ≤ gR r
      · exact Or.inl (lt_of_lt_of_le hr hle)
      · exact Or.inr hle
    calc P' (gL ⁻¹' Ioi x)
      _ ≤ P' (gR ⁻¹' Ioi x ∪ {r : Ω' | ¬ gL r ≤ gR r}) := measure_mono hsub
      _ ≤ P' (gR ⁻¹' Ioi x) + P' {r : Ω' | ¬ gL r ≤ gR r} := measure_union_le _ _
      _ = P' (gR ⁻¹' Ioi x) := by rw [ae_iff.mp hae_le, add_zero]
  have hmap_sum : P'.map (perpetuityPartialSum Aseq Bseq n) =
      Q.map (perpetuityPartialSum (fun k (z : ℕ → ℝ × ℝ) ↦ (z k).1) (fun k z ↦ (z k).2) n) := by
    have hcomp_sum : perpetuityPartialSum Aseq Bseq n =
        perpetuityPartialSum (fun k (z : ℕ → ℝ × ℝ) ↦ (z k).1) (fun k z ↦ (z k).2) n ∘
          Prod.snd := by
      ext r; simp only [Function.comp_apply]; simp_rw [perpetuityPartialSum_def]; rfl
    have hm_S : Measurable (perpetuityPartialSum (fun k (z : ℕ → ℝ × ℝ) ↦ (z k).1)
        (fun k z ↦ (z k).2) n) := measurable_perpetuityPartialSum
      (fun k ↦ measurable_fst.comp (measurable_pi_apply k))
      (fun k ↦ measurable_snd.comp (measurable_pi_apply k)) n
    rw [hcomp_sum, ← Measure.map_map hm_S measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]
  rw [← hmap_sum, ← hstat, hid_rec.map_eq]
  exact hdom_P'

/-- Stochastic dominance of partial sums for a perpetuity triple `(A, B, X)` with `0 ≤ A` and
`0 ≤ X` a.e.: along any i.i.d. sequence `(Aseq, Bseq)` distributed as `(A, B)`,
`P.map (perpetuityPartialSum Aseq Bseq n) ≤_st P.map X` for every `n : ℕ`. -/
theorem isStochasticallyDominated_perpetuityPartialSum_of_isPerpetuityFun
    {P : Measure Ω} [IsProbabilityMeasure P] {A B X : Ω → ℝ} {Aseq Bseq : ℕ → Ω → ℝ}
    (hPerp : IsPerpetuityFun A B X P)
    (hA_nn : ∀ᵐ ω ∂P, 0 ≤ A ω)
    (hX_nn : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (hIndep : iIndepFun (fun k ω ↦ (Aseq k ω, Bseq k ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (Aseq k ω, Bseq k ω)) (fun ω ↦ (A ω, B ω)) P P)
    (n : ℕ) :
    IsStochasticallyDominated (P.map (perpetuityPartialSum Aseq Bseq n)) (P.map X) := by
  obtain ⟨hA, hB, hX, _, hLaw⟩ := isPerpetuityFun_iff_isPerpetuityLaw.mp hPerp
  let μAB := P.map (fun ω ↦ (A ω, B ω))
  let Q := Measure.infinitePi fun _ : ℕ ↦ μAB
  have hA_map : ∀ᵐ p ∂μAB, 0 ≤ p.1 := by
    rw [ae_map_iff (hA.prodMk hB) (measurableSet_le measurable_const measurable_fst)]
    exact hA_nn
  have hX_map : ∀ᵐ x ∂P.map X, 0 ≤ x := by
    rw [ae_map_iff hX measurableSet_Ici]; exact hX_nn
  have hdom_Q := isStochasticallyDominated_perpetuityPartialSum_of_isPerpetuityLaw
    hLaw hA_map hX_map n
  let W : Ω → ℕ → ℝ × ℝ := fun ω k ↦ (Aseq k ω, Bseq k ω)
  have hW_meas : ∀ k, AEMeasurable (fun ω ↦ (Aseq k ω, Bseq k ω)) P :=
    fun k ↦ (hIdent k).aemeasurable_fst
  have hW_map : P.map W = Q := by
    rw [hIndep.map_fun_eq_infinitePi_map₀' hW_meas]
    congr 1; funext k; exact (hIdent k).map_eq
  have hm_S : Measurable (perpetuityPartialSum (fun k (z : ℕ → ℝ × ℝ) ↦ (z k).1)
      (fun k z ↦ (z k).2) n) := measurable_perpetuityPartialSum
    (fun k ↦ measurable_fst.comp (measurable_pi_apply k))
    (fun k ↦ measurable_snd.comp (measurable_pi_apply k)) n
  have hmap_eq : P.map (perpetuityPartialSum Aseq Bseq n) =
      Q.map (perpetuityPartialSum (fun k (z : ℕ → ℝ × ℝ) ↦ (z k).1) (fun k z ↦ (z k).2) n) := by
    have hcomp : perpetuityPartialSum Aseq Bseq n =
        perpetuityPartialSum (fun k (z : ℕ → ℝ × ℝ) ↦ (z k).1) (fun k z ↦ (z k).2) n ∘ W := by
      ext ω; simp only [Function.comp_apply]; simp_rw [perpetuityPartialSum_def]; rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hm_S.aemeasurable
      (aemeasurable_pi_iff.2 hW_meas), hW_map]
  rwa [hmap_eq]

private lemma ae_summable_of_stochasticallyDominated_partialSum {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {μX : Measure ℝ} [IsProbabilityMeasure μX]
    {Aseq Bseq : ℕ → Ω' → ℝ}
    (hA_meas : ∀ k, AEMeasurable (Aseq k) P')
    (hB_meas : ∀ k, AEMeasurable (Bseq k) P')
    (hAseq_nn : ∀ᵐ ω ∂P', ∀ k, 0 ≤ Aseq k ω)
    (hBseq_nn : ∀ᵐ ω ∂P', ∀ k, 0 ≤ Bseq k ω)
    (hdom : ∀ n : ℕ, IsStochasticallyDominated (P'.map (perpetuityPartialSum Aseq Bseq n)) μX) :
    ∀ᵐ ω ∂P', Summable (fun k : ℕ ↦ Bseq k ω * ∏ j ∈ Finset.range k, Aseq j ω) := by
  let S : ℕ → Ω' → ℝ := fun n ω ↦ perpetuityPartialSum Aseq Bseq n ω
  let S_inf : Ω' → ℝ≥0∞ := fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (S n ω)
  have hS_meas : ∀ n, AEMeasurable (S n) P' :=
    fun n ↦ aemeasurable_perpetuityPartialSum hA_meas hB_meas n
  have hS_mono : ∀ᵐ ω ∂P', Monotone (fun n ↦ S n ω) := by
    filter_upwards [hAseq_nn, hBseq_nn] with ω hAω hBω
    refine monotone_nat_of_le_succ fun n ↦ ?_
    simp only [S, perpetuityPartialSum_succ]
    have hterm_nn : 0 ≤ Bseq n ω * ∏ j ∈ Finset.range n, Aseq j ω :=
      mul_nonneg (hBω n) (Finset.prod_nonneg fun j _ ↦ hAω j)
    linarith
  have h_forall_M : ∀ M : ℕ, P' {ω | S_inf ω = ⊤} ≤ μX (Ioi (M : ℝ)) := by
    intro M
    have h_iSup_union : {ω | S_inf ω = ⊤} ⊆ ⋃ n : ℕ, {ω | (M : ℝ) < S n ω} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
      have hle : S_inf ω ≤ ENNReal.ofReal (M : ℝ) :=
        iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hnot n)
      rw [hω] at hle
      exact ENNReal.ofReal_lt_top.not_ge hle
    have h_mono_sets : Monotone (fun n ↦ {ω | (M : ℝ) < S n ω} ∩
        {ω | Monotone (fun k ↦ S k ω)}) := fun _ _ hmn _ ⟨hlt, hm⟩ ↦
      ⟨lt_of_lt_of_le hlt (hm hmn), hm⟩
    have h_null_not_mono : P' {ω | ¬ Monotone (fun k ↦ S k ω)} = 0 := ae_iff.mp hS_mono
    have h_sub_mono : {ω | S_inf ω = ⊤} ⊆
        (⋃ n : ℕ, ({ω | (M : ℝ) < S n ω} ∩ {ω | Monotone (fun k ↦ S k ω)})) ∪
          {ω | ¬ Monotone (fun k ↦ S k ω)} := by
      intro ω hω
      by_cases hm : Monotone (fun k ↦ S k ω)
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (h_iSup_union hω)
        exact Or.inl (Set.mem_iUnion.mpr ⟨n, hn, hm⟩)
      · exact Or.inr hm
    have h_bound : ∀ n : ℕ, P' {ω | (M : ℝ) < S n ω} ≤ μX (Ioi (M : ℝ)) := fun n ↦ by
      have hpre : P' {ω | (M : ℝ) < S n ω} = (P'.map (S n)) (Ioi (M : ℝ)) :=
        (Measure.map_apply_of_aemeasurable (hS_meas n) measurableSet_Ioi).symm
      rw [hpre]
      exact (isStochasticallyDominated_iff_Ioi_le _ _).mp (hdom n) (M : ℝ)
    calc P' {ω | S_inf ω = ⊤}
      _ ≤ P' ((⋃ n : ℕ, ({ω | (M : ℝ) < S n ω} ∩ {ω | Monotone (fun k ↦ S k ω)})) ∪
            {ω | ¬ Monotone (fun k ↦ S k ω)}) := measure_mono h_sub_mono
      _ ≤ P' (⋃ n : ℕ, ({ω | (M : ℝ) < S n ω} ∩ {ω | Monotone (fun k ↦ S k ω)})) +
            P' {ω | ¬ Monotone (fun k ↦ S k ω)} := measure_union_le _ _
      _ = P' (⋃ n : ℕ, ({ω | (M : ℝ) < S n ω} ∩ {ω | Monotone (fun k ↦ S k ω)})) := by
        rw [h_null_not_mono, add_zero]
      _ = ⨆ n : ℕ, P' ({ω | (M : ℝ) < S n ω} ∩ {ω | Monotone (fun k ↦ S k ω)}) :=
        h_mono_sets.measure_iUnion
      _ ≤ ⨆ n : ℕ, P' {ω | (M : ℝ) < S n ω} := iSup_mono fun _ ↦ measure_mono Set.inter_subset_left
      _ ≤ μX (Ioi (M : ℝ)) := iSup_le h_bound
  have h_tendsto_zero : Tendsto (fun M : ℕ ↦ μX (Ioi (M : ℝ))) atTop (𝓝 0) := by
    have h_inter_empty : (⋂ M : ℕ, Ioi (M : ℝ)) = ∅ := by
      ext x; simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_forall,
        not_lt]
      exact exists_nat_ge x
    have h_antitone : Antitone (fun M : ℕ ↦ Ioi (M : ℝ)) := fun _ _ hmn _ hx ↦
      lt_of_le_of_lt (by exact_mod_cast hmn) hx
    have h_lim := tendsto_measure_iInter_atTop (μ := μX)
      (fun _ ↦ measurableSet_Ioi.nullMeasurableSet) h_antitone ⟨0, measure_ne_top _ _⟩
    rwa [h_inter_empty, measure_empty] at h_lim
  have h_top_zero : P' {ω | S_inf ω = ⊤} = 0 :=
    nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds h_tendsto_zero h_forall_M)
  have hae_ne_top : ∀ᵐ ω ∂P', S_inf ω ≠ ⊤ := by
    rw [ae_iff]; simpa only [not_not] using h_top_zero
  filter_upwards [hAseq_nn, hBseq_nn, hae_ne_top] with ω hAω hBω hne_top
  have hterm_nn : ∀ k : ℕ, 0 ≤ Bseq k ω * ∏ j ∈ Finset.range k, Aseq j ω :=
    fun k ↦ mul_nonneg (hBω k) (Finset.prod_nonneg fun j _ ↦ hAω j)
  refine summable_of_sum_range_le hterm_nn (c := (S_inf ω).toReal) fun n ↦ ?_
  have hle_inf : ENNReal.ofReal (S n ω) ≤ S_inf ω := le_iSup (fun k ↦ ENNReal.ofReal (S k ω)) n
  rw [← perpetuityPartialSum_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle_inf

/-- **Goldie–Maller series summability theorem**: if there exists a nonnegative perpetuity triple
`(A, B, X)` with `0 ≤ A`, `0 ≤ B` a.e., then along any i.i.d. sequence `(Aseq, Bseq)` distributed
as `(A, B)`, the perpetuity series terms are almost surely summable in `ℝ`. -/
theorem ae_summable_perpetuity_of_isPerpetuityFun {P : Measure Ω} [IsProbabilityMeasure P]
    {A B X : Ω → ℝ} {Aseq Bseq : ℕ → Ω → ℝ}
    (hPerp : IsPerpetuityFun A B X P)
    (hA_nn : ∀ᵐ ω ∂P, 0 ≤ A ω)
    (hB_nn : ∀ᵐ ω ∂P, 0 ≤ B ω)
    (hX_nn : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (hIndep : iIndepFun (fun k ω ↦ (Aseq k ω, Bseq k ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (Aseq k ω, Bseq k ω)) (fun ω ↦ (A ω, B ω)) P P) :
    ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ Bseq k ω * ∏ j ∈ Finset.range k, Aseq j ω) := by
  obtain ⟨_, _, _, _, hLaw⟩ := isPerpetuityFun_iff_isPerpetuityLaw.mp hPerp
  let _ : IsProbabilityMeasure (P.map X) := hLaw.isProbabilityMeasure_right
  refine ae_summable_of_stochasticallyDominated_partialSum
    (fun k ↦ measurable_fst.comp_aemeasurable (hIdent k).aemeasurable_fst)
    (fun k ↦ measurable_snd.comp_aemeasurable (hIdent k).aemeasurable_fst)
    (ae_all_iff.2 fun k ↦ ((hIdent k).comp measurable_fst).symm.ae_snd measurableSet_Ici hA_nn)
    (ae_all_iff.2 fun k ↦ ((hIdent k).comp measurable_snd).symm.ae_snd measurableSet_Ici hB_nn)
    (fun n ↦ isStochasticallyDominated_perpetuityPartialSum_of_isPerpetuityFun
      hPerp hA_nn hX_nn hIndep hIdent n)

private lemma ae_tendsto_prod_zero_of_summable_infinitePi
    {μAB : Measure (ℝ × ℝ)} [IsProbabilityMeasure μAB]
    (hA_map : ∀ᵐ p ∂μAB, 0 ≤ p.1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hB_δ : μAB {p : ℝ × ℝ | δ ≤ p.2} ≠ 0)
    (hSum_Q : ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ μAB),
      Summable (fun k : ℕ ↦ (z k).2 * ∏ j ∈ Finset.range k, (z j).1)) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ μAB),
      Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, (z j).1) atTop (𝓝 0) := by
  let Q := Measure.infinitePi fun _ : ℕ ↦ μAB
  have h_ae_A_can : ∀ᵐ z ∂Q, ∀ k, 0 ≤ (z k).1 := by
    rw [ae_all_iff]; intro k
    have hidk : IdentDistrib (fun z : ℕ → ℝ × ℝ ↦ z k) id Q μAB :=
      ⟨(measurable_pi_apply k).aemeasurable, measurable_id.aemeasurable,
        (Measure.infinitePi_map_eval _ k).trans Measure.map_id.symm⟩
    exact hidk.symm.ae_snd (measurableSet_le measurable_const measurable_fst) hA_map
  have hTerm_zero : ∀ᵐ z ∂Q,
      Tendsto (fun k : ℕ ↦ (z k).2 * ∏ j ∈ Finset.range k, (z j).1) atTop (𝓝 0) :=
    hSum_Q.mono fun _ hz ↦ hz.tendsto_atTop_zero
  let pδ : ℝ := μAB.real {p : ℝ × ℝ | δ ≤ p.2}
  have hpδ_pos : 0 < pδ := ENNReal.toReal_pos hB_δ (measure_ne_top μAB _)
  let S_lt (n : ℕ) : Set ℕ := {j : ℕ | j < n}
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ × ℝ)) :=
    { seq := fun n ↦ MeasurableSpace.comap (Set.domRestrict (S_lt n)) inferInstance
      mono' := fun m n hmn ↦ by
        dsimp only
        have hcomp : ((S_lt m).domRestrict : (ℕ → ℝ × ℝ) → (S_lt m → ℝ × ℝ)) =
            (fun (u : S_lt n → ℝ × ℝ) (i : S_lt m) ↦ u ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) ∘
              (S_lt n).domRestrict := rfl
        rw [hcomp]
        exact ((measurable_pi_iff.2 fun i ↦
          measurable_pi_apply (⟨i.1, lt_of_lt_of_le i.2 hmn⟩ : S_lt n)).comp
            (comap_measurable _)).comap_le
      le' := fun n ↦ (Set.measurable_restrict (S_lt n)).comap_le }
  have hcoord_meas : ∀ {n j : ℕ}, j < n → Measurable[ℱ n] (fun z : ℕ → ℝ × ℝ ↦ z j) :=
    fun {n j} hj ↦ (measurable_pi_apply (⟨j, hj⟩ : S_lt n)).comp
      (comap_measurable (Set.domRestrict (S_lt n)))
  let prodA (k : ℕ) : (ℕ → ℝ × ℝ) → ℝ := fun z ↦ ∏ j ∈ Finset.range k, (z j).1
  have hprodA_meas : ∀ k, Measurable[ℱ k] (prodA k) := fun k ↦
    Finset.measurable_prod _ fun j hj ↦
      measurable_fst.comp (hcoord_meas (Finset.mem_range.mp hj))
  let Dk (k : ℕ) : Set (ℕ → ℝ × ℝ) := {z | δ ≤ (z k).2}
  have hDk_meas_succ : ∀ k, MeasurableSet[ℱ (k + 1)] (Dk k) := fun k ↦
    measurableSet_Ici.preimage (measurable_snd.comp (hcoord_meas (Nat.lt_succ_self k)))
  have hDk_condExp : ∀ k,
      Q[(Dk k).indicator (1 : (ℕ → ℝ × ℝ) → ℝ) | ℱ k] =ᵐ[Q] fun _ ↦ pδ := fun k ↦ by
    let fk : (ℕ → ℝ × ℝ) → ℝ := (Dk k).indicator 1
    let gδ : ℝ × ℝ → ℝ := (Prod.snd ⁻¹' Ici δ).indicator 1
    have hgδ : Measurable gδ :=
      measurable_const.indicator (measurableSet_Ici.preimage measurable_snd)
    have hfk_eq : fk = gδ ∘ (fun z : ℕ → ℝ × ℝ ↦ z k) := rfl
    have hfk_meas : Measurable fk := by rw [hfk_eq]; exact hgδ.comp (measurable_pi_apply k)
    have hdisj : Disjoint ({k} : Set ℕ) (S_lt k) := by simp [S_lt]
    have hind_dom := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ μAB) hdisj
    have hfk_dom : fk = (gδ ∘ fun u : ({k} : Set ℕ) → ℝ × ℝ ↦ u ⟨k, rfl⟩) ∘
        Set.domRestrict ({k} : Set ℕ) := rfl
    have hind_fk : IndepFun fk (Set.domRestrict (S_lt k)) Q := by
      rw [hfk_dom]
      exact hind_dom.comp (hgδ.comp (measurable_pi_apply ⟨k, rfl⟩)) measurable_id
    have hind_sigma : Indep (MeasurableSpace.comap fk inferInstance) (ℱ k) Q :=
      (IndepFun_iff_Indep fk (Set.domRestrict (S_lt k)) Q).mp hind_fk
    have hce := condExp_indep_eq hfk_meas.comap_le (ℱ.le k)
      (comap_measurable fk).stronglyMeasurable hind_sigma
    have hint_val : ∫ z, fk z ∂Q = pδ := by
      rw [integral_indicator (ℱ.le (k + 1) _ (hDk_meas_succ k))]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
      have hpre : Dk k = (fun z : ℕ → ℝ × ℝ ↦ z k) ⁻¹' {p : ℝ × ℝ | δ ≤ p.2} := rfl
      rw [hpre, measureReal_def, ← Measure.map_apply (measurable_pi_apply k)
        (measurableSet_le measurable_const measurable_snd),
        Measure.infinitePi_map_eval _ k, ← measureReal_def]
    simpa only [hint_val] using hce
  have h_forall_m : ∀ m : ℕ, ∀ᵐ z ∂Q, ∀ᶠ k in atTop, prodA k z < ((m : ℝ) + 1)⁻¹ := by
    intro m
    let ε : ℝ := ((m : ℝ) + 1)⁻¹
    have hε_pos : 0 < ε := by positivity
    let Ak (k : ℕ) : Set (ℕ → ℝ × ℝ) := {z | ε ≤ prodA k z}
    have hAk_meas : ∀ k, MeasurableSet[ℱ k] (Ak k) :=
      fun k ↦ measurableSet_Ici.preimage (hprodA_meas k)
    let E : ℕ → Set (ℕ → ℝ × ℝ) := fun n ↦ Nat.casesOn n ∅ fun k ↦ Ak k ∩ Dk k
    have hE_adapted : ∀ n, MeasurableSet[ℱ n] (E n) := by
      rintro (_ | k)
      · exact @MeasurableSet.empty _ (ℱ 0)
      · exact ((ℱ.mono (Nat.le_succ k)) _ (hAk_meas k)).inter (hDk_meas_succ k)
    have hCond_eq : ∀ k,
        condEventProb ℱ Q E k =ᵐ[Q] (Ak k).indicator (fun _ ↦ pδ) := fun k ↦ by
      rw [condEventProb_def]
      have hind_eq : (E (k + 1)).indicator (1 : (ℕ → ℝ × ℝ) → ℝ) =
          (Ak k).indicator ((Dk k).indicator 1) := by
        ext z; dsimp only [E]
        simp only [Set.indicator_apply, Set.mem_inter_iff]; split_ifs <;> tauto
      rw [hind_eq]
      have hDk_int : Integrable ((Dk k).indicator (1 : (ℕ → ℝ × ℝ) → ℝ)) Q :=
        (integrable_const 1).indicator (ℱ.le (k + 1) _ (hDk_meas_succ k))
      refine (condExp_indicator hDk_int (hAk_meas k)).trans ?_
      filter_upwards [hDk_condExp k] with z hz
      simp only [Set.indicator_apply, hz]
    filter_upwards [hTerm_zero,
      ae_mem_limsup_atTop_iff_not_summable_condEventProb (ℱ := ℱ) (μ := Q) hE_adapted,
      ae_all_iff.mpr hCond_eq] with z hzTerm hzDich hzCond
    by_contra hnot_ev
    have hfreq_A : ∃ᶠ k in atTop, z ∈ Ak k := by
      rw [Filter.not_eventually] at hnot_ev
      exact hnot_ev.mono fun k hk ↦ not_lt.mp hk
    have hnsum : ¬ Summable (fun k ↦ condEventProb ℱ Q E k z) := by
      intro hsum
      have hev_lt : ∀ᶠ k in atTop, condEventProb ℱ Q E k z < pδ :=
        hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hpδ_pos)
      obtain ⟨k, hkA, hklt⟩ := (hfreq_A.and_eventually hev_lt).exists
      rw [hzCond k, Set.indicator_of_mem hkA] at hklt
      exact lt_irrefl pδ hklt
    have hmem_lim : z ∈ limsup E atTop := hzDich.mpr hnsum
    rw [mem_limsup_iff_frequently_mem] at hmem_lim
    have hev_term : ∀ᶠ k in atTop, (z k).2 * prodA k z < δ * ε :=
      hzTerm.eventually (gt_mem_nhds (mul_pos hδ_pos hε_pos))
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev_term
    rw [Filter.frequently_atTop] at hmem_lim
    obtain ⟨n, hnK, hnE⟩ := hmem_lim (K + 1)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hkK : K ≤ k := Nat.le_of_succ_le_succ hnK
    obtain ⟨hkA, hkD⟩ := hnE
    have hge : δ * ε ≤ (z k).2 * prodA k z :=
      mul_le_mul hkD hkA hε_pos.le (le_trans hδ_pos.le hkD)
    exact (hK k hkK).not_ge hge
  filter_upwards [h_ae_A_can, ae_all_iff.mpr h_forall_m] with z hzA hzm
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hzm m)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hprod_nn : 0 ≤ prodA n z := Finset.prod_nonneg fun j _ ↦ hzA j
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hprod_nn]
  exact (hN n hn).trans (by simpa only [one_div] using hm)

/-- **Goldie–Maller contraction theorem**: if `(A, B, X)` is a nonnegative perpetuity triple
(`0 ≤ A`, `0 ≤ B`, `0 ≤ X` a.e.) with `P {B > 0} ≠ 0`, then along any i.i.d. sequence
`(Aseq, Bseq)` distributed as `(A, B)`, the multiplicative products `∏ j ∈ range n, Aseq j ω`
converge to `0` almost surely as `n → ∞`. -/
theorem ae_tendsto_prod_zero_of_isPerpetuityFun {P : Measure Ω} [IsProbabilityMeasure P]
    {A B X : Ω → ℝ} {Aseq Bseq : ℕ → Ω → ℝ}
    (hPerp : IsPerpetuityFun A B X P)
    (hA_nn : ∀ᵐ ω ∂P, 0 ≤ A ω)
    (hB_nn : ∀ᵐ ω ∂P, 0 ≤ B ω)
    (hX_nn : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (hB_pos : P {ω | 0 < B ω} ≠ 0)
    (hIndep : iIndepFun (fun k ω ↦ (Aseq k ω, Bseq k ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (Aseq k ω, Bseq k ω)) (fun ω ↦ (A ω, B ω)) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, Aseq j ω) atTop (𝓝 0) := by
  obtain ⟨hA, hB, hX, _, hLaw⟩ := isPerpetuityFun_iff_isPerpetuityLaw.mp hPerp
  let μAB := P.map (fun ω ↦ (A ω, B ω))
  let _ : IsProbabilityMeasure μAB := hLaw.isProbabilityMeasure_left
  let _ : IsProbabilityMeasure (P.map X) := hLaw.isProbabilityMeasure_right
  let Q := Measure.infinitePi fun _ : ℕ ↦ μAB
  have hA_map : ∀ᵐ p ∂μAB, 0 ≤ p.1 := by
    rw [ae_map_iff (hA.prodMk hB) (measurableSet_le measurable_const measurable_fst)]
    exact hA_nn
  have hB_map : ∀ᵐ p ∂μAB, 0 ≤ p.2 := by
    rw [ae_map_iff (hA.prodMk hB) (measurableSet_le measurable_const measurable_snd)]
    exact hB_nn
  have hX_map : ∀ᵐ x ∂P.map X, 0 ≤ x := by
    rw [ae_map_iff hX measurableSet_Ici]; exact hX_nn
  have h_ae_A_can : ∀ᵐ z ∂Q, ∀ k, 0 ≤ (z k).1 := by
    rw [ae_all_iff]; intro k
    have hidk : IdentDistrib (fun z : ℕ → ℝ × ℝ ↦ z k) id Q μAB :=
      ⟨(measurable_pi_apply k).aemeasurable, measurable_id.aemeasurable,
        (Measure.infinitePi_map_eval _ k).trans Measure.map_id.symm⟩
    exact hidk.symm.ae_snd (measurableSet_le measurable_const measurable_fst) hA_map
  have h_ae_B_can : ∀ᵐ z ∂Q, ∀ k, 0 ≤ (z k).2 := by
    rw [ae_all_iff]; intro k
    have hidk : IdentDistrib (fun z : ℕ → ℝ × ℝ ↦ z k) id Q μAB :=
      ⟨(measurable_pi_apply k).aemeasurable, measurable_id.aemeasurable,
        (Measure.infinitePi_map_eval _ k).trans Measure.map_id.symm⟩
    exact hidk.symm.ae_snd (measurableSet_le measurable_const measurable_snd) hB_map
  have hSum_Q : ∀ᵐ z ∂Q, Summable (fun k : ℕ ↦ (z k).2 * ∏ j ∈ Finset.range k, (z j).1) :=
    ae_summable_of_stochasticallyDominated_partialSum
      (fun k ↦ (measurable_fst.comp (measurable_pi_apply k)).aemeasurable)
      (fun k ↦ (measurable_snd.comp (measurable_pi_apply k)).aemeasurable)
      h_ae_A_can h_ae_B_can
      (isStochasticallyDominated_perpetuityPartialSum_of_isPerpetuityLaw
        hLaw hA_map hX_map)
  have hex_δ : ∃ r : ℕ, P {ω | ((r : ℝ) + 1)⁻¹ ≤ B ω} ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hsub : {ω | 0 < B ω} ⊆ ⋃ r : ℕ, {ω | ((r : ℝ) + 1)⁻¹ ≤ B ω} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω
      obtain ⟨r, hr⟩ := exists_nat_one_div_lt hω
      exact Set.mem_iUnion.mpr ⟨r, by rw [Set.mem_ofPred_eq]; simpa only [one_div] using hr.le⟩
    exact hB_pos (measure_mono_null hsub (measure_iUnion_null hnone))
  obtain ⟨r, hr⟩ := hex_δ
  let δ : ℝ := ((r : ℝ) + 1)⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hB_δ : μAB {p : ℝ × ℝ | δ ≤ p.2} ≠ 0 := by
    rw [Measure.map_apply_of_aemeasurable (hA.prodMk hB)
      (measurableSet_le measurable_const measurable_snd)]
    exact hr
  have hTendsto_Q : ∀ᵐ z ∂Q, Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, (z j).1) atTop (𝓝 0) :=
    ae_tendsto_prod_zero_of_summable_infinitePi hA_map hδ_pos hB_δ hSum_Q
  let W : Ω → ℕ → ℝ × ℝ := fun ω k ↦ (Aseq k ω, Bseq k ω)
  have hW_meas : ∀ k, AEMeasurable (W · k) P := fun k ↦ (hIdent k).aemeasurable_fst
  have hW_map : P.map W = Q := by
    rw [hIndep.map_fun_eq_infinitePi_map₀' hW_meas]
    congr 1; funext k; exact (hIdent k).map_eq
  have hm_tendsto : MeasurableSet
      {z : ℕ → ℝ × ℝ | Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, (z j).1) atTop (𝓝 (0 : ℝ))} :=
    measurableSet_tendsto (𝓝 (0 : ℝ)) fun n ↦
      Finset.measurable_prod _ fun j _ ↦ measurable_fst.comp (measurable_pi_apply j)
  rw [← hW_map, ae_map_iff (aemeasurable_pi_iff.2 hW_meas) hm_tendsto] at hTendsto_Q
  exact hTendsto_Q

end GoldieMaller

end PaperLib.ProbabilityTheory
