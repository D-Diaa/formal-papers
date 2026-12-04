module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import PaperLib.Analysis.Sobolev.BanachAubinLions
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ExtendFrom
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Ehrling
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Endpoint Aubin--Lions--Simon Compactness and Strauss Weak Continuity

Establishes Simon's `L^p` translation-equicontinuity compactness criterion on Banach triples, the
critical `q = 1` endpoint compactness theorems (single `r < p` and simultaneous diagonal
subsequence across all `1 ≤ r < p`) and uniform `C([a, b]; X₁)` Aubin--Lions--Simon compactness
(`p = ∞`, `q > 1`), the Strauss--Lions--Magenes weak-in-time continuity lemma on reflexive Banach
spaces, and the smooth sharpness witness at `q = 1, p = ∞` under standard Lean axioms.

## Main declarations

* `MeasureTheory.exists_subseq_tendsto_compLp_of_translation_equicontinuous`,
  `MeasureTheory.exists_subseq_tendsto_compLp_of_tendsto_translation`:
  Simon's translation-equicontinuity compactness criterion in `L^p(a, b; X₁)`.
* `MeasureTheory.exists_subseq_tendsto_Lp_of_hasWeakLineDerivOn_L1`,
  `MeasureTheory.exists_subseq_forall_tendsto_Lp_of_hasWeakLineDerivOn_L1`,
  `MeasureTheory.exists_unique_continuousMap_and_subseq_tendsto_of_hasWeakLineDerivOn_Linfty`:
  critical `q = 1` endpoint compactness (single `r < p` and simultaneous diagonal subsequence) and
  uniform `C([a, b]; X₁)` Aubin--Lions--Simon compactness.
* `MeasureTheory.existsUnique_weakly_continuous_ae_eq_of_surjective_inclusionInDoubleDual`:
  Strauss--Lions--Magenes weak-in-time continuity lemma on reflexive Banach spaces.
* `MeasureTheory.exists_smooth_Linfty_L1_deriv_no_convergent_subseq_Linfty`:
  smooth sharpness counterexample showing `r < ∞` cannot be relaxed to `r = ∞` at `q = 1, p = ∞`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology

namespace MeasureTheory

/-! ### Part 1: Simon's Translation-Equicontinuity Compactness Criterion -/

section SimonTranslationCompactness

variable {X₀ X₁ X₂ : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]

private lemma norm_sub_steklovLp_le_of_translation_bound
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {a b : ℝ} (hab : a < b)
    {N : ℕ} (hN : 0 < N) {w : Lp X₂ p (volume.restrict (Ioo a b))}
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (htrans : ∀ τ : ℝ, 0 < τ → τ < (b - a) / N →
      eLpNorm (fun t ↦ w (t + τ) - w t) p (volume.restrict (Ioo a (b - τ))) ≤ ENNReal.ofReal δ) :
    ‖w - steklovLp p a b N w‖ ≤ 2 * δ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set h : ℝ := (b - a) / N
  have hh : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set W : ℝ → X₂ := (Ioo a b).indicator w
  have hW_mem : MemLp W p volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 (Lp.memLp w)
  have hW_int : Integrable W volume := by
    have hw_int : IntegrableOn (w : ℝ → X₂) (Ioo a b) volume :=
      (Lp.memLp w).integrable Fact.out
    rwa [← integrable_indicator_iff measurableSet_Ioo] at hw_int
  have hcell_sub {k : ℕ} (hk : k < N) : EvolutionSpace.steklovCell a b N k ⊆ Ioo a b := by
    intro t ht; rw [EvolutionSpace.steklovCell_def] at ht
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hk
    have hk1 : ((k : ℝ) + 1) * ((b - a) / N) ≤ b - a :=
      (mul_le_mul_of_nonneg_right hkN hh.le).trans_eq (mul_div_cancel₀ (b - a) hN_pos.ne')
    exact ⟨by linarith [ht.1, mul_nonneg (Nat.cast_nonneg k) hh.le], by linarith [ht.2, hk1]⟩
  have hdisj {j k : ℕ} (hjk : j ≠ k) :
      Disjoint (EvolutionSpace.steklovCell a b N j) (EvolutionSpace.steklovCell a b N k) := by
    rw [Set.disjoint_left]; intro t htj htk; rw [EvolutionSpace.steklovCell_def] at htj htk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hj1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [htj.2, htk.1, mul_le_mul_of_nonneg_right hj1 hh.le]
    · have hk1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [htk.2, htj.1, mul_le_mul_of_nonneg_right hk1 hh.le]
  have hpts : (⋃ k ∈ Finset.range N, EvolutionSpace.steklovCell a b N k) =ᵐ[volume] Ioo a b := by
    have hsub : (⋃ k ∈ Finset.range N, EvolutionSpace.steklovCell a b N k) ⊆ Ioo a b :=
      iUnion₂_subset fun k hk ↦ hcell_sub (Finset.mem_range.mp hk)
    let pts : Finset ℝ := (Finset.range (N + 1)).image fun k : ℕ ↦ a + (k : ℝ) * h
    have hdiff : Ioo a b \ (⋃ k ∈ Finset.range N, EvolutionSpace.steklovCell a b N k) ⊆
        (pts : Set ℝ) := fun t ⟨htIoo, htU⟩ ↦ by
      set k : ℕ := ⌊(t - a) / h⌋₊
      have hq : 0 < (t - a) / h := div_pos (sub_pos.mpr htIoo.1) hh
      have hk_lt_N : k < N := (Nat.floor_lt hq.le).2 <|
        calc (t - a) / h < (b - a) / h := by gcongr; linarith [htIoo.2]
          _ = N := by dsimp only [h]; field_simp [(sub_pos.mpr hab).ne']
      have hleft : a + (k : ℝ) * h ≤ t := by linarith [(le_div_iff₀ hh).mp (Nat.floor_le hq.le)]
      have hright : t < a + ((k : ℝ) + 1) * h := by
        linarith [(div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((t - a) / h))]
      rcases hleft.eq_or_lt with heq | hlt
      · exact heq ▸ Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
      · exact False.elim (htU (mem_biUnion (Finset.mem_range.mpr hk_lt_N)
          (by rw [EvolutionSpace.steklovCell_def]; exact ⟨hlt, hright⟩)))
    refine ae_eq_set.mpr ⟨?_, measure_mono_null hdiff (pts.finite_toSet.measure_zero volume)⟩
    rw [sdiff_eq_empty.mpr (by simpa using hsub), measure_empty]
  have hg_meas : AEStronglyMeasurable (⇑(w - steklovLp p a b N w)) (volume.restrict (Ioo a b)) :=
    Lp.aestronglyMeasurable _
  have hcell_lint (k : ℕ) (hk_mem : k ∈ Finset.range N) :
      ∫⁻ t in EvolutionSpace.steklovCell a b N k,
        ‖(w - steklovLp p a b N w) t‖ₑ ^ p.toReal ≤
        (ENNReal.ofReal h)⁻¹ * ∫⁻ t in EvolutionSpace.steklovCell a b N k,
          ∫⁻ s in EvolutionSpace.steklovCell a b N k, ‖W t - W s‖ₑ ^ p.toReal := by
    have hk : k < N := Finset.mem_range.mp hk_mem
    set Ik := EvolutionSpace.steklovCell a b N k
    have hsub : Ik ⊆ Ioo a b := hcell_sub hk
    have hvol : volume.real Ik = h := by
      dsimp only [Ik]
      rw [EvolutionSpace.steklovCell_def, Real.volume_real_Ioo_of_le (by linarith)]; ring
    have hIk_fin : volume Ik ≠ ⊤ := by
      dsimp only [Ik]; rw [EvolutionSpace.steklovCell_def]; exact measure_Ioo_lt_top.ne
    have : Fact (volume Ik < ⊤) := ⟨hIk_fin.lt_top⟩
    have hW_Ik : MemLp W p (volume.restrict Ik) := hW_mem.restrict Ik
    have hW_Ik_int : IntegrableOn W Ik volume := hW_int.integrableOn
    have hae_le : ∀ᵐ t ∂volume.restrict Ik,
        ‖(w - steklovLp p a b N w) t‖ₑ ^ p.toReal ≤
          (ENNReal.ofReal h)⁻¹ * ∫⁻ s in Ik, ‖W t - W s‖ₑ ^ p.toReal := by
      filter_upwards
        [ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_sub w (steklovLp p a b N w)),
        ae_restrict_of_ae_restrict_of_subset hsub (coeFn_steklovLp hab hN w),
        ae_restrict_mem (EvolutionSpace.measurableSet_steklovCell a b N k)] with t hsub_fn hstek htk
      have hreal_le : ‖(w - steklovLp p a b N w) t‖ ^ p.toReal ≤
          h⁻¹ * ∫ s in Ik, ‖W t - W s‖ ^ p.toReal := by
        rw [hsub_fn, Pi.sub_apply, hstek, Finset.sum_eq_single k
            (fun j _ hjk ↦ indicator_of_notMem (Set.disjoint_left.mp (hdisj hjk.symm) htk) _)
            (fun hk_not ↦ False.elim (hk_not hk_mem)), indicator_of_mem htk]
        have hWt : w t = W t := (indicator_of_mem (hsub htk) _).symm
        have hWs : ∫ s in Ik, w s = ∫ s in Ik, W s :=
          setIntegral_congr_fun (EvolutionSpace.measurableSet_steklovCell a b N k)
            fun s hs ↦ (indicator_of_mem (hsub hs) _).symm
        rw [hWt, hWs]
        have hconst : W t = h⁻¹ • ∫ _ in Ik, W t := by
          rw [setIntegral_const, hvol, inv_smul_smul₀ hh.ne']
        have hdiff_eq : W t - h⁻¹ • ∫ s in Ik, W s = h⁻¹ • ∫ s in Ik, (W t - W s) := by
          nth_rw 1 [hconst]; rw [← smul_sub, ← integral_sub (integrableOn_const hIk_fin) hW_Ik_int]
        rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh,
          Real.mul_rpow (inv_nonneg.2 hh.le) (norm_nonneg _), Real.inv_rpow hh.le]
        have hdiff_mem : MemLp (fun s ↦ W t - W s) p (volume.restrict Ik) :=
          (memLp_const (W t)).sub hW_Ik
        have hj : ‖∫ s in Ik, (W t - W s)‖ ^ p.toReal ≤
            h ^ (p.toReal - 1) * ∫ s in Ik, ‖W t - W s‖ ^ p.toReal := by
          refine (Real.rpow_le_rpow (norm_nonneg _) (MeasureTheory.norm_integral_le_integral_norm _)
            hpr.le).trans <| (Real.rpow_le_rpow (integral_nonneg fun _ ↦ norm_nonneg _)
              (hdiff_mem.integral_norm_le_mul_eLpNorm Fact.out) hpr.le).trans_eq ?_
          rw [Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_rpow,
            ← measureReal_def, measureReal_restrict_apply_univ,
            ← Real.rpow_mul measureReal_nonneg, hvol,
            show (1 - 1 / p.toReal) * p.toReal = p.toReal - 1 by field_simp [hpr.ne'],
            ← Lp.norm_toLp (hf := hdiff_mem), ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp]
          exact congrArg _ (MeasureTheory.integral_congr_ae
            (hdiff_mem.coeFn_toLp.mono fun _ hs ↦ by dsimp only; rw [hs]))
        have hh_pow : (h ^ p.toReal)⁻¹ * h ^ (p.toReal - 1) = h⁻¹ := by
          have hmul : h * h ^ (p.toReal - 1) = h ^ p.toReal := by
            nth_rw 1 [← Real.rpow_one h]; rw [← Real.rpow_add hh]; ring_nf
          have hp0_ne : h ^ p.toReal ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
          field_simp [hh.ne', hp0_ne]
          linarith
        exact (mul_le_mul_of_nonneg_left hj (inv_nonneg.2 (Real.rpow_nonneg hh.le _))).trans_eq
          (by rw [← mul_assoc, hh_pow])
      have hdiff_mem : MemLp (fun s ↦ W t - W s) p (volume.restrict Ik) :=
        (memLp_const (W t)).sub hW_Ik
      have hdiff_int : IntegrableOn (fun s ↦ ‖W t - W s‖ ^ p.toReal) Ik :=
        hdiff_mem.integrable_norm_rpow hp0 hp
      have hlhs : ‖(w - steklovLp p a b N w) t‖ₑ ^ p.toReal =
          ENNReal.ofReal (‖(w - steklovLp p a b N w) t‖ ^ p.toReal) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr.le]
      have hrhs : (ENNReal.ofReal h)⁻¹ * ∫⁻ s in Ik, ‖W t - W s‖ₑ ^ p.toReal =
          ENNReal.ofReal (h⁻¹ * ∫ s in Ik, ‖W t - W s‖ ^ p.toReal) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hh.le), ENNReal.ofReal_inv_of_pos hh,
          ofReal_integral_eq_lintegral_ofReal hdiff_int
            (Eventually.of_forall fun s ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        congr 1; refine lintegral_congr fun s ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr.le]
      rw [hlhs, hrhs]; exact ENNReal.ofReal_le_ofReal hreal_le
    calc ∫⁻ t in Ik, ‖(w - steklovLp p a b N w) t‖ₑ ^ p.toReal
        ≤ ∫⁻ t in Ik, ((ENNReal.ofReal h)⁻¹ * ∫⁻ s in Ik, ‖W t - W s‖ₑ ^ p.toReal) :=
          lintegral_mono_ae hae_le
      _ = (ENNReal.ofReal h)⁻¹ * ∫⁻ t in Ik, ∫⁻ s in Ik, ‖W t - W s‖ₑ ^ p.toReal :=
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hh).ne')
  have hsum_lint :
      ∫⁻ t in Ioo a b, ‖(w - steklovLp p a b N w) t‖ₑ ^ p.toReal ≤
        (ENNReal.ofReal h)⁻¹ * ∑ k ∈ Finset.range N,
          ∫⁻ t in EvolutionSpace.steklovCell a b N k,
            ∫⁻ s in EvolutionSpace.steklovCell a b N k, ‖W t - W s‖ₑ ^ p.toReal := by
    rw [← setLIntegral_congr hpts,
      lintegral_biUnion_finset (fun _ _ _ _ hjk ↦ hdisj hjk)
        (fun k _ ↦ EvolutionSpace.measurableSet_steklovCell a b N k), Finset.mul_sum]
    exact Finset.sum_le_sum hcell_lint
  have hinner_shift (k : ℕ) (hk_mem : k ∈ Finset.range N) :
      ∀ t ∈ EvolutionSpace.steklovCell a b N k,
        (∫⁻ s in EvolutionSpace.steklovCell a b N k, ‖W t - W s‖ₑ ^ p.toReal) ≤
          ∫⁻ τ in Ioo (-h) h,
            (Ioo a b).indicator (fun r ↦ (Ioo a b).indicator
              (fun z ↦ ‖w r - w z‖ₑ ^ p.toReal) (r + τ)) t := by
    intro t htk
    have hk : k < N := Finset.mem_range.mp hk_mem
    have htIoo : t ∈ Ioo a b := hcell_sub hk htk
    rw [← lintegral_indicator (EvolutionSpace.measurableSet_steklovCell a b N k),
      ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_add_left_eq_self
        (fun s ↦ (EvolutionSpace.steklovCell a b N k).indicator
          (fun z ↦ ‖W t - W z‖ₑ ^ p.toReal) s) t]
    refine lintegral_mono fun τ ↦ ?_
    by_cases hs_mem : t + τ ∈ EvolutionSpace.steklovCell a b N k
    · have hτ_mem : τ ∈ Ioo (-h) h := by
        rw [EvolutionSpace.steklovCell_def] at htk hs_mem
        exact ⟨by linarith [htk.2, hs_mem.1], by linarith [htk.1, hs_mem.2]⟩
      have hsIoo : t + τ ∈ Ioo a b := hcell_sub hk hs_mem
      simp only [hs_mem, hτ_mem, htIoo, hsIoo, indicator_of_mem, W, le_rfl]
    · simp only [hs_mem, not_false_eq_true, indicator_of_notMem, zero_le]
  let F : ℝ → ℝ → ℝ≥0∞ := fun t τ ↦
    (Ioo a b).indicator (fun r ↦ (Ioo a b).indicator
      (fun z ↦ ‖w r - w z‖ₑ ^ p.toReal) (r + τ)) t
  have hF_meas : AEMeasurable (Function.uncurry F)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo (-h) h))) := by
    have hw_ae : AEStronglyMeasurable W volume := hW_mem.aestronglyMeasurable
    have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ W q.1) (volume.prod volume) := hw_ae.comp_fst
    have h2 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ W (q.1 + q.2)) (volume.prod volume) := by
      simpa only [Function.comp_def] using hw_ae.comp_snd.comp_measurePreserving
        (measurePreserving_prod_add volume volume)
    have hdiff_ae : AEMeasurable (fun q : ℝ × ℝ ↦ ‖W q.1 - W (q.1 + q.2)‖ₑ ^ p.toReal)
        (volume.prod volume) := ((h1.sub h2).eNorm).pow_const p.toReal
    have hS : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Ioo a b ∧ q.1 + q.2 ∈ Ioo a b} :=
      (measurableSet_Ioo.preimage measurable_fst).inter
        (measurableSet_Ioo.preimage (measurable_fst.add measurable_snd))
    have hF_eq : Function.uncurry F =
        {q : ℝ × ℝ | q.1 ∈ Ioo a b ∧ q.1 + q.2 ∈ Ioo a b}.indicator
          (fun q ↦ ‖W q.1 - W (q.1 + q.2)‖ₑ ^ p.toReal) := by
      ext ⟨t, τ⟩
      by_cases ht : t ∈ Ioo a b
      · by_cases hs : t + τ ∈ Ioo a b
        · have hmem : (t, τ) ∈ {q : ℝ × ℝ | q.1 ∈ Ioo a b ∧ q.1 + q.2 ∈ Ioo a b} := ⟨ht, hs⟩
          simp only [Function.uncurry, F, W, ht, hs, hmem, indicator_of_mem]
        · have hmem : (t, τ) ∉ {q : ℝ × ℝ | q.1 ∈ Ioo a b ∧ q.1 + q.2 ∈ Ioo a b} :=
            fun hq ↦ hs hq.2
          simp only [Function.uncurry, F, ht, hs, hmem, not_false_eq_true,
            indicator_of_mem, indicator_of_notMem]
      · have hmem : (t, τ) ∉ {q : ℝ × ℝ | q.1 ∈ Ioo a b ∧ q.1 + q.2 ∈ Ioo a b} :=
          fun hq ↦ ht hq.1
        simp only [Function.uncurry, F, ht, hmem, not_false_eq_true, indicator_of_notMem]
    rw [hF_eq, Measure.prod_restrict]
    exact (hdiff_ae.indicator hS).mono_measure Measure.restrict_le_self
  have hslice_bound (τ : ℝ) (hτ : τ ∈ Ioo (-h) h) :
      ∫⁻ t in Ioo a b, F t τ ≤ ENNReal.ofReal δ ^ p.toReal := by
    rcases lt_trichotomy τ 0 with hτ_neg | rfl | hτ_pos
    · set σ := -τ
      have hσ_pos : 0 < σ := neg_pos.mpr hτ_neg
      have hσ_lt : σ < h := by linarith [hτ.1]
      have hshift_eq : ∫⁻ t in Ioo a b, F t τ =
          ∫⁻ u in Ioo a (b - σ), ‖w (u + σ) - w u‖ₑ ^ p.toReal := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
          ← lintegral_add_right_eq_self (fun t ↦ (Ioo a b).indicator (fun x ↦ F x τ) t) σ]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ Ioo a (b - σ)
        · have hu1 : u + σ ∈ Ioo a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hu2 : u + σ + τ = u := by dsimp [σ]; ring
          have hu3 : u ∈ Ioo a b := ⟨hu.1, by linarith [hu.2]⟩
          simp only [hu, hu1, hu2, hu3, F, indicator_of_mem]
        · have hnot : ¬(u + σ ∈ Ioo a b ∧ u + σ + τ ∈ Ioo a b) := by
            rintro ⟨hu1, hu2⟩
            have hu2' : u ∈ Ioo a b := by convert hu2 using 1; dsimp [σ]; ring
            exact hu ⟨hu2'.1, by linarith [hu1.2]⟩
          by_cases hu1 : u + σ ∈ Ioo a b
          · have hu2 : u + σ + τ ∉ Ioo a b := fun h2 ↦ hnot ⟨hu1, h2⟩
            simp only [hu, hu1, hu2, F, not_false_eq_true, indicator_of_mem, indicator_of_notMem]
          · simp only [hu, hu1, not_false_eq_true, indicator_of_notMem]
      rw [hshift_eq]
      have hmeas_inc : AEStronglyMeasurable (fun u ↦ w (u + σ) - w u)
          (volume.restrict (Ioo a (b - σ))) := by
        have h1 : AEStronglyMeasurable (fun u ↦ w (u + σ)) (volume.restrict (Ioo a (b - σ))) := by
          have hsub_map : MapsTo (· + σ) (Ioo a (b - σ)) (Ioo a b) :=
            fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
          exact ((Lp.memLp w).comp_add_right_restrict_of_mapsTo hsub_map).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (w : ℝ → X₂) (volume.restrict (Ioo a (b - σ))) :=
          (Lp.aestronglyMeasurable w).mono_set (Ioo_subset_Ioo_right (by linarith))
        exact h1.sub h2
      have heLp := htrans σ hσ_pos hσ_lt
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas_inc] at heLp
      calc ∫⁻ u in Ioo a (b - σ), ‖w (u + σ) - w u‖ₑ ^ p.toReal
          = ((∫⁻ u in Ioo a (b - σ), ‖w (u + σ) - w u‖ₑ ^ p.toReal) ^
              (1 / p.toReal)) ^ p.toReal := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one]
        _ ≤ ENNReal.ofReal δ ^ p.toReal := ENNReal.rpow_le_rpow heLp hpr.le
    · have hF0 : ∀ t, F t 0 = 0 := fun t ↦ by
        by_cases ht : t ∈ Ioo a b
        · simp [F, ht, ENNReal.zero_rpow_of_pos hpr]
        · simp [F, ht]
      simp [hF0]
    · have hτ_lt : τ < h := hτ.2
      have hset_eq : ∫⁻ t in Ioo a b, F t τ =
          ∫⁻ t in Ioo a (b - τ), ‖w (t + τ) - w t‖ₑ ^ p.toReal := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ Ioo a (b - τ)
        · have ht1 : t ∈ Ioo a b := ⟨ht.1, by linarith [ht.2]⟩
          have ht2 : t + τ ∈ Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
          simp only [ht, ht1, ht2, F, indicator_of_mem, eNorm_sub_rev (w t) (w (t + τ))]
        · by_cases ht1 : t ∈ Ioo a b
          · have ht2 : t + τ ∉ Ioo a b := fun h2 ↦ ht ⟨ht1.1, by linarith [h2.2]⟩
            simp only [ht, ht1, ht2, F, not_false_eq_true, indicator_of_mem, indicator_of_notMem]
          · simp only [ht, ht1, not_false_eq_true, indicator_of_notMem]
      rw [hset_eq]
      have hmeas_inc : AEStronglyMeasurable (fun u ↦ w (u + τ) - w u)
          (volume.restrict (Ioo a (b - τ))) := by
        have h1 : AEStronglyMeasurable (fun u ↦ w (u + τ)) (volume.restrict (Ioo a (b - τ))) := by
          have hsub_map : MapsTo (· + τ) (Ioo a (b - τ)) (Ioo a b) :=
            fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
          exact ((Lp.memLp w).comp_add_right_restrict_of_mapsTo hsub_map).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (w : ℝ → X₂) (volume.restrict (Ioo a (b - τ))) :=
          (Lp.aestronglyMeasurable w).mono_set (Ioo_subset_Ioo_right (by linarith))
        exact h1.sub h2
      have heLp := htrans τ hτ_pos hτ_lt
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas_inc] at heLp
      calc ∫⁻ t in Ioo a (b - τ), ‖w (t + τ) - w t‖ₑ ^ p.toReal
          = ((∫⁻ t in Ioo a (b - τ), ‖w (t + τ) - w t‖ₑ ^ p.toReal) ^
              (1 / p.toReal)) ^ p.toReal := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one]
        _ ≤ ENNReal.ofReal δ ^ p.toReal := ENNReal.rpow_le_rpow heLp hpr.le
  have htotal_lint :
      ∫⁻ t in Ioo a b, ‖(w - steklovLp p a b N w) t‖ₑ ^ p.toReal ≤
        ENNReal.ofReal ((2 * δ) ^ p.toReal) := by
    calc ∫⁻ t in Ioo a b, ‖(w - steklovLp p a b N w) t‖ₑ ^ p.toReal
        ≤ (ENNReal.ofReal h)⁻¹ * ∑ k ∈ Finset.range N,
            ∫⁻ t in EvolutionSpace.steklovCell a b N k,
              ∫⁻ τ in Ioo (-h) h, F t τ := by
          refine hsum_lint.trans (mul_le_mul_right (Finset.sum_le_sum fun k hk ↦ ?_) _)
          exact setLIntegral_mono_ae' (EvolutionSpace.measurableSet_steklovCell a b N k)
            (Eventually.of_forall fun t htk ↦ hinner_shift k hk t htk)
      _ = (ENNReal.ofReal h)⁻¹ * ∫⁻ t in Ioo a b, ∫⁻ τ in Ioo (-h) h, F t τ := by
          rw [← lintegral_biUnion_finset (fun _ _ _ _ hjk ↦ hdisj hjk)
              (fun k _ ↦ EvolutionSpace.measurableSet_steklovCell a b N k),
            setLIntegral_congr hpts]
      _ = (ENNReal.ofReal h)⁻¹ * ∫⁻ τ in Ioo (-h) h, ∫⁻ t in Ioo a b, F t τ := by
          rw [lintegral_lintegral_swap hF_meas]
      _ ≤ (ENNReal.ofReal h)⁻¹ * ∫⁻ _ in Ioo (-h) h, ENNReal.ofReal δ ^ p.toReal :=
          mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ioo
            (Eventually.of_forall fun τ hτ ↦ hslice_bound τ hτ)) _
      _ ≤ ENNReal.ofReal ((2 * δ) ^ p.toReal) := by
          have hpr1 : 1 ≤ p.toReal := by
            simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)
          rw [setLIntegral_const, Real.volume_Ioo, show h - -h = 2 * h by ring,
            ENNReal.ofReal_mul zero_le_two, mul_comm (ENNReal.ofReal δ ^ p.toReal),
            ← mul_assoc, ← mul_assoc, mul_comm (ENNReal.ofReal h)⁻¹, mul_assoc (ENNReal.ofReal 2),
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hh).ne' ENNReal.ofReal_ne_top, mul_one,
            Real.mul_rpow zero_le_two hδ0,
            ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
            ENNReal.ofReal_rpow_of_nonneg hδ0 hpr.le]
          gcongr
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (2 : ℝ) ^ p.toReal := Real.rpow_le_rpow_of_exponent_le one_le_two hpr1
  have heLp_le : eLpNorm (w - steklovLp p a b N w) p (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal (2 * δ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hg_meas]
    calc (∫⁻ t in Ioo a b, ‖(w - steklovLp p a b N w) t‖ₑ ^ p.toReal) ^ (1 / p.toReal)
        ≤ (ENNReal.ofReal ((2 * δ) ^ p.toReal)) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow htotal_lint (by positivity)
      _ = ENNReal.ofReal (2 * δ) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg zero_le_two hδ0) hpr.le,
            ← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]
  rw [Lp.norm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma norm_compLp_sub_steklovLp_le_of_translation_bound
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {ι₁ : X₀ →L[ℝ] X₁} {ι₂ : X₁ →L[ℝ] X₂} {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {η C δ : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C) (hδ0 : 0 ≤ δ)
    (hEhr : ∀ x, ‖ι₁ x‖ ≤ η * ‖x‖ + C * ‖ι₂ (ι₁ x)‖)
    {u : Lp X₀ p (volume.restrict (Ioo a b))}
    (htrans : ∀ τ : ℝ, 0 < τ → τ < (b - a) / N →
      eLpNorm (fun t ↦ ι₂ (ι₁ (u (t + τ))) - ι₂ (ι₁ (u t))) p
        (volume.restrict (Ioo a (b - τ))) ≤ ENNReal.ofReal δ) :
    ‖ι₁.compLp u - steklovLp p a b N (ι₁.compLp u)‖ ≤ η * (2 * ‖u‖) + C * (2 * δ) := by
  let z : Lp X₀ p (volume.restrict (Ioo a b)) := u - steklovLp p a b N u
  let w : Lp X₂ p (volume.restrict (Ioo a b)) := (ι₂.comp ι₁).compLp u
  have hz_ι₁ : ι₁.compLp z = ι₁.compLp u - steklovLp p a b N (ι₁.compLp u) :=
    (map_sub (ι₁.compLpL p (volume.restrict (Ioo a b))) u (steklovLp p a b N u)).trans
      (congrArg (ι₁.compLp u - ·) (compLp_steklovLp ι₁ a b N u))
  have hz_ι₂ : (ι₂.comp ι₁).compLp z = w - steklovLp p a b N w :=
    (map_sub ((ι₂.comp ι₁).compLpL p (volume.restrict (Ioo a b))) u (steklovLp p a b N u)).trans
      (congrArg (w - ·) (compLp_steklovLp (ι₂.comp ι₁) a b N u))
  have hLp_ehr : ‖ι₁.compLp z‖ ≤ η * ‖z‖ + C * ‖(ι₂.comp ι₁).compLp z‖ := by
    refine Lp.norm_le_add_of_ae_norm_le hη hC ?_
    filter_upwards [ι₁.coeFn_compLp z, (ι₂.comp ι₁).coeFn_compLp z] with s hs1 hs2
    rw [hs1, hs2, ContinuousLinearMap.comp_apply]; exact hEhr (z s)
  have hz_norm : ‖z‖ ≤ 2 * ‖u‖ := (norm_sub_le _ _).trans <|
    (add_le_add_right (norm_steklovLp_apply_le hp a b N u) _).trans_eq (two_mul _).symm
  have hw_osc : ‖w - steklovLp p a b N w‖ ≤ 2 * δ := by
    refine norm_sub_steklovLp_le_of_translation_bound hp hab hN hδ0 fun τ hτ0 hτh ↦ ?_
    have hae_w : (w : ℝ → X₂) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ ι₂ (ι₁ (u t)) := by
      filter_upwards [(ι₂.comp ι₁).coeFn_compLp u] with t ht
      rw [ht, ContinuousLinearMap.comp_apply]
    have hae_sub : (fun t ↦ w (t + τ) - w t) =ᵐ[volume.restrict (Ioo a (b - τ))]
        fun t ↦ ι₂ (ι₁ (u (t + τ))) - ι₂ (ι₁ (u t)) := by
      have hsub1 : Ioo a (b - τ) ⊆ Ioo a b := Ioo_subset_Ioo_right (by linarith)
      have hmap : MapsTo (· + τ) (Ioo a (b - τ)) (Ioo a b) :=
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hae_shift : (fun t ↦ w (t + τ)) =ᵐ[volume.restrict (Ioo a (b - τ))]
          fun t ↦ ι₂ (ι₁ (u (t + τ))) := by
        have hmp := (measurePreserving_add_right volume τ).restrict_preimage_emb
          (measurableEmbedding_addRight τ) (Ioo a b)
        exact ae_mono (Measure.restrict_mono_set volume hmap.subset_preimage)
          (hmp.quasiMeasurePreserving.ae_eq_comp hae_w)
      filter_upwards [hae_shift, ae_restrict_of_ae_restrict_of_subset hsub1 hae_w] with t ht1 ht2
      rw [ht1, ht2]
    exact (eLpNorm_congr_ae hae_sub).trans_le (htrans τ hτ0 hτh)
  rw [← hz_ι₁]; rw [hz_ι₂] at hLp_ehr
  exact hLp_ehr.trans (add_le_add (mul_le_mul_of_nonneg_left hz_norm hη)
    (mul_le_mul_of_nonneg_left hw_osc hC))

/-- **Simon's translation-equicontinuity compactness criterion in `L^p(a, b; X₁)`.**
If `ι₁ : X₀ →L[ℝ] X₁` is compact, `ι₂ : X₁ →L[ℝ] X₂` is injective, `1 ≤ p < ∞`, `u_n` is
bounded in `L^p(a, b; X₀)`, and the `L^p(a, b - τ; X₂)` translation increments of
`t ↦ ι₂ (ι₁ (u_n t))` vanish uniformly in `n` as `τ → 0⁺`, then `(ι₁.compLp (u_n))` admits a
strongly convergent subsequence in `L^p(a, b; X₁)`. -/
theorem exists_subseq_tendsto_compLp_of_translation_equicontinuous
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {ι₁ : X₀ →L[ℝ] X₁} (hι₁ : IsCompactOperator ι₁)
    {ι₂ : X₁ →L[ℝ] X₂} (hι₂ : Function.Injective ι₂) {a b : ℝ} (hab : a < b)
    {u : ℕ → Lp X₀ p (volume.restrict (Ioo a b))}
    {M₀ : ℝ} (hu_bdd : ∀ n, ‖u n‖ ≤ M₀)
    (hequicont : ∀ δ > 0, ∃ h₀ > 0, ∀ τ : ℝ, 0 < τ → τ < h₀ → ∀ n,
      eLpNorm (fun t ↦ ι₂ (ι₁ (u n (t + τ))) - ι₂ (ι₁ (u n t))) p
        (volume.restrict (Ioo a (b - τ))) ≤ ENNReal.ofReal δ) :
    ∃ (φ : ℕ → ℕ) (u_lim : Lp X₁ p (volume.restrict (Ioo a b))),
      StrictMono φ ∧ Tendsto (fun k ↦ ι₁.compLp (u (φ k))) atTop (𝓝 u_lim) := by
  have hS_tb : TotallyBounded (range fun n ↦ ι₁.compLp (u n)) := by
    rw [Metric.totallyBounded_iff]; intro ε hε
    let B₀ : ℝ := max M₀ 1
    have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
    let η : ℝ := ε / (8 * B₀); have hη : 0 < η := div_pos hε (by positivity)
    have hι₁_lin : IsCompactOperator ι₁.toLinearMap := hι₁
    obtain ⟨C, hC0, hEhrling⟩ := hι₁_lin.exists_norm_le_mul_norm_add_mul_norm hι₂ hη
    let C₁ : ℝ := max C 1
    have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    let δ : ℝ := ε / (16 * C₁)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    obtain ⟨h₀, hh₀_pos, htrans⟩ := hequicont δ hδ_pos
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / h₀)
    let N : ℕ := max N₀ 1
    have hN_pos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_max_right N₀ 1)
    have hstep_lt : (b - a) / (N : ℝ) < h₀ := by
      have hgt : (b - a) / h₀ < (N : ℝ) :=
        hN₀.trans_le (Nat.cast_le.mpr (le_max_left N₀ 1))
      exact (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr
        (by linarith [(div_lt_iff₀ hh₀_pos).mp hgt])
    let P : Lp X₀ p (volume.restrict (Ioo a b)) →L[ℝ] Lp X₁ p (volume.restrict (Ioo a b)) :=
      (steklovLp (X := X₁) p a b N).comp (ι₁.compLpL p (volume.restrict (Ioo a b)))
    have hP_tb : TotallyBounded (P '' Metric.closedBall 0 B₀) :=
      IsCompactOperator.totallyBounded_image_closedBall
        (f := P.toLinearMap) (isCompactOperator_steklovLp_comp_compLpL hι₁ a b N) B₀
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.1 hP_tb (ε / 2) (half_pos hε)
    refine ⟨t, ht_fin, ?_⟩; rintro _ ⟨n, rfl⟩
    have hu_mem_ball : u n ∈ Metric.closedBall (0 : Lp X₀ p (volume.restrict (Ioo a b))) B₀ :=
      mem_closedBall_zero_iff.2 ((hu_bdd n).trans (le_max_left M₀ 1))
    rcases mem_iUnion₂.1 (ht_cov ⟨u n, hu_mem_ball, rfl⟩) with ⟨y, hy, hdist_y⟩
    refine mem_iUnion₂.2 ⟨y, hy, ?_⟩
    have hP_apply : P (u n) = steklovLp p a b N (ι₁.compLp (u n)) := rfl
    have hdiff_lt : dist (ι₁.compLp (u n)) (P (u n)) < ε / 2 := by
      rw [dist_eq_norm, hP_apply]
      have hstep := norm_compLp_sub_steklovLp_le_of_translation_bound hp hab hN_pos hη.le hC0
        hδ_pos.le hEhrling fun τ hτ0 hτN ↦ htrans τ hτ0 (hτN.trans hstep_lt) n
      have hterm1 : η * (2 * ‖u n‖) ≤ ε / 4 :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((hu_bdd n).trans (le_max_left M₀ 1)) zero_le_two) hη.le).trans_eq
          (by dsimp only [η]; field_simp [hB₀_pos.ne']; ring)
      have hterm2 : C * (2 * δ) < ε / 4 := by
        have hle : C * (2 * δ) ≤ C₁ * (2 * δ) :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
        have heq : C₁ * (2 * δ) = ε / 8 := by dsimp only [δ]; field_simp [hC₁_pos.ne']; ring
        linarith
      linarith
    exact (dist_triangle _ (P (u n)) _).trans_lt
      ((add_lt_add hdiff_lt hdist_y).trans_eq (add_halves ε))
  obtain ⟨u_lim, -, φ, hφ_mono, hφ_tendsto⟩ :=
    (hS_tb.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
      fun n ↦ subset_closure ⟨n, rfl⟩
  exact ⟨φ, u_lim, hφ_mono, hφ_tendsto⟩

/-- Filter-limit formulation of Simon's translation-equicontinuity compactness criterion:
uniform translation equicontinuity via `Tendsto (fun τ ↦ ⨆ n, eLpNorm ...) (𝓝[>] 0) (𝓝 0)`. -/
theorem exists_subseq_tendsto_compLp_of_tendsto_translation
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {ι₁ : X₀ →L[ℝ] X₁} (hι₁ : IsCompactOperator ι₁)
    {ι₂ : X₁ →L[ℝ] X₂} (hι₂ : Function.Injective ι₂) {a b : ℝ} (hab : a < b)
    {u : ℕ → Lp X₀ p (volume.restrict (Ioo a b))}
    {M₀ : ℝ} (hu_bdd : ∀ n, ‖u n‖ ≤ M₀)
    (htend : Tendsto
      (fun τ : ℝ ↦ ⨆ n, eLpNorm (fun t ↦ ι₂ (ι₁ (u n (t + τ))) - ι₂ (ι₁ (u n t))) p
        (volume.restrict (Ioo a (b - τ)))) (𝓝[>] 0) (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (u_lim : Lp X₁ p (volume.restrict (Ioo a b))),
      StrictMono φ ∧ Tendsto (fun k ↦ ι₁.compLp (u (φ k))) atTop (𝓝 u_lim) := by
  refine exists_subseq_tendsto_compLp_of_translation_equicontinuous hp hι₁ hι₂ hab hu_bdd
    fun δ hδ ↦ ?_
  have hev := htend.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hδ))
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨h₀, hh₀_pos, hh₀⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨h₀, hh₀_pos, fun τ hτ0 hτh n ↦ ?_⟩
  have hdist : dist τ 0 < h₀ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hτ0]
  exact (le_iSup _ n).trans (hh₀ hdist hτ0)

end SimonTranslationCompactness

/-! ### Part 2: Critical `q = 1` and Uniform `C([a, b]; X₁)` Aubin--Lions--Simon Compactness -/

section EndpointAubinLions

private lemma eLpNorm_one_translation_le_of_hasWeakLineDerivOn_L1
    {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {a b : ℝ} {w : ℝ → X₂} {v : Lp X₂ 1 (volume.restrict (Ioo a b))}
    (hw : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w v 1)
    {τ : ℝ} (hτ0 : 0 < τ) :
    eLpNorm (fun t ↦ w (t + τ) - w t) 1 (volume.restrict (Ioo a (b - τ))) ≤
      ENNReal.ofReal (τ * ‖v‖) := by
  have hv_int : IntegrableOn (v : ℝ → X₂) (Ioo a b) volume :=
    (Lp.memLp v).integrable le_rfl
  obtain ⟨z, hz_cont, hz_ae⟩ := hw.exists_continuousOn_ae_eq hv_int
  have hsub1 : Ioo a (b - τ) ⊆ Ioo a b := Ioo_subset_Ioo_right (by linarith)
  have hmap : MapsTo (· + τ) (Ioo a (b - τ)) (Ioo a b) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hae_shift : (fun t ↦ w (t + τ)) =ᵐ[volume.restrict (Ioo a (b - τ))]
      fun t ↦ z (t + τ) := by
    have hmp := (measurePreserving_add_right volume τ).restrict_preimage_emb
      (measurableEmbedding_addRight τ) (Ioo a b)
    exact ae_mono (Measure.restrict_mono_set volume hmap.subset_preimage)
      (hmp.quasiMeasurePreserving.ae_eq_comp hz_ae)
  have hae_diff : (fun t ↦ w (t + τ) - w t) =ᵐ[volume.restrict (Ioo a (b - τ))]
      fun t ↦ z (t + τ) - z t := by
    filter_upwards [hae_shift, ae_restrict_of_ae_restrict_of_subset hsub1 hz_ae] with t ht1 ht2
    rw [ht1, ht2]
  have hz_diff_meas : AEStronglyMeasurable (fun t ↦ z (t + τ) - z t)
      (volume.restrict (Ioo a (b - τ))) := by
    have hc1 : ContinuousOn (fun t ↦ z (t + τ)) (Ioo a (b - τ)) :=
      hz_cont.comp (continuousOn_id.add continuousOn_const)
        (fun t ht ↦ Ioo_subset_Icc_self (hmap ht))
    exact (hc1.sub (hz_cont.mono (hsub1.trans Ioo_subset_Icc_self))).aestronglyMeasurable
      measurableSet_Ioo
  rw [eLpNorm_congr_ae hae_diff, eLpNorm_one_eq_lintegral_eNorm hz_diff_meas]
  have hpt (t : ℝ) (ht : t ∈ Ioo a (b - τ)) :
      ‖z (t + τ) - z t‖ₑ ≤ ∫⁻ s in Ioo t (t + τ), ‖v s‖ₑ := by
    have ht_cc : t ∈ Icc a b := Ioo_subset_Icc_self (hsub1 ht)
    have htτ_cc : t + τ ∈ Icc a b := Ioo_subset_Icc_self (hmap ht)
    have hftc := (hw.integral_eq_sub hv_int hz_cont hz_ae ht_cc htτ_cc).symm
    have hle : ‖z (t + τ) - z t‖ ≤ ∫ s in Ioo t (t + τ), ‖v s‖ := by
      rw [hftc, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      exact MeasureTheory.norm_integral_le_integral_norm _
    have hv_sub : Ioo t (t + τ) ⊆ Ioo a b := fun s hs ↦ ⟨by linarith [ht.1, hs.1],
      by linarith [ht.2, hs.2]⟩
    rw [← ofReal_norm, ← ofReal_integral_norm_eq_lintegral_eNorm (hv_int.mono_set hv_sub)]
    exact ENNReal.ofReal_le_ofReal hle
  set G : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ (Ioo t (t + τ)).indicator (fun r ↦ ‖v r‖ₑ) s
  have hG_meas : AEMeasurable (Function.uncurry G)
      ((volume.restrict (Ioo a (b - τ))).prod (volume.restrict (Ioo a b))) := by
    have hv_enorm : AEMeasurable (fun q : ℝ × ℝ ↦ ‖v q.2‖ₑ)
        ((volume.restrict (Ioo a (b - τ))).prod (volume.restrict (Ioo a b))) :=
      (Lp.aestronglyMeasurable v).eNorm.comp_snd
    have hset : MeasurableSet {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 < q.1 + τ} :=
      (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_fst.add measurable_const))
    have hG_eq : Function.uncurry G =
        {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 < q.1 + τ}.indicator fun q ↦ ‖v q.2‖ₑ := by
      ext ⟨t, s⟩
      by_cases hts : s ∈ Ioo t (t + τ)
      · have hq : (t, s) ∈ {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 < q.1 + τ} := hts
        simp only [Function.uncurry, G, hts, hq, indicator_of_mem]
      · have hq : (t, s) ∉ {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 < q.1 + τ} := hts
        simp only [Function.uncurry, G, hts, hq, not_false_eq_true, indicator_of_notMem]
    rw [hG_eq]; exact hv_enorm.indicator hset
  calc ∫⁻ t in Ioo a (b - τ), ‖z (t + τ) - z t‖ₑ
      ≤ ∫⁻ t in Ioo a (b - τ), ∫⁻ s in Ioo a b, G t s := by
        refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht ↦ ?_)
        have hsub_t : Ioo t (t + τ) ⊆ Ioo a b := fun s hs ↦
          ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
        refine (hpt t ht).trans_eq ?_
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun s ↦ ?_
        by_cases hst : s ∈ Ioo t (t + τ)
        · simp only [hst, hsub_t hst, G, indicator_of_mem]
        · by_cases hs : s ∈ Ioo a b <;> simp [hst, hs, G]
    _ = ∫⁻ s in Ioo a b, ∫⁻ t in Ioo a (b - τ), G t s := lintegral_lintegral_swap hG_meas
    _ ≤ ∫⁻ s in Ioo a b, ENNReal.ofReal τ * ‖v s‖ₑ := by
        refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun s _ ↦ ?_)
        have hG_s : ∀ t, G t s = (Ioo (s - τ) s).indicator (fun _ ↦ ‖v s‖ₑ) t := fun t ↦ by
          by_cases hts : s ∈ Ioo t (t + τ)
          · have hst : t ∈ Ioo (s - τ) s := ⟨by linarith [hts.2], hts.1⟩
            simp [G, hts, hst]
          · have hst : t ∉ Ioo (s - τ) s := fun h1 ↦ hts ⟨h1.2, by linarith [h1.1]⟩
            simp [G, hts, hst]
        simp_rw [hG_s]
        rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, mul_comm]
        gcongr
        calc volume.restrict (Ioo a (b - τ)) (Ioo (s - τ) s)
            ≤ volume (Ioo (s - τ) s) := Measure.restrict_apply_le _ _
          _ = ENNReal.ofReal τ := by rw [Real.volume_Ioo]; ring_nf
    _ = ENNReal.ofReal (τ * ‖v‖) := by
        rw [lintegral_const_mul'' _ (Lp.aestronglyMeasurable v).eNorm,
          ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable v),
          ENNReal.ofReal_mul hτ0.le, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v)]

variable {X₀ X₁ X₂ : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]

/-- **Critical `q = 1` Banach-space Aubin--Lions--Simon compactness (single `r < p`).**
If `ι₁ : X₀ →L[ℝ] X₁` is compact, `ι₂ : X₁ →L[ℝ] X₂` is injective, `1 ≤ r < p ≤ ∞`, `u_n` is
bounded in `L^p(a, b; X₀)`, and `t ↦ ι₂ (ι₁ (u_n t))` has weak time derivative `v_n` bounded in
`L^1(a, b; X₂)`, then `(u_n)` admits a subsequence along which `ι₁ ∘ u_{φ(k)}` converges strongly
in `L^r(a, b; X₁)`. -/
theorem exists_subseq_tendsto_Lp_of_hasWeakLineDerivOn_L1
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hrp : r < p)
    {ι₁ : X₀ →L[ℝ] X₁} (hι₁ : IsCompactOperator ι₁)
    {ι₂ : X₁ →L[ℝ] X₂} (hι₂ : Function.Injective ι₂) {a b : ℝ} (hab : a < b)
    {u : ℕ → Lp X₀ p (volume.restrict (Ioo a b))}
    {v : ℕ → Lp X₂ 1 (volume.restrict (Ioo a b))}
    {M₀ M₁ : ℝ} (hu_bdd : ∀ n, ‖u n‖ ≤ M₀) (hv_bdd : ∀ n, ‖v n‖ ≤ M₁)
    (hderiv : ∀ n,
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι₂ (ι₁ (u n t))) (v n) 1) :
    ∃ (φ : ℕ → ℕ) (u_lim : Lp X₁ r (volume.restrict (Ioo a b))),
      StrictMono φ ∧
      Tendsto (fun k ↦ ((Lp.memLp (ι₁.compLp (u (φ k)))).mono_exponent hrp.le).toLp
        (ι₁.compLp (u (φ k)))) atTop (𝓝 u_lim) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let u1 : ℕ → Lp X₀ 1 (volume.restrict (Ioo a b)) := fun n ↦
    ((Lp.memLp (u n)).mono_exponent (Fact.out : 1 ≤ p)).toLp (u n)
  have hu1_ae (n : ℕ) : (u1 n : ℝ → X₀) =ᵐ[volume.restrict (Ioo a b)] u n := MemLp.coeFn_toLp _
  have hexp_nonneg : 0 ≤ 1 - 1 / p.toReal := by
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · simp
    · have hp1 : 1 ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hp_top (Fact.out : (1 : ℝ≥0∞) ≤ p)
      exact sub_nonneg.2 (div_le_one_of_le₀ hp1 (zero_le_one.trans hp1))
  let Kvol : ℝ := (volume (Ioo a b) ^ (1 - 1 / p.toReal)).toReal
  have hu1_bdd (n : ℕ) : ‖u1 n‖ ≤ max M₀ 0 * Kvol := by
    have heLp : eLpNorm (u1 n) 1 (volume.restrict (Ioo a b)) ≤
        eLpNorm (u n) p (volume.restrict (Ioo a b)) *
          volume (Ioo a b) ^ (1 - 1 / p.toReal) := by
      rw [eLpNorm_congr_ae (hu1_ae n)]
      simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p)
        (Lp.aestronglyMeasurable (u n))
    have hrpow_ne_top : volume (Ioo a b) ^ (1 - 1 / p.toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hexp_nonneg measure_Ioo_lt_top.ne
    rw [Lp.norm_def]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _) hrpow_ne_top)
      heLp).trans ?_
    rw [ENNReal.toReal_mul, ← Lp.norm_def]
    exact mul_le_mul_of_nonneg_right ((hu_bdd n).trans (le_max_left M₀ 0)) ENNReal.toReal_nonneg
  have hequicont1 : ∀ δ > 0, ∃ h₀ > 0, ∀ τ : ℝ, 0 < τ → τ < h₀ → ∀ n,
      eLpNorm (fun t ↦ ι₂ (ι₁ (u1 n (t + τ))) - ι₂ (ι₁ (u1 n t))) 1
        (volume.restrict (Ioo a (b - τ))) ≤ ENNReal.ofReal δ := by
    intro δ hδ
    let B₁ : ℝ := max M₁ 1
    have hB₁_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_right M₁ 1)
    let h₀ : ℝ := min (b - a) (δ / B₁)
    have hh₀_pos : 0 < h₀ := lt_min (sub_pos.mpr hab) (div_pos hδ hB₁_pos)
    refine ⟨h₀, hh₀_pos, fun τ hτ0 hτh n ↦ ?_⟩
    have hτ_lt_δ : τ < δ / B₁ := hτh.trans_le (min_le_right _ _)
    have hderiv1 : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun t ↦ ι₂ (ι₁ (u1 n t))) (v n) 1 :=
      (hderiv n).congr_ae ((hu1_ae n).symm.fun_comp (fun x ↦ ι₂ (ι₁ x)))
    refine (eLpNorm_one_translation_le_of_hasWeakLineDerivOn_L1 hderiv1 hτ0).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    calc τ * ‖v n‖ ≤ τ * B₁ :=
          mul_le_mul_of_nonneg_left ((hv_bdd n).trans (le_max_left M₁ 1)) hτ0.le
      _ ≤ (δ / B₁) * B₁ := mul_le_mul_of_nonneg_right hτ_lt_δ.le hB₁_pos.le
      _ = δ := div_mul_cancel₀ δ hB₁_pos.ne'
  obtain ⟨φ, w1_lim, hφ_mono, hφ_L1⟩ :=
    exists_subseq_tendsto_compLp_of_translation_equicontinuous (p := 1) ENNReal.one_ne_top
      hι₁ hι₂ hab hu1_bdd hequicont1
  let w_p : ℕ → Lp X₁ p (volume.restrict (Ioo a b)) := fun k ↦ ι₁.compLp (u (φ k))
  let w_r : ℕ → Lp X₁ r (volume.restrict (Ioo a b)) := fun k ↦
    ((Lp.memLp (w_p k)).mono_exponent hrp.le).toLp (w_p k)
  let w_1 : ℕ → Lp X₁ 1 (volume.restrict (Ioo a b)) := fun k ↦ ι₁.compLp (u1 (φ k))
  have hw1_ae_wp (k : ℕ) : (w_1 k : ℝ → X₁) =ᵐ[volume.restrict (Ioo a b)] w_p k := by
    filter_upwards [ι₁.coeFn_compLp (u1 (φ k)), ι₁.coeFn_compLp (u (φ k)), hu1_ae (φ k)]
      with t ht1 htp hu1t
    rw [ht1, htp, hu1t]
  have hwr_ae_wp (k : ℕ) : (w_r k : ℝ → X₁) =ᵐ[volume.restrict (Ioo a b)] w_p k :=
    MemLp.coeFn_toLp _
  have hwp_bdd (k : ℕ) : ‖w_p k‖ ≤ ‖ι₁‖ * max M₀ 0 :=
    ((ι₁.compLpL p (volume.restrict (Ioo a b))).le_opNorm _).trans
      (mul_le_mul ι₁.norm_compLpL_le ((hu_bdd (φ k)).trans (le_max_left M₀ 0))
        (norm_nonneg _) (norm_nonneg _))
  rcases (Fact.out : 1 ≤ r).eq_or_lt with rfl | hr1
  · refine ⟨φ, w1_lim, hφ_mono, hφ_L1.congr fun k ↦ Lp.ext ?_⟩
    exact (hw1_ae_wp k).trans (hwr_ae_wp k).symm
  · obtain ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩ := exists_inv_eq_of_mem_Ioo one_ne_zero ⟨hr1, hrp⟩
    have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ1
    have hwr_cauchy : CauchySeq w_r := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      let Bp : ℝ := max (2 * (‖ι₁‖ * max M₀ 0)) 1
      have hBp_pos : 0 < Bp := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
      let δ1 : ℝ := (ε / (2 * Bp ^ θ)) ^ ((1 - θ)⁻¹)
      have hδ1_pos : 0 < δ1 := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hφ_L1.cauchySeq δ1 hδ1_pos
      refine ⟨K, fun j hj k hk ↦ ?_⟩; rw [dist_eq_norm]
      have hinterp : ‖w_r j - w_r k‖ ≤
          ‖w_1 j - w_1 k‖ ^ (1 - θ) * ‖w_p j - w_p k‖ ^ θ := by
        refine Lp.norm_le_norm_rpow_mul_norm_rpow_of_ae_eq ⟨hθ0.le, hθ1.le⟩ hθ_eq ?_ ?_
        · filter_upwards [Lp.coeFn_sub (w_r j) (w_r k), Lp.coeFn_sub (w_1 j) (w_1 k),
            hwr_ae_wp j, hwr_ae_wp k, hw1_ae_wp j, hw1_ae_wp k] with t hsub_r hsub_1 hrj hrk h1j h1k
          rw [hsub_r, hsub_1, Pi.sub_apply, Pi.sub_apply, hrj, hrk, h1j, h1k]
        · filter_upwards [Lp.coeFn_sub (w_r j) (w_r k), Lp.coeFn_sub (w_p j) (w_p k),
            hwr_ae_wp j, hwr_ae_wp k] with t hsub_r hsub_p hrj hrk
          rw [hsub_r, hsub_p, Pi.sub_apply, Pi.sub_apply, hrj, hrk]
      have hw1_lt : ‖w_1 j - w_1 k‖ < δ1 := by simpa only [dist_eq_norm] using hK j hj k hk
      have hwp_le : ‖w_p j - w_p k‖ ≤ Bp :=
        ((norm_sub_le _ _).trans (by linarith [hwp_bdd j, hwp_bdd k])).trans (le_max_left _ 1)
      calc ‖w_r j - w_r k‖
          ≤ ‖w_1 j - w_1 k‖ ^ (1 - θ) * ‖w_p j - w_p k‖ ^ θ := hinterp
        _ ≤ δ1 ^ (1 - θ) * Bp ^ θ :=
            mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hw1_lt.le h1θ_pos.le)
              (Real.rpow_le_rpow (norm_nonneg _) hwp_le hθ0.le)
              (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hδ1_pos.le _)
        _ = ε / 2 := by
            dsimp only [δ1]
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1θ_pos.ne', Real.rpow_one]
            have hBpθ : (Bp ^ θ) ≠ 0 := (Real.rpow_pos_of_pos hBp_pos θ).ne'
            field_simp [hBpθ]
        _ < ε := half_lt_self hε
    obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete hwr_cauchy
    exact ⟨φ, u_lim, hφ_mono, hu_lim⟩

/-- **Simultaneous critical `q = 1` Aubin--Lions--Simon compactness across all `1 ≤ r < p`.**
Under the hypotheses of `exists_subseq_tendsto_Lp_of_hasWeakLineDerivOn_L1` with `1 < p ≤ ∞`,
there exist a single strictly increasing subsequence `φ : ℕ → ℕ` and a single limit
`u_lim ∈ L^p(a, b; X₁)` such that for every `1 ≤ r < p`, `ι₁ ∘ u_{φ(k)} → u_lim` strongly in
`L^r(a, b; X₁)`. -/
theorem exists_subseq_forall_tendsto_Lp_of_hasWeakLineDerivOn_L1
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    {ι₁ : X₀ →L[ℝ] X₁} (hι₁ : IsCompactOperator ι₁)
    {ι₂ : X₁ →L[ℝ] X₂} (hι₂ : Function.Injective ι₂) {a b : ℝ} (hab : a < b)
    {u : ℕ → Lp X₀ p (volume.restrict (Ioo a b))}
    {v : ℕ → Lp X₂ 1 (volume.restrict (Ioo a b))}
    {M₀ M₁ : ℝ} (hu_bdd : ∀ n, ‖u n‖ ≤ M₀) (hv_bdd : ∀ n, ‖v n‖ ≤ M₁)
    (hderiv : ∀ n,
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι₂ (ι₁ (u n t))) (v n) 1) :
    ∃ (φ : ℕ → ℕ) (u_lim : Lp X₁ p (volume.restrict (Ioo a b))),
      StrictMono φ ∧
      ∀ (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrp : r < p),
        Tendsto (fun k ↦ ((Lp.memLp (ι₁.compLp (u (φ k)))).mono_exponent hrp.le).toLp
          (ι₁.compLp (u (φ k))))
          atTop (𝓝 (((Lp.memLp u_lim).mono_exponent hrp.le).toLp u_lim)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨φ₀, w1_lim, hφ₀_mono, hφ₀_L1⟩ :=
    exists_subseq_tendsto_Lp_of_hasWeakLineDerivOn_L1 (r := 1) hp1 hι₁ hι₂ hab hu_bdd hv_bdd hderiv
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hφ₀_L1).exists_seq_tendsto_ae
  let φ : ℕ → ℕ := φ₀ ∘ ψ
  have hφ_mono : StrictMono φ := hφ₀_mono.comp hψ_mono
  let w_p : ℕ → Lp X₁ p (volume.restrict (Ioo a b)) := fun k ↦ ι₁.compLp (u (φ k))
  let B : ℝ := ‖ι₁‖ * max M₀ 0
  have hB0 : 0 ≤ B := by positivity
  have hwp_bdd (k : ℕ) : ‖w_p k‖ ≤ B :=
    ((ι₁.compLpL p (volume.restrict (Ioo a b))).le_opNorm _).trans
      (mul_le_mul ι₁.norm_compLpL_le ((hu_bdd (φ k)).trans (le_max_left M₀ 0))
        (norm_nonneg _) (norm_nonneg _))
  have hae_conv : ∀ᵐ t ∂volume.restrict (Ioo a b),
      Tendsto (fun k ↦ w_p k t) atTop (𝓝 (w1_lim t)) := by
    filter_upwards [hψ_ae, ae_all_iff.mpr fun k ↦
      MemLp.coeFn_toLp ((Lp.memLp (w_p k)).mono_exponent hp1.le)] with t ht hct
    exact ht.congr hct
  have hw1_mem_p : MemLp w1_lim p (volume.restrict (Ioo a b)) := by
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · have hbd_k (k : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖w_p k t‖ ≤ B := by
        filter_upwards [ae_le_eLpNormEssSup (f := w_p k) (μ := volume.restrict (Ioo a b))] with t ht
        have heLp_k : eLpNormEssSup (w_p k) (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal B := by
          rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable (w_p k))]
          exact (ENNReal.le_ofReal_iff_toReal_le (Lp.eLpNorm_ne_top (w_p k)) hB0).2 (hwp_bdd k)
        exact (ENNReal.ofReal_le_ofReal_iff hB0).1 (ofReal_norm (w_p k t) ▸ ht.trans heLp_k)
      refine MemLp.of_bound (Lp.aestronglyMeasurable w1_lim) B ?_
      filter_upwards [hae_conv, ae_all_iff.mpr hbd_k] with t ht hbt
      exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp ht) (Eventually.of_forall hbt)
    · have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
      have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top
        (Lp.aestronglyMeasurable w1_lim)]
      have hae_liminf : ∀ᵐ t ∂volume.restrict (Ioo a b),
          ‖w1_lim t‖ₑ ^ p.toReal = liminf (fun k ↦ ‖w_p k t‖ₑ ^ p.toReal) atTop := by
        filter_upwards [hae_conv] with t ht
        exact (((ENNReal.continuous_rpow_const.tendsto _).comp
          (continuous_eNorm.continuousAt.tendsto.comp ht)).liminf_eq).symm
      have hbd_lint (k : ℕ) : ∫⁻ t in Ioo a b, ‖w_p k t‖ₑ ^ p.toReal ≤
          ENNReal.ofReal (B ^ p.toReal) := by
        have heLp_k : eLpNorm (w_p k) p (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal B :=
          (ENNReal.le_ofReal_iff_toReal_le (Lp.eLpNorm_ne_top (w_p k)) hB0).2 (hwp_bdd k)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable (w_p k))]
          at heLp_k
        calc ∫⁻ t in Ioo a b, ‖w_p k t‖ₑ ^ p.toReal
            = ((∫⁻ t in Ioo a b, ‖w_p k t‖ₑ ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal := by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one]
          _ ≤ ENNReal.ofReal B ^ p.toReal := ENNReal.rpow_le_rpow heLp_k hpr.le
          _ = ENNReal.ofReal (B ^ p.toReal) := ENNReal.ofReal_rpow_of_nonneg hB0 hpr.le
      rw [lintegral_congr_ae hae_liminf]
      exact ((lintegral_liminf_le' fun k ↦
        ((Lp.aestronglyMeasurable (w_p k)).eNorm).pow_const p.toReal).trans
        (liminf_le_of_frequently_le' (Frequently.of_forall hbd_lint))).trans_lt
        ENNReal.ofReal_lt_top
  let u_lim : Lp X₁ p (volume.restrict (Ioo a b)) := hw1_mem_p.toLp w1_lim
  have hu_lim_ae : (u_lim : ℝ → X₁) =ᵐ[volume.restrict (Ioo a b)] w1_lim := hw1_mem_p.coeFn_toLp
  have hφ_L1' : Tendsto (fun k ↦ ((Lp.memLp (w_p k)).mono_exponent hp1.le).toLp (w_p k))
      atTop (𝓝 w1_lim) := hφ₀_L1.comp hψ_mono.tendsto_atTop
  refine ⟨φ, u_lim, hφ_mono, fun r _ hrp ↦ ?_⟩
  let w_r : ℕ → Lp X₁ r (volume.restrict (Ioo a b)) := fun k ↦
    ((Lp.memLp (w_p k)).mono_exponent hrp.le).toLp (w_p k)
  let u_lim_r : Lp X₁ r (volume.restrict (Ioo a b)) :=
    ((Lp.memLp u_lim).mono_exponent hrp.le).toLp u_lim
  rcases (Fact.out : 1 ≤ r).eq_or_lt with rfl | hr1
  · have h_eq_lim : w1_lim = u_lim_r :=
      Lp.ext (hu_lim_ae.symm.trans (MemLp.coeFn_toLp _).symm)
    change Tendsto w_r atTop (𝓝 u_lim_r)
    rw [← h_eq_lim]
    exact hφ_L1'
  · obtain ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩ := exists_inv_eq_of_mem_Ioo one_ne_zero ⟨hr1, hrp⟩
    have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let w_1 : ℕ → Lp X₁ 1 (volume.restrict (Ioo a b)) := fun k ↦
      ((Lp.memLp (w_p k)).mono_exponent hp1.le).toLp (w_p k)
    have hinterp (k : ℕ) : ‖w_r k - u_lim_r‖ ≤
        ‖w_1 k - w1_lim‖ ^ (1 - θ) * (B + ‖u_lim‖) ^ θ := by
      have h1 : ‖w_r k - u_lim_r‖ ≤ ‖w_1 k - w1_lim‖ ^ (1 - θ) * ‖w_p k - u_lim‖ ^ θ := by
        refine Lp.norm_le_norm_rpow_mul_norm_rpow_of_ae_eq ⟨hθ0.le, hθ1.le⟩ hθ_eq ?_ ?_
        · filter_upwards [Lp.coeFn_sub (w_r k) u_lim_r, Lp.coeFn_sub (w_1 k) w1_lim,
            MemLp.coeFn_toLp ((Lp.memLp (w_p k)).mono_exponent hrp.le),
            MemLp.coeFn_toLp ((Lp.memLp u_lim).mono_exponent hrp.le),
            MemLp.coeFn_toLp ((Lp.memLp (w_p k)).mono_exponent hp1.le), hu_lim_ae]
            with t hsr hs1 hwrk hulr hw1k hul
          rw [hsr, hs1, Pi.sub_apply, Pi.sub_apply, hwrk, hulr, hw1k, hul]
        · filter_upwards [Lp.coeFn_sub (w_r k) u_lim_r, Lp.coeFn_sub (w_p k) u_lim,
            MemLp.coeFn_toLp ((Lp.memLp (w_p k)).mono_exponent hrp.le),
            MemLp.coeFn_toLp ((Lp.memLp u_lim).mono_exponent hrp.le)]
            with t hsr hsp hwrk hulr
          rw [hsr, hsp, Pi.sub_apply, Pi.sub_apply, hwrk, hulr]
      have hsub_le : ‖w_p k - u_lim‖ ≤ B + ‖u_lim‖ := by
        linarith [norm_sub_le (w_p k) u_lim, hwp_bdd k]
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hsub_le hθ0.le)
        (Real.rpow_nonneg (norm_nonneg _) _))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hinterp ?_
    have h0 : Tendsto (fun k ↦ ‖w_1 k - w1_lim‖ ^ (1 - θ) * (B + ‖u_lim‖) ^ θ) atTop
        (𝓝 ((0 : ℝ) ^ (1 - θ) * (B + ‖u_lim‖) ^ θ)) :=
      (((Real.continuous_rpow_const h1θ_pos.le).tendsto 0).comp
        (tendsto_iff_norm_sub_tendsto_zero.mp hφ_L1')).mul_const _
    simpa [Real.zero_rpow h1θ_pos.ne'] using h0

end EndpointAubinLions

section UniformAubinLions

variable {X₀ X₁ X₂ : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]

/-- **Uniform `C([a, b]; X₁)` Aubin--Lions--Simon compactness (`p = ∞`, `q > 1`).**
For a real normed space `X₀` and real Banach spaces `X₁, X₂`, if `ι₁ : X₀ →L[ℝ] X₁` is compact,
`ι₂ : X₁ →L[ℝ] X₂` is injective, `1 < q ≤ ∞`, `u_n` is bounded in `L^∞(a, b; X₀)`, and
`t ↦ ι₂ (ι₁ (u_n t))` has weak time derivative `v_n` bounded in `L^q(a, b; X₂)`, then each `n`
admits a unique continuous curve `U_n ∈ C([a, b]; X₁)` agreeing almost everywhere on `(a, b)` with
`t ↦ ι₁ (u_n t)`, and `(U_n)` admits a subsequence converging uniformly in `C([a, b]; X₁)`. -/
theorem exists_unique_continuousMap_and_subseq_tendsto_of_hasWeakLineDerivOn_Linfty
    {q : ℝ≥0∞} (hq1 : 1 < q)
    {ι₁ : X₀ →L[ℝ] X₁} (hι₁ : IsCompactOperator ι₁)
    {ι₂ : X₁ →L[ℝ] X₂} (hι₂ : Function.Injective ι₂) {a b : ℝ} (hab : a < b)
    {u : ℕ → Lp X₀ ⊤ (volume.restrict (Ioo a b))}
    {v : ℕ → Lp X₂ q (volume.restrict (Ioo a b))}
    {M₀ M₁ : ℝ} (hu_bdd : ∀ n, ‖u n‖ ≤ M₀) (hv_bdd : ∀ n, ‖v n‖ ≤ M₁)
    (hderiv : ∀ n,
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι₂ (ι₁ (u n t))) (v n) 1) :
    (∀ n, ∃! U : C(Icc a b, X₁),
      (fun t ↦ ι₁ (u n t)) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ U (projIcc a b hab.le t)) ∧
    ∀ U : ℕ → C(Icc a b, X₁),
      (∀ n, (fun t ↦ ι₁ (u n t)) =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ U n (projIcc a b hab.le t)) →
      ∃ (φ : ℕ → ℕ) (U_lim : C(Icc a b, X₁)),
        StrictMono φ ∧ Tendsto (fun k ↦ U (φ k)) atTop (𝓝 U_lim) := by
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let B₀ : ℝ := max M₀ 0; let B₁ : ℝ := max M₁ 0
  have hB₀ : 0 ≤ B₀ := le_max_right M₀ 0
  let B₀' : ℝ := max B₀ 1
  have hB₀'_pos : 0 < B₀' := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
  have hu_ae_ball (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo a b), u n t ∈ closedBall (0 : X₀) B₀ := by
    filter_upwards [ae_le_eLpNormEssSup (f := u n) (μ := volume.restrict (Ioo a b))] with t ht
    have heLp : eLpNormEssSup (u n) (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal B₀ := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable (u n))]
      exact (ENNReal.le_ofReal_iff_toReal_le (Lp.eLpNorm_ne_top (u n)) hB₀).2
        ((hu_bdd n).trans (le_max_left M₀ 0))
    rw [mem_closedBall_zero_iff]
    exact (ENNReal.ofReal_le_ofReal_iff hB₀).1 (ofReal_norm (u n t) ▸ ht.trans heLp)
  set K : Set X₁ := closure (ι₁ '' closedBall (0 : X₀) B₀)
  have hι₁_lin : IsCompactOperator ι₁.toLinearMap := hι₁
  have hK_comp : IsCompact K := hι₁_lin.isCompact_closure_image_closedBall B₀
  have hv_int (n : ℕ) : IntegrableOn (v n : ℝ → X₂) (Ioo a b) volume :=
    (Lp.memLp (v n)).integrable hq1.le
  let α : ℝ := 1 - 1 / q.toReal
  have hα_pos : 0 < α := by
    rcases eq_or_ne q ⊤ with rfl | hq_top
    · simp [α]
    · have hq_gt : (1 : ℝ) < q.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).2 hq1
      exact sub_pos.2 ((div_lt_one (zero_lt_one.trans hq_gt)).2 hq_gt)
  have hEhr_K {η C : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C)
      (hEhr : ∀ x, ‖ι₁ x‖ ≤ η * ‖x‖ + C * ‖ι₂ (ι₁ x)‖) {y₁ y₂ : X₁}
      (hy₁ : y₁ ∈ K) (hy₂ : y₂ ∈ K) :
      ‖y₁ - y₂‖ ≤ η * (2 * B₀') + C * ‖ι₂ y₁ - ι₂ y₂‖ := by
    have hclosed : IsClosed {p : X₁ × X₁ | ‖p.1 - p.2‖ ≤ η * (2 * B₀') + C * ‖ι₂ p.1 - ι₂ p.2‖} :=
      isClosed_le (continuous_fst.sub continuous_snd).norm
        (continuous_const.add (continuous_const.mul
          ((ι₂.continuous.comp continuous_fst).sub (ι₂.continuous.comp continuous_snd)).norm))
    have hmem_prod : (y₁, y₂) ∈ closure ((ι₁ '' closedBall 0 B₀) ×ˢ (ι₁ '' closedBall 0 B₀)) := by
      rw [closure_prod_eq]; exact ⟨hy₁, hy₂⟩
    refine closure_minimal ?_ hclosed hmem_prod
    rintro ⟨_, _⟩ ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
    change ‖ι₁ x₁ - ι₁ x₂‖ ≤ η * (2 * B₀') + C * ‖ι₂ (ι₁ x₁) - ι₂ (ι₁ x₂)‖
    rw [← ι₁.map_sub, ← ι₂.map_sub, ← ι₁.map_sub]
    have hx_diff : ‖x₁ - x₂‖ ≤ 2 * B₀' := by
      linarith [norm_sub_le x₁ x₂, mem_closedBall_zero_iff.mp hx₁,
        mem_closedBall_zero_iff.mp hx₂, le_max_left B₀ 1]
    exact (hEhr (x₁ - x₂)).trans (add_le_add (mul_le_mul_of_nonneg_left hx_diff hη) le_rfl)
  have hexists_U (n : ℕ) : ∃ U : C(Icc a b, X₁),
      (∀ x : Icc a b, U x ∈ K) ∧
      (fun t ↦ ι₁ (u n t)) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ U (projIcc a b hab.le t) := by
    obtain ⟨z, hz_cont, hz_ae⟩ := (hderiv n).exists_continuousOn_ae_eq (hv_int n)
    set P : ℝ → Prop := fun t ↦ u n t ∈ closedBall (0 : X₀) B₀ ∧ ι₂ (ι₁ (u n t)) = z t
    set N := toMeasurable volume {t | ¬(t ∈ Ioo a b → P t)} with hN_def
    have hN : volume N = 0 := by
      rw [hN_def, measure_toMeasurable, ← ae_iff]
      exact (ae_restrict_iff' measurableSet_Ioo).1 ((hu_ae_ball n).and hz_ae)
    set S₀ := Ioo a b \ N
    have hS₀ (t : ℝ) (ht : t ∈ S₀) : P t := by
      by_contra hc; exact ht.2 (subset_toMeasurable _ _ fun h' ↦ hc (h' ht.1))
    have hdense : Icc a b ⊆ closure S₀ := by
      rw [← closure_Ioo hab.ne]
      refine closure_minimal (fun t htIoo ↦ Metric.mem_closure_iff.2 fun r hr ↦ ?_) isClosed_closure
      have hpos : 0 < volume ((ball t r ∩ Ioo a b) \ N) := by
        rw [measure_sdiff_null hN]
        exact (isOpen_ball.inter isOpen_Ioo).measure_pos volume ⟨t, mem_ball_self hr, htIoo⟩
      obtain ⟨s, ⟨⟨hs_ball, hs_Ioo⟩, hsN⟩⟩ := nonempty_of_measure_ne_zero hpos.ne'
      exact ⟨s, ⟨hs_Ioo, hsN⟩, dist_comm t s ▸ hs_ball⟩
    have hosc (x : ℝ) (hx : x ∈ Icc a b) (ε : ℝ) (hε : 0 < ε) :
        ∃ δ > 0, ∀ s ∈ S₀, ∀ r ∈ S₀, dist s x < δ → dist r x < δ →
          dist (ι₁ (u n s)) (ι₁ (u n r)) < ε := by
      let η : ℝ := ε / (6 * B₀'); have hη : 0 < η := div_pos hε (by positivity)
      obtain ⟨C, hC0, hEhr⟩ := hι₁_lin.exists_norm_le_mul_norm_add_mul_norm hι₂ hη
      let C' : ℝ := max C 1
      have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
      obtain ⟨δ, hδ, hz_osc⟩ := Metric.continuousWithinAt_iff.mp (hz_cont x hx) (ε / (6 * C'))
        (div_pos hε (by positivity))
      refine ⟨δ, hδ, fun s hs r hr hsd hrd ↦ ?_⟩
      rw [dist_eq_norm]
      have hehr := hEhr_K hη.le hC0 hEhr (subset_closure ⟨u n s, (hS₀ s hs).1, rfl⟩)
        (subset_closure ⟨u n r, (hS₀ r hr).1, rfl⟩)
      have hz_diff : ‖ι₂ (ι₁ (u n s)) - ι₂ (ι₁ (u n r))‖ < ε / (3 * C') := by
        rw [(hS₀ s hs).2, (hS₀ r hr).2, ← dist_eq_norm]
        have h1 := hz_osc (Ioo_subset_Icc_self hs.1) hsd
        have h2 := hz_osc (Ioo_subset_Icc_self hr.1) hrd
        have htri : dist (z s) (z r) ≤ dist (z s) (z x) + dist (z r) (z x) :=
          dist_triangle_right (z s) (z r) (z x)
        have hsum : ε / (6 * C') + ε / (6 * C') = ε / (3 * C') := by ring
        linarith
      have ht1 : η * (2 * B₀') = ε / 3 := by dsimp [η]; field_simp [hB₀'_pos.ne']; ring
      have ht2 : C * ‖ι₂ (ι₁ (u n s)) - ι₂ (ι₁ (u n r))‖ < ε / 3 := by
        have hle_C : C ≤ C' := le_max_left C 1
        rcases eq_or_lt_of_le hC0 with rfl | hC_pos
        · simp [div_pos hε (by positivity : (0 : ℝ) < 3)]
        · calc C * ‖ι₂ (ι₁ (u n s)) - ι₂ (ι₁ (u n r))‖
              < C * (ε / (3 * C')) := mul_lt_mul_of_pos_left hz_diff hC_pos
            _ ≤ C' * (ε / (3 * C')) :=
                mul_le_mul_of_nonneg_right hle_C (div_pos hε (by positivity)).le
            _ = ε / 3 := by field_simp [hC'_pos.ne']
      linarith
    have hlim (x : ℝ) (hx : x ∈ Icc a b) :
        ∃ y ∈ K, Tendsto (fun t ↦ ι₁ (u n t)) (𝓝[S₀] x) (𝓝 y) := by
      have : (𝓝[S₀] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hdense hx)
      obtain ⟨y, hy⟩ := cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε ↦
        let ⟨δ, hδ, h'⟩ := hosc x hx ε hε
        ⟨(fun t ↦ ι₁ (u n t)) '' (S₀ ∩ ball x δ),
          image_mem_map (inter_mem_nhdsWithin _ (ball_mem_nhds x hδ)),
          by rintro _ ⟨s, ⟨hs, hsd⟩, rfl⟩ _ ⟨r, ⟨hr, hrd⟩, rfl⟩; exact h' s hs r hr hsd hrd⟩⟩)
      exact ⟨y, hK_comp.isClosed.mem_of_tendsto hy (eventually_nhdsWithin_iff.2
        (Eventually.of_forall fun t ht ↦ subset_closure ⟨u n t, (hS₀ t ht).1, rfl⟩)), hy⟩
    let w := extendFrom S₀ (fun t ↦ ι₁ (u n t))
    have hw_cont : ContinuousOn w (Icc a b) :=
      continuousOn_extendFrom hdense fun x hx ↦ let ⟨y, _, hy⟩ := hlim x hx; ⟨y, hy⟩
    let UMap : C(Icc a b, X₁) := ⟨(Icc a b).domRestrict w, hw_cont.domRestrict⟩
    refine ⟨UMap, fun x ↦ ?_, ?_⟩
    · obtain ⟨y, hyK, hy⟩ := hlim x x.2
      have hwx : w x = y := extendFrom_eq (hdense x.2) hy
      change w x ∈ K
      rwa [hwx]
    · rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with t htN htI
      have ht : t ∈ S₀ := ⟨htI, htN⟩
      change ι₁ (u n t) = w (projIcc a b hab.le t)
      rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self htI)]
      refine (extendFrom_eq (subset_closure ht)
        (Metric.tendsto_nhdsWithin_nhds.2 fun ε hε ↦ ?_)).symm
      obtain ⟨δ, hδ, h'⟩ := hosc t (Ioo_subset_Icc_self htI) ε hε
      exact ⟨δ, hδ, fun s hs hsd ↦ h' s hs t ht hsd (by simpa using hδ)⟩
  have huniq_U {n : ℕ} {U₁ U₂ : C(Icc a b, X₁)}
      (h1 : (fun t ↦ ι₁ (u n t)) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ U₁ (projIcc a b hab.le t))
      (h2 : (fun t ↦ ι₁ (u n t)) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ U₂ (projIcc a b hab.le t)) :
      U₁ = U₂ := by
    have h := h1.symm.trans h2
    rw [restrict_Ioo_eq_restrict_Icc] at h
    have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne h
      (U₁.continuous.comp continuous_projIcc).continuousOn
      (U₂.continuous.comp continuous_projIcc).continuousOn
    ext x; simpa only [projIcc_of_mem hab.le x.property] using heq x.property
  refine ⟨fun n ↦ let ⟨U, _, hU⟩ := hexists_U n; ⟨U, hU, fun U' hU' ↦ huniq_U hU' hU⟩,
    fun U hU ↦ ?_⟩
  have hU_mem_K (n : ℕ) (x : Icc a b) : U n x ∈ K := by
    obtain ⟨U₀, hU₀K, hU₀ae⟩ := hexists_U n
    rw [huniq_U (hU n) hU₀ae]; exact hU₀K x
  have hι₂U_holder (n : ℕ) (x y : Icc a b) :
      ‖ι₂ (U n y) - ι₂ (U n x)‖ ≤ |(y : ℝ) - (x : ℝ)| ^ α * B₁ := by
    have hcont : ContinuousOn (fun t ↦ ι₂ (U n (projIcc a b hab.le t))) (Icc a b) :=
      (ι₂.continuous.comp ((U n).continuous.comp continuous_projIcc)).continuousOn
    have hftc := ((hderiv n).integral_eq_sub (hv_int n) hcont ((hU n).fun_comp ι₂) x.2 y.2).symm
    simp only [projIcc_of_mem hab.le x.2, projIcc_of_mem hab.le y.2] at hftc
    set J₀ := Ioo (min (x : ℝ) (y : ℝ)) (max (x : ℝ) (y : ℝ))
    have hJ₀_sub : J₀ ⊆ Ioo a b := fun r hr ↦
      ⟨lt_of_le_of_lt (le_min x.2.1 y.2.1) hr.1, lt_of_lt_of_le hr.2 (max_le x.2.2 y.2.2)⟩
    have hJ₀_fin : volume J₀ ≠ ⊤ := measure_Ioo_lt_top.ne
    have : Fact (volume J₀ < ⊤) := ⟨hJ₀_fin.lt_top⟩
    have hv_J₀ : MemLp (v n : ℝ → X₂) q (volume.restrict J₀) := by
      simpa [Measure.restrict_restrict_of_subset hJ₀_sub] using (Lp.memLp (v n)).restrict J₀
    have hvol_J₀ : volume.real J₀ = |(y : ℝ) - (x : ℝ)| := by
      rw [Real.volume_real_Ioo_of_le min_le_max, max_sub_min_eq_abs, abs_sub_comm]
    calc ‖ι₂ (U n y) - ι₂ (U n x)‖
        ≤ ∫ r in Ι (x : ℝ) (y : ℝ), ‖v n r‖ := hftc ▸ norm_integral_le_integral_norm_uIoc
      _ = ∫ r in J₀, ‖v n r‖ := integral_Ioc_eq_integral_Ioo
      _ ≤ ((volume.restrict J₀) univ ^ α).toReal *
            (eLpNorm (v n) q (volume.restrict J₀)).toReal :=
          hv_J₀.integral_norm_le_mul_eLpNorm hq1.le
      _ ≤ |(y : ℝ) - (x : ℝ)| ^ α * B₁ := by
          rw [← ENNReal.toReal_rpow, ← measureReal_def, measureReal_restrict_apply_univ, hvol_J₀]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) _)
          have hmono := ENNReal.toReal_mono (Lp.eLpNorm_ne_top (v n))
            (eLpNorm_mono_measure (v n) (Measure.restrict_mono hJ₀_sub le_rfl))
          rw [← Lp.norm_def] at hmono
          exact hmono.trans ((hv_bdd n).trans (le_max_left M₁ 0))
  let Ub : ℕ → BoundedContinuousFunction (Icc a b) X₁ :=
    fun n ↦ BoundedContinuousFunction.mkOfCompact (U n)
  have hUb_equi : Equicontinuous fun f : range Ub ↦ (f.1 : Icc a b → X₁) := by
    intro x; rw [Metric.equicontinuousAt_iff]; intro ε hε
    let η : ℝ := ε / (6 * B₀'); have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨C, hC0, hEhr⟩ := hι₁_lin.exists_norm_le_mul_norm_add_mul_norm hι₂ hη
    let C₁ : ℝ := max (C * max B₁ 1) 1
    have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    let δ : ℝ := (ε / (3 * C₁)) ^ (α⁻¹)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
    refine ⟨δ, hδ_pos, fun y hxy ⟨_, ⟨n, rfl⟩⟩ ↦ ?_⟩
    change dist (U n x) (U n y) < ε; rw [dist_eq_norm]
    have hehr := hEhr_K hη.le hC0 hEhr (hU_mem_K n x) (hU_mem_K n y)
    have hhold := hι₂U_holder n y x
    have hdist_xy : |(x : ℝ) - (y : ℝ)| < δ := by
      rw [abs_sub_comm]; rwa [Subtype.dist_eq, Real.dist_eq] at hxy
    have hrpow_le : |(x : ℝ) - (y : ℝ)| ^ α ≤ ε / (3 * C₁) :=
      (Real.rpow_le_rpow (abs_nonneg _) hdist_xy.le hα_pos.le).trans_eq (by
        dsimp [δ]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one])
    have ht1 : η * (2 * B₀') = ε / 3 := by dsimp [η]; field_simp [hB₀'_pos.ne']; ring
    have ht2 : C * ‖ι₂ (U n x) - ι₂ (U n y)‖ ≤ ε / 3 := by
      calc C * ‖ι₂ (U n x) - ι₂ (U n y)‖
          ≤ C * (|(x : ℝ) - (y : ℝ)| ^ α * max B₁ 1) :=
            mul_le_mul_of_nonneg_left
              (hhold.trans (mul_le_mul_of_nonneg_left (le_max_left B₁ 1)
                (Real.rpow_nonneg (abs_nonneg _) _))) hC0
        _ = (C * max B₁ 1) * |(x : ℝ) - (y : ℝ)| ^ α := by ring
        _ ≤ C₁ * (ε / (3 * C₁)) :=
            mul_le_mul (le_max_left _ 1) hrpow_le (Real.rpow_nonneg (abs_nonneg _) _) hC₁_pos.le
        _ = ε / 3 := by field_simp [hC₁_pos.ne']
    linarith
  have hcomp : IsCompact (closure (range Ub)) :=
    BoundedContinuousFunction.arzela_ascoli K hK_comp (range Ub)
      (by rintro _ x ⟨n, rfl⟩; exact hU_mem_K n x) hUb_equi
  obtain ⟨Ub_lim, -, φ, hφ_mono, hφ_tend⟩ :=
    hcomp.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  refine ⟨φ, Ub_lim.toContinuousMap, hφ_mono, ?_⟩
  rw [ContinuousMap.tendsto_iff_tendstoUniformly]
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hφ_tend

end UniformAubinLions

/-! ### Part 3: Strauss--Lions--Magenes Weak-in-Time Continuity on Reflexive Spaces -/

section StraussWeakContinuity

/-- **Strauss--Lions--Magenes weak-in-time continuity lemma.**
Let `X, Y` be real normed spaces with `X` reflexive
(`Function.Surjective (inclusionInDoubleDual ℝ X)`), and let `ι : X →L[ℝ] Y` be an injective
continuous linear map. If `a < b`, `u ∈ L^∞(a, b; X)`, and `w : ℝ → Y` is continuous on `[a, b]`
and agrees with `t ↦ ι (u t)` almost everywhere on `(a, b)`, then there exists a unique weakly
continuous curve `U : Icc a b → X` (`Continuous (toWeakSpace ℝ X ∘ U)`) such that
`(ι ∘ U) x = w x` for every `x ∈ [a, b]` and `U` agrees with `u` almost everywhere on `(a, b)`.
Moreover `‖U x‖ ≤ ‖u‖_{L^∞}` for all `x ∈ [a, b]`. -/
theorem existsUnique_weakly_continuous_ae_eq_of_surjective_inclusionInDoubleDual
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {ι : X →L[ℝ] Y} (hι : Function.Injective ι) {a b : ℝ} (hab : a < b)
    (u : Lp X ⊤ (volume.restrict (Ioo a b))) {w : ℝ → Y}
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    ∃! U : Icc a b → X,
      Continuous (fun x : Icc a b ↦ toWeakSpace ℝ X (U x)) ∧
      (∀ x : Icc a b, ι (U x) = w x) ∧
      (u : ℝ → X) =ᵐ[volume.restrict (Ioo a b)] (fun t ↦ U (projIcc a b hab.le t)) ∧
      ∀ x : Icc a b, ‖U x‖ ≤ ‖u‖ := by
  let M : ℝ := ‖u‖
  have hM : 0 ≤ M := norm_nonneg u
  have hrange_j : Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ X) = Set.univ := by
    ext ψ; simp only [mem_univ, iff_true]
    obtain ⟨x, hx⟩ := hrefl (WeakDual.toStrongDual ψ)
    refine ⟨toWeakSpace ℝ X x, DFunLike.ext _ _ fun f ↦ ?_⟩
    have h1 : (NormedSpace.inclusionInDoubleDualWeak ℝ X (toWeakSpace ℝ X x)) f =
        NormedSpace.inclusionInDoubleDual ℝ X x f := rfl
    rw [h1, hx]; rfl
  set B_ball : Set X := closedBall (0 : X) M
  set K_w : Set (WeakSpace ℝ X) := toWeakSpace ℝ X '' B_ball
  have hKw_comp : IsCompact (closure K_w) := by
    refine NormedSpace.isCompact_closure_of_isBounded ℝ X K_w ?_
      (by rw [hrange_j]; exact subset_univ _)
    have hpre : toWeakSpace ℝ X ⁻¹' K_w = B_ball :=
      preimage_image_eq B_ball (toWeakSpace ℝ X).injective
    rw [hpre]; exact isBounded_closedBall
  have hKw_closed : IsClosed K_w := by
    have hKw_eq : K_w = ⋂ f : StrongDual ℝ X,
        {z : WeakSpace ℝ X | |f ((toWeakSpace ℝ X).symm z)| ≤ M * ‖f‖} := by
      ext z
      simp only [K_w, B_ball, mem_image, mem_closedBall_zero_iff, mem_iInter, mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩ f
        simp only [LinearEquiv.symm_apply_apply, ← Real.norm_eq_abs]
        exact (f.le_opNorm x).trans
          (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg f))
      · intro hz
        refine ⟨(toWeakSpace ℝ X).symm z, ?_, (toWeakSpace ℝ X).apply_symm_apply z⟩
        exact NormedSpace.norm_le_dual_bound ℝ _ hM fun f ↦ by
          simpa only [Real.norm_eq_abs] using hz f
    rw [hKw_eq]
    refine isClosed_iInter fun f ↦ isClosed_le ?_ continuous_const
    exact continuous_abs.comp (WeakBilin.eval_continuous (topDualPairing ℝ X).flip f)
  have hKw_isCompact : IsCompact K_w := hKw_closed.closure_eq ▸ hKw_comp
  let ι_weak : WeakSpace ℝ X → WeakSpace ℝ Y :=
    fun z ↦ toWeakSpace ℝ Y (ι ((toWeakSpace ℝ X).symm z))
  have hι_weak_cont : Continuous ι_weak :=
    WeakBilin.continuous_of_continuous_eval _ fun ψ ↦
      WeakBilin.eval_continuous (topDualPairing ℝ X).flip (ψ.comp ι)
  have hu_ball : ∀ᵐ t ∂volume.restrict (Ioo a b), u t ∈ B_ball := by
    filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume.restrict (Ioo a b))] with t ht
    have heLp : eLpNormEssSup u (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal M := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
      dsimp only [M]; rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]
    rw [mem_closedBall_zero_iff]
    exact (ENNReal.ofReal_le_ofReal_iff hM).1 (ofReal_norm (u t) ▸ ht.trans heLp)
  set P : ℝ → Prop := fun t ↦ u t ∈ B_ball ∧ ι (u t) = w t
  set N := toMeasurable volume {t | ¬(t ∈ Ioo a b → P t)} with hN_def
  have hN : volume N = 0 := by
    rw [hN_def, measure_toMeasurable, ← ae_iff]
    exact (ae_restrict_iff' measurableSet_Ioo).1 (hu_ball.and hae)
  set S₀ := Ioo a b \ N
  have hS₀ (t : ℝ) (ht : t ∈ S₀) : P t := by
    by_contra hc; exact ht.2 (subset_toMeasurable _ _ fun h' ↦ hc (h' ht.1))
  have hdense : Icc a b ⊆ closure S₀ := by
    rw [← closure_Ioo hab.ne]
    refine closure_minimal (fun t htIoo ↦ Metric.mem_closure_iff.2 fun r hr ↦ ?_) isClosed_closure
    have hpos : 0 < volume ((ball t r ∩ Ioo a b) \ N) := by
      rw [measure_sdiff_null hN]
      exact (isOpen_ball.inter isOpen_Ioo).measure_pos volume ⟨t, mem_ball_self hr, htIoo⟩
    obtain ⟨s, ⟨⟨hs_ball, hs_Ioo⟩, hsN⟩⟩ := nonempty_of_measure_ne_zero hpos.ne'
    exact ⟨s, ⟨hs_Ioo, hsN⟩, dist_comm t s ▸ hs_ball⟩
  have hlim_weak (x : ℝ) (hx : x ∈ Icc a b) :
      ∃ z ∈ K_w, ι ((toWeakSpace ℝ X).symm z) = w x ∧
        Tendsto (fun t ↦ toWeakSpace ℝ X (u t)) (𝓝[S₀] x) (𝓝 z) := by
    have : (𝓝[S₀] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hdense hx)
    set l : Filter (WeakSpace ℝ X) := map (fun t ↦ toWeakSpace ℝ X (u t)) (𝓝[S₀] x)
    have : l.NeBot := map_neBot
    have hl_mem : K_w ∈ l := mem_map.2 (eventually_nhdsWithin_iff.2
      (Eventually.of_forall fun t ht ↦ ⟨u t, (hS₀ t ht).1, rfl⟩))
    obtain ⟨z₀, hz₀K, hz₀_cl⟩ := hKw_isCompact.exists_clusterPt (le_principal_iff.2 hl_mem)
    have h_ι_eq (z : WeakSpace ℝ X) (hz_cl : ClusterPt z l) :
        ι ((toWeakSpace ℝ X).symm z) = w x := by
      have hmap_cl : ClusterPt (ι_weak z) (map ι_weak l) :=
        hz_cl.map hι_weak_cont.continuousAt tendsto_map
      have hw_at : Tendsto w (𝓝[S₀] x) (𝓝 (w x)) :=
        (hw x hx).mono_left (nhdsWithin_mono x (sdiff_subset.trans Ioo_subset_Icc_self))
      have htoWeakY_cont : Continuous (toWeakSpace ℝ Y) :=
        WeakBilin.continuous_of_continuous_eval _ fun ψ ↦ ψ.continuous
      have hmap_eq : map ι_weak l = map (fun t ↦ toWeakSpace ℝ Y (w t)) (𝓝[S₀] x) := by
        rw [Filter.map_map]
        refine Filter.map_congr (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun t ht ↦ ?_))
        simp [Function.comp_apply, ι_weak, (hS₀ t ht).2]
      have hmap_tend : Tendsto id (map ι_weak l) (𝓝 (toWeakSpace ℝ Y (w x))) := by
        rw [hmap_eq]; exact htoWeakY_cont.continuousAt.tendsto.comp hw_at
      have : (𝓝 (ι_weak z) ⊓ map ι_weak l).NeBot := hmap_cl
      have heq_weak : ι_weak z = toWeakSpace ℝ Y (w x) :=
        tendsto_nhds_unique (f := id) inf_le_left (hmap_tend.mono_left inf_le_right)
      exact (toWeakSpace ℝ Y).injective heq_weak
    have hz₀_ι : ι ((toWeakSpace ℝ X).symm z₀) = w x := h_ι_eq z₀ hz₀_cl
    have hl_tend : l ≤ 𝓝 z₀ :=
      hKw_isCompact.le_nhds_of_unique_clusterPt hl_mem fun z _ hz_cl ↦
        (toWeakSpace ℝ X).symm.injective (hι ((h_ι_eq z hz_cl).trans hz₀_ι.symm))
    exact ⟨z₀, hz₀K, hz₀_ι, hl_tend⟩
  let W_ext : ℝ → WeakSpace ℝ X := extendFrom S₀ (fun t ↦ toWeakSpace ℝ X (u t))
  have hW_cont : ContinuousOn W_ext (Icc a b) :=
    continuousOn_extendFrom hdense fun x hx ↦ let ⟨z, _, _, hz⟩ := hlim_weak x hx; ⟨z, hz⟩
  let U : Icc a b → X := fun x ↦ (toWeakSpace ℝ X).symm (W_ext x)
  have hU_weak_cont : Continuous (fun x : Icc a b ↦ toWeakSpace ℝ X (U x)) := by
    have heq : (fun x : Icc a b ↦ toWeakSpace ℝ X (U x)) = (Icc a b).domRestrict W_ext := by
      ext1 x; simp [U]
    rw [heq]; exact hW_cont.domRestrict
  have hU_props (x : Icc a b) : ι (U x) = w x ∧ ‖U x‖ ≤ M := by
    obtain ⟨z, hzK, hz_ι, hz_tend⟩ := hlim_weak x x.2
    have hWx : W_ext x = z := extendFrom_eq (hdense x.2) hz_tend
    rcases hzK with ⟨x₀, hx₀, rfl⟩
    refine ⟨by simpa only [U, hWx] using hz_ι, ?_⟩
    simpa only [U, hWx, LinearEquiv.symm_apply_apply] using mem_closedBall_zero_iff.mp hx₀
  have hU_ae : (u : ℝ → X) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ U (projIcc a b hab.le t) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with t htN htI
    have ht : t ∈ S₀ := ⟨htI, htN⟩
    obtain ⟨z, _, hz_ι, hz_tend⟩ := hlim_weak t (Ioo_subset_Icc_self htI)
    have hWt : W_ext t = z := extendFrom_eq (subset_closure ht) hz_tend
    have hpro : U (projIcc a b hab.le t) = (toWeakSpace ℝ X).symm z := by
      simp only [U, projIcc_of_mem hab.le (Ioo_subset_Icc_self htI), hWt]
    rw [hpro]
    exact hι ((hS₀ t ht).2.trans hz_ι.symm)
  refine ⟨U, ⟨hU_weak_cont, fun x ↦ (hU_props x).1, hU_ae, fun x ↦ (hU_props x).2⟩, ?_⟩
  rintro U' ⟨_, hU'_ι, _, _⟩
  ext1 x; exact hι ((hU'_ι x).trans (hU_props x).1.symm)

end StraussWeakContinuity

/-! ### Part 4: Smooth Sharpness Witness at `q = 1, p = ∞` -/

section EndpointSharpnessWitness

/-- **Endpoint failure of `L^∞` compactness at `q = 1` for smooth functions.**
There exists a sequence `f : ℕ → ℝ → ℝ` of `C^∞` functions on `ℝ` such that on `(0, 1)` every
`f n` has `L^∞(0, 1)` norm at most `1` and `L^1(0, 1)` derivative norm at most `1`, yet the
`L^∞(0, 1)` classes of `(f n)` are pairwise at distance at least `1` and admit no convergent
subsequence in `L^∞(0, 1)`. -/
theorem exists_smooth_Linfty_L1_deriv_no_convergent_subseq_Linfty :
    ∃ (f : ℕ → ℝ → ℝ) (hf_mem : ∀ n, MemLp (f n) ⊤ (volume.restrict (Ioo 0 1))),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧
      (∀ n, ‖(hf_mem n).toLp (f n)‖ ≤ 1) ∧
      (∀ n, IntegrableOn (deriv (f n)) (Ioo 0 1) volume ∧
        ∫ t in Ioo (0 : ℝ) 1, ‖deriv (f n) t‖ ≤ 1) ∧
      (∀ m n, m ≠ n → 1 ≤ ‖(hf_mem m).toLp (f m) - (hf_mem n).toLp (f n)‖) ∧
      ¬∃ (φ : ℕ → ℕ) (g : Lp ℝ ⊤ (volume.restrict (Ioo 0 1))),
        StrictMono φ ∧ Tendsto (fun k ↦ (hf_mem (φ k)).toLp (f (φ k))) atTop (𝓝 g) := by
  let f : ℕ → ℝ → ℝ := fun n t ↦ Real.smoothTransition ((2 : ℝ) ^ (n + 2) * t - 2)
  have hf_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f n) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hf_bounds (n : ℕ) (t : ℝ) : 0 ≤ f n t ∧ f n t ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hf_mem (n : ℕ) : MemLp (f n) ⊤ (volume.restrict (Ioo 0 1)) :=
    MemLp.of_bound (hf_smooth n).continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_bounds n t).1]; exact (hf_bounds n t).2)
  have hf_norm (n : ℕ) : ‖(hf_mem n).toLp (f n)‖ ≤ 1 := by
    rw [Lp.norm_toLp]
    have heLp : eLpNorm (f n) ⊤ (volume.restrict (Ioo 0 1)) ≤ 1 := by
      rw [eLpNorm_exponent_top (hf_mem n).aestronglyMeasurable]
      refine essSup_le_of_ae_le 1 (Eventually.of_forall fun t ↦ ?_)
      change ‖f n t‖ₑ ≤ 1
      rw [Real.eNorm_eq_ofReal (hf_bounds n t).1]
      exact ENNReal.ofReal_le_one.2 (hf_bounds n t).2
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using heLp)
  have hf_deriv_nonneg (n : ℕ) (t : ℝ) : 0 ≤ deriv (f n) t := by
    have hmono : Monotone (f n) := fun x y hxy ↦
      Real.smoothTransition.monotone (by
        have : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by positivity
        nlinarith)
    exact hmono.deriv_nonneg
  have hf_deriv_L1 (n : ℕ) :
      IntegrableOn (deriv (f n)) (Ioo 0 1) volume ∧
        ∫ t in Ioo (0 : ℝ) 1, ‖deriv (f n) t‖ ≤ 1 := by
    have hc1 : ContDiff ℝ 1 (f n) := (hf_smooth n).of_le (by simp)
    have hderiv_cont : Continuous (deriv (f n)) := hc1.continuous_deriv le_rfl
    have hint : IntegrableOn (deriv (f n)) (Ioo 0 1) volume :=
      hderiv_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    refine ⟨hint, ?_⟩
    have hnorm_eq : ∀ t, ‖deriv (f n) t‖ = deriv (f n) t := fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_deriv_nonneg n t)]
    simp_rw [hnorm_eq]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_deriv_eq_sub
        (fun x _ ↦ hc1.differentiable one_ne_zero x)
        (hderiv_cont.intervalIntegrable 0 1)]
    linarith [(hf_bounds n 1).2, (hf_bounds n 0).1]
  have hf_sep_lt {m n : ℕ} (hmn : m < n) :
      1 ≤ ‖(hf_mem m).toLp (f m) - (hf_mem n).toLp (f n)‖ := by
    set α : ℝ := 3 / (2 : ℝ) ^ (n + 2)
    set β : ℝ := 1 / (2 : ℝ) ^ (m + 1)
    have hα_pos : 0 < α := by positivity
    have hβ_le : β ≤ 1 := by
      dsimp [β]
      exact div_le_one_of_le₀ (by
        calc (1 : ℝ) ≤ (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ one_le_two (by omega)) (by positivity)
    have hαβ : α < β := by
      dsimp [α, β]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 1 - m) := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (n + 1 - m) := pow_le_pow_right₀ one_le_two (by omega)
      have hmul_pow : (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (n + 1 - m) = (2 : ℝ) ^ (n + 2) := by
        rw [← pow_add]; congr 1; omega
      nlinarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1))]
    have hJ_sub : Ioo α β ⊆ Ioo 0 1 := fun t ht ↦ ⟨hα_pos.trans ht.1, ht.2.trans_le hβ_le⟩
    have hfn_one : ∀ t ∈ Ioo α β, f n t = 1 := fun t ht ↦ by
      apply Real.smoothTransition.one_of_one_le
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 2) := by positivity
      have htα : 3 / (2 : ℝ) ^ (n + 2) < t := ht.1
      have := (div_lt_iff₀ hpos).mp htα
      linarith
    have hfm_zero : ∀ t ∈ Ioo α β, f m t = 0 := fun t ht ↦ by
      apply Real.smoothTransition.zero_of_nonpos
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      have htβ : t < 1 / (2 : ℝ) ^ (m + 1) := ht.2
      have h1 := (lt_div_iff₀ hpos).mp htβ
      have hp2 : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by ring
      nlinarith
    set diffLp := (hf_mem m).toLp (f m) - (hf_mem n).toLp (f n)
    have heLp_ge : 1 ≤ eLpNorm diffLp ⊤ (volume.restrict (Ioo 0 1)) := by
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable diffLp)]
      by_contra hlt
      push Not at hlt
      have hae_lt : ∀ᵐ t ∂volume.restrict (Ioo 0 1), ‖diffLp t‖ₑ < 1 := by
        filter_upwards [ae_le_eLpNormEssSup (f := diffLp) (μ := volume.restrict (Ioo 0 1))]
          with t ht
        exact ht.trans_lt hlt
      have hae_eq : (diffLp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] fun t ↦ f m t - f n t := by
        filter_upwards [Lp.coeFn_sub ((hf_mem m).toLp (f m)) ((hf_mem n).toLp (f n)),
          (hf_mem m).coeFn_toLp, (hf_mem n).coeFn_toLp] with t hsub hm hn
        rw [hsub, Pi.sub_apply, hm, hn]
      have hae_J : ∀ᵐ t ∂volume.restrict (Ioo α β), False := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hJ_sub hae_lt,
          ae_restrict_of_ae_restrict_of_subset hJ_sub hae_eq,
          ae_restrict_mem measurableSet_Ioo] with t hlt_t heq_t htJ
        rw [heq_t, hfm_zero t htJ, hfn_one t htJ] at hlt_t
        norm_num at hlt_t
      have hvol_pos : volume (Ioo α β) ≠ 0 := by
        rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hαβ)).ne'
      have hnull : volume {a | ¬(a ∈ Ioo α β → False)} = 0 := by
        rw [← ae_iff]; exact (ae_restrict_iff' measurableSet_Ioo).1 hae_J
      have hsub_null : Ioo α β ⊆ {a | ¬(a ∈ Ioo α β → False)} := fun t ht h ↦ h ht
      exact hvol_pos (measure_mono_null hsub_null hnull)
    rw [Lp.norm_def]
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono (Lp.eLpNorm_ne_top diffLp) heLp_ge
  have hf_sep (m n : ℕ) (hmn : m ≠ n) :
      1 ≤ ‖(hf_mem m).toLp (f m) - (hf_mem n).toLp (f n)‖ := by
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hf_sep_lt hlt
    · rw [norm_sub_rev]; exact hf_sep_lt hgt
  refine ⟨f, hf_mem, hf_smooth, hf_norm, hf_deriv_L1, hf_sep, ?_⟩
  rintro ⟨φ, g, hφ_mono, hφ_tend⟩
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hφ_tend.cauchySeq (1 / 2) (by norm_num)
  have hlt := hK K le_rfl (K + 1) (Nat.le_succ K)
  rw [dist_eq_norm] at hlt
  linarith [hf_sep (φ K) (φ (K + 1)) (hφ_mono (Nat.lt_succ_self K)).ne]

end EndpointSharpnessWitness

end MeasureTheory

end
