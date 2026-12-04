module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Process.Kolmogorov

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Topology.Instances.Real.DyadicGrid

/-!
# Dyadic Supremum $L^1$ Bound for Continuous Kolmogorov Processes

Establishes `P`-integrability and an explicit quantitative expectation bound for the pathwise
supremum `ω ↦ sSup ((fun t ↦ |Y t ω|) '' Set.univ)` of any everywhere-continuous stochastic
process `Y : Set.Icc a b → Ω → ℝ` satisfying `IsAEKolmogorovProcess Y P p q M` (`1 ≤ p`, `1 < q`,
`[IsProbabilityMeasure P]`) with `Y ⟨a, le_rfl, hab⟩ ∈ L¹(P)`.

## Main declarations

* `ProbabilityTheory.integrable_sSup_abs_of_isAEKolmogorovProcess`,
  `ProbabilityTheory.integral_sSup_abs_le_of_isAEKolmogorovProcess`: dyadic supremum `L¹`
  integrability and explicit expectation bound for continuous Kolmogorov processes on `[a, b]`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Dyadic supremum $L^1$ bound for continuous Kolmogorov processes -/

section DyadicSupremumL1

private lemma integrable_and_integral_le_of_lintegral_rpow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_meas : AEStronglyMeasurable f P)
    (hf_nn : ∀ ω, 0 ≤ f ω) {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hbound : ∫⁻ ω, ‖f ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal C) :
    Integrable f P ∧ ∫ ω, f ω ∂P ≤ C ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have heLp_eq : eLpNorm f (ENNReal.ofReal p) P = (∫⁻ ω, ‖f ω‖ₑ ^ p ∂P) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top hf_meas,
      ENNReal.toReal_ofReal hp_pos.le]
  have heLp_le : eLpNorm f (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C ^ (1 / p)) := by
    rw [heLp_eq, ← ENNReal.ofReal_rpow_of_nonneg hC (by positivity)]
    exact ENNReal.rpow_le_rpow hbound (by positivity)
  have hmem_p : MemLp f (ENNReal.ofReal p) P :=
    heLp_le.trans_lt ENNReal.ofReal_lt_top
  have h1_le_p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hmem_1 : MemLp f 1 P := hmem_p.mono_exponent h1_le_p
  have hint : Integrable f P := memLp_one_iff_integrable.mp hmem_1
  have hle_1 : eLpNorm f 1 P ≤ eLpNorm f (ENNReal.ofReal p) P :=
    eLpNorm_le_eLpNorm_of_exponent_le h1_le_p
  have hl1_eq : eLpNorm f 1 P = ENNReal.ofReal (∫ ω, f ω ∂P) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf_meas, ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall hf_nn)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn ω)]
  rw [hl1_eq] at hle_1
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hle_1.trans heLp_le)⟩

private lemma sup'_aestronglyMeasurable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) P) :
    AEStronglyMeasurable (fun ω ↦ s.sup' hs fun i ↦ f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have ha_meas := hf a (Finset.mem_insert_self a t)
      have ht_meas := ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun ω ↦ (insert a t).sup' hs fun i ↦ f i ω) =
          fun ω ↦ max (f a ω) (t.sup' ht fun i ↦ f i ω) := by
        ext ω; exact Finset.sup'_insert ht (fun i ↦ f i ω)
      rw [heq]
      exact ha_meas.sup ht_meas

private lemma integrable_and_integral_sSup_abs_le_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {a b p q : ℝ} {M : ℝ≥0} (hab : a ≤ b)
    {Y : Icc a b → Ω → ℝ} (hY : IsAEKolmogorovProcess Y P p q M) (hp : 1 ≤ p) (hq : 1 < q)
    (hY_cont : ∀ ω, Continuous (Y · ω)) (ha : Integrable (Y ⟨a, le_rfl, hab⟩) P) :
    Integrable (fun ω ↦ sSup ((fun t ↦ |Y t ω|) '' Set.univ)) P ∧
      ∫ ω, sSup ((fun t ↦ |Y t ω|) '' Set.univ) ∂P ≤
        (∫ ω, |Y ⟨a, le_rfl, hab⟩ ω| ∂P) +
          (M : ℝ) ^ (1 / p) * (b - a) ^ (q / p) / (1 - (2 : ℝ) ^ (-((q - 1) / p))) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t : Icc a b ↦ |Y t ω|) '' Set.univ)
  rcases hab.eq_or_lt with rfl | hlt
  · have hS_eq (ω : Ω) : S ω = |Y ⟨a, le_rfl, hab⟩ ω| := by
      have himg : (fun t : Icc a a ↦ |Y t ω|) '' Set.univ = {|Y ⟨a, le_rfl, hab⟩ ω|} := by
        ext y
        simp only [mem_image, mem_univ, true_and, mem_singleton_iff]
        constructor
        · rintro ⟨t, rfl⟩
          congr 2
          exact Subtype.ext (t.2.1.antisymm t.2.2).symm
        · intro hy
          exact ⟨⟨a, le_rfl, hab⟩, hy.symm⟩
      dsimp only [S]
      rw [himg, csSup_singleton]
    have hS_fun : S = fun ω ↦ |Y ⟨a, le_rfl, hab⟩ ω| := funext hS_eq
    change Integrable S P ∧ ∫ ω, S ω ∂P ≤ (∫ ω, |Y ⟨a, le_rfl, hab⟩ ω| ∂P) +
      (M : ℝ) ^ (1 / p) * (a - a) ^ (q / p) / (1 - (2 : ℝ) ^ (-((q - 1) / p)))
    rw [hS_fun, sub_self, Real.zero_rpow (div_pos hq_pos hp_pos).ne', mul_zero, zero_div, add_zero]
    exact ⟨ha.abs, le_rfl⟩
  let d : (n : ℕ) → Fin (2 ^ n + 1) → Icc a b := TauCeti.dyadicPoint hab
  let M_max : ℕ → Ω → ℝ := fun n ω ↦
    Finset.univ.sup' Finset.univ_nonempty fun k : Fin (2 ^ n + 1) ↦ |Y (d n k) ω|
  have hM_nn (n : ℕ) (ω : Ω) : 0 ≤ M_max n ω :=
    (abs_nonneg _).trans (Finset.le_sup' (fun k : Fin (2 ^ n + 1) ↦ |Y (d n k) ω|)
      (Finset.mem_univ (0 : Fin (2 ^ n + 1))))
  have hM_mono (ω : Ω) : Monotone (fun n ↦ M_max n ω) :=
    monotone_nat_of_le_succ fun n ↦ Finset.sup'_le _ _ fun k _ ↦ by
      obtain ⟨j, hj⟩ := TauCeti.exists_dyadicPoint_eq_of_le hab k (Nat.le_succ n)
      change |Y (d n k) ω| ≤ M_max (n + 1) ω
      rw [show d n k = d (n + 1) j from hj]
      exact Finset.le_sup' (fun j : Fin (2 ^ (n + 1) + 1) ↦ |Y (d (n + 1) j) ω|)
        (Finset.mem_univ j)
  have hS_bdd (ω : Ω) : BddAbove ((fun t : Icc a b ↦ |Y t ω|) '' Set.univ) :=
    (isCompact_univ.image (hY_cont ω).abs).bddAbove
  have hS_ne (ω : Ω) : ((fun t : Icc a b ↦ |Y t ω|) '' Set.univ).Nonempty :=
    ⟨|Y ⟨a, le_rfl, hab⟩ ω|, ⟨a, le_rfl, hab⟩, mem_univ _, rfl⟩
  have hM_le_S (n : ℕ) (ω : Ω) : M_max n ω ≤ S ω :=
    Finset.sup'_le _ _ fun k _ ↦ le_csSup (hS_bdd ω) ⟨d n k, mem_univ _, rfl⟩
  have hM_tendsto (ω : Ω) : Tendsto (fun n ↦ M_max n ω) atTop (𝓝 (S ω)) := by
    refine tendsto_atTop_isLUB (hM_mono ω) ⟨fun _ ⟨n, hn⟩ ↦ hn ▸ hM_le_S n ω, fun u hu ↦ ?_⟩
    refine csSup_le (hS_ne ω) ?_
    rintro _ ⟨t, _, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp ((hY_cont ω).abs.continuousAt (x := t))
      ε hε
    obtain ⟨x, hx_ball, hx_mem⟩ := (TauCeti.dense_iUnion_range_dyadicPoint hab).inter_open_nonempty
      (Metric.ball t δ) Metric.isOpen_ball ⟨t, Metric.mem_ball_self hδ_pos⟩
    obtain ⟨n, hx_rng⟩ := mem_iUnion.mp hx_mem
    obtain ⟨k_pt, rfl⟩ := hx_rng
    have hdist : dist (|Y (d n k_pt) ω|) (|Y t ω|) < ε := hδ hx_ball
    have hle_M : |Y (d n k_pt) ω| ≤ M_max n ω :=
      Finset.le_sup' (fun k : Fin (2 ^ n + 1) ↦ |Y (d n k) ω|) (Finset.mem_univ k_pt)
    have hM_le_u : M_max n ω ≤ u := hu ⟨n, rfl⟩
    linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hdist)).1]
  have hM_meas (n : ℕ) : AEStronglyMeasurable (M_max n) P :=
    sup'_aestronglyMeasurable Finset.univ_nonempty fun k _ ↦
      continuous_abs.comp_aestronglyMeasurable (hY.aemeasurable (d n k)).aestronglyMeasurable
  have hS_meas : AEStronglyMeasurable S P :=
    aestronglyMeasurable_of_tendsto_ae atTop hM_meas (.of_forall hM_tendsto)
  have hS_nn (ω : Ω) : 0 ≤ S ω := (hM_nn 0 ω).trans (hM_le_S 0 ω)
  let r : ℝ := (2 : ℝ) ^ (-((q - 1) / p))
  have hr_pos : 0 < r := by positivity
  have hr_lt_one : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (div_pos (sub_pos.mpr hq) hp_pos))
  have hstep_ind : ∀ n : ℕ, Integrable (M_max n) P ∧
      ∫ ω, M_max n ω ∂P ≤ (∫ ω, |Y ⟨a, le_rfl, hab⟩ ω| ∂P) +
        (M : ℝ) ^ (1 / p) * (b - a) ^ (q / p) * ∑ k ∈ Finset.range (n + 1), r ^ k := by
    intro n
    induction n with
    | zero =>
      let Z₀ : Ω → ℝ := fun ω ↦ |Y (d 0 1) ω - Y (d 0 0) ω|
      have hZ₀_meas : AEStronglyMeasurable Z₀ P :=
        continuous_abs.comp_aestronglyMeasurable
          ((hY.aemeasurable (d 0 1)).aestronglyMeasurable.sub
            (hY.aemeasurable (d 0 0)).aestronglyMeasurable)
      have hed_0 : edist (d 0 1) (d 0 0) = ENNReal.ofReal (b - a) := by
        rw [edist_dist, Subtype.dist_eq, TauCeti.coe_dyadicPoint, TauCeti.coe_dyadicPoint,
          Real.dist_eq]
        simp only [Fin.val_one, Nat.cast_one, pow_zero, div_one, one_mul, Fin.val_zero,
          Nat.cast_zero, zero_mul, add_zero, add_sub_cancel_left]
        rw [abs_of_pos (sub_pos.mpr hlt)]
      have hZ₀_lint : ∫⁻ ω, ‖Z₀ ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal ((M : ℝ) * (b - a) ^ q) := by
        calc ∫⁻ ω, ‖Z₀ ω‖ₑ ^ p ∂P
          _ = ∫⁻ ω, edist (Y (d 0 1) ω) (Y (d 0 0) ω) ^ p ∂P := lintegral_congr fun ω ↦ by
            rw [edist_dist, Real.dist_eq, Real.eNorm_eq_ofReal_abs, abs_abs]
          _ ≤ (M : ℝ≥0∞) * edist (d 0 1) (d 0 0) ^ q := hY.kolmogorovCondition _ _
          _ = ENNReal.ofReal ((M : ℝ) * (b - a) ^ q) := by
            rw [hed_0, ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hab) hq_pos.le,
              ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul M.coe_nonneg]
      obtain ⟨hZ₀_int, hZ₀_le⟩ := integrable_and_integral_le_of_lintegral_rpow_le hZ₀_meas
        (fun _ ↦ abs_nonneg _) hp
        (mul_nonneg M.coe_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) q)) hZ₀_lint
      have hd00 : d 0 0 = ⟨a, le_rfl, hab⟩ := Subtype.ext (by simp [d, TauCeti.coe_dyadicPoint])
      have hM₀_le (ω : Ω) : M_max 0 ω ≤ |Y ⟨a, le_rfl, hab⟩ ω| + Z₀ ω := by
        refine Finset.sup'_le _ _ fun k _ ↦ ?_
        fin_cases k
        · rw [← hd00]; exact le_add_of_nonneg_right (abs_nonneg _)
        · rw [← hd00]
          calc |Y (d 0 1) ω| = |(Y (d 0 1) ω - Y (d 0 0) ω) + Y (d 0 0) ω| := by ring_nf
            _ ≤ |Y (d 0 1) ω - Y (d 0 0) ω| + |Y (d 0 0) ω| := abs_add_le _ _
            _ = |Y (d 0 0) ω| + Z₀ ω := by dsimp only [Z₀]; ring
      have hM₀_int : Integrable (M_max 0) P :=
        (ha.abs.add hZ₀_int).mono' (hM_meas 0) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hM_nn 0 ω)]; exact hM₀_le ω)
      have hM₀_int_le : ∫ ω, M_max 0 ω ∂P ≤
          (∫ ω, |Y ⟨a, le_rfl, hab⟩ ω| ∂P) + (M : ℝ) ^ (1 / p) * (b - a) ^ (q / p) := by
        calc ∫ ω, M_max 0 ω ∂P
          _ ≤ ∫ ω, (|Y ⟨a, le_rfl, hab⟩ ω| + Z₀ ω) ∂P :=
            integral_mono hM₀_int (ha.abs.add hZ₀_int) hM₀_le
          _ = (∫ ω, |Y ⟨a, le_rfl, hab⟩ ω| ∂P) + ∫ ω, Z₀ ω ∂P := integral_add ha.abs hZ₀_int
          _ ≤ (∫ ω, |Y ⟨a, le_rfl, hab⟩ ω| ∂P) + ((M : ℝ) * (b - a) ^ q) ^ (1 / p) :=
            add_le_add le_rfl hZ₀_le
          _ = (∫ ω, |Y ⟨a, le_rfl, hab⟩ ω| ∂P) + (M : ℝ) ^ (1 / p) * (b - a) ^ (q / p) := by
            rw [Real.mul_rpow M.coe_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) q),
              ← Real.rpow_mul (sub_nonneg.mpr hab), mul_one_div]
      rw [one_div] at hM₀_int_le
      simpa using ⟨hM₀_int, hM₀_int_le⟩
    | succ m ih =>
      obtain ⟨hMm_int, hMm_le⟩ := ih
      have hj_lt1 (j : Fin (2 ^ m)) : 2 * j.1 + 1 < 2 ^ (m + 1) + 1 := by
        have := j.2; rw [pow_succ]; omega
      have hj_lt0 (j : Fin (2 ^ m)) : 2 * j.1 < 2 ^ (m + 1) + 1 := by
        have := j.2; rw [pow_succ]; omega
      let pt1 (j : Fin (2 ^ m)) : Icc a b := d (m + 1) ⟨2 * j.1 + 1, hj_lt1 j⟩
      let pt0 (j : Fin (2 ^ m)) : Icc a b := d (m + 1) ⟨2 * j.1, hj_lt0 j⟩
      let D_m : Ω → ℝ := fun ω ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin (2 ^ m) ↦ |Y (pt1 j) ω - Y (pt0 j) ω|
      have hDm_nn (ω : Ω) : 0 ≤ D_m ω :=
        (abs_nonneg _).trans (Finset.le_sup' (fun j : Fin (2 ^ m) ↦ |Y (pt1 j) ω - Y (pt0 j) ω|)
          (Finset.mem_univ (0 : Fin (2 ^ m))))
      have hDm_meas : AEStronglyMeasurable D_m P :=
        sup'_aestronglyMeasurable Finset.univ_nonempty fun j _ ↦
          continuous_abs.comp_aestronglyMeasurable
            ((hY.aemeasurable (pt1 j)).aestronglyMeasurable.sub
              (hY.aemeasurable (pt0 j)).aestronglyMeasurable)
      have hpt0_eq (j : Fin (2 ^ m)) : pt0 j = d m ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
        apply Subtype.ext
        simp only [pt0, d, TauCeti.coe_dyadicPoint, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
        field_simp
      have hM_succ_le (ω : Ω) : M_max (m + 1) ω ≤ M_max m ω + D_m ω := by
        refine Finset.sup'_le _ _ fun k _ ↦ ?_
        have hk2 : k.1 < 2 * 2 ^ m + 1 := (pow_succ' 2 m) ▸ k.2
        rcases Nat.even_or_odd' k.1 with ⟨j, hj | hj⟩
        · have hj_le : j ≤ 2 ^ m := by omega
          have hpt_eq : d (m + 1) k = d m ⟨j, Nat.lt_succ_of_le hj_le⟩ := by
            apply Subtype.ext
            simp only [d, TauCeti.coe_dyadicPoint, hj, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
            field_simp
          rw [hpt_eq]
          exact (Finset.le_sup' (fun l : Fin (2 ^ m + 1) ↦ |Y (d m l) ω|)
            (Finset.mem_univ ⟨j, Nat.lt_succ_of_le hj_le⟩)).trans
            (le_add_of_nonneg_right (hDm_nn ω))
        · have hj_lt : j < 2 ^ m := by omega
          let jf : Fin (2 ^ m) := ⟨j, hj_lt⟩
          have hpt_eq : d (m + 1) k = pt1 jf := by
            apply Subtype.ext
            simp only [pt1, jf, d, TauCeti.coe_dyadicPoint]
            rw [hj]
          rw [hpt_eq]
          calc |Y (pt1 jf) ω|
            _ = |(Y (pt1 jf) ω - Y (pt0 jf) ω) + Y (pt0 jf) ω| := by ring_nf
            _ ≤ |Y (pt1 jf) ω - Y (pt0 jf) ω| + |Y (pt0 jf) ω| := abs_add_le _ _
            _ = |Y (pt0 jf) ω| + |Y (pt1 jf) ω - Y (pt0 jf) ω| := add_comm _ _
            _ ≤ M_max m ω + D_m ω := by
              refine add_le_add ?_ (Finset.le_sup'
                (fun l : Fin (2 ^ m) ↦ |Y (pt1 l) ω - Y (pt0 l) ω|) (Finset.mem_univ jf))
              rw [hpt0_eq jf]
              exact Finset.le_sup' (fun l : Fin (2 ^ m + 1) ↦ |Y (d m l) ω|)
                (Finset.mem_univ ⟨j, Nat.lt_succ_of_lt hj_lt⟩)
      let C_m : ℝ := (M : ℝ) * (b - a) ^ q * (2 : ℝ) ^ (-q) * ((2 : ℝ) ^ (-(q - 1))) ^ m
      have hCm_nn : 0 ≤ C_m := by
        dsimp only [C_m]
        have hba : 0 ≤ b - a := sub_nonneg.mpr hab
        positivity
      have hed_step (j : Fin (2 ^ m)) :
          edist (pt1 j) (pt0 j) = ENNReal.ofReal ((b - a) / (2 : ℝ) ^ (m + 1)) := by
        rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
        simp only [pt1, pt0, d, TauCeti.coe_dyadicPoint, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one]
        have hdiff : a + (2 * (j : ℝ) + 1) * ((b - a) / 2 ^ (m + 1)) -
            (a + 2 * (j : ℝ) * ((b - a) / 2 ^ (m + 1))) = (b - a) / (2 : ℝ) ^ (m + 1) := by ring
        rw [hdiff, abs_of_pos (div_pos (sub_pos.mpr hlt) (by positivity))]
      have hDm_lint : ∫⁻ ω, ‖D_m ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal C_m := by
        have hptwise (ω : Ω) : ‖D_m ω‖ₑ ^ p ≤
            ∑ j : Fin (2 ^ m), edist (Y (pt1 j) ω) (Y (pt0 j) ω) ^ p := by
          obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun j : Fin (2 ^ m) ↦ |Y (pt1 j) ω - Y (pt0 j) ω|)
          change D_m ω = |Y (pt1 j₀) ω - Y (pt0 j₀) ω| at hj₀
          rw [hj₀, Real.eNorm_eq_ofReal_abs, abs_abs, ← Real.dist_eq, ← edist_dist]
          calc edist (Y (pt1 j₀) ω) (Y (pt0 j₀) ω) ^ p
            _ = edist (Y (pt1 j₀) ω) (Y (pt0 j₀) ω) ^ p := rfl
            _ ≤ ∑ j : Fin (2 ^ m), edist (Y (pt1 j) ω) (Y (pt0 j) ω) ^ p :=
              Finset.single_le_sum (f := fun j ↦ edist (Y (pt1 j) ω) (Y (pt0 j) ω) ^ p)
                (fun _ _ ↦ zero_le) (Finset.mem_univ j₀)
        calc ∫⁻ ω, ‖D_m ω‖ₑ ^ p ∂P
          _ ≤ ∫⁻ ω, ∑ j : Fin (2 ^ m), edist (Y (pt1 j) ω) (Y (pt0 j) ω) ^ p ∂P :=
            lintegral_mono hptwise
          _ = ∑ j : Fin (2 ^ m), ∫⁻ ω, edist (Y (pt1 j) ω) (Y (pt0 j) ω) ^ p ∂P :=
            lintegral_finsetSum' _ fun _ _ ↦ hY.aemeasurable_edist.pow_const p
          _ ≤ ∑ j : Fin (2 ^ m), (M : ℝ≥0∞) * edist (pt1 j) (pt0 j) ^ q :=
            Finset.sum_le_sum fun j _ ↦ hY.kolmogorovCondition _ _
          _ = (2 ^ m : ℕ) * ((M : ℝ≥0∞) * ENNReal.ofReal ((b - a) / (2 : ℝ) ^ (m + 1)) ^ q) := by
            simp only [hed_step, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = ENNReal.ofReal C_m := by
            rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg (sub_nonneg.mpr hab) (by positivity))
                hq_pos.le,
              ← ENNReal.ofReal_coe_nnreal,
              show ((2 ^ m : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ m) by
                rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Nat.cast_pow,
                  Nat.cast_ofNat],
              ← ENNReal.ofReal_mul M.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [Real.div_rpow (sub_nonneg.mpr hab) (by positivity),
              ← Real.rpow_natCast (2 : ℝ) (m + 1), ← Real.rpow_mul zero_le_two,
              ← Real.rpow_natCast (2 : ℝ) m, div_eq_mul_inv,
              ← Real.rpow_neg zero_le_two,
              mul_left_comm ((2 : ℝ) ^ (m : ℝ)) (M : ℝ),
              mul_left_comm ((2 : ℝ) ^ (m : ℝ)) ((b - a) ^ q),
              ← Real.rpow_add two_pos]
            dsimp only [C_m]
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(q - 1))) m, ← Real.rpow_mul zero_le_two]
            have hexp : (m : ℝ) + -(((m + 1 : ℕ) : ℝ) * q) = -q + -(q - 1) * (m : ℝ) := by
              push_cast; ring
            rw [hexp, Real.rpow_add two_pos]
            ring
      obtain ⟨hDm_int, hDm_le⟩ := integrable_and_integral_le_of_lintegral_rpow_le hDm_meas hDm_nn
        hp hCm_nn hDm_lint
      have hDm_r_le : C_m ^ (1 / p) ≤ (M : ℝ) ^ (1 / p) * (b - a) ^ (q / p) * r ^ (m + 1) := by
        have hr_eq : C_m ^ (1 / p) =
            (M : ℝ) ^ (1 / p) * (b - a) ^ (q / p) * (2 : ℝ) ^ (-q / p) * r ^ m := by
          dsimp only [C_m, r]
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow M.coe_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) q),
            ← Real.rpow_mul (sub_nonneg.mpr hab), mul_one_div,
            ← Real.rpow_mul zero_le_two, show (-q * (1 / p)) = -q / p by ring]
          congr 1
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(q - 1))) m, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-((q - 1) / p))) m, ← Real.rpow_mul zero_le_two]
          congr 1
          ring
        rw [hr_eq, pow_succ', mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr_pos.le m)
        dsimp only [r]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        rw [neg_div, neg_le_neg_iff, div_le_div_iff_of_pos_right hp_pos]
        linarith
      have hM_succ_int : Integrable (M_max (m + 1)) P :=
        (hMm_int.add hDm_int).mono' (hM_meas (m + 1)) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hM_nn (m + 1) ω)]; exact hM_succ_le ω)
      have hM_succ_int_le : ∫ ω, M_max (m + 1) ω ∂P ≤
          (∫ ω, |Y ⟨a, le_rfl, hab⟩ ω| ∂P) +
            (M : ℝ) ^ (1 / p) * (b - a) ^ (q / p) * ∑ k ∈ Finset.range (m + 2), r ^ k := by
        calc ∫ ω, M_max (m + 1) ω ∂P
          _ ≤ ∫ ω, (M_max m ω + D_m ω) ∂P :=
            integral_mono hM_succ_int (hMm_int.add hDm_int) hM_succ_le
          _ = (∫ ω, M_max m ω ∂P) + ∫ ω, D_m ω ∂P := integral_add hMm_int hDm_int
          _ ≤ ((∫ ω, |Y ⟨a, le_rfl, hab⟩ ω| ∂P) +
                (M : ℝ) ^ (1 / p) * (b - a) ^ (q / p) * ∑ k ∈ Finset.range (m + 1), r ^ k) +
              (M : ℝ) ^ (1 / p) * (b - a) ^ (q / p) * r ^ (m + 1) :=
            add_le_add hMm_le (hDm_le.trans hDm_r_le)
          _ = (∫ ω, |Y ⟨a, le_rfl, hab⟩ ω| ∂P) +
              (M : ℝ) ^ (1 / p) * (b - a) ^ (q / p) * ∑ k ∈ Finset.range (m + 2), r ^ k := by
            conv_rhs => rw [show m + 2 = (m + 1) + 1 from rfl, Finset.sum_range_succ]
            ring
      exact ⟨hM_succ_int, hM_succ_int_le⟩
  let B : ℝ := (∫ ω, |Y ⟨a, le_rfl, hab⟩ ω| ∂P) +
    (M : ℝ) ^ (1 / p) * (b - a) ^ (q / p) / (1 - r)
  have hB_nn : 0 ≤ B := add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
  have hM_B (n : ℕ) : ∫ ω, M_max n ω ∂P ≤ B := by
    have hgeom : ∑ k ∈ Finset.range (n + 1), r ^ k ≤ (1 - r)⁻¹ :=
      sum_le_hasSum (Finset.range (n + 1)) (fun _ _ ↦ pow_nonneg hr_pos.le _)
        (hasSum_geometric_of_lt_one hr_pos.le hr_lt_one)
    calc ∫ ω, M_max n ω ∂P
      _ ≤ (∫ ω, |Y ⟨a, le_rfl, hab⟩ ω| ∂P) +
            (M : ℝ) ^ (1 / p) * (b - a) ^ (q / p) * ∑ k ∈ Finset.range (n + 1), r ^ k :=
        (hstep_ind n).2
      _ ≤ (∫ ω, |Y ⟨a, le_rfl, hab⟩ ω| ∂P) +
            (M : ℝ) ^ (1 / p) * (b - a) ^ (q / p) * (1 - r)⁻¹ := by
        gcongr
      _ = B := by simp [B, div_eq_mul_inv]
  have hl_tend : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (M_max n ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (S ω) ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (hM_meas n).aemeasurable.ennreal_ofReal)
      (.of_forall fun ω i j hij ↦ ENNReal.ofReal_le_ofReal (hM_mono ω hij))
      (.of_forall fun ω ↦ (ENNReal.continuous_ofReal.tendsto (S ω)).comp (hM_tendsto ω))
  have hl_le (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (M_max n ω) ∂P ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hstep_ind n).1 (.of_forall (hM_nn n))]
    exact ENNReal.ofReal_le_ofReal (hM_B n)
  have hS_lint : ∫⁻ ω, ‖S ω‖ₑ ∂P ≤ ENNReal.ofReal B := by
    have h_eq : ∫⁻ ω, ‖S ω‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (S ω) ∂P := lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hS_nn ω)]
    rw [h_eq]
    exact le_of_tendsto hl_tend (.of_forall hl_le)
  have hS_int : Integrable S P := ⟨hS_meas, hS_lint.trans_lt ENNReal.ofReal_lt_top⟩
  have hS_int_le : ∫ ω, S ω ∂P ≤ B := by
    rw [← ENNReal.ofReal_le_ofReal_iff hB_nn,
      ofReal_integral_eq_lintegral_ofReal hS_int (.of_forall hS_nn)]
    exact hS_lint.trans_eq' (lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hS_nn ω)])
  exact ⟨hS_int, hS_int_le⟩

/-- **Dyadic supremum $L^1$ integrability**: every everywhere continuous `IsAEKolmogorovProcess`
`Y : Set.Icc a b → Ω → ℝ` (`1 ≤ p`, `1 < q`, `[IsProbabilityMeasure P]`) with `Y ⟨a, ...⟩ ∈ L¹(P)`
has `P`-integrable pathwise supremum `ω ↦ sSup ((fun t ↦ |Y t ω|) '' Set.univ)`. -/
theorem integrable_sSup_abs_of_isAEKolmogorovProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {a b p q : ℝ} {M : ℝ≥0} (hab : a ≤ b)
    {Y : Icc a b → Ω → ℝ} (hY : IsAEKolmogorovProcess Y P p q M) (hp : 1 ≤ p) (hq : 1 < q)
    (hY_cont : ∀ ω, Continuous (Y · ω)) (ha : Integrable (Y ⟨a, le_rfl, hab⟩) P) :
    Integrable (fun ω ↦ sSup ((fun t ↦ |Y t ω|) '' Set.univ)) P :=
  (integrable_and_integral_sSup_abs_le_aux hab hY hp hq hY_cont ha).1

/-- **Dyadic supremum $L^1$ bound**: for every everywhere continuous `IsAEKolmogorovProcess`
`Y : Set.Icc a b → Ω → ℝ` (`1 ≤ p`, `1 < q`, `[IsProbabilityMeasure P]`) with `Y ⟨a, ...⟩ ∈ L¹(P)`,
`∫ ω, sSup ((fun t ↦ |Y t ω|) '' Set.univ) ∂P` is at most
`(∫ ω, |Y ⟨a, le_rfl, hab⟩ ω| ∂P) +`
`M ^ (1 / p) * (b - a) ^ (q / p) / (1 - 2 ^ (-((q - 1) / p)))`. -/
theorem integral_sSup_abs_le_of_isAEKolmogorovProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {a b p q : ℝ} {M : ℝ≥0} (hab : a ≤ b)
    {Y : Icc a b → Ω → ℝ} (hY : IsAEKolmogorovProcess Y P p q M) (hp : 1 ≤ p) (hq : 1 < q)
    (hY_cont : ∀ ω, Continuous (Y · ω)) (ha : Integrable (Y ⟨a, le_rfl, hab⟩) P) :
    ∫ ω, sSup ((fun t ↦ |Y t ω|) '' Set.univ) ∂P ≤
      (∫ ω, |Y ⟨a, le_rfl, hab⟩ ω| ∂P) +
        (M : ℝ) ^ (1 / p) * (b - a) ^ (q / p) / (1 - (2 : ℝ) ^ (-((q - 1) / p))) :=
  (integrable_and_integral_sSup_abs_le_aux hab hY hp hq hY_cont ha).2

end DyadicSupremumL1

end ProbabilityTheory
