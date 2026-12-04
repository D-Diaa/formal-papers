module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import PaperLib.Probability.Martingale.Trajectorial.DiscreteDoob
import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.Topology.Instances.Real.DyadicGrid

/-!
# Continuous-Time Doob `L^p` Maximal Inequality (`1 < p`)

This module extends the discrete-time Doob `L^p` maximal inequality (`DiscreteDoob.lean`) to
continuous-time sample-path continuous martingales on raw filtrations (without right-continuity or
null-completion hypotheses).

## Main declarations

* `MeasureTheory.Martingale.memLp_sSup_abs_Icc_ofReal`: for `1 < p`, a finite measure `P`, and a
  sample-path continuous `P`-martingale `M` with `M T ∈ L^p(P)`, the running maximum
  `ω ↦ sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)` lies in `L^p(P)`.
* `MeasureTheory.Martingale.eLpNorm_sSup_abs_Icc_le_ofReal`: `L^p` seminorm bound
  `eLpNorm M*_T (ENNReal.ofReal p) P ≤ ENNReal.ofReal (p / (p - 1)) * eLpNorm (M T) _ P`.
* `MeasureTheory.Martingale.integral_rpow_sSup_abs_Icc_le`: `p`-th moment bound
  `∫ ω, (M*_T ω) ^ p ∂P ≤ (p / (p - 1)) ^ p * ∫ ω, |M T ω| ^ p ∂P`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti
open scoped NNReal ENNReal Topology

section ContinuousDoobLp

private noncomputable def dyadicTimeLp (T : ℝ≥0) (k j : ℕ) : ℝ≥0 :=
  ((min j (2 ^ k) : ℕ) : ℝ≥0) * T / (2 : ℝ≥0) ^ k

private lemma dyadicTimeLp_mono (T : ℝ≥0) (k : ℕ) : Monotone (dyadicTimeLp T k) :=
  fun _ _ hij ↦ by dsimp [dyadicTimeLp]; gcongr

private lemma dyadicTimeLp_le (T : ℝ≥0) (k j : ℕ) : dyadicTimeLp T k j ≤ T := by
  dsimp [dyadicTimeLp]; rw [div_le_iff₀ (by positivity)]
  simpa [mul_comm] using mul_le_mul_right
    (by exact_mod_cast min_le_right j (2 ^ k) : ((min j (2 ^ k) : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ k) T

private lemma dyadicTimeLp_last (T : ℝ≥0) (k : ℕ) : dyadicTimeLp T k (2 ^ k) = T := by
  dsimp [dyadicTimeLp]
  rw [min_self, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]

private lemma dyadicTimeLp_step (T : ℝ≥0) (k j : ℕ) :
    dyadicTimeLp T k j = dyadicTimeLp T (k + 1) (2 * j) := by
  dsimp [dyadicTimeLp]
  rw [pow_succ', Nat.mul_min_mul_left, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
  field_simp

private lemma sSup_image_Icc_eq_iSup_dyadic {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    sSup (f '' Set.Icc 0 T) =
      ⨆ k : ℕ, partialSups (fun j ↦ f (dyadicTimeLp T k j)) (2 ^ k) := by
  have hbdd : BddAbove (f '' Icc 0 T) := (isCompact_Icc.image hf).bddAbove
  have hle (k j : ℕ) : f (dyadicTimeLp T k j) ≤ sSup (f '' Icc 0 T) :=
    le_csSup hbdd ⟨dyadicTimeLp T k j, ⟨zero_le, dyadicTimeLp_le T k j⟩, rfl⟩
  have hbdd_k : BddAbove
      (range fun k : ℕ ↦ partialSups (fun j ↦ f (dyadicTimeLp T k j)) (2 ^ k)) := by
    refine ⟨sSup (f '' Icc 0 T), ?_⟩; rintro _ ⟨k, rfl⟩; dsimp only; rw [partialSups_apply]
    exact sup'_le _ _ fun j _ ↦ hle k j
  apply le_antisymm
  · refine csSup_le ⟨f 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let t_real : Set.Icc (0 : ℝ) T := ⟨(t : ℝ), ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩⟩
    have hcont : Continuous (fun x : Set.Icc (0 : ℝ) T ↦ f ⟨x.1, x.2.1⟩) :=
      hf.comp (Continuous.subtype_mk continuous_subtype_val _)
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
    obtain ⟨x, hdist, hx_mem⟩ :=
      Metric.dense_iff.mp (dense_iUnion_range_dyadicPoint T.coe_nonneg) t_real δ hδ
    obtain ⟨k, j, rfl⟩ := Set.mem_iUnion.mp hx_mem
    have hx_eq : (⟨(dyadicPoint T.coe_nonneg k j).1, (dyadicPoint T.coe_nonneg k j).2.1⟩ : ℝ≥0) =
        dyadicTimeLp T k j := by
      ext; dsimp [dyadicTimeLp]; rw [min_eq_left (Nat.le_of_lt_succ j.isLt)]; push_cast
      simp [coe_dyadicPoint, mul_div_assoc]
    have hlt : |f (dyadicTimeLp T k j) - f t| < ε := by
      simpa only [Real.dist_eq, hx_eq, show (⟨t_real.1, t_real.2.1⟩ : ℝ≥0) = t by ext; rfl]
        using hclose (Metric.mem_ball.mp hdist)
    have hfj : f (dyadicTimeLp T k j) ≤
        ⨆ m : ℕ, partialSups (fun i ↦ f (dyadicTimeLp T m i)) (2 ^ m) := by
      refine le_trans ?_ (le_ciSup hbdd_k k)
      rw [partialSups_apply]
      exact Finset.le_sup' (f := fun i ↦ f (dyadicTimeLp T k i))
        (Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.isLt))
    linarith [(abs_lt.mp hlt).1]
  · refine ciSup_le fun k ↦ ?_
    rw [partialSups_apply]; exact sup'_le _ _ fun j _ ↦ hle k j

private lemma partialSups_meas_of_meas {Ω : Type*} [MeasurableSpace Ω]
    {g : ℕ → Ω → ℝ} (hg_meas : ∀ j, StronglyMeasurable (g j)) (m : ℕ) :
    StronglyMeasurable (partialSups g m) := by
  rw [partialSups_apply]
  exact sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg) fun j _ ↦ hg_meas j

private lemma memLp_mk_of_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf_meas : AEStronglyMeasurable f μ)
    (hf_lt : ∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ < ⊤) :
    MemLp f (ENNReal.ofReal p) μ := by
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  · exact hf_lt
  · exact hf_meas

private lemma memLp_mk_of_eLpNorm_lt_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {q : ℝ≥0∞} (_hf_meas : AEStronglyMeasurable f μ)
    (hf_lt : eLpNorm f q μ < ⊤) :
    MemLp f q μ :=
  hf_lt

private lemma eLpNorm_ofReal_rpow_integral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∫ ω, f ω ^ p ∂μ = (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable
  have hint : Integrable (fun ω ↦ f ω ^ p) μ := by
    have hint_norm := hf.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
    refine hint_norm.congr (hf_nn.mono fun ω hω ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg hω]
  have h2 : ∫⁻ ω, ‖f ω‖ₑ ^ (ENNReal.ofReal p).toReal ∂μ = ENNReal.ofReal (∫ ω, f ω ^ p ∂μ) := by
    rw [ENNReal.toReal_ofReal hp.le,
      ofReal_integral_eq_lintegral_ofReal hint (hf_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)]
    refine lintegral_congr_ae (hf_nn.mono fun ω hω ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal hω, ENNReal.ofReal_rpow_of_nonneg hω hp.le]
  rw [h1, h2, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (hf_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)),
    ENNReal.toReal_ofReal hp.le, ← Real.rpow_mul (integral_nonneg_of_ae
      (hf_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)),
    one_div_mul_cancel hp.ne', Real.rpow_one]

namespace MeasureTheory.Martingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

private lemma memLp_and_integral_rpow_sSup_abs_Icc_le
    (hM : Martingale M ℱ P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (T : ℝ≥0) {p : ℝ} (hp : 1 < p) (hMT : MemLp (M T) (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ∧
      ∫ ω, (sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
        (p / (p - 1)) ^ p * ∫ ω, |M T ω| ^ p ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  let mGrid (k : ℕ) : ℕ := 2 ^ k
  let g (k j : ℕ) (ω : Ω) : ℝ := ‖M (dyadicTimeLp T k j) ω‖
  let S (k : ℕ) : Ω → ℝ := partialSups (g k) (mGrid k)
  let 𝒢 (k : ℕ) : Filtration ℕ mΩ :=
    ⟨fun j ↦ ℱ (dyadicTimeLp T k j),
      fun _ _ hij ↦ ℱ.mono (dyadicTimeLp_mono T k hij), fun _ ↦ ℱ.le _⟩
  have hMk (k : ℕ) : Martingale (fun j ↦ M (dyadicTimeLp T k j)) (𝒢 k) P :=
    ⟨fun _ ↦ hM.stronglyAdapted _, fun _ _ hij ↦ hM.condExp_ae_eq (dyadicTimeLp_mono T k hij)⟩
  have hSk_eval (k : ℕ) (ω : Ω) : S k ω = partialSups (fun j ↦ g k j ω) (mGrid k) :=
    Pi.partialSups_apply (g k) (mGrid k) ω
  have hSk_nn (k : ℕ) (ω : Ω) : 0 ≤ S k ω := by
    rw [hSk_eval]; exact (norm_nonneg _).trans (le_partialSups (fun j ↦ g k j ω) (mGrid k))
  have hSk_meas (k : ℕ) : StronglyMeasurable (S k) :=
    partialSups_meas_of_meas
      (fun j ↦ ((hM.stronglyAdapted (dyadicTimeLp T k j)).mono (ℱ.le _)).norm) (mGrid k)
  have hSk_bound (k : ℕ) : ∫ ω, S k ω ^ p ∂P ≤ (p / (p - 1)) ^ p * ∫ ω, |M T ω| ^ p ∂P := by
    have hsub := (hMk k).submartingale_norm
    have h0_nn : 0 ≤ᵐ[P] fun ω ↦ ‖M (dyadicTimeLp T k 0) ω‖ := .of_forall fun _ ↦ norm_nonneg _
    have hT_nn : 0 ≤ᵐ[P] fun ω ↦ ‖M (dyadicTimeLp T k (mGrid k)) ω‖ :=
      .of_forall fun _ ↦ norm_nonneg _
    have hT_mem : MemLp (fun ω ↦ ‖M (dyadicTimeLp T k (mGrid k)) ω‖) (ENNReal.ofReal p) P := by
      simpa only [mGrid, dyadicTimeLp_last] using hMT.norm
    have hdoob := hsub.integral_rpow_partialSups_le_strong h0_nn (mGrid k) hT_nn hp hT_mem
    have h0_nonneg : 0 ≤ p / (p - 1) * ∫ ω, ‖M (dyadicTimeLp T k 0) ω‖ ^ p ∂P :=
      mul_nonneg (div_nonneg hp0.le hp1.le)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    have hT_eq : ∫ ω, ‖M (dyadicTimeLp T k (mGrid k)) ω‖ ^ p ∂P = ∫ ω, |M T ω| ^ p ∂P := by
      simp only [mGrid, dyadicTimeLp_last, Real.norm_eq_abs]
    have hS_eq : (∫ ω, (partialSups fun t ω ↦ ‖M (dyadicTimeLp T k t) ω‖) (mGrid k) ω ^ p ∂P) =
        ∫ ω, S k ω ^ p ∂P := rfl
    rw [hS_eq, hT_eq] at hdoob
    linarith
  have hSk_mono (ω : Ω) : Monotone (fun k ↦ S k ω) := monotone_nat_of_le_succ fun k ↦ by
    rw [hSk_eval k ω, hSk_eval (k + 1) ω, partialSups_apply, partialSups_apply]
    refine sup'_le _ _ fun j hj ↦ ?_
    dsimp only [g]; rw [dyadicTimeLp_step T k j]
    exact le_sup' (f := fun i ↦ ‖M (dyadicTimeLp T (k + 1) i) ω‖)
      (by simp only [Finset.mem_Iic, mGrid, pow_succ'] at hj ⊢; exact Nat.mul_le_mul_left 2 hj)
  let S_lim (ω : Ω) : ℝ := sSup ((fun t ↦ |M t ω|) '' Icc 0 T)
  have hae_tendsto : ∀ᵐ ω ∂P, Tendsto (fun k ↦ S k ω) atTop (𝓝 (S_lim ω)) := by
    filter_upwards [hc] with ω hω
    have heq (k : ℕ) : S k ω = partialSups (fun j ↦ |M (dyadicTimeLp T k j) ω|) (2 ^ k) := by
      rw [hSk_eval k ω]; simp only [g, mGrid, Real.norm_eq_abs]
    have hbdd_k : BddAbove (range fun k ↦ S k ω) := by
      refine ⟨S_lim ω, ?_⟩; rintro _ ⟨k, rfl⟩; dsimp only; rw [heq k, partialSups_apply]
      exact sup'_le _ _ fun j _ ↦ le_csSup (isCompact_Icc.image hω.abs).bddAbove
        ⟨dyadicTimeLp T k j, ⟨zero_le, dyadicTimeLp_le T k j⟩, rfl⟩
    rw [show S_lim ω = ⨆ k : ℕ, S k ω by
      simp_rw [heq]; exact sSup_image_Icc_eq_iSup_dyadic hω.abs T]
    exact tendsto_atTop_ciSup (hSk_mono ω) hbdd_k
  have hae_nn : 0 ≤ᵐ[P] S_lim := hae_tendsto.mono fun ω hω ↦
    ge_of_tendsto' hω fun k ↦ hSk_nn k ω
  have hS_aem : AEStronglyMeasurable S_lim P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hSk_meas k).aestronglyMeasurable)
      hae_tendsto
  have hSk_rpow_int (k : ℕ) : Integrable (fun ω ↦ S k ω ^ p) P := by
    have hSk_mem : MemLp (S k) (ENNReal.ofReal p) P := by
      have hsub := (hMk k).submartingale_norm
      have h0_nn : 0 ≤ᵐ[P] fun ω ↦ ‖M (dyadicTimeLp T k 0) ω‖ := .of_forall fun _ ↦ norm_nonneg _
      have hT_mem : MemLp (fun ω ↦ ‖M (dyadicTimeLp T k (mGrid k)) ω‖) (ENNReal.ofReal p) P := by
        simpa only [mGrid, dyadicTimeLp_last] using hMT.norm
      have hdoob := hsub.eLpNorm_ofReal_partialSups_le_of_nonneg h0_nn (mGrid k) hp hT_mem
      exact memLp_mk_of_eLpNorm_lt_top (hSk_meas k).aestronglyMeasurable
        (hdoob.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT_mem.eLpNorm_lt_top))
    have hint_n := hSk_mem.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
    refine hint_n.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (hSk_nn k ω)]
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (S_lim ω ^ p) ∂P ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p * ∫ ω, |M T ω| ^ p ∂P) := by
    have hae_rpow : (fun ω ↦ ENNReal.ofReal (S_lim ω ^ p)) =ᵐ[P]
        fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal (S k ω ^ p) :=
      hae_tendsto.mono fun ω hω ↦ tendsto_nhds_unique
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp hω))
        (tendsto_atTop_iSup fun i j hij ↦ ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (hSk_nn i ω) (hSk_mono ω hij) hp0.le))
    rw [lintegral_congr_ae hae_rpow, lintegral_iSup
      (fun k ↦ ((hSk_meas k).measurable.pow_const p).ennreal_ofReal)
      (fun i j hij ω ↦ ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (hSk_nn i ω) (hSk_mono ω hij) hp0.le))]
    exact iSup_le fun k ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hSk_rpow_int k)
        (.of_forall fun _ ↦ Real.rpow_nonneg (hSk_nn k _) p)]
      exact ENNReal.ofReal_le_ofReal (hSk_bound k)
  have hint_rpow : Integrable (fun ω ↦ S_lim ω ^ p) P :=
    ⟨(hS_aem.aemeasurable.pow_const p).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (hae_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)).mpr
        (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩
  have hS_mem : MemLp S_lim (ENNReal.ofReal p) P := by
    refine memLp_mk_of_lintegral hp0 hS_aem ?_
    have hcongr : (fun ω ↦ ‖S_lim ω‖ₑ ^ p) =ᵐ[P] fun ω ↦ ENNReal.ofReal (S_lim ω ^ p) :=
      hae_nn.mono fun ω hω ↦ by
        dsimp only
        rw [Real.eNorm_eq_ofReal hω, ENNReal.ofReal_rpow_of_nonneg hω hp0.le]
    rw [lintegral_congr_ae hcongr]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hS_mem, ?_⟩
  have hrhs_nn : 0 ≤ (p / (p - 1)) ^ p * ∫ ω, |M T ω| ^ p ∂P :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg hp0.le hp1.le) p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  rwa [← ENNReal.ofReal_le_ofReal_iff hrhs_nn,
    ofReal_integral_eq_lintegral_ofReal hint_rpow (hae_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)]

public section

/-- Running maximum `sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)` of an a.s. continuous `L^p(P)`
martingale (`1 < p`) belongs to `L^p(P)`. -/
theorem memLp_sSup_abs_Icc_ofReal (hM : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) (T : ℝ≥0) {p : ℝ} (hp : 1 < p)
    (hMT : MemLp (M T) (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P :=
  (hM.memLp_and_integral_rpow_sSup_abs_Icc_le hc T hp hMT).1

/-- **Continuous-time Doob `L^p` maximal inequality (`1 < p`)** on `[0, T]`. -/
theorem integral_rpow_sSup_abs_Icc_le (hM : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) (T : ℝ≥0) {p : ℝ} (hp : 1 < p)
    (hMT : MemLp (M T) (ENNReal.ofReal p) P) :
    ∫ ω, (sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
      (p / (p - 1)) ^ p * ∫ ω, |M T ω| ^ p ∂P :=
  (hM.memLp_and_integral_rpow_sSup_abs_Icc_le hc T hp hMT).2

/-- **Continuous-time Doob `L^p` maximal inequality (`eLpNorm` form, `1 < p`)** on `[0, T]`. -/
theorem eLpNorm_sSup_abs_Icc_le_ofReal (hM : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) (T : ℝ≥0) {p : ℝ} (hp : 1 < p)
    (hMT : MemLp (M T) (ENNReal.ofReal p) P) :
    eLpNorm (fun ω ↦ sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (M T) (ENNReal.ofReal p) P := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hmem := hM.memLp_sSup_abs_Icc_ofReal hc T hp hMT
  have hint := hM.integral_rpow_sSup_abs_Icc_le hc T hp hMT
  have hae_nn : 0 ≤ᵐ[P] fun ω ↦ sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T) :=
    hc.mono fun ω hω ↦ (abs_nonneg (M 0 ω)).trans
      (le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  rw [eLpNorm_ofReal_rpow_integral_eq hp0 hae_nn hmem,
    show (∫ ω, |M T ω| ^ p ∂P) = (eLpNorm (M T) (ENNReal.ofReal p) P).toReal ^ p by
      have h := eLpNorm_ofReal_rpow_integral_eq hp0
        (.of_forall fun _ ↦ abs_nonneg _) hMT.norm
      have hnorm : eLpNorm (fun x ↦ |M T x|) (ENNReal.ofReal p) P =
          eLpNorm (M T) (ENNReal.ofReal p) P := by
        simpa only [Real.norm_eq_abs] using eLpNorm_norm (M T) hMT.aestronglyMeasurable
      rwa [hnorm] at h] at hint
  rw [← Real.mul_rpow (div_nonneg hp0.le hp1.le) ENNReal.toReal_nonneg] at hint
  have hle_real : (eLpNorm (fun ω ↦ sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T))
      (ENNReal.ofReal p) P).toReal ≤
      (p / (p - 1)) * (eLpNorm (M T) (ENNReal.ofReal p) P).toReal :=
    (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg
      (mul_nonneg (div_nonneg hp0.le hp1.le) ENNReal.toReal_nonneg) hp0).mp hint
  rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hMT.eLpNorm_ne_top,
    ← ENNReal.ofReal_mul (div_nonneg hp0.le hp1.le)]
  exact ENNReal.ofReal_le_ofReal hle_real

end

end MeasureTheory.Martingale

end ContinuousDoobLp
