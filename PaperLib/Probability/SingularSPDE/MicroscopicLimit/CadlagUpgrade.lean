module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.Predicates
public import PaperLib.Probability.SingularSPDE.DiscreteHeatRosenthal.CadlagRosenthal
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
public import TauCeti.Probability.Process.Filtration.RightCont

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Doob's $L^m$ Maximal Inequality and Right-Continuous Càdlàg Semimartingale Upgrade

This module provides two core probabilistic ingredients for the Dembo–Tsai microscopic SHE limit:
1. Finite-index and continuous-time càdlàg Doob $L^m$ ($m \ge 2$) maximal inequalities, proved from
   Mathlib's weak-type `MeasureTheory.maximal_ineq`, the layer-cake formula, and Hölder's
   inequality.
2. Pathwise everywhere-càdlàg, right-continuous null-augmented filtration
   (`𝒢 = (ℱ.ambientNullAugmentation P)₊`) upgrade of `HasMicroscopicHeatSemimartingale`, together
   with martingale preservation via uniform integrability (`Integrable.uniformIntegrable_condExp`),
   joint measurability, and shifted-bracket optional stopping.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.MicroscopicLimit

section DoobLpMaximal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma lintegral_const_mul_rpow_Ioc {K : ℝ} (hK : 0 ≤ K) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    ∫⁻ t in Ioc 0 K, ENNReal.ofReal (c * t ^ k) =
      ENNReal.ofReal ((c / ((k : ℝ) + 1)) * K ^ (k + 1)) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ c * t ^ k) volume 0 K :=
    (continuous_const.mul (continuous_pow k)).intervalIntegrable 0 K
  rw [← ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Ioc 0 K))
    (f := fun t : ℝ ↦ c * t ^ k) hint.1
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦ mul_nonneg hc (pow_nonneg ht.1.le k)),
    ← intervalIntegral.integral_of_le hK, intervalIntegral.integral_const_mul,
    integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
  congr 1; ring

private lemma submartingale_abs_of_martingale {ι : Type*} [Preorder ι] {𝒢 : Filtration ι mΩ}
    {μ : Measure Ω} {M : ι → Ω → ℝ} (hM : Martingale M 𝒢 μ) :
    Submartingale (fun i ω ↦ |M i ω|) 𝒢 μ := by
  have hsub := hM.submartingale.sup hM.neg.submartingale
  convert hsub using 2 with i ω
  ext ω'; simp [abs_eq_max_neg]

/-- **Finite-index Doob $L^m$ maximal inequality** for non-negative discrete submartingales
($m \ge 2$). -/
theorem integral_sup'_pow_le_doob {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : ℕ → Ω → ℝ} (hsub : Submartingale f ℱ μ) (hnn : 0 ≤ f) {m : ℕ} (hm : 2 ≤ m) (n : ℕ)
    (hfn_lp : MemLp (f n) m μ) :
    let fStar : Ω → ℝ := fun ω ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ f k ω)
    Integrable (fun ω ↦ fStar ω ^ m) μ ∧
      ∫ ω, fStar ω ^ m ∂μ ≤
        ((m : ℝ) / ((m : ℝ) - 1)) ^ m * ∫ ω, f n ω ^ m ∂μ := by
  intro fStar
  have hfStar_m : Measurable fStar := by
    convert Finset.measurable_sup' (f := fun k ω ↦ f k ω)
      (Finset.nonempty_range_add_one (n := n))
      fun k _ ↦ (hsub.stronglyMeasurable k).measurable.le (ℱ.le k)
    ext ω; simp [fStar]
  have hfStar_nn : 0 ≤ fStar := fun ω ↦
    le_trans (hnn 0 ω) (Finset.le_sup' (fun k ↦ f k ω) (Finset.mem_range.mpr (Nat.succ_pos n)))
  have hfn_m : Measurable (f n) := (hsub.stronglyMeasurable n).measurable.le (ℱ.le n)
  have hfn_int_m : Integrable (fun ω ↦ f n ω ^ m) μ := by
    refine (hfn_lp.integrable_norm_pow (by omega)).congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [Real.norm_of_nonneg (hnn n ω)]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm_ne : m ≠ 0 := by omega
  have htrunc : ∀ K : ℕ,
      ∫ ω, (min (fStar ω) (K : ℝ)) ^ m ∂μ ≤
        ((m : ℝ) / ((m : ℝ) - 1)) ^ m * ∫ ω, f n ω ^ m ∂μ := fun K ↦ by
    let M : Ω → ℝ := fun ω ↦ min (fStar ω) (K : ℝ)
    have hM_m : Measurable M := hfStar_m.min measurable_const
    have hM_nn : 0 ≤ M := fun ω ↦ le_min (hfStar_nn ω) (Nat.cast_nonneg K)
    have hM_le_K : ∀ ω, M ω ≤ K := fun ω ↦ min_le_right _ _
    have hM_lp : MemLp M m μ := MemLp.of_bound hM_m.aestronglyMeasurable (K : ℝ)
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hM_nn ω)]; exact hM_le_K ω)
    have hM_int : Integrable (fun ω ↦ M ω ^ m) μ :=
      Integrable.of_bound (hM_m.pow_const m).aestronglyMeasurable ((K : ℝ) ^ m)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (hM_nn ω) m)]
          exact pow_le_pow_left₀ (hM_nn ω) (hM_le_K ω) m)
    let g : ℝ → ℝ := fun t ↦ (m : ℝ) * t ^ (m - 1)
    have hg_m : Measurable g := measurable_const.mul (measurable_id.pow_const _)
    have hg_int : ∀ t > 0, IntervalIntegrable g volume 0 t := fun t _ ↦
      (continuous_const.mul (continuous_pow _)).intervalIntegrable 0 t
    have hcake := lintegral_comp_eq_lintegral_meas_le_mul_of_measurable μ hM_nn hM_m hg_int hg_m
      (fun t ht ↦ mul_nonneg hm_pos.le (pow_nonneg ht.le _))
    have hLHS : ∫⁻ ω, ENNReal.ofReal (M ω ^ m) ∂μ = ENNReal.ofReal (∫ ω, M ω ^ m ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hM_int
        (.of_forall fun ω ↦ pow_nonneg (hM_nn ω) m)).symm
    have hRHS_eq : ∀ ω, ∫ t in (0 : ℝ)..M ω, g t = M ω ^ m := fun ω ↦ by
      dsimp only [g]
      rw [intervalIntegral.integral_const_mul, integral_pow,
        show m - 1 + 1 = m by omega, zero_pow hm_ne, sub_zero,
        show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring]
      field_simp
    simp_rw [hRHS_eq, hLHS] at hcake
    have hset_eq : ∀ t : ℝ, 0 < t →
        μ {ω | t ≤ M ω} * ENNReal.ofReal (g t) ≤
          (Ioc (0 : ℝ) (K : ℝ)).indicator (fun s ↦
            ENNReal.ofReal ((m : ℝ) * s ^ (m - 2)) *
              ∫⁻ ω, ({ω | s ≤ fStar ω}.indicator (fun ω ↦ ENNReal.ofReal (f n ω)) ω) ∂μ) t :=
      fun t ht ↦ by
        by_cases htK : t ≤ (K : ℝ)
        · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) (K : ℝ) from ⟨ht, htK⟩)]
          have hsub_set : {ω | t ≤ M ω} = {ω | t ≤ fStar ω} := by
            ext ω; simp only [mem_ofPred_eq, M, le_min_iff]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, htK⟩⟩
          rw [hsub_set]
          have hmax := maximal_ineq hsub hnn (ε := t.toNNReal) n
          have htNN : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.le
          have ht_enn : (t.toNNReal : ℝ≥0∞) = ENNReal.ofReal t := by
            rw [ENNReal.ofReal_eq_coe_nnreal ht.le]; congr 1; ext; exact htNN
          have hset_eq_fStar : {ω | ((t.toNNReal : ℝ≥0) : ℝ) ≤ (Finset.range (n + 1)).sup'
              Finset.nonempty_range_add_one fun k ↦ f k ω} = {ω | t ≤ fStar ω} := by
            simp_rw [htNN]; rfl
          have hmax'' : ENNReal.ofReal t * μ {ω | t ≤ fStar ω} ≤
              ENNReal.ofReal (∫ ω in {ω | t ≤ fStar ω}, f n ω ∂μ) := by
            rw [ht_enn, hset_eq_fStar] at hmax
            exact hmax
          have hmax' : ENNReal.ofReal t * μ {ω | t ≤ fStar ω} ≤
              ∫⁻ ω, {ω | t ≤ fStar ω}.indicator (fun ω ↦ ENNReal.ofReal (f n ω)) ω ∂μ := by
            refine hmax''.trans_eq ?_
            have hA_m : MeasurableSet {ω | t ≤ fStar ω} :=
              measurableSet_le measurable_const hfStar_m
            rw [lintegral_indicator hA_m, ofReal_integral_eq_lintegral_ofReal
              ((hfn_lp.integrable (by exact_mod_cast (by omega : 1 ≤ m))).integrableOn)
              (.of_forall fun ω ↦ hnn n ω)]
          have hg_fac : g t = (m : ℝ) * t ^ (m - 2) * t := by
            dsimp only [g]
            have hpow : t ^ (m - 1) = t ^ (m - 2) * t := by
              rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
            rw [hpow]; ring
          rw [hg_fac, ENNReal.ofReal_mul (by positivity), mul_comm (μ _), mul_assoc]
          exact mul_le_mul_of_nonneg_left hmax' bot_le
        · have hempty : {ω | t ≤ M ω} = ∅ := eq_empty_of_forall_notMem fun ω hω ↦
            htK (hω.trans (hM_le_K ω))
          rw [hempty, measure_empty, zero_mul]; exact bot_le
    have hbound_lint : ENNReal.ofReal (∫ ω, M ω ^ m ∂μ) ≤
        ENNReal.ofReal (((m : ℝ) / ((m : ℝ) - 1)) * ∫ ω, f n ω * M ω ^ (m - 1) ∂μ) := by
      have hswap_meas : Measurable (Function.uncurry fun (t : ℝ) (ω : Ω) ↦
          (Ioc (0 : ℝ) (K : ℝ)).indicator (fun s ↦
            {ω | s ≤ fStar ω}.indicator (fun ω ↦
              ENNReal.ofReal ((m : ℝ) * s ^ (m - 2) * f n ω)) ω) t) := by
        have hS1 : MeasurableSet {p : ℝ × Ω | p.1 ∈ Ioc (0 : ℝ) (K : ℝ)} :=
          measurableSet_Ioc.preimage measurable_fst
        have hS2 : MeasurableSet {p : ℝ × Ω | p.1 ≤ fStar p.2} :=
          measurableSet_le measurable_fst (hfStar_m.comp measurable_snd)
        have hfun_m : Measurable (fun p : ℝ × Ω ↦
            ENNReal.ofReal ((m : ℝ) * p.1 ^ (m - 2) * f n p.2)) :=
          ENNReal.measurable_ofReal.comp
            ((measurable_const.mul (measurable_fst.pow_const _)).mul (hfn_m.comp measurable_snd))
        let S12 : Set (ℝ × Ω) :=
          {p : ℝ × Ω | p.1 ∈ Ioc (0 : ℝ) (K : ℝ)} ∩ {p : ℝ × Ω | p.1 ≤ fStar p.2}
        have hS12 : MeasurableSet S12 := hS1.inter hS2
        have hfun_eq : (Function.uncurry fun (t : ℝ) (ω : Ω) ↦
            (Ioc (0 : ℝ) (K : ℝ)).indicator (fun s ↦
              {ω | s ≤ fStar ω}.indicator (fun ω ↦
                ENNReal.ofReal ((m : ℝ) * s ^ (m - 2) * f n ω)) ω) t) =
            S12.indicator (fun p : ℝ × Ω ↦
              ENNReal.ofReal ((m : ℝ) * p.1 ^ (m - 2) * f n p.2)) := by
          ext ⟨t, ω⟩; dsimp only [Function.uncurry_apply_pair]
          by_cases h1 : t ∈ Ioc (0 : ℝ) (K : ℝ) <;> by_cases h2 : t ≤ fStar ω
          · rw [indicator_of_mem h1, indicator_of_mem h2,
              indicator_of_mem (show (t, ω) ∈ S12 from ⟨h1, h2⟩)]
          · rw [indicator_of_mem h1, indicator_of_notMem h2,
              indicator_of_notMem (show (t, ω) ∉ S12 from fun h ↦ h2 h.2)]
          · rw [indicator_of_notMem h1,
              indicator_of_notMem (show (t, ω) ∉ S12 from fun h ↦ h1 h.1)]
          · rw [indicator_of_notMem h1,
              indicator_of_notMem (show (t, ω) ∉ S12 from fun h ↦ h1 h.1)]
        rw [hfun_eq]
        exact hfun_m.indicator hS12
      have hprod_bound : ∫⁻ t in Ioi 0, μ {ω | t ≤ M ω} * ENNReal.ofReal (g t) ≤
          ∫⁻ t, ∫⁻ ω, (Ioc (0 : ℝ) (K : ℝ)).indicator (fun s ↦
            {ω | s ≤ fStar ω}.indicator (fun ω ↦
              ENNReal.ofReal ((m : ℝ) * s ^ (m - 2) * f n ω)) ω) t ∂μ ∂volume := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_mono_ae (ae_of_all _ fun t ↦ ?_)
        by_cases ht : 0 < t
        · rw [indicator_of_mem ht]
          refine (hset_eq t ht).trans_eq ?_
          by_cases htK : t ≤ (K : ℝ)
          · have hmemK : t ∈ Ioc (0 : ℝ) (K : ℝ) := ⟨ht, htK⟩
            simp_rw [indicator_of_mem hmemK]
            refine (lintegral_const_mul _ (Measurable.indicator
              (ENNReal.measurable_ofReal.comp hfn_m)
              (measurableSet_le measurable_const hfStar_m))).symm.trans (lintegral_congr fun ω ↦ ?_)
            by_cases hω : t ≤ fStar ω
            · simp only [Function.comp_apply, Set.indicator_apply, mem_ofPred_eq, hω, ↓reduceIte,
                ENNReal.ofReal_mul (by positivity : 0 ≤ (m : ℝ)),
                ENNReal.ofReal_mul (by positivity : 0 ≤ t ^ (m - 2)),
                ENNReal.ofReal_natCast, mul_assoc]
            · simp only [Set.indicator_apply, mem_ofPred_eq, hω, ↓reduceIte, mul_zero]
          · simp [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) (K : ℝ) from fun h ↦ htK h.2)]
        · rw [indicator_of_notMem ht]; exact bot_le
      have hswap : ∫⁻ t, ∫⁻ ω, (Ioc (0 : ℝ) (K : ℝ)).indicator (fun s ↦
          {ω | s ≤ fStar ω}.indicator (fun ω ↦
            ENNReal.ofReal ((m : ℝ) * s ^ (m - 2) * f n ω)) ω) t ∂μ ∂volume =
          ∫⁻ ω, ENNReal.ofReal (f n ω * ((m : ℝ) / ((m : ℝ) - 1)) * M ω ^ (m - 1)) ∂μ := by
        rw [lintegral_lintegral_swap hswap_meas.aemeasurable]
        refine lintegral_congr fun ω ↦ ?_
        have hω_int : ∀ t : ℝ, (Ioc (0 : ℝ) (K : ℝ)).indicator (fun s ↦
            {ω | s ≤ fStar ω}.indicator (fun ω ↦
              ENNReal.ofReal ((m : ℝ) * s ^ (m - 2) * f n ω)) ω) t =
            (Ioc (0 : ℝ) (M ω)).indicator
              (fun s ↦ ENNReal.ofReal (f n ω) * ENNReal.ofReal ((m : ℝ) * s ^ (m - 2))) t := by
          intro t
          by_cases ht_mem : t ∈ Ioc (0 : ℝ) (M ω)
          · have htK : t ∈ Ioc (0 : ℝ) (K : ℝ) := ⟨ht_mem.1, ht_mem.2.trans (hM_le_K ω)⟩
            have htf : t ≤ fStar ω := ht_mem.2.trans (min_le_left _ _)
            rw [indicator_of_mem htK, indicator_of_mem htf, indicator_of_mem ht_mem,
              ← ENNReal.ofReal_mul (hnn n ω)]
            congr 1; ring
          · rw [indicator_of_notMem ht_mem]
            by_cases htK : t ∈ Ioc (0 : ℝ) (K : ℝ)
            · rw [indicator_of_mem htK]
              have hnot : ¬ t ≤ fStar ω := fun hle ↦ ht_mem ⟨htK.1, le_min hle htK.2⟩
              rw [indicator_of_notMem hnot]
            · rw [indicator_of_notMem htK]
        simp_rw [hω_int]
        rw [lintegral_indicator measurableSet_Ioc,
          lintegral_const_mul (ENNReal.ofReal (f n ω)) (by fun_prop),
          lintegral_const_mul_rpow_Ioc (hM_nn ω) hm_pos.le (m - 2),
          ← ENNReal.ofReal_mul (hnn n ω)]
        congr 1
        rw [show m - 2 + 1 = m - 1 by omega,
          show ((m - 2 : ℕ) : ℝ) + 1 = (m : ℝ) - 1 by rw [Nat.cast_sub (by omega)]; push_cast; ring]
        ring
      have hprod_int : Integrable (fun ω ↦ f n ω * M ω ^ (m - 1)) μ := by
        refine Integrable.mul_bdd ((hfn_lp.integrable (by exact_mod_cast (by omega : 1 ≤ m))).congr
          (.of_forall fun _ ↦ rfl)) (hM_m.pow_const _).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (hM_nn ω) _)]
            exact pow_le_pow_left₀ (hM_nn ω) (hM_le_K ω) _)
      refine (hcake ▸ hprod_bound).trans_eq (hswap.trans ?_)
      have h_eq_fn : (fun ω ↦ ENNReal.ofReal (f n ω * ((m : ℝ) / ((m : ℝ) - 1)) * M ω ^ (m - 1))) =
          fun ω ↦ ENNReal.ofReal (((m : ℝ) / ((m : ℝ) - 1)) * (f n ω * M ω ^ (m - 1))) := by
        ext ω; ring_nf
      rw [h_eq_fn, ← ofReal_integral_eq_lintegral_ofReal
        (hprod_int.const_mul ((m : ℝ) / ((m : ℝ) - 1)))
        (.of_forall fun ω ↦ mul_nonneg (div_nonneg hm_pos.le hm1_pos.le)
          (mul_nonneg (hnn n ω) (pow_nonneg (hM_nn ω) _))),
        ← integral_const_mul]
    have hreal_bound : ∫ ω, M ω ^ m ∂μ ≤
        ((m : ℝ) / ((m : ℝ) - 1)) * ∫ ω, f n ω * M ω ^ (m - 1) ∂μ :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (div_nonneg hm_pos.le hm1_pos.le)
        (integral_nonneg fun ω ↦ mul_nonneg (hnn n ω) (pow_nonneg (hM_nn ω) _)))).mp hbound_lint
    let q : ℝ := (m : ℝ) / ((m : ℝ) - 1)
    have hpq : Real.HolderConjugate (m : ℝ) q := by
      rw [Real.holderConjugate_iff]
      refine ⟨by exact_mod_cast (by omega : 1 < m), ?_⟩
      dsimp only [q]; field_simp [hm1_pos.ne']; ring
    have hfn_lp_real : MemLp (f n) (ENNReal.ofReal (m : ℝ)) μ := by
      simpa [ENNReal.ofReal_natCast] using hfn_lp
    have hM1_lp_real : MemLp (fun ω ↦ M ω ^ (m - 1)) (ENNReal.ofReal q) μ :=
      MemLp.of_bound (hM_m.pow_const _).aestronglyMeasurable ((K : ℝ) ^ (m - 1))
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (hM_nn ω) _)]
          exact pow_le_pow_left₀ (hM_nn ω) (hM_le_K ω) _)
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (.of_forall fun ω ↦ hnn n ω) (.of_forall fun ω ↦ pow_nonneg (hM_nn ω) (m - 1))
      hfn_lp_real hM1_lp_real
    have hq_exp : (∫ ω, (M ω ^ (m - 1)) ^ q ∂μ) = ∫ ω, M ω ^ m ∂μ := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [← Real.rpow_natCast (M ω) (m - 1), ← Real.rpow_mul (hM_nn ω),
        show ((m - 1 : ℕ) : ℝ) * q = (m : ℝ) by
          dsimp only [q]; rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hm1_pos.ne'],
        Real.rpow_natCast]
    have hm_exp : (∫ ω, f n ω ^ (m : ℝ) ∂μ) = ∫ ω, f n ω ^ m ∂μ :=
      integral_congr_ae (.of_forall fun ω ↦ Real.rpow_natCast _ _)
    rw [hq_exp, hm_exp] at hholder
    set A : ℝ := ∫ ω, M ω ^ m ∂μ
    set B : ℝ := ∫ ω, f n ω ^ m ∂μ
    have hA_nn : 0 ≤ A := integral_nonneg fun ω ↦ pow_nonneg (hM_nn ω) m
    have hB_nn : 0 ≤ B := integral_nonneg fun ω ↦ pow_nonneg (hnn n ω) m
    rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
    · rw [← hA0]; positivity
    · have h1 : A ≤ q * B ^ (1 / (m : ℝ)) * A ^ (1 / q) :=
        hreal_bound.trans ((mul_le_mul_of_nonneg_left hholder
          (div_nonneg hm_pos.le hm1_pos.le)).trans_eq (by ring))
      have hA_pow : A = A ^ (1 / (m : ℝ)) * A ^ (1 / q) := by
        rw [← Real.rpow_add hA_pos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
      have hAq_pos : 0 < A ^ (1 / q) := Real.rpow_pos_of_pos hA_pos _
      have h1' : A ^ (1 / (m : ℝ)) * A ^ (1 / q) ≤ q * B ^ (1 / (m : ℝ)) * A ^ (1 / q) :=
        hA_pow.symm.trans_le h1
      have h2 : A ^ (1 / (m : ℝ)) ≤ q * B ^ (1 / (m : ℝ)) :=
        le_of_mul_le_mul_right h1' hAq_pos
      have h3 : (A ^ (1 / (m : ℝ))) ^ m ≤ (q * B ^ (1 / (m : ℝ))) ^ m :=
        pow_le_pow_left₀ (Real.rpow_nonneg hA_nn _) h2 m
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA_nn, one_div_mul_cancel hm_pos.ne', Real.rpow_one,
        mul_pow, ← Real.rpow_natCast (B ^ _), ← Real.rpow_mul hB_nn,
        one_div_mul_cancel hm_pos.ne', Real.rpow_one] at h3
      exact h3
  have hlint_sup : ∫⁻ ω, ENNReal.ofReal (fStar ω ^ m) ∂μ ≤
      ENNReal.ofReal (((m : ℝ) / ((m : ℝ) - 1)) ^ m * ∫ ω, f n ω ^ m ∂μ) := by
    have hmono : Monotone (fun K : ℕ ↦ fun ω ↦ ENNReal.ofReal ((min (fStar ω) (K : ℝ)) ^ m)) :=
      fun K₁ K₂ hK ω ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
        (le_min (hfStar_nn ω) (Nat.cast_nonneg K₁))
        (min_le_min_left _ (Nat.cast_le.mpr hK)) m)
    have htend : ∀ ω, Tendsto (fun K : ℕ ↦ ENNReal.ofReal ((min (fStar ω) (K : ℝ)) ^ m))
        atTop (𝓝 (ENNReal.ofReal (fStar ω ^ m))) := fun ω ↦ by
      obtain ⟨K₀, hK₀⟩ := exists_nat_ge (fStar ω)
      exact tendsto_atTop_of_eventually_const (i₀ := K₀) fun K hK ↦ by
        rw [min_eq_left (hK₀.trans (Nat.cast_le.mpr hK))]
    have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
      (fun K ↦ (ENNReal.measurable_ofReal.comp
        ((hfStar_m.min measurable_const).pow_const m)).aemeasurable)
      (.of_forall fun ω K₁ K₂ hK ↦ hmono hK ω) (.of_forall htend)
    refine le_of_tendsto hlim (.of_forall fun K ↦ ?_)
    have hM_intK : Integrable (fun ω ↦ (min (fStar ω) (K : ℝ)) ^ m) μ :=
      Integrable.of_bound ((hfStar_m.min measurable_const).pow_const m).aestronglyMeasurable
        ((K : ℝ) ^ m) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (le_min (hfStar_nn ω) (Nat.cast_nonneg K)) m)]
          exact pow_le_pow_left₀ (le_min (hfStar_nn ω) (Nat.cast_nonneg K)) (min_le_right _ _) m)
    dsimp only [Function.comp_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal hM_intK
      (.of_forall fun ω ↦ pow_nonneg (le_min (hfStar_nn ω) (Nat.cast_nonneg K)) m)]
    exact ENNReal.ofReal_le_ofReal (htrunc K)
  have hfStar_int : Integrable (fun ω ↦ fStar ω ^ m) μ := by
    refine ⟨(hfStar_m.pow_const m).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ pow_nonneg (hfStar_nn ω) m)]
    exact hlint_sup.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hfStar_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by
    refine mul_nonneg (pow_nonneg (div_nonneg hm_pos.le hm1_pos.le) m) ?_
    exact integral_nonneg fun ω ↦ pow_nonneg (hnn n ω) m),
    ofReal_integral_eq_lintegral_ofReal hfStar_int
      (.of_forall fun ω ↦ pow_nonneg (hfStar_nn ω) m)]
  exact hlint_sup

private lemma continuousWithinAt_Ici_of_isCadlag_local {a b : ℝ} {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : Icc a b ↦ f t.1)) {t : ℝ} (ht : t ∈ Icc a b) :
    ContinuousWithinAt f (Ici t ∩ Icc a b) t := fun V hV ↦ by
  obtain ⟨U, hU_open, h_t, hU_sub⟩ := mem_nhdsWithin.mp
    ((continuousWithinAt_Ioi_iff_Ici.mp (hf.isRightContinuous ⟨t, ht⟩)) hV)
  obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hU_open
  exact mem_nhdsWithin.mpr ⟨W, hW_open, h_t,
    fun u ⟨huW, htu, huIcc⟩ ↦ hU_sub (a := ⟨u, huIcc⟩) ⟨huW, htu⟩⟩

/-- **Continuous-time càdlàg Doob $L^m$ maximal inequality** on $[a, b]$ ($m \ge 2$): produces a
measurable dyadic-supremum envelope `supM` dominating `|M t ω|` for all $t \in [a, b]$ a.s.
with $L^m$ norm controlled by $\frac{m}{m - 1} \|M_b\|_{L^m}$. -/
theorem exists_doob_cadlag_sup_bound {a b : ℝ} (hab : a ≤ b) {ℱ : Filtration ℝ mΩ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {M : ℝ → Ω → ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hM_sm : ∀ t ∈ Icc a b, StronglyMeasurable[ℱ t] (M t))
    (hMb_lp : MemLp (M b) m μ)
    (hM_mg : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → μ[M t | ℱ s] =ᵐ[μ] M s)
    (hM_cad : ∀ᵐ ω ∂μ, IsCadlag (fun t : Icc a b ↦ M t.1 ω)) :
    ∃ supM : Ω → ℝ, Measurable supM ∧ (0 ≤ supM) ∧
      (∀ᵐ ω ∂μ, ∀ t ∈ Icc a b, |M t ω| ≤ supM ω) ∧
      Integrable (fun ω ↦ supM ω ^ m) μ ∧
      ∫ ω, supM ω ^ m ∂μ ≤ ((m : ℝ) / ((m : ℝ) - 1)) ^ m * ∫ ω, |M b ω| ^ m ∂μ := by
  let dySup : ℕ → Ω → ℝ := fun n ω ↦
    (Finset.range (2 ^ n + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ |M (DiscreteHeat.dyadicGridPoint a b n k) ω|)
  have hdy_mem : ∀ n k, k ≤ 2 ^ n → DiscreteHeat.dyadicGridPoint a b n k ∈ Icc a b :=
    fun n k hk ↦ DiscreteHeat.dyadicGridPoint_mem_Icc hab hk
  have hdy_m : ∀ n, Measurable (dySup n) := fun n ↦ by
    convert Finset.measurable_sup' (f := fun k ω ↦ |M (DiscreteHeat.dyadicGridPoint a b n k) ω|)
      Finset.nonempty_range_add_one fun k hk ↦
        continuous_abs.measurable.comp ((hM_sm _ (hdy_mem n k
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).measurable.le
            (ℱ.le (DiscreteHeat.dyadicGridPoint a b n k)))
    ext ω; simp [dySup]
  have hdy_nn : ∀ n ω, 0 ≤ dySup n ω := fun n ω ↦
    le_trans (abs_nonneg _) (Finset.le_sup' (fun k ↦ |M (DiscreteHeat.dyadicGridPoint a b n k) ω|)
      (Finset.mem_range.mpr (Nat.succ_pos _)))
  have hdy_mono : Monotone dySup := fun n₁ n₂ hn ω ↦ by
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hk_le : k ≤ 2 ^ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let d : ℕ := n₂ - n₁
    have hk_eq : DiscreteHeat.dyadicGridPoint a b n₁ k =
        DiscreteHeat.dyadicGridPoint a b n₂ (2 ^ d * k) := by
      have hn₂ : n₂ = n₁ + d := by omega
      rw [hn₂, DiscreteHeat.dyadicGridPoint_def, DiscreteHeat.dyadicGridPoint_def]
      push_cast; rw [pow_add, mul_comm (2 ^ d : ℝ) (k : ℝ)]; congr 2; field_simp
    rw [hk_eq]
    refine Finset.le_sup' (fun j ↦ |M (DiscreteHeat.dyadicGridPoint a b n₂ j) ω|)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ?_))
    have hn₂ : n₂ = n₁ + d := by omega
    rw [hn₂, pow_add, mul_comm (2 ^ n₁) (2 ^ d)]
    exact Nat.mul_le_mul_left (2 ^ d) hk_le
  have hdy_bdd : ∀ n, Integrable (fun ω ↦ dySup n ω ^ m) μ ∧
      ∫ ω, dySup n ω ^ m ∂μ ≤ ((m : ℝ) / ((m : ℝ) - 1)) ^ m * ∫ ω, |M b ω| ^ m ∂μ := fun n ↦ by
    let idx : ℕ → ℝ := fun k ↦ DiscreteHeat.dyadicGridPoint a b n (min k (2 ^ n))
    have hidx_mem : ∀ k, idx k ∈ Icc a b := fun k ↦ hdy_mem n _ (min_le_right k (2 ^ n))
    have hidx_mono : Monotone idx := fun k₁ k₂ hk ↦
      DiscreteHeat.monotone_dyadicGridPoint hab n (min_le_min_right (2 ^ n) hk)
    let ℱn : Filtration ℕ mΩ :=
      ⟨fun k ↦ ℱ (idx k), fun _ _ h ↦ ℱ.mono (hidx_mono h), fun k ↦ ℱ.le (idx k)⟩
    have hMn_lp : ∀ k, MemLp (M (idx k)) m μ := fun k ↦ by
      have hm1 : (1 : ℝ≥0∞) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      have hce := hM_mg (idx k) (hidx_mem k) b ⟨hab, le_rfl⟩ (hidx_mem k).2
      refine (memLp_congr_ae hce).mp (memLp_iff.mpr
        ((eLpNorm_condExp_le_eLpNorm (m := ℱ (idx k)) (M b) hm1).trans_lt hMb_lp.eLpNorm_lt_top))
    have hMn_mart : Martingale (fun k ω ↦ M (idx k) ω) ℱn μ :=
      ⟨fun k ↦ hM_sm (idx k) (hidx_mem k),
        fun i j hij ↦ hM_mg (idx i) (hidx_mem i) (idx j) (hidx_mem j) (hidx_mono hij)⟩
    have hsub := submartingale_abs_of_martingale hMn_mart
    have hMn_lp_abs : MemLp (fun ω ↦ |M (idx (2 ^ n)) ω|) m μ :=
      (hMn_lp (2 ^ n)).norm.ae_eq (.of_forall fun ω ↦ Real.norm_eq_abs _)
    have hdoob := integral_sup'_pow_le_doob hsub (fun _ _ ↦ abs_nonneg _) hm (2 ^ n) hMn_lp_abs
    have hsup_eq : (fun ω ↦ (Finset.range (2 ^ n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ |M (idx k) ω|)) = dySup n := by
      ext ω
      refine Finset.sup'_congr Finset.nonempty_range_add_one rfl fun k hk ↦ ?_
      have hkle : k ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [idx]; rw [min_eq_left hkle]
    have hidx_end : idx (2 ^ n) = b := by
      dsimp only [idx]; rw [min_self, DiscreteHeat.dyadicGridPoint_two_pow]
    rw [hsup_eq, hidx_end] at hdoob
    exact hdoob
  let supENN : Ω → ℝ≥0∞ := fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (dySup n ω)
  have hsupENN_m : Measurable supENN :=
    Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp (hdy_m n)
  let supM : Ω → ℝ := fun ω ↦ (supENN ω).toReal
  have hsupM_m : Measurable supM := hsupENN_m.ennreal_toReal
  have hsupM_nn : 0 ≤ supM := fun _ ↦ ENNReal.toReal_nonneg
  have hMb_int_m : Integrable (fun ω ↦ |M b ω| ^ m) μ :=
    (hMb_lp.integrable_norm_pow (by omega)).congr (.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_eq_abs])
  let C : ℝ := ((m : ℝ) / ((m : ℝ) - 1)) ^ m * ∫ ω, |M b ω| ^ m ∂μ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hC_nn : 0 ≤ C := mul_nonneg (pow_nonneg (div_nonneg hm_pos.le hm1_pos.le) m)
    (integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) m)
  have hpow_mono : ∀ ω, Monotone (fun n : ℕ ↦ ENNReal.ofReal (dySup n ω) ^ m) := fun ω n₁ n₂ hn ↦
    pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hdy_mono hn ω)) m
  have hpow_sup : ∀ ω, supENN ω ^ m = ⨆ n : ℕ, ENNReal.ofReal (dySup n ω) ^ m := fun ω ↦ by
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (dySup n ω)) atTop (𝓝 (supENN ω)) :=
      tendsto_atTop_iSup fun n₁ n₂ hn ↦ ENNReal.ofReal_le_ofReal (hdy_mono hn ω)
    exact tendsto_nhds_unique ((ENNReal.continuous_pow m).continuousAt.tendsto.comp htend)
      (tendsto_atTop_iSup fun n₁ n₂ hn ↦ hpow_mono ω hn)
  have hlint_sup : ∫⁻ ω, supENN ω ^ m ∂μ ≤ ENNReal.ofReal C := by
    simp_rw [hpow_sup]
    rw [lintegral_iSup (f := fun n ω ↦ ENNReal.ofReal (dySup n ω) ^ m)
      (fun n ↦ (ENNReal.measurable_ofReal.comp (hdy_m n)).pow_const m)
      (fun n₁ n₂ hn ω ↦ hpow_mono ω hn)]
    refine iSup_le fun n ↦ ?_
    have heq : (fun ω ↦ ENNReal.ofReal (dySup n ω) ^ m) =
        fun ω ↦ ENNReal.ofReal (dySup n ω ^ m) := by
      ext ω; rw [← ENNReal.ofReal_pow (hdy_nn n ω)]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hdy_bdd n).1
      (.of_forall fun ω ↦ pow_nonneg (hdy_nn n ω) m)]
    exact ENNReal.ofReal_le_ofReal (hdy_bdd n).2
  have hae_fin : ∀ᵐ ω ∂μ, supENN ω < ⊤ := by
    have hpow_fin : ∀ᵐ ω ∂μ, supENN ω ^ m ≠ ⊤ :=
      (ae_lt_top (hsupENN_m.pow_const m) (hlint_sup.trans_lt ENNReal.ofReal_lt_top).ne).mono
        fun _ h ↦ h.ne
    refine hpow_fin.mono fun ω hω ↦ ?_
    rw [lt_top_iff_ne_top]; intro htop
    rw [htop, ENNReal.top_pow (by omega)] at hω
    exact hω rfl
  have hae_dom : ∀ᵐ ω ∂μ, ∀ t ∈ Icc a b, |M t ω| ≤ supM ω := by
    filter_upwards [hM_cad, hae_fin] with ω hcad hfin t ht
    have hdy_le_supM : ∀ n, dySup n ω ≤ supM ω := fun n ↦ by
      have hle : ENNReal.ofReal (dySup n ω) ≤ supENN ω :=
        le_iSup (fun k ↦ ENNReal.ofReal (dySup k ω)) n
      rw [← ENNReal.ofReal_toReal hfin.ne] at hle
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
    rcases eq_or_lt_of_le ht.2 with rfl | htb
    · have hb_eq : DiscreteHeat.dyadicGridPoint a t 0 1 = t := by
        simpa using DiscreteHeat.dyadicGridPoint_two_pow a t 0
      refine le_trans ?_ (hdy_le_supM 0)
      rw [← hb_eq]
      exact Finset.le_sup' (fun k ↦ |M (DiscreteHeat.dyadicGridPoint a t 0 k) ω|)
        (Finset.mem_range.mpr (by norm_num : 1 < 2 ^ 0 + 1))
    · have hba : 0 < b - a := sub_pos.mpr (ht.1.trans_lt htb)
      let d : ℕ → ℝ := fun n ↦
        DiscreteHeat.dyadicGridPoint a b n (min (2 ^ n) ⌈(t - a) / (b - a) * (2 : ℝ) ^ n⌉₊)
      have hd_mem : ∀ n, d n ∈ Ici t ∩ Icc a b := fun n ↦ by
        refine ⟨?_, hdy_mem n _ (min_le_left _ _)⟩
        rcases le_total (2 ^ n) ⌈(t - a) / (b - a) * (2 : ℝ) ^ n⌉₊ with hmin | hmin
        · dsimp only [d]; rw [min_eq_left hmin, DiscreteHeat.dyadicGridPoint_two_pow]; exact htb.le
        · dsimp only [d]; rw [min_eq_right hmin, DiscreteHeat.dyadicGridPoint_def]
          have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hceil := Nat.le_ceil ((t - a) / (b - a) * (2 : ℝ) ^ n)
          have h1 : (t - a) / (b - a) ≤
              (⌈(t - a) / (b - a) * (2 : ℝ) ^ n⌉₊ : ℝ) / (2 : ℝ) ^ n :=
            (le_div_iff₀ h2n).mpr hceil
          have h2 := mul_le_mul_of_nonneg_right h1 hba.le
          rw [div_mul_cancel₀ _ hba.ne'] at h2
          exact sub_le_iff_le_add'.mp h2
      have hd_le : ∀ n, d n ≤ t + (b - a) / (2 : ℝ) ^ n := fun n ↦ by
        rcases eq_or_lt_of_le (Nat.zero_le ⌈(t - a) / (b - a) * (2 : ℝ) ^ n⌉₊) with h0 | hpos
        · have hceil0 : ⌈(t - a) / (b - a) * (2 : ℝ) ^ n⌉₊ = 0 := h0.symm
          have hmin0 : min (2 ^ n) ⌈(t - a) / (b - a) * (2 : ℝ) ^ n⌉₊ = 0 := by simp [hceil0]
          dsimp only [d]; rw [hmin0, DiscreteHeat.dyadicGridPoint_zero]
          linarith [ht.1, show 0 ≤ (b - a) / (2 : ℝ) ^ n by positivity]
        · have hceil_lt : (⌈(t - a) / (b - a) * (2 : ℝ) ^ n⌉₊ : ℝ) <
              (t - a) / (b - a) * (2 : ℝ) ^ n + 1 :=
            Nat.ceil_lt_add_one
              (mul_nonneg (div_nonneg (sub_nonneg.mpr ht.1) hba.le) (by positivity))
          have hle_grid : d n ≤ DiscreteHeat.dyadicGridPoint a b n
              ⌈(t - a) / (b - a) * (2 : ℝ) ^ n⌉₊ :=
            DiscreteHeat.monotone_dyadicGridPoint hab n (min_le_right _ _)
          refine hle_grid.trans ?_
          rw [DiscreteHeat.dyadicGridPoint_def]
          have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hmul := mul_le_mul_of_nonneg_right
            ((div_lt_div_iff_of_pos_right h2n).mpr hceil_lt).le hba.le
          have hcalc : ((t - a) / (b - a) * (2 : ℝ) ^ n + 1) / (2 : ℝ) ^ n * (b - a) =
              (t - a) + (b - a) / (2 : ℝ) ^ n := by field_simp
          linarith [hmul, hcalc]
      have hd_tend : Tendsto d atTop (𝓝 t) := by
        have hupper : Tendsto (fun n : ℕ ↦ t + (b - a) / (2 : ℝ) ^ n) atTop (𝓝 t) := by
          have hinv : Tendsto (fun n : ℕ ↦ (b - a) * ((2⁻¹ : ℝ) ^ n)) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul
              (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1))
          simpa [div_eq_mul_inv, inv_pow] using tendsto_const_nhds.add hinv
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
          (fun n ↦ (hd_mem n).1) hd_le
      have hrc := continuousWithinAt_Ici_of_isCadlag_local (f := fun u ↦ M u ω) hcad ht
      have htend_abs : Tendsto (fun n ↦ |M (d n) ω|) atTop (𝓝 |M t ω|) :=
        (hrc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hd_tend
          (.of_forall fun n ↦ hd_mem n))).abs
      refine le_of_tendsto htend_abs (.of_forall fun n ↦ ?_)
      refine le_trans ?_ (hdy_le_supM n)
      exact Finset.le_sup' (fun k ↦ |M (DiscreteHeat.dyadicGridPoint a b n k) ω|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)))
  have hsupM_eq_ae : (fun ω ↦ ENNReal.ofReal (supM ω ^ m)) =ᵐ[μ] fun ω ↦ supENN ω ^ m :=
    hae_fin.mono fun ω hfin ↦ by
      dsimp only [supM]
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne]
  have hsupM_int : Integrable (fun ω ↦ supM ω ^ m) μ := by
    refine ⟨(hsupM_m.pow_const m).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ pow_nonneg (hsupM_nn ω) m),
      lintegral_congr_ae hsupM_eq_ae]
    exact hlint_sup.trans_lt ENNReal.ofReal_lt_top
  refine ⟨supM, hsupM_m, hsupM_nn, hae_dom, hsupM_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hC_nn,
    ofReal_integral_eq_lintegral_ofReal hsupM_int (.of_forall fun ω ↦ pow_nonneg (hsupM_nn ω) m),
    lintegral_congr_ae hsupM_eq_ae]
  exact hlint_sup

end DoobLpMaximal

section CadlagUpgrade

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma condExp_ambientNullAugmentation_ae_eq {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℝ mΩ) {X : Ω → ℝ} (hX : Integrable X μ) (t : ℝ) :
    μ[X | ℱ.ambientNullAugmentation μ t] =ᵐ[μ] μ[X | ℱ t] := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq
    ((ℱ.ambientNullAugmentation μ).le t) hX
    (fun s _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_condExp.mono
      (ℱ.le_ambientNullAugmentation μ t)).aestronglyMeasurable).symm
  obtain ⟨_, u, hu, hsu⟩ := (ℱ.measurableSet_ambientNullAugmentation_iff μ t s).mp hs
  rw [setIntegral_congr_set hsu, setIntegral_congr_set hsu]
  exact setIntegral_condExp (ℱ.le t) hX hu

private lemma condExp_rightCont_ambientNullAugmentation_of_cadlag {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℝ mΩ) {a b : ℝ}
    {X : ℝ → Ω → ℝ} (hX_int : ∀ t ∈ Icc a b, Integrable (X t) μ)
    (hX_sm : ∀ t ∈ Icc a b,
      StronglyMeasurable[(ℱ.ambientNullAugmentation μ).rightCont t] (X t))
    (hX_mg : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → μ[X t | ℱ s] =ᵐ[μ] X s)
    (hX_cad : ∀ ω, IsCadlag (fun t : Icc a b ↦ X t.1 ω)) :
    let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → μ[X t | 𝒢 s] =ᵐ[μ] X s := by
  intro 𝒢 s hs t ht hst
  rcases hst.eq_or_lt with rfl | hlt
  · exact condExp_of_stronglyMeasurable (𝒢.le s) (hX_sm s hs) (hX_int s hs) |>.symm ▸
      EventuallyEq.rfl
  · let u : ℕ → ℝ := fun n ↦ s + (t - s) / ((n : ℝ) + 2)
    have hu_mem : ∀ n, u n ∈ Ioc s t := fun n ↦ by
      have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ n by positivity]
      have hts : 0 < t - s := sub_pos.mpr hlt
      exact ⟨lt_add_of_pos_right s (div_pos hts (by positivity)),
        by linarith [div_le_self hts.le hn.le]⟩
    have hu_Icc : ∀ n, u n ∈ Icc a b := fun n ↦
      ⟨hs.1.trans (hu_mem n).1.le, (hu_mem n).2.trans ht.2⟩
    have hu_tend : Tendsto u atTop (𝓝 s) := by
      have h0 : Tendsto (fun n : ℕ ↦ (t - s) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [u] using tendsto_const_nhds.add h0
    have hpt_tend : ∀ ω, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (X s ω)) := fun ω ↦ by
      have hrc := continuousWithinAt_Ici_of_isCadlag_local (f := fun v ↦ X v ω) (hX_cad ω) hs
      exact hrc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
        (.of_forall fun n ↦ ⟨(hu_mem n).1.le, hu_Icc n⟩))
    have hce_un : ∀ n, μ[X t | ℱ.ambientNullAugmentation μ (u n)] =ᵐ[μ] X (u n) := fun n ↦
      (condExp_ambientNullAugmentation_ae_eq ℱ (hX_int t ht) (u n)).trans
        (hX_mg (u n) (hu_Icc n) t ht (hu_mem n).2)
    have hui : UnifIntegrable (fun n ↦ X (u n)) 1 μ :=
      ((hX_int t ht).uniformIntegrable_condExp
        (fun n ↦ (ℱ.ambientNullAugmentation μ).le (u n))).unifIntegrable.ae_eq hce_un
    have hL1 : Tendsto (fun n ↦ eLpNorm (X (u n) - X s) 1 μ) atTop (𝓝 0) :=
      tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
        (fun n ↦ ((hX_sm (u n) (hu_Icc n)).mono (𝒢.le (u n))).aestronglyMeasurable)
        (memLp_one_iff_integrable.mpr (hX_int s hs)) hui (.of_forall hpt_tend)
    have hce_eq : ∀ n, μ[X t | 𝒢 s] =ᵐ[μ] μ[X (u n) | 𝒢 s] := fun n ↦ by
      have hle : 𝒢 s ≤ ℱ.ambientNullAugmentation μ (u n) :=
        Filtration.rightCont_le_of_lt _ (hu_mem n).1
      have h1 : μ[X t | 𝒢 s] =ᵐ[μ] μ[μ[X t | ℱ.ambientNullAugmentation μ (u n)] | 𝒢 s] :=
        (condExp_condExp_of_le hle ((ℱ.ambientNullAugmentation μ).le (u n))).symm
      exact h1.trans (condExp_congr_ae (hce_un n))
    have heLp_le : ∀ n, eLpNorm (μ[X t | 𝒢 s] - X s) 1 μ ≤ eLpNorm (X (u n) - X s) 1 μ := fun n ↦ by
      have hsub : μ[X (u n) - X s | 𝒢 s] =ᵐ[μ] μ[X t | 𝒢 s] - X s := by
        have hlin := condExp_sub (hX_int (u n) (hu_Icc n)) (hX_int s hs) (𝒢 s)
        have hself : μ[X s | 𝒢 s] = X s :=
          condExp_of_stronglyMeasurable (𝒢.le s) (hX_sm s hs) (hX_int s hs)
        filter_upwards [hlin, hce_eq n] with ω h1 h2
        change μ[X (u n) - X s | 𝒢 s] ω = μ[X t | 𝒢 s] ω - X s ω
        rw [h1, h2, hself]; rfl
      calc eLpNorm (μ[X t | 𝒢 s] - X s) 1 μ
          = eLpNorm (μ[X (u n) - X s | 𝒢 s]) 1 μ := eLpNorm_congr_ae hsub.symm
        _ ≤ eLpNorm (X (u n) - X s) 1 μ := eLpNorm_condExp_le_eLpNorm _ le_rfl
    have hzero : eLpNorm (μ[X t | 𝒢 s] - X s) 1 μ = 0 :=
      le_antisymm (ge_of_tendsto' hL1 heLp_le) bot_le
    filter_upwards [(eLpNorm_eq_zero_iff one_ne_zero).mp hzero] with ω hω
    exact sub_eq_zero.mp hω

private lemma measurable_of_tendsto_real {m : MeasurableSpace Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Measurable[m] (f n)) (h : Tendsto f atTop (𝓝 g)) : Measurable[m] g :=
  measurable_of_tendsto_metrizable hf h

private lemma measurable_of_rightContinuous_dense {ℋ : Filtration ℝ mΩ} {a b : ℝ}
    {f : ℝ → Ω → ℝ}
    (hf_Q : ∀ q : ℝ, q ∈ (range ((↑) : ℚ → ℝ) ∩ Icc a b) ∪ {a, b} →
      Measurable[ℋ.rightCont q] (f q))
    (hf_cad : ∀ ω, IsCadlag (fun t : Icc a b ↦ f t.1 ω)) :
    ∀ t ∈ Icc a b, Measurable[ℋ.rightCont t] (f t) := fun t ht ↦ by
  let 𝒢 := ℋ.rightCont
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · exact hf_Q t (Or.inr (Or.inr rfl))
  · have hm_gt : ∀ u : ℝ, t < u → Measurable[𝒢 u] (f t) := fun u htu ↦ by
      let v : ℝ := min b u
      have htv : t < v := lt_min htb htu
      have hseq : ∀ n : ℕ, ∃ q : ℝ, q ∈ range ((↑) : ℚ → ℝ) ∧
          q ∈ Ioo t (min (t + 1 / ((n : ℝ) + 1)) v) := fun n ↦ by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have htop : t < min (t + 1 / ((n : ℝ) + 1)) v := lt_min (lt_add_of_pos_right t hpos) htv
        have hne : (Ioo t (min (t + 1 / ((n : ℝ) + 1)) v)).Nonempty :=
          ⟨(t + min (t + 1 / ((n : ℝ) + 1)) v) / 2, by constructor <;> linarith⟩
        obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_mem_open isOpen_Ioo hne
        exact ⟨r, ⟨r, rfl⟩, hr⟩
      choose q hq_rat hq_mem using hseq
      have hq_Icc : ∀ n, q n ∈ Icc a b := fun n ↦
        ⟨ht.1.trans (hq_mem n).1.le,
          (hq_mem n).2.le.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
      have hq_le_u : ∀ n, q n ≤ u := fun n ↦
        (hq_mem n).2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hq_tend : Tendsto q atTop (𝓝 t) := by
        have hupper : Tendsto (fun n : ℕ ↦ t + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
          simpa using tendsto_const_nhds.add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
          (fun n ↦ (hq_mem n).1.le) (fun n ↦ (hq_mem n).2.le.trans (min_le_left _ _))
      have hm_n : ∀ n, Measurable[𝒢 u] (f (q n)) := fun n ↦
        (hf_Q (q n) (Or.inl ⟨hq_rat n, hq_Icc n⟩)).mono (𝒢.mono (hq_le_u n)) le_rfl
      have hpt : ∀ ω, Tendsto (fun n ↦ f (q n) ω) atTop (𝓝 (f t ω)) := fun ω ↦ by
        have hrc := continuousWithinAt_Ici_of_isCadlag_local (f := fun s ↦ f s ω) (hf_cad ω) ht
        exact hrc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend
          (.of_forall fun n ↦ ⟨(hq_mem n).1.le, hq_Icc n⟩))
      exact measurable_of_tendsto_real hm_n (tendsto_pi_nhds.mpr hpt)
    intro s hs
    have h_biInf : MeasurableSet[⨅ u > t, 𝒢 u] (f t ⁻¹' s) := by
      rw [MeasurableSpace.measurableSet_iInf]
      intro u
      rw [MeasurableSpace.measurableSet_iInf]
      intro hu
      exact hm_gt u hu hs
    have hrc_eq : 𝒢 t = ⨅ u > t, 𝒢 u := by
      calc 𝒢 t = 𝒢.rightCont t := by rw [Filtration.IsRightContinuous.eq]
        _ = ⨅ u > t, 𝒢 u := 𝒢.rightCont_eq t
    exact hrc_eq ▸ h_biInf

private noncomputable def dyadicCeil (a b : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  if u ≤ a then a else if b ≤ u then b
  else DiscreteHeat.dyadicGridPoint a b n ⌈(u - a) / (b - a) * (2 : ℝ) ^ n⌉₊

private lemma dyadicCeil_mem_Icc {a b : ℝ} (hab : a ≤ b) (n : ℕ) (u : ℝ) :
    dyadicCeil a b n u ∈ Icc a b := by
  dsimp only [dyadicCeil]
  split_ifs with hua hub
  · exact ⟨le_rfl, hab⟩
  · exact ⟨hab, le_rfl⟩
  · push Not at hua hub
    refine DiscreteHeat.dyadicGridPoint_mem_Icc hab (Nat.ceil_le.mpr ?_)
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_of_le_one_left (by positivity)
      ((div_le_one (sub_pos.mpr (hua.trans hub))).mpr (by linarith))

private lemma le_dyadicCeil {a b : ℝ} (hab : a < b) (n : ℕ) {u : ℝ} (hu : u ∈ Icc a b) :
    u ≤ dyadicCeil a b n u := by
  dsimp only [dyadicCeil]
  split_ifs with hua hub
  · exact (le_antisymm hua hu.1).le
  · exact (le_antisymm hu.2 hub).le
  · push Not at hua hub
    have hba : 0 < b - a := sub_pos.mpr hab
    have hmul := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr
        (Nat.le_ceil ((u - a) / (b - a) * (2 : ℝ) ^ n))) hba.le
    rw [div_mul_cancel₀ _ hba.ne'] at hmul
    rw [DiscreteHeat.dyadicGridPoint_def]; linarith

private lemma dyadicCeil_sub_le {a b : ℝ} (hab : a < b) (n : ℕ) {u : ℝ} (hu : u ∈ Icc a b) :
    dyadicCeil a b n u - u ≤ (b - a) / (2 : ℝ) ^ n := by
  dsimp only [dyadicCeil]
  have hba : 0 < b - a := sub_pos.mpr hab
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  split_ifs with hua hub
  · rw [le_antisymm hua hu.1, sub_self]; positivity
  · rw [le_antisymm hu.2 hub, sub_self]; positivity
  · push Not at hua hub
    have hlt : (⌈(u - a) / (b - a) * (2 : ℝ) ^ n⌉₊ : ℝ) <
        ((u - a) / (b - a) + 1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n := by
      have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ (u - a) / (b - a) * (2 : ℝ) ^ n)
      rw [add_mul, one_div_mul_cancel h2n.ne']; linarith
    have hdiv : (⌈(u - a) / (b - a) * (2 : ℝ) ^ n⌉₊ : ℝ) / (2 : ℝ) ^ n <
        (u - a) / (b - a) + 1 / (2 : ℝ) ^ n := (div_lt_iff₀ h2n).mpr hlt
    have hmul := mul_lt_mul_of_pos_right hdiv hba
    rw [add_mul, div_mul_cancel₀ _ hba.ne', one_div_mul_eq_div] at hmul
    rw [DiscreteHeat.dyadicGridPoint_def]; linarith

/-- Joint measurability on `[a, b] × Ω` of an adapted càdlàg process. -/
theorem jointMeasurable_of_isCadlag_adapted {a b : ℝ} (hab : a ≤ b) {𝒢 : Filtration ℝ mΩ}
    {X : ℝ → Ω → ℝ} (hX_m : ∀ t ∈ Icc a b, Measurable[𝒢 t] (X t))
    (hX_cad : ∀ ω, IsCadlag (fun t : Icc a b ↦ X t.1 ω)) :
    Measurable (fun p : Icc a b × Ω ↦ X p.1.1 p.2) := by
  rcases hab.eq_or_lt with rfl | hlt
  · have heq : (fun p : Icc a a × Ω ↦ X p.1.1 p.2) = fun p ↦ X a p.2 := by
      ext p; rw [le_antisymm p.1.2.2 p.1.2.1]
    rw [heq]
    exact ((hX_m a ⟨le_rfl, le_rfl⟩).mono (𝒢.le a) le_rfl).comp measurable_snd
  · let Xn : ℕ → Icc a b × Ω → ℝ := fun n p ↦ X (dyadicCeil a b n p.1.1) p.2
    have hXn_m : ∀ n, Measurable (Xn n) := fun n ↦ by
      let pts : Finset ℝ := insert a (insert b
        ((Finset.range (2 ^ n + 1)).image (fun k ↦ DiscreteHeat.dyadicGridPoint a b n k)))
      have hceil_mem : ∀ u : Icc a b, dyadicCeil a b n u.1 ∈ pts := fun u ↦ by
        dsimp only [dyadicCeil]
        split_ifs with hua hub
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · push Not at hua hub
          refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨⌈(u.1 - a) / (b - a) * (2 : ℝ) ^ n⌉₊, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),
              rfl⟩))
          rw [Nat.ceil_le, Nat.cast_pow, Nat.cast_ofNat]
          exact mul_le_of_le_one_left (by positivity)
            ((div_le_one (sub_pos.mpr hlt)).mpr (by linarith [u.2.2]))
      have hceil_meas : Measurable (fun u : Icc a b ↦ dyadicCeil a b n u.1) := by
        dsimp only [dyadicCeil]
        refine Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const)
          measurable_const
          (Measurable.ite (measurableSet_le measurable_const measurable_subtype_coe)
            measurable_const ?_)
        refine (measurable_of_countable (fun k : ℕ ↦ DiscreteHeat.dyadicGridPoint a b n k)).comp ?_
        exact (Monotone.measurable (fun _ _ h ↦ Nat.ceil_mono h)).comp
          (((measurable_subtype_coe.sub measurable_const).div_const _).mul_const _)
      have hsum_eq : Xn n = fun p ↦ ∑ c ∈ pts,
          if dyadicCeil a b n p.1.1 = c then X c p.2 else 0 := by
        ext p
        rw [Finset.sum_ite_eq pts (dyadicCeil a b n p.1.1) (fun c ↦ X c p.2),
          ite_eq_left (hceil_mem p.1)]
      rw [hsum_eq]
      refine Finset.measurable_sum pts fun c hc ↦ ?_
      refine Measurable.ite ((hceil_meas.comp measurable_fst) (measurableSet_singleton c)) ?_
        measurable_const
      by_cases hc_Icc : c ∈ Icc a b
      · exact ((hX_m c hc_Icc).mono (𝒢.le c) le_rfl).comp measurable_snd
      · exact absurd hc (by
          rcases Finset.mem_insert.mp hc with rfl | hc1
          · exact fun _ ↦ hc_Icc ⟨le_rfl, hlt.le⟩
          rcases Finset.mem_insert.mp hc1 with rfl | hc2
          · exact fun _ ↦ hc_Icc ⟨hlt.le, le_rfl⟩
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc2
          exact fun _ ↦ hc_Icc (DiscreteHeat.dyadicGridPoint_mem_Icc hlt.le
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
    have hpt : ∀ p : Icc a b × Ω, Tendsto (fun n ↦ Xn n p) atTop (𝓝 (X p.1.1 p.2)) := fun p ↦ by
      have hmesh : Tendsto (fun n : ℕ ↦ p.1.1 + (b - a) / (2 : ℝ) ^ n) atTop (𝓝 p.1.1) := by
        simpa using (tendsto_const_nhds (x := p.1.1)).add
          (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
      have hrc := continuousWithinAt_Ici_of_isCadlag_local (f := fun v ↦ X v p.2)
        (hX_cad p.2) p.1.2
      exact hrc.tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmesh
          (fun n ↦ le_dyadicCeil hlt n p.1.2)
          (fun n ↦ by linarith [dyadicCeil_sub_le hlt n p.1.2]),
          .of_forall fun n ↦ ⟨le_dyadicCeil hlt n p.1.2,
            dyadicCeil_mem_Icc hlt.le n p.1.1⟩⟩)
    exact measurable_of_tendsto_metrizable hXn_m (tendsto_pi_nhds.mpr hpt)

private lemma exists_good_null_set_for_microscopicHeat {α lam T : ℝ} (hT : 0 < T)
    (N : ℕ) {μ : Measure Ω} (ℱ : Filtration ℝ mΩ)
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ} {C_D C_xi C_E : ℝ} {R : ℕ}
    (h_fd : ∀ x : ℤ,
      (∀ᵐ om ∂μ, IsCadlag (fun τ : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦ Z τ.1 x om)) ∧
      (∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T),
        (∃ U, Measurable[ℱ τ] U ∧ Z τ x =ᵐ[μ] U) ∧
        (∃ U, Measurable[ℱ τ] U ∧ D τ x =ᵐ[μ] U)) ∧
      (∀ᵐ om ∂μ, ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T),
        |D τ x om| ≤ C_D * ((N : ℝ) ^ 2)⁻¹ * |Z τ x om|) ∧
      ∀ᵐ om ∂μ, ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), IntervalIntegrable
        (fun u ↦ (α / 2) * intDiscreteLaplacian (Z u · om) x + D u x om) volume 0 τ)
    (h_mg : let M := microscopicHeatMartingale α Z D
      ∀ x : ℤ,
      (∀ᵐ om ∂μ, IsCadlag (fun τ : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦ M τ.1 x om)) ∧
      (∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), MemLp (M τ x) 2 μ) ∧
      IsAeMartingaleOn μ ℱ 0 ((N : ℝ) ^ 2 * T) (fun τ om ↦ M τ x om) ∧
      ∀ᵐ om ∂μ, ∀ τ ∈ Ioc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ mLeft zLeft : ℝ,
        Tendsto (fun u ↦ M u x om)
          (𝓝[Iio τ ∩ Icc 0 ((N : ℝ) ^ 2 * T)] τ) (𝓝 mLeft) →
        Tendsto (fun u ↦ Z u x om)
          (𝓝[Iio τ ∩ Icc 0 ((N : ℝ) ^ 2 * T)] τ) (𝓝 zLeft) →
        |M τ x om - mLeft| ≤ C_xi * (N : ℝ) ^ (-(1 / 2 : ℝ)) * |zLeft|)
    (h_br : ∀ x y : ℤ,
      ((R : ℤ) < |x - y| → ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ om, E τ x y om = 0) ∧
      (∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∃ U, Measurable[ℱ τ] U ∧ E τ x y =ᵐ[μ] U) ∧
      (∀ᵐ om ∂μ, ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T),
        |E τ x y om| ≤ C_E * (N : ℝ)⁻¹ * |Z τ x om| * |Z τ y om|) ∧
      (∀ᵐ om ∂μ, ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), IntervalIntegrable
        (fun u ↦ microscopicCovDensity lam N Z E u x y om) volume 0 τ) ∧
      IsAeMartingaleOn μ ℱ 0 ((N : ℝ) ^ 2 * T) (microscopicBracketMartingale α lam N Z D E x y)) :
    let T_N : ℝ := (N : ℝ) ^ 2 * T
    let Q_N : Set ℝ := (range ((↑) : ℚ → ℝ) ∩ Icc 0 T_N) ∪ {0, T_N}
    ∃ Good : Set Ω, MeasurableSet Good ∧ μ Goodᶜ = 0 ∧
      (∀ x : ℤ, ∀ om ∈ Good,
        IsCadlag (fun τ : Icc (0 : ℝ) T_N ↦ Z τ.1 x om) ∧
        IsCadlag (fun τ : Icc (0 : ℝ) T_N ↦ microscopicHeatMartingale α Z D τ.1 x om) ∧
        (∀ τ ∈ Icc (0 : ℝ) T_N, |D τ x om| ≤ C_D * ((N : ℝ) ^ 2)⁻¹ * |Z τ x om|) ∧
        (∀ τ ∈ Icc (0 : ℝ) T_N, IntervalIntegrable
          (fun u ↦ (α / 2) * intDiscreteLaplacian (Z u · om) x + D u x om) volume 0 τ) ∧
        (∀ τ ∈ Ioc (0 : ℝ) T_N, ∀ mLeft zLeft : ℝ,
          Tendsto (fun u ↦ microscopicHeatMartingale α Z D u x om)
            (𝓝[Iio τ ∩ Icc 0 T_N] τ) (𝓝 mLeft) →
          Tendsto (fun u ↦ Z u x om) (𝓝[Iio τ ∩ Icc 0 T_N] τ) (𝓝 zLeft) →
          |microscopicHeatMartingale α Z D τ x om - mLeft| ≤
            C_xi * (N : ℝ) ^ (-(1 / 2 : ℝ)) * |zLeft|)) ∧
      (∀ x y : ℤ, ∀ om ∈ Good,
        (∀ τ ∈ Icc (0 : ℝ) T_N, |E τ x y om| ≤ C_E * (N : ℝ)⁻¹ * |Z τ x om| * |Z τ y om|) ∧
        (∀ τ ∈ Icc (0 : ℝ) T_N, IntervalIntegrable
          (fun u ↦ microscopicCovDensity lam N Z E u x y om) volume 0 τ)) ∧
      (∀ q ∈ Q_N, ∀ x : ℤ,
        (∃ U, Measurable[ℱ q] U ∧ ∀ om ∈ Good, Z q x om = U om) ∧
        (∃ U, Measurable[ℱ q] U ∧ ∀ om ∈ Good, D q x om = U om) ∧
        (∃ U, Measurable[ℱ q] U ∧ ∀ om ∈ Good,
          microscopicHeatMartingale α Z D q x om = U om)) ∧
      (∀ q ∈ Q_N, ∀ x y : ℤ,
        (∃ U, Measurable[ℱ q] U ∧ ∀ om ∈ Good, E q x y om = U om) ∧
        (∃ U, Measurable[ℱ q] U ∧ ∀ om ∈ Good,
          microscopicBracketMartingale α lam N Z D E x y q om = U om)) := by
  intro T_N Q_N
  have hQ_cnt : Q_N.Countable :=
    ((countable_range ((↑) : ℚ → ℝ)).mono inter_subset_left).union
      ((countable_singleton _).union (countable_singleton _))
  let M := microscopicHeatMartingale α Z D
  let B := microscopicBracketMartingale α lam N Z D E
  have hBad_1 : ∀ x : ℤ, ∃ S : Set Ω, MeasurableSet S ∧ μ S = 0 ∧ ∀ om ∉ S,
      IsCadlag (fun τ : Icc (0 : ℝ) T_N ↦ Z τ.1 x om) ∧
      IsCadlag (fun τ : Icc (0 : ℝ) T_N ↦ M τ.1 x om) ∧
      (∀ τ ∈ Icc (0 : ℝ) T_N, |D τ x om| ≤ C_D * ((N : ℝ) ^ 2)⁻¹ * |Z τ x om|) ∧
      (∀ τ ∈ Icc (0 : ℝ) T_N, IntervalIntegrable
        (fun u ↦ (α / 2) * intDiscreteLaplacian (Z u · om) x + D u x om) volume 0 τ) ∧
      (∀ τ ∈ Ioc (0 : ℝ) T_N, ∀ mLeft zLeft : ℝ,
        Tendsto (fun u ↦ M u x om) (𝓝[Iio τ ∩ Icc 0 T_N] τ) (𝓝 mLeft) →
        Tendsto (fun u ↦ Z u x om) (𝓝[Iio τ ∩ Icc 0 T_N] τ) (𝓝 zLeft) →
        |M τ x om - mLeft| ≤ C_xi * (N : ℝ) ^ (-(1 / 2 : ℝ)) * |zLeft|) := fun x ↦ by
    have hae : ∀ᵐ om ∂μ, _ := ((h_fd x).1.and ((h_mg x).1.and ((h_fd x).2.2.1.and
      ((h_fd x).2.2.2.and (h_mg x).2.2.2))))
    obtain ⟨S, hS_sub, hS_m, hS_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
    exact ⟨S, hS_m, hS_null, fun om hom ↦ by by_contra hnot; exact hom (hS_sub hnot)⟩
  have hBad_2 : ∀ p : ℤ × ℤ, ∃ S : Set Ω, MeasurableSet S ∧ μ S = 0 ∧ ∀ om ∉ S,
      (∀ τ ∈ Icc (0 : ℝ) T_N, |E τ p.1 p.2 om| ≤ C_E * (N : ℝ)⁻¹ * |Z τ p.1 om| * |Z τ p.2 om|) ∧
      (∀ τ ∈ Icc (0 : ℝ) T_N, IntervalIntegrable
        (fun u ↦ microscopicCovDensity lam N Z E u p.1 p.2 om) volume 0 τ) := fun p ↦ by
    have hae : ∀ᵐ om ∂μ, _ := (h_br p.1 p.2).2.2.1.and (h_br p.1 p.2).2.2.2.1
    obtain ⟨S, hS_sub, hS_m, hS_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
    exact ⟨S, hS_m, hS_null, fun om hom ↦ by by_contra hnot; exact hom (hS_sub hnot)⟩
  have hQ_sub : ∀ q ∈ Q_N, q ∈ Icc (0 : ℝ) T_N := fun q hq ↦ by
    have hTN_nn : 0 ≤ T_N := by positivity
    rcases hq with hq | rfl | rfl
    · exact hq.2
    · exact ⟨le_rfl, hTN_nn⟩
    · exact ⟨hTN_nn, le_rfl⟩
  have hU_Z : ∀ (q : Q_N) (x : ℤ), ∃ U : Ω → ℝ, Measurable[ℱ q.1] U ∧
      ∃ S : Set Ω, MeasurableSet S ∧ μ S = 0 ∧ ∀ om ∉ S, Z q.1 x om = U om := fun q x ↦ by
    obtain ⟨U, hU_m, hU_ae⟩ := ((h_fd x).2.1 q.1 (hQ_sub q.1 q.2)).1
    obtain ⟨S, hS_sub, hS_m, hS_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hU_ae)
    exact ⟨U, hU_m, S, hS_m, hS_null, fun om hom ↦ by by_contra hne; exact hom (hS_sub hne)⟩
  have hU_D : ∀ (q : Q_N) (x : ℤ), ∃ U : Ω → ℝ, Measurable[ℱ q.1] U ∧
      ∃ S : Set Ω, MeasurableSet S ∧ μ S = 0 ∧ ∀ om ∉ S, D q.1 x om = U om := fun q x ↦ by
    obtain ⟨U, hU_m, hU_ae⟩ := ((h_fd x).2.1 q.1 (hQ_sub q.1 q.2)).2
    obtain ⟨S, hS_sub, hS_m, hS_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hU_ae)
    exact ⟨U, hU_m, S, hS_m, hS_null, fun om hom ↦ by by_contra hne; exact hom (hS_sub hne)⟩
  have hU_M : ∀ (q : Q_N) (x : ℤ), ∃ U : Ω → ℝ, Measurable[ℱ q.1] U ∧
      ∃ S : Set Ω, MeasurableSet S ∧ μ S = 0 ∧ ∀ om ∉ S, M q.1 x om = U om := fun q x ↦ by
    obtain ⟨U, hU_m, hU_ae⟩ := (h_mg x).2.2.1.2.1 q.1 (hQ_sub q.1 q.2)
    obtain ⟨S, hS_sub, hS_m, hS_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hU_ae)
    exact ⟨U, hU_m, S, hS_m, hS_null, fun om hom ↦ by by_contra hne; exact hom (hS_sub hne)⟩
  have hU_E : ∀ (q : Q_N) (p : ℤ × ℤ), ∃ U : Ω → ℝ, Measurable[ℱ q.1] U ∧
      ∃ S : Set Ω, MeasurableSet S ∧ μ S = 0 ∧ ∀ om ∉ S, E q.1 p.1 p.2 om = U om := fun q p ↦ by
    obtain ⟨U, hU_m, hU_ae⟩ := (h_br p.1 p.2).2.1 q.1 (hQ_sub q.1 q.2)
    obtain ⟨S, hS_sub, hS_m, hS_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hU_ae)
    exact ⟨U, hU_m, S, hS_m, hS_null, fun om hom ↦ by by_contra hne; exact hom (hS_sub hne)⟩
  have hU_B : ∀ (q : Q_N) (p : ℤ × ℤ), ∃ U : Ω → ℝ, Measurable[ℱ q.1] U ∧
      ∃ S : Set Ω, MeasurableSet S ∧ μ S = 0 ∧ ∀ om ∉ S, B p.1 p.2 q.1 om = U om := fun q p ↦ by
    obtain ⟨U, hU_m, hU_ae⟩ := (h_br p.1 p.2).2.2.2.2.2.1 q.1 (hQ_sub q.1 q.2)
    obtain ⟨S, hS_sub, hS_m, hS_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hU_ae)
    exact ⟨U, hU_m, S, hS_m, hS_null, fun om hom ↦ by by_contra hne; exact hom (hS_sub hne)⟩
  choose S1 hS1_m hS1_null hS1_ok using hBad_1
  choose S2 hS2_m hS2_null hS2_ok using hBad_2
  choose UZ hUZ_m SZ hSZ_m hSZ_null hSZ_ok using hU_Z
  choose UD hUD_m SD hSD_m hSD_null hSD_ok using hU_D
  choose UM hUM_m SM hSM_m hSM_null hSM_ok using hU_M
  choose UE hUE_m SE hSE_m hSE_null hSE_ok using hU_E
  choose UB hUB_m SB hSB_m hSB_null hSB_ok using hU_B
  have _ : Countable Q_N := hQ_cnt.to_subtype
  let B1 : Set Ω := ⋃ x : ℤ, S1 x
  let B2 : Set Ω := ⋃ p : ℤ × ℤ, S2 p
  let B3 : Set Ω := ⋃ q : Q_N, ⋃ x : ℤ, SZ q x
  let B4 : Set Ω := ⋃ q : Q_N, ⋃ x : ℤ, SD q x
  let B5 : Set Ω := ⋃ q : Q_N, ⋃ x : ℤ, SM q x
  let B6 : Set Ω := ⋃ q : Q_N, ⋃ p : ℤ × ℤ, SE q p
  let B7 : Set Ω := ⋃ q : Q_N, ⋃ p : ℤ × ℤ, SB q p
  let Bad : Set Ω := B1 ∪ (B2 ∪ (B3 ∪ (B4 ∪ (B5 ∪ (B6 ∪ B7)))))
  have hBad_m : MeasurableSet Bad := by
    refine (MeasurableSet.iUnion hS1_m).union ((MeasurableSet.iUnion hS2_m).union
      ((MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion (hSZ_m q)).union
      ((MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion (hSD_m q)).union
      ((MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion (hSM_m q)).union
      ((MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion (hSE_m q)).union
      (MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion (hSB_m q)))))))
  have hBad_null : μ Bad = 0 :=
    measure_union_null (measure_iUnion_null hS1_null)
      (measure_union_null (measure_iUnion_null hS2_null)
      (measure_union_null (measure_iUnion_null fun q ↦ measure_iUnion_null (hSZ_null q))
      (measure_union_null (measure_iUnion_null fun q ↦ measure_iUnion_null (hSD_null q))
      (measure_union_null (measure_iUnion_null fun q ↦ measure_iUnion_null (hSM_null q))
      (measure_union_null (measure_iUnion_null fun q ↦ measure_iUnion_null (hSE_null q))
      (measure_iUnion_null fun q ↦ measure_iUnion_null (hSB_null q)))))))
  refine ⟨Badᶜ, hBad_m.compl, by simpa using hBad_null, ?_, ?_, ?_, ?_⟩
  · intro x om hom
    exact hS1_ok x om fun hx ↦ hom (mem_union_left _ (mem_iUnion.mpr ⟨x, hx⟩))
  · intro x y om hom
    exact hS2_ok (x, y) om fun hxy ↦
      hom (mem_union_right _ (mem_union_left _ (mem_iUnion.mpr ⟨(x, y), hxy⟩)))
  · intro q hq x
    refine ⟨⟨UZ ⟨q, hq⟩ x, hUZ_m ⟨q, hq⟩ x, fun om hom ↦ hSZ_ok ⟨q, hq⟩ x om fun h ↦
        hom (mem_union_right _ (mem_union_right _ (mem_union_left _
          (mem_iUnion.mpr ⟨⟨q, hq⟩, mem_iUnion.mpr ⟨x, h⟩⟩))))⟩,
      ⟨UD ⟨q, hq⟩ x, hUD_m ⟨q, hq⟩ x, fun om hom ↦ hSD_ok ⟨q, hq⟩ x om fun h ↦
        hom (mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_left _
          (mem_iUnion.mpr ⟨⟨q, hq⟩, mem_iUnion.mpr ⟨x, h⟩⟩)))))⟩,
      ⟨UM ⟨q, hq⟩ x, hUM_m ⟨q, hq⟩ x, fun om hom ↦ hSM_ok ⟨q, hq⟩ x om fun h ↦
        hom (mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _
          (mem_union_left _ (mem_iUnion.mpr ⟨⟨q, hq⟩, mem_iUnion.mpr ⟨x, h⟩⟩))))))⟩⟩
  · intro q hq x y
    refine ⟨⟨UE ⟨q, hq⟩ (x, y), hUE_m ⟨q, hq⟩ (x, y), fun om hom ↦
        hSE_ok ⟨q, hq⟩ (x, y) om fun h ↦
          hom (mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _
            (mem_union_right _ (mem_union_left _
              (mem_iUnion.mpr ⟨⟨q, hq⟩, mem_iUnion.mpr ⟨(x, y), h⟩⟩)))))))⟩,
      ⟨UB ⟨q, hq⟩ (x, y), hUB_m ⟨q, hq⟩ (x, y), fun om hom ↦
        hSB_ok ⟨q, hq⟩ (x, y) om fun h ↦
          hom (mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _
            (mem_union_right _ (mem_union_right _
              (mem_iUnion.mpr ⟨⟨q, hq⟩, mem_iUnion.mpr ⟨(x, y), h⟩⟩)))))))⟩⟩

/-- **Right-continuous null-augmented càdlàg upgrade** of a microscopic heat semimartingale at
scale `N ≥ 1`: collects all pathwise null exceptions into a single ambient-measurable null set
`Bad = Goodᶜ` and restricts `Z, D, E` to `Good`, producing everywhere-càdlàg processes adapted and
martingale with respect to the right-continuous null-augmented filtration
`𝒢 = (ℱ.ambientNullAugmentation μ).rightCont`. -/
theorem exists_cadlag_upgraded_microscopicHeat {α lam T : ℝ} (hT : 0 < T)
    (N : ℕ) {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℝ mΩ)
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ} {C_D C_xi C_E : ℝ} {R : ℕ}
    (hCxi_nn : 0 ≤ C_xi)
    (h_fd : ∀ x : ℤ,
      (∀ᵐ om ∂μ, IsCadlag (fun τ : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦ Z τ.1 x om)) ∧
      (∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T),
        (∃ U, Measurable[ℱ τ] U ∧ Z τ x =ᵐ[μ] U) ∧
        (∃ U, Measurable[ℱ τ] U ∧ D τ x =ᵐ[μ] U)) ∧
      (∀ᵐ om ∂μ, ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T),
        |D τ x om| ≤ C_D * ((N : ℝ) ^ 2)⁻¹ * |Z τ x om|) ∧
      ∀ᵐ om ∂μ, ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), IntervalIntegrable
        (fun u ↦ (α / 2) * intDiscreteLaplacian (Z u · om) x + D u x om) volume 0 τ)
    (h_mg : let M := microscopicHeatMartingale α Z D
      ∀ x : ℤ,
      (∀ᵐ om ∂μ, IsCadlag (fun τ : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦ M τ.1 x om)) ∧
      (∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), MemLp (M τ x) 2 μ) ∧
      IsAeMartingaleOn μ ℱ 0 ((N : ℝ) ^ 2 * T) (fun τ om ↦ M τ x om) ∧
      ∀ᵐ om ∂μ, ∀ τ ∈ Ioc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ mLeft zLeft : ℝ,
        Tendsto (fun u ↦ M u x om)
          (𝓝[Iio τ ∩ Icc 0 ((N : ℝ) ^ 2 * T)] τ) (𝓝 mLeft) →
        Tendsto (fun u ↦ Z u x om)
          (𝓝[Iio τ ∩ Icc 0 ((N : ℝ) ^ 2 * T)] τ) (𝓝 zLeft) →
        |M τ x om - mLeft| ≤ C_xi * (N : ℝ) ^ (-(1 / 2 : ℝ)) * |zLeft|)
    (h_br : ∀ x y : ℤ,
      ((R : ℤ) < |x - y| → ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ om, E τ x y om = 0) ∧
      (∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∃ U, Measurable[ℱ τ] U ∧ E τ x y =ᵐ[μ] U) ∧
      (∀ᵐ om ∂μ, ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T),
        |E τ x y om| ≤ C_E * (N : ℝ)⁻¹ * |Z τ x om| * |Z τ y om|) ∧
      (∀ᵐ om ∂μ, ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), IntervalIntegrable
        (fun u ↦ microscopicCovDensity lam N Z E u x y om) volume 0 τ) ∧
      IsAeMartingaleOn μ ℱ 0 ((N : ℝ) ^ 2 * T) (microscopicBracketMartingale α lam N Z D E x y)) :
    let T_N : ℝ := (N : ℝ) ^ 2 * T
    let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
    ∃ (Good : Set Ω) (Z' D' : ℝ → ℤ → Ω → ℝ) (E' : ℝ → ℤ → ℤ → Ω → ℝ),
      MeasurableSet Good ∧ μ Goodᶜ = 0 ∧
      (∀ τ x, ∀ om ∈ Good, Z' τ x om = Z τ x om) ∧ (∀ τ x, ∀ om ∉ Good, Z' τ x om = 0) ∧
      (∀ τ x, ∀ om ∈ Good, D' τ x om = D τ x om) ∧ (∀ τ x, ∀ om ∉ Good, D' τ x om = 0) ∧
      (∀ τ x y, ∀ om ∈ Good, E' τ x y om = E τ x y om) ∧
      (∀ τ x y, ∀ om ∉ Good, E' τ x y om = 0) ∧
      (∀ om, ∀ x : ℤ,
        IsCadlag (fun τ : Icc (0 : ℝ) T_N ↦ Z' τ.1 x om) ∧
        IsCadlag (fun τ : Icc (0 : ℝ) T_N ↦ microscopicHeatMartingale α Z' D' τ.1 x om) ∧
        (∀ τ ∈ Icc (0 : ℝ) T_N, |D' τ x om| ≤ C_D * ((N : ℝ) ^ 2)⁻¹ * |Z' τ x om|) ∧
        (∀ τ ∈ Icc (0 : ℝ) T_N, IntervalIntegrable
          (fun u ↦ (α / 2) * intDiscreteLaplacian (Z' u · om) x + D' u x om) volume 0 τ) ∧
        (∀ τ ∈ Ioc (0 : ℝ) T_N, ∀ mLeft zLeft : ℝ,
          Tendsto (fun u ↦ microscopicHeatMartingale α Z' D' u x om)
            (𝓝[Iio τ ∩ Icc 0 T_N] τ) (𝓝 mLeft) →
          Tendsto (fun u ↦ Z' u x om) (𝓝[Iio τ ∩ Icc 0 T_N] τ) (𝓝 zLeft) →
          |microscopicHeatMartingale α Z' D' τ x om - mLeft| ≤
            C_xi * (N : ℝ) ^ (-(1 / 2 : ℝ)) * |zLeft|)) ∧
      (∀ om, ∀ x y : ℤ,
        ((R : ℤ) < |x - y| → ∀ τ ∈ Icc (0 : ℝ) T_N, E' τ x y om = 0) ∧
        (∀ τ ∈ Icc (0 : ℝ) T_N, |E' τ x y om| ≤ C_E * (N : ℝ)⁻¹ * |Z' τ x om| * |Z' τ y om|) ∧
        (∀ τ ∈ Icc (0 : ℝ) T_N, IntervalIntegrable
          (fun u ↦ microscopicCovDensity lam N Z' E' u x y om) volume 0 τ) ∧
        IsCadlag (fun τ : Icc (0 : ℝ) T_N ↦
          microscopicBracketMartingale α lam N Z' D' E' x y τ.1 om)) ∧
      (∀ τ ∈ Icc (0 : ℝ) T_N, ∀ x : ℤ,
        StronglyMeasurable[𝒢 τ] (Z' τ x) ∧
        StronglyMeasurable[𝒢 τ] (microscopicHeatMartingale α Z' D' τ x) ∧
        MemLp (microscopicHeatMartingale α Z' D' τ x) 2 μ) ∧
      (∀ s ∈ Icc (0 : ℝ) T_N, ∀ t ∈ Icc (0 : ℝ) T_N, s ≤ t → ∀ x : ℤ,
        μ[microscopicHeatMartingale α Z' D' t x | 𝒢 s] =ᵐ[μ]
          microscopicHeatMartingale α Z' D' s x) ∧
      (∀ τ ∈ Icc (0 : ℝ) T_N, ∀ x y : ℤ,
        StronglyMeasurable[𝒢 τ] (microscopicBracketMartingale α lam N Z' D' E' x y τ) ∧
        Integrable (microscopicBracketMartingale α lam N Z' D' E' x y τ) μ) ∧
      (∀ s ∈ Icc (0 : ℝ) T_N, ∀ t ∈ Icc (0 : ℝ) T_N, s ≤ t → ∀ x y : ℤ,
        μ[microscopicBracketMartingale α lam N Z' D' E' x y t | 𝒢 s] =ᵐ[μ]
          microscopicBracketMartingale α lam N Z' D' E' x y s) := by
  intro T_N 𝒢
  classical
  obtain ⟨Good, hGood_m, hGood_null, h1, h2, hQ1, hQ2⟩ :=
    exists_good_null_set_for_microscopicHeat hT N ℱ h_fd h_mg h_br
  let Z' : ℝ → ℤ → Ω → ℝ := fun τ x om ↦ if om ∈ Good then Z τ x om else 0
  let D' : ℝ → ℤ → Ω → ℝ := fun τ x om ↦ if om ∈ Good then D τ x om else 0
  let E' : ℝ → ℤ → ℤ → Ω → ℝ := fun τ x y om ↦ if om ∈ Good then E τ x y om else 0
  let M' := microscopicHeatMartingale α Z' D'
  let γ' := microscopicCovDensity lam N Z' E'
  let B' := microscopicBracketMartingale α lam N Z' D' E'
  have hZ'_g : ∀ τ x, ∀ om ∈ Good, Z' τ x om = Z τ x om := fun τ x om hom ↦ ite_eq_left hom
  have hZ'_b : ∀ τ x, ∀ om ∉ Good, Z' τ x om = 0 := fun τ x om hom ↦ ite_eq_right hom
  have hD'_g : ∀ τ x, ∀ om ∈ Good, D' τ x om = D τ x om := fun τ x om hom ↦ ite_eq_left hom
  have hD'_b : ∀ τ x, ∀ om ∉ Good, D' τ x om = 0 := fun τ x om hom ↦ ite_eq_right hom
  have hE'_g : ∀ τ x y, ∀ om ∈ Good, E' τ x y om = E τ x y om := fun τ x y om hom ↦ ite_eq_left hom
  have hE'_b : ∀ τ x y, ∀ om ∉ Good, E' τ x y om = 0 := fun τ x y om hom ↦ ite_eq_right hom
  have hGood_ae : ∀ᵐ om ∂μ, om ∈ Good :=
    ae_iff.mpr (by rw [compl_def] at hGood_null; exact hGood_null)
  have hM'_eq : ∀ om ∈ Good, ∀ τ x, M' τ x om = microscopicHeatMartingale α Z D τ x om := by
    intro om hom τ x
    simp only [M', microscopicHeatMartingale_def, Z', D', ite_eq_left hom, intDiscreteLaplacian_def]
  have hM'_zero : ∀ om ∉ Good, ∀ τ x, M' τ x om = 0 := fun om hom τ x ↦ by
    simp only [M', microscopicHeatMartingale_def, Z', D', ite_eq_right hom,
      intDiscreteLaplacian_def]
    ring_nf
    simp [intervalIntegral.integral_zero]
  have hγ'_eq : ∀ om ∈ Good, ∀ u x y, γ' u x y om = microscopicCovDensity lam N Z E u x y om :=
    fun om hom u x y ↦ by
      simp only [γ', microscopicCovDensity_def, Z', E', ite_eq_left hom]
  have hγ'_zero : ∀ om ∉ Good, ∀ u x y, γ' u x y om = 0 := fun om hom u x y ↦ by
    simp only [γ', microscopicCovDensity_def, Z', E', ite_eq_right hom]
    split_ifs <;> ring
  have hB'_eq : ∀ om ∈ Good, ∀ x y τ,
      B' x y τ om = microscopicBracketMartingale α lam N Z D E x y τ om := fun om hom x y τ ↦ by
    simp only [B', microscopicBracketMartingale_def]
    change M' τ x om * M' τ y om - ∫ u in (0 : ℝ)..τ, γ' u x y om = _
    rw [hM'_eq om hom τ x, hM'_eq om hom τ y]
    congr 1
    exact intervalIntegral.integral_congr fun u _ ↦ hγ'_eq om hom u x y
  have hB'_zero : ∀ om ∉ Good, ∀ x y τ, B' x y τ om = 0 := fun om hom x y τ ↦ by
    simp only [B', microscopicBracketMartingale_def]
    change M' τ x om * M' τ y om - ∫ u in (0 : ℝ)..τ, γ' u x y om = 0
    rw [hM'_zero om hom τ x, hM'_zero om hom τ y,
      intervalIntegral.integral_congr fun u _ ↦ hγ'_zero om hom u x y,
      intervalIntegral.integral_zero]
    ring
  have hZ'_cad : ∀ om x, IsCadlag (fun τ : Icc (0 : ℝ) T_N ↦ Z' τ.1 x om) := fun om x ↦ by
    by_cases hom : om ∈ Good
    · convert (h1 x om hom).1 using 1; ext τ; exact hZ'_g τ.1 x om hom
    · convert IsCadlag.const (c := (0 : ℝ)) using 1; ext τ; exact hZ'_b τ.1 x om hom
  have hM'_cad : ∀ om x, IsCadlag (fun τ : Icc (0 : ℝ) T_N ↦ M' τ.1 x om) := fun om x ↦ by
    by_cases hom : om ∈ Good
    · convert (h1 x om hom).2.1 using 1; ext τ; exact hM'_eq om hom τ.1 x
    · convert IsCadlag.const (c := (0 : ℝ)) using 1; ext τ; exact hM'_zero om hom τ.1 x
  have hγ'_int : ∀ om x y, ∀ τ ∈ Icc (0 : ℝ) T_N,
      IntervalIntegrable (fun u ↦ γ' u x y om) volume 0 τ := fun om x y τ hτ ↦ by
    by_cases hom : om ∈ Good
    · exact ((h2 x y om hom).2 τ hτ).congr (fun u _ ↦ (hγ'_eq om hom u x y).symm)
    · exact (IntervalIntegrable.zero).congr (fun u _ ↦ (hγ'_zero om hom u x y).symm)
  have hB'_cad : ∀ om x y, IsCadlag (fun τ : Icc (0 : ℝ) T_N ↦ B' x y τ.1 om) := fun om x y ↦ by
    have hTN_nn : 0 ≤ T_N := by positivity
    have hint_TN := hγ'_int om x y T_N ⟨hTN_nn, le_rfl⟩
    have hcont : Continuous (fun τ : Icc (0 : ℝ) T_N ↦ ∫ u in (0 : ℝ)..τ.1, γ' u x y om) := by
      have hc := intervalIntegral.continuousOn_primitive_interval' hint_TN
        (left_mem_uIcc (a := (0 : ℝ)) (b := T_N))
      rw [uIcc_of_le hTN_nn] at hc
      exact continuousOn_iff_continuous_domRestrict.mp hc
    have hcongr : (fun τ : Icc (0 : ℝ) T_N ↦ B' x y τ.1 om) =
        (fun τ ↦ M' τ.1 x om * M' τ.1 y om) -
          (fun τ ↦ ∫ u in (0 : ℝ)..τ.1, γ' u x y om) := by
      ext τ; rfl
    rw [hcongr]
    exact ((hM'_cad om x).mul (hM'_cad om y)).sub hcont.isCadlag
  have hGood_𝒢 : ∀ τ, MeasurableSet[𝒢 τ] Good := fun τ ↦ by
    rw [← compl_compl Good]
    exact (ℱ.ambientNullAugmentation μ).le_rightCont τ _
      ((ℱ.measurableSet_ambientNullAugmentation_of_null μ τ hGood_m.compl hGood_null).compl)
  have h_lift_Q : ∀ q ∈ (range ((↑) : ℚ → ℝ) ∩ Icc 0 T_N) ∪ {0, T_N},
      ∀ f : Ω → ℝ, (∃ U, Measurable[ℱ q] U ∧ ∀ om ∈ Good, f om = U om) →
      (∀ om ∉ Good, f om = 0) → Measurable[𝒢 q] f := fun q _ f ⟨U, hU_m, hU_eq⟩ hf0 ↦ by
    have hf_eq : f = Good.indicator U := by
      ext om; by_cases hom : om ∈ Good
      · rw [indicator_of_mem hom, hU_eq om hom]
      · rw [indicator_of_notMem hom, hf0 om hom]
    rw [hf_eq]
    have hU_𝒢 : Measurable[𝒢 q] U :=
      hU_m.mono ((ℱ.le_ambientNullAugmentation μ q).trans
        ((ℱ.ambientNullAugmentation μ).le_rightCont q)) le_rfl
    exact hU_𝒢.indicator (hGood_𝒢 q)
  have hZ'_sm : ∀ τ ∈ Icc (0 : ℝ) T_N, ∀ x : ℤ, StronglyMeasurable[𝒢 τ] (Z' τ x) := by
    intro τ hτ x
    refine (measurable_of_rightContinuous_dense (ℋ := ℱ.ambientNullAugmentation μ)
      (a := 0) (b := T_N) (f := fun t om ↦ Z' t x om) (fun q hq ↦ ?_)
      (fun om ↦ hZ'_cad om x) τ hτ).stronglyMeasurable
    obtain ⟨U, hU_m, hU_eq⟩ := (hQ1 q hq x).1
    exact h_lift_Q q hq (Z' q x) ⟨U, hU_m, fun om hom ↦ (hZ'_g q x om hom).trans (hU_eq om hom)⟩
      (hZ'_b q x)
  have hM'_sm : ∀ τ ∈ Icc (0 : ℝ) T_N, ∀ x : ℤ, StronglyMeasurable[𝒢 τ] (M' τ x) := by
    intro τ hτ x
    refine (measurable_of_rightContinuous_dense (ℋ := ℱ.ambientNullAugmentation μ)
      (a := 0) (b := T_N) (f := fun t om ↦ M' t x om) (fun q hq ↦ ?_)
      (fun om ↦ hM'_cad om x) τ hτ).stronglyMeasurable
    obtain ⟨U, hU_m, hU_eq⟩ := (hQ1 q hq x).2.2
    exact h_lift_Q q hq (M' q x) ⟨U, hU_m, fun om hom ↦ (hM'_eq om hom q x).trans (hU_eq om hom)⟩
      (fun om hom ↦ hM'_zero om hom q x)
  have hB'_sm : ∀ τ ∈ Icc (0 : ℝ) T_N, ∀ x y : ℤ, StronglyMeasurable[𝒢 τ] (B' x y τ) := by
    intro τ hτ x y
    refine (measurable_of_rightContinuous_dense (ℋ := ℱ.ambientNullAugmentation μ)
      (a := 0) (b := T_N) (f := fun t om ↦ B' x y t om) (fun q hq ↦ ?_)
      (fun om ↦ hB'_cad om x y) τ hτ).stronglyMeasurable
    obtain ⟨U, hU_m, hU_eq⟩ := (hQ2 q hq x y).2
    exact h_lift_Q q hq (B' x y q)
      ⟨U, hU_m, fun om hom ↦ (hB'_eq om hom x y q).trans (hU_eq om hom)⟩
      (fun om hom ↦ hB'_zero om hom x y q)
  have hM'_lp2 : ∀ τ ∈ Icc (0 : ℝ) T_N, ∀ x : ℤ, MemLp (M' τ x) 2 μ := fun τ hτ x ↦
    ((h_mg x).2.1 τ hτ).ae_eq (hGood_ae.mono fun om hom ↦ (hM'_eq om hom τ x).symm)
  have hM'_int : ∀ τ ∈ Icc (0 : ℝ) T_N, ∀ x : ℤ, Integrable (M' τ x) μ := fun τ hτ x ↦
    (hM'_lp2 τ hτ x).integrable one_le_two
  have hB'_int : ∀ τ ∈ Icc (0 : ℝ) T_N, ∀ x y : ℤ, Integrable (B' x y τ) μ := fun τ hτ x y ↦
    ((h_br x y).2.2.2.2.1 τ hτ).congr (hGood_ae.mono fun om hom ↦ (hB'_eq om hom x y τ).symm)
  refine ⟨Good, Z', D', E', hGood_m, hGood_null, hZ'_g, hZ'_b, hD'_g, hD'_b, hE'_g, hE'_b,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro om x
    refine ⟨hZ'_cad om x, hM'_cad om x, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_,
      fun τ hτ mLeft zLeft hmL hzL ↦ ?_⟩
    · by_cases hom : om ∈ Good
      · rw [hD'_g τ x om hom, hZ'_g τ x om hom]; exact (h1 x om hom).2.2.1 τ hτ
      · rw [hD'_b τ x om hom, hZ'_b τ x om hom, abs_zero, mul_zero]
    · by_cases hom : om ∈ Good
      · refine ((h1 x om hom).2.2.2.1 τ hτ).congr fun u _ ↦ ?_
        simp only [Z', D', ite_eq_left hom, intDiscreteLaplacian_def]
      · refine IntervalIntegrable.zero.congr fun u _ ↦ ?_
        simp only [Pi.zero_apply, Z', D', ite_eq_right hom, intDiscreteLaplacian_def]
        ring
    · by_cases hom : om ∈ Good
      · have hmL' : Tendsto (fun u ↦ microscopicHeatMartingale α Z D u x om)
            (𝓝[Iio τ ∩ Icc 0 T_N] τ) (𝓝 mLeft) :=
          hmL.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ hM'_eq om hom u x)
        have hzL' : Tendsto (fun u ↦ Z u x om) (𝓝[Iio τ ∩ Icc 0 T_N] τ) (𝓝 zLeft) :=
          hzL.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ hZ'_g u x om hom)
        change |M' τ x om - mLeft| ≤ _
        rw [hM'_eq om hom τ x]
        exact (h1 x om hom).2.2.2.2 τ hτ mLeft zLeft hmL' hzL'
      · have _ := DiscreteHeat.nhdsWithin_Iio_inter_Icc_neBot hτ
        have hm0 : mLeft = 0 := tendsto_nhds_unique hmL
          (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u _ ↦
            (hM'_zero om hom u x).symm))
        change |M' τ x om - mLeft| ≤ _
        rw [hM'_zero om hom τ x, hm0, sub_zero, abs_zero]
        positivity
  · intro om x y
    refine ⟨fun hR τ hτ ↦ ?_, fun τ hτ ↦ ?_, fun τ hτ ↦ hγ'_int om x y τ hτ, hB'_cad om x y⟩
    · by_cases hom : om ∈ Good
      · rw [hE'_g τ x y om hom]; exact (h_br x y).1 hR τ hτ om
      · exact hE'_b τ x y om hom
    · by_cases hom : om ∈ Good
      · rw [hE'_g τ x y om hom, hZ'_g τ x om hom, hZ'_g τ y om hom]
        exact (h2 x y om hom).1 τ hτ
      · simp only [hE'_b τ x y om hom, hZ'_b τ x om hom, hZ'_b τ y om hom,
          abs_zero, mul_zero, le_rfl]
  · exact fun τ hτ x ↦ ⟨hZ'_sm τ hτ x, hM'_sm τ hτ x, hM'_lp2 τ hτ x⟩
  · intro s hs t ht hst x
    refine condExp_rightCont_ambientNullAugmentation_of_cadlag ℱ (a := 0) (b := T_N)
      (fun u hu ↦ hM'_int u hu x) (fun u hu ↦ hM'_sm u hu x)
      (fun u hu v hv huv ↦ ?_) (fun om ↦ hM'_cad om x) s hs t ht hst
    have hu_eq : microscopicHeatMartingale α Z D u x =ᵐ[μ] M' u x :=
      hGood_ae.mono fun om hom ↦ (hM'_eq om hom u x).symm
    have hv_eq : M' v x =ᵐ[μ] microscopicHeatMartingale α Z D v x :=
      hGood_ae.mono fun om hom ↦ hM'_eq om hom v x
    exact (condExp_congr_ae hv_eq).trans (((h_mg x).2.2.1.2.2 u hu v hv huv).trans hu_eq)
  · exact fun τ hτ x y ↦ ⟨hB'_sm τ hτ x y, hB'_int τ hτ x y⟩
  · intro s hs t ht hst x y
    refine condExp_rightCont_ambientNullAugmentation_of_cadlag ℱ (a := 0) (b := T_N)
      (fun u hu ↦ hB'_int u hu x y) (fun u hu ↦ hB'_sm u hu x y)
      (fun u hu v hv huv ↦ ?_) (fun om ↦ hB'_cad om x y) s hs t ht hst
    have hu_eq : microscopicBracketMartingale α lam N Z D E x y u =ᵐ[μ] B' x y u :=
      hGood_ae.mono fun om hom ↦ (hB'_eq om hom x y u).symm
    have hv_eq : B' x y v =ᵐ[μ] microscopicBracketMartingale α lam N Z D E x y v :=
      hGood_ae.mono fun om hom ↦ hB'_eq om hom x y v
    exact (condExp_congr_ae hv_eq).trans (((h_br x y).2.2.2.2.2.2 u hu v hv huv).trans hu_eq)

/-- **Shifted stopped-bracket martingale property** on `[a, b] ⊆ [0, T_N]`: shifting a càdlàg
`𝒢`-martingale `M` by `M a` and integrating covariation density `γ` from `a` yields an adapted
càdlàg `L¹` bracket martingale `B_shift`, which stays a martingale under optional stopping at any
`[a, b]`-valued `𝒢`-stopping time `σ`. -/
theorem stopped_bracket_martingale_of_upgraded {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : Filtration ℝ mΩ} {a b T_N : ℝ} (hab : a ≤ b) (ha : a ∈ Icc (0 : ℝ) T_N)
    (hb : b ∈ Icc (0 : ℝ) T_N) {M : ℝ → ℤ → Ω → ℝ} {γ : ℝ → ℤ → ℤ → Ω → ℝ}
    {B : ℤ → ℤ → ℝ → Ω → ℝ}
    (hB_def : ∀ x y τ om, B x y τ om = M τ x om * M τ y om - ∫ u in (0 : ℝ)..τ, γ u x y om)
    (hM_sm : ∀ τ ∈ Icc (0 : ℝ) T_N, ∀ x : ℤ, StronglyMeasurable[𝒢 τ] (M τ x))
    (hM_lp2 : ∀ τ ∈ Icc (0 : ℝ) T_N, ∀ x : ℤ, MemLp (M τ x) 2 μ)
    (hM_mg : ∀ s ∈ Icc (0 : ℝ) T_N, ∀ t ∈ Icc (0 : ℝ) T_N, s ≤ t → ∀ x : ℤ,
      μ[M t x | 𝒢 s] =ᵐ[μ] M s x)
    (hM_cad : ∀ om, ∀ x : ℤ, IsCadlag (fun τ : Icc (0 : ℝ) T_N ↦ M τ.1 x om))
    (hγ_int : ∀ om, ∀ x y : ℤ, ∀ τ ∈ Icc (0 : ℝ) T_N,
      IntervalIntegrable (fun u ↦ γ u x y om) volume 0 τ)
    (hB_sm : ∀ τ ∈ Icc (0 : ℝ) T_N, ∀ x y : ℤ, StronglyMeasurable[𝒢 τ] (B x y τ))
    (hB_int : ∀ τ ∈ Icc (0 : ℝ) T_N, ∀ x y : ℤ, Integrable (B x y τ) μ)
    (hB_mg : ∀ s ∈ Icc (0 : ℝ) T_N, ∀ t ∈ Icc (0 : ℝ) T_N, s ≤ t → ∀ x y : ℤ,
      μ[B x y t | 𝒢 s] =ᵐ[μ] B x y s)
    (hB_cad : ∀ om, ∀ x y : ℤ, IsCadlag (fun τ : Icc (0 : ℝ) T_N ↦ B x y τ.1 om))
    {σ : Ω → ℝ} (hσ_mem : ∀ ω, σ ω ∈ Icc a b)
    (hσ_st : IsStoppingTime 𝒢 (fun ω ↦ (σ ω : WithTop ℝ))) :
    let M_shift : ℝ → ℤ → Ω → ℝ := fun τ x ω ↦ M τ x ω - M a x ω
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ x y : ℤ,
      μ[fun ω ↦ M_shift (min t (σ ω)) x ω * M_shift (min t (σ ω)) y ω -
        ∫ u in a..min t (σ ω), γ u x y ω | 𝒢 s] =ᵐ[μ]
      fun ω ↦ M_shift (min s (σ ω)) x ω * M_shift (min s (σ ω)) y ω -
        ∫ u in a..min s (σ ω), γ u x y ω := by
  intro M_shift s hs t ht hst x y
  have hIcc_sub : Icc a b ⊆ Icc (0 : ℝ) T_N := Icc_subset_Icc ha.1 hb.2
  let B_shift : ℝ → Ω → ℝ := fun τ ω ↦
    (B x y τ ω - B x y a ω) - M a x ω * (M τ y ω - M a y ω) - M a y ω * (M τ x ω - M a x ω)
  have hB_shift_eq : ∀ τ ∈ Icc a b, ∀ ω, B_shift τ ω =
      M_shift τ x ω * M_shift τ y ω - ∫ u in a..τ, γ u x y ω := fun τ hτ ω ↦ by
    have hsplit : (∫ u in (0 : ℝ)..a, γ u x y ω) + (∫ u in a..τ, γ u x y ω) =
        ∫ u in (0 : ℝ)..τ, γ u x y ω :=
      intervalIntegral.integral_add_adjacent_intervals
        (hγ_int ω x y a ha) ((hγ_int ω x y τ (hIcc_sub hτ)).mono_set (by
          rw [uIcc_of_le (ha.1.trans hτ.1), uIcc_of_le hτ.1]; exact Icc_subset_Icc ha.1 le_rfl))
    dsimp only [B_shift, M_shift]
    rw [hB_def x y τ ω, hB_def x y a ω]
    linarith [hsplit]
  have hB_shift_sm : ∀ τ ∈ Icc a b, StronglyMeasurable[𝒢 τ] (B_shift τ) := fun τ hτ ↦ by
    have hle : 𝒢 a ≤ 𝒢 τ := 𝒢.mono hτ.1
    exact (((hB_sm τ (hIcc_sub hτ) x y).sub ((hB_sm a ha x y).mono hle)).sub
      (((hM_sm a ha x).mono hle).mul ((hM_sm τ (hIcc_sub hτ) y).sub ((hM_sm a ha y).mono hle)))).sub
      (((hM_sm a ha y).mono hle).mul ((hM_sm τ (hIcc_sub hτ) x).sub ((hM_sm a ha x).mono hle)))
  have hprod_int : ∀ τ ∈ Icc a b, ∀ z₁ z₂ : ℤ, Integrable (fun ω ↦ M a z₁ ω * M τ z₂ ω) μ :=
    fun τ hτ z₁ z₂ ↦ (hM_lp2 a ha z₁).integrable_mul (hM_lp2 τ (hIcc_sub hτ) z₂)
  have hB_shift_int : ∀ τ ∈ Icc a b, Integrable (B_shift τ) μ := fun τ hτ ↦ by
    have heq : B_shift τ = fun ω ↦ (B x y τ ω - B x y a ω) -
        (M a x ω * M τ y ω - M a x ω * M a y ω) - (M a y ω * M τ x ω - M a y ω * M a x ω) := by
      ext ω; dsimp only [B_shift]; ring
    rw [heq]
    exact (((hB_int τ (hIcc_sub hτ) x y).sub (hB_int a ha x y)).sub
      ((hprod_int τ hτ x y).sub (hprod_int a ⟨le_rfl, hab⟩ x y))).sub
      ((hprod_int τ hτ y x).sub (hprod_int a ⟨le_rfl, hab⟩ y x))
  have hB_shift_cad : ∀ ω, IsCadlag (fun τ : Icc a b ↦ B_shift τ.1 ω) := fun ω ↦ by
    let incl : Icc a b → Icc (0 : ℝ) T_N := fun τ ↦ ⟨τ.1, hIcc_sub τ.2⟩
    have h_incl : Continuous incl := continuous_subtype_val.subtype_mk _
    have hB_r : IsCadlag (fun τ : Icc a b ↦ B x y τ.1 ω) :=
      { isRightContinuous := fun u ↦
          ((hB_cad ω x y).isRightContinuous (incl u)).comp h_incl.continuousWithinAt
            (fun _ hv ↦ hv)
        tendsto_nhdsLT := fun u ↦ by
          obtain ⟨l, hl⟩ := (hB_cad ω x y).tendsto_nhdsLT (incl u)
          exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr
            ⟨h_incl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
              eventually_nhdsWithin_of_forall fun _ hv ↦ hv⟩)⟩ }
    have hM_r : ∀ z : ℤ, IsCadlag (fun τ : Icc a b ↦ M τ.1 z ω) := fun z ↦
      { isRightContinuous := fun u ↦
          ((hM_cad ω z).isRightContinuous (incl u)).comp h_incl.continuousWithinAt
            (fun _ hv ↦ hv)
        tendsto_nhdsLT := fun u ↦ by
          obtain ⟨l, hl⟩ := (hM_cad ω z).tendsto_nhdsLT (incl u)
          exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr
            ⟨h_incl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
              eventually_nhdsWithin_of_forall fun _ hv ↦ hv⟩)⟩ }
    exact ((hB_r.sub IsCadlag.const).sub ((IsCadlag.const).mul ((hM_r y).sub IsCadlag.const))).sub
      ((IsCadlag.const).mul ((hM_r x).sub IsCadlag.const))
  have hB_shift_mg : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      μ[B_shift v | 𝒢 u] =ᵐ[μ] B_shift u := fun u hu v hv huv ↦ by
    have hle : 𝒢 a ≤ 𝒢 u := 𝒢.mono hu.1
    have hmul_mg : ∀ z₁ z₂ : ℤ,
        μ[fun ω ↦ M a z₁ ω * (M v z₂ ω - M a z₂ ω) | 𝒢 u] =ᵐ[μ]
          fun ω ↦ M a z₁ ω * (M u z₂ ω - M a z₂ ω) := fun z₁ z₂ ↦ by
      have hsub_int : Integrable (fun ω ↦ M v z₂ ω - M a z₂ ω) μ :=
        ((hM_lp2 v (hIcc_sub hv) z₂).integrable one_le_two).sub
          ((hM_lp2 a ha z₂).integrable one_le_two)
      have hprod_int' : Integrable (fun ω ↦ M a z₁ ω * (M v z₂ ω - M a z₂ ω)) μ :=
        (hM_lp2 a ha z₁).integrable_mul
          ((hM_lp2 v (hIcc_sub hv) z₂).sub (hM_lp2 a ha z₂))
      have hpull := condExp_mul_of_stronglyMeasurable_left ((hM_sm a ha z₁).mono hle)
        hprod_int' hsub_int
      have hce_diff : μ[fun ω ↦ M v z₂ ω - M a z₂ ω | 𝒢 u] =ᵐ[μ]
          fun ω ↦ M u z₂ ω - M a z₂ ω := by
        have hlin := condExp_sub ((hM_lp2 v (hIcc_sub hv) z₂).integrable one_le_two)
          ((hM_lp2 a ha z₂).integrable one_le_two) (𝒢 u)
        have hself : μ[M a z₂ | 𝒢 u] = M a z₂ :=
          condExp_of_stronglyMeasurable (𝒢.le u) ((hM_sm a ha z₂).mono hle)
            ((hM_lp2 a ha z₂).integrable one_le_two)
        filter_upwards [hlin, hM_mg u (hIcc_sub hu) v (hIcc_sub hv) huv z₂] with ω h1 h2
        have h1' : μ[fun ω ↦ M v z₂ ω - M a z₂ ω | 𝒢 u] ω =
            μ[M v z₂ | 𝒢 u] ω - μ[M a z₂ | 𝒢 u] ω := h1
        rw [h1', h2, hself]
      refine hpull.trans (hce_diff.mono fun ω hω ↦ ?_)
      change M a z₁ ω * μ[fun ω ↦ M v z₂ ω - M a z₂ ω | 𝒢 u] ω = _
      rw [hω]
    have hB_diff_mg : μ[fun ω ↦ B x y v ω - B x y a ω | 𝒢 u] =ᵐ[μ]
        fun ω ↦ B x y u ω - B x y a ω := by
      have hlin := condExp_sub (hB_int v (hIcc_sub hv) x y) (hB_int a ha x y) (𝒢 u)
      have hself : μ[B x y a | 𝒢 u] = B x y a :=
        condExp_of_stronglyMeasurable (𝒢.le u) ((hB_sm a ha x y).mono hle) (hB_int a ha x y)
      filter_upwards [hlin, hB_mg u (hIcc_sub hu) v (hIcc_sub hv) huv x y] with ω h1 h2
      have h1' : μ[fun ω ↦ B x y v ω - B x y a ω | 𝒢 u] ω =
          μ[B x y v | 𝒢 u] ω - μ[B x y a | 𝒢 u] ω := h1
      rw [h1', h2, hself]
    have h1 := condExp_sub ((hB_int v (hIcc_sub hv) x y).sub (hB_int a ha x y) |>.sub
      ((hM_lp2 a ha x).integrable_mul ((hM_lp2 v (hIcc_sub hv) y).sub (hM_lp2 a ha y))))
      ((hM_lp2 a ha y).integrable_mul ((hM_lp2 v (hIcc_sub hv) x).sub (hM_lp2 a ha x))) (𝒢 u)
    have h2 := condExp_sub ((hB_int v (hIcc_sub hv) x y).sub (hB_int a ha x y))
      ((hM_lp2 a ha x).integrable_mul ((hM_lp2 v (hIcc_sub hv) y).sub (hM_lp2 a ha y))) (𝒢 u)
    filter_upwards [h1, h2, hB_diff_mg, hmul_mg x y, hmul_mg y x] with ω h1ω h2ω hBω hm1ω hm2ω
    have h1ω' : μ[B_shift v | 𝒢 u] ω =
        μ[fun ω ↦ (B x y v ω - B x y a ω) - M a x ω * (M v y ω - M a y ω) | 𝒢 u] ω -
          μ[fun ω ↦ M a y ω * (M v x ω - M a x ω) | 𝒢 u] ω := h1ω
    have h2ω' : μ[fun ω ↦ (B x y v ω - B x y a ω) - M a x ω * (M v y ω - M a y ω) | 𝒢 u] ω =
        μ[fun ω ↦ B x y v ω - B x y a ω | 𝒢 u] ω -
          μ[fun ω ↦ M a x ω * (M v y ω - M a y ω) | 𝒢 u] ω := h2ω
    dsimp only [B_shift]
    rw [h1ω', h2ω', hBω, hm1ω, hm2ω]
  obtain ⟨_, _, hstopped, _⟩ :=
    DiscreteHeat.martingaleOn_stopped_of_rightContinuous_memLp hab le_rfl
      hB_shift_sm (memLp_one_iff_integrable.mpr (hB_shift_int b ⟨hab, le_rfl⟩)) hB_shift_mg
      (.of_forall fun ω τ hτ ↦ continuousWithinAt_Ici_of_isCadlag_local (hB_shift_cad ω) hτ)
      hσ_mem hσ_st
  have ht_eq : (fun ω ↦ B_shift (min t (σ ω)) ω) =
      fun ω ↦ M_shift (min t (σ ω)) x ω * M_shift (min t (σ ω)) y ω -
        ∫ u in a..min t (σ ω), γ u x y ω := by
    ext ω
    exact hB_shift_eq (min t (σ ω)) ⟨le_min ht.1 (hσ_mem ω).1, (min_le_left _ _).trans ht.2⟩ ω
  have hs_eq : (fun ω ↦ B_shift (min s (σ ω)) ω) =
      fun ω ↦ M_shift (min s (σ ω)) x ω * M_shift (min s (σ ω)) y ω -
        ∫ u in a..min s (σ ω), γ u x y ω := by
    ext ω
    exact hB_shift_eq (min s (σ ω)) ⟨le_min hs.1 (hσ_mem ω).1, (min_le_left _ _).trans hs.2⟩ ω
  rw [← ht_eq, ← hs_eq]
  exact hstopped s hs t ht hst

end CadlagUpgrade

/-- `microscopicBracketMartingale` vanishes for the zero field, drift, and error. -/
@[simp] lemma microscopicBracketMartingale_zero {Ω : Type*} (α lam : ℝ) (N : ℕ)
    (x y : ℤ) (τ : ℝ) (om : Ω) :
    microscopicBracketMartingale (Ω := Ω) α lam N 0 0 0 x y τ om = 0 := by
  simp [microscopicBracketMartingale_def]

end ProbabilityTheory.MicroscopicLimit
