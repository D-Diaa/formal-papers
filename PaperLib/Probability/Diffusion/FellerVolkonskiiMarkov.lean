/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.FellerVolkonskiiClock

import PaperLib.Probability.BrownianMotion.StrongMarkov
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Markov and Feller Continuous-Path Law Properties of the Volkonskii Time Change

Building on `PaperLib.Probability.Diffusion.FellerVolkonskiiClock`, this module proves that for
every strictly increasing speed Stieltjes function `v : StieltjesFunction ℝ`, the Volkonskii
time-changed path-law family `volkonskiiLaw v` is both a Markov continuous-path law family and a
Feller continuous-path law family on `ℝ` under standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.isMarkovPathLawFamily_volkonskiiLaw`: Markov path-law property of
  `volkonskiiLaw v` via the strong Markov property of coordinate Wiener motion on `augFiltration`
  and pathwise uniqueness of jointly continuous Brownian local time.
* `PaperLib.ProbabilityTheory.isFellerPathLawFamily_volkonskiiLaw`: weak continuity of
  `x ↦ volkonskiiLaw v x` in `C_b(C(ℝ≥0, ℝ))` via monotone-inverse compact uniform convergence.

## References

* [V. A. Volkonskii, *Random substitution of time in strong Markov processes*][volkonskii1958]
  (1958), Theory Probab. Appl. **3**, 310–326, doi:10.1137/1103025.
* [K. Itô, H. P. McKean Jr., *Diffusion Processes and their Sample Paths*][itomckean1965] (1965),
  Grundlehren der mathematischen Wissenschaften **125**, Springer, Ch. 5,
  ISBN 978-3-540-60629-1.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Springer,
  Theorem 33.9, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.

## Tags

Feller diffusion, Volkonskii time change, strong Markov property, Brownian local time, Feller
property
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open _root_.ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Strong Markov local-time shift and `isMarkovPathLawFamily_volkonskiiLaw` -/

section MarkovProperty

private lemma ext_measure_nnreal_of_Iic {μ ν : Measure ℝ≥0}
    (hfin : ∀ t : ℝ≥0, μ (Iic t) < ⊤) (heq : ∀ t : ℝ≥0, μ (Iic t) = ν (Iic t)) :
    μ = ν :=
  Measure.ext_of_generateFrom_of_iUnion (range (Iic : ℝ≥0 → Set ℝ≥0))
    (fun n : ℕ ↦ Iic (n : ℝ≥0))
    (by rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Iic])
    (by rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ _; exact ⟨min r₁ r₂, by ext x; simp⟩)
    (by ext s; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]; exact exists_nat_ge s)
    (fun n ↦ ⟨(n : ℝ≥0), rfl⟩)
    (fun n ↦ (hfin n).ne)
    (by rintro _ ⟨r, rfl⟩; exact heq r)

private lemma stieltjes_restrict_Ioc_eq_Icc (f : StieltjesFunction ℝ≥0) (t : ℝ≥0) :
    f.measure.restrict (Ioc 0 t) = f.measure.restrict (Icc 0 t) := by
  have hzero : f.measure ({0} : Set ℝ≥0) = 0 := by
    have hbot : IsBot (0 : ℝ≥0) := isBot_bot
    rw [StieltjesFunction.measure_singleton, leftLim_eq_of_isBot hbot, sub_self,
      ENNReal.ofReal_zero]
  have hdiff : Icc (0 : ℝ≥0) t \ Ioc 0 t ⊆ {0} := fun s hs ↦ by
    simp only [Set.mem_sdiff, mem_Icc, mem_Ioc, not_and, not_le, mem_singleton_iff] at hs ⊢
    rcases eq_or_lt_of_le hs.1.1 with h0 | hpos
    · exact h0.symm
    · exact absurd hs.1.2 (not_le.mpr (hs.2 hpos))
  have hdiff' : Ioc (0 : ℝ≥0) t \ Icc 0 t = ∅ := Set.sdiff_eq_empty.mpr Ioc_subset_Icc_self
  exact Measure.restrict_congr_set (ae_eq_set.mpr
    ⟨by rw [hdiff']; exact measure_empty, measure_mono_null hdiff hzero⟩)

private noncomputable def shiftStieltjesNNReal (f : StieltjesFunction ℝ≥0) (τ₀ : ℝ≥0) :
    StieltjesFunction ℝ≥0 where
  toFun u := f (u + τ₀) - f τ₀
  mono' _ _ hu := sub_le_sub_right (f.mono (add_le_add hu le_rfl)) _
  right_continuous' u :=
    (ContinuousWithinAt.comp (f := fun z : ℝ≥0 ↦ z + τ₀) (x := u)
      (f.right_continuous (u + τ₀))
      (continuous_id.add (continuous_const (y := τ₀))).continuousWithinAt
      fun _ hz ↦ add_le_add hz le_rfl).sub continuousWithinAt_const

private lemma map_add_shiftStieltjesNNReal_restrict (f : StieltjesFunction ℝ≥0) (τ₀ t : ℝ≥0) :
    ((shiftStieltjesNNReal f τ₀).measure.restrict (Ioc 0 t)).map (· + τ₀) =
      f.measure.restrict (Ioc τ₀ (t + τ₀)) := by
  have hm : Measurable (fun u : ℝ≥0 ↦ u + τ₀) := (continuous_id.add continuous_const).measurable
  refine ext_measure_nnreal_of_Iic (fun r ↦ ?_) fun r ↦ ?_
  · rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply (hm measurableSet_Iic)]
    refine lt_of_le_of_lt (measure_mono inter_subset_right) ?_
    rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_lt_top
  · rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply (hm measurableSet_Iic),
      Measure.restrict_apply measurableSet_Iic]
    rcases le_or_gt r τ₀ with hr | hr
    · have h1 : (· + τ₀) ⁻¹' Iic r ∩ Ioc 0 t = ∅ := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_empty_iff_false,
          iff_false, not_and]
        intro hle hu0 _
        exact absurd (hr.trans' hle) (not_le_of_gt (lt_add_of_pos_left τ₀ hu0))
      have h2 : Iic r ∩ Ioc τ₀ (t + τ₀) = ∅ := by
        ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
        intro hle hgt _; exact absurd (hle.trans hr) (not_le_of_gt hgt)
      rw [h1, h2, measure_empty, measure_empty]
    · have h1 : (· + τ₀) ⁻¹' Iic r ∩ Ioc 0 t = Ioc 0 (min (r - τ₀) t) := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, le_min_iff,
          le_tsub_iff_right hr.le]
        tauto
      have h2 : Iic r ∩ Ioc τ₀ (t + τ₀) = Ioc τ₀ (min r (t + τ₀)) := by
        ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
      have hmin' : min (r - τ₀) t + τ₀ = min r (t + τ₀) := by
        rcases le_total r (t + τ₀) with h | h
        · rw [min_eq_left (tsub_le_iff_right.mpr h), tsub_add_cancel_of_le hr.le, min_eq_left h]
        · rw [min_eq_right (le_tsub_of_add_le_right h), min_eq_right h]
      rw [h1, h2, StieltjesFunction.measure_Ioc, StieltjesFunction.measure_Ioc]
      simp [shiftStieltjesNNReal, hmin']

private lemma lintegral_Icc_shiftStieltjesNNReal (f : StieltjesFunction ℝ≥0) (τ₀ t : ℝ≥0)
    {h : ℝ≥0 → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ u in Icc 0 t, h u ∂(shiftStieltjesNNReal f τ₀).measure =
      ∫⁻ r in Icc 0 (t + τ₀), (if τ₀ < r then h (r - τ₀) else 0) ∂f.measure := by
  rw [← stieltjes_restrict_Ioc_eq_Icc]
  have hm_fn : Measurable (fun r : ℝ≥0 ↦ if τ₀ < r then h (r - τ₀) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (hh.comp (continuous_id.sub continuous_const).measurable) measurable_const
  have hlhs : ∫⁻ u in Ioc 0 t, h u ∂(shiftStieltjesNNReal f τ₀).measure =
      ∫⁻ r in Ioc τ₀ (t + τ₀), (if τ₀ < r then h (r - τ₀) else 0) ∂f.measure := by
    have hm_add : Measurable (fun x : ℝ≥0 ↦ x + τ₀) :=
      (continuous_id.add (continuous_const (y := τ₀))).measurable
    rw [← map_add_shiftStieltjesNNReal_restrict f τ₀ t, lintegral_map hm_fn hm_add]
    refine setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hgt : τ₀ < u + τ₀ := lt_add_of_pos_left τ₀ hu.1
    simp [hgt, add_tsub_cancel_right]
  rw [hlhs]
  have hset : Ioc τ₀ (t + τ₀) = Ioi τ₀ ∩ Icc 0 (t + τ₀) := by
    ext r; simp only [mem_Ioc, mem_inter_iff, mem_Ioi, mem_Icc, zero_le, true_and]
  rw [hset, ← Measure.restrict_restrict measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun r ↦ ?_
  by_cases hr : τ₀ < r <;> simp [hr]

private lemma measurable_nat_floor_real : Measurable (Nat.floor : ℝ → ℕ) := by
  refine measurable_to_countable' fun m ↦ ?_
  rcases m with _ | m
  · have hset : (Nat.floor : ℝ → ℕ) ⁻¹' {0} = Iio (1 : ℝ) := by
      ext r
      simp only [mem_preimage, mem_singleton_iff, mem_Iio]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · by_contra hge
        exact absurd (Nat.floor_pos.mpr (not_lt.mp hge)) (by omega)
      · rcases lt_or_ge r 0 with hr | hr
        · exact Nat.floor_of_nonpos hr.le
        · exact Nat.floor_eq_zero.mpr h
    rw [hset]; exact measurableSet_Iio
  · have hset : (Nat.floor : ℝ → ℕ) ⁻¹' {m + 1} =
        Ico ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1) := by
      ext r
      simp only [mem_preimage, mem_singleton_iff, mem_Ico]
      refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
      · have hnn : 0 ≤ r := by
          by_contra hneg
          exact Nat.succ_ne_zero m (h.symm.trans (Nat.floor_of_nonpos (not_le.mp hneg).le))
        exact ⟨h ▸ Nat.floor_le hnn, h ▸ Nat.lt_floor_add_one r⟩
      · exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) h1)).mpr ⟨h1, h2⟩
    rw [hset]; exact measurableSet_Ico

/-- Joint Borel measurability of `(ω, y, s) ↦ cleanLocalTime ω y s` on `C(ℝ≥0, ℝ) × ℝ × ℝ≥0`. -/
lemma measurable_cleanLocalTime_triple :
    Measurable (fun q : C(ℝ≥0, ℝ) × ℝ × ℝ≥0 ↦ cleanLocalTime q.1 q.2.1 q.2.2) := by
  let fn (k : ℕ) (q : C(ℝ≥0, ℝ) × ℝ × ℝ≥0) : ℝ :=
    cleanLocalTime q.1 q.2.1 ((⌊(q.2.2 : ℝ) * ((k : ℝ) + 1)⌋₊ : ℝ≥0) / ((k : ℝ≥0) + 1))
  have hfn_meas (k : ℕ) : Measurable (fn k) := by
    let idx : ℝ≥0 → ℕ := fun u ↦ ⌊(u : ℝ) * ((k : ℝ) + 1)⌋₊
    have hidx : Measurable idx := measurable_nat_floor_real.comp
      ((NNReal.continuous_coe.measurable).mul_const _)
    have hpair : Measurable (fun r : ℕ × (C(ℝ≥0, ℝ) × ℝ) ↦
        cleanLocalTime r.2.1 r.2.2 ((r.1 : ℝ≥0) / ((k : ℝ≥0) + 1))) :=
      measurable_from_prod_countable_right fun m : ℕ ↦
        measurable_uncurry_cleanLocalTime ((m : ℝ≥0) / ((k : ℝ≥0) + 1))
    exact hpair.comp ((hidx.comp measurable_snd.snd).prodMk
      (measurable_fst.prodMk measurable_snd.fst))
  refine measurable_of_tendsto_metrizable hfn_meas (tendsto_pi_nhds.mpr fun q ↦ ?_)
  have hseq : Tendsto (fun k : ℕ ↦
      ((⌊(q.2.2 : ℝ) * ((k : ℝ) + 1)⌋₊ : ℝ≥0) / ((k : ℝ≥0) + 1))) atTop (𝓝 q.2.2) := by
    rw [← NNReal.tendsto_coe, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ε⁻¹
    refine ⟨K, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 := Nat.floor_le (mul_nonneg q.2.2.coe_nonneg hk_pos.le)
    have hcoe : (((⌊(q.2.2 : ℝ) * ((k : ℝ) + 1)⌋₊ : ℝ≥0) / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ) =
        (⌊(q.2.2 : ℝ) * ((k : ℝ) + 1)⌋₊ : ℝ) / ((k : ℝ) + 1) := by push_cast; rfl
    rw [hcoe, Real.dist_eq, abs_lt]
    have hd1 : (q.2.2 : ℝ) - ((k : ℝ) + 1)⁻¹ <
        (⌊(q.2.2 : ℝ) * ((k : ℝ) + 1)⌋₊ : ℝ) / ((k : ℝ) + 1) := by
      rw [lt_div_iff₀ hk_pos, sub_mul, inv_mul_cancel₀ hk_pos.ne']
      linarith [Nat.lt_floor_add_one ((q.2.2 : ℝ) * ((k : ℝ) + 1))]
    have hd2 : (⌊(q.2.2 : ℝ) * ((k : ℝ) + 1)⌋₊ : ℝ) / ((k : ℝ) + 1) ≤ (q.2.2 : ℝ) :=
      (div_le_iff₀ hk_pos).mpr h1
    have hinv_lt : ((k : ℝ) + 1)⁻¹ < ε := by
      rw [inv_lt_comm₀ hk_pos hε]
      exact hK.trans_le (by exact_mod_cast hk.trans (Nat.le_succ k))
    exact ⟨by linarith, by linarith⟩
  exact ((continuous_cleanLocalTime_pair q.1).tendsto (q.2.1, q.2.2)).comp
    (tendsto_const_nhds.prodMk_nhds hseq)

private noncomputable def shiftedLocalTime (τ : C(ℝ≥0, ℝ) → WithTop ℝ≥0)
    (ω : C(ℝ≥0, ℝ)) (y : ℝ) : StieltjesFunction ℝ≥0 :=
  @ite _ (ω ∈ wienerBadSet) (Classical.propDecidable _)
    (StieltjesFunction.const ℝ≥0 0)
    (shiftStieltjesNNReal (wienerLocalTime ω (y + ω ((τ ω).untopD 0))) ((τ ω).untopD 0))

private lemma isBrownianLocalTime_shiftedLocalTime {τ : C(ℝ≥0, ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime augFiltration τ) :
    IsBrownianLocalTime canonicalWienerMeasure (shiftedBrownian wienerCoord τ)
      (shiftedLocalTime τ) := by
  have hτ0_meas : Measurable (fun ω ↦ (τ ω).untopD 0) :=
    measurable_untopD_zero.comp hτ.measurable'
  have hWτ_meas : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ ω ((τ ω).untopD 0)) :=
    continuous_eval.measurable.comp (measurable_id.prodMk hτ0_meas)
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hasOccupationDensity_iff]
    filter_upwards [ae_notMem_wienerBadSet] with ω hω g hg t
    have hg_good := goodWienerPath_of_notMem hω
    let τ₀ : ℝ≥0 := (τ ω).untopD 0
    let z₀ : ℝ := ω τ₀
    let G : ℝ≥0 × ℝ → ℝ≥0∞ := fun p ↦ if τ₀ < p.1 then g (p.1 - τ₀, p.2 - z₀) else 0
    have hG : Measurable G :=
      Measurable.ite (measurableSet_lt measurable_const measurable_fst)
        (hg.comp (((continuous_fst.sub continuous_const).measurable).prodMk
          (measurable_snd.sub measurable_const)))
        measurable_const
    have hocc := hg_good.2.2.2.2 G hG (t + τ₀)
    have hlhs : ∫⁻ s in Icc 0 t, g (s, shiftedBrownian wienerCoord τ s ω)
          ∂nnRealIdStieltjes.measure =
        ∫⁻ r in Icc 0 (t + τ₀), G (r, ω r) ∂nnRealIdStieltjes.measure := by
      have hid_eq : shiftStieltjesNNReal nnRealIdStieltjes τ₀ = nnRealIdStieltjes := by
        ext u; simp [shiftStieltjesNNReal, NNReal.coe_add]
      have hm_g1 : Measurable (fun s : ℝ≥0 ↦ g (s, shiftedBrownian wienerCoord τ s ω)) :=
        hg.comp (measurable_id.prodMk
          (((ω.continuous.comp (continuous_id.add continuous_const)).sub
            continuous_const).measurable))
      rw [← hid_eq, lintegral_Icc_shiftStieltjesNNReal nnRealIdStieltjes τ₀ t hm_g1, hid_eq]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : τ₀ < r
      · simp [G, hr, shiftedBrownian_apply, wienerCoord_apply, τ₀, z₀,
          tsub_add_cancel_of_le hr.le]
      · simp [G, hr]
    have hrhs : ∫⁻ y : ℝ, (∫⁻ s in Icc 0 t, g (s, y) ∂(shiftedLocalTime τ ω y).measure) ∂volume =
        ∫⁻ a : ℝ, (∫⁻ r in Icc 0 (t + τ₀), G (r, a) ∂(wienerLocalTime ω a).measure) ∂volume := by
      have hstep_y (y : ℝ) :
          ∫⁻ s in Icc 0 t, g (s, y) ∂(shiftedLocalTime τ ω y).measure =
            ∫⁻ r in Icc 0 (t + τ₀), G (r, y + z₀) ∂(wienerLocalTime ω (y + z₀)).measure := by
        simp only [shiftedLocalTime, hω, ↓reduceIte]
        have hm_g2 : Measurable (fun s : ℝ≥0 ↦ g (s, y)) :=
          hg.comp (measurable_id.prodMk measurable_const)
        change ∫⁻ s in Icc 0 t, g (s, y)
            ∂(shiftStieltjesNNReal (wienerLocalTime ω (y + z₀)) τ₀).measure = _
        rw [lintegral_Icc_shiftStieltjesNNReal (wienerLocalTime ω (y + z₀)) τ₀ t hm_g2]
        exact lintegral_congr fun r ↦ by by_cases hr : τ₀ < r <;> simp [G, hr, add_sub_cancel_right]
      simp_rw [hstep_y]
      exact lintegral_add_right_eq_self
        (fun a : ℝ ↦ ∫⁻ r in Icc 0 (t + τ₀), G (r, a) ∂(wienerLocalTime ω a).measure) z₀
    exact hlhs.trans (hocc.trans hrhs.symm)
  · refine .of_forall fun ω y ↦ ?_
    dsimp [shiftedLocalTime]; split_ifs <;> simp [shiftStieltjesNNReal]
  · filter_upwards [ae_notMem_wienerBadSet] with ω hω
    simp only [shiftedLocalTime, hω, ↓reduceIte, shiftStieltjesNNReal]
    have hc := (goodWienerPath_of_notMem hω).2.2.1
    exact (hc.comp (((continuous_fst.add continuous_const)).prodMk
      (continuous_snd.add continuous_const))).sub
      (hc.comp (((continuous_fst.add continuous_const)).prodMk continuous_const))
  · intro y u
    have heq : (fun ω ↦ shiftedLocalTime τ ω y u) = fun ω ↦
        cleanLocalTime ω (y + ω ((τ ω).untopD 0)) (u + (τ ω).untopD 0) -
          cleanLocalTime ω (y + ω ((τ ω).untopD 0)) ((τ ω).untopD 0) := by
      ext ω; by_cases hω : ω ∈ wienerBadSet <;>
        simp [shiftedLocalTime, cleanLocalTime_def, shiftStieltjesNNReal, hω]
    rw [heq]
    exact (measurable_cleanLocalTime_triple.comp
      (measurable_id.prodMk ((hWτ_meas.const_add y).prodMk (hτ0_meas.const_add u)))).sub
      (measurable_cleanLocalTime_triple.comp
        (measurable_id.prodMk ((hWτ_meas.const_add y).prodMk hτ0_meas)))
  · filter_upwards [ae_notMem_wienerBadSet] with ω hω y u₁ u₂ hu havoid
    simp only [shiftedLocalTime, hω, ↓reduceIte, shiftStieltjesNNReal]
    have hs := (goodWienerPath_of_notMem hω).2.2.2.1 (y + ω ((τ ω).untopD 0))
      (u₁ + (τ ω).untopD 0) (u₂ + (τ ω).untopD 0) (add_le_add hu le_rfl) fun r hr heq ↦ by
        have hsub_mem : r - (τ ω).untopD 0 ∈ Icc u₁ u₂ :=
          ⟨le_tsub_of_add_le_right hr.1, tsub_le_iff_right.mpr hr.2⟩
        refine havoid (r - (τ ω).untopD 0) hsub_mem ?_
        simp only [shiftedBrownian_apply, wienerCoord_apply, tsub_add_cancel_of_le
          (le_trans le_add_self hr.1)]
        linarith
    simp [hs]

private lemma measurable_stopped_eval_augFiltration {τ : C(ℝ≥0, ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime augFiltration τ) (hfin : ∀ᵐ ω ∂canonicalWienerMeasure, τ ω < ⊤) :
    Measurable[hτ.measurableSpace] (fun ω : C(ℝ≥0, ℝ) ↦ ω ((τ ω).untopD 0)) := by
  have hadp := isFilteredPreBrownianReal_augFiltration.adapted.stronglyAdapted
  have hprog : IsStronglyProgressive augFiltration wienerCoord :=
    hadp.isStronglyProgressive_of_continuous fun ω ↦ ω.continuous
  have hsv : Measurable[hτ.measurableSpace] (stoppedValue wienerCoord τ) :=
    measurable_stoppedValue hprog hτ
  have hamb : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ ω ((τ ω).untopD 0)) :=
    continuous_eval.measurable.comp
      (measurable_id.prodMk (measurable_untopD_zero.comp hτ.measurable'))
  refine measurable_stopped_augFiltration_of_ae_eq hτ hamb hsv ?_
  filter_upwards [hfin] with ω hlt
  cases hτw : τ ω with
  | top => exact absurd (hτw ▸ hlt) (lt_irrefl ⊤)
  | coe u => simp only [stoppedValue, wienerCoord_apply, hτw]; rfl

/-- **Markov continuous-path law property of `volkonskiiLaw`**: when `v` is strictly increasing,
`volkonskiiLaw v` is a Markov continuous-path law family on `ℝ`. -/
theorem isMarkovPathLawFamily_volkonskiiLaw {v : StieltjesFunction ℝ} (hv : StrictMono v) :
    IsMarkovPathLawFamily (volkonskiiLaw v) := by
  let P₀ := canonicalWienerMeasure
  have hpath_m (x : ℝ) : Measurable (volkonskiiPath v x) :=
    (measurable_uncurry_volkonskiiPath hv).comp (measurable_const.prodMk measurable_id)
  have hprob (x : ℝ) : IsProbabilityMeasure (volkonskiiLaw v x) :=
    ⟨by rw [volkonskiiLaw_def, Measure.map_apply (hpath_m x) .univ, preimage_univ, measure_univ]⟩
  have hlaw_meas : Measurable (volkonskiiLaw v) := by
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    let E : Set (ℝ × C(ℝ≥0, ℝ)) := (fun p : ℝ × C(ℝ≥0, ℝ) ↦ volkonskiiPath v p.1 p.2) ⁻¹' S
    have hE : MeasurableSet E := (measurable_uncurry_volkonskiiPath hv) hS
    have heq : (fun x : ℝ ↦ volkonskiiLaw v x S) =
        fun x ↦ ∫⁻ ω, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, ω) ∂P₀ := funext fun x ↦ by
      rw [volkonskiiLaw_def, Measure.map_apply (hpath_m x) hS]
      have hind : (fun ω ↦ E.indicator (fun _ : ℝ × C(ℝ≥0, ℝ) ↦ (1 : ℝ≥0∞)) (x, ω)) =
          (Prod.mk x ⁻¹' E).indicator 1 := by
        ext ω; by_cases h : (x, ω) ∈ E <;> simp [h]
      rw [show volkonskiiPath v x ⁻¹' S = Prod.mk x ⁻¹' E from rfl, hind,
        lintegral_indicator_one (hE.preimage measurable_prodMk_left)]
    rw [heq]
    exact ((measurable_const (a := (1 : ℝ≥0∞))).indicator hE).lintegral_prod_right'
  refine IsMarkovPathLawFamily.mk hprob (fun x ↦ ?_) hlaw_meas
    (fun s x G H M₁ M₂ hG hH hG_bdd hH_bdd ↦ ?_)
  · rw [volkonskiiLaw_def, ae_map_iff (hpath_m x).aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)]
    filter_upwards [ae_notMem_wienerBadSet, ae_tendsto_volkonskiiClock_atTop hv x] with ω hω htop
    have hg := goodWienerPath_of_notMem hω
    have hstrict := strictMono_volkonskiiClock hv x ω
    simp [volkonskiiPath_apply_of_tendsto hstrict htop, volkonskiiStoppingTime_zero, hg.1]
  · let τ_s := volkonskiiStoppingTime v x s
    have hτ_s := isStoppingTime_volkonskiiStoppingTime v x s
    have hlt_s := ae_volkonskiiStoppingTime_lt_top hv x s
    have hfin_s : ∀ᵐ ω ∂P₀, τ_s ω ≠ ⊤ := hlt_s.mono fun _ h ↦ h.ne
    let shPath (ω : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
      ⟨fun u ↦ shiftedBrownian wienerCoord τ_s u ω,
        (ω.continuous.comp (continuous_id.add continuous_const)).sub continuous_const⟩
    have hsh_meas : Measurable shPath :=
      (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun u _ ↦
        measurable_shiftedBrownian (fun r ↦ ContinuousMap.measurable_eval r)
          (fun ω ↦ ω.continuous) hτ_s u
    have hB_sh : IsBrownianReal (shiftedBrownian wienerCoord τ_s) P₀ :=
      isFilteredPreBrownianReal_augFiltration.isBrownianReal_shiftedBrownian
        (.of_forall fun ω ↦ ω.continuous) hτ_s hfin_s
    have hmp_sh : MeasurePreserving shPath P₀ P₀ := by
      refine ⟨hsh_meas, ?_⟩
      have : IsProbabilityMeasure (P₀.map shPath) :=
        ⟨by rw [Measure.map_apply hsh_meas .univ, preimage_univ, measure_univ]⟩
      refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun I ↦ ?_
      have heval : ContinuousMap.evalFinset I = fun ω : C(ℝ≥0, ℝ) ↦ I.restrict (ω ·) :=
        funext (ContinuousMap.evalFinset_def I)
      rw [Measure.map_map (ContinuousMap.measurable_evalFinset I) hsh_meas, heval]
      exact (hB_sh.hasLaw I).map_eq.trans
        (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw I).map_eq.symm
    have hL_sh : IsBrownianLocalTime P₀ (shiftedBrownian wienerCoord τ_s)
        (fun ω y ↦ wienerLocalTime (shPath ω) y) := by
      have hL := isBrownianLocalTime_wienerLocalTime
      refine ⟨inferInstance, ?_,
        hmp_sh.quasiMeasurePreserving.ae hL.zero,
        hmp_sh.quasiMeasurePreserving.ae hL.jointlyContinuous,
        fun y u ↦ (hL.measurable_eval y u).comp hsh_meas,
        hmp_sh.quasiMeasurePreserving.ae hL.support⟩
      rw [hasOccupationDensity_iff]
      exact hmp_sh.quasiMeasurePreserving.ae (hasOccupationDensity_iff.mp hL.occ)
    have hae_L_eq := hL_sh.ae_eq_of_isBrownianLocalTime (isBrownianLocalTime_shiftedLocalTime hτ_s)
    have hae_shift_path : ∀ᵐ ω ∂P₀,
        pathShift s (volkonskiiPath v x ω) =
          volkonskiiPath v (volkonskiiPath v x ω s) (shPath ω) := by
      filter_upwards [ae_notMem_wienerBadSet,
        hmp_sh.quasiMeasurePreserving.ae ae_notMem_wienerBadSet,
        ae_tendsto_volkonskiiClock_atTop hv x, hae_L_eq] with ω hω hshω htop heqL
      have hstrict := strictMono_volkonskiiClock hv x ω
      let τ₀ : ℝ≥0 := (τ_s ω).untopD 0
      let Y : ℝ := volkonskiiPath v x ω s
      have hY_eq : Y = x + ω τ₀ := volkonskiiPath_apply_of_tendsto hstrict htop s
      have hA_τ0 : volkonskiiClock v x τ₀ ω = (s : ℝ) :=
        volkonskiiClock_stoppingTime_eq hstrict htop s
      have hclock_sh (u : ℝ≥0) :
          volkonskiiClock v Y u (shPath ω) = volkonskiiClock v x (u + τ₀) ω - (s : ℝ) := by
        have hg := goodWienerPath_of_notMem hω
        have hint1 := integrable_wienerLocalTime_stieltjes v x (u + τ₀) hg
        have hint2 := integrable_wienerLocalTime_stieltjes v x τ₀ hg
        simp only [volkonskiiClock_def, hshω, hω, ↓reduceIte]
        have hpt (z : ℝ) : wienerLocalTime (shPath ω) (z - Y) u =
            wienerLocalTime ω (z - x) (u + τ₀) - wienerLocalTime ω (z - x) τ₀ := by
          rw [heqL (z - Y) u]
          simp only [shiftedLocalTime, hω, ↓reduceIte, shiftStieltjesNNReal]
          have hz_eq : z - Y + ω τ₀ = z - x := by rw [hY_eq]; ring
          rw [hz_eq]
        simp_rw [hpt]
        rw [integral_sub hint1 hint2]
        have hA0 : (1 / 2 : ℝ) * ∫ z : ℝ, wienerLocalTime ω (z - x) τ₀ ∂v.measure = (s : ℝ) := by
          simpa only [volkonskiiClock_def, hω, ↓reduceIte] using hA_τ0
        linarith
      have htop_sh : Tendsto (fun u : ℝ≥0 ↦ volkonskiiClock v Y u (shPath ω)) atTop atTop := by
        simp_rw [hclock_sh]
        have hadd : Tendsto (fun u : ℝ≥0 ↦ u + τ₀) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun u hu ↦ hu.trans le_self_add⟩
        exact (htop.comp hadd).atTop_add (tendsto_const_nhds (x := -(s : ℝ)))
      have hstrict_sh := strictMono_volkonskiiClock hv Y (shPath ω)
      ext r
      rw [pathShift_apply]
      have hle_rs : τ₀ ≤ (volkonskiiStoppingTime v x (r + s) ω).untopD 0 := by
        have h1 : volkonskiiStoppingTime v x s ω ≤ volkonskiiStoppingTime v x (r + s) ω :=
          monotone_volkonskiiStoppingTime v x ω (le_add_of_nonneg_left zero_le : s ≤ r + s)
        dsimp only [τ₀, τ_s]
        rw [volkonskiiStoppingTime_eq_orderIso_symm hstrict htop s,
          volkonskiiStoppingTime_eq_orderIso_symm hstrict htop (r + s)] at h1 ⊢
        exact WithTop.coe_le_coe.mp h1
      let u_r : ℝ≥0 := (volkonskiiStoppingTime v x (r + s) ω).untopD 0 - τ₀
      have hur_add : u_r + τ₀ = (volkonskiiStoppingTime v x (r + s) ω).untopD 0 :=
        tsub_add_cancel_of_le hle_rs
      have hA_ur : volkonskiiClock v Y u_r (shPath ω) = (r : ℝ) := by
        rw [hclock_sh, hur_add, volkonskiiClock_stoppingTime_eq hstrict htop (r + s),
          NNReal.coe_add, add_sub_cancel_right]
      have hur_eq : (volkonskiiStoppingTime v Y r (shPath ω)).untopD 0 = u_r := by
        have h1 := volkonskiiClock_stoppingTime_eq hstrict_sh htop_sh r
        exact hstrict_sh.injective (h1.trans hA_ur.symm)
      rw [volkonskiiPath_apply_of_tendsto hstrict htop (r + s),
        volkonskiiPath_apply_of_tendsto hstrict_sh htop_sh r, hur_eq, ← hur_add, hY_eq]
      change x + ω (u_r + τ₀) = x + ω τ₀ + shiftedBrownian wienerCoord τ_s u_r ω
      rw [shiftedBrownian_apply, wienerCoord_apply, wienerCoord_apply]
      dsimp only [τ₀]; ring
    have hX_eval_m (r : ℝ≥0) (hr : r ≤ s) :
        Measurable[hτ_s.measurableSpace] (fun ω ↦ volkonskiiPath v x ω r) := by
      have hτ_r := isStoppingTime_volkonskiiStoppingTime v x r
      have hm_r : Measurable[hτ_r.measurableSpace]
          (fun ω : C(ℝ≥0, ℝ) ↦ x + ω ((volkonskiiStoppingTime v x r ω).untopD 0)) := by
        let _ : MeasurableSpace C(ℝ≥0, ℝ) := hτ_r.measurableSpace
        exact measurable_const.add
          (measurable_stopped_eval_augFiltration hτ_r (ae_volkonskiiStoppingTime_lt_top hv x r))
      have hm_s : Measurable[hτ_s.measurableSpace]
          (fun ω : C(ℝ≥0, ℝ) ↦ x + ω ((volkonskiiStoppingTime v x r ω).untopD 0)) :=
        hm_r.mono (hτ_r.measurableSpace_mono hτ_s
          fun ω ↦ monotone_volkonskiiStoppingTime v x ω hr) le_rfl
      refine measurable_stopped_augFiltration_of_ae_eq hτ_s
        ((ContinuousMap.measurable_eval r).comp (hpath_m x)) hm_s ?_
      filter_upwards [ae_tendsto_volkonskiiClock_atTop hv x] with ω htop
      exact volkonskiiPath_apply_of_tendsto (strictMono_volkonskiiClock hv x ω) htop r
    let U : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) × ℝ := fun ω ↦
      (pathStop s (volkonskiiPath v x ω), volkonskiiPath v x ω s)
    have hU_m_stop : Measurable[hτ_s.measurableSpace] U := by
      let _ : MeasurableSpace C(ℝ≥0, ℝ) := hτ_s.measurableSpace
      refine Measurable.prodMk ?_ (hX_eval_m s le_rfl)
      exact (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦
        hX_eval_m (min t s) (min_le_right t s)
    have hU_amb : Measurable U := hU_m_stop.mono hτ_s.measurableSpace_le le_rfl
    have hWf := isFilteredPreBrownianReal_augFiltration
    have hind_raw := hWf.indep_shiftedBrownian_stoppedMeasurableSpace
      (fun ω ↦ ω.continuous) hτ_s hfin_s
    have hsh_comap : MeasurableSpace.comap shPath inferInstance ≤
        MeasurableSpace.comap (fun ω t ↦ shiftedBrownian wienerCoord τ_s t ω) inferInstance := by
      rw [← measurable_iff_comap_le]
      let _ : MeasurableSpace C(ℝ≥0, ℝ) :=
        MeasurableSpace.comap (fun ω t ↦ shiftedBrownian wienerCoord τ_s t ω) inferInstance
      refine (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ ?_
      rw [measurable_iff_comap_le]
      have heq : (fun ω : C(ℝ≥0, ℝ) ↦ shPath ω t) =
          Function.eval t ∘ fun ω r ↦ shiftedBrownian wienerCoord τ_s r ω := rfl
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply t).comap_le
    have hind_UV : IndepFun U shPath P₀ := by
      rw [IndepFun_iff_Indep]
      exact (indep_of_indep_of_le_left
        (indep_of_indep_of_le_right hind_raw hU_m_stop.comap_le) hsh_comap).symm
    have hmap_UV : P₀.map (fun ω ↦ (U ω, shPath ω)) = (P₀.map U).prod P₀ := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hU_amb.aemeasurable hsh_meas.aemeasurable).mp
        hind_UV, hmp_sh.map_eq]
    have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hG_bdd 0)
    have hL_meas : Measurable (fun ξ : C(ℝ≥0, ℝ) ↦ G (pathStop s ξ) * H (pathShift s ξ)) :=
      (hG.comp (measurable_pathStop s)).mul (hH.comp (measurable_pathShift s))
    let κ : Kernel ℝ C(ℝ≥0, ℝ) := ⟨volkonskiiLaw v, hlaw_meas⟩
    have : IsMarkovKernel κ := ⟨hprob⟩
    have hR_meas : Measurable (fun ξ : C(ℝ≥0, ℝ) ↦
        G (pathStop s ξ) * ∫ ξ', H ξ' ∂volkonskiiLaw v (ξ s)) :=
      (hG.comp (measurable_pathStop s)).mul
        ((hH.stronglyMeasurable.integral_kernel (κ := κ)).measurable.comp
          (ContinuousMap.measurable_eval s))
    rw [volkonskiiLaw_def, integral_map (hpath_m x).aemeasurable hL_meas.aestronglyMeasurable,
      integral_map (hpath_m x).aemeasurable hR_meas.aestronglyMeasurable]
    let Φ : (C(ℝ≥0, ℝ) × ℝ) × C(ℝ≥0, ℝ) → ℝ := fun q ↦
      G q.1.1 * H (volkonskiiPath v q.1.2 q.2)
    have hΦ_meas : Measurable Φ :=
      (hG.comp measurable_fst.fst).mul
        (hH.comp ((measurable_uncurry_volkonskiiPath hv).comp
          (measurable_fst.snd.prodMk measurable_snd)))
    have hΦ_int : Integrable Φ ((P₀.map U).prod P₀) := by
      have : IsProbabilityMeasure (P₀.map U) :=
        ⟨by rw [Measure.map_apply hU_amb .univ, preimage_univ, measure_univ]⟩
      exact Integrable.of_bound hΦ_meas.aestronglyMeasurable (M₁ * M₂) (.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hG_bdd _) (hH_bdd _) (abs_nonneg _) hM₁)
    have hae_lhs : (fun ω ↦ G (pathStop s (volkonskiiPath v x ω)) *
        H (pathShift s (volkonskiiPath v x ω))) =ᵐ[P₀] fun ω ↦ Φ (U ω, shPath ω) :=
      hae_shift_path.mono fun ω hω ↦ by dsimp [Φ, U]; rw [hω]
    rw [integral_congr_ae hae_lhs,
      ← integral_map (hU_amb.prodMk hsh_meas).aemeasurable hΦ_meas.aestronglyMeasurable,
      hmap_UV, integral_prod Φ hΦ_int,
      integral_map hU_amb.aemeasurable (hΦ_int.integral_prod_left.aestronglyMeasurable)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp [Φ, U]
    rw [integral_const_mul]
    congr 1
    rw [volkonskiiLaw_def, integral_map (hpath_m _).aemeasurable hH.aestronglyMeasurable]

end MarkovProperty

/-! ### 2. Weak continuity and `isFellerPathLawFamily_volkonskiiLaw` -/

section FellerWeakContinuity

private lemma tendsto_orderIso_symm_unif_Icc {e : ℝ≥0 ≃o ℝ≥0} {en : ℕ → ℝ≥0 ≃o ℝ≥0}
    (hpt : ∀ u : ℝ≥0, Tendsto (fun n ↦ (en n u : ℝ)) atTop (𝓝 (e u : ℝ))) (T : ℝ≥0) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ≥0) T,
      |((en n).symm t : ℝ) - (e.symm t : ℝ)| < ε := by
  have hpt_symm (t : ℝ≥0) : Tendsto (fun n ↦ ((en n).symm t : ℝ)) atTop (𝓝 (e.symm t : ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let d : ℝ≥0 := ⟨δ / 2, (half_pos hδ).le⟩
    have hd_pos : (0 : ℝ≥0) < d := NNReal.coe_pos.mp (half_pos hδ)
    have hhi_lt : (t : ℝ) < (e (e.symm t + d) : ℝ) := by
      have := e.strictMono (lt_add_of_pos_right (e.symm t) hd_pos)
      rw [e.apply_symm_apply] at this
      exact NNReal.coe_lt_coe.mpr this
    have hev_hi : ∀ᶠ n in atTop, (en n).symm t ≤ e.symm t + d := by
      filter_upwards [(hpt (e.symm t + d)).eventually (Ioi_mem_nhds hhi_lt)] with n hn
      exact (en n).symm_apply_le.mpr (NNReal.coe_le_coe.mp hn.le)
    have hev_lo : ∀ᶠ n in atTop, (e.symm t : ℝ) - δ < ((en n).symm t : ℝ) := by
      by_cases ht0 : e.symm t = 0
      · refine .of_forall fun n ↦ ?_
        rw [ht0, NNReal.coe_zero, zero_sub]
        linarith [((en n).symm t).coe_nonneg]
      · have hpos : (0 : ℝ≥0) < e.symm t := pos_iff_ne_zero.mpr ht0
        let u_lo : ℝ≥0 := e.symm t - min (e.symm t) d
        have hu_lt : u_lo < e.symm t := tsub_lt_self hpos (lt_min hpos hd_pos)
        have hlo_lt : (e u_lo : ℝ) < (t : ℝ) := by
          have := e.strictMono hu_lt
          rw [e.apply_symm_apply] at this
          exact NNReal.coe_lt_coe.mpr this
        filter_upwards [(hpt u_lo).eventually (Iio_mem_nhds hlo_lt)] with n hn
        have hle : u_lo ≤ (en n).symm t :=
          (en n).le_symm_apply.mpr (NNReal.coe_le_coe.mp hn.le)
        have hle_r : (u_lo : ℝ) ≤ ((en n).symm t : ℝ) := NNReal.coe_le_coe.mpr hle
        have hu_coe : (e.symm t : ℝ) - δ < (u_lo : ℝ) := by
          rw [NNReal.coe_sub (min_le_left _ _)]
          have : ((min (e.symm t) d : ℝ≥0) : ℝ) ≤ δ / 2 := by
            have h1 : min (e.symm t) d ≤ d := min_le_right _ _
            exact NNReal.coe_le_coe.mpr h1
          linarith
        exact hu_coe.trans_le hle_r
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_hi
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev_lo
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 := NNReal.coe_le_coe.mpr (hN₁ n (le_of_max_le_left hn))
    have h2 := hN₂ n (le_of_max_le_right hn)
    rw [NNReal.coe_add] at h1
    have hd_coe : (d : ℝ) = δ / 2 := rfl
    rw [hd_coe] at h1
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  intro ε hε
  by_cases hT0 : T = 0
  · subst hT0
    filter_upwards [(hpt_symm 0).eventually (Metric.ball_mem_nhds _ hε)] with n hn t ht
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    simpa [Real.dist_eq] using hn
  · have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous
      ((NNReal.continuous_coe.comp e.symm.continuous).continuousOn (s := Icc 0 T))
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    obtain ⟨M, hM⟩ := exists_nat_gt ((T : ℝ) / δ)
    let m : ℕ := M + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    let grid (j : ℕ) : ℝ≥0 := ⟨(j : ℝ) * ((T : ℝ) / (m : ℝ)), by positivity⟩
    have hstep_lt : (T : ℝ) / (m : ℝ) < δ := by
      rw [div_lt_iff₀ hm_pos]
      have := (div_lt_iff₀ hδ).mp hM
      have hlt_m : (M : ℝ) < (m : ℝ) := by dsimp [m]; push_cast; linarith
      nlinarith
    have hall_S : ∀ (S : Finset ℕ), ∀ᶠ n in atTop, ∀ j ∈ S,
        |((en n).symm (grid j) : ℝ) - (e.symm (grid j) : ℝ)| < ε / 2 := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => exact .of_forall fun _ _ hj ↦ False.elim (Finset.notMem_empty _ hj)
      | insert j S _ ih =>
        filter_upwards [(hpt_symm (grid j)).eventually (Metric.ball_mem_nhds _ (half_pos hε)), ih]
          with n hnj hnS i hi
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · simpa [Real.dist_eq] using hnj
        · exact hnS i hiS
    filter_upwards [hall_S (Finset.range (m + 1))] with n hn t ht
    let k : ℕ := min (m - 1) ⌊(t : ℝ) / ((T : ℝ) / (m : ℝ))⌋₊
    have hk_lt : k < m := (min_le_left _ _).trans_lt (by dsimp [m]; omega)
    have ht_ge : grid k ≤ t := by
      rw [← NNReal.coe_le_coe]
      change (k : ℝ) * ((T : ℝ) / (m : ℝ)) ≤ (t : ℝ)
      have hk_le : (k : ℝ) ≤ (⌊(t : ℝ) / ((T : ℝ) / (m : ℝ))⌋₊ : ℝ) :=
        Nat.cast_le.mpr (min_le_right _ _)
      exact (mul_le_mul_of_nonneg_right hk_le (by positivity)).trans
        ((le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity)))
    have ht_le : t ≤ grid (k + 1) := by
      rw [← NNReal.coe_le_coe]
      change (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((T : ℝ) / (m : ℝ))
      by_cases hmin : m - 1 ≤ ⌊(t : ℝ) / ((T : ℝ) / (m : ℝ))⌋₊
      · have hk_eq : k + 1 = m := by dsimp [k]; rw [min_eq_left hmin]; omega
        rw [hk_eq, mul_div_cancel₀ _ hm_pos.ne']
        exact NNReal.coe_le_coe.mpr ht.2
      · push Not at hmin
        have hk_eq : k = ⌊(t : ℝ) / ((T : ℝ) / (m : ℝ))⌋₊ := min_eq_right hmin.le
        rw [hk_eq, Nat.cast_add, Nat.cast_one, ← div_le_iff₀ (by positivity)]
        exact (Nat.lt_floor_add_one _).le
    have hg_mem1 : grid k ∈ Icc 0 T := ⟨zero_le, ht_ge.trans ht.2⟩
    have hg_mem2 : grid (k + 1) ∈ Icc 0 T := ⟨zero_le, by
      rw [← NNReal.coe_le_coe]
      change ((k + 1 : ℕ) : ℝ) * ((T : ℝ) / (m : ℝ)) ≤ (T : ℝ)
      have hle_m : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_lt
      exact (mul_le_mul_of_nonneg_right hle_m (by positivity)).trans_eq
        (mul_div_cancel₀ _ hm_pos.ne')⟩
    have hmod_lo : |(e.symm t : ℝ) - (e.symm (grid k) : ℝ)| < ε / 2 := by
      have hd : dist t (grid k) < δ := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht_ge))]
        have h1 := NNReal.coe_le_coe.mpr ht_le
        change (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((T : ℝ) / (m : ℝ)) at h1
        have h2 : (grid k : ℝ) = (k : ℝ) * ((T : ℝ) / (m : ℝ)) := rfl
        rw [h2]; push_cast at h1; linarith
      simpa [Real.dist_eq] using hmod t ht (grid k) hg_mem1 hd
    have hmod_hi : |(e.symm (grid (k + 1)) : ℝ) - (e.symm t : ℝ)| < ε / 2 := by
      have hd : dist (grid (k + 1)) t < δ := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht_le))]
        have h1 := NNReal.coe_le_coe.mpr ht_ge
        change (k : ℝ) * ((T : ℝ) / (m : ℝ)) ≤ (t : ℝ) at h1
        have h2 : (grid (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * ((T : ℝ) / (m : ℝ)) := rfl
        rw [h2]; push_cast; linarith
      simpa [Real.dist_eq] using hmod (grid (k + 1)) hg_mem2 t ht hd
    have hn_lo := hn k (Finset.mem_range.mpr (hk_lt.trans (Nat.lt_succ_self m)))
    have hn_hi := hn (k + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ hk_lt))
    have hmono_lo : ((en n).symm (grid k) : ℝ) ≤ ((en n).symm t : ℝ) :=
      NNReal.coe_le_coe.mpr ((en n).symm.monotone ht_ge)
    have hmono_hi : ((en n).symm t : ℝ) ≤ ((en n).symm (grid (k + 1)) : ℝ) :=
      NNReal.coe_le_coe.mpr ((en n).symm.monotone ht_le)
    rw [abs_lt] at hmod_lo hmod_hi hn_lo hn_hi ⊢
    exact ⟨by linarith, by linarith⟩

/-- **Feller continuous-path law property of `volkonskiiLaw`**: when `v` is strictly increasing,
`volkonskiiLaw v` is a Feller continuous-path law family on `ℝ`. -/
theorem isFellerPathLawFamily_volkonskiiLaw {v : StieltjesFunction ℝ} (hv : StrictMono v) :
    IsFellerPathLawFamily (volkonskiiLaw v) := by
  refine ⟨isMarkovPathLawFamily_volkonskiiLaw hv, fun F ↦ ?_⟩
  let P₀ := canonicalWienerMeasure
  have hpath_m (x : ℝ) : Measurable (volkonskiiPath v x) :=
    (measurable_uncurry_volkonskiiPath hv).comp (measurable_const.prodMk measurable_id)
  rw [continuous_iff_seqContinuous]
  intro xn x hxn
  have hrew (y : ℝ) : ∫ ξ, F ξ ∂volkonskiiLaw v y = ∫ ω, F (volkonskiiPath v y ω) ∂P₀ := by
    rw [volkonskiiLaw_def]
    exact integral_map (hpath_m y).aemeasurable F.continuous.measurable.aestronglyMeasurable
  simp_rw [hrew]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖F‖)
    (fun n ↦ (F.continuous.measurable.comp (hpath_m (xn n))).aestronglyMeasurable)
    (integrable_const ‖F‖)
    (fun n ↦ .of_forall fun ω ↦ F.norm_coe_le_norm _) ?_
  filter_upwards [ae_notMem_wienerBadSet, ae_tendsto_volkonskiiClock_atTop hv x,
    ae_all_iff.mpr fun n ↦ ae_tendsto_volkonskiiClock_atTop hv (xn n)] with ω hω htop htop_n
  refine (F.continuous.tendsto _).comp ?_
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  obtain ⟨T, hKT⟩ : ∃ T : ℝ≥0, K ⊆ Icc 0 T := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, empty_subset _⟩
    · exact ⟨sSup K, fun t ht ↦ ⟨zero_le, le_csSup hK.bddAbove ht⟩⟩
  refine TendstoUniformlyOn.mono ?_ hKT
  have hg := goodWienerPath_of_notMem hω
  have hstrict := strictMono_volkonskiiClock hv x ω
  have hstrict_n (n : ℕ) := strictMono_volkonskiiClock hv (xn n) ω
  let e := volkonskiiOrderIso hstrict htop
  let en (n : ℕ) := volkonskiiOrderIso (hstrict_n n) (htop_n n)
  have hclock_pt (u : ℝ≥0) : Tendsto (fun n ↦ (en n u : ℝ)) atTop (𝓝 (e u : ℝ)) := by
    dsimp only [e, en]
    simp_rw [volkonskiiOrderIso_apply]
    simp only [volkonskiiClock_def, hω, ↓reduceIte]
    obtain ⟨Bx, hBx⟩ : ∃ Bx : ℝ, ∀ n, |xn n| ≤ Bx := by
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hxn 1 zero_lt_one
      refine ⟨(|x| + 1) + ∑ j ∈ Finset.range N₀, |xn j|, fun n ↦ ?_⟩
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N₀, |xn j| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      rcases lt_or_ge n N₀ with hn | hn
      · have hle := Finset.single_le_sum (fun j _ ↦ abs_nonneg (xn j)) (Finset.mem_range.mpr hn)
        linarith [abs_nonneg x]
      · have hd := hN₀ n hn
        rw [Real.dist_eq] at hd
        linarith [abs_sub_abs_le_abs_sub (xn n) x]
    let L : ℝ := -(max Bx |x|) - pathMaxAbs u ω - 1
    let R : ℝ := max Bx |x| + pathMaxAbs u ω + 1
    have : IsFiniteMeasure (v.measure.restrict (Ioc L R)) :=
      ⟨by simp [StieltjesFunction.measure_Ioc]⟩
    obtain ⟨BL, hBL⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hg.2.2.1.comp (continuous_id.prodMk continuous_const)).continuousOn
        (s := Icc (-pathMaxAbs u ω - 1) (pathMaxAbs u ω + 1)))
    have hcongr_y (y : ℝ) (hy : |y| ≤ max Bx |x|) :
        ∫ z : ℝ, wienerLocalTime ω (z - y) u ∂v.measure =
          ∫ z in Ioc L R, wienerLocalTime ω (z - y) u ∂v.measure := by
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ Ioc L R
      · simp [hz]
      · have hgt : pathMaxAbs u ω < |z - y| := by
          by_contra hle
          have habs := abs_le.mp (not_lt.mp hle)
          have hy_abs := abs_le.mp hy
          exact hz ⟨by dsimp [L]; linarith, by dsimp [R]; linarith⟩
        dsimp only
        rw [wienerLocalTime_eq_zero_of_gt_pathMaxAbs hg le_rfl hgt, indicator_of_notMem hz]
    rw [hcongr_y x (le_max_right _ _)]
    simp_rw [fun n ↦ hcongr_y (xn n) ((hBx n).trans (le_max_left _ _))]
    refine Tendsto.const_mul (1 / 2 : ℝ) <|
      tendsto_integral_of_dominated_convergence (fun _ ↦ BL)
        (fun n ↦ (hg.2.2.1.comp ((continuous_id.sub (continuous_const (y := xn n))).prodMk
          (continuous_const (y := u)))).aestronglyMeasurable)
        (integrable_const BL)
        (fun n ↦ .of_forall fun z ↦ by
          by_cases hgt : pathMaxAbs u ω < |z - xn n|
          · rw [wienerLocalTime_eq_zero_of_gt_pathMaxAbs hg le_rfl hgt, norm_zero]
            exact (norm_nonneg _).trans (hBL 0 ⟨by linarith [pathMaxAbs_nonneg u ω],
              by linarith [pathMaxAbs_nonneg u ω]⟩)
          · have habs := abs_le.mp (not_lt.mp hgt)
            exact hBL (z - xn n) ⟨by linarith, by linarith⟩)
        (.of_forall fun z ↦ (hg.2.2.1.comp
          (continuous_id.prodMk (continuous_const (y := u)))).tendsto
          (z - x) |>.comp (tendsto_const_nhds.sub hxn))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let U_max : ℝ≥0 := e.symm T + 1
  have huc_ω := isCompact_Icc.uniformContinuousOn_of_continuous
    (ω.continuous.continuousOn (s := Icc 0 U_max))
  obtain ⟨δ, hδ, hmod_ω⟩ := Metric.uniformContinuousOn_iff.mp huc_ω (ε / 2) (half_pos hε)
  filter_upwards [hxn.eventually (Metric.ball_mem_nhds x (half_pos hε)),
    tendsto_orderIso_symm_unif_Icc hclock_pt T (min δ 1) (lt_min hδ zero_lt_one)] with
    n hxn_d hτ_d t ht
  have hd_τ := hτ_d t ht
  have hle_U : (en n).symm t ≤ U_max := by
    rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]
    have h1 := (abs_lt.mp hd_τ).2
    have h2 : min δ 1 ≤ 1 := min_le_right _ _
    have h3 : (e.symm t : ℝ) ≤ (e.symm T : ℝ) := NNReal.coe_le_coe.mpr (e.symm.monotone ht.2)
    linarith
  have hd_nn : dist ((en n).symm t) (e.symm t) < δ := by
    rw [NNReal.dist_eq]; exact hd_τ.trans_le (min_le_left _ _)
  have ht_mem_U : e.symm t ∈ Icc (0 : ℝ≥0) U_max :=
    ⟨zero_le, (e.symm.monotone ht.2).trans (le_add_of_nonneg_right zero_le)⟩
  have hω_diff := hmod_ω (e.symm t) ht_mem_U ((en n).symm t) ⟨zero_le, hle_U⟩ (by rwa [dist_comm])
  rw [volkonskiiPath_apply_of_tendsto hstrict htop t,
    volkonskiiPath_apply_of_tendsto (hstrict_n n) (htop_n n) t,
    volkonskiiStoppingTime_eq_orderIso_symm hstrict htop t,
    volkonskiiStoppingTime_eq_orderIso_symm (hstrict_n n) (htop_n n) t,
    WithTop.untopD_coe, WithTop.untopD_coe]
  rw [Real.dist_eq] at hxn_d hω_diff ⊢
  calc |(x + ω (e.symm t)) - (xn n + ω ((en n).symm t))|
      ≤ |xn n - x| + |ω (e.symm t) - ω ((en n).symm t)| := by
        rw [abs_sub_comm (xn n) x]
        simpa [sub_add_sub_comm] using abs_add_le (x - xn n) (ω (e.symm t) - ω ((en n).symm t))
    _ < ε / 2 + ε / 2 := add_lt_add hxn_d hω_diff
    _ = ε := add_halves ε

end FellerWeakContinuity

end PaperLib.ProbabilityTheory
