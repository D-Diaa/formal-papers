/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.FellerDiffusion
public import PaperLib.Probability.BrownianMotion.RayKnight.FirstRayKnight

import Mathlib.Topology.Order.Hom.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Volkonskii Local-Time Speed Clock and Its Inverse Stopping Times

For a Stieltjes speed function `v : StieltjesFunction ℝ` and initial state `x : ℝ` on canonical
Wiener space `(C(ℝ≥0, ℝ), canonicalWienerMeasure)`, this module constructs the Volkonskii–Itô–McKean
Brownian local-time speed clock `volkonskiiClock`, its right-continuous inverse stopping times
`volkonskiiStoppingTime` on the ambient-null-augmented path filtration `augFiltration`, and the
resulting time-changed trajectory `volkonskiiPath` and path-law family `volkonskiiLaw`, proving
sample-path continuity, strict monotonicity, First Ray–Knight divergence to `+∞`, and adapted
stopping-time measurability under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.augFiltration`: `canonicalWienerMeasure`-null-augmented path
  filtration on `C(ℝ≥0, ℝ)`.
* `PaperLib.ProbabilityTheory.volkonskiiClock`: local-time speed clock
  $A_s^{v, x}(\omega) = \frac{1}{2}\int_{\mathbb{R}} L_s^{z - x}(\omega)\,\mathrm{d}\mu_v(z)$ off
  the null bad set `wienerBadSet` (defaulting to $s$ on `wienerBadSet`).
* `PaperLib.ProbabilityTheory.volkonskiiStoppingTime`: inverse stopping time
  $\tau_t^{v, x}(\omega) = \inf\{s \ge 0 : t \le A_s^{v, x}(\omega)\}$.
* `PaperLib.ProbabilityTheory.volkonskiiPath`, `PaperLib.ProbabilityTheory.volkonskiiLaw`:
  time-changed continuous trajectory $t \mapsto x + \omega(\tau_t^{v, x}(\omega))$ and pushforward
  law family $P^v_x = (X^{v, x})_* P_0$.

## Main results

* `PaperLib.ProbabilityTheory.continuous_volkonskiiClock`,
  `PaperLib.ProbabilityTheory.strictMono_volkonskiiClock`: everywhere sample-path continuity,
  vanishing at `0`, and strict monotonicity of `volkonskiiClock` for `StrictMono v`.
* `PaperLib.ProbabilityTheory.ae_tendsto_volkonskiiClock_atTop`:
  `canonicalWienerMeasure`-almost-sure
  divergence $A_s^{v, x}(\omega) \to +\infty$ as $s \to +\infty$ via the First Ray–Knight Theorem
  and Tonelli's theorem.
* `PaperLib.ProbabilityTheory.isStoppingTime_volkonskiiStoppingTime`,
  `PaperLib.ProbabilityTheory.isFilteredPreBrownianReal_augFiltration`: stopping-time measurability
  of $\tau_t^{v, x}$ and filtered pre-Brownian property of coordinate Wiener motion on
  `augFiltration`.

## References

* [V. A. Volkonskii, *Random substitution of time in strong Markov processes*][volkonskii1958]
  (1958), Theory Probab. Appl. **3**, 310–326, doi:10.1137/1103025.
* [K. Itô, H. P. McKean Jr., *Diffusion Processes and their Sample Paths*][itomckean1965] (1965),
  Grundlehren der mathematischen Wissenschaften **125**, Springer, Ch. 5,
  ISBN 978-3-540-60629-1.
* [D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*][revuzyor1999] (1999), 3rd ed.,
  Grundlehren der mathematischen Wissenschaften **293**, Springer, Ch. VI & Ch. XI,
  doi:10.1007/978-3-662-06400-9.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Springer,
  Theorem 33.9, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.

## Tags

Feller diffusion, Volkonskii time change, Brownian local time, First Ray–Knight theorem, stopping
time
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open _root_.ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Canonical Wiener local time, clean bad-set modification, and occupation identity -/

section WienerLocalTimeSetup

/-- Coordinate evaluation process `(t, ω) ↦ ω t` on canonical Wiener space `C(ℝ≥0, ℝ)`. -/
@[expose] def wienerCoord (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : ℝ := ω t

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.wienerCoord`. -/
@[simp, grind =]
lemma wienerCoord_apply (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : wienerCoord t ω = ω t := rfl

/-- Canonical Trotter local time of `wienerCoord` under `canonicalWienerMeasure`. -/
noncomputable def wienerLocalTime : C(ℝ≥0, ℝ) → ℝ → StieltjesFunction ℝ≥0 :=
  brownianLocalTime canonicalWienerMeasure wienerCoord

/-- `wienerLocalTime` satisfies `IsBrownianLocalTime` for `wienerCoord` under
`canonicalWienerMeasure`. -/
theorem isBrownianLocalTime_wienerLocalTime :
    IsBrownianLocalTime canonicalWienerMeasure wienerCoord wienerLocalTime :=
  isBrownianReal_eval_canonicalWienerMeasure.isBrownianLocalTime_brownianLocalTime

/-- Pathwise regularity bundle satisfied `canonicalWienerMeasure`-almost everywhere by
`(ω, wienerLocalTime ω)`: origin pinning, vanishing at `t = 0`, joint continuity on `ℝ × ℝ≥0`,
excursion constancy, and the deterministic Revuz–Yor occupation-times identity. -/
@[expose] def GoodWienerPath (ω : C(ℝ≥0, ℝ)) : Prop :=
  ω 0 = 0 ∧
    (∀ y : ℝ, wienerLocalTime ω y 0 = 0) ∧
    Continuous (fun p : ℝ × ℝ≥0 ↦ wienerLocalTime ω p.1 p.2) ∧
    (∀ y : ℝ, ∀ u₁ u₂ : ℝ≥0, u₁ ≤ u₂ →
      (∀ r ∈ Icc u₁ u₂, ω r ≠ y) → wienerLocalTime ω y u₂ = wienerLocalTime ω y u₁) ∧
    ∀ (g : ℝ≥0 × ℝ → ℝ≥0∞), Measurable g → ∀ t : ℝ≥0,
      ∫⁻ s in Icc 0 t, g (s, ω s) ∂nnRealIdStieltjes.measure =
        ∫⁻ a : ℝ, (∫⁻ s in Icc 0 t, g (s, a) ∂(wienerLocalTime ω a).measure) ∂volume

/-- Almost every trajectory under `canonicalWienerMeasure` satisfies `GoodWienerPath`. -/
theorem ae_goodWienerPath : ∀ᵐ ω ∂canonicalWienerMeasure, GoodWienerPath ω := by
  have hL := isBrownianLocalTime_wienerLocalTime
  filter_upwards [isBrownianReal_eval_canonicalWienerMeasure.eval_zero_ae_eq_zero,
    hL.zero, hL.jointlyContinuous, hL.support, hasOccupationDensity_iff.mp hL.occ] with
    ω h0 hz hc hs hocc
  exact ⟨h0, hz, hc, hs, hocc⟩

/-- Measurable `canonicalWienerMeasure`-null bad set outside which `GoodWienerPath` holds. -/
noncomputable def wienerBadSet : Set C(ℝ≥0, ℝ) :=
  toMeasurable canonicalWienerMeasure {ω | ¬ GoodWienerPath ω}

/-- `wienerBadSet` is Borel measurable in `C(ℝ≥0, ℝ)`. -/
theorem measurableSet_wienerBadSet : MeasurableSet wienerBadSet :=
  measurableSet_toMeasurable _ _

/-- `wienerBadSet` has `canonicalWienerMeasure`-measure zero. -/
theorem measure_wienerBadSet : canonicalWienerMeasure wienerBadSet = 0 :=
  (measure_toMeasurable _).trans (ae_iff.mp ae_goodWienerPath)

/-- Almost every trajectory under `canonicalWienerMeasure` lies outside `wienerBadSet`. -/
theorem ae_notMem_wienerBadSet : ∀ᵐ ω ∂canonicalWienerMeasure, ω ∉ wienerBadSet :=
  compl_mem_ae_iff.mpr measure_wienerBadSet

/-- Every trajectory outside `wienerBadSet` satisfies `GoodWienerPath`. -/
theorem goodWienerPath_of_notMem {ω : C(ℝ≥0, ℝ)} (hω : ω ∉ wienerBadSet) : GoodWienerPath ω := by
  by_contra hng
  exact hω (subset_toMeasurable canonicalWienerMeasure {w | ¬ GoodWienerPath w} hng)

/-- Clean local-time evaluation modified to `0` on `wienerBadSet`, ensuring everywhere spatial-time
joint continuity and Carathéodory joint measurability. -/
@[expose] noncomputable def cleanLocalTime (ω : C(ℝ≥0, ℝ)) (y : ℝ) (s : ℝ≥0) : ℝ :=
  @ite _ (ω ∈ wienerBadSet) (Classical.propDecidable _) 0 (wienerLocalTime ω y s)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.cleanLocalTime`. -/
lemma cleanLocalTime_def (ω : C(ℝ≥0, ℝ)) (y : ℝ) (s : ℝ≥0) :
    cleanLocalTime ω y s =
      @ite _ (ω ∈ wienerBadSet) (Classical.propDecidable _) 0 (wienerLocalTime ω y s) := rfl

/-- Maximum absolute displacement `sup_{r ∈ [0, S]} |ω r|` of `ω` on `[0, S]`. -/
noncomputable def pathMaxAbs (S : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  sSup ((fun r : ℝ≥0 ↦ |ω r|) '' Icc 0 S)

lemma abs_eval_le_pathMaxAbs {s S : ℝ≥0} (hs : s ≤ S) (ω : C(ℝ≥0, ℝ)) :
    |ω s| ≤ pathMaxAbs S ω :=
  le_csSup ((isCompact_Icc.image ω.continuous.abs).bddAbove) ⟨s, ⟨zero_le, hs⟩, rfl⟩

lemma pathMaxAbs_nonneg (S : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : 0 ≤ pathMaxAbs S ω :=
  (abs_nonneg (ω 0)).trans (abs_eval_le_pathMaxAbs zero_le ω)

lemma wienerLocalTime_nonneg_of_good {ω : C(ℝ≥0, ℝ)} (hg : GoodWienerPath ω) (y : ℝ) (s : ℝ≥0) :
    0 ≤ wienerLocalTime ω y s :=
  hg.2.1 y ▸ (wienerLocalTime ω y).mono (zero_le : (0 : ℝ≥0) ≤ s)

lemma wienerLocalTime_eq_zero_of_gt_pathMaxAbs {ω : C(ℝ≥0, ℝ)} (hg : GoodWienerPath ω)
    {s S : ℝ≥0} (hs : s ≤ S) {y : ℝ} (hy : pathMaxAbs S ω < |y|) :
    wienerLocalTime ω y s = 0 := by
  have hconst := hg.2.2.2.1 y 0 s zero_le fun r hr hEq ↦ by
    have hle := abs_eval_le_pathMaxAbs (hr.2.trans hs) ω
    rw [hEq] at hle
    exact hy.not_ge hle
  exact hconst.trans (hg.2.1 y)

lemma cleanLocalTime_nonneg (ω : C(ℝ≥0, ℝ)) (y : ℝ) (s : ℝ≥0) :
    0 ≤ cleanLocalTime ω y s := by
  dsimp [cleanLocalTime]
  split_ifs with hω
  · exact le_rfl
  · exact wienerLocalTime_nonneg_of_good (goodWienerPath_of_notMem hω) y s

lemma continuous_cleanLocalTime_pair (ω : C(ℝ≥0, ℝ)) :
    Continuous (fun p : ℝ × ℝ≥0 ↦ cleanLocalTime ω p.1 p.2) := by
  by_cases hω : ω ∈ wienerBadSet
  · simp only [cleanLocalTime, hω, ↓reduceIte]; exact continuous_const
  · simp only [cleanLocalTime, hω, ↓reduceIte]
    exact (goodWienerPath_of_notMem hω).2.2.1

lemma cleanLocalTime_eq_zero_of_gt_pathMaxAbs (ω : C(ℝ≥0, ℝ)) {s S : ℝ≥0} (hs : s ≤ S)
    {y : ℝ} (hy : pathMaxAbs S ω < |y|) : cleanLocalTime ω y s = 0 := by
  dsimp [cleanLocalTime]
  split_ifs with hω
  · rfl
  · exact wienerLocalTime_eq_zero_of_gt_pathMaxAbs (goodWienerPath_of_notMem hω) hs hy

private lemma stieltjes_restrict_Ioc_eq_Icc_nnreal (f : StieltjesFunction ℝ≥0) (u : ℝ≥0) :
    f.measure.restrict (Ioc 0 u) = f.measure.restrict (Icc 0 u) := by
  have hzero : f.measure ({0} : Set ℝ≥0) = 0 := by
    have hbot : IsBot (0 : ℝ≥0) := isBot_bot
    rw [StieltjesFunction.measure_singleton, leftLim_eq_of_isBot hbot, sub_self,
      ENNReal.ofReal_zero]
  have hdiff : Icc (0 : ℝ≥0) u \ Ioc 0 u ⊆ {0} := fun s hs ↦ by
    simp only [Set.mem_sdiff, mem_Icc, mem_Ioc, not_and, not_le, mem_singleton_iff] at hs ⊢
    rcases eq_or_lt_of_le hs.1.1 with h0 | hpos
    · exact h0.symm
    · exact absurd hs.1.2 (not_le.mpr (hs.2 hpos))
  have hdiff' : Ioc (0 : ℝ≥0) u \ Icc 0 u = ∅ := Set.sdiff_eq_empty.mpr Ioc_subset_Icc_self
  exact Measure.restrict_congr_set (ae_eq_set.mpr
    ⟨by rw [hdiff']; exact measure_empty, measure_mono_null hdiff hzero⟩)

private lemma map_coe_nnRealIdStieltjes_restrict_Icc (u : ℝ≥0) :
    Measure.map ((↑) : ℝ≥0 → ℝ) (nnRealIdStieltjes.measure.restrict (Icc 0 u)) =
      volume.restrict (Ioc (0 : ℝ) (u : ℝ)) := by
  rw [← stieltjes_restrict_Ioc_eq_Icc_nnreal, nnRealIdStieltjes_measure_eq_comap]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply NNReal.continuous_coe.measurable hs,
    Measure.restrict_apply (hs.preimage NNReal.continuous_coe.measurable),
    Measure.restrict_apply hs,
    (NNReal.isClosedEmbedding_coe.measurableEmbedding).comap_apply]
  congr 1
  ext r
  simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ioc]
  constructor
  · rintro ⟨q, ⟨hqx, hq0, hqu⟩, rfl⟩
    exact ⟨hqx, NNReal.coe_pos.mpr hq0, NNReal.coe_le_coe.mpr hqu⟩
  · rintro ⟨hrs, hr0, hru⟩
    exact ⟨⟨r, hr0.le⟩, ⟨hrs, NNReal.coe_pos.mp hr0, NNReal.coe_le_coe.mp hru⟩, rfl⟩

private lemma intervalIntegral_eq_integral_wienerLocalTime_of_nonneg {ω : C(ℝ≥0, ℝ)}
    (hg : GoodWienerPath ω) {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ a, 0 ≤ φ a)
    {M : ℝ} (hφ_bdd : ∀ a, φ a ≤ M) (u : ℝ≥0) :
    ∫ r in (0 : ℝ)..(u : ℝ), φ (ω r.toNNReal) = ∫ a : ℝ, φ a * wienerLocalTime ω a u := by
  have hM0 : 0 ≤ M := (hφ_nn 0).trans (hφ_bdd 0)
  let g : ℝ≥0 × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (φ p.2)
  have hocc := hg.2.2.2.2 g (hφ_meas.comp measurable_snd).ennreal_ofReal u
  have hlhs : ∫⁻ s in Icc 0 u, g (s, ω s) ∂nnRealIdStieltjes.measure =
      ENNReal.ofReal (∫ r in (0 : ℝ)..(u : ℝ), φ (ω r.toNNReal)) := by
    have hm_real : Measurable (fun r : ℝ ↦ ENNReal.ofReal (φ (ω r.toNNReal))) :=
      (hφ_meas.comp (ω.continuous.measurable.comp measurable_real_toNNReal)).ennreal_ofReal
    have hint_real : IntegrableOn (fun r : ℝ ↦ φ (ω r.toNNReal)) (Ioc (0 : ℝ) (u : ℝ)) volume := by
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (u : ℝ))) := ⟨by simp⟩
      exact Integrable.of_bound
        (hφ_meas.comp (ω.continuous.measurable.comp measurable_real_toNNReal)).aestronglyMeasurable
        M (.of_forall fun r ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn _)]; exact hφ_bdd _)
    calc ∫⁻ s in Icc 0 u, g (s, ω s) ∂nnRealIdStieltjes.measure
        = ∫⁻ s in Icc 0 u, (fun r : ℝ ↦ ENNReal.ofReal (φ (ω r.toNNReal))) (s : ℝ)
            ∂nnRealIdStieltjes.measure := lintegral_congr fun s ↦ by simp [g]
      _ = ∫⁻ r in Ioc (0 : ℝ) (u : ℝ), ENNReal.ofReal (φ (ω r.toNNReal)) ∂volume := by
          rw [← map_coe_nnRealIdStieltjes_restrict_Icc u,
            lintegral_map hm_real NNReal.continuous_coe.measurable]
      _ = ENNReal.ofReal (∫ r in Ioc (0 : ℝ) (u : ℝ), φ (ω r.toNNReal)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_real (.of_forall fun _ ↦ hφ_nn _)).symm
      _ = ENNReal.ofReal (∫ r in (0 : ℝ)..(u : ℝ), φ (ω r.toNNReal)) := by
          rw [intervalIntegral.integral_of_le u.coe_nonneg]
  have hL_cont : Continuous (fun a : ℝ ↦ wienerLocalTime ω a u) :=
    hg.2.2.1.comp (continuous_id.prodMk continuous_const)
  let R : ℝ := pathMaxAbs u ω + 1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hL_cont.continuousOn (s := Icc (-R) R))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨by linarith [pathMaxAbs_nonneg u ω],
    by linarith [pathMaxAbs_nonneg u ω]⟩)
  have hint_rhs : Integrable (fun a : ℝ ↦ φ a * wienerLocalTime ω a u) volume := by
    have hsupp : ∀ a ∉ Icc (-R) R, φ a * wienerLocalTime ω a u = 0 := fun a ha ↦ by
      have hgt : pathMaxAbs u ω < |a| := by
        by_contra hle; exact ha (abs_le.mp (le_trans (not_lt.mp hle) (by dsimp [R]; linarith)))
      rw [wienerLocalTime_eq_zero_of_gt_pathMaxAbs hg le_rfl hgt, mul_zero]
    have hdom : Integrable ((Icc (-R) R).indicator fun _ : ℝ ↦ M * B) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    refine hdom.mono' (hφ_meas.mul hL_cont.measurable).aestronglyMeasurable (.of_forall fun a ↦ ?_)
    by_cases ha : a ∈ Icc (-R) R
    · rw [indicator_of_mem ha, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hφ_nn a) (wienerLocalTime_nonneg_of_good hg a u))]
      have hBa : wienerLocalTime ω a u ≤ B := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (wienerLocalTime_nonneg_of_good hg a u)]
          using hB a ha
      exact mul_le_mul (hφ_bdd a) hBa (wienerLocalTime_nonneg_of_good hg a u) hM0
    · rw [hsupp a ha, norm_zero, indicator_of_notMem ha]
  have hrhs : ∫⁻ a : ℝ, (∫⁻ s in Icc 0 u, g (s, a) ∂(wienerLocalTime ω a).measure) ∂volume =
      ENNReal.ofReal (∫ a : ℝ, φ a * wienerLocalTime ω a u) := by
    have hcongr (a : ℝ) : ∫⁻ s in Icc 0 u, g (s, a) ∂(wienerLocalTime ω a).measure =
        ENNReal.ofReal (φ a * wienerLocalTime ω a u) := by
      have hbot : IsBot (0 : ℝ≥0) := isBot_bot
      dsimp [g]
      rw [lintegral_const, Measure.restrict_apply_univ, StieltjesFunction.measure_Icc,
        leftLim_eq_of_isBot hbot, hg.2.1 a, sub_zero, ← ENNReal.ofReal_mul (hφ_nn a)]
    simp_rw [hcongr]
    exact (ofReal_integral_eq_lintegral_ofReal hint_rhs
      (.of_forall fun a ↦ mul_nonneg (hφ_nn a) (wienerLocalTime_nonneg_of_good hg a u))).symm
  rw [hlhs, hrhs] at hocc
  have hnn_l : 0 ≤ ∫ r in (0 : ℝ)..(u : ℝ), φ (ω r.toNNReal) :=
    intervalIntegral.integral_nonneg u.coe_nonneg fun _ _ ↦ hφ_nn _
  have hnn_r : 0 ≤ ∫ a : ℝ, φ a * wienerLocalTime ω a u :=
    integral_nonneg fun a ↦ mul_nonneg (hφ_nn a) (wienerLocalTime_nonneg_of_good hg a u)
  exact (ENNReal.ofReal_eq_ofReal_iff hnn_l hnn_r).mp hocc

/-- **Deterministic spatial occupation-times formula** outside `wienerBadSet`: for any bounded
Borel measurable `φ : ℝ → ℝ` and horizon `u : ℝ≥0`,
`∫ r in 0..u, φ (ω r.toNNReal) = ∫ a : ℝ, φ a * wienerLocalTime ω a u`. -/
theorem intervalIntegral_eq_integral_wienerLocalTime {ω : C(ℝ≥0, ℝ)} (hg : GoodWienerPath ω)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {M : ℝ} (hφ_bdd : ∀ a, |φ a| ≤ M) (u : ℝ≥0) :
    ∫ r in (0 : ℝ)..(u : ℝ), φ (ω r.toNNReal) = ∫ a : ℝ, φ a * wienerLocalTime ω a u := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hφ_bdd 0)
  let φp : ℝ → ℝ := fun a ↦ max (φ a) 0
  let φm : ℝ → ℝ := fun a ↦ max (-φ a) 0
  have hp_m : Measurable φp := hφ_meas.max measurable_const
  have hm_m : Measurable φm := hφ_meas.neg.max measurable_const
  have hp_b (a : ℝ) : φp a ≤ M := max_le ((le_abs_self _).trans (hφ_bdd a)) hM0
  have hm_b (a : ℝ) : φm a ≤ M := max_le ((neg_le_abs _).trans (hφ_bdd a)) hM0
  have heq_p := intervalIntegral_eq_integral_wienerLocalTime_of_nonneg hg hp_m
    (fun _ ↦ le_max_right _ _) hp_b u
  have heq_m := intervalIntegral_eq_integral_wienerLocalTime_of_nonneg hg hm_m
    (fun _ ↦ le_max_right _ _) hm_b u
  have hφ_decomp (a : ℝ) : φ a = φp a - φm a := by
    dsimp [φp, φm]; rcases le_total 0 (φ a) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hL_cont : Continuous (fun a : ℝ ↦ wienerLocalTime ω a u) :=
    hg.2.2.1.comp (continuous_id.prodMk continuous_const)
  let R : ℝ := pathMaxAbs u ω + 1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hL_cont.continuousOn (s := Icc (-R) R))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨by linarith [pathMaxAbs_nonneg u ω],
    by linarith [pathMaxAbs_nonneg u ω]⟩)
  have hint_part {ψ : ℝ → ℝ} (hψ_m : Measurable ψ) (hψ_nn : ∀ a, 0 ≤ ψ a)
      (hψ_b : ∀ a, ψ a ≤ M) : Integrable (fun a : ℝ ↦ ψ a * wienerLocalTime ω a u) volume := by
    have hdom : Integrable ((Icc (-R) R).indicator fun _ : ℝ ↦ M * B) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    refine hdom.mono' (hψ_m.mul hL_cont.measurable).aestronglyMeasurable (.of_forall fun a ↦ ?_)
    by_cases ha : a ∈ Icc (-R) R
    · rw [indicator_of_mem ha, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hψ_nn a) (wienerLocalTime_nonneg_of_good hg a u))]
      have hBa : wienerLocalTime ω a u ≤ B := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (wienerLocalTime_nonneg_of_good hg a u)]
          using hB a ha
      exact mul_le_mul (hψ_b a) hBa (wienerLocalTime_nonneg_of_good hg a u) hM0
    · have hgt : pathMaxAbs u ω < |a| := by
        by_contra hle; exact ha (abs_le.mp (le_trans (not_lt.mp hle) (by dsimp [R]; linarith)))
      rw [wienerLocalTime_eq_zero_of_gt_pathMaxAbs hg le_rfl hgt, mul_zero, norm_zero,
        indicator_of_notMem ha]
  have hi_ivl {ψ : ℝ → ℝ} (hψ_m : Measurable ψ) (hψ_nn : ∀ a, 0 ≤ ψ a)
      (hψ_b : ∀ a, ψ a ≤ M) : IntervalIntegrable (fun r : ℝ ↦ ψ (ω r.toNNReal)) volume 0 u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le u.coe_nonneg]
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (u : ℝ))) := ⟨by simp⟩
    exact Integrable.of_bound
      (hψ_m.comp (ω.continuous.measurable.comp measurable_real_toNNReal)).aestronglyMeasurable M
      (.of_forall fun r ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hψ_nn _)]; exact hψ_b _)
  have hlhs_sub : ∫ r in (0 : ℝ)..(u : ℝ), φ (ω r.toNNReal) =
      (∫ r in (0 : ℝ)..(u : ℝ), φp (ω r.toNNReal)) -
        ∫ r in (0 : ℝ)..(u : ℝ), φm (ω r.toNNReal) := by
    rw [← intervalIntegral.integral_sub (hi_ivl hp_m (fun _ ↦ le_max_right _ _) hp_b)
      (hi_ivl hm_m (fun _ ↦ le_max_right _ _) hm_b)]
    exact intervalIntegral.integral_congr fun r _ ↦ hφ_decomp _
  have hrhs_sub : ∫ a : ℝ, φ a * wienerLocalTime ω a u =
      (∫ a : ℝ, φp a * wienerLocalTime ω a u) - ∫ a : ℝ, φm a * wienerLocalTime ω a u := by
    rw [← integral_sub (hint_part hp_m (fun _ ↦ le_max_right _ _) hp_b)
      (hint_part hm_m (fun _ ↦ le_max_right _ _) hm_b)]
    exact integral_congr_ae (.of_forall fun a ↦ by dsimp only; rw [hφ_decomp a]; ring)
  rw [hlhs_sub, hrhs_sub, heq_p, heq_m]

end WienerLocalTimeSetup

/-! ### 2. Ambient-null-augmented path filtration -/

section AugmentedFiltration

@[instance_reducible]
private def augMeasurableSpace (u : ℝ≥0) : MeasurableSpace C(ℝ≥0, ℝ) where
  MeasurableSet' E := MeasurableSet E ∧ ∃ A, MeasurableSet[pathFiltration ℝ u] A ∧
    canonicalWienerMeasure (symmDiff E A) = 0
  measurableSet_empty :=
    ⟨.empty, ∅, @MeasurableSet.empty _ (pathFiltration ℝ u), by simp⟩
  measurableSet_compl := fun E ⟨hE, A, hA, hnull⟩ ↦
    ⟨hE.compl, Aᶜ, @MeasurableSet.compl _ _ (pathFiltration ℝ u) hA, by
      have hcompl : symmDiff Eᶜ Aᶜ = symmDiff E A := by ext ω; simp [mem_symmDiff]
      rwa [hcompl]⟩
  measurableSet_iUnion := fun E hE ↦ by
    refine ⟨MeasurableSet.iUnion fun n ↦ (hE n).1,
      ⋃ n, (hE n).2.choose,
      @MeasurableSet.iUnion _ _ (pathFiltration ℝ u) _ _ (fun n ↦ (hE n).2.choose_spec.1), ?_⟩
    refine measure_mono_null (t := ⋃ n, symmDiff (E n) (hE n).2.choose) (fun ω hω ↦ ?_)
      (measure_iUnion_null_iff.mpr fun n ↦ (hE n).2.choose_spec.2)
    rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp h1
      exact mem_iUnion.mpr ⟨n, Or.inl ⟨hn, fun hAn ↦ h2 (mem_iUnion.mpr ⟨n, hAn⟩)⟩⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp h1
      exact mem_iUnion.mpr ⟨n, Or.inr ⟨hn, fun hEn ↦ h2 (mem_iUnion.mpr ⟨n, hEn⟩)⟩⟩

/-- Canonical path filtration on `C(ℝ≥0, ℝ)` augmented at every time `u : ℝ≥0` by all ambient Borel
`canonicalWienerMeasure`-null sets. -/
def augFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) where
  seq := augMeasurableSpace
  mono' _ _ huv _ hE :=
    ⟨hE.1, hE.2.choose, (pathFiltration ℝ).mono huv _ hE.2.choose_spec.1, hE.2.choose_spec.2⟩
  le' _ _ hE := hE.1

lemma pathFiltration_le_augFiltration (u : ℝ≥0) :
    pathFiltration ℝ u ≤ augFiltration u :=
  fun E hE ↦ ⟨(pathFiltration ℝ).le u E hE, E, hE, by simp⟩

lemma measurableSet_augFiltration_of_null (u : ℝ≥0) {E : Set C(ℝ≥0, ℝ)} (hE : MeasurableSet E)
    (hnull : canonicalWienerMeasure E = 0) : MeasurableSet[augFiltration u] E :=
  ⟨hE, ∅, @MeasurableSet.empty _ (pathFiltration ℝ u), by simpa using hnull⟩

lemma measurable_augFiltration_of_ae_eq {Y : Type*} [MeasurableSpace Y] (u : ℝ≥0)
    {f g : C(ℝ≥0, ℝ) → Y} (hf : Measurable f) (hg : Measurable[augFiltration u] g)
    (hae : f =ᵐ[canonicalWienerMeasure] g) : Measurable[augFiltration u] f := fun S hS ↦ by
  obtain ⟨_, A, hA, hnullA⟩ := hg hS
  refine ⟨hf hS, A, hA, ?_⟩
  have hdiff : canonicalWienerMeasure (symmDiff (f ⁻¹' S) (g ⁻¹' S)) = 0 :=
    measure_mono_null (t := {ω | f ω ≠ g ω})
      (fun ω hω hfg ↦ by
        rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 (by simpa only [mem_preimage, ← hfg] using h1)
        · exact h2 (by simpa only [mem_preimage, hfg] using h1))
      (ae_iff.mp hae)
  exact measure_mono_null (symmDiff_triangle (f ⁻¹' S) (g ⁻¹' S) A)
    (measure_union_null hdiff hnullA)

lemma measurableSet_stopped_augFiltration_of_null {τ : C(ℝ≥0, ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime augFiltration τ) {E : Set C(ℝ≥0, ℝ)} (hE : MeasurableSet E)
    (hnull : canonicalWienerMeasure E = 0) : MeasurableSet[hτ.measurableSpace] E :=
  ⟨(le_iSup augFiltration 0) E (measurableSet_augFiltration_of_null 0 hE hnull),
    fun u ↦ measurableSet_augFiltration_of_null u
      (hE.inter (augFiltration.le u _ (hτ u)))
      (measure_mono_null inter_subset_left hnull)⟩

lemma measurable_stopped_augFiltration_of_ae_eq {Y : Type*} [MeasurableSpace Y]
    {τ : C(ℝ≥0, ℝ) → WithTop ℝ≥0} (hτ : IsStoppingTime augFiltration τ)
    {f g : C(ℝ≥0, ℝ) → Y} (hf : Measurable f) (hg : Measurable[hτ.measurableSpace] g)
    (hae : f =ᵐ[canonicalWienerMeasure] g) : Measurable[hτ.measurableSpace] f := fun S hS ↦ by
  have hdiff : canonicalWienerMeasure (symmDiff (f ⁻¹' S) (g ⁻¹' S)) = 0 :=
    measure_mono_null (t := {ω | f ω ≠ g ω})
      (fun ω hω hfg ↦ by
        rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 (by simpa only [mem_preimage, ← hfg] using h1)
        · exact h2 (by simpa only [mem_preimage, hfg] using h1))
      (ae_iff.mp hae)
  have hsym : MeasurableSet[hτ.measurableSpace] (symmDiff (f ⁻¹' S) (g ⁻¹' S)) :=
    measurableSet_stopped_augFiltration_of_null hτ
      ((hf hS).symmDiff (hτ.measurableSpace_le _ (hg hS))) hdiff
  have heq : f ⁻¹' S = symmDiff (symmDiff (f ⁻¹' S) (g ⁻¹' S)) (g ⁻¹' S) := by
    ext ω; simp only [mem_symmDiff]; tauto
  rw [heq]
  exact hsym.symmDiff (hg hS)

/-- Coordinate Brownian motion `wienerCoord` remains a filtered pre-Brownian motion with respect to
`augFiltration` under `canonicalWienerMeasure`. -/
theorem isFilteredPreBrownianReal_augFiltration :
    TauCeti.Probability.IsFilteredPreBrownianReal augFiltration wienerCoord
      canonicalWienerMeasure := by
  have hnat : TauCeti.Probability.IsFilteredPreBrownianReal (pathFiltration ℝ) wienerCoord
      canonicalWienerMeasure :=
    isPreBrownianReal_eval_canonicalWienerMeasure.isFilteredPreBrownianReal_natural
      fun t ↦ (continuous_eval_const t).stronglyMeasurable
  refine { toIsPreBrownianReal := hnat.toIsPreBrownianReal
           adapted := fun u ↦ (hnat.adapted u).mono (pathFiltration_le_augFiltration u) le_rfl
           indep_sub := fun {s t} hst ↦ ?_ }
  rw [Indep_iff]
  rintro B₁ B₂ hB₁ ⟨hB₂_amb, A, hA, hnull⟩
  have hB₁_amb : MeasurableSet B₁ := by
    rcases hB₁ with ⟨S, hS, rfl⟩
    exact ((continuous_eval_const t).sub (continuous_eval_const s)).measurable hS
  have hPA : canonicalWienerMeasure B₂ = canonicalWienerMeasure A :=
    measure_congr (ae_eq_set.mpr ⟨measure_mono_null (fun _ h ↦ Or.inl h) hnull,
      measure_mono_null (fun _ h ↦ Or.inr h) hnull⟩)
  have hPinter : canonicalWienerMeasure (B₁ ∩ B₂) = canonicalWienerMeasure (B₁ ∩ A) := by
    refine measure_congr (ae_eq_set.mpr ⟨measure_mono_null ?_ hnull, measure_mono_null ?_ hnull⟩)
    · rintro ω ⟨⟨h1, h2⟩, hnot⟩; exact Or.inl ⟨h2, fun hAω ↦ hnot ⟨h1, hAω⟩⟩
    · rintro ω ⟨⟨h1, hAω⟩, hnot⟩; exact Or.inr ⟨hAω, fun h2 ↦ hnot ⟨h1, h2⟩⟩
  rw [hPinter, hPA, (Indep_iff _ _ _).mp (hnat.indep_sub hst) B₁ A hB₁ hA]

private lemma measurable_int_floor : Measurable (Int.floor : ℝ → ℤ) := by
  refine measurable_to_countable' fun z ↦ ?_
  have hset : (Int.floor : ℝ → ℤ) ⁻¹' {z} = Ico (z : ℝ) ((z : ℝ) + 1) := by
    ext r
    simp only [mem_preimage, mem_singleton_iff, Int.floor_eq_iff, mem_Ico]
  rw [hset]
  exact measurableSet_Ico

private lemma measurable_caratheodory_real {α : Type*} {mα : MeasurableSpace α}
    {F : α → ℝ → ℝ} (hF_meas : ∀ y : ℝ, Measurable[mα] (fun a ↦ F a y))
    (hF_cont : ∀ a : α, Continuous (F a)) :
    @Measurable (α × ℝ) ℝ (mα.prod inferInstance) inferInstance (fun p ↦ F p.1 p.2) := by
  let _ : MeasurableSpace α := mα
  let fn (k : ℕ) (p : α × ℝ) : ℝ :=
    F p.1 ((⌊p.2 * ((k : ℝ) + 1)⌋ : ℝ) / ((k : ℝ) + 1))
  have hfn_meas (k : ℕ) : Measurable (fn k) := by
    let idx : ℝ → ℤ := fun y ↦ ⌊y * ((k : ℝ) + 1)⌋
    have hidx : Measurable idx := measurable_int_floor.comp (measurable_id.mul_const _)
    have hpair : Measurable (fun q : α × ℤ ↦ F q.1 ((q.2 : ℝ) / ((k : ℝ) + 1))) := by
      have hm_swap : Measurable (fun q : ℤ × α ↦ F q.2 ((q.1 : ℝ) / ((k : ℝ) + 1))) :=
        measurable_from_prod_countable_right fun z : ℤ ↦ hF_meas ((z : ℝ) / ((k : ℝ) + 1))
      exact hm_swap.comp measurable_swap
    exact hpair.comp (measurable_fst.prodMk (hidx.comp measurable_snd))
  refine measurable_of_tendsto_metrizable hfn_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  refine ((hF_cont p.1).tendsto p.2).comp ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt ε⁻¹
  refine ⟨K, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.dist_eq, abs_lt]
  have h1 := Int.floor_le (p.2 * ((k : ℝ) + 1))
  have h2 := Int.lt_floor_add_one (p.2 * ((k : ℝ) + 1))
  have hdiff1 : p.2 - (k + 1 : ℝ)⁻¹ < (⌊p.2 * ((k : ℝ) + 1)⌋ : ℝ) / ((k : ℝ) + 1) := by
    rw [lt_div_iff₀ hk_pos, sub_mul, inv_mul_cancel₀ hk_pos.ne']; linarith
  have hdiff2 : (⌊p.2 * ((k : ℝ) + 1)⌋ : ℝ) / ((k : ℝ) + 1) ≤ p.2 :=
    (div_le_iff₀ hk_pos).mpr h1
  have hinv_lt : ((k : ℝ) + 1)⁻¹ < ε := by
    rw [inv_lt_comm₀ hk_pos hε]
    exact hK.trans_le (by exact_mod_cast hk.trans (Nat.le_succ k))
  exact ⟨by linarith, by linarith⟩

lemma measurable_augFiltration_cleanLocalTime (y : ℝ) (u : ℝ≥0) :
    Measurable[augFiltration u] (fun ω ↦ cleanLocalTime ω y u) := by
  let avg (k : ℕ) (ω : C(ℝ≥0, ℝ)) : ℝ :=
    (((k : ℝ) + 1) / 2) * ∫ r in (0 : ℝ)..(u : ℝ),
      (Icc (y - ((k : ℝ) + 1)⁻¹) (y + ((k : ℝ) + 1)⁻¹)).indicator (1 : ℝ → ℝ)
        (pathStop u ω r.toNNReal)
  have havg_meas (k : ℕ) : Measurable[augFiltration u] (avg k) := by
    let G : C(ℝ≥0, ℝ) → ℝ := fun w ↦ (((k : ℝ) + 1) / 2) * ∫ r in (0 : ℝ)..(u : ℝ),
      (Icc (y - ((k : ℝ) + 1)⁻¹) (y + ((k : ℝ) + 1)⁻¹)).indicator (1 : ℝ → ℝ) (w r.toNNReal)
    have hG : Measurable G := measurable_const.mul <|
      measurable_intervalIntegral_zero measurable_const (fun _ ↦ u.coe_nonneg) <|
        (measurable_const.indicator measurableSet_Icc).comp
          (continuous_eval.measurable.comp
            (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))
    exact (hG.comp (measurable_pathStop_pathFiltration u)).mono
      (pathFiltration_le_augFiltration u) le_rfl
  let gLim : C(ℝ≥0, ℝ) → ℝ := fun ω ↦
    (liminf (fun k ↦ ENNReal.ofReal (avg k ω)) atTop).toReal
  have hgLim_meas : Measurable[augFiltration u] gLim := by
    let _ : MeasurableSpace C(ℝ≥0, ℝ) := augFiltration u
    exact (Measurable.liminf fun k ↦ (havg_meas k).ennreal_ofReal).ennreal_toReal
  have hclean_amb : Measurable (fun ω ↦ cleanLocalTime ω y u) :=
    Measurable.ite measurableSet_wienerBadSet (measurable_const (a := (0 : ℝ)))
      (isBrownianLocalTime_wienerLocalTime.measurable_eval y u)
  refine measurable_augFiltration_of_ae_eq u hclean_amb hgLim_meas ?_
  filter_upwards [ae_notMem_wienerBadSet] with ω hω
  have hg := goodWienerPath_of_notMem hω
  have hlim : Tendsto (fun k ↦ avg k ω) atTop (𝓝 (wienerLocalTime ω y u)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hL_cont : Continuous (fun a : ℝ ↦ wienerLocalTime ω a u) :=
      hg.2.2.1.comp (continuous_id.prodMk continuous_const)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hL_cont y (ε / 2) (half_pos hε)
    obtain ⟨K, hK⟩ := exists_nat_gt δ⁻¹
    refine ⟨K, fun k hk ↦ ?_⟩
    let r_k : ℝ := ((k : ℝ) + 1)⁻¹
    have hr_pos : 0 < r_k := inv_pos.mpr (by positivity)
    have hr_lt : r_k < δ := by
      rw [inv_lt_comm₀ (by positivity) hδ]
      exact hK.trans_le (by exact_mod_cast hk.trans (Nat.le_succ k))
    have hpath_eq : ∫ r in (0 : ℝ)..(u : ℝ),
          (Icc (y - r_k) (y + r_k)).indicator (1 : ℝ → ℝ) (pathStop u ω r.toNNReal) =
        ∫ r in (0 : ℝ)..(u : ℝ),
          (Icc (y - r_k) (y + r_k)).indicator (1 : ℝ → ℝ) (ω r.toNNReal) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le u.coe_nonneg] at hr
        simp [pathStop_apply, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
    have hocc := intervalIntegral_eq_integral_wienerLocalTime hg
      (φ := (Icc (y - r_k) (y + r_k)).indicator (fun _ : ℝ ↦ (1 : ℝ)))
      ((measurable_const (a := (1 : ℝ))).indicator measurableSet_Icc)
      (M := 1) (fun a ↦ by
        by_cases h : a ∈ Icc (y - r_k) (y + r_k)
        · rw [indicator_of_mem h]; norm_num
        · rw [indicator_of_notMem h]; norm_num) u
    have hind_int : ∫ a : ℝ,
          (Icc (y - r_k) (y + r_k)).indicator (fun _ : ℝ ↦ (1 : ℝ)) a * wienerLocalTime ω a u =
        ∫ a in Icc (y - r_k) (y + r_k), wienerLocalTime ω a u := by
      rw [← integral_indicator measurableSet_Icc]
      exact integral_congr_ae (.of_forall fun a ↦ by
        by_cases ha : a ∈ Icc (y - r_k) (y + r_k) <;> simp [ha])
    have hvol : ∫ _ in Icc (y - r_k) (y + r_k), wienerLocalTime ω y u =
        (2 * r_k) * wienerLocalTime ω y u := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      ring
    have havg_sub : avg k ω - wienerLocalTime ω y u =
        (((k : ℝ) + 1) / 2) * ∫ a in Icc (y - r_k) (y + r_k),
          (wienerLocalTime ω a u - wienerLocalTime ω y u) := by
      change (((k : ℝ) + 1) / 2) *
          (∫ r in (0 : ℝ)..(u : ℝ),
            (Icc (y - r_k) (y + r_k)).indicator 1 ((pathStop u ω) r.toNNReal)) -
          wienerLocalTime ω y u = _
      have h1eq : (1 : ℝ → ℝ) = fun _ : ℝ ↦ (1 : ℝ) := rfl
      rw [hpath_eq, h1eq, hocc, hind_int]
      have hint1 : IntegrableOn (fun a ↦ wienerLocalTime ω a u) (Icc (y - r_k) (y + r_k)) volume :=
        hL_cont.continuousOn.integrableOn_Icc
      have hint2 : IntegrableOn (fun _ ↦ wienerLocalTime ω y u) (Icc (y - r_k) (y + r_k)) volume :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      rw [integral_sub hint1 hint2, hvol]
      dsimp [r_k]
      have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk_ne]
    rw [Real.dist_eq, havg_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1) / 2)]
    have hint_diff : IntegrableOn (fun a ↦ wienerLocalTime ω a u - wienerLocalTime ω y u)
        (Icc (y - r_k) (y + r_k)) volume :=
      (hL_cont.sub continuous_const).continuousOn.integrableOn_Icc
    have hnorm : |∫ a in Icc (y - r_k) (y + r_k), (wienerLocalTime ω a u - wienerLocalTime ω y u)| ≤
        ∫ a in Icc (y - r_k) (y + r_k), (ε / 2) := by
      refine abs_integral_le_integral_abs.trans (setIntegral_mono_on hint_diff.abs
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun a ha ↦ ?_)
      have hd : dist a y < δ := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
      exact (Real.dist_eq _ _ ▸ (hball a hd)).le
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hnorm
    have hprod : (((k : ℝ) + 1) / 2) * ((y + r_k - (y - r_k)) * (ε / 2)) = ε / 2 := by
      dsimp [r_k]; have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk_ne]; ring
    linarith [mul_le_mul_of_nonneg_left hnorm (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) / 2)]
  have hof : Tendsto (fun k ↦ ENNReal.ofReal (avg k ω)) atTop
      (𝓝 (ENNReal.ofReal (wienerLocalTime ω y u))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hlim
  simp only [cleanLocalTime, hω, ↓reduceIte, gLim, hof.liminf_eq,
    ENNReal.toReal_ofReal (wienerLocalTime_nonneg_of_good hg y u)]

end AugmentedFiltration

/-! ### 3. Volkonskii clock, inverse stopping times, trajectory, and path law -/

section VolkonskiiDefinitions

/-- **Volkonskii local-time speed clock**
$A_s^{v, x}(\omega) = \frac{1}{2}\int_{\mathbb{R}} L_s^{z - x}(\omega)\,\mathrm{d}\mu_v(z)$ off
`wienerBadSet`, defaulting to the deterministic clock $s$ on `wienerBadSet`. -/
@[expose] noncomputable def volkonskiiClock (v : StieltjesFunction ℝ) (x : ℝ) (s : ℝ≥0)
    (ω : C(ℝ≥0, ℝ)) : ℝ :=
  @ite _ (ω ∈ wienerBadSet) (Classical.propDecidable _) (s : ℝ)
    ((1 / 2 : ℝ) * ∫ z : ℝ, wienerLocalTime ω (z - x) s ∂v.measure)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.volkonskiiClock`. -/
lemma volkonskiiClock_def (v : StieltjesFunction ℝ) (x : ℝ) (s : ℝ≥0) (ω : C(ℝ≥0, ℝ)) :
    volkonskiiClock v x s ω =
      @ite _ (ω ∈ wienerBadSet) (Classical.propDecidable _) (s : ℝ)
        ((1 / 2 : ℝ) * ∫ z : ℝ, wienerLocalTime ω (z - x) s ∂v.measure) := rfl

/-- **Inverse Volkonskii stopping time**
$\tau_t^{v, x}(\omega) = \inf\{s \in \mathbb{R}_{\ge 0} : t \le A_s^{v, x}(\omega)\}$ in
`WithTop ℝ≥0`. -/
noncomputable def volkonskiiStoppingTime (v : StieltjesFunction ℝ) (x : ℝ) (t : ℝ≥0)
    (ω : C(ℝ≥0, ℝ)) : WithTop ℝ≥0 :=
  sInf (((↑) : ℝ≥0 → WithTop ℝ≥0) '' {s : ℝ≥0 | (t : ℝ) ≤ volkonskiiClock v x s ω})

lemma volkonskiiClock_zero (v : StieltjesFunction ℝ) (x : ℝ) (ω : C(ℝ≥0, ℝ)) :
    volkonskiiClock v x 0 ω = 0 := by
  dsimp [volkonskiiClock]
  split_ifs with hω
  · simp
  · simp [(goodWienerPath_of_notMem hω).2.1]

lemma volkonskiiClock_nonneg (v : StieltjesFunction ℝ) (x : ℝ) (s : ℝ≥0) (ω : C(ℝ≥0, ℝ)) :
    0 ≤ volkonskiiClock v x s ω := by
  dsimp [volkonskiiClock]
  split_ifs with hω
  · exact s.coe_nonneg
  · exact mul_nonneg (by positivity)
      (integral_nonneg fun z ↦ wienerLocalTime_nonneg_of_good (goodWienerPath_of_notMem hω) _ s)

lemma integrable_wienerLocalTime_stieltjes (v : StieltjesFunction ℝ) (x : ℝ) (s : ℝ≥0)
    {ω : C(ℝ≥0, ℝ)} (hg : GoodWienerPath ω) :
    Integrable (fun z : ℝ ↦ wienerLocalTime ω (z - x) s) v.measure := by
  let L : ℝ := x - pathMaxAbs s ω - 1
  let R : ℝ := x + pathMaxAbs s ω + 1
  have hcont : Continuous (fun z : ℝ ↦ wienerLocalTime ω (z - x) s) :=
    hg.2.2.1.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc L R))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x ⟨by dsimp [L]; linarith [pathMaxAbs_nonneg s ω],
    by dsimp [R]; linarith [pathMaxAbs_nonneg s ω]⟩)
  have hfin : v.measure (Ioc L R) ≠ ⊤ := by simp [StieltjesFunction.measure_Ioc]
  have hdom : Integrable ((Ioc L R).indicator fun _ : ℝ ↦ B) v.measure :=
    (integrableOn_const (hs := hfin)).integrable_indicator measurableSet_Ioc
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ Ioc L R
  · rw [indicator_of_mem hz]
    exact hB z ⟨hz.1.le, hz.2⟩
  · have hgt : pathMaxAbs s ω < |z - x| := by
      by_contra hle
      have habs := abs_le.mp (not_lt.mp hle)
      exact hz ⟨by dsimp [L]; linarith [habs.1], by dsimp [R]; linarith [habs.2]⟩
    rw [wienerLocalTime_eq_zero_of_gt_pathMaxAbs hg le_rfl hgt, norm_zero, indicator_of_notMem hz]

lemma monotone_volkonskiiClock (v : StieltjesFunction ℝ) (x : ℝ) (ω : C(ℝ≥0, ℝ)) :
    Monotone (fun s : ℝ≥0 ↦ volkonskiiClock v x s ω) := fun s₁ s₂ hs ↦ by
  dsimp [volkonskiiClock]
  split_ifs with hω
  · exact NNReal.coe_le_coe.mpr hs
  · have hg := goodWienerPath_of_notMem hω
    refine mul_le_mul_of_nonneg_left (integral_mono
      (integrable_wienerLocalTime_stieltjes v x s₁ hg)
      (integrable_wienerLocalTime_stieltjes v x s₂ hg)
      fun z ↦ (wienerLocalTime ω (z - x)).mono hs) (by positivity)

/-- **Sample-path continuity of `volkonskiiClock`**: for every Stieltjes function `v`, initial
state `x : ℝ`, and trajectory `ω : C(ℝ≥0, ℝ)`, `s ↦ volkonskiiClock v x s ω` is continuous on
`ℝ≥0` and vanishes at `0`. -/
theorem continuous_volkonskiiClock (v : StieltjesFunction ℝ) (x : ℝ) (ω : C(ℝ≥0, ℝ)) :
    Continuous (fun s : ℝ≥0 ↦ volkonskiiClock v x s ω) := by
  by_cases hω : ω ∈ wienerBadSet
  · simp only [volkonskiiClock, hω, ↓reduceIte]; exact NNReal.continuous_coe
  · have hg := goodWienerPath_of_notMem hω
    simp only [volkonskiiClock, hω, ↓reduceIte]
    rw [continuous_iff_continuousAt]
    intro s₀
    let S : ℝ≥0 := s₀ + 1
    let L : ℝ := x - pathMaxAbs S ω - 1
    let R : ℝ := x + pathMaxAbs S ω + 1
    have : IsFiniteMeasure (v.measure.restrict (Ioc L R)) :=
      ⟨by simp [StieltjesFunction.measure_Ioc]⟩
    obtain ⟨B, hB⟩ := ((isCompact_Icc (a := L) (b := R)).prod
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := S))).exists_bound_of_continuousOn
      (hg.2.2.1.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).continuousOn
    have hcongr_S : ∀ s ∈ Iic S, ∫ z : ℝ, wienerLocalTime ω (z - x) s ∂v.measure =
        ∫ z in Ioc L R, wienerLocalTime ω (z - x) s ∂v.measure := fun s hs ↦ by
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ Ioc L R
      · simp [hz]
      · have hgt : pathMaxAbs S ω < |z - x| := by
          by_contra hle
          have habs := abs_le.mp (not_lt.mp hle)
          exact hz ⟨by dsimp [L]; linarith [habs.1], by dsimp [R]; linarith [habs.2]⟩
        dsimp only
        rw [wienerLocalTime_eq_zero_of_gt_pathMaxAbs hg hs hgt, indicator_of_notMem hz]
    have hcontOn : ContinuousOn
        (fun s : ℝ≥0 ↦ (1 / 2 : ℝ) * ∫ z in Ioc L R, wienerLocalTime ω (z - x) s ∂v.measure)
        (Icc 0 S) := by
      refine continuousOn_const.mul <| MeasureTheory.continuousOn_of_dominated
        (bound := fun _ ↦ B)
        (fun s _ ↦ (hg.2.2.1.comp ((continuous_id.sub (continuous_const (y := x))).prodMk
          (continuous_const (y := s)))).aestronglyMeasurable)
        (fun s hs ↦ (ae_restrict_mem measurableSet_Ioc).mono fun z hz ↦
          hB (z, s) ⟨⟨hz.1.le, hz.2⟩, hs⟩)
        (integrable_const B)
        (.of_forall fun z ↦ (hg.2.2.1.comp
          ((continuous_const (y := z - x)).prodMk continuous_id)).continuousOn)
    have hmem : Icc (0 : ℝ≥0) S ∈ 𝓝 s₀ := by
      have : Iic S = Icc (0 : ℝ≥0) S := by ext r; simp
      rw [← this]
      exact Iic_mem_nhds (lt_add_of_pos_right s₀ zero_lt_one)
    exact (hcontOn.congr fun s hs ↦ by rw [hcongr_S s hs.2]).continuousAt hmem

/-- **Sample-path strict monotonicity of `volkonskiiClock`**: when `v` is strictly increasing,
`s ↦ volkonskiiClock v x s ω` is strictly increasing on `ℝ≥0` for every `ω : C(ℝ≥0, ℝ)`. -/
theorem strictMono_volkonskiiClock {v : StieltjesFunction ℝ} (hv : StrictMono v) (x : ℝ)
    (ω : C(ℝ≥0, ℝ)) : StrictMono (fun s : ℝ≥0 ↦ volkonskiiClock v x s ω) := fun s₁ s₂ hs ↦ by
  by_cases hω : ω ∈ wienerBadSet
  · simp only [volkonskiiClock, hω, ↓reduceIte]; exact NNReal.coe_lt_coe.mpr hs
  · have hg := goodWienerPath_of_notMem hω
    have hle := monotone_volkonskiiClock v x ω hs.le
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    simp only [volkonskiiClock, hω, ↓reduceIte] at heq
    have hint1 := integrable_wienerLocalTime_stieltjes v x s₁ hg
    have hint2 := integrable_wienerLocalTime_stieltjes v x s₂ hg
    let d : ℝ → ℝ := fun z ↦ wienerLocalTime ω (z - x) s₂ - wienerLocalTime ω (z - x) s₁
    have hd_nn (z : ℝ) : 0 ≤ d z := sub_nonneg.mpr ((wienerLocalTime ω (z - x)).mono hs.le)
    have hd_cont : Continuous d :=
      (hg.2.2.1.comp ((continuous_id.sub continuous_const).prodMk continuous_const)).sub
        (hg.2.2.1.comp ((continuous_id.sub continuous_const).prodMk continuous_const))
    have hd_int : Integrable d v.measure := hint2.sub hint1
    have hd_zero : ∫ z : ℝ, d z ∂v.measure = 0 := by
      have hsub := integral_sub hint2 hint1
      change ∫ z : ℝ, d z ∂v.measure = _ at hsub
      linarith
    have hd_all_zero (y : ℝ) : wienerLocalTime ω y s₂ = wienerLocalTime ω y s₁ := by
      refine le_antisymm ?_ ((wienerLocalTime ω y).mono hs.le)
      by_contra hlt
      push Not at hlt
      let z₀ : ℝ := y + x
      have hz₀_pos : 0 < d z₀ := by dsimp [d, z₀]; rw [add_sub_cancel_right]; linarith
      obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hd_cont z₀ (d z₀ / 2) (half_pos hz₀_pos)
      have hlb_pt : ∀ z ∈ Ioc (z₀ - δ / 2) (z₀ + δ / 2), d z₀ / 2 ≤ d z := fun z hz ↦ by
        have hdist : dist z z₀ < δ := by
          rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have hb := hball z hdist
        rw [Real.dist_eq, abs_lt] at hb; linarith [hb.1]
      have hpos_v : 0 < v (z₀ + δ / 2) - v (z₀ - δ / 2) := sub_pos.mpr (hv (by linarith))
      have hfin : v.measure (Ioc (z₀ - δ / 2) (z₀ + δ / 2)) ≠ ⊤ := by
        simp [StieltjesFunction.measure_Ioc]
      have hle1 : ∫ _ in Ioc (z₀ - δ / 2) (z₀ + δ / 2), (d z₀ / 2) ∂v.measure ≤
          ∫ z in Ioc (z₀ - δ / 2) (z₀ + δ / 2), d z ∂v.measure :=
        setIntegral_mono_on (integrableOn_const (hs := hfin)) hd_int.integrableOn
          measurableSet_Ioc hlb_pt
      have hle2 : ∫ z in Ioc (z₀ - δ / 2) (z₀ + δ / 2), d z ∂v.measure ≤ ∫ z, d z ∂v.measure :=
        setIntegral_le_integral hd_int (.of_forall hd_nn)
      rw [setIntegral_const, smul_eq_mul, Measure.real, StieltjesFunction.measure_Ioc,
        ENNReal.toReal_ofReal hpos_v.le] at hle1
      have : 0 < (v (z₀ + δ / 2) - v (z₀ - δ / 2)) * (d z₀ / 2) := by positivity
      linarith
    have hocc1 := intervalIntegral_eq_integral_wienerLocalTime hg (measurable_const (a := (1 : ℝ)))
      (M := 1) (fun _ ↦ by norm_num : ∀ a, |(1 : ℝ)| ≤ 1) s₁
    have hocc2 := intervalIntegral_eq_integral_wienerLocalTime hg (measurable_const (a := (1 : ℝ)))
      (M := 1) (fun _ ↦ by norm_num : ∀ a, |(1 : ℝ)| ≤ 1) s₂
    simp only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      at hocc1 hocc2
    have heq_int : ∫ a : ℝ, wienerLocalTime ω a s₂ = ∫ a : ℝ, wienerLocalTime ω a s₁ :=
      integral_congr_ae (.of_forall fun a ↦ hd_all_zero a)
    have hs_lt : (s₁ : ℝ) < (s₂ : ℝ) := NNReal.coe_lt_coe.mpr hs
    linarith

lemma volkonskiiStoppingTime_le_iff (v : StieltjesFunction ℝ) (x : ℝ) (t u : ℝ≥0)
    (ω : C(ℝ≥0, ℝ)) :
    volkonskiiStoppingTime v x t ω ≤ (u : WithTop ℝ≥0) ↔
      (t : ℝ) ≤ volkonskiiClock v x u ω := by
  constructor
  · intro hle
    by_contra hnot
    push Not at hnot
    have hcont := (continuous_volkonskiiClock v x ω).tendsto u
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp hcont ((t : ℝ) - volkonskiiClock v x u ω)
      (sub_pos.mpr hnot)
    let ε : ℝ≥0 := ⟨δ / 2, (half_pos hδ).le⟩
    have hε_pos : (0 : ℝ≥0) < ε := NNReal.coe_pos.mp (half_pos hδ)
    have hdist : dist (u + ε) u < δ := by
      rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left]
      have hε_coe : (ε : ℝ) = δ / 2 := rfl
      rw [hε_coe, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have hlt : volkonskiiClock v x (u + ε) ω < (t : ℝ) := by
      have hb := hball hdist
      rw [Real.dist_eq, abs_lt] at hb; linarith [hb.2]
    have hlb : (u + ε : ℝ≥0) ≤ volkonskiiStoppingTime v x t ω := by
      refine le_sInf ?_
      rintro _ ⟨r, hr, rfl⟩
      rw [WithTop.coe_le_coe]
      by_contra hgt
      push Not at hgt
      exact (hlt.trans_le hr).not_ge (monotone_volkonskiiClock v x ω hgt.le)
    exact (not_le_of_gt (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right u hε_pos))) (hlb.trans hle)
  · intro ht
    exact sInf_le ⟨u, ht, rfl⟩

lemma volkonskiiStoppingTime_zero (v : StieltjesFunction ℝ) (x : ℝ) (ω : C(ℝ≥0, ℝ)) :
    volkonskiiStoppingTime v x 0 ω = 0 :=
  le_antisymm ((volkonskiiStoppingTime_le_iff v x 0 0 ω).mpr
    (by simp [volkonskiiClock_nonneg])) bot_le

lemma monotone_volkonskiiStoppingTime (v : StieltjesFunction ℝ) (x : ℝ) (ω : C(ℝ≥0, ℝ)) :
    Monotone (fun t : ℝ≥0 ↦ volkonskiiStoppingTime v x t ω) :=
  fun _ _ ht ↦ sInf_le_sInf (image_mono fun _ hr ↦ (NNReal.coe_le_coe.mpr ht).trans hr)

/-- When `s ↦ volkonskiiClock v x s ω` is strictly increasing and tends to `+∞`, it induces an
order-isomorphism `ℝ≥0 ≃o ℝ≥0` whose inverse evaluates `volkonskiiStoppingTime`. -/
noncomputable def volkonskiiOrderIso {v : StieltjesFunction ℝ} {x : ℝ} {ω : C(ℝ≥0, ℝ)}
    (hstrict : StrictMono (fun s : ℝ≥0 ↦ volkonskiiClock v x s ω))
    (htop : Tendsto (fun s : ℝ≥0 ↦ volkonskiiClock v x s ω) atTop atTop) : ℝ≥0 ≃o ℝ≥0 := by
  let Ann : ℝ≥0 → ℝ≥0 := fun s ↦ (volkonskiiClock v x s ω).toNNReal
  have hAnn_coe (s : ℝ≥0) : (Ann s : ℝ) = volkonskiiClock v x s ω :=
    Real.coe_toNNReal _ (volkonskiiClock_nonneg v x s ω)
  have hAnn_strict : StrictMono Ann := fun s₁ s₂ hs ↦ by
    rw [← NNReal.coe_lt_coe, hAnn_coe, hAnn_coe]; exact hstrict hs
  have hAnn_surj : Function.Surjective Ann := fun t ↦ by
    obtain ⟨b, hb⟩ := (htop.eventually_ge_atTop (t : ℝ)).exists
    have hcont_r : ContinuousOn (fun r : ℝ ↦ volkonskiiClock v x r.toNNReal ω) (Icc 0 (b : ℝ)) :=
      ((continuous_volkonskiiClock v x ω).comp continuous_real_toNNReal).continuousOn
    obtain ⟨r, _, hr_eq⟩ := intermediate_value_Icc b.coe_nonneg hcont_r
      ⟨by simp only [Real.toNNReal_zero, volkonskiiClock_zero]; exact t.coe_nonneg,
       by simp only [Real.toNNReal_coe]; exact hb⟩
    dsimp only at hr_eq
    exact ⟨r.toNNReal, NNReal.eq (by rw [hAnn_coe, hr_eq])⟩
  exact hAnn_strict.orderIsoOfSurjective Ann hAnn_surj

lemma volkonskiiOrderIso_apply {v : StieltjesFunction ℝ} {x : ℝ} {ω : C(ℝ≥0, ℝ)}
    (hstrict : StrictMono (fun s : ℝ≥0 ↦ volkonskiiClock v x s ω))
    (htop : Tendsto (fun s : ℝ≥0 ↦ volkonskiiClock v x s ω) atTop atTop) (s : ℝ≥0) :
    (volkonskiiOrderIso hstrict htop s : ℝ) = volkonskiiClock v x s ω :=
  Real.coe_toNNReal _ (volkonskiiClock_nonneg v x s ω)

lemma volkonskiiStoppingTime_eq_orderIso_symm {v : StieltjesFunction ℝ} {x : ℝ} {ω : C(ℝ≥0, ℝ)}
    (hstrict : StrictMono (fun s : ℝ≥0 ↦ volkonskiiClock v x s ω))
    (htop : Tendsto (fun s : ℝ≥0 ↦ volkonskiiClock v x s ω) atTop atTop) (t : ℝ≥0) :
    volkonskiiStoppingTime v x t ω = ((volkonskiiOrderIso hstrict htop).symm t : WithTop ℝ≥0) := by
  let e := volkonskiiOrderIso hstrict htop
  refine le_antisymm ?_ ?_
  · rw [volkonskiiStoppingTime_le_iff]
    have := e.apply_symm_apply t
    have hcoe := volkonskiiOrderIso_apply hstrict htop (e.symm t)
    change (e (e.symm t) : ℝ) = _ at hcoe
    rw [this] at hcoe
    exact hcoe.le
  · refine le_sInf ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [WithTop.coe_le_coe, e.symm_apply_le]
    rw [← NNReal.coe_le_coe, volkonskiiOrderIso_apply hstrict htop s]
    exact hs

lemma volkonskiiClock_stoppingTime_eq {v : StieltjesFunction ℝ} {x : ℝ} {ω : C(ℝ≥0, ℝ)}
    (hstrict : StrictMono (fun s : ℝ≥0 ↦ volkonskiiClock v x s ω))
    (htop : Tendsto (fun s : ℝ≥0 ↦ volkonskiiClock v x s ω) atTop atTop) (t : ℝ≥0) :
    volkonskiiClock v x ((volkonskiiStoppingTime v x t ω).untopD 0) ω = (t : ℝ) := by
  rw [volkonskiiStoppingTime_eq_orderIso_symm hstrict htop t]
  change volkonskiiClock v x ((volkonskiiOrderIso hstrict htop).symm t) ω = (t : ℝ)
  rw [← volkonskiiOrderIso_apply hstrict htop, OrderIso.apply_symm_apply]

/-- **Time-changed Volkonskii trajectory** $t \mapsto x + \omega(\tau_t^{v, x}(\omega))$ in
`C(ℝ≥0, ℝ)` when `volkonskiiClock v x · ω` is strictly increasing and diverges to `+∞`, defaulting
to `ContinuousMap.const ℝ≥0 x` otherwise. -/
noncomputable def volkonskiiPath (v : StieltjesFunction ℝ) (x : ℝ) (ω : C(ℝ≥0, ℝ)) :
    C(ℝ≥0, ℝ) := by
  classical
  exact if h : StrictMono (fun s : ℝ≥0 ↦ volkonskiiClock v x s ω) ∧
      Tendsto (fun s : ℝ≥0 ↦ volkonskiiClock v x s ω) atTop atTop then
    ⟨fun t ↦ x + ω ((volkonskiiStoppingTime v x t ω).untopD 0), by
      have heq : (fun t : ℝ≥0 ↦ x + ω ((volkonskiiStoppingTime v x t ω).untopD 0)) =
          fun t ↦ x + ω ((volkonskiiOrderIso h.1 h.2).symm t) :=
        funext fun t ↦ by rw [volkonskiiStoppingTime_eq_orderIso_symm h.1 h.2 t]; rfl
      rw [heq]
      exact continuous_const.add (ω.continuous.comp (volkonskiiOrderIso h.1 h.2).symm.continuous)⟩
  else ContinuousMap.const ℝ≥0 x

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.volkonskiiPath` when
`volkonskiiClock v x · ω` is strictly increasing and diverges to `+∞`. -/
lemma volkonskiiPath_apply_of_tendsto {v : StieltjesFunction ℝ} {x : ℝ} {ω : C(ℝ≥0, ℝ)}
    (hstrict : StrictMono (fun s : ℝ≥0 ↦ volkonskiiClock v x s ω))
    (htop : Tendsto (fun s : ℝ≥0 ↦ volkonskiiClock v x s ω) atTop atTop) (t : ℝ≥0) :
    volkonskiiPath v x ω t = x + ω ((volkonskiiStoppingTime v x t ω).untopD 0) := by
  simp [volkonskiiPath, hstrict, htop]

/-- **Volkonskii path-law family** $P^v_x = (X^{v, x})_* P_0$ on `C(ℝ≥0, ℝ)`. -/
@[expose] noncomputable def volkonskiiLaw (v : StieltjesFunction ℝ) (x : ℝ) : Measure C(ℝ≥0, ℝ) :=
  canonicalWienerMeasure.map (volkonskiiPath v x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.volkonskiiLaw`. -/
lemma volkonskiiLaw_def (v : StieltjesFunction ℝ) (x : ℝ) :
    volkonskiiLaw v x = canonicalWienerMeasure.map (volkonskiiPath v x) := rfl

lemma measurable_uncurry_cleanLocalTime (s : ℝ≥0) :
    Measurable (fun p : C(ℝ≥0, ℝ) × ℝ ↦ cleanLocalTime p.1 p.2 s) :=
  measurable_caratheodory_real (F := fun ω y ↦ cleanLocalTime ω y s)
    (fun y ↦ Measurable.ite measurableSet_wienerBadSet (measurable_const (a := (0 : ℝ)))
      (isBrownianLocalTime_wienerLocalTime.measurable_eval y s))
    (fun ω ↦ (continuous_cleanLocalTime_pair ω).comp
      (continuous_id.prodMk (continuous_const (y := s))))

lemma measurable_uncurry_volkonskiiClock (v : StieltjesFunction ℝ) (s : ℝ≥0) :
    Measurable (fun p : ℝ × C(ℝ≥0, ℝ) ↦ volkonskiiClock v p.1 s p.2) := by
  classical
  let fn (N : ℕ) (p : ℝ × C(ℝ≥0, ℝ)) : ℝ :=
    if p.2 ∈ wienerBadSet then (s : ℝ)
    else (1 / 2 : ℝ) * ∫ z in Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1),
      cleanLocalTime p.2 (z - p.1) s ∂v.measure
  have hfn_meas (N : ℕ) : Measurable (fn N) := by
    have : IsFiniteMeasure (v.measure.restrict (Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1))) :=
      ⟨by simp [StieltjesFunction.measure_Ioc]⟩
    have hj : Measurable (fun q : (ℝ × C(ℝ≥0, ℝ)) × ℝ ↦ cleanLocalTime q.1.2 (q.2 - q.1.1) s) :=
      (measurable_uncurry_cleanLocalTime s).comp
        (measurable_fst.snd.prodMk (measurable_snd.sub measurable_fst.fst))
    exact Measurable.ite (measurableSet_wienerBadSet.preimage measurable_snd)
      (measurable_const (a := (s : ℝ)))
      ((measurable_const (a := (1 / 2 : ℝ))).mul
        hj.stronglyMeasurable.integral_prod_right'.measurable)
  refine measurable_of_tendsto_metrizable hfn_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  by_cases hp : p.2 ∈ wienerBadSet
  · simp [fn, volkonskiiClock, hp]
  · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|p.1| + pathMaxAbs s p.2 + 1)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    dsimp [fn, volkonskiiClock]
    simp only [hp, ↓reduceIte]
    congr 1
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1)
    · simp [hz, cleanLocalTime, hp]
    · have hgt : pathMaxAbs s p.2 < |z - p.1| := by
        by_contra hle
        have habs := abs_le.mp (not_lt.mp hle)
        have h1 := abs_le.mp (le_rfl : |p.1| ≤ |p.1|)
        have hN_cast : |p.1| + pathMaxAbs s p.2 + 1 < (N : ℝ) :=
          hN₀.trans_le (by exact_mod_cast hN)
        exact hz ⟨by linarith, by linarith⟩
      dsimp only
      rw [wienerLocalTime_eq_zero_of_gt_pathMaxAbs (goodWienerPath_of_notMem hp) le_rfl hgt,
        indicator_of_notMem hz]

lemma measurable_uncurry_volkonskiiStoppingTime (v : StieltjesFunction ℝ) (t : ℝ≥0) :
    Measurable (fun p : ℝ × C(ℝ≥0, ℝ) ↦ volkonskiiStoppingTime v p.1 t p.2) := by
  refine measurable_of_Iic fun u ↦ ?_
  cases u with
  | top => simp
  | coe r =>
    change MeasurableSet
      {p : ℝ × C(ℝ≥0, ℝ) | volkonskiiStoppingTime v p.1 t p.2 ≤ (r : WithTop ℝ≥0)}
    have heq : {p : ℝ × C(ℝ≥0, ℝ) | volkonskiiStoppingTime v p.1 t p.2 ≤ (r : WithTop ℝ≥0)} =
        {p | (t : ℝ) ≤ volkonskiiClock v p.1 r p.2} := by
      ext p; exact volkonskiiStoppingTime_le_iff v p.1 t r p.2
    rw [heq]
    exact measurableSet_le (measurable_const (a := (t : ℝ)))
      (measurable_uncurry_volkonskiiClock v r)

lemma measurable_untopD_zero : Measurable (fun z : WithTop ℝ≥0 ↦ z.untopD 0) := by
  refine measurable_of_Iic fun r ↦ ?_
  have hset : (fun z : WithTop ℝ≥0 ↦ z.untopD 0) ⁻¹' Iic r = Iic (r : WithTop ℝ≥0) ∪ {⊤} := by
    ext z
    change z.untopD 0 ≤ r ↔ z ≤ (r : WithTop ℝ≥0) ∨ z = ⊤
    cases z with
    | top => exact iff_of_true (zero_le (a := r)) (Or.inr rfl)
    | coe a => exact ⟨fun h ↦ Or.inl (WithTop.coe_le_coe.mpr h),
        fun h ↦ h.elim WithTop.coe_le_coe.mp fun htop ↦ nomatch htop⟩
  rw [hset]
  exact measurableSet_Iic.union (measurableSet_singleton ⊤)

/-- **Stopping-time measurability of `volkonskiiStoppingTime`**: for every Stieltjes function `v`,
initial state `x : ℝ`, and horizon `t : ℝ≥0`, `volkonskiiStoppingTime v x t` is a stopping time
with respect to `augFiltration`. -/
theorem isStoppingTime_volkonskiiStoppingTime (v : StieltjesFunction ℝ) (x : ℝ) (t : ℝ≥0) :
    IsStoppingTime augFiltration (volkonskiiStoppingTime v x t) := fun u ↦ by
  have heq : {ω : C(ℝ≥0, ℝ) | volkonskiiStoppingTime v x t ω ≤ (u : WithTop ℝ≥0)} =
      {ω | (t : ℝ) ≤ volkonskiiClock v x u ω} := by
    ext ω; exact volkonskiiStoppingTime_le_iff v x t u ω
  rw [heq]
  have hclock_meas : Measurable[augFiltration u] (volkonskiiClock v x u) := by
    let fn (N : ℕ) (ω : C(ℝ≥0, ℝ)) : ℝ :=
      (1 / 2 : ℝ) * ∫ z in Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1),
        cleanLocalTime ω (z - x) u ∂v.measure
    have hfn_m (N : ℕ) : Measurable[augFiltration u] (fn N) := by
      let _ : MeasurableSpace C(ℝ≥0, ℝ) := augFiltration u
      have : IsFiniteMeasure (v.measure.restrict (Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1))) :=
        ⟨by simp [StieltjesFunction.measure_Ioc]⟩
      have hj : @Measurable (C(ℝ≥0, ℝ) × ℝ) ℝ ((augFiltration u).prod inferInstance) inferInstance
          (fun q ↦ cleanLocalTime q.1 (q.2 - x) u) :=
        measurable_caratheodory_real (F := fun ω z ↦ cleanLocalTime ω (z - x) u)
          (fun z ↦ measurable_augFiltration_cleanLocalTime (z - x) u)
          (fun ω ↦ (continuous_cleanLocalTime_pair ω).comp
            ((continuous_id.sub (continuous_const (y := x))).prodMk (continuous_const (y := u))))
      exact (measurable_const (a := (1 / 2 : ℝ))).mul
        hj.stronglyMeasurable.integral_prod_right'.measurable
    let gLim : C(ℝ≥0, ℝ) → ℝ := fun ω ↦
      (liminf (fun N ↦ ENNReal.ofReal (fn N ω)) atTop).toReal
    have hgLim_m : Measurable[augFiltration u] gLim := by
      let _ : MeasurableSpace C(ℝ≥0, ℝ) := augFiltration u
      exact (Measurable.liminf fun N ↦ (hfn_m N).ennreal_ofReal).ennreal_toReal
    refine measurable_augFiltration_of_ae_eq u
      ((measurable_uncurry_volkonskiiClock v u).comp
        ((measurable_const (a := x)).prodMk measurable_id))
      hgLim_m ?_
    filter_upwards [ae_notMem_wienerBadSet] with ω hω
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|x| + pathMaxAbs u ω + 1)
    have hev : (fun N ↦ ENNReal.ofReal (fn N ω)) =ᶠ[atTop]
        fun _ ↦ ENNReal.ofReal (volkonskiiClock v x u ω) := by
      filter_upwards [eventually_ge_atTop N₀] with N hN
      congr 1
      dsimp [fn, volkonskiiClock]
      simp only [hω, ↓reduceIte]
      congr 1
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1)
      · simp [hz, cleanLocalTime, hω]
      · have hgt : pathMaxAbs u ω < |z - x| := by
          by_contra hle
          have habs := abs_le.mp (not_lt.mp hle)
          have h1 := abs_le.mp (le_rfl : |x| ≤ |x|)
          have hN_cast : |x| + pathMaxAbs u ω + 1 < (N : ℝ) :=
            hN₀.trans_le (by exact_mod_cast hN)
          exact hz ⟨by linarith, by linarith⟩
        dsimp only
        rw [wienerLocalTime_eq_zero_of_gt_pathMaxAbs (goodWienerPath_of_notMem hω) le_rfl hgt,
          indicator_of_notMem hz]
    simp only [gLim, liminf_congr hev, liminf_const,
      ENNReal.toReal_ofReal (volkonskiiClock_nonneg v x u ω)]
  let _ : MeasurableSpace C(ℝ≥0, ℝ) := augFiltration u
  exact measurableSet_le (measurable_const (a := (t : ℝ))) hclock_meas

end VolkonskiiDefinitions

/-! ### 4. First Ray–Knight divergence of `volkonskiiClock` and trajectory measurability -/

section RayKnightDivergence

private lemma ae_tendsto_wienerLocalTime_atTop_of_nonpos {y : ℝ} (hy : y ≤ 0) :
    ∀ᵐ ω ∂canonicalWienerMeasure,
      Tendsto (fun n : ℕ ↦ wienerLocalTime ω y (n : ℝ≥0)) atTop atTop := by
  let P₀ := canonicalWienerMeasure
  have hB₀ := isBrownianReal_eval_canonicalWienerMeasure
  have hnull_K (K : ℕ) :
      P₀ {ω | ∀ n : ℕ, wienerLocalTime ω y (n : ℝ≥0) ≤ (K : ℝ) + 1} = 0 := by
    let Km : ℝ := (K : ℝ) + 1
    have hKm_pos : 0 < Km := by positivity
    by_contra hne_zero
    have hpos_m : 0 < (P₀ {ω | ∀ n : ℕ, wienerLocalTime ω y (n : ℝ≥0) ≤ Km}).toReal :=
      ENNReal.toReal_pos hne_zero (measure_lt_top P₀ _).ne
    let ε : ℝ := (P₀ {ω | ∀ n : ℕ, wienerLocalTime ω y (n : ℝ≥0) ≤ Km}).toReal / 2
    have hε : 0 < ε := half_pos hpos_m
    let R : ℝ := (2 * Real.sqrt Km / ε) ^ 2 + 1
    have hR_pos : 0 < R := by positivity
    let a : ℝ := -y + R
    have ha_pos : 0 < a := by dsimp [a]; linarith
    have hx_mem : R ∈ Icc (0 : ℝ) a := ⟨hR_pos.le, by dsimp [a]; linarith⟩
    let xR : Icc (0 : ℝ) a := ⟨R, hx_mem⟩
    let P' := P₀.prod P₀
    let W₁ : ℝ≥0 → C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ := fun t p ↦ p.1 t
    let W₂ : ℝ≥0 → C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ := fun t p ↦ p.2 t
    have hW₁ : IsBrownianReal W₁ P' :=
      ⟨⟨fun I ↦ (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw I).comp
        measurePreserving_fst.hasLaw⟩, .of_forall fun p ↦ p.1.continuous⟩
    have hW₂ : IsBrownianReal W₂ P' :=
      ⟨⟨fun I ↦ (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw I).comp
        measurePreserving_snd.hasLaw⟩, .of_forall fun p ↦ p.2.continuous⟩
    have hm_pi : Measurable (fun (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ w t) :=
      Measurable.of_eval fun t ↦ ContinuousMap.measurable_eval t
    have hInd : IndepFun (fun p t ↦ W₁ t p) (fun p t ↦ W₂ t p) P' :=
      (indepFun_prod hm_pi hm_pi)
    have hrk := first_ray_knight_eval ha_pos hB₀
      (hB₀.isBrownianLocalTime_displacedLocalTime a) hW₁ hW₂ hInd xR
    have hRa : R - a = y := by dsimp [a]; ring
    let fL : C(ℝ≥0, ℝ) → ℝ := fun ω ↦
      displacedBrownianLocalTime P₀ (fun t w ↦ w t) a ω xR
        ((brownianZeroHittingTime a (fun t w ↦ w t) ω).untopD 0)
    have hfL_ae : AEMeasurable fL P₀ :=
      (hB₀.isBrownianLocalTime_displacedLocalTime a).aemeasurable_eval_stopped (xR : ℝ)
        (measurable_untopD_zero.comp_aemeasurable
          (hB₀.aemeasurable_brownianZeroHittingTime ha_pos.le))
    have hsub_ae : {ω | ∀ n : ℕ, wienerLocalTime ω y (n : ℝ≥0) ≤ Km} ≤ᵐ[P₀]
        fL ⁻¹' Iic Km := by
      filter_upwards [hB₀.ae_brownianZeroHittingTime_lt_top ha_pos.le] with ω _ hall
      obtain ⟨N, hN⟩ := exists_nat_ge ((brownianZeroHittingTime a (fun t w ↦ w t) ω).untopD 0)
      change wienerLocalTime ω (R - a) _ ≤ Km
      rw [hRa]
      exact ((wienerLocalTime ω y).mono hN).trans (hall N)
    have hle1 : P₀ {ω | ∀ n : ℕ, wienerLocalTime ω y (n : ℝ≥0) ≤ Km} ≤
        (P₀.map fL) (Iic Km) := by
      rw [Measure.map_apply_of_aemeasurable hfL_ae measurableSet_Iic]
      exact measure_mono_ae hsub_ae
    let fR : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ := fun p ↦
      (W₁ R.toNNReal p) ^ 2 + (W₂ R.toNNReal p) ^ 2
    have hfR_meas : Measurable fR :=
      (((ContinuousMap.measurable_eval R.toNNReal).comp measurable_fst).pow_const 2).add
        (((ContinuousMap.measurable_eval R.toNNReal).comp measurable_snd).pow_const 2)
    have hmap_eq : P₀.map fL = P'.map fR := hrk
    rw [hmap_eq, Measure.map_apply hfR_meas measurableSet_Iic] at hle1
    have hle2 : P' (fR ⁻¹' Iic Km) ≤
        (gaussianReal 0 R.toNNReal) (Icc (-Real.sqrt Km) (Real.sqrt Km)) := by
      have hlaw1 : HasLaw (fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦ p.1 R.toNNReal)
          (gaussianReal 0 R.toNNReal) P' :=
        (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw_eval R.toNNReal).fun_comp
          measurePreserving_fst.hasLaw
      have hm1 : Measurable (fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦ p.1 R.toNNReal) :=
        (ContinuousMap.measurable_eval R.toNNReal).comp measurable_fst
      rw [← hlaw1.map_eq, Measure.map_apply hm1 measurableSet_Icc]
      refine measure_mono fun p hp ↦ ?_
      have hsq : (p.1 R.toNNReal) ^ 2 ≤ Km := by
        have hp' : (p.1 R.toNNReal) ^ 2 + (p.2 R.toNNReal) ^ 2 ≤ Km := hp
        nlinarith [sq_nonneg (p.2 R.toNNReal)]
      exact abs_le.mp ((Real.sqrt_sq_eq_abs _).symm.trans_le
        (Real.sqrt_le_sqrt hsq))
    have hR_ne : R.toNNReal ≠ 0 :=
      (NNReal.coe_pos.mp (by rw [Real.coe_toNNReal R hR_pos.le]; exact hR_pos)).ne'
    have hgauss_le : (gaussianReal 0 R.toNNReal) (Icc (-Real.sqrt Km) (Real.sqrt Km)) ≤
        ENNReal.ofReal ε := by
      rw [gaussianReal_apply_eq_integral 0 hR_ne]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpdf_le (z : ℝ) : gaussianPDFReal 0 R.toNNReal z ≤ (Real.sqrt R)⁻¹ := by
        rw [gaussianPDFReal_def, Real.coe_toNNReal R hR_pos.le]
        have hexp : Real.exp (-(z - 0) ^ 2 / (2 * R)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
        have h2pi : R ≤ 2 * Real.pi * R := by nlinarith [Real.two_le_pi]
        have hinv : (Real.sqrt (2 * Real.pi * R))⁻¹ ≤ (Real.sqrt R)⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr hR_pos) (Real.sqrt_le_sqrt h2pi)
        calc (Real.sqrt (2 * Real.pi * R))⁻¹ * Real.exp (-(z - 0) ^ 2 / (2 * R))
            ≤ (Real.sqrt (2 * Real.pi * R))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ ≤ (Real.sqrt R)⁻¹ := by linarith
      have hint_le : ∫ z in Icc (-Real.sqrt Km) (Real.sqrt Km), gaussianPDFReal 0 R.toNNReal z ≤
          ∫ _ in Icc (-Real.sqrt Km) (Real.sqrt Km), (Real.sqrt R)⁻¹ :=
        setIntegral_mono_on (integrable_gaussianPDFReal 0 R.toNNReal).integrableOn
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun z _ ↦ hpdf_le z
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith [Real.sqrt_nonneg Km]),
        smul_eq_mul] at hint_le
      have hR_sqrt : 2 * Real.sqrt Km / ε < Real.sqrt R := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt Km / ε)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp [R]; linarith)
      have hmul : (Real.sqrt Km - -Real.sqrt Km) * (Real.sqrt R)⁻¹ ≤ ε := by
        rw [sub_neg_eq_add, ← two_mul, ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hR_pos)]
        have := (div_lt_iff₀ hε).mp hR_sqrt
        linarith
      exact hint_le.trans hmul
    have htot := (hle1.trans hle2).trans hgauss_le
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
    rw [ENNReal.toReal_ofReal hε.le] at hto
    dsimp [ε] at hto
    linarith
  have hall := ae_all_iff.mpr fun K : ℕ ↦ compl_mem_ae_iff.mpr (hnull_K K)
  filter_upwards [hall] with ω hω
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨K, hK⟩ := exists_nat_gt b
  have hex : ∃ n : ℕ, (K : ℝ) + 1 < wienerLocalTime ω y (n : ℝ≥0) := by
    by_contra hnot
    push Not at hnot
    exact hω K hnot
  obtain ⟨n₀, hn₀⟩ := hex
  exact ⟨n₀, fun n hn ↦ (hK.le.trans (by linarith)).trans ((wienerLocalTime ω y).mono
    (Nat.cast_le.mpr hn))⟩

private lemma measurePreserving_neg_canonicalWienerMeasure :
    MeasurePreserving (fun ω : C(ℝ≥0, ℝ) ↦ -ω) canonicalWienerMeasure canonicalWienerMeasure := by
  have hcont : Continuous (fun ω : C(ℝ≥0, ℝ) ↦ -ω) := continuous_neg
  refine ⟨hcont.measurable, ?_⟩
  have : IsProbabilityMeasure (canonicalWienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ -ω)) :=
    ⟨by rw [Measure.map_apply hcont.measurable .univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun I ↦ ?_
  have heval : ContinuousMap.evalFinset I = fun ω : C(ℝ≥0, ℝ) ↦ I.restrict (ω ·) :=
    funext (ContinuousMap.evalFinset_def I)
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset I) hcont.measurable, heval]
  exact (isPreBrownianReal_eval_canonicalWienerMeasure.neg.hasLaw I).map_eq.trans
    (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw I).map_eq.symm

private lemma ae_tendsto_wienerLocalTime_atTop (y : ℝ) :
    ∀ᵐ ω ∂canonicalWienerMeasure,
      Tendsto (fun n : ℕ ↦ wienerLocalTime ω y (n : ℝ≥0)) atTop atTop := by
  rcases le_or_gt y 0 with hy | hy
  · exact ae_tendsto_wienerLocalTime_atTop_of_nonpos hy
  · have hmp := measurePreserving_neg_canonicalWienerMeasure
    have hL_neg : IsBrownianLocalTime canonicalWienerMeasure wienerCoord
        (fun ω a ↦ wienerLocalTime (-ω) (-a)) := by
      have hL := isBrownianLocalTime_wienerLocalTime
      refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hasOccupationDensity_iff]
        filter_upwards [hmp.quasiMeasurePreserving.ae (hasOccupationDensity_iff.mp hL.occ)] with
          ω hocc g hg t
        let g' : ℝ≥0 × ℝ → ℝ≥0∞ := fun p ↦ g (p.1, -p.2)
        have h1 := hocc g' (hg.comp (measurable_fst.prodMk measurable_snd.neg)) t
        have htrans : ∫⁻ a : ℝ, (∫⁻ s in Icc 0 t, g (s, a) ∂(wienerLocalTime (-ω) (-a)).measure)
            ∂volume = ∫⁻ b : ℝ, (∫⁻ s in Icc 0 t, g' (s, b) ∂(wienerLocalTime (-ω) b).measure)
            ∂volume := by
          rw [← MeasureTheory.lintegral_neg_eq_self
            (fun b : ℝ ↦ ∫⁻ s in Icc 0 t, g' (s, b) ∂(wienerLocalTime (-ω) b).measure)]
          exact lintegral_congr fun a ↦ by simp [g']
        exact (lintegral_congr fun s ↦ by simp [g', wienerCoord]).trans (h1.trans htrans.symm)
      · exact (hmp.quasiMeasurePreserving.ae hL.zero).mono fun ω h0 a ↦ h0 (-a)
      · exact (hmp.quasiMeasurePreserving.ae hL.jointlyContinuous).mono fun ω hc ↦
          hc.comp (continuous_fst.neg.prodMk continuous_snd)
      · exact fun a t ↦ (hL.measurable_eval (-a) t).comp continuous_neg.measurable
      · exact (hmp.quasiMeasurePreserving.ae hL.support).mono fun ω hs a u₁ u₂ hu havoid ↦
          hs (-a) u₁ u₂ hu fun r hr heq ↦ havoid r hr (neg_inj.mp (by simpa using heq))
    have hae_eq := isBrownianLocalTime_wienerLocalTime.ae_eq_of_isBrownianLocalTime hL_neg
    have hneg_div := hmp.quasiMeasurePreserving.ae
      (ae_tendsto_wienerLocalTime_atTop_of_nonpos (neg_nonpos.mpr hy.le))
    filter_upwards [hae_eq, hneg_div] with ω heq hdiv
    exact hdiv.congr fun n ↦ (heq y n).symm

/-- **First Ray–Knight divergence of `volkonskiiClock`**: when `v` is strictly increasing,
`s ↦ volkonskiiClock v x s ω` diverges to `+∞` as `s → +∞` for `canonicalWienerMeasure`-almost
every `ω`. -/
theorem ae_tendsto_volkonskiiClock_atTop {v : StieltjesFunction ℝ} (hv : StrictMono v) (x : ℝ) :
    ∀ᵐ ω ∂canonicalWienerMeasure,
      Tendsto (fun s : ℝ≥0 ↦ volkonskiiClock v x s ω) atTop atTop := by
  let P₀ := canonicalWienerMeasure
  let μ : Measure ℝ := v.measure.restrict (Ioc x (x + 1))
  have : IsFiniteMeasure μ := ⟨by simp [μ, StieltjesFunction.measure_Ioc]⟩
  have hμ_pos : 0 < μ univ := by
    rw [Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc, ENNReal.ofReal_pos]
    exact sub_pos.mpr (hv (lt_add_one x))
  let D : Set (C(ℝ≥0, ℝ) × ℝ) :=
    ⋃ K : ℕ, ⋂ n : ℕ, {p | cleanLocalTime p.1 (p.2 - x) (n : ℝ≥0) ≤ (K : ℝ)}
  have hD_meas : MeasurableSet D :=
    MeasurableSet.iUnion fun K ↦ MeasurableSet.iInter fun n ↦
      measurableSet_le ((measurable_uncurry_cleanLocalTime n).comp
        (measurable_fst.prodMk (measurable_snd.sub (measurable_const (a := x)))))
        (measurable_const (a := (K : ℝ)))
  have hprod_zero : (P₀.prod μ) D = 0 := by
    rw [Measure.prod_apply_symm hD_meas]
    refine (lintegral_eq_zero_iff
      (measurable_measure_prodMk_left (hD_meas.preimage measurable_swap))).mpr
      (.of_forall fun z ↦ ?_)
    refine measure_mono_null (t := wienerBadSet ∪
      {ω | ¬ Tendsto (fun n : ℕ ↦ wienerLocalTime ω (z - x) (n : ℝ≥0)) atTop atTop})
      (fun ω hω ↦ ?_)
      (measure_union_null measure_wienerBadSet
        (ae_iff.mp (ae_tendsto_wienerLocalTime_atTop (z - x))))
    by_cases hb : ω ∈ wienerBadSet
    · exact Or.inl hb
    · refine Or.inr fun hdiv ↦ ?_
      obtain ⟨K, hK⟩ := mem_iUnion.mp hω
      obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hdiv ((K : ℝ) + 1))
      have hle : cleanLocalTime ω (z - x) (N : ℝ≥0) ≤ (K : ℝ) := mem_iInter.mp hK N
      simp only [cleanLocalTime, hb, ↓reduceIte] at hle
      linarith [hN N le_rfl]
  have hae_ω : ∀ᵐ ω ∂P₀, μ (Prod.mk ω ⁻¹' D) = 0 := by
    rw [Measure.prod_apply hD_meas] at hprod_zero
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left hD_meas)).mp hprod_zero
  filter_upwards [ae_notMem_wienerBadSet, hae_ω] with ω hω hμ_null
  have hg := goodWienerPath_of_notMem hω
  have hae_z : ∀ᵐ z ∂μ, Tendsto (fun n : ℕ ↦ ENNReal.ofReal (wienerLocalTime ω (z - x) (n : ℝ≥0)))
      atTop (𝓝 ⊤) := by
    filter_upwards [compl_mem_ae_iff.mpr hμ_null] with z hz
    have hdiv : Tendsto (fun n : ℕ ↦ wienerLocalTime ω (z - x) (n : ℝ≥0)) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro b
      obtain ⟨K, hK⟩ := exists_nat_gt b
      have hex : ∃ n : ℕ, (K : ℝ) < cleanLocalTime ω (z - x) (n : ℝ≥0) := by
        by_contra hnot
        push Not at hnot
        exact hz (mem_iUnion.mpr ⟨K, mem_iInter.mpr hnot⟩)
      obtain ⟨n₀, hn₀⟩ := hex
      simp only [cleanLocalTime, hω, ↓reduceIte] at hn₀
      exact ⟨n₀, fun n hn ↦ (hK.le.trans hn₀.le).trans
        ((wienerLocalTime ω (z - x)).mono (Nat.cast_le.mpr hn))⟩
    exact ENNReal.tendsto_ofReal_atTop.comp hdiv
  have hsup_top : (⨆ n : ℕ, ∫⁻ z, ENNReal.ofReal (wienerLocalTime ω (z - x) (n : ℝ≥0)) ∂μ) = ⊤ := by
    rw [← lintegral_iSup
      (f := fun (n : ℕ) (z : ℝ) ↦ ENNReal.ofReal (wienerLocalTime ω (z - x) (n : ℝ≥0)))
      (fun n ↦ (hg.2.2.1.comp ((continuous_id.sub (continuous_const (y := x))).prodMk
        (continuous_const (y := (n : ℝ≥0))))).measurable.ennreal_ofReal)
      (fun m n hmn z ↦ ENNReal.ofReal_le_ofReal
        ((wienerLocalTime ω (z - x)).mono (Nat.cast_le.mpr hmn)))]
    have hae_sup : (fun z ↦ ⨆ n : ℕ, ENNReal.ofReal (wienerLocalTime ω (z - x) (n : ℝ≥0))) =ᵐ[μ]
        fun _ ↦ (⊤ : ℝ≥0∞) :=
      hae_z.mono fun z hz ↦ tendsto_nhds_unique
        (tendsto_atTop_ciSup (fun m n hmn ↦ ENNReal.ofReal_le_ofReal
          ((wienerLocalTime ω (z - x)).mono (Nat.cast_le.mpr hmn))) ⟨⊤, fun _ _ ↦ le_top⟩) hz
    rw [lintegral_congr_ae hae_sup, lintegral_const, ENNReal.top_mul hμ_pos.ne']
  rw [tendsto_atTop_atTop]
  intro M
  have hlt_sup : ENNReal.ofReal (2 * max M 0 + 1) <
      ⨆ n : ℕ, ∫⁻ z, ENNReal.ofReal (wienerLocalTime ω (z - x) (n : ℝ≥0)) ∂μ := by
    rw [hsup_top]; exact ENNReal.ofReal_lt_top
  obtain ⟨N, hN⟩ := lt_iSup_iff.mp hlt_sup
  refine ⟨(N : ℝ≥0), fun s hs ↦ ?_⟩
  have hint_N := integrable_wienerLocalTime_stieltjes v x (N : ℝ≥0) hg
  rw [← ofReal_integral_eq_lintegral_ofReal hint_N.integrableOn
    (.of_forall fun z ↦ wienerLocalTime_nonneg_of_good hg (z - x) N),
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at hN
  have hle_full : ∫ z in Ioc x (x + 1), wienerLocalTime ω (z - x) (N : ℝ≥0) ∂v.measure ≤
      ∫ z, wienerLocalTime ω (z - x) (N : ℝ≥0) ∂v.measure :=
    setIntegral_le_integral hint_N (.of_forall fun z ↦ wienerLocalTime_nonneg_of_good hg (z - x) N)
  have hAN : M ≤ volkonskiiClock v x (N : ℝ≥0) ω := by
    simp only [volkonskiiClock, hω, ↓reduceIte]
    linarith [le_max_left M 0]
  exact hAN.trans (monotone_volkonskiiClock v x ω hs)

lemma ae_volkonskiiStoppingTime_lt_top {v : StieltjesFunction ℝ} (hv : StrictMono v) (x : ℝ)
    (t : ℝ≥0) : ∀ᵐ ω ∂canonicalWienerMeasure, volkonskiiStoppingTime v x t ω < ⊤ := by
  filter_upwards [ae_tendsto_volkonskiiClock_atTop hv x] with ω htop
  rw [volkonskiiStoppingTime_eq_orderIso_symm (strictMono_volkonskiiClock hv x ω) htop t]
  exact WithTop.coe_lt_top _

lemma measurable_uncurry_volkonskiiPath {v : StieltjesFunction ℝ} (hv : StrictMono v) :
    Measurable (fun p : ℝ × C(ℝ≥0, ℝ) ↦ volkonskiiPath v p.1 p.2) := by
  classical
  have hset : {p : ℝ × C(ℝ≥0, ℝ) | StrictMono (fun s : ℝ≥0 ↦ volkonskiiClock v p.1 s p.2) ∧
      Tendsto (fun s : ℝ≥0 ↦ volkonskiiClock v p.1 s p.2) atTop atTop} =
      ⋂ K : ℕ, ⋃ n : ℕ, {p | (K : ℝ) ≤ volkonskiiClock v p.1 (n : ℝ≥0) p.2} := by
    ext p
    simp only [mem_ofPred_eq, strictMono_volkonskiiClock hv p.1 p.2, true_and,
      mem_iInter, mem_iUnion]
    constructor
    · intro htop K
      obtain ⟨s, hs⟩ := (htop.eventually_ge_atTop (K : ℝ)).exists
      obtain ⟨n, hn⟩ := exists_nat_ge s
      exact ⟨n, hs.trans (monotone_volkonskiiClock v p.1 p.2 hn)⟩
    · intro hall
      rw [tendsto_atTop_atTop]; intro b
      obtain ⟨K, hK⟩ := exists_nat_gt b
      obtain ⟨n, hn⟩ := hall K
      exact ⟨(n : ℝ≥0), fun s hs ↦ (hK.le.trans hn).trans (monotone_volkonskiiClock v p.1 p.2 hs)⟩
  have hm_good : MeasurableSet {p : ℝ × C(ℝ≥0, ℝ) |
      StrictMono (fun s : ℝ≥0 ↦ volkonskiiClock v p.1 s p.2) ∧
      Tendsto (fun s : ℝ≥0 ↦ volkonskiiClock v p.1 s p.2) atTop atTop} := by
    rw [hset]
    exact MeasurableSet.iInter fun K ↦ MeasurableSet.iUnion fun n ↦
      measurableSet_le (measurable_const (a := (K : ℝ)))
        (measurable_uncurry_volkonskiiClock v (n : ℝ≥0))
  refine (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ ?_
  have hev : (fun p : ℝ × C(ℝ≥0, ℝ) ↦ volkonskiiPath v p.1 p.2 t) = fun p ↦
      if p ∈ {q : ℝ × C(ℝ≥0, ℝ) | StrictMono (fun s : ℝ≥0 ↦ volkonskiiClock v q.1 s q.2) ∧
        Tendsto (fun s : ℝ≥0 ↦ volkonskiiClock v q.1 s q.2) atTop atTop} then
        p.1 + p.2 ((volkonskiiStoppingTime v p.1 t p.2).untopD 0)
      else p.1 := by
    ext p; dsimp [volkonskiiPath]; split_ifs <;> rfl
  rw [hev]
  refine Measurable.ite hm_good (measurable_fst.add ?_) measurable_fst
  exact continuous_eval.measurable.comp (measurable_snd.prodMk
    (measurable_untopD_zero.comp (measurable_uncurry_volkonskiiStoppingTime v t)))

end RayKnightDivergence

end PaperLib.ProbabilityTheory
