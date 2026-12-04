/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.FellerVolkonskiiMarkov

import PaperLib.Probability.BrownianMotion.RayKnight.TanakaFormula
import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoProcess
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Martingale.OptionalSampling
import TauCeti.Probability.Martingale.Basic

/-!
# Volkonskii–Itô–McKean Martingale Problem and Existence of Natural-Scale Feller Diffusions

Building on `PaperLib.Probability.Diffusion.FellerVolkonskiiMarkov`, this module proves that for
every strictly increasing speed Stieltjes function `v : StieltjesFunction ℝ`, the Volkonskii
time-changed path-law family `volkonskiiLaw v` solves Feller's generalized generator martingale
problem `IsFellerDiffusion StieltjesFunction.id v`, establishing
`exists_isFellerDiffusion_naturalScale` under standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.isFellerDiffusion_volkonskiiLaw`: `volkonskiiLaw v` satisfies
  `IsFellerDiffusion StieltjesFunction.id v` for every strictly increasing `v`.
* `PaperLib.ProbabilityTheory.exists_isFellerDiffusion_naturalScale`: existence of a continuous-path
  Feller diffusion law family on natural scale for every strictly increasing `v`.

## References

* [V. A. Volkonskii, *Random substitution of time in strong Markov processes*][volkonskii1958]
  (1958), Theory Probab. Appl. **3**, 310–326, doi:10.1137/1103025.
* [K. Itô, H. P. McKean Jr., *Diffusion Processes and their Sample Paths*][itomckean1965] (1965),
  Grundlehren der mathematischen Wissenschaften **125**, Springer, Ch. 5,
  ISBN 978-3-540-60629-1.
* [E. B. Dynkin, *Markov Processes*, Vols. I–II][dynkin1965] (1965), Grundlehren der
  mathematischen Wissenschaften **121–122**, Springer, Ch. 15–16, ISBN 978-3-662-00031-1.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Springer,
  Theorem 33.9, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.

## Tags

Feller diffusion, Volkonskii time change, Tanaka mollifier, Itô formula, martingale problem
-/

public section

open Filter MeasureTheory Set TopologicalSpace TauCeti
open _root_.ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Stopped-mollifier Itô martingale problem and `isFellerDiffusion_volkonskiiLaw` -/

section MartingaleProblem

private lemma pathFiltration_eq_comap_pathStop (s : ℝ≥0) :
    pathFiltration ℝ s = MeasurableSpace.comap (pathStop (S := ℝ) s) inferInstance := by
  refine le_antisymm ?_ (measurable_pathStop_pathFiltration s).comap_le
  rw [pathFiltration_def, Filtration.natural, iSup_le_iff]; intro r; rw [iSup_le_iff]; intro hrs
  have heq : (fun ω : C(ℝ≥0, ℝ) ↦ ω r) = (fun ω : C(ℝ≥0, ℝ) ↦ ω r) ∘ pathStop s := by
    ext ω; simp [pathStop_apply, min_eq_left hrs]
  rw [heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (ContinuousMap.measurable_eval r).comap_le
private lemma martingale_of_markov_zero_integral {P : ℝ → Measure C(ℝ≥0, ℝ)}
    (hMarkov : IsMarkovPathLawFamily P) {f h : ℝ → ℝ} (hf_cont : Continuous f)
    (hh_cont : Continuous h) {Mf Mh : ℝ} (hf_bdd : ∀ y, |f y| ≤ Mf) (hh_bdd : ∀ y, |h y| ≤ Mh)
    (hzero : ∀ (y : ℝ) (t : ℝ≥0),
      ∫ ξ, (f (ξ t) - f (ξ 0) - ∫ r in (0 : ℝ)..(t : ℝ), h (ξ r.toNNReal)) ∂P y = 0)
    (x : ℝ) :
    Martingale (fun (t : ℝ≥0) (ξ : C(ℝ≥0, ℝ)) ↦
      f (ξ t) - f (ξ 0) - ∫ r in (0 : ℝ)..(t : ℝ), h (ξ r.toNNReal))
      (pathFiltration ℝ) (P x) := by
  have := hMarkov.isProbabilityMeasure x
  have hMf0 : 0 ≤ Mf := (abs_nonneg _).trans (hf_bdd 0)
  have hMh0 : 0 ≤ Mh := (abs_nonneg _).trans (hh_bdd 0)
  let M : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ξ ↦
    f (ξ t) - f (ξ 0) - ∫ r in (0 : ℝ)..(t : ℝ), h (ξ r.toNNReal)
  have hM_bdd (t : ℝ≥0) (ξ : C(ℝ≥0, ℝ)) : |M t ξ| ≤ 2 * Mf + Mh * (t : ℝ) := by
    have hi : |∫ r in (0 : ℝ)..(t : ℝ), h (ξ r.toNNReal)| ≤ Mh * (t : ℝ) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg t.coe_nonneg] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ)) (C := Mh)
          (f := fun r ↦ h (ξ r.toNNReal)) fun _ _ ↦ by simpa [Real.norm_eq_abs] using hh_bdd _
    linarith [abs_sub (f (ξ t) - f (ξ 0)) (∫ r in (0 : ℝ)..(t : ℝ), h (ξ r.toNNReal)),
      abs_sub (f (ξ t)) (f (ξ 0)), hf_bdd (ξ t), hf_bdd (ξ 0)]
  have hM_stop_eq (t : ℝ≥0) (ξ : C(ℝ≥0, ℝ)) : M t (pathStop t ξ) = M t ξ := by
    dsimp only [M]; rw [pathStop_apply, min_self, pathStop_apply, min_eq_left (zero_le (a := t))]
    congr 1; exact intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le t.coe_nonneg] at hr
      simp [pathStop_apply, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
  have hM_amb (t : ℝ≥0) : Measurable (M t) :=
    ((hf_cont.measurable.comp (ContinuousMap.measurable_eval t)).sub
      (hf_cont.measurable.comp (ContinuousMap.measurable_eval 0))).sub
      (measurable_intervalIntegral_zero measurable_const (fun _ ↦ t.coe_nonneg)
        (hh_cont.measurable.comp (continuous_eval.measurable.comp
          (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))))
  have hM_adp : StronglyAdapted (pathFiltration ℝ) M := fun t ↦ by
    rw [show M t = M t ∘ pathStop t from funext fun ξ ↦ (hM_stop_eq t ξ).symm]
    exact (hM_amb t).stronglyMeasurable.comp_measurable (measurable_pathStop_pathFiltration t)
  have hM_int (t : ℝ≥0) : Integrable (M t) (P x) :=
    Integrable.of_bound ((hM_adp t).mono ((pathFiltration ℝ).le t)).aestronglyMeasurable
      (2 * Mf + Mh * (t : ℝ)) (.of_forall fun ξ ↦ (Real.norm_eq_abs _).trans_le (hM_bdd t ξ))
  refine (hM_adp.martingale_iff_setIntegral_eq hM_int).mpr fun s t hst A hA ↦ ?_
  obtain ⟨B, hB, rfl⟩ : ∃ B : Set C(ℝ≥0, ℝ), MeasurableSet B ∧ pathStop s ⁻¹' B = A := by
    rwa [pathFiltration_eq_comap_pathStop s] at hA
  have hinc (ξ : C(ℝ≥0, ℝ)) : M t ξ - M s ξ = M (t - s) (pathShift s ξ) := by
    dsimp only [M]
    have hcont_hξ : Continuous (fun r : ℝ ↦ h (ξ r.toNNReal)) :=
      hh_cont.comp (ξ.continuous.comp continuous_real_toNNReal)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hcont_hξ.intervalIntegrable (μ := volume) 0 s)
      (hcont_hξ.intervalIntegrable (μ := volume) s t)
    have hsh : ∫ r in (s : ℝ)..(t : ℝ), h (ξ r.toNNReal) =
        ∫ u in (0 : ℝ)..((t - s : ℝ≥0) : ℝ), h (pathShift s ξ u.toNNReal) := by
      have hcon : ∫ u in (0 : ℝ)..((t - s : ℝ≥0) : ℝ), h (pathShift s ξ u.toNNReal) =
          ∫ u in (0 : ℝ)..((t : ℝ) - s), h (ξ (u + s).toNNReal) := by
        rw [NNReal.coe_sub hst]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))] at hu
        have hto : (u + (s : ℝ)).toNNReal = u.toNNReal + s := by
          rw [← NNReal.coe_inj, NNReal.coe_add, Real.coe_toNNReal u hu.1,
            Real.coe_toNNReal (u + s) (add_nonneg hu.1 s.coe_nonneg)]
        simp [pathShift_apply, hto]
      rw [hcon, intervalIntegral.integral_comp_add_right (fun r : ℝ ↦ h (ξ r.toNNReal)) s,
        zero_add, sub_add_cancel]
    rw [← hsh]; simp only [pathShift_apply, tsub_add_cancel_of_le hst, zero_add]; linarith
  have hmarkov := hMarkov.markov_integral s x
    (G := B.indicator (fun _ ↦ (1 : ℝ))) (H := M (t - s))
    (M₁ := 1) (M₂ := 2 * Mf + Mh * ((t - s : ℝ≥0) : ℝ))
    ((measurable_const (a := (1 : ℝ))).indicator hB) (hM_amb (t - s))
    (fun ξ ↦ by
      by_cases hξ : ξ ∈ B <;> [rw [indicator_of_mem hξ]; rw [indicator_of_notMem hξ]] <;> norm_num)
    (hM_bdd (t - s))
  have hrhs_zero : ∫ ξ, B.indicator (fun _ : C(ℝ≥0, ℝ) ↦ (1 : ℝ)) (pathStop s ξ) *
      (∫ ξ', M (t - s) ξ' ∂P (ξ s)) ∂P x = 0 := by
    simp only [M, hzero, mul_zero, integral_zero]
  rw [hrhs_zero] at hmarkov
  have hA_amb : MeasurableSet (pathStop s ⁻¹' B) := (measurable_pathStop s) hB
  have hlhs_eq : ∫ ξ in pathStop s ⁻¹' B, (M t ξ - M s ξ) ∂P x =
      ∫ ξ, B.indicator (fun _ : C(ℝ≥0, ℝ) ↦ (1 : ℝ)) (pathStop s ξ) *
        M (t - s) (pathShift s ξ) ∂P x := by
    rw [← integral_indicator hA_amb]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    by_cases hξ : pathStop s ξ ∈ B
    · have hm : ξ ∈ pathStop s ⁻¹' B := hξ; simp [hm, hξ, hinc ξ]
    · have hm : ξ ∉ pathStop s ⁻¹' B := hξ; simp [hm, hξ]
  rw [integral_sub (hM_int t).integrableOn (hM_int s).integrableOn] at hlhs_eq; linarith
private lemma timeChange_drift_eq {v : StieltjesFunction ℝ} (hv : StrictMono v) (x : ℝ)
    {h : ℝ → ℝ} (hh_cont : Continuous h) {ω : C(ℝ≥0, ℝ)} (hω : ω ∉ wienerBadSet)
    (htop : Tendsto (fun s : ℝ≥0 ↦ volkonskiiClock v x s ω) atTop atTop) (t : ℝ≥0) :
    ∫ r in (0 : ℝ)..(t : ℝ), h (volkonskiiPath v x ω r.toNNReal) =
      (1 / 2 : ℝ) * ∫ z : ℝ, h z *
        wienerLocalTime ω (z - x) ((volkonskiiStoppingTime v x t ω).untopD 0) ∂v.measure := by
  have hg := goodWienerPath_of_notMem hω; have hstrict := strictMono_volkonskiiClock hv x ω
  let e := volkonskiiOrderIso hstrict htop
  let β (u : ℝ≥0) : ℝ := (1 / 2 : ℝ) * ∫ z : ℝ, h z * wienerLocalTime ω (z - x) u ∂v.measure
  have hβ_int (u : ℝ≥0) : Integrable (fun z : ℝ ↦ h z * wienerLocalTime ω (z - x) u) v.measure := by
    let L : ℝ := x - pathMaxAbs u ω - 1; let R : ℝ := x + pathMaxAbs u ω + 1
    obtain ⟨Bh, hBh⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hh_cont.continuousOn (s := Icc L R))
    have hBh0 : 0 ≤ Bh := (norm_nonneg _).trans (hBh x
      ⟨by dsimp [L]; linarith [pathMaxAbs_nonneg u ω],
        by dsimp [R]; linarith [pathMaxAbs_nonneg u ω]⟩)
    refine ((integrable_wienerLocalTime_stieltjes v x u hg).const_mul Bh).mono'
      (hh_cont.mul (hg.2.2.1.comp ((continuous_id.sub (continuous_const (y := x))).prodMk
        (continuous_const (y := u))))).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Icc L R
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wienerLocalTime_nonneg_of_good hg _ u)]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hBh z hz)
        (wienerLocalTime_nonneg_of_good hg _ u)
    · have hgt : pathMaxAbs u ω < |z - x| := by
        by_contra hle; have habs := abs_le.mp (not_lt.mp hle)
        exact hz ⟨by dsimp [L]; linarith, by dsimp [R]; linarith⟩
      rw [wienerLocalTime_eq_zero_of_gt_pathMaxAbs hg le_rfl hgt, mul_zero, norm_zero]; positivity
  have hβ_cont : Continuous β := by
    rw [continuous_iff_continuousAt]; intro u₀; let S : ℝ≥0 := u₀ + 1
    let L : ℝ := x - pathMaxAbs S ω - 1; let R : ℝ := x + pathMaxAbs S ω + 1
    have : IsFiniteMeasure (v.measure.restrict (Ioc L R)) :=
      ⟨by simp [StieltjesFunction.measure_Ioc]⟩
    obtain ⟨B, hB⟩ := ((isCompact_Icc (a := L) (b := R)).prod
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := S))).exists_bound_of_continuousOn
      ((hh_cont.comp continuous_fst).mul (hg.2.2.1.comp
        ((continuous_fst.sub (continuous_const (y := x))).prodMk continuous_snd))).continuousOn
    have hcongr_S : ∀ u ∈ Iic S, β u =
        (1 / 2 : ℝ) * ∫ z in Ioc L R, h z * wienerLocalTime ω (z - x) u ∂v.measure := fun u hu ↦ by
      dsimp [β]; congr 1; rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ Ioc L R
      · simp [hz]
      · have hgt : pathMaxAbs S ω < |z - x| := by
          by_contra hle; have habs := abs_le.mp (not_lt.mp hle)
          exact hz ⟨by dsimp [L]; linarith, by dsimp [R]; linarith⟩
        dsimp only
        rw [wienerLocalTime_eq_zero_of_gt_pathMaxAbs hg hu hgt, mul_zero, indicator_of_notMem hz]
    have hcontOn : ContinuousOn
        (fun u : ℝ≥0 ↦ (1 / 2 : ℝ) * ∫ z in Ioc L R, h z * wienerLocalTime ω (z - x) u ∂v.measure)
        (Icc 0 S) :=
      continuousOn_const.mul <| MeasureTheory.continuousOn_of_dominated
        (bound := fun _ ↦ B)
        (fun u _ ↦ (hh_cont.mul (hg.2.2.1.comp
          ((continuous_id.sub (continuous_const (y := x))).prodMk
            (continuous_const (y := u))))).aestronglyMeasurable)
        (fun u hu ↦ (ae_restrict_mem measurableSet_Ioc).mono fun z hz ↦
          hB (z, u) ⟨⟨hz.1.le, hz.2⟩, hu⟩)
        (integrable_const B)
        (.of_forall fun z ↦ ((continuous_const (y := h z)).mul
          (hg.2.2.1.comp ((continuous_const (y := z - x)).prodMk continuous_id))).continuousOn)
    have hmem : Icc (0 : ℝ≥0) S ∈ 𝓝 u₀ := by
      have : Iic S = Icc (0 : ℝ≥0) S := by ext r; simp
      rw [← this]; exact Iic_mem_nhds (lt_add_of_pos_right u₀ zero_lt_one)
    exact (hcontOn.congr fun u hu ↦ hcongr_S u hu.2).continuousAt hmem
  have hβ_inc_le {u₁ u₂ : ℝ≥0} (hu : u₁ ≤ u₂) {c ε : ℝ} (hε : 0 ≤ ε)
      (hosc : ∀ s ∈ Icc u₁ u₂, |h (x + ω s) - c| ≤ ε) :
      |β u₂ - β u₁ - c * (volkonskiiClock v x u₂ ω - volkonskiiClock v x u₁ ω)| ≤
        ε * (volkonskiiClock v x u₂ ω - volkonskiiClock v x u₁ ω) := by
    have hL1 := integrable_wienerLocalTime_stieltjes v x u₁ hg
    have hL2 := integrable_wienerLocalTime_stieltjes v x u₂ hg
    let dL : ℝ → ℝ := fun z ↦ wienerLocalTime ω (z - x) u₂ - wienerLocalTime ω (z - x) u₁
    have hdL_nn (z : ℝ) : 0 ≤ dL z := sub_nonneg.mpr ((wienerLocalTime ω (z - x)).mono hu)
    have hdL_int : Integrable dL v.measure := hL2.sub hL1
    have hlhs : β u₂ - β u₁ - c * (volkonskiiClock v x u₂ ω - volkonskiiClock v x u₁ ω) =
        (1 / 2 : ℝ) * ∫ z : ℝ, (h z - c) * dL z ∂v.measure := by
      simp only [β, volkonskiiClock_def, hω, ↓reduceIte]
      have hi1 : Integrable
          (fun z ↦ h z * wienerLocalTime ω (z - x) u₂ - h z * wienerLocalTime ω (z - x) u₁)
          v.measure := (hβ_int u₂).sub (hβ_int u₁)
      have hi2 : Integrable (fun z ↦ c * dL z) v.measure := hdL_int.const_mul c
      have h1 := integral_sub (hβ_int u₂) (hβ_int u₁)
      have h2 := integral_sub hL2 hL1; have h3 := integral_sub hi1 hi2
      have h4 : ∫ z : ℝ, c * dL z ∂v.measure = c * ∫ z : ℝ, dL z ∂v.measure :=
        integral_const_mul _ _
      have hcon : ∫ z : ℝ,
          ((h z * wienerLocalTime ω (z - x) u₂ - h z * wienerLocalTime ω (z - x) u₁) -
            c * dL z) ∂v.measure = ∫ z : ℝ, (h z - c) * dL z ∂v.measure :=
        integral_congr_ae (.of_forall fun z ↦ by dsimp [dL]; ring)
      rw [← hcon, h3, h1, h4, h2]; ring
    have hrhs : ε * (volkonskiiClock v x u₂ ω - volkonskiiClock v x u₁ ω) =
        (1 / 2 : ℝ) * ∫ z : ℝ, ε * dL z ∂v.measure := by
      simp only [volkonskiiClock_def, hω, ↓reduceIte]; dsimp only [dL]
      rw [integral_const_mul, integral_sub hL2 hL1]; ring
    rw [hlhs, hrhs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hint_l : Integrable (fun z : ℝ ↦ (h z - c) * dL z) v.measure := by
      have hi := ((hβ_int u₂).sub (hβ_int u₁)).sub (hdL_int.const_mul c)
      exact hi.congr (.of_forall fun z ↦ by dsimp [dL]; ring)
    refine abs_integral_le_integral_abs.trans
      (integral_mono hint_l.abs (hdL_int.const_mul ε) fun z ↦ ?_)
    by_cases hvisit : ∃ s ∈ Icc u₁ u₂, ω s = z - x
    · obtain ⟨s, hs, hzs⟩ := hvisit; have hz_eq : z = x + ω s := by linarith
      rw [abs_mul, abs_of_nonneg (hdL_nn z)]
      exact mul_le_mul_of_nonneg_right (hz_eq ▸ hosc s hs) (hdL_nn z)
    · push Not at hvisit
      simp [dL, sub_eq_zero.mpr (hg.2.2.2.1 (z - x) u₁ u₂ hu hvisit)]
  let Φ : ℝ → ℝ := fun r ↦ β (e.symm r.toNNReal)
  have hΦ_cont : Continuous Φ := hβ_cont.comp (e.symm.continuous.comp continuous_real_toNNReal)
  have hΦ0 : Φ 0 = 0 := by
    have he0 : e.symm 0 = 0 := by
      apply e.injective; rw [e.apply_symm_apply]
      exact NNReal.eq (by rw [volkonskiiOrderIso_apply, volkonskiiClock_zero, NNReal.coe_zero])
    simp [Φ, he0, β, hg.2.1]
  have hderiv : ∀ r > 0, HasDerivAt Φ (h (volkonskiiPath v x ω r.toNNReal)) r := fun r hr ↦ by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
    let c : ℝ := h (volkonskiiPath v x ω r.toNNReal)
    have hc_eq : c = h (x + ω (e.symm r.toNNReal)) := by
      dsimp [c]; rw [volkonskiiPath_apply_of_tendsto hstrict htop,
        volkonskiiStoppingTime_eq_orderIso_symm hstrict htop, WithTop.untopD_coe]
    have hcont_comp : Continuous (fun q : ℝ≥0 ↦ h (x + ω q)) :=
      hh_cont.comp (continuous_const.add ω.continuous)
    obtain ⟨η, hη, hball_η⟩ := Metric.continuous_iff.mp hcont_comp (e.symm r.toNNReal) ε hε
    have hcont_symm : Continuous (fun q : ℝ ↦ e.symm q.toNNReal) :=
      e.symm.continuous.comp continuous_real_toNNReal
    obtain ⟨δ, hδ, hball_δ⟩ := Metric.continuous_iff.mp hcont_symm r η hη
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ (half_pos hr))] with d hd
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hd
    have hr' : 0 < r + d := by
      have := (abs_lt.mp (hd.trans_le (min_le_right _ _))).1; linarith
    have hd_δ : dist (r + d) r < δ := by
      rw [Real.dist_eq, add_sub_cancel_left]; exact hd.trans_le (min_le_left _ _)
    have hη_end : dist (e.symm (r + d).toNNReal) (e.symm r.toNNReal) < η := hball_δ (r + d) hd_δ
    have hA_r : volkonskiiClock v x (e.symm r.toNNReal) ω = r := by
      rw [← volkonskiiOrderIso_apply hstrict htop, e.apply_symm_apply, Real.coe_toNNReal r hr.le]
    have hA_rd : volkonskiiClock v x (e.symm (r + d).toNNReal) ω = r + d := by
      rw [← volkonskiiOrderIso_apply hstrict htop, e.apply_symm_apply,
        Real.coe_toNNReal (r + d) hr'.le]
    rcases le_total 0 d with hd0 | hd0
    · have hle_u : e.symm r.toNNReal ≤ e.symm (r + d).toNNReal :=
        e.symm.monotone (Real.toNNReal_mono (by linarith))
      have hosc : ∀ s ∈ Icc (e.symm r.toNNReal) (e.symm (r + d).toNNReal),
          |h (x + ω s) - c| ≤ ε := fun s hs ↦ by
        have hds : dist s (e.symm r.toNNReal) < η := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1))]
          rw [NNReal.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle_u))] at hη_end
          linarith [NNReal.coe_le_coe.mpr hs.2]
        rw [hc_eq]; exact (Real.dist_eq _ _ ▸ hball_η s hds).le
      have hb := hβ_inc_le hle_u hε.le hosc; rw [hA_rd, hA_r, add_sub_cancel_left] at hb
      simpa [Φ, smul_eq_mul, mul_comm c d, Real.norm_eq_abs, abs_of_nonneg hd0] using hb
    · have hle_u : e.symm (r + d).toNNReal ≤ e.symm r.toNNReal :=
        e.symm.monotone (Real.toNNReal_mono (by linarith))
      have hosc : ∀ s ∈ Icc (e.symm (r + d).toNNReal) (e.symm r.toNNReal),
          |h (x + ω s) - c| ≤ ε := fun s hs ↦ by
        have hds : dist s (e.symm r.toNNReal) < η := by
          rw [NNReal.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))]
          rw [NNReal.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle_u))] at hη_end
          linarith [NNReal.coe_le_coe.mpr hs.1]
        rw [hc_eq]; exact (Real.dist_eq _ _ ▸ hball_η s hds).le
      have hb := hβ_inc_le hle_u hε.le hosc
      rw [hA_r, hA_rd, show r - (r + d) = -d by ring] at hb
      have hrew_abs : |Φ (r + d) - Φ r - d * c| = |β (e.symm r.toNNReal) -
          β (e.symm (r + d).toNNReal) - c * (-d)| := by
        dsimp [Φ]; rw [← abs_neg]; congr 1; ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul,
        show h (volkonskiiPath v x ω r.toNNReal) = c from rfl, hrew_abs, abs_of_nonpos hd0]
      exact hb
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hΦ_cont.continuousOn
    (fun r hr ↦ (hderiv r (by rw [min_eq_left t.coe_nonneg] at hr; exact hr.1)).hasDerivWithinAt)
    ((hh_cont.comp ((volkonskiiPath v x ω).continuous.comp
      continuous_real_toNNReal)).intervalIntegrable 0 t)
  rw [hftc, hΦ0, sub_zero, volkonskiiStoppingTime_eq_orderIso_symm hstrict htop t,
    WithTop.untopD_coe]
  simp [Φ, e, β, Real.toNNReal_coe]
private noncomputable def dyadStep (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  (⌈t * (2 : ℝ≥0) ^ n⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ n
private lemma le_dyadStep (n : ℕ) (t : ℝ≥0) : t ≤ dyadStep n t :=
  (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)
private lemma dyadStep_lt (n : ℕ) (t : ℝ≥0) : dyadStep n t < t + ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [dyadStep, div_lt_iff₀ (by positivity), add_mul, inv_mul_cancel₀ (by positivity)]
  exact Nat.ceil_lt_add_one (by positivity)
private lemma tendsto_dyadStep (t : ℝ≥0) : Tendsto (fun n ↦ dyadStep n t) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n ↦ NNReal.coe_le_coe.mpr (le_dyadStep n t))
    (fun n ↦ (NNReal.coe_lt_coe.mpr (dyadStep_lt n t)).le)
  simpa [inv_pow] using (tendsto_const_nhds (x := (t : ℝ))).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
private lemma isStoppingTime_dyadStep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0))) (n : ℕ) :
    IsStoppingTime ℱ (fun ω ↦ (dyadStep n (σ ω) : WithTop ℝ≥0)) := fun t ↦ by
  let s : ℝ≥0 := (⌊t * (2 : ℝ≥0) ^ n⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ n
  have hst : s ≤ t := (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))
  have heq : {ω : Ω | (dyadStep n (σ ω) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
      {ω : Ω | (σ ω : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} := by
    ext ω; simp only [mem_ofPred_eq, WithTop.coe_le_coe, dyadStep, s]
    have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
    rw [div_le_iff₀ hpos, le_div_iff₀ hpos]
    exact ⟨fun h ↦ (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_floor h)),
      fun h ↦ (Nat.cast_le.mpr (Nat.ceil_le.mpr h)).trans (Nat.floor_le (by positivity))⟩
  exact heq ▸ ℱ.mono hst _ (hσ s)
private lemma sq_bounded_zero_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : ℕ → Ω → ℝ} {G : Ω → ℝ} {C₂ : ℝ} (hC₂_nn : 0 ≤ C₂)
    (hg_meas : ∀ n, Measurable (g n)) (hG_meas : Measurable G)
    (hg_zero : ∀ n, ∫ ω, g n ω ∂μ = 0)
    (hg_sq_int : ∀ n, Integrable (fun ω ↦ (g n ω) ^ 2) μ)
    (hg_sq_le : ∀ n, ∫ ω, (g n ω) ^ 2 ∂μ ≤ C₂)
    (hpt : ∀ ω, Tendsto (fun n ↦ g n ω) atTop (𝓝 (G ω))) :
    Integrable G μ ∧ Integrable (fun ω ↦ (G ω) ^ 2) μ ∧
      ∫ ω, G ω ∂μ = 0 ∧ ∫ ω, (G ω) ^ 2 ∂μ ≤ C₂ := by
  have hG_sq_lint : ∫⁻ ω, ENNReal.ofReal ((G ω) ^ 2) ∂μ ≤ ENNReal.ofReal C₂ := by
    have hliminf : ∀ ω, ENNReal.ofReal ((G ω) ^ 2) =
        liminf (fun n ↦ ENNReal.ofReal ((g n ω) ^ 2)) atTop := fun ω ↦
      (((ENNReal.continuous_ofReal.comp (continuous_pow 2)).tendsto (G ω)).comp
        (hpt ω)).liminf_eq.symm
    refine (lintegral_congr hliminf).trans_le ((lintegral_liminf_le (f := fun n ω ↦
      ENNReal.ofReal ((g n ω) ^ 2)) fun n ↦
        ENNReal.measurable_ofReal.comp ((hg_meas n).pow_const 2)).trans ?_)
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hg_sq_int n) (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hg_sq_le n)
  have hG_sq_int : Integrable (fun ω ↦ (G ω) ^ 2) μ :=
    ⟨(hG_meas.pow_const 2).aestronglyMeasurable, by
      rw [HasFiniteIntegral, show (fun ω ↦ ‖(G ω) ^ 2‖ₑ) = fun ω ↦ ENNReal.ofReal ((G ω) ^ 2) from
        funext fun _ ↦ Real.eNorm_of_nonneg (sq_nonneg _)]
      exact hG_sq_lint.trans_lt ENNReal.ofReal_lt_top⟩
  have hG_int : Integrable G μ :=
    (hG_sq_int.add (integrable_const (1 : ℝ))).mono' hG_meas.aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply]; nlinarith [sq_nonneg (|G ω| - 1), sq_abs (G ω)])
  have hg_int (n : ℕ) : Integrable (g n) μ :=
    ((hg_sq_int n).add (integrable_const (1 : ℝ))).mono' (hg_meas n).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply]; nlinarith [sq_nonneg (|g n ω| - 1), sq_abs (g n ω)])
  have hG_sq_le : ∫ ω, (G ω) ^ 2 ∂μ ≤ C₂ := by
    rwa [← ENNReal.ofReal_le_ofReal_iff hC₂_nn,
      ofReal_integral_eq_lintegral_ofReal hG_sq_int (.of_forall fun _ ↦ sq_nonneg _)]
  refine ⟨hG_int, hG_sq_int, ?_, hG_sq_le⟩
  rw [← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
  rw [zero_add]
  let M : ℝ := max 1 (4 * (C₂ + 1) / ε)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let cap (y : ℝ) : ℝ := max (-M) (min M y)
  have hcap_cont : Continuous cap := continuous_const.max (continuous_const.min continuous_id)
  have hcap_bdd (y : ℝ) : |cap y| ≤ M :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcap_tail (y : ℝ) : |y - cap y| ≤ y ^ 2 / M := by
    dsimp only [cap]; rcases le_or_gt y M with h1 | h1
    · rcases le_or_gt (-M) y with h2 | h2
      · rw [min_eq_right h1, max_eq_right h2, sub_self, abs_zero]; positivity
      · rw [min_eq_right h1, max_eq_left h2.le, abs_of_neg (by linarith), le_div_iff₀ hM_pos]
        nlinarith
    · rw [min_eq_left h1.le, max_eq_right (by linarith : -M ≤ M), abs_of_pos (by linarith),
        le_div_iff₀ hM_pos]
      nlinarith
  have hcap_lim : Tendsto (fun n ↦ ∫ ω, cap (g n ω) ∂μ) atTop (𝓝 (∫ ω, cap (G ω) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ (hcap_cont.measurable.comp (hg_meas n)).aestronglyMeasurable) (integrable_const M)
      (fun _ ↦ .of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hcap_bdd _))
      (.of_forall fun ω ↦ (hcap_cont.tendsto (G ω)).comp (hpt ω))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hcap_lim) (ε / 2) (half_pos hε)
  have hcap_N : |∫ ω, cap (g N ω) ∂μ - ∫ ω, cap (G ω) ∂μ| < ε / 2 := by
    simpa [Real.dist_eq] using hN N le_rfl
  have hcap_int {f : Ω → ℝ} (hf : Measurable f) : Integrable (fun ω ↦ cap (f ω)) μ :=
    Integrable.of_bound (hcap_cont.measurable.comp hf).aestronglyMeasurable M
      (.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hcap_bdd _))
  have htail {f : Ω → ℝ} (hf : Measurable f) (hf_int : Integrable f μ)
      (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ) (hf2_le : ∫ ω, (f ω) ^ 2 ∂μ ≤ C₂) :
      |∫ ω, (f ω - cap (f ω)) ∂μ| ≤ C₂ / M :=
    abs_integral_le_integral_abs.trans
      ((integral_mono (hf_int.sub (hcap_int hf)).abs (hf2.div_const M)
        fun _ ↦ hcap_tail _).trans
        ((integral_div M _).trans_le (div_le_div_of_nonneg_right hf2_le hM_pos.le)))
  have htail_G : |∫ ω, G ω ∂μ - ∫ ω, cap (G ω) ∂μ| ≤ C₂ / M := by
    rw [← integral_sub hG_int (hcap_int hG_meas)]
    exact htail hG_meas hG_int hG_sq_int hG_sq_le
  have htail_N : |∫ ω, cap (g N ω) ∂μ| ≤ C₂ / M := by
    have h0 : ∫ ω, cap (g N ω) ∂μ = -(∫ ω, (g N ω - cap (g N ω)) ∂μ) := by
      rw [integral_sub (hg_int N) (hcap_int (hg_meas N)), hg_zero N]; ring
    rw [h0, abs_neg]; exact htail (hg_meas N) (hg_int N) (hg_sq_int N) (hg_sq_le N)
  have hCM : C₂ / M ≤ ε / 4 := by
    rw [div_le_iff₀ hM_pos]
    linarith [(div_le_iff₀ hε).mp (le_max_right 1 (4 * (C₂ + 1) / ε))]
  have h2 := abs_add_le ((∫ ω, G ω ∂μ - ∫ ω, cap (G ω) ∂μ) -
    (∫ ω, cap (g N ω) ∂μ - ∫ ω, cap (G ω) ∂μ)) (∫ ω, cap (g N ω) ∂μ)
  have h1 := abs_sub (∫ ω, G ω ∂μ - ∫ ω, cap (G ω) ∂μ)
    (∫ ω, cap (g N ω) ∂μ - ∫ ω, cap (G ω) ∂μ)
  have heq : (∫ ω, G ω ∂μ - ∫ ω, cap (G ω) ∂μ) -
      (∫ ω, cap (g N ω) ∂μ - ∫ ω, cap (G ω) ∂μ) +
      ∫ ω, cap (g N ω) ∂μ = ∫ ω, G ω ∂μ := by ring
  rw [heq] at h2; linarith

private lemma stopped_itoIntegral_zero_and_sq_le {H : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {CD : ℝ}
    (_hCD : 0 ≤ CD)
    (hbi : BrownianIntegrable augFiltration canonicalWienerMeasure H)
    (hH_bdd : ∀ s ω, |H s ω| ≤ CD) {T : ℝ≥0} {σ : C(ℝ≥0, ℝ) → ℝ≥0}
    (hσ : IsStoppingTime augFiltration (fun ω ↦ (σ ω : WithTop ℝ≥0))) (hσ_le : ∀ ω, σ ω ≤ T) :
    ∃ I_clean : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      (∀ ω, Continuous (fun u ↦ I_clean u ω)) ∧
      (∀ u, Measurable (I_clean u)) ∧
      (∀ᵐ ω ∂canonicalWienerMeasure, ∀ u, I_clean u ω =
        isFilteredPreBrownianReal_augFiltration.itoIntegral H u ω) ∧
      Integrable (fun ω ↦ (I_clean (σ ω) ω) ^ 2) canonicalWienerMeasure ∧
      ∫ ω, I_clean (σ ω) ω ∂canonicalWienerMeasure = 0 ∧
      ∫ ω, (I_clean (σ ω) ω) ^ 2 ∂canonicalWienerMeasure ≤ ((T : ℝ) + 1) * CD ^ 2 := by
  let P₀ := canonicalWienerMeasure
  have hWf := isFilteredPreBrownianReal_augFiltration
  have hcW : ∀ᵐ ω ∂P₀, Continuous (fun u ↦ wienerCoord u ω) := .of_forall fun ω ↦ ω.continuous
  let I := hWf.itoIntegral H
  have hI_mart := hWf.martingale_itoIntegral hcW hbi
  have hI_cont := hWf.ae_continuous_itoIntegral hcW hbi
  let NI : Set C(ℝ≥0, ℝ) := toMeasurable P₀ {ω | ¬ Continuous (fun u ↦ I u ω)}
  have hNI_meas : MeasurableSet NI := measurableSet_toMeasurable _ _
  have hNI_null : P₀ NI = 0 := (measure_toMeasurable _).trans (ae_iff.mp hI_cont)
  let I_clean (u : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : ℝ :=
    @ite _ (ω ∈ NI) (Classical.propDecidable _) 0 (I u ω)
  have hIc_cont (ω : C(ℝ≥0, ℝ)) : Continuous (fun u ↦ I_clean u ω) := by
    by_cases hω : ω ∈ NI
    · simp only [I_clean, hω, ↓reduceIte]; exact continuous_const
    · simp only [I_clean, hω, ↓reduceIte]
      by_contra hnc; exact hω (subset_toMeasurable P₀ _ hnc)
  have hIc_meas (u : ℝ≥0) : Measurable (I_clean u) :=
    Measurable.ite hNI_meas (measurable_const (a := (0 : ℝ)))
      ((hI_mart.stronglyAdapted u).mono (augFiltration.le u)).measurable
  have hIc_ae : ∀ᵐ ω ∂P₀, ∀ u, I_clean u ω = I u ω := by
    have hae_NI : ∀ᵐ ω ∂P₀, ω ∉ NI := compl_mem_ae_iff.mpr hNI_null
    filter_upwards [hae_NI] with ω hω u; simp [I_clean, hω]
  let T1 : ℝ≥0 := T + 1
  have hIT1_lp := hWf.memLp_itoIntegral hcW hbi T1
  have hIT1_sq : ∫ ω, (I T1 ω) ^ 2 ∂P₀ ≤ ((T : ℝ) + 1) * CD ^ 2 := by
    rw [hWf.integral_sq_itoIntegral hcW hbi T1]
    have : IsFiniteMeasure (TauCeti.Probability.timeMeasure T1) := by infer_instance
    have hH2_int : Integrable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (H p.1 p.2) ^ 2)
        ((TauCeti.Probability.timeMeasure T1).prod P₀) :=
      (MemLp.of_bound
        (hbi.isStronglyPredictable.mono augFiltration.predictable_le_prod).aestronglyMeasurable CD
        (.of_forall fun p ↦ (Real.norm_eq_abs _).trans_le (hH_bdd p.1 p.2))).integrable_sq
    have hle : ∫ p, (H p.1 p.2) ^ 2 ∂((TauCeti.Probability.timeMeasure T1).prod P₀) ≤
        ∫ _ : ℝ≥0 × C(ℝ≥0, ℝ), CD ^ 2 ∂((TauCeti.Probability.timeMeasure T1).prod P₀) :=
      integral_mono hH2_int (integrable_const (CD ^ 2))
        fun p ↦ by rw [← sq_abs (H p.1 p.2)]; exact pow_le_pow_left₀ (abs_nonneg _) (hH_bdd _ _) 2
    rw [integral_const, Measure.real, ← Set.univ_prod_univ, Measure.prod_prod,
      TauCeti.Probability.timeMeasure_univ, measure_univ, mul_one, ENNReal.coe_toReal,
      smul_eq_mul, NNReal.coe_add, NNReal.coe_one] at hle; exact hle
  let τm (m : ℕ) (ω : C(ℝ≥0, ℝ)) : ℝ≥0 := dyadStep m (σ ω)
  have hτm_le (m : ℕ) (ω : C(ℝ≥0, ℝ)) : τm m ω ≤ T1 :=
    (dyadStep_lt m (σ ω)).le.trans (add_le_add (hσ_le ω)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))))
  have hτm_st (m : ℕ) := isStoppingTime_dyadStep hσ m
  have hτm_range (m : ℕ) : (Set.range (fun ω ↦ (τm m ω : WithTop ℝ≥0))).Countable := by
    refine (Set.countable_range
      (fun k : ℕ ↦ (((k : ℝ≥0) / (2 : ℝ≥0) ^ m : ℝ≥0) : WithTop ℝ≥0))).mono ?_
    rintro _ ⟨ω, rfl⟩; exact ⟨⌈σ ω * (2 : ℝ≥0) ^ m⌉₊, rfl⟩
  have hcond (m : ℕ) := hI_mart.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
    (hτm_st m) (fun ω ↦ WithTop.coe_le_coe.mpr (hτm_le m ω)) (hτm_range m)
  have hσ_meas : Measurable σ := measurable_untopD_zero.comp hσ.measurable'
  have hτm_meas (m : ℕ) : Measurable (τm m) := measurable_untopD_zero.comp (hτm_st m).measurable'
  have hev_meas {ρ : C(ℝ≥0, ℝ) → ℝ≥0} (hρ : Measurable ρ) :
      Measurable (fun ω ↦ I_clean (ρ ω) ω) := by
    let pack : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun u ↦ I_clean u ω, hIc_cont ω⟩
    have hpack : Measurable pack :=
      (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun u _ ↦ hIc_meas u
    exact continuous_eval.measurable.comp (hpack.prodMk hρ)
  have hae_m (m : ℕ) : (fun ω ↦ I_clean (τm m ω) ω) =ᵐ[P₀]
      P₀[I T1 | (hτm_st m).measurableSpace] := by
    filter_upwards [hIc_ae, hcond m] with ω hω hcm; exact (hω (τm m ω)).trans hcm
  have hm_zero (m : ℕ) : ∫ ω, I_clean (τm m ω) ω ∂P₀ = 0 := by
    rw [integral_congr_ae (hae_m m),
      integral_condExp ((hτm_st m).measurableSpace_le_of_le
        fun ω ↦ WithTop.coe_le_coe.mpr (hτm_le m ω)),
      hWf.integral_itoIntegral_eq_zero hcW hbi T1]
  have hm_sq (m : ℕ) : Integrable (fun ω ↦ (I_clean (τm m ω) ω) ^ 2) P₀ ∧
      ∫ ω, (I_clean (τm m ω) ω) ^ 2 ∂P₀ ≤ ((T : ℝ) + 1) * CD ^ 2 := by
    let Y := P₀[I T1 | (hτm_st m).measurableSpace]
    have hm_le := (hτm_st m).measurableSpace_le_of_le
      fun ω ↦ WithTop.coe_le_coe.mpr (hτm_le m ω)
    have hY_lp : MemLp Y 2 P₀ := hIT1_lp.condExp (m := (hτm_st m).measurableSpace) one_le_two
    have hae_sq : (fun ω ↦ (I_clean (τm m ω) ω) ^ 2) =ᵐ[P₀] fun ω ↦ (Y ω) ^ 2 :=
      (hae_m m).mono fun _ h ↦ congrArg (· ^ 2) h
    refine ⟨hY_lp.integrable_sq.congr hae_sq.symm, ?_⟩
    rw [integral_congr_ae hae_sq]
    have hcross : ∫ ω, Y ω * I T1 ω ∂P₀ = ∫ ω, (Y ω) ^ 2 ∂P₀ :=
      ((integral_condExp hm_le).symm.trans (integral_congr_ae
        (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
          (hY_lp.integrable_mul hIT1_lp) (hIT1_lp.integrable one_le_two)))).trans
        (by dsimp [Y, I]; simp_rw [sq])
    have hexp : ∫ ω, (I T1 ω - Y ω) ^ 2 ∂P₀ = ∫ ω, (I T1 ω) ^ 2 ∂P₀ - ∫ ω, (Y ω) ^ 2 ∂P₀ := by
      have h1 : Integrable (fun ω ↦ (I T1 ω) ^ 2) P₀ := hIT1_lp.integrable_sq
      have h2 : Integrable (fun ω ↦ 2 * (Y ω * I T1 ω)) P₀ :=
        (hY_lp.integrable_mul hIT1_lp).const_mul 2
      have h12 : Integrable (fun ω ↦ (I T1 ω) ^ 2 - 2 * (Y ω * I T1 ω)) P₀ := h1.sub h2
      have hfun : (fun ω ↦ (I T1 ω - Y ω) ^ 2) =
          fun ω ↦ ((I T1 ω) ^ 2 - 2 * (Y ω * I T1 ω)) + (Y ω) ^ 2 := by ext ω; ring
      rw [hfun, integral_add h12 hY_lp.integrable_sq, integral_sub h1 h2,
        integral_const_mul, hcross]; ring
    have hnn : 0 ≤ ∫ ω, (I T1 ω - Y ω) ^ 2 ∂P₀ := integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  obtain ⟨_, hsq_int, h0_lim, hsq_le⟩ := sq_bounded_zero_limit (by positivity)
    (fun m ↦ hev_meas (hτm_meas m)) (hev_meas hσ_meas) hm_zero
    (fun m ↦ (hm_sq m).1) (fun m ↦ (hm_sq m).2)
    (fun ω ↦ (hIc_cont ω).tendsto (σ ω) |>.comp (tendsto_dyadStep (σ ω)))
  exact ⟨I_clean, hIc_cont, hIc_meas, hIc_ae, hsq_int, h0_lim, hsq_le⟩

private lemma countable_atoms_Ioc (v : StieltjesFunction ℝ) (L₀ R₀ : ℝ) :
    {y ∈ Ioc L₀ R₀ | v.measure {y} ≠ 0}.Countable := by
  let S (m : ℕ) : Set ℝ := {y ∈ Ioc L₀ R₀ | ((m : ℝ≥0∞) + 1)⁻¹ ≤ v.measure {y}}
  have hcov : {y ∈ Ioc L₀ R₀ | v.measure {y} ≠ 0} ⊆ ⋃ m : ℕ, S m := fun y hy ↦ by
    have hfin : v.measure {y} ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [StieltjesFunction.measure_Ioc])
        (measure_mono (singleton_subset_iff.mpr hy.1))
    obtain ⟨m, hm⟩ := exists_nat_gt (v.measure {y}).toReal⁻¹
    refine mem_iUnion.mpr ⟨m, hy.1, ?_⟩
    have hm_pos : (0 : ℝ) < (v.measure {y}).toReal := ENNReal.toReal_pos hy.2 hfin
    have hle_r : ((m : ℝ) + 1)⁻¹ ≤ (v.measure {y}).toReal := by
      rw [inv_le_comm₀ (by positivity) hm_pos]
      exact hm.le.trans (by linarith)
    calc ((m : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal (((m : ℝ) + 1)⁻¹) := by
          rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg m)
            zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (v.measure {y}).toReal := ENNReal.ofReal_le_ofReal hle_r
      _ = v.measure {y} := ENNReal.ofReal_toReal hfin
  refine (countable_iUnion fun m ↦ ?_).mono hcov
  by_contra hinf
  have hfin_meas : v.measure (Ioc L₀ R₀) < ⊤ := by simp [StieltjesFunction.measure_Ioc]
  obtain ⟨K, hK⟩ := exists_nat_gt ((v.measure (Ioc L₀ R₀)).toReal * ((m : ℝ) + 1))
  have hexists : ∀ k : ℕ, ∃ F : Finset ℝ, (F : Set ℝ) ⊆ S m ∧ F.card = k := fun k ↦ by
    induction k with
    | zero => exact ⟨∅, by simp, rfl⟩
    | succ k ih =>
      obtain ⟨F, hFS, hcard⟩ := ih
      have hne : (S m \ (F : Set ℝ)).Nonempty := by
        by_contra hemp
        exact hinf (F.finite_toSet.subset
          (Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hemp))).countable
      obtain ⟨y, hyS, hyF⟩ := hne
      exact ⟨insert y F, by rw [Finset.coe_insert]; exact Set.insert_subset hyS hFS,
        by rw [Finset.card_insert_of_notMem (by simpa using hyF), hcard]⟩
  obtain ⟨F, hFS, hFcard⟩ := hexists K
  have hsum_le : ∑ y ∈ F, v.measure {y} ≤ v.measure (Ioc L₀ R₀) := by
    rw [← measure_biUnion_finset
      (fun a _ b _ hab ↦ disjoint_singleton.mpr hab)
      (fun a _ ↦ measurableSet_singleton a)]
    exact measure_mono (iUnion₂_subset fun y hy ↦ singleton_subset_iff.mpr (hFS hy).1)
  have hlb : (K : ℝ≥0∞) * ((m : ℝ≥0∞) + 1)⁻¹ ≤ ∑ y ∈ F, v.measure {y} := by
    rw [← hFcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun y hy ↦ (hFS hy).2
  have hcomb := hlb.trans hsum_le
  have hto := ENNReal.toReal_mono hfin_meas.ne hcomb
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_add (ENNReal.natCast_ne_top m) ENNReal.one_ne_top, ENNReal.toReal_natCast,
    ENNReal.toReal_one, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hto
  linarith

private lemma intervalIntegral_tanakaKernel_right {ε : ℝ} (hε : 0 < ε) (a b z : ℝ) :
    ∫ w in a..b, tanakaKernel ε (w - z) = tanakaDeriv ε (b - z) - tanakaDeriv ε (a - z) := by
  have hcomp := intervalIntegral.integral_comp_neg (fun x : ℝ ↦ tanakaKernel ε (-z - x)) (a := a)
    (b := b)
  simp only [sub_neg_eq_add] at hcomp
  have hcongr : ∫ x in a..b, tanakaKernel ε (-z + x) = ∫ w in a..b, tanakaKernel ε (w - z) :=
    intervalIntegral.integral_congr fun w _ ↦ by ring_nf
  rw [← hcongr, hcomp, intervalIntegral_tanakaKernel_sub hε (-b) (-a) (-z)]
  ring_nf

private noncomputable def cleanTanakaDeriv (ε z : ℝ) : ℝ :=
  tanakaDeriv ε z - tanakaDeriv ε 0

private lemma intervalIntegral_tanakaKernel_clean {ε : ℝ} (hε : 0 < ε) (a b z : ℝ) :
    ∫ w in a..b, tanakaKernel ε (w - z) =
      cleanTanakaDeriv ε (b - z) - cleanTanakaDeriv ε (a - z) := by
  rw [intervalIntegral_tanakaKernel_right hε a b z]; dsimp [cleanTanakaDeriv]; ring

private lemma cleanTanakaDeriv_eq_zero_of_nonpos {ε : ℝ} (hε : 0 < ε) {z : ℝ} (hz : z ≤ 0) :
    cleanTanakaDeriv ε z = 0 := by
  have h := intervalIntegral_tanakaKernel_clean hε z 0 0
  simp only [sub_zero] at h
  have h0 : ∫ w in z..(0 : ℝ), tanakaKernel ε w = 0 := by
    rw [intervalIntegral.integral_of_le hz,
      setIntegral_congr_fun measurableSet_Ioc (fun w hw ↦ tanakaKernel_eq_zero_of_le_zero hw.2),
      integral_zero]
  rw [h0] at h; dsimp [cleanTanakaDeriv] at h ⊢; linarith

private lemma cleanTanakaDeriv_mem_Icc {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    cleanTanakaDeriv ε z ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt z 0 with hz | hz
  · rw [cleanTanakaDeriv_eq_zero_of_nonpos hε hz]; exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨?_, by dsimp [cleanTanakaDeriv]; linarith [(tanakaDeriv_mem_Icc hε z).2,
        (tanakaDeriv_mem_Icc hε 0).1]⟩
    have h := intervalIntegral_tanakaKernel_clean hε 0 z 0
    simp only [sub_zero] at h
    have hnn : 0 ≤ ∫ w in (0 : ℝ)..z, tanakaKernel ε w := by
      rw [intervalIntegral.integral_of_le hz.le]
      exact setIntegral_nonneg measurableSet_Ioc fun w _ ↦ tanakaKernel_nonneg hε w
    dsimp [cleanTanakaDeriv] at h ⊢; linarith

private lemma integral_tanakaKernel_eq_clean {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ u in Icc 0 ε, tanakaKernel ε u = cleanTanakaDeriv ε 1 := by
  have h := intervalIntegral_tanakaKernel_clean hε 0 1 0
  simp only [sub_zero, cleanTanakaDeriv_eq_zero_of_nonpos hε le_rfl,
    intervalIntegral.integral_of_le zero_le_one] at h
  rw [← h, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  rcases le_or_gt u 0 with hu0 | hu0
  · by_cases h1 : u ∈ Ioc 0 ε <;> by_cases h2 : u ∈ Ioc (0 : ℝ) 1 <;>
      simp [h1, h2, tanakaKernel_eq_zero_of_le_zero hu0]
  · rcases le_or_gt u ε with huε | huε
    · have h1 : u ∈ Ioc 0 ε := ⟨hu0, huε⟩
      have h2 : u ∈ Ioc (0 : ℝ) 1 := ⟨hu0, huε.trans hε1⟩
      simp [h1, h2]
    · have h1 : u ∉ Ioc 0 ε := fun hm ↦ huε.not_ge hm.2
      by_cases h2 : u ∈ Ioc (0 : ℝ) 1 <;> simp [h1, h2, tanakaKernel_eq_zero_of_ge hε huε.le]

private lemma tendsto_cleanTanakaDeriv_dyadic (z : ℝ) :
    Tendsto (fun n : ℕ ↦ cleanTanakaDeriv ((2 : ℝ)⁻¹ ^ n) z) atTop
      (𝓝 ((Ioi (0 : ℝ)).indicator 1 z)) := by
  have h0 : (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) 0 = 0 := by simp
  simpa [cleanTanakaDeriv, h0] using
    (tendsto_tanakaDeriv_dyadic z).sub (tendsto_tanakaDeriv_dyadic 0)

private lemma zero_integral_stopped_N {v : StieltjesFunction ℝ} (_hv : StrictMono v) (x : ℝ)
    {f h : ℝ → ℝ} (hfg : HasFellerGen StieltjesFunction.id v f h) (hh_cont : Continuous h)
    {T : ℝ≥0} {σ : C(ℝ≥0, ℝ) → ℝ≥0}
    (hσ : IsStoppingTime augFiltration (fun ω ↦ (σ ω : WithTop ℝ≥0))) (hσ_le : ∀ ω, σ ω ≤ T)
    {N : ℕ} (hbound_space : ∀ ω ∉ wienerBadSet, ∀ s ≤ σ ω, |ω s| ≤ (N : ℝ) + 1) :
    ∫ ω, (@ite _ (ω ∈ wienerBadSet) (Classical.propDecidable _) 0
      (f (x + ω (σ ω)) - f x -
        (1 / 2 : ℝ) * ∫ z : ℝ, h z * wienerLocalTime ω (z - x) (σ ω) ∂v.measure))
      ∂canonicalWienerMeasure = 0 := by
  classical
  let P₀ := canonicalWienerMeasure
  obtain ⟨D, _, hD_v, hD_u⟩ := hasFellerGen_iff.mp hfg
  let L₀ : ℝ := x - ((N : ℝ) + 2)
  let R₀ : ℝ := x + ((N : ℝ) + 2)
  have hLR : L₀ ≤ R₀ := by dsimp [L₀, R₀]; linarith
  let μ₀ : Measure ℝ := v.measure.restrict (Ioc L₀ R₀)
  have : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, StieltjesFunction.measure_Ioc]⟩
  have hh_int : Integrable h μ₀ :=
    (hh_cont.continuousOn.integrableOn_Icc (μ := v.measure)).mono_set Ioc_subset_Icc_self
  let CD : ℝ := |D L₀| + ∫ z, |h z| ∂μ₀
  have hCD_nn : 0 ≤ CD := add_nonneg (abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)
  let εk (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ k
  have hεk_pos (k : ℕ) : 0 < εk k := by positivity
  have hεk_le_one (k : ℕ) : εk k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  let hk (k : ℕ) (y : ℝ) : ℝ := (1 / 2 : ℝ) * ∫ z, h z * tanakaKernel (εk k) (y - z) ∂μ₀
  let Dk (k : ℕ) (y : ℝ) : ℝ := D L₀ + ∫ z, h z * cleanTanakaDeriv (εk k) (y - z) ∂μ₀
  let fk (k : ℕ) (y : ℝ) : ℝ := f L₀ + ∫ w in L₀..y, Dk k w
  obtain ⟨Mh_loc, hMh_loc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hh_cont.continuousOn (s := Icc L₀ R₀))
  have hMh_nn : 0 ≤ Mh_loc := (norm_nonneg _).trans (hMh_loc L₀ ⟨le_rfl, hLR⟩)
  have hhk_cont (k : ℕ) : Continuous (hk k) := by
    refine continuous_const.mul <| MeasureTheory.continuous_of_dominated
      (fun y ↦ (hh_cont.mul ((continuous_tanakaKernel (hεk_pos k)).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (bound := fun z ↦ |h z| * (2 / εk k))
      (fun y ↦ .of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tanakaKernel_nonneg (hεk_pos k) _)]
        exact mul_le_mul_of_nonneg_left (tanakaKernel_le_two_div (hεk_pos k) _) (abs_nonneg _))
      (hh_int.abs.mul_const _)
      (.of_forall fun z ↦ continuous_const.mul ((continuous_tanakaKernel (hεk_pos k)).comp
        (continuous_id.sub continuous_const)))
  have hhk_bdd (k : ℕ) : ∃ Mk, ∀ y, |hk k y| ≤ Mk := by
    refine ⟨(1 / 2 : ℝ) * (∫ z, |h z| ∂μ₀) * (2 / εk k), fun y ↦ ?_⟩
    dsimp [hk]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← integral_mul_const]
    refine abs_integral_le_integral_abs.trans (integral_mono
      ((hh_int.abs.mul_const (2 / εk k)).mono'
        (hh_cont.mul ((continuous_tanakaKernel (hεk_pos k)).comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable
        (.of_forall fun z ↦ by
          change |h z * tanakaKernel (εk k) (y - z)| ≤ |h z| * (2 / εk k)
          rw [abs_mul, abs_of_nonneg (tanakaKernel_nonneg (hεk_pos k) _)]
          exact mul_le_mul_of_nonneg_left (tanakaKernel_le_two_div (hεk_pos k) _)
            (abs_nonneg _))).abs
      (hh_int.abs.mul_const _) fun z ↦ by
        rw [abs_mul, abs_of_nonneg (tanakaKernel_nonneg (hεk_pos k) _)]
        exact mul_le_mul_of_nonneg_left (tanakaKernel_le_two_div (hεk_pos k) _) (abs_nonneg _))
  have hDk_eq_ivl (k : ℕ) (y : ℝ) : Dk k y = D L₀ + ∫ w in L₀..y, 2 * hk k w := by
    dsimp [Dk, hk]
    congr 1
    have hmul : ∀ w, 2 * ((1 / 2 : ℝ) * ∫ z, h z * tanakaKernel (εk k) (w - z) ∂μ₀) =
        ∫ z, h z * tanakaKernel (εk k) (w - z) ∂μ₀ := fun w ↦ by ring
    simp_rw [hmul]
    let a := min L₀ y
    let b := max L₀ y
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ h p.2 * tanakaKernel (εk k) (p.1 - p.2))
        ((volume.restrict (Ioc a b)).prod μ₀) := by
      have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
      have hcont2 : Continuous (fun p : ℝ × ℝ ↦ h p.2 * tanakaKernel (εk k) (p.1 - p.2)) :=
        (hh_cont.comp continuous_snd).mul
          ((continuous_tanakaKernel (hεk_pos k)).comp (continuous_fst.sub continuous_snd))
      refine Integrable.of_bound hcont2.aestronglyMeasurable (Mh_loc * (2 / εk k)) ?_
      have hae_z : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod μ₀), p.2 ∈ Ioc L₀ R₀ :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae_z] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tanakaKernel_nonneg (hεk_pos k) _)]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMh_loc p.2 ⟨hp.1.le, hp.2⟩)
        (tanakaKernel_le_two_div (hεk_pos k) _)
        (tanakaKernel_nonneg (hεk_pos k) _) hMh_nn
    rcases le_total L₀ y with hLy | hLy
    · have ha : a = L₀ := min_eq_left hLy
      have hb : b = y := max_eq_right hLy
      rw [intervalIntegral.integral_of_le hLy, ← ha, ← hb,
        integral_integral_swap (f := fun w z ↦ h z * tanakaKernel (εk k) (w - z)) hprod_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
      rw [ha, hb, ← intervalIntegral.integral_of_le hLy, intervalIntegral.integral_const_mul,
        intervalIntegral_tanakaKernel_clean (hεk_pos k) L₀ y z,
        cleanTanakaDeriv_eq_zero_of_nonpos (hεk_pos k) (sub_nonpos.mpr hz.1.le), sub_zero]
    · have ha : a = y := min_eq_right hLy
      have hb : b = L₀ := max_eq_left hLy
      rw [intervalIntegral.integral_of_ge hLy, ← ha, ← hb,
        integral_integral_swap (f := fun w z ↦ h z * tanakaKernel (εk k) (w - z)) hprod_int,
        ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
      rw [ha, hb, ← intervalIntegral.integral_of_le hLy, intervalIntegral.integral_const_mul,
        intervalIntegral_tanakaKernel_clean (hεk_pos k) y L₀ z,
        cleanTanakaDeriv_eq_zero_of_nonpos (hεk_pos k) (sub_nonpos.mpr hz.1.le)]; ring
  have hDk_deriv (k : ℕ) (y : ℝ) : HasDerivAt (Dk k) (2 * hk k y) y := by
    rw [funext (hDk_eq_ivl k)]
    have hc : Continuous (fun w ↦ 2 * hk k w) := continuous_const.mul (hhk_cont k)
    exact (hc.integral_hasStrictDerivAt L₀ y).hasDerivAt.const_add (D L₀)
  have hDk_cd (k : ℕ) : ContDiff ℝ 1 (Dk k) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y ↦ (hDk_deriv k y).differentiableAt, ?_⟩
    rw [show deriv (Dk k) = fun y ↦ 2 * hk k y from funext fun y ↦ (hDk_deriv k y).deriv]
    exact continuous_const.mul (hhk_cont k)
  have hfk_deriv (k : ℕ) (y : ℝ) : HasDerivAt (fk k) (Dk k y) y :=
    (((hDk_cd k).continuous.integral_hasStrictDerivAt L₀ y).hasDerivAt).const_add (f L₀)
  have hfk_cd (k : ℕ) : ContDiff ℝ 2 (fk k) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun y ↦ (hfk_deriv k y).differentiableAt, by simp, ?_⟩
    rw [show deriv (fk k) = Dk k from funext fun y ↦ (hfk_deriv k y).deriv]
    exact hDk_cd k
  have hDk_bdd (k : ℕ) (y : ℝ) : |Dk k y| ≤ CD := by
    dsimp [Dk, CD]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    have hcd_clean : Continuous (cleanTanakaDeriv (εk k)) :=
      ((contDiff_one_tanakaDeriv (hεk_pos k)).continuous).sub continuous_const
    refine abs_integral_le_integral_abs.trans (integral_mono
      (hh_int.abs.mono'
        (hh_cont.mul (hcd_clean.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        (.of_forall fun z ↦ by
          have hm := cleanTanakaDeriv_mem_Icc (hεk_pos k) (y - z)
          change |h z * cleanTanakaDeriv (εk k) (y - z)| ≤ |h z|
          rw [abs_mul, abs_of_nonneg hm.1]
          exact (mul_le_mul_of_nonneg_left hm.2 (abs_nonneg (h z))).trans_eq (mul_one _))).abs
      hh_int.abs fun z ↦ by
        have hm := cleanTanakaDeriv_mem_Icc (hεk_pos k) (y - z)
        rw [abs_mul, abs_of_nonneg hm.1]
        exact (mul_le_mul_of_nonneg_left hm.2 (abs_nonneg (h z))).trans_eq (mul_one _))
  have hσ_meas : Measurable σ := measurable_untopD_zero.comp hσ.measurable'
  let gk (k : ℕ) (ω : C(ℝ≥0, ℝ)) : ℝ :=
    if ω ∈ wienerBadSet then 0
    else fk k (x + ω (σ ω)) - fk k x - ∫ r in (0 : ℝ)..(σ ω : ℝ), hk k (x + ω r.toNNReal)
  have hgk_meas (k : ℕ) : Measurable (gk k) := by
    refine Measurable.ite measurableSet_wienerBadSet (measurable_const (a := (0 : ℝ))) ?_
    exact (((hfk_cd k).continuous.measurable.comp
      ((continuous_eval.measurable.comp (measurable_id.prodMk hσ_meas)).const_add x)).sub
      measurable_const).sub
      (measurable_intervalIntegral_zero (NNReal.continuous_coe.measurable.comp hσ_meas)
        (fun ω ↦ (σ ω).coe_nonneg)
        ((hhk_cont k).measurable.comp ((continuous_eval.measurable.comp
          (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))).const_add x)))
  have hgk_props (k : ℕ) :
      Integrable (fun ω ↦ (gk k ω) ^ 2) P₀ ∧
      ∫ ω, gk k ω ∂P₀ = 0 ∧
      ∫ ω, (gk k ω) ^ 2 ∂P₀ ≤ ((T : ℝ) + 1) * CD ^ 2 := by
    let Gk : ℝ → ℝ := fun y ↦ fk k (x + y)
    have hGk_cd : ContDiff ℝ 2 Gk :=
      (hfk_cd k).comp (contDiff_const.add contDiff_id)
    have hGk_d1 : deriv Gk = fun y ↦ Dk k (x + y) := funext fun y ↦ by
      simpa only [Function.comp_def, mul_one] using
        ((hfk_deriv k (x + y)).comp y ((hasDerivAt_id y).const_add x)).deriv
    have hGk_d2 : deriv (deriv Gk) = fun y ↦ 2 * hk k (x + y) := funext fun y ↦ by
      rw [hGk_d1]
      simpa only [Function.comp_def, mul_one] using
        ((hDk_deriv k (x + y)).comp y ((hasDerivAt_id y).const_add x)).deriv
    have hWf := isFilteredPreBrownianReal_augFiltration
    have hWp : IsStronglyPredictable augFiltration wienerCoord :=
      hWf.adapted.stronglyAdapted.isStronglyPredictable_of_continuous fun ω ↦ ω.continuous
    have hito := (IsItoProcess.of_brownian hWf (.of_forall fun ω ↦ ω.continuous) hWp).comp_contDiff
      hGk_cd
    have hbi : BrownianIntegrable augFiltration P₀ (fun s ω ↦ Dk k (x + ω s)) := by
      have hpred : IsStronglyPredictable augFiltration (fun s ω ↦ Dk k (x + ω s)) :=
        (((hDk_cd k).continuous.comp (continuous_const.add continuous_id)).measurable.comp
          hWp.measurable).stronglyMeasurable
      refine ⟨hpred, fun U ↦ MemLp.of_bound
        (hpred.mono augFiltration.predictable_le_prod).aestronglyMeasurable CD
        (.of_forall fun p ↦ (Real.norm_eq_abs _).trans_le (hDk_bdd k _))⟩
    have hμ_eq : (fun u ω ↦ deriv Gk (wienerCoord u ω) * (0 : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) u ω +
        (1 / 2) * deriv (deriv Gk) (wienerCoord u ω) * (1 : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) u ω ^ 2) =
        fun u ω ↦ hk k (x + ω u) := by
      ext u ω; rw [hGk_d2, hGk_d1]; simp [wienerCoord_apply]
    have hσ_eq : (fun u ω ↦ deriv Gk (wienerCoord u ω) * (1 : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) u ω) =
        fun u ω ↦ Dk k (x + ω u) := by
      ext u ω; rw [hGk_d1]; simp [wienerCoord_apply]
    rw [hμ_eq, hσ_eq] at hito
    obtain ⟨Ic, _, _, hIc_ae, hIc_sq, hIc_zero, hIc_le⟩ :=
      stopped_itoIntegral_zero_and_sq_le hCD_nn hbi (fun _ _ ↦ hDk_bdd k _) hσ hσ_le
    have hae_gk : gk k =ᵐ[P₀] fun ω ↦ Ic (σ ω) ω := by
      filter_upwards [ae_notMem_wienerBadSet, hito.eq_indist,
        hWf.localItoIntegral_eq_itoIntegral_indist (.of_forall fun ω ↦ ω.continuous) hbi,
        hIc_ae] with ω hω heq_ito hloc hIc_eq
      have hg := goodWienerPath_of_notMem hω
      have h1 := heq_ito (σ ω)
      have h2 := hloc (σ ω)
      have h3 := hIc_eq (σ ω)
      have hivl : ∫ s in Ioc 0 (σ ω), hk k (x + ω s) ∂TauCeti.nnvolume =
          ∫ r in (0 : ℝ)..(σ ω : ℝ), hk k (x + ω r.toNNReal) := by
        have htm := TauCeti.Probability.integral_timeMeasure_eq_setIntegral (σ ω)
          (fun s ↦ hk k (x + ω s))
        rw [TauCeti.Probability.timeMeasure_def, ← TauCeti.nnvolume_def] at htm
        exact htm.trans (intervalIntegral.integral_of_le (σ ω).coe_nonneg).symm
      dsimp [gk, Gk] at h1 ⊢
      simp only [hω, ↓reduceIte]
      rw [hg.1, add_zero, hivl, h2, ← h3] at h1
      linarith
    exact ⟨hIc_sq.congr (hae_gk.symm.mono fun _ h ↦ congrArg (· ^ 2) h),
      (integral_congr_ae hae_gk).trans hIc_zero,
      (integral_congr_ae (hae_gk.mono fun _ h ↦ congrArg (· ^ 2) h)).trans_le hIc_le⟩
  have hfk_tendsto (y : ℝ) (hy : y ∈ Icc L₀ R₀) :
      Tendsto (fun k ↦ fk k y) atTop (𝓝 (f y)) := by
    have hatoms_null : volume {w ∈ Ioc L₀ R₀ | v.measure {w} ≠ 0} = 0 :=
      (countable_atoms_Ioc v L₀ R₀).measure_zero volume
    have hae_Dk : ∀ᵐ w ∂(volume.restrict (Ioc L₀ y)),
        Tendsto (fun k ↦ Dk k w) atTop (𝓝 (D w)) := by
      have hae_noatom : ∀ᵐ w ∂(volume.restrict (Ioc L₀ y)), v.measure {w} = 0 := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hae_compl : ∀ᵐ w ∂volume, w ∉ {w ∈ Ioc L₀ R₀ | v.measure {w} ≠ 0} :=
          compl_mem_ae_iff.mpr hatoms_null
        filter_upwards [hae_compl] with w hw hmem
        by_contra hne
        exact hw ⟨⟨hmem.1, hmem.2.trans hy.2⟩, hne⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_noatom] with w hw hnoatom
      dsimp [Dk]
      have hlim_ind : Tendsto (fun k ↦ ∫ z, h z * cleanTanakaDeriv (εk k) (w - z) ∂μ₀) atTop
          (𝓝 (∫ z, h z * (Ioi (0 : ℝ)).indicator 1 (w - z) ∂μ₀)) :=
        tendsto_integral_of_dominated_convergence (fun z ↦ |h z|)
          (fun k ↦ (hh_cont.mul
            ((((contDiff_one_tanakaDeriv (hεk_pos k)).continuous).sub continuous_const).comp
              (continuous_const.sub continuous_id))).aestronglyMeasurable)
          hh_int.abs
          (fun k ↦ .of_forall fun z ↦ by
            have hm := cleanTanakaDeriv_mem_Icc (hεk_pos k) (w - z)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hm.1]
            exact (mul_le_mul_of_nonneg_left hm.2 (abs_nonneg _)).trans_eq (mul_one _))
          (.of_forall fun z ↦ (tendsto_cleanTanakaDeriv_dyadic (w - z)).const_mul (h z))
      have heq_w : D L₀ + ∫ z, h z * (Ioi (0 : ℝ)).indicator 1 (w - z) ∂μ₀ = D w := by
        have h1 : ∫ z, h z * (Ioi (0 : ℝ)).indicator 1 (w - z) ∂μ₀ =
            ∫ z in Ioo L₀ w, h z ∂v.measure := by
          dsimp [μ₀]
          rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          by_cases hzw : z < w
          · have hpos : 0 < w - z := sub_pos.mpr hzw
            by_cases hzL : L₀ < z
            · have hzR : z ≤ R₀ := hzw.le.trans (hw.2.trans hy.2)
              simp [hzL, hzR, hzw, hpos]
            · simp [hzL]
          · have hnp : ¬ 0 < w - z := not_lt.mpr (sub_nonpos.mpr (not_lt.mp hzw))
            simp [hzw, hnp]
        have hae_set : (Ioo L₀ w : Set ℝ) =ᵐ[v.measure] Ioc L₀ w := by
          refine ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr Ioo_subset_Ioc_self], ?_⟩
          refine measure_mono_null (t := {w}) (fun z hz ↦ ?_) hnoatom
          simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, not_and, not_lt, mem_singleton_iff] at hz ⊢
          exact le_antisymm hz.1.2 (hz.2 hz.1.1)
        rw [h1, setIntegral_congr_set hae_set, ← (hD_v L₀ w hw.1.le).2]
        ring
      rw [← heq_w]
      exact tendsto_const_nhds.add hlim_ind
    dsimp [fk]
    simp_rw [intervalIntegral.integral_of_le hy.1]
    have hfy : f y = f L₀ + ∫ w in Ioc L₀ y, D w := by
      have := (hD_u L₀ y hy.1).2
      rw [Real.volume_eq_stieltjes_id.symm] at this
      linarith
    rw [hfy]
    have : IsFiniteMeasure (volume.restrict (Ioc L₀ y)) := ⟨by simp⟩
    exact tendsto_const_nhds.add <|
      tendsto_integral_of_dominated_convergence (fun _ ↦ CD)
        (fun k ↦ (hDk_cd k).continuous.aestronglyMeasurable)
        (integrable_const CD)
        (fun k ↦ .of_forall fun w ↦ (Real.norm_eq_abs _).trans_le (hDk_bdd k w))
        hae_Dk
  let ZN (ω : C(ℝ≥0, ℝ)) : ℝ :=
    if ω ∈ wienerBadSet then 0
    else f (x + ω (σ ω)) - f x -
      (1 / 2 : ℝ) * ∫ z : ℝ, h z * wienerLocalTime ω (z - x) (σ ω) ∂v.measure
  have hZN_meas : Measurable ZN := by
    have hf_cont : Continuous f := hfg.continuous continuous_id
    have hj : Measurable (fun q : C(ℝ≥0, ℝ) × ℝ ↦
        h q.2 * cleanLocalTime q.1 (q.2 - x) (σ q.1)) :=
      (hh_cont.measurable.comp measurable_snd).mul
        (measurable_cleanLocalTime_triple.comp
          (measurable_fst.prodMk ((measurable_snd.sub (measurable_const (a := x))).prodMk
            (hσ_meas.comp measurable_fst))))
    let ZN' (ω : C(ℝ≥0, ℝ)) : ℝ :=
      if ω ∈ wienerBadSet then 0
      else f (x + ω (σ ω)) - f x -
        (1 / 2 : ℝ) * ∫ z, h z * cleanLocalTime ω (z - x) (σ ω) ∂μ₀
    have hZN'_m : Measurable ZN' :=
      Measurable.ite measurableSet_wienerBadSet (measurable_const (a := (0 : ℝ))) <|
        (((hf_cont.measurable.comp
          ((continuous_eval.measurable.comp (measurable_id.prodMk hσ_meas)).const_add x)).sub
          measurable_const).sub
          (measurable_const.mul hj.stronglyMeasurable.integral_prod_right'.measurable))
    have heq : ZN = ZN' := funext fun ω ↦ by
      by_cases hω : ω ∈ wienerBadSet
      · simp [ZN, ZN', hω]
      · dsimp [ZN, ZN', μ₀]
        simp only [hω, ↓reduceIte]
        congr 2
        rw [← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ Ioc L₀ R₀
        · simp [hz, cleanLocalTime_def, hω]
        · have hgt : (N : ℝ) + 1 < |z - x| := by
            by_contra hle
            have habs := abs_le.mp (not_lt.mp hle)
            exact hz ⟨by dsimp [L₀]; linarith, by dsimp [R₀]; linarith⟩
          have hg := goodWienerPath_of_notMem hω
          have h0 : wienerLocalTime ω (z - x) (σ ω) = 0 :=
            (hg.2.2.2.1 (z - x) 0 (σ ω) zero_le fun s hs heq ↦
              hgt.not_ge (heq ▸ hbound_space ω hω s hs.2)).trans (hg.2.1 _)
          dsimp only
          rw [h0, mul_zero, indicator_of_notMem hz]
    rwa [heq]
  have hgk_pt (ω : C(ℝ≥0, ℝ)) : Tendsto (fun k ↦ gk k ω) atTop (𝓝 (ZN ω)) := by
    by_cases hω : ω ∈ wienerBadSet
    · simp [gk, ZN, hω]
    · dsimp [gk, ZN]
      simp only [hω, ↓reduceIte]
      have hg := goodWienerPath_of_notMem hω
      have hb_ω : |ω (σ ω)| ≤ (N : ℝ) + 1 := hbound_space ω hω (σ ω) le_rfl
      have hx_mem : x ∈ Icc L₀ R₀ := ⟨by dsimp [L₀]; linarith, by dsimp [R₀]; linarith⟩
      have hX_mem : x + ω (σ ω) ∈ Icc L₀ R₀ := by
        have habs := abs_le.mp hb_ω
        exact ⟨by dsimp [L₀]; linarith, by dsimp [R₀]; linarith⟩
      refine ((hfk_tendsto (x + ω (σ ω)) hX_mem).sub (hfk_tendsto x hx_mem)).sub ?_
      have hL_supp : ∀ y : ℝ, (N : ℝ) + 1 < |y| → wienerLocalTime ω y (σ ω) = 0 := fun y hy ↦
        (hg.2.2.2.1 y 0 (σ ω) zero_le fun s hs heq ↦
          hy.not_ge (heq ▸ hbound_space ω hω s hs.2)).trans (hg.2.1 y)
      have hocc_k (k : ℕ) : ∫ r in (0 : ℝ)..(σ ω : ℝ), hk k (x + ω r.toNNReal) =
          (1 / 2 : ℝ) * ∫ z, h z *
            (∫ u in Icc 0 (εk k), tanakaKernel (εk k) u *
              wienerLocalTime ω (z - x + u) (σ ω)) ∂μ₀ := by
        obtain ⟨Mk, hMk⟩ := hhk_bdd k
        have hhk_m : Measurable (fun a : ℝ ↦ hk k (x + a)) :=
          ((hhk_cont k).comp (continuous_const.add continuous_id)).measurable
        rw [intervalIntegral_eq_integral_wienerLocalTime hg hhk_m (fun a ↦ hMk (x + a)) (σ ω)]
        dsimp [hk]
        let A_ivl : Set ℝ := Icc (-(N : ℝ) - 2) ((N : ℝ) + 2)
        have : IsFiniteMeasure (volume.restrict A_ivl) := ⟨by simp [A_ivl]⟩
        have hcut : ∫ a : ℝ, ((1 / 2 : ℝ) * ∫ z, h z * tanakaKernel (εk k) (x + a - z) ∂μ₀) *
            wienerLocalTime ω a (σ ω) =
            (1 / 2 : ℝ) * ∫ a in A_ivl, (∫ z, h z * tanakaKernel (εk k) (x + a - z) ∂μ₀) *
              wienerLocalTime ω a (σ ω) := by
          rw [← integral_indicator measurableSet_Icc, ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun a ↦ ?_)
          dsimp only
          by_cases ha : a ∈ A_ivl
          · rw [indicator_of_mem ha]; ring
          · have hgt : (N : ℝ) + 1 < |a| := by
              by_contra hle; have habs := abs_le.mp (not_lt.mp hle)
              exact ha ⟨by linarith, by linarith⟩
            rw [hL_supp a hgt, mul_zero, indicator_of_notMem ha, mul_zero]
        rw [hcut]
        congr 1
        obtain ⟨BL, hBL⟩ := isCompact_Icc.exists_bound_of_continuousOn
          ((hg.2.2.1.comp (continuous_id.prodMk continuous_const)).continuousOn (s := A_ivl))
        have hprod : Integrable
            (fun p : ℝ × ℝ ↦ h p.2 * tanakaKernel (εk k) (x + p.1 - p.2) *
              wienerLocalTime ω p.1 (σ ω))
            ((volume.restrict A_ivl).prod μ₀) := by
          have hcont2 : Continuous (fun p : ℝ × ℝ ↦
              h p.2 * tanakaKernel (εk k) (x + p.1 - p.2) * wienerLocalTime ω p.1 (σ ω)) :=
            ((hh_cont.comp continuous_snd).mul ((continuous_tanakaKernel (hεk_pos k)).comp
              ((continuous_const.add continuous_fst).sub continuous_snd))).mul
              (hg.2.2.1.comp (continuous_fst.prodMk continuous_const))
          refine Integrable.of_bound hcont2.aestronglyMeasurable
            (Mh_loc * (2 / εk k) * BL) ?_
          have hae1 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict A_ivl).prod μ₀), p.1 ∈ A_ivl :=
            Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
          have hae2 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict A_ivl).prod μ₀), p.2 ∈ Ioc L₀ R₀ :=
            Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
          filter_upwards [hae1, hae2] with p hp1 hp2
          rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (tanakaKernel_nonneg (hεk_pos k) _),
            abs_of_nonneg (wienerLocalTime_nonneg_of_good hg _ _)]
          exact mul_le_mul
            (mul_le_mul (by simpa [Real.norm_eq_abs] using hMh_loc p.2 ⟨hp2.1.le, hp2.2⟩)
              (tanakaKernel_le_two_div (hεk_pos k) _)
              (tanakaKernel_nonneg (hεk_pos k) _) hMh_nn)
            (by simpa [Real.norm_eq_abs, abs_of_nonneg (wienerLocalTime_nonneg_of_good hg _ _)]
              using hBL p.1 hp1)
            (wienerLocalTime_nonneg_of_good hg _ _)
            (mul_nonneg hMh_nn (div_nonneg zero_le_two (hεk_pos k).le))
        have hpull (a : ℝ) : (∫ z, h z * tanakaKernel (εk k) (x + a - z) ∂μ₀) *
            wienerLocalTime ω a (σ ω) =
            ∫ z, h z * tanakaKernel (εk k) (x + a - z) * wienerLocalTime ω a (σ ω) ∂μ₀ :=
          (integral_mul_const _ _).symm
        simp_rw [hpull]
        rw [integral_integral_swap
          (f := fun a z ↦ h z * tanakaKernel (εk k) (x + a - z) * wienerLocalTime ω a (σ ω))
          hprod]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        simp_rw [mul_assoc (h z)]
        rw [integral_const_mul]
        congr 1
        have hfull_a : ∫ a in A_ivl, tanakaKernel (εk k) (x + a - z) * wienerLocalTime ω a (σ ω) =
            ∫ a : ℝ, tanakaKernel (εk k) (a - (z - x)) * wienerLocalTime ω a (σ ω) := by
          rw [← integral_indicator measurableSet_Icc]
          refine integral_congr_ae (.of_forall fun a ↦ ?_)
          dsimp only
          have harg : x + a - z = a - (z - x) := by ring
          by_cases ha : a ∈ A_ivl
          · rw [indicator_of_mem ha, harg]
          · have hgt : (N : ℝ) + 1 < |a| := by
              by_contra hle; have habs := abs_le.mp (not_lt.mp hle)
              exact ha ⟨by linarith, by linarith⟩
            rw [indicator_of_notMem ha, hL_supp a hgt, mul_zero]
        rw [hfull_a, ← integral_add_left_eq_self
          (fun a : ℝ ↦ tanakaKernel (εk k) (a - (z - x)) * wienerLocalTime ω a (σ ω)) (z - x),
          ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        dsimp only
        have hsub : z - x + u - (z - x) = u := by ring
        rw [hsub]
        by_cases hu : u ∈ Icc 0 (εk k)
        · rw [indicator_of_mem hu]
        · have h0 : tanakaKernel (εk k) u = 0 := by
            rcases lt_or_ge u 0 with hu0 | hu0
            · exact tanakaKernel_eq_zero_of_le_zero hu0.le
            · exact tanakaKernel_eq_zero_of_ge (hεk_pos k) (not_le.mp fun hle ↦ hu ⟨hu0, hle⟩).le
          rw [h0, zero_mul, indicator_of_notMem hu]
      simp_rw [hocc_k]
      have htarget_eq : ∫ z : ℝ, h z * wienerLocalTime ω (z - x) (σ ω) ∂v.measure =
          ∫ z, h z * wienerLocalTime ω (z - x) (σ ω) ∂μ₀ := by
        dsimp [μ₀]
        rw [← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ Ioc L₀ R₀
        · simp [hz]
        · have hgt : (N : ℝ) + 1 < |z - x| := by
            by_contra hle
            have habs := abs_le.mp (not_lt.mp hle)
            exact hz ⟨by dsimp [L₀]; linarith, by dsimp [R₀]; linarith⟩
          dsimp only
          rw [hL_supp (z - x) hgt, mul_zero, indicator_of_notMem hz]
      rw [htarget_eq]
      obtain ⟨BL_max, hBL_max⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hg.2.2.1.comp (continuous_id.prodMk (continuous_const (y := σ ω)))).continuousOn
          (s := Icc (-(N : ℝ) - 2) ((N : ℝ) + 2)))
      have hBL0 : 0 ≤ BL_max := (norm_nonneg _).trans (hBL_max 0 ⟨by linarith, by linarith⟩)
      have hL_global (y : ℝ) : wienerLocalTime ω y (σ ω) ≤ BL_max := by
        by_cases hy : y ∈ Icc (-(N : ℝ) - 2) ((N : ℝ) + 2)
        · exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hBL_max y hy)
        · have hgt : (N : ℝ) + 1 < |y| := by
            by_contra hle
            have habs := abs_le.mp (not_lt.mp hle)
            exact hy ⟨by linarith, by linarith⟩
          rw [hL_supp y hgt]; exact hBL0
      refine Tendsto.const_mul (1 / 2 : ℝ) <|
        tendsto_integral_of_dominated_convergence (fun z ↦ |h z| * BL_max)
          (fun k ↦ (hh_cont.mul <|
            MeasureTheory.continuous_of_dominated
              (fun z ↦ ((continuous_tanakaKernel (hεk_pos k)).mul
                (hg.2.2.1.comp (((continuous_const (y := z - x)).add
                  continuous_id).prodMk (continuous_const (y := σ ω))))).aestronglyMeasurable)
              (bound := fun _ ↦ (2 / εk k) * BL_max)
              (fun z ↦ .of_forall fun u ↦ by
                change |tanakaKernel (εk k) u * wienerLocalTime ω (z - x + u) (σ ω)| ≤
                  (2 / εk k) * BL_max
                rw [abs_mul, abs_of_nonneg (tanakaKernel_nonneg (hεk_pos k) u),
                  abs_of_nonneg (wienerLocalTime_nonneg_of_good hg _ _)]
                exact mul_le_mul (tanakaKernel_le_two_div (hεk_pos k) u) (hL_global _)
                  (wienerLocalTime_nonneg_of_good hg _ _) (by positivity))
              (integrableOn_const (hs := measure_Icc_lt_top.ne))
              (.of_forall fun u ↦ (continuous_const (y := tanakaKernel (εk k) u)).mul
                (hg.2.2.1.comp
                  (((continuous_id.sub (continuous_const (y := x))).add
                    (continuous_const (y := u))).prodMk
                    (continuous_const (y := σ ω)))))).aestronglyMeasurable)
          (hh_int.abs.mul_const BL_max)
          (fun k ↦ .of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hnn_int : 0 ≤ ∫ u in Icc 0 (εk k),
                tanakaKernel (εk k) u * wienerLocalTime ω (z - x + u) (σ ω) :=
              setIntegral_nonneg measurableSet_Icc fun u _ ↦
                mul_nonneg (tanakaKernel_nonneg (hεk_pos k) u)
                  (wienerLocalTime_nonneg_of_good hg _ _)
            rw [abs_of_nonneg hnn_int]
            have hle : ∫ u in Icc 0 (εk k),
                tanakaKernel (εk k) u * wienerLocalTime ω (z - x + u) (σ ω) ≤
                ∫ u in Icc 0 (εk k), tanakaKernel (εk k) u * BL_max :=
              setIntegral_mono_on
                (((continuous_tanakaKernel (hεk_pos k)).mul
                  (hg.2.2.1.comp (((continuous_const (y := z - x)).add continuous_id).prodMk
                    (continuous_const (y := σ ω))))).continuousOn.integrableOn_Icc)
                (((continuous_tanakaKernel (hεk_pos k)).mul
                  (continuous_const (y := BL_max))).continuousOn.integrableOn_Icc)
                measurableSet_Icc fun u _ ↦
                  mul_le_mul_of_nonneg_left (hL_global _) (tanakaKernel_nonneg (hεk_pos k) u)
            rw [integral_mul_const,
              integral_tanakaKernel_eq_clean (hεk_pos k) (hεk_le_one k)] at hle
            exact hle.trans
              (mul_le_of_le_one_left hBL0 (cleanTanakaDeriv_mem_Icc (hεk_pos k) 1).2))
          (.of_forall fun z ↦ Tendsto.const_mul (h z) <| by
            have hLy_cont : Continuous (fun y : ℝ ↦ wienerLocalTime ω y (σ ω)) :=
              hg.2.2.1.comp (continuous_id.prodMk continuous_const)
            have hdiff0 : Tendsto (fun k : ℕ ↦ ∫ u in Icc 0 (εk k), tanakaKernel (εk k) u *
                (wienerLocalTime ω (z - x + u) (σ ω) - wienerLocalTime ω (z - x) (σ ω)))
                atTop (𝓝 0) := by
              rw [Metric.tendsto_atTop]
              intro η hη
              obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hLy_cont (z - x) (η / 2)
                (half_pos hη)
              have hpow0 : Tendsto εk atTop (𝓝 0) :=
                tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
              obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hpow0.eventually (Iio_mem_nhds hδ))
              refine ⟨K₀, fun k hk ↦ ?_⟩
              have hε_lt : εk k < δ := hK₀ k hk
              rw [Real.dist_eq, sub_zero]
              have hint_d := ((continuous_tanakaKernel (hεk_pos k)).mul
                ((hLy_cont.comp ((continuous_const (y := z - x)).add continuous_id)).sub
                  (continuous_const (y := (wienerLocalTime ω (z - x) (σ ω) : ℝ)))))
                |>.continuousOn.integrableOn_Icc (μ := volume) (a := 0) (b := εk k)
              have hle : |∫ u in Icc 0 (εk k), tanakaKernel (εk k) u *
                  (wienerLocalTime ω (z - x + u) (σ ω) - wienerLocalTime ω (z - x) (σ ω))| ≤
                  ∫ u in Icc 0 (εk k), tanakaKernel (εk k) u * (η / 2) := by
                refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
                  (g := fun u ↦ tanakaKernel (εk k) u * (η / 2)) hint_d.abs
                  (((continuous_tanakaKernel (hεk_pos k)).mul
                    (continuous_const (y := η / 2))).continuousOn.integrableOn_Icc (μ := volume))
                  measurableSet_Icc fun u hu ↦ ?_)
                rw [abs_mul, abs_of_nonneg (tanakaKernel_nonneg (hεk_pos k) u)]
                refine mul_le_mul_of_nonneg_left ?_ (tanakaKernel_nonneg (hεk_pos k) u)
                have hdu : dist (z - x + u) (z - x) < δ := by
                  rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hu.1]
                  exact hu.2.trans_lt hε_lt
                exact (Real.dist_eq _ _ ▸ hball (z - x + u) hdu).le
              rw [integral_mul_const,
                integral_tanakaKernel_eq_clean (hεk_pos k) (hεk_le_one k)] at hle
              exact (hle.trans (mul_le_of_le_one_left (half_pos hη).le
                (cleanTanakaDeriv_mem_Icc (hεk_pos k) 1).2)).trans_lt (half_lt_self hη)
            have hbase : Tendsto (fun k : ℕ ↦ cleanTanakaDeriv (εk k) 1 *
                wienerLocalTime ω (z - x) (σ ω)) atTop (𝓝 (wienerLocalTime ω (z - x) (σ ω))) := by
              have h1 : (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) 1 = 1 := by simp
              simpa [εk, h1] using
                (tendsto_cleanTanakaDeriv_dyadic 1).mul_const (wienerLocalTime ω (z - x) (σ ω))
            refine ( by simpa using hdiff0.add hbase : Tendsto _ atTop _ ).congr fun k ↦ ?_
            have hi1 : IntegrableOn
                (fun u ↦ tanakaKernel (εk k) u * wienerLocalTime ω (z - x + u) (σ ω))
                (Icc 0 (εk k)) volume :=
              ((continuous_tanakaKernel (hεk_pos k)).mul
                (hLy_cont.comp ((continuous_const (y := z - x)).add
                  continuous_id))).continuousOn.integrableOn_Icc
            have hi2 : IntegrableOn
                (fun u ↦ tanakaKernel (εk k) u * wienerLocalTime ω (z - x) (σ ω))
                (Icc 0 (εk k)) volume :=
              ((continuous_tanakaKernel (hεk_pos k)).mul
                (continuous_const (y := (wienerLocalTime ω (z - x) (σ ω) : ℝ))))
                |>.continuousOn.integrableOn_Icc
            have h1 := integral_sub hi1 hi2
            have h2 : ∫ u in Icc 0 (εk k),
                tanakaKernel (εk k) u * wienerLocalTime ω (z - x) (σ ω) =
                cleanTanakaDeriv (εk k) 1 * wienerLocalTime ω (z - x) (σ ω) := by
              rw [integral_mul_const, integral_tanakaKernel_eq_clean (hεk_pos k) (hεk_le_one k)]
            have hcon : ∫ u in Icc 0 (εk k), tanakaKernel (εk k) u *
                  (wienerLocalTime ω (z - x + u) (σ ω) - wienerLocalTime ω (z - x) (σ ω)) =
                ∫ u in Icc 0 (εk k), (tanakaKernel (εk k) u *
                  wienerLocalTime ω (z - x + u) (σ ω) -
                  tanakaKernel (εk k) u * wienerLocalTime ω (z - x) (σ ω)) :=
              setIntegral_congr_fun measurableSet_Icc fun u _ ↦ by ring
            linarith)
  exact (sq_bounded_zero_limit (by positivity) hgk_meas hZN_meas
    (fun k ↦ (hgk_props k).2.1) (fun k ↦ (hgk_props k).1) (fun k ↦ (hgk_props k).2.2)
    hgk_pt).2.2.1

private lemma abs_eval_le_of_le_firstHittingTime {R : ℝ} (hR : 0 < R) {ω : C(ℝ≥0, ℝ)}
    (hω0 : ω 0 = 0) {s : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ firstHittingTime {y : ℝ | R ≤ |y|} ω) :
    |ω s| ≤ R := by
  rcases lt_or_eq_of_le hs with hlt | heq
  · exact le_of_not_ge (not_mem_of_lt_firstHittingTime hlt)
  · by_cases hs0 : s = 0
    · subst hs0; simp [hω0, hR.le]
    · have hs_pos : (0 : ℝ≥0) < s := pos_iff_ne_zero.mpr hs0
      have hseq : Tendsto (fun n : ℕ ↦ s - min s (((n : ℝ≥0) + 1)⁻¹)) atTop (𝓝 s) := by
        rw [← NNReal.tendsto_coe]
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hmin : Tendsto (fun n : ℕ ↦ (min s (((n : ℝ≥0) + 1)⁻¹) : ℝ≥0)) atTop (𝓝 0) := by
          rw [← NNReal.tendsto_coe]
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
            (fun _ ↦ NNReal.coe_nonneg _)
            (fun n ↦ by exact_mod_cast min_le_right s (((n : ℝ≥0) + 1)⁻¹))
        simpa using (tendsto_const_nhds (x := (s : ℝ))).sub (NNReal.tendsto_coe.mpr hmin)
      refine le_of_tendsto ((ω.continuous.abs.tendsto s).comp hseq) (.of_forall fun n ↦
        le_of_not_ge (not_mem_of_lt_firstHittingTime ((ENNReal.coe_lt_coe.mpr ?_).trans_le hs)))
      exact tsub_lt_self hs_pos (lt_min hs_pos (inv_pos.mpr (by positivity)))

private lemma volkonskiiClock_le_of_le_stoppingTime (v : StieltjesFunction ℝ) (y : ℝ) (t u : ℝ≥0)
    (ω : C(ℝ≥0, ℝ)) (hle : (u : WithTop ℝ≥0) ≤ volkonskiiStoppingTime v y t ω) :
    volkonskiiClock v y u ω ≤ (t : ℝ) := by
  by_contra hgt
  push Not at hgt
  by_cases hu0 : u = 0
  · subst hu0; rw [volkonskiiClock_zero] at hgt; exact hgt.not_ge t.coe_nonneg
  · have hu_pos : (0 : ℝ≥0) < u := pos_iff_ne_zero.mpr hu0
    have hcont := (continuous_volkonskiiClock v y ω).tendsto u
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp hcont
      (volkonskiiClock v y u ω - (t : ℝ)) (sub_pos.mpr hgt)
    let r : ℝ≥0 := u - min u (δ / 2).toNNReal
    have hr_lt : r < u := tsub_lt_self hu_pos (lt_min hu_pos (Real.toNNReal_pos.mpr (half_pos hδ)))
    have hdr : dist r u < δ := by
      rw [NNReal.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr_lt.le))]
      dsimp only [r]
      rw [NNReal.coe_sub (min_le_left u (δ / 2).toNNReal), sub_sub_cancel]
      exact (NNReal.coe_le_coe.mpr (min_le_right u (δ / 2).toNNReal)).trans_lt
        ((Real.coe_toNNReal (δ / 2) (half_pos hδ).le).trans_lt (half_lt_self hδ))
    have hAr : (t : ℝ) ≤ volkonskiiClock v y r ω := by
      have hb := hball hdr
      rw [Real.dist_eq, abs_lt] at hb; linarith [hb.1]
    have hst_le : volkonskiiStoppingTime v y t ω ≤ (r : WithTop ℝ≥0) :=
      (volkonskiiStoppingTime_le_iff v y t r ω).mpr hAr
    exact (WithTop.coe_lt_coe.mpr hr_lt).not_ge (hle.trans hst_le)

/-- **Feller diffusion property of `volkonskiiLaw`**: for every strictly increasing Stieltjes speed
function `v : StieltjesFunction ℝ`, `volkonskiiLaw v` is a one-dimensional Feller diffusion on
natural scale `StieltjesFunction.id`. -/
theorem isFellerDiffusion_volkonskiiLaw {v : StieltjesFunction ℝ} (hv : StrictMono v) :
    IsFellerDiffusion StieltjesFunction.id v (volkonskiiLaw v) := by
  let P₀ := canonicalWienerMeasure
  have hFeller := isFellerPathLawFamily_volkonskiiLaw hv
  refine ⟨hFeller, fun x f h hfg hh_cont ⟨Mf, hMf⟩ ⟨Mh, hMh⟩ ↦ ?_⟩
  have hf_cont : Continuous f := hfg.continuous continuous_id
  refine martingale_of_markov_zero_integral hFeller.isMarkovPathLawFamily hf_cont hh_cont
    hMf hMh (fun y t ↦ ?_) x
  have hpath_m : Measurable (volkonskiiPath v y) :=
    (measurable_uncurry_volkonskiiPath hv).comp (measurable_const.prodMk measurable_id)
  let M : C(ℝ≥0, ℝ) → ℝ := fun ξ ↦
    f (ξ t) - f (ξ 0) - ∫ r in (0 : ℝ)..(t : ℝ), h (ξ r.toNNReal)
  have hM_meas : Measurable M :=
    ((hf_cont.measurable.comp (ContinuousMap.measurable_eval t)).sub
      (hf_cont.measurable.comp (ContinuousMap.measurable_eval 0))).sub
      (measurable_intervalIntegral_zero measurable_const (fun _ ↦ t.coe_nonneg)
        (hh_cont.measurable.comp (continuous_eval.measurable.comp
          (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))))
  rw [volkonskiiLaw_def, integral_map hpath_m.aemeasurable hM_meas.aestronglyMeasurable]
  let FN (N : ℕ) : Set ℝ := {w : ℝ | ((N : ℝ) + 1) ≤ |w|}
  have hFN_cl (N : ℕ) : IsClosed (FN N) :=
    isClosed_Ici.preimage continuous_abs
  let σN (N : ℕ) (ω : C(ℝ≥0, ℝ)) : ℝ≥0 :=
    (min (((N : ℝ≥0) + 1) : WithTop ℝ≥0)
      (min (volkonskiiStoppingTime v y t ω) (firstHittingTime (FN N) ω : WithTop ℝ≥0))).untopD 0
  have hσN_coe (N : ℕ) (ω : C(ℝ≥0, ℝ)) :
      (σN N ω : WithTop ℝ≥0) =
        min (((N : ℝ≥0) + 1) : WithTop ℝ≥0)
          (min (volkonskiiStoppingTime v y t ω) (firstHittingTime (FN N) ω : WithTop ℝ≥0)) := by
    let m := min (((N : ℝ≥0) + 1) : WithTop ℝ≥0)
      (min (volkonskiiStoppingTime v y t ω) (firstHittingTime (FN N) ω : WithTop ℝ≥0))
    have hm_ne : m ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_left _ _)
    cases hm : m with
    | top => exact absurd hm hm_ne
    | coe u =>
      change ((m.untopD 0 : ℝ≥0) : WithTop ℝ≥0) = m
      rw [hm]; rfl
  have hσN_st (N : ℕ) : IsStoppingTime augFiltration (fun ω ↦ (σN N ω : WithTop ℝ≥0)) := by
    simp_rw [hσN_coe N]
    have hhit : IsStoppingTime augFiltration (firstHittingTime (FN N) : C(ℝ≥0, ℝ) → WithTop ℝ≥0) :=
      fun u ↦ pathFiltration_le_augFiltration u _ (isStoppingTime_firstHittingTime (hFN_cl N) u)
    exact (isStoppingTime_const augFiltration ((N : ℝ≥0) + 1)).min
      ((isStoppingTime_volkonskiiStoppingTime v y t).min hhit)
  have hσN_le (N : ℕ) (ω : C(ℝ≥0, ℝ)) : σN N ω ≤ (N : ℝ≥0) + 1 := by
    rw [← WithTop.coe_le_coe, hσN_coe]
    exact min_le_left _ _
  have hσN_space (N : ℕ) (ω : C(ℝ≥0, ℝ)) (hω : ω ∉ wienerBadSet) (s : ℝ≥0) (hs : s ≤ σN N ω) :
      |ω s| ≤ (N : ℝ) + 1 := by
    have hle_hit : (s : ℝ≥0∞) ≤ firstHittingTime (FN N) ω := by
      have h1 : (s : WithTop ℝ≥0) ≤ (σN N ω : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hs
      rw [hσN_coe] at h1
      exact h1.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact abs_eval_le_of_le_firstHittingTime (by positivity) (goodWienerPath_of_notMem hω).1 hle_hit
  let ZN (N : ℕ) (ω : C(ℝ≥0, ℝ)) : ℝ :=
    @ite _ (ω ∈ wienerBadSet) (Classical.propDecidable _) 0
      (f (y + ω (σN N ω)) - f y -
        (1 / 2 : ℝ) * ∫ z : ℝ, h z * wienerLocalTime ω (z - y) (σN N ω) ∂v.measure)
  have hZN_zero (N : ℕ) : ∫ ω, ZN N ω ∂P₀ = 0 :=
    zero_integral_stopped_N hv y hfg hh_cont (hσN_st N) (hσN_le N) (hσN_space N)
  have hZN_meas (N : ℕ) : Measurable (ZN N) := by
    classical
    have hσ_m : Measurable (σN N) :=
      (measurable_untopD_zero.comp (hσN_st N).measurable' :
        Measurable fun ω ↦ ((σN N ω : WithTop ℝ≥0)).untopD 0)
    let μN : Measure ℝ := v.measure.restrict (Ioc (y - ((N : ℝ) + 2)) (y + ((N : ℝ) + 2)))
    have : IsFiniteMeasure μN := ⟨by simp [μN, StieltjesFunction.measure_Ioc]⟩
    have hj : Measurable (fun q : C(ℝ≥0, ℝ) × ℝ ↦
        h q.2 * cleanLocalTime q.1 (q.2 - y) (σN N q.1)) :=
      (hh_cont.measurable.comp measurable_snd).mul
        (measurable_cleanLocalTime_triple.comp
          (measurable_fst.prodMk ((measurable_snd.sub (measurable_const (a := y))).prodMk
            (hσ_m.comp measurable_fst))))
    let ZN' (ω : C(ℝ≥0, ℝ)) : ℝ :=
      if ω ∈ wienerBadSet then 0
      else f (y + ω (σN N ω)) - f y -
        (1 / 2 : ℝ) * ∫ z, h z * cleanLocalTime ω (z - y) (σN N ω) ∂μN
    have hZN'_m : Measurable ZN' :=
      Measurable.ite measurableSet_wienerBadSet (measurable_const (a := (0 : ℝ))) <|
        (((hf_cont.measurable.comp
          ((continuous_eval.measurable.comp (measurable_id.prodMk hσ_m)).const_add y)).sub
          measurable_const).sub
          (measurable_const.mul hj.stronglyMeasurable.integral_prod_right'.measurable))
    have heq : ZN N = ZN' := funext fun ω ↦ by
      by_cases hω : ω ∈ wienerBadSet
      · simp [ZN, ZN', hω]
      · dsimp [ZN, ZN', μN]
        simp only [hω, ↓reduceIte]
        congr 2
        rw [← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ Ioc (y - ((N : ℝ) + 2)) (y + ((N : ℝ) + 2))
        · simp [hz, cleanLocalTime_def, hω]
        · have hgt : (N : ℝ) + 1 < |z - y| := by
            by_contra hle
            have habs := abs_le.mp (not_lt.mp hle)
            exact hz ⟨by linarith, by linarith⟩
          have hg := goodWienerPath_of_notMem hω
          have h0 : wienerLocalTime ω (z - y) (σN N ω) = 0 :=
            (hg.2.2.2.1 (z - y) 0 (σN N ω) zero_le fun s hs heq ↦
              hgt.not_ge (heq ▸ hσN_space N ω hω s hs.2)).trans (hg.2.1 _)
          dsimp only
          rw [h0, mul_zero, indicator_of_notMem hz]
    rwa [heq]
  have hMf0 : 0 ≤ Mf := (abs_nonneg _).trans (hMf 0)
  have hMh0 : 0 ≤ Mh := (abs_nonneg _).trans (hMh 0)
  have hZN_bdd (N : ℕ) (ω : C(ℝ≥0, ℝ)) : |ZN N ω| ≤ 2 * Mf + Mh * (t : ℝ) := by
    by_cases hω : ω ∈ wienerBadSet
    · simp only [ZN, hω, ↓reduceIte, abs_zero]; positivity
    · dsimp [ZN]
      simp only [hω, ↓reduceIte]
      have hg := goodWienerPath_of_notMem hω
      have hL_int := integrable_wienerLocalTime_stieltjes v y (σN N ω) hg
      have hhL_int : Integrable (fun z : ℝ ↦ h z * wienerLocalTime ω (z - y) (σN N ω)) v.measure :=
        (hL_int.const_mul Mh).mono'
          (hh_cont.mul (hg.2.2.1.comp
            ((continuous_id.sub (continuous_const (y := y))).prodMk
              (continuous_const (y := σN N ω))))).aestronglyMeasurable
          (.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (wienerLocalTime_nonneg_of_good hg _ _)]
            exact mul_le_mul_of_nonneg_right (hMh z) (wienerLocalTime_nonneg_of_good hg _ _))
      have hle_τ : (σN N ω : WithTop ℝ≥0) ≤ volkonskiiStoppingTime v y t ω := by
        rw [hσN_coe]; exact (min_le_right _ _).trans (min_le_left _ _)
      have hclock_le : volkonskiiClock v y (σN N ω) ω ≤ (t : ℝ) :=
        volkonskiiClock_le_of_le_stoppingTime v y t (σN N ω) ω hle_τ
      have hdrift_le : |(1 / 2 : ℝ) * ∫ z : ℝ, h z * wienerLocalTime ω (z - y) (σN N ω)
          ∂v.measure| ≤ Mh * (t : ℝ) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hi : |∫ z : ℝ, h z * wienerLocalTime ω (z - y) (σN N ω) ∂v.measure| ≤
            ∫ z : ℝ, Mh * wienerLocalTime ω (z - y) (σN N ω) ∂v.measure :=
          abs_integral_le_integral_abs.trans (integral_mono hhL_int.abs (hL_int.const_mul Mh)
            fun z ↦ by
              rw [abs_mul, abs_of_nonneg (wienerLocalTime_nonneg_of_good hg _ _)]
              exact mul_le_mul_of_nonneg_right (hMh z) (wienerLocalTime_nonneg_of_good hg _ _))
        rw [integral_const_mul] at hi
        have hA : (1 / 2 : ℝ) * ∫ z : ℝ, wienerLocalTime ω (z - y) (σN N ω) ∂v.measure =
            volkonskiiClock v y (σN N ω) ω := by simp [volkonskiiClock_def, hω]
        nlinarith
      linarith [abs_sub (f (y + ω (σN N ω)) - f y)
          ((1 / 2 : ℝ) * ∫ z : ℝ, h z * wienerLocalTime ω (z - y) (σN N ω) ∂v.measure),
        abs_sub (f (y + ω (σN N ω))) (f y), hMf (y + ω (σN N ω)), hMf y]
  have hae_lim : ∀ᵐ ω ∂P₀, Tendsto (fun N ↦ ZN N ω) atTop (𝓝 (M (volkonskiiPath v y ω))) := by
    filter_upwards [ae_notMem_wienerBadSet, ae_tendsto_volkonskiiClock_atTop hv y] with ω hω htop
    have hg := goodWienerPath_of_notMem hω
    have hstrict := strictMono_volkonskiiClock hv y ω
    let τ_t : ℝ≥0 := (volkonskiiStoppingTime v y t ω).untopD 0
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (τ_t : ℝ) (pathMaxAbs τ_t ω))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hτ_le_N : τ_t ≤ (N : ℝ≥0) + 1 := by
      rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
      have h1 := (le_max_left (τ_t : ℝ) (pathMaxAbs τ_t ω)).trans_lt
        (hN₀.trans_le (Nat.cast_le.mpr hN))
      linarith
    have hτ_lt_hit : (τ_t : ℝ≥0∞) < firstHittingTime (FN N) ω := by
      by_contra hge
      push Not at hge
      have hfin : firstHittingTime (FN N) ω ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top hge
      have hmem : (N : ℝ) + 1 ≤ |ω (firstHittingTime (FN N) ω).toNNReal| :=
        eval_firstHittingTime_mem (hFN_cl N) hfin
      have hs_le : (firstHittingTime (FN N) ω).toNNReal ≤ τ_t := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]; exact hge
      have hmax := abs_eval_le_pathMaxAbs hs_le ω
      have h2 := (le_max_right (τ_t : ℝ) (pathMaxAbs τ_t ω)).trans_lt
        (hN₀.trans_le (Nat.cast_le.mpr hN))
      linarith
    have hσ_eq : σN N ω = τ_t := by
      apply WithTop.coe_injective
      rw [hσN_coe, volkonskiiStoppingTime_eq_orderIso_symm hstrict htop t]
      have hτ_eq : τ_t = (volkonskiiOrderIso hstrict htop).symm t := by
        dsimp only [τ_t]; rw [volkonskiiStoppingTime_eq_orderIso_symm hstrict htop t]; rfl
      have hle_hit : (τ_t : WithTop ℝ≥0) ≤ (firstHittingTime (FN N) ω : WithTop ℝ≥0) :=
        hτ_lt_hit.le
      have hle_N : (τ_t : WithTop ℝ≥0) ≤ ((N : ℝ≥0) : WithTop ℝ≥0) + 1 := by
        rw [← WithTop.coe_one, ← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr hτ_le_N
      rw [← hτ_eq, min_eq_left hle_hit, min_eq_right hle_N]
    dsimp [ZN, M]
    simp only [hω, ↓reduceIte, hσ_eq]
    have h0 : volkonskiiPath v y ω 0 = y := by
      rw [volkonskiiPath_apply_of_tendsto hstrict htop 0]
      simp [volkonskiiStoppingTime_zero, hg.1]
    have ht_ev : volkonskiiPath v y ω t = y + ω τ_t :=
      volkonskiiPath_apply_of_tendsto hstrict htop t
    rw [h0, ht_ev, timeChange_drift_eq hv y hh_cont hω htop t]
  have hlim_int := tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * Mf + Mh * (t : ℝ))
    (fun N ↦ (hZN_meas N).aestronglyMeasurable) (integrable_const _)
    (fun N ↦ .of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hZN_bdd N ω))
    hae_lim
  exact tendsto_nhds_unique hlim_int (by simpa only [hZN_zero] using tendsto_const_nhds)

/-- **Existence of natural-scale Feller diffusions**: for every strictly increasing speed Stieltjes
function `v : StieltjesFunction ℝ`, there exists a continuous-path Feller diffusion law family
`P : ℝ → Measure C(ℝ≥0, ℝ)` satisfying `IsFellerDiffusion StieltjesFunction.id v P`. -/
theorem exists_isFellerDiffusion_naturalScale {v : StieltjesFunction ℝ} (hv : StrictMono v) :
    ∃ P : ℝ → Measure C(ℝ≥0, ℝ), IsFellerDiffusion StieltjesFunction.id v P :=
  ⟨volkonskiiLaw v, isFellerDiffusion_volkonskiiLaw hv⟩

end MartingaleProblem

end PaperLib.ProbabilityTheory
