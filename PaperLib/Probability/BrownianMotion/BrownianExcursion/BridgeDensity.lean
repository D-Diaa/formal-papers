module

public import PaperLib.Probability.BrownianExcursion.Defs

/-!
# Finite-Dimensional Lebesgue Densities of Wiener Motion and Brownian Bridge

This module establishes the exact finite-dimensional Lebesgue densities of `stdWienerMeasure` and
`stdBrownianBridgeMeasure` at strictly ordered interior times `0 < t_0 < t_1 < ... < t_m < 1`, and
defines the heat-kernel building blocks (`heatKernel`, `killedHeatKernel`,
`excursionEntryDensity`, `bridgeDensity`, `excursionDensity`) used to derive the Brownian
excursion finite-dimensional density in
`PaperLib.Probability.BrownianMotion.BrownianExcursion.ExcursionDensity`.

## Main declarations

* `ProbabilityTheory.heatKernel`, `ProbabilityTheory.killedHeatKernel`,
  `ProbabilityTheory.excursionEntryDensity`, `ProbabilityTheory.bridgeDensity`,
  `ProbabilityTheory.excursionDensity`.
* `ProbabilityTheory.map_eval_stdBrownianBridgeMeasure_eq_withDensity`.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der
  mathematischen Wissenschaften 293, Springer, Berlin, 1999, Chapter I & Chapter XII.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts
  in Mathematics 113, Springer, New York, 1991, Chapter 2 & Chapter 4.

## Tags

Brownian motion, Brownian bridge, finite-dimensional density, heat kernel
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace PaperLib.BrownianExcursion

/-! ### 1. Heat Kernel, Killed Heat Kernel, and Excursion Density Building Blocks -/

/-- One-dimensional centered Gaussian heat kernel `φ_s(x) = (2π s)^{-1/2} exp(-x^2 / (2 s))`. -/
def heatKernel (s x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(x ^ 2) / (2 * s))

/-- Killed Brownian transition density on `(0, ∞)`: `p^+_s(x, y) = φ_s(y - x) - φ_s(y + x)`. -/
def killedHeatKernel (s x y : ℝ) : ℝ :=
  heatKernel s (y - x) - heatKernel s (y + x)

/-- Brownian excursion entrance/exit density `g_s(x) = x / √(2π s^3) * exp(-x^2 / (2 s))`. -/
def excursionEntryDensity (s x : ℝ) : ℝ :=
  x / Real.sqrt (2 * Real.pi * s ^ 3) * Real.exp (-(x ^ 2) / (2 * s))

/-- Finite-dimensional Lebesgue density of `stdBrownianBridgeMeasure` at ordered times
`0 < t_0 < ... < t_m < 1`. -/
def bridgeDensity {m : ℕ} (t : Fin (m + 1) → unitInterval) (u : Fin (m + 1) → ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) * heatKernel (t 0 : ℝ) (u 0) *
    (∏ i : Fin m, heatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ)) (u i.succ - u i.castSucc)) *
    heatKernel (1 - (t (Fin.last m) : ℝ)) (u (Fin.last m))

/-- Finite-dimensional Lebesgue density of `stdBrownianExcursionMeasure` at ordered interior times
`0 < t_0 < ... < t_m < 1`, supported on `(0, ∞)^{m+1}`. -/
def excursionDensity {m : ℕ} (t : Fin (m + 1) → unitInterval) (x : Fin (m + 1) → ℝ) : ℝ :=
  if ∀ i : Fin (m + 1), 0 < x i then
    2 * Real.sqrt (2 * Real.pi) * excursionEntryDensity (t 0 : ℝ) (x 0) *
      (∏ i : Fin m, killedHeatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
        (x i.castSucc) (x i.succ)) *
      excursionEntryDensity (1 - (t (Fin.last m) : ℝ)) (x (Fin.last m))
  else 0

theorem heatKernel_def (s x : ℝ) :
    heatKernel s x = (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(x ^ 2) / (2 * s)) := by rfl

theorem killedHeatKernel_def (s x y : ℝ) :
    killedHeatKernel s x y = heatKernel s (y - x) - heatKernel s (y + x) := by rfl

theorem excursionEntryDensity_def (s x : ℝ) :
    excursionEntryDensity s x =
      x / Real.sqrt (2 * Real.pi * s ^ 3) * Real.exp (-(x ^ 2) / (2 * s)) := by rfl

theorem bridgeDensity_def {m : ℕ} (t : Fin (m + 1) → unitInterval) (u : Fin (m + 1) → ℝ) :
    bridgeDensity t u =
      Real.sqrt (2 * Real.pi) * heatKernel (t 0 : ℝ) (u 0) *
        (∏ i : Fin m, heatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ)) (u i.succ - u i.castSucc)) *
        heatKernel (1 - (t (Fin.last m) : ℝ)) (u (Fin.last m)) := by rfl

theorem excursionDensity_of_pos {m : ℕ} (t : Fin (m + 1) → unitInterval) {x : Fin (m + 1) → ℝ}
    (hx : ∀ i : Fin (m + 1), 0 < x i) :
    excursionDensity t x =
      2 * Real.sqrt (2 * Real.pi) * excursionEntryDensity (t 0 : ℝ) (x 0) *
        (∏ i : Fin m, killedHeatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
          (x i.castSucc) (x i.succ)) *
        excursionEntryDensity (1 - (t (Fin.last m) : ℝ)) (x (Fin.last m)) := by
  unfold excursionDensity
  split_ifs
  rfl

theorem excursionDensity_of_not_pos {m : ℕ} (t : Fin (m + 1) → unitInterval) {x : Fin (m + 1) → ℝ}
    (hx : ¬∀ i : Fin (m + 1), 0 < x i) :
    excursionDensity t x = 0 := by
  unfold excursionDensity
  split_ifs
  rfl

theorem heatKernel_nonneg (s x : ℝ) : 0 ≤ heatKernel s x := by
  unfold heatKernel; positivity

theorem heatKernel_pos {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 < heatKernel s x := by
  unfold heatKernel; positivity

theorem heatKernel_eq_gaussianPDFReal {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    heatKernel s x = gaussianPDFReal 0 ⟨s, hs⟩ x := by
  simp only [heatKernel, gaussianPDFReal, sub_zero]
  rfl

theorem killedHeatKernel_nonneg {s x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ killedHeatKernel s x y := by
  unfold killedHeatKernel heatKernel
  have h1 : (y - x) ^ 2 ≤ (y + x) ^ 2 := by nlinarith
  have h2 : -((y + x) ^ 2) / (2 * s) ≤ -((y - x) ^ 2) / (2 * s) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hexp : Real.exp (-((y + x) ^ 2) / (2 * s)) ≤ Real.exp (-((y - x) ^ 2) / (2 * s)) :=
    Real.exp_le_exp.mpr h2
  have hcoef : 0 ≤ (Real.sqrt (2 * Real.pi * s))⁻¹ := by positivity
  nlinarith

theorem excursionEntryDensity_nonneg {s x : ℝ} (hx : 0 ≤ x) :
    0 ≤ excursionEntryDensity s x := by
  unfold excursionEntryDensity; positivity

theorem bridgeDensity_nonneg {m : ℕ} (t : Fin (m + 1) → unitInterval) (u : Fin (m + 1) → ℝ) :
    0 ≤ bridgeDensity t u := by
  unfold bridgeDensity
  have hprod : 0 ≤ ∏ i : Fin m,
      heatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ)) (u i.succ - u i.castSucc) :=
    Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _
  have h0 := heatKernel_nonneg (t 0 : ℝ) (u 0)
  have h1 := heatKernel_nonneg (1 - (t (Fin.last m) : ℝ)) (u (Fin.last m))
  have hsq : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
  positivity

theorem excursionDensity_nonneg {m : ℕ} {t : Fin (m + 1) → unitInterval} (ht : StrictMono t)
    (x : Fin (m + 1) → ℝ) : 0 ≤ excursionDensity t x := by
  unfold excursionDensity
  split_ifs with hx
  · have hprod : 0 ≤ ∏ i : Fin m,
        killedHeatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ)) (x i.castSucc) (x i.succ) := by
      refine Finset.prod_nonneg fun i _ ↦ ?_
      have hdt : 0 < (t i.succ : ℝ) - (t i.castSucc : ℝ) :=
        sub_pos.mpr (Subtype.coe_lt_coe.mpr (ht (Fin.castSucc_lt_succ (i := i))))
      exact killedHeatKernel_nonneg hdt (hx i.castSucc).le (hx i.succ).le
    have h0 := excursionEntryDensity_nonneg (s := (t 0 : ℝ)) (hx 0).le
    have h1 := excursionEntryDensity_nonneg (s := 1 - (t (Fin.last m) : ℝ)) (hx (Fin.last m)).le
    positivity
  · exact le_rfl

@[fun_prop]
theorem continuous_heatKernel (s : ℝ) : Continuous (heatKernel s) := by
  unfold heatKernel; fun_prop

@[fun_prop]
theorem continuous_killedHeatKernel (s : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ killedHeatKernel s p.fst p.snd) := by
  unfold killedHeatKernel; fun_prop

@[fun_prop]
theorem continuous_excursionEntryDensity (s : ℝ) : Continuous (excursionEntryDensity s) := by
  unfold excursionEntryDensity; fun_prop

@[fun_prop]
theorem continuous_bridgeDensity {m : ℕ} (t : Fin (m + 1) → unitInterval) :
    Continuous (bridgeDensity t) := by
  unfold bridgeDensity
  fun_prop

/-- `excursionDensity t` is continuous on the positive orthant `{x | ∀ i, 0 < x i}`. -/
theorem continuousOn_excursionDensity {m : ℕ} (t : Fin (m + 1) → unitInterval) :
    ContinuousOn (excursionDensity t) {x : Fin (m + 1) → ℝ | ∀ i, 0 < x i} := by
  let g : (Fin (m + 1) → ℝ) → ℝ := fun x ↦
    2 * Real.sqrt (2 * Real.pi) * excursionEntryDensity (t 0 : ℝ) (x 0) *
      (∏ i : Fin m, killedHeatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
        (x i.castSucc) (x i.succ)) *
      excursionEntryDensity (1 - (t (Fin.last m) : ℝ)) (x (Fin.last m))
  have hg : Continuous g := by
    unfold g; fun_prop
  refine hg.continuousOn.congr fun x hx ↦ ?_
  unfold excursionDensity
  split_ifs with h
  · rfl
  · exact absurd hx h

theorem measurable_excursionDensity {m : ℕ} (t : Fin (m + 1) → unitInterval) :
    Measurable (excursionDensity t) := by
  unfold excursionDensity
  have hopen : IsOpen {x : Fin (m + 1) → ℝ | ∀ i, 0 < x i} := by
    have heq : {x : Fin (m + 1) → ℝ | ∀ i, 0 < x i} =
        ⋂ i : Fin (m + 1), {x : Fin (m + 1) → ℝ | 0 < x i} := by ext x; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  have hg : Continuous (fun x : Fin (m + 1) → ℝ ↦
      2 * Real.sqrt (2 * Real.pi) * excursionEntryDensity (t 0 : ℝ) (x 0) *
        (∏ i : Fin m, killedHeatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
          (x i.castSucc) (x i.succ)) *
        excursionEntryDensity (1 - (t (Fin.last m) : ℝ)) (x (Fin.last m))) := by
    fun_prop
  exact Measurable.ite hopen.measurableSet hg.measurable measurable_const

/-! ### 2. Wiener and Brownian Bridge Finite-Dimensional Lebesgue Densities -/

private def wienerDensity {k : ℕ} (t : Fin (k + 1) → unitInterval) (w : Fin (k + 1) → ℝ) : ℝ :=
  heatKernel (t 0 : ℝ) (w 0) *
    ∏ i : Fin k, heatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ)) (w i.succ - w i.castSucc)

private lemma wienerDensity_nonneg {k : ℕ} (t : Fin (k + 1) → unitInterval)
    (w : Fin (k + 1) → ℝ) : 0 ≤ wienerDensity t w :=
  mul_nonneg (heatKernel_nonneg _ _) (Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _)

private lemma continuous_wienerDensity {k : ℕ} (t : Fin (k + 1) → unitInterval) :
    Continuous (wienerDensity t) := by
  unfold wienerDensity
  fun_prop

/-- Exact finite-dimensional Lebesgue density of `stdWienerMeasure` at strictly increasing
positive times `0 < t_0 < ... < t_k ≤ 1`. -/
private theorem map_eval_stdWienerMeasure_eq_withDensity :
    ∀ {k : ℕ} (t : Fin (k + 1) → unitInterval),
      StrictMono t → 0 < (t 0 : ℝ) →
      (stdWienerMeasure : Measure C(unitInterval, ℝ)).map
          (fun γ (i : Fin (k + 1)) ↦ γ (t i)) =
        volume.withDensity (fun w : Fin (k + 1) → ℝ ↦ ENNReal.ofReal (wienerDensity t w))
  | 0, t, _, ht0 => by
    let v0 : ℝ≥0 := ⟨(t 0 : ℝ), (t 0).2.1⟩
    have hmap0 : (stdWienerMeasure : Measure C(unitInterval, ℝ)).map
        (fun γ : C(unitInterval, ℝ) ↦ γ (t 0)) = gaussianReal 0 v0 := by
      have h := map_eval_wienerMeasure 1 (t 0)
      change (stdWienerMeasure : Measure C(unitInterval, ℝ)).map
          (fun γ : C(unitInterval, ℝ) ↦ γ (t 0)) = gaussianReal 0 ((1 : ℝ≥0) * v0) at h
      rwa [one_mul] at h
    have hv : v0 ≠ 0 := by
      intro h; exact ht0.ne' (congrArg NNReal.toReal h)
    let e := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
    have hmp : MeasurePreserving e volume volume :=
      measurePreserving_piUnique (fun _ : Fin 1 ↦ (volume : Measure ℝ))
    have hcomp : (fun γ (i : Fin 1) ↦ γ (t i)) =
        e.symm ∘ (fun γ : C(unitInterval, ℝ) ↦ γ (t 0)) := by
      ext γ i
      fin_cases i
      rfl
    have heval_meas : Measurable (fun γ : C(unitInterval, ℝ) ↦ γ (t 0)) :=
      ContinuousMap.measurable_eval (t 0)
    rw [hcomp, ← Measure.map_map e.symm.measurable heval_meas, hmap0,
      gaussianReal_of_var_ne_zero 0 hv]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply e.symm.measurable hs,
      withDensity_apply _ (e.symm.measurable hs), withDensity_apply _ hs]
    rw [← lintegral_indicator (e.symm.measurable hs), ← lintegral_indicator hs]
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
    refine lintegral_congr fun w ↦ ?_
    have hew : e w = w 0 := rfl
    have hsym : e.symm (e w) = w := e.symm_apply_apply w
    by_cases hw : w ∈ s
    · have hw' : e w ∈ e.symm ⁻¹' s := by simp [Set.mem_preimage, hsym, hw]
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw', gaussianPDF_def, hew]
      simp only [wienerDensity, Fin.prod_univ_zero, mul_one,
        heatKernel_eq_gaussianPDFReal (t 0).2.1, v0]
    · have hw' : e w ∉ e.symm ⁻¹' s := by simp [Set.mem_preimage, hsym, hw]
      simp [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
  | k + 1, t, ht, ht0 => by
    let tPrev : Fin (k + 1) → unitInterval := fun i ↦ t i.castSucc
    have htPrev : StrictMono tPrev := fun i j hij ↦ ht (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have htPrev0 : 0 < (tPrev 0 : ℝ) := ht0
    have ih := map_eval_stdWienerMeasure_eq_withDensity tPrev htPrev htPrev0
    let sLast : unitInterval := t (Fin.last (k + 1))
    let sPrev : unitInterval := t (Fin.last k).castSucc
    have hsp_lt : sPrev < sLast := ht (Fin.castSucc_lt_last (Fin.last k))
    have hdt_pos : 0 < (sLast : ℝ) - (sPrev : ℝ) :=
      sub_pos.mpr (Subtype.coe_lt_coe.mpr hsp_lt)
    let v : ℝ≥0 := ⟨(sLast : ℝ) - (sPrev : ℝ), hdt_pos.le⟩
    have hv : v ≠ 0 := by intro h; exact hdt_pos.ne' (congrArg NNReal.toReal h)
    let J : Finset unitInterval := Finset.univ.image tPrev
    have hJs : ∀ u ∈ J, u ≤ sPrev := fun u hu ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      exact ht.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
    have hindJ : IndepFun (fun γ : C(unitInterval, ℝ) ↦ γ sLast - γ sPrev)
        (ContinuousMap.evalFinset J) stdWienerMeasure :=
      indepFun_sub_eval_evalFinset_wienerMeasure 1 hsp_lt.le J hJs
    let projJ : (J → ℝ) → (Fin (k + 1) → ℝ) := fun f i ↦
      f ⟨tPrev i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    have hprojJ_meas : Measurable projJ :=
      Measurable.of_eval fun i ↦ measurable_pi_apply _
    have hprev_eq : (fun γ : C(unitInterval, ℝ) ↦ fun i : Fin (k + 1) ↦ γ (tPrev i)) =
        projJ ∘ ContinuousMap.evalFinset J := by
      ext γ i
      simp [Function.comp_apply, projJ, ContinuousMap.evalFinset_apply]
    have hind : IndepFun (fun γ : C(unitInterval, ℝ) ↦ γ sLast - γ sPrev)
        (fun γ : C(unitInterval, ℝ) ↦ fun i : Fin (k + 1) ↦ γ (tPrev i)) stdWienerMeasure := by
      rw [hprev_eq]
      exact hindJ.comp measurable_id hprojJ_meas
    have hinc_law : (stdWienerMeasure : Measure C(unitInterval, ℝ)).map
        (fun γ : C(unitInterval, ℝ) ↦ γ sLast - γ sPrev) = gaussianReal 0 v := by
      have h := (hasLaw_sub_eval_wienerMeasure 1 hsp_lt.le).map_eq
      change (stdWienerMeasure : Measure C(unitInterval, ℝ)).map
          (fun γ : C(unitInterval, ℝ) ↦ γ sLast - γ sPrev) = gaussianReal 0 ((1 : ℝ≥0) * v) at h
      rwa [one_mul] at h
    have hmeas_inc : Measurable (fun γ : C(unitInterval, ℝ) ↦ γ sLast - γ sPrev) :=
      (ContinuousMap.measurable_eval sLast).sub (ContinuousMap.measurable_eval sPrev)
    have hmeas_prev : Measurable (fun γ : C(unitInterval, ℝ) ↦ fun i : Fin (k + 1) ↦ γ (tPrev i)) :=
      Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (tPrev i)
    have hprod_map : (stdWienerMeasure : Measure C(unitInterval, ℝ)).map
        (fun γ ↦ (γ sLast - γ sPrev, fun i : Fin (k + 1) ↦ γ (tPrev i))) =
        (gaussianReal 0 v).prod
          (volume.withDensity fun w : Fin (k + 1) → ℝ ↦
            ENNReal.ofReal (wienerDensity tPrev w)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hmeas_inc.aemeasurable
        hmeas_prev.aemeasurable).mp hind, hinc_law, ih]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))
    let shear : ℝ × (Fin (k + 1) → ℝ) → Fin (k + 2) → ℝ :=
      fun p ↦ e.symm (p.snd (Fin.last k) + p.fst, p.snd)
    have hshear_meas : Measurable shear := by
      refine e.symm.measurable.comp ?_
      exact (((measurable_pi_apply (Fin.last k)).comp
        (measurable_snd (α := ℝ) (β := Fin (k + 1) → ℝ))).add measurable_fst).prodMk
        measurable_snd
    have hcomp : (fun (γ : C(unitInterval, ℝ)) (i : Fin (k + 2)) ↦ γ (t i)) =
        shear ∘ (fun (γ : C(unitInterval, ℝ)) ↦
          (γ sLast - γ sPrev, fun i : Fin (k + 1) ↦ γ (tPrev i))) := by
      ext γ i
      simp only [Function.comp_apply, shear, e]
      refine Fin.lastCases ?_ ?_ i
      · simp [MeasurableEquiv.piFinSuccAbove, tPrev, sPrev, sLast]
      · intro j
        simp [MeasurableEquiv.piFinSuccAbove, tPrev]
    rw [hcomp, ← Measure.map_map hshear_meas (hmeas_inc.prodMk hmeas_prev), hprod_map]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hshear_meas hs, withDensity_apply _ hs]
    rw [← lintegral_indicator hs, ← lintegral_indicator_one (hshear_meas hs)]
    rw [lintegral_prod_symm _ (measurable_one.indicator (hshear_meas hs)).aemeasurable]
    have hm_wd : Measurable fun w : Fin (k + 1) → ℝ ↦ ENNReal.ofReal (wienerDensity tPrev w) :=
      ENNReal.measurable_ofReal.comp (continuous_wienerDensity tPrev).measurable
    rw [lintegral_withDensity_eq_lintegral_mul _ hm_wd
      (measurable_one.indicator (hshear_meas hs)).lintegral_prod_left']
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))
    rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ (by
      exact (ENNReal.measurable_ofReal.comp (continuous_wienerDensity t).measurable).indicator hs
        |>.comp e.symm.measurable |>.aemeasurable)]
    refine lintegral_congr fun wPrev ↦ ?_
    dsimp only [Pi.mul_apply]
    have hm_ind : Measurable fun x : ℝ ↦
        (shear ⁻¹' s).indicator (1 : (ℝ × (Fin (k + 1) → ℝ)) → ℝ≥0∞) (x, wPrev) :=
      (measurable_one.indicator (hshear_meas hs)).comp (measurable_id.prodMk measurable_const)
    rw [gaussianReal_of_var_ne_zero 0 hv,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 v) hm_ind]
    rw [← lintegral_sub_right_eq_self _ (wPrev (Fin.last k))]
    have hm_shift : Measurable fun y : ℝ ↦
        (gaussianPDF 0 v * fun x ↦
          (shear ⁻¹' s).indicator (1 : (ℝ × (Fin (k + 1) → ℝ)) → ℝ≥0∞) (x, wPrev))
          (y - wPrev (Fin.last k)) :=
      ((measurable_gaussianPDF 0 v).mul hm_ind).comp (measurable_id.sub measurable_const)
    rw [← lintegral_const_mul _ hm_shift]
    refine lintegral_congr fun y ↦ ?_
    have hval : e.symm (y, wPrev) = shear (y - wPrev (Fin.last k), wPrev) := by
      simp [shear]
    have hdens : wienerDensity t (e.symm (y, wPrev)) =
        wienerDensity tPrev wPrev *
          heatKernel ((sLast : ℝ) - (sPrev : ℝ)) (y - wPrev (Fin.last k)) := by
      unfold wienerDensity
      rw [Fin.prod_univ_castSucc]
      have h0 : e.symm (y, wPrev) 0 = wPrev 0 := by
        have hidx : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
        rw [hidx]; simp [e, MeasurableEquiv.piFinSuccAbove]
      have hmid : ∀ i : Fin k,
          e.symm (y, wPrev) i.castSucc.succ = wPrev i.succ ∧
          e.symm (y, wPrev) i.castSucc.castSucc = wPrev i.castSucc := fun i ↦ by
        constructor
        · have hidx : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
          have he : e.symm (y, wPrev) = Fin.snoc wPrev y := by
            ext j; simp [e, MeasurableEquiv.piFinSuccAbove]
          rw [he, hidx, Fin.snoc_castSucc]
        · simp [e, MeasurableEquiv.piFinSuccAbove]
      have hlast1 : e.symm (y, wPrev) (Fin.last k).succ = y := by
        have hidx : (Fin.last k).succ = Fin.last (k + 1) := rfl
        rw [hidx]; simp [e, MeasurableEquiv.piFinSuccAbove]
      have hlast0 : e.symm (y, wPrev) (Fin.last k).castSucc = wPrev (Fin.last k) := by
        simp [e, MeasurableEquiv.piFinSuccAbove]
      rw [h0, hlast1, hlast0]
      have hprod_eq :
          (∏ i : Fin k, heatKernel ((t i.castSucc.succ : ℝ) - (t i.castSucc.castSucc : ℝ))
              (e.symm (y, wPrev) i.castSucc.succ - e.symm (y, wPrev) i.castSucc.castSucc)) =
            ∏ i : Fin k, heatKernel ((tPrev i.succ : ℝ) - (tPrev i.castSucc : ℝ))
              (wPrev i.succ - wPrev i.castSucc) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [(hmid i).left, (hmid i).right]
        have hidx : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
        rw [hidx]
      rw [hprod_eq]
      change heatKernel (tPrev 0 : ℝ) (wPrev 0) *
        ((∏ i : Fin k, heatKernel ((tPrev i.succ : ℝ) - (tPrev i.castSucc : ℝ))
          (wPrev i.succ - wPrev i.castSucc)) *
          heatKernel ((sLast : ℝ) - (sPrev : ℝ)) (y - wPrev (Fin.last k))) = _
      ring
    dsimp only [Pi.mul_apply]
    by_cases hmem : e.symm (y, wPrev) ∈ s
    · have hmem' : (y - wPrev (Fin.last k), wPrev) ∈ shear ⁻¹' s := by
        rw [Set.mem_preimage, ← hval]; exact hmem
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', Pi.one_apply, mul_one, hdens,
        ENNReal.ofReal_mul (wienerDensity_nonneg tPrev wPrev), gaussianPDF_def,
        heatKernel_eq_gaussianPDFReal hdt_pos.le]
    · have hmem' : (y - wPrev (Fin.last k), wPrev) ∉ shear ⁻¹' s := by
        rw [Set.mem_preimage, ← hval]; exact hmem
      simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']

/-- **Exact finite-dimensional Lebesgue density of `stdBrownianBridgeMeasure`**:
for strictly ordered interior times `0 < t_0 < ... < t_m < 1`, the pushforward of
`stdBrownianBridgeMeasure` along `γ ↦ (γ (t 0), ..., γ (t m))` has Lebesgue density
`bridgeDensity t`. -/
theorem map_eval_stdBrownianBridgeMeasure_eq_withDensity {m : ℕ}
    {t : Fin (m + 1) → unitInterval} (ht : StrictMono t)
    (ht0 : 0 < (t 0 : ℝ)) (ht1 : (t (Fin.last m) : ℝ) < 1) :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map
        (fun γ (i : Fin (m + 1)) ↦ γ (t i)) =
      volume.withDensity (fun u : Fin (m + 1) → ℝ ↦ ENNReal.ofReal (bridgeDensity t u)) := by
  let tAug : Fin (m + 2) → unitInterval := Fin.snoc t 1
  have htAug : StrictMono tAug := by
    intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · intro hij
      exact absurd hij (not_lt.mpr (Fin.le_last j))
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · intro _
        simp only [tAug, Fin.snoc_castSucc, Fin.snoc_last]
        exact Subtype.coe_lt_coe.mp ((ht.monotone (Fin.le_last i')).trans_lt ht1)
      · intro hij
        simp only [tAug, Fin.snoc_castSucc]
        exact ht (Fin.castSucc_lt_castSucc_iff.mp hij)
  have htAug0 : 0 < (tAug 0 : ℝ) := by
    simpa [tAug, Fin.snoc_castSucc] using ht0
  have hw := map_eval_stdWienerMeasure_eq_withDensity tAug htAug htAug0
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))
  let proj : (Fin (m + 2) → ℝ) → (Fin (m + 1) → ℝ) :=
    fun w i ↦ w i.castSucc - (t i : ℝ) * w (Fin.last (m + 1))
  have hproj_meas : Measurable proj :=
    Measurable.of_eval fun i ↦
      (measurable_pi_apply i.castSucc).sub (measurable_const.mul (measurable_pi_apply _))
  have heval_meas : Measurable (fun γ : C(unitInterval, ℝ) ↦ fun i : Fin (m + 1) ↦ γ (t i)) :=
    Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (t i)
  have haug_meas : Measurable (fun γ : C(unitInterval, ℝ) ↦ fun i : Fin (m + 2) ↦ γ (tAug i)) :=
    Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (tAug i)
  have hcomp : ((fun γ (i : Fin (m + 1)) ↦ γ (t i)) ∘ bridgeProjCLM) =
      proj ∘ (fun γ (i : Fin (m + 2)) ↦ γ (tAug i)) := by
    ext γ i
    simp [Function.comp_apply, bridgeProjCLM_apply, proj, tAug, Fin.snoc_castSucc, Fin.snoc_last]
  rw [coe_stdBrownianBridgeMeasure,
    Measure.map_map heval_meas bridgeProjCLM.continuous.measurable,
    hcomp, ← Measure.map_map hproj_meas haug_meas, hw]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hproj_meas hs, withDensity_apply _ (hproj_meas hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (hproj_meas hs), ← lintegral_indicator hs]
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))
  rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
  rw [Measure.volume_eq_prod, lintegral_prod _ (by
    exact ((ENNReal.measurable_ofReal.comp (continuous_wienerDensity tAug).measurable).indicator
      (hproj_meas hs)).comp e.symm.measurable |>.aemeasurable)]
  have htrans : ∀ z : ℝ,
      ∫⁻ w : Fin (m + 1) → ℝ,
        (proj ⁻¹' s).indicator (fun w' ↦ ENNReal.ofReal (wienerDensity tAug w'))
          (e.symm (z, w)) =
      ∫⁻ u : Fin (m + 1) → ℝ,
        s.indicator (fun u' ↦ ENNReal.ofReal (bridgeDensity t u' *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2)))) u := fun z ↦ by
    let shift : Fin (m + 1) → ℝ := fun i ↦ (t i : ℝ) * z
    rw [← lintegral_add_right_eq_self _ shift]
    refine lintegral_congr fun u ↦ ?_
    have hproj_eq : proj (e.symm (z, u + shift)) = u := by
      ext i
      have h1 : e.symm (z, u + shift) i.castSucc = u i + (t i : ℝ) * z := by
        simp [e, MeasurableEquiv.piFinSuccAbove, Pi.add_apply, shift]
      have h2 : e.symm (z, u + shift) (Fin.last (m + 1)) = z := by
        simp [e, MeasurableEquiv.piFinSuccAbove]
      simp only [proj, h1, h2]
      ring
    have hdens_eq : wienerDensity tAug (e.symm (z, u + shift)) =
        bridgeDensity t u * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2)) := by
      have hcoord : ∀ i : Fin (m + 1), e.symm (z, u + shift) i.castSucc = u i + (t i : ℝ) * z :=
        fun i ↦ by simp [e, MeasurableEquiv.piFinSuccAbove, Pi.add_apply, shift]
      have hcoord_last : e.symm (z, u + shift) (Fin.last (m + 1)) = z := by
        simp [e, MeasurableEquiv.piFinSuccAbove]
      have hdt_pos : ∀ i : Fin m, 0 < (t i.succ : ℝ) - (t i.castSucc : ℝ) := fun i ↦
        sub_pos.mpr (Subtype.coe_lt_coe.mpr (ht (Fin.castSucc_lt_succ (i := i))))
      have h1m_pos : 0 < 1 - (t (Fin.last m) : ℝ) := sub_pos.mpr ht1
      have hhk : ∀ {a x : ℝ} (_ : 0 < a),
          heatKernel a (x + a * z) =
            heatKernel a x * Real.exp (-(x * z) - a * z ^ 2 / 2) := fun {a x} ha ↦ by
        unfold heatKernel
        rw [show (Real.sqrt (2 * Real.pi * a))⁻¹ * Real.exp (-(x ^ 2) / (2 * a)) *
            Real.exp (-(x * z) - a * z ^ 2 / 2) =
            (Real.sqrt (2 * Real.pi * a))⁻¹ *
            (Real.exp (-(x ^ 2) / (2 * a)) * Real.exp (-(x * z) - a * z ^ 2 / 2)) by ring,
          ← Real.exp_add]
        congr 2
        field_simp [ha.ne']
        ring
      have hhk_last :
          heatKernel (1 - (t (Fin.last m) : ℝ))
              (z - (u (Fin.last m) + (t (Fin.last m) : ℝ) * z)) =
            heatKernel (1 - (t (Fin.last m) : ℝ)) (u (Fin.last m)) *
              Real.exp (u (Fin.last m) * z - (1 - (t (Fin.last m) : ℝ)) * z ^ 2 / 2) := by
        unfold heatKernel
        rw [show (Real.sqrt (2 * Real.pi * (1 - (t (Fin.last m) : ℝ))))⁻¹ *
            Real.exp (-(u (Fin.last m) ^ 2) / (2 * (1 - (t (Fin.last m) : ℝ)))) *
            Real.exp (u (Fin.last m) * z - (1 - (t (Fin.last m) : ℝ)) * z ^ 2 / 2) =
            (Real.sqrt (2 * Real.pi * (1 - (t (Fin.last m) : ℝ))))⁻¹ *
            (Real.exp (-(u (Fin.last m) ^ 2) / (2 * (1 - (t (Fin.last m) : ℝ)))) *
              Real.exp (u (Fin.last m) * z - (1 - (t (Fin.last m) : ℝ)) * z ^ 2 / 2)) by ring,
          ← Real.exp_add]
        congr 2
        field_simp [h1m_pos.ne']
        ring
      unfold wienerDensity bridgeDensity
      rw [Fin.prod_univ_castSucc]
      have ht0_eq : (tAug 0 : ℝ) = (t 0 : ℝ) := by simp [tAug]
      have hw0_eq : e.symm (z, u + shift) 0 = u 0 + (t 0 : ℝ) * z := hcoord 0
      have hlast_t : (tAug (Fin.last m).succ : ℝ) - (tAug (Fin.last m).castSucc : ℝ) =
          1 - (t (Fin.last m) : ℝ) := by
        simp [tAug, Fin.snoc_castSucc, Fin.snoc_last]
      have hlast_w : e.symm (z, u + shift) (Fin.last m).succ -
          e.symm (z, u + shift) (Fin.last m).castSucc =
          z - (u (Fin.last m) + (t (Fin.last m) : ℝ) * z) := by
        rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, hcoord_last, hcoord (Fin.last m)]
      have hmid_prod :
          (∏ i : Fin m, heatKernel ((tAug i.castSucc.succ : ℝ) - (tAug i.castSucc.castSucc : ℝ))
              (e.symm (z, u + shift) i.castSucc.succ -
                e.symm (z, u + shift) i.castSucc.castSucc)) =
            (∏ i : Fin m, heatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
              (u i.succ - u i.castSucc)) *
            Real.exp (-(∑ i : Fin m, (u i.succ - u i.castSucc) * z) -
              (∑ i : Fin m, ((t i.succ : ℝ) - (t i.castSucc : ℝ))) * z ^ 2 / 2) := by
        have hterm : ∀ i : Fin m,
            heatKernel ((tAug i.castSucc.succ : ℝ) - (tAug i.castSucc.castSucc : ℝ))
                (e.symm (z, u + shift) i.castSucc.succ -
                  e.symm (z, u + shift) i.castSucc.castSucc) =
              heatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ)) (u i.succ - u i.castSucc) *
                Real.exp (-((u i.succ - u i.castSucc) * z) -
                  ((t i.succ : ℝ) - (t i.castSucc : ℝ)) * z ^ 2 / 2) := fun i ↦ by
          have ht1' : tAug i.castSucc.succ = t i.succ := by
            have hidx : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
            rw [hidx]; dsimp only [tAug]; rw [Fin.snoc_castSucc]
          have ht0' : tAug i.castSucc.castSucc = t i.castSucc := by simp [tAug]
          have hw1' : e.symm (z, u + shift) i.castSucc.succ = u i.succ + (t i.succ : ℝ) * z :=
            hcoord i.succ
          have hw0' : e.symm (z, u + shift) i.castSucc.castSucc =
              u i.castSucc + (t i.castSucc : ℝ) * z := hcoord i.castSucc
          rw [ht1', ht0', hw1', hw0']
          have hdiff : u i.succ + (t i.succ : ℝ) * z - (u i.castSucc + (t i.castSucc : ℝ) * z) =
              (u i.succ - u i.castSucc) + ((t i.succ : ℝ) - (t i.castSucc : ℝ)) * z := by ring
          rw [hdiff]
          exact hhk (hdt_pos i)
        simp_rw [hterm, Finset.prod_mul_distrib, ← Real.exp_sum]
        congr 2
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]
        congr 2
        rw [← Finset.sum_mul]
      have htel : ∀ {k : ℕ} (f : Fin (k + 1) → ℝ),
          ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0 := by
        intro k
        induction k with
        | zero => intro f; simp
        | succ k ih =>
          intro f
          rw [Fin.sum_univ_castSucc]
          have hsub := ih (fun i ↦ f i.castSucc)
          change (∑ i : Fin k, (f i.succ.castSucc - f i.castSucc.castSucc)) +
            (f (Fin.last (k + 1)) - f (Fin.last k).castSucc) = _
          rw [hsub]
          change f (Fin.last k).castSucc - f 0 +
            (f (Fin.last (k + 1)) - f (Fin.last k).castSucc) = _
          ring
      have htel_u : ∑ i : Fin m, (u i.succ - u i.castSucc) = u (Fin.last m) - u 0 := htel u
      have htel_t : ∑ i : Fin m, ((t i.succ : ℝ) - (t i.castSucc : ℝ)) =
          (t (Fin.last m) : ℝ) - (t 0 : ℝ) := htel (fun i : Fin (m + 1) ↦ (t i : ℝ))
      rw [ht0_eq, hw0_eq, hlast_t, hlast_w, hhk ht0, hhk_last, hmid_prod]
      have hsum_uz : ∑ i : Fin m, (u i.succ - u i.castSucc) * z = (u (Fin.last m) - u 0) * z := by
        rw [← Finset.sum_mul, htel_u]
      rw [hsum_uz, htel_t]
      have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := by positivity
      have hexp_comb :
          Real.exp (-(u 0 * z) - (t 0 : ℝ) * z ^ 2 / 2) *
            (Real.exp (-((u (Fin.last m) - u 0) * z) -
                ((t (Fin.last m) : ℝ) - (t 0 : ℝ)) * z ^ 2 / 2) *
              Real.exp (u (Fin.last m) * z - (1 - (t (Fin.last m) : ℝ)) * z ^ 2 / 2)) =
            Real.exp (-(z ^ 2) / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      calc heatKernel (t 0 : ℝ) (u 0) * Real.exp (-(u 0 * z) - (t 0 : ℝ) * z ^ 2 / 2) *
            (((∏ i : Fin m, heatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
                (u i.succ - u i.castSucc)) *
              Real.exp (-((u (Fin.last m) - u 0) * z) -
                ((t (Fin.last m) : ℝ) - (t 0 : ℝ)) * z ^ 2 / 2)) *
              (heatKernel (1 - (t (Fin.last m) : ℝ)) (u (Fin.last m)) *
                Real.exp (u (Fin.last m) * z - (1 - (t (Fin.last m) : ℝ)) * z ^ 2 / 2)))
          = (heatKernel (t 0 : ℝ) (u 0) *
              (∏ i : Fin m, heatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
                (u i.succ - u i.castSucc)) *
              heatKernel (1 - (t (Fin.last m) : ℝ)) (u (Fin.last m))) *
            (Real.exp (-(u 0 * z) - (t 0 : ℝ) * z ^ 2 / 2) *
              (Real.exp (-((u (Fin.last m) - u 0) * z) -
                ((t (Fin.last m) : ℝ) - (t 0 : ℝ)) * z ^ 2 / 2) *
              Real.exp (u (Fin.last m) * z - (1 - (t (Fin.last m) : ℝ)) * z ^ 2 / 2))) := by
            ring
        _ = (heatKernel (t 0 : ℝ) (u 0) *
              (∏ i : Fin m, heatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
                (u i.succ - u i.castSucc)) *
              heatKernel (1 - (t (Fin.last m) : ℝ)) (u (Fin.last m))) *
            Real.exp (-(z ^ 2) / 2) := by rw [hexp_comb]
        _ = Real.sqrt (2 * Real.pi) * heatKernel (t 0 : ℝ) (u 0) *
              (∏ i : Fin m, heatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
                (u i.succ - u i.castSucc)) *
              heatKernel (1 - (t (Fin.last m) : ℝ)) (u (Fin.last m)) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2)) := by
            field_simp [hpi_pos.ne']
    by_cases hu : u ∈ s
    · have hu' : e.symm (z, u + shift) ∈ proj ⁻¹' s := by
        rw [Set.mem_preimage, hproj_eq]; exact hu
      simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hu', hdens_eq]
    · have hu' : e.symm (z, u + shift) ∉ proj ⁻¹' s := by
        rw [Set.mem_preimage, hproj_eq]; exact hu
      simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
  simp_rw [htrans]
  have hgauss1 : ∫⁻ z : ℝ, ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2)) =
      1 := by
    have h := lintegral_gaussianPDFReal_eq_one 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    convert h using 2 with z
    simp [gaussianPDFReal]
  have hfactor : ∀ z : ℝ,
      ∫⁻ u : Fin (m + 1) → ℝ,
        s.indicator (fun u' ↦ ENNReal.ofReal (bridgeDensity t u' *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2)))) u =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2)) *
        ∫⁻ u : Fin (m + 1) → ℝ, s.indicator (fun u' ↦ ENNReal.ofReal (bridgeDensity t u')) u :=
    fun z ↦ by
      have hm_ind : Measurable fun u : Fin (m + 1) → ℝ ↦
          s.indicator (fun u' ↦ ENNReal.ofReal (bridgeDensity t u')) u :=
        (ENNReal.measurable_ofReal.comp (continuous_bridgeDensity t).measurable).indicator hs
      rw [← lintegral_const_mul _ hm_ind]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ s
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu,
          ENNReal.ofReal_mul (bridgeDensity_nonneg t u), mul_comm]
      · simp [Set.indicator_of_notMem hu]
  simp_rw [hfactor]
  rw [lintegral_mul_const _ (by fun_prop), hgauss1, one_mul]

end PaperLib.BrownianExcursion
