module

public import PaperLib.Geometry.SymplecticFloer.CylinderHamiltonian

import PaperLib.Geometry.SymplecticFloer.CylinderEstimates
import PaperLib.Geometry.SymplecticFloer.FourierGalerkin
import PaperLib.Geometry.SymplecticFloer.GalerkinAction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Limit periodic orbit extraction and exterior orbit exclusion on the symplectic cylinder. -/

public section

namespace TauCeti

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff InnerProductSpace Interval

section LimitAndExclusion

private lemma tendsto_integral_of_unif_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : ℕ → ℝ → E} {xStar : ℝ → E} {g : E → F}
    (hx_cont : ∀ j, Continuous (x j)) (hxStar_cont : Continuous xStar)
    (hg_cont : Continuous g)
    (hunif : ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t : ℝ, ‖x j t - xStar t‖ < ε) :
    Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1, g (x j t)) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, g (xStar t))) := by
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hxStar_cont.continuousOn
  have hcomp : IsCompact (Metric.closedBall (0 : E) (max R 0 + 1)) :=
    isCompact_closedBall 0 (max R 0 + 1)
  have huc := hcomp.uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (by positivity)
  obtain ⟨J, hJ⟩ := hunif (min δ 1) (lt_min hδ_pos zero_lt_one)
  refine ⟨J, fun j hj ↦ ?_⟩
  have h1_cont : Continuous (fun t ↦ g (x j t)) := hg_cont.comp (hx_cont j)
  have h2_cont : Continuous (fun t ↦ g (xStar t)) := hg_cont.comp hxStar_cont
  rw [dist_eq_norm, ← intervalIntegral.integral_sub
    (h1_cont.intervalIntegrable 0 1) (h2_cont.intervalIntegrable 0 1)]
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖g (x j t) - g (xStar t)‖ ≤ ε / 2 := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hxStar_mem : xStar t ∈ Metric.closedBall (0 : E) (max R 0 + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [hR t ht_icc, le_max_left R 0]
    have hdiff_lt : ‖x j t - xStar t‖ < min δ 1 := hJ j hj t
    have hx_mem : x j t ∈ Metric.closedBall (0 : E) (max R 0 + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖x j t‖ ≤ ‖x j t - xStar t‖ + ‖xStar t‖ := by
        have hadd : x j t = (x j t - xStar t) + xStar t := by abel
        calc ‖x j t‖ = ‖(x j t - xStar t) + xStar t‖ := by rw [← hadd]
          _ ≤ ‖x j t - xStar t‖ + ‖xStar t‖ := norm_add_le _ _
      have h1 : ‖x j t - xStar t‖ < 1 := hdiff_lt.trans_le (min_le_right _ _)
      linarith [hR t ht_icc, le_max_left R 0]
    have hdist_lt : dist (x j t) (xStar t) < δ := by
      rw [dist_eq_norm]
      exact hdiff_lt.trans_le (min_le_left _ _)
    have hg_lt := hδ (x j t) hx_mem (xStar t) hxStar_mem hdist_lt
    rw [dist_eq_norm] at hg_lt
    exact hg_lt.le
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simp only [sub_zero, abs_one, mul_one] at hle
  linarith

private lemma tendsto_fourier_grad_of_unif {n : ℕ}
    {x : ℕ → ℝ → EuclideanSpace ℂ (Fin n)} {xStar : ℝ → EuclideanSpace ℂ (Fin n)}
    {g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hx_cont : ∀ j, Continuous (x j)) (hxStar_cont : Continuous xStar)
    (hg_cont : Continuous g)
    (hunif : ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t : ℝ, ‖x j t - xStar t‖ < ε) (k : ℤ) :
    Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1, fourierExp (-k) t • g (x j t)) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, fourierExp (-k) t • g (xStar t))) := by
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hxStar_cont.continuousOn
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (max R 0 + 1)) :=
    isCompact_closedBall 0 (max R 0 + 1)
  have huc := hcomp.uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (by positivity)
  obtain ⟨J, hJ⟩ := hunif (min δ 1) (lt_min hδ_pos zero_lt_one)
  refine ⟨J, fun j hj ↦ ?_⟩
  have h1_cont : Continuous (fun t ↦ fourierExp (-k) t • g (x j t)) :=
    (continuous_fourierExp (-k)).smul (hg_cont.comp (hx_cont j))
  have h2_cont : Continuous (fun t ↦ fourierExp (-k) t • g (xStar t)) :=
    (continuous_fourierExp (-k)).smul (hg_cont.comp hxStar_cont)
  rw [dist_eq_norm, ← intervalIntegral.integral_sub
    (h1_cont.intervalIntegrable 0 1) (h2_cont.intervalIntegrable 0 1)]
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖fourierExp (-k) t • g (x j t) - fourierExp (-k) t • g (xStar t)‖ ≤ ε / 2 := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hxStar_mem :
        xStar t ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (max R 0 + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [hR t ht_icc, le_max_left R 0]
    have hdiff_lt : ‖x j t - xStar t‖ < min δ 1 := hJ j hj t
    have hx_mem :
        x j t ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (max R 0 + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖x j t‖ ≤ ‖x j t - xStar t‖ + ‖xStar t‖ := by
        have hadd : x j t = (x j t - xStar t) + xStar t := by abel
        calc ‖x j t‖ = ‖(x j t - xStar t) + xStar t‖ := by rw [← hadd]
          _ ≤ ‖x j t - xStar t‖ + ‖xStar t‖ := norm_add_le _ _
      have h1 : ‖x j t - xStar t‖ < 1 := hdiff_lt.trans_le (min_le_right _ _)
      linarith [hR t ht_icc, le_max_left R 0]
    have hdist_lt : dist (x j t) (xStar t) < δ := by
      rw [dist_eq_norm]
      exact hdiff_lt.trans_le (min_le_left _ _)
    have hg_lt := hδ (x j t) hx_mem (xStar t) hxStar_mem hdist_lt
    rw [dist_eq_norm] at hg_lt
    rw [← smul_sub, norm_smul, norm_fourierExp, one_mul]
    exact hg_lt.le
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simp only [sub_zero, abs_one, mul_one] at hle
  linarith

private lemma hasDerivAt_of_weak_fourier_eq {n : ℕ}
    {xStar : ℝ → EuclideanSpace ℂ (Fin n)} {cStar : ℤ → EuclideanSpace ℂ (Fin n)}
    {f : ℝ → EuclideanSpace ℂ (Fin n)}
    (hx_cont : Continuous xStar) (hx_per : ∀ t, xStar (t + 1) = xStar t)
    (hf_cont : Continuous f) (hf_per : ∀ t, f (t + 1) = f t)
    (hcoeff_x : ∀ k : ℤ, ∫ t in (0 : ℝ)..1, fourierExp (-k) t • xStar t = cStar k)
    (hweak : ∀ k : ℤ, (2 * Real.pi * (k : ℝ)) • cStar k =
      ∫ t in (0 : ℝ)..1, fourierExp (-k) t • f t) :
    ∀ t : ℝ, HasDerivAt xStar (Complex.I • f t) t := by
  let g : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦ Complex.I • f t
  have hg_cont : Continuous g := hf_cont.const_smul Complex.I
  have hg_per : Function.Periodic g 1 := fun t ↦ by simp [g, hf_per t]
  have hg_int0 : ∫ s in (0 : ℝ)..1, g s = 0 := by
    have h0 := hweak 0
    simp only [Int.cast_zero, mul_zero, zero_smul, neg_zero, fourierExp_zero_freq, one_smul] at h0
    dsimp [g]
    rw [intervalIntegral.integral_smul, ← h0, smul_zero]
  let y : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  have hy_cont : Continuous y :=
    continuous_iff_continuousAt.mpr fun t ↦ (hy_deriv t).continuousAt
  have hy_per : ∀ t : ℝ, y (t + 1) = y t := by
    intro t
    have hadd : (∫ s in (0 : ℝ)..t, g s) + (∫ s in t..(t + 1), g s) =
        ∫ s in (0 : ℝ)..(t + 1), g s :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 t) (hg_cont.intervalIntegrable t (t + 1))
    have hshift : ∫ s in t..(t + 1), g s = ∫ s in (0 : ℝ)..1, g s := by
      have h := hg_per.intervalIntegral_add_eq t 0
      simpa using h
    dsimp [y]
    rw [← hadd, hshift, hg_int0, add_zero]
  have hy_coeff : ∀ k : ℤ, k ≠ 0 →
      ∫ t in (0 : ℝ)..1, fourierExp (-k) t • y t = cStar k := by
    intro k hk
    have hu_deriv : ∀ t ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fourierExp (-k))
          (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * fourierExp (-k) t) t :=
      fun t _ ↦ hasDerivAt_fourierExp (-k) t
    have hv_deriv : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt y (g t) t := fun t _ ↦ hy_deriv t
    have hu'_int : IntervalIntegrable
        (fun t ↦ 2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * fourierExp (-k) t) volume 0 1 :=
      (continuous_const.mul (continuous_fourierExp (-k))).intervalIntegrable 0 1
    have hv'_int : IntervalIntegrable g volume 0 1 := hg_cont.intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul
      hu_deriv hv_deriv hu'_int hv'_int
    have hy0 : y 0 = 0 := by simp [y]
    have hy1 : y 1 = 0 := by simpa [hy0] using hy_per 0
    rw [hy1, hy0, smul_zero, smul_zero, sub_self, zero_sub] at hibp
    have hlhs : ∫ t in (0 : ℝ)..1, fourierExp (-k) t • g t =
        (2 * Real.pi * Complex.I * (k : ℂ)) • cStar k := by
      have hpt : (fun t ↦ fourierExp (-k) t • g t) =
          fun t ↦ Complex.I • (fourierExp (-k) t • f t) := by
        funext t; dsimp [g]; rw [smul_comm]
      rw [hpt, intervalIntegral.integral_smul, ← hweak k]
      have hreal : ((2 * Real.pi * (k : ℝ)) : ℝ) • cStar k =
          ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) • cStar k := (Complex.coe_smul _ _).symm
      rw [hreal, smul_smul]
      congr 1
      push_cast
      ring
    have hrhs : -∫ t in (0 : ℝ)..1,
          (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * fourierExp (-k) t) • y t =
        (2 * Real.pi * Complex.I * (k : ℂ)) • ∫ t in (0 : ℝ)..1, fourierExp (-k) t • y t := by
      have hpt :
          (fun t ↦ (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * fourierExp (-k) t) • y t) =
          fun t ↦ (-(2 * Real.pi * Complex.I * (k : ℂ))) • (fourierExp (-k) t • y t) := by
        funext t
        rw [smul_smul]
        congr 1
        push_cast
        ring
      rw [hpt, intervalIntegral.integral_smul, neg_smul, neg_neg]
    rw [hlhs, hrhs] at hibp
    have hsc_ne : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
    exact (smul_right_injective (EuclideanSpace ℂ (Fin n)) hsc_ne hibp).symm
  let c0 : EuclideanSpace ℂ (Fin n) := (∫ s in (0 : ℝ)..1, y s) - cStar 0
  let w : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦ y t - xStar t - c0
  have hw_cont : Continuous w := (hy_cont.sub hx_cont).sub continuous_const
  have hw_per : ∀ t, w (t + 1) = w t := fun t ↦ by simp [w, hy_per t, hx_per t]
  have hw_zero : ∀ k : ℤ, ∫ t in (0 : ℝ)..1, fourierExp (-k) t • w t = 0 := by
    intro k
    have hpt : (fun t ↦ fourierExp (-k) t • w t) = fun t ↦
        (fourierExp (-k) t • y t - fourierExp (-k) t • xStar t) - fourierExp (-k) t • c0 := by
      funext t; simp [w, smul_sub]
    have h1_cont : Continuous (fun t ↦ fourierExp (-k) t • y t) :=
      (continuous_fourierExp (-k)).smul hy_cont
    have h2_cont : Continuous (fun t ↦ fourierExp (-k) t • xStar t) :=
      (continuous_fourierExp (-k)).smul hx_cont
    have h12_cont : Continuous (fun t ↦ fourierExp (-k) t • y t - fourierExp (-k) t • xStar t) :=
      h1_cont.sub h2_cont
    have h3_cont : Continuous (fun t ↦ fourierExp (-k) t • c0) :=
      (continuous_fourierExp (-k)).smul continuous_const
    rw [hpt,
      intervalIntegral.integral_sub (h12_cont.intervalIntegrable 0 1)
        (h3_cont.intervalIntegrable 0 1),
      intervalIntegral.integral_sub (h1_cont.intervalIntegrable 0 1)
        (h2_cont.intervalIntegrable 0 1),
      hcoeff_x k, integral_fourierExp_smul_const]
    by_cases hk0 : k = 0
    · subst hk0
      simp [c0]
    · have hneg : -k ≠ 0 := neg_ne_zero.mpr hk0
      simp [hneg, hy_coeff k hk0]
  have hw_eq0 : ∀ t, w t = 0 :=
    eq_zero_of_forall_integral_fourierExp_eq_zero hw_cont hw_per hw_zero
  have hx_eq : xStar = fun t ↦ y t - c0 := by
    funext t
    have ht := hw_eq0 t
    dsimp [w] at ht
    have hsub : y t - c0 = xStar t := by
      calc y t - c0 = (y t - xStar t - c0) + xStar t := by abel
        _ = 0 + xStar t := by rw [ht]
        _ = xStar t := zero_add _
    exact hsub.symm
  intro t
  rw [hx_eq]
  exact (hy_deriv t).sub_const c0

private lemma exp_I_mul_real_eq_one_iff {θ : ℝ} :
    Complex.exp (Complex.I * (θ : ℂ)) = 1 ↔ ∃ k : ℤ, θ = 2 * Real.pi * (k : ℝ) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hI : Complex.I * (θ : ℂ) = Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) := by
      rw [hk]; push_cast; ring
    have hC := mul_left_cancel₀ Complex.I_ne_zero hI
    exact Complex.ofReal_injective hC
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

private lemma hasDerivAt_rot {n : ℕ} (θ t₀ : ℝ) (v : EuclideanSpace ℂ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((θ * (s - t₀) : ℝ) : ℂ)) • v)
      (Complex.I • (θ • (Complex.exp (Complex.I * ((θ * (t - t₀) : ℝ) : ℂ)) • v))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ θ * (s - t₀)) θ t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul θ
  have h2 : HasDerivAt (fun s : ℝ ↦ Complex.I * ((θ * (s - t₀) : ℝ) : ℂ))
      (Complex.I * (θ : ℂ)) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).const_mul Complex.I
  have h3 : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((θ * (s - t₀) : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((θ * (t - t₀) : ℝ) : ℂ)) * (Complex.I * (θ : ℂ))) t :=
    h2.cexp
  have h4 := h3.smul_const v
  convert h4 using 1
  have hreal : θ • (Complex.exp (Complex.I * ((θ * (t - t₀) : ℝ) : ℂ)) • v) =
      (θ : ℂ) • (Complex.exp (Complex.I * ((θ * (t - t₀) : ℝ) : ℂ)) • v) :=
    (Complex.coe_smul _ _).symm
  rw [hreal, smul_smul, smul_smul]
  congr 1
  ring

private lemma firstProjCLM_idem {n : ℕ} [NeZero n] (z : EuclideanSpace ℂ (Fin n)) :
    firstProjCLM n (firstProjCLM n z) = firstProjCLM n z := by
  ext j; by_cases hj : j = 0 <;> simp [hj]

private lemma firstProjCLM_restProjCLM {n : ℕ} [NeZero n] (z : EuclideanSpace ℂ (Fin n)) :
    firstProjCLM n (restProjCLM n z) = 0 := by
  ext j; by_cases hj : j = 0 <;> simp [hj]

private lemma restProjCLM_firstProjCLM {n : ℕ} [NeZero n] (z : EuclideanSpace ℂ (Fin n)) :
    restProjCLM n (firstProjCLM n z) = 0 := by
  ext j; by_cases hj : j = 0 <;> simp [hj]

private lemma restProjCLM_idem {n : ℕ} [NeZero n] (z : EuclideanSpace ℂ (Fin n)) :
    restProjCLM n (restProjCLM n z) = restProjCLM n z := by
  ext j; by_cases hj : j = 0 <;> simp [hj]

private lemma not_outside_of_positive_action {n : ℕ} [NeZero n]
    {r₁ M m : ℝ} {z₀ : EuclideanSpace ℂ (Fin n)} {H : EuclideanSpace ℂ (Fin n) → ℝ}
    (d : ModifiedCylinderHam n r₁ M m z₀ H)
    (hH_supp : ∀ z, r₁ ^ 2 < firstSq z ∨ M ^ 2 < restSq z → H z = 0)
    {xStar : ℝ → EuclideanSpace ℂ (Fin n)} {cStar : ℤ → EuclideanSpace ℂ (Fin n)}
    (hx_deriv : ∀ t, HasDerivAt xStar (Complex.I • gradC d.Hbar (xStar t)) t)
    (hx_per : ∀ t, xStar (t + 1) = xStar t)
    (hcoeff : ∀ k : ℤ, ∫ t in (0 : ℝ)..1, fourierExp (-k) t • xStar t = cStar k)
    (hact_pos : 0 < (∑' k : ℤ, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2) -
      ∫ t in (0 : ℝ)..1, d.Hbar (xStar t)) :
    ∀ t : ℝ, firstSq (xStar t) ≤ r₁ ^ 2 ∧ restSq (xStar t) ≤ M ^ 2 := by
  let smulI : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ Complex.I • v
        map_add' := fun _ _ ↦ smul_add _ _ _
        map_smul' := fun a v ↦ (smul_comm a Complex.I v).symm }
      1
      fun v ↦ by
        change ‖Complex.I • v‖ ≤ 1 * ‖v‖
        rw [norm_smul, Complex.norm_I, one_mul]
  have hsmulI_norm : ‖smulI‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hgrad_diff : Differentiable ℝ (gradC d.Hbar) :=
    (contDiff_gradC (k := (1 : ℕ∞)) d.hHbar_contDiff).differentiable (by simp)
  have hvf_diff : Differentiable ℝ (fun z ↦ Complex.I • gradC d.Hbar z) :=
    smulI.differentiable.comp hgrad_diff
  have hvf_lip : LipschitzWith d.L.toNNReal (fun z ↦ Complex.I • gradC d.Hbar z) := by
    refine lipschitzWith_of_nnNorm_fderiv_le hvf_diff fun z ↦ ?_
    have hfd : fderiv ℝ (fun w ↦ Complex.I • gradC d.Hbar w) z =
        smulI.comp (fderiv ℝ (gradC d.Hbar) z) :=
      (smulI.hasFDerivAt.comp z (hgrad_diff z).hasFDerivAt).fderiv
    rw [hfd, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal d.L d.hL_nonneg]
    calc
      ‖smulI.comp (fderiv ℝ (gradC d.Hbar) z)‖
        ≤ ‖smulI‖ * ‖fderiv ℝ (gradC d.Hbar) z‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * d.L := mul_le_mul hsmulI_norm (d.hfderiv_grad_le z) (norm_nonneg _) zero_le_one
      _ = d.L := one_mul _
  have hnot_const : ∀ z_c : EuclideanSpace ℂ (Fin n), (∀ t, xStar t = z_c) → False := by
    intro z_c hconst
    have hc0 : ∀ k : ℤ, k ≠ 0 → cStar k = 0 := by
      intro k hk
      rw [← hcoeff k]
      simp_rw [hconst]
      rw [integral_fourierExp_smul_const]
      simp [hk]
    have htsum0 : (∑' k : ℤ, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2) = 0 := by
      have hzero : (fun k : ℤ ↦ Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2) = 0 := by
        ext k
        by_cases hk : k = 0
        · subst hk; simp
        · rw [hc0 k hk]; simp
      rw [hzero]
      exact tsum_zero
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..1, d.Hbar (xStar t) :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ d.hHbar_nonneg _
    linarith
  intro t₀
  by_contra hout
  have hout' : r₁ ^ 2 < firstSq (xStar t₀) ∨ M ^ 2 < restSq (xStar t₀) := by
    by_contra hnot
    push Not at hnot
    exact hout hnot
  set s₁ : ℝ := firstSq (xStar t₀)
  set s₂ : ℝ := restSq (xStar t₀)
  set ω₁ : ℝ := 2 * deriv d.β₁ s₁
  set ω₂ : ℝ := 2 * deriv d.β₂ s₂
  let y : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦
    Complex.exp (Complex.I * ((ω₁ * (t - t₀) : ℝ) : ℂ)) • firstProjCLM n (xStar t₀) +
      Complex.exp (Complex.I * ((ω₂ * (t - t₀) : ℝ) : ℂ)) • restProjCLM n (xStar t₀)
  have hy_t0 : y t₀ = xStar t₀ := by
    simp [y, firstProjCLM_add_restProjCLM]
  have hy_p1 : ∀ t, firstProjCLM n (y t) =
      Complex.exp (Complex.I * ((ω₁ * (t - t₀) : ℝ) : ℂ)) • firstProjCLM n (xStar t₀) := by
    intro t
    simp [y, firstProjCLM_complex_smul, firstProjCLM_idem, firstProjCLM_restProjCLM]
  have hy_p2 : ∀ t, restProjCLM n (y t) =
      Complex.exp (Complex.I * ((ω₂ * (t - t₀) : ℝ) : ℂ)) • restProjCLM n (xStar t₀) := by
    intro t
    simp [y, restProjCLM_complex_smul, restProjCLM_firstProjCLM, restProjCLM_idem]
  have hy_fs : ∀ t, firstSq (y t) = s₁ := by
    intro t
    rw [← norm_sq_firstProjCLM, hy_p1 t, norm_smul, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_sq_firstProjCLM]
  have hy_rs : ∀ t, restSq (y t) = s₂ := by
    intro t
    rw [← norm_sq_restProjCLM, hy_p2 t, norm_smul, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_sq_restProjCLM]
  have hy_gradH0 : ∀ t, gradC H (y t) = 0 := by
    intro t
    let U : Set (EuclideanSpace ℂ (Fin n)) :=
      {w | r₁ ^ 2 < firstSq w ∨ M ^ 2 < restSq w}
    have hopen : IsOpen U :=
      (isOpen_lt continuous_const contDiff_firstSq.continuous).union
        (isOpen_lt continuous_const contDiff_restSq.continuous)
    have hmem : y t ∈ U := by
      change r₁ ^ 2 < firstSq (y t) ∨ M ^ 2 < restSq (y t)
      rw [hy_fs t, hy_rs t]
      exact hout'
    have hev : H =ᶠ[𝓝 (y t)] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hmem] with w hw
      exact hH_supp w hw
    have hf0 : HasFDerivAt H (realInnerCLM (0 : EuclideanSpace ℂ (Fin n))) (y t) := by
      have h0 : realInnerCLM (0 : EuclideanSpace ℂ (Fin n)) = 0 := by ext v; simp
      rw [h0]
      exact (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (y t)).congr_of_eventuallyEq hev
    exact gradC_eq_of_hasFDerivAt hf0
  have hy_ode : ∀ t, HasDerivAt y (Complex.I • gradC d.Hbar (y t)) t := by
    intro t
    have h1 := hasDerivAt_rot ω₁ t₀ (firstProjCLM n (xStar t₀)) t
    have h2 := hasDerivAt_rot ω₂ t₀ (restProjCLM n (xStar t₀)) t
    have hsum := h1.add h2
    have hgrad : gradC d.Hbar (y t) = ω₁ • firstProjCLM n (y t) + ω₂ • restProjCLM n (y t) := by
      rw [d.hgrad_eq (y t), hy_fs t, hy_rs t, hy_gradH0 t, sub_zero]
    rw [hgrad, hy_p1 t, hy_p2 t, smul_add]
    exact hsum
  have hx_eq_y : xStar = y :=
    ODE_solution_unique_univ
      (v := fun _ z ↦ Complex.I • gradC d.Hbar z)
      (s := fun _ ↦ Set.univ)
      (K := d.L.toNNReal)
      (fun _ ↦ hvf_lip.lipschitzOnWith)
      (fun t ↦ ⟨hx_deriv t, trivial⟩)
      (fun t ↦ ⟨hy_ode t, trivial⟩)
      hy_t0.symm
  have hy_per_t0 : y (t₀ + 1) = y t₀ := by
    rw [← hx_eq_y]; exact hx_per t₀
  have hp2_const : ∀ t, restProjCLM n (y t) = restProjCLM n (xStar t₀) := by
    by_cases hv2 : restProjCLM n (xStar t₀) = 0
    · intro t; rw [hy_p2 t, hv2, smul_zero]
    · have hp2_per : Complex.exp (Complex.I * (ω₂ : ℂ)) • restProjCLM n (xStar t₀) =
          restProjCLM n (xStar t₀) := by
        have h := congrArg (restProjCLM n) hy_per_t0
        rw [hy_p2 (t₀ + 1), hy_p2 t₀] at h
        simpa [add_sub_cancel_left] using h
      have hexp1 : Complex.exp (Complex.I * (ω₂ : ℂ)) = 1 := by
        have hsub :
            (Complex.exp (Complex.I * (ω₂ : ℂ)) - 1) • restProjCLM n (xStar t₀) = 0 := by
          rw [sub_smul, one_smul, hp2_per, sub_self]
        rcases smul_eq_zero.mp hsub with h0 | h0
        · exact sub_eq_zero.mp h0
        · exact absurd h0 hv2
      obtain ⟨k, hk⟩ := exp_I_mul_real_eq_one_iff.mp hexp1
      have hω2_lo : 0 ≤ ω₂ := by dsimp [ω₂]; linarith [(d.hβ₂_deriv_bounds s₂).1]
      have hω2_hi : ω₂ < 2 * Real.pi := by
        have h2 := (d.hβ₂_deriv_bounds s₂).2
        rw [d.hε_eq] at h2
        dsimp [ω₂]
        linarith [Real.pi_pos]
      have hk0 : k = 0 := by
        have h0 : (0 : ℝ) ≤ (k : ℝ) := by nlinarith [Real.pi_pos]
        have h1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
        have h0' : (0 : ℤ) ≤ k := by exact_mod_cast h0
        have h1' : k < 1 := by exact_mod_cast h1
        omega
      have hω2_eq0 : ω₂ = 0 := by rw [hk, hk0]; simp
      intro t; simp [hy_p2 t, hω2_eq0]
  by_cases hv1 : firstProjCLM n (xStar t₀) = 0
  · refine hnot_const (restProjCLM n (xStar t₀)) fun t ↦ ?_
    have ht : xStar t = y t := congrFun hx_eq_y t
    rw [ht, ← firstProjCLM_add_restProjCLM (y t), hy_p1 t, hv1, smul_zero, zero_add,
      hp2_const t]
  · have hp1_per : Complex.exp (Complex.I * (ω₁ : ℂ)) • firstProjCLM n (xStar t₀) =
        firstProjCLM n (xStar t₀) := by
      have h := congrArg (firstProjCLM n) hy_per_t0
      rw [hy_p1 (t₀ + 1), hy_p1 t₀] at h
      simpa [add_sub_cancel_left] using h
    have hexp1 : Complex.exp (Complex.I * (ω₁ : ℂ)) = 1 := by
      have hsub :
          (Complex.exp (Complex.I * (ω₁ : ℂ)) - 1) • firstProjCLM n (xStar t₀) = 0 := by
        rw [sub_smul, one_smul, hp1_per, sub_self]
      rcases smul_eq_zero.mp hsub with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact absurd h0 hv1
    obtain ⟨k, hk⟩ := exp_I_mul_real_eq_one_iff.mp hexp1
    have hω1_lo : 0 ≤ ω₁ := by dsimp [ω₁]; linarith [(d.hβ₁_deriv_bounds s₁).1]
    have hω1_hi : ω₁ < 4 * Real.pi := by
      dsimp [ω₁]; linarith [(d.hβ₁_deriv_bounds s₁).2, d.hα_hi]
    have hk_cases : k = 0 ∨ k = 1 := by
      have h0 : (0 : ℝ) ≤ (k : ℝ) := by nlinarith [Real.pi_pos]
      have h2 : (k : ℝ) < 2 := by nlinarith [Real.pi_pos]
      have h0' : (0 : ℤ) ≤ k := by exact_mod_cast h0
      have h2' : k < 2 := by exact_mod_cast h2
      omega
    rcases hk_cases with rfl | rfl
    · have hω1_eq0 : ω₁ = 0 := by simpa using hk
      refine hnot_const (xStar t₀) fun t ↦ ?_
      have ht : xStar t = y t := congrFun hx_eq_y t
      rw [ht, ← firstProjCLM_add_restProjCLM (y t), hy_p1 t, hω1_eq0, hp2_const t]
      simp [firstProjCLM_add_restProjCLM]
    · have hω1_eq : ω₁ = 2 * Real.pi := by simpa using hk
      have hdβ₁_eq : deriv d.β₁ s₁ = Real.pi := by dsimp [ω₁] at hω1_eq; linarith
      let v₁ : EuclideanSpace ℂ (Fin n) := fourierExp (-1) t₀ • firstProjCLM n (xStar t₀)
      let v₀ : EuclideanSpace ℂ (Fin n) := restProjCLM n (xStar t₀)
      have hx_formula : ∀ t : ℝ, xStar t = fourierExp 1 t • v₁ + v₀ := by
        intro t
        have ht : xStar t = y t := congrFun hx_eq_y t
        rw [ht, ← firstProjCLM_add_restProjCLM (y t), hy_p1 t, hp2_const t]
        congr 1
        dsimp [v₁]
        rw [smul_smul, fourierExp_def, fourierExp_def, ← Complex.exp_add]
        congr 2
        rw [hω1_eq]
        push_cast
        ring
      have hcStar_eq : ∀ k : ℤ,
          cStar k = (if k = 1 then v₁ else 0) + (if k = 0 then v₀ else 0) := by
        intro k
        rw [← hcoeff k]
        have hpt : (fun t ↦ fourierExp (-k) t • xStar t) = fun t ↦
            fourierExp (1 - k) t • v₁ + fourierExp (-k) t • v₀ := by
          funext t
          rw [hx_formula t, smul_add, smul_smul, fourierExp_mul_fourierExp]
          have hsub : -k + 1 = 1 - k := by omega
          rw [hsub]
        have h1_cont : Continuous (fun t ↦ fourierExp (1 - k) t • v₁) :=
          (continuous_fourierExp (1 - k)).smul continuous_const
        have h2_cont : Continuous (fun t ↦ fourierExp (-k) t • v₀) :=
          (continuous_fourierExp (-k)).smul continuous_const
        rw [hpt, intervalIntegral.integral_add
            (h1_cont.intervalIntegrable 0 1) (h2_cont.intervalIntegrable 0 1),
          integral_fourierExp_smul_const, integral_fourierExp_smul_const]
        have h1 : (1 - k = 0) ↔ (k = 1) := by omega
        have h0 : (-k = 0) ↔ (k = 0) := by omega
        simp [h1, h0]
      have htsum_eq :
          (∑' k : ℤ, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2) = Real.pi * s₁ := by
        rw [tsum_eq_single (1 : ℤ)]
        · have hc1 : cStar 1 = v₁ := by simp [hcStar_eq 1]
          rw [hc1]
          simp only [Int.cast_one, mul_one, v₁, norm_smul, norm_fourierExp, one_mul,
            norm_sq_firstProjCLM, s₁]
        · intro k hk
          by_cases hk0 : k = 0
          · subst hk0; simp
          · have hck : cStar k = 0 := by simp [hcStar_eq k, hk, hk0]
            rw [hck]; simp
      have hHbar_const : ∀ t : ℝ, d.Hbar (xStar t) = d.β₁ s₁ + d.β₂ s₂ := by
        intro t
        rw [hx_eq_y, d.hHbar_def (y t), hy_fs t, hy_rs t, hH_supp (y t) (by
          rw [hy_fs t, hy_rs t]; exact hout'), sub_zero]
      have hint_eq : ∫ t in (0 : ℝ)..1, d.Hbar (xStar t) = d.β₁ s₁ + d.β₂ s₂ := by
        simp_rw [hHbar_const]
        simp
      rw [htsum_eq, hint_eq] at hact_pos
      have hleg : deriv d.β₁ s₁ * s₁ - d.β₁ s₁ ≤ 0 := d.hβ₁_legendre s₁ (firstSq_nonneg _)
      rw [hdβ₁_eq] at hleg
      have hβ₂_nn : 0 ≤ d.β₂ s₂ := d.hβ₂_nonneg s₂
      linarith

end LimitAndExclusion

/-- **Hofer–Zehnder periodic orbit theorem on symplectic cylinders:** any $C^2$. -/
theorem exists_nonconst_periodic_orbit_cylinder {n : ℕ} [NeZero n]
    {r₁ M m δ₀ : ℝ} {z₀ : EuclideanSpace ℂ (Fin n)} {H : EuclideanSpace ℂ (Fin n) → ℝ}
    (hr₁ : 0 < r₁) (hM : 0 < M) (hm : Real.pi * r₁ ^ 2 < m) (hδ₀ : 0 < δ₀)
    (hH_smooth : ContDiff ℝ (2 : ℕ∞) H)
    (hH_bounds : ∀ z, 0 ≤ H z ∧ H z ≤ m)
    (hH_supp : ∀ z, r₁ ^ 2 < firstSq z ∨ M ^ 2 < restSq z → H z = 0)
    (hH_peak : ∀ z, ‖z - z₀‖ < δ₀ → H z = m) :
    ∃ x : ℝ → EuclideanSpace ℂ (Fin n),
      (∀ t, HasDerivAt x (-(Complex.I • gradC H (x t))) t) ∧
      (∀ t, x (t + 1) = x t) ∧
      (∃ t₁ t₂, x t₁ ≠ x t₂) := by
  obtain ⟨d⟩ := exists_modified_cylinder_hamiltonian hr₁ hM hm hδ₀ hH_smooth hH_bounds hH_supp
    hH_peak
  obtain ⟨γ, C₁, hγ_pos, hC₁_nn, hex_crit⟩ := exists_galerkin_critPt_cylinder d
  choose uCrit huCrit_grad huCrit_act huCrit_H1 using hex_crit
  let c : ℕ → ℤ → EuclideanSpace ℂ (Fin n) := fun N k ↦
    if hN : 1 ≤ N then totalCoeff z₀ (uCrit N hN) k else 0
  have hc_supp : ∀ (N : ℕ) (k : ℤ), (N : ℤ) < |k| → c N k = 0 := by
    intro N k hk
    dsimp [c]
    split_ifs with hN
    · exact totalCoeff_eq_zero_of_gt z₀ (uCrit N hN) hk
    · rfl
  have hc_H1 : ∀ N : ℕ,
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (1 + |(k : ℝ)|) ^ 2 * ‖c N k‖ ^ 2 ≤ C₁ ^ 2 := by
    intro N
    dsimp [c]
    split_ifs with hN
    · exact huCrit_H1 N hN
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Finset.sum_const_zero]
      exact sq_nonneg C₁
  obtain ⟨σ, cStar, hσ_mono, _, _, hlim_k, hxStar_cont, hxStar_per,
      hcoeff_star, hunif, hhHalf_lim⟩ :=
    exists_subseq_h1_convergent hC₁_nn c hc_supp hc_H1
  let xStar : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦ ∑' k : ℤ, fourierExp k t • cStar k
  let xSeq : ℕ → ℝ → EuclideanSpace ℂ (Fin n) := fun j t ↦
    ∑ k ∈ Finset.Icc (-(σ j : ℤ)) (σ j), fourierExp k t • c (σ j) k
  have hxSeq_cont : ∀ j, Continuous (xSeq j) := fun j ↦
    continuous_finsetSum _ fun k _ ↦ (continuous_fourierExp k).smul continuous_const
  have hxSeq_eq_loop : ∀ (j : ℕ) (hj : 1 ≤ σ j) (t : ℝ),
      xSeq j t = galerkinLoop z₀ (uCrit (σ j) hj) t := by
    intro j hj t
    rw [galerkinLoop_eq_sum_totalCoeff]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [c, hj]
  have hHbar_lim : Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1, d.Hbar (xSeq j t)) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, d.Hbar (xStar t))) :=
    tendsto_integral_of_unif_comp hxSeq_cont hxStar_cont d.hHbar_contDiff.continuous hunif
  have hact_lim :
      Tendsto (fun j ↦
          (∑ k ∈ Finset.Icc (-(σ j : ℤ)) (σ j), Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2) -
            ∫ t in (0 : ℝ)..1, d.Hbar (xSeq j t))
        atTop
        (𝓝 ((∑' k : ℤ, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2) -
          ∫ t in (0 : ℝ)..1, d.Hbar (xStar t))) :=
    hhHalf_lim.sub hHbar_lim
  have hact_ge : γ ≤ (∑' k : ℤ, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2) -
      ∫ t in (0 : ℝ)..1, d.Hbar (xStar t) := by
    refine ge_of_tendsto hact_lim ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    have hσ1 : 1 ≤ σ j := hj.trans (hσ_mono.id_le j)
    have hact := huCrit_act (σ j) hσ1
    rw [galerkinAction_def, galerkinAction_quadratic_eq_totalCoeff z₀] at hact
    have hsum_eq :
        ∑ k ∈ Finset.Icc (-(σ j : ℤ)) (σ j), Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2 =
          ∑ k ∈ Finset.Icc (-(σ j : ℤ)) (σ j),
            Real.pi * (k : ℝ) * ‖totalCoeff z₀ (uCrit (σ j) hσ1) k‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by simp [c, hσ1]
    have hint_eq :
        ∫ t in (0 : ℝ)..1, d.Hbar (xSeq j t) =
          ∫ t in (0 : ℝ)..1, d.Hbar (galerkinLoop z₀ (uCrit (σ j) hσ1) t) :=
      intervalIntegral.integral_congr fun t _ ↦ congrArg d.Hbar (hxSeq_eq_loop j hσ1 t)
    linarith
  have hweak : ∀ k : ℤ, (2 * Real.pi * (k : ℝ)) • cStar k =
      ∫ t in (0 : ℝ)..1, fourierExp (-k) t • gradC d.Hbar (xStar t) := by
    intro k
    have hlhs_lim : Tendsto (fun j ↦ (2 * Real.pi * (k : ℝ)) • c (σ j) k) atTop
        (𝓝 ((2 * Real.pi * (k : ℝ)) • cStar k)) :=
      tendsto_const_nhds.smul (hlim_k k)
    have hrhs_lim :
        Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1, fourierExp (-k) t • gradC d.Hbar (xSeq j t))
          atTop (𝓝 (∫ t in (0 : ℝ)..1, fourierExp (-k) t • gradC d.Hbar (xStar t))) :=
      tendsto_fourier_grad_of_unif hxSeq_cont hxStar_cont
        (contDiff_gradC (k := (1 : ℕ∞)) d.hHbar_contDiff).continuous hunif k
    have hev : (fun j ↦ (2 * Real.pi * (k : ℝ)) • c (σ j) k) =ᶠ[atTop]
        (fun j ↦ ∫ t in (0 : ℝ)..1, fourierExp (-k) t • gradC d.Hbar (xSeq j t)) := by
      filter_upwards [Filter.eventually_ge_atTop (max 1 k.natAbs)] with j hj
      have hσ1 : 1 ≤ σ j := ((le_max_left _ _).trans hj).trans (hσ_mono.id_le j)
      have hσk : k.natAbs ≤ σ j := ((le_max_right _ _).trans hj).trans (hσ_mono.id_le j)
      have hk_mem : k ∈ Finset.Icc (-(σ j : ℤ)) (σ j) := by
        simp only [Finset.mem_Icc]
        omega
      have hgrad0 := huCrit_grad (σ j) hσ1
      have hmk := congrArg (modeCoeff n (σ j) k) hgrad0
      rw [modeCoeff_galerkinGrad d.Hbar z₀ _ hk_mem, map_zero] at hmk
      have hinv_ne : (galerkinWeight k)⁻¹ ≠ 0 := inv_ne_zero (galerkinWeight_pos k).ne'
      have hsub0 : (2 * Real.pi * (k : ℝ)) • modeCoeff n (σ j) k (uCrit (σ j) hσ1) -
          ∫ t in (0 : ℝ)..1,
            fourierExp (-k) t • gradC d.Hbar (galerkinLoop z₀ (uCrit (σ j) hσ1) t) = 0 :=
        (smul_eq_zero.mp hmk).resolve_left hinv_ne
      have heq1 : (2 * Real.pi * (k : ℝ)) • c (σ j) k =
          (2 * Real.pi * (k : ℝ)) • modeCoeff n (σ j) k (uCrit (σ j) hσ1) := by
        by_cases hk0 : k = 0
        · subst hk0; simp
        · simp [c, hσ1, hk0]
      have heq2 :
          ∫ t in (0 : ℝ)..1, fourierExp (-k) t • gradC d.Hbar (xSeq j t) =
            ∫ t in (0 : ℝ)..1,
              fourierExp (-k) t • gradC d.Hbar (galerkinLoop z₀ (uCrit (σ j) hσ1) t) :=
        intervalIntegral.integral_congr fun t _ ↦ by rw [hxSeq_eq_loop j hσ1 t]
      rw [heq1, heq2]
      exact sub_eq_zero.mp hsub0
    exact tendsto_nhds_unique (hlhs_lim.congr' hev) hrhs_lim
  have hxStar_ode : ∀ t, HasDerivAt xStar (Complex.I • gradC d.Hbar (xStar t)) t :=
    hasDerivAt_of_weak_fourier_eq hxStar_cont hxStar_per
      ((contDiff_gradC (k := (1 : ℕ∞)) d.hHbar_contDiff).continuous.comp hxStar_cont)
      (fun t ↦ by dsimp [xStar]; rw [hxStar_per t]) hcoeff_star hweak
  have hact_pos : 0 < (∑' k : ℤ, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2) -
      ∫ t in (0 : ℝ)..1, d.Hbar (xStar t) := hγ_pos.trans_le hact_ge
  have hinside :=
    not_outside_of_positive_action d hH_supp hxStar_ode hxStar_per hcoeff_star hact_pos
  have hxStar_H_ode : ∀ t, HasDerivAt xStar (-(Complex.I • gradC H (xStar t))) t := by
    intro t
    have hgrad_eq : gradC d.Hbar (xStar t) = -gradC H (xStar t) := by
      have ⟨h1, h2⟩ := hinside t
      rw [d.hgrad_eq (xStar t), (d.hβ₁_const _ h1).2, (d.hβ₂_const _ h2).2]
      simp
    simpa [hgrad_eq, smul_neg] using hxStar_ode t
  have hnonconst : ∃ t₁ t₂, xStar t₁ ≠ xStar t₂ := by
    by_contra hconst
    push Not at hconst
    have hc0 : ∀ k : ℤ, k ≠ 0 → cStar k = 0 := by
      intro k hk
      rw [← hcoeff_star k]
      have heq :
          (fun t ↦ fourierExp (-k) t • xStar t) = fun t ↦ fourierExp (-k) t • xStar 0 := by
        ext t; rw [hconst t 0]
      rw [heq, integral_fourierExp_smul_const]
      simp [hk]
    have htsum0 : (∑' k : ℤ, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2) = 0 := by
      have hzero : (fun k : ℤ ↦ Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2) = 0 := by
        ext k
        by_cases hk : k = 0
        · subst hk; simp
        · rw [hc0 k hk]; simp
      rw [hzero]
      exact tsum_zero
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..1, d.Hbar (xStar t) :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ d.hHbar_nonneg _
    linarith
  exact ⟨xStar, hxStar_H_ode, hxStar_per, hnonconst⟩

end TauCeti
