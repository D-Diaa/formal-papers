/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P3.ArchZetaAnalytic

import PaperLib.Analysis.MellinTransform.Strip
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Conformal.NormalFamilies

/-!
# Archimedean Euler Differential Operators and Vertical-Strip Schwartz Bounds

For a number field `F` and a unitary `S`-local character `χ : SLocalUnitaryChar F S_f`, this
module constructs archimedean Euler differential operators and proves uniform vertical-strip
Schwartz decay for `archProductZeta χ φ s` on `ArchSLocalTestFn F = 𝓢(mixedSpace F, ℂ)`:

* `IdelicZeta.exists_eulerOp_archProductZeta`: existence of a continuous `ℂ`-linear Euler
  operator `D : ArchSLocalTestFn F →L[ℂ] ArchSLocalTestFn F` satisfying
  `s * archProductZeta χ φ s = archProductZeta χ (D φ) s` on `{s | 0 < s.re}`.
* `IdelicZeta.exists_strip_iteratedDeriv_bound_of_zero`: Cauchy closed-ball inductive step
  propagating vertical strip decay `(1 + |t|) ^ N * exp (-c * |t|)` from `f` to `iteratedDeriv k f`.
* `IdelicZeta.exists_strip_schwartz_archProductZeta`: uniform vertical Schwartz decay
  `(1 + |t|) ^ N * ‖iteratedDeriv k (archProductZeta χ φ) (σ + t * I)‖ ≤ C` on bounded positive
  strips `0 < a ≤ σ ≤ b`.
-/

public section

noncomputable section

open Asymptotics Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory
  NumberField NumberField.InfinitePlace NumberField.mixedEmbedding SchwartzMap Set
open scoped BigOperators FourierTransform LineDeriv NNReal Real Topology

namespace IdelicZeta

attribute [local instance] Classical.propDecidable

variable {F : Type*} [Field F] [NumberField F] {S_f : Finset (HeightOneSpectrum (𝓞 F))}

/-! ### 1. Euler Differential Operators and Vertical-Strip Decay on `Re s > 0` -/

section EulerAndStripDecay

private lemma schwartz_mellinConvergent (g : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (g : ℝ → ℂ) s := by
  have htop : (g : ℝ → ℂ) =O[atTop] fun t : ℝ ↦ t ^ (-(s.re + 1)) := by
    let m : ℕ := ⌈max (s.re + 1) 0⌉₊
    refine IsBigO.of_bound (SchwartzMap.seminorm ℝ m 0 g) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hsem : ‖t‖ ^ m * ‖g t‖ ≤ SchwartzMap.seminorm ℝ m 0 g := by
      simpa [norm_iteratedFDeriv_zero] using g.le_seminorm ℝ m 0 t
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.rpow_neg ht0.le,
      le_mul_inv_iff₀ (Real.rpow_pos_of_pos ht0 _)]
    calc ‖g t‖ * t ^ (s.re + 1) ≤ ‖g t‖ * t ^ (m : ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le ht ((le_max_left _ 0).trans (Nat.le_ceil _)))
          (norm_nonneg _)
      _ = ‖t‖ ^ m * ‖g t‖ := by rw [Real.rpow_natCast, Real.norm_of_nonneg ht0.le, mul_comm]
      _ ≤ _ := hsem
  have hzero : (g : ℝ → ℂ) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(0 : ℝ)) :=
    IsBigO.of_bound (SchwartzMap.seminorm ℝ 0 0 g)
      (.of_forall fun t ↦ by simpa using g.norm_le_seminorm ℝ t)
  exact mellinConvergent_of_isBigO_rpow (g.continuous.locallyIntegrable.locallyIntegrableOn _)
    htop (lt_add_one s.re) hzero hs

private lemma nonempty_infinitePlace_local :
    Nonempty (InfinitePlace F) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsum : ∑ w : InfinitePlace F, w.mult = Module.finrank ℚ F := InfinitePlace.sum_mult_eq
  have hzero : ∑ w : InfinitePlace F, w.mult = 0 :=
    Finset.sum_eq_zero fun w _ ↦ False.elim (h.false w)
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  omega

private lemma fderiv_one_eq_deriv (g : 𝓢(ℝ, ℂ)) (t : ℝ) :
    fderiv ℝ (g : ℝ → ℂ) t 1 = deriv (g : ℝ → ℂ) t :=
  (g.differentiableAt.hasDerivAt.hasFDerivAt.fderiv) ▸ by simp

private lemma hasDerivAt_ofReal_cpow_const' {t : ℝ} (ht : 0 < t) (z : ℂ) :
    HasDerivAt (fun u : ℝ ↦ ((u : ℂ) ^ z)) (z * ((t : ℂ) ^ (z - 1))) t := by
  have h1 : HasDerivAt (fun x : ℂ ↦ x ^ z) (z * ((t : ℂ) ^ (z - 1)) * 1) (t : ℂ) :=
    (hasDerivAt_id' (t : ℂ)).cpow_const (Or.inl (by simp [ht]))
  have h2 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) (1 : ℂ) t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  convert h1.scomp t h2
  · rfl
  · rw [one_smul, mul_one]

private lemma real_oneD_euler_ibp (g : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {z : ℂ} (hz : 0 < z.re) :
    z * realZetaIntegral g ε z =
      realZetaIntegral
        (-SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ))
          (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ) g)) ε z := by
  let g' : 𝓢(ℝ, ℂ) := LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ) g
  have hg'_apply : ∀ t : ℝ, g' t = deriv (g : ℝ → ℂ) t := fun t ↦ fderiv_one_eq_deriv g t
  have ibp_half : ∀ h : 𝓢(ℝ, ℂ),
      ∫ t in Ioi (0 : ℝ),
        ((t : ℂ) * deriv (h : ℝ → ℂ) t + z * h t) * ((t : ℂ) ^ (z - 1)) = 0 := fun h ↦ by
    have hderiv : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun u : ℝ ↦ h u * ((u : ℂ) ^ z))
          (((t : ℂ) * deriv (h : ℝ → ℂ) t + z * h t) * ((t : ℂ) ^ (z - 1))) t := by
      intro t (ht : 0 < t)
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hd_pow : HasDerivAt (fun u : ℝ ↦ ((u : ℂ) ^ z)) (z * ((t : ℂ) ^ (z - 1))) t :=
        hasDerivAt_ofReal_cpow_const' ht z
      have hd_h : HasDerivAt (fun u : ℝ ↦ h u) (deriv (h : ℝ → ℂ) t) t :=
        h.differentiableAt.hasDerivAt
      convert hd_h.mul hd_pow using 1
      have hpow : (t : ℂ) ^ z = (t : ℂ) * (t : ℂ) ^ (z - 1) := by
        have h1 := (Complex.cpow_add 1 (z - 1) ht_ne).symm
        rw [Complex.cpow_one] at h1; rw [h1]; congr 1; ring
      rw [hpow]; ring
    have hcont0 : ContinuousWithinAt (fun u : ℝ ↦ h u * ((u : ℂ) ^ z)) (Ici 0) 0 := by
      have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
      rw [ContinuousWithinAt, show h 0 * ((0 : ℝ) : ℂ) ^ z = 0 by simp [Complex.zero_cpow hz_ne]]
      have h1 : Tendsto (fun u : ℝ ↦ h u) (𝓝[≥] 0) (𝓝 (h 0)) :=
        h.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun u : ℝ ↦ ((u : ℂ) ^ z)) (𝓝[≥] 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hev : (fun u : ℝ ↦ ‖((u : ℂ) ^ z)‖) =ᶠ[𝓝[≥] 0] fun u : ℝ ↦ u ^ z.re := by
          filter_upwards [self_mem_nhdsWithin] with u (hu : 0 ≤ u)
          rcases eq_or_lt_of_le hu with rfl | hpos
          · simp [Complex.zero_cpow hz_ne, Real.zero_rpow hz.ne']
          · exact Complex.norm_cpow_eq_rpow_re_of_pos hpos z
        rw [tendsto_congr' hev]
        have h0 : 𝓝 ((0 : ℝ) ^ z.re) = 𝓝 (0 : ℝ) := by rw [Real.zero_rpow hz.ne']
        exact ((Real.continuous_rpow_const hz.le).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).trans_eq h0
      simpa using h1.mul h2
    have htendInf : Tendsto (fun u : ℝ ↦ h u * ((u : ℂ) ^ z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let m : ℕ := ⌈z.re⌉₊ + 1
      have hm : z.re ≤ (m : ℝ) - 1 := by
        have : z.re ≤ ⌈z.re⌉₊ := Nat.le_ceil z.re
        push_cast [m]; linarith
      have hdom : ∀ᶠ u : ℝ in atTop,
          ‖h u * ((u : ℂ) ^ z)‖ ≤ SchwartzMap.seminorm ℝ m 0 h * u⁻¹ := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
        have hu0 : 0 < u := zero_lt_one.trans hu
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
        have hsem : u ^ m * ‖h u‖ ≤ SchwartzMap.seminorm ℝ m 0 h := by
          simpa [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hu0.le] using h.le_seminorm ℝ m 0 u
        have hrpow : u ^ z.re ≤ u ^ m * u⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_add hu0]
          exact Real.rpow_le_rpow_of_exponent_le hu.le (by linarith)
        calc ‖h u‖ * u ^ z.re ≤ ‖h u‖ * (u ^ m * u⁻¹) :=
              mul_le_mul_of_nonneg_left hrpow (norm_nonneg _)
          _ = (u ^ m * ‖h u‖) * u⁻¹ := by ring
          _ ≤ SchwartzMap.seminorm ℝ m 0 h * u⁻¹ :=
              mul_le_mul_of_nonneg_right hsem (inv_nonneg.mpr hu0.le)
      refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hdom ?_
      simpa using (tendsto_const_nhds (x := SchwartzMap.seminorm ℝ m 0 h)).mul
        tendsto_inv_atTop_zero
    have hint1 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) * deriv (h : ℝ → ℂ) t * ((t : ℂ) ^ (z - 1)))
        (Ioi 0) := by
      let th : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ))
        (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ) h)
      have hth : ∀ t : ℝ, th t = (t : ℂ) * deriv (h : ℝ → ℂ) t := fun t ↦ by
        have htg : (fun u : ℝ ↦ (u : ℂ)).HasTemperateGrowth :=
          Complex.ofRealCLM.hasTemperateGrowth
        rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul,
          show (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ) h) t = fderiv ℝ (h : ℝ → ℂ) t 1 from rfl,
          fderiv_one_eq_deriv]
      have hconv1 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • th t) (Ioi 0) :=
        schwartz_mellinConvergent th hz
      exact IntegrableOn.congr_fun hconv1
        (fun t _ ↦ by simp [hth t, smul_eq_mul, mul_comm, mul_left_comm]) measurableSet_Ioi
    have hint2 : IntegrableOn (fun t : ℝ ↦ z * h t * ((t : ℂ) ^ (z - 1))) (Ioi 0) := by
      have hconv2 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • h t) (Ioi 0) :=
        schwartz_mellinConvergent h hz
      exact IntegrableOn.congr_fun (hconv2.const_mul z)
        (fun t _ ↦ by simp [smul_eq_mul]; ring) measurableSet_Ioi
    have hint : IntegrableOn
        (fun t : ℝ ↦ ((t : ℂ) * deriv (h : ℝ → ℂ) t + z * h t) * ((t : ℂ) ^ (z - 1))) (Ioi 0) :=
      IntegrableOn.congr_fun (hint1.add hint2) (fun t _ ↦ by dsimp; ring) measurableSet_Ioi
    have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
    simpa [Complex.zero_cpow hz_ne] using
      integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hint htendInf
  let hneg : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ)) g
  have hneg_deriv : ∀ t : ℝ, deriv (hneg : ℝ → ℂ) t = -deriv (g : ℝ → ℂ) (-t) := fun t ↦ by
    have hg : HasDerivAt (g : ℝ → ℂ) (deriv (g : ℝ → ℂ) (-t)) (-t) :=
      (g.differentiableAt (x := -t)).hasDerivAt
    have hn : HasDerivAt (fun u : ℝ ↦ -u) (-1 : ℝ) t := (hasDerivAt_id' t).neg
    have h1 : HasDerivAt (fun u : ℝ ↦ g (-u)) (-deriv (g : ℝ → ℂ) (-t)) t := by
      simpa [Function.comp_def, smul_eq_mul] using hg.scomp t hn
    have heq : (hneg : ℝ → ℂ) = fun u : ℝ ↦ g (-u) := rfl
    rw [heq, h1.deriv]
  have htot := congrArg₂ (· + ·) (ibp_half g) (congrArg ((-1 : ℂ) ^ ε.val * ·) (ibp_half hneg))
  have htg : (fun u : ℝ ↦ (u : ℂ)).HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth
  simp only [mul_zero, add_zero] at htot
  have hint_g1 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * g t) (Ioi 0) := by
    simpa [MellinConvergent, smul_eq_mul] using schwartz_mellinConvergent g hz
  have hint_g2 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * ((-1 : ℂ) ^ ε.val * g (-t)))
      (Ioi 0) := by
    have hconv : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • hneg t) (Ioi 0) :=
      schwartz_mellinConvergent hneg hz
    exact IntegrableOn.congr_fun (hconv.const_mul ((-1 : ℂ) ^ ε.val))
      (fun t _ ↦ by simp [hneg, smul_eq_mul]; ring) measurableSet_Ioi
  have hint_d1 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * (-(t : ℂ) * g' t)) (Ioi 0) := by
    let g1 : 𝓢(ℝ, ℂ) := -SchwartzMap.smulLeftCLM ℂ (fun u : ℝ ↦ (u : ℂ)) g'
    have hconv : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • g1 t) (Ioi 0) :=
      schwartz_mellinConvergent g1 hz
    exact IntegrableOn.congr_fun hconv
      (fun t _ ↦ by
        simp [g1, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]) measurableSet_Ioi
  have hint_d2 : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * ((-1 : ℂ) ^ ε.val * (-((-t : ℝ) : ℂ) * g' (-t))))
      (Ioi 0) := by
    let g2 : 𝓢(ℝ, ℂ) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ))
        (-SchwartzMap.smulLeftCLM ℂ (fun u : ℝ ↦ (u : ℂ)) g')
    have hconv : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • g2 t) (Ioi 0) :=
      schwartz_mellinConvergent g2 hz
    exact IntegrableOn.congr_fun (hconv.const_mul ((-1 : ℂ) ^ ε.val))
      (fun t _ ↦ by
        simp [g2, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]; ring) measurableSet_Ioi
  have hrhs : ∀ t : ℝ,
      (-SchwartzMap.smulLeftCLM ℂ (fun u : ℝ ↦ (u : ℂ))
        (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ) g)) t = -(t : ℂ) * g' t := fun t ↦ by
    simp [g', SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]
  rw [realZetaIntegral_def, realZetaIntegral_def, ← integral_const_mul]
  simp_rw [hrhs]
  have h1 : (∫ t in Ioi (0 : ℝ),
      ((t : ℂ) * deriv (g : ℝ → ℂ) t + z * g t) * ((t : ℂ) ^ (z - 1))) =
      z * (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * g t) -
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * (-(t : ℂ) * g' t) := by
    rw [← integral_const_mul, ← integral_sub (hint_g1.const_mul z) hint_d1]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [hg'_apply]; ring
  have h2 : (-1 : ℂ) ^ ε.val * (∫ t in Ioi (0 : ℝ),
      ((t : ℂ) * deriv (hneg : ℝ → ℂ) t + z * hneg t) * ((t : ℂ) ^ (z - 1))) =
      z * (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * ((-1 : ℂ) ^ ε.val * g (-t))) -
        ∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (z - 1) * ((-1 : ℂ) ^ ε.val * (-((-t : ℝ) : ℂ) * g' (-t))) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hint_g2.const_mul z) hint_d2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [hneg_deriv, hg'_apply]; change (-1 : ℂ) ^ ε.val * _ = _; dsimp [hneg]; push_cast; ring
  have hlhs : (∫ a in Ioi (0 : ℝ), z * ((a : ℂ) ^ (z - 1) * (g a + (-1) ^ ε.val * g (-a)))) =
      z * (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * g t) +
        z * (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * ((-1 : ℂ) ^ ε.val * g (-t))) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_g1.const_mul z) (hint_g2.const_mul z)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring
  have hrhs_int : (∫ x in Ioi (0 : ℝ),
      (x : ℂ) ^ (z - 1) * (-(x : ℂ) * g' x + (-1 : ℂ) ^ ε.val * (-((-x : ℝ) : ℂ) * g' (-x)))) =
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * (-(t : ℂ) * g' t)) +
        ∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (z - 1) * ((-1 : ℂ) ^ ε.val * (-((-t : ℝ) : ℂ) * g' (-t))) := by
    rw [← integral_add hint_d1 hint_d2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring
  rw [hlhs, hrhs_int]
  rw [h1, h2] at htot
  linear_combination htot

private lemma complex_oneD_euler_ibp (g : 𝓢(ℂ, ℂ)) (k : ℤ) {z : ℂ} (hz : 0 < z.re) :
    z * complexZetaIntegral g k z =
      complexZetaIntegral
        ((-((1 / 2 : ℝ) : ℂ)) •
          (SchwartzMap.smulLeftCLM ℂ (fun w : ℂ ↦ (w.re : ℂ))
              (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℂ, ℂ) (1 : ℂ) g) +
            SchwartzMap.smulLeftCLM ℂ (fun w : ℂ ↦ (w.im : ℂ))
              (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℂ, ℂ) Complex.I g))) k z := by
  let Dg : 𝓢(ℂ, ℂ) :=
    (-((1 / 2 : ℝ) : ℂ)) •
      (SchwartzMap.smulLeftCLM ℂ (fun w : ℂ ↦ (w.re : ℂ))
          (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℂ, ℂ) (1 : ℂ) g) +
        SchwartzMap.smulLeftCLM ℂ (fun w : ℂ ↦ (w.im : ℂ))
          (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℂ, ℂ) Complex.I g))
  have hre_tg : (fun w : ℂ ↦ (w.re : ℂ)).HasTemperateGrowth :=
    (Complex.ofRealCLM.comp Complex.reCLM).hasTemperateGrowth
  have him_tg : (fun w : ℂ ↦ (w.im : ℂ)).HasTemperateGrowth :=
    (Complex.ofRealCLM.comp Complex.imCLM).hasTemperateGrowth
  have hDg_apply : ∀ w : ℂ, Dg w = (-(1 / 2 : ℂ)) * fderiv ℝ g w w := fun w ↦ by
    dsimp only [Dg]
    simp only [_root_.smul_apply, _root_.add_apply,
      SchwartzMap.smulLeftCLM_apply_apply hre_tg, SchwartzMap.smulLeftCLM_apply_apply him_tg,
      smul_eq_mul]
    change (-((1 / 2 : ℝ) : ℂ)) *
        ((w.re : ℂ) * fderiv ℝ (g : ℂ → ℂ) w 1 + (w.im : ℂ) * fderiv ℝ (g : ℂ → ℂ) w Complex.I) =
      (-(1 / 2 : ℂ)) * fderiv ℝ g w w
    have hlin : fderiv ℝ (g : ℂ → ℂ) w w =
        (w.re : ℂ) * fderiv ℝ (g : ℂ → ℂ) w 1 +
          (w.im : ℂ) * fderiv ℝ (g : ℂ → ℂ) w Complex.I := by
      have h1 : fderiv ℝ (g : ℂ → ℂ) w (w.re • (1 : ℂ) + w.im • Complex.I) =
          w.re • fderiv ℝ (g : ℂ → ℂ) w 1 + w.im • fderiv ℝ (g : ℂ → ℂ) w Complex.I := by
        rw [map_add, map_smul, map_smul]
      have hw' : w.re • (1 : ℂ) + w.im • Complex.I = w := by
        rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
      rw [hw'] at h1
      simpa [Complex.real_smul] using h1
    rw [hlin]; push_cast; ring
  let havg : 𝓢(ℝ, ℂ) := complexAngularAvg g k
  have havg_deriv : ∀ r : ℝ,
      deriv (havg : ℝ → ℂ) r =
        ∫ θ in (-Real.pi)..Real.pi,
          fderiv ℝ g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := fun r ↦ by
    have hcontF : ∀ u : ℝ, Continuous fun θ : ℝ ↦
        g ((u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := fun u ↦
      (g.continuous.comp (continuous_const.mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
    have hcontF' : Continuous fun θ : ℝ ↦
        fderiv ℝ g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) :=
      ((((g.smooth ⊤).continuous_fderiv (by simp)).comp
        (continuous_const.mul
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).clm_apply
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
    have h1 := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
      (μ := volume) (a := -Real.pi) (b := Real.pi) (x₀ := r)
      (F := fun u θ ↦ g ((u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
      (F' := fun u θ ↦ fderiv ℝ g ((u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
      (bound := fun _ ↦ SchwartzMap.seminorm ℝ 0 1 g)
      (s := univ) univ_mem
      (.of_forall fun u ↦ (hcontF u).aestronglyMeasurable)
      ((hcontF r).intervalIntegrable _ _)
      hcontF'.aestronglyMeasurable
      (.of_forall fun θ _ u _ ↦ by
        rw [norm_mul, show (k : ℂ) * (θ : ℂ) * Complex.I = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hle := g.le_seminorm ℝ 0 1 ((u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        rw [pow_zero, one_mul, norm_iteratedFDeriv_one] at hle
        exact ((fderiv ℝ g _).le_opNorm _).trans (by
          rw [Complex.norm_exp_ofReal_mul_I, mul_one]; exact hle))
      intervalIntegrable_const
      (.of_forall fun θ _ u _ ↦ by
        have hdγ : HasDerivAt (fun v : ℝ ↦ (v : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (Complex.exp ((θ : ℂ) * Complex.I)) u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const
            (Complex.exp ((θ : ℂ) * Complex.I))
        have hcomp : HasDerivAt
            (fun v : ℝ ↦ g ((v : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            (fderiv ℝ (g : ℂ → ℂ) ((u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
              (Complex.exp ((θ : ℂ) * Complex.I))) u :=
          (g.hasFDerivAt ((u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).comp_hasDerivAt u hdγ
        exact hcomp.mul_const (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)))
    have heq : (havg : ℝ → ℂ) = fun x : ℝ ↦
        ∫ θ in (-Real.pi)..Real.pi,
          g ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) :=
      funext fun x ↦ complexAngularAvg_apply g k x
    rw [heq]
    exact h1.2.deriv
  have havg_Dg : complexAngularAvg Dg k =
      (-((1 / 2 : ℝ) : ℂ)) •
        SchwartzMap.smulLeftCLM ℂ (fun r : ℝ ↦ (r : ℂ))
          (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ) havg) := by
    ext r
    have htg : (fun u : ℝ ↦ (u : ℂ)).HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth
    simp only [_root_.smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg,
      smul_eq_mul, complexAngularAvg_apply]
    have hd_eq : (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ) havg) r = deriv (havg : ℝ → ℂ) r :=
      fderiv_one_eq_deriv havg r
    rw [hd_eq, havg_deriv r, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hDg_apply]
    have hlin : fderiv ℝ g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (r : ℂ) * fderiv ℝ g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Complex.exp ((θ : ℂ) * Complex.I)) := by
      have h1 := (fderiv ℝ g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).map_smul r
        (Complex.exp ((θ : ℂ) * Complex.I))
      rw [Complex.real_smul] at h1
      simpa [Complex.real_smul] using h1
    rw [hlin]; push_cast; ring
  have h2z : 0 < (2 * z).re := by simp [hz]
  rw [complexZetaIntegral_eq_mellin_angularAvg g k hz,
    complexZetaIntegral_eq_mellin_angularAvg Dg k hz, havg_Dg]
  have hmellin_ibp : (2 * z) * mellin (havg : ℝ → ℂ) (2 * z) =
      -mellin (SchwartzMap.smulLeftCLM ℂ (fun r : ℝ ↦ (r : ℂ))
        (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ) havg) : ℝ → ℂ) (2 * z) := by
    let h' : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun r : ℝ ↦ (r : ℂ))
      (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ) havg)
    have hderiv_all : ∀ r ∈ Ioi (0 : ℝ),
        HasDerivAt (fun u : ℝ ↦ havg u * ((u : ℂ) ^ (2 * z)))
          ((r : ℂ) ^ (2 * z - 1) * ((2 * z) * havg r + h' r)) r := fun r (hr : 0 < r) ↦ by
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hd_pow : HasDerivAt (fun u : ℝ ↦ ((u : ℂ) ^ (2 * z)))
          ((2 * z) * ((r : ℂ) ^ (2 * z - 1))) r :=
        hasDerivAt_ofReal_cpow_const' hr (2 * z)
      have hd_h : HasDerivAt (fun u : ℝ ↦ havg u) (deriv (havg : ℝ → ℂ) r) r :=
        havg.differentiableAt.hasDerivAt
      convert hd_h.mul hd_pow using 1
      have hpow : (r : ℂ) ^ (2 * z) = (r : ℂ) * (r : ℂ) ^ (2 * z - 1) := by
        have h1 := (Complex.cpow_add 1 (2 * z - 1) hr_ne).symm
        rw [Complex.cpow_one] at h1; rw [h1]; congr 1; ring
      have htg : (fun u : ℝ ↦ (u : ℂ)).HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth
      have hh' : h' r = (r : ℂ) * deriv (havg : ℝ → ℂ) r := by
        simp only [h', SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul,
          show (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ) havg) r =
            fderiv ℝ (havg : ℝ → ℂ) r 1 from rfl, fderiv_one_eq_deriv]
      rw [hh', hpow]; ring
    have hcont0 : ContinuousWithinAt (fun u : ℝ ↦ havg u * ((u : ℂ) ^ (2 * z))) (Ici 0) 0 := by
      have h2z_ne : 2 * z ≠ 0 := fun h0 ↦ by simp [h0] at h2z
      have h2z' : 2 * z.re ≠ 0 := by simpa using h2z.ne'
      rw [ContinuousWithinAt, show havg 0 * ((0 : ℝ) : ℂ) ^ (2 * z) = 0 by
        simp [Complex.zero_cpow h2z_ne]]
      have h1 : Tendsto (fun u : ℝ ↦ havg u) (𝓝[≥] 0) (𝓝 (havg 0)) :=
        havg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun u : ℝ ↦ ((u : ℂ) ^ (2 * z))) (𝓝[≥] 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hev : (fun u : ℝ ↦ ‖((u : ℂ) ^ (2 * z))‖) =ᶠ[𝓝[≥] 0] fun u : ℝ ↦ u ^ (2 * z).re := by
          filter_upwards [self_mem_nhdsWithin] with u (hu : 0 ≤ u)
          rcases eq_or_lt_of_le hu with rfl | hpos
          · simp [Complex.zero_cpow h2z_ne, Real.zero_rpow h2z']
          · exact Complex.norm_cpow_eq_rpow_re_of_pos hpos (2 * z)
        rw [tendsto_congr' hev]
        have h0 : 𝓝 ((0 : ℝ) ^ (2 * z).re) = 𝓝 (0 : ℝ) := by
          rw [Real.zero_rpow (by simp [h2z'])]
        exact ((Real.continuous_rpow_const h2z.le).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).trans_eq h0
      simpa using h1.mul h2
    have htendInf : Tendsto (fun u : ℝ ↦ havg u * ((u : ℂ) ^ (2 * z))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let m : ℕ := ⌈(2 * z).re⌉₊ + 1
      have hm : (2 * z).re ≤ (m : ℝ) - 1 := by
        have : (2 * z).re ≤ ⌈(2 * z).re⌉₊ := Nat.le_ceil _
        push_cast [m]; linarith
      have hdom : ∀ᶠ u : ℝ in atTop,
          ‖havg u * ((u : ℂ) ^ (2 * z))‖ ≤ SchwartzMap.seminorm ℝ m 0 havg * u⁻¹ := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
        have hu0 : 0 < u := zero_lt_one.trans hu
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
        have hsem : u ^ m * ‖havg u‖ ≤ SchwartzMap.seminorm ℝ m 0 havg := by
          simpa [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hu0.le] using
            havg.le_seminorm ℝ m 0 u
        have hrpow : u ^ (2 * z).re ≤ u ^ m * u⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_add hu0]
          exact Real.rpow_le_rpow_of_exponent_le hu.le (by linarith)
        calc ‖havg u‖ * u ^ (2 * z).re ≤ ‖havg u‖ * (u ^ m * u⁻¹) :=
              mul_le_mul_of_nonneg_left hrpow (norm_nonneg _)
          _ = (u ^ m * ‖havg u‖) * u⁻¹ := by ring
          _ ≤ SchwartzMap.seminorm ℝ m 0 havg * u⁻¹ :=
              mul_le_mul_of_nonneg_right hsem (inv_nonneg.mpr hu0.le)
      refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hdom ?_
      simpa using (tendsto_const_nhds (x := SchwartzMap.seminorm ℝ m 0 havg)).mul
        tendsto_inv_atTop_zero
    have hint_all : IntegrableOn (fun r : ℝ ↦ (r : ℂ) ^ (2 * z - 1) * ((2 * z) * havg r + h' r))
        (Ioi 0) := by
      have hconv1 : IntegrableOn (fun r : ℝ ↦ (r : ℂ) ^ (2 * z - 1) • havg r) (Ioi 0) :=
        schwartz_mellinConvergent havg h2z
      have hconv2 : IntegrableOn (fun r : ℝ ↦ (r : ℂ) ^ (2 * z - 1) • h' r) (Ioi 0) :=
        schwartz_mellinConvergent h' h2z
      exact IntegrableOn.congr_fun ((hconv1.const_mul (2 * z)).add hconv2)
        (fun r _ ↦ by dsimp only [Pi.add_apply]; rw [smul_eq_mul, smul_eq_mul]; ring)
        measurableSet_Ioi
    have h2z_ne : 2 * z ≠ 0 := fun h0 ↦ by simp [h0] at h2z
    have hibp0 : (∫ r in Ioi (0 : ℝ),
        (r : ℂ) ^ (2 * z - 1) * ((2 * z) * havg r + h' r)) = 0 := by
      simpa [Complex.zero_cpow h2z_ne] using
        integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv_all hint_all htendInf
    unfold mellin
    have hlin :
        (2 * z) * (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (2 * z - 1) • havg r) +
        (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (2 * z - 1) • h' r) = 0 := by
      rw [← integral_const_mul,
        ← integral_add ((schwartz_mellinConvergent havg h2z).const_mul (2 * z))
          (schwartz_mellinConvergent h' h2z)]
      refine (setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_).trans hibp0
      simp only [smul_eq_mul]; ring
    linear_combination hlin
  have hmellin_smul : mellin
      (((-((1 / 2 : ℝ) : ℂ)) •
        SchwartzMap.smulLeftCLM ℂ (fun r : ℝ ↦ (r : ℂ))
          (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ) havg) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (2 * z) =
      (-((1 / 2 : ℝ) : ℂ)) * mellin (SchwartzMap.smulLeftCLM ℂ (fun r : ℝ ↦ (r : ℂ))
        (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ) havg) : ℝ → ℂ) (2 * z) := by
    rw [mellin, mellin, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    simp only [_root_.smul_apply, smul_eq_mul]; ring
  rw [hmellin_smul]
  push_cast at hmellin_ibp ⊢
  linear_combination ((Real.pi : ℂ)⁻¹) * hmellin_ibp

/-- **Archimedean Euler differential operator**: for any unitary `S`-local character `χ`, there
exists a continuous `ℂ`-linear operator `D : ArchSLocalTestFn F →L[ℂ] ArchSLocalTestFn F`
satisfying `s * archProductZeta χ φ s = archProductZeta χ (D φ) s` on `{s | 0 < s.re}`. -/
theorem exists_eulerOp_archProductZeta (χ : SLocalUnitaryChar F S_f) :
    ∃ D : ArchSLocalTestFn F →L[ℂ] ArchSLocalTestFn F,
      ∀ (φ : ArchSLocalTestFn F) {s : ℂ}, 0 < s.re →
        s * archProductZeta χ φ s = archProductZeta χ (D φ) s := by
  by_cases hR : Nonempty {w : InfinitePlace F // w.IsReal}
  · obtain ⟨w₀⟩ := hR
    let coordR : mixedSpace F →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp ((ContinuousLinearMap.proj w₀).comp (ContinuousLinearMap.fst ℝ _ _))
    let v₀ : mixedSpace F := (Pi.single w₀ 1, 0)
    let D₀ : ArchSLocalTestFn F →L[ℂ] ArchSLocalTestFn F :=
      -(SchwartzMap.smulLeftCLM ℂ (fun x : mixedSpace F ↦ (x.1 w₀ : ℂ))).comp
        (LineDeriv.lineDerivOpCLM ℂ (ArchSLocalTestFn F) v₀)
    let D : ArchSLocalTestFn F →L[ℂ] ArchSLocalTestFn F :=
      D₀ - (Complex.I * (χ.realImagShift w₀ : ℂ)) • ContinuousLinearMap.id ℂ (ArchSLocalTestFn F)
    refine ⟨D, fun φ s hs ↦ ?_⟩
    have hD_apply : D φ = D₀ φ - (Complex.I * (χ.realImagShift w₀ : ℂ)) • φ := rfl
    have hshift : (s + (χ.realImagShift w₀ : ℂ) * I) * archProductZeta χ φ s =
        archProductZeta χ (D₀ φ) s := by
      let p : {w : InfinitePlace F // w.IsReal} → Prop := fun w ↦ w = w₀
      let uR : Unique {w // p w} := ⟨⟨⟨w₀, rfl⟩⟩, fun ⟨_, hw⟩ ↦ Subtype.ext hw⟩
      let splitPair : Σ' (e : ({w : InfinitePlace F // w.IsReal} → ℝ) ≃ᵐ
          ℝ × ({w : {w : InfinitePlace F // w.IsReal} // ¬p w} → ℝ)),
          MeasurePreserving e volume (volume.prod volume) := by
        let _ : Unique {w // p w} := uR
        refine ⟨(MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) p).trans
          ((MeasurableEquiv.piUnique (fun _ : {w // p w} ↦ ℝ)).prodCongr
            (MeasurableEquiv.refl _)), ?_⟩
        have h1 := volume_preserving_piEquivPiSubtypeProd
          (fun _ : {w : InfinitePlace F // w.IsReal} ↦ ℝ) p
        rw [Measure.volume_eq_prod,
          Subsingleton.elim (Subtype.fintype p) (Fintype.subtypeEq w₀)] at h1
        exact h1.trans (MeasurePreserving.prod
          (volume_preserving_piUnique (fun _ : {w // p w} ↦ ℝ))
          (MeasurePreserving.id volume))
      let eSplit := splitPair.1
      have heSplit_mp : MeasurePreserving eSplit volume (volume.prod volume) := splitPair.2
      let insR : ℝ → ({w : {w : InfinitePlace F // w.IsReal} // ¬p w} → ℝ) →
          {w : InfinitePlace F // w.IsReal} → ℝ := fun t y ↦ eSplit.symm (t, y)
      have hinsR_self : ∀ t y, insR t y w₀ = t := fun t y ↦ by
        have h := congrArg Prod.fst (eSplit.apply_symm_apply (t, y))
        dsimp only [insR, eSplit] at h ⊢
        exact h
      have hinsR_ne : ∀ t y (w : {w : InfinitePlace F // w.IsReal}) (hw : w ≠ w₀),
          insR t y w = y ⟨w, hw⟩ := fun t y w hw ↦ by
        have h := congrFun (congrArg Prod.snd (eSplit.apply_symm_apply (t, y))) ⟨w, hw⟩
        dsimp only [insR, eSplit] at h ⊢
        exact h
      let restWeight (y : {w : {w : InfinitePlace F // w.IsReal} // ¬p w} → ℝ)
          (zC : {w : InfinitePlace F // w.IsComplex} → ℂ) : ℂ :=
        (∏ w : {w : {w : InfinitePlace F // w.IsReal} // ¬p w},
            archZetaRealWeight χ w.1 s (y w)) *
          ∏ w : {w : InfinitePlace F // w.IsComplex}, archZetaComplexWeight χ w s (zC w)
      have hfactor_w : ∀ t y zC,
          archZetaWeight χ s (insR t y, zC) =
            archZetaRealWeight χ w₀ s t * restWeight y zC := fun t y zC ↦ by
        rw [archZetaWeight_def, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)]
        dsimp only [restWeight]
        have hprod_ne : (∏ w ∈ Finset.univ.erase w₀, archZetaRealWeight χ w s (insR t y w)) =
            ∏ w : {w : {w : InfinitePlace F // w.IsReal} // ¬p w},
              archZetaRealWeight χ w.1 s (y w) := by
          refine Finset.prod_bij (fun w hw ↦ ⟨w, (Finset.mem_erase.mp hw).1⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
            (fun w _ ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩, rfl⟩)
            (fun w hw ↦ by rw [hinsR_ne t y w (Finset.mem_erase.mp hw).1])
        rw [hinsR_self, hprod_ne]; ring
      let basePt (y : {w : {w : InfinitePlace F // w.IsReal} // ¬p w} → ℝ)
          (zC : {w : InfinitePlace F // w.IsComplex} → ℂ) : mixedSpace F := (insR 0 y, zC)
      have hins_aff : ∀ t y zC, (insR t y, zC) = basePt y zC + t • v₀ := fun t y zC ↦ by
        ext w
        · simp only [Prod.fst_add, Prod.smul_fst, basePt, v₀, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          by_cases hw : w = w₀
          · subst hw; simp [hinsR_self]
          · simp [hinsR_ne, hw]
        · simp [basePt, v₀]
      let sliceCLM : ℝ →L[ℝ] mixedSpace F :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight v₀
      let sliceOf (ψ : ArchSLocalTestFn F)
          (y : {w : {w : InfinitePlace F // w.IsReal} // ¬p w} → ℝ)
          (zC : {w : InfinitePlace F // w.IsComplex} → ℂ) : 𝓢(ℝ, ℂ) :=
        SchwartzMap.compCLM ℂ
          (g := fun t : ℝ ↦ basePt y zC + t • v₀)
          ((Function.HasTemperateGrowth.const (basePt y zC)).add sliceCLM.hasTemperateGrowth)
          ⟨1, 1 + ‖basePt y zC‖, fun t ↦ by
            have hv₀ : ‖v₀‖ = 1 := by
              dsimp only [v₀]
              rw [Prod.norm_def, Pi.norm_single, norm_zero, norm_one, max_eq_left zero_le_one]
            have ht_norm : ‖t‖ = ‖t • v₀‖ := by rw [_root_.norm_smul, hv₀, mul_one]
            have htri : ‖t • v₀‖ ≤ ‖basePt y zC + t • v₀‖ + ‖basePt y zC‖ := by
              simpa [add_sub_cancel_left] using norm_sub_le (basePt y zC + t • v₀) (basePt y zC)
            rw [pow_one, ht_norm]
            nlinarith [norm_nonneg (basePt y zC), norm_nonneg (basePt y zC + t • v₀)]⟩ ψ
      have hslice_apply : ∀ ψ y zC t, sliceOf ψ y zC t = ψ (insR t y, zC) := fun ψ y zC t ↦ by
        dsimp only [sliceOf]
        rw [SchwartzMap.compCLM_apply]
        exact congrArg ψ (hins_aff t y zC).symm
      have hslice_D : ∀ y zC,
          sliceOf (D₀ φ) y zC =
            -SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ))
              (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ) (sliceOf φ y zC)) := fun y zC ↦ by
        ext t
        have htg1 : (fun u : ℝ ↦ (u : ℂ)).HasTemperateGrowth :=
          Complex.ofRealCLM.hasTemperateGrowth
        have htg2 : (fun x : mixedSpace F ↦ (x.1 w₀ : ℂ)).HasTemperateGrowth :=
          coordR.hasTemperateGrowth
        rw [hslice_apply]
        dsimp only [D₀]
        change -(SchwartzMap.smulLeftCLM ℂ (fun x : mixedSpace F ↦ (x.1 w₀ : ℂ))
            (LineDeriv.lineDerivOpCLM ℂ (ArchSLocalTestFn F) v₀ φ) (insR t y, zC)) =
          -(SchwartzMap.smulLeftCLM ℂ (fun u : ℝ ↦ (u : ℂ))
            (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ) (sliceOf φ y zC)) t)
        simp only [SchwartzMap.smulLeftCLM_apply_apply htg1,
          SchwartzMap.smulLeftCLM_apply_apply htg2, hinsR_self]
        change -((t : ℂ) * fderiv ℝ φ (insR t y, zC) v₀) =
          -((t : ℂ) * fderiv ℝ (sliceOf φ y zC) t 1)
        congr 2
        have hd1 : HasDerivAt (fun u : ℝ ↦ φ (basePt y zC + u • v₀))
            (fderiv ℝ φ (basePt y zC + t • v₀) v₀) t := by
          have hline : HasDerivAt (fun u : ℝ ↦ basePt y zC + u • v₀) v₀ t := by
            simpa using ((hasDerivAt_id' t).smul_const v₀).const_add (basePt y zC)
          exact (φ.hasFDerivAt _).comp_hasDerivAt t hline
        have hfn : (sliceOf φ y zC : ℝ → ℂ) = fun u : ℝ ↦ φ (basePt y zC + u • v₀) := by
          ext u
          dsimp only [sliceOf]
          rw [SchwartzMap.compCLM_apply]
          rfl
        have hd2 : HasDerivAt (fun u : ℝ ↦ φ (basePt y zC + u • v₀))
            (fderiv ℝ (sliceOf φ y zC) t 1) t := by
          rw [← hfn]
          simpa using (sliceOf φ y zC).hasDerivAt t
        rw [← hins_aff] at hd1
        exact hd1.unique hd2
      have hsplit_int : ∀ ψ : ArchSLocalTestFn F,
          (∫ x : mixedSpace F, ψ x * archZetaWeight χ s x) =
            ∫ p_yz : ({w : {w : InfinitePlace F // w.IsReal} // ¬p w} → ℝ) ×
                ({w : InfinitePlace F // w.IsComplex} → ℂ),
              restWeight p_yz.1 p_yz.2 *
                realZetaIntegral (sliceOf ψ p_yz.1 p_yz.2) (χ.realParity w₀)
                  (s + (χ.realImagShift w₀ : ℂ) * I) := fun ψ ↦ by
        have hint_full : Integrable (fun x : mixedSpace F ↦ ψ x * archZetaWeight χ s x) :=
          integrable_archZetaIntegrand χ ψ hs
        let eAll : mixedSpace F ≃ᵐ
            (({w : {w : InfinitePlace F // w.IsReal} // ¬p w} → ℝ) ×
              ({w : InfinitePlace F // w.IsComplex} → ℂ)) × ℝ :=
          ((((eSplit.trans MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl _)).trans
            (MeasurableEquiv.prodAssoc)).trans
            ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)).trans
            (MeasurableEquiv.prodAssoc).symm
        have heAll_mp : MeasurePreserving eAll volume ((volume.prod volume).prod volume) :=
          ((((heSplit_mp.trans Measure.measurePreserving_swap).prod
            (MeasurePreserving.id volume)).trans
            (MeasureTheory.measurePreserving_prodAssoc volume volume volume)).trans
            ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap)).trans
            (MeasureTheory.measurePreserving_prodAssoc volume volume volume).symm
        rw [← heAll_mp.symm.integral_comp' (fun x ↦ ψ x * archZetaWeight χ s x)]
        have hint_q : Integrable
            (fun q : (({w : {w : InfinitePlace F // w.IsReal} // ¬p w} → ℝ) ×
                ({w : InfinitePlace F // w.IsComplex} → ℂ)) × ℝ ↦
              ψ (eAll.symm q) * archZetaWeight χ s (eAll.symm q))
            ((volume.prod volume).prod volume) :=
          (heAll_mp.symm.integrable_comp_emb eAll.symm.measurableEmbedding).2 hint_full
        rw [Measure.volume_eq_prod, integral_prod _ hint_q]
        refine integral_congr_ae (.of_forall fun p_yz ↦ ?_)
        have heq_symm : ∀ t : ℝ, eAll.symm (p_yz, t) = (insR t p_yz.1, p_yz.2) :=
          fun _ ↦ rfl
        simp_rw [heq_symm, hfactor_w, ← hslice_apply]
        rw [realZetaIntegral_eq_full_integral _ _ (by simp [hs]), ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [archZetaRealWeight_def]; ring
      rw [archProductZeta_def, archProductZeta_def, mul_left_comm,
        hsplit_int φ, hsplit_int (D₀ φ), ← integral_const_mul]
      congr 1
      simp_rw [hslice_D]
      refine integral_congr_ae (.of_forall fun p_yz ↦ ?_)
      dsimp only
      rw [← real_oneD_euler_ibp (sliceOf φ p_yz.1 p_yz.2) (χ.realParity w₀) (by simp [hs])]
      ring
    have hD_int : archProductZeta χ (D φ) s =
        archProductZeta χ (D₀ φ) s -
          (Complex.I * (χ.realImagShift w₀ : ℂ)) * archProductZeta χ φ s := by
      rw [hD_apply, sub_eq_add_neg, archProductZeta_add χ _ _ hs, ← neg_smul,
        archProductZeta_smul]
      ring
    rw [hD_int, ← hshift]; ring
  · have hC : Nonempty {w : InfinitePlace F // w.IsComplex} := by
      obtain ⟨w⟩ := nonempty_infinitePlace_local (F := F)
      rcases InfinitePlace.isReal_or_isComplex w with hr | hc
      · exact False.elim (hR ⟨⟨w, hr⟩⟩)
      · exact ⟨⟨w, hc⟩⟩
    obtain ⟨w₀⟩ := hC
    let coordRe : mixedSpace F →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (Complex.reCLM.comp
        ((ContinuousLinearMap.proj w₀).comp (ContinuousLinearMap.snd ℝ _ _)))
    let coordIm : mixedSpace F →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (Complex.imCLM.comp
        ((ContinuousLinearMap.proj w₀).comp (ContinuousLinearMap.snd ℝ _ _)))
    let v₁ : mixedSpace F := (0, Pi.single w₀ 1)
    let vI : mixedSpace F := (0, Pi.single w₀ Complex.I)
    let D₀ : ArchSLocalTestFn F →L[ℂ] ArchSLocalTestFn F :=
      (-((1 / 2 : ℝ) : ℂ)) •
        ((SchwartzMap.smulLeftCLM ℂ (fun x : mixedSpace F ↦ ((x.2 w₀).re : ℂ))).comp
            (LineDeriv.lineDerivOpCLM ℂ (ArchSLocalTestFn F) v₁) +
          (SchwartzMap.smulLeftCLM ℂ (fun x : mixedSpace F ↦ ((x.2 w₀).im : ℂ))).comp
            (LineDeriv.lineDerivOpCLM ℂ (ArchSLocalTestFn F) vI))
    let D : ArchSLocalTestFn F →L[ℂ] ArchSLocalTestFn F :=
      D₀ - (Complex.I * (χ.complexImagShift w₀ : ℂ)) • ContinuousLinearMap.id ℂ (ArchSLocalTestFn F)
    refine ⟨D, fun φ s hs ↦ ?_⟩
    have hD_apply : D φ = D₀ φ - (Complex.I * (χ.complexImagShift w₀ : ℂ)) • φ := rfl
    have hshift : (s + (χ.complexImagShift w₀ : ℂ) * I) * archProductZeta χ φ s =
        archProductZeta χ (D₀ φ) s := by
      let p : {w : InfinitePlace F // w.IsComplex} → Prop := fun w ↦ w = w₀
      let u : Unique {w // p w} := ⟨⟨⟨w₀, rfl⟩⟩, fun ⟨_, hw⟩ ↦ Subtype.ext hw⟩
      let splitPair : Σ' (e : ({w : InfinitePlace F // w.IsComplex} → ℂ) ≃ᵐ
          ℂ × ({w : {w : InfinitePlace F // w.IsComplex} // ¬p w} → ℂ)),
          MeasurePreserving e volume (volume.prod volume) := by
        let _ : Unique {w // p w} := u
        refine ⟨(MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℂ) p).trans
          ((MeasurableEquiv.piUnique (fun _ : {w // p w} ↦ ℂ)).prodCongr
            (MeasurableEquiv.refl _)), ?_⟩
        have h1 := volume_preserving_piEquivPiSubtypeProd
          (fun _ : {w : InfinitePlace F // w.IsComplex} ↦ ℂ) p
        rw [Measure.volume_eq_prod,
          Subsingleton.elim (Subtype.fintype p) (Fintype.subtypeEq w₀)] at h1
        exact h1.trans (MeasurePreserving.prod
          (volume_preserving_piUnique (fun _ : {w // p w} ↦ ℂ))
          (MeasurePreserving.id volume))
      let eSplit := splitPair.1
      have heSplit_mp : MeasurePreserving eSplit volume (volume.prod volume) := splitPair.2
      let insC : ℂ → ({w : {w : InfinitePlace F // w.IsComplex} // ¬p w} → ℂ) →
          {w : InfinitePlace F // w.IsComplex} → ℂ := fun z y ↦ eSplit.symm (z, y)
      have hinsC_self : ∀ z y, insC z y w₀ = z := fun z y ↦ by
        have h := congrArg Prod.fst (eSplit.apply_symm_apply (z, y))
        dsimp only [insC, eSplit] at h ⊢
        exact h
      have hinsC_ne : ∀ z y (w : {w : InfinitePlace F // w.IsComplex}) (hw : w ≠ w₀),
          insC z y w = y ⟨w, hw⟩ := fun z y w hw ↦ by
        have h := congrFun (congrArg Prod.snd (eSplit.apply_symm_apply (z, y))) ⟨w, hw⟩
        dsimp only [insC, eSplit] at h ⊢
        exact h
      let restWeight (xR : {w : InfinitePlace F // w.IsReal} → ℝ)
          (y : {w : {w : InfinitePlace F // w.IsComplex} // ¬p w} → ℂ) : ℂ :=
        (∏ w : {w : InfinitePlace F // w.IsReal}, archZetaRealWeight χ w s (xR w)) *
          ∏ w : {w : {w : InfinitePlace F // w.IsComplex} // ¬p w},
            archZetaComplexWeight χ w.1 s (y w)
      have hfactor_w : ∀ z xR y,
          archZetaWeight χ s (xR, insC z y) =
            archZetaComplexWeight χ w₀ s z * restWeight xR y := fun z xR y ↦ by
        rw [archZetaWeight_def, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)]
        dsimp only [restWeight]
        have hprod_ne : (∏ w ∈ Finset.univ.erase w₀, archZetaComplexWeight χ w s (insC z y w)) =
            ∏ w : {w : {w : InfinitePlace F // w.IsComplex} // ¬p w},
              archZetaComplexWeight χ w.1 s (y w) := by
          refine Finset.prod_bij (fun w hw ↦ ⟨w, (Finset.mem_erase.mp hw).1⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
            (fun w _ ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩, rfl⟩)
            (fun w hw ↦ by rw [hinsC_ne z y w (Finset.mem_erase.mp hw).1])
        rw [hinsC_self, hprod_ne]; ring
      let basePt (xR : {w : InfinitePlace F // w.IsReal} → ℝ)
          (y : {w : {w : InfinitePlace F // w.IsComplex} // ¬p w} → ℂ) : mixedSpace F :=
        (xR, insC 0 y)
      let embedC : ℂ →L[ℝ] mixedSpace F :=
        (0 : ℂ →L[ℝ] ({w : InfinitePlace F // w.IsReal} → ℝ)).prod
          (ContinuousLinearMap.smulRight Complex.reCLM (Pi.single w₀ (1 : ℂ)) +
            ContinuousLinearMap.smulRight Complex.imCLM (Pi.single w₀ Complex.I))
      have hembedC_apply : ∀ z : ℂ, embedC z = (0, Pi.single w₀ z) := fun z ↦ by
        ext w
        · simp [embedC]
        · by_cases hw : w = w₀
          · subst hw
            simp only [embedC, ContinuousLinearMap.prod_apply, add_apply,
              ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply,
              Pi.single_eq_same]
            change Complex.reCLM z • (1 : ℂ) + Complex.imCLM z • Complex.I = z
            simp only [Complex.real_smul, mul_one]
            exact Complex.re_add_im z
          · simp [embedC, hw]
      have hins_aff : ∀ z xR y, (xR, insC z y) = basePt xR y + embedC z := fun z xR y ↦ by
        rw [hembedC_apply]
        ext w
        · simp [basePt]
        · simp only [Prod.snd_add, basePt, Pi.add_apply]
          by_cases hw : w = w₀
          · subst hw; simp [hinsC_self]
          · simp [hinsC_ne, hw]
      let sliceOf (ψ : ArchSLocalTestFn F)
          (xR : {w : InfinitePlace F // w.IsReal} → ℝ)
          (y : {w : {w : InfinitePlace F // w.IsComplex} // ¬p w} → ℂ) : 𝓢(ℂ, ℂ) :=
        SchwartzMap.compCLM ℂ
          (g := fun z : ℂ ↦ basePt xR y + embedC z)
          ((Function.HasTemperateGrowth.const (basePt xR y)).add embedC.hasTemperateGrowth)
          ⟨1, 1 + ‖basePt xR y‖, fun z ↦ by
            have hz_norm : ‖z‖ = ‖embedC z‖ := by
              rw [hembedC_apply, Prod.norm_def, norm_zero, Pi.norm_single,
                max_eq_right (norm_nonneg z)]
            have htri : ‖embedC z‖ ≤ ‖basePt xR y + embedC z‖ + ‖basePt xR y‖ := by
              simpa [add_sub_cancel_left] using norm_sub_le (basePt xR y + embedC z) (basePt xR y)
            rw [pow_one, hz_norm]
            nlinarith [norm_nonneg (basePt xR y), norm_nonneg (basePt xR y + embedC z)]⟩ ψ
      have hslice_apply : ∀ ψ xR y z, sliceOf ψ xR y z = ψ (xR, insC z y) := fun ψ xR y z ↦ by
        dsimp only [sliceOf]
        rw [SchwartzMap.compCLM_apply]
        exact congrArg ψ (hins_aff z xR y).symm
      let Dg (g : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) :=
        (-((1 / 2 : ℝ) : ℂ)) •
          (SchwartzMap.smulLeftCLM ℂ (fun w : ℂ ↦ (w.re : ℂ))
              (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℂ, ℂ) (1 : ℂ) g) +
            SchwartzMap.smulLeftCLM ℂ (fun w : ℂ ↦ (w.im : ℂ))
              (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℂ, ℂ) Complex.I g))
      have hslice_D : ∀ xR y, sliceOf (D₀ φ) xR y = Dg (sliceOf φ xR y) := fun xR y ↦ by
        ext z
        have hre1 : (fun w : ℂ ↦ (w.re : ℂ)).HasTemperateGrowth :=
          (Complex.ofRealCLM.comp Complex.reCLM).hasTemperateGrowth
        have him1 : (fun w : ℂ ↦ (w.im : ℂ)).HasTemperateGrowth :=
          (Complex.ofRealCLM.comp Complex.imCLM).hasTemperateGrowth
        have hre2 : (fun x : mixedSpace F ↦ ((x.2 w₀).re : ℂ)).HasTemperateGrowth :=
          coordRe.hasTemperateGrowth
        have him2 : (fun x : mixedSpace F ↦ ((x.2 w₀).im : ℂ)).HasTemperateGrowth :=
          coordIm.hasTemperateGrowth
        rw [hslice_apply]
        dsimp only [D₀, Dg]
        simp only [_root_.smul_apply, add_apply, ContinuousLinearMap.comp_apply,
          SchwartzMap.smulLeftCLM_apply_apply hre1, SchwartzMap.smulLeftCLM_apply_apply him1,
          SchwartzMap.smulLeftCLM_apply_apply hre2, SchwartzMap.smulLeftCLM_apply_apply him2,
          smul_eq_mul, hinsC_self]
        congr 1
        have hdir : ∀ dir : ℂ, embedC dir = (0, Pi.single w₀ dir) := hembedC_apply
        have hder : ∀ dir : ℂ,
            fderiv ℝ (sliceOf φ xR y) z dir = fderiv ℝ φ (xR, insC z y) (embedC dir) := fun dir ↦ by
          have hd1 : HasDerivAt (fun u : ℝ ↦ φ (basePt xR y + embedC (z + (u : ℝ) • dir)))
              (fderiv ℝ φ (basePt xR y + embedC z) (embedC dir)) 0 := by
            have hline : HasDerivAt (fun u : ℝ ↦ basePt xR y + embedC (z + (u : ℝ) • dir))
                (embedC dir) 0 := by
              have hlin : (fun u : ℝ ↦ basePt xR y + embedC (z + (u : ℝ) • dir)) =
                  fun u : ℝ ↦ (basePt xR y + embedC z) + u • embedC dir := by
                ext1 u; rw [embedC.map_add, embedC.map_smul, add_assoc]
              rw [hlin]
              simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (embedC dir)).const_add
                (basePt xR y + embedC z)
            have hd1_raw := (φ.hasFDerivAt
              (basePt xR y + embedC (z + (0 : ℝ) • dir))).comp_hasDerivAt (0 : ℝ) hline
            simpa only [Function.comp_def, zero_smul, add_zero] using hd1_raw
          have hfn : (sliceOf φ xR y : ℂ → ℂ) = fun w : ℂ ↦ φ (basePt xR y + embedC w) := by
            ext w; simp [sliceOf, SchwartzMap.compCLM_apply]
          have hd2 : HasDerivAt (fun u : ℝ ↦ φ (basePt xR y + embedC (z + (u : ℝ) • dir)))
              (fderiv ℝ (sliceOf φ xR y) z dir) 0 := by
            have hline : HasDerivAt (fun u : ℝ ↦ z + (u : ℝ) • dir) dir 0 := by
              simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const dir).const_add z
            have h2 := ((sliceOf φ xR y).hasFDerivAt
              (z + (0 : ℝ) • dir)).comp_hasDerivAt (0 : ℝ) hline
            simp only [Function.comp_def, hfn, zero_smul, add_zero] at h2
            exact h2
          rw [← hins_aff] at hd1
          exact hd2.unique hd1
        change (z.re : ℂ) * fderiv ℝ φ (xR, insC z y) v₁ +
            (z.im : ℂ) * fderiv ℝ φ (xR, insC z y) vI =
          (z.re : ℂ) * fderiv ℝ (sliceOf φ xR y) z (1 : ℂ) +
            (z.im : ℂ) * fderiv ℝ (sliceOf φ xR y) z Complex.I
        rw [hder 1, hder Complex.I, hdir 1, hdir Complex.I]
      have hsplit_int : ∀ ψ : ArchSLocalTestFn F,
          ((2 / Real.pi : ℝ) : ℂ) ^ InfinitePlace.nrComplexPlaces F *
            (∫ x : mixedSpace F, ψ x * archZetaWeight χ s x) =
            ((2 / Real.pi : ℝ) : ℂ) ^
              Fintype.card {w : {w : InfinitePlace F // w.IsComplex} // ¬p w} *
            ∫ p_xy : ({w : InfinitePlace F // w.IsReal} → ℝ) ×
                ({w : {w : InfinitePlace F // w.IsComplex} // ¬p w} → ℂ),
              restWeight p_xy.1 p_xy.2 *
                complexZetaIntegral (sliceOf ψ p_xy.1 p_xy.2) (χ.complexAngularFreq w₀)
                  (s + (χ.complexImagShift w₀ : ℂ) * I) := fun ψ ↦ by
        have hcard : InfinitePlace.nrComplexPlaces F =
            Fintype.card {w : {w : InfinitePlace F // w.IsComplex} // ¬p w} + 1 := by
          have h1 : Fintype.card {w : {w : InfinitePlace F // w.IsComplex} // p w} +
              Fintype.card {w : {w : InfinitePlace F // w.IsComplex} // ¬p w} =
              Fintype.card {w : InfinitePlace F // w.IsComplex} :=
            (Fintype.card_sum).symm.trans (Fintype.card_congr (Equiv.sumCompl p))
          have hp1 : Fintype.card {w : {w : InfinitePlace F // w.IsComplex} // p w} = 1 :=
            @Fintype.card_unique _ u inferInstance
          rw [InfinitePlace.nrComplexPlaces]
          omega
        have hint_full : Integrable (fun x : mixedSpace F ↦ ψ x * archZetaWeight χ s x) :=
          integrable_archZetaIntegrand χ ψ hs
        let eAll : mixedSpace F ≃ᵐ
            (({w : InfinitePlace F // w.IsReal} → ℝ) ×
              ({w : {w : InfinitePlace F // w.IsComplex} // ¬p w} → ℂ)) × ℂ :=
          ((MeasurableEquiv.refl _).prodCongr (eSplit.trans MeasurableEquiv.prodComm)).trans
            (MeasurableEquiv.prodAssoc).symm
        have heAll_mp : MeasurePreserving eAll volume ((volume.prod volume).prod volume) :=
          ((MeasurePreserving.id volume).prod
            (heSplit_mp.trans Measure.measurePreserving_swap)).trans
            (MeasureTheory.measurePreserving_prodAssoc volume volume volume).symm
        rw [hcard, pow_succ, mul_assoc,
          ← heAll_mp.symm.integral_comp' (fun x ↦ ψ x * archZetaWeight χ s x)]
        have hint_q : Integrable
            (fun q : (({w : InfinitePlace F // w.IsReal} → ℝ) ×
                ({w : {w : InfinitePlace F // w.IsComplex} // ¬p w} → ℂ)) × ℂ ↦
              ψ (eAll.symm q) * archZetaWeight χ s (eAll.symm q))
            ((volume.prod volume).prod volume) :=
          (heAll_mp.symm.integrable_comp_emb eAll.symm.measurableEmbedding).2 hint_full
        rw [integral_prod _ hint_q, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (.of_forall fun p_xy ↦ ?_)
        have heq_symm : ∀ z : ℂ, eAll.symm (p_xy, z) = (p_xy.1, insC z p_xy.2) := fun _ ↦ rfl
        simp_rw [heq_symm, hfactor_w, ← hslice_apply]
        rw [complexZetaIntegral_def, mul_left_comm, ← integral_const_mul (restWeight p_xy.1 p_xy.2),
          ← integral_const_mul, integral_const_mul]
        congr 1
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only
        rw [archZetaComplexWeight_def]; ring
      rw [archProductZeta_def, archProductZeta_def,
        hsplit_int φ, hsplit_int (D₀ φ), mul_left_comm (s + _), ← integral_const_mul]
      congr 1
      simp_rw [hslice_D]
      refine integral_congr_ae (.of_forall fun p_xy ↦ ?_)
      dsimp only [Dg]
      rw [← complex_oneD_euler_ibp (sliceOf φ p_xy.1 p_xy.2) (χ.complexAngularFreq w₀)
        (by simp [hs])]
      ring
    have hD_int : archProductZeta χ (D φ) s =
        archProductZeta χ (D₀ φ) s -
          (Complex.I * (χ.complexImagShift w₀ : ℂ)) * archProductZeta χ φ s := by
      rw [hD_apply, sub_eq_add_neg, archProductZeta_add χ _ _ hs, ← neg_smul,
        archProductZeta_smul]
      ring
    rw [hD_int, ← hshift]; ring

private def stripMajR (K : ℕ) (a b t : ℝ) : ℝ :=
  (1 + |t|) ^ (-(K : ℝ)) * max (|t| ^ (a - 1)) (|t| ^ (b - 1))

private def stripMajC (K : ℕ) (a b : ℝ) (z : ℂ) : ℝ :=
  (1 + ‖z‖) ^ (-(K : ℝ)) * max (‖z‖ ^ (2 * a - 2)) (‖z‖ ^ (2 * b - 2))

private lemma integrable_stripMajR (K : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hK : 2 * ⌈b⌉₊ + 2 ≤ K) : Integrable (stripMajR K a b) volume := by
  have hmeas : AEStronglyMeasurable (stripMajR K a b) volume :=
    (((continuous_const.add continuous_abs).measurable.pow_const _).mul
      ((continuous_abs.measurable.pow_const _).max
        (continuous_abs.measurable.pow_const _))).aestronglyMeasurable
  have hint_pos : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)).1
  have hneg_pre : IntegrableOn (fun t : ℝ ↦ (-t) ^ (a - 1)) (Ioc (-1) 0) :=
    (by simpa using hint_pos.comp_neg :
        IntegrableOn (fun t : ℝ ↦ (-t) ^ (a - 1)) (Ico (-1) 0)).congr_set_ae
      (Ico_ae_eq_Ioc (μ := volume)).symm
  have hint_neg : IntegrableOn (fun t : ℝ ↦ |t| ^ (a - 1)) (Ioc (-1) 0) :=
    hneg_pre.congr_fun (fun t ht ↦ by dsimp only; rw [abs_of_nonpos ht.2]) measurableSet_Ioc
  have hint_Ioc : IntegrableOn (stripMajR K a b) (Ioc (-1) 1) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ |t| ^ (a - 1)) (Ioc (-1) 1) := by
      rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one]
      exact hint_neg.union (hint_pos.congr_fun (fun t ht ↦ by rw [abs_of_pos ht.1])
        measurableSet_Ioc)
    have hae_ne : ∀ᵐ t : ℝ ∂volume.restrict (Ioc (-1) 1), t ≠ 0 :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    refine h1.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne] with t ht ht0
    have habs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
    dsimp only [stripMajR]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (le_max_of_le_left (Real.rpow_nonneg (abs_nonneg t) _)))]
    calc (1 + |t|) ^ (-(K : ℝ)) * max (|t| ^ (a - 1)) (|t| ^ (b - 1))
        ≤ 1 * (|t| ^ (a - 1)) := mul_le_mul
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t])
            (neg_nonpos.mpr (Nat.cast_nonneg K)))
          (max_le le_rfl (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr ht0) habs (by linarith)))
          (le_max_of_le_left (Real.rpow_nonneg (abs_nonneg t) _)) zero_le_one
      _ = |t| ^ (a - 1) := one_mul _
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
  have hio_pre : IntegrableOn (fun t : ℝ ↦ (-t) ^ (-2 : ℝ)) (Iio (-1)) := by
    simpa using hint_Ioi.comp_neg
  have hint_Iio : IntegrableOn (fun t : ℝ ↦ |t| ^ (-2 : ℝ)) (Iio (-1)) :=
    hio_pre.congr_fun
      (fun t ht ↦ by dsimp only; rw [abs_of_neg (ht.trans (by norm_num : (-1 : ℝ) < 0))])
      measurableSet_Iio
  have hint_out : IntegrableOn (stripMajR K a b) (Ioc (-1) 1)ᶜ := by
    have h1 : IntegrableOn (fun t : ℝ ↦ |t| ^ (-2 : ℝ)) (Ioc (-1) 1)ᶜ := by
      rw [Set.compl_Ioc]
      exact (hint_Iio.congr_set_ae (Iio_ae_eq_Iic (μ := volume)).symm).union
        (hint_Ioi.congr_fun (fun t ht ↦ by rw [abs_of_pos (zero_lt_one.trans ht)])
          measurableSet_Ioi)
    refine h1.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with t ht
    have hge : 1 ≤ |t| := by
      rw [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_nonpos (h1.trans (by norm_num))]
        exact (by norm_num : (1 : ℝ) ≤ -(-1)).trans (neg_le_neg h1)
      · rw [abs_of_pos (zero_lt_one.trans h2)]; exact h2.le
    dsimp only [stripMajR]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (le_max_of_le_left (Real.rpow_nonneg (abs_nonneg t) _)))]
    have hKb : 2 * b + 1 ≤ (K : ℝ) := by
      have : b ≤ ⌈b⌉₊ := Nat.le_ceil b
      have : (2 * ⌈b⌉₊ + 2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    calc (1 + |t|) ^ (-(K : ℝ)) * max (|t| ^ (a - 1)) (|t| ^ (b - 1))
        ≤ (|t| ^ (-(K : ℝ))) * (|t| ^ (b - 1)) := mul_le_mul
          (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hge) (by linarith)
            (neg_nonpos.mpr (Nat.cast_nonneg K)))
          (max_le (Real.rpow_le_rpow_of_exponent_le hge (by linarith)) le_rfl)
          (le_max_of_le_left (Real.rpow_nonneg (abs_nonneg t) _))
          (Real.rpow_nonneg (abs_nonneg t) _)
      _ = |t| ^ (-(K : ℝ) + (b - 1)) := (Real.rpow_add (zero_lt_one.trans_le hge) _ _).symm
      _ ≤ |t| ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge (by linarith)
  rw [← integrableOn_univ, ← Set.union_compl_self (Ioc (-1 : ℝ) 1)]
  exact hint_Ioc.union hint_out

private lemma integrable_stripMajC (K : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hK : 2 * ⌈b⌉₊ + 2 ≤ K) : Integrable (stripMajC K a b) volume := by
  have hmeas : AEStronglyMeasurable (stripMajC K a b) volume :=
    (((continuous_const.add continuous_norm).measurable.pow_const _).mul
      ((continuous_norm.measurable.pow_const _).max
        (continuous_norm.measurable.pow_const _))).aestronglyMeasurable
  let rad : ℝ → ℝ := fun r ↦
    if r ≤ 1 then r ^ (2 * a - 1) else r ^ (2 * b - 1 - (K : ℝ))
  have hrad_int : IntegrableOn rad (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    have h1 : IntegrableOn (fun r : ℝ ↦ r ^ (2 * a - 1)) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hKb : 2 * b + 1 ≤ (K : ℝ) := by
      have : b ≤ ⌈b⌉₊ := Nat.le_ceil b
      have : (2 * ⌈b⌉₊ + 2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have h2 : IntegrableOn (fun r : ℝ ↦ r ^ (2 * b - 1 - (K : ℝ))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    exact ⟨h1.congr_fun (fun r hr ↦ by simp [rad, hr.2]) measurableSet_Ioc,
      h2.congr_fun (fun r (hr : 1 < r) ↦ by simp [rad, not_le.2 hr]) measurableSet_Ioi⟩
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ rad p.1 * (1 : ℝ))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hrad_int.mul_prod (integrableOn_const (by simp))
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral, ← Complex.lintegral_comp_polarCoord_symm]
  refine lt_of_le_of_lt ?_ hprod_int.2
  refine setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
  have hr : 0 < p.1 := hp.1
  have hnorm_p : ‖Complex.polarCoord.symm p‖ = p.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
  dsimp only [stripMajC, rad]
  rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (le_max_of_le_left (Real.rpow_nonneg (norm_nonneg _) _))),
    Real.eNorm_eq_ofReal (mul_nonneg (by split_ifs <;> exact Real.rpow_nonneg hr.le _) zero_le_one),
    hnorm_p, smul_eq_mul, mul_one, ← ENNReal.ofReal_mul hr.le]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hle : p.1 ≤ 1
  · simp only [hle, ↓reduceIte]
    have hpow : max (p.1 ^ (2 * a - 2)) (p.1 ^ (2 * b - 2)) ≤ p.1 ^ (2 * a - 2) :=
      max_le le_rfl (Real.rpow_le_rpow_of_exponent_ge hr hle (by linarith))
    have hpre : (1 + p.1) ^ (-(K : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg K))
    have hr_eq : p.1 * p.1 ^ (2 * a - 2) = p.1 ^ (2 * a - 1) := by
      have h1 := (Real.rpow_add hr 1 (2 * a - 2)).symm
      rw [Real.rpow_one] at h1; rw [h1]; congr 1; ring
    calc p.1 * ((1 + p.1) ^ (-(K : ℝ)) * max (p.1 ^ (2 * a - 2)) (p.1 ^ (2 * b - 2)))
        ≤ p.1 * (1 * p.1 ^ (2 * a - 2)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hpre hpow (le_max_of_le_left (Real.rpow_nonneg hr.le _)) zero_le_one) hr.le
      _ = p.1 ^ (2 * a - 1) := by rw [one_mul, hr_eq]
  · simp only [hle, ↓reduceIte]
    have hgt : 1 < p.1 := not_le.mp hle
    have hpow : max (p.1 ^ (2 * a - 2)) (p.1 ^ (2 * b - 2)) ≤ p.1 ^ (2 * b - 2) :=
      max_le (Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)) le_rfl
    have hpre : (1 + p.1) ^ (-(K : ℝ)) ≤ p.1 ^ (-(K : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hr (by linarith : p.1 ≤ 1 + p.1)
        (neg_nonpos.mpr (Nat.cast_nonneg K))
    have hr_eq : p.1 * (p.1 ^ (-(K : ℝ)) * p.1 ^ (2 * b - 2)) =
        p.1 ^ (2 * b - 1 - (K : ℝ)) := by
      rw [← mul_assoc]
      nth_rw 1 [← Real.rpow_one p.1]
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1; ring
    calc p.1 * ((1 + p.1) ^ (-(K : ℝ)) * max (p.1 ^ (2 * a - 2)) (p.1 ^ (2 * b - 2)))
        ≤ p.1 * (p.1 ^ (-(K : ℝ)) * p.1 ^ (2 * b - 2)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hpre hpow (le_max_of_le_left (Real.rpow_nonneg hr.le _))
            (Real.rpow_nonneg hr.le _)) hr.le
      _ = p.1 ^ (2 * b - 1 - (K : ℝ)) := hr_eq

private lemma integrable_fintype_prod_volume {ι : Type*} [Fintype ι]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x : ι → α ↦ ∏ i : ι, f i (x i)) (Measure.pi fun _ ↦ μ) := by
  have hfin : ∀ {n : ℕ} (g : Fin n → α → ℝ), (∀ j, Integrable (g j) μ) →
      Integrable (fun u : Fin n → α ↦ ∏ j : Fin n, g j (u j)) (Measure.pi fun _ ↦ μ) := by
    intro n
    induction n with
    | zero =>
      intro _ _
      have _ : IsFiniteMeasure (Measure.pi fun _ : Fin 0 ↦ μ) :=
        ⟨by rw [Measure.pi_univ]; simp⟩
      simp only [Fin.prod_univ_zero]
      exact integrable_const 1
    | succ n ih =>
      intro g hg
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
      have he_mp : MeasurePreserving e (Measure.pi fun _ ↦ μ)
          (μ.prod (Measure.pi fun _ ↦ μ)) :=
        MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
      have hprod : Integrable
          (fun p : α × (Fin n → α) ↦ g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j))
          (μ.prod (Measure.pi fun _ ↦ μ)) :=
        (hg 0).mul_prod (ih (fun j ↦ g j.succ) (fun j ↦ hg j.succ))
      have hcomp := (he_mp.integrable_comp_emb e.measurableEmbedding).2 hprod
      refine hcomp.congr (.of_forall fun u ↦ ?_)
      simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]
      rfl
  let e := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ α) (Fintype.equivFin ι).symm
  have he_mp : MeasurePreserving e (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι ↦ μ) (Fintype.equivFin ι).symm
  have hcomp := (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).2
    (hfin (fun j ↦ f ((Fintype.equivFin ι).symm j)) (fun j ↦ hf _))
  refine hcomp.congr (.of_forall fun u ↦ ?_)
  dsimp only [Function.comp_def]
  exact Fintype.prod_equiv (Fintype.equivFin ι).symm _ _ fun j ↦ by
    simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]

private lemma ae_pi_of_ae {ι : Type*} [Fintype ι]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    {P : α → Prop} (hP : ∀ᵐ y ∂μ, P y) :
    ∀ᵐ x : ι → α ∂Measure.pi (fun _ ↦ μ), ∀ i, P (x i) := by
  have hfin : ∀ {n : ℕ}, ∀ᵐ u : Fin n → α ∂Measure.pi (fun _ ↦ μ), ∀ j, P (u j) := by
    intro n
    induction n with
    | zero => exact .of_forall fun _ j ↦ Fin.elim0 j
    | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
      have he_mp : MeasurePreserving e (Measure.pi fun _ ↦ μ)
          (μ.prod (Measure.pi fun _ ↦ μ)) :=
        MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
      have hprod : ∀ᵐ p : α × (Fin n → α) ∂μ.prod (Measure.pi fun _ ↦ μ),
          P p.1 ∧ ∀ j, P (p.2 j) :=
        (Measure.quasiMeasurePreserving_fst.ae hP).and
          (Measure.quasiMeasurePreserving_snd.ae ih)
      filter_upwards [he_mp.quasiMeasurePreserving.ae hprod] with u ⟨h0, hrest⟩ j
      refine Fin.cases ?_ ?_ j
      · simpa [e] using h0
      · intro k; exact hrest k
  let e := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ α) (Fintype.equivFin ι).symm
  have he_mp : MeasurePreserving e (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι ↦ μ) (Fintype.equivFin ι).symm
  have hae_fin := he_mp.symm.quasiMeasurePreserving.ae (hfin (n := Fintype.card ι))
  filter_upwards [hae_fin] with x hx i
  simpa [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply] using
    hx (Fintype.equivFin ι i)

private lemma exists_strip_bound_zero_archProductZeta (χ : SLocalUnitaryChar F S_f)
    (φ : ArchSLocalTestFn F) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C ≥ 0, ∀ σ ∈ Icc a b, ∀ t : ℝ, ‖archProductZeta χ φ (σ + t * I)‖ ≤ C := by
  let K : ℕ := 2 * ⌈b⌉₊ + 2
  let d : ℕ := Fintype.card {w : InfinitePlace F // w.IsReal} +
    Fintype.card {w : InfinitePlace F // w.IsComplex}
  let n : ℕ := d * K
  let C₀ : ℝ := 2 ^ n * (SchwartzMap.seminorm ℂ 0 0 φ + SchwartzMap.seminorm ℂ n 0 φ)
  have hC₀_pos : 0 ≤ C₀ := by
    have h0 : 0 ≤ SchwartzMap.seminorm ℂ 0 0 φ := apply_nonneg (SchwartzMap.seminorm ℂ 0 0) φ
    have hn : 0 ≤ SchwartzMap.seminorm ℂ n 0 φ := apply_nonneg (SchwartzMap.seminorm ℂ n 0) φ
    positivity
  let maj : mixedSpace F → ℝ := fun x ↦
    C₀ * (∏ w : {w : InfinitePlace F // w.IsReal}, stripMajR K a b (x.1 w)) *
      (∏ w : {w : InfinitePlace F // w.IsComplex}, stripMajC K a b (x.2 w))
  have hmaj_int : Integrable maj := by
    rw [Measure.volume_eq_prod]
    exact (((integrable_fintype_prod_volume (volume : Measure ℝ)
        fun _ ↦ integrable_stripMajR K ha hab le_rfl).const_mul C₀).mul_prod
      (integrable_fintype_prod_volume (volume : Measure ℂ)
        fun _ ↦ integrable_stripMajC K ha hab le_rfl)).congr
      (.of_forall fun x ↦ by dsimp only [maj])
  let pref : ℝ := (2 / Real.pi) ^ InfinitePlace.nrComplexPlaces F
  refine ⟨pref * ∫ x : mixedSpace F, maj x,
    mul_nonneg (by positivity) (integral_nonneg fun x ↦ by
      dsimp only [maj, stripMajR, stripMajC]; positivity), fun σ hσ t ↦ ?_⟩
  have h1 : ‖archProductZeta χ φ ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      pref * ∫ x : mixedSpace F, ‖φ x * archZetaWeight χ ((σ : ℂ) + (t : ℂ) * I) x‖ := by
    rw [archProductZeta_def, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine integral_mono_ae
    (integrable_archZetaIntegrand χ φ (by simp [lt_of_lt_of_le ha hσ.1])).norm
    hmaj_int ?_
  have hae : ∀ᵐ x : mixedSpace F, (∀ w, x.1 w ≠ 0) ∧ (∀ w, x.2 w ≠ 0) := by
    rw [Measure.volume_eq_prod]
    have haeR : ∀ᵐ x₁ : {w : InfinitePlace F // w.IsReal} → ℝ, ∀ w, x₁ w ≠ 0 :=
      ae_pi_of_ae (volume : Measure ℝ) (show ∀ᵐ y : ℝ, y ≠ 0 by rw [ae_iff]; simp)
    have haeC : ∀ᵐ x₂ : {w : InfinitePlace F // w.IsComplex} → ℂ, ∀ w, x₂ w ≠ 0 :=
      ae_pi_of_ae (volume : Measure ℂ) (show ∀ᵐ y : ℂ, y ≠ 0 by rw [ae_iff]; simp)
    exact (Measure.quasiMeasurePreserving_fst.ae haeR).and
      (Measure.quasiMeasurePreserving_snd.ae haeC)
  filter_upwards [hae] with x ⟨hxR, hxC⟩
  have hφ_le : ‖φ x‖ ≤ C₀ *
      (∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|) ^ (-(K : ℝ))) *
      (∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖) ^ (-(K : ℝ))) := by
    have hprod_le : (∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|) ^ K) *
        (∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖) ^ K) ≤ (1 + ‖x‖) ^ n := by
      have h1 : (∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|) ^ K) ≤
          (1 + ‖x‖) ^ (Fintype.card {w : InfinitePlace F // w.IsReal} * K) := by
        rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_pow]
        gcongr with w _
        have : |x.1 w| ≤ ‖x.1‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm x.1 w
        linarith [le_max_left ‖x.1‖ ‖x.2‖, show ‖x‖ = max ‖x.1‖ ‖x.2‖ from rfl]
      have h2 : (∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖) ^ K) ≤
          (1 + ‖x‖) ^ (Fintype.card {w : InfinitePlace F // w.IsComplex} * K) := by
        rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_pow]
        gcongr with w _
        have : ‖x.2 w‖ ≤ ‖x.2‖ := norm_le_pi_norm x.2 w
        linarith [le_max_right ‖x.1‖ ‖x.2‖, show ‖x‖ = max ‖x.1‖ ‖x.2‖ from rfl]
      calc _ ≤ (1 + ‖x‖) ^ (Fintype.card {w : InfinitePlace F // w.IsReal} * K) *
              (1 + ‖x‖) ^ (Fintype.card {w : InfinitePlace F // w.IsComplex} * K) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (1 + ‖x‖) ^ n := by dsimp only [n, d]; rw [← pow_add, add_mul]
    have hφn : (1 + ‖x‖) ^ n * ‖φ x‖ ≤ C₀ := by
      have hsem0 : ‖φ x‖ ≤ SchwartzMap.seminorm ℂ 0 0 φ := by
        simpa [norm_iteratedFDeriv_zero] using φ.le_seminorm ℂ 0 0 x
      have hsemn : ‖x‖ ^ n * ‖φ x‖ ≤ SchwartzMap.seminorm ℂ n 0 φ := by
        simpa [norm_iteratedFDeriv_zero] using φ.le_seminorm ℂ n 0 x
      have h0_nn : 0 ≤ SchwartzMap.seminorm ℂ 0 0 φ := apply_nonneg (SchwartzMap.seminorm ℂ 0 0) φ
      have hn_nn : 0 ≤ SchwartzMap.seminorm ℂ n 0 φ := apply_nonneg (SchwartzMap.seminorm ℂ n 0) φ
      rcases le_total ‖x‖ 1 with hle1 | hge1
      · calc (1 + ‖x‖) ^ n * ‖φ x‖ ≤ (2 : ℝ) ^ n * SchwartzMap.seminorm ℂ 0 0 φ := by
              gcongr; linarith
          _ ≤ C₀ := by dsimp only [C₀]; nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) n]
      · calc (1 + ‖x‖) ^ n * ‖φ x‖ ≤ (2 * ‖x‖) ^ n * ‖φ x‖ := by
              gcongr; linarith
          _ = (2 : ℝ) ^ n * (‖x‖ ^ n * ‖φ x‖) := by rw [mul_pow]; ring
          _ ≤ (2 : ℝ) ^ n * SchwartzMap.seminorm ℂ n 0 φ := by gcongr
          _ ≤ C₀ := by dsimp only [C₀]; nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) n]
    have hinv_R : (∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|) ^ (-(K : ℝ))) *
        (∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|) ^ K) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun w _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
    have hinv_C : (∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖) ^ (-(K : ℝ))) *
        (∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖) ^ K) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun w _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
    have hpos_R : 0 < ∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|) ^ K := by positivity
    have hpos_C : 0 < ∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖) ^ K := by positivity
    calc ‖φ x‖ = ‖φ x‖ *
            ((∏ w, (1 + |x.1 w|) ^ (-(K : ℝ))) * (∏ w, (1 + |x.1 w|) ^ K)) *
            ((∏ w, (1 + ‖x.2 w‖) ^ (-(K : ℝ))) * (∏ w, (1 + ‖x.2 w‖) ^ K)) := by
          rw [hinv_R, hinv_C, mul_one, mul_one]
      _ = ((∏ w, (1 + |x.1 w|) ^ K) * (∏ w, (1 + ‖x.2 w‖) ^ K) * ‖φ x‖) *
            (∏ w, (1 + |x.1 w|) ^ (-(K : ℝ))) *
            (∏ w, (1 + ‖x.2 w‖) ^ (-(K : ℝ))) := by ring
      _ ≤ ((1 + ‖x‖) ^ n * ‖φ x‖) *
            (∏ w, (1 + |x.1 w|) ^ (-(K : ℝ))) *
            (∏ w, (1 + ‖x.2 w‖) ^ (-(K : ℝ))) := by gcongr
      _ ≤ C₀ * (∏ w, (1 + |x.1 w|) ^ (-(K : ℝ))) *
            (∏ w, (1 + ‖x.2 w‖) ^ (-(K : ℝ))) := by gcongr
  have hw_le : ‖archZetaWeight χ ((σ : ℂ) + (t : ℂ) * I) x‖ ≤
      (∏ w : {w : InfinitePlace F // w.IsReal}, max (|x.1 w| ^ (a - 1)) (|x.1 w| ^ (b - 1))) *
      (∏ w : {w : InfinitePlace F // w.IsComplex},
        max (‖x.2 w‖ ^ (2 * a - 2)) (‖x.2 w‖ ^ (2 * b - 2))) := by
    rw [archZetaWeight_def, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
      norm_mul, norm_prod, norm_prod]
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.prod_nonneg fun w _ ↦ le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _))
    · gcongr with w _
      have hpos : 0 < |x.1 w| := abs_pos.mpr (hxR w)
      have hsign : ‖((SignType.sign (x.1 w) : ℂ))‖ = 1 := by
        rcases lt_trichotomy (x.1 w) 0 with hneg | hzero | hpos_x
        · rw [sign_neg hneg]; simp
        · exact False.elim (hxR w hzero)
        · rw [sign_pos hpos_x]; simp
      rw [archZetaRealWeight_def, norm_mul, norm_pow, hsign, one_pow, one_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, sub_re, one_re]
      rcases le_total 1 |x.1 w| with hge | hlt
      · exact le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le hge (by linarith [hσ.2]))
      · exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_ge hpos hlt (by linarith [hσ.1]))
    · gcongr with w _
      have hpos : 0 < ‖x.2 w‖ := norm_pos_iff.mpr (hxC w)
      rw [archZetaComplexWeight_def, norm_mul, norm_zpow, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_norm, div_self hpos.ne', one_zpow, one_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp only [sub_re, mul_re, re_ofNat, add_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, im_ofNat, zero_mul]
      rcases le_total 1 ‖x.2 w‖ with hge | hlt
      · exact le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le hge (by linarith [hσ.2]))
      · exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_ge hpos hlt (by linarith [hσ.1]))
  dsimp only [maj, stripMajR, stripMajC]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, norm_mul]
  calc ‖φ x‖ * ‖archZetaWeight χ ((σ : ℂ) + (t : ℂ) * I) x‖
      ≤ (C₀ * (∏ w, (1 + |x.1 w|) ^ (-(K : ℝ))) * (∏ w, (1 + ‖x.2 w‖) ^ (-(K : ℝ)))) *
          ((∏ w, max (|x.1 w| ^ (a - 1)) (|x.1 w| ^ (b - 1))) *
            (∏ w, max (‖x.2 w‖ ^ (2 * a - 2)) (‖x.2 w‖ ^ (2 * b - 2)))) :=
        mul_le_mul hφ_le hw_le (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem exists_strip_iteratedDeriv_bound_of_zero {f : ℂ → ℂ} {a₀ a b c : ℝ}
    (hf_an : AnalyticOnNhd ℂ f {z : ℂ | a₀ < z.re}) (ha : a₀ < a) (hab : a ≤ b) (hc : 0 ≤ c)
    (k N : ℕ)
    (h0 : ∀ (a' b' : ℝ), a₀ < a' → a' ≤ b' →
      ∃ M ≥ 0, ∀ σ ∈ Icc a' b', ∀ t : ℝ,
        (1 + |t|) ^ N * Real.exp (-c * |t|) * ‖f (σ + t * I)‖ ≤ M) :
    ∃ C ≥ 0, ∀ σ ∈ Icc a b, ∀ t : ℝ,
      (1 + |t|) ^ N * Real.exp (-c * |t|) * ‖iteratedDeriv k f (σ + t * I)‖ ≤ C := by
  let δ : ℝ := min ((a - a₀) / (2 * (k + 1 : ℝ))) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have haux : ∀ j ≤ k, ∃ M ≥ 0,
      ∀ σ ∈ Icc (a - (k - j : ℝ) * δ) (b + (k - j : ℝ) * δ), ∀ t : ℝ,
        (1 + |t|) ^ N * Real.exp (-c * |t|) * ‖iteratedDeriv j f (σ + t * I)‖ ≤ M := by
    intro j
    induction j with
    | zero =>
      intro _
      have ha' : a₀ < a - (k - (0 : ℕ) : ℝ) * δ := by
        have h1 : (k : ℝ) * δ ≤ (a - a₀) / 2 := by
          have h2 : δ ≤ (a - a₀) / (2 * (k + 1 : ℝ)) := min_le_left _ _
          have hk_le : (k : ℝ) ≤ k + 1 := by linarith
          calc (k : ℝ) * δ ≤ (k + 1 : ℝ) * ((a - a₀) / (2 * (k + 1 : ℝ))) :=
                mul_le_mul hk_le h2 hδ_pos.le (by positivity)
            _ = (a - a₀) / 2 := by field_simp
        simp only [Nat.cast_zero, sub_zero]
        linarith
      have hab' : a - (k - (0 : ℕ) : ℝ) * δ ≤ b + (k - (0 : ℕ) : ℝ) * δ := by
        simp only [Nat.cast_zero, sub_zero]
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hδ_pos.le]
      obtain ⟨M, hM, hM_bound⟩ := h0 _ _ ha' hab'
      exact ⟨M, hM, fun σ hσ t ↦ by simpa [iteratedDeriv_zero] using hM_bound σ hσ t⟩
    | succ j ih =>
      intro hjk
      obtain ⟨Mj, hMj, hMj_bound⟩ := ih (Nat.le_of_succ_le hjk)
      refine ⟨Mj * 2 ^ N * Real.exp c / δ, by positivity, fun σ hσ t ↦ ?_⟩
      let s₀ : ℂ := (σ : ℂ) + (t : ℂ) * I
      have hball_sub : Metric.closedBall s₀ δ ⊆ {z : ℂ | a₀ < z.re} := by
        intro w hw
        rw [Metric.mem_closedBall, Complex.dist_eq] at hw
        have hre_diff : |w.re - σ| ≤ δ := by
          simpa [s₀] using (Complex.abs_re_le_norm (w - s₀)).trans hw
        have ha_lower : a₀ + δ < a - (k - (j + 1 : ℕ) : ℝ) * δ := by
          have hk1 : ((k - (j + 1 : ℕ) : ℝ) + 1) * δ ≤ (a - a₀) / 2 := by
            have h2 : δ ≤ (a - a₀) / (2 * (k + 1 : ℝ)) := min_le_left _ _
            have hle1 : (k - (j + 1 : ℕ) : ℝ) + 1 ≤ k + 1 := by
              have : (0 : ℝ) ≤ (j + 1 : ℕ) := Nat.cast_nonneg _
              linarith
            calc ((k - (j + 1 : ℕ) : ℝ) + 1) * δ
                ≤ (k + 1 : ℝ) * ((a - a₀) / (2 * (k + 1 : ℝ))) :=
                  mul_le_mul hle1 h2 hδ_pos.le (by positivity)
              _ = (a - a₀) / 2 := by field_simp
          linarith [hσ.1]
        have hre_w : σ - δ ≤ w.re := by linarith [(abs_le.mp hre_diff).1]
        change a₀ < w.re
        linarith [hσ.1]
      have han_iter : ∀ m : ℕ, AnalyticOnNhd ℂ (iteratedDeriv m f) {z : ℂ | a₀ < z.re} := by
        intro m
        induction m with
        | zero => simpa [iteratedDeriv_zero] using hf_an
        | succ m ihm =>
          rw [iteratedDeriv_succ]
          exact ihm.deriv
      have hdiff : DifferentiableOn ℂ (iteratedDeriv j f) {z : ℂ | a₀ < z.re} :=
        (han_iter j).differentiableOn
      have hball_bound : ∀ w ∈ Metric.closedBall s₀ δ,
          ‖iteratedDeriv j f w‖ ≤
            (Mj * 2 ^ N * Real.exp c) * ((1 + |t|) ^ N)⁻¹ * Real.exp (c * |t|) := by
        intro w hw
        rw [Metric.mem_closedBall, Complex.dist_eq] at hw
        have hre_diff : |w.re - σ| ≤ δ := by
          simpa [s₀] using (Complex.abs_re_le_norm (w - s₀)).trans hw
        have him_diff : |w.im - t| ≤ δ := by
          simpa [s₀] using (Complex.abs_im_le_norm (w - s₀)).trans hw
        have hkj : (k - (j : ℕ) : ℝ) = (k - (j + 1 : ℕ) : ℝ) + 1 := by
          have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
          push_cast; linarith
        have hw_re : w.re ∈ Icc (a - (k - (j : ℕ) : ℝ) * δ) (b + (k - (j : ℕ) : ℝ) * δ) := by
          rw [hkj]
          refine ⟨?_, ?_⟩ <;> linarith [(abs_le.mp hre_diff).1, (abs_le.mp hre_diff).2, hσ.1, hσ.2]
        have hw_eq : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
        have hw_est := hMj_bound w.re hw_re w.im
        rw [hw_eq] at hw_est
        have ht_im1 : 1 + |t| ≤ 2 * (1 + |w.im|) := by
          have habs_t : |t| ≤ |w.im| + 1 := by
            have := abs_sub_le t w.im 0
            rw [sub_zero, sub_zero, abs_sub_comm] at this
            linarith [(abs_le.mp him_diff).2]
          linarith [abs_nonneg w.im]
        have ht_imN : (1 + |t|) ^ N ≤ 2 ^ N * (1 + |w.im|) ^ N := by
          calc (1 + |t|) ^ N ≤ (2 * (1 + |w.im|)) ^ N := by gcongr
            _ = 2 ^ N * (1 + |w.im|) ^ N := mul_pow _ _ _
        have him_t : |w.im| ≤ |t| + 1 := by
          have := abs_sub_le w.im t 0
          rw [sub_zero, sub_zero] at this
          linarith [(abs_le.mp him_diff).2]
        have hexp_im : Real.exp (-c * |t|) ≤ Real.exp c * Real.exp (-c * |w.im|) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have hpos_tN : 0 < (1 + |t|) ^ N := by positivity
        have hpos_exp : 0 < Real.exp (-c * |t|) := Real.exp_pos _
        have hmul_est : (1 + |t|) ^ N * Real.exp (-c * |t|) * ‖iteratedDeriv j f w‖ ≤
            Mj * 2 ^ N * Real.exp c := by
          calc (1 + |t|) ^ N * Real.exp (-c * |t|) * ‖iteratedDeriv j f w‖
              ≤ (2 ^ N * (1 + |w.im|) ^ N) * (Real.exp c * Real.exp (-c * |w.im|)) *
                  ‖iteratedDeriv j f w‖ := by
                gcongr
            _ = (2 ^ N * Real.exp c) *
                  ((1 + |w.im|) ^ N * Real.exp (-c * |w.im|) * ‖iteratedDeriv j f w‖) := by ring
            _ ≤ (2 ^ N * Real.exp c) * Mj := by gcongr
            _ = Mj * 2 ^ N * Real.exp c := by ring
        calc ‖iteratedDeriv j f w‖
            = ((1 + |t|) ^ N * Real.exp (-c * |t|) * ‖iteratedDeriv j f w‖) *
                ((1 + |t|) ^ N)⁻¹ * Real.exp (c * |t|) := by
              have h1 : (1 + |t|) ^ N * ((1 + |t|) ^ N)⁻¹ = 1 :=
                mul_inv_cancel₀ hpos_tN.ne'
              have h2 : Real.exp (-c * |t|) * Real.exp (c * |t|) = 1 := by rw [← Real.exp_add]; simp
              calc ‖iteratedDeriv j f w‖
                  = ‖iteratedDeriv j f w‖ * ((1 + |t|) ^ N * ((1 + |t|) ^ N)⁻¹) *
                      (Real.exp (-c * |t|) * Real.exp (c * |t|)) := by rw [h1, h2, mul_one, mul_one]
                _ = ((1 + |t|) ^ N * Real.exp (-c * |t|) * ‖iteratedDeriv j f w‖) *
                      ((1 + |t|) ^ N)⁻¹ * Real.exp (c * |t|) := by ring
          _ ≤ (Mj * 2 ^ N * Real.exp c) * ((1 + |t|) ^ N)⁻¹ * Real.exp (c * |t|) := by gcongr
      have hcauchy :=
        TauCeti.norm_deriv_le_of_forall_mem_closedBall_norm_le hdiff hδ_pos hball_sub hball_bound
      rw [iteratedDeriv_succ]
      have hpos_exp : 0 < Real.exp (-c * |t|) := Real.exp_pos _
      calc (1 + |t|) ^ N * Real.exp (-c * |t|) * ‖deriv (iteratedDeriv j f) s₀‖
          ≤ (1 + |t|) ^ N * Real.exp (-c * |t|) *
              (((Mj * 2 ^ N * Real.exp c) * ((1 + |t|) ^ N)⁻¹ * Real.exp (c * |t|)) / δ) := by
            gcongr
        _ = Mj * 2 ^ N * Real.exp c / δ := by
            have h1 : (1 + |t|) ^ N * ((1 + |t|) ^ N)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
            have h2 : Real.exp (-c * |t|) * Real.exp (c * |t|) = 1 := by rw [← Real.exp_add]; simp
            calc (1 + |t|) ^ N * Real.exp (-c * |t|) *
                  (((Mj * 2 ^ N * Real.exp c) * ((1 + |t|) ^ N)⁻¹ * Real.exp (c * |t|)) / δ)
                = (Mj * 2 ^ N * Real.exp c / δ) * ((1 + |t|) ^ N * ((1 + |t|) ^ N)⁻¹) *
                    (Real.exp (-c * |t|) * Real.exp (c * |t|)) := by ring
              _ = Mj * 2 ^ N * Real.exp c / δ := by rw [h1, h2, mul_one, mul_one]
  obtain ⟨C, hC, hC_bound⟩ := haux k le_rfl
  exact ⟨C, hC, fun σ hσ t ↦ hC_bound σ (by simpa using hσ) t⟩

/-- **Uniform vertical Schwartz decay on strips** for `archProductZeta χ φ`: for every
`φ : ArchSLocalTestFn F`, `0 < a ≤ b`, and `k N : ℕ`,
`(1 + |t|) ^ N * ‖iteratedDeriv k (archProductZeta χ φ) (σ + t * I)‖` is uniformly bounded on
`σ ∈ [a, b]`, `t ∈ ℝ`. -/
theorem exists_strip_schwartz_archProductZeta (χ : SLocalUnitaryChar F S_f)
    (φ : ArchSLocalTestFn F) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k N : ℕ) :
    ∃ C ≥ 0, ∀ σ ∈ Icc a b, ∀ t : ℝ,
      (1 + |t|) ^ N * ‖iteratedDeriv k (archProductZeta χ φ) (σ + t * I)‖ ≤ C := by
  obtain ⟨D, hD⟩ := exists_eulerOp_archProductZeta χ
  have hk0 : ∀ (M : ℕ) (ψ : ArchSLocalTestFn F) (a' b' : ℝ), 0 < a' → a' ≤ b' →
      ∃ C ≥ 0, ∀ σ ∈ Icc a' b', ∀ t : ℝ,
        (1 + |t|) ^ M * ‖archProductZeta χ ψ (σ + t * I)‖ ≤ C := by
    intro M
    induction M with
    | zero =>
      intro ψ a' b' ha' hab'
      obtain ⟨C, hC, hC_bound⟩ := exists_strip_bound_zero_archProductZeta χ ψ ha' hab'
      exact ⟨C, hC, fun σ hσ t ↦ by simpa using hC_bound σ hσ t⟩
    | succ M ih =>
      intro ψ a' b' ha' hab'
      obtain ⟨C₁, hC₁, h1⟩ := ih ψ a' b' ha' hab'
      obtain ⟨C₂, hC₂, h2⟩ := ih (D ψ) a' b' ha' hab'
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun σ hσ t ↦ ?_⟩
      have hs_pos : 0 < ((σ : ℂ) + (t : ℂ) * I).re := by simp [lt_of_lt_of_le ha' hσ.1]
      have ht_le : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ := by
        simpa using Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I)
      have heuler : |t| * ‖archProductZeta χ ψ ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          ‖archProductZeta χ (D ψ) ((σ : ℂ) + (t : ℂ) * I)‖ := by
        rw [← hD ψ hs_pos, norm_mul]
        exact mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
      calc (1 + |t|) ^ (M + 1) * ‖archProductZeta χ ψ ((σ : ℂ) + (t : ℂ) * I)‖
          = (1 + |t|) ^ M * ‖archProductZeta χ ψ ((σ : ℂ) + (t : ℂ) * I)‖ +
              (1 + |t|) ^ M * (|t| * ‖archProductZeta χ ψ ((σ : ℂ) + (t : ℂ) * I)‖) := by
            rw [pow_succ]; ring
        _ ≤ C₁ + (1 + |t|) ^ M * ‖archProductZeta χ (D ψ) ((σ : ℂ) + (t : ℂ) * I)‖ :=
            add_le_add (h1 σ hσ t) (mul_le_mul_of_nonneg_left heuler (by positivity))
        _ ≤ C₁ + C₂ := add_le_add le_rfl (h2 σ hσ t)
  obtain ⟨C, hC, hC_bound⟩ := exists_strip_iteratedDeriv_bound_of_zero
    (analyticOnNhd_archProductZeta_re_pos χ φ) ha hab le_rfl k N fun a' b' ha' hab' ↦
      let ⟨M, hM, hM_bound⟩ := hk0 N φ a' b' ha' hab'
      ⟨M, hM, fun σ hσ t ↦ by simpa using hM_bound σ hσ t⟩
  exact ⟨C, hC, fun σ hσ t ↦ by simpa using hC_bound σ hσ t⟩

end EulerAndStripDecay

end IdelicZeta
