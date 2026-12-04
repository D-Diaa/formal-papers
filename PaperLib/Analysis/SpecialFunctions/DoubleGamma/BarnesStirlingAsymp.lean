module

public import PaperLib.Analysis.SpecialFunctions.DoubleGamma.BarnesStirling

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.SectorBounds

/-!
# Sectorial, Shifted-Ray, and Horizontal-Line Stirling Asymptotics for `G(z; τ)`

This module deduces the full complex and real-part Stirling asymptotic expansions for
`Complex.logBarnesDoubleGamma τ z` and `Real.log ‖Complex.barnesDoubleGamma τ z‖` (`τ > 0`) from
the third-derivative estimate and real-axis tail convergence in
`PaperLib.Analysis.SpecialFunctions.DoubleGamma.BarnesStirling`, together with shifted-ray
expansions along `σ ± ν * (c + R * exp (θ * I))` and exact shift-reflection horizontal-line `O(R)`
asymptotics along `x₀ - R + y * I` (`y ≠ 0`), all under standard Lean axioms.

## Main declarations

* `Complex.exists_norm_logBarnesDoubleGamma_sub_stirlingMain_le`,
  `Complex.isBigO_logBarnesDoubleGamma_sub_stirlingMain`,
  `Complex.exists_norm_logBarnesDoubleGamma_sub_stirlingPoly_le`: uniform sectorial `O(‖z‖⁻¹)`
  and `O(1)` Stirling remainder bounds on `{z : ℂ | |z.arg| ≤ π - δ}`.
* `Complex.re_barnesDoubleGammaStirlingPoly`,
  `Complex.exists_abs_log_norm_barnesDoubleGamma_sub_le`,
  `Complex.exists_abs_log_norm_barnesDoubleGamma_sub_poly_le`: real-part expansions for
  `Real.log ‖Complex.barnesDoubleGamma τ z‖`.
* `Complex.barnesDoubleGammaRayCoeff2Log`, `Complex.barnesDoubleGammaRayCoeff2`,
  `Complex.barnesDoubleGammaRayCoeff1Log`, `Complex.barnesDoubleGammaRayCoeff1`,
  `Complex.barnesDoubleGammaRayCoeff0Log`,
  `Complex.exists_abs_log_norm_barnesDoubleGamma_add_ray_le`,
  `Complex.exists_abs_log_norm_barnesDoubleGamma_shift_ray_le`: shifted-ray expansions along
  `σ ± ν * (c + R * exp (θ * I))`.
* `Complex.barnesDoubleGamma_shift_reflection`,
  `Complex.exists_abs_log_norm_barnesDoubleGamma_horizontal_le`: shift-reflection identity and
  `O(R)` horizontal-line asymptotic along `Im z = y ≠ 0` as `Re z → -∞`.
-/

public section

open Complex Real Filter Set Topology Asymptotics Bornology
open scoped Topology

namespace Complex

/-! ### Generic ray-and-arc integration step and sectorial Stirling remainder bounds -/

private theorem bsa_norm_le_of_ray_arc {f : ℂ → ℂ} {k : ℕ} (hk : 1 ≤ k) {δ B : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) (hB : 0 ≤ B)
    (hf_diff : DifferentiableOn ℂ f Complex.slitPlane)
    (hf_lim : Tendsto (fun x : ℝ ↦ f (x : ℂ)) atTop (𝓝 0))
    (hf_bd : ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ Real.pi - δ → ‖deriv f z‖ ≤ B / ‖z‖ ^ (k + 1))
    {s : ℂ} (hs0 : s ≠ 0) (hs : |s.arg| ≤ Real.pi - δ) :
    ‖f s‖ ≤ (B / (k : ℝ)) / ‖s‖ ^ k := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hK : 0 ≤ B / (k : ℝ) := div_nonneg hB hk0.le
  have hray {l : ℝ} (hl : 1 ≤ l) : ‖f ((l : ℂ) * s) - f s‖ ≤ (B / (k : ℝ)) / ‖s‖ ^ k := by
    have hmem {x : ℝ} (hx : 0 < x) : (x : ℂ) * s ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_of_abs_arg_le hδ (by rwa [Complex.arg_real_mul s hx])
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') hs0)
    have hd {x : ℝ} (hx : 0 < x) :
        HasDerivAt (fun y : ℝ ↦ f ((y : ℂ) * s) - f s) (s * deriv f ((x : ℂ) * s)) x := by
      have hm : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * s) s x := by
        simpa using (hasDerivAt_id (x : ℂ)).comp_ofReal.mul_const s
      have hc := (hf_diff.differentiableAt (isOpen_slitPlane.mem_nhds (hmem hx))).hasDerivAt.comp
        x hm
      simpa [mul_comm] using hc.sub_const (f s)
    let Ck : ℝ := (B / (k : ℝ)) / ‖s‖ ^ k
    have hCk : 0 ≤ Ck := div_nonneg hK (pow_nonneg hsn.le k)
    have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun y : ℝ ↦ f ((y : ℂ) * s) - f s) (a := 1) (b := l)
      (B := fun y ↦ Ck * (1 - (y ^ k)⁻¹)) (B' := fun y ↦ (B / ‖s‖ ^ k) * (y ^ (k + 1))⁻¹)
      (fun y hy ↦ (hd (by linarith [hy.1])).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hd (by linarith [hy.1])).hasDerivWithinAt)
      (by simp)
      (fun y hy ↦ by
        have hy0 : y ≠ 0 := by linarith [hy.1]
        exact ((continuousAt_const.sub
          ((continuousAt_id.pow k).inv₀ (by simpa using pow_ne_zero k hy0))).const_mul
          Ck).continuousWithinAt)
      (fun y hy ↦ by
        have hy0 : y ≠ 0 := by linarith [hy.1]
        have h1 := ((hasDerivAt_pow k y).inv (pow_ne_zero k hy0)).const_sub 1 |>.const_mul Ck
        refine h1.hasDerivWithinAt.congr_deriv ?_
        dsimp only [Ck]
        cases k with
        | zero => omega
        | succ m =>
          have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          simp only [Nat.add_sub_cancel]
          field_simp [hy0, hm0]
          ring)
      (fun y hy ↦ by
        have hy0 : 0 < y := by linarith [hy.1]
        have harg : |((y : ℂ) * s).arg| ≤ Real.pi - δ := by
          rwa [Complex.arg_real_mul s hy0]
        have hne : (y : ℂ) * s ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy0.ne') hs0
        have hz := hf_bd ((y : ℂ) * s) hne harg
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0.le] at hz
        rw [norm_mul]
        calc ‖s‖ * ‖deriv f ((y : ℂ) * s)‖
            ≤ ‖s‖ * (B / (y * ‖s‖) ^ (k + 1)) := by gcongr
          _ = (B / ‖s‖ ^ k) * (y ^ (k + 1))⁻¹ := by
              rw [mul_pow]; field_simp [hsn.ne', hy0.ne']; rw [pow_succ]; ring)
      (right_mem_Icc.mpr hl)
    exact hbound.trans (mul_le_of_le_one_right hCk
      (sub_le_self 1 (inv_nonneg.mpr (pow_nonneg (zero_le_one.trans hl) k))))
  have harc {r θ : ℝ} (hr : 0 < r) (hθ : |θ| ≤ Real.pi - δ) :
      ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) - f (r : ℂ)‖ ≤ (B / r ^ k) * |θ| := by
    let S : Set ℝ := Icc (-(Real.pi - δ)) (Real.pi - δ)
    have hargS {φ : ℝ} (hφ : φ ∈ S) : ((r : ℂ) * Complex.exp ((φ : ℂ) * I)).arg = φ := by
      rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I, toIocMod_eq_self]
      constructor <;> linarith [hφ.1, hφ.2]
    have hmemS {φ : ℝ} (hφ : φ ∈ S) :
        (r : ℂ) * Complex.exp ((φ : ℂ) * I) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_of_abs_arg_le hδ (by rw [hargS hφ, abs_le]; exact ⟨hφ.1, hφ.2⟩)
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _))
    have hd {φ : ℝ} (hφ : φ ∈ S) :
        HasDerivAt (fun ψ : ℝ ↦ f ((r : ℂ) * Complex.exp ((ψ : ℂ) * I)))
          (deriv f ((r : ℂ) * Complex.exp ((φ : ℂ) * I)) *
            ((r : ℂ) * Complex.exp ((φ : ℂ) * I) * I)) φ := by
      have he : HasDerivAt (fun ψ : ℝ ↦ (r : ℂ) * Complex.exp ((ψ : ℂ) * I))
          ((r : ℂ) * Complex.exp ((φ : ℂ) * I) * I) φ := by
        have h := ((hasDerivAt_id (φ : ℂ)).mul_const I).cexp.comp_ofReal.const_mul (r : ℂ)
        simpa [mul_assoc] using h
      exact (hf_diff.differentiableAt (isOpen_slitPlane.mem_nhds (hmemS hφ))).hasDerivAt.comp φ he
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun ψ : ℝ ↦ f ((r : ℂ) * Complex.exp ((ψ : ℂ) * I))) (C := B / r ^ k)
      (fun φ hφ ↦ (hd hφ).hasDerivWithinAt)
      (fun φ hφ ↦ by
        have hne : (r : ℂ) * Complex.exp ((φ : ℂ) * I) ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
        have hz := hf_bd ((r : ℂ) * Complex.exp ((φ : ℂ) * I)) hne
          (by rw [hargS hφ, abs_le]; exact ⟨hφ.1, hφ.2⟩)
        have hn : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * I)‖ = r := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
            Real.norm_of_nonneg hr.le, mul_one]
        rw [hn] at hz
        rw [norm_mul, norm_mul, hn, Complex.norm_I, mul_one]
        exact (mul_le_mul_of_nonneg_right hz hr.le).trans_eq (by
          rw [pow_succ]; field_simp [hr.ne']))
      (convex_Icc _ _) ⟨neg_nonpos.mpr (sub_nonneg.mpr hδπ.le), sub_nonneg.mpr hδπ.le⟩
      (abs_le.mp hθ)
    simpa [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Real.norm_eq_abs] using hmv
  have hR_top : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hlim_fn : Tendsto (fun n : ℕ ↦ ‖f (((n : ℝ) + 1 : ℝ) : ℂ)‖) atTop (𝓝 0) := by
    simpa using (hf_lim.comp hR_top).norm
  have hlim_pow : Tendsto (fun n : ℕ ↦ (B / ((n : ℝ) + 1) ^ k) * Real.pi) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ k) atTop atTop :=
      (tendsto_pow_atTop (Nat.ne_of_gt hk)).comp hR_top
    simpa [zero_mul] using (tendsto_const_nhds.div_atTop hpow).mul_const Real.pi
  have hlim : Tendsto (fun n : ℕ ↦ (B / (k : ℝ)) / ‖s‖ ^ k +
      (B / ((n : ℝ) + 1) ^ k) * Real.pi + ‖f (((n : ℝ) + 1 : ℝ) : ℂ)‖)
      atTop (𝓝 ((B / (k : ℝ)) / ‖s‖ ^ k)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hlim_pow).add hlim_fn
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop ⌈‖s‖⌉₊] with n hn
  have hn1 : ‖s‖ ≤ (n : ℝ) + 1 := by linarith [Nat.le_ceil ‖s‖, (Nat.cast_le (α := ℝ)).mpr hn]
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let R : ℝ := (n : ℝ) + 1
  let l : ℝ := R / ‖s‖
  have hl : 1 ≤ l := (one_le_div hsn).mpr hn1
  have hls : ((l : ℂ) * s) = (R : ℂ) * Complex.exp ((s.arg : ℂ) * I) := by
    have hsnC : (‖s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsn.ne'
    calc ((l : ℂ) * s) = ((R / ‖s‖ : ℝ) : ℂ) * ((‖s‖ : ℂ) * Complex.exp ((s.arg : ℂ) * I)) := by
            rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (R : ℂ) * Complex.exp ((s.arg : ℂ) * I) := by push_cast; field_simp [hsnC]
  have h1 := hray hl
  have h2 := harc hn0 hs
  rw [← hls] at h2
  have htri : ‖f s‖ ≤ ‖f ((l : ℂ) * s) - f s‖ + ‖f ((l : ℂ) * s) - f (R : ℂ)‖ + ‖f (R : ℂ)‖ := by
    have h := norm_add₃_le (a := -(f ((l : ℂ) * s) - f s))
      (b := f ((l : ℂ) * s) - f (R : ℂ)) (c := f (R : ℂ))
    rw [norm_neg] at h
    refine h.trans_eq' (congrArg norm (by ring))
  have h2' := h2.trans (mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi s)
    (div_nonneg hB (pow_nonneg hn0.le k)))
  linarith

/-- Uniform sectorial `O(‖z‖⁻¹)` bound for
`Complex.logBarnesDoubleGamma τ z - Complex.barnesDoubleGammaStirlingMain τ z` on closed sectors
`|z.arg| ≤ π - δ`. -/
theorem exists_norm_logBarnesDoubleGamma_sub_stirlingMain_le {τ δ : ℝ} (hτ : 0 < τ)
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ C > 0, ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ Real.pi - δ →
      ‖logBarnesDoubleGamma τ z - barnesDoubleGammaStirlingMain τ z‖ ≤ C / ‖z‖ := by
  let E : ℂ → ℂ := fun w ↦ logBarnesDoubleGamma τ w - barnesDoubleGammaStirlingMain τ w
  have hE_diff : DifferentiableOn ℂ E Complex.slitPlane :=
    (differentiableOn_logBarnesDoubleGamma hτ).sub
      (differentiableOn_barnesDoubleGammaStirlingMain τ)
  have hE_an : AnalyticOnNhd ℂ E Complex.slitPlane := hE_diff.analyticOnNhd isOpen_slitPlane
  have hE1_diff : DifferentiableOn ℂ (deriv E) Complex.slitPlane := hE_an.deriv.differentiableOn
  have hE2_diff : DifferentiableOn ℂ (iteratedDeriv 2 E) Complex.slitPlane := by
    rw [show iteratedDeriv 2 E = deriv (deriv E) from
      funext fun w ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact hE_an.deriv.deriv.differentiableOn
  obtain ⟨M, hM, hE3_bd⟩ :=
    exists_norm_iteratedDeriv_three_logBarnesDoubleGamma_sub_le hτ hδ hδπ
  have hE2_bd : ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ Real.pi - δ →
      ‖iteratedDeriv 2 E z‖ ≤ (M / 3) / ‖z‖ ^ 3 := by
    intro z hz0 hzarg
    refine bsa_norm_le_of_ray_arc (k := 3) (by omega) hδ hδπ hM.le hE2_diff
      (tendsto_iteratedDeriv_two_logBarnesDoubleGamma_sub_stirlingMain_ofReal hτ)
      (fun w hw0 hwarg ↦ ?_) hz0 hzarg
    rw [← iteratedDeriv_succ]
    simpa [E] using hE3_bd w hw0 hwarg
  have hE1_bd : ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ Real.pi - δ →
      ‖deriv E z‖ ≤ (M / 6) / ‖z‖ ^ 2 := by
    intro z hz0 hzarg
    have hbd := bsa_norm_le_of_ray_arc (k := 2) (by omega) hδ hδπ (by positivity : 0 ≤ M / 3)
      hE1_diff (tendsto_deriv_logBarnesDoubleGamma_sub_stirlingMain_ofReal hτ)
      (fun w hw0 hwarg ↦ by
        rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
        exact hE2_bd w hw0 hwarg) hz0 hzarg
    exact hbd.trans_eq (by norm_num; ring)
  refine ⟨M / 6, by positivity, fun z hz0 hzarg ↦ ?_⟩
  have hE0_bd := bsa_norm_le_of_ray_arc (k := 1) le_rfl hδ hδπ (by positivity : 0 ≤ M / 6)
    hE_diff (tendsto_logBarnesDoubleGamma_sub_stirlingMain_ofReal hτ) hE1_bd hz0 hzarg
  simpa [E, div_one, pow_one] using hE0_bd

/-- Sectorial `IsBigO` form of the Stirling expansion for `Complex.logBarnesDoubleGamma τ`. -/
theorem isBigO_logBarnesDoubleGamma_sub_stirlingMain {τ δ : ℝ} (hτ : 0 < τ)
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    (fun z : ℂ ↦ logBarnesDoubleGamma τ z - barnesDoubleGammaStirlingMain τ z)
      =O[cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.arg| ≤ Real.pi - δ}] (fun z : ℂ ↦ ‖z‖⁻¹) := by
  obtain ⟨C, _, hbd⟩ := exists_norm_logBarnesDoubleGamma_sub_stirlingMain_le hτ hδ hδπ
  refine IsBigO.of_bound C ?_
  rw [eventually_inf_principal]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with z hz0 hzarg
  rw [norm_inv, norm_norm, ← div_eq_mul_inv]
  exact hbd z (norm_pos_iff.mp hz0) hzarg

/-- Uniform sectorial `O(1)` bound for
`Complex.logBarnesDoubleGamma τ z - Complex.barnesDoubleGammaStirlingPoly τ z` for `1 ≤ ‖z‖` and
`|z.arg| ≤ π - δ`. -/
theorem exists_norm_logBarnesDoubleGamma_sub_stirlingPoly_le {τ δ : ℝ} (hτ : 0 < τ)
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ C > 0, ∀ z : ℂ, 1 ≤ ‖z‖ → |z.arg| ≤ Real.pi - δ →
      ‖logBarnesDoubleGamma τ z - barnesDoubleGammaStirlingPoly τ z‖ ≤ C := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_norm_logBarnesDoubleGamma_sub_stirlingMain_le hτ hδ hδπ
  refine ⟨C₀ + |Real.barnesDoubleGammaStirlingC0 τ|, by positivity, fun z hz1 hzarg ↦ ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz1)
  have heq : logBarnesDoubleGamma τ z - barnesDoubleGammaStirlingPoly τ z =
      (logBarnesDoubleGamma τ z - barnesDoubleGammaStirlingMain τ z) +
        (Real.barnesDoubleGammaStirlingC0 τ : ℂ) := by
    simp only [barnesDoubleGammaStirlingMain_apply]; ring
  rw [heq]
  have h1 : ‖logBarnesDoubleGamma τ z - barnesDoubleGammaStirlingMain τ z‖ ≤ C₀ :=
    (hbd z hz0 hzarg).trans (div_le_self hC₀.le hz1)
  have h2 : ‖(Real.barnesDoubleGammaStirlingC0 τ : ℂ)‖ = |Real.barnesDoubleGammaStirlingC0 τ| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  exact (norm_add_le _ _).trans (add_le_add h1 h2.le)

/-- Explicit real part of `Complex.barnesDoubleGammaStirlingPoly τ z`. -/
theorem re_barnesDoubleGammaStirlingPoly (τ : ℝ) (z : ℂ) :
    (barnesDoubleGammaStirlingPoly τ z).re =
      (Real.barnesDoubleGammaStirlingA2 τ * (z.re ^ 2 - z.im ^ 2) +
        Real.barnesDoubleGammaStirlingA1 τ * z.re +
        Real.barnesDoubleGammaStirlingA0 τ) * Real.log ‖z‖ -
        (2 * Real.barnesDoubleGammaStirlingA2 τ * z.re * z.im +
          Real.barnesDoubleGammaStirlingA1 τ * z.im) * z.arg +
        Real.barnesDoubleGammaStirlingB2 τ * (z.re ^ 2 - z.im ^ 2) +
        Real.barnesDoubleGammaStirlingB1 τ * z.re := by
  rw [barnesDoubleGammaStirlingPoly_apply]
  simp only [add_re, mul_re, mul_im, add_im, ofReal_re, ofReal_im, Complex.log_re,
    Complex.log_im, sq, zero_mul, sub_zero, add_zero]
  ring

/-- Uniform sectorial `O(‖z‖⁻¹)` Stirling bound for `Real.log ‖Complex.barnesDoubleGamma τ z‖`
with explicit constant term `C₀(τ)`. -/
theorem exists_abs_log_norm_barnesDoubleGamma_sub_le {τ δ : ℝ} (hτ : 0 < τ)
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ C > 0, ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ Real.pi - δ →
      |Real.log ‖barnesDoubleGamma τ z‖ - (barnesDoubleGammaStirlingMain τ z).re| ≤ C / ‖z‖ := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_logBarnesDoubleGamma_sub_stirlingMain_le hτ hδ hδπ
  refine ⟨C, hC, fun z hz0 hzarg ↦ ?_⟩
  rw [← logBarnesDoubleGamma_re hτ (Complex.mem_slitPlane_of_abs_arg_le hδ hzarg hz0),
    ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (hbd z hz0 hzarg)

/-- Uniform sectorial `O(1)` Stirling bound for `Real.log ‖Complex.barnesDoubleGamma τ z‖`
relative to `(Complex.barnesDoubleGammaStirlingPoly τ z).re`. -/
theorem exists_abs_log_norm_barnesDoubleGamma_sub_poly_le {τ δ : ℝ} (hτ : 0 < τ)
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ C > 0, ∀ z : ℂ, 1 ≤ ‖z‖ → |z.arg| ≤ Real.pi - δ →
      |Real.log ‖barnesDoubleGamma τ z‖ - (barnesDoubleGammaStirlingPoly τ z).re| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_logBarnesDoubleGamma_sub_stirlingPoly_le hτ hδ hδπ
  refine ⟨C, hC, fun z hz1 hzarg ↦ ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz1)
  rw [← logBarnesDoubleGamma_re hτ (Complex.mem_slitPlane_of_abs_arg_le hδ hzarg hz0),
    ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (hbd z hz1 hzarg)

/-! ### Shifted-ray Stirling asymptotics -/

/-- Effective ray angle `θ_±`: `θ` when `pos = true`, `θ - π` when `pos = false` and `θ > 0`,
and `θ + π` when `pos = false` and `θ ≤ 0`. -/
noncomputable def barnesDoubleGammaRayAngle (pos : Bool) (θ : ℝ) : ℝ :=
  if pos then θ else if 0 < θ then θ - Real.pi else θ + Real.pi

/-- Definitional unfolding of `Complex.barnesDoubleGammaRayAngle`. -/
@[simp]
theorem barnesDoubleGammaRayAngle_def (pos : Bool) (θ : ℝ) :
    barnesDoubleGammaRayAngle pos θ =
      if pos then θ else if 0 < θ then θ - Real.pi else θ + Real.pi := by rfl

private theorem bsa_rayAngle_exp_eq (pos : Bool) (θ : ℝ) :
    (if pos then (1 : ℂ) else -1) * Complex.exp ((θ : ℂ) * I) =
      Complex.exp ((barnesDoubleGammaRayAngle pos θ : ℂ) * I) := by
  cases pos <;> simp only [barnesDoubleGammaRayAngle_def, Bool.false_eq_true, ↓reduceIte]
  · split_ifs with hθ
    · rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  · simp

private theorem bsa_abs_rayAngle_lt_pi {θ : ℝ} (hθπ : |θ| < Real.pi) (pos : Bool)
    (hpos : pos = true ∨ θ ≠ 0) : |barnesDoubleGammaRayAngle pos θ| < Real.pi := by
  cases pos <;> simp only [barnesDoubleGammaRayAngle_def, Bool.false_eq_true, ↓reduceIte]
  · have hθ0 : θ ≠ 0 := hpos.resolve_left (by decide)
    split_ifs with hθ
    · rw [abs_lt]; constructor <;> linarith [(abs_lt.mp hθπ).1, (abs_lt.mp hθπ).2]
    · have hlt : θ < 0 := lt_of_le_of_ne (not_lt.mp hθ) hθ0
      rw [abs_lt]; constructor <;> linarith [(abs_lt.mp hθπ).1]
  · simpa using hθπ

/-- Shifted-ray complex coefficient `A₁(τ, σ, ν) = ν * (2 * σ * a₂(τ) + a₁(τ))`. -/
noncomputable def barnesDoubleGammaRayA1 (τ : ℝ) (σ : ℂ) (ν : ℝ) : ℂ :=
  (ν : ℂ) * (2 * σ * (Real.barnesDoubleGammaStirlingA2 τ : ℂ) +
    (Real.barnesDoubleGammaStirlingA1 τ : ℂ))

/-- Definitional unfolding of `Complex.barnesDoubleGammaRayA1`. -/
@[simp]
theorem barnesDoubleGammaRayA1_def (τ : ℝ) (σ : ℂ) (ν : ℝ) :
    barnesDoubleGammaRayA1 τ σ ν =
      (ν : ℂ) * (2 * σ * (Real.barnesDoubleGammaStirlingA2 τ : ℂ) +
        (Real.barnesDoubleGammaStirlingA1 τ : ℂ)) := by rfl

/-- Shifted-ray complex coefficient `A₀(τ, σ) = a₂(τ) * σ^2 + a₁(τ) * σ + a₀(τ)`. -/
noncomputable def barnesDoubleGammaRayA0 (τ : ℝ) (σ : ℂ) : ℂ :=
  (Real.barnesDoubleGammaStirlingA2 τ : ℂ) * σ ^ 2 +
    (Real.barnesDoubleGammaStirlingA1 τ : ℂ) * σ +
    (Real.barnesDoubleGammaStirlingA0 τ : ℂ)

/-- Definitional unfolding of `Complex.barnesDoubleGammaRayA0`. -/
@[simp]
theorem barnesDoubleGammaRayA0_def (τ : ℝ) (σ : ℂ) :
    barnesDoubleGammaRayA0 τ σ =
      (Real.barnesDoubleGammaStirlingA2 τ : ℂ) * σ ^ 2 +
        (Real.barnesDoubleGammaStirlingA1 τ : ℂ) * σ +
        (Real.barnesDoubleGammaStirlingA0 τ : ℂ) := by rfl

/-- Shifted-ray complex coefficient
`B₁(τ, σ, ν) = ν * (2 * σ * b₂(τ) + b₁(τ) + σ * (1 + 2 * log ν) * a₂(τ) + log ν * a₁(τ))`. -/
noncomputable def barnesDoubleGammaRayB1 (τ : ℝ) (σ : ℂ) (ν : ℝ) : ℂ :=
  (ν : ℂ) * (2 * σ * (Real.barnesDoubleGammaStirlingB2 τ : ℂ) +
    (Real.barnesDoubleGammaStirlingB1 τ : ℂ) +
    σ * ((1 + 2 * Real.log ν : ℝ) : ℂ) * (Real.barnesDoubleGammaStirlingA2 τ : ℂ) +
    (Real.log ν : ℂ) * (Real.barnesDoubleGammaStirlingA1 τ : ℂ))

/-- Definitional unfolding of `Complex.barnesDoubleGammaRayB1`. -/
@[simp]
theorem barnesDoubleGammaRayB1_def (τ : ℝ) (σ : ℂ) (ν : ℝ) :
    barnesDoubleGammaRayB1 τ σ ν =
      (ν : ℂ) * (2 * σ * (Real.barnesDoubleGammaStirlingB2 τ : ℂ) +
        (Real.barnesDoubleGammaStirlingB1 τ : ℂ) +
        σ * ((1 + 2 * Real.log ν : ℝ) : ℂ) * (Real.barnesDoubleGammaStirlingA2 τ : ℂ) +
        (Real.log ν : ℂ) * (Real.barnesDoubleGammaStirlingA1 τ : ℂ)) := by rfl

/-- Real coefficient of `R^2 * log R` in the shifted-ray expansion of `log ‖G(σ₀ ± ν R e^{iθ}; τ)‖`.
-/
noncomputable def barnesDoubleGammaRayCoeff2Log (τ ν θ : ℝ) : ℝ :=
  ν ^ 2 * Real.barnesDoubleGammaStirlingA2 τ * Real.cos (2 * θ)

/-- Definitional unfolding of `Complex.barnesDoubleGammaRayCoeff2Log`. -/
@[simp]
theorem barnesDoubleGammaRayCoeff2Log_def (τ ν θ : ℝ) :
    barnesDoubleGammaRayCoeff2Log τ ν θ =
      ν ^ 2 * Real.barnesDoubleGammaStirlingA2 τ * Real.cos (2 * θ) := by rfl

/-- Real coefficient of `R^2` in the shifted-ray expansion of `log ‖G(σ₀ ± ν R e^{iθ}; τ)‖`. -/
noncomputable def barnesDoubleGammaRayCoeff2 (τ ν θ : ℝ) (pos : Bool) : ℝ :=
  ν ^ 2 * (Real.barnesDoubleGammaStirlingB2 τ +
      Real.barnesDoubleGammaStirlingA2 τ * Real.log ν) * Real.cos (2 * θ) -
    ν ^ 2 * Real.barnesDoubleGammaStirlingA2 τ * barnesDoubleGammaRayAngle pos θ * Real.sin (2 * θ)

/-- Definitional unfolding of `Complex.barnesDoubleGammaRayCoeff2`. -/
@[simp]
theorem barnesDoubleGammaRayCoeff2_def (τ ν θ : ℝ) (pos : Bool) :
    barnesDoubleGammaRayCoeff2 τ ν θ pos =
      ν ^ 2 * (Real.barnesDoubleGammaStirlingB2 τ +
          Real.barnesDoubleGammaStirlingA2 τ * Real.log ν) * Real.cos (2 * θ) -
        ν ^ 2 * Real.barnesDoubleGammaStirlingA2 τ * barnesDoubleGammaRayAngle pos θ *
          Real.sin (2 * θ) := by rfl

/-- Real coefficient of `R * log R` in the shifted-ray expansion of
`log ‖G(σ₀ ± ν R e^{iθ}; τ)‖`. -/
noncomputable def barnesDoubleGammaRayCoeff1Log (τ : ℝ) (σ₀ : ℂ) (ν θ : ℝ) (pos : Bool) : ℝ :=
  (if pos then 1 else -1) *
    ((barnesDoubleGammaRayA1 τ σ₀ ν).re * Real.cos θ -
      (barnesDoubleGammaRayA1 τ σ₀ ν).im * Real.sin θ)

/-- Definitional unfolding of `Complex.barnesDoubleGammaRayCoeff1Log`. -/
@[simp]
theorem barnesDoubleGammaRayCoeff1Log_def (τ : ℝ) (σ₀ : ℂ) (ν θ : ℝ) (pos : Bool) :
    barnesDoubleGammaRayCoeff1Log τ σ₀ ν θ pos =
      (if pos then 1 else -1) *
        ((barnesDoubleGammaRayA1 τ σ₀ ν).re * Real.cos θ -
          (barnesDoubleGammaRayA1 τ σ₀ ν).im * Real.sin θ) := by rfl

/-- Real coefficient of `R` in the shifted-ray expansion of `log ‖G(σ₀ ± ν R e^{iθ}; τ)‖`. -/
noncomputable def barnesDoubleGammaRayCoeff1 (τ : ℝ) (σ₀ : ℂ) (ν θ : ℝ) (pos : Bool) : ℝ :=
  (if pos then 1 else -1) *
    ((barnesDoubleGammaRayB1 τ σ₀ ν).re * Real.cos θ -
      (barnesDoubleGammaRayA1 τ σ₀ ν).re * barnesDoubleGammaRayAngle pos θ * Real.sin θ -
      (barnesDoubleGammaRayB1 τ σ₀ ν).im * Real.sin θ -
      (barnesDoubleGammaRayA1 τ σ₀ ν).im * barnesDoubleGammaRayAngle pos θ * Real.cos θ)

/-- Definitional unfolding of `Complex.barnesDoubleGammaRayCoeff1`. -/
@[simp]
theorem barnesDoubleGammaRayCoeff1_def (τ : ℝ) (σ₀ : ℂ) (ν θ : ℝ) (pos : Bool) :
    barnesDoubleGammaRayCoeff1 τ σ₀ ν θ pos =
      (if pos then 1 else -1) *
        ((barnesDoubleGammaRayB1 τ σ₀ ν).re * Real.cos θ -
          (barnesDoubleGammaRayA1 τ σ₀ ν).re * barnesDoubleGammaRayAngle pos θ * Real.sin θ -
          (barnesDoubleGammaRayB1 τ σ₀ ν).im * Real.sin θ -
          (barnesDoubleGammaRayA1 τ σ₀ ν).im * barnesDoubleGammaRayAngle pos θ *
            Real.cos θ) := by rfl

/-- Real coefficient of `log R` in the shifted-ray expansion of `log ‖G(σ₀ ± ν R e^{iθ}; τ)‖`. -/
noncomputable def barnesDoubleGammaRayCoeff0Log (τ : ℝ) (σ₀ : ℂ) : ℝ :=
  (barnesDoubleGammaRayA0 τ σ₀).re

/-- Definitional unfolding of `Complex.barnesDoubleGammaRayCoeff0Log`. -/
@[simp]
theorem barnesDoubleGammaRayCoeff0Log_def (τ : ℝ) (σ₀ : ℂ) :
    barnesDoubleGammaRayCoeff0Log τ σ₀ = (barnesDoubleGammaRayA0 τ σ₀).re := by rfl

private theorem bsa_ray_re_ident {τ ν θ R : ℝ} (hν : 0 < ν) (hR : 0 < R) (σ₀ : ℂ) (pos : Bool) :
    let z₁ : ℂ := ((ν * R : ℝ) : ℂ) * Complex.exp ((barnesDoubleGammaRayAngle pos θ : ℂ) * I)
    let L₀ : ℂ := ((Real.log (ν * R) : ℝ) : ℂ) + (barnesDoubleGammaRayAngle pos θ : ℂ) * I
    let A2 : ℂ := (Real.barnesDoubleGammaStirlingA2 τ : ℂ)
    let A1 : ℂ := (Real.barnesDoubleGammaStirlingA1 τ : ℂ)
    let A0 : ℂ := (Real.barnesDoubleGammaStirlingA0 τ : ℂ)
    let B2 : ℂ := (Real.barnesDoubleGammaStirlingB2 τ : ℂ)
    let B1 : ℂ := (Real.barnesDoubleGammaStirlingB1 τ : ℂ)
    ((A2 * (σ₀ + z₁) ^ 2 + A1 * (σ₀ + z₁) + A0) * (L₀ + σ₀ / z₁) +
      B2 * (σ₀ + z₁) ^ 2 + B1 * (σ₀ + z₁)).re -
      (A2 * σ₀ ^ 2 * (σ₀ / z₁) +
        (2 * A2 * σ₀ + A1) * z₁ * (σ₀ / z₁) +
        A1 * σ₀ * (σ₀ / z₁) +
        A0 * (σ₀ / z₁) +
        (A2 * σ₀ ^ 2 + A1 * σ₀ + A0) * ((Real.log ν : ℝ) : ℂ) +
        (A2 * σ₀ ^ 2 + A1 * σ₀ + A0) * ((barnesDoubleGammaRayAngle pos θ : ℂ) * I) +
        B2 * σ₀ ^ 2 + B1 * σ₀).re =
      barnesDoubleGammaRayCoeff2Log τ ν θ * R ^ 2 * Real.log R +
        barnesDoubleGammaRayCoeff2 τ ν θ pos * R ^ 2 +
        barnesDoubleGammaRayCoeff1Log τ σ₀ ν θ pos * R * Real.log R +
        barnesDoubleGammaRayCoeff1 τ σ₀ ν θ pos * R +
        barnesDoubleGammaRayCoeff0Log τ σ₀ * Real.log R := by
  intro z₁ L₀ A2 A1 A0 B2 B1
  have hz₁0 : z₁ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hν hR).ne') (Complex.exp_ne_zero _)
  have hlog : Real.log (ν * R) = Real.log R + Real.log ν := by
    rw [Real.log_mul hν.ne' hR.ne']; ring
  have hid : (A2 * (σ₀ + z₁) ^ 2 + A1 * (σ₀ + z₁) + A0) * (L₀ + σ₀ / z₁) +
      B2 * (σ₀ + z₁) ^ 2 + B1 * (σ₀ + z₁) -
      (A2 * σ₀ ^ 2 * (σ₀ / z₁) +
        (2 * A2 * σ₀ + A1) * z₁ * (σ₀ / z₁) +
        A1 * σ₀ * (σ₀ / z₁) +
        A0 * (σ₀ / z₁) +
        (A2 * σ₀ ^ 2 + A1 * σ₀ + A0) * ((Real.log ν : ℝ) : ℂ) +
        (A2 * σ₀ ^ 2 + A1 * σ₀ + A0) * ((barnesDoubleGammaRayAngle pos θ : ℂ) * I) +
        B2 * σ₀ ^ 2 + B1 * σ₀) =
      A2 * z₁ ^ 2 * (Real.log R : ℂ) +
        ((B2 + A2 * (Real.log ν : ℂ) + A2 * ((barnesDoubleGammaRayAngle pos θ : ℂ) * I)) *
          z₁ ^ 2) +
        (2 * A2 * σ₀ + A1) * z₁ * (Real.log R : ℂ) +
        ((2 * B2 * σ₀ + B1 + A2 * σ₀ +
          (2 * A2 * σ₀ + A1) * ((Real.log ν : ℝ) : ℂ) +
          (2 * A2 * σ₀ + A1) * ((barnesDoubleGammaRayAngle pos θ : ℂ) * I)) * z₁) +
        barnesDoubleGammaRayA0 τ σ₀ * (Real.log R : ℂ) := by
    have hsplit : z₁ ^ 2 * (σ₀ / z₁) = σ₀ * z₁ := by field_simp [hz₁0]
    dsimp only [L₀, barnesDoubleGammaRayA0]
    rw [hlog]; push_cast
    calc _ = A2 * (z₁ ^ 2 * (σ₀ / z₁)) + (A2 * z₁ ^ 2 + (2 * A2 * σ₀ + A1) * z₁ +
              (A2 * σ₀ ^ 2 + A1 * σ₀ + A0)) * ((Real.log R : ℂ) + (Real.log ν : ℂ) +
              (barnesDoubleGammaRayAngle pos θ : ℂ) * I) +
            B2 * (z₁ ^ 2 + 2 * σ₀ * z₁) + B1 * z₁ -
            ((A2 * σ₀ ^ 2 + A1 * σ₀ + A0) * ((Real.log ν : ℂ) +
              (barnesDoubleGammaRayAngle pos θ : ℂ) * I)) := by ring
      _ = _ := by rw [hsplit]; ring
  rw [← Complex.sub_re, hid]
  let ε : ℝ := if pos then 1 else -1
  let eθ : ℂ := Complex.exp ((θ : ℂ) * I)
  have hz₁_eq : z₁ = ((ν * R : ℝ) : ℂ) * ((ε : ℂ) * eθ) := by
    dsimp only [z₁, ε, eθ]
    rw [← bsa_rayAngle_exp_eq pos θ]
    cases pos <;> simp
  have hz₁_sq : z₁ ^ 2 = (((ν ^ 2 * R ^ 2 : ℝ) : ℂ)) * Complex.exp (((2 * θ : ℝ) : ℂ) * I) := by
    rw [hz₁_eq, mul_pow, mul_pow, show (ε : ℂ) ^ 2 = 1 by dsimp [ε]; split_ifs <;> norm_num,
      one_mul, ← Complex.exp_nat_mul]
    push_cast; ring_nf
  have hcos2 : (Complex.exp (((2 * θ : ℝ) : ℂ) * I)).re = Real.cos (2 * θ) :=
    Complex.exp_ofReal_mul_I_re (2 * θ)
  have hsin2 : (Complex.exp (((2 * θ : ℝ) : ℂ) * I)).im = Real.sin (2 * θ) :=
    Complex.exp_ofReal_mul_I_im (2 * θ)
  have hcos1 : eθ.re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
  have hsin1 : eθ.im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ
  have hlin1 : (2 * A2 * σ₀ + A1) * z₁ =
      ((R * ε : ℝ) : ℂ) * (barnesDoubleGammaRayA1 τ σ₀ ν * eθ) := by
    rw [hz₁_eq, barnesDoubleGammaRayA1_def]
    dsimp only [A2, A1]; push_cast; ring
  have hlin2 : (2 * B2 * σ₀ + B1 + A2 * σ₀ +
      (2 * A2 * σ₀ + A1) * ((Real.log ν : ℝ) : ℂ) +
      (2 * A2 * σ₀ + A1) * ((barnesDoubleGammaRayAngle pos θ : ℂ) * I)) * z₁ =
      ((R * ε : ℝ) : ℂ) * ((barnesDoubleGammaRayB1 τ σ₀ ν +
        barnesDoubleGammaRayA1 τ σ₀ ν * ((barnesDoubleGammaRayAngle pos θ : ℂ) * I)) * eθ) := by
    rw [hz₁_eq, barnesDoubleGammaRayB1_def, barnesDoubleGammaRayA1_def]
    dsimp only [A2, A1, B2, B1]; push_cast; ring
  rw [hlin1, hlin2, hz₁_sq]
  dsimp only [barnesDoubleGammaRayCoeff2Log, barnesDoubleGammaRayCoeff2,
    barnesDoubleGammaRayCoeff1Log, barnesDoubleGammaRayCoeff1, barnesDoubleGammaRayCoeff0Log,
    A2, B2]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    hcos2, hsin2, hcos1, hsin1, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
  ring

/-- Shifted-ray expansion of `Real.log ‖Complex.barnesDoubleGamma τ (σ₀ ± ν * R * exp (θ * I))‖`
up to `O(1)` along any ray with `|θ| < π` (`θ ≠ 0` when the sign is `-`). -/
theorem exists_abs_log_norm_barnesDoubleGamma_add_ray_le {τ ν θ : ℝ} (hτ : 0 < τ)
    (hν : 0 < ν) (hθπ : |θ| < Real.pi) (σ₀ : ℂ) (pos : Bool)
    (hpos : pos = true ∨ θ ≠ 0) :
    ∃ R₀ ≥ (2 : ℝ), ∃ C > 0, ∀ R : ℝ, R₀ ≤ R →
      |Real.log ‖barnesDoubleGamma τ
          (σ₀ + (if pos then (ν : ℂ) else -(ν : ℂ)) * (R : ℂ) *
            Complex.exp ((θ : ℂ) * I))‖ -
        (barnesDoubleGammaRayCoeff2Log τ ν θ * R ^ 2 * Real.log R +
          barnesDoubleGammaRayCoeff2 τ ν θ pos * R ^ 2 +
          barnesDoubleGammaRayCoeff1Log τ σ₀ ν θ pos * R * Real.log R +
          barnesDoubleGammaRayCoeff1 τ σ₀ ν θ pos * R +
          barnesDoubleGammaRayCoeff0Log τ σ₀ * Real.log R)| ≤ C := by
  let θ' : ℝ := barnesDoubleGammaRayAngle pos θ
  have hθ'π : |θ'| < Real.pi := bsa_abs_rayAngle_lt_pi hθπ pos hpos
  let δ : ℝ := (Real.pi - |θ'|) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hθ'π)
  have hδπ : δ < Real.pi := by dsimp [δ]; linarith [abs_nonneg θ', Real.pi_pos]
  obtain ⟨C₀, _, hst⟩ := exists_abs_log_norm_barnesDoubleGamma_sub_poly_le hτ hδ hδπ
  let R₀ : ℝ := max 2 ((2 * ‖σ₀‖ + 2) / ν + 4 * ‖σ₀‖ / (ν * δ))
  have hR₀2 : 2 ≤ R₀ := le_max_left _ _
  let A2 : ℂ := (Real.barnesDoubleGammaStirlingA2 τ : ℂ)
  let A1 : ℂ := (Real.barnesDoubleGammaStirlingA1 τ : ℂ)
  let A0 : ℂ := (Real.barnesDoubleGammaStirlingA0 τ : ℂ)
  let B2 : ℂ := (Real.barnesDoubleGammaStirlingB2 τ : ℂ)
  let B1 : ℂ := (Real.barnesDoubleGammaStirlingB1 τ : ℂ)
  let A1' : ℂ := 2 * A2 * σ₀ + A1
  let P0 : ℂ := barnesDoubleGammaRayA0 τ σ₀
  let B0 : ℂ := B2 * σ₀ ^ 2 + B1 * σ₀
  let C_rem : ℝ := (‖A2‖ * ‖σ₀‖ ^ 2 + ‖A1'‖ * ‖σ₀‖ ^ 2 / 2 + ‖P0‖ * ‖σ₀‖ ^ 2 / 4) +
    (‖A2‖ * ‖σ₀‖ ^ 2 / 2 + ‖A1'‖ * ‖σ₀‖ + ‖A1‖ * ‖σ₀‖ / 2 + ‖A0‖ / 2 +
      ‖P0‖ * (|Real.log ν| + |θ'|) + ‖B0‖)
  refine ⟨R₀, hR₀2, C₀ + C_rem + 1, by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  let z₁ : ℂ := ((ν * R : ℝ) : ℂ) * Complex.exp ((θ' : ℂ) * I)
  have hz₁_norm : ‖z₁‖ = ν * R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_pos hν hR_pos).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz₁_ge : 2 * ‖σ₀‖ + 2 ≤ ‖z₁‖ := by
    rw [hz₁_norm]
    have h1 : (2 * ‖σ₀‖ + 2) / ν ≤ R :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ 4 * ‖σ₀‖ / (ν * δ))).trans
        ((le_max_right _ _).trans hR)
    exact ((div_le_iff₀ hν).mp h1).trans_eq (mul_comm _ _)
  have hz₁_ge2 : 2 ≤ ‖z₁‖ := by linarith [norm_nonneg σ₀]
  have hz₁0 : z₁ ≠ 0 := norm_pos_iff.mp (by linarith)
  let u : ℂ := σ₀ / z₁
  have hu_le_half : ‖u‖ ≤ 1 / 2 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hz₁0)]
    linarith [norm_nonneg σ₀]
  have hu_le_δ : ‖u‖ ≤ δ / 4 := by
    have h1 : 4 * ‖σ₀‖ / (ν * δ) ≤ R :=
      (le_add_of_nonneg_left (by positivity : 0 ≤ (2 * ‖σ₀‖ + 2) / ν)).trans
        ((le_max_right _ _).trans hR)
    rw [norm_div, hz₁_norm, div_le_iff₀ (mul_pos hν hR_pos)]
    have h2 := (div_le_iff₀ (mul_pos hν hδ)).mp h1
    nlinarith
  have hw_eq : σ₀ + (if pos then (ν : ℂ) else -(ν : ℂ)) * (R : ℂ) *
      Complex.exp ((θ : ℂ) * I) = σ₀ + z₁ := by
    congr 1
    calc (if pos then (ν : ℂ) else -(ν : ℂ)) * (R : ℂ) * Complex.exp ((θ : ℂ) * I)
        = ((ν * R : ℝ) : ℂ) * ((if pos then (1 : ℂ) else -1) * Complex.exp ((θ : ℂ) * I)) := by
            split_ifs <;> push_cast <;> ring
      _ = z₁ := by rw [bsa_rayAngle_exp_eq]
  let w : ℂ := σ₀ + z₁
  have hw_fac : w = z₁ * (1 + u) := by dsimp [w, u]; field_simp [hz₁0]; ring
  have hw_norm_ge : 1 ≤ ‖w‖ := by
    have h := norm_sub_norm_le z₁ (-σ₀)
    rw [norm_neg, show z₁ - (-σ₀) = w by ring] at h
    linarith [norm_nonneg σ₀]
  have hlog_u_le : ‖Complex.log (1 + u)‖ ≤ 3 / 2 * ‖u‖ :=
    Complex.norm_log_one_add_half_le_self hu_le_half
  have him_u_le : |(Complex.log (1 + u)).im| ≤ δ / 2 :=
    ((Complex.abs_im_le_norm _).trans hlog_u_le).trans (by linarith)
  let L₀ : ℂ := (Real.log (ν * R) : ℂ) + (θ' : ℂ) * I
  let L : ℂ := L₀ + Complex.log (1 + u)
  have hL_im : |L.im| ≤ Real.pi - δ := by
    have heq : L.im = θ' + (Complex.log (1 + u)).im := by
      simp [L, L₀, Complex.add_im, Complex.ofReal_im, Complex.mul_im]
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    linarith [show |θ'| + δ = Real.pi - δ by dsimp [δ]; ring]
  have hL_exp : Complex.exp L = w := by
    have h1pu : 1 + u ≠ 0 := fun h ↦ by
      have hn := norm_sub_norm_le (1 : ℂ) (-u)
      rw [norm_one, norm_neg, show (1 : ℂ) - (-u) = 1 + u by ring, h, norm_zero] at hn
      linarith
    have hre_exp : Complex.exp (Real.log (ν * R) : ℂ) = ((ν * R : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log (mul_pos hν hR_pos)]
    dsimp [L, L₀]
    rw [Complex.exp_add, Complex.exp_add, hre_exp, Complex.exp_log h1pu, ← hw_fac]
  have hlog_w : Complex.log w = L := by
    rw [← hL_exp]
    exact Complex.log_exp (by linarith [(abs_le.mp hL_im).1])
      (by linarith [(abs_le.mp hL_im).2])
  have hw_arg : |w.arg| ≤ Real.pi - δ := by
    rwa [← Complex.log_im w, hlog_w]
  have hpoly := hst w hw_norm_ge hw_arg
  let rem_log : ℂ := Complex.log (1 + u) - u
  have hrem_log : ‖rem_log‖ ≤ ‖u‖ ^ 2 := by
    have h1 := Complex.norm_log_one_add_sub_self_le (hu_le_half.trans_lt (by norm_num))
    have h2 : (1 - ‖u‖)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    exact h1.trans (by nlinarith [sq_nonneg ‖u‖])
  let P_poly : ℂ := A2 * w ^ 2 + A1 * w + A0
  have hP_exp : P_poly = A2 * z₁ ^ 2 + A1' * z₁ + P0 := by
    dsimp [P_poly, w, A1', P0, barnesDoubleGammaRayA0, A2, A1, A0]; ring
  have hdiff1 : ‖P_poly * rem_log‖ ≤
      ‖A2‖ * ‖σ₀‖ ^ 2 + ‖A1'‖ * ‖σ₀‖ ^ 2 / 2 + ‖P0‖ * ‖σ₀‖ ^ 2 / 4 := by
    rw [hP_exp, norm_mul]
    have hP_bd : ‖A2 * z₁ ^ 2 + A1' * z₁ + P0‖ ≤ ‖A2‖ * ‖z₁‖ ^ 2 + ‖A1'‖ * ‖z₁‖ + ‖P0‖ := by
      grw [norm_add_le, norm_add_le, norm_mul, norm_mul, norm_pow]
    have hru : ‖u‖ ^ 2 = ‖σ₀‖ ^ 2 / ‖z₁‖ ^ 2 := by rw [norm_div, div_pow]
    calc ‖A2 * z₁ ^ 2 + A1' * z₁ + P0‖ * ‖rem_log‖
        ≤ (‖A2‖ * ‖z₁‖ ^ 2 + ‖A1'‖ * ‖z₁‖ + ‖P0‖) * (‖σ₀‖ ^ 2 / ‖z₁‖ ^ 2) := by
            gcongr; exact hrem_log.trans_eq hru
      _ = ‖A2‖ * ‖σ₀‖ ^ 2 + ‖A1'‖ * ‖σ₀‖ ^ 2 / ‖z₁‖ + ‖P0‖ * ‖σ₀‖ ^ 2 / ‖z₁‖ ^ 2 := by
            field_simp [hz₁0]
      _ ≤ ‖A2‖ * ‖σ₀‖ ^ 2 + ‖A1'‖ * ‖σ₀‖ ^ 2 / 2 + ‖P0‖ * ‖σ₀‖ ^ 2 / 4 := by
            gcongr; nlinarith [hz₁_ge2]
  let E_tail : ℂ := A2 * σ₀ ^ 2 * u + A1' * z₁ * u + A1 * σ₀ * u + A0 * u +
    P0 * ((Real.log ν : ℂ) + (θ' : ℂ) * I) + B0
  have hE_tail_bd : ‖E_tail‖ ≤ ‖A2‖ * ‖σ₀‖ ^ 2 / 2 + ‖A1'‖ * ‖σ₀‖ + ‖A1‖ * ‖σ₀‖ / 2 +
      ‖A0‖ / 2 + ‖P0‖ * (|Real.log ν| + |θ'|) + ‖B0‖ := by
    have hzu : z₁ * u = σ₀ := by dsimp [u]; field_simp [hz₁0]
    dsimp [E_tail]
    rw [mul_assoc A1' z₁ u, hzu]
    have hlt : ‖(Real.log ν : ℂ) + (θ' : ℂ) * I‖ ≤ |Real.log ν| + |θ'| := by
      grw [norm_add_le, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_I, mul_one]
    grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le, norm_add_le,
      norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
      hlt, hu_le_half]
    linarith
  have hray := bsa_ray_re_ident (τ := τ) (θ := θ) hν hR_pos σ₀ pos
  have hS_split : (barnesDoubleGammaStirlingPoly τ w).re -
      (barnesDoubleGammaRayCoeff2Log τ ν θ * R ^ 2 * Real.log R +
        barnesDoubleGammaRayCoeff2 τ ν θ pos * R ^ 2 +
        barnesDoubleGammaRayCoeff1Log τ σ₀ ν θ pos * R * Real.log R +
        barnesDoubleGammaRayCoeff1 τ σ₀ ν θ pos * R +
        barnesDoubleGammaRayCoeff0Log τ σ₀ * Real.log R) =
      (P_poly * rem_log).re + E_tail.re := by
    have h1 : barnesDoubleGammaStirlingPoly τ w = P_poly * (L₀ + u) + B2 * w ^ 2 + B1 * w +
        P_poly * rem_log := by
      rw [barnesDoubleGammaStirlingPoly_apply, hlog_w]
      dsimp only [P_poly, L, rem_log, A2, A1, A0, B2, B1]; ring
    have hLHS : P_poly * (L₀ + u) + B2 * w ^ 2 + B1 * w =
        (A2 * (σ₀ + z₁) ^ 2 + A1 * (σ₀ + z₁) + A0) * (L₀ + σ₀ / z₁) +
          B2 * (σ₀ + z₁) ^ 2 + B1 * (σ₀ + z₁) := by
      dsimp only [P_poly, w, u]
    have hRHS_eq : E_tail =
        A2 * σ₀ ^ 2 * (σ₀ / z₁) + (2 * A2 * σ₀ + A1) * z₁ * (σ₀ / z₁) +
          A1 * σ₀ * (σ₀ / z₁) + A0 * (σ₀ / z₁) +
          (A2 * σ₀ ^ 2 + A1 * σ₀ + A0) * ((Real.log ν : ℝ) : ℂ) +
          (A2 * σ₀ ^ 2 + A1 * σ₀ + A0) * ((barnesDoubleGammaRayAngle pos θ : ℂ) * I) +
          B2 * σ₀ ^ 2 + B1 * σ₀ := by
      dsimp only [E_tail, u, A1', P0, B0, θ', barnesDoubleGammaRayA0]; ring
    have hsub : (P_poly * (L₀ + u) + B2 * w ^ 2 + B1 * w).re -
        (barnesDoubleGammaRayCoeff2Log τ ν θ * R ^ 2 * Real.log R +
          barnesDoubleGammaRayCoeff2 τ ν θ pos * R ^ 2 +
          barnesDoubleGammaRayCoeff1Log τ σ₀ ν θ pos * R * Real.log R +
          barnesDoubleGammaRayCoeff1 τ σ₀ ν θ pos * R +
          barnesDoubleGammaRayCoeff0Log τ σ₀ * Real.log R) = E_tail.re := by
      rw [hLHS, hRHS_eq]; linarith [hray]
    rw [h1, Complex.add_re]; linarith [hsub]
  rw [hw_eq]
  have htot := abs_add_le
    (Real.log ‖barnesDoubleGamma τ w‖ - (barnesDoubleGammaStirlingPoly τ w).re)
    ((barnesDoubleGammaStirlingPoly τ w).re -
      (barnesDoubleGammaRayCoeff2Log τ ν θ * R ^ 2 * Real.log R +
        barnesDoubleGammaRayCoeff2 τ ν θ pos * R ^ 2 +
        barnesDoubleGammaRayCoeff1Log τ σ₀ ν θ pos * R * Real.log R +
        barnesDoubleGammaRayCoeff1 τ σ₀ ν θ pos * R +
        barnesDoubleGammaRayCoeff0Log τ σ₀ * Real.log R))
  rw [sub_add_sub_cancel] at htot
  have hS_bd : |(barnesDoubleGammaStirlingPoly τ w).re -
      (barnesDoubleGammaRayCoeff2Log τ ν θ * R ^ 2 * Real.log R +
        barnesDoubleGammaRayCoeff2 τ ν θ pos * R ^ 2 +
        barnesDoubleGammaRayCoeff1Log τ σ₀ ν θ pos * R * Real.log R +
        barnesDoubleGammaRayCoeff1 τ σ₀ ν θ pos * R +
        barnesDoubleGammaRayCoeff0Log τ σ₀ * Real.log R)| ≤ C_rem := by
    rw [hS_split]
    refine (abs_add_le _ _).trans ?_
    have h1 := (Complex.abs_re_le_norm _).trans hdiff1
    have h2 := (Complex.abs_re_le_norm _).trans hE_tail_bd
    dsimp only [C_rem]; linarith
  linarith

/-- Shifted-ray expansion along `σ ± ν * (c + R * exp (θ * I))` with `σ_± = σ ± c * ν`, matching
`log |G(σ ± ν s; τ)|` up to `O(1)`. -/
theorem exists_abs_log_norm_barnesDoubleGamma_shift_ray_le {τ ν c θ : ℝ} (hτ : 0 < τ)
    (hν : 0 < ν) (hθπ : |θ| < Real.pi) (σ : ℂ) (pos : Bool) (hpos : pos = true ∨ θ ≠ 0) :
    let σ₀ : ℂ := σ + (if pos then ((c * ν : ℝ) : ℂ) else -((c * ν : ℝ) : ℂ))
    ∃ R₀ ≥ (2 : ℝ), ∃ C > 0, ∀ R : ℝ, R₀ ≤ R →
      |Real.log ‖barnesDoubleGamma τ
          (σ + (if pos then (ν : ℂ) else -(ν : ℂ)) *
            ((c : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * I)))‖ -
        (barnesDoubleGammaRayCoeff2Log τ ν θ * R ^ 2 * Real.log R +
          barnesDoubleGammaRayCoeff2 τ ν θ pos * R ^ 2 +
          barnesDoubleGammaRayCoeff1Log τ σ₀ ν θ pos * R * Real.log R +
          barnesDoubleGammaRayCoeff1 τ σ₀ ν θ pos * R +
          barnesDoubleGammaRayCoeff0Log τ σ₀ * Real.log R)| ≤ C := by
  intro σ₀
  obtain ⟨R₀, hR₀, C, hC, hbd⟩ :=
    exists_abs_log_norm_barnesDoubleGamma_add_ray_le hτ hν hθπ σ₀ pos hpos
  refine ⟨R₀, hR₀, C, hC, fun R hR ↦ ?_⟩
  have heq : σ + (if pos then (ν : ℂ) else -(ν : ℂ)) *
      ((c : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * I)) =
      σ₀ + (if pos then (ν : ℂ) else -(ν : ℂ)) * (R : ℂ) * Complex.exp ((θ : ℂ) * I) := by
    dsimp only [σ₀]; cases pos <;> simp <;> ring
  rw [heq]
  exact hbd R hR

/-! ### Horizontal-line shift-reflection identity and `O(R)` asymptotics -/

private theorem bsa_abs_sinh_im_le_norm_sin (w : ℂ) : |Real.sinh w.im| ≤ ‖Complex.sin w‖ := by
  rw [← abs_norm (Complex.sin w), ← sq_le_sq, Complex.sin_eq]
  have h1 : Real.sinh w.im ^ 2 = (Real.sin w.re ^ 2 + Real.cos w.re ^ 2) * Real.sinh w.im ^ 2 := by
    rw [Real.sin_sq_add_cos_sq, one_mul]
  have h2 : ‖(Complex.sin w.re : ℂ) * Complex.cosh w.im +
      Complex.cos w.re * Complex.sinh w.im * I‖ ^ 2 =
      Real.sin w.re ^ 2 * Real.cosh w.im ^ 2 + Real.cos w.re ^ 2 * Real.sinh w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im,
      Complex.sinh_ofReal_re, Complex.sinh_ofReal_im]; ring
  rw [h2, h1]
  have hs : Real.sinh w.im ^ 2 ≤ Real.cosh w.im ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq w.im]
  nlinarith [sq_nonneg (Real.sin w.re)]

private theorem bsa_norm_sin_le_cosh_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.cosh w.im := by
  have hc0 : 0 ≤ Real.cosh w.im := (Real.cosh_pos w.im).le
  rw [← abs_of_nonneg hc0, ← abs_norm (Complex.sin w), ← sq_le_sq, Complex.sin_eq]
  have h2 : ‖(Complex.sin w.re : ℂ) * Complex.cosh w.im +
      Complex.cos w.re * Complex.sinh w.im * I‖ ^ 2 =
      Real.sin w.re ^ 2 * Real.cosh w.im ^ 2 + Real.cos w.re ^ 2 * Real.sinh w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im,
      Complex.sinh_ofReal_re, Complex.sinh_ofReal_im]; ring
  have h1 : Real.cosh w.im ^ 2 = (Real.sin w.re ^ 2 + Real.cos w.re ^ 2) * Real.cosh w.im ^ 2 := by
    rw [Real.sin_sq_add_cos_sq, one_mul]
  rw [h2, h1]
  have hs : Real.sinh w.im ^ 2 ≤ Real.cosh w.im ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq w.im]
  nlinarith [sq_nonneg (Real.cos w.re)]

private theorem bsa_barnesDoubleGamma_ne_zero_of_im_ne_zero {τ : ℝ} (hτ : 0 < τ) {w : ℂ}
    (hw : w.im ≠ 0) : barnesDoubleGamma τ w ≠ 0 :=
  barnesDoubleGamma_ne_zero hτ fun m n h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.natCast_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, neg_zero, add_zero] at him
    exact hw him

/-- Exact shift-reflection identity reducing `G(z; τ)` at negative real parts (`Im z ≠ 0`) to
`G(τ + 1 - z; τ)` in the right half-plane times an explicit trigonometric reflection product. -/
theorem barnesDoubleGamma_shift_reflection {τ : ℝ} (hτ : 0 < τ) {z : ℂ} (hz : z.im ≠ 0) (N : ℕ) :
    barnesDoubleGamma τ z =
      (barnesDoubleGamma τ (z + N) / barnesDoubleGamma τ (τ + 1 - z - N)) *
        barnesDoubleGamma τ (τ + 1 - z) *
        ∏ k ∈ Finset.range N, Complex.sin (Real.pi * (z + k) / τ) / Real.pi := by
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have him_ne {w : ℂ} (hw : w.im ≠ 0) : ∀ j ∈ Finset.range N, ∀ m : ℕ,
      w + (j : ℂ) ≠ -(m : ℂ) * (τ : ℂ) := fun j _ m h ↦ hw (by
    have := congrArg Complex.im h
    simpa [Complex.add_im, Complex.natCast_im, Complex.mul_im, Complex.neg_im,
      Complex.ofReal_im] using this)
  have h1 := Complex.barnesDoubleGamma_add_nat hτ N (him_ne hz)
  have hw_im : ((τ : ℂ) + 1 - z - (N : ℂ)).im ≠ 0 := by
    simpa [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.natCast_im] using
      neg_ne_zero.mpr hz
  have h2 := Complex.barnesDoubleGamma_add_nat hτ N (him_ne hw_im)
  have hw_add : ((τ : ℂ) + 1 - z - (N : ℂ)) + (N : ℂ) = (τ : ℂ) + 1 - z := by ring
  rw [hw_add] at h2
  have hprod_rev : (∏ j ∈ Finset.range N,
      Complex.Gamma ((((τ : ℂ) + 1 - z - (N : ℂ)) + (j : ℂ)) / (τ : ℂ))) =
      ∏ k ∈ Finset.range N, Complex.Gamma (1 - (z + (k : ℂ)) / (τ : ℂ)) := by
    have hstep : ∀ j ∈ Finset.range N,
        (((τ : ℂ) + 1 - z - (N : ℂ)) + (j : ℂ)) / (τ : ℂ) =
          1 - (z + ((N - 1 - j : ℕ) : ℂ)) / (τ : ℂ) := fun j hj ↦ by
      have hjN : j ≤ N - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
      rw [Nat.cast_sub hjN]
      have h1N : 1 ≤ N := Nat.one_le_of_lt (Finset.mem_range.mp hj)
      rw [Nat.cast_sub h1N]
      field_simp [hτC]; ring
    rw [Finset.prod_congr rfl fun j hj ↦ congrArg Complex.Gamma (hstep j hj),
      Finset.prod_range_reflect (fun k : ℕ ↦ Complex.Gamma (1 - (z + (k : ℂ)) / (τ : ℂ))) N]
  rw [hprod_rev] at h2
  have hmul : barnesDoubleGamma τ (z + N) * barnesDoubleGamma τ (τ + 1 - z) =
      barnesDoubleGamma τ z * barnesDoubleGamma τ (τ + 1 - z - N) *
        ∏ k ∈ Finset.range N, (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (z + k) / (τ : ℂ)) := by
    calc barnesDoubleGamma τ (z + N) * barnesDoubleGamma τ (τ + 1 - z)
        = (barnesDoubleGamma τ z * ∏ k ∈ Finset.range N, Complex.Gamma ((z + k) / (τ : ℂ))) *
            (barnesDoubleGamma τ (τ + 1 - z - N) *
              ∏ k ∈ Finset.range N, Complex.Gamma (1 - (z + k) / (τ : ℂ))) := by rw [h1, h2]
      _ = barnesDoubleGamma τ z * barnesDoubleGamma τ (τ + 1 - z - N) *
            ∏ k ∈ Finset.range N,
              (Complex.Gamma ((z + k) / (τ : ℂ)) * Complex.Gamma (1 - (z + k) / (τ : ℂ))) := by
            rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      _ = _ := by
            congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
            rw [Complex.Gamma_mul_Gamma_one_sub, mul_div_assoc']
  have hden0 : barnesDoubleGamma τ (τ + 1 - z - N) ≠ 0 :=
    bsa_barnesDoubleGamma_ne_zero_of_im_ne_zero hτ hw_im
  have hsin_ne : ∀ k ∈ Finset.range N,
      Complex.sin ((Real.pi : ℂ) * (z + k) / (τ : ℂ)) ≠ 0 := fun k _ h ↦ by
    have him0 : ((Real.pi : ℂ) * (z + k) / (τ : ℂ)).im ≠ 0 := by
      rw [Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.add_im, Complex.natCast_im, add_zero]
      exact div_ne_zero (mul_ne_zero Real.pi_ne_zero hz) hτ.ne'
    have hpos := bsa_abs_sinh_im_le_norm_sin ((Real.pi : ℂ) * (z + k) / (τ : ℂ))
    rw [h, norm_zero, abs_nonpos_iff, Real.sinh_eq_zero] at hpos
    exact him0 hpos
  have hprod_id : (∏ k ∈ Finset.range N,
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (z + k) / (τ : ℂ))) *
      (∏ k ∈ Finset.range N,
        Complex.sin ((Real.pi : ℂ) * (z + k) / (τ : ℂ)) / (Real.pi : ℂ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k hk ↦ by
      rw [div_mul_div_cancel₀ (hsin_ne k hk), div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  have hRHS := congrArg (· * ∏ k ∈ Finset.range N,
    Complex.sin ((Real.pi : ℂ) * (z + k) / (τ : ℂ)) / (Real.pi : ℂ)) hmul
  rw [mul_assoc (barnesDoubleGamma τ z * barnesDoubleGamma τ (τ + 1 - z - N)), hprod_id,
    mul_one] at hRHS
  have hdiv := congrArg (· / barnesDoubleGamma τ (τ + 1 - z - N)) hRHS.symm
  rw [mul_div_cancel_right₀ _ hden0] at hdiv
  refine hdiv.trans ?_; ring

/-- Horizontal-line `O(R)` asymptotic along `Im z = y ≠ 0` as `Re z → -∞`:
`|log ‖G(x₀ - R + y i; τ)‖ - (a₂ R^2 log R + b₂ R^2 - (2 a₂ x₀ + a₁) R log R + Re A₀ log R)| ≤ C R`
where `A₀ = A₀(τ, x₀ + y i)` for all `R ≥ 2`. -/
theorem exists_abs_log_norm_barnesDoubleGamma_horizontal_le {τ x₀ y : ℝ} (hτ : 0 < τ)
    (hy : y ≠ 0) :
    ∃ C > 0, ∀ R : ℝ, 2 ≤ R →
      |Real.log ‖barnesDoubleGamma τ ((x₀ - R : ℝ) + (y : ℂ) * I)‖ -
        (Real.barnesDoubleGammaStirlingA2 τ * R ^ 2 * Real.log R +
          Real.barnesDoubleGammaStirlingB2 τ * R ^ 2 -
          (2 * Real.barnesDoubleGammaStirlingA2 τ * x₀ +
            Real.barnesDoubleGammaStirlingA1 τ) * R * Real.log R +
          (Real.barnesDoubleGammaStirlingA2 τ * (x₀ ^ 2 - y ^ 2) +
            Real.barnesDoubleGammaStirlingA1 τ * x₀ +
            Real.barnesDoubleGammaStirlingA0 τ) * Real.log R)| ≤ C * R := by
  let σ' : ℂ := ((τ + 1 - x₀ : ℝ) : ℂ) - (y : ℂ) * I
  obtain ⟨R₀_ray, hR₀_ray, C_ray, hC_ray, hray⟩ :=
    exists_abs_log_norm_barnesDoubleGamma_add_ray_le hτ zero_lt_one
      (by simpa using Real.pi_pos : |(0 : ℝ)| < Real.pi) σ' true (Or.inl rfl)
  let R₀ : ℝ := max 2 R₀_ray
  have hcomp_band {a b y₀ : ℝ} (hab : a ≤ b) (hy₀ : y₀ ≠ 0) :
      ∃ M : ℝ, 0 < M ∧
        ∀ t ∈ Icc a b, |Real.log ‖barnesDoubleGamma τ ((t : ℂ) + (y₀ : ℂ) * I)‖| ≤ M := by
    have hcont : Continuous fun t : ℝ ↦ |Real.log ‖barnesDoubleGamma τ ((t : ℂ) + (y₀ : ℂ) * I)‖| :=
      ((continuous_barnesDoubleGamma τ).comp
        (Complex.continuous_ofReal.add continuous_const)).norm.log (fun t ↦ norm_ne_zero_iff.mpr
          (bsa_barnesDoubleGamma_ne_zero_of_im_ne_zero hτ (by
            simpa [Complex.add_im, Complex.ofReal_im] using hy₀))) |>.abs
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hcont.continuousOn
    exact ⟨max 1 |Real.log ‖barnesDoubleGamma τ ((t₀ : ℂ) + (y₀ : ℂ) * I)‖|,
      lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun t ht ↦ (ht₀ ht).trans (le_max_right _ _)⟩
  obtain ⟨M₁, hM₁, hbd1⟩ := hcomp_band (by linarith : x₀ - 1 ≤ x₀) hy
  obtain ⟨M₂, hM₂, hbd2⟩ := hcomp_band (by linarith : τ + 1 - x₀ ≤ τ + 2 - x₀) (neg_ne_zero.mpr hy)
  let T : ℝ → ℝ := fun R ↦ Real.barnesDoubleGammaStirlingA2 τ * R ^ 2 * Real.log R +
    Real.barnesDoubleGammaStirlingB2 τ * R ^ 2 -
    (2 * Real.barnesDoubleGammaStirlingA2 τ * x₀ + Real.barnesDoubleGammaStirlingA1 τ) *
      R * Real.log R +
    (Real.barnesDoubleGammaStirlingA2 τ * (x₀ ^ 2 - y ^ 2) +
      Real.barnesDoubleGammaStirlingA1 τ * x₀ + Real.barnesDoubleGammaStirlingA0 τ) * Real.log R
  let f_lo : ℝ → ℝ := fun R ↦ |Real.log ‖barnesDoubleGamma τ ((x₀ - R : ℝ) + (y : ℂ) * I)‖ - T R|
  have hf_lo_cont : ContinuousOn f_lo (Icc 2 R₀) := by
    have hG : ContinuousOn (fun R : ℝ ↦
        Real.log ‖barnesDoubleGamma τ ((x₀ - R : ℝ) + (y : ℂ) * I)‖) (Icc 2 R₀) :=
      (((continuous_barnesDoubleGamma τ).comp
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).add
          continuous_const)).norm.log (fun R ↦ norm_ne_zero_iff.mpr
            (bsa_barnesDoubleGamma_ne_zero_of_im_ne_zero hτ (by
              simpa [Complex.add_im, Complex.ofReal_im] using hy)))).continuousOn
    have hlogR : ContinuousOn Real.log (Icc 2 R₀) :=
      Real.continuousOn_log.mono fun R hR ↦ ne_of_gt (by linarith [hR.1])
    have hT_cont : ContinuousOn T (Icc 2 R₀) :=
      ((((continuousOn_const.mul (continuousOn_id.pow 2)).mul hlogR).add
        (continuousOn_const.mul (continuousOn_id.pow 2))).sub
        ((continuousOn_const.mul continuousOn_id).mul hlogR)).add
        (continuousOn_const.mul hlogR)
    exact (hG.sub hT_cont).abs
  obtain ⟨r_lo, _, hr_lo⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨2, left_mem_Icc.mpr (le_max_left _ _)⟩ hf_lo_cont
  let C_lo : ℝ := max 0 (f_lo r_lo)
  let s_min : ℝ := |Real.sinh (Real.pi * y / τ)| / Real.pi
  let s_max : ℝ := Real.cosh (Real.pi * y / τ) / Real.pi
  let M₃ : ℝ := max |Real.log s_min| |Real.log s_max|
  let c1_ray : ℝ := barnesDoubleGammaRayCoeff1 τ σ' 1 0 true
  let C : ℝ := max (C_lo / 2) ((M₁ + M₂) / 2 + M₃ + |c1_ray| + C_ray / 2) + 1
  refine ⟨C, by positivity, fun R hR ↦ ?_⟩
  by_cases hR₀ : R ≤ R₀
  · have hle : f_lo R ≤ C_lo := (hr_lo ⟨hR, hR₀⟩).trans (le_max_right _ _)
    calc f_lo R ≤ C_lo := hle
      _ = (C_lo / 2) * 2 := by ring
      _ ≤ (C_lo / 2) * R := mul_le_mul_of_nonneg_left hR (by positivity)
      _ ≤ C * R := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) (by linarith)
  · push Not at hR₀
    have hR₀_le : R₀_ray ≤ R := (le_max_right _ _).trans hR₀.le
    let z : ℂ := ((x₀ - R : ℝ) : ℂ) + (y : ℂ) * I
    have hz_im : z.im ≠ 0 := by simpa [z, Complex.add_im, Complex.ofReal_im] using hy
    let N : ℕ := Nat.floor R
    have hN_le : (N : ℝ) ≤ R := Nat.floor_le (by linarith)
    have hR_lt_N : R - 1 < (N : ℝ) := by linarith [Nat.lt_floor_add_one R]
    have hrefl := barnesDoubleGamma_shift_reflection hτ hz_im N
    have hG_zN : barnesDoubleGamma τ (z + N) ≠ 0 :=
      bsa_barnesDoubleGamma_ne_zero_of_im_ne_zero hτ (by
        simpa [Complex.add_im, Complex.natCast_im] using hz_im)
    have hG_wN : barnesDoubleGamma τ (τ + 1 - z - N) ≠ 0 :=
      bsa_barnesDoubleGamma_ne_zero_of_im_ne_zero hτ (by
        simpa [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.natCast_im] using
          neg_ne_zero.mpr hz_im)
    have hG_w : barnesDoubleGamma τ (τ + 1 - z) ≠ 0 :=
      bsa_barnesDoubleGamma_ne_zero_of_im_ne_zero hτ (by
        simpa [Complex.sub_im, Complex.add_im, Complex.ofReal_im] using neg_ne_zero.mpr hz_im)
    have hsin_ne : ∀ k ∈ Finset.range N,
        Complex.sin (Real.pi * (z + k) / τ) / Real.pi ≠ 0 := fun k _ h ↦ by
      have him0 : ((Real.pi : ℂ) * (z + k) / (τ : ℂ)).im = Real.pi * y / τ := by
        rw [Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Complex.add_im, Complex.natCast_im, add_zero]
        have : z.im = y := by simp [z, Complex.add_im, Complex.ofReal_im]
        rw [this]
      have hpos := bsa_abs_sinh_im_le_norm_sin ((Real.pi : ℂ) * (z + k) / (τ : ℂ))
      have h0 : Complex.sin (Real.pi * (z + k) / τ) = 0 :=
        div_eq_zero_iff.mp h |>.resolve_right (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      rw [h0, norm_zero, abs_nonpos_iff, Real.sinh_eq_zero, him0] at hpos
      exact div_ne_zero (mul_ne_zero Real.pi_ne_zero hy) hτ.ne' hpos
    have hprod_ne : (∏ k ∈ Finset.range N, Complex.sin (Real.pi * (z + k) / τ) / Real.pi) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hsin_ne
    have hlog_eq : Real.log ‖barnesDoubleGamma τ z‖ =
        Real.log ‖barnesDoubleGamma τ (z + N)‖ -
          Real.log ‖barnesDoubleGamma τ (τ + 1 - z - N)‖ +
          Real.log ‖barnesDoubleGamma τ (τ + 1 - z)‖ +
          ∑ k ∈ Finset.range N, Real.log ‖Complex.sin (Real.pi * (z + k) / τ) / Real.pi‖ := by
      rw [hrefl, norm_mul, norm_mul, norm_div, Real.log_mul (mul_ne_zero (div_ne_zero
            (norm_ne_zero_iff.mpr hG_zN) (norm_ne_zero_iff.mpr hG_wN))
            (norm_ne_zero_iff.mpr hG_w)) (norm_ne_zero_iff.mpr hprod_ne),
        Real.log_mul (div_ne_zero (norm_ne_zero_iff.mpr hG_zN) (norm_ne_zero_iff.mpr hG_wN))
            (norm_ne_zero_iff.mpr hG_w),
        Real.log_div (norm_ne_zero_iff.mpr hG_zN) (norm_ne_zero_iff.mpr hG_wN),
        Complex.norm_prod, Real.log_prod fun k hk ↦ norm_ne_zero_iff.mpr (hsin_ne k hk)]
    have h_zN_eq : z + N = (((x₀ - R + (N : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) := by
      dsimp [z]; push_cast; ring
    have h_wN_eq : τ + 1 - z - N = (((τ + 1 - x₀ + R - (N : ℝ) : ℝ) : ℂ) +
        ((-y : ℝ) : ℂ) * I) := by
      dsimp [z]; push_cast; ring
    have h1_bd : |Real.log ‖barnesDoubleGamma τ (z + N)‖| ≤ M₁ := by
      rw [h_zN_eq]; exact hbd1 (x₀ - R + N) ⟨by linarith, by linarith⟩
    have h2_bd : |Real.log ‖barnesDoubleGamma τ (τ + 1 - z - N)‖| ≤ M₂ := by
      rw [h_wN_eq]; exact hbd2 (τ + 1 - x₀ + R - N) ⟨by linarith, by linarith⟩
    have hs_min_pos : 0 < s_min := div_pos
      (abs_pos.mpr (mt Real.sinh_eq_zero.mp
        (div_ne_zero (mul_ne_zero Real.pi_ne_zero hy) hτ.ne')))
      Real.pi_pos
    have hs_max_pos : 0 < s_max := div_pos (Real.cosh_pos _) Real.pi_pos
    have hsin_bd : |∑ k ∈ Finset.range N,
        Real.log ‖Complex.sin (Real.pi * (z + k) / τ) / Real.pi‖| ≤ M₃ * R := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ k ∈ Finset.range N,
          |Real.log ‖Complex.sin (Real.pi * (z + k) / τ) / Real.pi‖| ≤ M₃ := fun k hk ↦ by
        have him0 : ((Real.pi : ℂ) * (z + k) / (τ : ℂ)).im = Real.pi * y / τ := by
          rw [Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, Complex.add_im, Complex.natCast_im, add_zero]
          have : z.im = y := by simp [z, Complex.add_im, Complex.ofReal_im]
          rw [this]
        have hlo : s_min ≤ ‖Complex.sin (Real.pi * (z + k) / τ) / Real.pi‖ := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
          exact div_le_div_of_nonneg_right
            (him0 ▸ bsa_abs_sinh_im_le_norm_sin ((Real.pi : ℂ) * (z + k) / (τ : ℂ)))
            Real.pi_pos.le
        have hhi : ‖Complex.sin (Real.pi * (z + k) / τ) / Real.pi‖ ≤ s_max := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
          exact div_le_div_of_nonneg_right
            (him0 ▸ bsa_norm_sin_le_cosh_im ((Real.pi : ℂ) * (z + k) / (τ : ℂ)))
            Real.pi_pos.le
        rw [abs_le]
        constructor
        · have h1 := (Real.log_le_log hs_min_pos hlo).trans' (neg_abs_le (Real.log s_min))
          linarith [le_max_left |Real.log s_min| |Real.log s_max|]
        · have h1 := (Real.log_le_log (norm_pos_iff.mpr (hsin_ne k hk)) hhi).trans
            (le_abs_self (Real.log s_max))
          linarith [le_max_right |Real.log s_min| |Real.log s_max|]
      calc (∑ k ∈ Finset.range N,
              |Real.log ‖Complex.sin (Real.pi * (z + k) / τ) / Real.pi‖|)
          ≤ ∑ _k ∈ Finset.range N, M₃ := Finset.sum_le_sum hterm
        _ = (N : ℝ) * M₃ := by simp
        _ ≤ R * M₃ := mul_le_mul_of_nonneg_right hN_le (by positivity)
        _ = M₃ * R := mul_comm R M₃
    have h_w_eq : (τ : ℂ) + 1 - z = σ' + (R : ℂ) := by
      dsimp [z, σ']; push_cast; ring
    have hT_eq : barnesDoubleGammaRayCoeff2Log τ 1 0 * R ^ 2 * Real.log R +
        barnesDoubleGammaRayCoeff2 τ 1 0 true * R ^ 2 +
        barnesDoubleGammaRayCoeff1Log τ σ' 1 0 true * R * Real.log R +
        barnesDoubleGammaRayCoeff0Log τ σ' * Real.log R = T R := by
      have hre_A1 : (barnesDoubleGammaRayA1 τ σ' 1).re =
          -(2 * Real.barnesDoubleGammaStirlingA2 τ * x₀ + Real.barnesDoubleGammaStirlingA1 τ) := by
        rw [barnesDoubleGammaRayA1_def]
        simp only [Complex.ofReal_one, one_mul, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
          Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul,
          σ', Complex.sub_re, Complex.I_re, Complex.I_im, mul_one]
        rw [Real.barnesDoubleGammaStirlingA2_def, Real.barnesDoubleGammaStirlingA1_def]
        field_simp [hτ.ne']; ring
      have hre_A0 : (barnesDoubleGammaRayA0 τ σ').re =
          Real.barnesDoubleGammaStirlingA2 τ * (x₀ ^ 2 - y ^ 2) +
            Real.barnesDoubleGammaStirlingA1 τ * x₀ + Real.barnesDoubleGammaStirlingA0 τ := by
        rw [barnesDoubleGammaRayA0_def]
        simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, σ',
          mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_sub]
        rw [Real.barnesDoubleGammaStirlingA2_def, Real.barnesDoubleGammaStirlingA1_def]
        field_simp [hτ.ne']; ring
      rw [barnesDoubleGammaRayCoeff2Log_def, barnesDoubleGammaRayCoeff2_def,
        barnesDoubleGammaRayCoeff1Log_def, barnesDoubleGammaRayCoeff0Log_def]
      simp only [one_pow, one_mul, mul_zero, Real.cos_zero, Real.log_one, Real.sin_zero,
        ↓reduceIte, hre_A1, hre_A0, sub_zero, add_zero]
      dsimp only [T]; ring
    have hray_bd := hray R hR₀_le
    simp only [↓reduceIte, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul,
      Complex.exp_zero, mul_one] at hray_bd
    rw [← h_w_eq] at hray_bd
    have hdiff_w : |Real.log ‖barnesDoubleGamma τ (τ + 1 - z)‖ - T R| ≤
        |c1_ray| * R + C_ray := by
      have h1 : Real.log ‖barnesDoubleGamma τ (τ + 1 - z)‖ - T R =
          (Real.log ‖barnesDoubleGamma τ (τ + 1 - z)‖ -
            (barnesDoubleGammaRayCoeff2Log τ 1 0 * R ^ 2 * Real.log R +
              barnesDoubleGammaRayCoeff2 τ 1 0 true * R ^ 2 +
              barnesDoubleGammaRayCoeff1Log τ σ' 1 0 true * R * Real.log R +
              c1_ray * R +
              barnesDoubleGammaRayCoeff0Log τ σ' * Real.log R)) + c1_ray * R := by
        rw [← hT_eq]; dsimp only [c1_ray]; ring
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (show 0 ≤ R by linarith)]
      dsimp only [c1_ray] at hray_bd ⊢
      linarith
    have htot : Real.log ‖barnesDoubleGamma τ z‖ - T R =
        Real.log ‖barnesDoubleGamma τ (z + N)‖ -
          Real.log ‖barnesDoubleGamma τ (τ + 1 - z - N)‖ +
          (Real.log ‖barnesDoubleGamma τ (τ + 1 - z)‖ - T R) +
          ∑ k ∈ Finset.range N, Real.log ‖Complex.sin (Real.pi * (z + k) / τ) / Real.pi‖ := by
      rw [hlog_eq]; ring
    dsimp only [z] at htot
    rw [htot]
    have h_one_le : 1 ≤ R / 2 := by linarith
    calc |Real.log ‖barnesDoubleGamma τ (z + N)‖ -
            Real.log ‖barnesDoubleGamma τ (τ + 1 - z - N)‖ +
            (Real.log ‖barnesDoubleGamma τ (τ + 1 - z)‖ - T R) +
            ∑ k ∈ Finset.range N, Real.log ‖Complex.sin (Real.pi * (z + k) / τ) / Real.pi‖|
        ≤ |Real.log ‖barnesDoubleGamma τ (z + N)‖| +
            |Real.log ‖barnesDoubleGamma τ (τ + 1 - z - N)‖| +
            |Real.log ‖barnesDoubleGamma τ (τ + 1 - z)‖ - T R| +
            |∑ k ∈ Finset.range N, Real.log ‖Complex.sin (Real.pi * (z + k) / τ) / Real.pi‖| := by
              grw [abs_add_le, abs_add_le, abs_sub]
      _ ≤ M₁ + M₂ + (|c1_ray| * R + C_ray) + M₃ * R := by
            gcongr
      _ = (M₁ + M₂ + C_ray) * 1 + (|c1_ray| + M₃) * R := by ring
      _ ≤ (M₁ + M₂ + C_ray) * (R / 2) + (|c1_ray| + M₃) * R := by
            gcongr
      _ = ((M₁ + M₂) / 2 + M₃ + |c1_ray| + C_ray / 2) * R := by ring
      _ ≤ C * R := mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) (by linarith)

end Complex
