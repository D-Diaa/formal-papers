/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SphereHelmholtz.Distributional

import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Polar Mass, Non-negativity, Monotonicity, Positivity, and Moment Bounds for Helmholtz Kernels

Establishes the geodesic polar mass normalization, singular blowup at `0⁺`, global
non-negativity, radial monotonicity on `(0, π]`, off-diagonal strict positivity, and uniform
short-range scaled first and second geodesic moment bounds for `SphereHelmholtz.helmholtzKernel`
on unit round spheres `Sⁿ` (`2 ≤ n`, `0 < ε`).

## Main declarations

* `SphereHelmholtz.integrableOn_sin_pow_mul_helmholtzRadialProfile`,
  `SphereHelmholtz.integral_sin_pow_mul_helmholtzRadialProfile`: geodesic polar mass normalization.
* `SphereHelmholtz.tendsto_helmholtzInnerSeq_nhdsLT_one`,
  `SphereHelmholtz.tendsto_helmholtzRadialProfile_nhdsGT_zero`: singular `0⁺` blowup.
* `SphereHelmholtz.helmholtzInnerSeq_nonneg`, `SphereHelmholtz.helmholtzRadialProfile_nonneg`,
  `SphereHelmholtz.helmholtzKernel_nonneg`, `SphereHelmholtz.monotoneOn_helmholtzInnerSeq`,
  `SphereHelmholtz.antitoneOn_helmholtzRadialProfile`: non-negativity and radial monotonicity.
* `SphereHelmholtz.helmholtzInnerSeq_pos`, `SphereHelmholtz.helmholtzRadialProfile_pos`,
  `SphereHelmholtz.helmholtzKernel_pos_of_ne`: strict positivity on `(0, π]` and off the diagonal.
* `SphereHelmholtz.integral_one_sub_inner_div_sq_mul_helmholtzKernel`,
  `SphereHelmholtz.integrable_sphereDist_sq_div_sq_mul_helmholtzKernel`,
  `SphereHelmholtz.integral_sphereDist_sq_div_sq_mul_helmholtzKernel_le`,
  `SphereHelmholtz.integrable_sphereDist_div_mul_helmholtzKernel`,
  `SphereHelmholtz.integral_sphereDist_div_mul_helmholtzKernel_le`,
  `SphereHelmholtz.integral_sphereDist_div_mul_helmholtzKernel_pos`: uniform short-range scaled
  first and second moment bounds.
* `SphereHelmholtz.helmholtzKernel_sphereTwo_pos_witness`,
  `SphereHelmholtz.helmholtzKernel_sphereTwo_moments_witness`: concrete `S²` realizations.
-/

public section

open MeasureTheory Metric Module Set Filter Function
open scoped ENNReal InnerProductSpace Manifold Real Topology

noncomputable section

namespace SphereHelmholtz

/-! ### Section 1: Geodesic Polar Mass Normalization -/

section PolarMass

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Integrability of `r ↦ (sin r)^{n - 1} k_ε(r)` on `(0, π)` for `2 ≤ n` and `0 < ε`. -/
theorem integrableOn_sin_pow_mul_helmholtzRadialProfile {n : ℕ} (hn : 2 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun r : ℝ ↦ Real.sin r ^ (n - 1) * helmholtzRadialProfile n ε r)
      (Set.Ioo 0 Real.pi) := by
  let y₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hint := integrable_helmholtzKernel (E := EuclideanSpace ℝ (Fin (n + 1))) hn hε y₀
  simp_rw [helmholtzKernel_def] at hint
  rw [TauCeti.integrable_comp_sphereDist_riemannianVolume_iff (by omega : 1 ≤ n) y₀] at hint
  simpa only [smul_eq_mul] using hint

/-- **Geodesic polar mass normalization:** for `2 ≤ n` and `0 < ε`,
`σ_{n - 1} ∫₀^π (sin r)^{n - 1} k_ε(r) dr = 1`. -/
theorem integral_sin_pow_mul_helmholtzRadialProfile {n : ℕ} (hn : 2 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    TauCeti.roundSphereVolume (n - 1) *
        ∫ r in Set.Ioo 0 Real.pi, Real.sin r ^ (n - 1) * helmholtzRadialProfile n ε r = 1 := by
  let y₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have h1 := integral_helmholtzKernel_eq_one (E := EuclideanSpace ℝ (Fin (n + 1))) hn hε y₀
  simp_rw [helmholtzKernel_def] at h1
  rw [TauCeti.integral_comp_sphereDist_riemannianVolume (by omega : 1 ≤ n) y₀] at h1
  simpa only [smul_eq_mul] using h1

end PolarMass

/-! ### Section 2: Singular Limit at `0⁺`, Non-negativity, Monotonicity, and Positivity -/

section Qualitative

private lemma alpha_pos {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < ((n : ℝ) - 1) / 2 := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma half_le_alpha {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma cosh_sub_one_le_two_mul_sq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.cosh s - 1 ≤ 2 * s ^ 2 := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-1 / 2 : ℝ)
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg] at h1
    have h2 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
    exact ((le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2)
      (Real.exp_pos (1 / 2 : ℝ))).mp h2).trans_eq (by norm_num)
  have hexp1 : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hcosh1 : Real.cosh 1 ≤ 5 / 2 := by
    rw [Real.cosh_eq]; linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
  have hcosh_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, Real.cosh u ≤ 5 / 2 := fun u hu ↦
    (Real.cosh_le_cosh.mpr (by simpa [abs_of_nonneg hu.1] using hu.2)).trans hcosh1
  have hsinh_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, Real.sinh u ≤ 4 * u := fun u hu ↦ by
    let g₁ : ℝ → ℝ := fun t ↦ 4 * t - Real.sinh t
    have hm := monotoneOn_of_deriv_nonneg (f := g₁) (convex_Icc 0 1)
      (continuous_const.mul continuous_id |>.sub Real.continuous_sinh).continuousOn
      (Differentiable.differentiableOn (by fun_prop)) fun t ht ↦ by
        have hd : HasDerivAt g₁ (4 - Real.cosh t) t := by
          convert ((hasDerivAt_const t (4 : ℝ)).mul (hasDerivAt_id t)).sub
            (Real.hasDerivAt_sinh t) using 1
          · ext u; simp [g₁]
          · ring
        rw [hd.deriv]; linarith [hcosh_le t (interior_subset ht)]
    have h0 := hm (mem_Icc.mpr ⟨le_rfl, zero_le_one⟩) (mem_Icc.mpr hu) hu.1
    dsimp [g₁] at h0; norm_num at h0; linarith
  let g₂ : ℝ → ℝ := fun t ↦ 2 * t ^ 2 - (Real.cosh t - 1)
  have hm2 := monotoneOn_of_deriv_nonneg (f := g₂) (convex_Icc 0 1)
    ((continuous_const.mul (continuous_pow 2)).sub
      (Real.continuous_cosh.sub continuous_const)).continuousOn
    (Differentiable.differentiableOn (by fun_prop)) fun t ht ↦ by
      have hd : HasDerivAt g₂ (4 * t - Real.sinh t) t := by
        convert ((hasDerivAt_pow 2 t).const_mul 2).sub ((Real.hasDerivAt_cosh t).sub_const 1)
          using 1
        ring
      rw [hd.deriv]; linarith [hsinh_le t (interior_subset ht)]
  have h0 := hm2 (mem_Icc.mpr ⟨le_rfl, zero_le_one⟩) (mem_Icc.mpr ⟨hs0, hs1⟩) hs0
  dsimp [g₂] at h0; norm_num at h0; linarith

private lemma cosh_sub_one_ge_tail {s : ℝ} (hs : 1 ≤ s) :
    (1 / 10 : ℝ) * Real.exp s ≤ Real.cosh s - 1 := by
  have h25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; exact h
  have hexps : (5 / 2 : ℝ) ≤ Real.exp s := h25.trans (Real.exp_le_exp.mpr hs)
  rw [Real.cosh_eq]; linarith [Real.exp_pos (-s)]

private lemma integrableOn_tail_cosh_sub_one {α ε s₀ : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hs₀ : 0 < s₀) (hs₀1 : s₀ ≤ 1) :
    IntegrableOn (fun s ↦ |helmholtzWeight α ε s| * (Real.cosh s - 1) ^ (-α)) (Ioi s₀) := by
  let κ := helmholtzKappa α ε; have hκα := helmholtzKappa_lt hα hε
  rw [← Ioc_union_Ioi_eq_Ioi hs₀1, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousOn (fun s ↦ |helmholtzWeight α ε s| * (Real.cosh s - 1) ^ (-α))
        (Icc s₀ 1) :=
      ((helmholtzWeight_contDiff α ε).continuous.abs.continuousOn).mul
        ((Real.continuous_cosh.sub continuous_const).continuousOn.rpow_const fun s hs ↦ by
          left; have hlt : Real.cosh 0 < Real.cosh s :=
            Real.cosh_lt_cosh.mpr
              (by simpa [abs_of_pos (hs₀.trans_le hs.1)] using hs₀.trans_le hs.1)
          rw [Real.cosh_zero] at hlt; exact sub_ne_zero.mpr hlt.ne')
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · have hmeas : AEStronglyMeasurable
        (fun s ↦ |helmholtzWeight α ε s| * (Real.cosh s - 1) ^ (-α)) (volume.restrict (Ioi 1)) :=
      ((helmholtzWeight_contDiff α ε).continuous.abs.measurable.mul
        ((Real.continuous_cosh.measurable.sub measurable_const).pow_const _)).aestronglyMeasurable
    refine ((integrableOn_exp_mul_Ioi (by linarith : κ - α < 0) 1).const_mul
      ((1 / 10 : ℝ) ^ (-α))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
    have hws := abs_helmholtzWeight_le_kappa α ε s
    rw [abs_of_pos (zero_lt_one.trans hs)] at hws
    have hcs : 0 < Real.cosh s - 1 := by linarith [cosh_sub_one_ge_tail hs.le, Real.exp_pos s]
    have hp : (Real.cosh s - 1) ^ (-α) ≤ (1 / 10 : ℝ) ^ (-α) * Real.exp (-α * s) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) (cosh_sub_one_ge_tail hs.le)
        (neg_nonpos.mpr hα.le)).trans_eq
        (by rw [Real.mul_rpow (by positivity) (Real.exp_pos s).le, ← Real.exp_mul, mul_comm s])
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (Real.rpow_nonneg hcs.le _)]
    exact (mul_le_mul hws hp (Real.rpow_nonneg hcs.le _) (Real.exp_pos _).le).trans_eq
      (by rw [mul_left_comm, ← Real.exp_add]; dsimp [κ]; ring_nf)

/-- **Logarithmic blowup of `I_0(q)` as `q → 1⁻`** for `1 / 2 ≤ α` and `0 < ε`. -/
theorem tendsto_helmholtzInnerSeq_nhdsLT_one {α ε : ℝ} (hα : 1 / 2 ≤ α) (hε : 0 < ε) :
    Tendsto (helmholtzInnerSeq α ε 0) (𝓝[<] 1) atTop := by
  have hα_pos : 0 < α := by linarith
  obtain ⟨δw, hδw, hw_loc⟩ := Metric.continuousAt_iff.mp
    ((helmholtzWeight_contDiff α ε).continuous.continuousAt (x := 0)) (1 / 2) (by norm_num)
  let s₀ : ℝ := min 1 (δw / 2)
  have hs₀_pos : 0 < s₀ := lt_min zero_lt_one (half_pos hδw)
  have hs₀_le : s₀ ≤ 1 := min_le_left _ _
  have hw_half : ∀ s ∈ Icc (0 : ℝ) s₀, 1 / 2 ≤ helmholtzWeight α ε s := fun s hs ↦ by
    have hdist : dist s 0 < δw := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδw))
    have hlt := hw_loc hdist; rw [Real.dist_eq, helmholtzWeight_zero, abs_sub_lt_iff] at hlt
    linarith
  have htail_int := integrableOn_tail_cosh_sub_one hα_pos hε hs₀_pos hs₀_le
  let T : ℝ := ∫ s in Ioi s₀, |helmholtzWeight α ε s| * (Real.cosh s - 1) ^ (-α)
  rw [Filter.tendsto_atTop]; intro B
  let c : ℝ := (1 / 2 : ℝ) * (3 : ℝ) ^ (-α); have hc : 0 < c := by positivity
  let M : ℝ := max 1 ((B + T) / c + 1); have hM : 1 ≤ M := le_max_left _ _
  let u : ℝ := Real.exp M; have hu : 1 < u := Real.one_lt_exp_iff.mpr (by linarith)
  let L : ℝ := s₀ / u; have hL_pos : 0 < L := div_pos hs₀_pos (zero_lt_one.trans hu)
  have hL_lt : L < s₀ := div_lt_self hs₀_pos hu
  have hlog : B ≤ c * Real.log (s₀ / L) - T := by
    have hdiv : s₀ / L = u := by dsimp [L]; field_simp
    rw [hdiv, Real.log_exp]
    have h1 := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) ((B + T) / c + 1)) hc.le
    rw [mul_add, mul_div_cancel₀ _ hc.ne', mul_one] at h1; linarith
  refine mem_nhdsWithin.mpr ⟨Ioi (1 - L ^ 2), isOpen_Ioi,
    mem_Ioi.mpr (by linarith [sq_pos_of_pos hL_pos]), fun q hq ↦ ?_⟩
  rcases hq with ⟨(hq_lo : 1 - L ^ 2 < q), (hq_hi : q < 1)⟩
  let δ : ℝ := 1 - q; have hδ_pos : 0 < δ := sub_pos.mpr hq_hi
  let a : ℝ := Real.sqrt δ; have ha_pos : 0 < a := Real.sqrt_pos.mpr hδ_pos
  have ha_lt_L : a < L := Real.sqrt_lt' hL_pos |>.mpr (by dsimp [δ]; linarith)
  have ha_lt_s₀ : a < s₀ := ha_lt_L.trans hL_lt
  let f : ℝ → ℝ := fun s ↦ helmholtzWeight α ε s * (Real.cosh s - q) ^ (-α)
  have hf_int : IntegrableOn f (Ioi 0) := by
    simpa [f] using (hasDerivAt_helmholtzInnerSeq hα_pos hε 0 hq_hi).1
  have hsplit1 : ∫ s in Ioi (0 : ℝ), f s = (∫ s in Ioc 0 s₀, f s) + ∫ s in Ioi s₀, f s := by
    rw [← Ioc_union_Ioi_eq_Ioi hs₀_pos.le, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hf_int.mono_set Ioc_subset_Ioi_self)
      (hf_int.mono_set (Ioi_subset_Ioi hs₀_pos.le))]
  have hsplit2 : ∫ s in Ioc 0 s₀, f s = (∫ s in Ioc 0 a, f s) + ∫ s in Ioc a s₀, f s := by
    rw [← Ioc_union_Ioc_eq_Ioc ha_pos.le ha_lt_s₀.le,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hf_int.mono_set (Ioc_subset_Ioc_right ha_lt_s₀.le |>.trans Ioc_subset_Ioi_self))
        (hf_int.mono_set (Ioc_subset_Ioc_left ha_pos.le |>.trans Ioc_subset_Ioi_self))]
  have hpart1 : 0 ≤ ∫ s in Ioc 0 a, f s := setIntegral_nonneg measurableSet_Ioc fun s hs ↦
    mul_nonneg (by linarith [hw_half s ⟨hs.1.le, hs.2.trans ha_lt_s₀.le⟩])
      (Real.rpow_nonneg (by linarith [Real.one_le_cosh s]) _)
  have hpart2 : c * Real.log (s₀ / L) ≤ ∫ s in Ioc a s₀, f s := by
    have hlog_le : Real.log (s₀ / L) ≤ Real.log (s₀ / a) := Real.log_le_log
      (div_pos hs₀_pos hL_pos) (div_le_div_of_nonneg_left hs₀_pos.le ha_pos ha_lt_L.le)
    have hint_inv : ∫ s in Ioc a s₀, c * s⁻¹ = c * Real.log (s₀ / a) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le ha_lt_s₀.le,
        integral_inv_of_pos ha_pos hs₀_pos]
    have hint_inv_int : IntegrableOn (fun s : ℝ ↦ c * s⁻¹) (Ioc a s₀) :=
      ((continuousOn_const.mul (continuousOn_inv₀.mono fun s (hs : s ∈ Icc a s₀) ↦
        (ha_pos.trans_le hs.1).ne')).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hmono : ∫ s in Ioc a s₀, c * s⁻¹ ≤ ∫ s in Ioc a s₀, f s := by
      refine setIntegral_mono_on hint_inv_int
        (hf_int.mono_set (Ioc_subset_Ioc_left ha_pos.le |>.trans Ioc_subset_Ioi_self))
        measurableSet_Ioc fun s hs ↦ ?_
      have hs_pos : 0 < s := ha_pos.trans hs.1
      have hcs_pos : 0 < Real.cosh s - q := by linarith [Real.one_le_cosh s]
      have hδ_le : δ ≤ s ^ 2 := by
        rw [← Real.sq_sqrt hδ_pos.le]; exact pow_le_pow_left₀ ha_pos.le hs.1.le 2
      have hcs_le : Real.cosh s - q ≤ 3 * s ^ 2 := by
        linarith [cosh_sub_one_le_two_mul_sq hs_pos.le (hs.2.trans hs₀_le)]
      have hrpow1 : (3 : ℝ) ^ (-α) * s ^ (-2 * α) ≤ (Real.cosh s - q) ^ (-α) := by
        refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hcs_pos hcs_le (neg_nonpos.mpr hα_pos.le))
        rw [Real.mul_rpow (by positivity) (sq_nonneg s), ← Real.rpow_natCast s 2,
          ← Real.rpow_mul hs_pos.le, Nat.cast_ofNat]; ring_nf; rfl
      have hrpow2 : s⁻¹ ≤ s ^ (-2 * α) := by
        rw [← Real.rpow_neg_one s]
        exact Real.rpow_le_rpow_of_exponent_ge hs_pos (hs.2.trans hs₀_le) (by linarith)
      have hpow_ge : (3 : ℝ) ^ (-α) * s⁻¹ ≤ (Real.cosh s - q) ^ (-α) :=
        (mul_le_mul_of_nonneg_left hrpow2 (by positivity)).trans hrpow1
      have hw_s : 1 / 2 ≤ helmholtzWeight α ε s := hw_half s ⟨hs_pos.le, hs.2⟩
      dsimp [f, c]
      calc (1 / 2 : ℝ) * (3 : ℝ) ^ (-α) * s⁻¹
          = (1 / 2 : ℝ) * ((3 : ℝ) ^ (-α) * s⁻¹) := by ring
        _ ≤ helmholtzWeight α ε s * (Real.cosh s - q) ^ (-α) :=
            mul_le_mul hw_s hpow_ge (by positivity) (by linarith)
    exact (mul_le_mul_of_nonneg_left hlog_le hc.le).trans (hint_inv.symm ▸ hmono)
  have hpart3 : -T ≤ ∫ s in Ioi s₀, f s := by
    dsimp [T]; rw [← integral_neg]
    refine setIntegral_mono_on htail_int.neg (hf_int.mono_set (Ioi_subset_Ioi hs₀_pos.le))
      measurableSet_Ioi fun s (hs : s₀ < s) ↦ ?_
    have hcs1 : 0 < Real.cosh s - 1 := by
      have hlt : Real.cosh 0 < Real.cosh s :=
        Real.cosh_lt_cosh.mpr (by simpa [abs_of_pos (hs₀_pos.trans hs)] using hs₀_pos.trans hs)
      rw [Real.cosh_zero] at hlt; linarith
    have hrpow : (Real.cosh s - q) ^ (-α) ≤ (Real.cosh s - 1) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hcs1 (by linarith) (neg_nonpos.mpr hα_pos.le)
    have hr_nn : 0 ≤ (Real.cosh s - q) ^ (-α) := Real.rpow_nonneg (by linarith) _
    calc -(|helmholtzWeight α ε s| * (Real.cosh s - 1) ^ (-α))
        ≤ -(|helmholtzWeight α ε s| * (Real.cosh s - q) ^ (-α)) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hrpow (abs_nonneg _))
      _ = (-|helmholtzWeight α ε s|) * (Real.cosh s - q) ^ (-α) := by ring
      _ ≤ helmholtzWeight α ε s * (Real.cosh s - q) ^ (-α) :=
          mul_le_mul_of_nonneg_right (neg_abs_le _) hr_nn
  change B ≤ helmholtzInnerSeq α ε 0 q; rw [helmholtzInnerSeq_zero_apply]
  change B ≤ ∫ s in Ioi (0 : ℝ), f s; rw [hsplit1, hsplit2]; linarith

/-- **Singular `0⁺` blowup of the radial profile:** `k_ε(r) → +∞` as `r → 0⁺` for `2 ≤ n`
and `0 < ε`. -/
theorem tendsto_helmholtzRadialProfile_nhdsGT_zero {n : ℕ} (hn : 2 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (helmholtzRadialProfile n ε) (𝓝[>] 0) atTop := by
  have hIoo : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) Real.pi :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds Real.pi_pos))
  have hcos_lt : Tendsto Real.cos (𝓝[>] (0 : ℝ)) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [Real.cos_zero] using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds,
       hIoo.mono fun r hr ↦ by
         simpa [Real.cos_zero] using
           Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hr.1.le, hr.2.le⟩ hr.1⟩
  have hscaled := Tendsto.const_mul_atTop (helmholtzPrefactor_pos hn hε)
    ((tendsto_helmholtzInnerSeq_nhdsLT_one (half_le_alpha hn) hε).comp hcos_lt)
  exact hscaled.congr' (hIoo.mono fun r hr ↦
    (helmholtzRadialProfile_eq_prefactor_mul_innerSeq n ε ⟨hr.1, hr.2.le⟩).symm)

private lemma deriv_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {x₀ : ℝ}
    (hmin : IsLocalMin f x₀) (hf : ContinuousAt f x₀) : 0 ≤ deriv (deriv f) x₀ := by
  by_contra! hlt
  have hmax : IsLocalMax f x₀ := isLocalMax_of_sign_deriv hf
    (nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_neg hlt hmin.deriv_eq_zero))
  have hconst : f =ᶠ[𝓝 x₀] fun _ ↦ f x₀ :=
    (hmin.and hmax).mono fun _ ⟨h1, h2⟩ ↦ le_antisymm h2 h1
  have hd : deriv f =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) :=
    hconst.deriv.trans (.of_forall fun _ ↦ deriv_const _ _)
  exact hlt.ne (by rw [hd.deriv_eq, deriv_const])

/-- **Global non-negativity of `I_0` on `[-1, 1)`** for `2 ≤ n` and `0 < ε`. -/
theorem helmholtzInnerSeq_nonneg {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {q : ℝ} (hq : q ∈ Ico (-1 : ℝ) 1) :
    0 ≤ helmholtzInnerSeq (((n : ℝ) - 1) / 2) ε 0 q := by
  let α : ℝ := ((n : ℝ) - 1) / 2; have hα := alpha_pos hn
  let I : ℝ → ℝ := helmholtzInnerSeq α ε 0
  have hev := (tendsto_helmholtzInnerSeq_nhdsLT_one (half_le_alpha hn) hε).eventually
    (eventually_ge_atTop (I 0))
  obtain ⟨U, hUopen, h1U, hUI⟩ := mem_nhdsWithin.mp hev
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hUopen 1 h1U
  let m : ℝ := min (1 / 2) (δ / 2)
  have hm_pos : 0 < m := lt_min (by norm_num) (half_pos hδ_pos)
  let b : ℝ := max 0 (1 - m); have hb_nn : 0 ≤ b := le_max_left _ _
  have hb_lt : b < 1 := max_lt zero_lt_one (by linarith)
  have hb_ge : ∀ t ∈ Ico b 1, I 0 ≤ I t := fun t ht ↦ by
    apply hUI; refine ⟨hδ_ball ?_, ht.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
    have : 1 - m ≤ t := (le_max_right _ _).trans ht.1
    linarith [min_le_right (1 / 2 : ℝ) (δ / 2)]
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, by norm_num, hb_nn⟩ : (Icc (-1 : ℝ) b).Nonempty)
    ((contDiffOn_helmholtzInnerSeq hα hε 0 0).continuousOn.mono fun _ ht ↦
      lt_of_le_of_lt ht.2 hb_lt)
  have hq₀_lt : q₀ < 1 := lt_of_le_of_lt hq₀_mem.2 hb_lt
  have hmin_all : ∀ t ∈ Ico (-1 : ℝ) 1, I q₀ ≤ I t := fun t ht ↦ by
    rcases le_or_gt t b with htb | hbt
    · exact hq₀_min ⟨ht.1, htb⟩
    · exact (hq₀_min ⟨by norm_num, hb_nn⟩).trans (hb_ge t ⟨hbt.le, ht.2⟩)
  have hq₀_nn : 0 ≤ I q₀ := by
    by_cases hneg : q₀ = -1
    · have hd_slope : Tendsto (fun t : ℝ ↦ (t - (-1))⁻¹ * (I t - I (-1))) (𝓝[>] (-1))
          (𝓝 (deriv I (-1))) := by
        have hhas := (hasDerivAt_helmholtzInnerSeq hα hε 0 (by norm_num : (-1 : ℝ) < 1)).2
        rw [hhas.deriv]
        exact (hasDerivAt_iff_tendsto_slope.mp hhas).mono_left
          (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx)
      have hIoo : ∀ᶠ t in 𝓝[>] (-1 : ℝ), t ∈ Ioo (-1 : ℝ) 1 :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num)))
      have hd_nn : 0 ≤ deriv I (-1) := ge_of_tendsto hd_slope
        (hIoo.mono fun t ht ↦ mul_nonneg (inv_nonneg.mpr (by linarith [ht.1]))
          (sub_nonneg.mpr (by simpa [hneg] using hmin_all t ⟨ht.1.le, ht.2⟩)))
      have hode := helmholtzInnerSeq_ode hn hε (by norm_num : (-1 : ℝ) < 1)
      have hpos_val : 0 ≤ ε⁻¹ ^ 2 * I (-1) := by
        change (1 - (-1 : ℝ) ^ 2) * deriv (deriv I) (-1) - (n : ℝ) * (-1) * deriv I (-1) =
          ε⁻¹ ^ 2 * I (-1) at hode
        rw [show ε⁻¹ ^ 2 * I (-1) = (n : ℝ) * deriv I (-1) by linarith]; positivity
      rw [hneg]; exact nonneg_of_mul_nonneg_right hpos_val (sq_pos_of_pos (inv_pos.mpr hε))
    · have hq₀_Ioo : q₀ ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_ne hq₀_mem.1 (Ne.symm hneg), hq₀_lt⟩
      have hloc_min : IsLocalMin I q₀ := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hq₀_Ioo)
        fun t ht ↦ hmin_all t ⟨ht.1.le, ht.2⟩
      have hd2 := deriv_deriv_nonneg_of_isLocalMin hloc_min
        (hasDerivAt_helmholtzInnerSeq hα hε 0 hq₀_lt).2.continuousAt
      have hode := helmholtzInnerSeq_ode hn hε hq₀_lt
      change (1 - q₀ ^ 2) * deriv (deriv I) q₀ - (n : ℝ) * q₀ * deriv I q₀ = ε⁻¹ ^ 2 * I q₀
        at hode
      have hpos_val : 0 ≤ ε⁻¹ ^ 2 * I q₀ := by
        rw [hloc_min.deriv_eq_zero] at hode
        rw [show ε⁻¹ ^ 2 * I q₀ = (1 - q₀ ^ 2) * deriv (deriv I) q₀ by linarith]
        exact mul_nonneg (by nlinarith [hq₀_Ioo.1, hq₀_Ioo.2]) hd2
      exact nonneg_of_mul_nonneg_right hpos_val (sq_pos_of_pos (inv_pos.mpr hε))
  exact hq₀_nn.trans (hmin_all q hq)

/-- **Non-negativity of the radial profile `k_ε(r)`** on all of `ℝ` (`2 ≤ n`, `0 < ε`). -/
theorem helmholtzRadialProfile_nonneg {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    0 ≤ helmholtzRadialProfile n ε r := by
  by_cases hr : r ∈ Ioc 0 Real.pi
  · rw [helmholtzRadialProfile_eq_prefactor_mul_innerSeq n ε hr]
    refine mul_nonneg (helmholtzPrefactor_pos hn hε).le (helmholtzInnerSeq_nonneg hn hε
      ⟨Real.neg_one_le_cos r, ?_⟩)
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hr.1.le, hr.2⟩ hr.1
  · rw [helmholtzRadialProfile_of_notMem n ε hr]

/-- **Non-negativity of the spherical Helmholtz kernel `K_ε(x, y)`** (`2 ≤ n`, `0 < ε`). -/
theorem helmholtzKernel_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (x y : sphere (0 : E) 1) :
    0 ≤ helmholtzKernel n ε x y := by
  rw [helmholtzKernel_def]; exact helmholtzRadialProfile_nonneg hn hε _

private lemma deriv_innerSeq_eq_continuousOn {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (deriv (helmholtzInnerSeq (((n : ℝ) - 1) / 2) ε 0)) (Iio 1) := by
  let α : ℝ := ((n : ℝ) - 1) / 2; have hα := alpha_pos hn
  exact ((continuousOn_const (c := α)).mul
    (contDiffOn_helmholtzInnerSeq hα hε 0 1).continuousOn).congr fun t ht ↦ by
      change deriv (helmholtzInnerSeq α ε 0) t = α * helmholtzInnerSeq α ε 1 t
      exact deriv_helmholtzInnerSeq_zero hα hε ht

private lemma differentiableAt_deriv_innerSeq {α ε t : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (ht : t < 1) : DifferentiableAt ℝ (deriv (helmholtzInnerSeq α ε 0)) t := by
  have hev : deriv (helmholtzInnerSeq α ε 0) =ᶠ[𝓝 t] fun u ↦ α * helmholtzInnerSeq α ε 1 u :=
    Filter.mem_of_superset (isOpen_Iio.mem_nhds ht) fun u hu ↦
      deriv_helmholtzInnerSeq_zero hα hε hu
  exact hev.differentiableAt_iff.mpr
    ((hasDerivAt_helmholtzInnerSeq hα hε 1 ht).2.const_mul α).differentiableAt

private lemma one_sub_sq_rpow_mul_deriv_eq_integral {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) :
    (1 - q ^ 2) ^ ((n : ℝ) / 2) * deriv (helmholtzInnerSeq (((n : ℝ) - 1) / 2) ε 0) q =
      ∫ t in (-1 : ℝ)..q, ε⁻¹ ^ 2 * (1 - t ^ 2) ^ ((n : ℝ) / 2 - 1) *
        helmholtzInnerSeq (((n : ℝ) - 1) / 2) ε 0 t := by
  let α : ℝ := ((n : ℝ) - 1) / 2; have hα := alpha_pos hn
  let I : ℝ → ℝ := helmholtzInnerSeq α ε 0
  let g : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ ((n : ℝ) / 2) * deriv I t
  let g' : ℝ → ℝ := fun t ↦ ε⁻¹ ^ 2 * (1 - t ^ 2) ^ ((n : ℝ) / 2 - 1) * I t
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hI_cont : ContinuousOn I (Iio 1) := (contDiffOn_helmholtzInnerSeq hα hε 0 0).continuousOn
  have hg_cont : ContinuousOn g (Icc (-1) q) :=
    ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const
      (fun _ _ ↦ Or.inr (by linarith))).mul
      ((deriv_innerSeq_eq_continuousOn hn hε).mono fun t ht ↦ ht.2.trans_lt hq.2)
  have hg'_cont : ContinuousOn g' (Icc (-1) q) :=
    (continuousOn_const.mul ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const
      (fun _ _ ↦ Or.inr (by linarith)))).mul
      (hI_cont.mono fun t ht ↦ ht.2.trans_lt hq.2)
  have hg_deriv : ∀ t ∈ Ioo (-1) q, HasDerivAt g (g' t) t := fun t ht ↦ by
    have ht_lt1 : t < 1 := ht.2.trans hq.2; have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht_lt1]
    have hp : HasDerivAt (fun u ↦ (1 - u ^ 2) ^ ((n : ℝ) / 2))
        (-(n : ℝ) * t * (1 - t ^ 2) ^ ((n : ℝ) / 2 - 1)) t := by
      convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).rpow_const
        (p := (n : ℝ) / 2) (Or.inl h1t.ne')) using 1
      dsimp only [Pi.sub_apply]; ring
    have hpow : (1 - t ^ 2) ^ ((n : ℝ) / 2) =
        (1 - t ^ 2) * (1 - t ^ 2) ^ ((n : ℝ) / 2 - 1) := by
      conv_lhs => rw [show (n : ℝ) / 2 = 1 + ((n : ℝ) / 2 - 1) by ring]
      rw [Real.rpow_add h1t, Real.rpow_one]
    have hode := helmholtzInnerSeq_ode hn hε ht_lt1
    convert hp.mul (differentiableAt_deriv_innerSeq hα hε ht_lt1).hasDerivAt using 1
    dsimp [g']; rw [hpow]
    calc ε⁻¹ ^ 2 * (1 - t ^ 2) ^ ((n : ℝ) / 2 - 1) * I t
        = (1 - t ^ 2) ^ ((n : ℝ) / 2 - 1) * (ε⁻¹ ^ 2 * I t) := by ring
      _ = (1 - t ^ 2) ^ ((n : ℝ) / 2 - 1) *
            ((1 - t ^ 2) * deriv (deriv I) t - (n : ℝ) * t * deriv I t) := by rw [← hode]
      _ = -(n : ℝ) * t * (1 - t ^ 2) ^ ((n : ℝ) / 2 - 1) * deriv I t +
            (1 - t ^ 2) * (1 - t ^ 2) ^ ((n : ℝ) / 2 - 1) * deriv (deriv I) t := by ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq.1.le hg_cont hg_deriv
    (hg'_cont.intervalIntegrable_of_Icc hq.1.le)
  have hg_neg1 : g (-1) = 0 := by
    dsimp [g]; rw [show (1 : ℝ) - (-1 : ℝ) ^ 2 = 0 by ring, Real.zero_rpow (by linarith), zero_mul]
  rw [hg_neg1, sub_zero] at hftc; exact hftc.symm

/-- **Monotonicity of `I_0` on `[-1, 1)`** for `2 ≤ n` and `0 < ε`. -/
theorem monotoneOn_helmholtzInnerSeq {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    MonotoneOn (helmholtzInnerSeq (((n : ℝ) - 1) / 2) ε 0) (Ico (-1 : ℝ) 1) := by
  let α : ℝ := ((n : ℝ) - 1) / 2; have hα := alpha_pos hn
  let I : ℝ → ℝ := helmholtzInnerSeq α ε 0
  refine monotoneOn_of_deriv_nonneg (convex_Ico (-1) 1)
    ((contDiffOn_helmholtzInnerSeq hα hε 0 0).continuousOn.mono Ico_subset_Iio_self)
    (fun q hq ↦ by
      rw [interior_Ico] at hq
      exact (hasDerivAt_helmholtzInnerSeq hα hε 0 hq.2).2.differentiableAt.differentiableWithinAt)
    fun q hq ↦ by
      rw [interior_Ico] at hq
      have h1q : 0 < (1 - q ^ 2) ^ ((n : ℝ) / 2) :=
        Real.rpow_pos_of_pos (by nlinarith [hq.1, hq.2]) _
      have hint_nn : 0 ≤ (1 - q ^ 2) ^ ((n : ℝ) / 2) * deriv I q := by
        rw [one_sub_sq_rpow_mul_deriv_eq_integral hn hε hq]
        refine intervalIntegral.integral_nonneg hq.1.le fun t ht ↦ ?_
        exact mul_nonneg (mul_nonneg (sq_nonneg _)
          (Real.rpow_nonneg (by nlinarith [ht.1, ht.2, hq.2]) _))
          (helmholtzInnerSeq_nonneg hn hε ⟨ht.1, ht.2.trans_lt hq.2⟩)
      exact nonneg_of_mul_nonneg_right hint_nn h1q

/-- **Radial monotonicity:** for `2 ≤ n` and `0 < ε`, `r ↦ helmholtzRadialProfile n ε r` is
antitone on `(0, π]`. -/
theorem antitoneOn_helmholtzRadialProfile {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    AntitoneOn (helmholtzRadialProfile n ε) (Set.Ioc 0 Real.pi) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rw [helmholtzRadialProfile_eq_prefactor_mul_innerSeq n ε hr₁,
    helmholtzRadialProfile_eq_prefactor_mul_innerSeq n ε hr₂]
  have hmem : ∀ r ∈ Ioc 0 Real.pi, Real.cos r ∈ Ico (-1 : ℝ) 1 := fun r hr ↦
    ⟨Real.neg_one_le_cos r, by
      simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hr.1.le, hr.2⟩ hr.1⟩
  exact mul_le_mul_of_nonneg_left
    (monotoneOn_helmholtzInnerSeq hn hε (hmem r₂ hr₂) (hmem r₁ hr₁)
      (Real.strictAntiOn_cos.antitoneOn ⟨hr₁.1.le, hr₁.2⟩ ⟨hr₂.1.le, hr₂.2⟩ hr₁₂))
    (helmholtzPrefactor_pos hn hε).le

/-- **Strict positivity of `I_0` on `[-1, 1)`** for `2 ≤ n` and `0 < ε`. -/
theorem helmholtzInnerSeq_pos {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {q : ℝ} (hq : q ∈ Ico (-1 : ℝ) 1) :
    0 < helmholtzInnerSeq (((n : ℝ) - 1) / 2) ε 0 q := by
  refine (helmholtzInnerSeq_nonneg hn hε hq).lt_of_ne' fun hzero ↦ ?_
  let α : ℝ := ((n : ℝ) - 1) / 2; have hα := alpha_pos hn
  let I : ℝ → ℝ := helmholtzInnerSeq α ε 0
  have hI_neg1 : I (-1) = 0 := le_antisymm
    (hzero ▸ monotoneOn_helmholtzInnerSeq hn hε ⟨le_rfl, by norm_num⟩ hq hq.1)
    (helmholtzInnerSeq_nonneg hn hε ⟨le_rfl, by norm_num⟩)
  let q₁ : ℝ := min 0 (-1 + ε ^ 2 / 2)
  have hq₁_gt : -1 < q₁ := lt_min (by norm_num) (by linarith [sq_pos_of_pos hε])
  have hq₁_le0 : q₁ ≤ 0 := min_le_left _ _; have hq₁_lt1 : q₁ < 1 := hq₁_le0.trans_lt zero_lt_one
  have hq₁_bd : (q₁ + 1) * ε⁻¹ ^ 2 ≤ 1 / 2 := by
    have h2 := mul_le_mul_of_nonneg_right
      (by linarith [min_le_right (0 : ℝ) (-1 + ε ^ 2 / 2)] : q₁ + 1 ≤ ε ^ 2 / 2) (sq_nonneg ε⁻¹)
    have hεne : ε ≠ 0 := hε.ne'; calc (q₁ + 1) * ε⁻¹ ^ 2 ≤ _ := h2
      _ = 1 / 2 := by field_simp
  have hd_bd : ∀ q' ∈ Ioo (-1) q₁, deriv I q' ≤ ε⁻¹ ^ 2 * I q₁ := fun q' hq' ↦ by
    have hq'_mem : q' ∈ Ioo (-1 : ℝ) 1 := ⟨hq'.1, hq'.2.trans hq₁_lt1⟩
    have h1q' : 0 < 1 - q' ^ 2 := by nlinarith [hq'_mem.1, hq'_mem.2]
    have hpow_pos : 0 < (1 - q' ^ 2) ^ ((n : ℝ) / 2 - 1) := Real.rpow_pos_of_pos h1q' _
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmono_int : ∫ t in (-1 : ℝ)..q', ε⁻¹ ^ 2 * (1 - t ^ 2) ^ ((n : ℝ) / 2 - 1) * I t ≤
        ∫ t in (-1 : ℝ)..q', ε⁻¹ ^ 2 * (1 - q' ^ 2) ^ ((n : ℝ) / 2 - 1) * I q₁ := by
      refine intervalIntegral.integral_mono_on hq'.1.le ?_ ?_ fun t ht ↦ ?_
      · exact ((continuousOn_const.mul
            ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const
              (fun _ _ ↦ Or.inr (by linarith)))).mul
            ((contDiffOn_helmholtzInnerSeq hα hε 0 0).continuousOn.mono
              fun (u : ℝ) (hu : u ∈ Icc (-1) q') ↦
                hu.2.trans_lt (hq'.2.trans hq₁_lt1))).intervalIntegrable_of_Icc hq'.1.le
      · exact continuousOn_const.intervalIntegrable_of_Icc hq'.1.le
      · have hq'0 : q' ≤ 0 := hq'.2.le.trans hq₁_le0
        have hrpow_le : (1 - t ^ 2) ^ ((n : ℝ) / 2 - 1) ≤ (1 - q' ^ 2) ^ ((n : ℝ) / 2 - 1) :=
          Real.rpow_le_rpow (by nlinarith [ht.1, ht.2, hq'_mem.2]) (by nlinarith [ht.1, ht.2])
            (by linarith)
        have hI_le := monotoneOn_helmholtzInnerSeq hn hε
          ⟨ht.1, ht.2.trans_lt (hq'.2.trans hq₁_lt1)⟩ ⟨hq₁_gt.le, hq₁_lt1⟩ (ht.2.trans hq'.2.le)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le (sq_nonneg _)) hI_le
          (helmholtzInnerSeq_nonneg hn hε ⟨ht.1, ht.2.trans_lt (hq'.2.trans hq₁_lt1)⟩)
          (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg h1q'.le _))
    have hint_eval : ∫ t in (-1 : ℝ)..q',
        ε⁻¹ ^ 2 * (1 - q' ^ 2) ^ ((n : ℝ) / 2 - 1) * I q₁ =
        (q' + 1) * ε⁻¹ ^ 2 * (1 - q' ^ 2) ^ ((n : ℝ) / 2 - 1) * I q₁ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hpow_split : (1 - q' ^ 2) ^ ((n : ℝ) / 2) =
        (1 - q' ^ 2) * (1 - q' ^ 2) ^ ((n : ℝ) / 2 - 1) := by
      conv_lhs => rw [show (n : ℝ) / 2 = 1 + ((n : ℝ) / 2 - 1) by ring]
      rw [Real.rpow_add h1q', Real.rpow_one]
    have hg_le := one_sub_sq_rpow_mul_deriv_eq_integral hn hε hq'_mem ▸ hmono_int
    rw [hint_eval, hpow_split, mul_assoc (1 - q' ^ 2)] at hg_le
    have h1q'_div : (1 - q' ^ 2) * deriv I q' ≤ (q' + 1) * ε⁻¹ ^ 2 * I q₁ :=
      le_of_mul_le_mul_right (by linarith [hg_le]) hpow_pos
    have hIq₁_nn := helmholtzInnerSeq_nonneg hn hε ⟨hq₁_gt.le, hq₁_lt1⟩
    have hd_le_inv : deriv I q' ≤ (1 - q')⁻¹ * (ε⁻¹ ^ 2 * I q₁) := by
      rw [show (1 - q' ^ 2) = (1 + q') * (1 - q') by ring] at h1q'_div
      exact (le_inv_mul_iff₀ (by linarith [hq'.2.le.trans hq₁_le0] : 0 < 1 - q')).mpr
        (le_of_mul_le_mul_left (by linarith) (by linarith [hq'.1] : 0 < 1 + q'))
    exact hd_le_inv.trans (mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) hIq₁_nn)
      (inv_le_one_of_one_le₀ (by linarith [hq'.2.le.trans hq₁_le0])))
  have hIq₁_zero : I q₁ = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq₁_gt.le
      ((contDiffOn_helmholtzInnerSeq hα hε 0 0).continuousOn.mono
        fun (t : ℝ) (ht : t ∈ Icc (-1) q₁) ↦ ht.2.trans_lt hq₁_lt1)
      (fun t ht ↦ (hasDerivAt_helmholtzInnerSeq hα hε 0
        (ht.2.trans hq₁_lt1)).2.differentiableAt.hasDerivAt)
      (((deriv_innerSeq_eq_continuousOn hn hε).mono
        fun (t : ℝ) (ht : t ∈ Icc (-1) q₁) ↦ ht.2.trans_lt hq₁_lt1).intervalIntegrable_of_Icc
        hq₁_gt.le)
    have hint_le : ∫ t in (-1 : ℝ)..q₁, deriv I t ≤ ∫ _ in (-1 : ℝ)..q₁, ε⁻¹ ^ 2 * I q₁ := by
      refine intervalIntegral.integral_mono_on hq₁_gt.le
        (((deriv_innerSeq_eq_continuousOn hn hε).mono fun (t : ℝ) (ht : t ∈ Icc (-1) q₁) ↦
          ht.2.trans_lt hq₁_lt1).intervalIntegrable_of_Icc hq₁_gt.le)
        intervalIntegrable_const fun t ht ↦ ContinuousWithinAt.closure_le
          (by rw [closure_Ioo hq₁_gt.ne]; exact ht)
          ((deriv_innerSeq_eq_continuousOn hn hε t (ht.2.trans_lt hq₁_lt1)).mono
            fun (u : ℝ) (hu : u ∈ Ioo (-1) q₁) ↦ hu.2.trans hq₁_lt1)
          continuousWithinAt_const fun u hu ↦ hd_bd u hu
    change ∫ t in (-1 : ℝ)..q₁, deriv I t = I q₁ - I (-1) at hftc
    rw [hI_neg1, sub_zero] at hftc; rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hIq₁_le : I q₁ ≤ (1 / 2 : ℝ) * I q₁ := by
      have h1 : (q₁ - -1) * (ε⁻¹ ^ 2 * I q₁) = ((q₁ + 1) * ε⁻¹ ^ 2) * I q₁ := by ring
      rw [← hftc]; linarith [mul_le_mul_of_nonneg_right hq₁_bd
        (helmholtzInnerSeq_nonneg hn hε ⟨hq₁_gt.le, hq₁_lt1⟩)]
    exact le_antisymm (by linarith) (helmholtzInnerSeq_nonneg hn hε ⟨hq₁_gt.le, hq₁_lt1⟩)
  let q₂ : ℝ := (-1 + q₁) / 2
  have hq₂_gt : -1 < q₂ := by dsimp [q₂]; linarith
  have hq₂_lt : q₂ < q₁ := by dsimp [q₂]; linarith
  have hq₂_lt1 : q₂ < 1 := hq₂_lt.trans hq₁_lt1
  have hI_zero_on : ∀ t ∈ Icc (-1 : ℝ) q₁, I t = 0 := fun t ht ↦ le_antisymm
    (hIq₁_zero ▸ monotoneOn_helmholtzInnerSeq hn hε ⟨ht.1, ht.2.trans_lt hq₁_lt1⟩
      ⟨hq₁_gt.le, hq₁_lt1⟩ ht.2)
    (helmholtzInnerSeq_nonneg hn hε ⟨ht.1, ht.2.trans_lt hq₁_lt1⟩)
  have hIq₂ : I q₂ = 0 := hI_zero_on q₂ ⟨hq₂_gt.le, hq₂_lt.le⟩
  have hdIq₂ : deriv I q₂ = 0 := by
    have hev : I =ᶠ[𝓝 q₂] 0 := Filter.eventually_of_mem
      ((isOpen_Ioo (a := (-1 : ℝ)) (b := q₁)).mem_nhds ⟨hq₂_gt, hq₂_lt⟩)
      fun t ht ↦ hI_zero_on t ⟨ht.1.le, ht.2.le⟩
    rw [hev.deriv_eq, Pi.zero_def, deriv_const]
  have hI_zero_right : ∀ b ∈ Ioo q₂ 1, I b = 0 := fun b hb ↦ by
    let F : ℝ → ℝ × ℝ := fun t ↦ (I t, deriv I t)
    let c : ℝ := 1 - max (q₂ ^ 2) (b ^ 2)
    have hc_pos : 0 < c := by
      have h1 : q₂ ^ 2 < 1 := by nlinarith [hq₂_gt, hq₂_lt1]
      have h2 : b ^ 2 < 1 := by nlinarith [hq₂_gt.trans hb.1, hb.2]
      dsimp [c]; linarith [max_lt h1 h2]
    let K : ℝ := max 1 (((n : ℝ) + ε⁻¹ ^ 2) / c)
    have hF_cont : ContinuousOn F (Icc q₂ b) :=
      ((contDiffOn_helmholtzInnerSeq hα hε 0 0).continuousOn.mono
        fun (t : ℝ) (ht : t ∈ Icc q₂ b) ↦ ht.2.trans_lt hb.2).prodMk
        ((deriv_innerSeq_eq_continuousOn hn hε).mono
          fun (t : ℝ) (ht : t ∈ Icc q₂ b) ↦ ht.2.trans_lt hb.2)
    have hF_deriv : ∀ t ∈ Ioo q₂ b, HasDerivAt F (deriv I t, deriv (deriv I) t) t := fun t ht ↦
      (hasDerivAt_helmholtzInnerSeq hα hε 0
        (ht.2.trans hb.2)).2.differentiableAt.hasDerivAt.prodMk
        (differentiableAt_deriv_innerSeq hα hε (ht.2.trans hb.2)).hasDerivAt
    have hF_bd : ∀ t ∈ Ioo q₂ b, ‖(deriv I t, deriv (deriv I) t)‖ ≤ K * ‖F t‖ + 0 :=
      fun t ht ↦ by
        have ht1 : t < 1 := ht.2.trans hb.2
        have ht_le : |t| ≤ 1 := abs_le.mpr ⟨(hq₂_gt.trans ht.1).le, ht1.le⟩
        have ht2_le : t ^ 2 ≤ max (q₂ ^ 2) (b ^ 2) := by
          rcases le_total 0 t with ht0 | ht0
          · exact (pow_le_pow_left₀ ht0 ht.2.le 2).trans (le_max_right _ _)
          · exact (by nlinarith [hq₂_gt, ht.1, ht0] : t ^ 2 ≤ q₂ ^ 2).trans (le_max_left _ _)
        have h1t_ge : c ≤ 1 - t ^ 2 := by dsimp [c]; linarith
        have hode := helmholtzInnerSeq_ode hn hε ht1
        have hd2_eq : deriv (deriv I) t =
            ((n : ℝ) * t * deriv I t + ε⁻¹ ^ 2 * I t) / (1 - t ^ 2) := by
          rw [eq_div_iff (hc_pos.trans_le h1t_ge).ne']; linarith
        have hnum_bd : |(n : ℝ) * t * deriv I t + ε⁻¹ ^ 2 * I t| ≤
            ((n : ℝ) + ε⁻¹ ^ 2) * ‖F t‖ := by
          calc |(n : ℝ) * t * deriv I t + ε⁻¹ ^ 2 * I t|
              ≤ |(n : ℝ) * t * deriv I t| + |ε⁻¹ ^ 2 * I t| := abs_add_le _ _
            _ = (n : ℝ) * |t| * |deriv I t| + ε⁻¹ ^ 2 * |I t| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_mul,
                  abs_of_nonneg (sq_nonneg ε⁻¹)]
            _ ≤ (n : ℝ) * 1 * ‖F t‖ + ε⁻¹ ^ 2 * ‖F t‖ :=
                add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left ht_le (Nat.cast_nonneg n))
                  (le_max_right _ _) (abs_nonneg _) (by positivity))
                  (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
            _ = ((n : ℝ) + ε⁻¹ ^ 2) * ‖F t‖ := by ring
        have hd2_bd : |deriv (deriv I) t| ≤ K * ‖F t‖ := by
          rw [hd2_eq, abs_div, abs_of_pos (hc_pos.trans_le h1t_ge)]
          calc |((n : ℝ) * t * deriv I t + ε⁻¹ ^ 2 * I t)| / (1 - t ^ 2)
              ≤ (((n : ℝ) + ε⁻¹ ^ 2) * ‖F t‖) / c :=
                div_le_div₀ (by positivity) hnum_bd hc_pos h1t_ge
            _ = (((n : ℝ) + ε⁻¹ ^ 2) / c) * ‖F t‖ := by ring
            _ ≤ K * ‖F t‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
        have hFt_eq : ‖F t‖ = max |I t| |deriv I t| := by
          simp [F, Prod.norm_def, Real.norm_eq_abs]
        have hd1_bd : |deriv I t| ≤ K * ‖F t‖ :=
          (le_max_right |I t| |deriv I t|).trans
            (hFt_eq ▸ le_mul_of_one_le_left (norm_nonneg (F t)) (le_max_left _ _))
        rw [add_zero, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le hd1_bd hd2_bd
    have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le ⟨le_rfl, hb.1.le⟩ hF_cont
      hF_deriv (by simp [F, hIq₂, hdIq₂] : ‖F q₂‖ ≤ 0) hF_bd b ⟨hb.1.le, le_rfl⟩
    rw [gronwallBound_ε0_δ0, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hgron
    exact abs_nonpos_iff.mp ((le_max_left |I b| |deriv I b|).trans hgron)
  have hev_zero : ∀ᶠ b in 𝓝[<] 1, I b ≤ 0 := by
    have hIoo : ∀ᶠ b in 𝓝[<] (1 : ℝ), b ∈ Ioo q₂ 1 :=
      inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hq₂_lt1)) self_mem_nhdsWithin
    exact hIoo.mono fun b hb ↦ (hI_zero_right b hb).le
  obtain ⟨b, hb1, hb2⟩ := ((tendsto_helmholtzInnerSeq_nhdsLT_one (half_le_alpha hn) hε).eventually
    (eventually_ge_atTop (1 : ℝ)) |>.and hev_zero).exists
  linarith

/-- **Strict positivity of `k_ε(r)` on `(0, π]`** (including the antipodal endpoint `r = π`)
for `2 ≤ n` and `0 < ε`. -/
theorem helmholtzRadialProfile_pos {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {r : ℝ} (hr : r ∈ Set.Ioc 0 Real.pi) :
    0 < helmholtzRadialProfile n ε r := by
  rw [helmholtzRadialProfile_eq_prefactor_mul_innerSeq n ε hr]
  refine mul_pos (helmholtzPrefactor_pos hn hε) (helmholtzInnerSeq_pos hn hε
    ⟨Real.neg_one_le_cos r, ?_⟩)
  simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hr.1.le, hr.2⟩ hr.1

/-- **Strict off-diagonal positivity:** for `2 ≤ n`, `0 < ε`, and `x ≠ y` on `Sⁿ`,
`0 < helmholtzKernel n ε x y`. -/
theorem helmholtzKernel_pos_of_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) {x y : sphere (0 : E) 1} (hxy : x ≠ y) :
    0 < helmholtzKernel n ε x y := by
  rw [helmholtzKernel_def]
  exact helmholtzRadialProfile_pos hn hε
    ⟨TauCeti.sphereDist_pos_iff.mpr hxy, TauCeti.sphereDist_le_pi x y⟩

end Qualitative

/-! ### Section 3: Exact Inner-Product Identity and Uniform Short-Range Moment Bounds -/

section MomentBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma abs_inner_le_one (x y : sphere (0 : E) 1) : |⟪(x : E), (y : E)⟫_ℝ| ≤ 1 := by
  simpa [norm_eq_of_mem_sphere] using abs_real_inner_le_norm (x : E) (y : E)

variable {n : ℕ} [Fact (finrank ℝ E = n + 1)] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Exact scaled inner-product moment identity:** for `2 ≤ n`, `0 < ε`, and `y ∈ Sⁿ`,
`∫_{Sⁿ} ((1 - ⟪x, y⟫) / ε²) K_ε(x, y) dV(x) = n / (1 + n ε²)`. -/
theorem integral_one_sub_inner_div_sq_mul_helmholtzKernel
    (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (y : sphere (0 : E) 1) :
    ∫ x : sphere (0 : E) 1,
        ((1 - ⟪(x : E), (y : E)⟫_ℝ) / ε ^ 2) * helmholtzKernel n ε x y
      ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      (n : ℝ) / (1 + (n : ℝ) * ε ^ 2) := by
  let vol := TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  have h1 := integral_helmholtzKernel_eq_one hn hε y
  have h2 := integral_helmholtzKernel_mul_inner hn hε y (y : E)
  have hyy : ⟪(y : E), (y : E)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y, one_pow]
  rw [hyy, mul_one] at h2
  have hintK := integrable_helmholtzKernel hn hε y
  have hint_in : Integrable (fun x : sphere (0 : E) 1 ↦
      helmholtzKernel n ε x y * ⟪(x : E), (y : E)⟫_ℝ) vol :=
    hintK.mul_bdd (continuous_subtype_val.inner continuous_const).aestronglyMeasurable
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_inner_le_one x y)
  have hrew : (fun x : sphere (0 : E) 1 ↦
        ((1 - ⟪(x : E), (y : E)⟫_ℝ) / ε ^ 2) * helmholtzKernel n ε x y) =
      fun x ↦ (ε ^ 2)⁻¹ * (helmholtzKernel n ε x y -
        helmholtzKernel n ε x y * ⟪(x : E), (y : E)⟫_ℝ) :=
    funext fun _ ↦ by ring
  rw [hrew, integral_const_mul, integral_sub hintK hint_in]
  change (ε ^ 2)⁻¹ * (∫ x, helmholtzKernel n ε x y ∂vol -
    ∫ x, helmholtzKernel n ε x y * ⟪(x : E), (y : E)⟫_ℝ ∂vol) = _
  rw [h1, h2]
  have hεne : ε ≠ 0 := hε.ne'; have hden : 1 + (n : ℝ) * ε ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Integrability of `x ↦ (d(x, y)² / ε²) K_ε(x, y)` on `Sⁿ` (`2 ≤ n`, `0 < ε`). -/
theorem integrable_sphereDist_sq_div_sq_mul_helmholtzKernel
    (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (y : sphere (0 : E) 1) :
    Integrable (fun x : sphere (0 : E) 1 ↦
        (TauCeti.sphereDist x y ^ 2 / ε ^ 2) * helmholtzKernel n ε x y)
      (TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  have hcont : Continuous (fun x : sphere (0 : E) 1 ↦ TauCeti.sphereDist x y ^ 2 / ε ^ 2) :=
    ((TauCeti.continuous_sphereDist.comp (continuous_id.prodMk continuous_const)).pow 2).div_const
      (ε ^ 2)
  exact (integrable_helmholtzKernel hn hε y).bdd_mul hcont.aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (TauCeti.sphereDist_nonneg x y) (TauCeti.sphereDist_le_pi x y) 2)
        (sq_nonneg ε))

/-- **Uniform scaled second-moment bound:** for `2 ≤ n`, `0 < ε`, and `y ∈ Sⁿ`,
`∫_{Sⁿ} (d(x, y)² / ε²) K_ε(x, y) dV(x) ≤ n π² / 2`. -/
theorem integral_sphereDist_sq_div_sq_mul_helmholtzKernel_le
    (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (y : sphere (0 : E) 1) :
    ∫ x : sphere (0 : E) 1,
        (TauCeti.sphereDist x y ^ 2 / ε ^ 2) * helmholtzKernel n ε x y
      ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1) ≤
      (n : ℝ) * Real.pi ^ 2 / 2 := by
  let vol := TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  have hcont : Continuous (fun x : sphere (0 : E) 1 ↦ (1 - ⟪(x : E), (y : E)⟫_ℝ) / ε ^ 2) :=
    (continuous_const.sub (continuous_subtype_val.inner continuous_const)).div_const (ε ^ 2)
  have hint_in : Integrable (fun x : sphere (0 : E) 1 ↦
      (Real.pi ^ 2 / 2) * (((1 - ⟪(x : E), (y : E)⟫_ℝ) / ε ^ 2) *
        helmholtzKernel n ε x y)) vol :=
    ((integrable_helmholtzKernel hn hε y).bdd_mul (c := 2 / ε ^ 2) hcont.aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ε), abs_of_nonneg
          (by linarith [(abs_le.mp (abs_inner_le_one x y)).2])]
        exact div_le_div_of_nonneg_right
          (by linarith [(abs_le.mp (abs_inner_le_one x y)).1]) (sq_nonneg ε))).const_mul _
  have hmono := integral_mono (integrable_sphereDist_sq_div_sq_mul_helmholtzKernel hn hε y) hint_in
    fun x ↦ by
      have hd_le := TauCeti.two_div_pi_mul_sphereDist_le_norm_sub x y
      have hsq1 : (2 / Real.pi * TauCeti.sphereDist x y) ^ 2 ≤ ‖(x : E) - (y : E)‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by positivity) (TauCeti.sphereDist_nonneg x y)) hd_le 2
      have hnorm : ‖(x : E) - (y : E)‖ ^ 2 = 2 * (1 - ⟪(x : E), (y : E)⟫_ℝ) := by
        rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y]; ring
      have hd_sq : TauCeti.sphereDist x y ^ 2 ≤
          (Real.pi ^ 2 / 2) * (1 - ⟪(x : E), (y : E)⟫_ℝ) := by
        have hpi : (4 / Real.pi ^ 2) * TauCeti.sphereDist x y ^ 2 ≤
            2 * (1 - ⟪(x : E), (y : E)⟫_ℝ) := by
          calc (4 / Real.pi ^ 2) * TauCeti.sphereDist x y ^ 2
              = (2 / Real.pi * TauCeti.sphereDist x y) ^ 2 := by ring
            _ ≤ 2 * (1 - ⟪(x : E), (y : E)⟫_ℝ) := hsq1.trans_eq hnorm
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        calc TauCeti.sphereDist x y ^ 2
            = (Real.pi ^ 2 / 4) * ((4 / Real.pi ^ 2) * TauCeti.sphereDist x y ^ 2) := by
              field_simp
          _ ≤ (Real.pi ^ 2 / 4) * (2 * (1 - ⟪(x : E), (y : E)⟫_ℝ)) :=
              mul_le_mul_of_nonneg_left hpi (by positivity)
          _ = (Real.pi ^ 2 / 2) * (1 - ⟪(x : E), (y : E)⟫_ℝ) := by ring
      have hdiv : TauCeti.sphereDist x y ^ 2 / ε ^ 2 ≤
          (Real.pi ^ 2 / 2) * ((1 - ⟪(x : E), (y : E)⟫_ℝ) / ε ^ 2) :=
        (div_le_div_of_nonneg_right hd_sq (sq_nonneg ε)).trans_eq (by ring)
      calc (TauCeti.sphereDist x y ^ 2 / ε ^ 2) * helmholtzKernel n ε x y
          ≤ ((Real.pi ^ 2 / 2) * ((1 - ⟪(x : E), (y : E)⟫_ℝ) / ε ^ 2)) *
              helmholtzKernel n ε x y :=
            mul_le_mul_of_nonneg_right hdiv (helmholtzKernel_nonneg hn hε x y)
        _ = (Real.pi ^ 2 / 2) * (((1 - ⟪(x : E), (y : E)⟫_ℝ) / ε ^ 2) *
              helmholtzKernel n ε x y) := by ring
  rw [integral_const_mul, integral_one_sub_inner_div_sq_mul_helmholtzKernel hn hε y] at hmono
  have hfrac_le : (n : ℝ) / (1 + (n : ℝ) * ε ^ 2) ≤ (n : ℝ) :=
    div_le_self (Nat.cast_nonneg n) (by linarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ε)])
  exact hmono.trans ((mul_le_mul_of_nonneg_left hfrac_le (by positivity)).trans_eq (by ring))

/-- Integrability of `x ↦ (d(x, y) / ε) K_ε(x, y)` on `Sⁿ` (`2 ≤ n`, `0 < ε`). -/
theorem integrable_sphereDist_div_mul_helmholtzKernel
    (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (y : sphere (0 : E) 1) :
    Integrable (fun x : sphere (0 : E) 1 ↦
        (TauCeti.sphereDist x y / ε) * helmholtzKernel n ε x y)
      (TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  have hcont : Continuous (fun x : sphere (0 : E) 1 ↦ TauCeti.sphereDist x y / ε) :=
    (TauCeti.continuous_sphereDist.comp (continuous_id.prodMk continuous_const)).div_const ε
  exact (integrable_helmholtzKernel hn hε y).bdd_mul hcont.aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (TauCeti.sphereDist_nonneg x y) hε.le)]
      exact div_le_div_of_nonneg_right (TauCeti.sphereDist_le_pi x y) hε.le)

/-- **Uniform scaled first-moment bound:** for `2 ≤ n`, `0 < ε`, and `y ∈ Sⁿ`,
`∫_{Sⁿ} (d(x, y) / ε) K_ε(x, y) dV(x) ≤ 1 + n π² / 2`. -/
theorem integral_sphereDist_div_mul_helmholtzKernel_le
    (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (y : sphere (0 : E) 1) :
    ∫ x : sphere (0 : E) 1,
        (TauCeti.sphereDist x y / ε) * helmholtzKernel n ε x y
      ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1) ≤
      1 + (n : ℝ) * Real.pi ^ 2 / 2 := by
  have hintK := integrable_helmholtzKernel hn hε y
  have hint2 := integrable_sphereDist_sq_div_sq_mul_helmholtzKernel hn hε y
  have hmono := integral_mono (integrable_sphereDist_div_mul_helmholtzKernel hn hε y)
    (hintK.add hint2) fun x ↦ by
      let t : ℝ := TauCeti.sphereDist x y / ε
      have ht_le : t ≤ 1 + t ^ 2 := by
        rcases le_total t 1 with h1 | h1
        · linarith [sq_nonneg t]
        · linarith [show t ≤ t ^ 2 by nlinarith]
      calc (TauCeti.sphereDist x y / ε) * helmholtzKernel n ε x y
          ≤ (1 + t ^ 2) * helmholtzKernel n ε x y :=
            mul_le_mul_of_nonneg_right ht_le (helmholtzKernel_nonneg hn hε x y)
        _ = helmholtzKernel n ε x y +
              (TauCeti.sphereDist x y ^ 2 / ε ^ 2) * helmholtzKernel n ε x y := by
            dsimp [t]; ring
  rw [Pi.add_def, integral_add hintK hint2, integral_helmholtzKernel_eq_one hn hε y] at hmono
  linarith [integral_sphereDist_sq_div_sq_mul_helmholtzKernel_le hn hε y]

/-- **Strict positivity of the scaled first moment:** for `2 ≤ n`, `0 < ε`, and `y ∈ Sⁿ`,
`0 < ∫_{Sⁿ} (d(x, y) / ε) K_ε(x, y) dV(x)`. -/
theorem integral_sphereDist_div_mul_helmholtzKernel_pos
    (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (y : sphere (0 : E) 1) :
    0 < ∫ x : sphere (0 : E) 1,
        (TauCeti.sphereDist x y / ε) * helmholtzKernel n ε x y
      ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  let vol := TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  let f : sphere (0 : E) 1 → ℝ := fun x ↦
    (TauCeti.sphereDist x y / ε) * helmholtzKernel n ε x y
  have hf_nn : 0 ≤ f := fun x ↦ mul_nonneg
    (div_nonneg (TauCeti.sphereDist_nonneg x y) hε.le) (helmholtzKernel_nonneg hn hε x y)
  rw [integral_pos_iff_support_of_nonneg hf_nn
    (integrable_sphereDist_div_mul_helmholtzKernel hn hε y)]
  have hsub : ({y}ᶜ : Set (sphere (0 : E) 1)) ⊆ Function.support f := fun x hx ↦
    (mul_pos (div_pos (TauCeti.sphereDist_pos_iff.mpr hx) hε)
      (helmholtzKernel_pos_of_ne hn hε hx)).ne'
  have hvol_univ : 0 < vol univ := by
    rw [TauCeti.riemannianVolume_sphere_univ, ENNReal.ofReal_pos]
    exact TauCeti.roundSphereVolume_pos n
  have hvol_sing : vol {y} = 0 := TauCeti.riemannianVolume_sphere_singleton (by omega : 1 ≤ n) y
  have hvol_compl : 0 < vol {y}ᶜ := by
    have hle : vol univ ≤ vol {y}ᶜ + vol {y} :=
      (measure_mono fun x _ ↦ by simp).trans (measure_union_le _ _)
    rw [hvol_sing, add_zero] at hle
    exact hvol_univ.trans_le hle
  exact hvol_compl.trans_le (measure_mono hsub)

end MomentBounds

/-! ### Section 4: Concrete `S²` Witnesses -/

section Witnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- **Concrete `S²` positivity and radial-monotonicity witness (`n = 2`):** at basepoint
`e₀ = (1, 0, 0)` and orthogonal point `e₁ = (0, 1, 0)`, both `K_ε(e₁, e₀)` and the antipodal value
`K_ε(-e₀, e₀)` are strictly positive, and `K_ε(-e₀, e₀) ≤ K_ε(e₁, e₀)`. -/
theorem helmholtzKernel_sphereTwo_pos_witness {ε : ℝ} (hε : 0 < ε) :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let e₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    0 < helmholtzKernel 2 ε e₁ e₀ ∧
      0 < helmholtzKernel 2 ε (-e₀) e₀ ∧
        helmholtzKernel 2 ε (-e₀) e₀ ≤ helmholtzKernel 2 ε e₁ e₀ := by
  intro e₀ e₁
  have hne1 : e₁ ≠ e₀ := fun h ↦ by
    have := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (p : EuclideanSpace ℝ (Fin 3)) 0) h
    simp [e₀, e₁] at this
  have hne2 : -e₀ ≠ e₀ := fun h ↦ by
    have := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (p : EuclideanSpace ℝ (Fin 3)) 0) h
    simp [e₀] at this; norm_num at this
  refine ⟨helmholtzKernel_pos_of_ne (by norm_num) hε hne1,
    helmholtzKernel_pos_of_ne (by norm_num) hε hne2, ?_⟩
  rw [helmholtzKernel_def, helmholtzKernel_def]
  exact antitoneOn_helmholtzRadialProfile (by norm_num) hε
    ⟨TauCeti.sphereDist_pos_iff.mpr hne1, TauCeti.sphereDist_le_pi e₁ e₀⟩
    ⟨TauCeti.sphereDist_pos_iff.mpr hne2, TauCeti.sphereDist_le_pi (-e₀) e₀⟩
    (by rw [TauCeti.sphereDist_neg_left, TauCeti.sphereDist_self, sub_zero]
        exact TauCeti.sphereDist_le_pi e₁ e₀)

/-- **Concrete `S²` scaled moment witness (`n = 2`):** at `e₀ = (1, 0, 0) ∈ S²`, the exact
inner-product moment identity equals `2 / (1 + 2 ε²)`, the scaled first moment lies in
`(0, 1 + π²]`, and the scaled second moment is at most `π²`. -/
theorem helmholtzKernel_sphereTwo_moments_witness {ε : ℝ} (hε : 0 < ε) :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let vol := TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    ∫ x, ((1 - (x : EuclideanSpace ℝ (Fin 3)) 0) / ε ^ 2) * helmholtzKernel 2 ε x e₀ ∂vol =
        2 / (1 + 2 * ε ^ 2) ∧
      (0 < ∫ x, (TauCeti.sphereDist x e₀ / ε) * helmholtzKernel 2 ε x e₀ ∂vol ∧
        ∫ x, (TauCeti.sphereDist x e₀ / ε) * helmholtzKernel 2 ε x e₀ ∂vol ≤
          1 + Real.pi ^ 2) ∧
      ∫ x, (TauCeti.sphereDist x e₀ ^ 2 / ε ^ 2) * helmholtzKernel 2 ε x e₀ ∂vol ≤ Real.pi ^ 2 := by
  intro e₀ vol
  have hx : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ⟪(x : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
        (x : EuclideanSpace ℝ (Fin 3)) 0 := fun x ↦ by
    simp [e₀, EuclideanSpace.inner_single_right]
  have h0 := integral_one_sub_inner_div_sq_mul_helmholtzKernel (n := 2) (by norm_num) hε e₀
  simp_rw [hx] at h0
  have h1_pos := integral_sphereDist_div_mul_helmholtzKernel_pos (n := 2) (by norm_num) hε e₀
  have h1_le := integral_sphereDist_div_mul_helmholtzKernel_le (n := 2) (by norm_num) hε e₀
  have h2_le := integral_sphereDist_sq_div_sq_mul_helmholtzKernel_le (n := 2) (by norm_num) hε e₀
  norm_num at h0 h1_le h2_le
  exact ⟨h0, ⟨h1_pos, h1_le⟩, h2_le⟩

end Witnesses

end SphereHelmholtz
end
