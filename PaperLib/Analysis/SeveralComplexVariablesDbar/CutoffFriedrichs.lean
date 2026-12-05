module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeylRegularity
public import TauCeti.Analysis.Complex.Wirtinger.LeviForm

import PaperLib.Analysis.SeveralComplexVariablesDbar.WeightedKohnMorrey.Adjoint
import PaperLib.Analysis.SeveralComplexVariablesDbar.WeightedKohnMorrey.Estimate
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Localized Friedrichs Mollifier Commutator Estimates and Smooth Convex Ramps

Provides the `C²` rapidly growing convex ramp sum `Complex.smoothRampSum` and the localized
Friedrichs–Hörmander weighted `L²` commutator inequality
`Complex.cutoff_friedrichs_weighted_l2_on_open` on arbitrary open subsets `Ω ⊆ ι → ℂ`.

## Main declarations

* `Complex.smoothRampSum`: `C²` nonnegative convex ramp sum dominating prescribed sequences in
  value and first derivative.
* `Complex.cutoff_friedrichs_weighted_l2_on_open`: localized weighted `L²` Friedrichs commutator
  estimate for `χ • g` with smooth cutoff `tsupport χ ⊆ Ω`.
-/

@[expose] public section

open ComplexConjugate ContinuousLinearMap Filter Finset MeasureTheory Metric Set TauCeti
  TopologicalSpace
open scoped ContDiff Convolution ENNReal NNReal Pointwise Topology

namespace Complex

section SmoothRampSum

/-- The `C²` cubic ramp `t ↦ max(0, t)³`, vanishing for `t ≤ 0`. -/
noncomputable def cubicRamp (t : ℝ) : ℝ := if t ≤ 0 then 0 else t ^ 3

private noncomputable def cubicRampDeriv (t : ℝ) : ℝ := if t ≤ 0 then 0 else 3 * t ^ 2

private noncomputable def cubicRampDeriv2 (t : ℝ) : ℝ := if t ≤ 0 then 0 else 6 * t

private lemma cubicRamp_nonneg (t : ℝ) : 0 ≤ cubicRamp t := by
  dsimp only [cubicRamp]; split_ifs with h <;> [exact le_rfl; exact pow_nonneg (le_of_not_ge h) 3]

private lemma cubicRampDeriv_nonneg (t : ℝ) : 0 ≤ cubicRampDeriv t := by
  dsimp only [cubicRampDeriv]; split_ifs with h <;> [exact le_rfl; positivity]

private lemma cubicRampDeriv2_nonneg (t : ℝ) : 0 ≤ cubicRampDeriv2 t := by
  dsimp only [cubicRampDeriv2]; split_ifs with h <;> [exact le_rfl; linarith [not_le.mp h]]

private lemma hasDerivAt_cubicRamp (t : ℝ) : HasDerivAt cubicRamp (cubicRampDeriv t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : cubicRamp =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (isOpen_Iio.mem_nhds ht) fun x (hx : x < 0) ↦ by
        simp [cubicRamp, hx.le]
    simpa [cubicRampDeriv, ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [cubicRampDeriv, le_rfl, ↓reduceIte]; rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun x : ℝ ↦ x ^ 2) (fun x ↦ ?_)
      (by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    simp only [zero_add, cubicRamp, le_rfl, ↓reduceIte, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    split_ifs with hx
    · simp [sq_nonneg]
    · have hxpos : 0 < x := not_le.mp hx
      rw [abs_of_pos (by positivity), show x⁻¹ * x ^ 3 = x ^ 2 by field_simp [hxpos.ne']]
  · have hev : cubicRamp =ᶠ[𝓝 t] fun x ↦ x ^ 3 :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun x (hx : 0 < x) ↦ by
        simp [cubicRamp, not_le.mpr hx]
    simpa [cubicRampDeriv, not_le.mpr ht, mul_comm] using
      (hasDerivAt_pow 3 t).congr_of_eventuallyEq hev

private lemma hasDerivAt_cubicRampDeriv (t : ℝ) :
    HasDerivAt cubicRampDeriv (cubicRampDeriv2 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : cubicRampDeriv =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (isOpen_Iio.mem_nhds ht) fun x (hx : x < 0) ↦ by
        simp [cubicRampDeriv, hx.le]
    simpa [cubicRampDeriv2, ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [cubicRampDeriv2, le_rfl, ↓reduceIte]; rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun x : ℝ ↦ 3 * |x|) (fun x ↦ ?_) (by
      simpa using ((by fun_prop : Continuous fun x : ℝ ↦ 3 * |x|).tendsto 0).mono_left
        nhdsWithin_le_nhds)
    simp only [zero_add, cubicRampDeriv, le_rfl, ↓reduceIte, sub_zero, smul_eq_mul,
      Real.norm_eq_abs]
    split_ifs with hx
    · simp [abs_nonneg]
    · have hxpos : 0 < x := not_le.mp hx
      rw [abs_of_pos (by positivity), abs_of_pos hxpos,
        show x⁻¹ * (3 * x ^ 2) = 3 * x by field_simp [hxpos.ne']]
  · have hev : cubicRampDeriv =ᶠ[𝓝 t] fun x ↦ 3 * x ^ 2 :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun x (hx : 0 < x) ↦ by
        simp [cubicRampDeriv, not_le.mpr hx]
    have h : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (6 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (3 : ℝ) using 1; ring
    simpa [cubicRampDeriv2, not_le.mpr ht] using h.congr_of_eventuallyEq hev

private lemma contDiff_cubicRamp : ContDiff ℝ 2 cubicRamp := by
  have hcont2 : Continuous cubicRampDeriv2 := by
    rw [show cubicRampDeriv2 = fun t : ℝ ↦ 6 * max 0 t by
      ext t; dsimp only [cubicRampDeriv2]; split_ifs with h
      · simp [max_eq_left h]
      · simp [max_eq_right (le_of_not_ge h)]]; fun_prop
  have h1 : ContDiff ℝ 1 cubicRampDeriv :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_cubicRampDeriv t).differentiableAt,
      by rw [show deriv cubicRampDeriv = cubicRampDeriv2 from
        funext fun t ↦ (hasDerivAt_cubicRampDeriv t).deriv]; exact hcont2⟩
  refine (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr
    ⟨fun t ↦ (hasDerivAt_cubicRamp t).differentiableAt, by simp, ?_⟩
  rwa [show deriv cubicRamp = cubicRampDeriv from funext fun t ↦ (hasDerivAt_cubicRamp t).deriv]

/-- Rapidly growing `C²` convex ramp sum `∑' k, a k * cubicRamp (t + 1 - k)`. -/
noncomputable def smoothRampSum (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, a k * cubicRamp (t + 1 - k)

theorem smoothRampSum_eq_finset_sum (a : ℕ → ℝ) {N : ℕ} {t : ℝ} (ht : t + 1 < N) :
    smoothRampSum a t = ∑ k ∈ Finset.range N, a k * cubicRamp (t + 1 - k) := by
  dsimp only [smoothRampSum]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (not_lt.mp (Finset.mem_range.not.mp hk))
  simp [cubicRamp, show t + 1 - k ≤ 0 by linarith]

theorem contDiff_smoothRampSum (a : ℕ → ℝ) : ContDiff ℝ 2 (smoothRampSum a) := by
  refine contDiff_iff_contDiffAt.mpr fun t ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (t + 1)
  have hev : smoothRampSum a =ᶠ[𝓝 t]
      fun x ↦ ∑ k ∈ Finset.range N, a k * cubicRamp (x + 1 - k) :=
    Filter.mem_of_superset ((isOpen_Iio.preimage (continuous_id.add continuous_const)).mem_nhds hN)
      fun x hx ↦ smoothRampSum_eq_finset_sum a hx
  exact (ContDiff.sum fun k _ ↦
    contDiff_const.mul (contDiff_cubicRamp.comp
      ((contDiff_id.add contDiff_const).sub contDiff_const))).contDiffAt.congr_of_eventuallyEq hev

theorem smoothRampSum_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (t : ℝ) :
    0 ≤ smoothRampSum a t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t + 1)
  rw [smoothRampSum_eq_finset_sum a hN]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (cubicRamp_nonneg _)

theorem le_smoothRampSum_of_ge {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {k : ℕ} {t : ℝ}
    (ht : (k : ℝ) ≤ t) : a k ≤ smoothRampSum a t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (t + 1) ((k : ℝ) + 1))
  have hN1 : t + 1 < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have hkN : k < N := by
    have : (k : ℝ) < (N : ℝ) := by linarith [le_max_right (t + 1) ((k : ℝ) + 1)]
    exact_mod_cast this
  rw [smoothRampSum_eq_finset_sum a hN1]
  have hterm : a k ≤ a k * cubicRamp (t + 1 - k) := by
    have hge1 : 1 ≤ t + 1 - (k : ℝ) := by linarith
    have hpos : ¬ (t + 1 - (k : ℝ) ≤ 0) := by linarith
    have hpow : 1 ≤ (t + 1 - (k : ℝ)) ^ 3 := one_le_pow₀ hge1
    simpa [cubicRamp, hpos] using mul_le_mul_of_nonneg_left hpow (ha k)
  exact hterm.trans (Finset.single_le_sum (f := fun j ↦ a j * cubicRamp (t + 1 - j))
    (fun j _ ↦ mul_nonneg (ha j) (cubicRamp_nonneg _)) (Finset.mem_range.mpr hkN))

private lemma hasDerivAt_smoothRampSum (a : ℕ → ℝ) {N : ℕ} {t : ℝ} (ht : t + 1 < N) :
    HasDerivAt (smoothRampSum a)
      (∑ k ∈ Finset.range N, a k * cubicRampDeriv (t + 1 - k)) t := by
  have hev : smoothRampSum a =ᶠ[𝓝 t]
      fun x ↦ ∑ k ∈ Finset.range N, a k * cubicRamp (x + 1 - k) :=
    Filter.mem_of_superset ((isOpen_Iio.preimage (continuous_id.add continuous_const)).mem_nhds ht)
      fun x hx ↦ smoothRampSum_eq_finset_sum a hx
  refine (HasDerivAt.fun_sum fun k _ ↦ ?_).congr_of_eventuallyEq hev
  have hlin : HasDerivAt (fun x : ℝ ↦ x + 1 - (k : ℝ)) 1 t := by
    simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).sub_const (k : ℝ)
  simpa using ((hasDerivAt_cubicRamp (t + 1 - k)).comp t hlin).const_mul (a k)

theorem deriv_smoothRampSum_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (t : ℝ) :
    0 ≤ deriv (smoothRampSum a) t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t + 1)
  rw [(hasDerivAt_smoothRampSum a hN).deriv]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (cubicRampDeriv_nonneg _)

theorem le_deriv_smoothRampSum_of_ge {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {k : ℕ} {t : ℝ}
    (ht : (k : ℝ) ≤ t) : a k ≤ deriv (smoothRampSum a) t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (t + 1) ((k : ℝ) + 1))
  have hN1 : t + 1 < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have hkN : k < N := by
    have : (k : ℝ) < (N : ℝ) := by linarith [le_max_right (t + 1) ((k : ℝ) + 1)]
    exact_mod_cast this
  rw [(hasDerivAt_smoothRampSum a hN1).deriv]
  have hterm : a k ≤ a k * cubicRampDeriv (t + 1 - k) := by
    have hge1 : 1 ≤ t + 1 - (k : ℝ) := by linarith
    have hpos : ¬ (t + 1 - (k : ℝ) ≤ 0) := by linarith
    have hpow : 1 ≤ 3 * (t + 1 - (k : ℝ)) ^ 2 := by nlinarith
    simpa [cubicRampDeriv, hpos] using mul_le_mul_of_nonneg_left hpow (ha k)
  exact hterm.trans (Finset.single_le_sum (f := fun j ↦ a j * cubicRampDeriv (t + 1 - j))
    (fun j _ ↦ mul_nonneg (ha j) (cubicRampDeriv_nonneg _)) (Finset.mem_range.mpr hkN))

theorem iteratedDeriv_two_smoothRampSum_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (t : ℝ) :
    0 ≤ iteratedDeriv 2 (smoothRampSum a) t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t + 1)
  have hev : deriv (smoothRampSum a) =ᶠ[𝓝 t]
      fun x ↦ ∑ k ∈ Finset.range N, a k * cubicRampDeriv (x + 1 - k) :=
    Filter.mem_of_superset ((isOpen_Iio.preimage (continuous_id.add continuous_const)).mem_nhds hN)
      fun x hx ↦ (hasDerivAt_smoothRampSum a hx).deriv
  have hd2 : HasDerivAt (deriv (smoothRampSum a))
      (∑ k ∈ Finset.range N, a k * cubicRampDeriv2 (t + 1 - k)) t := by
    refine (HasDerivAt.fun_sum fun k _ ↦ ?_).congr_of_eventuallyEq hev
    have hlin : HasDerivAt (fun x : ℝ ↦ x + 1 - (k : ℝ)) 1 t := by
      simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).sub_const (k : ℝ)
    simpa using ((hasDerivAt_cubicRampDeriv (t + 1 - k)).comp t hlin).const_mul (a k)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (cubicRampDeriv2_nonneg _)

end SmoothRampSum

section LocalizedFriedrichs

variable {ι : Type*} [Fintype ι]

private noncomputable def dbarC [DecidableEq ι] (u : (ι → ℂ) → ℂ) (j : ι) (z : ι → ℂ) :=
  conjWirtingerDeriv u z (Pi.single j 1)

private noncomputable def wderivC [DecidableEq ι] (u : (ι → ℂ) → ℂ) (j : ι) (z : ι → ℂ) :=
  wirtingerDeriv u z (Pi.single j 1)

private lemma cont_dbar {g : (ι → ℂ) → ℂ} (hg : ContDiff ℝ 1 g) (v : ι → ℂ) :
    Continuous fun z ↦ conjWirtingerDeriv g z v := by
  have d := hg.continuous_fderiv one_ne_zero
  simp only [conjWirtingerDeriv_apply]
  exact (((d.clm_apply continuous_const).add
    ((d.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹)

private lemma cont_wderiv {g : (ι → ℂ) → ℂ} (hg : ContDiff ℝ 1 g) (v : ι → ℂ) :
    Continuous fun z ↦ wirtingerDeriv g z v := by
  have d := hg.continuous_fderiv one_ne_zero
  simp only [wirtingerDeriv_apply]
  exact (((d.clm_apply continuous_const).sub
    ((d.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹)

private lemma hcs_dbar {g : (ι → ℂ) → ℂ} (hgc : HasCompactSupport g) (v : ι → ℂ) :
    HasCompactSupport fun z ↦ conjWirtingerDeriv g z v :=
  .of_support_subset_isCompact hgc fun z hz ↦ by_contra fun hz0 ↦ hz <| by
    change conjWirtingerDeriv g z v = 0
    rw [(notMem_tsupport_iff_eventuallyEq.1 hz0).conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]
    simp

private lemma hcs_wderiv {g : (ι → ℂ) → ℂ} (hgc : HasCompactSupport g) (v : ι → ℂ) :
    HasCompactSupport fun z ↦ wirtingerDeriv g z v :=
  .of_support_subset_isCompact hgc fun z hz ↦ by_contra fun hz0 ↦ hz <| by
    change wirtingerDeriv g z v = 0
    rw [(notMem_tsupport_iff_eventuallyEq.1 hz0).wirtingerDeriv_eq, wirtingerDeriv_apply]
    simp

private lemma fderiv_ofReal_sub_apply' {κ : (ι → ℂ) → ℝ} (hκ : ContDiff ℝ ∞ κ) (x y w : ι → ℂ) :
    fderiv ℝ (fun t ↦ (κ (x - t) : ℂ)) y w = -(fderiv ℝ κ (x - y) w : ℂ) := by
  have hd : HasFDerivAt (fun t ↦ κ (x - t)) (-fderiv ℝ κ (x - y)) y :=
    ((hκ.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)).congr_fderiv (by ext; simp)
  exact (DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp y hd).fderiv w).trans (by simp)

variable [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)}

private lemma integrable_fderiv_sub_smul' {κ : (ι → ℂ) → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hκc : HasCompactSupport κ) {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ) (x w : ι → ℂ) :
    Integrable (fun y ↦ fderiv ℝ κ (x - y) w • F y) μ :=
  hF.integrable_smul_left_of_hasCompactSupport
    (((hκ.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (continuous_const.sub continuous_id))
    (HasCompactSupport.of_support_subset_isCompact
      ((hκc.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft x)) fun _ hy ↦ by_contra fun hy0 ↦
        hy (by simp [show fderiv ℝ κ (x - _) = 0 from
          (notMem_tsupport_iff_eventuallyEq.1 hy0).self_of_nhds]))

omit [Fintype ι] in
private lemma tendsto_integral_norm_sq_mul_wt {w : (ι → ℂ) → ℝ} (hw : Continuous w)
    (hw0 : ∀ z, 0 ≤ w z) {B : Set (ι → ℂ)} (hB : IsCompact B) {qm : ℕ → (ι → ℂ) → ℂ}
    {q₀ : (ι → ℂ) → ℂ} (hq₀ : MemLp q₀ 2 μ) (hqm : ∀ m, MemLp (qm m) 2 μ)
    (hsupp₀ : ∀ z, z ∉ B → q₀ z = 0) (hsuppm : ∀ m z, z ∉ B → qm m z = 0)
    (hlim : Tendsto (fun m ↦ eLpNorm (qm m - q₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ z, ‖qm m z‖ ^ 2 * w z ∂μ) atTop (𝓝 (∫ z, ‖q₀ z‖ ^ 2 * w z ∂μ)) := by
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn (Real.continuous_sqrt.comp hw).continuousOn
  let sw : (ι → ℂ) → ℝ := fun z ↦ √(w z)
  have hmul {g : (ι → ℂ) → ℂ} (hg : MemLp g 2 μ) (hg0 : ∀ z, z ∉ B → g z = 0) :
      MemLp (fun z ↦ sw z • g z) 2 μ :=
    MemLp.of_le_mul (c := M) hg
      ((Real.continuous_sqrt.comp hw).aestronglyMeasurable.smul hg.aestronglyMeasurable)
      (.of_forall fun z ↦ by
        by_cases hz : z ∈ B
        · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _)
        · simp [hg0 z hz])
  have hM0 : Tendsto (fun m ↦ ‖M‖ₑ * eLpNorm (qm m - q₀) 2 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr eNorm_ne_top)
  have hlim_m :
      Tendsto (fun m ↦ eLpNorm ((fun z ↦ sw z • qm m z) - fun z ↦ sw z • q₀ z) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hM0 (fun _ ↦ zero_le) fun m ↦ by
      rw [← eLpNorm_const_smul (c := M) (f := qm m - q₀)]
      refine eLpNorm_mono_ae ((hmul (hqm m) (hsuppm m)).sub (hmul hq₀ hsupp₀)).aestronglyMeasurable
        (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ B
      · simp only [Pi.sub_apply, Pi.smul_apply, ← smul_sub, norm_smul]
        exact mul_le_mul_of_nonneg_right ((hM z hz).trans (le_abs_self _)) (norm_nonneg _)
      · simp [hsuppm m z hz, hsupp₀ z hz]
  have hsq (g : (ι → ℂ) → ℂ) (z : ι → ℂ) : ‖sw z • g z‖ ^ 2 = ‖g z‖ ^ 2 * w z := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw0 z),
      mul_comm]
  simpa only [hsq] using tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hmul hq₀ hsupp₀)
    (fun m ↦ hmul (hqm m) (hsuppm m)) hlim_m

variable [μ.IsAddHaarMeasure]

private noncomputable def mollR (μ : Measure (ι → ℂ)) {r : ℝ} (hr : 0 < r) (m : ℕ)
    (F : (ι → ℂ) → ℂ) : (ι → ℂ) → ℂ :=
  (ContDiffBump.shrinking (c := (0 : ι → ℂ)) hr m).normed μ ⋆[lsmul ℝ ℝ, μ] F

private lemma contDiff_mollR {r : ℝ} (hr : 0 < r) {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ)
    (m : ℕ) : ContDiff ℝ ∞ (mollR μ hr m F) :=
  let ρ := ContDiffBump.shrinking (c := (0 : ι → ℂ)) hr m
  ρ.hasCompactSupport_normed.contDiff_convolution_left _ (ρ.contDiff_normed (n := (⊤ : ℕ∞))) hF

private lemma tsupport_mollR_subset {r : ℝ} (hr : 0 < r) {K : Set (ι → ℂ)} {q : (ι → ℂ) → ℂ}
    (hq : tsupport q ⊆ K) (m : ℕ) :
    tsupport (mollR μ hr m q) ⊆ closedBall (0 : ι → ℂ) r + K := fun _ hz ↦ by
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1
    ((ContDiffBump.shrinking (c := (0 : ι → ℂ)) hr m).tsupport_normed_convolution_subset
      (μ := μ) (g := q) hz)
  rw [mem_closedBall_zero_iff, ContDiffBump.rOut_shrinking] at ha
  exact Set.add_mem_add
    (mem_closedBall_zero_iff.mpr (ha.trans (div_le_self hr.le (by simp)))) (hq hb)

private lemma tendsto_eLpNorm_mollR_sub {r : ℝ} (hr : 0 < r) {q : (ι → ℂ) → ℂ}
    (hq : MemLp q 2 μ) :
    Tendsto (fun m ↦ eLpNorm (mollR μ hr m q - q) 2 μ) atTop (𝓝 0) :=
  tendsto_eLpNorm_normed_convolution_sub (mu := μ) (p := 2) (by norm_num)
    (ContDiffBump.tendsto_rOut_shrinking (c := (0 : ι → ℂ)) hr) hq

private noncomputable def mollKernelR (μ : Measure (ι → ℂ)) {r : ℝ} (hr : 0 < r) (m : ℕ)
    (x y : ι → ℂ) : ℂ :=
  ((ContDiffBump.shrinking (c := (0 : ι → ℂ)) hr m).normed μ (x - y) : ℂ)

private lemma contDiff_hasCompactSupport_mollKernelR {r : ℝ} (hr : 0 < r) (m : ℕ) (x : ι → ℂ) :
    ContDiff ℝ ∞ (mollKernelR μ hr m x) ∧ HasCompactSupport (mollKernelR μ hr m x) :=
  let ρ := ContDiffBump.shrinking (c := (0 : ι → ℂ)) hr m
  ⟨ofRealCLM.contDiff.comp
      ((ρ.contDiff_normed (n := (⊤ : ℕ∞))).comp (contDiff_const.sub contDiff_id)),
    (ρ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)).comp_left ofReal_zero⟩

private lemma mollR_eq_integral {r : ℝ} (hr : 0 < r) (m : ℕ) (F : (ι → ℂ) → ℂ) (x : ι → ℂ) :
    mollR μ hr m F x = ∫ y, F y * mollKernelR μ hr m x y ∂μ := by
  rw [mollR, ← convolution_flip, convolution_def]
  exact integral_congr_ae (.of_forall fun y ↦ by
    simp only [mollKernelR, flip_apply, lsmul_apply, real_smul]; ring)

private lemma fderiv_combo_mollR {r : ℝ} (hr : 0 < r) {F : (ι → ℂ) → ℂ}
    (hF : LocallyIntegrable F μ) (s : ℂ) (m : ℕ) (x v : ι → ℂ) :
    (2 : ℂ)⁻¹ • (fderiv ℝ (mollR μ hr m F) x v + s • fderiv ℝ (mollR μ hr m F) x (I • v)) =
      -∫ y, F y * ((2 : ℂ)⁻¹ • (fderiv ℝ (mollKernelR μ hr m x) y v +
        s • fderiv ℝ (mollKernelR μ hr m x) y (I • v))) ∂μ := by
  let ρ := ContDiffBump.shrinking (c := (0 : ι → ℂ)) hr m
  let κ := ρ.normed μ
  have hκc : HasCompactSupport κ := ρ.hasCompactSupport_normed
  have hκ : ContDiff ℝ ∞ κ := ρ.contDiff_normed (n := (⊤ : ℕ∞))
  have hfd (w : ι → ℂ) :
      fderiv ℝ (mollR μ hr m F) x w = ∫ y, fderiv ℝ κ (x - y) w • F y ∂μ := by
    rw [mollR, ← convolution_flip,
      (hκc.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip hF (hκ.of_le (by simp)) x).fderiv,
      convolution_precompR_apply (lsmul ℝ ℝ).flip hF (hκc.fderiv ℝ)
        (hκ.continuous_fderiv (by simp)) x w]
    rfl
  have hi := integrable_fderiv_sub_smul' hκ hκc hF x
  rw [hfd v, hfd (I • v), ← integral_smul s,
    ← integral_add (hi v) (show Integrable (fun y ↦ s • (fderiv ℝ κ (x - y) (I • v) • F y)) μ
      from (hi (I • v)).smul s), ← integral_smul (2 : ℂ)⁻¹, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  rw [show mollKernelR μ hr m x = fun t ↦ (κ (x - t) : ℂ) from rfl]
  simp only [fderiv_ofReal_sub_apply' hκ x y, real_smul, smul_eq_mul]
  ring

private lemma tendsto_integral_norm_sq_mul_mollR {r : ℝ} (hr : 0 < r) {w : (ι → ℂ) → ℝ}
    (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) {K : Set (ι → ℂ)} (hK : IsCompact K)
    {q : (ι → ℂ) → ℂ} (hq_l2 : MemLp q 2 μ) (hq_supp : tsupport q ⊆ K) :
    Tendsto (fun m ↦ ∫ z, ‖mollR μ hr m q z‖ ^ 2 * w z ∂μ) atTop
      (𝓝 (∫ z, ‖q z‖ ^ 2 * w z ∂μ)) := by
  let K1 : Set (ι → ℂ) := closedBall (0 : ι → ℂ) r + K
  have hK1_cpt : IsCompact K1 := (isCompact_closedBall 0 r).add hK
  have hK_sub : K ⊆ K1 := fun z hz ↦ by
    simpa only [zero_add] using Set.add_mem_add (mem_closedBall_self (x := (0 : ι → ℂ)) hr.le) hz
  have hconv_B (m : ℕ) (z : ι → ℂ) (hz : z ∉ K1) : mollR μ hr m q z = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hz (tsupport_mollR_subset hr hq_supp m hm)
  exact tendsto_integral_norm_sq_mul_wt hw hw0 hK1_cpt hq_l2
    (fun m ↦ (contDiff_mollR hr (hq_l2.locallyIntegrable (by norm_num)) m).continuous
      |>.memLp_of_hasCompactSupport (HasCompactSupport.intro hK1_cpt (hconv_B m)))
    (fun _ hz ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hK_sub (hq_supp hm)))
    hconv_B (tendsto_eLpNorm_mollR_sub hr hq_l2)

variable [DecidableEq ι]

private lemma dbarC_mollR_eq {r : ℝ} (hr : 0 < r) {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ)
    (m : ℕ) (j : ι) (x : ι → ℂ) :
    dbarC (mollR μ hr m F) j x = -∫ y, F y * dbarC (mollKernelR μ hr m x) j y ∂μ := by
  simpa only [dbarC, conjWirtingerDeriv_apply] using fderiv_combo_mollR hr hF I m x (Pi.single j 1)

private lemma wderivC_mollR_eq {r : ℝ} (hr : 0 < r) {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ)
    (m : ℕ) (j : ι) (x : ι → ℂ) :
    wderivC (mollR μ hr m F) j x = -∫ y, F y * wderivC (mollKernelR μ hr m x) j y ∂μ := by
  simpa only [wderivC, wirtingerDeriv_apply, sub_eq_add_neg, neg_smul] using
    fderiv_combo_mollR hr hF (-I) m x (Pi.single j 1)

private lemma dbar_mollR_cutoff_sub_eq {r : ℝ} (hr : 0 < r) {K0 : Set (ι → ℂ)}
    {g : ι → (ι → ℂ) → ℂ} (hg_loc : ∀ j, LocallyIntegrable (g j) μ)
    (hg_closed : ∀ η : (ι → ℂ) → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ K0 →
      ∀ j k : ι, ∫ z, g k z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ =
        ∫ z, g j z * conjWirtingerDeriv η z (Pi.single k 1) ∂μ)
    {χC : (ι → ℂ) → ℂ} (hχC_sm : ContDiff ℝ ∞ χC) (hχC_supp : tsupport χC ⊆ K0)
    (hh_loc : ∀ j, LocallyIntegrable (fun z ↦ χC z * g j z) μ) (m : ℕ) (j k : ι) (x : ι → ℂ) :
    dbarC (mollR μ hr m fun z ↦ χC z * g k z) j x -
        dbarC (mollR μ hr m fun z ↦ χC z * g j z) k x =
      mollR μ hr m (fun z ↦ dbarC χC j z * g k z - dbarC χC k z * g j z) x := by
  let η := mollKernelR μ hr m x
  obtain ⟨hη_sm, hη_cpt⟩ := contDiff_hasCompactSupport_mollKernelR (μ := μ) hr m x
  have hts_mul : tsupport (χC * η) ⊆ K0 :=
    (tsupport_mul_subset_left (f := χC) (g := η)).trans hχC_supp
  have htest := hg_closed (χC * η) (hχC_sm.mul hη_sm) hη_cpt.mul_left hts_mul j k
  have hleib (i : ι) (y : ι → ℂ) :
      conjWirtingerDeriv (χC * η) y (Pi.single i 1) =
        χC y * dbarC η i y + dbarC χC i y * η y := by
    have hm_eq := DFunLike.congr_fun
      (conjWirtingerDeriv_fun_mul (hχC_sm.differentiable (by simp) y)
        (hη_sm.differentiable (by simp) y)) (Pi.single i 1)
    change conjWirtingerDeriv (fun t ↦ χC t * η t) y (Pi.single i 1) = _
    rw [hm_eq]; simp only [dbarC, add_apply, smul_apply, smul_eq_mul]; ring
  simp_rw [hleib, mul_add] at htest
  have hi1 (a b : ι) : Integrable (fun y ↦ (χC y * g a y) * dbarC η b y) μ :=
    (hh_loc a).integrable_smul_right_of_hasCompactSupport
      (cont_dbar (hη_sm.of_le (by simp)) _) (hcs_dbar hη_cpt _)
  have hi2 (a b : ι) : Integrable (fun y ↦ (dbarC χC b y * g a y) * η y) μ :=
    ((hg_loc a).integrable_smul_left_of_hasCompactSupport
      ((cont_dbar (hχC_sm.of_le (by simp)) (Pi.single b 1)).mul hη_sm.continuous)
      hη_cpt.mul_left).congr
      (.of_forall fun _ ↦ by simp only [dbarC, Pi.mul_apply, smul_eq_mul]; ring)
  have hsplit (a b : ι) :
      ∫ y, g a y * (χC y * dbarC η b y) + g a y * (dbarC χC b y * η y) ∂μ =
        ∫ y, (χC y * g a y) * dbarC η b y ∂μ + ∫ y, (dbarC χC b y * g a y) * η y ∂μ :=
    (integral_congr_ae (.of_forall fun _ ↦ by ring)).trans (integral_add (hi1 a b) (hi2 a b))
  rw [hsplit k j, hsplit j k] at htest
  rw [dbarC_mollR_eq hr (hh_loc k) m j x, dbarC_mollR_eq hr (hh_loc j) m k x, mollR_eq_integral,
    show (fun y ↦ (dbarC χC j y * g k y - dbarC χC k y * g j y) * mollKernelR μ hr m x y) =
        fun y ↦ (dbarC χC j y * g k y) * η y - (dbarC χC k y * g j y) * η y by
      ext y; simp [η, sub_mul], integral_sub (hi2 k j) (hi2 j k)]
  dsimp only [η] at htest ⊢
  linear_combination -htest

private lemma adj_mollR_cutoff_eq {r : ℝ} (hr : 0 < r) {K0 : Set (ι → ℂ)}
    {φ : (ι → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {g : ι → (ι → ℂ) → ℂ} {θ : (ι → ℂ) → ℂ} (hg_loc : ∀ j, LocallyIntegrable (g j) μ)
    (hθ_loc : LocallyIntegrable θ μ)
    (hg_div : ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w → tsupport w ⊆ K0 →
      ∑ j : ι, ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z * Real.exp (-φ z) ∂μ =
        ∫ z, conj (w z) * θ z * Real.exp (-φ z) ∂μ)
    {χ : (ι → ℂ) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ K0)
    (hh_loc : ∀ j, LocallyIntegrable (fun z ↦ (χ z : ℂ) * g j z) μ) (m : ℕ) (x : ι → ℂ) :
    let χC : (ι → ℂ) → ℂ := fun z ↦ (χ z : ℂ)
    let dφ (j : ι) (z : ι → ℂ) : ℂ := wderivC (fun y ↦ (φ y : ℂ)) j z
    let rawDiv (z : ι → ℂ) : ℂ :=
      (χC z * θ z - ∑ j : ι, wderivC χC j z * g j z) - ∑ j : ι, dφ j z * (χC z * g j z)
    weightedDelBarAdjOne φ (fun j ↦ mollR μ hr m fun z ↦ χC z * g j z) x =
      mollR μ hr m rawDiv x + ∑ j : ι, dφ j x * mollR μ hr m (fun z ↦ χC z * g j z) x := by
  intro χC dφ rawDiv
  let η := mollKernelR μ hr m x
  obtain ⟨hη_sm, hη_cpt⟩ := contDiff_hasCompactSupport_mollKernelR (μ := μ) hr m x
  have hχC_sm : ContDiff ℝ ∞ χC := ofRealCLM.contDiff.comp hχ_sm
  have hdφ_cont (j : ι) : Continuous (dφ j) :=
    cont_wderiv (ofRealCLM.contDiff.comp (hφ.of_le (by norm_num))) _
  let u_re : (ι → ℂ) → ℝ := fun y ↦
    Real.exp (φ y) * (χ y * (ContDiffBump.shrinking (c := (0 : ι → ℂ)) hr m).normed μ (x - y))
  let w_test : (ι → ℂ) → ℂ := fun y ↦ (u_re y : ℂ)
  have hw_eq : w_test = fun t ↦ (Real.exp (φ t) : ℂ) * (χC * η) t := by
    ext; simp [w_test, u_re, χC, η, mollKernelR]
  have hw_supp : tsupport w_test ⊆ K0 := by
    rw [hw_eq]
    exact (tsupport_mul_subset_right).trans
      ((tsupport_mul_subset_left (f := χC) (g := η)).trans
        ((tsupport_comp_subset ofReal_zero χ).trans hχ_supp))
  have htest := hg_div w_test
    (hw_eq ▸ ((ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ)).mul
      ((hχC_sm.mul hη_sm).of_le (by simp))))
    (hw_eq ▸ (hη_cpt.mul_left.mul_left)) hw_supp
  have hd_w_pt (j : ι) (y : ι → ℂ) :
      conj (conjWirtingerDeriv w_test y (Pi.single j 1)) * g j y * Real.exp (-φ y) =
        (dφ j y * (χC y * g j y) + wderivC χC j y * g j y) * η y +
          (χC y * g j y) * wderivC η j y := by
    have hconj :
        conj (conjWirtingerDeriv w_test y (Pi.single j 1)) =
          wirtingerDeriv w_test y (Pi.single j 1) := by
      simpa only [conj_conj] using
        congrArg conj (conjWirtingerDeriv_ofReal_comp_apply u_re y (Pi.single j 1))
    have htw := exp_mul_wirtingerDeriv_exp_neg_mul (φ := -φ) (w := χC * η)
      (hφ.differentiable (by norm_num) y).neg
      ((hχC_sm.differentiable (by simp) y).mul (hη_sm.differentiable (by simp) y)) j
    simp only [Pi.neg_apply, neg_neg] at htw
    have hleib := wirtingerDeriv_smul_apply
      (hχC_sm.differentiable (by simp) y) (hη_sm.differentiable (by simp) y) (Pi.single j 1)
    simp only [smul_eq_mul] at hleib
    have hd_negφ : wirtingerDeriv (fun t ↦ ((-φ t : ℝ) : ℂ)) y (Pi.single j 1) = -dφ j y := by
      dsimp only [dφ, wderivC]
      rw [show (fun t ↦ ((-φ t : ℝ) : ℂ)) = -(fun t ↦ (φ t : ℂ)) by ext; simp,
        wirtingerDeriv_apply, fderiv_neg, wirtingerDeriv_apply]
      simp only [neg_apply, smul_eq_mul]; ring
    rw [hconj, hw_eq, show wirtingerDeriv (fun t ↦ (Real.exp (φ t) : ℂ) * (χC * η) t) y
          (Pi.single j 1) * g j y * (Real.exp (-φ y) : ℂ) =
        ((Real.exp (-φ y) : ℂ) * wirtingerDeriv (fun t ↦ (Real.exp (φ t) : ℂ) * (χC * η) t) y
          (Pi.single j 1)) * g j y by ring,
      htw, twistedWirtingerDeriv_def, show χC * η = fun t ↦ χC t * η t from rfl, hleib]
    dsimp only [Pi.neg_apply, wderivC]; rw [hd_negφ]; ring
  have hw_rhs (y : ι → ℂ) : conj (w_test y) * θ y * Real.exp (-φ y) = χC y * θ y * η y := by
    rw [show conj (w_test y) = (Real.exp (φ y) : ℂ) * (χC y * η y) by
      dsimp only [w_test]; rw [conj_ofReal]; simp [u_re, χC, η, mollKernelR]]
    have hexp : (Real.exp (φ y) : ℂ) * (Real.exp (-φ y) : ℂ) = 1 := by
      rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
    linear_combination (χC y * η y * θ y) * hexp
  have hi_12 (j : ι) :
      Integrable (fun y ↦ (dφ j y * (χC y * g j y) + wderivC χC j y * g j y) * η y) μ :=
    (((hh_loc j).integrable_smul_left_of_hasCompactSupport ((hdφ_cont j).mul hη_sm.continuous)
      hη_cpt.mul_left).add ((hg_loc j).integrable_smul_left_of_hasCompactSupport
        ((cont_wderiv (hχC_sm.of_le (by simp)) (Pi.single j 1)).mul
          hη_sm.continuous) hη_cpt.mul_left)).congr (.of_forall fun _ ↦ by
        simp only [wderivC, χC, Pi.add_apply, Pi.mul_apply, smul_eq_mul]; ring)
  have hi_3 (j : ι) : Integrable (fun y ↦ (χC y * g j y) * wderivC η j y) μ :=
    (hh_loc j).integrable_smul_right_of_hasCompactSupport
      (cont_wderiv (hη_sm.of_le (by simp)) _) (hcs_wderiv hη_cpt _)
  have hi_θ : Integrable (fun y ↦ χC y * θ y * η y) μ :=
    (hθ_loc.integrable_smul_left_of_hasCompactSupport (hχC_sm.continuous.mul hη_sm.continuous)
      hη_cpt.mul_left).congr (.of_forall fun _ ↦ by simp only [Pi.mul_apply, smul_eq_mul]; ring)
  simp_rw [hd_w_pt, hw_rhs, integral_add (hi_12 _) (hi_3 _), sum_add_distrib,
    ← integral_finsetSum Finset.univ fun j _ ↦ hi_12 j] at htest
  have hconv_raw :
      mollR μ hr m rawDiv x =
        ∫ y, χC y * θ y * η y ∂μ -
          ∫ y, ∑ j : ι, (dφ j y * (χC y * g j y) + wderivC χC j y * g j y) * η y ∂μ := by
    rw [mollR_eq_integral, ← integral_sub hi_θ (integrable_finsetSum Finset.univ fun j _ ↦ hi_12 j)]
    exact integral_congr_ae (.of_forall fun y ↦ by
      simp only [rawDiv, η, sub_mul, sum_mul, add_mul, sum_add_distrib]; ring)
  rw [weightedDelBarAdjOne_def, ← sum_neg_distrib, Finset.sum_congr rfl fun j _ ↦ show
      -twistedWirtingerDeriv φ j (mollR μ hr m fun z ↦ χC z * g j z) x =
        ∫ y, (χC y * g j y) * wderivC η j y ∂μ + dφ j x * mollR μ hr m (fun z ↦ χC z * g j z) x by
      rw [twistedWirtingerDeriv_def, ← wderivC, wderivC_mollR_eq hr (hh_loc j) m j x]
      dsimp only [dφ, wderivC, η]; ring,
    sum_add_distrib, hconv_raw]
  linear_combination htest

private lemma tendsto_adj_mollR_l2 {r : ℝ} (hr : 0 < r) {K0 : Set (ι → ℂ)} (hK0 : IsCompact K0)
    {φ : (ι → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {h : ι → (ι → ℂ) → ℂ} {divTerm rawDiv : (ι → ℂ) → ℂ}
    (hh_prop : ∀ j, MemLp (h j) 2 μ ∧ tsupport (h j) ⊆ K0)
    (hdiv_prop : MemLp divTerm 2 μ ∧ tsupport divTerm ⊆ K0)
    (hraw_prop : MemLp rawDiv 2 μ ∧ tsupport rawDiv ⊆ K0)
    (hpt_diff : ∀ (m : ℕ) (z : ι → ℂ),
      weightedDelBarAdjOne φ (fun j ↦ mollR μ hr m (h j)) z - divTerm z =
        (mollR μ hr m rawDiv z - rawDiv z) +
          ∑ j : ι, wderivC (fun y ↦ (φ y : ℂ)) j z * (mollR μ hr m (h j) z - h j z)) :
    Tendsto (fun m ↦ ∫ z, ‖weightedDelBarAdjOne φ (fun j ↦ mollR μ hr m (h j)) z‖ ^ 2 *
      Real.exp (-φ z) ∂μ) atTop (𝓝 (∫ z, ‖divTerm z‖ ^ 2 * Real.exp (-φ z) ∂μ)) := by
  let K1 : Set (ι → ℂ) := closedBall (0 : ι → ℂ) r + K0
  have hK1_cpt : IsCompact K1 := (isCompact_closedBall 0 r).add hK0
  have hK0_sub : K0 ⊆ K1 := fun z hz ↦ by
    simpa only [zero_add] using Set.add_mem_add (mem_closedBall_self (x := (0 : ι → ℂ)) hr.le) hz
  have hhm_sm (m : ℕ) (j : ι) : ContDiff ℝ ∞ (mollR μ hr m (h j)) :=
    contDiff_mollR hr ((hh_prop j).1.locallyIntegrable (by norm_num)) m
  have hhm_ts (m : ℕ) (j : ι) : tsupport (mollR μ hr m (h j)) ⊆ K1 :=
    tsupport_mollR_subset hr (hh_prop j).2 m
  let dφ (j : ι) (z : ι → ℂ) : ℂ := wderivC (fun y ↦ (φ y : ℂ)) j z
  have hdφ_cont (j : ι) : Continuous (dφ j) :=
    cont_wderiv (ofRealCLM.contDiff.comp (hφ.of_le (by norm_num))) _
  choose Md hMd using fun j ↦ hK1_cpt.exists_bound_of_continuousOn (hdφ_cont j).continuousOn
  have hAm_supp (m : ℕ) (z : ι → ℂ) (hz : z ∉ K1) :
      weightedDelBarAdjOne φ (fun j ↦ mollR μ hr m (h j)) z = 0 := by
    rw [weightedDelBarAdjOne_def, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hev := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hhm_ts m j hm)
    rw [twistedWirtingerDeriv_def, hev.wirtingerDeriv_eq, hev.self_of_nhds, wirtingerDeriv_apply]
    simp
  have hAm_mem (m : ℕ) : MemLp (weightedDelBarAdjOne φ (fun j ↦ mollR μ hr m (h j))) 2 μ :=
    (Continuous.neg (continuous_finsetSum Finset.univ fun j _ ↦
      (cont_wderiv ((hhm_sm m j).of_le (by simp)) _).sub
        ((hdφ_cont j).mul (hhm_sm m j).continuous))).memLp_of_hasCompactSupport
      (HasCompactSupport.intro hK1_cpt (hAm_supp m))
  have hconv_K1 {q : (ι → ℂ) → ℂ} (hq_ts : tsupport q ⊆ K0) (m : ℕ) {z : ι → ℂ} (hz : z ∉ K1) :
      mollR μ hr m q z - q z = 0 := by
    simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hz (tsupport_mollR_subset hr hq_ts m hm),
      image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hK0_sub (hq_ts hm))]
  let err (m : ℕ) : ℝ≥0∞ := eLpNorm (mollR μ hr m rawDiv - rawDiv) 2 μ +
    ∑ j : ι, ‖(Md j : ℝ)‖ₑ * eLpNorm (mollR μ hr m (h j) - h j) 2 μ
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    simpa only [err, add_zero, sum_const_zero, mul_zero] using
      (tendsto_eLpNorm_mollR_sub hr hraw_prop.1).add
        (tendsto_finsetSum Finset.univ fun j _ ↦
          ENNReal.Tendsto.const_mul (tendsto_eLpNorm_mollR_sub hr (hh_prop j).1)
            (Or.inr eNorm_ne_top))
  have hAm_le (m : ℕ) :
      eLpNorm (weightedDelBarAdjOne φ (fun j ↦ mollR μ hr m (h j)) - divTerm) 2 μ ≤ err m := by
    let r0 := mollR μ hr m rawDiv - rawDiv
    let r1 (j : ι) := mollR μ hr m (h j) - h j
    let dom : (ι → ℂ) → ℝ := (fun z ↦ ‖r0 z‖) + ∑ j ∈ Finset.univ, fun z ↦ ‖Md j‖ * ‖r1 j z‖
    refine (eLpNorm_mono_ae (g := dom) ((hAm_mem m).sub hdiv_prop.1).aestronglyMeasurable
      (.of_forall fun z ↦ (?_ : _ ≤ dom z).trans (le_abs_self (dom z)))).trans ?_
    · simp only [dom, Pi.add_apply, Finset.sum_apply, Pi.sub_apply, hpt_diff m z]
      by_cases hz : z ∈ K1
      · exact (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le.trans
            (mul_le_mul_of_nonneg_right ((hMd j z hz).trans (le_abs_self _)) (norm_nonneg _)))) _)
      · simp [r0, r1, hconv_K1 hraw_prop.2 m hz, fun j ↦ hconv_K1 (hh_prop j).2 m hz]
    · refine (eLpNorm_add_le (by norm_num)).trans ?_
      rw [eLpNorm_norm r0 (((contDiff_mollR hr (hraw_prop.1.locallyIntegrable (by norm_num)) m
        ).continuous.aestronglyMeasurable).sub hraw_prop.1.aestronglyMeasurable)]
      refine add_le_add_right ((eLpNorm_sum_le (by norm_num)).trans
        (Finset.sum_le_sum fun j _ ↦ ?_)) _
      rw [show (fun z ↦ ‖Md j‖ * ‖r1 j z‖) = ‖Md j‖ • fun z ↦ ‖r1 j z‖ from rfl,
        eLpNorm_const_smul,
        eLpNorm_norm (r1 j) ((hhm_sm m j).continuous.aestronglyMeasurable.sub
          (hh_prop j).1.aestronglyMeasurable), eNorm_norm]
  exact tendsto_integral_norm_sq_mul_wt (Real.continuous_exp.comp hφ.continuous.neg)
    (fun _ ↦ Real.exp_nonneg _) hK1_cpt hdiv_prop.1 hAm_mem
    (fun _ hz ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hK0_sub (hdiv_prop.2 hm))) hAm_supp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr_lim (fun _ ↦ zero_le) hAm_le)

private lemma memLp_mul_compact_of_memLp_restrict' {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} {K : Set X} (hK : IsCompact K)
    {p a : X → ℂ} (hp : MemLp p 2 (ν.restrict K)) (ha : Continuous a)
    (ha0 : ∀ z, z ∉ K → a z = 0) :
    MemLp (fun z ↦ a z * p z) 2 ν ∧ tsupport (fun z ↦ a z * p z) ⊆ K := by
  obtain ⟨Ma, hMa⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  have hmeas : AEStronglyMeasurable (fun z ↦ a z * p z) ν := by
    have hind : (fun z ↦ a z * p z) = K.indicator (fun z ↦ a z * p z) := by
      ext z; by_cases hz : z ∈ K
      · simp [indicator_of_mem hz]
      · simp [indicator_of_notMem hz, ha0 z hz]
    rw [hind]
    exact (aestronglyMeasurable_indicator_iff hK.measurableSet).mpr
      (ha.aestronglyMeasurable.restrict.mul hp.aestronglyMeasurable)
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).mpr ?_,
    closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz (by simp [ha0 z hz0])) hK.isClosed⟩
  have hp_int : Integrable (K.indicator fun z ↦ ‖p z‖ ^ 2) ν :=
    (integrable_indicator_iff hK.measurableSet).mpr (hp.integrable_norm_pow two_ne_zero)
  refine (hp_int.const_mul (Ma ^ 2)).mono' (hmeas.norm.pow 2) (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ K
  · rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, indicator_of_mem hz]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hMa z hz) 2) (sq_nonneg _)
  · simp [ha0 z hz, indicator_of_notMem hz]

/-- **Localized cutoff Friedrichs–Hörmander weighted `L²` commutator inequality on open `Ω`.**
For any smooth compactly supported cutoff `χ` with `tsupport χ ⊆ Ω`, multiplying a locally `L²`
distributionally `∂̄`-closed `(0, 1)`-form `g` with weak `ϑ_φ`-divergence `θ` by `χ` satisfies the
Hörmander–Friedrichs commutator estimate on `Ω`. -/
theorem cutoff_friedrichs_weighted_l2_on_open
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    {φ c : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) (hc : ContinuousOn c Ω)
    (hc_pos : ∀ z ∈ Ω, 0 < c z)
    (hlevi : ∀ z ∈ Ω, ∀ v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm φ z v v).re)
    {g : ι → (ι → ℂ) → ℂ} {θ : (ι → ℂ) → ℂ}
    (hg_l2_cpt : ∀ K, IsCompact K → K ⊆ Ω → ∀ j, MemLp (g j) 2 (μ.restrict K))
    (hθ_l2_cpt : ∀ K, IsCompact K → K ⊆ Ω → MemLp θ 2 (μ.restrict K))
    (hg_closed : IsWeakDelBarClosedOn μ Ω g)
    (hg_div : ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w → tsupport w ⊆ Ω →
      ∑ j : ι, ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z * Real.exp (-φ z) ∂μ =
        ∫ z, conj (w z) * θ z * Real.exp (-φ z) ∂μ)
    {χ : (ι → ℂ) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_supp : tsupport χ ⊆ Ω) :
    IntegrableOn (fun z ↦ c z * (∑ j : ι, ‖χ z • g j z‖ ^ 2) * Real.exp (-φ z)) Ω μ ∧
      ∫ z in Ω, c z * (∑ j : ι, ‖χ z • g j z‖ ^ 2) * Real.exp (-φ z) ∂μ ≤
        (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι,
            ∫ z in Ω, ‖conjWirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1) * g k z -
                conjWirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single k 1) * g j z‖ ^ 2 *
              Real.exp (-φ z) ∂μ +
          ∫ z in Ω, ‖(χ z : ℂ) * θ z -
              ∑ j : ι, wirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1) * g j z‖ ^ 2 *
            Real.exp (-φ z) ∂μ := by
  classical
  let K0 : Set (ι → ℂ) := tsupport χ
  have hK0_cpt : IsCompact K0 := hχ_cpt
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK0_cpt.exists_thickening_subset_open hΩ hχ_supp
  let r : ℝ := δ / 4
  have hr_pos : 0 < r := by positivity
  let K1 : Set (ι → ℂ) := closedBall (0 : ι → ℂ) r + K0
  have hK1_cpt : IsCompact K1 := (isCompact_closedBall 0 r).add hK0_cpt
  have hK1_sub : K1 ⊆ Ω := fun z hz ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 hz
    refine hδ_sub (Metric.mem_thickening_iff.mpr ⟨b, hb, ?_⟩)
    rw [dist_eq_norm, add_sub_cancel_right]
    exact (mem_closedBall_zero_iff.mp ha).trans_lt (by dsimp [r]; linarith)
  have hK0_K1 : K0 ⊆ K1 := fun z hz ↦ by
    simpa only [zero_add] using
      Set.add_mem_add (mem_closedBall_self (x := (0 : ι → ℂ)) hr_pos.le) hz
  obtain ⟨ζ, hζ_sm, hζ_01, hζ_one, hζ_cpt, hζ_supp⟩ :=
    hK1_cpt.exists_contDiff_cutoff_eventuallyEq_one hΩ hK1_sub
  let Kζ : Set (ι → ℂ) := tsupport ζ
  have hKζ_cpt : IsCompact Kζ := hζ_cpt
  have hK1_Kζ : K1 ⊆ Kζ := fun z hz ↦ subset_tsupport ζ <| by
    simp [(hζ_one z hz).self_of_nhds]
  -- Smooth global extensions of φ, c, g, θ agreeing with the originals near K1.
  let φe : (ι → ℂ) → ℝ := fun z ↦ if z ∈ Ω then ζ z * φ z else 0
  let ce : (ι → ℂ) → ℝ := fun z ↦ if z ∈ Ω then ζ z * c z else 0
  let ge (j : ι) : (ι → ℂ) → ℂ := fun z ↦ (ζ z : ℂ) * g j z
  let θe : (ι → ℂ) → ℂ := fun z ↦ (ζ z : ℂ) * θ z
  have hφe_sm : ContDiff ℝ 2 φe := by
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ Ω
    · have hev : φe =ᶠ[𝓝 z] fun x ↦ ζ x * φ x :=
        Filter.mem_of_superset (hΩ.mem_nhds hz) fun x hx ↦ by simp [φe, hx]
      exact (((hζ_sm.of_le (by simp)).contDiffAt.mul
        (hφ.contDiffAt (hΩ.mem_nhds hz))).congr_of_eventuallyEq hev)
    · have hz_not : z ∉ Kζ := fun h ↦ hz (hζ_supp h)
      have hev : φe =ᶠ[𝓝 z] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hz_not).mono fun x hx ↦ by
          dsimp only [φe]; split_ifs <;> simp [hx]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hφe_eq_K1 {z : ι → ℂ} (hz : z ∈ K1) : φe =ᶠ[𝓝 z] φ :=
    (Filter.Eventually.and (hΩ.mem_nhds (hK1_sub hz)) (hζ_one z hz)).mono
      fun x ⟨(hxΩ : x ∈ Ω), hx1⟩ ↦ by simp only [φe, hxΩ, ↓reduceIte, hx1, one_mul]
  have hce_cont : Continuous ce := by
    refine continuous_iff_continuousAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ Ω
    · have hev : ce =ᶠ[𝓝 z] fun x ↦ ζ x * c x :=
        Filter.mem_of_superset (hΩ.mem_nhds hz) fun x hx ↦ by simp [ce, hx]
      exact ((hζ_sm.continuous.continuousAt.mul
        (hc.continuousAt (hΩ.mem_nhds hz))).congr hev.symm)
    · have hz_not : z ∉ Kζ := fun h ↦ hz (hζ_supp h)
      have hev : ce =ᶠ[𝓝 z] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hz_not).mono fun x hx ↦ by
          dsimp only [ce]; split_ifs <;> simp [hx]
      exact continuousAt_const.congr hev.symm
  have hce_nn (z : ι → ℂ) : 0 ≤ ce z := by
    dsimp only [ce]; split_ifs with hz
    · exact mul_nonneg (hζ_01 ⟨z, rfl⟩).1 (hc_pos z hz).le
    · exact le_rfl
  have hce_eq_K1 {z : ι → ℂ} (hz : z ∈ K1) : ce z = c z := by
    simp [ce, hK1_sub hz, (hζ_one z hz).self_of_nhds]
  have hge_prop (j : ι) : MemLp (ge j) 2 μ ∧ tsupport (ge j) ⊆ Kζ :=
    memLp_mul_compact_of_memLp_restrict' hKζ_cpt (hg_l2_cpt Kζ hKζ_cpt hζ_supp j)
      (ofRealCLM.contDiff.comp hζ_sm).continuous
      fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]
  have hθe_prop : MemLp θe 2 μ ∧ tsupport θe ⊆ Kζ :=
    memLp_mul_compact_of_memLp_restrict' hKζ_cpt (hθ_l2_cpt Kζ hKζ_cpt hζ_supp)
      (ofRealCLM.contDiff.comp hζ_sm).continuous
      fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]
  have hge_loc (j : ι) : LocallyIntegrable (ge j) μ :=
    (hge_prop j).1.locallyIntegrable (by norm_num)
  have hθe_loc : LocallyIntegrable θe μ := hθe_prop.1.locallyIntegrable (by norm_num)
  have hge_eq_K1 (j : ι) {z : ι → ℂ} (hz : z ∈ K1) : ge j z = g j z := by
    simp [ge, (hζ_one z hz).self_of_nhds]
  have hθe_eq_K1 {z : ι → ℂ} (hz : z ∈ K1) : θe z = θ z := by
    simp [θe, (hζ_one z hz).self_of_nhds]
  have hge_closed : ∀ η : (ι → ℂ) → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ K0 →
      ∀ j k : ι, ∫ z, ge k z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ =
        ∫ z, ge j z * conjWirtingerDeriv η z (Pi.single k 1) ∂μ := fun η hη hηc hηs j k ↦ by
    have hside (a b : ι) :
        ∫ z, ge a z * conjWirtingerDeriv η z (Pi.single b 1) ∂μ =
          ∫ z, g a z * conjWirtingerDeriv η z (Pi.single b 1) ∂μ :=
      integral_congr_ae (.of_forall fun z ↦ by
        dsimp only
        by_cases hz : z ∈ K0
        · rw [hge_eq_K1 a (hK0_K1 hz)]
        · have hnot : z ∉ tsupport η := fun hm ↦ hz (hηs hm)
          rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).conjWirtingerDeriv_eq,
            conjWirtingerDeriv_apply]; simp)
    rw [hside k j, hside j k]
    exact hg_closed.integral_mul_conjWirtingerDeriv_comm hη hηc (hηs.trans hχ_supp) j k
  have hge_div : ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w → tsupport w ⊆ K0 →
      ∑ j : ι, ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * ge j z *
          Real.exp (-φe z) ∂μ =
        ∫ z, conj (w z) * θe z * Real.exp (-φe z) ∂μ := fun w hw hwc hws ↦ by
    have hL (j : ι) :
        ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * ge j z * Real.exp (-φe z) ∂μ =
          ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z * Real.exp (-φ z) ∂μ :=
      integral_congr_ae (.of_forall fun z ↦ by
        dsimp only
        by_cases hz : z ∈ K0
        · rw [hge_eq_K1 j (hK0_K1 hz), (hφe_eq_K1 (hK0_K1 hz)).self_of_nhds]
        · have hnot : z ∉ tsupport w := fun hm ↦ hz (hws hm)
          rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).conjWirtingerDeriv_eq,
            conjWirtingerDeriv_apply]; simp)
    have hR :
        ∫ z, conj (w z) * θe z * Real.exp (-φe z) ∂μ =
          ∫ z, conj (w z) * θ z * Real.exp (-φ z) ∂μ :=
      integral_congr_ae (.of_forall fun z ↦ by
        dsimp only
        by_cases hz : z ∈ K0
        · rw [hθe_eq_K1 (hK0_K1 hz), (hφe_eq_K1 (hK0_K1 hz)).self_of_nhds]
        · have hnot : z ∉ tsupport w := fun hm ↦ hz (hws hm)
          simp [image_eq_zero_of_notMem_tsupport hnot])
    simp_rw [hL, hR]
    exact hg_div w hw hwc (hws.trans hχ_supp)
  let χC : (ι → ℂ) → ℂ := fun z ↦ (χ z : ℂ)
  have hχC_sm : ContDiff ℝ ∞ χC := ofRealCLM.contDiff.comp hχ_sm
  have hχC_supp : tsupport χC ⊆ K0 := tsupport_comp_subset ofReal_zero χ
  have hχC_zero {z : ι → ℂ} (hz : z ∉ K0) : χC z = 0 := by
    simp [χC, image_eq_zero_of_notMem_tsupport hz]
  have hdχ_zero (j : ι) {z : ι → ℂ} (hz : z ∉ K0) : dbarC χC j z = 0 ∧ wderivC χC j z = 0 := by
    have hev : χC =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hχC_supp hm)
    exact ⟨by rw [dbarC, hev.conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]; simp,
      by rw [wderivC, hev.wirtingerDeriv_eq, wirtingerDeriv_apply]; simp⟩
  let h (j : ι) (z : ι → ℂ) : ℂ := χC z * ge j z
  let curlTerm (j k : ι) (z : ι → ℂ) : ℂ := dbarC χC j z * ge k z - dbarC χC k z * ge j z
  let divTerm (z : ι → ℂ) : ℂ := χC z * θe z - ∑ j : ι, wderivC χC j z * ge j z
  let dφe (j : ι) (z : ι → ℂ) : ℂ := wderivC (fun y ↦ (φe y : ℂ)) j z
  have hdφe_cont (j : ι) : Continuous (dφe j) :=
    cont_wderiv (ofRealCLM.contDiff.comp (hφe_sm.of_le (by norm_num))) _
  let rawDiv (z : ι → ℂ) : ℂ := divTerm z - ∑ j : ι, dφe j z * h j z
  have hmul_K0 {p a : (ι → ℂ) → ℂ} (hp : MemLp p 2 μ) (ha : Continuous a)
      (ha0 : ∀ z, z ∉ K0 → a z = 0) :
      MemLp (fun z ↦ a z * p z) 2 μ ∧ tsupport (fun z ↦ a z * p z) ⊆ K0 :=
    memLp_mul_compact_of_memLp_restrict' hK0_cpt (hp.restrict K0) ha ha0
  have hh_prop (j : ι) : MemLp (h j) 2 μ ∧ tsupport (h j) ⊆ K0 :=
    hmul_K0 (hge_prop j).1 hχC_sm.continuous fun _ ↦ hχC_zero
  have hh_loc (j : ι) : LocallyIntegrable (h j) μ := (hh_prop j).1.locallyIntegrable (by norm_num)
  have hsub_sum {F : ι → (ι → ℂ) → ℂ} (hF : ∀ j, MemLp (F j) 2 μ ∧ tsupport (F j) ⊆ K0) :
      MemLp (fun z ↦ ∑ j : ι, F j z) 2 μ ∧ tsupport (fun z ↦ ∑ j : ι, F j z) ⊆ K0 :=
    ⟨memLp_finsetSum Finset.univ fun j _ ↦ (hF j).1,
      closure_minimal (fun _ hz ↦ by_contra fun hz0 ↦ hz (Finset.sum_eq_zero fun j _ ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hz0 ((hF j).2 hm))) hK0_cpt.isClosed⟩
  have hsub_diff {p q : (ι → ℂ) → ℂ} (hp : MemLp p 2 μ ∧ tsupport p ⊆ K0)
      (hq : MemLp q 2 μ ∧ tsupport q ⊆ K0) :
      MemLp (fun z ↦ p z - q z) 2 μ ∧ tsupport (fun z ↦ p z - q z) ⊆ K0 :=
    ⟨hp.1.sub hq.1, (tsupport_sub p q).trans (union_subset hp.2 hq.2)⟩
  have hcurl_prop (j k : ι) : MemLp (curlTerm j k) 2 μ ∧ tsupport (curlTerm j k) ⊆ K0 :=
    hsub_diff
      (hmul_K0 (hge_prop k).1 (cont_dbar (hχC_sm.of_le (by simp)) _) fun _ hz ↦ (hdχ_zero j hz).1)
      (hmul_K0 (hge_prop j).1 (cont_dbar (hχC_sm.of_le (by simp)) _) fun _ hz ↦ (hdχ_zero k hz).1)
  have hdivTerm_prop : MemLp divTerm 2 μ ∧ tsupport divTerm ⊆ K0 :=
    hsub_diff (hmul_K0 hθe_prop.1 hχC_sm.continuous fun _ ↦ hχC_zero)
      (hsub_sum fun j ↦
        hmul_K0 (hge_prop j).1 (cont_wderiv (hχC_sm.of_le (by simp)) _)
          fun _ hz ↦ (hdχ_zero j hz).2)
  have hrawDiv_prop : MemLp rawDiv 2 μ ∧ tsupport rawDiv ⊆ K0 :=
    hsub_diff hdivTerm_prop (hsub_sum fun j ↦ by
      simpa only [show (fun z ↦ (dφe j * χC) z * ge j z) = fun z ↦ dφe j z * h j z by
        ext; dsimp [h]; ring] using
        hmul_K0 (hge_prop j).1 ((hdφe_cont j).mul hχC_sm.continuous)
          fun _ hz ↦ by simp [hχC_zero hz])
  have hhm_sm (m : ℕ) (j : ι) : ContDiff ℝ ∞ (mollR μ hr_pos m (h j)) :=
    contDiff_mollR hr_pos (hh_loc j) m
  have hhm_ts (m : ℕ) (j : ι) : tsupport (mollR μ hr_pos m (h j)) ⊆ K1 :=
    tsupport_mollR_subset hr_pos (hh_prop j).2 m
  have hlim_adj := tendsto_adj_mollR_l2 hr_pos hK0_cpt hφe_sm hh_prop hdivTerm_prop hrawDiv_prop
    fun m z ↦ by
      rw [adj_mollR_cutoff_eq hr_pos hφe_sm hge_loc hθe_loc hge_div hχ_sm Subset.rfl hh_loc m z,
        show divTerm z = rawDiv z + ∑ j : ι, dφe j z * h j z by simp [rawDiv]]
      simp only [h, rawDiv, divTerm, χC, dφe, mul_sub, sum_sub_distrib]; ring
  have hexp_cont : Continuous (fun z ↦ Real.exp (-φe z)) :=
    Real.continuous_exp.comp hφe_sm.continuous.neg
  have hapriori (m : ℕ) :
      ∑ j : ι, ∫ z, ‖mollR μ hr_pos m (h j) z‖ ^ 2 * (ce z * Real.exp (-φe z)) ∂μ ≤
        (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι,
            ∫ z, ‖mollR μ hr_pos m (curlTerm j k) z‖ ^ 2 * Real.exp (-φe z) ∂μ +
          ∫ z, ‖weightedDelBarAdjOne φe (fun j ↦ mollR μ hr_pos m (h j)) z‖ ^ 2 *
              Real.exp (-φe z) ∂μ := by
    have hm_ineq := hormander_apriori_l2_one (μ := μ) hΩ hφ hc hlevi
      (fun j ↦ (hhm_sm m j).of_le (by simp))
      (fun j ↦ HasCompactSupport.of_support_subset_isCompact hK1_cpt
        ((subset_tsupport _).trans (hhm_ts m j)))
      (fun j ↦ (hhm_ts m j).trans hK1_sub)
    have hLHS_eq :
        ∑ j : ι, ∫ z, ‖mollR μ hr_pos m (h j) z‖ ^ 2 * (ce z * Real.exp (-φe z)) ∂μ =
          ∫ z, c z * (∑ j : ι, ‖mollR μ hr_pos m (h j) z‖ ^ 2) * Real.exp (-φ z) ∂μ := by
      have hterm_int (j : ι) :
          Integrable (fun z ↦ ‖mollR μ hr_pos m (h j) z‖ ^ 2 * (ce z * Real.exp (-φe z))) μ :=
        (((hhm_sm m j).continuous.norm.pow 2).mul
          (hce_cont.mul hexp_cont)).integrable_of_hasCompactSupport
          (.of_support_subset_isCompact hK1_cpt fun _ hz ↦ by_contra fun hz0 ↦
            hz (by simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hz0 (hhm_ts m j hm)]))
      rw [← integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      by_cases hz : z ∈ K1
      · rw [hce_eq_K1 hz, (hφe_eq_K1 hz).self_of_nhds, mul_sum, sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · have h0 (j : ι) : mollR μ hr_pos m (h j) z = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hhm_ts m j hm)
        simp [h0]
    have hRHS1_eq (j k : ι) :
        ∫ z, ‖conjWirtingerDeriv (mollR μ hr_pos m (h k)) z (Pi.single j 1) -
            conjWirtingerDeriv (mollR μ hr_pos m (h j)) z (Pi.single k 1)‖ ^ 2 *
            Real.exp (-φ z) ∂μ =
          ∫ z, ‖mollR μ hr_pos m (curlTerm j k) z‖ ^ 2 * Real.exp (-φe z) ∂μ :=
      integral_congr_ae (.of_forall fun z ↦ by
        dsimp only
        have hcurl_eq : conjWirtingerDeriv (mollR μ hr_pos m (h k)) z (Pi.single j 1) -
            conjWirtingerDeriv (mollR μ hr_pos m (h j)) z (Pi.single k 1) =
            mollR μ hr_pos m (curlTerm j k) z :=
          dbar_mollR_cutoff_sub_eq hr_pos hge_loc hge_closed hχC_sm hχC_supp hh_loc m j k z
        rw [hcurl_eq]
        by_cases hz : z ∈ K1
        · rw [(hφe_eq_K1 hz).self_of_nhds]
        · have h0 : mollR μ hr_pos m (curlTerm j k) z = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦
              hz (tsupport_mollR_subset hr_pos (hcurl_prop j k).2 m hm)
          simp [h0])
    have hRHS2_eq :
        ∫ z, ‖weightedDelBarAdjOne φ (fun j ↦ mollR μ hr_pos m (h j)) z‖ ^ 2 *
            Real.exp (-φ z) ∂μ =
          ∫ z, ‖weightedDelBarAdjOne φe (fun j ↦ mollR μ hr_pos m (h j)) z‖ ^ 2 *
            Real.exp (-φe z) ∂μ :=
      integral_congr_ae (.of_forall fun z ↦ by
        dsimp only
        by_cases hz : z ∈ K1
        · have hadj : weightedDelBarAdjOne φ (fun j ↦ mollR μ hr_pos m (h j)) z =
              weightedDelBarAdjOne φe (fun j ↦ mollR μ hr_pos m (h j)) z := by
            simp only [weightedDelBarAdjOne_def, twistedWirtingerDeriv_def]
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hevC : (fun y ↦ (φe y : ℂ)) =ᶠ[𝓝 z] (fun y ↦ (φ y : ℂ)) :=
              (hφe_eq_K1 hz).mono fun y hy ↦ by simp [hy]
            rw [hevC.wirtingerDeriv_eq]
          rw [hadj, (hφe_eq_K1 hz).self_of_nhds]
        · have h0 (ψφ : (ι → ℂ) → ℝ) :
              weightedDelBarAdjOne ψφ (fun j ↦ mollR μ hr_pos m (h j)) z = 0 := by
            rw [weightedDelBarAdjOne_def, neg_eq_zero]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hev := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hhm_ts m j hm)
            rw [twistedWirtingerDeriv_def, hev.wirtingerDeriv_eq, hev.self_of_nhds,
              wirtingerDeriv_apply]; simp
          simp [h0 φ, h0 φe])
    rw [hLHS_eq, ← hRHS2_eq]
    simpa only [hRHS1_eq] using hm_ineq
  have hineq_lim := le_of_tendsto_of_tendsto
    (tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_integral_norm_sq_mul_mollR hr_pos (hce_cont.mul hexp_cont)
        (fun z ↦ mul_nonneg (hce_nn z) (Real.exp_nonneg _)) hK0_cpt (hh_prop j).1 (hh_prop j).2)
    (((tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_finsetSum Finset.univ fun k _ ↦
      tendsto_integral_norm_sq_mul_mollR hr_pos hexp_cont (fun _ ↦ Real.exp_nonneg _)
        hK0_cpt (hcurl_prop j k).1 (hcurl_prop j k).2).const_mul (2 : ℝ)⁻¹).add hlim_adj)
    (.of_forall hapriori)
  obtain ⟨Mc, hMc⟩ := hK0_cpt.exists_bound_of_continuousOn (hce_cont.mul hexp_cont).continuousOn
  have hint_j (j : ι) :
      Integrable (fun z ↦ ‖h j z‖ ^ 2 * (ce z * Real.exp (-φe z))) μ :=
    (((hh_prop j).1.integrable_norm_pow two_ne_zero).const_mul Mc).mono'
      (((hh_prop j).1.aestronglyMeasurable.norm.pow 2).mul
        (hce_cont.mul hexp_cont).aestronglyMeasurable) (.of_forall fun z ↦ by
        by_cases hz : z ∈ K0
        · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
            (mul_nonneg (hce_nn z) (Real.exp_nonneg _))), mul_comm]
          have hb := hMc z hz
          rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (hce_nn z) (Real.exp_nonneg _))] at hb
          exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
        · simp [h, hχC_zero hz])
  have hsum_eq_lhs :
      (fun z ↦ ∑ j : ι, ‖h j z‖ ^ 2 * (ce z * Real.exp (-φe z))) =
        Ω.indicator (fun z ↦ c z * (∑ j : ι, ‖χ z • g j z‖ ^ 2) * Real.exp (-φ z)) := by
    ext z; by_cases hz : z ∈ K0
    · rw [indicator_of_mem (hχ_supp hz), hce_eq_K1 (hK0_K1 hz),
        (hφe_eq_K1 (hK0_K1 hz)).self_of_nhds, mul_sum, sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hheq : h j z = χ z • g j z := by simp [h, χC, hge_eq_K1 j (hK0_K1 hz), real_smul]
      rw [hheq]; ring
    · have h0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
      have hh0 (j : ι) : h j z = 0 := by simp [h, hχC_zero hz]
      by_cases hzΩ : z ∈ Ω
      · simp [indicator_of_mem hzΩ, h0, hh0]
      · simp [indicator_of_notMem hzΩ, hh0]
  have hint_lhs : IntegrableOn (fun z ↦ c z * (∑ j : ι, ‖χ z • g j z‖ ^ 2) * Real.exp (-φ z))
      Ω μ := by
    rw [← integrable_indicator_iff hΩ.measurableSet, ← hsum_eq_lhs]
    exact integrable_finsetSum Finset.univ fun j _ ↦ hint_j j
  have hlhs_int :
      ∑ j : ι, ∫ z, ‖h j z‖ ^ 2 * (ce z * Real.exp (-φe z)) ∂μ =
        ∫ z in Ω, c z * (∑ j : ι, ‖χ z • g j z‖ ^ 2) * Real.exp (-φ z) ∂μ := by
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_j j, hsum_eq_lhs,
      integral_indicator hΩ.measurableSet]
  have hcurl_int (j k : ι) :
      ∫ z, ‖curlTerm j k z‖ ^ 2 * Real.exp (-φe z) ∂μ =
        ∫ z in Ω, ‖conjWirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1) * g k z -
            conjWirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single k 1) * g j z‖ ^ 2 *
          Real.exp (-φ z) ∂μ := by
    rw [← integral_indicator hΩ.measurableSet]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ K0
    · rw [indicator_of_mem (hχ_supp hz), (hφe_eq_K1 (hK0_K1 hz)).self_of_nhds]
      simp [curlTerm, dbarC, χC, hge_eq_K1 j (hK0_K1 hz), hge_eq_K1 k (hK0_K1 hz)]
    · have hd0 := (hdχ_zero j hz).1
      have hd1 := (hdχ_zero k hz).1
      by_cases hzΩ : z ∈ Ω
      · simp [indicator_of_mem hzΩ, curlTerm, dbarC, χC] at hd0 hd1 ⊢
        simp [hd0, hd1]
      · simp [indicator_of_notMem hzΩ, curlTerm, hd0, hd1]
  have hdiv_int :
      ∫ z, ‖divTerm z‖ ^ 2 * Real.exp (-φe z) ∂μ =
        ∫ z in Ω, ‖(χ z : ℂ) * θ z -
            ∑ j : ι, wirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1) * g j z‖ ^ 2 *
          Real.exp (-φ z) ∂μ := by
    rw [← integral_indicator hΩ.measurableSet]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ K0
    · rw [indicator_of_mem (hχ_supp hz), (hφe_eq_K1 (hK0_K1 hz)).self_of_nhds]
      simp only [divTerm, χC, wderivC, hθe_eq_K1 (hK0_K1 hz)]
      have hsum : ∑ j : ι, wirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1) * ge j z =
          ∑ j : ι, wirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1) * g j z :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hge_eq_K1 j (hK0_K1 hz)]
      rw [hsum]
    · have h0 : χC z = 0 := hχC_zero hz
      have hdw (j : ι) : wderivC χC j z = 0 := (hdχ_zero j hz).2
      by_cases hzΩ : z ∈ Ω
      · simp only [indicator_of_mem hzΩ, divTerm, wderivC, χC] at h0 hdw ⊢
        simp [h0, hdw]
      · simp [indicator_of_notMem hzΩ, divTerm, h0, hdw]
  refine ⟨hint_lhs, ?_⟩
  rw [← hlhs_int]
  simpa only [Pi.mul_apply, hcurl_int, hdiv_int] using hineq_lim

end LocalizedFriedrichs

end Complex
