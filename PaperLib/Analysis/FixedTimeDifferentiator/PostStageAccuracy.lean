/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FixedTimeDifferentiator.SlidingModeExistence
import PaperLib.Analysis.FixedTimeDifferentiator.LevantDifferentiator

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Post-Stage Finite-Time Settling and Optimal Noisy Accuracy

Uniform finite-time settling and optimal $\eta^{(m - i)/m}$ derivative-estimation accuracy on
`[Tu, ∞)` for the negative-degree homogeneous Levant sliding-mode post-stage in `ODE`:

1. **Post-stage Lyapunov differential inclusion comparison**:
   along any post-stage Filippov solution on `[Tu, T]`, the differentiation error
   `e(t) = z(t) - signalJet m y t` is Lipschitz, `t ↦ V(e(t))` is absolutely continuous for the
   degree-`4 m` $C^1$ homogeneous Lyapunov function `V` from `ODE.exists_levantLyapunov`, and
   `e'(s) ∈ ODE.levantErrorField m L κ (n s) (e s)` holds almost everywhere.
2. **Uniform finite-time settling and $\eta^{(m - i)/m}$ accuracy**
   (`ODE.exists_postStageSolFrom_and_accuracy`, `ODE.exists_postStageSolFrom_noiseless_witness`):
   integrating the fractional power `(V(e(s))) ^ (1 / (4 m))` outside the optimal noise sublevel
   proves that every trajectory entering an initial-state-independent box `|e(Tu)_i| ≤ rSwitch η i`
   at `t = Tu` satisfies `|z t i - y^(i)(t)| ≤ c i * η ^ ((m - i) / m)` for all `t ≥ tConv η > Tu`.

## Main declarations

- `ODE.exists_postStageSolFrom_and_accuracy`,
  `ODE.exists_postStageSolFrom_noiseless_witness`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology

namespace ODE

open PaperLib.ODE

/-! ## 1. Post-Stage Error Regularity and Absolutely Continuous Lyapunov Calculus -/

section PostStageHelpers

private lemma ae_ne_point (c a b : ℝ) : ∀ᵐ t ∂(volume.restrict (Icc a b)), t ≠ c :=
  (ae_restrict_iff' measurableSet_Icc).mpr <|
    (show ∀ᵐ t : ℝ, t ≠ c by simp [ae_iff, measure_singleton]).mono fun _ h _ ↦ h

private lemma abs_deriv_le_of_lipschitzWith_real {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : LipschitzWith L.toNNReal g) (t : ℝ) : |deriv g t| ≤ L := by
  by_cases hd : DifferentiableAt ℝ g t
  · have hlim0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝 t) := by
      simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := t)).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0))
    have h0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝[≠] t) := tendsto_nhdsWithin_iff.mpr
      ⟨hlim0, eventually_of_mem self_mem_nhdsWithin fun _ hh ↦ by simpa using hh⟩
    have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (t + h) - g t)) (𝓝[≠] 0) (𝓝 (deriv g t)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).comp h0).congr fun _ ↦ by
        simp [slope, add_sub_cancel_left]
    refine le_of_tendsto hslope.abs (Eventually.mono self_mem_nhdsWithin fun h (hh : h ≠ 0) ↦ ?_)
    have hdist : |g (t + h) - g t| ≤ L * |h| := by
      have hl := hg.dist_le_mul (t + h) t
      rwa [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, Real.coe_toNNReal L hL] at hl
    rw [abs_mul, abs_inv]
    exact (mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr (abs_nonneg h))).trans_eq
      (by field_simp [abs_ne_zero.mpr hh])
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact hL

private lemma signalJet_integral_on {m : ℕ} (hm : 1 ≤ m) {L a b : ℝ}
    (hab : a ≤ b) {y : ℝ → ℝ}
    (hy_cd : ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) y)
    (hy_lip : LipschitzWith L.toNNReal (iteratedDeriv (m - 1) y)) :
    let vJet : ℝ → Fin m → ℝ := fun s i ↦
      if h : i.val + 1 < m then signalJet m y s ⟨i.val + 1, h⟩
      else deriv (iteratedDeriv (m - 1) y) s
    IntervalIntegrable vJet volume a b ∧
      ∀ t ∈ Icc a b, signalJet m y t = signalJet m y a + ∫ s in a..t, vJet s := by
  intro vJet
  have hlast_ac : AbsolutelyContinuousOnInterval (iteratedDeriv (m - 1) y) a b :=
    (hy_lip.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  have hv_coord_int : ∀ i : Fin m, IntegrableOn (fun s ↦ vJet s i) (Icc a b) := fun i ↦ by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    by_cases h : i.val + 1 < m
    · simp only [vJet, dite_eq_left h]
      exact ((continuous_apply (⟨i.val + 1, h⟩ : Fin m)).comp
        (continuous_signalJet hm hy_cd)).intervalIntegrable a b
    · simp only [vJet, dite_eq_right h]; exact hlast_ac.intervalIntegrable_deriv
  have hv_i : IntervalIntegrable vJet volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (integrable_pi_iff.mpr hv_coord_int)
  refine ⟨hv_i, fun t ht ↦ ?_⟩
  ext i
  have hv_sub : IntervalIntegrable vJet volume a t := hv_i.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
  have hint_eval : (∫ s in a..t, vJet s) i = ∫ s in a..t, vJet s i :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).intervalIntegral_comp_comm
      hv_sub).symm
  rw [Pi.add_apply, hint_eval]
  change signalJet m y t i = signalJet m y a i + ∫ s in a..t, vJet s i
  by_cases h : i.val + 1 < m
  · simp only [vJet, dite_eq_left h, signalJet_apply]
    have hdiff : ∀ s ∈ uIcc a t, HasDerivAt (iteratedDeriv i.val y)
        (iteratedDeriv (i.val + 1) y s) s := fun s _ ↦ by
      rw [iteratedDeriv_succ]
      exact ((hy_cd.differentiable_iteratedDeriv i.val
        (by exact_mod_cast (by omega : i.val < m - 1))) s).hasDerivAt
    have hcont_i := hy_cd.continuous_iteratedDeriv (i.val + 1)
      (by exact_mod_cast (by omega : i.val + 1 ≤ m - 1))
    linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff
      (hcont_i.intervalIntegrable a t)]
  · simp only [vJet, dite_eq_right h, signalJet_apply]
    rw [show i.val = m - 1 by have hi_lt := i.isLt; omega]
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
    linarith [(hlast_ac.mono hsub).integral_deriv_eq_sub]

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a : α ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isAbsolutelyContinuousOn_c1_comp {m : ℕ}
    {V : (Fin m → ℝ) → ℝ} {gradV : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ}
    (hV_fderiv : ∀ x : Fin m → ℝ, HasFDerivAt V (gradV x) x)
    (hgradV_cont : Continuous (fun r : (Fin m → ℝ) × (Fin m → ℝ) ↦ gradV r.1 r.2))
    {a b : ℝ} (hab : a ≤ b) {Ke : ℝ≥0} {e : ℝ → Fin m → ℝ}
    (he_lip : LipschitzOnWith Ke e (Icc a b)) :
    IsAbsolutelyContinuousOn (fun t ↦ V (e t)) a b := by
  classical
  obtain ⟨Re, hRe⟩ := isCompact_Icc.exists_bound_of_continuousOn he_lip.continuousOn
  set R : ℝ := max 0 Re
  have he_ball : ∀ t ∈ Icc a b, e t ∈ closedBall (0 : Fin m → ℝ) R := fun t ht ↦
    mem_closedBall_zero_iff.mpr ((hRe t ht).trans (le_max_right 0 Re))
  let normBound : (Fin m → ℝ) → ℝ := fun z ↦
    ∑ i : Fin m, |gradV z (Pi.single i (1 : ℝ))|
  have hnb_cont : Continuous normBound :=
    continuous_sum_finset Finset.univ fun i _ ↦
      (hgradV_cont.comp (continuous_id.prodMk continuous_const)).abs
  obtain ⟨Mg_raw, hMg_raw⟩ :=
    (isCompact_closedBall (0 : Fin m → ℝ) R).exists_bound_of_continuousOn hnb_cont.continuousOn
  set Mg : ℝ := max 0 Mg_raw
  have hMg_nn : 0 ≤ Mg := le_max_left 0 Mg_raw
  have hgrad_le : ∀ z ∈ closedBall (0 : Fin m → ℝ) R, ‖gradV z‖ ≤ Mg := fun z hz ↦ by
    refine ContinuousLinearMap.opNorm_le_bound (gradV z) hMg_nn fun dx ↦ ?_
    have hdx_eq : dx = ∑ i : Fin m, (dx i) • (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
      ext j; simp [Pi.single_apply]
    have hval : gradV z dx = ∑ i : Fin m, dx i * gradV z (Pi.single i (1 : ℝ)) := by
      conv_lhs => rw [hdx_eq]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [Real.norm_eq_abs, hval]
    calc |∑ i : Fin m, dx i * gradV z (Pi.single i (1 : ℝ))|
        ≤ ∑ i : Fin m, |dx i * gradV z (Pi.single i (1 : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, ‖dx‖ * |gradV z (Pi.single i (1 : ℝ))| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            (Real.norm_eq_abs _ ▸ norm_le_pi_norm dx i) (abs_nonneg _)
      _ = ‖dx‖ * normBound z := (Finset.mul_sum _ _ _).symm
      _ ≤ Mg * ‖dx‖ := by
          rw [mul_comm]
          have hnb_le : normBound z ≤ Mg :=
            (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMg_raw z hz).trans (le_max_right 0 _))
          exact mul_le_mul_of_nonneg_right hnb_le (norm_nonneg dx)
  have hV_lip : ∀ x ∈ closedBall (0 : Fin m → ℝ) R,
      ∀ y ∈ closedBall (0 : Fin m → ℝ) R, ‖V x - V y‖ ≤ Mg * ‖x - y‖ :=
    fun x hx y hy ↦ Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hV_fderiv z).hasFDerivWithinAt) hgrad_le (convex_closedBall 0 R) hy hx
  have hcomp_lip : LipschitzOnWith (Mg.toNNReal * Ke) (fun t ↦ V (e t)) (Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    rw [NNReal.coe_mul, Real.coe_toNNReal Mg hMg_nn, dist_eq_norm]
    calc ‖V (e s) - V (e t)‖
        ≤ Mg * ‖e s - e t‖ := hV_lip (e s) (he_ball s hs) (e t) (he_ball t ht)
      _ = Mg * dist (e s) (e t) := by rw [dist_eq_norm]
      _ ≤ Mg * ((Ke : ℝ) * dist s t) :=
          mul_le_mul_of_nonneg_left ((lipschitzOnWith_iff_dist_le_mul.mp he_lip) s hs t ht) hMg_nn
      _ = (Mg * (Ke : ℝ)) * dist s t := by ring
  exact isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hab
    ((uIcc_of_le hab).symm ▸ hcomp_lip).absolutelyContinuousOnInterval

private lemma poststage_error_ac_and_deriv {m : ℕ} (hm : 1 ≤ m) {L Tu T α η : ℝ}
    {κ k : Fin m → ℝ} {V : (Fin m → ℝ) → ℝ} {gradV : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ}
    (hL : 0 ≤ L) (hTu : 0 < Tu) (hTuT : Tu < T)
    (hV_fderiv : ∀ x : Fin m → ℝ, HasFDerivAt V (gradV x) x)
    (hgradV_cont : Continuous (fun r : (Fin m → ℝ) × (Fin m → ℝ) ↦ gradV r.1 r.2))
    {y n : ℝ → ℝ}
    (hy_cd : ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) y)
    (hy_lip : LipschitzWith L.toNNReal (iteratedDeriv (m - 1) y))
    (hη : 0 ≤ η) (hn_bdd : ∀ t ≥ 0, |n t| ≤ η)
    {z : ℝ → Fin m → ℝ}
    (hz : IsNonautDiffInclusionSolOn
      (uniformDifferentiatorField m Tu α κ k (fun t ↦ y t + n t)) Tu T z) :
    let e : ℝ → Fin m → ℝ := fun t ↦ z t - signalJet m y t
    ContinuousOn e (Icc Tu T) ∧
      IsAbsolutelyContinuousOn (fun t ↦ V (e t)) Tu T ∧
      ∀ᵐ s ∂volume.restrict (Icc Tu T),
        ∃ ve ∈ levantErrorField m L κ (n s) (e s),
          HasDerivAt (fun r ↦ V (e r)) (gradV (e s) ve) s := by
  intro e
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨vz, hvz_int, hz_rep, hae_vz⟩ := isNonautDiffInclusionSolOn_iff.mp hz
  obtain ⟨hvJet_int, hJet_rep⟩ := signalJet_integral_on hm hTuT.le hy_cd hy_lip
  have he_cont : ContinuousOn e (Icc Tu T) :=
    (hz.isAbsolutelyContinuousOn.continuousOn hTuT.le).sub
      (continuous_signalJet hm hy_cd).continuousOn
  obtain ⟨Me, hMe⟩ := isCompact_Icc.exists_bound_of_continuousOn he_cont
  set Re : ℝ := max 0 Me
  have hRe_nn : 0 ≤ Re := le_max_left 0 Me
  have he_norm_le : ∀ s ∈ Icc Tu T, ‖e s‖ ≤ Re := fun s hs ↦ (hMe s hs).trans (le_max_right 0 Me)
  let ve : ℝ → Fin m → ℝ := fun s ↦ vz s -
    (fun i ↦ if h : i.val + 1 < m then signalJet m y s ⟨i.val + 1, h⟩
      else deriv (iteratedDeriv (m - 1) y) s)
  have hve_int : IntervalIntegrable ve volume Tu T := hvz_int.sub hvJet_int
  have he_rep : ∀ t ∈ Icc Tu T, e t = e Tu + ∫ s in Tu..t, ve s := fun t ht ↦ by
    have hsub : uIcc Tu t ⊆ uIcc Tu T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hTuT.le]; exact Icc_subset_Icc_right ht.2
    simp only [e, ve]
    rw [hz_rep t ht, hJet_rep t ht,
      intervalIntegral.integral_sub (hvz_int.mono_set hsub) (hvJet_int.mono_set hsub)]
    abel
  have hae_mem : ∀ᵐ s ∂volume.restrict (Icc Tu T), ve s ∈ levantErrorField m L κ (n s) (e s) := by
    filter_upwards [hae_vz, ae_restrict_mem measurableSet_Icc, ae_ne_point Tu Tu T]
      with s hs_mem hs hne
    rw [mem_uniformDifferentiatorField_iff] at hs_mem
    have hθ : differentiatorSwitch Tu s = 1 := differentiatorSwitch_of_gt (hs.1.lt_of_ne' hne)
    rw [mem_levantErrorField_iff]
    intro i
    have hsi := hs_mem i
    have he1 : z s ⟨0, i.pos⟩ - (y s + n s) = e s ⟨0, i.pos⟩ - n s := by
      simp only [e, Pi.sub_apply, signalJet_apply, iteratedDeriv_zero]; ring
    dsimp only at hsi ⊢
    rw [he1, hθ] at hsi
    by_cases h : i.val + 1 < m
    · simp only [dite_eq_left h] at hsi ⊢
      simp only [ve, Pi.sub_apply, hsi, dite_eq_left h, e, signalJet_apply]
      ring
    · simp only [dite_eq_right h] at hsi ⊢
      obtain ⟨s_sgn, hs_sgn, hvi⟩ := hsi
      refine ⟨s_sgn, hs_sgn, deriv (iteratedDeriv (m - 1) y) s,
        abs_deriv_le_of_lipschitzWith_real hL hy_lip s, ?_⟩
      simp only [ve, Pi.sub_apply, hvi, dite_eq_right h]
      ring
  obtain ⟨Ke, hKe_def⟩ :
      ∃ x : ℝ, x = L + Re + ∑ i : Fin m, |κ i| * (Re + η + 1) := ⟨_, rfl⟩
  have hKe_nn : 0 ≤ Ke := by
    rw [hKe_def]
    exact add_nonneg (add_nonneg hL hRe_nn)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (by positivity))
  have hae_ve_norm : ∀ᵐ s ∂volume.restrict (Icc Tu T), ‖ve s‖ ≤ Ke := by
    filter_upwards [hae_mem, ae_restrict_mem measurableSet_Icc] with s hmem hs
    refine (pi_norm_le_iff_of_nonneg hKe_nn).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    have hvi := (mem_levantErrorField_iff.mp hmem) i
    dsimp only at hvi
    have hsum_i : |κ i| * (Re + η + 1) ≤ ∑ l : Fin m, |κ l| * (Re + η + 1) :=
      Finset.single_le_sum (f := fun l : Fin m ↦ |κ l| * (Re + η + 1))
        (fun l _ ↦ mul_nonneg (abs_nonneg _) (by positivity)) (Finset.mem_univ i)
    by_cases h : i.val + 1 < m
    · simp only [dite_eq_left h] at hvi
      rw [hvi]
      set qi : ℝ := ((m - (i.val + 1) : ℕ) : ℝ) / (m : ℝ)
      have hqi_pos : 0 < qi := div_pos (Nat.cast_pos.mpr (by omega)) hm_pos
      have hqi_le1 : qi ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr (by omega))
      have harg : |e s ⟨0, i.pos⟩ - n s| ≤ Re + η + 1 := by
        have h1 := abs_add_le (e s ⟨0, i.pos⟩) (-n s)
        rw [← sub_eq_add_neg, abs_neg] at h1
        have he0 : |e s ⟨0, i.pos⟩| ≤ Re :=
          (Real.norm_eq_abs _ ▸ norm_le_pi_norm (e s) ⟨0, i.pos⟩).trans (he_norm_le s hs)
        linarith [hn_bdd s (hTu.le.trans hs.1)]
      have hpow_le : |e s ⟨0, i.pos⟩ - n s| ^ qi ≤ Re + η + 1 := by
        rcases le_or_gt |e s ⟨0, i.pos⟩ - n s| 1 with hle1 | hgt1
        · exact (Real.rpow_le_one (abs_nonneg _) hle1 hqi_pos.le).trans (by linarith)
        · exact (Real.rpow_le_rpow_of_exponent_le hgt1.le hqi_le1).trans
            (by rw [Real.rpow_one]; exact harg)
      have htri := abs_add_le (-κ i * signedRpow qi (e s ⟨0, i.pos⟩ - n s)) (e s ⟨i.val + 1, h⟩)
      rw [abs_mul, abs_neg, abs_signedRpow hqi_pos] at htri
      have hsucc : |e s ⟨i.val + 1, h⟩| ≤ Re :=
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm (e s) ⟨i.val + 1, h⟩).trans (he_norm_le s hs)
      have hk_le := mul_le_mul_of_nonneg_left hpow_le (abs_nonneg (κ i))
      rw [hKe_def]; linarith
    · simp only [dite_eq_right h] at hvi
      obtain ⟨s_sgn, hs_sgn, d_y, hdy, hvi_eq⟩ := hvi
      rw [hvi_eq]
      have htri := abs_add_le (-κ i * s_sgn) (-d_y)
      rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_neg] at htri
      have hs1 : |s_sgn| ≤ 1 := (mem_setValuedSgn_iff.mp hs_sgn).1
      have hk_le : |κ i| * |s_sgn| ≤ |κ i| * (Re + η + 1) :=
        mul_le_mul_of_nonneg_left (hs1.trans (by linarith)) (abs_nonneg _)
      rw [hKe_def]; linarith
  have he_lip : LipschitzOnWith Ke.toNNReal e (Icc Tu T) :=
    IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hve_int he_rep
      (hae_ve_norm.mono fun s hs ↦ by rwa [Real.coe_toNNReal Ke hKe_nn])
  have hv_ac : IsAbsolutelyContinuousOn (fun t ↦ V (e t)) Tu T :=
    isAbsolutelyContinuousOn_c1_comp hV_fderiv hgradV_cont hTuT.le he_lip
  have hae_e_deriv : ∀ᵐ s ∂volume.restrict (Icc Tu T), HasDerivAt e (ve s) s :=
    ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hTuT.le ((intervalIntegrable_iff_integrableOn_Icc_of_le hTuT.le).mp hve_int)).mpr he_rep).2
  refine ⟨he_cont, hv_ac, ?_⟩
  filter_upwards [hae_mem, hae_e_deriv] with s hmem hde
  exact ⟨ve s, hmem, (hV_fderiv (e s)).comp_hasDerivAt s hde⟩

end PostStageHelpers

/-! ## 2. Finite-Time Lyapunov Settling and Optimal $\eta^{(m - i)/m}$ Accuracy -/

section PostStageAccuracy

private lemma poststage_lyapunov_bound_after_tConv {m : ℕ} (hm : 1 ≤ m)
    {L Tu α η MV c₀ δ_noise : ℝ} {κ k : Fin m → ℝ}
    {V : (Fin m → ℝ) → ℝ} {gradV : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ}
    (hL : 0 ≤ L) (hTu : 0 < Tu) (hc₀ : 0 < c₀) (hδ : 0 < δ_noise) (hMV : 0 ≤ MV)
    (hV_nn : ∀ x, 0 ≤ V x)
    (hV_fderiv : ∀ x : Fin m → ℝ, HasFDerivAt V (gradV x) x)
    (hgradV_cont : Continuous (fun r : (Fin m → ℝ) × (Fin m → ℝ) ↦ gradV r.1 r.2))
    (hdiss : ∀ {η n_t : ℝ} {x w : Fin m → ℝ},
      0 ≤ η → |n_t| ≤ η → w ∈ levantErrorField m L κ n_t x →
      δ_noise ^ (-((4 * m : ℕ) : ℝ) / (m : ℝ)) * η ^ (((4 * m : ℕ) : ℝ) / (m : ℝ)) < V x →
      gradV x w ≤ -c₀ * (V x) ^ (((4 * m - 1 : ℕ) : ℝ) / ((4 * m : ℕ) : ℝ)))
    {y n : ℝ → ℝ}
    (hy_cd : ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) y)
    (hy_lip : LipschitzWith L.toNNReal (iteratedDeriv (m - 1) y))
    (hη : 0 ≤ η) (hn_bdd : ∀ t ≥ 0, |n t| ≤ η)
    {z : ℝ → Fin m → ℝ}
    (hz : IsNonautDiffInclusionSolFrom
      (uniformDifferentiatorField m Tu α κ k (fun t ↦ y t + n t)) Tu z)
    (hV_init : V (z Tu - signalJet m y Tu) ≤ MV)
    {t : ℝ}
    (ht : Tu + (2 * ((4 * m : ℕ) : ℝ) / c₀) * ((MV + 1) ^ (1 / ((4 * m : ℕ) : ℝ))) + 1 ≤ t) :
    V (z t - signalJet m y t) ≤
      δ_noise ^ (-((4 * m : ℕ) : ℝ) / (m : ℝ)) * η ^ (((4 * m : ℕ) : ℝ) / (m : ℝ)) := by
  let p : ℕ := 4 * m
  have hp1 : 1 ≤ p := by dsimp only [p]; omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
  let e : ℝ → Fin m → ℝ := fun r ↦ z r - signalJet m y r
  obtain ⟨tConv, htConv_def⟩ :
      ∃ x : ℝ, x = Tu + (2 * (p : ℝ) / c₀) * ((MV + 1) ^ (1 / (p : ℝ))) + 1 := ⟨_, rfl⟩
  have htConv_gt : Tu < tConv := by
    rw [htConv_def]
    have hnn : 0 ≤ (2 * (p : ℝ) / c₀) * ((MV + 1) ^ (1 / (p : ℝ))) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
    linarith
  have ht_ge_conv : tConv ≤ t := by rwa [htConv_def]
  have hTu_lt_t : Tu < t := htConv_gt.trans_le ht_ge_conv
  let R_η : ℝ := δ_noise ^ (-(p : ℝ) / (m : ℝ)) * η ^ ((p : ℝ) / (m : ℝ))
  have hRη_nn : 0 ≤ R_η :=
    mul_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hη _)
  by_contra hgt_Rη; push Not at hgt_Rη
  change R_η < V (e t) at hgt_Rη
  have hv_t_pos : 0 < V (e t) := hRη_nn.trans_lt hgt_Rη
  obtain ⟨R_ε, hRε_def⟩ : ∃ x : ℝ, x = max (V (e t) / 2) R_η := ⟨_, rfl⟩
  have hRε_pos : 0 < R_ε := by
    rw [hRε_def]; exact lt_of_lt_of_le (half_pos hv_t_pos) (le_max_left _ _)
  have hRη_le_Rε : R_η ≤ R_ε := by rw [hRε_def]; exact le_max_right _ _
  have hRε_lt_Vt : R_ε < V (e t) := by
    rw [hRε_def]; exact max_lt (half_lt_self hv_t_pos) hgt_Rη
  have hz_on_t := (isNonautDiffInclusionSolFrom_iff.mp hz).2 t hTu_lt_t
  obtain ⟨he_cont_t, hv_ac_t, hae_V_t⟩ :=
    poststage_error_ac_and_deriv hm hL hTu hTu_lt_t hV_fderiv hgradV_cont hy_cd hy_lip hη
      hn_bdd hz_on_t
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun x ↦ (hV_fderiv x).continuousAt
  by_cases hex_sub : ∃ s ∈ Icc Tu tConv, V (e s) ≤ R_ε
  · obtain ⟨t₀, ht₀_mem, ht₀_le⟩ := hex_sub
    have ht₀_in_t : t₀ ∈ Icc Tu t := ⟨ht₀_mem.1, ht₀_mem.2.trans ht_ge_conv⟩
    let S : Set ℝ := Icc Tu t ∩ {s | V (e s) ≤ R_ε}
    have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
    have hVe_cont : ContinuousOn (fun s ↦ V (e s)) (Icc Tu t) :=
      hV_cont.comp_continuousOn he_cont_t
    set t₁ : ℝ := sSup S
    have ht₁_mem : t₁ ∈ S :=
      (hVe_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
        ⟨t₀, ht₀_in_t, ht₀_le⟩ hS_bdd
    have ht₁_le : V (e t₁) ≤ R_ε := ht₁_mem.2
    have ht₁_lt : t₁ < t := lt_of_le_of_ne ht₁_mem.1.2 fun hEq ↦
      not_lt_of_ge ht₁_le (hEq ▸ hRε_lt_Vt)
    have hv_sub_d : ∀ᵐ s ∂volume.restrict (Icc t₁ t), deriv (fun r ↦ V (e r)) s ≤ 0 := by
      have hsub : Icc t₁ t ⊆ Icc Tu t := Icc_subset_Icc_left ht₁_mem.1.1
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae_V_t,
        ae_restrict_mem measurableSet_Icc, ae_ne_point t₁ t₁ t] with s ⟨ve, hmem, hdV⟩ hsmem hne
      have hs_gt : R_ε < V (e s) := by
        by_contra hle; push Not at hle
        exact not_le_of_gt (hsmem.1.lt_of_ne' hne)
          (le_csSup hS_bdd ⟨⟨ht₁_mem.1.1.trans hsmem.1, hsmem.2⟩, hle⟩)
      rw [hdV.deriv]
      have hd_le := hdiss hη (hn_bdd s (hTu.le.trans (hsub hsmem).1)) hmem
        (hRη_le_Rε.trans_lt hs_gt)
      exact hd_le.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (Real.rpow_nonneg (hV_nn _) _))
    have hv_le := antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht₁_lt.le
      (hv_ac_t.mono ht₁_mem.1.1 ht₁_lt.le le_rfl) hv_sub_d
    linarith
  · push Not at hex_sub
    have hz_on_conv := (isNonautDiffInclusionSolFrom_iff.mp hz).2 tConv htConv_gt
    obtain ⟨_, hv_ac_conv, hae_V_conv⟩ :=
      poststage_error_ac_and_deriv hm hL hTu htConv_gt hV_fderiv hgradV_cont hy_cd hy_lip hη
        hn_bdd hz_on_conv
    let ψ : ℝ → ℝ := fun w ↦ w ^ (1 / (p : ℝ))
    have hΦ_ac : AbsolutelyContinuousOnInterval (fun s ↦ ψ (V (e s))) Tu tConv :=
      (hv_ac_conv.absolutelyContinuousOnInterval htConv_gt.le).comp_of_contDiffAt (φ := ψ)
        fun w ⟨s, hs, hEq⟩ ↦ (Real.contDiffAt_rpow_const_of_ne (by
          rw [← hEq]; exact (hRε_pos.trans (hex_sub s (uIcc_of_le htConv_gt.le ▸ hs))).ne')).of_le
          le_top
    have hΦ_d : ∀ᵐ s ∂volume.restrict (Icc Tu tConv),
        deriv (fun r ↦ ψ (V (e r))) s ≤ -(c₀ / (p : ℝ)) := by
      filter_upwards [hae_V_conv, ae_restrict_mem measurableSet_Icc]
        with s ⟨ve, hmem, hdV⟩ hs
      have hv_s_gt : R_ε < V (e s) := hex_sub s hs
      have hv_s_pos : 0 < V (e s) := hRε_pos.trans hv_s_gt
      have hdV' : HasDerivAt (fun r ↦ V (e r)) (gradV (e s) ve) s := hdV
      have hd_comp : HasDerivAt (fun r ↦ ψ (V (e r)))
          ((1 / (p : ℝ)) * (V (e s)) ^ (1 / (p : ℝ) - 1) * gradV (e s) ve) s :=
        (HasDerivAt.comp (h₂ := ψ) (h := fun r ↦ V (e r)) s
          (Real.hasDerivAt_rpow_const (p := 1 / (p : ℝ)) (Or.inl hv_s_pos.ne')) hdV').congr_deriv
          (by ring)
      rw [hd_comp.deriv]
      have hd_le := hdiss hη (hn_bdd s (hTu.le.trans hs.1)) hmem (hRη_le_Rε.trans_lt hv_s_gt)
      have hcoeff_nn : 0 ≤ (1 / (p : ℝ)) * (V (e s)) ^ (1 / (p : ℝ) - 1) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hv_s_pos.le _)
      have hexp_zero : (1 / (p : ℝ) - 1) + ((p - 1 : ℕ) : ℝ) / (p : ℝ) = 0 := by
        rw [Nat.cast_sub hp1, Nat.cast_one]
        field_simp [hp_pos.ne']
        ring
      calc (1 / (p : ℝ)) * (V (e s)) ^ (1 / (p : ℝ) - 1) * gradV (e s) ve
          ≤ (1 / (p : ℝ)) * (V (e s)) ^ (1 / (p : ℝ) - 1) *
              (-c₀ * (V (e s)) ^ (((p - 1 : ℕ) : ℝ) / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hd_le hcoeff_nn
        _ = -(c₀ / (p : ℝ)) *
              ((V (e s)) ^ (1 / (p : ℝ) - 1) * (V (e s)) ^ (((p - 1 : ℕ) : ℝ) / (p : ℝ))) := by
            ring
        _ = -(c₀ / (p : ℝ)) := by
            rw [← Real.rpow_add hv_s_pos, hexp_zero, Real.rpow_zero, mul_one]
    have hint_le : ψ (V (e tConv)) - ψ (V (e Tu)) ≤ -(c₀ / (p : ℝ)) * (tConv - Tu) := by
      rw [← hΦ_ac.integral_deriv_eq_sub]
      refine (intervalIntegral.integral_mono_ae_restrict htConv_gt.le
        hΦ_ac.intervalIntegrable_deriv intervalIntegrable_const hΦ_d).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hψTu_le : ψ (V (e Tu)) ≤ (MV + 1) ^ (1 / (p : ℝ)) :=
      Real.rpow_le_rpow (hV_nn _) (hV_init.trans (by linarith)) (by positivity)
    have hψConv_nn : 0 ≤ ψ (V (e tConv)) := Real.rpow_nonneg (hV_nn _) _
    have hprod_gt : (MV + 1) ^ (1 / (p : ℝ)) < (c₀ / (p : ℝ)) * (tConv - Tu) := by
      have hdiff : tConv - Tu = (2 * (p : ℝ) / c₀) * ((MV + 1) ^ (1 / (p : ℝ))) + 1 := by
        rw [htConv_def]; ring
      rw [hdiff, mul_add]
      have h1 : (c₀ / (p : ℝ)) * ((2 * (p : ℝ) / c₀) * ((MV + 1) ^ (1 / (p : ℝ)))) =
          2 * (MV + 1) ^ (1 / (p : ℝ)) := by
        field_simp [hp_pos.ne', hc₀.ne']
      have h2 : 0 < (c₀ / (p : ℝ)) * 1 := by positivity
      have h3 : 0 ≤ (MV + 1) ^ (1 / (p : ℝ)) := Real.rpow_nonneg (by positivity) _
      linarith
    linarith

/-- **Post-Stage Higher-Order Sliding-Mode Existence and Finite-Time Accuracy Theorem**:
for every order `1 ≤ m` and top-derivative Lipschitz bound `0 ≤ L`, there exist positive
sliding-mode gains `κ : Fin m → ℝ` (`L < κ ⟨m - 1, _⟩`) and accuracy constants `c : Fin m → ℝ`
(`0 < c i`) such that for every `α : ℝ`, `0 < Tu`, and switching-radius map
`rSwitch : ℝ → Fin m → ℝ`, there exists `tConv : ℝ → ℝ` (`Tu < tConv η` for `0 ≤ η`) for which
every `C^{m-1}` signal `y` with `L`-Lipschitz `(m - 1)`-th derivative and measurable noise
`|n(t)| ≤ η` admit global post-stage Filippov solutions on `[Tu, ∞)` from every `zTu`, and every
post-stage solution entering `{z | ∀ i, |z Tu i - y^(i)(Tu)| ≤ rSwitch η i}` at `t = Tu` satisfies
`|z t i - y^(i)(t)| ≤ c i * η ^ ((m - i) / m)` for all `t ≥ tConv η`. -/
theorem exists_postStageSolFrom_and_accuracy (m : ℕ) (hm : 1 ≤ m) {L : ℝ} (hL : 0 ≤ L) :
    ∃ (κ c : Fin m → ℝ),
      (∀ i : Fin m, 0 < κ i) ∧ L < κ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ∧
      (∀ i : Fin m, 0 < c i) ∧
      ∀ (α : ℝ) {Tu : ℝ}, 0 < Tu → ∀ (rSwitch : ℝ → Fin m → ℝ),
        ∃ tConv : ℝ → ℝ,
          (∀ η : ℝ, 0 ≤ η → Tu < tConv η) ∧
          ∀ (k : Fin m → ℝ) {y n : ℝ → ℝ} {η : ℝ},
            ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) y →
            LipschitzWith L.toNNReal (iteratedDeriv (m - 1) y) →
            Measurable n → 0 ≤ η → (∀ t ≥ 0, |n t| ≤ η) →
            (∀ zTu : Fin m → ℝ, ∃ z : ℝ → Fin m → ℝ, z Tu = zTu ∧
              IsNonautDiffInclusionSolFrom
                (uniformDifferentiatorField m Tu α κ k (fun t ↦ y t + n t)) Tu z) ∧
            (∀ z : ℝ → Fin m → ℝ,
              IsNonautDiffInclusionSolFrom
                (uniformDifferentiatorField m Tu α κ k (fun t ↦ y t + n t)) Tu z →
              (∀ i : Fin m, |z Tu i - iteratedDeriv i.val y Tu| ≤ rSwitch η i) →
              ∀ t ≥ tConv η, ∀ i : Fin m,
                |z t i - iteratedDeriv i.val y t| ≤
                  c i * η ^ (((m - i.val : ℕ) : ℝ) / (m : ℝ))) := by
  classical
  obtain ⟨κ, V, gradV, c₀, Ccoord, δ_noise, hκ_pos, hκ_last, hc₀, hCcoord, hδ,
    _, hV_nn, _, _, hV_coord, hV_fderiv, hgradV_cont, hdiss⟩ :=
    exists_levantLyapunov m hm hL
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let p : ℕ := 4 * m
  have hp_pos : (0 : ℝ) < (p : ℝ) := by dsimp only [p]; positivity
  let c : Fin m → ℝ := fun i ↦
    Ccoord * δ_noise ^ (-(((m - i.val : ℕ) : ℝ) / (m : ℝ))) + 1
  have hc_pos : ∀ i : Fin m, 0 < c i := fun i ↦ by
    dsimp only [c]
    have hp1 : 0 < δ_noise ^ (-(((m - i.val : ℕ) : ℝ) / (m : ℝ))) :=
      Real.rpow_pos_of_pos hδ _
    positivity
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun x ↦ (hV_fderiv x).continuousAt
  refine ⟨κ, c, hκ_pos, hκ_last, hc_pos, fun α {Tu} hTu rSwitch ↦ ?_⟩
  let R_box : ℝ → ℝ := fun η ↦ ∑ i : Fin m, |rSwitch η i|
  have hMV_ex : ∀ η : ℝ, ∃ M_raw : ℝ, ∀ x ∈ closedBall (0 : Fin m → ℝ) (R_box η), ‖V x‖ ≤ M_raw :=
    fun η ↦ (isCompact_closedBall (0 : Fin m → ℝ) (R_box η)).exists_bound_of_continuousOn
      hV_cont.continuousOn
  let MV : ℝ → ℝ := fun η ↦ max 0 (hMV_ex η).choose
  have hMV_nn : ∀ η : ℝ, 0 ≤ MV η := fun η ↦ le_max_left 0 _
  let tConv : ℝ → ℝ := fun η ↦
    Tu + (2 * (p : ℝ) / c₀) * ((MV η + 1) ^ (1 / (p : ℝ))) + 1
  have htConv_gt : ∀ η : ℝ, 0 ≤ η → Tu < tConv η := fun η _ ↦ by
    dsimp only [tConv]
    have hnn : 0 ≤ (2 * (p : ℝ) / c₀) * ((MV η + 1) ^ (1 / (p : ℝ))) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [hMV_nn η]) _)
    linarith
  refine ⟨tConv, htConv_gt, fun k {y n η} hy_cd hy_lip hn_meas hη hn_bdd ↦
    ⟨fun zTu ↦ ?_, fun z hz hbox t ht i ↦ ?_⟩⟩
  · have hy_cont : Continuous y := by
      simpa only [Function.comp_def, signalJet_apply, iteratedDeriv_zero] using
        (continuous_apply (⟨0, hm⟩ : Fin m)).comp (continuous_signalJet hm hy_cd)
    have hyHat_bdd : ∀ T : ℝ, ∃ M : ℝ, ∀ t ∈ Icc Tu T, |y t + n t| ≤ M := fun T ↦ by
      obtain ⟨My_raw, hMy_raw⟩ :=
        isCompact_Icc.exists_bound_of_continuousOn (hy_cont.continuousOn (s := Icc Tu T))
      refine ⟨max 0 My_raw + η, fun t ht ↦ ?_⟩
      have ht0 : 0 ≤ t := hTu.le.trans ht.1
      have hyt : |y t| ≤ max 0 My_raw :=
        (Real.norm_eq_abs _ ▸ hMy_raw t ht).trans (le_max_right 0 _)
      exact (abs_add_le (y t) (n t)).trans (add_le_add hyt (hn_bdd t ht0))
    obtain ⟨z, hz_init, hz_sol⟩ := exists_levantDifferentiatorSolFrom hm Tu
      (fun i ↦ (hκ_pos i).le) (hy_cont.measurable.add hn_meas) hyHat_bdd zTu
    exact ⟨z, hz_init,
      isNonautDiffInclusionSolFrom_uniformDifferentiatorField_of_levant Tu α k hz_sol⟩
  have heTu_ball : z Tu - signalJet m y Tu ∈ closedBall (0 : Fin m → ℝ) (R_box η) := by
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs, Pi.sub_apply, signalJet_apply]
    have hj_le : |z Tu j - iteratedDeriv j.val y Tu| ≤ |rSwitch η j| :=
      (hbox j).trans (le_abs_self _)
    exact hj_le.trans
      (Finset.single_le_sum (fun l _ ↦ abs_nonneg (rSwitch η l)) (Finset.mem_univ j))
  have hV_init : V (z Tu - signalJet m y Tu) ≤ MV η :=
    (le_abs_self _).trans
      ((Real.norm_eq_abs _ ▸ (hMV_ex η).choose_spec _ heTu_ball).trans (le_max_right 0 _))
  have hV_t_le := poststage_lyapunov_bound_after_tConv hm hL hTu hc₀ hδ (hMV_nn η)
    hV_nn hV_fderiv hgradV_cont hdiss hy_cd hy_lip hη hn_bdd hz hV_init ht
  have hexp_pos : 0 < ((m - i.val : ℕ) : ℝ) / (p : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.isLt)) hp_pos
  have hexp_m_pos : 0 < ((m - i.val : ℕ) : ℝ) / (m : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.isLt)) hm_pos
  have hcoord := hV_coord (z t - signalJet m y t) i
  rw [Pi.sub_apply, signalJet_apply] at hcoord
  have hpow_le := Real.rpow_le_rpow (hV_nn _) hV_t_le hexp_pos.le
  rcases hη.eq_or_lt with rfl | hη_pos
  · have h0_pm : (0 : ℝ) ^ (((4 * m : ℕ) : ℝ) / (m : ℝ)) = 0 :=
      Real.zero_rpow (div_pos hp_pos hm_pos).ne'
    have h0_ip : (0 : ℝ) ^ (((m - i.val : ℕ) : ℝ) / ((4 * m : ℕ) : ℝ)) = 0 :=
      Real.zero_rpow hexp_pos.ne'
    have h0_im : (0 : ℝ) ^ (((m - i.val : ℕ) : ℝ) / (m : ℝ)) = 0 :=
      Real.zero_rpow hexp_m_pos.ne'
    have hV0_le : V (z t - signalJet m y t) ≤ 0 := by
      simpa only [h0_pm, mul_zero] using hV_t_le
    have hV0_eq : V (z t - signalJet m y t) = 0 := le_antisymm hV0_le (hV_nn _)
    rw [h0_im, mul_zero]
    exact hcoord.trans_eq (by rw [hV0_eq, h0_ip, mul_zero])
  · have hrhs_simp :
        (δ_noise ^ (-((4 * m : ℕ) : ℝ) / (m : ℝ)) * η ^ (((4 * m : ℕ) : ℝ) / (m : ℝ))) ^
          (((m - i.val : ℕ) : ℝ) / (p : ℝ)) =
        δ_noise ^ (-(((m - i.val : ℕ) : ℝ) / (m : ℝ))) *
          η ^ (((m - i.val : ℕ) : ℝ) / (m : ℝ)) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hη_pos.le _),
        ← Real.rpow_mul hδ.le, ← Real.rpow_mul hη_pos.le]
      have he1 : (-((4 * m : ℕ) : ℝ) / (m : ℝ)) * (((m - i.val : ℕ) : ℝ) / (p : ℝ)) =
          -(((m - i.val : ℕ) : ℝ) / (m : ℝ)) := by
        dsimp only [p]; field_simp [hm_pos.ne', hp_pos.ne']
      have he2 : ((((4 * m : ℕ) : ℝ) / (m : ℝ))) * (((m - i.val : ℕ) : ℝ) / (p : ℝ)) =
          ((m - i.val : ℕ) : ℝ) / (m : ℝ) := by
        dsimp only [p]; field_simp [hm_pos.ne', hp_pos.ne']
      rw [he1, he2]
    rw [hrhs_simp] at hpow_le
    calc |z t i - iteratedDeriv i.val y t|
        ≤ Ccoord * (δ_noise ^ (-(((m - i.val : ℕ) : ℝ) / (m : ℝ))) *
            η ^ (((m - i.val : ℕ) : ℝ) / (m : ℝ))) :=
          hcoord.trans (mul_le_mul_of_nonneg_left hpow_le hCcoord.le)
      _ = (Ccoord * δ_noise ^ (-(((m - i.val : ℕ) : ℝ) / (m : ℝ)))) *
            η ^ (((m - i.val : ℕ) : ℝ) / (m : ℝ)) := by ring
      _ ≤ c i * η ^ (((m - i.val : ℕ) : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [c]; linarith) (Real.rpow_nonneg hη_pos.le _)

/-- Non-degenerate noiseless witness instantiating `ODE.exists_postStageSolFrom_and_accuracy` at
`L = 0`, `Tu = 1`, and unit initial box `|z 1 i| ≤ 1`, yielding exact vanishing `z t i = 0` after
finite time `T₁ > 1`. -/
theorem exists_postStageSolFrom_noiseless_witness (m : ℕ) (hm : 1 ≤ m) :
    ∃ (κ : Fin m → ℝ) (T₁ : ℝ),
      (∀ i : Fin m, 0 < κ i) ∧ 1 < T₁ ∧
      ∀ z₁ : Fin m → ℝ, (∀ i : Fin m, |z₁ i| ≤ 1) →
        ∃ z : ℝ → Fin m → ℝ,
          z 1 = z₁ ∧
          IsNonautDiffInclusionSolFrom
            (uniformDifferentiatorField m 1 1 κ (fun _ ↦ 1) (fun _ ↦ 0)) 1 z ∧
          ∀ t ≥ T₁, ∀ i : Fin m, z t i = 0 := by
  obtain ⟨κ, _, hκ_pos, _, _, hMain⟩ := exists_postStageSolFrom_and_accuracy m hm (L := 0) le_rfl
  obtain ⟨tConv, htConv_gt, hSol⟩ := hMain 1 zero_lt_one (fun _ _ ↦ 1)
  have h0 := hSol (fun _ ↦ 1) (y := fun _ ↦ 0) (n := fun _ ↦ 0) (η := 0)
    contDiff_const (by simp) measurable_const le_rfl (fun _ _ ↦ by simp)
  refine ⟨κ, tConv 0, hκ_pos, htConv_gt 0 le_rfl, fun z₁ hz₁ ↦ ?_⟩
  obtain ⟨z, hz_init, hz_sol⟩ := h0.1 z₁
  have hit0 : ∀ (i : Fin m) (t : ℝ), iteratedDeriv i.val (fun _ : ℝ ↦ (0 : ℝ)) t = 0 :=
    fun i t ↦ by
      rcases eq_or_ne i.val 0 with hi | hi
      · rw [hi, iteratedDeriv_zero]
      · simp
  have hz_sol' : IsNonautDiffInclusionSolFrom
      (uniformDifferentiatorField m 1 1 κ (fun _ ↦ 1) (fun _ ↦ 0)) 1 z := by
    simpa only [add_zero] using hz_sol
  refine ⟨z, hz_init, hz_sol', fun t ht i ↦ ?_⟩
  have hexp_pos : 0 < ((m - i.val : ℕ) : ℝ) / (m : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.isLt)) (Nat.cast_pos.mpr hm)
  have hacc := h0.2 z hz_sol
    (fun j ↦ by simpa only [hz_init, hit0 j 1, sub_zero] using hz₁ j) t ht i
  rw [hit0 i t, sub_zero, Real.zero_rpow hexp_pos.ne', mul_zero] at hacc
  exact abs_nonpos_iff.mp hacc

end PostStageAccuracy

end ODE
