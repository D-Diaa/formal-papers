/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.CollarEquicontinuity

import PaperLib.Analysis.NonlinearPotentialPDE.GardingConeDuality
import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeAlgebra
import PaperLib.Analysis.NonlinearPotentialPDE.HessianGardingCone
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianApprox
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianBarrier
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianIntegration
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMollify
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianRegularize
import PaperLib.Analysis.NonlinearPotentialPDE.NewtonMatrixAlgebra

/-!
# Barrier Comparison and Collar Limit Lemmas

Provides analytic ingredients for barrier comparison arguments near the boundary:
Gårding superadditivity of the elementary symmetric operator $S_k$, a smooth integration-by-parts
comparison inequality against `(max (W - U) 0)^2` test functions, mollification of a strictly
$k$-subharmonic defining function, and passage to the limit under uniform and vague convergence.

## Main declarations

* `TauCeti.PDE.elemSymmMatrix_add_ge_add`
* `TauCeti.PDE.smooth_test_diff_kHessianOp_le_zero`
* `TauCeti.PDE.mollify_strict_kSubharmonic_defining`
* `TauCeti.PDE.tendsto_integral_of_tendstoUniformlyOn_vaguely`
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory Metric Set Topology
open scoped CompactlySupported ContDiff ENNReal NNReal

namespace TauCeti.PDE

section CollarComparison

/-! ### 1. Gårding Superadditivity and Smooth Integration-by-Parts Comparison -/

private lemma pow_add_ge_pow_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ k : ℕ, 1 ≤ k → x ^ k + y ^ k ≤ (x + y) ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have ih' := ih (by omega)
      have h1 : x ^ (m + 1) + y ^ (m + 1) ≤ (x + y) ^ (m + 1) := ih'
      calc x ^ (m + 2) + y ^ (m + 2)
          ≤ (x + y) * (x ^ (m + 1) + y ^ (m + 1)) := by
            have hxy : 0 ≤ x * y ^ (m + 1) + y * x ^ (m + 1) :=
              add_nonneg (mul_nonneg hx (pow_nonneg hy _)) (mul_nonneg hy (pow_nonneg hx _))
            nlinarith [show (x + y) * (x ^ (m + 1) + y ^ (m + 1)) =
              x ^ (m + 2) + y ^ (m + 2) + (x * y ^ (m + 1) + y * x ^ (m + 1)) from by ring]
        _ ≤ (x + y) * (x + y) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left h1 (add_nonneg hx hy)
        _ = (x + y) ^ (m + 2) := (pow_succ' (x + y) (m + 1)).symm

/-- **Gårding Superadditivity of $S_k$**: for $1 \le k \le N$ and $A, B \in \overline{\Gamma}_k$,
$S_k(A) + S_k(B) \le S_k(A + B)$. -/
theorem elemSymmMatrix_add_ge_add {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsKAdmissibleMatrix k A) (hB : IsKAdmissibleMatrix k B) :
    elemSymmMatrix k A + elemSymmMatrix k B ≤ elemSymmMatrix k (A + B) := by
  have ha : 0 ≤ elemSymmMatrix k A := ((isKAdmissibleMatrix_iff k A).mp hA).2 k hk1 le_rfl
  have hb : 0 ≤ elemSymmMatrix k B := ((isKAdmissibleMatrix_iff k B).mp hB).2 k hk1 le_rfl
  have hc : 0 ≤ elemSymmMatrix k (A + B) :=
    ((isKAdmissibleMatrix_iff k (A + B)).mp (hA.add hk1 hkN hB)).2 k hk1 le_rfl
  have hrpow := elemSymmMatrix_rpow_add_ge_of_isKAdmissible hk1 hkN hA hB
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow_k : (elemSymmMatrix k A ^ ((1 : ℝ) / k) +
      elemSymmMatrix k B ^ ((1 : ℝ) / k)) ^ k ≤
      (elemSymmMatrix k (A + B) ^ ((1 : ℝ) / k)) ^ k :=
    pow_le_pow_left₀ (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)) hrpow k
  have hinv_k : ∀ t : ℝ, 0 ≤ t → (t ^ ((1 : ℝ) / k)) ^ k = t := fun t ht ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  have hsum := pow_add_ge_pow_add
    (Real.rpow_nonneg ha ((1 : ℝ) / k)) (Real.rpow_nonneg hb ((1 : ℝ) / k)) k hk1
  rw [hinv_k _ ha, hinv_k _ hb] at hsum
  rw [hinv_k _ hc] at hrpow_k
  exact hsum.trans hrpow_k

private def posSq (t : ℝ) : ℝ := (max t 0) ^ 2

private lemma hasDerivAt_posSq (t : ℝ) : HasDerivAt posSq (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : posSq =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (Iio_mem_nhds ht) fun s (hs : s < 0) ↦ by
        simp [posSq, hs.le]
    rw [max_eq_right ht.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hzero : (fun _ : ℝ ↦ (0 : ℝ)) ≤ᶠ[𝓝[≠] 0] fun h ↦ |slope posSq 0 h| :=
      Eventually.of_forall fun _ ↦ abs_nonneg _
    have hbound : (fun h : ℝ ↦ |slope posSq 0 h|) ≤ᶠ[𝓝[≠] 0] fun h ↦ |h| := by
      filter_upwards [self_mem_nhdsWithin] with h _
      rw [slope_def_field, posSq, posSq, max_self, zero_pow two_ne_zero, sub_zero, sub_zero,
        abs_div, abs_pow, sq]
      by_cases h0 : h ≤ 0
      · simp [max_eq_right h0]
      · push Not at h0
        rw [max_eq_left h0.le, abs_of_pos h0, mul_div_cancel_right₀ _ h0.ne']
    have hlim : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] 0) (𝓝 0) :=
      (continuous_abs.continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto.trans (by simp)
    have hlim' : Tendsto (fun h : ℝ ↦ |slope posSq 0 h|) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hzero hbound
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using hlim')
  · have hev : posSq =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 :=
      Filter.mem_of_superset (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by
        simp [posSq, max_eq_left hs.le]
    rw [max_eq_left ht.le]
    simpa [pow_one] using (((hasDerivAt_id t).pow 2).congr_of_eventuallyEq hev)

private lemma contDiff_posSq : ContDiff ℝ 1 posSq := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun t ↦ (hasDerivAt_posSq t).differentiableAt, ?_⟩
  have heq : fderiv ℝ posSq = fun t ↦ (2 * max t 0) • ContinuousLinearMap.id ℝ ℝ := by
    funext t
    apply ContinuousLinearMap.ext
    intro s
    rw [(hasDerivAt_posSq t).hasFDerivAt.fderiv]
    simp [smul_eq_mul, mul_comm]
  rw [heq]
  exact ((continuous_const.mul (continuous_id.max continuous_const)).smul continuous_const)

private lemma gradVec_posSq_comp {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : DifferentiableAt ℝ f x) :
    gradVec (fun y ↦ posSq (f y)) x = (2 * max (f x) 0) • gradVec f x := by
  have hcomp : HasFDerivAt (fun y ↦ posSq (f y))
      ((2 * max (f x) 0) • fderiv ℝ f x) x :=
    (hasDerivAt_posSq (f x)).comp_hasFDerivAt x hf.hasFDerivAt
  ext i
  rw [Pi.smul_apply, smul_eq_mul, gradVec_def, gradVec_def, pderiv_def, pderiv_def, hcomp.fderiv]
  simp [smul_eq_mul]

/-- **Smooth IBP Comparison Inequality**: if `U, W ∈ C³(S)` are $k$-admissible on an open set `S`
and `ψ` equals `(max (W - U) 0)^2` on `S` with `tsupport ψ ⊆ S`, then
`∫ x in S, ψ x * (kHessianOp k W x - kHessianOp k U x) ≤ 0`. -/
theorem smooth_test_diff_kHessianOp_le_zero {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {S : Set (EuclideanSpace ℝ (Fin N))} (hS : IsOpen S)
    {U W ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hU_c3 : ContDiffOn ℝ 3 U S) (hW_c3 : ContDiffOn ℝ 3 W S)
    (hU_adm : ∀ x ∈ S, IsKAdmissibleMatrix k (euclidHessian U x))
    (hW_adm : ∀ x ∈ S, IsKAdmissibleMatrix k (euclidHessian W x))
    (hψ_eq : ∀ x ∈ S, ψ x = (max (W x - U x) 0) ^ 2)
    (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ S) :
    ∫ x in S, ψ x * (kHessianOp k W x - kHessianOp k U x) ∂volume ≤ 0 := by
  have hS_meas : MeasurableSet S := hS.measurableSet
  have hU_c2 : ContDiffOn ℝ 2 U S := hU_c3.of_le (by norm_num)
  have hW_c2 : ContDiffOn ℝ 2 W S := hW_c3.of_le (by norm_num)
  have hWU_c2 : ContDiffOn ℝ 2 (fun y ↦ W y - U y) S := hW_c2.sub hU_c2
  have hψ_c1_S : ContDiffOn ℝ 1 ψ S :=
    (contDiff_posSq.comp_contDiffOn (hWU_c2.of_le (by norm_num))).congr fun x hx ↦ hψ_eq x hx
  have hψ_c1 : ContDiff ℝ 1 ψ := contDiff_of_contDiffOn_of_tsupport_subset hS hψ_c1_S hψ_sub
  let K : Set (EuclideanSpace ℝ (Fin N)) := tsupport ψ
  have hK_comp : IsCompact K := hψ_supp
  have hK_meas : MeasurableSet K := (isClosed_tsupport ψ).measurableSet
  have h_eq_K : ∫ x in S, ψ x * (kHessianOp k W x - kHessianOp k U x) ∂volume =
      ∫ x in K, ψ x * (kHessianOp k W x - kHessianOp k U x) ∂volume := by
    rw [← integral_indicator hS_meas, ← integral_indicator hK_meas]
    congr 1
    ext x
    by_cases hxK : x ∈ K
    · simp [hxK, hψ_sub hxK]
    · simp [hxK, image_eq_zero_of_notMem_tsupport hxK]
  rw [h_eq_K]
  let H : EuclideanSpace ℝ (Fin N) → ℝ → Matrix (Fin N) (Fin N) ℝ := fun x t ↦
    (1 - t) • euclidHessian U x + t • euclidHessian W x
  have hH_adm : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, IsKAdmissibleMatrix k (H x t) :=
    fun x hx t ht ↦ by
      have hconv := (convex_isKAdmissibleMatrix (N := N) hkN) (hU_adm x hx) (hW_adm x hx)
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
      simpa only [H, smul_eq_mul, Set.mem_ofPred_eq] using hconv
  have hWU_hess : ∀ x ∈ S, euclidHessian (fun y ↦ W y - U y) x =
      euclidHessian W x - euclidHessian U x := fun x hx ↦ by
    have heq : (fun y ↦ W y - U y) = fun y ↦ W y + (-1 : ℝ) * U y := funext fun _ ↦ by ring
    rw [heq, pv_hessian_add hS hW_c2 (contDiffOn_const.mul hU_c2) hx,
      pv_hessian_const_mul hS hU_c2 (-1) hx, neg_one_smul, sub_eq_add_neg]
  have htrace_cont : Continuous (Matrix.trace (n := Fin N) (R := ℝ)) := by
    have hsum : ∀ s : Finset (Fin N),
        Continuous (fun M : Matrix (Fin N) (Fin N) ℝ ↦ ∑ i ∈ s, M i i) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        have ha_cont : Continuous (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M a a) :=
          (continuous_apply a).comp (continuous_apply a)
        simp_rw [Finset.sum_insert ha]
        exact ha_cont.add ih
    change Continuous (fun M : Matrix (Fin N) (Fin N) ℝ ↦ ∑ i ∈ Finset.univ, M i i)
    exact hsum Finset.univ
  have hftc : ∀ x ∈ S, kHessianOp k W x - kHessianOp k U x =
      ∫ t in (0 : ℝ)..1,
        (newtonMatrix (k - 1) (H x t) * euclidHessian (fun y ↦ W y - U y) x).trace :=
    fun x hx ↦ by
      let φ : ℝ → ℝ := fun t ↦ elemSymmMatrix k (H x t)
      have hφ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt φ
            ((newtonMatrix (k - 1) (H x t) * euclidHessian (fun y ↦ W y - U y) x).trace) t :=
        fun t _ ↦ by
          have hd0 := hasDerivAt_elemSymmMatrix_add_smul (k - 1) (by omega)
            (H x t) (euclidHessian W x - euclidHessian U x)
          rw [Nat.sub_add_cancel hk1] at hd0
          have hlin : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
          have hd1 := hd0.comp_of_eq t hlin (sub_self t).symm
          have heqφ : ((fun t_1 : ℝ ↦ elemSymmMatrix k
              (H x t + t_1 • (euclidHessian W x - euclidHessian U x))) ∘
              fun s : ℝ ↦ s - t) = φ := by
            ext s
            change elemSymmMatrix k (H x t + (s - t) • (euclidHessian W x - euclidHessian U x)) =
              elemSymmMatrix k (H x s)
            congr 1
            ext i j
            simp [H, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
          rw [heqφ, ← hWU_hess x hx] at hd1
          simpa using hd1
      have hH_cont : Continuous (H x) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hcont : ContinuousOn (fun t ↦ (newtonMatrix (k - 1) (H x t) *
          euclidHessian (fun y ↦ W y - U y) x).trace) (uIcc 0 1) := by
        have hmul : Continuous (fun t ↦
            newtonMatrix (k - 1) (H x t) * euclidHessian (fun y ↦ W y - U y) x) :=
          ((continuous_newtonMatrix (N := N) (k - 1)).comp hH_cont).mul continuous_const
        exact (htrace_cont.comp hmul).continuousOn
      have hsub : φ 1 - φ 0 = kHessianOp k W x - kHessianOp k U x := by
        simp [φ, H, kHessianOp_def]
      rw [← hsub]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hcont.intervalIntegrable).symm
  let g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦
    (newtonMatrix (k - 1) (H x t) * euclidHessian (fun y ↦ W y - U y) x).trace
  have hhess_cont : ∀ (f : EuclideanSpace ℝ (Fin N) → ℝ), ContDiffOn ℝ 2 f S →
      ContinuousOn (euclidHessian f) S := fun f hf ↦ by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ fun x hx ↦ ?_
    have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hS.mem_nhds hx)
    have hcd : ContDiffAt ℝ 0 (fun y ↦ euclidHessian f y i j) x := by
      have heq : (fun y ↦ euclidHessian f y i j) = pderiv i (pderiv j f) :=
        funext fun y ↦ (pderiv_pderiv_eq_hessianMatrix i j f y).symm
      rw [heq]
      exact contDiffAt_pderiv (m := 0) (contDiffAt_pderiv (m := 1) hfx)
    exact hcd.continuousAt.continuousWithinAt
  have hU_hc : ContinuousOn (euclidHessian U) S := hhess_cont U hU_c2
  have hW_hc : ContinuousOn (euclidHessian W) S := hhess_cont W hW_c2
  have hWU_hc : ContinuousOn (euclidHessian (fun y ↦ W y - U y)) S := hhess_cont _ hWU_c2
  have hg_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ ψ p.1 * g p.1 p.2)
      (K ×ˢ Icc (0 : ℝ) 1) := by
    have hH_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ H p.1 p.2)
        (K ×ˢ Icc (0 : ℝ) 1) := by
      have hU_p : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ euclidHessian U p.1)
          (K ×ˢ Icc (0 : ℝ) 1) :=
        hU_hc.comp continuous_fst.continuousOn (fun p hp ↦ hψ_sub hp.1)
      have hW_p : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ euclidHessian W p.1)
          (K ×ˢ Icc (0 : ℝ) 1) :=
        hW_hc.comp continuous_fst.continuousOn (fun p hp ↦ hψ_sub hp.1)
      exact ((continuous_const.sub continuous_snd).continuousOn.smul hU_p).add
        (continuous_snd.continuousOn.smul hW_p)
    have hM_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        newtonMatrix (k - 1) (H p.1 p.2) * euclidHessian (fun y ↦ W y - U y) p.1)
        (K ×ˢ Icc (0 : ℝ) 1) :=
      ((continuous_newtonMatrix (N := N) (k - 1)).comp_continuousOn hH_cont).mul
        (hWU_hc.comp continuous_fst.continuousOn fun p hp ↦ hψ_sub hp.1)
    have hg_c : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ g p.1 p.2)
        (K ×ˢ Icc (0 : ℝ) 1) := htrace_cont.comp_continuousOn hM_cont
    exact (hψ_c1.continuous.comp continuous_fst).continuousOn.mul hg_c
  have hg_int : IntegrableOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ ψ p.1 * g p.1 p.2)
      (K ×ˢ Ioc (0 : ℝ) 1) (volume.prod volume) :=
    (hg_cont.integrableOn_compact (hK_comp.prod isCompact_Icc)).mono_set
      (Set.prod_mono_right Ioc_subset_Icc_self)
  have hswap : ∫ x in K, ψ x * (kHessianOp k W x - kHessianOp k U x) ∂volume =
      ∫ t in Ioc (0 : ℝ) 1, ∫ x in K, ψ x * g x t ∂volume := by
    have h1 : ∫ x in K, ψ x * (kHessianOp k W x - kHessianOp k U x) ∂volume =
        ∫ x in K, ∫ t in Ioc (0 : ℝ) 1, ψ x * g x t ∂volume := by
      refine setIntegral_congr_fun hK_meas fun x hx ↦ ?_
      rw [hftc x (hψ_sub hx), intervalIntegral.integral_of_le zero_le_one,
        ← integral_const_mul]
    rw [h1]
    rw [IntegrableOn, ← Measure.prod_restrict] at hg_int
    exact MeasureTheory.integral_integral_swap hg_int
  rw [hswap]
  refine setIntegral_nonpos measurableSet_Ioc fun t ht ↦ ?_
  let u_t : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (1 - t) * U y + t * W y
  have hu_t_c3 : ContDiffOn ℝ 3 u_t S :=
    (contDiffOn_const.mul hU_c3).add (contDiffOn_const.mul hW_c3)
  have hu_t_hess : ∀ x ∈ S, euclidHessian u_t x = H x t := fun x hx ↦ by
    change euclidHessian (fun y ↦ (1 - t) * U y + t * W y) x = _
    rw [pv_hessian_add hS (contDiffOn_const.mul hU_c2) (contDiffOn_const.mul hW_c2) hx,
      pv_hessian_const_mul hS hU_c2 (1 - t) hx, pv_hessian_const_mul hS hW_c2 t hx]
  have hibp := integral_mul_trace_newtonMatrix_hessian hS hu_t_c3 hWU_c2 hψ_c1 hψ_supp hψ_sub
    (k - 1)
  have hcongr : ∫ x in K, ψ x * g x t ∂volume =
      -∫ x in K, gradVec ψ x ⬝ᵥ
        (newtonMatrix (k - 1) (euclidHessian u_t x) *ᵥ
          gradVec (fun y ↦ W y - U y) x) ∂volume := by
    rw [← hibp]
    refine setIntegral_congr_fun hK_meas fun x hx ↦ ?_
    simp only [g, hu_t_hess x (hψ_sub hx)]
  rw [hcongr, neg_nonpos]
  refine setIntegral_nonneg hK_meas fun x hx ↦ ?_
  have hxS : x ∈ S := hψ_sub hx
  have hψ_grad : gradVec ψ x = (2 * max (W x - U x) 0) • gradVec (fun y ↦ W y - U y) x := by
    have hev : ψ =ᶠ[𝓝 x] fun y ↦ posSq (W y - U y) :=
      Filter.eventually_of_mem (hS.mem_nhds hxS) hψ_eq
    have hge : gradVec ψ x = gradVec (fun y ↦ posSq (W y - U y)) x := by
      ext i
      simp only [gradVec_def, pderiv_def, hev.fderiv_eq]
    rw [hge]
    exact gradVec_posSq_comp ((hWU_c2.contDiffAt (hS.mem_nhds hxS)).differentiableAt (by norm_num))
  rw [hψ_grad, smul_dotProduct, smul_eq_mul]
  refine mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) ?_
  have hpsd : (newtonMatrix (k - 1) (euclidHessian u_t x)).PosSemidef := by
    rw [hu_t_hess x hxS]
    exact newtonMatrix_posSemidef (by omega : k - 1 < k) hkN
      (hH_adm x hxS t (Ioc_subset_Icc_self ht))
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2
    (gradVec (fun y ↦ W y - U y) x)
  simpa using hquad

end CollarComparison

section CollarDefiningAndVague

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### 2. Defining-Function Mollification and Collar Limit Lemmas -/

/-- **Smooth $C^\infty$ Mollification of a Strict $k$-Subharmonic Defining Function**:
for small $\delta > 0$, `pvMoll δ Ψ` is uniformly within $\varepsilon$ of $\Psi$ on
$\overline{\Omega}$ and its Hessian stays strictly $k$-admissible on $\overline{\Omega}$. -/
theorem mollify_strict_kSubharmonic_defining {k : ℕ} (hk1 : 1 ≤ k) (_hkN : k ≤ n + 1)
    {Ω W₀ : Set E} (hΩ_bdd : Bornology.IsBounded Ω) (hW₀_sub : closure Ω ⊆ W₀)
    {Ψ : E → ℝ} (hΨ_c2 : ContDiff ℝ 2 Ψ)
    (hΨ_adm : ∀ x ∈ W₀, IsStrictKAdmPV k (euclidHessian Ψ x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ x ∈ closure Ω, |pvMoll (n := n) δ Ψ x - Ψ x| < ε) ∧
      (∀ x ∈ closure Ω, IsStrictKAdmPV k (euclidHessian (pvMoll (n := n) δ Ψ) x)) := by
  rcases (closure Ω).eq_empty_or_nonempty with h_emp | h_ne
  · exact ⟨1, one_pos, fun x hx ↦ False.elim (by simp [h_emp] at hx),
      fun x hx ↦ False.elim (by simp [h_emp] at hx)⟩
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.isCompact_closure.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 0 + 2
  have hR_pos : 0 < R := by positivity
  have hcl_ball : closure Ω ⊆ Metric.closedBall (0 : E) (R - 2) :=
    hR₀.trans (Metric.closedBall_subset_closedBall (by linarith [le_max_left R₀ 0]))
  let H_Ψ : E → (Fin (n + 1) → Fin (n + 1) → ℝ) := fun x a b ↦ euclidHessian Ψ x a b
  have hΨ_H_cont : Continuous H_Ψ :=
    continuous_pi fun a ↦ continuous_pi fun b ↦ continuous_iff_continuousAt.mpr fun x ↦ by
      have heq : (fun y ↦ euclidHessian Ψ y a b) = pderiv a (pderiv b Ψ) :=
        funext fun y ↦ (pderiv_pderiv_eq_hessianMatrix a b Ψ y).symm
      change ContinuousAt (fun y ↦ euclidHessian Ψ y a b) x
      rw [heq]
      exact (contDiffAt_pderiv (m := 0) (contDiffAt_pderiv (m := 1) hΨ_c2.contDiffAt)).continuousAt
  have hΨ_uc : UniformContinuousOn Ψ (Metric.closedBall (0 : E) R) :=
    (isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous
      hΨ_c2.continuous.continuousOn
  have hH_uc : UniformContinuousOn H_Ψ (Metric.closedBall (0 : E) R) :=
    (isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous hΨ_H_cont.continuousOn
  obtain ⟨R_M, hR_M⟩ :=
    (hΩ_bdd.isCompact_closure.image hΨ_H_cont).isBounded.subset_closedBall
      (0 : Fin (n + 1) → Fin (n + 1) → ℝ)
  let M_R : ℝ := max R_M 0 + 1
  have hMR_pos : 1 ≤ M_R := by linarith [le_max_right R_M 0]
  have hS_pos : ∀ j ∈ Finset.Icc 1 k, ∃ m_j > 0,
      ∀ x ∈ closure Ω, m_j ≤ elemSymmMatrix j (euclidHessian Ψ x) := fun j hj ↦ by
    have hj_cont : Continuous (fun x : E ↦ elemSymmMatrix j (H_Ψ x)) :=
      (continuous_elemSymmMatrix (N := n + 1) j).comp hΨ_H_cont
    obtain ⟨x_min, hx_min, hmin⟩ :=
      hΩ_bdd.isCompact_closure.exists_isMinOn h_ne hj_cont.continuousOn
    refine ⟨elemSymmMatrix j (euclidHessian Ψ x_min), ?_, fun x hx ↦ hmin hx⟩
    exact (hΨ_adm x_min (hW₀_sub hx_min)).2 j
      (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  choose m_fn hm_pos hm_le using hS_pos
  have hIcc_ne : (Finset.Icc 1 k).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩⟩
  let m₀ : ℝ := (Finset.Icc 1 k).inf' hIcc_ne fun j ↦
    if hj : j ∈ Finset.Icc 1 k then m_fn j hj else 1
  have hm₀_pos : 0 < m₀ := by
    rw [Finset.lt_inf'_iff]
    intro j hj
    simp only [hj, ↓reduceDIte]
    exact hm_pos j hj
  have hm₀_le : ∀ j ∈ Finset.Icc 1 k, ∀ x ∈ closure Ω,
      m₀ ≤ elemSymmMatrix j (euclidHessian Ψ x) := fun j hj x hx ↦ by
    have h1 : m₀ ≤ (if h : j ∈ Finset.Icc 1 k then m_fn j h else 1) := Finset.inf'_le _ hj
    simp only [hj, ↓reduceDIte] at h1
    exact h1.trans (hm_le j hj x hx)
  have h_eta : ∀ j ∈ Finset.Icc 1 k, ∃ η_j > 0,
      ∀ A B : Fin (n + 1) → Fin (n + 1) → ℝ,
        A ∈ Metric.closedBall 0 M_R → B ∈ Metric.closedBall 0 M_R → dist A B < η_j →
        |elemSymmMatrix j A - elemSymmMatrix j B| < m₀ / 2 := fun j _ ↦ by
    have huc : UniformContinuousOn
        (fun A : Fin (n + 1) → Fin (n + 1) → ℝ ↦ elemSymmMatrix j A)
        (Metric.closedBall (0 : Fin (n + 1) → Fin (n + 1) → ℝ) M_R) :=
      (isCompact_closedBall (0 : Fin (n + 1) → Fin (n + 1) → ℝ) M_R)
        |>.uniformContinuousOn_of_continuous
          (continuous_elemSymmMatrix (N := n + 1) j).continuousOn
    obtain ⟨δ_j, hδ_j, h_uc⟩ :=
      Metric.uniformContinuousOn_iff.mp huc (m₀ / 2) (half_pos hm₀_pos)
    exact ⟨δ_j, hδ_j, fun A B hA hB hAB ↦
      by simpa [Real.dist_eq] using h_uc A hA B hB hAB⟩
  choose η_fn hη_pos hη_uc using h_eta
  let η₀ : ℝ := min (1 : ℝ) ((Finset.Icc 1 k).inf' hIcc_ne fun j ↦
    if hj : j ∈ Finset.Icc 1 k then η_fn j hj else 1)
  have hη₀_pos : 0 < η₀ := by
    refine lt_min one_pos ?_
    rw [Finset.lt_inf'_iff]
    intro i hi
    simp only [hi, ↓reduceDIte]
    exact hη_pos i hi
  have hη₀_le : ∀ j (hj : j ∈ Finset.Icc 1 k), η₀ ≤ η_fn j hj := fun j hj ↦ by
    have h1 : (Finset.Icc 1 k).inf' hIcc_ne (fun i ↦
        if hi : i ∈ Finset.Icc 1 k then η_fn i hi else 1) ≤
        (if hi : j ∈ Finset.Icc 1 k then η_fn j hi else 1) :=
      Finset.inf'_le (fun i ↦ if hi : i ∈ Finset.Icc 1 k then η_fn i hi else 1) hj
    simp only [hj, ↓reduceDIte] at h1
    exact (min_le_right _ _).trans h1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.uniformContinuousOn_iff.mp hΨ_uc (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.uniformContinuousOn_iff.mp hH_uc (η₀ / 2) (half_pos hη₀_pos)
  let δ : ℝ := min (1 / 2) (min δ₁ δ₂) / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_half : δ < 1 / 2 := by
    dsimp only [δ]; linarith [min_le_left (1 / 2 : ℝ) (min δ₁ δ₂)]
  have hδ_lt1 : δ < δ₁ := by
    dsimp only [δ]
    linarith [min_le_right (1 / 2 : ℝ) (min δ₁ δ₂), min_le_left δ₁ δ₂]
  have hδ_lt2 : δ < δ₂ := by
    dsimp only [δ]
    linarith [min_le_right (1 / 2 : ℝ) (min δ₁ δ₂), min_le_right δ₁ δ₂]
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hrm_int : Integrable (radMollifier (n := n) δ) volume :=
      (contDiff_radMollifier δ).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_radMollifier hδ_pos)
    have hint : Integrable (fun y : E ↦ radMollifier (n := n) δ y * Ψ (x - y)) volume := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (contDiff_radMollifier δ).continuous.mul
          (hΨ_c2.continuous.comp (continuous_const.sub continuous_id))
      · exact (hasCompactSupport_radMollifier hδ_pos).mul_right
    have hdiff_eq : pvMoll (n := n) δ Ψ x - Ψ x =
        ∫ y : E, radMollifier (n := n) δ y * (Ψ (x - y) - Ψ x) := by
      rw [mollify_apply]
      have h1 : Ψ x = ∫ y : E, radMollifier (n := n) δ y * Ψ x := by
        rw [integral_mul_const, integral_radMollifier hδ_pos, one_mul]
      conv_lhs => rw [h1]
      rw [← integral_sub hint (hrm_int.mul_const _)]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      ring
    rw [hdiff_eq]
    have hbd_int : Integrable (fun y : E ↦ radMollifier (n := n) δ y * (ε / 2)) volume :=
      hrm_int.mul_const (ε / 2)
    have hpt : ∀ y : E,
        ‖radMollifier (n := n) δ y * (Ψ (x - y) - Ψ x)‖ ≤
          radMollifier (n := n) δ y * (ε / 2) := fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radMollifier_nonneg hδ_pos y)]
      by_cases hy : ‖y‖ < δ
      · have hxR : x ∈ Metric.closedBall (0 : E) R :=
          Metric.closedBall_subset_closedBall (by linarith) (hcl_ball hx)
        have hxyR : x - y ∈ Metric.closedBall (0 : E) R := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hxn : ‖x‖ ≤ R - 2 := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hcl_ball hx
          calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
            _ ≤ (R - 2) + δ := by linarith
            _ ≤ R := by linarith
        have hdist : dist (x - y) x < δ₁ := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact hy.trans hδ_lt1
        exact mul_le_mul_of_nonneg_left (hδ₁ (x - y) hxyR x hxR hdist).le
          (radMollifier_nonneg hδ_pos y)
      · push Not at hy
        rw [radMollifier_eq_zero_of_le_norm hδ_pos hy, zero_mul, zero_mul]
    have hle := (norm_integral_le_integral_norm _).trans
      (integral_mono
        ((hint.sub (hrm_int.mul_const (Ψ x))).norm.congr
          (Eventually.of_forall fun y ↦ by dsimp; ring_nf))
        hbd_int hpt)
    rw [integral_mul_const, integral_radMollifier hδ_pos, one_mul, Real.norm_eq_abs] at hle
    exact hle.trans_lt (half_lt_self hε)
  · have hm_c2 : ContDiff ℝ 2 (pvMoll (n := n) δ Ψ) :=
      (contDiff_pvMoll hδ_pos hΨ_c2.continuous.locallyIntegrable).of_le (by norm_cast)
    refine ⟨pv_hessian_isHerm isOpen_univ hm_c2.contDiffOn (mem_univ x), fun j hj1 hjk ↦ ?_⟩
    have hj_mem : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hj1, hjk⟩
    have hrm_int : Integrable (radMollifier (n := n) δ) volume :=
      (contDiff_radMollifier δ).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_radMollifier hδ_pos)
    have hx_ball : x ∈ Metric.ball (0 : E) (R - δ) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hxn : ‖x‖ ≤ R - 2 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hcl_ball hx
      linarith
    have hdist_H :
        dist (fun a b ↦ euclidHessian (pvMoll (n := n) δ Ψ) x a b) (H_Ψ x) < η₀ := by
      rw [dist_pi_lt_iff hη₀_pos]
      intro a
      rw [dist_pi_lt_iff hη₀_pos]
      intro b
      rw [Real.dist_eq, pv_hess_moll_eq_int hδ_pos hΨ_c2.contDiffOn hx_ball a b]
      have hint_ab : Integrable
          (fun y : E ↦ radMollifier (n := n) δ y * euclidHessian Ψ (x - y) a b) volume := by
        refine Continuous.integrable_of_hasCompactSupport ?_ ?_
        · exact (contDiff_radMollifier δ).continuous.mul
            (((continuous_apply b).comp ((continuous_apply a).comp hΨ_H_cont)).comp
              (continuous_const.sub continuous_id))
        · exact (hasCompactSupport_radMollifier hδ_pos).mul_right
      have h1 : H_Ψ x a b =
          ∫ y : E, radMollifier (n := n) δ y * euclidHessian Ψ x a b := by
        change euclidHessian Ψ x a b = _
        rw [integral_mul_const, integral_radMollifier hδ_pos, one_mul]
      conv_lhs =>
        arg 1
        rhs
        rw [h1]
      rw [← integral_sub hint_ab (hrm_int.mul_const _)]
      have hcongr_sub : (fun y : E ↦
          radMollifier (n := n) δ y * euclidHessian Ψ (x - y) a b -
            radMollifier (n := n) δ y * euclidHessian Ψ x a b) =
          fun y : E ↦ radMollifier (n := n) δ y *
            (euclidHessian Ψ (x - y) a b - euclidHessian Ψ x a b) := by
        ext y; ring
      rw [hcongr_sub]
      have hpt : ∀ y : E,
          ‖radMollifier (n := n) δ y *
            (euclidHessian Ψ (x - y) a b - euclidHessian Ψ x a b)‖ ≤
            radMollifier (n := n) δ y * (η₀ / 2) := fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radMollifier_nonneg hδ_pos y)]
        by_cases hy : ‖y‖ < δ
        · have hxR : x ∈ Metric.closedBall (0 : E) R :=
            Metric.closedBall_subset_closedBall (by linarith) (hcl_ball hx)
          have hxyR : x - y ∈ Metric.closedBall (0 : E) R := by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hxn : ‖x‖ ≤ R - 2 := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hcl_ball hx
            calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
              _ ≤ (R - 2) + δ := by linarith
              _ ≤ R := by linarith
          have hdist : dist (x - y) x < δ₂ := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            exact hy.trans hδ_lt2
          have h_ent := hδ₂ (x - y) hxyR x hxR hdist
          have h_ab : |euclidHessian Ψ (x - y) a b - euclidHessian Ψ x a b| < η₀ / 2 := by
            have h1' := dist_le_pi_dist (H_Ψ (x - y) a) (H_Ψ x a) b
            have h2' := dist_le_pi_dist (H_Ψ (x - y)) (H_Ψ x) a
            rw [Real.dist_eq] at h1'
            exact (h1'.trans h2').trans_lt h_ent
          exact mul_le_mul_of_nonneg_left h_ab.le (radMollifier_nonneg hδ_pos y)
        · push Not at hy
          rw [radMollifier_eq_zero_of_le_norm hδ_pos hy, zero_mul, zero_mul]
      have hint_diff : Integrable (fun y : E ↦
          radMollifier (n := n) δ y *
            (euclidHessian Ψ (x - y) a b - euclidHessian Ψ x a b)) volume :=
        (hint_ab.sub (hrm_int.mul_const (euclidHessian Ψ x a b))).congr
          (Eventually.of_forall fun y ↦ (mul_sub _ _ _).symm)
      have hle := (norm_integral_le_integral_norm _).trans
        (integral_mono hint_diff.norm (hrm_int.mul_const (η₀ / 2)) hpt)
      rw [integral_mul_const, integral_radMollifier hδ_pos, one_mul, Real.norm_eq_abs] at hle
      exact hle.trans_lt (half_lt_self hη₀_pos)
    have hHx_mem : H_Ψ x ∈ Metric.closedBall (0 : Fin (n + 1) → Fin (n + 1) → ℝ) M_R := by
      have h1 := hR_M ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
      exact h1.trans (by linarith [le_max_left R_M 0])
    have hHm_mem : (fun a b ↦ euclidHessian (pvMoll (n := n) δ Ψ) x a b) ∈
        Metric.closedBall (0 : Fin (n + 1) → Fin (n + 1) → ℝ) M_R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 := hR_M ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      calc ‖(fun a b ↦ euclidHessian (pvMoll (n := n) δ Ψ) x a b)‖
          ≤ dist (fun a b ↦ euclidHessian (pvMoll (n := n) δ Ψ) x a b)
              (H_Ψ x) + ‖H_Ψ x‖ := by
              rw [dist_eq_norm]; exact norm_le_norm_sub_add _ _
        _ ≤ η₀ + R_M := by linarith
        _ ≤ 1 + max R_M 0 := add_le_add (min_le_left _ _) (le_max_left _ _)
        _ = M_R := by ring
    have hdiff_S := hη_uc j hj_mem _ _ hHm_mem hHx_mem (hdist_H.trans_le (hη₀_le j hj_mem))
    have hm_x := hm₀_le j hj_mem x hx
    linarith [(abs_lt.mp hdiff_S).1]

private lemma integrable_cc_restrict_of_compact_lt_top {Ω : Set E} {η : Measure E}
    (hη_fin : ∀ K : Set E, IsCompact K → K ⊆ Ω → η K < ⊤)
    (φ : C_c(E, ℝ)) (hφ : tsupport φ ⊆ Ω) :
    Integrable φ (η.restrict Ω) := by
  obtain ⟨M0, hM0⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  set C : ℝ := max M0 0
  refine ⟨φ.continuous.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hpt : ∀ x : E,
      ‖φ x‖ₑ ≤ (tsupport φ).indicator (fun _ ↦ ENNReal.ofReal C) x := fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    · rw [indicator_of_mem hx, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hM0 x).trans (le_max_left _ _))
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, eNorm_zero]
  refine ((lintegral_mono_set (subset_univ Ω)).trans (lintegral_mono hpt)).trans_lt ?_
  rw [lintegral_indicator (isClosed_tsupport _).measurableSet, setLIntegral_const,
    Measure.restrict_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hη_fin _ φ.hasCompactSupport hφ)

/-- **Uniform + Vague Integral Passage**: if $\mu_m \to \mu$ vaguely on $\Omega$ with uniform
compact finiteness, and continuous $\varphi_m \to \varphi$ uniformly on a compact set
$K_{\mathrm{mid}} \subseteq U_{\mathrm{mid}} \subseteq \Omega$ with
$\mathrm{tsupport}(\varphi_m), \mathrm{tsupport}(\varphi) \subseteq K_{\mathrm{mid}}$, then
$\int_\Omega \varphi_m\,d\mu_m \to \int_\Omega \varphi\,d\mu$. -/
theorem tendsto_integral_of_tendstoUniformlyOn_vaguely
    {Ω U_mid K_mid : Set E} (hΩ_open : IsOpen Ω) (hU_open : IsOpen U_mid)
    (hU_sub : U_mid ⊆ Ω) (hK_comp : IsCompact K_mid) (hK_sub : K_mid ⊆ U_mid)
    {μSeq : ℕ → Measure E} {μ : Measure E}
    (hμSeq_fin : ∀ m, ∀ K : Set E, IsCompact K → K ⊆ Ω → μSeq m K < ⊤)
    (hμ_vague : TendstoVaguelyOn Ω μSeq μ)
    {φSeq : ℕ → E → ℝ} {φ : E → ℝ}
    (hφSeq_cont : ∀ m, Continuous (φSeq m)) (hφ_cont : Continuous φ)
    (hφSeq_supp : ∀ m, tsupport (φSeq m) ⊆ K_mid) (hφ_supp : tsupport φ ⊆ K_mid)
    (hφ_unif : TendstoUniformlyOn φSeq φ atTop K_mid) :
    Tendsto (fun m ↦ ∫ x in Ω, φSeq m x ∂(μSeq m)) atTop
      (𝓝 (∫ x in Ω, φ x ∂μ)) := by
  have hχ_ex : ∃ χ : C_c(E, ℝ),
      (∀ x, 0 ≤ χ x) ∧ (∀ x ∈ K_mid, χ x = 1) ∧ tsupport χ ⊆ U_mid := by
    rcases K_mid.eq_empty_or_nonempty with h_emp | hK_ne
    · refine ⟨0, fun _ ↦ le_rfl, fun x hx ↦ False.elim (by simp [h_emp] at hx), ?_⟩
      simp [tsupport_zero]
    have hr : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K_mid, ∀ y ∈ U_midᶜ, r ≤ dist x y := by
      by_cases hUc : U_midᶜ = ∅
      · exact ⟨1, one_pos, fun _ _ y hy ↦ False.elim (by simp [hUc] at hy)⟩
      · have hUc_ne : (U_midᶜ).Nonempty := Set.nonempty_iff_ne_empty.mpr hUc
        obtain ⟨x_m, hx_m, hmin⟩ := hK_comp.exists_isMinOn hK_ne
          (Metric.continuous_infDist_pt (U_midᶜ)).continuousOn
        have hr_pos : 0 < Metric.infDist x_m U_midᶜ := by
          by_contra h0
          have hle0 : Metric.infDist x_m U_midᶜ = 0 :=
            le_antisymm (not_lt.mp h0) Metric.infDist_nonneg
          have hmem : x_m ∈ closure (U_midᶜ) :=
            (Metric.mem_closure_iff_infDist_zero hUc_ne).mpr hle0
          rw [hU_open.isClosed_compl.closure_eq] at hmem
          exact hmem (hK_sub hx_m)
        exact ⟨Metric.infDist x_m U_midᶜ, hr_pos, fun x hx y hy ↦
          (hmin hx).trans (Metric.infDist_le_dist_of_mem hy)⟩
    obtain ⟨r, hr_pos, hr⟩ := hr
    let χFun : E → ℝ := fun x ↦ max 0 (1 - Metric.infDist x K_mid / (r / 2))
    have hχ_cont : Continuous χFun :=
      continuous_const.max (continuous_const.sub ((Metric.continuous_infDist_pt K_mid).div_const _))
    have hχ_sub_U : {x : E | Metric.infDist x K_mid ≤ r / 2} ⊆ U_mid := fun x hx ↦ by
      by_contra hxU
      have hlt : Metric.infDist x K_mid < r := lt_of_le_of_lt hx (half_lt_self hr_pos)
      obtain ⟨y, hyK, hyx⟩ := (Metric.infDist_lt_iff hK_ne).mp hlt
      exact absurd (hr y hyK x hxU) (not_le_of_gt (dist_comm x y ▸ hyx))
    have hχ_supp_sub : tsupport χFun ⊆ {x : E | Metric.infDist x K_mid ≤ r / 2} := by
      refine closure_minimal (fun x hx ↦ ?_)
        (isClosed_le (Metric.continuous_infDist_pt K_mid) continuous_const)
      change χFun x ≠ 0 at hx
      by_contra hnot
      simp only [Set.mem_ofPred_eq, not_le] at hnot
      have hle0 : 1 - Metric.infDist x K_mid / (r / 2) ≤ 0 := by
        have h1 : 1 < Metric.infDist x K_mid / (r / 2) := (one_lt_div (half_pos hr_pos)).mpr hnot
        linarith
      exact hx (max_eq_left hle0)
    have hχ_comp : HasCompactSupport χFun := by
      obtain ⟨R_K, hRK⟩ := hK_comp.isBounded.subset_closedBall (0 : E)
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : E) (R_K + r)) fun x hx ↦ ?_
      have hx_inf : Metric.infDist x K_mid ≤ r / 2 := hχ_supp_sub (subset_tsupport χFun hx)
      obtain ⟨y, hyK, hyx⟩ :=
        (Metric.infDist_lt_iff hK_ne).mp (lt_of_le_of_lt hx_inf (half_lt_self hr_pos))
      have hy0 : dist y 0 ≤ R_K := hRK hyK
      exact Metric.mem_closedBall.mpr ((dist_triangle x y 0).trans (by linarith))
    refine ⟨⟨⟨χFun, hχ_cont⟩, hχ_comp⟩,
      fun x ↦ le_max_left _ _, fun x hx ↦ ?_, ?_⟩
    · change max 0 (1 - Metric.infDist x K_mid / (r / 2)) = 1
      rw [Metric.infDist_zero_of_mem hx, zero_div, sub_zero, max_eq_right zero_le_one]
    · exact hχ_supp_sub.trans hχ_sub_U
  obtain ⟨χ, hχ_nn, hχ_one, hχ_supp⟩ := hχ_ex
  have hχ_Ω : tsupport χ ⊆ Ω := hχ_supp.trans hU_sub
  let φ_cc : C_c(E, ℝ) :=
    ⟨⟨φ, hφ_cont⟩, HasCompactSupport.of_support_subset_isCompact hK_comp
      fun x hx ↦ hφ_supp (subset_tsupport φ hx)⟩
  have hφ_cc_Ω : tsupport φ_cc ⊆ Ω := hφ_supp.trans (hK_sub.trans hU_sub)
  let hφSeq_cc : ℕ → C_c(E, ℝ) := fun m ↦
    ⟨⟨φSeq m, hφSeq_cont m⟩, HasCompactSupport.of_support_subset_isCompact hK_comp
      fun x hx ↦ hφSeq_supp m (subset_tsupport (φSeq m) hx)⟩
  have hφSeq_cc_Ω : ∀ m, tsupport (hφSeq_cc m) ⊆ Ω :=
    fun m ↦ (hφSeq_supp m).trans (hK_sub.trans hU_sub)
  have hχ_lim := (tendstoVaguelyOn_iff Ω μSeq μ).mp hμ_vague χ hχ_Ω
  have hφ_lim := (tendstoVaguelyOn_iff Ω μSeq μ).mp hμ_vague φ_cc hφ_cc_Ω
  let C_χ : ℝ := (∫ x in Ω, χ x ∂μ) + 1
  have hIχ_nn : 0 ≤ ∫ x in Ω, χ x ∂μ :=
    setIntegral_nonneg hΩ_open.measurableSet fun x _ ↦ hχ_nn x
  have hC_pos : 0 < C_χ := by dsimp only [C_χ]; linarith
  have hev_χ : ∀ᶠ m in atTop, ∫ x in Ω, χ x ∂(μSeq m) ≤ C_χ := by
    filter_upwards
      [hχ_lim.eventually (Iio_mem_nhds (lt_add_one (∫ x in Ω, χ x ∂μ)))] with m hm
    exact hm.le
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hφ_lim (η / 2) (half_pos hη)
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp hev_χ
  let δ : ℝ := η / (2 * (C_χ + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨M₃, hM₃⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hφ_unif δ hδ_pos)
  refine ⟨max M₁ (max M₂ M₃), fun m hm ↦ ?_⟩
  have hm₁ : M₁ ≤ m := (le_max_left _ _).trans hm
  have hm₂ : M₂ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm₃ : M₃ ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have h_vague_diff : |∫ x in Ω, φ x ∂(μSeq m) - ∫ x in Ω, φ x ∂μ| < η / 2 := by
    simpa [Real.dist_eq, φ_cc] using hM₁ m hm₁
  have h_int_φSeq : Integrable (φSeq m) ((μSeq m).restrict Ω) :=
    integrable_cc_restrict_of_compact_lt_top (hμSeq_fin m) (hφSeq_cc m) (hφSeq_cc_Ω m)
  have h_int_φ : Integrable φ ((μSeq m).restrict Ω) :=
    integrable_cc_restrict_of_compact_lt_top (hμSeq_fin m) φ_cc hφ_cc_Ω
  have h_int_χ : Integrable (fun x ↦ δ * χ x) ((μSeq m).restrict Ω) :=
    (integrable_cc_restrict_of_compact_lt_top (hμSeq_fin m) χ hχ_Ω).const_mul δ
  have h_pt : ∀ x, |φSeq m x - φ x| ≤ δ * χ x := fun x ↦ by
    by_cases hx : x ∈ K_mid
    · rw [hχ_one x hx, mul_one]
      have hd := hM₃ m hm₃ x hx
      rw [dist_comm, Real.dist_eq] at hd
      exact hd.le
    · have h1 : φSeq m x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφSeq_supp m h)
      have h2 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφ_supp h)
      rw [h1, h2, sub_zero, abs_zero]
      exact mul_nonneg hδ_pos.le (hχ_nn x)
  have h_diff_le :
      |∫ x in Ω, φSeq m x ∂(μSeq m) - ∫ x in Ω, φ x ∂(μSeq m)| < η / 2 := by
    rw [← integral_sub h_int_φSeq h_int_φ]
    have h1 : |∫ x in Ω, (φSeq m x - φ x) ∂(μSeq m)| ≤
        ∫ x in Ω, |φSeq m x - φ x| ∂(μSeq m) := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x ↦ φSeq m x - φ x) (μ := (μSeq m).restrict Ω)
    have h2 :
        ∫ x in Ω, |φSeq m x - φ x| ∂(μSeq m) ≤ ∫ x in Ω, δ * χ x ∂(μSeq m) :=
      integral_mono (h_int_φSeq.sub h_int_φ).abs h_int_χ h_pt
    have h3 : ∫ x in Ω, δ * χ x ∂(μSeq m) = δ * ∫ x in Ω, χ x ∂(μSeq m) :=
      integral_const_mul δ χ
    have h4 : δ * ∫ x in Ω, χ x ∂(μSeq m) ≤ δ * C_χ :=
      mul_le_mul_of_nonneg_left (hM₂ m hm₂) hδ_pos.le
    have h5 : δ * C_χ < η / 2 := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    exact (h1.trans (h2.trans (h3 ▸ h4))).trans_lt h5
  rw [Real.dist_eq]
  calc |∫ x in Ω, φSeq m x ∂(μSeq m) - ∫ x in Ω, φ x ∂μ|
      = |(∫ x in Ω, φSeq m x ∂(μSeq m) - ∫ x in Ω, φ x ∂(μSeq m)) +
          (∫ x in Ω, φ x ∂(μSeq m) - ∫ x in Ω, φ x ∂μ)| := by ring_nf
    _ ≤ |∫ x in Ω, φSeq m x ∂(μSeq m) - ∫ x in Ω, φ x ∂(μSeq m)| +
          |∫ x in Ω, φ x ∂(μSeq m) - ∫ x in Ω, φ x ∂μ| := abs_add_le _ _
    _ < η / 2 + η / 2 := add_lt_add h_diff_le h_vague_diff
    _ = η := add_halves η

end CollarDefiningAndVague

end TauCeti.PDE

end
