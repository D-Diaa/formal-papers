/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.StablePLaplace.Basic

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Local and Global Pohozaev Identities and Energy Identity for `C¹` `p`-Laplace Solutions

Establishes the local Pohozaev identity for `C¹` entire weak solutions of
`-Δ_p u = c |u| ^ (lam - 1) * u` (`2 < p`, `1 ≤ lam`) via dilation difference quotients,
together with the global Pohozaev and energy identities under `L^{λ+1}` and `W^{1,p}`
integrability.

## Main declarations

* `TauCeti.PDE.local_pohozaev_of_isWeakLaneEmdenPLaplaceSolOn`
* `TauCeti.PDE.global_pohozaev_of_integrable`
* `TauCeti.PDE.global_energy_eq_of_integrable`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace

private lemma contOn_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    ContinuousOn (∇ u) Ω := fun _ hx ↦
  ((hu.contDiffAt (hΩ.mem_nhds hx)).gradient_right (m := 0) le_rfl).continuousAt.continuousWithinAt

private lemma integral_inner_id_gradient_mul_eq_univ {N : ℕ} {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, ⟪x, ∇ ψ x⟫_ℝ = -(N : ℝ) * ∫ x, ψ x := by
  have hint_ψ : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hψc
  have hint_coord : ∀ i : Fin N, Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ x i * ∇ ψ x i)
      volume := fun i ↦ by
    refine (((EuclideanSpace.proj i).continuous.mul (((continuous_const (y :=
      EuclideanSpace.single i (1 : ℝ))).inner (hψ.continuous_gradient one_ne_zero)).congr
      fun x ↦ ?_)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hψc.isCompact fun x hx ↦
        by_contra fun hnot ↦ hx (by simp [TauCeti.gradient_of_notMem_tsupport hnot])))
    rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  have hterm : ∀ i : Fin N, ∫ x : EuclideanSpace ℝ (Fin N), x i * ∇ ψ x i = -∫ x, ψ x := by
    intro i; let e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i 1
    let g : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (EuclideanSpace.proj i y) * ψ y
    have hgi : ContDiff ℝ 1 g := (EuclideanSpace.proj i).contDiff.mul hψ
    have hg_supp : HasCompactSupport g := hψc.mul_left
    have hibp := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume)
      hgi hg_supp e
    have hfd : ∀ x : EuclideanSpace ℝ (Fin N), fderiv ℝ g x e = ψ x + x i * ∇ ψ x i := fun x ↦ by
      have h2 := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.mul
        (hψ.differentiable one_ne_zero x).hasFDerivAt
      have hg_eq : g = (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) * ψ := rfl
      rw [hg_eq, h2.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]
      have he_i : e i = 1 := by simp [e]
      have hgr : fderiv ℝ ψ x e = ∇ ψ x i := by
        rw [← inner_gradient_left (f := ψ) (x := x), real_inner_comm]
        dsimp only [e]; rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      change x i * fderiv ℝ ψ x e + ψ x * e i = ψ x + x i * ∇ ψ x i
      rw [he_i, mul_one, hgr, add_comm]
    simp_rw [hfd] at hibp; rw [integral_add hint_ψ (hint_coord i)] at hibp; linarith
  have hsum_eq : (fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪x, ∇ ψ x⟫_ℝ) =
      fun x ↦ ∑ i : Fin N, x i * ∇ ψ x i := funext fun x ↦ by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  rw [hsum_eq, integral_finsetSum _ fun i _ ↦ hint_coord i]; simp [hterm]

private lemma tendsto_integral_dilation_diff {N : ℕ} {f η : EuclideanSpace ℝ (Fin N) → ℝ} (a : ℝ)
    (hf : Integrable f volume) (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ x, ((1 + t) ^ a * η ((1 + t)⁻¹ • x) - η x) * f x) (𝓝[≠] 0)
      (𝓝 (a * (∫ x, η x * f x) - ∫ x, ⟪x, ∇ η x⟫_ℝ * f x)) := by
  obtain ⟨R₀, hR₀⟩ := hηc.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  set R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hη_supp : tsupport η ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨Mη, hMη0, hMη, hMgη⟩ := hη.exists_abs_le_and_norm_gradient_le hηc
  have hrpow_deriv : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ a) a 0 := by
    simpa using (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).rpow_const
      (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0)))
  have hrpow_bd : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t⁻¹ * ((1 + t) ^ a - 1)| ≤ |a| + 1 := by
    have htend := hrpow_deriv.tendsto_slope_zero
    filter_upwards [Metric.tendsto_nhds.mp htend 1 zero_lt_one] with t ht
    have h1 : |t⁻¹ * ((1 + t) ^ a - 1) - a| < 1 := by
      simpa [Real.dist_eq, slope_def_field, smul_eq_mul, div_eq_mul_inv, mul_comm] using ht
    linarith [abs_sub_abs_le_abs_sub (t⁻¹ * ((1 + t) ^ a - 1)) a]
  have hIoo_mem : Ioo (-1 / 2 : ℝ) (1 / 2) ∈ 𝓝[≠] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds (by norm_num))
  have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᵐ x, ‖t⁻¹ * (((1 + t) ^ a * η ((1 + t)⁻¹ • x) - η x) *
      f x)‖ ≤ ((|a| + 1) * Mη + 4 * Mη * R) * ‖f x‖ := by
    filter_upwards [hrpow_bd, hIoo_mem] with t ht_pow ht_Ioo
    refine ae_of_all _ fun x ↦ ?_
    have h1t_pos : (1 / 2 : ℝ) < 1 + t := by linarith [ht_Ioo.1]
    have h1t_lt : 1 + t < 3 / 2 := by linarith [ht_Ioo.2]
    have hdiff_le : |t⁻¹ * (η ((1 + t)⁻¹ • x) - η x)| ≤ 4 * Mη * R := by
      by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)
      · have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ hη.differentiable one_ne_zero z)
          (fun z _ ↦ by rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact hMgη z)
          (mem_univ x) (mem_univ ((1 + t)⁻¹ • x))
        have hstep : (1 + t)⁻¹ • x - x = (-t / (1 + t)) • x := by
          rw [show (1 + t)⁻¹ • x - x = (1 + t)⁻¹ • x - (1 : ℝ) • x by rw [one_smul], ← sub_smul]
          congr 1; field_simp [(by linarith : 1 + t ≠ 0)]; ring
        rw [Real.norm_eq_abs, hstep, norm_smul, Real.norm_eq_abs, abs_div, abs_neg] at hmvt
        have hxR : ‖x‖ ≤ 2 * R := mem_closedBall_zero_iff.mp hx
        have hinv : |t| / |1 + t| ≤ 2 * |t| := by
          rw [abs_of_pos (by linarith : 0 < 1 + t), div_le_iff₀ (by linarith : 0 < 1 + t)]
          calc |t| = |t| * 1 := (mul_one _).symm
            _ ≤ |t| * (2 * (1 + t)) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
            _ = 2 * |t| * (1 + t) := by ring
        have hmvt' : |η ((1 + t)⁻¹ • x) - η x| ≤ 4 * Mη * R * |t| := by
          calc |η ((1 + t)⁻¹ • x) - η x| ≤ Mη * ((|t| / |1 + t|) * ‖x‖) := hmvt
            _ ≤ Mη * ((2 * |t|) * (2 * R)) := by gcongr
            _ = _ := by ring
        rw [abs_mul, abs_inv]
        rcases eq_or_ne t 0 with rfl | ht0
        · simp only [abs_zero, inv_zero, add_zero, inv_one, one_smul, sub_self, mul_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) hMη0) hR.le
        · rw [← div_eq_inv_mul, div_le_iff₀ (abs_pos.mpr ht0)]; linarith
      · have hx2R : 2 * R < ‖x‖ := by simpa [mem_closedBall_zero_iff, not_le] using hx
        have hnot1 : x ∉ tsupport η := fun hm ↦ by
          have := mem_closedBall_zero_iff.mp (hη_supp hm); linarith
        have hnot2 : (1 + t)⁻¹ • x ∉ tsupport η := fun hm ↦ by
          have hle := mem_closedBall_zero_iff.mp (hη_supp hm)
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_eq_div,
            div_le_iff₀ (by linarith)] at hle
          nlinarith
        rw [image_eq_zero_of_notMem_tsupport hnot1, image_eq_zero_of_notMem_tsupport hnot2,
          sub_self, mul_zero, abs_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) hMη0) hR.le
    rw [Real.norm_eq_abs, ← mul_assoc, abs_mul, ← Real.norm_eq_abs (f x)]
    have hsplit : t⁻¹ * ((1 + t) ^ a * η ((1 + t)⁻¹ • x) - η x) =
        (t⁻¹ * ((1 + t) ^ a - 1)) * η ((1 + t)⁻¹ • x) + t⁻¹ * (η ((1 + t)⁻¹ • x) - η x) := by ring
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (f x))
    rw [hsplit]; refine (abs_add_le _ _).trans (add_le_add ?_ hdiff_le)
    rw [abs_mul]; exact mul_le_mul ht_pow (hMη _) (abs_nonneg _) (by positivity)
  have hlim_pt : ∀ x, Tendsto (fun t : ℝ ↦ t⁻¹ * (((1 + t) ^ a * η ((1 + t)⁻¹ • x) - η x) * f x))
      (𝓝[≠] 0) (𝓝 ((a * η x - ⟪x, ∇ η x⟫_ℝ) * f x)) := fun x ↦ by
    have hsm : HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹ • x) (-x) 0 := by
      have h1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).inv
        (by norm_num : (1 : ℝ) + 0 ≠ 0) |>.smul_const x
      simpa using h1
    have hcomp := ((hη.differentiable one_ne_zero ((1 + (0 : ℝ))⁻¹ • x)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hsm)
    have hprod := hrpow_deriv.mul hcomp
    have hd : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ a * η ((1 + t)⁻¹ • x))
        (a * η x - ⟪x, ∇ η x⟫_ℝ) 0 := by
      refine hprod.congr_deriv ?_
      simp only [Function.comp_apply, add_zero, inv_one, one_smul, Real.one_rpow, one_mul, map_neg]
      rw [← inner_gradient_left, real_inner_comm]; ring
    have hslope := hd.tendsto_slope_zero
    have heq : (fun t : ℝ ↦ t⁻¹ * (((1 + t) ^ a * η ((1 + t)⁻¹ • x) - η x) * f x)) =
        fun t ↦ (t⁻¹ * ((1 + t) ^ a * η ((1 + t)⁻¹ • x) - η x)) * f x := funext fun t ↦ by ring
    rw [heq]; exact (hslope.congr fun t ↦ by simp [smul_eq_mul, mul_comm]).mul_const (f x)
  have hev_meas : ∀ᶠ t : ℝ in 𝓝[≠] 0, AEStronglyMeasurable
      (fun x ↦ t⁻¹ * (((1 + t) ^ a * η ((1 + t)⁻¹ • x) - η x) * f x)) volume := by
    filter_upwards [hIoo_mem] with t _
    exact (((continuous_const.mul (hη.continuous.comp (continuous_const_smul (1 + t)⁻¹))).sub
      hη.continuous).aestronglyMeasurable.mul hf.aestronglyMeasurable).const_mul t⁻¹
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun x ↦ ((|a| + 1) * Mη +
      4 * Mη * R) * ‖f x‖) hev_meas hbound (hf.norm.const_mul _) (ae_of_all _ hlim_pt)
  have heq_int : (fun t : ℝ ↦ t⁻¹ * ∫ x, ((1 + t) ^ a * η ((1 + t)⁻¹ • x) - η x) * f x) =
      fun t ↦ ∫ x, t⁻¹ * (((1 + t) ^ a * η ((1 + t)⁻¹ • x) - η x) * f x) :=
    funext fun t ↦ (integral_const_mul _ _).symm
  have hlim_int : ∫ x, (a * η x - ⟪x, ∇ η x⟫_ℝ) * f x =
      a * (∫ x, η x * f x) - ∫ x, ⟪x, ∇ η x⟫_ℝ * f x := by
    have h1 : Integrable (fun x ↦ η x * f x) volume :=
      hf.bdd_mul hη.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ hMη x)
    have h2 : Integrable (fun x ↦ ⟪x, ∇ η x⟫_ℝ * f x) volume := by
      refine hf.bdd_mul (c := R * Mη) ((continuous_id.inner (hη.continuous_gradient
        one_ne_zero)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R
      · exact (abs_real_inner_le_norm x (∇ η x)).trans (mul_le_mul
          (mem_closedBall_zero_iff.mp hx) (hMgη x) (norm_nonneg _) hR.le)
      · have hnot : x ∉ tsupport η := fun hm ↦ hx (hη_supp hm)
        rw [TauCeti.gradient_of_notMem_tsupport hnot, inner_zero_right, norm_zero]
        exact mul_nonneg hR.le hMη0
    have heq_sub : (fun x ↦ (a * η x - ⟪x, ∇ η x⟫_ℝ) * f x) =
        fun x ↦ a * (η x * f x) - ⟪x, ∇ η x⟫_ℝ * f x := funext fun _ ↦ by ring
    rw [heq_sub, integral_sub (h1.const_mul a) h2, integral_const_mul]
  rw [heq_int, ← hlim_int]; exact hdct

private lemma tendsto_integral_u_dilation_diff {N : ℕ} {u H : EuclideanSpace ℝ (Fin N) → ℝ}
    {R : ℝ} (hR : 0 < R) (hu : ContDiffOn ℝ 1 u univ) (hH : Continuous H)
    (hH0 : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) R, H x = 0) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ x, (u ((1 + t) • x) - u x) * H x) (𝓝[≠] 0)
      (𝓝 (∫ x, ⟪x, ∇ u x⟫_ℝ * H x)) := by
  have hu_cont : Continuous u := continuousOn_univ.mp hu.continuousOn
  have hgrad_u : Continuous (∇ u) := continuousOn_univ.mp (contOn_grad isOpen_univ hu)
  obtain ⟨Mu, hMu⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N))
    (2 * R)).exists_bound_of_continuousOn hgrad_u.continuousOn
  have hH_int : Integrable H volume := hH.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      fun x hx ↦ by by_contra hm; exact hx (hH0 x hm))
  have hIoo : Ioo (-1 / 2 : ℝ) (1 / 2) ∈ 𝓝[≠] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds (by norm_num))
  have hbd : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᵐ x,
      ‖t⁻¹ * ((u ((1 + t) • x) - u x) * H x)‖ ≤ (max Mu (0 : ℝ) * R) * ‖H x‖ := by
    filter_upwards [hIoo] with t ht_Ioo
    refine ae_of_all _ fun x ↦ ?_
    by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R
    · have htx2 : (1 + t) • x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R) := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [ht_Ioo.1])]
        nlinarith [ht_Ioo.2, mem_closedBall_zero_iff.mp hx, norm_nonneg x]
      have hmvt := (convex_closedBall (0 : EuclideanSpace ℝ (Fin N))
        (2 * R)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hu.contDiffAt (isOpen_univ.mem_nhds (mem_univ z))).differentiableAt
          one_ne_zero)
        (fun z hz ↦ by
          rw [← TauCeti.norm_gradient_eq_norm_fderiv]
          exact (hMu z hz).trans (le_max_left _ (0 : ℝ)))
        (closedBall_subset_closedBall (by linarith) hx) htx2
      rw [Real.norm_eq_abs, show (1 + t) • x - x = t • x by
          rw [add_smul, one_smul, add_sub_cancel_left], norm_smul, Real.norm_eq_abs] at hmvt
      have hux : |u ((1 + t) • x) - u x| ≤ max Mu (0 : ℝ) * R * |t| := by
        calc |u ((1 + t) • x) - u x| ≤ max Mu (0 : ℝ) * (|t| * ‖x‖) := hmvt
          _ ≤ max Mu (0 : ℝ) * (|t| * R) := by gcongr; exact mem_closedBall_zero_iff.mp hx
          _ = _ := by ring
      rw [Real.norm_eq_abs, ← mul_assoc, abs_mul, ← Real.norm_eq_abs (H x)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (H x))
      rw [abs_mul, abs_inv]
      rcases eq_or_ne t 0 with rfl | ht0
      · simp only [abs_zero, inv_zero, add_zero, one_smul, sub_self, mul_zero]; positivity
      · rw [← div_eq_inv_mul, div_le_iff₀ (abs_pos.mpr ht0)]; linarith
    · simp only [hH0 x hx, mul_zero, norm_zero, le_rfl]
  have hlim_pt : ∀ x, Tendsto (fun t : ℝ ↦ t⁻¹ * ((u ((1 + t) • x) - u x) * H x))
      (𝓝[≠] 0) (𝓝 (⟪x, ∇ u x⟫_ℝ * H x)) := fun x ↦ by
    have hsm : HasDerivAt (fun t : ℝ ↦ (1 + t) • x) x 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).smul_const x
    have hcomp := ((hu.contDiffAt (isOpen_univ.mem_nhds
      (mem_univ ((1 + (0 : ℝ)) • x)))).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hsm
    have hd : HasDerivAt (fun t : ℝ ↦ u ((1 + t) • x)) ⟪x, ∇ u x⟫_ℝ 0 :=
      hcomp.congr_deriv (by rw [add_zero, one_smul, ← inner_gradient_left, real_inner_comm])
    rw [show (fun t : ℝ ↦ t⁻¹ * ((u ((1 + t) • x) - u x) * H x)) =
        fun t ↦ (t⁻¹ * (u ((1 + t) • x) - u x)) * H x from funext fun _ ↦ by ring]
    exact (hd.tendsto_slope_zero.congr fun t ↦ by simp).mul_const (H x)
  have hm : ∀ᶠ t : ℝ in 𝓝[≠] 0, AEStronglyMeasurable
      (fun x ↦ t⁻¹ * ((u ((1 + t) • x) - u x) * H x)) volume :=
    Eventually.of_forall fun t ↦ (((hu_cont.comp (continuous_const_smul (1 + t))).sub
      hu_cont).aestronglyMeasurable.mul hH.aestronglyMeasurable).const_mul t⁻¹
  rw [show (fun t : ℝ ↦ t⁻¹ * ∫ x, (u ((1 + t) • x) - u x) * H x) =
      fun t ↦ ∫ x, t⁻¹ * ((u ((1 + t) • x) - u x) * H x) from
    funext fun t ↦ (integral_const_mul _ _).symm]
  exact tendsto_integral_filter_of_dominated_convergence (fun x ↦ (max Mu (0 : ℝ) * R) * ‖H x‖)
    hm hbd (hH_int.norm.const_mul _) (ae_of_all _ hlim_pt)

private lemma integral_mul_comp_smul_eq {N : ℕ} (η f₁ : EuclideanSpace ℝ (Fin N) → ℝ)
    {s : ℝ} (hs : 0 < s) (a : ℝ) :
    ∫ x, η x * s ^ a * f₁ (s • x) = ∫ y, s ^ (a - (N : ℝ)) * η (s⁻¹ • y) * f₁ y := by
  have heq1 : (fun x ↦ η x * s ^ a * f₁ (s • x)) =
      fun x ↦ s ^ a * (η (s⁻¹ • (s • x)) * f₁ (s • x)) := funext fun x ↦ by
    rw [inv_smul_smul₀ hs.ne']; ring
  rw [heq1, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
    (fun y ↦ η (s⁻¹ • y) * f₁ y) s (hR := hs.le), finrank_euclideanSpace_fin,
    smul_eq_mul, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  rw [← Real.rpow_natCast s N, Real.rpow_sub hs, div_eq_mul_inv]; ring

private lemma dfsvRadialBump_rescaled_tendsto_integral {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : Integrable f volume) :
    Tendsto (fun k : ℕ ↦ ∫ x, f x * dfsvRadialBump (((k : ℝ) + 1)⁻¹ • x)) atTop (𝓝 (∫ x, f x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖) (fun k ↦ ?_)
    hf.norm (fun k ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dfsvRadialBump_nonneg _), ← Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (dfsvRadialBump_le_one _))
    (ae_of_all _ fun x ↦ ?_)
  · have hc : Continuous fun x : EuclideanSpace ℝ (Fin N) ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • x) :=
      (contDiff_dfsvRadialBump (N := N)).continuous.comp (continuous_const_smul (((k : ℝ) + 1)⁻¹))
    exact hf.aestronglyMeasurable.mul hc.aestronglyMeasurable
  have h1 : ∀ᶠ k : ℕ in atTop, dfsvRadialBump (((k : ℝ) + 1)⁻¹ • x) = 1 := by
    filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with k hk
    refine dfsvRadialBump_one_of_norm_le ?_
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk1.le), inv_mul_le_one₀ hk1]
    exact (Nat.le_ceil ‖x‖).trans (by exact_mod_cast hk.trans (Nat.le_succ k))
  simpa using tendsto_const_nhds.congr' (h1.mono fun k hk ↦ by simp [hk])

private lemma dfsvRadialBump_rescaled_norm_mul_gradient_le {N : ℕ} :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin N)),
      ‖x‖ * ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖ ≤ 2 * M := by
  obtain ⟨M, hM0, hgrad⟩ := norm_gradient_dfsvRadialBump_rescaled_le (N := N)
  refine ⟨M, hM0, fun k x ↦ ?_⟩
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  by_cases hx : ‖x‖ ≤ 2 * ((k : ℝ) + 1)
  · calc ‖x‖ * ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖
        ≤ 2 * ((k : ℝ) + 1) * (((k : ℝ) + 1)⁻¹ * M) :=
          mul_le_mul hx (hgrad hk1 x) (norm_nonneg _) (by positivity)
      _ = 2 * M := by field_simp [hk1.ne']
  · obtain ⟨_, _, hsupp⟩ := dfsvRadialBump_rescaled_props (N := N) hk1
    have hnot : x ∉ tsupport (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) := fun hm ↦
      hx (mem_closedBall_zero_iff.mp (hsupp hm))
    rw [TauCeti.gradient_of_notMem_tsupport hnot, norm_zero, mul_zero]; positivity

private lemma dfsvRadialBump_rescaled_gradient_eventually_zero {N : ℕ}
    (x : EuclideanSpace ℝ (Fin N)) : ∀ᶠ k : ℕ in atTop,
      ∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x = 0 := by
  filter_upwards [eventually_ge_atTop (⌈‖x‖⌉₊ + 1)] with k hk
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hball : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) ((k : ℝ) + 1) := by
    rw [mem_ball_zero_iff]
    have hk_ge : (⌈‖x‖⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [Nat.le_ceil ‖x‖]
  have hev : (fun y : EuclideanSpace ℝ (Fin N) ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) =ᶠ[𝓝 x]
      fun _ ↦ 1 := Filter.eventually_of_mem (isOpen_ball.mem_nhds hball) fun y hy ↦
    dfsvRadialBump_one_of_norm_le <| by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk1.le), inv_mul_le_one₀ hk1]
      exact (mem_ball_zero_iff.mp hy).le
  apply (InnerProductSpace.toDual ℝ _).injective
  rw [toDual_gradient, hev.fderiv_eq]; simp

/-- Local Pohozaev identity for `C¹` entire weak solutions of `-Δ_p u = c |u|^(lam - 1) u`. -/
theorem local_pohozaev_of_isWeakLaneEmdenPLaplaceSolOn {N : ℕ} {p lam c : ℝ}
    (hp : 2 < p) (hlam : 1 ≤ lam) {u η : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsWeakLaneEmdenPLaplaceSolOn p lam c univ u) (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) (hη0 : ∀ x, 0 ≤ η x) :
    ((p - (N : ℝ)) / p) * (∫ x, ‖∇ u x‖ ^ p * η x) +
        ((N : ℝ) * c / (lam + 1)) * (∫ x, |u x| ^ (lam + 1) * η x) =
      p⁻¹ * (∫ x, ‖∇ u x‖ ^ p * ⟪x, ∇ η x⟫_ℝ) -
        (∫ x, ⟪x, ∇ u x⟫_ℝ * ⟪pLaplaceVec p (∇ u x), ∇ η x⟫_ℝ) -
        (c / (lam + 1)) * (∫ x, |u x| ^ (lam + 1) * ⟪x, ∇ η x⟫_ℝ) := by
  have hp1 : 1 < p := one_lt_two.trans hp; have hlam0 : 0 < lam := by linarith
  obtain ⟨hu_cd, hu_eq⟩ := (isWeakLaneEmdenPLaplaceSolOn_iff _ _ _ _ _).mp hu
  obtain ⟨R₀, hR₀⟩ := hηc.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  set R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hη_supp : tsupport η ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hgrad_u_cont : Continuous (∇ u) := continuousOn_univ.mp (contOn_grad isOpen_univ hu_cd)
  have hu_cont : Continuous u := continuousOn_univ.mp hu_cd.continuousOn
  set f₁ : EuclideanSpace ℝ (Fin N) → ℝ :=
    (closedBall 0 (2 * R)).indicator fun y ↦ ‖∇ u y‖ ^ p
  have hf₁_int : Integrable f₁ volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      ((hgrad_u_cont.norm.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * R)))
  obtain ⟨Mη, _, hMη, _⟩ := hη.exists_abs_le_and_norm_gradient_le hηc
  have hineq : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) \ {(0 : ℝ)},
      p⁻¹ * (∫ x, ((1 + t) ^ (p - (N : ℝ)) * η ((1 + t)⁻¹ • x) - η x) * f₁ x) +
        (∫ x, (u ((1 + t) • x) - u x) * ⟪pLaplaceVec p (∇ u x), ∇ η x⟫_ℝ) ≥
      ∫ x, (u ((1 + t) • x) - u x) * (η x * (c * |u x| ^ (lam - 1) * u x)) := by
    intro t ⟨ht_Ioo, _⟩
    have h1t_pos : 0 < 1 + t := by linarith [ht_Ioo.1]
    let u_dil : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u ((1 + t) • x)
    have hu_dil_cd : ContDiff ℝ 1 u_dil :=
      (contDiffOn_univ.mp hu_cd).comp (contDiff_id.const_smul (1 + t))
    have hweak := hu_eq (fun x ↦ η x * (u_dil x - u x))
      (hη.mul (hu_dil_cd.sub (contDiffOn_univ.mp hu_cd))) hηc.mul_right (subset_univ _)
    have hgrad_ψ : ∀ x, ∇ (fun y ↦ η y * (u_dil y - u y)) x =
        η x • ((1 + t) • ∇ u ((1 + t) • x) - ∇ u x) + (u_dil x - u x) • ∇ η x := fun x ↦ by
      have hfd_dil : HasFDerivAt u_dil ((1 + t) • fderiv ℝ u ((1 + t) • x)) x := by
        have hc := ((hu_cd.contDiffAt (isOpen_univ.mem_nhds
          (mem_univ ((1 + t) • x)))).differentiableAt one_ne_zero).hasFDerivAt.comp x
          ((hasFDerivAt_id x).const_smul (1 + t))
        change HasFDerivAt u_dil _ x at hc; convert hc using 1; ext v; simp
      have hfd_u := ((hu_cd.contDiffAt (isOpen_univ.mem_nhds (mem_univ x))).differentiableAt
        one_ne_zero).hasFDerivAt
      have hmul := (hη.differentiable one_ne_zero x).hasFDerivAt.mul (hfd_dil.sub hfd_u)
      apply (InnerProductSpace.toDual ℝ _).injective; rw [toDual_gradient]
      change fderiv ℝ (η * (u_dil - u)) x = _; rw [hmul.fderiv]; ext v
      simp [toDual_gradient, smul_eq_mul, sub_eq_add_neg]
    have hpt_le : ∀ x, η x * ⟪pLaplaceVec p (∇ u x), (1 + t) • ∇ u ((1 + t) • x) - ∇ u x⟫_ℝ ≤
        p⁻¹ * (η x * (1 + t) ^ p * f₁ ((1 + t) • x) - η x * f₁ x) := fun x ↦ by
      by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R
      · have htx : (1 + t) • x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R) := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg h1t_pos.le]
          nlinarith [ht_Ioo.2, mem_closedBall_zero_iff.mp hx]
        have hf1_x : f₁ x = ‖∇ u x‖ ^ p :=
          indicator_of_mem (closedBall_subset_closedBall (by linarith) hx) _
        have hf1_tx : f₁ ((1 + t) • x) = ‖∇ u ((1 + t) • x)‖ ^ p := indicator_of_mem htx _
        have hconv := rpow_div_add_inner_pLaplaceVec_le hp1 (∇ u x) ((1 + t) • ∇ u ((1 + t) • x))
        rw [norm_smul, Real.norm_of_nonneg h1t_pos.le, Real.mul_rpow h1t_pos.le (norm_nonneg _)]
          at hconv
        have hmul := mul_le_mul_of_nonneg_left (show ⟪pLaplaceVec p (∇ u x),
            (1 + t) • ∇ u ((1 + t) • x) - ∇ u x⟫_ℝ ≤
            p⁻¹ * ((1 + t) ^ p * ‖∇ u ((1 + t) • x)‖ ^ p - ‖∇ u x‖ ^ p) by
          rw [div_eq_inv_mul, div_eq_inv_mul] at hconv; linarith) (hη0 x)
        rw [hf1_x, hf1_tx]; linarith
      · have hnot : x ∉ tsupport η := fun hm ↦ hx (hη_supp hm)
        simp [image_eq_zero_of_notMem_tsupport hnot]
    have hdil_eq := integral_mul_comp_smul_eq η f₁ h1t_pos p
    have hint_A : Integrable (fun x ↦ η x * ⟪pLaplaceVec p (∇ u x),
        (1 + t) • ∇ u ((1 + t) • x) - ∇ u x⟫_ℝ) volume :=
      (hη.continuous.mul (((continuous_pLaplaceVec hp1).comp hgrad_u_cont).inner
        (((continuous_const_smul (1 + t)).comp (hgrad_u_cont.comp
          (continuous_const_smul (1 + t)))).sub hgrad_u_cont))).integrable_of_hasCompactSupport
        hηc.mul_right
    have hint_B : Integrable (fun x ↦ (u_dil x - u x) * ⟪pLaplaceVec p (∇ u x), ∇ η x⟫_ℝ)
        volume := ((hu_dil_cd.continuous.sub hu_cont).mul (((continuous_pLaplaceVec hp1).comp
      hgrad_u_cont).inner (hη.continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hηc.isCompact fun x hx ↦
        by_contra fun hnot ↦ hx (by
          dsimp only [Pi.mul_apply, Function.comp_apply]
          rw [TauCeti.gradient_of_notMem_tsupport hnot, inner_zero_right, mul_zero]))
    have hint_f1_tx : Integrable (fun x ↦ η x * (1 + t) ^ p * f₁ ((1 + t) • x)) volume := by
      have heq_cs : (fun x ↦ η x * (1 + t) ^ p * f₁ ((1 + t) • x)) =
          fun x ↦ η x * (1 + t) ^ p * ‖∇ u ((1 + t) • x)‖ ^ p := funext fun x ↦ by
        by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R
        · have htx : (1 + t) • x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R) := by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg h1t_pos.le]
            nlinarith [ht_Ioo.2, mem_closedBall_zero_iff.mp hx]
          dsimp only [f₁]; rw [indicator_of_mem htx]
        · have hnot : x ∉ tsupport η := fun hm ↦ hx (hη_supp hm)
          simp [image_eq_zero_of_notMem_tsupport hnot]
      rw [heq_cs]
      exact ((hη.continuous.mul_const _).mul ((hgrad_u_cont.comp
        (continuous_const_smul (1 + t))).norm.rpow_const fun _ ↦ Or.inr
        (by linarith))).integrable_of_hasCompactSupport (hηc.mul_right.mul_right)
    have hint_f1_x : Integrable (fun x ↦ η x * f₁ x) volume := by
      have heq_cs : (fun x ↦ η x * f₁ x) = fun x ↦ η x * ‖∇ u x‖ ^ p := funext fun x ↦ by
        by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R
        · dsimp only [f₁]; rw [indicator_of_mem (closedBall_subset_closedBall (by linarith) hx)]
        · have hnot : x ∉ tsupport η := fun hm ↦ hx (hη_supp hm)
          simp [image_eq_zero_of_notMem_tsupport hnot]
      rw [heq_cs]
      exact (hη.continuous.mul (hgrad_u_cont.norm.rpow_const fun _ ↦ Or.inr
        (by linarith))).integrable_of_hasCompactSupport hηc.mul_right
    have hweak' : (∫ x, η x * ⟪pLaplaceVec p (∇ u x), (1 + t) • ∇ u ((1 + t) • x) - ∇ u x⟫_ℝ) +
        ∫ x, (u_dil x - u x) * ⟪pLaplaceVec p (∇ u x), ∇ η x⟫_ℝ =
        ∫ x, (u_dil x - u x) * (η x * (c * |u x| ^ (lam - 1) * u x)) := by
      rw [setIntegral_univ, setIntegral_univ] at hweak
      rw [← integral_add hint_A hint_B]
      refine Eq.trans ?_ (hweak.trans (integral_congr_ae (ae_of_all _ fun x ↦ by ring)))
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [hgrad_ψ x, inner_add_right, inner_smul_right, inner_smul_right]
    have hpt_int := integral_mono hint_A (((hint_f1_tx.sub hint_f1_x).const_mul p⁻¹).congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [Pi.sub_apply])) hpt_le
    rw [integral_const_mul, integral_sub hint_f1_tx hint_f1_x, hdil_eq, ← integral_sub] at hpt_int
    · have hsub_eq : ∫ y, ((1 + t) ^ (p - (N : ℝ)) * η ((1 + t)⁻¹ • y) * f₁ y - η y * f₁ y) =
          ∫ x, ((1 + t) ^ (p - (N : ℝ)) * η ((1 + t)⁻¹ • x) - η x) * f₁ x :=
        integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
      rw [hsub_eq] at hpt_int; linarith
    · exact hf₁_int.bdd_mul ((continuous_const.mul (hη.continuous.comp
        (continuous_const_smul (1 + t)⁻¹))).aestronglyMeasurable)
        (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg h1t_pos.le _)]
          exact mul_le_mul_of_nonneg_left (hMη _) (Real.rpow_nonneg h1t_pos.le _))
    · exact hf₁_int.bdd_mul hη.continuous.aestronglyMeasurable (ae_of_all _ fun y ↦ hMη y)
  have hL1 := (tendsto_integral_dilation_diff (p - (N : ℝ)) hf₁_int hη hηc).const_mul p⁻¹
  have hf1_eta : ∫ x, η x * f₁ x = ∫ x, ‖∇ u x‖ ^ p * η x :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R
      · dsimp only [f₁]; rw [indicator_of_mem (closedBall_subset_closedBall (by linarith) hx)]; ring
      · have hnot : x ∉ tsupport η := fun hm ↦ hx (hη_supp hm)
        simp [image_eq_zero_of_notMem_tsupport hnot])
  have hf1_grad : ∫ x, ⟪x, ∇ η x⟫_ℝ * f₁ x = ∫ x, ‖∇ u x‖ ^ p * ⟪x, ∇ η x⟫_ℝ :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R
      · dsimp only [f₁]; rw [indicator_of_mem (closedBall_subset_closedBall (by linarith) hx)]; ring
      · have hnot : x ∉ tsupport η := fun hm ↦ hx (hη_supp hm)
        simp [TauCeti.gradient_of_notMem_tsupport hnot])
  have hL2 := tendsto_integral_u_dilation_diff hR hu_cd
    (H := fun x ↦ ⟪pLaplaceVec p (∇ u x), ∇ η x⟫_ℝ)
    (((continuous_pLaplaceVec hp1).comp hgrad_u_cont).inner (hη.continuous_gradient one_ne_zero))
    fun x hx ↦ by
      have hnot : x ∉ tsupport η := fun hm ↦ hx (hη_supp hm)
      rw [TauCeti.gradient_of_notMem_tsupport hnot, inner_zero_right]
  have hR_lim := tendsto_integral_u_dilation_diff hR hu_cd
    (H := fun x ↦ η x * (c * |u x| ^ (lam - 1) * u x))
    ((hη.continuous.mul (((continuous_abs_rpow_mul hlam0).comp hu_cont).const_mul c)).congr
      fun _ ↦ by dsimp; ring)
    fun x hx ↦ by
      have hnot : x ∉ tsupport η := fun hm ↦ hx (hη_supp hm)
      simp [image_eq_zero_of_notMem_tsupport hnot]
  have hR_ibp : ∫ x, ⟪x, ∇ u x⟫_ℝ * (η x * (c * |u x| ^ (lam - 1) * u x)) =
      -((N : ℝ) * c / (lam + 1)) * (∫ x, |u x| ^ (lam + 1) * η x) -
        (c / (lam + 1)) * (∫ x, |u x| ^ (lam + 1) * ⟪x, ∇ η x⟫_ℝ) := by
    let F : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ |u x| ^ (lam + 1)
    have hF_fd : ∀ x, HasFDerivAt F (((lam + 1) * (|u x| ^ (lam - 1) * u x)) • fderiv ℝ u x) x :=
      fun x ↦ (abs_rpow_succ_hasDerivAt hlam0 (u x)).comp_hasFDerivAt x
        ((hu_cd.contDiffAt (isOpen_univ.mem_nhds (mem_univ x))).differentiableAt
          one_ne_zero).hasFDerivAt
    have hF_cd : ContDiff ℝ 1 F := contDiff_one_iff_hasFDerivAt.mpr
      ⟨_, (((continuous_abs_rpow_mul hlam0).comp hu_cont).const_mul (lam + 1)).smul
        ((contDiffOn_univ.mp hu_cd).continuous_fderiv one_ne_zero), hF_fd⟩
    have hψ_ibp := integral_inner_id_gradient_mul_eq_univ (hF_cd.mul hη) hηc.mul_left
    have hgrad_w : ∀ x, ∇ (fun y ↦ F y * η y) x =
        ((lam + 1) * (|u x| ^ (lam - 1) * u x) * η x) • ∇ u x + F x • ∇ η x := fun x ↦ by
      have hmul := (hF_fd x).mul (hη.differentiable one_ne_zero x).hasFDerivAt
      apply (InnerProductSpace.toDual ℝ _).injective; rw [toDual_gradient]
      change fderiv ℝ (F * η) x = _; rw [hmul.fderiv]; ext v
      simp [toDual_gradient, smul_eq_mul]; ring
    have hint1 : Integrable (fun x ↦ ((lam + 1) * (|u x| ^ (lam - 1) * u x) * η x) *
        ⟪x, ∇ u x⟫_ℝ) volume := by
      have hc1 : Continuous fun x ↦ ((lam + 1) * (|u x| ^ (lam - 1) * u x) * η x) *
          ⟪x, ∇ u x⟫_ℝ :=
        (((((continuous_abs_rpow_mul hlam0).comp hu_cont).const_mul (lam + 1)).mul
          hη.continuous).mul (continuous_id.inner hgrad_u_cont))
      exact hc1.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hηc.isCompact fun x hx ↦
          by_contra fun hnot ↦ hx (by
            dsimp only [Function.mem_support, ne_eq]
            rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, zero_mul]))
    have hint2 : Integrable (fun x ↦ F x * ⟪x, ∇ η x⟫_ℝ) volume :=
      (hF_cd.continuous.mul (continuous_id.inner (hη.continuous_gradient
        one_ne_zero))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hηc.isCompact fun x hx ↦
          by_contra fun hnot ↦ hx (by
            dsimp only [Pi.mul_apply, id_eq]
            rw [TauCeti.gradient_of_notMem_tsupport hnot, inner_zero_right, mul_zero]))
    have hsplit : ∫ x, ⟪x, ∇ (fun y ↦ F y * η y) x⟫_ℝ =
        (lam + 1) * (∫ x, ⟪x, ∇ u x⟫_ℝ * (η x * (|u x| ^ (lam - 1) * u x))) +
        ∫ x, F x * ⟪x, ∇ η x⟫_ℝ := by
      simp_rw [hgrad_w, inner_add_right, inner_smul_right]
      rw [integral_add hint1 hint2, ← integral_const_mul]
      congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [hsplit] at hψ_ibp
    have hlam1_ne : lam + 1 ≠ 0 := by linarith
    have hmul_c : ∫ x, ⟪x, ∇ u x⟫_ℝ * (η x * (c * |u x| ^ (lam - 1) * u x)) =
        c * ∫ x, ⟪x, ∇ u x⟫_ℝ * (η x * (|u x| ^ (lam - 1) * u x)) := by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    rw [hmul_c]
    have hsolve : ∫ x, ⟪x, ∇ u x⟫_ℝ * (η x * (|u x| ^ (lam - 1) * u x)) =
        (-(N : ℝ) * (∫ x, F x * η x) - (∫ x, F x * ⟪x, ∇ η x⟫_ℝ)) / (lam + 1) := by
      rw [eq_div_iff hlam1_ne]; linarith
    rw [hsolve]; ring
  have hLHS_tend : Tendsto (fun t : ℝ ↦
      p⁻¹ * (t⁻¹ * (∫ x, ((1 + t) ^ (p - (N : ℝ)) * η ((1 + t)⁻¹ • x) - η x) * f₁ x)) +
      (t⁻¹ * (∫ x, (u ((1 + t) • x) - u x) * ⟪pLaplaceVec p (∇ u x), ∇ η x⟫_ℝ)) -
      t⁻¹ * (∫ x, (u ((1 + t) • x) - u x) * (η x * (c * |u x| ^ (lam - 1) * u x)))) (𝓝[≠] 0)
      (𝓝 (p⁻¹ * ((p - (N : ℝ)) * (∫ x, ‖∇ u x‖ ^ p * η x) -
          (∫ x, ‖∇ u x‖ ^ p * ⟪x, ∇ η x⟫_ℝ)) +
        (∫ x, ⟪x, ∇ u x⟫_ℝ * ⟪pLaplaceVec p (∇ u x), ∇ η x⟫_ℝ) -
        (-((N : ℝ) * c / (lam + 1)) * (∫ x, |u x| ^ (lam + 1) * η x) -
          (c / (lam + 1)) * (∫ x, |u x| ^ (lam + 1) * ⟪x, ∇ η x⟫_ℝ)))) := by
    rw [← hf1_eta, ← hf1_grad, ← hR_ibp]
    exact (hL1.add hL2).sub hR_lim
  have hge0 : 0 ≤ p⁻¹ * ((p - (N : ℝ)) * (∫ x, ‖∇ u x‖ ^ p * η x) -
      (∫ x, ‖∇ u x‖ ^ p * ⟪x, ∇ η x⟫_ℝ)) +
      (∫ x, ⟪x, ∇ u x⟫_ℝ * ⟪pLaplaceVec p (∇ u x), ∇ η x⟫_ℝ) -
      (-((N : ℝ) * c / (lam + 1)) * (∫ x, |u x| ^ (lam + 1) * η x) -
        (c / (lam + 1)) * (∫ x, |u x| ^ (lam + 1) * ⟪x, ∇ η x⟫_ℝ)) := by
    refine ge_of_tendsto (hLHS_tend.mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have h := hineq t ⟨⟨by linarith [ht.1], ht.2⟩, ne_of_gt ht.1⟩
    have hpos : 0 < t⁻¹ := inv_pos.mpr ht.1
    have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mpr h) hpos.le
    linarith
  have hle0 : p⁻¹ * ((p - (N : ℝ)) * (∫ x, ‖∇ u x‖ ^ p * η x) -
      (∫ x, ‖∇ u x‖ ^ p * ⟪x, ∇ η x⟫_ℝ)) +
      (∫ x, ⟪x, ∇ u x⟫_ℝ * ⟪pLaplaceVec p (∇ u x), ∇ η x⟫_ℝ) -
      (-((N : ℝ) * c / (lam + 1)) * (∫ x, |u x| ^ (lam + 1) * η x) -
        (c / (lam + 1)) * (∫ x, |u x| ^ (lam + 1) * ⟪x, ∇ η x⟫_ℝ)) ≤ 0 := by
    refine le_of_tendsto (hLHS_tend.mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt (mem_Iio.mp ht))) ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 / 2 : ℝ) < 0)] with t ht
    have h := hineq t ⟨⟨ht.1, by linarith [ht.2]⟩, ne_of_lt ht.2⟩
    have hneg : t⁻¹ < 0 := inv_lt_zero.mpr ht.2
    have hmul := mul_le_mul_of_nonpos_left (sub_nonneg.mpr h) hneg.le
    linarith
  have h0 := le_antisymm hle0 hge0
  rw [mul_sub, show p⁻¹ * ((p - (N : ℝ)) * ∫ x, ‖∇ u x‖ ^ p * η x) =
      ((p - (N : ℝ)) / p) * (∫ x, ‖∇ u x‖ ^ p * η x) by ring] at h0
  linarith

/-- Global Pohozaev identity under `L^{lam+1}` and `W^{1,p}` integrability. -/
theorem global_pohozaev_of_integrable {N : ℕ} {p lam c : ℝ} (hp : 2 < p) (hlam : 1 ≤ lam)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsWeakLaneEmdenPLaplaceSolOn p lam c univ u)
    (hint_u : Integrable (fun x ↦ |u x| ^ (lam + 1)) volume)
    (hint_g : Integrable (fun x ↦ ‖∇ u x‖ ^ p) volume) :
    ((p - (N : ℝ)) / p) * (∫ x, ‖∇ u x‖ ^ p) +
      ((N : ℝ) * c / (lam + 1)) * (∫ x, |u x| ^ (lam + 1)) = 0 := by
  obtain ⟨M, _, hgrad_bd⟩ := dfsvRadialBump_rescaled_norm_mul_gradient_le (N := N)
  have h1 : Tendsto (fun k : ℕ ↦ ((p - (N : ℝ)) / p) * (∫ x, ‖∇ u x‖ ^ p *
      dfsvRadialBump (((k : ℝ) + 1)⁻¹ • x)) + ((N : ℝ) * c / (lam + 1)) *
      (∫ x, |u x| ^ (lam + 1) * dfsvRadialBump (((k : ℝ) + 1)⁻¹ • x))) atTop
      (𝓝 (((p - (N : ℝ)) / p) * (∫ x, ‖∇ u x‖ ^ p) +
        ((N : ℝ) * c / (lam + 1)) * (∫ x, |u x| ^ (lam + 1)))) :=
    ((dfsvRadialBump_rescaled_tendsto_integral hint_g).const_mul _).add
      ((dfsvRadialBump_rescaled_tendsto_integral hint_u).const_mul _)
  have hp1 : 1 < p := one_lt_two.trans hp
  have hzero_1 : ∀ {F : EuclideanSpace ℝ (Fin N) → ℝ}, Integrable F volume →
      Tendsto (fun k : ℕ ↦ ∫ x, F x * ⟪x, ∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x⟫_ℝ)
        atTop (𝓝 0) := fun {F} hF ↦ by
    rw [← integral_zero (α := EuclideanSpace ℝ (Fin N)) (G := ℝ) (μ := volume)]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 * M) * ‖F x‖) (fun k ↦ by
      obtain ⟨hcd, _, _⟩ := dfsvRadialBump_rescaled_props (N := N) (by positivity : 0 < (k : ℝ) + 1)
      exact hF.aestronglyMeasurable.mul
        ((continuous_id.inner (hcd.continuous_gradient one_ne_zero)).aestronglyMeasurable))
      (hF.norm.const_mul _) (fun k ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (F x), mul_comm (2 * M)]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (hgrad_bd k x))
          (norm_nonneg _))
      (ae_of_all _ fun x ↦ tendsto_const_nhds.congr'
        ((dfsvRadialBump_rescaled_gradient_eventually_zero x).mono fun k hk ↦ by
          change 0 = F x * ⟪x, ∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x⟫_ℝ
          rw [hk, inner_zero_right, mul_zero]))
  have hzero_2 : Tendsto (fun k : ℕ ↦ ∫ x, ⟪x, ∇ u x⟫_ℝ * ⟪pLaplaceVec p (∇ u x),
      ∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x⟫_ℝ) atTop (𝓝 0) := by
    rw [← integral_zero (α := EuclideanSpace ℝ (Fin N)) (G := ℝ) (μ := volume)]
    have hgrad_u_cont := continuousOn_univ.mp
      (contOn_grad isOpen_univ ((isWeakLaneEmdenPLaplaceSolOn_iff _ _ _ _ _).mp hu).1)
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 * M) * ‖∇ u x‖ ^ p) (fun k ↦ by
      obtain ⟨hcd, _, _⟩ := dfsvRadialBump_rescaled_props (N := N) (by positivity : 0 < (k : ℝ) + 1)
      exact ((continuous_id.inner hgrad_u_cont).mul (((continuous_pLaplaceVec hp1).comp
        hgrad_u_cont).inner (hcd.continuous_gradient one_ne_zero))).aestronglyMeasurable)
      (hint_g.const_mul _) (fun k ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |⟪x, ∇ u x⟫_ℝ| ≤ ‖x‖ * ‖∇ u x‖ := abs_real_inner_le_norm _ _
        have h2 : |⟪pLaplaceVec p (∇ u x), ∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x⟫_ℝ| ≤
            ‖∇ u x‖ ^ (p - 1) * ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖ :=
          abs_inner_pLaplaceVec_le hp1 _ _
        have hp_split : ‖∇ u x‖ * ‖∇ u x‖ ^ (p - 1) = ‖∇ u x‖ ^ p := by
          rcases eq_or_ne (∇ u x) 0 with h0 | h0
          · simp [h0, Real.zero_rpow (by linarith : p ≠ 0)]
          · rw [mul_comm, ← Real.rpow_add_one (norm_pos_iff.mpr h0).ne', sub_add_cancel]
        calc |⟪x, ∇ u x⟫_ℝ| * |⟪pLaplaceVec p (∇ u x),
              ∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x⟫_ℝ|
            ≤ (‖x‖ * ‖∇ u x‖) * (‖∇ u x‖ ^ (p - 1) *
                ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = (‖x‖ * ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖) *
                (‖∇ u x‖ * ‖∇ u x‖ ^ (p - 1)) := by ring
          _ ≤ (2 * M) * ‖∇ u x‖ ^ p := by
              rw [hp_split]; exact mul_le_mul_of_nonneg_right (hgrad_bd k x) (by positivity))
      (ae_of_all _ fun x ↦ tendsto_const_nhds.congr'
        ((dfsvRadialBump_rescaled_gradient_eventually_zero x).mono fun k hk ↦ by
          change 0 = ⟪x, ∇ u x⟫_ℝ * ⟪pLaplaceVec p (∇ u x),
            ∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x⟫_ℝ
          rw [hk, inner_zero_right, mul_zero]))
  have h2 : Tendsto (fun k : ℕ ↦ p⁻¹ * (∫ x, ‖∇ u x‖ ^ p *
        ⟪x, ∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x⟫_ℝ) -
      (∫ x, ⟪x, ∇ u x⟫_ℝ * ⟪pLaplaceVec p (∇ u x),
        ∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x⟫_ℝ) -
      (c / (lam + 1)) * (∫ x, |u x| ^ (lam + 1) *
        ⟪x, ∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x⟫_ℝ)) atTop (𝓝 0) := by
    simpa using (((hzero_1 hint_g).const_mul p⁻¹).sub hzero_2).sub
      ((hzero_1 hint_u).const_mul (c / (lam + 1)))
  have heq_k : ∀ k : ℕ, ((p - (N : ℝ)) / p) * (∫ x, ‖∇ u x‖ ^ p *
        dfsvRadialBump (((k : ℝ) + 1)⁻¹ • x)) + ((N : ℝ) * c / (lam + 1)) *
        (∫ x, |u x| ^ (lam + 1) * dfsvRadialBump (((k : ℝ) + 1)⁻¹ • x)) =
      p⁻¹ * (∫ x, ‖∇ u x‖ ^ p * ⟪x, ∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x⟫_ℝ) -
        (∫ x, ⟪x, ∇ u x⟫_ℝ * ⟪pLaplaceVec p (∇ u x),
          ∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x⟫_ℝ) -
        (c / (lam + 1)) * (∫ x, |u x| ^ (lam + 1) *
          ⟪x, ∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x⟫_ℝ) := fun k ↦ by
    obtain ⟨hcd, hc, _⟩ := dfsvRadialBump_rescaled_props (N := N) (by positivity : 0 < (k : ℝ) + 1)
    exact local_pohozaev_of_isWeakLaneEmdenPLaplaceSolOn hp hlam hu hcd hc
      fun _ ↦ dfsvRadialBump_nonneg _
  exact tendsto_nhds_unique (h1.congr heq_k) h2

/-- Global energy identity `∫ ‖∇ u‖^p = c ∫ |u|^(lam+1)` under integrability and `N < q`. -/
theorem global_energy_eq_of_integrable {N : ℕ} {p lam c : ℝ} (hp : 2 < p) (hlam : p - 1 < lam)
    (hN_lt : (N : ℝ) < p * (lam + 1) / (lam + 1 - p)) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsWeakLaneEmdenPLaplaceSolOn p lam c univ u)
    (hint_u : Integrable (fun x ↦ |u x| ^ (lam + 1)) volume)
    (hint_g : Integrable (fun x ↦ ‖∇ u x‖ ^ p) volume) :
    ∫ x, ‖∇ u x‖ ^ p = c * ∫ x, |u x| ^ (lam + 1) := by
  have hp1 : 1 < p := one_lt_two.trans hp
  have hden : 0 < lam + 1 - p := by linarith
  have hplam : p < lam + 1 := by linarith
  set q := p * (lam + 1) / (lam + 1 - p)
  have hq_pos : 0 < q := div_pos (mul_pos (by linarith) (by linarith)) hden
  obtain ⟨C_b, _, hgrad_int⟩ := integral_norm_gradient_dfsvRadialBump_rescaled_le (N := N) hq_pos
  obtain ⟨hu_cd, hu_eq⟩ := (isWeakLaneEmdenPLaplaceSolOn_iff _ _ _ _ _).mp hu
  have hu_cont : Continuous u := continuousOn_univ.mp hu_cd.continuousOn
  have hgrad_u_cont := continuousOn_univ.mp (contOn_grad isOpen_univ hu_cd)
  have heq_k : ∀ k : ℕ, (∫ x, ‖∇ u x‖ ^ p * dfsvRadialBump (((k : ℝ) + 1)⁻¹ • x)) +
      (∫ x, u x * ⟪pLaplaceVec p (∇ u x), ∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x⟫_ℝ) =
      c * ∫ x, |u x| ^ (lam + 1) * dfsvRadialBump (((k : ℝ) + 1)⁻¹ • x) := fun k ↦ by
    obtain ⟨hcd, hcs, _⟩ := dfsvRadialBump_rescaled_props (N := N) (by positivity : 0 < (k : ℝ) + 1)
    let η : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)
    have hweak := hu_eq (fun y ↦ u y * η y) ((contDiffOn_univ.mp hu_cd).mul hcd) hcs.mul_left
      (subset_univ _)
    have hgrad_uη : ∀ x, ∇ (fun y ↦ u y * η y) x = η x • ∇ u x + u x • ∇ η x := fun x ↦ by
      have hmul := ((hu_cd.contDiffAt (isOpen_univ.mem_nhds (mem_univ x))).differentiableAt
        one_ne_zero).hasFDerivAt.mul (hcd.differentiable one_ne_zero x).hasFDerivAt
      apply (InnerProductSpace.toDual ℝ _).injective; rw [toDual_gradient]
      change fderiv ℝ (u * η) x = _; rw [hmul.fderiv]; ext v
      simp [toDual_gradient, smul_eq_mul]; ring
    have hint1 : Integrable (fun x ↦ ‖∇ u x‖ ^ p * η x) volume :=
      (hint_g.bdd_mul hcd.continuous.aestronglyMeasurable (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (dfsvRadialBump_nonneg _)]
        exact dfsvRadialBump_le_one _)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
    have hint2 : Integrable (fun x ↦ u x * ⟪pLaplaceVec p (∇ u x), ∇ η x⟫_ℝ) volume :=
      (hu_cont.mul (((continuous_pLaplaceVec hp1).comp hgrad_u_cont).inner
        (hcd.continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx ↦
          by_contra fun hnot ↦ hx (by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [TauCeti.gradient_of_notMem_tsupport hnot, inner_zero_right, mul_zero]))
    rw [setIntegral_univ, setIntegral_univ] at hweak
    have hL : ∫ x, ⟪pLaplaceVec p (∇ u x), ∇ (fun y ↦ u y * η y) x⟫_ℝ =
        (∫ x, ‖∇ u x‖ ^ p * η x) + ∫ x, u x * ⟪pLaplaceVec p (∇ u x), ∇ η x⟫_ℝ := by
      simp_rw [hgrad_uη, inner_add_right, inner_smul_right, inner_pLaplaceVec_self hp1,
        mul_comm (η _)]
      exact integral_add hint1 hint2
    rw [hL] at hweak; rw [hweak, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hpow : (|u x| ^ (lam - 1) * u x) * u x = |u x| ^ (lam + 1) := by
      rcases eq_or_ne (u x) 0 with hx0 | h0
      · simp [hx0, Real.zero_rpow (by linarith : lam + 1 ≠ 0)]
      · calc (|u x| ^ (lam - 1) * u x) * u x = |u x| ^ (lam - 1) * |u x| ^ 2 := by
              rw [sq_abs]; ring
          _ = |u x| ^ (lam - 1) * |u x| ^ (2 : ℝ) := by rw [Real.rpow_two]
          _ = |u x| ^ (lam + 1) := by rw [← Real.rpow_add (abs_pos.mpr h0)]; congr 1; ring
    calc c * |u x| ^ (lam - 1) * u x * (u x * η x) =
          c * (((|u x| ^ (lam - 1) * u x) * u x) * η x) := by ring
      _ = c * (|u x| ^ (lam + 1) * η x) := by rw [hpow]
  have herr_tend : Tendsto (fun k : ℕ ↦ ∫ x, u x * ⟪pLaplaceVec p (∇ u x),
      ∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x⟫_ℝ) atTop (𝓝 0) := by
    have hr1 : (p / (p - 1)).HolderConjugate p := by
      rw [Real.holderConjugate_iff]; exact ⟨(one_lt_div (by linarith)).mpr (by linarith),
        by field_simp [(by linarith : p - 1 ≠ 0), (by linarith : p ≠ 0)]; ring⟩
    have hr2 : ((lam + 1) / p).HolderConjugate ((lam + 1) / (lam + 1 - p)) := by
      rw [Real.holderConjugate_iff]; exact ⟨(one_lt_div (by linarith : 0 < p)).mpr hplam,
        by field_simp [hden.ne', (by linarith : p ≠ 0), (by linarith : lam + 1 ≠ 0)]; ring⟩
    have hpt_bd : ∀ (k : ℕ) x, ‖u x * ⟪pLaplaceVec p (∇ u x),
        ∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x⟫_ℝ‖ ≤
        (ball (0 : EuclideanSpace ℝ (Fin N)) ((k : ℝ) + 1))ᶜ.indicator
          (fun x ↦ ‖∇ u x‖ ^ p + |u x| ^ (lam + 1)) x +
        ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖ ^ q := fun k x ↦ by
      by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) ((k : ℝ) + 1)
      · have hk1 : 0 < (k : ℝ) + 1 := by positivity
        have hev : (fun y : EuclideanSpace ℝ (Fin N) ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) =ᶠ[𝓝 x]
            fun _ ↦ 1 := Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦
          dfsvRadialBump_one_of_norm_le <| by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk1.le), inv_mul_le_one₀ hk1]
            exact (mem_ball_zero_iff.mp hy).le
        have hgr0 : ∇ (fun y : EuclideanSpace ℝ (Fin N) ↦
            dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x = 0 := by
          apply (InnerProductSpace.toDual ℝ _).injective
          rw [toDual_gradient, hev.fderiv_eq]; simp
        simp only [hgr0, inner_zero_right, mul_zero, norm_zero, Real.zero_rpow hq_pos.ne', add_zero]
        exact indicator_nonneg (fun _ _ ↦ add_nonneg
          (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)) _
      · have hy1 := Real.young_inequality_of_nonneg (Real.rpow_nonneg (norm_nonneg (∇ u x)) (p - 1))
          (mul_nonneg (abs_nonneg (u x))
            (norm_nonneg (∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x))) hr1
        have hp1_mul : (‖∇ u x‖ ^ (p - 1)) ^ (p / (p - 1)) = ‖∇ u x‖ ^ p := by
          rw [← Real.rpow_mul (norm_nonneg _), show (p - 1) * (p / (p - 1)) = p by
            field_simp [(by linarith : p - 1 ≠ 0)]]
        have hy2 := Real.young_inequality_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) p)
          (Real.rpow_nonneg (norm_nonneg (∇ (fun y ↦
            dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x)) p) hr2
        have hup : (|u x| ^ p) ^ ((lam + 1) / p) = |u x| ^ (lam + 1) := by
          rw [← Real.rpow_mul (abs_nonneg _), show p * ((lam + 1) / p) = lam + 1 by
            field_simp [(by linarith : p ≠ 0)]]
        have hgq : (‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖ ^ p) ^
            ((lam + 1) / (lam + 1 - p)) =
            ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖ ^ q := by
          rw [← Real.rpow_mul (norm_nonneg _)]; congr 1; dsimp [q]; ring
        rw [hp1_mul] at hy1; rw [hup, hgq] at hy2
        have hp_le : ‖u x * ⟪pLaplaceVec p (∇ u x),
            ∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x⟫_ℝ‖ ≤
            ‖∇ u x‖ ^ (p - 1) * (|u x| * ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖) := by
          rw [Real.norm_eq_abs, abs_mul]
          calc |u x| * |⟪pLaplaceVec p (∇ u x),
                ∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x⟫_ℝ|
              ≤ |u x| * (‖∇ u x‖ ^ (p - 1) *
                  ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖) :=
                mul_le_mul_of_nonneg_left (abs_inner_pLaplaceVec_le hp1 _ _) (abs_nonneg _)
            _ = _ := by ring
        have hp_mul : (|u x| * ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖) ^ p =
            |u x| ^ p * ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖ ^ p :=
          Real.mul_rpow (abs_nonneg _) (norm_nonneg _)
        rw [hp_mul] at hy1
        have hsum_le : ‖∇ u x‖ ^ p / (p / (p - 1)) +
            ((|u x| ^ (lam + 1) / ((lam + 1) / p) +
              ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖ ^ q /
                ((lam + 1) / (lam + 1 - p))) / p) ≤
            (‖∇ u x‖ ^ p + |u x| ^ (lam + 1)) +
              ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖ ^ q := by
          have h1 : ‖∇ u x‖ ^ p / (p / (p - 1)) ≤ ‖∇ u x‖ ^ p :=
            div_le_self (by positivity) ((one_lt_div (by linarith)).mpr (by linarith)).le
          have h2 : |u x| ^ (lam + 1) / ((lam + 1) / p) ≤ |u x| ^ (lam + 1) :=
            div_le_self (by positivity) ((one_lt_div (by linarith : 0 < p)).mpr hplam).le
          have h3 : ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖ ^ q /
              ((lam + 1) / (lam + 1 - p)) ≤
              ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖ ^ q :=
            div_le_self (Real.rpow_nonneg (norm_nonneg _) _)
              ((one_lt_div hden).mpr (by linarith : lam + 1 - p < lam + 1)).le
          have h4 : (|u x| ^ (lam + 1) +
              ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖ ^ q) / p ≤
              |u x| ^ (lam + 1) + ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖ ^ q :=
            div_le_self (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
              (Real.rpow_nonneg (norm_nonneg _) _)) hp1.le
          have h5 : (|u x| ^ (lam + 1) / ((lam + 1) / p) +
              ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖ ^ q /
                ((lam + 1) / (lam + 1 - p))) / p ≤
              (|u x| ^ (lam + 1) +
                ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖ ^ q) / p :=
            div_le_div_of_nonneg_right (add_le_add h2 h3) (by positivity)
          linarith
        have hy2_div := div_le_div_of_nonneg_right hy2 (by positivity : 0 ≤ p)
        rw [indicator_of_mem (by simpa using hx)]
        linarith
    have hint_tail : Tendsto (fun k : ℕ ↦ ∫ x,
        (ball (0 : EuclideanSpace ℝ (Fin N)) ((k : ℝ) + 1))ᶜ.indicator
          (fun x ↦ ‖∇ u x‖ ^ p + |u x| ^ (lam + 1)) x) atTop (𝓝 0) := by
      rw [← integral_zero (α := EuclideanSpace ℝ (Fin N)) (G := ℝ) (μ := volume)]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖∇ u x‖ ^ p + |u x| ^ (lam + 1))
        (fun k ↦ ((hint_g.add hint_u).aestronglyMeasurable.indicator measurableSet_ball.compl))
        (hint_g.add hint_u) (fun k ↦ ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ (ball (0 : EuclideanSpace ℝ (Fin N)) ((k : ℝ) + 1))ᶜ
          · rw [indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
          · rw [indicator_of_notMem hx, norm_zero]; positivity)
        (ae_of_all _ fun x ↦ ?_)
      have hev : ∀ᶠ k : ℕ in atTop,
          (ball (0 : EuclideanSpace ℝ (Fin N)) ((k : ℝ) + 1))ᶜ.indicator
            (fun x ↦ ‖∇ u x‖ ^ p + |u x| ^ (lam + 1)) x = 0 := by
        filter_upwards [eventually_ge_atTop (⌈‖x‖⌉₊ + 1)] with k hk
        have hceil : ‖x‖ ≤ (⌈‖x‖⌉₊ : ℝ) := Nat.le_ceil ‖x‖
        have hk_ge : (⌈‖x‖⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
        have hx_in : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) ((k : ℝ) + 1) := by
          rw [mem_ball_zero_iff]; linarith
        exact indicator_of_notMem (f := fun y ↦ ‖∇ u y‖ ^ p + |u y| ^ (lam + 1))
          (notMem_compl_iff.mpr hx_in)
      simpa using tendsto_const_nhds.congr' (hev.mono fun k hk ↦ by simp [hk])
    have hint_grad_q : Tendsto (fun k : ℕ ↦ ∫ x,
        ‖∇ (fun y : EuclideanSpace ℝ (Fin N) ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖ ^ q)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ C_b * ((k : ℝ) + 1) ^ ((N : ℝ) - q)) atTop (𝓝 0) := by
        have hcomp : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < -((N : ℝ) - q))).comp
          hcomp).const_mul C_b
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun k ↦ integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg
          (∇ (fun y : EuclideanSpace ℝ (Fin N) ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x)) q)
        (fun k ↦ hgrad_int ((k : ℝ) + 1) (by linarith))
    have hzero_sum : Tendsto (fun k : ℕ ↦
        (∫ x, (ball (0 : EuclideanSpace ℝ (Fin N)) ((k : ℝ) + 1))ᶜ.indicator
          (fun x ↦ ‖∇ u x‖ ^ p + |u x| ^ (lam + 1)) x) +
        (∫ x, ‖∇ (fun y : EuclideanSpace ℝ (Fin N) ↦
          dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖ ^ q)) atTop (𝓝 0) := by
      simpa only [add_zero] using hint_tail.add hint_grad_q
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hzero_sum)
    rw [sub_zero]
    obtain ⟨hcd, _, hsupp⟩ :=
      dfsvRadialBump_rescaled_props (N := N) (by positivity : 0 < (k : ℝ) + 1)
    have h1 : Integrable ((ball (0 : EuclideanSpace ℝ (Fin N)) ((k : ℝ) + 1))ᶜ.indicator
        (fun x ↦ ‖∇ u x‖ ^ p + |u x| ^ (lam + 1))) volume :=
      (hint_g.add hint_u).indicator (measurableSet_ball.compl :
        MeasurableSet (ball (0 : EuclideanSpace ℝ (Fin N)) ((k : ℝ) + 1))ᶜ)
    have h2 : Integrable (fun x ↦
        ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖ ^ q) volume :=
      ((hcd.continuous_gradient one_ne_zero).norm.rpow_const fun _ ↦
        Or.inr hq_pos.le).integrable_of_hasCompactSupport (μ := volume)
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * ((k : ℝ) + 1)))
          fun x hx ↦ hsupp (by by_contra hm; simp [TauCeti.gradient_of_notMem_tsupport hm,
            Real.zero_rpow hq_pos.ne'] at hx))
    have hint_bd_k : Integrable (fun x ↦
        (ball (0 : EuclideanSpace ℝ (Fin N)) ((k : ℝ) + 1))ᶜ.indicator
          (fun x ↦ ‖∇ u x‖ ^ p + |u x| ^ (lam + 1)) x +
        ‖∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x‖ ^ q) volume := h1.add h2
    have hint_f_k : Integrable (fun x ↦ u x * ⟪pLaplaceVec p (∇ u x),
        ∇ (fun y ↦ dfsvRadialBump (((k : ℝ) + 1)⁻¹ • y)) x⟫_ℝ) volume := by
      refine hint_bd_k.mono' ((hu_cont.mul (((continuous_pLaplaceVec hp1).comp
        hgrad_u_cont).inner (hcd.continuous_gradient one_ne_zero))).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ hpt_bd k x)
    exact (norm_integral_le_integral_norm _).trans ((integral_mono hint_f_k.norm hint_bd_k
      (hpt_bd k)).trans_eq (integral_add h1 h2))
  have hlim_sum : Tendsto (fun k : ℕ ↦ c * ∫ x, |u x| ^ (lam + 1) *
      dfsvRadialBump (((k : ℝ) + 1)⁻¹ • x)) atTop (𝓝 (∫ x, ‖∇ u x‖ ^ p)) := by
    simpa only [add_zero] using ((dfsvRadialBump_rescaled_tendsto_integral hint_g).add
      herr_tend).congr fun k ↦ heq_k k
  exact tendsto_nhds_unique hlim_sum ((dfsvRadialBump_rescaled_tendsto_integral hint_u).const_mul c)

end TauCeti.PDE

end
