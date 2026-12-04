/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Hessian
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Regularization
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Interior Poisson Gradient Estimates and Punctured Derivative Decay

This module establishes elementary interior $C^1$ (gradient) estimates on Euclidean balls for
$C^2$ functions with bounded Laplacian in dimensions $n \ge 3$, proved directly from the
distributional identity $-\Delta G_n = \delta_0$
(`TauCeti.integral_laplacian_mul_newtonianKernel_sub`), smooth radial cutoffs, and an elementary
$L^1$ difference estimate for the Newtonian kernel via its quadratic regularizations. No
Calderón–Zygmund or Sobolev theory is used.

As a direct application of the oscillation-based interior gradient estimate on shrinking half-balls
$B(x, \|x\|/2)$, we derive punctured derivative decay $\|x\|\,\|Du(x)\| \to 0$ as $x \to 0$ for
functions continuous at the origin, $C^2$ on a punctured ball $B(0, r_0) \setminus \{0\}$, and
satisfying $|\Delta u(x)| \le C_0 \|x\|^\sigma$ with $\sigma > -2$.

## Main declarations

* `InnerProductSpace.exists_norm_fderiv_le_of_laplacian_bound_ball_osc`: interior
  oscillation-based gradient estimate `‖fderiv ℝ u x₀‖ ≤ C * (M₀ / R + R * M_F)` on `ball x₀ R`
  for `3 ≤ n`.
* `InnerProductSpace.exists_norm_fderiv_le_of_abs_le_laplacian_bound_ball`: supremum-norm variant
  with `|u y| ≤ M₀` on `ball x₀ R`.
* `InnerProductSpace.isLittleO_fderiv_norm_inv_of_laplacian_rpow_bound`: punctured derivative decay
  `Tendsto (fun x ↦ ‖x‖ * ‖fderiv ℝ u x‖) (𝓝[≠] 0) (𝓝 0)` under `ContinuousAt u 0` and
  `|Δ u x| ≤ C₀ * ‖x‖ ^ σ` with `-2 < σ`.
* `InnerProductSpace.norm_sq_three_laplacian_and_fderiv`: positive non-harmonic witness on
  `EuclideanSpace ℝ (Fin 3)` via `u x = ‖x‖ ^ 2`.
* `InnerProductSpace.not_exists_norm_fderiv_le_without_osc_term` and
  `InnerProductSpace.not_exists_norm_fderiv_le_without_inv_radius`: sharpness witnesses via
  `u x = ⟪e₀, x⟫` on `EuclideanSpace ℝ (Fin 3)`.
-/

public section

noncomputable section

namespace InnerProductSpace

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace

section Helpers

private def regKernelP (n : ℕ) (ε : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
    (‖z‖ ^ 2 + ε) ^ ((2 - (n : ℝ)) / 2)

private lemma regKernelP_zero (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    regKernelP n 0 z = newtonianKernel n z := by
  rw [regKernelP, newtonianKernel_def, add_zero, Real.sq_rpow_div_two (norm_nonneg z)]

private lemma hasDerivAt_regKernelP_sub_smul {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (y x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ regKernelP n ε (y - s • x))
      (-(((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹) *
        (‖y - t • x‖ ^ 2 + ε) ^ (-(n : ℝ) / 2) * ⟪y - t • x, -x⟫) t := by
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hω := (volume_real_unitBall_pos n).ne'
  have hreg : ∀ z : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (regKernelP n ε)
        ((-(((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹) *
          (‖z‖ ^ 2 + ε) ^ (-(n : ℝ) / 2)) • innerSL ℝ z) z := fun z ↦ by
    have hpos : 0 < ‖z‖ ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
    have hbase := (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const ε).rpow_const
      (p := (2 - (n : ℝ)) / 2) (Or.inl hpos.ne')).const_mul
      (((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹)
    refine hbase.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have hexp : (2 - (n : ℝ)) / 2 - 1 = -(n : ℝ) / 2 := by ring
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, hexp]
    have h0 : (n : ℝ) ≠ 0 := by linarith
    have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
    field_simp; ring
  have hlin : HasDerivAt (fun s : ℝ ↦ y - s • x) (-x) t := by
    simpa using ((hasDerivAt_id t).smul_const x).const_sub y
  refine ((hreg (y - t • x)).comp_hasDerivAt t hlin).congr_deriv ?_
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]

private lemma abs_regKernelP_deriv_le {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (z x : EuclideanSpace ℝ (Fin n)) :
    |-(((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹) *
        (‖z‖ ^ 2 + ε) ^ (-(n : ℝ) / 2) * ⟪z, -x⟫| ≤
      ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ * ‖x‖ *
        ‖z‖ ^ (1 - (n : ℝ)) := by
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hω := volume_real_unitBall_pos n
  have hc : 0 ≤ ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ := by positivity
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Real.zero_rpow (by linarith : 1 - (n : ℝ) ≠ 0)]
  · have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hpow : (‖z‖ ^ 2 + ε) ^ (-(n : ℝ) / 2) ≤ ‖z‖ ^ (-(n : ℝ)) :=
      (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hzp) (by linarith) (by linarith)).trans_eq
        (Real.sq_rpow_div_two (norm_nonneg z) (-(n : ℝ)))
    have hcs : |⟪z, -x⟫| ≤ ‖z‖ * ‖x‖ := by
      rw [inner_neg_right, abs_neg]; exact abs_real_inner_le_norm z x
    have hsplit : ‖z‖ ^ (-(n : ℝ)) * ‖z‖ = ‖z‖ ^ (1 - (n : ℝ)) := by
      rw [← Real.rpow_add_one hzp.ne', neg_add_eq_sub]
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hc,
      abs_of_nonneg (Real.rpow_nonneg (add_nonneg (sq_nonneg _) hε.le) _)]
    calc ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
          (‖z‖ ^ 2 + ε) ^ (-(n : ℝ) / 2) * |⟪z, -x⟫|
        ≤ ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
            ‖z‖ ^ (-(n : ℝ)) * (‖z‖ * ‖x‖) := by gcongr
      _ = ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ * ‖x‖ *
            (‖z‖ ^ (-(n : ℝ)) * ‖z‖) := by ring
      _ = _ := by rw [hsplit]

private lemma setLIntegral_abs_regKernelP_sub_le {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1 / 4) :
    ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      ENNReal.ofReal |regKernelP n ε (y - x) - regKernelP n ε y| ≤ ENNReal.ofReal ‖x‖ := by
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let c : ℝ := ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
  have hωpos := volume_real_unitBall_pos n
  let f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
    -c * (‖y - t • x‖ ^ 2 + ε) ^ (-(n : ℝ) / 2) * ⟪y - t • x, -x⟫
  have hf'_cont : ∀ y : EuclideanSpace ℝ (Fin n), Continuous (f' y) := fun y ↦ by
    have hlin : Continuous fun t : ℝ ↦ y - t • x := by fun_prop
    exact (continuous_const.mul (((hlin.norm.pow 2).add continuous_const).rpow_const fun t ↦
      Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne')).mul
      (hlin.inner continuous_const)
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal |regKernelP n ε (y - x) - regKernelP n ε y| ≤
        ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (c * ‖x‖ * ‖y - t • x‖ ^ (1 - (n : ℝ))) := by
    intro y
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun s : ℝ ↦ regKernelP n ε (y - s • x)) (f' := f' y)
      (fun t _ ↦ hasDerivAt_regKernelP_sub_smul hn hε y x t) ((hf'_cont y).intervalIntegrable 0 1)
    simp only [one_smul, zero_smul, sub_zero] at hsub
    have hftc : |regKernelP n ε (y - x) - regKernelP n ε y| ≤ ∫ t in (0 : ℝ)..1, |f' y t| := by
      rw [← hsub, ← Real.norm_eq_abs]
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := f' y) zero_le_one
    calc ENNReal.ofReal |regKernelP n ε (y - x) - regKernelP n ε y|
        ≤ ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, |f' y t|) := by
          rw [← intervalIntegral.integral_of_le zero_le_one]; exact ENNReal.ofReal_le_ofReal hftc
      _ = ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal |f' y t| :=
          ofReal_integral_eq_lintegral_ofReal ((hf'_cont y).abs.intervalIntegrable 0 1).1
            (ae_of_all _ fun _ ↦ abs_nonneg _)
      _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (c * ‖x‖ * ‖y - t • x‖ ^ (1 - (n : ℝ))) :=
          lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (abs_regKernelP_deriv_le hn hε _ x)
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ENNReal.ofReal (c * ‖x‖ * ‖p.1 - p.2 • x‖ ^ (1 - (n : ℝ)))) := by fun_prop
  calc ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
        ENNReal.ofReal |regKernelP n ε (y - x) - regKernelP n ε y|
      ≤ ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
          ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (c * ‖x‖ * ‖y - t • x‖ ^ (1 - (n : ℝ))) :=
        lintegral_mono hpt
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
          ENNReal.ofReal (c * ‖x‖ * ‖y - t • x‖ ^ (1 - (n : ℝ))) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal ‖x‖ := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
        have hmem : t • x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le]
          nlinarith [norm_nonneg x, ht.2]
        have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < 1 - (n : ℝ) := by
          rw [finrank_euclideanSpace_fin]; linarith
        have hint : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
              c * ‖x‖ * ‖y - t • x‖ ^ (1 - (n : ℝ))) (ball 0 (1 / 2)) :=
          ((((locallyIntegrable_norm_sub_rpow (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
            hs (t • x)).integrableOn_isCompact (isCompact_closedBall 0 (1 / 2))).mono_set
            ball_subset_closedBall).const_mul (c * ‖x‖)).congr
            (ae_of_all _ fun y ↦ by dsimp only; rw [norm_sub_rev])
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun _ ↦ by dsimp [c]; positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hbd := integral_norm_sub_rpow_one_sub_finrank_le
          (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t • x) hmem
        rw [finrank_euclideanSpace_fin] at hbd
        calc ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
              c * ‖x‖ * ‖y - t • x‖ ^ (1 - (n : ℝ))
            = c * ‖x‖ * ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
                ‖t • x - y‖ ^ (1 - (n : ℝ)) := by
              rw [integral_const_mul]; congr 2 with y; rw [norm_sub_rev]
          _ ≤ c * ‖x‖ * ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
                (2 * (1 / 2))) := mul_le_mul_of_nonneg_left hbd (by dsimp [c]; positivity)
          _ = ‖x‖ := by
              dsimp [c]
              have hn0 : (n : ℝ) ≠ 0 := by linarith
              field_simp [hn0, hωpos.ne']
    _ = ENNReal.ofReal ‖x‖ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

private lemma integrable_mul_newtonianKernel_sub {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable fun y ↦ g y * newtonianKernel n (y - z) := by
  have h := (locallyIntegrable_newtonianKernel n).integrable_smul_right_of_hasCompactSupport
    (hg.comp (continuous_id.add continuous_const)) (hc.comp_homeomorph (Homeomorph.addRight z))
  refine (h.comp_sub_right z).congr (ae_of_all _ fun y ↦ ?_)
  simp [smul_eq_mul, mul_comm]

private lemma integrableOn_newtonianKernel_sub {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (fun y ↦ newtonianKernel n (y - x)) (ball 0 (1 / 2)) := by
  have h1 : IntegrableOn (newtonianKernel n) (ball (-x) (1 / 2)) :=
    ((locallyIntegrable_newtonianKernel n).integrableOn_isCompact
      (isCompact_closedBall (-x) (1 / 2))).mono_set ball_subset_closedBall
  have hpre : (fun y ↦ y + (-x)) ⁻¹' ball (-x) (1 / 2) =
      ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) := by ext y; simp [mem_ball, dist_eq_norm]
  have h2 := ((measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) (-x)
    ).integrableOn_comp_preimage (Homeomorph.addRight (-x)).measurableEmbedding).2 h1
  rw [hpre] at h2
  simpa only [Function.comp_def, ← sub_eq_add_neg] using h2

private lemma setIntegral_abs_newtonianKernel_sub_le {n : ℕ} (hn : 3 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1 / 4) :
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      |newtonianKernel n (y - x) - newtonianKernel n y| ≤ ‖x‖ := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun k y ↦
    ENNReal.ofReal |regKernelP n ((k : ℝ) + 1)⁻¹ (y - x) - regKernelP n ((k : ℝ) + 1)⁻¹ y|
  have hmeas : ∀ k, Measurable (seq k) := fun k ↦ by dsimp [seq, regKernelP]; fun_prop
  have hfatou := lintegral_liminf_le (u := atTop)
    (μ := volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))) hmeas
  have hliminf_bd : liminf (fun k ↦ ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), seq k y)
      atTop ≤ ENNReal.ofReal ‖x‖ :=
    liminf_le_of_frequently_le' (Filter.Frequently.of_forall
      fun k ↦ setLIntegral_abs_regKernelP_sub_le hn (by positivity) hx)
  have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin n)
      ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))),
      ENNReal.ofReal |newtonianKernel n (y - x) - newtonianKernel n y| ≤
        liminf (fun k ↦ seq k y) atTop := by
    refine ae_restrict_of_ae ?_
    filter_upwards [let _ := hnt; volume.ae_ne 0, let _ := hnt; volume.ae_ne x] with y hy0 hyx
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2
        ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
          Eventually.of_forall fun k ↦ mem_Ioi.2 (by positivity)⟩
    have hlim : ∀ {z : EuclideanSpace ℝ (Fin n)}, z ≠ 0 →
        Tendsto (fun k : ℕ ↦ regKernelP n ((k : ℝ) + 1)⁻¹ z) atTop (𝓝 (newtonianKernel n z)) :=
      fun {z} hz ↦ by
        have hsq := (tendsto_sq_add_rpow (norm_ne_zero_iff.2 hz) ((2 - (n : ℝ)) / 2)).comp hinv
        simpa only [Function.comp_def, regKernelP, ← regKernelP_zero n z] using
          hsq.const_mul (((n : ℝ) * ((n : ℝ) - 2) *
            volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹)
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hlim (sub_ne_zero.2 hyx)).sub (hlim hy0)).abs).liminf_eq.ge
  have hlint : ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      ENNReal.ofReal |newtonianKernel n (y - x) - newtonianKernel n y| ≤ ENNReal.ofReal ‖x‖ :=
    (lintegral_mono_ae hae).trans (hfatou.trans hliminf_bd)
  have hint1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ newtonianKernel n y)
      (ball 0 (1 / 2)) :=
    ((locallyIntegrable_newtonianKernel n).integrableOn_isCompact
      (isCompact_closedBall 0 (1 / 2))).mono_set ball_subset_closedBall
  have hint : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      |newtonianKernel n (y - x) - newtonianKernel n y|) (ball 0 (1 / 2)) :=
    ((integrableOn_newtonianKernel_sub x).sub hint1).abs
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg x)).1 hlint

private lemma contDiffAt_infty_newtonianKernel (n : ℕ) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ≠ 0) : ContDiffAt ℝ ∞ (newtonianKernel n) z := by
  have hfun : newtonianKernel n = fun y : EuclideanSpace ℝ (Fin n) ↦
      ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        ‖y‖ ^ (2 - (n : ℝ)) := funext (newtonianKernel_def n)
  rw [hfun]
  exact contDiffAt_const.mul
    (ContDiffAt.rpow_const_of_ne (n := ∞) (contDiffAt_norm ℝ hz) (norm_ne_zero_iff.mpr hz))

private def innerCut (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ⟨3 / 8, 7 / 16, by norm_num, by norm_num⟩

private def mainCut (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

private def outerCut (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ⟨7 / 8, 15 / 16, by norm_num, by norm_num⟩

private def outerShellCut (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  outerCut n y * (1 - innerCut n y)

private lemma contDiff_outerShellCut (n : ℕ) : ContDiff ℝ ∞ (outerShellCut n) :=
  (outerCut n).contDiff.mul (contDiff_const.sub (innerCut n).contDiff)

private lemma hasCompactSupport_outerShellCut (n : ℕ) : HasCompactSupport (outerShellCut n) :=
  (outerCut n).hasCompactSupport.mul_right

private lemma outerShellCut_eventuallyEq_zero {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : ¬ (3 / 8 ≤ ‖y‖ ∧ ‖y‖ ≤ 15 / 16)) : outerShellCut n =ᶠ[𝓝 y] fun _ ↦ 0 := by
  rw [not_and_or, not_le, not_le] at hy
  rcases hy with hy | hy
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)] with u hu
    simp [outerShellCut, (innerCut n).one_of_mem_closedBall (ball_subset_closedBall hu)]
  · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with u hu
    have hχ0 : outerCut n u = 0 :=
      (outerCut n).zero_of_le_dist (by rw [dist_zero_right]; exact hu.le)
    simp [outerShellCut, hχ0]

private lemma outerKernel_contDiff (n : ℕ) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)) :
    ContDiff ℝ ∞ (fun y ↦ outerShellCut n y * newtonianKernel n (y - z)) := by
  refine ContDiffOn.contDiff_smul_of_tsupport_subset
    (s := {y : EuclideanSpace ℝ (Fin n) | 1 / 4 < ‖y‖}) (fun y hy ↦ ?_)
    (isOpen_lt continuous_const continuous_norm) (contDiff_outerShellCut n).contDiffOn
    fun y hy ↦ by
      rw [mem_ofPred_eq]; by_contra hnot
      exact absurd hy (notMem_tsupport_iff_eventuallyEq.2
        (outerShellCut_eventuallyEq_zero fun h ↦ hnot (by linarith [h.1])))
  have h1 : 1 / 4 < ‖y‖ := hy
  have h2 : ‖z‖ < 1 / 4 := mem_ball_zero_iff.1 hz
  have hyz : y - z ≠ 0 := norm_pos_iff.1 (by linarith [norm_sub_norm_le y z])
  exact ((contDiffAt_infty_newtonianKernel n hyz).comp y
    (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt

private lemma exists_outer_kernel_laplacian_diff_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ ball 0 (1 / 4) → ∀ y,
      |Δ (fun u ↦ outerShellCut n u * newtonianKernel n (u - x)) y -
          Δ (fun u ↦ outerShellCut n u * newtonianKernel n u) y| ≤
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).indicator (fun _ ↦ K * ‖x‖) y := by
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hωpos := volume_real_unitBall_pos n
  obtain ⟨A₁, hA₁⟩ := ((contDiff_outerShellCut n).continuous_fderiv
    (by simp)).bounded_above_of_compact_support ((hasCompactSupport_outerShellCut n).fderiv ℝ)
  obtain ⟨A₂, hA₂⟩ := ((contDiff_outerShellCut n).of_le
    (m := 2) (by simp)).continuous_laplacian.bounded_above_of_compact_support
    (hasCompactSupport_outerShellCut n).laplacian
  have hA₁0 : 0 ≤ A₁ := (norm_nonneg _).trans (hA₁ 0)
  have hA₂0 : 0 ≤ A₂ := (norm_nonneg _).trans (hA₂ 0)
  let C₁ : ℝ := ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
    ((1 / 8 : ℝ) ^ (1 - (n : ℝ)))
  let C₂ : ℝ := ((n : ℝ) + 1) * ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
    ((1 / 8 : ℝ) ^ (-(n : ℝ)))
  have hC₁0 : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨2 * C₂ * A₁ + A₂ * C₁, by positivity, fun {x} hx y ↦ ?_⟩
  by_cases hy : 3 / 8 ≤ ‖y‖ ∧ ‖y‖ ≤ 15 / 16
  swap
  · have h0 : ∀ z : EuclideanSpace ℝ (Fin n),
        (fun u ↦ outerShellCut n u * newtonianKernel n (u - z)) =ᶠ[𝓝 y] fun _ ↦ 0 := fun z ↦
      (outerShellCut_eventuallyEq_zero hy).mono fun u hu ↦ by simp [hu]
    have h0' : (fun u ↦ outerShellCut n u * newtonianKernel n u) =ᶠ[𝓝 y] fun _ ↦ 0 := by
      simpa only [sub_zero] using h0 0
    rw [(laplacian_congr_nhds (h0 x)).eq_of_nhds, (laplacian_congr_nhds h0').eq_of_nhds,
      laplacian_const, Pi.zero_apply, sub_zero, abs_zero]
    exact indicator_nonneg (fun _ _ ↦ by positivity) y
  rw [indicator_of_mem (mem_closedBall_zero_iff.2 (hy.2.trans (by norm_num)))]
  have hseg : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
      ∀ t ∈ Icc (0 : ℝ) 1, 1 / 8 ≤ ‖y - t • z‖ := fun z hz t ht ↦ by
    have hz' : ‖z‖ < 1 / 4 := mem_ball_zero_iff.1 hz
    have htz : ‖t • z‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg z]
    linarith [norm_sub_norm_le y (t • z), hy.1]
  have hΔ_eval : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
      Δ (fun u ↦ outerShellCut n u * newtonianKernel n (u - z)) y =
        2 * fderiv ℝ (newtonianKernel n) (y - z) (∇ (outerShellCut n) y) +
          Δ (outerShellCut n) y * newtonianKernel n (y - z) := fun z hz ↦ by
    have h1 := hseg z hz 1 (right_mem_Icc.2 zero_le_one); rw [one_smul] at h1
    have hyz : y - z ≠ 0 := norm_pos_iff.1 (by linarith)
    have hGz : ContDiffAt ℝ 2 (fun u ↦ newtonianKernel n (u - z)) y :=
      (contDiffAt_newtonianKernel n hyz).comp y (contDiffAt_id.sub contDiffAt_const)
    have hleib := ((contDiff_outerShellCut n).of_le (m := 2) (by simp)).contDiffAt.laplacian_fun_mul
      hGz
    have hgrad : ⟪∇ (outerShellCut n) y, ∇ (fun u ↦ newtonianKernel n (u - z)) y⟫_ℝ =
        fderiv ℝ (newtonianKernel n) (y - z) (∇ (outerShellCut n) y) := by
      rw [inner_gradient_right, conj_trivial, fderiv_comp_sub]
    rw [hleib, laplacian_newtonianKernel_sub n (sub_ne_zero.1 hyz), mul_zero, zero_add, hgrad]
    ring
  have hΔ0 : Δ (fun u ↦ outerShellCut n u * newtonianKernel n u) y =
      2 * fderiv ℝ (newtonianKernel n) y (∇ (outerShellCut n) y) +
        Δ (outerShellCut n) y * newtonianKernel n y := by
    simpa only [sub_zero] using hΔ_eval 0 (mem_ball_self (by norm_num))
  rw [hΔ_eval x hx, hΔ0]
  have hG_diff : |newtonianKernel n (y - x) - newtonianKernel n y| ≤ C₁ * ‖x‖ := by
    have hder : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s : ℝ ↦ newtonianKernel n (y - s • x))
          (fderiv ℝ (newtonianKernel n) (y - t • x) (-x)) (Icc 0 1) t := fun t ht ↦ by
      have hne : y - t • x ≠ 0 := norm_pos_iff.1 (by linarith [hseg x hx t ht])
      exact ((hasFDerivAt_newtonianKernel n (by omega) hne).comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const x).const_sub y)).hasDerivWithinAt.congr_deriv
        (by rw [(hasFDerivAt_newtonianKernel n (by omega) hne).fderiv])
    have hbd : ∀ t ∈ Ico (0 : ℝ) 1,
        ‖fderiv ℝ (newtonianKernel n) (y - t • x) (-x)‖ ≤ C₁ * ‖x‖ := fun t ht ↦
      ((fderiv ℝ (newtonianKernel n) (y - t • x)).le_opNorm (-x)).trans (by
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_right (norm_fderiv_newtonianKernel_le n (by omega) (by norm_num)
          (hseg x hx t (Ico_subset_Icc_self ht))) (norm_nonneg x))
    simpa [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment_01' hder hbd
  have hDG_diff : |fderiv ℝ (newtonianKernel n) (y - x) (∇ (outerShellCut n) y) -
      fderiv ℝ (newtonianKernel n) y (∇ (outerShellCut n) y)| ≤ C₂ * A₁ * ‖x‖ := by
    have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
        (fun s : ℝ ↦ fderiv ℝ (newtonianKernel n) (y - s • x) (∇ (outerShellCut n) y))
        (fderiv ℝ (fderiv ℝ (newtonianKernel n)) (y - t • x) (-x) (∇ (outerShellCut n) y))
        (Icc 0 1) t := fun t ht ↦ by
      have hne : y - t • x ≠ 0 := norm_pos_iff.1 (by linarith [hseg x hx t ht])
      have hfd := (((contDiffAt_newtonianKernel n hne).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      exact (((ContinuousLinearMap.apply ℝ ℝ (∇ (outerShellCut n) y)).hasFDerivAt.comp
        (y - t • x) hfd).comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const x).const_sub y)).hasDerivWithinAt
    have hbd : ∀ t ∈ Ico (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ (newtonianKernel n)) (y - t • x) (-x)
        (∇ (outerShellCut n) y)‖ ≤ C₂ * A₁ * ‖x‖ := fun t ht ↦ by
      have h18 : 1 / 8 ≤ ‖y - t • x‖ := hseg x hx t (Ico_subset_Icc_self ht)
      have h2norm : ‖fderiv ℝ (fderiv ℝ (newtonianKernel n)) (y - t • x)‖ ≤ C₂ := by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
        exact (norm_iteratedFDeriv_two_newtonianKernel_le (y - t • x)).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by norm_num) h18 (by linarith)) (by positivity))
      have hgrad_bd : ‖∇ (outerShellCut n) y‖ ≤ A₁ := by
        rw [norm_gradient_eq_norm_fderiv]; exact hA₁ y
      calc ‖fderiv ℝ (fderiv ℝ (newtonianKernel n)) (y - t • x) (-x) (∇ (outerShellCut n) y)‖
          ≤ ‖fderiv ℝ (fderiv ℝ (newtonianKernel n)) (y - t • x) (-x)‖ *
              ‖∇ (outerShellCut n) y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ (newtonianKernel n)) (y - t • x)‖ * ‖-x‖) *
              ‖∇ (outerShellCut n) y‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ (newtonianKernel n)) (y - t • x)‖ *
              ‖∇ (outerShellCut n) y‖ * ‖x‖ := by rw [norm_neg]; ring
        _ ≤ C₂ * A₁ * ‖x‖ := by gcongr
    simpa [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment_01' hder hbd
  calc |(2 * fderiv ℝ (newtonianKernel n) (y - x) (∇ (outerShellCut n) y) +
          Δ (outerShellCut n) y * newtonianKernel n (y - x)) -
        (2 * fderiv ℝ (newtonianKernel n) y (∇ (outerShellCut n) y) +
          Δ (outerShellCut n) y * newtonianKernel n y)|
      = |2 * (fderiv ℝ (newtonianKernel n) (y - x) (∇ (outerShellCut n) y) -
            fderiv ℝ (newtonianKernel n) y (∇ (outerShellCut n) y)) +
          Δ (outerShellCut n) y * (newtonianKernel n (y - x) - newtonianKernel n y)| := by
          congr 1; ring
    _ ≤ 2 * |fderiv ℝ (newtonianKernel n) (y - x) (∇ (outerShellCut n) y) -
          fderiv ℝ (newtonianKernel n) y (∇ (outerShellCut n) y)| +
        |Δ (outerShellCut n) y| * |newtonianKernel n (y - x) - newtonianKernel n y| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos two_pos, abs_mul]
    _ ≤ 2 * (C₂ * A₁ * ‖x‖) + A₂ * (C₁ * ‖x‖) := by gcongr; exact hA₂ y
    _ = (2 * C₂ * A₁ + A₂ * C₁) * ‖x‖ := by ring

private lemma abs_integral_mul_sub_le_of_indicator {n : ℕ} {M₀ K : ℝ} (hM₀ : 0 ≤ M₀)
    {w F₁ F₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (hw_bd : ∀ y, |w y| ≤ M₀) (hF₁ : Continuous F₁) (hF₀ : Continuous F₀)
    (hdiff : ∀ y, |F₁ y - F₀ y| ≤
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).indicator (fun _ ↦ K) y) :
    |(∫ y, w y * F₁ y) - (∫ y, w y * F₀ y)| ≤
      K * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) * M₀ := by
  have hint1 : Integrable fun y ↦ w y * F₁ y :=
    (hw.mul hF₁).integrable_of_hasCompactSupport hwc.mul_right
  have hint0 : Integrable fun y ↦ w y * F₀ y :=
    (hw.mul hF₀).integrable_of_hasCompactSupport hwc.mul_right
  have hint_ind : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      M₀ * (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).indicator (fun _ ↦ K) y :=
    ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall).const_mul M₀
  rw [← integral_sub hint1 hint0]
  have hsub : (∫ y, (w y * F₁ y - w y * F₀ y)) = ∫ y, w y * (F₁ y - F₀ y) := by
    congr 1 with y; ring
  rw [hsub, ← Real.norm_eq_abs]
  calc ‖∫ y, w y * (F₁ y - F₀ y)‖
      ≤ ∫ y, M₀ * (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).indicator (fun _ ↦ K) y := by
        refine norm_integral_le_of_norm_le hint_ind (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hw_bd y) (hdiff y) (abs_nonneg _) hM₀
    _ = K * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) * M₀ := by
        rw [integral_const_mul, integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
        ring

private lemma inner_term_sub_le {n : ℕ} (hn : 3 ≤ n) {M_F : ℝ} (hMF : 0 ≤ M_F)
    {v w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_cd : ContDiff ℝ 2 w)
    (hw_eq : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), w =ᶠ[𝓝 y] v)
    (hvF : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, |Δ v y| ≤ M_F)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)) :
    |(-(∫ y, innerCut n y * Δ w y * newtonianKernel n (y - x))) -
      (-(∫ y, innerCut n y * Δ w y * newtonianKernel n (y - 0)))| ≤ M_F * ‖x‖ := by
  have hintz : ∀ z : EuclideanSpace ℝ (Fin n),
      Integrable fun y ↦ innerCut n y * Δ w y * newtonianKernel n (y - z) := fun z ↦ by
    simpa only [Pi.mul_apply] using integrable_mul_newtonianKernel_sub z
      ((innerCut n).continuous.mul hw_cd.continuous_laplacian)
      (innerCut n).hasCompactSupport.mul_right
  have hdiff_eq : (-(∫ y, innerCut n y * Δ w y * newtonianKernel n (y - x))) -
      (-(∫ y, innerCut n y * Δ w y * newtonianKernel n (y - 0))) =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
        -(innerCut n y * Δ w y * (newtonianKernel n (y - x) - newtonianKernel n y)) := by
    rw [neg_sub_neg, ← integral_sub (hintz 0) (hintz x),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    · congr 1 with y; simp only [sub_zero]; ring
    · intro y hy
      have hφ0 : innerCut n y = 0 := (innerCut n).zero_of_le_dist (by
        rw [mem_ball, dist_zero_right, not_lt] at hy
        rw [dist_zero_right]; dsimp [innerCut]; linarith)
      simp [hφ0]
  rw [hdiff_eq]
  have hint_rhs : IntegrableOn
      (fun y ↦ M_F * |newtonianKernel n (y - x) - newtonianKernel n y|) (ball 0 (1 / 2)) :=
    (((integrableOn_newtonianKernel_sub x).sub
      (((locallyIntegrable_newtonianKernel n).integrableOn_isCompact
        (isCompact_closedBall 0 (1 / 2))).mono_set ball_subset_closedBall)).abs).const_mul M_F
  calc |∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
        -(innerCut n y * Δ w y * (newtonianKernel n (y - x) - newtonianKernel n y))|
      = ‖∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
          -(innerCut n y * Δ w y * (newtonianKernel n (y - x) - newtonianKernel n y))‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
          M_F * |newtonianKernel n (y - x) - newtonianKernel n y| := by
        refine norm_integral_le_of_norm_le hint_rhs (ae_restrict_of_forall_mem measurableSet_ball
          fun y hy ↦ ?_)
        rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg (innerCut n).nonneg,
          (laplacian_congr_nhds (hw_eq y hy)).eq_of_nhds]
        exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _)
          (innerCut n).le_one).trans (hvF y (ball_subset_ball (by norm_num) hy))) (abs_nonneg _)
    _ = M_F * ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
          |newtonianKernel n (y - x) - newtonianKernel n y| := integral_const_mul _ _
    _ ≤ M_F * ‖x‖ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_abs_newtonianKernel_sub_le hn (mem_ball_zero_iff.1 hx)) hMF

private lemma norm_sub_zero_le_unitBall {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M₀ M_F : ℝ}, 0 ≤ M₀ → 0 ≤ M_F →
      ∀ {v : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 2 v (ball 0 1) →
        (∀ y ∈ ball 0 1, |v y| ≤ M₀) → (∀ y ∈ ball 0 1, |Δ v y| ≤ M_F) →
        ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
          |v x - v 0| ≤ C * (M₀ + M_F) * ‖x‖ := by
  obtain ⟨K_out, hK_nn, hK_out⟩ := exists_outer_kernel_laplacian_diff_le hn
  let C_out : ℝ := K_out * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  refine ⟨max 1 C_out, lt_of_lt_of_le one_pos (le_max_left _ _),
    fun {M₀ M_F} hM₀ hMF {v} hv hv0 hvF x hx ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ mainCut n y * v y
  have hw_cd : ContDiff ℝ 2 w :=
    hv.contDiff_smul_of_tsupport_subset isOpen_ball
      ((mainCut n).contDiff (n := (2 : ℕ∞))).contDiffOn
      (by rw [(mainCut n).tsupport_eq]; exact closedBall_subset_ball (by dsimp [mainCut]; norm_num))
  have hw_cpt : HasCompactSupport w := (mainCut n).hasCompactSupport.mul_right
  have hwΔ_ts : tsupport (Δ w) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) :=
    (tsupport_laplacian_subset w).trans
      (tsupport_mul_subset_left.trans (by rw [(mainCut n).tsupport_eq]; rfl))
  have hw_eq : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), w =ᶠ[𝓝 y] v := fun y hy ↦ by
    filter_upwards [(mainCut n).eventuallyEq_one_of_mem_ball hy] with z hz; simp [w, hz]
  have hw_bd : ∀ y : EuclideanSpace ℝ (Fin n), |w y| ≤ M₀ := fun y ↦ by
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · rw [abs_mul, abs_of_nonneg (mainCut n).nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (mainCut n).le_one).trans (hv0 y hy)
    · have hη0 : mainCut n y = 0 := (mainCut n).zero_of_le_dist (by
        rw [mem_ball, dist_zero_right, not_lt] at hy
        rw [dist_zero_right]; dsimp [mainCut]; linarith)
      simp [w, hη0, hM₀]
  have hsplit : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
      v z = -(∫ y, innerCut n y * Δ w y * newtonianKernel n (y - z)) -
        (∫ y, w y * Δ (fun u ↦ outerShellCut n u * newtonianKernel n (u - z)) y) := fun z hz ↦ by
    have hrep : v z = -∫ y, Δ w y * newtonianKernel n (y - z) := by
      have hwz : w z = v z := (hw_eq z (ball_subset_ball (by norm_num) hz)).self_of_nhds
      linarith [integral_laplacian_mul_newtonianKernel_sub (n := n) (by omega) (by omega)
        hw_cd hw_cpt z]
    have hint1 : Integrable fun y ↦ innerCut n y * Δ w y * newtonianKernel n (y - z) := by
      simpa only [Pi.mul_apply] using integrable_mul_newtonianKernel_sub z
        ((innerCut n).continuous.mul hw_cd.continuous_laplacian)
        (innerCut n).hasCompactSupport.mul_right
    have hint2 : Integrable
        fun y ↦ Δ w y * (outerShellCut n y * newtonianKernel n (y - z)) := by
      simpa only [Pi.mul_apply, mul_assoc] using integrable_mul_newtonianKernel_sub z
        (hw_cd.continuous_laplacian.mul (contDiff_outerShellCut n).continuous)
        hw_cpt.laplacian.mul_right
    have hgreen : ∫ y, Δ w y * (outerShellCut n y * newtonianKernel n (y - z)) =
        ∫ y, w y * Δ (fun u ↦ outerShellCut n u * newtonianKernel n (u - z)) y := by
      let Φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
        ⟨fun u ↦ outerShellCut n u * newtonianKernel n (u - z),
          outerKernel_contDiff n hz, (hasCompactSupport_outerShellCut n).mul_right, subset_univ _⟩
      simpa only [Φ, TestFunction.coe_mk, smul_eq_mul, mul_comm] using
        (hw_cd.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) Φ).symm
    have hsum : (fun y ↦ Δ w y * newtonianKernel n (y - z)) =
        (fun y ↦ innerCut n y * Δ w y * newtonianKernel n (y - z) +
          Δ w y * (outerShellCut n y * newtonianKernel n (y - z))) := by
      funext y
      by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (7 / 8)
      · simp only [outerShellCut,
          (outerCut n).one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]; ring
      · have hw0 : Δ w y = 0 := notMem_tsupport_iff_eventuallyEq.1 (fun hmem ↦ hy (by
          rw [mem_ball_zero_iff]
          have := hwΔ_ts hmem; rw [mem_closedBall_zero_iff] at this; linarith)) |>.eq_of_nhds
        simp [hw0]
    rw [hrep, hsum, integral_add hint1 hint2, hgreen]; ring
  have hI1_bd := inner_term_sub_le hn hMF hw_cd hw_eq hvF hx
  have hF1 : Continuous (Δ fun u ↦ outerShellCut n u * newtonianKernel n (u - x)) :=
    ((outerKernel_contDiff n hx).of_le (m := 2) (by simp)).continuous_laplacian
  have hF0 : Continuous (Δ fun u ↦ outerShellCut n u * newtonianKernel n u) := by
    simpa only [sub_zero] using ((outerKernel_contDiff n (mem_ball_self (by norm_num))).of_le
      (m := 2) (by simp)).continuous_laplacian
  have hI2_bd : |(∫ y, w y * Δ (fun u ↦ outerShellCut n u * newtonianKernel n (u - x)) y) -
      (∫ y, w y * Δ (fun u ↦ outerShellCut n u * newtonianKernel n u) y)| ≤ C_out * M₀ * ‖x‖ :=
    (abs_integral_mul_sub_le_of_indicator hM₀ hw_cd.continuous hw_cpt hw_bd hF1 hF0
      (hK_out hx)).trans_eq (by dsimp [C_out]; ring)
  rw [hsplit x hx, hsplit 0 (mem_ball_self (by norm_num))]
  simp only [sub_zero]
  have h1 : 1 * M_F ≤ max 1 C_out * M_F := mul_le_mul_of_nonneg_right (le_max_left _ _) hMF
  have h2 : C_out * M₀ ≤ max 1 C_out * M₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hM₀
  calc |((-∫ y, innerCut n y * Δ w y * newtonianKernel n (y - x)) -
          ∫ y, w y * Δ (fun u ↦ outerShellCut n u * newtonianKernel n (u - x)) y) -
        ((-∫ y, innerCut n y * Δ w y * newtonianKernel n y) -
          ∫ y, w y * Δ (fun u ↦ outerShellCut n u * newtonianKernel n u) y)|
      = |(-(∫ y, innerCut n y * Δ w y * newtonianKernel n (y - x)) -
            -(∫ y, innerCut n y * Δ w y * newtonianKernel n (y - 0))) -
          ((∫ y, w y * Δ (fun u ↦ outerShellCut n u * newtonianKernel n (u - x)) y) -
            ∫ y, w y * Δ (fun u ↦ outerShellCut n u * newtonianKernel n u) y)| := by
          simp only [sub_zero]; congr 1; ring
    _ ≤ |-(∫ y, innerCut n y * Δ w y * newtonianKernel n (y - x)) -
          -(∫ y, innerCut n y * Δ w y * newtonianKernel n (y - 0))| +
        |(∫ y, w y * Δ (fun u ↦ outerShellCut n u * newtonianKernel n (u - x)) y) -
          ∫ y, w y * Δ (fun u ↦ outerShellCut n u * newtonianKernel n u) y| := abs_sub _ _
    _ ≤ M_F * ‖x‖ + C_out * M₀ * ‖x‖ := add_le_add hI1_bd hI2_bd
    _ ≤ max 1 C_out * (M₀ + M_F) * ‖x‖ := by
        calc M_F * ‖x‖ + C_out * M₀ * ‖x‖ = (C_out * M₀ + 1 * M_F) * ‖x‖ := by ring
          _ ≤ (max 1 C_out * M₀ + max 1 C_out * M_F) * ‖x‖ :=
              mul_le_mul_of_nonneg_right (add_le_add h2 h1) (norm_nonneg x)
          _ = max 1 C_out * (M₀ + M_F) * ‖x‖ := by ring

private lemma norm_fderiv_zero_le_of_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → ℝ} {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hv : DifferentiableAt ℝ v 0) (hbd : ∀ x ∈ ball (0 : E) r, |v x - v 0| ≤ K * ‖x‖) :
    ‖fderiv ℝ v 0‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun e ↦ ?_
  have hderiv : HasDerivAt (fun t : ℝ ↦ v (t • e)) (fderiv ℝ v 0 e) 0 :=
    (by simpa only [zero_smul] using hv.hasFDerivAt : HasFDerivAt v (fderiv ℝ v 0) ((0 : ℝ) • e)
      ).comp_hasDerivAt 0 (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const e)
  have htend : Tendsto (fun t : ℝ ↦ ‖t⁻¹ * (v (t • e) - v 0)‖) (𝓝[>] 0) (𝓝 ‖fderiv ℝ v 0 e‖) := by
    have hs := (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.1 ht))
    simpa only [slope_def_field, div_eq_inv_mul, sub_zero, zero_smul] using hs.norm
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖e‖ < r := by
    have hmul : Tendsto (fun t : ℝ ↦ t * ‖e‖) (𝓝[>] 0) (𝓝 (0 * ‖e‖)) :=
      (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [zero_mul] at hmul; exact hmul (gt_mem_nhds hr)
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin, hev] with t ht htr
  have hmem : t • e ∈ ball (0 : E) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le]; exact htr
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 ht)]
  calc t⁻¹ * |v (t • e) - v 0| ≤ t⁻¹ * (K * ‖t • e‖) :=
        mul_le_mul_of_nonneg_left (hbd (t • e) hmem) (inv_nonneg.2 ht.le)
    _ = K * ‖e‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]; field_simp [ht.ne']

end Helpers

/-- **Interior oscillation-based gradient estimate for Poisson's equation.** For every dimension
`n ≥ 3`, there exists a constant `C > 0` depending only on `n` such that every `C²` function `u` on
`ball x₀ R` (`0 < R`) with oscillation `|u y - u x₀| ≤ M₀` and `|Δ u y| ≤ M_F` on `ball x₀ R`
satisfies `‖fderiv ℝ u x₀‖ ≤ C * (M₀ / R + R * M_F)`. -/
theorem exists_norm_fderiv_le_of_laplacian_bound_ball_osc (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {R M₀ M_F : ℝ},
      0 < R → 0 ≤ M₀ → 0 ≤ M_F →
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 2 u (ball x₀ R) →
        (∀ y ∈ ball x₀ R, |u y - u x₀| ≤ M₀) → (∀ y ∈ ball x₀ R, |Δ u y| ≤ M_F) →
        ‖fderiv ℝ u x₀‖ ≤ C * (M₀ / R + R * M_F) := by
  obtain ⟨C, hC, hbd⟩ := norm_sub_zero_le_unitBall hn
  refine ⟨C, hC, fun {x₀ R M₀ M_F} hR hM₀ hMF {u} hu hu0 huF ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin n)
  let v : E → ℝ := fun y ↦ u (x₀ + R • y) - u x₀
  have hmaps : MapsTo (fun y : E ↦ x₀ + R • y) (ball 0 1) (ball x₀ R) := fun y hy ↦ by
    rw [mem_ball_zero_iff] at hy
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR hy
  have hv_cd : ContDiffOn ℝ 2 v (ball 0 1) :=
    ((hu.comp (contDiff_const.add (contDiff_id.const_smul R)).contDiffOn hmaps).sub
      contDiffOn_const)
  have hv0 : ∀ y ∈ ball (0 : E) 1, |v y| ≤ M₀ := fun y hy ↦ hu0 (x₀ + R • y) (hmaps hy)
  have hvΔ : ∀ y ∈ ball (0 : E) 1, |Δ v y| ≤ R ^ 2 * M_F := fun y hy ↦ by
    have huc : ContDiffAt ℝ 2 (fun z : E ↦ u (x₀ + R • z)) y :=
      (hu.contDiffAt (isOpen_ball.mem_nhds (hmaps hy))).comp y
        (contDiffAt_const.add (contDiffAt_id.const_smul R))
    have hΔsub : Δ v y = Δ (fun z : E ↦ u (x₀ + R • z)) y := by
      have hsub := huc.laplacian_sub (contDiffAt_const (c := u x₀))
      simpa only [v, Pi.sub_def, laplacian_const, Pi.zero_apply, sub_zero] using hsub
    have hcomp : (fun z : E ↦ u (x₀ + R • z)) = fun z : E ↦ (fun w ↦ u (w + x₀)) (R • z) := by
      funext z; rw [add_comm]
    rw [hΔsub, hcomp, congrFun (laplacian_comp_smul_right R (fun w ↦ u (w + x₀))) y,
      congrFun (laplacian_comp_add_right u x₀) (R • y), smul_eq_mul, abs_mul,
      abs_of_nonneg (sq_nonneg R), add_comm (R • y)]
    exact mul_le_mul_of_nonneg_left (huF (x₀ + R • y) (hmaps hy)) (sq_nonneg R)
  have hdiffv : DifferentiableAt ℝ v 0 :=
    (hv_cd.differentiableOn (by norm_num)).differentiableAt (ball_mem_nhds 0 one_pos)
  have hfv_norm : ‖fderiv ℝ v 0‖ ≤ C * (M₀ + R ^ 2 * M_F) :=
    norm_fderiv_zero_le_of_norm_sub_le (by norm_num) (by positivity) hdiffv
      (hbd hM₀ (mul_nonneg (sq_nonneg R) hMF) hv_cd hv0 hvΔ)
  have hdiffu : DifferentiableAt ℝ u x₀ :=
    (hu.differentiableOn (by norm_num)).differentiableAt (ball_mem_nhds x₀ hR)
  have hfv_eq : fderiv ℝ v 0 = R • fderiv ℝ u x₀ := by
    have hdu0 : HasFDerivAt u (fderiv ℝ u (x₀ + R • (0 : E))) (x₀ + R • (0 : E)) := by
      simpa only [smul_zero, add_zero] using hdiffu.hasFDerivAt
    have h1 := hdu0.comp 0 (((hasFDerivAt_id (0 : E)).const_smul R).const_add x₀)
    exact ((h1.sub_const (u x₀)).congr_fderiv (by ext w; simp)).fderiv
  rw [hfv_eq, norm_smul, Real.norm_of_nonneg hR.le] at hfv_norm
  calc ‖fderiv ℝ u x₀‖ = (R * ‖fderiv ℝ u x₀‖) / R := (mul_div_cancel_left₀ _ hR.ne').symm
    _ ≤ (C * (M₀ + R ^ 2 * M_F)) / R := div_le_div_of_nonneg_right hfv_norm hR.le
    _ = C * (M₀ / R + R * M_F) := by field_simp [hR.ne']

/-- **Interior supremum-based gradient estimate for Poisson's equation.** For `n ≥ 3`, there
exists `C > 0` depending only on `n` such that every `C²` function `u` on `ball x₀ R` (`0 < R`)
with `|u y| ≤ M₀` and `|Δ u y| ≤ M_F` on `ball x₀ R` satisfies
`‖fderiv ℝ u x₀‖ ≤ C * (M₀ / R + R * M_F)`. -/
theorem exists_norm_fderiv_le_of_abs_le_laplacian_bound_ball (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {R M₀ M_F : ℝ},
      0 < R → 0 ≤ M₀ → 0 ≤ M_F →
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 2 u (ball x₀ R) →
        (∀ y ∈ ball x₀ R, |u y| ≤ M₀) → (∀ y ∈ ball x₀ R, |Δ u y| ≤ M_F) →
        ‖fderiv ℝ u x₀‖ ≤ C * (M₀ / R + R * M_F) := by
  obtain ⟨C, hC, hosc⟩ := exists_norm_fderiv_le_of_laplacian_bound_ball_osc n hn
  refine ⟨2 * C, by linarith, fun {x₀ R M₀ M_F} hR hM₀ hMF {u} hu hu0 huF ↦ ?_⟩
  have h1 := hosc hR (M₀ := 2 * M₀) (by linarith) hMF hu
    (fun y hy ↦ (abs_sub _ _).trans (by linarith [hu0 y hy, hu0 x₀ (mem_ball_self hR)])) huF
  calc ‖fderiv ℝ u x₀‖ ≤ C * ((2 * M₀) / R + R * M_F) := h1
    _ ≤ 2 * C * (M₀ / R + R * M_F) := by
        rw [mul_div_assoc]; linarith [mul_nonneg hC.le (mul_nonneg hR.le hMF)]

/-- **Punctured derivative decay under a subcritical Laplacian singularity.** For `n ≥ 3`, if `u`
is continuous at `0`, `C²` on a punctured ball `ball 0 r₀ \ {0}` (`r₀ > 0`), and satisfies
`|Δ u x| ≤ C₀ * ‖x‖ ^ σ` with `C₀ ≥ 0` and `σ > -2` on `ball 0 r₀ \ {0}`, then
`‖x‖ * ‖fderiv ℝ u x‖ → 0` as `x → 0` in `𝓝[≠] 0`. -/
theorem isLittleO_fderiv_norm_inv_of_laplacian_rpow_bound {n : ℕ} (hn : 3 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {r₀ C₀ σ : ℝ} (hr₀ : 0 < r₀) (hC₀ : 0 ≤ C₀)
    (hσ : -2 < σ) (hu_cont : ContinuousAt u 0)
    (hu_cd : ContDiffOn ℝ 2 u (ball 0 r₀ \ {0}))
    (hΔ : ∀ x ∈ ball 0 r₀ \ {0}, |Δ u x| ≤ C₀ * ‖x‖ ^ σ) :
    Tendsto (fun x ↦ ‖x‖ * ‖fderiv ℝ u x‖) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨C, hC, hosc⟩ := exists_norm_fderiv_le_of_laplacian_bound_ball_osc n hn
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, huδ₁⟩ := Metric.tendsto_nhds_nhds.1 hu_cont.tendsto (ε / (8 * C)) (by positivity)
  let Kσ : ℝ := max ((1 / 2 : ℝ) ^ σ) ((3 / 2 : ℝ) ^ σ)
  have hKσ : 0 < Kσ := lt_max_of_lt_left (Real.rpow_pos_of_pos (by norm_num) σ)
  let A : ℝ := C * C₀ * Kσ / 2
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hσ2 : 0 < σ + 2 := by linarith
  have hrpow_lim : Tendsto (fun t : ℝ ↦ A * t ^ (σ + 2)) (𝓝 0) (𝓝 0) := by
    have ht : ContinuousAt (fun t : ℝ ↦ A * t ^ (σ + 2)) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hσ2.le))
    simpa [Real.zero_rpow hσ2.ne'] using ht.tendsto
  obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.tendsto_nhds_nhds.1 hrpow_lim (ε / 2) (by positivity)
  refine ⟨min (min (2 / 3 * r₀) (2 / 3 * δ₁)) δ₂, by positivity, fun {x} hx0 hxδ ↦ ?_⟩
  rw [mem_compl_singleton_iff] at hx0
  rw [dist_zero_right] at hxδ
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxr₀ : ‖x‖ < 2 / 3 * r₀ := hxδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hxδ₁ : ‖x‖ < 2 / 3 * δ₁ := hxδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hxδ₂ : ‖x‖ < δ₂ := hxδ.trans_le (min_le_right _ _)
  have hnorm_bounds : ∀ {y}, y ∈ ball x (‖x‖ / 2) → 1 / 2 * ‖x‖ < ‖y‖ ∧ ‖y‖ < 3 / 2 * ‖x‖ :=
    fun {y} hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy
      have ha : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa only [add_sub_cancel] using norm_add_le x (y - x)
      have hs : ‖x‖ - ‖y‖ ≤ ‖y - x‖ := by simpa only [norm_sub_rev] using norm_sub_norm_le x y
      exact ⟨by linarith, by linarith⟩
  have hsub : ball x (‖x‖ / 2) ⊆ ball 0 r₀ \ {0} := fun y hy ↦ by
    obtain ⟨hlo, hhi⟩ := hnorm_bounds hy
    exact ⟨by rw [mem_ball_zero_iff]; linarith,
      by rw [mem_singleton_iff]; exact norm_pos_iff.1 (by linarith)⟩
  have hosc_bd : ∀ y ∈ ball x (‖x‖ / 2), |u y - u x| ≤ ε / (4 * C) := fun y hy ↦ by
    have hyu := @huδ₁ y (by rw [dist_zero_right]; linarith [(hnorm_bounds hy).2])
    have hxu := @huδ₁ x (by rw [dist_zero_right]; linarith)
    rw [Real.dist_eq] at hyu hxu
    have hsum : ε / (8 * C) + ε / (8 * C) = ε / (4 * C) := by field_simp; ring
    exact (abs_sub_le (u y) (u 0) (u x)).trans (by rw [abs_sub_comm (u 0) (u x)]; linarith)
  have hΔ_bd : ∀ y ∈ ball x (‖x‖ / 2), |Δ u y| ≤ C₀ * Kσ * ‖x‖ ^ σ := fun y hy ↦ by
    obtain ⟨hlo, hhi⟩ := hnorm_bounds hy
    have hrpow_y : ‖y‖ ^ σ ≤ Kσ * ‖x‖ ^ σ := by
      rcases le_or_gt 0 σ with hσ_nn | hσ_neg
      · calc ‖y‖ ^ σ ≤ (3 / 2 * ‖x‖) ^ σ := Real.rpow_le_rpow (norm_nonneg y) hhi.le hσ_nn
          _ = (3 / 2 : ℝ) ^ σ * ‖x‖ ^ σ := Real.mul_rpow (by norm_num) hxpos.le
          _ ≤ Kσ * ‖x‖ ^ σ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · calc ‖y‖ ^ σ ≤ (1 / 2 * ‖x‖) ^ σ :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hlo.le hσ_neg.le
          _ = (1 / 2 : ℝ) ^ σ * ‖x‖ ^ σ := Real.mul_rpow (by norm_num) hxpos.le
          _ ≤ Kσ * ‖x‖ ^ σ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    exact (hΔ y (hsub hy)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrpow_y hC₀)
  have hgrad := hosc (half_pos hxpos) (by positivity) (by positivity) (hu_cd.mono hsub)
    hosc_bd hΔ_bd
  have hmul : ‖x‖ * ‖fderiv ℝ u x‖ ≤ ε / 2 + A * ‖x‖ ^ (σ + 2) := by
    calc ‖x‖ * ‖fderiv ℝ u x‖
        ≤ ‖x‖ * (C * ((ε / (4 * C)) / (‖x‖ / 2) + (‖x‖ / 2) * (C₀ * Kσ * ‖x‖ ^ σ))) :=
          mul_le_mul_of_nonneg_left hgrad hxpos.le
      _ = ε / 2 + A * (‖x‖ * (‖x‖ * ‖x‖ ^ σ)) := by
          dsimp [A]; field_simp [hC.ne', hxpos.ne']; ring
      _ = ε / 2 + A * ‖x‖ ^ (σ + 2) := by
          congr 2; rw [show σ + 2 = (σ + 1) + 1 by ring, Real.rpow_add_one hxpos.ne',
            Real.rpow_add_one hxpos.ne']; ring
  have htail : A * ‖x‖ ^ (σ + 2) < ε / 2 := by
    have h2 := @hδ₂_bd ‖x‖ (by simpa [Real.dist_eq, abs_of_nonneg hxpos.le] using hxδ₂)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hA0 (Real.rpow_nonneg hxpos.le _))] at h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

section Witnesses

private def coordLinear : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single 0 1)

private lemma coordLinear_norm_single : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by
  simp [PiLp.norm_single]

private lemma coordLinear_laplacian_and_fderiv :
    ContDiff ℝ 2 (coordLinear : EuclideanSpace ℝ (Fin 3) → ℝ) ∧
      (∀ y, Δ (coordLinear : EuclideanSpace ℝ (Fin 3) → ℝ) y = 0) ∧
      ‖fderiv ℝ (coordLinear : EuclideanSpace ℝ (Fin 3) → ℝ) 0‖ = 1 := by
  refine ⟨coordLinear.contDiff, fun y ↦ ?_, ?_⟩
  · have hfd : fderiv ℝ (coordLinear : EuclideanSpace ℝ (Fin 3) → ℝ) = fun _ ↦ coordLinear :=
      funext fun _ ↦ coordLinear.fderiv
    rw [laplacian_eq_traceL, hfd, fderiv_const_apply, map_zero]
  · rw [coordLinear.fderiv]
    simp [coordLinear, innerSL_apply_norm]

/-- **Positive non-harmonic witness on `ℝ³`.** The quadratic radial function `u x = ‖x‖ ^ 2`
on `EuclideanSpace ℝ (Fin 3)` is globally `C²` with constant nonzero Laplacian `6`, gradient
norm `2` at `e₀`, explicit oscillation bound `R * (2 + R)` on `ball e₀ R`, and satisfies the
punctured derivative decay conclusion `‖x‖ * ‖fderiv ℝ u x‖ → 0` as `x → 0`. -/
theorem norm_sq_three_laplacian_and_fderiv :
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ 2
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    ContDiff ℝ 2 u ∧ (∀ y, Δ u y = 6) ∧ ‖fderiv ℝ u e₀‖ = 2 ∧
      (∀ {R : ℝ}, 0 < R → ∀ y ∈ ball e₀ R, |u y - u e₀| ≤ R * (2 + R)) ∧
      Tendsto (fun x ↦ ‖x‖ * ‖fderiv ℝ u x‖) (𝓝[≠] 0) (𝓝 0) := by
  intro u e₀
  have he₀ : ‖e₀‖ = 1 := coordLinear_norm_single
  have hu_cd : ContDiff ℝ 2 u := contDiff_norm_sq ℝ
  have hu_Δ : ∀ y, Δ u y = 6 := fun y ↦ by
    rw [show u = fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2 from rfl, laplacian_norm_sq,
      finrank_euclideanSpace_fin]; norm_num
  have hu_fd : ‖fderiv ℝ u e₀‖ = 2 := by
    have hfd := (hasStrictFDerivAt_norm_sq e₀).hasFDerivAt.fderiv
    change fderiv ℝ u e₀ = (2 : ℕ) • innerSL ℝ e₀ at hfd
    rw [hfd, two_smul, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num),
      innerSL_apply_norm, he₀, mul_one]
  have hu_osc : ∀ {R : ℝ}, 0 < R → ∀ y ∈ ball e₀ R, |u y - u e₀| ≤ R * (2 + R) :=
    fun {R} hR y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy
      have hdiff : |‖y‖ - ‖e₀‖| ≤ R := (abs_norm_sub_norm_le y e₀).trans hy.le
      have hsum : ‖y‖ + ‖e₀‖ ≤ 2 + R := by linarith [norm_sub_norm_le y e₀]
      rw [show |u y - u e₀| = |‖y‖ - ‖e₀‖| * (‖y‖ + ‖e₀‖) by
        dsimp [u]; rw [show ‖y‖ ^ 2 - ‖e₀‖ ^ 2 = (‖y‖ - ‖e₀‖) * (‖y‖ + ‖e₀‖) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg e₀))]]
      exact mul_le_mul hdiff hsum (by positivity) hR.le
  have hu_decay : Tendsto (fun x ↦ ‖x‖ * ‖fderiv ℝ u x‖) (𝓝[≠] 0) (𝓝 0) :=
    isLittleO_fderiv_norm_inv_of_laplacian_rpow_bound (by norm_num) one_pos
      (by norm_num : (0 : ℝ) ≤ 6) (by norm_num : (-2 : ℝ) < 0) hu_cd.continuous.continuousAt
      hu_cd.contDiffOn (fun x _ ↦ by rw [hu_Δ x, Real.rpow_zero, mul_one]; norm_num)
  exact ⟨hu_cd, hu_Δ, hu_fd, hu_osc, hu_decay⟩

/-- **Sharpness witness: necessity of the oscillation term `M₀ / R`.** On
`EuclideanSpace ℝ (Fin 3)`, the linear harmonic function `u x = ⟪e₀, x⟫` has `Δ u = 0` and
`‖fderiv ℝ u 0‖ = 1`, so no constant `C` can bound `‖fderiv ℝ u 0‖ ≤ C * (R * M_F)` from
`|Δ u| ≤ M_F` alone. -/
theorem not_exists_norm_fderiv_le_without_osc_term :
    ¬ ∃ C : ℝ, ∀ {R M_F : ℝ}, 0 < R → 0 ≤ M_F →
      ∀ {u : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiffOn ℝ 2 u (ball 0 R) →
        (∀ y ∈ ball 0 R, |Δ u y| ≤ M_F) → ‖fderiv ℝ u 0‖ ≤ C * (R * M_F) := by
  rintro ⟨C, hC⟩
  obtain ⟨hcd, hΔ, hfd⟩ := coordLinear_laplacian_and_fderiv
  have h := hC one_pos le_rfl hcd.contDiffOn (fun y _ ↦ by simp [hΔ y])
  rw [hfd, mul_zero, mul_zero] at h; linarith

/-- **Sharpness witness: necessity of the inverse-radius scaling `M₀ / R`.** On
`EuclideanSpace ℝ (Fin 3)`, testing `u x = ⟪e₀, x⟫` on `ball 0 R` with `R → 0⁺` (`M₀ = R`,
`M_F = 0`, `‖fderiv ℝ u 0‖ = 1`) refutes any bound of the form `C * (M₀ + R * M_F)`. -/
theorem not_exists_norm_fderiv_le_without_inv_radius :
    ¬ ∃ C : ℝ, ∀ {R M₀ M_F : ℝ}, 0 < R → 0 ≤ M₀ → 0 ≤ M_F →
      ∀ {u : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiffOn ℝ 2 u (ball 0 R) →
        (∀ y ∈ ball 0 R, |u y - u 0| ≤ M₀) → (∀ y ∈ ball 0 R, |Δ u y| ≤ M_F) →
        ‖fderiv ℝ u 0‖ ≤ C * (M₀ + R * M_F) := by
  rintro ⟨C, hC⟩
  obtain ⟨hcd, hΔ, hfd⟩ := coordLinear_laplacian_and_fderiv
  let R : ℝ := (|C| + 2)⁻¹
  have hR : 0 < R := inv_pos.2 (by positivity)
  have hu_osc : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      |(coordLinear : EuclideanSpace ℝ (Fin 3) → ℝ) y -
        (coordLinear : EuclideanSpace ℝ (Fin 3) → ℝ) 0| ≤ R := fun y hy ↦ by
    rw [mem_ball_zero_iff] at hy
    calc |coordLinear y - coordLinear 0|
        = |⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), y - 0⟫_ℝ| := by simp [coordLinear]
      _ ≤ ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ * ‖y - 0‖ := abs_real_inner_le_norm _ _
      _ ≤ R := by rw [coordLinear_norm_single, sub_zero, one_mul]; exact hy.le
  have h := hC hR hR.le le_rfl hcd.contDiffOn hu_osc (fun y _ ↦ by simp [hΔ y])
  rw [hfd, mul_zero, add_zero] at h
  have hCR : C * R ≤ |C| * R := mul_le_mul_of_nonneg_right (le_abs_self C) hR.le
  have hlt : |C| * R < 1 := by dsimp [R]; rw [mul_inv_lt_iff₀ (by positivity)]; linarith
  linarith

end Witnesses

end InnerProductSpace

end
