/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.DirichletClosure

import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Variational
import PaperLib.Analysis.Sobolev.Duality.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Screened $p$-Laplace Absorption for $W^{-1,p'}_+(\Omega)$ Measures

This module proves the screened $p$-Laplace absorption lemma for finite $p$-capacity diffuse
nonnegative measures $\nu \in W^{-1,p'}_+(\Omega)$ on bounded open domains
$\Omega \subseteq \mathbb{R}^N$ ($N \ge 1$, $1 < p$): given $\nu = -\mathrm{div}\,g_0$ with
$g_0 \in L^{p/(p-1)}(\Omega; \mathbb{R}^N)$ and $\varepsilon > 0$, solving
$-\Delta_p w_\gamma + \gamma |w_\gamma|^{p-2} w_\gamma = \nu$ in $W_0^{1,p}(\Omega)$ for large
$\gamma > 0$ absorbs the flux into $f_\gamma := \gamma (w_\gamma^+)^{p-1} \ge 0$ in
$L^1(\Omega) \cap L^{p/(p-1)}(\Omega)$ with $\int_\Omega f_\gamma\,dx \le \nu(\Omega)$ and
residual flux $\|g_\gamma\|_{L^{p/(p-1)}(\Omega)} \le \varepsilon$.

## Main declarations

* `TauCeti.PDE.exists_screened_divergence_absorption`: screened $p$-Laplace absorption for finite
  $p$-capacity diffuse nonnegative measures in $W^{-1,p'}(\Omega)$.
* `TauCeti.PDE.exists_nontrivial_screened_divergence_absorption_witness`: active non-vacuity
  witness on the Euclidean unit ball in $\mathbb{R}^2$.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise Topology

namespace TauCeti.PDE

section ScreenedHelpers

private lemma holderConjugate_ofReal_conj {p : ℝ} (hp : 1 < p) :
    (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < p / (p - 1) := div_pos hp_pos (sub_pos.mpr hp)
  rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hp_pos,
    ← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_add (by positivity) (by positivity),
    (real_holderConjugate_conj hp).inv_add_inv_eq_one, ENNReal.ofReal_one]

private lemma isSignedCapacityDecomp_of_diffuse_rep {N : ℕ} {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {ν : Measure (EuclideanSpace ℝ (Fin N))}
    {g₀ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hν_lt : ν Ω < ⊤) (hν_diff : IsPCapDiffuseOn p Ω ν) (hrep : HasDivergenceRepOn p Ω ν 0 g₀) :
    IsSignedCapacityDecomp p Ω ν 0 0 0 0 g₀ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hν_fin : IsFiniteMeasure (ν.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hν_lt⟩
  have hdecomp : IsCapacityDecomp p Ω ν ν 0 0 g₀ :=
    isCapacityDecomp_iff.mpr ⟨by simp, hν_fin, by rw [Measure.restrict_zero]; infer_instance,
      hν_diff, hrep, isPCapConcentratedOn_zero hp_pos Ω⟩
  exact hdecomp.toSigned hp_pos

private lemma hasDerivAt_valueEnergy_line {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
    {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (u w : W1p m U p) :
    HasDerivAt (fun t : ℝ ↦ ‖W1p.value (u + t • w)‖ ^ p.toReal / p.toReal)
      (∫ x, pLaplaceVec p.toReal (W1p.value u x) * W1p.value w x ∂m.restrict U) 0 := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  have hq0 : ENNReal.conjExponent p ≠ 0 :=
    ENNReal.HolderConjugate.ne_zero (ENNReal.conjExponent p) p
  have hq_top : ENNReal.conjExponent p ≠ ∞ :=
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt (ENNReal.conjExponent p) p).mpr hp1).ne
  have hq_eq : (ENNReal.conjExponent p).toReal = p.toReal / (p.toReal - 1) :=
    (ENNReal.HolderConjugate.toReal (q := ENNReal.conjExponent p) hp_gt).conjugate_eq
  set a := W1p.value u; set b := W1p.value w
  let F : ℝ → E → ℝ := fun t x ↦ ‖a x + t • b x‖ ^ p.toReal / p.toReal
  let F' : ℝ → E → ℝ := fun t x ↦ ⟪pLaplaceVec p.toReal (a x + t • b x), b x⟫_ℝ
  let bound : E → ℝ := fun x ↦ (‖a x‖ + ‖b x‖) ^ (p.toReal - 1) * ‖b x‖
  have hline_eq : (fun t : ℝ ↦ ‖W1p.value (u + t • w)‖ ^ p.toReal / p.toReal) =
      fun t : ℝ ↦ ∫ x, F t x ∂m.restrict U := funext fun t ↦ by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.value (u + t • w)), ← integral_div]
    have hlin : W1p.value (u + t • w) = a + t • b := by
      rw [← W1p.valueL_apply, map_add, map_smul, W1p.valueL_apply, W1p.valueL_apply]
    refine integral_congr_ae ?_; rw [hlin]
    filter_upwards [Lp.coeFn_add a (t • b), Lp.coeFn_smul t b] with x hx1 hx2
    dsimp only [F]; rw [hx1, Pi.add_apply, hx2, Pi.smul_apply]
  have hcont_p : Continuous (fun r : ℝ ↦ r ^ p.toReal / p.toReal) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).div_const p.toReal
  have hcont_p1 : Continuous (fun r : ℝ ↦ r ^ (p.toReal - 1)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp_gt).le
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) (m.restrict U) :=
    Eventually.of_forall fun t ↦ hcont_p.comp_aestronglyMeasurable
      (((Lp.aestronglyMeasurable a).add ((Lp.aestronglyMeasurable b).const_smul t)).norm)
  have hF_int : Integrable (F 0) (m.restrict U) := by
    simpa [F] using ((Lp.memLp a).integrable_norm_rpow hp0 hp_top).div_const p.toReal
  have hF'_meas : AEStronglyMeasurable (F' 0) (m.restrict U) := by
    have h0 : F' 0 = fun x ↦ ⟪pLaplaceVec p.toReal (a x), b x⟫_ℝ := funext fun x ↦ by simp [F']
    rw [h0]; exact ((continuous_pLaplaceVec hp_gt).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable a)).inner (Lp.aestronglyMeasurable b)
  have hbound_int : Integrable bound (m.restrict U) := by
    have hsum_mem : MemLp (fun x ↦ ‖a x‖ + ‖b x‖) p (m.restrict U) :=
      (Lp.memLp a).norm.add (Lp.memLp b).norm
    have hrpow_mem : MemLp (fun x ↦ (‖a x‖ + ‖b x‖) ^ (p.toReal - 1))
        (ENNReal.conjExponent p) (m.restrict U) := by
      rw [← integrable_norm_rpow_iff
        (hcont_p1.comp_aestronglyMeasurable hsum_mem.aestronglyMeasurable) hq0 hq_top]
      have heq : (fun x ↦ ‖(‖a x‖ + ‖b x‖) ^ (p.toReal - 1)‖ ^
            (ENNReal.conjExponent p).toReal) = fun x ↦ ‖‖a x‖ + ‖b x‖‖ ^ p.toReal := by
        funext x; have hnn : 0 ≤ ‖a x‖ + ‖b x‖ := by positivity
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _), Real.norm_of_nonneg hnn, hq_eq,
          ← Real.rpow_mul hnn, mul_div_cancel₀ _ (sub_pos.mpr hp_gt).ne']
      rw [heq]; exact hsum_mem.integrable_norm_rpow hp0 hp_top
    exact hrpow_mem.integrable_mul (Lp.memLp b).norm
  have hdiff : ∀ᵐ x ∂m.restrict U, ∀ t ∈ ball (0 : ℝ) 1, HasDerivAt (F · x) (F' t x) t :=
    Eventually.of_forall fun x t _ ↦ by
      have hpath : HasDerivAt (fun s : ℝ ↦ a x + s • b x) (b x) t := by
        simpa using ((hasDerivAt_id t).smul_const (b x)).const_add (a x)
      refine (((hasFDerivAt_norm_rpow (a x + t • b x) hp_gt).comp_hasDerivAt t hpath).div_const
        p.toReal).congr_deriv ?_
      simp only [F', pLaplaceVec_def, smul_apply, innerSL_apply_apply, RCLike.inner_apply,
        conj_trivial, smul_eq_mul]; field_simp [hp_pos.ne']
  have hbound : ∀ᵐ x ∂m.restrict U, ∀ t ∈ ball (0 : ℝ) 1, ‖F' t x‖ ≤ bound x :=
    Eventually.of_forall fun x t ht ↦ by
      rw [Real.norm_eq_abs]
      refine (abs_inner_pLaplaceVec_le hp_gt _ _).trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) ?_ (sub_pos.mpr hp_gt).le) (norm_nonneg _))
      refine (norm_add_le (a x) (t • b x)).trans (add_le_add_right ?_ _)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp ht).le
  rw [hline_eq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds (0 : ℝ) zero_lt_one)
    hF_meas hF_int hF'_meas hbound hbound_int hdiff).2.congr_deriv ?_
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [F', RCLike.inner_apply, mul_comm])

private lemma memLp_pLaplaceVec_value {N : ℕ} {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {U : Opens (EuclideanSpace ℝ (Fin N))} (u : W1p volume U (ENNReal.ofReal p)) :
    MemLp (fun x ↦ pLaplaceVec p (W1p.value u x))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < p / (p - 1) := div_pos hp_pos (sub_pos.mpr hp)
  rw [← integrable_norm_rpow_iff
    ((continuous_pLaplaceVec hp).comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.value u)))
    (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top]
  have hnorm_eq : (fun x ↦ ‖pLaplaceVec p (W1p.value u x)‖ ^
        (ENNReal.ofReal (p / (p - 1))).toReal) =
      fun x ↦ ‖W1p.value u x‖ ^ (ENNReal.ofReal p).toReal := funext fun x ↦ by
    rw [norm_pLaplaceVec hp, ENNReal.toReal_ofReal hq_pos.le, ENNReal.toReal_ofReal hp_pos.le,
      ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ (sub_pos.mpr hp).ne']
  rw [hnorm_eq]
  exact (Lp.memLp (W1p.value u)).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top

private lemma exists_supportsPPoincare_of_isBounded {N : ℕ} [NeZero N]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] : ∃ C_P : ℝ, SupportsPPoincare volume ⟨Ω, hΩ⟩ p C_P := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
    obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
    exact ⟨2 * (max R 0 + 1), supportsPPoincare_of_subset_ball (by positivity)
      (hR.trans (Metric.closedBall_subset_ball (by linarith [le_max_left R 0])))⟩

private lemma exists_screened_w1p_sol {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E}
    [m.IsAddHaarMeasure] {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {C_P : ℝ} (hP : SupportsPPoincare m U p C_P) (L : StrongDual ℝ (W1p m U p))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ w : W1p m U p, w ∈ w1p0Submodule m U p ∧
      ∀ v : W1p m U p, v ∈ w1p0Submodule m U p →
        pLaplacePairing w v +
          γ * ∫ x in (U : Set E), pLaplaceVec p.toReal (W1p.value w x) * W1p.value v x ∂m =
        L v := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  let C : Set (W1p m U p) := (w1p0Submodule m U p : Set (W1p m U p))
  have hC_closed : IsClosed C := (w1p0Submodule m U p).isClosed
  have hC_conv : Convex ℝ C := (w1p0Submodule m U p).toSubmodule.convex
  let valEnergy : W1p m U p → ℝ := fun v ↦ ‖W1p.value v‖ ^ p.toReal / p.toReal
  let J : W1p m U p → ℝ := fun v ↦ pDirichletEnergy v + γ * valEnergy v - L v
  have hval_cont : Continuous valEnergy :=
    (((W1p.valueL (mu := m) (Omega := U) (p := p)).continuous.congr
      fun v ↦ W1p.valueL_apply v).norm.rpow_const fun _ ↦ Or.inr hp_pos.le).div_const p.toReal
  have hval_conv : ConvexOn ℝ univ valEnergy := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩; simp only [valEnergy, smul_eq_mul]
    have htri : ‖W1p.value (a • u + b • v)‖ ≤ a * ‖W1p.value u‖ + b * ‖W1p.value v‖ := by
      rw [← W1p.valueL_apply, map_add, map_smul, map_smul, W1p.valueL_apply, W1p.valueL_apply]
      exact (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hrpow : ‖W1p.value (a • u + b • v)‖ ^ p.toReal ≤
        a * ‖W1p.value u‖ ^ p.toReal + b * ‖W1p.value v‖ ^ p.toReal := by
      simpa only [smul_eq_mul] using (Real.rpow_le_rpow (norm_nonneg _) htri hp_pos.le).trans
        ((convexOn_rpow hp_gt.le).2 (norm_nonneg _) (norm_nonneg _) ha hb hab)
    exact (div_le_div_of_nonneg_right hrpow hp_pos.le).trans_eq (by ring)
  have hJ_cont : Continuous J :=
    ((continuous_pDirichletEnergy hp_top).add (continuous_const.mul hval_cont)).sub L.continuous
  have hJ_conv : ConvexOn ℝ C J := by
    refine ⟨hC_conv, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have h1 := (convexOn_univ_pDirichletEnergy hp_top).2 (mem_univ u) (mem_univ v) ha hb hab
    have h2 := hval_conv.2 (mem_univ u) (mem_univ v) ha hb hab
    simp only [J, smul_eq_mul, map_add, map_smul] at h1 h2 ⊢; nlinarith
  have hJ_wlsc : IsWeakSeqLowerSemicontinuousOn (fun v ↦ (J v : EReal)) C :=
    hJ_conv.isWeakSeqLowerSemicontinuousOn_coe hC_closed hJ_cont.continuousOn.lowerSemicontinuousOn
  have hJ_coerc : IsNormCoerciveOn (fun v ↦ (J v : EReal)) C := by
    have hC1_pos : 0 < 1 + C_P := by linarith [(supportsPPoincare_iff.mp hP).1]
    set c₀ : ℝ := 1 / (p.toReal * (1 + C_P) ^ p.toReal)
    have hgrowth : ∀ v ∈ C, ((c₀ * ‖v‖ ^ p.toReal - 0 : ℝ) : EReal) ≤
        ((pDirichletEnergy v + γ * valEnergy v : ℝ) : EReal) := fun v hv ↦ by
      refine EReal.coe_le_coe_iff.mpr ?_
      have hpoin : ‖v‖ ^ p.toReal ≤ (1 + C_P) ^ p.toReal * ‖W1p.gradient v‖ ^ p.toReal :=
        (Real.rpow_le_rpow (norm_nonneg v) (hP.norm_le_one_add_mul_norm_gradient hv)
          hp_pos.le).trans_eq (Real.mul_rpow hC1_pos.le (norm_nonneg _))
      have hE_ge : c₀ * ‖v‖ ^ p.toReal ≤ pDirichletEnergy v := by
        rw [pDirichletEnergy_def]; dsimp only [c₀]
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : 0 < p.toReal * (1 + C_P) ^ p.toReal)]
        exact hpoin.trans_eq (by field_simp [hp_pos.ne'])
      have hval_nn : 0 ≤ γ * valEnergy v :=
        mul_nonneg hγ.le (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hp_pos.le)
      linarith
    exact (TauCeti.isNormCoerciveOn_add_strongDual_of_rpow_norm_le (by positivity : 0 < c₀)
      hp_gt hgrowth (-L)).mono fun v _ ↦ by simp [J, sub_eq_add_neg]
  obtain ⟨w, hwC, hmin, -⟩ :=
    TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn (E := W1p m U p)
      (W1p.surjective_inclusionInDoubleDual hp1 hp_top) ⟨0, Submodule.zero_mem _⟩
      (hC_closed.isWeakSeqClosed_of_convex hC_conv) hJ_wlsc (Or.inr hJ_coerc)
  refine ⟨w, hwC, fun v hvC ↦ ?_⟩
  have hge_zero : ∀ ψ ∈ C,
      0 ≤ pLaplacePairing w ψ +
        γ * (∫ x in (U : Set E), pLaplaceVec p.toReal (W1p.value w x) * W1p.value ψ x ∂m) -
        L ψ := fun ψ hψC ↦ by
    let h : ℝ → ℝ := fun t ↦ J (w + t • ψ)
    have hd1 := hasDerivAt_pDirichletEnergy_line hp1 hp_top w ψ
    have hd2 := (hasDerivAt_valueEnergy_line hp1 hp_top w ψ).const_mul γ
    have hd3 : HasDerivAt (fun t : ℝ ↦ L (w + t • ψ)) (L ψ) 0 := by
      have heq : (fun t : ℝ ↦ L (w + t • ψ)) = fun t : ℝ ↦ L w + t * L ψ := funext fun t ↦ by
        simp [map_add, map_smul, smul_eq_mul]
      rw [heq]; simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (L ψ)).const_add (L w)
    have hd : HasDerivAt h
        (pLaplacePairing w ψ +
          γ * (∫ x in (U : Set E), pLaplaceVec p.toReal (W1p.value w x) * W1p.value ψ x ∂m) -
          L ψ) 0 := (hd1.add hd2).sub hd3
    have hmin_t : ∀ t : ℝ, h 0 ≤ h t := fun t ↦ by
      simpa [h] using EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hmin (w + t • ψ)
        (Submodule.add_mem _ hwC (Submodule.smul_mem _ t hψC)))
    have hslope_nonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (t - 0)⁻¹ • (h t - h 0) :=
      eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun t (ht : 0 < t) ↦ by
        simp only [sub_zero, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hmin_t t))
    exact ge_of_tendsto hd.tendsto_slope_zero_right
      (by simpa [slope_def_module] using hslope_nonneg)
  have h1 := hge_zero v hvC; have h2 := hge_zero (-v) (Submodule.neg_mem _ hvC)
  have hneg_int : ∫ x in (U : Set E), pLaplaceVec p.toReal (W1p.value w x) * W1p.value (-v) x ∂m =
      -(∫ x in (U : Set E), pLaplaceVec p.toReal (W1p.value w x) * W1p.value v x ∂m) := by
    rw [← integral_neg]; exact integral_congr_ae ((W1p.value_neg_ae v).mono fun x hx ↦ by
      simp only [hx, Pi.neg_apply, mul_neg])
  rw [pLaplacePairing_neg_right, map_neg, hneg_int, mul_neg] at h2; linarith

private lemma integral_inner_g0_nonneg_of_nonneg {N : ℕ} [NeZero N] {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {ν : Measure (EuclideanSpace ℝ (Fin N))}
    {g₀ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hν_lt : ν Ω < ⊤) (hν_diff : IsPCapDiffuseOn p Ω ν) (hrep : HasDivergenceRepOn p Ω ν 0 g₀)
    {z : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)}
    (hz : z ∈ w1p0Submodule volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p))
    (hz_nn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ W1p.value z x) :
    0 ≤ ∫ x in Ω, ⟪g₀ x, W1p.gradient z x⟫_ℝ ∂volume := by
  have hν_fin : IsFiniteMeasure (ν.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hν_lt⟩
  have hg₀_lp : MemLp g₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) :=
    (hasDivergenceRepOn_iff.mp hrep).2.1
  have hsigned := isSignedCapacityDecomp_of_diffuse_rep hp hν_lt hν_diff hrep
  obtain ⟨w, hw_meas, hw_ae, hw_hw⟩ := exists_hasWeakDirichletGrad_of_w1p0 hp hΩ hΩb ⟨z, hz⟩
  have hneg_zero_vol : (fun x ↦ max ((-w) x - 0) 0) =ᵐ[volume.restrict Ω]
      (0 : EuclideanSpace ℝ (Fin N) → ℝ) := by
    filter_upwards [hw_ae, hz_nn] with x h1 h2; simp [max_eq_right (neg_nonpos.mpr (h1.symm ▸ h2))]
  have hw_nn_ν : ∀ᵐ x ∂(ν.restrict Ω), 0 ≤ w x := by
    have h0 := (ae_eq_of_ae_eq hp hΩ hΩb ((hw_hw.neg hp hΩ).posPartAbove hp hΩ hΩb le_rfl)
      (hasWeakDirichletGrad_zero p Ω) hneg_zero_vol).2 ν hν_fin hν_diff
    filter_upwards [h0] with x hx
    simp only [Pi.neg_apply, sub_zero, Pi.zero_apply] at hx
    linarith [(le_max_left (-w x) 0).trans_eq hx]
  have htrunc_nonneg : ∀ n : ℕ,
      0 ≤ ∫ x in Ω, ⟪(if -(n : ℝ) ≤ w x ∧ w x ≤ (n : ℝ) then W1p.gradient z x else 0),
        g₀ x⟫_ℝ ∂volume := fun n ↦ by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpair := signedCapacityDecomp_pairing_of_hasWeakDirichletGrad hp hsigned
      (hw_hw.comp_symmTrunc hp hΩ hΩb hn) hn (fun x ↦ abs_symmTrunc_le hn (w x))
    simp only [Measure.restrict_zero, integral_zero_measure, sub_zero, Pi.zero_apply, zero_mul,
      integral_zero, zero_add] at hpair
    have hgrad_congr :
        ∫ x in Ω, ⟪Ω.indicator (fun x ↦ if -(n : ℝ) ≤ w x ∧ w x ≤ (n : ℝ) then
          Ω.indicator (W1p.gradient z :
            EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x else 0) x, g₀ x⟫_ℝ ∂volume =
        ∫ x in Ω, ⟪(if -(n : ℝ) ≤ w x ∧ w x ≤ (n : ℝ) then W1p.gradient z x else 0),
          g₀ x⟫_ℝ ∂volume :=
      integral_congr_ae ((ae_restrict_mem hΩ.measurableSet).mono fun x hx ↦ by
        simp [indicator_of_mem hx])
    rw [← hgrad_congr, ← hpair]
    refine integral_nonneg_of_ae (hw_nn_ν.mono fun x hx ↦ ?_)
    change (0 : ℝ) ≤ symmTrunc (n : ℝ) (w x)
    simpa only [symmTrunc_zero_right hn] using symmTrunc_mono (n : ℝ) hx
  have hgz_lp : MemLp (W1p.gradient z : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (ENNReal.ofReal p) (volume.restrict Ω) := Lp.memLp _
  have hdom_int : Integrable (fun x ↦ ‖W1p.gradient z x‖ * ‖g₀ x‖) (volume.restrict Ω) := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      integrable_inner_of_memLp hp hgz_lp.norm hg₀_lp.norm
  have htend : Tendsto (fun n : ℕ ↦
      ∫ x in Ω, ⟪(if -(n : ℝ) ≤ w x ∧ w x ≤ (n : ℝ) then W1p.gradient z x else 0),
        g₀ x⟫_ℝ ∂volume) atTop (𝓝 (∫ x in Ω, ⟪W1p.gradient z x, g₀ x⟫_ℝ ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖W1p.gradient z x‖ * ‖g₀ x‖)
      (fun n ↦ ?_) hdom_int (fun n ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · have hSm : MeasurableSet {x | -(n : ℝ) ≤ w x ∧ w x ≤ (n : ℝ)} :=
        (measurableSet_le measurable_const hw_meas).inter
          (measurableSet_le hw_meas measurable_const)
      have heq : (fun x ↦ ⟪(if -(n : ℝ) ≤ w x ∧ w x ≤ (n : ℝ) then W1p.gradient z x else 0),
          g₀ x⟫_ℝ) = {x | -(n : ℝ) ≤ w x ∧ w x ≤ (n : ℝ)}.indicator
            (fun x ↦ ⟪W1p.gradient z x, g₀ x⟫_ℝ) := by
        funext x; by_cases hx : -(n : ℝ) ≤ w x ∧ w x ≤ (n : ℝ) <;> simp [hx]
      rw [heq]; exact (hgz_lp.aestronglyMeasurable.inner hg₀_lp.aestronglyMeasurable).indicator hSm
    · split_ifs
      · simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm _ _
      · simp only [inner_zero_left, norm_zero]; positivity
    · obtain ⟨N₀, hN₀⟩ := exists_nat_gt |w x|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with n hn
      simp [abs_le.mp (hN₀.le.trans (Nat.cast_le.mpr hn))]
  simpa only [real_inner_comm] using ge_of_tendsto htend (Eventually.of_forall htrunc_nonneg)

private lemma integral_inner_gradient_eq_neg_integral_div {N : ℕ}
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hH_cd : ContDiff ℝ 1 H)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ_cs : HasCompactSupport φ) :
    let e := EuclideanSpace.basisFun (Fin N) ℝ
    ∫ x, ⟪H x, gradient φ x⟫_ℝ ∂volume =
      -∫ x, (∑ i : Fin N, fderiv ℝ (fun y ↦ H y i) x (e i)) * φ x ∂volume := by
  intro e
  have hc_hi : ∀ i : Fin N, ContDiff ℝ 1 (fun y ↦ H y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hH_cd
  have hpt : ∀ x, ⟪H x, gradient φ x⟫_ℝ = ∑ i : Fin N, H x i * fderiv ℝ φ x (e i) := fun x ↦ by
    rw [← e.sum_inner_mul_inner (H x) (gradient φ x)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [EuclideanSpace.inner_basisFun_real, real_inner_comm _ (e i), gradient,
        InnerProductSpace.toDual_symm_apply]
  have hint_prod : ∀ i : Fin N, Integrable (fun x ↦ H x i * fderiv ℝ φ x (e i)) volume := fun i ↦
    ((hc_hi i).continuous.mul ((hφ_cd.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport ((hφ_cs.fderiv_apply ℝ (e i)).mul_left)
  have hint_div : ∀ i : Fin N, Integrable
      (fun x ↦ fderiv ℝ (fun y ↦ H y i) x (e i) * φ x) volume := fun i ↦
    ((((hc_hi i).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hφ_cd.continuous).integrable_of_hasCompactSupport hφ_cs.mul_left
  simp_rw [hpt, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ ↦ hint_prod i, integral_finsetSum _ fun i _ ↦ hint_div i,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hint_div i) (hint_prod i)
    (((hc_hi i).continuous.mul hφ_cd.continuous).integrable_of_hasCompactSupport hφ_cs.mul_left)
    (fun x _ ↦ (hc_hi i).differentiable one_ne_zero x)
    (fun x _ ↦ hφ_cd.differentiable one_ne_zero x)
  linarith

private lemma integral_inner_eq_neg_integral_div_w1p0 {N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U : Opens (EuclideanSpace ℝ (Fin N))}
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hH_cd : ContDiff ℝ 1 H) (hH_cs : HasCompactSupport H)
    {v : W1p volume U p} (hv : v ∈ w1p0Submodule volume U p) :
    let e := EuclideanSpace.basisFun (Fin N) ℝ
    ∫ x in (U : Set (EuclideanSpace ℝ (Fin N))), ⟪H x, W1p.gradient v x⟫_ℝ ∂volume =
      -∫ x in (U : Set (EuclideanSpace ℝ (Fin N))),
        (∑ i : Fin N, fderiv ℝ (fun y ↦ H y i) x (e i)) * W1p.value v x ∂volume := by
  intro e
  set q := ENNReal.conjExponent p
  let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let divH : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ∑ i : Fin N, fderiv ℝ (fun y ↦ H y i) x (e i)
  have hc_hi : ∀ i : Fin N, ContDiff ℝ 1 (fun y ↦ H y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hH_cd
  have hcs_hi : ∀ i : Fin N, HasCompactSupport (fun y ↦ H y i) := fun i ↦
    HasCompactSupport.mono hH_cs fun x hx h0 ↦ hx (by simp [h0])
  have hH_lp : MemLp H q (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) :=
    (hH_cd.continuous.memLp_of_hasCompactSupport hH_cs).restrict _
  have hdivH_lp : MemLp divH q (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) :=
    memLp_finsetSum Finset.univ fun i _ ↦
      ((((hc_hi i).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).memLp_of_hasCompactSupport ((hcs_hi i).fderiv_apply ℝ (e i))).restrict _
  let Φ : W1p volume U p →L[ℝ] ℝ :=
    (((innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).lpPairing
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) q p (hH_lp.toLp H)).comp
        W1p.gradientL) +
    (((ContinuousLinearMap.mul ℝ ℝ).lpPairing
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) q p (hdivH_lp.toLp divH)).comp
        W1p.valueL)
  have hΦ_apply : ∀ u : W1p volume U p,
      Φ u = (∫ x in (U : Set (EuclideanSpace ℝ (Fin N))), ⟪H x, W1p.gradient u x⟫_ℝ ∂volume) +
        ∫ x in (U : Set (EuclideanSpace ℝ (Fin N))), divH x * W1p.value u x ∂volume := fun u ↦ by
    simp only [Φ, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.lpPairing_eq_integral, W1p.gradientL_apply, W1p.valueL_apply]
    congr 1
    · exact integral_congr_ae (hH_lp.coeFn_toLp.mono fun x hx ↦ by
        dsimp only; rw [hx, innerSL_apply_apply])
    · exact integral_congr_ae (hdivH_lp.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]; rfl)
  have htest : ∀ ψ : 𝓓(U, ℝ), W1p.ofTestFunctionₗ volume U p ψ ∈ {u | Φ u = 0} := fun ψ ↦ by
    change Φ (W1p.ofTestFunctionₗ volume U p ψ) = 0; rw [hΦ_apply]
    have h1 : ∫ x in (U : Set (EuclideanSpace ℝ (Fin N))),
          ⟪H x, W1p.gradient (W1p.ofTestFunctionₗ volume U p ψ) x⟫_ℝ ∂volume =
        ∫ x, ⟪H x, gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ ∂volume := by
      refine (integral_congr_ae ?_).trans (setIntegral_eq_integral_of_forall_compl_eq_zero
        fun x hx ↦ by simp [gradient, fderiv_of_notMem_tsupport ℝ fun h ↦ hx (ψ.tsupport_subset h)])
      rw [W1p.gradient_ofTestFunctionₗ]
      exact (gradientTestFunctionLp_apply_ae (mu := volume) (Omega := U) p ψ).mono
        fun x hx ↦ by dsimp only; rw [hx]
    have h2 : ∫ x in (U : Set (EuclideanSpace ℝ (Fin N))),
          divH x * W1p.value (W1p.ofTestFunctionₗ volume U p ψ) x ∂volume =
        ∫ x, divH x * ψ x ∂volume :=
      (integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := U)
        (p := p) ψ).mono fun x hx ↦ by rw [hx])).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (ψ.tsupport_subset h), mul_zero])
    rw [h1, h2]
    have hibp := integral_inner_gradient_eq_neg_integral_div hH_cd
      (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport
    dsimp only at hibp; linarith
  have hzero : Φ v = 0 :=
    w1p0Submodule_subset_of_isClosed (isClosed_singleton.preimage Φ.continuous) htest hv
  rw [hΦ_apply] at hzero; linarith

private lemma exists_smooth_compactSupport_eLpNorm_sub_le {N : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {g₀ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg₀ : MemLp g₀ (ENNReal.ofReal q) (volume.restrict Ω)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ 1 H ∧ HasCompactSupport H ∧
      (eLpNorm (fun x ↦ g₀ x - H x) (ENNReal.ofReal q) (volume.restrict Ω)).toReal ≤ δ := by
  set qE := ENNReal.ofReal q
  have hqE_ge : (1 : ℝ≥0∞) ≤ qE := ENNReal.one_le_ofReal.mpr hq
  let _ : Fact (1 ≤ qE) := ⟨hqE_ge⟩
  let G₀ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := Ω.indicator g₀
  have hG₀ : MemLp G₀ qE volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hg₀
  obtain ⟨H₁, hH₁_cs, hH₁_dist, hH₁_cont, hH₁_lp⟩ :=
    hG₀.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.mpr (half_pos hδ)).ne'
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := ContDiffBump.shrinking one_pos
  have htend := TauCeti.tendsto_eLpNorm_normed_convolution_sub (mu := volume) (p := qE)
    ENNReal.ofReal_ne_top (ContDiffBump.tendsto_rOut_shrinking one_pos) hH₁_lp
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ)))).exists
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    ContinuousLinearMap.lsmul ℝ ℝ
  let H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := (ρ n).normed volume ⋆[L, volume] H₁
  have hH_cd : ContDiff ℝ 1 H := (ρ n).hasCompactSupport_normed.contDiff_convolution_left L
    ((ρ n).contDiff_normed (n := 1)) hH₁_cont.locallyIntegrable
  have hH_cs : HasCompactSupport H :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (ρ n).rOut).add hH₁_cs)
      ((support_convolution_subset (L := L)).trans
        (Set.add_subset_add ((ρ n).support_normed_eq (μ := volume) ▸ Metric.ball_subset_closedBall)
          subset_closure))
  refine ⟨H, hH_cd, hH_cs, ?_⟩
  have hsub_le : eLpNorm (G₀ - H) qE volume ≤ ENNReal.ofReal δ := by
    have hsplit : G₀ - H = (G₀ - H₁) + (H₁ - H) := by ext x; simp
    have h2 : eLpNorm (H₁ - H) qE volume ≤ ENNReal.ofReal (δ / 2) := by
      rw [← eLpNorm_neg, neg_sub]; exact hn.le
    rw [hsplit]
    exact (eLpNorm_add_le hqE_ge).trans ((add_le_add hH₁_dist h2).trans_eq
      (by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]))
  have hrest_le : eLpNorm (fun x ↦ g₀ x - H x) qE (volume.restrict Ω) ≤ ENNReal.ofReal δ := by
    have hae : (fun x ↦ g₀ x - H x) =ᵐ[volume.restrict Ω] (G₀ - H) :=
      (ae_restrict_mem hΩ.measurableSet).mono fun x hx ↦ by simp [G₀, indicator_of_mem hx]
    rw [eLpNorm_congr_ae hae]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hsub_le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hrest_le).trans_eq (ENNReal.toReal_ofReal hδ.le)

private lemma screened_sol_nonneg_ae {N : ℕ} [NeZero N] {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {ν : Measure (EuclideanSpace ℝ (Fin N))}
    {g₀ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hν_lt : ν Ω < ⊤) (hν_diff : IsPCapDiffuseOn p Ω ν)
    (hrep : HasDivergenceRepOn p Ω ν 0 g₀) {γ : ℝ} (hγ : 0 < γ)
    {w : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)}
    (hw_mem : w ∈ w1p0Submodule volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p))
    (hw_EL : ∀ v : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p),
      v ∈ w1p0Submodule volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p) →
      pLaplacePairing w v +
        γ * ∫ x in Ω, pLaplaceVec p (W1p.value w x) * W1p.value v x ∂volume =
      ∫ x in Ω, ⟪g₀ x, W1p.gradient v x⟫_ℝ ∂volume) :
    ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ W1p.value w x := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hp
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  let wn : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p) := W1p.posPart hp_top (-w)
  have hwn_mem : wn ∈ w1p0Submodule volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p) :=
    W1p.posPart_mem_w1p0Submodule hp_top (Submodule.neg_mem _ hw_mem)
  have hℓ_wn_nn := integral_inner_g0_nonneg_of_nonneg hp hΩ hΩb hν_lt hν_diff hrep hwn_mem
    (value_posPart_nonneg_ae hp_top (-w))
  have hEL_wn := hw_EL (-wn) (Submodule.neg_mem _ hwn_mem)
  have hgrad_neg_wn : pLaplacePairing w (-wn) = ‖W1p.gradient wn‖ ^ p := by
    have hnorm_eq : ‖W1p.gradient wn‖ ^ p = ∫ x in Ω, ‖W1p.gradient wn x‖ ^ p ∂volume := by
      have h := Lp.integral_norm_rpow_eq_norm_rpow (zero_lt_one.trans hp1).ne' hp_top
        (W1p.gradient wn)
      rw [hp_toReal] at h; exact h.symm
    rw [pLaplacePairing_neg_right, pLaplacePairing_def, hp_toReal, ← integral_neg, hnorm_eq]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_posPart_ae hp_top (-w),
      W1p.gradient_neg w ▸ Lp.coeFn_neg (W1p.gradient w)] with x hgpos hgneg
    dsimp only [wn]; rw [hgpos]
    by_cases hneg : 0 < W1p.value (-w) x
    · rw [indicator_of_mem hneg, hgneg, Pi.neg_apply, inner_neg_right, neg_neg,
        inner_pLaplaceVec_self hp, norm_neg]
    · rw [indicator_of_notMem hneg, inner_zero_right, neg_zero, norm_zero,
        Real.zero_rpow hp_pos.ne']
  have hval_neg_wn : ∫ x in Ω, pLaplaceVec p (W1p.value w x) * W1p.value (-wn) x ∂volume =
      ‖W1p.value wn‖ ^ p := by
    have hnorm_eq : ‖W1p.value wn‖ ^ p = ∫ x in Ω, ‖W1p.value wn x‖ ^ p ∂volume := by
      have h := Lp.integral_norm_rpow_eq_norm_rpow (zero_lt_one.trans hp1).ne' hp_top (W1p.value wn)
      rw [hp_toReal] at h; exact h.symm
    rw [hnorm_eq]; refine integral_congr_ae ?_
    filter_upwards [W1p.value_neg_ae wn, W1p.value_neg_ae w,
      W1p.value_posPart hp_top (-w) ▸ Lp.coeFn_posPart (W1p.value (-w))] with x h1 h2 h3
    rw [h1, Pi.neg_apply]; dsimp only [wn] at h3 ⊢; rw [h3, h2, Pi.neg_apply]
    rcases le_total 0 (W1p.value w x) with hx | hx
    · rw [max_eq_right (neg_nonpos.mpr hx), neg_zero, mul_zero, norm_zero,
        Real.zero_rpow hp_pos.ne']
    · have hnn : 0 ≤ -W1p.value w x := neg_nonneg.mpr hx
      rw [max_eq_left hnn, Real.norm_of_nonneg hnn, mul_neg, mul_neg, neg_neg]
      have hself := inner_pLaplaceVec_self hp (W1p.value w x)
      rwa [RCLike.inner_apply, conj_trivial, mul_comm, Real.norm_eq_abs, abs_of_nonpos hx] at hself
  have hrhs_neg : ∫ x in Ω, ⟪g₀ x, W1p.gradient (-wn) x⟫_ℝ ∂volume =
      -(∫ x in Ω, ⟪g₀ x, W1p.gradient wn x⟫_ℝ ∂volume) := by
    rw [← integral_neg]
    exact integral_congr_ae ((W1p.gradient_neg wn ▸ Lp.coeFn_neg (W1p.gradient wn)).mono
      fun x hx ↦ by
        change ⟪g₀ x, W1p.gradient (-wn) x⟫_ℝ = -_
        rw [hx, Pi.neg_apply, inner_neg_right])
  rw [hgrad_neg_wn, hval_neg_wn, hrhs_neg] at hEL_wn
  have hval_le0 : ‖W1p.value wn‖ ^ p ≤ 0 := nonpos_of_mul_nonpos_right
    (by linarith only [hEL_wn, hℓ_wn_nn, Real.rpow_nonneg (norm_nonneg (W1p.gradient wn)) p]) hγ
  have hwn_val0 : W1p.value wn = 0 := norm_eq_zero.mp <| by
    by_contra hne
    exact not_lt_of_ge hval_le0
      (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) p)
  filter_upwards [W1p.value_neg_ae w,
    W1p.value_posPart hp_top (-w) ▸ Lp.coeFn_posPart (W1p.value (-w)),
    Lp.eq_zero_iff_ae_eq_zero.mp hwn_val0] with x hneg hpos hz
  have hle : -W1p.value w x ≤ 0 := by
    have : max (W1p.value (-w) x) 0 = 0 := hpos.symm.trans hz
    rw [hneg, Pi.neg_apply] at this; exact (le_max_left _ _).trans_eq this
  linarith

private lemma screened_absorption_mass_le {N : ℕ} [NeZero N] {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {ν : Measure (EuclideanSpace ℝ (Fin N))}
    {g₀ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hν_lt : ν Ω < ⊤) (hν_diff : IsPCapDiffuseOn p Ω ν)
    (hrep : HasDivergenceRepOn p Ω ν 0 g₀) {γ : ℝ}
    {w : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)}
    (hw_mem : w ∈ w1p0Submodule volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p))
    (hw_nn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ W1p.value w x)
    (hw_EL : ∀ v : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p),
      v ∈ w1p0Submodule volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p) →
      pLaplacePairing w v +
        γ * ∫ x in Ω, pLaplaceVec p (W1p.value w x) * W1p.value v x ∂volume =
      ∫ x in Ω, ⟪g₀ x, W1p.gradient v x⟫_ℝ ∂volume)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_def : f = Ω.indicator fun x ↦ γ * (max (W1p.value w x) 0) ^ (p - 1))
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : IntegrableOn f Ω volume)
    (hf_ae : f =ᵐ[volume.restrict Ω] fun x ↦ γ * pLaplaceVec p (W1p.value w x)) :
    ∫ x in Ω, f x ∂volume ≤ (ν Ω).toReal := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hν_fin : IsFiniteMeasure (ν.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hν_lt⟩
  have hsigned := isSignedCapacityDecomp_of_diffuse_rep hp hν_lt hν_diff hrep
  obtain ⟨wQ, hwQ_meas, hwQ_ae, hwQ_hw⟩ := exists_hasWeakDirichletGrad_of_w1p0 hp hΩ hΩb ⟨w, hw_mem⟩
  let ηSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m x ↦ symmTrunc 1 ((((m : ℝ) + 1) • wQ) x)
  have hη_le_mass : ∀ m : ℕ, ∫ x in Ω, f x * ηSeq m x ∂volume ≤ (ν Ω).toReal := fun m ↦ by
    set c : ℝ := (m : ℝ) + 1
    have hc_pos : 0 < c := by positivity
    have hη_hw := (hwQ_hw.smul' hp hΩ c).comp_symmTrunc hp hΩ hΩb zero_le_one
    obtain ⟨ηW, hηv, hηg⟩ := toW1p0_of_hasWeakDirichletGrad hp hΩ hΩb hη_hw
    have hEL := hw_EL ηW.1 ηW.2
    have hpair_η := signedCapacityDecomp_pairing_of_hasWeakDirichletGrad hp hsigned hη_hw
      zero_le_one (fun x ↦ abs_symmTrunc_le zero_le_one _)
    simp only [Measure.restrict_zero, integral_zero_measure, sub_zero, Pi.zero_apply, zero_mul,
      integral_zero, zero_add] at hpair_η
    have hrhs_eq : ∫ x in Ω, ⟪g₀ x, W1p.gradient ηW.1 x⟫_ℝ ∂volume = ∫ x in Ω, ηSeq m x ∂ν := by
      change _ = ∫ x in Ω, symmTrunc 1 ((c • wQ) x) ∂ν; rw [hpair_η]
      exact integral_congr_ae (hηg.mono fun x hx ↦ by
        change ⟪g₀ x, W1p.gradient ηW.1 x⟫_ℝ = _; rw [hx, real_inner_comm])
    have hν_bound : ∫ x in Ω, ηSeq m x ∂ν ≤ (ν Ω).toReal := by
      have hη_int : Integrable (ηSeq m) (ν.restrict Ω) := Integrable.of_bound
        ((continuous_symmTrunc 1).measurable.comp (hwQ_meas.const_mul c)).aestronglyMeasurable
        1 (Eventually.of_forall fun x ↦ by
          simpa only [Real.norm_eq_abs] using abs_symmTrunc_le zero_le_one _)
      exact (integral_mono hη_int (integrable_const 1)
        fun x ↦ (abs_le.mp (abs_symmTrunc_le zero_le_one _)).2).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def])
    have hgrad_nn : 0 ≤ pLaplacePairing w ηW.1 := by
      rw [pLaplacePairing_def, hp_toReal]; refine integral_nonneg_of_ae ?_
      filter_upwards [hηg, ae_restrict_mem hΩ.measurableSet] with x hx (hxΩ : x ∈ Ω)
      change (0 : ℝ) ≤ ⟪pLaplaceVec p (W1p.gradient w x), W1p.gradient ηW.1 x⟫_ℝ
      rw [hx, indicator_of_mem hxΩ]
      split_ifs
      · rw [indicator_of_mem hxΩ, Pi.smul_apply, indicator_of_mem hxΩ, real_inner_smul_right,
          inner_pLaplaceVec_self hp]
        exact mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
      · rw [inner_zero_right]
    have hval_eq : γ * (∫ x in Ω, pLaplaceVec p (W1p.value w x) * W1p.value ηW.1 x ∂volume) =
        ∫ x in Ω, f x * ηSeq m x ∂volume := by
      rw [← integral_const_mul]
      exact integral_congr_ae ((hf_ae.and hηv).mono fun x ⟨hfx, hηx⟩ ↦ by
        change γ * (pLaplaceVec p (W1p.value w x) * W1p.value ηW.1 x) = f x * ηSeq m x
        dsimp only at hfx hηx; rw [hfx, hηx, mul_assoc])
    linarith only [hEL, hrhs_eq, hν_bound, hgrad_nn, hval_eq]
  have htend : Tendsto (fun m : ℕ ↦ ∫ x in Ω, f x * ηSeq m x ∂volume) atTop
      (𝓝 (∫ x in Ω, f x ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence f
      (fun m ↦ hf_int.aestronglyMeasurable.mul ((continuous_symmTrunc 1).measurable.comp
        (hwQ_meas.const_mul ((m : ℝ) + 1))).aestronglyMeasurable) hf_int
      (fun m ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn x)]
        exact mul_le_of_le_one_right (hf_nn x) (abs_symmTrunc_le zero_le_one _)) ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet, hwQ_ae, hw_nn] with x hxΩ hQ hnn
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · have hfx0 : f x = 0 := by
        rw [hf_def, indicator_of_mem hxΩ, ← h0, max_self, Real.zero_rpow hp1_pos.ne', mul_zero]
      simp [hfx0]
    · refine tendsto_const_nhds.congr' ?_
      have hwQx_pos : 0 < wQ x := hQ.symm ▸ hpos
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / wQ x)
      filter_upwards [eventually_ge_atTop M₀] with m hm
      have hge : 1 ≤ ((m : ℝ) + 1) * wQ x :=
        ((div_lt_iff₀ hwQx_pos).mp (by have : (M₀ : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith)).le
      simp [ηSeq, Pi.smul_apply, smul_eq_mul, symmTrunc_of_le zero_le_one hge]
  exact le_of_tendsto htend (Eventually.of_forall hη_le_mass)

private lemma screened_residual_flux_eLpNorm_le {N : ℕ} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {g₀ H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg₀_lp : MemLp g₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    {ε : ℝ} (hε : 0 < ε) (hH_cd : ContDiff ℝ 1 H) (hH_cs : HasCompactSupport H)
    (hH_dist : (eLpNorm (fun x ↦ g₀ x - H x) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict Ω)).toReal ≤ (ε ^ (p / (p - 1)) / 2) /
        ((eLpNorm g₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)).toReal ^
          (1 / (p - 1)) + 1))
    {γ : ℝ} (hγ_pos : 0 < γ)
    (hγ_ge : ((2 * ((eLpNorm (fun x ↦ ∑ i : Fin N,
        fderiv ℝ (fun y ↦ H y i) x (EuclideanSpace.basisFun (Fin N) ℝ i))
        (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)).toReal + 1) /
          (ε ^ (p / (p - 1)))) ^ p) *
      ((eLpNorm g₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)).toReal *
        (eLpNorm g₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)).toReal ^
          (1 / (p - 1)) + 1) ≤ γ)
    {w : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)}
    (hw_mem : w ∈ w1p0Submodule volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p))
    (hw_self : pLaplacePairing w w +
        γ * ∫ x in Ω, pLaplaceVec p (W1p.value w x) * W1p.value w x ∂volume =
      ∫ x in Ω, ⟪g₀ x, W1p.gradient w x⟫_ℝ ∂volume) :
    eLpNorm (Ω.indicator fun x ↦ pLaplaceVec p (W1p.gradient w x))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ≤ ENNReal.ofReal ε := by
  let q := p / (p - 1); let M₀ := (eLpNorm g₀ (ENNReal.ofReal q) (volume.restrict Ω)).toReal
  let G_bd := M₀ ^ (1 / (p - 1)); let η := ε ^ q; let δ := (η / 2) / (G_bd + 1)
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  let divH : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ∑ i : Fin N, fderiv ℝ (fun y ↦ H y i) x (e i)
  let C_div := (eLpNorm divH (ENNReal.ofReal q) (volume.restrict Ω)).toReal
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hp
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  let _ : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := holderConjugate_ofReal_conj hp
  have hconj_eq : ENNReal.conjExponent (ENNReal.ofReal p) = ENNReal.ofReal q :=
    ENNReal.HolderConjugate.conjExponent_eq (p := ENNReal.ofReal p) (q := ENNReal.ofReal q)
  have hM₀_nn : 0 ≤ M₀ := ENNReal.toReal_nonneg
  have hG_bd_nn : 0 ≤ G_bd := Real.rpow_nonneg hM₀_nn _
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hε _
  have hδ_pos : 0 < δ := by positivity
  have hC_div_nn : 0 ≤ C_div := ENNReal.toReal_nonneg
  have hdivH_lp : MemLp divH (ENNReal.ofReal q) (volume.restrict Ω) := by
    have hc_hi : ∀ i : Fin N, ContDiff ℝ 1 (fun y ↦ H y i) := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hH_cd
    have hcs_hi : ∀ i : Fin N, HasCompactSupport (fun y ↦ H y i) := fun i ↦
      HasCompactSupport.mono hH_cs fun x hx h0 ↦ hx (by simp [h0])
    exact memLp_finsetSum Finset.univ fun i _ ↦
      ((((hc_hi i).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).memLp_of_hasCompactSupport
          ((hcs_hi i).fderiv_apply ℝ (e i))).restrict Ω
  have hgrad_self : pLaplacePairing w w = ‖W1p.gradient w‖ ^ p := by
    simpa [hp_toReal] using pLaplacePairing_self hp1 hp_top w
  have hval_self : ∫ x in Ω, pLaplaceVec p (W1p.value w x) * W1p.value w x ∂volume =
      ‖W1p.value w‖ ^ p := by
    have hnorm_eq : ‖W1p.value w‖ ^ p = ∫ x in Ω, ‖W1p.value w x‖ ^ p ∂volume := by
      have h := Lp.integral_norm_rpow_eq_norm_rpow (zero_lt_one.trans hp1).ne' hp_top (W1p.value w)
      rw [hp_toReal] at h; exact h.symm
    rw [hnorm_eq]
    have hpt : ∀ s : ℝ, pLaplaceVec p s * s = ‖s‖ ^ p := fun s ↦ by
      rw [pLaplaceVec_def (E := ℝ), smul_eq_mul]
      rcases eq_or_lt_of_le (norm_nonneg s) with h0 | hpos
      · have hs0 : s = 0 := norm_eq_zero.mp h0.symm
        rw [hs0, mul_zero, norm_zero, Real.zero_rpow hp_pos.ne']
      · have hmul : s * s = ‖s‖ ^ (2 : ℝ) := by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]
        rw [mul_assoc, hmul, ← Real.rpow_add hpos, sub_add_cancel]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ hpt (W1p.value w x))
  let ℓw : ℝ := ∫ x in Ω, ⟪g₀ x, W1p.gradient w x⟫_ℝ ∂volume
  have henergy_eq : ‖W1p.gradient w‖ ^ p + γ * ‖W1p.value w‖ ^ p = ℓw := by
    rwa [hgrad_self, hval_self] at hw_self
  have hgw_lp : MemLp (W1p.gradient w : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (ENNReal.ofReal p) (volume.restrict Ω) := Lp.memLp (W1p.gradient w)
  have hnorm_gw : (eLpNorm (W1p.gradient w : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (ENNReal.ofReal p) (volume.restrict Ω)).toReal = ‖W1p.gradient w‖ :=
    (Lp.norm_def (W1p.gradient w)).symm
  have hℓw_le : ℓw ≤ M₀ * ‖W1p.gradient w‖ := by
    have hcomm : ℓw = ∫ x in Ω, ⟪W1p.gradient w x, g₀ x⟫_ℝ ∂volume :=
      integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
    rw [hcomm]
    have h1 := (le_abs_self _).trans (abs_integral_inner_le_eLpNorm_mul hp hgw_lp hg₀_lp)
    rwa [hnorm_gw, mul_comm] at h1
  have hgrad_le_Gbd : ‖W1p.gradient w‖ ≤ G_bd := by
    have hpow : ‖W1p.gradient w‖ ^ p ≤ M₀ * ‖W1p.gradient w‖ := by
      have hnn : 0 ≤ γ * ‖W1p.value w‖ ^ p :=
        mul_nonneg hγ_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
      linarith only [henergy_eq, hℓw_le, hnn]
    rcases eq_or_lt_of_le (norm_nonneg (W1p.gradient w)) with h0 | hpos
    · rw [← h0]; exact hG_bd_nn
    · have hp1_le : ‖W1p.gradient w‖ ^ (p - 1) ≤ M₀ := le_of_mul_le_mul_right
        (by rwa [← Real.rpow_add_one hpos.ne' (p - 1), sub_add_cancel]) hpos
      have := Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) hp1_le
        (by positivity : 0 ≤ 1 / (p - 1))
      rwa [← Real.rpow_mul hpos.le, mul_one_div_cancel hp1_pos.ne', Real.rpow_one] at this
  have hval_le : ‖W1p.value w‖ ≤ ((M₀ * G_bd + 1) / γ) ^ (1 / p) := by
    have hle1 : ‖W1p.value w‖ ^ p ≤ (M₀ * G_bd + 1) / γ := by
      rw [le_div_iff₀ hγ_pos, mul_comm]
      have h1 : γ * ‖W1p.value w‖ ^ p ≤ M₀ * G_bd :=
        (by linarith only [henergy_eq, Real.rpow_nonneg (norm_nonneg (W1p.gradient w)) p] :
          γ * ‖W1p.value w‖ ^ p ≤ ℓw).trans
            (hℓw_le.trans (mul_le_mul_of_nonneg_left hgrad_le_Gbd hM₀_nn))
      linarith only [h1]
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hle1
      (by positivity : 0 ≤ 1 / p)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h2
  have hℓw_small : ℓw ≤ η := by
    have hH_lp : MemLp H (ENNReal.ofReal q) (volume.restrict Ω) :=
      (hH_cd.continuous.memLp_of_hasCompactSupport hH_cs).restrict Ω
    have hint1 : Integrable (fun x ↦ ⟪g₀ x - H x, W1p.gradient w x⟫_ℝ) (volume.restrict Ω) :=
      (integrable_inner_of_memLp hp hgw_lp (hg₀_lp.sub hH_lp)).congr
        (Eventually.of_forall fun x ↦ real_inner_comm _ _)
    have hint2 : Integrable (fun x ↦ ⟪H x, W1p.gradient w x⟫_ℝ) (volume.restrict Ω) :=
      (integrable_inner_of_memLp hp hgw_lp hH_lp).congr
        (Eventually.of_forall fun x ↦ real_inner_comm _ _)
    have hsplit : ℓw = (∫ x in Ω, ⟪g₀ x - H x, W1p.gradient w x⟫_ℝ ∂volume) +
        ∫ x in Ω, ⟪H x, W1p.gradient w x⟫_ℝ ∂volume := by
      dsimp only [ℓw]; rw [← integral_add hint1 hint2]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [← inner_add_left, sub_add_cancel])
    have hterm1 : ∫ x in Ω, ⟪g₀ x - H x, W1p.gradient w x⟫_ℝ ∂volume ≤ η / 2 := by
      have hcomm : ∫ x in Ω, ⟪g₀ x - H x, W1p.gradient w x⟫_ℝ ∂volume =
          ∫ x in Ω, ⟪W1p.gradient w x, g₀ x - H x⟫_ℝ ∂volume :=
        integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
      rw [hcomm]
      have h1 := (le_abs_self _).trans
        (abs_integral_inner_le_eLpNorm_mul hp hgw_lp (hg₀_lp.sub hH_lp))
      rw [hnorm_gw] at h1
      exact h1.trans <| (mul_le_mul hgrad_le_Gbd hH_dist ENNReal.toReal_nonneg hG_bd_nn).trans <|
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ_pos.le).trans_eq
          (mul_div_cancel₀ (η / 2) (by positivity))
    have hterm2 : ∫ x in Ω, ⟪H x, W1p.gradient w x⟫_ℝ ∂volume ≤ η / 2 := by
      have hibp := integral_inner_eq_neg_integral_div_w1p0 hH_cd hH_cs hw_mem
      change ∫ x in Ω, ⟪H x, W1p.gradient w x⟫_ℝ ∂volume =
        -∫ x in Ω, divH x * W1p.value w x ∂volume at hibp
      rw [hibp]
      have hvw_lp : MemLp (W1p.value w : EuclideanSpace ℝ (Fin N) → ℝ)
          (ENNReal.ofReal p) (volume.restrict Ω) := Lp.memLp (W1p.value w)
      have h1 : |∫ x in Ω, divH x * W1p.value w x ∂volume| ≤ ‖W1p.value w‖ * C_div := by
        have hmul := abs_integral_mul_le_eLpNorm_mul hp hvw_lp hdivH_lp
        have hcomm : (fun x ↦ divH x * W1p.value w x) = fun x ↦ W1p.value w x * divH x :=
          funext fun x ↦ mul_comm _ _
        have hnorm_vw : (eLpNorm (W1p.value w : EuclideanSpace ℝ (Fin N) → ℝ)
            (ENNReal.ofReal p) (volume.restrict Ω)).toReal = ‖W1p.value w‖ :=
          (Lp.norm_def (W1p.value w)).symm
        rw [hcomm]; rwa [hnorm_vw] at hmul
      have hratio : (M₀ * G_bd + 1) / γ ≤ (η / (2 * (C_div + 1))) ^ p := by
        rw [div_le_iff₀ hγ_pos]
        have hpos_f : 0 < (2 * (C_div + 1) / η) ^ p := by positivity
        have hinv : (η / (2 * (C_div + 1))) ^ p = ((2 * (C_div + 1) / η) ^ p)⁻¹ := by
          rw [← Real.inv_rpow (by positivity), inv_div]
        rw [hinv, ← div_eq_inv_mul, le_div_iff₀ hpos_f, mul_comm]; exact hγ_ge
      have hval_small : ‖W1p.value w‖ ≤ η / (2 * (C_div + 1)) := by
        have h2 := Real.rpow_le_rpow (by positivity) hratio (by positivity : 0 ≤ 1 / p)
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h2
        exact hval_le.trans h2
      exact (neg_le_abs _).trans <| h1.trans <|
        (mul_le_mul hval_small (le_add_of_nonneg_right zero_le_one) hC_div_nn
          (by positivity)).trans_eq (by field_simp [show C_div + 1 ≠ 0 by positivity])
    linarith only [hsplit, hterm1, hterm2]
  let g := Ω.indicator fun x ↦ pLaplaceVec p (W1p.gradient w x)
  have hJ_lp := memLp_pLaplaceVec_gradient hp1 hp_top w
  have hg_lp : MemLp g (ENNReal.ofReal q) (volume.restrict Ω) := by
    have hJ := hJ_lp; rw [hp_toReal, hconj_eq] at hJ
    exact hJ.ae_eq (indicator_ae_eq_restrict hΩ.measurableSet _).symm
  have hg_toReal : (eLpNorm g (ENNReal.ofReal q) (volume.restrict Ω)).toReal =
      ‖W1p.gradient w‖ ^ (p - 1) := by
    rw [eLpNorm_congr_ae (indicator_ae_eq_restrict hΩ.measurableSet _)]
    have hnorm := norm_toLp_pLaplaceVec_gradient hp1 hp_top w
    rwa [Lp.norm_def, eLpNorm_congr_ae hJ_lp.coeFn_toLp, hp_toReal, hconj_eq] at hnorm
  have hgrad_p_le : ‖W1p.gradient w‖ ^ p ≤ η := by
    have hnn : 0 ≤ γ * ‖W1p.value w‖ ^ p :=
      mul_nonneg hγ_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
    linarith only [henergy_eq, hℓw_small, hnn]
  have hg_le_ε : (eLpNorm g (ENNReal.ofReal q) (volume.restrict Ω)).toReal ≤ ε := by
    rw [hg_toReal]
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hgrad_p_le
      (div_nonneg hp1_pos.le hp_pos.le)
    have hexp1 : p * ((p - 1) / p) = p - 1 := mul_div_cancel₀ (p - 1) hp_pos.ne'
    have hexp2 : (p / (p - 1)) * ((p - 1) / p) = 1 := by field_simp [hp_pos.ne', hp1_pos.ne']
    rw [← Real.rpow_mul (norm_nonneg _), hexp1] at h1
    exact h1.trans_eq (by rw [← Real.rpow_mul hε.le, hexp2, Real.rpow_one])
  rw [← ENNReal.ofReal_toReal hg_lp.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal hg_le_ε

end ScreenedHelpers

section ScreenedAbsorptionMain

/-- **Screened $p$-Laplace absorption lemma.** Let $\Omega \subseteq \mathbb{R}^N$ ($N \ge 1$) be
a bounded open set, $1 < p$, and let $\nu$ be a finite $p$-capacity diffuse Borel measure on
$\Omega$ admitting a pure divergence representation `HasDivergenceRepOn p Ω ν 0 g₀`. Then for every
$\varepsilon > 0$, there exist a nonnegative density $f \in L^1(\Omega) \cap L^{p/(p-1)}(\Omega)$
and a vector field $g \in L^{p/(p-1)}(\Omega; \mathbb{R}^N)$ such that
`HasDivergenceRepOn p Ω ν f g`, $\int_\Omega f\,dx \le (\nu(\Omega)).\mathrm{toReal}$, and
`eLpNorm g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ≤ ENNReal.ofReal ε`. -/
theorem exists_screened_divergence_absorption {N : ℕ} [NeZero N] {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {ν : Measure (EuclideanSpace ℝ (Fin N))}
    {g₀ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hp : 1 < p) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hν_lt : ν Ω < ⊤) (hν_diff : IsPCapDiffuseOn p Ω ν)
    (hrep : HasDivergenceRepOn p Ω ν 0 g₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : EuclideanSpace ℝ (Fin N) → ℝ)
      (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasDivergenceRepOn p Ω ν f g ∧
      (∀ x, 0 ≤ f x) ∧
      IntegrableOn f Ω volume ∧
      MemLp f (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ∧
      ∫ x in Ω, f x ∂volume ≤ (ν Ω).toReal ∧
      eLpNorm g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ≤ ENNReal.ofReal ε := by
  set q := p / (p - 1)
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hq_gt : 1 < q := by rw [one_lt_div hp1_pos]; linarith
  have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hp
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1.le⟩
  let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq_gt.le⟩
  let _ : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := holderConjugate_ofReal_conj hp
  have hconj_eq : ENNReal.conjExponent (ENNReal.ofReal p) = ENNReal.ofReal q :=
    ENNReal.HolderConjugate.conjExponent_eq (p := ENNReal.ofReal p) (q := ENNReal.ofReal q)
  have hvol_fin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
  have hg₀_lp : MemLp g₀ (ENNReal.ofReal q) (volume.restrict Ω) :=
    (hasDivergenceRepOn_iff.mp hrep).2.1
  let L : StrongDual ℝ (W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :=
    ((innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).lpPairing
      (volume.restrict ((⟨Ω, hΩ⟩ : Opens (EuclideanSpace ℝ (Fin N))) : Set _))
      (ENNReal.ofReal q) (ENNReal.ofReal p) (hg₀_lp.toLp g₀)).comp W1p.gradientL
  have hL_apply : ∀ v : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p),
      L v = ∫ x in Ω, ⟪g₀ x, W1p.gradient v x⟫_ℝ ∂volume := fun v ↦ by
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral,
      W1p.gradientL_apply]
    exact integral_congr_ae (hg₀_lp.coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx, innerSL_apply_apply])
  set M₀ : ℝ := (eLpNorm g₀ (ENNReal.ofReal q) (volume.restrict Ω)).toReal
  set G_bd : ℝ := M₀ ^ (1 / (p - 1))
  have hG_bd_nn : 0 ≤ G_bd := Real.rpow_nonneg ENNReal.toReal_nonneg _
  set η : ℝ := ε ^ (p / (p - 1)); have hη_pos : 0 < η := Real.rpow_pos_of_pos hε _
  obtain ⟨H, hH_cd, hH_cs, hH_dist⟩ := exists_smooth_compactSupport_eLpNorm_sub_le hq_gt.le hΩ
    hg₀_lp (by positivity : 0 < (η / 2) / (G_bd + 1))
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  let divH : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ∑ i : Fin N, fderiv ℝ (fun y ↦ H y i) x (e i)
  set C_div : ℝ := (eLpNorm divH (ENNReal.ofReal q) (volume.restrict Ω)).toReal
  set γ : ℝ := max 1 (((2 * (C_div + 1) / η) ^ p) * (M₀ * G_bd + 1))
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨C_P, hP⟩ := exists_supportsPPoincare_of_isBounded hΩ hΩb (p := ENNReal.ofReal p)
  obtain ⟨w, hw_mem, hw_EL0⟩ := exists_screened_w1p_sol hp1 hp_top hP L hγ_pos
  have hw_EL : ∀ v : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p),
      v ∈ w1p0Submodule volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p) →
      pLaplacePairing w v +
        γ * ∫ x in Ω, pLaplaceVec p (W1p.value w x) * W1p.value v x ∂volume =
      ∫ x in Ω, ⟪g₀ x, W1p.gradient v x⟫_ℝ ∂volume := fun v hv ↦ by
    have h := hw_EL0 v hv; rwa [hp_toReal, hL_apply v] at h
  have hw_nn := screened_sol_nonneg_ae hp hΩ hΩb hν_lt hν_diff hrep hγ_pos hw_mem hw_EL
  let f : EuclideanSpace ℝ (Fin N) → ℝ :=
    Ω.indicator fun x ↦ γ * (max (W1p.value w x) 0) ^ (p - 1)
  let g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    Ω.indicator fun x ↦ pLaplaceVec p (W1p.gradient w x)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦
    indicator_nonneg (fun _ _ ↦ mul_nonneg hγ_pos.le (Real.rpow_nonneg (le_max_right _ _) _)) x
  have hf_ae : f =ᵐ[volume.restrict Ω] fun x ↦ γ * pLaplaceVec p (W1p.value w x) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet, hw_nn] with x hxΩ hnn
    simp only [f, indicator_of_mem hxΩ, max_eq_left hnn, pLaplaceVec_def, smul_eq_mul,
      Real.norm_of_nonneg hnn]
    congr 1; rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, Real.zero_rpow hp1_pos.ne', mul_zero]
    · rw [← Real.rpow_add_one hpos.ne' (p - 2)]; congr 1; ring
  have hf_lp : MemLp f (ENNReal.ofReal q) (volume.restrict Ω) :=
    ((memLp_pLaplaceVec_value hp w).const_mul γ).ae_eq hf_ae.symm
  have hf_int : IntegrableOn f Ω volume := hf_lp.integrable (ENNReal.one_le_ofReal.mpr hq_gt.le)
  have hg_lp : MemLp g (ENNReal.ofReal q) (volume.restrict Ω) := by
    have hJ := memLp_pLaplaceVec_gradient hp1 hp_top w; rw [hp_toReal, hconj_eq] at hJ
    exact hJ.ae_eq (indicator_ae_eq_restrict hΩ.measurableSet _).symm
  have hrep_fg : HasDivergenceRepOn p Ω ν f g := by
    refine hasDivergenceRepOn_iff.mpr ⟨hf_int, hg_lp, fun φ hφ_cd hφ_cs hφ_ts ↦ ?_⟩
    obtain ⟨φW, hφv, hφg⟩ := toW1p0_of_hasWeakDirichletGrad hp hΩ hΩb
      (hasWeakDirichletGrad_of_contDiff_one hp hφ_cd hφ_cs hφ_ts)
    have h1 := (hasDivergenceRepOn_iff.mp hrep).2.2 φ hφ_cd hφ_cs hφ_ts
    simp only [Pi.zero_apply, zero_mul, integral_zero, zero_add] at h1
    have hlhs : ∫ x in Ω, (fderiv ℝ φ x) (g₀ x) ∂volume =
        ∫ x in Ω, ⟪g₀ x, W1p.gradient φW.1 x⟫_ℝ ∂volume :=
      integral_congr_ae (hφg.mono fun x hx ↦ by
        change (fderiv ℝ φ x) (g₀ x) = ⟪g₀ x, W1p.gradient φW.1 x⟫_ℝ
        rw [hx, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply])
    have hterm1 : γ * (∫ x in Ω, pLaplaceVec p (W1p.value w x) * W1p.value φW.1 x ∂volume) =
        ∫ x in Ω, f x * φ x ∂volume := by
      rw [← integral_const_mul]
      exact integral_congr_ae ((hf_ae.and hφv).mono fun x ⟨hfx, hφx⟩ ↦ by
        change γ * (pLaplaceVec p (W1p.value w x) * W1p.value φW.1 x) = f x * φ x
        dsimp only at hfx hφx; rw [hfx, hφx, mul_assoc])
    have hterm2 : pLaplacePairing w φW.1 = ∫ x in Ω, (fderiv ℝ φ x) (g x) ∂volume := by
      rw [pLaplacePairing_def, hp_toReal]
      exact integral_congr_ae ((hφg.and (ae_restrict_mem hΩ.measurableSet)).mono
        fun x ⟨hx, (hxΩ : x ∈ Ω)⟩ ↦ by
          change ⟪pLaplaceVec p (W1p.gradient w x), W1p.gradient φW.1 x⟫_ℝ = (fderiv ℝ φ x) (g x)
          dsimp only [g]
          rw [hx, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply,
            indicator_of_mem hxΩ])
    rw [h1, hlhs, ← hw_EL φW.1 φW.2, hterm1, hterm2, add_comm]
  exact ⟨f, g, hrep_fg, hf_nn, hf_int, hf_lp,
    screened_absorption_mass_le hp hΩ hΩb hν_lt hν_diff hrep hw_mem hw_nn hw_EL rfl hf_nn hf_int
      hf_ae,
    screened_residual_flux_eLpNorm_le hp hΩ hg₀_lp hε hH_cd hH_cs hH_dist hγ_pos
      (le_max_right _ _) hw_mem (hw_EL w hw_mem)⟩

/-- Active non-vacuity witness for `exists_screened_divergence_absorption` on the unit ball in
`ℝ^2` with `p = 2` and the nonzero finite diffuse measure `ν = volume.restrict (ball 0 1)`
represented in divergence form via the radial field `g₀(x) = -(1 / 2) • x`. -/
theorem exists_nontrivial_screened_divergence_absorption_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict Ω
    let g₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ -(1 / 2 : ℝ) • x
    0 < ν Ω ∧ ν Ω < ⊤ ∧ IsPCapDiffuseOn 2 Ω ν ∧ HasDivergenceRepOn 2 Ω ν 0 g₀ ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
        (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        HasDivergenceRepOn 2 Ω ν f g ∧ (∀ x, 0 ≤ f x) ∧ IntegrableOn f Ω volume ∧
        MemLp f (ENNReal.ofReal (2 / (2 - 1))) (volume.restrict Ω) ∧
        ∫ x in Ω, f x ∂volume ≤ (ν Ω).toReal ∧
        eLpNorm g (ENNReal.ofReal (2 / (2 - 1))) (volume.restrict Ω) ≤ ENNReal.ofReal ε := by
  intro Ω ν g₀
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hΩb : Bornology.IsBounded Ω := Metric.isBounded_ball
  have hvol_fin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
  have hν_pos : 0 < ν Ω := by
    simp only [ν, Measure.restrict_apply_self]
    exact Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos
  have hν_lt : ν Ω < ⊤ := by simp only [ν, Measure.restrict_apply_self]; exact hΩb.measure_lt_top
  have hν_diff : IsPCapDiffuseOn 2 Ω ν :=
    isPCapDiffuseOn_restrict (isPCapDiffuseOn_volume_of_isBounded (by norm_num) hΩb)
  have hrep : HasDivergenceRepOn 2 Ω ν 0 g₀ := by
    have hg₀_cd : ContDiff ℝ 1 g₀ := by fun_prop
    have hg₀_lp : MemLp g₀ (ENNReal.ofReal (2 / (2 - 1))) (volume.restrict Ω) :=
      MemLp.of_bound hg₀_cd.continuous.aestronglyMeasurable (1 / 2) <|
        (ae_restrict_mem hΩ.measurableSet).mono fun x hx ↦ by
          simp only [g₀, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have hlt : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_eq_norm] using hx
          linarith
    refine hasDivergenceRepOn_iff.mpr ⟨integrableOn_zero, hg₀_lp, fun φ hφ_cd hφ_cs hφ_ts ↦ ?_⟩
    simp only [Pi.zero_apply, zero_mul, integral_zero, zero_add]
    have hν_eq : ∫ x in Ω, φ x ∂ν = ∫ x, φ x ∂volume :=
      (by simp [ν, Measure.restrict_restrict hΩ.measurableSet] :
        ∫ x in Ω, φ x ∂ν = ∫ x in Ω, φ x ∂volume).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφ_ts h))
    have hdφ_eq : ∫ x in Ω, (fderiv ℝ φ x) (g₀ x) ∂volume = ∫ x, ⟪g₀ x, gradient φ x⟫_ℝ ∂volume :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hφ_ts h), zero_apply]).trans
        (integral_congr_ae (Eventually.of_forall fun x ↦ by
          change (fderiv ℝ φ x) (g₀ x) = ⟪g₀ x, gradient φ x⟫_ℝ
          rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]))
    rw [hν_eq, hdφ_eq]
    have hibp := integral_inner_gradient_eq_neg_integral_div hg₀_cd hφ_cd hφ_cs
    dsimp only at hibp; rw [hibp, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hfd : ∀ i : Fin 2,
        fderiv ℝ (fun y ↦ g₀ y i) x (EuclideanSpace.basisFun (Fin 2) ℝ i) = -(1 / 2 : ℝ) :=
      fun i ↦ by
        change fderiv ℝ (⇑(-(1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i)) x
          (EuclideanSpace.basisFun (Fin 2) ℝ i) = -(1 / 2 : ℝ)
        rw [ContinuousLinearMap.fderiv]; simp
    simp only [hfd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  exact ⟨hν_pos, hν_lt, hν_diff, hrep, fun ε hε ↦
    exists_screened_divergence_absorption (by norm_num : (1 : ℝ) < 2) hΩ hΩb hν_lt hν_diff hrep hε⟩

end ScreenedAbsorptionMain

end TauCeti.PDE
