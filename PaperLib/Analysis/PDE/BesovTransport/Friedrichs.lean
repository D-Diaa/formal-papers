/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.BesovTransport.Mollifier
public import PaperLib.Analysis.PDE.IncompressibleFluid

import PaperLib.Analysis.PDE.BesovTransport.Existence
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Convolution.Young

/-!
# Friedrichs Commutator Estimates for Weakly Divergence-Free Lipschitz Vector Fields

This module establishes the DiPerna–Lions / Friedrichs commutator decomposition, uniform
scale-invariant $L^2$ operator bound, and strong $L^2$ vanishing for spatial radial-bump
mollifications of $L^2(E; \mathbb{C})$ fields transported by weakly divergence-free Lipschitz
velocity fields on finite-dimensional real inner product spaces $E$:

* For a $K$-Lipschitz velocity field $w : E \to E$ and $f \in L^2(E; \mathbb{C})$, testing against
  the reflected kernel `mollifySchwartz (mollifyBump one_pos n) volume x` decomposes the convective
  pairing as
  $$\int_E f(y)\, D(\rho_n(x - \cdot))(y)(w(y))\,dy
    = - D(\rho_n * f)(x)(w(x)) - R_n(w, f)(x),$$
  where the **Friedrichs commutator** is
  $$R_n(w, f)(x) = \int_E D\rho_n(x - y)\bigl(w(y) - w(x)\bigr) \cdot f(y)\,dy.$$
* By exact scale invariance of the first radial-derivative moment
  `friedrichsKernelConst E = ∫ z, ‖z‖ * ‖fderiv ℝ ρ_0 z‖` and Young's convolution inequality,
  `‖R_n(w, f)‖_{L²} ≤ friedrichsKernelConst E * K * ‖f‖_{L²}` uniformly in `n : ℕ`.
* When `w` is weakly divergence-free on `E` (`IsWeakDivergenceFreeOn volume ⊤ w`), integration by
  parts on Schwartz functions combined with approximate-identity convergence and `L²` density of
  `𝓢(E, ℂ)` yields `eLpNorm (friedrichsComm n w f) 2 volume → 0` as `n → ∞`.

## Main declarations

* `TauCeti.PDE.friedrichsComm`, `TauCeti.PDE.friedrichsComm_def`: Friedrichs commutator operator
  at mollification scale `n`.
* `TauCeti.PDE.friedrichsKernelConst`, `TauCeti.PDE.friedrichsKernelConst_def`,
  `TauCeti.PDE.friedrichsKernelConst_nonneg`: scale-invariant $L^1$ radial-derivative moment
  constant.
* `TauCeti.PDE.integral_mul_fderiv_mollifySchwartz_eq`: commutator decomposition of the convective
  pairing against `mollifySchwartz (mollifyBump one_pos n) volume x`.
* `TauCeti.PDE.norm_friedrichsComm_le`, `TauCeti.PDE.continuous_friedrichsComm`,
  `TauCeti.PDE.memLp_friedrichsComm_and_norm_le`: pointwise kernel domination, continuity, and
  uniform $L^2$ operator norm bound.
* `TauCeti.PDE.tendsto_eLpNorm_friedrichsComm_zero`: strong $L^2$ vanishing of the Friedrichs
  commutator as `n → ∞` for weakly divergence-free Lipschitz vector fields.
* `TauCeti.PDE.norm_integral_cutoff_inner_comm_add_le`,
  `TauCeti.PDE.integrable_and_integral_norm_cutoff_energy_le`: fixed-time-slice cutoff pairing and
  $L^1$ energy integrand bounds.
-/

public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.PDE.BesovTransport
open ContinuousLinearMap Filter Function MeasureTheory Metric Module SchwartzMap Set
  TopologicalSpace
open scoped ComplexConjugate ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace
  NNReal Pointwise SchwartzMap Topology

section FriedrichsCommutator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Friedrichs commutator** at scale `n` for velocity `w : E → E` and `f : E → ℂ`:
$$R_n(w, f)(x) = \int_E D\rho_n(x - y)\bigl(w(y) - w(x)\bigr) \cdot f(y)\,dy.$$ -/
def friedrichsComm (n : ℕ) (w : E → E) (f : E → ℂ) (x : E) : ℂ :=
  ∫ y : E, fderiv ℝ ((mollifyBump one_pos n).normed volume) (x - y) (w y - w x) • f y

/-- Definitional unfolding of `TauCeti.PDE.friedrichsComm`. -/
theorem friedrichsComm_def (n : ℕ) (w : E → E) (f : E → ℂ) (x : E) :
    friedrichsComm n w f x =
      ∫ y : E, fderiv ℝ ((mollifyBump one_pos n).normed volume) (x - y) (w y - w x) • f y := by
  rfl

variable (E) in
/-- Scale-invariant $L^1$ moment constant `C_ρ = ∫ z, ‖z‖ * ‖fderiv ℝ ρ_0 z‖` governing the
Friedrichs commutator in `L²(E)`. -/
def friedrichsKernelConst : ℝ :=
  ∫ z : E, ‖z‖ * ‖fderiv ℝ ((mollifyBump (E := E) one_pos 0).normed volume) z‖

variable (E) in
/-- Definitional unfolding of `TauCeti.PDE.friedrichsKernelConst`. -/
theorem friedrichsKernelConst_def :
    friedrichsKernelConst E =
      ∫ z : E, ‖z‖ * ‖fderiv ℝ ((mollifyBump (E := E) one_pos 0).normed volume) z‖ := by rfl

variable (E) in
/-- Nonnegativity `0 ≤ friedrichsKernelConst E`. -/
theorem friedrichsKernelConst_nonneg : 0 ≤ friedrichsKernelConst E := by
  rw [friedrichsKernelConst]
  exact integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Exact scale invariance of the first radial-derivative moment of `mollifyBump one_pos n`:
`∫ z, ‖z‖ * ‖fderiv ℝ ((mollifyBump one_pos n).normed volume) z‖ = friedrichsKernelConst E`. -/
private lemma integral_norm_mul_fderiv_mollifyBump_eq (n : ℕ) :
    (∫ z : E, ‖z‖ * ‖fderiv ℝ ((mollifyBump (E := E) one_pos n).normed volume) z‖) =
      friedrichsKernelConst E := by
  set S : ℝ := (n : ℝ) + 1
  have hS : 0 < S := by positivity
  set d := finrank ℝ E
  set b₀ : ContDiffBump (0 : E) := mollifyBump one_pos 0
  set bₙ : ContDiffBump (0 : E) := mollifyBump one_pos n
  have hscale : ∀ z : E, bₙ z = b₀ (S • z) := fun z ↦
    ContDiffBump.shrinking_apply_eq one_pos n z
  have hI : (∫ z : E, bₙ z) = (S ^ d)⁻¹ * ∫ z : E, b₀ z := by
    simp_rw [hscale]
    rw [Measure.integral_comp_smul_of_nonneg (μ := volume) b₀ S (hR := hS.le), smul_eq_mul]
  have hI0 : (∫ z : E, b₀ z) ≠ 0 := b₀.integral_pos.ne'
  have hSd : S ^ d ≠ 0 := pow_ne_zero _ hS.ne'
  have hnormed : ∀ z : E, bₙ.normed volume z = S ^ d * b₀.normed volume (S • z) := fun z ↦ by
    rw [ContDiffBump.normed_def, ContDiffBump.normed_def, hI, hscale]
    field_simp
  have hfderiv : ∀ z : E,
      fderiv ℝ (bₙ.normed volume) z =
        (S ^ d * S) • fderiv ℝ (b₀.normed volume) (S • z) := fun z ↦ by
    have hd0 : DifferentiableAt ℝ (b₀.normed volume) (S • z) :=
      (b₀.contDiff_normed (μ := volume) (n := 1)).differentiable one_ne_zero (S • z)
    have hsm : HasFDerivAt (fun w : E ↦ S • w) (S • ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id z).const_smul S
    have hcomp : HasFDerivAt (fun w : E ↦ S ^ d * b₀.normed volume (S • w))
        ((S ^ d) • ((fderiv ℝ (b₀.normed volume) (S • z)).comp (S • ContinuousLinearMap.id ℝ E)))
        z := (hd0.hasFDerivAt.comp z hsm).const_smul (S ^ d)
    rw [funext hnormed, hcomp.fderiv]
    ext v
    simp [mul_smul]
  have hintegrand : ∀ z : E,
      ‖z‖ * ‖fderiv ℝ (bₙ.normed volume) z‖ =
        S ^ d * (‖S • z‖ * ‖fderiv ℝ (b₀.normed volume) (S • z)‖) := fun z ↦ by
    rw [hfderiv z, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ S ^ d * S),
      norm_smul, Real.norm_of_nonneg hS.le]
    ring
  simp_rw [hintegrand]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun u : E ↦ ‖u‖ * ‖fderiv ℝ (b₀.normed volume) u‖) S (hR := hS.le),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hSd, one_mul]
  rfl

private lemma integrable_fderiv_mollifyBump_smul_lp (n : ℕ) (x : E) {g : E → E}
    (hg : Continuous g) (f : Lp ℂ 2 (volume : Measure E)) :
    Integrable
      (fun y : E ↦
        fderiv ℝ ((mollifyBump one_pos n).normed volume) (x - y) (g y) • (f : E → ℂ) y)
      volume := by
  set ρ : E → ℝ := (mollifyBump (E := E) one_pos n).normed volume
  have hρ1 : ContDiff ℝ 1 ρ :=
    (mollifyBump (E := E) one_pos n).contDiff_normed (μ := volume) (n := 1)
  set B_x : Set E := closedBall x (mollifyBump (E := E) one_pos n).rOut
  have hf_ball : IntegrableOn (f : E → ℂ) B_x volume :=
    ((Lp.memLp f).locallyIntegrable one_le_two).integrableOn_isCompact (isCompact_closedBall _ _)
  have hd_cont : Continuous (fun y : E ↦ fderiv ℝ ρ (x - y) (g y)) :=
    (((hρ1.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).clm_apply hg)
  obtain ⟨B_d, hB_d⟩ := (isCompact_closedBall x
    (mollifyBump (E := E) one_pos n).rOut).exists_bound_of_continuousOn hd_cont.continuousOn
  have hdom : Integrable (B_x.indicator fun y : E ↦ max B_d 0 * ‖(f : E → ℂ) y‖) volume :=
    IntegrableOn.integrable_indicator (hf_ball.norm.const_mul (max B_d 0))
      measurableSet_closedBall
  refine hdom.mono' (hd_cont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun y ↦ ?_)
  by_cases h0 : fderiv ℝ ρ (x - y) = 0
  · rw [h0, zero_apply, zero_smul, norm_zero]
    exact indicator_nonneg (fun _ _ ↦ mul_nonneg (le_max_right _ _) (norm_nonneg _)) y
  · have hy_mem : y ∈ B_x := by
      have hm : x - y ∈ tsupport ρ := tsupport_fderiv_subset ℝ (subset_tsupport _ h0)
      rw [(mollifyBump (E := E) one_pos n).tsupport_normed_eq, mem_closedBall,
        dist_zero_right] at hm
      rw [mem_closedBall, dist_comm, dist_eq_norm]; exact hm
    rw [indicator_of_mem hy_mem, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hB_d y hy_mem).trans (le_max_left _ _)) (norm_nonneg _)

/-- Commutator decomposition of the convective pairing against
`mollifySchwartz (mollifyBump one_pos n) volume x`:
$$\int_E f(y)\, D(\rho_n(x - \cdot))(y)(w(y))\,dy
  = - D(\rho_n * f)(x)(w(x)) - R_n(w, f)(x).$$ -/
theorem integral_mul_fderiv_mollifySchwartz_eq (n : ℕ) {w : E → E} {K : ℝ}
    (hK0 : 0 ≤ K) (hlip : ∀ x y : E, ‖w x - w y‖ ≤ K * ‖x - y‖)
    (f : Lp ℂ 2 (volume : Measure E)) (x : E) :
    (∫ y : E,
        (f : E → ℂ) y *
          fderiv ℝ (mollifySchwartz (𝕜 := ℂ) (mollifyBump one_pos n) volume x : E → ℂ) y
            (w y)) =
      -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume f) x (w x) -
        friedrichsComm n w (f : E → ℂ) x := by
  set ρ : E → ℝ := (mollifyBump (E := E) one_pos n).normed volume
  have hw_cont : Continuous w :=
    (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK0]; exact hlip a b).continuous
  have hi_wx := integrable_fderiv_mollifyBump_smul_lp n x (g := fun _ ↦ w x) continuous_const f
  have hi_diff := integrable_fderiv_mollifyBump_smul_lp n x
    (g := fun y ↦ w y - w x) (hw_cont.sub continuous_const) f
  have hlhs : (∫ y : E,
      (f : E → ℂ) y *
        fderiv ℝ (mollifySchwartz (𝕜 := ℂ) (mollifyBump one_pos n) volume x : E → ℂ) y (w y)) =
      -∫ y : E, fderiv ℝ ρ (x - y) (w y) • (f : E → ℂ) y := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [ρ]
    rw [fderiv_mollifySchwartz_apply (mollifyBump one_pos n) volume, Complex.real_smul,
      mul_neg, mul_comm]
    rfl
  rw [hlhs, fderiv_mollifyFun_apply, friedrichsComm]
  have hsplit : (∫ y : E, fderiv ℝ ρ (x - y) (w y) • (f : E → ℂ) y) =
      (∫ y : E, fderiv ℝ ρ (x - y) (w x) • (f : E → ℂ) y) +
        ∫ y : E, fderiv ℝ ρ (x - y) (w y - w x) • (f : E → ℂ) y := by
    rw [← integral_add hi_wx hi_diff]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← add_smul, ← map_add, add_sub_cancel]
  rw [hsplit]
  ring

/-- Pointwise convolution domination of `friedrichsComm n w f` by the nonnegative radial kernel
`k_n z = K * ‖z‖ * ‖fderiv ℝ ρ_n z‖`. -/
theorem norm_friedrichsComm_le (n : ℕ) {w : E → E} {K : ℝ}
    (hlip : ∀ x y : E, ‖w x - w y‖ ≤ K * ‖x - y‖)
    {f : E → ℂ} (hf : LocallyIntegrable f volume) (x : E) :
    ‖friedrichsComm n w f x‖ ≤
      (((fun z : E ↦ K * ‖z‖ * ‖fderiv ℝ ((mollifyBump one_pos n).normed volume) z‖)
        ⋆[lsmul ℝ ℝ, volume] fun y : E ↦ ‖f y‖) x) := by
  set ρ : E → ℝ := (mollifyBump (E := E) one_pos n).normed volume
  set kₙ : E → ℝ := fun z ↦ K * ‖z‖ * ‖fderiv ℝ ρ z‖
  have hρ1 : ContDiff ℝ 1 ρ :=
    (mollifyBump (E := E) one_pos n).contDiff_normed (μ := volume) (n := 1)
  have hk_cont : Continuous kₙ :=
    (continuous_const.mul continuous_norm).mul (hρ1.continuous_fderiv one_ne_zero).norm
  have hk_cs : HasCompactSupport kₙ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (mollifyBump (E := E) one_pos n).rOut) fun z hz ↦ ?_
    simp only [kₙ, Function.mem_support, ne_eq, mul_eq_zero, norm_eq_zero, not_or] at hz
    have hmem : z ∈ tsupport ρ := tsupport_fderiv_subset ℝ (subset_tsupport _ hz.2)
    rwa [(mollifyBump (E := E) one_pos n).tsupport_normed_eq] at hmem
  have hf_norm : LocallyIntegrable (fun y : E ↦ ‖f y‖) volume :=
    locallyIntegrableOn_univ.mp (hf.locallyIntegrableOn univ).norm
  have hce := hk_cs.convolutionExists_left (lsmul ℝ ℝ) hk_cont hf_norm x
  have hint_rhs : Integrable (fun z : E ↦ kₙ z * ‖f (x - z)‖) volume := by
    simpa only [lsmul_apply, smul_eq_mul] using hce.integrable
  have hint_shift : Integrable (fun y : E ↦ kₙ (x - y) * ‖f y‖) volume := by
    have h1 := hint_rhs.comp_sub_left x
    exact h1.congr (Eventually.of_forall fun y ↦ by
      dsimp only [Function.comp_def]; rw [sub_sub_cancel])
  rw [friedrichsComm, convolution_def]
  calc ‖∫ y : E, fderiv ℝ ρ (x - y) (w y - w x) • f y‖
      ≤ ∫ y : E, ‖fderiv ℝ ρ (x - y) (w y - w x) • f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : E, kₙ (x - y) * ‖f y‖ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_shift
          (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc |fderiv ℝ ρ (x - y) (w y - w x)|
            ≤ ‖fderiv ℝ ρ (x - y)‖ * ‖w y - w x‖ := (fderiv ℝ ρ (x - y)).le_opNorm _
          _ ≤ ‖fderiv ℝ ρ (x - y)‖ * (K * ‖y - x‖) :=
              mul_le_mul_of_nonneg_left (hlip y x) (norm_nonneg _)
          _ = kₙ (x - y) := by rw [norm_sub_rev]; dsimp only [kₙ]; ring
    _ = ∫ z : E, lsmul ℝ ℝ (kₙ z) ‖f (x - z)‖ := by
        have hcov := integral_sub_left_eq_self (fun z : E ↦ kₙ z * ‖f (x - z)‖) volume x
        exact (integral_congr_ae (Eventually.of_forall fun y ↦ by
          simp only [sub_sub_cancel])).trans
          (hcov.trans (integral_congr_ae (Eventually.of_forall fun z ↦ by simp)))

/-- Continuity of `x ↦ friedrichsComm n w (f : E → ℂ) x` for Lipschitz `w` and `f ∈ L²(E; ℂ)`. -/
theorem continuous_friedrichsComm (n : ℕ) {w : E → E} {K : ℝ}
    (hK0 : 0 ≤ K) (hlip : ∀ x y : E, ‖w x - w y‖ ≤ K * ‖x - y‖)
    (f : Lp ℂ 2 (volume : Measure E)) :
    Continuous (friedrichsComm n w (f : E → ℂ)) := by
  have hw_cont : Continuous w :=
    (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK0]; exact hlip a b).continuous
  set ρ : E → ℝ := (mollifyBump (E := E) one_pos n).normed volume
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    (mollifyBump (E := E) one_pos n).contDiff_normed (μ := volume)
  have hρ_cs : HasCompactSupport ρ :=
    (mollifyBump (E := E) one_pos n).hasCompactSupport_normed (μ := volume)
  set b := stdOrthonormalBasis ℝ E
  let dρ_i (i : Fin (finrank ℝ E)) : E → ℝ := fun z ↦ fderiv ℝ ρ z (b i)
  have hdρ_cd : ∀ i, ContDiff ℝ 1 (dρ_i i) := fun i ↦
    (hρ_cd.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  have hdρ_cs : ∀ i, HasCompactSupport (dρ_i i) := fun i ↦
    (hρ_cs.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] ℝ ↦ A (b i)) (zero_apply (b i))
  let wf_i (i : Fin (finrank ℝ E)) : E → ℂ := fun y ↦ ⟪b i, w y⟫_ℝ • (f : E → ℂ) y
  have hwf_loc : ∀ i, LocallyIntegrable (wf_i i) volume := fun i ↦ by
    rw [locallyIntegrable_iff]
    intro K_set hK_comp
    have hbi_cont : Continuous (fun y : E ↦ ⟪b i, w y⟫_ℝ) :=
      (innerSL ℝ (b i)).continuous.comp hw_cont
    obtain ⟨M_w, hM_w⟩ := hK_comp.exists_bound_of_continuousOn hbi_cont.continuousOn
    have hf_K : IntegrableOn (f : E → ℂ) K_set volume :=
      ((Lp.memLp f).locallyIntegrable one_le_two).integrableOn_isCompact hK_comp
    have hmeas : AEStronglyMeasurable (wf_i i) (volume.restrict K_set) :=
      hbi_cont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f).restrict
    refine (hf_K.norm.const_mul (max M_w 0)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem hK_comp.measurableSet] with y hy
    dsimp only [wf_i]
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hM_w y hy).trans (le_max_left _ _)) (norm_nonneg _)
  let term1 : E → ℂ := fun x ↦ ∑ i, (dρ_i i ⋆[lsmul ℝ ℝ, volume] wf_i i) x
  let term2 : E → ℂ := fun x ↦ fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume f) x (w x)
  have hterm1_i : ∀ i, Continuous (dρ_i i ⋆[lsmul ℝ ℝ, volume] wf_i i) := fun i ↦
    ((hdρ_cs i).contDiff_convolution_left (lsmul ℝ ℝ) (hdρ_cd i) (hwf_loc i)).continuous
  have hterm1_cont : Continuous term1 := by
    dsimp only [term1]; fun_prop
  have hterm2_cont : Continuous term2 :=
    ((contDiff_mollifyFun (mollifyBump one_pos n) volume f).continuous_fderiv
      (by simp)).clm_apply hw_cont
  have heq : friedrichsComm n w (f : E → ℂ) = fun x ↦ term1 x - term2 x := by
    ext x
    have ht1 : term1 x = ∫ y : E, fderiv ℝ ρ (x - y) (w y) • (f : E → ℂ) y := by
      dsimp only [term1]
      have hi_each : ∀ i : Fin (finrank ℝ E),
          Integrable (fun z : E ↦ dρ_i i z • wf_i i (x - z)) volume := fun i ↦
        ((hdρ_cs i).convolutionExists_left (lsmul ℝ ℝ)
          (hdρ_cd i).continuous (hwf_loc i) x).integrable
      simp_rw [convolution_def, lsmul_apply]
      rw [← integral_finsetSum _ fun i _ ↦ hi_each i]
      have hsum_z : ∀ z : E, (∑ i, dρ_i i z • wf_i i (x - z)) =
          fderiv ℝ ρ z (w (x - z)) • (f : E → ℂ) (x - z) := fun z ↦ by
        dsimp only [dρ_i, wf_i]
        simp_rw [smul_smul, mul_comm (fderiv ℝ ρ z _), ← Finset.sum_smul]
        congr 1
        conv_rhs => rw [← b.sum_repr' (w (x - z)), map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [ContinuousLinearMap.map_smul, smul_eq_mul]
      rw [integral_congr_ae (Eventually.of_forall hsum_z)]
      have hcov := integral_sub_left_eq_self
        (fun z : E ↦ fderiv ℝ ρ z (w (x - z)) • (f : E → ℂ) (x - z)) volume x
      exact hcov.symm.trans (integral_congr_ae (Eventually.of_forall fun y ↦ by
        simp only [sub_sub_cancel]))
    have hid := integral_mul_fderiv_mollifySchwartz_eq n hK0 hlip f x
    have hlhs : (∫ y : E,
        (f : E → ℂ) y *
          fderiv ℝ (mollifySchwartz (𝕜 := ℂ) (mollifyBump one_pos n) volume x : E → ℂ) y (w y)) =
        -term1 x := by
      rw [ht1, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [ρ]
      rw [fderiv_mollifySchwartz_apply (mollifyBump one_pos n) volume, Complex.real_smul,
        mul_neg, mul_comm]
      rfl
    rw [hlhs] at hid
    dsimp only [term2]
    linear_combination hid
  rw [heq]
  exact hterm1_cont.sub hterm2_cont

/-- **Uniform $L^2$ operator bound on the Friedrichs commutator**:
`MemLp (friedrichsComm n w f) 2 volume` and
`(eLpNorm (friedrichsComm n w f) 2 volume).toReal ≤ friedrichsKernelConst E * K * ‖f‖`. -/
theorem memLp_friedrichsComm_and_norm_le (n : ℕ) {w : E → E} {K : ℝ}
    (hK0 : 0 ≤ K) (hlip : ∀ x y : E, ‖w x - w y‖ ≤ K * ‖x - y‖)
    (f : Lp ℂ 2 (volume : Measure E)) :
    MemLp (friedrichsComm n w (f : E → ℂ)) 2 (volume : Measure E) ∧
      (eLpNorm (friedrichsComm n w (f : E → ℂ)) 2 (volume : Measure E)).toReal ≤
        friedrichsKernelConst E * K * ‖f‖ := by
  set ρ : E → ℝ := (mollifyBump (E := E) one_pos n).normed volume
  set kₙ : E → ℝ := fun z ↦ K * ‖z‖ * ‖fderiv ℝ ρ z‖
  have hρ1 : ContDiff ℝ 1 ρ :=
    (mollifyBump (E := E) one_pos n).contDiff_normed (μ := volume) (n := 1)
  have hk_cont : Continuous kₙ :=
    (continuous_const.mul continuous_norm).mul (hρ1.continuous_fderiv one_ne_zero).norm
  have hk_cs : HasCompactSupport kₙ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (mollifyBump (E := E) one_pos n).rOut) fun z hz ↦ ?_
    simp only [kₙ, Function.mem_support, ne_eq, mul_eq_zero, norm_eq_zero, not_or] at hz
    have hmem : z ∈ tsupport ρ := tsupport_fderiv_subset ℝ (subset_tsupport _ hz.2)
    rwa [(mollifyBump (E := E) one_pos n).tsupport_normed_eq] at hmem
  have hk_int : Integrable kₙ volume := hk_cont.integrable_of_hasCompactSupport hk_cs
  have hk_nn : ∀ z : E, 0 ≤ kₙ z := fun z ↦
    mul_nonneg (mul_nonneg hK0 (norm_nonneg _)) (norm_nonneg _)
  have hk_L1 : (eLpNorm kₙ 1 volume).toReal = friedrichsKernelConst E * K := by
    rw [eLpNorm_one_eq_lintegral_eNorm hk_cont.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hk_cont.aestronglyMeasurable]
    have h1 : (∫ z : E, ‖kₙ z‖) = K * ∫ z : E, ‖z‖ * ‖fderiv ℝ ρ z‖ := by
      have heq : (fun z : E ↦ ‖kₙ z‖) = fun z ↦ K * (‖z‖ * ‖fderiv ℝ ρ z‖) := funext fun z ↦ by
        rw [Real.norm_of_nonneg (hk_nn z)]; dsimp only [kₙ]; ring
      rw [heq, integral_const_mul]
    rw [h1, integral_norm_mul_fderiv_mollifyBump_eq n, mul_comm]
  have hyoung := eLpNorm_convolution_le (lsmul ℝ ℝ) (μ := volume)
    hk_cont.aestronglyMeasurable (Lp.aestronglyMeasurable f).norm (p := 2) one_le_two
  have hlsmul_le : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_one.mpr <| opNorm_le_bound _ zero_le_one fun a ↦ ?_
    simpa only [one_mul] using opNorm_le_bound _ (norm_nonneg a) fun b ↦ by simp
  have hconv_nn : ∀ x : E, 0 ≤ (kₙ ⋆[lsmul ℝ ℝ, volume] fun y : E ↦ ‖(f : E → ℂ) y‖) x := fun x ↦ by
    rw [convolution_def]
    exact integral_nonneg fun z ↦ mul_nonneg (hk_nn z) (norm_nonneg _)
  have hmeas_comm : AEStronglyMeasurable (friedrichsComm n w (f : E → ℂ)) volume :=
    (continuous_friedrichsComm n hK0 hlip f).aestronglyMeasurable
  have hk_fin : eLpNorm kₙ 1 volume ≠ (⊤ : ℝ≥0∞) :=
    (memLp_one_iff_integrable.mpr hk_int).eLpNorm_lt_top.ne
  have heLp_le : eLpNorm (friedrichsComm n w (f : E → ℂ)) 2 volume ≤
      ENNReal.ofReal (friedrichsKernelConst E * K) * eLpNorm (f : E → ℂ) 2 volume := by
    calc eLpNorm (friedrichsComm n w (f : E → ℂ)) 2 volume
        ≤ eLpNorm (kₙ ⋆[lsmul ℝ ℝ, volume] fun y : E ↦ ‖(f : E → ℂ) y‖) 2 volume := by
          refine eLpNorm_mono_ae hmeas_comm (Eventually.of_forall fun x ↦ ?_)
          rw [Real.norm_of_nonneg (hconv_nn x)]
          exact norm_friedrichsComm_le n hlip ((Lp.memLp f).locallyIntegrable one_le_two) x
      _ ≤ ‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ * eLpNorm kₙ 1 volume *
            eLpNorm (fun y : E ↦ ‖(f : E → ℂ) y‖) 2 volume := hyoung
      _ ≤ 1 * eLpNorm kₙ 1 volume * eLpNorm (f : E → ℂ) 2 volume := by
          rw [eLpNorm_norm (f : E → ℂ) (Lp.aestronglyMeasurable f)]
          gcongr
      _ = ENNReal.ofReal (friedrichsKernelConst E * K) * eLpNorm (f : E → ℂ) 2 volume := by
          rw [one_mul, ← ENNReal.ofReal_toReal hk_fin, hk_L1]
  have hfin_rhs :
      ENNReal.ofReal (friedrichsKernelConst E * K) * eLpNorm (f : E → ℂ) 2 volume < (⊤ : ℝ≥0∞) :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f)
  refine ⟨heLp_le.trans_lt hfin_rhs, ?_⟩
  have htoReal := ENNReal.toReal_mono (ne_of_lt hfin_rhs) heLp_le
  have hnn : 0 ≤ friedrichsKernelConst E * K := mul_nonneg (friedrichsKernelConst_nonneg E) hK0
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn, ← Lp.norm_def] at htoReal
  exact htoReal

/-- Integration by parts for a weakly divergence-free vector field `w` against `φ ∈ 𝓢(E, ℂ)` and
`mollifySchwartz (mollifyBump one_pos n) volume x`:
`friedrichsComm n w φ x = (ρ_n * (y ↦ fderiv ℝ φ y (w y))) x - fderiv ℝ (ρ_n * φ) x (w x)`. -/
private lemma friedrichsComm_schwartz_eq (n : ℕ) {w : E → E} {K : ℝ}
    (hK0 : 0 ≤ K) (hlip : ∀ x y : E, ‖w x - w y‖ ≤ K * ‖x - y‖)
    (hdiv : IsWeakDivergenceFreeOn volume ⊤ w) (φ : 𝓢(E, ℂ)) (x : E) :
    friedrichsComm n w (φ : E → ℂ) x =
      (((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume]
        fun y : E ↦ fderiv ℝ (φ : E → ℂ) y (w y)) x) -
      fderiv ℝ ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] (φ : E → ℂ)) x
        (w x) := by
  set ρ : E → ℝ := (mollifyBump (E := E) one_pos n).normed volume
  have hρ_cd : ContDiff ℝ ∞ ρ := (mollifyBump (E := E) one_pos n).contDiff_normed (μ := volume)
  have hρ_cs : HasCompactSupport ρ :=
    (mollifyBump (E := E) one_pos n).hasCompactSupport_normed (μ := volume)
  have hw_cont : Continuous w :=
    (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK0]; exact hlip a b).continuous
  let ψ_c : E → ℂ := fun y ↦ ρ (x - y) • φ y
  have hψ_cd : ContDiff ℝ ∞ ψ_c :=
    (hρ_cd.comp (contDiff_const.sub contDiff_id)).smul (φ.smooth ⊤)
  have hψ_cs : HasCompactSupport ψ_c := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall x (mollifyBump (E := E) one_pos n).rOut) fun y hy ↦ ?_
    simp only [ψ_c, Function.mem_support, ne_eq, smul_eq_zero, not_or] at hy
    have hmem : x - y ∈ Function.support ρ := hy.1
    rw [(mollifyBump (E := E) one_pos n).support_normed_eq, mem_ball, dist_zero_right] at hmem
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact hmem.le
  let ψ_re : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨Complex.reCLM ∘ ψ_c, Complex.reCLM.contDiff.comp hψ_cd,
      hψ_cs.comp_left rfl, subset_univ _⟩
  let ψ_im : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨Complex.imCLM ∘ ψ_c, Complex.imCLM.contDiff.comp hψ_cd,
      hψ_cs.comp_left rfl, subset_univ _⟩
  have horth_re : ∫ y : E, ⟪∇ (ψ_re : E → ℝ) y, w y⟫_ℝ = 0 :=
    hdiv.integral_gradient_inner_eq_zero ψ_re
  have horth_im : ∫ y : E, ⟪∇ (ψ_im : E → ℝ) y, w y⟫_ℝ = 0 :=
    hdiv.integral_gradient_inner_eq_zero ψ_im
  have hfderiv_ψ : ∀ y : E,
      HasFDerivAt ψ_c
        (ρ (x - y) • fderiv ℝ (φ : E → ℂ) y + (-(fderiv ℝ ρ (x - y))).smulRight (φ y)) y := by
    intro y
    have hdρ : HasFDerivAt (fun z : E ↦ ρ (x - z)) (-(fderiv ℝ ρ (x - y))) y := by
      have hsub : HasFDerivAt (fun z : E ↦ x - z) (-ContinuousLinearMap.id ℝ E) y := by
        convert (hasFDerivAt_const x y).sub (hasFDerivAt_id y) using 2 <;> simp
      have h1 := ((mollifyBump (E := E) one_pos n).contDiff_normed (μ := volume) (n := 1)
        |>.differentiable one_ne_zero (x - y)).hasFDerivAt.comp y hsub
      simpa only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id, Function.comp_def]
        using h1
    convert hdρ.smul ((φ.smooth 1).differentiable one_ne_zero y).hasFDerivAt using 1
  have hcont_dψ : Continuous (fun y : E ↦ fderiv ℝ ψ_c y (w y)) :=
    (hψ_cd.continuous_fderiv (by simp)).clm_apply hw_cont
  have hcs_dψ : HasCompactSupport (fun y : E ↦ fderiv ℝ ψ_c y (w y)) :=
    HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun y hy ↦ by
      by_contra hnot
      have h0 : fderiv ℝ ψ_c y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (tsupport_fderiv_subset ℝ hm))
      exact hy (by simp [h0])
  have hint_c : Integrable (fun y : E ↦ fderiv ℝ ψ_c y (w y)) volume :=
    hcont_dψ.integrable_of_hasCompactSupport hcs_dψ
  have horth_c : ∫ y : E, fderiv ℝ ψ_c y (w y) = 0 := by
    have hre_pt : ∀ y : E, ⟪∇ (ψ_re : E → ℝ) y, w y⟫_ℝ = Complex.re (fderiv ℝ ψ_c y (w y)) :=
      fun y ↦ by
        have hd := Complex.reCLM.hasFDerivAt.comp y (hfderiv_ψ y)
        rw [inner_gradient_left]
        change fderiv ℝ (Complex.reCLM ∘ ψ_c) y (w y) = _
        rw [hd.fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, (hfderiv_ψ y).fderiv]
    have him_pt : ∀ y : E, ⟪∇ (ψ_im : E → ℝ) y, w y⟫_ℝ = Complex.im (fderiv ℝ ψ_c y (w y)) :=
      fun y ↦ by
        have hd := Complex.imCLM.hasFDerivAt.comp y (hfderiv_ψ y)
        rw [inner_gradient_left]
        change fderiv ℝ (Complex.imCLM ∘ ψ_c) y (w y) = _
        rw [hd.fderiv, ContinuousLinearMap.comp_apply, Complex.imCLM_apply, (hfderiv_ψ y).fderiv]
    apply Complex.ext
    · rw [Complex.zero_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
      simpa only [Function.comp_def, Complex.reCLM_apply, ← hre_pt] using horth_re
    · rw [Complex.zero_im, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_c]
      simpa only [Function.comp_def, Complex.imCLM_apply, ← him_pt] using horth_im
  have hi_conv : Integrable (fun y : E ↦ ρ (x - y) • fderiv ℝ (φ : E → ℂ) y (w y)) volume := by
    have hce := hρ_cs.convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
      (hρ_cd.continuous.locallyIntegrable (μ := volume))
      (((φ.smooth 1).continuous_fderiv one_ne_zero).clm_apply hw_cont) x
    have h1 := hce.integrable.comp_sub_left x
    exact h1.congr (Eventually.of_forall fun y ↦ by
      dsimp only [Function.comp_def, lsmul_apply]; rw [sub_sub_cancel])
  have hi_dρ : Integrable (fun y : E ↦ fderiv ℝ ρ (x - y) (w y) • (φ : E → ℂ) y) volume := by
    have hsum_eq : (fun y : E ↦ fderiv ℝ ρ (x - y) (w y) • (φ : E → ℂ) y) =
        fun y ↦ ρ (x - y) • fderiv ℝ (φ : E → ℂ) y (w y) - fderiv ℝ ψ_c y (w y) := funext fun y ↦ by
      rw [(hfderiv_ψ y).fderiv]
      simp [sub_eq_add_neg]
    rw [hsum_eq]
    exact hi_conv.sub hint_c
  have hibp : (∫ y : E, fderiv ℝ ρ (x - y) (w y) • (φ : E → ℂ) y) =
      ∫ y : E, ρ (x - y) • fderiv ℝ (φ : E → ℂ) y (w y) := by
    have hpt : (fun y : E ↦ fderiv ℝ ψ_c y (w y)) =
        fun y ↦ ρ (x - y) • fderiv ℝ (φ : E → ℂ) y (w y) -
          fderiv ℝ ρ (x - y) (w y) • (φ : E → ℂ) y := funext fun y ↦ by
      rw [(hfderiv_ψ y).fderiv]
      simp [sub_eq_add_neg]
    rw [hpt, integral_sub hi_conv hi_dρ] at horth_c
    exact (sub_eq_zero.mp horth_c).symm
  set φ_Lp : Lp ℂ 2 (volume : Measure E) := φ.toLp 2 volume
  have hmoll_eq : mollifyFun (mollifyBump one_pos n) volume φ_Lp =
      ρ ⋆[lsmul ℝ ℝ, volume] (φ : E → ℂ) :=
    mollifyFun_toLp_schwartz (mollifyBump one_pos n) volume φ
  have hid := integral_mul_fderiv_mollifySchwartz_eq n hK0 hlip φ_Lp x
  have hlhs : (∫ y : E,
      (φ_Lp : E → ℂ) y *
        fderiv ℝ (mollifySchwartz (𝕜 := ℂ) (mollifyBump one_pos n) volume x : E → ℂ) y (w y)) =
      -∫ y : E, fderiv ℝ ρ (x - y) (w y) • (φ : E → ℂ) y := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp 2 volume] with y hy
    dsimp only [ρ]
    rw [hy, fderiv_mollifySchwartz_apply (mollifyBump one_pos n) volume, Complex.real_smul,
      mul_neg, mul_comm]
    rfl
  have hcomm_eq : friedrichsComm n w (φ_Lp : E → ℂ) x = friedrichsComm n w (φ : E → ℂ) x := by
    rw [friedrichsComm, friedrichsComm]
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp 2 volume] with y hy
    rw [hy]
  rw [hlhs, hibp, hmoll_eq, hcomm_eq] at hid
  have hconv_rhs : (∫ y : E, ρ (x - y) • fderiv ℝ (φ : E → ℂ) y (w y)) =
      (ρ ⋆[lsmul ℝ ℝ, volume] fun y : E ↦ fderiv ℝ (φ : E → ℂ) y (w y)) x := by
    rw [convolution_def]
    have hcov := integral_sub_left_eq_self
      (fun z : E ↦ ρ z • fderiv ℝ (φ : E → ℂ) (x - z) (w (x - z))) volume x
    exact (integral_congr_ae (Eventually.of_forall fun y ↦ by
      simp only [sub_sub_cancel])).trans hcov
  rw [hconv_rhs] at hid
  linear_combination hid

private lemma fderiv_normed_convolution_schwartz (n : ℕ) (φ : 𝓢(E, ℂ)) (x : E) :
    fderiv ℝ ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] (φ : E → ℂ)) x =
      ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ (φ : E → ℂ)) x := by
  set ρ : E → ℝ := (mollifyBump (E := E) one_pos n).normed volume
  have hρ_int : Integrable ρ volume :=
    (mollifyBump (E := E) one_pos n).integrable_normed (μ := volume)
  set C_dφ : ℝ := SchwartzMap.seminorm ℝ 0 1 φ
  have hdφ_le : ∀ z : E, ‖fderiv ℝ (φ : E → ℂ) z‖ ≤ C_dφ := fun z ↦ by
    simpa [norm_iteratedFDeriv_one] using φ.le_seminorm ℝ 0 1 z
  have hconv_eq : ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] (φ : E → ℂ)) =
      fun y : E ↦ ∫ t : E, ρ t • (φ : E → ℂ) (y - t) :=
    funext fun y ↦ by rw [convolution_def]; rfl
  have hρ_cont : Continuous ρ :=
    ((mollifyBump (E := E) one_pos n).contDiff_normed (μ := volume) (n := 0)).continuous
  have hmeas_y : ∀ y : E,
      AEStronglyMeasurable (fun t : E ↦ ρ t • (φ : E → ℂ) (y - t)) volume := fun y ↦ by
    have hc : Continuous fun t : E ↦ ρ t • (φ : E → ℂ) (y - t) :=
      hρ_cont.smul (φ.continuous.comp (continuous_const.sub continuous_id))
    exact hc.aestronglyMeasurable
  have hmeas_dx : AEStronglyMeasurable
      (fun t : E ↦ ρ t • fderiv ℝ (φ : E → ℂ) (x - t)) volume := by
    have hc : Continuous fun t : E ↦ ρ t • fderiv ℝ (φ : E → ℂ) (x - t) :=
      hρ_cont.smul (((φ.smooth 1).continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id))
    exact hc.aestronglyMeasurable
  have hd : HasFDerivAt (fun y : E ↦ ∫ t : E, ρ t • (φ : E → ℂ) (y - t))
      (∫ t : E, ρ t • fderiv ℝ (φ : E → ℂ) (x - t)) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun y t ↦ ρ t • fderiv ℝ (φ : E → ℂ) (y - t))
      (ball_mem_nhds x one_pos) (Eventually.of_forall hmeas_y)
      ((((mollifyBump (E := E) one_pos n).hasCompactSupport_normed
        (μ := volume)).convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
        hρ_int.locallyIntegrable φ.continuous x).integrable)
      hmeas_dx (Eventually.of_forall fun t y _ ↦ ?_) (hρ_int.mul_const C_dφ)
      (Eventually.of_forall fun t y _ ↦ ?_)
    · rw [norm_smul, Real.norm_of_nonneg ((mollifyBump one_pos n).nonneg_normed t)]
      exact mul_le_mul_of_nonneg_left (hdφ_le (y - t)) ((mollifyBump one_pos n).nonneg_normed t)
    · have hsub : HasFDerivAt (fun z : E ↦ z - t) (ContinuousLinearMap.id ℝ E) y := by
        convert (hasFDerivAt_id y).sub (hasFDerivAt_const t y) using 2 <;> simp
      have h1 := ((((φ.smooth 1).differentiable one_ne_zero (y - t)).hasFDerivAt.comp y
        hsub).const_smul (ρ t))
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, Pi.smul_def] using h1
  rw [hconv_eq, hd.fderiv, convolution_def]
  rfl

private lemma norm_fderiv_schwartz_sub_conv_le {w : E → E} {K : ℝ} (hK0 : 0 ≤ K)
    (hlin : ∀ y : E, ‖w y‖ ≤ ‖w 0‖ + K * ‖y‖) (φ : 𝓢(E, ℂ)) (n : ℕ) (x : E) :
    ‖fderiv ℝ (φ : E → ℂ) x (w x) -
      fderiv ℝ ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] (φ : E → ℂ)) x
        (w x)‖ ≤
    (‖w 0‖ + K) *
      ‖((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ (φ : E → ℂ)) x -
        fderiv ℝ (φ : E → ℂ) x‖ +
    K * ‖(((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume]
      fun y : E ↦ ‖y‖ • fderiv ℝ (φ : E → ℂ) y) x - ‖x‖ • fderiv ℝ (φ : E → ℂ) x)‖ +
    K * (((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume]
      fun y : E ↦ ‖fderiv ℝ (φ : E → ℂ) y‖) x) * (mollifyBump (E := E) one_pos n).rOut := by
  let xd_f : E → E →L[ℝ] ℂ := fun y ↦ ‖y‖ • fderiv ℝ (φ : E → ℂ) y
  rw [norm_sub_rev, fderiv_normed_convolution_schwartz n φ x]
  set D_n : E →L[ℝ] ℂ :=
    ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ (φ : E → ℂ)) x -
      fderiv ℝ (φ : E → ℂ) x
  have h1 : ‖D_n (w x)‖ ≤ (‖w 0‖ * ‖D_n‖) + K * (‖x‖ * ‖D_n‖) := by
    calc ‖D_n (w x)‖ ≤ ‖D_n‖ * (‖w 0‖ + K * ‖x‖) :=
          (D_n.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hlin x) (norm_nonneg _))
      _ = ‖w 0‖ * ‖D_n‖ + K * (‖x‖ * ‖D_n‖) := by ring
  have hxDn : ‖x‖ * ‖D_n‖ ≤
      ‖((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] xd_f) x - xd_f x‖ +
      ‖D_n‖ + ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume]
        fun y : E ↦ ‖fderiv ℝ (φ : E → ℂ) y‖) x * (mollifyBump (E := E) one_pos n).rOut := by
    have hxD_eq : ‖x‖ • D_n =
        (((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] xd_f) x - xd_f x) +
        ∫ t : E, (mollifyBump one_pos n).normed volume t •
          ((‖x‖ - ‖x - t‖) • fderiv ℝ (φ : E → ℂ) (x - t)) := by
      have hi_df : Integrable
          (fun t : E ↦
            (mollifyBump one_pos n).normed volume t • fderiv ℝ (φ : E → ℂ) (x - t)) volume :=
        (((mollifyBump (E := E) one_pos n).hasCompactSupport_normed
          (μ := volume)).convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
          ((mollifyBump (E := E) one_pos n).contDiff_normed
            (μ := volume) (n := 0)).continuous.locallyIntegrable
          ((φ.smooth 1).continuous_fderiv one_ne_zero) x).integrable
      have hi_xdf : Integrable
          (fun t : E ↦ (mollifyBump one_pos n).normed volume t • xd_f (x - t)) volume :=
        (((mollifyBump (E := E) one_pos n).hasCompactSupport_normed
          (μ := volume)).convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
          ((mollifyBump (E := E) one_pos n).contDiff_normed
            (μ := volume) (n := 0)).continuous.locallyIntegrable
          (continuous_norm.smul ((φ.smooth 1).continuous_fderiv one_ne_zero)) x).integrable
      have hsmul_int : ‖x‖ • ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume]
          fderiv ℝ (φ : E → ℂ)) x =
          ∫ t : E, (mollifyBump one_pos n).normed volume t •
            (‖x‖ • fderiv ℝ (φ : E → ℂ) (x - t)) := by
        rw [convolution_def, ← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only [lsmul_apply]; rw [smul_comm]
      dsimp only [D_n, xd_f]
      rw [smul_sub, hsmul_int, convolution_def]
      have hi_x_df : Integrable
          (fun t : E ↦ (mollifyBump one_pos n).normed volume t •
            (‖x‖ • fderiv ℝ (φ : E → ℂ) (x - t))) volume :=
        (hi_df.smul ‖x‖).congr (Eventually.of_forall fun t ↦ by rw [Pi.smul_apply, smul_comm])
      have hcomb : (∫ t : E, (mollifyBump one_pos n).normed volume t •
            (‖x‖ • fderiv ℝ (φ : E → ℂ) (x - t))) -
          (∫ t : E, (mollifyBump one_pos n).normed volume t •
            (‖x - t‖ • fderiv ℝ (φ : E → ℂ) (x - t))) =
          ∫ t : E, (mollifyBump one_pos n).normed volume t •
            ((‖x‖ - ‖x - t‖) • fderiv ℝ (φ : E → ℂ) (x - t)) := by
        rw [← integral_sub hi_x_df hi_xdf]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only [xd_f]; rw [← smul_sub, sub_smul]
      simp only [lsmul_apply]
      rw [← hcomb]; abel
    have hrem_le : ‖∫ t : E, (mollifyBump one_pos n).normed volume t •
        ((‖x‖ - ‖x - t‖) • fderiv ℝ (φ : E → ℂ) (x - t))‖ ≤
        ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume]
          fun y : E ↦ ‖fderiv ℝ (φ : E → ℂ) y‖) x * (mollifyBump (E := E) one_pos n).rOut := by
      have hi_ndf : Integrable
          (fun t : E ↦
            (mollifyBump one_pos n).normed volume t * ‖fderiv ℝ (φ : E → ℂ) (x - t)‖)
          volume := by
        simpa only [lsmul_apply, smul_eq_mul] using
          (((mollifyBump (E := E) one_pos n).hasCompactSupport_normed
            (μ := volume)).convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
            ((mollifyBump (E := E) one_pos n).contDiff_normed
              (μ := volume) (n := 0)).continuous.locallyIntegrable
            ((φ.smooth 1).continuous_fderiv one_ne_zero).norm x).integrable
      calc ‖∫ t : E, (mollifyBump one_pos n).normed volume t •
            ((‖x‖ - ‖x - t‖) • fderiv ℝ (φ : E → ℂ) (x - t))‖
          ≤ ∫ t : E, ((mollifyBump one_pos n).normed volume t *
                ‖fderiv ℝ (φ : E → ℂ) (x - t)‖) *
              (mollifyBump (E := E) one_pos n).rOut := by
            refine (norm_integral_le_integral_norm _).trans <|
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (hi_ndf.mul_const _) (Eventually.of_forall fun t ↦ ?_)
            dsimp only
            by_cases ht0 : (mollifyBump one_pos n).normed volume t = 0
            · simp [ht0]
            · have hmem : t ∈ Function.support ((mollifyBump (E := E) one_pos n).normed volume) :=
                ht0
              rw [(mollifyBump (E := E) one_pos n).support_normed_eq, mem_ball,
                dist_zero_right] at hmem
              rw [norm_smul, norm_smul,
                Real.norm_of_nonneg ((mollifyBump one_pos n).nonneg_normed t), Real.norm_eq_abs]
              have habs : |‖x‖ - ‖x - t‖| ≤ (mollifyBump (E := E) one_pos n).rOut :=
                (abs_norm_sub_norm_le x (x - t)).trans (by rw [sub_sub_cancel]; exact hmem.le)
              calc (mollifyBump one_pos n).normed volume t *
                    (|‖x‖ - ‖x - t‖| * ‖fderiv ℝ (φ : E → ℂ) (x - t)‖)
                  ≤ (mollifyBump one_pos n).normed volume t *
                      ((mollifyBump (E := E) one_pos n).rOut * ‖fderiv ℝ (φ : E → ℂ) (x - t)‖) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right habs (norm_nonneg _))
                      ((mollifyBump one_pos n).nonneg_normed t)
                _ = ((mollifyBump one_pos n).normed volume t * ‖fderiv ℝ (φ : E → ℂ) (x - t)‖) *
                      (mollifyBump (E := E) one_pos n).rOut := by ring
        _ = ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume]
              fun y : E ↦ ‖fderiv ℝ (φ : E → ℂ) y‖) x *
              (mollifyBump (E := E) one_pos n).rOut := by
            rw [integral_mul_const, convolution_def]; rfl
    have hnorm_xD : ‖x‖ * ‖D_n‖ = ‖‖x‖ • D_n‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x)]
    rw [hnorm_xD, hxD_eq]
    linarith [norm_add_le
      (((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] xd_f) x - xd_f x)
      (∫ t : E, (mollifyBump one_pos n).normed volume t •
        ((‖x‖ - ‖x - t‖) • fderiv ℝ (φ : E → ℂ) (x - t))), norm_nonneg D_n]
  have hstep : ‖D_n (w x)‖ ≤ (‖w 0‖ + K) * ‖D_n‖ +
      K * ‖((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] xd_f) x - xd_f x‖ +
      K * ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume]
        fun y : E ↦ ‖fderiv ℝ (φ : E → ℂ) y‖) x * (mollifyBump (E := E) one_pos n).rOut := by
    nlinarith [hK0]
  dsimp only [D_n, xd_f] at hstep ⊢
  rwa [sub_apply] at hstep

private lemma tendsto_eLpNorm_friedrichsComm_schwartz {w : E → E} {K : ℝ}
    (hK0 : 0 ≤ K) (hlip : ∀ x y : E, ‖w x - w y‖ ≤ K * ‖x - y‖)
    (hdiv : IsWeakDivergenceFreeOn volume ⊤ w) (φ : 𝓢(E, ℂ)) :
    Tendsto (fun n : ℕ ↦ eLpNorm (friedrichsComm n w (φ : E → ℂ)) 2 volume) atTop (𝓝 0) := by
  have hw_cont : Continuous w :=
    (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK0]; exact hlip a b).continuous
  have hlin : ∀ y : E, ‖w y‖ ≤ ‖w 0‖ + K * ‖y‖ := fun y ↦ by
    calc ‖w y‖ = ‖w 0 + (w y - w 0)‖ := by abel_nf
      _ ≤ ‖w 0‖ + ‖w y - w 0‖ := norm_add_le _ _
      _ ≤ ‖w 0‖ + K * ‖y - 0‖ := by gcongr; exact hlip y 0
      _ = ‖w 0‖ + K * ‖y‖ := by rw [sub_zero]
  obtain ⟨hm0, hm1⟩ := memLp_two_norm_fderiv_schwartz φ
  set g : E → ℂ := fun y ↦ fderiv ℝ (φ : E → ℂ) y (w y)
  have hg_cont : Continuous g := ((φ.smooth 1).continuous_fderiv one_ne_zero).clm_apply hw_cont
  have hg_mem : MemLp g 2 volume := by
    refine (hm0.const_mul ‖w 0‖ |>.add (hm1.const_mul K)).mono' hg_cont.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only [g]
    calc ‖fderiv ℝ (φ : E → ℂ) y (w y)‖
        ≤ ‖fderiv ℝ (φ : E → ℂ) y‖ * (‖w 0‖ + K * ‖y‖) :=
          (le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hlin y) (norm_nonneg _))
      _ = ‖w 0‖ * ‖fderiv ℝ (φ : E → ℂ) y‖ + K * (‖y‖ * ‖fderiv ℝ (φ : E → ℂ) y‖) := by ring
  have ht1 : Tendsto (fun n : ℕ ↦
      eLpNorm (((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] g) - g) 2 volume)
      atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top
      (tendsto_rOut_mollifyBump one_pos) hg_mem
  have hdf_mem : MemLp (fderiv ℝ (φ : E → ℂ)) 2 volume := by
    rw [show fderiv ℝ (φ : E → ℂ) = ⇑(SchwartzMap.fderivCLM ℝ E ℂ φ) from
      funext fun x ↦ (SchwartzMap.fderivCLM_apply ℝ φ x).symm]
    exact (SchwartzMap.fderivCLM ℝ E ℂ φ).memLp 2 volume
  have ht_df : Tendsto (fun n : ℕ ↦
      eLpNorm (((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ (φ : E → ℂ)) -
        fderiv ℝ (φ : E → ℂ)) 2 volume) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top
      (tendsto_rOut_mollifyBump one_pos) hdf_mem
  let xd_f : E → E →L[ℝ] ℂ := fun y ↦ ‖y‖ • fderiv ℝ (φ : E → ℂ) y
  have hxd_mem : MemLp xd_f 2 volume :=
    hm1.mono'
      (continuous_norm.smul ((φ.smooth 1).continuous_fderiv one_ne_zero)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        dsimp only [xd_f]; rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)])
  have ht_xdf : Tendsto (fun n : ℕ ↦
      eLpNorm (((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] xd_f) - xd_f) 2 volume)
      atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top
      (tendsto_rOut_mollifyBump one_pos) hxd_mem
  have ht2 : Tendsto (fun n : ℕ ↦
      eLpNorm (fun x : E ↦ g x -
        fderiv ℝ ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] (φ : E → ℂ)) x (w x))
      2 volume) atTop (𝓝 0) := by
    have heLp_le_n : ∀ n : ℕ,
        eLpNorm (fun x : E ↦ g x -
          fderiv ℝ ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] (φ : E → ℂ)) x
            (w x))
          2 volume ≤
        ENNReal.ofReal (‖w 0‖ + K) *
          eLpNorm
            (((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ (φ : E → ℂ)) -
              fderiv ℝ (φ : E → ℂ)) 2 volume +
        ENNReal.ofReal K *
          eLpNorm (((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] xd_f) - xd_f)
            2 volume +
        ENNReal.ofReal (K * (mollifyBump (E := E) one_pos n).rOut) *
          eLpNorm (fderiv ℝ (φ : E → ℂ)) 2 volume := fun n ↦ by
      set δ_df : E → E →L[ℝ] ℂ :=
        ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ (φ : E → ℂ)) -
          fderiv ℝ (φ : E → ℂ)
      set δ_xdf : E → E →L[ℝ] ℂ :=
        ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] xd_f) - xd_f
      have hm_lhs : AEStronglyMeasurable
          (fun x : E ↦ g x -
            fderiv ℝ ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] (φ : E → ℂ)) x
              (w x))
          volume :=
        (hg_cont.sub ((((mollifyBump (E := E) one_pos n).hasCompactSupport_normed
          (μ := volume)).contDiff_convolution_left (lsmul ℝ ℝ)
          ((mollifyBump (E := E) one_pos n).contDiff_normed (μ := volume) (n := 1))
          φ.integrable.locallyIntegrable).continuous_fderiv one_ne_zero
          |>.clm_apply hw_cont)).aestronglyMeasurable
      let A₁ : E → ℝ := (‖w 0‖ + K) • fun x ↦ ‖δ_df x‖
      let A₂ : E → ℝ := K • fun x ↦ ‖δ_xdf x‖
      let A₃ : E → ℝ := (K * (mollifyBump (E := E) one_pos n).rOut) •
        ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume]
          fun y : E ↦ ‖fderiv ℝ (φ : E → ℂ) y‖)
      have hconv_nn : ∀ x : E, 0 ≤ ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume]
          fun y : E ↦ ‖fderiv ℝ (φ : E → ℂ) y‖) x := fun x ↦ by
        rw [convolution_def]
        exact integral_nonneg fun t ↦
          mul_nonneg ((mollifyBump one_pos n).nonneg_normed t) (norm_nonneg _)
      calc eLpNorm (fun x : E ↦ g x -
            fderiv ℝ ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] (φ : E → ℂ)) x
              (w x))
            2 volume
          ≤ eLpNorm (fun x : E ↦ A₁ x + A₂ x + A₃ x) 2 volume := by
            refine eLpNorm_mono_ae hm_lhs (Eventually.of_forall fun x ↦ ?_)
            have hnn : 0 ≤ A₁ x + A₂ x + A₃ x :=
              add_nonneg (add_nonneg
                (mul_nonneg (add_nonneg (norm_nonneg _) hK0) (norm_nonneg _))
                (mul_nonneg hK0 (norm_nonneg _)))
                (mul_nonneg (mul_nonneg hK0 (mollifyBump (E := E) one_pos n).rOut_pos.le)
                  (hconv_nn x))
            rw [Real.norm_of_nonneg hnn]
            refine (norm_fderiv_schwartz_sub_conv_le hK0 hlin φ n x).trans_eq ?_
            simp only [A₁, A₂, A₃, δ_df, δ_xdf, xd_f, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            ring
        _ ≤ eLpNorm (fun x : E ↦ A₁ x + A₂ x) 2 volume + eLpNorm A₃ 2 volume :=
            eLpNorm_add_le (f := fun x ↦ A₁ x + A₂ x) (g := A₃) (p := 2) (μ := volume) one_le_two
        _ ≤ eLpNorm A₁ 2 volume + eLpNorm A₂ 2 volume + eLpNorm A₃ 2 volume :=
            add_le_add (eLpNorm_add_le (f := A₁) (g := A₂) (p := 2) (μ := volume) one_le_two) le_rfl
        _ ≤ ENNReal.ofReal (‖w 0‖ + K) * eLpNorm δ_df 2 volume +
            ENNReal.ofReal K * eLpNorm δ_xdf 2 volume +
            ENNReal.ofReal (K * (mollifyBump (E := E) one_pos n).rOut) *
              eLpNorm (fderiv ℝ (φ : E → ℂ)) 2 volume := by
            have he1 : eLpNorm A₁ 2 volume =
                ENNReal.ofReal (‖w 0‖ + K) * eLpNorm δ_df 2 volume := by
              dsimp only [A₁]
              rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (add_nonneg (norm_nonneg _) hK0),
                eLpNorm_norm _ (((((mollifyBump one_pos n).integrable_normed
                  (μ := volume)).aestronglyMeasurable.convolution
                  (lsmul ℝ ℝ) hdf_mem.aestronglyMeasurable).sub hdf_mem.aestronglyMeasurable))]
            have he2 : eLpNorm A₂ 2 volume = ENNReal.ofReal K * eLpNorm δ_xdf 2 volume := by
              dsimp only [A₂]
              rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hK0,
                eLpNorm_norm _ (((((mollifyBump one_pos n).integrable_normed
                  (μ := volume)).aestronglyMeasurable.convolution
                  (lsmul ℝ ℝ) hxd_mem.aestronglyMeasurable).sub hxd_mem.aestronglyMeasurable))]
            have he3 : eLpNorm A₃ 2 volume ≤
                ENNReal.ofReal (K * (mollifyBump (E := E) one_pos n).rOut) *
                  eLpNorm (fderiv ℝ (φ : E → ℂ)) 2 volume := by
              dsimp only [A₃]
              rw [eLpNorm_const_smul,
                Real.eNorm_of_nonneg
                  (mul_nonneg hK0 (mollifyBump (E := E) one_pos n).rOut_pos.le)]
              gcongr
              exact (TauCeti.eLpNorm_normed_convolution_le ENNReal.ofNat_ne_top
                (mollifyBump one_pos n) hdf_mem.norm).trans_eq
                (eLpNorm_norm (fderiv ℝ (φ : E → ℂ)) hdf_mem.aestronglyMeasurable)
            rw [he1, he2]; gcongr
    have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (‖w 0‖ + K) *
        eLpNorm
          (((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ (φ : E → ℂ)) -
            fderiv ℝ (φ : E → ℂ)) 2 volume) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul ht_df (Or.inr ENNReal.ofReal_ne_top)
    have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal K *
        eLpNorm (((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] xd_f) - xd_f)
          2 volume)
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul ht_xdf (Or.inr ENNReal.ofReal_ne_top)
    have h3 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (K * (mollifyBump (E := E) one_pos n).rOut) *
        eLpNorm (fderiv ℝ (φ : E → ℂ)) 2 volume) atTop (𝓝 0) := by
      have hof : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (K * (mollifyBump (E := E) one_pos n).rOut))
          atTop (𝓝 0) := by
        simpa [mul_zero] using ENNReal.tendsto_ofReal
          (tendsto_rOut_mollifyBump (E := E) one_pos |>.const_mul K)
      simpa using ENNReal.Tendsto.mul_const hof (Or.inr hdf_mem.eLpNorm_lt_top.ne)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (h1.add h2).add h3) (fun _ ↦ zero_le) heLp_le_n
  have hsum_le : ∀ n : ℕ, eLpNorm (friedrichsComm n w (φ : E → ℂ)) 2 volume ≤
      eLpNorm (((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] g) - g) 2 volume +
      eLpNorm (fun x : E ↦ g x -
        fderiv ℝ ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] (φ : E → ℂ)) x (w x))
        2 volume := fun n ↦ by
    have heq_fn : friedrichsComm n w (φ : E → ℂ) = fun x ↦
        (((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] g) - g) x +
        (g x - fderiv ℝ ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] (φ : E → ℂ)) x
          (w x)) := funext fun x ↦ by
      rw [friedrichsComm_schwartz_eq n hK0 hlip hdiv φ x]
      dsimp only [g, Pi.sub_apply]; ring
    rw [heq_fn]
    exact eLpNorm_add_le
      (f := ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] g) - g)
      (g := fun x : E ↦ g x -
        fderiv ℝ ((mollifyBump one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] (φ : E → ℂ)) x (w x))
      (p := 2) (μ := volume) one_le_two
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ht1.add ht2) (fun _ ↦ zero_le) hsum_le

/-- **Strong $L^2$ vanishing of the Friedrichs commutator**: for any $K$-Lipschitz weakly
divergence-free field `w : E → E` and any `f ∈ L²(E; ℂ)`,
`(eLpNorm (friedrichsComm n w f) 2 volume).toReal → 0` as `n → ∞`. -/
theorem tendsto_eLpNorm_friedrichsComm_zero {w : E → E} {K : ℝ}
    (hK0 : 0 ≤ K) (hlip : ∀ x y : E, ‖w x - w y‖ ≤ K * ‖x - y‖)
    (hdiv : IsWeakDivergenceFreeOn volume ⊤ w) (f : Lp ℂ 2 (volume : Measure E)) :
    Tendsto (fun n : ℕ ↦ (eLpNorm (friedrichsComm n w (f : E → ℂ)) 2 (volume : Measure E)).toReal)
      atTop (𝓝 0) := by
  have hw_cont : Continuous w :=
    (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK0]; exact hlip a b).continuous
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M_op : ℝ := max (friedrichsKernelConst E * K) 1
  have hM_pos : 0 < M_op := by positivity
  obtain ⟨φ, hφ_dist⟩ := Metric.denseRange_iff.mp
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume)
      (p := 2) ENNReal.ofNat_ne_top) f (ε / (2 * M_op)) (div_pos hε (by positivity))
  have hφ_norm : ‖f - φ.toLp 2 volume‖ < ε / (2 * M_op) := by
    rwa [SchwartzMap.toLpCLM_apply, dist_eq_norm] at hφ_dist
  have ht_φ_real : Tendsto
      (fun n : ℕ ↦ (eLpNorm (friedrichsComm n w (φ : E → ℂ)) 2 volume).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_eLpNorm_friedrichsComm_schwartz hK0 hlip hdiv φ)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp ht_φ_real) (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [dist_zero_right, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  set δ : Lp ℂ 2 (volume : Measure E) := f - φ.toLp 2 volume
  have hlin_comm : friedrichsComm n w (f : E → ℂ) =
      fun x ↦ friedrichsComm n w (δ : E → ℂ) x + friedrichsComm n w (φ : E → ℂ) x := by
    ext x
    have hi_δ := integrable_fderiv_mollifyBump_smul_lp n x
      (g := fun y ↦ w y - w x) (hw_cont.sub continuous_const) δ
    have hφ_int : Integrable (fun y : E ↦
        fderiv ℝ ((mollifyBump one_pos n).normed volume) (x - y) (w y - w x) • (φ : E → ℂ) y)
        volume :=
      (integrable_fderiv_mollifyBump_smul_lp n x (g := fun y ↦ w y - w x)
        (hw_cont.sub continuous_const) (φ.toLp 2 volume)).congr <| by
        filter_upwards [φ.coeFn_toLp 2 volume] with y hy; rw [hy]
    rw [friedrichsComm, friedrichsComm, friedrichsComm, ← integral_add hi_δ hφ_int]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f (φ.toLp 2 volume), φ.coeFn_toLp 2 volume] with y hsub hy
    dsimp only [δ]
    rw [hsub, Pi.sub_apply, hy, ← smul_add, sub_add_cancel]
  have hm_δ := memLp_friedrichsComm_and_norm_le n hK0 hlip δ
  have hm_φ : MemLp (friedrichsComm n w (φ : E → ℂ)) 2 volume :=
    (memLp_friedrichsComm_and_norm_le n hK0 hlip (φ.toLp 2 volume)).1.ae_eq <|
      Eventually.of_forall fun x ↦ by
        rw [friedrichsComm, friedrichsComm]
        refine integral_congr_ae ?_
        filter_upwards [φ.coeFn_toLp 2 volume] with y hy; rw [hy]
  have heLp_tri : (eLpNorm (friedrichsComm n w (f : E → ℂ)) 2 volume).toReal ≤
      (eLpNorm (friedrichsComm n w (δ : E → ℂ)) 2 volume).toReal +
        (eLpNorm (friedrichsComm n w (φ : E → ℂ)) 2 volume).toReal := by
    have htri : eLpNorm (friedrichsComm n w (f : E → ℂ)) 2 volume ≤
        eLpNorm (friedrichsComm n w (δ : E → ℂ)) 2 volume +
          eLpNorm (friedrichsComm n w (φ : E → ℂ)) 2 volume := by
      rw [hlin_comm]
      exact eLpNorm_add_le (f := friedrichsComm n w (δ : E → ℂ))
        (g := friedrichsComm n w (φ : E → ℂ)) (p := 2) (μ := volume) one_le_two
    have hd_ne : eLpNorm (friedrichsComm n w (δ : E → ℂ)) 2 volume ≠ (⊤ : ℝ≥0∞) :=
      hm_δ.1.eLpNorm_lt_top.ne
    have hφ_ne : eLpNorm (friedrichsComm n w (φ : E → ℂ)) 2 volume ≠ (⊤ : ℝ≥0∞) :=
      hm_φ.eLpNorm_lt_top.ne
    rw [← ENNReal.toReal_add hd_ne hφ_ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hd_ne, hφ_ne⟩) htri
  have h1 : (eLpNorm (friedrichsComm n w (δ : E → ℂ)) 2 volume).toReal < ε / 2 := by
    calc (eLpNorm (friedrichsComm n w (δ : E → ℂ)) 2 volume).toReal
        ≤ friedrichsKernelConst E * K * ‖δ‖ := hm_δ.2
      _ ≤ M_op * ‖δ‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ < M_op * (ε / (2 * M_op)) := mul_lt_mul_of_pos_left hφ_norm hM_pos
      _ = ε / 2 := by field_simp [hM_pos.ne']
  have h2 : (eLpNorm (friedrichsComm n w (φ : E → ℂ)) 2 volume).toReal < ε / 2 := by
    have hd := hN₀ n hn
    rwa [dist_zero_right, Real.norm_of_nonneg ENNReal.toReal_nonneg] at hd
  linarith

private lemma integral_norm_mul_norm_le {u v : E → ℂ} (hu : MemLp u 2 (volume : Measure E))
    (hv : MemLp v 2 (volume : Measure E)) :
    (∫ x : E, ‖u x‖ * ‖v x‖) ≤ ‖hu.toLp u‖ * ‖hv.toLp v‖ := by
  set U : Lp ℂ 2 (volume : Measure E) := hu.toLp u
  set V : Lp ℂ 2 (volume : Measure E) := hv.toLp v
  have hUV : ((U • V : Lp ℂ 1 (volume : Measure E)) : E → ℂ) =ᵐ[volume] fun x ↦ u x * v x := by
    rw [Lp.smul_def (f := U) (g := V)]
    filter_upwards [MemLp.coeFn_toLp (E := ℂ) _, hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2 h3
    rw [h1]
    change (U : E → ℂ) x • (V : E → ℂ) x = u x * v x
    rw [smul_eq_mul, h2, h3]
  have hint : (∫ x : E, ‖u x‖ * ‖v x‖) =
      ∫ x : E, ‖((U • V : Lp ℂ 1 (volume : Measure E)) : E → ℂ) x‖ := by
    refine integral_congr_ae ?_
    filter_upwards [hUV] with x hx
    rw [hx, norm_mul]
  rw [hint, integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
    ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _), ← Lp.norm_def]
  exact Lp.norm_smul_le (r := 1) U V

/-- Cauchy–Schwarz bound on the cutoff inner-product pairing of
`mollifyFun (mollifyBump one_pos n) volume f` against
`-friedrichsComm n w f + mollifyFun (mollifyBump one_pos n) volume g`. -/
theorem norm_integral_cutoff_inner_comm_add_le (n : ℕ) (R : ℝ)
    {w : E → E} {K : ℝ} (hK0 : 0 ≤ K) (hlip : ∀ x y : E, ‖w x - w y‖ ≤ K * ‖x - y‖)
    (f g : Lp ℂ 2 (volume : Measure E)) :
    |∫ x : E, cutoffFun R x *
        ⟪mollifyFun (mollifyBump one_pos n) volume f x,
          -friedrichsComm n w (f : E → ℂ) x +
            mollifyFun (mollifyBump one_pos n) volume g x⟫_ℝ| ≤
      ‖mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume f‖ *
        ((eLpNorm (friedrichsComm n w (f : E → ℂ)) 2 volume).toReal + ‖g‖) := by
  have hm_f := memLp_mollifyFun (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume f
  have hm_g := memLp_mollifyFun (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume g
  have hm_R := (memLp_friedrichsComm_and_norm_le n hK0 hlip f).1
  have hrhs_mem : MemLp (fun x : E ↦
      -friedrichsComm n w (f : E → ℂ) x + mollifyFun (mollifyBump one_pos n) volume g x)
      2 volume := hm_R.neg.add hm_g
  have hf_eq : hm_f.toLp (mollifyFun (mollifyBump one_pos n) volume f) =
      mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume f :=
    Lp.ext (hm_f.coeFn_toLp.trans
      (mollifyLp_ae_eq_mollifyFun (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume f).symm)
  have hg_eq : hm_g.toLp (mollifyFun (mollifyBump one_pos n) volume g) =
      mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume g :=
    Lp.ext (hm_g.coeFn_toLp.trans
      (mollifyLp_ae_eq_mollifyFun (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume g).symm)
  have hR_norm : ‖hm_R.toLp (friedrichsComm n w (f : E → ℂ))‖ =
      (eLpNorm (friedrichsComm n w (f : E → ℂ)) 2 volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hm_R.coeFn_toLp]
  have hrhs_eq : hrhs_mem.toLp _ =
      -hm_R.toLp (friedrichsComm n w (f : E → ℂ)) +
        hm_g.toLp (mollifyFun (mollifyBump one_pos n) volume g) := by
    refine Lp.ext ?_
    filter_upwards [hrhs_mem.coeFn_toLp,
      Lp.coeFn_add (-hm_R.toLp (friedrichsComm n w (f : E → ℂ)))
        (hm_g.toLp (mollifyFun (mollifyBump one_pos n) volume g)),
      Lp.coeFn_neg (hm_R.toLp (friedrichsComm n w (f : E → ℂ))),
      hm_R.coeFn_toLp, hm_g.coeFn_toLp] with x hr hadd hneg hRx hgx
    rw [hr, hadd, Pi.add_apply, hneg, Pi.neg_apply, hRx, hgx]
  have hint_prod : Integrable
      (fun x : E ↦ ‖mollifyFun (mollifyBump one_pos n) volume f x‖ *
        ‖-friedrichsComm n w (f : E → ℂ) x +
          mollifyFun (mollifyBump one_pos n) volume g x‖) volume :=
    memLp_one_iff_integrable.mp (hm_f.norm.mul hrhs_mem.norm)
  calc |∫ x : E, cutoffFun R x *
          ⟪mollifyFun (mollifyBump one_pos n) volume f x,
            -friedrichsComm n w (f : E → ℂ) x +
              mollifyFun (mollifyBump one_pos n) volume g x⟫_ℝ|
      ≤ ∫ x : E, |cutoffFun R x *
          ⟪mollifyFun (mollifyBump one_pos n) volume f x,
            -friedrichsComm n w (f : E → ℂ) x +
              mollifyFun (mollifyBump one_pos n) volume g x⟫_ℝ| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x : E, ‖mollifyFun (mollifyBump one_pos n) volume f x‖ *
          ‖-friedrichsComm n w (f : E → ℂ) x +
            mollifyFun (mollifyBump one_pos n) volume g x‖ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hint_prod
          (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (cutoffFun_nonneg R x)]
        calc cutoffFun R x *
              |⟪mollifyFun (mollifyBump one_pos n) volume f x,
                -friedrichsComm n w (f : E → ℂ) x +
                  mollifyFun (mollifyBump one_pos n) volume g x⟫_ℝ|
            ≤ 1 * (‖mollifyFun (mollifyBump one_pos n) volume f x‖ *
                ‖-friedrichsComm n w (f : E → ℂ) x +
                  mollifyFun (mollifyBump one_pos n) volume g x‖) :=
              mul_le_mul (cutoffFun_le_one R x) (abs_real_inner_le_norm _ _) (abs_nonneg _)
                zero_le_one
          _ = ‖mollifyFun (mollifyBump one_pos n) volume f x‖ *
                ‖-friedrichsComm n w (f : E → ℂ) x +
                  mollifyFun (mollifyBump one_pos n) volume g x‖ := one_mul _
    _ ≤ ‖hm_f.toLp (mollifyFun (mollifyBump one_pos n) volume f)‖ * ‖hrhs_mem.toLp _‖ :=
        integral_norm_mul_norm_le hm_f hrhs_mem
    _ ≤ ‖mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume f‖ *
          ((eLpNorm (friedrichsComm n w (f : E → ℂ)) 2 volume).toReal + ‖g‖) := by
        rw [hf_eq, hrhs_eq]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖-hm_R.toLp (friedrichsComm n w (f : E → ℂ)) +
                hm_g.toLp (mollifyFun (mollifyBump one_pos n) volume g)‖
            ≤ ‖-hm_R.toLp (friedrichsComm n w (f : E → ℂ))‖ +
                ‖hm_g.toLp (mollifyFun (mollifyBump one_pos n) volume g)‖ :=
              norm_add_le _ _
          _ = (eLpNorm (friedrichsComm n w (f : E → ℂ)) 2 volume).toReal +
                ‖mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume g‖ := by
              rw [norm_neg, hR_norm, hg_eq]
          _ ≤ (eLpNorm (friedrichsComm n w (f : E → ℂ)) 2 volume).toReal + ‖g‖ :=
              add_le_add_right
                (norm_mollifyLp_le (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume g) _

/-- Fixed-time-slice spatial integrability and $L^1$ norm bound on the cutoff mollified energy
derivative integrand. -/
theorem integrable_and_integral_norm_cutoff_energy_le
    (n : ℕ) {R : ℝ} (hR : 0 < R) {w : E → E} {K : ℝ} (hK0 : 0 ≤ K)
    (hlip : ∀ x y : E, ‖w x - w y‖ ≤ K * ‖x - y‖)
    {C_u C_du U_max M_g : ℝ} (hCu_nn : 0 ≤ C_u)
    (hCu : ∀ (h : Lp ℂ 2 (volume : Measure E)) (x : E),
      ‖mollifyFun (mollifyBump one_pos n) volume h x‖ ≤ C_u * ‖h‖)
    (hCdu_nn : 0 ≤ C_du)
    (hCdu : ∀ (h : Lp ℂ 2 (volume : Measure E)) (x : E),
      ‖fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume h) x‖ ≤ C_du * ‖h‖)
    (hU_nn : 0 ≤ U_max) {f g : Lp ℂ 2 (volume : Measure E)}
    (hf_le : ‖f‖ ≤ U_max) (hg_le : ‖g‖ ≤ M_g) :
    let Φ_s : E → ℝ := fun x ↦ cutoffFun R x *
      (2 * ⟪mollifyFun (mollifyBump one_pos n) volume f x,
        -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume f) x (w x) -
          friedrichsComm n w (f : E → ℂ) x +
          mollifyFun (mollifyBump one_pos n) volume g x⟫_ℝ)
    Integrable Φ_s volume ∧
      (∫ x : E, ‖Φ_s x‖) ≤
        2 * C_u * U_max * volume.real (closedBall (0 : E) (2 * R)) *
          (C_du * U_max * (‖w 0‖ + K * (2 * R)) + C_u * M_g) +
        2 * (U_max * (friedrichsKernelConst E * K * U_max)) := by
  let Φ_s : E → ℝ := fun x ↦ cutoffFun R x *
    (2 * ⟪mollifyFun (mollifyBump one_pos n) volume f x,
      -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume f) x (w x) -
        friedrichsComm n w (f : E → ℂ) x +
        mollifyFun (mollifyBump one_pos n) volume g x⟫_ℝ)
  have hw_cont : Continuous w :=
    (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK0]; exact hlip x y).continuous
  have hΦs_cont : Continuous Φ_s :=
    (contDiff_cutoffFun R).continuous.mul <| continuous_const.mul <|
      (contDiff_mollifyFun (mollifyBump one_pos n) volume f).continuous.inner <|
        ((((((contDiff_mollifyFun (mollifyBump one_pos n) volume f).of_le
          (by simp)).continuous_fderiv one_ne_zero).clm_apply hw_cont).neg).sub
          (continuous_friedrichsComm n hK0 hlip f)).add
          (contDiff_mollifyFun (mollifyBump one_pos n) volume g).continuous
  refine ⟨hΦs_cont.integrable_of_hasCompactSupport
    (hasCompactSupport_cutoffFun hR.ne').mul_right, ?_⟩
  have hMg_nn : 0 ≤ M_g := (norm_nonneg g).trans hg_le
  set B_R : Set E := closedBall (0 : E) (2 * R)
  set K_s : ℝ := 2 * C_u * U_max * (C_du * U_max * (‖w 0‖ + K * (2 * R)) + C_u * M_g)
  have hKs_nn : 0 ≤ K_s := by positivity
  have hdom1 : Integrable (B_R.indicator fun _ : E ↦ K_s) volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hm_u := memLp_mollifyFun (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume f
  have hm_R := memLp_friedrichsComm_and_norm_le n hK0 hlip f
  have hdom2 : Integrable
      (fun x : E ↦
        2 * (‖mollifyFun (mollifyBump one_pos n) volume f x‖ *
          ‖friedrichsComm n w (f : E → ℂ) x‖)) volume :=
    (memLp_one_iff_integrable.mp (hm_u.norm.mul hm_R.1.norm)).const_mul 2
  have hpt_le : ∀ x : E, ‖Φ_s x‖ ≤ B_R.indicator (fun _ : E ↦ K_s) x +
      2 * (‖mollifyFun (mollifyBump one_pos n) volume f x‖ *
        ‖friedrichsComm n w (f : E → ℂ) x‖) := fun x ↦ by
    dsimp only [Φ_s]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoffFun_nonneg R x),
      abs_mul, abs_of_nonneg zero_le_two]
    by_cases hx_out : 2 * R < ‖x‖
    · rw [cutoffFun_eq_zero_of_norm_ge hR hx_out.le, zero_mul]
      exact add_nonneg (indicator_nonneg (fun _ _ ↦ hKs_nn) x) (by positivity)
    · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr (not_lt.mp hx_out))]
      have htri : ‖-fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume f) x (w x) -
            friedrichsComm n w (f : E → ℂ) x +
            mollifyFun (mollifyBump one_pos n) volume g x‖ ≤
          ‖fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume f) x (w x)‖ +
            ‖friedrichsComm n w (f : E → ℂ) x‖ +
            ‖mollifyFun (mollifyBump one_pos n) volume g x‖ := by
        have h1 := norm_add_le
          (-fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume f) x (w x) -
            friedrichsComm n w (f : E → ℂ) x)
          (mollifyFun (mollifyBump one_pos n) volume g x)
        have h2 := norm_sub_le (-fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume f) x (w x))
          (friedrichsComm n w (f : E → ℂ) x)
        rw [norm_neg] at h2; linarith
      have h1 : cutoffFun R x * (2 * |⟪mollifyFun (mollifyBump one_pos n) volume f x,
            -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume f) x (w x) -
              friedrichsComm n w (f : E → ℂ) x +
              mollifyFun (mollifyBump one_pos n) volume g x⟫_ℝ|) ≤
          2 * (‖mollifyFun (mollifyBump one_pos n) volume f x‖ *
            (‖fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume f) x (w x)‖ +
              ‖friedrichsComm n w (f : E → ℂ) x‖ +
              ‖mollifyFun (mollifyBump one_pos n) volume g x‖)) := by
        calc cutoffFun R x * _
            ≤ 1 * (2 * (‖mollifyFun (mollifyBump one_pos n) volume f x‖ *
                ‖-fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume f) x (w x) -
                  friedrichsComm n w (f : E → ℂ) x +
                  mollifyFun (mollifyBump one_pos n) volume g x‖)) :=
              mul_le_mul (cutoffFun_le_one R x)
                (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two)
                (by positivity) zero_le_one
          _ ≤ _ := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left htri (norm_nonneg _)) zero_le_two
      have hu_pt : ‖mollifyFun (mollifyBump one_pos n) volume f x‖ ≤ C_u * U_max :=
        (hCu f x).trans (mul_le_mul_of_nonneg_left hf_le hCu_nn)
      have hg_pt : ‖mollifyFun (mollifyBump one_pos n) volume g x‖ ≤ C_u * M_g :=
        (hCu g x).trans (mul_le_mul_of_nonneg_left hg_le hCu_nn)
      have hw_pt : ‖w x‖ ≤ ‖w 0‖ + K * (2 * R) := by
        calc ‖w x‖ ≤ ‖w 0‖ + ‖w x - w 0‖ := norm_le_insert' _ _
          _ ≤ ‖w 0‖ + K * ‖x - 0‖ := add_le_add_right (hlip x 0) _
          _ ≤ ‖w 0‖ + K * (2 * R) := by
              rw [sub_zero]
              exact add_le_add_right (mul_le_mul_of_nonneg_left (not_lt.mp hx_out) hK0) _
      have hdu_pt : ‖fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume f) x (w x)‖ ≤
          C_du * U_max * (‖w 0‖ + K * (2 * R)) := by
        calc ‖fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume f) x (w x)‖
            ≤ ‖fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume f) x‖ * ‖w x‖ := le_opNorm _ _
          _ ≤ (C_du * U_max) * (‖w 0‖ + K * (2 * R)) :=
              mul_le_mul ((hCdu f x).trans (mul_le_mul_of_nonneg_left hf_le hCdu_nn))
                hw_pt (norm_nonneg _) (by positivity)
          _ = C_du * U_max * (‖w 0‖ + K * (2 * R)) := by ring
      have hmul := mul_le_mul hu_pt (add_le_add hdu_pt hg_pt) (by positivity) (by positivity)
      dsimp only [K_s]; linarith
  have hint_cs : (∫ x : E,
      2 * (‖mollifyFun (mollifyBump one_pos n) volume f x‖ *
        ‖friedrichsComm n w (f : E → ℂ) x‖)) ≤
      2 * (U_max * (friedrichsKernelConst E * K * U_max)) := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((integral_norm_mul_norm_le hm_u hm_R.1).trans ?_) zero_le_two
    have hf_toLp : ‖hm_u.toLp (mollifyFun (mollifyBump one_pos n) volume f)‖ ≤ U_max := by
      have heq : hm_u.toLp (mollifyFun (mollifyBump one_pos n) volume f) =
          mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume f :=
        Lp.ext (hm_u.coeFn_toLp.trans
          (mollifyLp_ae_eq_mollifyFun (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume f).symm)
      rw [heq]
      exact (norm_mollifyLp_le (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume f).trans hf_le
    have hR_toLp : ‖hm_R.1.toLp (friedrichsComm n w (f : E → ℂ))‖ ≤
        friedrichsKernelConst E * K * U_max := by
      rw [Lp.norm_def, eLpNorm_congr_ae hm_R.1.coeFn_toLp]
      exact hm_R.2.trans
        (mul_le_mul_of_nonneg_left hf_le (mul_nonneg (friedrichsKernelConst_nonneg E) hK0))
    exact mul_le_mul hf_toLp hR_toLp (norm_nonneg _) hU_nn
  calc (∫ x : E, ‖Φ_s x‖)
      ≤ ∫ x : E, (B_R.indicator (fun _ : E ↦ K_s) x +
          2 * (‖mollifyFun (mollifyBump one_pos n) volume f x‖ *
            ‖friedrichsComm n w (f : E → ℂ) x‖)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hdom1.add hdom2) (Eventually.of_forall hpt_le)
    _ = (∫ x : E, B_R.indicator (fun _ : E ↦ K_s) x) +
          ∫ x : E, 2 * (‖mollifyFun (mollifyBump one_pos n) volume f x‖ *
            ‖friedrichsComm n w (f : E → ℂ) x‖) :=
        integral_add hdom1 hdom2
    _ ≤ 2 * C_u * U_max * volume.real B_R *
          (C_du * U_max * (‖w 0‖ + K * (2 * R)) + C_u * M_g) +
        2 * (U_max * (friedrichsKernelConst E * K * U_max)) := by
        have h1 : (∫ x : E, B_R.indicator (fun _ : E ↦ K_s) x) =
            2 * C_u * U_max * volume.real B_R *
              (C_du * U_max * (‖w 0‖ + K * (2 * R)) + C_u * M_g) := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
          dsimp only [K_s]; ring
        linarith

end FriedrichsCommutator

end TauCeti.PDE

end
