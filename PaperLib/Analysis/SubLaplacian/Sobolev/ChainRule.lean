/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SubLaplacian.Sobolev.Basic

import PaperLib.Analysis.SubLaplacian.Sobolev.Extend
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Chain Rule, Truncations, and Lattice Operations in $\mathring{S}_X^{1,p}(\Omega)$

This file develops the nonlinear composition and truncation toolkit on
`SubLaplacian.horizSobolev` and `SubLaplacian.horizSobolevZero` for finite
exponents $1 \le p < \infty$:

* $C^1$ regularity of $t \mapsto \lvert t\rvert^p$ ($1 < p$) and $\varphi^p$ for nonnegative
  $\varphi \in C_c^1(\Omega)$.
* Bounded-derivative $C^1$ composition `SubLaplacian.horizSobolevZero.compOfZero` and
  compact-cutoff chain rule `SubLaplacian.horizSobolevZero.compCutoff`.
* Positive and negative parts `SubLaplacian.horizSobolevZero.posPart` and
  `SubLaplacian.horizSobolevZero.negPart` with exact a.e. horizontal gradients
  $\mathbf{1}_{\{u > 0\}}\nabla_X u$ and $-\mathbf{1}_{\{u < 0\}}\nabla_X u$.

## Main declarations

* `SubLaplacian.contDiff_abs_rpow`,
  `SubLaplacian.contMDiff_abs_rpow`,
  `SubLaplacian.contMDiff_rpow_of_nonneg`.
* `SubLaplacian.horizSobolevZero.compOfZero`,
  `SubLaplacian.horizSobolevZero.compCutoff`.
* `SubLaplacian.horizSobolevZero.posPart`,
  `SubLaplacian.horizSobolevZero.negPart`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Manifold NNReal Topology

namespace SubLaplacian

/-! ### $C^1$ regularity of $\lvert t\rvert^p$ and $\varphi^p$ ($1 < p$) -/

section AbsRpow

/-- Pointwise derivative of $t \mapsto \lvert t\rvert^p$ for $1 < p$:
$\frac{d}{dt}\lvert t\rvert^p = p \lvert t\rvert^{p-2} t$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * |t| ^ (p - 2) * t) t := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hev : (fun s : ℝ ↦ |s| ^ p) =ᶠ[𝓝 t] fun s ↦ (-s) ^ p :=
      (gt_mem_nhds hneg).mono fun s hs ↦ by dsimp only; rw [abs_of_neg hs]
    have hpos' : 0 < -t := neg_pos.mpr hneg
    refine ((Real.hasDerivAt_rpow_const (Or.inl hpos'.ne')).comp t
      (hasDerivAt_neg t)).congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [abs_of_neg hneg]
    have hcomb : (-t) ^ (p - 2) * (-t) = (-t) ^ (p - 1) := by
      rw [← Real.rpow_add_one hpos'.ne' (p - 2)]
      congr 1
      ring
    calc p * (-t) ^ (p - 1) * -1
        = -(p * ((-t) ^ (p - 2) * (-t))) := by rw [hcomb]; ring
      _ = p * (-t) ^ (p - 2) * t := by ring
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun s : ℝ ↦ |s| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun s : ℝ ↦ |s| ^ (p - 1)) 0 :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le).continuousAt
      have h0 : |0| ^ (p - 1) = (0 : ℝ) := by rw [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne']
      simpa only [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    have hs_abs : 0 < |s| := abs_pos.mpr hs
    rw [zero_add, abs_zero, Real.zero_rpow hp_pos.ne', sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _), mul_comm,
      ← div_eq_mul_inv, ← Real.rpow_sub_one hs_abs.ne']
  · have hev : (fun s ↦ |s| ^ p) =ᶠ[𝓝 t] fun s ↦ s ^ p :=
      (lt_mem_nhds hpos).mono fun s hs ↦ by dsimp only; rw [abs_of_pos hs]
    refine ((Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).congr_of_eventuallyEq hev).congr_deriv
      ?_
    rw [abs_of_pos hpos, mul_assoc, ← Real.rpow_add_one hpos.ne' (p - 2),
      show p - 2 + 1 = p - 1 by ring]

theorem deriv_abs_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    deriv (fun s : ℝ ↦ |s| ^ p) t = p * |t| ^ (p - 2) * t :=
  (hasDerivAt_abs_rpow hp t).deriv

scoped[SubLaplacian] attribute [simp] deriv_abs_rpow

theorem continuous_abs_rpow_deriv {p : ℝ} (hp : 1 < p) :
    Continuous fun t : ℝ ↦ p * |t| ^ (p - 2) * t := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  rw [continuous_iff_continuousAt]
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · rw [ContinuousAt, abs_zero, mul_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun s : ℝ ↦ ‖p * |s| ^ (p - 2) * s‖) = fun s ↦ p * |s| ^ (p - 1) := by
      funext s
      rcases eq_or_ne s 0 with rfl | hs
      · simp [Real.zero_rpow (sub_pos.mpr hp).ne']
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp_pos,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _), mul_assoc,
          ← Real.rpow_add_one (abs_ne_zero.mpr hs) (p - 2)]
        congr 2
        ring
    rw [hnorm]
    have hlim : Tendsto (fun s : ℝ ↦ p * |s| ^ (p - 1)) (𝓝 0) (𝓝 (p * |0| ^ (p - 1))) :=
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦
        Or.inr (sub_pos.mpr hp).le)).tendsto 0
    simpa [Real.zero_rpow (sub_pos.mpr hp).ne'] using hlim
  · exact (continuousAt_const.mul ((continuousAt_id.abs).rpow_const
      (Or.inl (abs_ne_zero.mpr ht)))).mul continuousAt_id

/-- The map $t \mapsto \lvert t\rvert^p$ is $C^1(\mathbb{R})$ whenever $1 < p$. -/
theorem contDiff_abs_rpow {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun t : ℝ ↦ |t| ^ p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_abs_rpow hp t).differentiableAt, ?_⟩
  rw [show (deriv fun t : ℝ ↦ |t| ^ p) = fun t ↦ p * |t| ^ (p - 2) * t from
    funext (deriv_abs_rpow hp)]
  exact continuous_abs_rpow_deriv hp

section ManifoldRpow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiff_abs_rpow {p : ℝ} (hp : 1 < p) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) :
    ContMDiff I 𝓘(ℝ) 1 (fun x ↦ |φ x| ^ p) :=
  (contDiff_abs_rpow hp).contMDiff.comp hφ

theorem horizGradAt_abs_rpow {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x}
    {p : ℝ} (hp : 1 < p) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (x : M) :
    horizGradAt I X (fun y ↦ |φ y| ^ p) x =
      (p * |φ x| ^ (p - 2) * φ x) • horizGradAt I X φ x := by
  change horizGradAt I X ((fun t : ℝ ↦ |t| ^ p) ∘ φ) x = _
  rw [horizGradAt_comp (hasDerivAt_abs_rpow hp (φ x)).differentiableAt
    ((hφ x).mdifferentiableAt one_ne_zero), deriv_abs_rpow hp]

theorem hasCompactSupport_abs_rpow {p : ℝ} (hp : 0 < p) {φ : M → ℝ}
    (hφc : HasCompactSupport φ) :
    HasCompactSupport (fun x ↦ |φ x| ^ p) :=
  hφc.comp_left (g := fun t : ℝ ↦ |t| ^ p) (by rw [abs_zero, Real.zero_rpow hp.ne'])

theorem tsupport_abs_rpow_subset {p : ℝ} (hp : 0 < p) (φ : M → ℝ) :
    tsupport (fun x ↦ |φ x| ^ p) ⊆ tsupport φ :=
  tsupport_comp_subset (g := fun t : ℝ ↦ |t| ^ p) (by rw [abs_zero, Real.zero_rpow hp.ne']) φ

theorem contMDiff_rpow_of_nonneg {p : ℝ} (hp : 1 < p) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    ContMDiff I 𝓘(ℝ) 1 (fun x ↦ φ x ^ p) := by
  have heq : (fun x ↦ φ x ^ p) = fun x ↦ |φ x| ^ p :=
    funext fun x ↦ by rw [abs_of_nonneg (hφ0 x)]
  rw [heq]
  exact contMDiff_abs_rpow hp hφ

theorem horizGradAt_rpow_of_nonneg {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x}
    {p : ℝ} (hp : 1 < p) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (x : M) :
    horizGradAt I X (fun y ↦ φ y ^ p) x =
      (p * φ x ^ (p - 1)) • horizGradAt I X φ x := by
  have heq : (fun y ↦ φ y ^ p) = fun y ↦ |φ y| ^ p :=
    funext fun y ↦ by rw [abs_of_nonneg (hφ0 y)]
  rw [heq, horizGradAt_abs_rpow hp hφ x, abs_of_nonneg (hφ0 x)]
  rcases eq_or_lt_of_le (hφ0 x) with hx0 | hx_pos
  · simp [← hx0, Real.zero_rpow (sub_pos.mpr hp).ne']
  · congr 1
    rw [mul_assoc, ← Real.rpow_add_one hx_pos.ne' (p - 2)]
    congr 2
    ring

theorem hasCompactSupport_rpow_of_nonneg {p : ℝ} (hp : 0 < p) {φ : M → ℝ}
    (hφc : HasCompactSupport φ) :
    HasCompactSupport (fun x ↦ φ x ^ p) :=
  hφc.comp_left (g := fun t : ℝ ↦ t ^ p) (Real.zero_rpow hp.ne')

theorem tsupport_rpow_subset {p : ℝ} (hp : 0 < p) (φ : M → ℝ) :
    tsupport (fun x ↦ φ x ^ p) ⊆ tsupport φ :=
  tsupport_comp_subset (g := fun t : ℝ ↦ t ^ p) (Real.zero_rpow hp.ne') φ

end ManifoldRpow

end AbsRpow

/-! ### Bounded-derivative $C^1$ chain rules -/

section ChainRule

private lemma tendsto_Lp_of_ae_tendsto {α G : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup G] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {f : ℕ → Lp G p ν} {g : Lp G p ν} {bound : α → ℝ} (hb : MemLp bound p ν) (C : ℝ≥0)
    (hbound : ∀ k, ∀ᵐ x ∂ν, ‖f k x - g x‖ ≤ (C : ℝ) * bound x)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x))) :
    Tendsto f atTop (𝓝 g) := by
  have heLp : Tendsto (fun k ↦ eLpNorm (⇑(f k) - ⇑g) p ν) atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hp_top
      (Eventually.of_forall fun k ↦ Lp.aestronglyMeasurable _) hb (C := C)
      (Eventually.of_forall fun k ↦ ?_) hlim
    filter_upwards [hbound k] with x hx
    have hx' : ‖f k x - g x‖ ≤ (C : ℝ) * ‖bound x‖ :=
      hx.trans (mul_le_mul_of_nonneg_left (le_abs_self (bound x)) C.coe_nonneg)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hx'
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' f g).mpr heLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace M] [OpensMeasurableSpace M]
  {μ : Measure M} {Ω : Opens M} {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma lipschitzWith_of_abs_deriv_le {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {B : ℝ} (hB : ∀ t, |deriv F t| ≤ B) :
    0 ≤ B ∧ ∀ s t, |F s - F t| ≤ B * |s - t| := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h_nn : ∀ t, ‖deriv F t‖₊ ≤ Real.toNNReal B := fun t ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal B hB0]
    exact hB t
  have hlip := lipschitzWith_of_nnNorm_deriv_le (hF.differentiable one_ne_zero) h_nn
  refine ⟨hB0, fun s t ↦ ?_⟩
  simpa only [Real.dist_eq, Real.coe_toNNReal B hB0] using hlip.dist_le_mul s t

omit [OpensMeasurableSpace M] [Fact (1 ≤ p)] in
private lemma memLp_comp_of_lipschitz_zero {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hF0 : F 0 = 0) {B : ℝ} (hB : ∀ t, |deriv F t| ≤ B)
    (u : Lp ℝ p (μ.restrict (Ω : Set M))) :
    MemLp (fun x ↦ F (u x)) p (μ.restrict (Ω : Set M)) := by
  obtain ⟨hB0, hlip⟩ := lipschitzWith_of_abs_deriv_le hF hB
  refine ((Lp.memLp u).const_mul B).mono
    ((hF.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))) ?_
  filter_upwards with x
  simpa only [sub_zero, Real.norm_eq_abs, hF0, abs_mul, abs_of_nonneg hB0] using hlip (u x) 0

omit [OpensMeasurableSpace M] [Fact (1 ≤ p)] in
private lemma memLp_deriv_smul_grad {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {B : ℝ} (hB : ∀ t, |deriv F t| ≤ B)
    (u : Lp ℝ p (μ.restrict (Ω : Set M)))
    (g : Lp (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M))) :
    MemLp (fun x ↦ deriv F (u x) • g x) p (μ.restrict (Ω : Set M)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hd_cont : Continuous (deriv F) := (contDiff_one_iff_deriv.mp hF).2
  have hmeas : AEStronglyMeasurable (fun x ↦ deriv F (u x) • g x) (μ.restrict (Ω : Set M)) :=
    (hd_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).smul
      (Lp.aestronglyMeasurable g)
  refine ((Lp.memLp g).const_smul B).mono hmeas ?_
  filter_upwards with x
  rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hB0]
  exact mul_le_mul_of_nonneg_right (hB (u x)) (norm_nonneg _)

omit [OpensMeasurableSpace M] [Fact (1 ≤ p)] in
private lemma norm_smul_le_of_abs_deriv_le {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {B : ℝ} (hB : ∀ t, |deriv F t| ≤ B) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (t : ℝ) {v : G} {C : ℝ} (hC : ‖v‖ ≤ C) :
    ‖F t • v‖ ≤ B * C * |t| + |F 0| * ‖v‖ := by
  obtain ⟨hB0, hlip⟩ := lipschitzWith_of_abs_deriv_le hF hB
  have hF_bd : |F t| ≤ B * |t| + |F 0| := by
    have hlt : |F t - F 0| ≤ B * |t| := by simpa only [sub_zero] using hlip t 0
    calc |F t| = |(F t - F 0) + F 0| := by ring_nf
      _ ≤ |F t - F 0| + |F 0| := abs_add_le _ _
      _ ≤ B * |t| + |F 0| := by linarith
  rw [norm_smul, Real.norm_eq_abs]
  calc |F t| * ‖v‖ ≤ (B * |t| + |F 0|) * ‖v‖ := mul_le_mul_of_nonneg_right hF_bd (norm_nonneg _)
    _ = B * |t| * ‖v‖ + |F 0| * ‖v‖ := by ring
    _ ≤ B * |t| * C + |F 0| * ‖v‖ := by gcongr
    _ = B * C * |t| + |F 0| * ‖v‖ := by ring

omit [OpensMeasurableSpace M] in
private lemma exists_seq_approx_horizSobolevZero (hp_top : p ≠ ∞)
    (u : horizSobolevZero I μ Ω X p) :
    ∃ (φ : ℕ → M → ℝ) (Hv Hg : M → ℝ),
      (∀ k, ContMDiff I 𝓘(ℝ) 1 (φ k) ∧ HasCompactSupport (φ k) ∧
        tsupport (φ k) ⊆ (Ω : Set M)) ∧
      MemLp Hv p (μ.restrict (Ω : Set M)) ∧ MemLp Hg p (μ.restrict (Ω : Set M)) ∧
      (∀ᵐ x ∂μ.restrict (Ω : Set M),
        Tendsto (fun k ↦ φ k x) atTop (𝓝 (horizSobolevZero.value u x))) ∧
      (∀ᵐ x ∂μ.restrict (Ω : Set M),
        Tendsto (fun k ↦ horizGradAt I X (φ k) x) atTop (𝓝 (horizSobolevZero.grad u x))) ∧
      (∀ k, ∀ᵐ x ∂μ.restrict (Ω : Set M), ‖φ k x‖ ≤ Hv x) ∧
      (∀ k, ∀ᵐ x ∂μ.restrict (Ω : Set M), ‖horizGradAt I X (φ k) x‖ ≤ Hg x) := by
  let ν := μ.restrict (Ω : Set M)
  have hmem_cl : (u : HorizJetLp μ Ω N p) ∈
      closure (horizSobolevZeroPreSubmodule I μ Ω X p : Set (HorizJetLp μ Ω N p)) := by
    rw [← Submodule.topologicalClosure_coe, ← horizSobolevZero_eq_topologicalClosure]
    exact u.2
  obtain ⟨a, ha_mem, ha_lim⟩ := mem_closure_iff_seq_limit.mp hmem_cl
  have ha_val : Tendsto (fun m ↦ HorizJetLp.value (a m)) atTop (𝓝 (horizSobolevZero.value u)) := by
    simpa only [Function.comp_def, horizSobolevZero.value_coe, HorizJetLp.valueL_apply] using
      (HorizJetLp.valueL.continuous.tendsto (u : HorizJetLp μ Ω N p)).comp ha_lim
  have ha_grad : Tendsto (fun m ↦ HorizJetLp.grad (a m)) atTop (𝓝 (horizSobolevZero.grad u)) := by
    simpa only [Function.comp_def, horizSobolevZero.grad_coe, HorizJetLp.gradL_apply] using
      (HorizJetLp.gradL.continuous.tendsto (u : HorizJetLp μ Ω N p)).comp ha_lim
  obtain ⟨ns₁, Hv, hns₁, hHv_mem, _, hv_ae, hv_dom⟩ :=
    exists_subseq_ae_tendsto_dom_of_tendsto_Lp hp_top ha_val
  obtain ⟨ns₂, Hg, hns₂, hHg_mem, _, hg_ae, hg_dom⟩ :=
    exists_subseq_ae_tendsto_dom_of_tendsto_Lp hp_top (ha_grad.comp hns₁.tendsto_atTop)
  let ms : ℕ → ℕ := fun k ↦ ns₁ (ns₂ k)
  have hmem_ex : ∀ k, ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ (Ω : Set M) ∧ (a (ms k) : M → HorizJet N) =ᵐ[ν]
        fun x ↦ WithLp.toLp 2 (φ x, horizGradAt I X φ x) :=
    fun k ↦ (mem_horizSobolevZeroPreSubmodule_iff (I := I)).mp (ha_mem (ms k))
  choose φ hφ_cd hφ_c hφ_s hφ_J using hmem_ex
  have hφ_val : ∀ k, (HorizJetLp.value (a (ms k)) : M → ℝ) =ᵐ[ν] φ k := fun k ↦ by
    filter_upwards [HorizJetLp.value_apply_ae (a (ms k)), hφ_J k] with x h1 h2
    rw [h1, h2, WithLp.toLp_fst]
  have hφ_grad : ∀ k, (HorizJetLp.grad (a (ms k)) : M → EuclideanSpace ℝ (Fin N)) =ᵐ[ν]
      horizGradAt I X (φ k) := fun k ↦ by
    filter_upwards [HorizJetLp.grad_apply_ae (a (ms k)), hφ_J k] with x h1 h2
    rw [h1, h2, WithLp.toLp_snd]
  refine ⟨φ, Hv, Hg, fun k ↦ ⟨hφ_cd k, hφ_c k, hφ_s k⟩, hHv_mem, hHg_mem, ?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hφ_val, hv_ae] with x hxf hlim
    exact (hlim.comp hns₂.tendsto_atTop).congr fun k ↦ hxf k
  · filter_upwards [ae_all_iff.mpr hφ_grad, hg_ae] with x hxg hlim
    exact hlim.congr fun k ↦ hxg k
  · intro k
    filter_upwards [hφ_val k, hv_dom (ns₂ k)] with x hxf hle
    rwa [← hxf]
  · intro k
    filter_upwards [hφ_grad k, hg_dom k] with x hxg hle
    rwa [← hxg]

private lemma tendsto_value_compOfZero [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp_top : p ≠ ∞)
    (u : horizSobolevZero I μ Ω X p) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
    {B : ℝ} (hB : ∀ t, |deriv F t| ≤ B)
    (hval_mem : MemLp (fun x ↦ F (horizSobolevZero.value u x)) p (μ.restrict (Ω : Set M)))
    {φ : ℕ → M → ℝ} {Hv : M → ℝ}
    (hφ : ∀ k, ContMDiff I 𝓘(ℝ) 1 (φ k) ∧ HasCompactSupport (φ k) ∧
      tsupport (φ k) ⊆ (Ω : Set M))
    (hHv_mem : MemLp Hv p (μ.restrict (Ω : Set M)))
    (hφ_ae : ∀ᵐ x ∂μ.restrict (Ω : Set M),
      Tendsto (fun k ↦ φ k x) atTop (𝓝 (horizSobolevZero.value u x)))
    (hφ_dom : ∀ k, ∀ᵐ x ∂μ.restrict (Ω : Set M), ‖φ k x‖ ≤ Hv x) :
    Tendsto (fun k ↦ horizSobolevZero.value (horizSobolevZero.ofCompactContMDiff
        (I := I) (μ := μ) (Ω := Ω) (X := X) (p := p) hX
        (hF.contMDiff.comp (hφ k).1) ((hφ k).2.1.comp_left (g := F) hF0)
        ((tsupport_comp_subset hF0 (φ k)).trans (hφ k).2.2)))
      atTop (𝓝 (hval_mem.toLp _)) := by
  let ν := μ.restrict (Ω : Set M)
  obtain ⟨hB0, hlip⟩ := lipschitzWith_of_abs_deriv_le hF hB
  have hw_ae : ∀ k, (horizSobolevZero.value (horizSobolevZero.ofCompactContMDiff
      (I := I) (μ := μ) (Ω := Ω) (X := X) (p := p) hX
      (hF.contMDiff.comp (hφ k).1) ((hφ k).2.1.comp_left (g := F) hF0)
      ((tsupport_comp_subset hF0 (φ k)).trans (hφ k).2.2)) : M → ℝ) =ᵐ[ν]
      fun x ↦ F (φ k x) := fun k ↦
    horizSobolevZero.value_ofCompactContMDiff_ae hX (hF.contMDiff.comp (hφ k).1)
      ((hφ k).2.1.comp_left (g := F) hF0) ((tsupport_comp_subset hF0 (φ k)).trans (hφ k).2.2)
  refine tendsto_Lp_of_ae_tendsto hp_top
    ((hHv_mem.const_mul B).add ((horizSobolevZero.memLp_value u).norm.const_mul B)) 1 ?_ ?_
  · intro k
    filter_upwards [hw_ae k, hval_mem.coeFn_toLp, hφ_dom k] with x hxw htv hle
    rw [NNReal.coe_one, one_mul, hxw, htv]
    have h1 : |F (φ k x)| ≤ B * Hv x := by
      calc |F (φ k x)| = |F (φ k x) - F 0| := by simp [hF0]
        _ ≤ B * ‖φ k x‖ := by simpa only [sub_zero, Real.norm_eq_abs] using hlip (φ k x) 0
        _ ≤ B * Hv x := mul_le_mul_of_nonneg_left hle hB0
    have h2 : |F (horizSobolevZero.value u x)| ≤ B * ‖horizSobolevZero.value u x‖ := by
      simpa [hF0, Real.norm_eq_abs] using hlip (horizSobolevZero.value u x) 0
    calc ‖F (φ k x) - F (horizSobolevZero.value u x)‖
        ≤ |F (φ k x)| + |F (horizSobolevZero.value u x)| := by
          rw [Real.norm_eq_abs]; exact abs_sub _ _
      _ ≤ B * Hv x + B * ‖horizSobolevZero.value u x‖ := add_le_add h1 h2
  · filter_upwards [ae_all_iff.mpr hw_ae, hval_mem.coeFn_toLp, hφ_ae] with x hxw htv hlim
    rw [htv]
    exact ((hF.continuous.tendsto _).comp hlim).congr fun k ↦ (hxw k).symm

private lemma tendsto_grad_compOfZero [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp_top : p ≠ ∞)
    (u : horizSobolevZero I μ Ω X p) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
    {B : ℝ} (hB : ∀ t, |deriv F t| ≤ B)
    (hgrad_mem : MemLp (fun x ↦ deriv F (horizSobolevZero.value u x) • horizSobolevZero.grad u x)
      p (μ.restrict (Ω : Set M)))
    {φ : ℕ → M → ℝ} {Hg : M → ℝ}
    (hφ : ∀ k, ContMDiff I 𝓘(ℝ) 1 (φ k) ∧ HasCompactSupport (φ k) ∧
      tsupport (φ k) ⊆ (Ω : Set M))
    (hHg_mem : MemLp Hg p (μ.restrict (Ω : Set M)))
    (hφ_ae : ∀ᵐ x ∂μ.restrict (Ω : Set M),
      Tendsto (fun k ↦ φ k x) atTop (𝓝 (horizSobolevZero.value u x)))
    (hg_ae : ∀ᵐ x ∂μ.restrict (Ω : Set M),
      Tendsto (fun k ↦ horizGradAt I X (φ k) x) atTop (𝓝 (horizSobolevZero.grad u x)))
    (hg_dom : ∀ k, ∀ᵐ x ∂μ.restrict (Ω : Set M), ‖horizGradAt I X (φ k) x‖ ≤ Hg x) :
    Tendsto (fun k ↦ horizSobolevZero.grad (horizSobolevZero.ofCompactContMDiff
        (I := I) (μ := μ) (Ω := Ω) (X := X) (p := p) hX
        (hF.contMDiff.comp (hφ k).1) ((hφ k).2.1.comp_left (g := F) hF0)
        ((tsupport_comp_subset hF0 (φ k)).trans (hφ k).2.2)))
      atTop (𝓝 (hgrad_mem.toLp _)) := by
  let ν := μ.restrict (Ω : Set M)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hd_cont : Continuous (deriv F) := (contDiff_one_iff_deriv.mp hF).2
  have hw_ae : ∀ k, (horizSobolevZero.grad (horizSobolevZero.ofCompactContMDiff
      (I := I) (μ := μ) (Ω := Ω) (X := X) (p := p) hX
      (hF.contMDiff.comp (hφ k).1) ((hφ k).2.1.comp_left (g := F) hF0)
      ((tsupport_comp_subset hF0 (φ k)).trans (hφ k).2.2)) :
      M → EuclideanSpace ℝ (Fin N)) =ᵐ[ν]
      fun x ↦ deriv F (φ k x) • horizGradAt I X (φ k) x := fun k ↦ by
    filter_upwards [horizSobolevZero.grad_ofCompactContMDiff_ae (p := p) hX
      (hF.contMDiff.comp (hφ k).1) ((hφ k).2.1.comp_left (g := F) hF0)
      ((tsupport_comp_subset hF0 (φ k)).trans (hφ k).2.2)] with x hx
    rw [hx]
    exact horizGradAt_comp (hF.differentiable one_ne_zero _)
      (((hφ k).1 x).mdifferentiableAt one_ne_zero)
  refine tendsto_Lp_of_ae_tendsto hp_top
    ((hHg_mem.const_mul B).add ((horizSobolevZero.memLp_grad u).norm.const_mul B)) 1 ?_ ?_
  · intro k
    filter_upwards [hw_ae k, hgrad_mem.coeFn_toLp, hg_dom k] with x hxw htg hle
    rw [NNReal.coe_one, one_mul, hxw, htg]
    have h1 : ‖deriv F (φ k x) • horizGradAt I X (φ k) x‖ ≤ B * Hg x := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hB _) hle (norm_nonneg _) hB0
    have h2 : ‖deriv F (horizSobolevZero.value u x) • horizSobolevZero.grad u x‖ ≤
        B * ‖horizSobolevZero.grad u x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  · filter_upwards [ae_all_iff.mpr hw_ae, hgrad_mem.coeFn_toLp, hφ_ae, hg_ae] with
        x hxw htg hlim_v hlim_g
    rw [htg]
    exact (((hd_cont.tendsto _).comp hlim_v).smul hlim_g).congr fun k ↦ (hxw k).symm

/-- **Zero-preserving $C^1$ composition in $\mathring{S}_X^{1,p}(\Omega)$**: if $1 \le p < \infty$,
$u \in \mathring{S}_X^{1,p}(\Omega)$, and $F \in C^1(\mathbb{R})$ satisfies $F(0) = 0$ and
$\lvert F'(t)\rvert \le B$, then $F \circ u \in \mathring{S}_X^{1,p}(\Omega)$ with weak
horizontal gradient $F'(u)\nabla_X u$. -/
def horizSobolevZero.compOfZero [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp_top : p ≠ ∞)
    (u : horizSobolevZero I μ Ω X p) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
    {B : ℝ} (hB : ∀ t, |deriv F t| ≤ B) :
    horizSobolevZero I μ Ω X p :=
  let ν := μ.restrict (Ω : Set M)
  let hval_mem : MemLp (fun x ↦ F (horizSobolevZero.value u x)) p ν :=
    memLp_comp_of_lipschitz_zero hF hF0 hB (horizSobolevZero.value u)
  let hgrad_mem : MemLp (fun x ↦ deriv F (horizSobolevZero.value u x) • horizSobolevZero.grad u x)
      p ν :=
    memLp_deriv_smul_grad hF hB (horizSobolevZero.value u) (horizSobolevZero.grad u)
  ⟨HorizJetLp.ofPair (Ω := Ω) (hval_mem.toLp _) (hgrad_mem.toLp _), by
    obtain ⟨φ, Hv, Hg, hφ, hHv_mem, hHg_mem, hφ_ae, hg_ae, hφ_dom, hg_dom⟩ :=
      exists_seq_approx_horizSobolevZero hp_top u
    have hw_val := tendsto_value_compOfZero hX hp_top u hF hF0 hB hval_mem hφ hHv_mem
      hφ_ae hφ_dom
    have hw_grad := tendsto_grad_compOfZero hX hp_top u hF hF0 hB hgrad_mem hφ hHg_mem
      hφ_ae hg_ae hg_dom
    exact mem_horizSobolevZero_ofPair_of_tendsto hval_mem hgrad_mem hw_val hw_grad⟩

theorem horizSobolevZero.value_compOfZero_ae [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp_top : p ≠ ∞)
    (u : horizSobolevZero I μ Ω X p) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
    {B : ℝ} (hB : ∀ t, |deriv F t| ≤ B) :
    (horizSobolevZero.value (horizSobolevZero.compOfZero hX hp_top u hF hF0 hB) : M → ℝ)
      =ᵐ[μ.restrict (Ω : Set M)] fun x ↦ F (horizSobolevZero.value u x) := by
  rw [horizSobolevZero.value_coe, horizSobolevZero.compOfZero, HorizJetLp.value_ofPair]
  exact MemLp.coeFn_toLp _

theorem horizSobolevZero.grad_compOfZero_ae [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp_top : p ≠ ∞)
    (u : horizSobolevZero I μ Ω X p) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
    {B : ℝ} (hB : ∀ t, |deriv F t| ≤ B) :
    (horizSobolevZero.grad (horizSobolevZero.compOfZero hX hp_top u hF hF0 hB) :
        M → EuclideanSpace ℝ (Fin N))
      =ᵐ[μ.restrict (Ω : Set M)]
      fun x ↦ deriv F (horizSobolevZero.value u x) • horizSobolevZero.grad u x := by
  rw [horizSobolevZero.grad_coe, horizSobolevZero.compOfZero, HorizJetLp.grad_ofPair]
  exact MemLp.coeFn_toLp _

omit [MeasurableSpace M] [OpensMeasurableSpace M] in
private lemma exists_abs_bound_of_hasCompactSupport {F : Type*} [NormedAddCommGroup F]
    {g : M → F} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖g x‖ ≤ C := by
  rcases eq_empty_or_nonempty (tsupport g) with h_emp | h_ne
  · refine ⟨0, le_rfl, fun x ↦ ?_⟩
    have hx : x ∉ tsupport g := by rw [h_emp]; simp
    simp [image_eq_zero_of_notMem_tsupport hx]
  · obtain ⟨x₀, _, hx₀⟩ := hgc.isCompact.exists_isMaxOn h_ne hg.norm.continuousOn
    refine ⟨‖g x₀‖, norm_nonneg _, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport g
    · exact hx₀ hx
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact norm_nonneg _

private lemma memLp_compCutoff_val [IsFiniteMeasureOnCompacts μ]
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {B : ℝ} (hB : ∀ t, |deriv F t| ≤ B)
    (v : horizSobolev I μ Ω X p) {ψ : M → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) :
    MemLp (fun x ↦ F (horizSobolev.value v x) * ψ x) p (μ.restrict (Ω : Set M)) := by
  obtain ⟨hB0, hlip⟩ := lipschitzWith_of_abs_deriv_le hF hB
  obtain ⟨Cψ, hCψ0, hCψ⟩ := exists_abs_bound_of_hasCompactSupport hψ hψc
  have hdiff : MemLp (fun x ↦ (F (horizSobolev.value v x) - F 0) * ψ x) p
      (μ.restrict (Ω : Set M)) := by
    have hmeas : AEStronglyMeasurable (fun x ↦ (F (horizSobolev.value v x) - F 0) * ψ x)
        (μ.restrict (Ω : Set M)) :=
      ((hF.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (horizSobolev.value v))).sub
          aestronglyMeasurable_const).mul hψ.aestronglyMeasurable
    refine ((horizSobolev.memLp_value v).const_mul (B * Cψ)).mono hmeas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hB0 hCψ0)]
    calc |F (horizSobolev.value v x) - F 0| * |ψ x|
        ≤ (B * |horizSobolev.value v x - 0|) * Cψ :=
          mul_le_mul (hlip _ 0) (by simpa only [Real.norm_eq_abs] using hCψ x)
            (abs_nonneg _) (mul_nonneg hB0 (abs_nonneg _))
      _ = B * Cψ * |horizSobolev.value v x| := by rw [sub_zero]; ring
  have hconst : MemLp (fun x ↦ F 0 * ψ x) p (μ.restrict (Ω : Set M)) :=
    (continuous_const.mul hψ).memLp_of_hasCompactSupport hψc.mul_left
  have hsum : (fun x ↦ F (horizSobolev.value v x) * ψ x) =
      fun x ↦ (F (horizSobolev.value v x) - F 0) * ψ x + F 0 * ψ x := by
    funext x; ring
  rw [hsum]
  exact hdiff.add hconst

private lemma memLp_compCutoff_grad [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {B : ℝ} (hB : ∀ t, |deriv F t| ≤ B) (v : horizSobolev I μ Ω X p)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) (hψc : HasCompactSupport ψ) :
    MemLp (fun x ↦ (deriv F (horizSobolev.value v x) * ψ x) • horizSobolev.grad v x +
        F (horizSobolev.value v x) • horizGradAt I X ψ x)
      p (μ.restrict (Ω : Set M)) := by
  obtain ⟨hB0, hlip⟩ := lipschitzWith_of_abs_deriv_le hF hB
  obtain ⟨Cψ, hCψ0, hCψ⟩ := exists_abs_bound_of_hasCompactSupport hψ.continuous hψc
  obtain ⟨Cg, hCg0, hCg⟩ :=
    exists_abs_bound_of_hasCompactSupport (continuous_horizGradAt hX hψ) (hψc.horizGradAt I)
  have hd_cont : Continuous (deriv F) := (contDiff_one_iff_deriv.mp hF).2
  have ht1 : MemLp (fun x ↦ (deriv F (horizSobolev.value v x) * ψ x) • horizSobolev.grad v x) p
      (μ.restrict (Ω : Set M)) := by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ (deriv F (horizSobolev.value v x) * ψ x) • horizSobolev.grad v x)
        (μ.restrict (Ω : Set M)) :=
      ((hd_cont.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (horizSobolev.value v))).mul
          hψ.continuous.aestronglyMeasurable).smul
        (Lp.aestronglyMeasurable (horizSobolev.grad v))
    refine ((horizSobolev.memLp_grad v).const_smul (B * Cψ)).mono hmeas ?_
    filter_upwards with x
    rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, abs_mul,
      Real.norm_of_nonneg (mul_nonneg hB0 hCψ0)]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul (hB _) (by simpa only [Real.norm_eq_abs] using hCψ x) (abs_nonneg _) hB0)
      (norm_nonneg _)
  have ht2_diff : MemLp (fun x ↦ (F (horizSobolev.value v x) - F 0) • horizGradAt I X ψ x) p
      (μ.restrict (Ω : Set M)) := by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ (F (horizSobolev.value v x) - F 0) • horizGradAt I X ψ x)
        (μ.restrict (Ω : Set M)) :=
      ((hF.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (horizSobolev.value v))).sub
          aestronglyMeasurable_const).smul
        (continuous_horizGradAt hX hψ).aestronglyMeasurable
    refine ((horizSobolev.memLp_value v).const_mul (B * Cg)).mono hmeas ?_
    filter_upwards with x
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg hB0 hCg0)]
    calc |F (horizSobolev.value v x) - F 0| * ‖horizGradAt I X ψ x‖
        ≤ (B * |horizSobolev.value v x - 0|) * Cg :=
          mul_le_mul (hlip _ 0) (hCg x) (norm_nonneg _) (mul_nonneg hB0 (abs_nonneg _))
      _ = B * Cg * |horizSobolev.value v x| := by rw [sub_zero]; ring
  have ht2_const : MemLp (fun x ↦ F 0 • horizGradAt I X ψ x) p (μ.restrict (Ω : Set M)) :=
    ((continuous_const (y := F 0)).smul
      (continuous_horizGradAt hX hψ)).memLp_of_hasCompactSupport
      (hψc.horizGradAt I).smul_left
  have hfun : (fun x ↦ (deriv F (horizSobolev.value v x) * ψ x) • horizSobolev.grad v x +
      F (horizSobolev.value v x) • horizGradAt I X ψ x) =
      fun x ↦ (deriv F (horizSobolev.value v x) * ψ x) • horizSobolev.grad v x +
        ((F (horizSobolev.value v x) - F 0) • horizGradAt I X ψ x +
          F 0 • horizGradAt I X ψ x) := by
    funext x; rw [← add_smul, sub_add_cancel]
  rw [hfun]
  exact ht1.add (ht2_diff.add ht2_const)

private lemma exists_seq_approx_horizSobolev (hp_top : p ≠ ∞)
    (v : horizSobolev I μ Ω X p) :
    ∃ (u : ℕ → M → ℝ) (Hv Hg : M → ℝ),
      (∀ k, ContMDiffOn I 𝓘(ℝ) 1 (u k) (Ω : Set M)) ∧
      MemLp Hv p (μ.restrict (Ω : Set M)) ∧ MemLp Hg p (μ.restrict (Ω : Set M)) ∧
      (∀ᵐ x ∂μ.restrict (Ω : Set M),
        Tendsto (fun k ↦ u k x) atTop (𝓝 (horizSobolev.value v x))) ∧
      (∀ᵐ x ∂μ.restrict (Ω : Set M),
        Tendsto (fun k ↦ horizGradAt I X (u k) x) atTop (𝓝 (horizSobolev.grad v x))) ∧
      (∀ k, ∀ᵐ x ∂μ.restrict (Ω : Set M), ‖u k x‖ ≤ Hv x) ∧
      (∀ k, ∀ᵐ x ∂μ.restrict (Ω : Set M), ‖horizGradAt I X (u k) x‖ ≤ Hg x) := by
  let ν := μ.restrict (Ω : Set M)
  have hmem_cl : (v : HorizJetLp μ Ω N p) ∈
      closure (horizSobolevPreSubmodule I μ Ω X p : Set (HorizJetLp μ Ω N p)) := by
    rw [← Submodule.topologicalClosure_coe, ← horizSobolev_eq_topologicalClosure]
    exact v.2
  obtain ⟨a, ha_mem, ha_lim⟩ := mem_closure_iff_seq_limit.mp hmem_cl
  have ha_val : Tendsto (fun m ↦ HorizJetLp.value (a m)) atTop (𝓝 (horizSobolev.value v)) := by
    simpa only [Function.comp_def, horizSobolev.value_coe, HorizJetLp.valueL_apply] using
      (HorizJetLp.valueL.continuous.tendsto (v : HorizJetLp μ Ω N p)).comp ha_lim
  have ha_grad : Tendsto (fun m ↦ HorizJetLp.grad (a m)) atTop (𝓝 (horizSobolev.grad v)) := by
    simpa only [Function.comp_def, horizSobolev.grad_coe, HorizJetLp.gradL_apply] using
      (HorizJetLp.gradL.continuous.tendsto (v : HorizJetLp μ Ω N p)).comp ha_lim
  obtain ⟨ns₁, Hv, hns₁, hHv_mem, _, hv_ae, hv_dom⟩ :=
    exists_subseq_ae_tendsto_dom_of_tendsto_Lp hp_top ha_val
  obtain ⟨ns₂, Hg, hns₂, hHg_mem, _, hg_ae, hg_dom⟩ :=
    exists_subseq_ae_tendsto_dom_of_tendsto_Lp hp_top (ha_grad.comp hns₁.tendsto_atTop)
  let ms : ℕ → ℕ := fun k ↦ ns₁ (ns₂ k)
  have hmem_ex : ∀ k, ∃ u : M → ℝ, ContMDiffOn I 𝓘(ℝ) 1 u (Ω : Set M) ∧
      (a (ms k) : M → HorizJet N) =ᵐ[ν] fun x ↦ WithLp.toLp 2 (u x, horizGradAt I X u x) :=
    fun k ↦ (mem_horizSobolevPreSubmodule_iff (I := I)).mp (ha_mem (ms k))
  choose u hu_cd hu_J using hmem_ex
  have hu_val : ∀ k, (HorizJetLp.value (a (ms k)) : M → ℝ) =ᵐ[ν] u k := fun k ↦ by
    filter_upwards [HorizJetLp.value_apply_ae (a (ms k)), hu_J k] with x h1 h2
    rw [h1, h2, WithLp.toLp_fst]
  have hu_grad : ∀ k, (HorizJetLp.grad (a (ms k)) : M → EuclideanSpace ℝ (Fin N)) =ᵐ[ν]
      horizGradAt I X (u k) := fun k ↦ by
    filter_upwards [HorizJetLp.grad_apply_ae (a (ms k)), hu_J k] with x h1 h2
    rw [h1, h2, WithLp.toLp_snd]
  refine ⟨u, Hv, Hg, hu_cd, hHv_mem, hHg_mem, ?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hu_val, hv_ae] with x hxu hlim
    exact (hlim.comp hns₂.tendsto_atTop).congr fun k ↦ hxu k
  · filter_upwards [ae_all_iff.mpr hu_grad, hg_ae] with x hxg hlim
    exact hlim.congr fun k ↦ hxg k
  · intro k
    filter_upwards [hu_val k, hv_dom (ns₂ k)] with x hxu hle
    rwa [← hxu]
  · intro k
    filter_upwards [hu_grad k, hg_dom k] with x hxg hle
    rwa [← hxg]

private lemma tendsto_value_compCutoff [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp_top : p ≠ ∞)
    (v : horizSobolev I μ Ω X p) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ (Ω : Set M))
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {B : ℝ} (hB : ∀ t, |deriv F t| ≤ B)
    (hval_mem : MemLp (fun x ↦ F (horizSobolev.value v x) * ψ x) p (μ.restrict (Ω : Set M)))
    {u : ℕ → M → ℝ} {Hv : M → ℝ}
    (hu_cd : ∀ k, ContMDiffOn I 𝓘(ℝ) 1 (u k) (Ω : Set M))
    (hHv_mem : MemLp Hv p (μ.restrict (Ω : Set M)))
    (hu_ae : ∀ᵐ x ∂μ.restrict (Ω : Set M),
      Tendsto (fun k ↦ u k x) atTop (𝓝 (horizSobolev.value v x)))
    (hu_dom : ∀ k, ∀ᵐ x ∂μ.restrict (Ω : Set M), ‖u k x‖ ≤ Hv x) :
    Tendsto (fun k ↦ horizSobolevZero.value (horizSobolevZero.ofCompactContMDiff
        (I := I) (μ := μ) (Ω := Ω) (X := X) (p := p) hX
        (contMDiff_of_contMDiffOn_of_tsupport_subset I Ω.isOpen
          ((hF.contMDiff.comp_contMDiffOn (hu_cd k)).mul hψ.contMDiffOn)
          (tsupport_mul_subset_right.trans hψs))
        hψc.mul_left (tsupport_mul_subset_right.trans hψs)))
      atTop (𝓝 (hval_mem.toLp _)) := by
  let ν := μ.restrict (Ω : Set M)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  obtain ⟨Cψ, hCψ0, hCψ⟩ := exists_abs_bound_of_hasCompactSupport hψ.continuous hψc
  have hconst : MemLp (fun x ↦ 2 * (|F 0| * |ψ x|)) p ν :=
    (continuous_const.mul (continuous_const.mul hψ.continuous.abs)).memLp_of_hasCompactSupport
      (hψc.abs.mul_left.mul_left)
  have hbound_mem : MemLp (fun x ↦ (B * Cψ) * Hv x + (B * Cψ) * |horizSobolev.value v x| +
      2 * (|F 0| * |ψ x|)) p ν :=
    ((hHv_mem.const_mul (B * Cψ)).add
      ((horizSobolev.memLp_value v).norm.const_mul (B * Cψ))).add hconst
  have hw_ae : ∀ k, (horizSobolevZero.value (horizSobolevZero.ofCompactContMDiff
      (I := I) (μ := μ) (Ω := Ω) (X := X) (p := p) hX
      (contMDiff_of_contMDiffOn_of_tsupport_subset I Ω.isOpen
        ((hF.contMDiff.comp_contMDiffOn (hu_cd k)).mul hψ.contMDiffOn)
        (tsupport_mul_subset_right.trans hψs))
      hψc.mul_left (tsupport_mul_subset_right.trans hψs)) : M → ℝ) =ᵐ[ν]
      fun x ↦ F (u k x) * ψ x := fun k ↦
    horizSobolevZero.value_ofCompactContMDiff_ae hX
      (contMDiff_of_contMDiffOn_of_tsupport_subset I Ω.isOpen
        ((hF.contMDiff.comp_contMDiffOn (hu_cd k)).mul hψ.contMDiffOn)
        (tsupport_mul_subset_right.trans hψs))
      hψc.mul_left (tsupport_mul_subset_right.trans hψs)
  refine tendsto_Lp_of_ae_tendsto hp_top hbound_mem 1 ?_ ?_
  · intro k
    filter_upwards [hw_ae k, hval_mem.coeFn_toLp, hu_dom k] with x hxw htv hle
    rw [NNReal.coe_one, one_mul, hxw, htv]
    have h1 : ‖F (u k x) * ψ x‖ ≤ B * Cψ * Hv x + |F 0| * |ψ x| := by
      have hsm := norm_smul_le_of_abs_deriv_le hF hB (u k x) (hCψ x)
      rw [smul_eq_mul, Real.norm_eq_abs] at hsm
      rw [Real.norm_eq_abs] at hle ⊢
      calc |F (u k x) * ψ x| ≤ B * Cψ * |u k x| + |F 0| * |ψ x| := hsm
        _ ≤ B * Cψ * Hv x + |F 0| * |ψ x| := by gcongr
    have h2 : ‖F (horizSobolev.value v x) * ψ x‖ ≤
        B * Cψ * |horizSobolev.value v x| + |F 0| * |ψ x| := by
      have hsm := norm_smul_le_of_abs_deriv_le hF hB (horizSobolev.value v x) (hCψ x)
      rwa [smul_eq_mul, Real.norm_eq_abs] at hsm
    calc ‖F (u k x) * ψ x - F (horizSobolev.value v x) * ψ x‖
        ≤ ‖F (u k x) * ψ x‖ + ‖F (horizSobolev.value v x) * ψ x‖ := norm_sub_le _ _
      _ ≤ (B * Cψ * Hv x + |F 0| * |ψ x|) +
          (B * Cψ * |horizSobolev.value v x| + |F 0| * |ψ x|) := add_le_add h1 h2
      _ = (B * Cψ) * Hv x + (B * Cψ) * |horizSobolev.value v x| + 2 * (|F 0| * |ψ x|) := by ring
  · filter_upwards [ae_all_iff.mpr hw_ae, hval_mem.coeFn_toLp, hu_ae] with x hxw htv hlim
    rw [htv]
    exact (((hF.continuous.tendsto _).comp hlim).mul_const (ψ x)).congr fun k ↦ (hxw k).symm

private lemma tendsto_grad_compCutoff [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp_top : p ≠ ∞)
    (v : horizSobolev I μ Ω X p) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ (Ω : Set M))
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {B : ℝ} (hB : ∀ t, |deriv F t| ≤ B)
    (hgrad_mem : MemLp (fun x ↦ (deriv F (horizSobolev.value v x) * ψ x) • horizSobolev.grad v x +
      F (horizSobolev.value v x) • horizGradAt I X ψ x) p (μ.restrict (Ω : Set M)))
    {u : ℕ → M → ℝ} {Hv Hg : M → ℝ}
    (hu_cd : ∀ k, ContMDiffOn I 𝓘(ℝ) 1 (u k) (Ω : Set M))
    (hHv_mem : MemLp Hv p (μ.restrict (Ω : Set M)))
    (hHg_mem : MemLp Hg p (μ.restrict (Ω : Set M)))
    (hu_ae : ∀ᵐ x ∂μ.restrict (Ω : Set M),
      Tendsto (fun k ↦ u k x) atTop (𝓝 (horizSobolev.value v x)))
    (hg_ae : ∀ᵐ x ∂μ.restrict (Ω : Set M),
      Tendsto (fun k ↦ horizGradAt I X (u k) x) atTop (𝓝 (horizSobolev.grad v x)))
    (hu_dom : ∀ k, ∀ᵐ x ∂μ.restrict (Ω : Set M), ‖u k x‖ ≤ Hv x)
    (hg_dom : ∀ k, ∀ᵐ x ∂μ.restrict (Ω : Set M), ‖horizGradAt I X (u k) x‖ ≤ Hg x) :
    Tendsto (fun k ↦ horizSobolevZero.grad (horizSobolevZero.ofCompactContMDiff
        (I := I) (μ := μ) (Ω := Ω) (X := X) (p := p) hX
        (contMDiff_of_contMDiffOn_of_tsupport_subset I Ω.isOpen
          ((hF.contMDiff.comp_contMDiffOn (hu_cd k)).mul hψ.contMDiffOn)
          (tsupport_mul_subset_right.trans hψs))
        hψc.mul_left (tsupport_mul_subset_right.trans hψs)))
      atTop (𝓝 (hgrad_mem.toLp _)) := by
  let ν := μ.restrict (Ω : Set M)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hd_cont : Continuous (deriv F) := (contDiff_one_iff_deriv.mp hF).2
  obtain ⟨Cψ, hCψ0, hCψ⟩ := exists_abs_bound_of_hasCompactSupport hψ.continuous hψc
  obtain ⟨Cg, hCg0, hCg⟩ :=
    exists_abs_bound_of_hasCompactSupport (continuous_horizGradAt hX hψ) (hψc.horizGradAt I)
  have hconst : MemLp (fun x ↦ 2 * (|F 0| * ‖horizGradAt I X ψ x‖)) p ν :=
    (continuous_const.mul (continuous_const.mul
      (continuous_horizGradAt hX hψ).norm)).memLp_of_hasCompactSupport
      ((hψc.horizGradAt I).norm.mul_left.mul_left)
  have hbound_mem : MemLp (fun x ↦ (B * Cψ) * Hg x + (B * Cψ) * ‖horizSobolev.grad v x‖ +
      ((B * Cg) * Hv x + (B * Cg) * |horizSobolev.value v x| +
      2 * (|F 0| * ‖horizGradAt I X ψ x‖))) p ν :=
    ((hHg_mem.const_mul (B * Cψ)).add
      ((horizSobolev.memLp_grad v).norm.const_mul (B * Cψ))).add
      (((hHv_mem.const_mul (B * Cg)).add
        ((horizSobolev.memLp_value v).norm.const_mul (B * Cg))).add hconst)
  have hpt : ∀ k, (horizSobolevZero.grad (horizSobolevZero.ofCompactContMDiff
      (I := I) (μ := μ) (Ω := Ω) (X := X) (p := p) hX
      (contMDiff_of_contMDiffOn_of_tsupport_subset I Ω.isOpen
        ((hF.contMDiff.comp_contMDiffOn (hu_cd k)).mul hψ.contMDiffOn)
        (tsupport_mul_subset_right.trans hψs))
      hψc.mul_left (tsupport_mul_subset_right.trans hψs)) :
      M → EuclideanSpace ℝ (Fin N)) =ᵐ[ν]
      fun x ↦ (deriv F (u k x) * ψ x) • horizGradAt I X (u k) x +
        F (u k x) • horizGradAt I X ψ x := fun k ↦ by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
      horizSobolevZero.grad_ofCompactContMDiff_ae (p := p) hX
        (contMDiff_of_contMDiffOn_of_tsupport_subset I Ω.isOpen
          ((hF.contMDiff.comp_contMDiffOn (hu_cd k)).mul hψ.contMDiffOn)
          (tsupport_mul_subset_right.trans hψs))
        hψc.mul_left (tsupport_mul_subset_right.trans hψs)] with x hxΩ hx
    rw [hx]
    have hmd_u : MDiffAt (u k) x :=
      ((hu_cd k x hxΩ).contMDiffAt (Ω.isOpen.mem_nhds hxΩ)).mdifferentiableAt one_ne_zero
    have hmd_Fu : MDiffAt (F ∘ u k) x :=
      (hF.contMDiff.comp_contMDiffOn (hu_cd k) x hxΩ).contMDiffAt
        (Ω.isOpen.mem_nhds hxΩ) |>.mdifferentiableAt one_ne_zero
    change horizGradAt I X ((F ∘ u k) * ψ) x = _
    rw [horizGradAt_mul hmd_Fu ((hψ x).mdifferentiableAt one_ne_zero),
      horizGradAt_comp (hF.differentiable one_ne_zero _) hmd_u, smul_smul, add_comm,
      mul_comm (ψ x)]
    rfl
  refine tendsto_Lp_of_ae_tendsto hp_top hbound_mem 1 ?_ ?_
  · intro k
    filter_upwards [hpt k, hgrad_mem.coeFn_toLp, hu_dom k, hg_dom k] with x hxw htg hlev hleg
    rw [NNReal.coe_one, one_mul, hxw, htg]
    have hψ_le : |ψ x| ≤ Cψ := by simpa only [Real.norm_eq_abs] using hCψ x
    have h1 : ‖(deriv F (u k x) * ψ x) • horizGradAt I X (u k) x‖ ≤ B * Cψ * Hg x := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (mul_le_mul (hB _) hψ_le (abs_nonneg _) hB0) hleg (norm_nonneg _)
        (mul_nonneg hB0 hCψ0)
    have h2 : ‖(deriv F (horizSobolev.value v x) * ψ x) • horizSobolev.grad v x‖ ≤
        B * Cψ * ‖horizSobolev.grad v x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hB _) hψ_le (abs_nonneg _) hB0) (norm_nonneg _)
    have h3 : ‖F (u k x) • horizGradAt I X ψ x‖ ≤
        B * Cg * Hv x + |F 0| * ‖horizGradAt I X ψ x‖ := by
      have hsm := norm_smul_le_of_abs_deriv_le hF hB (u k x) (hCg x)
      rw [Real.norm_eq_abs] at hlev
      calc ‖F (u k x) • horizGradAt I X ψ x‖
          ≤ B * Cg * |u k x| + |F 0| * ‖horizGradAt I X ψ x‖ := hsm
        _ ≤ B * Cg * Hv x + |F 0| * ‖horizGradAt I X ψ x‖ := by gcongr
    have h4 : ‖F (horizSobolev.value v x) • horizGradAt I X ψ x‖ ≤
        B * Cg * |horizSobolev.value v x| + |F 0| * ‖horizGradAt I X ψ x‖ := by
      simpa only [Real.norm_eq_abs] using
        norm_smul_le_of_abs_deriv_le hF hB (horizSobolev.value v x) (hCg x)
    have htri : ‖(deriv F (u k x) * ψ x) • horizGradAt I X (u k) x +
        F (u k x) • horizGradAt I X ψ x -
        ((deriv F (horizSobolev.value v x) * ψ x) • horizSobolev.grad v x +
          F (horizSobolev.value v x) • horizGradAt I X ψ x)‖ ≤
        (‖(deriv F (u k x) * ψ x) • horizGradAt I X (u k) x‖ +
          ‖F (u k x) • horizGradAt I X ψ x‖) +
        (‖(deriv F (horizSobolev.value v x) * ψ x) • horizSobolev.grad v x‖ +
          ‖F (horizSobolev.value v x) • horizGradAt I X ψ x‖) :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    linarith [htri, h1, h2, h3, h4]
  · filter_upwards [ae_all_iff.mpr hpt, hgrad_mem.coeFn_toLp, hu_ae, hg_ae] with
        x hxw htg hlim_u hlim_du
    rw [htg]
    have hlim_t1 := (((hd_cont.tendsto _).comp hlim_u).mul_const (ψ x)).smul hlim_du
    have hlim_t2 := ((hF.continuous.tendsto _).comp hlim_u).smul_const (horizGradAt I X ψ x)
    exact (hlim_t1.add hlim_t2).congr fun k ↦ (hxw k).symm

/-- **Compact-cutoff $C^1$ chain rule into $\mathring{S}_X^{1,p}(\Omega)$**: for $1 \le p < \infty$,
$v \in S_X^{1,p}(\Omega)$, $\psi \in C_c^1(\Omega)$, and $F \in C^1(\mathbb{R})$ with
$\lvert F'(t)\rvert \le B$, the product $(F \circ v)\psi$ lies in $\mathring{S}_X^{1,p}(\Omega)$
with weak horizontal gradient $(F'(v)\psi)\nabla_X v + F(v)\nabla_X \psi$. -/
def horizSobolevZero.compCutoff [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp_top : p ≠ ∞)
    (v : horizSobolev I μ Ω X p) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ (Ω : Set M))
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {B : ℝ} (hB : ∀ t, |deriv F t| ≤ B) :
    horizSobolevZero I μ Ω X p :=
  let ν := μ.restrict (Ω : Set M)
  let hval_mem := memLp_compCutoff_val hF hB v hψ.continuous hψc
  let hgrad_mem := memLp_compCutoff_grad hX hF hB v hψ hψc
  ⟨HorizJetLp.ofPair (Ω := Ω) (hval_mem.toLp _) (hgrad_mem.toLp _), by
    obtain ⟨u, Hv, Hg, hu_cd, hHv_mem, hHg_mem, hu_ae, hg_ae, hu_dom, hg_dom⟩ :=
      exists_seq_approx_horizSobolev hp_top v
    have hw_val := tendsto_value_compCutoff hX hp_top v hψ hψc hψs hF hB hval_mem
      hu_cd hHv_mem hu_ae hu_dom
    have hw_grad := tendsto_grad_compCutoff hX hp_top v hψ hψc hψs hF hB hgrad_mem
      hu_cd hHv_mem hHg_mem hu_ae hg_ae hu_dom hg_dom
    exact mem_horizSobolevZero_ofPair_of_tendsto hval_mem hgrad_mem hw_val hw_grad⟩

theorem horizSobolevZero.value_compCutoff_ae [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp_top : p ≠ ∞)
    (v : horizSobolev I μ Ω X p) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ (Ω : Set M))
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {B : ℝ} (hB : ∀ t, |deriv F t| ≤ B) :
    (horizSobolevZero.value (horizSobolevZero.compCutoff hX hp_top v hψ hψc hψs hF hB) : M → ℝ)
      =ᵐ[μ.restrict (Ω : Set M)] fun x ↦ F (horizSobolev.value v x) * ψ x := by
  rw [horizSobolevZero.value_coe, horizSobolevZero.compCutoff, HorizJetLp.value_ofPair]
  exact MemLp.coeFn_toLp _

theorem horizSobolevZero.grad_compCutoff_ae [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp_top : p ≠ ∞)
    (v : horizSobolev I μ Ω X p) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ (Ω : Set M))
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {B : ℝ} (hB : ∀ t, |deriv F t| ≤ B) :
    (horizSobolevZero.grad (horizSobolevZero.compCutoff hX hp_top v hψ hψc hψs hF hB) :
        M → EuclideanSpace ℝ (Fin N))
      =ᵐ[μ.restrict (Ω : Set M)]
      fun x ↦ (deriv F (horizSobolev.value v x) * ψ x) • horizSobolev.grad v x +
        F (horizSobolev.value v x) • horizGradAt I X ψ x := by
  rw [horizSobolevZero.grad_coe, horizSobolevZero.compCutoff, HorizJetLp.grad_ofPair]
  exact MemLp.coeFn_toLp _

end ChainRule

/-! ### Positive and negative parts in $\mathring{S}_X^{1,p}(\Omega)$ -/

section PosNegPart

private def posPartApprox (ε t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition (s / ε)

private lemma hasDerivAt_posPartApprox (ε t : ℝ) :
    HasDerivAt (posPartApprox ε) (Real.smoothTransition (t / ε)) t := by
  have hcont : Continuous fun s : ℝ ↦ Real.smoothTransition (s / ε) :=
    Real.smoothTransition.continuous.comp (continuous_id.div_const ε)
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

private lemma contDiff_posPartApprox (ε : ℝ) :
    ContDiff ℝ 1 (posPartApprox ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_posPartApprox ε t).differentiableAt, ?_⟩
  have heq : deriv (posPartApprox ε) = fun t ↦ Real.smoothTransition (t / ε) :=
    funext fun t ↦ (hasDerivAt_posPartApprox ε t).deriv
  rw [heq]
  exact Real.smoothTransition.continuous.comp (continuous_id.div_const ε)

private lemma posPartApprox_zero (ε : ℝ) : posPartApprox ε 0 = 0 :=
  intervalIntegral.integral_same

private lemma abs_deriv_posPartApprox_le (ε t : ℝ) :
    |deriv (posPartApprox ε) t| ≤ 1 := by
  rw [(hasDerivAt_posPartApprox ε t).deriv,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private lemma posPartApprox_eq_zero_of_nonpos {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ 0) :
    posPartApprox ε t = 0 := by
  rw [posPartApprox, ← neg_eq_zero, intervalIntegral.integral_symm]
  have h0 : EqOn (fun s ↦ Real.smoothTransition (s / ε)) 0 (Set.uIcc t 0) := fun s hs ↦ by
    have hs0 : s ≤ 0 := (Set.mem_uIcc.mp hs).elim (fun h ↦ h.2) (fun h ↦ h.2.trans ht)
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs0 hε.le)
  rw [intervalIntegral.integral_congr h0]
  simp

private lemma tendsto_posPartApprox (t : ℝ) :
    Tendsto (fun n : ℕ ↦ posPartApprox (1 / ((n : ℝ) + 1)) t) atTop (𝓝 (max t 0)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [max_eq_right ht]
    exact tendsto_const_nhds.congr fun n ↦
      (posPartApprox_eq_zero_of_nonpos (by positivity) ht).symm
  · rw [max_eq_left ht.le]
    have hε_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / ((n : ℝ) + 1) ≤ t :=
      (tendsto_order.1 hε_lim).2 t ht |>.mono fun n hn ↦ hn.le
    have hbound : ∀ᶠ n : ℕ in atTop,
        |posPartApprox (1 / ((n : ℝ) + 1)) t - t| ≤ 1 / ((n : ℝ) + 1) := by
      filter_upwards [hev] with n hn
      set ε := (1 : ℝ) / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hsplit : posPartApprox ε t =
          (∫ s in (0 : ℝ)..ε, Real.smoothTransition (s / ε)) +
            ∫ s in ε..t, Real.smoothTransition (s / ε) :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((Real.smoothTransition.continuous.comp (continuous_id.div_const ε)).intervalIntegrable
            0 ε)
          ((Real.smoothTransition.continuous.comp (continuous_id.div_const ε)).intervalIntegrable
            ε t)).symm
      have h2 : ∫ s in ε..t, Real.smoothTransition (s / ε) = t - ε := by
        have h1 : EqOn (fun s ↦ Real.smoothTransition (s / ε)) (fun _ ↦ 1) (Set.uIcc ε t) := by
          intro s hs
          have hεs : ε ≤ s := (Set.mem_uIcc.mp hs).elim (fun h ↦ h.1) (fun h ↦ by linarith)
          exact Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr hεs)
        rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const, smul_eq_mul,
          mul_one]
      have hdiff : posPartApprox ε t - t =
          (∫ s in (0 : ℝ)..ε, Real.smoothTransition (s / ε)) - ε := by
        rw [hsplit, h2]; ring
      have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..ε, Real.smoothTransition (s / ε) :=
        intervalIntegral.integral_nonneg hε.le fun _ _ ↦ Real.smoothTransition.nonneg _
      have hint_le : ∫ s in (0 : ℝ)..ε, Real.smoothTransition (s / ε) ≤ ε := by
        calc ∫ s in (0 : ℝ)..ε, Real.smoothTransition (s / ε)
            ≤ ∫ _s in (0 : ℝ)..ε, (1 : ℝ) :=
              intervalIntegral.integral_mono_on hε.le
                ((Real.smoothTransition.continuous.comp
                  (continuous_id.div_const ε)).intervalIntegrable 0 ε)
                (continuous_const.intervalIntegrable 0 ε)
                fun s _ ↦ Real.smoothTransition.le_one _
          _ = ε := by simp
      rw [hdiff, abs_le]
      constructor <;> linarith
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hbound hε_lim

private lemma tendsto_deriv_posPartApprox (t : ℝ) :
    Tendsto (fun n : ℕ ↦ deriv (posPartApprox (1 / ((n : ℝ) + 1))) t) atTop
      (𝓝 ((Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) t)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Set.indicator_of_notMem (not_lt.mpr ht)]
    exact tendsto_const_nhds.congr fun n ↦ by
      have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      rw [(hasDerivAt_posPartApprox _ t).deriv,
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hε.le)]
  · rw [Set.indicator_of_mem ht]
    have hε_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / ((n : ℝ) + 1) ≤ t :=
      (tendsto_order.1 hε_lim).2 t ht |>.mono fun n hn ↦ hn.le
    refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
    have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    dsimp only
    rw [(hasDerivAt_posPartApprox _ t).deriv,
      Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr hn)]

private lemma abs_max_zero_le_abs (t : ℝ) : |max t 0| ≤ |t| := by
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_left ht]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace M] [OpensMeasurableSpace M]
  {μ : Measure M} {Ω : Opens M} {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Positive part in $\mathring{S}_X^{1,p}(\Omega)$** for $1 \le p < \infty$:
$u^+ = \max(u, 0) \in \mathring{S}_X^{1,p}(\Omega)$ with weak horizontal gradient
$\mathbf{1}_{\{u_{\mathrm{val}} > 0\}} \nabla_X u$. -/
def horizSobolevZero.posPart [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp_top : p ≠ ∞)
    (u : horizSobolevZero I μ Ω X p) : horizSobolevZero I μ Ω X p :=
  let ν := μ.restrict (Ω : Set M)
  let valFun : M → ℝ := fun x ↦ max (horizSobolevZero.value u x) 0
  let gradFun : M → EuclideanSpace ℝ (Fin N) :=
    {x | 0 < horizSobolevZero.value u x}.indicator (horizSobolevZero.grad u)
  have hval_meas : AEStronglyMeasurable valFun ν :=
    ((Lp.aestronglyMeasurable (horizSobolevZero.value u)).sup aestronglyMeasurable_const)
  have hval_mem : MemLp valFun p ν := by
    refine (horizSobolevZero.memLp_value u).mono hval_meas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_max_zero_le_abs _
  have hset_meas : MeasurableSet {x | 0 < horizSobolevZero.value u x} :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable
  have hgrad_mem : MemLp gradFun p ν :=
    (horizSobolevZero.memLp_grad u).indicator hset_meas.nullMeasurableSet
  ⟨HorizJetLp.ofPair (Ω := Ω) (hval_mem.toLp _) (hgrad_mem.toLp _), by
    let w : ℕ → horizSobolevZero I μ Ω X p := fun n ↦
      horizSobolevZero.compOfZero hX hp_top u (contDiff_posPartApprox (1 / ((n : ℝ) + 1)))
        (posPartApprox_zero _) (abs_deriv_posPartApprox_le _)
    have hw_val : Tendsto (fun n ↦ horizSobolevZero.value (w n)) atTop (𝓝 (hval_mem.toLp _)) := by
      have hpt : ∀ n, (horizSobolevZero.value (w n) : M → ℝ) =ᵐ[ν]
          fun x ↦ posPartApprox (1 / ((n : ℝ) + 1)) (horizSobolevZero.value u x) := fun n ↦
        horizSobolevZero.value_compOfZero_ae hX hp_top u
          (contDiff_posPartApprox (1 / ((n : ℝ) + 1)))
          (posPartApprox_zero _) (abs_deriv_posPartApprox_le _)
      refine tendsto_Lp_of_ae_tendsto hp_top (horizSobolevZero.memLp_value u).norm 2 ?_ ?_
      · intro n
        filter_upwards [hpt n, hval_mem.coeFn_toLp] with x hwn htv
        rw [hwn, htv]
        have hlip := (lipschitzWith_of_abs_deriv_le
          (contDiff_posPartApprox (1 / ((n : ℝ) + 1))) (abs_deriv_posPartApprox_le _)).2
        have h1 : |posPartApprox (1 / ((n : ℝ) + 1)) (horizSobolevZero.value u x)| ≤
            |horizSobolevZero.value u x| := by
          simpa [posPartApprox_zero] using hlip (horizSobolevZero.value u x) 0
        have h2 : |valFun x| ≤ |horizSobolevZero.value u x| := abs_max_zero_le_abs _
        calc ‖posPartApprox (1 / ((n : ℝ) + 1)) (horizSobolevZero.value u x) - valFun x‖
            ≤ |posPartApprox (1 / ((n : ℝ) + 1)) (horizSobolevZero.value u x)| + |valFun x| := by
              rw [Real.norm_eq_abs]; exact abs_sub _ _
          _ ≤ |horizSobolevZero.value u x| + |horizSobolevZero.value u x| := add_le_add h1 h2
          _ = ((2 : ℝ≥0) : ℝ) * ‖horizSobolevZero.value u x‖ := by
              rw [NNReal.coe_ofNat, Real.norm_eq_abs]; ring
      · filter_upwards [ae_all_iff.mpr hpt, hval_mem.coeFn_toLp] with x hxw htv
        rw [htv]
        exact (tendsto_posPartApprox (horizSobolevZero.value u x)).congr fun n ↦ (hxw n).symm
    have hw_grad : Tendsto (fun n ↦ horizSobolevZero.grad (w n)) atTop (𝓝 (hgrad_mem.toLp _)) := by
      have hpt : ∀ n, (horizSobolevZero.grad (w n) : M → EuclideanSpace ℝ (Fin N)) =ᵐ[ν]
          fun x ↦ deriv (posPartApprox (1 / ((n : ℝ) + 1))) (horizSobolevZero.value u x) •
            horizSobolevZero.grad u x := fun n ↦
        horizSobolevZero.grad_compOfZero_ae hX hp_top u
          (contDiff_posPartApprox (1 / ((n : ℝ) + 1)))
          (posPartApprox_zero _) (abs_deriv_posPartApprox_le _)
      refine tendsto_Lp_of_ae_tendsto hp_top (horizSobolevZero.memLp_grad u).norm 2 ?_ ?_
      · intro n
        filter_upwards [hpt n, hgrad_mem.coeFn_toLp] with x hwn htg
        rw [hwn, htg]
        have h1 : ‖deriv (posPartApprox (1 / ((n : ℝ) + 1))) (horizSobolevZero.value u x) •
            horizSobolevZero.grad u x‖ ≤ ‖horizSobolevZero.grad u x‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (abs_deriv_posPartApprox_le _ _)
        have h2 : ‖gradFun x‖ ≤ ‖horizSobolevZero.grad u x‖ := norm_indicator_le_norm_self _ _
        calc ‖deriv (posPartApprox (1 / ((n : ℝ) + 1))) (horizSobolevZero.value u x) •
              horizSobolevZero.grad u x - gradFun x‖
            ≤ ‖deriv (posPartApprox (1 / ((n : ℝ) + 1))) (horizSobolevZero.value u x) •
              horizSobolevZero.grad u x‖ + ‖gradFun x‖ := norm_sub_le _ _
          _ ≤ ‖horizSobolevZero.grad u x‖ + ‖horizSobolevZero.grad u x‖ := add_le_add h1 h2
          _ = ((2 : ℝ≥0) : ℝ) * ‖horizSobolevZero.grad u x‖ := by
              rw [NNReal.coe_ofNat]; ring
      · filter_upwards [ae_all_iff.mpr hpt, hgrad_mem.coeFn_toLp] with x hxw htg
        rw [htg]
        have hlim_c := (tendsto_deriv_posPartApprox (horizSobolevZero.value u x)).smul_const
          (horizSobolevZero.grad u x)
        have heq : (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (horizSobolevZero.value u x) •
            horizSobolevZero.grad u x = gradFun x := by
          dsimp only [gradFun]
          by_cases hx : 0 < horizSobolevZero.value u x
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_smul]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_smul]
        rw [heq] at hlim_c
        exact hlim_c.congr fun n ↦ (hxw n).symm
    exact mem_horizSobolevZero_ofPair_of_tendsto hval_mem hgrad_mem hw_val hw_grad⟩

@[simp]
theorem horizSobolevZero.value_posPart_ae [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp_top : p ≠ ∞)
    (u : horizSobolevZero I μ Ω X p) :
    (horizSobolevZero.value (horizSobolevZero.posPart hX hp_top u) : M → ℝ)
      =ᵐ[μ.restrict (Ω : Set M)]
      fun x ↦ max (horizSobolevZero.value u x) 0 := by
  rw [horizSobolevZero.value_coe, horizSobolevZero.posPart, HorizJetLp.value_ofPair]
  exact MemLp.coeFn_toLp _

theorem horizSobolevZero.grad_posPart_ae [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp_top : p ≠ ∞)
    (u : horizSobolevZero I μ Ω X p) :
    (horizSobolevZero.grad (horizSobolevZero.posPart hX hp_top u) :
        M → EuclideanSpace ℝ (Fin N)) =ᵐ[μ.restrict (Ω : Set M)]
      {x | 0 < horizSobolevZero.value u x}.indicator (horizSobolevZero.grad u) := by
  rw [horizSobolevZero.grad_coe, horizSobolevZero.posPart, HorizJetLp.grad_ofPair]
  exact MemLp.coeFn_toLp _

theorem horizSobolevZero.value_posPart_nonneg_ae [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp_top : p ≠ ∞)
    (u : horizSobolevZero I μ Ω X p) :
    ∀ᵐ x ∂μ.restrict (Ω : Set M),
      0 ≤ horizSobolevZero.value (horizSobolevZero.posPart hX hp_top u) x :=
  (horizSobolevZero.value_posPart_ae hX hp_top u).mono fun _ hx ↦ by
    rw [hx]; exact le_max_right _ _

/-- **Negative part in $\mathring{S}_X^{1,p}(\Omega)$** for $1 \le p < \infty$:
$u^- = \max(-u, 0) \in \mathring{S}_X^{1,p}(\Omega)$ with weak horizontal gradient
$-\mathbf{1}_{\{u_{\mathrm{val}} < 0\}} \nabla_X u$. -/
def horizSobolevZero.negPart [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp_top : p ≠ ∞)
    (u : horizSobolevZero I μ Ω X p) : horizSobolevZero I μ Ω X p :=
  horizSobolevZero.posPart hX hp_top (-u)

@[simp]
theorem horizSobolevZero.value_negPart_ae [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp_top : p ≠ ∞)
    (u : horizSobolevZero I μ Ω X p) :
    (horizSobolevZero.value (horizSobolevZero.negPart hX hp_top u) : M → ℝ)
      =ᵐ[μ.restrict (Ω : Set M)]
      fun x ↦ max (-horizSobolevZero.value u x) 0 := by
  have hneg : horizSobolevZero.value (-u) = -horizSobolevZero.value u := by
    rw [← horizSobolevZero.valueL_apply, map_neg, horizSobolevZero.valueL_apply]
  filter_upwards [horizSobolevZero.value_posPart_ae hX hp_top (-u),
    Lp.coeFn_neg (horizSobolevZero.value u)] with x hx hnx
  rw [horizSobolevZero.negPart, hx, hneg, hnx, Pi.neg_apply]

theorem horizSobolevZero.grad_negPart_ae [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp_top : p ≠ ∞)
    (u : horizSobolevZero I μ Ω X p) :
    (horizSobolevZero.grad (horizSobolevZero.negPart hX hp_top u) :
        M → EuclideanSpace ℝ (Fin N)) =ᵐ[μ.restrict (Ω : Set M)]
      -{x | horizSobolevZero.value u x < 0}.indicator (horizSobolevZero.grad u) := by
  have hneg_v : horizSobolevZero.value (-u) = -horizSobolevZero.value u := by
    rw [← horizSobolevZero.valueL_apply, map_neg, horizSobolevZero.valueL_apply]
  have hneg_g : horizSobolevZero.grad (-u) = -horizSobolevZero.grad u := by
    rw [← horizSobolevZero.gradL_apply, map_neg, horizSobolevZero.gradL_apply]
  filter_upwards [horizSobolevZero.grad_posPart_ae hX hp_top (-u),
    Lp.coeFn_neg (horizSobolevZero.value u),
    Lp.coeFn_neg (horizSobolevZero.grad u)] with x hx hnv hng
  rw [horizSobolevZero.negPart, hx, hneg_v, hneg_g, Pi.neg_apply]
  by_cases hlt : horizSobolevZero.value u x < 0
  · have hpos : 0 < (-horizSobolevZero.value u) x := by rw [hnv, Pi.neg_apply]; linarith
    rw [Set.indicator_of_mem hpos, Set.indicator_of_mem hlt, hng, Pi.neg_apply]
  · have hnpos : ¬ (0 < (-horizSobolevZero.value u) x) := by rw [hnv, Pi.neg_apply]; linarith
    rw [Set.indicator_of_notMem hnpos, Set.indicator_of_notMem hlt, neg_zero]

theorem horizSobolevZero.value_negPart_nonneg_ae [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp_top : p ≠ ∞)
    (u : horizSobolevZero I μ Ω X p) :
    ∀ᵐ x ∂μ.restrict (Ω : Set M),
      0 ≤ horizSobolevZero.value (horizSobolevZero.negPart hX hp_top u) x :=
  (horizSobolevZero.value_negPart_ae hX hp_top u).mono fun _ hx ↦ by
    rw [hx]; exact le_max_right _ _

end PosNegPart

end SubLaplacian

end
