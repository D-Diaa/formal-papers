/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HyperbolicTrace.Domains
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Traveling-Wave Weak Solutions and Non-Inclusion in $H^k(\Omega)$

This module establishes the weak traveling-wave solution property and Sobolev non-inclusion
theorem for constant-coefficient fourth-order strictly hyperbolic operators:

1. `HyperbolicTrace.unitSquareOpens`, `HyperbolicTrace.isBounded_unitSquareOpens`: the open unit
   square $(0, 1)^2 \subset \mathbb{R}^2$.
2. `HyperbolicTrace.travelingWave_hasWeakFourthOrderOp`: every bounded measurable traveling wave
   $u(x_1, x_2) = g(x_1 + \mu_m x_2)$ solves $L u = 0$ weakly in $D(L_{\max})$ on any bounded
   open planar domain $\Omega$.
3. `HyperbolicTrace.stepTravelingWave`,
   `HyperbolicTrace.stepTravelingWave_inMaximalFourthOrderDomain`,
   `HyperbolicTrace.stepTravelingWave_not_mem_W1p`, `HyperbolicTrace.stepTravelingWave_not_mem_Wkp`:
   explicit Heaviside traveling wave lying in $D(L_{\max})$ with $L u = 0$ yet outside $W^{k,2}$
   for every order $k \ge 1$ (in particular $k = 4$, refuting $D(L_{\max}) = H^4(\Omega)$).
-/

@[expose] public section

noncomputable section

namespace HyperbolicTrace

open PaperLib.HyperbolicTrace
open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Topology

section TravelingWaveSobolev

/-- The open unit square $(0, 1)^2 \subset \mathbb{R}^2$ as a `TopologicalSpace.Opens`. -/
def unitSquareOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1}
  is_open' :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

/-- Membership characterization for `HyperbolicTrace.unitSquareOpens`. -/
@[simp]
theorem mem_unitSquareOpens_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquareOpens ↔ x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1 :=
  Iff.rfl

/-- `HyperbolicTrace.unitSquareOpens` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_unitSquareOpens :
    Bornology.IsBounded (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin 2))).mpr ⟨2, fun x hx ↦ ?_⟩
  rw [SetLike.mem_coe, mem_unitSquareOpens_iff] at hx
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs]
  have h0 : |x 0| ^ 2 ≤ 1 := by
    rw [sq_abs]
    nlinarith [hx.1.1, hx.1.2]
  have h1 : |x 1| ^ 2 ≤ 1 := by
    rw [sq_abs]
    nlinarith [hx.2.1, hx.2.2]
  calc Real.sqrt (|x 0| ^ 2 + |x 1| ^ 2)
      ≤ Real.sqrt (1 + 1) := Real.sqrt_le_sqrt (by linarith)
    _ < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num

private lemma contDiff_partialFst_top {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialFst f) := by
  have h1 : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 1) f univ := by
    simpa using contDiffOn_univ.mpr hf
  exact contDiffOn_univ.mp (h1.partialFst isOpen_univ)

private lemma contDiff_partialSnd_top {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialSnd f) := by
  have h1 : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 1) f univ := by
    simpa using contDiffOn_univ.mpr hf
  exact contDiffOn_univ.mp (h1.partialSnd isOpen_univ)

private lemma tsupport_homeomorph_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (f : Y → ℝ) : tsupport (fun x ↦ f (e x)) = e ⁻¹' tsupport f := by
  have hs : Function.support (fun x ↦ f (e x)) = e ⁻¹' Function.support f := rfl
  rw [tsupport, hs, ← e.preimage_closure, ← tsupport]

private lemma contDiff_transportDeriv_top (μ : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (transportDeriv μ f) :=
  (contDiff_partialSnd_top hf).sub (contDiff_const.mul (contDiff_partialFst_top hf))

private lemma tsupport_partialFst_subset_tw (f : ℝ × ℝ → ℝ) :
    tsupport (partialFst f) ⊆ tsupport f := by
  refine closure_minimal (fun p hp ↦ ?_) (isClosed_tsupport (f := f))
  by_contra hnot
  have hopen : IsOpen (tsupport f)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport (f := f))
  have hnhds : {x : ℝ | (x, p.2) ∈ (tsupport f)ᶜ} ∈ 𝓝 p.1 :=
    (hopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hnot
  have hev : (fun x : ℝ ↦ f (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
    eventually_of_mem hnhds fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hd : partialFst f p = 0 := by
    rw [partialFst_def, hev.deriv_eq]
    exact deriv_const p.1 (0 : ℝ)
  exact hp hd

private lemma tsupport_partialSnd_subset_tw (f : ℝ × ℝ → ℝ) :
    tsupport (partialSnd f) ⊆ tsupport f := by
  refine closure_minimal (fun p hp ↦ ?_) (isClosed_tsupport (f := f))
  by_contra hnot
  have hopen : IsOpen (tsupport f)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport (f := f))
  have hnhds : {y : ℝ | (p.1, y) ∈ (tsupport f)ᶜ} ∈ 𝓝 p.2 :=
    (hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hnot
  have hev : (fun y : ℝ ↦ f (p.1, y)) =ᶠ[𝓝 p.2] 0 :=
    eventually_of_mem hnhds fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hd : partialSnd f p = 0 := by
    rw [partialSnd_def, hev.deriv_eq]
    exact deriv_const p.2 (0 : ℝ)
  exact hp hd

private lemma tsupport_planarFourthOrderOp_subset_tw (a : Fin 5 → ℝ) (f : ℝ × ℝ → ℝ) :
    tsupport (planarFourthOrderOp a f) ⊆ tsupport f := by
  have h0 : tsupport (fun p ↦ a 0 * partialFst (partialFst (partialFst (partialFst f))) p) ⊆
      tsupport f :=
    (tsupport_mul_subset_right).trans
      ((tsupport_partialFst_subset_tw _).trans ((tsupport_partialFst_subset_tw _).trans
        ((tsupport_partialFst_subset_tw _).trans (tsupport_partialFst_subset_tw _))))
  have h1 : tsupport (fun p ↦ a 1 * partialFst (partialFst (partialFst (partialSnd f))) p) ⊆
      tsupport f :=
    (tsupport_mul_subset_right).trans
      ((tsupport_partialFst_subset_tw _).trans ((tsupport_partialFst_subset_tw _).trans
        ((tsupport_partialFst_subset_tw _).trans (tsupport_partialSnd_subset_tw _))))
  have h2 : tsupport (fun p ↦ a 2 * partialFst (partialFst (partialSnd (partialSnd f))) p) ⊆
      tsupport f :=
    (tsupport_mul_subset_right).trans
      ((tsupport_partialFst_subset_tw _).trans ((tsupport_partialFst_subset_tw _).trans
        ((tsupport_partialSnd_subset_tw _).trans (tsupport_partialSnd_subset_tw _))))
  have h3 : tsupport (fun p ↦ a 3 * partialFst (partialSnd (partialSnd (partialSnd f))) p) ⊆
      tsupport f :=
    (tsupport_mul_subset_right).trans
      ((tsupport_partialFst_subset_tw _).trans ((tsupport_partialSnd_subset_tw _).trans
        ((tsupport_partialSnd_subset_tw _).trans (tsupport_partialSnd_subset_tw _))))
  have h4 : tsupport (fun p ↦ a 4 * partialSnd (partialSnd (partialSnd (partialSnd f))) p) ⊆
      tsupport f :=
    (tsupport_mul_subset_right).trans
      ((tsupport_partialSnd_subset_tw _).trans ((tsupport_partialSnd_subset_tw _).trans
        ((tsupport_partialSnd_subset_tw _).trans (tsupport_partialSnd_subset_tw _))))
  have heq : planarFourthOrderOp a f =
      ((((fun p ↦ a 0 * partialFst (partialFst (partialFst (partialFst f))) p) +
        (fun p ↦ a 1 * partialFst (partialFst (partialFst (partialSnd f))) p)) +
        (fun p ↦ a 2 * partialFst (partialFst (partialSnd (partialSnd f))) p)) +
        (fun p ↦ a 3 * partialFst (partialSnd (partialSnd (partialSnd f))) p)) +
        (fun p ↦ a 4 * partialSnd (partialSnd (partialSnd (partialSnd f))) p) :=
    funext fun p ↦ planarFourthOrderOp_def a f p
  rw [heq]
  exact (tsupport_add _ _).trans (union_subset
    ((tsupport_add _ _).trans (union_subset
      ((tsupport_add _ _).trans (union_subset
        ((tsupport_add _ _).trans (union_subset h0 h1)) h2)) h3)) h4)

private lemma tsupport_transportDeriv_subset (μ : ℝ) {f : ℝ × ℝ → ℝ} :
    tsupport (transportDeriv μ f) ⊆ tsupport f := by
  have heq : transportDeriv μ f = fun p ↦ partialSnd f p + (-μ) * partialFst f p := by
    ext p
    rw [transportDeriv_def]
    ring
  rw [heq]
  exact (tsupport_add (partialSnd f) (fun p ↦ (-μ) * partialFst f p)).trans
    (union_subset (tsupport_partialSnd_subset_tw f)
      (tsupport_mul_subset_right.trans (tsupport_partialFst_subset_tw f)))

/-- Every bounded measurable traveling wave $u(x_1, x_2) = g(x_1 + \mu_m x_2)$ along a
characteristic inverse slope $\mu_m$ of `HyperbolicTrace.IsHyperbolicSymbol a μ` solves
$L u = 0$ weakly in `HyperbolicTrace.HasWeakFourthOrderOp a Ω u 0` on any bounded open domain
$\Omega \subseteq \mathbb{R}^2$. -/
theorem travelingWave_hasWeakFourthOrderOp {a : Fin 5 → ℝ} {μ : Fin 4 → ℝ}
    (h : IsHyperbolicSymbol a μ)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {g : ℝ → ℝ} (hg_meas : Measurable g) {C : ℝ} (hg_bdd : ∀ s : ℝ, |g s| ≤ C)
    (m : Fin 4) :
    HasWeakFourthOrderOp a Ω (fun x ↦ g (x 0 + μ m * x 1)) 0 := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ g (x 0 + μ m * x 1)
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (hg_meas.comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).add
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))).measurable
      ).aestronglyMeasurable
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  have hu_mem : MemLp u 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    MemLp.of_bound hu_meas C (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs, u] using hg_bdd _)
  refine ⟨hu_mem, MemLp.zero, fun v ↦ ?_⟩
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  let w : ℝ × ℝ → ℝ := fun p ↦ v (fromPlane p)
  have hw_cd : ContDiff ℝ ∞ w := v.contDiff.comp planeCLE.symm.contDiff
  have hw_supp : HasCompactSupport w :=
    v.hasCompactSupport.comp_homeomorph planeCLE.symm.toHomeomorph
  have hts_w : tsupport w =
      planeCLE.symm.toHomeomorph ⁻¹' tsupport (v : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    tsupport_homeomorph_comp planeCLE.symm.toHomeomorph (v : EuclideanSpace ℝ (Fin 2) → ℝ)
  have hset : ∫ x in Ω, u x * planarFourthOrderOp a w (toPlane x) ∂volume =
      ∫ x : EuclideanSpace ℝ (Fin 2), u x * planarFourthOrderOp a w (toPlane x) ∂volume := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ ?_
    have hxv : x ∉ tsupport (v : EuclideanSpace ℝ (Fin 2) → ℝ) :=
      fun hm ↦ hxΩ (v.tsupport_subset hm)
    have hxw : toPlane x ∉ tsupport w := by
      rw [hts_w]
      simpa only [mem_preimage, ContinuousLinearEquiv.coe_toHomeomorph,
        planeCLE_symm_apply, fromPlane_toPlane] using hxv
    have hxop : toPlane x ∉ tsupport (planarFourthOrderOp a w) :=
      fun hm ↦ hxw (tsupport_planarFourthOrderOp_subset_tw a w hm)
    rw [image_eq_zero_of_notMem_tsupport hxop, mul_zero]
  have hcomp : ∫ x : EuclideanSpace ℝ (Fin 2), u x * planarFourthOrderOp a w (toPlane x) ∂volume =
      ∫ p : ℝ × ℝ, g (p.1 + μ m * p.2) * planarFourthOrderOp a w p ∂volume := by
    have hc := measurePreserving_planeMeasurableEquiv.symm.integral_comp'
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ u x * planarFourthOrderOp a w (toPlane x))
    simpa [planeMeasurableEquiv_symm_apply, u] using hc.symm
  let σ : Equiv.Perm (Fin 4) := Equiv.swap m 0
  have hσ0 : σ 0 = m := Equiv.swap_apply_right m 0
  let ψ : ℝ × ℝ → ℝ := fun p ↦
    a 4 * transportDeriv (μ (σ 1))
      (transportDeriv (μ (σ 2)) (transportDeriv (μ (σ 3)) w)) p
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    contDiff_const.mul (contDiff_transportDeriv_top _
      (contDiff_transportDeriv_top _ (contDiff_transportDeriv_top _ hw_cd)))
  have hψ_tsupp : tsupport ψ ⊆ tsupport w :=
    (tsupport_mul_subset_right).trans
      ((tsupport_transportDeriv_subset _).trans
        ((tsupport_transportDeriv_subset _).trans (tsupport_transportDeriv_subset _)))
  have hψ_supp : HasCompactSupport ψ :=
    hw_supp.of_isClosed_subset (isClosed_tsupport (f := ψ)) hψ_tsupp
  have hop_eq : ∀ p : ℝ × ℝ, planarFourthOrderOp a w p = transportDeriv (μ m) ψ p := by
    intro p
    have hw4 : ContDiffOn ℝ 4 w univ :=
      (hw_cd.of_le (by simp)).contDiffOn
    rw [planarFourthOrderOp_eq_iterated_transport h isOpen_univ hw4 (mem_univ p),
      ← transportDeriv_four_perm isOpen_univ hw4 (mem_univ p) μ σ, hσ0]
    have hlin : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f →
        transportDeriv (μ m) (fun q ↦ a 4 * f q) p = a 4 * transportDeriv (μ m) f p := by
      intro f hf
      have hfd := (hf.contDiffAt (x := p)).differentiableAt one_ne_zero
      have hx : DifferentiableAt ℝ (fun x : ℝ ↦ f (x, p.2)) p.1 :=
        hfd.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))
      have hy : DifferentiableAt ℝ (fun y : ℝ ↦ f (p.1, y)) p.2 :=
        hfd.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)
      rw [transportDeriv_def, partialFst_def, partialSnd_def, transportDeriv_def,
        partialFst_def, partialSnd_def]
      change deriv (fun y : ℝ ↦ a 4 * f (p.1, y)) p.2 -
          μ m * deriv (fun x : ℝ ↦ a 4 * f (x, p.2)) p.1 =
        a 4 * (deriv (fun y : ℝ ↦ f (p.1, y)) p.2 - μ m * deriv (fun x : ℝ ↦ f (x, p.2)) p.1)
      rw [deriv_const_mul _ hy, deriv_const_mul _ hx]
      ring
    exact (hlin (transportDeriv (μ (σ 1))
      (transportDeriv (μ (σ 2)) (transportDeriv (μ (σ 3)) w)))
      ((contDiff_transportDeriv_top _ (contDiff_transportDeriv_top _
        (contDiff_transportDeriv_top _ hw_cd))).of_le (by simp))).symm
  let H : ℝ × ℝ → ℝ := fun q ↦ transportDeriv (μ m) ψ (q.1 - μ m * q.2, q.2)
  let shear : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun q ↦ (q.1 - μ m * q.2, q.2)
      invFun := fun p ↦ (p.1 + μ m * p.2, p.2)
      left_inv := fun q ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp
      continuous_toFun := (continuous_fst.sub (continuous_const.mul continuous_snd)).prodMk
        continuous_snd
      continuous_invFun := (continuous_fst.add (continuous_const.mul continuous_snd)).prodMk
        continuous_snd }
  have hDψ_cont : Continuous (transportDeriv (μ m) ψ) :=
    (contDiff_transportDeriv_top (μ m) hψ_cd).continuous
  have hDψ_supp : HasCompactSupport (transportDeriv (μ m) ψ) :=
    hψ_supp.of_isClosed_subset (isClosed_tsupport (f := transportDeriv (μ m) ψ))
      (tsupport_transportDeriv_subset (μ m))
  have hDψ_int : Integrable (transportDeriv (μ m) ψ) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hDψ_cont.integrable_of_hasCompactSupport hDψ_supp
  have hf_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ g (p.1 + μ m * p.2) * transportDeriv (μ m) ψ p) (volume.prod volume) :=
    ((hg_meas.comp (measurable_fst.add (measurable_const.mul measurable_snd))).mul
      hDψ_cont.measurable).aestronglyMeasurable
  have hf_int : Integrable
      (fun p : ℝ × ℝ ↦ g (p.1 + μ m * p.2) * transportDeriv (μ m) ψ p) (volume.prod volume) := by
    refine (hDψ_int.norm.const_mul (max C 0)).mono' hf_meas (ae_of_all _ fun p ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hg_bdd _).trans (le_max_left C 0)) (abs_nonneg _)
  have hH_cont : Continuous H := hDψ_cont.comp shear.continuous
  have hH_supp : HasCompactSupport H := hDψ_supp.comp_homeomorph shear
  have hH_int : Integrable H (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hH_cont.integrable_of_hasCompactSupport hH_supp
  have hgH_meas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ g q.1 * H q) (volume.prod volume) :=
    ((hg_meas.comp measurable_fst).mul hH_cont.measurable).aestronglyMeasurable
  have hgH_int : Integrable (fun q : ℝ × ℝ ↦ g q.1 * H q) (volume.prod volume) := by
    refine (hH_int.norm.const_mul (max C 0)).mono' hgH_meas (ae_of_all _ fun q ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hg_bdd q.1).trans (le_max_left C 0)) (abs_nonneg _)
  obtain ⟨R, hR⟩ := hψ_supp.isCompact.isBounded.subset_ball (0 : ℝ × ℝ)
  have hψ_out : ∀ p : ℝ × ℝ, R ≤ ‖p‖ → ψ p = 0 := fun p hp ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦
      not_lt_of_ge hp (by simpa [Metric.mem_ball, dist_zero_right] using hR hm)
  have hH_out : ∀ s t : ℝ, R + 1 ≤ |t| → H (s, t) = 0 := by
    intro s t ht
    have hev : transportDeriv (μ m) ψ =ᶠ[𝓝 (s - μ m * t, t)] 0 := by
      have hopen : IsOpen {p : ℝ × ℝ | R < ‖p‖} := isOpen_lt continuous_const continuous_norm
      have hmem : (s - μ m * t, t) ∈ {p : ℝ × ℝ | R < ‖p‖} := by
        have hle : |t| ≤ ‖(s - μ m * t, t)‖ :=
          (Real.norm_eq_abs t).symm ▸ norm_snd_le (s - μ m * t, t)
        exact lt_of_lt_of_le (by linarith [ht]) hle
      filter_upwards [hopen.mem_nhds hmem] with p hp
      have hpeq : ψ =ᶠ[𝓝 p] 0 := by
        filter_upwards [hopen.mem_nhds hp] with q hq
        exact hψ_out q hq.le
      have hF : partialFst ψ p = 0 := by
        have hp' : R < ‖p‖ := hp
        have hopen1 : IsOpen {x : ℝ | R < ‖(x, p.2)‖} :=
          isOpen_lt continuous_const (continuous_norm.comp (continuous_id.prodMk continuous_const))
        have hev1 : (fun x : ℝ ↦ ψ (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
          eventually_of_mem (hopen1.mem_nhds hp') fun x hx ↦ hψ_out (x, p.2) (le_of_lt hx)
        rw [partialFst_def, hev1.deriv_eq]
        exact deriv_const p.1 (0 : ℝ)
      have hS : partialSnd ψ p = 0 := by
        have hp' : R < ‖p‖ := hp
        have hopen2 : IsOpen {y : ℝ | R < ‖(p.1, y)‖} :=
          isOpen_lt continuous_const (continuous_norm.comp (continuous_const.prodMk continuous_id))
        have hev2 : (fun y : ℝ ↦ ψ (p.1, y)) =ᶠ[𝓝 p.2] 0 :=
          eventually_of_mem (hopen2.mem_nhds hp') fun y hy ↦ hψ_out (p.1, y) (le_of_lt hy)
        rw [partialSnd_def, hev2.deriv_eq]
        exact deriv_const p.2 (0 : ℝ)
      rw [transportDeriv_def, hS, hF, Pi.zero_apply]
      ring
    exact hev.self_of_nhds
  rw [hset, hcomp]
  simp_rw [hop_eq]
  rw [Measure.volume_eq_prod, integral_prod_symm _ hf_int]
  have hshift : ∀ t : ℝ,
      (∫ x : ℝ, g (x + μ m * t) * transportDeriv (μ m) ψ (x, t)) =
        ∫ s : ℝ, g s * H (s, t) := by
    intro t
    have htr := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun s : ℝ ↦ g s * transportDeriv (μ m) ψ (s - μ m * t, t)) (μ m * t)
    dsimp only [H]
    simpa [add_sub_cancel_right] using htr
  simp_rw [hshift, ← integral_prod_symm _ hgH_int, integral_prod _ hgH_int]
  refine integral_eq_zero_of_ae (ae_of_all _ fun s ↦ ?_)
  simp only [Pi.zero_apply]
  rw [integral_const_mul]
  have hint_t : ∫ t : ℝ, H (s, t) = 0 := by
    set T : ℝ := max R 0 + 2
    have hTpos : 0 < T := by positivity
    have hsupp_t : Function.support (fun t : ℝ ↦ H (s, t)) ⊆ Icc (-T) T := by
      intro t ht
      by_contra hnot
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      have habs : R + 1 ≤ |t| := by
        rcases hnot with hlt | hgt
        · rw [abs_of_neg (by linarith [le_max_right R 0])]
          linarith [le_max_left R 0]
        · rw [abs_of_pos (by linarith [le_max_right R 0])]
          linarith [le_max_left R 0]
      exact ht (hH_out s t habs)
    have hsub_eq : ∫ t in (-T)..T, H (s, t) = ∫ t : ℝ, H (s, t) := by
      rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
        by_contra fun hne ↦ ht (hsupp_t hne)
    rw [← hsub_eq]
    have hderiv : ∀ t ∈ uIcc (-T) T,
        HasDerivAt (fun τ : ℝ ↦ ψ (s - μ m * τ, τ)) (H (s, t)) t := by
      intro t _
      have hψ_diff := ((hψ_cd.of_le (by simp)).contDiffAt
        (x := (s - μ m * t, t))).differentiableAt one_ne_zero
      have hcurve : HasDerivAt (fun τ : ℝ ↦ (s - μ m * τ, τ)) (-μ m, 1) t := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ s - μ m * τ) (0 - μ m * 1) t :=
          (hasDerivAt_const t s).sub ((hasDerivAt_id t).const_mul (μ m))
        have h1' : HasDerivAt (fun τ : ℝ ↦ s - μ m * τ) (-μ m) t := by
          convert h1 using 1
          ring
        exact h1'.prodMk (hasDerivAt_id t)
      have hcomp_d := HasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ ↦ (s - μ m * τ, τ))
        t hψ_diff.hasFDerivAt hcurve
      have heq_d : (fderiv ℝ ψ (s - μ m * t, t)) (-μ m, 1) = H (s, t) := by
        have hf1 : fderiv ℝ ψ (s - μ m * t, t) (1, 0) = partialFst ψ (s - μ m * t, t) :=
          hψ_diff.hasFDerivAt.partialFst_eq.symm
        have hf2 : fderiv ℝ ψ (s - μ m * t, t) (0, 1) = partialSnd ψ (s - μ m * t, t) :=
          hψ_diff.hasFDerivAt.partialSnd_eq.symm
        have hdec : (-μ m, (1 : ℝ)) = (-μ m) • ((1 : ℝ), (0 : ℝ)) + (0, 1) := by
          ext <;> simp
        rw [hdec, map_add, map_smul, hf1, hf2, smul_eq_mul]
        dsimp [H]
        rw [transportDeriv_def]
        ring
      rwa [heq_d] at hcomp_d
    have hcont_t : IntervalIntegrable (fun t : ℝ ↦ H (s, t)) volume (-T) T :=
      (hH_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-T) T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_t]
    have hR1 : R ≤ ‖(s - μ m * T, T)‖ := by
      have h1 : |T| ≤ ‖(s - μ m * T, T)‖ := by
        simp [Real.norm_eq_abs]
      rw [abs_of_pos hTpos] at h1
      linarith [le_max_left R 0]
    have hR2 : R ≤ ‖(s - μ m * (-T), -T)‖ := by
      have h1 : |-T| ≤ ‖(s - μ m * (-T), -T)‖ := by
        simp [Real.norm_eq_abs]
      rw [abs_neg, abs_of_pos hTpos] at h1
      linarith [le_max_left R 0]
    rw [hψ_out _ hR1, hψ_out _ hR2, sub_zero]
  rw [hint_t, mul_zero]

/-- Discontinuous characteristic step traveling wave
$u(x_1, x_2) = \mathbf{1}_{(c, \infty)}(x_1 + \mu_m x_2)$ with $c = \frac{1 + \mu_m}{2}$
passing through the center $(\frac{1}{2}, \frac{1}{2})$ of the unit square $(0, 1)^2$. -/
def stepTravelingWave (μ : Fin 4 → ℝ) (m : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if (1 + μ m) / 2 < x 0 + μ m * x 1 then 1 else 0

/-- Definitional unfolding of `HyperbolicTrace.stepTravelingWave`. -/
theorem stepTravelingWave_def (μ : Fin 4 → ℝ) (m : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    stepTravelingWave μ m x = if (1 + μ m) / 2 < x 0 + μ m * x 1 then 1 else 0 :=
  rfl

/-- For every strictly hyperbolic operator `HyperbolicTrace.IsHyperbolicSymbol a μ`, the step
traveling wave `HyperbolicTrace.stepTravelingWave μ m` lies in the maximal domain
$D(L_{\max})$ on `HyperbolicTrace.unitSquareOpens` with $L u = 0$. -/
theorem stepTravelingWave_inMaximalFourthOrderDomain {a : Fin 5 → ℝ} {μ : Fin 4 → ℝ}
    (h : IsHyperbolicSymbol a μ) (m : Fin 4) :
    InMaximalFourthOrderDomain a unitSquareOpens (stepTravelingWave μ m) := by
  let g : ℝ → ℝ := fun s ↦ if (1 + μ m) / 2 < s then 1 else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const
  have hg_bdd : ∀ s : ℝ, |g s| ≤ 1 := fun s ↦ by
    dsimp [g]
    split_ifs <;> norm_num
  exact ⟨0, travelingWave_hasWeakFourthOrderOp h isBounded_unitSquareOpens hg_meas hg_bdd m⟩

/-- The step traveling wave `HyperbolicTrace.stepTravelingWave μ m` does not belong to the
first-order Sobolev space $H^1((0, 1)^2) = \mathrm{TauCeti.W1p}\,\mathrm{volume}\,
\mathrm{unitSquareOpens}\,2$. -/
theorem stepTravelingWave_not_mem_W1p (μ : Fin 4 → ℝ) (m : Fin 4) :
    ¬ ∃ w : TauCeti.W1p volume unitSquareOpens 2,
      (TauCeti.W1p.value w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict unitSquareOpens]
        stepTravelingWave μ m := by
  rintro ⟨w, hw_ae⟩
  set c : ℝ := (1 + μ m) / 2
  set δ : ℝ := 1 / (8 * (1 + |μ m|))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 8 := by
    have h1 : 1 ≤ 1 + |μ m| := le_add_of_nonneg_right (abs_nonneg _)
    have h8 : (8 : ℝ) ≤ 8 * (1 + |μ m|) := by linarith
    exact one_div_le_one_div_of_le (by norm_num) h8
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb_cd : ContDiff ℝ ∞ b := b.contDiff
  have hb_diff : ∀ t : ℝ, DifferentiableAt ℝ b t := fun t ↦
    (hb_cd.contDiffAt (x := t)).differentiableAt (by simp)
  have hb_zero : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hb_out : ∀ t : ℝ, 1 ≤ |t| → b t = 0 := by
    intro t ht
    by_contra hne
    have hmem : t ∈ Function.support b := hne
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
    linarith
  have hb_int_pos : 0 < ∫ u : ℝ, b u := by
    have hcont_b : Continuous b := hb_cd.continuous
    have hsupp_b : HasCompactSupport b := b.hasCompactSupport
    have hint_b : Integrable b volume := hcont_b.integrable_of_hasCompactSupport hsupp_b
    have hsub_b : Function.support b ⊆ Icc (-1 : ℝ) 1 := by
      intro t ht
      rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
      exact ⟨ht.1.le, ht.2.le⟩
    have heq_Icc : ∫ u : ℝ, b u = ∫ u in Icc (-1 : ℝ) 1, b u :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦
        by_contra fun hne ↦ hu (hsub_b hne)).symm
    have hle_Icc : ∫ u in Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ) ≤ ∫ u in Icc (-1 : ℝ) 1, b u := by
      have hsub_half : Icc (-1 / 2 : ℝ) (1 / 2) ⊆ Icc (-1 : ℝ) 1 :=
        fun u ⟨hu1, hu2⟩ ↦ ⟨by linarith, by linarith⟩
      calc ∫ u in Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ)
          = ∫ u in Icc (-1 / 2 : ℝ) (1 / 2), b u := by
            refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
            exact (b.one_of_mem_closedBall (by
              rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
              exact ⟨by dsimp [b]; linarith [hu.1], by dsimp [b]; linarith [hu.2]⟩)).symm
        _ ≤ ∫ u in Icc (-1 : ℝ) 1, b u :=
            setIntegral_mono_set hint_b.integrableOn (ae_of_all _ fun u ↦ b.nonneg)
              (Eventually.of_forall hsub_half)
    have hone_pos : (0 : ℝ) < ∫ u in Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    linarith
  let e₀ : EuclideanSpace ℝ (Fin 2) := fromPlane (1, 0)
  let φ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n x ↦
    b ((n + 1 : ℝ) / δ * (x 0 + μ m * x 1 - c)) * b ((x 1 - 1 / 2) / δ)
  have hφ_cd : ∀ n : ℕ, ContDiff ℝ ∞ (φ n) := by
    intro n
    let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
    let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
    have h1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (n + 1 : ℝ) / δ * (x 0 + μ m * x 1 - c)) :=
      contDiff_const.mul ((π₀.contDiff.add (contDiff_const.mul π₁.contDiff)).sub contDiff_const)
    have h2 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 - 1 / 2) / δ) :=
      (π₁.contDiff.sub contDiff_const).div_const δ
    exact (hb_cd.comp h1).mul (hb_cd.comp h2)
  let center : EuclideanSpace ℝ (Fin 2) := fromPlane (1 / 2, 1 / 2)
  have hball_sub : Metric.closedBall center (1 / 4) ⊆
      (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq] at hx
    have h0_le : |x 0 - 1 / 2| ≤ 1 / 4 := by
      have hsq : (x 0 - 1 / 2) ^ 2 ≤ (1 / 4) ^ 2 := by
        calc (x 0 - 1 / 2) ^ 2
            = ‖x 0 - center 0‖ ^ 2 := by simp [center, Real.norm_eq_abs, sq_abs]
          _ ≤ ‖x 0 - center 0‖ ^ 2 + ‖x 1 - center 1‖ ^ 2 :=
              le_add_of_nonneg_right (sq_nonneg _)
          _ = ∑ i : Fin 2, ‖x i - center i‖ ^ 2 :=
              (Fin.sum_univ_two fun i : Fin 2 ↦ ‖x i - center i‖ ^ 2).symm
          _ = (√(∑ i : Fin 2, ‖x i - center i‖ ^ 2)) ^ 2 :=
              (Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).symm
          _ ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))
    have h1_le : |x 1 - 1 / 2| ≤ 1 / 4 := by
      have hsq : (x 1 - 1 / 2) ^ 2 ≤ (1 / 4) ^ 2 := by
        calc (x 1 - 1 / 2) ^ 2
            = ‖x 1 - center 1‖ ^ 2 := by simp [center, Real.norm_eq_abs, sq_abs]
          _ ≤ ‖x 0 - center 0‖ ^ 2 + ‖x 1 - center 1‖ ^ 2 :=
              le_add_of_nonneg_left (sq_nonneg _)
          _ = ∑ i : Fin 2, ‖x i - center i‖ ^ 2 :=
              (Fin.sum_univ_two fun i : Fin 2 ↦ ‖x i - center i‖ ^ 2).symm
          _ = (√(∑ i : Fin 2, ‖x i - center i‖ ^ 2)) ^ 2 :=
              (Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).symm
          _ ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))
    rw [abs_le] at h0_le h1_le
    rw [SetLike.mem_coe, mem_unitSquareOpens_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hφ_tsupp : ∀ n : ℕ, tsupport (φ n) ⊆ Metric.closedBall center (1 / 4) := by
    intro n
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    have hne1 : b ((n + 1 : ℝ) / δ * (x 0 + μ m * x 1 - c)) ≠ 0 := left_ne_zero_of_mul hx
    have hne2 : b ((x 1 - 1 / 2) / δ) ≠ 0 := right_ne_zero_of_mul hx
    have hlt1 : |(n + 1 : ℝ) / δ * (x 0 + μ m * x 1 - c)| < 1 := by
      have hm : (n + 1 : ℝ) / δ * (x 0 + μ m * x 1 - c) ∈ Function.support b := hne1
      rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hm
      exact hm
    have hlt2 : |(x 1 - 1 / 2) / δ| < 1 := by
      have hm : (x 1 - 1 / 2) / δ ∈ Function.support b := hne2
      rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hm
      exact hm
    have hx1 : |x 1 - 1 / 2| < δ := by
      rw [abs_div, abs_of_pos hδ_pos, div_lt_one hδ_pos] at hlt2
      exact hlt2
    have hxs : |x 0 + μ m * x 1 - c| < δ := by
      have hk_pos : (0 : ℝ) < (n + 1 : ℝ) / δ := by positivity
      rw [abs_mul, abs_of_pos hk_pos] at hlt1
      have h1le : (1 : ℝ) ≤ n + 1 := by linarith
      calc |x 0 + μ m * x 1 - c|
          ≤ (n + 1 : ℝ) * |x 0 + μ m * x 1 - c| :=
            le_mul_of_one_le_left (abs_nonneg _) h1le
        _ = δ * ((n + 1 : ℝ) / δ * |x 0 + μ m * x 1 - c|) := by field_simp
        _ < δ * 1 := mul_lt_mul_of_pos_left hlt1 hδ_pos
        _ = δ := mul_one δ
    have hx0 : |x 0 - 1 / 2| < 1 / 8 := by
      have hdecomp : x 0 - 1 / 2 = (x 0 + μ m * x 1 - c) - μ m * (x 1 - 1 / 2) := by
        dsimp [c]
        ring
      rw [hdecomp]
      calc |(x 0 + μ m * x 1 - c) - μ m * (x 1 - 1 / 2)|
          ≤ |x 0 + μ m * x 1 - c| + |μ m * (x 1 - 1 / 2)| := abs_sub _ _
        _ = |x 0 + μ m * x 1 - c| + |μ m| * |x 1 - 1 / 2| := by rw [abs_mul]
        _ < δ + |μ m| * δ := by
            linarith [mul_le_mul_of_nonneg_left hx1.le (abs_nonneg (μ m))]
        _ = (1 + |μ m|) * δ := by ring
        _ = 1 / 8 := by
            dsimp [δ]
            have hne : (1 + |μ m|) ≠ 0 := by positivity
            field_simp
    have hx1_lt : |x 1 - 1 / 2| < 1 / 8 := hx1.trans_le hδ_le
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq]
    have hsq0 : ‖x 0 - center 0‖ ^ 2 < 1 / 64 := by
      calc ‖x 0 - center 0‖ ^ 2
          = |x 0 - 1 / 2| ^ 2 := by simp [center, Real.norm_eq_abs]
        _ < (1 / 8 : ℝ) ^ 2 := pow_lt_pow_left₀ hx0 (abs_nonneg _) (by norm_num)
        _ = 1 / 64 := by norm_num
    have hsq1 : ‖x 1 - center 1‖ ^ 2 < 1 / 64 := by
      calc ‖x 1 - center 1‖ ^ 2
          = |x 1 - 1 / 2| ^ 2 := by simp [center, Real.norm_eq_abs]
        _ < (1 / 8 : ℝ) ^ 2 := pow_lt_pow_left₀ hx1_lt (abs_nonneg _) (by norm_num)
        _ = 1 / 64 := by norm_num
    have hsum : ∑ i : Fin 2, ‖x i - center i‖ ^ 2 < 1 / 16 := by
      rw [Fin.sum_univ_two]
      linarith
    have hsqrt_lt : √(∑ i : Fin 2, ‖x i - center i‖ ^ 2) < 1 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    exact hsqrt_lt.le
  have hφ_supp : ∀ n : ℕ, HasCompactSupport (φ n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall center (1 / 4))
      (subset_closure.trans (hφ_tsupp n))
  let Φ : ℕ → 𝓓(unitSquareOpens, ℝ) := fun n ↦
    ⟨φ n, hφ_cd n, hφ_supp n, (hφ_tsupp n).trans hball_sub⟩
  have hweak_all : ∀ n : ℕ,
      ∫ x in unitSquareOpens,
        lineDeriv ℝ (φ n) x e₀ * stepTravelingWave μ m x ∂volume =
      - ∫ x in unitSquareOpens, φ n x * ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ ∂volume := by
    intro n
    have hw_deriv := TauCeti.W1p.hasWeakFDerivOn w
    have hline := hw_deriv.hasWeakLineDerivOn e₀
    have hcongr1 : ∫ x in unitSquareOpens,
        lineDeriv ℝ (φ n) x e₀ * TauCeti.W1p.value w x ∂volume =
        ∫ x in unitSquareOpens, lineDeriv ℝ (φ n) x e₀ * stepTravelingWave μ m x ∂volume := by
      refine setIntegral_congr_ae unitSquareOpens.isOpen.measurableSet ?_
      filter_upwards [ae_imp_of_ae_restrict hw_ae] with x hx hmem
      rw [hx hmem]
    have hspec := hline.integral_lineDeriv_smul_eq_neg_integral_smul (Φ n)
    simp only [smul_eq_mul, innerSL_apply_apply, real_inner_comm] at hspec
    have hlhs_set :
        ∫ x in unitSquareOpens, lineDeriv ℝ (φ n) x e₀ * TauCeti.W1p.value w x ∂volume =
          ∫ x, lineDeriv ℝ ((Φ n : 𝓓(unitSquareOpens, ℝ)) :
            EuclideanSpace ℝ (Fin 2) → ℝ) x e₀ *
            (TauCeti.W1p.value w : EuclideanSpace ℝ (Fin 2) → ℝ) x ∂volume := by
      have h1 := TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume)
        (w := (TauCeti.W1p.value w : EuclideanSpace ℝ (Fin 2) → ℝ)) (Φ n) e₀
      simp only [smul_eq_mul] at h1
      exact h1
    have hrhs_set :
        ∫ x in unitSquareOpens, φ n x * ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ ∂volume =
          ∫ x, ((Φ n : 𝓓(unitSquareOpens, ℝ)) : EuclideanSpace ℝ (Fin 2) → ℝ) x *
            ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ ∂volume := by
      have h2 := TauCeti.setIntegral_smul_eq_integral_smul (μ := volume)
        (w := fun x ↦ ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ) (Φ n)
      simp only [smul_eq_mul] at h2
      exact h2
    rw [← hcongr1, hlhs_set, hrhs_set]
    exact hspec
  have hderiv_φ : ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin 2),
      lineDeriv ℝ (φ n) x e₀ =
        ((n + 1 : ℝ) / δ) * deriv b ((n + 1 : ℝ) / δ * (x 0 + μ m * x 1 - c)) *
          b ((x 1 - 1 / 2) / δ) := by
    intro n x
    let bfun : ℝ → ℝ := b
    let k : ℝ := (n + 1 : ℝ) / δ
    let y₀ : ℝ := k * (x 0 + μ m * x 1 - c)
    have hlin : HasDerivAt (fun t : ℝ ↦ k * ((x + t • e₀) 0 + μ m * (x + t • e₀) 1 - c)) k 0 := by
      have heq_t : (fun t : ℝ ↦ k * ((x + t • e₀) 0 + μ m * (x + t • e₀) 1 - c)) =
          fun t : ℝ ↦ y₀ + k * t := by
        ext t
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀, fromPlane_zero_coord,
          fromPlane_one_coord, mul_one, mul_zero, add_zero, y₀]
        ring
      rw [heq_t]
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul k |>.const_add y₀
    have hcomp_b :
        HasDerivAt (fun t : ℝ ↦ bfun (k * ((x + t • e₀) 0 + μ m * (x + t • e₀) 1 - c)))
          (deriv bfun y₀ * k) 0 := by
      have h0 : k * ((x + (0 : ℝ) • e₀) 0 + μ m * (x + (0 : ℝ) • e₀) 1 - c) = y₀ := by
        simp [y₀]
      have hd : HasDerivAt bfun (deriv bfun y₀)
          (k * ((x + (0 : ℝ) • e₀) 0 + μ m * (x + (0 : ℝ) • e₀) 1 - c)) :=
        h0.symm ▸ (hb_diff y₀).hasDerivAt
      have hcomp' := HasDerivAt.comp (0 : ℝ) hd hlin
      exact hcomp'
    have hmul_b : HasDerivAt (fun t : ℝ ↦ φ n (x + t • e₀))
        ((deriv b y₀ * k) * b ((x 1 - 1 / 2) / δ)) 0 := by
      have heq_φ : (fun t : ℝ ↦ φ n (x + t • e₀)) =
          fun t : ℝ ↦ bfun (k * ((x + t • e₀) 0 + μ m * (x + t • e₀) 1 - c)) *
            b ((x 1 - 1 / 2) / δ) := by
        ext t
        simp [φ, k, e₀, bfun]
      rw [heq_φ]
      exact hcomp_b.mul_const (b ((x 1 - 1 / 2) / δ))
    have hld : lineDeriv ℝ (φ n) x e₀ = deriv (fun t : ℝ ↦ φ n (x + t • e₀)) 0 := rfl
    rw [hld, hmul_b.deriv]
    ring
  have hlhs_val : ∀ n : ℕ,
      ∫ x in unitSquareOpens, lineDeriv ℝ (φ n) x e₀ * stepTravelingWave μ m x ∂volume =
        -(δ * ∫ u : ℝ, b u) := by
    intro n
    have hzero_out : ∀ x : EuclideanSpace ℝ (Fin 2),
        x ∉ Metric.closedBall center (1 / 4) → lineDeriv ℝ (φ n) x e₀ = 0 := by
      intro x hx_ball
      have hxts : x ∉ tsupport (φ n) := fun hm ↦ hx_ball (hφ_tsupp n hm)
      have hopen : IsOpen (tsupport (φ n))ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport _)
      have hev : (fun t : ℝ ↦ φ n (x + t • e₀)) =ᶠ[𝓝 0] 0 := by
        have hcont_t : Continuous (fun t : ℝ ↦ x + t • e₀) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hnhds : {t : ℝ | x + t • e₀ ∈ (tsupport (φ n))ᶜ} ∈ 𝓝 (0 : ℝ) :=
          (hopen.preimage hcont_t).mem_nhds (by simpa using hxts)
        exact eventually_of_mem hnhds fun t ht ↦ image_eq_zero_of_notMem_tsupport ht
      have hld : lineDeriv ℝ (φ n) x e₀ = deriv (fun t : ℝ ↦ φ n (x + t • e₀)) 0 := rfl
      rw [hld, hev.deriv_eq]
      exact deriv_const (0 : ℝ) (0 : ℝ)
    have hset : ∫ x in unitSquareOpens,
        lineDeriv ℝ (φ n) x e₀ * stepTravelingWave μ m x ∂volume =
        ∫ x : EuclideanSpace ℝ (Fin 2),
          lineDeriv ℝ (φ n) x e₀ * stepTravelingWave μ m x ∂volume := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ ?_
      rw [hzero_out x fun hm ↦ hxΩ (hball_sub hm), zero_mul]
    rw [hset]
    have hcomp := measurePreserving_planeMeasurableEquiv.symm.integral_comp'
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ lineDeriv ℝ (φ n) x e₀ * stepTravelingWave μ m x)
    rw [← hcomp]
    change ∫ p : ℝ × ℝ, lineDeriv ℝ (φ n) (planeMeasurableEquiv.symm p) e₀ *
        stepTravelingWave μ m (planeMeasurableEquiv.symm p) ∂(volume.prod volume) =
      -(δ * ∫ u : ℝ, b u)
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦
        lineDeriv ℝ (φ n) (planeMeasurableEquiv.symm p) e₀ *
          stepTravelingWave μ m (planeMeasurableEquiv.symm p)) (volume.prod volume) := by
      let F : ℝ × ℝ → ℝ := fun p ↦ lineDeriv ℝ (φ n) (planeMeasurableEquiv.symm p) e₀
      have hF_eq : F = fun p : ℝ × ℝ ↦
          ((n + 1 : ℝ) / δ) * deriv b ((n + 1 : ℝ) / δ * (p.1 + μ m * p.2 - c)) *
            b ((p.2 - 1 / 2) / δ) := by
        ext p
        simp [F, hderiv_φ]
      have hF_cont : Continuous F := by
        rw [hF_eq]
        exact (continuous_const.mul ((hb_cd.continuous_deriv (by simp)).comp
          (continuous_const.mul ((continuous_fst.add (continuous_const.mul continuous_snd)).sub
            continuous_const)))).mul
          (hb_cd.continuous.comp ((continuous_snd.sub continuous_const).div_const δ))
      have hF_supp : HasCompactSupport F := by
        have hK : IsCompact (planeCLE.symm.toHomeomorph ⁻¹' Metric.closedBall center (1 / 4)) :=
          planeCLE.symm.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall center (1 / 4))
        refine HasCompactSupport.of_support_subset_isCompact hK fun p hp ↦ ?_
        by_contra hpK
        exact hp (hzero_out _ hpK)
      have hG_meas : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ stepTravelingWave μ m (planeMeasurableEquiv.symm p))
          (volume.prod volume) := by
        have hm : Measurable (fun p : ℝ × ℝ ↦
            if (1 + μ m) / 2 < p.1 + μ m * p.2 then (1 : ℝ) else 0) :=
          Measurable.ite (measurableSet_lt measurable_const
            (continuous_fst.add (continuous_const.mul continuous_snd)).measurable)
            measurable_const measurable_const
        simpa [stepTravelingWave_def] using hm.aestronglyMeasurable
      have hG_bdd : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
          ‖stepTravelingWave μ m (planeMeasurableEquiv.symm p)‖ ≤ (1 : ℝ) :=
        ae_of_all _ fun p ↦ by
          by_cases hc : (1 + μ m) / 2 < p.1 + μ m * p.2
          · simp [stepTravelingWave_def, hc]
          · simp [stepTravelingWave_def, hc]
      simpa only [mul_comm] using
        (hF_cont.integrable_of_hasCompactSupport hF_supp).bdd_mul hG_meas hG_bdd
    rw [integral_prod_symm _ hint_prod]
    let k : ℝ := (n + 1 : ℝ) / δ
    have hk_pos : 0 < k := by positivity
    have hinner_x : ∀ y : ℝ,
        (∫ x : ℝ, lineDeriv ℝ (φ n) (planeMeasurableEquiv.symm (x, y)) e₀ *
          stepTravelingWave μ m (planeMeasurableEquiv.symm (x, y))) =
        b ((y - 1 / 2) / δ) * (-1) := by
      intro y
      have heq_x : (fun x : ℝ ↦ lineDeriv ℝ (φ n) (planeMeasurableEquiv.symm (x, y)) e₀ *
          stepTravelingWave μ m (planeMeasurableEquiv.symm (x, y))) =
          fun x : ℝ ↦ b ((y - 1 / 2) / δ) *
            (k * deriv b (k * (x + μ m * y - c)) * (if c < x + μ m * y then 1 else 0)) := by
        ext x
        simp only [planeMeasurableEquiv_symm_apply, hderiv_φ, fromPlane_zero_coord,
          fromPlane_one_coord, stepTravelingWave_def, c, k]
        ring_nf
      rw [heq_x, integral_const_mul]
      congr 1
      have htr := integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun s : ℝ ↦ k * deriv b (k * s) * (if 0 < s then 1 else 0)) (μ m * y - c)
      have heq_tr : (fun s : ℝ ↦ k * deriv b (k * (s + (μ m * y - c))) *
          (if 0 < s + (μ m * y - c) then 1 else 0)) =
          fun x : ℝ ↦ k * deriv b (k * (x + μ m * y - c)) *
            (if c < x + μ m * y then 1 else 0) := by
        ext x
        have hlt_iff : (0 < x + (μ m * y - c)) ↔ (c < x + μ m * y) := by
          constructor <;> intro h <;> linarith
        simp only [hlt_iff]
        ring_nf
      rw [heq_tr] at htr
      rw [htr]
      have hsupp_s : Function.support
          (fun s : ℝ ↦ k * deriv b (k * s) * (if 0 < s then 1 else 0)) ⊆ Icc (0 : ℝ) 1 := by
        intro s hs
        have hpos_s : 0 < s := by
          by_contra hle
          simp [hle] at hs
        have hle_1 : s ≤ 1 := by
          by_contra hgt
          push Not at hgt
          have hks_gt : 1 < k * s := by
            have hk_ge : (8 : ℝ) ≤ k := by
              have h1le : (1 : ℝ) ≤ n + 1 := by linarith
              calc (8 : ℝ) ≤ 1 / δ := by
                    dsimp [δ]
                    have h1 : 1 ≤ 1 + |μ m| := le_add_of_nonneg_right (abs_nonneg _)
                    field_simp
                    linarith
                _ ≤ (n + 1 : ℝ) / δ := div_le_div_of_nonneg_right h1le hδ_pos.le
            nlinarith
          have hev_b : b =ᶠ[𝓝 (k * s)] 0 := by
            have hopen : IsOpen {z : ℝ | 1 < z} := isOpen_lt continuous_const continuous_id
            exact eventually_of_mem (hopen.mem_nhds hks_gt) fun z hz ↦
              hb_out z (by rw [abs_of_pos (lt_trans zero_lt_one hz)]; exact hz.le)
          have hd0 : deriv b (k * s) = 0 := by
            rw [hev_b.deriv_eq]
            exact deriv_const (k * s) (0 : ℝ)
          simp [hd0] at hs
        exact ⟨hpos_s.le, hle_1⟩
      have hset_s : (∫ s : ℝ, k * deriv b (k * s) * (if 0 < s then 1 else 0)) =
          ∫ s in (0 : ℝ)..1, k * deriv b (k * s) := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        have h1 : ∫ s in Ioc (0 : ℝ) 1, k * deriv b (k * s) * (if 0 < s then 1 else 0) =
            ∫ s : ℝ, k * deriv b (k * s) * (if 0 < s then 1 else 0) := by
          rw [← integral_Icc_eq_integral_Ioc]
          exact setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦
            by_contra fun hne ↦ hs (hsupp_s hne)
        rw [← h1]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp [hs.1]
      rw [hset_s]
      have hderiv_s : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun τ : ℝ ↦ b (k * τ)) (k * deriv b (k * s)) s := by
        intro s _
        have hd := (hb_diff (k * s)).hasDerivAt.comp s ((hasDerivAt_id s).const_mul k)
        simpa [Function.comp_def, mul_comm, mul_one] using hd
      have hint_s : IntervalIntegrable (fun s : ℝ ↦ k * deriv b (k * s)) volume 0 1 :=
        (continuous_const.mul ((hb_cd.continuous_deriv (by simp)).comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s hint_s, mul_zero,
        hb_zero, mul_one,
        hb_out k (by
          have hk_ge : (8 : ℝ) ≤ k := by
            have h1le : (1 : ℝ) ≤ n + 1 := by linarith
            calc (8 : ℝ) ≤ 1 / δ := by
                  dsimp [δ]
                  have h1 : 1 ≤ 1 + |μ m| := le_add_of_nonneg_right (abs_nonneg _)
                  field_simp
                  linarith
              _ ≤ (n + 1 : ℝ) / δ := div_le_div_of_nonneg_right h1le hδ_pos.le
          rw [abs_of_pos hk_pos]
          linarith), zero_sub]
    simp_rw [hinner_x, integral_mul_const]
    have hy_tr : ∫ y : ℝ, b ((y - 1 / 2) / δ) = δ * ∫ u : ℝ, b u := by
      have h1 : ∫ y : ℝ, b ((y - 1 / 2) / δ) = ∫ y : ℝ, b (δ⁻¹ * y) := by
        have hsub := integral_sub_right_eq_self (μ := volume) (fun y : ℝ ↦ b (y / δ)) (1 / 2 : ℝ)
        simpa only [div_eq_inv_mul] using hsub
      rw [h1, Measure.integral_comp_mul_left b δ⁻¹]
      simp only [abs_of_pos hδ_pos, inv_inv, smul_eq_mul]
    rw [hy_tr]
    ring
  have hnorm_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ ∫ x in unitSquareOpens, φ n x ^ 2 ∂volume) Filter.atTop (nhds 0) := by
    have hb2_cont : Continuous (fun u : ℝ ↦ b u ^ 2) := hb_cd.continuous.pow 2
    have hb2_supp : HasCompactSupport (fun u : ℝ ↦ b u ^ 2) := by
      simpa only [sq, Pi.mul_def] using b.hasCompactSupport.mul_right
    have hb2_int : Integrable (fun u : ℝ ↦ b u ^ 2) volume :=
      hb2_cont.integrable_of_hasCompactSupport hb2_supp
    set M : ℝ := 2 * δ ^ 2 * ∫ u : ℝ, b u ^ 2
    have hM_nonneg : 0 ≤ M := by
      have hint_nn : 0 ≤ ∫ u : ℝ, b u ^ 2 := integral_nonneg fun u ↦ sq_nonneg (b u)
      positivity
    have hbound : ∀ n : ℕ,
        ∫ x in unitSquareOpens, φ n x ^ 2 ∂volume ≤ M / (n + 1 : ℝ) := by
      intro n
      have hset : ∫ x in unitSquareOpens, φ n x ^ 2 ∂volume =
          ∫ x : EuclideanSpace ℝ (Fin 2), φ n x ^ 2 ∂volume := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ ?_
        have hxts : x ∉ tsupport (φ n) := fun hm ↦ hxΩ ((hφ_tsupp n).trans hball_sub hm)
        rw [image_eq_zero_of_notMem_tsupport hxts, sq, mul_zero]
      rw [hset]
      have hcomp := measurePreserving_planeMeasurableEquiv.symm.integral_comp'
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ φ n x ^ 2)
      rw [← hcomp]
      change ∫ p : ℝ × ℝ, φ n (planeMeasurableEquiv.symm p) ^ 2 ∂(volume.prod volume) ≤
        M / (n + 1 : ℝ)
      have hφ2_cont : Continuous (fun p : ℝ × ℝ ↦ φ n (planeMeasurableEquiv.symm p) ^ 2) :=
        ((hφ_cd n).continuous.comp planeCLE.symm.continuous).pow 2
      have hφ2_supp :
          HasCompactSupport (fun p : ℝ × ℝ ↦ φ n (planeMeasurableEquiv.symm p) ^ 2) := by
        have h1 : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 2) ↦ φ n x ^ 2) := by
          simpa only [sq, Pi.mul_def] using (hφ_supp n).mul_right
        exact h1.comp_homeomorph planeCLE.symm.toHomeomorph
      have hφ2_int : Integrable (fun p : ℝ × ℝ ↦ φ n (planeMeasurableEquiv.symm p) ^ 2)
          (volume.prod volume) :=
        hφ2_cont.integrable_of_hasCompactSupport hφ2_supp
      rw [integral_prod_symm _ hφ2_int]
      let k : ℝ := (n + 1 : ℝ) / δ
      have hk_pos : 0 < k := by positivity
      have hinner_sq : ∀ y : ℝ,
          (∫ x : ℝ, φ n (planeMeasurableEquiv.symm (x, y)) ^ 2) ≤
            b ((y - 1 / 2) / δ) ^ 2 * (2 / k) := by
        intro y
        have heq_sq : (fun x : ℝ ↦ φ n (planeMeasurableEquiv.symm (x, y)) ^ 2) =
            fun x : ℝ ↦ b ((y - 1 / 2) / δ) ^ 2 * b (k * (x + μ m * y - c)) ^ 2 := by
          ext x
          simp only [planeMeasurableEquiv_symm_apply, φ, fromPlane_zero_coord,
            fromPlane_one_coord, c, k]
          ring
        rw [heq_sq, integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have htr := integral_add_right_eq_self (μ := volume)
          (fun s : ℝ ↦ b (k * s) ^ 2) (μ m * y - c)
        have heq_tr : (fun s : ℝ ↦ b (k * (s + (μ m * y - c))) ^ 2) =
            fun x : ℝ ↦ b (k * (x + μ m * y - c)) ^ 2 := by
          ext x
          ring_nf
        rw [heq_tr] at htr
        rw [htr]
        have hsupp_sq : Function.support (fun s : ℝ ↦ b (k * s) ^ 2) ⊆
            Icc (-1 / k) (1 / k) := by
          intro s hs
          have hne : b (k * s) ≠ 0 := fun hz ↦ hs (by simp [hz])
          have hlt : |k * s| < 1 := by
            have hm : k * s ∈ Function.support b := hne
            rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hm
            exact hm
          rw [abs_mul, abs_of_pos hk_pos] at hlt
          rw [mem_Icc]
          constructor
          · rw [neg_div, neg_le, le_div_iff₀ hk_pos]
            nlinarith [neg_abs_le s]
          · rw [le_div_iff₀ hk_pos]
            nlinarith [le_abs_self s]
        have hset_sq : ∫ s : ℝ, b (k * s) ^ 2 = ∫ s in Icc (-1 / k) (1 / k), b (k * s) ^ 2 :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦
            by_contra fun hne ↦ hs (hsupp_sq hne)).symm
        rw [hset_sq]
        have hle1 : ∫ s in Icc (-1 / k) (1 / k), b (k * s) ^ 2 ≤
            ∫ s in Icc (-1 / k) (1 / k), (1 : ℝ) := by
          refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun s _ ↦ ?_
          · exact ((hb_cd.continuous.comp
              (continuous_const.mul continuous_id)).pow 2).continuousOn.integrableOn_Icc
          · exact integrableOn_const (by simp)
          · have h0b : 0 ≤ b (k * s) := b.nonneg
            have hb1 : b (k * s) ≤ 1 := b.le_one
            nlinarith
        have hone_eq : ∫ s in Icc (-1 / k) (1 / k), (1 : ℝ) = 2 / k := by
          rw [setIntegral_const, smul_eq_mul, mul_one,
            Real.volume_real_Icc_of_le (by
              rw [neg_div]
              have hpos : 0 < 1 / k := div_pos zero_lt_one hk_pos
              linarith)]
          ring
        exact hle1.trans_eq hone_eq
      have hint_sq_int : Integrable
          (fun y : ℝ ↦ ∫ x : ℝ, φ n (planeMeasurableEquiv.symm (x, y)) ^ 2) volume :=
        hφ2_int.integral_prod_right
      have hrhs_int : Integrable (fun y : ℝ ↦ b ((y - 1 / 2) / δ) ^ 2 * (2 / k)) volume := by
        have h1 : Integrable (fun y : ℝ ↦ b ((y - 1 / 2) / δ) ^ 2) volume := by
          have hc : Continuous (fun y : ℝ ↦ b ((y - 1 / 2) / δ) ^ 2) :=
            (hb_cd.continuous.comp ((continuous_id.sub continuous_const).div_const δ)).pow 2
          have hs : HasCompactSupport (fun y : ℝ ↦ b ((y - 1 / 2) / δ) ^ 2) := by
            have hsub : Function.support (fun y : ℝ ↦ b ((y - 1 / 2) / δ) ^ 2) ⊆
                Icc (1 / 2 - δ) (1 / 2 + δ) := by
              intro y hy
              have hne : b ((y - 1 / 2) / δ) ≠ 0 := by simpa using hy
              have hlt : |(y - 1 / 2) / δ| < 1 := by
                have hm : (y - 1 / 2) / δ ∈ Function.support b := hne
                rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hm
                exact hm
              rw [abs_div, abs_of_pos hδ_pos, div_lt_one hδ_pos, abs_lt] at hlt
              exact ⟨by linarith, by linarith⟩
            exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub
          exact hc.integrable_of_hasCompactSupport hs
        exact h1.mul_const (2 / k)
      calc (∫ y : ℝ, ∫ x : ℝ, φ n (planeMeasurableEquiv.symm (x, y)) ^ 2)
          ≤ ∫ y : ℝ, b ((y - 1 / 2) / δ) ^ 2 * (2 / k) :=
            integral_mono hint_sq_int hrhs_int hinner_sq
        _ = (∫ y : ℝ, b ((y - 1 / 2) / δ) ^ 2) * (2 / k) := integral_mul_const _ _
        _ = (δ * ∫ u : ℝ, b u ^ 2) * (2 / k) := by
            have h1 : ∫ y : ℝ, b ((y - 1 / 2) / δ) ^ 2 = ∫ y : ℝ, b (δ⁻¹ * y) ^ 2 := by
              have hsub := integral_sub_right_eq_self (μ := volume)
                (fun y : ℝ ↦ b (y / δ) ^ 2) (1 / 2 : ℝ)
              simpa only [div_eq_inv_mul] using hsub
            rw [h1, Measure.integral_comp_mul_left (fun u : ℝ ↦ b u ^ 2) δ⁻¹]
            simp only [abs_of_pos hδ_pos, inv_inv, smul_eq_mul]
        _ = M / (n + 1 : ℝ) := by
            dsimp [M, k]
            have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
            field_simp
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ M / (n + 1 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
    exact squeeze_zero (fun n ↦ setIntegral_nonneg unitSquareOpens.isOpen.measurableSet
      fun x _ ↦ sq_nonneg _) hbound hdiv
  have hg_mem : MemLp (fun x ↦ ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ) 2
      (volume.restrict (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (Lp.memLp (TauCeti.W1p.gradient w)).const_inner e₀
  have hg_sq_int : Integrable (fun x ↦ ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ ^ 2)
      (volume.restrict (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2)))) := by
    simpa [Real.norm_eq_abs, sq_abs] using hg_mem.norm.integrable_sq
  set G : ℝ := ∫ x in unitSquareOpens, ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ ^ 2 ∂volume
  have hle_eps : ∀ t : ℝ, 0 < t → δ * ∫ u : ℝ, b u ≤ (1 / (2 * t)) * G := by
    intro t ht
    have hcs : ∀ n : ℕ, δ * ∫ u : ℝ, b u ≤
        (t / 2) * (∫ x in unitSquareOpens, φ n x ^ 2 ∂volume) + (1 / (2 * t)) * G := by
      intro n
      have h1 : δ * ∫ u : ℝ, b u =
          ∫ x in unitSquareOpens, φ n x * ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ ∂volume := by
        have hw1 := hweak_all n
        rw [hlhs_val n] at hw1
        linarith
      have hφ_mem : MemLp (φ n) 2
          (volume.restrict (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
        (hφ_cd n).continuous.memLp_of_hasCompactSupport (hφ_supp n)
      have hφ_sq_int : Integrable (fun x ↦ φ n x ^ 2)
          (volume.restrict (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2)))) := by
        simpa [Real.norm_eq_abs, sq_abs] using hφ_mem.norm.integrable_sq
      have hprod_int : Integrable (fun x ↦ φ n x * ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ)
          (volume.restrict (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
        hφ_mem.integrable_mul hg_mem
      have hpt : ∀ x, φ n x * ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ ≤
          (t / 2) * φ n x ^ 2 + (1 / (2 * t)) * ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ ^ 2 := by
        intro x
        have hmul : 2 * (φ n x * ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ) ≤
            t * φ n x ^ 2 + (1 / t) * ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ ^ 2 := by
          calc 2 * (φ n x * ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ)
              = (1 / t) * (2 * (t * φ n x) * ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ) := by
                field_simp
            _ ≤ (1 / t) * ((t * φ n x) ^ 2 + ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (two_mul_le_add_sq (t * φ n x) ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ)
                  (one_div_nonneg.mpr ht.le)
            _ = t * φ n x ^ 2 + (1 / t) * ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ ^ 2 := by
                field_simp
        have hdiv_eq :
            (t / 2) * φ n x ^ 2 + (1 / (2 * t)) * ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ ^ 2 =
              (1 / 2 : ℝ) * (t * φ n x ^ 2 + (1 / t) * ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ ^ 2) := by
          ring
        rw [hdiv_eq]
        linarith
      rw [h1]
      calc ∫ x in unitSquareOpens, φ n x * ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ ∂volume
          ≤ ∫ x in unitSquareOpens,
              ((t / 2) * φ n x ^ 2 + (1 / (2 * t)) * ⟪e₀, TauCeti.W1p.gradient w x⟫_ℝ ^ 2)
              ∂volume :=
            integral_mono hprod_int
              ((hφ_sq_int.const_mul (t / 2)).add (hg_sq_int.const_mul (1 / (2 * t)))) hpt
        _ = (t / 2) * (∫ x in unitSquareOpens, φ n x ^ 2 ∂volume) + (1 / (2 * t)) * G := by
            rw [integral_add (hφ_sq_int.const_mul (t / 2)) (hg_sq_int.const_mul (1 / (2 * t))),
              integral_const_mul, integral_const_mul]
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ (t / 2) * (∫ x in unitSquareOpens, φ n x ^ 2 ∂volume) + (1 / (2 * t)) * G)
        Filter.atTop (nhds ((1 / (2 * t)) * G)) := by
      simpa using
        ((tendsto_const_nhds (x := t / 2)).mul hnorm_tendsto).add_const ((1 / (2 * t)) * G)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend hcs
  have hpos_lhs : 0 < δ * ∫ u : ℝ, b u := mul_pos hδ_pos hb_int_pos
  have hG_nonneg : 0 ≤ G := setIntegral_nonneg unitSquareOpens.isOpen.measurableSet
    fun x _ ↦ sq_nonneg _
  have hcontra := hle_eps ((G + 1) / (δ * ∫ u : ℝ, b u)) (by positivity)
  have hsimp : 1 / (2 * ((G + 1) / (δ * ∫ u : ℝ, b u))) * G < δ * ∫ u : ℝ, b u := by
    have h1 : 1 / (2 * ((G + 1) / (δ * ∫ u : ℝ, b u))) * G =
        (G / (2 * (G + 1))) * (δ * ∫ u : ℝ, b u) := by
      field_simp
    have h2 : G / (2 * (G + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    rw [h1]
    exact mul_lt_of_lt_one_left hpos_lhs h2
  linarith

/-- For every order $k \ge 1$ (in particular $k = 4$, i.e., $H^4((0, 1)^2)$), the step traveling
wave `HyperbolicTrace.stepTravelingWave μ m` lies in
`HyperbolicTrace.InMaximalFourthOrderDomain` on `HyperbolicTrace.unitSquareOpens` yet does not
belong to `TauCeti.Wkp volume unitSquareOpens 2 k`. -/
theorem stepTravelingWave_not_mem_Wkp (μ : Fin 4 → ℝ) (m : Fin 4) (k : ℕ) :
    ¬ ∃ w : TauCeti.Wkp volume unitSquareOpens 2 (k + 1),
      (TauCeti.Wkp.value (k + 1) w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
          volume.restrict unitSquareOpens]
        stepTravelingWave μ m := by
  rintro ⟨w, hw⟩
  rw [← TauCeti.Wkp.value_firstOrder k w] at hw
  exact stepTravelingWave_not_mem_W1p μ m ⟨TauCeti.Wkp.firstOrder k w, hw⟩

end TravelingWaveSobolev

end HyperbolicTrace
