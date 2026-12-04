/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.HeatDuhamel
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.HeatIdentity

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Heat Duhamel Representation and Uniform-in-Time $L^{9/8}$ Compactness

Passes the regularized backward heat identity from `HeatIdentity` to the limit
$\varepsilon_n \to 0^+$ at every time slice $t \in [-a^2, 0]$ (including $t = 0$) using weak time
continuity and dominated convergence, identifies `cutoffVel a ha u (·, t)` with `heatDuhamelLp` via
the fundamental lemma of the calculus of variations, and invokes the Fréchet–Kolmogorov /
Arzelà–Ascoli compactness theorem from `HeatModulus` to extract a uniformly convergent subsequence
in $C([-a^2, 0]; L^{9/8}(B_a))$. All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.IncompressibleNavierStokesRegularity.exists_heatDuhamel_rep`
* `PaperLib.Analysis.IncompressibleNavierStokesRegularity.exists_subseq_uniform_l98_on_ball`
* `PaperLib.Analysis.IncompressibleNavierStokesRegularity.exists_subseq_uniform_l98_cauchy_on_ball`

## References

* H. Fujita and T. Kato, "On the Navier–Stokes initial value problem. I,"
  *Arch. Ration. Mech. Anal.* **16** (1964), 269–315, doi:10.1007/bf00276188.
* F. Lin, "A new proof of the Caffarelli–Kohn–Nirenberg theorem," *Comm. Pure Appl. Math.* **51**
  (1998), no. 3, 241–257, doi:10.1002/(sici)1097-0312(199803)51:3<241::aid-cpa2>3.0.co;2-a.
* O. A. Ladyzhenskaya and G. A. Seregin, "On partial regularity of suitable weak solutions to the
  three-dimensional Navier–Stokes equations," *J. Math. Fluid Mech.* **1** (1999), 356–387,
  doi:10.1007/s000210050015.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983, doi:10.1007/978-1-4612-5561-1.
* E. B. Davies, *Heat Kernels and Spectral Theory*, Cambridge University Press, 1989,
  doi:10.1017/cbo9780511566158.
* G. Seregin, *Lecture Notes on Regularity Theory for the Navier–Stokes Equations*, World
  Scientific, 2014, doi:10.1142/9314.
-/

public section

noncomputable section

namespace PaperLib.Analysis.IncompressibleNavierStokesRegularity

open IncompressibleNavierStokes
open ContinuousLinearMap EuclideanSpace InnerProductSpace MeasureTheory Metric Set Filter
  TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient Laplacian RealInnerProductSpace
  Topology

/-! ### Passage to the limit $\varepsilon_n \to 0^+$ -/

private lemma integrableOn_of_rpow_ge_one {E : Type*} [NormedAddCommGroup E]
    {B : Set Vec3} (hB_fin : volume B ≠ ⊤) {p : ℝ} (hp : 1 ≤ p) {f : Vec3 → E}
    (hf_m : AEStronglyMeasurable f (volume.restrict B))
    (hf_int : IntegrableOn (fun x ↦ ‖f x‖ ^ p) B volume) :
    IntegrableOn f B volume := by
  refine ((integrableOn_const hB_fin :
      IntegrableOn (fun _ : Vec3 ↦ (1 : ℝ)) B volume).add hf_int).mono' hf_m
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rcases le_or_gt ‖f x‖ 1 with hle | hlt
  · linarith [Real.rpow_nonneg (norm_nonneg (f x)) p]
  · linarith [Real.self_le_rpow_of_one_le hlt.le hp]

private lemma integrableOn_smul_bdd {B : Set Vec3} {c : Vec3 → ℝ} {f : Vec3 → Vec3} {M : ℝ}
    (hf : IntegrableOn f B volume) (hc_m : AEStronglyMeasurable c (volume.restrict B))
    (hc_bd : ∀ᵐ x ∂volume.restrict B, ‖c x‖ ≤ M) :
    IntegrableOn (fun x ↦ c x • f x) B volume := by
  refine (hf.norm.const_mul M).mono' (hc_m.smul hf.aestronglyMeasurable) ?_
  filter_upwards [hc_bd] with x hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private lemma bounded_continuousOn_ball {E : Type*} [NormedAddCommGroup E] {r : ℝ}
    {f : Vec3 → E} (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ unitBall r, ‖f x‖ ≤ C := by
  have hc : IsCompact (closedBall (0 : Vec3) |r|) := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
  rw [unitBall_def, euclidBall_def, mem_ball] at hx
  exact (hC x (mem_closedBall.mpr (hx.le.trans (le_abs_self r)))).trans (le_max_left _ _)

private lemma integrableOn_inner_bounded {B : Set Vec3} (hB : MeasurableSet B)
    {w v : Vec3 → Vec3} (hw : IntegrableOn w B volume) (hv_c : Continuous v)
    (hv_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ B, ‖v x‖ ≤ C) :
    IntegrableOn (fun x ↦ ⟪w x, v x⟫) B volume := by
  obtain ⟨C, _, hC⟩ := hv_bd
  have hm : AEStronglyMeasurable (fun x ↦ ⟪w x, v x⟫) (volume.restrict B) :=
    hw.aestronglyMeasurable.inner hv_c.aestronglyMeasurable
  refine (hw.norm.const_mul C).mono' hm ?_
  filter_upwards [ae_restrict_mem hB] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (w x) (v x)).trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))

private lemma norm_heatKernel_conv_sub_le {φ : Vec3 → Vec3}
    (hφ : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {τ : ℝ}, 0 < τ → ∀ x : Vec3,
      ‖(TauCeti.heatKernel τ ⋆[lsmul ℝ ℝ, volume] φ) x - φ x‖ ≤ τ * C₂ := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  obtain ⟨C₂, hC₂⟩ := hφ2.continuous_laplacian.bounded_above_of_compact_support hφ_cs.laplacian
  refine ⟨max C₂ 0, le_max_right _ _, fun {τ} hτ x ↦ ?_⟩
  rw [TauCeti.heatKernel_convolution_sub_eq_integral hφ2 hφ_cs hτ x]
  rw [intervalIntegral.integral_of_le hτ.le]
  calc ‖∫ s in Ioc 0 τ, (TauCeti.heatKernel s ⋆[lsmul ℝ ℝ, volume] Δ φ) x‖
      ≤ ∫ s in Ioc 0 τ, ‖(TauCeti.heatKernel s ⋆[lsmul ℝ ℝ, volume] Δ φ) x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioc 0 τ, max C₂ 0 := by
        have hint : IntegrableOn (fun s ↦ ‖(TauCeti.heatKernel s ⋆[lsmul ℝ ℝ, volume] Δ φ) x‖)
            (Ioc 0 τ) volume := by
          have hc : ContinuousOn (fun s ↦ (TauCeti.heatKernel s ⋆[lsmul ℝ ℝ, volume] Δ φ) x)
              (Ioi 0) := fun s hs ↦
            (TauCeti.hasDerivAt_heatKernel_convolution hs
              (Eventually.of_forall hC₂) x).continuousAt.continuousWithinAt
          refine (integrableOn_const (C := max C₂ 0) measure_Ioc_lt_top.ne).mono'
            ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc).norm ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact (TauCeti.norm_heatKernel_convolution_le hs.1
            (Eventually.of_forall hC₂) x).trans (le_max_left _ _)
        refine setIntegral_mono_on hint (integrableOn_const measure_Ioc_lt_top.ne)
          measurableSet_Ioc fun s hs ↦ ?_
        exact (TauCeti.norm_heatKernel_convolution_le hs.1
          (Eventually.of_forall hC₂) x).trans (le_max_left _ _)
    _ = τ * max C₂ 0 := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hτ.le, sub_zero]

private lemma tendsto_cutoff_backHeat_lhs {a t₁ t C_E : ℝ} (ha : 0 < a)
    (ht₁ : t₁ ≤ -(4 * a ^ 2)) (ht : t ∈ Icc (-(a ^ 2)) 0)
    {u : Spacetime3 → Vec3}
    (hweak : ∀ ψ : Vec3 → Vec3, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ unitBall (2 * a) →
      ContinuousOn (fun s ↦ ∫ x in unitBall (2 * a), ⟪u (x, s), ψ x⟫) (Ioc t₁ 0))
    (hu2 : ∀ᵐ s ∂volume.restrict (Ioo (-(4 * a ^ 2)) 0),
      MemLp (fun x ↦ u (x, s)) 2 (volume.restrict (unitBall (2 * a))) ∧
      (∫ x in unitBall (2 * a), ‖u (x, s)‖ ^ 2) ≤ C_E)
    {φ : Vec3 → Vec3} (hφ : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ)
    (hint_lhs : ∀ n : ℕ,
      let ε := (a ^ 2 / 9) / ((n : ℝ) + 1)
      IntegrableOn (fun s ↦ timeBumpNormed t ε (by positivity) s *
        ∫ x in unitBall (3 * a / 2),
          ⟪cutoffVel a ha u (x, s),
            (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫)
        (Ioo (-(2 * a ^ 2)) t) volume) :
    Tendsto (fun n : ℕ ↦
      let ε := (a ^ 2 / 9) / ((n : ℝ) + 1)
      ∫ s in Ioo (-(2 * a ^ 2)) t, timeBumpNormed t ε (by positivity) s *
        ∫ x in unitBall (3 * a / 2),
          ⟪cutoffVel a ha u (x, s),
            (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫)
      atTop (𝓝 (∫ x, ⟪cutoffVel a ha u (x, t), φ x⟫)) := by
  let B₂ : Set Vec3 := unitBall (2 * a)
  let B₃ : Set Vec3 := unitBall (3 * a / 2)
  let I : Set ℝ := Ioo (-(2 * a ^ 2)) t
  let χ : Vec3 → ℝ := spatialCutoffBump a ha
  let ψ₀ : Vec3 → Vec3 := fun x ↦ χ x • φ x
  have hB₃_sub : B₃ ⊆ B₂ := by
    dsimp [B₃, B₂]; rw [unitBall_def, unitBall_def, euclidBall_def, euclidBall_def]
    exact ball_subset_ball (by linarith)
  have hB₃_open : IsOpen B₃ := by
    dsimp [B₃]; rw [unitBall_def]; exact isOpen_euclidBall _ _
  have hB₃_m : MeasurableSet B₃ := hB₃_open.measurableSet
  have hB₃_fin : volume B₃ ≠ ⊤ := by
    dsimp [B₃]; rw [unitBall_def, euclidBall_def]; exact measure_ball_lt_top.ne
  have hψ₀_cd : ContDiff ℝ ∞ ψ₀ := (spatialCutoffBump a ha).contDiff.smul hφ
  have hψ₀_cs : HasCompactSupport ψ₀ := (spatialCutoffBump a ha).hasCompactSupport.smul_right
  have hψ₀_sub3 : tsupport ψ₀ ⊆ B₃ :=
    (tsupport_smul_subset_left _ _).trans (tsupport_spatialCutoffBump_subset ha)
  have hψ₀_sub2 : tsupport ψ₀ ⊆ B₂ := hψ₀_sub3.trans hB₃_sub
  let g : ℝ → ℝ := fun s ↦ ∫ x in B₂, ⟪u (x, s), ψ₀ x⟫
  have hg_cont : ContinuousOn g (Ioc t₁ 0) := hweak ψ₀ hψ₀_cd hψ₀_cs hψ₀_sub2
  have ht_Ioc : t ∈ Ioc t₁ 0 := ⟨by linarith [ht₁, ht.1, sq_pos_of_pos ha], ht.2⟩
  have hgt_eq : g t = ∫ x, ⟪cutoffVel a ha u (x, t), φ x⟫ := by
    have hηt : timeCutoffBump a ha t = 1 :=
      timeCutoffBump_eq_one ha ⟨by linarith [ht.1, sq_pos_of_pos ha],
        by linarith [ht.2, sq_pos_of_pos ha]⟩
    have hpt : ∀ x, ⟪u (x, t), ψ₀ x⟫ = ⟪cutoffVel a ha u (x, t), φ x⟫ := fun x ↦ by
      dsimp only [ψ₀, χ]; rw [cutoffVel_def]
      rw [hηt, one_mul, real_inner_smul_right, real_inner_smul_left]
    simp_rw [g, hpt]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hx3 : x ∉ B₃ := fun hm ↦ hx (hB₃_sub hm)
      rw [cutoffVel_eq_zero_of_notMem_ball ha u hx3, inner_zero_left]
  rw [← hgt_eq]
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := norm_heatKernel_conv_sub_le hφ hφ_cs
  let M_b : ℝ := C₂ * (volume.real B₃ + max C_E 0)
  have hMb_nn : 0 ≤ M_b := mul_nonneg hC₂_nn (add_nonneg measureReal_nonneg (le_max_right _ _))
  have hε_pos : ∀ n : ℕ, 0 < (a ^ 2 / 9) / ((n : ℝ) + 1) := fun _ ↦ by positivity
  have hε_le : ∀ n : ℕ, (a ^ 2 / 9) / ((n : ℝ) + 1) ≤ a ^ 2 / 9 := fun n ↦
    div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_lim : Tendsto (fun n : ℕ ↦ (a ^ 2 / 9) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (a ^ 2 / 9) |>.comp (tendsto_add_atTop_nat 1) |>.congr
      fun n ↦ by simp
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hcont_at : ContinuousWithinAt g (Ioc t₁ 0) t := hg_cont t ht_Ioc
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp hcont_at (δ / 2) (by linarith)
  have hev1 : ∀ᶠ n : ℕ in atTop, 2 * ((a ^ 2 / 9) / ((n : ℝ) + 1)) < r := by
    have ht2 : Tendsto (fun n : ℕ ↦ 2 * ((a ^ 2 / 9) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hε_lim.const_mul 2
    exact (tendsto_order.mp ht2).2 r hr_pos
  have hev2 : ∀ᶠ n : ℕ in atTop, 2 * ((a ^ 2 / 9) / ((n : ℝ) + 1)) * M_b < δ / 2 := by
    have ht3 : Tendsto (fun n : ℕ ↦ 2 * ((a ^ 2 / 9) / ((n : ℝ) + 1)) * M_b) atTop (𝓝 0) := by
      simpa using (hε_lim.const_mul 2).mul_const M_b
    exact (tendsto_order.mp ht3).2 (δ / 2) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hn2⟩ := hN n hn
  let ε : ℝ := (a ^ 2 / 9) / ((n : ℝ) + 1)
  have hε : 0 < ε := hε_pos n
  have hε_a : ε ≤ a ^ 2 / 9 := hε_le n
  have hsupp_I : tsupport (timeBumpNormed t ε hε) ⊆ I := by
    rw [tsupport_timeBumpNormed]
    intro s hs
    exact ⟨by nlinarith [ht.1, hε_a, sq_pos_of_pos ha, hs.1], by linarith [hs.2]⟩
  have hb_int1 : ∫ s in I, timeBumpNormed t ε hε s = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hsupp_I hm)]
    exact integral_timeBumpNormed t ε hε
  have hb_int : IntegrableOn (timeBumpNormed t ε hε) I volume :=
    ((contDiff_timeBumpNormed t ε hε).continuous.integrable_of_hasCompactSupport
      (timeBump t ε hε).hasCompactSupport_normed).integrableOn
  have hdiff_eq :
      (∫ s in I, timeBumpNormed t ε hε s *
        ∫ x in B₃, ⟪cutoffVel a ha u (x, s),
          (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫) - g t =
      ∫ s in I, timeBumpNormed t ε hε s *
        ((∫ x in B₃, ⟪cutoffVel a ha u (x, s),
          (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫) - g t) := by
    have hgt : g t = ∫ s in I, timeBumpNormed t ε hε s * g t := by
      rw [integral_mul_const, hb_int1, one_mul]
    conv_lhs => rw [hgt]
    rw [← integral_sub (hint_lhs n) (hb_int.mul_const (g t))]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
  have hI_sub4 : I ⊆ Ioo (-(4 * a ^ 2)) 0 :=
    Ioo_subset_Ioo (by nlinarith [sq_pos_of_pos ha]) ht.2
  have hu2_I := ae_restrict_of_ae_restrict_of_subset hI_sub4 hu2
  have hbd_ae : ∀ᵐ s ∂volume.restrict I,
      ‖timeBumpNormed t ε hε s *
        ((∫ x in B₃, ⟪cutoffVel a ha u (x, s),
          (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫) - g t)‖ ≤
        timeBumpNormed t ε hε s * (2 * ε * M_b + δ / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hu2_I] with s hs ⟨hu2_m, hu2_le⟩
    by_cases hs_mem : s ∈ Icc (t - 2 * ε) (t - ε)
    · have hb_nn : 0 ≤ timeBumpNormed t ε hε s := timeBumpNormed_nonneg t ε hε s
      have hηs : timeCutoffBump a ha s = 1 := timeCutoffBump_eq_one ha
        ⟨by nlinarith [ht.1, hε_a, sq_pos_of_pos ha, hs_mem.1],
         by nlinarith [ht.2, hε, sq_pos_of_pos ha, hs_mem.2]⟩
      have hs_Ioc : s ∈ Ioc t₁ 0 := ⟨by linarith [ht₁, hs.1, sq_pos_of_pos ha],
        by linarith [hs.2, ht.2]⟩
      have hdist_st : dist s t < r := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hs_mem.2])]
        linarith [hs_mem.1, hn1]
      have hgs_gt : |g s - g t| < δ / 2 := by
        simpa [Real.dist_eq] using hr hs_Ioc hdist_st
      have hgs_eq : g s = ∫ x in B₃, ⟪cutoffVel a ha u (x, s), φ x⟫ := by
        have hpt : ∀ x, ⟪u (x, s), ψ₀ x⟫ = ⟪cutoffVel a ha u (x, s), φ x⟫ := fun x ↦ by
          dsimp only [ψ₀, χ]; rw [cutoffVel_def]
          rw [hηs, one_mul, real_inner_smul_right, real_inner_smul_left]
        dsimp [g]; simp_rw [hpt]
        have hB₂_m : MeasurableSet B₂ := by
          dsimp [B₂]; rw [unitBall_def]; exact (isOpen_euclidBall _ _).measurableSet
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hB₂_m hB₃_sub fun x hx ↦ ?_
        rw [cutoffVel_eq_zero_of_notMem_ball ha u hx.2, inner_zero_left]
      have hu_sq_i : IntegrableOn (fun x ↦ ‖u (x, s)‖ ^ 2) B₃ volume :=
        IntegrableOn.mono_set hu2_m.norm.integrable_sq hB₃_sub
      have hu2_3 : MemLp (fun x ↦ u (x, s)) 2 (volume.restrict B₃) :=
        hu2_m.mono_measure (Measure.restrict_mono hB₃_sub le_rfl)
      have hu_i : IntegrableOn (fun x ↦ u (x, s)) B₃ volume :=
        integrableOn_of_rpow_ge_one hB₃_fin (by norm_num : (1 : ℝ) ≤ 2)
          hu2_3.aestronglyMeasurable (by simpa [Real.rpow_two] using hu_sq_i)
      have hw_i : IntegrableOn (fun x ↦ cutoffVel a ha u (x, s)) B₃ volume := by
        change IntegrableOn
          (fun x ↦ (timeCutoffBump a ha s * spatialCutoffBump a ha x) • u (x, s)) B₃ volume
        refine integrableOn_smul_bdd (M := 1) hu_i
          (continuous_const.mul (spatialCutoffBump a ha).continuous).aestronglyMeasurable ?_
        refine Eventually.of_forall fun x ↦ ?_
        have hη := timeCutoffBump_mem_Icc ha s
        have hχ := spatialCutoffBump_mem_Icc ha x
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hη.1, abs_of_nonneg hχ.1]
        nlinarith [hη.1, hη.2, hχ.1, hχ.2]
      obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφ_cs
      have hK_c : Continuous (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) :=
        (TauCeti.contDiff_heatKernel_convolution (sub_pos.mpr hs.2)
          (Eventually.of_forall hCφ)).continuous
      have hi1 : IntegrableOn (fun x ↦ ⟪cutoffVel a ha u (x, s),
          (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫) B₃ volume :=
        integrableOn_inner_bounded hB₃_m hw_i hK_c (bounded_continuousOn_ball hK_c)
      have hi2 : IntegrableOn (fun x ↦ ⟪cutoffVel a ha u (x, s), φ x⟫) B₃ volume :=
        integrableOn_inner_bounded hB₃_m hw_i hφ.continuous
          (bounded_continuousOn_ball hφ.continuous)
      have hconv_err :
          |(∫ x in B₃, ⟪cutoffVel a ha u (x, s),
            (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫) - g s| ≤ 2 * ε * M_b := by
        rw [hgs_eq, ← integral_sub hi1 hi2]
        have hsub : (fun x ↦ ⟪cutoffVel a ha u (x, s),
            (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫ -
            ⟪cutoffVel a ha u (x, s), φ x⟫) =
            fun x ↦ ⟪cutoffVel a ha u (x, s),
              (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x - φ x⟫ :=
          funext fun x ↦ (inner_sub_right _ _ _).symm
        rw [hsub]
        have hdom_i : IntegrableOn (fun x ↦ (2 * ε * C₂) * (1 + ‖u (x, s)‖ ^ 2)) B₃ volume :=
          ((integrableOn_const hB₃_fin).add hu_sq_i).const_mul _
        have hint_sub : IntegrableOn (fun x ↦ ‖⟪cutoffVel a ha u (x, s),
            (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x - φ x⟫‖) B₃ volume :=
          (hi1.sub hi2).norm.congr (Eventually.of_forall fun x ↦ by
            dsimp only [Pi.sub_apply]; rw [inner_sub_right])
        calc |∫ x in B₃, ⟪cutoffVel a ha u (x, s),
                (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x - φ x⟫|
            ≤ ∫ x in B₃, ‖⟪cutoffVel a ha u (x, s),
                (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x - φ x⟫‖ :=
              abs_integral_le_integral_abs
          _ ≤ ∫ x in B₃, (2 * ε * C₂) * (1 + ‖u (x, s)‖ ^ 2) := by
              refine setIntegral_mono_on hint_sub hdom_i hB₃_m fun x _ ↦ ?_
              rw [Real.norm_eq_abs]
              have hw_le : ‖cutoffVel a ha u (x, s)‖ ≤ ‖u (x, s)‖ := by
                rw [cutoffVel_def, hηs, one_mul, norm_smul, Real.norm_eq_abs,
                  abs_of_nonneg (spatialCutoffBump_mem_Icc ha x).1]
                exact mul_le_of_le_one_left (norm_nonneg _) (spatialCutoffBump_mem_Icc ha x).2
              have hkc : ‖(TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x - φ x‖ ≤
                  2 * ε * C₂ :=
                (hC₂ (sub_pos.mpr hs.2) x).trans
                  (mul_le_mul_of_nonneg_right (by linarith [hs_mem.1]) hC₂_nn)
              have hu_le : ‖u (x, s)‖ ≤ 1 + ‖u (x, s)‖ ^ 2 := by
                nlinarith [sq_nonneg (‖u (x, s)‖ - 1), norm_nonneg (u (x, s))]
              calc |⟪cutoffVel a ha u (x, s),
                      (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x - φ x⟫|
                  ≤ ‖cutoffVel a ha u (x, s)‖ *
                      ‖(TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x - φ x‖ :=
                    abs_real_inner_le_norm _ _
                _ ≤ ‖u (x, s)‖ * (2 * ε * C₂) :=
                    mul_le_mul hw_le hkc (norm_nonneg _) (norm_nonneg _)
                _ = (2 * ε * C₂) * ‖u (x, s)‖ := mul_comm _ _
                _ ≤ (2 * ε * C₂) * (1 + ‖u (x, s)‖ ^ 2) :=
                    mul_le_mul_of_nonneg_left hu_le (by positivity)
          _ = (2 * ε * C₂) * (volume.real B₃ + ∫ x in B₃, ‖u (x, s)‖ ^ 2) := by
              rw [integral_const_mul, integral_add (integrableOn_const hB₃_fin) hu_sq_i,
                setIntegral_const, smul_eq_mul, mul_one]
          _ ≤ (2 * ε * C₂) * (volume.real B₃ + max C_E 0) := by
              refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
              have hmono : ∫ x in B₃, ‖u (x, s)‖ ^ 2 ≤ ∫ x in B₂, ‖u (x, s)‖ ^ 2 :=
                setIntegral_mono_set hu2_m.norm.integrable_sq
                  (Eventually.of_forall fun _ ↦ sq_nonneg _) hB₃_sub.eventuallySubset
              exact (hmono.trans hu2_le).trans (le_max_left _ _)
          _ = 2 * ε * M_b := by dsimp [M_b]; ring
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb_nn]
      refine mul_le_mul_of_nonneg_left ?_ hb_nn
      calc |(∫ x in B₃, ⟪cutoffVel a ha u (x, s),
              (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫) - g t|
          ≤ |(∫ x in B₃, ⟪cutoffVel a ha u (x, s),
              (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫) - g s| + |g s - g t| :=
            abs_sub_le _ _ _
        _ ≤ 2 * ε * M_b + δ / 2 := add_le_add hconv_err hgs_gt.le
    · have hb0 : timeBumpNormed t ε hε s = 0 := timeBumpNormed_eq_zero_of_notMem hε hs_mem
      simp [hb0]
  have hint_diff : IntegrableOn (fun s ↦ timeBumpNormed t ε hε s *
      ((∫ x in B₃, ⟪cutoffVel a ha u (x, s),
        (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫) - g t)) I volume := by
    refine ((hint_lhs n).sub (hb_int.mul_const (g t))).congr (Eventually.of_forall fun s ↦ ?_)
    dsimp only [Pi.sub_apply]; ring
  rw [Real.dist_eq, hdiff_eq]
  calc |∫ s in I, timeBumpNormed t ε hε s *
          ((∫ x in B₃, ⟪cutoffVel a ha u (x, s),
            (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫) - g t)|
      ≤ ∫ s in I, ‖timeBumpNormed t ε hε s *
          ((∫ x in B₃, ⟪cutoffVel a ha u (x, s),
            (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫) - g t)‖ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ s in I, timeBumpNormed t ε hε s * (2 * ε * M_b + δ / 2) :=
        integral_mono_ae hint_diff.norm (hb_int.mul_const _) hbd_ae
    _ = 1 * (2 * ε * M_b + δ / 2) := by rw [integral_mul_const, hb_int1]
    _ < δ := by linarith [hn2]

private lemma tendsto_cutoff_backHeat_rhs {a t : ℝ} (ha : 0 < a) (ht : t ∈ Icc (-(a ^ 2)) 0)
    {F : Spacetime3 → Vec3}
    (hF_m : AEStronglyMeasurable (sliceToLp F) (volume.restrict (Ioo (-(2 * a ^ 2)) 0)))
    (hF_int_lp : IntegrableOn (fun s ↦ ‖sliceToLp F s‖ ^ (3 / 2 : ℝ))
      (Ioo (-(2 * a ^ 2)) 0) volume)
    (hF_slice : ∀ᵐ s ∂volume.restrict (Ioo (-(2 * a ^ 2)) 0),
      MemLp (fun x ↦ F (x, s)) p98 volume ∧ Integrable (fun x ↦ F (x, s)) volume)
    {φ : Vec3 → Vec3} (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ) :
    Tendsto (fun n : ℕ ↦
      let ε := (a ^ 2 / 9) / ((n : ℝ) + 1)
      ∫ s in Ioo (-(2 * a ^ 2)) t, timeCutoff t ε (by positivity) s *
        ∫ x, ⟪F (x, s), (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫)
      atTop
      (𝓝 (∫ x, ⟪(heatDuhamelLp (-(2 * a ^ 2)) (sliceToLp F) t : Vec3 → Vec3) x, φ x⟫)) := by
  let I : Set ℝ := Ioo (-(2 * a ^ 2)) t
  have hF_ae : ∀ᵐ s ∂volume.restrict (Ioo (-(2 * a ^ 2)) 0),
      Integrable (fun x ↦ F (x, s)) volume ∧
      (sliceToLp F s : Vec3 → Vec3) =ᵐ[volume] fun x ↦ F (x, s) :=
    hF_slice.mono fun s ⟨hmp, hint⟩ ↦ ⟨hint, sliceToLp_ae_eq hmp⟩
  have ht' : t ∈ Icc (-(2 * a ^ 2)) 0 := ⟨by linarith [ht.1, sq_pos_of_pos ha], ht.2⟩
  rw [testPairingLp_heatDuhamelLp_eq hF_m hF_int_lp hF_ae ht' hφ_cont hφ_cs]
  let gF : ℝ → ℝ := fun s ↦
    ∫ x, ⟪F (x, s), (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫
  have hgF_int : IntegrableOn gF I volume :=
    integrableOn_heatDuhamel_pairing hF_m hF_int_lp hF_ae ht' hφ_cont hφ_cs
  refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖gF s‖) ?_ hgF_int.norm ?_ ?_
  · intro n
    exact ((contDiff_timeCutoff t ((a ^ 2 / 9) / ((n : ℝ) + 1)) (by positivity)).continuous
      |>.aestronglyMeasurable).mul hgF_int.aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun s ↦ ?_
    have hρ := timeCutoff_mem_Icc (by positivity : 0 < (a ^ 2 / 9) / ((n : ℝ) + 1)) ht.2 s
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hρ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hρ.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hst : 0 < t - s := sub_pos.mpr hs.2
    have hlim : Tendsto (fun n : ℕ ↦ 2 * ((a ^ 2 / 9) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (a ^ 2 / 9) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (a ^ 2 / 9)).comp (tendsto_add_atTop_nat 1)
          |>.congr fun n ↦ by simp
      simpa using h0.const_mul 2
    have hev : ∀ᶠ n : ℕ in atTop, 2 * ((a ^ 2 / 9) / ((n : ℝ) + 1)) ≤ t - s :=
      ((tendsto_order.mp hlim).2 (t - s) hst).mono fun _ h ↦ h.le
    refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
    have hρ1 : timeCutoff t ((a ^ 2 / 9) / ((n : ℝ) + 1)) (by positivity) s = 1 :=
      timeCutoff_eq_one_of_le (by positivity) ht.2 (by linarith)
    simp [hρ1]

/-! ### Heat Duhamel representation of `cutoffVel` at every time slice -/

/-- **Heat Duhamel representation**: for every $a > 0$ and $M \ge 0$, there exists $M_F \ge 0$
such that every suitable weak solution $(u, \pi)$ on $B_{2a} \times (t_1, 0)$ ($t_1 \le -4a^2$)
with $A + C + D + E \le M$ on $Q_{2a}$ has a forcing term $F_{\mathrm{Lp}} \in
L^{3/2}((-2a^2, 0); L^{9/8}(\mathbb{R}^3))$ with $\int \|F_{\mathrm{Lp}}\|^{3/2} \le M_F$ whose
heat Duhamel potential coincides a.e. with `cutoffVel a ha u (·, t)` at EVERY
$t \in [-a^2, 0]$ (including $t = 0$). -/
theorem exists_heatDuhamel_rep {a : ℝ} (ha : 0 < a) (M : ℝ) (hM : 0 ≤ M) :
    ∃ M_F : ℝ, 0 ≤ M_F ∧
      ∀ {t₁ : ℝ} {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ},
      t₁ ≤ -(4 * a ^ 2) →
      IsSuitableWeakSolutionOn (unitBall (2 * a)) t₁ 0 u π →
      HasSliceL2BoundOn u (0, 0) (2 * a) →
      scaledEnergyA u (0, 0) (2 * a) + scaledL3VelC u (0, 0) (2 * a) +
        scaledPressureD π (0, 0) (2 * a) + scaledDirichletE u (0, 0) (2 * a) ≤ M →
      ∃ F_Lp : ℝ → Lp Vec3 p98 (volume : Measure Vec3),
        AEStronglyMeasurable F_Lp (volume.restrict (Ioo (-(2 * a ^ 2)) 0)) ∧
        IntegrableOn (fun s ↦ ‖F_Lp s‖ ^ (3 / 2 : ℝ)) (Ioo (-(2 * a ^ 2)) 0) volume ∧
        (∫ s in Ioo (-(2 * a ^ 2)) 0, ‖F_Lp s‖ ^ (3 / 2 : ℝ)) ≤ M_F ∧
        ∀ t ∈ Icc (-(a ^ 2)) 0,
          (fun x ↦ cutoffVel a ha u (x, t)) =ᵐ[volume]
            (heatDuhamelLp (-(2 * a ^ 2)) F_Lp t : Vec3 → Vec3) := by
  obtain ⟨M_F, hMF_nn, hbound⟩ := exists_forcing_bound_const ha M hM
  refine ⟨M_F, hMF_nn, fun {t₁ u π} ht₁ hsol hbddA hsum ↦ ?_⟩
  obtain ⟨G, P, hG_m, hG_int, hslice, hmom, hP_m, hP_ae, hF_m, hF_slice, hF_int_lp, hF_bd⟩ :=
    hbound ht₁ hsol hbddA hsum
  rcases hsol with ⟨_, _, hu_m, hπ_m, hπ_int, hloc, hweak, _, _, _, _, _, _, _, _, _⟩
  let B₂ : Set Vec3 := unitBall (2 * a)
  let B₃ : Set Vec3 := unitBall (3 * a / 2)
  have hB₃_sub2 : B₃ ⊆ B₂ := by
    dsimp [B₃, B₂]; rw [unitBall_def, unitBall_def, euclidBall_def, euclidBall_def]
    exact ball_subset_ball (by linarith)
  have hB₂_open : IsOpen B₂ := by dsimp [B₂]; rw [unitBall_def]; exact isOpen_euclidBall _ _
  have hB₃_open : IsOpen B₃ := by dsimp [B₃]; rw [unitBall_def]; exact isOpen_euclidBall _ _
  have hB₂_fin : volume B₂ ≠ ⊤ := by
    dsimp [B₂]; rw [unitBall_def, euclidBall_def]; exact measure_ball_lt_top.ne
  have hB₃_fin : volume B₃ ≠ ⊤ := by
    dsimp [B₃]; rw [unitBall_def, euclidBall_def]; exact measure_ball_lt_top.ne
  have hQ_sub : B₂ ×ˢ Ioo (-(4 * a ^ 2)) 0 ⊆ B₂ ×ˢ Ioo t₁ 0 :=
    Set.prod_mono Subset.rfl (Ioo_subset_Ioo_left ht₁)
  let F : Spacetime3 → Vec3 := cutoffForcing a ha u G P
  refine ⟨sliceToLp F, hF_m, hF_int_lp, hF_bd, fun t ht ↦ ?_⟩
  have ht_Ioc : t ∈ Ioc t₁ 0 := ⟨by linarith [ht₁, ht.1, sq_pos_of_pos ha], ht.2⟩
  have hw_int : Integrable (fun x ↦ cutoffVel a ha u (x, t)) volume :=
    integrable_localizedVel (spatialCutoffBump a ha).continuous
      (spatialCutoffBump a ha).hasCompactSupport
      ((tsupport_spatialCutoffBump_subset ha).trans hB₃_sub2) (hloc t ht_Ioc)
  have hDuh_loc : LocallyIntegrable
      (heatDuhamelLp (-(2 * a ^ 2)) (sliceToLp F) t : Vec3 → Vec3) volume :=
    (Lp.memLp (heatDuhamelLp (-(2 * a ^ 2)) (sliceToLp F) t)).locallyIntegrable one_le_p98
  have hI_sub4 : Ioo (-(2 * a ^ 2)) t ⊆ Ioo (-(4 * a ^ 2)) 0 :=
    Ioo_subset_Ioo (by linarith [sq_pos_of_pos ha]) ht.2
  have hI_sub2 : Ioo (-(2 * a ^ 2)) t ⊆ Ioo (-(2 * a ^ 2)) 0 := Ioo_subset_Ioo_right ht.2
  have hχ_cd : ContDiff ℝ ∞ (spatialCutoffBump a ha : Vec3 → ℝ) :=
    (spatialCutoffBump a ha).contDiff
  have hχ_cs : HasCompactSupport (spatialCutoffBump a ha : Vec3 → ℝ) :=
    (spatialCutoffBump a ha).hasCompactSupport
  have hχ_sub : tsupport (spatialCutoffBump a ha : Vec3 → ℝ) ⊆ B₃ :=
    tsupport_spatialCutoffBump_subset ha
  have hη_cd : ContDiff ℝ ∞ (timeCutoffBump a ha : ℝ → ℝ) := (timeCutoffBump a ha).contDiff
  have hη_cs : HasCompactSupport (timeCutoffBump a ha : ℝ → ℝ) :=
    (timeCutoffBump a ha).hasCompactSupport
  have hη_sub : tsupport (timeCutoffBump a ha : ℝ → ℝ) ⊆ Ioi (-(2 * a ^ 2)) :=
    (tsupport_timeCutoffBump_subset ha).trans fun _ hs ↦ by
      change -(2 * a ^ 2) < _
      linarith [hs.1, sq_pos_of_pos ha]
  have hmom_t : IsDistributionalMomentumOn B₃ (-(2 * a ^ 2)) t u G π :=
    hmom.mono hB₃_sub2 (by linarith [sq_pos_of_pos ha]) ht.2
  have hG_slice : ∀ᵐ s ∂volume.restrict (Ioo (-(4 * a ^ 2)) 0),
      IntegrableOn (fun x ↦ velGradNormSq (G (x, s))) B₂ volume := by
    have hprod : (volume : Measure Spacetime3).restrict (B₂ ×ˢ Ioo (-(4 * a ^ 2)) 0) =
        (volume.restrict B₂).prod (volume.restrict (Ioo (-(4 * a ^ 2)) 0)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    have hp : Integrable (fun z ↦ velGradNormSq (G z))
        ((volume.restrict B₂).prod (volume.restrict (Ioo (-(4 * a ^ 2)) 0))) := by
      rwa [← hprod]
    exact ((integrable_prod_iff' hp.aestronglyMeasurable).mp hp).1
  have hπ_slice : ∀ᵐ s ∂volume.restrict (Ioo (-(4 * a ^ 2)) 0),
      IntegrableOn (fun x ↦ π (x, s)) B₂ volume := by
    have hprod : (volume : Measure Spacetime3).restrict (B₂ ×ˢ Ioo (-(4 * a ^ 2)) 0) =
        (volume.restrict B₂).prod (volume.restrict (Ioo (-(4 * a ^ 2)) 0)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    have hπ_m4 : AEStronglyMeasurable π
        ((volume.restrict B₂).prod (volume.restrict (Ioo (-(4 * a ^ 2)) 0))) := by
      rw [← hprod]
      exact hπ_m.mono_measure (Measure.restrict_mono hQ_sub le_rfl)
    have hp : Integrable (fun z ↦ |π z| ^ (3 / 2 : ℝ))
        ((volume.restrict B₂).prod (volume.restrict (Ioo (-(4 * a ^ 2)) 0))) := by
      rw [← hprod]
      exact hπ_int.mono_set hQ_sub
    have hsm : ∀ᵐ s ∂volume.restrict (Ioo (-(4 * a ^ 2)) 0),
        AEStronglyMeasurable (fun x ↦ π (x, s)) (volume.restrict B₂) :=
      ae_aestronglyMeasurable_slice hπ_m4
    have hsi : ∀ᵐ s ∂volume.restrict (Ioo (-(4 * a ^ 2)) 0),
        IntegrableOn (fun x ↦ |π (x, s)| ^ (3 / 2 : ℝ)) B₂ volume :=
      ((integrable_prod_iff' hp.aestronglyMeasurable).mp hp).1
    filter_upwards [hsm, hsi] with s hs_m hs_i
    refine integrableOn_of_rpow_ge_one hB₂_fin (by norm_num : (1 : ℝ) ≤ 3 / 2) hs_m ?_
    simpa only [Real.norm_eq_abs] using hs_i
  have hP_slice_loc : ∀ᵐ s ∂volume.restrict (Ioo (-(4 * a ^ 2)) 0),
      IntegrableOn (fun x ↦ P (x, s)) B₃ volume := by
    have hprod : (volume : Measure Spacetime3).restrict (B₃ ×ˢ Ioo (-(4 * a ^ 2)) 0) =
        (volume.restrict B₃).prod (volume.restrict (Ioo (-(4 * a ^ 2)) 0)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    have hPm4 : AEStronglyMeasurable P
        ((volume.restrict B₃).prod (volume.restrict (Ioo (-(4 * a ^ 2)) 0))) := by
      rwa [← hprod]
    filter_upwards [ae_aestronglyMeasurable_slice hPm4, hP_ae] with s hs_m ⟨hs_i, _⟩
    exact integrableOn_of_rpow_ge_one hB₃_fin (by norm_num : (1 : ℝ) ≤ 9 / 8) hs_m hs_i
  have hslice_t : ∀ᵐ s ∂volume.restrict (Ioo (-(2 * a ^ 2)) t),
      IsDistributionalDivFreeOn B₃ (fun x ↦ u (x, s)) ∧
      LocallyIntegrableOn (fun x ↦ ‖u (x, s)‖ ^ 2) B₃ volume ∧
      HasWeakVelGradOn B₃ (fun x ↦ u (x, s)) (fun x ↦ G (x, s)) ∧
      LocallyIntegrableOn (fun x ↦ velGradNormSq (G (x, s))) B₃ volume ∧
      LocallyIntegrableOn (fun x ↦ π (x, s)) B₃ volume ∧
      LocallyIntegrableOn (fun x ↦ P (x, s)) B₃ volume ∧
      ∀ θ : Vec3 → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ B₃ →
        ∫ x in B₃, π (x, s) • ∇ θ x = -∫ x in B₃, θ x • P (x, s) := by
    refine ae_restrict_of_ae_restrict_of_subset hI_sub4 ?_
    filter_upwards [hslice, hG_slice, hπ_slice, hP_slice_loc, hP_ae] with
      s ⟨hs_div, hs_u2, _, hs_wg⟩ hs_Gi hs_πi hs_Pi ⟨_, hs_Pibp⟩
    have hu_sq_i : IntegrableOn (fun x ↦ ‖u (x, s)‖ ^ 2) B₂ volume :=
      (memLp_two_iff_integrable_sq hs_u2.norm.aestronglyMeasurable).mp
        ((memLp_norm_iff hs_u2.aestronglyMeasurable).mpr hs_u2)
    exact ⟨hs_div.mono hB₃_sub2, (hu_sq_i.mono_set hB₃_sub2).locallyIntegrableOn,
      hs_wg.mono hB₃_sub2, (hs_Gi.mono_set hB₃_sub2).locallyIntegrableOn,
      (hs_πi.mono_set hB₃_sub2).locallyIntegrableOn, hs_Pi.locallyIntegrableOn, hs_Pibp⟩
  have hF_int : IntegrableOn F (B₃ ×ˢ Ioo (-(2 * a ^ 2)) t) volume := by
    have hB₃I_sub : B₃ ×ˢ Ioo (-(2 * a ^ 2)) t ⊆ B₂ ×ˢ Ioo t₁ 0 :=
      Set.prod_mono hB₃_sub2 (hI_sub4.trans (Ioo_subset_Ioo_left ht₁))
    have hB₃I_sub4 : B₃ ×ˢ Ioo (-(2 * a ^ 2)) t ⊆ B₂ ×ˢ Ioo (-(4 * a ^ 2)) 0 :=
      Set.prod_mono hB₃_sub2 hI_sub4
    have hB₃I_subP : B₃ ×ˢ Ioo (-(2 * a ^ 2)) t ⊆ B₃ ×ˢ Ioo (-(4 * a ^ 2)) 0 :=
      Set.prod_mono Subset.rfl hI_sub4
    have hu_m3 : AEStronglyMeasurable u (volume.restrict (B₃ ×ˢ Ioo (-(2 * a ^ 2)) t)) :=
      hu_m.mono_measure (Measure.restrict_mono hB₃I_sub le_rfl)
    have hG_m3 : AEStronglyMeasurable G (volume.restrict (B₃ ×ˢ Ioo (-(2 * a ^ 2)) t)) :=
      hG_m.mono_measure (Measure.restrict_mono hB₃I_sub4 le_rfl)
    have hP_m3 : AEStronglyMeasurable P (volume.restrict (B₃ ×ˢ Ioo (-(2 * a ^ 2)) t)) :=
      hP_m.mono_measure (Measure.restrict_mono hB₃I_subP le_rfl)
    have hF_meas : AEStronglyMeasurable F
        ((volume.restrict B₃).prod (volume.restrict (Ioo (-(2 * a ^ 2)) t))) :=
      (aestronglyMeasurable_cutoffForcing ha measurableSet_Ioo hu_m3 hG_m3 hP_m3).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have hprod_t : (volume : Measure Spacetime3).restrict (B₃ ×ˢ Ioo (-(2 * a ^ 2)) t) =
        (volume.restrict B₃).prod (volume.restrict (Ioo (-(2 * a ^ 2)) t)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [IntegrableOn, hprod_t]
    refine (integrable_prod_iff' hF_meas).mpr ⟨?_, ?_⟩
    · refine ae_restrict_of_ae_restrict_of_subset hI_sub2 ?_
      exact hF_slice.mono fun s ⟨_, hint⟩ ↦ hint.integrableOn
    · have hF_s_int : IntegrableOn (fun s ↦ ‖sliceToLp F s‖ ^ (9 / 8 : ℝ))
          (Ioo (-(2 * a ^ 2)) t) volume := by
        have hm_lp : AEStronglyMeasurable (fun s ↦ ‖sliceToLp F s‖ ^ (9 / 8 : ℝ))
            (volume.restrict (Ioo (-(2 * a ^ 2)) t)) :=
          ((continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 9 / 8))).comp
            continuous_norm).comp_aestronglyMeasurable
            (hF_m.mono_measure (Measure.restrict_mono hI_sub2 le_rfl))
        have hfin_I : volume (Ioo (-(2 * a ^ 2)) t) ≠ ⊤ := measure_Ioo_lt_top.ne
        refine ((integrableOn_const hfin_I :
            IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (-(2 * a ^ 2)) t) volume).add
            (hF_int_lp.mono_set hI_sub2)).mono' hm_lp
            (Eventually.of_forall fun s ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        dsimp only [Pi.add_apply]
        rcases le_or_gt ‖sliceToLp F s‖ 1 with hle | hlt
        · have h1 : ‖sliceToLp F s‖ ^ (9 / 8 : ℝ) ≤ 1 :=
            Real.rpow_le_one (norm_nonneg _) hle (by norm_num)
          linarith [Real.rpow_nonneg (norm_nonneg (sliceToLp F s)) (3 / 2 : ℝ)]
        · have h2 : ‖sliceToLp F s‖ ^ (9 / 8 : ℝ) ≤ ‖sliceToLp F s‖ ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlt.le (by norm_num)
          linarith
      have h_slice_m : AEStronglyMeasurable (fun s ↦ ∫ x in B₃, ‖F (x, s)‖)
          (volume.restrict (Ioo (-(2 * a ^ 2)) t)) :=
        hF_meas.norm.prod_swap.integral_prod_right'
      have hfin_I : volume (Ioo (-(2 * a ^ 2)) t) ≠ ⊤ := measure_Ioo_lt_top.ne
      refine ((integrableOn_const hfin_I :
          IntegrableOn (fun _ : ℝ ↦ volume.real B₃) (Ioo (-(2 * a ^ 2)) t) volume).add
          hF_s_int).mono' h_slice_m ?_
      refine ae_restrict_of_ae_restrict_of_subset hI_sub2 ?_
      filter_upwards [hF_slice] with s ⟨hmp, hint⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      dsimp only [Pi.add_apply]
      have h_int_rpow : Integrable (fun x ↦ ‖F (x, s)‖ ^ (9 / 8 : ℝ)) volume := by
        have heq := sliceToLp_ae_eq hmp
        have hL : Integrable (fun x ↦ ‖(sliceToLp F s : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ)) volume := by
          simpa only [p98_toReal] using
            ((Lp.memLp (sliceToLp F s)).integrable_norm_rpow p98_ne_zero p98_ne_top)
        exact hL.congr (heq.mono fun x hx ↦ congr_arg (fun v : Vec3 ↦ ‖v‖ ^ (9 / 8 : ℝ)) hx)
      have h1 : ∫ x in B₃, ‖F (x, s)‖ ≤ ∫ x in B₃, (1 + ‖F (x, s)‖ ^ (9 / 8 : ℝ)) := by
        refine setIntegral_mono hint.norm.integrableOn
          ((integrableOn_const hB₃_fin).add h_int_rpow.integrableOn) fun x ↦ ?_
        dsimp only [Pi.add_apply]
        rcases le_or_gt ‖F (x, s)‖ 1 with hle | hlt
        · linarith [Real.rpow_nonneg (norm_nonneg (F (x, s))) (9 / 8 : ℝ)]
        · linarith [Real.self_le_rpow_of_one_le hlt.le (by norm_num : (1 : ℝ) ≤ 9 / 8)]
      have h2 : ∫ x in B₃, (1 + ‖F (x, s)‖ ^ (9 / 8 : ℝ)) =
          volume.real B₃ + ∫ x in B₃, ‖F (x, s)‖ ^ (9 / 8 : ℝ) := by
        rw [integral_add (integrableOn_const hB₃_fin) h_int_rpow.integrableOn,
          setIntegral_const, smul_eq_mul, mul_one]
      have h3 : ∫ x in B₃, ‖F (x, s)‖ ^ (9 / 8 : ℝ) ≤ ∫ x, ‖F (x, s)‖ ^ (9 / 8 : ℝ) :=
        setIntegral_le_integral h_int_rpow
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      have h4 : ∫ x, ‖F (x, s)‖ ^ (9 / 8 : ℝ) = ‖sliceToLp F s‖ ^ (9 / 8 : ℝ) := by
        rw [norm_p98_rpow_eq]
        exact integral_congr_ae
          ((sliceToLp_ae_eq hmp).symm.mono fun x hx ↦
            congr_arg (fun v : Vec3 ↦ ‖v‖ ^ (9 / 8 : ℝ)) hx)
      linarith
  have hpair_eq : ∀ φ : Vec3 → Vec3, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, ⟪cutoffVel a ha u (x, t), φ x⟫ =
        ∫ x, ⟪(heatDuhamelLp (-(2 * a ^ 2)) (sliceToLp F) t : Vec3 → Vec3) x, φ x⟫ := by
    intro φ hφ hφ_cs
    have hid : ∀ n : ℕ,
        let ε := (a ^ 2 / 9) / ((n : ℝ) + 1)
        IntegrableOn (fun s ↦ timeBumpNormed t ε (by positivity) s *
          ∫ x in unitBall (3 * a / 2),
            ⟪cutoffVel a ha u (x, s),
              (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫)
          (Ioo (-(2 * a ^ 2)) t) volume ∧
        (∫ s in Ioo (-(2 * a ^ 2)) t, timeBumpNormed t ε (by positivity) s *
          ∫ x in unitBall (3 * a / 2),
            ⟪cutoffVel a ha u (x, s),
              (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫) =
          ∫ s in Ioo (-(2 * a ^ 2)) t, timeCutoff t ε (by positivity) s *
            ∫ x, ⟪F (x, s),
              (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫ := fun n ↦ by
      have hid0 := cutoff_backHeat_identity hB₃_open ht.2
        (by positivity : 0 < (a ^ 2 / 9) / ((n : ℝ) + 1))
        hχ_cd hχ_cs hχ_sub hη_cd hη_cs hη_sub hmom_t hslice_t hF_int hφ hφ_cs
      have heq_in : ∀ s, (∫ x, ⟪cutoffVel a ha u (x, s),
          (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫) =
          ∫ x in unitBall (3 * a / 2), ⟪cutoffVel a ha u (x, s),
            (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫ := fun s ↦
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [cutoffVel_eq_zero_of_notMem_ball ha u hx, inner_zero_left]).symm
      have hw_def : localizedVel (spatialCutoffBump a ha) (timeCutoffBump a ha) u =
          cutoffVel a ha u := rfl
      have hF_def : localizedHeatForcing (spatialCutoffBump a ha) (timeCutoffBump a ha) u G P =
          F := rfl
      rw [hw_def, hF_def] at hid0
      simpa only [heq_in] using hid0
    have hu2 : ∀ᵐ s ∂volume.restrict (Ioo (-(4 * a ^ 2)) 0),
        MemLp (fun x ↦ u (x, s)) 2 (volume.restrict (unitBall (2 * a))) ∧
        (∫ x in unitBall (2 * a), ‖u (x, s)‖ ^ 2) ≤ 2 * a * M :=
      hslice.mono fun _ ⟨_, hm, hle, _⟩ ↦ ⟨hm, hle⟩
    have hlhs := tendsto_cutoff_backHeat_lhs ha ht₁ ht hweak hu2 hφ hφ_cs
      (fun n ↦ (hid n).1)
    have hrhs := tendsto_cutoff_backHeat_rhs ha ht hF_m hF_int_lp hF_slice hφ.continuous hφ_cs
    exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ ((hid n).2).symm)
  have hcoord : ∀ i : Fin 3,
      (fun x ↦ cutoffVel a ha u (x, t) i) =ᵐ[volume]
        fun x ↦ (heatDuhamelLp (-(2 * a ^ 2)) (sliceToLp F) t : Vec3 → Vec3) x i := by
    intro i
    have hL_loc : LocallyIntegrable (fun x ↦ cutoffVel a ha u (x, t) i) volume :=
      ((proj i : Vec3 →L[ℝ] ℝ).integrable_comp hw_int).locallyIntegrable
    have hR_loc : LocallyIntegrable
        (fun x ↦ (heatDuhamelLp (-(2 * a ^ 2)) (sliceToLp F) t : Vec3 → Vec3) x i) volume :=
      fun x ↦ let ⟨s, hs, hi⟩ := hDuh_loc x; ⟨s, hs, (proj i : Vec3 →L[ℝ] ℝ).integrable_comp hi⟩
    refine ae_eq_of_integral_contDiff_smul_eq hL_loc hR_loc fun θ hθ hθ_cs ↦ ?_
    let φ : Vec3 → Vec3 := fun x ↦ θ x • EuclideanSpace.single i 1
    have hφ_cd : ContDiff ℝ ∞ φ := hθ.smul contDiff_const
    have hφ_cs : HasCompactSupport φ := hθ_cs.smul_right
    have heq := hpair_eq φ hφ_cd hφ_cs
    have hL : (fun x ↦ θ x • cutoffVel a ha u (x, t) i) =
        fun x ↦ ⟪cutoffVel a ha u (x, t), φ x⟫ := funext fun x ↦ by
      simp [φ, real_inner_smul_right, EuclideanSpace.inner_single_right, smul_eq_mul]
    have hR : (fun x ↦ θ x • (heatDuhamelLp (-(2 * a ^ 2)) (sliceToLp F) t : Vec3 → Vec3) x i) =
        fun x ↦ ⟪(heatDuhamelLp (-(2 * a ^ 2)) (sliceToLp F) t : Vec3 → Vec3) x, φ x⟫ :=
      funext fun x ↦ by
        simp [φ, real_inner_smul_right, EuclideanSpace.inner_single_right, smul_eq_mul]
    rw [hL, hR]; exact heq
  have hall : ∀ᵐ x ∂volume, ∀ i : Fin 3,
      cutoffVel a ha u (x, t) i =
        (heatDuhamelLp (-(2 * a ^ 2)) (sliceToLp F) t : Vec3 → Vec3) x i :=
    ae_all_iff.mpr hcoord
  filter_upwards [hall] with x hx
  ext i; exact hx i

/-! ### Uniform-in-time $L^{9/8}(B_a)$ compactness on a single cylinder -/

/-- **Uniform-in-time $L^{9/8}(B_a)$ compactness** on $[-a^2, 0]$: given suitable weak solutions
$(u_k, \pi_k)$ on $B_{2a} \times (-T_k, 0)$ with $4a^2 \le T_k$ and uniform scaled-energy bound
$A + C + D + E \le M$ on $Q_{2a}$, there exist a strictly increasing subsequence $\varphi$ and a
continuous curve $g \in C([-a^2, 0], L^{9/8}(\mathbb{R}^3; \mathbb{R}^3))$ such that
$u_{\varphi(k)}(\cdot, t) \to g(t)$ uniformly for $t \in [-a^2, 0]$ in $L^{9/8}(B_a)$. -/
theorem exists_subseq_uniform_l98_on_ball {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    {T : ℕ → ℝ} {u : ℕ → Spacetime3 → Vec3} {π : ℕ → Spacetime3 → ℝ}
    (hT : ∀ k, 4 * a ^ 2 ≤ T k)
    (hsw : ∀ k, IsSuitableWeakSolutionOn (unitBall (2 * a)) (-T k) 0 (u k) (π k))
    (hbdd : ∀ k, HasSliceL2BoundOn (u k) (0, 0) (2 * a) ∧
      scaledEnergyA (u k) (0, 0) (2 * a) + scaledL3VelC (u k) (0, 0) (2 * a) +
        scaledPressureD (π k) (0, 0) (2 * a) + scaledDirichletE (u k) (0, 0) (2 * a) ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : C(Icc (-(a ^ 2)) 0, Lp Vec3 p98 (volume : Measure Vec3))),
      StrictMono φ ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ (t : ℝ) (ht : t ∈ Icc (-(a ^ 2)) 0),
        IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - (g ⟨t, ht⟩ : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ))
          (unitBall a) volume ∧
        (∫ x in unitBall a,
          ‖u (φ k) (x, t) - (g ⟨t, ht⟩ : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ)) < ε) := by
  obtain ⟨M_F, hMF_nn, hrep⟩ := exists_heatDuhamel_rep ha M hM
  have hchoose : ∀ k, ∃ F_Lp : ℝ → Lp Vec3 p98 (volume : Measure Vec3),
      AEStronglyMeasurable F_Lp (volume.restrict (Ioo (-(2 * a ^ 2)) 0)) ∧
      IntegrableOn (fun s ↦ ‖F_Lp s‖ ^ (3 / 2 : ℝ)) (Ioo (-(2 * a ^ 2)) 0) volume ∧
      (∫ s in Ioo (-(2 * a ^ 2)) 0, ‖F_Lp s‖ ^ (3 / 2 : ℝ)) ≤ M_F ∧
      ∀ t ∈ Icc (-(a ^ 2)) 0,
        (fun x ↦ cutoffVel a ha (u k) (x, t)) =ᵐ[volume]
          (heatDuhamelLp (-(2 * a ^ 2)) F_Lp t : Vec3 → Vec3) :=
    fun k ↦ hrep (by linarith [hT k]) (hsw k) (hbdd k).1 (hbdd k).2
  choose F_Lp hF_m hF_int hF_bd hF_eq using hchoose
  have hsupp : ∀ k, ∀ t ∈ Icc (-(a ^ 2)) 0,
      ∀ᵐ x ∂volume, x ∉ unitBall (3 * a / 2) →
        (heatDuhamelLp (-(2 * a ^ 2)) (F_Lp k) t : Vec3 → Vec3) x = 0 := by
    intro k t ht
    filter_upwards [hF_eq k t ht] with x hx hnot
    rw [← hx, cutoffVel_eq_zero_of_notMem_ball ha (u k) hnot]
  obtain ⟨φ, g, hφ_mono, hunif⟩ := exists_subseq_tendstoUniformly_heatDuhamelLp
    (a := a) (t₀ := -(2 * a ^ 2)) (by linarith [sq_pos_of_pos ha]) hMF_nn
    hF_m hF_int hF_bd hsupp
  refine ⟨φ, g, hφ_mono, fun ε hε ↦ ?_⟩
  let δ : ℝ := ε ^ (8 / 9 : ℝ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hε _
  have hdist := Metric.tendstoUniformly_iff.mp hunif δ hδ
  refine hdist.mono fun k hk t ht ↦ ?_
  let d_Lp : Lp Vec3 p98 (volume : Measure Vec3) :=
    heatDuhamelLp (-(2 * a ^ 2)) (F_Lp (φ k)) t - g ⟨t, ht⟩
  have hnorm_lt : ‖d_Lp‖ < δ := by
    have h := hk ⟨t, ht⟩
    rwa [dist_comm, dist_eq_norm] at h
  have hEq_ball : (fun x ↦ ‖u (φ k) (x, t) - (g ⟨t, ht⟩ : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ))
      =ᵐ[volume.restrict (unitBall a)]
      fun x ↦ ‖(d_Lp : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ) := by
    have hB_m : MeasurableSet (unitBall a) := by
      rw [unitBall_def]; exact (isOpen_euclidBall _ _).measurableSet
    have h1 := ae_restrict_of_ae (s := unitBall a) (hF_eq (φ k) t ht)
    have h2 := ae_restrict_of_ae (s := unitBall a)
      (Lp.coeFn_sub (heatDuhamelLp (-(2 * a ^ 2)) (F_Lp (φ k)) t) (g ⟨t, ht⟩))
    filter_upwards [ae_restrict_mem hB_m, h1, h2] with x hx hcut hsub
    dsimp only [d_Lp]
    rw [hsub, Pi.sub_apply, ← hcut, cutoffVel_eq_of_mem ha (u (φ k)) hx ht]
  have hd_int : Integrable (fun x ↦ ‖(d_Lp : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ)) volume :=
    (memLp_p98_iff_integrable (Lp.aestronglyMeasurable d_Lp)).mp (Lp.memLp d_Lp)
  have hInt : IntegrableOn
      (fun x ↦ ‖u (φ k) (x, t) - (g ⟨t, ht⟩ : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ))
      (unitBall a) volume :=
    hd_int.integrableOn.congr_fun_ae hEq_ball.symm
  refine ⟨hInt, ?_⟩
  calc ∫ x in unitBall a, ‖u (φ k) (x, t) - (g ⟨t, ht⟩ : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ)
      = ∫ x in unitBall a, ‖(d_Lp : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ) :=
        integral_congr_ae hEq_ball
    _ ≤ ∫ x, ‖(d_Lp : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ) :=
        setIntegral_le_integral hd_int
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    _ = ‖d_Lp‖ ^ (9 / 8 : ℝ) := (norm_p98_rpow_eq d_Lp).symm
    _ < δ ^ (9 / 8 : ℝ) :=
        Real.rpow_lt_rpow (norm_nonneg _) hnorm_lt (by norm_num)
    _ = ε := by
        dsimp [δ]; rw [← Real.rpow_mul hε.le]; norm_num

/-- **Uniform-in-time $L^{9/8}(B_a)$ Cauchy extraction** (even when the hypotheses hold only
eventually in $k$): yields a strictly increasing subsequence $\varphi$ whose slices
$u_{\varphi(k)}(\cdot, t)$ are uniformly Cauchy on $[-a^2, 0]$ in $L^{9/8}(B_a)$ — a property
automatically inherited by every further subsequence. -/
theorem exists_subseq_uniform_l98_cauchy_on_ball {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    {T : ℕ → ℝ} {u : ℕ → Spacetime3 → Vec3} {π : ℕ → Spacetime3 → ℝ}
    (hT : ∀ᶠ k in atTop, 4 * a ^ 2 ≤ T k)
    (hsw : ∀ᶠ k in atTop, IsSuitableWeakSolutionOn (unitBall (2 * a)) (-T k) 0 (u k) (π k))
    (hbdd : ∀ᶠ k in atTop, HasSliceL2BoundOn (u k) (0, 0) (2 * a) ∧
      scaledEnergyA (u k) (0, 0) (2 * a) + scaledL3VelC (u k) (0, 0) (2 * a) +
        scaledPressureD (π k) (0, 0) (2 * a) + scaledDirichletE (u k) (0, 0) (2 * a) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N, ∀ t ∈ Icc (-(a ^ 2)) 0,
        IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - u (φ l) (x, t)‖ ^ (9 / 8 : ℝ))
          (unitBall a) volume ∧
        (∫ x in unitBall a, ‖u (φ k) (x, t) - u (φ l) (x, t)‖ ^ (9 / 8 : ℝ)) < ε := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hT.and (hsw.and hbdd))
  let T' : ℕ → ℝ := fun k ↦ T (k + K₀)
  let u' : ℕ → Spacetime3 → Vec3 := fun k ↦ u (k + K₀)
  let π' : ℕ → Spacetime3 → ℝ := fun k ↦ π (k + K₀)
  obtain ⟨ψ, g, hψ_mono, hunif⟩ := exists_subseq_uniform_l98_on_ball ha hM (T := T') (u := u')
    (π := π') (fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).1)
    (fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2.1)
    (fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2.2)
  let φ : ℕ → ℕ := fun k ↦ ψ k + K₀
  have hφ_mono : StrictMono φ := fun i j hij ↦ Nat.add_lt_add_right (hψ_mono hij) K₀
  refine ⟨φ, hφ_mono, fun ε hε ↦ ?_⟩
  let η : ℝ := ε / (2 * (2 : ℝ) ^ (9 / 8 : ℝ))
  have hη : 0 < η := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif η hη)
  refine ⟨N, fun k hk l hl t ht ↦ ?_⟩
  obtain ⟨hik, hlk⟩ := hN k hk t ht
  obtain ⟨hil, hll⟩ := hN l hl t ht
  have hB_m : MeasurableSet (unitBall a) := by
    rw [unitBall_def]; exact (isOpen_euclidBall _ _).measurableSet
  -- AEStronglyMeasurable of difference on unitBall a from LocallyIntegrableOn.
  have hsw_k := (hK₀ (φ k) (Nat.le_add_left K₀ (ψ k))).2.1
  have hsw_l := (hK₀ (φ l) (Nat.le_add_left K₀ (ψ l))).2.1
  have hTk := (hK₀ (φ k) (Nat.le_add_left K₀ (ψ k))).1
  have hTl := (hK₀ (φ l) (Nat.le_add_left K₀ (ψ l))).1
  have hloc_k := (isSuitableWeakSolutionOn_iff.mp hsw_k).2.2.2.2.2.1 t
    ⟨by linarith [hTk, ht.1, sq_pos_of_pos ha], ht.2⟩
  have hloc_l := (isSuitableWeakSolutionOn_iff.mp hsw_l).2.2.2.2.2.1 t
    ⟨by linarith [hTl, ht.1, sq_pos_of_pos ha], ht.2⟩
  have hB_sub : unitBall a ⊆ unitBall (2 * a) := by
    rw [unitBall_def, unitBall_def, euclidBall_def, euclidBall_def]
    exact ball_subset_ball (by linarith)
  have hB_cpt : IsCompact (closedBall (0 : Vec3) a) := isCompact_closedBall _ _
  have hB_sub_cl : closedBall (0 : Vec3) a ⊆ unitBall (2 * a) := by
    rw [unitBall_def, euclidBall_def]; exact closedBall_subset_ball (by linarith)
  have huk_m : AEStronglyMeasurable (fun x ↦ u (φ k) (x, t)) (volume.restrict (unitBall a)) :=
    ((hloc_k.integrableOn_compact_subset hB_sub_cl hB_cpt).mono_set
      (by rw [unitBall_def, euclidBall_def]; exact ball_subset_closedBall)).aestronglyMeasurable
  have hul_m : AEStronglyMeasurable (fun x ↦ u (φ l) (x, t)) (volume.restrict (unitBall a)) :=
    ((hloc_l.integrableOn_compact_subset hB_sub_cl hB_cpt).mono_set
      (by rw [unitBall_def, euclidBall_def]; exact ball_subset_closedBall)).aestronglyMeasurable
  have hdiff_m : AEStronglyMeasurable
      (fun x ↦ ‖u (φ k) (x, t) - u (φ l) (x, t)‖ ^ (9 / 8 : ℝ))
      (volume.restrict (unitBall a)) :=
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 8)).comp_aestronglyMeasurable
      (huk_m.sub hul_m).norm)
  have hpw : ∀ x : Vec3, ‖u (φ k) (x, t) - u (φ l) (x, t)‖ ^ (9 / 8 : ℝ) ≤
      (2 : ℝ) ^ (9 / 8 : ℝ) *
        (‖u (φ k) (x, t) - (g ⟨t, ht⟩ : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ) +
          ‖u (φ l) (x, t) - (g ⟨t, ht⟩ : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ)) := by
    intro x
    let a₁ : ℝ := ‖u (φ k) (x, t) - (g ⟨t, ht⟩ : Vec3 → Vec3) x‖
    let a₂ : ℝ := ‖u (φ l) (x, t) - (g ⟨t, ht⟩ : Vec3 → Vec3) x‖
    have htri : ‖u (φ k) (x, t) - u (φ l) (x, t)‖ ≤ a₁ + a₂ := by
      have h := norm_sub_le (u (φ k) (x, t) - (g ⟨t, ht⟩ : Vec3 → Vec3) x)
        (u (φ l) (x, t) - (g ⟨t, ht⟩ : Vec3 → Vec3) x)
      simpa [a₁, a₂, sub_sub_sub_cancel_right] using h
    have hle1 : (‖u (φ k) (x, t) - u (φ l) (x, t)‖) ^ (9 / 8 : ℝ) ≤ (a₁ + a₂) ^ (9 / 8 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) htri (by norm_num)
    have hle2 : (a₁ + a₂) ^ (9 / 8 : ℝ) ≤
        (2 : ℝ) ^ (9 / 8 : ℝ) * (a₁ ^ (9 / 8 : ℝ) + a₂ ^ (9 / 8 : ℝ)) := by
      let m := max a₁ a₂
      have hm1 : a₁ ≤ m := le_max_left _ _
      have hm2 : a₂ ≤ m := le_max_right _ _
      have h1 : 0 ≤ a₁ := norm_nonneg _
      have h2 : 0 ≤ a₂ := norm_nonneg _
      have hm_nn : 0 ≤ m := h1.trans hm1
      have hmp : m ^ (9 / 8 : ℝ) ≤ a₁ ^ (9 / 8 : ℝ) + a₂ ^ (9 / 8 : ℝ) := by
        rcases le_total a₁ a₂ with h | h
        · rw [show m = a₂ from max_eq_right h]
          linarith [Real.rpow_nonneg h1 (9 / 8 : ℝ)]
        · rw [show m = a₁ from max_eq_left h]
          linarith [Real.rpow_nonneg h2 (9 / 8 : ℝ)]
      calc (a₁ + a₂) ^ (9 / 8 : ℝ)
          ≤ (2 * m) ^ (9 / 8 : ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ = 2 ^ (9 / 8 : ℝ) * m ^ (9 / 8 : ℝ) := Real.mul_rpow (by norm_num) hm_nn
        _ ≤ 2 ^ (9 / 8 : ℝ) * (a₁ ^ (9 / 8 : ℝ) + a₂ ^ (9 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hmp (Real.rpow_nonneg (by norm_num) _)
    exact hle1.trans hle2
  have hdom : IntegrableOn (fun x ↦ (2 : ℝ) ^ (9 / 8 : ℝ) *
      (‖u (φ k) (x, t) - (g ⟨t, ht⟩ : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ) +
        ‖u (φ l) (x, t) - (g ⟨t, ht⟩ : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ)))
      (unitBall a) volume :=
    (hik.add hil).const_mul _
  have hint_kl : IntegrableOn
      (fun x ↦ ‖u (φ k) (x, t) - u (φ l) (x, t)‖ ^ (9 / 8 : ℝ)) (unitBall a) volume :=
    hdom.mono' hdiff_m (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hpw x)
  refine ⟨hint_kl, ?_⟩
  calc ∫ x in unitBall a, ‖u (φ k) (x, t) - u (φ l) (x, t)‖ ^ (9 / 8 : ℝ)
      ≤ ∫ x in unitBall a, (2 : ℝ) ^ (9 / 8 : ℝ) *
          (‖u (φ k) (x, t) - (g ⟨t, ht⟩ : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ) +
            ‖u (φ l) (x, t) - (g ⟨t, ht⟩ : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ)) :=
        setIntegral_mono_on hint_kl hdom hB_m fun x _ ↦ hpw x
    _ = (2 : ℝ) ^ (9 / 8 : ℝ) *
          ((∫ x in unitBall a, ‖u (φ k) (x, t) - (g ⟨t, ht⟩ : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ)) +
            (∫ x in unitBall a, ‖u (φ l) (x, t) - (g ⟨t, ht⟩ : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ))) := by
        rw [integral_const_mul, integral_add hik hil]
    _ < (2 : ℝ) ^ (9 / 8 : ℝ) * (η + η) :=
        mul_lt_mul_of_pos_left (add_lt_add hlk hll) (by positivity)
    _ = ε := by
        dsimp [η]
        have hpos : (2 : ℝ) ^ (9 / 8 : ℝ) ≠ 0 := by positivity
        field_simp; ring

end PaperLib.Analysis.IncompressibleNavierStokesRegularity

end
