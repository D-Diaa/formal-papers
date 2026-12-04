/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.PovznerSymm

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatially Homogeneous 3D Boltzmann Equation: Uniform Povzner Moment Propagation

Finite-time inductive $L^1_p(\mathbb{R}^3)$ ($p > 2$) moment bootstrapping and global-in-time,
kernel-uniform Povzner moment propagation under standard Lean axioms for nonnegative
kinetic-energy-preserving weak solutions of the spatially homogeneous Boltzmann equation on
$\mathbb{R}^3$ (`PaperLib.Analysis.PDE.HomogeneousBoltzmann.VelSpace3`).

## Main declarations

* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.memWeightedVelL1_of_isWeakHomogBoltzmannSol`:
  finite-time $L^1_p(\mathbb{R}^3)$ moment propagation and local boundedness on $[0, T]$ for any
  non-cutoff hard-potential kernel.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.povzner_uniform_moment_bound`: global-in-time
  $L^1_p(\mathbb{R}^3)$ moment bound uniform across any
  $(\gamma_0, c_0, \kappa_0)$-uniformly coercive hard-potential kernel class.

## References

* C. Cercignani, *The Boltzmann Equation and Its Applications*, Springer, 1988,
  `doi:10.1007/978-1-4612-1039-9`.
* C. Cercignani, R. Illner, and M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  Springer, 1994, `doi:10.1007/978-1-4419-8524-8`.
* L. Desvillettes, *Some applications of the method of moments for the homogeneous Boltzmann and
  Kac equations*, Arch. Ration. Mech. Anal. (1993), `doi:10.1007/bf00375586`.
* T. Elmroth, *Global boundedness of moments of solutions of the Boltzmann equation for forces
  of infinite range*, Arch. Ration. Mech. Anal. (1983), `doi:10.1007/bf00251722`.
* X. Lu and C. Mouhot, *On measure solutions of the Boltzmann equation, part I: Moment
  production and stability estimates*, J. Differential Equations 252 (2012), no. 4, 3305–3363,
  `doi:10.1016/j.jde.2011.10.021`.
* S. Mischler and B. Wennberg, *On the spatially homogeneous Boltzmann equation*,
  Ann. Inst. H. Poincaré C Anal. Non Linéaire 16 (1999), no. 4, 467–501,
  `doi:10.1016/s0294-1449(99)80025-0`.
* A. Ya. Povzner, *On the Boltzmann equation in the kinetic theory of gases*, Mat. Sb. (1962).
* C. Villani, *A Review of Mathematical Topics in Collisional Kinetic Theory*, Handbook of
  Mathematical Fluid Dynamics, Vol. I, Elsevier, 2002, `doi:10.1016/s1874-5792(02)80004-0`.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace PaperLib.Analysis.PDE.HomogeneousBoltzmann

/-! ### 1. Integral Grönwall inequalities and monotone convergence of moments -/

private lemma integral_exp_mul_Ioc {a b c : ℝ} (hab : a ≤ b) :
    ∫ s in Ioc a b, c * Real.exp (c * s) = Real.exp (c * b) - Real.exp (c * a) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun x ↦ Real.exp (c * x)) (c * Real.exp (c * s)) s := fun s _ ↦ by
    simpa [mul_comm] using (HasDerivAt.const_mul c (hasDerivAt_id s)).exp
  have hint : IntervalIntegrable (fun s ↦ c * Real.exp (c * s)) volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma integral_exp_sub_Ioc {a b K t : ℝ} (hab : a ≤ b) :
    ∫ s in Ioc a b, K * Real.exp (K * (t - s)) =
      Real.exp (K * (t - a)) - Real.exp (K * (t - b)) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun x ↦ -Real.exp (K * (t - x))) (K * Real.exp (K * (t - s))) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun x ↦ K * (t - x)) (-K) s := by
      simpa using HasDerivAt.const_mul K ((hasDerivAt_const s t).sub (hasDerivAt_id s))
    convert h1.exp.neg using 1
    ring
  have hint : IntervalIntegrable (fun s ↦ K * Real.exp (K * (t - s))) volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma gronwall_of_le_add_setIntegral_Ioc {T K u₀ : ℝ} (hK : 0 < K)
    {u : ℝ → ℝ} (hu_int : IntegrableOn u (Ioc 0 T) volume)
    (hu_le : ∀ s ∈ Icc 0 T, u s ≤ u₀ + K * ∫ τ in Ioc 0 s, u τ) :
    ∀ t ∈ Icc 0 T, u t ≤ Real.exp (K * t) * u₀ := by
  intro t ht
  have hut : IntegrableOn u (Ioc 0 t) volume :=
    hu_int.mono_set (Ioc_subset_Ioc_right ht.2)
  set μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hexp_int : Integrable (fun s : ℝ ↦ K * Real.exp (K * (t - s))) μ := by
    change IntegrableOn _ (Ioc 0 t) volume
    have hcont : Continuous fun s : ℝ ↦ K * Real.exp (K * (t - s)) := by fun_prop
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hprod_base : Integrable
      (fun p : ℝ × ℝ ↦ (K * Real.exp (K * (t - p.1))) * (K * u p.2)) (μ.prod μ) :=
    hexp_int.mul_prod (hut.integrable.const_mul K)
  let tri : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have htri_meas : MeasurableSet tri := isClosed_le continuous_snd continuous_fst |>.measurableSet
  set G : ℝ × ℝ → ℝ :=
    tri.indicator (fun p ↦ (K * Real.exp (K * (t - p.1))) * (K * u p.2))
  have hG_int : Integrable G (μ.prod μ) := hprod_base.indicator htri_meas
  have h_lhs_slice : ∀ s ∈ Ioc 0 t,
      ∫ τ, G (s, τ) ∂μ = K * Real.exp (K * (t - s)) * (K * ∫ τ in Ioc 0 s, u τ) := by
    intro s hs
    have h_ind : ∀ τ ∈ Ioc 0 t,
        G (s, τ) = (Ioc 0 s).indicator (fun τ ↦ K * Real.exp (K * (t - s)) * (K * u τ)) τ := by
      intro τ hτ
      dsimp only [G]
      by_cases hle : τ ≤ s
      · rw [indicator_of_mem (show (s, τ) ∈ tri from hle),
          indicator_of_mem (mem_Ioc.mpr ⟨hτ.1, hle⟩)]
      · have hnot1 : (s, τ) ∉ tri := hle
        have hnot2 : τ ∉ Ioc 0 s := fun h ↦ hle h.2
        rw [indicator_of_notMem hnot1, indicator_of_notMem hnot2]
    calc
      ∫ τ, G (s, τ) ∂μ
          = ∫ τ in Ioc 0 t,
              (Ioc 0 s).indicator (fun τ ↦ K * Real.exp (K * (t - s)) * (K * u τ)) τ :=
            setIntegral_congr_fun measurableSet_Ioc h_ind
      _ = ∫ τ in (Ioc 0 t) ∩ (Ioc 0 s), K * Real.exp (K * (t - s)) * (K * u τ) := by
            rw [setIntegral_indicator measurableSet_Ioc, inter_comm]
      _ = ∫ τ in Ioc 0 s, K * Real.exp (K * (t - s)) * (K * u τ) := by
            rw [Ioc_inter_Ioc, max_self, min_eq_right hs.2]
      _ = K * Real.exp (K * (t - s)) * (K * ∫ τ in Ioc 0 s, u τ) := by
            rw [integral_const_mul, integral_const_mul]
  have h_rhs_slice : ∀ τ ∈ Ioc 0 t,
      ∫ s, G (s, τ) ∂μ = (Real.exp (K * (t - τ)) - 1) * (K * u τ) := by
    intro τ hτ
    have h_ind : ∀ s ∈ Ioc 0 t,
        G (s, τ) = (Ici τ).indicator (fun s ↦ (K * Real.exp (K * (t - s))) * (K * u τ)) s := by
      intro s _
      dsimp only [G]
      by_cases hle : τ ≤ s
      · rw [indicator_of_mem (show (s, τ) ∈ tri from hle), indicator_of_mem (mem_Ici.mpr hle)]
      · have hnot1 : (s, τ) ∉ tri := hle
        have hnot2 : s ∉ Ici τ := hle
        rw [indicator_of_notMem hnot1, indicator_of_notMem hnot2]
    calc
      ∫ s, G (s, τ) ∂μ
          = ∫ s in Ioc 0 t,
              (Ici τ).indicator (fun s ↦ (K * Real.exp (K * (t - s))) * (K * u τ)) s :=
            setIntegral_congr_fun measurableSet_Ioc h_ind
      _ = ∫ s in (Ioc 0 t) ∩ (Ici τ), (K * Real.exp (K * (t - s))) * (K * u τ) := by
            rw [setIntegral_indicator measurableSet_Ici, inter_comm]
      _ = ∫ s in Icc τ t, (K * Real.exp (K * (t - s))) * (K * u τ) := by
            have hset : Ioc 0 t ∩ Ici τ = Icc τ t := by
              ext s
              simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
              exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨lt_of_lt_of_le hτ.1 h.1, h.2⟩, h.1⟩⟩
            rw [hset]
      _ = (∫ s in Ioc τ t, K * Real.exp (K * (t - s))) * (K * u τ) := by
            rw [integral_Icc_eq_integral_Ioc, integral_mul_const]
      _ = (Real.exp (K * (t - τ)) - 1) * (K * u τ) := by
            rw [integral_exp_sub_Ioc hτ.2, sub_self, mul_zero, Real.exp_zero]
  have h_fub :
      ∫ s, (K * Real.exp (K * (t - s)) * (K * ∫ τ in Ioc 0 s, u τ)) ∂μ =
        ∫ τ, ((Real.exp (K * (t - τ)) - 1) * (K * u τ)) ∂μ := by
    calc
      ∫ s, (K * Real.exp (K * (t - s)) * (K * ∫ τ in Ioc 0 s, u τ)) ∂μ
          = ∫ s, (∫ τ, G (s, τ) ∂μ) ∂μ :=
            setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (h_lhs_slice s hs).symm
      _ = ∫ p, G p ∂(μ.prod μ) := (integral_prod G hG_int).symm
      _ = ∫ τ, (∫ s, G (s, τ) ∂μ) ∂μ := integral_prod_symm G hG_int
      _ = ∫ τ, ((Real.exp (K * (t - τ)) - 1) * (K * u τ)) ∂μ :=
            setIntegral_congr_fun measurableSet_Ioc h_rhs_slice
  have h_prod_u : Integrable (fun s : ℝ ↦ K * Real.exp (K * (t - s)) * u s) μ := by
    have h_bdd : ∀ s ∈ Ioc 0 t, |K * Real.exp (K * (t - s))| ≤ K * Real.exp (K * t) := by
      intro s hs
      rw [abs_of_pos (mul_pos hK (Real.exp_pos _))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hs.1])) hK.le
    refine (hut.integrable.norm.const_mul (K * Real.exp (K * t))).mono'
      (hexp_int.aestronglyMeasurable.mul hut.integrable.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [Real.norm_eq_abs]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h_bdd s hs) (abs_nonneg _)
  have h_rhs_int : Integrable
      (fun s : ℝ ↦ K * Real.exp (K * (t - s)) * u₀ +
        K * Real.exp (K * (t - s)) * (K * ∫ τ in Ioc 0 s, u τ)) μ := by
    refine (hexp_int.mul_const u₀).add ?_
    exact hG_int.integral_prod_left.congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ h_lhs_slice s hs)
  have h_mono_int :
      ∫ s, K * Real.exp (K * (t - s)) * u s ∂μ ≤
        ∫ s, (K * Real.exp (K * (t - s)) * u₀ +
          K * Real.exp (K * (t - s)) * (K * ∫ τ in Ioc 0 s, u τ)) ∂μ := by
    refine integral_mono_ae h_prod_u h_rhs_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hu_s := hu_le s ⟨hs.1.le, hs.2.trans ht.2⟩
    have hexp_pos : 0 ≤ K * Real.exp (K * (t - s)) := mul_nonneg hK.le (Real.exp_pos _).le
    calc
      K * Real.exp (K * (t - s)) * u s
          ≤ K * Real.exp (K * (t - s)) * (u₀ + K * ∫ τ in Ioc 0 s, u τ) :=
            mul_le_mul_of_nonneg_left hu_s hexp_pos
      _ = K * Real.exp (K * (t - s)) * u₀ +
            K * Real.exp (K * (t - s)) * (K * ∫ τ in Ioc 0 s, u τ) := mul_add _ _ _
  rw [integral_add (hexp_int.mul_const u₀)
      (hG_int.integral_prod_left.congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ h_lhs_slice s hs)),
    integral_mul_const, integral_exp_sub_Ioc ht.1, sub_zero, sub_self, mul_zero, Real.exp_zero,
    h_fub] at h_mono_int
  have h_split :
      ∫ τ, ((Real.exp (K * (t - τ)) - 1) * (K * u τ)) ∂μ =
        (∫ τ, K * Real.exp (K * (t - τ)) * u τ ∂μ) - K * ∫ τ, u τ ∂μ := by
    have h_eq : (fun τ : ℝ ↦ (Real.exp (K * (t - τ)) - 1) * (K * u τ)) =
        fun τ ↦ K * Real.exp (K * (t - τ)) * u τ - K * u τ := by
      ext τ; ring
    rw [h_eq, integral_sub h_prod_u (hut.integrable.const_mul K), integral_const_mul]
  rw [h_split] at h_mono_int
  have _h_int_bound : K * ∫ τ in Ioc 0 t, u τ ≤ (Real.exp (K * t) - 1) * u₀ := by
    change K * ∫ τ, u τ ∂μ ≤ _
    linarith
  calc
    u t ≤ u₀ + K * ∫ τ in Ioc 0 t, u τ := hu_le t ht
    _ ≤ u₀ + (Real.exp (K * t) - 1) * u₀ := by linarith
    _ = Real.exp (K * t) * u₀ := by ring

private lemma le_zero_of_sub_le_neg_mul_setIntegral_Ioc {T c : ℝ} (hc : 0 < c)
    {u : ℝ → ℝ} (hu_int : IntegrableOn u (Ioc 0 T) volume) (hu0 : u 0 ≤ 0)
    (hu_sub : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → u t - u s ≤ -c * ∫ τ in Ioc s t, u τ) :
    ∀ t ∈ Icc 0 T, u t ≤ 0 := by
  intro t ht
  have hut : IntegrableOn u (Ioc 0 t) volume :=
    hu_int.mono_set (Ioc_subset_Ioc_right ht.2)
  set μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hexp_int : Integrable (fun s : ℝ ↦ c * Real.exp (c * s)) μ := by
    change IntegrableOn _ (Ioc 0 t) volume
    exact (by fun_prop : Continuous fun s : ℝ ↦ c * Real.exp (c * s)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hprod_base : Integrable
      (fun p : ℝ × ℝ ↦ (c * Real.exp (c * p.1)) * (c * u p.2)) (μ.prod μ) :=
    hexp_int.mul_prod (hut.integrable.const_mul c)
  let tri : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have htri_meas : MeasurableSet tri := isOpen_lt continuous_fst continuous_snd |>.measurableSet
  set G : ℝ × ℝ → ℝ :=
    tri.indicator (fun p ↦ (c * Real.exp (c * p.1)) * (c * u p.2))
  have hG_int : Integrable G (μ.prod μ) := hprod_base.indicator htri_meas
  have h_lhs_slice : ∀ s ∈ Ioc 0 t,
      ∫ τ, G (s, τ) ∂μ = c * Real.exp (c * s) * (c * ∫ τ in Ioc s t, u τ) := by
    intro s hs
    have h_ind : ∀ τ ∈ Ioc 0 t,
        G (s, τ) = (Ioi s).indicator (fun τ ↦ c * Real.exp (c * s) * (c * u τ)) τ := by
      intro τ _
      dsimp only [G]
      by_cases hlt : s < τ
      · rw [indicator_of_mem (show (s, τ) ∈ tri from hlt), indicator_of_mem (mem_Ioi.mpr hlt)]
      · have hnot1 : (s, τ) ∉ tri := hlt
        have hnot2 : τ ∉ Ioi s := hlt
        rw [indicator_of_notMem hnot1, indicator_of_notMem hnot2]
    calc
      ∫ τ, G (s, τ) ∂μ
          = ∫ τ in Ioc 0 t, (Ioi s).indicator (fun τ ↦ c * Real.exp (c * s) * (c * u τ)) τ :=
            setIntegral_congr_fun measurableSet_Ioc h_ind
      _ = ∫ τ in (Ioc 0 t) ∩ (Ioi s), c * Real.exp (c * s) * (c * u τ) := by
            rw [setIntegral_indicator measurableSet_Ioi, inter_comm]
      _ = ∫ τ in Ioc s t, c * Real.exp (c * s) * (c * u τ) := by
            have hset : Ioc 0 t ∩ Ioi s = Ioc s t := by
              ext τ
              simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
              exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨lt_trans hs.1 h.1, h.2⟩, h.1⟩⟩
            rw [hset]
      _ = c * Real.exp (c * s) * (c * ∫ τ in Ioc s t, u τ) := by
            rw [integral_const_mul, integral_const_mul]
  have h_rhs_slice : ∀ τ ∈ Ioc 0 t,
      ∫ s, G (s, τ) ∂μ = (Real.exp (c * τ) - 1) * (c * u τ) := by
    intro τ hτ
    have h_ind : ∀ s ∈ Ioc 0 t,
        G (s, τ) = (Ioo 0 τ).indicator (fun s ↦ (c * Real.exp (c * s)) * (c * u τ)) s := by
      intro s hs
      dsimp only [G]
      by_cases hlt : s < τ
      · rw [indicator_of_mem (show (s, τ) ∈ tri from hlt),
          indicator_of_mem (mem_Ioo.mpr ⟨hs.1, hlt⟩)]
      · have hnot1 : (s, τ) ∉ tri := hlt
        have hnot2 : s ∉ Ioo 0 τ := fun h ↦ hlt h.2
        rw [indicator_of_notMem hnot1, indicator_of_notMem hnot2]
    calc
      ∫ s, G (s, τ) ∂μ
          = ∫ s in Ioc 0 t, (Ioo 0 τ).indicator (fun s ↦ (c * Real.exp (c * s)) * (c * u τ)) s :=
            setIntegral_congr_fun measurableSet_Ioc h_ind
      _ = ∫ s in (Ioc 0 t) ∩ (Ioo 0 τ), (c * Real.exp (c * s)) * (c * u τ) := by
            rw [setIntegral_indicator measurableSet_Ioo, inter_comm]
      _ = ∫ s in Ioo 0 τ, (c * Real.exp (c * s)) * (c * u τ) := by
            have hset : Ioc 0 t ∩ Ioo 0 τ = Ioo 0 τ :=
              inter_eq_right.mpr fun s hs ↦ ⟨hs.1, hs.2.le.trans hτ.2⟩
            rw [hset]
      _ = (∫ s in Ioc 0 τ, c * Real.exp (c * s)) * (c * u τ) := by
            rw [← integral_Ioc_eq_integral_Ioo, integral_mul_const]
      _ = (Real.exp (c * τ) - 1) * (c * u τ) := by
            rw [integral_exp_mul_Ioc hτ.1.le, mul_zero, Real.exp_zero]
  have h_fub :
      ∫ s, (c * Real.exp (c * s) * (c * ∫ τ in Ioc s t, u τ)) ∂μ =
        ∫ τ, ((Real.exp (c * τ) - 1) * (c * u τ)) ∂μ := by
    calc
      ∫ s, (c * Real.exp (c * s) * (c * ∫ τ in Ioc s t, u τ)) ∂μ
          = ∫ s, (∫ τ, G (s, τ) ∂μ) ∂μ :=
            setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (h_lhs_slice s hs).symm
      _ = ∫ p, G p ∂(μ.prod μ) := (integral_prod G hG_int).symm
      _ = ∫ τ, (∫ s, G (s, τ) ∂μ) ∂μ := integral_prod_symm G hG_int
      _ = ∫ τ, ((Real.exp (c * τ) - 1) * (c * u τ)) ∂μ :=
            setIntegral_congr_fun measurableSet_Ioc h_rhs_slice
  have h_prod_u : Integrable (fun s : ℝ ↦ c * Real.exp (c * s) * u s) μ := by
    have h_bdd : ∀ s ∈ Ioc 0 t, |c * Real.exp (c * s)| ≤ c * Real.exp (c * t) := by
      intro s hs
      rw [abs_of_pos (mul_pos hc (Real.exp_pos _))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hc.le))
        hc.le
    refine (hut.integrable.norm.const_mul (c * Real.exp (c * t))).mono'
      (hexp_int.aestronglyMeasurable.mul hut.integrable.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [Real.norm_eq_abs]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h_bdd s hs) (abs_nonneg _)
  have h_lhs_int : Integrable (fun s : ℝ ↦ c * Real.exp (c * s) * (u t - u s)) μ := by
    have h_eq : (fun s : ℝ ↦ c * Real.exp (c * s) * (u t - u s)) =
        fun s ↦ c * Real.exp (c * s) * u t - c * Real.exp (c * s) * u s := by
      ext s; ring
    rw [h_eq]
    exact (hexp_int.mul_const (u t)).sub h_prod_u
  have h_rhs_int : Integrable
      (fun s : ℝ ↦ -(c * Real.exp (c * s) * (c * ∫ τ in Ioc s t, u τ))) μ :=
    (hG_int.integral_prod_left.congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ h_lhs_slice s hs)).neg
  have h_mono_int :
      ∫ s, c * Real.exp (c * s) * (u t - u s) ∂μ ≤
        ∫ s, -(c * Real.exp (c * s) * (c * ∫ τ in Ioc s t, u τ)) ∂μ := by
    refine integral_mono_ae h_lhs_int h_rhs_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsub := hu_sub s t hs.1.le hs.2 ht.2
    have hexp_pos : 0 ≤ c * Real.exp (c * s) := mul_nonneg hc.le (Real.exp_pos _).le
    calc
      c * Real.exp (c * s) * (u t - u s)
          ≤ c * Real.exp (c * s) * (-c * ∫ τ in Ioc s t, u τ) :=
            mul_le_mul_of_nonneg_left hsub hexp_pos
      _ = -(c * Real.exp (c * s) * (c * ∫ τ in Ioc s t, u τ)) := by ring
  have h_lhs_eval :
      ∫ s, c * Real.exp (c * s) * (u t - u s) ∂μ =
        (Real.exp (c * t) - 1) * u t - ∫ s, c * Real.exp (c * s) * u s ∂μ := by
    have h_eq : (fun s : ℝ ↦ c * Real.exp (c * s) * (u t - u s)) =
        fun s ↦ c * Real.exp (c * s) * u t - c * Real.exp (c * s) * u s := by
      ext s; ring
    rw [h_eq, integral_sub (hexp_int.mul_const (u t)) h_prod_u, integral_mul_const,
      integral_exp_mul_Ioc ht.1, mul_zero, Real.exp_zero]
  have h_rhs_eval :
      ∫ s, -(c * Real.exp (c * s) * (c * ∫ τ in Ioc s t, u τ)) ∂μ =
        -(∫ τ, c * Real.exp (c * τ) * u τ ∂μ) + c * ∫ τ, u τ ∂μ := by
    rw [integral_neg, h_fub]
    have h_eq : (fun τ : ℝ ↦ (Real.exp (c * τ) - 1) * (c * u τ)) =
        fun τ ↦ c * Real.exp (c * τ) * u τ - c * u τ := by
      ext τ; ring
    rw [h_eq, integral_sub h_prod_u (hut.integrable.const_mul c), integral_const_mul]
    ring
  rw [h_lhs_eval, h_rhs_eval] at h_mono_int
  have h_at_zero : c * ∫ τ, u τ ∂μ ≤ u 0 - u t := by
    have h0 := hu_sub 0 t le_rfl ht.1 ht.2
    change u t - u 0 ≤ -c * ∫ τ, u τ ∂μ at h0
    linarith
  have hexp_ut : Real.exp (c * t) * u t ≤ 0 := by linarith
  exact nonpos_of_mul_nonpos_right hexp_ut (Real.exp_pos _)

private lemma integrable_and_integral_le_of_monotone_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ} {g : α → ℝ} {B : ℝ}
    (hF_int : ∀ n, Integrable (F n) μ)
    (hF_nn : ∀ n, 0 ≤ᵐ[μ] F n)
    (h_mono : ∀ᵐ x ∂μ, Monotone (fun n ↦ F n x))
    (h_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (g x)))
    (h_bdd : ∀ n, ∫ x, F n x ∂μ ≤ B) :
    Integrable g μ ∧ ∫ x, g x ∂μ ≤ B := by
  have hB0 : 0 ≤ B := (integral_nonneg_of_ae (hF_nn 0)).trans (h_bdd 0)
  have hg_asm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hF_int n).aestronglyMeasurable) h_lim
  have hg_nn : 0 ≤ᵐ[μ] g := by
    filter_upwards [hF_nn 0, h_mono, h_lim] with x hx0 hxm hxl
    exact ge_of_tendsto hxl (Filter.Eventually.of_forall fun n ↦ hx0.trans (hxm (Nat.zero_le n)))
  have h_sup_eq : ∀ᵐ x ∂μ, (⨆ n, ENNReal.ofReal (F n x)) = ENNReal.ofReal (g x) := by
    filter_upwards [h_mono, h_lim] with x hxm hxl
    have h_tend_enn : Tendsto (fun n ↦ ENNReal.ofReal (F n x)) atTop (𝓝 (ENNReal.ofReal (g x))) :=
      (ENNReal.continuous_ofReal.tendsto (g x)).comp hxl
    have h_mono_enn : Monotone (fun n ↦ ENNReal.ofReal (F n x)) :=
      fun m n hmn ↦ ENNReal.ofReal_le_ofReal (hxm hmn)
    exact tendsto_nhds_unique (tendsto_atTop_iSup h_mono_enn) h_tend_enn
  have h_lint_le : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal B := by
    rw [← lintegral_congr_ae h_sup_eq]
    have h_aemeas : ∀ n, AEMeasurable (fun x ↦ ENNReal.ofReal (F n x)) μ := fun n ↦
      ENNReal.measurable_ofReal.comp_aemeasurable
        (hF_int n).aestronglyMeasurable.aemeasurable
    have h_mono_enn : ∀ᵐ x ∂μ, Monotone (fun n ↦ ENNReal.ofReal (F n x)) :=
      h_mono.mono fun x hxm m n hmn ↦ ENNReal.ofReal_le_ofReal (hxm hmn)
    rw [lintegral_iSup' h_aemeas h_mono_enn]
    refine iSup_le fun n ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hF_int n) (hF_nn n)]
    exact ENNReal.ofReal_le_ofReal (h_bdd n)
  have hg_fin : HasFiniteIntegral g μ := by
    rw [HasFiniteIntegral]
    have h_enorm : ∀ᵐ x ∂μ, ‖g x‖ₑ = ENNReal.ofReal (g x) := by
      filter_upwards [hg_nn] with x hx
      rw [Real.eNorm_eq_ofReal hx]
    rw [lintegral_congr_ae h_enorm]
    exact lt_of_le_of_lt h_lint_le ENNReal.ofReal_lt_top
  have hg_int : Integrable g μ := ⟨hg_asm, hg_fin⟩
  refine ⟨hg_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB0, ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
  exact h_lint_le

/-! ### 2. Energy-compensated truncated moment evolution and $C^1_b$ continuity -/

private lemma integrable_and_integral_povznerTruncWeight_mul {p A : ℝ} (hA : 0 ≤ A)
    {u : VelSpace3 → ℝ} (hu : MemWeightedVelL1 2 u) :
    Integrable (fun v : VelSpace3 ↦ povznerTruncWeight p A (‖v‖ ^ 2) * u v) ∧
      (∫ v, povznerTruncWeight p A (‖v‖ ^ 2) * u v) =
        (∫ v, povznerBoundedTest p A v * u v) +
          (p / 2) * (1 + A) ^ (p / 2 - 1) * velKineticEnergy u := by
  have hc1 := isBoundedC1Vel_povznerBoundedTest (p := p) hA
  obtain ⟨M, _, hM⟩ := hc1.2.1
  have h1 : Integrable (fun v : VelSpace3 ↦ povznerBoundedTest p A v * u v) :=
    (hu.integrable zero_le_two).bdd_mul hc1.1.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM v)
  have h2 : Integrable (fun v : VelSpace3 ↦
      (p / 2) * (1 + A) ^ (p / 2 - 1) * (‖v‖ ^ 2 * u v)) :=
    (hu.integrable_mul_norm_sq le_rfl).const_mul _
  have h_eq : (fun v : VelSpace3 ↦ povznerTruncWeight p A (‖v‖ ^ 2) * u v) =
      fun v ↦ povznerBoundedTest p A v * u v +
        (p / 2) * (1 + A) ^ (p / 2 - 1) * (‖v‖ ^ 2 * u v) := by
    ext v; rw [povznerBoundedTest_def]; ring
  refine ⟨(h1.add h2).congr (Filter.Eventually.of_forall fun v ↦ (congrFun h_eq v).symm), ?_⟩
  rw [h_eq, integral_add h1 h2, integral_const_mul, velKineticEnergy_def]

private lemma continuousOn_integral_isBoundedC1Vel {B : ℝ → ℝ → ℝ} {f₀ : VelSpace3 → ℝ}
    {f : ℝ → VelSpace3 → ℝ} (hf_sol : IsWeakHomogBoltzmannSol B f₀ f)
    {φ : VelSpace3 → ℝ} (hφ : IsBoundedC1Vel φ) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun t ↦ ∫ v, φ v * f t v) (Icc 0 T) := by
  have hint_T := (hf_sol.eval_time_independent hφ hT).1
  have hprim : ContinuousOn
      (fun t ↦ (∫ v, φ v * f₀ v) + ∫ τ in (0 : ℝ)..t, sigmaWeakCollisionForm B (f τ) φ)
      (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact continuousOn_const.add
      (intervalIntegral.continuousOn_primitive_interval' hint_T
        (left_mem_uIcc))
  refine hprim.congr fun t ht ↦ ?_
  have heq := (hf_sol.eval_time_independent hφ ht.1).2
  linarith

private lemma truncMoment_evolution {B : ℝ → ℝ → ℝ} {f₀ : VelSpace3 → ℝ}
    {f : ℝ → VelSpace3 → ℝ} (hf₀_l2 : MemWeightedVelL1 2 f₀)
    (hf_l2 : ∀ t ≥ (0 : ℝ), MemWeightedVelL1 2 (f t))
    (hf_sol : IsWeakHomogBoltzmannSol B f₀ f)
    (hf_kin : PreservesVelKineticEnergy f₀ f) {p A : ℝ} (hA : 0 ≤ A) :
    ((∫ v, povznerTruncWeight p A (‖v‖ ^ 2) * f 0 v) =
      ∫ v, povznerTruncWeight p A (‖v‖ ^ 2) * f₀ v) ∧
    (∀ T ≥ (0 : ℝ), ContinuousOn (fun t ↦ ∫ v, povznerTruncWeight p A (‖v‖ ^ 2) * f t v)
      (Icc 0 T)) ∧
    (∀ s t, 0 ≤ s → s ≤ t →
      IntegrableOn (fun τ ↦ sigmaWeakCollisionForm B (f τ) (povznerBoundedTest p A))
        (Ioc s t) volume ∧
      (∫ v, povznerTruncWeight p A (‖v‖ ^ 2) * f t v) -
        (∫ v, povznerTruncWeight p A (‖v‖ ^ 2) * f s v) =
        ∫ τ in Ioc s t, sigmaWeakCollisionForm B (f τ) (povznerBoundedTest p A)) := by
  have hc1 := isBoundedC1Vel_povznerBoundedTest (p := p) hA
  have h_decomp_t : ∀ t ≥ (0 : ℝ),
      (∫ v, povznerTruncWeight p A (‖v‖ ^ 2) * f t v) =
        (∫ v, povznerBoundedTest p A v * f t v) +
          (p / 2) * (1 + A) ^ (p / 2 - 1) * velKineticEnergy f₀ := fun t ht ↦ by
    rw [(integrable_and_integral_povznerTruncWeight_mul hA (hf_l2 t ht)).2, (hf_kin.2 t ht).2]
  have h_decomp_0 := (integrable_and_integral_povznerTruncWeight_mul (p := p) hA hf₀_l2).2
  have h_at_zero : (∫ v, povznerTruncWeight p A (‖v‖ ^ 2) * f 0 v) =
      ∫ v, povznerTruncWeight p A (‖v‖ ^ 2) * f₀ v := by
    rw [h_decomp_t 0 le_rfl, h_decomp_0,
      integral_mul_zero_eq_of_isWeakHomogBoltzmannSol hf_sol hc1]
  refine ⟨h_at_zero, ?_, ?_⟩
  · intro T hT
    refine ((continuousOn_integral_isBoundedC1Vel hf_sol hc1 hT).add continuousOn_const).congr
      fun t ht ↦ h_decomp_t t ht.1
  · intro s t hs0 hst
    have ht0 : 0 ≤ t := hs0.trans hst
    obtain ⟨hint_s, heq_s⟩ := hf_sol.eval_time_independent hc1 hs0
    obtain ⟨hint_t, heq_t⟩ := hf_sol.eval_time_independent hc1 ht0
    have hint_st : IntervalIntegrable
        (fun τ ↦ sigmaWeakCollisionForm B (f τ) (povznerBoundedTest p A)) volume s t :=
      hint_t.mono_set (by rw [uIcc_of_le hst, uIcc_of_le ht0]; exact Icc_subset_Icc hs0 le_rfl)
    have h_adj := intervalIntegral.integral_add_adjacent_intervals hint_s hint_st
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hint_st, ?_⟩
    rw [h_decomp_t t ht0, h_decomp_t s hs0, ← intervalIntegral.integral_of_le hst]
    linarith

/-! ### 3. Finite-time inductive $L^1_p(\mathbb{R}^3)$ moment propagation -/

private lemma bootstrap_step_on_Icc {γ q q' T : ℝ} {b : ℝ → ℝ}
    (hq2 : 2 ≤ q) (hq'2 : 2 < q') (hqq' : q' ≤ q + 1) (hq3 : 3 < q' → 3 ≤ q)
    (hb : IsNonCutoffHardPotentialKernel γ b)
    {f₀ : VelSpace3 → ℝ} (hf₀_nn : 0 ≤ᵐ[volume] f₀) (hf₀_q' : MemWeightedVelL1 q' f₀)
    {f : ℝ → VelSpace3 → ℝ} (hf_nn : ∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t)
    (hf_l2 : ∀ t ≥ (0 : ℝ), MemWeightedVelL1 2 (f t))
    (hf_sol : IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ f)
    (hf_kin : PreservesVelKineticEnergy f₀ f) (hT : 0 ≤ T)
    (h_prev : ∃ Bq ≥ (0 : ℝ), ∀ t ∈ Icc 0 T,
      MemWeightedVelL1 q (f t) ∧ weightedVelL1Norm q (f t) ≤ Bq) :
    (∃ Bq' ≥ (0 : ℝ), ∀ t ∈ Icc 0 T,
      MemWeightedVelL1 q' (f t) ∧ weightedVelL1Norm q' (f t) ≤ Bq') ∧
      IntegrableOn (fun t ↦ weightedVelL1Norm q' (f t)) (Icc 0 T) volume := by
  obtain ⟨Bq, hBq0, hBq⟩ := h_prev
  have hf₀_l2 : MemWeightedVelL1 2 f₀ := hf₀_q'.of_le hq'2.le
  set Ib : ℝ := ∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ
  have hIb_nn : 0 ≤ Ib := by
    dsimp only [Ib]
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_nonneg measurableSet_Ioo fun θ hθ ↦ ?_
    have hcos : Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by rw [← image_cos_Ioo_pi]; exact ⟨θ, hθ, rfl⟩
    exact mul_nonneg (mul_nonneg hθ.1.le (hb.2.2.2.1 _ hcos))
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  set K : ℝ := 4 * Real.pi * povznerBootstrapConst q' * Ib * Bq + 1
  have hK_pos : 0 < K := by
    dsimp only [K]
    have : 0 ≤ 4 * Real.pi * povznerBootstrapConst q' * Ib * Bq :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (povznerBootstrapConst_pos hq'2).le)
        hIb_nn) hBq0
    linarith
  set Bq' : ℝ := Real.exp (K * T) * weightedVelL1Norm q' f₀
  have hBq'0 : 0 ≤ Bq' := mul_nonneg (Real.exp_pos _).le (weightedVelL1Norm_nonneg q' f₀)
  -- For every n : ℕ (A = n + 1 ≥ 1), apply Grönwall to M_{q', n + 1}(t)
  have h_trunc_bound : ∀ (n : ℕ), ∀ t ∈ Icc 0 T,
      (∫ v, povznerTruncWeight q' ((n : ℝ) + 1) (‖v‖ ^ 2) * f t v) ≤ Bq' := by
    intro n
    set A : ℝ := (n : ℝ) + 1
    have hA1 : 1 ≤ A := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hA0 : 0 ≤ A := by linarith
    obtain ⟨h0_eq, h_cont, h_evol⟩ := truncMoment_evolution hf₀_l2 hf_l2 hf_sol hf_kin (p := q') hA0
    let M : ℝ → ℝ := fun t ↦ ∫ v, povznerTruncWeight q' A (‖v‖ ^ 2) * f t v
    have hM_int : IntegrableOn M (Ioc 0 T) volume :=
      (h_cont T hT).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hM0_le : M 0 ≤ weightedVelL1Norm q' f₀ := by
      dsimp only [M]
      rw [h0_eq, weightedVelL1Norm_def]
      refine integral_mono_ae
        (integrable_and_integral_povznerTruncWeight_mul hA0 hf₀_l2).1
        hf₀_q'.integrable_abs ?_
      filter_upwards [hf₀_nn] with v hv
      rw [abs_of_nonneg hv, mul_comm (f₀ v), velPolyWeight_def]
      exact mul_le_mul_of_nonneg_right
        (povznerTruncWeight_le_rpow hq'2 hA0 (sq_nonneg ‖v‖)) hv
    have hM_gron : ∀ s ∈ Icc 0 T, M s ≤ weightedVelL1Norm q' f₀ + K * ∫ τ in Ioc 0 s, M τ := by
      intro s hs
      obtain ⟨h_coll_int, h_diff⟩ := h_evol 0 s le_rfl hs.1
      have hKM_int : IntegrableOn (fun τ ↦ K * M τ) (Ioc 0 s) volume :=
        (hM_int.mono_set (Ioc_subset_Ioc_right hs.2)).const_mul K
      have h_coll_le : (∫ τ in Ioc 0 s,
          sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) (f τ) (povznerBoundedTest q' A)) ≤
          K * ∫ τ in Ioc 0 s, M τ := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on h_coll_int hKM_int measurableSet_Ioc fun τ hτ ↦ ?_
        have hτ0 : 0 ≤ τ := hτ.1.le
        have hτ_Icc : τ ∈ Icc 0 T := ⟨hτ0, hτ.2.trans hs.2⟩
        have hMτ_nn : 0 ≤ M τ :=
          integral_nonneg_of_ae ((hf_nn τ hτ0).mono fun v hv ↦
            mul_nonneg (le_trans (by positivity)
              (one_add_le_povznerTruncWeight hq'2 hA0 (sq_nonneg ‖v‖))) hv)
        have h_boot := sigmaWeakCollisionForm_povznerBoundedTest_bootstrap_le
          hq2 hq'2 hqq' hq3 hA1 hb (hf_nn τ hτ0) (hBq τ hτ_Icc).1
        have h_norm_le : weightedVelL1Norm q (f τ) ≤ Bq := (hBq τ hτ_Icc).2
        have h_coef_nn : 0 ≤ 4 * Real.pi * povznerBootstrapConst q' * Ib :=
          mul_nonneg (mul_nonneg (by positivity) (povznerBootstrapConst_pos hq'2).le) hIb_nn
        calc
          sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) (f τ) (povznerBoundedTest q' A)
            ≤ (4 * Real.pi * povznerBootstrapConst q' * Ib * weightedVelL1Norm q (f τ)) * M τ :=
              h_boot
          _ ≤ (4 * Real.pi * povznerBootstrapConst q' * Ib * Bq) * M τ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h_norm_le h_coef_nn) hMτ_nn
          _ ≤ K * M τ := by dsimp only [K]; linarith
      change M s - M 0 = _ at h_diff
      linarith
    intro t ht
    calc
      M t ≤ Real.exp (K * t) * weightedVelL1Norm q' f₀ :=
            gronwall_of_le_add_setIntegral_Ioc hK_pos hM_int hM_gron t ht
      _ ≤ Bq' := mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_pos.le))
            (weightedVelL1Norm_nonneg q' f₀)
  -- Pass A = n + 1 → ∞ by monotone convergence at each t ∈ [0, T]
  have h_slice_mom : ∀ t ∈ Icc 0 T,
      MemWeightedVelL1 q' (f t) ∧ weightedVelL1Norm q' (f t) ≤ Bq' := by
    intro t ht
    let F : ℕ → VelSpace3 → ℝ := fun n v ↦
      povznerTruncWeight q' ((n : ℝ) + 1) (‖v‖ ^ 2) * f t v
    have hF_int : ∀ n, Integrable (F n) volume := fun n ↦
      (integrable_and_integral_povznerTruncWeight_mul (by positivity) (hf_l2 t ht.1)).1
    have hF_nn : ∀ n, 0 ≤ᵐ[volume] F n := fun n ↦
      (hf_nn t ht.1).mono fun v hv ↦ mul_nonneg
        (le_trans (by positivity) (one_add_le_povznerTruncWeight hq'2 (by positivity)
          (sq_nonneg ‖v‖))) hv
    have h_mono : ∀ᵐ v ∂volume, Monotone (fun n ↦ F n v) :=
      (hf_nn t ht.1).mono fun v hv m n hmn ↦ mul_le_mul_of_nonneg_right
        (povznerTruncWeight_mono_left hq'2 (by positivity)
          (by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith) (sq_nonneg ‖v‖)) hv
    have h_lim : ∀ᵐ v ∂volume, Tendsto (fun n ↦ F n v) atTop (𝓝 (f t v * velPolyWeight q' v)) :=
      Filter.Eventually.of_forall fun v ↦ by
        rw [velPolyWeight_def, mul_comm (f t v)]
        exact (tendsto_povznerTruncWeight_atTop (sq_nonneg ‖v‖)).mul_const (f t v)
    obtain ⟨hg_int, hg_le⟩ := integrable_and_integral_le_of_monotone_nonneg
      hF_int hF_nn h_mono h_lim (fun n ↦ h_trunc_bound n t ht)
    have h_norm_eq : weightedVelL1Norm q' (f t) = ∫ v, f t v * velPolyWeight q' v := by
      rw [weightedVelL1Norm_def]
      exact integral_congr_ae ((hf_nn t ht.1).mono fun v hv ↦ by dsimp only; rw [abs_of_nonneg hv])
    exact ⟨(memWeightedVelL1_iff q' (f t)).mpr hg_int, h_norm_eq.trans_le hg_le⟩
  refine ⟨⟨Bq', hBq'0, h_slice_mom⟩, ?_⟩
  -- Measurability and integrability of `t ↦ weightedVelL1Norm q' (f t)` on `[0, T]`
  let M_seq : ℕ → ℝ → ℝ := fun n t ↦
    ∫ v, povznerTruncWeight q' ((n : ℝ) + 1) (‖v‖ ^ 2) * f t v
  have hM_asm : ∀ n, AEStronglyMeasurable (M_seq n) (volume.restrict (Icc 0 T)) := fun n ↦
    ((truncMoment_evolution hf₀_l2 hf_l2 hf_sol hf_kin (p := q') (by positivity)).2.1 T
      hT).aestronglyMeasurable measurableSet_Icc
  have hM_tend : ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      Tendsto (fun n ↦ M_seq n t) atTop (𝓝 (weightedVelL1Norm q' (f t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have h_eq : weightedVelL1Norm q' (f t) = ∫ v, velPolyWeight q' v * f t v := by
      rw [weightedVelL1Norm_def]
      exact integral_congr_ae ((hf_nn t ht.1).mono fun v hv ↦ by
        dsimp only; rw [abs_of_nonneg hv, mul_comm])
    rw [h_eq]
    refine tendsto_integral_of_dominated_convergence
      (fun v ↦ |f t v| * velPolyWeight q' v)
      (fun n ↦ (integrable_and_integral_povznerTruncWeight_mul (by positivity)
        (hf_l2 t ht.1)).1.aestronglyMeasurable)
      (h_slice_mom t ht).1.integrable_abs
      (fun n ↦ Filter.Eventually.of_forall fun v ↦ ?_)
      (Filter.Eventually.of_forall fun v ↦ ?_)
    · have hw_nn : 0 ≤ povznerTruncWeight q' ((n : ℝ) + 1) (‖v‖ ^ 2) :=
        le_trans (by positivity) (one_add_le_povznerTruncWeight hq'2 (by positivity)
          (sq_nonneg ‖v‖))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn, mul_comm _ |f t v|, velPolyWeight_def]
      exact mul_le_mul_of_nonneg_left
        (povznerTruncWeight_le_rpow hq'2 (by positivity) (sq_nonneg ‖v‖)) (abs_nonneg _)
    · rw [velPolyWeight_def]
      exact (tendsto_povznerTruncWeight_atTop (sq_nonneg ‖v‖)).mul_const (f t v)
  have h_norm_asm : AEStronglyMeasurable (fun t ↦ weightedVelL1Norm q' (f t))
      (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hM_asm hM_tend
  have h_const_int : IntegrableOn (fun _ : ℝ ↦ Bq') (Icc 0 T) volume :=
    continuousOn_const.integrableOn_Icc
  refine h_const_int.mono' h_norm_asm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (weightedVelL1Norm_nonneg q' (f t))]
  exact (h_slice_mom t ht).2

/-- Finite-time $L^1_p(\mathbb{R}^3)$ ($p > 2$) moment propagation and local time-integrability on
$[0, T]$ for any nonnegative kinetic-energy-preserving weak solution
$f \in L^\infty([0, \infty); L^1_2(\mathbb{R}^3))$ with a non-cutoff hard-potential kernel. -/
theorem memWeightedVelL1_of_isWeakHomogBoltzmannSol {γ p T : ℝ} {b : ℝ → ℝ}
    (hp : 2 < p) (hb : IsNonCutoffHardPotentialKernel γ b)
    {f₀ : VelSpace3 → ℝ} (hf₀_nn : 0 ≤ᵐ[volume] f₀) (hf₀_mom : MemWeightedVelL1 p f₀)
    {f : ℝ → VelSpace3 → ℝ} (hf_nn : ∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t)
    (hf_l2 : IsLInftyWeightedVelL1 2 f)
    (hf_sol : IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ f)
    (hf_kin : PreservesVelKineticEnergy f₀ f) (hT : 0 ≤ T) :
    (∃ Bp ≥ (0 : ℝ), ∀ t ∈ Icc 0 T,
      MemWeightedVelL1 p (f t) ∧ weightedVelL1Norm p (f t) ≤ Bp) ∧
      IntegrableOn (fun t ↦ weightedVelL1Norm p (f t)) (Icc 0 T) volume := by
  obtain ⟨C2, hC2_0, hC2⟩ := hf_l2
  have hf_l2_all : ∀ t ≥ (0 : ℝ), MemWeightedVelL1 2 (f t) := fun t ht ↦ (hC2 t ht).1
  have h_base2 : ∃ B2 ≥ (0 : ℝ), ∀ t ∈ Icc 0 T,
      MemWeightedVelL1 2 (f t) ∧ weightedVelL1Norm 2 (f t) ≤ B2 :=
    ⟨C2, hC2_0, fun t ht ↦ hC2 t ht.1⟩
  -- Step 1: 2 ↦ min p 3
  have hp1_gt : 2 < min p 3 := lt_min hp (by norm_num)
  have h_step1 := bootstrap_step_on_Icc le_rfl hp1_gt
    ((min_le_right p 3).trans (by norm_num))
    (fun hlt ↦ absurd (min_le_right p 3) (not_le_of_gt hlt))
    hb hf₀_nn (hf₀_mom.of_le (min_le_left p 3)) hf_nn hf_l2_all hf_sol hf_kin hT h_base2
  rcases le_or_gt p 3 with hp3 | hp3
  · rwa [min_eq_left hp3] at h_step1
  · rw [min_eq_right hp3.le] at h_step1
    -- Inductive sequence q_k = min p (3 + k)
    have h_ind : ∀ k : ℕ,
        (∃ Bk ≥ (0 : ℝ), ∀ t ∈ Icc 0 T,
          MemWeightedVelL1 (min p (3 + (k : ℝ))) (f t) ∧
            weightedVelL1Norm (min p (3 + (k : ℝ))) (f t) ≤ Bk) ∧
          IntegrableOn (fun t ↦ weightedVelL1Norm (min p (3 + (k : ℝ))) (f t))
            (Icc 0 T) volume := by
      intro k
      induction k with
      | zero =>
        rw [Nat.cast_zero, add_zero, min_eq_right hp3.le]
        exact h_step1
      | succ k ih =>
        rcases le_or_gt p (3 + (k : ℝ)) with hpk | hpk
        · have heq1 : min p (3 + (k : ℝ)) = p := min_eq_left hpk
          have heq2 : min p (3 + ((k + 1 : ℕ) : ℝ)) = p :=
            min_eq_left (hpk.trans (by push_cast; linarith))
          rw [heq2]
          rwa [heq1] at ih
        · have heq1 : min p (3 + (k : ℝ)) = 3 + (k : ℝ) := min_eq_right hpk.le
          rw [heq1] at ih
          set qk : ℝ := 3 + (k : ℝ)
          set qk1 : ℝ := min p (3 + ((k + 1 : ℕ) : ℝ))
          have hqk3 : 3 ≤ qk := by dsimp [qk]; linarith [Nat.cast_nonneg (α := ℝ) k]
          have hqk1_gt : qk < qk1 := by
            dsimp [qk, qk1]
            exact lt_min hpk (by push_cast; linarith)
          have hqk1_le : qk1 ≤ qk + 1 := by
            dsimp [qk, qk1]
            exact (min_le_right _ _).trans (by push_cast; linarith)
          exact bootstrap_step_on_Icc (by linarith) (by linarith) hqk1_le (fun _ ↦ hqk3)
            hb hf₀_nn (hf₀_mom.of_le (min_le_left _ _)) hf_nn hf_l2_all hf_sol hf_kin hT ih.1
    obtain ⟨N, hN⟩ := exists_nat_ge (p - 3)
    have hpN : min p (3 + (N : ℝ)) = p := min_eq_left (by linarith)
    simpa only [hpN] using h_ind N

/-! ### 4. Global-in-time and kernel-uniform Povzner moment bound -/

/-- Global-in-time $L^1_p(\mathbb{R}^3)$ ($p > 2$) moment bound uniform across any
$(\gamma_0, c_0, \kappa_0)$-uniformly coercive hard-potential kernel class. -/
theorem povzner_uniform_moment_bound {γ₀ c₀ κ₀ p : ℝ}
    (hγ₀ : 0 < γ₀) (hγ₀1 : γ₀ ≤ 1) (hc₀ : 0 < c₀) (hκ₀ : 0 < κ₀) (hp : 2 < p)
    {f₀ : VelSpace3 → ℝ} (hf₀_nn : 0 ≤ᵐ[volume] f₀) (hf₀_mom : MemWeightedVelL1 p f₀) :
    ∃ Cp ≥ (0 : ℝ), ∀ (γ : ℝ) (b : ℝ → ℝ), IsUniformCoerciveKernel γ₀ c₀ κ₀ γ b →
      ∀ f : ℝ → VelSpace3 → ℝ,
        (∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t) →
        IsLInftyWeightedVelL1 2 f →
        IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ f →
        PreservesVelKineticEnergy f₀ f →
        ∀ t ≥ (0 : ℝ), MemWeightedVelL1 p (f t) ∧ weightedVelL1Norm p (f t) ≤ Cp := by
  have hf₀_l2 : MemWeightedVelL1 2 f₀ := hf₀_mom.of_le hp.le
  have hf₀_int : Integrable f₀ := hf₀_l2.integrable zero_le_two
  set M₀ : ℝ := ∫ v, f₀ v
  set E₀ : ℝ := velKineticEnergy f₀
  have hM₀_nn : 0 ≤ M₀ := integral_nonneg_of_ae hf₀_nn
  have hE₀_nn : 0 ≤ E₀ := by
    dsimp only [E₀]
    rw [velKineticEnergy_def]
    exact integral_nonneg_of_ae (hf₀_nn.mono fun v hv ↦ mul_nonneg (sq_nonneg ‖v‖) hv)
  -- Case 1: Zero initial mass M₀ = 0
  rcases eq_or_lt_of_le hM₀_nn with hM₀_zero | hM₀_pos
  · refine ⟨0, le_rfl, fun γ b _ f hf_nn hf_l2 hf_sol _ t ht ↦ ?_⟩
    have hf₀_ae : f₀ =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hf₀_nn hf₀_int).mp hM₀_zero.symm
    obtain ⟨_, _, hC2⟩ := hf_l2
    have hft_ae : f t =ᵐ[volume] 0 :=
      ae_eq_zero_of_isWeakHomogBoltzmannSol_zero hf₀_ae hf_nn
        (fun τ hτ ↦ (hC2 τ hτ).1.integrable zero_le_two) hf_sol t ht
    have h_mem : MemWeightedVelL1 p (f t) :=
      (memWeightedVelL1_iff p (f t)).mpr <|
        ((memWeightedVelL1_iff p 0).mp (memWeightedVelL1_zero p)).congr
          (hft_ae.symm.mono fun v hv ↦ by
            dsimp only [Pi.zero_apply] at hv ⊢
            rw [← hv, zero_mul])
    have h_norm : weightedVelL1Norm p (f t) = 0 := by
      rw [weightedVelL1Norm_def, ← integral_zero VelSpace3 ℝ]
      exact integral_congr_ae (hft_ae.mono fun v hv ↦ by
        dsimp only [Pi.zero_apply] at hv ⊢; rw [hv, abs_zero, zero_mul])
    exact ⟨h_mem, h_norm.le⟩
  · -- Case 2: Strictly positive mass M₀ > 0
    set R₀ : ℝ := Real.sqrt (2 * E₀ / M₀) + 1
    have hR₀_ge1 : 1 ≤ R₀ := by dsimp [R₀]; linarith [Real.sqrt_nonneg (2 * E₀ / M₀)]
    set lam₀ : ℝ := (Real.pi / 4) * povznerDropGap p * κ₀ * (M₀ / 2)
    have hlam₀_pos : 0 < lam₀ := by
      dsimp only [lam₀]
      have := povznerDropGap_pos hp
      positivity
    set G₀ : ℝ := 4 * Real.pi * povznerSublinearConst p * c₀ * (M₀ + E₀)
    have hG₀_pos : 0 < G₀ := by
      dsimp only [G₀]
      have := povznerSublinearConst_pos hp
      have : 0 < M₀ + E₀ := by linarith
      positivity
    set ε : ℝ := (lam₀ / 2) / G₀
    have hε_pos : 0 < ε := div_pos (div_pos hlam₀_pos zero_lt_two) hG₀_pos
    set η : ℝ := povznerSublinearExp p
    set K_const : ℝ :=
      G₀ * ε ^ (-(p / 2 - η) / η) * M₀ +
        lam₀ * ((1 + R₀ ^ 2) / povznerDropRatio p) ^ (p / 2) * M₀
    have _hK_const_nn : 0 ≤ K_const := by
      dsimp only [K_const]
      have := povznerDropRatio_pos hp
      positivity
    set Cp : ℝ := max (weightedVelL1Norm p f₀) (2 * K_const / lam₀)
    have hCp0 : 0 ≤ Cp := le_trans (weightedVelL1Norm_nonneg p f₀) (le_max_left _ _)
    refine ⟨Cp, hCp0, fun γ b hb f hf_nn hf_l2 hf_sol hf_kin T hT ↦ ?_⟩
    obtain ⟨⟨Bp, _, hBp⟩, hMp_int_Icc⟩ :=
      memWeightedVelL1_of_isWeakHomogBoltzmannSol hp hb.1 hf₀_nn hf₀_mom hf_nn hf_l2 hf_sol
        hf_kin hT
    refine ⟨(hBp T ⟨hT, le_rfl⟩).1, ?_⟩
    obtain ⟨_, _, hC2⟩ := hf_l2
    have hf_l2_all : ∀ t ≥ (0 : ℝ), MemWeightedVelL1 2 (f t) := fun t ht ↦ (hC2 t ht).1
    -- Conservation of mass, L¹₂ norm, and Chebyshev ball mass lower bound for every τ ≥ 0
    have h_mass_eq : ∀ τ ≥ (0 : ℝ), ∫ v, f τ v = M₀ :=
      fun τ hτ ↦ integral_eq_of_isWeakHomogBoltzmannSol hf_sol hτ
    have h_l2_norm_eq : ∀ τ ≥ (0 : ℝ), weightedVelL1Norm 2 (f τ) = M₀ + E₀ := by
      intro τ hτ
      have h_int1 : Integrable (f τ) := (hf_l2_all τ hτ).integrable zero_le_two
      have h_int2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f τ v) := (hf_kin.2 τ hτ).1
      have h_congr : weightedVelL1Norm 2 (f τ) = ∫ v, (f τ v + ‖v‖ ^ 2 * f τ v) := by
        rw [weightedVelL1Norm_def]
        refine integral_congr_ae ((hf_nn τ hτ).mono fun v hv ↦ ?_)
        dsimp only
        rw [abs_of_nonneg hv, velPolyWeight_two]
        ring
      rw [h_congr, integral_add h_int1 h_int2, h_mass_eq τ hτ, ← velKineticEnergy_def,
        (hf_kin.2 τ hτ).2]
    have h_chebyshev : ∀ τ ≥ (0 : ℝ),
        M₀ / 2 ≤ ∫ v in Metric.closedBall (0 : VelSpace3) R₀, f τ v := by
      intro τ hτ
      let B_ball : Set VelSpace3 := Metric.closedBall (0 : VelSpace3) R₀
      have h_int1 : Integrable (f τ) := (hf_l2_all τ hτ).integrable zero_le_two
      have h_int2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f τ v) := (hf_kin.2 τ hτ).1
      have h_split := integral_add_compl (s := B_ball) measurableSet_closedBall h_int1
      have h_compl_le : (∫ v in B_ballᶜ, f τ v) ≤ E₀ / R₀ ^ 2 := by
        have hR0_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge1
        have h_pt : ∀ᵐ v ∂(volume.restrict B_ballᶜ),
            f τ v ≤ (1 / R₀ ^ 2) * (‖v‖ ^ 2 * f τ v) := by
          filter_upwards [ae_restrict_of_ae (hf_nn τ hτ),
            ae_restrict_mem measurableSet_closedBall.compl] with v hv_nn hv_out
          have hv_gt : R₀ < ‖v‖ := by
            simpa [B_ball, Metric.mem_closedBall, dist_zero_right] using hv_out
          have h_sq : 1 ≤ (1 / R₀ ^ 2) * ‖v‖ ^ 2 := by
            rw [one_div, inv_mul_eq_div, one_le_div (pow_pos hR0_pos 2)]
            exact pow_le_pow_left₀ hR0_pos.le hv_gt.le 2
          calc f τ v ≤ ((1 / R₀ ^ 2) * ‖v‖ ^ 2) * f τ v := le_mul_of_one_le_left hv_nn h_sq
            _ = (1 / R₀ ^ 2) * (‖v‖ ^ 2 * f τ v) := by ring
        calc
          (∫ v in B_ballᶜ, f τ v)
            ≤ ∫ v in B_ballᶜ, (1 / R₀ ^ 2) * (‖v‖ ^ 2 * f τ v) :=
              integral_mono_ae h_int1.integrableOn (h_int2.const_mul _).integrableOn h_pt
          _ = (1 / R₀ ^ 2) * ∫ v in B_ballᶜ, ‖v‖ ^ 2 * f τ v := integral_const_mul _ _
          _ ≤ (1 / R₀ ^ 2) * ∫ v, ‖v‖ ^ 2 * f τ v :=
              mul_le_mul_of_nonneg_left
                (setIntegral_le_integral h_int2
                  ((hf_nn τ hτ).mono fun v hv ↦ mul_nonneg (sq_nonneg ‖v‖) hv))
                (by positivity)
          _ = E₀ / R₀ ^ 2 := by rw [← velKineticEnergy_def, (hf_kin.2 τ hτ).2]; ring
      have h_ratio_le : E₀ / R₀ ^ 2 ≤ M₀ / 2 := by
        have hR0_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge1
        rw [div_le_div_iff₀ (pow_pos hR0_pos 2) zero_lt_two]
        have hsqrt_le : Real.sqrt (2 * E₀ / M₀) ≤ R₀ := by dsimp [R₀]; linarith
        have hsq : 2 * E₀ / M₀ ≤ R₀ ^ 2 := by
          calc 2 * E₀ / M₀ = (Real.sqrt (2 * E₀ / M₀)) ^ 2 :=
                (Real.sq_sqrt (div_nonneg (by positivity) hM₀_pos.le)).symm
            _ ≤ R₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
        rw [div_le_iff₀ hM₀_pos] at hsq
        linarith
      rw [h_mass_eq τ hτ] at h_split
      linarith
    -- Sublinear absorption at slice τ ∈ [0, T]
    have h_sub_absorb : ∀ τ ∈ Icc 0 T,
        G₀ * weightedVelL1Norm (p - 2 * η) (f τ) ≤
          (lam₀ / 2) * weightedVelL1Norm p (f τ) + G₀ * ε ^ (-(p / 2 - η) / η) * M₀ := by
      intro τ hτ
      have h_ft_p := (hBp τ hτ).1
      have h_ft_sub : MemWeightedVelL1 (p - 2 * η) (f τ) :=
        h_ft_p.of_le (by dsimp [η]; linarith [povznerSublinearExp_pos hp])
      have h_ft_int : Integrable (f τ) := (hf_l2_all τ hτ.1).integrable zero_le_two
      set C_eps : ℝ := ε ^ (-(p / 2 - η) / η)
      have h_pt : ∀ᵐ v ∂volume,
          |f τ v| * velPolyWeight (p - 2 * η) v ≤
            ε * (|f τ v| * velPolyWeight p v) + C_eps * f τ v := by
        filter_upwards [hf_nn τ hτ.1] with v hv
        have hy := velPolyWeight_sub_le_mul_add hp hε_pos v
        have hw_eq : velPolyWeight (p - 2 * η) v = (1 + ‖v‖ ^ 2) ^ (p / 2 - η) := by
          rw [velPolyWeight_def]; congr 1; dsimp [η]; ring
        rw [abs_of_nonneg hv, hw_eq]
        calc f τ v * (1 + ‖v‖ ^ 2) ^ (p / 2 - η)
            ≤ f τ v * (ε * velPolyWeight p v + C_eps) :=
              mul_le_mul_of_nonneg_left hy hv
          _ = ε * (f τ v * velPolyWeight p v) + C_eps * f τ v := by ring
      have h_int_le := integral_mono_ae h_ft_sub.integrable_abs
        ((h_ft_p.integrable_abs.const_mul ε).add (h_ft_int.const_mul C_eps)) h_pt
      dsimp only [Pi.add_apply] at h_int_le
      rw [← weightedVelL1Norm_def, integral_add (h_ft_p.integrable_abs.const_mul ε)
        (h_ft_int.const_mul C_eps), integral_const_mul, integral_const_mul,
        ← weightedVelL1Norm_def, h_mass_eq τ hτ.1] at h_int_le
      have hG_mul := mul_le_mul_of_nonneg_left h_int_le hG₀_pos.le
      have hG_eps : G₀ * ε = lam₀ / 2 := by dsimp [ε]; field_simp [hG₀_pos.ne']
      calc G₀ * weightedVelL1Norm (p - 2 * η) (f τ)
          ≤ G₀ * (ε * weightedVelL1Norm p (f τ) + C_eps * M₀) := hG_mul
        _ = (G₀ * ε) * weightedVelL1Norm p (f τ) + G₀ * C_eps * M₀ := by ring
        _ = (lam₀ / 2) * weightedVelL1Norm p (f τ) + G₀ * ε ^ (-(p / 2 - η) / η) * M₀ := by
            rw [hG_eps]
    -- Establish the subinterval dissipative inequality on [0, T] by sending A = n + N₀ + 1 → ∞
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((1 + R₀ ^ 2) / povznerDropRatio p)
    have h_sub_ineq : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        weightedVelL1Norm p (f t) - weightedVelL1Norm p (f s) ≤
          -(lam₀ / 2) * (∫ τ in Ioc s t, weightedVelL1Norm p (f τ)) + K_const * (t - s) := by
      intro s t hs0 hst htT
      let A_seq : ℕ → ℝ := fun n ↦ ((n + N₀ : ℕ) : ℝ) + 1
      have hA_nn : ∀ n, 0 ≤ A_seq n := fun n ↦ by positivity
      have hA_sep : ∀ n, 1 + R₀ ^ 2 ≤ povznerDropRatio p * (1 + A_seq n) := fun n ↦ by
        have h1 : (1 + R₀ ^ 2) / povznerDropRatio p ≤ A_seq n := by
          dsimp [A_seq]
          have : (N₀ : ℝ) ≤ (n + N₀ : ℕ) := Nat.cast_le.mpr (Nat.le_add_left N₀ n)
          linarith
        have h2 := (div_le_iff₀ (povznerDropRatio_pos hp)).mp h1
        nlinarith [povznerDropRatio_pos hp]
      -- Step A: For each n, bound M_{p, A_n}(t) - M_{p, A_n}(s)
      let capInt : ℕ → ℝ → ℝ := fun n τ ↦ ∫ v, povznerCapTest p (A_seq n) v * f τ v
      have hcap_cont : ∀ n, ContinuousOn (capInt n) (Icc 0 T) := fun n ↦
        continuousOn_integral_isBoundedC1Vel hf_sol (isBoundedC1Vel_povznerCapTest (hA_nn n)) hT
      have hMp_Ioc : IntegrableOn (fun τ ↦ weightedVelL1Norm p (f τ)) (Ioc s t) volume :=
        hMp_int_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs0 htT))
      have h_step_n : ∀ n : ℕ,
          (∫ v, povznerTruncWeight p (A_seq n) (‖v‖ ^ 2) * f t v) -
            (∫ v, povznerTruncWeight p (A_seq n) (‖v‖ ^ 2) * f s v) ≤
            -lam₀ * (∫ τ in Ioc s t, capInt n τ) +
              (lam₀ / 2) * (∫ τ in Ioc s t, weightedVelL1Norm p (f τ)) + K_const * (t - s) := by
        intro n
        obtain ⟨_, _, h_evol⟩ := truncMoment_evolution hf₀_l2 hf_l2_all hf_sol hf_kin
          (p := p) (hA_nn n)
        obtain ⟨h_coll_int, h_diff⟩ := h_evol s t hs0 hst
        have hcap_Ioc : IntegrableOn (capInt n) (Ioc s t) volume :=
          (hcap_cont n).integrableOn_Icc.mono_set
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs0 htT))
        have h_sum1 : IntegrableOn
            (fun τ ↦ -lam₀ * capInt n τ + (lam₀ / 2) * weightedVelL1Norm p (f τ))
            (Ioc s t) volume :=
          (hcap_Ioc.const_mul (-lam₀)).add (hMp_Ioc.const_mul (lam₀ / 2))
        have h_rhs_Ioc : IntegrableOn
            (fun τ ↦ -lam₀ * capInt n τ + (lam₀ / 2) * weightedVelL1Norm p (f τ) + K_const)
            (Ioc s t) volume :=
          h_sum1.add (integrableOn_const measure_Ioc_lt_top.ne)
        have h_mono := setIntegral_mono_on h_coll_int h_rhs_Ioc measurableSet_Ioc fun τ hτ ↦ by
          have hτ0 : 0 ≤ τ := hs0.trans hτ.1.le
          have hτ_Icc : τ ∈ Icc 0 T := ⟨hτ0, hτ.2.trans htT⟩
          have h_coerc := sigmaWeakCollisionForm_povznerBoundedTest_coercive_le
            hγ₀ hγ₀1 hc₀.le hκ₀.le hp hb hR₀_ge1 (hA_sep n) (hf_nn τ hτ0) (hBp τ hτ_Icc).1
            (by positivity) (h_chebyshev τ hτ0)
          rw [h_l2_norm_eq τ hτ0, h_mass_eq τ hτ0] at h_coerc
          have h_abs := h_sub_absorb τ hτ_Icc
          dsimp only [G₀, lam₀, K_const, capInt] at h_coerc h_abs ⊢
          linarith
        rw [integral_add h_sum1 (integrableOn_const measure_Ioc_lt_top.ne),
          integral_add (hcap_Ioc.const_mul (-lam₀)) (hMp_Ioc.const_mul (lam₀ / 2)),
          integral_const_mul, integral_const_mul, setIntegral_const,
          Real.volume_real_Ioc_of_le hst, smul_eq_mul, mul_comm (t - s) K_const] at h_mono
        linarith
      -- Step B: Convergence as n → ∞
      have h_trunc_lim : ∀ τ ∈ Icc 0 T,
          Tendsto (fun n ↦ ∫ v, povznerTruncWeight p (A_seq n) (‖v‖ ^ 2) * f τ v)
            atTop (𝓝 (weightedVelL1Norm p (f τ))) := by
        intro τ hτ
        have h_eq : weightedVelL1Norm p (f τ) = ∫ v, velPolyWeight p v * f τ v := by
          rw [weightedVelL1Norm_def]
          exact integral_congr_ae ((hf_nn τ hτ.1).mono fun v hv ↦ by
            dsimp only; rw [abs_of_nonneg hv, mul_comm])
        rw [h_eq]
        refine tendsto_integral_of_dominated_convergence
          (fun v ↦ |f τ v| * velPolyWeight p v)
          (fun n ↦ (integrable_and_integral_povznerTruncWeight_mul (hA_nn n)
            (hf_l2_all τ hτ.1)).1.aestronglyMeasurable)
          (hBp τ hτ).1.integrable_abs
          (fun n ↦ Filter.Eventually.of_forall fun v ↦ ?_)
          (Filter.Eventually.of_forall fun v ↦ ?_)
        · have hw_nn : 0 ≤ povznerTruncWeight p (A_seq n) (‖v‖ ^ 2) :=
            le_trans (by positivity)
              (one_add_le_povznerTruncWeight hp (hA_nn n) (sq_nonneg ‖v‖))
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn, mul_comm _ |f τ v|, velPolyWeight_def]
          exact mul_le_mul_of_nonneg_left
            (povznerTruncWeight_le_rpow hp (hA_nn n) (sq_nonneg ‖v‖)) (abs_nonneg _)
        · rw [velPolyWeight_def]
          exact ((tendsto_povznerTruncWeight_atTop (p := p) (sq_nonneg ‖v‖)).comp
            (tendsto_add_atTop_nat N₀)).mul_const (f τ v)
      have h_cap_pt_lim : ∀ τ ∈ Icc 0 T,
          Tendsto (fun n ↦ capInt n τ) atTop (𝓝 (weightedVelL1Norm p (f τ))) := by
        intro τ hτ
        have h_eq : weightedVelL1Norm p (f τ) = ∫ v, velPolyWeight p v * f τ v := by
          rw [weightedVelL1Norm_def]
          exact integral_congr_ae ((hf_nn τ hτ.1).mono fun v hv ↦ by
            dsimp only; rw [abs_of_nonneg hv, mul_comm])
        rw [h_eq]
        refine tendsto_integral_of_dominated_convergence
          (fun v ↦ |f τ v| * velPolyWeight p v)
          (fun n ↦ by
            have hc1 := isBoundedC1Vel_povznerCapTest (p := p) (hA_nn n)
            exact hc1.1.continuous.aestronglyMeasurable.mul
              (hf_l2_all τ hτ.1).aestronglyMeasurable)
          (hBp τ hτ).1.integrable_abs
          (fun n ↦ Filter.Eventually.of_forall fun v ↦ ?_)
          (Filter.Eventually.of_forall fun v ↦ ?_)
        · obtain ⟨hc_nn, hc_le⟩ := povznerCapTest_bounds hp (hA_nn n) v
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nn, mul_comm _ |f τ v|]
          exact mul_le_mul_of_nonneg_left (hc_le.trans (min_le_left _ _)) (abs_nonneg _)
        · exact ((tendsto_povznerCapTest_atTop p v).comp
            (tendsto_add_atTop_nat N₀)).mul_const (f τ v)
      have h_cap_Ioc_lim : Tendsto (fun n ↦ ∫ τ in Ioc s t, capInt n τ)
          atTop (𝓝 (∫ τ in Ioc s t, weightedVelL1Norm p (f τ))) := by
        refine tendsto_integral_of_dominated_convergence
          (fun _ ↦ Bp)
          (fun n ↦ ((hcap_cont n).integrableOn_Icc.mono_set
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs0 htT))).aestronglyMeasurable)
          (integrableOn_const measure_Ioc_lt_top.ne)
          (fun n ↦ ?_)
          ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
          have hτ_Icc : τ ∈ Icc 0 T := ⟨hs0.trans hτ.1.le, hτ.2.trans htT⟩
          have hc_nn : 0 ≤ capInt n τ :=
            integral_nonneg_of_ae ((hf_nn τ hτ_Icc.1).mono fun v hv ↦
              mul_nonneg (povznerCapTest_bounds hp (hA_nn n) v).1 hv)
          have hc_le : capInt n τ ≤ weightedVelL1Norm p (f τ) := by
            rw [weightedVelL1Norm_def]
            have hc1 := isBoundedC1Vel_povznerCapTest (p := p) (hA_nn n)
            obtain ⟨M, _, hM⟩ := hc1.2.1
            have hint1 : Integrable (fun v ↦ povznerCapTest p (A_seq n) v * f τ v) :=
              ((hf_l2_all τ hτ_Icc.1).integrable zero_le_two).bdd_mul
                hc1.1.continuous.aestronglyMeasurable
                (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM v)
            refine integral_mono_ae hint1 (hBp τ hτ_Icc).1.integrable_abs ?_
            filter_upwards [hf_nn τ hτ_Icc.1] with v hv
            rw [abs_of_nonneg hv, mul_comm (f τ v)]
            exact mul_le_mul_of_nonneg_right
              (((povznerCapTest_bounds hp (hA_nn n) v).2).trans (min_le_left _ _)) hv
          rw [Real.norm_eq_abs, abs_of_nonneg hc_nn]
          exact hc_le.trans (hBp τ hτ_Icc).2
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
          exact h_cap_pt_lim τ ⟨hs0.trans hτ.1.le, hτ.2.trans htT⟩
      have h_lhs_tend :=
        (h_trunc_lim t ⟨hs0.trans hst, htT⟩).sub (h_trunc_lim s ⟨hs0, hst.trans htT⟩)
      have h_rhs_tend :=
        ((h_cap_Ioc_lim.const_mul (-lam₀)).add
          (tendsto_const_nhds (x := (lam₀ / 2) * ∫ τ in Ioc s t, weightedVelL1Norm p (f τ)))).add
          (tendsto_const_nhds (x := K_const * (t - s)))
      have h_lim_ineq := le_of_tendsto_of_tendsto h_lhs_tend h_rhs_tend
        (Filter.Eventually.of_forall h_step_n)
      linarith
    -- Step C: Apply dissipative Integral Grönwall to u(τ) = weightedVelL1Norm p (f τ) - Cp
    let u : ℝ → ℝ := fun τ ↦ weightedVelL1Norm p (f τ) - Cp
    have hu_int : IntegrableOn u (Ioc 0 T) volume :=
      (hMp_int_Icc.mono_set Ioc_subset_Icc_self).sub (integrableOn_const measure_Ioc_lt_top.ne)
    have hu0 : u 0 ≤ 0 := by
      have hf0_ae := ae_eq_at_zero_of_isWeakHomogBoltzmannSol hf_sol hf₀_int
        ((hf_l2_all 0 le_rfl).integrable zero_le_two)
      have h_norm0 : weightedVelL1Norm p (f 0) = weightedVelL1Norm p f₀ := by
        rw [weightedVelL1Norm_def, weightedVelL1Norm_def]
        exact integral_congr_ae (hf0_ae.mono fun v hv ↦ by dsimp only; rw [hv])
      dsimp only [u, Cp]
      rw [h_norm0]
      linarith [le_max_left (weightedVelL1Norm p f₀) (2 * K_const / lam₀)]
    have hu_sub : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        u t - u s ≤ -(lam₀ / 2) * ∫ τ in Ioc s t, u τ := by
      intro s t hs0 hst htT
      have hMp_Ioc : IntegrableOn (fun τ ↦ weightedVelL1Norm p (f τ)) (Ioc s t) volume :=
        hMp_int_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs0 htT))
      have h_u_int_eq : (∫ τ in Ioc s t, u τ) =
          (∫ τ in Ioc s t, weightedVelL1Norm p (f τ)) - Cp * (t - s) := by
        dsimp only [u]
        rw [integral_sub hMp_Ioc (integrableOn_const measure_Ioc_lt_top.ne),
          setIntegral_const, Real.volume_real_Ioc_of_le hst, smul_eq_mul, mul_comm]
      have hK_le : K_const ≤ (lam₀ / 2) * Cp := by
        have hCp_ge : 2 * K_const / lam₀ ≤ Cp := le_max_right _ _
        calc K_const = (lam₀ / 2) * (2 * K_const / lam₀) := by field_simp [hlam₀_pos.ne']
          _ ≤ (lam₀ / 2) * Cp := mul_le_mul_of_nonneg_left hCp_ge (by positivity)
      have h_ts_nn : 0 ≤ t - s := sub_nonneg.mpr hst
      have h_base := h_sub_ineq s t hs0 hst htT
      dsimp only [u]
      rw [h_u_int_eq]
      nlinarith [mul_le_mul_of_nonneg_right hK_le h_ts_nn]
    have huT := le_zero_of_sub_le_neg_mul_setIntegral_Ioc (div_pos hlam₀_pos zero_lt_two)
      hu_int hu0 hu_sub T ⟨hT, le_rfl⟩
    dsimp only [u] at huT
    linarith

end PaperLib.Analysis.PDE.HomogeneousBoltzmann
