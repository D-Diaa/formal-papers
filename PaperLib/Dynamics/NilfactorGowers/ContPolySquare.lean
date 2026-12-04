module

public import PaperLib.Dynamics.NilfactorGowers.ContPolyVector

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Smooth Fourier Approximation, $L^2$ Square Functions, and $L^p$ Maximal Bounds ($p \ge 2$)

This module establishes:

1. Density of continuous functions with integrable Fourier transform in $L^p(\mathbb{R}^d)$
   (`exists_smooth_fourier_approx`) and $L^p$-convergence of `anisoGaussAvgZ` as $k \to \pm\infty$
   for general `MemLp` functions.
2. General Plancherel $L^2$ square-function bound `eLpNorm_sq_contMult_two_le` and the uniform
   $L^2$ dyadic difference square-function bound `exists_dyadic_diff_sq_two_le`.
3. Reduction of `contPolyMaximal d` to the dyadic difference square function
   (`eLpNorm_contPolyMaximal_le_of_diff_sq`) and the maximal bound `exists_contPolyMaximal_ge_two`
   for all $2 \le p < \infty$.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

open MeasureTheory.ContinuousPolyVar MeasureTheory.IonescuWainger MeasureTheory.MajorArcApprox
  PaperLib.Dynamics.NilfactorGowers

namespace MeasureTheory.ContPolyCurve

public section

/-! ### 1. Smooth Fourier Approximation and $L^p$ Convergence of Gaussian Averages -/

/-- Any $F \in L^p(\mathbb{R}^d)$ ($1 < p < \infty$) can be approximated in $L^p$ arbitrarily
closely by a continuous integrable function $G$ with integrable Fourier transform. -/
theorem exists_smooth_fourier_approx {d : ℕ} {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤)
    {F : (Fin d → ℝ) → ℂ} (hFLp : MemLp F p volume) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ G : (Fin d → ℝ) → ℂ, Continuous G ∧ Integrable G volume ∧
      Integrable (contFourier G) volume ∧ eLpNorm (F - G) p volume ≤ ε := by
  have hp1 : 1 ≤ p := hp.le
  have hε2 : ε / 2 ≠ 0 := by
    intro h0
    rcases (ENNReal.div_eq_zero_iff.mp h0) with h | h
    · exact hε h
    · exact ENNReal.ofNat_ne_top h
  obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_Lp⟩ :=
    hFLp.exists_hasCompactSupport_eLpNorm_sub_le hpt hε2
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  have htend := tendsto_eLpNorm_anisoGaussAvgZ_neg hp hpt hg_cont hg_supp
  have hmem : ∀ᶠ m : ℕ in atTop,
      eLpNorm (anisoGaussAvgZ d (-(m : ℤ)) g - g) p volume < ε / 2 := by
    rcases eq_or_ne (ε / 2) ⊤ with htop | hfin
    · exact Filter.Eventually.of_forall fun m ↦ by
        rw [htop]
        have hgm : MemLp (anisoGaussAvgZ d (-(m : ℤ)) g) p volume :=
          memLp_iff.mpr (lt_of_le_of_lt
            (eLpNorm_anisoGaussAvgZ_le d (-(m : ℤ)) hp1 hpt hg_cont.measurable)
            hg_Lp.eLpNorm_lt_top)
        exact (hgm.sub hg_Lp).eLpNorm_lt_top
    · exact htend.eventually (Iio_mem_nhds (pos_iff_ne_zero.mpr hε2))
  obtain ⟨m, hm⟩ := hmem.exists
  let G : (Fin d → ℝ) → ℂ := anisoGaussAvgZ d (-(m : ℤ)) g
  have hG_cont : Continuous G := by
    obtain ⟨M, hM⟩ := hg_supp.exists_bound_of_continuous hg_cont
    refine continuous_of_dominated
      (bound := fun y : Fin d → ℝ ↦ anisoGaussKernelZ d (-(m : ℤ)) y * M) ?_ ?_ ?_ ?_
    · intro x
      exact ((Complex.continuous_ofReal.comp (continuous_anisoGaussKernelZ d (-(m : ℤ)))).mul
        (hg_cont.comp (continuous_const.add continuous_id))).aestronglyMeasurable
    · intro x
      refine ae_of_all _ fun y ↦ ?_
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (anisoGaussKernelZ_nonneg d (-(m : ℤ)) y)]
      exact mul_le_mul_of_nonneg_left (hM (x + y)) (anisoGaussKernelZ_nonneg d (-(m : ℤ)) y)
    · exact (integrable_anisoGaussKernelZ d (-(m : ℤ))).mul_const M
    · refine ae_of_all _ fun y ↦ ?_
      exact continuous_const.mul (hg_cont.comp (continuous_id.add continuous_const))
  have hG_int : Integrable G volume := by
    refine ⟨hG_cont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hle := lintegral_enorm_anisoGaussAvgZ_rpow_le d (-(m : ℤ)) le_rfl hg_cont.measurable
    simp only [ENNReal.rpow_one] at hle
    exact lt_of_le_of_lt hle hg_int.2
  have hG_fint : Integrable (contFourier G) volume := by
    have hfeq : contFourier G = fun ξ ↦ anisoGaussMultZ d (-(m : ℤ)) ξ * contFourier g ξ := by
      ext ξ; exact contFourier_anisoGaussAvgZ (-(m : ℤ)) hg_int ξ
    rw [hfeq]
    have hcf_bd : ∀ ξ : Fin d → ℝ, ‖contFourier g ξ‖ ≤ ∫ x : Fin d → ℝ, ‖g x‖ := fun ξ ↦ by
      calc ‖contFourier g ξ‖
          = ‖∫ x : Fin d → ℝ, g x * Complex.exp (-2 * Real.pi * Complex.I *
              ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ))‖ := rfl
        _ ≤ ∫ x : Fin d → ℝ, ‖g x * Complex.exp (-2 * Real.pi * Complex.I *
              ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ))‖ := norm_integral_le_integral_norm _
        _ = ∫ x : Fin d → ℝ, ‖g x‖ := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            have h1 := norm_exp_pi_I_sum (-2) x ξ
            norm_num at h1
            dsimp only
            rw [norm_mul, show (-2 : ℂ) * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ) =
              -(2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)) by ring,
              h1, mul_one]
    have hkm_int : Integrable (anisoGaussMultZ d (-(m : ℤ))) volume :=
      integrable_anisoGaussMultZ (-(m : ℤ))
    refine (hkm_int.norm.mul_const (∫ x : Fin d → ℝ, ‖g x‖)).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · exact hkm_int.aestronglyMeasurable.mul (continuous_contFourier hg_int).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hcf_bd ξ) (norm_nonneg _)
  refine ⟨G, hG_cont, hG_int, hG_fint, ?_⟩
  have hsplit : F - G = (F - g) + (g - G) := by ext x; simp
  have hsub_eq : eLpNorm (g - G) p volume =
      eLpNorm (anisoGaussAvgZ d (-(m : ℤ)) g - g) p volume := by
    have hneg : g - G = -(anisoGaussAvgZ d (-(m : ℤ)) g - g) := by ext x; simp [G]
    rw [hneg, eLpNorm_neg]
  calc eLpNorm (F - G) p volume
      = eLpNorm ((F - g) + (g - G)) p volume := by rw [hsplit]
    _ ≤ eLpNorm (F - g) p volume + eLpNorm (g - G) p volume := eLpNorm_add_le hp1
    _ ≤ ε / 2 + ε / 2 := add_le_add hg_dist (hsub_eq.trans_le hm.le)
    _ = ε := ENNReal.add_halves ε

/-- $L^p$-convergence `anisoGaussAvgZ d (-R) F → F` for general measurable $F \in L^p$
($1 < p < \infty$). -/
theorem tendsto_eLpNorm_anisoGaussAvgZ_neg_memLp {d : ℕ} {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤)
    {F : (Fin d → ℝ) → ℂ} (hF : Measurable F) (hFLp : MemLp F p volume) :
    Tendsto (fun R : ℕ ↦ eLpNorm (anisoGaussAvgZ d (-(R : ℤ)) F - F) p volume)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hε3 : ε / 3 ≠ 0 := by
    intro h0
    rcases ENNReal.div_eq_zero_iff.mp h0 with h | h
    · exact hε.ne' h
    · exact ENNReal.ofNat_ne_top h
  obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_Lp⟩ :=
    hFLp.exists_hasCompactSupport_eLpNorm_sub_le hpt hε3
  have htend := tendsto_eLpNorm_anisoGaussAvgZ_neg hp hpt hg_cont hg_supp
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp htend) (ε / 3) (pos_iff_ne_zero.mpr hε3)
  refine ⟨N, fun R hR ↦ ?_⟩
  have hadd_ae := anisoGaussAvgZ_add_ae_of_memLp d (-(R : ℤ)) hp.le hpt hp.le hpt
    (hF.sub hg_cont.measurable) hg_cont.measurable (hFLp.sub hg_Lp) hg_Lp
  have hsplit : ∀ᵐ x : Fin d → ℝ, (anisoGaussAvgZ d (-(R : ℤ)) F - F) x =
      (anisoGaussAvgZ d (-(R : ℤ)) (F - g) + (anisoGaussAvgZ d (-(R : ℤ)) g - g) + (g - F)) x := by
    have heq : (F - g) + g = F := by ext x; simp
    filter_upwards [hadd_ae] with x hx
    rw [heq] at hx
    simp only [Pi.sub_apply, Pi.add_apply, hx]; ring
  have h1 := eLpNorm_anisoGaussAvgZ_le d (-(R : ℤ)) hp.le hpt (hF.sub hg_cont.measurable)
  have h3 : eLpNorm (g - F) p volume = eLpNorm (F - g) p volume := by
    have : g - F = -(F - g) := by ext x; simp
    rw [this, eLpNorm_neg]
  calc eLpNorm (anisoGaussAvgZ d (-(R : ℤ)) F - F) p volume
      = eLpNorm (anisoGaussAvgZ d (-(R : ℤ)) (F - g) + (anisoGaussAvgZ d (-(R : ℤ)) g - g) +
          (g - F)) p volume := eLpNorm_congr_ae hsplit
    _ ≤ eLpNorm (anisoGaussAvgZ d (-(R : ℤ)) (F - g) + (anisoGaussAvgZ d (-(R : ℤ)) g - g))
          p volume + eLpNorm (g - F) p volume := eLpNorm_add_le hp.le
    _ ≤ eLpNorm (anisoGaussAvgZ d (-(R : ℤ)) (F - g)) p volume +
          eLpNorm (anisoGaussAvgZ d (-(R : ℤ)) g - g) p volume + eLpNorm (g - F) p volume :=
        add_le_add_left (eLpNorm_add_le hp.le) _
    _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add (h1.trans hg_dist) (hN R hR))
        (h3.trans_le hg_dist)
    _ = ε := by
        rw [← ENNReal.add_div, ← ENNReal.add_div, show ε + ε + ε = ε * 3 by ring,
          ENNReal.mul_div_cancel_right (by norm_num) ENNReal.ofNat_ne_top]

/-- $L^p$-decay `anisoGaussAvgZ d R F → 0` for general measurable $F \in L^p$
($1 \le d$, $1 < p < \infty$). -/
theorem tendsto_eLpNorm_anisoGaussAvgZ_pos_memLp {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp : 1 < p) (hpt : p ≠ ⊤) {F : (Fin d → ℝ) → ℂ} (hF : Measurable F)
    (hFLp : MemLp F p volume) :
    Tendsto (fun R : ℕ ↦ eLpNorm (anisoGaussAvgZ d (R : ℤ) F) p volume) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hε2 : ε / 2 ≠ 0 := by
    intro h0
    rcases ENNReal.div_eq_zero_iff.mp h0 with h | h
    · exact hε.ne' h
    · exact ENNReal.ofNat_ne_top h
  obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_Lp⟩ :=
    hFLp.exists_hasCompactSupport_eLpNorm_sub_le hpt hε2
  have htend := tendsto_eLpNorm_anisoGaussAvgZ_pos hd hp hpt hg_cont hg_supp
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp htend) (ε / 2) (pos_iff_ne_zero.mpr hε2)
  refine ⟨N, fun R hR ↦ ?_⟩
  have hadd_ae := anisoGaussAvgZ_add_ae_of_memLp d (R : ℤ) hp.le hpt hp.le hpt
    (hF.sub hg_cont.measurable) hg_cont.measurable (hFLp.sub hg_Lp) hg_Lp
  have hsplit : ∀ᵐ x : Fin d → ℝ,
      anisoGaussAvgZ d (R : ℤ) F x =
        (anisoGaussAvgZ d (R : ℤ) (F - g) + anisoGaussAvgZ d (R : ℤ) g) x := by
    have heq : (F - g) + g = F := by ext x; simp
    filter_upwards [hadd_ae] with x hx; rw [heq] at hx; exact hx
  have h1 := eLpNorm_anisoGaussAvgZ_le d (R : ℤ) hp.le hpt (hF.sub hg_cont.measurable)
  calc eLpNorm (anisoGaussAvgZ d (R : ℤ) F) p volume
      = eLpNorm (anisoGaussAvgZ d (R : ℤ) (F - g) + anisoGaussAvgZ d (R : ℤ) g) p volume :=
        eLpNorm_congr_ae hsplit
    _ ≤ eLpNorm (anisoGaussAvgZ d (R : ℤ) (F - g)) p volume +
          eLpNorm (anisoGaussAvgZ d (R : ℤ) g) p volume := eLpNorm_add_le hp.le
    _ ≤ ε / 2 + ε / 2 := add_le_add (h1.trans hg_dist) (hN R hR)
    _ = ε := ENNReal.add_halves ε

/-! ### 2. $L^2$ Dyadic Difference Square Function and Maximal Bounds ($2 \le p < \infty$) -/

/-- Pointwise $\ell^2$ triangle inequality for finite sums in $\mathbb{C}$. -/
theorem sqrt_sum_add_sq_le {K : ℕ} (a b : Fin K → ℂ) :
    Real.sqrt (∑ k : Fin K, ‖a k + b k‖ ^ 2) ≤
      Real.sqrt (∑ k : Fin K, ‖a k‖ ^ 2) + Real.sqrt (∑ k : Fin K, ‖b k‖ ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
    (fun k ↦ ‖a k‖) (fun k ↦ ‖b k‖)
  have hcs_rt : ∑ k : Fin K, ‖a k‖ * ‖b k‖ ≤
      Real.sqrt (∑ k : Fin K, ‖a k‖ ^ 2) * Real.sqrt (∑ k : Fin K, ‖b k‖ ^ 2) := by
    calc ∑ k : Fin K, ‖a k‖ * ‖b k‖
        = Real.sqrt ((∑ k : Fin K, ‖a k‖ * ‖b k‖) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm
      _ ≤ Real.sqrt ((∑ k : Fin K, ‖a k‖ ^ 2) * ∑ k : Fin K, ‖b k‖ ^ 2) :=
          Real.sqrt_le_sqrt hcs
      _ = _ := Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have hexp : ∑ k : Fin K, ‖a k + b k‖ ^ 2 ≤
      ∑ k : Fin K, ‖a k‖ ^ 2 + 2 * ∑ k : Fin K, ‖a k‖ * ‖b k‖ + ∑ k : Fin K, ‖b k‖ ^ 2 := by
    calc ∑ k : Fin K, ‖a k + b k‖ ^ 2
        ≤ ∑ k : Fin K, (‖a k‖ + ‖b k‖) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = ∑ k : Fin K, (‖a k‖ ^ 2 + 2 * (‖a k‖ * ‖b k‖) + ‖b k‖ ^ 2) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hsq : ∑ k : Fin K, ‖a k + b k‖ ^ 2 ≤
      (Real.sqrt (∑ k : Fin K, ‖a k‖ ^ 2) + Real.sqrt (∑ k : Fin K, ‖b k‖ ^ 2)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    linarith
  calc Real.sqrt (∑ k : Fin K, ‖a k + b k‖ ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ k : Fin K, ‖a k‖ ^ 2) +
          Real.sqrt (∑ k : Fin K, ‖b k‖ ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Minkowski inequality for finite $\ell^2$ square functions in $L^p$ ($1 \le p$). -/
theorem eLpNorm_sq_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u v : Fin K → α → ℂ} (hu : ∀ k, Measurable (u k)) (hv : ∀ k, Measurable (v k)) :
    eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖u k x + v k x‖ ^ 2)) p μ ≤
      eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖u k x‖ ^ 2)) p μ +
        eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖v k x‖ ^ 2)) p μ := by
  have hmuv : Measurable fun x ↦ Real.sqrt (∑ k : Fin K, ‖u k x + v k x‖ ^ 2) :=
    Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun k _ ↦ ((hu k).add (hv k)).norm.pow_const 2)
  have hpt : ∀ x, ‖Real.sqrt (∑ k : Fin K, ‖u k x + v k x‖ ^ 2)‖ₑ ≤
      ‖Real.sqrt (∑ k : Fin K, ‖u k x‖ ^ 2) + Real.sqrt (∑ k : Fin K, ‖v k x‖ ^ 2)‖ₑ := fun x ↦ by
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (sqrt_sum_add_sq_le (fun k ↦ u k x) (fun k ↦ v k x))
  exact (eLpNorm_mono_eNorm hmuv.aestronglyMeasurable hpt).trans
    (eLpNorm_add_le (f := fun x ↦ Real.sqrt (∑ k : Fin K, ‖u k x‖ ^ 2))
      (g := fun x ↦ Real.sqrt (∑ k : Fin K, ‖v k x‖ ^ 2)) hp)

/-- General Plancherel $L^2$ square-function bound for a finite family of bounded measurable
Fourier multipliers `m : Fin K → (Fin d → ℝ) → ℂ` on Fourier-integrable continuous functions. -/
theorem eLpNorm_sq_contMult_two_le {d K : ℕ} (m : Fin K → (Fin d → ℝ) → ℂ)
    (hm_meas : ∀ k, Measurable (m k)) {B : ℝ} (hB : 0 ≤ B)
    (hm_sum : ∀ ξ : Fin d → ℝ, ∑ k : Fin K, ‖m k ξ‖ ^ 2 ≤ B)
    {F : (Fin d → ℝ) → ℂ} (hF_cont : Continuous F) (hF_int : Integrable F volume)
    (hF_fint : Integrable (contFourier F) volume) :
    eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖contMult (m k) F x‖ ^ 2)) 2 volume ≤
      ENNReal.ofReal (Real.sqrt B) * eLpNorm F 2 volume := by
  have hm_bd : ∀ (k : Fin K) (ξ : Fin d → ℝ), ‖m k ξ‖ ≤ Real.sqrt B := fun k ξ ↦ by
    calc ‖m k ξ‖ = Real.sqrt (‖m k ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (∑ j : Fin K, ‖m j ξ‖ ^ 2) :=
          Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j : Fin K ↦ ‖m j ξ‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k))
      _ ≤ Real.sqrt B := Real.sqrt_le_sqrt (hm_sum ξ)
  have hprod_int : ∀ k : Fin K, Integrable (fun ξ ↦ m k ξ * contFourier F ξ) volume := fun k ↦
    (hF_fint.norm.const_mul (Real.sqrt B)).mono'
      ((hm_meas k).aestronglyMeasurable.mul hF_fint.aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hm_bd k ξ) (norm_nonneg _))
  have hF_Lp2 : MemLp F 2 volume :=
    memLp_of_continuous_integrable_fourier hF_cont hF_int hF_fint (by norm_num)
  have hprod_memLp : ∀ k : Fin K, MemLp (fun ξ ↦ m k ξ * contFourier F ξ) 2 volume := fun k ↦ by
    have hcf_Lp2 : MemLp (contFourier F) 2 volume := by
      rw [memLp_iff, eLpNorm_contFourier_two_eq hF_int hF_Lp2]
      exact hF_Lp2.eLpNorm_lt_top
    exact (hcf_Lp2.norm.const_mul (Real.sqrt B)).mono'
      ((hm_meas k).aestronglyMeasurable.mul hF_fint.aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hm_bd k ξ) (norm_nonneg _))
  have hcm_cont : ∀ k : Fin K, Continuous (contMult (m k) F) := fun k ↦ by
    refine continuous_of_dominated
      (bound := fun ξ : Fin d → ℝ ↦ ‖m k ξ * contFourier F ξ‖) ?_ ?_ (hprod_int k).norm ?_
    · intro x
      have hexp : Continuous fun ξ : Fin d → ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)) := by
        fun_prop
      exact (hprod_int k).aestronglyMeasurable.mul hexp.aestronglyMeasurable
    · intro x
      refine ae_of_all _ fun ξ ↦ ?_
      change ‖m k ξ * contFourier F ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ))‖ ≤ _
      have h1 := norm_exp_pi_I_sum 2 x ξ
      norm_num at h1
      rw [norm_mul, h1, mul_one]
    · refine ae_of_all _ fun ξ ↦ ?_
      change Continuous fun x : Fin d → ℝ ↦ m k ξ * contFourier F ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ))
      fun_prop
  have hterm_eq : ∀ k : Fin K,
      ∫⁻ x : Fin d → ℝ, ‖contMult (m k) F x‖ₑ ^ (2 : ℝ) =
        ∫⁻ ξ : Fin d → ℝ, ‖m k ξ * contFourier F ξ‖ₑ ^ (2 : ℝ) := fun k ↦ by
    have hpl := eLpNorm_contFourierInv_two_eq (hprod_int k) (hprod_memLp k)
    have hcm_eq : contMult (m k) F = contFourierInv (fun ξ ↦ m k ξ * contFourier F ξ) := rfl
    rw [← hcm_eq,
      eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (hcm_cont k).aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (hprod_int k).aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat] at hpl
    have hsq := congrArg (fun z : ℝ≥0∞ ↦ z ^ (2 : ℝ)) hpl
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
  have hlhs : ∫⁻ x : Fin d → ℝ,
        ‖Real.sqrt (∑ k : Fin K, ‖contMult (m k) F x‖ ^ 2)‖ₑ ^ (2 : ℝ) =
      ∫⁻ ξ : Fin d → ℝ, (∑ k : Fin K, ‖m k ξ‖ₑ ^ (2 : ℝ)) * ‖contFourier F ξ‖ₑ ^ (2 : ℝ) := by
    have h1 : ∀ x : Fin d → ℝ,
        ‖Real.sqrt (∑ k : Fin K, ‖contMult (m k) F x‖ ^ 2)‖ₑ ^ (2 : ℝ) =
          ∑ k : Fin K, ‖contMult (m k) F x‖ₑ ^ (2 : ℝ) := fun x ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
        Real.rpow_two, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
    simp_rw [h1]
    rw [lintegral_finsetSum _ fun k _ ↦ (hcm_cont k).measurable.eNorm.pow_const 2]
    simp_rw [hterm_eq]
    rw [← lintegral_finsetSum
      (f := fun (k : Fin K) (ξ : Fin d → ℝ) ↦ ‖m k ξ * contFourier F ξ‖ₑ ^ (2 : ℝ))
      _ fun k _ ↦ ((hm_meas k).mul (continuous_contFourier hF_int).measurable).eNorm.pow_const 2]
    refine lintegral_congr fun ξ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have hsum_e : ∀ ξ : Fin d → ℝ, ∑ k : Fin K, ‖m k ξ‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal B := fun ξ ↦ by
    have heq : ∑ k : Fin K, ‖m k ξ‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∑ k : Fin K, ‖m k ξ‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
    rw [heq]; exact ENNReal.ofReal_le_ofReal (hm_sum ξ)
  have hm_sq : Measurable fun x : Fin d → ℝ ↦
      Real.sqrt (∑ k : Fin K, ‖contMult (m k) F x‖ ^ 2) :=
    Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun k _ ↦ (hcm_cont k).measurable.norm.pow_const 2)
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hm_sq.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat, hlhs,
    ← eLpNorm_contFourier_two_eq hF_int hF_Lp2,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
      (continuous_contFourier hF_int).aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat]
  calc (∫⁻ ξ : Fin d → ℝ, (∑ k : Fin K, ‖m k ξ‖ₑ ^ (2 : ℝ)) * ‖contFourier F ξ‖ₑ ^ (2 : ℝ)) ^
          (1 / (2 : ℝ))
      ≤ (∫⁻ ξ : Fin d → ℝ, ENNReal.ofReal B * ‖contFourier F ξ‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow
          (lintegral_mono fun ξ ↦ mul_le_mul_left (hsum_e ξ) _) (by positivity)
    _ = (ENNReal.ofReal B * ∫⁻ ξ : Fin d → ℝ, ‖contFourier F ξ‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        rw [lintegral_const_mul _ ((continuous_contFourier hF_int).measurable.eNorm.pow_const 2)]
    _ = ENNReal.ofReal (Real.sqrt B) *
          (∫⁻ ξ : Fin d → ℝ, ‖contFourier F ξ‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), Real.sqrt_eq_rpow,
          ← ENNReal.ofReal_rpow_of_nonneg (p := (1 / 2 : ℝ)) hB (by positivity)]

/-- Continuity of `contPolyMult d t`. -/
theorem continuous_contPolyMult (d : ℕ) (t : ℝ) : Continuous (contPolyMult d t) := by
  have heq : contPolyMult d t = fun ξ ↦ ∫ s in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I *
        ((∑ j : Fin d, (t * s) ^ (j.1 + 1) * ξ j : ℝ) : ℂ)) := by
    ext ξ; exact contPolyMult_apply d t ξ
  rw [heq]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  fun_prop

/-- Continuity of `anisoGaussMultZ d j`. -/
theorem continuous_anisoGaussMultZ (d : ℕ) (j : ℤ) : Continuous (anisoGaussMultZ d j) := by
  change Continuous fun ξ : Fin d → ℝ ↦
    (Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i j * ξ i) ^ 2) : ℂ)
  fun_prop

/-- Uniform $L^2$ dyadic difference square-function bound for all measurable $F \in L^2$. -/
theorem exists_dyadic_diff_sq_two_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ≥0, ∀ (K : ℕ) (F : (Fin d → ℝ) → ℂ), Measurable F → MemLp F 2 volume →
      eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) F x - anisoGaussAvg d k.1 F x‖ ^ 2)) 2 volume ≤
        (C : ℝ≥0∞) * eLpNorm F 2 volume := by
  obtain ⟨B, hB, hsum⟩ := exists_dyadic_diff_sq_sum_le hd
  let C : ℝ≥0 := ⟨Real.sqrt B, Real.sqrt_nonneg B⟩
  refine ⟨C, fun K F hF hFLp ↦ ?_⟩
  let S : ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℝ := fun g x ↦
    Real.sqrt (∑ k : Fin K, ‖contPolyAvg d ((2 : ℝ) ^ k.1) g x - anisoGaussAvg d k.1 g x‖ ^ 2)
  have hS_smooth : ∀ G : (Fin d → ℝ) → ℂ, Continuous G → Integrable G volume →
      Integrable (contFourier G) volume →
      eLpNorm (S G) 2 volume ≤ (C : ℝ≥0∞) * eLpNorm G 2 volume := fun G hGc hGi hGfi ↦ by
    let m : Fin K → (Fin d → ℝ) → ℂ := fun k ξ ↦
      contPolyMult d ((2 : ℝ) ^ (k.1 : ℤ)) ξ - anisoGaussMultZ d (k.1 : ℤ) ξ
    have hm_meas : ∀ k : Fin K, Measurable (m k) := fun k ↦
      ((continuous_contPolyMult d _).sub (continuous_anisoGaussMultZ d _)).measurable
    have hm_sum : ∀ ξ : Fin d → ℝ, ∑ k : Fin K, ‖m k ξ‖ ^ 2 ≤ B := fun ξ ↦ by
      dsimp only [m]
      rw [Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦ ‖contPolyMult d ((2 : ℝ) ^ (k : ℤ)) ξ - anisoGaussMultZ d (k : ℤ) ξ‖ ^ 2)]
      exact hsum K ξ
    have hcm_eq : ∀ (k : Fin K) (x : Fin d → ℝ),
        contMult (m k) G x = contPolyAvg d ((2 : ℝ) ^ k.1) G x - anisoGaussAvg d k.1 G x := by
      intro k x
      have h1 : contMult (contPolyMult d ((2 : ℝ) ^ k.1)) G x =
          contPolyAvg d ((2 : ℝ) ^ k.1) G x :=
        contMult_contPolyMult_eq_contPolyAvg ((2 : ℝ) ^ k.1) hGc hGi hGfi x
      have h2 : contMult (anisoGaussMultZ d (k.1 : ℤ)) G x = anisoGaussAvg d k.1 G x := by
        rw [anisoGaussAvg_eq_anisoGaussAvgZ]
        exact contMult_anisoGaussMultZ_eq_anisoGaussAvgZ (k.1 : ℤ) hGi x
      have hexp_c : Continuous fun ξ : Fin d → ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)) := by
        fun_prop
      have hexp_norm : ∀ ξ : Fin d → ℝ,
          ‖Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ))‖ = 1 :=
        fun ξ ↦ by
          rw [show (2 : ℂ) * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ) =
              ((2 : ℝ) : ℂ) * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ) by
                norm_num,
            norm_exp_pi_I_sum 2 x ξ]
      have hpm_int : Integrable (fun ξ ↦ contPolyMult d ((2 : ℝ) ^ k.1) ξ * contFourier G ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ))) volume :=
        hGfi.norm.mono'
          (((continuous_contPolyMult d _).aestronglyMeasurable.mul hGfi.aestronglyMeasurable).mul
            hexp_c.aestronglyMeasurable)
          (ae_of_all _ fun ξ ↦ by
            rw [norm_mul, norm_mul, hexp_norm ξ, mul_one]
            exact mul_le_of_le_one_left (norm_nonneg _) (norm_contPolyMult_le_one d _ ξ))
      have hgm_int : Integrable (fun ξ ↦ anisoGaussMultZ d (k.1 : ℤ) ξ * contFourier G ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ))) volume :=
        hGfi.norm.mono'
          (((continuous_anisoGaussMultZ d _).aestronglyMeasurable.mul hGfi.aestronglyMeasurable).mul
            hexp_c.aestronglyMeasurable)
          (ae_of_all _ fun ξ ↦ by
            rw [norm_mul, norm_mul, hexp_norm ξ, mul_one]
            refine mul_le_of_le_one_left (norm_nonneg _) ?_
            change ‖(Real.exp (-Real.pi *
              ∑ j : Fin d, (anisoScaleZ j (k.1 : ℤ) * ξ j) ^ 2) : ℂ)‖ ≤ 1
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
            have : 0 ≤ Real.pi * ∑ j : Fin d, (anisoScaleZ j (k.1 : ℤ) * ξ j) ^ 2 :=
              mul_nonneg Real.pi_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            linarith)
      rw [← h1, ← h2]
      change (∫ ξ : Fin d → ℝ,
          (contPolyMult d ((2 : ℝ) ^ (k.1 : ℤ)) ξ - anisoGaussMultZ d (k.1 : ℤ) ξ) *
            contFourier G ξ *
            Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ))) =
        (∫ ξ : Fin d → ℝ, contPolyMult d ((2 : ℝ) ^ k.1) ξ * contFourier G ξ *
            Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ))) -
        (∫ ξ : Fin d → ℝ, anisoGaussMultZ d (k.1 : ℤ) ξ * contFourier G ξ *
            Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)))
      refine (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)).trans (integral_sub hpm_int hgm_int)
      rw [zpow_natCast]; ring
    have hbd := eLpNorm_sq_contMult_two_le m hm_meas hB.le hm_sum hGc hGi hGfi
    have hCeq : ENNReal.ofReal (Real.sqrt B) = (C : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]; rfl
    rw [hCeq] at hbd
    simpa only [S, hcm_eq] using hbd
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hscale_ne : (ENNReal.ofReal (Real.sqrt B) + 2 * (K : ℝ≥0∞) + 1) ≠ 0 := by positivity
  have hscale_top : (ENNReal.ofReal (Real.sqrt B) + 2 * (K : ℝ≥0∞) + 1) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top K)⟩, ENNReal.one_ne_top⟩
  set ε : ℝ≥0∞ := (δ : ℝ≥0∞) / (ENNReal.ofReal (Real.sqrt B) + 2 * (K : ℝ≥0∞) + 1)
  have hε : ε ≠ 0 := by
    intro h0
    rcases ENNReal.div_eq_zero_iff.mp h0 with h | h
    · exact (ENNReal.coe_pos.mpr hδ).ne' h
    · exact hscale_top h
  obtain ⟨G, hGc, hGi, hGfi, hFG⟩ :=
    exists_smooth_fourier_approx (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top hFLp hε
  have hG_Lp : MemLp G 2 volume :=
    memLp_of_continuous_integrable_fourier hGc hGi hGfi (by norm_num)
  have hsub_Lp : MemLp (F - G) 2 volume := hFLp.sub hG_Lp
  have hS_tri : eLpNorm (S F) 2 volume ≤ eLpNorm (S (F - G)) 2 volume + eLpNorm (S G) 2 volume := by
    have hae : ∀ k : Fin K, ∀ᵐ x : Fin d → ℝ,
        contPolyAvg d ((2 : ℝ) ^ k.1) F x - anisoGaussAvg d k.1 F x =
          (contPolyAvg d ((2 : ℝ) ^ k.1) (F - G) x - anisoGaussAvg d k.1 (F - G) x) +
          (contPolyAvg d ((2 : ℝ) ^ k.1) G x - anisoGaussAvg d k.1 G x) := fun k ↦ by
      have h1 := contPolyAvg_add_ae d ((2 : ℝ) ^ k.1) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        ENNReal.ofNat_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2) ENNReal.ofNat_ne_top
        (hF.sub hGc.measurable) hGc.measurable hsub_Lp hG_Lp
      have h2 := anisoGaussAvgZ_add_ae_of_memLp d (k.1 : ℤ) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        ENNReal.ofNat_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2) ENNReal.ofNat_ne_top
        (hF.sub hGc.measurable) hGc.measurable hsub_Lp hG_Lp
      have heq : (F - G) + G = F := by ext x; simp
      filter_upwards [h1, h2] with x hx1 hx2
      rw [heq] at hx1 hx2
      simp only [anisoGaussAvg_eq_anisoGaussAvgZ]
      rw [hx1, hx2]; simp only [Pi.add_apply]; ring
    have hae_all : ∀ᵐ x : Fin d → ℝ, S F x =
        Real.sqrt (∑ k : Fin K,
          ‖(contPolyAvg d ((2 : ℝ) ^ k.1) (F - G) x - anisoGaussAvg d k.1 (F - G) x) +
           (contPolyAvg d ((2 : ℝ) ^ k.1) G x - anisoGaussAvg d k.1 G x)‖ ^ 2) := by
      filter_upwards [ae_all_iff.mpr hae] with x hx
      dsimp only [S]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hx k]
    rw [eLpNorm_congr_ae hae_all]
    exact eLpNorm_sq_add_le (by norm_num)
      (fun k ↦ (measurable_contPolyAvg d _ (hF.sub hGc.measurable)).sub
        (measurable_anisoGaussAvg d k.1 (hF.sub hGc.measurable)))
      (fun k ↦ (measurable_contPolyAvg d _ hGc.measurable).sub
        (measurable_anisoGaussAvg d k.1 hGc.measurable))
  have hS_err : eLpNorm (S (F - G)) 2 volume ≤ 2 * (K : ℝ≥0∞) * eLpNorm (F - G) 2 volume := by
    have hS_m : Measurable (S (F - G)) := Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun k _ ↦
        ((measurable_contPolyAvg d _ (hF.sub hGc.measurable)).sub
          (measurable_anisoGaussAvg d k.1 (hF.sub hGc.measurable))).norm.pow_const 2)
    have hpt : ∀ x : Fin d → ℝ, ‖S (F - G) x‖ₑ ≤
        ‖∑ k : Fin K, ‖contPolyAvg d ((2 : ℝ) ^ k.1) (F - G) x -
          anisoGaussAvg d k.1 (F - G) x‖‖ₑ := fun x ↦ by
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc S (F - G) x
          ≤ Real.sqrt ((∑ k : Fin K,
              ‖contPolyAvg d ((2 : ℝ) ^ k.1) (F - G) x - anisoGaussAvg d k.1 (F - G) x‖) ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _)
        _ = _ := Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hsum_le : ∀ s : Finset (Fin K),
        eLpNorm (fun x ↦ ∑ k ∈ s, ‖contPolyAvg d ((2 : ℝ) ^ k.1) (F - G) x -
            anisoGaussAvg d k.1 (F - G) x‖) 2 volume ≤
          (s.card : ℝ≥0∞) * (2 * eLpNorm (F - G) 2 volume) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        simp only [Finset.sum_insert has, Finset.card_insert_of_notMem has, Nat.cast_add,
          Nat.cast_one, add_mul, one_mul]
        have h1 : eLpNorm (fun x ↦ ‖contPolyAvg d ((2 : ℝ) ^ a.1) (F - G) x -
              anisoGaussAvg d a.1 (F - G) x‖) 2 volume ≤ 2 * eLpNorm (F - G) 2 volume := by
          rw [eLpNorm_norm]
          · calc eLpNorm (contPolyAvg d ((2 : ℝ) ^ a.1) (F - G) -
                  anisoGaussAvg d a.1 (F - G)) 2 volume
                ≤ eLpNorm (contPolyAvg d ((2 : ℝ) ^ a.1) (F - G)) 2 volume +
                    eLpNorm (anisoGaussAvg d a.1 (F - G)) 2 volume :=
                  eLpNorm_sub_le (by norm_num)
              _ ≤ eLpNorm (F - G) 2 volume + eLpNorm (F - G) 2 volume := by
                  refine add_le_add (eLpNorm_contPolyAvg_le d _ (by norm_num) ENNReal.ofNat_ne_top
                    (hF.sub hGc.measurable)) ?_
                  have hga : anisoGaussAvg d a.1 (F - G) = anisoGaussAvgZ d (a.1 : ℤ) (F - G) :=
                    funext fun x ↦ anisoGaussAvg_eq_anisoGaussAvgZ d a.1 (F - G) x
                  rw [hga]
                  exact eLpNorm_anisoGaussAvgZ_le d (a.1 : ℤ) (by norm_num) ENNReal.ofNat_ne_top
                    (hF.sub hGc.measurable)
              _ = 2 * eLpNorm (F - G) 2 volume := (two_mul _).symm
          · exact ((measurable_contPolyAvg d _ (hF.sub hGc.measurable)).sub
              (measurable_anisoGaussAvg d a.1 (hF.sub hGc.measurable))).aestronglyMeasurable
        calc eLpNorm (fun x ↦ ‖contPolyAvg d ((2 : ℝ) ^ a.1) (F - G) x -
                anisoGaussAvg d a.1 (F - G) x‖ + ∑ k ∈ s,
                ‖contPolyAvg d ((2 : ℝ) ^ k.1) (F - G) x -
                  anisoGaussAvg d k.1 (F - G) x‖) 2 volume
            ≤ eLpNorm (fun x ↦ ‖contPolyAvg d ((2 : ℝ) ^ a.1) (F - G) x -
                anisoGaussAvg d a.1 (F - G) x‖) 2 volume +
              eLpNorm (fun x ↦ ∑ k ∈ s, ‖contPolyAvg d ((2 : ℝ) ^ k.1) (F - G) x -
                anisoGaussAvg d k.1 (F - G) x‖) 2 volume :=
              eLpNorm_add_le
                (f := fun x ↦ ‖contPolyAvg d ((2 : ℝ) ^ a.1) (F - G) x -
                  anisoGaussAvg d a.1 (F - G) x‖)
                (g := fun x ↦ ∑ k ∈ s, ‖contPolyAvg d ((2 : ℝ) ^ k.1) (F - G) x -
                  anisoGaussAvg d k.1 (F - G) x‖) (by norm_num)
          _ ≤ 2 * eLpNorm (F - G) 2 volume +
                (s.card : ℝ≥0∞) * (2 * eLpNorm (F - G) 2 volume) := add_le_add h1 ih
          _ = (s.card : ℝ≥0∞) * (2 * eLpNorm (F - G) 2 volume) +
                2 * eLpNorm (F - G) 2 volume := add_comm _ _
    calc eLpNorm (S (F - G)) 2 volume
        ≤ eLpNorm (fun x ↦ ∑ k : Fin K, ‖contPolyAvg d ((2 : ℝ) ^ k.1) (F - G) x -
            anisoGaussAvg d k.1 (F - G) x‖) 2 volume :=
          eLpNorm_mono_eNorm hS_m.aestronglyMeasurable hpt
      _ ≤ (K : ℝ≥0∞) * (2 * eLpNorm (F - G) 2 volume) := by simpa using hsum_le Finset.univ
      _ = 2 * (K : ℝ≥0∞) * eLpNorm (F - G) 2 volume := by ring
  have hG_le : eLpNorm G 2 volume ≤ eLpNorm F 2 volume + eLpNorm (F - G) 2 volume := by
    have heq : G = F + (G - F) := by ext x; simp
    have hneg : eLpNorm (G - F) 2 volume = eLpNorm (F - G) 2 volume := by
      have : G - F = -(F - G) := by ext x; simp
      rw [this, eLpNorm_neg]
    calc eLpNorm G 2 volume = eLpNorm (F + (G - F)) 2 volume := by conv_lhs => rw [heq]
      _ ≤ eLpNorm F 2 volume + eLpNorm (G - F) 2 volume := eLpNorm_add_le (by norm_num)
      _ = eLpNorm F 2 volume + eLpNorm (F - G) 2 volume := by rw [hneg]
  have hmul_eps : (ENNReal.ofReal (Real.sqrt B) + 2 * (K : ℝ≥0∞)) * ε ≤ (δ : ℝ≥0∞) := by
    calc (ENNReal.ofReal (Real.sqrt B) + 2 * (K : ℝ≥0∞)) * ε
        ≤ (ENNReal.ofReal (Real.sqrt B) + 2 * (K : ℝ≥0∞) + 1) * ε :=
          mul_le_mul_left le_self_add _
      _ = (δ : ℝ≥0∞) := ENNReal.mul_div_cancel hscale_ne hscale_top
  calc eLpNorm (S F) 2 volume
      ≤ 2 * (K : ℝ≥0∞) * eLpNorm (F - G) 2 volume + (C : ℝ≥0∞) * eLpNorm G 2 volume :=
        hS_tri.trans (add_le_add hS_err (hS_smooth G hGc hGi hGfi))
    _ ≤ 2 * (K : ℝ≥0∞) * ε + (C : ℝ≥0∞) * (eLpNorm F 2 volume + ε) :=
        add_le_add (mul_le_mul_right hFG _)
          (mul_le_mul_right (hG_le.trans (add_le_add_right hFG _)) _)
    _ = (C : ℝ≥0∞) * eLpNorm F 2 volume +
          (ENNReal.ofReal (Real.sqrt B) + 2 * (K : ℝ≥0∞)) * ε := by
        have hCeq : (C : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt B) := by
          rw [← ENNReal.ofReal_coe_nnreal]; rfl
        rw [mul_add, hCeq]; ring
    _ ≤ (C : ℝ≥0∞) * eLpNorm F 2 volume + (δ : ℝ≥0∞) := add_le_add_right hmul_eps _

/-- Deduce the $L^p$ maximal bound for `contPolyMaximal d` from the $L^p$ dyadic difference
square-function bound and the $L^p$ Gaussian maximal bound. -/
theorem eLpNorm_contPolyMaximal_le_of_diff_sq {d : ℕ} {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤)
    {Cdiff Cg : ℝ≥0}
    (hdiff : ∀ (K : ℕ) (F : (Fin d → ℝ) → ℂ), Measurable F → MemLp F p volume →
      eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) F x - anisoGaussAvg d k.1 F x‖ ^ 2)) p volume ≤
        (Cdiff : ℝ≥0∞) * eLpNorm F p volume)
    (hgauss : ∀ w : (Fin d → ℝ) → ℝ≥0∞, Measurable w →
      eLpNorm (anisoGaussMaximal d w) p volume ≤ (Cg : ℝ≥0∞) * eLpNorm w p volume)
    {w : (Fin d → ℝ) → ℝ≥0∞} (hw : Measurable w) :
    eLpNorm (contPolyMaximal d w) p volume ≤
      ((Cdiff + Cg + 1 : ℝ≥0) : ℝ≥0∞) * eLpNorm w p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hCpos : ((Cdiff + Cg + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by positivity
  rcases eq_or_ne (eLpNorm w p volume) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top hCpos]; exact le_top
  have hw_int : ∫⁻ x : Fin d → ℝ, w x ^ p.toReal < ⊤ := by
    rw [eLpNorm_eq_eLpNorm' hp0 hpt hw.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm] at hfin
    have hlt : (∫⁻ x : Fin d → ℝ, w x ^ p.toReal) ^ (1 / p.toReal) < ⊤ := by
      simpa only [eNorm_eq_self] using lt_top_iff_ne_top.mpr hfin
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hpr0)).mp hlt
  have hw_ae_fin : ∀ᵐ x : Fin d → ℝ, w x < ⊤ := by
    have hae := ae_lt_top (hw.pow_const p.toReal) hw_int.ne
    filter_upwards [hae] with x hx
    by_contra h
    have htop : w x = ⊤ := top_le_iff.mp (not_lt.mp h)
    rw [htop, ENNReal.top_rpow_of_pos hpr0] at hx
    exact lt_irrefl _ hx
  let F : (Fin d → ℝ) → ℂ := fun x ↦ ((w x).toReal : ℂ)
  have hF_m : Measurable F := Complex.continuous_ofReal.measurable.comp hw.ennreal_toReal
  have hF_enorm_le : ∀ x : Fin d → ℝ, ‖F x‖ₑ ≤ w x := fun x ↦ by
    dsimp only [F]; rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hF_norm_le : eLpNorm F p volume ≤ eLpNorm w p volume :=
    eLpNorm_mono_eNorm hF_m.aestronglyMeasurable fun x ↦ by simpa using hF_enorm_le x
  have hF_Lp : MemLp F p volume :=
    memLp_iff.mpr (lt_of_le_of_lt hF_norm_le (lt_top_iff_ne_top.mpr hfin))
  have havg_eq : ∀ k : ℕ, ∀ᵐ x : Fin d → ℝ,
      ∫⁻ s : ℝ in Ioc 0 1, w (fun j ↦ x j + ((2 : ℝ) ^ k * s) ^ (j.1 + 1)) =
        ‖contPolyAvg d ((2 : ℝ) ^ k) F x‖ₑ := fun k ↦ by
    have hshift_ae : ∀ᵐ x : Fin d → ℝ, ∀ᵐ s : ℝ ∂(volume.restrict (Ioc 0 1)),
        w (fun j ↦ x j + ((2 : ℝ) ^ k * s) ^ (j.1 + 1)) < ⊤ := by
      let S : Set ((Fin d → ℝ) × ℝ) :=
        {p | w (fun j ↦ p.1 j + ((2 : ℝ) ^ k * p.2) ^ (j.1 + 1)) = ⊤}
      have hm_set : MeasurableSet S := by
        have hm : Measurable fun p : (Fin d → ℝ) × ℝ ↦
            w (fun j ↦ p.1 j + ((2 : ℝ) ^ k * p.2) ^ (j.1 + 1)) :=
          hw.comp (measurable_pi_iff.mpr fun j ↦
            ((measurable_pi_apply j).comp measurable_fst).add
              ((measurable_const.mul measurable_snd).pow_const (j.1 + 1)))
        exact measurableSet_eq_fun hm measurable_const
      have hzero : ∫⁻ x : Fin d → ℝ, ∫⁻ s : ℝ in Ioc 0 1,
          S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, s) = 0 := by
        have hunc : AEMeasurable
            (Function.uncurry fun x s ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, s))
            (volume.prod (volume.restrict (Ioc 0 1))) :=
          (measurable_const.indicator hm_set).aemeasurable
        rw [lintegral_lintegral_swap hunc]
        refine (lintegral_eq_zero_iff (Measurable.lintegral_prod_left'
          (measurable_const.indicator hm_set))).mpr (ae_of_all _ fun s ↦ ?_)
        have htr := lintegral_add_right_eq_self (μ := volume)
          (fun u : Fin d → ℝ ↦ ({u | w u = ⊤}).indicator (fun _ ↦ (1 : ℝ≥0∞)) u)
          (fun j : Fin d ↦ ((2 : ℝ) ^ k * s) ^ (j.1 + 1))
        calc ∫⁻ x : Fin d → ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, s)
            = ∫⁻ x : Fin d → ℝ, ({u | w u = ⊤}).indicator (fun _ ↦ (1 : ℝ≥0∞))
                (x + fun j : Fin d ↦ ((2 : ℝ) ^ k * s) ^ (j.1 + 1)) := by
              refine lintegral_congr fun x ↦ ?_; rfl
          _ = ∫⁻ u : Fin d → ℝ, ({u | w u = ⊤}).indicator (fun _ ↦ (1 : ℝ≥0∞)) u := htr
          _ = 0 := by
              rw [lintegral_eq_zero_iff (measurable_const.indicator
                (measurableSet_eq_fun hw measurable_const))]
              filter_upwards [hw_ae_fin] with u hu
              have hnot : u ∉ {u | w u = ⊤} := ne_of_lt hu
              simp [Set.indicator_of_notMem hnot]
      have hzero_ae := (lintegral_eq_zero_iff (Measurable.lintegral_prod_right'
        (measurable_const.indicator hm_set))).mp hzero
      filter_upwards [hzero_ae] with x hx
      have hinner := (lintegral_eq_zero_iff ((measurable_const.indicator hm_set).comp
        (measurable_const.prodMk measurable_id))).mp hx
      filter_upwards [hinner] with s hs
      by_contra hnot
      have heq : (x, s) ∈ S := top_le_iff.mp (not_lt.mp hnot)
      simp [Set.indicator_of_mem heq] at hs
    have hint_ae := integrable_polyShift_ae d ((2 : ℝ) ^ k) hp.le hpt hF_m hF_Lp
    filter_upwards [hshift_ae, hint_ae] with x hx_fin hx_int
    have hint_re : IntegrableOn
        (fun s : ℝ ↦ (w (fun j ↦ x j + ((2 : ℝ) ^ k * s) ^ (j.1 + 1))).toReal)
        (Ioc 0 1) volume := by
      have hm_re : Measurable fun s : ℝ ↦
          (w (fun j ↦ x j + ((2 : ℝ) ^ k * s) ^ (j.1 + 1))).toReal :=
        hw.ennreal_toReal.comp (measurable_pi_iff.mpr fun j ↦
          measurable_const.add ((measurable_const.mul measurable_id).pow_const (j.1 + 1)))
      refine hx_int.norm.mono' hm_re.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
      simp [F, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hcpa : contPolyAvg d ((2 : ℝ) ^ k) F x =
        ((∫ s : ℝ in Ioc 0 1,
          (w (fun j ↦ x j + ((2 : ℝ) ^ k * s) ^ (j.1 + 1))).toReal : ℝ) : ℂ) := by
      rw [contPolyAvg_apply, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact integral_ofReal
    rw [hcpa, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg),
      ofReal_integral_eq_lintegral_ofReal hint_re (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    refine lintegral_congr_ae ?_
    filter_upwards [hx_fin] with s hs
    exact (ENNReal.ofReal_toReal hs.ne).symm
  let MK : ℕ → (Fin d → ℝ) → ℝ≥0∞ := fun K x ↦
    ⨆ k : Fin K, ∫⁻ s : ℝ in Ioc 0 1, w (fun j ↦ x j + ((2 : ℝ) ^ k.1 * s) ^ (j.1 + 1))
  have hMK_m : ∀ K, Measurable (MK K) := fun K ↦
    Measurable.iSup fun k ↦ by
      have hm : Measurable fun p : (Fin d → ℝ) × ℝ ↦
          w (fun j ↦ p.1 j + ((2 : ℝ) ^ k.1 * p.2) ^ (j.1 + 1)) :=
        hw.comp (measurable_pi_iff.mpr fun j ↦
          ((measurable_pi_apply j).comp measurable_fst).add
            ((measurable_const.mul measurable_snd).pow_const (j.1 + 1)))
      exact Measurable.lintegral_prod_right' hm
  have hMK_le : ∀ K, eLpNorm (MK K) p volume ≤
      ((Cdiff + Cg : ℝ≥0) : ℝ≥0∞) * eLpNorm w p volume := fun K ↦ by
    let S : (Fin d → ℝ) → ℝ := fun x ↦ Real.sqrt (∑ k : Fin K,
      ‖contPolyAvg d ((2 : ℝ) ^ k.1) F x - anisoGaussAvg d k.1 F x‖ ^ 2)
    have hS_m : Measurable S := Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun k _ ↦ ((measurable_contPolyAvg d _ hF_m).sub
        (measurable_anisoGaussAvg d k.1 hF_m)).norm.pow_const 2)
    have hae_K : MK K ≤ᵐ[volume] fun x ↦ ENNReal.ofReal (S x) + anisoGaussMaximal d w x := by
      filter_upwards [ae_all_iff.mpr havg_eq] with x hx
      refine iSup_le fun k ↦ ?_
      rw [hx k.1]
      have htri : ‖contPolyAvg d ((2 : ℝ) ^ k.1) F x‖ₑ ≤
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) F x - anisoGaussAvg d k.1 F x‖ₑ +
            ‖anisoGaussAvg d k.1 F x‖ₑ := by
        simpa [sub_add_cancel] using eNorm_add_le
          (contPolyAvg d ((2 : ℝ) ^ k.1) F x - anisoGaussAvg d k.1 F x)
          (anisoGaussAvg d k.1 F x)
      have h1 : ‖contPolyAvg d ((2 : ℝ) ^ k.1) F x - anisoGaussAvg d k.1 F x‖ₑ ≤
          ENNReal.ofReal (S x) := by
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖contPolyAvg d ((2 : ℝ) ^ k.1) F x - anisoGaussAvg d k.1 F x‖
            = Real.sqrt (‖contPolyAvg d ((2 : ℝ) ^ k.1) F x - anisoGaussAvg d k.1 F x‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ S x := Real.sqrt_le_sqrt (Finset.single_le_sum
              (f := fun j : Fin K ↦
                ‖contPolyAvg d ((2 : ℝ) ^ j.1) F x - anisoGaussAvg d j.1 F x‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k))
      have h2 : ‖anisoGaussAvg d k.1 F x‖ₑ ≤ anisoGaussMaximal d w x := by
        rw [anisoGaussMaximal_apply]
        refine le_iSup_of_le k.1 ?_
        rw [anisoGaussAvg_eq_anisoGaussAvgZ]
        calc ‖∫ y : Fin d → ℝ, (anisoGaussKernelZ d (k.1 : ℤ) y : ℂ) * F (x + y)‖ₑ
            ≤ ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernelZ d (k.1 : ℤ) y : ℂ) * F (x + y)‖ₑ :=
              eNorm_integral_le_lintegral_eNorm _
          _ ≤ ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (anisoGaussKernel d k.1 y) * w (x + y) := by
              refine lintegral_mono fun y ↦ ?_
              rw [eNorm_mul, ← ofReal_norm, Complex.norm_real,
                Real.norm_of_nonneg (anisoGaussKernelZ_nonneg d (k.1 : ℤ) y),
                anisoGaussKernel_eq_anisoGaussKernelZ]
              exact mul_le_mul_right (hF_enorm_le (x + y)) _
      exact htri.trans (add_le_add h1 h2)
    have hS_norm : eLpNorm (fun x ↦ ENNReal.ofReal (S x)) p volume = eLpNorm S p volume := by
      rw [eLpNorm_eq_eLpNorm' hp0 hpt hS_m.ennreal_ofReal.aestronglyMeasurable,
        eLpNorm_eq_eLpNorm' hp0 hpt hS_m.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
      congr 1; refine lintegral_congr fun x ↦ ?_
      rw [eNorm_eq_self, ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc eLpNorm (MK K) p volume
        ≤ eLpNorm (fun x ↦ ENNReal.ofReal (S x) + anisoGaussMaximal d w x) p volume :=
          eLpNorm_mono_eNorm_ae (hMK_m K).aestronglyMeasurable (by
            filter_upwards [hae_K] with x hx; simpa only [eNorm_eq_self] using hx)
      _ ≤ eLpNorm (fun x ↦ ENNReal.ofReal (S x)) p volume +
            eLpNorm (anisoGaussMaximal d w) p volume :=
          eLpNorm_add_le (f := fun x ↦ ENNReal.ofReal (S x)) (g := anisoGaussMaximal d w) hp.le
      _ ≤ (Cdiff : ℝ≥0∞) * eLpNorm F p volume + (Cg : ℝ≥0∞) * eLpNorm w p volume := by
          rw [hS_norm]; exact add_le_add (hdiff K F hF_m hF_Lp) (hgauss w hw)
      _ ≤ (Cdiff : ℝ≥0∞) * eLpNorm w p volume + (Cg : ℝ≥0∞) * eLpNorm w p volume :=
          add_le_add_left (mul_le_mul_right hF_norm_le _) _
      _ = ((Cdiff + Cg : ℝ≥0) : ℝ≥0∞) * eLpNorm w p volume := by push_cast; ring
  have hmono : Monotone MK := fun K₁ K₂ hK x ↦
    iSup_le fun k ↦ le_iSup_of_le ⟨k.1, lt_of_lt_of_le k.2 hK⟩ le_rfl
  have hsup : ∀ x : Fin d → ℝ, contPolyMaximal d w x = ⨆ K : ℕ, MK K x := fun x ↦ by
    rw [contPolyMaximal_apply]
    refine le_antisymm (iSup_le fun k ↦ le_iSup_of_le (k + 1)
      (le_iSup_of_le ⟨k, Nat.lt_succ_self k⟩ le_rfl))
      (iSup_le fun K ↦ iSup_le fun k ↦ le_iSup_of_le k.1 le_rfl)
  have hlint : ∫⁻ x : Fin d → ℝ, contPolyMaximal d w x ^ p.toReal =
      ⨆ K : ℕ, ∫⁻ x : Fin d → ℝ, MK K x ^ p.toReal := by
    have hpow_sup : ∀ x : Fin d → ℝ, contPolyMaximal d w x ^ p.toReal =
        ⨆ K : ℕ, MK K x ^ p.toReal := fun x ↦ by
      rw [hsup x, ENNReal.iSup_rpow_of_pos hpr0]
    simp_rw [hpow_sup]
    exact lintegral_iSup (fun K ↦ (hMK_m K).pow_const p.toReal)
      (fun K₁ K₂ hK x ↦ ENNReal.rpow_le_rpow (hmono hK x) hpr0.le)
  have hres : eLpNorm (contPolyMaximal d w) p volume ≤
      ((Cdiff + Cg : ℝ≥0) : ℝ≥0∞) * eLpNorm w p volume := by
    rw [eLpNorm_eq_eLpNorm' hp0 hpt (measurable_contPolyMaximal d hw).aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    simp_rw [eNorm_eq_self]
    rw [hlint, ENNReal.iSup_rpow_of_pos (one_div_pos.mpr hpr0)]
    refine iSup_le fun K ↦ ?_
    have hk := hMK_le K
    rw [eLpNorm_eq_eLpNorm' hp0 hpt (hMK_m K).aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm] at hk
    simpa only [eNorm_eq_self] using hk
  refine hres.trans (mul_le_mul_left ?_ _)
  exact_mod_cast le_self_add (a := Cdiff + Cg) (b := (1 : ℝ≥0))

/-- $L^p$ maximal bound for `contPolyMaximal d` for all $2 \le p < \infty$. -/
theorem exists_contPolyMaximal_ge_two {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ≥0, ∀ w : (Fin d → ℝ) → ℝ≥0∞, Measurable w →
      eLpNorm (contPolyMaximal d w) (ENNReal.ofReal p) volume ≤
        (C : ℝ≥0∞) * eLpNorm w (ENNReal.ofReal p) volume := by
  obtain ⟨Cdiff, hdiff⟩ := exists_dyadic_diff_sq_two_le hd
  obtain ⟨Cg, hgauss⟩ := exists_anisoGaussMaximal_le (d := d)
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top
  have htwo : ∀ w : (Fin d → ℝ) → ℝ≥0∞, Measurable w →
      eLpNorm (contPolyMaximal d w) 2 volume ≤
        ((Cdiff + Cg + 1 : ℝ≥0) : ℝ≥0∞) * eLpNorm w 2 volume := fun w hw ↦
    eLpNorm_contPolyMaximal_le_of_diff_sq (by norm_num) ENNReal.ofNat_ne_top hdiff hgauss hw
  rcases eq_or_lt_of_le hp with rfl | hgt
  · exact ⟨Cdiff + Cg + 1, by simpa using htwo⟩
  · set M₂ : ℝ := ((Cdiff + Cg + 1 : ℝ≥0) : ℝ)
    have hM₂_pos : 0 < M₂ := by dsimp only [M₂]; positivity
    set Kp : ℝ := ((p / 2) * (1 / 4 : ℝ) ^ (1 - p / 2) / (p / 2 - 1) * (4 * M₂ ^ 2)) ^ (1 / p)
    have hKp_nn : 0 ≤ Kp := by
      dsimp only [Kp]
      have h1 : 0 < p / 2 - 1 := by linarith
      positivity
    let C : ℝ≥0 := ⟨Kp, hKp_nn⟩
    refine ⟨C, fun w hw ↦ ?_⟩
    have hadd : ∀ w₁ w₂ : (Fin d → ℝ) → ℝ≥0∞, Measurable w₁ → Measurable w₂ →
        contPolyMaximal d (w₁ + w₂) ≤ᵐ[volume] contPolyMaximal d w₁ + contPolyMaximal d w₂ := by
      intro w₁ w₂ hw₁ hw₂
      refine ae_of_all _ fun x ↦ ?_
      rw [Pi.add_apply, contPolyMaximal_apply, contPolyMaximal_apply, contPolyMaximal_apply]
      refine iSup_le fun k ↦ ?_
      have hm1 : Measurable fun s : ℝ ↦ w₁ (fun j ↦ x j + ((2 : ℝ) ^ k * s) ^ (j.1 + 1)) :=
        hw₁.comp (measurable_pi_iff.mpr fun j ↦
          measurable_const.add ((measurable_const.mul measurable_id).pow_const (j.1 + 1)))
      calc ∫⁻ s : ℝ in Ioc 0 1, (w₁ + w₂) (fun j ↦ x j + ((2 : ℝ) ^ k * s) ^ (j.1 + 1))
          = (∫⁻ s : ℝ in Ioc 0 1, w₁ (fun j ↦ x j + ((2 : ℝ) ^ k * s) ^ (j.1 + 1))) +
            (∫⁻ s : ℝ in Ioc 0 1, w₂ (fun j ↦ x j + ((2 : ℝ) ^ k * s) ^ (j.1 + 1))) :=
            lintegral_add_left hm1 _
        _ ≤ (⨆ j : ℕ, ∫⁻ s : ℝ in Ioc 0 1, w₁ (fun i ↦ x i + ((2 : ℝ) ^ j * s) ^ (i.1 + 1))) +
            (⨆ j : ℕ, ∫⁻ s : ℝ in Ioc 0 1, w₂ (fun i ↦ x i + ((2 : ℝ) ^ j * s) ^ (i.1 + 1))) :=
            add_le_add
              (le_iSup (fun j : ℕ ↦
                ∫⁻ s : ℝ in Ioc 0 1, w₁ (fun i ↦ x i + ((2 : ℝ) ^ j * s) ^ (i.1 + 1))) k)
              (le_iSup (fun j : ℕ ↦
                ∫⁻ s : ℝ in Ioc 0 1, w₂ (fun i ↦ x i + ((2 : ℝ) ^ j * s) ^ (i.1 + 1))) k)
    have htop : ∀ u : (Fin d → ℝ) → ℝ≥0∞, Measurable u → ∀ c : ℝ≥0∞, (∀ x, u x ≤ c) →
        ∀ x, contPolyMaximal d u x ≤ c := fun u _ c hc x ↦ by
      rw [contPolyMaximal_apply]
      refine iSup_le fun k ↦ ?_
      calc ∫⁻ s : ℝ in Ioc 0 1, u (fun j ↦ x j + ((2 : ℝ) ^ k * s) ^ (j.1 + 1))
          ≤ ∫⁻ _ : ℝ in Ioc 0 1, c := lintegral_mono fun _ ↦ hc _
        _ = c := by simp [Real.volume_Ioc]
    have hstrong₂ : ∀ u : (Fin d → ℝ) → ℝ≥0∞, Measurable u →
        eLpNorm (contPolyMaximal d u) 2 volume ≤ ENNReal.ofReal M₂ * eLpNorm u 2 volume :=
      fun u hu ↦ by simpa only [M₂, ENNReal.ofReal_coe_nnreal] using htwo u hu
    have hbd := eLpNorm_le_interp_two_top hgt hM₂_pos (contPolyMaximal d)
      (fun u hu ↦ measurable_contPolyMaximal d hu) hadd hstrong₂ htop hw
    have hKeq : ENNReal.ofReal Kp = (C : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]; rfl
    rwa [hKeq] at hbd

end

end MeasureTheory.ContPolyCurve
