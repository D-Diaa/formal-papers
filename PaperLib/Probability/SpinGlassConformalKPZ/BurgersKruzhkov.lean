module

public import PaperLib.Probability.SpinGlassConformalKPZ.BurgersEntropy

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Monotone

/-!
# Kruzhkov Entropy Existence for 1D Concave Burgers

Proves `isKruzhkovEntropySolution_burgersHopfLaxDensity`: for every measurable initial density
$\rho_0 : \mathbb{R} \to [0, 1]$, `burgersHopfLaxDensity ρ₀` is a Kruzhkov entropy weak solution
of $\partial_t \rho + \partial_u(\rho(1 - \rho)) = 0$.

1. Exact Kruzhkov entropy-flux identities, smooth convex approximations
   $\eta_\delta(r) = \sqrt{(r - k)^2 + \delta^2} - \delta$, and test-function derivative helpers.
2. Reusable box Fubini, dominated-convergence, and full-to-box integral identities.
3. Viscous Kruzhkov entropy inequality for continuous $\rho_0$, sending $\delta \downarrow 0$,
   $t_0 \downarrow 0$, and $\nu \downarrow 0$.
4. Smooth mollification $\rho_0^{(n)} = \omega_n * \rho_0 \to \rho_0$ a.e., upgrading to general
   measurable $\rho_0 : \mathbb{R} \to [0, 1]$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Convolution

namespace ProbabilityTheory

/-! ### 1. Kruzhkov Entropy Flux, Smooth Approximations, and Test-Function Derivatives -/

section SmoothEntropyAndBox

lemma kruzhkovEntropyFlux_eq_abs_mul (k r : ℝ) :
    kruzhkovEntropyFlux k r = |r - k| * (1 - r - k) := by
  rw [kruzhkovEntropyFlux_def, tasepFlux_def, tasepFlux_def]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
  · rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]; ring

lemma continuous_kruzhkovEntropyFlux (k : ℝ) : Continuous (kruzhkovEntropyFlux k) := by
  have heq : kruzhkovEntropyFlux k = fun r ↦ |r - k| * (1 - r - k) :=
    funext (kruzhkovEntropyFlux_eq_abs_mul k)
  rw [heq]; fun_prop

lemma abs_kruzhkovEntropyFlux_le_abs {k r : ℝ} (hk : k ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) 1) : |kruzhkovEntropyFlux k r| ≤ |r - k| := by
  rw [kruzhkovEntropyFlux_eq_abs_mul, abs_mul, abs_abs]
  have h1 : |1 - r - k| ≤ 1 := abs_le.mpr
    ⟨by linarith [hk.2, hr.2], by linarith [hk.1, hr.1]⟩
  exact mul_le_of_le_one_right (abs_nonneg _) h1

lemma abs_kruzhkovEntropyFlux_le_one {k r : ℝ} (hk : k ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) 1) : |kruzhkovEntropyFlux k r| ≤ 1 :=
  (abs_kruzhkovEntropyFlux_le_abs hk hr).trans
    (abs_le.mpr ⟨by linarith [hk.2, hr.1], by linarith [hk.1, hr.2]⟩)

private noncomputable def smoothEta (δ k r : ℝ) : ℝ :=
  Real.sqrt ((r - k) ^ 2 + δ ^ 2) - δ

private noncomputable def smoothEtaDeriv (δ k r : ℝ) : ℝ :=
  (r - k) / Real.sqrt ((r - k) ^ 2 + δ ^ 2)

private noncomputable def smoothQ (δ k r : ℝ) : ℝ :=
  ∫ s in k..r, smoothEtaDeriv δ k s * (1 - 2 * s)

private lemma hasDerivAt_sq_add_const (δ k r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s - k) ^ 2 + δ ^ 2) (2 * (r - k)) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - k) ^ 2) (2 * (r - k)) r := by
    have h0 := (hasDerivAt_pow 2 (r - k)).comp r ((hasDerivAt_id r).sub_const k)
    exact h0.congr_deriv (by ring)
  exact h1.add_const (δ ^ 2)

private lemma hasDerivAt_smoothEta {δ : ℝ} (hδ : 0 < δ) (k r : ℝ) :
    HasDerivAt (smoothEta δ k) (smoothEtaDeriv δ k r) r := by
  have hpos : 0 < (r - k) ^ 2 + δ ^ 2 := by positivity
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt ((s - k) ^ 2 + δ ^ 2))
      (1 / (2 * Real.sqrt ((r - k) ^ 2 + δ ^ 2)) * (2 * (r - k))) r :=
    (Real.hasDerivAt_sqrt hpos.ne').comp r (hasDerivAt_sq_add_const δ k r)
  exact (hsqrt.sub_const δ).congr_deriv (by
    dsimp only [smoothEtaDeriv]
    field_simp [(Real.sqrt_pos.mpr hpos).ne'])

private lemma hasDerivAt_smoothEtaDeriv {δ : ℝ} (hδ : 0 < δ) (k r : ℝ) :
    HasDerivAt (smoothEtaDeriv δ k)
      (δ ^ 2 / Real.sqrt ((r - k) ^ 2 + δ ^ 2) ^ 3) r := by
  have hpos : 0 < (r - k) ^ 2 + δ ^ 2 := by positivity
  have hrt : 0 < Real.sqrt ((r - k) ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr hpos
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt ((s - k) ^ 2 + δ ^ 2))
      ((r - k) / Real.sqrt ((r - k) ^ 2 + δ ^ 2)) r :=
    ((Real.hasDerivAt_sqrt hpos.ne').comp r (hasDerivAt_sq_add_const δ k r)).congr_deriv
      (by field_simp [hrt.ne'])
  have hdiv : HasDerivAt (fun s ↦ (s - k) / Real.sqrt ((s - k) ^ 2 + δ ^ 2))
      ((1 * Real.sqrt ((r - k) ^ 2 + δ ^ 2) -
        (r - k) * ((r - k) / Real.sqrt ((r - k) ^ 2 + δ ^ 2))) /
        Real.sqrt ((r - k) ^ 2 + δ ^ 2) ^ 2) r :=
    ((hasDerivAt_id r).sub_const k).div hsqrt hrt.ne'
  refine hdiv.congr_deriv ?_
  have hsq_rt : Real.sqrt ((r - k) ^ 2 + δ ^ 2) ^ 2 = (r - k) ^ 2 + δ ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hrt.ne']
  nlinarith [hsq_rt]

private lemma continuous_smoothEtaDeriv {δ : ℝ} (hδ : 0 < δ) (k : ℝ) :
    Continuous (smoothEtaDeriv δ k) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_smoothEtaDeriv hδ k r).continuousAt

private lemma continuous_smoothEta {δ : ℝ} (hδ : 0 < δ) (k : ℝ) :
    Continuous (smoothEta δ k) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_smoothEta hδ k r).continuousAt

private lemma hasDerivAt_smoothQ {δ : ℝ} (hδ : 0 < δ) (k r : ℝ) :
    HasDerivAt (smoothQ δ k) (smoothEtaDeriv δ k r * (1 - 2 * r)) r := by
  have hcont : Continuous (fun s ↦ smoothEtaDeriv δ k s * (1 - 2 * s)) :=
    (continuous_smoothEtaDeriv hδ k).mul (by fun_prop)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable k r)
    (hcont.stronglyMeasurableAtFilter volume (nhds r)) hcont.continuousAt

private lemma continuous_smoothQ {δ : ℝ} (hδ : 0 < δ) (k : ℝ) :
    Continuous (smoothQ δ k) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_smoothQ hδ k r).continuousAt

private lemma abs_smoothEtaDeriv_le_one {δ : ℝ} (hδ : 0 < δ) (k r : ℝ) :
    |smoothEtaDeriv δ k r| ≤ 1 := by
  have hpos : 0 < (r - k) ^ 2 + δ ^ 2 := by positivity
  have hrt : 0 < Real.sqrt ((r - k) ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr hpos
  dsimp only [smoothEtaDeriv]
  rw [abs_div, abs_of_pos hrt, div_le_one hrt, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])

private lemma smoothEta_bounds {δ : ℝ} (hδ : 0 < δ) (k r : ℝ) :
    0 ≤ smoothEta δ k r ∧ smoothEta δ k r ≤ |r - k| ∧
      |smoothEta δ k r - (|r - k|)| ≤ δ := by
  have hlo : δ ≤ Real.sqrt ((r - k) ^ 2 + δ ^ 2) :=
    (Real.sqrt_sq hδ.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg (r - k)]))
  have hmid : |r - k| ≤ Real.sqrt ((r - k) ^ 2 + δ ^ 2) :=
    (Real.sqrt_sq_eq_abs (r - k)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg δ]))
  have hhi : Real.sqrt ((r - k) ^ 2 + δ ^ 2) ≤ |r - k| + δ := by
    have hnn : 0 ≤ |r - k| + δ := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_abs (r - k), abs_nonneg (r - k)])
  dsimp only [smoothEta]
  exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma abs_smoothEta_le_abs {δ : ℝ} (hδ : 0 < δ) (k r : ℝ) :
    |smoothEta δ k r| ≤ |r - k| := by
  have h := smoothEta_bounds hδ k r
  rw [abs_of_nonneg h.1]; exact h.2.1

private lemma abs_smoothQ_le_one {δ k r : ℝ} (hδ : 0 < δ)
    (hk : k ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) : |smoothQ δ k r| ≤ 1 := by
  have hbd : ∀ s ∈ uIoc k r, ‖smoothEtaDeriv δ k s * (1 - 2 * s)‖ ≤ 1 := fun s hs ↦ by
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := by
      rcases le_total k r with hkr | hrk
      · rw [uIoc_of_le hkr] at hs; exact ⟨hk.1.trans hs.1.le, hs.2.trans hr.2⟩
      · rw [uIoc_of_ge hrk] at hs; exact ⟨hr.1.trans hs.1.le, hs.2.trans hk.2⟩
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_smoothEtaDeriv_le_one hδ k s
    have h2 : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith [hs_mem.2], by linarith [hs_mem.1]⟩
    nlinarith [abs_nonneg (smoothEtaDeriv δ k s), abs_nonneg (1 - 2 * s)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) hbd
  rw [Real.norm_eq_abs, one_mul] at hnorm
  have hrk : |r - k| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1, hk.2], by linarith [hr.2, hk.1]⟩
  exact hnorm.trans hrk

private lemma tendsto_smoothEta_atTop (k r : ℝ) :
    Tendsto (fun n : ℕ ↦ smoothEta (1 / ((n : ℝ) + 1)) k r) atTop (nhds |r - k|) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [Real.norm_eq_abs]
  exact (smoothEta_bounds (by positivity) k r).2.2

private lemma tendsto_smoothEtaDeriv_of_ne {k s : ℝ} (hs : s ≠ k) :
    Tendsto (fun n : ℕ ↦ smoothEtaDeriv (1 / ((n : ℝ) + 1)) k s) atTop
      (nhds (if k < s then (1 : ℝ) else -1)) := by
  have hne : |s - k| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hs)
  have hsq : Tendsto (fun n : ℕ ↦ (s - k) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) atTop
      (nhds ((s - k) ^ 2)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) atTop (nhds (0 : ℝ)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    simpa using tendsto_const_nhds.add h0
  have hrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((s - k) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) atTop
      (nhds |s - k|) := by
    have h1 := (Real.continuous_sqrt.tendsto ((s - k) ^ 2)).comp hsq
    rw [Real.sqrt_sq_eq_abs] at h1
    exact h1
  have hdiv : Tendsto (fun n : ℕ ↦ smoothEtaDeriv (1 / ((n : ℝ) + 1)) k s) atTop
      (nhds ((s - k) / |s - k|)) := tendsto_const_nhds.div hrt hne
  have heq : (s - k) / |s - k| = if k < s then (1 : ℝ) else -1 := by
    split_ifs with hlt
    · rw [abs_of_pos (sub_pos.mpr hlt), div_self (sub_ne_zero.mpr hlt.ne')]
    · have hlt' : s < k := lt_of_le_of_ne (not_lt.mp hlt) hs
      rw [abs_of_neg (sub_neg.mpr hlt'), div_neg, div_self (sub_ne_zero.mpr hlt'.ne)]
  rwa [heq] at hdiv

private lemma tendsto_smoothQ_atTop {k r : ℝ} (hk : k ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ smoothQ (1 / ((n : ℝ) + 1)) k r) atTop
      (nhds (kruzhkovEntropyFlux k r)) := by
  have hftc : ∀ a b : ℝ,
      ∫ s in a..b, (1 - 2 * s) = tasepFlux b - tasepFlux a := fun a b ↦ by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ ?_)
      ((by fun_prop : Continuous fun s : ℝ ↦ 1 - 2 * s).intervalIntegrable a b)
    have h1 : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 * (1 - s) + s * (-1)) s :=
      (hasDerivAt_id s).mul ((hasDerivAt_id s).const_sub 1)
    have hfun : tasepFlux = fun x : ℝ ↦ x * (1 - x) := funext tasepFlux_def
    rw [hfun]; exact h1.congr_deriv (by ring)
  rcases le_total k r with hkr | hrk
  · have hlim : kruzhkovEntropyFlux k r = ∫ s in Ioc k r, (1 - 2 * s) := by
      rw [kruzhkovEntropyFlux_def, ite_eq_left hkr,
        ← hftc k r, intervalIntegral.integral_of_le hkr]
    rw [hlim]
    simp_rw [smoothQ, intervalIntegral.integral_of_le hkr]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((continuous_smoothEtaDeriv (by positivity) k).mul
        (by fun_prop)).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_))
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 := abs_smoothEtaDeriv_le_one (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) k s
      have h2 : |1 - 2 * s| ≤ 1 := abs_le.mpr
        ⟨by linarith [hs.2, hr.2], by linarith [hk.1, hs.1]⟩
      nlinarith [abs_nonneg (smoothEtaDeriv (1 / ((n : ℝ) + 1)) k s), abs_nonneg (1 - 2 * s)]
    · simpa [hs.1] using (tendsto_smoothEtaDeriv_of_ne hs.1.ne').mul_const (1 - 2 * s)
  · have hlim : kruzhkovEntropyFlux k r = -∫ s in Ioc r k, (-1 : ℝ) * (1 - 2 * s) := by
      rw [kruzhkovEntropyFlux_def]
      split_ifs with hle
      · have hEq : k = r := le_antisymm hle hrk
        subst hEq; simp
      · rw [integral_const_mul, neg_mul, one_mul, neg_neg, ← intervalIntegral.integral_of_le hrk,
          hftc r k]
    rw [hlim]
    have hrew : ∀ n : ℕ, smoothQ (1 / ((n : ℝ) + 1)) k r =
        -∫ s in Ioc r k, smoothEtaDeriv (1 / ((n : ℝ) + 1)) k s * (1 - 2 * s) := fun n ↦ by
      dsimp only [smoothQ]
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hrk]
    simp_rw [hrew]
    refine Tendsto.neg ?_
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((continuous_smoothEtaDeriv (by positivity) k).mul
        (by fun_prop)).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_))
      ?_
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 := abs_smoothEtaDeriv_le_one (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) k s
      have h2 : |1 - 2 * s| ≤ 1 := abs_le.mpr
        ⟨by linarith [hs.2, hk.2], by linarith [hr.1, hs.1]⟩
      nlinarith [abs_nonneg (smoothEtaDeriv (1 / ((n : ℝ) + 1)) k s), abs_nonneg (1 - 2 * s)]
    · have hne_ae : ∀ᵐ s ∂volume, s ≠ k := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_of_ae hne_ae, ae_restrict_mem measurableSet_Ioc] with s hs_ne hs
      have hnot : ¬ k < s := not_lt.mpr hs.2
      simpa [hnot] using (tendsto_smoothEtaDeriv_of_ne hs_ne).mul_const (1 - 2 * s)

private lemma deriv_fst_eq_fderiv {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (t u : ℝ) :
    deriv (fun s ↦ φ (s, u)) t = fderiv ℝ φ (t, u) (1, 0) := by
  have hd : HasFDerivAt φ (fderiv ℝ φ (t, u)) (t, u) :=
    (hφ.differentiable (by simp) (t, u)).hasFDerivAt
  have h1 := (hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t u).hasFDerivAt
  have h2 : HasDerivAt (fun s ↦ φ (s, u)) (fderiv ℝ φ (t, u) (1, 0)) t := by
    simpa [Function.comp_def] using (hd.comp t h1).hasDerivAt
  exact h2.deriv

private lemma deriv_snd_eq_fderiv {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (t u : ℝ) :
    deriv (fun v ↦ φ (t, v)) u = fderiv ℝ φ (t, u) (0, 1) := by
  have hd : HasFDerivAt φ (fderiv ℝ φ (t, u)) (t, u) :=
    (hφ.differentiable (by simp) (t, u)).hasFDerivAt
  have h1 := (hasDerivAt_const u t).hasFDerivAt.prodMk (hasDerivAt_id u).hasFDerivAt
  have h2 : HasDerivAt (fun v ↦ φ (t, v)) (fderiv ℝ φ (t, u) (0, 1)) u := by
    simpa [Function.comp_def] using (hd.comp u h1).hasDerivAt
  exact h2.deriv

lemma contDiff_deriv_fst {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) =
      fun p ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) (fderiv ℝ φ p) :=
    funext fun p ↦ deriv_fst_eq_fderiv hφ p.1 p.2
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
    (hφ.fderiv_right (by simp))

lemma contDiff_deriv_snd {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ ↦ deriv (fun v ↦ φ (p.1, v)) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun v ↦ φ (p.1, v)) p.2) =
      fun p ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) (fderiv ℝ φ p) :=
    funext fun p ↦ deriv_snd_eq_fderiv hφ p.1 p.2
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
    (hφ.fderiv_right (by simp))

lemma exists_box_of_hasCompactSupport {φ : ℝ × ℝ → ℝ} (hsupp : HasCompactSupport φ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t u : ℝ, B ≤ |t| ∨ B ≤ |u| →
      φ (t, u) = 0 ∧ deriv (fun s ↦ φ (s, u)) t = 0 ∧ deriv (fun v ↦ φ (t, v)) u = 0 ∧
        deriv (fun v ↦ deriv (fun w ↦ φ (t, w)) v) u = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max R 0 + 1, by positivity, fun t u htu ↦ ?_⟩
  have hnorm_gt : R < ‖(t, u)‖ := by
    rcases htu with ht | hu
    · exact lt_of_le_of_lt (le_max_left R 0)
        (lt_of_lt_of_le (by linarith) (ht.trans (by simp [Prod.norm_def])))
    · exact lt_of_le_of_lt (le_max_left R 0)
        (lt_of_lt_of_le (by linarith) (hu.trans (by simp [Prod.norm_def])))
  have hzero_ball : ∀ p ∈ Metric.ball (t, u) (‖(t, u)‖ - R), φ p = 0 := fun p hp ↦ by
    by_contra hne
    have hmem : p ∈ Metric.closedBall (0 : ℝ × ℝ) R := hR (subset_tsupport φ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    rw [Metric.mem_ball] at hp
    have htri : dist (t, u) (0 : ℝ × ℝ) ≤ dist (t, u) p + dist p (0 : ℝ × ℝ) :=
      dist_triangle (t, u) p 0
    rw [dist_zero_right, dist_zero_right, dist_comm (t, u) p] at htri
    linarith
  have hrad : 0 < ‖(t, u)‖ - R := sub_pos.mpr hnorm_gt
  have hφ0 : φ (t, u) = 0 := hzero_ball (t, u) (Metric.mem_ball_self hrad)
  have hdt0 : deriv (fun s ↦ φ (s, u)) t = 0 := by
    have hev : (fun s ↦ φ (s, u)) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds t hrad] with s hs
      refine hzero_ball (s, u) ?_
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hs
    rw [hev.deriv_eq, deriv_const]
  have hdu_ev : (fun v ↦ deriv (fun w ↦ φ (t, w)) v) =ᶠ[nhds u] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds u (half_pos hrad)] with v hv
    have hev : (fun w ↦ φ (t, w)) =ᶠ[nhds v] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds v (half_pos hrad)] with w hw
      refine hzero_ball (t, w) ?_
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact (dist_triangle w v u).trans_lt
        (by linarith [Metric.mem_ball.mp hw, Metric.mem_ball.mp hv])
    rw [hev.deriv_eq, deriv_const]
  exact ⟨hφ0, hdt0, hdu_ev.self_of_nhds, by rw [hdu_ev.deriv_eq, deriv_const]⟩

private lemma exists_testFun_bound {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (a b B : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ u ∈ Icc (-B) B,
      |φ (t, u)| ≤ M ∧ |deriv (fun s ↦ φ (s, u)) t| ≤ M ∧
        |deriv (fun v ↦ φ (t, v)) u| ≤ M ∧
        |deriv (fun v ↦ deriv (fun w ↦ φ (t, w)) v) u| ≤ M := by
  have hc0 : Continuous φ := hφ.continuous
  have hc1 : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) :=
    (contDiff_deriv_fst hφ).continuous
  have hc2 : Continuous (fun p : ℝ × ℝ ↦ deriv (fun v ↦ φ (p.1, v)) p.2) :=
    (contDiff_deriv_snd hφ).continuous
  have hc3 : Continuous (fun p : ℝ × ℝ ↦ deriv (fun v ↦ deriv (fun w ↦ φ (p.1, w)) v) p.2) :=
    (contDiff_deriv_snd (contDiff_deriv_snd hφ)).continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc a b ×ˢ Icc (-B) B)).exists_bound_of_continuousOn
    (f := fun p ↦ max (max |φ p| |deriv (fun s ↦ φ (s, p.2)) p.1|)
      (max |deriv (fun v ↦ φ (p.1, v)) p.2|
        |deriv (fun v ↦ deriv (fun w ↦ φ (p.1, w)) v) p.2|))
    (by fun_prop)
  refine ⟨max M 0, le_max_right M 0, fun t ht u hu ↦ ?_⟩
  have h0 : max (max |φ (t, u)| |deriv (fun s ↦ φ (s, u)) t|)
      (max |deriv (fun v ↦ φ (t, v)) u|
        |deriv (fun v ↦ deriv (fun w ↦ φ (t, w)) v) u|) ≤ max M 0 := by
    have h1 := hM (t, u) ⟨ht, hu⟩
    rw [Real.norm_of_nonneg (le_max_of_le_left (le_max_of_le_left (abs_nonneg _)))] at h1
    exact h1.trans (le_max_left M 0)
  exact ⟨le_trans (le_max_left _ _) (le_trans (le_max_left _ _) h0),
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h0),
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) h0),
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h0)⟩

end SmoothEntropyAndBox

/-! ### 2. Box Fubini, Dominated Convergence, and Full-to-Box Integral Identities -/

section BoxHelpers

private lemma intervalIntegral_swap_box {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d)) :
    (∫ t in a..b, ∫ u in c..d, F t u) = ∫ u in c..d, ∫ t in a..b, F t u := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hInt : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hInt

private lemma intervalIntegrable_integral_box_right {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d)) :
    IntervalIntegrable (fun u ↦ ∫ t in a..b, F t u) volume c d := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
  have hInt : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have h2 : IntegrableOn (fun u ↦ ∫ t in Ioc a b, F t u) (Ioc c d) volume :=
    hInt.integral_prod_right
  simpa [intervalIntegral.integral_of_le hab] using h2

private lemma tendsto_box_integral_1d {a b C : ℝ} (hab : a ≤ b)
    {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hmeas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ioc a b)))
    (hbd : ∀ n, ∀ᵐ u ∂volume.restrict (Ioc a b), |F n u| ≤ C)
    (hlim : ∀ᵐ u ∂volume.restrict (Ioc a b), Tendsto (fun n ↦ F n u) atTop (nhds (G u))) :
    Tendsto (fun n ↦ ∫ u in a..b, F n u) atTop (nhds (∫ u in a..b, G u)) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ C) hmeas
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (fun n ↦ (hbd n).mono fun u hu ↦ by simpa only [Real.norm_eq_abs] using hu) hlim

private lemma tendsto_box_integral_2d {a b c d C : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hmeas : ∀ n, AEStronglyMeasurable (Function.uncurry (F n))
      (volume.restrict (Ioc a b ×ˢ Ioc c d)))
    (hbd : ∀ n, ∀ t ∈ Ioc a b, ∀ u ∈ Ioc c d, |F n t u| ≤ C)
    (hlim : ∀ t ∈ Ioc a b,
      ∀ᵐ u ∂volume.restrict (Ioc c d), Tendsto (fun n ↦ F n t u) atTop (nhds (G t u))) :
    Tendsto (fun n ↦ ∫ t in a..b, ∫ u in c..d, F n t u) atTop
      (nhds (∫ t in a..b, ∫ u in c..d, G t u)) := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hprod_fin : (volume.prod volume) (Ioc a b ×ˢ Ioc c d) ≠ ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
  have hInt : ∀ n, Integrable (Function.uncurry (F n))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := fun n ↦ by
    rw [Measure.prod_restrict]
    refine (integrableOn_const (C := C) (hs := hprod_fin)).mono' (hmeas n) ?_
    refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
      (ae_of_all _ fun p hp ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hbd n p.1 hp.1 p.2 hp.2
  have hslice_all : ∀ᵐ t ∂volume.restrict (Ioc a b),
      ∀ n, Integrable (F n t) (volume.restrict (Ioc c d)) :=
    ae_all_iff.mpr fun n ↦ (hInt n).prod_right_ae
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (d - c) * C)
    (fun n ↦ (hInt n).integral_prod_left.aestronglyMeasurable)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦ ?_)) ?_
  · have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc c d)
      (C := C) measure_Ioc_lt_top fun u hu ↦ by
        rw [Real.norm_eq_abs]; exact hbd n t ht u hu
    rw [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at hnorm
    exact hnorm.trans_eq (mul_comm _ _)
  · filter_upwards [hslice_all, ae_restrict_mem measurableSet_Ioc] with t hslice ht
    exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ (hslice n).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦ by
        rw [Real.norm_eq_abs]; exact hbd n t ht u hu))
      (hlim t ht)

private lemma kruzhkov_box_eq_full {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (hmeas : Measurable (Function.uncurry ρ))
    (hmem : ∀ t u, 0 ≤ t → ρ t u ∈ Icc (0 : ℝ) 1)
    {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    {B : ℝ} (hB : 0 < B)
    (hbox : ∀ t u : ℝ, B ≤ |t| ∨ B ≤ |u| →
      φ (t, u) = 0 ∧ deriv (fun s ↦ φ (s, u)) t = 0 ∧ deriv (fun v ↦ φ (t, v)) u = 0 ∧
        deriv (fun v ↦ deriv (fun w ↦ φ (t, w)) v) u = 0) :
    (∫ u : ℝ, ∫ t in Ioi (0 : ℝ), |ρ t u - k| * deriv (fun s ↦ φ (s, u)) t) +
      (∫ t in Ioi (0 : ℝ), ∫ u : ℝ,
        kruzhkovEntropyFlux k (ρ t u) * deriv (fun v ↦ φ (t, v)) u) +
      (∫ u : ℝ, |ρ₀ u - k| * φ (0, u)) =
    (∫ t in (0 : ℝ)..B, ∫ u in -B..B, |ρ t u - k| * deriv (fun s ↦ φ (s, u)) t) +
      (∫ t in (0 : ℝ)..B, ∫ u in -B..B,
        kruzhkovEntropyFlux k (ρ t u) * deriv (fun v ↦ φ (t, v)) u) +
      (∫ u in -B..B, |ρ₀ u - k| * φ (0, u)) := by
  let φt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
  let φu : ℝ × ℝ → ℝ := fun p ↦ deriv (fun v ↦ φ (p.1, v)) p.2
  have hφt_cont : Continuous φt := (contDiff_deriv_fst hφ).continuous
  have hout_u : ∀ u, u ∉ Ioc (-B) B → B ≤ |u| := fun u hu ↦ by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hu
    rcases hu with h1 | h2
    · exact le_trans (by linarith) (neg_le_abs u)
    · exact le_trans h2.le (le_abs_self u)
  have hout_t : ∀ t, t ∈ Ioi (0 : ℝ) \ Ioc 0 B → B ≤ |t| := fun t ht ↦ by
    have hgt : B < t := by
      have h1 : 0 < t := ht.1
      have h2 := ht.2
      rw [mem_Ioc, not_and_or, not_lt, not_le] at h2
      rcases h2 with hle | hlt
      · linarith
      · exact hlt
    exact le_trans hgt.le (le_abs_self t)
  have h1 : (∫ u : ℝ, ∫ t in Ioi (0 : ℝ), |ρ t u - k| * φt (t, u)) =
      ∫ t in (0 : ℝ)..B, ∫ u in -B..B, |ρ t u - k| * φt (t, u) := by
    have hinner : ∀ u : ℝ, (∫ t in Ioi (0 : ℝ), |ρ t u - k| * φt (t, u)) =
        ∫ t in Ioc 0 B, |ρ t u - k| * φt (t, u) := fun u ↦
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        Ioc_subset_Ioi_self (ae_of_all _ fun t ht ↦ by
          dsimp only [φt]; rw [(hbox t u (Or.inl (hout_t t ht))).2.1, mul_zero])
    simp_rw [hinner]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-B) B) fun u hu ↦ by
      have h0 : ∀ t : ℝ, |ρ t u - k| * φt (t, u) = 0 := fun t ↦ by
        dsimp only [φt]; rw [(hbox t u (Or.inr (hout_u u hu))).2.1, mul_zero]
      simp [h0]]
    obtain ⟨M, hM_nn, hM_ge⟩ := exists_testFun_bound hφ 0 B B
    have hprod_fin : (volume.prod volume) (Ioc (-B) B ×ˢ Ioc 0 B) ≠ ∞ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
    have hInt : Integrable (fun p : ℝ × ℝ ↦ |ρ p.2 p.1 - k| * φt (p.2, p.1))
        ((volume.restrict (Ioc (-B) B)).prod (volume.restrict (Ioc 0 B))) := by
      rw [Measure.prod_restrict]
      have hm : Measurable (fun p : ℝ × ℝ ↦ |ρ p.2 p.1 - k| * φt (p.2, p.1)) :=
        (continuous_abs.measurable.comp
          ((hmeas.comp measurable_swap).sub measurable_const)).mul
          (hφt_cont.measurable.comp measurable_swap)
      refine (integrableOn_const (C := M) (hs := hprod_fin)).mono' hm.aestronglyMeasurable ?_
      refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
        (ae_of_all _ fun p hp ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      have hr := hmem p.2 p.1 hp.2.1.le
      have h1 : |ρ p.2 p.1 - k| ≤ 1 := abs_le.mpr
        ⟨by linarith [hr.1, hk.2], by linarith [hr.2, hk.1]⟩
      have h2 := (hM_ge p.2 ⟨hp.2.1.le, hp.2.2⟩ p.1 ⟨hp.1.1.le, hp.1.2⟩).2.1
      nlinarith [abs_nonneg (ρ p.2 p.1 - k), abs_nonneg (φt (p.2, p.1))]
    rw [MeasureTheory.integral_integral_swap hInt]
    rw [intervalIntegral.integral_of_le hB.le]
    congr 1; ext t; rw [intervalIntegral.integral_of_le (by linarith)]
  have h2 : (∫ t in Ioi (0 : ℝ), ∫ u : ℝ, kruzhkovEntropyFlux k (ρ t u) * φu (t, u)) =
      ∫ t in (0 : ℝ)..B, ∫ u in -B..B, kruzhkovEntropyFlux k (ρ t u) * φu (t, u) := by
    have hinner : ∀ t : ℝ, (∫ u : ℝ, kruzhkovEntropyFlux k (ρ t u) * φu (t, u)) =
        ∫ u in Ioc (-B) B, kruzhkovEntropyFlux k (ρ t u) * φu (t, u) := fun t ↦
      (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-B) B) fun u hu ↦ by
        dsimp only [φu]; rw [(hbox t u (Or.inr (hout_u u hu))).2.2.1, mul_zero]).symm
    simp_rw [hinner]
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Ioc_subset_Ioi_self (ae_of_all _ fun t ht ↦ by
        have h0 : ∀ u : ℝ, kruzhkovEntropyFlux k (ρ t u) * φu (t, u) = 0 := fun u ↦ by
          dsimp only [φu]; rw [(hbox t u (Or.inl (hout_t t ht))).2.2.1, mul_zero]
        simp [h0])]
    rw [intervalIntegral.integral_of_le hB.le]
    congr 1; ext t; rw [intervalIntegral.integral_of_le (by linarith)]
  have h3 : (∫ u : ℝ, |ρ₀ u - k| * φ (0, u)) =
      ∫ u in -B..B, |ρ₀ u - k| * φ (0, u) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-B) B) fun u hu ↦ by
      rw [(hbox 0 u (Or.inr (hout_u u hu))).1, mul_zero]).symm
  rw [h1, h2, h3]

end BoxHelpers

/-! ### 3. Viscous Kruzhkov Inequality for Continuous Initial Data -/

section ContinuousInitial

private lemma ibp_time_box {a b : ℝ} {f f' g g' : ℝ → ℝ}
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ uIcc a b, HasDerivAt g (g' t) t)
    (hf' : ContinuousOn f' (uIcc a b)) (hg' : ContinuousOn g' (uIcc a b))
    (hgb : g b = 0) :
    ∫ t in a..b, f' t * g t = -f a * g a - ∫ t in a..b, f t * g' t := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf hg
    (hf'.intervalIntegrable) (hg'.intervalIntegrable)
  rw [hgb, mul_zero, zero_sub] at h
  linarith

private lemma ibp_space_box {a b : ℝ} {f f' g g' : ℝ → ℝ}
    (hf : ∀ u ∈ uIcc a b, HasDerivAt f (f' u) u)
    (hg : ∀ u ∈ uIcc a b, HasDerivAt g (g' u) u)
    (hf' : ContinuousOn f' (uIcc a b)) (hg' : ContinuousOn g' (uIcc a b))
    (hga : g a = 0) (hgb : g b = 0) :
    ∫ u in a..b, f' u * g u = -∫ u in a..b, f u * g' u := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf hg
    (hf'.intervalIntegrable) (hg'.intervalIntegrable)
  rw [hga, hgb, mul_zero, mul_zero, sub_self] at h
  linarith

private lemma viscous_kruzhkov_pointwise {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν δ t : ℝ} (hν : 0 < ν) (hδ : 0 < δ)
    (ht : 0 < t) (k u φval : ℝ) (hφ_nn : 0 ≤ φval) :
    (smoothEtaDeriv δ k (chRho ρ₀ ν t u) * chRhoT ρ₀ ν t u +
      smoothEtaDeriv δ k (chRho ρ₀ ν t u) * (1 - 2 * chRho ρ₀ ν t u) *
        chRhoX ρ₀ ν t u -
      ν * (δ ^ 2 / Real.sqrt ((chRho ρ₀ ν t u - k) ^ 2 + δ ^ 2) ^ 3 *
        chRhoX ρ₀ ν t u ^ 2 +
        smoothEtaDeriv δ k (chRho ρ₀ ν t u) * chRhoXX ρ₀ ν t u)) * φval ≤ 0 := by
  have hpde := chRho_viscous_burgers hmeas hmem hν ht u
  have hcoeff_nn : 0 ≤ ν * (δ ^ 2 / Real.sqrt ((chRho ρ₀ ν t u - k) ^ 2 + δ ^ 2) ^ 3 *
      chRhoX ρ₀ ν t u ^ 2) * φval := by positivity
  have halg : (smoothEtaDeriv δ k (chRho ρ₀ ν t u) * chRhoT ρ₀ ν t u +
      smoothEtaDeriv δ k (chRho ρ₀ ν t u) * (1 - 2 * chRho ρ₀ ν t u) *
        chRhoX ρ₀ ν t u -
      ν * (δ ^ 2 / Real.sqrt ((chRho ρ₀ ν t u - k) ^ 2 + δ ^ 2) ^ 3 *
        chRhoX ρ₀ ν t u ^ 2 +
        smoothEtaDeriv δ k (chRho ρ₀ ν t u) * chRhoXX ρ₀ ν t u)) * φval =
      smoothEtaDeriv δ k (chRho ρ₀ ν t u) *
        (chRhoT ρ₀ ν t u + (1 - 2 * chRho ρ₀ ν t u) * chRhoX ρ₀ ν t u -
          ν * chRhoXX ρ₀ ν t u) * φval -
      ν * (δ ^ 2 / Real.sqrt ((chRho ρ₀ ν t u - k) ^ 2 + δ ^ 2) ^ 3 *
        chRhoX ρ₀ ν t u ^ 2) * φval := by ring
  rw [halg, hpde, sub_self, mul_zero, zero_mul, zero_sub]
  linarith

private lemma viscous_ibp_time {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν δ t₀ B : ℝ} (hν : 0 < ν) (hδ : 0 < δ)
    (ht₀ : 0 < t₀) (ht₀B : t₀ < B) (k : ℝ)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφB : ∀ u, φ (B, u) = 0) :
    (∫ t in t₀..B, ∫ u in -B..B,
      smoothEtaDeriv δ k (chRho ρ₀ ν t u) * chRhoT ρ₀ ν t u * φ (t, u)) =
    -(∫ u in -B..B, smoothEta δ k (chRho ρ₀ ν t₀ u) * φ (t₀, u)) -
      ∫ t in t₀..B, ∫ u in -B..B,
        smoothEta δ k (chRho ρ₀ ν t u) * deriv (fun s ↦ φ (s, u)) t := by
  have hB : 0 < B := ht₀.trans ht₀B
  let S := Icc t₀ B ×ˢ Icc (-B) B
  have hS_sub : S ⊆ Ioi (0 : ℝ) ×ˢ univ := fun p hp ↦ ⟨ht₀.trans_le hp.1.1, trivial⟩
  have hr_c := (continuousOn_chRho hmeas hmem hν).mono hS_sub
  have hrt_c := (continuousOn_chRhoT hmeas hmem hν).mono hS_sub
  let φt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
  have hφt_c : ContinuousOn φt S := (contDiff_deriv_fst hφ).continuous.continuousOn
  let A : ℝ → ℝ → ℝ := fun t u ↦
    smoothEtaDeriv δ k (chRho ρ₀ ν t u) * chRhoT ρ₀ ν t u * φ (t, u)
  let E : ℝ → ℝ → ℝ := fun t u ↦ smoothEta δ k (chRho ρ₀ ν t u) * φt (t, u)
  have hA_c : ContinuousOn (Function.uncurry A) S :=
    (((continuous_smoothEtaDeriv hδ k).comp_continuousOn hr_c).mul hrt_c).mul
      hφ.continuous.continuousOn
  have hE_c : ContinuousOn (Function.uncurry E) S :=
    ((continuous_smoothEta hδ k).comp_continuousOn hr_c).mul hφt_c
  change (∫ t in t₀..B, ∫ u in -B..B, A t u) =
    -(∫ u in -B..B, smoothEta δ k (chRho ρ₀ ν t₀ u) * φ (t₀, u)) -
      ∫ t in t₀..B, ∫ u in -B..B, E t u
  rw [intervalIntegral_swap_box ht₀B.le (by linarith) hA_c]
  have hinner : ∀ u ∈ Icc (-B) B,
      (∫ t in t₀..B, A t u) =
      -(smoothEta δ k (chRho ρ₀ ν t₀ u) * φ (t₀, u)) -
      ∫ t in t₀..B, E t u := fun u hu ↦ by
    have h := ibp_time_box (a := t₀) (b := B)
      (f := fun t ↦ smoothEta δ k (chRho ρ₀ ν t u))
      (f' := fun t ↦ smoothEtaDeriv δ k (chRho ρ₀ ν t u) * chRhoT ρ₀ ν t u)
      (g := fun t ↦ φ (t, u)) (g' := fun t ↦ φt (t, u))
      (fun t ht ↦ by
        rw [uIcc_of_le ht₀B.le] at ht
        exact (hasDerivAt_smoothEta hδ k _).comp t
          (hasDerivAt_chRho_t hmeas hmem hν (ht₀.trans_le ht.1) u))
      (fun t _ ↦ ((hφ.differentiable (by simp)).comp
        (differentiable_id.prodMk (differentiable_const u)) t).hasDerivAt)
      (by
        rw [uIcc_of_le ht₀B.le]
        exact (((continuous_smoothEtaDeriv hδ k).comp_continuousOn hr_c).mul hrt_c).comp
          (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hu⟩)
      (by
        rw [uIcc_of_le ht₀B.le]
        exact hφt_c.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hu⟩)
      (hφB u)
    simpa [A, E, neg_mul] using h
  have hbd_i : IntervalIntegrable
      (fun u ↦ -(smoothEta δ k (chRho ρ₀ ν t₀ u) * φ (t₀, u))) volume (-B) B :=
    ((((continuous_smoothEta hδ k).comp_continuousOn hr_c).mul
      hφ.continuous.continuousOn).neg.comp (continuousOn_const.prodMk continuousOn_id)
      (fun u hu ↦ ⟨⟨le_rfl, ht₀B.le⟩, hu⟩)).intervalIntegrable_of_Icc (by linarith)
  have hE_i : IntervalIntegrable (fun u ↦ ∫ t in t₀..B, E t u) volume (-B) B :=
    intervalIntegrable_integral_box_right ht₀B.le (by linarith) hE_c
  rw [intervalIntegral.integral_congr (fun u hu ↦
      hinner u (by rwa [uIcc_of_le (by linarith)] at hu)),
    intervalIntegral.integral_sub hbd_i hE_i, intervalIntegral.integral_neg,
    ← intervalIntegral_swap_box ht₀B.le (by linarith) hE_c]

private lemma viscous_ibp_space {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν δ t B : ℝ} (hν : 0 < ν) (hδ : 0 < δ)
    (ht : 0 < t) (k : ℝ)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφl : φ (t, -B) = 0) (hφr : φ (t, B) = 0) :
    (∫ u in -B..B,
      smoothEtaDeriv δ k (chRho ρ₀ ν t u) * (1 - 2 * chRho ρ₀ ν t u) *
        chRhoX ρ₀ ν t u * φ (t, u)) =
    -∫ u in -B..B, smoothQ δ k (chRho ρ₀ ν t u) * deriv (fun v ↦ φ (t, v)) u := by
  have hr_u : Continuous (fun u ↦ chRho ρ₀ ν t u) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_chRho_x hmeas hmem hν ht u).continuousAt
  have hrx_u : Continuous (fun u ↦ chRhoX ρ₀ ν t u) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_chRhoX_x hmeas hmem hν ht u).continuousAt
  exact ibp_space_box (a := -B) (b := B)
    (f := fun u ↦ smoothQ δ k (chRho ρ₀ ν t u))
    (f' := fun u ↦ smoothEtaDeriv δ k (chRho ρ₀ ν t u) * (1 - 2 * chRho ρ₀ ν t u) *
      chRhoX ρ₀ ν t u)
    (g := fun u ↦ φ (t, u)) (g' := fun u ↦ deriv (fun v ↦ φ (t, v)) u)
    (fun u _ ↦ (hasDerivAt_smoothQ hδ k _).comp u (hasDerivAt_chRho_x hmeas hmem hν ht u))
    (fun u _ ↦ ((hφ.differentiable (by simp)).comp
      ((differentiable_const t).prodMk differentiable_id) u).hasDerivAt)
    ((((continuous_smoothEtaDeriv hδ k).comp hr_u).mul
      (continuous_const.sub (continuous_const.mul hr_u))).mul hrx_u).continuousOn
    ((contDiff_deriv_snd hφ).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    hφl hφr

private lemma viscous_ibp_space_second {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν δ t B : ℝ} (hν : 0 < ν) (hδ : 0 < δ)
    (ht : 0 < t) (k : ℝ)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφl : φ (t, -B) = 0) (hφr : φ (t, B) = 0)
    (hφul : deriv (fun v ↦ φ (t, v)) (-B) = 0) (hφur : deriv (fun v ↦ φ (t, v)) B = 0) :
    (∫ u in -B..B,
      (δ ^ 2 / Real.sqrt ((chRho ρ₀ ν t u - k) ^ 2 + δ ^ 2) ^ 3 * chRhoX ρ₀ ν t u ^ 2 +
        smoothEtaDeriv δ k (chRho ρ₀ ν t u) * chRhoXX ρ₀ ν t u) * φ (t, u)) =
    ∫ u in -B..B, smoothEta δ k (chRho ρ₀ ν t u) *
      deriv (fun v ↦ deriv (fun w ↦ φ (t, w)) v) u := by
  have hr_u : Continuous (fun u ↦ chRho ρ₀ ν t u) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_chRho_x hmeas hmem hν ht u).continuousAt
  have hrx_u : Continuous (fun u ↦ chRhoX ρ₀ ν t u) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_chRhoX_x hmeas hmem hν ht u).continuousAt
  have hrxx_u : Continuous (fun u ↦ chRhoXX ρ₀ ν t u) :=
    ((continuousOn_chRhoXX hmeas hmem hν).comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩)
  have hη''_c : Continuous (fun r : ℝ ↦ δ ^ 2 / Real.sqrt ((r - k) ^ 2 + δ ^ 2) ^ 3) :=
    continuous_const.div ((Real.continuous_sqrt.comp (by fun_prop)).pow 3) fun r ↦
      pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hstep1 := ibp_space_box (a := -B) (b := B)
    (f := fun u ↦ smoothEtaDeriv δ k (chRho ρ₀ ν t u) * chRhoX ρ₀ ν t u)
    (f' := fun u ↦ δ ^ 2 / Real.sqrt ((chRho ρ₀ ν t u - k) ^ 2 + δ ^ 2) ^ 3 *
      chRhoX ρ₀ ν t u ^ 2 + smoothEtaDeriv δ k (chRho ρ₀ ν t u) * chRhoXX ρ₀ ν t u)
    (g := fun u ↦ φ (t, u)) (g' := fun u ↦ deriv (fun v ↦ φ (t, v)) u)
    (fun u _ ↦ by
      have h1 : HasDerivAt (fun v ↦ smoothEtaDeriv δ k (chRho ρ₀ ν t v))
          (δ ^ 2 / Real.sqrt ((chRho ρ₀ ν t u - k) ^ 2 + δ ^ 2) ^ 3 *
            chRhoX ρ₀ ν t u) u :=
        (hasDerivAt_smoothEtaDeriv hδ k _).comp u (hasDerivAt_chRho_x hmeas hmem hν ht u)
      have h2 := hasDerivAt_chRhoX_x hmeas hmem hν ht u
      exact (h1.mul h2).congr_deriv (by ring))
    (fun u _ ↦ ((hφ.differentiable (by simp)).comp
      ((differentiable_const t).prodMk differentiable_id) u).hasDerivAt)
    (((hη''_c.comp hr_u).mul (hrx_u.pow 2)).add
      (((continuous_smoothEtaDeriv hδ k).comp hr_u).mul hrxx_u)).continuousOn
    ((contDiff_deriv_snd hφ).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    hφl hφr
  have hstep2 := ibp_space_box (a := -B) (b := B)
    (f := fun u ↦ smoothEta δ k (chRho ρ₀ ν t u))
    (f' := fun u ↦ smoothEtaDeriv δ k (chRho ρ₀ ν t u) * chRhoX ρ₀ ν t u)
    (g := fun u ↦ deriv (fun v ↦ φ (t, v)) u)
    (g' := fun u ↦ deriv (fun v ↦ deriv (fun w ↦ φ (t, w)) v) u)
    (fun u _ ↦ (hasDerivAt_smoothEta hδ k _).comp u (hasDerivAt_chRho_x hmeas hmem hν ht u))
    (fun u _ ↦ (((contDiff_deriv_snd hφ).differentiable (by simp)).comp
      ((differentiable_const t).prodMk differentiable_id) u).hasDerivAt)
    (((continuous_smoothEtaDeriv hδ k).comp hr_u).mul hrx_u).continuousOn
    ((contDiff_deriv_snd (contDiff_deriv_snd hφ)).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
    hφul hφur
  rw [hstep1, hstep2, neg_neg]

private lemma viscous_kruzhkov_box {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν δ t₀ B : ℝ} (hν : 0 < ν) (hδ : 0 < δ)
    (ht₀ : 0 < t₀) (ht₀B : t₀ < B) (k : ℝ)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφ_nn : ∀ p, 0 ≤ φ p)
    (hbox : ∀ t u : ℝ, B ≤ |t| ∨ B ≤ |u| →
      φ (t, u) = 0 ∧ deriv (fun s ↦ φ (s, u)) t = 0 ∧ deriv (fun v ↦ φ (t, v)) u = 0 ∧
        deriv (fun v ↦ deriv (fun w ↦ φ (t, w)) v) u = 0) :
    0 ≤ (∫ t in t₀..B, ∫ u in -B..B,
          smoothEta δ k (chRho ρ₀ ν t u) * deriv (fun s ↦ φ (s, u)) t) +
        (∫ t in t₀..B, ∫ u in -B..B,
          smoothQ δ k (chRho ρ₀ ν t u) * deriv (fun v ↦ φ (t, v)) u) +
        (∫ u in -B..B, smoothEta δ k (chRho ρ₀ ν t₀ u) * φ (t₀, u)) +
        ν * ∫ t in t₀..B, ∫ u in -B..B,
          smoothEta δ k (chRho ρ₀ ν t u) *
            deriv (fun v ↦ deriv (fun w ↦ φ (t, w)) v) u := by
  have hB : 0 < B := ht₀.trans ht₀B
  let S := Icc t₀ B ×ˢ Icc (-B) B
  have hS_sub : S ⊆ Ioi (0 : ℝ) ×ˢ univ := fun p hp ↦ ⟨ht₀.trans_le hp.1.1, trivial⟩
  have hr_c := (continuousOn_chRho hmeas hmem hν).mono hS_sub
  have hrx_c := (continuousOn_chRhoX hmeas hmem hν).mono hS_sub
  have hrxx_c := (continuousOn_chRhoXX hmeas hmem hν).mono hS_sub
  have hrt_c := (continuousOn_chRhoT hmeas hmem hν).mono hS_sub
  have hη'_c := continuous_smoothEtaDeriv hδ k
  have hη''_c : Continuous (fun r : ℝ ↦ δ ^ 2 / Real.sqrt ((r - k) ^ 2 + δ ^ 2) ^ 3) :=
    continuous_const.div ((Real.continuous_sqrt.comp (by fun_prop)).pow 3) fun r ↦
      pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  let A : ℝ → ℝ → ℝ := fun t u ↦
    smoothEtaDeriv δ k (chRho ρ₀ ν t u) * chRhoT ρ₀ ν t u * φ (t, u)
  let B₁ : ℝ → ℝ → ℝ := fun t u ↦
    smoothEtaDeriv δ k (chRho ρ₀ ν t u) * (1 - 2 * chRho ρ₀ ν t u) *
      chRhoX ρ₀ ν t u * φ (t, u)
  let C : ℝ → ℝ → ℝ := fun t u ↦
    ν * (δ ^ 2 / Real.sqrt ((chRho ρ₀ ν t u - k) ^ 2 + δ ^ 2) ^ 3 * chRhoX ρ₀ ν t u ^ 2 +
      smoothEtaDeriv δ k (chRho ρ₀ ν t u) * chRhoXX ρ₀ ν t u) * φ (t, u)
  have hA_c : ContinuousOn (Function.uncurry A) S :=
    ((hη'_c.comp_continuousOn hr_c).mul hrt_c).mul hφ.continuous.continuousOn
  have hB₁_c : ContinuousOn (Function.uncurry B₁) S :=
    (((hη'_c.comp_continuousOn hr_c).mul
      (continuousOn_const.sub (continuousOn_const.mul hr_c))).mul hrx_c).mul
      hφ.continuous.continuousOn
  have hC_c : ContinuousOn (Function.uncurry C) S :=
    (continuousOn_const.mul (((hη''_c.comp_continuousOn hr_c).mul (hrx_c.pow 2)).add
      ((hη'_c.comp_continuousOn hr_c).mul hrxx_c))).mul hφ.continuous.continuousOn
  have hbox_int : ∀ F : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry F) S →
      (∀ t ∈ Icc t₀ B, IntervalIntegrable (F t) volume (-B) B) ∧
      IntervalIntegrable (fun t ↦ ∫ u in -B..B, F t u) volume t₀ B := fun F hFc ↦ by
    refine ⟨fun t ht ↦ (hFc.comp (continuousOn_const.prodMk continuousOn_id)
      (fun u hu ↦ ⟨ht, hu⟩)).intervalIntegrable_of_Icc (by linarith), ?_⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀B.le]
    have h1 : Integrable (Function.uncurry F)
        ((volume.restrict (Ioc t₀ B)).prod (volume.restrict (Ioc (-B) B))) := by
      rw [Measure.prod_restrict]
      exact (hFc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have h2 : IntegrableOn (fun t ↦ ∫ u in Ioc (-B) B, F t u) (Ioc t₀ B) volume :=
      h1.integral_prod_left
    simpa [intervalIntegral.integral_of_le (by linarith : -B ≤ B)] using h2
  have hAi := hbox_int A hA_c
  have hBi := hbox_int B₁ hB₁_c
  have hCi := hbox_int C hC_c
  have hI_nonpos : (∫ t in t₀..B, ∫ u in -B..B, A t u) +
      (∫ t in t₀..B, ∫ u in -B..B, B₁ t u) -
      (∫ t in t₀..B, ∫ u in -B..B, C t u) ≤ 0 := by
    have hcomb : (∫ t in t₀..B, ∫ u in -B..B, A t u) +
        (∫ t in t₀..B, ∫ u in -B..B, B₁ t u) - (∫ t in t₀..B, ∫ u in -B..B, C t u) =
        ∫ t in t₀..B, ∫ u in -B..B, (A t u + B₁ t u - C t u) := by
      rw [← intervalIntegral.integral_add hAi.2 hBi.2,
        ← intervalIntegral.integral_sub (hAi.2.add hBi.2) hCi.2]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le ht₀B.le] at ht
      rw [← intervalIntegral.integral_add (hAi.1 t ht) (hBi.1 t ht),
        ← intervalIntegral.integral_sub ((hAi.1 t ht).add (hBi.1 t ht)) (hCi.1 t ht)]
    rw [hcomb]
    have hneg : 0 ≤ ∫ t in t₀..B, ∫ u in -B..B, -(A t u + B₁ t u - C t u) := by
      refine intervalIntegral.integral_nonneg ht₀B.le fun t ht ↦
        intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ ?_
      have h := viscous_kruzhkov_pointwise hmeas hmem hν hδ (ht₀.trans_le ht.1) k u (φ (t, u))
        (hφ_nn (t, u))
      dsimp only [A, B₁, C]; linarith
    have heq_neg : (∫ t in t₀..B, ∫ u in -B..B, -(A t u + B₁ t u - C t u)) =
        -(∫ t in t₀..B, ∫ u in -B..B, (A t u + B₁ t u - C t u)) := by
      simp_rw [intervalIntegral.integral_neg]
    linarith
  have hA_ibp := viscous_ibp_time hmeas hmem hν hδ ht₀ ht₀B k hφ
    fun u ↦ (hbox B u (Or.inl (by rw [abs_of_pos hB]))).1
  have hB₁_ibp : (∫ t in t₀..B, ∫ u in -B..B, B₁ t u) =
      -∫ t in t₀..B, ∫ u in -B..B,
        smoothQ δ k (chRho ρ₀ ν t u) * deriv (fun v ↦ φ (t, v)) u := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le ht₀B.le] at ht
    exact viscous_ibp_space hmeas hmem hν hδ (ht₀.trans_le ht.1) k hφ
      (hbox t (-B) (Or.inr (by rw [abs_neg, abs_of_pos hB]))).1
      (hbox t B (Or.inr (by rw [abs_of_pos hB]))).1
  have hC_ibp : (∫ t in t₀..B, ∫ u in -B..B, C t u) =
      ν * ∫ t in t₀..B, ∫ u in -B..B,
        smoothEta δ k (chRho ρ₀ ν t u) *
          deriv (fun v ↦ deriv (fun w ↦ φ (t, w)) v) u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le ht₀B.le] at ht
    have hpull : (∫ u in -B..B, C t u) = ν * ∫ u in -B..B,
        (δ ^ 2 / Real.sqrt ((chRho ρ₀ ν t u - k) ^ 2 + δ ^ 2) ^ 3 * chRhoX ρ₀ ν t u ^ 2 +
          smoothEtaDeriv δ k (chRho ρ₀ ν t u) * chRhoXX ρ₀ ν t u) * φ (t, u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ by dsimp only [C]; ring
    rw [hpull, viscous_ibp_space_second hmeas hmem hν hδ (ht₀.trans_le ht.1) k hφ
      (hbox t (-B) (Or.inr (by rw [abs_neg, abs_of_pos hB]))).1
      (hbox t B (Or.inr (by rw [abs_of_pos hB]))).1
      (hbox t (-B) (Or.inr (by rw [abs_neg, abs_of_pos hB]))).2.2.1
      (hbox t B (Or.inr (by rw [abs_of_pos hB]))).2.2.1]
  rw [hA_ibp, hB₁_ibp, hC_ibp] at hI_nonpos
  linarith

private lemma viscous_kruzhkov_t0 {ρ₀ : ℝ → ℝ} (hcont : Continuous ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t₀ B : ℝ} (hν : 0 < ν)
    (ht₀ : 0 < t₀) (ht₀B : t₀ < B) {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφ_nn : ∀ p, 0 ≤ φ p)
    (hbox : ∀ t u : ℝ, B ≤ |t| ∨ B ≤ |u| →
      φ (t, u) = 0 ∧ deriv (fun s ↦ φ (s, u)) t = 0 ∧ deriv (fun v ↦ φ (t, v)) u = 0 ∧
        deriv (fun v ↦ deriv (fun w ↦ φ (t, w)) v) u = 0) :
    0 ≤ (∫ t in t₀..B, ∫ u in -B..B,
          |chRho ρ₀ ν t u - k| * deriv (fun s ↦ φ (s, u)) t) +
        (∫ t in t₀..B, ∫ u in -B..B,
          kruzhkovEntropyFlux k (chRho ρ₀ ν t u) * deriv (fun v ↦ φ (t, v)) u) +
        (∫ u in -B..B, |chRho ρ₀ ν t₀ u - k| * φ (t₀, u)) +
        ν * ∫ t in t₀..B, ∫ u in -B..B,
          |chRho ρ₀ ν t u - k| * deriv (fun v ↦ deriv (fun w ↦ φ (t, w)) v) u := by
  have hmeas : Measurable ρ₀ := hcont.measurable
  have hB : 0 < B := ht₀.trans ht₀B
  let S := Icc t₀ B ×ˢ Icc (-B) B
  have hS_sub : S ⊆ Ioi (0 : ℝ) ×ˢ univ := fun p hp ↦ ⟨ht₀.trans_le hp.1.1, trivial⟩
  have hr_c : ContinuousOn (fun p : ℝ × ℝ ↦ chRho ρ₀ ν p.1 p.2) S :=
    (continuousOn_chRho hmeas hmem hν).mono hS_sub
  let φt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
  let φu : ℝ × ℝ → ℝ := fun p ↦ deriv (fun v ↦ φ (p.1, v)) p.2
  let φuu : ℝ × ℝ → ℝ := fun p ↦ deriv (fun v ↦ deriv (fun w ↦ φ (p.1, w)) v) p.2
  have hφt_c := (contDiff_deriv_fst hφ).continuous
  have hφu_c := (contDiff_deriv_snd hφ).continuous
  have hφuu_c := (contDiff_deriv_snd (contDiff_deriv_snd hφ)).continuous
  obtain ⟨M, _, hM_ge⟩ := exists_testFun_bound hφ t₀ B B
  have hbox_n : ∀ n : ℕ, 0 ≤
      (∫ t in t₀..B, ∫ u in -B..B,
        smoothEta (1 / ((n : ℝ) + 1)) k (chRho ρ₀ ν t u) * φt (t, u)) +
      (∫ t in t₀..B, ∫ u in -B..B,
        smoothQ (1 / ((n : ℝ) + 1)) k (chRho ρ₀ ν t u) * φu (t, u)) +
      (∫ u in -B..B, smoothEta (1 / ((n : ℝ) + 1)) k (chRho ρ₀ ν t₀ u) * φ (t₀, u)) +
      ν * ∫ t in t₀..B, ∫ u in -B..B,
        smoothEta (1 / ((n : ℝ) + 1)) k (chRho ρ₀ ν t u) * φuu (t, u) := fun n ↦
    viscous_kruzhkov_box hmeas hmem hν (by positivity) ht₀ ht₀B k hφ hφ_nn hbox
  have hIoc_sub : Ioc t₀ B ×ˢ Ioc (-B) B ⊆ S :=
    prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hlim1 : Tendsto (fun n : ℕ ↦ ∫ t in t₀..B, ∫ u in -B..B,
      smoothEta (1 / ((n : ℝ) + 1)) k (chRho ρ₀ ν t u) * φt (t, u)) atTop
      (nhds (∫ t in t₀..B, ∫ u in -B..B, |chRho ρ₀ ν t u - k| * φt (t, u))) := by
    refine tendsto_box_integral_2d ht₀B.le (by linarith) (C := M)
      (fun n ↦ ((((continuous_smoothEta (by positivity) k).comp_continuousOn hr_c).mul
        hφt_c.continuousOn).mono hIoc_sub).aestronglyMeasurable
        (measurableSet_Ioc.prod measurableSet_Ioc))
      (fun n t ht u hu ↦ ?_)
      (fun t _ ↦ ae_of_all _ fun u ↦ (tendsto_smoothEta_atTop k _).mul_const _)
    rw [abs_mul]
    have hr_m := chRho_mem_Icc_of_continuous hcont hmem hν (ht₀.trans ht.1) u
    have h1 : |smoothEta (1 / ((n : ℝ) + 1)) k (chRho ρ₀ ν t u)| ≤ 1 :=
      (abs_smoothEta_le_abs (by positivity) k _).trans
        (abs_le.mpr ⟨by linarith [hr_m.1, hk.2], by linarith [hr_m.2, hk.1]⟩)
    have h2 := (hM_ge t ⟨ht.1.le, ht.2⟩ u ⟨hu.1.le, hu.2⟩).2.1
    nlinarith [abs_nonneg (φt (t, u))]
  have hlim2 : Tendsto (fun n : ℕ ↦ ∫ t in t₀..B, ∫ u in -B..B,
      smoothQ (1 / ((n : ℝ) + 1)) k (chRho ρ₀ ν t u) * φu (t, u)) atTop
      (nhds (∫ t in t₀..B, ∫ u in -B..B,
        kruzhkovEntropyFlux k (chRho ρ₀ ν t u) * φu (t, u))) := by
    refine tendsto_box_integral_2d ht₀B.le (by linarith) (C := M)
      (fun n ↦ ((((continuous_smoothQ (by positivity) k).comp_continuousOn hr_c).mul
        hφu_c.continuousOn).mono hIoc_sub).aestronglyMeasurable
        (measurableSet_Ioc.prod measurableSet_Ioc))
      (fun n t ht u hu ↦ ?_)
      (fun t ht ↦ ae_of_all _ fun u ↦ (tendsto_smoothQ_atTop hk
        (chRho_mem_Icc_of_continuous hcont hmem hν (ht₀.trans ht.1) u)).mul_const _)
    rw [abs_mul]
    have h1 := abs_smoothQ_le_one (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hk
      (chRho_mem_Icc_of_continuous hcont hmem hν (ht₀.trans ht.1) u)
    have h2 := (hM_ge t ⟨ht.1.le, ht.2⟩ u ⟨hu.1.le, hu.2⟩).2.2.1
    nlinarith [abs_nonneg (φu (t, u))]
  have hlim3 : Tendsto (fun n : ℕ ↦ ∫ u in -B..B,
      smoothEta (1 / ((n : ℝ) + 1)) k (chRho ρ₀ ν t₀ u) * φ (t₀, u)) atTop
      (nhds (∫ u in -B..B, |chRho ρ₀ ν t₀ u - k| * φ (t₀, u))) := by
    refine tendsto_box_integral_1d (by linarith) (C := M)
      (fun n ↦ ((((continuous_smoothEta (by positivity) k).comp_continuousOn hr_c).mul
        hφ.continuous.continuousOn).comp (continuousOn_const.prodMk continuousOn_id)
        (fun (u : ℝ) (hu : u ∈ Ioc (-B) B) ↦
          ⟨⟨le_rfl, ht₀B.le⟩, ⟨hu.1.le, hu.2⟩⟩)).aestronglyMeasurable
        measurableSet_Ioc)
      (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦ ?_))
      (ae_of_all _ fun u ↦ (tendsto_smoothEta_atTop k _).mul_const _)
    rw [abs_mul]
    have hr_m := chRho_mem_Icc_of_continuous hcont hmem hν ht₀ u
    have h1 : |smoothEta (1 / ((n : ℝ) + 1)) k (chRho ρ₀ ν t₀ u)| ≤ 1 :=
      (abs_smoothEta_le_abs (by positivity) k _).trans
        (abs_le.mpr ⟨by linarith [hr_m.1, hk.2], by linarith [hr_m.2, hk.1]⟩)
    have h2 := (hM_ge t₀ ⟨le_rfl, ht₀B.le⟩ u ⟨hu.1.le, hu.2⟩).1
    nlinarith [abs_nonneg (φ (t₀, u))]
  have hlim4 : Tendsto (fun n : ℕ ↦ ν * ∫ t in t₀..B, ∫ u in -B..B,
      smoothEta (1 / ((n : ℝ) + 1)) k (chRho ρ₀ ν t u) * φuu (t, u)) atTop
      (nhds (ν * ∫ t in t₀..B, ∫ u in -B..B, |chRho ρ₀ ν t u - k| * φuu (t, u))) := by
    refine Tendsto.const_mul ν ?_
    refine tendsto_box_integral_2d ht₀B.le (by linarith) (C := M)
      (fun n ↦ ((((continuous_smoothEta (by positivity) k).comp_continuousOn hr_c).mul
        hφuu_c.continuousOn).mono hIoc_sub).aestronglyMeasurable
        (measurableSet_Ioc.prod measurableSet_Ioc))
      (fun n t ht u hu ↦ ?_)
      (fun t _ ↦ ae_of_all _ fun u ↦ (tendsto_smoothEta_atTop k _).mul_const _)
    rw [abs_mul]
    have hr_m := chRho_mem_Icc_of_continuous hcont hmem hν (ht₀.trans ht.1) u
    have h1 : |smoothEta (1 / ((n : ℝ) + 1)) k (chRho ρ₀ ν t u)| ≤ 1 :=
      (abs_smoothEta_le_abs (by positivity) k _).trans
        (abs_le.mpr ⟨by linarith [hr_m.1, hk.2], by linarith [hr_m.2, hk.1]⟩)
    have h2 := (hM_ge t ⟨ht.1.le, ht.2⟩ u ⟨hu.1.le, hu.2⟩).2.2.2
    nlinarith [abs_nonneg (φuu (t, u))]
  exact ge_of_tendsto (((hlim1.add hlim2).add hlim3).add hlim4) (Eventually.of_forall hbox_n)

private lemma viscous_kruzhkov_zero {ρ₀ : ℝ → ℝ} (hcont : Continuous ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν B : ℝ} (hν : 0 < ν) (hB : 0 < B)
    {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφ_nn : ∀ p, 0 ≤ φ p)
    (hbox : ∀ t u : ℝ, B ≤ |t| ∨ B ≤ |u| →
      φ (t, u) = 0 ∧ deriv (fun s ↦ φ (s, u)) t = 0 ∧ deriv (fun v ↦ φ (t, v)) u = 0 ∧
        deriv (fun v ↦ deriv (fun w ↦ φ (t, w)) v) u = 0) :
    0 ≤ (∫ t in (0 : ℝ)..B, ∫ u in -B..B,
          |chRho ρ₀ ν t u - k| * deriv (fun s ↦ φ (s, u)) t) +
        (∫ t in (0 : ℝ)..B, ∫ u in -B..B,
          kruzhkovEntropyFlux k (chRho ρ₀ ν t u) * deriv (fun v ↦ φ (t, v)) u) +
        (∫ u in -B..B, |ρ₀ u - k| * φ (0, u)) +
        ν * ∫ t in (0 : ℝ)..B, ∫ u in -B..B,
          |chRho ρ₀ ν t u - k| * deriv (fun v ↦ deriv (fun w ↦ φ (t, w)) v) u := by
  have hmeas : Measurable ρ₀ := hcont.measurable
  let φt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
  let φu : ℝ × ℝ → ℝ := fun p ↦ deriv (fun v ↦ φ (p.1, v)) p.2
  let φuu : ℝ × ℝ → ℝ := fun p ↦ deriv (fun v ↦ deriv (fun w ↦ φ (p.1, w)) v) p.2
  have hφt_c := (contDiff_deriv_fst hφ).continuous
  have hφu_c := (contDiff_deriv_snd hφ).continuous
  have hφuu_c := (contDiff_deriv_snd (contDiff_deriv_snd hφ)).continuous
  obtain ⟨M, _, hM_ge⟩ := exists_testFun_bound hφ 0 B B
  let τ : ℕ → ℝ := fun n ↦ min (B / 2) (1 / ((n : ℝ) + 1))
  have hτ_pos : ∀ n, 0 < τ n := fun n ↦ lt_min (half_pos hB) (by positivity)
  have hτ_lt : ∀ n, τ n < B := fun n ↦ (min_le_left _ _).trans_lt (by linarith)
  have hτ_lim : Tendsto τ atTop (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hτ_pos⟩
    have h1 : Tendsto τ atTop (nhds (min (B / 2) 0)) :=
      tendsto_const_nhds.min (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [min_eq_right (half_pos hB).le] at h1
  have hr_open : ContinuousOn (fun p : ℝ × ℝ ↦ chRho ρ₀ ν p.1 p.2)
      (Ioc 0 B ×ˢ Ioc (-B) B) :=
    (continuousOn_chRho hmeas hmem hν).mono fun p hp ↦ ⟨hp.1.1, trivial⟩
  have htail : ∀ (G : ℝ → ℝ → ℝ),
      ContinuousOn (Function.uncurry G) (Ioc 0 B ×ˢ Ioc (-B) B) →
      (∀ t ∈ Ioc 0 B, ∀ u ∈ Ioc (-B) B, |G t u| ≤ M) →
      Tendsto (fun n ↦ ∫ t in τ n..B, ∫ u in -B..B, G t u) atTop
        (nhds (∫ t in (0 : ℝ)..B, ∫ u in -B..B, G t u)) := fun G hGc hGbd ↦ by
    have hprod_fin : (volume.prod volume) (Ioc 0 B ×ˢ Ioc (-B) B) ≠ ∞ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
    have hInt : Integrable (Function.uncurry G)
        ((volume.restrict (Ioc 0 B)).prod (volume.restrict (Ioc (-B) B))) := by
      rw [Measure.prod_restrict]
      refine (integrableOn_const (C := M) (hs := hprod_fin)).mono'
        (hGc.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)) ?_
      refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
        (ae_of_all _ fun p hp ↦ ?_)
      rw [Real.norm_eq_abs]; exact hGbd p.1 hp.1 p.2 hp.2
    have houter : IntervalIntegrable (fun t ↦ ∫ u in -B..B, G t u) volume 0 B := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le]
      have h1 : IntegrableOn (fun t ↦ ∫ u in Ioc (-B) B, G t u) (Ioc 0 B) volume :=
        hInt.integral_prod_left
      simpa [intervalIntegral.integral_of_le (by linarith : -B ≤ B)] using h1
    have hdiff : ∀ n, |(∫ t in τ n..B, ∫ u in -B..B, G t u) -
        (∫ t in (0 : ℝ)..B, ∫ u in -B..B, G t u)| ≤ τ n * (2 * B * M) := fun n ↦ by
      have hτ_mem : τ n ∈ uIcc (0 : ℝ) B := by
        rw [uIcc_of_le hB.le]; exact ⟨(hτ_pos n).le, (hτ_lt n).le⟩
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (houter.mono_set (uIcc_subset_uIcc_left hτ_mem))
        (houter.mono_set (uIcc_subset_uIcc_right hτ_mem))
      have heq : (∫ t in τ n..B, ∫ u in -B..B, G t u) -
          (∫ t in (0 : ℝ)..B, ∫ u in -B..B, G t u) =
          -(∫ t in (0 : ℝ)..τ n, ∫ u in -B..B, G t u) := by linarith
      rw [heq, abs_neg, intervalIntegral.integral_of_le (hτ_pos n).le]
      have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 (τ n))
        (f := fun t ↦ ∫ u in -B..B, G t u)
        (C := 2 * B * M) measure_Ioc_lt_top fun t ht ↦ ?_
      · rw [Real.norm_eq_abs, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (hτ_pos n).le] at hnorm
        exact hnorm.trans_eq (by ring)
      · rw [intervalIntegral.integral_of_le (by linarith)]
        have hinner := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (-B) B)
          (f := G t) (C := M) measure_Ioc_lt_top fun u hu ↦ by
            rw [Real.norm_eq_abs]
            exact hGbd t ⟨ht.1, ht.2.trans (hτ_lt n).le⟩ u hu
        rw [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at hinner
        exact hinner.trans_eq (by ring)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [Real.norm_eq_abs] using hdiff n) ?_
    have hlim0 : Tendsto (fun n ↦ τ n * (2 * B * M)) atTop (nhds (0 * (2 * B * M))) :=
      (tendsto_nhds_of_tendsto_nhdsWithin hτ_lim).mul_const (2 * B * M)
    simpa using hlim0
  have hlim1 := htail (fun t u ↦ |chRho ρ₀ ν t u - k| * φt (t, u))
    (((hr_open.sub continuousOn_const).abs).mul hφt_c.continuousOn) fun t ht u hu ↦ by
      rw [abs_mul, abs_abs]
      have hr_m := chRho_mem_Icc_of_continuous hcont hmem hν ht.1 u
      have h1 : |chRho ρ₀ ν t u - k| ≤ 1 := abs_le.mpr
        ⟨by linarith [hr_m.1, hk.2], by linarith [hr_m.2, hk.1]⟩
      have h2 := (hM_ge t ⟨ht.1.le, ht.2⟩ u ⟨hu.1.le, hu.2⟩).2.1
      nlinarith [abs_nonneg (φt (t, u))]
  have hlim2 := htail (fun t u ↦ kruzhkovEntropyFlux k (chRho ρ₀ ν t u) * φu (t, u))
    (((continuous_kruzhkovEntropyFlux k).comp_continuousOn hr_open).mul hφu_c.continuousOn)
    fun t ht u hu ↦ by
      rw [abs_mul]
      have h1 := abs_kruzhkovEntropyFlux_le_one hk
        (chRho_mem_Icc_of_continuous hcont hmem hν ht.1 u)
      have h2 := (hM_ge t ⟨ht.1.le, ht.2⟩ u ⟨hu.1.le, hu.2⟩).2.2.1
      nlinarith [abs_nonneg (φu (t, u))]
  have hlim4 : Tendsto (fun n ↦ ν * ∫ t in τ n..B, ∫ u in -B..B,
      |chRho ρ₀ ν t u - k| * φuu (t, u)) atTop
      (nhds (ν * ∫ t in (0 : ℝ)..B, ∫ u in -B..B, |chRho ρ₀ ν t u - k| * φuu (t, u))) :=
    Tendsto.const_mul ν (htail (fun t u ↦ |chRho ρ₀ ν t u - k| * φuu (t, u))
      (((hr_open.sub continuousOn_const).abs).mul hφuu_c.continuousOn) fun t ht u hu ↦ by
        rw [abs_mul, abs_abs]
        have hr_m := chRho_mem_Icc_of_continuous hcont hmem hν ht.1 u
        have h1 : |chRho ρ₀ ν t u - k| ≤ 1 := abs_le.mpr
          ⟨by linarith [hr_m.1, hk.2], by linarith [hr_m.2, hk.1]⟩
        have h2 := (hM_ge t ⟨ht.1.le, ht.2⟩ u ⟨hu.1.le, hu.2⟩).2.2.2
        nlinarith [abs_nonneg (φuu (t, u))])
  have hlim3 : Tendsto (fun n ↦ ∫ u in -B..B,
      |chRho ρ₀ ν (τ n) u - k| * φ (τ n, u)) atTop
      (nhds (∫ u in -B..B, |ρ₀ u - k| * φ (0, u))) := by
    refine tendsto_box_integral_1d (by linarith) (C := M)
      (fun n ↦ ((((hr_open.sub continuousOn_const).abs).mul hφ.continuous.continuousOn).comp
        (continuousOn_const.prodMk continuousOn_id)
        (fun (u : ℝ) (hu : u ∈ Ioc (-B) B) ↦
          ⟨⟨hτ_pos n, (hτ_lt n).le⟩, hu⟩)).aestronglyMeasurable measurableSet_Ioc)
      (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦ ?_))
      (ae_of_all _ fun u ↦ ?_)
    · rw [abs_mul, abs_abs]
      have hr_m := chRho_mem_Icc_of_continuous hcont hmem hν (hτ_pos n) u
      have h1 : |chRho ρ₀ ν (τ n) u - k| ≤ 1 := abs_le.mpr
        ⟨by linarith [hr_m.1, hk.2], by linarith [hr_m.2, hk.1]⟩
      have h2 := (hM_ge (τ n) ⟨(hτ_pos n).le, (hτ_lt n).le⟩ u ⟨hu.1.le, hu.2⟩).1
      nlinarith [abs_nonneg (φ (τ n, u))]
    · have h1 := ((tendsto_chRho_zero hcont hmem hν u).comp hτ_lim).sub_const k |>.abs
      have h2 : Tendsto (fun n ↦ φ (τ n, u)) atTop (nhds (φ (0, u))) :=
        (hφ.continuous.tendsto (0, u)).comp
          ((tendsto_nhds_of_tendsto_nhdsWithin hτ_lim).prodMk_nhds tendsto_const_nhds)
      exact h1.mul h2
  exact ge_of_tendsto (((hlim1.add hlim2).add hlim3).add hlim4) (Eventually.of_forall fun n ↦
    viscous_kruzhkov_t0 hcont hmem hν (hτ_pos n) (hτ_lt n) hk hφ hφ_nn hbox)

private lemma isKruzhkovEntropySolution_of_continuous {ρ₀ : ℝ → ℝ}
    (hcont : Continuous ρ₀) (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) :
    IsKruzhkovEntropySolution ρ₀ (burgersHopfLaxDensity ρ₀) := by
  have hmeas : Measurable ρ₀ := hcont.measurable
  refine ⟨hmeas, hmem, measurable_burgersHopfLaxDensity hmeas hmem,
    fun t u _ ↦ burgersHopfLaxDensity_mem_Icc hmeas hmem t u,
    fun u ↦ burgersHopfLaxDensity_zero ρ₀ u, fun k hk φ hφ hsupp hφ_nn ↦ ?_⟩
  obtain ⟨B, hB, hbox⟩ := exists_box_of_hasCompactSupport hsupp
  rw [kruzhkov_box_eq_full (measurable_burgersHopfLaxDensity hmeas hmem)
    (fun t u _ ↦ burgersHopfLaxDensity_mem_Icc hmeas hmem t u) hk hφ hB hbox]
  obtain ⟨M, _, hM_ge⟩ := exists_testFun_bound hφ 0 B B
  let φt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
  let φu : ℝ × ℝ → ℝ := fun p ↦ deriv (fun v ↦ φ (p.1, v)) p.2
  let φuu : ℝ × ℝ → ℝ := fun p ↦ deriv (fun v ↦ deriv (fun w ↦ φ (p.1, w)) v) p.2
  have hae_lim : ∀ t : ℝ, 0 < t → ∀ᵐ u ∂volume,
      Tendsto (fun n : ℕ ↦ chRho ρ₀ (1 / ((n : ℝ) + 1)) t u) atTop
        (nhds (burgersHopfLaxDensity ρ₀ t u)) := fun t ht ↦ by
    have hcnt : {u : ℝ | ¬ ContinuousAt (burgersRightMaximizer ρ₀ t) u}.Countable :=
      (monotone_burgersRightMaximizer hmeas hmem ht).countable_not_continuousAt
    filter_upwards [hcnt.ae_notMem volume] with u hu
    exact tendsto_chRho_of_continuousAt hmeas hmem ht (not_not.mp hu)
  have hIoc_sub : Ioc (0 : ℝ) B ×ˢ Ioc (-B) B ⊆ Ioi (0 : ℝ) ×ˢ univ :=
    fun p hp ↦ ⟨hp.1.1, trivial⟩
  have hlim1 : Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..B, ∫ u in -B..B,
      |chRho ρ₀ (1 / ((n : ℝ) + 1)) t u - k| * φt (t, u)) atTop
      (nhds (∫ t in (0 : ℝ)..B, ∫ u in -B..B,
        |burgersHopfLaxDensity ρ₀ t u - k| * φt (t, u))) := by
    refine tendsto_box_integral_2d hB.le (by linarith) (C := M)
      (fun n ↦ ((((continuousOn_chRho hmeas hmem (by positivity)).mono hIoc_sub).sub
        continuousOn_const).abs.mul
        (contDiff_deriv_fst hφ).continuous.continuousOn).aestronglyMeasurable
        (measurableSet_Ioc.prod measurableSet_Ioc))
      (fun n t ht u hu ↦ ?_)
      (fun t ht ↦ (ae_restrict_of_ae (hae_lim t ht.1)).mono fun u hu ↦
        ((hu.sub_const k).abs).mul_const _)
    rw [abs_mul, abs_abs]
    have hr_m := chRho_mem_Icc_of_continuous hcont hmem
      (ν := 1 / ((n : ℝ) + 1)) (by positivity) ht.1 u
    have h1 : |chRho ρ₀ (1 / ((n : ℝ) + 1)) t u - k| ≤ 1 := abs_le.mpr
      ⟨by linarith [hr_m.1, hk.2], by linarith [hr_m.2, hk.1]⟩
    have h2 := (hM_ge t ⟨ht.1.le, ht.2⟩ u ⟨hu.1.le, hu.2⟩).2.1
    nlinarith [abs_nonneg (φt (t, u))]
  have hlim2 : Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..B, ∫ u in -B..B,
      kruzhkovEntropyFlux k (chRho ρ₀ (1 / ((n : ℝ) + 1)) t u) * φu (t, u)) atTop
      (nhds (∫ t in (0 : ℝ)..B, ∫ u in -B..B,
        kruzhkovEntropyFlux k (burgersHopfLaxDensity ρ₀ t u) * φu (t, u))) := by
    refine tendsto_box_integral_2d hB.le (by linarith) (C := M)
      (fun n ↦ ((((continuous_kruzhkovEntropyFlux k).comp_continuousOn
        ((continuousOn_chRho hmeas hmem (by positivity)).mono hIoc_sub)).mul
        (contDiff_deriv_snd hφ).continuous.continuousOn)).aestronglyMeasurable
        (measurableSet_Ioc.prod measurableSet_Ioc))
      (fun n t ht u hu ↦ ?_)
      (fun t ht ↦ (ae_restrict_of_ae (hae_lim t ht.1)).mono fun u hu ↦
        (((continuous_kruzhkovEntropyFlux k).tendsto _).comp hu).mul_const _)
    rw [abs_mul]
    have h1 := abs_kruzhkovEntropyFlux_le_one hk
      (chRho_mem_Icc_of_continuous hcont hmem
        (ν := 1 / ((n : ℝ) + 1)) (by positivity) ht.1 u)
    have h2 := (hM_ge t ⟨ht.1.le, ht.2⟩ u ⟨hu.1.le, hu.2⟩).2.2.1
    nlinarith [abs_nonneg (φu (t, u))]
  have hlim4 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) *
      ∫ t in (0 : ℝ)..B, ∫ u in -B..B,
        |chRho ρ₀ (1 / ((n : ℝ) + 1)) t u - k| * φuu (t, u)) atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (2 * B ^ 2 * M))
      (fun n ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [intervalIntegral.integral_of_le hB.le]
      have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 B)
        (f := fun t ↦ ∫ u in -B..B,
          |chRho ρ₀ (1 / ((n : ℝ) + 1)) t u - k| * φuu (t, u))
        (C := 2 * B * M) measure_Ioc_lt_top fun t ht ↦ ?_
      · rw [Real.norm_eq_abs, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hB.le] at hnorm
        exact hnorm.trans_eq (by ring)
      · rw [intervalIntegral.integral_of_le (by linarith)]
        have hinner := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (-B) B)
          (f := fun u ↦ |chRho ρ₀ (1 / ((n : ℝ) + 1)) t u - k| * φuu (t, u))
          (C := M) measure_Ioc_lt_top fun u hu ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_abs]
            have hr_m := chRho_mem_Icc_of_continuous hcont hmem
              (ν := 1 / ((n : ℝ) + 1)) (by positivity) ht.1 u
            have h1 : |chRho ρ₀ (1 / ((n : ℝ) + 1)) t u - k| ≤ 1 := abs_le.mpr
              ⟨by linarith [hr_m.1, hk.2], by linarith [hr_m.2, hk.1]⟩
            have h2 := (hM_ge t ⟨ht.1.le, ht.2⟩ u ⟨hu.1.le, hu.2⟩).2.2.2
            nlinarith [abs_nonneg (φuu (t, u))]
        rw [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at hinner
        exact hinner.trans_eq (by ring)
    · have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (2 * B ^ 2 * M))
          atTop (nhds (0 * (2 * B ^ 2 * M))) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 * B ^ 2 * M)
      simpa using h0
  have htot := ((hlim1.add hlim2).add
    (tendsto_const_nhds (x := ∫ u in -B..B, |ρ₀ u - k| * φ (0, u)))).add hlim4
  rw [add_zero] at htot
  exact ge_of_tendsto htot (Eventually.of_forall fun n ↦
    viscous_kruzhkov_zero hcont hmem (by positivity) hB hk hφ hφ_nn hbox)

end ContinuousInitial

/-! ### 4. Smooth Mollification to General Measurable Initial Data -/

section Mollification

private noncomputable def mollifyBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := one_div_lt_one_div_of_lt (by positivity) (by linarith)

private noncomputable def mollifyRho (ρ₀ : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  (mollifyBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ₀

private lemma locallyIntegrable_of_mem_Icc {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) : LocallyIntegrable ρ₀ volume := by
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  refine (integrableOn_const (hs := hK.measure_lt_top.ne) (C := (1 : ℝ))).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hmem u).1]
  exact (hmem u).2

private lemma continuous_mollifyRho {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) (n : ℕ) : Continuous (mollifyRho ρ₀ n) :=
  ((mollifyBump n).hasCompactSupport_normed).continuous_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (mollifyBump n).continuous_normed
    (locallyIntegrable_of_mem_Icc hmeas hmem)

private lemma mollifyRho_mem_Icc {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) (n : ℕ) (u : ℝ) :
    mollifyRho ρ₀ n u ∈ Icc (0 : ℝ) 1 := by
  dsimp only [mollifyRho]
  rw [convolution_def]
  have hω_int : Integrable (fun t ↦ (mollifyBump n).normed volume t) volume :=
    (mollifyBump n).continuous_normed.integrable_of_hasCompactSupport
      (mollifyBump n).hasCompactSupport_normed
  have hprod_int :
      Integrable (fun t ↦ (mollifyBump n).normed volume t * ρ₀ (u - t)) volume := by
    refine hω_int.mono'
      (((mollifyBump n).continuous_normed.measurable.mul
        (hmeas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((mollifyBump n).nonneg_normed t),
      abs_of_nonneg (hmem (u - t)).1]
    exact mul_le_of_le_one_right ((mollifyBump n).nonneg_normed t) (hmem (u - t)).2
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  constructor
  · exact integral_nonneg fun t ↦ mul_nonneg ((mollifyBump n).nonneg_normed t) (hmem (u - t)).1
  · calc ∫ t : ℝ, (mollifyBump n).normed volume t * ρ₀ (u - t)
        ≤ ∫ t : ℝ, (mollifyBump n).normed volume t :=
          integral_mono hprod_int hω_int fun t ↦
            mul_le_of_le_one_right ((mollifyBump n).nonneg_normed t) (hmem (u - t)).2
      _ = 1 := (mollifyBump n).integral_normed

private lemma ae_tendsto_mollifyRho {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ u ∂volume, Tendsto (fun n ↦ mollifyRho ρ₀ n u) atTop (nhds (ρ₀ u)) := by
  refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) ?_ ?_
    (locallyIntegrable_of_mem_Icc hmeas hmem)
  · simpa [mollifyBump] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · refine Eventually.of_forall fun n ↦ ?_
    dsimp only [mollifyBump]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp [hpos.ne']; linarith

private lemma tendsto_burgersHopfLaxPotential_mollifyRho {ρ₀ : ℝ → ℝ}
    (hmeas : Measurable ρ₀) (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t)
    (x : ℝ) :
    Tendsto (fun n ↦ burgersHopfLaxPotential (mollifyRho ρ₀ n) t x) atTop
      (nhds (burgersHopfLaxPotential ρ₀ t x)) := by
  set R : ℝ := |x| + t + 1
  have hR : 0 < R := by positivity
  have hL1 :
      Tendsto (fun n ↦ ∫ u in -R..R, |mollifyRho ρ₀ n u - ρ₀ u|) atTop (nhds 0) := by
    have hlim := tendsto_box_integral_1d (a := -R) (b := R) (C := 1) (by linarith)
      (F := fun n u ↦ |mollifyRho ρ₀ n u - ρ₀ u|) (G := fun _ ↦ (0 : ℝ))
      (fun n ↦ (continuous_abs.measurable.comp
        ((continuous_mollifyRho hmeas hmem n).measurable.sub hmeas)).aestronglyMeasurable)
      (fun n ↦ ae_of_all _ fun u ↦ by
        rw [abs_abs]
        have hm := mollifyRho_mem_Icc hmeas hmem n u
        exact abs_le.mpr ⟨by linarith [hm.1, (hmem u).2], by linarith [hm.2, (hmem u).1]⟩)
      ((ae_restrict_of_ae (ae_tendsto_mollifyRho hmeas hmem)).mono fun u hu ↦ by
        simpa [sub_self, abs_zero] using (hu.sub_const (ρ₀ u)).abs)
    simpa using hlim
  have hU_unif : ∀ n y, y ∈ Icc (-R) R →
      |burgersInitialPotential (mollifyRho ρ₀ n) y - burgersInitialPotential ρ₀ y| ≤
        ∫ u in -R..R, |mollifyRho ρ₀ n u - ρ₀ u| := fun n y hy ↦ by
    have hmn := (continuous_mollifyRho hmeas hmem n).measurable
    have hmemn := mollifyRho_mem_Icc hmeas hmem n
    have hi1 : IntervalIntegrable (mollifyRho ρ₀ n) volume 0 y := by
      have h : IntegrableOn (mollifyRho ρ₀ n) (uIcc 0 y) volume :=
        (integrableOn_const (C := (1 : ℝ))
          (hs := isCompact_uIcc.measure_lt_top.ne)).mono' hmn.aestronglyMeasurable
          (ae_of_all _ fun u ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hmemn u).1]; exact (hmemn u).2)
      exact ⟨h.mono_set (Ioc_subset_Icc_self.trans Icc_subset_uIcc),
        h.mono_set (Ioc_subset_Icc_self.trans Icc_subset_uIcc')⟩
    have hi2 : IntervalIntegrable ρ₀ volume 0 y := by
      have h : IntegrableOn ρ₀ (uIcc 0 y) volume :=
        (integrableOn_const (C := (1 : ℝ))
          (hs := isCompact_uIcc.measure_lt_top.ne)).mono' hmeas.aestronglyMeasurable
          (ae_of_all _ fun u ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hmem u).1]; exact (hmem u).2)
      exact ⟨h.mono_set (Ioc_subset_Icc_self.trans Icc_subset_uIcc),
        h.mono_set (Ioc_subset_Icc_self.trans Icc_subset_uIcc')⟩
    rw [burgersInitialPotential_def, burgersInitialPotential_def,
      ← intervalIntegral.integral_sub hi1 hi2]
    have habs_int :
        IntegrableOn (fun u ↦ |mollifyRho ρ₀ n u - ρ₀ u|) (Ioc (-R) R) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
        (continuous_abs.measurable.comp (hmn.sub hmeas)).aestronglyMeasurable
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_le.mpr ⟨by linarith [(hmemn u).1, (hmem u).2],
        by linarith [(hmemn u).2, (hmem u).1]⟩
    have hrew : |∫ u in (0 : ℝ)..y, (mollifyRho ρ₀ n u - ρ₀ u)| =
        |∫ u in Ioc (min 0 y) (max 0 y), (mollifyRho ρ₀ n u - ρ₀ u)| := by
      rw [← intervalIntegral.integral_of_le min_le_max]
      rcases le_total 0 y with h0y | hy0
      · rw [min_eq_left h0y, max_eq_right h0y]
      · rw [min_eq_right hy0, max_eq_left hy0, intervalIntegral.integral_symm, abs_neg]
    have hsub : Ioc (min 0 y) (max 0 y) ⊆ Ioc (-R) R := fun u hu ↦
      ⟨lt_of_le_of_lt (le_min (by linarith) hy.1) hu.1,
        le_trans hu.2 (max_le hR.le hy.2)⟩
    rw [hrew, intervalIntegral.integral_of_le (by linarith)]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_mono_set habs_int (ae_of_all _ fun _ ↦ abs_nonneg _) hsub.eventuallySubset)
  have hdiff : ∀ n, |burgersHopfLaxPotential (mollifyRho ρ₀ n) t x -
      burgersHopfLaxPotential ρ₀ t x| ≤
      ∫ u in -R..R, |mollifyRho ρ₀ n u - ρ₀ u| := fun n ↦ by
    have hmn := (continuous_mollifyRho hmeas hmem n).measurable
    have hmemn := mollifyRho_mem_Icc hmeas hmem n
    obtain ⟨y₁, hy₁_mem, hy₁_eq⟩ :=
      exists_maximizer_burgersHopfLaxPotential hmn hmemn ht x
    obtain ⟨y₂, hy₂_mem, hy₂_eq⟩ :=
      exists_maximizer_burgersHopfLaxPotential hmeas hmem ht x
    have hy₁R : y₁ ∈ Icc (-R) R :=
      ⟨(by linarith [neg_le_abs x] : -R ≤ x - t).trans hy₁_mem.1,
        hy₁_mem.2.trans (by linarith [le_abs_self x])⟩
    have hy₂R : y₂ ∈ Icc (-R) R :=
      ⟨(by linarith [neg_le_abs x] : -R ≤ x - t).trans hy₂_mem.1,
        hy₂_mem.2.trans (by linarith [le_abs_self x])⟩
    have hle1 : burgersHopfLaxPotential (mollifyRho ρ₀ n) t x -
        burgersHopfLaxPotential ρ₀ t x ≤ ∫ u in -R..R, |mollifyRho ρ₀ n u - ρ₀ u| := by
      have hup := hopfLaxObj_le_burgersHopfLaxPotential hmeas hmem ht x y₁
      have hU := (abs_le.mp (hU_unif n y₁ hy₁R)).2
      linarith
    have hle2 : burgersHopfLaxPotential ρ₀ t x -
        burgersHopfLaxPotential (mollifyRho ρ₀ n) t x ≤
        ∫ u in -R..R, |mollifyRho ρ₀ n u - ρ₀ u| := by
      have hup := hopfLaxObj_le_burgersHopfLaxPotential hmn hmemn ht x y₂
      have hU := (abs_le.mp (hU_unif n y₂ hy₂R)).1
      linarith
    exact abs_le.mpr ⟨by linarith, hle1⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ by simpa [Real.norm_eq_abs] using hdiff n) hL1

/-- For every measurable initial density $\rho_0 : \mathbb{R} \to [0, 1]$, the explicit
Hopf–Lax density `burgersHopfLaxDensity ρ₀` is a Kruzhkov entropy weak solution of
$\partial_t \rho + \partial_u(\rho(1 - \rho)) = 0$. -/
theorem isKruzhkovEntropySolution_burgersHopfLaxDensity {ρ₀ : ℝ → ℝ}
    (hmeas : Measurable ρ₀) (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) :
    IsKruzhkovEntropySolution ρ₀ (burgersHopfLaxDensity ρ₀) := by
  refine ⟨hmeas, hmem, measurable_burgersHopfLaxDensity hmeas hmem,
    fun t u _ ↦ burgersHopfLaxDensity_mem_Icc hmeas hmem t u,
    fun u ↦ burgersHopfLaxDensity_zero ρ₀ u, fun k hk φ hφ hsupp hφ_nn ↦ ?_⟩
  obtain ⟨B, hB, hbox⟩ := exists_box_of_hasCompactSupport hsupp
  rw [kruzhkov_box_eq_full (measurable_burgersHopfLaxDensity hmeas hmem)
    (fun t u _ ↦ burgersHopfLaxDensity_mem_Icc hmeas hmem t u) hk hφ hB hbox]
  let φt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
  let φu : ℝ × ℝ → ℝ := fun p ↦ deriv (fun v ↦ φ (p.1, v)) p.2
  have hφt_c := (contDiff_deriv_fst hφ).continuous
  have hφu_c := (contDiff_deriv_snd hφ).continuous
  obtain ⟨M, _, hM_ge⟩ := exists_testFun_bound hφ 0 B B
  have hbox_n : ∀ n : ℕ, 0 ≤
      (∫ t in (0 : ℝ)..B, ∫ u in -B..B,
        |burgersHopfLaxDensity (mollifyRho ρ₀ n) t u - k| * φt (t, u)) +
      (∫ t in (0 : ℝ)..B, ∫ u in -B..B,
        kruzhkovEntropyFlux k (burgersHopfLaxDensity (mollifyRho ρ₀ n) t u) * φu (t, u)) +
      (∫ u in -B..B, |mollifyRho ρ₀ n u - k| * φ (0, u)) := fun n ↦ by
    have hsol := isKruzhkovEntropySolution_of_continuous (continuous_mollifyRho hmeas hmem n)
      (mollifyRho_mem_Icc hmeas hmem n)
    have hineq := hsol.2.2.2.2.2 k hk φ hφ hsupp hφ_nn
    rwa [kruzhkov_box_eq_full
      (measurable_burgersHopfLaxDensity (continuous_mollifyRho hmeas hmem n).measurable
        (mollifyRho_mem_Icc hmeas hmem n))
      (fun t u _ ↦ burgersHopfLaxDensity_mem_Icc (continuous_mollifyRho hmeas hmem n).measurable
        (mollifyRho_mem_Icc hmeas hmem n) t u) hk hφ hB hbox] at hineq
  have hae_lim : ∀ t : ℝ, 0 < t → ∀ᵐ u ∂volume,
      Tendsto (fun n : ℕ ↦ burgersHopfLaxDensity (mollifyRho ρ₀ n) t u) atTop
        (nhds (burgersHopfLaxDensity ρ₀ t u)) := fun t ht ↦ by
    have hcnt : {u : ℝ | ¬ ContinuousAt (burgersRightMaximizer ρ₀ t) u}.Countable :=
      (monotone_burgersRightMaximizer hmeas hmem ht).countable_not_continuousAt
    filter_upwards [hcnt.ae_notMem volume] with u hu
    refine tendsto_of_monotone_slope_squeeze hmeas hmem ht (not_not.mp hu)
      (Useq := fun n x ↦ burgersHopfLaxPotential (mollifyRho ρ₀ n) t x)
      (rseq := fun n x ↦ burgersHopfLaxDensity (mollifyRho ρ₀ n) t x) ?_ ?_ ?_
    · intro n x₁ x₂ hx
      have hmn := (continuous_mollifyRho hmeas hmem n).measurable
      have hmemn := mollifyRho_mem_Icc hmeas hmem n
      have hmon := monotone_burgersRightMaximizer hmn hmemn ht hx
      have h1 : burgersHopfLaxDensity (mollifyRho ρ₀ n) t x₁ + x₁ / (2 * t) =
          1 / 2 + burgersRightMaximizer (mollifyRho ρ₀ n) t x₁ / (2 * t) := by
        rw [burgersHopfLaxDensity_def, ite_eq_left ht]; field_simp [ht.ne']; ring
      have h2 : burgersHopfLaxDensity (mollifyRho ρ₀ n) t x₂ + x₂ / (2 * t) =
          1 / 2 + burgersRightMaximizer (mollifyRho ρ₀ n) t x₂ / (2 * t) := by
        rw [burgersHopfLaxDensity_def, ite_eq_left ht]; field_simp [ht.ne']; ring
      dsimp only
      rw [h1, h2]
      linarith [div_le_div_of_nonneg_right hmon (by positivity : (0 : ℝ) ≤ 2 * t)]
    · intro n a b _
      exact burgersHopfLaxPotential_sub_eq_intervalIntegral
        (continuous_mollifyRho hmeas hmem n).measurable (mollifyRho_mem_Icc hmeas hmem n)
        ht a b
    · intro z
      exact tendsto_burgersHopfLaxPotential_mollifyRho hmeas hmem ht z
  have hlim1 : Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..B, ∫ u in -B..B,
      |burgersHopfLaxDensity (mollifyRho ρ₀ n) t u - k| * φt (t, u)) atTop
      (nhds (∫ t in (0 : ℝ)..B, ∫ u in -B..B,
        |burgersHopfLaxDensity ρ₀ t u - k| * φt (t, u))) := by
    refine tendsto_box_integral_2d hB.le (by linarith) (C := M)
      (fun n ↦ (continuous_abs.measurable.comp
        ((measurable_burgersHopfLaxDensity (continuous_mollifyRho hmeas hmem n).measurable
          (mollifyRho_mem_Icc hmeas hmem n)).sub measurable_const)).mul
        hφt_c.measurable |>.aestronglyMeasurable)
      (fun n t ht u hu ↦ ?_)
      (fun t ht ↦ (ae_restrict_of_ae (hae_lim t ht.1)).mono fun u hu ↦
        ((hu.sub_const k).abs).mul_const _)
    rw [abs_mul, abs_abs]
    have hr_m := burgersHopfLaxDensity_mem_Icc (continuous_mollifyRho hmeas hmem n).measurable
      (mollifyRho_mem_Icc hmeas hmem n) t u
    have h1 : |burgersHopfLaxDensity (mollifyRho ρ₀ n) t u - k| ≤ 1 := abs_le.mpr
      ⟨by linarith [hr_m.1, hk.2], by linarith [hr_m.2, hk.1]⟩
    have h2 := (hM_ge t ⟨ht.1.le, ht.2⟩ u ⟨hu.1.le, hu.2⟩).2.1
    nlinarith [abs_nonneg (φt (t, u))]
  have hlim2 : Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..B, ∫ u in -B..B,
      kruzhkovEntropyFlux k (burgersHopfLaxDensity (mollifyRho ρ₀ n) t u) * φu (t, u)) atTop
      (nhds (∫ t in (0 : ℝ)..B, ∫ u in -B..B,
        kruzhkovEntropyFlux k (burgersHopfLaxDensity ρ₀ t u) * φu (t, u))) := by
    refine tendsto_box_integral_2d hB.le (by linarith) (C := M)
      (fun n ↦ (((continuous_kruzhkovEntropyFlux k).measurable.comp
        (measurable_burgersHopfLaxDensity (continuous_mollifyRho hmeas hmem n).measurable
          (mollifyRho_mem_Icc hmeas hmem n))).mul hφu_c.measurable).aestronglyMeasurable)
      (fun n t ht u hu ↦ ?_)
      (fun t ht ↦ (ae_restrict_of_ae (hae_lim t ht.1)).mono fun u hu ↦
        (((continuous_kruzhkovEntropyFlux k).tendsto _).comp hu).mul_const _)
    rw [abs_mul]
    have h1 := abs_kruzhkovEntropyFlux_le_one hk
      (burgersHopfLaxDensity_mem_Icc (continuous_mollifyRho hmeas hmem n).measurable
        (mollifyRho_mem_Icc hmeas hmem n) t u)
    have h2 := (hM_ge t ⟨ht.1.le, ht.2⟩ u ⟨hu.1.le, hu.2⟩).2.2.1
    nlinarith [abs_nonneg (φu (t, u))]
  have hlim3 : Tendsto (fun n : ℕ ↦ ∫ u in -B..B,
      |mollifyRho ρ₀ n u - k| * φ (0, u)) atTop
      (nhds (∫ u in -B..B, |ρ₀ u - k| * φ (0, u))) := by
    refine tendsto_box_integral_1d (by linarith) (C := M)
      (fun n ↦ ((continuous_abs.measurable.comp
        ((continuous_mollifyRho hmeas hmem n).measurable.sub measurable_const)).mul
        (hφ.continuous.measurable.comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
      (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦ ?_))
      ((ae_restrict_of_ae (ae_tendsto_mollifyRho hmeas hmem)).mono fun u hu ↦
        ((hu.sub_const k).abs).mul_const _)
    rw [abs_mul, abs_abs]
    have hr_m := mollifyRho_mem_Icc hmeas hmem n u
    have h1 : |mollifyRho ρ₀ n u - k| ≤ 1 := abs_le.mpr
      ⟨by linarith [hr_m.1, hk.2], by linarith [hr_m.2, hk.1]⟩
    have h2 := (hM_ge 0 ⟨le_rfl, hB.le⟩ u ⟨hu.1.le, hu.2⟩).1
    nlinarith [abs_nonneg (φ (0, u))]
  exact ge_of_tendsto ((hlim1.add hlim2).add hlim3) (Eventually.of_forall hbox_n)

end Mollification

end ProbabilityTheory
