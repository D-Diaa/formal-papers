module

public import PaperLib.Analysis.InnerFunctionRegularity.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.BesovSubharmonic
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.DiskSubharmonic
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.FiniteBlaschkeRegularity

/-!
# Forward Rescaling, Boundary-Defect Estimate, and Supercritical Besov Case

Establishes three core ingredients in the proof of the Verbitskiĭ–Jevtić–Girela–González–Jevtić
inner-function Besov rescaling theorem under standard Lean axioms:

1. **Forward rescaling for bounded analytic functions**: if $f$ is holomorphic on $\mathbb{D}$ with
   $\|f\| \le 1$, then $f \in B_\alpha^{p, q}(\mathbb{D})$ implies
   $f \in B_{\alpha / t}^{p t, q t}(\mathbb{D})$ for every $t > 1$.
2. **Radial boundary-defect estimate**: if $\Theta$ is an inner function in
   $B_{\alpha / t}^{p t, q t}(\mathbb{D})$ with $0 < \alpha < t$, then its continuous radial
   defect integral
   $\int_0^1 \bigl(\int_0^{2\pi} (1 - \|\Theta(r e^{i\theta})\|)^{p t}\,d\theta\bigr)^{q/p}
   (1 - r)^{-\alpha q - 1}\,dr$ is finite.
3. **Supercritical resolution ($\alpha p \ge 1$)**: finiteness of the defect integral for
   $\alpha p \ge 1$ forces $\Theta$ to stay bounded away from zero near $\partial\mathbb{D}$, hence
   to be a finite Blaschke product belonging to $B_\alpha^{p, q}(\mathbb{D})$.

## Main results

- `PaperLib.Analysis.InnerFunctionRegularity.memAnalyticBesovSpace_rescale_of_bounded`
- `PaperLib.Analysis.InnerFunctionRegularity.defect_integral_lt_top_of_memAnalyticBesovSpace_inner`
- `PaperLib.Analysis.InnerFunctionRegularity.memAnalyticBesovSpace_of_defect_lt_top_of_one_le_mul`

## References

- D. Girela, C. González, and M. Jevtić, *Inner functions in Lipschitz, Besov, and Sobolev spaces*,
  Abstr. Appl. Anal. 2011, Art. ID 626254. DOI: `10.1155/2011/626254`.
- J. B. Garnett, *Bounded Analytic Functions*, rev. 1st ed., Graduate Texts in Mathematics 236,
  Springer, 2007. DOI: `10.1007/0-387-49763-3`.
- J. Mashreghi, *Derivatives of Inner Functions*, Fields Institute Monographs 31, Springer, 2013.
  DOI: `10.1007/978-1-4614-5611-7`.
-/

public section

namespace PaperLib.Analysis.InnerFunctionRegularity

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal

private noncomputable abbrev ray (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_ray {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖ray r θ‖ = r := by
  rw [ray, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma ray_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    ray r θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_ray hr0]; exact hr1

/-! ### 1. Forward Rescaling for Bounded Analytic Functions -/

/-- Cauchy's estimate for the `m`-th derivative of a bounded holomorphic function on the disc. -/
private lemma norm_iteratedDeriv_le_of_norm_le_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (m : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖iteratedDeriv m f z‖ ≤ (Nat.factorial m : ℝ) * (2 : ℝ) ^ m * (1 - ‖z‖) ^ (-(m : ℝ)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  let ρ : ℝ := (1 - ‖z‖) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hsub : Metric.closedBall z ρ ⊆ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      simpa [sub_add_cancel] using norm_add_le (w - z) z
    dsimp [ρ] at hw; linarith
  have hcauchy := norm_iteratedDeriv_le_of_sphere_bound (n := m) (hf.mono hsub) hρ (M := 1)
    fun w hw ↦ hbound w (hsub (Metric.sphere_subset_closedBall hw))
  have hfac : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [div_le_iff₀ hfac] at hcauchy
  calc ‖iteratedDeriv m f z‖
      ≤ 1 / ρ ^ m * (Nat.factorial m : ℝ) := hcauchy
    _ = (Nat.factorial m : ℝ) * (2 : ℝ) ^ m * (1 - ‖z‖) ^ (-(m : ℝ)) := by
        rw [Real.rpow_neg h1z.le, Real.rpow_natCast]
        dsimp [ρ]; rw [div_pow]; field_simp [h1z.ne']

/-- **Forward Besov rescaling for bounded holomorphic functions**: if `f` is holomorphic on `𝔻`
with `‖f z‖ ≤ 1` and `f ∈ B_α^{p, q}(𝔻)`, then `f ∈ B_{α / t}^{p t, q t}(𝔻)` for every `t > 1`. -/
theorem memAnalyticBesovSpace_rescale_of_bounded {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {p q α t : ℝ} (hp : 0 < p) (hq : 0 < q) (hα : 0 < α) (ht : 1 < t)
    (hmem : Complex.MemAnalyticBesovSpace f α p q) :
    Complex.MemAnalyticBesovSpace f (α / t) (p * t) (q * t) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hpt : 0 < p * t := mul_pos hp ht0
  have hqt : 0 < q * t := mul_pos hq ht0
  have hαt : 0 < α / t := div_pos hα ht0
  let m : ℕ := Nat.floor α + 1
  have hmα : α < (m : ℝ) := by exact_mod_cast Nat.lt_floor_add_one α
  have hmαt : α / t < (m : ℝ) := (div_lt_self hα ht).trans hmα
  have hmem_m : besovIteratedDerivNormRpow f m α p q < ⊤ :=
    (analyticBesovNormRpow_lt_top_iff_besovIteratedDerivNormRpow_lt_top
      hf hα.le hp hq hmα).mp hmem.2.2.2.2
  let C : ℝ := (Nat.factorial m : ℝ) * (2 : ℝ) ^ m
  have hC0 : 0 < C := by positivity
  have hqp_eq : (q * t) / (p * t) = q / p := mul_div_mul_right q p ht0.ne'
  have hqp : 0 < q / p := div_pos hq hp
  have htm1 : 0 < t - 1 := sub_pos.mpr ht
  have hle : besovIteratedDerivNormRpow f m (α / t) (p * t) (q * t) ≤
      ENNReal.ofReal (C ^ (q * (t - 1))) * besovIteratedDerivNormRpow f m α p q := by
    rw [besovIteratedDerivNormRpow_def, besovIteratedDerivNormRpow_def,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
    have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
    have hmean_le : Complex.diskCircleMeanRpow (p * t) r (iteratedDeriv m f) ≤
        ENNReal.ofReal ((C * (1 - r) ^ (-(m : ℝ))) ^ (p * (t - 1))) *
          Complex.diskCircleMeanRpow p r (iteratedDeriv m f) := by
      rw [Complex.diskCircleMeanRpow_def, Complex.diskCircleMeanRpow_def, ← mul_assoc,
        mul_comm (ENNReal.ofReal ((C * (1 - r) ^ (-(m : ℝ))) ^ (p * (t - 1))))
          (ENNReal.ofReal (2 * Real.pi)⁻¹), mul_assoc]
      refine mul_le_mul_right ?_ (ENNReal.ofReal (2 * Real.pi)⁻¹)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hderiv_le : ‖iteratedDeriv m f (ray r θ)‖ ≤ C * (1 - r) ^ (-(m : ℝ)) := by
        have h1 := norm_iteratedDeriv_le_of_norm_le_one hf hbound m (ray_mem_ball hr.1.le hr.2 θ)
        rwa [norm_ray hr.1.le] at h1
      calc ‖iteratedDeriv m f (ray r θ)‖ ^ (p * t)
          = ‖iteratedDeriv m f (ray r θ)‖ ^ (p * (t - 1) + p) := by ring_nf
        _ = ‖iteratedDeriv m f (ray r θ)‖ ^ (p * (t - 1)) *
              ‖iteratedDeriv m f (ray r θ)‖ ^ p := by
            by_cases h0 : ‖iteratedDeriv m f (ray r θ)‖ = 0
            · rw [h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), zero_mul]
            · exact Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) _ _
        _ ≤ (C * (1 - r) ^ (-(m : ℝ))) ^ (p * (t - 1)) *
              ‖iteratedDeriv m f (ray r θ)‖ ^ p :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (norm_nonneg _) hderiv_le (by positivity))
              (Real.rpow_nonneg (norm_nonneg _) p)
    rw [hqp_eq]
    have hrpow_le : (Complex.diskCircleMeanRpow (p * t) r (iteratedDeriv m f)) ^ (q / p) ≤
        ENNReal.ofReal (C ^ (q * (t - 1))) *
          ENNReal.ofReal ((1 - r) ^ (-(m : ℝ) * (q * (t - 1)))) *
          (Complex.diskCircleMeanRpow p r (iteratedDeriv m f)) ^ (q / p) := by
      refine (ENNReal.rpow_le_rpow hmean_le hqp.le).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hqp.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) _) hqp.le,
        ← Real.rpow_mul (by positivity),
        show p * (t - 1) * (q / p) = q * (t - 1) by field_simp [hp.ne'],
        Real.mul_rpow hC0.le (Real.rpow_nonneg hr1.le _),
        ← Real.rpow_mul hr1.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg hC0.le _)]
    have hexp_mul : ENNReal.ofReal ((1 - r) ^ (-(m : ℝ) * (q * (t - 1)))) *
        ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α / t) * (q * t) - 1)) =
        ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α) * q - 1)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr1.le _), ← Real.rpow_add hr1]
      congr 2; field_simp [ht0.ne']; ring
    calc (Complex.diskCircleMeanRpow (p * t) r (iteratedDeriv m f)) ^ (q / p) *
            ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α / t) * (q * t) - 1))
        ≤ (ENNReal.ofReal (C ^ (q * (t - 1))) *
              ENNReal.ofReal ((1 - r) ^ (-(m : ℝ) * (q * (t - 1)))) *
              (Complex.diskCircleMeanRpow p r (iteratedDeriv m f)) ^ (q / p)) *
            ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α / t) * (q * t) - 1)) :=
          mul_le_mul_left hrpow_le _
      _ = ENNReal.ofReal (C ^ (q * (t - 1))) *
            ((Complex.diskCircleMeanRpow p r (iteratedDeriv m f)) ^ (q / p) *
              (ENNReal.ofReal ((1 - r) ^ (-(m : ℝ) * (q * (t - 1)))) *
                ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α / t) * (q * t) - 1)))) := by ring
      _ = ENNReal.ofReal (C ^ (q * (t - 1))) *
            ((Complex.diskCircleMeanRpow p r (iteratedDeriv m f)) ^ (q / p) *
              ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α) * q - 1))) := by rw [hexp_mul]
  rw [Complex.memAnalyticBesovSpace_iff]
  refine ⟨hf, hαt.le, hpt, hqt, ?_⟩
  exact (analyticBesovNormRpow_lt_top_iff_besovIteratedDerivNormRpow_lt_top
    hf hαt.le hpt hqt hmαt).mpr (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem_m))

/-! ### 2. Discrete Weighted Power Bounds and Radial Defect Integral -/

/-- Subadditivity of `x ↦ x ^ r` on `ℝ≥0∞` for `0 < r ≤ 1` over finite sums. -/
private lemma ennreal_sum_rpow_le_of_le_one {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑ i ∈ s, a i) ^ r ≤ ∑ i ∈ s, (a i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hr0]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hr0.le hr1).trans (add_le_add le_rfl ih)

/-- Positive real powers commute with suprema in `ℝ≥0∞`. -/
private lemma ennreal_iSup_rpow {ι : Sort*} (f : ι → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (⨆ i, f i) ^ r = ⨆ i, (f i) ^ r := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ENNReal.rpow_le_rpow (le_iSup f i) hr.le)
  have hinv : 0 < r⁻¹ := inv_pos.mpr hr
  have h1 : ⨆ i, f i ≤ (⨆ i, (f i) ^ r) ^ r⁻¹ := by
    refine iSup_le fun i ↦ ?_
    calc f i = ((f i) ^ r) ^ r⁻¹ := by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one]
      _ ≤ (⨆ j, (f j) ^ r) ^ r⁻¹ := ENNReal.rpow_le_rpow (le_iSup (fun j ↦ (f j) ^ r) i) hinv.le
  calc (⨆ i, f i) ^ r
      ≤ ((⨆ i, (f i) ^ r) ^ r⁻¹) ^ r := ENNReal.rpow_le_rpow h1 hr.le
    _ = ⨆ i, (f i) ^ r := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]

/-- Discrete weighted `rpow` bound for `∑' k, a k`: valid for all `r > 0` and `δ > 0`.
For `r ≤ 1` we use subadditivity `(∑' k, a k)^r ≤ ∑' k, (a k)^r`; for `r > 1` we apply Hölder's
inequality against the geometric weight `2^{-k δ}`. -/
private lemma ennreal_tsum_rpow_le_weighted {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ a : ℕ → ℝ≥0∞,
      (∑' k : ℕ, a k) ^ r ≤
        ENNReal.ofReal C * ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * δ * r)) * (a k) ^ r := by
  by_cases hr1 : r ≤ 1
  · refine ⟨1, zero_lt_one, fun a ↦ ?_⟩
    rw [ENNReal.ofReal_one, one_mul]
    have hsub : (∑' k : ℕ, a k) ^ r ≤ ∑' k : ℕ, (a k) ^ r := by
      rw [tsum_eq_iSup_sum, ennreal_iSup_rpow _ hr]
      refine iSup_le fun s ↦ ?_
      exact (ennreal_sum_rpow_le_of_le_one s a hr hr1).trans (sum_le_tsum s)
    refine hsub.trans (tsum_le_tsum fun k ↦ ?_)
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * δ * r)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by norm_num) (by positivity))
    simpa using mul_le_mul_left h1 ((a k) ^ r)
  · push Not at hr1
    let r' : ℝ := r / (r - 1)
    have hr' : 1 < r' := by
      dsimp [r']; rw [one_lt_div (sub_pos.mpr hr1)]; linarith
    have hconj : Real.HolderConjugate r r' := by
      rw [Real.holderConjugate_iff]
      refine ⟨hr1, ?_⟩
      dsimp [r']; field_simp [(sub_pos.mpr hr1).ne']; ring
    have hq_pos : 0 < (2 : ℝ) ^ (-δ * r') := by positivity
    have hq_lt : (2 : ℝ) ^ (-δ * r') < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
    let S : ℝ := (1 - (2 : ℝ) ^ (-δ * r'))⁻¹
    have hS_pos : 0 < S := inv_pos.mpr (sub_pos.mpr hq_lt)
    refine ⟨S ^ (r / r'), Real.rpow_pos_of_pos hS_pos _, fun a ↦ ?_⟩
    have hgeom : (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * δ)) ^ r') ≤
        ENNReal.ofReal S := by
      have hterm : ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * δ)) ^ r' =
          ENNReal.ofReal (((2 : ℝ) ^ (-δ * r')) ^ k) := fun k ↦ by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 2; ring
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hq_pos.le k)
        (summable_geometric_of_lt_one hq_pos.le hq_lt),
        tsum_geometric_of_lt_one hq_pos.le hq_lt]
    have hsplit : ∑' k : ℕ, a k =
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * δ)) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * δ)) * a k) := by
      refine tsum_congr fun k ↦ ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
        show -(k : ℝ) * δ + (k : ℝ) * δ = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    rw [hsplit]
    have hholder : ∑' k : ℕ,
        ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * δ)) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * δ)) * a k) ≤
        (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * δ)) ^ r') ^ (1 / r') *
          (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * δ)) * a k) ^ r) ^ (1 / r) := by
      have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := Measure.count)
        (f := fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * δ)))
        (g := fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * δ)) * a k) hconj.symm
        (Measurable.aemeasurable (measurable_of_countable _))
        (Measurable.aemeasurable (measurable_of_countable _))
      simpa [lintegral_count] using h1
    have hstep := ENNReal.rpow_le_rpow hholder hr.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hr.ne', ENNReal.rpow_one] at hstep
    refine hstep.trans ?_
    have hleft : (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * δ)) ^ r') ^ (1 / r' * r) ≤
        ENNReal.ofReal (S ^ (r / r')) := by
      rw [show 1 / r' * r = r / r' by ring]
      refine (ENNReal.rpow_le_rpow hgeom (by positivity)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg hS_pos.le (by positivity)]
    have hright : (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * δ)) * a k) ^ r) =
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * δ * r)) * (a k) ^ r := by
      refine tsum_congr fun k ↦ ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le, ← Real.rpow_mul (by norm_num)]
    rw [hright]
    exact mul_le_mul_left hleft _

/-- Measurability of the radial supremum `θ ↦ ⨆ u ∈ Icc a b, ENNReal.ofReal (‖f (ray u θ)‖ ^ p)`
on a nondegenerate closed interval `[a, b] ⊆ [0, 1)` via density of `ℚ ∩ [a, b]`. -/
private lemma measurable_iSup_Icc_ray {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {a b p : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1) (hp : 0 < p) :
    Measurable fun θ : ℝ ↦
      ⨆ u ∈ Set.Icc a b, ENNReal.ofReal (‖f (ray u θ)‖ ^ p) := by
  have heq : (fun θ : ℝ ↦ ⨆ u ∈ Set.Icc a b, ENNReal.ofReal (‖f (ray u θ)‖ ^ p)) =
      fun θ : ℝ ↦ ⨆ q : ℚ, if (q : ℝ) ∈ Set.Icc a b then
        ENNReal.ofReal (‖f (ray (q : ℝ) θ)‖ ^ p) else 0 := by
    funext θ
    apply le_antisymm
    · refine iSup₂_le fun u hu ↦ ?_
      have hcont : ContinuousOn (fun t : ℝ ↦ ENNReal.ofReal (‖f (ray t θ)‖ ^ p))
          (Set.Icc a b) := by
        refine ENNReal.continuous_ofReal.comp_continuousOn ?_
        refine (continuous_norm.comp_continuousOn ?_).rpow_const fun _ _ ↦ Or.inr hp.le
        exact hf.continuousOn.comp
          ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
          fun t ht ↦ ray_mem_ball (ha0.trans ht.1) (ht.2.trans_lt hb1) θ
      have hrat : ∀ ε > (0 : ℝ), ∃ q : ℚ, (q : ℝ) ∈ Set.Icc a b ∧ dist (q : ℝ) u < ε := by
        intro ε hε
        have hlo : max a (u - ε / 2) < min b (u + ε / 2) := by
          refine lt_min ?_ ?_
          · exact max_lt hab (by linarith [hu.2])
          · exact max_lt (by linarith [hu.1]) (by linarith)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
        refine ⟨q, ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩, ?_⟩
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [(le_max_right a (u - ε / 2)).trans hq1.le],
          by linarith [hq2.le.trans (min_le_right b (u + ε / 2))]⟩
      by_contra hlt
      push Not at hlt
      have hopen : IsOpen (Set.Ioi (⨆ q : ℚ, if (q : ℝ) ∈ Set.Icc a b then
          ENNReal.ofReal (‖f (ray (q : ℝ) θ)‖ ^ p) else 0)) := isOpen_Ioi
      have hpre : (fun t : ℝ ↦ ENNReal.ofReal (‖f (ray t θ)‖ ^ p)) ⁻¹'
          Set.Ioi (⨆ q : ℚ, if (q : ℝ) ∈ Set.Icc a b then
            ENNReal.ofReal (‖f (ray (q : ℝ) θ)‖ ^ p) else 0) ∈ nhdsWithin u (Set.Icc a b) :=
        hcont u hu (hopen.mem_nhds hlt)
      rw [Metric.mem_nhdsWithin_iff] at hpre
      obtain ⟨ε, hε, hball⟩ := hpre
      obtain ⟨q, hq_mem, hq_dist⟩ := hrat ε hε
      have hgt : (⨆ q' : ℚ, if (q' : ℝ) ∈ Set.Icc a b then
          ENNReal.ofReal (‖f (ray (q' : ℝ) θ)‖ ^ p) else 0) <
          ENNReal.ofReal (‖f (ray (q : ℝ) θ)‖ ^ p) :=
        hball ⟨hq_dist, hq_mem⟩
      have hle_q : ENNReal.ofReal (‖f (ray (q : ℝ) θ)‖ ^ p) ≤
          ⨆ q' : ℚ, if (q' : ℝ) ∈ Set.Icc a b then
            ENNReal.ofReal (‖f (ray (q' : ℝ) θ)‖ ^ p) else 0 :=
        le_iSup_of_le q (by simp [hq_mem])
      exact not_lt_of_ge hle_q hgt
    · refine iSup_le fun q ↦ ?_
      split_ifs with hq
      · exact le_biSup (fun u ↦ ENNReal.ofReal (‖f (ray u θ)‖ ^ p)) hq
      · exact bot_le
  rw [heq]
  refine Measurable.iSup fun q ↦ ?_
  by_cases hq : (q : ℝ) ∈ Set.Icc a b
  · simp only [hq, ↓reduceIte]
    have hcont : Continuous (fun θ : ℝ ↦ ENNReal.ofReal (‖f (ray (q : ℝ) θ)‖ ^ p)) := by
      refine ENNReal.continuous_ofReal.comp ?_
      refine (continuous_norm.comp ?_).rpow_const fun _ ↦ Or.inr hp.le
      exact hf.continuousOn.comp_continuous (by fun_prop) fun θ ↦
        ray_mem_ball (ha0.trans hq.1) (hq.2.trans_lt hb1) θ
    exact hcont.measurable
  · simp only [hq, ↓reduceIte]; exact measurable_const

/-- Radial supremum bound on a full dyadic interval `[1 - 2^{-k}, 1 - 2^{-(k+1)}]` obtained by
splitting it into 4 equal subintervals of length `2^{-(k+3)} ≤ (1 - r₂) / 4`. -/
private lemma lintegral_iSup_dyadic_rpow_le {p : ℝ} (hp : 0 < p) :
    ∃ C > (0 : ℝ), ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
      ∀ k : ℕ,
        (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ⨆ u ∈ Set.Icc (1 - (2 : ℝ)⁻¹ ^ k) (1 - (2 : ℝ)⁻¹ ^ (k + 1)),
            ENNReal.ofReal (‖f (ray u θ)‖ ^ p)) ≤
          ENNReal.ofReal C * Complex.diskCircleMeanRpow p (1 - (2 : ℝ)⁻¹ ^ (k + 2)) f := by
  obtain ⟨C₀, hC₀, hsup⟩ := lintegral_iSup_radial_rpow_le hp
  refine ⟨4 * C₀, by positivity, fun {f} hf k ↦ ?_⟩
  let h : ℝ := (2 : ℝ)⁻¹ ^ (k + 3)
  have hh0 : 0 < h := by positivity
  let a : Fin 4 → ℝ := fun i ↦ 1 - (2 : ℝ)⁻¹ ^ k + (i : ℝ) * h
  let b : Fin 4 → ℝ := fun i ↦ 1 - (2 : ℝ)⁻¹ ^ k + ((i : ℝ) + 1) * h
  have h4h : (4 : ℝ) * h = (2 : ℝ)⁻¹ ^ (k + 1) := by
    dsimp [h]; rw [pow_succ, pow_succ]; ring
  have h8h : (8 : ℝ) * h = (2 : ℝ)⁻¹ ^ k := by
    dsimp [h]; rw [pow_succ, pow_succ, pow_succ]; ring
  have hcover : Set.Icc (1 - (2 : ℝ)⁻¹ ^ k) (1 - (2 : ℝ)⁻¹ ^ (k + 1)) ⊆
      ⋃ i : Fin 4, Set.Icc (a i) (b i) := by
    intro u hu
    by_cases h1 : u ≤ b 0
    · exact mem_iUnion.mpr ⟨0, by dsimp [a]; linarith [hu.1], h1⟩
    · by_cases h2 : u ≤ b 1
      · exact mem_iUnion.mpr ⟨1, by dsimp [a, b] at h1 ⊢; linarith, h2⟩
      · by_cases h3 : u ≤ b 2
        · exact mem_iUnion.mpr ⟨2, by dsimp [a, b] at h2 ⊢; linarith, h3⟩
        · exact mem_iUnion.mpr ⟨3, by dsimp [a, b] at h3 ⊢; linarith,
            by dsimp [b]; norm_num; linarith [hu.2, h4h, h8h]⟩
  have ha0 : ∀ i : Fin 4, 0 ≤ a i := fun i ↦ by
    dsimp [a]
    have h1 : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have h2 : 0 ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg i.1) hh0.le
    linarith
  have hab : ∀ i : Fin 4, a i < b i := fun i ↦ by dsimp [a, b]; linarith
  have hb_le : ∀ i : Fin 4, b i ≤ 1 - (2 : ℝ)⁻¹ ^ (k + 1) := fun i ↦ by
    dsimp [b]
    have hi : ((i : ℝ) + 1) ≤ 4 := by
      have : (i.1 : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ i.2
      linarith
    have hmul : ((i : ℝ) + 1) * h ≤ 4 * h := mul_le_mul_of_nonneg_right hi hh0.le
    linarith [h4h, h8h]
  have hb1 : ∀ i : Fin 4, b i < 1 := fun i ↦
    (hb_le i).trans_lt (sub_lt_self 1 (by positivity))
  have hpt : ∀ θ : ℝ,
      (⨆ u ∈ Set.Icc (1 - (2 : ℝ)⁻¹ ^ k) (1 - (2 : ℝ)⁻¹ ^ (k + 1)),
          ENNReal.ofReal (‖f (ray u θ)‖ ^ p)) ≤
        ∑ i : Fin 4, ⨆ u ∈ Set.Icc (a i) (b i), ENNReal.ofReal (‖f (ray u θ)‖ ^ p) := by
    intro θ
    refine iSup₂_le fun u hu ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hu)
    exact (le_biSup (fun u ↦ ENNReal.ofReal (‖f (ray u θ)‖ ^ p)) hi).trans
      (Finset.single_le_sum (f := fun i : Fin 4 ↦
        ⨆ u ∈ Set.Icc (a i) (b i), ENNReal.ofReal (‖f (ray u θ)‖ ^ p))
        (fun _ _ ↦ bot_le) (Finset.mem_univ i))
  have hsum_le :
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ⨆ u ∈ Set.Icc (1 - (2 : ℝ)⁻¹ ^ k) (1 - (2 : ℝ)⁻¹ ^ (k + 1)),
          ENNReal.ofReal (‖f (ray u θ)‖ ^ p)) ≤
      ∑ i : Fin 4, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ⨆ u ∈ Set.Icc (a i) (b i), ENNReal.ofReal (‖f (ray u θ)‖ ^ p) := by
    refine (setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ hpt θ).trans ?_
    have hm : ∀ i : Fin 4,
        Measurable (fun θ ↦ ⨆ u ∈ Set.Icc (a i) (b i), ENNReal.ofReal (‖f (ray u θ)‖ ^ p)) :=
      fun i ↦ measurable_iSup_Icc_ray hf (ha0 i) (hab i) (hb1 i) hp
    simp_rw [Fin.sum_univ_four]
    rw [lintegral_add_left (((hm 0).fun_add (hm 1)).fun_add (hm 2)),
      lintegral_add_left ((hm 0).fun_add (hm 1)), lintegral_add_left (hm 0)]
  refine hsum_le.trans ?_
  have hterm : ∀ i : Fin 4,
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ⨆ u ∈ Set.Icc (a i) (b i), ENNReal.ofReal (‖f (ray u θ)‖ ^ p)) ≤
      ENNReal.ofReal C₀ * Complex.diskCircleMeanRpow p (1 - (2 : ℝ)⁻¹ ^ (k + 2)) f := fun i ↦ by
    have hgap : b i - a i ≤ (1 - b i) / 4 := by
      have hba : b i - a i = h := by dsimp [a, b]; ring
      have h1b : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 - b i := by linarith [hb_le i]
      linarith [h4h]
    have h1 := hsup hf (ha0 i) (hab i).le (hb1 i) hgap
    refine h1.trans (mul_le_mul_right ?_ _)
    refine diskCircleMeanRpow_mono hf hp (by linarith [ha0 i, hab i]) ?_
      (sub_lt_self 1 (by positivity))
    have hpow : (2 : ℝ)⁻¹ ^ (k + 1) / 2 = (2 : ℝ)⁻¹ ^ (k + 2) := by rw [pow_succ]; ring
    linarith [hb_le i, hpow]
  calc ∑ i : Fin 4, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ⨆ u ∈ Set.Icc (a i) (b i), ENNReal.ofReal (‖f (ray u θ)‖ ^ p)
      ≤ ∑ _i : Fin 4,
          ENNReal.ofReal C₀ * Complex.diskCircleMeanRpow p (1 - (2 : ℝ)⁻¹ ^ (k + 2)) f :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ENNReal.ofReal (4 * C₀) *
          Complex.diskCircleMeanRpow p (1 - (2 : ℝ)⁻¹ ^ (k + 2)) f := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), mul_assoc]
        norm_num

/-- Radial fundamental theorem of calculus along `u ↦ Θ(u e^{iθ})`: for a holomorphic function
`Θ` on `𝔻`, `‖Θ(s e^{iθ})‖ - ‖Θ(r e^{iθ})‖ ≤ ∫ u in r..s, ‖deriv Θ (u e^{iθ})‖`. -/
private lemma norm_sub_norm_ray_le_integral_deriv {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ (Metric.ball (0 : ℂ) 1))
    {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s) (hs1 : s < 1) (θ : ℝ) :
    ‖Θ (ray s θ)‖ - ‖Θ (ray r θ)‖ ≤ ∫ u in r..s, ‖deriv Θ (ray u θ)‖ := by
  let g : ℝ → ℂ := fun u ↦ Θ (ray u θ)
  let g' : ℝ → ℂ := fun u ↦ deriv Θ (ray u θ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hderiv : ∀ u ∈ Set.uIcc r s, HasDerivAt g (g' u) u := by
    intro u hu
    rw [Set.uIcc_of_le hrs] at hu
    have hu_ball : ray u θ ∈ Metric.ball (0 : ℂ) 1 :=
      ray_mem_ball (hr0.trans hu.1) (hu.2.trans_lt hs1) θ
    have hΘu : HasDerivAt Θ (deriv Θ (ray u θ)) (ray u θ) :=
      (hΘ.differentiableAt (Metric.isOpen_ball.mem_nhds hu_ball)).hasDerivAt
    have hray : HasDerivAt (fun t : ℝ ↦ ray t θ) (Complex.exp ((θ : ℂ) * Complex.I)) u := by
      simpa [ray] using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const
        (Complex.exp ((θ : ℂ) * Complex.I))
    have hcomp := HasDerivAt.scomp u hΘu hray
    simpa [g, g', Function.comp_def, smul_eq_mul, mul_comm] using hcomp
  have hcont_g' : ContinuousOn g' (Set.uIcc r s) := by
    rw [Set.uIcc_of_le hrs]
    have hderiv_diff : DifferentiableOn ℂ (deriv Θ) (Metric.ball (0 : ℂ) 1) :=
      hΘ.deriv Metric.isOpen_ball
    exact (hderiv_diff.continuousOn.comp
      (f := fun u : ℝ ↦ ray u θ) (s := Set.Icc r s) (t := Metric.ball (0 : ℂ) 1)
      ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
      fun u hu ↦ ray_mem_ball (hr0.trans hu.1) (hu.2.trans_lt hs1) θ).mul continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_g'.intervalIntegrable
  have hnorm_g' : ∀ u : ℝ, ‖g' u‖ = ‖deriv Θ (ray u θ)‖ := fun u ↦ by
    dsimp [g']; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  calc ‖Θ (ray s θ)‖ - ‖Θ (ray r θ)‖
      ≤ ‖Θ (ray s θ) - Θ (ray r θ)‖ := norm_sub_norm_le _ _
    _ = ‖∫ u in r..s, g' u‖ := by rw [hftc]
    _ ≤ ∫ u in r..s, ‖g' u‖ := intervalIntegral.norm_integral_le_integral_norm hrs
    _ = ∫ u in r..s, ‖deriv Θ (ray u θ)‖ := by simp_rw [hnorm_g']

/-- **Continuous radial boundary-defect integral bound**: if an inner function `Θ` belongs to
`B_{α/t}^{p t, q t}(𝔻)` with `0 < α < t`, then its radial defect integral is finite. -/
theorem defect_integral_lt_top_of_memAnalyticBesovSpace_inner {Θ : ℂ → ℂ}
    (hΘ : Complex.IsDiskInnerFunction Θ)
    {p q α t : ℝ} (hp : 0 < p) (hq : 0 < q) (hα : 0 < α) (ht : α < t)
    (hmem : Complex.MemAnalyticBesovSpace Θ (α / t) (p * t) (q * t)) :
    (∫⁻ r in Set.Ioo (0 : ℝ) 1,
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal ((1 - ‖Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) ^ (p * t))) ^
          (q / p) *
        ENNReal.ofReal ((1 - r) ^ (-α * q - 1))) < ⊤ := by
  have ht0 : 0 < t := hα.trans ht
  let P : ℝ := p * t
  let Q : ℝ := q * t
  let β : ℝ := α / t
  have hP : 0 < P := mul_pos hp ht0
  have hQ : 0 < Q := mul_pos hq ht0
  have hβ0 : 0 < β := div_pos hα ht0
  have hβ1 : β < 1 := (div_lt_one ht0).mpr ht
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hQP : Q / P = q / p := mul_div_mul_right q p ht0.ne'
  have hβQ : β * Q = α * q := by dsimp [β, Q]; field_simp [ht0.ne']
  have hqp : 0 < q / p := div_pos hq hp
  have hderiv_diff : DifferentiableOn ℂ (deriv Θ) (Metric.ball (0 : ℂ) 1) :=
    hΘ.differentiableOn.deriv Metric.isOpen_ball
  -- Step 1: Convert `Θ ∈ B_β^{P, Q}` to dyadic sum of circular `L^P` means of `deriv Θ`.
  have hbesov1 : besovIteratedDerivNormRpow Θ 1 β P Q < ⊤ :=
    (analyticBesovNormRpow_lt_top_iff_besovIteratedDerivNormRpow_lt_top
      hΘ.differentiableOn hβ0.le hP hQ (by simpa using hβ1)).mp hmem.2.2.2.2
  have hdyad_deriv : (∑' m : ℕ,
      (Complex.diskCircleMeanRpow P (1 - (2 : ℝ)⁻¹ ^ (m + 1)) (deriv Θ)) ^ (Q / P) *
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ m) ^ ((1 - β) * Q))) < ⊤ := by
    have h1 : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        (Complex.diskCircleMeanRpow P r (deriv Θ)) ^ (Q / P) *
          ENNReal.ofReal ((1 - r) ^ ((1 - β) * Q - 1))) < ⊤ := by
      simpa [besovIteratedDerivNormRpow_def, iteratedDeriv_one] using hbesov1
    exact (besov_dyadic_sum_lt_top_iff hderiv_diff hP hQ h1β).mp h1
  let c : ℕ → ℝ≥0∞ := fun m ↦
    Complex.diskCircleMeanRpow P (1 - (2 : ℝ)⁻¹ ^ (m + 2)) (deriv Θ) *
      ENNReal.ofReal (((2 : ℝ)⁻¹ ^ m) ^ ((1 - β) * P))
  have hc_sum : (∑' m : ℕ, (c m) ^ (q / p)) < ⊤ := by
    have hterm : ∀ m : ℕ, (c m) ^ (q / p) =
        ENNReal.ofReal ((2 : ℝ) ^ ((1 - β) * Q)) *
          ((Complex.diskCircleMeanRpow P (1 - (2 : ℝ)⁻¹ ^ ((m + 1) + 1)) (deriv Θ)) ^ (Q / P) *
            ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (m + 1)) ^ ((1 - β) * Q))) := fun m ↦ by
      dsimp [c]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hqp.le, hQP,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hqp.le, ← Real.rpow_mul (by positivity)]
      have hexp : (1 - β) * P * (q / p) = (1 - β) * Q := by
        dsimp [P, Q]; field_simp [hp.ne']
      rw [hexp]
      conv_rhs => rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [pow_succ, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; ring
    simp_rw [hterm, ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hshift : (∑' m : ℕ,
        (Complex.diskCircleMeanRpow P (1 - (2 : ℝ)⁻¹ ^ ((m + 1) + 1)) (deriv Θ)) ^ (Q / P) *
          ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (m + 1)) ^ ((1 - β) * Q))) ≤
        (∑' m : ℕ,
          (Complex.diskCircleMeanRpow P (1 - (2 : ℝ)⁻¹ ^ (m + 1)) (deriv Θ)) ^ (Q / P) *
            ENNReal.ofReal (((2 : ℝ)⁻¹ ^ m) ^ ((1 - β) * Q))) :=
      tsum_comp_le_tsum_of_injective Nat.succ_injective (fun m : ℕ ↦
        (Complex.diskCircleMeanRpow P (1 - (2 : ℝ)⁻¹ ^ (m + 1)) (deriv Θ)) ^ (Q / P) *
          ENNReal.ofReal (((2 : ℝ)⁻¹ ^ m) ^ ((1 - β) * Q)))
    exact hshift.trans_lt hdyad_deriv
  -- Step 2: Pointwise a.e. radial tail bound for `1 - ‖Θ(r e^{iθ})‖` on dyadic intervals.
  let M : ℕ → ℝ → ℝ≥0∞ := fun k θ ↦
    ⨆ u ∈ Set.Icc (1 - (2 : ℝ)⁻¹ ^ k) (1 - (2 : ℝ)⁻¹ ^ (k + 1)),
      ENNReal.ofReal ‖deriv Θ (ray u θ)‖
  have hM_meas : ∀ k : ℕ, Measurable (M k) := fun k ↦ by
    have h1 := measurable_iSup_Icc_ray hderiv_diff
      (a := 1 - (2 : ℝ)⁻¹ ^ k) (b := 1 - (2 : ℝ)⁻¹ ^ (k + 1))
      (sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num)))
      (by rw [pow_succ]; linarith [pow_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹) k])
      (sub_lt_self 1 (by positivity)) zero_lt_one
    simpa [M] using h1
  have hM_rpow : ∀ k : ℕ, ∀ θ : ℝ,
      (M k θ) ^ P =
        ⨆ u ∈ Set.Icc (1 - (2 : ℝ)⁻¹ ^ k) (1 - (2 : ℝ)⁻¹ ^ (k + 1)),
          ENNReal.ofReal (‖deriv Θ (ray u θ)‖ ^ P) := fun k θ ↦ by
    dsimp [M]
    rw [ennreal_iSup_rpow _ hP]
    refine iSup_congr fun u ↦ ?_
    rw [ennreal_iSup_rpow _ hP]
    refine iSup_congr fun _ ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP.le]
  have hpt_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))), ∀ (j : ℕ) (r : ℝ),
      r ∈ Set.Ioo (1 - (2 : ℝ)⁻¹ ^ j) (1 - (2 : ℝ)⁻¹ ^ (j + 1)) →
      ENNReal.ofReal (1 - ‖Θ (ray r θ)‖) ≤
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + k + 1)) * M (j + k) θ := by
    filter_upwards [hΘ.ae_tendsto_norm_one] with θ hθ j r hr
    have hr0 : 0 ≤ r :=
      (sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))).trans hr.1.le
    let s : ℕ → ℝ := fun n ↦ 1 - (2 : ℝ)⁻¹ ^ (j + n + 1)
    have hs_tend : Tendsto s atTop (nhdsWithin 1 (Set.Iio 1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n ↦ sub_lt_self 1 (by positivity))
      have h0 : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + n + 1)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
          (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
      simpa [s] using tendsto_const_nhds.sub h0
    have hnorm_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (‖Θ (ray (s n) θ)‖ - ‖Θ (ray r θ)‖))
        atTop (nhds (ENNReal.ofReal (1 - ‖Θ (ray r θ)‖))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((hθ.comp hs_tend).sub tendsto_const_nhds)
    refine le_of_tendsto hnorm_tend (Eventually.of_forall fun N ↦ ?_)
    have hstep_le : ∀ n : ℕ,
        ENNReal.ofReal (‖Θ (ray (s n) θ)‖ - ‖Θ (ray r θ)‖) ≤
          ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + k + 1)) * M (j + k) θ := by
      intro n
      have hrs : r ≤ s n := by
        dsimp [s]
        have hpow : (2 : ℝ)⁻¹ ^ (j + n + 1) ≤ (2 : ℝ)⁻¹ ^ (j + 1) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        linarith [hr.2]
      have hs1 : s n < 1 := sub_lt_self 1 (by positivity)
      have hftc := norm_sub_norm_ray_le_integral_deriv hΘ.differentiableOn hr0 hrs hs1 θ
      have hpart : ∫ u in r..(s n), ‖deriv Θ (ray u θ)‖ ≤
          ∑ k ∈ Finset.range (n + 1),
            ∫ u in (1 - (2 : ℝ)⁻¹ ^ (j + k))..(1 - (2 : ℝ)⁻¹ ^ (j + k + 1)),
              ‖deriv Θ (ray u θ)‖ := by
        have hcont : ContinuousOn (fun u : ℝ ↦ ‖deriv Θ (ray u θ)‖)
            (Set.Icc (1 - (2 : ℝ)⁻¹ ^ j) (s n)) :=
          continuous_norm.comp_continuousOn <|
            hderiv_diff.continuousOn.comp
              ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
              fun u hu ↦ ray_mem_ball
                ((sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))).trans hu.1)
                (hu.2.trans_lt hs1) θ
        have hsplit : ∑ k ∈ Finset.range (n + 1),
            ∫ u in (1 - (2 : ℝ)⁻¹ ^ (j + k))..(1 - (2 : ℝ)⁻¹ ^ (j + k + 1)),
              ‖deriv Θ (ray u θ)‖ =
            ∫ u in (1 - (2 : ℝ)⁻¹ ^ j)..(s n), ‖deriv Θ (ray u θ)‖ := by
          have hind : ∀ m : ℕ,
              ∑ k ∈ Finset.range m,
                ∫ u in (1 - (2 : ℝ)⁻¹ ^ (j + k))..(1 - (2 : ℝ)⁻¹ ^ (j + k + 1)),
                  ‖deriv Θ (ray u θ)‖ =
              ∫ u in (1 - (2 : ℝ)⁻¹ ^ j)..(1 - (2 : ℝ)⁻¹ ^ (j + m)),
                ‖deriv Θ (ray u θ)‖ := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [Finset.sum_range_succ, ih]
              have hcont_m : ContinuousOn (fun u : ℝ ↦ ‖deriv Θ (ray u θ)‖)
                  (Set.Icc (1 - (2 : ℝ)⁻¹ ^ j) (1 - (2 : ℝ)⁻¹ ^ (j + (m + 1)))) :=
                continuous_norm.comp_continuousOn <|
                  hderiv_diff.continuousOn.comp
                    ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
                    fun u hu ↦ ray_mem_ball
                      ((sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))).trans hu.1)
                      (hu.2.trans_lt (sub_lt_self 1 (by positivity))) θ
              have h1m : 1 - (2 : ℝ)⁻¹ ^ j ≤ 1 - (2 : ℝ)⁻¹ ^ (j + m) := by
                have := pow_le_pow_of_le_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
                  (Nat.le_add_right j m)
                linarith
              have h2m : 1 - (2 : ℝ)⁻¹ ^ (j + m) ≤ 1 - (2 : ℝ)⁻¹ ^ (j + m + 1) := by
                have := pow_le_pow_of_le_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
                  (show j + m ≤ j + m + 1 by omega)
                linarith
              have hint1 : IntervalIntegrable (fun u : ℝ ↦ ‖deriv Θ (ray u θ)‖) volume
                  (1 - (2 : ℝ)⁻¹ ^ j) (1 - (2 : ℝ)⁻¹ ^ (j + m)) :=
                (hcont_m.mono (by
                  rw [Set.uIcc_of_le h1m, ← Nat.add_assoc]
                  exact Set.Icc_subset_Icc_right h2m)).intervalIntegrable
              have hint2 : IntervalIntegrable (fun u : ℝ ↦ ‖deriv Θ (ray u θ)‖) volume
                  (1 - (2 : ℝ)⁻¹ ^ (j + m)) (1 - (2 : ℝ)⁻¹ ^ (j + m + 1)) :=
                (hcont_m.mono (by
                  rw [Set.uIcc_of_le h2m, ← Nat.add_assoc]
                  exact Set.Icc_subset_Icc_left h1m)).intervalIntegrable
              simpa [Nat.add_assoc] using
                intervalIntegral.integral_add_adjacent_intervals hint1 hint2
          simpa [s, Nat.add_assoc] using hind (n + 1)
        rw [hsplit]
        have hint_l : IntervalIntegrable (fun u : ℝ ↦ ‖deriv Θ (ray u θ)‖) volume
            (1 - (2 : ℝ)⁻¹ ^ j) r :=
          (hcont.mono (by
            rw [Set.uIcc_of_le hr.1.le]
            exact Set.Icc_subset_Icc_right hrs)).intervalIntegrable
        have hint_r : IntervalIntegrable (fun u : ℝ ↦ ‖deriv Θ (ray u θ)‖) volume r (s n) :=
          (hcont.mono (by
            rw [Set.uIcc_of_le hrs]
            exact Set.Icc_subset_Icc_left hr.1.le)).intervalIntegrable
        have hadd := intervalIntegral.integral_add_adjacent_intervals hint_l hint_r
        have hnonneg : 0 ≤ ∫ u in (1 - (2 : ℝ)⁻¹ ^ j)..r, ‖deriv Θ (ray u θ)‖ :=
          intervalIntegral.integral_nonneg hr.1.le fun _ _ ↦ norm_nonneg _
        linarith
      have hterm_le : ∀ k : ℕ,
          ENNReal.ofReal (∫ u in (1 - (2 : ℝ)⁻¹ ^ (j + k))..(1 - (2 : ℝ)⁻¹ ^ (j + k + 1)),
              ‖deriv Θ (ray u θ)‖) ≤
            ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + k + 1)) * M (j + k) θ := fun k ↦ by
        let a_k : ℝ := 1 - (2 : ℝ)⁻¹ ^ (j + k)
        let b_k : ℝ := 1 - (2 : ℝ)⁻¹ ^ (j + k + 1)
        have hab_k : a_k ≤ b_k := by
          dsimp [a_k, b_k]; rw [pow_succ]
          linarith [pow_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹) (j + k)]
        have hlen : b_k - a_k = (2 : ℝ)⁻¹ ^ (j + k + 1) := by
          dsimp [a_k, b_k]; rw [pow_succ]; ring
        have hcont_k : ContinuousOn (fun u : ℝ ↦ ‖deriv Θ (ray u θ)‖) (Set.Icc a_k b_k) :=
          continuous_norm.comp_continuousOn <|
            hderiv_diff.continuousOn.comp
              ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
              fun u hu ↦ ray_mem_ball
                ((sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))).trans hu.1)
                (hu.2.trans_lt (sub_lt_self 1 (by positivity))) θ
        obtain ⟨u₀, hu₀, hmax⟩ := (isCompact_Icc (a := a_k) (b := b_k)).exists_isMaxOn
          (Set.nonempty_Icc.mpr hab_k) hcont_k
        have hint_le : ∫ u in a_k..b_k, ‖deriv Θ (ray u θ)‖ ≤
            ‖deriv Θ (ray u₀ θ)‖ * (b_k - a_k) := by
          have hnb := intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun u : ℝ ↦ ‖deriv Θ (ray u θ)‖) (a := a_k) (b := b_k)
            (C := ‖deriv Θ (ray u₀ θ)‖) fun u hu ↦ by
              rw [Set.uIoc_of_le hab_k] at hu
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact hmax ⟨hu.1.le, hu.2⟩
          rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hab_k fun _ _ ↦ norm_nonneg _),
            abs_of_nonneg (sub_nonneg.mpr hab_k)] at hnb
          exact hnb
        calc ENNReal.ofReal (∫ u in a_k..b_k, ‖deriv Θ (ray u θ)‖)
            ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + k + 1) * ‖deriv Θ (ray u₀ θ)‖) :=
              ENNReal.ofReal_le_ofReal (by rw [← hlen, mul_comm]; exact hint_le)
          _ = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + k + 1)) * ENNReal.ofReal ‖deriv Θ (ray u₀ θ)‖ :=
              ENNReal.ofReal_mul (by positivity)
          _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + k + 1)) * M (j + k) θ :=
              mul_le_mul_right (le_biSup (fun u ↦ ENNReal.ofReal ‖deriv Θ (ray u θ)‖) hu₀) _
      calc ENNReal.ofReal (‖Θ (ray (s n) θ)‖ - ‖Θ (ray r θ)‖)
          ≤ ENNReal.ofReal (∑ k ∈ Finset.range (n + 1),
              ∫ u in (1 - (2 : ℝ)⁻¹ ^ (j + k))..(1 - (2 : ℝ)⁻¹ ^ (j + k + 1)),
                ‖deriv Θ (ray u θ)‖) := ENNReal.ofReal_le_ofReal (hftc.trans hpart)
        _ = ∑ k ∈ Finset.range (n + 1),
              ENNReal.ofReal (∫ u in (1 - (2 : ℝ)⁻¹ ^ (j + k))..(1 - (2 : ℝ)⁻¹ ^ (j + k + 1)),
                ‖deriv Θ (ray u θ)‖) :=
            ENNReal.ofReal_sum_of_nonneg fun k _ ↦ intervalIntegral.integral_nonneg
              (by rw [pow_succ]; linarith [pow_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹) (j + k)])
              fun _ _ ↦ norm_nonneg _
        _ ≤ ∑ k ∈ Finset.range (n + 1),
              ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + k + 1)) * M (j + k) θ :=
            Finset.sum_le_sum fun k _ ↦ hterm_le k
    exact (hstep_le N).trans (sum_le_tsum _)
  -- Step 3: Integrate the `P`-th power in `θ` using discrete weighted Hölder with `δ = β / 2`.
  obtain ⟨C_sup, hC_sup, hsup_dyad⟩ := lintegral_iSup_dyadic_rpow_le hP
  obtain ⟨C_P, hC_P, htsum_P⟩ := ennreal_tsum_rpow_le_weighted hP (half_pos hβ0)
  have hinner_dyad : ∀ (j : ℕ) (r : ℝ),
      r ∈ Set.Ioo (1 - (2 : ℝ)⁻¹ ^ j) (1 - (2 : ℝ)⁻¹ ^ (j + 1)) →
      ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (-β * P)) *
        (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ P)) ≤
        ENNReal.ofReal (C_P * C_sup) *
          ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * (β / 2) * P)) * c (j + k) := by
    intro j r hr
    have hpt_P : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))),
        ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ P) ≤
          ENNReal.ofReal C_P *
            ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (β / 2) * P)) *
              (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + k + 1)) * M (j + k) θ) ^ P := by
      filter_upwards [hpt_ae] with θ hθ
      have hnn : 0 ≤ 1 - ‖Θ (ray r θ)‖ := sub_nonneg.mpr <|
        hΘ.norm_le_one (ray_mem_ball
          ((sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))).trans hr.1.le)
          (hr.2.trans (sub_lt_self 1 (by positivity))) θ)
      rw [← ENNReal.ofReal_rpow_of_nonneg hnn hP.le]
      exact (ENNReal.rpow_le_rpow (hθ j r hr) hP.le).trans (htsum_P _)
    have hint1 : (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ P)) ≤
        ENNReal.ofReal (C_P * C_sup) *
          ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (β / 2) * P)) *
            ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + k)) ^ P) *
            Complex.diskCircleMeanRpow P (1 - (2 : ℝ)⁻¹ ^ (j + k + 2)) (deriv Θ) := by
      refine (lintegral_mono_ae hpt_P).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_tsum (f := fun (k : ℕ) (θ : ℝ) ↦
          ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (β / 2) * P)) *
          (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + k + 1)) * M (j + k) θ) ^ P) fun k ↦
            (measurable_const.mul
              ((measurable_const.mul (hM_meas (j + k))).pow_const P)).aemeasurable]
      rw [ENNReal.ofReal_mul hC_P.le, mul_assoc]
      refine mul_le_mul_right ?_ _
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k ↦ ?_
      have hterm_eq : ∀ θ : ℝ,
          ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (β / 2) * P)) *
            (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + k + 1)) * M (j + k) θ) ^ P =
          (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (β / 2) * P)) *
            ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + k + 1)) ^ P)) * (M (j + k) θ) ^ P := fun θ ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hP.le, ← mul_assoc]
      simp_rw [hterm_eq]
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      have hsup_k : (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (M (j + k) θ) ^ P) ≤
          ENNReal.ofReal C_sup *
            Complex.diskCircleMeanRpow P (1 - (2 : ℝ)⁻¹ ^ (j + k + 2)) (deriv Θ) := by
        simp_rw [hM_rpow (j + k)]
        exact hsup_dyad hderiv_diff (j + k)
      have hpow_le : ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + k + 1)) ^ P) ≤
          ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + k)) ^ P) :=
        ENNReal.ofReal_le_ofReal <| Real.rpow_le_rpow (by positivity)
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ _)) hP.le
      calc (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (β / 2) * P)) *
              ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + k + 1)) ^ P)) *
              (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (M (j + k) θ) ^ P)
          ≤ (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (β / 2) * P)) *
              ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + k)) ^ P)) *
              (ENNReal.ofReal C_sup *
                Complex.diskCircleMeanRpow P (1 - (2 : ℝ)⁻¹ ^ (j + k + 2)) (deriv Θ)) :=
            mul_le_mul' (mul_le_mul_right hpow_le _) hsup_k
        _ = ENNReal.ofReal C_sup *
              (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (β / 2) * P)) *
                ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + k)) ^ P) *
                Complex.diskCircleMeanRpow P (1 - (2 : ℝ)⁻¹ ^ (j + k + 2)) (deriv Θ)) := by ring
    refine (mul_le_mul_right hint1 _).trans_eq ?_
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (-β * P))), mul_assoc,
      ← ENNReal.tsum_mul_left]
    congr 1
    refine tsum_congr fun k ↦ ?_
    dsimp [c]
    have hexp : (((2 : ℝ)⁻¹ ^ j) ^ (-β * P)) * ((2 : ℝ) ^ ((k : ℝ) * (β / 2) * P) *
        (((2 : ℝ)⁻¹ ^ (j + k)) ^ P)) =
        (2 : ℝ) ^ (-(k : ℝ) * (β / 2) * P) * (((2 : ℝ)⁻¹ ^ (j + k)) ^ ((1 - β) * P)) := by
      have h2inv : ∀ (n : ℕ) (x : ℝ), ((2 : ℝ)⁻¹ ^ n) ^ x = (2 : ℝ) ^ (-(n : ℝ) * x) := fun n x ↦ by
        rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
          ← Real.rpow_mul (by norm_num)]
      rw [h2inv j (-β * P), h2inv (j + k) P, h2inv (j + k) ((1 - β) * P),
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    have hmul_ofReal : ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (-β * P)) *
        (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (β / 2) * P)) *
          ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + k)) ^ P)) =
        ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * (β / 2) * P)) *
          ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + k)) ^ ((1 - β) * P)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), hexp]
    calc ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (-β * P)) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (β / 2) * P)) *
              ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + k)) ^ P) *
              Complex.diskCircleMeanRpow P (1 - (2 : ℝ)⁻¹ ^ (j + k + 2)) (deriv Θ))
        = (ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (-β * P)) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (β / 2) * P)) *
              ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + k)) ^ P))) *
            Complex.diskCircleMeanRpow P (1 - (2 : ℝ)⁻¹ ^ (j + k + 2)) (deriv Θ) := by ring
      _ = (ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * (β / 2) * P)) *
            ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + k)) ^ ((1 - β) * P))) *
            Complex.diskCircleMeanRpow P (1 - (2 : ℝ)⁻¹ ^ (j + k + 2)) (deriv Θ) := by
          rw [hmul_ofReal]
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * (β / 2) * P)) *
            (Complex.diskCircleMeanRpow P (1 - (2 : ℝ)⁻¹ ^ (j + k + 2)) (deriv Θ) *
              ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + k)) ^ ((1 - β) * P))) := by ring
  -- Step 4: Decompose `(0, 1)` into dyadic intervals and apply weighted Hölder for `q / p`.
  let I : ℕ → Set ℝ := fun j ↦ Set.Ioo (1 - (2 : ℝ)⁻¹ ^ j) (1 - (2 : ℝ)⁻¹ ^ (j + 1))
  have hcover_ae : Set.Ioo (0 : ℝ) 1 =ᵐ[volume] (⋃ j : ℕ, I j : Set ℝ) := by
    have hsub : (⋃ j : ℕ, I j) ⊆ Set.Ioo (0 : ℝ) 1 := by
      refine iUnion_subset fun j r hr ↦ ⟨?_, hr.2.trans (sub_lt_self 1 (by positivity))⟩
      have h1 : (2 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith [hr.1]
    have hdiff_sub : Set.Ioo (0 : ℝ) 1 \ (⋃ j : ℕ, I j) ⊆
        Set.range (fun j : ℕ ↦ 1 - (2 : ℝ)⁻¹ ^ j) := by
      intro r ⟨hr, hrnot⟩
      have h1r : 0 < 1 - r := sub_pos.mpr hr.2
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one h1r (by norm_num : (2 : ℝ)⁻¹ < 1)
      let S : Set ℕ := {j : ℕ | (2 : ℝ)⁻¹ ^ j < 1 - r}
      have hSne : S.Nonempty := ⟨N, hN⟩
      let j₀ := Nat.find hSne
      have hj₀ : (2 : ℝ)⁻¹ ^ j₀ < 1 - r := Nat.find_spec hSne
      have hj₀_pos : 0 < j₀ := by
        by_contra h0; simp only [not_lt, Nat.le_zero] at h0
        rw [h0, pow_zero] at hj₀; linarith [hr.1]
      have hprev : 1 - r ≤ (2 : ℝ)⁻¹ ^ (j₀ - 1) := by
        by_contra hlt; push Not at hlt
        exact Nat.find_min hSne (Nat.sub_lt hj₀_pos zero_lt_one) hlt
      rcases hprev.eq_or_lt with heq | hlt
      · exact ⟨j₀ - 1, by linarith⟩
      · exfalso; apply hrnot; refine mem_iUnion.mpr ⟨j₀ - 1, ?_, ?_⟩
        · linarith
        · rw [Nat.sub_add_cancel hj₀_pos]; linarith
    have hnull : volume (Set.Ioo (0 : ℝ) 1 \ (⋃ j : ℕ, I j)) = 0 :=
      measure_mono_null hdiff_sub ((Set.countable_range _).measure_zero volume)
    exact (MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset
      measure_empty, hnull⟩).symm
  have hdisj : Pairwise (Disjoint on I) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases hij.lt_or_gt with h | h
    · have hle : (2 : ℝ)⁻¹ ^ j ≤ (2 : ℝ)⁻¹ ^ (i + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_of_lt h)
      linarith [hxi.2, hxj.1]
    · have hle : (2 : ℝ)⁻¹ ^ i ≤ (2 : ℝ)⁻¹ ^ (j + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_of_lt h)
      linarith [hxj.2, hxi.1]
  rw [setLIntegral_congr hcover_ae, lintegral_iUnion (fun j ↦ measurableSet_Ioo) hdisj]
  obtain ⟨C_qp, hC_qp, htsum_qp⟩ := ennreal_tsum_rpow_le_weighted hqp
    (show 0 < (β / 4) * P by positivity)
  have hshell_le : ∀ j : ℕ,
      (∫⁻ r in I j,
        (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ P)) ^ (q / p) *
          ENNReal.ofReal ((1 - r) ^ (-α * q - 1))) ≤
      ENNReal.ofReal (2 ^ (α * q) * (C_P * C_sup) ^ (q / p) * C_qp) *
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * (β / 4) * Q)) * (c (j + k)) ^ (q / p) := by
    intro j
    have hpt_r : ∀ r ∈ I j,
        (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ P)) ^ (q / p) *
          ENNReal.ofReal ((1 - r) ^ (-α * q - 1)) ≤
        ENNReal.ofReal ((C_P * C_sup) ^ (q / p) * 2 ^ (α * q) * (2 : ℝ) ^ (j + 1)) *
          (∑' k : ℕ,
            ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * (β / 2) * P)) * c (j + k)) ^ (q / p) := by
      intro r hr
      have h1r_ge : (2 : ℝ)⁻¹ ^ (j + 1) < 1 - r := by linarith [hr.2]
      have h1r_pos : 0 < 1 - r := (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (j + 1)).trans h1r_ge
      have hwt_le : (1 - r) ^ (-α * q - 1) ≤
          2 ^ (α * q) * (2 : ℝ) ^ (j + 1) * ((2 : ℝ)⁻¹ ^ j) ^ (-α * q) := by
        have h1 : (1 - r) ^ (-α * q - 1) ≤ ((2 : ℝ)⁻¹ ^ (j + 1)) ^ (-α * q - 1) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1r_ge.le (by nlinarith)
        refine h1.trans_eq ?_
        rw [show -α * q - 1 = -(α * q) - 1 by ring, Real.rpow_sub (by positivity), Real.rpow_one,
          pow_succ, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, div_eq_mul_inv, mul_inv, inv_pow,
          inv_inv, inv_inv, pow_succ, show -(α * q) = -α * q by ring]
        ring
      have hfactor : ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (-α * q)) =
          (ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (-β * P))) ^ (q / p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hqp.le, ← Real.rpow_mul (by positivity)]
        congr 2; dsimp [β, P]; field_simp [hp.ne', ht0.ne']
      calc (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ P)) ^ (q / p) *
              ENNReal.ofReal ((1 - r) ^ (-α * q - 1))
          ≤ (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ P)) ^ (q / p) *
              (ENNReal.ofReal (2 ^ (α * q) * (2 : ℝ) ^ (j + 1)) *
                (ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (-β * P))) ^ (q / p)) := by
            refine mul_le_mul_right ?_ _
            rw [← hfactor, ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal hwt_le
        _ = ENNReal.ofReal (2 ^ (α * q) * (2 : ℝ) ^ (j + 1)) *
              (ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (-β * P)) *
                ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                  ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ P)) ^ (q / p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hqp.le]; ring
        _ ≤ ENNReal.ofReal (2 ^ (α * q) * (2 : ℝ) ^ (j + 1)) *
              (ENNReal.ofReal (C_P * C_sup) *
                ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * (β / 2) * P)) *
                  c (j + k)) ^ (q / p) :=
            mul_le_mul_right (ENNReal.rpow_le_rpow (hinner_dyad j r hr) hqp.le) _
        _ = ENNReal.ofReal ((C_P * C_sup) ^ (q / p) * 2 ^ (α * q) * (2 : ℝ) ^ (j + 1)) *
              (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * (β / 2) * P)) *
                c (j + k)) ^ (q / p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hqp.le,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hqp.le, ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    have hvol : volume (I j) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + 1)) := by
      dsimp [I]; rw [Real.volume_Ioo]
      congr 1; rw [pow_succ]; ring
    have hint_j := (setLIntegral_mono' (μ := volume) measurableSet_Ioo hpt_r).trans_eq
      (setLIntegral_const (μ := volume) (I j) _)
    rw [hvol, mul_assoc, mul_comm _ (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + 1))), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)] at hint_j
    have hcancel : (C_P * C_sup) ^ (q / p) * 2 ^ (α * q) * (2 : ℝ) ^ (j + 1) *
        (2 : ℝ)⁻¹ ^ (j + 1) = 2 ^ (α * q) * (C_P * C_sup) ^ (q / p) := by
      rw [inv_pow]; field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) (j + 1)).ne']
    rw [hcancel] at hint_j
    refine hint_j.trans ?_
    refine (mul_le_mul_right (htsum_qp _) _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hqp.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hqp.le, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num)]
    congr 3
    have hPQ : P * (q / p) = Q := by dsimp [P, Q]; field_simp [hp.ne']
    calc (k : ℝ) * (β / 4 * P) * (q / p) + -(k : ℝ) * (β / 2) * P * (q / p)
        = -(k : ℝ) * (β / 4) * (P * (q / p)) := by ring
      _ = -(k : ℝ) * (β / 4) * Q := by rw [hPQ]
  refine (tsum_le_tsum hshell_le).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [tsum_comm]
  have hshift_sum : ∀ k : ℕ,
      (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * (β / 4) * Q)) * (c (j + k)) ^ (q / p)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * (β / 4) * Q)) * (∑' m : ℕ, (c m) ^ (q / p)) := by
    intro k
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul_right ?_ _
    exact tsum_comp_le_tsum_of_injective (add_left_injective k) (fun m ↦ (c m) ^ (q / p))
  refine (tsum_le_tsum hshift_sum).trans_lt ?_
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ hc_sum
  have hq_pos : 0 < (2 : ℝ) ^ (-(β / 4) * Q) := by positivity
  have hq_lt : (2 : ℝ) ^ (-(β / 4) * Q) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  have hgeom : (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * (β / 4) * Q))) =
      ENNReal.ofReal (∑' k : ℕ, ((2 : ℝ) ^ (-(β / 4) * Q)) ^ k) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hq_pos.le k)
      (summable_geometric_of_lt_one hq_pos.le hq_lt)]
    refine tsum_congr fun k ↦ ?_
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [hgeom]
  exact ENNReal.ofReal_lt_top

/-! ### 3. Supercritical Case (`1 ≤ α * p`) via Disjoint Radial Annuli -/

/-- Local Lipschitz bound for a bounded holomorphic function on `𝔻`: if `‖Θ‖ ≤ 1` on `𝔻`,
`z ∈ 𝔻`, `d = 1 - ‖z‖`, and `‖w - z‖ ≤ d / 8`, then `‖Θ w - Θ z‖ ≤ 1 / 4`. -/
private lemma norm_sub_le_quarter_of_norm_sub_le {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ (Metric.ball (0 : ℂ) 1))
    (hbound : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖Θ w‖ ≤ 1)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : ‖w - z‖ ≤ (1 - ‖z‖) / 8) :
    ‖Θ w - Θ z‖ ≤ 1 / 4 := by
  have hd : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  let g : ℝ → ℂ := fun t ↦ Θ (z + (t : ℂ) * (w - z))
  let g' : ℝ → ℂ := fun t ↦ deriv Θ (z + (t : ℂ) * (w - z)) * (w - z)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      z + (t : ℂ) * (w - z) ∈ Metric.ball (0 : ℂ) 1 ∧
        (1 - ‖z‖) / 2 < 1 - ‖z + (t : ℂ) * (w - z)‖ := by
    intro t ht
    have hnorm : ‖z + (t : ℂ) * (w - z)‖ ≤ ‖z‖ + (1 - ‖z‖) / 8 := by
      calc ‖z + (t : ℂ) * (w - z)‖
          ≤ ‖z‖ + ‖(t : ℂ) * (w - z)‖ := norm_add_le _ _
        _ = ‖z‖ + t * ‖w - z‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        _ ≤ ‖z‖ + 1 * ((1 - ‖z‖) / 8) := by
            gcongr; exact ht.2
        _ = ‖z‖ + (1 - ‖z‖) / 8 := by ring
    exact ⟨by rw [mem_ball_zero_iff]; linarith, by linarith⟩
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hΘt : HasDerivAt Θ (deriv Θ (z + (t : ℂ) * (w - z))) (z + (t : ℂ) * (w - z)) :=
      (hΘ.differentiableAt (Metric.isOpen_ball.mem_nhds (hseg t ht).1)).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ z + (s : ℂ) * (w - z)) (w - z) t := by
      simpa using (hasDerivAt_const t z).fun_add
        ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w - z))
    have hcomp := HasDerivAt.scomp t hΘt hlin
    simpa [g, g', Function.comp_def, smul_eq_mul, mul_comm] using hcomp
  have hcont_g' : ContinuousOn g' (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ((hΘ.deriv Metric.isOpen_ball).continuousOn.comp
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
      fun t ht ↦ (hseg t ht).1).mul continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_g'.intervalIntegrable
  have hbd_g' : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖g' t‖ ≤ 1 / 4 := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    let u : ℂ := z + (t : ℂ) * (w - z)
    have hu_sub : Metric.closedBall u ((1 - ‖z‖) / 2) ⊆ Metric.ball (0 : ℂ) 1 := by
      intro x hx
      rw [mem_closedBall, dist_eq_norm] at hx
      rw [mem_ball_zero_iff]
      have htri : ‖x‖ ≤ ‖x - u‖ + ‖u‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - u) u
      linarith [(hseg t ht_icc).2]
    have hcauchy := norm_iteratedDeriv_le_of_sphere_bound (n := 1) (hf := hΘ.mono hu_sub)
      (hR := half_pos hd) (M := 1) fun x hx ↦ hbound x (hu_sub (Metric.sphere_subset_closedBall hx))
    simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one, pow_one] at hcauchy
    dsimp [g']
    rw [norm_mul]
    calc ‖deriv Θ u‖ * ‖w - z‖
        ≤ (1 / ((1 - ‖z‖) / 2)) * ((1 - ‖z‖) / 8) :=
          mul_le_mul hcauchy hw (norm_nonneg _) (by positivity)
      _ = 1 / 4 := by field_simp [hd.ne']; ring
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hbd_g'
  have hsub_eq : g 1 - g 0 = Θ w - Θ z := by simp [g]
  rw [hftc, hsub_eq, sub_zero, abs_one, mul_one] at hnorm_int
  exact hnorm_int

/-- **Supercritical Besov resolution (`1 ≤ α * p`)**: if an inner function `Θ` has finite radial
defect integral with `1 ≤ α * p`, then `Θ` is bounded away from zero near `∂𝔻`, and hence is a
finite Blaschke product belonging to `B_α^{p, q}(𝔻)`. -/
theorem memAnalyticBesovSpace_of_defect_lt_top_of_one_le_mul {Θ : ℂ → ℂ}
    (hΘ : Complex.IsDiskInnerFunction Θ)
    {p q α t : ℝ} (hp : 0 < p) (hq : 0 < q) (hα : 0 < α) (ht : 0 < t)
    (hαp : 1 ≤ α * p)
    (hdef : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal ((1 - ‖Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) ^ (p * t))) ^
          (q / p) *
        ENNReal.ofReal ((1 - r) ^ (-α * q - 1))) < ⊤) :
    Complex.MemAnalyticBesovSpace Θ α p q := by
  have hpt : 0 < p * t := mul_pos hp ht
  have hqp : 0 < q / p := div_pos hq hp
  -- Constant lower bound contributed by any point `z` with `1 / 2 ≤ ‖z‖ < 1` and `‖Θ z‖ < 1 / 2`.
  let c₀ : ℝ := (((1 / 4 : ℝ) ^ (p * t) / 16) ^ (q / p)) / 16
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hpoint_lb : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 / 2 ≤ ‖z‖ → ‖Θ z‖ < 1 / 2 →
      ENNReal.ofReal c₀ ≤
        ∫⁻ r in Set.Ioo ‖z‖ (‖z‖ + (1 - ‖z‖) / 16),
          (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t))) ^ (q / p) *
            ENNReal.ofReal ((1 - r) ^ (-α * q - 1)) := by
    intro z hz hz_ge hΘz
    set d : ℝ := 1 - ‖z‖
    have hd_pos : 0 < d := sub_pos.mpr (mem_ball_zero_iff.mp hz)
    have hd_le : d ≤ 1 / 2 := by dsimp [d]; linarith
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (by linarith)
    let θ₀ : ℝ := if 0 < Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
    have hθ₀_pos : 0 < θ₀ := by
      dsimp [θ₀]; split_ifs with h
      · exact h
      · linarith [Complex.neg_pi_lt_arg z]
    have hθ₀_le : θ₀ ≤ 2 * Real.pi := by
      dsimp [θ₀]; split_ifs with h
      · linarith [Complex.arg_le_pi z]
      · push Not at h; linarith
    have hz_polar : ray ‖z‖ θ₀ = z := by
      dsimp [ray, θ₀]; split_ifs with h
      · exact Complex.norm_mul_exp_arg_mul_I z
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          simp [Complex.exp_two_pi_mul_I]
        rw [h2pi, mul_one]; exact Complex.norm_mul_exp_arg_mul_I z
    have hsub_int : ∃ a b : ℝ, a < b ∧ b - a = d / 16 ∧
        Set.Ioc a b ⊆ Set.Ioc (0 : ℝ) (2 * Real.pi) ∧
        ∀ θ ∈ Set.Ioc a b, |θ - θ₀| ≤ d / 16 := by
      have hd16_lt : d / 16 < Real.pi := by linarith [Real.pi_gt_three]
      by_cases hmid : θ₀ ≤ Real.pi
      · refine ⟨θ₀, θ₀ + d / 16, by linarith, by ring,
          fun θ hθ ↦ ⟨hθ₀_pos.trans hθ.1, by linarith [hθ.2]⟩,
          fun θ hθ ↦ by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]⟩
      · push Not at hmid
        refine ⟨θ₀ - d / 16, θ₀, by linarith, by ring,
          fun θ hθ ↦ ⟨by linarith [hθ.1], hθ.2.trans hθ₀_le⟩,
          fun θ hθ ↦ by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]⟩
    obtain ⟨a, b, hab, hba_len, hab_sub, hab_dist⟩ := hsub_int
    have hr_lb : ∀ r ∈ Set.Ioo ‖z‖ (‖z‖ + d / 16),
        ENNReal.ofReal ((((1 / 4 : ℝ) ^ (p * t) / 16) ^ (q / p)) * d ^ ((q / p) - α * q - 1)) ≤
          (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t))) ^ (q / p) *
            ENNReal.ofReal ((1 - r) ^ (-α * q - 1)) := by
      intro r hr
      have hinner_lb : ENNReal.ofReal (((1 / 4 : ℝ) ^ (p * t) / 16) * d) ≤
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t)) := by
        refine le_trans ?_ (lintegral_mono_set hab_sub)
        have hpt_θ : ∀ θ ∈ Set.Ioc a b,
            ENNReal.ofReal ((1 / 4 : ℝ) ^ (p * t)) ≤
              ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t)) := by
          intro θ hθ
          have hdist : ‖ray r θ - z‖ ≤ d / 8 := by
            rw [← hz_polar]
            have h1 : ray r θ - ray ‖z‖ θ₀ =
                ((r - ‖z‖ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
                  (‖z‖ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) -
                    Complex.exp ((θ₀ : ℂ) * Complex.I)) := by
              simp only [ray, Complex.ofReal_sub]; ring
            have hexp_dist : ‖Complex.exp ((θ : ℂ) * Complex.I) -
                Complex.exp ((θ₀ : ℂ) * Complex.I)‖ ≤ |θ - θ₀| := by
              have hfac : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((θ₀ : ℂ) * Complex.I) =
                  Complex.exp ((θ₀ : ℂ) * Complex.I) *
                    (Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ)) - 1) := by
                rw [mul_sub, mul_one, ← Complex.exp_add]
                congr 2; push_cast; ring
              rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
              exact Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ - θ₀)
            have hnorm_le : ‖ray r θ - ray ‖z‖ θ₀‖ ≤ |r - ‖z‖| + ‖z‖ * |θ - θ₀| := by
              rw [h1]
              calc ‖((r - ‖z‖ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
                      (‖z‖ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) -
                        Complex.exp ((θ₀ : ℂ) * Complex.I))‖
                  ≤ ‖((r - ‖z‖ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ +
                      ‖(‖z‖ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) -
                        Complex.exp ((θ₀ : ℂ) * Complex.I))‖ := norm_add_le _ _
                _ = |r - ‖z‖| + ‖z‖ * ‖Complex.exp ((θ : ℂ) * Complex.I) -
                      Complex.exp ((θ₀ : ℂ) * Complex.I)‖ := by
                    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                      Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_real,
                      Real.norm_of_nonneg (norm_nonneg z)]
                _ ≤ |r - ‖z‖| + ‖z‖ * |θ - θ₀| := by gcongr
            have hr_abs : |r - ‖z‖| ≤ d / 16 := by
              rw [abs_of_pos (sub_pos.mpr hr.1)]; linarith [hr.2]
            have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
            have hθ_d := hab_dist θ hθ
            nlinarith [abs_nonneg (θ - θ₀)]
          have hlip := norm_sub_le_quarter_of_norm_sub_le hΘ.differentiableOn
            (fun w hw ↦ hΘ.norm_le_one hw) hz hdist
          have hnorm_lt : ‖Θ (ray r θ)‖ ≤ 3 / 4 := by
            have htri := norm_sub_norm_le (Θ (ray r θ)) (Θ z)
            linarith
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by norm_num) (by linarith) hpt.le)
        calc ENNReal.ofReal (((1 / 4 : ℝ) ^ (p * t) / 16) * d)
            = ENNReal.ofReal ((1 / 4 : ℝ) ^ (p * t)) * volume (Set.Ioc a b) := by
              rw [Real.volume_Ioc, hba_len, ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
          _ = ∫⁻ _ in Set.Ioc a b, ENNReal.ofReal ((1 / 4 : ℝ) ^ (p * t)) :=
              (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ θ in Set.Ioc a b, ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t)) :=
              setLIntegral_mono' measurableSet_Ioc hpt_θ
      have h1r_le : 1 - r ≤ d := by dsimp [d]; linarith [hr.1]
      have h1r_pos : 0 < 1 - r := by dsimp [d] at hr; linarith [hr.2]
      have hwt_ge : ENNReal.ofReal (d ^ (-α * q - 1)) ≤
          ENNReal.ofReal ((1 - r) ^ (-α * q - 1)) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos h1r_pos h1r_le (by nlinarith))
      calc ENNReal.ofReal ((((1 / 4 : ℝ) ^ (p * t) / 16) ^ (q / p)) * d ^ ((q / p) - α * q - 1))
          = (ENNReal.ofReal (((1 / 4 : ℝ) ^ (p * t) / 16) * d)) ^ (q / p) *
              ENNReal.ofReal (d ^ (-α * q - 1)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hqp.le,
              Real.mul_rpow (by positivity) hd_pos.le, ← ENNReal.ofReal_mul (by positivity),
              mul_assoc, ← Real.rpow_add hd_pos]
            congr 3; ring
        _ ≤ (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t))) ^ (q / p) *
              ENNReal.ofReal ((1 - r) ^ (-α * q - 1)) :=
            mul_le_mul' (ENNReal.rpow_le_rpow hinner_lb hqp.le) hwt_ge
    have hvol_r : volume (Set.Ioo ‖z‖ (‖z‖ + d / 16)) = ENNReal.ofReal (d / 16) := by
      rw [Real.volume_Ioo]; congr 1; ring
    have hd_pow_ge : (1 : ℝ) ≤ d ^ ((q / p) - α * q) := by
      have hexp_nonpos : (q / p) - α * q ≤ 0 := by
        have h1 : q / p - α * q = (1 - α * p) * (q / p) := by field_simp [hp.ne']
        rw [h1]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hqp.le
      have hd_le1 : d ≤ 1 := by linarith
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd_pos hd_le1 hexp_nonpos
    calc ENNReal.ofReal c₀
        ≤ ENNReal.ofReal
            ((((1 / 4 : ℝ) ^ (p * t) / 16) ^ (q / p)) * d ^ ((q / p) - α * q) / 16) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [c₀]
          have h1 : (((1 / 4 : ℝ) ^ (p * t) / 16) ^ (q / p)) * 1 ≤
              (((1 / 4 : ℝ) ^ (p * t) / 16) ^ (q / p)) * d ^ ((q / p) - α * q) :=
            mul_le_mul_of_nonneg_left hd_pow_ge (by positivity)
          linarith
      _ = ENNReal.ofReal ((((1 / 4 : ℝ) ^ (p * t) / 16) ^ (q / p)) * d ^ ((q / p) - α * q - 1)) *
            volume (Set.Ioo ‖z‖ (‖z‖ + d / 16)) := by
          rw [hvol_r, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : d ^ ((q / p) - α * q - 1) * d = d ^ ((q / p) - α * q) := by
            conv_rhs => rw [show (q / p) - α * q = ((q / p) - α * q - 1) + 1 by ring]
            rw [Real.rpow_add hd_pos, Real.rpow_one]
          calc (((1 / 4 : ℝ) ^ (p * t) / 16) ^ (q / p)) * d ^ ((q / p) - α * q) / 16
              = (((1 / 4 : ℝ) ^ (p * t) / 16) ^ (q / p)) *
                  (d ^ ((q / p) - α * q - 1) * d) / 16 := by rw [hpow]
            _ = (((1 / 4 : ℝ) ^ (p * t) / 16) ^ (q / p)) * d ^ ((q / p) - α * q - 1) *
                  (d / 16) := by ring
      _ = ∫⁻ _ in Set.Ioo ‖z‖ (‖z‖ + d / 16),
            ENNReal.ofReal ((((1 / 4 : ℝ) ^ (p * t) / 16) ^ (q / p)) * d ^ ((q / p) - α * q - 1)) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ r in Set.Ioo ‖z‖ (‖z‖ + d / 16),
            (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t))) ^ (q / p) *
              ENNReal.ofReal ((1 - r) ^ (-α * q - 1)) :=
          setLIntegral_mono' measurableSet_Ioo hr_lb
  -- Deduce `Θ` stays `≥ 1 / 2` near `∂𝔻`, else build infinitely many disjoint shells.
  have hexists_R : ∃ R : ℝ, 0 ≤ R ∧ R < 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, R ≤ ‖z‖ → 1 / 2 ≤ ‖Θ z‖ := by
    by_contra hno
    push Not at hno
    have hstep : ∀ R : ℝ, 1 / 2 ≤ R → R < 1 →
        ∃ z : ℂ, z ∈ Metric.ball (0 : ℂ) 1 ∧ R ≤ ‖z‖ ∧ ‖Θ z‖ < 1 / 2 :=
      fun R hR0 hR1 ↦ hno R (by linarith) hR1
    choose next hnext_ball hnext_ge hnext_lt using hstep
    let S := {z : ℂ // z ∈ Metric.ball (0 : ℂ) 1 ∧ 1 / 2 ≤ ‖z‖ ∧ ‖Θ z‖ < 1 / 2}
    let s₀ : S :=
      ⟨next (1 / 2) le_rfl (by norm_num),
        hnext_ball _ _ _, hnext_ge _ _ _, hnext_lt _ _ _⟩
    let stepS : S → S := fun prev ↦
      have hR'_ge : 1 / 2 ≤ ‖prev.1‖ + (1 - ‖prev.1‖) / 16 := by
        linarith [prev.2.2.1, mem_ball_zero_iff.mp prev.2.1]
      have hR'_lt : ‖prev.1‖ + (1 - ‖prev.1‖) / 16 < 1 := by
        linarith [mem_ball_zero_iff.mp prev.2.1]
      ⟨next (‖prev.1‖ + (1 - ‖prev.1‖) / 16) hR'_ge hR'_lt,
        hnext_ball _ _ _, hR'_ge.trans (hnext_ge _ _ _), hnext_lt _ _ _⟩
    let seq : ℕ → S := fun n ↦ Nat.rec s₀ (fun _ prev ↦ stepS prev) n
    let J : ℕ → Set ℝ := fun n ↦ Set.Ioo ‖(seq n).1‖ (‖(seq n).1‖ + (1 - ‖(seq n).1‖) / 16)
    have hmono_end : ∀ n : ℕ, ‖(seq n).1‖ + (1 - ‖(seq n).1‖) / 16 ≤ ‖(seq (n + 1)).1‖ :=
      fun n ↦ hnext_ge (‖(seq n).1‖ + (1 - ‖(seq n).1‖) / 16)
        (by linarith [(seq n).2.2.1, mem_ball_zero_iff.mp (seq n).2.1])
        (by linarith [mem_ball_zero_iff.mp (seq n).2.1])
    have hmono_start : Monotone (fun n ↦ ‖(seq n).1‖) := monotone_nat_of_le_succ fun n ↦ by
      have h1 := hmono_end n
      have h2 := mem_ball_zero_iff.mp (seq n).2.1
      linarith
    have hdisj : Pairwise (Disjoint on J) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      rcases hij.lt_or_gt with h | h
      · have hle : ‖(seq i).1‖ + (1 - ‖(seq i).1‖) / 16 ≤ ‖(seq j).1‖ :=
          (hmono_end i).trans (hmono_start (Nat.succ_le_of_lt h))
        linarith [hxi.2, hxj.1]
      · have hle : ‖(seq j).1‖ + (1 - ‖(seq j).1‖) / 16 ≤ ‖(seq i).1‖ :=
          (hmono_end j).trans (hmono_start (Nat.succ_le_of_lt h))
        linarith [hxj.2, hxi.1]
    have hsub_Ioo : (⋃ n : ℕ, J n) ⊆ Set.Ioo (0 : ℝ) 1 := by
      refine iUnion_subset fun n r hr ↦ ⟨?_, ?_⟩
      · linarith [(seq n).2.2.1, hr.1]
      · linarith [mem_ball_zero_iff.mp (seq n).2.1, hr.2]
    have hinf : (⊤ : ℝ≥0∞) ≤ ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t))) ^ (q / p) *
          ENNReal.ofReal ((1 - r) ^ (-α * q - 1)) := by
      calc (⊤ : ℝ≥0∞)
          = ∑' _n : ℕ, ENNReal.ofReal c₀ :=
            (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hc₀_pos).ne').symm
        _ ≤ ∑' n : ℕ, ∫⁻ r in J n,
              (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t))) ^ (q / p) *
                ENNReal.ofReal ((1 - r) ^ (-α * q - 1)) :=
            tsum_le_tsum fun n ↦
              hpoint_lb (seq n).1 (seq n).2.1 (seq n).2.2.1 (seq n).2.2.2
        _ = ∫⁻ r in ⋃ n : ℕ, J n,
              (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t))) ^ (q / p) *
                ENNReal.ofReal ((1 - r) ^ (-α * q - 1)) :=
            (lintegral_iUnion (fun _ ↦ measurableSet_Ioo) hdisj _).symm
        _ ≤ ∫⁻ r in Set.Ioo (0 : ℝ) 1,
              (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t))) ^ (q / p) *
                ENNReal.ofReal ((1 - r) ^ (-α * q - 1)) :=
            lintegral_mono_set hsub_Ioo
    exact (hinf.trans_lt hdef).false
  obtain ⟨R, hR0, hR1, hge⟩ := hexists_R
  exact memAnalyticBesovSpace_of_norm_ge_near_boundary hΘ hR0 hR1 (by norm_num) hge hα.le hp hq

end PaperLib.Analysis.InnerFunctionRegularity
