/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerFunctionRegularity.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.AhernClark
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.BlaschkeFactorization
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.RadialMaximal
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.VectorMaximal

/-!
# Gröhn–Nicolau Derivative Hardy Space Characterization

This module proves the Ahern–Clark / Gröhn–Nicolau characterization unconditionally under standard
Lean axioms: for $1 / 2 < p < 1$, $\eta > 1$, and any inner function $\Theta$ on the open unit disc
`Metric.ball (0 : ℂ) 1`, the complex derivative $\Theta'$ belongs to the Hardy space
$H^p(\mathbb{D})$ if and only if $\Theta$ is a Blaschke product whose zero family $(z_k)_{k \in
\iota}$ satisfies
$$\int_0^{2\pi} \left(\sum_{z_k \in \Gamma_\eta(e^{i\theta})} (1 - \|z_k\|)^{-1}\right)^p d\theta
  < \infty.$$

## Proof outline

1. **Singular elimination**: by `exists_blaschkeProduct_of_memDiskHardySpace_deriv` (from
   `AhernClark`), any inner function $\Theta$ with $\Theta' \in H^p(\mathbb{D})$ ($p > 1 / 2$) is a
   Blaschke product.
2. **Forward Stolz-angle bound ($\Rightarrow$)**: for a Blaschke product $\Theta$ with zeros
   $(z_k)$, choosing $r \in [0, 1)$ sufficiently close to $1$ for each finite subset $F$ of zeros
   in $\Gamma_\eta(e^{i\theta})$ bounds $\sum_{k \in F} (1 - \|z_k\|)^{-1}$ by
   $4 (1 + \eta)^2 N(\Theta')(\theta)$, whence the Stolz-angle $L^p$ integral is finite by
   `lintegral_diskRadialMaximal_rpow_lt_top`.
3. **Reverse Hardy-space bound ($\Leftarrow$)**: using `norm_deriv_blaschkeProduct_le`, the uniform
   estimate $\|1 - \overline{z_k} r e^{i\theta}\| \ge \frac{1}{2} \|e^{i\theta} - z_k\|$,
   pointwise majorization of $(1 - \|z_k\|) / \|e^{i\theta} - z_k\|^2$ by squared Hardy–Littlewood
   maximal functions of Stolz-window indicators, and the one-dimensional Fefferman–Stein
   $\ell^2$-maximal inequality (`lintegral_tsum_maximalFunction_sq_rpow_le`), we deduce a uniform
   $H^p(\mathbb{D})$ bound on `deriv Θ`.

## Main results

- `PaperLib.Analysis.InnerFunctionRegularity.grohnNicolau_memDiskHardySpace_deriv_inner_iff`:
  complete proof of the Ahern–Clark / Gröhn–Nicolau characterization for $1 / 2 < p < 1$ and
  $\eta > 1$.

## References

- P. R. Ahern and D. N. Clark, *On inner functions with $H^p$-derivative*, Michigan Math. J. 21
  (1974), 115–127. DOI: `10.1307/mmj/1029001255`.
- J. Gröhn and A. Nicolau, *Inner functions in certain Hardy–Sobolev spaces*, J. Funct. Anal. 272
  (2017), no. 6, 2463–2486, Theorem 1. DOI: `10.1016/j.jfa.2016.12.001`.
-/

public section

namespace PaperLib.Analysis.InnerFunctionRegularity

open Complex Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal

private lemma ray_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr1

/-! ### 1. Forward Stolz-Angle Bound (`⇒`) -/

section ForwardDirection

private lemma one_sub_pseudoDist_sq_ge_of_stolz {η θ r : ℝ} {a : ℂ}
    (hη : 0 ≤ η) (ha : a ∈ ball (0 : ℂ) 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (har : ‖a‖ ≤ r) (hstolz : a ∈ diskStolzRegion η θ) :
    (1 - r) / ((1 + η) ^ 2 * (1 - ‖a‖)) ≤
      1 - diskPseudoDist ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) a ^ 2 := by
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let w : ℂ := (r : ℂ) * ζ
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hw_norm : ‖w‖ = r := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hζ_norm, mul_one]
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr ha1
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hden_ne : 1 - star a * w ≠ 0 := by
    have h := norm_sub_norm_le (1 : ℂ) (star a * w)
    simp only [norm_one, norm_mul, norm_star, hw_norm] at h
    exact norm_pos_iff.mp (by nlinarith [norm_nonneg a])
  have hden_pos : 0 < ‖1 - star a * w‖ := norm_pos_iff.mpr hden_ne
  have hstar_eq : ‖1 - star a * ζ‖ = ‖a - ζ‖ := by
    have hζζ : ζ * star ζ = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hζ_norm, Complex.ofReal_one, one_pow]
    calc ‖1 - star a * ζ‖ = ‖star (1 - star a * ζ)‖ := (norm_star _).symm
      _ = ‖1 - a * star ζ‖ := by simp [mul_comm]
      _ = ‖ζ‖ * ‖1 - a * star ζ‖ := by rw [hζ_norm, one_mul]
      _ = ‖ζ * (1 - a * star ζ)‖ := (norm_mul _ _).symm
      _ = ‖ζ - a‖ := by
          rw [mul_sub, mul_one, mul_comm a (star ζ), ← mul_assoc, hζζ, one_mul]
      _ = ‖a - ζ‖ := norm_sub_rev ζ a
  have hden_le : ‖1 - star a * w‖ ≤ (1 + η) * (1 - ‖a‖) := by
    have hsplit : 1 - star a * w = (((1 - r : ℝ) : ℂ)) + (r : ℂ) * (1 - star a * ζ) := by
      dsimp only [w]; push_cast; ring
    rw [hsplit]
    calc ‖((1 - r : ℝ) : ℂ) + (r : ℂ) * (1 - star a * ζ)‖
        ≤ ‖((1 - r : ℝ) : ℂ)‖ + ‖(r : ℂ) * (1 - star a * ζ)‖ := norm_add_le _ _
      _ = (1 - r) + r * ‖a - ζ‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg h1r.le, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr0, hstar_eq]
      _ ≤ (1 - ‖a‖) + 1 * (η * (1 - ‖a‖)) := by
          have hst : ‖a - ζ‖ ≤ η * (1 - ‖a‖) := hstolz.2
          nlinarith [norm_nonneg (a - ζ)]
      _ = (1 + η) * (1 - ‖a‖) := by ring
  have hident : 1 - diskPseudoDist w a ^ 2 =
      (1 - r ^ 2) * (1 - ‖a‖ ^ 2) / ‖1 - star a * w‖ ^ 2 := by
    rw [diskPseudoDist_def, diskMobiusSub_def, norm_div, div_pow,
      one_sub_div (pow_ne_zero 2 hden_pos.ne'),
      norm_one_sub_star_mul_sq_sub_norm_sub_sq, hw_norm, mul_comm]
  rw [hident]
  have hnum_ge : (1 - r) * (1 - ‖a‖) ≤ (1 - r ^ 2) * (1 - ‖a‖ ^ 2) := by
    have h1 : 1 - r ≤ 1 - r ^ 2 := by nlinarith
    have h2 : 1 - ‖a‖ ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    exact mul_le_mul h1 h2 h1a.le (by nlinarith)
  have hden2 : ‖1 - star a * w‖ ^ 2 ≤ ((1 + η) * (1 - ‖a‖)) ^ 2 :=
    pow_le_pow_left₀ hden_pos.le hden_le 2
  calc (1 - r) / ((1 + η) ^ 2 * (1 - ‖a‖))
      = ((1 - r) * (1 - ‖a‖)) / ((1 + η) * (1 - ‖a‖)) ^ 2 := by
          field_simp [h1a.ne', (show (0 : ℝ) < 1 + η by linarith).ne']
    _ ≤ ((1 - r) * (1 - ‖a‖)) / ‖1 - star a * w‖ ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg h1r.le h1a.le) (sq_pos_of_pos hden_pos) hden2
    _ ≤ (1 - r ^ 2) * (1 - ‖a‖ ^ 2) / ‖1 - star a * w‖ ^ 2 :=
          div_le_div_of_nonneg_right hnum_ge (sq_nonneg _)

private lemma finset_prod_sq_le_exp_neg_sum {α : Type*} (F : Finset α) {d : α → ℝ}
    (hd0 : ∀ k ∈ F, 0 ≤ d k) :
    (∏ k ∈ F, d k) ^ 2 ≤ Real.exp (- ∑ k ∈ F, (1 - d k ^ 2)) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_pow, Finset.sum_insert ha, neg_add, Real.exp_add]
    have ha_le : d a ^ 2 ≤ Real.exp (-(1 - d a ^ 2)) := by
      have h := Real.add_one_le_exp (-(1 - d a ^ 2))
      linarith
    exact mul_le_mul ha_le (ih fun k hk ↦ hd0 k (Finset.mem_insert_of_mem hk))
      (sq_nonneg _) (Real.exp_pos _).le

private lemma stolzAngleZeroSum_le_radialMaximal {ι : Type*} {z : ι → ℂ} {Θ : ℂ → ℂ}
    (hB : IsDiskBlaschkeProductWithZeros Θ z) {η θ : ℝ} (hη : 1 < η)
    (hlim : Tendsto (fun ρ : ℝ ↦ ‖Θ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
      (𝓝[<] 1) (𝓝 1)) :
    stolzAngleZeroSum z η θ ≤
      ENNReal.ofReal (4 * (1 + η) ^ 2) * diskRadialMaximal (deriv Θ) θ := by
  classical
  rw [stolzAngleZeroSum_def, tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  let F' : Finset ι := F.filter (fun k ↦ z k ∈ diskStolzRegion η θ)
  have hsum_eq :
      ∑ k ∈ F, (diskStolzRegion η θ).indicator
          (fun w ↦ ENNReal.ofReal (1 / (1 - ‖w‖))) (z k) =
        ∑ k ∈ F', ENNReal.ofReal (1 / (1 - ‖z k‖)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : z k ∈ diskStolzRegion η θ <;> simp [hk]
  rw [hsum_eq]
  rcases F'.eq_empty_or_nonempty with hF' | hF'
  · simp [hF']
  · set A : ℝ := ∑ k ∈ F', 1 / (1 - ‖z k‖)
    have hterm_nonneg : ∀ k ∈ F', 0 ≤ 1 / (1 - ‖z k‖) := fun k hk ↦ by
      have hk_ball := (Finset.mem_filter.mp hk).2.1
      exact div_nonneg zero_le_one (sub_nonneg.mpr (mem_ball_zero_iff.mp hk_ball).le)
    have hA_nonneg : 0 ≤ A := Finset.sum_nonneg hterm_nonneg
    have hsum_ofReal : ∑ k ∈ F', ENNReal.ofReal (1 / (1 - ‖z k‖)) = ENNReal.ofReal A :=
      (ENNReal.ofReal_sum_of_nonneg hterm_nonneg).symm
    rw [hsum_ofReal]
    let r₀ : ℝ := F'.sup' hF' (fun k ↦ ‖z k‖)
    have hr₀_nonneg : 0 ≤ r₀ := by
      obtain ⟨k, hk⟩ := hF'
      exact (norm_nonneg (z k)).trans (Finset.le_sup' (fun k ↦ ‖z k‖) hk)
    have hr₀_lt : r₀ < 1 := by
      rw [Finset.sup'_lt_iff]
      intro k hk
      exact mem_ball_zero_iff.mp (Finset.mem_filter.mp hk).2.1
    let r : ℝ := max r₀ (1 - (1 + η) ^ 2 / (A + 1))
    have hr0 : 0 ≤ r := hr₀_nonneg.trans (le_max_left _ _)
    have hr1 : r < 1 := max_lt hr₀_lt (by
      have hpos : 0 < (1 + η) ^ 2 / (A + 1) := div_pos (by positivity) (by linarith)
      linarith)
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
    have h1r_le : 1 - r ≤ (1 + η) ^ 2 / (A + 1) := by
      have : 1 - (1 + η) ^ 2 / (A + 1) ≤ r := le_max_right _ _
      linarith
    let w : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hw_ball : w ∈ ball (0 : ℂ) 1 := ray_mem_ball hr0 hr1 θ
    set x : ℝ := ((1 - r) / (1 + η) ^ 2) * A
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by
      have hpos : 0 < (1 + η) ^ 2 := by positivity
      calc x ≤ (((1 + η) ^ 2 / (A + 1)) / (1 + η) ^ 2) * A :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1r_le hpos.le) hA_nonneg
        _ = A / (A + 1) := by field_simp [hpos.ne', (show (0 : ℝ) < A + 1 by linarith).ne']
        _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hsum_ge : x ≤ ∑ k ∈ F', (1 - diskPseudoDist w (z k) ^ 2) := by
      calc x = ∑ k ∈ F', (1 - r) / ((1 + η) ^ 2 * (1 - ‖z k‖)) := by
            dsimp only [x, A]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_one_div, div_div]
        _ ≤ ∑ k ∈ F', (1 - diskPseudoDist w (z k) ^ 2) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_stolz := (Finset.mem_filter.mp hk).2
            have hkr : ‖z k‖ ≤ r :=
              (Finset.le_sup' (fun k ↦ ‖z k‖) hk).trans (le_max_left _ _)
            exact one_sub_pseudoDist_sq_ge_of_stolz (by linarith) hk_stolz.1 hr0 hr1 hkr hk_stolz
    have hΘ_sq : ‖Θ w‖ ^ 2 ≤ Real.exp (-x) := by
      calc ‖Θ w‖ ^ 2 ≤ (∏ k ∈ F', diskPseudoDist w (z k)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              (norm_blaschkeProduct_le_finset_prod hB hw_ball F') 2
        _ ≤ Real.exp (- ∑ k ∈ F', (1 - diskPseudoDist w (z k) ^ 2)) :=
            finset_prod_sq_le_exp_neg_sum F' (fun k _ ↦ diskPseudoDist_nonneg _ _)
        _ ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    have hexp_le : Real.exp (-x) ≤ 1 - x / 2 := by
      have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      have hinv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by linarith) h1
      have h2 : (1 + x)⁻¹ ≤ 1 - x / 2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
      exact hinv.trans h2
    have hΘ_le1 : ‖Θ w‖ ≤ 1 := hB.isDiskInnerFunction.norm_le_one hw_ball
    have h1sub_ge : x / 4 ≤ 1 - ‖Θ w‖ := by
      have : 1 - ‖Θ w‖ ^ 2 = (1 - ‖Θ w‖) * (1 + ‖Θ w‖) := by ring
      nlinarith [norm_nonneg (Θ w)]
    have hA_le : A ≤ 4 * (1 + η) ^ 2 * ((1 - ‖Θ w‖) / (1 - r)) := by
      have hpos : 0 < (1 + η) ^ 2 := by positivity
      rw [mul_div_assoc', le_div_iff₀ h1r_pos]
      have hxeq : x * (1 + η) ^ 2 = (1 - r) * A := by
        dsimp only [x]; field_simp [hpos.ne']
      nlinarith
    have hrad := one_sub_norm_div_le_radialMaximal hB.isDiskInnerFunction hlim hr0 hr1
    calc ENNReal.ofReal A
        ≤ ENNReal.ofReal (4 * (1 + η) ^ 2 * ((1 - ‖Θ w‖) / (1 - r))) :=
          ENNReal.ofReal_le_ofReal hA_le
      _ = ENNReal.ofReal (4 * (1 + η) ^ 2) * ENNReal.ofReal ((1 - ‖Θ w‖) / (1 - r)) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (4 * (1 + η) ^ 2) * diskRadialMaximal (deriv Θ) θ :=
          mul_le_mul_right hrad _

private lemma stolzAngleZeroSumIntegral_lt_top_of_blaschke {ι : Type*} {z : ι → ℂ} {Θ : ℂ → ℂ}
    (hB : IsDiskBlaschkeProductWithZeros Θ z) {p η : ℝ} (hp : 0 < p) (hη : 1 < η)
    (hderiv : MemDiskHardySpace (deriv Θ) p) :
    stolzAngleZeroSumIntegral z η p < ⊤ := by
  rw [stolzAngleZeroSumIntegral_def]
  have hae : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)),
      stolzAngleZeroSum z η θ ^ p ≤
        ENNReal.ofReal ((4 * (1 + η) ^ 2) ^ p) * diskRadialMaximal (deriv Θ) θ ^ p := by
    filter_upwards [hB.isDiskInnerFunction.ae_tendsto_norm_one] with θ hθ
    have h1 := ENNReal.rpow_le_rpow (stolzAngleZeroSum_le_radialMaximal hB hη hθ) hp.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le] at h1
    exact h1
  calc ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), stolzAngleZeroSum z η θ ^ p
      ≤ ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
          ENNReal.ofReal ((4 * (1 + η) ^ 2) ^ p) * diskRadialMaximal (deriv Θ) θ ^ p :=
        lintegral_mono_ae hae
    _ = ENNReal.ofReal ((4 * (1 + η) ^ 2) ^ p) *
          ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), diskRadialMaximal (deriv Θ) θ ^ p :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lintegral_diskRadialMaximal_rpow_lt_top hderiv)

end ForwardDirection

/-! ### 2. Reverse Hardy-Space Bound (`⇐`) -/

section ReverseDirection

private lemma countable_of_satisfiesDiskBlaschkeCondition {ι : Type*} {z : ι → ℂ}
    (hz : SatisfiesDiskBlaschkeCondition z) : Countable ι := by
  have hsupp : Function.support (fun k : ι ↦ 1 - ‖z k‖) = Set.univ := by
    ext k
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (sub_pos.mpr (mem_ball_zero_iff.mp (hz.mem_ball k))).ne'
  have hcnt : (Set.univ : Set ι).Countable := hsupp ▸ hz.summable.countable_support
  exact Set.countable_univ_iff.mp hcnt

private lemma ofReal_tsum_le_tsum_ofReal {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (∑' a, f a) ≤ ∑' a, ENNReal.ofReal (f a) := by
  by_cases hsum : Summable f
  · rw [ENNReal.ofReal_tsum_of_nonneg hf hsum]
  · rw [tsum_eq_zero_of_not_summable hsum, ENNReal.ofReal_zero]
    exact bot_le

private lemma norm_exp_I_sub_le_two_mul_norm_one_sub_star_mul {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - a‖ ≤
      2 * ‖1 - star a * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hζ : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hζζ : ζ * star ζ = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hζ, Complex.ofReal_one, one_pow]
  have heq : ‖1 - star a * ((r : ℂ) * ζ)‖ = ‖ζ - (r : ℂ) * a‖ := by
    calc ‖1 - star a * ((r : ℂ) * ζ)‖
        = ‖star (1 - star a * ((r : ℂ) * ζ))‖ := (norm_star _).symm
      _ = ‖1 - (r : ℂ) * a * star ζ‖ := by
          simp [star_mul, mul_assoc, mul_comm, mul_left_comm]
      _ = ‖ζ‖ * ‖1 - (r : ℂ) * a * star ζ‖ := by rw [hζ, one_mul]
      _ = ‖ζ * (1 - (r : ℂ) * a * star ζ)‖ := (norm_mul _ _).symm
      _ = ‖ζ - (r : ℂ) * a‖ := by
          rw [mul_sub, mul_one, mul_comm ((r : ℂ) * a) (star ζ), ← mul_assoc, hζζ, one_mul]
  rw [heq]
  have h1r_le : 1 - r ≤ ‖ζ - (r : ℂ) * a‖ := by
    have htri := norm_sub_norm_le ζ ((r : ℂ) * a)
    rw [hζ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0] at htri
    nlinarith [(mem_ball_zero_iff.mp ha).le]
  have hsplit : ζ - a = (ζ - (r : ℂ) * a) - ((1 - r : ℝ) : ℂ) * a := by
    push_cast; ring
  calc ‖ζ - a‖ = ‖(ζ - (r : ℂ) * a) - ((1 - r : ℝ) : ℂ) * a‖ := by rw [hsplit]
    _ ≤ ‖ζ - (r : ℂ) * a‖ + ‖((1 - r : ℝ) : ℂ) * a‖ := norm_sub_le _ _
    _ = ‖ζ - (r : ℂ) * a‖ + (1 - r) * ‖a‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    _ ≤ ‖ζ - (r : ℂ) * a‖ + (1 - r) := by
        nlinarith [(mem_ball_zero_iff.mp ha).le]
    _ ≤ 2 * ‖ζ - (r : ℂ) * a‖ := by linarith

private lemma exists_angle_close_to (a : ℂ) (θ : ℝ) :
    ∃ φ : ℝ, |φ - θ| ≤ Real.pi ∧ a = (‖a‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
  by_cases ha0 : a = 0
  · subst ha0; exact ⟨θ, by simp [Real.pi_pos.le], by simp⟩
  · let α : ℝ := Complex.arg a
    let k : ℤ := ⌊(θ - α) / (2 * Real.pi) + 1 / 2⌋
    let φ : ℝ := α + (k : ℝ) * (2 * Real.pi)
    refine ⟨φ, ?_, ?_⟩
    · have h1 : (k : ℝ) ≤ (θ - α) / (2 * Real.pi) + 1 / 2 := Int.floor_le _
      have h2 : (θ - α) / (2 * Real.pi) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
      have hm1 : (k : ℝ) * (2 * Real.pi) ≤ ((θ - α) / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right h1 h2pi.le
      have hm2 : ((θ - α) / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) <
          ((k : ℝ) + 1) * (2 * Real.pi) := mul_lt_mul_of_pos_right h2 h2pi
      have hsimp : ((θ - α) / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) = θ - α + Real.pi := by
        field_simp [h2pi.ne']
      rw [hsimp] at hm1 hm2
      rw [abs_le]
      dsimp only [φ]
      constructor <;> linarith
    · dsimp only [φ]
      push_cast
      rw [add_mul, Complex.exp_add,
        show (k : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) by
          ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
      exact (Complex.norm_mul_exp_arg_mul_I a).symm

private noncomputable def stolzWindowFn (η : ℝ) (a : ℂ) : ℝ → ℝ≥0∞ :=
  {t : ℝ | t ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) ∧ a ∈ diskStolzRegion η t}.indicator
    (fun _ ↦ ENNReal.ofReal (1 / Real.sqrt (1 - ‖a‖)))

private lemma measurable_stolzWindowFn (η : ℝ) (a : ℂ) : Measurable (stolzWindowFn η a) := by
  have hset : MeasurableSet
      {t : ℝ | t ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) ∧ a ∈ diskStolzRegion η t} := by
    have hcont : Continuous (fun t : ℝ ↦ ‖a - Complex.exp ((t : ℂ) * Complex.I)‖) :=
      continuous_norm.comp (continuous_const.sub (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)))
    have hst : MeasurableSet {t : ℝ | a ∈ diskStolzRegion η t} := by
      by_cases ha : a ∈ ball (0 : ℂ) 1
      · have heq : {t : ℝ | a ∈ diskStolzRegion η t} =
            {t : ℝ | ‖a - Complex.exp ((t : ℂ) * Complex.I)‖ ≤ η * (1 - ‖a‖)} := by
          ext t; simp [mem_diskStolzRegion_iff, ha]
        rw [heq]
        exact (isClosed_le hcont continuous_const).measurableSet
      · have heq : {t : ℝ | a ∈ diskStolzRegion η t} = ∅ := by
          ext t; simp [mem_diskStolzRegion_iff, ha]
        rw [heq]; exact MeasurableSet.empty
    exact measurableSet_Icc.inter hst
  exact measurable_const.indicator hset

private lemma stolzWindowFn_sq_eq {η : ℝ} {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (t : ℝ) :
    stolzWindowFn η a t ^ (2 : ℝ) =
      (Set.Icc (-2 * Real.pi) (4 * Real.pi)).indicator
        (fun x ↦ (diskStolzRegion η x).indicator
          (fun w ↦ ENNReal.ofReal (1 / (1 - ‖w‖))) a) t := by
  have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr (mem_ball_zero_iff.mp ha)
  dsimp only [stolzWindowFn]
  by_cases ht : t ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi)
  · by_cases hst : a ∈ diskStolzRegion η t
    · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | t ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) ∧
            a ∈ diskStolzRegion η t} from ⟨ht, hst⟩),
        Set.indicator_of_mem ht, Set.indicator_of_mem hst]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_two, div_pow, one_pow, Real.sq_sqrt h1a.le]
    · have hnot : t ∉ {t : ℝ | t ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) ∧
          a ∈ diskStolzRegion η t} := fun h ↦ hst h.2
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem ht, Set.indicator_of_notMem hst,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  · have hnot : t ∉ {t : ℝ | t ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) ∧
        a ∈ diskStolzRegion η t} := fun h ↦ ht h.1
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem ht,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma poisson_le_maximalFunction_stolzWindow {η : ℝ} (hη : 1 < η)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 (2 * Real.pi)) :
    ENNReal.ofReal ((1 - ‖a‖) / ‖Complex.exp ((θ : ℂ) * Complex.I) - a‖ ^ 2) ≤
      ENNReal.ofReal (((Real.pi + 2) / min ((η - 1) / 2) 1) ^ 2) *
        TauCeti.maximalFunction volume (stolzWindowFn η a) θ ^ (2 : ℝ) := by
  set δ : ℝ := min ((η - 1) / 2) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have h1δ_le : 1 + δ ≤ η := by linarith [min_le_left ((η - 1) / 2) 1]
  set d : ℝ := 1 - ‖a‖
  have hd_pos : 0 < d := sub_pos.mpr (mem_ball_zero_iff.mp ha)
  have hd_le1 : d ≤ 1 := by linarith [norm_nonneg a]
  obtain ⟨φ, hφ_dist, ha_eq⟩ := exists_angle_close_to a θ
  let J : Set ℝ := Set.Icc (φ - δ * d) (φ + δ * d)
  let R : ℝ := |φ - θ| + δ * d + d
  have hR_pos : 0 < R := by positivity
  have hJ_sub_ball : J ⊆ ball θ R := by
    intro t ht
    rw [mem_ball, Real.dist_eq]
    have h1 : |t - φ| ≤ δ * d := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc |t - θ| = |(t - φ) + (φ - θ)| := by ring_nf
      _ ≤ |t - φ| + |φ - θ| := abs_add_le _ _
      _ ≤ δ * d + |φ - θ| := by linarith
      _ < R := by dsimp only [R]; linarith
  have hJ_sub_win : J ⊆ Set.Icc (-2 * Real.pi) (4 * Real.pi) := by
    intro t ht
    have hφ_bounds := abs_le.mp hφ_dist
    have hδd : δ * d ≤ 1 := by nlinarith
    have hpi : 3 < Real.pi := Real.pi_gt_three
    exact ⟨by linarith [hθ.1, hφ_bounds.1, ht.1], by linarith [hθ.2, hφ_bounds.2, ht.2]⟩
  have hJ_stolz : ∀ t ∈ J, a ∈ diskStolzRegion η t := by
    intro t ht
    refine ⟨ha, ?_⟩
    have htφ : |φ - t| ≤ δ * d := by
      rw [abs_sub_comm]
      exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 : a - Complex.exp ((t : ℂ) * Complex.I) =
        ((‖a‖ : ℂ) - 1) * Complex.exp ((φ : ℂ) * Complex.I) +
          (Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)) := by
      conv_lhs => rw [ha_eq]
      ring
    rw [h1]
    calc ‖((‖a‖ : ℂ) - 1) * Complex.exp ((φ : ℂ) * Complex.I) +
            (Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I))‖
        ≤ ‖((‖a‖ : ℂ) - 1) * Complex.exp ((φ : ℂ) * Complex.I)‖ +
            ‖Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)‖ :=
          norm_add_le _ _
      _ = d + ‖Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)‖ := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
            show ((‖a‖ : ℂ) - 1) = -((d : ℝ) : ℂ) by dsimp only [d]; push_cast; ring,
            norm_neg, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
      _ ≤ d + |φ - t| := add_le_add_right (norm_exp_I_sub_exp_I_le φ t) d
      _ ≤ d + δ * d := by linarith
      _ = (1 + δ) * d := by ring
      _ ≤ η * d := mul_le_mul_of_nonneg_right h1δ_le hd_pos.le
  -- Bound `R` by `(π + 2) * ‖e^{iθ} - a‖`.
  set dist_a : ℝ := ‖Complex.exp ((θ : ℂ) * Complex.I) - a‖
  have hd_le_dist : d ≤ dist_a := by
    have h := norm_sub_norm_le (Complex.exp ((θ : ℂ) * Complex.I)) a
    rw [Complex.norm_exp_ofReal_mul_I] at h
    exact h
  have hdist_pos : 0 < dist_a := lt_of_lt_of_le hd_pos hd_le_dist
  have hφθ_le : |φ - θ| ≤ Real.pi * dist_a := by
    have htri : ‖Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤
        2 * dist_a := by
      have hsplit : Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I) =
          (1 - (‖a‖ : ℂ)) * Complex.exp ((φ : ℂ) * Complex.I) -
            (Complex.exp ((θ : ℂ) * Complex.I) - a) := by
        rw [sub_mul, one_mul, ← ha_eq]
        ring
      rw [hsplit]
      calc ‖(1 - (‖a‖ : ℂ)) * Complex.exp ((φ : ℂ) * Complex.I) -
              (Complex.exp ((θ : ℂ) * Complex.I) - a)‖
          ≤ ‖(1 - (‖a‖ : ℂ)) * Complex.exp ((φ : ℂ) * Complex.I)‖ + dist_a := norm_sub_le _ _
        _ = d + dist_a := by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
              show (1 - (‖a‖ : ℂ)) = ((d : ℝ) : ℂ) by dsimp only [d]; push_cast; ring,
              Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
        _ ≤ 2 * dist_a := by linarith
    have hjordan := two_div_pi_mul_abs_le_norm_exp_I_sub hφ_dist
    have hmul := mul_le_mul_of_nonneg_left (hjordan.trans htri)
      (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    have hleft : Real.pi / 2 * (2 / Real.pi * |φ - θ|) = |φ - θ| := by
      field_simp [Real.pi_pos.ne']
    have hright : Real.pi / 2 * (2 * dist_a) = Real.pi * dist_a := by ring
    linarith
  have hR_le : R ≤ (Real.pi + 2) * dist_a := by
    dsimp only [R]
    nlinarith
  -- Apply `TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction` on `ball θ R`.
  have hvol_ball : volume (ball θ R) = ENNReal.ofReal (2 * R) := by
    rw [Real.volume_ball]
  have hvol_J : volume J = ENNReal.ofReal (2 * δ * d) := by
    dsimp only [J]
    rw [Real.volume_Icc]
    congr 1; ring
  have hJ_int : ENNReal.ofReal (2 * δ * d) * ENNReal.ofReal (1 / Real.sqrt d) ≤
      ∫⁻ t in ball θ R, stolzWindowFn η a t := by
    calc ENNReal.ofReal (2 * δ * d) * ENNReal.ofReal (1 / Real.sqrt d)
        = ∫⁻ _t in J, ENNReal.ofReal (1 / Real.sqrt d) := by
            rw [setLIntegral_const, hvol_J, mul_comm]
      _ ≤ ∫⁻ t in J, stolzWindowFn η a t := by
            refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
            dsimp only [stolzWindowFn]
            rw [Set.indicator_of_mem (show t ∈ {t : ℝ | t ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) ∧
              a ∈ diskStolzRegion η t} from ⟨hJ_sub_win ht, hJ_stolz t ht⟩)]
      _ ≤ ∫⁻ t in ball θ R, stolzWindowFn η a t := lintegral_mono_set hJ_sub_ball
  have hmax := TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction
    (μ := volume) (f := stolzWindowFn η a) (x := θ) hR_pos
    (by rw [hvol_ball]; exact ENNReal.ofReal_ne_top)
  simp only [eNorm_eq_self, hvol_ball] at hmax
  have hcomb : ENNReal.ofReal (2 * δ * d * (1 / Real.sqrt d)) ≤
      ENNReal.ofReal (2 * R) * TauCeti.maximalFunction volume (stolzWindowFn η a) θ := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact hJ_int.trans hmax
  have hM_ge : ENNReal.ofReal (δ * Real.sqrt d / ((Real.pi + 2) * dist_a)) ≤
      TauCeti.maximalFunction volume (stolzWindowFn η a) θ := by
    have h2R_pos : 0 < 2 * R := by positivity
    have h2R_ne0 : ENNReal.ofReal (2 * R) ≠ 0 := (ENNReal.ofReal_pos.mpr h2R_pos).ne'
    have hdiv : ENNReal.ofReal (2 * δ * d * (1 / Real.sqrt d) / (2 * R)) ≤
        TauCeti.maximalFunction volume (stolzWindowFn η a) θ := by
      rw [ENNReal.ofReal_div_of_pos h2R_pos,
        ENNReal.div_le_iff_le_mul (Or.inl h2R_ne0) (Or.inl ENNReal.ofReal_ne_top)]
      rw [mul_comm (TauCeti.maximalFunction volume (stolzWindowFn η a) θ)]
      exact hcomb
    refine (ENNReal.ofReal_le_ofReal ?_).trans hdiv
    have hnum_eq : 2 * δ * d * (1 / Real.sqrt d) / (2 * R) = δ * Real.sqrt d / R := by
      have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
      have hne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      field_simp [hne]
      linarith
    rw [hnum_eq]
    exact div_le_div_of_nonneg_left (by positivity) hR_pos hR_le
  have hsq_M := ENNReal.rpow_le_rpow hM_ge (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2)] at hsq_M
  have hmul_M := mul_le_mul_right hsq_M (ENNReal.ofReal (((Real.pi + 2) / δ) ^ 2))
  refine le_trans ?_ hmul_M
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hπ2 : (Real.pi + 2) ≠ 0 := by positivity
  have hδne : δ ≠ 0 := hδ_pos.ne'
  have hdistne : dist_a ≠ 0 := hdist_pos.ne'
  have hrhs : ((Real.pi + 2) / δ) ^ 2 *
      (δ * Real.sqrt d / ((Real.pi + 2) * dist_a)) ^ (2 : ℝ) = d / dist_a ^ 2 := by
    rw [Real.rpow_two, div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le]
    field_simp [hπ2, hδne, hdistne]
  rw [hrhs]

private lemma stolzAngleZeroSum_periodic {ι : Type*} (z : ι → ℂ) (η θ : ℝ) :
    stolzAngleZeroSum z η (θ + 2 * Real.pi) = stolzAngleZeroSum z η θ := by
  have hreg : diskStolzRegion η (θ + 2 * Real.pi) = diskStolzRegion η θ := by
    ext w
    simp only [mem_diskStolzRegion_iff]
    have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  simp only [stolzAngleZeroSum_def, hreg]

private lemma lintegral_stolzWindow_sq_rpow {ι : Type*} {z : ι → ℂ}
    (hz : SatisfiesDiskBlaschkeCondition z) {η p : ℝ} (hp : 0 < p) :
    ∫⁻ t : ℝ, (∑' k : ι, stolzWindowFn η (z k) t ^ (2 : ℝ)) ^ p =
      3 * stolzAngleZeroSumIntegral z η p := by
  have heq : ∀ t : ℝ, (∑' k : ι, stolzWindowFn η (z k) t ^ (2 : ℝ)) ^ p =
      (Set.Icc (-2 * Real.pi) (4 * Real.pi)).indicator
        (fun x ↦ stolzAngleZeroSum z η x ^ p) t := by
    intro t
    by_cases ht : t ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi)
    · rw [Set.indicator_of_mem ht]
      congr 1
      rw [stolzAngleZeroSum_def]
      congr 1; ext k
      rw [stolzWindowFn_sq_eq (hz.mem_ball k) t, Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      have h0 : (∑' k : ι, stolzWindowFn η (z k) t ^ (2 : ℝ)) = 0 := by
        have hterm : ∀ k : ι, stolzWindowFn η (z k) t ^ (2 : ℝ) = 0 := fun k ↦ by
          rw [stolzWindowFn_sq_eq (hz.mem_ball k) t, Set.indicator_of_notMem ht]
        simp [hterm]
      rw [h0, ENNReal.zero_rpow_of_pos hp]
  simp_rw [heq]
  rw [lintegral_indicator measurableSet_Icc,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have hsplit1 : Set.Ioc (-2 * Real.pi) (4 * Real.pi) =
      Set.Ioc (-2 * Real.pi) 0 ∪ Set.Ioc 0 (4 * Real.pi) :=
    (Set.Ioc_union_Ioc_eq_Ioc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).symm
  have hsplit2 : Set.Ioc 0 (4 * Real.pi) =
      Set.Ioc 0 (2 * Real.pi) ∪ Set.Ioc (2 * Real.pi) (4 * Real.pi) :=
    (Set.Ioc_union_Ioc_eq_Ioc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).symm
  have hdisj1 : Disjoint (Set.Ioc (-2 * Real.pi) 0) (Set.Ioc 0 (4 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ not_lt.mpr hx.2 hy.1
  have hdisj2 : Disjoint (Set.Ioc 0 (2 * Real.pi)) (Set.Ioc (2 * Real.pi) (4 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ not_lt.mpr hx.2 hy.1
  rw [hsplit1, lintegral_union measurableSet_Ioc hdisj1,
    hsplit2, lintegral_union measurableSet_Ioc hdisj2]
  have hshift_left :
      ∫⁻ x in Set.Ioc (-2 * Real.pi) 0, stolzAngleZeroSum z η x ^ p =
        stolzAngleZeroSumIntegral z η p := by
    have h1 := lintegral_add_right_eq_self (μ := volume)
      (fun x : ℝ ↦ (Set.Ioc 0 (2 * Real.pi)).indicator (fun y ↦ stolzAngleZeroSum z η y ^ p) x)
      (2 * Real.pi)
    rw [lintegral_indicator measurableSet_Ioc] at h1
    rw [stolzAngleZeroSumIntegral_def, ← h1]
    have hfun : (fun x : ℝ ↦ (Set.Ioc 0 (2 * Real.pi)).indicator
        (fun y ↦ stolzAngleZeroSum z η y ^ p) (x + 2 * Real.pi)) =
        (Set.Ioc (-2 * Real.pi) 0).indicator (fun x ↦ stolzAngleZeroSum z η x ^ p) := by
      ext x
      by_cases hx : x ∈ Set.Ioc (-2 * Real.pi) 0
      · have hx' : x + 2 * Real.pi ∈ Set.Ioc 0 (2 * Real.pi) :=
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, stolzAngleZeroSum_periodic]
      · have hx' : x + 2 * Real.pi ∉ Set.Ioc 0 (2 * Real.pi) := fun h ↦
          hx ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
    rw [hfun, lintegral_indicator measurableSet_Ioc]
  have hshift_right :
      ∫⁻ x in Set.Ioc (2 * Real.pi) (4 * Real.pi), stolzAngleZeroSum z η x ^ p =
        stolzAngleZeroSumIntegral z η p := by
    have h1 := lintegral_add_right_eq_self (μ := volume)
      (fun x : ℝ ↦ (Set.Ioc (2 * Real.pi) (4 * Real.pi)).indicator
        (fun y ↦ stolzAngleZeroSum z η y ^ p) x) (2 * Real.pi)
    rw [lintegral_indicator measurableSet_Ioc] at h1
    rw [← h1, stolzAngleZeroSumIntegral_def]
    have hfun : (fun x : ℝ ↦ (Set.Ioc (2 * Real.pi) (4 * Real.pi)).indicator
        (fun y ↦ stolzAngleZeroSum z η y ^ p) (x + 2 * Real.pi)) =
        (Set.Ioc 0 (2 * Real.pi)).indicator (fun x ↦ stolzAngleZeroSum z η x ^ p) := by
      ext x
      by_cases hx : x ∈ Set.Ioc 0 (2 * Real.pi)
      · have hx' : x + 2 * Real.pi ∈ Set.Ioc (2 * Real.pi) (4 * Real.pi) :=
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, stolzAngleZeroSum_periodic]
      · have hx' : x + 2 * Real.pi ∉ Set.Ioc (2 * Real.pi) (4 * Real.pi) := fun h ↦
          hx ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
    rw [hfun, lintegral_indicator measurableSet_Ioc]
  rw [hshift_left, hshift_right, ← stolzAngleZeroSumIntegral_def]
  ring

private lemma memDiskHardySpace_deriv_of_blaschke_and_stolz {ι : Type*} {z : ι → ℂ} {Θ : ℂ → ℂ}
    {p η : ℝ} (hp₁ : 1 / 2 < p) (hp₂ : p < 1) (hη : 1 < η)
    (hB : IsDiskBlaschkeProductWithZeros Θ z)
    (hstolz : stolzAngleZeroSumIntegral z η p < ⊤) :
    MemDiskHardySpace (deriv Θ) p := by
  have hp0 : 0 < p := by linarith
  have : Countable ι :=
    countable_of_satisfiesDiskBlaschkeCondition hB.satisfiesDiskBlaschkeCondition
  have hdiff_deriv : DifferentiableOn ℂ (deriv Θ) (ball 0 1) :=
    ((hB.isDiskInnerFunction.differentiableOn.analyticOnNhd isOpen_ball).deriv).differentiableOn
  obtain ⟨C_FS, hC_FS_ne_top, hFS⟩ :=
    lintegral_tsum_maximalFunction_sq_rpow_le (g := fun k : ι ↦ stolzWindowFn η (z k))
      (fun k ↦ measurable_stolzWindowFn η (z k)) hp₁ hp₂
  set δ : ℝ := min ((η - 1) / 2) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
  set C₀ : ℝ := 8 * ((Real.pi + 2) / δ) ^ 2
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  set B_tot : ℝ≥0∞ :=
    ENNReal.ofReal (C₀ ^ p) * (C_FS * (3 * stolzAngleZeroSumIntegral z η p))
  have hB_tot_lt : B_tot < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top hC_FS_ne_top.lt_top
        (ENNReal.mul_lt_top (by norm_num) hstolz))
  set M : ℝ := ((2 * Real.pi)⁻¹ * B_tot.toReal) ^ (1 / p)
  have hM_nonneg : 0 ≤ M := Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    ENNReal.toReal_nonneg) _
  refine ⟨hdiff_deriv, hp0, M, hM_nonneg, fun r hr ↦ ?_⟩
  -- Uniform pointwise bound on `‖deriv Θ (r e^{iθ})‖` for `θ ∈ Ioc 0 (2π)`.
  have hpt : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal (‖deriv Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ≤
        ENNReal.ofReal (C₀ ^ p) *
          (∑' k : ι, TauCeti.maximalFunction volume (stolzWindowFn η (z k)) θ ^ (2 : ℝ)) ^ p := by
    intro θ hθ
    have hw_ball : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 :=
      ray_mem_ball hr.1 hr.2 θ
    have hderiv_le := norm_deriv_blaschkeProduct_le hB hw_ball
    have hnorm_enn :
        ENNReal.ofReal ‖deriv Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
          ENNReal.ofReal C₀ *
            ∑' k : ι, TauCeti.maximalFunction volume (stolzWindowFn η (z k)) θ ^ (2 : ℝ) := by
      have htsum_enn :
          ENNReal.ofReal (∑' k : ι,
            (1 - ‖z k‖ ^ 2) /
              ‖1 - star (z k) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) ≤
            ∑' k : ι, ENNReal.ofReal
              ((1 - ‖z k‖ ^ 2) /
                ‖1 - star (z k) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) :=
        ofReal_tsum_le_tsum_ofReal fun k ↦ div_nonneg
          (by nlinarith [mem_ball_zero_iff.mp (hB.satisfiesDiskBlaschkeCondition.mem_ball k),
            norm_nonneg (z k)])
          (sq_nonneg _)
      calc ENNReal.ofReal ‖deriv Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
          ≤ ∑' k : ι, ENNReal.ofReal
              ((1 - ‖z k‖ ^ 2) /
                ‖1 - star (z k) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) :=
            (ENNReal.ofReal_le_ofReal hderiv_le).trans htsum_enn
        _ ≤ ∑' k : ι, ENNReal.ofReal (8 * ((1 - ‖z k‖) /
              ‖Complex.exp ((θ : ℂ) * Complex.I) - z k‖ ^ 2)) := by
            refine tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal ?_
            have hk_ball := hB.satisfiesDiskBlaschkeCondition.mem_ball k
            have hk1 : ‖z k‖ < 1 := mem_ball_zero_iff.mp hk_ball
            have hnum : 1 - ‖z k‖ ^ 2 ≤ 2 * (1 - ‖z k‖) := by nlinarith [norm_nonneg (z k)]
            have hden_ge := norm_exp_I_sub_le_two_mul_norm_one_sub_star_mul hk_ball hr.1 hr.2 θ
            have hdist_pos : 0 < ‖Complex.exp ((θ : ℂ) * Complex.I) - z k‖ := by
              have h := norm_sub_norm_le (Complex.exp ((θ : ℂ) * Complex.I)) (z k)
              rw [Complex.norm_exp_ofReal_mul_I] at h
              linarith
            have hden_pos :
                0 < ‖1 - star (z k) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
              linarith
            have hden2 : ‖Complex.exp ((θ : ℂ) * Complex.I) - z k‖ ^ 2 / 4 ≤
                ‖1 - star (z k) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
              have hsq := pow_le_pow_left₀ hdist_pos.le hden_ge 2
              linarith
            calc (1 - ‖z k‖ ^ 2) /
                  ‖1 - star (z k) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2
                ≤ (2 * (1 - ‖z k‖)) /
                  ‖1 - star (z k) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 :=
                  div_le_div_of_nonneg_right hnum (sq_nonneg _)
              _ ≤ (2 * (1 - ‖z k‖)) /
                  (‖Complex.exp ((θ : ℂ) * Complex.I) - z k‖ ^ 2 / 4) :=
                  div_le_div_of_nonneg_left (by linarith) (by positivity) hden2
              _ = 8 * ((1 - ‖z k‖) / ‖Complex.exp ((θ : ℂ) * Complex.I) - z k‖ ^ 2) := by ring
        _ ≤ ∑' k : ι, ENNReal.ofReal C₀ *
              TauCeti.maximalFunction volume (stolzWindowFn η (z k)) θ ^ (2 : ℝ) := by
            refine tsum_le_tsum fun k ↦ ?_
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
            have hmax := poisson_le_maximalFunction_stolzWindow hη
              (hB.satisfiesDiskBlaschkeCondition.mem_ball k) hθ
            calc ENNReal.ofReal 8 *
                  ENNReal.ofReal ((1 - ‖z k‖) / ‖Complex.exp ((θ : ℂ) * Complex.I) - z k‖ ^ 2)
                ≤ ENNReal.ofReal 8 * (ENNReal.ofReal (((Real.pi + 2) / δ) ^ 2) *
                    TauCeti.maximalFunction volume (stolzWindowFn η (z k)) θ ^ (2 : ℝ)) :=
                  mul_le_mul_right hmax _
              _ = ENNReal.ofReal C₀ *
                    TauCeti.maximalFunction volume (stolzWindowFn η (z k)) θ ^ (2 : ℝ) := by
                  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
        _ = ENNReal.ofReal C₀ *
              ∑' k : ι, TauCeti.maximalFunction volume (stolzWindowFn η (z k)) θ ^ (2 : ℝ) :=
            ENNReal.tsum_mul_left
    have hrpow := ENNReal.rpow_le_rpow hnorm_enn hp0.le
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg hC₀_nonneg hp0.le] at hrpow
    exact hrpow
  have hlint_le :
      ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
        ENNReal.ofReal (‖deriv Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ≤ B_tot := by
    calc ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
            ENNReal.ofReal (‖deriv Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p)
        ≤ ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (C₀ ^ p) *
            (∑' k : ι, TauCeti.maximalFunction volume (stolzWindowFn η (z k)) θ ^ (2 : ℝ)) ^ p :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ = ENNReal.ofReal (C₀ ^ p) * ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
            (∑' k : ι, TauCeti.maximalFunction volume (stolzWindowFn η (z k)) θ ^ (2 : ℝ)) ^ p :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C₀ ^ p) * ∫⁻ θ : ℝ,
            (∑' k : ι, TauCeti.maximalFunction volume (stolzWindowFn η (z k)) θ ^ (2 : ℝ)) ^ p :=
          mul_le_mul_right (setLIntegral_le_lintegral _ _) _
      _ ≤ ENNReal.ofReal (C₀ ^ p) * (C_FS *
            ∫⁻ θ : ℝ, (∑' k : ι, stolzWindowFn η (z k) θ ^ (2 : ℝ)) ^ p) :=
          mul_le_mul_right hFS _
      _ = B_tot := by
          rw [lintegral_stolzWindow_sq_rpow hB.satisfiesDiskBlaschkeCondition hp0]
  have hcont_r : Continuous (fun θ : ℝ ↦
      ‖deriv Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) := by
    refine (continuous_norm.comp ?_).rpow_const fun _ ↦ Or.inr hp0.le
    exact hdiff_deriv.continuousOn.comp_continuous
      (continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)))
      (fun θ ↦ ray_mem_ball hr.1 hr.2 θ)
  have hint_r : IntegrableOn
      (fun θ : ℝ ↦ ‖deriv Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p)
      (Set.Ioc 0 (2 * Real.pi)) :=
    (hcont_r.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hbochner_le :
      ∫ θ in Set.Ioc 0 (2 * Real.pi),
        ‖deriv Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p ≤ B_tot.toReal := by
    have heq := ofReal_integral_eq_lintegral_ofReal hint_r
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    have h1 : ENNReal.ofReal (∫ θ in Set.Ioc 0 (2 * Real.pi),
        ‖deriv Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ≤
        ENNReal.ofReal B_tot.toReal := by
      rw [heq, ENNReal.ofReal_toReal hB_tot_lt.ne]
      exact hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
  rw [diskIntegralMeanLp_def]
  exact Real.rpow_le_rpow
    (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
    (mul_le_mul_of_nonneg_left hbochner_le (inv_nonneg.mpr Real.two_pi_pos.le))
    (one_div_pos.mpr hp0).le

end ReverseDirection

/-! ### 3. Main Theorem: Ahern–Clark / Gröhn–Nicolau Characterization -/

/-- **Ahern–Clark / Gröhn–Nicolau Derivative Hardy Characterization**: for $1 / 2 < p < 1$,
$\eta > 1$, and any inner function $\Theta$ on $\mathbb{D}$, the complex derivative $\Theta'$
belongs to the Hardy space $H^p(\mathbb{D})$ if and only if $\Theta$ is a Blaschke product on
$\mathbb{D}$ whose zero family $(z_k)_{k \in \iota}$ has finite Stolz-angle zero-sum $L^p$ integral
$\int_0^{2\pi} \left(\sum_{z_k \in \Gamma_\eta(e^{i\theta})} (1 - \|z_k\|)^{-1}\right)^p d\theta
< \infty$.

Proved unconditionally under standard Lean axioms. -/
theorem grohnNicolau_memDiskHardySpace_deriv_inner_iff {p η : ℝ}
    (hp₁ : 1 / 2 < p) (hp₂ : p < 1) (hη : 1 < η)
    {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    MemDiskHardySpace (deriv Θ) p ↔
      ∃ (ι : Type) (z : ι → ℂ),
        IsDiskBlaschkeProductWithZeros Θ z ∧ stolzAngleZeroSumIntegral z η p < ⊤ := by
  constructor
  · intro hderiv
    obtain ⟨ι, z, hΘ_bp⟩ := exists_blaschkeProduct_of_memDiskHardySpace_deriv hp₁ hΘ hderiv
    exact ⟨ι, z, hΘ_bp,
      stolzAngleZeroSumIntegral_lt_top_of_blaschke hΘ_bp (by linarith) hη hderiv⟩
  · rintro ⟨_, z, hB, hstolz⟩
    exact memDiskHardySpace_deriv_of_blaschke_and_stolz hp₁ hp₂ hη hB hstolz

end PaperLib.Analysis.InnerFunctionRegularity
