module

public import PaperLib.Analysis.SpecialFunctions.ConfluentHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Kummer's First Transformation and Gaussian Fourier Integrals

This module extends `PaperLib.Analysis.SpecialFunctions.ConfluentHypergeometric` with
Kummer's first transformation for the confluent hypergeometric function ${}_1\mathrm{F}_1$,
half-line Gaussian power-moment integrals, and exact evaluations of the Gaussian Fourier cosine
and sine integrals in terms of ${}_1\mathrm{F}_1$.

## Main declarations

* `SpecialFunctions.confluentHypergeometric_neg_eq_exp_mul`,
  `SpecialFunctions.confluentHypergeometric_neg_eq_exp_mul_real`,
  `SpecialFunctions.confluentHypergeometric_neg_eq_exp_mul_complex`:
  Kummer's first transformation ${}_1\mathrm{F}_1(a; b; -x) = e^{-x}\,{}_1\mathrm{F}_1(b - a; b; x)$
  over any `[RCLike 𝕂]`, with real and complex specializations.
* `SpecialFunctions.integrableOn_Ioi_rpow_mul_exp_neg_mul_sq`,
  `SpecialFunctions.integral_Ioi_rpow_mul_exp_neg_mul_sq`,
  `SpecialFunctions.integral_Ioi_pow_mul_exp_neg_mul_sq`:
  integrability and Gamma evaluation of half-line Gaussian power moments
  $\int_0^\infty t^\nu e^{-\gamma t^2}\,dt$.
* `SpecialFunctions.gaussianCosIntegral`, `SpecialFunctions.gaussianSinIntegral`:
  the half-line Gaussian Fourier cosine and sine integrals
  $\int_0^\infty t^\nu \cos(tz) e^{-\gamma t^2}\,dt$ and
  $\int_0^\infty t^\nu \sin(tz) e^{-\gamma t^2}\,dt$, together with symmetry properties,
  sharp integrability thresholds (including divergence at $\nu \le -1$ for all $z \in \mathbb{R}$
  for the cosine integral), and exact evaluations via ${}_1\mathrm{F}_1$ (Gradshteyn and Ryzhik
  3.952.7–8).
-/

public section

open Filter MeasureTheory Nat Set
open scoped SpecialFunctions Topology

namespace SpecialFunctions

/-! ### Kummer's first transformation -/

section KummerFirstTransformation

private lemma sum_range_succ_choose_mul {𝕂 : Type*} [CommRing 𝕂] (n : ℕ) (c : ℕ → 𝕂) :
    ∑ m ∈ Finset.range (n + 2), ((n + 1).choose m : 𝕂) * c m =
      (∑ m ∈ Finset.range (n + 1), (n.choose m : 𝕂) * c m) +
        ∑ m ∈ Finset.range (n + 1), (n.choose m : 𝕂) * c (m + 1) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hsplit :
      ∑ m ∈ Finset.range (n + 1), ((n + 1).choose (m + 1) : 𝕂) * c (m + 1) =
        (∑ m ∈ Finset.range (n + 1), (n.choose (m + 1) : 𝕂) * c (m + 1)) +
          ∑ m ∈ Finset.range (n + 1), (n.choose m : 𝕂) * c (m + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  rw [hsplit]
  have hshift :
      (∑ m ∈ Finset.range (n + 1), (n.choose (m + 1) : 𝕂) * c (m + 1)) + c 0 =
        ∑ m ∈ Finset.range (n + 1), (n.choose m : 𝕂) * c m := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  linear_combination hshift

private lemma ascPochhammer_succ_eval_left {𝕂 : Type*} [CommRing 𝕂] (a : 𝕂) (m : ℕ) :
    (ascPochhammer 𝕂 (m + 1)).eval a = a * (ascPochhammer 𝕂 m).eval (a + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval]
    push_cast
    ring

private lemma confluentHypergeometricCoefficient_eq {𝕂 : Type*} [Field 𝕂] (a b : 𝕂) (n : ℕ) :
    confluentHypergeometricCoefficient a b n =
      (n !⁻¹ : 𝕂) * (ascPochhammer 𝕂 n).eval a * ((ascPochhammer 𝕂 n).eval b)⁻¹ :=
  rfl

private lemma ascPochhammer_eval_ne_zero {𝕂 : Type*} [Field 𝕂]
    {b : 𝕂} (hb : ∀ k : ℕ, (k : 𝕂) ≠ -b) (n : ℕ) :
    (ascPochhammer 𝕂 n).eval b ≠ 0 :=
  (ascPochhammer_eval_eq_zero_iff n b).not.2 (by push Not; exact fun k _ ↦ hb k)

private lemma sum_choose_neg_one_pow_mul_ascPochhammer_div {𝕂 : Type*} [Field 𝕂]
    (n : ℕ) :
    ∀ {a b : 𝕂}, (∀ k : ℕ, (k : 𝕂) ≠ -b) →
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : 𝕂) * (-1 : 𝕂) ^ m *
          ((ascPochhammer 𝕂 m).eval a / (ascPochhammer 𝕂 m).eval b) =
        (ascPochhammer 𝕂 n).eval (b - a) / (ascPochhammer 𝕂 n).eval b := by
  induction n with
  | zero =>
    intro a b _
    simp
  | succ n ih =>
    intro a b hb
    have hb_succ : ∀ k : ℕ, (k : 𝕂) ≠ -(b + 1) := by
      intro k hk
      exact hb (k + 1) (by push_cast; linear_combination hk)
    have hb0 : b ≠ 0 := by
      intro h
      exact hb 0 (by simp [h])
    have hstep := sum_range_succ_choose_mul n
      (fun m ↦ (-1 : 𝕂) ^ m * ((ascPochhammer 𝕂 m).eval a / (ascPochhammer 𝕂 m).eval b))
    have hlhs :
        ∑ m ∈ Finset.range (n + 2),
          ((n + 1).choose m : 𝕂) * (-1 : 𝕂) ^ m *
            ((ascPochhammer 𝕂 m).eval a / (ascPochhammer 𝕂 m).eval b) =
        (∑ m ∈ Finset.range (n + 1),
          (n.choose m : 𝕂) * (-1 : 𝕂) ^ m *
            ((ascPochhammer 𝕂 m).eval a / (ascPochhammer 𝕂 m).eval b)) +
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : 𝕂) * (-1 : 𝕂) ^ (m + 1) *
            ((ascPochhammer 𝕂 (m + 1)).eval a / (ascPochhammer 𝕂 (m + 1)).eval b) := by
      simpa only [mul_assoc] using hstep
    rw [hlhs, ih hb]
    have hsecond :
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : 𝕂) * (-1 : 𝕂) ^ (m + 1) *
            ((ascPochhammer 𝕂 (m + 1)).eval a / (ascPochhammer 𝕂 (m + 1)).eval b) =
        -(a / b) * ∑ m ∈ Finset.range (n + 1),
          (n.choose m : 𝕂) * (-1 : 𝕂) ^ m *
            ((ascPochhammer 𝕂 m).eval (a + 1) / (ascPochhammer 𝕂 m).eval (b + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [ascPochhammer_succ_eval_left a m, ascPochhammer_succ_eval_left b m, pow_succ]
      have hpb1 : (ascPochhammer 𝕂 m).eval (b + 1) ≠ 0 := ascPochhammer_eval_ne_zero hb_succ m
      field_simp [hb0, hpb1]
    rw [hsecond, ih hb_succ]
    have hsub : (b + 1) - (a + 1) = b - a := by ring
    rw [hsub]
    have hpb : (ascPochhammer 𝕂 n).eval b ≠ 0 := ascPochhammer_eval_ne_zero hb n
    have hpb1 : (ascPochhammer 𝕂 n).eval (b + 1) ≠ 0 := ascPochhammer_eval_ne_zero hb_succ n
    have hbn : b + (n : 𝕂) ≠ 0 := by
      intro h
      exact hb n (by linear_combination h)
    have hrel : b * (ascPochhammer 𝕂 n).eval (b + 1) =
        (ascPochhammer 𝕂 n).eval b * (b + (n : 𝕂)) := by
      rw [← ascPochhammer_succ_eval_left, ascPochhammer_succ_eval]
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    field_simp [hb0, hpb, hpb1, hbn]
    linear_combination ((ascPochhammer 𝕂 n).eval (b - a) * a) * hrel

/-- Kummer's first transformation: for any archimedean local field `𝕂` (`ℝ` or `ℂ`),
$b \notin -\mathbb{N}$, and $a, x \in \mathbb{K}$,
$${}_1\mathrm{F}_1(a; b; -x) = e^{-x}\,{}_1\mathrm{F}_1(b - a; b; x).$$ -/
theorem confluentHypergeometric_neg_eq_exp_mul {𝕂 : Type*} [RCLike 𝕂] {a b : 𝕂}
    (hb : ∀ k : ℕ, (k : 𝕂) ≠ -b) (x : 𝕂) :
    ₁F₁ a b (-x) = NormedSpace.exp (-x) * ₁F₁ (b - a) b x := by
  have hexp_cancel : NormedSpace.exp x * NormedSpace.exp (-x) = (1 : 𝕂) := by
    rw [← NormedSpace.exp_add_of_commute (Commute.all x (-x)), add_neg_cancel,
      NormedSpace.exp_zero]
  suffices h : ₁F₁ a b (-x) * NormedSpace.exp x = ₁F₁ (b - a) b x by
    calc
      ₁F₁ a b (-x) = (₁F₁ a b (-x) * NormedSpace.exp x) * NormedSpace.exp (-x) := by
        rw [mul_assoc, hexp_cancel, mul_one]
      _ = ₁F₁ (b - a) b x * NormedSpace.exp (-x) := by rw [h]
      _ = NormedSpace.exp (-x) * ₁F₁ (b - a) b x := mul_comm _ _
  rw [confluentHypergeometric_eq_tsum, confluentHypergeometric_eq_tsum,
    NormedSpace.exp_eq_tsum (𝕂 := 𝕂)]
  dsimp only
  simp only [smul_eq_mul]
  have hsum_f : Summable (fun m : ℕ ↦ ‖confluentHypergeometricCoefficient a b m * (-x) ^ m‖) := by
    have hrad := confluentHypergeometricSeries_radius_top 𝕂 a b hb
    have hmem : -x ∈ Metric.eball (0 : 𝕂) (confluentHypergeometricSeries 𝕂 a b).radius := by
      rw [hrad, Metric.mem_eball]
      exact edist_lt_top (-x) 0
    have hsn := (confluentHypergeometricSeries 𝕂 a b).summable_norm_apply hmem
    simpa only [confluentHypergeometricSeries_apply_eq, smul_eq_mul] using hsn
  have hsum_g : Summable (fun k : ℕ ↦ ‖(k !⁻¹ : 𝕂) * x ^ k‖) := by
    have hrad := NormedSpace.expSeries_radius_eq_top 𝕂 𝕂
    have hmem : x ∈ Metric.eball (0 : 𝕂) (NormedSpace.expSeries 𝕂 𝕂).radius := by
      rw [hrad, Metric.mem_eball]
      exact edist_lt_top x 0
    have hsn := (NormedSpace.expSeries 𝕂 𝕂).summable_norm_apply hmem
    simpa only [NormedSpace.expSeries_apply_eq, smul_eq_mul] using hsn
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum_f hsum_g]
  refine tsum_congr fun n ↦ ?_
  have hterm :
      ∑ m ∈ Finset.range (n + 1),
        confluentHypergeometricCoefficient a b m * (-x) ^ m * ((n - m)!⁻¹ : 𝕂) * x ^ (n - m) =
      ((n !⁻¹ : 𝕂) * x ^ n) *
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : 𝕂) * (-1 : 𝕂) ^ m *
            ((ascPochhammer 𝕂 m).eval a / (ascPochhammer 𝕂 m).eval b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hchoose : (n.choose m : 𝕂) * (m ! : 𝕂) * ((n - m)! : 𝕂) = (n ! : 𝕂) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hfm : (m ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfnm : ((n - m)! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
    have hfn : (n ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hpow : (-x) ^ m * x ^ (n - m) = (-1 : 𝕂) ^ m * x ^ n := by
      rw [neg_eq_neg_one_mul, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
    rw [confluentHypergeometricCoefficient_eq, div_eq_mul_inv]
    have hfac : (m !⁻¹ : 𝕂) * ((n - m)!⁻¹ : 𝕂) = (n !⁻¹ : 𝕂) * (n.choose m : 𝕂) := by
      field_simp [hfm, hfnm, hfn]
      linear_combination -hchoose
    calc
      (m !⁻¹ : 𝕂) * (ascPochhammer 𝕂 m).eval a * ((ascPochhammer 𝕂 m).eval b)⁻¹ * (-x) ^ m *
          ((n - m)!⁻¹ : 𝕂) * x ^ (n - m)
        = ((m !⁻¹ : 𝕂) * ((n - m)!⁻¹ : 𝕂)) * ((-x) ^ m * x ^ (n - m)) *
            ((ascPochhammer 𝕂 m).eval a * ((ascPochhammer 𝕂 m).eval b)⁻¹) := by ring
      _ = ((n !⁻¹ : 𝕂) * (n.choose m : 𝕂)) * ((-1 : 𝕂) ^ m * x ^ n) *
            ((ascPochhammer 𝕂 m).eval a * ((ascPochhammer 𝕂 m).eval b)⁻¹) := by
          rw [hfac, hpow]
      _ = (n !⁻¹ : 𝕂) * x ^ n *
            ((n.choose m : 𝕂) * (-1 : 𝕂) ^ m *
              ((ascPochhammer 𝕂 m).eval a * ((ascPochhammer 𝕂 m).eval b)⁻¹)) := by ring
  have hsum_eq :
      ∑ m ∈ Finset.range (n + 1),
        confluentHypergeometricCoefficient a b m * (-x) ^ m * (((n - m)!⁻¹ : 𝕂) * x ^ (n - m)) =
      ((n !⁻¹ : 𝕂) * x ^ n) *
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : 𝕂) * (-1 : 𝕂) ^ m *
            ((ascPochhammer 𝕂 m).eval a / (ascPochhammer 𝕂 m).eval b) := by
    simpa only [mul_assoc] using hterm
  rw [hsum_eq, sum_choose_neg_one_pow_mul_ascPochhammer_div n hb,
    confluentHypergeometricCoefficient_eq, div_eq_mul_inv]
  ring

/-- Real specialization of Kummer's first transformation:
${}_1\mathrm{F}_1(a; b; -x) = e^{-x}\,{}_1\mathrm{F}_1(b - a; b; x)$ for $b \notin -\mathbb{N}$. -/
theorem confluentHypergeometric_neg_eq_exp_mul_real {a b : ℝ}
    (hb : ∀ k : ℕ, (k : ℝ) ≠ -b) (x : ℝ) :
    ₁F₁ a b (-x) = Real.exp (-x) * ₁F₁ (b - a) b x := by
  simpa [Real.exp_eq_exp_ℝ] using confluentHypergeometric_neg_eq_exp_mul hb x

/-- Complex specialization of Kummer's first transformation:
${}_1\mathrm{F}_1(a; b; -z) = e^{-z}\,{}_1\mathrm{F}_1(b - a; b; z)$ for $b \notin -\mathbb{N}$. -/
theorem confluentHypergeometric_neg_eq_exp_mul_complex {a b : ℂ}
    (hb : ∀ k : ℕ, (k : ℂ) ≠ -b) (z : ℂ) :
    ₁F₁ a b (-z) = Complex.exp (-z) * ₁F₁ (b - a) b z := by
  simpa [Complex.exp_eq_exp_ℂ] using confluentHypergeometric_neg_eq_exp_mul hb z

end KummerFirstTransformation

/-! ### Half-line Gaussian power-moment integrals -/

section GaussianMoments

private lemma integrableOn_Ioi_exp_neg_mul_rpow {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-γ * y) * y ^ (s - 1)) (Ioi 0) := by
  have hgam : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hs
  have hcomp : IntegrableOn (fun y : ℝ ↦ Real.exp (-(γ * y)) * (γ * y) ^ (s - 1)) (Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1)) 0 hγ).2 (by simpa [mul_zero] using hgam)
    exact h
  refine IntegrableOn.congr_fun (hcomp.const_mul (γ ^ (-(s - 1)))) (fun y hy ↦ ?_) measurableSet_Ioi
  have hy0 : 0 < y := hy
  rw [neg_mul, Real.mul_rpow hγ.le hy0.le]
  have hcancel : γ ^ (-(s - 1)) * γ ^ (s - 1) = 1 := by
    rw [← Real.rpow_add hγ, neg_add_cancel, Real.rpow_zero]
  calc
    γ ^ (-(s - 1)) * (Real.exp (-(γ * y)) * (γ ^ (s - 1) * y ^ (s - 1)))
      = (γ ^ (-(s - 1)) * γ ^ (s - 1)) * (Real.exp (-(γ * y)) * y ^ (s - 1)) := by ring
    _ = Real.exp (-(γ * y)) * y ^ (s - 1) := by rw [hcancel, one_mul]

/-- Integrability of the half-line Gaussian power moment $t \mapsto t^\nu e^{-\gamma t^2}$ on
$(0, \infty)$ for all $\nu > -1$ and $\gamma > 0$. -/
theorem integrableOn_Ioi_rpow_mul_exp_neg_mul_sq {ν γ : ℝ} (hν : -1 < ν) (hγ : 0 < γ) :
    IntegrableOn (fun t : ℝ ↦ t ^ ν * Real.exp (-γ * t ^ 2)) (Ioi 0) := by
  set s : ℝ := (ν + 1) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hg : IntegrableOn (fun y : ℝ ↦ Real.exp (-γ * y) * y ^ (s - 1)) (Ioi 0) :=
    integrableOn_Ioi_exp_neg_mul_rpow hs hγ
  have hcomp := (integrableOn_Ioi_comp_rpow_iff'
    (fun y : ℝ ↦ Real.exp (-γ * y) * y ^ (s - 1)) (p := (2 : ℝ)) (by norm_num)).2 hg
  refine hcomp.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  simp only [smul_eq_mul]
  have hsq : t ^ (2 : ℝ) = t ^ (2 : ℕ) := Real.rpow_natCast t 2
  have hexp : 1 + 2 * (s - 1) = ν := by dsimp [s]; ring
  calc
    t ^ ((2 : ℝ) - 1) * (Real.exp (-γ * t ^ (2 : ℝ)) * (t ^ (2 : ℝ)) ^ (s - 1))
      = t ^ (1 : ℝ) * t ^ (2 * (s - 1)) * Real.exp (-γ * t ^ 2) := by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, ← Real.rpow_mul ht0.le, hsq]; ring
    _ = t ^ (1 + 2 * (s - 1)) * Real.exp (-γ * t ^ 2) := by
        rw [← Real.rpow_add ht0]
    _ = t ^ ν * Real.exp (-γ * t ^ 2) := by rw [hexp]

/-- Exact Gamma evaluation of the half-line Gaussian power moment:
$$\int_0^\infty t^\nu e^{-\gamma t^2}\,dt = \frac{\Gamma((\nu + 1) / 2)}{2 \gamma^{(\nu + 1) / 2}}$$
for all $\nu > -1$ and $\gamma > 0$. -/
theorem integral_Ioi_rpow_mul_exp_neg_mul_sq {ν γ : ℝ} (hν : -1 < ν) (hγ : 0 < γ) :
    ∫ t in Ioi (0 : ℝ), t ^ ν * Real.exp (-γ * t ^ 2) =
      Real.Gamma ((ν + 1) / 2) / (2 * γ ^ ((ν + 1) / 2)) := by
  set s : ℝ := (ν + 1) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun y : ℝ ↦ Real.exp (-γ * y) * y ^ (s - 1)) (p := (2 : ℝ)) (by norm_num)
  have hlhs :
      ∫ t in Ioi (0 : ℝ), (2 * t ^ ((2 : ℝ) - 1)) •
          (Real.exp (-γ * t ^ (2 : ℝ)) * (t ^ (2 : ℝ)) ^ (s - 1)) =
      2 * ∫ t in Ioi (0 : ℝ), t ^ ν * Real.exp (-γ * t ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    simp only [smul_eq_mul]
    have hsq : t ^ (2 : ℝ) = t ^ (2 : ℕ) := Real.rpow_natCast t 2
    have hexp : 1 + 2 * (s - 1) = ν := by dsimp [s]; ring
    calc
      2 * t ^ ((2 : ℝ) - 1) * (Real.exp (-γ * t ^ (2 : ℝ)) * (t ^ (2 : ℝ)) ^ (s - 1))
        = 2 * ((t ^ (1 : ℝ) * t ^ (2 * (s - 1))) * Real.exp (-γ * t ^ 2)) := by
          rw [show (2 : ℝ) - 1 = 1 by norm_num, ← Real.rpow_mul ht0.le, hsq]; ring
      _ = 2 * (t ^ ν * Real.exp (-γ * t ^ 2)) := by
          rw [← Real.rpow_add ht0, hexp]
  have hrhs :
      ∫ y in Ioi (0 : ℝ), Real.exp (-γ * y) * y ^ (s - 1) =
        Real.Gamma s / γ ^ s := by
    have hscale :
        ∫ y in Ioi (0 : ℝ), Real.exp (-γ * y) * y ^ (s - 1) =
          γ ^ (-(s - 1)) * ∫ y in Ioi (0 : ℝ), Real.exp (-(γ * y)) * (γ * y) ^ (s - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hy0 : 0 < y := hy
      rw [neg_mul, Real.mul_rpow hγ.le hy0.le]
      have hcancel : γ ^ (-(s - 1)) * γ ^ (s - 1) = 1 := by
        rw [← Real.rpow_add hγ, neg_add_cancel, Real.rpow_zero]
      calc
        Real.exp (-(γ * y)) * y ^ (s - 1)
          = (γ ^ (-(s - 1)) * γ ^ (s - 1)) * (Real.exp (-(γ * y)) * y ^ (s - 1)) := by
            rw [hcancel, one_mul]
        _ = γ ^ (-(s - 1)) * (Real.exp (-(γ * y)) * (γ ^ (s - 1) * y ^ (s - 1))) := by ring
    rw [hscale]
    have hmul := integral_comp_mul_left_Ioi
      (g := fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1)) 0 hγ
    rw [mul_zero, smul_eq_mul, ← Real.Gamma_eq_integral hs] at hmul
    rw [hmul]
    have hpow : γ ^ (-(s - 1)) * γ⁻¹ = (γ ^ s)⁻¹ := by
      rw [← Real.rpow_neg_one γ, ← Real.rpow_add hγ, ← Real.rpow_neg hγ.le]
      congr 1
      ring
    calc
      γ ^ (-(s - 1)) * (γ⁻¹ * Real.Gamma s)
        = (γ ^ (-(s - 1)) * γ⁻¹) * Real.Gamma s := by ring
      _ = (γ ^ s)⁻¹ * Real.Gamma s := by rw [hpow]
      _ = Real.Gamma s / γ ^ s := by rw [div_eq_inv_mul]
  rw [hlhs, hrhs] at hsub
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hgpow : γ ^ s ≠ 0 := (Real.rpow_pos_of_pos hγ s).ne'
  field_simp [h2, hgpow] at hsub ⊢
  linarith

/-- Half-line Gaussian moment for a natural-number power $t^k$:
$$\int_0^\infty t^k e^{-\gamma t^2}\,dt = \frac{\Gamma((k + 1) / 2)}{2 \gamma^{(k + 1) / 2}}$$
for all $k \in \mathbb{N}$ and $\gamma > 0$. -/
theorem integral_Ioi_pow_mul_exp_neg_mul_sq (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-γ * t ^ 2) =
      Real.Gamma (((k : ℝ) + 1) / 2) / (2 * γ ^ (((k : ℝ) + 1) / 2)) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have h := integral_Ioi_rpow_mul_exp_neg_mul_sq hk hγ
  simpa only [Real.rpow_natCast] using h

end GaussianMoments

/-! ### Gaussian Fourier cosine and sine integrals -/

section GaussianFourier

/-- The half-line Gaussian Fourier cosine integral
$\int_0^\infty t^\nu \cos(t z) e^{-\gamma t^2}\,dt$. -/
noncomputable def gaussianCosIntegral (ν γ z : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ ν * Real.cos (t * z) * Real.exp (-γ * t ^ 2)

/-- The half-line Gaussian Fourier sine integral
$\int_0^\infty t^\nu \sin(t z) e^{-\gamma t^2}\,dt$. -/
noncomputable def gaussianSinIntegral (ν γ z : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ ν * Real.sin (t * z) * Real.exp (-γ * t ^ 2)

theorem gaussianCosIntegral_def (ν γ z : ℝ) :
    gaussianCosIntegral ν γ z =
      ∫ t in Ioi (0 : ℝ), t ^ ν * Real.cos (t * z) * Real.exp (-γ * t ^ 2) := by
  rw [gaussianCosIntegral]

theorem gaussianSinIntegral_def (ν γ z : ℝ) :
    gaussianSinIntegral ν γ z =
      ∫ t in Ioi (0 : ℝ), t ^ ν * Real.sin (t * z) * Real.exp (-γ * t ^ 2) := by
  rw [gaussianSinIntegral]

/-- `gaussianCosIntegral ν γ z` is even in the frequency parameter `z`. -/
@[simp]
theorem gaussianCosIntegral_neg (ν γ z : ℝ) :
    gaussianCosIntegral ν γ (-z) = gaussianCosIntegral ν γ z := by
  simp only [gaussianCosIntegral_def, mul_neg, Real.cos_neg]

/-- `gaussianSinIntegral ν γ z` is odd in the frequency parameter `z`. -/
@[simp]
theorem gaussianSinIntegral_neg (ν γ z : ℝ) :
    gaussianSinIntegral ν γ (-z) = -gaussianSinIntegral ν γ z := by
  simp only [gaussianSinIntegral_def, mul_neg, Real.sin_neg, mul_neg, neg_mul, integral_neg]

/-- Integrability of the Gaussian Fourier cosine integrand on $(0, \infty)$ for $\nu > -1$ and
$\gamma > 0$. -/
theorem integrableOn_Ioi_rpow_mul_cos_mul_exp_neg_mul_sq {ν γ : ℝ}
    (hν : -1 < ν) (hγ : 0 < γ) (z : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ ν * Real.cos (t * z) * Real.exp (-γ * t ^ 2)) (Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ ν * Real.exp (-γ * t ^ 2)) (Ioi 0) :=
    integrableOn_Ioi_rpow_mul_exp_neg_mul_sq hν hγ
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ ν * Real.cos (t * z) * Real.exp (-γ * t ^ 2))
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (((continuousOn_id (s := Ioi (0 : ℝ))).rpow_const fun t ht ↦
        Or.inl (Set.mem_Ioi.mp ht).ne').mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos ht0 ν), abs_of_pos (Real.exp_pos _)]
  calc
    t ^ ν * |Real.cos (t * z)| * Real.exp (-γ * t ^ 2)
      ≤ t ^ ν * 1 * Real.exp (-γ * t ^ 2) := by
        gcongr
        exact Real.abs_cos_le_one (t * z)
    _ = t ^ ν * Real.exp (-γ * t ^ 2) := by ring

/-- Integrability of the Gaussian Fourier sine integrand on $(0, \infty)$ for $\nu > -2$ and
$\gamma > 0$. -/
theorem integrableOn_Ioi_rpow_mul_sin_mul_exp_neg_mul_sq {ν γ : ℝ}
    (hν : -2 < ν) (hγ : 0 < γ) (z : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ ν * Real.sin (t * z) * Real.exp (-γ * t ^ 2)) (Ioi 0) := by
  have hν1 : -1 < ν + 1 := by linarith
  have hdom : IntegrableOn (fun t : ℝ ↦ |z| * (t ^ (ν + 1) * Real.exp (-γ * t ^ 2))) (Ioi 0) :=
    (integrableOn_Ioi_rpow_mul_exp_neg_mul_sq hν1 hγ).const_mul |z|
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ ν * Real.sin (t * z) * Real.exp (-γ * t ^ 2))
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (((continuousOn_id (s := Ioi (0 : ℝ))).rpow_const fun t ht ↦
        Or.inl (Set.mem_Ioi.mp ht).ne').mul
      (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousOn).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos ht0 ν), abs_of_pos (Real.exp_pos _)]
  have hsin : |Real.sin (t * z)| ≤ t * |z| := by
    calc
      |Real.sin (t * z)| ≤ |t * z| := Real.abs_sin_le_abs
      _ = t * |z| := by rw [abs_mul, abs_of_pos ht0]
  calc
    t ^ ν * |Real.sin (t * z)| * Real.exp (-γ * t ^ 2)
      ≤ t ^ ν * (t * |z|) * Real.exp (-γ * t ^ 2) := by gcongr
    _ = |z| * ((t ^ ν * t) * Real.exp (-γ * t ^ 2)) := by ring
    _ = |z| * (t ^ (ν + 1) * Real.exp (-γ * t ^ 2)) := by rw [Real.rpow_add_one ht0.ne']

/-- Sharpness of the threshold $\nu > -1$ for the cosine integral: for any frequency
$z \in \mathbb{R}$, the integrand $t^\nu \cos(t z) e^{-\gamma t^2}$ fails to be integrable on
$(0, \infty)$ whenever $\nu \le -1$. -/
theorem not_integrableOn_Ioi_rpow_mul_cos_mul_exp_neg_mul_sq {ν γ : ℝ}
    (hν : ν ≤ -1) (hγ : 0 < γ) (z : ℝ) :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ ν * Real.cos (t * z) * Real.exp (-γ * t ^ 2)) (Ioi 0) := by
  intro hint
  have hopen : IsOpen {t : ℝ | (1 / 2 : ℝ) < Real.cos (t * z)} :=
    isOpen_lt continuous_const (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  have h0 : (0 : ℝ) ∈ {t : ℝ | (1 / 2 : ℝ) < Real.cos (t * z)} := by
    change (1 / 2 : ℝ) < Real.cos ((0 : ℝ) * z)
    rw [zero_mul, Real.cos_zero]
    norm_num
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen 0 h0
  set b : ℝ := min δ 1
  have hb_pos : 0 < b := lt_min hδ_pos zero_lt_one
  have hint_sub :
      IntegrableOn (fun t : ℝ ↦ t ^ ν * Real.cos (t * z) * Real.exp (-γ * t ^ 2)) (Ioo 0 b) :=
    hint.mono_set Ioo_subset_Ioi_self
  have hdom :
      IntegrableOn
        (fun t : ℝ ↦ (2 * Real.exp γ) * (t ^ ν * Real.cos (t * z) * Real.exp (-γ * t ^ 2)))
        (Ioo 0 b) :=
    hint_sub.const_mul (2 * Real.exp γ)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ ν) (volume.restrict (Ioo (0 : ℝ) b)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    exact ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ht.1.ne'
  have hrpow_int : IntegrableOn (fun t : ℝ ↦ t ^ ν) (Ioo (0 : ℝ) b) := by
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have ht_lt_δ : t < δ := lt_of_lt_of_le ht.2 (min_le_left δ 1)
    have ht_lt_one : t < 1 := lt_of_lt_of_le ht.2 (min_le_right δ 1)
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact ht_lt_δ
    have hcos_gt : (1 / 2 : ℝ) < Real.cos (t * z) := hδ ht_ball
    have hcos_ge : 1 ≤ 2 * Real.cos (t * z) := by linarith
    have hsq : t ^ 2 ≤ 1 := by nlinarith
    have hexp_ge : 1 ≤ Real.exp γ * Real.exp (-γ * t ^ 2) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have hpow_pos : 0 < t ^ ν := Real.rpow_pos_of_pos ht0 ν
    have hexp_pos : 0 < Real.exp γ * Real.exp (-γ * t ^ 2) := by positivity
    rw [Real.norm_eq_abs, abs_of_pos hpow_pos]
    calc
      t ^ ν = 1 * t ^ ν := (one_mul _).symm
      _ ≤ (Real.exp γ * Real.exp (-γ * t ^ 2)) * t ^ ν :=
        mul_le_mul_of_nonneg_right hexp_ge hpow_pos.le
      _ = 1 * ((Real.exp γ * Real.exp (-γ * t ^ 2)) * t ^ ν) := (one_mul _).symm
      _ ≤ (2 * Real.cos (t * z)) * ((Real.exp γ * Real.exp (-γ * t ^ 2)) * t ^ ν) :=
        mul_le_mul_of_nonneg_right hcos_ge (mul_pos hexp_pos hpow_pos).le
      _ = (2 * Real.exp γ) * (t ^ ν * Real.cos (t * z) * Real.exp (-γ * t ^ 2)) := by ring
  have hgt : -1 < ν := (intervalIntegral.integrableOn_Ioo_rpow_iff hb_pos).mp hrpow_int
  linarith

/-- Sharpness of the threshold $\nu > -1$ for the cosine integral: at $z = 0$, the integrand
$t^\nu \cos(0) e^{-\gamma t^2}$ fails to be integrable on $(0, \infty)$ whenever $\nu \le -1$. -/
theorem not_integrableOn_Ioi_rpow_mul_cos_zero_mul_exp_neg_mul_sq {ν γ : ℝ}
    (hν : ν ≤ -1) (hγ : 0 < γ) :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ ν * Real.cos (t * 0) * Real.exp (-γ * t ^ 2)) (Ioi 0) :=
  not_integrableOn_Ioi_rpow_mul_cos_mul_exp_neg_mul_sq hν hγ 0

private lemma Gamma_add_nat_eq_mul_ascPochhammer {α : ℝ} (hα : 0 < α) (n : ℕ) :
    Real.Gamma (α + (n : ℝ)) = Real.Gamma α * (ascPochhammer ℝ n).eval α := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hne : α + (k : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hne, ih, ascPochhammer_succ_eval]
    ring

private lemma factorial_two_mul_eq_ascPochhammer_half (n : ℕ) :
    ((2 * n)! : ℝ) = (4 : ℝ) ^ n * (n ! : ℝ) * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hnat : (2 * (k + 1))! = (2 * k)! * (2 * k + 1) * (2 * k + 2) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hcast : ((2 * (k + 1))! : ℝ) = ((2 * k)! : ℝ) * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) := by
      exact_mod_cast hnat
    rw [hcast, ih, pow_succ, Nat.factorial_succ, ascPochhammer_succ_eval]
    push_cast
    ring

private lemma factorial_two_mul_add_one_eq_ascPochhammer_three_halves (n : ℕ) :
    ((2 * n + 1)! : ℝ) = (4 : ℝ) ^ n * (n ! : ℝ) * (ascPochhammer ℝ n).eval (3 / 2 : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hnat : (2 * (k + 1) + 1)! = (2 * k + 1)! * (2 * k + 2) * (2 * k + 3) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hcast :
        ((2 * (k + 1) + 1)! : ℝ) = ((2 * k + 1)! : ℝ) * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3) := by
      exact_mod_cast hnat
    rw [hcast, ih, pow_succ, Nat.factorial_succ, ascPochhammer_succ_eval]
    push_cast
    ring

private lemma natCast_ne_neg_pos {b : ℝ} (hb : 0 < b) : ∀ k : ℕ, (k : ℝ) ≠ -b := by
  intro k hk
  have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

/-- Exact evaluation of the Gaussian Fourier cosine integral in terms of Kummer's confluent
hypergeometric function (Gradshteyn and Ryzhik 3.952.8): for $\nu > -1$, $\gamma > 0$, and
$z \in \mathbb{R}$,
$$\int_0^\infty t^\nu \cos(tz) e^{-\gamma t^2}\,dt
  = \frac{\Gamma((\nu + 1)/2)}{2 \gamma^{(\nu + 1)/2}}
    e^{-z^2 / (4 \gamma)}\,{}_1\mathrm{F}_1\!\left(-\frac{\nu}{2}; \frac{1}{2};
      \frac{z^2}{4 \gamma}\right).$$ -/
theorem gaussianCosIntegral_eq_confluentHypergeometric {ν γ : ℝ}
    (hν : -1 < ν) (hγ : 0 < γ) (z : ℝ) :
    gaussianCosIntegral ν γ z =
      (2 * γ ^ ((ν + 1) / 2))⁻¹ * Real.Gamma ((ν + 1) / 2) *
        Real.exp (-(z ^ 2 / (4 * γ))) * ₁F₁ (-ν / 2) (1 / 2 : ℝ) (z ^ 2 / (4 * γ)) := by
  set α : ℝ := (ν + 1) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  set w : ℝ := z ^ 2 / (4 * γ)
  let F : ℕ → ℝ → ℝ := fun n t ↦
    ((-1 : ℝ) ^ n * z ^ (2 * n) / ((2 * n)! : ℝ)) * (t ^ (ν + (2 * n : ℕ)) * Real.exp (-γ * t ^ 2))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioi (0 : ℝ))) := by
    intro n
    have hνn : -1 < ν + (2 * n : ℕ) := by
      have : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    exact (integrableOn_Ioi_rpow_mul_exp_neg_mul_sq hνn hγ).const_mul _
  have hhalf_ne : ∀ k : ℕ, (k : ℝ) ≠ -(1 / 2 : ℝ) := natCast_ne_neg_pos (by norm_num)
  have hF_integral : ∀ n : ℕ,
      ∫ t in Ioi (0 : ℝ), F n t =
        ((2 * γ ^ α)⁻¹ * Real.Gamma α) *
          (confluentHypergeometricCoefficient α (1 / 2 : ℝ) n * (-w) ^ n) := by
    intro n
    have hνn : -1 < ν + (2 * n : ℕ) := by
      have : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    dsimp only [F]
    rw [integral_const_mul, integral_Ioi_rpow_mul_exp_neg_mul_sq hνn hγ]
    have hexp : (ν + ((2 * n : ℕ) : ℝ) + 1) / 2 = α + (n : ℝ) := by
      dsimp [α]; push_cast; ring
    rw [hexp, Gamma_add_nat_eq_mul_ascPochhammer hα n, Real.rpow_add hγ, Real.rpow_natCast,
      factorial_two_mul_eq_ascPochhammer_half n, confluentHypergeometricCoefficient_eq]
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hph : (ascPochhammer ℝ n).eval (1 / 2 : ℝ) ≠ 0 := ascPochhammer_eval_ne_zero hhalf_ne n
    have hga : γ ^ α ≠ 0 := (Real.rpow_pos_of_pos hγ α).ne'
    have hgn : γ ^ n ≠ 0 := pow_ne_zero n hγ.ne'
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    dsimp [w]
    rw [← neg_div, div_pow, neg_eq_neg_one_mul (z ^ 2), mul_pow, mul_pow, ← pow_mul]
    field_simp [h4, hfn, hph, hga, hgn, h2]
  have hF_norm_integral : ∀ n : ℕ,
      ∫ t in Ioi (0 : ℝ), ‖F n t‖ =
        ((2 * γ ^ α)⁻¹ * Real.Gamma α) *
          (confluentHypergeometricCoefficient α (1 / 2 : ℝ) n * w ^ n) := by
    intro n
    have hνn : -1 < ν + (2 * n : ℕ) := by
      have : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hnorm_eq :
        ∫ t in Ioi (0 : ℝ), ‖F n t‖ =
          (z ^ (2 * n) / ((2 * n)! : ℝ)) *
            ∫ t in Ioi (0 : ℝ), t ^ (ν + (2 * n : ℕ)) * Real.exp (-γ * t ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      dsimp only [F]
      have ht0 : 0 < t := ht
      have hz_nonneg : 0 ≤ z ^ (2 * n) := by
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg z) n
      have hfac_pos : (0 : ℝ) < ((2 * n)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg hz_nonneg, abs_of_pos hfac_pos,
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht0 _) (Real.exp_pos _))]
    rw [hnorm_eq, integral_Ioi_rpow_mul_exp_neg_mul_sq hνn hγ]
    have hexp : (ν + ((2 * n : ℕ) : ℝ) + 1) / 2 = α + (n : ℝ) := by
      dsimp [α]; push_cast; ring
    rw [hexp, Gamma_add_nat_eq_mul_ascPochhammer hα n, Real.rpow_add hγ, Real.rpow_natCast,
      factorial_two_mul_eq_ascPochhammer_half n, confluentHypergeometricCoefficient_eq]
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hph : (ascPochhammer ℝ n).eval (1 / 2 : ℝ) ≠ 0 := ascPochhammer_eval_ne_zero hhalf_ne n
    have hga : γ ^ α ≠ 0 := (Real.rpow_pos_of_pos hγ α).ne'
    have hgn : γ ^ n ≠ 0 := pow_ne_zero n hγ.ne'
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    dsimp [w]
    rw [div_pow, mul_pow, ← pow_mul]
    field_simp [h4, hfn, hph, hga, hgn, h2]
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖F n t‖) := by
    simp_rw [hF_norm_integral]
    have hs := summable_confluentHypergeometric (𝔸 := ℝ) α (1 / 2 : ℝ) hhalf_ne w
    simp only [smul_eq_mul] at hs
    exact hs.mul_left _
  have htsum_pt : ∀ t ∈ Ioi (0 : ℝ),
      ∑' n : ℕ, F n t = t ^ ν * Real.cos (t * z) * Real.exp (-γ * t ^ 2) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hcos := (Real.hasSum_cos (t * z)).tsum_eq
    have hrew : (fun n : ℕ ↦ F n t) =
        fun n ↦ (t ^ ν * Real.exp (-γ * t ^ 2)) *
          ((-1 : ℝ) ^ n * (t * z) ^ (2 * n) / ((2 * n)! : ℝ)) := by
      ext n
      dsimp only [F]
      rw [mul_pow, Real.rpow_add ht0, Real.rpow_natCast]
      ring
    rw [hrew, tsum_mul_left, hcos]
    ring
  have hint_eq :
      gaussianCosIntegral ν γ z = ∑' n : ℕ, ∫ t in Ioi (0 : ℝ), F n t := by
    rw [gaussianCosIntegral_def, ← setIntegral_congr_fun measurableSet_Ioi htsum_pt]
    exact (integral_tsum_of_summable_integral_norm hF_int hsum_norm).symm
  rw [hint_eq]
  simp_rw [hF_integral]
  rw [tsum_mul_left]
  have h1F1 :
      ∑' n : ℕ, confluentHypergeometricCoefficient α (1 / 2 : ℝ) n * (-w) ^ n =
        ₁F₁ α (1 / 2 : ℝ) (-w) := by
    rw [confluentHypergeometric_eq_tsum]
    simp only [smul_eq_mul]
  rw [h1F1, confluentHypergeometric_neg_eq_exp_mul_real hhalf_ne w]
  have hba : (1 / 2 : ℝ) - α = -ν / 2 := by dsimp [α]; ring
  rw [hba]
  ring

/-- Exact evaluation of the Gaussian Fourier sine integral in terms of Kummer's confluent
hypergeometric function (Gradshteyn and Ryzhik 3.952.7): for $\nu > -2$, $\gamma > 0$, and
$z \in \mathbb{R}$,
$$\int_0^\infty t^\nu \sin(tz) e^{-\gamma t^2}\,dt
  = \frac{z}{2 \gamma^{1 + \nu/2}} \Gamma\!\left(1 + \frac{\nu}{2}\right)
    e^{-z^2 / (4 \gamma)}\,{}_1\mathrm{F}_1\!\left(\frac{1 - \nu}{2}; \frac{3}{2};
      \frac{z^2}{4 \gamma}\right).$$ -/
theorem gaussianSinIntegral_eq_confluentHypergeometric {ν γ : ℝ}
    (hν : -2 < ν) (hγ : 0 < γ) (z : ℝ) :
    gaussianSinIntegral ν γ z =
      z / (2 * γ ^ (1 + ν / 2)) * Real.Gamma (1 + ν / 2) *
        Real.exp (-(z ^ 2 / (4 * γ))) * ₁F₁ ((1 - ν) / 2) (3 / 2 : ℝ) (z ^ 2 / (4 * γ)) := by
  set β : ℝ := 1 + ν / 2
  have hβ : 0 < β := by dsimp [β]; linarith
  set w : ℝ := z ^ 2 / (4 * γ)
  let G : ℕ → ℝ → ℝ := fun n t ↦
    ((-1 : ℝ) ^ n * z ^ (2 * n + 1) / ((2 * n + 1)! : ℝ)) *
      (t ^ (ν + (2 * n + 1 : ℕ)) * Real.exp (-γ * t ^ 2))
  have hG_int : ∀ n : ℕ, Integrable (G n) (volume.restrict (Ioi (0 : ℝ))) := by
    intro n
    have hνn : -1 < ν + (2 * n + 1 : ℕ) := by
      have : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
      linarith
    exact (integrableOn_Ioi_rpow_mul_exp_neg_mul_sq hνn hγ).const_mul _
  have hth_ne : ∀ k : ℕ, (k : ℝ) ≠ -(3 / 2 : ℝ) := natCast_ne_neg_pos (by norm_num)
  have hG_integral : ∀ n : ℕ,
      ∫ t in Ioi (0 : ℝ), G n t =
        (z / (2 * γ ^ β) * Real.Gamma β) *
          (confluentHypergeometricCoefficient β (3 / 2 : ℝ) n * (-w) ^ n) := by
    intro n
    have hνn : -1 < ν + (2 * n + 1 : ℕ) := by
      have : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
      linarith
    dsimp only [G]
    rw [integral_const_mul, integral_Ioi_rpow_mul_exp_neg_mul_sq hνn hγ]
    have hexp : (ν + ((2 * n + 1 : ℕ) : ℝ) + 1) / 2 = β + (n : ℝ) := by
      dsimp [β]; push_cast; ring
    rw [hexp, Gamma_add_nat_eq_mul_ascPochhammer hβ n, Real.rpow_add hγ, Real.rpow_natCast,
      factorial_two_mul_add_one_eq_ascPochhammer_three_halves n,
      confluentHypergeometricCoefficient_eq]
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hph : (ascPochhammer ℝ n).eval (3 / 2 : ℝ) ≠ 0 := ascPochhammer_eval_ne_zero hth_ne n
    have hgb : γ ^ β ≠ 0 := (Real.rpow_pos_of_pos hγ β).ne'
    have hgn : γ ^ n ≠ 0 := pow_ne_zero n hγ.ne'
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    dsimp [w]
    rw [← neg_div, div_pow, neg_eq_neg_one_mul (z ^ 2), mul_pow, mul_pow, ← pow_mul, pow_succ]
    field_simp [h4, hfn, hph, hgb, hgn, h2]
  have hG_norm_integral : ∀ n : ℕ,
      ∫ t in Ioi (0 : ℝ), ‖G n t‖ =
        (|z| / (2 * γ ^ β) * Real.Gamma β) *
          (confluentHypergeometricCoefficient β (3 / 2 : ℝ) n * w ^ n) := by
    intro n
    have hνn : -1 < ν + (2 * n + 1 : ℕ) := by
      have : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
      linarith
    have hnorm_eq :
        ∫ t in Ioi (0 : ℝ), ‖G n t‖ =
          (|z| * z ^ (2 * n) / ((2 * n + 1)! : ℝ)) *
            ∫ t in Ioi (0 : ℝ), t ^ (ν + (2 * n + 1 : ℕ)) * Real.exp (-γ * t ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      dsimp only [G]
      have ht0 : 0 < t := ht
      have hz_nonneg : 0 ≤ z ^ (2 * n) := by
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg z) n
      have hfac_pos : (0 : ℝ) < ((2 * n + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, pow_succ, abs_mul, abs_of_nonneg hz_nonneg, abs_of_pos hfac_pos,
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht0 _) (Real.exp_pos _)), mul_comm (z ^ (2 * n))]
    rw [hnorm_eq, integral_Ioi_rpow_mul_exp_neg_mul_sq hνn hγ]
    have hexp : (ν + ((2 * n + 1 : ℕ) : ℝ) + 1) / 2 = β + (n : ℝ) := by
      dsimp [β]; push_cast; ring
    rw [hexp, Gamma_add_nat_eq_mul_ascPochhammer hβ n, Real.rpow_add hγ, Real.rpow_natCast,
      factorial_two_mul_add_one_eq_ascPochhammer_three_halves n,
      confluentHypergeometricCoefficient_eq]
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hph : (ascPochhammer ℝ n).eval (3 / 2 : ℝ) ≠ 0 := ascPochhammer_eval_ne_zero hth_ne n
    have hgb : γ ^ β ≠ 0 := (Real.rpow_pos_of_pos hγ β).ne'
    have hgn : γ ^ n ≠ 0 := pow_ne_zero n hγ.ne'
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    dsimp [w]
    rw [div_pow, mul_pow, ← pow_mul]
    field_simp [h4, hfn, hph, hgb, hgn, h2]
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖G n t‖) := by
    simp_rw [hG_norm_integral]
    have hs := summable_confluentHypergeometric (𝔸 := ℝ) β (3 / 2 : ℝ) hth_ne w
    simp only [smul_eq_mul] at hs
    exact hs.mul_left _
  have htsum_pt : ∀ t ∈ Ioi (0 : ℝ),
      ∑' n : ℕ, G n t = t ^ ν * Real.sin (t * z) * Real.exp (-γ * t ^ 2) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hsin := (Real.hasSum_sin (t * z)).tsum_eq
    have hrew : (fun n : ℕ ↦ G n t) =
        fun n ↦ (t ^ ν * Real.exp (-γ * t ^ 2)) *
          ((-1 : ℝ) ^ n * (t * z) ^ (2 * n + 1) / ((2 * n + 1)! : ℝ)) := by
      ext n
      dsimp only [G]
      rw [mul_pow, Real.rpow_add ht0, Real.rpow_natCast]
      ring
    rw [hrew, tsum_mul_left, hsin]
    ring
  have hint_eq :
      gaussianSinIntegral ν γ z = ∑' n : ℕ, ∫ t in Ioi (0 : ℝ), G n t := by
    rw [gaussianSinIntegral_def, ← setIntegral_congr_fun measurableSet_Ioi htsum_pt]
    exact (integral_tsum_of_summable_integral_norm hG_int hsum_norm).symm
  rw [hint_eq]
  simp_rw [hG_integral]
  rw [tsum_mul_left]
  have h1F1 :
      ∑' n : ℕ, confluentHypergeometricCoefficient β (3 / 2 : ℝ) n * (-w) ^ n =
        ₁F₁ β (3 / 2 : ℝ) (-w) := by
    rw [confluentHypergeometric_eq_tsum]
    simp only [smul_eq_mul]
  rw [h1F1, confluentHypergeometric_neg_eq_exp_mul_real hth_ne w]
  have hba : (3 / 2 : ℝ) - β = (1 - ν) / 2 := by dsimp [β]; ring
  rw [hba]
  ring

end GaussianFourier

end SpecialFunctions
