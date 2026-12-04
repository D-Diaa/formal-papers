module

public import PaperLib.Probability.SpinGlassConformalKPZ.DyadicCoupling

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Strict Convexity of the Parisi Functional

Proves `strictlyConvex_parisiFunctional`: when `0 < pSpinCovSeries β 1`, `parisiFunctional β h`
is strictly convex on `ParisiMeasure` (Auffinger–Chen 2015, via discrete Cameron–Martin
coupling, Malliavin/Stein integration by parts, and uniform Hessian lower bounds).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace ProbabilityTheory

section MalliavinVarianceLowerBound

private lemma dyadicW_bounds {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζθ : ParisiMeasure) (n : ℕ) {k : ℕ} (hk : k < 2 ^ n) (x : ℝ) :
    1 ≤ dyadicW β ζθ n k x ∧ dyadicW β ζθ n k x ≤ Real.exp (dyadicV β n k) := by
  have hreg := parisiStepReg_dyadicF ζθ β n (k + 1)
  have hder_nn : 0 ≤ deriv (dyadicDrift β ζθ n k) x := (hreg.deriv2_pos x).le
  have hder_le : deriv (dyadicDrift β ζθ n k) x ≤ 1 := hreg.deriv2_le_one le_rfl x
  have hv : 0 ≤ dyadicV β n k := dyadicV_nonneg hβ hk
  have hα0 : 0 ≤ parisiCDF ζθ (dyadicQ n k) := parisiCDF_nonneg _ _
  have hα1 : parisiCDF ζθ (dyadicQ n k) ≤ 1 := parisiCDF_le_one _ _
  have h1 : 1 ≤ dyadicW β ζθ n k x := by
    rw [dyadicW_def]; linarith [mul_nonneg (mul_nonneg hα0 hv) hder_nn]
  have h2 : dyadicW β ζθ n k x ≤ 1 + dyadicV β n k := by
    rw [dyadicW_def]
    have hm : parisiCDF ζθ (dyadicQ n k) * dyadicV β n k * deriv (dyadicDrift β ζθ n k) x ≤
        dyadicV β n k := by
      calc parisiCDF ζθ (dyadicQ n k) * dyadicV β n k * deriv (dyadicDrift β ζθ n k) x
          ≤ 1 * dyadicV β n k * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hα1 hv) hder_le hder_nn
              (mul_nonneg zero_le_one hv)
        _ = dyadicV β n k := by ring
    linarith
  exact ⟨h1, h2.trans (by linarith [Real.add_one_le_exp (dyadicV β n k)])⟩

private lemma dyadicP_bounds {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζθ : ParisiMeasure) (n : ℕ) (h : ℝ) {k : ℕ} (hk : k ≤ 2 ^ n)
    (z : Fin (2 ^ n) → ℝ) :
    1 ≤ dyadicP β ζθ n h k z ∧
      dyadicP β ζθ n h k z ≤ Real.exp (pSpinCovDeriv β 1) := by
  have h1 : 1 ≤ dyadicP β ζθ n h k z := by
    rw [dyadicP_def]
    simpa using Finset.prod_le_prod₀ (s := Finset.range k) (f := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ zero_le_one) fun r hr ↦
      (dyadicW_bounds hβ ζθ n ((Finset.mem_range.mp hr).trans_le hk) _).1
  have h2 : dyadicP β ζθ n h k z ≤ Real.exp (∑ r ∈ Finset.range k, dyadicV β n r) := by
    rw [dyadicP_def]
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun r hr ↦
      zero_le_one.trans (dyadicW_bounds hβ ζθ n ((Finset.mem_range.mp hr).trans_le hk) _).1)
      fun r hr ↦ (dyadicW_bounds hβ ζθ n ((Finset.mem_range.mp hr).trans_le hk) _).2
  have hsum : ∑ r ∈ Finset.range k, dyadicV β n r ≤ pSpinCovDeriv β 1 := by
    rw [dyadicV_sum_range]
    have hq0 : 0 ≤ dyadicQ n k := by rw [dyadicQ_def]; positivity
    have hq1 : dyadicQ n k ≤ 1 := by
      rw [dyadicQ_def]; rw [div_le_one (by positivity)]; exact_mod_cast hk
    exact monotoneOn_pSpinCovDeriv hβ ⟨hq0, hq1⟩ ⟨zero_le_one, le_rfl⟩ hq1
  exact ⟨h1, h2.trans (Real.exp_le_exp.mpr hsum)⟩

private lemma continuous_dyadicP (β : ℕ → ℝ) (ζθ : ParisiMeasure) (n : ℕ) (h : ℝ)
    (k : ℕ) : Continuous (dyadicP β ζθ n h k) :=
  continuous_finsetProd (Finset.range k) fun r _ ↦
    continuous_const.add (continuous_const.mul
      ((parisiStepReg_dyadicF ζθ β n (r + 1)).continuous_deriv2.comp
        (continuous_dyadicXH β ζθ ζθ n h r)))

private lemma dyadicP_update_of_le (β : ℕ → ℝ) (ζθ : ParisiMeasure) (n : ℕ) (h : ℝ)
    {j : Fin (2 ^ n)} {k : ℕ} (hkj : k ≤ j.1 + 1) (z : Fin (2 ^ n) → ℝ) (t : ℝ) :
    dyadicP β ζθ n h k (Function.update z j t) = dyadicP β ζθ n h k z := by
  rw [dyadicP_def, dyadicP_def]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ j.1 := Nat.lt_succ_iff.mp ((Finset.mem_range.mp hr).trans_le hkj)
  rw [dyadicXH_update_of_le β ζθ ζθ n h hr_le z t]

private lemma dyadicXH_update_hasDerivAt (β : ℕ → ℝ) (ζθ : ParisiMeasure) (n : ℕ)
    (h : ℝ) (j : Fin (2 ^ n)) (z : Fin (2 ^ n) → ℝ) {k : ℕ} (hk : k ≤ 2 ^ n) (t : ℝ) :
    HasDerivAt (fun s ↦ dyadicXH β ζθ ζθ n h k (Function.update z j s))
      (if k ≤ j.1 then 0 else Real.sqrt (dyadicV β n j.1) *
        ∏ r ∈ Finset.Ico (j.1 + 1) k,
          dyadicW β ζθ n r (dyadicXH β ζθ ζθ n h r (Function.update z j t))) t := by
  induction k with
  | zero =>
    simp only [dyadicXH_zero, Nat.zero_le, ↓reduceIte]
    exact hasDerivAt_const t h
  | succ k ih =>
    have hklt : k < 2 ^ n := Nat.lt_of_succ_le hk
    have hih := ih (Nat.le_of_lt hklt)
    have heq : (fun s ↦ dyadicXH β ζθ ζθ n h (k + 1) (Function.update z j s)) =
        fun s ↦ dyadicXH β ζθ ζθ n h k (Function.update z j s) +
          parisiCDF ζθ (dyadicQ n k) * dyadicV β n k *
            dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k (Function.update z j s)) +
          (Function.update z j s) ⟨k, hklt⟩ * Real.sqrt (dyadicV β n k) := by
      ext s; simp [dyadicXH_succ, hklt]
    rw [heq]
    have hdrift_d : HasDerivAt
        (fun s ↦ dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k (Function.update z j s)))
        (deriv (dyadicDrift β ζθ n k) (dyadicXH β ζθ ζθ n h k (Function.update z j t)) *
          (if k ≤ j.1 then 0 else Real.sqrt (dyadicV β n j.1) *
            ∏ r ∈ Finset.Ico (j.1 + 1) k,
              dyadicW β ζθ n r (dyadicXH β ζθ ζθ n h r (Function.update z j t)))) t :=
      ((parisiStepReg_dyadicF ζθ β n (k + 1)).differentiable_deriv
        (dyadicXH β ζθ ζθ n h k (Function.update z j t))).hasDerivAt.comp t hih
    set c : ℝ := parisiCDF ζθ (dyadicQ n k) * dyadicV β n k
    by_cases hkj1 : k + 1 ≤ j.1
    · have hkj : k ≤ j.1 := Nat.le_of_lt hkj1
      have hne : (⟨k, hklt⟩ : Fin (2 ^ n)) ≠ j := fun heq ↦ by
        have : k = j.1 := congrArg Fin.val heq
        omega
      have hnoise_d : HasDerivAt
          (fun s ↦ Function.update z j s ⟨k, hklt⟩ * Real.sqrt (dyadicV β n k)) 0 t := by
        simp only [Function.update_of_ne hne]; exact hasDerivAt_const t _
      have hsum_d := (hih.add (hdrift_d.const_mul c)).add hnoise_d
      simp only [hkj, hkj1, ↓reduceIte, mul_zero, add_zero] at hsum_d ⊢
      exact hsum_d
    · by_cases heq_k : k = j.1
      · subst heq_k
        have hfin_eq : (⟨j.1, hklt⟩ : Fin (2 ^ n)) = j := Fin.eta j hklt
        have hnoise_d : HasDerivAt
            (fun s ↦ Function.update z j s ⟨j.1, hklt⟩ * Real.sqrt (dyadicV β n j.1))
            (Real.sqrt (dyadicV β n j.1)) t := by
          simp only [hfin_eq, Function.update_self]
          simpa using (hasDerivAt_id t).mul_const (Real.sqrt (dyadicV β n j.1))
        have hsum_d := (hih.add (hdrift_d.const_mul c)).add hnoise_d
        simp only [le_rfl, ↓reduceIte, mul_zero, zero_add, Nat.not_succ_le_self,
          Finset.Ico_self, Finset.prod_empty, mul_one] at hsum_d ⊢
        exact hsum_d
      · have hgt : j.1 + 1 ≤ k := by omega
        have hnot_kj : ¬ (k ≤ j.1) := by omega
        have hne : (⟨k, hklt⟩ : Fin (2 ^ n)) ≠ j := fun heq ↦ by
          have : k = j.1 := congrArg Fin.val heq
          omega
        have hnoise_d : HasDerivAt
            (fun s ↦ Function.update z j s ⟨k, hklt⟩ * Real.sqrt (dyadicV β n k)) 0 t := by
          simp only [Function.update_of_ne hne]; exact hasDerivAt_const t _
        have hsum_d := (hih.add (hdrift_d.const_mul c)).add hnoise_d
        simp only [hnot_kj, hkj1, ↓reduceIte, add_zero] at hsum_d ⊢
        refine hsum_d.congr_deriv ?_
        rw [Finset.prod_Ico_succ_top hgt]
        rw [dyadicW_def]; dsimp only [c]
        ring

private lemma dyadicP_mul_prod_Ico (β : ℕ → ℝ) (ζθ : ParisiMeasure) (n : ℕ) (h : ℝ)
    {k m : ℕ} (hkm : k ≤ m) (z : Fin (2 ^ n) → ℝ) :
    dyadicP β ζθ n h k z *
        ∏ r ∈ Finset.Ico k m, dyadicW β ζθ n r (dyadicXH β ζθ ζθ n h r z) =
      dyadicP β ζθ n h m z := by
  rw [dyadicP_def, dyadicP_def]
  rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
    Finset.prod_Ico_consecutive (fun r ↦ dyadicW β ζθ n r (dyadicXH β ζθ ζθ n h r z))
      (Nat.zero_le k) hkm]

private lemma dyadicY_eq_sum (β : ℕ → ℝ) (ζ₀ ζ₁ ζθ : ParisiMeasure) (n : ℕ)
    (h : ℝ) {k : ℕ} (hk : k ≤ 2 ^ n) (z : Fin (2 ^ n) → ℝ) :
    dyadicXH β ζ₀ ζθ n h k z - dyadicXH β ζ₁ ζθ n h k z =
      ∑ m ∈ Finset.range k,
        (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) * dyadicV β n m *
          dyadicDrift β ζθ n m (dyadicXH β ζθ ζθ n h m z) := by
  rw [dyadicXH_eq_h_add_drift_add_noise β ζ₀ ζθ n h hk z,
    dyadicXH_eq_h_add_drift_add_noise β ζ₁ ζθ n h hk z]
  have h1 : (h + ∑ r ∈ Finset.range k, parisiCDF ζ₀ (dyadicQ n r) * dyadicV β n r *
          dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z) +
        ∑ j : Fin (2 ^ n), if j.1 < k then z j * Real.sqrt (dyadicV β n j.1) else 0) -
      (h + ∑ r ∈ Finset.range k, parisiCDF ζ₁ (dyadicQ n r) * dyadicV β n r *
          dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z) +
        ∑ j : Fin (2 ^ n), if j.1 < k then z j * Real.sqrt (dyadicV β n j.1) else 0) =
      ∑ r ∈ Finset.range k, (parisiCDF ζ₀ (dyadicQ n r) * dyadicV β n r *
          dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z) -
        parisiCDF ζ₁ (dyadicQ n r) * dyadicV β n r *
          dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z)) := by
    have hadd : (h + ∑ r ∈ Finset.range k, parisiCDF ζ₀ (dyadicQ n r) * dyadicV β n r *
            dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z) +
          ∑ j : Fin (2 ^ n), if j.1 < k then z j * Real.sqrt (dyadicV β n j.1) else 0) -
        (h + ∑ r ∈ Finset.range k, parisiCDF ζ₁ (dyadicQ n r) * dyadicV β n r *
            dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z) +
          ∑ j : Fin (2 ^ n), if j.1 < k then z j * Real.sqrt (dyadicV β n j.1) else 0) =
        ∑ r ∈ Finset.range k, (parisiCDF ζ₀ (dyadicQ n r) * dyadicV β n r *
            dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z)) -
          ∑ r ∈ Finset.range k, (parisiCDF ζ₁ (dyadicQ n r) * dyadicV β n r *
            dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z)) := by ring
    rw [hadd, ← Finset.sum_sub_distrib]
  rw [h1]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

private lemma abs_dyadicY_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ₀ ζ₁ ζθ : ParisiMeasure) (n : ℕ) (h : ℝ) (z : Fin (2 ^ n) → ℝ) :
    |dyadicXH β ζ₀ ζθ n h (2 ^ n) z - dyadicXH β ζ₁ ζθ n h (2 ^ n) z| ≤
      pSpinCovDeriv β 1 := by
  rw [dyadicY_eq_sum β ζ₀ ζ₁ ζθ n h le_rfl z]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∑ m ∈ Finset.range (2 ^ n),
        |(parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) * dyadicV β n m *
          dyadicDrift β ζθ n m (dyadicXH β ζθ ζθ n h m z)| ≤
      ∑ m ∈ Finset.range (2 ^ n), dyadicV β n m := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm_lt : m < 2 ^ n := Finset.mem_range.mp hm
    have hv : 0 ≤ dyadicV β n m := dyadicV_nonneg hβ hm_lt
    have hd : |parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)| ≤ 1 :=
      abs_le.mpr
        ⟨by linarith [parisiCDF_nonneg ζ₀ (dyadicQ n m), parisiCDF_le_one ζ₁ (dyadicQ n m)],
         by linarith [parisiCDF_le_one ζ₀ (dyadicQ n m), parisiCDF_nonneg ζ₁ (dyadicQ n m)]⟩
    rw [abs_mul, abs_mul, abs_of_nonneg hv]
    calc |parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)| * dyadicV β n m *
          |dyadicDrift β ζθ n m (dyadicXH β ζθ ζθ n h m z)|
        ≤ 1 * dyadicV β n m * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hd hv)
          ((parisiStepReg_dyadicF ζθ β n (m + 1)).abs_deriv_le _) (abs_nonneg _)
          (by positivity)
      _ = dyadicV β n m := by ring
  refine hterm.trans_eq ?_
  rw [dyadicV_sum_range]; simp [dyadicQ_def]

private lemma abs_dyadicG_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ₀ ζ₁ ζθ : ParisiMeasure) (n : ℕ) (h : ℝ) (k : ℕ) (z : Fin (2 ^ n) → ℝ) :
    |dyadicG β ζ₀ ζ₁ ζθ n h k z| ≤
      Real.exp (pSpinCovDeriv β 1) * pSpinCovDeriv β 1 := by
  rw [dyadicG_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∑ m ∈ Finset.Ico k (2 ^ n),
        |dyadicP β ζθ n h m z *
          (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) * dyadicV β n m *
          deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z)| ≤
      ∑ m ∈ Finset.Ico k (2 ^ n), Real.exp (pSpinCovDeriv β 1) * dyadicV β n m := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm_lt : m < 2 ^ n := (Finset.mem_Ico.mp hm).2
    have hv : 0 ≤ dyadicV β n m := dyadicV_nonneg hβ hm_lt
    have hP := dyadicP_bounds hβ ζθ n h hm_lt.le z
    have hd : |parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)| ≤ 1 :=
      abs_le.mpr
        ⟨by linarith [parisiCDF_nonneg ζ₀ (dyadicQ n m), parisiCDF_le_one ζ₁ (dyadicQ n m)],
         by linarith [parisiCDF_le_one ζ₀ (dyadicQ n m), parisiCDF_nonneg ζ₁ (dyadicQ n m)]⟩
    have hd2 : |deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z)| ≤ 1 := by
      have hreg := parisiStepReg_dyadicF ζθ β n (m + 1)
      have hpos_d : 0 < deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) :=
        hreg.deriv2_pos (dyadicXH β ζθ ζθ n h m z)
      have hle_d : deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) ≤ 1 :=
        hreg.deriv2_le_one le_rfl (dyadicXH β ζθ ζθ n h m z)
      exact abs_le.mpr ⟨by linarith, hle_d⟩
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans_le hP.1), abs_of_nonneg hv]
    calc dyadicP β ζθ n h m z *
          |parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)| * dyadicV β n m *
          |deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z)|
        ≤ Real.exp (pSpinCovDeriv β 1) * 1 * dyadicV β n m * 1 := by
          gcongr; exact hP.2
      _ = Real.exp (pSpinCovDeriv β 1) * dyadicV β n m := by ring
  refine hterm.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  by_cases hk : k ≤ 2 ^ n
  · rw [dyadicV_sum_Ico β n hk]
    have hq0 : 0 ≤ pSpinCovDeriv β (dyadicQ n k) :=
      pSpinCovDeriv_nonneg (by rw [dyadicQ_def]; positivity)
    have hq1 : dyadicQ n (2 ^ n) = 1 := by rw [dyadicQ_def]; simp
    rw [hq1]; linarith
  · have hmt : Finset.Ico k (2 ^ n) = ∅ := Finset.Ico_eq_empty_of_le (le_of_not_ge hk)
    rw [hmt, Finset.sum_empty]; exact pSpinCovDeriv_one_nonneg β

private lemma continuous_dyadicG (β : ℕ → ℝ) (ζ₀ ζ₁ ζθ : ParisiMeasure) (n : ℕ)
    (h : ℝ) (k : ℕ) : Continuous (dyadicG β ζ₀ ζ₁ ζθ n h k) :=
  continuous_finsetSum (Finset.Ico k (2 ^ n)) fun m _ ↦
    (((continuous_dyadicP β ζθ n h m).mul continuous_const).mul continuous_const).mul
      ((parisiStepReg_dyadicF ζθ β n (m + 1)).continuous_deriv2.comp
        (continuous_dyadicXH β ζθ ζθ n h m))

private lemma integral_z_mul_P_mul_Y {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ₀ ζ₁ ζθ : ParisiMeasure) (n : ℕ) (h : ℝ) (j : Fin (2 ^ n)) :
    let μ := Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1
    let Y := fun z ↦ dyadicXH β ζ₀ ζθ n h (2 ^ n) z - dyadicXH β ζ₁ ζθ n h (2 ^ n) z
    ∫ z, z j * dyadicP β ζθ n h (j.1 + 1) z * Y z ∂μ =
      Real.sqrt (dyadicV β n j.1) * ∫ z, dyadicG β ζ₀ ζ₁ ζθ n h (j.1 + 1) z ∂μ := by
  intro μ Y
  have hY_cont : Continuous Y :=
    (continuous_dyadicXH β ζ₀ ζθ n h (2 ^ n)).sub
      (continuous_dyadicXH β ζ₁ ζθ n h (2 ^ n))
  have hint_main : Integrable (fun z ↦ z j * dyadicP β ζθ n h (j.1 + 1) z * Y z) μ := by
    refine ((integrable_pi_abs_coord j).const_mul
      (Real.exp (pSpinCovDeriv β 1) * pSpinCovDeriv β 1)).mono'
      (((continuous_apply j).mul (continuous_dyadicP β ζθ n h (j.1 + 1))).mul
        hY_cont).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hP := dyadicP_bounds hβ ζθ n h (Nat.succ_le_of_lt j.2) z
    rw [Nat.succ_eq_add_one] at hP
    have hY := abs_dyadicY_le hβ ζ₀ ζ₁ ζθ n h z
    rw [abs_of_pos (zero_lt_one.trans_le hP.1)]
    calc |z j| * dyadicP β ζθ n h (j.1 + 1) z * |Y z|
        ≤ |z j| * Real.exp (pSpinCovDeriv β 1) * pSpinCovDeriv β 1 := by
          gcongr; exact hP.2
      _ = Real.exp (pSpinCovDeriv β 1) * pSpinCovDeriv β 1 * |z j| := by ring
  have hint_G : Integrable (dyadicG β ζ₀ ζ₁ ζθ n h (j.1 + 1)) μ :=
    (integrable_const (Real.exp (pSpinCovDeriv β 1) * pSpinCovDeriv β 1)).mono'
      (continuous_dyadicG β ζ₀ ζ₁ ζθ n h (j.1 + 1)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ abs_dyadicG_le hβ ζ₀ ζ₁ ζθ n h (j.1 + 1) z)
  have hslice (z : Fin (2 ^ n) → ℝ) :
      ∫ t : ℝ, t * dyadicP β ζθ n h (j.1 + 1) (Function.update z j t) *
          Y (Function.update z j t) ∂gaussianReal 0 1 =
        Real.sqrt (dyadicV β n j.1) *
          ∫ t : ℝ, dyadicG β ζ₀ ζ₁ ζθ n h (j.1 + 1) (Function.update z j t)
            ∂gaussianReal 0 1 := by
    let φ : ℝ → ℝ := fun t ↦ dyadicP β ζθ n h (j.1 + 1) (Function.update z j t) *
      Y (Function.update z j t)
    have hderiv (t : ℝ) : HasDerivAt φ
        (Real.sqrt (dyadicV β n j.1) *
          dyadicG β ζ₀ ζ₁ ζθ n h (j.1 + 1) (Function.update z j t)) t := by
      have hP_const : (fun s ↦ dyadicP β ζθ n h (j.1 + 1) (Function.update z j s)) =
          fun _ ↦ dyadicP β ζθ n h (j.1 + 1) z := by
        ext s; exact dyadicP_update_of_le β ζθ n h le_rfl z s
      have hY_sum : (fun s ↦ Y (Function.update z j s)) =
          fun s ↦ ∑ m ∈ Finset.range (2 ^ n),
            (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) * dyadicV β n m *
              dyadicDrift β ζθ n m (dyadicXH β ζθ ζθ n h m (Function.update z j s)) := by
        ext s; exact dyadicY_eq_sum β ζ₀ ζ₁ ζθ n h le_rfl _
      have hY_der : HasDerivAt (fun s ↦ Y (Function.update z j s))
          (∑ m ∈ Finset.range (2 ^ n),
            (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) * dyadicV β n m *
              (deriv (dyadicDrift β ζθ n m)
                  (dyadicXH β ζθ ζθ n h m (Function.update z j t)) *
                (if m ≤ j.1 then 0 else Real.sqrt (dyadicV β n j.1) *
                  ∏ r ∈ Finset.Ico (j.1 + 1) m, dyadicW β ζθ n r
                    (dyadicXH β ζθ ζθ n h r (Function.update z j t))))) t := by
        rw [hY_sum]
        refine HasDerivAt.fun_sum fun m hm ↦ ?_
        have hm_le : m ≤ 2 ^ n := (Finset.mem_range.mp hm).le
        exact (((parisiStepReg_dyadicF ζθ β n (m + 1)).differentiable_deriv _).hasDerivAt.comp
          t (dyadicXH_update_hasDerivAt β ζθ n h j z hm_le t)).const_mul _
      have hφ_der := hY_der.const_mul (dyadicP β ζθ n h (j.1 + 1) z)
      have hφ_eq : φ = fun s ↦ dyadicP β ζθ n h (j.1 + 1) z * Y (Function.update z j s) := by
        ext s; dsimp only [φ]; rw [dyadicP_update_of_le β ζθ n h le_rfl z s]
      rw [hφ_eq]
      refine hφ_der.congr_deriv ?_
      rw [Finset.mul_sum]
      have hsplit_zero : ∑ m ∈ Finset.range (2 ^ n), dyadicP β ζθ n h (j.1 + 1) z *
            ((parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) * dyadicV β n m *
              (deriv (dyadicDrift β ζθ n m)
                  (dyadicXH β ζθ ζθ n h m (Function.update z j t)) *
                (if m ≤ j.1 then 0 else Real.sqrt (dyadicV β n j.1) *
                  ∏ r ∈ Finset.Ico (j.1 + 1) m, dyadicW β ζθ n r
                    (dyadicXH β ζθ ζθ n h r (Function.update z j t))))) =
          ∑ m ∈ Finset.Ico (j.1 + 1) (2 ^ n), dyadicP β ζθ n h (j.1 + 1) z *
            ((parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) * dyadicV β n m *
              (deriv (dyadicDrift β ζθ n m)
                  (dyadicXH β ζθ ζθ n h m (Function.update z j t)) *
                (Real.sqrt (dyadicV β n j.1) *
                  ∏ r ∈ Finset.Ico (j.1 + 1) m, dyadicW β ζθ n r
                    (dyadicXH β ζθ ζθ n h r (Function.update z j t))))) := by
        let gterm (m : ℕ) : ℝ := dyadicP β ζθ n h (j.1 + 1) z *
          ((parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) * dyadicV β n m *
            (deriv (dyadicDrift β ζθ n m)
                (dyadicXH β ζθ ζθ n h m (Function.update z j t)) *
              (if m ≤ j.1 then 0 else Real.sqrt (dyadicV β n j.1) *
                ∏ r ∈ Finset.Ico (j.1 + 1) m, dyadicW β ζθ n r
                  (dyadicXH β ζθ ζθ n h r (Function.update z j t)))))
        have hpart := (Finset.sum_Ico_consecutive gterm (Nat.zero_le (j.1 + 1))
          (Nat.succ_le_of_lt j.2)).symm
        change ∑ m ∈ Finset.range (2 ^ n), gterm m = _
        rw [← Nat.Ico_zero_eq_range, hpart]
        have hzero : ∑ m ∈ Finset.Ico 0 (j.1 + 1), gterm m = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hm_le : m ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2
          simp [gterm, hm_le]
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hnot : ¬ (m ≤ j.1) := by have := (Finset.mem_Ico.mp hm).1; omega
        simp [gterm, hnot]
      rw [hsplit_zero]
      rw [dyadicG_def]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hjm : j.1 + 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hP_eq := dyadicP_mul_prod_Ico β ζθ n h hjm (Function.update z j t)
      rw [dyadicP_update_of_le β ζθ n h le_rfl z t] at hP_eq
      calc dyadicP β ζθ n h (j.1 + 1) z *
            ((parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) * dyadicV β n m *
              (deriv (dyadicDrift β ζθ n m)
                  (dyadicXH β ζθ ζθ n h m (Function.update z j t)) *
                (Real.sqrt (dyadicV β n j.1) *
                  ∏ r ∈ Finset.Ico (j.1 + 1) m,
                    dyadicW β ζθ n r (dyadicXH β ζθ ζθ n h r (Function.update z j t)))))
          = Real.sqrt (dyadicV β n j.1) *
              ((dyadicP β ζθ n h (j.1 + 1) z *
                  ∏ r ∈ Finset.Ico (j.1 + 1) m,
                    dyadicW β ζθ n r (dyadicXH β ζθ ζθ n h r (Function.update z j t))) *
                (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) * dyadicV β n m *
                deriv (dyadicDrift β ζθ n m)
                  (dyadicXH β ζθ ζθ n h m (Function.update z j t))) := by
              ring
        _ = Real.sqrt (dyadicV β n j.1) *
              (dyadicP β ζθ n h m (Function.update z j t) *
                (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) * dyadicV β n m *
                deriv (dyadicDrift β ζθ n m)
                  (dyadicXH β ζθ ζθ n h m (Function.update z j t))) := by
              rw [hP_eq]
    have hφ_diff : Differentiable ℝ φ := fun t ↦ (hderiv t).differentiableAt
    have hderiv_eq : deriv φ = fun t ↦ Real.sqrt (dyadicV β n j.1) *
        dyadicG β ζ₀ ζ₁ ζθ n h (j.1 + 1) (Function.update z j t) :=
      funext fun t ↦ (hderiv t).deriv
    have htf : Integrable (fun t : ℝ ↦ t * φ t) (gaussianReal 0 1) := by
      refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul
        (Real.exp (pSpinCovDeriv β 1) * pSpinCovDeriv β 1)).mono'
        ((continuous_id.mul (((continuous_dyadicP β ζθ n h (j.1 + 1)).mul hY_cont).comp
          (continuous_const.update j continuous_id))).aestronglyMeasurable)
        (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hP := dyadicP_bounds hβ ζθ n h (Nat.succ_le_of_lt j.2) (Function.update z j t)
      rw [Nat.succ_eq_add_one] at hP
      have hY := abs_dyadicY_le hβ ζ₀ ζ₁ ζθ n h (Function.update z j t)
      rw [abs_of_pos (zero_lt_one.trans_le hP.1)]
      calc |t| * (dyadicP β ζθ n h (j.1 + 1) (Function.update z j t) *
            |Y (Function.update z j t)|)
          ≤ |t| * (Real.exp (pSpinCovDeriv β 1) * pSpinCovDeriv β 1) := by gcongr; exact hP.2
        _ = Real.exp (pSpinCovDeriv β 1) * pSpinCovDeriv β 1 * |t| := by ring
    have hdφ : Integrable (deriv φ) (gaussianReal 0 1) := by
      rw [hderiv_eq]
      refine (integrable_const (Real.sqrt (dyadicV β n j.1) *
          (Real.exp (pSpinCovDeriv β 1) * pSpinCovDeriv β 1))).mono'
        (continuous_const.mul ((continuous_dyadicG β ζ₀ ζ₁ ζθ n h (j.1 + 1)).comp
          (continuous_const.update j continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (abs_dyadicG_le hβ ζ₀ ζ₁ ζθ n h (j.1 + 1) _)
        (Real.sqrt_nonneg _)
    have hibp :=
      TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal φ hφ_diff htf hdφ
    rw [hderiv_eq, integral_const_mul] at hibp
    simpa only [φ, mul_assoc] using hibp
  calc ∫ z, z j * dyadicP β ζθ n h (j.1 + 1) z * Y z ∂μ
      = ∫ z, ∫ t : ℝ, Function.update z j t j *
            dyadicP β ζθ n h (j.1 + 1) (Function.update z j t) *
            Y (Function.update z j t) ∂gaussianReal 0 1 ∂μ :=
          (TauCeti.integral_integral_update_pi
            (fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1) j hint_main).symm
    _ = ∫ z, Real.sqrt (dyadicV β n j.1) *
            ∫ t : ℝ, dyadicG β ζ₀ ζ₁ ζθ n h (j.1 + 1) (Function.update z j t)
              ∂gaussianReal 0 1 ∂μ :=
          integral_congr_ae (ae_of_all _ fun z ↦ by
            simp_rw [Function.update_self]; exact hslice z)
    _ = Real.sqrt (dyadicV β n j.1) *
          ∫ z, ∫ t : ℝ, dyadicG β ζ₀ ζ₁ ζθ n h (j.1 + 1) (Function.update z j t)
            ∂gaussianReal 0 1 ∂μ := integral_const_mul _ _
    _ = Real.sqrt (dyadicV β n j.1) *
          ∫ z, dyadicG β ζ₀ ζ₁ ζθ n h (j.1 + 1) z ∂μ := by
          rw [TauCeti.integral_integral_update_pi
            (fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1) j hint_G]

private lemma integral_sum_z_mul_P_sq_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζθ : ParisiMeasure) (n : ℕ) (h : ℝ) (J : Finset (Fin (2 ^ n))) :
    let μ := Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1
    ∫ z, (∑ j ∈ J, Real.sqrt (dyadicV β n j.1) *
          dyadicP β ζθ n h (j.1 + 1) z * z j) ^ 2 ∂μ ≤
      Real.exp (2 * pSpinCovDeriv β 1) * ∑ j ∈ J, dyadicV β n j.1 := by
  intro μ
  have hint_sq (i : Fin (2 ^ n)) :
      Integrable (fun z ↦ (dyadicP β ζθ n h (i.1 + 1) z * z i) ^ 2) μ := by
    refine ((integrable_pi_coord_pow i 2).const_mul (Real.exp (2 * pSpinCovDeriv β 1))).mono'
      ((((continuous_dyadicP β ζθ n h (i.1 + 1)).mul
        (continuous_apply i)).pow 2).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    have hP := dyadicP_bounds hβ ζθ n h (Nat.succ_le_of_lt i.2) z
    have hP2 : (dyadicP β ζθ n h (i.1 + 1) z) ^ 2 ≤ Real.exp (2 * pSpinCovDeriv β 1) := by
      calc (dyadicP β ζθ n h (i.1 + 1) z) ^ 2 ≤ (Real.exp (pSpinCovDeriv β 1)) ^ 2 :=
            pow_le_pow_left₀ (zero_le_one.trans hP.1) hP.2 2
        _ = Real.exp (2 * pSpinCovDeriv β 1) := by rw [← Real.exp_nat_mul]; ring_nf
    exact mul_le_mul_of_nonneg_right hP2 (sq_nonneg _)
  have hint_prod (i j : Fin (2 ^ n)) : Integrable (fun z ↦
      (Real.sqrt (dyadicV β n i.1) * dyadicP β ζθ n h (i.1 + 1) z * z i) *
      (Real.sqrt (dyadicV β n j.1) * dyadicP β ζθ n h (j.1 + 1) z * z j)) μ := by
    have hbd (z : Fin (2 ^ n) → ℝ) :
        |(Real.sqrt (dyadicV β n i.1) * dyadicP β ζθ n h (i.1 + 1) z * z i) *
          (Real.sqrt (dyadicV β n j.1) * dyadicP β ζθ n h (j.1 + 1) z * z j)| ≤
        (Real.sqrt (dyadicV β n i.1) * Real.sqrt (dyadicV β n j.1) *
          Real.exp (2 * pSpinCovDeriv β 1)) * (|z i * z j|) := by
      have hPi := dyadicP_bounds hβ ζθ n h (Nat.succ_le_of_lt i.2) z
      have hPj := dyadicP_bounds hβ ζθ n h (Nat.succ_le_of_lt j.2) z
      rw [Nat.succ_eq_add_one] at hPi hPj
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_pos (zero_lt_one.trans_le hPi.1), abs_of_pos (zero_lt_one.trans_le hPj.1)]
      have hexp : Real.exp (pSpinCovDeriv β 1) * Real.exp (pSpinCovDeriv β 1) =
          Real.exp (2 * pSpinCovDeriv β 1) := by rw [← Real.exp_add]; ring_nf
      calc Real.sqrt (dyadicV β n i.1) * dyadicP β ζθ n h (i.1 + 1) z * |z i| *
            (Real.sqrt (dyadicV β n j.1) * dyadicP β ζθ n h (j.1 + 1) z * |z j|)
        ≤ Real.sqrt (dyadicV β n i.1) * Real.exp (pSpinCovDeriv β 1) * |z i| *
            (Real.sqrt (dyadicV β n j.1) * Real.exp (pSpinCovDeriv β 1) * |z j|) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hPi.2 (Real.sqrt_nonneg _)) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hPj.2 (Real.sqrt_nonneg _)) (abs_nonneg _))
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
              (zero_le_one.trans hPj.1)) (abs_nonneg _))
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
              (Real.exp_pos _).le) (abs_nonneg _))
        _ = (Real.sqrt (dyadicV β n i.1) * Real.sqrt (dyadicV β n j.1) *
              Real.exp (2 * pSpinCovDeriv β 1)) * |z i * z j| := by
            rw [abs_mul, ← hexp]; ring
    exact ((integrable_pi_coord_mul i j).abs.const_mul _).mono'
      ((((continuous_const.mul (continuous_dyadicP β ζθ n h (i.1 + 1))).mul
          (continuous_apply i)).mul
        ((continuous_const.mul (continuous_dyadicP β ζθ n h (j.1 + 1))).mul
          (continuous_apply j)))).aestronglyMeasurable
      (ae_of_all _ hbd)
  have horth {i j : Fin (2 ^ n)} (hlt : i < j) :
      ∫ z, (Real.sqrt (dyadicV β n i.1) * dyadicP β ζθ n h (i.1 + 1) z * z i) *
        (Real.sqrt (dyadicV β n j.1) * dyadicP β ζθ n h (j.1 + 1) z * z j) ∂μ = 0 := by
    rw [← TauCeti.integral_integral_update_pi
      (fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1) j (hint_prod i j)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun z ↦ ?_)
    have hne : i ≠ j := ne_of_lt hlt
    have hi_le : i.1 + 1 ≤ j.1 := Fin.lt_def.mp hlt
    have heq : (fun t : ℝ ↦ (Real.sqrt (dyadicV β n i.1) *
          dyadicP β ζθ n h (i.1 + 1) (Function.update z j t) * (Function.update z j t i)) *
          (Real.sqrt (dyadicV β n j.1) * dyadicP β ζθ n h (j.1 + 1) (Function.update z j t) *
            (Function.update z j t j))) =
        fun t ↦ (Real.sqrt (dyadicV β n i.1) * dyadicP β ζθ n h (i.1 + 1) z * z i *
          (Real.sqrt (dyadicV β n j.1) * dyadicP β ζθ n h (j.1 + 1) z)) * t := by
      ext t
      rw [dyadicP_update_of_le β ζθ n h (hi_le.trans (Nat.le_succ j.1)) z t,
        dyadicP_update_of_le β ζθ n h le_rfl z t,
        Function.update_of_ne hne, Function.update_self]
      ring
    refine (integral_congr_ae (ae_of_all _ fun t ↦ congrFun heq t)).trans
      (by rw [integral_const_mul, integral_id_gaussianReal, mul_zero]; rfl)
  have horth_ne {i j : Fin (2 ^ n)} (hne : i ≠ j) :
      ∫ z, (Real.sqrt (dyadicV β n i.1) * dyadicP β ζθ n h (i.1 + 1) z * z i) *
        (Real.sqrt (dyadicV β n j.1) * dyadicP β ζθ n h (j.1 + 1) z * z j) ∂μ = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact horth hlt
    · simpa only [mul_comm] using horth hgt
  have hexpand : (fun z ↦ (∑ j ∈ J, Real.sqrt (dyadicV β n j.1) *
        dyadicP β ζθ n h (j.1 + 1) z * z j) ^ 2) =
      fun z ↦ ∑ i ∈ J, ∑ j ∈ J,
        (Real.sqrt (dyadicV β n i.1) * dyadicP β ζθ n h (i.1 + 1) z * z i) *
        (Real.sqrt (dyadicV β n j.1) * dyadicP β ζθ n h (j.1 + 1) z * z j) := by
    ext z; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  rw [hexpand, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_prod i j]
  have hrow (i : Fin (2 ^ n)) (hi : i ∈ J) :
      ∫ z, ∑ j ∈ J, (Real.sqrt (dyadicV β n i.1) * dyadicP β ζθ n h (i.1 + 1) z * z i) *
        (Real.sqrt (dyadicV β n j.1) * dyadicP β ζθ n h (j.1 + 1) z * z j) ∂μ ≤
      Real.exp (2 * pSpinCovDeriv β 1) * dyadicV β n i.1 := by
    rw [integral_finsetSum _ fun j _ ↦ hint_prod i j,
      Finset.sum_eq_single i (fun j _ hji ↦ horth_ne hji.symm) (fun hni ↦ (hni hi).elim)]
    have heq_sq : (fun z ↦ (Real.sqrt (dyadicV β n i.1) *
          dyadicP β ζθ n h (i.1 + 1) z * z i) *
          (Real.sqrt (dyadicV β n i.1) * dyadicP β ζθ n h (i.1 + 1) z * z i)) =
        fun z ↦ dyadicV β n i.1 * (dyadicP β ζθ n h (i.1 + 1) z * z i) ^ 2 := by
      ext z; rw [← sq, mul_pow, mul_pow, Real.sq_sqrt (dyadicV_nonneg hβ i.2)]; ring
    rw [heq_sq, integral_const_mul]
    have hdiag : ∫ z, (dyadicP β ζθ n h (i.1 + 1) z * z i) ^ 2 ∂μ ≤
        Real.exp (2 * pSpinCovDeriv β 1) := by
      have hmono := integral_mono (hint_sq i)
        ((integrable_pi_coord_pow i 2).const_mul (Real.exp (2 * pSpinCovDeriv β 1)))
        fun z ↦ by
          have hP := dyadicP_bounds hβ ζθ n h (Nat.succ_le_of_lt i.2) z
          have hP2 :
              (dyadicP β ζθ n h (i.1 + 1) z) ^ 2 ≤ Real.exp (2 * pSpinCovDeriv β 1) := by
            calc (dyadicP β ζθ n h (i.1 + 1) z) ^ 2 ≤ (Real.exp (pSpinCovDeriv β 1)) ^ 2 :=
                  pow_le_pow_left₀ (zero_le_one.trans hP.1) hP.2 2
              _ = Real.exp (2 * pSpinCovDeriv β 1) := by rw [← Real.exp_nat_mul]; ring_nf
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hP2 (sq_nonneg _)
      rw [integral_const_mul, integral_pi_coord_sq i, mul_one] at hmono
      exact hmono
    calc dyadicV β n i.1 * ∫ z, (dyadicP β ζθ n h (i.1 + 1) z * z i) ^ 2 ∂μ
        ≤ dyadicV β n i.1 * Real.exp (2 * pSpinCovDeriv β 1) :=
          mul_le_mul_of_nonneg_left hdiag (dyadicV_nonneg hβ i.2)
      _ = Real.exp (2 * pSpinCovDeriv β 1) * dyadicV β n i.1 := mul_comm _ _
  calc ∑ i ∈ J, ∫ z, ∑ j ∈ J,
        (Real.sqrt (dyadicV β n i.1) * dyadicP β ζθ n h (i.1 + 1) z * z i) *
        (Real.sqrt (dyadicV β n j.1) * dyadicP β ζθ n h (j.1 + 1) z * z j) ∂μ
      ≤ ∑ i ∈ J, Real.exp (2 * pSpinCovDeriv β 1) * dyadicV β n i.1 :=
          Finset.sum_le_sum hrow
    _ = Real.exp (2 * pSpinCovDeriv β 1) * ∑ j ∈ J, dyadicV β n j.1 := by rw [Finset.mul_sum]

private lemma dyadic_finset_Y_sq_lb {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ₀ ζ₁ : ParisiMeasure) {a b : ℝ≥0∞} (hab : a + b = 1) (n : ℕ) (h s cJ cMid : ℝ)
    (hs : s = 1 ∨ s = -1) (hcJ_pos : 0 < cJ) (hcMid_pos : 0 < cMid) (J : Finset (Fin (2 ^ n)))
    (V S : ℝ) (hVJ : cJ ≤ V) (hV_def : V = ∑ j ∈ J, dyadicV β n j.1)
    (hS_def : S = ∑ j ∈ J, dyadicV β n j.1 *
      (-s * ∫ z : Fin (2 ^ n) → ℝ,
        dyadicG β ζ₀ ζ₁ (ProbabilityMeasure.convexComb hab ζ₀ ζ₁) n h (j.1 + 1) z
        ∂(Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1)))
    (hS_lb : cMid / 2 ≤ |S / V|) :
    Real.exp (-2 * pSpinCovDeriv β 1) * cJ * (cMid / 2) ^ 2 ≤
      ∫ z : Fin (2 ^ n) → ℝ,
        (dyadicXH β ζ₀ (ProbabilityMeasure.convexComb hab ζ₀ ζ₁) n h (2 ^ n) z -
          dyadicXH β ζ₁ (ProbabilityMeasure.convexComb hab ζ₀ ζ₁) n h (2 ^ n) z) ^ 2
        ∂(Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1) := by
  let ζθ := ProbabilityMeasure.convexComb hab ζ₀ ζ₁
  let μ := Measure.pi (fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1)
  let Y : (Fin (2 ^ n) → ℝ) → ℝ :=
    fun z ↦ dyadicXH β ζ₀ ζθ n h (2 ^ n) z - dyadicXH β ζ₁ ζθ n h (2 ^ n) z
  let A : ℕ → ℝ := fun k ↦ ∫ z, dyadicG β ζ₀ ζ₁ ζθ n h k z ∂μ
  have hV_pos : 0 < V := hcJ_pos.trans_le hVJ
  have hS_abs : V * (cMid / 2) ≤ |S| := by
    rwa [abs_div, abs_of_pos hV_pos, le_div_iff₀ hV_pos, mul_comm] at hS_lb
  let Z : (Fin (2 ^ n) → ℝ) → ℝ := fun z ↦
    ∑ j ∈ J, Real.sqrt (dyadicV β n j.1) * dyadicP β ζθ n h (j.1 + 1) z * z j
  have hZ_cont : Continuous Z := continuous_finsetSum _ fun j _ ↦
    ((continuous_const.mul (continuous_dyadicP β ζθ n h (j.1 + 1))).mul (continuous_apply j))
  have hint_ZY_term (j : Fin (2 ^ n)) :
      Integrable (fun z ↦ (Real.sqrt (dyadicV β n j.1) *
        dyadicP β ζθ n h (j.1 + 1) z * z j) * Y z) μ := by
    refine ((integrable_pi_abs_coord j).const_mul (Real.sqrt (dyadicV β n j.1) *
        Real.exp (pSpinCovDeriv β 1) * pSpinCovDeriv β 1)).mono'
      ((((continuous_const.mul (continuous_dyadicP β ζθ n h (j.1 + 1))).mul
        (continuous_apply j)).mul ((continuous_dyadicXH β ζ₀ ζθ n h (2 ^ n)).sub
          (continuous_dyadicXH β ζ₁ ζθ n h (2 ^ n)))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    have hP := dyadicP_bounds hβ ζθ n h (Nat.succ_le_of_lt j.2) z
    have hY := abs_dyadicY_le hβ ζ₀ ζ₁ ζθ n h z
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (zero_lt_one.trans_le hP.1)]
    calc Real.sqrt (dyadicV β n j.1) * dyadicP β ζθ n h (j.1 + 1) z * |z j| * |Y z|
        ≤ Real.sqrt (dyadicV β n j.1) * Real.exp (pSpinCovDeriv β 1) * |z j| *
            pSpinCovDeriv β 1 := by
          gcongr; exact hP.2
      _ = (Real.sqrt (dyadicV β n j.1) * Real.exp (pSpinCovDeriv β 1) * pSpinCovDeriv β 1) *
            |z j| := by ring
  have hint_ZY : Integrable (fun z ↦ Z z * Y z) μ := by
    have heq : (fun z ↦ Z z * Y z) = fun z ↦ ∑ j ∈ J,
        (Real.sqrt (dyadicV β n j.1) * dyadicP β ζθ n h (j.1 + 1) z * z j) * Y z := by
      ext z; dsimp only [Z]; rw [Finset.sum_mul]
    rw [heq]; exact integrable_finsetSum _ fun j _ ↦ hint_ZY_term j
  have hint_Z2 : Integrable (fun z ↦ (Z z) ^ 2) μ := by
    have hbd (z : Fin (2 ^ n) → ℝ) : (Z z) ^ 2 ≤ (J.card : ℝ) * ∑ j ∈ J,
        dyadicV β n j.1 * (Real.exp (pSpinCovDeriv β 1)) ^ 2 * (z j) ^ 2 := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := J)
        (f := fun j ↦ Real.sqrt (dyadicV β n j.1) * dyadicP β ζθ n h (j.1 + 1) z * z j)
      refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
        (Nat.cast_nonneg _))
      have hP := dyadicP_bounds hβ ζθ n h (Nat.succ_le_of_lt j.2) z
      have hvj := dyadicV_nonneg hβ j.2
      rw [mul_pow, mul_pow, Real.sq_sqrt hvj]
      have hP2 : (dyadicP β ζθ n h (j.1 + 1) z) ^ 2 ≤ (Real.exp (pSpinCovDeriv β 1)) ^ 2 :=
        pow_le_pow_left₀ (zero_le_one.trans hP.1) hP.2 2
      gcongr
    refine ((integrable_finsetSum J fun j _ ↦
        (integrable_pi_coord_pow j 2).const_mul
          (dyadicV β n j.1 * (Real.exp (pSpinCovDeriv β 1)) ^ 2)).const_mul
          (J.card : ℝ)).mono'
      (hZ_cont.pow 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hbd z
  have hint_Y2 : Integrable (fun z ↦ (Y z) ^ 2) μ := by
    refine (integrable_const ((pSpinCovDeriv β 1) ^ 2)).mono'
      (((continuous_dyadicXH β ζ₀ ζθ n h (2 ^ n)).sub
        (continuous_dyadicXH β ζ₁ ζθ n h (2 ^ n))).pow 2).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hY := abs_dyadicY_le hβ ζ₀ ζ₁ ζθ n h z
    have hY2 := pow_le_pow_left₀ (abs_nonneg _) hY 2
    rwa [sq_abs] at hY2
  have hS_eq : S = (-s) * ∫ z, Z z * Y z ∂μ := by
    have heq_ZY : ∫ z, Z z * Y z ∂μ = ∑ j ∈ J,
        Real.sqrt (dyadicV β n j.1) *
          ∫ z, z j * dyadicP β ζθ n h (j.1 + 1) z * Y z ∂μ := by
      have h1 : (fun z ↦ Z z * Y z) = fun z ↦ ∑ j ∈ J,
          Real.sqrt (dyadicV β n j.1) * (z j * dyadicP β ζθ n h (j.1 + 1) z * Y z) := by
        ext z; dsimp only [Z]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, integral_finsetSum _ fun j _ ↦ by
        convert hint_ZY_term j using 1; ext z; ring]
      refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    rw [heq_ZY, Finset.mul_sum, hS_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_z_mul_P_mul_Y hβ ζ₀ ζ₁ ζθ n h j]
    have hsq : Real.sqrt (dyadicV β n j.1) * Real.sqrt (dyadicV β n j.1) = dyadicV β n j.1 :=
      Real.mul_self_sqrt (dyadicV_nonneg hβ j.2)
    calc dyadicV β n j.1 * (-s * A (j.1 + 1))
        = -s * ((Real.sqrt (dyadicV β n j.1) * Real.sqrt (dyadicV β n j.1)) *
            ∫ z, dyadicG β ζ₀ ζ₁ ζθ n h (j.1 + 1) z ∂μ) := by
          dsimp only [A]; rw [hsq]; ring
      _ = -s * (Real.sqrt (dyadicV β n j.1) *
            (Real.sqrt (dyadicV β n j.1) *
              ∫ z, dyadicG β ζ₀ ζ₁ ζθ n h (j.1 + 1) z ∂μ)) := by ring
  have hs_abs : |-s| = 1 := by
    rcases hs with rfl | rfl <;> norm_num
  have hsq_S : (V * (cMid / 2)) ^ 2 ≤ (∫ z, Z z * Y z ∂μ) ^ 2 := by
    have h1 : (V * (cMid / 2)) ^ 2 ≤ |S| ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hV_pos.le (half_pos hcMid_pos).le) hS_abs 2
    have h2 : |S| = |∫ z, Z z * Y z ∂μ| := by
      rw [hS_eq, abs_mul, hs_abs, one_mul]
    simpa [h2, sq_abs] using h1
  have hcs := sq_integral_mul_le μ hint_Z2 hint_Y2 hint_ZY
  have hZ2_le : ∫ z, (Z z) ^ 2 ∂μ ≤ Real.exp (2 * pSpinCovDeriv β 1) * V := by
    rw [hV_def]; exact integral_sum_z_mul_P_sq_le hβ ζθ n h J
  have hcomb : V ^ 2 * (cMid / 2) ^ 2 ≤
      (Real.exp (2 * pSpinCovDeriv β 1) * V) * ∫ z, (Y z) ^ 2 ∂μ := by
    calc V ^ 2 * (cMid / 2) ^ 2 = (V * (cMid / 2)) ^ 2 := by ring
      _ ≤ (∫ z, Z z * Y z ∂μ) ^ 2 := hsq_S
      _ ≤ (∫ z, (Z z) ^ 2 ∂μ) * ∫ z, (Y z) ^ 2 ∂μ := hcs
      _ ≤ (Real.exp (2 * pSpinCovDeriv β 1) * V) * ∫ z, (Y z) ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_right hZ2_le (integral_nonneg fun z ↦ sq_nonneg _)
  have hdiv :
      Real.exp (-2 * pSpinCovDeriv β 1) * V * (cMid / 2) ^ 2 ≤ ∫ z, (Y z) ^ 2 ∂μ := by
    have hmul := div_le_div_of_nonneg_right hcomb
      (mul_pos (Real.exp_pos (2 * pSpinCovDeriv β 1)) hV_pos).le
    have hl : V ^ 2 * (cMid / 2) ^ 2 / (Real.exp (2 * pSpinCovDeriv β 1) * V) =
        Real.exp (-2 * pSpinCovDeriv β 1) * V * (cMid / 2) ^ 2 := by
      rw [show -2 * pSpinCovDeriv β 1 = -(2 * pSpinCovDeriv β 1) by ring, Real.exp_neg]
      field_simp [hV_pos.ne', (Real.exp_pos _).ne']
    have hr : (Real.exp (2 * pSpinCovDeriv β 1) * V) * (∫ z, (Y z) ^ 2 ∂μ) /
          (Real.exp (2 * pSpinCovDeriv β 1) * V) = ∫ z, (Y z) ^ 2 ∂μ := by
      field_simp [hV_pos.ne', (Real.exp_pos _).ne']
    rwa [hl, hr] at hmul
  have hcJ_step : Real.exp (-2 * pSpinCovDeriv β 1) * cJ * (cMid / 2) ^ 2 ≤
      Real.exp (-2 * pSpinCovDeriv β 1) * V * (cMid / 2) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVJ (Real.exp_pos _).le)
      (sq_nonneg _)
  exact hcJ_step.trans hdiv

private lemma sum_weighted_gap {ι : Type*} (J₁ J₃ : Finset ι) (v a : ι → ℝ) (c : ℝ)
    (hv : ∀ j, 0 ≤ v j) (hgap : ∀ j₁ ∈ J₁, ∀ j₃ ∈ J₃, c ≤ a j₁ - a j₃) :
    (∑ j ∈ J₁, v j) * (∑ j ∈ J₃, v j) * c ≤
      (∑ j ∈ J₃, v j) * (∑ j ∈ J₁, v j * a j) -
        (∑ j ∈ J₁, v j) * (∑ j ∈ J₃, v j * a j) := by
  have hdiff : (∑ j ∈ J₃, v j) * (∑ j ∈ J₁, v j * a j) -
      (∑ j ∈ J₁, v j) * (∑ j ∈ J₃, v j * a j) =
      ∑ j₁ ∈ J₁, ∑ j₃ ∈ J₃, v j₁ * v j₃ * (a j₁ - a j₃) := by
    have h1 : (∑ j ∈ J₃, v j) * (∑ j ∈ J₁, v j * a j) =
        ∑ j₁ ∈ J₁, ∑ j₃ ∈ J₃, v j₁ * v j₃ * a j₁ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₃ _ ↦ by ring
    have h2 : (∑ j ∈ J₁, v j) * (∑ j ∈ J₃, v j * a j) =
        ∑ j₁ ∈ J₁, ∑ j₃ ∈ J₃, v j₁ * v j₃ * a j₃ := by
      rw [Finset.mul_sum]
      have heq : (∑ j₃ ∈ J₃, (∑ j₁ ∈ J₁, v j₁) * (v j₃ * a j₃)) =
          ∑ j₃ ∈ J₃, ∑ j₁ ∈ J₁, v j₁ * v j₃ * a j₃ := by
        refine Finset.sum_congr rfl fun j₃ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ ↦ by ring
      rw [heq, Finset.sum_comm]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j₃ _ ↦ by ring
  have hprod : (∑ j ∈ J₁, v j) * (∑ j ∈ J₃, v j) * c =
      ∑ j₁ ∈ J₁, ∑ j₃ ∈ J₃, v j₁ * v j₃ * c := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    have heq : v j₁ * (∑ j₃ ∈ J₃, v j₃) * c =
        v j₁ * ((∑ j₃ ∈ J₃, v j₃) * c) := by ring
    rw [heq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₃ _ ↦ by ring
  rw [hdiff, hprod]
  refine Finset.sum_le_sum fun j₁ hj₁ ↦ Finset.sum_le_sum fun j₃ hj₃ ↦ ?_
  exact mul_le_mul_of_nonneg_left (hgap j₁ hj₁ j₃ hj₃) (mul_nonneg (hv j₁) (hv j₃))

private lemma dyadic_ico_A_gap {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ₀ ζ₁ ζθ : ParisiMeasure) (n : ℕ) (h t₀ t₁ d₀ s R₀ cHess cJ : ℝ)
    (_ht₀ : 0 < t₀) (_ht₁ : t₁ < 1) (hd₀ : 0 < d₀)
    (hR₀_pos : 0 < R₀) (hcHess_pos : 0 < cHess)
    (hR₀_sq : R₀ ^ 2 = 2 * (2 * (|h| + pSpinCovDeriv β 1) ^ 2 + 2 * pSpinCovDeriv β 1) + 1)
    (hcHess_eq : cHess = parisiHessianLower β R₀)
    (hsep : ∀ t ∈ Set.Icc t₀ t₁, d₀ ≤ s * (parisiCDF ζ₁ t - parisiCDF ζ₀ t))
    {i₁Lo i₁Hi i₂Lo i₂Hi i₃Lo i₃Hi : ℕ}
    (h1_lo : t₀ ≤ (i₁Lo : ℝ) / (2 ^ n : ℕ))
    (h3_hi : (i₃Hi : ℝ) / (2 ^ n : ℕ) ≤ t₁)
    (h2_M : i₂Hi ≤ 2 ^ n) (h3_M : i₃Hi ≤ 2 ^ n)
    (h12 : i₁Hi ≤ i₂Lo) (hi₂_le : i₂Lo ≤ i₂Hi) (h23 : i₂Hi ≤ i₃Lo)
    (hV2_lb : cJ ≤ ∑ k ∈ Finset.Ico i₂Lo i₂Hi, dyadicV β n k)
    {j₁ j₃ : ℕ} (hj₁ : j₁ ∈ Finset.Ico i₁Lo i₁Hi)
    (hj₃ : j₃ ∈ Finset.Ico i₃Lo i₃Hi) :
    (d₀ / 2 * cHess) * cJ ≤ (-s) *
      ((∫ z : Fin (2 ^ n) → ℝ, dyadicG β ζ₀ ζ₁ ζθ n h (j₁ + 1) z
          ∂(Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1)) -
        (∫ z : Fin (2 ^ n) → ℝ, dyadicG β ζ₀ ζ₁ ζθ n h (j₃ + 1) z
          ∂(Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1))) := by
  let μ := Measure.pi (fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1)
  have hj₁_mem := Finset.mem_Ico.mp hj₁
  have hj₃_mem := Finset.mem_Ico.mp hj₃
  have hj_le : j₁ + 1 ≤ j₃ + 1 := by omega
  have hj₃_M : j₃ + 1 ≤ 2 ^ n := by omega
  have hint_G (k : ℕ) : Integrable (dyadicG β ζ₀ ζ₁ ζθ n h k) μ :=
    (integrable_const (Real.exp (pSpinCovDeriv β 1) * pSpinCovDeriv β 1)).mono'
      (continuous_dyadicG β ζ₀ ζ₁ ζθ n h k).aestronglyMeasurable
      (ae_of_all _ fun z ↦ abs_dyadicG_le hβ ζ₀ ζ₁ ζθ n h k z)
  have hdiff_G (z : Fin (2 ^ n) → ℝ) :
      dyadicG β ζ₀ ζ₁ ζθ n h (j₁ + 1) z - dyadicG β ζ₀ ζ₁ ζθ n h (j₃ + 1) z =
        ∑ m ∈ Finset.Ico (j₁ + 1) (j₃ + 1), dyadicP β ζθ n h m z *
          (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) * dyadicV β n m *
          deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) := by
    rw [dyadicG_def, dyadicG_def]
    have hcon := (Finset.sum_Ico_consecutive
      (fun m ↦ dyadicP β ζθ n h m z *
        (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) * dyadicV β n m *
        deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z))
      hj_le hj₃_M).symm
    linarith
  have hterm_int (m : ℕ) (hm : m < 2 ^ n) : Integrable (fun z ↦
      dyadicP β ζθ n h m z *
        (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) * dyadicV β n m *
        deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z)) μ := by
    have hreg := parisiStepReg_dyadicF ζθ β n (m + 1)
    refine (integrable_const (Real.exp (pSpinCovDeriv β 1) * dyadicV β n m)).mono'
      ((((continuous_dyadicP β ζθ n h m).mul continuous_const).mul continuous_const).mul
        (hreg.continuous_deriv2.comp
          (continuous_dyadicXH β ζθ ζθ n h m))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    have hP := dyadicP_bounds hβ ζθ n h hm.le z
    have hv := dyadicV_nonneg hβ hm
    have hd : |parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [parisiCDF_nonneg ζ₀ (dyadicQ n m),
        parisiCDF_le_one ζ₁ (dyadicQ n m)],
        by linarith [parisiCDF_le_one ζ₀ (dyadicQ n m),
          parisiCDF_nonneg ζ₁ (dyadicQ n m)]⟩
    have hd2_pos : 0 < deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) :=
      hreg.deriv2_pos _
    have hd2_le1 : deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) ≤ 1 :=
      hreg.deriv2_le_one le_rfl _
    have hd2 : |deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z)| ≤ 1 :=
      abs_le.mpr ⟨by linarith, hd2_le1⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (zero_lt_one.trans_le hP.1), abs_of_nonneg hv]
    calc dyadicP β ζθ n h m z *
          |parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)| * dyadicV β n m *
          |deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z)|
        ≤ Real.exp (pSpinCovDeriv β 1) * 1 * dyadicV β n m * 1 := by gcongr; exact hP.2
      _ = Real.exp (pSpinCovDeriv β 1) * dyadicV β n m := by ring
  have hA_diff : (-s) *
        ((∫ z, dyadicG β ζ₀ ζ₁ ζθ n h (j₁ + 1) z ∂μ) -
          (∫ z, dyadicG β ζ₀ ζ₁ ζθ n h (j₃ + 1) z ∂μ)) =
      ∑ m ∈ Finset.Ico (j₁ + 1) (j₃ + 1),
        (-s * (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m))) * dyadicV β n m *
          ∫ z, dyadicP β ζθ n h m z *
            deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) ∂μ := by
    rw [← integral_sub (hint_G (j₁ + 1)) (hint_G (j₃ + 1)),
      integral_congr_ae (ae_of_all _ hdiff_G),
      integral_finsetSum _ fun m hm ↦ hterm_int m ((Finset.mem_Ico.mp hm).2.trans_le hj₃_M),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have heq : (fun z ↦ dyadicP β ζθ n h m z *
          (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) * dyadicV β n m *
          deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z)) =
        fun z ↦
          ((parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) * dyadicV β n m) *
          (dyadicP β ζθ n h m z *
            deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z)) := by
      ext z; ring
    rw [heq, integral_const_mul]; ring
  have hterm_nn (m : ℕ) (hm : m ∈ Finset.Ico (j₁ + 1) (j₃ + 1)) :
      d₀ ≤ -s * (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) ∧
      0 ≤ (-s * (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m))) *
        dyadicV β n m *
        ∫ z, dyadicP β ζθ n h m z *
          deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) ∂μ := by
    have hmm := Finset.mem_Ico.mp hm
    have hm_lt : m < 2 ^ n := hmm.2.trans_le hj₃_M
    have hqm : dyadicQ n m ∈ Set.Icc t₀ t₁ := by
      rw [dyadicQ_def]
      have hlo_m : t₀ ≤ (m : ℝ) / ((2 ^ n : ℕ) : ℝ) :=
        h1_lo.trans (by gcongr; exact_mod_cast (by omega : i₁Lo ≤ m))
      have hhi_m : (m : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ t₁ := by
        have hdiv :
            (m : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ (i₃Hi : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
          gcongr; exact_mod_cast (by omega : m ≤ i₃Hi)
        exact hdiv.trans h3_hi
      exact ⟨by simpa using hlo_m, by simpa using hhi_m⟩
    have hd_ge : d₀ ≤ -s * (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) := by
      have hs' := hsep (dyadicQ n m) hqm; linarith
    have hP_pos (z : Fin (2 ^ n) → ℝ) :
        0 ≤ dyadicP β ζθ n h m z *
          deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) :=
      mul_nonneg (zero_le_one.trans (dyadicP_bounds hβ ζθ n h hm_lt.le z).1)
        ((parisiStepReg_dyadicF ζθ β n (m + 1)).deriv2_pos _).le
    exact ⟨hd_ge, mul_nonneg (mul_nonneg (hd₀.le.trans hd_ge) (dyadicV_nonneg hβ hm_lt))
      (integral_nonneg hP_pos)⟩
  have hsub_ico : Finset.Ico i₂Lo i₂Hi ⊆ Finset.Ico (j₁ + 1) (j₃ + 1) := by
    intro m hm; have hmm := Finset.mem_Ico.mp hm; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hdrop : ∑ m ∈ Finset.Ico i₂Lo i₂Hi,
        (-s * (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m))) * dyadicV β n m *
          ∫ z, dyadicP β ζθ n h m z *
            deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) ∂μ ≤
      (-s) * ((∫ z, dyadicG β ζ₀ ζ₁ ζθ n h (j₁ + 1) z ∂μ) -
        (∫ z, dyadicG β ζ₀ ζ₁ ζθ n h (j₃ + 1) z ∂μ)) := by
    rw [hA_diff]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun m hm _ ↦ (hterm_nn m hm).2
  have hmid_lb (m : ℕ) (hm : m ∈ Finset.Ico i₂Lo i₂Hi) :
      d₀ * (1 / 2 * cHess) * dyadicV β n m ≤
        (-s * (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m))) * dyadicV β n m *
          ∫ z, dyadicP β ζθ n h m z *
            deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) ∂μ := by
    have hmm := Finset.mem_Ico.mp hm
    have hm_lt : m < 2 ^ n := by omega
    have hreg := parisiStepReg_dyadicF ζθ β n (m + 1)
    have hpt_hess (z : Fin (2 ^ n) → ℝ) :
        (1 - (dyadicXH β ζθ ζθ n h m z) ^ 2 / R₀ ^ 2) * cHess ≤
          dyadicP β ζθ n h m z *
            deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) := by
      have hP1 := (dyadicP_bounds hβ ζθ n h hm_lt.le z).1
      have hd2_pos : 0 < deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) :=
        hreg.deriv2_pos _
      have hd2_lb : parisiHessianLower β (dyadicXH β ζθ ζθ n h m z) ≤
          deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) :=
        parisiDyadicBackward_deriv2_lb hβ ζθ n (2 ^ n - (m + 1)) (by omega) _
      by_cases hx : |dyadicXH β ζθ ζθ n h m z| ≤ R₀
      · have hc_le := (parisiHessianLower_antitoneOn_abs β hx).trans hd2_lb
        rw [← hcHess_eq] at hc_le
        have hfac : (1 - (dyadicXH β ζθ ζθ n h m z) ^ 2 / R₀ ^ 2) * cHess ≤ cHess :=
          mul_le_of_le_one_left hcHess_pos.le
            (by linarith [show 0 ≤ (dyadicXH β ζθ ζθ n h m z) ^ 2 / R₀ ^ 2 by positivity])
        calc (1 - (dyadicXH β ζθ ζθ n h m z) ^ 2 / R₀ ^ 2) * cHess
            ≤ cHess := hfac
          _ ≤ 1 * deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) := by linarith
          _ ≤ dyadicP β ζθ n h m z *
                deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) :=
              mul_le_mul_of_nonneg_right hP1 hd2_pos.le
      · have hx_gt : R₀ < |dyadicXH β ζθ ζθ n h m z| := not_le.mp hx
        have hsq_R : R₀ ^ 2 < (dyadicXH β ζθ ζθ n h m z) ^ 2 := by
          simpa only [sq_abs] using pow_lt_pow_left₀ hx_gt hR₀_pos.le two_ne_zero
        have hratio : 1 < (dyadicXH β ζθ ζθ n h m z) ^ 2 / R₀ ^ 2 := by
          rw [one_lt_div (sq_pos_of_ne_zero hR₀_pos.ne')]; exact hsq_R
        have hneg : (1 - (dyadicXH β ζθ ζθ n h m z) ^ 2 / R₀ ^ 2) * cHess ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) hcHess_pos.le
        exact hneg.trans (mul_nonneg (zero_le_one.trans hP1) hd2_pos.le)
    have hint_lhs : Integrable
        (fun z ↦ (1 - (dyadicXH β ζθ ζθ n h m z) ^ 2 / R₀ ^ 2) * cHess) μ :=
      ((integrable_const (1 : ℝ)).sub
        ((integrable_dyadicXH_sq hβ ζθ ζθ n h hm_lt.le).div_const _)) |>.mul_const _
    have hint_rhs : Integrable (fun z ↦ dyadicP β ζθ n h m z *
        deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z)) μ := by
      refine (integrable_const (Real.exp (pSpinCovDeriv β 1))).mono'
        ((continuous_dyadicP β ζθ n h m).mul
          (hreg.continuous_deriv2.comp
            (continuous_dyadicXH β ζθ ζθ n h m))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      have hP := dyadicP_bounds hβ ζθ n h hm_lt.le z
      have hd2_pos : 0 < deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) :=
        hreg.deriv2_pos _
      have hd2_le1 : deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) ≤ 1 :=
        hreg.deriv2_le_one le_rfl _
      have hd2 : |deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z)| ≤ 1 :=
        abs_le.mpr ⟨by linarith, hd2_le1⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (zero_lt_one.trans_le hP.1)]
      exact (mul_le_mul hP.2 hd2 (abs_nonneg _) (Real.exp_pos _).le).trans_eq (mul_one _)
    have hint_mono := integral_mono hint_lhs hint_rhs hpt_hess
    rw [integral_mul_const, integral_sub (integrable_const _)
        ((integrable_dyadicXH_sq hβ ζθ ζθ n h hm_lt.le).div_const _),
      integral_const, probReal_univ, one_smul, integral_div] at hint_mono
    have hX_sq := integral_dyadicXH_sq_le hβ ζθ ζθ n h hm_lt.le
    have hhalf : 1 / 2 ≤ 1 - (∫ z, (dyadicXH β ζθ ζθ n h m z) ^ 2 ∂μ) / R₀ ^ 2 := by
      have h1 : (∫ z, (dyadicXH β ζθ ζθ n h m z) ^ 2 ∂μ) / R₀ ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (sq_pos_of_ne_zero hR₀_pos.ne'), hR₀_sq]
        linarith
      linarith
    have hint_ge : 1 / 2 * cHess ≤ ∫ z, dyadicP β ζθ n h m z *
        deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) ∂μ :=
      (mul_le_mul_of_nonneg_right hhalf hcHess_pos.le).trans hint_mono
    have hd_ge := (hterm_nn m (hsub_ico hm)).1
    have hv := dyadicV_nonneg hβ hm_lt
    calc d₀ * (1 / 2 * cHess) * dyadicV β n m
        = d₀ * dyadicV β n m * (1 / 2 * cHess) := by ring
      _ ≤ (-s * (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m))) *
            dyadicV β n m *
            ∫ z, dyadicP β ζθ n h m z *
              deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) ∂μ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hd_ge hv) hint_ge
            (by positivity) (mul_nonneg (hd₀.le.trans hd_ge) hv)
  calc (d₀ / 2 * cHess) * cJ
      ≤ (d₀ / 2 * cHess) * ∑ k ∈ Finset.Ico i₂Lo i₂Hi, dyadicV β n k :=
        mul_le_mul_of_nonneg_left hV2_lb (by positivity)
    _ = ∑ m ∈ Finset.Ico i₂Lo i₂Hi, d₀ * (1 / 2 * cHess) * dyadicV β n m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    _ ≤ ∑ m ∈ Finset.Ico i₂Lo i₂Hi,
          (-s * (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m))) * dyadicV β n m *
            ∫ z, dyadicP β ζθ n h m z *
              deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) ∂μ :=
        Finset.sum_le_sum hmid_lb
    _ ≤ (-s) * ((∫ z, dyadicG β ζ₀ ζ₁ ζθ n h (j₁ + 1) z ∂μ) -
          (∫ z, dyadicG β ζ₀ ζ₁ ζθ n h (j₃ + 1) z ∂μ)) := hdrop

private lemma integral_dyadicY_sq_uniform_lb {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (hpos : 0 < pSpinCovSeries β 1) {ζ₀ ζ₁ : ParisiMeasure} (hne : ζ₀ ≠ ζ₁)
    {a b : ℝ≥0∞} (hab : a + b = 1) (h : ℝ) :
    ∃ cY : ℝ, ∃ N₁ : ℕ, 0 < cY ∧ ∀ n ≥ N₁,
      cY ≤ ∫ z : Fin (2 ^ n) → ℝ,
        (dyadicXH β ζ₀ (ProbabilityMeasure.convexComb hab ζ₀ ζ₁) n h (2 ^ n) z -
          dyadicXH β ζ₁ (ProbabilityMeasure.convexComb hab ζ₀ ζ₁) n h (2 ^ n) z) ^ 2
        ∂(Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1) := by
  let ζθ := ProbabilityMeasure.convexComb hab ζ₀ ζ₁
  obtain ⟨t₀, t₁, d₀, s, ht₀, ht₀₁, ht₁, hd₀, hs, hcov_pos, hsep⟩ :=
    exists_cdf_separation_of_ne hβ hpos hne
  let L : ℝ := (t₁ - t₀) / 3
  have hL : 0 < L := by dsimp only [L]; linarith
  let a₁ : ℝ := t₀ + L
  let a₂ : ℝ := t₀ + 2 * L
  have ha₁_eq : a₁ - t₀ = L := by dsimp only [a₁]; ring
  have ha₂_eq : a₂ - a₁ = L := by dsimp only [a₁, a₂]; ring
  have ht₁_eq : t₁ - a₂ = L := by dsimp only [a₂, L]; ring
  let CX : ℝ := 2 * (|h| + pSpinCovDeriv β 1) ^ 2 + 2 * pSpinCovDeriv β 1
  have hCX_nn : 0 ≤ CX := by dsimp only [CX]; positivity [pSpinCovDeriv_one_nonneg β]
  let R₀ : ℝ := Real.sqrt (2 * CX + 1)
  have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr (by linarith)
  have hR₀_sq : R₀ ^ 2 = 2 * CX + 1 := Real.sq_sqrt (by linarith)
  let cHess : ℝ := parisiHessianLower β R₀
  have hcHess_pos : 0 < cHess := parisiHessianLower_pos β R₀
  let cJ : ℝ := pSpinCovSecondDeriv β (t₀ / 2) * (L / 2)
  have hcJ_pos : 0 < cJ := mul_pos hcov_pos (by linarith)
  let cMid : ℝ := (d₀ / 2 * cHess) * cJ
  have hcMid_pos : 0 < cMid := mul_pos (mul_pos (half_pos hd₀) hcHess_pos) hcJ_pos
  let cY : ℝ := Real.exp (-2 * pSpinCovDeriv β 1) * cJ * (cMid / 2) ^ 2
  have hcY_pos : 0 < cY := by dsimp only [cY]; positivity
  obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt (4 / L) one_lt_two
  refine ⟨cY, N₁, hcY_pos, fun n hn ↦ ?_⟩
  let μ := Measure.pi (fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1)
  let M : ℕ := 2 ^ n
  have hM_pos : (0 : ℝ) < M := by dsimp only [M]; positivity
  have hδM : (1 : ℝ) / M < L / 4 := by
    have hpow : 4 / L < (2 : ℝ) ^ n :=
      hN₁.trans_le (pow_le_pow_right₀ (by norm_num) hn)
    rw [div_lt_div_iff₀ hM_pos (by norm_num)]
    have hmul := (div_lt_iff₀ hL).mp hpow
    dsimp only [M]; push_cast; linarith
  let i₁Lo : ℕ := Nat.ceil (t₀ * M)
  let i₁Hi : ℕ := Nat.floor (a₁ * M)
  let i₂Lo : ℕ := Nat.ceil (a₁ * M)
  let i₂Hi : ℕ := Nat.floor (a₂ * M)
  let i₃Lo : ℕ := Nat.ceil (a₂ * M)
  let i₃Hi : ℕ := Nat.floor (t₁ * M)
  have hIco_bounds (x y : ℝ) (hx0 : t₀ ≤ x) (hy1 : y ≤ t₁) (hxy : y - x = L) :
      t₀ ≤ (Nat.ceil (x * M) : ℝ) / M ∧
      (Nat.floor (y * M) : ℝ) / M ≤ t₁ ∧
      Nat.ceil (x * M) < Nat.floor (y * M) ∧
      Nat.floor (y * M) ≤ M ∧
      L / 2 ≤ ((Nat.floor (y * M) : ℝ) - (Nat.ceil (x * M) : ℝ)) / M := by
    have hx_pos : 0 < x := ht₀.trans_le hx0
    have hy_pos : 0 < y := by linarith
    have hy_lt1 : y < 1 := hy1.trans_lt ht₁
    have hceil_ge : x * M ≤ (Nat.ceil (x * M) : ℝ) := Nat.le_ceil _
    have hceil_lt : (Nat.ceil (x * M) : ℝ) < x * M + 1 := Nat.ceil_lt_add_one (by positivity)
    have hfloor_le : (Nat.floor (y * M) : ℝ) ≤ y * M := Nat.floor_le (by positivity)
    have hfloor_gt : y * M - 1 < (Nat.floor (y * M) : ℝ) := Nat.sub_one_lt_floor _
    have hlo : t₀ ≤ (Nat.ceil (x * M) : ℝ) / M := by
      rw [le_div_iff₀ hM_pos]; nlinarith
    have hhi : (Nat.floor (y * M) : ℝ) / M ≤ t₁ := by
      rw [div_le_iff₀ hM_pos]; nlinarith
    have hM_le : Nat.floor (y * M) ≤ M := by
      exact_mod_cast (show (Nat.floor (y * M) : ℝ) ≤ (M : ℝ) by nlinarith)
    have hlen : L / 2 ≤ ((Nat.floor (y * M) : ℝ) - (Nat.ceil (x * M) : ℝ)) / M := by
      have hnum : L / 2 * M < (Nat.floor (y * M) : ℝ) - (Nat.ceil (x * M) : ℝ) := by
        have h1 : 2 < L / 2 * M := by
          have := (div_lt_div_iff₀ hM_pos (by norm_num)).mp hδM
          linarith
        nlinarith
      rw [le_div_iff₀ hM_pos]; exact hnum.le
    have hlt_nat : Nat.ceil (x * M) < Nat.floor (y * M) := by
      have hpos_diff : (0 : ℝ) < (Nat.floor (y * M) : ℝ) - (Nat.ceil (x * M) : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hlen hM_pos.le
        rw [div_mul_cancel₀ _ hM_pos.ne'] at h1
        have hpos_rhs : 0 < L / 2 * M := by positivity
        linarith
      exact_mod_cast sub_pos.mp hpos_diff
    exact ⟨hlo, hhi, hlt_nat, hM_le, hlen⟩
  obtain ⟨h1_lo, h1_hi, h1_lt, h1_M, h1_len⟩ :=
    hIco_bounds t₀ a₁ le_rfl (by dsimp only [a₁, L]; linarith) ha₁_eq
  obtain ⟨h2_lo, h2_hi, h2_lt, h2_M, h2_len⟩ :=
    hIco_bounds a₁ a₂ (by dsimp only [a₁]; linarith)
      (by dsimp only [a₂, L]; linarith) ha₂_eq
  obtain ⟨h3_lo, h3_hi, h3_lt, h3_M, h3_len⟩ :=
    hIco_bounds a₂ t₁ (by dsimp only [a₂]; linarith) le_rfl ht₁_eq
  have h12 : i₁Hi ≤ i₂Lo := by
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ a₁ * M)).trans (Nat.le_ceil (a₁ * M))
  have h23 : i₂Hi ≤ i₃Lo := by
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ a₂ * M)).trans (Nat.le_ceil (a₂ * M))
  have hV_lb (lo hi : ℕ) (hlo : t₀ ≤ (lo : ℝ) / M) (hhi : (hi : ℝ) / M ≤ t₁)
      (hlohi : lo ≤ hi) (hlen : L / 2 ≤ ((hi : ℝ) - (lo : ℝ)) / M) :
      cJ ≤ ∑ k ∈ Finset.Ico lo hi, dyadicV β n k := by
    dsimp only [M] at hlo hhi hlen
    push_cast at hlo hhi hlen
    rw [dyadicV_sum_Ico β n hlohi]
    have hca : t₀ / 2 ≤ dyadicQ n lo := by rw [dyadicQ_def]; linarith
    have hab_q : dyadicQ n lo ≤ dyadicQ n hi := by
      rw [dyadicQ_def, dyadicQ_def]; gcongr
    have hb_q : dyadicQ n hi ≤ 1 := by
      rw [dyadicQ_def]; exact hhi.trans ht₁.le
    have hsub := pSpinCovDeriv_sub_ge_mul hβ (by linarith) hca hab_q hb_q
    have hdiff : L / 2 ≤ dyadicQ n hi - dyadicQ n lo := by
      rw [dyadicQ_def, dyadicQ_def]; rwa [← sub_div]
    calc cJ = pSpinCovSecondDeriv β (t₀ / 2) * (L / 2) := rfl
      _ ≤ pSpinCovSecondDeriv β (t₀ / 2) * (dyadicQ n hi - dyadicQ n lo) :=
          mul_le_mul_of_nonneg_left hdiff hcov_pos.le
      _ ≤ pSpinCovDeriv β (dyadicQ n hi) - pSpinCovDeriv β (dyadicQ n lo) := hsub
  have hV1_lb : cJ ≤ ∑ k ∈ Finset.Ico i₁Lo i₁Hi, dyadicV β n k :=
    hV_lb i₁Lo i₁Hi h1_lo h1_hi h1_lt.le h1_len
  have hV2_lb : cJ ≤ ∑ k ∈ Finset.Ico i₂Lo i₂Hi, dyadicV β n k :=
    hV_lb i₂Lo i₂Hi h2_lo h2_hi h2_lt.le h2_len
  have hV3_lb : cJ ≤ ∑ k ∈ Finset.Ico i₃Lo i₃Hi, dyadicV β n k :=
    hV_lb i₃Lo i₃Hi h3_lo h3_hi h3_lt.le h3_len
  let A : ℕ → ℝ := fun k ↦ ∫ z, dyadicG β ζ₀ ζ₁ ζθ n h k z ∂μ
  have hgap_A {j₁ j₃ : ℕ} (hj₁ : j₁ ∈ Finset.Ico i₁Lo i₁Hi)
      (hj₃ : j₃ ∈ Finset.Ico i₃Lo i₃Hi) :
      cMid ≤ (-s) * (A (j₁ + 1) - A (j₃ + 1)) :=
    dyadic_ico_A_gap hβ ζ₀ ζ₁ ζθ n h t₀ t₁ d₀ s R₀ cHess cJ ht₀ ht₁ hd₀
      hR₀_pos hcHess_pos hR₀_sq rfl hsep h1_lo h3_hi h2_M h3_M h12 h2_lt.le h23
      hV2_lb hj₁ hj₃
  let J₁ : Finset (Fin (2 ^ n)) := Finset.univ.filter fun j ↦ j.1 ∈ Finset.Ico i₁Lo i₁Hi
  let J₃ : Finset (Fin (2 ^ n)) := Finset.univ.filter fun j ↦ j.1 ∈ Finset.Ico i₃Lo i₃Hi
  have hsum_J {lo hi : ℕ} (hhi : hi ≤ 2 ^ n) (f : ℕ → ℝ) :
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (2 ^ n) ↦ j.1 ∈ Finset.Ico lo hi), f j.1 =
        ∑ k ∈ Finset.Ico lo hi, f k := by
    refine Finset.sum_nbij' (fun j ↦ j.1)
      (fun k ↦ if hk : k < 2 ^ n then ⟨k, hk⟩ else ⟨0, pow_pos two_pos n⟩)
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      (fun k hk ↦ by
        have hklt : k < 2 ^ n := (Finset.mem_Ico.mp hk).2.trans_le hhi
        simp [hklt, (Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2])
      (fun j hj ↦ by simp [Fin.eta])
      (fun k hk ↦ by
        have hklt : k < 2 ^ n := (Finset.mem_Ico.mp hk).2.trans_le hhi
        simp [hklt])
      (fun _ _ ↦ rfl)
  let V₁ : ℝ := ∑ j ∈ J₁, dyadicV β n j.1
  let V₃ : ℝ := ∑ j ∈ J₃, dyadicV β n j.1
  have hV₁_ge : cJ ≤ V₁ := by
    dsimp only [V₁, J₁]; rw [hsum_J h1_M]; exact hV1_lb
  have hV₃_ge : cJ ≤ V₃ := by
    dsimp only [V₃, J₃]; rw [hsum_J h3_M]; exact hV3_lb
  have hV₁_pos : 0 < V₁ := hcJ_pos.trans_le hV₁_ge
  have hV₃_pos : 0 < V₃ := hcJ_pos.trans_le hV₃_ge
  let S₁ : ℝ := ∑ j ∈ J₁, dyadicV β n j.1 * (-s * A (j.1 + 1))
  let S₃ : ℝ := ∑ j ∈ J₃, dyadicV β n j.1 * (-s * A (j.1 + 1))
  have hS_gap : V₁ * V₃ * cMid ≤ V₃ * S₁ - V₁ * S₃ :=
    sum_weighted_gap J₁ J₃ (fun j ↦ dyadicV β n j.1) (fun j ↦ -s * A (j.1 + 1)) cMid
      (fun j ↦ dyadicV_nonneg hβ j.2) fun j₁ hj₁ j₃ hj₃ ↦ by
        have hg := hgap_A (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₃).2
        linarith
  have hdiv_gap : cMid ≤ S₁ / V₁ - S₃ / V₃ := by
    have h1 : V₁ * V₃ * cMid ≤ V₁ * V₃ * (S₁ / V₁ - S₃ / V₃) := by
      have heq : V₁ * V₃ * (S₁ / V₁ - S₃ / V₃) = V₃ * S₁ - V₁ * S₃ := by
        field_simp [hV₁_pos.ne', hV₃_pos.ne']
      linarith
    exact le_of_mul_le_mul_left h1 (mul_pos hV₁_pos hV₃_pos)
  have hdisj : cMid / 2 ≤ |S₁ / V₁| ∨ cMid / 2 ≤ |S₃ / V₃| := by
    by_contra hnot
    push Not at hnot
    have htri : S₁ / V₁ - S₃ / V₃ ≤ |S₁ / V₁| + |S₃ / V₃| := by
      calc S₁ / V₁ - S₃ / V₃ ≤ |S₁ / V₁ - S₃ / V₃| := le_abs_self _
        _ ≤ |S₁ / V₁| + |S₃ / V₃| := abs_sub _ _
    linarith
  rcases hdisj with h1 | h3
  · exact dyadic_finset_Y_sq_lb hβ ζ₀ ζ₁ hab n h s cJ cMid hs hcJ_pos hcMid_pos
      J₁ V₁ S₁ hV₁_ge rfl rfl h1
  · exact dyadic_finset_Y_sq_lb hβ ζ₀ ζ₁ hab n h s cJ cMid hs hcJ_pos hcMid_pos
      J₃ V₃ S₃ hV₃_ge rfl rfl h3

end MalliavinVarianceLowerBound

section StrictConvexityTheorem

/-- **Strict Convexity of the Parisi Functional** (Auffinger–Chen 2015, Thm. 2):
whenever `0 < pSpinCovSeries β 1`, `parisiFunctional β h` is strictly convex. -/
theorem strictlyConvex_parisiFunctional {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (hpos : 0 < pSpinCovSeries β 1) (h : ℝ) :
    IsStrictlyConvexParisiFunctional (parisiFunctional β h) := by
  intro ζ₀ ζ₁ hne a b hab ha0 hb0
  let θ : ℝ := b.toReal
  let ζθ : ParisiMeasure := ProbabilityMeasure.convexComb hab ζ₀ ζ₁
  have haTop : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hbTop : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  have hθ_pos : 0 < θ := ENNReal.toReal_pos hb0 hbTop
  have ha_eq : a.toReal = 1 - θ := by
    have hsum : a.toReal + b.toReal = 1 := by
      rw [← ENNReal.toReal_add haTop hbTop, hab, ENNReal.toReal_one]
    linarith
  have h1θ_pos : 0 < 1 - θ := by
    rw [← ha_eq]; exact ENNReal.toReal_pos ha0 haTop
  obtain ⟨cY, N₁, hcY_pos, hY_lb⟩ := integral_dyadicY_sq_uniform_lb hβ hpos hne hab h
  let B : ℝ := pSpinCovDeriv β 1
  have hB_nn : 0 ≤ B := pSpinCovDeriv_one_nonneg β
  let CX : ℝ := 2 * (|h| + B) ^ 2 + 2 * B
  have hCX_nn : 0 ≤ CX := by dsimp only [CX]; positivity
  let R : ℝ := Real.sqrt (2 * B ^ 2 * CX / cY + 1)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 2 * B ^ 2 * CX / cY + 1 := Real.sq_sqrt (by positivity)
  let cTerm : ℝ := (1 / 2 : ℝ) * θ * (1 - θ) / (Real.cosh (R + B)) ^ 2
  have hcTerm_pos : 0 < cTerm := by dsimp only [cTerm]; positivity
  let cGap : ℝ := cTerm * (cY / 2)
  have hcGap_pos : 0 < cGap := mul_pos hcTerm_pos (half_pos hcY_pos)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * pSpinCovSecondDeriv β 1 + 1)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt
    (2 * (parisiCMUpperConst + 1) * pSpinCovSecondDeriv β 1 * B / (cGap / 2) + 1)
  let N₀ : ℕ := max N₁ (max N₂ N₃)
  have hgap_dyn (n : ℕ) (hn : N₀ ≤ n) :
      cGap / 2 ≤ (1 - θ) * parisiDyadicInit β ζ₀ n h +
        θ * parisiDyadicInit β ζ₁ n h - parisiDyadicInit β ζθ n h := by
    let μ := Measure.pi (fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1)
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
    have hn2 : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hn3 : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hv_le (k : ℕ) (hk : k < 2 ^ n) :
        dyadicV β n k ≤ pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ n := by
      rw [dyadicV_def]; simp only [dyadicQ_def]
      have hq0 : 0 ≤ (k : ℝ) / (2 : ℝ) ^ n := by positivity
      have hq_le : (k : ℝ) / (2 : ℝ) ^ n ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
        gcongr; exact_mod_cast Nat.le_succ k
      have hq1 : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_of_lt hk
      have hsub := pSpinCovDeriv_sub_le_mul hβ hq0 hq_le hq1
      have hdiff : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - (k : ℝ) / (2 : ℝ) ^ n =
          1 / (2 : ℝ) ^ n := by
        push_cast; ring
      rw [hdiff] at hsub; exact hsub.trans_eq (by ring)
    have h2n_ge (m : ℕ) (hm : m ≤ n) : (m : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).le.trans
        (Nat.pow_le_pow_right (by norm_num) hm)
    have hv_bd (k : ℕ) (hk : k < 2 ^ n) : dyadicV β n k ≤ 1 / 4 := by
      have h1 : (N₂ : ℝ) ≤ (2 : ℝ) ^ n := h2n_ge N₂ hn2
      have h2 : 4 * pSpinCovSecondDeriv β 1 ≤ (2 : ℝ) ^ n := by linarith
      calc dyadicV β n k ≤ pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ n := hv_le k hk
        _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hcm_le : parisiCMUpperConst * ∑ k ∈ Finset.range (2 ^ n), (dyadicV β n k) ^ 2 ≤
        cGap / 2 := by
      have hsq (k : ℕ) (hk : k ∈ Finset.range (2 ^ n)) :
          (dyadicV β n k) ^ 2 ≤ (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ n) * dyadicV β n k := by
        have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hv_le k hk_lt) (dyadicV_nonneg hβ hk_lt)
      have hsum_sq : ∑ k ∈ Finset.range (2 ^ n), (dyadicV β n k) ^ 2 ≤
          pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ n * B := by
        calc ∑ k ∈ Finset.range (2 ^ n), (dyadicV β n k) ^ 2
            ≤ ∑ k ∈ Finset.range (2 ^ n),
                (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ n) * dyadicV β n k := Finset.sum_le_sum hsq
          _ = (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ n) *
                ∑ k ∈ Finset.range (2 ^ n), dyadicV β n k := by rw [← Finset.mul_sum]
          _ = (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ n) * B := by
                rw [dyadicV_sum_range]; simp [B, dyadicQ_def]
      have hcm_nn : 0 ≤ parisiCMUpperConst := by
        rw [parisiCMUpperConst_def]
        exact mul_nonneg (by positivity) (integral_nonneg fun z ↦ by positivity)
      have h1 : (N₃ : ℝ) ≤ (2 : ℝ) ^ n := h2n_ge N₃ hn3
      have h2 : 2 * (parisiCMUpperConst + 1) * pSpinCovSecondDeriv β 1 * B / (cGap / 2) ≤
          (2 : ℝ) ^ n := by linarith
      have h3 : 2 * parisiCMUpperConst * pSpinCovSecondDeriv β 1 * B / (cGap / 2) ≤
          (2 : ℝ) ^ n := by
        have hp_nn : 0 ≤ pSpinCovSecondDeriv β 1 := pSpinCovSecondDeriv_nonneg zero_le_one
        have hdiv : 2 * parisiCMUpperConst * pSpinCovSecondDeriv β 1 * B / (cGap / 2) ≤
            2 * (parisiCMUpperConst + 1) * pSpinCovSecondDeriv β 1 * B / (cGap / 2) := by
          gcongr; linarith
        exact hdiv.trans h2
      have h4 : parisiCMUpperConst * (pSpinCovSecondDeriv β 1 * B) ≤
          (cGap / 2) * ((2 : ℝ) ^ n / 2) := by
        rw [div_le_iff₀ (by positivity)] at h3
        linarith
      calc parisiCMUpperConst * ∑ k ∈ Finset.range (2 ^ n), (dyadicV β n k) ^ 2
          ≤ parisiCMUpperConst * (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ n * B) :=
              mul_le_mul_of_nonneg_left hsum_sq hcm_nn
        _ = (parisiCMUpperConst * (pSpinCovSecondDeriv β 1 * B)) / (2 : ℝ) ^ n := by ring
        _ ≤ ((cGap / 2) * ((2 : ℝ) ^ n / 2)) / (2 : ℝ) ^ n := by gcongr
        _ = cGap / 4 := by
              field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]; ring
        _ ≤ cGap / 2 := by linarith
    have hpt (z : Fin (2 ^ n) → ℝ) :
        cTerm * ((dyadicXH β ζ₀ ζθ n h (2 ^ n) z - dyadicXH β ζ₁ ζθ n h (2 ^ n) z) ^ 2 -
            B ^ 2 * (dyadicXH β ζθ ζθ n h (2 ^ n) z) ^ 2 / R ^ 2) ≤
          (1 - θ) * parisiTerminal (dyadicXH β ζ₀ ζθ n h (2 ^ n) z) +
            θ * parisiTerminal (dyadicXH β ζ₁ ζθ n h (2 ^ n) z) -
            parisiTerminal (dyadicXH β ζθ ζθ n h (2 ^ n) z) :=
      convex_gap_terminal_pointwise hθ_pos.le (by linarith) hR_pos B
        (abs_dyadicY_le hβ ζ₀ ζ₁ ζθ n h z) _ (dyadicXH_convexComb hab n h (2 ^ n) z).symm
    have hiY2 : Integrable (fun z : Fin (2 ^ n) → ℝ ↦
        (dyadicXH β ζ₀ ζθ n h (2 ^ n) z - dyadicXH β ζ₁ ζθ n h (2 ^ n) z) ^ 2) μ := by
      refine (integrable_const (B ^ 2)).mono'
        (((continuous_dyadicXH β ζ₀ ζθ n h (2 ^ n)).sub
          (continuous_dyadicXH β ζ₁ ζθ n h (2 ^ n))).pow 2).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (abs_dyadicY_le hβ ζ₀ ζ₁ ζθ n h z) 2
    have hiX2 : Integrable (fun z : Fin (2 ^ n) → ℝ ↦
        (dyadicXH β ζθ ζθ n h (2 ^ n) z) ^ 2) μ :=
      integrable_dyadicXH_sq hβ ζθ ζθ n h le_rfl
    have hiT (ζ : ParisiMeasure) : Integrable (fun z : Fin (2 ^ n) → ℝ ↦
        parisiTerminal (dyadicXH β ζ ζθ n h (2 ^ n) z)) μ := by
      have h1 := integrable_dyadicF_comp_XH (k := 2 ^ n) (m := 2 ^ n) hβ ζ ζθ n h le_rfl
      rwa [dyadicF_top] at h1
    have hint_mono := integral_mono
      ((hiY2.sub ((hiX2.const_mul (B ^ 2)).div_const (R ^ 2))).const_mul cTerm)
      (((hiT ζ₀).const_mul (1 - θ)).add ((hiT ζ₁).const_mul θ) |>.sub (hiT ζθ)) hpt
    have hsub_l : ∫ z, cTerm *
          ((dyadicXH β ζ₀ ζθ n h (2 ^ n) z - dyadicXH β ζ₁ ζθ n h (2 ^ n) z) ^ 2 -
            B ^ 2 * (dyadicXH β ζθ ζθ n h (2 ^ n) z) ^ 2 / R ^ 2) ∂μ =
        cTerm * ((∫ z, (dyadicXH β ζ₀ ζθ n h (2 ^ n) z -
            dyadicXH β ζ₁ ζθ n h (2 ^ n) z) ^ 2 ∂μ) -
          B ^ 2 * (∫ z, (dyadicXH β ζθ ζθ n h (2 ^ n) z) ^ 2 ∂μ) / R ^ 2) := by
      rw [integral_const_mul]
      have h1 := integral_sub hiY2 ((hiX2.const_mul (B ^ 2)).div_const (R ^ 2))
      rw [h1, integral_div, integral_const_mul]
    have hY_ge : cY ≤ ∫ z, (dyadicXH β ζ₀ ζθ n h (2 ^ n) z -
        dyadicXH β ζ₁ ζθ n h (2 ^ n) z) ^ 2 ∂μ := hY_lb n hn1
    have hX_le :
        B ^ 2 * (∫ z, (dyadicXH β ζθ ζθ n h (2 ^ n) z) ^ 2 ∂μ) / R ^ 2 ≤ cY / 2 := by
      have hX := integral_dyadicXH_sq_le hβ ζθ ζθ n h (k := 2 ^ n) le_rfl
      have h1 : B ^ 2 * (∫ z, (dyadicXH β ζθ ζθ n h (2 ^ n) z) ^ 2 ∂μ) / R ^ 2 ≤
          B ^ 2 * CX / R ^ 2 := by
        gcongr
      have h2 : B ^ 2 * CX / R ^ 2 ≤ cY / 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_ne_zero hR_pos.ne') (by norm_num), hR_sq]
        have heq : cY * (2 * B ^ 2 * CX / cY + 1) = 2 * B ^ 2 * CX + cY := by
          field_simp [hcY_pos.ne']
        linarith
      exact h1.trans h2
    have hgap_int : cGap ≤ ∫ z,
        ((1 - θ) * parisiTerminal (dyadicXH β ζ₀ ζθ n h (2 ^ n) z) +
          θ * parisiTerminal (dyadicXH β ζ₁ ζθ n h (2 ^ n) z) -
          parisiTerminal (dyadicXH β ζθ ζθ n h (2 ^ n) z)) ∂μ := by
      have h1 : cGap ≤ cTerm * ((∫ z, (dyadicXH β ζ₀ ζθ n h (2 ^ n) z -
            dyadicXH β ζ₁ ζθ n h (2 ^ n) z) ^ 2 ∂μ) -
          B ^ 2 * (∫ z, (dyadicXH β ζθ ζθ n h (2 ^ n) z) ^ 2 ∂μ) / R ^ 2) := by
        dsimp only [cGap]
        exact mul_le_mul_of_nonneg_left (by linarith) hcTerm_pos.le
      rw [← hsub_l] at h1
      exact h1.trans hint_mono
    have hcm := cameronMartin_dyadic_gap_lb (ζ₀ := ζ₀) (ζ₁ := ζ₁) hβ hab n h hv_bd
    dsimp only at hcm
    linarith
  have hlim : Tendsto (fun n ↦ (1 - θ) * parisiDyadicInit β ζ₀ n h +
        θ * parisiDyadicInit β ζ₁ n h - parisiDyadicInit β ζθ n h) atTop
      (𝓝 ((1 - θ) * parisiInit β ζ₀ h + θ * parisiInit β ζ₁ h -
        parisiInit β ζθ h)) :=
    (((tendsto_parisiDyadicInit hβ ζ₀ h).const_mul (1 - θ)).add
      ((tendsto_parisiDyadicInit hβ ζ₁ h).const_mul θ)).sub
      (tendsto_parisiDyadicInit hβ ζθ h)
  have hinit_gap : cGap / 2 ≤
      (1 - θ) * parisiInit β ζ₀ h + θ * parisiInit β ζ₁ h - parisiInit β ζθ h :=
    ge_of_tendsto hlim (eventually_atTop.mpr ⟨N₀, hgap_dyn⟩)
  have hfunc_gap : cGap / 2 ≤
      (1 - θ) * parisiFunctional β h ζ₀ + θ * parisiFunctional β h ζ₁ -
        parisiFunctional β h ζθ := by
    have hred :=
      parisiFunctional_convex_gap_eq_parisiInit_gap (ζ₀ := ζ₀) (ζ₁ := ζ₁) hβ h hab
    dsimp only at hred
    linarith
  dsimp only [ζθ, θ] at hfunc_gap
  rw [← ha_eq] at hfunc_gap
  change parisiFunctional β h (ProbabilityMeasure.convexComb hab ζ₀ ζ₁) <
    a.toReal * parisiFunctional β h ζ₀ + b.toReal * parisiFunctional β h ζ₁
  linarith

end StrictConvexityTheorem

end ProbabilityTheory


