module

public import PaperLib.Dynamics.NilfactorGowers.AnisoGaussKernel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Holder
import Mathlib.Basic.ENNReal.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Cancellation Estimates for Anisotropic Gaussian Operators

This module establishes the spatial $L^1$ and $L^2$ cancellation bounds for `anisoGaussAvg` on
functions with zero integral on anisotropic dyadic boxes of scale $r \le k$:
- `lintegral_enorm_anisoGaussAvg_le_of_box_mean_zero` ($L^1$ cancellation on a single $r$-box);
- `lintegral_enorm_anisoGaussAvg_sq_le_of_box_mean_zero` ($L^2$ Schur-test cancellation).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace MeasureTheory.ContinuousPolyVar

section CancellationEstimates

/-- Positivity of the anisotropic dyadic scale `anisoScale j k = 2^{(j+1)k}`. -/
public theorem anisoScale_pos {d : ℕ} (j : Fin d) (k : ℕ) : 0 < anisoScale j k := by
  rw [anisoScale_def]; positivity

/-- 1D Gaussian MVT difference bound: if `|a - b| ≤ 1`, then
`|exp(-π a²) - exp(-π b²)| ≤ 6 e^(2π) |a - b| exp(-π b² / 2)`. -/
private lemma abs_exp_neg_pi_sq_sub_le {a b : ℝ} (hab : |a - b| ≤ 1) :
    |Real.exp (-Real.pi * a ^ 2) - Real.exp (-Real.pi * b ^ 2)| ≤
      6 * Real.exp (2 * Real.pi) * |a - b| * Real.exp (-Real.pi * b ^ 2 / 2) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-Real.pi * t ^ 2)
  let g' : ℝ → ℝ := fun t ↦ (-2 * Real.pi * t) * Real.exp (-Real.pi * t ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -Real.pi * u ^ 2) (-2 * Real.pi * t) t := by
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hmul := hsq.const_mul (-Real.pi)
      convert hmul using 1; ring
    simpa only [g, g', mul_comm] using h1.exp
  have hbound : ∀ t ∈ Set.uIcc b a, ‖g' t‖ ≤
      6 * Real.exp (2 * Real.pi) * Real.exp (-Real.pi * b ^ 2 / 2) := by
    intro t ht
    have htb : |t - b| ≤ 1 := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] at hab ⊢ <;> constructor <;> linarith
    have hsq : b ^ 2 / 2 - 2 ≤ 2 * t ^ 2 / 3 := by
      have h1 : (t - b) ^ 2 ≤ 1 := by
        rw [← sq_abs (t - b)]
        nlinarith [abs_nonneg (t - b), htb]
      nlinarith [sq_nonneg (4 * t - 3 * b), h1]
    have h1 : 2 * Real.pi * |t| * Real.exp (-Real.pi * t ^ 2 / 3) ≤ 6 := by
      have hquad : Real.pi * |t| ≤ 3 * (1 + Real.pi * t ^ 2 / 3) := by
        have hsq' : |t| ^ 2 = t ^ 2 := sq_abs t
        have hpi3 : Real.pi ≤ 4 := Real.pi_le_four
        have hpi0 : 0 < Real.pi := Real.pi_pos
        nlinarith [sq_nonneg (|t| - 1 / 2), hsq', hpi3, hpi0]
      have hexp : 1 + Real.pi * t ^ 2 / 3 ≤ Real.exp (Real.pi * t ^ 2 / 3) := by
        linarith [Real.add_one_le_exp (Real.pi * t ^ 2 / 3)]
      have hmul : 2 * Real.pi * |t| ≤ 6 * Real.exp (Real.pi * t ^ 2 / 3) := by linarith
      calc 2 * Real.pi * |t| * Real.exp (-Real.pi * t ^ 2 / 3)
          ≤ 6 * Real.exp (Real.pi * t ^ 2 / 3) * Real.exp (-Real.pi * t ^ 2 / 3) :=
            mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)
        _ = 6 := by
            rw [mul_assoc, ← Real.exp_add, show Real.pi * t ^ 2 / 3 + -Real.pi * t ^ 2 / 3 = 0
              by ring, Real.exp_zero, mul_one]
    have h2 : Real.exp (-2 * Real.pi * t ^ 2 / 3) ≤
        Real.exp (2 * Real.pi) * Real.exp (-Real.pi * b ^ 2 / 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith [hsq, hpi]
    have hexp_split : Real.exp (-Real.pi * t ^ 2) =
        Real.exp (-Real.pi * t ^ 2 / 3) * Real.exp (-2 * Real.pi * t ^ 2 / 3) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖g' t‖ = 2 * Real.pi * |t| * Real.exp (-Real.pi * t ^ 2) := by
            change ‖(-2 * Real.pi * t) * Real.exp (-Real.pi * t ^ 2)‖ = _
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
              abs_of_pos (Real.exp_pos _)]
      _ = (2 * Real.pi * |t| * Real.exp (-Real.pi * t ^ 2 / 3)) *
            Real.exp (-2 * Real.pi * t ^ 2 / 3) := by rw [hexp_split]; ring
      _ ≤ 6 * (Real.exp (2 * Real.pi) * Real.exp (-Real.pi * b ^ 2 / 2)) :=
            mul_le_mul h1 h2 (Real.exp_nonneg _) (by norm_num)
      _ = 6 * Real.exp (2 * Real.pi) * Real.exp (-Real.pi * b ^ 2 / 2) := by ring
  have hmvt : ‖g a - g b‖ ≤
      (6 * Real.exp (2 * Real.pi) * Real.exp (-Real.pi * b ^ 2 / 2)) * ‖a - b‖ := by
    rcases le_total b a with hba | hab'
    · have hconv : Convex ℝ (Set.Icc b a) := convex_Icc b a
      have hdiff : ∀ x ∈ Set.Icc b a, HasDerivWithinAt g (g' x) (Set.Icc b a) x :=
        fun x _ ↦ (hderiv x).hasDerivWithinAt
      have hbd : ∀ x ∈ Set.Icc b a, ‖g' x‖ ≤
          6 * Real.exp (2 * Real.pi) * Real.exp (-Real.pi * b ^ 2 / 2) :=
        fun x hx ↦ hbound x (by rwa [Set.uIcc_of_le hba])
      exact hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd
        (Set.left_mem_Icc.mpr hba) (Set.right_mem_Icc.mpr hba)
    · have hconv : Convex ℝ (Set.Icc a b) := convex_Icc a b
      have hdiff : ∀ x ∈ Set.Icc a b, HasDerivWithinAt g (g' x) (Set.Icc a b) x :=
        fun x _ ↦ (hderiv x).hasDerivWithinAt
      have hbd : ∀ x ∈ Set.Icc a b, ‖g' x‖ ≤
          6 * Real.exp (2 * Real.pi) * Real.exp (-Real.pi * b ^ 2 / 2) :=
        fun x hx ↦ hbound x (by rwa [Set.uIcc_of_ge hab'])
      have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd
        (Set.right_mem_Icc.mpr hab') (Set.left_mem_Icc.mpr hab')
      simpa only [norm_sub_rev] using h
  simpa only [g, Real.norm_eq_abs, mul_assoc, mul_comm |a - b|, mul_left_comm] using hmvt

/-- Telescoping bound on a product difference:
`|∏ α - ∏ β| ≤ (∑ j, |α j - β j| / M j) * ∏ M` when `|α j|, |β j| ≤ M j`. -/
private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (α β M : ι → ℝ)
    (hM : ∀ i ∈ s, 0 < M i) (hα : ∀ i ∈ s, |α i| ≤ M i) (hβ : ∀ i ∈ s, |β i| ≤ M i) :
    |∏ i ∈ s, α i - ∏ i ∈ s, β i| ≤
      (∑ i ∈ s, |α i - β i| / M i) * ∏ i ∈ s, M i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hMs : ∀ i ∈ s, 0 < M i := fun i hi ↦ hM i (Finset.mem_insert_of_mem hi)
    have hαs : ∀ i ∈ s, |α i| ≤ M i := fun i hi ↦ hα i (Finset.mem_insert_of_mem hi)
    have hβs : ∀ i ∈ s, |β i| ≤ M i := fun i hi ↦ hβ i (Finset.mem_insert_of_mem hi)
    have hMa : 0 < M a := hM a (Finset.mem_insert_self a s)
    have hαa : |α a| ≤ M a := hα a (Finset.mem_insert_self a s)
    have hprodβ : |∏ i ∈ s, β i| ≤ ∏ i ∈ s, M i := by
      rw [Finset.abs_prod]
      have haux : ∀ t : Finset ι, (∀ i ∈ t, |β i| ≤ M i) →
          ∏ i ∈ t, |β i| ≤ ∏ i ∈ t, M i := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | @insert c t hc iht =>
          rw [Finset.prod_insert hc, Finset.prod_insert hc]
          exact mul_le_mul (ht c (Finset.mem_insert_self c t))
            (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
            ((abs_nonneg _).trans (ht c (Finset.mem_insert_self c t)))
      exact haux s hβs
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.prod_insert ha]
    have hsplit : α a * ∏ i ∈ s, α i - β a * ∏ i ∈ s, β i =
        α a * (∏ i ∈ s, α i - ∏ i ∈ s, β i) + (α a - β a) * ∏ i ∈ s, β i := by ring
    rw [hsplit]
    calc |α a * (∏ i ∈ s, α i - ∏ i ∈ s, β i) + (α a - β a) * ∏ i ∈ s, β i|
        ≤ |α a| * |∏ i ∈ s, α i - ∏ i ∈ s, β i| + |α a - β a| * |∏ i ∈ s, β i| := by
          simpa only [abs_mul] using
            abs_add_le (α a * (∏ i ∈ s, α i - ∏ i ∈ s, β i)) ((α a - β a) * ∏ i ∈ s, β i)
      _ ≤ M a * ((∑ i ∈ s, |α i - β i| / M i) * ∏ i ∈ s, M i) +
            |α a - β a| * ∏ i ∈ s, M i :=
          add_le_add (mul_le_mul hαa (ih hMs hαs hβs) (abs_nonneg _) hMa.le)
            (mul_le_mul_of_nonneg_left hprodβ (abs_nonneg _))
      _ = (|α a - β a| / M a + ∑ i ∈ s, |α i - β i| / M i) * (M a * ∏ i ∈ s, M i) := by
          field_simp [hMa.ne']; ring

/-- Wide Gaussian envelope `W_k(z) = ∏_j 2^{-k(j+1)} exp(-π (z_j / 2^{k(j+1)})² / 2)`. -/
private noncomputable def wideGaussKernel (d k : ℕ) (z : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, (anisoScale j k)⁻¹ * Real.exp (-Real.pi * (z j / anisoScale j k) ^ 2 / 2)

private lemma wideGaussKernel_nonneg (d k : ℕ) (z : Fin d → ℝ) : 0 ≤ wideGaussKernel d k z :=
  Finset.prod_nonneg fun j _ ↦
    mul_nonneg (inv_nonneg.mpr (anisoScale_pos j k).le) (Real.exp_nonneg _)

private lemma continuous_wideGaussKernel (d k : ℕ) : Continuous (wideGaussKernel d k) := by
  unfold wideGaussKernel; fun_prop

private lemma integral_wideGaussKernel (d k : ℕ) :
    ∫ z : Fin d → ℝ, wideGaussKernel d k z = (Real.sqrt 2) ^ d := by
  unfold wideGaussKernel
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (j : Fin d) (t : ℝ) ↦
      (anisoScale j k)⁻¹ * Real.exp (-Real.pi * (t / anisoScale j k) ^ 2 / 2))]
  have h1d : ∀ j : Fin d,
      ∫ t : ℝ, (anisoScale j k)⁻¹ * Real.exp (-Real.pi * (t / anisoScale j k) ^ 2 / 2) =
        Real.sqrt 2 := fun j ↦ by
    have hs : 0 < anisoScale j k := anisoScale_pos j k
    have hrewrite : (fun t : ℝ ↦ Real.exp (-Real.pi * (t / anisoScale j k) ^ 2 / 2)) =
        fun t : ℝ ↦ (fun u : ℝ ↦ Real.exp (-(Real.pi / 2) * u ^ 2)) (t / anisoScale j k) := by
      ext t; congr 1; ring
    rw [integral_const_mul, hrewrite,
      Measure.integral_comp_div (fun u : ℝ ↦ Real.exp (-(Real.pi / 2) * u ^ 2)) (anisoScale j k),
      abs_of_pos hs, smul_eq_mul, integral_gaussian (Real.pi / 2),
      show Real.pi / (Real.pi / 2) = 2 by field_simp [Real.pi_ne_zero],
      ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  simp_rw [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma integrable_wideGaussKernel (d k : ℕ) : Integrable (wideGaussKernel d k) volume := by
  unfold wideGaussKernel
  refine MeasureTheory.Integrable.fintype_prod
    (f := fun (j : Fin d) (t : ℝ) ↦
      (anisoScale j k)⁻¹ * Real.exp (-Real.pi * (t / anisoScale j k) ^ 2 / 2)) fun j ↦ ?_
  have hs : 0 < anisoScale j k := anisoScale_pos j k
  have h1 : Integrable (fun t : ℝ ↦ Real.exp (-(Real.pi / (2 * anisoScale j k ^ 2)) * t ^ 2))
      volume := integrable_exp_neg_mul_sq (by positivity)
  refine (h1.const_mul (anisoScale j k)⁻¹).congr (ae_of_all _ fun t ↦ ?_)
  dsimp only
  have harg : -(Real.pi / (2 * anisoScale j k ^ 2)) * t ^ 2 =
      -Real.pi * (t / anisoScale j k) ^ 2 / 2 := by ring
  rw [harg]

private lemma lintegral_wideGaussKernel (d k : ℕ) :
    ∫⁻ z : Fin d → ℝ, ENNReal.ofReal (wideGaussKernel d k z) =
      ENNReal.ofReal ((Real.sqrt 2) ^ d) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_wideGaussKernel d k)
    (ae_of_all _ (wideGaussKernel_nonneg d k)), integral_wideGaussKernel]

private lemma norm_anisoGaussKernel_le (d k : ℕ) (z : Fin d → ℝ) :
    ‖(anisoGaussKernel d k z : ℂ)‖ ≤ ∏ j : Fin d, (anisoScale j k)⁻¹ := by
  rw [anisoGaussKernel_eq_anisoGaussKernelZ, Complex.norm_real,
    Real.norm_of_nonneg (anisoGaussKernelZ_nonneg d (k : ℤ) z), anisoGaussKernelZ_def,
    Finset.prod_mul_distrib]
  have hsc : ∏ j : Fin d, (2 : ℝ) ^ (-((k : ℤ) * ((j.1 + 1 : ℕ) : ℤ))) =
      ∏ j : Fin d, (anisoScale j k)⁻¹ :=
    Finset.prod_congr rfl fun j _ ↦ by rw [← anisoScaleZ_natCast, anisoScaleZ_def, zpow_neg]
  rw [hsc]
  refine mul_le_of_le_one_right
    (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (anisoScale_pos j k).le) ?_
  rw [← Real.exp_sum, Real.exp_le_one_iff]
  exact Finset.sum_nonpos fun _ _ ↦
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)

/-- Kernel difference bound across an `r`-box when `r ≤ k`. -/
private lemma abs_anisoGaussKernel_sub_le {d r k : ℕ} (hrk : r ≤ k) {m : Fin d → ℤ}
    {y y₀ : Fin d → ℝ} (hy : y ∈ anisoBox d r m) (hy₀ : y₀ ∈ anisoBox d r m) (x : Fin d → ℝ) :
    |anisoGaussKernel d k (y - x) - anisoGaussKernel d k (y₀ - x)| ≤
      (6 * (d : ℝ) * (Real.exp (2 * Real.pi)) ^ d * (2 : ℝ) ^ (-(k - r : ℤ))) *
        wideGaussKernel d k (y₀ - x) := by
  have hdiff : ∀ j : Fin d, |y j - y₀ j| / anisoScale j k ≤ (2 : ℝ) ^ (-(k - r : ℤ)) := fun j ↦ by
    have hyj := hy j trivial
    have hy₀j := hy₀ j trivial
    rw [Set.mem_Ico] at hyj hy₀j
    have hdist : |y j - y₀ j| ≤ anisoScale j r := by
      rw [abs_le]; constructor <;> linarith
    have hratio : anisoScale j r / anisoScale j k ≤ (2 : ℝ) ^ (-(k - r : ℤ)) := by
      have hdiv : anisoScale j r / anisoScale j k =
          (2 : ℝ) ^ (-(((k - r : ℕ) * (j.1 + 1) : ℕ) : ℤ)) := by
        simp only [anisoScale_def, ← zpow_natCast, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; push_cast [Nat.cast_sub hrk]; ring
      rw [hdiv]
      refine zpow_le_zpow_right₀ (by norm_num) ?_
      have h1 : (k - r : ℕ) ≤ (k - r) * (j.1 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    exact (div_le_div_of_nonneg_right hdist (anisoScale_pos j k).le).trans hratio
  have hdiff1 : ∀ j : Fin d, |(y j - x j) / anisoScale j k - (y₀ j - x j) / anisoScale j k| ≤ 1 :=
    fun j ↦ by
      have hsub : (y j - x j) / anisoScale j k - (y₀ j - x j) / anisoScale j k =
          (y j - y₀ j) / anisoScale j k := by ring
      rw [hsub, abs_div, abs_of_pos (anisoScale_pos j k)]
      refine (hdiff j).trans ?_
      exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  let α : Fin d → ℝ := fun j ↦
    (anisoScale j k)⁻¹ * Real.exp (-Real.pi * ((y j - x j) / anisoScale j k) ^ 2)
  let β : Fin d → ℝ := fun j ↦
    (anisoScale j k)⁻¹ * Real.exp (-Real.pi * ((y₀ j - x j) / anisoScale j k) ^ 2)
  let M : Fin d → ℝ := fun j ↦
    Real.exp (2 * Real.pi) * (anisoScale j k)⁻¹ *
      Real.exp (-Real.pi * ((y₀ j - x j) / anisoScale j k) ^ 2 / 2)
  have hKα : anisoGaussKernel d k (y - x) = ∏ j : Fin d, α j := by
    simp only [anisoGaussKernel_def, α, anisoScale_def, Pi.sub_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    · rw [zpow_neg, ← Nat.cast_add_one, ← Nat.cast_mul, zpow_natCast, mul_comm]
    · congr 1; rw [mul_comm k]
  have hKβ : anisoGaussKernel d k (y₀ - x) = ∏ j : Fin d, β j := by
    simp only [anisoGaussKernel_def, β, anisoScale_def, Pi.sub_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    · rw [zpow_neg, ← Nat.cast_add_one, ← Nat.cast_mul, zpow_natCast, mul_comm]
    · congr 1; rw [mul_comm k]
  have hMpos : ∀ j ∈ (Finset.univ : Finset (Fin d)), 0 < M j := fun j _ ↦ by
    dsimp [M]
    exact mul_pos (mul_pos (Real.exp_pos _) (inv_pos.mpr (anisoScale_pos j k))) (Real.exp_pos _)
  have hβM : ∀ j ∈ (Finset.univ : Finset (Fin d)), |β j| ≤ M j := fun j _ ↦ by
    dsimp [β, M]
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (anisoScale_pos j k).le) (Real.exp_nonneg _)),
      mul_comm (Real.exp (2 * Real.pi)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (anisoScale_pos j k).le)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith [sq_nonneg ((y₀ j - x j) / anisoScale j k), hpi]
  have hαM : ∀ j ∈ (Finset.univ : Finset (Fin d)), |α j| ≤ M j := fun j _ ↦ by
    dsimp [α, M]
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (anisoScale_pos j k).le) (Real.exp_nonneg _)),
      mul_comm (Real.exp (2 * Real.pi)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (anisoScale_pos j k).le)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : ((y₀ j - x j) / anisoScale j k) ^ 2 / 2 - 1 ≤
        ((y j - x j) / anisoScale j k) ^ 2 := by
      have hd := hdiff1 j
      have h1 : ((y j - x j) / anisoScale j k - (y₀ j - x j) / anisoScale j k) ^ 2 ≤ 1 := by
        rw [← sq_abs ((y j - x j) / anisoScale j k - (y₀ j - x j) / anisoScale j k)]
        nlinarith [abs_nonneg ((y j - x j) / anisoScale j k - (y₀ j - x j) / anisoScale j k), hd]
      nlinarith [sq_nonneg (2 * ((y j - x j) / anisoScale j k) - (y₀ j - x j) / anisoScale j k), h1]
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith [hsq, hpi]
  have hterm : ∀ j : Fin d, |α j - β j| / M j ≤ 6 * (2 : ℝ) ^ (-(k - r : ℤ)) := fun j ↦ by
    have h1 := abs_exp_neg_pi_sq_sub_le (hdiff1 j)
    have hsub : (y j - x j) / anisoScale j k - (y₀ j - x j) / anisoScale j k =
        (y j - y₀ j) / anisoScale j k := by ring
    rw [hsub, abs_div, abs_of_pos (anisoScale_pos j k)] at h1
    have hdiff_αβ : |α j - β j| =
        (anisoScale j k)⁻¹ *
          |Real.exp (-Real.pi * ((y j - x j) / anisoScale j k) ^ 2) -
            Real.exp (-Real.pi * ((y₀ j - x j) / anisoScale j k) ^ 2)| := by
      dsimp [α, β]; rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (anisoScale_pos j k))]
    rw [hdiff_αβ, div_le_iff₀ (hMpos j (Finset.mem_univ j))]
    calc (anisoScale j k)⁻¹ *
            |Real.exp (-Real.pi * ((y j - x j) / anisoScale j k) ^ 2) -
              Real.exp (-Real.pi * ((y₀ j - x j) / anisoScale j k) ^ 2)|
        ≤ (anisoScale j k)⁻¹ *
            (6 * Real.exp (2 * Real.pi) * (|y j - y₀ j| / anisoScale j k) *
              Real.exp (-Real.pi * ((y₀ j - x j) / anisoScale j k) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (anisoScale_pos j k).le)
      _ ≤ (anisoScale j k)⁻¹ *
            (6 * Real.exp (2 * Real.pi) * (2 : ℝ) ^ (-(k - r : ℤ)) *
              Real.exp (-Real.pi * ((y₀ j - x j) / anisoScale j k) ^ 2 / 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (anisoScale_pos j k).le)
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_left (hdiff j) (by positivity)
      _ = 6 * (2 : ℝ) ^ (-(k - r : ℤ)) * M j := by dsimp [M]; ring
  have hprodM : ∏ j : Fin d, M j = (Real.exp (2 * Real.pi)) ^ d * wideGaussKernel d k (y₀ - x) := by
    dsimp [M, wideGaussKernel]
    simp_rw [mul_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hKα, hKβ]
  calc |∏ j : Fin d, α j - ∏ j : Fin d, β j|
      ≤ (∑ j : Fin d, |α j - β j| / M j) * ∏ j : Fin d, M j :=
        abs_prod_sub_prod_le Finset.univ α β M hMpos hαM hβM
    _ ≤ (∑ _j : Fin d, 6 * (2 : ℝ) ^ (-(k - r : ℤ))) * ∏ j : Fin d, M j :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ hterm j)
          (Finset.prod_nonneg fun j hj ↦ (hMpos j hj).le)
    _ = (6 * (d : ℝ) * (Real.exp (2 * Real.pi)) ^ d * (2 : ℝ) ^ (-(k - r : ℤ))) *
          wideGaussKernel d k (y₀ - x) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hprodM]; ring

/-- Measurability of `anisoBoxIndex d k` into the discrete measurable space `Fin d → ℤ`. -/
public theorem measurable_anisoBoxIndex (d k : ℕ) : Measurable (anisoBoxIndex d k) := by
  intro s _
  have hpre : anisoBoxIndex d k ⁻¹' s = ⋃ m ∈ s, anisoBox d k m := by
    ext x; simp [mem_anisoBox_iff]
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun m _ ↦ measurableSet_anisoBox d k m

/-- Lower-left corner of `anisoBox d r m`. -/
public noncomputable def anisoBoxCorner (d r : ℕ) (m : Fin d → ℤ) : Fin d → ℝ :=
  fun j ↦ (m j : ℝ) * anisoScale j r

public theorem anisoBoxCorner_mem (d r : ℕ) (m : Fin d → ℤ) :
    anisoBoxCorner d r m ∈ anisoBox d r m := by
  intro j _
  simp only [anisoBoxCorner, Set.mem_Ico]
  exact ⟨le_rfl, by linarith [anisoScale_pos j r]⟩

/-- Pointwise cancellation bound for `G_k b` when `b` is supported on `anisoBox d r m` with
zero integral and `r ≤ k`. -/
private lemma enorm_anisoGaussAvg_le_of_box_mean_zero {d r k : ℕ} (hrk : r ≤ k)
    {m : Fin d → ℤ} {b : (Fin d → ℝ) → ℂ} (hb_int : Integrable b volume)
    (hb_supp : ∀ y, y ∉ anisoBox d r m → b y = 0)
    (hb_zero : ∫ y in anisoBox d r m, b y = 0) (x : Fin d → ℝ) :
    ‖anisoGaussAvg d k b x‖ₑ ≤
      ENNReal.ofReal (6 * (d : ℝ) * (Real.exp (2 * Real.pi)) ^ d * (2 : ℝ) ^ (-(k - r : ℤ))) *
        ENNReal.ofReal (wideGaussKernel d k (anisoBoxCorner d r m - x)) *
          ∫⁻ y in anisoBox d r m, ‖b y‖ₑ := by
  let y₀ := anisoBoxCorner d r m
  have hy₀ : y₀ ∈ anisoBox d r m := anisoBoxCorner_mem d r m
  have hG_eq : anisoGaussAvg d k b x =
      ∫ y : Fin d → ℝ,
        ((anisoGaussKernel d k (y - x) - anisoGaussKernel d k (y₀ - x) : ℝ) : ℂ) * b y := by
    have hshift : anisoGaussAvg d k b x =
        ∫ y : Fin d → ℝ, (anisoGaussKernel d k (y - x) : ℂ) * b y := by
      simp only [anisoGaussAvg_def]
      rw [← integral_add_right_eq_self
        (fun y ↦ (anisoGaussKernel d k y : ℂ) * b (x + y)) (-x)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp [sub_eq_add_neg]
    have hb_all_zero : ∫ y : Fin d → ℝ, b y = 0 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hb_supp, hb_zero]
    have hKm : Continuous (fun y : Fin d → ℝ ↦ (anisoGaussKernel d k (y - x) : ℂ)) :=
      (Complex.continuous_ofReal.comp
        ((continuous_anisoGaussKernelZ d (k : ℤ)).comp
          (continuous_id.sub (continuous_const (y := x))))).congr
        fun y ↦ by simp [anisoGaussKernel_eq_anisoGaussKernelZ]
    have hint1 : Integrable (fun y : Fin d → ℝ ↦ (anisoGaussKernel d k (y - x) : ℂ) * b y)
        volume := by
      refine Integrable.mono' (hb_int.norm.const_mul (∏ j : Fin d, (anisoScale j k)⁻¹))
        (hKm.aestronglyMeasurable.mul hb_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_anisoGaussKernel_le d k _) (norm_nonneg _)
    have hint2 : Integrable (fun y : Fin d → ℝ ↦ (anisoGaussKernel d k (y₀ - x) : ℂ) * b y)
        volume := hb_int.const_mul _
    rw [hshift, ← sub_zero (∫ y, (anisoGaussKernel d k (y - x) : ℂ) * b y),
      ← mul_zero (anisoGaussKernel d k (y₀ - x) : ℂ), ← hb_all_zero, ← integral_const_mul,
      ← integral_sub hint1 hint2]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by push_cast; ring)
  rw [hG_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := anisoBox d r m) (fun y hy ↦ by rw [hb_supp y hy, mul_zero])]
  let C : ℝ := 6 * (d : ℝ) * (Real.exp (2 * Real.pi)) ^ d * (2 : ℝ) ^ (-(k - r : ℤ))
  calc ‖∫ y in anisoBox d r m,
          ((anisoGaussKernel d k (y - x) - anisoGaussKernel d k (y₀ - x) : ℝ) : ℂ) * b y‖ₑ
      ≤ ∫⁻ y in anisoBox d r m,
          ‖((anisoGaussKernel d k (y - x) - anisoGaussKernel d k (y₀ - x) : ℝ) : ℂ) * b y‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y in anisoBox d r m,
          (ENNReal.ofReal C * ENNReal.ofReal (wideGaussKernel d k (y₀ - x))) * ‖b y‖ₑ := by
        refine setLIntegral_mono_ae' (measurableSet_anisoBox d r m) (ae_of_all _ fun y hy ↦ ?_)
        rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          ← ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_left
          (ENNReal.ofReal_le_ofReal (abs_anisoGaussKernel_sub_le hrk hy hy₀ x)) _
    _ = ENNReal.ofReal C * ENNReal.ofReal (wideGaussKernel d k (y₀ - x)) *
          ∫⁻ y in anisoBox d r m, ‖b y‖ₑ :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

/-- **$L^1$ cancellation bound** for a box-mean-zero function: if `b` is supported on
`anisoBox d r m` with integral `0` and `r ≤ k`, then
`∫⁻ ‖G_k b‖ₑ ≤ (6 d (√2 e^(2π))^d 2^{-(k-r)}) * ∫⁻ ‖b‖ₑ`. -/
public theorem lintegral_enorm_anisoGaussAvg_le_of_box_mean_zero {d r k : ℕ} (hrk : r ≤ k)
    {m : Fin d → ℤ} {b : (Fin d → ℝ) → ℂ} (hb_int : Integrable b volume)
    (hb_supp : ∀ y, y ∉ anisoBox d r m → b y = 0)
    (hb_zero : ∫ y in anisoBox d r m, b y = 0) :
    ∫⁻ x : Fin d → ℝ, ‖anisoGaussAvg d k b x‖ₑ ≤
      ENNReal.ofReal (6 * (d : ℝ) * (Real.sqrt 2 * Real.exp (2 * Real.pi)) ^ d *
          (2 : ℝ) ^ (-(k - r : ℤ))) *
        ∫⁻ y : Fin d → ℝ, ‖b y‖ₑ := by
  let y₀ := anisoBoxCorner d r m
  let C : ℝ := 6 * (d : ℝ) * (Real.exp (2 * Real.pi)) ^ d * (2 : ℝ) ^ (-(k - r : ℤ))
  have hpt := enorm_anisoGaussAvg_le_of_box_mean_zero hrk hb_int hb_supp hb_zero
  have hWint : ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (wideGaussKernel d k (y₀ - x)) =
      ENNReal.ofReal ((Real.sqrt 2) ^ d) := by
    have heq : (fun x : Fin d → ℝ ↦ ENNReal.ofReal (wideGaussKernel d k (y₀ - x))) =
        fun x ↦ ENNReal.ofReal (wideGaussKernel d k (-(x - y₀))) := by
      ext x; congr 2; abel
    have hneg : ∀ z, wideGaussKernel d k (-z) = wideGaussKernel d k z := fun z ↦ by
      simp [wideGaussKernel, neg_div]
    simp_rw [heq, hneg, sub_eq_add_neg]
    rw [lintegral_add_right_eq_self (fun z ↦ ENNReal.ofReal (wideGaussKernel d k z)) (-y₀),
      lintegral_wideGaussKernel]
  have hbm_ne_top : ∫⁻ y in anisoBox d r m, ‖b y‖ₑ ≠ ⊤ :=
    ((setLIntegral_le_lintegral _ _).trans_lt hb_int.hasFiniteIntegral).ne
  calc ∫⁻ x : Fin d → ℝ, ‖anisoGaussAvg d k b x‖ₑ
      ≤ ∫⁻ x : Fin d → ℝ,
          ENNReal.ofReal C * ENNReal.ofReal (wideGaussKernel d k (y₀ - x)) *
            ∫⁻ y in anisoBox d r m, ‖b y‖ₑ := lintegral_mono hpt
    _ = ENNReal.ofReal C *
          (∫⁻ x : Fin d → ℝ, ENNReal.ofReal (wideGaussKernel d k (y₀ - x))) *
            ∫⁻ y in anisoBox d r m, ‖b y‖ₑ := by
        rw [lintegral_mul_const' _ _ hbm_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (6 * (d : ℝ) * (Real.sqrt 2 * Real.exp (2 * Real.pi)) ^ d *
          (2 : ℝ) ^ (-(k - r : ℤ))) * ∫⁻ y in anisoBox d r m, ‖b y‖ₑ := by
        rw [hWint, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp [C]; rw [mul_pow]; ring
    _ ≤ ENNReal.ofReal (6 * (d : ℝ) * (Real.sqrt 2 * Real.exp (2 * Real.pi)) ^ d *
          (2 : ℝ) ^ (-(k - r : ℤ))) * ∫⁻ y : Fin d → ℝ, ‖b y‖ₑ :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- 1D unimodal Riemann-sum bound for `g(u) = exp(-π u² / 2)` with step `0 < h ≤ 1`. -/
private lemma tsum_riemann_wideGauss1D_le {h c : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    ∑' m : ℤ, ENNReal.ofReal (h * Real.exp (-Real.pi * ((m : ℝ) * h - c) ^ 2 / 2)) ≤
      ENNReal.ofReal (2 * Real.sqrt 2) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-Real.pi * u ^ 2 / 2)
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦ Real.exp_nonneg _
  have hg_le1 : ∀ u, g u ≤ 1 := fun u ↦
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg u])
  have hg_int : ∫⁻ u : ℝ, ENNReal.ofReal (g u) = ENNReal.ofReal (Real.sqrt 2) := by
    have hint : Integrable g volume := by
      have h1 := integrable_exp_neg_mul_sq (show 0 < Real.pi / 2 by positivity)
      exact h1.congr (ae_of_all _ fun u ↦ by dsimp [g]; congr 1; ring)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hg_nn)]
    congr 1
    have heq : (fun u : ℝ ↦ g u) = fun u ↦ Real.exp (-(Real.pi / 2) * u ^ 2) := by
      ext u; dsimp [g]; congr 1; ring
    rw [heq, integral_gaussian (Real.pi / 2),
      show Real.pi / (Real.pi / 2) = 2 by field_simp [Real.pi_ne_zero]]
  let m₀ : ℤ := ⌊c / h⌋
  have hmid :
      ENNReal.ofReal (h * g ((m₀ : ℝ) * h - c)) +
        ENNReal.ofReal (h * g (((m₀ + 1 : ℤ) : ℝ) * h - c)) ≤
      ENNReal.ofReal h +
        ∫⁻ u in Set.Ico ((m₀ : ℝ) * h - c) (((m₀ + 1 : ℤ) : ℝ) * h - c),
          ENNReal.ofReal (g u) := by
    let a : ℝ := c - (m₀ : ℝ) * h
    let b : ℝ := ((m₀ + 1 : ℤ) : ℝ) * h - c
    have ha0 : 0 ≤ a := by
      dsimp [a, m₀]; have := Int.floor_le (c / h); nlinarith [(le_div_iff₀ hh).mp this]
    have hb0 : 0 ≤ b := by
      dsimp [b, m₀]; push_cast; have := Int.lt_floor_add_one (c / h)
      nlinarith [(div_lt_iff₀ hh).mp this]
    have hab : a + b = h := by dsimp [a, b]; push_cast; ring
    have hleft : ENNReal.ofReal (a * g (-a)) ≤
        ∫⁻ u in Set.Ico (-a) 0, ENNReal.ofReal (g u) := by
      calc ENNReal.ofReal (a * g (-a))
          = ∫⁻ _ in Set.Ico (-a) 0, ENNReal.ofReal (g (-a)) := by
            rw [setLIntegral_const, Real.volume_Ico, sub_neg_eq_add, zero_add,
              ← ENNReal.ofReal_mul (hg_nn _), mul_comm]
        _ ≤ ∫⁻ u in Set.Ico (-a) 0, ENNReal.ofReal (g u) := by
            refine setLIntegral_mono_ae' measurableSet_Ico (ae_of_all _ fun u hu ↦ ?_)
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            have hpi := Real.pi_pos
            have hu2 : u ^ 2 ≤ (-a) ^ 2 := by nlinarith [hu.1, hu.2]
            nlinarith [hu2, hpi]
    have hright : ENNReal.ofReal (b * g b) ≤
        ∫⁻ u in Set.Ico 0 b, ENNReal.ofReal (g u) := by
      calc ENNReal.ofReal (b * g b)
          = ∫⁻ _ in Set.Ico 0 b, ENNReal.ofReal (g b) := by
            rw [setLIntegral_const, Real.volume_Ico, sub_zero,
              ← ENNReal.ofReal_mul (hg_nn _), mul_comm]
        _ ≤ ∫⁻ u in Set.Ico 0 b, ENNReal.ofReal (g u) := by
            refine setLIntegral_mono_ae' measurableSet_Ico (ae_of_all _ fun u hu ↦ ?_)
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            have hpi := Real.pi_pos
            have hu2 : u ^ 2 ≤ b ^ 2 := by nlinarith [hu.1, hu.2]
            nlinarith [hu2, hpi]
    have hunion : Set.Ico ((m₀ : ℝ) * h - c) (((m₀ + 1 : ℤ) : ℝ) * h - c) =
        Set.Ico (-a) 0 ∪ Set.Ico 0 b := by
      have ha' : (m₀ : ℝ) * h - c = -a := by dsimp [a]; ring
      rw [ha', Set.Ico_union_Ico_eq_Ico (neg_nonpos.mpr ha0) hb0]
    have hdisj : Disjoint (Set.Ico (-a) 0) (Set.Ico 0 b) :=
      Set.disjoint_left.mpr fun u hu1 hu2 ↦ by linarith [hu1.2, hu2.1]
    have hrem : ENNReal.ofReal (b * g (-a) + a * g b) ≤ ENNReal.ofReal h :=
      ENNReal.ofReal_le_ofReal (by nlinarith [hg_le1 (-a), hg_le1 b, ha0, hb0, hab])
    have ha' : (m₀ : ℝ) * h - c = -a := by dsimp [a]; ring
    have hb' : ((m₀ + 1 : ℤ) : ℝ) * h - c = b := rfl
    rw [hunion, ha', hb', lintegral_union measurableSet_Ico hdisj,
      ← ENNReal.ofReal_add (mul_nonneg hh.le (hg_nn _)) (mul_nonneg hh.le (hg_nn _))]
    have hdecomp : h * g (-a) + h * g b = (b * g (-a) + a * g b) + (a * g (-a) + b * g b) := by
      rw [← hab]; ring
    rw [hdecomp, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (mul_nonneg ha0 (hg_nn _)) (mul_nonneg hb0 (hg_nn _))]
    exact add_le_add hrem (add_le_add hleft hright)
  let I : ℤ → Set ℝ := fun m ↦
    if m < m₀ then Set.Ico ((m : ℝ) * h - c) (((m + 1 : ℤ) : ℝ) * h - c)
    else if m = m₀ then Set.Ico ((m₀ : ℝ) * h - c) (((m₀ + 1 : ℤ) : ℝ) * h - c)
    else if m = m₀ + 1 then ∅
    else Set.Ico (((m - 1 : ℤ) : ℝ) * h - c) ((m : ℝ) * h - c)
  have hI_meas : ∀ m : ℤ, MeasurableSet (I m) := fun m ↦ by
    dsimp [I]; split_ifs <;> simp [measurableSet_Ico]
  have hI_sub : ∀ m : ℤ,
      (m < m₀ → I m = Set.Ico ((m : ℝ) * h - c) (((m + 1 : ℤ) : ℝ) * h - c)) ∧
      (m = m₀ → I m = Set.Ico ((m₀ : ℝ) * h - c) (((m₀ + 1 : ℤ) : ℝ) * h - c)) ∧
      (m = m₀ + 1 → I m = ∅) ∧
      (m₀ + 1 < m → I m = Set.Ico (((m - 1 : ℤ) : ℝ) * h - c) ((m : ℝ) * h - c)) := fun m ↦ by
    refine ⟨fun h1 ↦ by simp [I, h1],
      fun h2 ↦ by subst h2; simp [I],
      fun h3 ↦ by subst h3; simp [I, show ¬ m₀ + 1 < m₀ by omega, show m₀ + 1 ≠ m₀ by omega],
      fun h4 ↦ by
        simp [I, show ¬ m < m₀ by omega, show m ≠ m₀ by omega, show m ≠ m₀ + 1 by omega]⟩
  have hI_slot : ∀ m : ℤ, m ≠ m₀ + 1 →
      ∃ k : ℤ, (if m ≤ m₀ then k = m else k = m - 1) ∧
        I m = Set.Ico ((k : ℝ) * h - c) (((k + 1 : ℤ) : ℝ) * h - c) := by
    intro m hm1
    by_cases hlt : m < m₀
    · exact ⟨m, by simp [hlt.le], (hI_sub m).1 hlt⟩
    · by_cases heq : m = m₀
      · subst heq; exact ⟨m₀, by simp, (hI_sub m₀).2.1 rfl⟩
      · have hgt : m₀ + 1 < m := by omega
        refine ⟨m - 1, by simp [show ¬ m ≤ m₀ by omega], ?_⟩
        rw [(hI_sub m).2.2.2 hgt, sub_add_cancel]
  have hI_disj : Pairwise (Function.onFun Disjoint I) := by
    intro m₁ m₂ hne
    change Disjoint (I m₁) (I m₂)
    by_cases hm₁ : m₁ = m₀ + 1
    · rw [(hI_sub m₁).2.2.1 hm₁]; exact Set.empty_disjoint _
    by_cases hm₂ : m₂ = m₀ + 1
    · rw [(hI_sub m₂).2.2.1 hm₂]; exact Set.disjoint_empty _
    obtain ⟨k₁, hk₁, hI₁⟩ := hI_slot m₁ hm₁
    obtain ⟨k₂, hk₂, hI₂⟩ := hI_slot m₂ hm₂
    have hkne : k₁ ≠ k₂ := by
      split_ifs at hk₁ hk₂ <;> omega
    rw [hI₁, hI₂]
    refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
    rw [Set.mem_Ico] at hu1 hu2
    rcases lt_or_gt_of_ne hkne with hlt | hlt
    · have hle : ((k₁ + 1 : ℤ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      nlinarith
    · have hle : ((k₂ + 1 : ℤ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      nlinarith
  have hterm_other : ∀ m : ℤ, m ≠ m₀ → m ≠ m₀ + 1 →
      ENNReal.ofReal (h * g ((m : ℝ) * h - c)) ≤
        ∫⁻ u in I m, ENNReal.ofReal (g u) := by
    intro m hm0 hm1
    rcases lt_or_gt_of_ne hm0 with hlt | hgt
    · rw [(hI_sub m).1 hlt]
      have hlen : (((m + 1 : ℤ) : ℝ) * h - c) - ((m : ℝ) * h - c) = h := by push_cast; ring
      have hle0 : ((m + 1 : ℤ) : ℝ) * h - c ≤ 0 := by
        have h1 : ((m + 1 : ℤ) : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
        have h2 := Int.floor_le (c / h)
        have h3 : (m₀ : ℝ) * h ≤ c := by dsimp [m₀]; exact (le_div_iff₀ hh).mp h2
        nlinarith
      calc ENNReal.ofReal (h * g ((m : ℝ) * h - c))
          = ENNReal.ofReal (g ((m : ℝ) * h - c)) *
              volume (Set.Ico ((m : ℝ) * h - c) (((m + 1 : ℤ) : ℝ) * h - c)) := by
            rw [Real.volume_Ico, hlen, ← ENNReal.ofReal_mul (hg_nn _), mul_comm]
        _ = ∫⁻ _ in Set.Ico ((m : ℝ) * h - c) (((m + 1 : ℤ) : ℝ) * h - c),
              ENNReal.ofReal (g ((m : ℝ) * h - c)) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ u in Set.Ico ((m : ℝ) * h - c) (((m + 1 : ℤ) : ℝ) * h - c),
              ENNReal.ofReal (g u) := by
            refine setLIntegral_mono_ae' measurableSet_Ico (ae_of_all _ fun u hu ↦ ?_)
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            have hpi := Real.pi_pos
            have hu2 : u ^ 2 ≤ ((m : ℝ) * h - c) ^ 2 := by nlinarith [hu.1, hu.2, hle0]
            nlinarith [hu2, hpi]
    · have hgt1 : m₀ + 1 < m := by omega
      rw [(hI_sub m).2.2.2 hgt1]
      have hlen : ((m : ℝ) * h - c) - (((m - 1 : ℤ) : ℝ) * h - c) = h := by push_cast; ring
      have hge0 : 0 ≤ ((m - 1 : ℤ) : ℝ) * h - c := by
        have h1 : ((m₀ + 1 : ℤ) : ℝ) ≤ ((m - 1 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : m₀ + 1 ≤ m - 1)
        have h2 := Int.lt_floor_add_one (c / h)
        have h3 : c < ((m₀ + 1 : ℤ) : ℝ) * h := by
          dsimp [m₀]; push_cast; exact (div_lt_iff₀ hh).mp h2
        nlinarith
      calc ENNReal.ofReal (h * g ((m : ℝ) * h - c))
          = ENNReal.ofReal (g ((m : ℝ) * h - c)) *
              volume (Set.Ico (((m - 1 : ℤ) : ℝ) * h - c) ((m : ℝ) * h - c)) := by
            rw [Real.volume_Ico, hlen, ← ENNReal.ofReal_mul (hg_nn _), mul_comm]
        _ = ∫⁻ _ in Set.Ico (((m - 1 : ℤ) : ℝ) * h - c) ((m : ℝ) * h - c),
              ENNReal.ofReal (g ((m : ℝ) * h - c)) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ u in Set.Ico (((m - 1 : ℤ) : ℝ) * h - c) ((m : ℝ) * h - c),
              ENNReal.ofReal (g u) := by
            refine setLIntegral_mono_ae' measurableSet_Ico (ae_of_all _ fun u hu ↦ ?_)
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            have hpi := Real.pi_pos
            have hu2 : u ^ 2 ≤ ((m : ℝ) * h - c) ^ 2 := by nlinarith [hu.1, hu.2, hge0]
            nlinarith [hu2, hpi]
  let f : ℤ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (h * g ((m : ℝ) * h - c))
  let F : ℤ → ℝ≥0∞ := fun m ↦ ∫⁻ u in I m, ENNReal.ofReal (g u)
  have hsum_F : ∑' m : ℤ, F m ≤ ENNReal.ofReal (Real.sqrt 2) := by
    rw [← lintegral_iUnion hI_meas hI_disj, ← hg_int]
    exact setLIntegral_le_lintegral _ _
  have hsplit_f : ∑' m : ℤ, f m =
      (f m₀ + f (m₀ + 1)) + ∑' m : ℤ, if m = m₀ ∨ m = m₀ + 1 then 0 else f m := by
    have h1 : ∀ m : ℤ, f m =
        (if m = m₀ then f m₀ else 0) + (if m = m₀ + 1 then f (m₀ + 1) else 0) +
          (if m = m₀ ∨ m = m₀ + 1 then 0 else f m) := fun m ↦ by
      by_cases h0 : m = m₀
      · subst h0; simp [show m₀ ≠ m₀ + 1 by omega]
      · by_cases h1' : m = m₀ + 1
        · subst h1'; simp [h0]
        · simp [h0, h1']
    conv_lhs => arg 1; ext m; rw [h1 m]
    rw [tsum_add, tsum_add, tsum_ite_eq, tsum_ite_eq]
  have hsplit_F : ∑' m : ℤ, F m =
      F m₀ + ∑' m : ℤ, if m = m₀ ∨ m = m₀ + 1 then 0 else F m := by
    have hFm1 : F (m₀ + 1) = 0 := by simp [F, (hI_sub (m₀ + 1)).2.2.1 rfl]
    have h1 : ∀ m : ℤ, F m =
        (if m = m₀ then F m₀ else 0) + (if m = m₀ ∨ m = m₀ + 1 then 0 else F m) := fun m ↦ by
      by_cases h0 : m = m₀
      · subst h0; simp
      · by_cases h1' : m = m₀ + 1
        · subst h1'; simp [h0, hFm1]
        · simp [h0, h1']
    conv_lhs => arg 1; ext m; rw [h1 m]
    rw [tsum_add, tsum_ite_eq]
  have hIm0 : F m₀ =
      ∫⁻ u in Set.Ico ((m₀ : ℝ) * h - c) (((m₀ + 1 : ℤ) : ℝ) * h - c),
        ENNReal.ofReal (g u) := by
    simp [F, (hI_sub m₀).2.1 rfl]
  have hrest : (∑' m : ℤ, if m = m₀ ∨ m = m₀ + 1 then 0 else f m) ≤
      ∑' m : ℤ, if m = m₀ ∨ m = m₀ + 1 then 0 else F m := by
    refine tsum_le_tsum fun m ↦ ?_
    split_ifs with hm
    · exact le_rfl
    · push Not at hm; exact hterm_other m hm.1 hm.2
  calc ∑' m : ℤ, f m
      = (f m₀ + f (m₀ + 1)) + ∑' m : ℤ, if m = m₀ ∨ m = m₀ + 1 then 0 else f m := hsplit_f
    _ ≤ (ENNReal.ofReal h + F m₀) + ∑' m : ℤ, if m = m₀ ∨ m = m₀ + 1 then 0 else F m :=
        add_le_add (by rwa [hIm0]) hrest
    _ = ENNReal.ofReal h + ∑' m : ℤ, F m := by rw [hsplit_F, add_assoc]
    _ ≤ ENNReal.ofReal h + ENNReal.ofReal (Real.sqrt 2) := add_le_add_right hsum_F _
    _ = ENNReal.ofReal (h + Real.sqrt 2) := (ENNReal.ofReal_add hh.le (Real.sqrt_nonneg _)).symm
    _ ≤ ENNReal.ofReal (2 * Real.sqrt 2) := ENNReal.ofReal_le_ofReal (by
        have hsq2 : 1 ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        linarith)

/-- Factoring `2^(anisoDim d * r)` as the product of coordinate scales `∏ j, anisoScale j r`. -/
public theorem two_pow_anisoDim_mul (d r : ℕ) :
    (2 : ℝ) ^ (anisoDim d * r) = ∏ j : Fin d, anisoScale j r := by
  have haux : ∀ s : Finset (Fin d), (2 : ℝ) ^ (∑ j ∈ s, (j.1 + 1) * r) =
      ∏ j ∈ s, (2 : ℝ) ^ ((j.1 + 1) * r) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, pow_add, Finset.prod_insert ha, ih]
  simp only [anisoScale_def, anisoDim_def, Finset.sum_mul]
  exact haux Finset.univ

/-- Row-sum bound for the wide Gaussian kernel evaluated at `r`-box corners (`r ≤ k`). -/
private lemma lintegral_wideGaussKernel_boxCorner_le {d r k : ℕ} (hrk : r ≤ k) (x : Fin d → ℝ) :
    ∫⁻ y : Fin d → ℝ,
      ENNReal.ofReal (wideGaussKernel d k (anisoBoxCorner d r (anisoBoxIndex d r y) - x)) ≤
      ENNReal.ofReal ((2 * Real.sqrt 2) ^ d) := by
  rw [← setLIntegral_univ, ← iUnion_anisoBox d r,
    lintegral_iUnion (measurableSet_anisoBox d r) (pairwiseDisjoint_anisoBox d r)]
  have hbox : ∀ m : Fin d → ℤ,
      ∫⁻ y in anisoBox d r m,
          ENNReal.ofReal (wideGaussKernel d k (anisoBoxCorner d r (anisoBoxIndex d r y) - x)) =
        ∏ j : Fin d, ENNReal.ofReal
          ((anisoScale j r / anisoScale j k) *
            Real.exp (-Real.pi * (((m j : ℝ) * (anisoScale j r / anisoScale j k) -
              x j / anisoScale j k)) ^ 2 / 2)) := fun m ↦ by
    have hconst : ∀ y ∈ anisoBox d r m,
        ENNReal.ofReal (wideGaussKernel d k (anisoBoxCorner d r (anisoBoxIndex d r y) - x)) =
          ENNReal.ofReal (wideGaussKernel d k (anisoBoxCorner d r m - x)) := fun y hy ↦ by
      rw [mem_anisoBox_iff.mp hy]
    rw [setLIntegral_congr_fun (measurableSet_anisoBox d r m) hconst, setLIntegral_const,
      volume_anisoBox, two_pow_anisoDim_mul,
      ← ENNReal.ofReal_mul (wideGaussKernel_nonneg _ _ _),
      ← ENNReal.ofReal_prod_of_nonneg fun j _ ↦
        mul_nonneg (div_nonneg (anisoScale_pos j r).le (anisoScale_pos j k).le)
          (Real.exp_nonneg _)]
    congr 1
    dsimp [wideGaussKernel, anisoBoxCorner]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hdiv : ((m j : ℝ) * anisoScale j r - x j) / anisoScale j k =
        (m j : ℝ) * (anisoScale j r / anisoScale j k) - x j / anisoScale j k := by ring
    rw [hdiv]; ring
  simp_rw [hbox]
  have hprod_tsum : ∀ (n : ℕ) (a : Fin n → ℤ → ℝ≥0∞),
      ∑' m : Fin n → ℤ, ∏ j : Fin n, a j (m j) = ∏ j : Fin n, ∑' k : ℤ, a j k := by
    intro n
    induction n with
    | zero =>
      intro a
      simp [tsum_fintype]
    | succ n ih =>
      intro a
      let e : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun m ↦ (m 0, fun j ↦ m j.succ)
          left_inv := fun ⟨k, m⟩ ↦ by ext <;> simp
          right_inv := fun m ↦ by ext j; refine Fin.cases ?_ ?_ j <;> simp }
      rw [← e.tsum_eq]
      simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [tsum_prod']
      simp_rw [ENNReal.tsum_mul_left, ih]
      rw [ENNReal.tsum_mul_right]
  rw [hprod_tsum d (fun j n ↦ ENNReal.ofReal ((anisoScale j r / anisoScale j k) *
    Real.exp (-Real.pi * ((n : ℝ) * (anisoScale j r / anisoScale j k) -
      x j / anisoScale j k) ^ 2 / 2)))]
  calc ∏ j : Fin d, ∑' n : ℤ,
          ENNReal.ofReal ((anisoScale j r / anisoScale j k) *
            Real.exp (-Real.pi * ((n : ℝ) * (anisoScale j r / anisoScale j k) -
              x j / anisoScale j k) ^ 2 / 2))
      ≤ ∏ _j : Fin d, ENNReal.ofReal (2 * Real.sqrt 2) := by
        refine Finset.prod_le_prod fun j _ ↦ ?_
        refine tsum_riemann_wideGauss1D_le
          (div_pos (anisoScale_pos j r) (anisoScale_pos j k)) ?_
        rw [div_le_one (anisoScale_pos j k)]
        simp only [anisoScale_def]
        exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hrk)
    _ = ENNReal.ofReal ((2 * Real.sqrt 2) ^ d) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2) d]

/-- Pointwise wide-Gaussian domination of `G_k h` when `h ∈ L²` has zero mean on every `r`-box
(`r ≤ k`). -/
private lemma enorm_anisoGaussAvg_le_lintegral_wideGaussKernel {d r k : ℕ} (hrk : r ≤ k)
    {h : (Fin d → ℝ) → ℂ} (hh2 : MemLp h 2 volume)
    (hzero : ∀ m : Fin d → ℤ, ∫ y in anisoBox d r m, h y = 0) (x : Fin d → ℝ) :
    ‖anisoGaussAvg d k h x‖ₑ ≤
      ENNReal.ofReal (6 * (d : ℝ) * (Real.exp (2 * Real.pi)) ^ d * (2 : ℝ) ^ (-(k - r : ℤ))) *
        ∫⁻ y : Fin d → ℝ,
          ENNReal.ofReal (wideGaussKernel d k (anisoBoxCorner d r (anisoBoxIndex d r y) - x)) *
            ‖h y‖ₑ := by
  let C : ℝ := 6 * (d : ℝ) * (Real.exp (2 * Real.pi)) ^ d * (2 : ℝ) ^ (-(k - r : ℤ))
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hint : Integrable (fun y : Fin d → ℝ ↦ (anisoGaussKernel d k (y - x) : ℂ) * h y)
      volume := by
    have hK2 : MemLp (fun y : Fin d → ℝ ↦ (anisoGaussKernel d k (y - x) : ℂ)) 2 volume := by
      have hKm : Measurable (fun y : Fin d → ℝ ↦ (anisoGaussKernel d k (y - x) : ℂ)) :=
        (Complex.continuous_ofReal.comp
          ((continuous_anisoGaussKernelZ d (k : ℤ)).comp
            (continuous_id.sub (continuous_const (y := x))))
          |>.congr fun y ↦ by simp [anisoGaussKernel_eq_anisoGaussKernelZ]).measurable
      rw [memLp_iff, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hKm.aestronglyMeasurable]
      simp only [eLpNorm', ENNReal.toReal_ofNat]
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
      calc ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernel d k (y - x) : ℂ)‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (∏ j : Fin d, (anisoScale j k)⁻¹) *
              ‖(anisoGaussKernel d k (y - x) : ℂ)‖ₑ := by
            refine lintegral_mono fun y ↦ ?_
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
            refine mul_le_mul_left ?_ _
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (norm_anisoGaussKernel_le d k _)
        _ = ENNReal.ofReal (∏ j : Fin d, (anisoScale j k)⁻¹) *
              ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernel d k (y - x) : ℂ)‖ₑ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ < ⊤ := by
            have h1 : ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernel d k (y - x) : ℂ)‖ₑ = 1 := by
              simp_rw [anisoGaussKernel_eq_anisoGaussKernelZ, sub_eq_add_neg]
              rw [lintegral_add_right_eq_self
                (fun z ↦ ‖(anisoGaussKernelZ d (k : ℤ) z : ℂ)‖ₑ) (-x),
                lintegral_enorm_anisoGaussKernelZ]
            rw [h1, mul_one]; exact ENNReal.ofReal_lt_top
    exact memLp_one_iff_integrable.mp (MemLp.fun_mul hK2 hh2)
  have hshift : anisoGaussAvg d k h x =
      ∫ y : Fin d → ℝ, (anisoGaussKernel d k (y - x) : ℂ) * h y := by
    simp only [anisoGaussAvg_def]
    rw [← integral_add_right_eq_self
      (fun y ↦ (anisoGaussKernel d k y : ℂ) * h (x + y)) (-x)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [sub_eq_add_neg])
  rw [hshift, ← setIntegral_univ, ← iUnion_anisoBox d r,
    integral_iUnion (measurableSet_anisoBox d r) (pairwiseDisjoint_anisoBox d r)
      hint.integrableOn]
  calc ‖∑' m : Fin d → ℤ, ∫ y in anisoBox d r m, (anisoGaussKernel d k (y - x) : ℂ) * h y‖ₑ
      ≤ ∑' m : Fin d → ℤ, ‖∫ y in anisoBox d r m, (anisoGaussKernel d k (y - x) : ℂ) * h y‖ₑ :=
        eNorm_tsum_le_tsum_eNorm
    _ ≤ ∑' m : Fin d → ℤ, ENNReal.ofReal C *
          ∫⁻ y in anisoBox d r m,
            ENNReal.ofReal (wideGaussKernel d k (anisoBoxCorner d r m - x)) * ‖h y‖ₑ := by
        refine tsum_le_tsum fun m ↦ ?_
        let y₀ := anisoBoxCorner d r m
        have hy₀ : y₀ ∈ anisoBox d r m := anisoBoxCorner_mem d r m
        have hloc : IntegrableOn h (anisoBox d r m) volume :=
          integrableOn_anisoBox_of_memLp m one_le_two hh2
        have hsub : ∫ y in anisoBox d r m, (anisoGaussKernel d k (y - x) : ℂ) * h y =
            ∫ y in anisoBox d r m,
              ((anisoGaussKernel d k (y - x) - anisoGaussKernel d k (y₀ - x) : ℝ) : ℂ) *
                h y := by
          rw [← sub_zero (∫ y in anisoBox d r m, (anisoGaussKernel d k (y - x) : ℂ) * h y),
            ← mul_zero (anisoGaussKernel d k (y₀ - x) : ℂ), ← hzero m, ← integral_const_mul,
            ← integral_sub hint.integrableOn (hloc.const_mul _)]
          exact setIntegral_congr_fun (measurableSet_anisoBox d r m)
            fun y _ ↦ by push_cast; ring
        rw [hsub]
        calc ‖∫ y in anisoBox d r m,
                ((anisoGaussKernel d k (y - x) - anisoGaussKernel d k (y₀ - x) : ℝ) : ℂ) *
                  h y‖ₑ
            ≤ ∫⁻ y in anisoBox d r m,
                ‖((anisoGaussKernel d k (y - x) - anisoGaussKernel d k (y₀ - x) : ℝ) : ℂ) *
                  h y‖ₑ := eNorm_integral_le_lintegral_eNorm _
          _ ≤ ∫⁻ y in anisoBox d r m, ENNReal.ofReal C *
                (ENNReal.ofReal (wideGaussKernel d k (y₀ - x)) * ‖h y‖ₑ) := by
              refine setLIntegral_mono_ae' (measurableSet_anisoBox d r m)
                (ae_of_all _ fun y hy ↦ ?_)
              rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
                ← mul_assoc, ← ENNReal.ofReal_mul hC_nn]
              exact mul_le_mul_left
                (ENNReal.ofReal_le_ofReal (abs_anisoGaussKernel_sub_le hrk hy hy₀ x)) _
          _ = ENNReal.ofReal C *
                ∫⁻ y in anisoBox d r m, ENNReal.ofReal (wideGaussKernel d k (y₀ - x)) * ‖h y‖ₑ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal C *
          ∫⁻ y : Fin d → ℝ,
            ENNReal.ofReal (wideGaussKernel d k (anisoBoxCorner d r (anisoBoxIndex d r y) - x)) *
              ‖h y‖ₑ := by
        rw [ENNReal.tsum_mul_left, ← setLIntegral_univ, ← iUnion_anisoBox d r,
          lintegral_iUnion (measurableSet_anisoBox d r) (pairwiseDisjoint_anisoBox d r)]
        congr 1; refine tsum_congr fun m ↦ ?_
        exact setLIntegral_congr_fun (measurableSet_anisoBox d r m) fun y hy ↦ by
          rw [mem_anisoBox_iff.mp hy]

/-- Generic weighted Cauchy-Schwarz inequality on `ℝ≥0∞`:
`(∫⁻ w * f)² ≤ (∫⁻ w) * (∫⁻ w * f²)`. -/
private lemma lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w f : α → ℝ≥0∞} (hw : Measurable w) (hf : Measurable f) :
    (∫⁻ y, w y * f y ∂μ) ^ (2 : ℝ) ≤ (∫⁻ y, w y ∂μ) * ∫⁻ y, w y * f y ^ (2 : ℝ) ∂μ := by
  have hsplit : ∀ y, w y * f y = w y ^ (1 / (2 : ℝ)) * (w y ^ (1 / (2 : ℝ)) * f y) := fun y ↦ by
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
  simp_rw [hsplit]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun y ↦ w y ^ (1 / (2 : ℝ)))
    (g := fun y ↦ w y ^ (1 / (2 : ℝ)) * f y)
    (hw.pow_const _).aemeasurable ((hw.pow_const _).mul hf).aemeasurable
  have hpow := ENNReal.rpow_le_rpow hcs (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  have h1 : ∀ y, (w y ^ (1 / (2 : ℝ))) ^ (2 : ℝ) = w y := fun y ↦ by
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have h2 : ∀ y, (w y ^ (1 / (2 : ℝ)) * f y) ^ (2 : ℝ) = w y * f y ^ (2 : ℝ) := fun y ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h1]
  simpa only [Pi.mul_apply, h1, h2] using hpow

/-- **$L^2$ cancellation bound**: if `h ∈ L²` has mean `0` on every `r`-box and `r ≤ k`, then
`∫⁻ ‖G_k h‖ₑ² ≤ (6 d (2 e^(2π))^d 2^{-(k-r)})² * ∫⁻ ‖h‖ₑ²`. -/
public theorem lintegral_enorm_anisoGaussAvg_sq_le_of_box_mean_zero {d r k : ℕ} (hrk : r ≤ k)
    {h : (Fin d → ℝ) → ℂ} (hh : Measurable h) (hh2 : MemLp h 2 volume)
    (hzero : ∀ m : Fin d → ℤ, ∫ y in anisoBox d r m, h y = 0) :
    ∫⁻ x : Fin d → ℝ, ‖anisoGaussAvg d k h x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((6 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d *
          (2 : ℝ) ^ (-(k - r : ℤ))) ^ 2) *
        ∫⁻ y : Fin d → ℝ, ‖h y‖ₑ ^ (2 : ℝ) := by
  let C : ℝ := 6 * (d : ℝ) * (Real.exp (2 * Real.pi)) ^ d * (2 : ℝ) ^ (-(k - r : ℤ))
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  let K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞ := fun x y ↦
    ENNReal.ofReal (wideGaussKernel d k (anisoBoxCorner d r (anisoBoxIndex d r y) - x))
  have hK_meas : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ K p.1 p.2) := by
    have hc : Measurable (fun y : Fin d → ℝ ↦ anisoBoxCorner d r (anisoBoxIndex d r y)) :=
      (measurable_of_countable (anisoBoxCorner d r)).comp (measurable_anisoBoxIndex d r)
    exact ENNReal.measurable_ofReal.comp
      ((continuous_wideGaussKernel d k).measurable.comp
        ((hc.comp measurable_snd).sub measurable_fst))
  have hcol : ∀ y : Fin d → ℝ, ∫⁻ x : Fin d → ℝ, K x y = ENNReal.ofReal ((Real.sqrt 2) ^ d) := by
    intro y
    let y₀ := anisoBoxCorner d r (anisoBoxIndex d r y)
    have hneg : ∀ z, wideGaussKernel d k (-z) = wideGaussKernel d k z := fun z ↦ by
      simp [wideGaussKernel, neg_div]
    have hEq : (fun x ↦ K x y) = fun x ↦ ENNReal.ofReal (wideGaussKernel d k (x + (-y₀))) := by
      ext x; dsimp [K, y₀]; rw [← hneg]; congr 2; abel
    rw [hEq, lintegral_add_right_eq_self (fun z ↦ ENNReal.ofReal (wideGaussKernel d k z)) (-y₀),
      lintegral_wideGaussKernel]
  have hsq : ∀ x : Fin d → ℝ,
      (∫⁻ y : Fin d → ℝ, K x y * ‖h y‖ₑ) ^ (2 : ℝ) ≤
        ENNReal.ofReal ((2 * Real.sqrt 2) ^ d) * ∫⁻ y : Fin d → ℝ, K x y * ‖h y‖ₑ ^ (2 : ℝ) := by
    intro x
    have hKxm : Measurable (fun y : Fin d → ℝ ↦ K x y) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_wideGaussKernel d k).measurable.comp
          (((measurable_of_countable (anisoBoxCorner d r)).comp
            (measurable_anisoBoxIndex d r)).sub measurable_const))
    exact (lintegral_mul_sq_le hKxm hh.eNorm).trans
      (mul_le_mul' (lintegral_wideGaussKernel_boxCorner_le hrk x) le_rfl)
  have hconst_eq :
      ENNReal.ofReal C ^ (2 : ℝ) * ENNReal.ofReal ((2 * Real.sqrt 2) ^ d) *
          ENNReal.ofReal ((Real.sqrt 2) ^ d) =
        ENNReal.ofReal ((6 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d *
          (2 : ℝ) ^ (-(k - r : ℤ))) ^ 2) := by
    have hpow2 : ENNReal.ofReal C ^ (2 : ℝ) = ENNReal.ofReal C ^ 2 := by simp
    rw [hpow2, ← ENNReal.ofReal_pow hC_nn 2,
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsq2 : (2 * Real.sqrt 2) ^ d * (Real.sqrt 2) ^ d = (4 : ℝ) ^ d := by
      rw [← mul_pow, mul_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [mul_assoc (C ^ 2), hsq2]
    dsimp [C]
    have h4 : (4 : ℝ) ^ d = ((2 : ℝ) ^ d) ^ 2 := by
      rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num
    rw [h4, ← mul_pow]; congr 1; rw [mul_pow]; ring
  calc ∫⁻ x : Fin d → ℝ, ‖anisoGaussAvg d k h x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x : Fin d → ℝ, (ENNReal.ofReal C * ∫⁻ y : Fin d → ℝ, K x y * ‖h y‖ₑ) ^ (2 : ℝ) :=
        lintegral_mono fun x ↦
          ENNReal.rpow_le_rpow (enorm_anisoGaussAvg_le_lintegral_wideGaussKernel hrk hh2 hzero x)
            (by norm_num)
    _ ≤ ∫⁻ x : Fin d → ℝ,
          ENNReal.ofReal C ^ (2 : ℝ) *
            (ENNReal.ofReal ((2 * Real.sqrt 2) ^ d) *
              ∫⁻ y : Fin d → ℝ, K x y * ‖h y‖ₑ ^ (2 : ℝ)) :=
        lintegral_mono fun x ↦ by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          exact mul_le_mul_right (hsq x) _
    _ = ENNReal.ofReal C ^ (2 : ℝ) * ENNReal.ofReal ((2 * Real.sqrt 2) ^ d) *
          ∫⁻ x : Fin d → ℝ, ∫⁻ y : Fin d → ℝ, K x y * ‖h y‖ₑ ^ (2 : ℝ) := by
        simp_rw [← mul_assoc]
        exact lintegral_const_mul' _ _
          (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
            ENNReal.ofReal_ne_top)
    _ = ENNReal.ofReal C ^ (2 : ℝ) * ENNReal.ofReal ((2 * Real.sqrt 2) ^ d) *
          ∫⁻ y : Fin d → ℝ, (∫⁻ x : Fin d → ℝ, K x y) * ‖h y‖ₑ ^ (2 : ℝ) := by
        congr 1
        rw [lintegral_lintegral_swap
          (hK_meas.mul ((hh.eNorm.pow_const 2).comp measurable_snd)).aemeasurable]
        refine lintegral_congr fun y ↦ ?_
        exact lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)
    _ = ENNReal.ofReal ((6 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d *
          (2 : ℝ) ^ (-(k - r : ℤ))) ^ 2) * ∫⁻ y : Fin d → ℝ, ‖h y‖ₑ ^ (2 : ℝ) := by
        simp_rw [hcol]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, hconst_eq]

end CancellationEstimates

end MeasureTheory.ContinuousPolyVar
