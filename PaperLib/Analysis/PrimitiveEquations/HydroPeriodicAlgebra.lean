module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicBaroclinic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Periodic Fourier Algebra, Convolution, and Poincaré Bounds

This module develops the discrete Fourier algebra tools used across the periodic primitive equation
and $\varepsilon$-anisotropic Navier–Stokes proofs:

* `TauCeti.PDE.sobolevConst`: the $H^2 \hookrightarrow \ell^1$ embedding constant
  $\sum_{k \in \mathbb{Z}^3} (1 + |\omega_k|^2)^{-2}$.
* `TauCeti.PDE.fourierConv`: discrete convolution on $\mathbb{Z}^3$, with parity preservation,
  discrete Young $\ell^1 * \ell^2 \to \ell^2$, Peetre weight bounds, $H^0 \times H^2 \to H^0$ and
  $H^s$ Banach algebra ($s \ge 2$) estimates, and multiplication of periodic Fourier series.
* Weighted Fourier Cauchy–Schwarz, zero-mean Poincaré inequalities, Fourier skew-symmetry of
  constant-vector transport, and automatic barotropic divergence-freeness of admissible initial
  data.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal RealInnerProductSpace

/-! ### 1. $H^2 \hookrightarrow \ell^1$, discrete convolution, Young, and Banach algebra bounds -/

section FourierAlgebra

/-- The $H^2(\Omega) \hookrightarrow \ell^1(\mathbb{Z}^3)$ Sobolev embedding constant
$\sum_{k \in \mathbb{Z}^3} (1 + |\omega_k|^2)^{-2}$. -/
def sobolevConst (L₁ L₂ h : ℝ) : ℝ :=
  ∑' k : Mode3, (modeWeight L₁ L₂ h 2 k)⁻¹

theorem sobolevConst_def (L₁ L₂ h : ℝ) :
    sobolevConst L₁ L₂ h = ∑' k : Mode3, (modeWeight L₁ L₂ h 2 k)⁻¹ := rfl

theorem sobolevConst_pos {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    0 < sobolevConst L₁ L₂ h := by
  rw [sobolevConst_def]
  have hsum := summable_inv_modeWeight_two hL₁ hL₂ hh
  have h0 : 0 < (modeWeight L₁ L₂ h 2 0)⁻¹ := inv_pos.mpr (modeWeight_pos 2 0)
  exact lt_of_lt_of_le h0 (hsum.le_tsum 0 fun k _ ↦ inv_nonneg.mpr (modeWeight_pos 2 k).le)

theorem sobolevConst_nonneg (L₁ L₂ h : ℝ) : 0 ≤ sobolevConst L₁ L₂ h :=
  tsum_nonneg fun k ↦ inv_nonneg.mpr (modeWeight_pos 2 k).le

/-- Quantitative $H^2 \hookrightarrow \ell^1$ bound on periodic Fourier coefficients. -/
theorem tsum_norm_sq_le_sobolevConst_mul {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {a : Mode3 → ℂ}
    (ha : Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2)) :
    (∑' k : Mode3, ‖a k‖) ^ 2 ≤
      sobolevConst L₁ L₂ h * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2 := by
  have hinv := summable_inv_modeWeight_two hL₁ hL₂ hh
  have hl1 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh ha
  have hlim : Tendsto (fun N : ℕ ↦ (∑ k ∈ modeBox N, ‖a k‖) ^ 2) atTop
      (𝓝 ((∑' k : Mode3, ‖a k‖) ^ 2)) :=
    (tendsto_sum_modeBox hl1).pow 2
  refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
  have hcs : (∑ k ∈ modeBox N, ‖a k‖) ^ 2 ≤
      (∑ k ∈ modeBox N, (modeWeight L₁ L₂ h 2 k)⁻¹) *
        (∑ k ∈ modeBox N, modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2) := by
    have hrew : ∑ k ∈ modeBox N, ‖a k‖ =
        ∑ k ∈ modeBox N,
          Real.sqrt (modeWeight L₁ L₂ h 2 k)⁻¹ *
            (Real.sqrt (modeWeight L₁ L₂ h 2 k) * ‖a k‖) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hw : 0 < modeWeight L₁ L₂ h 2 k := modeWeight_pos 2 k
      rw [← mul_assoc, ← Real.sqrt_mul (inv_nonneg.mpr hw.le), inv_mul_cancel₀ hw.ne',
        Real.sqrt_one, one_mul]
    rw [hrew]
    refine (Finset.sum_mul_sq_le_sq_mul_sq (modeBox N) _ _).trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦
        Real.sq_sqrt (inv_nonneg.mpr (modeWeight_pos 2 k).le)
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (modeWeight_pos 2 k).le]
  have h1 : ∑ k ∈ modeBox N, (modeWeight L₁ L₂ h 2 k)⁻¹ ≤ sobolevConst L₁ L₂ h :=
    hinv.sum_le_tsum (modeBox N) fun k _ ↦ inv_nonneg.mpr (modeWeight_pos 2 k).le
  have h2 : ∑ k ∈ modeBox N, modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2 ≤
      ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2 :=
    ha.sum_le_tsum (modeBox N) fun k _ ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
  exact hcs.trans (mul_le_mul h1 h2
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
    (sobolevConst_nonneg L₁ L₂ h))

/-- Pointwise $L^\infty$ bound on `fourierEval` by the $\ell^1$ norm of its coefficients. -/
theorem abs_fourierEval_le_tsum_norm {L₁ L₂ h : ℝ} {a : Mode3 → ℂ}
    (ha : Summable (fun k : Mode3 ↦ ‖a k‖)) (x : EuclideanSpace ℝ (Fin 3)) :
    |fourierEval L₁ L₂ h a x| ≤ ∑' k : Mode3, ‖a k‖ := by
  rw [fourierEval_def]
  have hsum : Summable (fun k : Mode3 ↦ a k * perMode L₁ L₂ h k x) :=
    Summable.of_norm_bounded ha fun k ↦ by
      rw [norm_mul, norm_perMode, mul_one]
  calc |(∑' k : Mode3, a k * perMode L₁ L₂ h k x).re|
      ≤ ‖∑' k : Mode3, a k * perMode L₁ L₂ h k x‖ := Complex.abs_re_le_norm _
    _ ≤ ∑' k : Mode3, ‖a k * perMode L₁ L₂ h k x‖ := norm_tsum_le_tsum_norm hsum.norm
    _ = ∑' k : Mode3, ‖a k‖ := by
        refine tsum_congr fun k ↦ ?_
        rw [norm_mul, norm_perMode, mul_one]

/-- Pointwise $L^\infty$ bound on `fourierEval` in terms of the $H^2$ Fourier norm. -/
theorem sq_fourierEval_le_sobolevConst_mul {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {a : Mode3 → ℂ}
    (ha : Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2))
    (x : EuclideanSpace ℝ (Fin 3)) :
    fourierEval L₁ L₂ h a x ^ 2 ≤
      sobolevConst L₁ L₂ h * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2 := by
  have hl1 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh ha
  calc fourierEval L₁ L₂ h a x ^ 2
      = |fourierEval L₁ L₂ h a x| ^ 2 := (sq_abs _).symm
    _ ≤ (∑' k : Mode3, ‖a k‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_fourierEval_le_tsum_norm hl1 x) 2
    _ ≤ sobolevConst L₁ L₂ h * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2 :=
        tsum_norm_sq_le_sobolevConst_mul hL₁ hL₂ hh ha

/-- Discrete convolution $(a * b)_k = \sum_{m \in \mathbb{Z}^3} a_m b_{k - m}$ on Fourier modes. -/
def fourierConv (a b : Mode3 → ℂ) (k : Mode3) : ℂ :=
  ∑' m : Mode3, a m * b (k - m)

theorem fourierConv_def (a b : Mode3 → ℂ) (k : Mode3) :
    fourierConv a b k = ∑' m : Mode3, a m * b (k - m) := rfl

@[simp] theorem fourierConv_zero_left (b : Mode3 → ℂ) (k : Mode3) :
    fourierConv 0 b k = 0 := by
  simp [fourierConv_def]

@[simp] theorem fourierConv_zero_right (a : Mode3 → ℂ) (k : Mode3) :
    fourierConv a 0 k = 0 := by
  simp [fourierConv_def]

theorem fourierConv_comm (a b : Mode3 → ℂ) (k : Mode3) :
    fourierConv a b k = fourierConv b a k := by
  rw [fourierConv_def, fourierConv_def]
  have heq : (fun m : Mode3 ↦ a m * b (k - m)) =
      (fun n : Mode3 ↦ b n * a (k - n)) ∘ (Equiv.subLeft k) := by
    ext m; simp [mul_comm]
  rw [heq]
  exact (Equiv.subLeft k).tsum_eq (fun n : Mode3 ↦ b n * a (k - n))

theorem fourierConv_herm {a b : Mode3 → ℂ}
    (ha : ∀ k, a (-k) = starRingEnd ℂ (a k)) (hb : ∀ k, b (-k) = starRingEnd ℂ (b k))
    (k : Mode3) : fourierConv a b (-k) = starRingEnd ℂ (fourierConv a b k) := by
  rw [fourierConv_def, fourierConv_def, Complex.conj_tsum]
  have heq : (fun m : Mode3 ↦ a m * b (-k - m)) =
      fun m ↦ starRingEnd ℂ (a ((Equiv.neg Mode3) m) * b (k - (Equiv.neg Mode3) m)) := by
    ext m
    simp only [Equiv.neg_apply, map_mul, ← ha, ← hb, neg_neg]
    congr 2; abel
  rw [heq]
  exact (Equiv.neg Mode3).tsum_eq (fun m : Mode3 ↦ starRingEnd ℂ (a m * b (k - m)))

private def modeVertReflectEquiv : Mode3 ≃ Mode3 where
  toFun := modeVertReflect
  invFun := modeVertReflect
  left_inv := modeVertReflect_invol
  right_inv := modeVertReflect_invol

private lemma modeVertReflect_sub (k m : Mode3) :
    modeVertReflect (k - m) = modeVertReflect k - modeVertReflect m := by
  ext j
  fin_cases j
  · change modeVertReflect (k - m) 0 = modeVertReflect k 0 - modeVertReflect m 0
    rw [modeVertReflect_zero, modeVertReflect_zero, modeVertReflect_zero, Pi.sub_apply]
  · change modeVertReflect (k - m) 1 = modeVertReflect k 1 - modeVertReflect m 1
    rw [modeVertReflect_one, modeVertReflect_one, modeVertReflect_one, Pi.sub_apply]
  · change modeVertReflect (k - m) 2 = modeVertReflect k 2 - modeVertReflect m 2
    rw [modeVertReflect_two, modeVertReflect_two, modeVertReflect_two, Pi.sub_apply]
    ring

theorem fourierConv_even_even {a b : Mode3 → ℂ}
    (ha : ∀ k, a (modeVertReflect k) = a k) (hb : ∀ k, b (modeVertReflect k) = b k)
    (k : Mode3) : fourierConv a b (modeVertReflect k) = fourierConv a b k := by
  rw [fourierConv_def, fourierConv_def]
  have heq : (fun m : Mode3 ↦ a m * b (modeVertReflect k - m)) =
      fun m ↦ a (modeVertReflectEquiv m) * b (k - modeVertReflectEquiv m) := by
    ext m
    simp only [modeVertReflectEquiv, Equiv.coe_fn_mk, ha]
    have hsub : k - modeVertReflect m = modeVertReflect (modeVertReflect k - m) := by
      rw [modeVertReflect_sub, modeVertReflect_invol]
    rw [hsub, hb]
  rw [heq]
  exact modeVertReflectEquiv.tsum_eq (fun m ↦ a m * b (k - m))

theorem fourierConv_odd_odd {a b : Mode3 → ℂ}
    (ha : ∀ k, a (modeVertReflect k) = -a k) (hb : ∀ k, b (modeVertReflect k) = -b k)
    (k : Mode3) : fourierConv a b (modeVertReflect k) = fourierConv a b k := by
  rw [fourierConv_def, fourierConv_def]
  have heq : (fun m : Mode3 ↦ a m * b (modeVertReflect k - m)) =
      fun m ↦ a (modeVertReflectEquiv m) * b (k - modeVertReflectEquiv m) := by
    ext m
    simp only [modeVertReflectEquiv, Equiv.coe_fn_mk, ha]
    have hsub : k - modeVertReflect m = modeVertReflect (modeVertReflect k - m) := by
      rw [modeVertReflect_sub, modeVertReflect_invol]
    rw [hsub, hb, neg_mul_neg]
  rw [heq]
  exact modeVertReflectEquiv.tsum_eq (fun m ↦ a m * b (k - m))

theorem fourierConv_even_odd {a b : Mode3 → ℂ}
    (ha : ∀ k, a (modeVertReflect k) = a k) (hb : ∀ k, b (modeVertReflect k) = -b k)
    (k : Mode3) : fourierConv a b (modeVertReflect k) = -fourierConv a b k := by
  rw [fourierConv_def, fourierConv_def, ← tsum_neg]
  have heq : (fun m : Mode3 ↦ a m * b (modeVertReflect k - m)) =
      fun m ↦ -(a (modeVertReflectEquiv m) * b (k - modeVertReflectEquiv m)) := by
    ext m
    simp only [modeVertReflectEquiv, Equiv.coe_fn_mk, ha]
    have hsub : k - modeVertReflect m = modeVertReflect (modeVertReflect k - m) := by
      rw [modeVertReflect_sub, modeVertReflect_invol]
    rw [hsub, hb, mul_neg, neg_neg]
  rw [heq]
  exact modeVertReflectEquiv.tsum_eq (fun m ↦ -(a m * b (k - m)))

/-- Pointwise norm of a real nonnegative discrete convolution on `Mode3`: discrete Young
$\ell^1 * \ell^2 \to \ell^2$ without `summable_prod_of_nonneg`. -/
theorem summable_and_tsum_sq_conv_nonneg_le {u v : Mode3 → ℝ}
    (hu0 : ∀ m, 0 ≤ u m) (hv0 : ∀ m, 0 ≤ v m)
    (hu : Summable u) (hv : Summable (fun m ↦ v m ^ 2)) :
    (∀ k, Summable (fun m ↦ u m * v (k - m))) ∧
    Summable (fun k ↦ (∑' m, u m * v (k - m)) ^ 2) ∧
    (∑' k, (∑' m, u m * v (k - m)) ^ 2) ≤ (∑' m, u m) ^ 2 * ∑' n, v n ^ 2 := by
  have hvb : ∀ n, v n ^ 2 ≤ ∑' m, v m ^ 2 := fun n ↦
    hv.le_tsum n fun _ _ ↦ sq_nonneg _
  have hv_le : ∀ n, v n ≤ Real.sqrt (∑' m, v m ^ 2) := fun n ↦ by
    have := Real.sqrt_le_sqrt (hvb n)
    rwa [Real.sqrt_sq (hv0 n)] at this
  have hsum1 : ∀ k, Summable (fun m ↦ u m * v (k - m)) := fun k ↦
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hu0 m) (hv0 _))
      (fun m ↦ mul_le_mul_of_nonneg_left (hv_le _) (hu0 m))
      (hu.mul_right _)
  have hsum2 : ∀ k, Summable (fun m ↦ u m * v (k - m) ^ 2) := fun k ↦
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hu0 m) (sq_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_left (hvb _) (hu0 m))
      (hu.mul_right _)
  have hpt : ∀ k, (∑' m, u m * v (k - m)) ^ 2 ≤
      (∑' m, u m) * ∑' m, u m * v (k - m) ^ 2 := fun k ↦ by
    have hlim : Tendsto (fun M : ℕ ↦ (∑ m ∈ modeBox M, u m * v (k - m)) ^ 2) atTop
        (𝓝 ((∑' m, u m * v (k - m)) ^ 2)) :=
      (tendsto_sum_modeBox (hsum1 k)).pow 2
    refine le_of_tendsto hlim (Eventually.of_forall fun M ↦ ?_)
    have hcs : (∑ m ∈ modeBox M, u m * v (k - m)) ^ 2 ≤
        (∑ m ∈ modeBox M, u m) * (∑ m ∈ modeBox M, u m * v (k - m) ^ 2) := by
      have hrew : ∑ m ∈ modeBox M, u m * v (k - m) =
          ∑ m ∈ modeBox M, Real.sqrt (u m) * (Real.sqrt (u m) * v (k - m)) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hu0 m)]
      rw [hrew]
      refine (Finset.sum_mul_sq_le_sq_mul_sq (modeBox M) _ _).trans_eq ?_
      congr 1
      · exact Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (hu0 m)
      · exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, Real.sq_sqrt (hu0 m)]
    exact hcs.trans (mul_le_mul
      (hu.sum_le_tsum (modeBox M) fun m _ ↦ hu0 m)
      ((hsum2 k).sum_le_tsum (modeBox M) fun m _ ↦ mul_nonneg (hu0 m) (sq_nonneg _))
      (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hu0 m) (sq_nonneg _))
      (tsum_nonneg hu0))
  have hfin : ∀ s : Finset Mode3,
      ∑ k ∈ s, (∑' m, u m * v (k - m)) ^ 2 ≤ (∑' m, u m) ^ 2 * ∑' n, v n ^ 2 := fun s ↦ by
    have hstep1 : ∑ k ∈ s, (∑' m, u m * v (k - m)) ^ 2 ≤
        (∑' m, u m) * ∑ k ∈ s, ∑' m, u m * v (k - m) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ hpt k
    have hswap : ∑ k ∈ s, ∑' m, u m * v (k - m) ^ 2 =
        ∑' m, u m * ∑ k ∈ s, v (k - m) ^ 2 := by
      rw [← Summable.tsum_finsetSum (fun k _ ↦ hsum2 k)]
      exact tsum_congr fun m ↦ (Finset.mul_sum s _ _).symm
    have hinner : ∀ m, u m * ∑ k ∈ s, v (k - m) ^ 2 ≤ u m * ∑' n, v n ^ 2 := fun m ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (hu0 m)
      have hinj : Function.Injective (fun k : Mode3 ↦ k - m) := fun k₁ k₂ h ↦ sub_left_inj.mp h
      rw [← Finset.sum_image (f := fun n ↦ v n ^ 2) (fun _ _ _ _ h ↦ hinj h)]
      exact hv.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    have hstep2 : ∑' m, u m * ∑ k ∈ s, v (k - m) ^ 2 ≤ (∑' m, u m) * ∑' n, v n ^ 2 := by
      calc ∑' m, u m * ∑ k ∈ s, v (k - m) ^ 2
          ≤ ∑' m, u m * ∑' n, v n ^ 2 :=
            Summable.tsum_le_tsum hinner
              (Summable.of_nonneg_of_le
                (fun m ↦ mul_nonneg (hu0 m) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
                hinner (hu.mul_right _))
              (hu.mul_right _)
        _ = (∑' m, u m) * ∑' n, v n ^ 2 := tsum_mul_right
    calc ∑ k ∈ s, (∑' m, u m * v (k - m)) ^ 2
        ≤ (∑' m, u m) * ∑' m, u m * ∑ k ∈ s, v (k - m) ^ 2 := by rwa [← hswap]
      _ ≤ (∑' m, u m) * ((∑' m, u m) * ∑' n, v n ^ 2) :=
          mul_le_mul_of_nonneg_left hstep2 (tsum_nonneg hu0)
      _ = (∑' m, u m) ^ 2 * ∑' n, v n ^ 2 := by ring
  have hsumm : Summable (fun k ↦ (∑' m, u m * v (k - m)) ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum1, hsumm, hsumm.tsum_le_of_sum_le hfin⟩

/-- Discrete Young inequality $\ell^1 * \ell^2 \to \ell^2$ for complex Fourier convolution. -/
theorem summable_and_tsum_sq_fourierConv_l1_l2 {a b : Mode3 → ℂ}
    (ha : Summable (fun m : Mode3 ↦ ‖a m‖))
    (hb : Summable (fun m : Mode3 ↦ ‖b m‖ ^ 2)) :
    (∀ k, Summable (fun m : Mode3 ↦ a m * b (k - m))) ∧
    Summable (fun k : Mode3 ↦ ‖fourierConv a b k‖ ^ 2) ∧
    (∑' k : Mode3, ‖fourierConv a b k‖ ^ 2) ≤
      (∑' m : Mode3, ‖a m‖) ^ 2 * ∑' n : Mode3, ‖b n‖ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := summable_and_tsum_sq_conv_nonneg_le
    (fun m ↦ norm_nonneg (a m)) (fun m ↦ norm_nonneg (b m)) ha hb
  have hsum_c : ∀ k, Summable (fun m : Mode3 ↦ a m * b (k - m)) := fun k ↦
    Summable.of_norm (by simpa only [norm_mul] using h1 k)
  have hpt : ∀ k, ‖fourierConv a b k‖ ^ 2 ≤ (∑' m, ‖a m‖ * ‖b (k - m)‖) ^ 2 := fun k ↦ by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [fourierConv_def]
    calc ‖∑' m, a m * b (k - m)‖
        ≤ ∑' m, ‖a m * b (k - m)‖ := norm_tsum_le_tsum_norm (hsum_c k).norm
      _ = ∑' m, ‖a m‖ * ‖b (k - m)‖ := tsum_congr fun m ↦ norm_mul _ _
  have hsumm : Summable (fun k : Mode3 ↦ ‖fourierConv a b k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt h2
  exact ⟨hsum_c, hsumm, (hsumm.tsum_le_tsum hpt h2).trans h3⟩

/-- $H^2 \times L^2 \to L^2$ Fourier convolution estimate. -/
theorem summable_and_tsum_sq_fourierConv_h2_l2 {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {a b : Mode3 → ℂ}
    (ha : Summable (fun m : Mode3 ↦ modeWeight L₁ L₂ h 2 m * ‖a m‖ ^ 2))
    (hb : Summable (fun m : Mode3 ↦ ‖b m‖ ^ 2)) :
    Summable (fun k : Mode3 ↦ ‖fourierConv a b k‖ ^ 2) ∧
    (∑' k : Mode3, ‖fourierConv a b k‖ ^ 2) ≤
      sobolevConst L₁ L₂ h *
        (∑' m : Mode3, modeWeight L₁ L₂ h 2 m * ‖a m‖ ^ 2) *
        (∑' n : Mode3, ‖b n‖ ^ 2) := by
  have hal1 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh ha
  obtain ⟨_, hsumm, hle⟩ := summable_and_tsum_sq_fourierConv_l1_l2 hal1 hb
  refine ⟨hsumm, hle.trans (mul_le_mul_of_nonneg_right
    (tsum_norm_sq_le_sobolevConst_mul hL₁ hL₂ hh ha) (tsum_nonneg fun _ ↦ sq_nonneg _))⟩

/-! ### 2. Peetre weight inequalities and $H^s$ Banach algebra ($s \ge 2$) -/

theorem modeFreqSq_add_le {L₁ L₂ h : ℝ} (m n : Mode3) :
    modeFreqSq L₁ L₂ h (m + n) ≤ 2 * (modeFreqSq L₁ L₂ h m + modeFreqSq L₁ L₂ h n) := by
  have hcoord : ∀ j : Fin 3,
      modeFreq L₁ L₂ h (m + n) j = modeFreq L₁ L₂ h m j + modeFreq L₁ L₂ h n j := fun j ↦ by
    rw [modeFreq_def, modeFreq_def, modeFreq_def, Pi.add_apply, Int.cast_add]; ring
  rw [modeFreqSq_def, modeFreqSq_def, modeFreqSq_def, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [hcoord j]
  nlinarith [sq_nonneg (modeFreq L₁ L₂ h m j - modeFreq L₁ L₂ h n j)]

theorem modeWeight_one_add_le {L₁ L₂ h : ℝ} (m n : Mode3) :
    modeWeight L₁ L₂ h 1 (m + n) ≤
      2 * (modeWeight L₁ L₂ h 1 m + modeWeight L₁ L₂ h 1 n) := by
  simp only [modeWeight_def, pow_one]
  linarith [modeFreqSq_add_le (L₁ := L₁) (L₂ := L₂) (h := h) m n]

theorem modeWeight_add_le {L₁ L₂ h : ℝ} (s : ℕ) (m n : Mode3) :
    modeWeight L₁ L₂ h s (m + n) ≤
      4 ^ s * (modeWeight L₁ L₂ h s m + modeWeight L₁ L₂ h s n) := by
  have h1 : modeWeight L₁ L₂ h 1 (m + n) ≤
      2 * (modeWeight L₁ L₂ h 1 m + modeWeight L₁ L₂ h 1 n) := modeWeight_one_add_le m n
  have h1s : ∀ k, modeWeight L₁ L₂ h s k = (modeWeight L₁ L₂ h 1 k) ^ s := fun k ↦ by
    simp only [modeWeight_def, pow_one]
  rw [h1s (m + n), h1s m, h1s n]
  have hpow : (modeWeight L₁ L₂ h 1 m + modeWeight L₁ L₂ h 1 n) ^ s ≤
      2 ^ s * (modeWeight L₁ L₂ h 1 m ^ s + modeWeight L₁ L₂ h 1 n ^ s) := by
    have hmax : modeWeight L₁ L₂ h 1 m + modeWeight L₁ L₂ h 1 n ≤
        2 * max (modeWeight L₁ L₂ h 1 m) (modeWeight L₁ L₂ h 1 n) := by
      linarith [le_max_left (modeWeight L₁ L₂ h 1 m) (modeWeight L₁ L₂ h 1 n),
        le_max_right (modeWeight L₁ L₂ h 1 m) (modeWeight L₁ L₂ h 1 n)]
    have hm_pos : 0 < modeWeight L₁ L₂ h 1 m := modeWeight_pos 1 m
    have hn_pos : 0 < modeWeight L₁ L₂ h 1 n := modeWeight_pos 1 n
    calc (modeWeight L₁ L₂ h 1 m + modeWeight L₁ L₂ h 1 n) ^ s
        ≤ (2 * max (modeWeight L₁ L₂ h 1 m) (modeWeight L₁ L₂ h 1 n)) ^ s :=
          pow_le_pow_left₀ (by linarith) hmax s
      _ = 2 ^ s * (max (modeWeight L₁ L₂ h 1 m) (modeWeight L₁ L₂ h 1 n)) ^ s := mul_pow _ _ s
      _ ≤ 2 ^ s * (modeWeight L₁ L₂ h 1 m ^ s + modeWeight L₁ L₂ h 1 n ^ s) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total (modeWeight L₁ L₂ h 1 m) (modeWeight L₁ L₂ h 1 n) with hle | hle
          · rw [max_eq_right hle]
            linarith [pow_nonneg hm_pos.le s]
          · rw [max_eq_left hle]
            linarith [pow_nonneg hn_pos.le s]
  calc (modeWeight L₁ L₂ h 1 (m + n)) ^ s
      ≤ (2 * (modeWeight L₁ L₂ h 1 m + modeWeight L₁ L₂ h 1 n)) ^ s :=
        pow_le_pow_left₀ (modeWeight_pos 1 (m + n)).le h1 s
    _ = 2 ^ s * (modeWeight L₁ L₂ h 1 m + modeWeight L₁ L₂ h 1 n) ^ s := mul_pow _ _ s
    _ ≤ 2 ^ s * (2 ^ s * (modeWeight L₁ L₂ h 1 m ^ s + modeWeight L₁ L₂ h 1 n ^ s)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 4 ^ s * (modeWeight L₁ L₂ h 1 m ^ s + modeWeight L₁ L₂ h 1 n ^ s) := by
        rw [← mul_assoc, ← mul_pow]; norm_num

/-- Monotonicity of Fourier Sobolev weights in regularity order `s ≤ t`. -/
theorem modeWeight_mono_order {L₁ L₂ h : ℝ} {s t : ℕ} (hst : s ≤ t) (k : Mode3) :
    modeWeight L₁ L₂ h s k ≤ modeWeight L₁ L₂ h t k := by
  rw [modeWeight_def, modeWeight_def]
  exact pow_le_pow_right₀ (by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]) hst

theorem summable_modeWeight_mono {L₁ L₂ h : ℝ} {s t : ℕ} (hst : s ≤ t) {a : Mode3 → ℂ}
    (ha : Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h t k * ‖a k‖ ^ 2)) :
    Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos s k).le (sq_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_right (modeWeight_mono_order hst k) (sq_nonneg _)) ha

theorem tsum_modeWeight_mono {L₁ L₂ h : ℝ} {s t : ℕ} (hst : s ≤ t) {a : Mode3 → ℂ}
    (ha : Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h t k * ‖a k‖ ^ 2)) :
    (∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2) ≤
      ∑' k : Mode3, modeWeight L₁ L₂ h t k * ‖a k‖ ^ 2 :=
  (summable_modeWeight_mono hst ha).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_right (modeWeight_mono_order hst k) (sq_nonneg _)) ha

/-- Moser / tame $H^s$ convolution bound for all $s \ge 2$:
$\|a * b\|_{H^s}^2 \le 2 \cdot 4^s C_{\mathrm{Sob}}
  (\|a\|_{H^s}^2 \|b\|_{H^2}^2 + \|a\|_{H^2}^2 \|b\|_{H^s}^2)$. -/
theorem summable_and_tsum_modeWeight_fourierConv_tame {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {s : ℕ} (hs : 2 ≤ s)
    {a b : Mode3 → ℂ}
    (ha : Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2))
    (hb : Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h s k * ‖b k‖ ^ 2)) :
    Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h s k * ‖fourierConv a b k‖ ^ 2) ∧
    (∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖fourierConv a b k‖ ^ 2) ≤
      2 * (4 : ℝ) ^ s * sobolevConst L₁ L₂ h *
        ((∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2) *
          (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖b k‖ ^ 2) +
         (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2) *
          (∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖b k‖ ^ 2)) := by
  have ha2 := summable_modeWeight_mono hs ha
  have hb2 := summable_modeWeight_mono hs hb
  have hal1 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh ha2
  have hbl1 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hb2
  let wa : Mode3 → ℝ := fun m ↦ Real.sqrt (modeWeight L₁ L₂ h s m) * ‖a m‖
  let wb : Mode3 → ℝ := fun m ↦ Real.sqrt (modeWeight L₁ L₂ h s m) * ‖b m‖
  have hwa2 : Summable (fun m ↦ wa m ^ 2) := by
    convert ha using 1; ext m; dsimp [wa]; rw [mul_pow, Real.sq_sqrt (modeWeight_pos s m).le]
  have hwb2 : Summable (fun m ↦ wb m ^ 2) := by
    convert hb using 1; ext m; dsimp [wb]; rw [mul_pow, Real.sq_sqrt (modeWeight_pos s m).le]
  obtain ⟨h1a, h2a, h3a⟩ := summable_and_tsum_sq_conv_nonneg_le
    (fun m ↦ norm_nonneg (b m)) (fun m ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    hbl1 hwa2
  obtain ⟨h1b, h2b, h3b⟩ := summable_and_tsum_sq_conv_nonneg_le
    (fun m ↦ norm_nonneg (a m)) (fun m ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    hal1 hwb2
  have hconv_sum : ∀ k, Summable (fun m ↦ a m * b (k - m)) := fun k ↦
    (summable_and_tsum_sq_fourierConv_l1_l2 hal1
      (by simpa [modeWeight_def] using summable_modeWeight_mono (Nat.zero_le s) hb)).1 k
  have hpt : ∀ k, modeWeight L₁ L₂ h s k * ‖fourierConv a b k‖ ^ 2 ≤
      2 * (4 : ℝ) ^ s * ((∑' m, ‖b m‖ * wa (k - m)) ^ 2 + (∑' m, ‖a m‖ * wb (k - m)) ^ 2) := by
    intro k
    have hsqrt_le : Real.sqrt (modeWeight L₁ L₂ h s k) * ‖fourierConv a b k‖ ≤
        (2 : ℝ) ^ s * ((∑' m, ‖b m‖ * wa (k - m)) + (∑' m, ‖a m‖ * wb (k - m))) := by
      have htri : ‖fourierConv a b k‖ ≤ ∑' m, ‖a m‖ * ‖b (k - m)‖ := by
        rw [fourierConv_def]
        exact (norm_tsum_le_tsum_norm (hconv_sum k).norm).trans_eq
          (tsum_congr fun m ↦ norm_mul _ _)
      have hterm : ∀ m, Real.sqrt (modeWeight L₁ L₂ h s k) * (‖a m‖ * ‖b (k - m)‖) ≤
          (2 : ℝ) ^ s * (wa m * ‖b (k - m)‖ + ‖a m‖ * wb (k - m)) := fun m ↦ by
        have hw := modeWeight_add_le (L₁ := L₁) (L₂ := L₂) (h := h) s m (k - m)
        rw [add_sub_cancel] at hw
        have hsq : Real.sqrt (modeWeight L₁ L₂ h s k) ≤
            (2 : ℝ) ^ s * (Real.sqrt (modeWeight L₁ L₂ h s m) +
              Real.sqrt (modeWeight L₁ L₂ h s (k - m))) := by
          have h4 : Real.sqrt ((4 : ℝ) ^ s) = (2 : ℝ) ^ s := by
            rw [show (4 : ℝ) ^ s = ((2 : ℝ) ^ s) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
              Real.sqrt_sq (by positivity)]
          have hsqrt_add : Real.sqrt (modeWeight L₁ L₂ h s m + modeWeight L₁ L₂ h s (k - m)) ≤
              Real.sqrt (modeWeight L₁ L₂ h s m) + Real.sqrt (modeWeight L₁ L₂ h s (k - m)) := by
            refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
            nlinarith [Real.sq_sqrt (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) s m).le,
              Real.sq_sqrt (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) s (k - m)).le,
              Real.sqrt_nonneg (modeWeight L₁ L₂ h s m),
              Real.sqrt_nonneg (modeWeight L₁ L₂ h s (k - m))]
          calc Real.sqrt (modeWeight L₁ L₂ h s k)
              ≤ Real.sqrt ((4 : ℝ) ^ s *
                  (modeWeight L₁ L₂ h s m + modeWeight L₁ L₂ h s (k - m))) := Real.sqrt_le_sqrt hw
            _ = (2 : ℝ) ^ s *
                  Real.sqrt (modeWeight L₁ L₂ h s m + modeWeight L₁ L₂ h s (k - m)) := by
                rw [Real.sqrt_mul (by positivity), h4]
            _ ≤ (2 : ℝ) ^ s * (Real.sqrt (modeWeight L₁ L₂ h s m) +
                  Real.sqrt (modeWeight L₁ L₂ h s (k - m))) :=
                mul_le_mul_of_nonneg_left hsqrt_add (by positivity)
        calc Real.sqrt (modeWeight L₁ L₂ h s k) * (‖a m‖ * ‖b (k - m)‖)
            ≤ (2 : ℝ) ^ s * (Real.sqrt (modeWeight L₁ L₂ h s m) +
                Real.sqrt (modeWeight L₁ L₂ h s (k - m))) * (‖a m‖ * ‖b (k - m)‖) :=
              mul_le_mul_of_nonneg_right hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = (2 : ℝ) ^ s * (wa m * ‖b (k - m)‖ + ‖a m‖ * wb (k - m)) := by dsimp [wa, wb]; ring
      have hcomm : (∑' m, wa m * ‖b (k - m)‖) = ∑' m, ‖b m‖ * wa (k - m) := by
        have heq : (fun m : Mode3 ↦ wa m * ‖b (k - m)‖) =
            fun m ↦ ‖b ((Equiv.subLeft k) m)‖ * wa (k - (Equiv.subLeft k) m) := by
          ext m; simp [mul_comm]
        rw [heq]; exact (Equiv.subLeft k).tsum_eq (fun n : Mode3 ↦ ‖b n‖ * wa (k - n))
      have h1a' : Summable (fun m ↦ wa m * ‖b (k - m)‖) := by
        have heq : (fun m : Mode3 ↦ wa m * ‖b (k - m)‖) =
            (fun n : Mode3 ↦ ‖b n‖ * wa (k - n)) ∘ (Equiv.subLeft k) := by
          ext m; simp [mul_comm]
        rw [heq]; exact (h1a k).comp_injective (Equiv.subLeft k).injective
      have hsum_lhs : Summable (fun m ↦
          Real.sqrt (modeWeight L₁ L₂ h s k) * (‖a m‖ * ‖b (k - m)‖)) :=
        (Summable.of_nonneg_of_le
          (fun m ↦ mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
          hterm ((h1a'.add (h1b k)).mul_left _))
      calc Real.sqrt (modeWeight L₁ L₂ h s k) * ‖fourierConv a b k‖
          ≤ Real.sqrt (modeWeight L₁ L₂ h s k) * ∑' m, ‖a m‖ * ‖b (k - m)‖ :=
            mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)
        _ = ∑' m, Real.sqrt (modeWeight L₁ L₂ h s k) * (‖a m‖ * ‖b (k - m)‖) := tsum_mul_left.symm
        _ ≤ ∑' m, (2 : ℝ) ^ s * (wa m * ‖b (k - m)‖ + ‖a m‖ * wb (k - m)) :=
            hsum_lhs.tsum_le_tsum hterm ((h1a'.add (h1b k)).mul_left _)
        _ = (2 : ℝ) ^ s * ((∑' m, ‖b m‖ * wa (k - m)) + ∑' m, ‖a m‖ * wb (k - m)) := by
            rw [tsum_mul_left, h1a'.tsum_add (h1b k), hcomm]
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hsqrt_le 2
    rw [mul_pow, Real.sq_sqrt (modeWeight_pos s k).le, mul_pow,
      show ((2 : ℝ) ^ s) ^ 2 = (4 : ℝ) ^ s by rw [← pow_mul, mul_comm, pow_mul]; norm_num] at hsq
    refine hsq.trans ?_
    nlinarith [sq_nonneg ((∑' m, ‖b m‖ * wa (k - m)) - (∑' m, ‖a m‖ * wb (k - m))),
      pow_nonneg (show (0 : ℝ) ≤ 4 by norm_num) s]
  have hrhs_sum : Summable (fun k ↦ 2 * (4 : ℝ) ^ s *
      ((∑' m, ‖b m‖ * wa (k - m)) ^ 2 + (∑' m, ‖a m‖ * wb (k - m)) ^ 2)) :=
    (h2a.add h2b).mul_left _
  have hsumm := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (modeWeight_pos s k).le (sq_nonneg _)) hpt hrhs_sum
  refine ⟨hsumm, ?_⟩
  have hwa_eq : (∑' n, wa n ^ 2) = ∑' k, modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2 :=
    tsum_congr fun m ↦ by dsimp [wa]; rw [mul_pow, Real.sq_sqrt (modeWeight_pos s m).le]
  have hwb_eq : (∑' n, wb n ^ 2) = ∑' k, modeWeight L₁ L₂ h s k * ‖b k‖ ^ 2 :=
    tsum_congr fun m ↦ by dsimp [wb]; rw [mul_pow, Real.sq_sqrt (modeWeight_pos s m).le]
  calc ∑' k, modeWeight L₁ L₂ h s k * ‖fourierConv a b k‖ ^ 2
      ≤ ∑' k, 2 * (4 : ℝ) ^ s *
          ((∑' m, ‖b m‖ * wa (k - m)) ^ 2 + (∑' m, ‖a m‖ * wb (k - m)) ^ 2) :=
        hsumm.tsum_le_tsum hpt hrhs_sum
    _ = 2 * (4 : ℝ) ^ s * ((∑' k, (∑' m, ‖b m‖ * wa (k - m)) ^ 2) +
          (∑' k, (∑' m, ‖a m‖ * wb (k - m)) ^ 2)) := by
        rw [tsum_mul_left, h2a.tsum_add h2b]
    _ ≤ 2 * (4 : ℝ) ^ s * ((∑' m, ‖b m‖) ^ 2 * (∑' n, wa n ^ 2) +
          (∑' m, ‖a m‖) ^ 2 * (∑' n, wb n ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add h3a h3b) (by positivity)
    _ ≤ 2 * (4 : ℝ) ^ s *
          ((sobolevConst L₁ L₂ h * ∑' k, modeWeight L₁ L₂ h 2 k * ‖b k‖ ^ 2) *
            (∑' k, modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2) +
          (sobolevConst L₁ L₂ h * ∑' k, modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2) *
            (∑' k, modeWeight L₁ L₂ h s k * ‖b k‖ ^ 2)) := by
        rw [hwa_eq, hwb_eq]
        refine mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right (tsum_norm_sq_le_sobolevConst_mul hL₁ hL₂ hh hb2)
            (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos s k).le (sq_nonneg _)))
          (mul_le_mul_of_nonneg_right (tsum_norm_sq_le_sobolevConst_mul hL₁ hL₂ hh ha2)
            (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos s k).le (sq_nonneg _)))) (by positivity)
    _ = 2 * (4 : ℝ) ^ s * sobolevConst L₁ L₂ h *
          ((∑' k, modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2) *
            (∑' k, modeWeight L₁ L₂ h 2 k * ‖b k‖ ^ 2) +
           (∑' k, modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2) *
            (∑' k, modeWeight L₁ L₂ h s k * ‖b k‖ ^ 2)) := by ring

/-- $H^2$ Banach algebra inequality in Fourier space. -/
theorem summable_and_tsum_modeWeight_two_fourierConv {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {a b : Mode3 → ℂ}
    (ha : Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2))
    (hb : Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖b k‖ ^ 2)) :
    Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖fourierConv a b k‖ ^ 2) ∧
    (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖fourierConv a b k‖ ^ 2) ≤
      64 * sobolevConst L₁ L₂ h *
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2) *
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖b k‖ ^ 2) := by
  obtain ⟨hs, hle⟩ := summable_and_tsum_modeWeight_fourierConv_tame hL₁ hL₂ hh le_rfl ha hb
  refine ⟨hs, hle.trans_eq ?_⟩
  ring

/-! ### 3. Multiplication of periodic functions and Fourier coefficients -/

/-- Fourier coefficients of a product $f \cdot g$ ($f \in L^2$, $g \in H^2_{\mathrm{per}}$) equal
the discrete convolution of their Fourier coefficients. -/
theorem perFourierCoeff_mul_of_h2 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hg : MemPeriodicDomainHk L₁ L₂ h 2 g) (hg_per : IsBoxPeriodic L₁ L₂ h g) (k : Mode3) :
    perFourierCoeff L₁ L₂ h (fun x ↦ f x * g x) k =
      fourierConv (perFourierCoeff L₁ L₂ h f) (perFourierCoeff L₁ L₂ h g) k := by
  let a := perFourierCoeff L₁ L₂ h f
  let b := perFourierCoeff L₁ L₂ h g
  have hb_herm : ∀ m, b (-m) = starRingEnd ℂ (b m) := fun m ↦ perFourierCoeff_neg g m
  have hb2 : Summable (fun m ↦ modeWeight L₁ L₂ h 2 m * ‖b m‖ ^ 2) :=
    summable_modeWeight_perFourierCoeff hL₁ hL₂ hh hg hg_per.isBoxPeriodicAE
  have hbl1 : Summable (fun m ↦ ‖b m‖) := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hb2
  have ha2 : Summable (fun m ↦ ‖a m‖ ^ 2) := (hasSum_sq_perFourierCoeff hL₁ hL₂ hh hf).summable
  have hconv_sum : Summable (fun m ↦ b m * a (k - m)) :=
    (summable_and_tsum_sq_fourierConv_l1_l2 hbl1 ha2).1 k
  have hga_ae : g =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] fourierEval L₁ L₂ h b := by
    obtain ⟨hev_mem, _, _, hfc⟩ := fourierEval_props hL₁ hL₂ hh le_rfl hb_herm hb2
    have hev_lp : MemLp (fourierEval L₁ L₂ h b) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
      (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (hev_mem.1.mono (Nat.zero_le 2))
    exact ae_eq_of_perFourierCoeff_eq hL₁ hL₂ hh
      ((memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (hg.1.mono (Nat.zero_le 2)))
      hev_lp (fun m ↦ (hfc m).symm)
  have hfg_ae : perFourierCoeff L₁ L₂ h (fun x ↦ f x * g x) k =
      perFourierCoeff L₁ L₂ h (fun x ↦ f x * fourierEval L₁ L₂ h b x) k :=
    perFourierCoeff_congr_ae (hga_ae.mono fun x hx ↦ by rw [hx]) k
  rw [hfg_ae, fourierConv_comm]
  have hunif := tendstoUniformly_fourierPoly_fourierEval (L₁ := L₁) (L₂ := L₂) (h := h) hbl1
  have hfn_eq : ∀ N : ℕ,
      perFourierCoeff L₁ L₂ h (fun x ↦ f x * fourierPoly L₁ L₂ h (modeBox N) b x) k =
        ∑ m ∈ modeBox N, b m * a (k - m) := fun N ↦ by
    rw [perFourierCoeff_def]
    have hpoly : ∀ x, ((fourierPoly L₁ L₂ h (modeBox N) b x : ℝ) : ℂ) =
        ∑ m ∈ modeBox N, b m * perMode L₁ L₂ h m x :=
      ofReal_fourierPoly_eq_sum (fun m hm ↦ neg_mem_modeBox hm) hb_herm
    have hrew : (fun x ↦ ((f x * fourierPoly L₁ L₂ h (modeBox N) b x : ℝ) : ℂ) *
          perMode L₁ L₂ h (-k) x) =
        fun x ↦ ∑ m ∈ modeBox N, b m * ((f x : ℂ) * perMode L₁ L₂ h (-(k - m)) x) := by
      ext x
      rw [Complex.ofReal_mul, hpoly x, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hexp : perMode L₁ L₂ h m x * perMode L₁ L₂ h (-k) x =
          perMode L₁ L₂ h (-(k - m)) x := by
        rw [← perMode_add]; congr 1; abel
      calc (f x : ℂ) * (b m * perMode L₁ L₂ h m x) * perMode L₁ L₂ h (-k) x
          = b m * ((f x : ℂ) * (perMode L₁ L₂ h m x * perMode L₁ L₂ h (-k) x)) := by ring
        _ = b m * ((f x : ℂ) * perMode L₁ L₂ h (-(k - m)) x) := by rw [hexp]
    rw [hrew, integral_finsetSum _ (fun m _ ↦
        (integrableOn_ofReal_mul_perMode hf (-(k - m))).const_mul (b m)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [a]
    rw [integral_const_mul, perFourierCoeff_def]
    ring
  have hf_int : IntegrableOn (fun x ↦ ‖f x‖) (periodicBox L₁ L₂ h) volume := by
    have _ : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
      ⟨by simpa using volume_periodicBox_lt_top L₁ L₂ h⟩
    exact (hf.integrable one_le_two).norm
  have hlim_lhs : Tendsto (fun N : ℕ ↦
      perFourierCoeff L₁ L₂ h (fun x ↦ f x * fourierPoly L₁ L₂ h (modeBox N) b x) k) atTop
      (𝓝 (perFourierCoeff L₁ L₂ h (fun x ↦ f x * fourierEval L₁ L₂ h b x) k)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hV : 0 < boxVolume L₁ L₂ h := boxVolume_pos hL₁ hL₂ hh
    set M := ∫ x in periodicBox L₁ L₂ h, ‖f x‖
    have hM0 : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
    set δ := ε * boxVolume L₁ L₂ h / (M + 1)
    have hδ : 0 < δ := by positivity
    rw [Metric.tendstoUniformly_iff] at hunif
    obtain ⟨N₀, hN₀⟩ := (Filter.eventually_atTop.mp (hunif δ hδ))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [dist_eq_norm, perFourierCoeff_def, perFourierCoeff_def, ← mul_sub, norm_mul,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hV.le]
    have hsub_int1 : IntegrableOn (fun x ↦ ((f x * fourierPoly L₁ L₂ h (modeBox N) b x : ℝ) : ℂ) *
        perMode L₁ L₂ h (-k) x) (periodicBox L₁ L₂ h) volume := by
      have hbnd : ∀ x, ‖fourierPoly L₁ L₂ h (modeBox N) b x‖ ≤ ∑ m ∈ modeBox N, ‖b m‖ := fun x ↦ by
        rw [fourierPoly_def, Real.norm_eq_abs]
        calc |(∑ m ∈ modeBox N, b m * perMode L₁ L₂ h m x).re|
            ≤ ‖∑ m ∈ modeBox N, b m * perMode L₁ L₂ h m x‖ := Complex.abs_re_le_norm _
          _ ≤ ∑ m ∈ modeBox N, ‖b m * perMode L₁ L₂ h m x‖ := norm_sum_le _ _
          _ = ∑ m ∈ modeBox N, ‖b m‖ := Finset.sum_congr rfl fun m _ ↦ by
              rw [norm_mul, norm_perMode, mul_one]
      have hfm : AEStronglyMeasurable
          (fun x ↦ ((f x * fourierPoly L₁ L₂ h (modeBox N) b x : ℝ) : ℂ) *
            perMode L₁ L₂ h (-k) x) (volume.restrict (periodicBox L₁ L₂ h)) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hf.aestronglyMeasurable.mul
            (contDiff_fourierPoly (modeBox N) b).continuous.aestronglyMeasurable)).mul
          (contDiff_perMode (-k)).continuous.aestronglyMeasurable
      refine Integrable.mono' (hf_int.const_mul (∑ m ∈ modeBox N, ‖b m‖)) hfm
        (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, norm_perMode, mul_one, Complex.norm_real, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbnd x) (norm_nonneg _)
    have hsub_int2 : IntegrableOn (fun x ↦ ((f x * fourierEval L₁ L₂ h b x : ℝ) : ℂ) *
        perMode L₁ L₂ h (-k) x) (periodicBox L₁ L₂ h) volume := by
      have hfm : AEStronglyMeasurable
          (fun x ↦ ((f x * fourierEval L₁ L₂ h b x : ℝ) : ℂ) *
            perMode L₁ L₂ h (-k) x) (volume.restrict (periodicBox L₁ L₂ h)) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hf.aestronglyMeasurable.mul (continuous_fourierEval hbl1).aestronglyMeasurable)).mul
          (contDiff_perMode (-k)).continuous.aestronglyMeasurable
      refine Integrable.mono' (hf_int.const_mul (∑' m, ‖b m‖)) hfm (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, norm_perMode, mul_one, Complex.norm_real, norm_mul, Real.norm_eq_abs,
        mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_fourierEval_le_tsum_norm hbl1 x) (abs_nonneg (f x))
    rw [← integral_sub hsub_int1 hsub_int2]
    have hnorm_le : ‖∫ x in periodicBox L₁ L₂ h,
        (((f x * fourierPoly L₁ L₂ h (modeBox N) b x : ℝ) : ℂ) * perMode L₁ L₂ h (-k) x -
          ((f x * fourierEval L₁ L₂ h b x : ℝ) : ℂ) * perMode L₁ L₂ h (-k) x)‖ ≤
        δ * M := by
      calc ‖∫ x in periodicBox L₁ L₂ h, _‖
          ≤ ∫ x in periodicBox L₁ L₂ h, ‖(((f x * fourierPoly L₁ L₂ h (modeBox N) b x : ℝ) : ℂ) *
              perMode L₁ L₂ h (-k) x -
              ((f x * fourierEval L₁ L₂ h b x : ℝ) : ℂ) * perMode L₁ L₂ h (-k) x)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in periodicBox L₁ L₂ h, δ * ‖f x‖ := by
            refine integral_mono_ae (hsub_int1.sub hsub_int2).norm (hf_int.const_mul δ)
              (ae_of_all _ fun x ↦ ?_)
            dsimp only
            have hd := hN₀ N hN x
            rw [Real.dist_eq, abs_sub_comm] at hd
            rw [← sub_mul, norm_mul, norm_perMode, mul_one, ← Complex.ofReal_sub,
              Complex.norm_real, ← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
              mul_comm]
            exact mul_le_mul_of_nonneg_right hd.le (abs_nonneg _)
        _ = δ * M := integral_const_mul δ _
    calc (boxVolume L₁ L₂ h)⁻¹ * ‖∫ x in periodicBox L₁ L₂ h, _‖
        ≤ (boxVolume L₁ L₂ h)⁻¹ * (δ * M) :=
          mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hV.le)
      _ < (boxVolume L₁ L₂ h)⁻¹ * (δ * (M + 1)) := by
          gcongr; linarith
      _ = ε := by dsimp [δ]; field_simp [hV.ne', (show (0 : ℝ) < M + 1 by linarith).ne']
  have hlim_rhs : Tendsto (fun N : ℕ ↦ ∑ m ∈ modeBox N, b m * a (k - m)) atTop
      (𝓝 (fourierConv b a k)) := by
    rw [fourierConv_def]
    exact tendsto_sum_modeBox hconv_sum
  simp_rw [hfn_eq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Evaluation of a product of two $\ell^1$ Hermitian Fourier series equals the evaluation of their
discrete convolution. -/
theorem fourierEval_mul {L₁ L₂ h : ℝ} {a b : Mode3 → ℂ}
    (ha_herm : ∀ k, a (-k) = starRingEnd ℂ (a k))
    (hb_herm : ∀ k, b (-k) = starRingEnd ℂ (b k))
    (ha : Summable (fun k : Mode3 ↦ ‖a k‖)) (hb : Summable (fun k : Mode3 ↦ ‖b k‖))
    (x : EuclideanSpace ℝ (Fin 3)) :
    fourierEval L₁ L₂ h a x * fourierEval L₁ L₂ h b x =
      fourierEval L₁ L₂ h (fourierConv a b) x := by
  have hca : Summable (fun k ↦ a k * perMode L₁ L₂ h k x) :=
    Summable.of_norm_bounded ha fun k ↦ by rw [norm_mul, norm_perMode, mul_one]
  have hcb : Summable (fun k ↦ b k * perMode L₁ L₂ h k x) :=
    Summable.of_norm_bounded hb fun k ↦ by rw [norm_mul, norm_perMode, mul_one]
  have hreal_a : ((fourierEval L₁ L₂ h a x : ℝ) : ℂ) = ∑' k, a k * perMode L₁ L₂ h k x := by
    have hlim1 : Tendsto (fun N : ℕ ↦ ((fourierPoly L₁ L₂ h (modeBox N) a x : ℝ) : ℂ)) atTop
        (𝓝 ((fourierEval L₁ L₂ h a x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((tendstoUniformly_fourierPoly_fourierEval ha).tendsto_at x)
    have hlim2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ modeBox N, a k * perMode L₁ L₂ h k x) atTop
        (𝓝 (∑' k, a k * perMode L₁ L₂ h k x)) := tendsto_sum_modeBox hca
    have heq : ∀ N, ((fourierPoly L₁ L₂ h (modeBox N) a x : ℝ) : ℂ) =
        ∑ k ∈ modeBox N, a k * perMode L₁ L₂ h k x := fun N ↦
      ofReal_fourierPoly_eq_sum (fun _ hk ↦ neg_mem_modeBox hk) ha_herm x
    simp_rw [heq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  have hreal_b : ((fourierEval L₁ L₂ h b x : ℝ) : ℂ) = ∑' k, b k * perMode L₁ L₂ h k x := by
    have hlim1 : Tendsto (fun N : ℕ ↦ ((fourierPoly L₁ L₂ h (modeBox N) b x : ℝ) : ℂ)) atTop
        (𝓝 ((fourierEval L₁ L₂ h b x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((tendstoUniformly_fourierPoly_fourierEval hb).tendsto_at x)
    have hlim2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ modeBox N, b k * perMode L₁ L₂ h k x) atTop
        (𝓝 (∑' k, b k * perMode L₁ L₂ h k x)) := tendsto_sum_modeBox hcb
    have heq : ∀ N, ((fourierPoly L₁ L₂ h (modeBox N) b x : ℝ) : ℂ) =
        ∑ k ∈ modeBox N, b k * perMode L₁ L₂ h k x := fun N ↦
      ofReal_fourierPoly_eq_sum (fun _ hk ↦ neg_mem_modeBox hk) hb_herm x
    simp_rw [heq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  have hprod_sum : Summable (fun p : Mode3 × Mode3 ↦
      (a p.1 * perMode L₁ L₂ h p.1 x) * (b p.2 * perMode L₁ L₂ h p.2 x)) := by
    refine Summable.of_norm_bounded (ha.mul_of_nonneg hb (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)) fun p ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, norm_perMode, norm_perMode, mul_one, mul_one]
  let e : Mode3 × Mode3 ≃ Mode3 × Mode3 :=
    { toFun := fun p ↦ (p.1 + p.2, p.1)
      invFun := fun q ↦ (q.2, q.1 - q.2)
      left_inv := fun ⟨m, n⟩ ↦ by ext <;> simp
      right_inv := fun ⟨k, m⟩ ↦ by ext <;> simp }
  have hreidx : Summable (fun q : Mode3 × Mode3 ↦
      (a q.2 * b (q.1 - q.2)) * perMode L₁ L₂ h q.1 x) := by
    have := hprod_sum.comp_injective e.symm.injective
    refine this.congr fun q ↦ ?_
    simp only [Function.comp_apply, e, Equiv.coe_fn_symm_mk]
    calc a q.2 * perMode L₁ L₂ h q.2 x * (b (q.1 - q.2) * perMode L₁ L₂ h (q.1 - q.2) x)
        = (a q.2 * b (q.1 - q.2)) * (perMode L₁ L₂ h q.2 x * perMode L₁ L₂ h (q.1 - q.2) x) := by
            ring
      _ = (a q.2 * b (q.1 - q.2)) * perMode L₁ L₂ h q.1 x := by
            rw [← perMode_add, add_sub_cancel]
  have htsum_eq : (∑' k, a k * perMode L₁ L₂ h k x) * (∑' k, b k * perMode L₁ L₂ h k x) =
      ∑' k, fourierConv a b k * perMode L₁ L₂ h k x := by
    rw [tsum_mul_tsum_of_summable_norm hca.norm hcb.norm]
    rw [← e.symm.tsum_eq]
    have hcongr : (∑' q : Mode3 × Mode3,
        (a (e.symm q).1 * perMode L₁ L₂ h (e.symm q).1 x) *
          (b (e.symm q).2 * perMode L₁ L₂ h (e.symm q).2 x)) =
        ∑' q : Mode3 × Mode3, (a q.2 * b (q.1 - q.2)) * perMode L₁ L₂ h q.1 x := by
      refine tsum_congr fun q ↦ ?_
      simp only [e, Equiv.coe_fn_symm_mk]
      calc a q.2 * perMode L₁ L₂ h q.2 x * (b (q.1 - q.2) * perMode L₁ L₂ h (q.1 - q.2) x)
          = (a q.2 * b (q.1 - q.2)) * (perMode L₁ L₂ h q.2 x * perMode L₁ L₂ h (q.1 - q.2) x) := by
              ring
        _ = (a q.2 * b (q.1 - q.2)) * perMode L₁ L₂ h q.1 x := by
              rw [← perMode_add, add_sub_cancel]
    rw [hcongr, hreidx.tsum_prod]
    refine tsum_congr fun k ↦ ?_
    rw [fourierConv_def, ← tsum_mul_right]
  have hofReal : ((fourierEval L₁ L₂ h a x * fourierEval L₁ L₂ h b x : ℝ) : ℂ) =
      ∑' k, fourierConv a b k * perMode L₁ L₂ h k x := by
    rw [Complex.ofReal_mul, hreal_a, hreal_b, htsum_eq]
  calc fourierEval L₁ L₂ h a x * fourierEval L₁ L₂ h b x
      = ((fourierEval L₁ L₂ h a x * fourierEval L₁ L₂ h b x : ℝ) : ℂ).re := rfl
    _ = (∑' k, fourierConv a b k * perMode L₁ L₂ h k x).re := by rw [hofReal]
    _ = fourierEval L₁ L₂ h (fourierConv a b) x := (fourierEval_def L₁ L₂ h _ x).symm

/-! ### 4. Weighted Fourier Cauchy–Schwarz, Poincaré, and barotropic divergence-freeness -/

/-- Weighted Fourier Cauchy–Schwarz inequality:
$\left|\sum_k w_s(k)\,\mathrm{Re}(a_k \overline{b_k})\right| \le
  \|a\|_{H^{s-1}} \|b\|_{H^{s+1}}$ for every $s \ge 1$. -/
theorem abs_tsum_weighted_re_mul_conj_le {L₁ L₂ h : ℝ} (s : ℕ) {a b : Mode3 → ℂ}
    (ha : Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2))
    (hb : Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h (s + 2) k * ‖b k‖ ^ 2)) :
    Summable (fun k : Mode3 ↦
      modeWeight L₁ L₂ h (s + 1) k * (a k * starRingEnd ℂ (b k)).re) ∧
    |∑' k : Mode3, modeWeight L₁ L₂ h (s + 1) k * (a k * starRingEnd ℂ (b k)).re| ≤
      Real.sqrt (∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2) *
        Real.sqrt (∑' k : Mode3, modeWeight L₁ L₂ h (s + 2) k * ‖b k‖ ^ 2) := by
  have hfac : ∀ k : Mode3,
      modeWeight L₁ L₂ h (s + 1) k =
        Real.sqrt (modeWeight L₁ L₂ h s k) * Real.sqrt (modeWeight L₁ L₂ h (s + 2) k) := fun k ↦ by
    have hmul : modeWeight L₁ L₂ h s k * modeWeight L₁ L₂ h (s + 2) k =
        (modeWeight L₁ L₂ h (s + 1) k) ^ 2 := by
      simp only [modeWeight_def]; ring
    rw [← Real.sqrt_mul (modeWeight_pos s k).le, hmul, Real.sqrt_sq (modeWeight_pos (s + 1) k).le]
  have hpt_abs : ∀ k : Mode3,
      |modeWeight L₁ L₂ h (s + 1) k * (a k * starRingEnd ℂ (b k)).re| ≤
        (modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2 + modeWeight L₁ L₂ h (s + 2) k * ‖b k‖ ^ 2) / 2 := by
    intro k
    rw [abs_mul, abs_of_pos (modeWeight_pos (s + 1) k), hfac k]
    have hre : |(a k * starRingEnd ℂ (b k)).re| ≤ ‖a k‖ * ‖b k‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
    have h1 := mul_le_mul_of_nonneg_left hre
      (mul_nonneg (Real.sqrt_nonneg (modeWeight L₁ L₂ h s k))
        (Real.sqrt_nonneg (modeWeight L₁ L₂ h (s + 2) k)))
    have hsq : (Real.sqrt (modeWeight L₁ L₂ h s k) * ‖a k‖) *
        (Real.sqrt (modeWeight L₁ L₂ h (s + 2) k) * ‖b k‖) ≤
        ((Real.sqrt (modeWeight L₁ L₂ h s k) * ‖a k‖) ^ 2 +
          (Real.sqrt (modeWeight L₁ L₂ h (s + 2) k) * ‖b k‖) ^ 2) / 2 := by
      nlinarith [sq_nonneg (Real.sqrt (modeWeight L₁ L₂ h s k) * ‖a k‖ -
        Real.sqrt (modeWeight L₁ L₂ h (s + 2) k) * ‖b k‖)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (modeWeight_pos s k).le,
      Real.sq_sqrt (modeWeight_pos (s + 2) k).le] at hsq
    linarith
  have hsumm : Summable (fun k : Mode3 ↦
      modeWeight L₁ L₂ h (s + 1) k * (a k * starRingEnd ℂ (b k)).re) :=
    Summable.of_norm_bounded ((ha.add hb).div_const 2) fun k ↦ by
      simpa only [Real.norm_eq_abs] using hpt_abs k
  refine ⟨hsumm, ?_⟩
  have hlim : Tendsto (fun N : ℕ ↦
      |∑ k ∈ modeBox N, modeWeight L₁ L₂ h (s + 1) k * (a k * starRingEnd ℂ (b k)).re|) atTop
      (𝓝 |∑' k : Mode3, modeWeight L₁ L₂ h (s + 1) k * (a k * starRingEnd ℂ (b k)).re|) :=
    continuous_abs.continuousAt.tendsto.comp (tendsto_sum_modeBox hsumm)
  refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
  have htri : |∑ k ∈ modeBox N, modeWeight L₁ L₂ h (s + 1) k * (a k * starRingEnd ℂ (b k)).re| ≤
      ∑ k ∈ modeBox N,
        (Real.sqrt (modeWeight L₁ L₂ h s k) * ‖a k‖) *
          (Real.sqrt (modeWeight L₁ L₂ h (s + 2) k) * ‖b k‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_of_pos (modeWeight_pos (s + 1) k), hfac k]
    have hre : |(a k * starRingEnd ℂ (b k)).re| ≤ ‖a k‖ * ‖b k‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
    calc Real.sqrt (modeWeight L₁ L₂ h s k) * Real.sqrt (modeWeight L₁ L₂ h (s + 2) k) *
          |(a k * starRingEnd ℂ (b k)).re|
        ≤ Real.sqrt (modeWeight L₁ L₂ h s k) * Real.sqrt (modeWeight L₁ L₂ h (s + 2) k) *
          (‖a k‖ * ‖b k‖) :=
            mul_le_mul_of_nonneg_left hre (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (Real.sqrt (modeWeight L₁ L₂ h s k) * ‖a k‖) *
          (Real.sqrt (modeWeight L₁ L₂ h (s + 2) k) * ‖b k‖) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (modeBox N)
    (fun k ↦ Real.sqrt (modeWeight L₁ L₂ h s k) * ‖a k‖)
    (fun k ↦ Real.sqrt (modeWeight L₁ L₂ h (s + 2) k) * ‖b k‖)
  have hsq_le : (∑ k ∈ modeBox N,
      (Real.sqrt (modeWeight L₁ L₂ h s k) * ‖a k‖) *
        (Real.sqrt (modeWeight L₁ L₂ h (s + 2) k) * ‖b k‖)) ^ 2 ≤
      (∑' k, modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2) *
        (∑' k, modeWeight L₁ L₂ h (s + 2) k * ‖b k‖ ^ 2) := by
    refine hcs.trans ?_
    have h1 : ∑ k ∈ modeBox N, (Real.sqrt (modeWeight L₁ L₂ h s k) * ‖a k‖) ^ 2 ≤
        ∑' k, modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2 := by
      have : ∑ k ∈ modeBox N, (Real.sqrt (modeWeight L₁ L₂ h s k) * ‖a k‖) ^ 2 =
          ∑ k ∈ modeBox N, modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (modeWeight_pos s k).le]
      rw [this]
      exact ha.sum_le_tsum _ fun k _ ↦ mul_nonneg (modeWeight_pos s k).le (sq_nonneg _)
    have h2 : ∑ k ∈ modeBox N, (Real.sqrt (modeWeight L₁ L₂ h (s + 2) k) * ‖b k‖) ^ 2 ≤
        ∑' k, modeWeight L₁ L₂ h (s + 2) k * ‖b k‖ ^ 2 := by
      have : ∑ k ∈ modeBox N, (Real.sqrt (modeWeight L₁ L₂ h (s + 2) k) * ‖b k‖) ^ 2 =
          ∑ k ∈ modeBox N, modeWeight L₁ L₂ h (s + 2) k * ‖b k‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (modeWeight_pos (s + 2) k).le]
      rw [this]
      exact hb.sum_le_tsum _ fun k _ ↦ mul_nonneg (modeWeight_pos (s + 2) k).le (sq_nonneg _)
    exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos s k).le (sq_nonneg _))
  refine htri.trans ?_
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))),
    Real.sqrt_mul (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos s k).le (sq_nonneg _))] at hsqrt
  exact hsqrt

/-- Minimum nonzero squared Fourier frequency on `(0, L₁) × (0, L₂) × (-h, h)`. -/
def poincareFreqSq (L₁ L₂ h : ℝ) : ℝ :=
  min ((2 * Real.pi / L₁) ^ 2) (min ((2 * Real.pi / L₂) ^ 2) ((Real.pi / h) ^ 2))

theorem poincareFreqSq_pos {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    0 < poincareFreqSq L₁ L₂ h := by
  rw [poincareFreqSq]
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

theorem poincareFreqSq_le_modeFreqSq {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {k : Mode3} (hk : k ≠ 0) : poincareFreqSq L₁ L₂ h ≤ modeFreqSq L₁ L₂ h k := by
  have hex : ∃ j : Fin 3, k j ≠ 0 := by
    by_contra h0; push Not at h0; exact hk (funext h0)
  obtain ⟨j, hj⟩ := hex
  have hge1 : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ |k j| := Int.one_le_abs hj
    have h1 : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast this
    nlinarith [sq_abs (k j : ℝ)]
  have hterm : modeFreq L₁ L₂ h k j ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
    rw [modeFreqSq_def]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (modeFreq L₁ L₂ h k i)) (Finset.mem_univ j)
  refine le_trans ?_ hterm
  fin_cases j
  · change poincareFreqSq L₁ L₂ h ≤ modeFreq L₁ L₂ h k 0 ^ 2
    have hge : (1 : ℝ) ≤ (k 0 : ℝ) ^ 2 := hge1
    have hEq : modeFreq L₁ L₂ h k 0 ^ 2 = (2 * Real.pi / L₁) ^ 2 * (k 0 : ℝ) ^ 2 := by
      rw [modeFreq_def, boxPeriod_zero]; ring
    rw [hEq]
    calc poincareFreqSq L₁ L₂ h ≤ (2 * Real.pi / L₁) ^ 2 := min_le_left _ _
      _ ≤ (2 * Real.pi / L₁) ^ 2 * (k 0 : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity) hge
  · change poincareFreqSq L₁ L₂ h ≤ modeFreq L₁ L₂ h k 1 ^ 2
    have hge : (1 : ℝ) ≤ (k 1 : ℝ) ^ 2 := hge1
    have hEq : modeFreq L₁ L₂ h k 1 ^ 2 = (2 * Real.pi / L₂) ^ 2 * (k 1 : ℝ) ^ 2 := by
      rw [modeFreq_def, boxPeriod_one]; ring
    rw [hEq]
    calc poincareFreqSq L₁ L₂ h ≤ (2 * Real.pi / L₂) ^ 2 :=
          (min_le_right _ _).trans (min_le_left _ _)
      _ ≤ (2 * Real.pi / L₂) ^ 2 * (k 1 : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity) hge
  · change poincareFreqSq L₁ L₂ h ≤ modeFreq L₁ L₂ h k 2 ^ 2
    have hge : (1 : ℝ) ≤ (k 2 : ℝ) ^ 2 := hge1
    have hEq : modeFreq L₁ L₂ h k 2 ^ 2 = (Real.pi / h) ^ 2 * (k 2 : ℝ) ^ 2 := by
      rw [modeFreq_two]; ring
    rw [hEq]
    calc poincareFreqSq L₁ L₂ h ≤ (Real.pi / h) ^ 2 :=
          (min_le_right _ _).trans (min_le_right _ _)
      _ ≤ (Real.pi / h) ^ 2 * (k 2 : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity) hge

/-- Poincaré inequality on zero-mean periodic Fourier coefficients at any regularity order `s`. -/
theorem fourierHkSq_succ_le_poincare {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (s : ℕ) {a : Mode3 → ℂ} (ha0 : a 0 = 0)
    (hsum : Summable (fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2)) :
    Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h (s + 1) k * ‖a k‖ ^ 2) ∧
    (∑' k : Mode3, modeWeight L₁ L₂ h (s + 1) k * ‖a k‖ ^ 2) ≤
      (1 + (poincareFreqSq L₁ L₂ h)⁻¹) *
        ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2 := by
  have hc := poincareFreqSq_pos hL₁ hL₂ hh
  have hpt : ∀ k : Mode3, modeWeight L₁ L₂ h (s + 1) k * ‖a k‖ ^ 2 ≤
      (1 + (poincareFreqSq L₁ L₂ h)⁻¹) *
        (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2) := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [ha0]
    · have hle := poincareFreqSq_le_modeFreqSq hL₁ hL₂ hh hk
      have h1 : (1 : ℝ) ≤ (poincareFreqSq L₁ L₂ h)⁻¹ * modeFreqSq L₁ L₂ h k := by
        rw [inv_mul_eq_div, one_le_div hc]; exact hle
      have hmw : modeWeight L₁ L₂ h (s + 1) k =
          (1 + modeFreqSq L₁ L₂ h k) * modeWeight L₁ L₂ h s k := by
        rw [modeWeight_def, modeWeight_def, pow_succ']
      rw [hmw]
      have hfac : 1 + modeFreqSq L₁ L₂ h k ≤
          (1 + (poincareFreqSq L₁ L₂ h)⁻¹) * modeFreqSq L₁ L₂ h k := by
        linarith
      calc (1 + modeFreqSq L₁ L₂ h k) * modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2
          ≤ ((1 + (poincareFreqSq L₁ L₂ h)⁻¹) * modeFreqSq L₁ L₂ h k) *
              modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2 := by
            gcongr; exact (modeWeight_pos s k).le
        _ = (1 + (poincareFreqSq L₁ L₂ h)⁻¹) *
              (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2) := by ring
  have hsumm := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (modeWeight_pos (s + 1) k).le (sq_nonneg _)) hpt (hsum.mul_left _)
  exact ⟨hsumm, (hsumm.tsum_le_tsum hpt (hsum.mul_left _)).trans_eq tsum_mul_left⟩

/-- Pointwise Fourier skew-symmetry of constant-vector transport:
$\mathrm{Re}\big(i (m \cdot \omega_k) a_k \overline{a_k}\big) = 0$. -/
theorem re_I_mul_real_mul_self_conj (r : ℝ) (z : ℂ) :
    (Complex.I * (r : ℂ) * z * starRingEnd ℂ z).re = 0 := by
  have hmul : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mul_assoc, mul_assoc, hmul, ← Complex.ofReal_mul]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_self]

private def vertReflectLIE : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv :=
    { toFun := vertReflect
      map_add' := fun x y ↦ by
        ext j; fin_cases j <;> simp [vertReflect_def, slabVert_apply]; ring
      map_smul' := fun c x ↦ by
        ext j; fin_cases j <;> simp [vertReflect_def, slabVert_apply]
      invFun := vertReflect
      left_inv := fun x ↦ by ext j; fin_cases j <;> simp [vertReflect_def, slabVert_apply]
      right_inv := fun x ↦ by ext j; fin_cases j <;> simp [vertReflect_def, slabVert_apply] }
  norm_map' := fun x ↦ by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, vertReflect_def, slabVert_apply]

private lemma measurePreserving_vertReflect_periodicBox (L₁ L₂ h : ℝ) :
    MeasurePreserving vertReflectLIE.toHomeomorph.toMeasurableEquiv
      (volume.restrict (periodicBox L₁ L₂ h))
      (volume.restrict (periodicBox L₁ L₂ h)) := by
  have hpre : vertReflect ⁻¹' periodicBox L₁ L₂ h = periodicBox L₁ L₂ h := by
    ext x
    simp only [mem_preimage, periodicBox_def, slabCyl_def, mem_ofPred_eq,
      slabHoriz_vertReflect, slabVert_vertReflect, mem_Ioo]
    constructor <;> intro ⟨hhx, h2l, h2u⟩ <;> exact ⟨hhx, by linarith, by linarith⟩
  have hmp := vertReflectLIE.measurePreserving.restrict_preimage
    (isOpen_periodicBox L₁ L₂ h).measurableSet
  change MeasurePreserving vertReflect (volume.restrict (vertReflect ⁻¹' periodicBox L₁ L₂ h))
    (volume.restrict (periodicBox L₁ L₂ h)) at hmp
  rwa [hpre] at hmp

private lemma integral_Ioo_neg_antideriv_mul_exp_of_zero_mean {h lam : ℝ}
    (hlam : lam ≠ 0) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo (-h) h) volume)
    (hmean : ∫ ξ in Ioo (-h) h, f ξ = 0) :
    (∫ z in Ioo (-h) h,
        ((-(∫ ξ in (-h)..z, f ξ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (z : ℂ))) =
      (-Complex.I * (lam : ℂ))⁻¹ *
        ∫ ξ in Ioo (-h) h, (f ξ : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (ξ : ℂ)) := by
  let c : ℂ := -Complex.I * (lam : ℂ)
  have hc : c ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hlam)
  let e : ℝ → ℂ := fun z ↦ Complex.exp (c * (z : ℂ))
  have he_norm : ∀ z : ℝ, ‖e z‖ = 1 := fun z ↦ by
    have hre : (c * (z : ℂ)).re = 0 := by simp [c, Complex.mul_re]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have he_cont : Continuous e :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have he_int : IntegrableOn e (Ioo (-h) h) volume := by
    have _ : IsFiniteMeasure (volume.restrict (Ioo (-h) h)) :=
      ⟨by simp [Real.volume_Ioo]⟩
    exact Integrable.mono' (integrable_const (1 : ℝ)) he_cont.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by simp [he_norm z])
  let μz : Measure ℝ := volume.restrict (Ioo (-h) h)
  let Tset : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hTmeas : MeasurableSet Tset := (isOpen_lt continuous_fst continuous_snd).measurableSet
  let F : ℝ → ℝ → ℂ := fun ξ z ↦ Tset.indicator (fun p : ℝ × ℝ ↦ (f p.1 : ℂ) * e p.2) (ξ, z)
  have hf_c : Integrable (fun ξ ↦ (f ξ : ℂ)) μz := hf.ofReal
  have hF_int : Integrable (Function.uncurry F) (μz.prod μz) :=
    (hf_c.mul_prod he_int).indicator hTmeas
  have hcol : ∀ z ∈ Ioo (-h) h,
      ((∫ ξ in (-h)..z, f ξ : ℝ) : ℂ) * e z = ∫ ξ, F ξ z ∂μz := fun z hz ↦ by
    rw [intervalIntegral.integral_of_le hz.1.le, integral_Ioc_eq_integral_Ioo,
      ← integral_complex_ofReal, ← integral_mul_const]
    have hind : (fun ξ ↦ F ξ z) = (Iio z).indicator (fun ξ ↦ (f ξ : ℂ) * e z) := by
      ext ξ; by_cases hlt : ξ < z <;> simp [F, Tset, hlt]
    rw [hind, setIntegral_indicator measurableSet_Iio,
      show Ioo (-h) h ∩ Iio z = Ioo (-h) z from by
        ext ξ; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hz.2⟩, h2⟩⟩]
  have hrow : ∀ ξ ∈ Ioo (-h) h,
      (∫ z, F ξ z ∂μz) = (f ξ : ℂ) * (e h / c - e ξ / c) := fun ξ hξ ↦ by
    have hind : (fun z ↦ F ξ z) = (Ioi ξ).indicator (fun z ↦ (f ξ : ℂ) * e z) := by
      ext z; by_cases hlt : ξ < z <;> simp [F, Tset, hlt]
    rw [hind, setIntegral_indicator measurableSet_Ioi,
      show Ioo (-h) h ∩ Ioi ξ = Ioo ξ h from by
        ext z; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hξ.1.trans h1, h2⟩, h1⟩⟩,
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hξ.2.le]
    congr 1
    have hderiv : ∀ z ∈ uIcc ξ h, HasDerivAt (fun t : ℝ ↦ e t / c) (e z) z := fun z _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c z := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := z)).const_mul c
      have h2 : HasDerivAt e (e z * c) z := by
        simpa [e, mul_comm] using h1.cexp
      simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (he_cont.intervalIntegrable _ _)
  have hlhs : (∫ z in Ioo (-h) h,
        ((-(∫ ξ in (-h)..z, f ξ) : ℝ) : ℂ) * e z) = -(∫ z, (∫ ξ, F ξ z ∂μz) ∂μz) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
    rw [Complex.ofReal_neg, neg_mul, hcol z hz]
  have hrhs : (∫ ξ, (∫ z, F ξ z ∂μz) ∂μz) =
      -(c⁻¹ * ∫ ξ in Ioo (-h) h, (f ξ : ℂ) * e ξ) := by
    rw [setIntegral_congr_fun measurableSet_Ioo hrow]
    have hrew : (fun ξ ↦ (f ξ : ℂ) * (e h / c - e ξ / c)) =
        fun ξ ↦ (f ξ : ℂ) * (e h / c) - c⁻¹ * ((f ξ : ℂ) * e ξ) := by
      ext ξ; ring
    have hint1 : Integrable (fun ξ ↦ (f ξ : ℂ) * (e h / c)) μz := hf_c.mul_const _
    have hint2 : Integrable (fun ξ ↦ c⁻¹ * ((f ξ : ℂ) * e ξ)) μz := by
      have hfe : Integrable (fun ξ ↦ (f ξ : ℂ) * e ξ) μz :=
        Integrable.mono' (hf.norm.const_mul 1)
          (hf_c.aestronglyMeasurable.mul he_cont.aestronglyMeasurable)
          (ae_of_all _ fun ξ ↦ by
            rw [norm_mul, he_norm ξ, mul_one, Complex.norm_real, one_mul])
      exact hfe.const_mul c⁻¹
    rw [hrew, integral_sub hint1 hint2, integral_mul_const, integral_complex_ofReal, hmean,
      Complex.ofReal_zero, zero_mul, zero_sub, integral_const_mul]
  rw [hlhs, ← integral_integral_swap hF_int, hrhs, neg_neg]

private lemma perMode_eq_exp (L₁ L₂ h : ℝ) (k : Mode3) (x : EuclideanSpace ℝ (Fin 3)) :
    perMode L₁ L₂ h k x =
      Complex.exp (Complex.I * ((∑ j : Fin 3, modeFreq L₁ L₂ h k j * x j : ℝ) : ℂ)) := rfl

/-- Any parity-symmetric periodic horizontal field whose diagnostic vertical velocity agrees a.e.
with an odd-in-$z$ $L^2$ field is automatically barotropically divergence-free, with exact
baroclinic and 3D divergence-free Fourier coefficients. -/
theorem barotropic_div_free_of_odd_baroclinic {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 : EuclideanSpace ℝ (Fin 3) → ℝ}
    (huh : MemPeriodicHorizHk L₁ L₂ h 1 uh)
    (huh_per : IsBoxPeriodic L₁ L₂ h uh) (huh_even : IsEvenInZ uh)
    (hu3_odd : IsOddInZ u3)
    (hdiag : u3 =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh) :
    (∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * perFourierCoeff L₁ L₂ h (fun x ↦ uh x 0) k +
        (modeFreq L₁ L₂ h k 1 : ℂ) * perFourierCoeff L₁ L₂ h (fun x ↦ uh x 1) k = 0) ∧
    (∀ k : Mode3, perFourierCoeff L₁ L₂ h u3 k =
      baroclinicCoeff L₁ L₂ h (fun i ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh x i)) k) ∧
    (∀ k : Mode3,
      (modeFreq L₁ L₂ h k 0 : ℂ) * perFourierCoeff L₁ L₂ h (fun x ↦ uh x 0) k +
        (modeFreq L₁ L₂ h k 1 : ℂ) * perFourierCoeff L₁ L₂ h (fun x ↦ uh x 1) k +
        (modeFreq L₁ L₂ h k 2 : ℂ) * perFourierCoeff L₁ L₂ h u3 k = 0) := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := weakHorizDiv (periodicBox L₁ L₂ h) uh
  have hcomp_per : ∀ i : Fin 2, IsBoxPeriodic L₁ L₂ h (fun x ↦ uh x i) := fun i ↦
    ⟨fun x ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (huh_per.1 x),
     fun x ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (huh_per.2.1 x),
     fun x ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (huh_per.2.2 x)⟩
  have hcomp_even : ∀ i : Fin 2, IsEvenInZ (fun x ↦ uh x i) := fun i x ↦
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (huh_even x)
  have h0_lp : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) 0 (fun x ↦ uh x 0)) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp ((huh.1 0).weakPartialDeriv_mem 0)
  have h1_lp : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (fun x ↦ uh x 1)) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp ((huh.1 1).weakPartialDeriv_mem 1)
  have hg_lp : MemLp g 2 (volume.restrict (periodicBox L₁ L₂ h)) := h0_lp.add h1_lp
  have hg_fc : ∀ k : Mode3, perFourierCoeff L₁ L₂ h g k =
      Complex.I * ((modeFreq L₁ L₂ h k 0 : ℂ) * perFourierCoeff L₁ L₂ h (fun x ↦ uh x 0) k +
        (modeFreq L₁ L₂ h k 1 : ℂ) * perFourierCoeff L₁ L₂ h (fun x ↦ uh x 1) k) := fun k ↦ by
    change perFourierCoeff L₁ L₂ h
      (weakPartialDeriv (periodicBox L₁ L₂ h) 0 (fun x ↦ uh x 0) +
        weakPartialDeriv (periodicBox L₁ L₂ h) 1 (fun x ↦ uh x 1)) k = _
    rw [perFourierCoeff_add h0_lp h1_lp,
      perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh (huh.2 0) (hcomp_per 0).isBoxPeriodicAE 0 k,
      perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh (huh.2 1) (hcomp_per 1).isBoxPeriodicAE 1 k]
    ring
  have hg_even_fc : ∀ k : Mode3,
      perFourierCoeff L₁ L₂ h g (modeVertReflect k) = perFourierCoeff L₁ L₂ h g k := fun k ↦ by
    rw [hg_fc, hg_fc]
    have hm0 : modeFreq L₁ L₂ h (modeVertReflect k) 0 = modeFreq L₁ L₂ h k 0 := by
      simp [modeFreq_def, modeVertReflect_zero]
    have hm1 : modeFreq L₁ L₂ h (modeVertReflect k) 1 = modeFreq L₁ L₂ h k 1 := by
      simp [modeFreq_def, modeVertReflect_one]
    rw [hm0, hm1,
      perFourierCoeff_vertReflect_of_even (hcomp_even 0),
      perFourierCoeff_vertReflect_of_even (hcomp_even 1)]
  have hmp_ref := measurePreserving_vertReflect_periodicBox L₁ L₂ h
  have hcomp_ref : ∀ k : Mode3,
      perFourierCoeff L₁ L₂ h (fun x ↦ g (vertReflect x)) k = perFourierCoeff L₁ L₂ h g k := by
    intro k
    have hg_ref : perFourierCoeff L₁ L₂ h (fun x ↦ g (vertReflect x)) k =
        perFourierCoeff L₁ L₂ h g (modeVertReflect k) := by
      rw [perFourierCoeff_def, perFourierCoeff_def]
      congr 1
      have := hmp_ref.integral_comp'
        (g := fun x ↦ (g x : ℂ) * perMode L₁ L₂ h (-modeVertReflect k) x)
      rw [← this]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hpm : perMode L₁ L₂ h (-modeVertReflect k) (vertReflect x) = perMode L₁ L₂ h (-k) x := by
        rw [perMode_vertReflect, modeVertReflect_neg, modeVertReflect_invol]
      exact congrArg (fun z : ℂ ↦ (g (vertReflect x) : ℂ) * z) hpm.symm
    rw [hg_ref, hg_even_fc]
  have hg_ae_even : (fun x ↦ g (vertReflect x)) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] g :=
    ae_eq_of_perFourierCoeff_eq hL₁ hL₂ hh (hg_lp.comp_measurePreserving hmp_ref) hg_lp hcomp_ref
  have hgi : IntegrableOn g (periodicBox L₁ L₂ h) volume := by
    have _ : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
      ⟨by simpa using volume_periodicBox_lt_top L₁ L₂ h⟩
    exact hg_lp.integrable one_le_two
  have hg_prod := integrable_prod_restrict_of_integrableOn_cylSlab hgi
  have hzero_slice : ∀ᵐ y ∂volume.restrict (periodicRect L₁ L₂),
      ∫ ξ in Ioo (-h) h, g (slabJoin y ξ) = 0 := by
    have hw_odd : ∀ᵐ x ∂volume.restrict (periodicBox L₁ L₂ h),
        verticalAntideriv (-h) g x + verticalAntideriv (-h) g (vertReflect x) = 0 := by
      have hdiag_ref := hmp_ref.quasiMeasurePreserving.ae_eq_comp hdiag
      filter_upwards [hdiag, hdiag_ref] with x hx hxr
      have h1 : u3 x = verticalAntideriv (-h) g x := hx
      have h2 : u3 (vertReflect x) = verticalAntideriv (-h) g (vertReflect x) := hxr
      rw [← h1, ← h2, hu3_odd x]; ring
    have hmp_slab : MeasurePreserving slabMeasurableEquiv
        ((volume.restrict (periodicRect L₁ L₂)).prod (volume.restrict (Ioo (-h) h)))
        (volume.restrict (periodicBox L₁ L₂ h)) := by
      rw [Measure.prod_restrict, ← preimage_slabMeasurableEquiv_cylSlab]
      exact measurePreserving_slabMeasurableEquiv.restrict_preimage_emb
        slabMeasurableEquiv.measurableEmbedding _
    have hslice_even : ∀ᵐ y ∂volume.restrict (periodicRect L₁ L₂),
        ∀ᵐ ξ ∂volume.restrict (Ioo (-h) h), g (slabJoin y (-ξ)) = g (slabJoin y ξ) := by
      have hp := hmp_slab.quasiMeasurePreserving.ae_eq_comp hg_ae_even
      have hcur := Measure.ae_ae_of_ae_prod hp
      filter_upwards [hcur] with y hy
      filter_upwards [hy] with ξ hξ
      simpa [slabMeasurableEquiv_apply, vertReflect_slabJoin] using hξ
    have hslice_odd : ∀ᵐ y ∂volume.restrict (periodicRect L₁ L₂),
        ∀ᵐ z ∂volume.restrict (Ioo (-h) h),
          verticalAntideriv (-h) g (slabJoin y z) +
            verticalAntideriv (-h) g (slabJoin y (-z)) = 0 := by
      have hp := hmp_slab.quasiMeasurePreserving.ae hw_odd
      have hcur := Measure.ae_ae_of_ae_prod hp
      filter_upwards [hcur] with y hy
      filter_upwards [hy] with z hz
      simpa [slabMeasurableEquiv_apply, vertReflect_slabJoin] using hz
    filter_upwards [Integrable.prod_right_ae hg_prod, hslice_even, hslice_odd] with
      y hy_int hy_ev hy_odd
    have hne : Filter.NeBot (ae (volume.restrict (Ioo (-h) h))) :=
      ae_neBot.mpr (by
        rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]
        linarith)
    obtain ⟨z, hz_eq, hz_mem⟩ := (hy_odd.and (ae_restrict_mem measurableSet_Ioo)).exists
    simp only [verticalAntideriv_def, slabHoriz_slabJoin, slabVert_slabJoin] at hz_eq
    have hsub1 : ∫ ξ in (-h)..(-z), g (slabJoin y ξ) = ∫ ξ in z..h, g (slabJoin y ξ) := by
      rw [← intervalIntegral.integral_comp_neg (a := z) (b := h) (f := fun ξ ↦ g (slabJoin y ξ))]
      rw [intervalIntegral.integral_of_le hz_mem.2.le,
        intervalIntegral.integral_of_le hz_mem.2.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae (ae_mono (Measure.restrict_mono
        (show Ioo z h ⊆ Ioo (-h) h from fun _ hξ ↦ ⟨hz_mem.1.trans hξ.1, hξ.2⟩)
        le_rfl) ?_)
      filter_upwards [hy_ev] with ξ hξ; exact hξ
    have hint1 : IntervalIntegrable (fun ξ ↦ g (slabJoin y ξ)) volume (-h) z := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hz_mem.1.le]
      exact IntegrableOn.mono_set hy_int fun _ hξ ↦ ⟨hξ.1, hξ.2.trans hz_mem.2⟩
    have hint2 : IntervalIntegrable (fun ξ ↦ g (slabJoin y ξ)) volume z h := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hz_mem.2.le]
      exact IntegrableOn.mono_set hy_int fun _ hξ ↦ ⟨hz_mem.1.trans hξ.1, hξ.2⟩
    have hsum_int : ∫ ξ in (-h)..h, g (slabJoin y ξ) = 0 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, ← hsub1]
      linarith
    rwa [intervalIntegral.integral_of_le (by linarith : -h ≤ h),
      integral_Ioc_eq_integral_Ioo] at hsum_int
  have hbaro : ∀ k : Mode3, k 2 = 0 → perFourierCoeff L₁ L₂ h g k = 0 := by
    intro k hk2
    rw [perFourierCoeff_def, periodicBox_def,
      setIntegral_cylSlab (integrableOn_ofReal_mul_perMode hg_lp (-k))]
    have hzero_c : (∫ y in periodicRect L₁ L₂, ∫ ξ in Ioo (-h) h,
        (g (slabJoin y ξ) : ℂ) * perMode L₁ L₂ h (-k) (slabJoin y ξ)) = 0 := by
      refine (integral_congr_ae (hzero_slice.mono fun y hy ↦ ?_)).trans (integral_zero _ _)
      have hpm_const : ∀ ξ : ℝ,
          perMode L₁ L₂ h (-k) (slabJoin y ξ) = perMode L₁ L₂ h (-k) (slabJoin y 0) := fun ξ ↦ by
        rw [perMode_eq_exp, perMode_eq_exp]
        congr 2
        simp [Fin.sum_univ_three, modeFreq_def, slabJoin_apply_zero, slabJoin_apply_one,
          slabJoin_apply_two, hk2]
      simp_rw [hpm_const, integral_mul_const]
      rw [integral_complex_ofReal, hy, Complex.ofReal_zero, zero_mul]
    rw [hzero_c, mul_zero]
  have hdiv0 : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * perFourierCoeff L₁ L₂ h (fun x ↦ uh x 0) k +
        (modeFreq L₁ L₂ h k 1 : ℂ) * perFourierCoeff L₁ L₂ h (fun x ↦ uh x 1) k = 0 := by
    intro k hk2
    have h0 := hbaro k hk2
    rw [hg_fc k] at h0
    exact (mul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
  have hu3_baro : ∀ k : Mode3, perFourierCoeff L₁ L₂ h u3 k =
      baroclinicCoeff L₁ L₂ h (fun i ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh x i)) k := by
    intro k
    rw [baroclinicCoeff_def]
    by_cases hk2 : k 2 = 0
    · simp only [hk2, ↓reduceIte]
      exact perFourierCoeff_eq_zero_of_odd_vert_zero hu3_odd hk2
    · simp only [hk2, ↓reduceIte]
      have hω2_ne : modeFreq L₁ L₂ h k 2 ≠ 0 := by
        rw [modeFreq_two]
        exact div_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk2)) hh.ne'
      have hfc_eq : perFourierCoeff L₁ L₂ h u3 k =
          (-Complex.I * (modeFreq L₁ L₂ h k 2 : ℂ))⁻¹ * perFourierCoeff L₁ L₂ h g k := by
        rw [perFourierCoeff_congr_ae hdiag k, perFourierCoeff_def, perFourierCoeff_def]
        have hwa_lp : MemLp (verticalAntideriv (-h) g) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
          memLp_verticalAntideriv_periodicBox hh hg_lp
        change ((boxVolume L₁ L₂ h : ℂ))⁻¹ *
            (∫ x in periodicBox L₁ L₂ h,
              (verticalAntideriv (-h) g x : ℂ) * perMode L₁ L₂ h (-k) x) = _
        rw [periodicBox_def, setIntegral_cylSlab (integrableOn_ofReal_mul_perMode hwa_lp (-k)),
          setIntegral_cylSlab (integrableOn_ofReal_mul_perMode hg_lp (-k))]
        rw [mul_left_comm]
        congr 1
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Integrable.prod_right_ae hg_prod, hzero_slice] with y hy_int hy_zero
        have hpm_split : ∀ z : ℝ, perMode L₁ L₂ h (-k) (slabJoin y z) =
            perMode L₁ L₂ h (-k) (slabJoin y 0) *
              Complex.exp (-Complex.I * (modeFreq L₁ L₂ h k 2 : ℂ) * (z : ℂ)) := fun z ↦ by
          rw [perMode_eq_exp, perMode_eq_exp, ← Complex.exp_add]
          congr 1
          simp only [Fin.sum_univ_three, slabJoin_apply_zero, slabJoin_apply_one,
            slabJoin_apply_two, modeFreq_def, Pi.neg_apply, Int.cast_neg]
          push_cast; ring
        have hl : (∫ z in Ioo (-h) h,
            (verticalAntideriv (-h) g (slabJoin y z) : ℂ) * perMode L₁ L₂ h (-k) (slabJoin y z)) =
            perMode L₁ L₂ h (-k) (slabJoin y 0) *
              ∫ z in Ioo (-h) h, ((-(∫ ξ in (-h)..z, g (slabJoin y ξ)) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (modeFreq L₁ L₂ h k 2 : ℂ) * (z : ℂ)) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
          rw [verticalAntideriv_def, slabHoriz_slabJoin, slabVert_slabJoin, hpm_split z]
          ring
        have hr : (∫ ξ in Ioo (-h) h,
            (g (slabJoin y ξ) : ℂ) * perMode L₁ L₂ h (-k) (slabJoin y ξ)) =
            perMode L₁ L₂ h (-k) (slabJoin y 0) *
              ∫ ξ in Ioo (-h) h, (g (slabJoin y ξ) : ℂ) *
                Complex.exp (-Complex.I * (modeFreq L₁ L₂ h k 2 : ℂ) * (ξ : ℂ)) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun ξ _ ↦ ?_
          rw [hpm_split ξ]; ring
        rw [hl, hr, integral_Ioo_neg_antideriv_mul_exp_of_zero_mean hω2_ne hy_int hy_zero]
        ring
      rw [hfc_eq, hg_fc k]
      have hne : (modeFreq L₁ L₂ h k 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω2_ne
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hne, hI]
  refine ⟨hdiv0, hu3_baro, fun k ↦ ?_⟩
  by_cases hk2 : k 2 = 0
  · rw [hu3_baro k, baroclinicCoeff_def]
    simp only [hk2, ↓reduceIte, mul_zero, add_zero]
    exact hdiv0 k hk2
  · rw [hu3_baro k, baroclinicCoeff_def]
    simp only [hk2, ↓reduceIte]
    have hne : (modeFreq L₁ L₂ h k 2 : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, modeFreq_two]
      exact div_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk2)) hh.ne'
    field_simp [hne]; ring

end FourierAlgebra

end TauCeti.PDE
