module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Windowed Exponential-Sum Bounds and Shifted Weyl--van der Corput Inequalities

This module develops two general analytic-number-theoretic tools in `CircleMethod` on top of
`CircleMethod.stdExp` and `Real.expSumCap`:

1. **Windowed exponential-sum restriction via the Dirichlet kernel**: bounding a sub-interval sum
   $\bigl|\sum_{x \le n < y} a_n\bigr|$ by an integral over $[0, 1]$ against
   `Real.expSumCap` and the full twisted sum $\sum_{x \le n < z} a_n e(n\xi)$
   (`CircleMethod.norm_sum_Ico_int_le_integral_expSumCap`,
   `CircleMethod.norm_sum_Ico_real_le_integral_expSumCap`,
   `CircleMethod.norm_sum_Ico_nat_real_le_integral_expSumCap`).
2. **Shifted Weyl--van der Corput inequalities on half-open natural intervals $[a, b)$**:
   a master shifted differencing inequality for arbitrary step $K \in \mathbb{N}$ and complex
   weights (`CircleMethod.norm_sum_Ico_nat_sq_le_weylVanDerCorput_shift`), specializing to
   weighted and unweighted unimodular van der Corput inequalities for $K = 1$
   (`CircleMethod.norm_sum_Ico_nat_sq_le_vanDerCorput_weighted`,
   `CircleMethod.norm_sum_Ico_nat_sq_le_vanDerCorput`) and to the Mauduit--Rivat shifted
   van der Corput inequality for arbitrary step $K$
   (`CircleMethod.norm_sum_Ico_nat_sq_le_vanDerCorput_shift`).

All results are proved under standard Lean axioms.

## Main declarations

- `CircleMethod.norm_sum_Ico_int_le_integral_expSumCap`,
  `CircleMethod.norm_sum_Ico_real_le_integral_expSumCap`,
  `CircleMethod.norm_sum_Ico_nat_real_le_integral_expSumCap`: Dirichlet-kernel window bounds.
- `CircleMethod.norm_sum_Ico_nat_sq_le_weylVanDerCorput_shift`: shifted Weyl--van der Corput
  inequality with triangular weights $(1 - h/H)$ and general complex coefficients.
- `CircleMethod.norm_sum_Ico_nat_sq_le_vanDerCorput_weighted`,
  `CircleMethod.norm_sum_Ico_nat_sq_le_vanDerCorput`: weighted and unweighted van der Corput
  inequalities on `Finset.Ico a b` for `stdExp (f n)`.
- `CircleMethod.norm_sum_Ico_nat_sq_le_vanDerCorput_shift`: shifted van der Corput inequality
  combining the diagonal and off-diagonal terms into a single sum over `Finset.range H`.
-/

public section

namespace CircleMethod

/-! ### Windowed exponential-sum restriction via the Dirichlet kernel -/

private lemma integral_stdExp_int_mul_unit (k : ℤ) :
    ∫ ξ in (0 : ℝ)..1, stdExp ((k : ℝ) * ξ) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc_ne : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk)
    have hd : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ c⁻¹ * stdExp ((k : ℝ) * s)) (stdExp ((k : ℝ) * ξ)) ξ := fun ξ _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s) (k : ℝ) ξ := by
        simpa using (hasDerivAt_id ξ).const_mul (k : ℝ)
      have h2 := ((hasDerivAt_stdExp ((k : ℝ) * ξ)).scomp ξ h1).const_mul c⁻¹
      have hval : c⁻¹ * ((k : ℝ) • (2 * Real.pi * Complex.I * stdExp ((k : ℝ) * ξ))) =
          stdExp ((k : ℝ) * ξ) := by
        rw [Complex.real_smul]
        have hmul : ((k : ℝ) : ℂ) * (2 * Real.pi * Complex.I * stdExp ((k : ℝ) * ξ)) =
            c * stdExp ((k : ℝ) * ξ) := by
          simp only [c, Complex.ofReal_intCast]
          ring
        rw [hmul, inv_mul_cancel_left₀ hc_ne]
      exact hval ▸ h2
    have hcont : Continuous (fun s : ℝ ↦ stdExp ((k : ℝ) * s)) :=
      continuous_stdExp.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
    simp [stdExp_intCast]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
    ∫ ξ in (0 : ℝ)..1, ∑ i ∈ s, f i ξ = ∑ i ∈ s, ∫ ξ in (0 : ℝ)..1, f i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_int : IntervalIntegrable (f a) MeasureTheory.volume 0 1 :=
      hf a (Finset.mem_insert_self _ _)
    have hs_int : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1 :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : IntervalIntegrable (fun ξ ↦ ∑ i ∈ s, f i ξ) MeasureTheory.volume 0 1 := by
      clear ha ha_int ih hf
      induction s using Finset.induction_on with
      | empty => simp [intervalIntegrable_const]
      | insert b t hb iht =>
        simp_rw [Finset.sum_insert hb]
        exact (hs_int b (Finset.mem_insert_self _ _)).add
          (iht fun i hi ↦ hs_int i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add ha_int hsum_int, ih hs_int]

private lemma norm_sum_Ico_stdExp_neg_le_expSumCap {A B : ℤ} (hAB : A ≤ B) (ξ : ℝ) :
    ‖∑ m ∈ Finset.Ico A B, stdExp (-(m : ℝ) * ξ)‖ ≤ Real.expSumCap ((B - A : ℤ) : ℝ) ξ := by
  have hIco : Finset.Ico A B = Finset.Ioc (A - 1) (B - 1) := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  rw [hIco]
  have hcongr : ∑ m ∈ Finset.Ioc (A - 1) (B - 1), stdExp (-(m : ℝ) * ξ) =
      ∑ m ∈ Finset.Ioc (A - 1) (B - 1), stdExp ((m : ℝ) * (-ξ)) :=
    Finset.sum_congr rfl fun m _ ↦ by rw [mul_neg, neg_mul]
  rw [hcongr]
  have hbound := norm_sum_Ioc_stdExp_le_expSumCap (A := A - 1) (B := B - 1) (by omega) (-ξ)
  rwa [show (B - 1) - (A - 1) = B - A by omega, Real.expSumCap_neg_right] at hbound

private lemma measurable_expSumCap (Y : ℝ) : Measurable (Real.expSumCap Y) := by
  have heq : Real.expSumCap Y =
      fun ξ ↦ if Real.distInt ξ = 0 then Y else min Y (Real.distInt ξ)⁻¹ :=
    funext fun ξ ↦ Real.expSumCap_def Y ξ
  rw [heq]
  exact Measurable.ite
    (measurableSet_eq_fun Real.continuous_distInt.measurable measurable_const)
    measurable_const
    (measurable_const.min Real.continuous_distInt.measurable.inv)

private lemma intervalIntegrable_expSumCap_mul_norm {Y M : ℝ} (hY : 0 ≤ Y) {g : ℝ → ℂ}
    (hg : Continuous g) (hbound : ∀ ξ, ‖g ξ‖ ≤ M) :
    IntervalIntegrable (fun ξ ↦ Real.expSumCap Y ξ * ‖g ξ‖) MeasureTheory.volume 0 1 := by
  have hmeas : Measurable (fun ξ ↦ Real.expSumCap Y ξ * ‖g ξ‖) :=
    (measurable_expSumCap Y).mul hg.norm.measurable
  rw [intervalIntegrable_iff]
  have hvol : MeasureTheory.volume (Set.uIoc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Set.uIoc_of_le zero_le_one, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  refine (MeasureTheory.integrableOn_const (C := Y * M) (hs := hvol)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (mul_nonneg (Real.expSumCap_nonneg hY ξ) (norm_nonneg _))]
  exact mul_le_mul (Real.expSumCap_le_left Y ξ) (hbound ξ) (norm_nonneg _) hY

/-- Dirichlet-kernel window bound on integer intervals: for integers $A \le B \le C$ and any
sequence $a : \mathbb{Z} \to \mathbb{C}$,
$$\Bigl|\sum_{A \le n < B} a_n\Bigr| \le \int_0^1 \kappa(B - A, \xi)
\Bigl|\sum_{A \le n < C} a_n\,e(n\xi)\Bigr|\,d\xi,$$
where $\kappa(Y, \xi) = \min(Y, \|\xi\|^{-1})$ (`Real.expSumCap`). -/
theorem norm_sum_Ico_int_le_integral_expSumCap {A B C : ℤ} (hAB : A ≤ B) (hBC : B ≤ C)
    (a : ℤ → ℂ) :
    ‖∑ n ∈ Finset.Ico A B, a n‖ ≤
      ∫ ξ in (0 : ℝ)..1, Real.expSumCap ((B - A : ℤ) : ℝ) ξ *
        ‖∑ n ∈ Finset.Ico A C, a n * stdExp ((n : ℝ) * ξ)‖ := by
  let D : ℝ → ℂ := fun ξ ↦ ∑ m ∈ Finset.Ico A B, stdExp (-(m : ℝ) * ξ)
  let S : ℝ → ℂ := fun ξ ↦ ∑ n ∈ Finset.Ico A C, a n * stdExp ((n : ℝ) * ξ)
  have hD_cont : Continuous D := by fun_prop
  have hS_cont : Continuous S := by fun_prop
  have hident : ∫ ξ in (0 : ℝ)..1, D ξ * S ξ = ∑ n ∈ Finset.Ico A B, a n := by
    have hexp : ∀ ξ : ℝ, D ξ * S ξ =
        ∑ m ∈ Finset.Ico A B, ∑ n ∈ Finset.Ico A C,
          a n * stdExp (((n - m : ℤ) : ℝ) * ξ) := fun ξ ↦ by
      dsimp [D, S]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show stdExp (-(m : ℝ) * ξ) * (a n * stdExp ((n : ℝ) * ξ)) =
          a n * (stdExp (-(m : ℝ) * ξ) * stdExp ((n : ℝ) * ξ)) by ring, ← stdExp_add]
      congr 2
      push_cast
      ring
    simp_rw [hexp]
    rw [intervalIntegral_finset_sum _ _ fun m _ ↦
      (show Continuous fun ξ : ℝ ↦ ∑ n ∈ Finset.Ico A C,
        a n * stdExp (((n - m : ℤ) : ℝ) * ξ) by fun_prop).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [intervalIntegral_finset_sum _ _ fun n _ ↦
      (show Continuous fun ξ : ℝ ↦
        a n * stdExp (((n - m : ℤ) : ℝ) * ξ) by fun_prop).intervalIntegrable 0 1]
    have hterm : ∀ n ∈ Finset.Ico A C,
        ∫ ξ in (0 : ℝ)..1, a n * stdExp (((n - m : ℤ) : ℝ) * ξ) =
          if n = m then a n else 0 := fun n _ ↦ by
      rw [intervalIntegral.integral_const_mul, integral_stdExp_int_mul_unit (n - m)]
      by_cases hnm : n = m
      · simp [hnm]
      · simp [hnm, sub_ne_zero.mpr hnm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hm' : m ∈ Finset.Ico A C := by
      rw [Finset.mem_Ico] at hm ⊢
      omega
    simp [hm']
  have hY : 0 ≤ ((B - A : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hAB
  have hS_bound : ∀ ξ : ℝ, ‖S ξ‖ ≤ ∑ n ∈ Finset.Ico A C, ‖a n‖ := fun ξ ↦ by
    calc ‖S ξ‖ ≤ ∑ n ∈ Finset.Ico A C, ‖a n * stdExp ((n : ℝ) * ξ)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Ico A C, ‖a n‖ := by simp [norm_stdExp]
  have hint_lhs : IntervalIntegrable (fun ξ ↦ ‖D ξ * S ξ‖) MeasureTheory.volume 0 1 :=
    (hD_cont.mul hS_cont).norm.intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable
      (fun ξ ↦ Real.expSumCap ((B - A : ℤ) : ℝ) ξ * ‖S ξ‖) MeasureTheory.volume 0 1 :=
    intervalIntegrable_expSumCap_mul_norm hY hS_cont hS_bound
  calc ‖∑ n ∈ Finset.Ico A B, a n‖
      = ‖∫ ξ in (0 : ℝ)..1, D ξ * S ξ‖ := by rw [hident]
    _ ≤ ∫ ξ in (0 : ℝ)..1, ‖D ξ * S ξ‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ ξ in (0 : ℝ)..1, Real.expSumCap ((B - A : ℤ) : ℝ) ξ * ‖S ξ‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun ξ _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_sum_Ico_stdExp_neg_le_expSumCap hAB ξ)
          (norm_nonneg _)

/-- Dirichlet-kernel window bound for real endpoints: for $x \le y \le z$ in $\mathbb{R}$ and any
sequence $a : \mathbb{Z} \to \mathbb{C}$,
$$\Bigl|\sum_{x \le n < y} a_n\Bigr| \le \int_0^1 \kappa(y - x + 1, \xi)
\Bigl|\sum_{x \le n < z} a_n\,e(n\xi)\Bigr|\,d\xi.$$ -/
theorem norm_sum_Ico_real_le_integral_expSumCap {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z)
    (a : ℤ → ℂ) :
    ‖∑ n ∈ Finset.Ico ⌈x⌉ ⌈y⌉, a n‖ ≤
      ∫ ξ in (0 : ℝ)..1, Real.expSumCap (y - x + 1) ξ *
        ‖∑ n ∈ Finset.Ico ⌈x⌉ ⌈z⌉, a n * stdExp ((n : ℝ) * ξ)‖ := by
  have hAB : ⌈x⌉ ≤ ⌈y⌉ := Int.ceil_mono hxy
  have hBC : ⌈y⌉ ≤ ⌈z⌉ := Int.ceil_mono hyz
  have hlen : ((⌈y⌉ - ⌈x⌉ : ℤ) : ℝ) ≤ y - x + 1 := by
    have hx : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
    have hy : (⌈y⌉ : ℝ) < y + 1 := Int.ceil_lt_add_one y
    push_cast
    linarith
  have hS_cont : Continuous (fun ξ : ℝ ↦ ∑ n ∈ Finset.Ico ⌈x⌉ ⌈z⌉, a n * stdExp ((n : ℝ) * ξ)) :=
    by fun_prop
  have hS_bound : ∀ ξ : ℝ,
      ‖∑ n ∈ Finset.Ico ⌈x⌉ ⌈z⌉, a n * stdExp ((n : ℝ) * ξ)‖ ≤
        ∑ n ∈ Finset.Ico ⌈x⌉ ⌈z⌉, ‖a n‖ := fun ξ ↦ by
    calc ‖∑ n ∈ Finset.Ico ⌈x⌉ ⌈z⌉, a n * stdExp ((n : ℝ) * ξ)‖
        ≤ ∑ n ∈ Finset.Ico ⌈x⌉ ⌈z⌉, ‖a n * stdExp ((n : ℝ) * ξ)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Ico ⌈x⌉ ⌈z⌉, ‖a n‖ := by simp [norm_stdExp]
  have hint1 := intervalIntegrable_expSumCap_mul_norm
    (show 0 ≤ ((⌈y⌉ - ⌈x⌉ : ℤ) : ℝ) by exact_mod_cast sub_nonneg.mpr hAB) hS_cont hS_bound
  have hint2 := intervalIntegrable_expSumCap_mul_norm (by linarith : 0 ≤ y - x + 1) hS_cont hS_bound
  refine (norm_sum_Ico_int_le_integral_expSumCap hAB hBC a).trans ?_
  refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun ξ _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (Real.expSumCap_mono_left hlen ξ) (norm_nonneg _)

/-- Dirichlet-kernel window bound for real endpoints and natural-number indices: for
$x \le y \le z$ in $\mathbb{R}$ and any sequence $a : \mathbb{N} \to \mathbb{C}$,
$$\Bigl|\sum_{n \in [\lceil x \rceil_+, \lceil y \rceil_+)} a_n\Bigr| \le
\int_0^1 \kappa(y - x + 1, \xi)
\Bigl|\sum_{n \in [\lceil x \rceil_+, \lceil z \rceil_+)} a_n\,e(n\xi)\Bigr|\,d\xi.$$ -/
theorem norm_sum_Ico_nat_real_le_integral_expSumCap {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z)
    (a : ℕ → ℂ) :
    ‖∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈y⌉₊, a n‖ ≤
      ∫ ξ in (0 : ℝ)..1, Real.expSumCap (y - x + 1) ξ *
        ‖∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈z⌉₊, a n * stdExp ((n : ℝ) * ξ)‖ := by
  have hAB : (⌈x⌉₊ : ℤ) ≤ (⌈y⌉₊ : ℤ) := by exact_mod_cast Nat.ceil_mono hxy
  have hBC : (⌈y⌉₊ : ℤ) ≤ (⌈z⌉₊ : ℤ) := by exact_mod_cast Nat.ceil_mono hyz
  have hlen : (((⌈y⌉₊ : ℤ) - (⌈x⌉₊ : ℤ) : ℤ) : ℝ) ≤ y - x + 1 := by
    push_cast
    by_cases hy : 0 ≤ y
    · have hx : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      have hy' : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy
      linarith
    · have hceil : ⌈y⌉₊ = 0 := Nat.ceil_eq_zero.mpr (le_of_not_ge hy)
      have hceilx : ⌈x⌉₊ = 0 := Nat.ceil_eq_zero.mpr (hxy.trans (le_of_not_ge hy))
      rw [hceil, hceilx]
      simp only [Nat.cast_zero, sub_self]
      linarith
  let aZ : ℤ → ℂ := fun n ↦ a n.toNat
  have hsum_nat_int : ∀ (M₁ M₂ : ℕ) (f : ℕ → ℂ),
      ∑ n ∈ Finset.Ico M₁ M₂, f n = ∑ n ∈ Finset.Ico (M₁ : ℤ) (M₂ : ℤ), f n.toNat := by
    intro M₁ M₂ f
    refine Finset.sum_nbij (Nat.cast : ℕ → ℤ)
      (fun n hn ↦ by rw [Finset.mem_Ico] at hn ⊢; omega)
      (fun _ _ _ _ e ↦ Int.ofNat.inj e)
      (fun m hm ↦ ?_)
      (fun n _ ↦ by simp)
    rw [Set.mem_image]
    rw [Finset.mem_coe, Finset.mem_Ico] at hm
    exact ⟨m.toNat, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
      Int.toNat_of_nonneg (by omega)⟩
  have hL : ∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈y⌉₊, a n = ∑ n ∈ Finset.Ico (⌈x⌉₊ : ℤ) (⌈y⌉₊ : ℤ), aZ n :=
    hsum_nat_int ⌈x⌉₊ ⌈y⌉₊ a
  have hR : ∀ ξ : ℝ,
      ∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈z⌉₊, a n * stdExp ((n : ℝ) * ξ) =
        ∑ n ∈ Finset.Ico (⌈x⌉₊ : ℤ) (⌈z⌉₊ : ℤ), aZ n * stdExp ((n : ℝ) * ξ) := fun ξ ↦ by
    rw [hsum_nat_int ⌈x⌉₊ ⌈z⌉₊ (fun n ↦ a n * stdExp ((n : ℝ) * ξ))]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    have hm_cast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    simp only [aZ, hm_cast]
  rw [hL]
  simp_rw [hR]
  have hS_cont : Continuous
      (fun ξ : ℝ ↦ ∑ n ∈ Finset.Ico (⌈x⌉₊ : ℤ) (⌈z⌉₊ : ℤ), aZ n * stdExp ((n : ℝ) * ξ)) := by
    fun_prop
  have hS_bound : ∀ ξ : ℝ,
      ‖∑ n ∈ Finset.Ico (⌈x⌉₊ : ℤ) (⌈z⌉₊ : ℤ), aZ n * stdExp ((n : ℝ) * ξ)‖ ≤
        ∑ n ∈ Finset.Ico (⌈x⌉₊ : ℤ) (⌈z⌉₊ : ℤ), ‖aZ n‖ := fun ξ ↦ by
    calc ‖∑ n ∈ Finset.Ico (⌈x⌉₊ : ℤ) (⌈z⌉₊ : ℤ), aZ n * stdExp ((n : ℝ) * ξ)‖
        ≤ ∑ n ∈ Finset.Ico (⌈x⌉₊ : ℤ) (⌈z⌉₊ : ℤ), ‖aZ n * stdExp ((n : ℝ) * ξ)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Ico (⌈x⌉₊ : ℤ) (⌈z⌉₊ : ℤ), ‖aZ n‖ := by simp [norm_stdExp]
  have hint1 := intervalIntegrable_expSumCap_mul_norm
    (show 0 ≤ (((⌈y⌉₊ : ℤ) - (⌈x⌉₊ : ℤ) : ℤ) : ℝ) by exact_mod_cast sub_nonneg.mpr hAB)
    hS_cont hS_bound
  have hint2 := intervalIntegrable_expSumCap_mul_norm (by linarith : 0 ≤ y - x + 1) hS_cont hS_bound
  refine (norm_sum_Ico_int_le_integral_expSumCap hAB hBC aZ).trans ?_
  refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun ξ _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (Real.expSumCap_mono_left hlen ξ) (norm_nonneg _)

/-! ### Shifted Weyl--van der Corput inequalities on half-open natural intervals -/

private lemma norm_sq_sum_eq_re_double_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (f i * star (f j)).re := by
  have h1 : ‖∑ i ∈ s, f i‖ ^ 2 = ((∑ i ∈ s, f i) * star (∑ i ∈ s, f i)).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1, star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, Complex.re_sum]

private lemma sum_Ico_shift_step_eq {a b K H r : ℕ} {f : ℤ → ℂ} (hr : r < H)
    (hsupp : ∀ m, m ∉ Finset.Ico (a : ℤ) (b : ℤ) → f m = 0) :
    ∑ n ∈ Finset.Ico (a : ℤ) ((b : ℤ) + (K * (H - 1) : ℕ)), f (n - (K * r : ℕ)) =
      ∑ m ∈ Finset.Ico (a : ℤ) (b : ℤ), f m := by
  have hr_le : r ≤ H - 1 := by omega
  have hKr : K * r ≤ K * (H - 1) := Nat.mul_le_mul_left K hr_le
  have hsub :
      (Finset.Ico (a : ℤ) ((b : ℤ) + (K * (H - 1) : ℕ))).filter
        (fun n ↦ n - ((K * r : ℕ) : ℤ) ∈ Finset.Ico (a : ℤ) (b : ℤ)) =
      (Finset.Ico (a : ℤ) (b : ℤ)).image (fun m ↦ m + ((K * r : ℕ) : ℤ)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
    refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨n - (K * r : ℕ), ⟨h1, h2⟩, sub_add_cancel _ _⟩,
      fun ⟨m, ⟨h1, h2⟩, heq⟩ ↦ ?_⟩
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  rw [← Finset.sum_filter_of_ne
    (p := fun n ↦ n - ((K * r : ℕ) : ℤ) ∈ Finset.Ico (a : ℤ) (b : ℤ))]
  · rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [add_sub_cancel_right]
  · intro n _ hne
    by_contra hnot
    exact hne (hsupp (n - (K * r : ℕ)) hnot)

private lemma card_filter_sub_eq (H : ℕ) {h : ℤ} (hh : h ∈ Finset.Ioo (-(H : ℤ)) H) :
    (((Finset.range H ×ˢ Finset.range H).filter (fun p ↦ (p.2 : ℤ) - p.1 = h)).card : ℝ) =
      (H : ℝ) - |(h : ℝ)| := by
  rw [Finset.mem_Ioo] at hh
  set k : ℕ := h.natAbs
  have hcard :
      ((Finset.range H ×ˢ Finset.range H).filter (fun p ↦ (p.2 : ℤ) - p.1 = h)).card = H - k := by
    by_cases h0 : 0 ≤ h
    · have hk : (k : ℤ) = h := Int.natAbs_of_nonneg h0
      have hbij : (Finset.range H ×ˢ Finset.range H).filter (fun p ↦ (p.2 : ℤ) - p.1 = h) =
          (Finset.range (H - k)).image (fun r₁ ↦ (r₁, r₁ + k)) := by
        ext ⟨r₁, r₂⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
          Prod.mk.injEq]
        exact ⟨fun ⟨⟨_, _⟩, _⟩ ↦ ⟨r₁, by omega, rfl, by omega⟩,
          fun ⟨_, _, _, _⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩⟩
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ e ↦ (Prod.mk.inj e).1), Finset.card_range]
    · have hk : (k : ℤ) = -h := by omega
      have hbij : (Finset.range H ×ˢ Finset.range H).filter (fun p ↦ (p.2 : ℤ) - p.1 = h) =
          (Finset.range (H - k)).image (fun r₂ ↦ (r₂ + k, r₂)) := by
        ext ⟨r₁, r₂⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
          Prod.mk.injEq]
        exact ⟨fun ⟨⟨_, _⟩, _⟩ ↦ ⟨r₂, by omega, by omega, rfl⟩,
          fun ⟨_, _, _, _⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩⟩
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ e ↦ (Prod.mk.inj e).2), Finset.card_range]
  rw [hcard, Nat.cast_sub (by omega : k ≤ H)]
  have hkR : (k : ℝ) = |(h : ℝ)| := by
    dsimp [k]
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hkR]

private lemma sum_Ico_shift_sub_eq_add {a b : ℤ} {ξ : ℤ → ℂ} (s : ℤ)
    (hsupp : ∀ m, m ∉ Finset.Ico a b → ξ m = 0) :
    ∑ m ∈ Finset.Ico a b, ξ m * star (ξ (m - s)) =
      ∑ m ∈ Finset.Ico a b, ξ (m + s) * star (ξ m) := by
  have h1 := (Finset.sum_filter_of_ne (s := Finset.Ico a b)
    (p := fun m ↦ m - s ∈ Finset.Ico a b) (f := fun m ↦ ξ m * star (ξ (m - s))) fun m _ e ↦ by
      by_contra hnot
      exact e (by rw [hsupp (m - s) hnot, star_zero, mul_zero])).symm
  have h2 := (Finset.sum_filter_of_ne (s := Finset.Ico a b)
    (p := fun m ↦ m + s ∈ Finset.Ico a b) (f := fun m ↦ ξ (m + s) * star (ξ m)) fun m _ e ↦ by
      by_contra hnot
      exact e (by rw [hsupp (m + s) hnot, zero_mul])).symm
  rw [h1, h2]
  refine Finset.sum_nbij (fun m ↦ m - s) ?_ (fun _ _ _ _ e ↦ sub_left_inj.mp e) ?_
    (fun _ _ ↦ by rw [sub_add_cancel])
  · intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.2, by simpa [sub_add_cancel] using hm.1⟩
  · intro m' hm'
    rw [Set.mem_image]
    rw [Finset.mem_coe, Finset.mem_filter] at hm'
    exact ⟨m' + s, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hm'.2, by simpa using hm'.1⟩),
      add_sub_cancel_right m' s⟩

/-- Shifted Weyl--van der Corput inequality on a half-open natural-number interval $[a, b)$:
for any $\xi : \mathbb{N} \to \mathbb{C}$, shift step $K \in \mathbb{N}$, and $H \ge 1$,
$$\Bigl|\sum_{n \in [a, b)} \xi(n)\Bigr|^2 \le
\frac{|I| + K(H - 1)}{H} \sum_{n \in I} |\xi(n)|^2 +
\frac{2(|I| + K(H - 1))}{H} \sum_{1 \le h < H} \Bigl(1 - \frac{h}{H}\Bigr)
\mathrm{Re} \sum_{\substack{n \in I \\ n + Kh \in I}} \xi(n + Kh)\,\overline{\xi(n)},$$
where $I = [a, b) \cap \mathbb{N}$. -/
theorem norm_sum_Ico_nat_sq_le_weylVanDerCorput_shift {a b K H : ℕ} {ξ : ℕ → ℂ} (hH : 1 ≤ H) :
    ‖∑ n ∈ Finset.Ico a b, ξ n‖ ^ 2 ≤
      ((((Finset.Ico a b).card : ℝ) + (K : ℝ) * ((H - 1 : ℕ) : ℝ)) / H) *
          ∑ n ∈ Finset.Ico a b, ‖ξ n‖ ^ 2 +
        (2 * (((Finset.Ico a b).card : ℝ) + (K : ℝ) * ((H - 1 : ℕ) : ℝ)) / H) *
          ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) *
            (∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + K * h ∈ Finset.Ico a b),
              ξ (n + K * h) * star (ξ n)).re := by
  rcases le_or_gt b a with hba | hab
  · have hemp : Finset.Ico a b = ∅ := Finset.Ico_eq_empty (not_lt.mpr hba)
    simp [hemp]
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  set I : Finset ℤ := Finset.Ico (a : ℤ) (b : ℤ)
  set J : Finset ℤ := Finset.Ico (a : ℤ) ((b : ℤ) + (K * (H - 1) : ℕ))
  let g : ℤ → ℂ := fun m ↦ if m ∈ I then ξ m.toNat else 0
  have hsupp : ∀ m, m ∉ I → g m = 0 := fun m hm ↦ by simp [g, hm]
  have hJ_card : (J.card : ℝ) = ((Finset.Ico a b).card : ℝ) + (K : ℝ) * ((H - 1 : ℕ) : ℝ) := by
    have hcard_eq : J.card = (Finset.Ico a b).card + K * (H - 1) := by
      rw [Int.card_Ico, Nat.card_Ico]
      omega
    rw [hcard_eq, Nat.cast_add, Nat.cast_mul]
  have hsum_I : ∑ n ∈ Finset.Ico a b, ξ n = ∑ m ∈ I, g m := by
    refine Finset.sum_nbij (Nat.cast : ℕ → ℤ)
      (fun n hn ↦ by simp only [I, Finset.mem_Ico] at hn ⊢; omega)
      (fun _ _ _ _ e ↦ Int.ofNat.inj e)
      (fun m hm ↦ ?_)
      (fun n hn ↦ by
        have hm : (n : ℤ) ∈ I := by simp only [I, Finset.mem_Ico] at hn ⊢; omega
        simp [g, hm])
    rw [Set.mem_image]
    simp only [I, Finset.mem_coe, Finset.mem_Ico] at hm
    exact ⟨m.toNat, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
      Int.toNat_of_nonneg (by omega)⟩
  have hnorm_I : ∑ n ∈ Finset.Ico a b, ‖ξ n‖ ^ 2 = ∑ m ∈ I, ‖g m‖ ^ 2 := by
    refine Finset.sum_nbij (Nat.cast : ℕ → ℤ)
      (fun n hn ↦ by simp only [I, Finset.mem_Ico] at hn ⊢; omega)
      (fun _ _ _ _ e ↦ Int.ofNat.inj e)
      (fun m hm ↦ ?_)
      (fun n hn ↦ by
        have hm : (n : ℤ) ∈ I := by simp only [I, Finset.mem_Ico] at hn ⊢; omega
        simp [g, hm])
    rw [Set.mem_image]
    simp only [I, Finset.mem_coe, Finset.mem_Ico] at hm
    exact ⟨m.toNat, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
      Int.toNat_of_nonneg (by omega)⟩
  have havg : (H : ℂ) * ∑ m ∈ I, g m =
      ∑ n ∈ J, ∑ r ∈ Finset.range H, g (n - (K * r : ℕ)) := by
    rw [Finset.sum_comm]
    calc (H : ℂ) * ∑ m ∈ I, g m
        = ∑ _r ∈ Finset.range H, ∑ m ∈ I, g m := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = _ := Finset.sum_congr rfl fun _ hr ↦
          (sum_Ico_shift_step_eq (Finset.mem_range.mp hr) hsupp).symm
  have hcs : (H : ℝ) ^ 2 * ‖∑ m ∈ I, g m‖ ^ 2 ≤
      (J.card : ℝ) * ∑ n ∈ J, ‖∑ r ∈ Finset.range H, g (n - (K * r : ℕ))‖ ^ 2 := by
    calc (H : ℝ) ^ 2 * ‖∑ m ∈ I, g m‖ ^ 2
        = ‖∑ n ∈ J, ∑ r ∈ Finset.range H, g (n - (K * r : ℕ))‖ ^ 2 := by
          rw [← havg, norm_mul, Complex.norm_natCast, mul_pow]
      _ ≤ (∑ n ∈ J, ‖∑ r ∈ Finset.range H, g (n - (K * r : ℕ))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (J.card : ℝ) * ∑ n ∈ J, ‖∑ r ∈ Finset.range H, g (n - (K * r : ℕ))‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
  let F : ℤ → ℝ := fun h ↦ (∑ m ∈ I, g m * star (g (m - (K : ℤ) * h))).re
  have hexpand : ∑ n ∈ J, ‖∑ r ∈ Finset.range H, g (n - (K * r : ℕ))‖ ^ 2 =
      (H : ℝ) * ∑ h ∈ Finset.Ioo (-(H : ℤ)) H, (1 - |(h : ℝ)| / H) * F h := by
    have h1 : ∑ n ∈ J, ‖∑ r ∈ Finset.range H, g (n - (K * r : ℕ))‖ ^ 2 =
        ∑ p ∈ Finset.range H ×ˢ Finset.range H, F ((p.2 : ℤ) - p.1) := by
      calc ∑ n ∈ J, ‖∑ r ∈ Finset.range H, g (n - (K * r : ℕ))‖ ^ 2
          = ∑ n ∈ J, ∑ r₁ ∈ Finset.range H, ∑ r₂ ∈ Finset.range H,
              (g (n - (K * r₁ : ℕ)) * star (g (n - (K * r₂ : ℕ)))).re :=
            Finset.sum_congr rfl fun _ _ ↦ norm_sq_sum_eq_re_double_sum _ _
        _ = ∑ r₁ ∈ Finset.range H, ∑ r₂ ∈ Finset.range H,
              ∑ n ∈ J, (g (n - (K * r₁ : ℕ)) * star (g (n - (K * r₂ : ℕ)))).re := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r₁ ∈ Finset.range H, ∑ r₂ ∈ Finset.range H, F ((r₂ : ℤ) - r₁) := by
            refine Finset.sum_congr rfl fun r₁ hr₁ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
            rw [← Complex.re_sum]
            have hsh := sum_Ico_shift_step_eq (a := a) (b := b) (K := K) (H := H) (r := r₁)
              (f := fun m ↦ g m * star (g (m - (K : ℤ) * ((r₂ : ℤ) - r₁))))
              (Finset.mem_range.mp hr₁) (fun m hm ↦ by rw [hsupp m hm, zero_mul])
            have hprod : ∑ n ∈ J, g (n - (K * r₁ : ℕ)) * star (g (n - (K * r₂ : ℕ))) =
                ∑ m ∈ I, g m * star (g (m - (K : ℤ) * ((r₂ : ℤ) - r₁))) :=
              (Finset.sum_congr rfl fun n _ ↦ by
                have hidx : (n - ((K * r₁ : ℕ) : ℤ)) - (K : ℤ) * ((r₂ : ℤ) - r₁) =
                    n - ((K * r₂ : ℕ) : ℤ) := by
                  push_cast
                  ring
                rw [hidx]).trans hsh
            rw [hprod]
        _ = _ := by rw [Finset.sum_product]
    have hmaps : ∀ p ∈ Finset.range H ×ˢ Finset.range H,
        ((p.2 : ℤ) - p.1) ∈ Finset.Ioo (-(H : ℤ)) H := fun p hp ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_Ioo]
      omega
    rw [h1, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const,
      nsmul_eq_mul, card_filter_sub_eq H hh, ← mul_assoc,
      show (H : ℝ) * (1 - |(h : ℝ)| / H) = (H : ℝ) - |(h : ℝ)| by field_simp]
  let G : ℤ → ℝ := fun h ↦ (1 - |(h : ℝ)| / H) * F h
  have hpart : Finset.Ioo (-(H : ℤ)) H =
      insert 0 ((Finset.Ico 1 H).image (fun h : ℕ ↦ (h : ℤ)) ∪
        (Finset.Ico 1 H).image (fun h : ℕ ↦ -(h : ℤ))) := by
    ext z
    simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_Ico]
    refine ⟨fun ⟨_, _⟩ ↦ ?_, by rintro (rfl | ⟨_, ⟨_, _⟩, rfl⟩ | ⟨_, ⟨_, _⟩, rfl⟩) <;> omega⟩
    rcases lt_trichotomy z 0 with _ | rfl | _
    · exact Or.inr (Or.inr ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩)
  have hfold : ∑ h ∈ Finset.Ioo (-(H : ℤ)) H, G h =
      G 0 + ∑ h ∈ Finset.Ico 1 H, (G (h : ℤ) + G (-(h : ℤ))) := by
    rw [hpart, Finset.sum_insert (by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico, not_or, not_exists, not_and]
        exact ⟨fun _ ⟨_, _⟩ _ ↦ by omega, fun _ ⟨_, _⟩ _ ↦ by omega⟩),
      Finset.sum_union (Finset.disjoint_left.mpr fun z h1 h2 ↦ by
        simp only [Finset.mem_image, Finset.mem_Ico] at h1 h2
        rcases h1 with ⟨_, ⟨_, _⟩, rfl⟩
        rcases h2 with ⟨_, ⟨_, _⟩, _⟩
        omega),
      Finset.sum_image (f := G) (g := fun h : ℕ ↦ (h : ℤ)) (fun _ _ _ _ e ↦ Int.ofNat.inj e),
      Finset.sum_image (f := G) (g := fun h : ℕ ↦ -(h : ℤ))
        (fun _ _ _ _ e ↦ Int.ofNat.inj (neg_inj.mp e)), ← Finset.sum_add_distrib]
  have hG0 : G 0 = ∑ m ∈ I, ‖g m‖ ^ 2 := by
    simp only [G, F, Int.cast_zero, abs_zero, zero_div, sub_zero, one_mul, mul_zero,
      Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hpair : ∀ h : ℕ, G (h : ℤ) + G (-(h : ℤ)) =
      2 * ((1 - (h : ℝ) / H) *
        (∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + K * h ∈ Finset.Ico a b),
          ξ (n + K * h) * star (ξ n)).re) := by
    intro h
    have hshift_nat : ∑ m ∈ I, g (m + (K : ℤ) * h) * star (g m) =
        ∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + K * h ∈ Finset.Ico a b),
          ξ (n + K * h) * star (ξ n) := by
      rw [(Finset.sum_filter_of_ne (s := I) (p := fun m ↦ m + (K : ℤ) * h ∈ I) fun m _ e ↦ by
        by_contra hnot
        exact e (by rw [hsupp (m + (K : ℤ) * h) hnot, zero_mul])).symm]
      refine (Finset.sum_nbij (Nat.cast : ℕ → ℤ)
        (fun n hn ↦ by
          simp only [I, Finset.mem_filter, Finset.mem_Ico] at hn ⊢
          omega)
        (fun _ _ _ _ e ↦ Int.ofNat.inj e)
        (fun z hz ↦ ?_)
        (fun n hn ↦ ?_)).symm
      · rw [Set.mem_image]
        simp only [I, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hz
        exact ⟨z.toNat,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩),
          Int.toNat_of_nonneg (by omega)⟩
      · simp only [Finset.mem_filter, Finset.mem_Ico] at hn
        have hm1 : (n : ℤ) ∈ I := by simp only [I, Finset.mem_Ico]; omega
        have hm2 : (n : ℤ) + (K : ℤ) * h ∈ I := by simp only [I, Finset.mem_Ico]; omega
        simp [g, hm1, hm2, show ((n : ℤ) + (K : ℤ) * h).toNat = n + K * h by omega]
    have hpos : F (h : ℤ) =
        (∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + K * h ∈ Finset.Ico a b),
          ξ (n + K * h) * star (ξ n)).re := by
      change (∑ m ∈ I, g m * star (g (m - (K : ℤ) * h))).re = _
      rw [sum_Ico_shift_sub_eq_add ((K : ℤ) * h) hsupp, hshift_nat]
    have hneg : F (-(h : ℤ)) =
        (∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + K * h ∈ Finset.Ico a b),
          ξ (n + K * h) * star (ξ n)).re := by
      change (∑ m ∈ I, g m * star (g (m - (K : ℤ) * -(h : ℤ)))).re = _
      rw [← hshift_nat]
      simp only [mul_neg, sub_neg_eq_add, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← show star (g (m + (K : ℤ) * h) * star (g m)) = g m * star (g (m + (K : ℤ) * h)) by
        rw [star_mul, star_star, mul_comm], Complex.star_def, Complex.conj_re]
    change (1 - |((h : ℤ) : ℝ)| / H) * F (h : ℤ) +
        (1 - |((-(h : ℤ) : ℤ) : ℝ)| / H) * F (-(h : ℤ)) = _
    rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg h), hpos, hneg]
    ring
  rw [hexpand] at hcs
  have hdiv : ‖∑ m ∈ I, g m‖ ^ 2 ≤
      ((J.card : ℝ) / H) * ∑ h ∈ Finset.Ioo (-(H : ℤ)) H, G h := by
    refine ((le_div_iff₀' (sq_pos_of_pos hH_pos)).mpr hcs).trans_eq ?_
    dsimp [G]
    field_simp
  rw [hsum_I, hnorm_I]
  refine hdiv.trans_eq ?_
  rw [hfold, hG0, Finset.sum_congr rfl (fun h _ ↦ hpair h), ← Finset.mul_sum, hJ_card]
  ring

/-- Weighted van der Corput inequality on $[a, b)$ for unimodular phases $e(f(n))$: for
$1 \le H \le |I|$ where $I = [a, b) \cap \mathbb{N}$,
$$\Bigl|\sum_{n \in I} e(f(n))\Bigr|^2 \le \frac{2 |I|^2}{H} +
\frac{4 |I|}{H} \sum_{1 \le h < H} \Bigl(1 - \frac{h}{H}\Bigr)
\Bigl|\sum_{\substack{n \in I \\ n + h \in I}} e\bigl(f(n + h) - f(n)\bigr)\Bigr|.$$ -/
theorem norm_sum_Ico_nat_sq_le_vanDerCorput_weighted {a b H : ℕ} (f : ℕ → ℝ) (hH : 1 ≤ H)
    (hHI : H ≤ (Finset.Ico a b).card) :
    ‖∑ n ∈ Finset.Ico a b, stdExp (f n)‖ ^ 2 ≤
      2 * ((Finset.Ico a b).card : ℝ) ^ 2 / H +
        4 * (((Finset.Ico a b).card : ℝ) / H) *
          ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) *
            ‖∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + h ∈ Finset.Ico a b),
              stdExp (f (n + h) - f n)‖ := by
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hbase := norm_sum_Ico_nat_sq_le_weylVanDerCorput_shift (a := a) (b := b) (K := 1) (H := H)
    (ξ := fun n ↦ stdExp (f n)) hH
  have hnorm_sum : ∑ n ∈ Finset.Ico a b, ‖stdExp (f n)‖ ^ 2 = ((Finset.Ico a b).card : ℝ) := by
    simp [norm_stdExp]
  have hfactor : (((Finset.Ico a b).card : ℝ) + (1 : ℕ) * ((H - 1 : ℕ) : ℝ)) / H ≤
      2 * ((Finset.Ico a b).card : ℝ) / H := by
    refine div_le_div_of_nonneg_right ?_ hH_pos.le
    have hHle : ((H - 1 : ℕ) : ℝ) ≤ ((Finset.Ico a b).card : ℝ) := by
      exact_mod_cast (Nat.sub_le H 1).trans hHI
    simp only [Nat.cast_one, one_mul]
    linarith
  have hsum_re :
      ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) *
        (∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + 1 * h ∈ Finset.Ico a b),
          stdExp (f (n + 1 * h)) * star (stdExp (f n))).re ≤
      ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) *
        ‖∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + h ∈ Finset.Ico a b),
          stdExp (f (n + h) - f n)‖ := by
    refine Finset.sum_le_sum fun h hh ↦ ?_
    rw [Finset.mem_Ico] at hh
    have hw : 0 ≤ 1 - (h : ℝ) / H := by
      have hle : (h : ℝ) / H ≤ 1 := (div_le_one hH_pos).mpr (by exact_mod_cast hh.2.le)
      linarith
    have hcongr :
        ∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + 1 * h ∈ Finset.Ico a b),
          stdExp (f (n + 1 * h)) * star (stdExp (f n)) =
        ∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + h ∈ Finset.Ico a b),
          stdExp (f (n + h) - f n) := by
      simp only [one_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [star_stdExp, ← stdExp_add, ← sub_eq_add_neg]
    rw [hcongr]
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hw
  have hsum_nonneg : 0 ≤ ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) *
      ‖∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + h ∈ Finset.Ico a b),
        stdExp (f (n + h) - f n)‖ := by
    refine Finset.sum_nonneg fun h hh ↦ ?_
    rw [Finset.mem_Ico] at hh
    have hw : 0 ≤ 1 - (h : ℝ) / H := by
      have hle : (h : ℝ) / H ≤ 1 := (div_le_one hH_pos).mpr (by exact_mod_cast hh.2.le)
      linarith
    exact mul_nonneg hw (norm_nonneg _)
  rw [hnorm_sum] at hbase
  calc ‖∑ n ∈ Finset.Ico a b, stdExp (f n)‖ ^ 2
      ≤ ((((Finset.Ico a b).card : ℝ) + (1 : ℕ) * ((H - 1 : ℕ) : ℝ)) / H) *
            ((Finset.Ico a b).card : ℝ) +
          (2 * (((Finset.Ico a b).card : ℝ) + (1 : ℕ) * ((H - 1 : ℕ) : ℝ)) / H) *
            ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) *
              ‖∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + h ∈ Finset.Ico a b),
                stdExp (f (n + h) - f n)‖ := by
        refine hbase.trans ?_
        gcongr
    _ ≤ (2 * ((Finset.Ico a b).card : ℝ) / H) * ((Finset.Ico a b).card : ℝ) +
          (2 * (2 * ((Finset.Ico a b).card : ℝ) / H)) *
            ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) *
              ‖∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + h ∈ Finset.Ico a b),
                stdExp (f (n + h) - f n)‖ := by
        have h1 : ((((Finset.Ico a b).card : ℝ) + (1 : ℕ) * ((H - 1 : ℕ) : ℝ)) / H) *
              ((Finset.Ico a b).card : ℝ) ≤
            (2 * ((Finset.Ico a b).card : ℝ) / H) * ((Finset.Ico a b).card : ℝ) :=
          mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
        have h2 : 2 * (((Finset.Ico a b).card : ℝ) + (1 : ℕ) * ((H - 1 : ℕ) : ℝ)) / H ≤
            2 * (2 * ((Finset.Ico a b).card : ℝ) / H) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hfactor zero_le_two
        exact add_le_add h1 (mul_le_mul_of_nonneg_right h2 hsum_nonneg)
    _ = 2 * ((Finset.Ico a b).card : ℝ) ^ 2 / H +
          4 * (((Finset.Ico a b).card : ℝ) / H) *
            ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) *
              ‖∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + h ∈ Finset.Ico a b),
                stdExp (f (n + h) - f n)‖ := by ring

/-- Classical van der Corput inequality on $[a, b)$ for unimodular phases $e(f(n))$: for
$1 \le H \le |I|$ where $I = [a, b) \cap \mathbb{N}$,
$$\Bigl|\sum_{n \in I} e(f(n))\Bigr|^2 \le \frac{2 |I|^2}{H} +
\frac{4 |I|}{H} \sum_{1 \le h < H}
\Bigl|\sum_{\substack{n \in I \\ n + h \in I}} e\bigl(f(n + h) - f(n)\bigr)\Bigr|.$$ -/
theorem norm_sum_Ico_nat_sq_le_vanDerCorput {a b H : ℕ} (f : ℕ → ℝ) (hH : 1 ≤ H)
    (hHI : H ≤ (Finset.Ico a b).card) :
    ‖∑ n ∈ Finset.Ico a b, stdExp (f n)‖ ^ 2 ≤
      2 * ((Finset.Ico a b).card : ℝ) ^ 2 / H +
        4 * (((Finset.Ico a b).card : ℝ) / H) *
          ∑ h ∈ Finset.Ico 1 H,
            ‖∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + h ∈ Finset.Ico a b),
              stdExp (f (n + h) - f n)‖ := by
  refine (norm_sum_Ico_nat_sq_le_vanDerCorput_weighted f hH hHI).trans ?_
  have hle :
      ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) *
        ‖∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + h ∈ Finset.Ico a b),
          stdExp (f (n + h) - f n)‖ ≤
      ∑ h ∈ Finset.Ico 1 H,
        ‖∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + h ∈ Finset.Ico a b),
          stdExp (f (n + h) - f n)‖ := by
    refine Finset.sum_le_sum fun h _ ↦ ?_
    have hw : 1 - (h : ℝ) / H ≤ 1 := by
      have : 0 ≤ (h : ℝ) / H := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans_eq (one_mul _)
  gcongr

/-- Shifted van der Corput inequality (Mauduit--Rivat form) on $[a, b)$: for any $f : \mathbb{N}
\to \mathbb{R}$, shift step $K \in \mathbb{N}$, and $H \ge 1$,
$$\Bigl|\sum_{n \in I} e(f(n))\Bigr|^2 \le
2\,\frac{|I| + K(H - 1)}{H} \sum_{0 \le h < H}
\Bigl|\sum_{\substack{n \in I \\ n + Kh \in I}} e\bigl(f(n + Kh) - f(n)\bigr)\Bigr|,$$
where $I = [a, b) \cap \mathbb{N}$. -/
theorem norm_sum_Ico_nat_sq_le_vanDerCorput_shift {a b K H : ℕ} (f : ℕ → ℝ) (hH : 1 ≤ H) :
    ‖∑ n ∈ Finset.Ico a b, stdExp (f n)‖ ^ 2 ≤
      2 * ((((Finset.Ico a b).card : ℝ) + (K : ℝ) * ((H - 1 : ℕ) : ℝ)) / H) *
        ∑ h ∈ Finset.range H,
          ‖∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + K * h ∈ Finset.Ico a b),
            stdExp (f (n + K * h) - f n)‖ := by
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hbase := norm_sum_Ico_nat_sq_le_weylVanDerCorput_shift (a := a) (b := b) (K := K) (H := H)
    (ξ := fun n ↦ stdExp (f n)) hH
  set C : ℝ := (((Finset.Ico a b).card : ℝ) + (K : ℝ) * ((H - 1 : ℕ) : ℝ)) / H
  have hC : 0 ≤ C := by positivity
  have hnorm_sum : ∑ n ∈ Finset.Ico a b, ‖stdExp (f n)‖ ^ 2 = ((Finset.Ico a b).card : ℝ) := by
    simp [norm_stdExp]
  have h0 : ‖∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + K * 0 ∈ Finset.Ico a b),
      stdExp (f (n + K * 0) - f n)‖ = ((Finset.Ico a b).card : ℝ) := by
    have hfilt : (Finset.Ico a b).filter (fun n ↦ n + K * 0 ∈ Finset.Ico a b) = Finset.Ico a b := by
      ext n
      simp
    rw [hfilt]
    simp [stdExp_zero]
  have hsum_re :
      ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) *
        (∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + K * h ∈ Finset.Ico a b),
          stdExp (f (n + K * h)) * star (stdExp (f n))).re ≤
      ∑ h ∈ Finset.Ico 1 H,
        ‖∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + K * h ∈ Finset.Ico a b),
          stdExp (f (n + K * h) - f n)‖ := by
    refine Finset.sum_le_sum fun h hh ↦ ?_
    rw [Finset.mem_Ico] at hh
    have hw0 : 0 ≤ 1 - (h : ℝ) / H := by
      have hle : (h : ℝ) / H ≤ 1 := (div_le_one hH_pos).mpr (by exact_mod_cast hh.2.le)
      linarith
    have hw1 : 1 - (h : ℝ) / H ≤ 1 := by
      have : 0 ≤ (h : ℝ) / H := by positivity
      linarith
    have hcongr :
        ∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + K * h ∈ Finset.Ico a b),
          stdExp (f (n + K * h)) * star (stdExp (f n)) =
        ∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + K * h ∈ Finset.Ico a b),
          stdExp (f (n + K * h) - f n) :=
      Finset.sum_congr rfl fun n _ ↦ by rw [star_stdExp, ← stdExp_add, ← sub_eq_add_neg]
    rw [hcongr]
    calc (1 - (h : ℝ) / H) *
            (∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + K * h ∈ Finset.Ico a b),
              stdExp (f (n + K * h) - f n)).re
        ≤ (1 - (h : ℝ) / H) *
            ‖∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + K * h ∈ Finset.Ico a b),
              stdExp (f (n + K * h) - f n)‖ :=
          mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hw0
      _ ≤ 1 *
            ‖∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + K * h ∈ Finset.Ico a b),
              stdExp (f (n + K * h) - f n)‖ :=
          mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)
      _ = _ := one_mul _
  have hrange : Finset.range H = insert 0 (Finset.Ico 1 H) := by
    ext h
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hnorm_sum] at hbase
  calc ‖∑ n ∈ Finset.Ico a b, stdExp (f n)‖ ^ 2
      ≤ C * ((Finset.Ico a b).card : ℝ) +
          (2 * C) * ∑ h ∈ Finset.Ico 1 H,
            ‖∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + K * h ∈ Finset.Ico a b),
              stdExp (f (n + K * h) - f n)‖ := by
        refine hbase.trans ?_
        rw [show 2 * (((Finset.Ico a b).card : ℝ) + (K : ℝ) * ((H - 1 : ℕ) : ℝ)) / H = 2 * C by
          dsimp [C]; ring]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_re (by positivity))
    _ ≤ (2 * C) * ((Finset.Ico a b).card : ℝ) +
          (2 * C) * ∑ h ∈ Finset.Ico 1 H,
            ‖∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + K * h ∈ Finset.Ico a b),
              stdExp (f (n + K * h) - f n)‖ := by
        have hdiag : C * ((Finset.Ico a b).card : ℝ) ≤ (2 * C) * ((Finset.Ico a b).card : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (Finset.Ico a b).card]
        exact add_le_add hdiag le_rfl
    _ = (2 * C) * ∑ h ∈ Finset.range H,
          ‖∑ n ∈ (Finset.Ico a b).filter (fun n ↦ n + K * h ∈ Finset.Ico a b),
            stdExp (f (n + K * h) - f n)‖ := by
        rw [hrange, Finset.sum_insert (by simp), h0, mul_add]

end CircleMethod
