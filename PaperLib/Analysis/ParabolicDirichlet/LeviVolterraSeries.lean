module

public import PaperLib.Analysis.ParabolicDirichlet.LeviSeed

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Iterated Levi Volterra Kernels and the Backward Resolvent Series

Construction, Gamma-normalized Gaussian domination, parametric continuity, Borel measurability,
and second-kind Volterra integral equation for the iterated Levi kernels `leviIter` (`Z_{n+1}`)
and backward Volterra resolvent `leviResolvent` (`Φ = ∑' n, Z_{n+1}`).

## Main declarations

* `TauCeti.PDE.leviIter`, `TauCeti.PDE.leviIter_zero`, `TauCeti.PDE.leviIter_succ`,
  `TauCeti.PDE.leviIter_of_le`.
* `TauCeti.PDE.leviResolvent`, `TauCeti.PDE.leviResolvent_def`,
  `TauCeti.PDE.leviResolvent_of_le`.
* `TauCeti.PDE.continuousOn_volterraStep`, `TauCeti.PDE.continuousOn_leviIter`,
  `TauCeti.PDE.measurable_leviIter`, `TauCeti.PDE.continuousOn_leviResolvent`,
  `TauCeti.PDE.measurable_leviResolvent`.
* `TauCeti.PDE.exists_abs_leviResolvent_le`, `TauCeti.PDE.exists_abs_leviResolvent_zero_le`,
  `TauCeti.PDE.exists_leviIter_gaussian_bound`.
* `TauCeti.PDE.leviResolvent_eq_add_integral`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Real Set
  Topology
open scoped Convolution ContDiff ENNReal NNReal Nat

namespace TauCeti.PDE

section LeviSeries

/-- Iterated Volterra kernels `Z_{n+1}(t, x, u, y)` (`n : ℕ`, with `n = 0` giving `leviSeed`):
for `t < u`, `leviIter b V (n + 1) t x u y = ∫ s in Ioo t u, ∫ z, leviSeed b V t x s z *
leviIter b V n s z u y`, and `0` for `u ≤ t`. -/
def leviIter {ι : Type*} [Fintype ι]
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (V : ℝ → EuclideanSpace ℝ ι → ℝ) :
    ℕ → ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → ℝ
  | 0, t, x, u, y => leviSeed b V t x u y
  | n + 1, t, x, u, y =>
      if t < u then
        ∫ s in Ioo t u, ∫ z, leviSeed b V t x s z * leviIter b V n s z u y
      else 0

/-- Base step `leviIter b V 0 = leviSeed b V`. -/
@[simp]
theorem leviIter_zero {ι : Type*} [Fintype ι]
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (V : ℝ → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) :
    leviIter b V 0 t x u y = leviSeed b V t x u y :=
  rfl

/-- Inductive step for `leviIter b V (n + 1)`. -/
theorem leviIter_succ {ι : Type*} [Fintype ι]
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (V : ℝ → EuclideanSpace ℝ ι → ℝ)
    (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) :
    leviIter b V (n + 1) t x u y =
      if t < u then
        ∫ s in Ioo t u, ∫ z, leviSeed b V t x s z * leviIter b V n s z u y
      else 0 :=
  rfl

/-- Every iterate `leviIter b V n` vanishes whenever `u ≤ t`. -/
@[simp]
theorem leviIter_of_le {ι : Type*} [Fintype ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (n : ℕ) {t u : ℝ} {x y : EuclideanSpace ℝ ι} (hut : u ≤ t) :
    leviIter b V n t x u y = 0 := by
  cases n with
  | zero => exact leviSeed_of_le hut
  | succ _ => simp [leviIter_succ, not_lt.mpr hut]

/-- Levi's Volterra resolvent `Φ(t, x, u, y) = ∑' n : ℕ, leviIter b V n t x u y`. -/
def leviResolvent {ι : Type*} [Fintype ι]
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (V : ℝ → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  ∑' n : ℕ, leviIter b V n t x u y

/-- Definitional unfolding of `leviResolvent`. -/
theorem leviResolvent_def {ι : Type*} [Fintype ι]
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (V : ℝ → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) :
    leviResolvent b V t x u y = ∑' n : ℕ, leviIter b V n t x u y :=
  rfl

/-- `leviResolvent` vanishes whenever `u ≤ t`. -/
@[simp]
theorem leviResolvent_of_le {ι : Type*} [Fintype ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    {t u : ℝ} {x y : EuclideanSpace ℝ ι} (hut : u ≤ t) :
    leviResolvent b V t x u y = 0 := by
  simp [leviResolvent_def, leviIter_of_le _ hut]

private theorem setIntegral_Ioo_eq_mul_setIntegral_Ioo_zero_one {t u : ℝ} (htu : t < u)
    (f : ℝ → ℝ) :
    (∫ s in Ioo t u, f s) = (u - t) * ∫ θ in Ioo (0 : ℝ) 1, f (t + (u - t) * θ) := by
  set L : ℝ := u - t
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htu.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hcomp := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) (f := f) L t
  rw [show t + L * 0 = t by ring, show t + L * 1 = u by simp only [L, mul_one, add_sub_cancel],
    smul_eq_mul] at hcomp
  exact hcomp.symm

private def leviCoeff (A : ℝ) (n : ℕ) : ℝ :=
  (A * √π) ^ (n + 1) / Real.Gamma (((n : ℝ) + 1) / 2)

private theorem leviCoeff_nonneg {A : ℝ} (hA : 0 ≤ A) (n : ℕ) : 0 ≤ leviCoeff A n :=
  div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le

private theorem leviCoeff_zero (A : ℝ) : leviCoeff A 0 = A := by
  simp only [leviCoeff, Nat.cast_zero, zero_add, pow_one, Real.Gamma_one_half_eq]
  field_simp [(sqrt_pos.mpr pi_pos).ne']

private theorem leviCoeff_succ_eq (A : ℝ) (n : ℕ) :
    A * leviCoeff A n * beta (1 / 2) (((n : ℝ) + 1) / 2) = leviCoeff A (n + 1) := by
  have hgn : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgn1 : Real.Gamma ((((n + 1 : ℕ) : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have harg : (1 : ℝ) / 2 + ((n : ℝ) + 1) / 2 = (((n + 1 : ℕ) : ℝ) + 1) / 2 := by
    push_cast
    ring
  simp only [leviCoeff, beta, Real.Gamma_one_half_eq, harg]
  field_simp [hgn, hgn1]
  ring

private theorem sqrt_pi_mul_factorial_div_two_pow_le_gamma (k : ℕ) :
    √π * (k ! : ℝ) / 2 ^ k ≤ Real.Gamma ((k : ℝ) + 1 / 2) := by
  induction k with
  | zero =>
      rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]
      simp
  | succ m ih =>
      have harg : ((m + 1 : ℕ) : ℝ) + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 := by
        push_cast
        ring
      rw [harg, Real.Gamma_add_one (by positivity : (m : ℝ) + 1 / 2 ≠ 0)]
      have hm_le : ((m : ℝ) + 1) / 2 ≤ (m : ℝ) + 1 / 2 := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      calc √π * ((m + 1) ! : ℝ) / 2 ^ (m + 1)
          = (((m : ℝ) + 1) / 2) * (√π * (m ! : ℝ) / 2 ^ m) := by
              rw [Nat.factorial_succ]
              push_cast
              ring
        _ ≤ ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) :=
            mul_le_mul hm_le ih (by positivity) (by positivity)

private theorem leviCoeff_even_le {A : ℝ} (hA : 0 ≤ A) (k : ℕ) :
    leviCoeff A (2 * k) ≤ A * (2 * π * A ^ 2) ^ k / (k ! : ℝ) := by
  have hgam := sqrt_pi_mul_factorial_div_two_pow_le_gamma k
  have hpos : 0 < √π * (k ! : ℝ) / 2 ^ k := by
    have hk : (0 : ℝ) < k ! := Nat.cast_pos.mpr k.factorial_pos
    positivity
  have harg : (((2 * k : ℕ) : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 := by
    push_cast
    ring
  rw [leviCoeff, harg]
  refine (div_le_div_of_nonneg_left (by positivity) hpos hgam).trans_eq ?_
  have hpi : (√π) ^ (2 * k) = π ^ k := by rw [pow_mul, sq_sqrt pi_pos.le]
  have hpow : (A * √π) ^ (2 * k + 1) = A * √π * (A ^ 2) ^ k * π ^ k := by
    rw [pow_succ, mul_pow, pow_mul, hpi]
    ring
  rw [hpow]
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hsqrt : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  field_simp [hk, hsqrt]
  ring

private theorem leviCoeff_odd_eq (A : ℝ) (k : ℕ) :
    leviCoeff A (2 * k + 1) = π * A ^ 2 * (π * A ^ 2) ^ k / (k ! : ℝ) := by
  have harg : (((2 * k + 1 : ℕ) : ℝ) + 1) / 2 = (k : ℝ) + 1 := by
    push_cast
    ring
  rw [leviCoeff, harg, Real.Gamma_nat_eq_factorial k, mul_pow]
  have hpi : (√π) ^ (2 * k + 2) = π * π ^ k := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, sq_sqrt pi_pos.le, pow_succ']
  have hpowA : A ^ (2 * k + 2) = A ^ 2 * (A ^ 2) ^ k := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, pow_succ']
  rw [hpi, hpowA]
  ring

private theorem summable_and_tsum_le_of_even_odd {f g : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hg : Summable g)
    (heven_odd : ∀ k, f (2 * k) + f (2 * k + 1) ≤ g k) :
    Summable f ∧ ∑' n, f n ≤ ∑' k, g k := by
  have hg0 : ∀ k, 0 ≤ g k := fun k ↦ (add_nonneg (hf0 _) (hf0 _)).trans (heven_odd k)
  have hpair : ∀ M : ℕ, ∑ n ∈ Finset.range (2 * M), f n ≤ ∑ k ∈ Finset.range M, g k := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ]
        linarith [heven_odd m]
  have hrange : ∀ N : ℕ, ∑ n ∈ Finset.range N, f n ≤ ∑' k, g k := fun N ↦
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ hf0 _).trans
      ((hpair N).trans (hg.sum_le_tsum (Finset.range N) fun k _ ↦ hg0 k))
  have hsum : Summable f := summable_of_sum_range_le hf0 hrange
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hrange⟩

private theorem summable_leviCoeff_mul_rpow {A τ : ℝ} (hA : 0 ≤ A) (hτ : 0 < τ) :
    Summable (fun n : ℕ ↦ leviCoeff A n * τ ^ (((n : ℝ) - 1) / 2)) ∧
      (∑' n : ℕ, leviCoeff A n * τ ^ (((n : ℝ) - 1) / 2)) ≤
        (A * τ ^ (-1 / 2 : ℝ) + π * A ^ 2) * exp (2 * π * A ^ 2 * τ) := by
  let f : ℕ → ℝ := fun n ↦ leviCoeff A n * τ ^ (((n : ℝ) - 1) / 2)
  let g : ℕ → ℝ := fun k ↦
    (A * τ ^ (-1 / 2 : ℝ) + π * A ^ 2) * ((2 * π * A ^ 2 * τ) ^ k / (k ! : ℝ))
  have hf0 : ∀ n, 0 ≤ f n := fun n ↦
    mul_nonneg (leviCoeff_nonneg hA n) (rpow_nonneg hτ.le _)
  have hg : Summable g := (Real.summable_pow_div_factorial (2 * π * A ^ 2 * τ)).mul_left _
  have hstep : ∀ k, f (2 * k) + f (2 * k + 1) ≤ g k := by
    intro k
    have hev_exp : (((2 * k : ℕ) : ℝ) - 1) / 2 = -1 / 2 + (k : ℝ) := by
      push_cast
      ring
    have hev_pow : τ ^ ((((2 * k : ℕ) : ℝ) - 1) / 2) = τ ^ (-1 / 2 : ℝ) * τ ^ k := by
      rw [hev_exp, rpow_add hτ, rpow_natCast]
    have hod_exp : (((2 * k + 1 : ℕ) : ℝ) - 1) / 2 = (k : ℝ) := by
      push_cast
      ring
    have hod_pow : τ ^ ((((2 * k + 1 : ℕ) : ℝ) - 1) / 2) = τ ^ k := by
      rw [hod_exp, rpow_natCast]
    have hev : f (2 * k) ≤
        A * τ ^ (-1 / 2 : ℝ) * ((2 * π * A ^ 2 * τ) ^ k / (k ! : ℝ)) := by
      simp only [f, hev_pow]
      refine (mul_le_mul_of_nonneg_right (leviCoeff_even_le hA k) (by positivity)).trans_eq ?_
      rw [mul_pow]
      ring
    have hod : f (2 * k + 1) ≤ π * A ^ 2 * ((2 * π * A ^ 2 * τ) ^ k / (k ! : ℝ)) := by
      simp only [f, hod_pow, leviCoeff_odd_eq]
      have hpow : (π * A ^ 2) ^ k ≤ (2 * π * A ^ 2) ^ k :=
        pow_le_pow_left₀ (by positivity) (by nlinarith [pi_pos]) k
      calc π * A ^ 2 * (π * A ^ 2) ^ k / (k ! : ℝ) * τ ^ k
          ≤ π * A ^ 2 * (2 * π * A ^ 2) ^ k / (k ! : ℝ) * τ ^ k :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow (by positivity)) (Nat.cast_nonneg _))
              (by positivity)
        _ = π * A ^ 2 * ((2 * π * A ^ 2 * τ) ^ k / (k ! : ℝ)) := by
            rw [mul_pow]
            ring
    refine (add_le_add hev hod).trans_eq ?_
    simp only [g]
    ring
  obtain ⟨hsum, hle⟩ := summable_and_tsum_le_of_even_odd hf0 hg hstep
  refine ⟨hsum, hle.trans_eq ?_⟩
  simp only [g]
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private theorem summable_leviCoeff {A : ℝ} (hA : 0 ≤ A) :
    Summable (leviCoeff A) := by
  simpa only [one_rpow, mul_one] using (summable_leviCoeff_mul_rpow hA zero_lt_one).1

private theorem abs_leviIter_le_of_seed_bound {ι : Type*} [Fintype ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    {A μ : ℝ} (hA : 0 ≤ A)
    (hseed : ∀ ⦃t s : ℝ⦄, t < s → ∀ x z,
      |leviSeed b V t x s z| ≤
        A * exp (μ * (s - t)) * (s - t) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (s - t) (z - x))
    (n : ℕ) {t u : ℝ} (htu : t < u) (x y : EuclideanSpace ℝ ι) :
    |leviIter b V n t x u y| ≤
      leviCoeff A n * exp (μ * (u - t)) * (u - t) ^ (((n : ℝ) - 1) / 2) *
        TauCeti.heatKernel (u - t) (y - x) := by
  induction n generalizing t x with
  | zero =>
      simpa [leviCoeff_zero] using hseed htu x y
  | succ m ih =>
      simp only [leviIter_succ, htu, ↓reduceIte, ← Real.norm_eq_abs]
      have hc_nn : 0 ≤ leviCoeff A m := leviCoeff_nonneg hA m
      set C_c : ℝ := A * leviCoeff A m * exp (μ * (u - t)) * TauCeti.heatKernel (u - t) (y - x)
      have hCm_int : IntegrableOn
          (fun s : ℝ ↦ C_c * ((s - t) ^ (1 / 2 - 1 : ℝ) * (u - s) ^ (((m : ℝ) + 1) / 2 - 1)))
          (Ioo t u) :=
        (integrableOn_Ioo_sub_rpow_mul_sub_rpow htu (by norm_num) (by positivity)).const_mul C_c
      refine (norm_integral_le_of_norm_le hCm_int ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hst_pos : 0 < s - t := sub_pos.mpr hs.1
        have hsu_pos : 0 < u - s := sub_pos.mpr hs.2
        set c_s : ℝ := (A * exp (μ * (s - t)) * (s - t) ^ (-1 / 2 : ℝ)) *
          (leviCoeff A m * exp (μ * (u - s)) * (u - s) ^ (((m : ℝ) - 1) / 2))
        have hz_int := (integrable_heatKernel_mul_heatKernel hst_pos hsu_pos x y).const_mul c_s
        refine (norm_integral_le_of_norm_le hz_int (ae_of_all _ fun z ↦ ?_)).trans_eq ?_
        · rw [Real.norm_eq_abs, abs_mul]
          have hK_nn : 0 ≤ TauCeti.heatKernel (s - t) (z - x) :=
            (TauCeti.heatKernel_pos hst_pos _).le
          refine (mul_le_mul (hseed hs.1 x z) (ih hs.2 z) (abs_nonneg _)
            (by positivity)).trans_eq ?_
          simp only [c_s]
          ring
        · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hst_pos hsu_pos x y,
            show (s - t) + (u - s) = u - t by ring]
          have hexp_mul : exp (μ * (s - t)) * exp (μ * (u - s)) = exp (μ * (u - t)) := by
            rw [← exp_add]
            congr 1
            ring
          simp only [c_s, C_c, show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num,
            show ((m : ℝ) - 1) / 2 = ((m : ℝ) + 1) / 2 - 1 by ring]
          linear_combination
            A * leviCoeff A m * ((s - t) ^ (1 / 2 - 1 : ℝ) *
              (u - s) ^ (((m : ℝ) + 1) / 2 - 1)) * TauCeti.heatKernel (u - t) (y - x) * hexp_mul
      · have hexp_sum : (1 : ℝ) / 2 + ((m : ℝ) + 1) / 2 - 1 = (((m + 1 : ℕ) : ℝ) - 1) / 2 := by
          push_cast
          ring
        rw [integral_const_mul, integral_Ioo_sub_rpow_mul_sub_rpow htu
          (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < ((m : ℝ) + 1) / 2), hexp_sum]
        simp only [C_c]
        rw [← leviCoeff_succ_eq A m]
        ring

private theorem summable_and_abs_leviResolvent_le_of_seed_bound {ι : Type*} [Fintype ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    {A μ : ℝ} (hA : 0 ≤ A)
    (hseed : ∀ ⦃t s : ℝ⦄, t < s → ∀ x z,
      |leviSeed b V t x s z| ≤
        A * exp (μ * (s - t)) * (s - t) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (s - t) (z - x))
    {t u : ℝ} (htu : t < u) (x y : EuclideanSpace ℝ ι) :
    Summable (fun n : ℕ ↦ |leviIter b V n t x u y|) ∧
      Summable (fun n : ℕ ↦ leviIter b V n t x u y) ∧
      |leviResolvent b V t x u y| ≤
        exp (μ * (u - t)) * (A * (u - t) ^ (-1 / 2 : ℝ) + π * A ^ 2) *
          exp (2 * π * A ^ 2 * (u - t)) * TauCeti.heatKernel (u - t) (y - x) := by
  have hut : 0 < u - t := sub_pos.mpr htu
  obtain ⟨hsum_c, htsum_c⟩ := summable_leviCoeff_mul_rpow hA hut
  let B : ℕ → ℝ := fun n ↦
    (leviCoeff A n * (u - t) ^ (((n : ℝ) - 1) / 2)) *
      (exp (μ * (u - t)) * TauCeti.heatKernel (u - t) (y - x))
  have hB_sum : Summable B := hsum_c.mul_right _
  have hdom : ∀ n, |leviIter b V n t x u y| ≤ B n := fun n ↦ by
    refine (abs_leviIter_le_of_seed_bound hA hseed n htu x y).trans_eq ?_
    simp only [B]
    ring
  have hsum_abs : Summable (fun n : ℕ ↦ |leviIter b V n t x u y|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hdom hB_sum
  refine ⟨hsum_abs, hsum_abs.of_norm, ?_⟩
  have hK_nn : 0 ≤ TauCeti.heatKernel (u - t) (y - x) := (TauCeti.heatKernel_pos hut _).le
  rw [leviResolvent_def, ← Real.norm_eq_abs]
  calc ‖∑' n : ℕ, leviIter b V n t x u y‖
      ≤ ∑' n : ℕ, ‖leviIter b V n t x u y‖ := norm_tsum_le_tsum_norm hsum_abs
    _ ≤ ∑' n : ℕ, B n := hsum_abs.tsum_le_tsum hdom hB_sum
    _ = (∑' n : ℕ, leviCoeff A n * (u - t) ^ (((n : ℝ) - 1) / 2)) *
          (exp (μ * (u - t)) * TauCeti.heatKernel (u - t) (y - x)) := tsum_mul_right
    _ ≤ ((A * (u - t) ^ (-1 / 2 : ℝ) + π * A ^ 2) * exp (2 * π * A ^ 2 * (u - t))) *
          (exp (μ * (u - t)) * TauCeti.heatKernel (u - t) (y - x)) :=
        mul_le_mul_of_nonneg_right htsum_c (by positivity)
    _ = exp (μ * (u - t)) * (A * (u - t) ^ (-1 / 2 : ℝ) + π * A ^ 2) *
          exp (2 * π * A ^ 2 * (u - t)) * TauCeti.heatKernel (u - t) (y - x) := by ring

private theorem heatKernel_le_rpow_of_ge {ι : Type*} [Fintype ι]
    {δ τ : ℝ} (hδ : 0 < δ) (hle : δ ≤ τ) (ξ : EuclideanSpace ℝ ι) :
    TauCeti.heatKernel τ ξ ≤
      (4 * π * δ) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2) :=
  (TauCeti.heatKernel_le (hδ.trans_le hle) ξ).trans
    (rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos])
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)))

private theorem heatKernel_le_dom_of_mem_Icc_of_dist_le {ι : Type*} [Fintype ι]
    {δ₀ T₀ τ : ℝ} (hδ₀ : 0 < δ₀) (hτ : τ ∈ Icc δ₀ T₀)
    {x₀ x z : EuclideanSpace ℝ ι} (hx : dist x x₀ ≤ 1) :
    TauCeti.heatKernel τ (z - x) ≤
      (2 * T₀ / δ₀) ^ ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2) *
        exp (1 / (4 * δ₀)) * TauCeti.heatKernel (2 * T₀) (z - x₀) := by
  have hτ_pos : 0 < τ := hδ₀.trans_le hτ.1
  have hT₀_pos : 0 < T₀ := hτ_pos.trans_le hτ.2
  set d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  have h1 := TauCeti.heatKernel_le_mul_heatKernel hτ_pos hτ.2 (z - x)
  have h2 := TauCeti.heatKernel_add_le hT₀_pos (z - x₀) (x₀ - x)
  rw [show (z - x₀) + (x₀ - x) = z - x by abel] at h2
  have hnorm : ‖x₀ - x‖ ^ 2 / (4 * T₀) ≤ 1 / (4 * δ₀) := by
    have hnx : ‖x₀ - x‖ ≤ 1 := by
      rw [← dist_eq_norm, dist_comm]
      exact hx
    have hsq : ‖x₀ - x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x₀ - x)]
    exact (div_le_div_of_nonneg_right hsq (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [hτ.1, hτ.2]))
  have hratio : (T₀ / τ) ^ (d / 2) * 2 ^ (d / 2) ≤ (2 * T₀ / δ₀) ^ (d / 2) := by
    rw [← mul_rpow (by positivity) (by norm_num)]
    refine rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [show T₀ / τ * 2 = 2 * T₀ / τ by ring]
    exact div_le_div_of_nonneg_left (by positivity) hδ₀ hτ.1
  have hK2_nn : 0 ≤ TauCeti.heatKernel (2 * T₀) (z - x₀) :=
    (TauCeti.heatKernel_pos (by positivity) _).le
  calc TauCeti.heatKernel τ (z - x)
      ≤ (T₀ / τ) ^ (d / 2) *
          (2 ^ (d / 2) * exp (‖x₀ - x‖ ^ 2 / (4 * T₀)) *
            TauCeti.heatKernel (2 * T₀) (z - x₀)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = ((T₀ / τ) ^ (d / 2) * 2 ^ (d / 2)) * exp (‖x₀ - x‖ ^ 2 / (4 * T₀)) *
          TauCeti.heatKernel (2 * T₀) (z - x₀) := by ring
    _ ≤ (2 * T₀ / δ₀) ^ (d / 2) * exp (1 / (4 * δ₀)) *
          TauCeti.heatKernel (2 * T₀) (z - x₀) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hratio (exp_le_exp.mpr hnorm) (exp_pos _).le (by positivity)) hK2_nn

/-- General parametric continuity lemma for space-time convolution integrals
`q ↦ ∫ s in Ioo q.1.1 q.2.1, ∫ z, K(q.1, s, z) * G(s, z, q.2)` on `{q | q.1.1 < q.2.1}`. -/
theorem continuousOn_volterraStep {ι : Type*} [Fintype ι]
    {K G : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → ℝ}
    (hK_cont : ContinuousOn
      (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦ K q.1.1 q.1.2 q.2.1 q.2.2)
      {q | q.1.1 < q.2.1})
    (hG_cont : ContinuousOn
      (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦ G q.1.1 q.1.2 q.2.1 q.2.2)
      {q | q.1.1 < q.2.1})
    (hK_zero : ∀ t x s z, s ≤ t → K t x s z = 0)
    (hG_zero : ∀ s z u y, u ≤ s → G s z u y = 0)
    {a b_exp C_K C_G μ_K μ_G : ℝ} (ha : 0 < a) (hb : 0 < b_exp)
    (hCK : 0 ≤ C_K) (hCG : 0 ≤ C_G) (hμK : 0 ≤ μ_K) (hμG : 0 ≤ μ_G)
    (hK_bd : ∀ ⦃t s : ℝ⦄, t < s → ∀ x z,
      |K t x s z| ≤ C_K * exp (μ_K * (s - t)) * (s - t) ^ (a - 1) *
        TauCeti.heatKernel (s - t) (z - x))
    (hG_bd : ∀ ⦃s u : ℝ⦄, s < u → ∀ z y,
      |G s z u y| ≤ C_G * exp (μ_G * (u - s)) * (u - s) ^ (b_exp - 1) *
        TauCeti.heatKernel (u - s) (y - z)) :
    ContinuousOn
      (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
        ∫ s in Ioo q.1.1 q.2.1, ∫ z, K q.1.1 q.1.2 s z * G s z q.2.1 q.2.2)
      {q | q.1.1 < q.2.1} := by
  let S : Set ((ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι)) := {q | q.1.1 < q.2.1}
  have hS_open : IsOpen S := isOpen_lt continuous_fst.fst continuous_snd.fst
  have hK_meas := measurable_of_continuousOn_open_of_eq_zero hS_open hK_cont
    fun q hq ↦ hK_zero q.1.1 q.1.2 q.2.1 q.2.2 (not_lt.mp hq)
  have hG_meas := measurable_of_continuousOn_open_of_eq_zero hS_open hG_cont
    fun q hq ↦ hG_zero q.1.1 q.1.2 q.2.1 q.2.2 (not_lt.mp hq)
  intro q₀ hq₀
  have hq₀_lt : q₀.1.1 < q₀.2.1 := hq₀
  refine ContinuousAt.continuousWithinAt ?_
  set δ₀ : ℝ := (q₀.2.1 - q₀.1.1) / 2
  have hδ₀ : 0 < δ₀ := half_pos (sub_pos.mpr hq₀_lt)
  set T₀ : ℝ := (q₀.2.1 - q₀.1.1) + 2
  have hT₀ : 0 < T₀ := by linarith
  set d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  let U : Set ((ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι)) :=
    {q | δ₀ < q.2.1 - q.1.1 ∧ q.2.1 - q.1.1 < T₀ ∧
      dist q.1.2 q₀.1.2 < 1 ∧ dist q.2.2 q₀.2.2 < 1}
  have hU_open : IsOpen U := by
    have hc_diff : Continuous (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
        q.2.1 - q.1.1) := continuous_snd.fst.sub continuous_fst.fst
    exact (isOpen_lt continuous_const hc_diff).inter
      ((isOpen_lt hc_diff continuous_const).inter
        ((isOpen_lt (continuous_fst.snd.dist continuous_const) continuous_const).inter
          (isOpen_lt (continuous_snd.snd.dist continuous_const) continuous_const)))
  have hq₀U : q₀ ∈ U := by
    refine ⟨?_, ?_, by simp, by simp⟩
    · simp only [δ₀]
      linarith [sub_pos.mpr hq₀_lt]
    · simp only [T₀]
      linarith
  have hU_nhds : U ∈ 𝓝 q₀ := hU_open.mem_nhds hq₀U
  let sMap : ((ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι)) → ℝ → ℝ :=
    fun q θ ↦ q.1.1 + (q.2.1 - q.1.1) * θ
  let innerInt : ((ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι)) → ℝ → ℝ :=
    fun q θ ↦ (q.2.1 - q.1.1) * ∫ z, K q.1.1 q.1.2 (sMap q θ) z * G (sMap q θ) z q.2.1 q.2.2
  have heqU :
      (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
        ∫ θ in Ioo (0 : ℝ) 1, innerInt q θ) =ᶠ[𝓝 q₀]
      fun q ↦ ∫ s in Ioo q.1.1 q.2.1, ∫ z, K q.1.1 q.1.2 s z * G s z q.2.1 q.2.2 := by
    filter_upwards [hU_nhds] with q hq
    symm
    dsimp only [innerInt]
    rw [setIntegral_Ioo_eq_mul_setIntegral_Ioo_zero_one (by linarith [hq.1]), ← integral_const_mul]
  refine ContinuousAt.congr ?_ heqU
  let rpowBound : ℝ → ℝ := fun p ↦ max (δ₀ ^ p) (T₀ ^ p)
  have hrpow_pos : ∀ p, 0 < rpowBound p := fun p ↦
    (rpow_pos_of_pos hδ₀ p).trans_le (le_max_left _ _)
  have hrpow_le : ∀ (p τ : ℝ), τ ∈ Icc δ₀ T₀ → τ ^ p ≤ rpowBound p := by
    intro p τ hτ
    rcases le_or_gt 0 p with hp | hp
    · exact (rpow_le_rpow (hδ₀.le.trans hτ.1) hτ.2 hp).trans (le_max_right _ _)
    · exact (rpow_le_rpow_of_nonpos hδ₀ hτ.1 hp.le).trans (le_max_left _ _)
  have hrb_a : 0 ≤ rpowBound (a - 1) := (hrpow_pos (a - 1)).le
  have hrb_b : 0 ≤ rpowBound (b_exp - 1) := (hrpow_pos (b_exp - 1)).le
  set B_peak : ℝ := (4 * π * δ₀) ^ (-d / 2)
  have hBp_nn : 0 ≤ B_peak := by positivity
  let outerBound : ℝ → ℝ := fun θ ↦
    (T₀ * C_K * C_G * exp ((μ_K + μ_G) * T₀) *
      rpowBound (a - 1) * rpowBound (b_exp - 1) * B_peak) *
      (θ ^ (a - 1) * (1 - θ) ^ (b_exp - 1))
  have houter_int : IntegrableOn outerBound (Ioo (0 : ℝ) 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩).const_mul _
  have hsMap_sub1 : ∀ (q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι)) (θ : ℝ),
      sMap q θ - q.1.1 = (q.2.1 - q.1.1) * θ := fun q θ ↦ by
    simp only [sMap]
    ring
  have hsMap_sub2 : ∀ (q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι)) (θ : ℝ),
      q.2.1 - sMap q θ = (q.2.1 - q.1.1) * (1 - θ) := fun q θ ↦ by
    simp only [sMap]
    ring
  have hsMap_lt : ∀ (q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι)),
      0 < q.2.1 - q.1.1 → ∀ ⦃θ : ℝ⦄, θ ∈ Ioo (0 : ℝ) 1 →
        q.1.1 < sMap q θ ∧ sMap q θ < q.2.1 := by
    intro q hpos θ hθ
    have hθ0 : 0 < θ := hθ.1
    have hθ1 : 0 < 1 - θ := sub_pos.mpr hθ.2
    refine ⟨sub_pos.mp ?_, sub_pos.mp ?_⟩
    · rw [hsMap_sub1]
      positivity
    · rw [hsMap_sub2]
      positivity
  have hinner_contAt : ∀ θ ∈ Ioo (0 : ℝ) 1, ContinuousAt (fun q ↦ innerInt q θ) q₀ := by
    intro θ hθ
    have hθ0 : 0 < θ := hθ.1
    have hθ1 : 0 < 1 - θ := sub_pos.mpr hθ.2
    set A_θ : ℝ := C_K * exp (μ_K * T₀) * (θ ^ (a - 1) * rpowBound (a - 1)) *
      ((2 * (T₀ * θ) / (δ₀ * θ)) ^ (d / 2) * exp (1 / (4 * (δ₀ * θ))))
    set B_θ : ℝ := C_G * exp (μ_G * T₀) * ((1 - θ) ^ (b_exp - 1) * rpowBound (b_exp - 1)) *
      (4 * π * (δ₀ * (1 - θ))) ^ (-d / 2)
    have hAθ_nn : 0 ≤ A_θ := by positivity
    refine ((continuous_snd.fst.sub continuous_fst.fst).continuousAt).mul ?_
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun z ↦ A_θ * B_θ * TauCeti.heatKernel (2 * (T₀ * θ)) (z - q₀.1.2))
      ?_ ?_ ?_ ?_
    · filter_upwards [hU_nhds] with q hq
      obtain ⟨hlt1, hlt2⟩ := hsMap_lt q (hδ₀.trans hq.1) hθ
      exact ((hK_cont.comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)) fun _ ↦ hlt1).mul
        (hG_cont.comp_continuous
          ((continuous_const.prodMk continuous_id).prodMk continuous_const) fun _ ↦ hlt2))
        |>.aestronglyMeasurable
    · filter_upwards [hU_nhds] with q hq
      refine ae_of_all _ fun z ↦ ?_
      have hτ : q.2.1 - q.1.1 ∈ Icc δ₀ T₀ := ⟨hq.1.le, hq.2.1.le⟩
      have hτ_pos : 0 < q.2.1 - q.1.1 := hδ₀.trans_le hτ.1
      obtain ⟨hlt1, hlt2⟩ := hsMap_lt q hτ_pos hθ
      rw [Real.norm_eq_abs, abs_mul]
      have hbK : |K q.1.1 q.1.2 (sMap q θ) z| ≤
          A_θ * TauCeti.heatKernel (2 * (T₀ * θ)) (z - q₀.1.2) := by
        have hk0 := hK_bd hlt1 q.1.2 z
        rw [hsMap_sub1] at hk0
        have hexpK : exp (μ_K * ((q.2.1 - q.1.1) * θ)) ≤ exp (μ_K * T₀) :=
          exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith [hτ.2, hθ.2, hτ_pos]) hμK)
        have hrpowK : ((q.2.1 - q.1.1) * θ) ^ (a - 1) ≤ θ ^ (a - 1) * rpowBound (a - 1) := by
          rw [mul_rpow hτ_pos.le hθ0.le, mul_comm]
          exact mul_le_mul_of_nonneg_left (hrpow_le (a - 1) _ hτ) (rpow_nonneg hθ0.le _)
        have hdomK := heatKernel_le_dom_of_mem_Icc_of_dist_le
          (δ₀ := δ₀ * θ) (T₀ := T₀ * θ) (τ := (q.2.1 - q.1.1) * θ)
          (by positivity) ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩ (z := z) hq.2.2.1.le
        refine hk0.trans ((mul_le_mul (mul_le_mul
          (mul_le_mul_of_nonneg_left hexpK hCK) hrpowK (by positivity) (by positivity))
          hdomK (TauCeti.heatKernel_pos (by positivity) _).le (by positivity)).trans_eq ?_)
        simp only [A_θ]
        ring
      have hbG : |G (sMap q θ) z q.2.1 q.2.2| ≤ B_θ := by
        have hg0 := hG_bd hlt2 z q.2.2
        rw [hsMap_sub2] at hg0
        have hexpG : exp (μ_G * ((q.2.1 - q.1.1) * (1 - θ))) ≤ exp (μ_G * T₀) :=
          exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith [hτ.2, hθ.1, hτ_pos]) hμG)
        have hrpowG : ((q.2.1 - q.1.1) * (1 - θ)) ^ (b_exp - 1) ≤
            (1 - θ) ^ (b_exp - 1) * rpowBound (b_exp - 1) := by
          rw [mul_rpow hτ_pos.le hθ1.le, mul_comm]
          exact mul_le_mul_of_nonneg_left (hrpow_le (b_exp - 1) _ hτ) (rpow_nonneg hθ1.le _)
        have hpeakG := heatKernel_le_rpow_of_ge (by positivity : 0 < δ₀ * (1 - θ))
          (mul_le_mul_of_nonneg_right hτ.1 hθ1.le) (q.2.2 - z)
        exact hg0.trans (mul_le_mul (mul_le_mul
          (mul_le_mul_of_nonneg_left hexpG hCG) hrpowG (by positivity) (by positivity))
          hpeakG (TauCeti.heatKernel_pos (by positivity) _).le (by positivity))
      have hK2_nn : 0 ≤ A_θ * TauCeti.heatKernel (2 * (T₀ * θ)) (z - q₀.1.2) :=
        mul_nonneg hAθ_nn (TauCeti.heatKernel_pos (by positivity) _).le
      refine (mul_le_mul hbK hbG (abs_nonneg _) hK2_nn).trans_eq ?_
      ring
    · have hK_int := TauCeti.integrable_heatKernel
        (E := EuclideanSpace ℝ ι) (by positivity : 0 < 2 * (T₀ * θ))
      exact (hK_int.comp_sub_right q₀.1.2).const_mul (A_θ * B_θ)
    · refine ae_of_all _ fun z ↦ ?_
      obtain ⟨hlt1, hlt2⟩ := hsMap_lt q₀ (sub_pos.mpr hq₀_lt) hθ
      have hs_cont : Continuous
          (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦ sMap q θ) :=
        continuous_fst.fst.add ((continuous_snd.fst.sub continuous_fst.fst).mul continuous_const)
      exact ((hK_cont.continuousAt (hS_open.mem_nhds hlt1)).comp
          (continuous_fst.prodMk (hs_cont.prodMk continuous_const)).continuousAt).mul
        ((hG_cont.continuousAt (hS_open.mem_nhds hlt2)).comp
          ((hs_cont.prodMk continuous_const).prodMk continuous_snd).continuousAt)
  refine MeasureTheory.continuousAt_of_dominated (bound := outerBound) ?_ ?_ houter_int ?_
  · filter_upwards [hU_nhds] with q _
    have hs_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ sMap q p.1) :=
      measurable_const.add (measurable_const.mul measurable_fst)
    have hsm : StronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ ι ↦
        K q.1.1 q.1.2 (sMap q p.1) p.2 * G (sMap q p.1) p.2 q.2.1 q.2.2) :=
      ((hK_meas.comp (measurable_const.prodMk (hs_meas.prodMk measurable_snd))).mul
        (hG_meas.comp ((hs_meas.prodMk measurable_snd).prodMk measurable_const)))
        |>.stronglyMeasurable
    exact (stronglyMeasurable_const.mul hsm.integral_prod_right').aestronglyMeasurable
  · filter_upwards [hU_nhds] with q hq
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hθ0 : 0 < θ := hθ.1
    have hθ1 : 0 < 1 - θ := sub_pos.mpr hθ.2
    have hτ : q.2.1 - q.1.1 ∈ Icc δ₀ T₀ := ⟨hq.1.le, hq.2.1.le⟩
    have hτ_pos : 0 < q.2.1 - q.1.1 := hδ₀.trans_le hτ.1
    obtain ⟨hlt1, hlt2⟩ := hsMap_lt q hτ_pos hθ
    have hst_pos : 0 < sMap q θ - q.1.1 := sub_pos.mpr hlt1
    have hus_pos : 0 < q.2.1 - sMap q θ := sub_pos.mpr hlt2
    simp only [innerInt]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hτ_pos, ← Real.norm_eq_abs]
    set c_z : ℝ := (C_K * exp (μ_K * (sMap q θ - q.1.1)) * (sMap q θ - q.1.1) ^ (a - 1)) *
      (C_G * exp (μ_G * (q.2.1 - sMap q θ)) * (q.2.1 - sMap q θ) ^ (b_exp - 1))
    have hcz_nn : 0 ≤ c_z := by positivity
    have hz_int := (integrable_heatKernel_mul_heatKernel hst_pos hus_pos q.1.2 q.2.2).const_mul c_z
    have hz_le : ‖∫ z, K q.1.1 q.1.2 (sMap q θ) z * G (sMap q θ) z q.2.1 q.2.2‖ ≤
        c_z * TauCeti.heatKernel (q.2.1 - q.1.1) (q.2.2 - q.1.2) := by
      refine (norm_integral_le_of_norm_le hz_int (ae_of_all _ fun z ↦ ?_)).trans_eq ?_
      · rw [Real.norm_eq_abs, abs_mul]
        have hK_nn : 0 ≤ TauCeti.heatKernel (sMap q θ - q.1.1) (z - q.1.2) :=
          (TauCeti.heatKernel_pos hst_pos _).le
        refine (mul_le_mul (hK_bd hlt1 q.1.2 z) (hG_bd hlt2 z q.2.2)
          (abs_nonneg _) (by positivity)).trans_eq ?_
        simp only [c_z]
        ring
      · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hst_pos hus_pos q.1.2 q.2.2,
          show (sMap q θ - q.1.1) + (q.2.1 - sMap q θ) = q.2.1 - q.1.1 by ring]
    have hpeak : TauCeti.heatKernel (q.2.1 - q.1.1) (q.2.2 - q.1.2) ≤ B_peak :=
      heatKernel_le_rpow_of_ge hδ₀ hτ.1 (q.2.2 - q.1.2)
    have hexp_le : exp (μ_K * (sMap q θ - q.1.1)) * exp (μ_G * (q.2.1 - sMap q θ)) ≤
        exp ((μ_K + μ_G) * T₀) := by
      rw [← exp_add]
      refine exp_le_exp.mpr ?_
      have h1 : μ_K * (sMap q θ - q.1.1) ≤ μ_K * T₀ := by
        rw [hsMap_sub1]
        exact mul_le_mul_of_nonneg_left (by nlinarith [hτ.2, hθ.2, hτ_pos]) hμK
      have h2 : μ_G * (q.2.1 - sMap q θ) ≤ μ_G * T₀ := by
        rw [hsMap_sub2]
        exact mul_le_mul_of_nonneg_left (by nlinarith [hτ.2, hθ.1, hτ_pos]) hμG
      linarith
    have hrpow1 : (sMap q θ - q.1.1) ^ (a - 1) ≤ rpowBound (a - 1) * θ ^ (a - 1) := by
      rw [hsMap_sub1, mul_rpow hτ_pos.le hθ0.le]
      exact mul_le_mul_of_nonneg_right (hrpow_le (a - 1) _ hτ) (rpow_nonneg hθ0.le _)
    have hrpow2 : (q.2.1 - sMap q θ) ^ (b_exp - 1) ≤
        rpowBound (b_exp - 1) * (1 - θ) ^ (b_exp - 1) := by
      rw [hsMap_sub2, mul_rpow hτ_pos.le hθ1.le]
      exact mul_le_mul_of_nonneg_right (hrpow_le (b_exp - 1) _ hτ) (rpow_nonneg hθ1.le _)
    have hcz_le : c_z ≤ C_K * C_G * exp ((μ_K + μ_G) * T₀) *
        rpowBound (a - 1) * rpowBound (b_exp - 1) * (θ ^ (a - 1) * (1 - θ) ^ (b_exp - 1)) := by
      calc c_z
          = (C_K * C_G) * (exp (μ_K * (sMap q θ - q.1.1)) * exp (μ_G * (q.2.1 - sMap q θ))) *
              ((sMap q θ - q.1.1) ^ (a - 1) * (q.2.1 - sMap q θ) ^ (b_exp - 1)) := by
              simp only [c_z]
              ring
        _ ≤ (C_K * C_G) * exp ((μ_K + μ_G) * T₀) *
              ((rpowBound (a - 1) * θ ^ (a - 1)) *
                (rpowBound (b_exp - 1) * (1 - θ) ^ (b_exp - 1))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hCK hCG))
              (mul_le_mul hrpow1 hrpow2 (rpow_nonneg hus_pos.le _) (by positivity))
              (by positivity) (by positivity)
        _ = C_K * C_G * exp ((μ_K + μ_G) * T₀) * rpowBound (a - 1) * rpowBound (b_exp - 1) *
              (θ ^ (a - 1) * (1 - θ) ^ (b_exp - 1)) := by ring
    calc (q.2.1 - q.1.1) * ‖∫ z, K q.1.1 q.1.2 (sMap q θ) z * G (sMap q θ) z q.2.1 q.2.2‖
        ≤ (q.2.1 - q.1.1) * (c_z * TauCeti.heatKernel (q.2.1 - q.1.1) (q.2.2 - q.1.2)) :=
          mul_le_mul_of_nonneg_left hz_le hτ_pos.le
      _ ≤ T₀ * ((C_K * C_G * exp ((μ_K + μ_G) * T₀) * rpowBound (a - 1) * rpowBound (b_exp - 1) *
            (θ ^ (a - 1) * (1 - θ) ^ (b_exp - 1))) * B_peak) :=
          mul_le_mul hτ.2
            (mul_le_mul hcz_le hpeak (TauCeti.heatKernel_pos hτ_pos _).le (by positivity))
            (mul_nonneg hcz_nn (TauCeti.heatKernel_pos hτ_pos _).le) hT₀.le
      _ = outerBound θ := by
          simp only [outerBound]
          ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact hinner_contAt θ hθ

private theorem exists_seed_bound_one_of_globalDriftPot {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V) :
    ∃ A > 0, ∀ ⦃t s : ℝ⦄, t < s → ∀ x z,
      |leviSeed b V t x s z| ≤
        A * exp (1 * (s - t)) * (s - t) ^ (-1 / 2 : ℝ) *
          TauCeti.heatKernel (s - t) (z - x) := by
  obtain ⟨A, hA, hseed0⟩ :=
    exists_abs_leviSeed_le ι M K_V hbV.drift_bound_nonneg hbV.pot_bound_nonneg
  refine ⟨A, hA, fun t s hts x z ↦ ?_⟩
  rw [one_mul]
  exact hseed0 hbV.norm_drift_le hbV.abs_pot_le hts x z

/-- Joint continuity of every Volterra iterate `leviIter b V n` on `{q | q.1.1 < q.2.1}`. -/
theorem continuousOn_leviIter {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V) (n : ℕ) :
    ContinuousOn
      (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
        leviIter b V n q.1.1 q.1.2 q.2.1 q.2.2)
      {q | q.1.1 < q.2.1} := by
  obtain ⟨A, hA, hseed⟩ := exists_seed_bound_one_of_globalDriftPot hbV
  have hseed_exp : ∀ ⦃t s : ℝ⦄, t < s → ∀ x z,
      |leviSeed b V t x s z| ≤
        A * exp (1 * (s - t)) * (s - t) ^ (1 / 2 - 1 : ℝ) *
          TauCeti.heatKernel (s - t) (z - x) := by
    intro t s hts x z
    rw [show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num]
    exact hseed hts x z
  induction n with
  | zero => exact continuousOn_leviSeed hbV.continuous_drift hbV.continuous_pot
  | succ m ih =>
      refine (continuousOn_volterraStep
        (continuousOn_leviSeed hbV.continuous_drift hbV.continuous_pot) ih
        (fun _ _ _ _ hst ↦ leviSeed_of_le hst) (fun _ _ _ _ hus ↦ leviIter_of_le m hus)
        (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < ((m : ℝ) + 1) / 2)
        hA.le (leviCoeff_nonneg hA.le m) zero_le_one zero_le_one hseed_exp
        (fun s u hsu z y ↦ by
          rw [show (((m : ℝ) + 1) / 2 - 1) = ((m : ℝ) - 1) / 2 by ring]
          exact abs_leviIter_le_of_seed_bound hA.le hseed m hsu z y)).congr fun q hq ↦ ?_
      simp [leviIter_succ, show q.1.1 < q.2.1 from hq]

/-- Joint Borel measurability of every Volterra iterate `leviIter b V n`. -/
theorem measurable_leviIter {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V) (n : ℕ) :
    Measurable
      (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
        leviIter b V n q.1.1 q.1.2 q.2.1 q.2.2) :=
  measurable_of_continuousOn_open_of_eq_zero
    (isOpen_lt continuous_fst.fst continuous_snd.fst)
    (continuousOn_leviIter hbV n)
    fun _ hq ↦ leviIter_of_le n (not_lt.mp hq)

/-- Joint continuity of `leviResolvent` on `{q | q.1.1 < q.2.1}` via the Weierstrass M-test. -/
theorem continuousOn_leviResolvent {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V) :
    ContinuousOn
      (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
        leviResolvent b V q.1.1 q.1.2 q.2.1 q.2.2)
      {q | q.1.1 < q.2.1} := by
  obtain ⟨A, hA, hseed⟩ := exists_seed_bound_one_of_globalDriftPot hbV
  let S : Set ((ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι)) := {q | q.1.1 < q.2.1}
  intro q₀ hq₀
  have hq₀_lt : q₀.1.1 < q₀.2.1 := hq₀
  refine ContinuousAt.continuousWithinAt ?_
  set δ₀ : ℝ := (q₀.2.1 - q₀.1.1) / 2
  have hδ₀ : 0 < δ₀ := half_pos (sub_pos.mpr hq₀_lt)
  set T₀ : ℝ := (q₀.2.1 - q₀.1.1) + 2
  have hT₀ : 0 < T₀ := by linarith
  set d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  let U : Set ((ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι)) :=
    {q | δ₀ < q.2.1 - q.1.1 ∧ q.2.1 - q.1.1 < T₀}
  have hU_open : IsOpen U := by
    have hc_diff : Continuous (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
        q.2.1 - q.1.1) := continuous_snd.fst.sub continuous_fst.fst
    exact (isOpen_lt continuous_const hc_diff).inter (isOpen_lt hc_diff continuous_const)
  have hq₀U : q₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · simp only [δ₀]
      linarith [sub_pos.mpr hq₀_lt]
    · simp only [T₀]
      linarith
  have hUS : U ⊆ S := fun _ hq ↦ sub_pos.mp (hδ₀.trans hq.1)
  set M_r : ℝ := max 1 ((δ₀ / T₀) ^ (-1 / 2 : ℝ))
  have hMr_pos : 0 < M_r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let B_n : ℕ → ℝ := fun n ↦
    (leviCoeff A n * T₀ ^ (((n : ℝ) - 1) / 2)) * (exp T₀ * M_r * (4 * π * δ₀) ^ (-d / 2))
  have hBn_sum : Summable B_n := (summable_leviCoeff_mul_rpow hA.le hT₀).1.mul_right _
  refine (continuousOn_tsum (fun n ↦ (continuousOn_leviIter hbV n).mono hUS) hBn_sum
    fun n q hq ↦ ?_).continuousAt (hU_open.mem_nhds hq₀U)
  have hq_mem : δ₀ < q.2.1 - q.1.1 ∧ q.2.1 - q.1.1 < T₀ := hq
  have hlt : q.1.1 < q.2.1 := hUS hq
  have hτ_pos : 0 < q.2.1 - q.1.1 := sub_pos.mpr hlt
  have hc_nn : 0 ≤ leviCoeff A n := leviCoeff_nonneg hA.le n
  rw [Real.norm_eq_abs]
  have hpeak : TauCeti.heatKernel (q.2.1 - q.1.1) (q.2.2 - q.1.2) ≤ (4 * π * δ₀) ^ (-d / 2) :=
    heatKernel_le_rpow_of_ge hδ₀ hq_mem.1.le (q.2.2 - q.1.2)
  have hrpow_n : (q.2.1 - q.1.1) ^ (((n : ℝ) - 1) / 2) ≤ T₀ ^ (((n : ℝ) - 1) / 2) * M_r := by
    cases n with
    | zero =>
        simp only [Nat.cast_zero, zero_sub]
        have h1 : (q.2.1 - q.1.1) ^ (-1 / 2 : ℝ) ≤ δ₀ ^ (-1 / 2 : ℝ) :=
          rpow_le_rpow_of_nonpos hδ₀ hq_mem.1.le (by norm_num)
        have h2 : δ₀ ^ (-1 / 2 : ℝ) = T₀ ^ (-1 / 2 : ℝ) * (δ₀ / T₀) ^ (-1 / 2 : ℝ) := by
          rw [div_rpow hδ₀.le hT₀.le]
          field_simp [(rpow_pos_of_pos hT₀ (-1 / 2 : ℝ)).ne']
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    | succ m =>
        have hnn : 0 ≤ (((m + 1 : ℕ) : ℝ) - 1) / 2 := by
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) m]
        exact ((rpow_le_rpow hτ_pos.le hq_mem.2.le hnn).trans_eq (mul_one _).symm).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  have hexp_le : exp (1 * (q.2.1 - q.1.1)) ≤ exp T₀ := exp_le_exp.mpr (by linarith [hq_mem.2])
  calc |leviIter b V n q.1.1 q.1.2 q.2.1 q.2.2|
      ≤ leviCoeff A n * exp (1 * (q.2.1 - q.1.1)) * (q.2.1 - q.1.1) ^ (((n : ℝ) - 1) / 2) *
          TauCeti.heatKernel (q.2.1 - q.1.1) (q.2.2 - q.1.2) :=
        abs_leviIter_le_of_seed_bound hA.le hseed n hlt q.1.2 q.2.2
    _ ≤ leviCoeff A n * exp T₀ * (T₀ ^ (((n : ℝ) - 1) / 2) * M_r) *
          (4 * π * δ₀) ^ (-d / 2) :=
        mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hc_nn) hrpow_n
            (rpow_nonneg hτ_pos.le _) (by positivity))
          hpeak (TauCeti.heatKernel_pos hτ_pos _).le (by positivity)
    _ = B_n n := by
        simp only [B_n]
        ring

/-- Joint Borel measurability of `leviResolvent`. -/
theorem measurable_leviResolvent {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V) :
    Measurable
      (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
        leviResolvent b V q.1.1 q.1.2 q.2.1 q.2.2) :=
  measurable_of_continuousOn_open_of_eq_zero
    (isOpen_lt continuous_fst.fst continuous_snd.fst)
    (continuousOn_leviResolvent hbV)
    fun _ hq ↦ leviResolvent_of_le (not_lt.mp hq)

/-- Global Gaussian upper bound on `leviResolvent b V`:
`|leviResolvent b V t x u y| ≤ C * ((u - t)^(-1/2) + 1) * exp (C * (u - t)) *
heatKernel (u - t) (y - x)`. -/
theorem exists_abs_leviResolvent_le {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V) :
    ∃ C > 0, ∀ ⦃t u : ℝ⦄, t < u → ∀ x y,
      |leviResolvent b V t x u y| ≤
        C * ((u - t) ^ (-1 / 2 : ℝ) + 1) * exp (C * (u - t)) *
          TauCeti.heatKernel (u - t) (y - x) := by
  obtain ⟨A, hA, hseed⟩ := exists_seed_bound_one_of_globalDriftPot hbV
  set C : ℝ := max (max A (π * A ^ 2)) (2 * π * A ^ 2 + 1)
  have hC : 0 < C := lt_of_lt_of_le hA ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C, hC, fun t u htu x y ↦ ?_⟩
  have hut : 0 < u - t := sub_pos.mpr htu
  obtain ⟨-, -, hbd⟩ := summable_and_abs_leviResolvent_le_of_seed_bound hA.le hseed htu x y
  have hA_le : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hπA_le : π * A ^ 2 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC2 : 2 * π * A ^ 2 + 1 ≤ C := le_max_right _ _
  have hexp_le : exp (1 * (u - t)) * exp (2 * π * A ^ 2 * (u - t)) ≤ exp (C * (u - t)) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by nlinarith)
  have hlin_le : A * (u - t) ^ (-1 / 2 : ℝ) + π * A ^ 2 ≤ C * ((u - t) ^ (-1 / 2 : ℝ) + 1) := by
    nlinarith [rpow_nonneg hut.le (-1 / 2 : ℝ)]
  calc |leviResolvent b V t x u y|
      ≤ exp (1 * (u - t)) * (A * (u - t) ^ (-1 / 2 : ℝ) + π * A ^ 2) *
          exp (2 * π * A ^ 2 * (u - t)) * TauCeti.heatKernel (u - t) (y - x) := hbd
    _ = (exp (1 * (u - t)) * exp (2 * π * A ^ 2 * (u - t))) *
          (A * (u - t) ^ (-1 / 2 : ℝ) + π * A ^ 2) *
          TauCeti.heatKernel (u - t) (y - x) := by ring
    _ ≤ exp (C * (u - t)) * (C * ((u - t) ^ (-1 / 2 : ℝ) + 1)) *
          TauCeti.heatKernel (u - t) (y - x) :=
        mul_le_mul (mul_le_mul hexp_le hlin_le (by positivity) (exp_pos _).le)
          le_rfl (TauCeti.heatKernel_pos hut _).le (by positivity)
    _ = C * ((u - t) ^ (-1 / 2 : ℝ) + 1) * exp (C * (u - t)) *
          TauCeti.heatKernel (u - t) (y - x) := by ring

/-- `(α, L)`-independent Gaussian upper bound on `leviResolvent b 0` (`V = 0`). -/
theorem exists_abs_leviResolvent_zero_le (ι : Type*) [Fintype ι] (M : ℝ) (hM : 0 ≤ M) :
    ∃ A > 0, ∀ {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι},
      (∀ t x, ‖b t x‖ ≤ M) →
      ∀ ⦃t u : ℝ⦄, t < u → ∀ x y,
        |leviResolvent b 0 t x u y| ≤
          (A * (u - t) ^ (-1 / 2 : ℝ) + π * A ^ 2) * exp (2 * π * A ^ 2 * (u - t)) *
            TauCeti.heatKernel (u - t) (y - x) := by
  obtain ⟨A, hA, hseed0⟩ := exists_abs_leviSeed_zero_le ι M hM
  refine ⟨A, hA, fun {b} hb t u htu x y ↦ ?_⟩
  have hseed : ∀ ⦃t s : ℝ⦄, t < s → ∀ x z,
      |leviSeed b 0 t x s z| ≤
        A * exp (0 * (s - t)) * (s - t) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (s - t) (z - x) := by
    intro t s hts x z
    simpa using hseed0 hb hts x z
  simpa using (summable_and_abs_leviResolvent_le_of_seed_bound hA.le hseed htu x y).2.2

/-- Summable termwise Gaussian domination of `leviIter b V n` under `IsGlobalDriftPot`. -/
theorem exists_leviIter_gaussian_bound {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V) :
    ∃ (A : ℝ) (c : ℕ → ℝ), 0 < A ∧ (∀ n, 0 ≤ c n) ∧ Summable c ∧
      (∀ ⦃t s : ℝ⦄, t < s → ∀ x z,
        |leviSeed b V t x s z| ≤
          A * exp (s - t) * (s - t) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (s - t) (z - x)) ∧
      (∀ n ⦃t u : ℝ⦄, t < u → ∀ x y,
        |leviIter b V n t x u y| ≤
          c n * exp (u - t) * (u - t) ^ (((n : ℝ) - 1) / 2) *
            TauCeti.heatKernel (u - t) (y - x)) ∧
      (∀ ⦃t u : ℝ⦄, t < u → ∀ x y, Summable (fun n ↦ leviIter b V n t x u y)) := by
  obtain ⟨A, hA, hseed0⟩ :=
    exists_abs_leviSeed_le ι M K_V hbV.drift_bound_nonneg hbV.pot_bound_nonneg
  have hseed1 : ∀ ⦃t s : ℝ⦄, t < s → ∀ x z,
      |leviSeed b V t x s z| ≤
        A * exp (1 * (s - t)) * (s - t) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (s - t) (z - x) := by
    intro t s hts x z
    rw [one_mul]
    exact hseed0 hbV.norm_drift_le hbV.abs_pot_le hts x z
  refine ⟨A, leviCoeff A, hA, leviCoeff_nonneg hA.le, summable_leviCoeff hA.le,
    hseed0 hbV.norm_drift_le hbV.abs_pot_le,
    fun n t u htu x y ↦ ?_,
    fun t u htu x y ↦
      (summable_and_abs_leviResolvent_le_of_seed_bound hA.le hseed1 htu x y).2.1⟩
  simpa only [one_mul] using abs_leviIter_le_of_seed_bound hA.le hseed1 n htu x y

private theorem integrable_volterraPair_of_seed_iter {ι : Type*} [Fintype ι]
    {α M L K_V A : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V) (hA : 0 ≤ A)
    (hseed : ∀ ⦃t s : ℝ⦄, t < s → ∀ x z,
      |leviSeed b V t x s z| ≤
        A * exp (1 * (s - t)) * (s - t) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (s - t) (z - x))
    (m : ℕ) {t u : ℝ} (htu : t < u) (x y : EuclideanSpace ℝ ι) :
    (∀ ⦃s : ℝ⦄, s ∈ Ioo t u →
      Integrable (fun z ↦ leviSeed b V t x s z * leviIter b V m s z u y) ∧
        ‖∫ z, leviSeed b V t x s z * leviIter b V m s z u y‖ ≤
          A * leviCoeff A m * exp (1 * (u - t)) *
            ((s - t) ^ (1 / 2 - 1 : ℝ) * (u - s) ^ (((m : ℝ) + 1) / 2 - 1)) *
            TauCeti.heatKernel (u - t) (y - x)) ∧
    IntegrableOn (fun s ↦ ∫ z, leviSeed b V t x s z * leviIter b V m s z u y) (Ioo t u) := by
  have hm_s := measurable_leviSeed hbV.continuous_drift hbV.continuous_pot
  have hm_m := measurable_leviIter hbV m
  have hc_nn : 0 ≤ leviCoeff A m := leviCoeff_nonneg hA m
  have hinner : ∀ ⦃s : ℝ⦄, s ∈ Ioo t u →
      Integrable (fun z ↦ leviSeed b V t x s z * leviIter b V m s z u y) ∧
        ‖∫ z, leviSeed b V t x s z * leviIter b V m s z u y‖ ≤
          A * leviCoeff A m * exp (1 * (u - t)) *
            ((s - t) ^ (1 / 2 - 1 : ℝ) * (u - s) ^ (((m : ℝ) + 1) / 2 - 1)) *
            TauCeti.heatKernel (u - t) (y - x) := by
    intro s hs
    have hst_pos : 0 < s - t := sub_pos.mpr hs.1
    have hsu_pos : 0 < u - s := sub_pos.mpr hs.2
    set c_z : ℝ := (A * exp (1 * (s - t)) * (s - t) ^ (-1 / 2 : ℝ)) *
      (leviCoeff A m * exp (1 * (u - s)) * (u - s) ^ (((m : ℝ) - 1) / 2))
    have hz_dom := (integrable_heatKernel_mul_heatKernel hst_pos hsu_pos x y).const_mul c_z
    have hpt : ∀ z, ‖leviSeed b V t x s z * leviIter b V m s z u y‖ ≤
        c_z * (TauCeti.heatKernel (s - t) (z - x) * TauCeti.heatKernel (u - s) (y - z)) := by
      intro z
      rw [Real.norm_eq_abs, abs_mul]
      have hKz : 0 ≤ TauCeti.heatKernel (s - t) (z - x) :=
        (TauCeti.heatKernel_pos hst_pos (z - x)).le
      refine (mul_le_mul (hseed hs.1 x z)
        (abs_leviIter_le_of_seed_bound hA hseed m hs.2 z y) (abs_nonneg _)
        (by positivity)).trans_eq ?_
      simp only [c_z]
      ring
    have hm1 : Measurable (fun z : EuclideanSpace ℝ ι ↦ ((t, x), (s, z))) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have hm2 : Measurable (fun z : EuclideanSpace ℝ ι ↦ ((s, z), (u, y))) :=
      (measurable_const.prodMk measurable_id).prodMk measurable_const
    refine ⟨hz_dom.mono' ((hm_s.comp hm1).mul (hm_m.comp hm2)).aestronglyMeasurable
      (ae_of_all _ hpt), ?_⟩
    refine (norm_integral_le_of_norm_le hz_dom (ae_of_all _ hpt)).trans_eq ?_
    rw [integral_const_mul, integral_heatKernel_mul_heatKernel hst_pos hsu_pos x y,
      show (s - t) + (u - s) = u - t by ring]
    have hexp_mul : exp (1 * (s - t)) * exp (1 * (u - s)) = exp (1 * (u - t)) := by
      rw [← exp_add]
      congr 1
      ring
    simp only [c_z, show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num,
      show ((m : ℝ) - 1) / 2 = ((m : ℝ) + 1) / 2 - 1 by ring]
    linear_combination
      A * leviCoeff A m * ((s - t) ^ (1 / 2 - 1 : ℝ) *
        (u - s) ^ (((m : ℝ) + 1) / 2 - 1)) * TauCeti.heatKernel (u - t) (y - x) * hexp_mul
  refine ⟨hinner, ?_⟩
  have hm1 : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ ((t, x), p)) :=
    measurable_const.prodMk measurable_id
  have hm2 : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ (p, (u, y))) :=
    measurable_id.prodMk measurable_const
  have hsm : StronglyMeasurable (fun s : ℝ ↦
      ∫ z, leviSeed b V t x s z * leviIter b V m s z u y) :=
    ((hm_s.comp hm1).mul (hm_m.comp hm2)).stronglyMeasurable.integral_prod_right'
  have hbeta := (integrableOn_Ioo_sub_rpow_mul_sub_rpow htu
    (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < ((m : ℝ) + 1) / 2)).const_mul
    (A * leviCoeff A m * exp (1 * (u - t)) * TauCeti.heatKernel (u - t) (y - x))
  refine hbeta.mono' hsm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  refine ((hinner hs).2).trans_eq ?_
  ring

/-- Second-kind Volterra integral equation satisfied by `leviResolvent`: for `t < u`,
`leviResolvent b V t x u y = leviSeed b V t x u y + ∫ s in Ioo t u, ∫ z, leviSeed b V t x s z *
leviResolvent b V s z u y`. -/
theorem leviResolvent_eq_add_integral {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V)
    {t u : ℝ} (htu : t < u) (x y : EuclideanSpace ℝ ι) :
    leviResolvent b V t x u y =
      leviSeed b V t x u y +
        ∫ s in Ioo t u, ∫ z, leviSeed b V t x s z * leviResolvent b V s z u y := by
  obtain ⟨A, hA, hseed⟩ := exists_seed_bound_one_of_globalDriftPot hbV
  obtain ⟨-, hsum_res, -⟩ := summable_and_abs_leviResolvent_le_of_seed_bound hA.le hseed htu x y
  rw [leviResolvent_def, hsum_res.tsum_eq_zero_add, leviIter_zero]
  congr 1
  have hsucc_eq : (∑' n : ℕ, leviIter b V (n + 1) t x u y) =
      ∑' n : ℕ, ∫ s in Ioo t u, ∫ z, leviSeed b V t x s z * leviIter b V n s z u y :=
    tsum_congr fun n ↦ by simp [leviIter_succ, htu]
  rw [hsucc_eq]
  have hpair := fun n ↦ integrable_volterraPair_of_seed_iter hbV hA.le hseed n htu x y
  have hut : 0 < u - t := sub_pos.mpr htu
  have hK_nn : 0 ≤ TauCeti.heatKernel (u - t) (y - x) := (TauCeti.heatKernel_pos hut _).le
  have hswap_s : (∑' n : ℕ, ∫ s in Ioo t u, ∫ z, leviSeed b V t x s z * leviIter b V n s z u y) =
      ∫ s in Ioo t u, ∑' n : ℕ, ∫ z, leviSeed b V t x s z * leviIter b V n s z u y := by
    refine (MeasureTheory.integral_tsum (fun n ↦ (hpair n).2.aestronglyMeasurable) ?_).symm
    let D_n : ℕ → ℝ := fun n ↦
      (leviCoeff A (n + 1) * (u - t) ^ ((((n + 1 : ℕ) : ℝ) - 1) / 2)) *
        (exp (1 * (u - t)) * TauCeti.heatKernel (u - t) (y - x))
    have hDn_nn : ∀ n, 0 ≤ D_n n := fun n ↦ by
      have hc := leviCoeff_nonneg hA.le (n + 1)
      dsimp only [D_n]
      positivity
    have hDn_sum : Summable D_n :=
      ((summable_leviCoeff_mul_rpow hA.le hut).1.comp_injective Nat.succ_injective).mul_right _
    have htop : (∑' n, ENNReal.ofReal (D_n n)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hDn_nn hDn_sum]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top htop
      (Summable.tsum_le_tsum (fun n ↦ ?_) CompleteLattice.summable CompleteLattice.summable)
    have hc_n : 0 ≤ leviCoeff A n := leviCoeff_nonneg hA.le n
    set g_n : ℝ → ℝ := fun s ↦
      (A * leviCoeff A n * exp (1 * (u - t)) * TauCeti.heatKernel (u - t) (y - x)) *
        ((s - t) ^ (1 / 2 - 1 : ℝ) * (u - s) ^ (((n : ℝ) + 1) / 2 - 1))
    have hgn_int : IntegrableOn g_n (Ioo t u) :=
      (integrableOn_Ioo_sub_rpow_mul_sub_rpow htu (by norm_num) (by positivity)).const_mul _
    have hgn_nn : ∀ᵐ s ∂volume.restrict (Ioo t u), 0 ≤ g_n s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs1 : 0 < s - t := sub_pos.mpr hs.1
      have hs2 : 0 < u - s := sub_pos.mpr hs.2
      dsimp only [g_n]
      positivity
    have hle_ae : ∀ᵐ s ∂volume.restrict (Ioo t u),
        ‖∫ z, leviSeed b V t x s z * leviIter b V n s z u y‖ₑ ≤ ENNReal.ofReal (g_n s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal (((hpair n).1 hs).2.trans_eq ?_)
      simp only [g_n]
      ring
    calc (∫⁻ s in Ioo t u, ‖∫ z, leviSeed b V t x s z * leviIter b V n s z u y‖ₑ)
        ≤ ∫⁻ s in Ioo t u, ENNReal.ofReal (g_n s) := lintegral_mono_ae hle_ae
      _ = ENNReal.ofReal (∫ s in Ioo t u, g_n s) :=
          (ofReal_integral_eq_lintegral_ofReal hgn_int hgn_nn).symm
      _ = ENNReal.ofReal (D_n n) := by
          congr 1
          have hexp_sum :
              (1 : ℝ) / 2 + ((n : ℝ) + 1) / 2 - 1 = (((n + 1 : ℕ) : ℝ) - 1) / 2 := by
            push_cast
            ring
          simp only [g_n, D_n]
          rw [integral_const_mul, integral_Ioo_sub_rpow_mul_sub_rpow htu
            (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / 2),
            hexp_sum, ← leviCoeff_succ_eq A n]
          ring
  rw [hswap_s]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hst_pos : 0 < s - t := sub_pos.mpr hs.1
  have hsu_pos : 0 < u - s := sub_pos.mpr hs.2
  rw [(MeasureTheory.integral_tsum (fun n ↦ ((hpair n).1 hs).1.aestronglyMeasurable) ?_).symm]
  · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [leviResolvent_def, tsum_mul_left]
  · let E_n : ℕ → ℝ := fun n ↦
      (leviCoeff A n * (u - s) ^ (((n : ℝ) - 1) / 2)) *
        (A * exp (1 * (s - t)) * (s - t) ^ (-1 / 2 : ℝ) * exp (1 * (u - s)) *
          TauCeti.heatKernel (u - t) (y - x))
    have hEn_nn : ∀ n, 0 ≤ E_n n := fun n ↦ by
      have hc := leviCoeff_nonneg hA.le n
      dsimp only [E_n]
      positivity
    have hEn_sum : Summable E_n := (summable_leviCoeff_mul_rpow hA.le hsu_pos).1.mul_right _
    have htop : (∑' n, ENNReal.ofReal (E_n n)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hEn_nn hEn_sum]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top htop
      (Summable.tsum_le_tsum (fun n ↦ ?_) CompleteLattice.summable CompleteLattice.summable)
    have hc_n : 0 ≤ leviCoeff A n := leviCoeff_nonneg hA.le n
    set c_sn : ℝ := (leviCoeff A n * (u - s) ^ (((n : ℝ) - 1) / 2)) *
      (A * exp (1 * (s - t)) * (s - t) ^ (-1 / 2 : ℝ) * exp (1 * (u - s)))
    have hcsn_nn : 0 ≤ c_sn := by positivity
    have hz_int := (integrable_heatKernel_mul_heatKernel hst_pos hsu_pos x y).const_mul c_sn
    have hz_le : ∀ z : EuclideanSpace ℝ ι,
        ‖leviSeed b V t x s z * leviIter b V n s z u y‖ₑ ≤
          ENNReal.ofReal (c_sn * (TauCeti.heatKernel (s - t) (z - x) *
            TauCeti.heatKernel (u - s) (y - z))) := by
      intro z
      rw [Real.eNorm_eq_ofReal_abs, abs_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have hKz : 0 ≤ TauCeti.heatKernel (s - t) (z - x) :=
        (TauCeti.heatKernel_pos hst_pos _).le
      refine (mul_le_mul (hseed hs.1 x z) (abs_leviIter_le_of_seed_bound hA.le hseed n hs.2 z y)
        (abs_nonneg _) (by positivity)).trans_eq ?_
      simp only [c_sn]
      ring
    calc (∫⁻ z, ‖leviSeed b V t x s z * leviIter b V n s z u y‖ₑ)
        ≤ ∫⁻ z, ENNReal.ofReal (c_sn * (TauCeti.heatKernel (s - t) (z - x) *
            TauCeti.heatKernel (u - s) (y - z))) := lintegral_mono hz_le
      _ = ENNReal.ofReal (∫ z, c_sn * (TauCeti.heatKernel (s - t) (z - x) *
            TauCeti.heatKernel (u - s) (y - z))) :=
          (ofReal_integral_eq_lintegral_ofReal hz_int (ae_of_all _ fun _ ↦
            mul_nonneg hcsn_nn (mul_nonneg (TauCeti.heatKernel_pos hst_pos _).le
              (TauCeti.heatKernel_pos hsu_pos _).le))).symm
      _ = ENNReal.ofReal (E_n n) := by
          congr 1
          rw [integral_const_mul, integral_heatKernel_mul_heatKernel hst_pos hsu_pos x y,
            show (s - t) + (u - s) = u - t by ring]
          simp only [c_sn, E_n]
          ring

end LeviSeries

end TauCeti.PDE
