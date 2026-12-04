module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexAsymptotics
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Order-Conjugation Symmetry and Weber's Second Exponential Integral

Schwarz reflection in both the order parameter `ν : ℂ` and cut-plane argument `z ∈ slitPlane` for
`Complex.besselI`, together with Weber's second exponential integral expressing
`∫ t in Ioi 0, t * J_ν(α t) * J_ν(β t) * exp (-p^2 t^2)` in terms of `I_ν`.

## Main declarations

* `Complex.besselI_star_order_conj`, `Complex.besselI_star_order_ofReal`: Schwarz reflection
  `I_{starRingEnd ℂ ν}(starRingEnd ℂ z) = starRingEnd ℂ (I_ν(z))` on `Complex.slitPlane` and for
  positive real arguments.
* `Complex.integral_mul_besselJ_mul_besselJ_cexp`, `Real.integral_mul_besselJ_mul_besselJ_exp`:
  Weber's second exponential integral for complex and real parameters.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real Polynomial

namespace Complex

/-- Schwarz reflection in both order and cut-plane argument for `Complex.besselI`:
for every `ν : ℂ` and `z ∈ Complex.slitPlane`,
`I_{starRingEnd ℂ ν}(starRingEnd ℂ z) = starRingEnd ℂ (I_ν(z))`. -/
theorem besselI_star_order_conj (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselI (starRingEnd ℂ ν) (starRingEnd ℂ z) = starRingEnd ℂ (besselI ν z) := by
  have hz2 : z / 2 ∈ slitPlane := by simpa [slitPlane] using hz
  have harg : (z / 2).arg ≠ Real.pi := slitPlane_arg_ne_pi hz2
  have hsum_conj :
      HasSum (fun j : ℕ ↦ starRingEnd ℂ ((z / 2) ^ (2 * (j : ℂ) + ν) /
        (j.factorial * Gamma (j + ν + 1)))) (starRingEnd ℂ (besselI ν z)) :=
    (hasSum_besselI ν z).map (starRingEnd ℂ) continuous_conj
  have hsum_target := hasSum_besselI (starRingEnd ℂ ν) (starRingEnd ℂ z)
  refine hsum_target.unique (hsum_conj.congr_fun fun j ↦ ?_)
  have hpow :
      (starRingEnd ℂ z / 2) ^ (2 * (j : ℂ) + starRingEnd ℂ ν) =
        starRingEnd ℂ ((z / 2) ^ (2 * (j : ℂ) + ν)) := by
    have h1 : starRingEnd ℂ z / 2 = starRingEnd ℂ (z / 2) := by simp [map_ofNat]
    have h2 : 2 * (j : ℂ) + starRingEnd ℂ ν = starRingEnd ℂ (2 * (j : ℂ) + ν) := by
      simp [map_ofNat]
    have harg' : (starRingEnd ℂ (z / 2)).arg ≠ Real.pi := by
      have hsp' : starRingEnd ℂ (z / 2) ∈ slitPlane := by
        rw [mem_slitPlane_iff] at hz2 ⊢
        simpa [map_ofNat] using hz2
      exact slitPlane_arg_ne_pi hsp'
    rw [h1, h2, cpow_conj (starRingEnd ℂ (z / 2)) (2 * (j : ℂ) + ν) harg',
      starRingEnd_self_apply]
  have hgam :
      Gamma ((j : ℂ) + starRingEnd ℂ ν + 1) = starRingEnd ℂ (Gamma ((j : ℂ) + ν + 1)) := by
    have h3 : (j : ℂ) + starRingEnd ℂ ν + 1 = starRingEnd ℂ ((j : ℂ) + ν + 1) := by simp
    rw [h3, Gamma_conj]
  rw [map_div₀, map_mul, map_natCast, hpow, hgam]

/-- Specialization of `Complex.besselI_star_order_conj` to positive real arguments `x > 0`:
`I_{starRingEnd ℂ ν}(x) = starRingEnd ℂ (I_ν(x))`. -/
theorem besselI_star_order_ofReal (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    besselI (starRingEnd ℂ ν) (x : ℂ) = starRingEnd ℂ (besselI ν (x : ℂ)) := by
  have hxsp : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hx
  simpa using besselI_star_order_conj ν hxsp

/-! ### Auxiliary lemmas for Weber's second exponential integral -/

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] [CharZero K]
    {x : K} (hx : ∀ k : ℕ, x + k ≠ 0) (n : ℕ) :
    (ascPochhammer K n).eval x ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih (hx n)

private lemma Gamma_add_nat_eq_ascPochhammer {s : ℂ} (hs : ∀ k : ℕ, s + k ≠ 0) (n : ℕ) :
    Gamma (s + n) = (ascPochhammer ℂ n).eval s * Gamma s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : s + ((n + 1 : ℕ) : ℂ) = (s + n) + 1 := by push_cast; ring
    rw [h1, Gamma_add_one _ (hs n), ih, ascPochhammer_succ_eval]
    ring

private lemma chu_vandermonde_ascPochhammer {K : Type*} [Field K] [CharZero K]
    (r : ℕ) {x : K} (hx : ∀ k : ℕ, x + k ≠ 0) (s : ℕ) :
    (∑ j ∈ Finset.range (r + 1),
      (r.choose j : K) * (s.choose j : K) * (j.factorial : K) /
        (ascPochhammer K j).eval x) =
      (ascPochhammer K s).eval (x + r) / (ascPochhammer K s).eval x := by
  induction r generalizing x s with
  | zero =>
    simp [div_self (ascPochhammer_eval_ne_zero hx s)]
  | succ r ih =>
    rw [Finset.sum_range_succ']
    have hsplit :
        (∑ j ∈ Finset.range (r + 1),
          ((r + 1).choose (j + 1) : K) * (s.choose (j + 1) : K) *
            ((j + 1).factorial : K) / (ascPochhammer K (j + 1)).eval x) =
          (∑ j ∈ Finset.range (r + 1),
            (r.choose j : K) * (s.choose (j + 1) : K) *
              ((j + 1).factorial : K) / (ascPochhammer K (j + 1)).eval x) +
          (∑ j ∈ Finset.range (r + 1),
            (r.choose (j + 1) : K) * (s.choose (j + 1) : K) *
              ((j + 1).factorial : K) / (ascPochhammer K (j + 1)).eval x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ r j, Nat.cast_add]
      ring
    have hfirst :
        (∑ j ∈ Finset.range (r + 1),
          (r.choose (j + 1) : K) * (s.choose (j + 1) : K) *
            ((j + 1).factorial : K) / (ascPochhammer K (j + 1)).eval x) +
        (Nat.choose (r + 1) 0 : K) * (Nat.choose s 0 : K) * ((0 : ℕ).factorial : K) /
          (ascPochhammer K 0).eval x =
        ∑ j ∈ Finset.range (r + 1),
          (r.choose j : K) * (s.choose j : K) * (j.factorial : K) /
            (ascPochhammer K j).eval x := by
      rw [Finset.sum_range_succ' (fun j ↦ (r.choose j : K) * (s.choose j : K) *
        (j.factorial : K) / (ascPochhammer K j).eval x) r]
      have hlast : r.choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r)
      rw [Finset.sum_range_succ (fun j ↦ (r.choose (j + 1) : K) * (s.choose (j + 1) : K) *
        ((j + 1).factorial : K) / (ascPochhammer K (j + 1)).eval x) r, hlast]
      simp
    rw [hsplit, add_assoc, add_comm (∑ j ∈ Finset.range (r + 1), _), hfirst, ih hx s]
    cases s with
    | zero =>
      simp
    | succ s =>
      have hx1 : ∀ k : ℕ, (x + 1) + k ≠ 0 := fun k h0 ↦
        hx (k + 1) (by push_cast; linear_combination h0)
      have hx0 : x ≠ 0 := by simpa using hx 0
      have hsecond :
          (∑ j ∈ Finset.range (r + 1),
            (r.choose j : K) * ((s + 1).choose (j + 1) : K) *
              ((j + 1).factorial : K) / (ascPochhammer K (j + 1)).eval x) =
            ((s + 1 : K) / x) *
              ∑ j ∈ Finset.range (r + 1),
                (r.choose j : K) * (s.choose j : K) * (j.factorial : K) /
                  (ascPochhammer K j).eval (x + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hch : ((s + 1).choose (j + 1) : K) * ((j + 1 : ℕ) : K) =
            (s + 1 : K) * (s.choose j : K) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq s j).symm
        have hfac : ((j + 1).factorial : K) = ((j + 1 : ℕ) : K) * (j.factorial : K) := by
          exact_mod_cast Nat.factorial_succ j
        have hpoch : (ascPochhammer K (j + 1)).eval x =
            x * (ascPochhammer K j).eval (x + 1) := by
          rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_comp]
          simp
        rw [hfac, hpoch]
        calc
          (r.choose j : K) * ((s + 1).choose (j + 1) : K) *
              (((j + 1 : ℕ) : K) * (j.factorial : K)) /
              (x * (ascPochhammer K j).eval (x + 1))
            = (r.choose j : K) * (((s + 1).choose (j + 1) : K) * ((j + 1 : ℕ) : K)) *
                (j.factorial : K) / (x * (ascPochhammer K j).eval (x + 1)) := by ring
          _ = (r.choose j : K) * ((s + 1 : K) * (s.choose j : K)) *
                (j.factorial : K) / (x * (ascPochhammer K j).eval (x + 1)) := by rw [hch]
          _ = ((s + 1 : K) / x) * ((r.choose j : K) * (s.choose j : K) *
                (j.factorial : K) / (ascPochhammer K j).eval (x + 1)) := by ring
      rw [hsecond, ih hx1 s]
      have hpoch_lhs1 : (ascPochhammer K (s + 1)).eval x =
          x * (ascPochhammer K s).eval (x + 1) := by
        rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_comp]
        simp
      have hpoch_num1 : (ascPochhammer K (s + 1)).eval (x + r) =
          (x + r) * (ascPochhammer K s).eval (x + 1 + r) := by
        rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_comp]
        simp [show x + (r : K) + 1 = x + 1 + r by ring]
      have hpoch_num2 : (ascPochhammer K (s + 1)).eval (x + ((r + 1 : ℕ) : K)) =
          (ascPochhammer K s).eval (x + 1 + r) * (x + r + 1 + s) := by
        have hxr : x + ((r + 1 : ℕ) : K) = (x + r) + 1 := by push_cast; ring
        rw [hxr, ascPochhammer_succ_eval, show x + (r : K) + 1 = x + 1 + r by ring]
      have hp1 : (ascPochhammer K s).eval (x + 1) ≠ 0 := ascPochhammer_eval_ne_zero hx1 s
      rw [hpoch_lhs1, hpoch_num1, hpoch_num2]
      field_simp [hx0, hp1]
      ring

private lemma sq_image_Ioi_zero : (fun t : ℝ ↦ t ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext u
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact sq_pos_of_pos ht
  · intro hu
    refine ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩

private lemma sq_hasDerivWithinAt_Ioi :
    ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * t) (Ioi 0) t :=
  fun t _ ↦ ((hasDerivAt_pow 2 t).congr_deriv (by ring)).hasDerivWithinAt

private lemma sq_injOn_Ioi : InjOn (fun x : ℝ ↦ x ^ 2) (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x := (mem_Ioi.mp hx).le
  have hy' : 0 ≤ y := (mem_Ioi.mp hy).le
  nlinarith

private lemma integral_Ioi_mul_rpow_sq_mul_cexp_neg_mul_sq {a : ℝ} (ha : 0 < a)
    {c : ℂ} (hc : 0 < c.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) * (((t ^ 2 : ℝ) ^ (a - 1) : ℝ) : ℂ) *
        exp (-c * ((t ^ 2 : ℝ) : ℂ)) =
      (2 : ℂ)⁻¹ * (Gamma (a : ℂ) / c ^ (a : ℂ)) := by
  have himg := sq_image_Ioi_zero
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    sq_hasDerivWithinAt_Ioi sq_injOn_Ioi
    (fun u : ℝ ↦ exp (-c * (u : ℂ)) * ((u ^ (a - 1) : ℝ) : ℂ))
  rw [himg, integral_cexp_neg_mul_rpow_Ioi ha hc] at hcov
  have hcongr :
      (∫ t in Ioi (0 : ℝ), |2 * t| • (exp (-c * ((t ^ 2 : ℝ) : ℂ)) *
        (((t ^ 2 : ℝ) ^ (a - 1) : ℝ) : ℂ))) =
      (2 : ℂ) * ∫ t in Ioi (0 : ℝ), (t : ℂ) * (((t ^ 2 : ℝ) ^ (a - 1) : ℝ) : ℂ) *
        exp (-c * ((t ^ 2 : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < 2 * t := by linarith [mem_Ioi.mp ht]
    rw [abs_of_pos ht0, Complex.real_smul, ofReal_mul, ofReal_ofNat]
    ring
  rw [hcongr] at hcov
  calc
    ∫ t in Ioi (0 : ℝ), (t : ℂ) * (((t ^ 2 : ℝ) ^ (a - 1) : ℝ) : ℂ) *
        exp (-c * ((t ^ 2 : ℝ) : ℂ))
      = (2 : ℂ)⁻¹ * ((2 : ℂ) * ∫ t in Ioi (0 : ℝ), (t : ℂ) *
          (((t ^ 2 : ℝ) ^ (a - 1) : ℝ) : ℂ) * exp (-c * ((t ^ 2 : ℝ) : ℂ))) := by ring
    _ = (2 : ℂ)⁻¹ * (Gamma (a : ℂ) / c ^ (a : ℂ)) := by rw [← hcov]

private lemma ascPochhammer_add_nat (R : Type*) [CommRing R] (j l : ℕ) :
    ascPochhammer R (j + l) =
      ascPochhammer R j * (ascPochhammer R l).comp (Polynomial.X + (j : R[X])) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc, ascPochhammer_succ_right, ih, ascPochhammer_succ_right,
      Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.natCast_comp]
    push_cast
    ring

private lemma hasSum_besselJ_mul_besselJ_series {ν : ℂ} (_hν : ∀ k : ℕ, ν + 1 + k ≠ 0)
    {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    HasSum
      (fun m : ℕ ↦ (-1 : ℂ) ^ m * ((α * β / 4 : ℝ) : ℂ) ^ ν *
        (∑ j ∈ Finset.range (m + 1),
          (((α / 2) ^ 2 : ℝ) : ℂ) ^ j * (((β / 2) ^ 2 : ℝ) : ℂ) ^ (m - j) /
            ((j.factorial : ℂ) * ((m - j).factorial : ℂ) *
              Gamma (ν + j + 1) * Gamma (ν + ((m - j : ℕ) : ℂ) + 1))) *
        ((t ^ 2 : ℝ) : ℂ) ^ (ν + m))
      (besselJ ν ((α : ℂ) * (t : ℂ)) * besselJ ν ((β : ℂ) * (t : ℂ))) := by
  have h1 := hasSum_regularizedHGFun (a := 0) (b := {ν + 1}) (by simp)
    (-(((α : ℂ) * (t : ℂ) / 2) ^ 2))
  have h2 := hasSum_regularizedHGFun (a := 0) (b := {ν + 1}) (by simp)
    (-(((β : ℂ) * (t : ℂ) / 2) ^ 2))
  have hcauchy := hasSum_sum_range_mul_of_summable_norm h1.summable.norm h2.summable.norm
  rw [h1.tsum_eq, h2.tsum_eq] at hcauchy
  have hpref :
      ((α : ℂ) * (t : ℂ) / 2) ^ ν * ((β : ℂ) * (t : ℂ) / 2) ^ ν =
        ((α * β / 4 : ℝ) : ℂ) ^ ν * ((t ^ 2 : ℝ) : ℂ) ^ ν := by
    rw [show ((α : ℂ) * (t : ℂ) / 2) = ((α / 2 : ℝ) : ℂ) * (t : ℂ) by push_cast; ring,
      show ((β : ℂ) * (t : ℂ) / 2) = ((β / 2 : ℝ) : ℂ) * (t : ℂ) by push_cast; ring,
      mul_cpow_ofReal_nonneg (by positivity : 0 ≤ α / 2) ht.le,
      mul_cpow_ofReal_nonneg (by positivity : 0 ≤ β / 2) ht.le]
    have h4 : (α / 2) * (β / 2) = α * β / 4 := by ring
    have ht2 : t * t = t ^ 2 := by ring
    rw [← mul_assoc, mul_right_comm (((α / 2 : ℝ) : ℂ) ^ ν),
      mul_assoc (((α / 2 : ℝ) : ℂ) ^ ν * ((β / 2 : ℝ) : ℂ) ^ ν),
      ← mul_cpow_ofReal_nonneg (by positivity : 0 ≤ α / 2) (by positivity : 0 ≤ β / 2),
      ← mul_cpow_ofReal_nonneg ht.le ht.le,
      ← Complex.ofReal_mul (α / 2) (β / 2), ← Complex.ofReal_mul t t, h4, ht2]
  rw [besselJ_def]
  dsimp only
  rw [show ((α : ℂ) * (t : ℂ) / 2) ^ ν * regularizedHGFun 0 {ν + 1} (-((α : ℂ) * (t : ℂ) / 2) ^ 2) *
      (((β : ℂ) * (t : ℂ) / 2) ^ ν * regularizedHGFun 0 {ν + 1} (-((β : ℂ) * (t : ℂ) / 2) ^ 2)) =
    (((α : ℂ) * (t : ℂ) / 2) ^ ν * ((β : ℂ) * (t : ℂ) / 2) ^ ν) *
      (regularizedHGFun 0 {ν + 1} (-((α : ℂ) * (t : ℂ) / 2) ^ 2) *
       regularizedHGFun 0 {ν + 1} (-((β : ℂ) * (t : ℂ) / 2) ^ 2)) by ring,
    hpref]
  refine (hcauchy.mul_left (((α * β / 4 : ℝ) : ℂ) ^ ν * ((t ^ 2 : ℝ) : ℂ) ^ ν)).congr_fun fun m ↦ ?_
  have ht2_ne : ((t ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sq_pos_of_pos ht).ne'
  rw [cpow_add _ _ ht2_ne, cpow_natCast]
  have hsum_eq :
      (∑ j ∈ Finset.range (m + 1),
        regularizedHGFunCoeff 0 {ν + 1} j * (-((α : ℂ) * (t : ℂ) / 2) ^ 2) ^ j *
          (regularizedHGFunCoeff 0 {ν + 1} (m - j) * (-((β : ℂ) * (t : ℂ) / 2) ^ 2) ^ (m - j))) =
      (-1 : ℂ) ^ m * ((t ^ 2 : ℝ) : ℂ) ^ m *
        (∑ j ∈ Finset.range (m + 1),
          (((α / 2) ^ 2 : ℝ) : ℂ) ^ j * (((β / 2) ^ 2 : ℝ) : ℂ) ^ (m - j) /
            ((j.factorial : ℂ) * ((m - j).factorial : ℂ) *
              Gamma (ν + j + 1) * Gamma (ν + ((m - j : ℕ) : ℂ) + 1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [regularizedHGFunCoeff_zero_singleton, regularizedHGFunCoeff_zero_singleton]
    have ha_pow : (-((α : ℂ) * (t : ℂ) / 2) ^ 2) ^ j =
        (-1 : ℂ) ^ j * (((α / 2) ^ 2 : ℝ) : ℂ) ^ j * ((t ^ 2 : ℝ) : ℂ) ^ j := by
      rw [show -((α : ℂ) * (t : ℂ) / 2) ^ 2 =
        (-1 : ℂ) * (((α / 2) ^ 2 : ℝ) : ℂ) * ((t ^ 2 : ℝ) : ℂ) by push_cast; ring,
        mul_pow, mul_pow]
    have hb_pow : (-((β : ℂ) * (t : ℂ) / 2) ^ 2) ^ (m - j) =
        (-1 : ℂ) ^ (m - j) * (((β / 2) ^ 2 : ℝ) : ℂ) ^ (m - j) * ((t ^ 2 : ℝ) : ℂ) ^ (m - j) := by
      rw [show -((β : ℂ) * (t : ℂ) / 2) ^ 2 =
        (-1 : ℂ) * (((β / 2) ^ 2 : ℝ) : ℂ) * ((t ^ 2 : ℝ) : ℂ) by push_cast; ring,
        mul_pow, mul_pow]
    have hsign : (-1 : ℂ) ^ j * (-1 : ℂ) ^ (m - j) = (-1 : ℂ) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hjm]
    have htpow : ((t ^ 2 : ℝ) : ℂ) ^ j * ((t ^ 2 : ℝ) : ℂ) ^ (m - j) = ((t ^ 2 : ℝ) : ℂ) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hjm]
    have hg1 : ν + 1 + (j : ℂ) = ν + j + 1 := by ring
    have hg2 : ν + 1 + ((m - j : ℕ) : ℂ) = ν + ((m - j : ℕ) : ℂ) + 1 := by ring
    rw [ha_pow, hb_pow, hg1, hg2]
    calc
      ((j.factorial : ℂ) * Gamma (ν + j + 1))⁻¹ *
            ((-1 : ℂ) ^ j * (((α / 2) ^ 2 : ℝ) : ℂ) ^ j * ((t ^ 2 : ℝ) : ℂ) ^ j) *
          ((((m - j).factorial : ℂ) * Gamma (ν + ((m - j : ℕ) : ℂ) + 1))⁻¹ *
            ((-1 : ℂ) ^ (m - j) * (((β / 2) ^ 2 : ℝ) : ℂ) ^ (m - j) *
              ((t ^ 2 : ℝ) : ℂ) ^ (m - j)))
        = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ (m - j)) *
            (((t ^ 2 : ℝ) : ℂ) ^ j * ((t ^ 2 : ℝ) : ℂ) ^ (m - j)) *
            ((((α / 2) ^ 2 : ℝ) : ℂ) ^ j * (((β / 2) ^ 2 : ℝ) : ℂ) ^ (m - j) /
              ((j.factorial : ℂ) * ((m - j).factorial : ℂ) *
                Gamma (ν + j + 1) * Gamma (ν + ((m - j : ℕ) : ℂ) + 1))) := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
      _ = (-1 : ℂ) ^ m * ((t ^ 2 : ℝ) : ℂ) ^ m *
            ((((α / 2) ^ 2 : ℝ) : ℂ) ^ j * (((β / 2) ^ 2 : ℝ) : ℂ) ^ (m - j) /
              ((j.factorial : ℂ) * ((m - j).factorial : ℂ) *
                Gamma (ν + j + 1) * Gamma (ν + ((m - j : ℕ) : ℂ) + 1))) := by rw [hsign, htpow]
  rw [hsum_eq]
  ring

private lemma weberCoeff_mul_Gamma_eq {ν : ℂ} (hν : ∀ k : ℕ, ν + 1 + k ≠ 0)
    (A B : ℂ) (m : ℕ) :
    Gamma (ν + m + 1) *
      (∑ j ∈ Finset.range (m + 1),
        A ^ j * B ^ (m - j) /
          ((j.factorial : ℂ) * ((m - j).factorial : ℂ) *
            Gamma (ν + j + 1) * Gamma (ν + (m - j) + 1))) =
      ∑ k ∈ Finset.range (m / 2 + 1),
        (A + B) ^ (m - 2 * k) * (A * B) ^ k /
          (((m - 2 * k).factorial : ℂ) * (k.factorial : ℂ) * Gamma (ν + k + 1)) := by
  have hG0 : Gamma (ν + 1) ≠ 0 :=
    Gamma_ne_zero fun k hk ↦ hν k (by linear_combination hk)
  have hGm : Gamma (ν + m + 1) = (ascPochhammer ℂ m).eval (ν + 1) * Gamma (ν + 1) := by
    rw [show ν + (m : ℂ) + 1 = (ν + 1) + m by ring]
    exact Gamma_add_nat_eq_ascPochhammer hν m
  rw [hGm, Finset.mul_sum]
  have hterm :
      (∑ j ∈ Finset.range (m + 1),
        (ascPochhammer ℂ m).eval (ν + 1) * Gamma (ν + 1) *
          (A ^ j * B ^ (m - j) /
            ((j.factorial : ℂ) * ((m - j).factorial : ℂ) *
              Gamma (ν + j + 1) * Gamma (ν + (m - j) + 1)))) =
      ∑ j ∈ Finset.range (m + 1),
        ∑ k ∈ Finset.range (m / 2 + 1),
          if k ≤ j ∧ j + k ≤ m then
            A ^ j * B ^ (m - j) /
              ((k.factorial : ℂ) * ((j - k).factorial : ℂ) *
                ((m - j - k).factorial : ℂ) * Gamma (ν + k + 1))
          else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hGj : Gamma (ν + j + 1) = (ascPochhammer ℂ j).eval (ν + 1) * Gamma (ν + 1) := by
      rw [show ν + (j : ℂ) + 1 = (ν + 1) + j by ring]
      exact Gamma_add_nat_eq_ascPochhammer hν j
    have hGmj : Gamma (ν + (m - j) + 1) =
        (ascPochhammer ℂ (m - j)).eval (ν + 1) * Gamma (ν + 1) := by
      rw [← Nat.cast_sub hjm, show ν + ((m - j : ℕ) : ℂ) + 1 = (ν + 1) + ((m - j : ℕ) : ℂ) by ring]
      exact Gamma_add_nat_eq_ascPochhammer hν (m - j)
    have hpoch_split : (ascPochhammer ℂ m).eval (ν + 1) =
        (ascPochhammer ℂ j).eval (ν + 1) * (ascPochhammer ℂ (m - j)).eval ((ν + 1) + j) := by
      have hm_eq : j + (m - j) = m := Nat.add_sub_of_le hjm
      rw [← hm_eq, Complex.ascPochhammer_add_nat, Polynomial.eval_mul, Polynomial.eval_comp]
      simp [hm_eq]
    have hcv := chu_vandermonde_ascPochhammer j hν (m - j)
    have hpj : (ascPochhammer ℂ j).eval (ν + 1) ≠ 0 := ascPochhammer_eval_ne_zero hν j
    have hpmj : (ascPochhammer ℂ (m - j)).eval (ν + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero hν (m - j)
    have hratio :
        (ascPochhammer ℂ m).eval (ν + 1) * Gamma (ν + 1) /
          (Gamma (ν + j + 1) * Gamma (ν + (m - j) + 1)) =
        (∑ k ∈ Finset.range (j + 1),
          (j.choose k : ℂ) * ((m - j).choose k : ℂ) * (k.factorial : ℂ) /
            (ascPochhammer ℂ k).eval (ν + 1)) / Gamma (ν + 1) := by
      rw [hGj, hGmj, hpoch_split, hcv]
      field_simp [hG0, hpj, hpmj]
    have hLHS_rewrite :
        (ascPochhammer ℂ m).eval (ν + 1) * Gamma (ν + 1) *
          (A ^ j * B ^ (m - j) /
            ((j.factorial : ℂ) * ((m - j).factorial : ℂ) *
              Gamma (ν + j + 1) * Gamma (ν + (m - j) + 1))) =
        (A ^ j * B ^ (m - j) / ((j.factorial : ℂ) * ((m - j).factorial : ℂ) * Gamma (ν + 1))) *
          ∑ k ∈ Finset.range (j + 1),
            (j.choose k : ℂ) * ((m - j).choose k : ℂ) * (k.factorial : ℂ) /
              (ascPochhammer ℂ k).eval (ν + 1) := by
      calc
        (ascPochhammer ℂ m).eval (ν + 1) * Gamma (ν + 1) *
            (A ^ j * B ^ (m - j) /
              ((j.factorial : ℂ) * ((m - j).factorial : ℂ) *
                Gamma (ν + j + 1) * Gamma (ν + (m - j) + 1)))
          = (A ^ j * B ^ (m - j) / ((j.factorial : ℂ) * ((m - j).factorial : ℂ))) *
              ((ascPochhammer ℂ m).eval (ν + 1) * Gamma (ν + 1) /
                (Gamma (ν + j + 1) * Gamma (ν + (m - j) + 1))) := by ring
        _ = (A ^ j * B ^ (m - j) / ((j.factorial : ℂ) * ((m - j).factorial : ℂ) * Gamma (ν + 1))) *
              ∑ k ∈ Finset.range (j + 1),
                (j.choose k : ℂ) * ((m - j).choose k : ℂ) * (k.factorial : ℂ) /
                  (ascPochhammer ℂ k).eval (ν + 1) := by rw [hratio]; ring
    rw [hLHS_rewrite, Finset.mul_sum]
    let g : ℕ → ℂ := fun k ↦
      (A ^ j * B ^ (m - j) / ((j.factorial : ℂ) * ((m - j).factorial : ℂ) * Gamma (ν + 1))) *
        ((j.choose k : ℂ) * ((m - j).choose k : ℂ) * (k.factorial : ℂ) /
          (ascPochhammer ℂ k).eval (ν + 1))
    have hsum1 : (∑ k ∈ Finset.range (j + 1), g k) = ∑ k ∈ Finset.range (m + 1), g k := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
      have hch0 : j.choose k = 0 :=
        Nat.choose_eq_zero_of_lt (by simp [Finset.mem_range] at hk; omega)
      simp [g, hch0]
    have hsum2 :
        (∑ k ∈ Finset.range (m / 2 + 1), if k ≤ j ∧ j + k ≤ m then g k else 0) =
          ∑ k ∈ Finset.range (m + 1), g k := by
      rw [← Finset.sum_filter]
      refine Finset.sum_subset ?_ fun k hk1 hk2 ↦ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        omega
      · simp only [Finset.mem_range] at hk1
        simp only [Finset.mem_filter, Finset.mem_range, not_and] at hk2
        by_cases hkj : k ≤ j
        · by_cases hk_half : k < m / 2 + 1
          · have hnot : ¬(j + k ≤ m) := hk2 hk_half hkj
            push Not at hnot
            have hch0 : (m - j).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [g, hch0]
          · have hch0 : (m - j).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [g, hch0]
        · have hch0 : j.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [g, hch0]
    rw [hsum1, ← hsum2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · obtain ⟨hkj, hjk⟩ := hk
      have hkmj : k ≤ m - j := by omega
      have hGk : Gamma (ν + k + 1) = (ascPochhammer ℂ k).eval (ν + 1) * Gamma (ν + 1) := by
        rw [show ν + (k : ℂ) + 1 = (ν + 1) + k by ring]
        exact Gamma_add_nat_eq_ascPochhammer hν k
      have hch1 : (j.choose k : ℂ) * (k.factorial : ℂ) * ((j - k).factorial : ℂ) =
          (j.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkj
      have hch2 : ((m - j).choose k : ℂ) * (k.factorial : ℂ) * ((m - j - k).factorial : ℂ) =
          ((m - j).factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkmj
      have hpk : (ascPochhammer ℂ k).eval (ν + 1) ≠ 0 := ascPochhammer_eval_ne_zero hν k
      have hfac3 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hch1_ne : (j.choose k : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hkj).ne'
      have hch2_ne : ((m - j).choose k : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hkmj).ne'
      dsimp only [g]
      rw [hGk, ← hch1, ← hch2]
      field_simp [hG0, hpk, hfac3, hch1_ne, hch2_ne]
    · rfl
  rw [hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm2 : 2 * k ≤ m := by
    have := Finset.mem_range.mp hk
    omega
  have hinner :
      (∑ j ∈ Finset.range (m + 1),
        if k ≤ j ∧ j + k ≤ m then
          A ^ j * B ^ (m - j) /
            ((k.factorial : ℂ) * ((j - k).factorial : ℂ) *
              ((m - j - k).factorial : ℂ) * Gamma (ν + k + 1))
        else 0) =
      ((A * B) ^ k / ((k.factorial : ℂ) * ((m - 2 * k).factorial : ℂ) * Gamma (ν + k + 1))) *
        ∑ l ∈ Finset.range (m - 2 * k + 1),
          A ^ l * B ^ ((m - 2 * k) - l) * ((m - 2 * k).choose l : ℂ) := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j - k) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_filter] at hj₁ hj₂
      omega
    · intro l hl
      simp only [Finset.mem_range] at hl
      refine ⟨l + k, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro j hj
      simp only [Finset.mem_filter] at hj
      obtain ⟨_, hkj, hjk⟩ := hj
      have hj_eq : (j - k) + k = j := Nat.sub_add_cancel hkj
      have hmj_eq : (m - 2 * k) - (j - k) + k = m - j := by omega
      have hpowA : A ^ j = A ^ (j - k) * A ^ k := by
        rw [← pow_add, hj_eq]
      have hpowB : B ^ (m - j) = B ^ ((m - 2 * k) - (j - k)) * B ^ k := by
        rw [← pow_add, hmj_eq]
      have hch : (((m - 2 * k).choose (j - k) : ℂ) * ((j - k).factorial : ℂ) *
          ((m - j - k).factorial : ℂ)) = ((m - 2 * k).factorial : ℂ) := by
        have hsub : m - 2 * k - (j - k) = m - j - k := by omega
        rw [← hsub]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : j - k ≤ m - 2 * k)
      have hch_ne : ((m - 2 * k).choose (j - k) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : j - k ≤ m - 2 * k)).ne'
      rw [hpowA, hpowB, mul_pow, ← hch]
      field_simp [hch_ne]
  rw [hinner, ← add_pow A B (m - 2 * k)]
  ring

private lemma norm_ascPochhammer_ge {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    (min 1 s.re) ^ n * (n.factorial : ℝ) ≤ ‖(ascPochhammer ℂ n).eval s‖ := by
  let r₀ : ℝ := min 1 s.re
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one hs
  have hr₀_le_one : r₀ ≤ 1 := min_le_left 1 s.re
  have hr₀_le_re : r₀ ≤ s.re := min_le_right 1 s.re
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hstep : r₀ * ((n : ℝ) + 1) ≤ ‖s + (n : ℂ)‖ := by
      have hre : s.re + (n : ℝ) ≤ ‖s + (n : ℂ)‖ := by
        simpa using Complex.re_le_norm (s + (n : ℂ))
      have hmul_le : r₀ * (n : ℝ) ≤ 1 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hr₀_le_one (Nat.cast_nonneg n)
      linarith
    calc
      r₀ ^ (n + 1) * (((n : ℝ) + 1) * (n.factorial : ℝ))
        = (r₀ ^ n * (n.factorial : ℝ)) * (r₀ * ((n : ℝ) + 1)) := by ring
      _ ≤ ‖(ascPochhammer ℂ n).eval s‖ * ‖s + (n : ℂ)‖ :=
          mul_le_mul ih hstep (by positivity) (norm_nonneg _)

private lemma norm_Gamma_add_nat_ge {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖Gamma s‖ * (min 1 s.re) ^ n * (n.factorial : ℝ) ≤ ‖Gamma (s + n)‖ := by
  have hs_ne : ∀ k : ℕ, s + k ≠ 0 := by
    intro k hk
    have hre : (s + (k : ℂ)).re = 0 := congrArg Complex.re hk
    simp only [add_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Gamma_add_nat_eq_ascPochhammer hs_ne n, norm_mul, mul_comm ‖(ascPochhammer ℂ n).eval s‖]
  calc
    ‖Gamma s‖ * (min 1 s.re) ^ n * (n.factorial : ℝ)
      = ‖Gamma s‖ * ((min 1 s.re) ^ n * (n.factorial : ℝ)) := by ring
    _ ≤ ‖Gamma s‖ * ‖(ascPochhammer ℂ n).eval s‖ :=
        mul_le_mul_of_nonneg_left (norm_ascPochhammer_ge hs n) (norm_nonneg _)

private lemma ofReal_div_cpow_of_re_pos {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.re) (ν : ℂ) :
    ((a : ℂ) / w) ^ ν = (a : ℂ) ^ ν / w ^ ν := by
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, zero_re] at hw; exact lt_irrefl 0 hw
  have hlog : Complex.log ((a : ℂ) / w) = Complex.log (a : ℂ) - Complex.log w := by
    have hexp : Complex.exp (Complex.log (a : ℂ) - Complex.log w) = (a : ℂ) / w := by
      rw [Complex.exp_sub, Complex.exp_log ha0, Complex.exp_log hw0]
    have habs : |w.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
    rw [abs_lt] at habs
    have him : (Complex.log (a : ℂ) - Complex.log w).im = -w.arg := by
      simp [Complex.log_im, Complex.arg_ofReal_of_nonneg ha.le]
    rw [← hexp, Complex.log_exp]
    · rw [him]; linarith [Real.pi_pos]
    · rw [him]; linarith [Real.pi_pos]
  rw [cpow_def_of_ne_zero (div_ne_zero ha0 hw0), cpow_def_of_ne_zero ha0,
    cpow_def_of_ne_zero hw0, hlog, sub_mul, Complex.exp_sub]

private lemma integrableOn_Ioi_mul_rpow_sq_mul_exp_neg_mul_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t * (t ^ 2) ^ (a - 1) * Real.exp (-b * t ^ 2)) (Ioi 0) := by
  have hG : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (a - 1)) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent ha
  have hcomp : IntegrableOn (fun u : ℝ ↦ Real.exp (-(b * u)) * (b * u) ^ (a - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (f := fun v : ℝ ↦ Real.exp (-v) * v ^ (a - 1)) (c := 0) hb).mpr (by simpa using hG)
  have hbase : IntegrableOn (fun u : ℝ ↦ Real.exp (-b * u) * u ^ (a - 1)) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hcomp.const_mul (b ^ (-(a - 1))))
      (fun u hu ↦ ?_) measurableSet_Ioi
    rw [mem_Ioi] at hu
    rw [Real.mul_rpow hb.le hu.le, neg_mul]
    have hbr : b ^ (-(a - 1)) * b ^ (a - 1) = 1 := by
      rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
    linear_combination Real.exp (-(b * u)) * u ^ (a - 1) * hbr
  rw [← sq_image_Ioi_zero] at hbase
  have hpull := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    sq_hasDerivWithinAt_Ioi sq_injOn_Ioi
    (fun u : ℝ ↦ Real.exp (-b * u) * u ^ (a - 1))).mp hbase
  refine IntegrableOn.congr_fun (hpull.const_mul (2 : ℝ)⁻¹) (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < 2 * t := by linarith [mem_Ioi.mp ht]
  rw [abs_of_pos ht0, smul_eq_mul]
  ring

private lemma weber_summable_integral_norm {ν p : ℂ} (hν : -1 < ν.re)
    (hp : 0 < (p ^ 2).re) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Summable fun m : ℕ ↦
      ∫ t in Ioi (0 : ℝ),
        ‖((-1 : ℂ) ^ m * ((α * β / 4 : ℝ) : ℂ) ^ ν *
            (∑ j ∈ Finset.range (m + 1),
              (((α / 2) ^ 2 : ℝ) : ℂ) ^ j * (((β / 2) ^ 2 : ℝ) : ℂ) ^ (m - j) /
                ((j.factorial : ℂ) * ((m - j).factorial : ℂ) *
                  Gamma (ν + j + 1) * Gamma (ν + ((m - j : ℕ) : ℂ) + 1))) *
            ((t ^ 2 : ℝ) : ℂ) ^ (ν + m)) *
          ((t : ℂ) * exp (-p ^ 2 * ((t ^ 2 : ℝ) : ℂ)))‖ := by
  let c : ℕ → ℂ := fun m ↦
    (-1 : ℂ) ^ m * ((α * β / 4 : ℝ) : ℂ) ^ ν *
      (∑ j ∈ Finset.range (m + 1),
        (((α / 2) ^ 2 : ℝ) : ℂ) ^ j * (((β / 2) ^ 2 : ℝ) : ℂ) ^ (m - j) /
          ((j.factorial : ℂ) * ((m - j).factorial : ℂ) *
            Gamma (ν + j + 1) * Gamma (ν + ((m - j : ℕ) : ℂ) + 1)))
  let r₀ : ℝ := min 1 (ν + 1).re
  have hr₀_pos : 0 < r₀ := by
    refine lt_min zero_lt_one ?_
    simp only [add_re, one_re]
    linarith
  have hG1_ne : Gamma (ν + 1) ≠ 0 := by
    refine Gamma_ne_zero fun k hk ↦ ?_
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hG1_pos : 0 < ‖Gamma (ν + 1)‖ := norm_pos_iff.mpr hG1_ne
  let C : ℝ := 4 * (((α / 2) ^ 2 + (β / 2) ^ 2) / r₀)
  have hC_nonneg : 0 ≤ C := by positivity
  have hc_bound : ∀ m : ℕ,
      ‖c m‖ ≤ ((α * β / 4) ^ ν.re / ‖Gamma (ν + 1)‖ ^ 2) * (C ^ m / (m.factorial : ℝ) ^ 2) := by
    intro m
    dsimp only [c]
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have hsum_le :
        ‖∑ j ∈ Finset.range (m + 1),
          (((α / 2) ^ 2 : ℝ) : ℂ) ^ j * (((β / 2) ^ 2 : ℝ) : ℂ) ^ (m - j) /
            ((j.factorial : ℂ) * ((m - j).factorial : ℂ) *
              Gamma (ν + j + 1) * Gamma (ν + ((m - j : ℕ) : ℂ) + 1))‖ ≤
        (1 / ‖Gamma (ν + 1)‖ ^ 2) * (C ^ m / (m.factorial : ℝ) ^ 2) := by
      calc
        ‖∑ j ∈ Finset.range (m + 1), _‖
          ≤ ∑ j ∈ Finset.range (m + 1),
              ‖(((α / 2) ^ 2 : ℝ) : ℂ) ^ j * (((β / 2) ^ 2 : ℝ) : ℂ) ^ (m - j) /
                ((j.factorial : ℂ) * ((m - j).factorial : ℂ) *
                  Gamma (ν + j + 1) * Gamma (ν + ((m - j : ℕ) : ℂ) + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (m + 1),
              ((1 / ‖Gamma (ν + 1)‖ ^ 2) * (4 ^ m / (m.factorial : ℝ) ^ 2)) *
                ((m.choose j : ℝ) *
                  (((α / 2) ^ 2 / r₀) ^ j * ((β / 2) ^ 2 / r₀) ^ (m - j))) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp only [norm_div, norm_mul, norm_pow,
              Complex.norm_of_nonneg (by positivity : 0 ≤ (α / 2) ^ 2),
              Complex.norm_of_nonneg (by positivity : 0 ≤ (β / 2) ^ 2),
              Complex.norm_natCast]
            have hGj : ‖Gamma (ν + 1)‖ * r₀ ^ j * (j.factorial : ℝ) ≤ ‖Gamma (ν + j + 1)‖ := by
              rw [show ν + (j : ℂ) + 1 = (ν + 1) + (j : ℂ) by ring]
              exact norm_Gamma_add_nat_ge (by simp; linarith) j
            have hGmj : ‖Gamma (ν + 1)‖ * r₀ ^ (m - j) * ((m - j).factorial : ℝ) ≤
                ‖Gamma (ν + ((m - j : ℕ) : ℂ) + 1)‖ := by
              rw [show ν + ((m - j : ℕ) : ℂ) + 1 = (ν + 1) + ((m - j : ℕ) : ℂ) by ring]
              exact norm_Gamma_add_nat_ge (by simp; linarith) (m - j)
            have hden_ge :
                (‖Gamma (ν + 1)‖ ^ 2 * r₀ ^ m) * ((j.factorial : ℝ) * ((m - j).factorial : ℝ)) ^ 2 ≤
                  (j.factorial : ℝ) * ((m - j).factorial : ℝ) *
                    ‖Gamma (ν + j + 1)‖ * ‖Gamma (ν + ((m - j : ℕ) : ℂ) + 1)‖ := by
              have hr_pow : r₀ ^ j * r₀ ^ (m - j) = r₀ ^ m := by
                rw [← pow_add, Nat.add_sub_of_le hjm]
              calc
                (‖Gamma (ν + 1)‖ ^ 2 * r₀ ^ m) *
                    ((j.factorial : ℝ) * ((m - j).factorial : ℝ)) ^ 2
                  = (j.factorial : ℝ) * ((m - j).factorial : ℝ) *
                      (‖Gamma (ν + 1)‖ * r₀ ^ j * (j.factorial : ℝ)) *
                      (‖Gamma (ν + 1)‖ * r₀ ^ (m - j) * ((m - j).factorial : ℝ)) := by
                    rw [← hr_pow]; ring
                _ ≤ (j.factorial : ℝ) * ((m - j).factorial : ℝ) *
                      ‖Gamma (ν + j + 1)‖ * ‖Gamma (ν + ((m - j : ℕ) : ℂ) + 1)‖ := by
                    gcongr
            have hch_eq : (m.choose j : ℝ) * ((j.factorial : ℝ) * ((m - j).factorial : ℝ)) =
                (m.factorial : ℝ) := by
              have := Nat.choose_mul_factorial_mul_factorial hjm
              exact_mod_cast
                (by linarith : m.choose j * (j.factorial * (m - j).factorial) = m.factorial)
            have hch_sq : (m.choose j : ℝ) ^ 2 ≤ 4 ^ m * (m.choose j : ℝ) := by
              have hle2 : (m.choose j : ℝ) ≤ (2 : ℝ) ^ m := by
                exact_mod_cast Nat.choose_le_two_pow m j
              have hge1 : (1 : ℝ) ≤ (m.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjm
              have hsq : (m.choose j : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := by
                calc
                  (m.choose j : ℝ) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 := by gcongr
                  _ = ((2 : ℝ) ^ 2) ^ m := by rw [← pow_mul, pow_mul']
                  _ = (4 : ℝ) ^ m := by norm_num
              nlinarith
            have hnum_nonneg : 0 ≤ ((α / 2) ^ 2) ^ j * ((β / 2) ^ 2) ^ (m - j) := by positivity
            have hden_pos : 0 < (‖Gamma (ν + 1)‖ ^ 2 * r₀ ^ m) *
                ((j.factorial : ℝ) * ((m - j).factorial : ℝ)) ^ 2 := by positivity
            have hf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
            have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
            have hmj_ne : ((m - j).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
            calc
              ((α / 2) ^ 2) ^ j * ((β / 2) ^ 2) ^ (m - j) /
                  ((j.factorial : ℝ) * ((m - j).factorial : ℝ) *
                    ‖Gamma (ν + j + 1)‖ * ‖Gamma (ν + ((m - j : ℕ) : ℂ) + 1)‖)
                ≤ ((α / 2) ^ 2) ^ j * ((β / 2) ^ 2) ^ (m - j) /
                    ((‖Gamma (ν + 1)‖ ^ 2 * r₀ ^ m) *
                      ((j.factorial : ℝ) * ((m - j).factorial : ℝ)) ^ 2) :=
                  div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_ge
              _ = ((1 / ‖Gamma (ν + 1)‖ ^ 2) * ((m.choose j : ℝ) ^ 2 / (m.factorial : ℝ) ^ 2)) *
                    (((α / 2) ^ 2 / r₀) ^ j * ((β / 2) ^ 2 / r₀) ^ (m - j)) := by
                  have hr_pow : r₀ ^ j * r₀ ^ (m - j) = r₀ ^ m := by
                    rw [← pow_add, Nat.add_sub_of_le hjm]
                  have hpow_div : ((α / 2) ^ 2 / r₀) ^ j * ((β / 2) ^ 2 / r₀) ^ (m - j) =
                      (((α / 2) ^ 2) ^ j * ((β / 2) ^ 2) ^ (m - j)) / (r₀ ^ j * r₀ ^ (m - j)) := by
                    rw [← div_mul_div_comm, ← div_pow, ← div_pow]
                  rw [hpow_div, ← hr_pow, ← hch_eq]
                  generalize ((α / 2) ^ 2) ^ j * ((β / 2) ^ 2) ^ (m - j) = A
                  have hch_ne : (m.choose j : ℝ) ≠ 0 :=
                    Nat.cast_ne_zero.mpr (Nat.choose_pos hjm).ne'
                  field_simp [hG1_pos.ne', hr₀_pos.ne', hf_ne, hj_ne, hmj_ne]
              _ ≤ ((1 / ‖Gamma (ν + 1)‖ ^ 2) * (4 ^ m / (m.factorial : ℝ) ^ 2)) *
                    ((m.choose j : ℝ) *
                      (((α / 2) ^ 2 / r₀) ^ j * ((β / 2) ^ 2 / r₀) ^ (m - j))) := by
                  have hrhs_eq :
                      ((1 / ‖Gamma (ν + 1)‖ ^ 2) * (4 ^ m / (m.factorial : ℝ) ^ 2)) *
                        ((m.choose j : ℝ) *
                          (((α / 2) ^ 2 / r₀) ^ j * ((β / 2) ^ 2 / r₀) ^ (m - j))) =
                      ((1 / ‖Gamma (ν + 1)‖ ^ 2) *
                          ((4 ^ m * (m.choose j : ℝ)) / (m.factorial : ℝ) ^ 2)) *
                        (((α / 2) ^ 2 / r₀) ^ j * ((β / 2) ^ 2 / r₀) ^ (m - j)) := by ring
                  rw [hrhs_eq]
                  gcongr
        _ = (1 / ‖Gamma (ν + 1)‖ ^ 2) * (C ^ m / (m.factorial : ℝ) ^ 2) := by
            rw [← Finset.mul_sum]
            have hbin :
                (∑ j ∈ Finset.range (m + 1),
                  (m.choose j : ℝ) *
                    (((α / 2) ^ 2 / r₀) ^ j * ((β / 2) ^ 2 / r₀) ^ (m - j))) =
                (((α / 2) ^ 2 + (β / 2) ^ 2) / r₀) ^ m := by
              rw [show ((α / 2) ^ 2 + (β / 2) ^ 2) / r₀ =
                (α / 2) ^ 2 / r₀ + (β / 2) ^ 2 / r₀ by ring, add_pow]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
            rw [hbin, show C = 4 * (((α / 2) ^ 2 + (β / 2) ^ 2) / r₀) from rfl, mul_pow]
            ring
    calc
      ((α * β / 4) ^ ν.re) * ‖∑ j ∈ Finset.range (m + 1), _‖
        ≤ ((α * β / 4) ^ ν.re) * ((1 / ‖Gamma (ν + 1)‖ ^ 2) * (C ^ m / (m.factorial : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((α * β / 4) ^ ν.re / ‖Gamma (ν + 1)‖ ^ 2) * (C ^ m / (m.factorial : ℝ) ^ 2) := by ring
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (max 2 (ν.re + 2))
  have hk₀_two : (2 : ℝ) ≤ k₀ := le_trans (le_max_left 2 _) hk₀
  have hk₀_nu : ν.re + 2 ≤ k₀ := le_trans (le_max_right 2 _) hk₀
  let M₀ : ℝ :=
    ((α * β / 4) ^ ν.re / ‖Gamma (ν + 1)‖ ^ 2) *
      (2⁻¹ * r₀⁻¹ / (p ^ 2).re ^ (ν.re + 1)) * ((k₀ + 1 : ℝ) ^ k₀)
  refine Summable.of_nonneg_of_le
    (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun m ↦ ?_)
    ((Real.summable_pow_div_factorial (C * (2 : ℝ) ^ k₀ / (p ^ 2).re)).mul_left M₀)
  have hint_norm :
      (∫ t in Ioi (0 : ℝ),
        ‖c m * ((t ^ 2 : ℝ) : ℂ) ^ (ν + m) * ((t : ℂ) * exp (-p ^ 2 * ((t ^ 2 : ℝ) : ℂ)))‖) =
      ‖c m‖ * (2⁻¹ * (Real.Gamma (ν.re + m + 1) / (p ^ 2).re ^ (ν.re + m + 1))) := by
    have hcongr :
        EqOn
          (fun t : ℝ ↦
            ‖c m * ((t ^ 2 : ℝ) : ℂ) ^ (ν + m) * ((t : ℂ) * exp (-p ^ 2 * ((t ^ 2 : ℝ) : ℂ)))‖)
          (fun t : ℝ ↦
            ‖c m‖ * (t * (t ^ 2) ^ ((ν.re + m + 1) - 1) * Real.exp (-(p ^ 2).re * t ^ 2)))
          (Ioi 0) := by
      intro t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (sq_pos_of_pos ht0),
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, Complex.norm_exp,
        add_re, natCast_re, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero,
        sub_zero, add_sub_cancel_right]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    congr 1
    have hre_int := congrArg Complex.re
      (integral_Ioi_mul_rpow_sq_mul_cexp_neg_mul_sq
        (a := ν.re + m + 1) (by linarith [Nat.cast_nonneg (α := ℝ) m])
        (c := ((p ^ 2).re : ℂ)) (by simp [hp]))
    have hL :
        (∫ t in Ioi (0 : ℝ), (t : ℂ) * (((t ^ 2 : ℝ) ^ ((ν.re + m + 1) - 1) : ℝ) : ℂ) *
          exp (-((p ^ 2).re : ℂ) * ((t ^ 2 : ℝ) : ℂ))).re =
        ∫ t in Ioi (0 : ℝ),
          t * (t ^ 2) ^ ((ν.re + m + 1) - 1) * Real.exp (-(p ^ 2).re * t ^ 2) := by
      have hint_c : IntegrableOn
          (fun t : ℝ ↦ (t : ℂ) * (((t ^ 2 : ℝ) ^ ((ν.re + m + 1) - 1) : ℝ) : ℂ) *
            exp (-((p ^ 2).re : ℂ) * ((t ^ 2 : ℝ) : ℂ))) (Ioi 0) := by
        have hint_r := integrableOn_Ioi_mul_rpow_sq_mul_exp_neg_mul_sq
          (a := ν.re + m + 1) (by linarith [Nat.cast_nonneg (α := ℝ) m]) hp
        refine hint_r.mono' (by fun_prop) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
        have ht0 : 0 < t := mem_Ioi.mp ht
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
          abs_of_pos ht0, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg t) _),
          neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        ring_nf
        exact le_rfl
      rw [← RCLike.re_to_complex, ← integral_re hint_c]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.exp_re, neg_mul, Complex.neg_re, Complex.neg_im,
        Complex.mul_im]
      simp
    have hR : ((2 : ℂ)⁻¹ * (Gamma ((ν.re + m + 1 : ℝ) : ℂ) / ((p ^ 2).re : ℂ) ^
        ((ν.re + m + 1 : ℝ) : ℂ))).re =
        2⁻¹ * (Real.Gamma (ν.re + m + 1) / (p ^ 2).re ^ (ν.re + m + 1)) := by
      rw [Complex.Gamma_ofReal, ← ofReal_cpow hp.le, ← ofReal_div,
        show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, ← ofReal_mul, ofReal_re]
    rw [hL, hR] at hre_int
    exact hre_int
  rw [hint_norm]
  have hgam_le : Real.Gamma (ν.re + m + 1) ≤ r₀⁻¹ * ((m + k₀).factorial : ℝ) := by
    have hx_pos : 0 < ν.re + m + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hx_ge_r0 : r₀ ≤ ν.re + m + 1 := by
      have : r₀ ≤ (ν + 1).re := min_le_right 1 (ν + 1).re
      simp only [add_re, one_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hx2_pos : 0 < ν.re + m + 2 := by linarith
    have hx2_ge2 : (2 : ℝ) ≤ ν.re + m + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hy_le : ν.re + m + 3 ≤ ((m + k₀ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hstep1 : Real.Gamma (ν.re + m + 1) ≤ r₀⁻¹ * Real.Gamma (ν.re + m + 2) := by
      have hrec : Real.Gamma (ν.re + m + 2) = (ν.re + m + 1) * Real.Gamma (ν.re + m + 1) := by
        rw [show ν.re + m + 2 = (ν.re + m + 1) + 1 by ring, Real.Gamma_add_one hx_pos.ne']
      have hg_nonneg : 0 ≤ Real.Gamma (ν.re + m + 1) := (Real.Gamma_pos_of_pos hx_pos).le
      calc
        Real.Gamma (ν.re + m + 1) = r₀⁻¹ * (r₀ * Real.Gamma (ν.re + m + 1)) := by
          field_simp [hr₀_pos.ne']
        _ ≤ r₀⁻¹ * ((ν.re + m + 1) * Real.Gamma (ν.re + m + 1)) := by gcongr
        _ = r₀⁻¹ * Real.Gamma (ν.re + m + 2) := by rw [hrec]
    have hstep2 : Real.Gamma (ν.re + m + 2) ≤ Real.Gamma (ν.re + m + 3) := by
      have hrec : Real.Gamma (ν.re + m + 3) = (ν.re + m + 2) * Real.Gamma (ν.re + m + 2) := by
        rw [show ν.re + m + 3 = (ν.re + m + 2) + 1 by ring, Real.Gamma_add_one hx2_pos.ne']
      have hg_nonneg : 0 ≤ Real.Gamma (ν.re + m + 2) := (Real.Gamma_pos_of_pos hx2_pos).le
      have hx2_ge1 : (1 : ℝ) ≤ ν.re + m + 2 := by linarith
      nlinarith
    have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn hx2_ge2
      (le_trans hx2_ge2 hy_le) hy_le
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial] at hmono
    exact hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans hmono) (inv_nonneg.mpr hr₀_pos.le))
  have hfac_prod : ∀ k : ℕ, ((m + k).factorial : ℝ) / (m.factorial : ℝ) =
      ∏ j ∈ Finset.range k, ((m + j + 1 : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero => simp [Nat.factorial_ne_zero m]
    | succ k ih =>
      have hstep : ((m + (k + 1)).factorial : ℝ) =
          ((m + k + 1 : ℕ) : ℝ) * ((m + k).factorial : ℝ) := by
        have : m + (k + 1) = (m + k) + 1 := by omega
        rw [this, Nat.factorial_succ, Nat.cast_mul]
      rw [hstep, mul_div_assoc, ih, Finset.prod_range_succ]
      ring
  have hfac_le :
      ((m + k₀).factorial : ℝ) / (m.factorial : ℝ) ≤
        (k₀ + 1 : ℝ) ^ k₀ * ((2 : ℝ) ^ k₀) ^ m := by
    rw [hfac_prod k₀]
    have hterm_le : ∀ j ∈ Finset.range k₀,
        ((m + j + 1 : ℕ) : ℝ) ≤ ((k₀ + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m) := by
      intro j hj
      have hj_lt : j < k₀ := Finset.mem_range.mp hj
      have hm_le : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
      have hnat : m + j + 1 ≤ (k₀ + 1) * 2 ^ m := by
        calc
          m + j + 1 ≤ (k₀ + 1) * (m + 1) := by nlinarith
          _ ≤ (k₀ + 1) * 2 ^ m := Nat.mul_le_mul_left (k₀ + 1) hm_le
      exact_mod_cast hnat
    calc
      ∏ j ∈ Finset.range k₀, ((m + j + 1 : ℕ) : ℝ)
        ≤ ∏ _j ∈ Finset.range k₀, (((k₀ + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m)) := by
          gcongr with j hj
          exact hterm_le j hj
      _ = (((k₀ + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m)) ^ k₀ := by simp
      _ = (k₀ + 1 : ℝ) ^ k₀ * ((2 : ℝ) ^ k₀) ^ m := by
          push_cast
          rw [mul_pow, ← pow_mul, mul_comm m k₀, pow_mul]
  have hp_pow : (p ^ 2).re ^ (ν.re + m + 1) =
      (p ^ 2).re ^ (ν.re + 1) * ((p ^ 2).re) ^ m := by
    rw [show ν.re + m + 1 = (ν.re + 1) + (m : ℝ) by ring,
      Real.rpow_add hp, Real.rpow_natCast]
  have h1 :
      ‖c m‖ * (2⁻¹ * (Real.Gamma (ν.re + m + 1) / (p ^ 2).re ^ (ν.re + m + 1))) ≤
      (((α * β / 4) ^ ν.re / ‖Gamma (ν + 1)‖ ^ 2) * (C ^ m / (m.factorial : ℝ) ^ 2)) *
        (2⁻¹ * (r₀⁻¹ * ((m + k₀).factorial : ℝ) / (p ^ 2).re ^ (ν.re + m + 1))) := by
    have hgam_div :
        2⁻¹ * (Real.Gamma (ν.re + m + 1) / (p ^ 2).re ^ (ν.re + m + 1)) ≤
        2⁻¹ * (r₀⁻¹ * ((m + k₀).factorial : ℝ) / (p ^ 2).re ^ (ν.re + m + 1)) := by
      gcongr
    exact mul_le_mul (hc_bound m) hgam_div
      (by have := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m] :
        0 < ν.re + m + 1); positivity)
      (by positivity)
  have h2 :
      (((α * β / 4) ^ ν.re / ‖Gamma (ν + 1)‖ ^ 2) * (C ^ m / (m.factorial : ℝ) ^ 2)) *
        (2⁻¹ * (r₀⁻¹ * ((m + k₀).factorial : ℝ) / (p ^ 2).re ^ (ν.re + m + 1))) =
      (((α * β / 4) ^ ν.re / ‖Gamma (ν + 1)‖ ^ 2) * (2⁻¹ * r₀⁻¹ / (p ^ 2).re ^ (ν.re + 1))) *
        (((m + k₀).factorial : ℝ) / (m.factorial : ℝ)) *
        (C ^ m / ((p ^ 2).re ^ m * (m.factorial : ℝ))) := by
    rw [hp_pow]
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hp_ne : (p ^ 2).re ^ m ≠ 0 := pow_ne_zero m hp.ne'
    have hp1_ne : (p ^ 2).re ^ (ν.re + 1) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    field_simp [hm_ne, hp_ne, hp1_ne]
  have h3 :
      (((α * β / 4) ^ ν.re / ‖Gamma (ν + 1)‖ ^ 2) * (2⁻¹ * r₀⁻¹ / (p ^ 2).re ^ (ν.re + 1))) *
        (((m + k₀).factorial : ℝ) / (m.factorial : ℝ)) *
        (C ^ m / ((p ^ 2).re ^ m * (m.factorial : ℝ))) ≤
      M₀ * ((C * (2 : ℝ) ^ k₀ / (p ^ 2).re) ^ m / (m.factorial : ℝ)) := by
    have hstep := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hfac_le
        (by positivity : 0 ≤ C ^ m / ((p ^ 2).re ^ m * (m.factorial : ℝ))))
      (by positivity : 0 ≤ ((α * β / 4) ^ ν.re / ‖Gamma (ν + 1)‖ ^ 2) *
        (2⁻¹ * r₀⁻¹ / (p ^ 2).re ^ (ν.re + 1)))
    rw [← mul_assoc] at hstep
    refine hstep.trans_eq ?_
    dsimp only [M₀, C]
    simp only [div_pow, mul_pow]
    ring
  exact h1.trans (h2.le.trans h3)

private lemma weber_term_algebra {ν p : ℂ} (hν_ne : ∀ k : ℕ, ν + 1 + k ≠ 0)
    (hp : 0 < (p ^ 2).re) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ) :
    ((-1 : ℂ) ^ m * ((α * β / 4 : ℝ) : ℂ) ^ ν *
      (∑ j ∈ Finset.range (m + 1),
        (((α / 2) ^ 2 : ℝ) : ℂ) ^ j * (((β / 2) ^ 2 : ℝ) : ℂ) ^ (m - j) /
          ((j.factorial : ℂ) * ((m - j).factorial : ℂ) *
            Gamma (ν + j + 1) * Gamma (ν + (m - j) + 1)))) *
    ((2 : ℂ)⁻¹ * (Gamma (ν + m + 1) / (p ^ 2) ^ (ν + m + 1))) =
    (2 * p ^ 2)⁻¹ *
      ∑ k ∈ Finset.range (m / 2 + 1),
        ((-(((α ^ 2 + β ^ 2 : ℝ) : ℂ) / (4 * p ^ 2))) ^ (m - 2 * k) /
            ((m - 2 * k).factorial : ℂ)) *
          ((((α * β : ℝ) : ℂ) / (2 * p ^ 2) / 2) ^ (2 * (k : ℂ) + ν) /
            ((k.factorial : ℂ) * Gamma (k + ν + 1))) := by
  have hp2_ne : p ^ 2 ≠ 0 := by
    intro h0; rw [h0, zero_re] at hp; exact lt_irrefl 0 hp
  have hAB_sum : (((α / 2) ^ 2 : ℝ) : ℂ) + (((β / 2) ^ 2 : ℝ) : ℂ) =
      (((α ^ 2 + β ^ 2 : ℝ) : ℂ) / 4) := by push_cast; ring
  have hAB_mul : (((α / 2) ^ 2 : ℝ) : ℂ) * (((β / 2) ^ 2 : ℝ) : ℂ) =
      (((α * β / 4 : ℝ) : ℂ) ^ 2) := by push_cast; ring
  have hcw := weberCoeff_mul_Gamma_eq hν_ne (((α / 2) ^ 2 : ℝ) : ℂ) (((β / 2) ^ 2 : ℝ) : ℂ) m
  have hcm_eq :
      ((-1 : ℂ) ^ m * ((α * β / 4 : ℝ) : ℂ) ^ ν *
        (∑ j ∈ Finset.range (m + 1),
          (((α / 2) ^ 2 : ℝ) : ℂ) ^ j * (((β / 2) ^ 2 : ℝ) : ℂ) ^ (m - j) /
            ((j.factorial : ℂ) * ((m - j).factorial : ℂ) *
              Gamma (ν + j + 1) * Gamma (ν + (m - j) + 1)))) *
      ((2 : ℂ)⁻¹ * (Gamma (ν + m + 1) / (p ^ 2) ^ (ν + m + 1))) =
      (2 : ℂ)⁻¹ * (-1 : ℂ) ^ m * ((α * β / 4 : ℝ) : ℂ) ^ ν / (p ^ 2) ^ (ν + m + 1) *
        (Gamma (ν + m + 1) *
          (∑ j ∈ Finset.range (m + 1),
            (((α / 2) ^ 2 : ℝ) : ℂ) ^ j * (((β / 2) ^ 2 : ℝ) : ℂ) ^ (m - j) /
              ((j.factorial : ℂ) * ((m - j).factorial : ℂ) *
                Gamma (ν + j + 1) * Gamma (ν + (m - j) + 1)))) := by ring
  rw [hcm_eq, hcw, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm2 : 2 * k ≤ m := by
    have := Finset.mem_range.mp hk
    omega
  have hsign : (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m - 2 * k) := by
    have hm_eq : (m - 2 * k) + 2 * k = m := Nat.sub_add_cancel hkm2
    calc
      (-1 : ℂ) ^ m = (-1 : ℂ) ^ ((m - 2 * k) + 2 * k) := by rw [hm_eq]
      _ = (-1 : ℂ) ^ (m - 2 * k) * ((-1 : ℂ) ^ 2) ^ k := by rw [pow_add, pow_mul]
      _ = (-1 : ℂ) ^ (m - 2 * k) := by simp
  have hp_split : (p ^ 2) ^ (ν + m + 1) =
      (p ^ 2) * (p ^ 2) ^ (m - 2 * k) * (p ^ 2) ^ (2 * (k : ℂ) + ν) := by
    have hm_eq : (m : ℂ) = ((m - 2 * k : ℕ) : ℂ) + 2 * (k : ℂ) := by
      have hnat : m = (m - 2 * k) + 2 * k := (Nat.sub_add_cancel hkm2).symm
      exact_mod_cast hnat
    rw [show ν + (m : ℂ) + 1 = 1 + ((m - 2 * k : ℕ) : ℂ) + (2 * (k : ℂ) + ν) by
      rw [hm_eq]; ring,
      cpow_add _ _ hp2_ne, cpow_add _ _ hp2_ne, cpow_one, cpow_natCast]
  have hbase_split :
      ((α * β / 4 : ℝ) : ℂ) ^ ν * ((((α / 2) ^ 2 : ℝ) : ℂ) * (((β / 2) ^ 2 : ℝ) : ℂ)) ^ k =
      ((α * β / 4 : ℝ) : ℂ) ^ (2 * (k : ℂ) + ν) := by
    have hab_ne : ((α * β / 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : α * β / 4 ≠ 0)
    rw [hAB_mul, ← pow_mul, mul_comm 2 k,
      show 2 * (k : ℂ) + ν = ν + ((k * 2 : ℕ) : ℂ) by push_cast; ring,
      cpow_add _ _ hab_ne, cpow_natCast]
  have hdiv_arg : (((α * β : ℝ) : ℂ) / (2 * p ^ 2) / 2) =
      ((α * β / 4 : ℝ) : ℂ) / (p ^ 2) := by
    push_cast; ring
  have hdiv_pow :
      (((α * β / 4 : ℝ) : ℂ) / (p ^ 2)) ^ (2 * (k : ℂ) + ν) =
      ((α * β / 4 : ℝ) : ℂ) ^ (2 * (k : ℂ) + ν) / (p ^ 2) ^ (2 * (k : ℂ) + ν) :=
    ofReal_div_cpow_of_re_pos (by positivity) hp (2 * (k : ℂ) + ν)
  rw [hsign, hp_split, hAB_sum, hdiv_arg, hdiv_pow, ← hbase_split,
    show ν + (k : ℂ) + 1 = (k : ℂ) + ν + 1 by ring,
    show (-(((α ^ 2 + β ^ 2 : ℝ) : ℂ) / (4 * p ^ 2))) ^ (m - 2 * k) =
      (-1 : ℂ) ^ (m - 2 * k) * (((α ^ 2 + β ^ 2 : ℝ) : ℂ) / 4) ^ (m - 2 * k) /
        (p ^ 2) ^ (m - 2 * k) by
      rw [show -(((α ^ 2 + β ^ 2 : ℝ) : ℂ) / (4 * p ^ 2)) =
        (-1 : ℂ) * (((α ^ 2 + β ^ 2 : ℝ) : ℂ) / 4) / (p ^ 2) by ring,
        div_pow, mul_pow]]
  have hp_pow1 : (p ^ 2) ^ (m - 2 * k) ≠ 0 := pow_ne_zero _ hp2_ne
  have hp_pow2 : (p ^ 2) ^ (2 * (k : ℂ) + ν) ≠ 0 := by
    rw [cpow_def_of_ne_zero hp2_ne]
    exact exp_ne_zero _
  have hfac1 : ((m - 2 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hGk_ne : Gamma ((k : ℂ) + ν + 1) ≠ 0 :=
    Gamma_ne_zero fun j hj ↦ hν_ne (k + j) (by push_cast; linear_combination hj)
  field_simp [hp2_ne, hp_pow1, hp_pow2, hfac1, hfac2, hGk_ne]

private lemma weber_double_sum (ν X Y : ℂ) (hY : Y ≠ 0) :
    (∑' m : ℕ,
      ∑ k ∈ Finset.range (m / 2 + 1),
        (X ^ (m - 2 * k) / ((m - 2 * k).factorial : ℂ)) *
          ((Y / 2) ^ (2 * (k : ℂ) + ν) / ((k.factorial : ℂ) * Gamma (k + ν + 1)))) =
    exp X * besselI ν Y := by
  let f : ℕ → ℂ := fun r ↦ X ^ r / (r.factorial : ℂ)
  let g : ℕ → ℂ := fun k ↦ (Y / 2) ^ (2 * (k : ℂ) + ν) / ((k.factorial : ℂ) * Gamma (k + ν + 1))
  let gEven : ℕ → ℂ := fun s ↦ if Even s then g (s / 2) else 0
  have hf : HasSum f (exp X) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp X
  have hg : HasSum g (besselI ν Y) := hasSum_besselI ν Y
  have hinj2 : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by
    dsimp only at h
    omega
  have hgEven : HasSum gEven (besselI ν Y) := by
    rw [← hinj2.hasSum_iff (f := gEven) fun s hs ↦ ?_]
    · refine hg.congr_fun fun k ↦ ?_
      simp [gEven]
    · have hnot : ¬ Even s := by
        rintro ⟨k, rfl⟩
        exact hs ⟨k, two_mul k⟩
      simp [gEven, hnot]
  have hf_norm : Summable fun r : ℕ ↦ ‖f r‖ := by
    refine (Real.summable_pow_div_factorial ‖X‖).congr fun r ↦ ?_
    dsimp only [f]
    rw [norm_div, norm_pow, Complex.norm_natCast]
  have hg_norm : Summable fun k : ℕ ↦ ‖g k‖ := by
    have hreg := (hasSum_regularizedHGFun (a := 0) (b := {ν + 1}) (by simp)
      ((Y / 2) ^ 2)).summable.norm
    refine (hreg.mul_left ‖(Y / 2) ^ ν‖).congr fun k ↦ ?_
    dsimp only [g]
    have hY2 : Y / 2 ≠ 0 := div_ne_zero hY two_ne_zero
    have hpow : (Y / 2) ^ ν * ((Y / 2) ^ 2) ^ k = (Y / 2) ^ (2 * (k : ℂ) + ν) := by
      rw [← pow_mul, mul_comm 2 k,
        show 2 * (k : ℂ) + ν = ν + ((k * 2 : ℕ) : ℂ) by push_cast; ring,
        cpow_add _ _ hY2, cpow_natCast]
    rw [regularizedHGFunCoeff_zero_singleton, norm_div, norm_mul, norm_pow, norm_inv,
      ← norm_pow ((Y / 2) ^ 2) k,
      mul_comm (‖(k.factorial : ℂ) * Gamma (ν + 1 + k)‖⁻¹),
      ← mul_assoc, ← norm_mul, hpow,
      show ν + 1 + (k : ℂ) = (k : ℂ) + ν + 1 by ring, div_eq_mul_inv, div_eq_mul_inv]
  have hgEven_norm : Summable fun s : ℕ ↦ ‖gEven s‖ := by
    rw [← hinj2.summable_iff (f := fun s ↦ ‖gEven s‖) fun s hs ↦ ?_]
    · refine hg_norm.congr fun k ↦ ?_
      simp [gEven]
    · have hnot : ¬ Even s := by
        rintro ⟨k, rfl⟩
        exact hs ⟨k, two_mul k⟩
      simp [gEven, hnot]
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hgEven_norm
  have hcongr_fn :
      (fun m : ℕ ↦
        ∑ k ∈ Finset.range (m / 2 + 1),
          (X ^ (m - 2 * k) / ((m - 2 * k).factorial : ℂ)) *
            ((Y / 2) ^ (2 * (k : ℂ) + ν) / ((k.factorial : ℂ) * Gamma (k + ν + 1)))) =
      fun m : ℕ ↦ ∑ s ∈ Finset.range (m + 1), f s * gEven (m - s) := by
    ext m
    have hcomm :
        (∑ s ∈ Finset.range (m + 1), f s * gEven (m - s)) =
        ∑ s ∈ Finset.range (m + 1), gEven s * f (m - s) := by
      rw [← Finset.sum_range_reflect (fun s ↦ f s * gEven (m - s)) (m + 1)]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsub : m + 1 - 1 - s = m - s := by omega
      rw [hsub, Nat.sub_sub_self hsm, mul_comm]
    rw [hcomm]
    simp only [gEven, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hbij :
        (∑ k ∈ Finset.range (m / 2 + 1),
          (X ^ (m - 2 * k) / ((m - 2 * k).factorial : ℂ)) *
            ((Y / 2) ^ (2 * (k : ℂ) + ν) / ((k.factorial : ℂ) * Gamma (k + ν + 1)))) =
        ∑ s ∈ (Finset.range (m + 1)).filter Even, g (s / 2) * f (m - s) := by
      refine Finset.sum_bij (fun k _ ↦ 2 * k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range] at hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), even_two_mul k⟩
      · intro k₁ _ k₂ _ h
        omega
      · intro s hs
        obtain ⟨hs_lt, k, rfl⟩ := Finset.mem_filter.mp hs
        simp only [Finset.mem_range] at hs_lt
        exact ⟨k, Finset.mem_range.mpr (by omega), two_mul k⟩
      · intro k _
        rw [Nat.mul_div_cancel_left _ two_pos]
        dsimp only [g, f]
        ring
    exact hbij
  rw [hcongr_fn, hcauchy.tsum_eq, hf.tsum_eq, hgEven.tsum_eq]

private lemma integral_Ioi_cpow_mul_cexp_neg_mul {z c : ℂ} (hz : 0 < z.re) (hc : 0 < c.re) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (z - 1) * exp (-c * (u : ℂ)) = Gamma z / c ^ z := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℂ → ℝ → ℂ := fun w x ↦ (x : ℂ) ^ (z - 1) * exp (-w * (x : ℂ))
  let F : ℂ → ℂ := fun w ↦ ∫ x : ℝ, K w x ∂μ
  let G : ℂ → ℂ := fun w ↦ Gamma z / w ^ z
  have hU_open : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmeas_cpow : ∀ w : ℂ, AEStronglyMeasurable (K w) μ := by
    intro w
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x (hx : 0 < x) ↦
      Or.inl (by simpa using hx)).mul (by fun_prop)
  have hF_diff : DifferentiableOn ℂ F {w : ℂ | 0 < w.re} := by
    intro w₀ hw₀
    have hw₀_pos : 0 < w₀.re := hw₀
    let S : Set ℂ := {w : ℂ | w₀.re / 2 < w.re}
    have hS_open : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
    have hS_nhds : S ∈ 𝓝 w₀ := hS_open.mem_nhds (half_lt_self hw₀_pos)
    let bound : ℝ → ℝ := fun x ↦ x ^ ((z.re + 1) - 1) * Real.exp (-(w₀.re / 2 * x))
    have hbound_int : Integrable bound μ :=
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) (half_pos hw₀_pos)
    have hint₀ : Integrable (K w₀) μ := by
      refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hz hw₀_pos).mono' (hmeas_cpow w₀) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      dsimp only [K]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re,
        Complex.norm_exp]
      have hre : (-w₀ * (x : ℂ)).re = -(w₀.re * x) := by simp
      rw [hre]
    let F' : ℂ → ℝ → ℂ := fun w x ↦ -(x : ℂ) ^ z * exp (-w * (x : ℂ))
    have hmeas' : AEStronglyMeasurable (F' w₀) μ := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x (hx : 0 < x) ↦
        Or.inl (by simpa using hx)).neg.mul (by fun_prop)
    have hderiv_le : ∀ᵐ x ∂μ, ∀ w ∈ S, ‖F' w x‖ ≤ bound x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) w
        (hw : w₀.re / 2 < w.re)
      dsimp only [F', bound]
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp,
        add_sub_cancel_right]
      have hre : (-w * (x : ℂ)).re = -(w.re * x) := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
        (Real.rpow_pos_of_pos hx z.re).le
    have hderiv : ∀ᵐ x ∂μ, ∀ w ∈ S, HasDerivAt (fun y : ℂ ↦ K y x) (F' w x) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) w _
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      have hlin : HasDerivAt (fun y : ℂ ↦ -y * (x : ℂ)) (-(x : ℂ)) w :=
        (((hasDerivAt_id w).neg).mul_const (x : ℂ)).congr_deriv (by ring)
      refine (hlin.cexp.const_mul ((x : ℂ) ^ (z - 1))).congr_deriv ?_
      dsimp only [F']
      have hpow : (x : ℂ) ^ (z - 1) * (x : ℂ) = (x : ℂ) ^ z := by
        nth_rw 2 [← Complex.cpow_one (x : ℂ)]
        rw [← Complex.cpow_add _ _ hx_ne, sub_add_cancel]
      linear_combination -exp (-w * (x : ℂ)) * hpow
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K) (F' := F') hS_nhds
      (Eventually.of_forall hmeas_cpow) hint₀ hmeas' hderiv_le hbound_int
      hderiv).2.differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G {w : ℂ | 0 < w.re} := by
    intro w hw
    have hw_ne : w ≠ 0 := by rintro rfl; simp at hw
    have hcpow : DifferentiableAt ℂ (fun y : ℂ ↦ y ^ z) w :=
      differentiableAt_id.cpow_const (Or.inl hw)
    have hcpow_ne : w ^ z ≠ 0 := by
      rw [cpow_def_of_ne_zero hw_ne]
      exact exp_ne_zero _
    exact ((differentiableAt_const (Gamma z)).div hcpow hcpow_ne).differentiableWithinAt
  have hF_anal : AnalyticOnNhd ℂ F {w : ℂ | 0 < w.re} := hF_diff.analyticOnNhd hU_open
  have hG_anal : AnalyticOnNhd ℂ G {w : ℂ | 0 < w.re} := hG_diff.analyticOnNhd hU_open
  have hpre : IsPreconnected {w : ℂ | 0 < w.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h1_mem : (1 : ℂ) ∈ {w : ℂ | 0 < w.re} := by simp
  have hreal : ∀ r : ℝ, 0 < r → F r = G r := by
    intro r hr
    dsimp only [F, G, K, μ]
    have hint := Complex.integral_cpow_mul_exp_neg_mul_Ioi hz hr
    have hcongr : (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (z - 1) * exp (-(r : ℂ) * (x : ℂ))) =
        ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (z - 1) * exp (-((r : ℂ) * (t : ℂ))) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [neg_mul]
    rw [one_div, inv_cpow_eq_ite] at hint
    have harg : (r : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hr.le]
      exact Real.pi_ne_zero.symm
    simp only [harg, ↓reduceIte] at hint
    rw [hcongr, hint, div_eq_mul_inv, mul_comm]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
    have htend : Tendsto (fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
        (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp h1
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ← Complex.ofReal_one,
          Complex.ofReal_inj]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    exact htend.frequently (Frequently.of_forall fun n ↦ hreal _ (by positivity))
  exact hF_anal.eqOn_of_preconnected_of_frequently_eq hG_anal hpre h1_mem hfreq hc

private lemma integral_Ioi_mul_cpow_sq_mul_cexp_neg_mul_sq {z c : ℂ} (hz : 0 < z.re)
    (hc : 0 < c.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) * ((t ^ 2 : ℝ) : ℂ) ^ (z - 1) *
        exp (-c * ((t ^ 2 : ℝ) : ℂ)) =
      (2 : ℂ)⁻¹ * (Gamma z / c ^ z) := by
  have himg := sq_image_Ioi_zero
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    sq_hasDerivWithinAt_Ioi sq_injOn_Ioi
    (fun u : ℝ ↦ (u : ℂ) ^ (z - 1) * exp (-c * (u : ℂ)))
  rw [himg, integral_Ioi_cpow_mul_cexp_neg_mul hz hc] at hcov
  have hcongr :
      (∫ t in Ioi (0 : ℝ), |2 * t| • (((t ^ 2 : ℝ) : ℂ) ^ (z - 1) *
        exp (-c * ((t ^ 2 : ℝ) : ℂ)))) =
      (2 : ℂ) * ∫ t in Ioi (0 : ℝ), (t : ℂ) * ((t ^ 2 : ℝ) : ℂ) ^ (z - 1) *
        exp (-c * ((t ^ 2 : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < 2 * t := by linarith [mem_Ioi.mp ht]
    rw [abs_of_pos ht0, Complex.real_smul, ofReal_mul, ofReal_ofNat]
    ring
  rw [hcongr] at hcov
  exact (eq_inv_mul_iff_mul_eq₀ two_ne_zero).mpr hcov.symm

/-- **Weber's second exponential integral (complex parameters)**:
for `ν, p : ℂ` with `-1 < ν.re` and `0 < (p ^ 2).re`, and real `α, β > 0`,
`∫ t in Ioi 0, t * J_ν(α t) * J_ν(β t) * exp(-p^2 t^2) =
  (2 * p^2)⁻¹ * exp(-(α^2 + β^2) / (4 * p^2)) * I_ν(α * β / (2 * p^2))`. -/
theorem integral_mul_besselJ_mul_besselJ_cexp {ν p : ℂ} (hν : -1 < ν.re)
    (hp : 0 < (p ^ 2).re) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ t in Ioi (0 : ℝ),
      (t : ℂ) * besselJ ν ((α : ℂ) * (t : ℂ)) * besselJ ν ((β : ℂ) * (t : ℂ)) *
        exp (-p ^ 2 * ((t ^ 2 : ℝ) : ℂ)) =
      (2 * p ^ 2)⁻¹ * exp (-(((α ^ 2 + β ^ 2 : ℝ) : ℂ) / (4 * p ^ 2))) *
        besselI ν (((α * β : ℝ) : ℂ) / (2 * p ^ 2)) := by
  have hν_ne : ∀ k : ℕ, ν + 1 + k ≠ 0 := by
    intro k hk
    have hre : (ν + 1 + (k : ℂ)).re = 0 := by rw [hk]; rfl
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hp2_ne : p ^ 2 ≠ 0 := by
    intro h0; rw [h0, zero_re] at hp; exact lt_irrefl 0 hp
  let c : ℕ → ℂ := fun m ↦
    (-1 : ℂ) ^ m * ((α * β / 4 : ℝ) : ℂ) ^ ν *
      (∑ j ∈ Finset.range (m + 1),
        (((α / 2) ^ 2 : ℝ) : ℂ) ^ j * (((β / 2) ^ 2 : ℝ) : ℂ) ^ (m - j) /
          ((j.factorial : ℂ) * ((m - j).factorial : ℂ) *
            Gamma (ν + j + 1) * Gamma (ν + ((m - j : ℕ) : ℂ) + 1)))
  let F : ℕ → ℝ → ℂ := fun m t ↦
    c m * ((t ^ 2 : ℝ) : ℂ) ^ (ν + m) * ((t : ℂ) * exp (-p ^ 2 * ((t ^ 2 : ℝ) : ℂ)))
  have hpoint : ∀ t ∈ Ioi (0 : ℝ),
      (∑' m : ℕ, F m t) =
      (t : ℂ) * besselJ ν ((α : ℂ) * (t : ℂ)) * besselJ ν ((β : ℂ) * (t : ℂ)) *
        exp (-p ^ 2 * ((t ^ 2 : ℝ) : ℂ)) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hs : HasSum (fun m : ℕ ↦ F m t)
        ((t : ℂ) * exp (-p ^ 2 * ((t ^ 2 : ℝ) : ℂ)) *
          (besselJ ν ((α : ℂ) * (t : ℂ)) * besselJ ν ((β : ℂ) * (t : ℂ)))) := by
      refine ((hasSum_besselJ_mul_besselJ_series hν_ne hα hβ ht0).mul_left
        ((t : ℂ) * exp (-p ^ 2 * ((t ^ 2 : ℝ) : ℂ)))).congr_fun fun m ↦ ?_
      dsimp only [F, c]
      ring
    rw [hs.tsum_eq]
    ring
  have hF_int : ∀ m : ℕ, IntegrableOn (F m) (Ioi (0 : ℝ)) := by
    intro m
    have ha_pos : 0 < ν.re + m + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hint_r := integrableOn_Ioi_mul_rpow_sq_mul_exp_neg_mul_sq ha_pos hp
    refine (hint_r.const_mul ‖c m‖).mono' (by dsimp only [F]; fun_prop) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := mem_Ioi.mp ht
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht0
    dsimp only [F]
    simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht2, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht0, Complex.norm_exp, add_re, natCast_re, neg_mul, neg_re,
      mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, add_sub_cancel_right]
    ring_nf
    exact le_rfl
  rw [← setIntegral_congr_fun measurableSet_Ioi hpoint,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int
      (weber_summable_integral_norm hν hp hα hβ)]
  have hcongr_fn : (fun m : ℕ ↦ ∫ t in Ioi (0 : ℝ), F m t) =
      fun m : ℕ ↦
        (2 * p ^ 2)⁻¹ *
          ∑ k ∈ Finset.range (m / 2 + 1),
            ((-(((α ^ 2 + β ^ 2 : ℝ) : ℂ) / (4 * p ^ 2))) ^ (m - 2 * k) /
                ((m - 2 * k).factorial : ℂ)) *
              ((((α * β : ℝ) : ℂ) / (2 * p ^ 2) / 2) ^ (2 * (k : ℂ) + ν) /
                ((k.factorial : ℂ) * Gamma (k + ν + 1))) := by
    ext m
    have hcongr :
        EqOn (F m)
          (fun t : ℝ ↦ c m * ((t : ℂ) * ((t ^ 2 : ℝ) : ℂ) ^ ((ν + m + 1) - 1) *
            exp (-p ^ 2 * ((t ^ 2 : ℝ) : ℂ)))) (Ioi (0 : ℝ)) := by
      intro t _
      dsimp only [F]
      simp only [add_sub_cancel_right]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_mul_cpow_sq_mul_cexp_neg_mul_sq (z := ν + m + 1)
        (by simp; linarith [Nat.cast_nonneg (α := ℝ) m]) hp]
    have hc_eq : c m = (-1 : ℂ) ^ m * ((α * β / 4 : ℝ) : ℂ) ^ ν *
        (∑ j ∈ Finset.range (m + 1),
          (((α / 2) ^ 2 : ℝ) : ℂ) ^ j * (((β / 2) ^ 2 : ℝ) : ℂ) ^ (m - j) /
            ((j.factorial : ℂ) * ((m - j).factorial : ℂ) *
              Gamma (ν + j + 1) * Gamma (ν + (m - j) + 1))) := by
      dsimp only [c]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.cast_sub hjm]
    rw [hc_eq]
    exact weber_term_algebra hν_ne hp hα hβ m
  have hY_ne : (((α * β : ℝ) : ℂ) / (2 * p ^ 2)) ≠ 0 := by
    have hnum : ((α * β : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : α * β ≠ 0)
    exact div_ne_zero hnum (mul_ne_zero two_ne_zero hp2_ne)
  rw [hcongr_fn, tsum_mul_left,
    weber_double_sum ν (-(((α ^ 2 + β ^ 2 : ℝ) : ℂ) / (4 * p ^ 2)))
      (((α * β : ℝ) : ℂ) / (2 * p ^ 2)) hY_ne,
    ← mul_assoc]

end Complex

namespace Real

/-- **Weber's second exponential integral (real parameters)**:
for `ν : ℝ` with `-1 < ν`, `p : ℝ` with `p ≠ 0`, and `α, β > 0`,
`∫ t in Ioi 0, t * J_ν(α t) * J_ν(β t) * exp(-p^2 t^2) =
  (2 * p^2)⁻¹ * exp(-(α^2 + β^2) / (4 * p^2)) * I_ν(α * β / (2 * p^2))`. -/
theorem integral_mul_besselJ_mul_besselJ_exp {ν p α β : ℝ} (hν : -1 < ν)
    (hp : p ≠ 0) (hα : 0 < α) (hβ : 0 < β) :
    ∫ t in Ioi (0 : ℝ),
      t * besselJ ν (α * t) * besselJ ν (β * t) * exp (-p ^ 2 * t ^ 2) =
      (2 * p ^ 2)⁻¹ * exp (-(α ^ 2 + β ^ 2) / (4 * p ^ 2)) *
        besselI ν (α * β / (2 * p ^ 2)) := by
  have hp2 : 0 < ((p : ℂ) ^ 2).re := by
    have : ((p : ℂ) ^ 2) = ((p ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
    exact sq_pos_of_ne_zero hp
  have hcx := Complex.integral_mul_besselJ_mul_besselJ_cexp (ν := (ν : ℂ)) (p := (p : ℂ))
    (by simp [hν]) hp2 hα hβ
  have hre := congrArg Complex.re hcx
  have hcongr :
      EqOn
        (fun t : ℝ ↦
          (t : ℂ) * Complex.besselJ (ν : ℂ) ((α : ℂ) * (t : ℂ)) *
            Complex.besselJ (ν : ℂ) ((β : ℂ) * (t : ℂ)) *
            Complex.exp (-(p : ℂ) ^ 2 * ((t ^ 2 : ℝ) : ℂ)))
        (fun t : ℝ ↦
          RCLike.ofReal (t * besselJ ν (α * t) * besselJ ν (β * t) * exp (-p ^ 2 * t ^ 2)))
        (Ioi (0 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    dsimp only
    have hja : Complex.besselJ (ν : ℂ) ((α : ℂ) * (t : ℂ)) =
        ((besselJ ν (α * t) : ℝ) : ℂ) := by
      simpa [Complex.ofReal_mul] using (ofReal_besselJ_of_pos ν (mul_pos hα ht0)).symm
    have hjb : Complex.besselJ (ν : ℂ) ((β : ℂ) * (t : ℂ)) =
        ((besselJ ν (β * t) : ℝ) : ℂ) := by
      simpa [Complex.ofReal_mul] using (ofReal_besselJ_of_pos ν (mul_pos hβ ht0)).symm
    have hexp_eq : Complex.exp (-(p : ℂ) ^ 2 * ((t ^ 2 : ℝ) : ℂ)) =
        ((exp (-p ^ 2 * t ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hja, hjb, hexp_eq, RCLike.ofReal_eq_complex_ofReal]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr] at hre
  have hL :
      (∫ t in Ioi (0 : ℝ),
        (RCLike.ofReal (t * besselJ ν (α * t) * besselJ ν (β * t) * exp (-p ^ 2 * t ^ 2)) : ℂ)).re =
      ∫ t in Ioi (0 : ℝ),
        t * besselJ ν (α * t) * besselJ ν (β * t) * exp (-p ^ 2 * t ^ 2) := by
    rw [integral_ofReal]
    rfl
  have hR :
      ((2 * (p : ℂ) ^ 2)⁻¹ * Complex.exp (-(((α ^ 2 + β ^ 2 : ℝ) : ℂ) / (4 * (p : ℂ) ^ 2))) *
        Complex.besselI (ν : ℂ) (((α * β : ℝ) : ℂ) / (2 * (p : ℂ) ^ 2))).re =
      (2 * p ^ 2)⁻¹ * exp (-(α ^ 2 + β ^ 2) / (4 * p ^ 2)) *
        besselI ν (α * β / (2 * p ^ 2)) := by
    have hbi :
        Complex.besselI (ν : ℂ) (((α * β : ℝ) : ℂ) / (2 * (p : ℂ) ^ 2)) =
        (besselI ν (α * β / (2 * p ^ 2)) : ℂ) := by
      have harg : (((α * β : ℝ) : ℂ) / (2 * (p : ℂ) ^ 2)) =
          ((α * β / (2 * p ^ 2) : ℝ) : ℂ) := by push_cast; ring
      rw [harg, ofReal_besselI_of_pos ν (by positivity)]
    have hexp_eq :
        Complex.exp (-(((α ^ 2 + β ^ 2 : ℝ) : ℂ) / (4 * (p : ℂ) ^ 2))) =
        (exp (-(α ^ 2 + β ^ 2) / (4 * p ^ 2)) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hbi, hexp_eq]
    norm_cast
  rw [hL, hR] at hre
  exact hre

end Real


