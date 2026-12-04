module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Bateman Fractional Calculus for Classical Jacobi Polynomials

Develops the expansion of classical Jacobi polynomials `Polynomial.jacobiPoly` in powers of
`(X + 1) / 2`, Riemann–Liouville integrability and smoothness of left-weighted polynomials
`(t + 1) ^ β * p.eval t`, Bateman's left-sided Riemann–Liouville fractional integral and
arbitrary-order fractional derivative formulas on `(-1, ∞)`, and the fractional spectral
Jacobi–Legendre and Jacobi–`(1, 1)` derivative specializations for `(α, β) = (-μ, μ)`.

## Main declarations

* **Power expansion at `-1`**: `Polynomial.jacobiPoly_eq_sum_add_one`.
* **Integrability, smoothness, and finite-sum linearity**:
  `Polynomial.riemannLiouvilleIntegrable_one_add_rpow_mul_poly`,
  `Polynomial.contDiffAt_riemannLiouvilleIntegral_one_add_rpow_mul_poly`,
  `Polynomial.contDiffAt_riemannLiouvilleDerivOrder_one_add_rpow_mul_poly`,
  `Polynomial.contDiffAt_riemannLiouvilleDeriv_one_add_rpow_mul_poly`,
  `Polynomial.differentiableAt_riemannLiouvilleDeriv_one_add_rpow_mul_poly`,
  `Polynomial.riemannLiouvilleDerivOrder_sum_one_add_rpow_mul_poly`.
* **Bateman fractional integral and derivative formulas**:
  `Polynomial.bateman_riemannLiouvilleIntegral_jacobiPoly`,
  `Polynomial.bateman_riemannLiouvilleDerivOrder_jacobiPoly`.
* **Fractional spectral `(-μ, μ)` specializations and modal expansions**:
  `Polynomial.riemannLiouvilleDeriv_one_add_rpow_mul_jacobiPoly_neg_self`,
  `Polynomial.riemannLiouvilleDeriv_one_add_rpow_mul_jacobiPoly_neg_self_eq_legendre`,
  `Polynomial.riemannLiouvilleDerivOrder_two_one_add_rpow_mul_jacobiPoly_neg_self_zero`,
  `Polynomial.riemannLiouvilleDerivOrder_two_one_add_rpow_mul_jacobiPoly_neg_self_succ`,
  `Polynomial.riemannLiouvilleDerivOrder_two_one_add_rpow_mul_jacobiPoly_sub_eval_one`,
  `Polynomial.riemannLiouvilleDeriv_one_add_rpow_mul_sum_jacobiPoly_neg_self`,
  `Polynomial.riemannLiouvilleDerivOrder_two_one_add_rpow_mul_sum_jacobiPoly_sub_eval_one`.
* **Concrete witnesses**:
  `Polynomial.riemannLiouvilleDeriv_half_jacobiPoly_zero_at_zero`,
  `Polynomial.riemannLiouvilleDeriv_half_jacobiPoly_one_at_zero`,
  `Polynomial.riemannLiouvilleDerivOrder_three_halves_jacobiPoly_one_at_zero`.
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset MeasureTheory
open scoped ContDiff Nat Topology

namespace Polynomial

section Helpers

private lemma factorial_mul_choose_eq_ascPochhammer {K : Type*} [Field K] [CharZero K]
    (r : K) (n : ℕ) :
    (n ! : K) * Ring.choose (r + n - 1) n = (ascPochhammer K n).eval r := by
  have h1 : (n ! : K) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma gamma_add_nat_eq_ascPochhammer_mul_gamma {s : ℝ}
    (hs : ∀ k : ℕ, s ≠ -(k : ℝ)) (m : ℕ) :
    Real.Gamma (s + (m : ℝ)) = (ascPochhammer ℝ m).eval s * Real.Gamma s := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsm : s + (m : ℝ) ≠ 0 := fun h ↦ hs m (eq_neg_of_add_eq_zero_left h)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hsm, ih,
      ascPochhammer_succ_eval]
    ring

private lemma choose_mul_gamma_of_pos {s : ℝ} (hs : 0 < s) (m : ℕ) :
    Ring.choose (s + (m : ℝ) - 1) m * Real.Gamma s =
      Real.Gamma (s + (m : ℝ)) / (m ! : ℝ) := by
  have hs_ne : ∀ k : ℕ, s ≠ -(k : ℝ) :=
    fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 := factorial_mul_choose_eq_ascPochhammer s m
  have h2 := gamma_add_nat_eq_ascPochhammer_mul_gamma hs_ne m
  have hm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [← h1] at h2; field_simp [hm]; linarith

private lemma choose_mul_gamma_div_gamma {β δ : ℝ} {j n : ℕ} (hjn : j ≤ n)
    (hβ : -1 < β) (hβδ : 0 < β + 1 + δ) :
    Ring.choose (β + (n : ℝ)) (n - j) *
        (Real.Gamma (β + (j : ℝ) + 1) / Real.Gamma (β + (j : ℝ) + 1 + δ)) =
      (Real.Gamma ((n : ℝ) + β + 1) / Real.Gamma ((n : ℝ) + β + δ + 1)) *
        Ring.choose ((β + δ) + (n : ℝ)) (n - j) := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hs1 : 0 < β + (j : ℝ) + 1 := by linarith
  have hs2 : 0 < β + (j : ℝ) + 1 + δ := by linarith
  have h1 := choose_mul_gamma_of_pos hs1 (n - j)
  have h2 := choose_mul_gamma_of_pos hs2 (n - j)
  rw [Nat.cast_sub hjn] at h1 h2
  rw [show β + (j : ℝ) + 1 + ((n : ℝ) - (j : ℝ)) - 1 = β + (n : ℝ) by ring,
    show β + (j : ℝ) + 1 + ((n : ℝ) - (j : ℝ)) = (n : ℝ) + β + 1 by ring] at h1
  rw [show β + (j : ℝ) + 1 + δ + ((n : ℝ) - (j : ℝ)) - 1 = (β + δ) + (n : ℝ) by ring,
    show β + (j : ℝ) + 1 + δ + ((n : ℝ) - (j : ℝ)) = (n : ℝ) + β + δ + 1 by ring] at h2
  have hG2 : Real.Gamma (β + (j : ℝ) + 1 + δ) ≠ 0 := (Real.Gamma_pos_of_pos hs2).ne'
  have hGn : Real.Gamma ((n : ℝ) + β + δ + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  field_simp [hG2, hGn]
  have hmul : Ring.choose (β + (n : ℝ)) (n - j) * Real.Gamma (β + (j : ℝ) + 1) *
      Real.Gamma ((n : ℝ) + β + δ + 1) =
      Real.Gamma ((n : ℝ) + β + 1) *
        (Ring.choose ((β + δ) + (n : ℝ)) (n - j) * Real.Gamma (β + (j : ℝ) + 1 + δ)) := by
    rw [h1, h2]; ring
  linarith

private lemma riemannLiouvilleIntegrable_congr {α a x : ℝ} {f g : ℝ → ℝ}
    (h : Set.EqOn f g (Set.Ioo a x)) (hf : RiemannLiouvilleIntegrable α a f x) :
    RiemannLiouvilleIntegrable α a g x := by
  rw [riemannLiouvilleIntegrable_iff] at hf ⊢
  exact hf.congr_fun (fun t ht ↦ by simp [h ht]) measurableSet_Ioo

private lemma riemannLiouvilleIntegrable_and_integral_sum {ι : Type*} (s : Finset ι)
    {α a x : ℝ} {f : ι → ℝ → ℝ}
    (hint : ∀ i ∈ s, RiemannLiouvilleIntegrable α a (f i) x) :
    RiemannLiouvilleIntegrable α a (fun t ↦ ∑ i ∈ s, f i t) x ∧
      riemannLiouvilleIntegral α a (fun t ↦ ∑ i ∈ s, f i t) x =
        ∑ i ∈ s, riemannLiouvilleIntegral α a (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨riemannLiouvilleIntegrable_zero (E := ℝ) α a x,
      riemannLiouvilleIntegral_zero (E := ℝ) α a x⟩
  | insert i s hi ih =>
    have hi_int := hint i (Finset.mem_insert_self i s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)
    rw [show (fun t ↦ ∑ j ∈ insert i s, f j t) = f i + fun t ↦ ∑ j ∈ s, f j t from
      _root_.funext fun t ↦ by simp [Finset.sum_insert hi]]
    exact ⟨hi_int.add hs_int, by
      rw [riemannLiouvilleIntegral_add hi_int hs_int, hs_eq, Finset.sum_insert hi]⟩

private lemma one_add_rpow_mul_poly_eq_sum (β : ℝ) (p : ℝ[X]) {t : ℝ} (ht : -1 < t) :
    (t + 1) ^ β * p.eval t =
      ∑ j ∈ range ((p.comp (X - 1)).natDegree + 1),
        (p.comp (X - 1)).coeff j * (t - (-1)) ^ (β + (j : ℝ)) := by
  have ht1 : 0 < t + 1 := by linarith
  have heval : p.eval t = (p.comp (X - 1)).eval (t + 1) := by simp [eval_comp]
  rw [heval, eval_eq_sum_range, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sub_neg_eq_add, Real.rpow_add ht1, Real.rpow_natCast]; ring

private lemma riemannLiouvilleIntegral_one_add_rpow_mul_poly_eq {σ β x : ℝ}
    (hσ : 0 < σ) (hβ : -1 < β) (p : ℝ[X]) (hx : -1 < x) :
    riemannLiouvilleIntegral σ (-1) (fun t ↦ (t + 1) ^ β * p.eval t) x =
      ∑ j ∈ range ((p.comp (X - 1)).natDegree + 1),
        (p.comp (X - 1)).coeff j *
          (Real.Gamma (β + (j : ℝ) + 1) / Real.Gamma (σ + (β + (j : ℝ)) + 1)) *
          (x - (-1)) ^ (σ + (β + (j : ℝ))) := by
  rw [riemannLiouvilleIntegral_congr
    (g := fun t ↦ ∑ j ∈ range ((p.comp (X - 1)).natDegree + 1),
      (p.comp (X - 1)).coeff j * (t - (-1)) ^ (β + (j : ℝ)))
    fun t ht ↦ one_add_rpow_mul_poly_eq_sum β p ht.1]
  have hint : ∀ j ∈ range ((p.comp (X - 1)).natDegree + 1),
      RiemannLiouvilleIntegrable σ (-1)
        (fun t ↦ (p.comp (X - 1)).coeff j * (t - (-1)) ^ (β + (j : ℝ))) x := fun j _ ↦
    (riemannLiouvilleIntegrable_sub_rpow hσ (by linarith [Nat.cast_nonneg (α := ℝ) j])
      (-1) x).smul _
  rw [(riemannLiouvilleIntegrable_and_integral_sum _ hint).2]
  refine sum_congr rfl fun j _ ↦ ?_
  change riemannLiouvilleIntegral σ (-1)
    ((p.comp (X - 1)).coeff j • fun t : ℝ ↦ (t - (-1)) ^ (β + (j : ℝ))) x = _
  rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_sub_rpow hσ (by linarith [Nat.cast_nonneg (α := ℝ) j]) hx]; ring

end Helpers

/-! ### 1. Power Expansion of Jacobi Polynomials at `-1` -/

section PowerExpansion

/-- Expansion of `jacobiPoly K α β n` in powers of `(X + 1) / 2` over any characteristic-zero
field `K`. -/
theorem jacobiPoly_eq_sum_add_one (K : Type*) [Field K] [CharZero K] (α β : K) (n : ℕ) :
    jacobiPoly K α β n = ∑ j ∈ Finset.range (n + 1),
      C (Ring.choose (β + (n : K)) (n - j) * Ring.choose ((n : K) + α + β + (j : K)) j *
        (2 : K)⁻¹ ^ j * (-1 : K) ^ (n - j)) * (X + 1) ^ j := by
  have hcomp := jacobiPoly_comp_neg_X K β α n
  have hneg_sq : (C ((-1 : K) ^ n) * C ((-1 : K) ^ n) : K[X]) = 1 := by
    rw [← map_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, map_one]
  have hjac : jacobiPoly K α β n = C ((-1 : K) ^ n) * (jacobiPoly K β α n).comp (-X) := by
    rw [hcomp, ← mul_assoc, hneg_sq, one_mul]
  rw [hjac, jacobiPoly_eq_sum_sub_one K β α n, sum_comp, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hlin : (C (2 : K)⁻¹ * (X - 1)).comp (-X) = C (-(2 : K)⁻¹) * (X + 1) := by
    simp only [mul_comp, C_comp, sub_comp, X_comp, one_comp, map_neg]
    ring
  rw [mul_comp, C_comp, pow_comp, hlin, mul_pow, ← map_pow, neg_pow (2 : K)⁻¹ j,
    show (-1 : K) ^ j * (2 : K)⁻¹ ^ j = (2 : K)⁻¹ ^ j * (-1 : K) ^ j by ring]
  have hpow : (-1 : K) ^ n * (-1 : K) ^ j = (-1 : K) ^ (n - j) := by
    rw [← pow_add, show n + j = (n - j) + 2 * j by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      mul_one]
  have hC : C ((-1 : K) ^ n) *
      C (Ring.choose (β + (n : K)) (n - j) * Ring.choose ((n : K) + β + α + (j : K)) j) *
      C ((2 : K)⁻¹ ^ j * (-1 : K) ^ j) =
      C (Ring.choose (β + (n : K)) (n - j) * Ring.choose ((n : K) + α + β + (j : K)) j *
        (2 : K)⁻¹ ^ j * (-1 : K) ^ (n - j)) := by
    rw [← map_mul, ← map_mul]; congr 1
    rw [show (n : K) + β + α + (j : K) = (n : K) + α + β + (j : K) by ring, ← hpow]; ring
  rw [← mul_assoc, ← mul_assoc, hC]

end PowerExpansion

/-! ### 2. Integrability, Smoothness, and Linearity for Left-Weighted Polynomials -/

section RegularityAndLinearity

/-- For `0 < σ` and `-1 < β`, every left-weighted polynomial `t ↦ (t + 1) ^ β * p.eval t` is
Riemann–Liouville integrable of order `σ` anchored at `-1` at every `x : ℝ`. -/
theorem riemannLiouvilleIntegrable_one_add_rpow_mul_poly {σ β : ℝ}
    (hσ : 0 < σ) (hβ : -1 < β) (p : ℝ[X]) (x : ℝ) :
    RiemannLiouvilleIntegrable σ (-1) (fun t ↦ (t + 1) ^ β * p.eval t) x := by
  have heq : Set.EqOn
      (fun t ↦ ∑ j ∈ range ((p.comp (X - 1)).natDegree + 1),
        (p.comp (X - 1)).coeff j * (t - (-1)) ^ (β + (j : ℝ)))
      (fun t ↦ (t + 1) ^ β * p.eval t) (Set.Ioo (-1) x) :=
    fun t ht ↦ (one_add_rpow_mul_poly_eq_sum β p ht.1).symm
  refine riemannLiouvilleIntegrable_congr heq (riemannLiouvilleIntegrable_and_integral_sum _ ?_).1
  intro j _
  exact (riemannLiouvilleIntegrable_sub_rpow hσ (by linarith [Nat.cast_nonneg (α := ℝ) j])
    (-1) x).smul _

/-- Smoothness of the Riemann–Liouville fractional integral of `t ↦ (t + 1) ^ β * p.eval t`
anchored at `-1` at every `x > -1`. -/
theorem contDiffAt_riemannLiouvilleIntegral_one_add_rpow_mul_poly {m : WithTop ℕ∞}
    {σ β x : ℝ} (hσ : 0 < σ) (hβ : -1 < β) (p : ℝ[X]) (hx : -1 < x) :
    ContDiffAt ℝ m (riemannLiouvilleIntegral σ (-1) (fun t ↦ (t + 1) ^ β * p.eval t)) x := by
  have hev : riemannLiouvilleIntegral σ (-1) (fun t ↦ (t + 1) ^ β * p.eval t) =ᶠ[𝓝 x]
      fun y ↦ ∑ j ∈ range ((p.comp (X - 1)).natDegree + 1),
        (p.comp (X - 1)).coeff j *
          (Real.Gamma (β + (j : ℝ) + 1) / Real.Gamma (σ + (β + (j : ℝ)) + 1)) *
          (y - (-1)) ^ (σ + (β + (j : ℝ))) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact riemannLiouvilleIntegral_one_add_rpow_mul_poly_eq hσ hβ p (Set.mem_Ioi.mp hy)
  exact (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul
    (contDiffAt_sub_rpow (n := m) hx)).congr_of_eventuallyEq hev

/-- Smoothness of the arbitrary-order Riemann–Liouville fractional derivative of
`t ↦ (t + 1) ^ β * p.eval t` anchored at `-1` at every `x > -1`. -/
theorem contDiffAt_riemannLiouvilleDerivOrder_one_add_rpow_mul_poly {m : WithTop ℕ∞} {k : ℕ}
    {ν β x : ℝ} (hν : ν < (k : ℝ)) (hβ : -1 < β) (p : ℝ[X]) (hx : -1 < x) :
    ContDiffAt ℝ m
      (riemannLiouvilleDerivOrder k ν (-1) (fun t ↦ (t + 1) ^ β * p.eval t)) x := by
  have hσ : 0 < (k : ℝ) - ν := sub_pos.mpr hν
  let q := p.comp (X - 1)
  let c : ℕ → ℝ := fun j ↦ q.coeff j *
    (Real.Gamma (β + (j : ℝ) + 1) / Real.Gamma ((k : ℝ) - ν + (β + (j : ℝ)) + 1))
  have hev : riemannLiouvilleDerivOrder k ν (-1) (fun t ↦ (t + 1) ^ β * p.eval t) =ᶠ[𝓝 x]
      fun y ↦ ∑ j ∈ range (q.natDegree + 1),
        c j * ((∏ r ∈ range k, ((k : ℝ) - ν + (β + (j : ℝ)) - (r : ℝ))) *
          (y - (-1)) ^ ((k : ℝ) - ν + (β + (j : ℝ)) - (k : ℝ))) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hy' : -1 < y := Set.mem_Ioi.mp hy
    rw [riemannLiouvilleDerivOrder_def]
    have hev_y : riemannLiouvilleIntegral ((k : ℝ) - ν) (-1)
        (fun t ↦ (t + 1) ^ β * p.eval t) =ᶠ[𝓝 y]
        fun z ↦ ∑ j ∈ range (q.natDegree + 1),
          c j * (z - (-1)) ^ ((k : ℝ) - ν + (β + (j : ℝ))) := by
      filter_upwards [Ioi_mem_nhds hy'] with z hz
      exact riemannLiouvilleIntegral_one_add_rpow_mul_poly_eq hσ hβ p (Set.mem_Ioi.mp hz)
    rw [hev_y.iteratedDeriv_eq k, iteratedDeriv_fun_sum fun j _ ↦
      contDiffAt_const.mul (contDiffAt_sub_rpow (n := k) hy')]
    exact sum_congr rfl fun j _ ↦ by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_sub_rpow k _ hy']
  exact (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul
    (contDiffAt_const.mul (contDiffAt_sub_rpow (n := m) hx))).congr_of_eventuallyEq hev

/-- Smoothness of the first-order Riemann–Liouville fractional derivative of
`t ↦ (t + 1) ^ β * p.eval t` anchored at `-1` at every `x > -1`. -/
theorem contDiffAt_riemannLiouvilleDeriv_one_add_rpow_mul_poly {m : WithTop ℕ∞} {ν β x : ℝ}
    (hν : ν < 1) (hβ : -1 < β) (p : ℝ[X]) (hx : -1 < x) :
    ContDiffAt ℝ m (riemannLiouvilleDeriv ν (-1) (fun t ↦ (t + 1) ^ β * p.eval t)) x := by
  rw [show riemannLiouvilleDeriv ν (-1) (fun t ↦ (t + 1) ^ β * p.eval t) =
      riemannLiouvilleDerivOrder 1 ν (-1) (fun t ↦ (t + 1) ^ β * p.eval t) from
      _root_.funext fun y ↦ (riemannLiouvilleDerivOrder_one ν (-1) _ y).symm]
  exact contDiffAt_riemannLiouvilleDerivOrder_one_add_rpow_mul_poly (m := m) (k := 1)
    (by simpa using hν) hβ p hx

/-- Differentiability of the first-order Riemann–Liouville fractional derivative of
`t ↦ (t + 1) ^ β * p.eval t` anchored at `-1` at every `x > -1`. -/
theorem differentiableAt_riemannLiouvilleDeriv_one_add_rpow_mul_poly {ν β x : ℝ}
    (hν : ν < 1) (hβ : -1 < β) (p : ℝ[X]) (hx : -1 < x) :
    DifferentiableAt ℝ (riemannLiouvilleDeriv ν (-1) (fun t ↦ (t + 1) ^ β * p.eval t)) x :=
  (contDiffAt_riemannLiouvilleDeriv_one_add_rpow_mul_poly (m := (1 : ℕ)) hν hβ p
    hx).differentiableAt (by simp)

/-- Finite-sum linearity of `riemannLiouvilleDerivOrder` on left-weighted polynomials
`t ↦ (t + 1) ^ β * (p i).eval t`. -/
theorem riemannLiouvilleDerivOrder_sum_one_add_rpow_mul_poly {ι : Type*}
    (s : Finset ι) (p : ι → ℝ[X]) {m : ℕ} {ν β x : ℝ}
    (hν : ν < (m : ℝ)) (hβ : -1 < β) (hx : -1 < x) :
    riemannLiouvilleDerivOrder m ν (-1) (fun t ↦ ∑ i ∈ s, (t + 1) ^ β * (p i).eval t) x =
      ∑ i ∈ s, riemannLiouvilleDerivOrder m ν (-1) (fun t ↦ (t + 1) ^ β * (p i).eval t) x :=
  riemannLiouvilleDerivOrder_sum s
    (fun i _ ↦ Filter.Eventually.of_forall fun y ↦
      riemannLiouvilleIntegrable_one_add_rpow_mul_poly (sub_pos.mpr hν) hβ (p i) y)
    (fun i _ ↦ contDiffAt_riemannLiouvilleIntegral_one_add_rpow_mul_poly (sub_pos.mpr hν) hβ
      (p i) hx)

private lemma riemannLiouvilleDerivOrder_one_add_rpow_mul_sum_smul {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (p : ι → ℝ[X]) {m : ℕ} {ν β x : ℝ}
    (hν : ν < (m : ℝ)) (hβ : -1 < β) (hx : -1 < x) :
    riemannLiouvilleDerivOrder m ν (-1)
      (fun t ↦ (t + 1) ^ β * ∑ i ∈ s, c i * (p i).eval t) x =
      ∑ i ∈ s, c i * riemannLiouvilleDerivOrder m ν (-1)
        (fun t ↦ (t + 1) ^ β * (p i).eval t) x := by
  rw [show (fun t : ℝ ↦ (t + 1) ^ β * ∑ i ∈ s, c i * (p i).eval t) =
      fun t ↦ ∑ i ∈ s, (t + 1) ^ β * (C (c i) * p i).eval t from
      _root_.funext fun t ↦ by
        rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by simp [eval_mul, eval_C],
    riemannLiouvilleDerivOrder_sum_one_add_rpow_mul_poly s (fun i ↦ C (c i) * p i) hν hβ hx]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [show (fun t : ℝ ↦ (t + 1) ^ β * (C (c i) * p i).eval t) =
      c i • (fun t : ℝ ↦ (t + 1) ^ β * (p i).eval t) from
      _root_.funext fun t ↦ by simp only [eval_mul, eval_C, Pi.smul_apply, smul_eq_mul]; ring,
    riemannLiouvilleDerivOrder_smul, smul_eq_mul]

end RegularityAndLinearity

/-! ### 3. Bateman Fractional Integral and Derivative Formulas -/

section Bateman

private lemma bateman_summand_eq {α β δ x : ℝ} {j n : ℕ} (hjn : j ≤ n) (hβ : -1 < β)
    (hβδ : 0 < β + 1 + δ) (hx : -1 < x) :
    (Ring.choose (β + (n : ℝ)) (n - j) * Ring.choose ((n : ℝ) + α + β + (j : ℝ)) j *
        (2 : ℝ)⁻¹ ^ j * (-1 : ℝ) ^ (n - j)) *
      (Real.Gamma (β + (j : ℝ) + 1) / Real.Gamma (β + (j : ℝ) + 1 + δ) *
        (x - (-1)) ^ (β + (j : ℝ) + δ)) =
      Real.Gamma ((n : ℝ) + β + 1) / Real.Gamma ((n : ℝ) + β + δ + 1) * (x + 1) ^ (β + δ) *
        (C (Ring.choose (β + δ + (n : ℝ)) (n - j) *
          Ring.choose ((n : ℝ) + (α - δ) + (β + δ) + (j : ℝ)) j *
          (2 : ℝ)⁻¹ ^ j * (-1 : ℝ) ^ (n - j)) * (X + 1) ^ j).eval x := by
  have hx1 : 0 < x + 1 := by linarith
  have hG := choose_mul_gamma_div_gamma (δ := δ) hjn hβ hβδ
  have hpow : (x - (-1)) ^ (β + (j : ℝ) + δ) = (x + 1) ^ (β + δ) * (x + 1) ^ j := by
    rw [sub_neg_eq_add, show β + (j : ℝ) + δ = (β + δ) + (j : ℝ) by ring,
      Real.rpow_add hx1, Real.rpow_natCast]
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
  rw [hpow,
    show (n : ℝ) + (α - δ) + (β + δ) + (j : ℝ) = (n : ℝ) + α + β + (j : ℝ) by ring]
  linear_combination (Ring.choose ((n : ℝ) + α + β + (j : ℝ)) j * (2 : ℝ)⁻¹ ^ j *
    (-1 : ℝ) ^ (n - j) * ((x + 1) ^ (β + δ) * (x + 1) ^ j)) * hG

/-- **Bateman arbitrary-order Riemann–Liouville fractional derivative formula for classical Jacobi
polynomials**: for `ν < m`, `-1 < β`, `0 < β + 1 - ν`, `n : ℕ`, and `-1 < x`,
`(D_{(-1)^+}^{m, ν} (t ↦ (t + 1)^β P_n^{(α, β)}(t)))(x) =
(Γ(n + β + 1) / Γ(n + β - ν + 1)) * (x + 1)^(β - ν) * P_n^{(α + ν, β - ν)}(x)`. -/
theorem bateman_riemannLiouvilleDerivOrder_jacobiPoly {m : ℕ} {α β ν x : ℝ}
    (hν : ν < (m : ℝ)) (hβ : -1 < β) (hβν : 0 < β + 1 - ν) (n : ℕ) (hx : -1 < x) :
    riemannLiouvilleDerivOrder m ν (-1)
      (fun t ↦ (t + 1) ^ β * (jacobiPoly ℝ α β n).eval t) x =
      (Real.Gamma ((n : ℝ) + β + 1) / Real.Gamma ((n : ℝ) + β - ν + 1)) *
        (x + 1) ^ (β - ν) * (jacobiPoly ℝ (α + ν) (β - ν) n).eval x := by
  let c : ℕ → ℝ := fun j ↦
    Ring.choose (β + (n : ℝ)) (n - j) * Ring.choose ((n : ℝ) + α + β + (j : ℝ)) j *
      (2 : ℝ)⁻¹ ^ j * (-1 : ℝ) ^ (n - j)
  have hfn : (fun t : ℝ ↦ (t + 1) ^ β * (jacobiPoly ℝ α β n).eval t) =
      fun t ↦ (t + 1) ^ β * ∑ j ∈ range (n + 1), c j * ((X + 1 : ℝ[X]) ^ j).eval t :=
    _root_.funext fun t ↦ by rw [jacobiPoly_eq_sum_add_one ℝ α β n, eval_finsetSum]; simp [c]
  rw [hfn, riemannLiouvilleDerivOrder_one_add_rpow_mul_sum_smul (range (n + 1)) c
      (fun j ↦ (X + 1) ^ j) hν hβ hx,
    jacobiPoly_eq_sum_add_one ℝ (α + ν) (β - ν) n, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  rw [riemannLiouvilleDerivOrder_congr (b := x + 1)
    (g := fun t : ℝ ↦ (t - (-1)) ^ (β + (j : ℝ))) ⟨hx, by linarith⟩ fun t ht ↦ by
      simp only [eval_pow, eval_add, eval_X, eval_one]
      rw [sub_neg_eq_add, Real.rpow_add (by linarith [ht.1]), Real.rpow_natCast],
    riemannLiouvilleDerivOrder_sub_rpow_of_pos hx (by linarith) hν (by linarith)]
  simpa only [c, sub_eq_add_neg, neg_neg, add_assoc] using
    bateman_summand_eq (α := α) (β := β) (δ := -ν) hjn hβ (by linarith) hx

/-- **Bateman fractional integral formula for classical Jacobi polynomials**:
for `0 < σ`, `-1 < β`, `n : ℕ`, and `-1 < x`,
`(I_{(-1)^+}^σ (t ↦ (t + 1)^β P_n^{(α, β)}(t)))(x) =
(Γ(n + β + 1) / Γ(n + β + σ + 1)) * (x + 1)^(β + σ) * P_n^{(α - σ, β + σ)}(x)`. -/
theorem bateman_riemannLiouvilleIntegral_jacobiPoly {α β σ x : ℝ}
    (hσ : 0 < σ) (hβ : -1 < β) (n : ℕ) (hx : -1 < x) :
    riemannLiouvilleIntegral σ (-1)
      (fun t ↦ (t + 1) ^ β * (jacobiPoly ℝ α β n).eval t) x =
      (Real.Gamma ((n : ℝ) + β + 1) / Real.Gamma ((n : ℝ) + β + σ + 1)) *
        (x + 1) ^ (β + σ) * (jacobiPoly ℝ (α - σ) (β + σ) n).eval x := by
  simpa only [riemannLiouvilleDerivOrder_zero, neg_neg, sub_neg_eq_add, ← sub_eq_add_neg] using
    bateman_riemannLiouvilleDerivOrder_jacobiPoly (m := 0) (α := α) (β := β) (ν := -σ)
      (by simpa using hσ) hβ (by linarith) n hx

end Bateman

/-! ### 4. Fractional Spectral `(-μ, μ)` Specializations and Modal Expansions -/

section SpectralSpecializations

/-- First-order Riemann–Liouville fractional derivative of order `μ ∈ (0, 1)` maps
`(t + 1)^μ P_n^{(-μ, μ)}(t)` to `(Γ(n + μ + 1) / Γ(n + 1)) P_n^{(0, 0)}(x)`. -/
theorem riemannLiouvilleDeriv_one_add_rpow_mul_jacobiPoly_neg_self {μ x : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (n : ℕ) (hx : -1 < x) :
    riemannLiouvilleDeriv μ (-1)
      (fun t ↦ (t + 1) ^ μ * (jacobiPoly ℝ (-μ) μ n).eval t) x =
      (Real.Gamma ((n : ℝ) + μ + 1) / Real.Gamma ((n : ℝ) + 1)) *
        (jacobiPoly ℝ 0 0 n).eval x := by
  rw [← riemannLiouvilleDerivOrder_one]
  simpa only [add_sub_cancel_right, sub_self, Real.rpow_zero, mul_one, neg_add_cancel] using
    bateman_riemannLiouvilleDerivOrder_jacobiPoly (m := 1) (α := -μ) (β := μ) (ν := μ)
      (by simpa using hμ1) (by linarith) (by linarith) n hx

/-- Legendre form of `riemannLiouvilleDeriv_one_add_rpow_mul_jacobiPoly_neg_self`. -/
theorem riemannLiouvilleDeriv_one_add_rpow_mul_jacobiPoly_neg_self_eq_legendre {μ x : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (n : ℕ) (hx : -1 < x) :
    riemannLiouvilleDeriv μ (-1)
      (fun t ↦ (t + 1) ^ μ * (jacobiPoly ℝ (-μ) μ n).eval t) x =
      (Real.Gamma ((n : ℝ) + μ + 1) / Real.Gamma ((n : ℝ) + 1)) * aeval x (legendre n) := by
  rw [riemannLiouvilleDeriv_one_add_rpow_mul_jacobiPoly_neg_self hμ0 hμ1 n hx,
    aeval_legendre_eq_eval_jacobiPoly]

/-- The `(2, 1 + μ)` Riemann–Liouville derivative annihilates the degree-`0` mode
`(t + 1)^μ P_0^{(-μ, μ)}(t)`. -/
theorem riemannLiouvilleDerivOrder_two_one_add_rpow_mul_jacobiPoly_neg_self_zero {μ x : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hx : -1 < x) :
    riemannLiouvilleDerivOrder 2 (1 + μ) (-1)
      (fun t ↦ (t + 1) ^ μ * (jacobiPoly ℝ (-μ) μ 0).eval t) x = 0 := by
  simpa only [jacobiPoly_zero, eval_one, mul_one, sub_neg_eq_add] using
    riemannLiouvilleDerivOrder_two_sub_rpow_eq_zero (μ := μ) (a := -1) (x := x)
      (by linarith) hμ1 hx

/-- The `(2, 1 + μ)` Riemann–Liouville derivative maps `(t + 1)^μ P_{n+1}^{(-μ, μ)}(t)` to a
scalar multiple of `P_n^{(1, 1)}(x)`. -/
theorem riemannLiouvilleDerivOrder_two_one_add_rpow_mul_jacobiPoly_neg_self_succ {μ x : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (n : ℕ) (hx : -1 < x) :
    riemannLiouvilleDerivOrder 2 (1 + μ) (-1)
      (fun t ↦ (t + 1) ^ μ * (jacobiPoly ℝ (-μ) μ (n + 1)).eval t) x =
      (Real.Gamma ((n : ℝ) + 2 + μ) / Real.Gamma ((n : ℝ) + 2)) *
        (((n : ℝ) + 2) / 2) * (jacobiPoly ℝ 1 1 n).eval x := by
  rw [add_comm (1 : ℝ) μ, riemannLiouvilleDerivOrder_succ 1 μ (-1) _ x]
  set c : ℝ :=
    Real.Gamma (((n + 1 : ℕ) : ℝ) + μ + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) + 1)
  have hev : riemannLiouvilleDerivOrder 1 μ (-1)
      (fun t ↦ (t + 1) ^ μ * (jacobiPoly ℝ (-μ) μ (n + 1)).eval t) =ᶠ[𝓝 x]
      fun y ↦ c * (jacobiPoly ℝ 0 0 (n + 1)).eval y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [riemannLiouvilleDerivOrder_one]
    exact riemannLiouvilleDeriv_one_add_rpow_mul_jacobiPoly_neg_self hμ0 hμ1 (n + 1)
      (Set.mem_Ioi.mp hy)
  have hderiv := ((jacobiPoly ℝ 0 0 (n + 1)).hasDerivAt x).const_mul c
  rw [(hderiv.congr_of_eventuallyEq hev).deriv, derivative_jacobiPoly_succ ℝ 0 0 n,
    eval_mul, eval_C]
  simp only [c, zero_add, add_zero, Nat.cast_add, Nat.cast_one]
  rw [show (n : ℝ) + 1 + μ + 1 = (n : ℝ) + 2 + μ by ring,
    show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring, mul_assoc]

/-- Endpoint-vanishing `(2, 1 + μ)` Riemann–Liouville derivative formula for the Dirichlet modal
basis `(t + 1)^μ (P_{n+1}^{(-μ, μ)}(t) - P_{n+1}^{(-μ, μ)}(1))`. -/
theorem riemannLiouvilleDerivOrder_two_one_add_rpow_mul_jacobiPoly_sub_eval_one {μ x : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (n : ℕ) (hx : -1 < x) :
    riemannLiouvilleDerivOrder 2 (1 + μ) (-1)
      (fun t ↦ (t + 1) ^ μ *
        ((jacobiPoly ℝ (-μ) μ (n + 1)).eval t - (jacobiPoly ℝ (-μ) μ (n + 1)).eval 1)) x =
      (Real.Gamma ((n : ℝ) + 2 + μ) / Real.Gamma ((n : ℝ) + 2)) *
        (((n : ℝ) + 2) / 2) * (jacobiPoly ℝ 1 1 n).eval x := by
  let a : ℝ := (jacobiPoly ℝ (-μ) μ (n + 1)).eval 1
  have hσ : 0 < ((2 : ℕ) : ℝ) - (1 + μ) := by norm_num; linarith
  have hfn : (fun t : ℝ ↦ (t + 1) ^ μ * ((jacobiPoly ℝ (-μ) μ (n + 1)).eval t - a)) =
      (fun t ↦ (t + 1) ^ μ * (jacobiPoly ℝ (-μ) μ (n + 1)).eval t) -
      (fun t ↦ (t + 1) ^ μ * (C a).eval t) := _root_.funext fun t ↦ by simp [mul_sub]
  rw [hfn, riemannLiouvilleDerivOrder_sub
    (Filter.Eventually.of_forall fun y ↦
      riemannLiouvilleIntegrable_one_add_rpow_mul_poly hσ (by linarith) _ y)
    (Filter.Eventually.of_forall fun y ↦
      riemannLiouvilleIntegrable_one_add_rpow_mul_poly hσ (by linarith) _ y)
    (contDiffAt_riemannLiouvilleIntegral_one_add_rpow_mul_poly hσ (by linarith) _ hx)
    (contDiffAt_riemannLiouvilleIntegral_one_add_rpow_mul_poly hσ (by linarith) _ hx)]
  have hconst : riemannLiouvilleDerivOrder 2 (1 + μ) (-1)
      (fun t ↦ (t + 1) ^ μ * (C a).eval t) x = 0 := by
    rw [show (fun t : ℝ ↦ (t + 1) ^ μ * (C a).eval t) =
        a • (fun t : ℝ ↦ (t + 1) ^ μ * (jacobiPoly ℝ (-μ) μ 0).eval t) from
        _root_.funext fun t ↦ by simp [mul_comm],
      riemannLiouvilleDerivOrder_smul,
      riemannLiouvilleDerivOrder_two_one_add_rpow_mul_jacobiPoly_neg_self_zero hμ0 hμ1 hx,
      smul_zero]
  rw [hconst, sub_zero,
    riemannLiouvilleDerivOrder_two_one_add_rpow_mul_jacobiPoly_neg_self_succ hμ0 hμ1 n hx]

/-- Finite-sum modal expansion for the order-`μ` Riemann–Liouville derivative of
`(t + 1)^μ ∑ i ∈ s, c i * P_{k i}^{(-μ, μ)}(t)`. -/
theorem riemannLiouvilleDeriv_one_add_rpow_mul_sum_jacobiPoly_neg_self {ι : Type*}
    (s : Finset ι) (k : ι → ℕ) (c : ι → ℝ) {μ x : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hx : -1 < x) :
    riemannLiouvilleDeriv μ (-1)
      (fun t ↦ (t + 1) ^ μ * ∑ i ∈ s, c i * (jacobiPoly ℝ (-μ) μ (k i)).eval t) x =
      ∑ i ∈ s, c i * ((Real.Gamma ((k i : ℝ) + μ + 1) / Real.Gamma ((k i : ℝ) + 1)) *
        (jacobiPoly ℝ 0 0 (k i)).eval x) := by
  rw [← riemannLiouvilleDerivOrder_one,
    riemannLiouvilleDerivOrder_one_add_rpow_mul_sum_smul s c
      (fun i ↦ jacobiPoly ℝ (-μ) μ (k i)) (by simpa using hμ1) (by linarith) hx]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [riemannLiouvilleDerivOrder_one,
    riemannLiouvilleDeriv_one_add_rpow_mul_jacobiPoly_neg_self hμ0 hμ1 (k i) hx]

/-- Finite-sum modal expansion for the `(2, 1 + μ)` Riemann–Liouville derivative of the Dirichlet
modal sum `(t + 1)^μ ∑ i ∈ s, c i * (P_{k i + 1}^{(-μ, μ)}(t) - P_{k i + 1}^{(-μ, μ)}(1))`.
-/
theorem riemannLiouvilleDerivOrder_two_one_add_rpow_mul_sum_jacobiPoly_sub_eval_one {ι : Type*}
    (s : Finset ι) (k : ι → ℕ) (c : ι → ℝ) {μ x : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hx : -1 < x) :
    riemannLiouvilleDerivOrder 2 (1 + μ) (-1)
      (fun t ↦ (t + 1) ^ μ * ∑ i ∈ s, c i *
        ((jacobiPoly ℝ (-μ) μ (k i + 1)).eval t -
          (jacobiPoly ℝ (-μ) μ (k i + 1)).eval 1)) x =
      ∑ i ∈ s, c i * ((Real.Gamma ((k i : ℝ) + 2 + μ) / Real.Gamma ((k i : ℝ) + 2)) *
        (((k i : ℝ) + 2) / 2) * (jacobiPoly ℝ 1 1 (k i)).eval x) := by
  let q : ι → ℝ[X] := fun i ↦
    jacobiPoly ℝ (-μ) μ (k i + 1) - C ((jacobiPoly ℝ (-μ) μ (k i + 1)).eval 1)
  have hfn : (fun t : ℝ ↦ (t + 1) ^ μ * ∑ i ∈ s, c i *
      ((jacobiPoly ℝ (-μ) μ (k i + 1)).eval t - (jacobiPoly ℝ (-μ) μ (k i + 1)).eval 1)) =
      fun t ↦ (t + 1) ^ μ * ∑ i ∈ s, c i * (q i).eval t :=
    _root_.funext fun t ↦ by simp [q]
  rw [hfn, riemannLiouvilleDerivOrder_one_add_rpow_mul_sum_smul s c q
    (by norm_num; linarith) (by linarith) hx]
  refine sum_congr rfl fun i _ ↦ ?_
  simpa only [q, eval_sub, eval_C] using congrArg (c i * ·)
    (riemannLiouvilleDerivOrder_two_one_add_rpow_mul_jacobiPoly_sub_eval_one hμ0 hμ1 (k i) hx)

end SpectralSpecializations

/-! ### 5. Concrete Witnesses at `μ = 1 / 2`, `x = 0` -/

section Witnesses

/-- Concrete witness (`n = 0`, `μ = 1/2`, `x = 0`): the order-`1/2` Riemann–Liouville derivative
of `(t + 1)^(1/2) P_0^{(-1/2, 1/2)}(t)` at `0` equals `√π / 2`. -/
theorem riemannLiouvilleDeriv_half_jacobiPoly_zero_at_zero :
    riemannLiouvilleDeriv (1 / 2 : ℝ) (-1)
      (fun t ↦ (t + 1) ^ (1 / 2 : ℝ) * (jacobiPoly ℝ (-(1 / 2)) (1 / 2) 0).eval t) 0 =
      Real.sqrt Real.pi / 2 := by
  rw [riemannLiouvilleDeriv_one_add_rpow_mul_jacobiPoly_neg_self (by norm_num) (by norm_num) 0
    (by norm_num)]
  simp only [Nat.cast_zero, zero_add, jacobiPoly_zero, eval_one, mul_one, Real.Gamma_one, div_one]
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring

/-- Concrete witness (`n = 1`, `μ = 1/2`, `x = 0`): the order-`1/2` Riemann–Liouville derivative
of `(t + 1)^(1/2) P_1^{(-1/2, 1/2)}(t)` vanishes at `0`. -/
theorem riemannLiouvilleDeriv_half_jacobiPoly_one_at_zero :
    riemannLiouvilleDeriv (1 / 2 : ℝ) (-1)
      (fun t ↦ (t + 1) ^ (1 / 2 : ℝ) * (jacobiPoly ℝ (-(1 / 2)) (1 / 2) 1).eval t) 0 = 0 := by
  rw [riemannLiouvilleDeriv_one_add_rpow_mul_jacobiPoly_neg_self (by norm_num) (by norm_num) 1
    (by norm_num), jacobiPoly_one]
  simp

/-- Concrete witness (`n = 1`, `μ = 1/2`, `x = 0`): the `(2, 3/2)` Riemann–Liouville derivative
of `(t + 1)^(1/2) P_1^{(-1/2, 1/2)}(t)` at `0` equals `3 √π / 4`. -/
theorem riemannLiouvilleDerivOrder_three_halves_jacobiPoly_one_at_zero :
    riemannLiouvilleDerivOrder 2 (3 / 2 : ℝ) (-1)
      (fun t ↦ (t + 1) ^ (1 / 2 : ℝ) * (jacobiPoly ℝ (-(1 / 2)) (1 / 2) 1).eval t) 0 =
      3 * Real.sqrt Real.pi / 4 := by
  rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
    riemannLiouvilleDerivOrder_two_one_add_rpow_mul_jacobiPoly_neg_self_succ
      (by norm_num) (by norm_num) 0 (by norm_num)]
  simp only [Nat.cast_zero, zero_add, jacobiPoly_zero, eval_one, mul_one]
  rw [show (2 : ℝ) + 1 / 2 = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, show (2 : ℝ) = (1 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one]
  ring

end Witnesses

end Polynomial
