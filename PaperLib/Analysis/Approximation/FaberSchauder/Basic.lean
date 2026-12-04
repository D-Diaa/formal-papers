/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Periodic Univariate Faber–Schauder Basis on the Unit Circle

Foundational theory of the univariate hat function, the periodic hierarchical Faber–Schauder basis
on the unit additive circle `UnitAddCircle = ℝ ⧸ ℤ`, second-difference Faber–Schauder coefficients,
exact piecewise-linear interpolation on dyadic grids, and Faber's (1908) uniform convergence
theorem for continuous periodic functions.

## Main definitions

* `PaperLib.FaberSchauder.hatFun`: the triangular hat function $v(x) = \max(1 - |2 x - 1|, 0)$ on
  $\mathbb{R}$.
* `PaperLib.FaberSchauder.dyadicCard`: dyadic index cardinality $2^{\max(j, 0)}$ for
  $j \in \mathbb{Z}$.
* `PaperLib.FaberSchauder.faberBasis1D`: periodic univariate Faber–Schauder basis functions
  $v_{j, k}$ on `UnitAddCircle`.
* `PaperLib.FaberSchauder.secondDiff`: forward second difference
  $\Delta_h^2 f(x) = f(x + 2 h) - 2 f(x + h) + f(x)$ on `UnitAddCircle`.
* `PaperLib.FaberSchauder.faberCoeff1D`: univariate Faber–Schauder coefficients $d_{j, k}(f)$.
* `PaperLib.FaberSchauder.faberPartialSum1D`: level-$N$ univariate Faber–Schauder partial sum on
  `UnitAddCircle`.

## Main results

* `PaperLib.FaberSchauder.intervalIntegral_hatFun`: exact integral $\int_0^1 v(x)\,dx = 1/2$.
* `PaperLib.FaberSchauder.continuous_faberBasis1D`,
  `PaperLib.FaberSchauder.integral_faberBasis1D`: continuity and exact Haar integral
  $2^{-(j + 1)}$ of the periodic univariate Faber–Schauder basis functions.
* `PaperLib.FaberSchauder.abs_faberCoeff1D_le`: uniform coefficient bound
  $|d_{j, k}(f)| \le 2 M$ for bounded functions.
* `PaperLib.FaberSchauder.faberPartialSum1D_eq_linear_interp`: exact piecewise-linear
  interpolation on dyadic grids of mesh $2^{-N}$.
* `PaperLib.FaberSchauder.faberPartialSum1D_dyadic_node`: exact interpolation at every dyadic
  grid point $m / 2^N \pmod 1$.
* `PaperLib.FaberSchauder.abs_faberPartialSum1D_le`: Lebesgue constant $1$ uniform contraction
  bound $\|S_N f\|_\infty \le \|f\|_\infty$.
* `PaperLib.FaberSchauder.tendstoUniformly_faberPartialSum1D`: Faber's uniform convergence
  theorem for continuous periodic functions on `UnitAddCircle`.
* `PaperLib.FaberSchauder.integral_faberPartialSum1D`: exact Haar integral of the level-$N$
  partial sum.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer Berlin Heidelberg, 1993,
  DOI: 10.1007/978-3-662-02888-9.
* H. Triebel, *Bases in Function Spaces, Sampling, Discrepancy, Numerical Integration*,
  EMS Press, 2010, DOI: 10.4171/085.
* J. Schauder, *Zur Theorie stetiger Abbildungen in Funktionalräumen*,
  Mathematische Zeitschrift 26 (1927), no. 1, 47–65, DOI: 10.1007/bf01475440.
* W. Sickel and T. Ullrich, *Tensor products of Sobolev–Besov spaces and applications to
  approximation from the hyperbolic cross*, Journal of Approximation Theory 161 (2009), no. 2,
  748–786, DOI: 10.1016/j.jat.2009.01.001.
* H.-J. Bungartz and M. Griebel, *Sparse grids*, Acta Numerica 13 (2004), 147–269,
  DOI: 10.1017/s0962492904000182.
-/

public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace PaperLib.FaberSchauder

/-! ### 1. Univariate Hat Function -/

/-- The univariate triangular hat function $v(x) = \max(1 - |2 x - 1|, 0)$ supported on $(0, 1)$. -/
def hatFun (x : ℝ) : ℝ := max (1 - |2 * x - 1|) 0

theorem hatFun_def (x : ℝ) : hatFun x = max (1 - |2 * x - 1|) 0 := by rw [hatFun]

@[simp]
theorem hatFun_nonneg (x : ℝ) : 0 ≤ hatFun x := le_max_right _ _

theorem hatFun_le_one (x : ℝ) : hatFun x ≤ 1 := by
  rw [hatFun, max_le_iff]
  exact ⟨by linarith [abs_nonneg (2 * x - 1)], zero_le_one⟩

theorem hatFun_eq_zero_of_le_zero {x : ℝ} (hx : x ≤ 0) : hatFun x = 0 := by
  rw [hatFun, max_eq_right_iff]
  have h : |2 * x - 1| = -(2 * x - 1) := abs_of_nonpos (by linarith)
  linarith

theorem hatFun_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : hatFun x = 0 := by
  rw [hatFun, max_eq_right_iff]
  have h : |2 * x - 1| = 2 * x - 1 := abs_of_nonneg (by linarith)
  linarith

theorem hatFun_intCast (n : ℤ) : hatFun (n : ℝ) = 0 := by
  rcases le_or_gt n 0 with hn | hn
  · exact hatFun_eq_zero_of_le_zero (by exact_mod_cast hn)
  · have h1 : (1 : ℤ) ≤ n := hn
    exact hatFun_eq_zero_of_one_le (by exact_mod_cast h1)

@[simp]
theorem hatFun_zero : hatFun 0 = 0 := hatFun_eq_zero_of_le_zero le_rfl

@[simp]
theorem hatFun_one : hatFun 1 = 0 := hatFun_eq_zero_of_one_le le_rfl

@[simp]
theorem hatFun_half : hatFun (2⁻¹ : ℝ) = 1 := by
  norm_num [hatFun]

theorem hatFun_of_mem_Icc_left {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : hatFun x = 2 * x := by
  rw [hatFun, abs_of_nonpos (by linarith)]
  have : 1 - -(2 * x - 1) = 2 * x := by ring
  rw [this, max_eq_left (by linarith)]

theorem hatFun_of_mem_Icc_right {x : ℝ} (h0 : 1 / 2 ≤ x) (h1 : x ≤ 1) : hatFun x = 2 - 2 * x := by
  rw [hatFun, abs_of_nonneg (by linarith)]
  have : 1 - (2 * x - 1) = 2 - 2 * x := by ring
  rw [this, max_eq_left (by linarith)]

theorem hatFun_symm (x : ℝ) : hatFun (1 - x) = hatFun x := by
  rw [hatFun, hatFun]
  have h : 2 * (1 - x) - 1 = -(2 * x - 1) := by ring
  rw [h, abs_neg]

@[fun_prop]
theorem continuous_hatFun : Continuous hatFun := by
  unfold hatFun
  fun_prop

/-- The interval integral of `hatFun` over $[0, 1]$ is $1/2$. -/
theorem intervalIntegral_hatFun : ∫ x in (0 : ℝ)..1, hatFun x = 1 / 2 := by
  have hint1 : IntervalIntegrable hatFun volume (0 : ℝ) (1 / 2) :=
    continuous_hatFun.intervalIntegrable _ _
  have hint2 : IntervalIntegrable hatFun volume (1 / 2 : ℝ) 1 :=
    continuous_hatFun.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft : ∫ x in (0 : ℝ)..(1 / 2), hatFun x = ∫ x in (0 : ℝ)..(1 / 2), (2 * x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    exact hatFun_of_mem_Icc_left hx.1 hx.2
  have hright : ∫ x in (1 / 2 : ℝ)..1, hatFun x = ∫ x in (1 / 2 : ℝ)..1, (2 - 2 * x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
    exact hatFun_of_mem_Icc_right hx.1 hx.2
  have hint2x : IntervalIntegrable (fun x : ℝ ↦ 2 * x) volume (1 / 2 : ℝ) 1 :=
    (continuous_const.mul continuous_id').intervalIntegrable _ _
  rw [hleft, hright, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hint2x,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  norm_num

/-- The Lebesgue set integral of `hatFun` over $(0, 1]$ is $1/2$. -/
theorem integral_hatFun_Ioc : ∫ x in Set.Ioc (0 : ℝ) 1, hatFun x = 1 / 2 := by
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral_hatFun]

/-! ### 2. Periodic Univariate Faber–Schauder Basis on `UnitAddCircle` -/

/-- Number of spatial Faber–Schauder basis functions at dyadic level `j : ℤ`, equal to `1` for
`j < 0` and `2 ^ j` for `j ≥ 0`. -/
def dyadicCard (j : ℤ) : ℕ := 2 ^ j.toNat

theorem dyadicCard_def (j : ℤ) : dyadicCard j = 2 ^ j.toNat := by rw [dyadicCard]

theorem dyadicCard_of_neg {j : ℤ} (hj : j < 0) : dyadicCard j = 1 := by
  rw [dyadicCard, Int.toNat_of_nonpos hj.le, pow_zero]

@[simp]
theorem dyadicCard_neg_one : dyadicCard (-1) = 1 := dyadicCard_of_neg (by norm_num)

@[simp]
theorem dyadicCard_natCast (j : ℕ) : dyadicCard (j : ℤ) = 2 ^ j := by
  simp [dyadicCard]

theorem dyadicCard_pos (j : ℤ) : 0 < dyadicCard j := by
  rw [dyadicCard]
  positivity

/-- The periodic univariate Faber–Schauder basis function $v_{j, k}$ on `UnitAddCircle`.
For `j < 0`, it is the constant function `1`; for `j ≥ 0`, it is the scaled and shifted hat
function $v(2^j t - k)$ evaluated at the canonical representative $t \in [0, 1)$ of $x$. -/
noncomputable def faberBasis1D (j : ℤ) (k : ℕ) (x : UnitAddCircle) : ℝ :=
  if j < 0 then 1
  else hatFun ((2 : ℝ) ^ j.toNat * (AddCircle.equivIco (1 : ℝ) 0 x : ℝ) - (k : ℝ))

theorem faberBasis1D_def (j : ℤ) (k : ℕ) (x : UnitAddCircle) :
    faberBasis1D j k x =
      if j < 0 then 1
      else hatFun ((2 : ℝ) ^ j.toNat * (AddCircle.equivIco (1 : ℝ) 0 x : ℝ) - (k : ℝ)) := by
  rw [faberBasis1D]

theorem faberBasis1D_of_neg {j : ℤ} (hj : j < 0) (k : ℕ) (x : UnitAddCircle) :
    faberBasis1D j k x = 1 := by simp [faberBasis1D, hj]

@[simp]
theorem faberBasis1D_neg_one (k : ℕ) (x : UnitAddCircle) : faberBasis1D (-1) k x = 1 :=
  faberBasis1D_of_neg (by norm_num) k x

theorem faberBasis1D_of_nonneg {j : ℤ} (hj : 0 ≤ j) (k : ℕ) (x : UnitAddCircle) :
    faberBasis1D j k x =
      hatFun ((2 : ℝ) ^ j.toNat * (AddCircle.equivIco (1 : ℝ) 0 x : ℝ) - (k : ℝ)) := by
  simp [faberBasis1D, not_lt.mpr hj]

theorem faberBasis1D_natCast_coe {j k : ℕ} {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    faberBasis1D (j : ℤ) k (t : UnitAddCircle) = hatFun ((2 : ℝ) ^ j * t - (k : ℝ)) := by
  rw [faberBasis1D_of_nonneg (Int.natCast_nonneg j)]
  have hrep : (AddCircle.equivIco (1 : ℝ) 0 (t : UnitAddCircle) : ℝ) = t := by
    simpa [AddCircle.liftIco] using AddCircle.liftIco_zero_coe_apply (p := (1 : ℝ)) (f := id) ht
  simp [hrep]

theorem faberBasis1D_natCast_coe_Icc {j k : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    faberBasis1D (j : ℤ) k (t : UnitAddCircle) = hatFun ((2 : ℝ) ^ j * t - (k : ℝ)) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have h1 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
      simp [AddCircle.coe_period]
    rw [h1, faberBasis1D_natCast_coe ⟨le_rfl, zero_lt_one⟩]
    have h0 : hatFun ((2 : ℝ) ^ j * 0 - (k : ℝ)) = 0 :=
      hatFun_eq_zero_of_le_zero (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have h2 : hatFun ((2 : ℝ) ^ j * 1 - (k : ℝ)) = 0 := by
      have : (2 : ℝ) ^ j * 1 - (k : ℝ) = (((2 ^ j : ℕ) - (k : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [this, hatFun_intCast]
    rw [h0, h2]
  · exact faberBasis1D_natCast_coe ⟨ht.1, hlt⟩

theorem faberBasis1D_nonneg (j : ℤ) (k : ℕ) (x : UnitAddCircle) : 0 ≤ faberBasis1D j k x := by
  rw [faberBasis1D]
  split_ifs
  · exact zero_le_one
  · exact hatFun_nonneg _

theorem faberBasis1D_le_one (j : ℤ) (k : ℕ) (x : UnitAddCircle) : faberBasis1D j k x ≤ 1 := by
  rw [faberBasis1D]
  split_ifs
  · exact le_rfl
  · exact hatFun_le_one _

/-- Every periodic univariate Faber–Schauder basis function is continuous on `UnitAddCircle`. -/
@[fun_prop]
theorem continuous_faberBasis1D (j : ℤ) (k : ℕ) : Continuous (faberBasis1D j k) := by
  by_cases hj : j < 0
  · have hfun : faberBasis1D j k = fun _ ↦ 1 := funext (faberBasis1D_of_neg hj k)
    rw [hfun]
    exact continuous_const
  · have hfun : faberBasis1D j k =
        AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ hatFun ((2 : ℝ) ^ j.toNat * t - (k : ℝ))) := by
      ext x
      simp [faberBasis1D, hj, AddCircle.liftIco]
    rw [hfun]
    refine AddCircle.liftIco_zero_continuous ?_ ?_
    · have h0 : hatFun ((2 : ℝ) ^ j.toNat * 0 - (k : ℝ)) = 0 :=
        hatFun_eq_zero_of_le_zero (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have h1 : hatFun ((2 : ℝ) ^ j.toNat * 1 - (k : ℝ)) = 0 := by
        have : (2 : ℝ) ^ j.toNat * 1 - (k : ℝ) = (((2 ^ j.toNat : ℕ) - (k : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        rw [this, hatFun_intCast]
      rw [h0, h1]
    · exact (continuous_hatFun.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn

/-- Every periodic univariate Faber–Schauder basis function is Haar-integrable on
`UnitAddCircle`. -/
theorem integrable_faberBasis1D (j : ℤ) (k : ℕ) : Integrable (faberBasis1D j k) :=
  (continuous_faberBasis1D j k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The exact Haar integral of a valid periodic univariate Faber–Schauder basis function
$v_{j, k}$ on `UnitAddCircle` is $2^{-(j + 1)}$. -/
theorem integral_faberBasis1D {j : ℤ} {k : ℕ} (hj : -1 ≤ j) (hk : k < dyadicCard j) :
    ∫ x : UnitAddCircle, faberBasis1D j k x = (2 : ℝ) ^ (-(j + 1)) := by
  by_cases hj0 : j < 0
  · have hj_eq : j = -1 := by omega
    subst hj_eq
    simp [faberBasis1D_neg_one]
  · push Not at hj0
    lift j to ℕ using hj0
    rw [dyadicCard_natCast] at hk
    rw [← UnitAddCircle.intervalIntegral_preimage (0 : ℝ)]
    simp only [zero_add]
    have hcongr : ∫ t in (0 : ℝ)..1, faberBasis1D (j : ℤ) k (t : UnitAddCircle) =
        ∫ t in (0 : ℝ)..1, hatFun ((2 : ℝ) ^ j * t - (k : ℝ)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact faberBasis1D_natCast_coe_Icc ht
    rw [hcongr]
    have hmul := intervalIntegral.mul_integral_comp_mul_sub (f := hatFun)
      (a := (0 : ℝ)) (b := 1) ((2 : ℝ) ^ j) (k : ℝ)
    simp only [mul_zero, zero_sub, mul_one] at hmul
    have hlow : ∫ u in (-(k : ℝ))..0, hatFun u = 0 := by
      have : ∫ u in (-(k : ℝ))..0, hatFun u = ∫ _ in (-(k : ℝ))..0, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le (neg_nonpos.mpr (Nat.cast_nonneg k))] at hu
        exact hatFun_eq_zero_of_le_zero hu.2
      rw [this, intervalIntegral.integral_zero]
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ j - (k : ℝ) := by
      have hk1 : k + 1 ≤ 2 ^ j := hk
      have hk1' : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := Nat.cast_le.mpr hk1
      push_cast at hk1'
      linarith
    have hhigh : ∫ u in (1 : ℝ)..((2 : ℝ) ^ j - (k : ℝ)), hatFun u = 0 := by
      have : ∫ u in (1 : ℝ)..((2 : ℝ) ^ j - (k : ℝ)), hatFun u =
          ∫ _ in (1 : ℝ)..((2 : ℝ) ^ j - (k : ℝ)), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le h1le] at hu
        exact hatFun_eq_zero_of_one_le hu.1
      rw [this, intervalIntegral.integral_zero]
    have hsplit : ∫ u in (-(k : ℝ))..((2 : ℝ) ^ j - (k : ℝ)), hatFun u = 1 / 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (continuous_hatFun.intervalIntegrable (-(k : ℝ)) 0)
          (continuous_hatFun.intervalIntegrable 0 ((2 : ℝ) ^ j - (k : ℝ))),
        ← intervalIntegral.integral_add_adjacent_intervals
          (continuous_hatFun.intervalIntegrable 0 1)
          (continuous_hatFun.intervalIntegrable 1 ((2 : ℝ) ^ j - (k : ℝ))),
        hlow, intervalIntegral_hatFun, hhigh]
      ring
    rw [hsplit] at hmul
    have hpow_ne : (2 : ℝ) ^ j ≠ 0 := by positivity
    have hint : ∫ t in (0 : ℝ)..1, hatFun ((2 : ℝ) ^ j * t - (k : ℝ)) = (1 / 2) / (2 : ℝ) ^ j :=
      eq_div_of_mul_eq hpow_ne (by linarith)
    rw [hint]
    have hexp : -((j : ℤ) + 1) = -1 + -(j : ℤ) := by omega
    rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, zpow_neg, zpow_natCast]
    ring

/-! ### 3. Second Differences and Univariate Faber–Schauder Coefficients -/

/-- Forward second difference $\Delta_h^2 f(x) = f(x + 2 h) - 2 f(x + h) + f(x)$ on
`UnitAddCircle`. -/
def secondDiff (h : ℝ) (f : UnitAddCircle → ℝ) (x : UnitAddCircle) : ℝ :=
  f (x + ((2 * h : ℝ) : UnitAddCircle)) - 2 * f (x + (h : UnitAddCircle)) + f x

theorem secondDiff_def (h : ℝ) (f : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    secondDiff h f x =
      f (x + ((2 * h : ℝ) : UnitAddCircle)) - 2 * f (x + (h : UnitAddCircle)) + f x := by
  rw [secondDiff]

@[simp]
theorem secondDiff_zero (h : ℝ) (x : UnitAddCircle) : secondDiff h (fun _ ↦ 0) x = 0 := by
  simp [secondDiff]

theorem secondDiff_add (h : ℝ) (f g : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    secondDiff h (fun y ↦ f y + g y) x = secondDiff h f x + secondDiff h g x := by
  simp only [secondDiff]; ring

theorem secondDiff_sub (h : ℝ) (f g : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    secondDiff h (fun y ↦ f y - g y) x = secondDiff h f x - secondDiff h g x := by
  simp only [secondDiff]; ring

theorem secondDiff_smul (h c : ℝ) (f : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    secondDiff h (fun y ↦ c * f y) x = c * secondDiff h f x := by
  simp only [secondDiff]; ring

@[simp]
theorem secondDiff_const (h c : ℝ) (x : UnitAddCircle) : secondDiff h (fun _ ↦ c) x = 0 := by
  simp only [secondDiff]; ring

theorem abs_secondDiff_le {h M : ℝ} {f : UnitAddCircle → ℝ} (hM : ∀ x, |f x| ≤ M)
    (x : UnitAddCircle) : |secondDiff h f x| ≤ 4 * M := by
  rw [secondDiff]
  have h1 := abs_add_le (f (x + ((2 * h : ℝ) : UnitAddCircle)) - 2 * f (x + (h : UnitAddCircle)))
    (f x)
  have h2 := abs_sub (f (x + ((2 * h : ℝ) : UnitAddCircle))) (2 * f (x + (h : UnitAddCircle)))
  rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at h2
  linarith [hM (x + ((2 * h : ℝ) : UnitAddCircle)), hM (x + (h : UnitAddCircle)), hM x]

/-- Univariate Faber–Schauder coefficient $d_{j, k}(f)$ for a function on `UnitAddCircle`.
For $j < 0$, $d_{j, k}(f) = f(0)$; for $j \ge 0$,
$d_{j, k}(f) = -\frac{1}{2} \Delta_{2^{-(j+1)}}^2 f(2^{-j} k)$. -/
noncomputable def faberCoeff1D (j : ℤ) (k : ℕ) (f : UnitAddCircle → ℝ) : ℝ :=
  if j < 0 then f 0
  else -(1 / 2 : ℝ) *
    secondDiff ((2 : ℝ) ^ (-(j + 1))) f (((2 : ℝ) ^ (-j) * (k : ℝ) : ℝ) : UnitAddCircle)

theorem faberCoeff1D_def (j : ℤ) (k : ℕ) (f : UnitAddCircle → ℝ) :
    faberCoeff1D j k f =
      if j < 0 then f 0
      else -(1 / 2 : ℝ) *
        secondDiff ((2 : ℝ) ^ (-(j + 1))) f (((2 : ℝ) ^ (-j) * (k : ℝ) : ℝ) : UnitAddCircle) := by
  rw [faberCoeff1D]

theorem faberCoeff1D_of_neg {j : ℤ} (hj : j < 0) (k : ℕ) (f : UnitAddCircle → ℝ) :
    faberCoeff1D j k f = f 0 := by simp [faberCoeff1D, hj]

@[simp]
theorem faberCoeff1D_neg_one (k : ℕ) (f : UnitAddCircle → ℝ) : faberCoeff1D (-1) k f = f 0 :=
  faberCoeff1D_of_neg (by norm_num) k f

/-- Explicit midpoint-minus-endpoint-average formula for `faberCoeff1D` at nonnegative levels. -/
theorem faberCoeff1D_natCast (j k : ℕ) (f : UnitAddCircle → ℝ) :
    faberCoeff1D (j : ℤ) k f =
      f ((((k : ℝ) + 1 / 2) / (2 : ℝ) ^ j : ℝ) : UnitAddCircle) -
        (f (((k : ℝ) / (2 : ℝ) ^ j : ℝ) : UnitAddCircle) +
          f ((((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j : ℝ) : UnitAddCircle)) / 2 := by
  have hnotlt : ¬ (j : ℤ) < 0 := not_lt.mpr (Int.natCast_nonneg j)
  rw [faberCoeff1D, ite_eq_right_iff.mpr (fun h ↦ absurd h hnotlt), secondDiff]
  have hbase : (2 : ℝ) ^ (-(j : ℤ)) * (k : ℝ) = (k : ℝ) / (2 : ℝ) ^ j := by
    rw [zpow_neg, zpow_natCast, div_eq_inv_mul]
  have hstep : (2 : ℝ) ^ (-((j : ℤ) + 1)) = (1 / 2 : ℝ) / (2 : ℝ) ^ j := by
    have : -((j : ℤ) + 1) = -1 + -(j : ℤ) := by omega
    rw [this, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, zpow_neg, zpow_natCast]
    ring
  have hmid :
      (((2 : ℝ) ^ (-(j : ℤ)) * (k : ℝ) : ℝ) : UnitAddCircle) +
        (((2 : ℝ) ^ (-((j : ℤ) + 1)) : ℝ) : UnitAddCircle) =
      ((((k : ℝ) + 1 / 2) / (2 : ℝ) ^ j : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_add, hbase, hstep]
    congr 1; ring
  have hright :
      (((2 : ℝ) ^ (-(j : ℤ)) * (k : ℝ) : ℝ) : UnitAddCircle) +
        ((2 * (2 : ℝ) ^ (-((j : ℤ) + 1)) : ℝ) : UnitAddCircle) =
      ((((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_add, hbase, hstep]
    congr 1; push_cast; ring
  rw [hmid, hright, hbase]
  ring

@[simp]
theorem faberCoeff1D_zero (j : ℤ) (k : ℕ) : faberCoeff1D j k (fun _ ↦ 0) = 0 := by
  rw [faberCoeff1D]
  split_ifs <;> simp

theorem faberCoeff1D_add (j : ℤ) (k : ℕ) (f g : UnitAddCircle → ℝ) :
    faberCoeff1D j k (fun x ↦ f x + g x) = faberCoeff1D j k f + faberCoeff1D j k g := by
  rw [faberCoeff1D, faberCoeff1D, faberCoeff1D]
  split_ifs
  · rfl
  · rw [secondDiff_add]; ring

theorem faberCoeff1D_sub (j : ℤ) (k : ℕ) (f g : UnitAddCircle → ℝ) :
    faberCoeff1D j k (fun x ↦ f x - g x) = faberCoeff1D j k f - faberCoeff1D j k g := by
  rw [faberCoeff1D, faberCoeff1D, faberCoeff1D]
  split_ifs
  · rfl
  · rw [secondDiff_sub]; ring

theorem faberCoeff1D_smul (j : ℤ) (k : ℕ) (c : ℝ) (f : UnitAddCircle → ℝ) :
    faberCoeff1D j k (fun x ↦ c * f x) = c * faberCoeff1D j k f := by
  rw [faberCoeff1D, faberCoeff1D]
  split_ifs
  · rfl
  · rw [secondDiff_smul]; ring

theorem faberCoeff1D_const (j : ℤ) (k : ℕ) (c : ℝ) :
    faberCoeff1D j k (fun _ ↦ c) = if j < 0 then c else 0 := by
  rw [faberCoeff1D]
  split_ifs <;> simp

theorem faberCoeff1D_sum {ι : Type*} (s : Finset ι) (j : ℤ) (k : ℕ)
    (F : ι → UnitAddCircle → ℝ) :
    faberCoeff1D j k (fun x ↦ ∑ i ∈ s, F i x) = ∑ i ∈ s, faberCoeff1D j k (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [faberCoeff1D_add, ih]

/-- Uniform bound on univariate Faber–Schauder coefficients: if $|f(x)| \le M$ everywhere, then
$|d_{j, k}(f)| \le 2 M$. -/
theorem abs_faberCoeff1D_le {M : ℝ} {f : UnitAddCircle → ℝ} (hM : ∀ x, |f x| ≤ M)
    (j : ℤ) (k : ℕ) : |faberCoeff1D j k f| ≤ 2 * M := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (f 0)) (hM 0)
  rw [faberCoeff1D]
  split_ifs
  · linarith [hM 0]
  · rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [abs_secondDiff_le (h := (2 : ℝ) ^ (-(j + 1))) hM
      (((2 : ℝ) ^ (-j) * (k : ℝ) : ℝ) : UnitAddCircle)]

/-! ### 4. Univariate Partial Sums, Dyadic Interpolation, and Faber's Theorem (1908) -/

/-- Level-$N$ univariate Faber–Schauder partial sum on `UnitAddCircle`, summing level `-1`
and dyadic levels `0, ..., N - 1`. -/
noncomputable def faberPartialSum1D (N : ℕ) (f : UnitAddCircle → ℝ) (x : UnitAddCircle) : ℝ :=
  faberCoeff1D (-1) 0 f * faberBasis1D (-1) 0 x +
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ j),
      faberCoeff1D (j : ℤ) k f * faberBasis1D (j : ℤ) k x

theorem faberPartialSum1D_def (N : ℕ) (f : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    faberPartialSum1D N f x =
      faberCoeff1D (-1) 0 f * faberBasis1D (-1) 0 x +
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ j),
          faberCoeff1D (j : ℤ) k f * faberBasis1D (j : ℤ) k x := by
  rw [faberPartialSum1D]

@[simp]
theorem faberPartialSum1D_zero_level (f : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    faberPartialSum1D 0 f x = f 0 := by
  simp [faberPartialSum1D]

theorem faberPartialSum1D_succ (N : ℕ) (f : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    faberPartialSum1D (N + 1) f x =
      faberPartialSum1D N f x +
        ∑ k ∈ Finset.range (2 ^ N), faberCoeff1D (N : ℤ) k f * faberBasis1D (N : ℤ) k x := by
  simp only [faberPartialSum1D, Finset.sum_range_succ]
  ring

@[simp]
theorem faberPartialSum1D_zero (N : ℕ) (x : UnitAddCircle) :
    faberPartialSum1D N (fun _ ↦ 0) x = 0 := by
  simp [faberPartialSum1D]

theorem faberPartialSum1D_add (N : ℕ) (f g : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    faberPartialSum1D N (fun y ↦ f y + g y) x =
      faberPartialSum1D N f x + faberPartialSum1D N g x := by
  simp only [faberPartialSum1D, faberCoeff1D_add, add_mul, Finset.sum_add_distrib]
  ring

theorem faberPartialSum1D_sub (N : ℕ) (f g : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    faberPartialSum1D N (fun y ↦ f y - g y) x =
      faberPartialSum1D N f x - faberPartialSum1D N g x := by
  simp only [faberPartialSum1D, faberCoeff1D_sub, sub_mul, Finset.sum_sub_distrib]
  ring

theorem faberPartialSum1D_smul (N : ℕ) (c : ℝ) (f : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    faberPartialSum1D N (fun y ↦ c * f y) x = c * faberPartialSum1D N f x := by
  simp only [faberPartialSum1D, faberCoeff1D_smul, mul_assoc, ← Finset.mul_sum]
  ring

@[fun_prop]
theorem continuous_faberPartialSum1D (N : ℕ) (f : UnitAddCircle → ℝ) :
    Continuous (faberPartialSum1D N f) := by
  unfold faberPartialSum1D
  fun_prop

/-- Exact piecewise-linear interpolation identity for the univariate Faber–Schauder partial sum
on the dyadic grid of mesh $2^{-N}$: on each dyadic interval $[m 2^{-N}, (m + 1) 2^{-N})$,
`faberPartialSum1D N f` is the linear interpolant between $f(m 2^{-N})$ and $f((m + 1) 2^{-N})$. -/
theorem faberPartialSum1D_eq_linear_interp (N : ℕ) (f : UnitAddCircle → ℝ)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    let m : ℕ := ⌊(2 : ℝ) ^ N * t⌋₊
    let θ : ℝ := (2 : ℝ) ^ N * t - (m : ℝ)
    faberPartialSum1D N f (t : UnitAddCircle) =
      (1 - θ) * f (((m : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) +
        θ * f ((((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) := by
  induction N with
  | zero =>
    dsimp only
    have hm : ⌊(2 : ℝ) ^ 0 * t⌋₊ = 0 := Nat.floor_eq_zero.mpr (by simpa using ht.2)
    have h1 : (((1 : ℝ) : UnitAddCircle)) = (0 : UnitAddCircle) := by
      simp [AddCircle.coe_period]
    rw [hm, pow_zero, one_mul, Nat.cast_zero, sub_zero, zero_div, zero_add, Nat.cast_one,
      div_one, AddCircle.coe_zero, h1, faberPartialSum1D_zero_level]
    ring
  | succ N ih =>
    set m : ℕ := ⌊(2 : ℝ) ^ N * t⌋₊
    set θ : ℝ := (2 : ℝ) ^ N * t - (m : ℝ)
    have hnonneg : 0 ≤ (2 : ℝ) ^ N * t := mul_nonneg (by positivity) ht.1
    have hlt_pow : (2 : ℝ) ^ N * t < (2 : ℝ) ^ N := by
      nlinarith [ht.2, show (0 : ℝ) < (2 : ℝ) ^ N by positivity]
    have hm_lt : m < 2 ^ N := by
      have : (m : ℝ) < ((2 ^ N : ℕ) : ℝ) := by
        calc (m : ℝ) ≤ (2 : ℝ) ^ N * t := Nat.floor_le hnonneg
          _ < (2 : ℝ) ^ N := hlt_pow
          _ = ((2 ^ N : ℕ) : ℝ) := by norm_cast
      exact Nat.cast_lt.mp this
    have hθ_nonneg : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hnonneg)
    have hθ_lt_one : θ < 1 := by
      have := Nat.lt_floor_add_one ((2 : ℝ) ^ N * t)
      dsimp only [θ, m]; linarith
    have hsum_single :
        ∑ k ∈ Finset.range (2 ^ N),
            faberCoeff1D (N : ℤ) k f * faberBasis1D (N : ℤ) k (t : UnitAddCircle) =
          faberCoeff1D (N : ℤ) m f * hatFun θ := by
      rw [Finset.sum_eq_single m]
      · rw [faberBasis1D_natCast_coe ht]
      · intro k _ hkm
        rw [faberBasis1D_natCast_coe ht]
        rcases lt_or_gt_of_ne hkm with hlt | hgt
        · have hk1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
          have hge1 : 1 ≤ (2 : ℝ) ^ N * t - (k : ℝ) := by
            have := Nat.floor_le hnonneg
            linarith
          rw [hatFun_eq_zero_of_one_le hge1, mul_zero]
        · have hmk : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
          have hle0 : (2 : ℝ) ^ N * t - (k : ℝ) ≤ 0 := by
            have := Nat.lt_floor_add_one ((2 : ℝ) ^ N * t)
            linarith
          rw [hatFun_eq_zero_of_le_zero hle0, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hm_lt) hnot
    have hscaled : (2 : ℝ) ^ (N + 1) * t = 2 * (m : ℝ) + 2 * θ := by
      dsimp only [θ]; rw [pow_succ]; ring
    have hL : (((m : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) =
        ((((2 * m : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) : ℝ) : UnitAddCircle) := by
      congr 1; push_cast; rw [pow_succ]; ring
    have hM : ((((m : ℝ) + 1 / 2) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) =
        ((((2 * m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) : ℝ) : UnitAddCircle) := by
      congr 1; push_cast; rw [pow_succ]; ring
    have hR : ((((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) =
        ((((2 * m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) : ℝ) : UnitAddCircle) := by
      congr 1; push_cast; rw [pow_succ]; ring
    dsimp only
    rw [faberPartialSum1D_succ, ih, hsum_single, faberCoeff1D_natCast, hL, hM, hR]
    rcases lt_or_ge θ (1 / 2 : ℝ) with hθ_half | hθ_half
    · have hm' : ⌊(2 : ℝ) ^ (N + 1) * t⌋₊ = 2 * m := by
        rw [Nat.floor_eq_iff (mul_nonneg (by positivity) ht.1)]
        rw [hscaled]
        push_cast
        constructor <;> linarith
      rw [hm', hscaled, hatFun_of_mem_Icc_left hθ_nonneg hθ_half.le]
      push_cast
      ring
    · have hm' : ⌊(2 : ℝ) ^ (N + 1) * t⌋₊ = 2 * m + 1 := by
        rw [Nat.floor_eq_iff (mul_nonneg (by positivity) ht.1)]
        rw [hscaled]
        push_cast
        constructor <;> linarith
      have h2m2 : (2 * m + 1 + 1 : ℕ) = 2 * m + 2 := by omega
      rw [hm', h2m2, hscaled, hatFun_of_mem_Icc_right hθ_half hθ_lt_one.le]
      push_cast
      ring

/-- The level-$N$ univariate Faber–Schauder partial sum interpolates `f` exactly at every dyadic
grid point $m / 2^N \pmod 1$. -/
theorem faberPartialSum1D_dyadic_node (N m : ℕ) (f : UnitAddCircle → ℝ) :
    faberPartialSum1D N f (((m : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) =
      f (((m : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) := by
  set r : ℕ := m % 2 ^ N
  have hr_lt : r < 2 ^ N := Nat.mod_lt m (by positivity)
  have hcoe : (((m : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) =
      (((r : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) := by
    have hdiv : (m : ℝ) / (2 : ℝ) ^ N = (r : ℝ) / (2 : ℝ) ^ N + ((m / 2 ^ N : ℕ) : ℝ) := by
      have hnat : (m : ℝ) = (r : ℝ) + ((2 ^ N : ℕ) : ℝ) * ((m / 2 ^ N : ℕ) : ℝ) := by
        have := Nat.mod_add_div m (2 ^ N)
        exact_mod_cast this.symm
      rw [hnat]
      have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
      field_simp [hne]
      push_cast; ring
    rw [hdiv, AddCircle.coe_add]
    have hint : (((m / 2 ^ N : ℕ) : ℝ) : UnitAddCircle) = 0 := by
      rw [← Int.cast_natCast (m / 2 ^ N), AddCircle.coe_eq_zero_iff]
      exact ⟨(m / 2 ^ N : ℤ), by simp⟩
    rw [hint, add_zero]
  rw [hcoe]
  have hmem : (r : ℝ) / (2 : ℝ) ^ N ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    exact_mod_cast hr_lt
  have hmul : (2 : ℝ) ^ N * ((r : ℝ) / (2 : ℝ) ^ N) = (r : ℝ) := by
    field_simp [show (2 : ℝ) ^ N ≠ 0 by positivity]
  have hlin := faberPartialSum1D_eq_linear_interp N f hmem
  simp only [hmul, Nat.floor_natCast, sub_self, sub_zero, one_mul, zero_mul, add_zero] at hlin
  exact hlin

/-- The univariate Faber–Schauder projection has Lebesgue constant $1$:
$\|S_N f\|_\infty \le \|f\|_\infty$. -/
theorem abs_faberPartialSum1D_le (N : ℕ) {f : UnitAddCircle → ℝ} {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) (x : UnitAddCircle) : |faberPartialSum1D N f x| ≤ M := by
  let t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)
  have ht : t ∈ Set.Ico (0 : ℝ) 1 := by
    simpa [t] using (AddCircle.equivIco (1 : ℝ) 0 x).2
  have htx : (t : UnitAddCircle) = x := by simp [t]
  rw [← htx, faberPartialSum1D_eq_linear_interp N f ht]
  set m : ℕ := ⌊(2 : ℝ) ^ N * t⌋₊
  set θ : ℝ := (2 : ℝ) ^ N * t - (m : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (mul_nonneg (by positivity) ht.1))
  have hθ1 : θ ≤ 1 := by
    have := Nat.lt_floor_add_one ((2 : ℝ) ^ N * t)
    dsimp only [θ, m]; linarith
  calc
    |(1 - θ) * f (((m : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) +
        θ * f ((((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle)|
      ≤ |(1 - θ) * f (((m : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle)| +
          |θ * f ((((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle)| := abs_add_le _ _
    _ = (1 - θ) * |f (((m : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle)| +
          θ * |f ((((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * M + θ * M := by
        gcongr
        · exact hM _
        · exact hM _
    _ = M := by ring

/-- Quantitative modulus-of-continuity bound for the level-$N$ univariate Faber–Schauder
partial sum. -/
theorem abs_faberPartialSum1D_sub_le (N : ℕ) {f : UnitAddCircle → ℝ} {ε : ℝ}
    (hmod : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |s - t| ≤ (1 : ℝ) / (2 : ℝ) ^ N → |f (s : UnitAddCircle) - f (t : UnitAddCircle)| ≤ ε)
    (x : UnitAddCircle) : |faberPartialSum1D N f x - f x| ≤ ε := by
  let t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)
  have ht : t ∈ Set.Ico (0 : ℝ) 1 := by
    simpa [t] using (AddCircle.equivIco (1 : ℝ) 0 x).2
  have htx : (t : UnitAddCircle) = x := by simp [t]
  rw [← htx, faberPartialSum1D_eq_linear_interp N f ht]
  set m : ℕ := ⌊(2 : ℝ) ^ N * t⌋₊
  set θ : ℝ := (2 : ℝ) ^ N * t - (m : ℝ)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hnonneg : 0 ≤ (2 : ℝ) ^ N * t := mul_nonneg hpow.le ht.1
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hnonneg)
  have hθ1 : θ ≤ 1 := by
    have := Nat.lt_floor_add_one ((2 : ℝ) ^ N * t)
    dsimp only [θ, m]; linarith
  have hm_lt : m < 2 ^ N := by
    have : (m : ℝ) < ((2 ^ N : ℕ) : ℝ) := by
      calc (m : ℝ) ≤ (2 : ℝ) ^ N * t := Nat.floor_le hnonneg
        _ < (2 : ℝ) ^ N := by nlinarith [ht.2]
        _ = ((2 ^ N : ℕ) : ℝ) := by norm_cast
    exact Nat.cast_lt.mp this
  have ha_mem : (m : ℝ) / (2 : ℝ) ^ N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hpow).mpr (by exact_mod_cast hm_lt.le)⟩
  have hb_mem : ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hpow).mpr (by exact_mod_cast hm_lt)⟩
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have ha_dist : |(m : ℝ) / (2 : ℝ) ^ N - t| ≤ (1 : ℝ) / (2 : ℝ) ^ N := by
    have hdiff : (m : ℝ) / (2 : ℝ) ^ N - t = -θ / (2 : ℝ) ^ N := by
      dsimp only [θ]; field_simp [hpow.ne']; ring
    rw [hdiff, abs_div, abs_neg, abs_of_nonneg hθ0, abs_of_pos hpow]
    exact div_le_div_of_nonneg_right hθ1 hpow.le
  have hb_dist : |((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N - t| ≤ (1 : ℝ) / (2 : ℝ) ^ N := by
    have hdiff : ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N - t = (1 - θ) / (2 : ℝ) ^ N := by
      dsimp only [θ]; push_cast; field_simp [hpow.ne']; ring
    rw [hdiff, abs_div, abs_of_nonneg (by linarith), abs_of_pos hpow]
    exact div_le_div_of_nonneg_right (by linarith) hpow.le
  have hrewrite :
      (1 - θ) * f (((m : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) +
          θ * f ((((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) -
          f (t : UnitAddCircle) =
        (1 - θ) * (f (((m : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) - f (t : UnitAddCircle)) +
          θ * (f ((((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) -
            f (t : UnitAddCircle)) := by ring
  rw [hrewrite]
  calc
    |(1 - θ) * (f (((m : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) - f (t : UnitAddCircle)) +
        θ * (f ((((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) -
          f (t : UnitAddCircle))|
      ≤ |(1 - θ) * (f (((m : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) - f (t : UnitAddCircle))| +
          |θ * (f ((((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) -
            f (t : UnitAddCircle))| := abs_add_le _ _
    _ = (1 - θ) * |f (((m : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) - f (t : UnitAddCircle)| +
          θ * |f ((((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N : ℝ) : UnitAddCircle) -
            f (t : UnitAddCircle)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * ε + θ * ε := by
        gcongr
        · exact hmod _ ha_mem t ht_mem ha_dist
        · exact hmod _ hb_mem t ht_mem hb_dist
    _ = ε := by ring

/-- **Faber's Theorem (1908)**: the univariate Faber–Schauder partial sums of any continuous
periodic function on `UnitAddCircle` converge uniformly to `f`. -/
theorem tendstoUniformly_faberPartialSum1D {f : UnitAddCircle → ℝ} (hf : Continuous f) :
    TendstoUniformly (fun N ↦ faberPartialSum1D N f) f Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlift : Continuous (fun t : ℝ ↦ f (t : UnitAddCircle)) :=
    hf.comp (AddCircle.continuous_mk' (1 : ℝ))
  have huc : UniformContinuousOn (fun t : ℝ ↦ f (t : UnitAddCircle)) (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hlift.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun N hN x ↦ ?_⟩
  have hmesh : (1 : ℝ) / (2 : ℝ) ^ N < δ := by
    have hpow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have hN₀N : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    have h1 : 1 / δ < (2 : ℝ) ^ N := lt_trans (lt_of_lt_of_le hN₀ hN₀N) hpow
    rw [div_lt_iff₀ hδ_pos] at h1
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
    linarith
  have hbound : |faberPartialSum1D N f x - f x| ≤ ε / 2 := by
    refine abs_faberPartialSum1D_sub_le N (fun s hs t ht hst ↦ ?_) x
    have hlt := hδ s hs t ht (by rw [Real.dist_eq]; exact lt_of_le_of_lt hst hmesh)
    rw [Real.dist_eq] at hlt
    exact hlt.le
  rw [Real.dist_eq, abs_sub_comm]
  linarith

/-- Exact Haar integral of the level-$N$ univariate Faber–Schauder partial sum. -/
theorem integral_faberPartialSum1D (N : ℕ) (f : UnitAddCircle → ℝ) :
    ∫ x : UnitAddCircle, faberPartialSum1D N f x =
      faberCoeff1D (-1) 0 f +
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ j),
          faberCoeff1D (j : ℤ) k f * (2 : ℝ) ^ (-((j : ℤ) + 1)) := by
  unfold faberPartialSum1D
  have hint_term : ∀ j ∈ Finset.range N, Integrable
      (fun x ↦ ∑ k ∈ Finset.range (2 ^ j),
        faberCoeff1D (j : ℤ) k f * faberBasis1D (j : ℤ) k x) := fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ (integrable_faberBasis1D (j : ℤ) k).const_mul _
  have hint_sum : Integrable
      (fun x ↦ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ j),
        faberCoeff1D (j : ℤ) k f * faberBasis1D (j : ℤ) k x) :=
    integrable_finsetSum _ hint_term
  rw [integral_add ((integrable_faberBasis1D (-1) 0).const_mul _) hint_sum,
    integral_const_mul, integral_faberBasis1D le_rfl (by simp)]
  rw [integral_finsetSum (f := fun j x ↦ ∑ k ∈ Finset.range (2 ^ j),
    faberCoeff1D (j : ℤ) k f * faberBasis1D (j : ℤ) k x) (Finset.range N) hint_term]
  have hinner : ∀ j ∈ Finset.range N,
      ∫ x : UnitAddCircle, (∑ k ∈ Finset.range (2 ^ j),
        faberCoeff1D (j : ℤ) k f * faberBasis1D (j : ℤ) k x) =
      ∑ k ∈ Finset.range (2 ^ j),
        faberCoeff1D (j : ℤ) k f * (2 : ℝ) ^ (-((j : ℤ) + 1)) := by
    intro j _
    rw [integral_finsetSum (f := fun k x ↦ faberCoeff1D (j : ℤ) k f * faberBasis1D (j : ℤ) k x)
      (Finset.range (2 ^ j)) fun k _ ↦ (integrable_faberBasis1D (j : ℤ) k).const_mul _]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_const_mul, integral_faberBasis1D (by omega)]
    simpa [dyadicCard_natCast] using Finset.mem_range.mp hk
  rw [Finset.sum_congr rfl hinner]
  norm_num

/-! ### 5. Nontriviality Witnesses -/

/-- Non-vacuity witness: the level-`0` hat basis function `faberBasis1D 0 0` has coefficient `1`
at `(0, 0)` and coefficient `0` at `(-1, 0)`. -/
theorem faberCoeff1D_faberBasis1D_zero_zero :
    faberCoeff1D 0 0 (faberBasis1D 0 0) = 1 ∧ faberCoeff1D (-1) 0 (faberBasis1D 0 0) = 0 := by
  have hv0 : faberBasis1D 0 0 ((0 : ℝ) : UnitAddCircle) = 0 := by
    have h := faberBasis1D_natCast_coe (j := 0) (k := 0) (t := (0 : ℝ)) ⟨le_rfl, zero_lt_one⟩
    simpa using h
  constructor
  · change faberCoeff1D ((0 : ℕ) : ℤ) 0 (faberBasis1D 0 0) = 1
    rw [faberCoeff1D_natCast]
    have h0 : faberBasis1D 0 0 ((((0 : ℕ) : ℝ) / (2 : ℝ) ^ 0 : ℝ) : UnitAddCircle) = 0 := by
      simpa using hv0
    have hhalf : faberBasis1D 0 0 (((((0 : ℕ) : ℝ) + 1 / 2) / (2 : ℝ) ^ 0 : ℝ) : UnitAddCircle) =
        1 := by
      have hmem : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have h := faberBasis1D_natCast_coe (j := 0) (k := 0) hmem
      simp only [Nat.cast_zero, pow_zero, one_mul, sub_zero, one_div, hatFun_half] at h
      simpa using h
    have h1 : faberBasis1D 0 0 ((((0 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ 0 : ℝ) : UnitAddCircle) = 0 := by
      have hmem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have h := faberBasis1D_natCast_coe_Icc (j := 0) (k := 0) hmem
      simp only [Nat.cast_zero, pow_zero, one_mul, sub_zero, hatFun_one] at h
      simpa using h
    rw [h0, hhalf, h1]
    norm_num
  · rw [faberCoeff1D_neg_one]
    simpa using hv0

end PaperLib.FaberSchauder
