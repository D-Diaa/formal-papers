/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.AtomUniformBound

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Rapidly Decaying Vandermonde Poisson Kernel with Vanishing Moments

For any dimension `n : ℕ` and moment parameter `L : ℕ`, this file constructs a finite linear
combination of dilated continuous Poisson kernels
```
  Ψ(x) = ∑ j : Fin (2 * L + 2), c_j * P_{a_j}(x),    a_j = 1 + j / (2 * L + 1) ∈ [1, 2],
```
whose weights `c_j` solve the Vandermonde system `∑ c_j = 1`, `∑ c_j a_j^m = 0` (`1 ≤ m ≤ 2L + 1`).
We prove in pure real space (without Fourier transforms or polar coordinates):
1. Unit integral `∫ Ψ = 1`.
2. Rapid decay `|Ψ(x)| ≤ C * (1 + ‖x‖)^{-(n + 2L + 3)}` via 1D Taylor expansion of
   `u ↦ (1 + u)^{-(n + 1)/2}`.
3. Vanishing moments `∫ x^α Ψ(x) dx = 0` for all `1 ≤ |α| ≤ 2L + 1`, using parity for odd `|α|`
   and a scaling functional equation on annuli for even `|α|`.
4. The difference kernel `Φ = Ψ_{1/2} - Ψ_1` has vanishing moments of all orders `0 ≤ |α| ≤ 2L + 1`
   and finite `(2L + 2)`-th absolute moment `∫ ‖x‖^{2L+2} |Φ(x)| dx < ∞`.
-/

open scoped BigOperators Topology
open MeasureTheory Metric Set Filter

namespace PaperLib

public section

/-- Distinct dilation nodes `a_j = 1 + j / (2L + 1) ∈ [1, 2]` for `j : Fin (2L + 2)`. -/
noncomputable def vandermondeNodes (L : ℕ) (j : Fin (2 * L + 2)) : ℝ :=
  1 + (j : ℝ) / ((2 * L + 1 : ℕ) : ℝ)

/-- Vandermonde weights `c_j` satisfying `∑ c_j = 1` and `∑ c_j a_j^m = 0` (`1 ≤ m ≤ 2L + 1`). -/
noncomputable def vandermondeCoeffs (L : ℕ) : Fin (2 * L + 2) → ℝ :=
  ((Matrix.vandermonde (vandermondeNodes L)).transpose)⁻¹.mulVec (Pi.single 0 (1 : ℝ))

/-- Rapidly decaying linear combination of Poisson kernels `Ψ = ∑ c_j P_{a_j}` on `ℝ^n`. -/
noncomputable def vandermondePsi (n L : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin (2 * L + 2), vandermondeCoeffs L j * contPoissonKernel n (vandermondeNodes L j) x

/-- Difference kernel `Φ(x) = Ψ_{1/2}(x) - Ψ_1(x)` with vanishing moments of order `≤ 2L + 1`. -/
noncomputable def vandermondePhi (n L : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin (2 * L + 2), vandermondeCoeffs L j *
    (contPoissonKernel n (vandermondeNodes L j / 2) x -
      contPoissonKernel n (vandermondeNodes L j) x)

theorem vandermondeNodes_mem_Icc (L : ℕ) (j : Fin (2 * L + 2)) :
    1 ≤ vandermondeNodes L j ∧ vandermondeNodes L j ≤ 2 := by
  unfold vandermondeNodes
  have hden : (0 : ℝ) < ((2 * L + 1 : ℕ) : ℝ) := by positivity
  have hj_le : (j : ℝ) ≤ ((2 * L + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_lt_succ j.isLt
  constructor
  · linarith [div_nonneg (Nat.cast_nonneg (j : ℕ)) hden.le]
  · have hdiv : (j : ℝ) / ((2 * L + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hden).mpr hj_le
    linarith

theorem vandermondeNodes_pos (L : ℕ) (j : Fin (2 * L + 2)) :
    0 < vandermondeNodes L j := by
  linarith [(vandermondeNodes_mem_Icc L j).1]

private lemma vandermondeNodes_injective (L : ℕ) : Function.Injective (vandermondeNodes L) := by
  intro i j hij
  unfold vandermondeNodes at hij
  have hden : ((2 * L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : (i : ℝ) / ((2 * L + 1 : ℕ) : ℝ) = (j : ℝ) / ((2 * L + 1 : ℕ) : ℝ) := by linarith
  have h2 : (i : ℝ) = (j : ℝ) := (div_left_inj₀ hden).mp h1
  exact Fin.ext (by exact_mod_cast h2)

theorem sum_vandermondeCoeffs_mul_pow (L : ℕ) (m : Fin (2 * L + 2)) :
    ∑ j : Fin (2 * L + 2), vandermondeCoeffs L j * vandermondeNodes L j ^ (m : ℕ) =
      (Pi.single (0 : Fin (2 * L + 2)) (1 : ℝ) : Fin (2 * L + 2) → ℝ) m := by
  let A : Matrix (Fin (2 * L + 2)) (Fin (2 * L + 2)) ℝ :=
    (Matrix.vandermonde (vandermondeNodes L)).transpose
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact vandermondeNodes_injective L
  have hmul : A.mulVec (vandermondeCoeffs L) = Pi.single 0 (1 : ℝ) := by
    change A.mulVec (A⁻¹.mulVec (Pi.single 0 (1 : ℝ))) = Pi.single 0 (1 : ℝ)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hm := congr_fun hmul m
  simpa [A, Matrix.mulVec, dotProduct, Matrix.vandermonde, mul_comm] using hm

theorem sum_vandermondeCoeffs_eq_one (L : ℕ) :
    ∑ j : Fin (2 * L + 2), vandermondeCoeffs L j = 1 := by
  simpa using sum_vandermondeCoeffs_mul_pow L 0

theorem sum_vandermondeCoeffs_mul_pow_eq_zero (L : ℕ) {m : ℕ} (hm₁ : 1 ≤ m)
    (hm₂ : m ≤ 2 * L + 1) :
    ∑ j : Fin (2 * L + 2), vandermondeCoeffs L j * vandermondeNodes L j ^ m = 0 := by
  have hm_lt : m < 2 * L + 2 := Nat.lt_succ_of_le hm₂
  have h := sum_vandermondeCoeffs_mul_pow L ⟨m, hm_lt⟩
  have hne : (⟨m, hm_lt⟩ : Fin (2 * L + 2)) ≠ 0 := by
    intro heq
    have : m = 0 := congr_arg Fin.val heq
    omega
  simpa [Pi.single_eq_of_ne hne] using h

theorem vandermondePsi_def (n L : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    vandermondePsi n L x =
      ∑ j : Fin (2 * L + 2),
        vandermondeCoeffs L j * contPoissonKernel n (vandermondeNodes L j) x := by
  unfold vandermondePsi; rfl

theorem vandermondePhi_def (n L : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    vandermondePhi n L x =
      ∑ j : Fin (2 * L + 2), vandermondeCoeffs L j *
        (contPoissonKernel n (vandermondeNodes L j / 2) x -
          contPoissonKernel n (vandermondeNodes L j) x) := by
  unfold vandermondePhi; rfl

theorem vandermondePsi_neg (n L : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    vandermondePsi n L (-x) = vandermondePsi n L x := by
  simp [vandermondePsi_def, contPoissonKernel_def]

theorem vandermondePhi_eq_dilate_sub (n L : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    vandermondePhi n L x =
      (2 : ℝ) ^ (n : ℝ) * vandermondePsi n L ((2 : ℝ) • x) - vandermondePsi n L x := by
  simp only [vandermondePhi_def, vandermondePsi_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have ha : 0 < vandermondeNodes L j := vandermondeNodes_pos L j
  have hscale : contPoissonKernel n (vandermondeNodes L j / 2) x =
      (2 : ℝ) ^ (n : ℝ) * contPoissonKernel n (vandermondeNodes L j) ((2 : ℝ) • x) := by
    rw [contPoissonKernel_eq_rpow_one_add n (half_pos ha),
      contPoissonKernel_eq_rpow_one_add n ha]
    have hsmul : (vandermondeNodes L j / 2)⁻¹ • x = (vandermondeNodes L j)⁻¹ • ((2 : ℝ) • x) := by
      rw [smul_smul]; congr 1; field_simp [ha.ne']
    rw [hsmul]
    have hpow : (vandermondeNodes L j / 2) ^ (-(n : ℝ)) =
        (2 : ℝ) ^ (n : ℝ) * (vandermondeNodes L j) ^ (-(n : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow ha.le (by positivity),
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (n : ℝ), inv_inv, mul_comm]
    rw [hpow]
    ring
  rw [hscale]
  ring

theorem integrable_vandermondePsi (n L : ℕ) : Integrable (vandermondePsi n L) := by
  have heq : vandermondePsi n L =
      fun x ↦ ∑ j : Fin (2 * L + 2),
        vandermondeCoeffs L j * contPoissonKernel n (vandermondeNodes L j) x := by
    funext x; exact vandermondePsi_def n L x
  rw [heq]
  exact integrable_finsetSum _ fun j _ ↦
    (integrable_contPoissonKernel n (vandermondeNodes_pos L j)).const_mul _

theorem integrable_vandermondePhi (n L : ℕ) : Integrable (vandermondePhi n L) := by
  have heq : vandermondePhi n L =
      fun x ↦ ∑ j : Fin (2 * L + 2),
        vandermondeCoeffs L j *
          (contPoissonKernel n (vandermondeNodes L j / 2) x -
            contPoissonKernel n (vandermondeNodes L j) x) := by
    funext x; exact vandermondePhi_def n L x
  rw [heq]
  exact integrable_finsetSum _ fun j _ ↦
    ((integrable_contPoissonKernel n (half_pos (vandermondeNodes_pos L j))).sub
      (integrable_contPoissonKernel n (vandermondeNodes_pos L j))).const_mul _

@[simp]
theorem integral_vandermondePsi (n L : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin n), vandermondePsi n L x = 1 := by
  simp only [vandermondePsi_def]
  rw [integral_finsetSum _ fun j _ ↦
    (integrable_contPoissonKernel n (vandermondeNodes_pos L j)).const_mul _]
  simp_rw [integral_const_mul, integral_contPoissonKernel n (vandermondeNodes_pos L _), mul_one]
  exact sum_vandermondeCoeffs_eq_one L

@[simp]
theorem integral_vandermondePhi (n L : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin n), vandermondePhi n L x = 0 := by
  simp only [vandermondePhi_def]
  rw [integral_finsetSum (f := fun j x ↦ vandermondeCoeffs L j *
    (contPoissonKernel n (vandermondeNodes L j / 2) x -
      contPoissonKernel n (vandermondeNodes L j) x)) _ fun j _ ↦
    ((integrable_contPoissonKernel n (half_pos (vandermondeNodes_pos L j))).sub
      (integrable_contPoissonKernel n (vandermondeNodes_pos L j))).const_mul _]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul, integral_sub
    (integrable_contPoissonKernel n (half_pos (vandermondeNodes_pos L j)))
    (integrable_contPoissonKernel n (vandermondeNodes_pos L j)),
    integral_contPoissonKernel n (half_pos (vandermondeNodes_pos L j)),
    integral_contPoissonKernel n (vandermondeNodes_pos L j), sub_self, mul_zero]

/-! ### 1. 1D Taylor Expansion of `(1 + u)^{-α}` and Rapid Decay of `Ψ` -/

private lemma iteratedDeriv_one_add_rpow_neg (α : ℝ) :
    ∀ (k : ℕ) (t : ℝ), -1 < t →
      iteratedDeriv k (fun u : ℝ ↦ (1 + u) ^ (-α)) t =
        (∏ m ∈ Finset.range k, (-α - (m : ℝ))) * (1 + t) ^ (-α - (k : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro t _
    simp
  | succ k ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun u : ℝ ↦ (1 + u) ^ (-α)) =ᶠ[𝓝 t]
        fun u ↦ (∏ m ∈ Finset.range k, (-α - (m : ℝ))) * (1 + u) ^ (-α - (k : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
      exact ih u hu
    rw [hev.deriv_eq]
    have hpos : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    have hd2 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ (-α - (k : ℝ)))
        ((-α - (k : ℝ)) * (1 + t) ^ (-α - (k : ℝ) - 1)) t := by
      simpa using hd1.rpow_const (p := -α - (k : ℝ)) (Or.inl hpos.ne')
    have hd3 := hd2.const_mul (∏ m ∈ Finset.range k, (-α - (m : ℝ)))
    rw [hd3.deriv, Finset.prod_range_succ, Nat.cast_succ]
    have hexp : -α - (k : ℝ) - 1 = -α - ((k : ℝ) + 1) := by ring
    rw [hexp]
    ring

private lemma contDiffAt_one_add_rpow_neg (α : ℝ) (k : ℕ) {t : ℝ} (ht : -1 < t) :
    ContDiffAt ℝ k (fun u : ℝ ↦ (1 + u) ^ (-α)) t := by
  have hpos : 0 < 1 + t := by linarith
  exact (contDiffAt_const.add contDiffAt_id).rpow_const_of_ne hpos.ne'

private noncomputable def rpowTaylorCoeff (α : ℝ) (s : ℕ) : ℝ :=
  (∏ m ∈ Finset.range s, (-α - (m : ℝ))) / (s.factorial : ℝ)

private lemma abs_one_add_rpow_neg_sub_taylor_le {α : ℝ} (hα : 0 < α) (L : ℕ) {u : ℝ}
    (hu : 0 ≤ u) :
    |(1 + u) ^ (-α) - ∑ s ∈ Finset.range (L + 1), rpowTaylorCoeff α s * u ^ s| ≤
      (∏ m ∈ Finset.range (L + 1), (α + (m : ℝ))) * u ^ (L + 1) / (L.factorial : ℝ) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · have hsum : ∑ s ∈ Finset.range (L + 1), rpowTaylorCoeff α s * (0 : ℝ) ^ s = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [rpowTaylorCoeff]
      · intro s _ hs; simp [zero_pow hs]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ L)) h0
    simp [hsum]
  · let f : ℝ → ℝ := fun t ↦ (1 + t) ^ (-α)
    set M : ℝ := ∏ m ∈ Finset.range (L + 1), (α + (m : ℝ))
    have hM : 0 ≤ M := Finset.prod_nonneg fun m _ ↦ by positivity
    have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) u) := uniqueDiffOn_Icc hu_pos
    have hcd : ContDiffOn ℝ ((L : ℕ) + 1) f (Set.Icc 0 u) := fun t ht ↦
      (contDiffAt_one_add_rpow_neg α (L + 1) (by linarith [ht.1])).contDiffWithinAt
    have htay := taylor_mean_remainder_bound (f := f) (a := 0) (b := u) (C := M) (x := u)
      (n := L) hcd (Set.right_mem_Icc.mpr hu_pos.le) (fun t ht ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv huniq
          (contDiffAt_one_add_rpow_neg α (L + 1) (by linarith [ht.1])) ht,
          Real.norm_eq_abs, iteratedDeriv_one_add_rpow_neg α (L + 1) t (by linarith [ht.1]),
          abs_mul]
        have h1 : |∏ m ∈ Finset.range (L + 1), (-α - (m : ℝ))| = M := by
          rw [Finset.abs_prod]
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          have : -α - (m : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          rw [abs_of_nonpos this]; ring
        have h2 : |(1 + t) ^ (-α - ((L + 1 : ℕ) : ℝ))| ≤ 1 := by
          rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith [ht.1]) _)]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1])
            (by linarith [Nat.cast_nonneg (α := ℝ) (L + 1)])
        rw [h1]
        exact (mul_le_mul_of_nonneg_left h2 hM).trans (by rw [mul_one]))
    have heval : taylorWithinEval f L (Set.Icc 0 u) 0 u =
        ∑ s ∈ Finset.range (L + 1), rpowTaylorCoeff α s * u ^ s := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq
        (contDiffAt_one_add_rpow_neg α s (by norm_num)) (Set.left_mem_Icc.mpr hu_pos.le),
        iteratedDeriv_one_add_rpow_neg α s 0 (by norm_num)]
      simp only [rpowTaylorCoeff, sub_zero, add_zero, Real.one_rpow, mul_one, smul_eq_mul]
      ring
    rw [heval, sub_zero, Real.norm_eq_abs] at htay
    exact htay

/-- Asymptotic expansion of `P_a(x)` in powers of `a / ‖x‖` for `a > 0` and `x ≠ 0`. -/
private lemma abs_contPoissonKernel_sub_expansion_le (n L : ℕ) {a : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    |contPoissonKernel n a x -
        discretePoissonConst n * ∑ s ∈ Finset.range (L + 1),
          rpowTaylorCoeff (((n : ℝ) + 1) / 2) s * a ^ (2 * s + 1) *
            ‖x‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))| ≤
      discretePoissonConst n *
        (∏ m ∈ Finset.range (L + 1), (((n : ℝ) + 1) / 2 + (m : ℝ))) /
        (L.factorial : ℝ) * a ^ (2 * L + 3) *
        ‖x‖ ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
  set α : ℝ := ((n : ℝ) + 1) / 2
  have hα : 0 < α := by positivity
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set u : ℝ := a ^ 2 / ‖x‖ ^ 2
  have hu : 0 ≤ u := by positivity
  have hPa : contPoissonKernel n a x =
      discretePoissonConst n * a * ‖x‖ ^ (-((n : ℝ) + 1)) * (1 + u) ^ (-α) := by
    rw [contPoissonKernel_def]
    have hsum : a ^ 2 + ‖x‖ ^ 2 = ‖x‖ ^ 2 * (1 + u) := by
      simp only [u]; field_simp [hnx.ne']; ring
    rw [hsum, Real.mul_rpow (sq_nonneg ‖x‖) (by positivity),
      ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnx.le,
      show ((2 : ℕ) : ℝ) * α = (n : ℝ) + 1 by simp only [α]; push_cast; ring,
      div_eq_mul_inv, mul_inv, ← Real.rpow_neg hnx.le, ← Real.rpow_neg (by positivity)]
    ring
  have hsum_eq : discretePoissonConst n * ∑ s ∈ Finset.range (L + 1),
        rpowTaylorCoeff α s * a ^ (2 * s + 1) * ‖x‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1)) =
      discretePoissonConst n * a * ‖x‖ ^ (-((n : ℝ) + 1)) *
        ∑ s ∈ Finset.range (L + 1), rpowTaylorCoeff α s * u ^ s := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hu_pow : u ^ s = a ^ (2 * s) * ‖x‖ ^ (-(2 * (s : ℝ))) := by
      rw [show u = a ^ 2 / ‖x‖ ^ 2 from rfl, div_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv,
        ← Real.rpow_natCast ‖x‖ (2 * s), ← Real.rpow_neg hnx.le]
      push_cast; rfl
    have hpow_a : a * a ^ (2 * s) = a ^ (2 * s + 1) := by rw [pow_succ']
    have hpow_x : ‖x‖ ^ (-((n : ℝ) + 1)) * ‖x‖ ^ (-(2 * (s : ℝ))) =
        ‖x‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1)) := by
      rw [← Real.rpow_add hnx]; congr 1; ring
    rw [hu_pow]
    calc
      discretePoissonConst n *
          (rpowTaylorCoeff α s * a ^ (2 * s + 1) * ‖x‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1)))
        = discretePoissonConst n * rpowTaylorCoeff α s *
            (a * a ^ (2 * s)) * (‖x‖ ^ (-((n : ℝ) + 1)) * ‖x‖ ^ (-(2 * (s : ℝ)))) := by
          rw [hpow_a, hpow_x]; ring
      _ = discretePoissonConst n * a * ‖x‖ ^ (-((n : ℝ) + 1)) *
            (rpowTaylorCoeff α s * (a ^ (2 * s) * ‖x‖ ^ (-(2 * (s : ℝ))))) := by ring
  rw [hPa, hsum_eq, ← mul_sub, abs_mul]
  have hfac_nonneg : 0 ≤ discretePoissonConst n * a * ‖x‖ ^ (-((n : ℝ) + 1)) := by
    have hC : 0 < discretePoissonConst n := by
      rw [discretePoissonConst_def]
      exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos Real.pi_pos _)
    positivity
  rw [abs_of_nonneg hfac_nonneg]
  have htay := abs_one_add_rpow_neg_sub_taylor_le hα L hu
  have hu_pow : u ^ (L + 1) = a ^ (2 * L + 2) * ‖x‖ ^ (-(2 * (L : ℝ) + 2)) := by
    rw [show u = a ^ 2 / ‖x‖ ^ 2 from rfl, div_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv,
      ← Real.rpow_natCast ‖x‖ (2 * (L + 1)), ← Real.rpow_neg hnx.le]
    have hmul : 2 * (L + 1) = 2 * L + 2 := by ring
    rw [hmul]; push_cast; rfl
  calc
    discretePoissonConst n * a * ‖x‖ ^ (-((n : ℝ) + 1)) *
        |(1 + u) ^ (-α) - ∑ s ∈ Finset.range (L + 1), rpowTaylorCoeff α s * u ^ s|
      ≤ discretePoissonConst n * a * ‖x‖ ^ (-((n : ℝ) + 1)) *
          ((∏ m ∈ Finset.range (L + 1), (α + (m : ℝ))) * u ^ (L + 1) /
            (L.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left htay hfac_nonneg
    _ = discretePoissonConst n * (∏ m ∈ Finset.range (L + 1), (α + (m : ℝ))) /
          (L.factorial : ℝ) * (a * a ^ (2 * L + 2)) *
          (‖x‖ ^ (-((n : ℝ) + 1)) * ‖x‖ ^ (-((2 * (L : ℝ) + 2)))) := by
        rw [hu_pow]; ring
    _ = discretePoissonConst n * (∏ m ∈ Finset.range (L + 1), (α + (m : ℝ))) /
          (L.factorial : ℝ) * a ^ (2 * L + 3) *
          ‖x‖ ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
        rw [← pow_succ', ← Real.rpow_add hnx]
        congr 2; ring

/-- Rapid decay of `Ψ`: `|Ψ(x)| ≤ C * (1 + ‖x‖)^{-(n + 2L + 3)}` on all of `ℝ^n`. -/
theorem exists_abs_vandermondePsi_le (n L : ℕ) :
    ∃ C > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
      |vandermondePsi n L x| ≤ C * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
  set α : ℝ := ((n : ℝ) + 1) / 2
  set C₀ : ℝ := discretePoissonConst n *
    (∏ m ∈ Finset.range (L + 1), (α + (m : ℝ))) / (L.factorial : ℝ)
  set C_far : ℝ := (∑ j : Fin (2 * L + 2), |vandermondeCoeffs L j|) * C₀ * 2 ^ (2 * L + 3)
  set C_near : ℝ := (∑ j : Fin (2 * L + 2), |vandermondeCoeffs L j|) * discretePoissonConst n
  set C : ℝ := max (C_near * 2 ^ (n + 2 * L + 3)) (C_far * 2 ^ (n + 2 * L + 3)) + 1
  have hC_pos : 0 < C := by
    have hP : 0 < discretePoissonConst n := by
      rw [discretePoissonConst_def]
      exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos Real.pi_pos _)
    have hC₀ : 0 ≤ C₀ := by
      refine div_nonneg (mul_nonneg hP.le (Finset.prod_nonneg fun m _ ↦ by positivity))
        (Nat.cast_nonneg _)
    have hsum : 0 ≤ ∑ j : Fin (2 * L + 2), |vandermondeCoeffs L j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h1 : 0 ≤ C_near * 2 ^ (n + 2 * L + 3) := by positivity
    linarith [le_max_left (C_near * 2 ^ (n + 2 * L + 3)) (C_far * 2 ^ (n + 2 * L + 3))]
  refine ⟨C, hC_pos, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 1
  · -- Near the origin (`‖x‖ ≤ 1`): `|Ψ(x)| ≤ C_near`.
    have hPsi_le : |vandermondePsi n L x| ≤ C_near := by
      rw [vandermondePsi_def]
      calc
        |∑ j : Fin (2 * L + 2), vandermondeCoeffs L j *
            contPoissonKernel n (vandermondeNodes L j) x|
          ≤ ∑ j : Fin (2 * L + 2), |vandermondeCoeffs L j *
              contPoissonKernel n (vandermondeNodes L j) x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (2 * L + 2), |vandermondeCoeffs L j| * discretePoissonConst n := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have ha := vandermondeNodes_mem_Icc L j
            have ha_pos : 0 < vandermondeNodes L j := by linarith
            rw [abs_mul, abs_of_nonneg (contPoissonKernel_nonneg n ha_pos.le _)]
            gcongr
            rw [contPoissonKernel_eq_rpow_one_add n ha_pos]
            have h1 : (vandermondeNodes L j) ^ (-(n : ℝ)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos ha.1 (neg_nonpos.mpr (by positivity))
            have h2 : (1 + ‖(vandermondeNodes L j)⁻¹ • x‖ ^ 2) ^ (-(((n : ℝ) + 1) / 2)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos
                (by linarith [sq_nonneg ‖(vandermondeNodes L j)⁻¹ • x‖])
                (neg_nonpos.mpr (by positivity))
            have hP : 0 < discretePoissonConst n := by
              rw [discretePoissonConst_def]
              exact div_pos (Real.Gamma_pos_of_pos (by positivity))
                (Real.rpow_pos_of_pos Real.pi_pos _)
            calc
              discretePoissonConst n * (vandermondeNodes L j) ^ (-(n : ℝ)) *
                  (1 + ‖(vandermondeNodes L j)⁻¹ • x‖ ^ 2) ^ (-(((n : ℝ) + 1) / 2))
                ≤ discretePoissonConst n * 1 * 1 := by
                  have := mul_le_mul h1 h2 (by positivity) (by norm_num)
                  nlinarith [Real.rpow_pos_of_pos ha_pos (-(n : ℝ))]
              _ = discretePoissonConst n := by ring
        _ = C_near := by rw [← Finset.sum_mul]
    have hpow_ge : (2 : ℝ) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) ≤
        (1 + ‖x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg x]) (by linarith)
        (neg_nonpos.mpr (by positivity))
    have h2eq : (2 : ℝ) ^ (n + 2 * L + 3) * (2 : ℝ) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) = 1 := by
      rw [← Real.rpow_natCast (2 : ℝ) (n + 2 * L + 3), ← Real.rpow_add (by norm_num)]
      have : ((n + 2 * L + 3 : ℕ) : ℝ) + -((n : ℝ) + 2 * (L : ℝ) + 3) = 0 := by push_cast; ring
      rw [this, Real.rpow_zero]
    have hC_ge : C_near * (2 : ℝ) ^ (n + 2 * L + 3) ≤ C := by
      linarith [le_max_left (C_near * 2 ^ (n + 2 * L + 3)) (C_far * 2 ^ (n + 2 * L + 3))]
    calc
      |vandermondePsi n L x| ≤ C_near := hPsi_le
      _ = (C_near * (2 : ℝ) ^ (n + 2 * L + 3)) * (2 : ℝ) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
          rw [mul_assoc, h2eq, mul_one]
      _ ≤ C * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) :=
          mul_le_mul hC_ge hpow_ge (by positivity) hC_pos.le
  · -- Far from the origin (`1 < ‖x‖`): Vandermonde cancels the Taylor sum up to order `L`.
    push Not at hx
    have hx_ne : x ≠ 0 := fun h ↦ by simp [h] at hx; linarith
    have hcancel : ∑ j : Fin (2 * L + 2), vandermondeCoeffs L j *
        (discretePoissonConst n * ∑ s ∈ Finset.range (L + 1),
          rpowTaylorCoeff α s * vandermondeNodes L j ^ (2 * s + 1) *
            ‖x‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) = 0 := by
      simp_rw [mul_left_comm (vandermondeCoeffs L _) (discretePoissonConst n), ← Finset.mul_sum]
      have hre : (∑ i : Fin (2 * L + 2), vandermondeCoeffs L i *
          ∑ s ∈ Finset.range (L + 1),
            rpowTaylorCoeff α s * vandermondeNodes L i ^ (2 * s + 1) *
              ‖x‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) =
          ∑ s ∈ Finset.range (L + 1), ∑ i : Fin (2 * L + 2),
            vandermondeCoeffs L i *
              (rpowTaylorCoeff α s * vandermondeNodes L i ^ (2 * s + 1) *
                ‖x‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [hre]
      have hinner : ∀ s ∈ Finset.range (L + 1),
          ∑ j : Fin (2 * L + 2), vandermondeCoeffs L j *
            (rpowTaylorCoeff α s * vandermondeNodes L j ^ (2 * s + 1) *
              ‖x‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) = 0 := by
        intro s hs
        have hs_le : s ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hre2 : (∑ j : Fin (2 * L + 2), vandermondeCoeffs L j *
            (rpowTaylorCoeff α s * vandermondeNodes L j ^ (2 * s + 1) *
              ‖x‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1)))) =
            rpowTaylorCoeff α s * ‖x‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1)) *
              ∑ j : Fin (2 * L + 2),
                vandermondeCoeffs L j * vandermondeNodes L j ^ (2 * s + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hre2, sum_vandermondeCoeffs_mul_pow_eq_zero L (by omega) (by omega), mul_zero]
      rw [Finset.sum_eq_zero hinner, mul_zero]
    have hPsi_eq : vandermondePsi n L x = ∑ j : Fin (2 * L + 2), vandermondeCoeffs L j *
        (contPoissonKernel n (vandermondeNodes L j) x -
          discretePoissonConst n * ∑ s ∈ Finset.range (L + 1),
            rpowTaylorCoeff α s * vandermondeNodes L j ^ (2 * s + 1) *
              ‖x‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hcancel, sub_zero, ← vandermondePsi_def]
    have hfar_le : |vandermondePsi n L x| ≤ C_far * ‖x‖ ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
      rw [hPsi_eq]
      calc
        |∑ j : Fin (2 * L + 2), vandermondeCoeffs L j * _|
          ≤ ∑ j : Fin (2 * L + 2), |vandermondeCoeffs L j * _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (2 * L + 2), |vandermondeCoeffs L j| *
              (C₀ * 2 ^ (2 * L + 3) * ‖x‖ ^ (-((n : ℝ) + 2 * (L : ℝ) + 3))) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            have ha := vandermondeNodes_mem_Icc L j
            have hrem := abs_contPoissonKernel_sub_expansion_le n L
              (by linarith : 0 < vandermondeNodes L j) hx_ne
            have ha_pow : vandermondeNodes L j ^ (2 * L + 3) ≤ (2 : ℝ) ^ (2 * L + 3) :=
              pow_le_pow_left₀ (by linarith) ha.2 _
            have hC₀_nn : 0 ≤ C₀ := by
              have hP : 0 < discretePoissonConst n := by
                rw [discretePoissonConst_def]
                exact div_pos (Real.Gamma_pos_of_pos (by positivity))
                  (Real.rpow_pos_of_pos Real.pi_pos _)
              exact div_nonneg (mul_nonneg hP.le (Finset.prod_nonneg fun m _ ↦ by positivity))
                (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_left
              (hrem.trans (by gcongr)) (abs_nonneg _)
        _ = C_far * ‖x‖ ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
            rw [← Finset.sum_mul]; simp only [C_far]; ring
    have h1x : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
    have hpow_le : ‖x‖ ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) ≤
        (2 : ℝ) ^ (n + 2 * L + 3) * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
      have h1 : (2 * ‖x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) ≤
          (1 + ‖x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) h1x (neg_nonpos.mpr (by positivity))
      rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
      have h2eq : (2 : ℝ) ^ (n + 2 * L + 3) * (2 : ℝ) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) = 1 := by
        rw [← Real.rpow_natCast (2 : ℝ) (n + 2 * L + 3), ← Real.rpow_add (by norm_num)]
        have : ((n + 2 * L + 3 : ℕ) : ℝ) + -((n : ℝ) + 2 * (L : ℝ) + 3) = 0 := by push_cast; ring
        rw [this, Real.rpow_zero]
      calc
        ‖x‖ ^ (-((n : ℝ) + 2 * (L : ℝ) + 3))
          = (2 : ℝ) ^ (n + 2 * L + 3) *
              ((2 : ℝ) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) *
                ‖x‖ ^ (-((n : ℝ) + 2 * (L : ℝ) + 3))) := by
            rw [← mul_assoc, h2eq, one_mul]
        _ ≤ (2 : ℝ) ^ (n + 2 * L + 3) * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hC_ge : C_far * (2 : ℝ) ^ (n + 2 * L + 3) ≤ C := by
      linarith [le_max_right (C_near * 2 ^ (n + 2 * L + 3)) (C_far * 2 ^ (n + 2 * L + 3))]
    have hC_far_nn : 0 ≤ C_far := by
      have hP : 0 < discretePoissonConst n := by
        rw [discretePoissonConst_def]
        exact div_pos (Real.Gamma_pos_of_pos (by positivity))
          (Real.rpow_pos_of_pos Real.pi_pos _)
      have hC₀_nn : 0 ≤ C₀ :=
        div_nonneg (mul_nonneg hP.le (Finset.prod_nonneg fun m _ ↦ by positivity))
          (Nat.cast_nonneg _)
      have hsum_nn : 0 ≤ ∑ j : Fin (2 * L + 2), |vandermondeCoeffs L j| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      positivity
    calc
      |vandermondePsi n L x|
        ≤ C_far * ‖x‖ ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := hfar_le
      _ ≤ C_far * ((2 : ℝ) ^ (n + 2 * L + 3) * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3))) :=
          mul_le_mul_of_nonneg_left hpow_le hC_far_nn
      _ = (C_far * (2 : ℝ) ^ (n + 2 * L + 3)) * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
          ring
      _ ≤ C * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_right hC_ge (by positivity)

/-- Rapid decay of `Φ = Ψ_{1/2} - Ψ_1`. -/
theorem exists_abs_vandermondePhi_le (n L : ℕ) :
    ∃ C > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
      |vandermondePhi n L x| ≤ C * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
  obtain ⟨C, hC, hPsi⟩ := exists_abs_vandermondePsi_le n L
  refine ⟨((2 : ℝ) ^ (n : ℝ) + 1) * C, by positivity, fun x ↦ ?_⟩
  rw [vandermondePhi_eq_dilate_sub]
  have h1 : (1 + ‖(2 : ℝ) • x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) ≤
      (1 + ‖x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
    refine Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg x]) ?_
      (neg_nonpos.mpr (by positivity))
    rw [norm_smul, Real.norm_ofNat]; linarith [norm_nonneg x]
  calc
    |(2 : ℝ) ^ (n : ℝ) * vandermondePsi n L ((2 : ℝ) • x) - vandermondePsi n L x|
      ≤ |(2 : ℝ) ^ (n : ℝ) * vandermondePsi n L ((2 : ℝ) • x)| + |vandermondePsi n L x| :=
        abs_sub _ _
    _ = (2 : ℝ) ^ (n : ℝ) * |vandermondePsi n L ((2 : ℝ) • x)| + |vandermondePsi n L x| := by
        rw [abs_mul, abs_of_pos (by positivity)]
    _ ≤ (2 : ℝ) ^ (n : ℝ) * (C * (1 + ‖(2 : ℝ) • x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3))) +
          C * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hPsi _) (by positivity)) (hPsi x)
    _ ≤ (2 : ℝ) ^ (n : ℝ) * (C * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3))) +
          C * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
        gcongr
    _ = ((2 : ℝ) ^ (n : ℝ) + 1) * C * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by ring

/-- On a finite-dimensional real normed space `E` equipped with an additive Haar measure `μ`,
the polynomial weight `x ↦ (1 + ‖x‖) ^ (-s)` is integrable whenever `Module.finrank ℝ E < s`. -/
theorem integrable_one_add_norm_rpow_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < s) :
    Integrable (fun x : E ↦ (1 + ‖x‖) ^ (-s)) μ := by
  have hint := integrable_rpow_neg_one_add_norm_sq (E := E) (μ := μ) (r := s) hs
  have hs0 : 0 ≤ s := (Nat.cast_nonneg (Module.finrank ℝ E)).trans hs.le
  refine Integrable.mono' hint
    ((continuous_const.add continuous_norm).rpow_const
      (fun x ↦ Or.inl (by dsimp; linarith [norm_nonneg x]))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith [norm_nonneg x]) _)]
  have hsq : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
  have hsq_eq : ((1 + ‖x‖) ^ 2) ^ (-s / 2) = (1 + ‖x‖) ^ (-s) := by
    rw [← Real.rpow_natCast (1 + ‖x‖) 2, ← Real.rpow_mul (by linarith [norm_nonneg x])]
    congr 1; push_cast; ring
  rw [← hsq_eq]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)

private lemma continuous_contPoissonKernel_aux (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Continuous (contPoissonKernel n a) := by
  have hbase : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 + ‖a⁻¹ • x‖ ^ 2) := by fun_prop
  have hrpow : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖a⁻¹ • x‖ ^ 2) ^ (-(((n : ℝ) + 1) / 2))) :=
    hbase.rpow_const fun x ↦ Or.inl (by positivity)
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      discretePoissonConst n * a ^ (-(n : ℝ)) *
        (1 + ‖a⁻¹ • x‖ ^ 2) ^ (-(((n : ℝ) + 1) / 2))) :=
    continuous_const.mul hrpow
  exact hcont.congr fun x ↦ (contPoissonKernel_eq_rpow_one_add n ha x).symm

theorem continuous_vandermondePsi (n L : ℕ) : Continuous (vandermondePsi n L) := by
  have hP : ∀ j : Fin (2 * L + 2), Continuous (contPoissonKernel n (vandermondeNodes L j)) :=
    fun j ↦ continuous_contPoissonKernel_aux n (vandermondeNodes_pos L j)
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ j : Fin (2 * L + 2),
        vandermondeCoeffs L j * contPoissonKernel n (vandermondeNodes L j) x) := by
    fun_prop
  exact hcont.congr fun x ↦ (vandermondePsi_def n L x).symm

theorem continuous_vandermondePhi (n L : ℕ) : Continuous (vandermondePhi n L) := by
  have hPsi := continuous_vandermondePsi n L
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      (2 : ℝ) ^ (n : ℝ) * vandermondePsi n L ((2 : ℝ) • x) - vandermondePsi n L x) := by
    fun_prop
  exact hcont.congr fun x ↦ (vandermondePhi_eq_dilate_sub n L x).symm

theorem integrable_norm_pow_mul_vandermondePsi (n L d : ℕ) (hd : d ≤ 2 * L + 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ d * |vandermondePsi n L x|) := by
  obtain ⟨C, hC, hdec⟩ := exists_abs_vandermondePsi_le n L
  have hbase := integrable_one_add_norm_rpow_neg (E := EuclideanSpace ℝ (Fin n)) (μ := volume)
    (s := (n : ℝ) + 1) (by rw [finrank_euclideanSpace_fin]; linarith)
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x‖ ^ d * |vandermondePsi n L x|) volume :=
    ((continuous_norm.pow d).mul (continuous_vandermondePsi n L).abs).aestronglyMeasurable
  refine Integrable.mono' (hbase.const_mul C) hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : ‖x‖ ^ d ≤ (1 + ‖x‖) ^ (d : ℝ) := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (norm_nonneg x) (by linarith) d
  calc
    ‖x‖ ^ d * |vandermondePsi n L x|
      ≤ (1 + ‖x‖) ^ (d : ℝ) * (C * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3))) :=
        mul_le_mul h1 (hdec x) (abs_nonneg _) (by positivity)
    _ = C * (1 + ‖x‖) ^ ((d : ℝ) + -((n : ℝ) + 2 * (L : ℝ) + 3)) := by
        rw [← mul_assoc, mul_comm ((1 + ‖x‖) ^ (d : ℝ)) C, mul_assoc,
          ← Real.rpow_add (by linarith [norm_nonneg x])]
    _ ≤ C * (1 + ‖x‖) ^ (-((n : ℝ) + 1)) := by
        refine mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) ?_) hC.le
        have hd' : (d : ℝ) ≤ 2 * (L : ℝ) + 2 := by exact_mod_cast hd
        linarith

theorem integrable_norm_pow_mul_vandermondePhi (n L d : ℕ) (hd : d ≤ 2 * L + 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ d * |vandermondePhi n L x|) := by
  obtain ⟨C, hC, hdec⟩ := exists_abs_vandermondePhi_le n L
  have hbase := integrable_one_add_norm_rpow_neg (E := EuclideanSpace ℝ (Fin n)) (μ := volume)
    (s := (n : ℝ) + 1) (by rw [finrank_euclideanSpace_fin]; linarith)
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x‖ ^ d * |vandermondePhi n L x|) volume :=
    ((continuous_norm.pow d).mul (continuous_vandermondePhi n L).abs).aestronglyMeasurable
  refine Integrable.mono' (hbase.const_mul C) hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : ‖x‖ ^ d ≤ (1 + ‖x‖) ^ (d : ℝ) := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (norm_nonneg x) (by linarith) d
  calc
    ‖x‖ ^ d * |vandermondePhi n L x|
      ≤ (1 + ‖x‖) ^ (d : ℝ) * (C * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3))) :=
        mul_le_mul h1 (hdec x) (abs_nonneg _) (by positivity)
    _ = C * (1 + ‖x‖) ^ ((d : ℝ) + -((n : ℝ) + 2 * (L : ℝ) + 3)) := by
        rw [← mul_assoc, mul_comm ((1 + ‖x‖) ^ (d : ℝ)) C, mul_assoc,
          ← Real.rpow_add (by linarith [norm_nonneg x])]
    _ ≤ C * (1 + ‖x‖) ^ (-((n : ℝ) + 1)) := by
        refine mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) ?_) hC.le
        have hd' : (d : ℝ) ≤ 2 * (L : ℝ) + 2 := by exact_mod_cast hd
        linarith

/-! ### 2. Vanishing Moments of `Ψ` and `Φ` via Annulus Scaling -/

/-- For a function `h` homogeneous of degree `k - n` with `k ≠ 0`, its annulus integral
`G(t) = ∫_{t ≤ ‖u‖ < 1} h(u) du` satisfies `G(t) = c * (t^k - 1)` for all `t ∈ (0, 1]`. -/
private lemma integral_annulus_homogeneous {n : ℕ} {k : ℝ} (hk : k ≠ 0)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (hmeas : AEStronglyMeasurable h volume)
    (hbdd : ∃ M : ℝ, ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → |h u| ≤ M * ‖u‖ ^ (k - (n : ℝ)))
    (hhom : ∀ (r : ℝ), 0 < r → ∀ u : EuclideanSpace ℝ (Fin n),
      h (r • u) = r ^ (k - (n : ℝ)) * h u) :
    ∃ γ : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (∫ u in ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ ball 0 t, h u) =
        γ * (t ^ k - 1) := by
  -- Integrability on any annulus `A(a, b) = ball 0 b \ ball 0 a` with `0 < a ≤ b`.
  have hint_ann : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      IntegrableOn h (ball (0 : EuclideanSpace ℝ (Fin n)) b \ ball 0 a) volume := by
    intro a b ha hab
    obtain ⟨M, hM⟩ := hbdd
    have hfin : volume (ball (0 : EuclideanSpace ℝ (Fin n)) b \ ball 0 a) < ⊤ :=
      (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
    have hbound : ∃ C : ℝ, ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin n)) b \ ball 0 a, ‖h u‖ ≤ C := by
      refine ⟨max (|M| * a ^ (k - (n : ℝ))) (|M| * b ^ (k - (n : ℝ))), fun u hu ↦ ?_⟩
      have hge : a ≤ ‖u‖ := by
        have := hu.2; rw [mem_ball, dist_zero_right, not_lt] at this; exact this
      have hlt : ‖u‖ < b := by
        have := hu.1; rw [mem_ball, dist_zero_right] at this; exact this
      have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hge; linarith
      rw [Real.norm_eq_abs]
      have h1 : |h u| ≤ |M| * ‖u‖ ^ (k - (n : ℝ)) :=
        (hM u hu_ne).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity))
      by_cases hkn : 0 ≤ k - (n : ℝ)
      · exact h1.trans ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg u) hlt.le hkn) (abs_nonneg M)).trans (le_max_right _ _))
      · push Not at hkn
        exact h1.trans ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos ha hge hkn.le) (abs_nonneg M)).trans (le_max_left _ _))
    obtain ⟨C, hC⟩ := hbound
    exact (integrableOn_const (hs := hfin.ne)).mono' hmeas.restrict
      ((ae_restrict_iff' (measurableSet_ball.diff measurableSet_ball)).mpr
        (Filter.Eventually.of_forall hC))
  -- Scaling identity: `∫_{r*a ≤ ‖y‖ < r*b} h(y) dy = r^k * ∫_{a ≤ ‖u‖ < b} h(u) du`.
  have hscale : ∀ {r a b : ℝ}, 0 < r → 0 < a → a ≤ b →
      (∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (r * b) \ ball 0 (r * a), h y) =
        r ^ k * ∫ u in ball (0 : EuclideanSpace ℝ (Fin n)) b \ ball 0 a, h u := by
    intro r a b hr ha hab
    have hind : (ball (0 : EuclideanSpace ℝ (Fin n)) (r * b) \ ball 0 (r * a)).indicator h =
        fun y ↦ (ball (0 : EuclideanSpace ℝ (Fin n)) b \ ball 0 a).indicator
          (fun u ↦ h (r • u)) (r⁻¹ • y) := by
      funext y
      by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (r * b) \ ball 0 (r * a)
      · have hy' : r⁻¹ • y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) b \ ball 0 a := by
          simp only [Set.mem_sdiff, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hr] at hy ⊢
          exact ⟨(inv_mul_lt_iff₀ hr).mpr hy.1, fun hlt ↦ hy.2 ((inv_mul_lt_iff₀ hr).mp hlt)⟩
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy', smul_inv_smul₀ hr.ne']
      · have hy' : r⁻¹ • y ∉ ball (0 : EuclideanSpace ℝ (Fin n)) b \ ball 0 a := by
          intro hmem
          apply hy
          simp only [Set.mem_sdiff, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hr] at hmem ⊢
          exact ⟨(inv_mul_lt_iff₀ hr).mp hmem.1, fun hlt ↦ hmem.2 ((inv_mul_lt_iff₀ hr).mpr hlt)⟩
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
    rw [← integral_indicator (measurableSet_ball.diff measurableSet_ball), hind,
      Measure.integral_comp_inv_smul_of_nonneg (μ := volume) _ hr.le, finrank_euclideanSpace_fin,
      smul_eq_mul, integral_indicator (measurableSet_ball.diff measurableSet_ball)]
    have hfun : (fun u ↦ h (r • u)) = fun u ↦ r ^ (k - (n : ℝ)) * h u := funext (hhom r hr)
    rw [hfun, integral_const_mul, ← mul_assoc, ← Real.rpow_natCast r n, ← Real.rpow_add hr]
    congr 2; ring
  let G : ℝ → ℝ := fun t ↦ ∫ u in ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ ball 0 t, h u
  -- Functional equation `G(t₁ * t₂) = t₁ ^ k * G(t₂) + G(t₁)` for `t₁, t₂ ∈ (0, 1]`.
  have hfeq : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ ≤ 1 → 0 < t₂ → t₂ ≤ 1 →
      G (t₁ * t₂) = t₁ ^ k * G t₂ + G t₁ := by
    intro t₁ t₂ ht₁ h1t₁ ht₂ h1t₂
    have hunion : ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ ball 0 (t₁ * t₂) =
        (ball 0 t₁ \ ball 0 (t₁ * t₂)) ∪ (ball 0 1 \ ball 0 t₁) := by
      ext u
      simp only [Set.mem_sdiff, mem_union, mem_ball, dist_zero_right]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hu : ‖u‖ < t₁
        · exact Or.inl ⟨hu, h2⟩
        · exact Or.inr ⟨h1, hu⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨lt_of_lt_of_le h1 h1t₁, h2⟩
        · exact ⟨h1, fun hlt ↦ h2 (lt_of_lt_of_le hlt (by nlinarith))⟩
    have hdisj : Disjoint (ball (0 : EuclideanSpace ℝ (Fin n)) t₁ \ ball 0 (t₁ * t₂))
        (ball 0 1 \ ball 0 t₁) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
    change (∫ u in ball 0 1 \ ball 0 (t₁ * t₂), h u) = _
    rw [hunion, setIntegral_union hdisj (measurableSet_ball.diff measurableSet_ball)
      (hint_ann (mul_pos ht₁ ht₂) (by nlinarith)) (hint_ann ht₁ h1t₁)]
    have hsc := hscale (r := t₁) (a := t₂) (b := 1) ht₁ ht₂ h1t₂
    rw [mul_one] at hsc
    rw [hsc]
  have hhalf_ne : (1 / 2 : ℝ) ^ k - 1 ≠ 0 := by
    intro heq
    have h1 : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (0 : ℝ) := by simpa using sub_eq_zero.mp heq
    exact hk (Real.rpow_right_inj (by norm_num) (by norm_num) |>.mp h1)
  refine ⟨G (1 / 2) / ((1 / 2 : ℝ) ^ k - 1), fun t ht ht1 ↦ ?_⟩
  have h1 := hfeq ht ht1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have h2 := hfeq (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) ht ht1
  rw [mul_comm t (1 / 2)] at h1
  have hlin : ((1 / 2 : ℝ) ^ k - 1) * G t = G (1 / 2) * (t ^ k - 1) := by linarith
  have hdiv : G t = G (1 / 2) / ((1 / 2 : ℝ) ^ k - 1) * (t ^ k - 1) := by
    field_simp [hhalf_ne]; linarith
  exact hdiv

private def monomialProd {n d : ℕ} (ι : Fin d → Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin d, x.ofLp (ι i)

private lemma continuous_monomialProd {n d : ℕ} (ι : Fin d → Fin n) :
    Continuous (monomialProd ι) := by
  unfold monomialProd
  fun_prop

private lemma abs_monomialProd_le {n d : ℕ} (ι : Fin d → Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    |monomialProd ι x| ≤ ‖x‖ ^ d := by
  simp only [monomialProd, Finset.abs_prod]
  have haux : ∀ s : Finset (Fin d), ∏ i ∈ s, |x.ofLp (ι i)| ≤ ∏ _i ∈ s, ‖x‖ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact mul_le_mul
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (ι a))
        ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg x)
  exact (haux Finset.univ).trans_eq (by simp)

private lemma monomialProd_smul {n d : ℕ} (ι : Fin d → Fin n) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    monomialProd ι (a • x) = a ^ d * monomialProd ι x := by
  simp [monomialProd, Finset.prod_mul_distrib]

private lemma integrableOn_ball_monomialProd_mul_poisson (n : ℕ) {d : ℕ} (ι : Fin d → Fin n)
    {a : ℝ} (ha : 0 < a) (B : ℝ) :
    IntegrableOn (fun x ↦ monomialProd ι x * contPoissonKernel n a x)
      (ball (0 : EuclideanSpace ℝ (Fin n)) B) volume :=
  (((continuous_monomialProd ι).mul
    (continuous_contPoissonKernel_aux n ha)).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) B)).mono_set ball_subset_closedBall

private lemma integral_ball_monomialProd_mul_vandermondePsi_eq (n L : ℕ) {d : ℕ}
    (hd₁ : 1 ≤ d) (hd₂ : d ≤ 2 * L + 1) (ι : Fin d → Fin n) {R : ℝ} (hR_pos : 0 < R) :
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
      monomialProd ι x * vandermondePsi n L x) =
      -∑ j : Fin (2 * L + 2), vandermondeCoeffs L j * vandermondeNodes L j ^ d *
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 (R / vandermondeNodes L j),
          monomialProd ι y * contPoissonKernel n 1 y := by
  have h1 : (fun x ↦ monomialProd ι x * vandermondePsi n L x) =
      fun x ↦ ∑ j : Fin (2 * L + 2), vandermondeCoeffs L j *
        (monomialProd ι x * contPoissonKernel n (vandermondeNodes L j) x) := by
    funext x; simp only [vandermondePsi_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, integral_finsetSum _ fun j _ ↦
    (integrableOn_ball_monomialProd_mul_poisson n ι (vandermondeNodes_pos L j) R).const_mul _]
  have hterm : ∀ j : Fin (2 * L + 2),
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        vandermondeCoeffs L j *
          (monomialProd ι x * contPoissonKernel n (vandermondeNodes L j) x)) =
        vandermondeCoeffs L j * vandermondeNodes L j ^ d *
          ((∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R,
              monomialProd ι y * contPoissonKernel n 1 y) -
            ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 (R / vandermondeNodes L j),
              monomialProd ι y * contPoissonKernel n 1 y) := by
    intro j
    set a : ℝ := vandermondeNodes L j
    have ha_pos : 0 < a := vandermondeNodes_pos L j
    have ha_ge1 : 1 ≤ a := (vandermondeNodes_mem_Icc L j).1
    rw [integral_const_mul]
    have hscale_j : (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        monomialProd ι x * contPoissonKernel n a x) =
        a ^ d * ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (R / a),
          monomialProd ι y * contPoissonKernel n 1 y := by
      have hind : (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
          (fun x ↦ monomialProd ι x * contPoissonKernel n a x) =
          fun x ↦ (ball (0 : EuclideanSpace ℝ (Fin n)) (R / a)).indicator
            (fun y ↦ monomialProd ι (a • y) * contPoissonKernel n a (a • y)) (a⁻¹ • x) := by
        funext x
        by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
        · have hx' : a⁻¹ • x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R / a) := by
            simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos ha_pos] at hx ⊢
            rw [inv_mul_lt_iff₀ ha_pos]; linarith [mul_div_cancel₀ R ha_pos.ne']
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', smul_inv_smul₀ ha_pos.ne']
        · have hx' : a⁻¹ • x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) (R / a) := by
            intro hmem; apply hx
            simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos ha_pos] at hmem ⊢
            rw [inv_mul_lt_iff₀ ha_pos] at hmem
            linarith [mul_div_cancel₀ R ha_pos.ne']
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
      rw [← integral_indicator measurableSet_ball, hind,
        Measure.integral_comp_inv_smul_of_nonneg (μ := volume) _ ha_pos.le,
        finrank_euclideanSpace_fin, smul_eq_mul, integral_indicator measurableSet_ball]
      have hkern_sc : ∀ y, contPoissonKernel n a (a • y) =
          a ^ (-(n : ℝ)) * contPoissonKernel n 1 y := fun y ↦ by
        rw [contPoissonKernel_eq_rpow_one_add n ha_pos,
          contPoissonKernel_eq_rpow_one_add n zero_lt_one, inv_smul_smul₀ ha_pos.ne']
        simp; ring
      have hfun : (fun y ↦ monomialProd ι (a • y) * contPoissonKernel n a (a • y)) =
          fun y ↦ (a ^ d * a ^ (-(n : ℝ))) * (monomialProd ι y * contPoissonKernel n 1 y) := by
        funext y; rw [monomialProd_smul, hkern_sc]; ring
      rw [hfun, integral_const_mul, ← mul_assoc,
        show a ^ n * (a ^ d * a ^ (-(n : ℝ))) = a ^ d by
          rw [← Real.rpow_natCast a n, mul_left_comm, ← Real.rpow_add ha_pos,
            add_neg_cancel, Real.rpow_zero, mul_one]]
    rw [hscale_j]
    have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) (R / a) ⊆ ball 0 R :=
      ball_subset_ball (div_le_self hR_pos.le ha_ge1)
    have hsplit := setIntegral_union disjoint_sdiff_self_right
      (measurableSet_ball.diff measurableSet_ball)
      ((integrableOn_ball_monomialProd_mul_poisson n ι zero_lt_one R).mono_set hsub)
      ((integrableOn_ball_monomialProd_mul_poisson n ι zero_lt_one R).mono_set sdiff_subset)
    rw [Set.union_sdiff_cancel hsub] at hsplit
    rw [← mul_assoc]
    congr 1
    linarith
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_vandermondeCoeffs_mul_pow_eq_zero L hd₁ hd₂, zero_mul, zero_sub]

private lemma sum_annulus_homogeneous_eq_zero (n L : ℕ) {d : ℕ}
    (hd₁ : 1 ≤ d) (hd₂ : d ≤ 2 * L + 1) (heven : Even d) (ι : Fin d → Fin n)
    {R : ℝ} (hR_pos : 0 < R) {s : ℕ} (hs_le : s ≤ L) :
    ∑ j : Fin (2 * L + 2), vandermondeCoeffs L j * vandermondeNodes L j ^ d *
      (∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 (R / vandermondeNodes L j),
        monomialProd ι y * ‖y‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) = 0 := by
  set k : ℝ := (d : ℝ) - 2 * (s : ℝ) - 1
  have hk : k ≠ 0 := by
    intro h0
    obtain ⟨r, hr⟩ := heven
    have hint_eq : ((d : ℤ) - 2 * (s : ℤ) - 1 : ℤ) = 0 := by
      have : (((d : ℤ) - 2 * (s : ℤ) - 1 : ℤ) : ℝ) = 0 := by push_cast; exact h0
      exact_mod_cast this
    omega
  obtain ⟨γ, hγ⟩ := integral_annulus_homogeneous (n := n) (k := k) hk
    (fun u ↦ monomialProd ι u * ‖u‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1)))
    ((continuous_monomialProd ι).aestronglyMeasurable.mul
      (continuous_norm.measurable.pow_const _).aestronglyMeasurable)
    (⟨1, fun u hu ↦ by
      have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
      rw [one_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hnu _)]
      calc
        |monomialProd ι u| * ‖u‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))
          ≤ ‖u‖ ^ d * ‖u‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (abs_monomialProd_le ι u) (by positivity)
        _ = ‖u‖ ^ (k - (n : ℝ)) := by
            rw [← Real.rpow_natCast ‖u‖ d, ← Real.rpow_add hnu]
            congr 1; simp only [k]; ring⟩)
    (fun a ha u ↦ by
      by_cases hu : u = 0
      · subst hu
        obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp (by omega : 0 < d)
        have h0 : monomialProd ι 0 = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) rfl
        rw [smul_zero, h0, zero_mul, mul_zero]
      · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
        rw [monomialProd_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
          Real.mul_rpow ha.le hnu.le, ← Real.rpow_natCast a d]
        calc
          a ^ (d : ℝ) * monomialProd ι u * (a ^ (-((n : ℝ) + 2 * (s : ℝ) + 1)) *
              ‖u‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1)))
            = (a ^ (d : ℝ) * a ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) *
                (monomialProd ι u * ‖u‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) := by ring
          _ = a ^ (k - (n : ℝ)) *
                (monomialProd ι u * ‖u‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) := by
              rw [← Real.rpow_add ha]; congr 2; simp only [k]; ring)
  have hsc_j : ∀ j : Fin (2 * L + 2),
      (∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 (R / vandermondeNodes L j),
        monomialProd ι y * ‖y‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) =
        R ^ k * γ * ((vandermondeNodes L j) ^ (-k) - 1) := by
    intro j
    set a : ℝ := vandermondeNodes L j
    have ha_pos : 0 < a := vandermondeNodes_pos L j
    have ha_ge1 : 1 ≤ a := (vandermondeNodes_mem_Icc L j).1
    have hind : (ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 (R / a)).indicator
        (fun y ↦ monomialProd ι y * ‖y‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) =
        fun y ↦ (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ ball 0 a⁻¹).indicator
          (fun u ↦ monomialProd ι (R • u) * ‖R • u‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1)))
          (R⁻¹ • y) := by
      funext y
      by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 (R / a)
      · have hy' : R⁻¹ • y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ ball 0 a⁻¹ := by
          simp only [Set.mem_sdiff, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos hR_pos] at hy ⊢
          rw [inv_mul_lt_iff₀ hR_pos, inv_mul_lt_iff₀ hR_pos, mul_one, ← div_eq_mul_inv]
          exact hy
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy', smul_inv_smul₀ hR_pos.ne']
      · have hy' : R⁻¹ • y ∉ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ ball 0 a⁻¹ := by
          intro hmem; apply hy
          simp only [Set.mem_sdiff, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos hR_pos] at hmem ⊢
          rw [inv_mul_lt_iff₀ hR_pos, inv_mul_lt_iff₀ hR_pos, mul_one, ← div_eq_mul_inv] at hmem
          exact hmem
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
    rw [← integral_indicator (measurableSet_ball.diff measurableSet_ball), hind,
      Measure.integral_comp_inv_smul_of_nonneg (μ := volume) _ hR_pos.le,
      finrank_euclideanSpace_fin, smul_eq_mul,
      integral_indicator (measurableSet_ball.diff measurableSet_ball)]
    have hfun : (fun u ↦ monomialProd ι (R • u) * ‖R • u‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) =
        fun u ↦ (R ^ d * R ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) *
          (monomialProd ι u * ‖u‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) := by
      funext u
      rw [monomialProd_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos,
        Real.mul_rpow hR_pos.le (norm_nonneg u)]
      ring
    rw [hfun, integral_const_mul, hγ a⁻¹ (inv_pos.mpr ha_pos) (inv_le_one_of_one_le₀ ha_ge1),
      Real.inv_rpow ha_pos.le, ← Real.rpow_neg ha_pos.le, ← mul_assoc, ← mul_assoc]
    have hRpow : R ^ n * (R ^ d * R ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) = R ^ k := by
      rw [← Real.rpow_natCast R n, ← Real.rpow_natCast R d, ← Real.rpow_add hR_pos,
        ← Real.rpow_add hR_pos]
      congr 1; simp only [k]; ring
    rw [hRpow]
  simp_rw [hsc_j]
  have hre : (∑ j : Fin (2 * L + 2), vandermondeCoeffs L j * vandermondeNodes L j ^ d *
      (R ^ k * γ * ((vandermondeNodes L j) ^ (-k) - 1))) =
      R ^ k * γ * ((∑ j : Fin (2 * L + 2),
          vandermondeCoeffs L j * vandermondeNodes L j ^ (2 * s + 1)) -
        ∑ j : Fin (2 * L + 2), vandermondeCoeffs L j * vandermondeNodes L j ^ d) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ha_pos : 0 < vandermondeNodes L j := vandermondeNodes_pos L j
    have hpow : vandermondeNodes L j ^ d * (vandermondeNodes L j) ^ (-k) =
        vandermondeNodes L j ^ (2 * s + 1) := by
      rw [← Real.rpow_natCast _ d, ← Real.rpow_natCast _ (2 * s + 1),
        ← Real.rpow_add ha_pos]
      congr 1; simp only [k]; push_cast; ring
    calc
      vandermondeCoeffs L j * vandermondeNodes L j ^ d *
          (R ^ k * γ * (vandermondeNodes L j ^ (-k) - 1))
        = R ^ k * γ * (vandermondeCoeffs L j *
            (vandermondeNodes L j ^ d * vandermondeNodes L j ^ (-k))) -
            R ^ k * γ * (vandermondeCoeffs L j * vandermondeNodes L j ^ d) := by ring
      _ = R ^ k * γ * (vandermondeCoeffs L j * vandermondeNodes L j ^ (2 * s + 1)) -
            R ^ k * γ * (vandermondeCoeffs L j * vandermondeNodes L j ^ d) := by rw [hpow]
  rw [hre, sum_vandermondeCoeffs_mul_pow_eq_zero L (by omega) (by omega),
    sum_vandermondeCoeffs_mul_pow_eq_zero L hd₁ hd₂, sub_self, mul_zero]

private lemma abs_integral_annulus_monomialProd_mul_rem_le (n L : ℕ) {d : ℕ}
    (hd₂ : d ≤ 2 * L + 1) (ι : Fin d → Fin n) {R : ℝ} (hR : 2 ≤ R) (j : Fin (2 * L + 2)) :
    |∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 (R / vandermondeNodes L j),
      monomialProd ι y * (contPoissonKernel n 1 y - discretePoissonConst n *
        ∑ s ∈ Finset.range (L + 1),
          rpowTaylorCoeff (((n : ℝ) + 1) / 2) s * ‖y‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1)))| ≤
      (discretePoissonConst n *
          (∏ m ∈ Finset.range (L + 1), (((n : ℝ) + 1) / 2 + (m : ℝ))) /
          (L.factorial : ℝ)) *
        (2 : ℝ) ^ (n + 2 * L + 3 - d) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        R ^ ((d : ℝ) - 2 * (L : ℝ) - 3) := by
  have hR_pos : 0 < R := by linarith
  have ha := vandermondeNodes_mem_Icc L j
  set S := ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 (R / vandermondeNodes L j)
  set C₀ : ℝ := discretePoissonConst n *
    (∏ m ∈ Finset.range (L + 1), (((n : ℝ) + 1) / 2 + (m : ℝ))) / (L.factorial : ℝ)
  have hC₀_nn : 0 ≤ C₀ := by
    have hP : 0 < discretePoissonConst n := by
      rw [discretePoissonConst_def]
      exact div_pos (Real.Gamma_pos_of_pos (by positivity))
        (Real.rpow_pos_of_pos Real.pi_pos _)
    exact div_nonneg (mul_nonneg hP.le (Finset.prod_nonneg fun m _ ↦ by positivity))
      (Nat.cast_nonneg _)
  have hpt : ∀ y ∈ S,
      ‖monomialProd ι y * (contPoissonKernel n 1 y - discretePoissonConst n *
        ∑ s ∈ Finset.range (L + 1),
          rpowTaylorCoeff (((n : ℝ) + 1) / 2) s * ‖y‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1)))‖ ≤
        C₀ * (R / 2) ^ ((d : ℝ) - (n : ℝ) - 2 * (L : ℝ) - 3) := by
    intro y hy
    have hge : R / 2 ≤ ‖y‖ := by
      have h1 : R / vandermondeNodes L j ≤ ‖y‖ := by
        have := hy.2; rw [mem_ball, dist_zero_right, not_lt] at this; exact this
      exact (div_le_div_of_nonneg_left hR_pos.le (by linarith) ha.2).trans h1
    have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hge; linarith
    have hR0_y := abs_contPoissonKernel_sub_expansion_le n L zero_lt_one hy_ne
    simp only [one_pow, mul_one] at hR0_y
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |monomialProd ι y| * |_|
        ≤ ‖y‖ ^ d * (C₀ * ‖y‖ ^ (-((n : ℝ) + 2 * (L : ℝ) + 3))) :=
          mul_le_mul (abs_monomialProd_le ι y) hR0_y (abs_nonneg _) (by positivity)
      _ = C₀ * ‖y‖ ^ ((d : ℝ) - (n : ℝ) - 2 * (L : ℝ) - 3) := by
          rw [← Real.rpow_natCast ‖y‖ d, mul_left_comm,
            ← Real.rpow_add (norm_pos_iff.mpr hy_ne)]
          congr 2; ring
      _ ≤ C₀ * (R / 2) ^ ((d : ℝ) - (n : ℝ) - 2 * (L : ℝ) - 3) := by
          refine mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by linarith) hge ?_) hC₀_nn
          have hd' : (d : ℝ) ≤ 2 * (L : ℝ) + 1 := by exact_mod_cast hd₂
          linarith [Nat.cast_nonneg (α := ℝ) n]
  have hvol_S : volume.real S ≤
      R ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    have hfinB : volume (ball (0 : EuclideanSpace ℝ (Fin n)) R) ≠ ⊤ :=
      (measure_ball_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin n))) (r := R)).ne
    have h1 : volume.real S ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) :=
      measureReal_mono sdiff_subset hfinB
    have hball : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) =
        R ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      simp only [measureReal_def,
        Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin n)) hR_pos,
        finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ R ^ n)]
    exact h1.trans_eq hball
  have hnorm_le := norm_setIntegral_le_of_norm_le_const (hs :=
    (measure_mono sdiff_subset).trans_lt
      (measure_ball_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin n))) (r := R))) hpt
  rw [Real.norm_eq_abs] at hnorm_le
  calc
    |∫ y in S, _|
      ≤ C₀ * (R / 2) ^ ((d : ℝ) - (n : ℝ) - 2 * (L : ℝ) - 3) * volume.real S := hnorm_le
    _ ≤ C₀ * (R / 2) ^ ((d : ℝ) - (n : ℝ) - 2 * (L : ℝ) - 3) *
          (R ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
        mul_le_mul_of_nonneg_left hvol_S (by positivity)
    _ = C₀ * (2 : ℝ) ^ (n + 2 * L + 3 - d) *
          volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          R ^ ((d : ℝ) - 2 * (L : ℝ) - 3) := by
        rw [Real.div_rpow hR_pos.le (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        have h2pow : (2 : ℝ) ^ (-((d : ℝ) - (n : ℝ) - 2 * (L : ℝ) - 3)) =
            (2 : ℝ) ^ (n + 2 * L + 3 - d) := by
          rw [← Real.rpow_natCast (2 : ℝ) (n + 2 * L + 3 - d)]
          congr 1
          have hle : d ≤ n + 2 * L + 3 := by omega
          rw [Nat.cast_sub hle]; push_cast; ring
        have hRpow : R ^ ((d : ℝ) - (n : ℝ) - 2 * (L : ℝ) - 3) * R ^ n =
            R ^ ((d : ℝ) - 2 * (L : ℝ) - 3) := by
          rw [← Real.rpow_natCast R n, ← Real.rpow_add hR_pos]; congr 1; ring
        rw [h2pow]
        calc
          C₀ * (R ^ ((d : ℝ) - (n : ℝ) - 2 * (L : ℝ) - 3) *
              (2 : ℝ) ^ (n + 2 * L + 3 - d)) *
              (R ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
            = C₀ * (2 : ℝ) ^ (n + 2 * L + 3 - d) *
                volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
                (R ^ ((d : ℝ) - (n : ℝ) - 2 * (L : ℝ) - 3) * R ^ n) := by ring
          _ = C₀ * (2 : ℝ) ^ (n + 2 * L + 3 - d) *
                volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
                R ^ ((d : ℝ) - 2 * (L : ℝ) - 3) := by rw [hRpow]

/-- Vanishing moments of `Ψ`: `∫ (∏ i, x_{ι i}) * Ψ(x) dx = 0` for all `1 ≤ d ≤ 2L + 1`. -/
theorem integral_monomial_mul_vandermondePsi_eq_zero (n L : ℕ) {d : ℕ}
    (hd₁ : 1 ≤ d) (hd₂ : d ≤ 2 * L + 1) (ι : Fin d → Fin n) :
    ∫ x : EuclideanSpace ℝ (Fin n),
      (∏ i : Fin d, x.ofLp (ι i)) * vandermondePsi n L x = 0 := by
  change ∫ x : EuclideanSpace ℝ (Fin n), monomialProd ι x * vandermondePsi n L x = 0
  -- Case 1: `d` odd — immediate from evenness `Ψ(-x) = Ψ(x)`.
  by_cases hodd : Odd d
  · have hneg : (∫ x : EuclideanSpace ℝ (Fin n), monomialProd ι x * vandermondePsi n L x) =
        -(∫ x : EuclideanSpace ℝ (Fin n), monomialProd ι x * vandermondePsi n L x) := by
      have h1 := integral_neg_eq_self (μ := volume)
        (fun x : EuclideanSpace ℝ (Fin n) ↦ monomialProd ι x * vandermondePsi n L x)
      conv_lhs => rw [← h1]
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      have hqn : monomialProd ι (-x) = -monomialProd ι x := by
        have := monomialProd_smul ι (-1) x
        rw [neg_one_smul, hodd.neg_one_pow] at this
        linarith
      dsimp only
      rw [hqn, vandermondePsi_neg]; ring
    linarith
  -- Case 2: `d` even (`d = 2 * r`, `1 ≤ r ≤ L`).
  · rw [Nat.not_odd_iff_even] at hodd
    have hqPsi_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        monomialProd ι x * vandermondePsi n L x) := by
      refine (integrable_norm_pow_mul_vandermondePsi n L d (by omega)).mono' ?_
        (Filter.Eventually.of_forall fun x ↦ ?_)
      · exact (continuous_monomialProd ι).aestronglyMeasurable.mul
          (integrable_vandermondePsi n L).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_monomialProd_le ι x) (abs_nonneg _)
    have htend : Tendsto (fun R : ℝ ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        monomialProd ι x * vandermondePsi n L x) atTop
        (𝓝 (∫ x : EuclideanSpace ℝ (Fin n), monomialProd ι x * vandermondePsi n L x)) := by
      have hset : ∀ R : ℝ,
          (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
            monomialProd ι x * vandermondePsi n L x) =
            ∫ x, (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
              (fun y ↦ monomialProd ι y * vandermondePsi n L y) x := fun R ↦
        (integral_indicator measurableSet_ball).symm
      simp_rw [hset]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x ↦ |monomialProd ι x * vandermondePsi n L x|)
        (Filter.Eventually.of_forall fun R ↦
          hqPsi_int.aestronglyMeasurable.indicator measurableSet_ball)
        (Filter.Eventually.of_forall fun R ↦ Filter.Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
          · simp [hx]
          · simp only [Set.indicator_of_notMem hx, norm_zero, abs_nonneg])
        hqPsi_int.abs
        (Filter.Eventually.of_forall fun x ↦ ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ‖x‖] with R hR
      rw [Set.indicator_of_mem (by simpa [mem_ball, dist_zero_right] using hR)]
    set α : ℝ := ((n : ℝ) + 1) / 2
    set C₀ : ℝ := discretePoissonConst n *
      (∏ m ∈ Finset.range (L + 1), (α + (m : ℝ))) / (L.factorial : ℝ)
    set C_rem : ℝ := (∑ j : Fin (2 * L + 2), |vandermondeCoeffs L j| * (2 : ℝ) ^ d) *
      C₀ * (2 : ℝ) ^ (n + 2 * L + 3 - d) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    have hball_rem : ∀ R : ℝ, 2 ≤ R →
        |∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
          monomialProd ι x * vandermondePsi n L x| ≤
          C_rem * R ^ ((d : ℝ) - 2 * (L : ℝ) - 3) := by
      intro R hR
      have hR_pos : 0 < R := by linarith
      rw [integral_ball_monomialProd_mul_vandermondePsi_eq n L hd₁ hd₂ ι hR_pos, abs_neg]
      let R₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
        contPoissonKernel n 1 y - discretePoissonConst n *
          ∑ s ∈ Finset.range (L + 1),
            rpowTaylorCoeff α s * ‖y‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))
      have hdecomp_j : ∀ j : Fin (2 * L + 2),
          (∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 (R / vandermondeNodes L j),
            monomialProd ι y * contPoissonKernel n 1 y) =
            (∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 (R / vandermondeNodes L j),
              monomialProd ι y * R₀ y) +
            discretePoissonConst n * ∑ s ∈ Finset.range (L + 1), rpowTaylorCoeff α s *
              ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 (R / vandermondeNodes L j),
                monomialProd ι y * ‖y‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1)) := by
        intro j
        set S := ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 (R / vandermondeNodes L j)
        have hRa_pos : 0 < R / vandermondeNodes L j := div_pos hR_pos (vandermondeNodes_pos L j)
        have hint_s : ∀ s ∈ Finset.range (L + 1),
            IntegrableOn (fun y ↦ monomialProd ι y * ‖y‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1)))
              S volume := by
          intro s _
          have hfin : volume S < ⊤ := (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
          refine (integrableOn_const (C := R ^ d * (R / vandermondeNodes L j) ^
            (-((n : ℝ) + 2 * (s : ℝ) + 1))) (hs := hfin.ne)).mono'
            ((continuous_monomialProd ι).aestronglyMeasurable.mul
              (continuous_norm.measurable.pow_const _).aestronglyMeasurable).restrict
            ((ae_restrict_iff' (measurableSet_ball.diff measurableSet_ball)).mpr
              (Filter.Eventually.of_forall fun y hy ↦ ?_))
          have hge : R / vandermondeNodes L j ≤ ‖y‖ := by
            have := hy.2; rw [mem_ball, dist_zero_right, not_lt] at this; exact this
          have hlt : ‖y‖ < R := by
            have := hy.1; rw [mem_ball, dist_zero_right] at this; exact this
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
          exact mul_le_mul
            ((abs_monomialProd_le ι y).trans (pow_le_pow_left₀ (norm_nonneg y) hlt.le d))
            (Real.rpow_le_rpow_of_nonpos hRa_pos hge (neg_nonpos.mpr (by positivity)))
            (by positivity) (by positivity)
        have hP_eq : ∀ y, monomialProd ι y * contPoissonKernel n 1 y =
            monomialProd ι y * R₀ y + ∑ s ∈ Finset.range (L + 1),
              (discretePoissonConst n * rpowTaylorCoeff α s) *
                (monomialProd ι y * ‖y‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) := fun y ↦ by
          have hsum_m : monomialProd ι y * (discretePoissonConst n *
              ∑ s ∈ Finset.range (L + 1),
                rpowTaylorCoeff α s * ‖y‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) =
              ∑ s ∈ Finset.range (L + 1),
                (discretePoissonConst n * rpowTaylorCoeff α s) *
                  (monomialProd ι y * ‖y‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) := by
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by ring
          simp only [R₀, mul_sub, hsum_m]
          ring
        have hint_sum : IntegrableOn (fun y ↦ ∑ s ∈ Finset.range (L + 1),
            (discretePoissonConst n * rpowTaylorCoeff α s) *
              (monomialProd ι y * ‖y‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1)))) S volume :=
          integrable_finsetSum _ fun s hs ↦ (hint_s s hs).const_mul _
        have hint_R₀ : IntegrableOn (fun y ↦ monomialProd ι y * R₀ y) S volume := by
          have h1 := (integrableOn_ball_monomialProd_mul_poisson n ι zero_lt_one R).mono_set
            (sdiff_subset (t := ball 0 (R / vandermondeNodes L j)))
          have heq : (fun y ↦ monomialProd ι y * R₀ y) =
              fun y ↦ monomialProd ι y * contPoissonKernel n 1 y -
                ∑ s ∈ Finset.range (L + 1), (discretePoissonConst n * rpowTaylorCoeff α s) *
                  (monomialProd ι y * ‖y‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) := by
            funext y; linarith [hP_eq y]
          rw [heq]; exact h1.sub hint_sum
        rw [show (fun y ↦ monomialProd ι y * contPoissonKernel n 1 y) =
            fun y ↦ monomialProd ι y * R₀ y +
              ∑ s ∈ Finset.range (L + 1), (discretePoissonConst n * rpowTaylorCoeff α s) *
                (monomialProd ι y * ‖y‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) from funext hP_eq,
          integral_add hint_R₀ hint_sum,
          integral_finsetSum _ fun s hs ↦ (hint_s s hs).const_mul _, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [integral_const_mul, mul_assoc]
      have htot_eq : (∑ j : Fin (2 * L + 2), vandermondeCoeffs L j * vandermondeNodes L j ^ d *
            ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 (R / vandermondeNodes L j),
              monomialProd ι y * contPoissonKernel n 1 y) =
          ∑ j : Fin (2 * L + 2), vandermondeCoeffs L j * vandermondeNodes L j ^ d *
            ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 (R / vandermondeNodes L j),
              monomialProd ι y * R₀ y := by
        simp_rw [hdecomp_j, mul_add, Finset.sum_add_distrib]
        suffices h0 : (∑ j : Fin (2 * L + 2), vandermondeCoeffs L j * vandermondeNodes L j ^ d *
            (discretePoissonConst n * ∑ s ∈ Finset.range (L + 1), rpowTaylorCoeff α s *
              ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 (R / vandermondeNodes L j),
                monomialProd ι y * ‖y‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1)))) = 0 by
          rw [h0, add_zero]
        have hre : ∀ j : Fin (2 * L + 2),
            vandermondeCoeffs L j * vandermondeNodes L j ^ d *
              (discretePoissonConst n * ∑ s ∈ Finset.range (L + 1), rpowTaylorCoeff α s *
                ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 (R / vandermondeNodes L j),
                  monomialProd ι y * ‖y‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) =
            ∑ s ∈ Finset.range (L + 1), (discretePoissonConst n * rpowTaylorCoeff α s) *
              (vandermondeCoeffs L j * vandermondeNodes L j ^ d *
                ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 (R / vandermondeNodes L j),
                  monomialProd ι y * ‖y‖ ^ (-((n : ℝ) + 2 * (s : ℝ) + 1))) := fun j ↦ by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
        simp_rw [hre]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [← Finset.mul_sum,
          sum_annulus_homogeneous_eq_zero n L hd₁ hd₂ hodd ι hR_pos
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)),
          mul_zero]
      rw [htot_eq]
      calc
        |∑ j : Fin (2 * L + 2), vandermondeCoeffs L j * vandermondeNodes L j ^ d *
            ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 (R / vandermondeNodes L j),
              monomialProd ι y * R₀ y|
          ≤ ∑ j : Fin (2 * L + 2), |vandermondeCoeffs L j * vandermondeNodes L j ^ d *
              ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 (R / vandermondeNodes L j),
                monomialProd ι y * R₀ y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (2 * L + 2), (|vandermondeCoeffs L j| * (2 : ℝ) ^ d) *
              (C₀ * (2 : ℝ) ^ (n + 2 * L + 3 - d) *
                volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
                R ^ ((d : ℝ) - 2 * (L : ℝ) - 3)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have ha := vandermondeNodes_mem_Icc L j
            rw [abs_mul, abs_mul, abs_of_pos (pow_pos (vandermondeNodes_pos L j) d)]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (vandermondeNodes_pos L j).le ha.2 d) (abs_nonneg _))
              (abs_integral_annulus_monomialProd_mul_rem_le n L hd₂ ι hR j)
              (abs_nonneg _) (by positivity)
        _ = C_rem * R ^ ((d : ℝ) - 2 * (L : ℝ) - 3) := by
            rw [← Finset.sum_mul]; simp only [C_rem]; ring
    have htend0 : Tendsto (fun R : ℝ ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        monomialProd ι x * vandermondePsi n L x) atTop (𝓝 0) := by
      have hexp_neg : (d : ℝ) - 2 * (L : ℝ) - 3 < 0 := by
        have hd' : (d : ℝ) ≤ 2 * (L : ℝ) + 1 := by exact_mod_cast hd₂
        linarith
      have hC_rem_tend : Tendsto (fun R : ℝ ↦ C_rem * R ^ ((d : ℝ) - 2 * (L : ℝ) - 3)) atTop
          (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (neg_pos.mpr hexp_neg)).const_mul C_rem
      refine squeeze_zero_norm' ?_ hC_rem_tend
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
      simpa [Real.norm_eq_abs] using hball_rem R hR
    exact tendsto_nhds_unique htend htend0

/-- All moments of `Φ = Ψ_{1/2} - Ψ_1` of order `0 ≤ d ≤ 2L + 1` vanish identically. -/
theorem integral_monomial_mul_vandermondePhi_eq_zero (n L : ℕ) {d : ℕ}
    (hd : d ≤ 2 * L + 1) (ι : Fin d → Fin n) :
    ∫ x : EuclideanSpace ℝ (Fin n),
      (∏ i : Fin d, x.ofLp (ι i)) * vandermondePhi n L x = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp
  · change ∫ x : EuclideanSpace ℝ (Fin n), monomialProd ι x * vandermondePhi n L x = 0
    have hqPsi_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        monomialProd ι x * vandermondePsi n L x) := by
      refine (integrable_norm_pow_mul_vandermondePsi n L d (by omega)).mono'
        ((continuous_monomialProd ι).aestronglyMeasurable.mul
          (integrable_vandermondePsi n L).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_monomialProd_le ι x) (abs_nonneg _)
    have hre : (fun x : EuclideanSpace ℝ (Fin n) ↦
        (2 : ℝ) ^ (n : ℝ) * (monomialProd ι x * vandermondePsi n L ((2 : ℝ) • x))) =
        fun x ↦ ((2 : ℝ) ^ (n : ℝ) * (2 : ℝ)⁻¹ ^ d) *
          (monomialProd ι ((2 : ℝ) • x) * vandermondePsi n L ((2 : ℝ) • x)) := by
      funext x
      rw [monomialProd_smul]
      have hinv : (2 : ℝ)⁻¹ ^ d * (2 : ℝ) ^ d = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
      calc
        (2 : ℝ) ^ (n : ℝ) * (monomialProd ι x * vandermondePsi n L ((2 : ℝ) • x))
          = (2 : ℝ) ^ (n : ℝ) * (((2 : ℝ)⁻¹ ^ d * (2 : ℝ) ^ d) *
              (monomialProd ι x * vandermondePsi n L ((2 : ℝ) • x))) := by rw [hinv, one_mul]
        _ = (2 : ℝ) ^ (n : ℝ) * (2 : ℝ)⁻¹ ^ d *
              ((2 : ℝ) ^ d * monomialProd ι x * vandermondePsi n L ((2 : ℝ) • x)) := by ring
    have hqPsi2_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (2 : ℝ) ^ (n : ℝ) * (monomialProd ι x * vandermondePsi n L ((2 : ℝ) • x))) := by
      rw [hre]
      exact (hqPsi_int.comp_smul (by norm_num : (2 : ℝ) ≠ 0)).const_mul _
    have hsplit : (fun x : EuclideanSpace ℝ (Fin n) ↦
        monomialProd ι x * vandermondePhi n L x) =
        fun x ↦ (2 : ℝ) ^ (n : ℝ) * (monomialProd ι x * vandermondePsi n L ((2 : ℝ) • x)) -
          monomialProd ι x * vandermondePsi n L x := by
      funext x; rw [vandermondePhi_eq_dilate_sub]; ring
    rw [hsplit, integral_sub hqPsi2_int hqPsi_int,
      show (∫ x, monomialProd ι x * vandermondePsi n L x) = 0 from
        integral_monomial_mul_vandermondePsi_eq_zero n L hd_pos hd ι,
      sub_zero, hre, integral_const_mul]
    have hsc := Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ monomialProd ι x * vandermondePsi n L x)
      (R := (2⁻¹ : ℝ)) (by norm_num)
    simp only [inv_inv] at hsc
    rw [hsc, show (∫ x, monomialProd ι x * vandermondePsi n L x) = 0 from
        integral_monomial_mul_vandermondePsi_eq_zero n L hd_pos hd ι,
      smul_zero, mul_zero]

end

end PaperLib
