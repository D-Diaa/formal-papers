/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.Sieve.ProgressionSieve.Defs
public import PaperLib.NumberTheory.Sieve.ProgressionSieve.MobiusChange
public import PaperLib.NumberTheory.Sieve.ProgressionSieve.OptimalWeights
public import PaperLib.NumberTheory.Sieve.ProgressionSieve.SiftedUpperBound

import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-!
# Selberg's $\Lambda^2$ Quadratic Diagonalization, KKT Geometry, and Classical Sieve Instantiations

This headline module synthesizes the quadratic-form diagonalization, constrained-minimization
duality, subspace monotonicity, Eratosthenes–Legendre comparison, and odd twin-prime sifting theory
of Selberg's $\Lambda^2$ sieve (Friedlander and Iwaniec, *Opera de Cribro*, Ch. 7, and Montgomery
and Vaughan 1973, *Mathematika* 20, 119–134):

1. **Master quadratic diagonalization and affine minimization**: linearity of `selbergMobiusCoord`,
   unnormalized-`g(1)` diagonalization and completion of squares, unified Theorem 7.1 & Lemma 7.2
   synthesis `selbergDiagonal_master_quadForm_synthesis`, and arbitrary affine-constraint
   minimization `selbergMinimization_affine_constraint` (`λ_1 = c` for all `c : ℝ`).
2. **KKT normal equations, Pythagorean law, and subspace monotonicity**: Selberg matrix normal
   equations `(A λ)_d = G(P, D, z)⁻¹ δ_{d, 1}`, hyperplane orthogonality
   `selbergKKT_orthogonality_iff`, Pythagorean identity `selbergMinimization_pythagorean`, subspace
   embedding, and truncation antitonicity with `selbergMinimization_strict_decrease_of_new_divisor`.
3. **Eratosthenes–Legendre comparison and odd twin-prime sifting**: truncated Möbius weights
   `selbergLegendreWeight` with strict rational gap `2 / 5 < 1 / 2` at `P = 6, z = 3`, and the odd
   twin-prime sieve (`h(r) = ∏ ((p - 2) / 2)`, `P = 15, z = 5` evaluation `G = 11 / 3`, CRT
   remainder `|r_d| ≤ 2^{ω(d)}`, and upper bound `selbergTwinSieve_shifted_pair_bound`).
4. **Simultaneous non-vacuity (`P = 30, z = 6`) and sharpness**: composite witness `G = 13 / 4`
   alongside support-truncation, `λ_1 = 1` normalization, and `|λ_2^{opt}| = 1` sharpness theorems.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Sieve.ProgressionSieve

attribute [local simp] mem_selbergSupport_iff mem_coprimeSqfreeSupport_iff

/-! ### Internal Definitional Projections and Support Helpers (`sdq_*`) -/

private lemma sdq_selbergSupport_def (P : ℕ) (z : ℝ) :
    selbergSupport P z = (Finset.Icc 1 ⌊z⌋₊).filter (fun d ↦ Squarefree d ∧ d ∣ P) := rfl

private lemma sdq_normDensity_def {P : ℕ} (D : SelbergDensity P) (d : ℕ) :
    normDensity D d = D.g d / D.g 1 := rfl

private lemma sdq_recipExcess_def {P : ℕ} (D : SelbergDensity P) (r : ℕ) :
    recipExcess D r = ∏ p ∈ r.primeFactors, (D.g 1 - D.g p) / D.g p := rfl

private lemma sdq_selbergSumG_def (P : ℕ) (D : SelbergDensity P) (z : ℝ) :
    selbergSumG P D z = ∑ r ∈ selbergSupport P z, (recipExcess D r)⁻¹ := rfl

private lemma sdq_selbergQuadForm_def (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) :
    selbergQuadForm P D z lam =
      ∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
        lam d₁ * lam d₂ * (D.g (Nat.lcm d₁ d₂) / D.g 1) := rfl

private lemma sdq_selbergBilinearForm_def
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam nu : ℕ → ℝ) :
    selbergBilinearForm P D z lam nu =
      ∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
        lam d₁ * nu d₂ * (D.g (Nat.lcm d₁ d₂) / D.g 1) := rfl

private lemma sdq_selbergQuadExcess_def (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) :
    selbergQuadExcess P D z lam =
      ∑ r ∈ selbergSupport P z,
        (selbergMobiusCoord P D z lam r - (selbergSumG P D z)⁻¹) ^ 2 / recipExcess D r := rfl

private lemma sdq_selbergMobiusCoord_def
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) (r : ℕ) :
    selbergMobiusCoord P D z lam r =
      (ArithmeticFunction.moebius r : ℝ) * recipExcess D r *
        ∑ d ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d), lam d * normDensity D d := rfl

private lemma sdq_selbergOptWeight_def (P : ℕ) (D : SelbergDensity P) (z : ℝ) (d : ℕ) :
    selbergOptWeight P D z d =
      if d ∈ selbergSupport P z then
        (ArithmeticFunction.moebius d : ℝ) / (normDensity D d * selbergSumG P D z) *
          ∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r), (recipExcess D r)⁻¹
      else 0 := rfl

private lemma sdq_oddTwinSieveDensity_apply {P : ℕ} (hP : ¬ 2 ∣ P) (d : ℕ) :
    (oddTwinSieveDensity P hP).g d = ∏ p ∈ d.primeFactors, (2 : ℝ) / (p : ℝ) := rfl

private lemma sdq_siftedWeightSum_def (S : Finset ℕ) (a : ℕ → ℝ) (P : ℕ) :
    siftedWeightSum S a P = ∑ n ∈ S.filter (fun n ↦ Nat.Coprime n P), a n := rfl

private lemma sdq_divisorMultiplesSum_def (S : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) :
    divisorMultiplesSum S a d = ∑ n ∈ S.filter (fun n ↦ d ∣ n), a n := rfl

private lemma sdq_sieveRemainder_def (S : Finset ℕ) (a : ℕ → ℝ) (X : ℝ) (g : ℕ → ℝ) (d : ℕ) :
    sieveRemainder S a X g d = divisorMultiplesSum S a d - X * g d := rfl

private lemma sdq_selbergSupport_of_sqfree_floor {P k : ℕ} {z : ℝ}
    (hP : Squarefree P) (hz : ⌊z⌋₊ = k) :
    selbergSupport P z = (Finset.Icc 1 k).filter (fun d ↦ d ∣ P) := by
  rw [sdq_selbergSupport_def, hz]
  refine Finset.filter_congr fun d _ ↦ ⟨And.right, fun hd ↦ ⟨hP.squarefree_of_dvd hd, hd⟩⟩

/-! ### 1. Master Quadratic Diagonalization and General Affine-Constraint Minimization -/

/-- Additivity of `selbergMobiusCoord` in the weight vector `lam`. -/
theorem selbergDiagonal_mobiusCoord_add
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam nu : ℕ → ℝ) (r : ℕ) :
    selbergMobiusCoord P D z (fun d ↦ lam d + nu d) r =
      selbergMobiusCoord P D z lam r + selbergMobiusCoord P D z nu r := by
  rw [sdq_selbergMobiusCoord_def, sdq_selbergMobiusCoord_def, sdq_selbergMobiusCoord_def,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

/-- Subtractivity of `selbergMobiusCoord` in the weight vector `lam`. -/
theorem selbergDiagonal_mobiusCoord_sub
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam nu : ℕ → ℝ) (r : ℕ) :
    selbergMobiusCoord P D z (fun d ↦ lam d - nu d) r =
      selbergMobiusCoord P D z lam r - selbergMobiusCoord P D z nu r := by
  rw [sdq_selbergMobiusCoord_def, sdq_selbergMobiusCoord_def, sdq_selbergMobiusCoord_def,
    ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

/-- Scalar homogeneity of `selbergMobiusCoord` in the weight vector `lam`. -/
theorem selbergDiagonal_mobiusCoord_smul
    (P : ℕ) (D : SelbergDensity P) (z c : ℝ) (lam : ℕ → ℝ) (r : ℕ) :
    selbergMobiusCoord P D z (fun d ↦ c * lam d) r =
      c * selbergMobiusCoord P D z lam r := by
  rw [sdq_selbergMobiusCoord_def, sdq_selbergMobiusCoord_def]
  have hsum :
      (∑ d ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d), (c * lam d) * normDensity D d) =
        c * ∑ d ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d), lam d * normDensity D d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [hsum]
  ring

private lemma sdq_unnormalized_eq_g_one_mul_quadForm
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) :
    (∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
        lam d₁ * lam d₂ * D.g (Nat.lcm d₁ d₂)) =
      D.g 1 * selbergQuadForm P D z lam := by
  have hg1 : D.g 1 ≠ 0 := D.g_one_pos.ne'
  rw [sdq_selbergQuadForm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
  field_simp [hg1]

/-- Exact unnormalized-`g(1)` Möbius diagonalization of the Selberg quadratic form
(Friedlander–Iwaniec, *Opera de Cribro*, Theorem 7.1, Eqs. (7.4)–(7.8)). -/
theorem selbergDiagonal_unnormalized_quadForm_eq
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) :
    (∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
        lam d₁ * lam d₂ * D.g (Nat.lcm d₁ d₂)) =
      D.g 1 *
        ∑ r ∈ selbergSupport P z, (selbergMobiusCoord P D z lam r) ^ 2 / recipExcess D r := by
  rw [sdq_unnormalized_eq_g_one_mul_quadForm, selbergQuadForm_eq_sum_mobiusCoord_sq]

/-- Unnormalized completion of squares and global lower bound: for `1 ≤ z` and `lam 1 = 1`, the
unnormalized quadratic form decomposes into `D.g 1 / selbergSumG P D z` plus the nonnegative scaled
excess `D.g 1 * selbergQuadExcess P D z lam`. -/
theorem selbergDiagonal_unnormalized_completion_of_squares
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) {lam : ℕ → ℝ} (hlam : lam 1 = 1) :
    (∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
        lam d₁ * lam d₂ * D.g (Nat.lcm d₁ d₂)) =
      D.g 1 / selbergSumG P D z + D.g 1 * selbergQuadExcess P D z lam ∧
    D.g 1 / selbergSumG P D z ≤
      ∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
        lam d₁ * lam d₂ * D.g (Nat.lcm d₁ d₂) := by
  have hcomp :
      (∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
          lam d₁ * lam d₂ * D.g (Nat.lcm d₁ d₂)) =
        D.g 1 / selbergSumG P D z + D.g 1 * selbergQuadExcess P D z lam := by
    rw [sdq_unnormalized_eq_g_one_mul_quadForm, selbergQuadForm_eq_inv_sumG_add_sq P D hz hlam,
      mul_add, div_eq_mul_inv]
  refine ⟨hcomp, ?_⟩
  rw [hcomp]
  linarith [mul_nonneg D.g_one_pos.le (selbergQuadExcess_nonneg P D z lam)]

/-- **Master Selberg $\Lambda^2$ Diagonalization and Constrained Minimization Synthesis**
(Friedlander–Iwaniec, *Opera de Cribro*, Theorem 7.1 and Lemma 7.2): for `1 ≤ z` and `lam 1 = 1`,
packages unnormalized completion of squares, linear coordinate normalization, attainment and uniform
bound `|λ_d^{opt}| ≤ 1`, and uniqueness on `selbergSupport P z`. -/
theorem selbergDiagonal_master_quadForm_synthesis
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) {lam : ℕ → ℝ} (hlam : lam 1 = 1) :
    (∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
        lam d₁ * lam d₂ * D.g (Nat.lcm d₁ d₂)) =
      D.g 1 / selbergSumG P D z + D.g 1 * selbergQuadExcess P D z lam ∧
    (∑ r ∈ selbergSupport P z, selbergMobiusCoord P D z lam r / recipExcess D r) = 1 ∧
    selbergOptWeight P D z 1 = 1 ∧
    selbergQuadForm P D z (selbergOptWeight P D z) = (selbergSumG P D z)⁻¹ ∧
    (∀ d : ℕ, |selbergOptWeight P D z d| ≤ 1) ∧
    (((∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
          lam d₁ * lam d₂ * D.g (Nat.lcm d₁ d₂)) =
        D.g 1 / selbergSumG P D z) ↔
      ∀ d ∈ selbergSupport P z, lam d = selbergOptWeight P D z d) := by
  have hcomp := (selbergDiagonal_unnormalized_completion_of_squares P D hz hlam).1
  have hlin :
      (∑ r ∈ selbergSupport P z, selbergMobiusCoord P D z lam r / recipExcess D r) = 1 := by
    rw [sum_mobiusCoord_div_recipExcess_eq_lam_one P D hz lam, hlam]
  refine ⟨hcomp, hlin, selbergOptWeight_one P D hz, selbergQuadForm_selbergOptWeight P D hz,
    abs_selbergOptWeight_le_one P D z, ?_⟩
  rw [sdq_unnormalized_eq_g_one_mul_quadForm, div_eq_mul_inv, mul_right_inj' D.g_one_pos.ne']
  exact selbergQuadForm_eq_inv_sumG_iff_eq_optWeight P D hz hlam

/-- **General Affine-Constraint Minimization** (`λ_1 = c` for arbitrary `c : ℝ`): for `1 ≤ z` and
any `c : ℝ`, minimizing `selbergQuadForm P D z lam` subject to `lam 1 = c` has minimum value
`c ^ 2 / selbergSumG P D z`, exact excess `∑_r (y_r(λ) - c / G)^2 / h(r)`, and unique minimizer
`d ↦ c * selbergOptWeight P D z d` on `selbergSupport P z` (including `c = 0`). -/
theorem selbergMinimization_affine_constraint
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) (c : ℝ)
    {lam : ℕ → ℝ} (hlam : lam 1 = c) :
    selbergQuadForm P D z lam - c ^ 2 / selbergSumG P D z =
      (∑ r ∈ selbergSupport P z,
        (selbergMobiusCoord P D z lam r - c / selbergSumG P D z) ^ 2 / recipExcess D r) ∧
    c ^ 2 / selbergSumG P D z ≤ selbergQuadForm P D z lam ∧
    (c * selbergOptWeight P D z 1 = c ∧
      selbergQuadForm P D z (fun d ↦ c * selbergOptWeight P D z d) =
        c ^ 2 / selbergSumG P D z) ∧
    (selbergQuadForm P D z lam = c ^ 2 / selbergSumG P D z ↔
      ∀ d ∈ selbergSupport P z, lam d = c * selbergOptWeight P D z d) := by
  have hG_ne : selbergSumG P D z ≠ 0 := (selbergSumG_pos P D hz).ne'
  have hlin :
      (∑ r ∈ selbergSupport P z, selbergMobiusCoord P D z lam r / recipExcess D r) = c := by
    rw [sum_mobiusCoord_div_recipExcess_eq_lam_one P D hz lam, hlam]
  have hexcess :
      (∑ r ∈ selbergSupport P z,
        (selbergMobiusCoord P D z lam r - c / selbergSumG P D z) ^ 2 / recipExcess D r) =
        selbergQuadForm P D z lam - c ^ 2 / selbergSumG P D z := by
    rw [selbergQuadForm_eq_sum_mobiusCoord_sq]
    have hexpand :
        (∑ r ∈ selbergSupport P z,
          (selbergMobiusCoord P D z lam r - c / selbergSumG P D z) ^ 2 / recipExcess D r) =
          (∑ r ∈ selbergSupport P z, (selbergMobiusCoord P D z lam r) ^ 2 / recipExcess D r) -
            2 * (c / selbergSumG P D z) *
              (∑ r ∈ selbergSupport P z, selbergMobiusCoord P D z lam r / recipExcess D r) +
            (c / selbergSumG P D z) ^ 2 * selbergSumG P D z := by
      rw [sdq_selbergSumG_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hexpand, hlin]
    field_simp [hG_ne]
    ring
  have hnonneg : ∀ r ∈ selbergSupport P z,
      0 ≤ (selbergMobiusCoord P D z lam r - c / selbergSumG P D z) ^ 2 / recipExcess D r :=
    fun r hr ↦ div_nonneg (sq_nonneg _)
      (recipExcess_pos D (mem_selbergSupport_iff.mp hr).2.1 (mem_selbergSupport_iff.mp hr).2.2).le
  have hsum_nonneg := Finset.sum_nonneg hnonneg
  have hatt : c * selbergOptWeight P D z 1 = c ∧
      selbergQuadForm P D z (fun d ↦ c * selbergOptWeight P D z d) =
        c ^ 2 / selbergSumG P D z := by
    refine ⟨by rw [selbergOptWeight_one P D hz, mul_one], ?_⟩
    rw [selbergQuadForm_smul, selbergQuadForm_selbergOptWeight P D hz, div_eq_mul_inv]
  refine ⟨hexcess.symm, by linarith, hatt, ?_⟩
  constructor
  · intro hmin d hd
    have hsum_zero : (∑ r ∈ selbergSupport P z,
        (selbergMobiusCoord P D z lam r - c / selbergSumG P D z) ^ 2 / recipExcess D r) = 0 := by
      linarith
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
    have hy_eq : ∀ r ∈ selbergSupport P z,
        selbergMobiusCoord P D z lam r = c / selbergSumG P D z := by
      intro r hr
      have hr_mem := mem_selbergSupport_iff.mp hr
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (hterm_zero r hr)).resolve_right
        (recipExcess_pos D hr_mem.2.1 hr_mem.2.2).ne'))
    rw [← selbergWeightFromCoord_mobiusCoord P D z lam hd,
      ← selbergWeightFromCoord_const_inv_selbergSumG P D z d,
      selbergWeightFromCoord_of_mem P D z _ hd, selbergWeightFromCoord_of_mem P D z _ hd]
    have hsum_c : (∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r),
        selbergMobiusCoord P D z lam r / recipExcess D r) =
        c * ∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r),
          (selbergSumG P D z)⁻¹ / recipExcess D r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hy_eq r (Finset.mem_filter.mp hr).1]
      ring
    rw [hsum_c]
    ring
  · intro heq
    rw [selbergQuadForm_congr_on_support heq]
    exact hatt.2

/-! ### 2. Euler–Lagrange / KKT Orthogonality, Pythagorean Law, and Subspace Monotonicity -/

private lemma sdq_bilinearForm_sub_left
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam₁ lam₂ nu : ℕ → ℝ) :
    selbergBilinearForm P D z (fun d ↦ lam₁ d - lam₂ d) nu =
      selbergBilinearForm P D z lam₁ nu - selbergBilinearForm P D z lam₂ nu := by
  rw [sdq_selbergBilinearForm_def, sdq_selbergBilinearForm_def, sdq_selbergBilinearForm_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
  ring

/-- Action of `selbergBilinearForm` on a Kronecker basis vector at `d ∈ selbergSupport P z`,
extracting the `d`-th row `(A λ)_d` of the Selberg matrix. -/
theorem selbergKKT_bilinearForm_basis_left
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) {d : ℕ} (hd : d ∈ selbergSupport P z) (lam : ℕ → ℝ) :
    selbergBilinearForm P D z (fun k ↦ if k = d then 1 else 0) lam =
      ∑ d₂ ∈ selbergSupport P z, lam d₂ * (D.g (Nat.lcm d d₂) / D.g 1) := by
  rw [sdq_selbergBilinearForm_def]
  have houter :
      ∀ d₁ ∈ selbergSupport P z,
        (∑ d₂ ∈ selbergSupport P z,
          (if d₁ = d then (1 : ℝ) else 0) * lam d₂ * (D.g (Nat.lcm d₁ d₂) / D.g 1)) =
          if d₁ = d then
            ∑ d₂ ∈ selbergSupport P z, lam d₂ * (D.g (Nat.lcm d d₂) / D.g 1)
          else 0 := by
    intro d₁ _
    by_cases h_eq : d₁ = d
    · subst h_eq
      simp only [↓reduceIte, one_mul]
    · simp only [h_eq, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq', ite_eq_left hd]

/-- **Selberg Matrix Normal Equations** (`(A λ^{opt})_d = G(P, D, z)⁻¹ δ_{d, 1}`): for `1 ≤ z`
and every `d ∈ selbergSupport P z`, `selbergOptWeight P D z` satisfies
`∑_{d₂ ∈ selbergSupport P z} λ_{d₂}^{opt} g([d, d₂]) / g(1) = if d = 1 then G⁻¹ else 0`. -/
theorem selbergKKT_normal_equations_optWeight
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) {d : ℕ} (hd : d ∈ selbergSupport P z) :
    (∑ d₂ ∈ selbergSupport P z,
        selbergOptWeight P D z d₂ * (D.g (Nat.lcm d d₂) / D.g 1)) =
      if d = 1 then (selbergSumG P D z)⁻¹ else 0 := by
  rw [← selbergKKT_bilinearForm_basis_left P D z hd (selbergOptWeight P D z),
    selbergBilinearForm_selbergOptWeight_right P D hz]
  by_cases hd1 : d = 1
  · subst hd1
    simp only [↓reduceIte, one_mul]
  · have h1d : (1 : ℕ) ≠ d := fun h ↦ hd1 h.symm
    simp only [h1d, hd1, ↓reduceIte, zero_mul]

/-- Exact linear-system characterization of `selbergOptWeight`: for `1 ≤ z` and `lam : ℕ → ℝ`
vanishing outside `selbergSupport P z`, `lam = selbergOptWeight P D z` if and only if `lam` solves
the Selberg normal equations `(A λ)_d = G(P, D, z)⁻¹ δ_{d, 1}` across `selbergSupport P z`. -/
theorem selbergKKT_normal_equations_iff
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) {lam : ℕ → ℝ}
    (hsupp : ∀ d, d ∉ selbergSupport P z → lam d = 0) :
    lam = selbergOptWeight P D z ↔
      ∀ d ∈ selbergSupport P z,
        (∑ d₂ ∈ selbergSupport P z, lam d₂ * (D.g (Nat.lcm d d₂) / D.g 1)) =
          if d = 1 then (selbergSumG P D z)⁻¹ else 0 := by
  constructor
  · rintro rfl d hd
    exact selbergKKT_normal_equations_optWeight P D hz hd
  · intro hnorm
    set diff : ℕ → ℝ := fun d ↦ lam d - selbergOptWeight P D z d
    have hrow_zero : ∀ d ∈ selbergSupport P z,
        (∑ d₂ ∈ selbergSupport P z, diff d₂ * (D.g (Nat.lcm d d₂) / D.g 1)) = 0 := by
      intro d hd
      have hsub : (∑ d₂ ∈ selbergSupport P z, diff d₂ * (D.g (Nat.lcm d d₂) / D.g 1)) =
          (∑ d₂ ∈ selbergSupport P z, lam d₂ * (D.g (Nat.lcm d d₂) / D.g 1)) -
            ∑ d₂ ∈ selbergSupport P z,
              selbergOptWeight P D z d₂ * (D.g (Nat.lcm d d₂) / D.g 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
        dsimp only [diff]
        ring
      rw [hsub, hnorm d hd, selbergKKT_normal_equations_optWeight P D hz hd, sub_self]
    have hquad_zero : selbergQuadForm P D z diff = 0 := by
      rw [sdq_selbergQuadForm_def]
      refine Finset.sum_eq_zero fun d₁ hd₁ ↦ ?_
      have hfac : (∑ d₂ ∈ selbergSupport P z, diff d₁ * diff d₂ * (D.g (Nat.lcm d₁ d₂) / D.g 1)) =
          diff d₁ * ∑ d₂ ∈ selbergSupport P z, diff d₂ * (D.g (Nat.lcm d₁ d₂) / D.g 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₂ _ ↦ by ring
      rw [hfac, hrow_zero d₁ hd₁, mul_zero]
    have hdiff_zero := (selbergQuadForm_eq_zero_iff P D z diff).mp hquad_zero
    ext d
    by_cases hd : d ∈ selbergSupport P z
    · exact sub_eq_zero.mp (hdiff_zero d hd)
    · rw [hsupp d hd, selbergOptWeight_support P D z hd]

/-- **Euler–Lagrange / KKT Hyperplane Orthogonality Characterization**: for `1 ≤ z` and `lam`
supported on `selbergSupport P z` with `lam 1 = 1`, `lam = selbergOptWeight P D z` iff
`B(lam, nu) = 0` for every `nu` with `nu 1 = 0`, and iff `(A lam)_d = G⁻¹ δ_{d, 1}` on
`selbergSupport P z`. -/
theorem selbergKKT_orthogonality_iff
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) {lam : ℕ → ℝ}
    (hsupp : ∀ d, d ∉ selbergSupport P z → lam d = 0) (hlam1 : lam 1 = 1) :
    (lam = selbergOptWeight P D z ↔
      ∀ nu : ℕ → ℝ, nu 1 = 0 → selbergBilinearForm P D z lam nu = 0) ∧
    ((∀ nu : ℕ → ℝ, nu 1 = 0 → selbergBilinearForm P D z lam nu = 0) ↔
      ∀ d ∈ selbergSupport P z,
        (∑ d₂ ∈ selbergSupport P z, lam d₂ * (D.g (Nat.lcm d d₂) / D.g 1)) =
          if d = 1 then (selbergSumG P D z)⁻¹ else 0) := by
  have hiff_orth : lam = selbergOptWeight P D z ↔
      ∀ nu : ℕ → ℝ, nu 1 = 0 → selbergBilinearForm P D z lam nu = 0 := by
    refine ⟨?_, ?_⟩
    · rintro rfl nu hnu1
      rw [selbergBilinearForm_comm, selbergBilinearForm_selbergOptWeight_right P D hz nu,
        hnu1, zero_mul]
    · intro horth
      set nu : ℕ → ℝ := fun d ↦ lam d - selbergOptWeight P D z d
      have hnu1 : nu 1 = 0 := by
        change lam 1 - selbergOptWeight P D z 1 = 0
        rw [hlam1, selbergOptWeight_one P D hz, sub_self]
      have hq_nu : selbergQuadForm P D z nu = 0 := by
        rw [← selbergBilinearForm_self]
        have hsplit := sdq_bilinearForm_sub_left P D z lam (selbergOptWeight P D z) nu
        change selbergBilinearForm P D z nu nu =
          selbergBilinearForm P D z lam nu -
            selbergBilinearForm P D z (selbergOptWeight P D z) nu at hsplit
        rw [hsplit, horth nu hnu1, selbergBilinearForm_comm P D z (selbergOptWeight P D z) nu,
          selbergBilinearForm_selbergOptWeight_right P D hz nu, hnu1, zero_mul, sub_zero]
      have hvan := (selbergQuadForm_eq_zero_iff P D z nu).mp hq_nu
      ext d
      by_cases hd : d ∈ selbergSupport P z
      · exact sub_eq_zero.mp (hvan d hd)
      · rw [hsupp d hd, selbergOptWeight_support P D z hd]
  exact ⟨hiff_orth, hiff_orth.symm.trans (selbergKKT_normal_equations_iff P D hz hsupp)⟩

/-- **Pythagorean Decomposition of the Selberg Quadratic Form**: on the hyperplane `lam 1 = 1`
(`1 ≤ z`), `Q(λ) = Q(λ^{opt}) + Q(λ - λ^{opt})`. -/
theorem selbergMinimization_pythagorean
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) {lam : ℕ → ℝ} (hlam : lam 1 = 1) :
    selbergQuadForm P D z lam =
      selbergQuadForm P D z (selbergOptWeight P D z) +
        selbergQuadForm P D z (lam - selbergOptWeight P D z) := by
  set diff : ℕ → ℝ := lam - selbergOptWeight P D z
  have hdiff1 : diff 1 = 0 := by
    change lam 1 - selbergOptWeight P D z 1 = 0
    rw [hlam, selbergOptWeight_one P D hz, sub_self]
  have hsum_eq : lam = fun d ↦ selbergOptWeight P D z d + diff d := by
    ext d
    change lam d = selbergOptWeight P D z d + (lam d - selbergOptWeight P D z d)
    ring
  conv_lhs => rw [hsum_eq]
  rw [selbergQuadForm_polarization, selbergBilinearForm_comm,
    selbergBilinearForm_selbergOptWeight_right P D hz diff, hdiff1, zero_mul, mul_zero, add_zero]

/-- Geometric identification of `selbergQuadExcess` (`1 ≤ z`, `lam 1 = 1`):
`selbergQuadExcess P D z lam = selbergQuadForm P D z (lam - selbergOptWeight P D z)`. -/
theorem selbergMinimization_quadExcess_eq_quadForm_sub
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) {lam : ℕ → ℝ} (hlam : lam 1 = 1) :
    selbergQuadExcess P D z lam =
      selbergQuadForm P D z (lam - selbergOptWeight P D z) := by
  linarith [selbergQuadForm_eq_inv_sumG_add_sq P D hz hlam,
    selbergMinimization_pythagorean P D hz hlam, selbergQuadForm_selbergOptWeight P D hz]

/-- **Subspace Isometric Embedding under Support Truncation** (`z₁ ≤ z₂`): any `lam` vanishing
outside `selbergSupport P z₁` has `Q_{z₂}(lam) = Q_{z₁}(lam)` and level-`z₂` Möbius coordinates
matching level `z₁` on `selbergSupport P z₁` and vanishing outside `selbergSupport P z₁`. -/
theorem selbergSubspace_quadForm_eq_of_support_subset
    (P : ℕ) (D : SelbergDensity P) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) {lam : ℕ → ℝ}
    (hsupp : ∀ d, d ∉ selbergSupport P z₁ → lam d = 0) :
    selbergQuadForm P D z₂ lam = selbergQuadForm P D z₁ lam ∧
      ∀ r ∈ selbergSupport P z₂,
        selbergMobiusCoord P D z₂ lam r =
          if r ∈ selbergSupport P z₁ then selbergMobiusCoord P D z₁ lam r else 0 := by
  have hsub : selbergSupport P z₁ ⊆ selbergSupport P z₂ := selbergSupport_subset_of_le hz
  refine ⟨?_, ?_⟩
  · rw [sdq_selbergQuadForm_def, sdq_selbergQuadForm_def]
    symm
    calc
      (∑ d₁ ∈ selbergSupport P z₁, ∑ d₂ ∈ selbergSupport P z₁,
          lam d₁ * lam d₂ * (D.g (Nat.lcm d₁ d₂) / D.g 1))
        = ∑ d₁ ∈ selbergSupport P z₁, ∑ d₂ ∈ selbergSupport P z₂,
            lam d₁ * lam d₂ * (D.g (Nat.lcm d₁ d₂) / D.g 1) :=
          Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_subset hsub fun d₂ _ hd₂ ↦ by
            rw [hsupp d₂ hd₂]
            ring
      _ = ∑ d₁ ∈ selbergSupport P z₂, ∑ d₂ ∈ selbergSupport P z₂,
            lam d₁ * lam d₂ * (D.g (Nat.lcm d₁ d₂) / D.g 1) :=
          Finset.sum_subset hsub fun d₁ _ hd₁ ↦ by
            rw [hsupp d₁ hd₁]
            exact Finset.sum_eq_zero fun _ _ ↦ by ring
  · intro r hr₂
    by_cases hr₁ : r ∈ selbergSupport P z₁
    · rw [ite_eq_left hr₁, sdq_selbergMobiusCoord_def, sdq_selbergMobiusCoord_def]
      congr 1
      symm
      refine Finset.sum_subset (Finset.filter_subset_filter _ hsub) fun d hd₂ hd₁_filt ↦ ?_
      have hd_not₁ : d ∉ selbergSupport P z₁ :=
        fun hd₁ ↦ hd₁_filt (Finset.mem_filter.mpr ⟨hd₁, (Finset.mem_filter.mp hd₂).2⟩)
      rw [hsupp d hd_not₁, zero_mul]
    · rw [ite_eq_right hr₁, sdq_selbergMobiusCoord_def]
      have hvan :
          (∑ d ∈ (selbergSupport P z₂).filter (fun d ↦ r ∣ d), lam d * normDensity D d) = 0 := by
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hd_not₁ : d ∉ selbergSupport P z₁ :=
          fun hd₁ ↦ hr₁ (selbergSupport_dvd_closed hd₁ (Finset.mem_filter.mp hd).2)
        rw [hsupp d hd_not₁, zero_mul]
      rw [hvan, mul_zero]

/-- **Truncation-Level Monotonicity via Subspace Feasibility** (`1 ≤ z₁ ≤ z₂`):
`Q_{z₂}(λ^{opt, z₂}) ≤ Q_{z₂}(λ^{opt, z₁}) = Q_{z₁}(λ^{opt, z₁})`. -/
theorem selbergMinimization_antitone_z
    (P : ℕ) (D : SelbergDensity P) {z₁ z₂ : ℝ} (hz₁ : 1 ≤ z₁) (hz : z₁ ≤ z₂) :
    selbergQuadForm P D z₂ (selbergOptWeight P D z₂) ≤
        selbergQuadForm P D z₂ (selbergOptWeight P D z₁) ∧
      selbergQuadForm P D z₂ (selbergOptWeight P D z₂) ≤
        selbergQuadForm P D z₁ (selbergOptWeight P D z₁) := by
  have hz₂ : 1 ≤ z₂ := le_trans hz₁ hz
  have hsupp₁ : ∀ d, d ∉ selbergSupport P z₁ → selbergOptWeight P D z₁ d = 0 :=
    fun _ hd ↦ selbergOptWeight_support P D z₁ hd
  have hemb := (selbergSubspace_quadForm_eq_of_support_subset P D hz hsupp₁).1
  have hmin :
      selbergQuadForm P D z₂ (selbergOptWeight P D z₂) ≤
        selbergQuadForm P D z₂ (selbergOptWeight P D z₁) := by
    rw [selbergQuadForm_selbergOptWeight P D hz₂]
    exact inv_selbergSumG_le_selbergQuadForm P D hz₂ (selbergOptWeight_one P D hz₁)
  exact ⟨hmin, hemb ▸ hmin⟩

/-- **Strict Decrease of the Minimum Quadratic Form under Support Enlargement**: whenever
`1 ≤ z₁ ≤ z₂` and `r ∈ selbergSupport P z₂` satisfies `r ∉ selbergSupport P z₁`, the embedded
weight `selbergOptWeight P D z₁` has `y_r^{(z₂)} = 0`, positive excess at least
`((selbergSumG P D z₂)⁻¹) ^ 2 / recipExcess D r`, and strict decrease `Q_{z₂} < Q_{z₁}`. -/
theorem selbergMinimization_strict_decrease_of_new_divisor
    (P : ℕ) (D : SelbergDensity P) {z₁ z₂ : ℝ} (hz₁ : 1 ≤ z₁) (hz : z₁ ≤ z₂)
    {r : ℕ} (hr₂ : r ∈ selbergSupport P z₂) (hr₁ : r ∉ selbergSupport P z₁) :
    selbergMobiusCoord P D z₂ (selbergOptWeight P D z₁) r = 0 ∧
      ((selbergSumG P D z₂)⁻¹) ^ 2 / recipExcess D r ≤
        selbergQuadExcess P D z₂ (selbergOptWeight P D z₁) ∧
      selbergQuadForm P D z₂ (selbergOptWeight P D z₂) <
        selbergQuadForm P D z₁ (selbergOptWeight P D z₁) := by
  have hz₂ : 1 ≤ z₂ := le_trans hz₁ hz
  have hsupp₁ : ∀ d, d ∉ selbergSupport P z₁ → selbergOptWeight P D z₁ d = 0 :=
    fun _ hd ↦ selbergOptWeight_support P D z₁ hd
  obtain ⟨hemb, hcoord⟩ := selbergSubspace_quadForm_eq_of_support_subset P D hz hsupp₁
  have hy_zero : selbergMobiusCoord P D z₂ (selbergOptWeight P D z₁) r = 0 := by
    rw [hcoord r hr₂, ite_eq_right hr₁]
  have hex_ge : ((selbergSumG P D z₂)⁻¹) ^ 2 / recipExcess D r ≤
      selbergQuadExcess P D z₂ (selbergOptWeight P D z₁) := by
    rw [sdq_selbergQuadExcess_def]
    have hnonneg : ∀ s ∈ selbergSupport P z₂,
        0 ≤ (selbergMobiusCoord P D z₂ (selbergOptWeight P D z₁) s -
          (selbergSumG P D z₂)⁻¹) ^ 2 / recipExcess D s := fun s hs ↦
      div_nonneg (sq_nonneg _)
        (recipExcess_pos D (mem_selbergSupport_iff.mp hs).2.1 (mem_selbergSupport_iff.mp hs).2.2).le
    have hsingle := Finset.single_le_sum hnonneg hr₂
    rwa [hy_zero, zero_sub, neg_sq] at hsingle
  have hr_mem := mem_selbergSupport_iff.mp hr₂
  have hterm_pos : 0 < ((selbergSumG P D z₂)⁻¹) ^ 2 / recipExcess D r :=
    div_pos (pow_pos (inv_pos.mpr (selbergSumG_pos P D hz₂)) 2)
      (recipExcess_pos D hr_mem.2.1 hr_mem.2.2)
  have hcomp := selbergQuadForm_eq_inv_sumG_add_sq P D hz₂ (selbergOptWeight_one P D hz₁)
  have hopt₂ := selbergQuadForm_selbergOptWeight P D hz₂
  exact ⟨hy_zero, hex_ge, by linarith⟩

/-! ### 3. Eratosthenes–Legendre Comparison and Odd Twin-Prime Sieve Instantiation -/

/-- Truncated Möbius (Eratosthenes–Legendre) sieve weights
`λ_d^{Leg} = μ(d)` for `d ∈ selbergSupport P z` and `0` outside `selbergSupport P z`. -/
@[expose]
def selbergLegendreWeight (P : ℕ) (z : ℝ) (d : ℕ) : ℝ :=
  if d ∈ selbergSupport P z then (ArithmeticFunction.moebius d : ℝ) else 0

/-- Evaluation of `selbergLegendreWeight` inside `selbergSupport P z`. -/
theorem selbergLegendreWeight_of_mem (P : ℕ) (z : ℝ) {d : ℕ} (hd : d ∈ selbergSupport P z) :
    selbergLegendreWeight P z d = (ArithmeticFunction.moebius d : ℝ) :=
  ite_eq_left hd

/-- Vanishing of `selbergLegendreWeight` outside `selbergSupport P z`. -/
@[scoped simp]
theorem selbergLegendreWeight_of_notMem (P : ℕ) (z : ℝ) {d : ℕ} (hd : d ∉ selbergSupport P z) :
    selbergLegendreWeight P z d = 0 :=
  ite_eq_right hd

/-- Normalization `selbergLegendreWeight P z 1 = 1` whenever `1 ≤ z`. -/
@[scoped simp]
theorem selbergLegendreWeight_one (P : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    selbergLegendreWeight P z 1 = 1 := by
  rw [selbergLegendreWeight_of_mem P z (one_mem_selbergSupport P hz),
    ArithmeticFunction.moebius_apply_one, Int.cast_one]

/-- Concrete producer evaluation of `selbergLegendreWeight` at `P = 6, z = 3`:
`(λ_1, λ_2, λ_3, λ_6) = (1, -1, -1, 0)`. -/
theorem selbergLegendreWeight_six_three_vals :
    selbergLegendreWeight 6 3 1 = 1 ∧
      selbergLegendreWeight 6 3 2 = -1 ∧
      selbergLegendreWeight 6 3 3 = -1 ∧
      selbergLegendreWeight 6 3 6 = 0 := by
  have hsupp := selbergSumG_reciprocalSieveDensity_six_three.1
  have hm2 : 2 ∈ selbergSupport 6 3 := hsupp.symm ▸ (by decide : 2 ∈ ({1, 2, 3} : Finset ℕ))
  have hm3 : 3 ∈ selbergSupport 6 3 := hsupp.symm ▸ (by decide : 3 ∈ ({1, 2, 3} : Finset ℕ))
  have hm6 : 6 ∉ selbergSupport 6 3 := hsupp.symm ▸ (by decide : 6 ∉ ({1, 2, 3} : Finset ℕ))
  refine ⟨selbergLegendreWeight_one 6 (by norm_num), ?_, ?_,
    selbergLegendreWeight_of_notMem 6 3 hm6⟩
  · rw [selbergLegendreWeight_of_mem 6 3 hm2, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    norm_num
  · rw [selbergLegendreWeight_of_mem 6 3 hm3,
      ArithmeticFunction.moebius_apply_prime Nat.prime_three]
    norm_num

/-- Factored Möbius coordinates of the truncated Eratosthenes–Legendre weights on
`r ∈ selbergSupport P z`. -/
theorem selbergLegendre_mobiusCoord_eq
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} {r : ℕ} (hr : r ∈ selbergSupport P z) :
    selbergMobiusCoord P D z (selbergLegendreWeight P z) r =
      recipExcess D r * normDensity D r *
        ∑ m ∈ (selbergSupport P (z / (r : ℝ))).filter (fun m ↦ Nat.Coprime m r),
          (ArithmeticFunction.moebius m : ℝ) * normDensity D m := by
  obtain ⟨⟨hr1, hrz⟩, hr_sq, hrP⟩ := mem_selbergSupport_iff.mp hr
  have hr_pos : 0 < r := Nat.lt_of_lt_of_le Nat.zero_lt_one hr1
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hz_nonneg : 0 ≤ z :=
    le_of_lt (Nat.pos_of_floor_pos (lt_of_lt_of_le Nat.zero_lt_one (le_trans hr1 hrz)))
  have hmu_sq : ((ArithmeticFunction.moebius r : ℝ)) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hr_sq
  have hmul_mem :
      ∀ {m : ℕ}, m ∈ (selbergSupport P (z / (r : ℝ))).filter (fun m ↦ Nat.Coprime m r) →
        r * m ∈ selbergSupport P z := by
    intro m hm
    rw [Finset.mem_filter, mem_selbergSupport_iff] at hm
    obtain ⟨⟨⟨hm1, hmz⟩, hm_sq, hmP⟩, hcop_mr⟩ := hm
    rw [mem_selbergSupport_iff]
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hr_pos.ne' (Nat.one_le_iff_ne_zero.mp hm1)),
      ?_⟩, (Nat.squarefree_mul hcop_mr.symm).mpr ⟨hr_sq, hm_sq⟩,
      hcop_mr.symm.mul_dvd_of_dvd_of_dvd hrP hmP⟩
    have hm_real : (m : ℝ) ≤ z / (r : ℝ) :=
      le_trans (by exact_mod_cast hmz) (Nat.floor_le (div_nonneg hz_nonneg hr_real_pos.le))
    apply Nat.le_floor
    push_cast
    calc
      (r : ℝ) * (m : ℝ) ≤ (r : ℝ) * (z / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hm_real hr_real_pos.le
      _ = z := mul_div_cancel₀ z hr_real_pos.ne'
  rw [sdq_selbergMobiusCoord_def, Finset.mul_sum, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun m _ ↦ r * m) ?_ ?_ ?_ ?_
  · intro m hm
    exact Finset.mem_filter.mpr ⟨hmul_mem hm, dvd_mul_right r m⟩
  · intro m₁ _ m₂ _ h_eq
    exact Nat.mul_left_cancel hr_pos h_eq
  · intro d hd
    rw [Finset.mem_filter, mem_selbergSupport_iff] at hd
    obtain ⟨⟨⟨_, hdz⟩, hd_sq, hdP⟩, hrd⟩ := hd
    refine ⟨d / r, ?_, Nat.mul_div_cancel' hrd⟩
    have hmul : r * (d / r) = d := Nat.mul_div_cancel' hrd
    obtain ⟨hcop_rq, _, hq_sq⟩ := Nat.squarefree_mul_iff.mp (hmul.symm ▸ hd_sq)
    rw [Finset.mem_filter, mem_selbergSupport_iff]
    refine ⟨⟨⟨Nat.one_le_iff_ne_zero.mpr hq_sq.ne_zero, ?_⟩, hq_sq,
      dvd_of_mul_left_dvd (hmul.symm ▸ hdP)⟩, hcop_rq.symm⟩
    have hd_real : (d : ℝ) ≤ z := le_trans (by exact_mod_cast hdz) (Nat.floor_le hz_nonneg)
    apply Nat.le_floor
    rw [le_div_iff₀' hr_real_pos]
    exact_mod_cast (hmul.symm ▸ hd_real : ((r * (d / r) : ℕ) : ℝ) ≤ z)
  · intro m hm
    have hrm_mem := hmul_mem hm
    rw [Finset.mem_filter, mem_selbergSupport_iff] at hm
    obtain ⟨⟨_, hm_sq, hmP⟩, hcop_mr⟩ := hm
    rw [selbergLegendreWeight_of_mem P z hrm_mem,
      normDensity_mul_coprime D hr_sq hm_sq hrP hmP hcop_mr.symm]
    have hmu_mul :
        (ArithmeticFunction.moebius (r * m) : ℝ) =
          (ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius m : ℝ) := by
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_mr.symm
    rw [hmu_mul]
    calc
      recipExcess D r * normDensity D r *
          ((ArithmeticFunction.moebius m : ℝ) * normDensity D m)
        = (((ArithmeticFunction.moebius r : ℝ)) ^ 2) * recipExcess D r *
            ((ArithmeticFunction.moebius m : ℝ) * normDensity D r * normDensity D m) := by
          rw [hmu_sq, one_mul]
          ring
      _ = (ArithmeticFunction.moebius r : ℝ) * recipExcess D r *
            ((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
              (normDensity D r * normDensity D m)) := by ring

/-- Global quadratic-form comparison (`1 ≤ z`): `Q(λ^{opt}) ≤ Q(λ^{Leg})`, with exact gap
`selbergQuadExcess P D z (selbergLegendreWeight P z)`. -/
theorem selbergLegendre_optWeight_le_quadForm
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) :
    selbergQuadForm P D z (selbergOptWeight P D z) ≤
        selbergQuadForm P D z (selbergLegendreWeight P z) ∧
      selbergQuadForm P D z (selbergLegendreWeight P z) - (selbergSumG P D z)⁻¹ =
        selbergQuadExcess P D z (selbergLegendreWeight P z) := by
  have hcomp := selbergQuadForm_eq_inv_sumG_add_sq P D hz (selbergLegendreWeight_one P hz)
  have hopt := selbergQuadForm_selbergOptWeight P D hz
  have hex := selbergQuadExcess_nonneg P D z (selbergLegendreWeight P z)
  exact ⟨by linarith, by linarith⟩

/-- **Strict Rational Gain of Selberg over Eratosthenes–Legendre at `P = 6, z = 3`**: on
`reciprocalSieveDensity 6`, `y(λ^{Leg}) = (1 / 6, 1 / 2, 2 / 3)` on `{1, 2, 3}` gives
`Q(λ^{Leg}) = 1 / 2`, strictly exceeding `Q(λ^{opt}) = (5 / 2)⁻¹ = 2 / 5`. -/
theorem selbergLegendre_six_three_strict_gap :
    let D := reciprocalSieveDensity 6
    selbergMobiusCoord 6 D 3 (selbergLegendreWeight 6 3) 1 = 1 / 6 ∧
      selbergMobiusCoord 6 D 3 (selbergLegendreWeight 6 3) 2 = 1 / 2 ∧
      selbergMobiusCoord 6 D 3 (selbergLegendreWeight 6 3) 3 = 2 / 3 ∧
      selbergQuadForm 6 D 3 (selbergLegendreWeight 6 3) = 1 / 2 ∧
      selbergQuadForm 6 D 3 (selbergOptWeight 6 D 3) = 2 / 5 ∧
      (selbergSumG 6 D 3)⁻¹ < selbergQuadForm 6 D 3 (selbergLegendreWeight 6 3) := by
  intro D
  obtain ⟨hsupp, hG⟩ := selbergSumG_reciprocalSieveDensity_six_three
  obtain ⟨hw1, hw2, hw3, _⟩ := selbergLegendreWeight_six_three_vals
  have hh1 : recipExcess D 1 = 1 := recipExcess_one D
  have hh2 : recipExcess D 2 = 1 :=
    (recipExcess_reciprocalSieveDensity 6 Nat.prime_two.squarefree).trans
      (by exact_mod_cast (by decide : Nat.totient 2 = 1))
  have hh3 : recipExcess D 3 = 2 :=
    (recipExcess_reciprocalSieveDensity 6 Nat.prime_three.squarefree).trans
      (by exact_mod_cast (by decide : Nat.totient 3 = 2))
  have hnorm : ∀ d : ℕ, normDensity D d = (d : ℝ)⁻¹ := fun d ↦ by
    rw [sdq_normDensity_def, reciprocalSieveDensity_apply, reciprocalSieveDensity_apply]
    norm_num
  have hf1 : (selbergSupport 6 3).filter (fun d ↦ 1 ∣ d) = ({1, 2, 3} : Finset ℕ) :=
    (congrArg (Finset.filter (fun d ↦ 1 ∣ d)) hsupp).trans (by decide)
  have hf2 : (selbergSupport 6 3).filter (fun d ↦ 2 ∣ d) = ({2} : Finset ℕ) :=
    (congrArg (Finset.filter (fun d ↦ 2 ∣ d)) hsupp).trans (by decide)
  have hf3 : (selbergSupport 6 3).filter (fun d ↦ 3 ∣ d) = ({3} : Finset ℕ) :=
    (congrArg (Finset.filter (fun d ↦ 3 ∣ d)) hsupp).trans (by decide)
  have hy1 : selbergMobiusCoord 6 D 3 (selbergLegendreWeight 6 3) 1 = 1 / 6 := by
    rw [sdq_selbergMobiusCoord_def, ArithmeticFunction.moebius_apply_one, hh1, hf1,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hw1, hw2, hw3, hnorm 1, hnorm 2, hnorm 3]
    norm_num
  have hy2 : selbergMobiusCoord 6 D 3 (selbergLegendreWeight 6 3) 2 = 1 / 2 := by
    rw [sdq_selbergMobiusCoord_def, ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      hh2, hf2, Finset.sum_singleton, hw2, hnorm 2]
    norm_num
  have hy3 : selbergMobiusCoord 6 D 3 (selbergLegendreWeight 6 3) 3 = 2 / 3 := by
    rw [sdq_selbergMobiusCoord_def, ArithmeticFunction.moebius_apply_prime Nat.prime_three,
      hh3, hf3, Finset.sum_singleton, hw3, hnorm 3]
    norm_num
  have hq_leg : selbergQuadForm 6 D 3 (selbergLegendreWeight 6 3) = 1 / 2 := by
    rw [selbergQuadForm_eq_sum_mobiusCoord_sq, hsupp,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hy1, hy2, hy3, hh1, hh2, hh3]
    norm_num
  have hq_opt : selbergQuadForm 6 D 3 (selbergOptWeight 6 D 3) = 2 / 5 := by
    rw [selbergQuadForm_selbergOptWeight 6 D (by norm_num), hG]
    norm_num
  refine ⟨hy1, hy2, hy3, hq_leg, hq_opt, ?_⟩
  rw [hG, hq_leg]
  norm_num

/-- Explicit Euler-product formula `h(r) = ∏_{p ∈ r.primeFactors} ((p - 2) / 2)` for
`oddTwinSieveDensity P hP` (`¬ 2 ∣ P`). -/
theorem selbergTwinSieve_recipExcess_eq {P : ℕ} (hP : ¬ 2 ∣ P) (r : ℕ) :
    recipExcess (oddTwinSieveDensity P hP) r =
      ∏ p ∈ r.primeFactors, ((p : ℝ) - 2) / 2 := by
  rw [sdq_recipExcess_def]
  have hg1 : (oddTwinSieveDensity P hP).g 1 = 1 := by
    rw [sdq_oddTwinSieveDensity_apply, Nat.primeFactors_one, Finset.prod_empty]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  rw [hg1, oddTwinSieveDensity_prime hP hp_prime]
  field_simp [hp_ne]

/-- Squarefree density evaluation `g(d) = 2^{ω(d)} / d` for `oddTwinSieveDensity P hP`. -/
theorem selbergTwinSieve_density_eq_pow_card_div
    {P : ℕ} (hP : ¬ 2 ∣ P) {d : ℕ} (hd : Squarefree d) :
    (oddTwinSieveDensity P hP).g d = (2 : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
  rw [sdq_oddTwinSieveDensity_apply, Finset.prod_div_distrib, Finset.prod_const,
    ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]

/-- Explicit numerical evaluation of the odd twin-prime Selberg sieve at `P = 15, z = 5`
(`h(3) = 1 / 2`, `h(5) = 3 / 2`, `G(15, D, 5) = 11 / 3`, and `Q(λ^{opt}) = 3 / 11`). -/
theorem selbergTwinSieve_fifteen_five_eval (hP : ¬ 2 ∣ (15 : ℕ)) :
    selbergSupport 15 5 = ({1, 3, 5} : Finset ℕ) ∧
      recipExcess (oddTwinSieveDensity 15 hP) 3 = 1 / 2 ∧
      recipExcess (oddTwinSieveDensity 15 hP) 5 = 3 / 2 ∧
      selbergSumG 15 (oddTwinSieveDensity 15 hP) 5 = 11 / 3 ∧
      selbergQuadForm 15 (oddTwinSieveDensity 15 hP) 5
        (selbergOptWeight 15 (oddTwinSieveDensity 15 hP) 5) = 3 / 11 := by
  have hsq15 : Squarefree (15 : ℕ) := (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr
    ⟨Nat.prime_three.squarefree, (by decide : Nat.Prime 5).squarefree⟩
  have hsupp : selbergSupport 15 5 = ({1, 3, 5} : Finset ℕ) :=
    (sdq_selbergSupport_of_sqfree_floor hsq15 (by norm_num : ⌊(5 : ℝ)⌋₊ = 5)).trans (by decide)
  have hh3 : recipExcess (oddTwinSieveDensity 15 hP) 3 = 1 / 2 := by
    rw [selbergTwinSieve_recipExcess_eq hP 3, Nat.prime_three.primeFactors, Finset.prod_singleton]
    norm_num
  have hh5 : recipExcess (oddTwinSieveDensity 15 hP) 5 = 3 / 2 := by
    rw [selbergTwinSieve_recipExcess_eq hP 5, (by decide : Nat.Prime 5).primeFactors,
      Finset.prod_singleton]
    norm_num
  have hG : selbergSumG 15 (oddTwinSieveDensity 15 hP) 5 = 11 / 3 := by
    rw [sdq_selbergSumG_def, hsupp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, recipExcess_one, hh3, hh5]
    norm_num
  refine ⟨hsupp, hh3, hh5, hG, ?_⟩
  rw [selbergQuadForm_selbergOptWeight 15 (oddTwinSieveDensity 15 hP) (by norm_num), hG]
  norm_num

private lemma sdq_card_divisors_sqfree {d : ℕ} (hd : Squarefree d) :
    d.divisors.card = 2 ^ d.primeFactors.card := by
  rw [Nat.card_divisors hd.ne_zero]
  have hcongr : ∀ p ∈ d.primeFactors, d.factorization p + 1 = 2 := by
    intro p hp
    have hle : d.factorization p ≤ 1 := hd.natFactorization_le_one p
    rw [Nat.mem_primeFactors] at hp
    have hpos : 1 ≤ d.factorization p := (hp.1.dvd_iff_one_le_factorization hp.2.2).mp hp.2.1
    omega
  rw [Finset.prod_congr rfl hcongr, Finset.prod_const]

private lemma sdq_twin_gcd_split {d n : ℕ} (hd : Squarefree d) (hd2 : ¬ 2 ∣ d) :
    (d ∣ n * (n + 2) → Nat.gcd d n ∣ n ∧ (d / Nat.gcd d n) ∣ (n + 2)) ∧
      (∀ k : ℕ, k ∣ d → k ∣ n → (d / k) ∣ (n + 2) → d ∣ n * (n + 2) ∧ Nat.gcd d n = k) := by
  refine ⟨?_, ?_⟩
  · intro h_dvd
    set k := Nat.gcd d n
    have hkd : k ∣ d := Nat.gcd_dvd_left d n
    have hkn : k ∣ n := Nat.gcd_dvd_right d n
    refine ⟨hkn, ?_⟩
    set m := d / k
    have hkm : k * m = d := Nat.mul_div_cancel' hkd
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkd (Nat.pos_of_ne_zero hd.ne_zero)
    have hnq : k * (n / k) = n := Nat.mul_div_cancel' hkn
    have hcop_mnq : Nat.Coprime m (n / k) := by
      apply Nat.eq_of_mul_eq_mul_left hk_pos
      calc
        k * Nat.gcd m (n / k) = Nat.gcd (k * m) (k * (n / k)) :=
          (Nat.gcd_mul_left k m (n / k)).symm
        _ = Nat.gcd d n := by rw [hkm, hnq]
        _ = k * 1 := (mul_one k).symm
    have hmul_dvd : k * m ∣ k * ((n / k) * (n + 2)) := by
      calc
        k * m = d := hkm
        _ ∣ n * (n + 2) := h_dvd
        _ = k * ((n / k) * (n + 2)) := by rw [← mul_assoc, hnq]
    exact hcop_mnq.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hk_pos).mp hmul_dvd)
  · intro k hkd hkn hm_dvd
    set m := d / k
    have hkm : k * m = d := Nat.mul_div_cancel' hkd
    refine ⟨hkm ▸ mul_dvd_mul hkn hm_dvd, Nat.dvd_antisymm ?_ (Nat.dvd_gcd hkd hkn)⟩
    have hnq : k * (n / k) = n := Nat.mul_div_cancel' hkn
    have hg_eq : Nat.gcd d n = k * Nat.gcd m (n / k) := by
      calc
        Nat.gcd d n = Nat.gcd (k * m) (k * (n / k)) := by rw [hkm, hnq]
        _ = k * Nat.gcd m (n / k) := Nat.gcd_mul_left k m (n / k)
    set g := Nat.gcd m (n / k)
    have hgm : g ∣ m := Nat.gcd_dvd_left m (n / k)
    have hgn : g ∣ n := dvd_trans (Nat.gcd_dvd_right m (n / k)) ⟨k, by rw [mul_comm, hnq]⟩
    have hg2 : g ∣ 2 := (Nat.dvd_add_right hgn).mp (dvd_trans hgm hm_dvd)
    have hgd : g ∣ d := dvd_trans hgm ⟨k, by rw [mul_comm, hkm]⟩
    have hg1 : g = 1 :=
      ((Nat.dvd_prime Nat.prime_two).mp hg2).resolve_right (fun hg_two ↦ hd2 (hg_two ▸ hgd))
    rw [hg_eq, hg1, mul_one]

private lemma sdq_crt_pair_card_Ioc {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hcop : Nat.Coprime k m) (M : ℕ) :
    ((Finset.Ioc M (M + k * m)).filter (fun n ↦ k ∣ n ∧ m ∣ (n + 2))).card = 1 := by
  set d := k * m
  have hd_pos : 0 < d := Nat.mul_pos hk hm
  set cr := Nat.chineseRemainder hcop 0 (2 * m - 2)
  set c : ℕ := cr.val
  have hc_lt : c < d := Nat.chineseRemainder_lt_mul hcop 0 (2 * m - 2) hk.ne' hm.ne'
  have hc_k : k ∣ c := Nat.modEq_zero_iff_dvd.mp cr.prop.1
  have hc_m : m ∣ c + 2 := by
    have hmod : c + 2 ≡ (2 * m - 2) + 2 [MOD m] := cr.prop.2.add_right 2
    rw [show 2 * m - 2 + 2 = 2 * m by omega] at hmod
    exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr ⟨2, by ring⟩))
  set rM := M % d
  have hrM_lt : rM < d := Nat.mod_lt M hd_pos
  have hdivM : d * (M / d) + rM = M := Nat.div_add_mod M d
  set q₀ : ℕ := if rM < c then M / d else M / d + 1
  set n₀ : ℕ := d * q₀ + c
  have hn₀_mem : n₀ ∈ (Finset.Ioc M (M + d)).filter (fun n ↦ k ∣ n ∧ m ∣ (n + 2)) := by
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨?_, dvd_add (dvd_mul_of_dvd_left (dvd_mul_right k m) q₀) hc_k, ?_⟩
    · dsimp only [n₀, q₀]
      by_cases hlt : rM < c
      · rw [ite_eq_left hlt]
        exact ⟨by omega, by omega⟩
      · have hd_expand : d * (M / d + 1) = d * (M / d) + d := by ring
        rw [ite_eq_right hlt]
        exact ⟨by omega, by omega⟩
    · rw [add_assoc]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left m k) q₀) hc_m
  have huniq :
      ∀ n ∈ (Finset.Ioc M (M + d)).filter (fun n ↦ k ∣ n ∧ m ∣ (n + 2)), n = n₀ := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn hn₀_mem
    have hsub_dvd : ∀ a b : ℕ, a ≤ b → b < a + d →
        (k ∣ a ∧ m ∣ a + 2) → (k ∣ b ∧ m ∣ b + 2) → a = b := by
      intro a b hab hlt_ab ha hb
      have hk_diff : k ∣ b - a := Nat.dvd_sub hb.1 ha.1
      have hm_diff : m ∣ b - a := by
        have h2 : m ∣ (b + 2) - (a + 2) := Nat.dvd_sub hb.2 ha.2
        rwa [show (b + 2) - (a + 2) = b - a by omega] at h2
      have hd_diff : d ∣ b - a := hcop.mul_dvd_of_dvd_of_dvd hk_diff hm_diff
      by_contra hne
      have hle_diff : d ≤ b - a := Nat.le_of_dvd (by omega) hd_diff
      omega
    rcases le_total n n₀ with hle | hle
    · exact hsub_dvd n n₀ hle (by omega) hn.2 hn₀_mem.2
    · exact (hsub_dvd n₀ n hle (by omega) hn₀_mem.2 hn.2).symm
  have hsing : (Finset.Ioc M (M + d)).filter (fun n ↦ k ∣ n ∧ m ∣ (n + 2)) = {n₀} := by
    ext n
    rw [Finset.mem_singleton]
    exact ⟨fun hn ↦ huniq n hn, fun h ↦ h ▸ hn₀_mem⟩
  rw [hsing, Finset.card_singleton]

/-- Prime shifted-pair congruence count (`ω(p) = 2`): for every odd prime `p` (`p ≠ 2`), the
polynomial congruence `p ∣ n * (n + 2)` has exactly `2` solutions `{0, p - 2}` in `Finset.range p`.
-/
theorem selbergTwinSieve_prime_congruence_card {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((Finset.range p).filter (fun n ↦ p ∣ n * (n + 2))).card = 2 := by
  have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  have hset : (Finset.range p).filter (fun n ↦ p ∣ n * (n + 2)) = {0, p - 2} := by
    ext n
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hn_lt, hdvd⟩
      rcases hp.dvd_mul.mp hdvd with hpn | ⟨k, hk⟩
      · left
        by_contra h0
        linarith [Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hpn]
      · right
        have hk0 : k ≠ 0 := by
          rintro rfl
          omega
        have hk_lt2 : k < 2 := by
          by_contra hge
          nlinarith [show 2 ≤ k by omega]
        have hk1 : k = 1 := by omega
        rw [hk1, mul_one] at hk
        omega
    · rintro (rfl | rfl)
      · exact ⟨hp.pos, by simp⟩
      · exact ⟨by omega, (show p - 2 + 2 = p by omega).symm ▸ dvd_mul_left p (p - 2)⟩
  rw [hset, Finset.card_pair (by omega)]

/-- Chinese Remainder Theorem shifted-pair block count on consecutive intervals of length `d`:
for every odd squarefree modulus `d` (`Squarefree d`, `¬ 2 ∣ d`) and offset `M : ℕ`,
`Finset.Ioc M (M + d)` contains `2 ^ d.primeFactors.card` integers `n` with `d ∣ n * (n + 2)`. -/
theorem selbergTwinSieve_sqfree_congruence_card
    {d : ℕ} (hd : Squarefree d) (hd2 : ¬ 2 ∣ d) (M : ℕ) :
    ((Finset.Ioc M (M + d)).filter (fun n ↦ d ∣ n * (n + 2))).card =
      2 ^ d.primeFactors.card := by
  have hd_ne : d ≠ 0 := hd.ne_zero
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne
  set B := Finset.Ioc M (M + d)
  have hbiUnion :
      B.filter (fun n ↦ d ∣ n * (n + 2)) =
        d.divisors.biUnion (fun k ↦ B.filter (fun n ↦ k ∣ n ∧ (d / k) ∣ (n + 2))) := by
    ext n
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hnB, hdvd⟩
      exact ⟨Nat.gcd d n, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left d n, hd_ne⟩,
        Finset.mem_filter.mpr ⟨hnB, (sdq_twin_gcd_split hd hd2).1 hdvd⟩⟩
    · rintro ⟨k, hk_div, hn_filt⟩
      rw [Nat.mem_divisors] at hk_div
      rw [Finset.mem_filter] at hn_filt
      exact ⟨hn_filt.1, ((sdq_twin_gcd_split hd hd2).2 k hk_div.1 hn_filt.2.1 hn_filt.2.2).1⟩
  have hdisj :
      (d.divisors : Set ℕ).PairwiseDisjoint
        (fun k ↦ B.filter (fun n ↦ k ∣ n ∧ (d / k) ∣ (n + 2))) := by
    intro k₁ hk₁ k₂ hk₂ hne
    change Disjoint (B.filter (fun n ↦ k₁ ∣ n ∧ (d / k₁) ∣ (n + 2)))
      (B.filter (fun n ↦ k₂ ∣ n ∧ (d / k₂) ∣ (n + 2)))
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rw [Finset.mem_coe, Nat.mem_divisors] at hk₁ hk₂
    rw [Finset.mem_filter] at hn₁ hn₂
    have hg₁ := ((sdq_twin_gcd_split hd hd2).2 k₁ hk₁.1 hn₁.2.1 hn₁.2.2).2
    have hg₂ := ((sdq_twin_gcd_split hd hd2).2 k₂ hk₂.1 hn₂.2.1 hn₂.2.2).2
    exact hne (hg₁.symm.trans hg₂)
  rw [hbiUnion, Finset.card_biUnion hdisj]
  have hcard_one :
      ∀ k ∈ d.divisors, (B.filter (fun n ↦ k ∣ n ∧ (d / k) ∣ (n + 2))).card = 1 := by
    intro k hk
    rw [Nat.mem_divisors] at hk
    have hkm : k * (d / k) = d := Nat.mul_div_cancel' hk.1
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk.1 hd_pos
    have hm_pos : 0 < d / k := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hk.1) hd_pos
    have hcop : Nat.Coprime k (d / k) := (Nat.squarefree_mul_iff.mp (hkm.symm ▸ hd)).1
    have hstep := sdq_crt_pair_card_Ioc hk_pos hm_pos hcop M
    rwa [hkm] at hstep
  rw [Finset.sum_congr rfl hcard_one, Finset.sum_const, smul_eq_mul, mul_one,
    sdq_card_divisors_sqfree hd]

private lemma sdq_Ioc_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    Finset.Ioc a c = Finset.Ioc a b ∪ Finset.Ioc b c ∧
      Disjoint (Finset.Ioc a b) (Finset.Ioc b c) := by
  refine ⟨?_, ?_⟩
  · ext n
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  · rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rw [Finset.mem_Ioc] at hn₁ hn₂
    omega

private lemma sdq_twin_mult_Icc_bounds
    {d : ℕ} (hd : Squarefree d) (hd2 : ¬ 2 ∣ d) (N : ℕ) :
    (N / d) * 2 ^ d.primeFactors.card ≤
        ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n * (n + 2))).card ∧
      ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n * (n + 2))).card ≤
        (N / d) * 2 ^ d.primeFactors.card + 2 ^ d.primeFactors.card := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hmult_blocks : ∀ q : ℕ,
      ((Finset.Ioc 0 (q * d)).filter (fun n ↦ d ∣ n * (n + 2))).card =
        q * 2 ^ d.primeFactors.card := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hmul_succ : (q + 1) * d = q * d + d := by ring
      obtain ⟨hunion, hdisj⟩ := sdq_Ioc_split (Nat.zero_le (q * d)) (Nat.le_add_right (q * d) d)
      rw [hmul_succ, hunion, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        ih, selbergTwinSieve_sqfree_congruence_card hd hd2 (q * d)]
      ring
  set q := N / d
  set u := N % d
  have hN_eq : q * d + u = N := by
    rw [mul_comm]
    exact Nat.div_add_mod N d
  have hu_lt : u < d := Nat.mod_lt N hd_pos
  have hIcc_eq : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  obtain ⟨hunion, hdisj⟩ := sdq_Ioc_split (Nat.zero_le (q * d)) (Nat.le_add_right (q * d) u)
  have htail_le :
      ((Finset.Ioc (q * d) (q * d + u)).filter (fun n ↦ d ∣ n * (n + 2))).card ≤
        2 ^ d.primeFactors.card := by
    have hsub := Finset.Ioc_subset_Ioc_right (a := q * d) (by omega : q * d + u ≤ q * d + d)
    calc
      ((Finset.Ioc (q * d) (q * d + u)).filter (fun n ↦ d ∣ n * (n + 2))).card
        ≤ ((Finset.Ioc (q * d) (q * d + d)).filter (fun n ↦ d ∣ n * (n + 2))).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      _ = 2 ^ d.primeFactors.card := selbergTwinSieve_sqfree_congruence_card hd hd2 (q * d)
  rw [hIcc_eq, ← hN_eq, hunion, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), hmult_blocks q]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left htail_le _⟩

private lemma sdq_twin_image_injOn (N : ℕ) :
    Set.InjOn (fun n : ℕ ↦ n * (n + 2)) (Finset.Icc 1 N) := by
  intro n₁ _ n₂ _ h_eq
  dsimp only at h_eq
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · nlinarith
  · rfl
  · nlinarith

/-- **Shifted-Pair Level-Distribution Remainder Bound** (`|r_d| ≤ 2^{ω(d)}`): on the twin-prime
product set `S_N = {n(n + 2) : 1 ≤ n ≤ N}` with unit weights, scale `X = N`, and
`oddTwinSieveDensity P hP` (`¬ 2 ∣ P`), every squarefree divisor `d ∣ P` satisfies
`|sieveRemainder S_N 1 N g d| ≤ 2 ^ d.primeFactors.card`. -/
theorem selbergTwinSieve_remainder_le_two_pow
    {P : ℕ} (hP : ¬ 2 ∣ P) (N : ℕ) {d : ℕ} (hd : Squarefree d) (hdP : d ∣ P) :
    |sieveRemainder ((Finset.Icc 1 N).image (fun n ↦ n * (n + 2)))
        (fun _ ↦ (1 : ℝ)) (N : ℝ) (oddTwinSieveDensity P hP).g d| ≤
      (2 : ℝ) ^ d.primeFactors.card := by
  have hd2 : ¬ 2 ∣ d := fun h2 ↦ hP (dvd_trans h2 hdP)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hinj := sdq_twin_image_injOn N
  have hmult_eq :
      divisorMultiplesSum ((Finset.Icc 1 N).image (fun n ↦ n * (n + 2))) (fun _ ↦ (1 : ℝ)) d =
        (((Finset.Icc 1 N).filter (fun n ↦ d ∣ n * (n + 2))).card : ℝ) := by
    rw [sdq_divisorMultiplesSum_def, Finset.filter_image,
      Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
  obtain ⟨hlo_nat, hhi_nat⟩ := sdq_twin_mult_Icc_bounds hd hd2 N
  have hlo : (((N / d : ℕ) : ℝ) * (2 : ℝ) ^ d.primeFactors.card) ≤
      (((Finset.Icc 1 N).filter (fun n ↦ d ∣ n * (n + 2))).card : ℝ) := by exact_mod_cast hlo_nat
  have hhi : (((Finset.Icc 1 N).filter (fun n ↦ d ∣ n * (n + 2))).card : ℝ) ≤
      ((N / d : ℕ) : ℝ) * (2 : ℝ) ^ d.primeFactors.card + (2 : ℝ) ^ d.primeFactors.card := by
    exact_mod_cast hhi_nat
  have hdiv_real : (d : ℝ) * ((N / d : ℕ) : ℝ) + ((N % d : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.div_add_mod N d
  have hu_lt : ((N % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt N hd_pos
  have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ d.primeFactors.card := pow_nonneg (by norm_num) _
  have hsplit_N : (N : ℝ) * ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ)) =
      ((N / d : ℕ) : ℝ) * (2 : ℝ) ^ d.primeFactors.card +
        (((N % d : ℕ) : ℝ) / (d : ℝ)) * (2 : ℝ) ^ d.primeFactors.card := by
    field_simp [hd_real_pos.ne']
    linarith
  have hfrac_nonneg : 0 ≤ (((N % d : ℕ) : ℝ) / (d : ℝ)) * (2 : ℝ) ^ d.primeFactors.card :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) hd_real_pos.le) hpow_nonneg
  have hfrac_le : (((N % d : ℕ) : ℝ) / (d : ℝ)) * (2 : ℝ) ^ d.primeFactors.card ≤
      (2 : ℝ) ^ d.primeFactors.card := by
    nlinarith [(div_le_one hd_real_pos).mpr hu_lt.le]
  rw [sdq_sieveRemainder_def, hmult_eq, selbergTwinSieve_density_eq_pow_card_div hP hd,
    hsplit_N, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Explicit Selberg Twin-Prime Shifted-Pair $\Lambda^2$ Upper Bound**
(Friedlander–Iwaniec, *Opera de Cribro*, Theorem 7.1 and §7.4): for every odd sifting modulus
`P : ℕ` (`¬ 2 ∣ P`), interval length `N : ℕ`, and truncation level `1 ≤ z`,
`#{n ∈ [1, N] : gcd(n(n + 2), P) = 1} ≤ N / G(P, D_{twin}, z) + ∑_{d₁, d₂} 2^{ω([d₁, d₂])}`. -/
theorem selbergTwinSieve_shifted_pair_bound
    {P : ℕ} (hP : ¬ 2 ∣ P) (N : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    (((Finset.Icc 1 N).filter (fun n ↦ Nat.Coprime (n * (n + 2)) P)).card : ℝ) ≤
      (N : ℝ) / selbergSumG P (oddTwinSieveDensity P hP) z +
        ∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
          (2 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card := by
  set S := (Finset.Icc 1 N).image (fun n ↦ n * (n + 2))
  have hinj := sdq_twin_image_injOn N
  have hsift_eq :
      siftedWeightSum S (fun _ ↦ (1 : ℝ)) P =
        (((Finset.Icc 1 N).filter (fun n ↦ Nat.Coprime (n * (n + 2)) P)).card : ℝ) := by
    rw [sdq_siftedWeightSum_def, Finset.filter_image,
      Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
  have hg1 : (oddTwinSieveDensity P hP).g 1 = 1 := by
    rw [sdq_oddTwinSieveDensity_apply, Nat.primeFactors_one, Finset.prod_empty]
  have hbase :=
    selberg_lambda_sq_sieve_bound S (a := fun _ ↦ (1 : ℝ)) (N : ℝ) P
      (oddTwinSieveDensity P hP) (fun _ _ ↦ zero_le_one) hz
  rw [hsift_eq, hg1, one_mul] at hbase
  have hrem_sum :
      (∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
        |sieveRemainder S (fun _ ↦ (1 : ℝ)) (N : ℝ)
          (oddTwinSieveDensity P hP).g (Nat.lcm d₁ d₂)|) ≤
      ∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
        (2 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card := by
    refine Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum fun d₂ hd₂ ↦ ?_
    obtain ⟨_, hd₁_sq, hd₁P⟩ := mem_selbergSupport_iff.mp hd₁
    obtain ⟨_, hd₂_sq, hd₂P⟩ := mem_selbergSupport_iff.mp hd₂
    exact selbergTwinSieve_remainder_le_two_pow hP N
      (squarefree_lcm hd₁_sq hd₂_sq) (Nat.lcm_dvd hd₁P hd₂P)
  linarith

/-! ### 4. Simultaneous Composite Non-Vacuity (`P = 30, z = 6`) and Sharpness Theorems -/

/-- **Simultaneous Concrete Non-Vacuity Witness on `P = 30, z = 6`**: on `P = 30 = 2 * 3 * 5`
with `reciprocalSieveDensity 30` at `z = 6`, simultaneously certifies `{1, 2, 3, 5, 6}`,
`G = 13 / 4`, interior optimal weights `-12 / 13` and `-5 / 13`, the KKT normal equations,
`|λ_d^{opt}| ≤ 1`, and the sifted upper bound on `Finset.Ioc 0 30`. -/
theorem selbergDiagonal_nonvacuity_thirty_six :
    let D := reciprocalSieveDensity 30
    selbergSupport 30 6 = ({1, 2, 3, 5, 6} : Finset ℕ) ∧
      selbergSumG 30 D 6 = 13 / 4 ∧
      (selbergOptWeight 30 D 6 2 = -12 / 13 ∧ selbergOptWeight 30 D 6 5 = -5 / 13) ∧
      (∀ d ∈ selbergSupport 30 6,
        (∑ d₂ ∈ selbergSupport 30 6,
          selbergOptWeight 30 D 6 d₂ * (D.g (Nat.lcm d d₂) / D.g 1)) =
          if d = 1 then 4 / 13 else 0) ∧
      (∀ d : ℕ, |selbergOptWeight 30 D 6 d| ≤ 1) ∧
      siftedWeightSum (Finset.Ioc 0 30) (fun _ ↦ (1 : ℝ)) 30 ≤ 120 / 13 + 25 := by
  intro D
  have hsq6 : Squarefree (6 : ℕ) := (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
    ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  have hsq30 : Squarefree (30 : ℕ) := (Nat.squarefree_mul (by decide : Nat.Coprime 6 5)).mpr
    ⟨hsq6, (by decide : Nat.Prime 5).squarefree⟩
  have hsupp : selbergSupport 30 6 = ({1, 2, 3, 5, 6} : Finset ℕ) :=
    (sdq_selbergSupport_of_sqfree_floor hsq30 (by norm_num : ⌊(6 : ℝ)⌋₊ = 6)).trans (by decide)
  have hh2 : recipExcess D 2 = 1 := (recipExcess_reciprocalSieveDensity 30
    Nat.prime_two.squarefree).trans (by exact_mod_cast (by decide : Nat.totient 2 = 1))
  have hh3 : recipExcess D 3 = 2 := (recipExcess_reciprocalSieveDensity 30
    Nat.prime_three.squarefree).trans (by exact_mod_cast (by decide : Nat.totient 3 = 2))
  have hh5 : recipExcess D 5 = 4 := (recipExcess_reciprocalSieveDensity 30
    (by decide : Nat.Prime 5).squarefree).trans (by exact_mod_cast (by decide : Nat.totient 5 = 4))
  have hh6 : recipExcess D 6 = 2 := (recipExcess_reciprocalSieveDensity 30 hsq6).trans
    (by exact_mod_cast (by decide : Nat.totient 6 = 2))
  have hG : selbergSumG 30 D 6 = 13 / 4 := by
    rw [sdq_selbergSumG_def, hsupp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      recipExcess_one, hh2, hh3, hh5, hh6]
    norm_num
  have hnorm : ∀ d : ℕ, normDensity D d = (d : ℝ)⁻¹ := fun d ↦ by
    rw [sdq_normDensity_def, reciprocalSieveDensity_apply, reciprocalSieveDensity_apply]
    norm_num
  have hw2 : selbergOptWeight 30 D 6 2 = -12 / 13 := by
    have hm2 : 2 ∈ selbergSupport 30 6 :=
      hsupp.symm ▸ (by decide : 2 ∈ ({1, 2, 3, 5, 6} : Finset ℕ))
    have hf2 := (congrArg (Finset.filter (fun r ↦ 2 ∣ r)) hsupp).trans (by decide : _ = {2, 6})
    rw [sdq_selbergOptWeight_def, ite_eq_left hm2,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two, hnorm 2, hG, hf2,
      Finset.sum_insert (by decide), Finset.sum_singleton, hh2, hh6]
    norm_num
  have hw5 : selbergOptWeight 30 D 6 5 = -5 / 13 := by
    have hm5 : 5 ∈ selbergSupport 30 6 :=
      hsupp.symm ▸ (by decide : 5 ∈ ({1, 2, 3, 5, 6} : Finset ℕ))
    have hf5 := (congrArg (Finset.filter (fun r ↦ 5 ∣ r)) hsupp).trans (by decide : _ = {5})
    rw [sdq_selbergOptWeight_def, ite_eq_left hm5,
      ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5), hnorm 5, hG, hf5,
      Finset.sum_singleton, hh5]
    norm_num
  have hkkt : ∀ d ∈ selbergSupport 30 6,
      (∑ d₂ ∈ selbergSupport 30 6, selbergOptWeight 30 D 6 d₂ * (D.g (Nat.lcm d d₂) / D.g 1)) =
        if d = 1 then 4 / 13 else 0 := by
    intro d hd
    rw [selbergKKT_normal_equations_optWeight 30 D (by norm_num : (1 : ℝ) ≤ 6) hd, hG]
    split_ifs
    · norm_num
    · rfl
  have hsift : siftedWeightSum (Finset.Ioc 0 30) (fun _ ↦ (1 : ℝ)) 30 ≤ 120 / 13 + 25 := by
    have hb := siftedWeightSum_Ioc_le_card_sq 30 0 30 (by norm_num : (1 : ℝ) ≤ 6)
    have hcard : (selbergSupport 30 6).card = 5 :=
      (congrArg Finset.card hsupp).trans (by decide)
    rw [zero_add, hG, hcard] at hb
    linarith
  exact ⟨hsupp, hG, ⟨hw2, hw5⟩, hkkt, abs_selbergOptWeight_le_one 30 D 6, hsift⟩

/-- **Sharpness of Support Truncation in KKT Uniqueness and Subspace Monotonicity**:
(1) modifying `selbergOptWeight` at `d = 0` breaks global function equality without support
vanishing while preserving `lam 1 = 1`, KKT orthogonality, and `Q(lam) = G⁻¹`, and
(2) when `selbergSupport 6 5 = selbergSupport 6 3`, `Q_5(λ^{opt}) = Q_3(λ^{opt})`. -/
theorem selbergDiagonal_sharpness_support_truncation :
    (∀ (P : ℕ) (D : SelbergDensity P) {z : ℝ}, 1 ≤ z →
      ∃ lam : ℕ → ℝ,
        lam ≠ selbergOptWeight P D z ∧
        lam 1 = 1 ∧
        (∀ nu : ℕ → ℝ, nu 1 = 0 → selbergBilinearForm P D z lam nu = 0) ∧
        selbergQuadForm P D z lam = (selbergSumG P D z)⁻¹) ∧
    (selbergSupport 6 3 = selbergSupport 6 5 ∧
      selbergQuadForm 6 (reciprocalSieveDensity 6) 5
        (selbergOptWeight 6 (reciprocalSieveDensity 6) 5) =
      selbergQuadForm 6 (reciprocalSieveDensity 6) 3
        (selbergOptWeight 6 (reciprocalSieveDensity 6) 3)) := by
  refine ⟨?_, ?_⟩
  · intro P D z hz
    let lam : ℕ → ℝ := fun d ↦ if d = 0 then 1 else selbergOptWeight P D z d
    have h0_not : 0 ∉ selbergSupport P z := by
      rw [mem_selbergSupport_iff]
      omega
    have hne : lam ≠ selbergOptWeight P D z := by
      intro heq
      have h0 := congrFun heq 0
      dsimp only [lam] at h0
      rw [ite_eq_left rfl, selbergOptWeight_support P D z h0_not] at h0
      norm_num at h0
    have hcongr : ∀ d ∈ selbergSupport P z, lam d = selbergOptWeight P D z d :=
      fun d hd ↦ ite_eq_right (fun h : d = 0 ↦ h0_not (h ▸ hd))
    refine ⟨lam, hne, ?_, ?_, ?_⟩
    · dsimp only [lam]
      rw [ite_eq_right one_ne_zero, selbergOptWeight_one P D hz]
    · intro nu hnu1
      have hbil :
          selbergBilinearForm P D z lam nu =
            selbergBilinearForm P D z (selbergOptWeight P D z) nu := by
        rw [sdq_selbergBilinearForm_def, sdq_selbergBilinearForm_def]
        refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
        rw [hcongr d₁ hd₁]
      rw [hbil, selbergBilinearForm_comm, selbergBilinearForm_selbergOptWeight_right P D hz nu,
        hnu1, zero_mul]
    · rw [selbergQuadForm_congr_on_support hcongr, selbergQuadForm_selbergOptWeight P D hz]
  · have hsq6 : Squarefree (6 : ℕ) :=
      (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
        ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
    have hsupp3 := selbergSumG_reciprocalSieveDensity_six_three.1
    have hsupp5 : selbergSupport 6 5 = ({1, 2, 3} : Finset ℕ) :=
      (sdq_selbergSupport_of_sqfree_floor hsq6 (by norm_num : ⌊(5 : ℝ)⌋₊ = 5)).trans (by decide)
    have hsupp_eq : selbergSupport 6 3 = selbergSupport 6 5 := hsupp3.trans hsupp5.symm
    refine ⟨hsupp_eq, ?_⟩
    rw [selbergQuadForm_selbergOptWeight 6 (reciprocalSieveDensity 6) (by norm_num),
      selbergQuadForm_selbergOptWeight 6 (reciprocalSieveDensity 6) (by norm_num),
      sdq_selbergSumG_def, sdq_selbergSumG_def, hsupp_eq]

/-- **Sharpness of the Sieve Normalization `λ_1 = 1`**: for `1 ≤ z` and `|c| < 1`, scaling
`selbergOptWeight` by `c` violates both `G⁻¹ ≤ Q(lam)` and the pointwise sifted majorant on `{1}`.
-/
theorem selbergDiagonal_sharpness_norm_constraint
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) {c : ℝ} (hc : |c| < 1) :
    let lam : ℕ → ℝ := fun d ↦ c * selbergOptWeight P D z d
    (∀ d, d ∉ selbergSupport P z → lam d = 0) ∧
      selbergQuadForm P D z lam < (selbergSumG P D z)⁻¹ ∧
      (∑ n ∈ ({1} : Finset ℕ),
        (1 : ℝ) * (∑ d ∈ (selbergSupport P z).filter (fun d ↦ d ∣ n), lam d) ^ 2) <
        siftedWeightSum ({1} : Finset ℕ) (fun _ ↦ (1 : ℝ)) P := by
  intro lam
  have hc_sq : c ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg c]
  have hG_inv_pos : 0 < (selbergSumG P D z)⁻¹ := inv_pos.mpr (selbergSumG_pos P D hz)
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    dsimp only [lam]
    rw [selbergOptWeight_support P D z hd, mul_zero]
  · dsimp only [lam]
    rw [selbergQuadForm_smul, selbergQuadForm_selbergOptWeight P D hz]
    nlinarith
  · have hfilt1 : (selbergSupport P z).filter (fun d ↦ d ∣ 1) = {1} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ Nat.dvd_one.mp h.2,
        fun h ↦ ⟨h ▸ one_mem_selbergSupport P hz, h ▸ dvd_rfl⟩⟩
    have hsift1 : siftedWeightSum ({1} : Finset ℕ) (fun _ ↦ (1 : ℝ)) P = 1 := by
      rw [sdq_siftedWeightSum_def]
      have hcop : ({1} : Finset ℕ).filter (fun n ↦ Nat.Coprime n P) = {1} := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨And.left, fun h ↦ ⟨h, h ▸ Nat.coprime_one_left P⟩⟩
      rw [hcop, Finset.sum_singleton]
    rw [Finset.sum_singleton, hfilt1, Finset.sum_singleton]
    dsimp only [lam]
    rw [selbergOptWeight_one P D hz, mul_one, one_mul, hsift1]
    exact hc_sq

/-- **Sharpness of Friedlander–Iwaniec Lemma 7.2's Uniform Constant `1`**: at `P = 6`, `z = 6`,
and `reciprocalSieveDensity 6`, `d = 2 > 1` achieves `|selbergOptWeight 6 D 6 2| = 1`, proving no
constant `C < 1` uniformly bounds `|selbergOptWeight P D z d|` on nontrivial divisors `d > 1`. -/
theorem selbergDiagonal_sharpness_optWeight_abs_one :
    |selbergOptWeight 6 (reciprocalSieveDensity 6) 6 2| = 1 ∧
      ∀ C : ℝ, C < 1 →
        ¬ (∀ (P : ℕ) (D : SelbergDensity P) (z : ℝ) (d : ℕ),
          1 < d → |selbergOptWeight P D z d| ≤ C) := by
  have habs : |selbergOptWeight 6 (reciprocalSieveDensity 6) 6 2| = 1 := by
    rw [selbergOptWeight_six_reciprocal.2.1]
    norm_num
  refine ⟨habs, fun C hC hbound ↦ ?_⟩
  have hle := hbound 6 (reciprocalSieveDensity 6) 6 2 (by decide)
  linarith

end PaperLib.NumberTheory.Sieve.ProgressionSieve
