/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PolyLaplacian.SphereCommutator
public import PaperLib.Geometry.Riemannian.PolyLaplacian.Spectrum

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Spherical Poly-Laplacian Commutator Estimates and Closed-Sphere Eigenvalues

Establishes under standard Lean axioms coefficient positivity and sharp binomial upper bounds for
the recursive spherical commutator polynomials `sphereCommP` and `sphereCommR`, the higher-order
spherical poly-Laplacian commutator trace inequality on arbitrary open domains `Ω ⊆ Sⁿ`, and the
exact low-lying variational spectrum of `(-Δ)^p` on the closed round unit sphere `Sⁿ`:

1. **Exact low-dimensional evaluations and coefficient nonnegativity**
   (`coeff_sphereCommP_zero`, `coeff_sphereCommP_nonneg`, `coeff_sphereCommR_nonneg`,
   `coeff_sphereCommP_one_dim`, `coeff_sphereCommR_one_dim`).
2. **Domination recurrence and binomial–Wallis coefficient bound** (`coeff_sphereCommP_le`):
   for `1 ≤ n`, `2 ≤ p`, and `1 ≤ m < p`,
   `[X^m] P_p(X) ≤ C(p, m) n^{p - m} + 4 (2^p - p - 1) C(p - 2, m - 1) n^{p - 1 - m}`.
3. **Spherical poly-Laplacian commutator trace estimate**
   (`sum_polyDirichletForm_heightMul_sub_le`): bounds
   `∑_i (P_p(h_{b_i} u, h_{b_i} u) - λ M_p(h_{b_i} u, h_{b_i} u))` on `SobolevHp0 (𝓡 n) Ω p` for
   unit-mass `u` in terms of `λ = P_p(u, u)`.
4. **Closed unit sphere poly-Laplacian spectrum and domain lower bound**
   (`polyDirichletEigenvalue_sphere_top_zero`, `polyDirichletEigenvalue_sphere_top_succ`,
   `le_polyDirichletEigenvalue_sphere_succ`): on `Sⁿ`, `λ_0 = 0` and `λ_{j+1} = n^p` for every
   `0 ≤ j ≤ n` and `p ≥ 1`, with concrete sharpness witnesses
   (`coeff_sphereCommP_zero_dim_three_one`, `polyDirichletEigenvalue_sphere_two_biharmonic`).
-/

public section

open Bundle CovariantDerivative MeasureTheory Metric Module Polynomial Set TauCeti
  TauCeti.Manifold TopologicalSpace
open PaperLib.Geometry.Riemannian (coe_coordReflectionSphereIsometry_apply
  coordReflectionSphereIsometry integral_coord_sq_uniformSphereMeasure
  integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure laplaceBeltrami_coord_sphere
  le_integral_norm_sq_mgradient_sphere_of_ortho riemannianTotalVolume_sphere_pos)
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section
namespace Manifold

/-! ### Section 1: Commutator Coefficient Nonnegativity and Exact `n = 1` Evaluation -/
section CommutatorCoefficients

/-- Constant term of the recursive spherical commutator polynomial `sphereCommP n k`. -/
@[simp] theorem coeff_sphereCommP_zero (n k : ℕ) :
    (sphereCommP n k).coeff 0 = (n : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sphereCommP_succ, add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul,
      show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul_zero, ih]
    ring

private def commParityPair (n : ℕ) : ℕ → Polynomial ℝ × Polynomial ℝ
  | 0 => (1, 0)
  | k + 1 =>
    let (e, o) := commParityPair n k
    ((Polynomial.X + 1) * e +
        (Polynomial.C (((n : ℝ) - 1) ^ 2) + (4 : Polynomial ℝ) * Polynomial.X) * o,
      e + (Polynomial.X + 1) * o)

private lemma sphereComm_eq_parity (n k : ℕ) :
    sphereCommP n k =
        (commParityPair n k).1 + Polynomial.C ((n : ℝ) - 1) * (commParityPair n k).2 ∧
      sphereCommR n k = (2 : Polynomial ℝ) * (commParityPair n k).2 := by
  induction k with
  | zero => simp [commParityPair]
  | succ k ih =>
    rcases ih with ⟨ihP, ihR⟩
    rw [sphereCommP_succ, sphereCommR_succ, ihP, ihR]
    dsimp only [commParityPair]
    have hc1 : Polynomial.C ((n : ℝ) - 1) = Polynomial.C (n : ℝ) - 1 := by
      rw [map_sub, map_one]
    have hc2 : Polynomial.C (((n : ℝ) - 1) ^ 2) = (Polynomial.C (n : ℝ) - 1) ^ 2 := by
      rw [map_pow, map_sub, map_one]
    rw [hc1, hc2]
    exact ⟨by ring, by ring⟩

private lemma coeff_X_mul_nonneg {P : Polynomial ℝ} (hP : ∀ m, 0 ≤ P.coeff m) (m : ℕ) :
    0 ≤ (Polynomial.X * P).coeff m := by
  rcases m with _ | m
  · simp
  · simpa using hP m

private lemma coeff_commParityPair_nonneg (n : ℕ) :
    ∀ k m : ℕ, 0 ≤ (commParityPair n k).1.coeff m ∧ 0 ≤ (commParityPair n k).2.coeff m
  | 0, m => by rcases m with _ | m <;> simp [commParityPair, Polynomial.coeff_one]
  | k + 1, m => by
    have ih := coeff_commParityPair_nonneg n k
    have he : ∀ j, 0 ≤ (commParityPair n k).1.coeff j := fun j ↦ (ih j).1
    have ho : ∀ j, 0 ≤ (commParityPair n k).2.coeff j := fun j ↦ (ih j).2
    dsimp only [commParityPair]
    refine ⟨?_, ?_⟩
    · rw [add_one_mul, add_mul, show (4 : Polynomial ℝ) = Polynomial.C 4 from rfl, mul_assoc,
        Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul]
      exact add_nonneg (add_nonneg (coeff_X_mul_nonneg he m) (he m))
        (add_nonneg (mul_nonneg (sq_nonneg _) (ho m))
          (mul_nonneg (by positivity) (coeff_X_mul_nonneg ho m)))
    · rw [add_one_mul, Polynomial.coeff_add, Polynomial.coeff_add]
      exact add_nonneg (he m) (add_nonneg (coeff_X_mul_nonneg ho m) (ho m))

/-- Every coefficient of `sphereCommR n k` is nonnegative for all `n, k, m : ℕ`. -/
theorem coeff_sphereCommR_nonneg (n k m : ℕ) : 0 ≤ (sphereCommR n k).coeff m := by
  rw [(sphereComm_eq_parity n k).2, show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl,
    Polynomial.coeff_C_mul]
  exact mul_nonneg (by positivity) (coeff_commParityPair_nonneg n k m).2

/-- Every coefficient of `sphereCommP n k` is nonnegative for all `n, k, m : ℕ`. -/
theorem coeff_sphereCommP_nonneg (n k m : ℕ) : 0 ≤ (sphereCommP n k).coeff m := by
  rcases n with _ | n'
  · induction k generalizing m with
    | zero => rcases m with _ | m <;> simp [Polynomial.coeff_one]
    | succ k ih =>
      rw [sphereCommP_succ, Nat.cast_zero, map_zero, add_zero,
        show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, mul_assoc, Polynomial.coeff_add,
        Polynomial.coeff_C_mul]
      exact add_nonneg (coeff_X_mul_nonneg ih m)
        (mul_nonneg (by positivity) (coeff_X_mul_nonneg (coeff_sphereCommR_nonneg 0 k) m))
  · rw [(sphereComm_eq_parity (n' + 1) k).1, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have hn' : (0 : ℝ) ≤ ((n' + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    exact add_nonneg (coeff_commParityPair_nonneg (n' + 1) k m).1
      (mul_nonneg hn' (coeff_commParityPair_nonneg (n' + 1) k m).2)

private lemma coeff_sphereComm_one_pair :
    ∀ k m : ℕ, (sphereCommP 1 k).coeff m = ((2 * k).choose (2 * m) : ℝ) ∧
      (sphereCommR 1 k).coeff m = ((2 * k).choose (2 * m + 1) : ℝ)
  | 0, 0 => by simp
  | 0, m + 1 => by
    rw [Nat.mul_zero, Nat.choose_eq_zero_of_lt (by omega : 0 < 2 * (m + 1)),
      Nat.choose_eq_zero_of_lt (by omega : 0 < 2 * (m + 1) + 1)]
    simp [Polynomial.coeff_one]
  | k + 1, m => by
    have ih := coeff_sphereComm_one_pair k
    have hX1 : Polynomial.X - Polynomial.C ((1 : ℕ) : ℝ) + (2 : Polynomial ℝ) =
        Polynomial.X + 1 := by
      rw [Nat.cast_one, map_one, show (2 : Polynomial ℝ) = 1 + 1 by norm_num]; ring
    refine ⟨?_, ?_⟩
    · rcases m with _ | m
      · simp [sphereCommP_succ, add_mul, mul_assoc, show (2 : Polynomial ℝ) = Polynomial.C 2
          from rfl, (ih 0).1]
      · rw [sphereCommP_succ, Nat.cast_one, map_one, add_one_mul,
          show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, mul_assoc,
          Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, (ih m).1, (ih (m + 1)).1, (ih m).2]
        have hch : (2 * (k + 1)).choose (2 * (m + 1)) =
            (2 * k).choose (2 * m) + (2 * k).choose (2 * m + 2) +
              2 * (2 * k).choose (2 * m + 1) := by
          have p1 := Nat.choose_succ_succ (2 * k + 1) (2 * m + 1)
          have p2 := Nat.choose_succ_succ (2 * k) (2 * m)
          have p3 := Nat.choose_succ_succ (2 * k) (2 * m + 1)
          simp only [Nat.succ_eq_add_one] at p1 p2 p3
          rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
            show 2 * (m + 1) = 2 * m + 1 + 1 by omega, p1, p2, p3,
            show 2 * m + 1 + 1 = 2 * m + 2 by omega]
          omega
        rw [hch]; push_cast; ring_nf
    · rcases m with _ | m
      · rw [sphereCommR_succ, hX1, add_one_mul,
          show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl,
          Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul_zero, (ih 0).1, (ih 0).2]
        simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, zero_add,
          Nat.choose_one_right]
        push_cast; ring
      · rw [sphereCommR_succ, hX1, add_one_mul,
          show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl,
          Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul, (ih (m + 1)).1, (ih m).2, (ih (m + 1)).2]
        have hch : (2 * (k + 1)).choose (2 * (m + 1) + 1) =
            2 * (2 * k).choose (2 * (m + 1)) + (2 * k).choose (2 * m + 1) +
              (2 * k).choose (2 * (m + 1) + 1) := by
          have p1 := Nat.choose_succ_succ (2 * k + 1) (2 * m + 2)
          have p2 := Nat.choose_succ_succ (2 * k) (2 * m + 1)
          have p3 := Nat.choose_succ_succ (2 * k) (2 * m + 2)
          simp only [Nat.succ_eq_add_one] at p1 p2 p3
          rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
            show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by omega,
            show 2 * (m + 1) = 2 * m + 2 by omega, p1, p2,
            show 2 * m + 1 + 1 = 2 * m + 2 by omega, p3]
          omega
        rw [hch]; push_cast; ring

/-- At dimension parameter `n = 1`, `(sphereCommP 1 p).coeff m = C(2p, 2m)`. -/
theorem coeff_sphereCommP_one_dim (p m : ℕ) :
    (sphereCommP 1 p).coeff m = ((2 * p).choose (2 * m) : ℝ) :=
  (coeff_sphereComm_one_pair p m).1

/-- At dimension parameter `n = 1`, `(sphereCommR 1 p).coeff m = C(2p, 2m + 1)`. -/
theorem coeff_sphereCommR_one_dim (p m : ℕ) :
    (sphereCommR 1 p).coeff m = ((2 * p).choose (2 * m + 1) : ℝ) :=
  (coeff_sphereComm_one_pair p m).2

end CommutatorCoefficients

/-! ### Section 2: Binomial–Wallis Inequality and Polynomial Domination Bound -/
section BinomialWallisAndDomination

private lemma centralBinom_succ_mul (k : ℕ) :
    (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have h1 := Nat.add_one_mul_choose_eq (2 * k + 1) k
  have h2 := Nat.add_one_mul_choose_eq (2 * k) k
  have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [hsym] at h2
  have h1' : 2 * ((2 * k + 1).choose k * (k + 1)) =
      (2 * (k + 1)).choose (k + 1) * (k + 1) := by
    calc 2 * ((2 * k + 1).choose k * (k + 1))
        = (2 * k + 2) * (2 * k + 1).choose k := by ring
      _ = (2 * (k + 1)).choose (k + 1) * (k + 1) := by
          simpa [show 2 * (k + 1) = (2 * k + 1) + 1 by omega] using h1
  rw [← h1', ← h2]; ring

private lemma two_mul_odd_central_choose (j : ℕ) :
    2 * (2 * j + 1).choose j = (2 * (j + 1)).choose (j + 1) := by
  have h1 := Nat.add_one_mul_choose_eq (2 * j + 1) j
  have h1' : (2 * (j + 1)).choose (j + 1) * (j + 1) =
      (2 * (2 * j + 1).choose j) * (j + 1) := by
    calc (2 * (j + 1)).choose (j + 1) * (j + 1)
        = (2 * j + 2) * (2 * j + 1).choose j := by
          simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega] using h1.symm
      _ = (2 * (2 * j + 1).choose j) * (j + 1) := by ring
  exact (Nat.mul_left_inj (by omega : j + 1 ≠ 0)).mp h1'.symm

private lemma centralBinom_sq_upper {k : ℕ} (hk : 1 ≤ k) :
    (2 * k).choose k ^ 2 * (3 * k + 1) ≤ 16 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep := centralBinom_succ_mul k
    have hpoly : 4 * (2 * k + 1) ^ 2 * (3 * (k + 1) + 1) ≤
        16 * (3 * k + 1) * (k + 1) ^ 2 := by
      have hdiff : 16 * (3 * k + 1) * (k + 1) ^ 2 =
          4 * (2 * k + 1) ^ 2 * (3 * (k + 1) + 1) + 4 * k := by ring
      omega
    have hmul : ((2 * (k + 1)).choose (k + 1) * (k + 1)) ^ 2 * (3 * (k + 1) + 1) ≤
        16 ^ (k + 1) * (k + 1) ^ 2 := by
      rw [hstep]
      calc (2 * (2 * k + 1) * (2 * k).choose k) ^ 2 * (3 * (k + 1) + 1)
          = (2 * k).choose k ^ 2 * (4 * (2 * k + 1) ^ 2 * (3 * (k + 1) + 1)) := by ring
        _ ≤ (2 * k).choose k ^ 2 * (16 * (3 * k + 1) * (k + 1) ^ 2) :=
            Nat.mul_le_mul_left _ hpoly
        _ = 16 * ((2 * k).choose k ^ 2 * (3 * k + 1)) * (k + 1) ^ 2 := by ring
        _ ≤ 16 * 16 ^ k * (k + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 ih)
        _ = 16 ^ (k + 1) * (k + 1) ^ 2 := by rw [← pow_succ']
    have hmul' : ((2 * (k + 1)).choose (k + 1) ^ 2 * (3 * (k + 1) + 1)) * (k + 1) ^ 2 ≤
        16 ^ (k + 1) * (k + 1) ^ 2 := by
      simpa [mul_pow, mul_assoc, mul_left_comm, mul_comm] using hmul
    exact Nat.le_of_mul_le_mul_right hmul' (by positivity)

private lemma centralBinom_sq_lower {k : ℕ} (hk : 1 ≤ k) :
    3 * 16 ^ k ≤ (2 * k).choose k ^ 2 * (10 * k + 2) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep := centralBinom_succ_mul k
    have hpoly : 16 * (10 * k + 2) * (k + 1) ^ 2 ≤
        4 * (2 * k + 1) ^ 2 * (10 * (k + 1) + 2) := by
      have hdiff : 4 * (2 * k + 1) ^ 2 * (10 * (k + 1) + 2) =
          16 * (10 * k + 2) * (k + 1) ^ 2 + (8 * k + 16) := by ring
      omega
    have hmul : 3 * 16 ^ (k + 1) * (k + 1) ^ 2 ≤
        ((2 * (k + 1)).choose (k + 1) * (k + 1)) ^ 2 * (10 * (k + 1) + 2) := by
      rw [hstep]
      calc 3 * 16 ^ (k + 1) * (k + 1) ^ 2
          = 16 * (3 * 16 ^ k) * (k + 1) ^ 2 := by rw [pow_succ']; ring
        _ ≤ 16 * ((2 * k).choose k ^ 2 * (10 * k + 2)) * (k + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 ih)
        _ = (2 * k).choose k ^ 2 * (16 * (10 * k + 2) * (k + 1) ^ 2) := by ring
        _ ≤ (2 * k).choose k ^ 2 * (4 * (2 * k + 1) ^ 2 * (10 * (k + 1) + 2)) :=
            Nat.mul_le_mul_left _ hpoly
        _ = (2 * (2 * k + 1) * (2 * k).choose k) ^ 2 * (10 * (k + 1) + 2) := by ring
    have hmul' : (3 * 16 ^ (k + 1)) * (k + 1) ^ 2 ≤
        ((2 * (k + 1)).choose (k + 1) ^ 2 * (10 * (k + 1) + 2)) * (k + 1) ^ 2 := by
      simpa [mul_pow, mul_assoc, mul_left_comm, mul_comm] using hmul
    exact Nat.le_of_mul_le_mul_right hmul' (by positivity)

private lemma nine_mul_two_add_one_le_four_pow {k : ℕ} (hk : 3 ≤ k) :
    9 * (2 * k + 1) ≤ 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h4 : 6 ≤ 4 ^ k := le_trans (by decide : 6 ≤ 4 ^ 3) (Nat.pow_le_pow_right (by omega) hk)
    calc 9 * (2 * (k + 1) + 1) = 9 * (2 * k + 1) + 18 := by ring
      _ ≤ 4 ^ k + 3 * 4 ^ k := by omega
      _ = 4 ^ (k + 1) := by rw [pow_succ']; ring

private lemma binomRatio_step_le {p m : ℕ} (hm1 : 1 ≤ m) (hmp : 2 * (m + 1) ≤ p) :
    ((2 * p).choose (2 * m) : ℝ) / ((p - 2).choose (m - 1) : ℝ) ≤
      ((2 * p).choose (2 * (m + 1)) : ℝ) / ((p - 2).choose m : ℝ) := by
  have hc1_pos : (0 : ℝ) < ((p - 2).choose (m - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hc2_pos : (0 : ℝ) < ((p - 2).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [div_le_div_iff₀ hc1_pos hc2_pos]
  have htop1 := Nat.choose_succ_right_eq (2 * p) (2 * m)
  have htop2 := Nat.choose_succ_right_eq (2 * p) (2 * m + 1)
  have hbot : (p - 2).choose m * m = (p - 2).choose (m - 1) * (p - 1 - m) := by
    have h := Nat.choose_succ_right_eq (p - 2) (m - 1)
    simpa [show m - 1 + 1 = m by omega, show p - 2 - (m - 1) = p - 1 - m by omega] using h
  have htop : (2 * p).choose (2 * (m + 1)) * ((2 * m + 2) * (2 * m + 1)) =
      (2 * p).choose (2 * m) * ((2 * p - 2 * m) * (2 * p - 2 * m - 1)) := by
    calc (2 * p).choose (2 * (m + 1)) * ((2 * m + 2) * (2 * m + 1))
        = ((2 * p).choose (2 * m + 1 + 1) * (2 * m + 1 + 1)) * (2 * m + 1) := by
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]; ring
      _ = ((2 * p).choose (2 * m + 1) * (2 * p - (2 * m + 1))) * (2 * m + 1) := by rw [htop2]
      _ = ((2 * p).choose (2 * m + 1) * (2 * m + 1)) * (2 * p - 2 * m - 1) := by
          rw [show 2 * p - (2 * m + 1) = 2 * p - 2 * m - 1 by omega]; ring
      _ = (2 * p).choose (2 * m) * ((2 * p - 2 * m) * (2 * p - 2 * m - 1)) := by
          rw [htop1]; ring
  have hpoly : (2 * m + 2) * (2 * m + 1) * (p - 1 - m) ≤
      (2 * p - 2 * m) * (2 * p - 2 * m - 1) * m := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, p = 2 * (m' + 1 + 1) + d := ⟨p - 2 * (m' + 1 + 1), by omega⟩
    have h1 : 2 * (2 * (m' + 1 + 1) + d) - 2 * (m' + 1) = 2 * m' + 2 * d + 6 := by omega
    have h2 : 2 * (2 * (m' + 1 + 1) + d) - 2 * (m' + 1) - 1 = 2 * m' + 2 * d + 5 := by omega
    have h3 : 2 * (m' + 1 + 1) + d - 1 - (m' + 1) = m' + d + 2 := by omega
    rw [h2, h1, h3]
    have hdiff : (2 * m' + 2 * d + 6) * (2 * m' + 2 * d + 5) * (m' + 1) =
        (2 * (m' + 1) + 2) * (2 * (m' + 1) + 1) * (m' + d + 2) +
          (4 * m' ^ 2 * d + 4 * m' * d ^ 2 + 4 * m' ^ 2 + 16 * m' * d +
            4 * d ^ 2 + 12 * m' + 10 * d + 6) := by ring
    omega
  have hnat : (2 * p).choose (2 * m) * (p - 2).choose m *
        ((2 * m + 2) * (2 * m + 1) * m) ≤
      (2 * p).choose (2 * (m + 1)) * (p - 2).choose (m - 1) *
        ((2 * m + 2) * (2 * m + 1) * m) := by
    calc (2 * p).choose (2 * m) * (p - 2).choose m * ((2 * m + 2) * (2 * m + 1) * m)
        = (2 * p).choose (2 * m) * ((p - 2).choose m * m) *
            ((2 * m + 2) * (2 * m + 1)) := by ring
      _ = (2 * p).choose (2 * m) * (p - 2).choose (m - 1) *
            ((2 * m + 2) * (2 * m + 1) * (p - 1 - m)) := by rw [hbot]; ring
      _ ≤ (2 * p).choose (2 * m) * (p - 2).choose (m - 1) *
            ((2 * p - 2 * m) * (2 * p - 2 * m - 1) * m) := Nat.mul_le_mul_left _ hpoly
      _ = ((2 * p).choose (2 * m) * ((2 * p - 2 * m) * (2 * p - 2 * m - 1))) *
            (p - 2).choose (m - 1) * m := by ring
      _ = (2 * p).choose (2 * (m + 1)) * (p - 2).choose (m - 1) *
            ((2 * m + 2) * (2 * m + 1) * m) := by rw [← htop]; ring
  have hpos_f : 0 < (2 * m + 2) * (2 * m + 1) * m := by positivity
  exact_mod_cast Nat.le_of_mul_le_mul_right hnat hpos_f

private lemma binomRatio_le_half {p m : ℕ} (hm1 : 1 ≤ m) (hmp : m ≤ p / 2) :
    ((2 * p).choose (2 * m) : ℝ) / ((p - 2).choose (m - 1) : ℝ) ≤
      ((2 * p).choose (2 * (p / 2)) : ℝ) / ((p - 2).choose (p / 2 - 1) : ℝ) := by
  obtain ⟨d, hd⟩ : ∃ d, p / 2 = m + d := ⟨p / 2 - m, by omega⟩
  induction d generalizing m with
  | zero => simp [hd]
  | succ d ih =>
    have hstep := binomRatio_step_le (p := p) hm1 (by omega)
    have ih' := ih (m := m + 1) (by omega) (by omega) (by omega)
    simpa only [Nat.add_sub_cancel] using hstep.trans ih'

private lemma binomRatio_le_center {p m : ℕ} (hp : 2 ≤ p) (hm1 : 1 ≤ m) (hmp : m < p) :
    ((2 * p).choose (2 * m) : ℝ) / ((p - 2).choose (m - 1) : ℝ) ≤
      ((2 * p).choose (2 * (p / 2)) : ℝ) / ((p - 2).choose (p / 2 - 1) : ℝ) := by
  by_cases hle : m ≤ p / 2
  · exact binomRatio_le_half hm1 hle
  · have hsym1 : (2 * p).choose (2 * m) = (2 * p).choose (2 * (p - m)) := by
      rw [show 2 * (p - m) = 2 * p - 2 * m by omega]
      exact (Nat.choose_symm (by omega)).symm
    have hsym2 : (p - 2).choose (m - 1) = (p - 2).choose (p - m - 1) := by
      rw [show p - m - 1 = (p - 2) - (m - 1) by omega]
      exact (Nat.choose_symm (by omega)).symm
    rw [hsym1, hsym2]
    exact binomRatio_le_half (by omega) (by omega)

private lemma binomRatio_center_le {p : ℕ} (hp : 6 ≤ p) :
    ((2 * p).choose (2 * (p / 2)) : ℝ) / ((p - 2).choose (p / 2 - 1) : ℝ) ≤
      4 * ((2 : ℝ) ^ p - ((p : ℝ) + 1)) := by
  rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
  · have hk : 3 ≤ k := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    rw [hdiv]
    have hup := centralBinom_sq_upper (k := 2 * k) (by omega)
    have hlo := centralBinom_sq_lower (k := k - 1) (by omega)
    have h9 := nine_mul_two_add_one_le_four_pow hk
    have hc_pos : (0 : ℝ) < ((2 * k - 2).choose (k - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    rw [div_le_iff₀ hc_pos]
    have h2pow : 2 * k + 1 ≤ 2 ^ (2 * k) := by
      calc 2 * k + 1 ≤ 9 * (2 * k + 1) := by omega
        _ ≤ 4 ^ k := h9
        _ = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    have hnonneg_rhs : (0 : ℝ) ≤
        4 * ((2 : ℝ) ^ (2 * k) - (((2 * k : ℕ) : ℝ) + 1)) *
          ((2 * k - 2).choose (k - 1) : ℝ) := by
      have hle_r : (((2 * k : ℕ) : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * k) := by exact_mod_cast h2pow
      exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hle_r)) hc_pos.le
    rw [← sq_le_sq₀ (by positivity) hnonneg_rhs]
    have hsq_nat : ((2 * (2 * k)).choose (2 * k)) ^ 2 ≤
        16 * (2 ^ (2 * k) - (2 * k + 1)) ^ 2 * ((2 * k - 2).choose (k - 1)) ^ 2 := by
      have hsub : 8 * 4 ^ k ≤ 9 * (2 ^ (2 * k) - (2 * k + 1)) := by
        have hpow_eq : 2 ^ (2 * k) = 4 ^ k := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        omega
      have hsub_sq : 64 * 16 ^ k ≤ 81 * (2 ^ (2 * k) - (2 * k + 1)) ^ 2 := by
        have h := Nat.pow_le_pow_left hsub 2
        have hp4 : (4 ^ k) ^ 2 = 16 ^ k := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        simpa [mul_pow, hp4] using h
      have hlo' : 3 * 16 ^ (k - 1) ≤ ((2 * k - 2).choose (k - 1)) ^ 2 * (10 * k - 8) := by
        simpa [show 2 * (k - 1) = 2 * k - 2 by omega,
          show 10 * (k - 1) + 2 = 10 * k - 8 by omega] using hlo
      have hup' : ((2 * (2 * k)).choose (2 * k)) ^ 2 * (6 * k + 1) ≤ 16 ^ (2 * k) := by
        simpa [show 3 * (2 * k) + 1 = 6 * k + 1 by omega] using hup
      have hlin : 81 * (10 * k - 8) ≤ 64 * (18 * k + 3) := by omega
      have hchain : ((2 * (2 * k)).choose (2 * k)) ^ 2 * (81 * (18 * k + 3) * 16 ^ (k - 1)) ≤
          16 * (2 ^ (2 * k) - (2 * k + 1)) ^ 2 * ((2 * k - 2).choose (k - 1)) ^ 2 *
            (81 * (18 * k + 3) * 16 ^ (k - 1)) := by
        calc ((2 * (2 * k)).choose (2 * k)) ^ 2 * (81 * (18 * k + 3) * 16 ^ (k - 1))
            = 243 * (((2 * (2 * k)).choose (2 * k)) ^ 2 * (6 * k + 1)) * 16 ^ (k - 1) := by
              ring
          _ ≤ 243 * 16 ^ (2 * k) * 16 ^ (k - 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 243 hup')
          _ = 81 * 16 ^ (2 * k) * (3 * 16 ^ (k - 1)) := by ring
          _ ≤ 81 * 16 ^ (2 * k) * (((2 * k - 2).choose (k - 1)) ^ 2 * (10 * k - 8)) :=
              Nat.mul_le_mul_left _ hlo'
          _ = 16 ^ k * (81 * (10 * k - 8)) * ((2 * k - 2).choose (k - 1)) ^ 2 *
                16 ^ k := by
              rw [show 16 ^ (2 * k) = 16 ^ k * 16 ^ k by rw [← pow_add, two_mul]]; ring
          _ ≤ 16 ^ k * (64 * (18 * k + 3)) * ((2 * k - 2).choose (k - 1)) ^ 2 *
                16 ^ k :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlin))
          _ = (64 * 16 ^ k) * ((2 * k - 2).choose (k - 1)) ^ 2 *
                ((18 * k + 3) * 16 ^ k) := by ring
          _ ≤ (81 * (2 ^ (2 * k) - (2 * k + 1)) ^ 2) * ((2 * k - 2).choose (k - 1)) ^ 2 *
                ((18 * k + 3) * 16 ^ k) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsub_sq)
          _ = 16 * (2 ^ (2 * k) - (2 * k + 1)) ^ 2 * ((2 * k - 2).choose (k - 1)) ^ 2 *
                (81 * (18 * k + 3) * 16 ^ (k - 1)) := by
              rw [show 16 ^ k = 16 * 16 ^ (k - 1) by
                conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']]; ring
      exact Nat.le_of_mul_le_mul_right hchain (by positivity)
    have hr : (4 * ((2 : ℝ) ^ (2 * k) - (((2 * k : ℕ) : ℝ) + 1)) *
          ((2 * k - 2).choose (k - 1) : ℝ)) ^ 2 =
        ((16 * (2 ^ (2 * k) - (2 * k + 1)) ^ 2 *
          ((2 * k - 2).choose (k - 1)) ^ 2 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub h2pow]; ring
    rw [hr]
    exact_mod_cast hsq_nat
  · have hk : 3 ≤ k := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    have hup_adj : (2 * (2 * k + 1)).choose (2 * k) ≤ (2 * (2 * k + 1)).choose (2 * k + 1) := by
      have h := Nat.choose_succ_right_eq (4 * k + 2) (2 * k)
      have h' : (2 * (2 * k + 1)).choose (2 * k + 1) * (2 * k + 1) =
          (2 * (2 * k + 1)).choose (2 * k) * (2 * k + 2) := by
        simpa [show 2 * (2 * k + 1) = 4 * k + 2 by omega,
          show 4 * k + 2 - 2 * k = 2 * k + 2 by omega] using h
      nlinarith
    have hup := centralBinom_sq_upper (k := 2 * k + 1) (by omega)
    have hlo := centralBinom_sq_lower (k := k) (by omega)
    have hhalf : 2 * (2 * k - 1).choose (k - 1) = (2 * k).choose k := by
      simpa [show 2 * (k - 1) + 1 = 2 * k - 1 by omega,
        show k - 1 + 1 = k by omega] using two_mul_odd_central_choose (k - 1)
    have h9 := nine_mul_two_add_one_le_four_pow hk
    have h9' : 9 * (2 * k + 2) ≤ 2 ^ (2 * k + 1) := by
      have hpow : 2 * 4 ^ k = 2 ^ (2 * k + 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_succ']
      omega
    have hc_pos : (0 : ℝ) < ((2 * k + 1 - 2).choose (k - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    rw [div_le_iff₀ hc_pos]
    have h2pow : 2 * k + 2 ≤ 2 ^ (2 * k + 1) := by omega
    have hnonneg_rhs : (0 : ℝ) ≤
        4 * ((2 : ℝ) ^ (2 * k + 1) - (((2 * k + 1 : ℕ) : ℝ) + 1)) *
          ((2 * k + 1 - 2).choose (k - 1) : ℝ) := by
      have hle_r : (((2 * k + 1 : ℕ) : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * k + 1) := by
        exact_mod_cast h2pow
      exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hle_r)) hc_pos.le
    rw [← sq_le_sq₀ (by positivity) hnonneg_rhs]
    have hsq_nat : ((2 * (2 * k + 1)).choose (2 * k)) ^ 2 ≤
        16 * (2 ^ (2 * k + 1) - (2 * k + 2)) ^ 2 * ((2 * k - 1).choose (k - 1)) ^ 2 := by
      have hsub : 8 * 2 ^ (2 * k + 1) ≤ 9 * (2 ^ (2 * k + 1) - (2 * k + 2)) := by omega
      have hsub_sq : 64 * (4 * 16 ^ k) ≤ 81 * (2 ^ (2 * k + 1) - (2 * k + 2)) ^ 2 := by
        have h := Nat.pow_le_pow_left hsub 2
        have hpow_eq : (2 ^ (2 * k + 1)) ^ 2 = 4 * 16 ^ k := by
          rw [← pow_mul, show (2 * k + 1) * 2 = 2 + 4 * k by omega, pow_add, pow_mul]
          norm_num
        simpa [mul_pow, hpow_eq] using h
      have hup' : ((2 * (2 * k + 1)).choose (2 * k)) ^ 2 * (6 * k + 4) ≤ 16 ^ (2 * k + 1) :=
        le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hup_adj 2))
          (by simpa [show 3 * (2 * k + 1) + 1 = 6 * k + 4 by omega] using hup)
      have hlo' : 3 * 16 ^ k ≤ 4 * ((2 * k - 1).choose (k - 1)) ^ 2 * (10 * k + 2) := by
        have hh2 : ((2 * k).choose k) ^ 2 = 4 * ((2 * k - 1).choose (k - 1)) ^ 2 := by
          rw [← hhalf]; ring
        simpa [hh2] using hlo
      have hlin : 81 * (10 * k + 2) ≤ 64 * (18 * k + 12) := by omega
      have hchain : ((2 * (2 * k + 1)).choose (2 * k)) ^ 2 * (81 * (18 * k + 12) * 16 ^ k) ≤
          16 * (2 ^ (2 * k + 1) - (2 * k + 2)) ^ 2 * ((2 * k - 1).choose (k - 1)) ^ 2 *
            (81 * (18 * k + 12) * 16 ^ k) := by
        calc ((2 * (2 * k + 1)).choose (2 * k)) ^ 2 * (81 * (18 * k + 12) * 16 ^ k)
            = 243 * (((2 * (2 * k + 1)).choose (2 * k)) ^ 2 * (6 * k + 4)) * 16 ^ k := by
              ring
          _ ≤ 243 * 16 ^ (2 * k + 1) * 16 ^ k :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 243 hup')
          _ = 81 * 16 ^ (2 * k + 1) * (3 * 16 ^ k) := by ring
          _ ≤ 81 * 16 ^ (2 * k + 1) *
                (4 * ((2 * k - 1).choose (k - 1)) ^ 2 * (10 * k + 2)) :=
              Nat.mul_le_mul_left _ hlo'
          _ = 64 * 16 ^ k * (81 * (10 * k + 2)) * ((2 * k - 1).choose (k - 1)) ^ 2 *
                16 ^ k := by
              have hp16 : 16 ^ (2 * k + 1) = 16 * 16 ^ k * 16 ^ k := by
                rw [pow_succ', two_mul, pow_add, ← mul_assoc]
              rw [hp16]; ring
          _ ≤ 64 * 16 ^ k * (64 * (18 * k + 12)) * ((2 * k - 1).choose (k - 1)) ^ 2 *
                16 ^ k :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlin))
          _ = (64 * (4 * 16 ^ k)) * ((2 * k - 1).choose (k - 1)) ^ 2 *
                (16 * (18 * k + 12) * 16 ^ k) := by ring
          _ ≤ (81 * (2 ^ (2 * k + 1) - (2 * k + 2)) ^ 2) *
                ((2 * k - 1).choose (k - 1)) ^ 2 * (16 * (18 * k + 12) * 16 ^ k) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsub_sq)
          _ = 16 * (2 ^ (2 * k + 1) - (2 * k + 2)) ^ 2 * ((2 * k - 1).choose (k - 1)) ^ 2 *
                (81 * (18 * k + 12) * 16 ^ k) := by ring
      exact Nat.le_of_mul_le_mul_right hchain (by positivity)
    have hr : (4 * ((2 : ℝ) ^ (2 * k + 1) - (((2 * k + 1 : ℕ) : ℝ) + 1)) *
          ((2 * k + 1 - 2).choose (k - 1) : ℝ)) ^ 2 =
        ((16 * (2 ^ (2 * k + 1) - (2 * k + 2)) ^ 2 *
          ((2 * k - 1).choose (k - 1)) ^ 2 : ℕ) : ℝ) := by
      rw [show 2 * k + 1 - 2 = 2 * k - 1 by omega]
      push_cast [Nat.cast_sub h2pow]; ring
    rw [hr]
    exact_mod_cast hsq_nat

private lemma choose_two_mul_sub_le {p m : ℕ} (hp : 2 ≤ p) (hm1 : 1 ≤ m) (hmp : m < p) :
    ((2 * p).choose (2 * m) : ℝ) - (p.choose m : ℝ) ≤
      4 * ((2 : ℝ) ^ p - ((p : ℝ) + 1)) * ((p - 2).choose (m - 1) : ℝ) := by
  by_cases hp6 : p < 6
  · have hsmall : ∀ p' ∈ Finset.Icc 2 5, ∀ m' ∈ Finset.Ico 1 p',
        (2 * p').choose (2 * m') ≤
          p'.choose m' + 4 * (2 ^ p' - (p' + 1)) * (p' - 2).choose (m' - 1) := by decide
    have hnat := hsmall p (Finset.mem_Icc.mpr ⟨hp, by omega⟩) m
      (Finset.mem_Ico.mpr ⟨hm1, hmp⟩)
    have h2pow : p + 1 ≤ 2 ^ p := by
      have : ∀ p' ∈ Finset.Icc 2 5, p' + 1 ≤ 2 ^ p' := by decide
      exact this p (Finset.mem_Icc.mpr ⟨hp, by omega⟩)
    have hcast : ((2 * p).choose (2 * m) : ℝ) ≤
        (p.choose m : ℝ) + 4 * ((2 : ℝ) ^ p - ((p : ℝ) + 1)) *
          ((p - 2).choose (m - 1) : ℝ) := by
      have hr : ((p.choose m + 4 * (2 ^ p - (p + 1)) * (p - 2).choose (m - 1) : ℕ) : ℝ) =
          (p.choose m : ℝ) + 4 * ((2 : ℝ) ^ p - ((p : ℝ) + 1)) *
            ((p - 2).choose (m - 1) : ℝ) := by
        push_cast [Nat.cast_sub h2pow]; ring
      rw [← hr]; exact_mod_cast hnat
    linarith
  · have hge6 : 6 ≤ p := by omega
    have hc_pos : (0 : ℝ) < ((p - 2).choose (m - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hrat := (binomRatio_le_center hp hm1 hmp).trans (binomRatio_center_le hge6)
    have hmul := (div_le_iff₀ hc_pos).mp hrat
    have hcp_nonneg : (0 : ℝ) ≤ (p.choose m : ℝ) := by positivity
    linarith

private def domPair (n : ℕ) : ℕ → Polynomial ℝ × Polynomial ℝ
  | 0 => (1, 0)
  | k + 1 =>
    let (p, r) := domPair n k
    ((Polynomial.X + Polynomial.C (n : ℝ)) * p + (2 : Polynomial ℝ) * Polynomial.X * r,
      (2 : Polynomial ℝ) * p + (Polynomial.X + Polynomial.C (n : ℝ)) * r)

private lemma domPair_one_eq_sphereComm (k : ℕ) :
    (domPair 1 k).1 = sphereCommP 1 k ∧ (domPair 1 k).2 = sphereCommR 1 k := by
  induction k with
  | zero => simp [domPair]
  | succ k ih =>
    rcases ih with ⟨ihP, ihR⟩
    dsimp only [domPair]
    rw [ihP, ihR, sphereCommP_succ, sphereCommR_succ]
    refine ⟨rfl, ?_⟩
    have h1 : Polynomial.X + Polynomial.C ((1 : ℕ) : ℝ) =
        Polynomial.X - Polynomial.C ((1 : ℕ) : ℝ) + (2 : Polynomial ℝ) := by
      rw [Nat.cast_one, map_one, show (2 : Polynomial ℝ) = 1 + 1 by norm_num]; ring
    rw [h1]

private lemma coeff_sphereComm_le_domPair {n : ℕ} (hn : 1 ≤ n) :
    ∀ k m : ℕ, (sphereCommP n k).coeff m ≤ (domPair n k).1.coeff m ∧
      (sphereCommR n k).coeff m ≤ (domPair n k).2.coeff m
  | 0, m => by simp [domPair]
  | k + 1, m => by
    have ih := coeff_sphereComm_le_domPair hn k
    have hX_le : ∀ {P Q : Polynomial ℝ}, (∀ j, P.coeff j ≤ Q.coeff j) →
        ∀ j, (Polynomial.X * P).coeff j ≤ (Polynomial.X * Q).coeff j := by
      intro P Q hPQ j; rcases j with _ | j <;> simp [hPQ]
    dsimp only [domPair]
    refine ⟨?_, ?_⟩
    · rw [sphereCommP_succ, add_mul, add_mul,
        show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, mul_assoc, mul_assoc]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
      have h1 := hX_le (fun j ↦ (ih j).1) m
      have h2 := mul_le_mul_of_nonneg_left (ih m).1 (by positivity : (0 : ℝ) ≤ n)
      have h3 := mul_le_mul_of_nonneg_left (hX_le (fun j ↦ (ih j).2) m)
        (by positivity : (0 : ℝ) ≤ 2)
      linarith
    · rw [sphereCommR_succ,
        show Polynomial.X - Polynomial.C (n : ℝ) + (2 : Polynomial ℝ) =
          Polynomial.X + Polynomial.C (2 - (n : ℝ)) by
          rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, sub_eq_add_neg,
            ← Polynomial.C_neg, add_assoc, ← Polynomial.C_add]; congr 2; ring,
        add_mul, add_mul, show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
      have h1 := mul_le_mul_of_nonneg_left (ih m).1 (by positivity : (0 : ℝ) ≤ 2)
      have h2 := hX_le (fun j ↦ (ih j).2) m
      have h2n : (2 : ℝ) - (n : ℝ) ≤ (n : ℝ) := by
        have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h3 : (2 - (n : ℝ)) * (sphereCommR n k).coeff m ≤
          (n : ℝ) * (domPair n k).2.coeff m :=
        le_trans (mul_le_mul_of_nonneg_right h2n (coeff_sphereCommR_nonneg n k m))
          (mul_le_mul_of_nonneg_left (ih m).2 (by positivity))
      linarith

private lemma domDelta_and_R_props (n : ℕ) :
    ∀ k m : ℕ,
      0 ≤ ((domPair n k).1 - (Polynomial.X + Polynomial.C (n : ℝ)) ^ k).coeff m ∧
      0 ≤ (domPair n k).2.coeff m ∧
      (k ≤ m → ((domPair n k).1 - (Polynomial.X + Polynomial.C (n : ℝ)) ^ k).coeff m = 0) ∧
      (k ≤ m → (domPair n k).2.coeff m = 0)
  | 0, m => by
    refine ⟨by simp [domPair], by simp [domPair], fun _ ↦ by simp [domPair],
      fun _ ↦ by simp [domPair]⟩
  | k + 1, m => by
    have ih := domDelta_and_R_props n k
    set Δ := (domPair n k).1 - (Polynomial.X + Polynomial.C (n : ℝ)) ^ k
    set R := (domPair n k).2
    have hΔ_rec : (domPair n (k + 1)).1 - (Polynomial.X + Polynomial.C (n : ℝ)) ^ (k + 1) =
        Polynomial.X * Δ + Polynomial.C (n : ℝ) * Δ +
          Polynomial.C 2 * (Polynomial.X * R) := by
      dsimp only [domPair, Δ, R]
      rw [pow_succ', show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl]; ring
    have hR_rec : (domPair n (k + 1)).2 =
        Polynomial.C 2 * (Polynomial.X + Polynomial.C (n : ℝ)) ^ k + Polynomial.C 2 * Δ +
          Polynomial.X * R + Polynomial.C (n : ℝ) * R := by
      dsimp only [domPair, Δ, R]
      rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl]; ring
    refine ⟨?_, ?_, fun hkm ↦ ?_, fun hkm ↦ ?_⟩
    · rw [hΔ_rec, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul]
      exact add_nonneg (add_nonneg (coeff_X_mul_nonneg (fun j ↦ (ih j).1) m)
          (mul_nonneg (by positivity) (ih m).1))
        (mul_nonneg (by positivity) (coeff_X_mul_nonneg (fun j ↦ (ih j).2.1) m))
    · rw [hR_rec, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_add_C_pow]
      exact add_nonneg (add_nonneg (add_nonneg (by positivity)
          (mul_nonneg (by positivity) (ih m).1))
          (coeff_X_mul_nonneg (fun j ↦ (ih j).2.1) m))
        (mul_nonneg (by positivity) (ih m).2.1)
    · rcases m with _ | m'
      · omega
      · rw [hΔ_rec, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
          (ih m').2.2.1 (by omega), (ih (m' + 1)).2.2.1 (by omega),
          (ih m').2.2.2 (by omega)]
        ring
    · rcases m with _ | m'
      · omega
      · rw [hR_rec, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow,
          Nat.choose_eq_zero_of_lt (by omega : k < m' + 1),
          (ih (m' + 1)).2.2.1 (by omega), (ih m').2.2.2 (by omega),
          (ih (m' + 1)).2.2.2 (by omega)]
        simp

private lemma domDelta_coeff_le_one {n : ℕ} (hn : 1 ≤ n) :
    ∀ k m : ℕ, m < k →
      ((domPair n k).1 - (Polynomial.X + Polynomial.C (n : ℝ)) ^ k).coeff m ≤
          (n : ℝ) ^ (k - 1 - m) *
            ((domPair 1 k).1 - (Polynomial.X + Polynomial.C ((1 : ℕ) : ℝ)) ^ k).coeff m ∧
        (domPair n k).2.coeff m ≤ (n : ℝ) ^ (k - 1 - m) * (domPair 1 k).2.coeff m
  | 0, _, hm => by omega
  | k + 1, m, hm => by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    let Δ : ℕ → Polynomial ℝ := fun d ↦
      (domPair d k).1 - (Polynomial.X + Polynomial.C (d : ℝ)) ^ k
    let R : ℕ → Polynomial ℝ := fun d ↦ (domPair d k).2
    have hΔ_rec : ∀ d : ℕ,
        (domPair d (k + 1)).1 - (Polynomial.X + Polynomial.C (d : ℝ)) ^ (k + 1) =
          Polynomial.X * Δ d + Polynomial.C (d : ℝ) * Δ d +
            Polynomial.C 2 * (Polynomial.X * R d) := fun d ↦ by
      dsimp only [domPair, Δ, R]
      rw [pow_succ', show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl]; ring
    have hR_rec : ∀ d : ℕ,
        (domPair d (k + 1)).2 =
          Polynomial.C 2 * (Polynomial.X + Polynomial.C (d : ℝ)) ^ k +
            Polynomial.C 2 * Δ d + Polynomial.X * R d + Polynomial.C (d : ℝ) * R d :=
      fun d ↦ by
        dsimp only [domPair, Δ, R]
        rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl]; ring
    have hΔ_step : ∀ j ≤ k, (n : ℝ) * (Δ n).coeff j ≤ (n : ℝ) ^ (k - j) * (Δ 1).coeff j := by
      intro j hj
      rcases eq_or_lt_of_le hj with hjk | hlt
      · subst hjk
        rw [(domDelta_and_R_props n j j).2.2.1 le_rfl,
          (domDelta_and_R_props 1 j j).2.2.1 le_rfl, mul_zero, mul_zero]
      · have ihj : (Δ n).coeff j ≤ (n : ℝ) ^ (k - 1 - j) * (Δ 1).coeff j :=
          (domDelta_coeff_le_one hn k j hlt).1
        calc (n : ℝ) * (Δ n).coeff j ≤ (n : ℝ) * ((n : ℝ) ^ (k - 1 - j) * (Δ 1).coeff j) :=
              mul_le_mul_of_nonneg_left ihj (by positivity)
          _ = (n : ℝ) ^ (k - j) * (Δ 1).coeff j := by
              rw [← mul_assoc, ← pow_succ', show k - 1 - j + 1 = k - j by omega]
    have hR_step : ∀ j ≤ k, (n : ℝ) * (R n).coeff j ≤ (n : ℝ) ^ (k - j) * (R 1).coeff j := by
      intro j hj
      rcases eq_or_lt_of_le hj with hjk | hlt
      · subst hjk
        rw [(domDelta_and_R_props n j j).2.2.2 le_rfl,
          (domDelta_and_R_props 1 j j).2.2.2 le_rfl, mul_zero, mul_zero]
      · have ihj : (R n).coeff j ≤ (n : ℝ) ^ (k - 1 - j) * (R 1).coeff j :=
          (domDelta_coeff_le_one hn k j hlt).2
        calc (n : ℝ) * (R n).coeff j ≤ (n : ℝ) * ((n : ℝ) ^ (k - 1 - j) * (R 1).coeff j) :=
              mul_le_mul_of_nonneg_left ihj (by positivity)
          _ = (n : ℝ) ^ (k - j) * (R 1).coeff j := by
              rw [← mul_assoc, ← pow_succ', show k - 1 - j + 1 = k - j by omega]
    have hΔ_weak : ∀ j ≤ k, (Δ n).coeff j ≤ (n : ℝ) ^ (k - j) * (Δ 1).coeff j := by
      intro j hj
      rcases eq_or_lt_of_le hj with hjk | hlt
      · subst hjk
        rw [(domDelta_and_R_props n j j).2.2.1 le_rfl,
          (domDelta_and_R_props 1 j j).2.2.1 le_rfl, mul_zero]
      · have ihj : (Δ n).coeff j ≤ (n : ℝ) ^ (k - 1 - j) * (Δ 1).coeff j :=
          (domDelta_coeff_le_one hn k j hlt).1
        exact ihj.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn1 (by omega))
          (domDelta_and_R_props 1 k j).1)
    rw [show k + 1 - 1 - m = k - m by omega]
    refine ⟨?_, ?_⟩
    · rw [hΔ_rec n, hΔ_rec 1]
      rcases m with _ | m'
      · simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul,
          Nat.cast_one, one_mul, zero_add, mul_zero, add_zero, Nat.sub_zero]
        exact hΔ_step 0 (Nat.zero_le k)
      · simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
          Nat.cast_one, one_mul]
        have h1 : (Δ n).coeff m' ≤ (n : ℝ) ^ (k - (m' + 1)) * (Δ 1).coeff m' := by
          rw [show k - (m' + 1) = k - 1 - m' by omega]
          exact (domDelta_coeff_le_one hn k m' (by omega)).1
        have h2 : (R n).coeff m' ≤ (n : ℝ) ^ (k - (m' + 1)) * (R 1).coeff m' := by
          rw [show k - (m' + 1) = k - 1 - m' by omega]
          exact (domDelta_coeff_le_one hn k m' (by omega)).2
        have h3 := hΔ_step (m' + 1) (by omega)
        linarith
    · rw [hR_rec n, hR_rec 1]
      rcases m with _ | m'
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
          Polynomial.coeff_X_add_C_pow, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
          one_mul, mul_one, one_pow, add_zero]
        have h2 := hΔ_weak 0 (Nat.zero_le k)
        have h4 := hR_step 0 (Nat.zero_le k)
        simp only [Nat.sub_zero] at h2 h4
        linarith
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
          Polynomial.coeff_X_add_C_pow, Nat.cast_one, one_pow, one_mul]
        have h2 := hΔ_weak (m' + 1) (by omega)
        have h3 : (R n).coeff m' ≤ (n : ℝ) ^ (k - (m' + 1)) * (R 1).coeff m' := by
          rw [show k - (m' + 1) = k - 1 - m' by omega]
          exact (domDelta_coeff_le_one hn k m' (by omega)).2
        have h4 := hR_step (m' + 1) (by omega)
        linarith

/-- **Spherical commutator polynomial coefficient upper bound**: for `1 ≤ n`, `2 ≤ p`, and
`1 ≤ m < p`, `(sphereCommP n p).coeff m` is bounded above by
`C(p, m) n^{p - m} + 4 (2^p - p - 1) C(p - 2, m - 1) n^{p - 1 - m}`. -/
theorem coeff_sphereCommP_le {n p m : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) (hm1 : 1 ≤ m)
    (hmp : m < p) :
    (sphereCommP n p).coeff m ≤
      (p.choose m : ℝ) * (n : ℝ) ^ (p - m) +
        4 * ((2 : ℝ) ^ p - ((p : ℝ) + 1)) * ((p - 2).choose (m - 1) : ℝ) *
          (n : ℝ) ^ (p - 1 - m) := by
  have hdom := (coeff_sphereComm_le_domPair hn p m).1
  have hdelta := (domDelta_coeff_le_one hn p m hmp).1
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, (domPair_one_eq_sphereComm p).1,
    coeff_sphereCommP_one_dim, Polynomial.coeff_X_add_C_pow, Polynomial.coeff_X_add_C_pow,
    Nat.cast_one, one_pow, one_mul] at hdelta
  have hbinom := mul_le_mul_of_nonneg_right (choose_two_mul_sub_le hp hm1 hmp)
    (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (p - 1 - m))
  linarith

end BinomialWallisAndDomination

/-! ### Section 3: Spherical Poly-Laplacian Commutator Trace Estimate -/
section CommutatorSumEstimate

private lemma polyDirichletForm_eq_orderEnergyForm_self
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (Ω : Opens (Metric.sphere (0 : E) 1)) (p : ℕ) (hr : p ≤ p)
    (w : SobolevHp0 (𝓡 n) Ω p) :
    SobolevHp0.orderEnergyForm p hr w w = SobolevHp0.polyDirichletForm w w := by
  induction w using SobolevHp0.induction_on with
  | hp =>
    exact isClosed_eq
      ((SobolevHp0.orderEnergyForm p hr).continuous₂.comp (continuous_id.prodMk continuous_id))
      (SobolevHp0.polyDirichletForm.continuous₂.comp (continuous_id.prodMk continuous_id))
  | h u => simp

private lemma sum_coeff_sphereCommP_mul_pow_le {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ m ∈ Finset.range p, (sphereCommP n p).coeff m * t ^ m ≤
      (t + (n : ℝ)) ^ p - t ^ p +
        4 * ((2 : ℝ) ^ p - ((p : ℝ) + 1)) * t * (t + (n : ℝ)) ^ ((p : ℤ) - 2) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · simp; norm_num
  · have hp_ge2 : 2 ≤ p := hp2
    have hsplit : ∑ m ∈ Finset.range p, (sphereCommP n p).coeff m * t ^ m =
        (n : ℝ) ^ p + ∑ m ∈ Finset.Ico 1 p, (sphereCommP n p).coeff m * t ^ m := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ p), Finset.sum_range_one,
        coeff_sphereCommP_zero, pow_zero, mul_one]
    have hsum_ico : ∑ m ∈ Finset.Ico 1 p, (sphereCommP n p).coeff m * t ^ m ≤
        ∑ m ∈ Finset.Ico 1 p,
          ((p.choose m : ℝ) * (n : ℝ) ^ (p - m) * t ^ m +
            4 * ((2 : ℝ) ^ p - ((p : ℝ) + 1)) * t *
              (((p - 2).choose (m - 1) : ℝ) * t ^ (m - 1) *
                (n : ℝ) ^ (p - 2 - (m - 1)))) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      obtain ⟨hm1, hmp⟩ := Finset.mem_Ico.mp hm
      have htm_split : t ^ m = t * t ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have hexp : p - 1 - m = p - 2 - (m - 1) := by omega
      calc (sphereCommP n p).coeff m * t ^ m
          ≤ ((p.choose m : ℝ) * (n : ℝ) ^ (p - m) +
              4 * ((2 : ℝ) ^ p - ((p : ℝ) + 1)) * ((p - 2).choose (m - 1) : ℝ) *
                (n : ℝ) ^ (p - 1 - m)) * t ^ m :=
            mul_le_mul_of_nonneg_right (coeff_sphereCommP_le hn hp_ge2 hm1 hmp) (pow_nonneg ht m)
        _ = (p.choose m : ℝ) * (n : ℝ) ^ (p - m) * t ^ m +
              4 * ((2 : ℝ) ^ p - ((p : ℝ) + 1)) * ((p - 2).choose (m - 1) : ℝ) *
                (n : ℝ) ^ (p - 2 - (m - 1)) * (t * t ^ (m - 1)) := by
            rw [add_mul, hexp]; congr 1; rw [htm_split]
        _ = (p.choose m : ℝ) * (n : ℝ) ^ (p - m) * t ^ m +
              4 * ((2 : ℝ) ^ p - ((p : ℝ) + 1)) * t *
                (((p - 2).choose (m - 1) : ℝ) * t ^ (m - 1) *
                  (n : ℝ) ^ (p - 2 - (m - 1))) := by ring
    have hbinom1 : (t + (n : ℝ)) ^ p - t ^ p =
        (n : ℝ) ^ p + ∑ m ∈ Finset.Ico 1 p,
          (p.choose m : ℝ) * (n : ℝ) ^ (p - m) * t ^ m := by
      rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
        Nat.choose_self, Nat.cast_one, mul_one, add_sub_cancel_right,
        ← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ p), Finset.sum_range_one]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hbinom2 : (t + (n : ℝ)) ^ ((p : ℤ) - 2) =
        ∑ m ∈ Finset.Ico 1 p,
          ((p - 2).choose (m - 1) : ℝ) * t ^ (m - 1) *
            (n : ℝ) ^ (p - 2 - (m - 1)) := by
      have hz : (p : ℤ) - 2 = ((p - 2 : ℕ) : ℤ) := by omega
      rw [hz, zpow_natCast, add_pow, Finset.sum_Ico_eq_sum_range,
        show p - 1 = (p - 2) + 1 by omega]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Nat.add_sub_cancel_left]; ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_ico
    rw [hsplit, hbinom1, hbinom2]
    linarith [hsum_ico]

private lemma orderEnergyForm_le_pow_rpow_of_massForm_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {Ω : Opens (Metric.sphere (0 : E) 1)} {p m : ℕ} (hp : 1 ≤ p) (hm : m ≤ p)
    {u : SobolevHp0 (𝓡 n) Ω p} (hu : SobolevHp0.massForm u u = 1) :
    SobolevHp0.orderEnergyForm m hm u u ≤
      (SobolevHp0.polyDirichletForm u u ^ (1 / (p : ℝ))) ^ m := by
  have hE := SobolevHp0.orderEnergyForm_le_rpow hp hm u
  have hlam : 0 ≤ SobolevHp0.polyDirichletForm u u := SobolevHp0.polyDirichletForm_self_nonneg u
  rw [hu, Real.one_rpow, one_mul, ← one_div_mul_eq_div, Real.rpow_mul hlam,
    Real.rpow_natCast] at hE
  exact hE

/-- **Spherical poly-Laplacian commutator trace inequality**: on the round unit sphere
`Sⁿ = Metric.sphere (0 : E) 1` (`1 ≤ n`, `1 ≤ p`), for any orthonormal basis `b` of `E`, any
open set `Ω ⊆ Sⁿ`, and any `u ∈ H^p_0(Ω)` with `M_p(u, u) = 1`, setting `λ = P_p(u, u)`,
`∑_i (P_p(h_{b_i} u, h_{b_i} u) - λ M_p(h_{b_i} u, h_{b_i} u)) ≤
(λ^{1/p} + n)^p - λ + 4 (2^p - p - 1) λ^{1/p} (λ^{1/p} + n)^{p - 2}`. -/
theorem sum_polyDirichletForm_heightMul_sub_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (hn : 1 ≤ n) {p : ℕ} (hp : 1 ≤ p) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (Ω : Opens (Metric.sphere (0 : E) 1)) {u : SobolevHp0 (𝓡 n) Ω p}
    (hu : SobolevHp0.massForm u u = 1) :
    let lam := SobolevHp0.polyDirichletForm u u
    ∑ i : ι, (SobolevHp0.polyDirichletForm (SobolevHp0.heightMul Ω p (b i) u)
          (SobolevHp0.heightMul Ω p (b i) u) -
        lam * SobolevHp0.massForm (SobolevHp0.heightMul Ω p (b i) u)
          (SobolevHp0.heightMul Ω p (b i) u)) ≤
      (lam ^ (1 / (p : ℝ)) + (n : ℝ)) ^ p - lam +
        4 * ((2 : ℝ) ^ p - ((p : ℝ) + 1)) * lam ^ (1 / (p : ℝ)) *
          (lam ^ (1 / (p : ℝ)) + (n : ℝ)) ^ ((p : ℤ) - 2) := by
  intro lam
  have hlam : 0 ≤ lam := SobolevHp0.polyDirichletForm_self_nonneg u
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have htp : (lam ^ (1 / (p : ℝ))) ^ p = lam := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hP_sum := sum_polyDirichletForm_heightMul_eq b Ω p u
  have hM_sum := sum_massForm_heightMul_eq b Ω p u
  have hmul_sum : ∑ i : ι, lam * SobolevHp0.massForm (SobolevHp0.heightMul Ω p (b i) u)
        (SobolevHp0.heightMul Ω p (b i) u) = lam := by
    rw [← Finset.mul_sum, hM_sum, hu, mul_one]
  have hlhs : ∑ i : ι, (SobolevHp0.polyDirichletForm (SobolevHp0.heightMul Ω p (b i) u)
          (SobolevHp0.heightMul Ω p (b i) u) -
        lam * SobolevHp0.massForm (SobolevHp0.heightMul Ω p (b i) u)
          (SobolevHp0.heightMul Ω p (b i) u)) =
      ∑ m : Fin p, (sphereCommP n p).coeff m.1 *
        SobolevHp0.orderEnergyForm m.1 (Nat.le_of_lt m.2) u u := by
    rw [Finset.sum_sub_distrib, hP_sum, hmul_sum, Fin.sum_univ_castSucc]
    dsimp only [Fin.val_last, Fin.val_castSucc]
    rw [coeff_sphereCommP_self, one_mul, polyDirichletForm_eq_orderEnergyForm_self Ω p _ u]
    exact add_sub_cancel_right _ lam
  have hstep1 : ∑ m : Fin p, (sphereCommP n p).coeff m.1 *
        SobolevHp0.orderEnergyForm m.1 (Nat.le_of_lt m.2) u u ≤
      ∑ m ∈ Finset.range p, (sphereCommP n p).coeff m * (lam ^ (1 / (p : ℝ))) ^ m := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
      (orderEnergyForm_le_pow_rpow_of_massForm_eq_one hp (Nat.le_of_lt m.2) hu)
      (coeff_sphereCommP_nonneg n p m.1)
  rw [hlhs]
  refine hstep1.trans ?_
  have hfin := sum_coeff_sphereCommP_mul_pow_le hn hp (Real.rpow_nonneg hlam (1 / (p : ℝ)))
  rwa [htp] at hfin

end CommutatorSumEstimate

/-! ### Section 4: Closed Unit Sphere Poly-Laplacian Eigenvalues -/
section ClosedSphereSpectrum

private lemma mul_pow_le_of_le_of_pow_le {c e0 e1 ep : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hc : 0 ≤ c) (he0 : 0 < e0) (h1 : c * e0 ≤ e1) (h2 : e1 ^ p ≤ e0 ^ (p - 1) * ep) :
    c ^ p * e0 ≤ ep := by
  have hcomb : e0 ^ (p - 1) * (c ^ p * e0) ≤ e0 ^ (p - 1) * ep := by
    have hexp : e0 ^ (p - 1) * (c ^ p * e0) = (c * e0) ^ p := by
      rw [mul_pow, mul_left_comm, ← pow_succ, Nat.sub_add_cancel hp]
    rw [hexp]
    exact (pow_le_pow_left₀ (mul_nonneg hc he0.le) h1 p).trans h2
  exact le_of_mul_le_mul_left hcomb (pow_pos he0 (p - 1))

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private abbrev UnitSphere (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

private lemma contMDiff_unitSphere_coord (n : ℕ) (i : Fin (n + 1)) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞
      (fun q : UnitSphere n ↦ (q : EuclideanSpace ℝ (Fin (n + 1))) i) := by
  have h : (fun q : UnitSphere n ↦ (q : EuclideanSpace ℝ (Fin (n + 1))) i) =
      sphereHeight (EuclideanSpace.single i (1 : ℝ)) :=
    funext fun q ↦ by simp [sphereHeight_apply, EuclideanSpace.inner_single_left]
  rw [h]
  exact contMDiff_sphereHeight (EuclideanSpace.single i (1 : ℝ))

private def sphereConstOne (n : ℕ) : SmoothCompactSupport (𝓡 n) (⊤ : Opens (UnitSphere n)) :=
  SmoothCompactSupport.mk ⟨fun _ ↦ 1, contMDiff_const⟩ (.of_compactSpace _) (subset_univ _)

private def sphereCoordSmooth (n : ℕ) (i : Fin (n + 1)) :
    SmoothCompactSupport (𝓡 n) (⊤ : Opens (UnitSphere n)) :=
  SmoothCompactSupport.mk
    ⟨fun q ↦ (q : EuclideanSpace ℝ (Fin (n + 1))) i, contMDiff_unitSphere_coord n i⟩
    (.of_compactSpace _) (subset_univ _)

private lemma sphereConstOne_coe (n : ℕ) :
    ((sphereConstOne n : SmoothCompactSupport (𝓡 n) (⊤ : Opens (UnitSphere n))) :
      UnitSphere n → ℝ) = fun _ : UnitSphere n ↦ (1 : ℝ) :=
  SmoothCompactSupport.coe_mk _ _ _

@[simp] private lemma sphereConstOne_apply (n : ℕ) (q : UnitSphere n) :
    sphereConstOne n q = 1 :=
  congrFun (sphereConstOne_coe n) q

private lemma sphereCoordSmooth_coe (n : ℕ) (i : Fin (n + 1)) :
    ((sphereCoordSmooth n i : SmoothCompactSupport (𝓡 n) (⊤ : Opens (UnitSphere n))) :
      UnitSphere n → ℝ) = fun q : UnitSphere n ↦ (q : EuclideanSpace ℝ (Fin (n + 1))) i :=
  SmoothCompactSupport.coe_mk _ _ _

@[simp] private lemma sphereCoordSmooth_apply (n : ℕ) (i : Fin (n + 1)) (q : UnitSphere n) :
    sphereCoordSmooth n i q = (q : EuclideanSpace ℝ (Fin (n + 1))) i :=
  congrFun (sphereCoordSmooth_coe n i) q

private def sphereLowBasis (n : ℕ) :
    Fin (n + 2) → SmoothCompactSupport (𝓡 n) (⊤ : Opens (UnitSphere n)) :=
  Fin.cases (sphereConstOne n) (sphereCoordSmooth n)

private lemma iteratedNegLaplaceBeltrami_sphereConstOne {n p : ℕ} (hp : 1 ≤ p)
    (q : UnitSphere n) :
    iteratedNegLaplaceBeltrami (𝓡 n) p (sphereConstOne n : UnitSphere n → ℝ) q = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  rw [iteratedNegLaplaceBeltrami_add_order (𝓡 n) k 1]
  have h1 : iteratedNegLaplaceBeltrami (𝓡 n) 1 (sphereConstOne n : UnitSphere n → ℝ) = 0 := by
    ext x
    rw [iteratedNegLaplaceBeltrami_succ, iteratedNegLaplaceBeltrami_zero_order,
      sphereConstOne_coe]
    simp
  rw [h1, iteratedNegLaplaceBeltrami_zero]

private lemma iteratedNegLaplaceBeltrami_sphereCoordSmooth (n k : ℕ) (i : Fin (n + 1))
    (q : UnitSphere n) :
    iteratedNegLaplaceBeltrami (𝓡 n) k (sphereCoordSmooth n i : UnitSphere n → ℝ) q =
      (n : ℝ) ^ k * (q : EuclideanSpace ℝ (Fin (n + 1))) i := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    have hfun : iteratedNegLaplaceBeltrami (𝓡 n) k
          (sphereCoordSmooth n i : UnitSphere n → ℝ) =
        (n : ℝ) ^ k • (sphereCoordSmooth n i : UnitSphere n → ℝ) :=
      funext fun y ↦ by rw [ih y, Pi.smul_apply, sphereCoordSmooth_apply, smul_eq_mul]
    rw [show k + 1 = 1 + k by omega, iteratedNegLaplaceBeltrami_add_order (𝓡 n) 1 k, hfun,
      iteratedNegLaplaceBeltrami_smul _ (sphereCoordSmooth n i).contMDiff 1 q,
      iteratedNegLaplaceBeltrami_succ, iteratedNegLaplaceBeltrami_zero_order]
    dsimp only
    have hlap : laplaceBeltrami (𝓡 n) (sphereCoordSmooth n i : UnitSphere n → ℝ) q =
        -(n : ℝ) * (q : EuclideanSpace ℝ (Fin (n + 1))) i := by
      rw [sphereCoordSmooth_coe]
      exact laplaceBeltrami_coord_sphere i q
    rw [hlap, pow_add, pow_one]
    ring

private lemma integral_coord_sphere_eq_zero (n : ℕ) (i : Fin (n + 1)) :
    ∫ q : UnitSphere n, (q : EuclideanSpace ℝ (Fin (n + 1))) i
      ∂riemannianVolume (𝓡 n) (UnitSphere n) = 0 := by
  let Φ := coordReflectionSphereIsometry (d := n) i
  have hcomp := Φ.measurePreserving_riemannianVolume.integral_comp
    Φ.toDiffeomorph.toHomeomorph.measurableEmbedding
    (fun q : UnitSphere n ↦ (q : EuclideanSpace ℝ (Fin (n + 1))) i)
  have hpt : (fun q : UnitSphere n ↦ (Φ q : EuclideanSpace ℝ (Fin (n + 1))) i) =
      fun q : UnitSphere n ↦ -(q : EuclideanSpace ℝ (Fin (n + 1))) i :=
    funext fun q ↦ by simp [Φ, coe_coordReflectionSphereIsometry_apply]
  change ∫ q : UnitSphere n, (Φ q : EuclideanSpace ℝ (Fin (n + 1))) i
      ∂riemannianVolume (𝓡 n) (UnitSphere n) = _ at hcomp
  rw [hpt, integral_neg] at hcomp
  linarith

private lemma integral_coord_mul_coord_sphere_eq_zero (n : ℕ) {i l : Fin (n + 1)}
    (hil : i ≠ l) :
    ∫ q : UnitSphere n,
      (q : EuclideanSpace ℝ (Fin (n + 1))) i * (q : EuclideanSpace ℝ (Fin (n + 1))) l
        ∂riemannianVolume (𝓡 n) (UnitSphere n) = 0 := by
  let Φ := coordReflectionSphereIsometry (d := n) i
  have hcomp := Φ.measurePreserving_riemannianVolume.integral_comp
    Φ.toDiffeomorph.toHomeomorph.measurableEmbedding
    (fun q : UnitSphere n ↦
      (q : EuclideanSpace ℝ (Fin (n + 1))) i * (q : EuclideanSpace ℝ (Fin (n + 1))) l)
  have hpt : (fun q : UnitSphere n ↦
        (Φ q : EuclideanSpace ℝ (Fin (n + 1))) i *
          (Φ q : EuclideanSpace ℝ (Fin (n + 1))) l) =
      fun q : UnitSphere n ↦ -((q : EuclideanSpace ℝ (Fin (n + 1))) i *
        (q : EuclideanSpace ℝ (Fin (n + 1))) l) :=
    funext fun q ↦ by
      simp [Φ, coe_coordReflectionSphereIsometry_apply, hil.symm]
  change ∫ q : UnitSphere n,
      (Φ q : EuclideanSpace ℝ (Fin (n + 1))) i *
        (Φ q : EuclideanSpace ℝ (Fin (n + 1))) l
      ∂riemannianVolume (𝓡 n) (UnitSphere n) = _ at hcomp
  rw [hpt, integral_neg] at hcomp
  linarith

private lemma massBilinForm_sphereLowBasis_pos (n : ℕ) (α : Fin (n + 2)) :
    0 < massBilinForm (𝓡 n) ⊤ (sphereLowBasis n α) (sphereLowBasis n α) := by
  have hV : 0 < riemannianTotalVolume (𝓡 n) (UnitSphere n) :=
    riemannianTotalVolume_sphere_pos (d := n)
  rcases Fin.eq_zero_or_eq_succ α with rfl | ⟨i, rfl⟩
  · simp only [sphereLowBasis, Fin.cases_zero, massBilinForm_apply, sphereConstOne_apply,
      mul_one, integral_const, smul_eq_mul, ← riemannianTotalVolume_def]
    exact hV
  · simp only [sphereLowBasis, Fin.cases_succ, massBilinForm_apply, sphereCoordSmooth_apply,
      ← sq]
    rw [integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure, smul_eq_mul,
      integral_coord_sq_uniformSphereMeasure]
    positivity

private lemma massBilinForm_sphereLowBasis_diag (n : ℕ) {α β : Fin (n + 2)} (hαβ : α ≠ β) :
    massBilinForm (𝓡 n) ⊤ (sphereLowBasis n α) (sphereLowBasis n β) = 0 := by
  rcases Fin.eq_zero_or_eq_succ α with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ β with rfl | ⟨l, rfl⟩
  · exact absurd rfl hαβ
  · simp only [sphereLowBasis, Fin.cases_zero, Fin.cases_succ, massBilinForm_apply,
      sphereConstOne_apply, sphereCoordSmooth_apply, one_mul]
    exact integral_coord_sphere_eq_zero n l
  · rw [massBilinForm_comm]
    simp only [sphereLowBasis, Fin.cases_zero, Fin.cases_succ, massBilinForm_apply,
      sphereConstOne_apply, sphereCoordSmooth_apply, one_mul]
    exact integral_coord_sphere_eq_zero n i
  · have hil : i ≠ l := fun h ↦ hαβ (congrArg Fin.succ h)
    simp only [sphereLowBasis, Fin.cases_succ, massBilinForm_apply, sphereCoordSmooth_apply]
    exact integral_coord_mul_coord_sphere_eq_zero n hil

private lemma orderEnergyBilinForm_sphereLowBasis_eq (n : ℕ) {p : ℕ} (hp : 1 ≤ p)
    (α β : Fin (n + 2)) :
    orderEnergyBilinForm (𝓡 n) ⊤ p (sphereLowBasis n α) (sphereLowBasis n β) =
      if β = 0 then 0
      else (n : ℝ) ^ p *
        massBilinForm (𝓡 n) ⊤ (sphereLowBasis n α) (sphereLowBasis n β) := by
  rw [orderEnergyBilinForm_eq_integral_mul_iteratedNegLaplace]
  rcases Fin.eq_zero_or_eq_succ β with rfl | ⟨l, rfl⟩
  · simp [sphereLowBasis, iteratedNegLaplaceBeltrami_sphereConstOne hp]
  · simp only [Fin.succ_ne_zero, ↓reduceIte, massBilinForm_apply]
    have hpt : ∀ x : UnitSphere n,
        sphereLowBasis n α x *
            iteratedNegLaplaceBeltrami (𝓡 n) p (sphereLowBasis n l.succ : UnitSphere n → ℝ) x =
          (n : ℝ) ^ p * (sphereLowBasis n α x * sphereLowBasis n l.succ x) := fun x ↦ by
      simp only [sphereLowBasis, Fin.cases_succ, iteratedNegLaplaceBeltrami_sphereCoordSmooth,
        sphereCoordSmooth_apply]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]

private lemma courantFischerSet_sphere_top_nonempty (n p : ℕ) {k : ℕ} (hk : k ≤ n + 1) :
    ((orderEnergyBilinForm (𝓡 n) (⊤ : Opens (UnitSphere n)) p).courantFischerSet
      (massBilinForm (𝓡 n) ⊤) ⊤ k).Nonempty := by
  have hli : LinearIndependent ℝ (sphereLowBasis n) := by
    rw [Fintype.linearIndependent_iff]; intro c hc α
    have h0 : massBilinForm (𝓡 n) ⊤ (∑ β, c β • sphereLowBasis n β) (sphereLowBasis n α) = 0 :=
      by rw [hc, map_zero, LinearMap.zero_apply]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h0
    rw [Finset.sum_eq_single α
      (fun β _ hβα ↦ by rw [massBilinForm_sphereLowBasis_diag n hβα, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ α) h)] at h0
    exact (mul_eq_zero.mp h0).resolve_right (massBilinForm_sphereLowBasis_pos n α).ne'
  let W' := Submodule.span ℝ (Set.range (sphereLowBasis n))
  have hFin' : Module.Finite ℝ W' := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have hDim' : Module.finrank ℝ W' = n + 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  obtain ⟨W, _, hFin, hDim⟩ :=
    @LinearMap.BilinForm.exists_submodule_le_finrank_eq _ _ _ W' hFin' (k + 1) (by omega)
  exact ⟨_, W, ⟨le_top, hFin, hDim⟩, rfl⟩

/-- On the closed round unit sphere `Sⁿ = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`,
the bottom variational poly-Laplacian eigenvalue `λ_0` of `(-Δ)^p` (`1 ≤ p`) vanishes. -/
theorem polyDirichletEigenvalue_sphere_top_zero {n p : ℕ} (hp : 1 ≤ p) :
    polyDirichletEigenvalue (𝓡 n)
      (⊤ : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) p 0 = 0 := by
  refine le_antisymm ?_ (polyDirichletEigenvalue_nonneg _ _ _)
  rw [polyDirichletEigenvalue_eq_smooth
    (courantFischerSet_sphere_top_nonempty n p (Nat.zero_le _))]
  have hne0 : sphereLowBasis n 0 ≠ 0 := fun h ↦ by
    have hp0 := massBilinForm_sphereLowBasis_pos n 0
    rw [h, map_zero] at hp0; exact lt_irrefl 0 hp0
  have hle := LinearMap.BilinForm.courantFischer_zero_le_rayleighQuotient
    (a := orderEnergyBilinForm (𝓡 n) (⊤ : Opens (UnitSphere n)) p)
    (b := massBilinForm (𝓡 n) ⊤) (V := ⊤) Submodule.mem_top hne0
    (LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg
      (orderEnergyBilinForm_isNonnegOn _ p) (massBilinForm_isPosDefOn _) 0)
  rw [LinearMap.BilinForm.rayleighQuotient_def,
    orderEnergyBilinForm_sphereLowBasis_eq n hp 0 0] at hle
  simpa using hle

private lemma courantFischerSet_hp0_sphere_top_nonempty (n p : ℕ) {k : ℕ} (hk : k ≤ n + 1) :
    ((SobolevHp0.polyDirichletForm (I := 𝓡 n) (Ω := (⊤ : Opens (UnitSphere n)))
        (p := p)).toBilinForm.courantFischerSet
      (SobolevHp0.massForm (I := 𝓡 n) (Ω := ⊤) (p := p)).toBilinForm ⊤ k).Nonempty := by
  have hcomp_p : (SobolevHp0.polyDirichletForm (I := 𝓡 n) (Ω := (⊤ : Opens (UnitSphere n)))
      (p := p)).toBilinForm.comp SobolevHp0.ofSmoothCompact SobolevHp0.ofSmoothCompact =
      orderEnergyBilinForm (𝓡 n) ⊤ p := by
    ext u v; exact SobolevHp0.polyDirichletForm_ofSmoothCompact u v
  have hcomp_m : (SobolevHp0.massForm (I := 𝓡 n) (Ω := (⊤ : Opens (UnitSphere n)))
      (p := p)).toBilinForm.comp SobolevHp0.ofSmoothCompact SobolevHp0.ofSmoothCompact =
      massBilinForm (𝓡 n) ⊤ := by
    ext u v; exact SobolevHp0.massForm_ofSmoothCompact u v
  exact courantFischerSet_nonempty_of_smooth SobolevHp0.ofSmoothCompact_injective
    (by rw [hcomp_p, hcomp_m]; exact courantFischerSet_sphere_top_nonempty n p hk)

private lemma le_polyDirichletEigenvalue_sphere_top_one {n p : ℕ} (hp : 1 ≤ p) :
    (n : ℝ) ^ p ≤ polyDirichletEigenvalue (𝓡 n) (⊤ : Opens (UnitSphere n)) p 1 := by
  rw [polyDirichletEigenvalue_eq_smooth
    (courantFischerSet_sphere_top_nonempty n p (by omega : 1 ≤ n + 1))]
  refine LinearMap.BilinForm.le_courantFischer_of_forall_ortho_le
    (massBilinForm_isPosDefOn _)
    (courantFischerSet_sphere_top_nonempty n p (by omega : 1 ≤ n + 1))
    (fun _ : Fin 1 ↦ sphereConstOne n) fun v _ hvortho ↦ ?_
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hv_int : ∫ x : UnitSphere n, v x ∂riemannianVolume (𝓡 n) (UnitSphere n) = 0 := by
      have h0 := hvortho 0
      simpa [massBilinForm_apply] using h0
    have hspec := le_integral_norm_sq_mgradient_sphere_of_ortho (d := n) v.contMDiff 1
      fun ℓ hℓ P hP ↦ by
        have hℓ0 : ℓ = 0 := Nat.lt_one_iff.mp hℓ; subst hℓ0
        have hhom : P ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℝ 0 :=
          MvPolynomial.harmonicSubmodule_le_homogeneousSubmodule 0 hP
        rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hhom
        obtain ⟨c, rfl⟩ := hhom
        have hpt : (fun x : UnitSphere n ↦ v x * MvPolynomial.sphereEval
              ((algebraMap ℝ (MvPolynomial (Fin (n + 1)) ℝ)) c) x) =
            fun x : UnitSphere n ↦ v x * c :=
          funext fun x ↦ by simp
        change ∫ x : UnitSphere n, v x * MvPolynomial.sphereEval
            ((algebraMap ℝ (MvPolynomial (Fin (n + 1)) ℝ)) c) x
            ∂riemannianVolume (𝓡 n) (UnitSphere n) = 0
        rw [hpt, integral_mul_const, hv_int, zero_mul]
    have hE1 : (n : ℝ) * orderEnergyBilinForm (𝓡 n) ⊤ 0 v v ≤
        orderEnergyBilinForm (𝓡 n) ⊤ 1 v v := by
      rw [orderEnergyBilinForm_zero_eq_mass, orderEnergyBilinForm_one_eq_dirichlet,
        massBilinForm_apply, dirichletBilinForm_apply]
      have hsq : (fun x : UnitSphere n ↦ v x * v x) = fun x ↦ v x ^ 2 :=
        funext fun x ↦ (sq (v x)).symm
      have hgr : (fun x : UnitSphere n ↦
          ⟪mgradient (𝓡 n) (v : UnitSphere n → ℝ) x,
            mgradient (𝓡 n) (v : UnitSphere n → ℝ) x⟫_ℝ) =
          fun x ↦ ‖mgradient (𝓡 n) (v : UnitSphere n → ℝ) x‖ ^ 2 :=
        funext fun x ↦ real_inner_self_eq_norm_sq _
      rw [hsq, hgr]
      simpa using hspec
    have hpos : 0 < massBilinForm (𝓡 n) ⊤ v v :=
      massBilinForm_isPosDefOn _ v Submodule.mem_top hv0
    have hpos0 : 0 < orderEnergyBilinForm (𝓡 n) ⊤ 0 v v := by
      rwa [orderEnergyBilinForm_zero_eq_mass]
    have hpow2 := orderEnergyBilinForm_pow_le (I := 𝓡 n) (Ω := ⊤) (r := 1) hp v
    rw [pow_one] at hpow2
    have hres := mul_pow_le_of_le_of_pow_le hp (by positivity) hpos0 hE1 hpow2
    rwa [orderEnergyBilinForm_zero_eq_mass] at hres

private lemma polyDirichletEigenvalue_sphere_top_add_one_le {n p : ℕ} (hp : 1 ≤ p) :
    polyDirichletEigenvalue (𝓡 n) (⊤ : Opens (UnitSphere n)) p (n + 1) ≤ (n : ℝ) ^ p := by
  rw [polyDirichletEigenvalue_eq_smooth (courantFischerSet_sphere_top_nonempty n p le_rfl)]
  have hene : ∀ α : Fin (n + 2), sphereLowBasis n α ≠ 0 := fun α h ↦ by
    have hpα := massBilinForm_sphereLowBasis_pos n α
    rw [h, map_zero] at hpα; exact lt_irrefl 0 hpα
  have hdiag_a : ∀ α β : Fin (n + 2), α ≠ β →
      orderEnergyBilinForm (𝓡 n) ⊤ p (sphereLowBasis n α) (sphereLowBasis n β) = 0 := by
    intro α β hαβ
    rw [orderEnergyBilinForm_sphereLowBasis_eq n hp α β]
    split_ifs with hβ
    · rfl
    · rw [massBilinForm_sphereLowBasis_diag n hαβ, mul_zero]
  refine (LinearMap.BilinForm.courantFischer_le_of_diag (sphereLowBasis n)
    (fun _ ↦ Submodule.mem_top) hene (massBilinForm_isPosDefOn _)
    (fun _ _ h ↦ massBilinForm_sphereLowBasis_diag n h) hdiag_a
    (LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg
      (orderEnergyBilinForm_isNonnegOn _ p) (massBilinForm_isPosDefOn _) (n + 1))).trans ?_
  refine Finset.sup'_le Finset.univ_nonempty _ fun α _ ↦ ?_
  rw [LinearMap.BilinForm.rayleighQuotient_def,
    orderEnergyBilinForm_sphereLowBasis_eq n hp α α]
  split_ifs with hα
  · rw [zero_div]; positivity
  · rw [mul_div_cancel_right₀ _ (massBilinForm_sphereLowBasis_pos n α).ne']

/-- On the closed round unit sphere `Sⁿ = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`,
for every `p ≥ 1` and `0 ≤ j ≤ n`, the `(j + 1)`-th (0-indexed) variational poly-Laplacian
eigenvalue of `(-Δ)^p` equals `n^p`. -/
theorem polyDirichletEigenvalue_sphere_top_succ {n p : ℕ} (hp : 1 ≤ p) {j : ℕ} (hj : j ≤ n) :
    polyDirichletEigenvalue (𝓡 n)
      (⊤ : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) p (j + 1) =
      (n : ℝ) ^ p :=
  le_antisymm
    ((polyDirichletEigenvalue_mono (by omega : j + 1 ≤ n + 1)
      (courantFischerSet_hp0_sphere_top_nonempty n p le_rfl)).trans
      (polyDirichletEigenvalue_sphere_top_add_one_le hp))
    ((le_polyDirichletEigenvalue_sphere_top_one hp).trans
      (polyDirichletEigenvalue_mono (by omega : 1 ≤ j + 1)
        (courantFischerSet_hp0_sphere_top_nonempty n p (by omega))))

/-- Domain-monotonicity lower bound on any nonempty open spherical domain `Ω ⊆ Sⁿ` (`1 ≤ n`,
`1 ≤ p`, `0 ≤ j ≤ n`): `n^p ≤ λ_{j+1}(Ω)`. -/
theorem le_polyDirichletEigenvalue_sphere_succ {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {Ω : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    (hΩ : (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).Nonempty)
    {j : ℕ} (hj : j ≤ n) :
    (n : ℝ) ^ p ≤ polyDirichletEigenvalue (𝓡 n) Ω p (j + 1) := by
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace, Fintype.card_fin] using hn
  rw [← polyDirichletEigenvalue_sphere_top_succ hp hj]
  exact polyDirichletEigenvalue_le_of_le (le_top : Ω ≤ ⊤)
    (courantFischerSet_smoothCompactSupport_nonempty (I := 𝓡 n) hdim hΩ p (j + 1))

/-! ### Section 5: Concrete Sharpness and Non-Vacuity Witnesses -/

/-- Sharpness of the hypothesis `1 ≤ n` in `coeff_sphereCommP_le`: at `n = 0`, `p = 3`, `m = 1`,
`(sphereCommP 0 3).coeff 1 = 8`, whereas the `n ≥ 1` domination bound evaluates to `0`. -/
theorem coeff_sphereCommP_zero_dim_three_one :
    (sphereCommP 0 3).coeff 1 = 8 := by
  have h : sphereCommP 0 3 =
      Polynomial.X ^ 3 + (12 : Polynomial ℝ) * Polynomial.X ^ 2 +
        (8 : Polynomial ℝ) * Polynomial.X := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, sphereCommP_succ, sphereCommP_two, sphereCommR_two,
      Nat.cast_zero, map_zero, add_zero]
    ring
  rw [h, show (12 : Polynomial ℝ) = Polynomial.C 12 from rfl,
    show (8 : Polynomial ℝ) = Polynomial.C 8 from rfl]
  simp

/-- Concrete biharmonic (`p = 2`) spectrum on the round unit 2-sphere `S²`:
`λ_0 = 0` and `λ_1 = λ_2 = λ_3 = 4`. -/
theorem polyDirichletEigenvalue_sphere_two_biharmonic :
    polyDirichletEigenvalue (𝓡 2)
        (⊤ : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) 2 0 = 0 ∧
      ∀ j ≤ 2, polyDirichletEigenvalue (𝓡 2)
        (⊤ : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) 2 (j + 1) = 4 := by
  refine ⟨polyDirichletEigenvalue_sphere_top_zero (by decide), fun j hj ↦ ?_⟩
  rw [polyDirichletEigenvalue_sphere_top_succ (n := 2) (p := 2) (by decide) hj]
  norm_num

end ClosedSphereSpectrum

end Manifold
end
