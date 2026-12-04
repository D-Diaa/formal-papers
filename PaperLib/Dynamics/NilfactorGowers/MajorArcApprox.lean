module

public import PaperLib.Dynamics.NilfactorGowers.DiscreteFourier
public import PaperLib.Dynamics.NilfactorGowers.LatticeTransference
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.Sieve.BombieriVinogradov
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Totient

/-!
# Major-Arc Multiplier Approximations for Polynomial and Prime Averages

This module connects the discrete Fourier multipliers of `DiscreteFourier`, the canonical lattice
averages of `LatticeTransference`, and the Siegel–Walfisz and Prime Number theorems of
`SiegelWalfisz`.

## Main definitions (`MeasureTheory.MajorArcApprox`)

- `polyMult`, `vonMangoldtMult`, `contPolyMult`, `polyGaussSum`, `primeGaussSum`, each accompanied
  by a `@[simp]` `_apply` lemma.

## Main theorems

- `polyLatticeAvg_eq_discMult`, `vonMangoldtLatticeAvg_eq_discMult`: exact Fourier multiplier
  identities for finitely supported functions on `ℤ^d`.
- `exists_polyMult_majorArc_approx`: major-arc approximation for `polyMult`.
- `exists_vonMangoldtMult_majorArc_approx`: major-arc approximation for `vonMangoldtMult` via
  `SiegelWalfisz.exists_siegel_walfisz_prime_ap`.
- `norm_contPolyMult_le_one`, `norm_contPolyMult_sub_one_le`,
  `norm_contPolyMult_sub_le_small`, `norm_contPolyMult_sub_le_ratio`: uniform and incremental
  bounds for `contPolyMult`.
- `exists_vonMangoldt_sum_pnt_error`: PNT error `O(N / (log N)²)` for `∑_{n=1}^N Λ(n) - N`.
-/

@[expose] public section

open ArithmeticFunction Complex Finset Filter MeasureTheory Real
open MeasureTheory.LatticeTransference

namespace MeasureTheory.MajorArcApprox

/-! ### 1. Core Definitions -/

/-- Discrete polynomial exponential sum multiplier
`N⁻¹ ∑_{n=1}^N exp(2πi ∑_{j=0}^{d-1} n^{j+1} ξ_j)`. -/
noncomputable def polyMult (d N : ℕ) (ξ : Fin d → ℝ) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
    Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (((n : ℝ) ^ (j.1 + 1)) * ξ j : ℝ))

@[simp]
theorem polyMult_apply (d N : ℕ) (ξ : Fin d → ℝ) :
    polyMult d N ξ = ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (((n : ℝ) ^ (j.1 + 1)) * ξ j : ℝ)) :=
  rfl

/-- Von Mangoldt polynomial exponential sum multiplier
`N⁻¹ ∑_{n=1}^N Λ(n) exp(2πi ∑_{j=0}^{d-1} n^{j+1} ξ_j)`. -/
noncomputable def vonMangoldtMult (d N : ℕ) (ξ : Fin d → ℝ) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
    (ArithmeticFunction.vonMangoldt n : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (((n : ℝ) ^ (j.1 + 1)) * ξ j : ℝ))

@[simp]
theorem vonMangoldtMult_apply (d N : ℕ) (ξ : Fin d → ℝ) :
    vonMangoldtMult d N ξ = ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.vonMangoldt n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (((n : ℝ) ^ (j.1 + 1)) * ξ j : ℝ)) :=
  rfl

/-- Continuous oscillatory integral multiplier
`∫_0^1 exp(2πi ∑_{j=0}^{d-1} (t u)^{j+1} ξ_j) du`. -/
noncomputable def contPolyMult (d : ℕ) (t : ℝ) (ξ : Fin d → ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..1,
    Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (((t * u) ^ (j.1 + 1)) * ξ j : ℝ))

@[simp]
theorem contPolyMult_apply (d : ℕ) (t : ℝ) (ξ : Fin d → ℝ) :
    contPolyMult d t ξ = ∫ u in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (((t * u) ^ (j.1 + 1)) * ξ j : ℝ)) :=
  rfl

/-- Complete polynomial Gauss sum `q⁻¹ ∑_{r=0}^{q-1} exp(2πi ∑_{j=0}^{d-1} r^{j+1} a_j / q)`. -/
noncomputable def polyGaussSum (d q : ℕ) (a : Fin d → ℤ) : ℂ :=
  ((q : ℂ)⁻¹) * ∑ r ∈ Finset.range q,
    Complex.exp (2 * Real.pi * Complex.I *
      ∑ j : Fin d, (((r : ℝ) ^ (j.1 + 1)) * ((a j : ℝ) / (q : ℝ)) : ℝ))

@[simp]
theorem polyGaussSum_apply (d q : ℕ) (a : Fin d → ℤ) :
    polyGaussSum d q a = ((q : ℂ)⁻¹) * ∑ r ∈ Finset.range q,
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ j : Fin d, (((r : ℝ) ^ (j.1 + 1)) * ((a j : ℝ) / (q : ℝ)) : ℝ)) :=
  rfl

/-- Reduced polynomial Gauss sum over units modulo `q`:
`φ(q)⁻¹ ∑_{r < q, gcd(r, q) = 1} exp(2πi ∑_{j=0}^{d-1} r^{j+1} a_j / q)`. -/
noncomputable def primeGaussSum (d q : ℕ) (a : Fin d → ℤ) : ℂ :=
  ((q.totient : ℂ)⁻¹) * ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
    Complex.exp (2 * Real.pi * Complex.I *
      ∑ j : Fin d, (((r : ℝ) ^ (j.1 + 1)) * ((a j : ℝ) / (q : ℝ)) : ℝ))

@[simp]
theorem primeGaussSum_apply (d q : ℕ) (a : Fin d → ℤ) :
    primeGaussSum d q a = ((q.totient : ℂ)⁻¹) *
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ j : Fin d, (((r : ℝ) ^ (j.1 + 1)) * ((a j : ℝ) / (q : ℝ)) : ℝ)) :=
  rfl

/-! ### 2. Exact Fourier Multiplier Identities -/

private lemma weighted_lattice_eq_discMult {d N : ℕ} (w : ℕ → ℂ)
    {g : (Fin d → ℤ) → ℂ} (hg : g.support.Finite) (m : Fin d → ℤ) :
    ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, w n * g (m + polyVec d n) =
      IonescuWainger.discMult
        (fun ξ ↦ ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, w n *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ j : Fin d, (((n : ℝ) ^ (j.1 + 1)) * ξ j : ℝ))) g m := by
  have hshift := IonescuWainger.discMult_shift_avg (d := d) (Finset.Icc 1 N)
    (fun n ↦ ((N : ℂ)⁻¹) * w n) (fun n ↦ -polyVec d n) hg m
  have hsym : (fun ξ : Fin d → ℝ ↦ ∑ n ∈ Finset.Icc 1 N, (((N : ℂ)⁻¹) * w n) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : Fin d, (((-polyVec d n) i : ℤ) : ℂ) * (ξ i : ℂ))) =
      fun ξ : Fin d → ℝ ↦ ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, w n *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ j : Fin d, (((n : ℝ) ^ (j.1 + 1)) * ξ j : ℝ)) := by
    ext ξ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc]
    congr 2; congr 1
    have hsum : (∑ i : Fin d, (((-polyVec d n) i : ℤ) : ℂ) * (ξ i : ℂ)) =
        -((∑ j : Fin d, (((n : ℝ) ^ (j.1 + 1)) * ξ j : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [polyVec_apply]
    rw [hsum]; ring
  rw [hsym] at hshift
  rw [hshift, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [sub_neg_eq_add, mul_assoc]

/-- Exact discrete Fourier multiplier representation of `polyLatticeAvg` on finitely supported
functions. -/
theorem polyLatticeAvg_eq_discMult {d N : ℕ} {g : (Fin d → ℤ) → ℂ} (hg : g.support.Finite)
    (m : Fin d → ℤ) :
    polyLatticeAvg d N g m = IonescuWainger.discMult (polyMult d N) g m := by
  have h := weighted_lattice_eq_discMult (d := d) (N := N) (fun _ ↦ (1 : ℂ)) hg m
  have hsym : (fun ξ : Fin d → ℝ ↦ ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, (1 : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ j : Fin d, (((n : ℝ) ^ (j.1 + 1)) * ξ j : ℝ))) = polyMult d N := by
    ext ξ; simp [polyMult_apply]
  rw [hsym] at h
  simpa [polyLatticeAvg_apply] using h

/-- Exact discrete Fourier multiplier representation of `vonMangoldtLatticeAvg` on finitely
supported functions. -/
theorem vonMangoldtLatticeAvg_eq_discMult {d N : ℕ} {g : (Fin d → ℤ) → ℂ} (hg : g.support.Finite)
    (m : Fin d → ℤ) :
    vonMangoldtLatticeAvg d N g m = IonescuWainger.discMult (vonMangoldtMult d N) g m := by
  have h := weighted_lattice_eq_discMult (d := d) (N := N)
    (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) hg m
  have hsym : (fun ξ : Fin d → ℝ ↦ ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.vonMangoldt n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ j : Fin d, (((n : ℝ) ^ (j.1 + 1)) * ξ j : ℝ))) = vonMangoldtMult d N := by
    ext ξ; rfl
  rw [hsym] at h
  simpa [vonMangoldtLatticeAvg_apply] using h

/-! ### 3. Elementary Phase, Exponential, and `contPolyMult` Bounds -/

private noncomputable def polyExp {d : ℕ} (t : ℝ) (ξ : Fin d → ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, ((t ^ (j.1 + 1)) * ξ j : ℝ))

private lemma norm_exp_two_pi_I_real (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_polyExp {d : ℕ} (t : ℝ) (ξ : Fin d → ℝ) : ‖polyExp t ξ‖ = 1 :=
  norm_exp_two_pi_I_real _

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((x : ℂ) * Complex.I)) x := fun x ↦ by
    simpa [mul_comm] using
      ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I).cexp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := θ)
    (fun x _ ↦ hderiv x) ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.I * Complex.exp ((x : ℂ) * Complex.I)).intervalIntegrable _ _)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := θ) (C := 1)
    (f := fun x : ℝ ↦ Complex.I * Complex.exp ((x : ℂ) * Complex.I))
    (fun x _ ↦ by rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one])

private lemma norm_exp_two_pi_I_sub_le (x y : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))‖ ≤ 2 * Real.pi * |x - y| := by
  rw [show Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) -
      Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) *
        (Complex.exp (((2 * Real.pi * (x - y) : ℝ) : ℂ) * Complex.I) - 1) by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring,
    norm_mul, norm_exp_two_pi_I_real, one_mul]
  exact (norm_exp_ofReal_mul_I_sub_one_le _).trans_eq
    (by rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)])

private lemma pow_sub_pow_le {s t M : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htM : t ≤ M) (k : ℕ) :
    t ^ (k + 1) - s ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * M ^ k * (t - s) := by
  have hM : 0 ≤ M := hs.trans (hst.trans htM)
  have hfac : t ^ (k + 1) - s ^ (k + 1) =
      (t - s) * ∑ i ∈ Finset.range (k + 1), t ^ i * s ^ (k - i) := by
    have h := geom_sum₂_mul t s (k + 1); simp only [Nat.add_sub_cancel] at h; rw [← h, mul_comm]
  rw [hfac]
  have hsum_le : ∑ i ∈ Finset.range (k + 1), t ^ i * s ^ (k - i) ≤ ((k + 1 : ℕ) : ℝ) * M ^ k := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (k + 1), M ^ k := Finset.sum_le_sum fun i hi ↦ by
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact (mul_le_mul (pow_le_pow_left₀ (hs.trans hst) htM i)
            (pow_le_pow_left₀ hs (hst.trans htM) (k - i)) (by positivity) (by positivity)).trans_eq
            (by rw [← pow_add, Nat.add_sub_of_le hik])
      _ = ((k + 1 : ℕ) : ℝ) * M ^ k := by simp
  exact (mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hst)).trans_eq (by ring)

private lemma norm_polyExp_sub_le {d : ℕ} {s t M : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htM : t ≤ M)
    (β : Fin d → ℝ) :
    ‖polyExp t β - polyExp s β‖ ≤
      2 * Real.pi * (t - s) * ∑ j : Fin d, ((j.1 + 1 : ℕ) : ℝ) * M ^ j.1 * |β j| := by
  dsimp only [polyExp]
  refine (norm_exp_two_pi_I_sub_le _ _).trans ?_
  rw [← Finset.sum_sub_distrib, mul_assoc (2 * Real.pi)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
    rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hs hst _))]
    exact (mul_le_mul_of_nonneg_right (pow_sub_pow_le hs hst htM j.1) (abs_nonneg _)).trans_eq
      (by ring))

private lemma sum_deg_mul_pow_le {d : ℕ} {M : ℝ} (hM : 0 < M) (β : Fin d → ℝ) :
    ∑ j : Fin d, ((j.1 + 1 : ℕ) : ℝ) * M ^ j.1 * |β j| ≤
      ((d : ℝ) / M) * ∑ j : Fin d, M ^ (j.1 + 1) * |β j| := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [show (d : ℝ) / M * (M ^ (j.1 + 1) * |β j|) = (d : ℝ) * M ^ j.1 * |β j| by
    rw [pow_succ]; field_simp [hM.ne']]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.2) (by positivity)) (abs_nonneg _)

/-- Trivial uniform bound `‖contPolyMult d t ξ‖ ≤ 1`. -/
theorem norm_contPolyMult_le_one (d : ℕ) (t : ℝ) (ξ : Fin d → ℝ) :
    ‖contPolyMult d t ξ‖ ≤ 1 := by
  rw [contPolyMult_apply]
  simpa [polyExp] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 1) (f := fun u : ℝ ↦ polyExp (t * u) ξ) (fun u _ ↦ (norm_polyExp (t * u) ξ).le)

/-- Small-frequency bound for `contPolyMult d t ξ - 1`. -/
theorem norm_contPolyMult_sub_one_le (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (ξ : Fin d → ℝ) :
    ‖contPolyMult d t ξ - 1‖ ≤ 2 * Real.pi * ∑ j : Fin d, t ^ (j.1 + 1) * |ξ j| := by
  have hcont : Continuous (fun u : ℝ ↦ polyExp (t * u) ξ) := by dsimp only [polyExp]; fun_prop
  change ‖(∫ u in (0 : ℝ)..1, polyExp (t * u) ξ) - 1‖ ≤ _
  rw [show (1 : ℂ) = ∫ _u in (0 : ℝ)..1, (1 : ℂ) by simp,
    ← intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1) intervalIntegrable_const]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 2 * Real.pi * ∑ j : Fin d, t ^ (j.1 + 1) * |ξ j|)
    (f := fun u : ℝ ↦ polyExp (t * u) ξ - 1) fun u hu ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu0 : 0 ≤ u := hu.1.le
      have h0 : (1 : ℂ) = Complex.exp (2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ)) := by simp
      dsimp only [polyExp]; rw [h0]
      refine (norm_exp_two_pi_I_sub_le _ 0).trans ?_
      rw [sub_zero]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ ↦ ?_)) (by positivity)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right ht hu.2) _) (abs_nonneg _)

/-- Small-frequency increment bound for `contPolyMult d t ξ - contPolyMult d s ξ`. -/
theorem norm_contPolyMult_sub_le_small (d : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (ξ : Fin d → ℝ) :
    ‖contPolyMult d t ξ - contPolyMult d s ξ‖ ≤
      2 * Real.pi * ((t - s) / t) * ∑ j : Fin d, ((j.1 + 1 : ℕ) : ℝ) * t ^ (j.1 + 1) * |ξ j| := by
  have ht_pos : 0 < t := hs.trans_le hst
  have hcont_t : Continuous (fun u : ℝ ↦ polyExp (t * u) ξ) := by dsimp only [polyExp]; fun_prop
  have hcont_s : Continuous (fun u : ℝ ↦ polyExp (s * u) ξ) := by dsimp only [polyExp]; fun_prop
  change ‖(∫ u in (0 : ℝ)..1, polyExp (t * u) ξ) - ∫ u in (0 : ℝ)..1, polyExp (s * u) ξ‖ ≤ _
  rw [← intervalIntegral.integral_sub (hcont_t.intervalIntegrable 0 1)
    (hcont_s.intervalIntegrable 0 1)]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 2 * Real.pi * ((t - s) / t) *
      ∑ j : Fin d, ((j.1 + 1 : ℕ) : ℝ) * t ^ (j.1 + 1) * |ξ j|)
    (f := fun u : ℝ ↦ polyExp (t * u) ξ - polyExp (s * u) ξ) fun u hu ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu0 : 0 ≤ u := hu.1.le
      have hu1 : u ≤ 1 := hu.2
      have h1 := norm_polyExp_sub_le (M := t) (mul_nonneg hs.le hu0)
        (mul_le_mul_of_nonneg_right hst hu0) (mul_le_of_le_one_right ht_pos.le hu1) ξ
      have hdiff : t * u - s * u ≤ t - s := by nlinarith
      have hsum_eq : t⁻¹ * ∑ j : Fin d, ((j.1 + 1 : ℕ) : ℝ) * t ^ (j.1 + 1) * |ξ j| =
          ∑ j : Fin d, ((j.1 + 1 : ℕ) : ℝ) * t ^ j.1 * |ξ j| := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ]; field_simp [ht_pos.ne']
      exact h1.trans ((by gcongr : 2 * Real.pi * (t * u - s * u) *
        ∑ j : Fin d, ((j.1 + 1 : ℕ) : ℝ) * t ^ j.1 * |ξ j| ≤
        2 * Real.pi * (t - s) * ∑ j : Fin d, ((j.1 + 1 : ℕ) : ℝ) * t ^ j.1 * |ξ j|).trans_eq
        (by rw [← hsum_eq]; ring))

/-- Scale-ratio increment bound `‖contPolyMult d t ξ - contPolyMult d s ξ‖ ≤ 2 * (t - s) / t`. -/
theorem norm_contPolyMult_sub_le_ratio (d : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (ξ : Fin d → ℝ) :
    ‖contPolyMult d t ξ - contPolyMult d s ξ‖ ≤ 2 * ((t - s) / t) := by
  have ht_pos : 0 < t := hs.trans_le hst
  have hcont : Continuous (fun v : ℝ ↦ polyExp v ξ) := by dsimp only [polyExp]; fun_prop
  have hchange : ∀ r : ℝ, 0 < r →
      contPolyMult d r ξ = ((r : ℂ)⁻¹) * ∫ v in (0 : ℝ)..r, polyExp v ξ := fun r hr ↦ by
    have hsub := intervalIntegral.integral_comp_mul_left (f := fun v : ℝ ↦ polyExp v ξ)
      (a := (0 : ℝ)) (b := 1) hr.ne'
    simp only [mul_zero, mul_one] at hsub
    rw [contPolyMult_apply]; simpa [polyExp, Complex.real_smul] using hsub
  rw [hchange t ht_pos, hchange s hs, (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s t)).symm]
  rw [show ((t : ℂ)⁻¹) * ((∫ v in (0 : ℝ)..s, polyExp v ξ) + ∫ v in s..t, polyExp v ξ) -
      ((s : ℂ)⁻¹) * (∫ v in (0 : ℝ)..s, polyExp v ξ) =
      (((t : ℂ)⁻¹) - ((s : ℂ)⁻¹)) * (∫ v in (0 : ℝ)..s, polyExp v ξ) +
      ((t : ℂ)⁻¹) * (∫ v in s..t, polyExp v ξ) by ring]
  have hI1 : ‖∫ v in (0 : ℝ)..s, polyExp v ξ‖ ≤ s := by
    simpa [abs_of_pos hs] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := s) (C := 1) (f := fun v : ℝ ↦ polyExp v ξ) (fun v _ ↦ (norm_polyExp v ξ).le)
  have hI2 : ‖∫ v in s..t, polyExp v ξ‖ ≤ t - s := by
    simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := 1)
        (f := fun v : ℝ ↦ polyExp v ξ) (fun v _ ↦ (norm_polyExp v ξ).le)
  have hcoef1 : ‖((t : ℂ)⁻¹) - ((s : ℂ)⁻¹)‖ = (t - s) / (s * t) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, show t⁻¹ - s⁻¹ = -((t - s) / (s * t)) by field_simp; ring, abs_neg,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hst) (mul_pos hs ht_pos).le)]
  have hcoef2 : ‖((t : ℂ)⁻¹)‖ = t⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  calc
    _ ≤ ‖(((t : ℂ)⁻¹) - ((s : ℂ)⁻¹)) * (∫ v in (0 : ℝ)..s, polyExp v ξ)‖ +
          ‖((t : ℂ)⁻¹) * (∫ v in s..t, polyExp v ξ)‖ := norm_add_le _ _
    _ = ((t - s) / (s * t)) * ‖∫ v in (0 : ℝ)..s, polyExp v ξ‖ +
          t⁻¹ * ‖∫ v in s..t, polyExp v ξ‖ := by rw [norm_mul, norm_mul, hcoef1, hcoef2]
    _ ≤ ((t - s) / (s * t)) * s + t⁻¹ * (t - s) :=
        add_le_add (mul_le_mul_of_nonneg_left hI1 (by positivity))
          (mul_le_mul_of_nonneg_left hI2 (by positivity))
    _ = 2 * ((t - s) / t) := by field_simp [hs.ne', ht_pos.ne']; ring

/-! ### 4. Shared Riemann-Sum and Abel-Summation Infrastructure -/

private lemma norm_riemannSum_sub_contPolyMult_le {d N : ℕ} (hN : 1 ≤ N) (β : Fin d → ℝ) :
    ‖((N : ℂ)⁻¹) * (∑ n ∈ Finset.Icc 1 N, polyExp (n : ℝ) β) - contPolyMult d (N : ℝ) β‖ ≤
      (2 * Real.pi * (d : ℝ) / (N : ℝ)) * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j| := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcont : Continuous (fun u : ℝ ↦ polyExp ((N : ℝ) * u) β) := by
    dsimp only [polyExp]; fun_prop
  have hpart : ∀ K : ℕ, ∫ u in (0 : ℝ)..((K : ℝ) / (N : ℝ)), polyExp ((N : ℝ) * u) β =
      ∑ n ∈ Finset.Icc 1 K,
        ∫ u in (((n - 1 : ℕ) : ℝ) / (N : ℝ))..((n : ℝ) / (N : ℝ)), polyExp ((N : ℝ) * u) β := by
    intro K; induction K with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ← ih, Nat.add_sub_cancel]
      exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm.trans (add_comm _ _)
  have hcont_eq : contPolyMult d (N : ℝ) β =
      ∑ n ∈ Finset.Icc 1 N,
        ∫ u in (((n - 1 : ℕ) : ℝ) / (N : ℝ))..((n : ℝ) / (N : ℝ)), polyExp ((N : ℝ) * u) β := by
    rw [contPolyMult_apply]; simpa [polyExp, div_self hN_pos.ne'] using hpart N
  have hterm_eq : ∀ n ∈ Finset.Icc 1 N, ((N : ℂ)⁻¹) * polyExp (n : ℝ) β =
        ∫ _u in (((n - 1 : ℕ) : ℝ) / (N : ℝ))..((n : ℝ) / (N : ℝ)), polyExp (n : ℝ) β := by
    intro n hn
    rw [intervalIntegral.integral_const, Complex.real_smul]; congr 1
    rw [show ((n : ℝ) / (N : ℝ)) - (((n - 1 : ℕ) : ℝ) / (N : ℝ)) = (N : ℝ)⁻¹ by
      rw [Nat.cast_sub (Finset.mem_Icc.mp hn).1, Nat.cast_one]; field_simp [hN_pos.ne']; ring,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm_eq, hcont_eq, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  let B : ℝ := (2 * Real.pi * (d : ℝ) / (N : ℝ)) * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|
  have hcell : ∀ n ∈ Finset.Icc 1 N,
      ‖(∫ _u in (((n - 1 : ℕ) : ℝ) / (N : ℝ))..((n : ℝ) / (N : ℝ)), polyExp (n : ℝ) β) -
        ∫ u in (((n - 1 : ℕ) : ℝ) / (N : ℝ))..((n : ℝ) / (N : ℝ)), polyExp ((N : ℝ) * u) β‖ ≤
      B * (N : ℝ)⁻¹ := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hab : (((n - 1 : ℕ) : ℝ) / (N : ℝ)) ≤ (n : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 1)) hN_pos.le
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (((n - 1 : ℕ) : ℝ) / (N : ℝ))) (b := (n : ℝ) / (N : ℝ)) (C := B)
      (f := fun u : ℝ ↦ polyExp (n : ℝ) β - polyExp ((N : ℝ) * u) β) fun u hu ↦ by
        rw [Set.uIoc_of_le hab] at hu
        have hlo : ((n - 1 : ℕ) : ℝ) ≤ (N : ℝ) * u := by
          have := (div_le_iff₀ hN_pos).mp hu.1.le; linarith
        have hhi : (N : ℝ) * u ≤ (n : ℝ) := by
          have := (le_div_iff₀ hN_pos).mp hu.2; linarith
        have hdiff : (n : ℝ) - (N : ℝ) * u ≤ 1 := by
          rw [Nat.cast_sub hn1, Nat.cast_one] at hlo; linarith
        calc
          ‖polyExp (n : ℝ) β - polyExp ((N : ℝ) * u) β‖
            ≤ 2 * Real.pi * ((n : ℝ) - (N : ℝ) * u) *
                ∑ j : Fin d, ((j.1 + 1 : ℕ) : ℝ) * (N : ℝ) ^ j.1 * |β j| :=
              norm_polyExp_sub_le (M := (N : ℝ)) (le_trans (Nat.cast_nonneg _) hlo) hhi
                (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2) β
          _ ≤ 2 * Real.pi * 1 * (((d : ℝ) / (N : ℝ)) *
                ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdiff (by positivity))
                (sum_deg_mul_pow_le hN_pos β)
                (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          _ = B := by dsimp only [B]; ring
    have hlen : |(n : ℝ) / (N : ℝ) - ((n - 1 : ℕ) : ℝ) / (N : ℝ)| = (N : ℝ)⁻¹ := by
      rw [Nat.cast_sub hn1, Nat.cast_one,
        show (n : ℝ) / (N : ℝ) - ((n : ℝ) - 1) / (N : ℝ) = (N : ℝ)⁻¹ by
          field_simp [hN_pos.ne']; ring,
        abs_of_pos (inv_pos.mpr hN_pos)]
    rwa [hlen] at hbd
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, B * (N : ℝ)⁻¹ := Finset.sum_le_sum hcell
    _ = (N : ℝ) * (B * (N : ℝ)⁻¹) := by simp
    _ = B := by field_simp [hN_pos.ne']

private lemma abel_sum_identity (N : ℕ) (Δ : ℕ → ℂ) (φ : ℕ → ℂ) (hΔ0 : Δ 0 = 0) :
    ∑ n ∈ Finset.Icc 1 N, (Δ n - Δ (n - 1)) * φ n =
      Δ N * φ N + ∑ n ∈ Finset.Icc 1 (N - 1), Δ n * (φ n - φ (n + 1)) := by
  induction N with
  | zero => simp [hΔ0]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hΔ0]
    · have hIcc1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc1, Finset.sum_insert (by simp), ih, show k + 1 - 1 = k by omega, hIcc2,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      ring

private lemma norm_abel_weighted_sum_le {d N : ℕ} (hN : 1 ≤ N) (w : ℕ → ℝ) (α E : ℝ)
    (hE : 0 ≤ E) (hΔ : ∀ M ∈ Finset.Icc 1 N, |(∑ n ∈ Finset.Icc 1 M, w n) - α * (M : ℝ)| ≤ E)
    (β : Fin d → ℝ) :
    ‖((N : ℂ)⁻¹) * (∑ n ∈ Finset.Icc 1 N, (w n : ℂ) * polyExp (n : ℝ) β) -
        (α : ℂ) * (((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, polyExp (n : ℝ) β)‖ ≤
      (E / (N : ℝ)) * (1 + 2 * Real.pi * (d : ℝ) * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let Sβ : ℝ := ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|
  have hSβ_nn : 0 ≤ Sβ := Finset.sum_nonneg fun _ _ ↦ by positivity
  let Δ : ℕ → ℝ := fun M ↦ (∑ n ∈ Finset.Icc 1 M, w n) - α * (M : ℝ)
  have hΔ0 : Δ 0 = 0 := by simp [Δ]
  have hstep : ∀ n ∈ Finset.Icc 1 N, (w n : ℂ) - (α : ℂ) = ((Δ n : ℂ) - (Δ (n - 1) : ℂ)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
    have hreal : w n - α = Δ n - Δ (n - 1) := by
      dsimp only [Δ]; rw [hIcc, Finset.sum_insert hnot, Nat.cast_sub hn1, Nat.cast_one]; ring
    exact_mod_cast hreal
  have hrew : ((N : ℂ)⁻¹) * (∑ n ∈ Finset.Icc 1 N, (w n : ℂ) * polyExp (n : ℝ) β) -
      (α : ℂ) * (((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, polyExp (n : ℝ) β) =
      ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, ((Δ n : ℂ) - (Δ (n - 1) : ℂ)) * polyExp (n : ℝ) β := by
    have hα : (α : ℂ) * (((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, polyExp (n : ℝ) β) =
        ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, (α : ℂ) * polyExp (n : ℝ) β := by
      rw [← mul_assoc, mul_comm (α : ℂ), mul_assoc, Finset.mul_sum]
    rw [hα, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun n hn ↦ by rw [← sub_mul, hstep n hn]
  rw [hrew, abel_sum_identity N (fun M ↦ (Δ M : ℂ)) (fun n ↦ polyExp (n : ℝ) β) (by simp [hΔ0]),
    norm_mul, norm_inv, Complex.norm_natCast]
  have hT1 : ‖(Δ N : ℂ) * polyExp (N : ℝ) β‖ ≤ E := by
    rw [norm_mul, norm_polyExp, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hΔ N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)
  let stepBd : ℝ := (2 * Real.pi * (d : ℝ) / (N : ℝ)) * Sβ
  have hT2 : ‖∑ n ∈ Finset.Icc 1 (N - 1),
        (Δ n : ℂ) * (polyExp (n : ℝ) β - polyExp ((n + 1 : ℕ) : ℝ) β)‖ ≤
      E * (2 * Real.pi * (d : ℝ) * Sβ) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ n ∈ Finset.Icc 1 (N - 1),
        ‖(Δ n : ℂ) * (polyExp (n : ℝ) β - polyExp ((n + 1 : ℕ) : ℝ) β)‖ ≤ E * stepBd := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN1 : n ≤ N - 1 := (Finset.mem_Icc.mp hn).2
      have hΔn : ‖(Δ n : ℂ)‖ ≤ E := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hΔ n (Finset.mem_Icc.mpr ⟨hn1, by omega⟩)
      have hdiff : ‖polyExp (n : ℝ) β - polyExp ((n + 1 : ℕ) : ℝ) β‖ ≤ stepBd := by
        rw [norm_sub_rev]
        have h1 := norm_polyExp_sub_le (s := (n : ℝ)) (t := ((n + 1 : ℕ) : ℝ)) (M := (N : ℝ))
          (Nat.cast_nonneg n) (by push_cast; linarith) (Nat.cast_le.mpr (by omega)) β
        rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, mul_one] at h1
        exact h1.trans (by
          calc
            2 * Real.pi * ∑ j : Fin d, ((j.1 + 1 : ℕ) : ℝ) * (N : ℝ) ^ j.1 * |β j|
              ≤ 2 * Real.pi * (((d : ℝ) / (N : ℝ)) * Sβ) :=
                mul_le_mul_of_nonneg_left (sum_deg_mul_pow_le hN_pos β) (by positivity)
            _ = stepBd := by dsimp only [stepBd]; ring)
      rw [norm_mul]
      exact mul_le_mul hΔn hdiff (norm_nonneg _) hE
    calc
      _ ≤ ∑ _n ∈ Finset.Icc 1 (N - 1), E * stepBd := Finset.sum_le_sum hterm
      _ = ((N - 1 : ℕ) : ℝ) * (E * stepBd) := by simp
      _ ≤ (N : ℝ) * (E * stepBd) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N 1)) (by positivity)
      _ = E * (2 * Real.pi * (d : ℝ) * Sβ) := by dsimp only [stepBd]; field_simp [hN_pos.ne']
  have hnorm_sum : ‖(Δ N : ℂ) * polyExp (N : ℝ) β + ∑ n ∈ Finset.Icc 1 (N - 1),
        (Δ n : ℂ) * (polyExp (n : ℝ) β - polyExp ((n + 1 : ℕ) : ℝ) β)‖ ≤
      E * (1 + 2 * Real.pi * (d : ℝ) * Sβ) := by
    calc
      _ ≤ ‖(Δ N : ℂ) * polyExp (N : ℝ) β‖ +
            ‖∑ n ∈ Finset.Icc 1 (N - 1),
              (Δ n : ℂ) * (polyExp (n : ℝ) β - polyExp ((n + 1 : ℕ) : ℝ) β)‖ := norm_add_le _ _
      _ ≤ E + E * (2 * Real.pi * (d : ℝ) * Sβ) := add_le_add hT1 hT2
      _ = E * (1 + 2 * Real.pi * (d : ℝ) * Sβ) := by ring
  calc
    (N : ℝ)⁻¹ * ‖_‖ ≤ (N : ℝ)⁻¹ * (E * (1 + 2 * Real.pi * (d : ℝ) * Sβ)) :=
      mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
    _ = (E / (N : ℝ)) * (1 + 2 * Real.pi * (d : ℝ) * Sβ) := by ring

private lemma polyExp_factor_residue {d n r q : ℕ} (hq : 1 ≤ q) (hmod : n % q = r)
    (a : Fin d → ℤ) (ξ : Fin d → ℝ) :
    polyExp (n : ℝ) ξ =
      polyExp (r : ℝ) (fun j ↦ (a j : ℝ) / (q : ℝ)) *
        polyExp (n : ℝ) (fun j ↦ ξ j - (a j : ℝ) / (q : ℝ)) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [polyExp]
  rw [← Complex.exp_add]
  have hq_dvd : ∀ j : Fin d, (q : ℤ) ∣ (n : ℤ) ^ (j.1 + 1) - (r : ℤ) ^ (j.1 + 1) := fun j ↦ by
    have hmod_z : (n : ZMod q) = (r : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff' n r q).mpr
        (by rw [hmod, Nat.mod_eq_of_lt (hmod ▸ Nat.mod_lt n (by omega))])
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [hmod_z, sub_self]
  choose k hk using hq_dvd
  have hsum_real : (∑ j : Fin d, ((n : ℝ) ^ (j.1 + 1)) * ξ j) =
      (∑ j : Fin d, ((r : ℝ) ^ (j.1 + 1)) * ((a j : ℝ) / (q : ℝ))) +
      (∑ j : Fin d, ((n : ℝ) ^ (j.1 + 1)) * (ξ j - (a j : ℝ) / (q : ℝ))) +
      ((∑ j : Fin d, k j * a j : ℤ) : ℝ) := by
    push_cast
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hkj : (n : ℝ) ^ (j.1 + 1) - (r : ℝ) ^ (j.1 + 1) = (q : ℝ) * (k j : ℝ) := by
      exact_mod_cast hk j
    field_simp [hq_ne]
    linear_combination (a j : ℝ) * hkj
  rw [hsum_real]
  have harg : 2 * Real.pi * Complex.I *
      ((((∑ j : Fin d, ((r : ℝ) ^ (j.1 + 1)) * ((a j : ℝ) / (q : ℝ))) +
        (∑ j : Fin d, ((n : ℝ) ^ (j.1 + 1)) * (ξ j - (a j : ℝ) / (q : ℝ))) +
        ((∑ j : Fin d, k j * a j : ℤ) : ℝ)) : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I *
        ((∑ j : Fin d, ((r : ℝ) ^ (j.1 + 1)) * ((a j : ℝ) / (q : ℝ)) : ℝ) : ℂ) +
       2 * Real.pi * Complex.I *
        ((∑ j : Fin d, ((n : ℝ) ^ (j.1 + 1)) * (ξ j - (a j : ℝ) / (q : ℝ)) : ℝ) : ℂ)) +
      ((∑ j : Fin d, k j * a j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### 5. Major-Arc Approximation for `polyMult` -/

private lemma card_Icc_mod_sub_div_le_one {q r : ℕ} (hq : 1 ≤ q) (hr : r < q) (M : ℕ) :
    |((∑ n ∈ Finset.Icc 1 M, (if n % q = r then (1 : ℝ) else 0)) - (q : ℝ)⁻¹ * (M : ℝ))| ≤ 1 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let S := (Finset.Icc 1 M).filter (fun n ↦ n % q = r)
  have hsum_card : (∑ n ∈ Finset.Icc 1 M, (if n % q = r then (1 : ℝ) else 0)) = (S.card : ℝ) := by
    simp [S]
  have hcard_lo : M / q ≤ S.card := by
    let f : ℕ → ℕ := fun k ↦ if r = 0 then (k + 1) * q else k * q + r
    have hmap : Finset.image f (Finset.range (M / q)) ⊆ S := by
      intro n hn
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
      have hk_lt : k < M / q := Finset.mem_range.mp hk
      have hkq : (k + 1) * q ≤ M :=
        (Nat.mul_le_mul_right q hk_lt).trans (Nat.div_mul_le_self M q)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · dsimp only [f]; split_ifs with hr0 <;> [nlinarith; omega]
      · dsimp only [f]; split_ifs with hr0 <;> [exact hkq; nlinarith]
      · dsimp only [f]; split_ifs with hr0
        · rw [hr0, Nat.mul_mod_left]
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
    have hinj : Set.InjOn f (Finset.range (M / q) : Set ℕ) := by
      intro k₁ _ k₂ _ heq
      dsimp only [f] at heq; split_ifs at heq
      · exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right hq heq)
      · exact Nat.eq_of_mul_eq_mul_right hq (by omega)
    calc
      M / q = (Finset.range (M / q)).card := (Finset.card_range _).symm
      _ = (Finset.image f (Finset.range (M / q))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ S.card := Finset.card_le_card hmap
  have hcard_hi : S.card ≤ M / q + 1 := by
    have hmap : ∀ n ∈ S, n / q ∈ Finset.range (M / q + 1) := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp
        (Finset.mem_filter.mp hn).1).2))
    have hinj : Set.InjOn (fun n ↦ n / q) (S : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have hm₁ : n₁ % q = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).2
      have hm₂ : n₂ % q = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).2
      have h1 := Nat.div_add_mod n₁ q; have h2 := Nat.div_add_mod n₂ q
      dsimp only at heq; rw [heq, hm₁, ← hm₂] at h1; linarith
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn (fun n ↦ n / q) hmap hinj
  have hlo_r : ((M / q : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard_lo
  have hhi_r : (S.card : ℝ) ≤ ((M / q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_hi
  have hdiv_lo : ((M / q : ℕ) : ℝ) ≤ (q : ℝ)⁻¹ * (M : ℝ) := by
    rw [inv_mul_eq_div, le_div_iff₀ hq_pos]; exact_mod_cast Nat.div_mul_le_self M q
  have hdiv_hi : (q : ℝ)⁻¹ * (M : ℝ) ≤ ((M / q : ℕ) : ℝ) + 1 := by
    rw [inv_mul_eq_div, div_le_iff₀ hq_pos]
    have hlt : M < (M / q + 1) * q := by
      have := Nat.div_add_mod M q; have := Nat.mod_lt M hq; nlinarith
    have : (M : ℝ) < (((M / q + 1) * q : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at this; linarith
  rw [hsum_card, abs_le]; constructor <;> linarith

private lemma norm_gaussSum_le_one {R : Finset ℕ} {m : ℕ} (hm : 1 ≤ m) (hcard : R.card = m)
    {eG : ℕ → ℂ} (heG : ∀ r ∈ R, ‖eG r‖ = 1) :
    ‖((m : ℂ)⁻¹) * ∑ r ∈ R, eG r‖ ≤ 1 := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  calc
    (m : ℝ)⁻¹ * ‖∑ r ∈ R, eG r‖ ≤ (m : ℝ)⁻¹ * ∑ r ∈ R, ‖eG r‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = (m : ℝ)⁻¹ * (m : ℝ) := by rw [Finset.sum_congr rfl heG]; simp [hcard]
    _ = 1 := inv_mul_cancel₀ hm_pos.ne'

private lemma norm_residue_sum_approx {d N q m : ℕ} (hN : 1 ≤ N) (R : Finset ℕ) (w : ℕ → ℝ)
    (E : ℝ) (hE : 0 ≤ E) (eG : ℕ → ℂ) (heG : ∀ r ∈ R, ‖eG r‖ = 1) (β : Fin d → ℝ)
    (hΔ : ∀ r ∈ R, ∀ M ∈ Finset.Icc 1 N,
      |(∑ n ∈ Finset.Icc 1 M, (if n % q = r then w n else 0)) - (m : ℝ)⁻¹ * (M : ℝ)| ≤ E) :
    ‖(∑ r ∈ R, eG r * (((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
          ((if n % q = r then w n else 0 : ℝ) : ℂ) * polyExp (n : ℝ) β)) -
        (((m : ℂ)⁻¹) * ∑ r ∈ R, eG r) *
          (((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, polyExp (n : ℝ) β)‖ ≤
      ((R.card : ℝ) * (E / (N : ℝ))) *
        (1 + 2 * Real.pi * (d : ℝ) * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) := by
  let Rsum : ℂ := ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, polyExp (n : ℝ) β
  have hGsum : (((m : ℂ)⁻¹) * ∑ r ∈ R, eG r) * Rsum =
      ∑ r ∈ R, eG r * ((((m : ℝ)⁻¹ : ℝ) : ℂ) * Rsum) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]; ring
  rw [hGsum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ r ∈ R,
      ‖eG r * (((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
          ((if n % q = r then w n else 0 : ℝ) : ℂ) * polyExp (n : ℝ) β) -
        eG r * ((((m : ℝ)⁻¹ : ℝ) : ℂ) * Rsum)‖ ≤
      (E / (N : ℝ)) *
        (1 + 2 * Real.pi * (d : ℝ) * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) := fun r hr ↦ by
    rw [← mul_sub, norm_mul, heG r hr, one_mul]
    exact norm_abel_weighted_sum_le hN (fun n ↦ if n % q = r then w n else 0) (m : ℝ)⁻¹ E hE
      (hΔ r hr) β
  calc
    _ ≤ ∑ _r ∈ R, (E / (N : ℝ)) *
          (1 + 2 * Real.pi * (d : ℝ) * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) :=
        Finset.sum_le_sum hterm
    _ = ((R.card : ℝ) * (E / (N : ℝ))) *
          (1 + 2 * Real.pi * (d : ℝ) * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) := by simp; ring

/-- **Major-arc approximation for `polyMult`.** -/
theorem exists_polyMult_majorArc_approx (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N q : ℕ) (a : Fin d → ℤ) (ξ : Fin d → ℝ),
      1 ≤ N → 1 ≤ q →
      ‖polyMult d N ξ -
          polyGaussSum d q a * contPolyMult d (N : ℝ) (fun j ↦ ξ j - (a j : ℝ) / q)‖ ≤
        C * ((q : ℝ) / N) * (1 + ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |ξ j - (a j : ℝ) / q|) := by
  refine ⟨1 + 4 * Real.pi * (d : ℝ), by positivity, fun N q a ξ hN hq ↦ ?_⟩
  let β : Fin d → ℝ := fun j ↦ ξ j - (a j : ℝ) / (q : ℝ)
  let Sβ : ℝ := ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|
  have hSβ_nn : 0 ≤ Sβ := Finset.sum_nonneg fun _ _ ↦ by positivity
  let eG : ℕ → ℂ := fun r ↦ polyExp (r : ℝ) (fun j ↦ (a j : ℝ) / (q : ℝ))
  let Rsum : ℂ := ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, polyExp (n : ℝ) β
  have hpart : polyMult d N ξ = ∑ r ∈ Finset.range q,
      eG r * (((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        ((if n % q = r then (1 : ℝ) else 0 : ℝ) : ℂ) * polyExp (n : ℝ) β) := by
    rw [polyMult_apply]
    have hsplit : ∑ n ∈ Finset.Icc 1 N, polyExp (n : ℝ) ξ =
        ∑ r ∈ Finset.range q, eG r * ∑ n ∈ Finset.Icc 1 N,
          ((if n % q = r then (1 : ℝ) else 0 : ℝ) : ℂ) * polyExp (n : ℝ) β := by
      have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 N) (t := Finset.range q)
        (g := fun n ↦ n % q) (f := fun n ↦ polyExp (n : ℝ) ξ)
        (fun n _ ↦ Finset.mem_range.mpr (Nat.mod_lt n hq))).symm
      rw [hfib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hmod : n % q = r
      · simp only [hmod, ↓reduceIte, Complex.ofReal_one, one_mul]
        exact polyExp_factor_residue hq hmod a ξ
      · simp [hmod]
    simpa [polyExp, Finset.mul_sum, mul_left_comm] using congrArg (((N : ℂ)⁻¹) * ·) hsplit
  have hmain1 : ‖polyMult d N ξ - polyGaussSum d q a * Rsum‖ ≤
      ((q : ℝ) / (N : ℝ)) * (1 + 2 * Real.pi * (d : ℝ) * Sβ) := by
    rw [hpart, polyGaussSum_apply]
    simpa [eG, polyExp, Rsum, Sβ, div_eq_mul_inv] using
      norm_residue_sum_approx (d := d) (q := q) (m := q) hN (Finset.range q) (fun _ ↦ 1) 1
        zero_le_one eG (fun _ _ ↦ norm_polyExp _ _) β
        (fun r hr M _ ↦ card_Icc_mod_sub_div_le_one hq (Finset.mem_range.mp hr) M)
  have hG_le1 : ‖polyGaussSum d q a‖ ≤ 1 := by
    simpa [polyGaussSum_apply, eG, polyExp] using
      norm_gaussSum_le_one hq (Finset.card_range q) (eG := eG) (fun _ _ ↦ norm_polyExp _ _)
  have hpid : 0 ≤ 2 * Real.pi * (d : ℝ) := by positivity
  have hmain2 : ‖polyGaussSum d q a * Rsum - polyGaussSum d q a * contPolyMult d (N : ℝ) β‖ ≤
      (2 * Real.pi * (d : ℝ) * ((q : ℝ) / (N : ℝ))) * Sβ := by
    rw [← mul_sub, norm_mul]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    calc
      ‖polyGaussSum d q a‖ * ‖Rsum - contPolyMult d (N : ℝ) β‖
        ≤ 1 * ((2 * Real.pi * (d : ℝ) / (N : ℝ)) * Sβ) :=
          mul_le_mul hG_le1 (norm_riemannSum_sub_contPolyMult_le hN β) (norm_nonneg _) zero_le_one
      _ ≤ (2 * Real.pi * (d : ℝ) * ((q : ℝ) / (N : ℝ))) * Sβ := by
          rw [one_mul, mul_div_assoc']
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_mul_of_one_le_right hpid hq1) (Nat.cast_nonneg N))
            hSβ_nn
  have htri : ‖polyMult d N ξ - polyGaussSum d q a * contPolyMult d (N : ℝ) β‖ ≤
      ‖polyMult d N ξ - polyGaussSum d q a * Rsum‖ +
        ‖polyGaussSum d q a * Rsum - polyGaussSum d q a * contPolyMult d (N : ℝ) β‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (polyMult d N ξ - polyGaussSum d q a * Rsum)
      (polyGaussSum d q a * Rsum - polyGaussSum d q a * contPolyMult d (N : ℝ) β)
  have hqN : 0 ≤ (q : ℝ) / (N : ℝ) := by positivity
  calc
    ‖polyMult d N ξ - polyGaussSum d q a * contPolyMult d (N : ℝ) β‖
      ≤ ((q : ℝ) / (N : ℝ)) * (1 + 2 * Real.pi * (d : ℝ) * Sβ) +
          (2 * Real.pi * (d : ℝ) * ((q : ℝ) / (N : ℝ))) * Sβ :=
        htri.trans (add_le_add hmain1 hmain2)
    _ ≤ (1 + 4 * Real.pi * (d : ℝ)) * ((q : ℝ) / (N : ℝ)) * (1 + Sβ) := by
        have : (1 + 4 * Real.pi * (d : ℝ)) * ((q : ℝ) / (N : ℝ)) * (1 + Sβ) -
            (((q : ℝ) / (N : ℝ)) * (1 + 2 * Real.pi * (d : ℝ) * Sβ) +
              (2 * Real.pi * (d : ℝ) * ((q : ℝ) / (N : ℝ))) * Sβ) =
            ((q : ℝ) / (N : ℝ)) * (4 * Real.pi * (d : ℝ) + Sβ) := by ring
        nlinarith

/-! ### 6. Major-Arc Approximation for `vonMangoldtMult` and PNT Bridge -/

private lemma sum_Icc_vonMangoldt_not_coprime_le_two_mul_q (N q : ℕ) (hq : 1 ≤ q) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n) ≤ 2 * (q : ℝ) * Real.log N := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [Finset.Icc_eq_empty_of_lt]
  have hsub : (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q ∧ vonMangoldt n ≠ 0) ⊆
      q.primeFactors.biUnion (fun p ↦ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n)) := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hnI, hncop, hΛ⟩
    rw [vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
    obtain ⟨p, k, hp_pr, hk_pos, rfl⟩ := hΛ
    have hp_dvd : p ∣ q := by
      by_contra h; exact hncop ((hp_pr.coprime_iff_not_dvd.mpr h).pow_left k)
    exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩,
      Finset.mem_filter.mpr ⟨hnI, dvd_pow_self p hk_pos.ne'⟩⟩
  have heq : (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), vonMangoldt n) =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q ∧ vonMangoldt n ≠ 0),
        vonMangoldt n := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ ↦ by by_cases hΛ : vonMangoldt n = 0 <;> simp [hΛ]
  have hbiUnion_le : ∀ (S : Finset ℕ),
      (∑ n ∈ S.biUnion (fun p ↦ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n)), vonMangoldt n) ≤
        ∑ p ∈ S, ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n), vonMangoldt n := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have h1 := Finset.sum_union_inter (s₁ := (Finset.Icc 1 N).filter (fun n ↦ a ∣ n))
        (s₂ := s.biUnion (fun p ↦ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n))) (f := vonMangoldt)
      have h2 : 0 ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ a ∣ n) ∩
          s.biUnion (fun p ↦ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n)), vonMangoldt n :=
        Finset.sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
      linarith
  have hcard_le : (q.primeFactors.card : ℝ) ≤ 2 * (q : ℝ) := by
    have : (q.primeFactors.card : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Finset.card_le_card fun p hp ↦ Finset.mem_Icc.mpr
        ⟨(Nat.prime_of_mem_primeFactors hp).pos,
          Nat.le_of_dvd hq (Nat.dvd_of_mem_primeFactors hp)⟩).trans (by simp)
    linarith
  rw [heq]
  calc
    _ ≤ ∑ n ∈ q.primeFactors.biUnion (fun p ↦ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n)),
          vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ vonMangoldt_nonneg
    _ ≤ ∑ p ∈ q.primeFactors, ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n), vonMangoldt n :=
        hbiUnion_le q.primeFactors
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log N := Finset.sum_le_sum fun p hp ↦
        Chebyshev.sum_Icc_vonMangoldt_dvd_prime_le_log (Nat.prime_of_mem_primeFactors hp) N
    _ = (q.primeFactors.card : ℝ) * Real.log N := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (q : ℝ) * Real.log N := mul_le_mul_of_nonneg_right hcard_le (Real.log_natCast_nonneg N)

private lemma exists_siegel_walfisz_uniform_partial_sum (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N q r M : ℕ), 3 ≤ N → 1 ≤ q → (q : ℝ) ≤ (Real.log N) ^ A →
      Nat.Coprime r q → M ∈ Finset.Icc 1 N →
      |(∑ n ∈ (Finset.Icc 1 M).filter (fun n ↦ n % q = r % q),
            ArithmeticFunction.vonMangoldt n) - (M : ℝ) / q.totient| ≤
        C * (N : ℝ) / (Real.log N) ^ A := by
  obtain ⟨C_sw, hC_sw_pos, hSW⟩ :=
    PolynomialSiegelWalfisz.exists_siegel_walfisz_prime_ap (A + 1) (by linarith)
  let k : ℕ := Nat.ceil (A + 1)
  let K₁ : ℝ := 2 * (2 : ℝ) ^ k * (k.factorial : ℝ)
  let L₀ : ℝ := (2 : ℝ) ^ (A + 1) + 4
  let C_small : ℝ := 2 * L₀ ^ (A + 1)
  let C_big : ℝ := C_sw * (2 : ℝ) ^ (A + 1)
  refine ⟨max (max K₁ C_small) C_big, by positivity, fun N q r M hN hq hq_le hcop hM ↦ ?_⟩
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have : Real.exp 1 < (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
  have hlogN_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans hlogN_gt1
  have hrpow_add : Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ A = (Real.log (N : ℝ)) ^ (A + 1) := by
    rw [Real.rpow_add hlogN_pos, Real.rpow_one, mul_comm]
  have hM1 : 1 ≤ M := (Finset.mem_Icc.mp hM).1
  have hMN : M ≤ N := (Finset.mem_Icc.mp hM).2
  have htot1 : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq)
  have htriv : |(∑ n ∈ (Finset.Icc 1 M).filter (fun n ↦ n % q = r % q), vonMangoldt n) -
      (M : ℝ) / q.totient| ≤ 2 * (M : ℝ) * Real.log (N : ℝ) := by
    have hS_nn : 0 ≤ ∑ n ∈ (Finset.Icc 1 M).filter (fun n ↦ n % q = r % q), vonMangoldt n :=
      Finset.sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
    have hS_le : ∑ n ∈ (Finset.Icc 1 M).filter (fun n ↦ n % q = r % q), vonMangoldt n ≤
        (M : ℝ) * Real.log (N : ℝ) := by
      calc
        _ ≤ ∑ n ∈ Finset.Icc 1 M, vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ vonMangoldt_nonneg
        _ ≤ ∑ _n ∈ Finset.Icc 1 M, Real.log (N : ℝ) :=
            Finset.sum_le_sum fun n hn ↦ vonMangoldt_le_log.trans (Real.log_le_log
              (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1)
              (Nat.cast_le.mpr ((Finset.mem_Icc.mp hn).2.trans hMN)))
        _ = (M : ℝ) * Real.log (N : ℝ) := by simp
    have hdiv_le : (M : ℝ) / q.totient ≤ (M : ℝ) * Real.log (N : ℝ) :=
      (div_le_self (Nat.cast_nonneg M) htot1).trans
        (le_mul_of_one_le_right (Nat.cast_nonneg M) hlogN_gt1.le)
    rw [abs_le]
    constructor <;> linarith [div_nonneg (Nat.cast_nonneg M) (by linarith : (0 : ℝ) ≤ q.totient)]
  by_cases hM_small : (M : ℝ) ≤ Real.sqrt (N : ℝ)
  · have htr := htriv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM_small zero_le_two) hlogN_pos.le)
    have hpow_exp : (Real.log (N : ℝ)) ^ (A + 1) ≤
        ((2 : ℝ) ^ k * (k.factorial : ℝ)) * Real.sqrt (N : ℝ) := by
      have h1 : (Real.log (N : ℝ)) ^ (A + 1) ≤ (Real.log (N : ℝ)) ^ k := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hlogN_gt1.le (Nat.le_ceil (A + 1))
      have h2 := Real.pow_div_factorial_le_exp (Real.log (N : ℝ) / 2) (by positivity) k
      rw [div_pow, div_div, show Real.exp (Real.log (N : ℝ) / 2) = Real.sqrt (N : ℝ) by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN_pos, div_eq_mul_inv, one_div]] at h2
      exact h1.trans (by rwa [div_le_iff₀ (by positivity), mul_comm] at h2)
    have hkey : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
        K₁ * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogN_pos A), mul_assoc, hrpow_add]
      calc
        2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (A + 1)
          ≤ 2 * Real.sqrt (N : ℝ) * (((2 : ℝ) ^ k * (k.factorial : ℝ)) * Real.sqrt (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_exp (by positivity)
        _ = K₁ * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by dsimp only [K₁]; ring
        _ = K₁ * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
    exact htr.trans (hkey.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_left K₁ C_small).trans (le_max_left _ _)) hN_pos.le)
      (Real.rpow_pos_of_pos hlogN_pos A).le))
  · push Not at hM_small
    by_cases hN_small : Real.log (N : ℝ) ≤ L₀
    · have h1 : 2 * (M : ℝ) * Real.log (N : ℝ) ≤ C_small * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogN_pos A), mul_assoc, hrpow_add]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hMN) zero_le_two)
          (Real.rpow_le_rpow hlogN_pos.le hN_small (by linarith))
          (by positivity) (by positivity)).trans_eq (by dsimp only [C_small]; ring)
      exact htriv.trans (h1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_right K₁ C_small).trans (le_max_left _ _)) hN_pos.le)
        (Real.rpow_pos_of_pos hlogN_pos A).le))
    · push Not at hN_small
      have hlogM_gt : Real.log (N : ℝ) / 2 < Real.log (M : ℝ) := by
        have h1 := Real.log_lt_log (Real.sqrt_pos.mpr hN_pos) hM_small
        rwa [Real.log_sqrt hN_pos.le] at h1
      have h2A_lt : (2 : ℝ) ^ A < Real.log (M : ℝ) := by
        have h2pow : (2 : ℝ) ^ (A + 1) / 2 = (2 : ℝ) ^ A := by
          rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
        have : L₀ / 2 < Real.log (M : ℝ) := by linarith
        dsimp only [L₀] at this; linarith
      have hlogM_gt2 : 2 < Real.log (M : ℝ) := by
        have h2pos : 0 < (2 : ℝ) ^ (A + 1) := by positivity
        dsimp only [L₀] at hN_small; linarith
      have hM3 : 3 ≤ M := by
        have h3 : (3 : ℝ) < Real.exp 2 := by
          have he := Real.exp_one_gt_d9
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        exact Nat.le_of_lt (Nat.cast_lt.mp (h3.trans ((Real.exp_lt_exp.mpr hlogM_gt2).trans_eq
          (Real.exp_log (Nat.cast_pos.mpr hM1)))))
      have hq_le_M : (q : ℝ) ≤ (Real.log (M : ℝ)) ^ (A + 1) := by
        calc
          (q : ℝ) ≤ (Real.log (N : ℝ)) ^ A := hq_le
          _ ≤ (2 * Real.log (M : ℝ)) ^ A :=
              Real.rpow_le_rpow hlogN_pos.le (by linarith) hA.le
          _ = (2 : ℝ) ^ A * (Real.log (M : ℝ)) ^ A := Real.mul_rpow zero_le_two (by linarith)
          _ ≤ Real.log (M : ℝ) * (Real.log (M : ℝ)) ^ A :=
              mul_le_mul_of_nonneg_right h2A_lt.le (by positivity)
          _ = (Real.log (M : ℝ)) ^ (A + 1) := by
              rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
      have hstep : C_sw * (M : ℝ) / (Real.log (M : ℝ)) ^ (A + 1) ≤
          C_big * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
        calc
          C_sw * (M : ℝ) / (Real.log (M : ℝ)) ^ (A + 1)
            ≤ C_sw * (N : ℝ) / (Real.log (N : ℝ) / 2) ^ (A + 1) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left (by exact_mod_cast hMN) hC_sw_pos.le)
                (Real.rpow_pos_of_pos (by positivity) _)
                (Real.rpow_le_rpow (by positivity) hlogM_gt.le (by linarith))
          _ = C_big * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1) := by
              rw [Real.div_rpow hlogN_pos.le zero_le_two, div_div_eq_mul_div]
              dsimp only [C_big]; ring
          _ ≤ C_big * (N : ℝ) / (Real.log (N : ℝ)) ^ A :=
              div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogN_pos A)
                (Real.rpow_le_rpow_of_exponent_le hlogN_gt1.le (by linarith))
      exact (hSW M q r hM3 hq hq_le_M hcop).trans (hstep.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hN_pos.le)
        (Real.rpow_pos_of_pos hlogN_pos A).le))

/-- **Major-arc approximation for `vonMangoldtMult` via Siegel–Walfisz.** -/
theorem exists_vonMangoldtMult_majorArc_approx (d : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N q : ℕ) (a : Fin d → ℤ) (ξ : Fin d → ℝ),
      3 ≤ N → 1 ≤ q → (q : ℝ) ≤ (Real.log N) ^ A →
      ‖vonMangoldtMult d N ξ -
          primeGaussSum d q a * contPolyMult d (N : ℝ) (fun j ↦ ξ j - (a j : ℝ) / q)‖ ≤
        C * ((q : ℝ) / (Real.log N) ^ A + (q : ℝ) * Real.log N / N) *
          (1 + ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |ξ j - (a j : ℝ) / q|) := by
  obtain ⟨C₁, hC₁_pos, hSW⟩ := exists_siegel_walfisz_uniform_partial_sum A hA
  refine ⟨C₁ + 2 + 2 * Real.pi * (d : ℝ) * (C₁ + 1), by positivity,
    fun N q a ξ hN hq hq_le ↦ ?_⟩
  let β : Fin d → ℝ := fun j ↦ ξ j - (a j : ℝ) / (q : ℝ)
  let Sβ : ℝ := ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|
  have hSβ_nn : 0 ≤ Sβ := Finset.sum_nonneg fun _ _ ↦ by positivity
  let eG : ℕ → ℂ := fun r ↦ polyExp (r : ℝ) (fun j ↦ (a j : ℝ) / (q : ℝ))
  let Rsum : ℂ := ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, polyExp (n : ℝ) β
  let copRes : Finset ℕ := (Finset.range q).filter (fun r ↦ Nat.Coprime r q)
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have : Real.exp 1 ≤ (N : ℝ) := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hcop_card : copRes.card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Nat.coprime_comm)
  have hcop_le_q : (copRes.card : ℝ) ≤ (q : ℝ) := by
    rw [hcop_card]; exact_mod_cast Nat.totient_le q
  have hcop_mod : ∀ n : ℕ, Nat.Coprime (n % q) q ↔ Nat.Coprime n q := fun n ↦ by
    rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
  have hsplit_cop : vonMangoldtMult d N ξ =
      ((N : ℂ)⁻¹) * (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q),
        (vonMangoldt n : ℂ) * polyExp (n : ℝ) ξ) +
      ∑ r ∈ copRes, eG r * (((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        ((if n % q = r then vonMangoldt n else 0 : ℝ) : ℂ) * polyExp (n : ℝ) β) := by
    rw [vonMangoldtMult_apply]
    have hpart_cop : ∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℂ) * polyExp (n : ℝ) ξ =
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q),
          (vonMangoldt n : ℂ) * polyExp (n : ℝ) ξ) +
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ Nat.Coprime n q),
          (vonMangoldt n : ℂ) * polyExp (n : ℝ) ξ := by
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
        (fun n ↦ Nat.Coprime n q) _).symm
    have hfib_cop : ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ Nat.Coprime n q),
          (vonMangoldt n : ℂ) * polyExp (n : ℝ) ξ =
        ∑ r ∈ copRes, eG r * ∑ n ∈ Finset.Icc 1 N,
          ((if n % q = r then vonMangoldt n else 0 : ℝ) : ℂ) * polyExp (n : ℝ) β := by
      have hmaps : ∀ n ∈ (Finset.Icc 1 N).filter (fun n ↦ Nat.Coprime n q), n % q ∈ copRes :=
        fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hq),
          (hcop_mod n).mpr (Finset.mem_filter.mp hn).2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hcop_r : Nat.Coprime r q := (Finset.mem_filter.mp hr).2
      rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs with hcop_n hmod hmod2
      · rw [polyExp_factor_residue hq hmod a ξ]; dsimp only [eG, β]; ring
      · simp
      · exact absurd ((hcop_mod n).mp (hmod2.symm ▸ hcop_r)) hcop_n
      · simp
    simpa [polyExp, mul_add, Finset.mul_sum, mul_left_comm] using
      congrArg (((N : ℂ)⁻¹) * ·) (hpart_cop.trans (congrArg _ hfib_cop))
  have hnoncop_bd : ‖((N : ℂ)⁻¹) * (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q),
        (vonMangoldt n : ℂ) * polyExp (n : ℝ) ξ)‖ ≤ 2 * ((q : ℝ) * Real.log (N : ℝ) / (N : ℝ)) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le : ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q),
          (vonMangoldt n : ℂ) * polyExp (n : ℝ) ξ‖ ≤ 2 * (q : ℝ) * Real.log (N : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ = ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), vonMangoldt n :=
            Finset.sum_congr rfl fun n _ ↦ by
              rw [norm_mul, norm_polyExp, mul_one, Complex.norm_real,
                Real.norm_of_nonneg vonMangoldt_nonneg]
        _ ≤ 2 * (q : ℝ) * Real.log (N : ℝ) := sum_Icc_vonMangoldt_not_coprime_le_two_mul_q N q hq
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
  have hcop_bd : ‖(∑ r ∈ copRes, eG r * (((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        ((if n % q = r then vonMangoldt n else 0 : ℝ) : ℂ) * polyExp (n : ℝ) β)) -
      primeGaussSum d q a * Rsum‖ ≤
      (C₁ * ((q : ℝ) / (Real.log (N : ℝ)) ^ A)) * (1 + 2 * Real.pi * (d : ℝ) * Sβ) := by
    have hbase := norm_residue_sum_approx (d := d) (q := q) (m := q.totient) hN1 copRes
      vonMangoldt (C₁ * (N : ℝ) / (Real.log (N : ℝ)) ^ A) (by positivity) eG
      (fun _ _ ↦ norm_polyExp _ _) β fun r hr M hM ↦ by
        have hr_lt : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        rw [show ∑ n ∈ Finset.Icc 1 M, (if n % q = r then vonMangoldt n else 0) =
            ∑ n ∈ (Finset.Icc 1 M).filter (fun n ↦ n % q = r % q), vonMangoldt n by
          rw [Nat.mod_eq_of_lt hr_lt, Finset.sum_filter], inv_mul_eq_div]
        exact hSW N q r M hN hq hq_le (Finset.mem_filter.mp hr).2 hM
    have hbase' : ‖(∑ r ∈ copRes, eG r * (((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
          ((if n % q = r then vonMangoldt n else 0 : ℝ) : ℂ) * polyExp (n : ℝ) β)) -
        primeGaussSum d q a * Rsum‖ ≤
        (copRes.card : ℝ) * (C₁ * (N : ℝ) / (Real.log (N : ℝ)) ^ A / (N : ℝ)) *
          (1 + 2 * Real.pi * (d : ℝ) * Sβ) := by
      rw [primeGaussSum_apply]; simpa [eG, polyExp, Rsum, Sβ] using hbase
    have hfac : (copRes.card : ℝ) * (C₁ * (N : ℝ) / (Real.log (N : ℝ)) ^ A / (N : ℝ)) ≤
        C₁ * ((q : ℝ) / (Real.log (N : ℝ)) ^ A) := by
      rw [show C₁ * (N : ℝ) / (Real.log (N : ℝ)) ^ A / (N : ℝ) = C₁ / (Real.log (N : ℝ)) ^ A by
        field_simp [hN_pos.ne']]
      exact (mul_le_mul_of_nonneg_right hcop_le_q (by positivity)).trans_eq (by ring)
    exact hbase'.trans (mul_le_mul_of_nonneg_right hfac (by positivity))
  have hG_le1 : ‖primeGaussSum d q a‖ ≤ 1 := by
    simpa [primeGaussSum_apply, eG, polyExp, copRes] using
      norm_gaussSum_le_one (Nat.totient_pos.mpr hq) hcop_card (eG := eG)
        (fun _ _ ↦ norm_polyExp _ _)
  have hriem_bd : ‖primeGaussSum d q a * Rsum - primeGaussSum d q a * contPolyMult d (N : ℝ) β‖ ≤
      (2 * Real.pi * (d : ℝ) * ((q : ℝ) * Real.log (N : ℝ) / (N : ℝ))) * Sβ := by
    rw [← mul_sub, norm_mul]
    have h1le : (1 : ℝ) ≤ (q : ℝ) * Real.log (N : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq) hlogN_ge1
    have hpid : 0 ≤ 2 * Real.pi * (d : ℝ) := by positivity
    calc
      ‖primeGaussSum d q a‖ * ‖Rsum - contPolyMult d (N : ℝ) β‖
        ≤ 1 * ((2 * Real.pi * (d : ℝ) / (N : ℝ)) * Sβ) :=
          mul_le_mul hG_le1 (norm_riemannSum_sub_contPolyMult_le hN1 β) (norm_nonneg _) zero_le_one
      _ ≤ (2 * Real.pi * (d : ℝ) * ((q : ℝ) * Real.log (N : ℝ) / (N : ℝ))) * Sβ := by
          rw [one_mul, mul_div_assoc']
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_mul_of_one_le_right hpid h1le) hN_pos.le) hSβ_nn
  let T1 : ℂ := ((N : ℂ)⁻¹) * ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q),
    (vonMangoldt n : ℂ) * polyExp (n : ℝ) ξ
  let T2 : ℂ := (∑ r ∈ copRes, eG r * (((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
    ((if n % q = r then vonMangoldt n else 0 : ℝ) : ℂ) * polyExp (n : ℝ) β)) -
    primeGaussSum d q a * Rsum
  let T3 : ℂ := primeGaussSum d q a * Rsum - primeGaussSum d q a * contPolyMult d (N : ℝ) β
  have htri : ‖vonMangoldtMult d N ξ - primeGaussSum d q a * contPolyMult d (N : ℝ) β‖ ≤
      ‖T1‖ + ‖T2‖ + ‖T3‖ := by
    rw [show vonMangoldtMult d N ξ - primeGaussSum d q a * contPolyMult d (N : ℝ) β =
        (T1 + T2) + T3 by rw [hsplit_cop]; dsimp only [T1, T2, T3]; ring]
    refine (norm_add_le _ _).trans ?_
    gcongr; exact norm_add_le _ _
  let E₁ : ℝ := (q : ℝ) / (Real.log (N : ℝ)) ^ A
  let E₂ : ℝ := (q : ℝ) * Real.log (N : ℝ) / (N : ℝ)
  have hE1_nn : 0 ≤ E₁ := by positivity
  have hE2_nn : 0 ≤ E₂ := by positivity
  have hpid : 0 ≤ 2 * Real.pi * (d : ℝ) := by positivity
  have hcomb : ‖vonMangoldtMult d N ξ - primeGaussSum d q a * contPolyMult d (N : ℝ) β‖ ≤
      2 * E₂ + C₁ * E₁ * (1 + 2 * Real.pi * (d : ℝ) * Sβ) + (2 * Real.pi * (d : ℝ) * E₂) * Sβ :=
    htri.trans (add_le_add (add_le_add hnoncop_bd hcop_bd) hriem_bd)
  refine hcomb.trans ?_
  change _ ≤ (C₁ + 2 + 2 * Real.pi * (d : ℝ) * (C₁ + 1)) * (E₁ + E₂) * (1 + Sβ)
  have hdiff : (C₁ + 2 + 2 * Real.pi * (d : ℝ) * (C₁ + 1)) * (E₁ + E₂) * (1 + Sβ) -
      (2 * E₂ + C₁ * E₁ * (1 + 2 * Real.pi * (d : ℝ) * Sβ) +
        (2 * Real.pi * (d : ℝ) * E₂) * Sβ) =
      (2 * E₁ + C₁ * E₂ + 2 * Real.pi * (d : ℝ) * (C₁ + 1) * (E₁ + E₂)) +
      (C₁ + 2) * (E₁ + E₂) * Sβ + (2 * Real.pi * (d : ℝ)) * (E₁ + C₁ * E₂) * Sβ := by ring
  nlinarith [mul_nonneg hpid (add_nonneg hE1_nn hE2_nn),
    mul_nonneg (add_nonneg hE1_nn hE2_nn) hSβ_nn,
    mul_nonneg hpid (mul_nonneg (add_nonneg hE1_nn (mul_nonneg hC₁_pos.le hE2_nn)) hSβ_nn)]

/-- PNT error bound `O(N / (log N)²)` for `∑_{n=1}^N Λ(n) - N` for all `N ≥ 2`. -/
theorem exists_vonMangoldt_sum_pnt_error :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |(∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) - (N : ℝ)| ≤
        C * (N : ℝ) / Real.log (N : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hPNT⟩ := PolynomialSiegelWalfisz.exists_pnt_psi_poly_error 2
  refine ⟨max C₁ 2, lt_max_of_lt_left hC₁_pos, fun N hN ↦ ?_⟩
  rcases eq_or_lt_of_le hN with rfl | hN3
  · have hsum2 : ∑ n ∈ Finset.Icc 1 2, ArithmeticFunction.vonMangoldt n = Real.log 2 := by
      rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
        Finset.sum_pair (by decide), vonMangoldt_apply_one, zero_add,
        vonMangoldt_apply_prime Nat.prime_two]; norm_num
    rw [hsum2, Nat.cast_ofNat]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hsq_le1 : Real.log 2 ^ 2 ≤ 1 := by nlinarith
    have habs : |Real.log 2 - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have hC2 : (2 : ℝ) ≤ max C₁ 2 := le_max_right _ _
    have hrhs : (2 : ℝ) ≤ max C₁ 2 * 2 / Real.log 2 ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlog2_pos)]; nlinarith
    exact habs.trans hrhs
  · have hsum_eq : ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n =
        Chebyshev.psi (N : ℝ) := by
      rw [Chebyshev.psi, Nat.floor_natCast]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hsum_eq]
    have h1 := hPNT (N : ℝ) (by exact_mod_cast hN3)
    rw [Real.rpow_two] at h1
    exact h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C₁ 2) (Nat.cast_nonneg N)) (sq_nonneg _))

end MeasureTheory.MajorArcApprox
