/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PowerSeries.DFinite
public import PaperLib.RingTheory.PowerSeries.NaturalBoundary

import PaperLib.NumberTheory.Transcendental.ElementaryValues
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Geometric
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# P-Recursive Sequences and Algebraicity of D-Finite Convergence Radii

This module develops the asymptotic theory of polynomially recursive (`P`-recursive) sequences,
their invariance under factorial-ratio rescalings in characteristic zero, and the arithmetic
obstruction forcing every finite positive radius of convergence of a D-finite rational formal power
series to be an algebraic real number over `ℚ`.

1. **Eventual P-recursive sequences (`PowerSeries.IsPRecursive`)**: over a semiring `k` and a
   `k`-module `K`, a sequence `u : ℕ → K` is P-recursive if a nonzero tuple of polynomials
   `p : Fin (d + 1) → k[X]` satisfies `∑ j, (p j).eval (n : k) • u (n + j) = 0` eventually as
   `n → ∞`. Over a field `k`, multiplying by `∏ m ∈ Finset.range N₀, (X - C (m : k))` promotes
   eventual recurrences to global recurrences (`∀ n : ℕ`) with nonzero leading polynomial
   (`PowerSeries.isPRecursive_iff_forall`), bridging directly to `PowerSeries.IsDFinite`
   (`PowerSeries.isDFinite_mk_iff_isPRecursive`, `PowerSeries.isDFinite_iff_isPRecursive_coeff`)
   and descending along arbitrary field homomorphisms (`PowerSeries.isPRecursive_map_iff`).
2. **Factorial-ratio gauge invariance (`PowerSeries.isPRecursive_iff_of_mul_factorial`)**: over a
   characteristic-zero field `k`, if `u n * ((q * n).factorial : k) = v n * ((r * n).factorial : k)`
   for all `n : ℕ`, then `IsPRecursive k u ↔ IsPRecursive k v`.
3. **Algebraicity of D-finite convergence radii**: if `f : ℚ⟦X⟧` has complex image
   `f.map (algebraMap ℚ ℂ)` that is D-finite over `ℂ` (equivalently, `f` is D-finite over `ℚ`) and
   has finite positive convergence radius `R : ℝ`, then every rational polynomial linear ODE
   annihilating `f` has a root `α : ℂ` of its leading polynomial on the circle `‖α‖ = R`
   (`PowerSeries.exists_root_norm_eq_of_isDFinite_of_hasConvergenceRadius`), and consequently `R`
   is algebraic over `ℚ` (`PowerSeries.isAlgebraic_rat_of_isDFinite_of_hasConvergenceRadius`,
   `PowerSeries.isAlgebraic_rat_of_isDFinite_of_radius_eq`).
4. **Benchmarks and sharpness witnesses**: `(1 - C 2 * X)⁻¹ : ℚ⟦X⟧` as a positive rational D-finite
   benchmark of algebraic radius `1 / 2`; `PowerSeries.exp ℚ` showing necessity of a finite radius;
   and `∑ π⁻ⁿ Xⁿ : ℂ⟦X⟧` showing necessity of rational coefficients (`Real.pi` transcendental over
   `ℚ`).

## Main declarations

* `PowerSeries.IsPRecursive`, `PowerSeries.isPRecursive_def`, `PowerSeries.isPRecursive_iff`,
  `PowerSeries.isPRecursive_zero`, `PowerSeries.IsPRecursive.const_smul`,
  `PowerSeries.IsPRecursive.of_eventuallyEq`, `PowerSeries.isPRecursive_congr`: eventual
  P-recursive sequences and basic closure.
* `PowerSeries.isPRecursive_iff_forall`, `PowerSeries.isDFinite_iff_isPRecursive_coeff`,
  `PowerSeries.isDFinite_mk_iff_isPRecursive`, `PowerSeries.isPRecursive_map_iff`: global
  promotion, D-finiteness equivalence, and subfield descent.
* `PowerSeries.isPRecursive_iff_of_mul_factorial`,
  `PowerSeries.isPRecursive_factorial_div_factorial_mul_iff`,
  `PowerSeries.isPRecursive_div_factorial_iff`: factorial-ratio gauge invariance.
* `PowerSeries.exists_root_norm_eq_of_ode_of_hasConvergenceRadius`,
  `PowerSeries.IsDFinite.exists_root_norm_eq_of_hasConvergenceRadius`,
  `PowerSeries.exists_root_norm_eq_of_isDFinite_of_hasConvergenceRadius`: existence of a complex
  root of the leading ODE polynomial on the circle of convergence `‖α‖ = R`.
* `PowerSeries.IsDFinite.isAlgebraic_rat_of_hasConvergenceRadius`,
  `PowerSeries.isAlgebraic_rat_of_isDFinite_of_hasConvergenceRadius`,
  `PowerSeries.isAlgebraic_rat_of_isDFinite_of_radius_eq`: algebraicity over `ℚ` of the convergence
  radius `R` of a D-finite rational power series.
* `PowerSeries.ratTwoGeomSeries`, `PowerSeries.isDFinite_ratTwoGeomSeries`,
  `PowerSeries.hasConvergenceRadius_map_ratTwoGeomSeries`,
  `PowerSeries.not_hasConvergenceRadius_map_exp_rat`, `PowerSeries.invPiGeomSeries`,
  `PowerSeries.isDFinite_invPiGeomSeries`, `PowerSeries.hasConvergenceRadius_invPiGeomSeries`,
  `PowerSeries.transcendental_rat_pi_radius`: positive benchmark and sharpness witnesses.
-/

@[expose] public section

namespace PowerSeries

open scoped ENNReal NNReal Polynomial Topology

/-! ### Part 1: Eventual P-recursive sequences and factorial-ratio gauge invariance -/

section PRecursiveSemiring

variable {k K : Type*} [Semiring k] [AddCommMonoid K] [Module k K]

variable (k) in
/-- A sequence `u : ℕ → K` valued in a module `K` over a semiring `k` is *P-recursive*
(polynomially recursive) over `k` if there exist an order `d : ℕ` and a nonzero tuple of
polynomials `p : Fin (d + 1) → k[X]` such that
`∑ j : Fin (d + 1), (p j).eval (n : k) • u (n + j) = 0` holds eventually as `n → ∞`. -/
def IsPRecursive (u : ℕ → K) : Prop :=
  ∃ (d : ℕ) (p : Fin (d + 1) → k[X]), p ≠ 0 ∧
    ∀ᶠ (n : ℕ) in Filter.atTop, ∑ j : Fin (d + 1), (p j).eval (n : k) • u (n + j) = 0

/-- Definitional unfolding of `PowerSeries.IsPRecursive`. -/
theorem isPRecursive_def {u : ℕ → K} :
    IsPRecursive k u ↔ ∃ (d : ℕ) (p : Fin (d + 1) → k[X]), p ≠ 0 ∧
      ∀ᶠ (n : ℕ) in Filter.atTop, ∑ j : Fin (d + 1), (p j).eval (n : k) • u (n + j) = 0 :=
  Iff.rfl

/-- Explicit threshold characterization of `PowerSeries.IsPRecursive`. -/
theorem isPRecursive_iff {u : ℕ → K} :
    IsPRecursive k u ↔ ∃ (d : ℕ) (p : Fin (d + 1) → k[X]) (N₀ : ℕ), p ≠ 0 ∧
      ∀ n : ℕ, N₀ ≤ n → ∑ j : Fin (d + 1), (p j).eval (n : k) • u (n + j) = 0 := by
  rw [isPRecursive_def]
  refine exists_congr fun d ↦ exists_congr fun p ↦ ?_
  rw [Filter.eventually_atTop]
  tauto

/-- Over any nontrivial semiring `k`, the zero sequence in `K` is P-recursive over `k`. -/
@[simp]
theorem isPRecursive_zero [Nontrivial k] : IsPRecursive k (0 : ℕ → K) :=
  ⟨0, ![1], fun h0 ↦ one_ne_zero (congrFun h0 0), Filter.Eventually.of_forall fun _ ↦ by simp⟩

/-- Compatible distributive scalar multiplication preserves P-recursiveness. -/
theorem IsPRecursive.const_smul {R : Type*} [DistribSMul R K] [SMulCommClass k R K]
    (c : R) {u : ℕ → K} (hu : IsPRecursive k u) : IsPRecursive k (fun n ↦ c • u n) := by
  obtain ⟨d, p, hp, hrec⟩ := hu
  refine ⟨d, p, hp, hrec.mono fun n hn ↦ ?_⟩
  have h1 : (∑ j : Fin (d + 1), (p j).eval (n : k) • (c • u (n + j))) =
      c • ∑ j : Fin (d + 1), (p j).eval (n : k) • u (n + j) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ c _
  rw [h1, hn, smul_zero]

/-- Eventual equality of sequences transfers P-recursiveness. -/
theorem IsPRecursive.of_eventuallyEq {u v : ℕ → K} (hu : IsPRecursive k u)
    (huv : u =ᶠ[Filter.atTop] v) : IsPRecursive k v := by
  obtain ⟨d, p, N₀, hp, hrec⟩ := isPRecursive_iff.mp hu
  obtain ⟨N₁, heq⟩ := Filter.eventually_atTop.mp huv
  refine isPRecursive_iff.mpr ⟨d, p, max N₀ N₁, hp, fun n hn ↦ ?_⟩
  have hcongr : ∑ j : Fin (d + 1), (p j).eval (n : k) • v (n + j) =
      ∑ j : Fin (d + 1), (p j).eval (n : k) • u (n + j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [heq (n + j) ((le_max_right N₀ N₁).trans (hn.trans (Nat.le_add_right n j)))]
  rw [hcongr, hrec n ((le_max_left N₀ N₁).trans hn)]

/-- P-recursiveness depends only on the eventual behavior of a sequence. -/
theorem isPRecursive_congr {u v : ℕ → K} (huv : u =ᶠ[Filter.atTop] v) :
    IsPRecursive k u ↔ IsPRecursive k v :=
  ⟨fun h ↦ h.of_eventuallyEq huv, fun h ↦ h.of_eventuallyEq huv.symm⟩

end PRecursiveSemiring

section PRecursiveField

private theorem exists_last_ne_zero_of_ne_zero {M : Type*} [Zero M]
    {P : ∀ N : ℕ, (Fin (N + 1) → M) → Prop}
    (hP : ∀ N c, c (Fin.last (N + 1)) = 0 → P (N + 1) c → P N fun i ↦ c i.castSucc)
    {N : ℕ} {c : Fin (N + 1) → M} (hc : c ≠ 0) (h : P N c) :
    ∃ (N : ℕ) (c : Fin (N + 1) → M), c (Fin.last N) ≠ 0 ∧ P N c := by
  induction N with
  | zero => exact ⟨0, c, fun h0 ↦ hc (funext fun i ↦ by rwa [Fin.fin_one_eq_zero i]), h⟩
  | succ N ih =>
    by_cases hlast : c (Fin.last (N + 1)) = 0
    · exact ih (c := fun i ↦ c i.castSucc)
        (fun h0 ↦ hc (funext (Fin.lastCases hlast fun j ↦ congrFun h0 j))) (hP N c hlast h)
    · exact ⟨N + 1, c, hlast, h⟩

/-- Over a field `k`, a sequence `u : ℕ → K` is eventually P-recursive if and only if it satisfies
a global polynomial recurrence for every `n : ℕ` with nonzero leading polynomial. -/
theorem isPRecursive_iff_forall {k K : Type*} [Field k] [AddCommMonoid K] [Module k K]
    {u : ℕ → K} :
    IsPRecursive k u ↔ ∃ (d : ℕ) (p : Fin (d + 1) → k[X]), p (Fin.last d) ≠ 0 ∧
      ∀ n : ℕ, ∑ j : Fin (d + 1), (p j).eval (n : k) • u (n + j) = 0 := by
  constructor
  · intro hu
    obtain ⟨d₀, p, N₀, hp, hrec⟩ := isPRecursive_iff.mp hu
    let Q : k[X] := ∏ m ∈ Finset.range N₀, (Polynomial.X - Polynomial.C (m : k))
    have hQ_ne : Q ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ ↦ Polynomial.X_sub_C_ne_zero (m : k)
    let q : Fin (d₀ + 1) → k[X] := fun j ↦ Q * p j
    have hq_ne : q ≠ 0 := fun hq0 ↦
      hp (funext fun j ↦ (mul_eq_zero.mp (congrFun hq0 j)).resolve_left hQ_ne)
    have hq_all : ∀ n : ℕ, ∑ j : Fin (d₀ + 1), (q j).eval (n : k) • u (n + j) = 0 := fun n ↦ by
      by_cases hn : N₀ ≤ n
      · have hstep : ∀ j : Fin (d₀ + 1), (q j).eval (n : k) • u (n + j) =
            Q.eval (n : k) • ((p j).eval (n : k) • u (n + j)) := fun j ↦ by
          rw [Polynomial.eval_mul, mul_smul]
        simp_rw [hstep, ← Finset.smul_sum, hrec n hn, smul_zero]
      · push Not at hn
        have hQ0 : Q.eval (n : k) = 0 := by
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_range.mpr hn) (by simp)
        exact Finset.sum_eq_zero fun j _ ↦ by rw [Polynomial.eval_mul, hQ0, zero_mul, zero_smul]
    exact exists_last_ne_zero_of_ne_zero
      (P := fun d (r : Fin (d + 1) → k[X]) ↦
        ∀ n : ℕ, ∑ j : Fin (d + 1), (r j).eval (n : k) • u (n + j) = 0)
      (fun _ _ hlast h n ↦ by simpa [Fin.sum_univ_castSucc, hlast] using h n) hq_ne hq_all
  · rintro ⟨d, p, hpd, hrec⟩
    exact ⟨d, p, fun hp0 ↦ hpd (congrFun hp0 (Fin.last d)), Filter.Eventually.of_forall hrec⟩

/-- Over a field `k` and a commutative `k`-algebra `K`, a formal power series `f : K⟦X⟧` is
D-finite over `k` if and only if its coefficient sequence is P-recursive over `k`. -/
theorem isDFinite_iff_isPRecursive_coeff {k K : Type*} [Field k] [CommRing K] [Algebra k K]
    {f : K⟦X⟧} :
    IsDFinite k f ↔ IsPRecursive k (fun n ↦ coeff n f) := by
  rw [isDFinite_iff_pRecursive, isPRecursive_iff_forall]

/-- Over a field `k` and a commutative `k`-algebra `K`, the generating series `PowerSeries.mk u` is
D-finite over `k` if and only if `u` is P-recursive over `k`. -/
theorem isDFinite_mk_iff_isPRecursive {k K : Type*} [Field k] [CommRing K] [Algebra k K]
    {u : ℕ → K} :
    IsDFinite k (mk u) ↔ IsPRecursive k u := by
  rw [isDFinite_iff_isPRecursive_coeff]
  simp only [coeff_mk]

/-- Under any homomorphism of fields `ι : E →+* K`, the image sequence `n ↦ ι (u n)` is
P-recursive over `K` if and only if `u` is P-recursive over `E`. -/
@[simp]
theorem isPRecursive_map_iff {E K : Type*} [Field E] [Field K] (ι : E →+* K) (u : ℕ → E) :
    IsPRecursive K (fun n ↦ ι (u n)) ↔ IsPRecursive E u := by
  rw [← isDFinite_mk_iff_isPRecursive, ← isDFinite_mk_iff_isPRecursive]
  have hmk : (mk fun n ↦ ι (u n)) = map ι (mk u) := by ext n; simp
  rw [hmk, isDFinite_map_iff]

private theorem factorial_add_eq_mul_prod_range (a m : ℕ) :
    (a + m).factorial = a.factorial * ∏ t ∈ Finset.range m, (a + t + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [← add_assoc, Nat.factorial_succ, ih, Finset.prod_range_succ]; ring

private theorem isPRecursive_of_mul_factorial_aux {k : Type*} [Field k] [CharZero k]
    {q r : ℕ} {u v : ℕ → k}
    (h : ∀ n : ℕ, u n * ((q * n).factorial : k) = v n * ((r * n).factorial : k))
    (hu : IsPRecursive k u) : IsPRecursive k v := by
  obtain ⟨d, p, hpd, hrec⟩ := isPRecursive_iff_forall.mp hu
  let A : Fin (d + 1) → k[X] := fun j ↦
    ∏ t ∈ Finset.range (q * (d - (j : ℕ))),
      (Polynomial.C (q : k) * Polynomial.X + Polynomial.C ((q * (j : ℕ) + t + 1 : ℕ) : k))
  let B : Fin (d + 1) → k[X] := fun j ↦
    ∏ t ∈ Finset.range (r * (j : ℕ)),
      (Polynomial.C (r : k) * Polynomial.X + Polynomial.C ((t + 1 : ℕ) : k))
  let P : Fin (d + 1) → k[X] := fun j ↦ p j * A j * B j
  have hA_eval : ∀ (j : Fin (d + 1)) (n : ℕ),
      ((q * (n + d)).factorial : k) = ((q * (n + j)).factorial : k) * (A j).eval (n : k) := by
    intro j n
    have hj : (j : ℕ) ≤ d := Nat.lt_succ_iff.mp j.isLt
    have hsplit : q * (n + d) = q * (n + (j : ℕ)) + q * (d - (j : ℕ)) := by
      rw [← mul_add, show n + (j : ℕ) + (d - (j : ℕ)) = n + d by omega]
    rw [hsplit, factorial_add_eq_mul_prod_range, Nat.cast_mul, Nat.cast_prod, Polynomial.eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring
  have hB_eval : ∀ (j : Fin (d + 1)) (n : ℕ),
      ((r * (n + j)).factorial : k) = ((r * n).factorial : k) * (B j).eval (n : k) := by
    intro j n
    rw [mul_add r n j, factorial_add_eq_mul_prod_range, Nat.cast_mul, Nat.cast_prod,
      Polynomial.eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hlast := congrFun hP0 (Fin.last d)
    have hA_last : A (Fin.last d) = 1 := by simp [A]
    have hB_last : B (Fin.last d) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t ht hlin ↦ by
      have hr_ne : r ≠ 0 := fun hr0 ↦ by simp [hr0] at ht
      have hc1 := congrArg (fun g : k[X] ↦ g.coeff 1) hlin
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_of_ne_zero one_ne_zero, add_zero, Polynomial.coeff_zero] at hc1
      exact Nat.cast_ne_zero.mpr hr_ne hc1
    rw [Pi.zero_apply] at hlast
    have hpB : p (Fin.last d) * A (Fin.last d) * B (Fin.last d) ≠ 0 := by
      rw [hA_last, mul_one]; exact mul_ne_zero hpd hB_last
    exact hpB hlast
  refine ⟨d, P, hP_ne, Filter.Eventually.of_forall fun (n : ℕ) ↦ ?_⟩
  have hsum0 : ((q * (n + d)).factorial : k) *
      ∑ j : Fin (d + 1), (p j).eval (n : k) * u (n + j) = 0 := by
    have h0 := hrec n; simp only [smul_eq_mul] at h0; rw [h0, mul_zero]
  rw [Finset.mul_sum] at hsum0
  have hterm : ∀ j : Fin (d + 1),
      ((q * (n + d)).factorial : k) * ((p j).eval (n : k) * u (n + j)) =
        ((r * n).factorial : k) * ((P j).eval (n : k) * v (n + j)) := fun j ↦ by
    calc
      ((q * (n + d)).factorial : k) * ((p j).eval (n : k) * u (n + j))
        = (p j).eval (n : k) * (A j).eval (n : k) *
            (u (n + j) * ((q * (n + j)).factorial : k)) := by rw [hA_eval j n]; ring
      _ = (p j).eval (n : k) * (A j).eval (n : k) *
            (v (n + j) * ((r * (n + j)).factorial : k)) := by rw [h (n + j)]
      _ = ((r * n).factorial : k) * ((P j).eval (n : k) * v (n + j)) := by
          rw [hB_eval j n]; simp only [P, Polynomial.eval_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum] at hsum0
  have hfact_ne : ((r * n).factorial : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r * n))
  simpa only [smul_eq_mul] using (mul_eq_zero.mp hsum0).resolve_left hfact_ne

/-- **Factorial-ratio gauge invariance of P-recursive sequences.** Over any field `k` of
characteristic zero, if `u, v : ℕ → k` satisfy
`u n * ((q * n).factorial : k) = v n * ((r * n).factorial : k)` for all `n : ℕ`, then `u` is
P-recursive over `k` if and only if `v` is P-recursive over `k`. -/
theorem isPRecursive_iff_of_mul_factorial {k : Type*} [Field k] [CharZero k]
    {q r : ℕ} {u v : ℕ → k}
    (h : ∀ n : ℕ, u n * ((q * n).factorial : k) = v n * ((r * n).factorial : k)) :
    IsPRecursive k u ↔ IsPRecursive k v :=
  ⟨isPRecursive_of_mul_factorial_aux h,
    isPRecursive_of_mul_factorial_aux fun n ↦ (h n).symm⟩

/-- Over a characteristic-zero field `k`, multiplying a sequence by `(r n)! / (q n)!` preserves and
reflects P-recursiveness. -/
@[simp]
theorem isPRecursive_factorial_div_factorial_mul_iff {k : Type*} [Field k] [CharZero k]
    (q r : ℕ) (u : ℕ → k) :
    IsPRecursive k (fun n ↦ (((r * n).factorial : k) / ((q * n).factorial : k)) * u n) ↔
      IsPRecursive k u := by
  refine isPRecursive_iff_of_mul_factorial (q := q) (r := r) fun n ↦ ?_
  have hq : ((q * n).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q * n))
  calc
    ((r * n).factorial : k) / ((q * n).factorial : k) * u n * ((q * n).factorial : k)
      = u n * (((r * n).factorial : k) / ((q * n).factorial : k) * ((q * n).factorial : k)) := by
        ring
    _ = u n * ((r * n).factorial : k) := by rw [div_mul_cancel₀ _ hq]

/-- Over a characteristic-zero field `k`, dividing the `n`-th term of a sequence by `(q n)!`
preserves and reflects P-recursiveness. -/
@[simp]
theorem isPRecursive_div_factorial_iff {k : Type*} [Field k] [CharZero k]
    (q : ℕ) (u : ℕ → k) :
    IsPRecursive k (fun n ↦ u n / ((q * n).factorial : k)) ↔ IsPRecursive k u := by
  refine isPRecursive_iff_of_mul_factorial (q := q) (r := 0) fun n ↦ ?_
  have hq : ((q * n).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q * n))
  simp [div_mul_cancel₀ _ hq]

end PRecursiveField

/-! ### Part 2: Algebraicity of the convergence radius of a D-finite rational power series -/

section AnalyticODEHelpers

private theorem complex_poly_smul_eq (Q : ℂ[X]) (G : ℂ⟦X⟧) : Q • G = (Q : ℂ⟦X⟧) * G := by
  rw [Algebra.smul_def, algebraMap_apply', show algebraMap ℂ ℂ = RingHom.id ℂ from rfl, map_id]
  rfl

private theorem hasDerivAt_evalSeries_of_onOpenDisc {f : ℂ⟦X⟧} {R : ℝ}
    (hf : f.OnOpenDisc R) {z : ℂ} (hz : ‖z‖ < R) :
    HasDerivAt f.evalSeries ((d⁄dX f).evalSeries z) z := by
  obtain ⟨r, hzr, hrR⟩ := exists_between hz
  have hr_pos : 0 < r := (norm_nonneg z).trans_lt hzr
  have hsum_df : Summable fun m : ℕ ↦ ‖coeff m (d⁄dX f)‖ * r ^ m :=
    hf.derivative.summable_norm_coeff_mul_pow (by rwa [abs_of_pos hr_pos])
  let u : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | m + 1 => ‖coeff m (d⁄dX f)‖ * r ^ m
  have hu : Summable u := (summable_nat_add_iff 1).mp hsum_df
  let g : ℕ → ℂ → ℂ := fun n w ↦ coeff n f * w ^ n
  let g' : ℕ → ℂ → ℂ := fun n w ↦ match n with | 0 => 0 | m + 1 => coeff m (d⁄dX f) * w ^ m
  have hg_deriv : ∀ n y, y ∈ Metric.ball (0 : ℂ) r → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    cases n with
    | zero => simpa [g, g'] using hasDerivAt_const y (coeff 0 f * 1)
    | succ m =>
      have hpow : HasDerivAt (fun w : ℂ ↦ coeff (m + 1) f * w ^ (m + 1))
          (coeff (m + 1) f * (((m + 1 : ℕ) : ℂ) * y ^ m)) y := by
        simpa using ((hasDerivAt_pow (m + 1) y).const_mul (coeff (m + 1) f))
      refine hpow.congr_deriv ?_
      simp only [g', coeff_derivative]
      push_cast; ring
  have hg_bound : ∀ n y, y ∈ Metric.ball (0 : ℂ) r → ‖g' n y‖ ≤ u n := by
    intro n y hy
    cases n with
    | zero => simp [g', u]
    | succ m =>
      rw [Metric.mem_ball, dist_zero_right] at hy
      simp only [g', u, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy.le m) (norm_nonneg _)
  have hg0 : Summable fun n ↦ g n 0 :=
    hf.summable_coeff_mul_pow (by simpa using hr_pos.trans hrR)
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hg_deriv hg_bound
    (Metric.mem_ball_self hr_pos) hg0 (by simpa [Metric.mem_ball] using hzr)
  have hsum_g' : Summable fun n ↦ g' n z :=
    Summable.of_norm_bounded hu fun n ↦ hg_bound n z (by simpa [Metric.mem_ball] using hzr)
  have hval : (∑' n : ℕ, g' n z) = (d⁄dX f).evalSeries z := by
    rw [hsum_g'.tsum_eq_zero_add, evalSeries_def]; simp [g']
  have hfun : f.evalSeries = fun w ↦ ∑' n : ℕ, g n w := funext (evalSeries_def f)
  rwa [hfun, ← hval]

private theorem onOpenDisc_iterate_derivative {f : ℂ⟦X⟧} {R : ℝ}
    (hf : f.OnOpenDisc R) (i : ℕ) : ((d⁄dX)^[i] f).OnOpenDisc R := by
  induction i with
  | zero => exact hf
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.derivative

private theorem iteratedDeriv_evalSeries_of_onOpenDisc {f : ℂ⟦X⟧} {R : ℝ}
    (hf : f.OnOpenDisc R) (i : ℕ) {z : ℂ} (hz : ‖z‖ < R) :
    iteratedDeriv i f.evalSeries z = ((d⁄dX)^[i] f).evalSeries z := by
  induction i generalizing z with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hev : iteratedDeriv i f.evalSeries =ᶠ[𝓝 z] ((d⁄dX)^[i] f).evalSeries := by
      filter_upwards [(Metric.isOpen_ball (x := (0 : ℂ)) (ε := R)).mem_nhds
        (by simpa [Metric.mem_ball] using hz)] with w hw
      exact ih (by simpa [Metric.mem_ball] using hw)
    rw [hev.deriv_eq]
    exact (hasDerivAt_evalSeries_of_onOpenDisc (onOpenDisc_iterate_derivative hf i) hz).deriv

private theorem sum_eval_mul_iteratedDeriv_evalSeries_eq_zero {F : ℂ⟦X⟧} {R : ℝ}
    (hF : F.OnOpenDisc R) {m : ℕ} {P : Fin (m + 1) → ℂ[X]}
    (hode : ∑ i : Fin (m + 1), P i • (d⁄dX)^[i] F = 0) {z : ℂ} (hz : ‖z‖ < R) :
    ∑ i : Fin (m + 1), (P i).eval z * iteratedDeriv i F.evalSeries z = 0 := by
  have hterm_disc : ∀ i : Fin (m + 1), (P i • (d⁄dX)^[i] F).OnOpenDisc R := fun i ↦ by
    rw [complex_poly_smul_eq]
    exact (TauCeti.PowerSeries.isRestricted_polynomial (P i) (c := R)).onOpenDisc.mul
      (onOpenDisc_iterate_derivative hF i)
  have heval0 : (∑ i : Fin (m + 1), P i • (d⁄dX)^[i] F).evalAt z = 0 := by
    rw [hode, evalAt_zero]
  rw [OnOpenDisc.evalAt_sum Finset.univ (fun i _ ↦ hterm_disc i) hz] at heval0
  rw [← heval0]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [complex_poly_smul_eq,
    (TauCeti.PowerSeries.isRestricted_polynomial (P i) (c := R)).onOpenDisc.evalAt_mul
      (onOpenDisc_iterate_derivative hF i) hz,
    ← evalSeries_eq_evalAt, evalSeries_coe,
    ← evalSeries_eq_evalAt, iteratedDeriv_evalSeries_of_onOpenDisc hF i hz]

private theorem taylorSeries_ode_eq_zero {F : ℂ⟦X⟧} {R : ℝ}
    (hF : F.HasConvergenceRadius R) {m : ℕ} {P : Fin (m + 1) → ℂ[X]}
    (hode : ∑ i : Fin (m + 1), P i • (d⁄dX)^[i] F = 0) {z₁ : ℂ} (hz₁ : ‖z₁‖ < R) :
    let c : ℕ → ℂ := fun k ↦ iteratedDeriv k F.evalSeries z₁ / (k.factorial : ℂ)
    ∑ i : Fin (m + 1), (Polynomial.taylor z₁ (P i) : ℂ⟦X⟧) * (d⁄dX)^[i] (mk c) = 0 := by
  intro c
  set G : ℂ⟦X⟧ := mk c
  obtain ⟨r₀, hr₀⟩ :=
    (hF.analyticOnNhd_ball z₁ (by simpa [Metric.mem_ball] using hz₁)).hasFPowerSeriesAt
  let δ₁ : ℝ := R - ‖z₁‖
  have hδ₁_pos : 0 < δ₁ := sub_pos.mpr hz₁
  obtain ⟨r₁_nn, hr₁_pos_nn, hr₁_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (lt_min hr₀.r_pos (ENNReal.ofReal_pos.mpr hδ₁_pos))
  let r₁ : ℝ := r₁_nn
  have hr₁_pos : 0 < r₁ := by exact_mod_cast hr₁_pos_nn
  have hr₁_lt_r₀ : (r₁_nn : ℝ≥0∞) < r₀ := hr₁_lt.trans_le (min_le_left _ _)
  have hr₁_lt_δ₁ : r₁ < δ₁ := (ENNReal.ofReal_lt_ofReal_iff hδ₁_pos).mp
    (by simpa [r₁, ENNReal.ofReal_coe_nnreal] using hr₁_lt.trans_le (min_le_right _ _))
  have hG_rad : (r₁_nn : ℝ≥0∞) < G.radius := by
    rw [radius_eq_radius_ofScalars ℂ G,
      show (fun n ↦ coeff n G) = c from funext fun n ↦ coeff_mk n c]
    exact hr₁_lt_r₀.trans_le hr₀.r_le
  have hG_disc : G.OnOpenDisc r₁ := by
    rw [onOpenDisc_iff]
    intro s hs hsr₁
    apply isRestricted_of_lt_radius
    have h1 : ‖s‖ₑ < (r₁_nn : ℝ≥0∞) := by
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_of_nonneg hs.le,
        ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₁_pos).mpr hsr₁
    exact h1.trans hG_rad
  have hG_sum : ∀ w : ℂ, ‖w‖ < r₁ → G.evalSeries w = F.evalSeries (z₁ + w) := fun w hw ↦ by
    have hw_eb : w ∈ Metric.eball (0 : ℂ) r₀ := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      exact (show (‖w‖₊ : ℝ≥0∞) < (r₁_nn : ℝ≥0∞) by exact_mod_cast hw).trans hr₁_lt_r₀
    rw [evalSeries_eq_ofScalarsSum, show (fun n ↦ coeff n G) = c from funext fun n ↦ coeff_mk n c,
      FormalMultilinearSeries.ofScalarsSum]
    exact (hr₀.hasSum hw_eb).tsum_eq
  let H : ℂ⟦X⟧ := ∑ i : Fin (m + 1), (Polynomial.taylor z₁ (P i) : ℂ⟦X⟧) * (d⁄dX)^[i] G
  have hH_term_disc : ∀ i : Fin (m + 1),
      ((Polynomial.taylor z₁ (P i) : ℂ⟦X⟧) * (d⁄dX)^[i] G).OnOpenDisc r₁ := fun i ↦
    (TauCeti.PowerSeries.isRestricted_polynomial _ (c := r₁)).onOpenDisc.mul
      (onOpenDisc_iterate_derivative hG_disc i)
  have hH_disc : H.OnOpenDisc r₁ :=
    Finset.sum_induction _ (fun x : ℂ⟦X⟧ ↦ x.OnOpenDisc r₁) (fun _ _ ha hb ↦ ha.add hb)
      (isEntire_zero.onOpenDisc (R₀ := r₁)) fun i _ ↦ hH_term_disc i
  have hH_rad : ENNReal.ofReal r₁ ≤ H.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
    rcases eq_or_lt_of_le (NNReal.coe_nonneg s) with hs0 | hs_pos
    · have hs_eq : s = 0 := NNReal.eq hs0.symm
      simp [hs_eq]
    · have hs' : (s : ℝ) < r₁ := (ENNReal.ofReal_lt_ofReal_iff hr₁_pos).mp
        (by simpa [ENNReal.ofReal_coe_nnreal] using hs)
      have hrest : H.IsRestricted (s : ℝ) := onOpenDisc_iff.mp hH_disc (s : ℝ) hs_pos hs'
      simpa using le_radius_of_isRestricted hrest
  let pH := FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n H
  have hpH_pos : 0 < pH.radius := by
    rw [← radius_eq_radius_ofScalars ℂ H]
    exact (ENNReal.ofReal_pos.mpr hr₁_pos).trans_le hH_rad
  have hpH_at : HasFPowerSeriesAt H.evalSeries pH 0 := by
    rw [show H.evalSeries = pH.sum from funext fun z ↦ evalSeries_eq_ofScalarsSum H z]
    exact (pH.hasFPowerSeriesOnBall hpH_pos).hasFPowerSeriesAt
  have hH_ev0 : H.evalSeries =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₁_pos] with w hw
    have hw_lt : ‖w‖ < r₁ := by simpa [Metric.mem_ball] using hw
    rw [Pi.zero_apply, evalSeries_eq_evalAt,
      OnOpenDisc.evalAt_sum Finset.univ (fun i _ ↦ hH_term_disc i) hw_lt]
    have hiter_eq : ∀ i : Fin (m + 1),
        ((d⁄dX)^[i] G).evalAt w = iteratedDeriv i F.evalSeries (z₁ + w) := fun i ↦ by
      rw [← evalSeries_eq_evalAt, ← iteratedDeriv_evalSeries_of_onOpenDisc hG_disc i hw_lt]
      have hcongr : G.evalSeries =ᶠ[𝓝 w] fun u ↦ F.evalSeries (z₁ + u) := by
        filter_upwards [(Metric.isOpen_ball (x := (0 : ℂ)) (ε := r₁)).mem_nhds hw] with u hu
        exact hG_sum u (by simpa [Metric.mem_ball] using hu)
      rw [hcongr.iteratedDeriv_eq, iteratedDeriv_comp_const_add]
    have hzw_lt : ‖z₁ + w‖ < R := by
      have htri := norm_add_le z₁ w; linarith
    calc
      ∑ i : Fin (m + 1), ((Polynomial.taylor z₁ (P i) : ℂ⟦X⟧) * (d⁄dX)^[i] G).evalAt w
        = ∑ i : Fin (m + 1), (P i).eval (z₁ + w) * iteratedDeriv i F.evalSeries (z₁ + w) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [(TauCeti.PowerSeries.isRestricted_polynomial _ (c := r₁)).onOpenDisc.evalAt_mul
              (onOpenDisc_iterate_derivative hG_disc i) hw_lt, hiter_eq i,
              ← evalSeries_eq_evalAt, evalSeries_coe, Polynomial.taylor_eval, add_comm w z₁]
      _ = 0 := sum_eval_mul_iteratedDeriv_evalSeries_eq_zero hF.onOpenDisc hode hzw_lt
  have hc0 : (fun n ↦ coeff n H) = 0 :=
    (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).mp (hpH_at.eq_zero_of_eventually hH_ev0)
  ext n
  exact congrFun hc0 n

private theorem descFactorial_add_split (n i t : ℕ) :
    (n + i + t).descFactorial (i + t) =
      (n + i).descFactorial i * (n + i + t).descFactorial t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc (n + i) t 1, ← add_assoc i t 1,
      Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, ih]
    ring

private theorem descFactorial_mono_left {a b : ℕ} (hab : a ≤ b) (k : ℕ) :
    a.descFactorial k ≤ b.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right hab k) ih

private theorem nat_mul_descFactorial_le_descFactorial {m i : ℕ} (hi : i < m) (n l : ℕ) :
    (n + m) * (n - l + i).descFactorial i ≤ (n + m).descFactorial m := by
  obtain ⟨t, rfl⟩ : ∃ t, m = i + t + 1 := ⟨m - 1 - i, by omega⟩
  rw [show n + (i + t + 1) = (n + i + t) + 1 by omega,
    Nat.succ_descFactorial_succ, mul_le_mul_iff_right₀ (by omega), descFactorial_add_split n i t]
  exact (descFactorial_mono_left (by omega) i).trans
    (Nat.le_mul_of_pos_right _ (Nat.descFactorial_pos.mpr (by omega)))

private theorem norm_coeff_ode_step {m d : ℕ} (hm : 1 ≤ m) {η B : ℝ}
    (hη : 0 < η) (hB : 0 < B) {c : ℕ → ℂ} {q : Fin (m + 1) → ℂ[X]}
    (hdeg : ∀ i, (q i).natDegree ≤ d)
    (hcoeff_le : ∀ i l, ‖(q i).coeff l‖ ≤ B)
    (hlead_ge : η ≤ ‖(q (Fin.last m)).coeff 0‖)
    (hode : ∑ i : Fin (m + 1), (q i : ℂ⟦X⟧) * (d⁄dX)^[i] (mk c) = 0) (n : ℕ) :
    ‖c (n + m)‖ ≤
      (B / η) * ∑ l ∈ Finset.Icc 1 (min n d), ‖c (n - l + m)‖ +
        (1 / ((n + m : ℕ) : ℝ)) * (B / η) *
          ∑ i : Fin m, ∑ l ∈ Finset.range (min n d + 1), ‖c (n - l + (i : ℕ))‖ := by
  have hc_eq0 := congrArg (coeff n) hode
  rw [map_zero, map_sum] at hc_eq0
  have hterm_exp : ∀ i : Fin (m + 1),
      coeff n ((q i : ℂ⟦X⟧) * (d⁄dX)^[i] (mk c)) =
        ∑ l ∈ Finset.range (n + 1),
          (q i).coeff l * (((n - l + i).descFactorial i : ℂ) * c (n - l + i)) := fun i ↦ by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun l k ↦ coeff l (q i : ℂ⟦X⟧) * coeff k ((d⁄dX)^[i] (mk c)))]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [Polynomial.coeff_coe, coeff_iterate_derivative_eq_descFactorial, coeff_mk]
  simp_rw [hterm_exp] at hc_eq0
  rw [Fin.sum_univ_castSucc, Finset.sum_range_succ' _ n] at hc_eq0
  simp only [Fin.val_last, Fin.val_castSucc, Nat.sub_zero] at hc_eq0
  have hiso : (q (Fin.last m)).coeff 0 * (((n + m).descFactorial m : ℂ) * c (n + m)) =
      -(∑ l ∈ Finset.range n, (q (Fin.last m)).coeff (l + 1) *
          (((n - (l + 1) + m).descFactorial m : ℂ) * c (n - (l + 1) + m)) +
        ∑ i : Fin m, ∑ l ∈ Finset.range (n + 1), (q i.castSucc).coeff l *
          (((n - l + (i : ℕ)).descFactorial (i : ℕ) : ℂ) * c (n - l + (i : ℕ)))) := by
    linear_combination hc_eq0
  have hdf_pos : (0 : ℝ) < ((n + m).descFactorial m : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hnorm_lhs : η * ((n + m).descFactorial m : ℝ) * ‖c (n + m)‖ ≤
      ‖(q (Fin.last m)).coeff 0 * (((n + m).descFactorial m : ℂ) * c (n + m))‖ := by
    rw [norm_mul, norm_mul, Complex.norm_natCast, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlead_ge hdf_pos.le) (norm_nonneg _)
  have hnorm_top : ‖∑ l ∈ Finset.range n, (q (Fin.last m)).coeff (l + 1) *
        (((n - (l + 1) + m).descFactorial m : ℂ) * c (n - (l + 1) + m))‖ ≤
      ((n + m).descFactorial m : ℝ) * B *
        ∑ l ∈ Finset.Icc 1 (min n d), ‖c (n - l + m)‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    have htrim : ∑ l ∈ Finset.range n,
        ‖(q (Fin.last m)).coeff (l + 1) *
          (((n - (l + 1) + m).descFactorial m : ℂ) * c (n - (l + 1) + m))‖ =
        ∑ l ∈ Finset.range (min n d),
          ‖(q (Fin.last m)).coeff (l + 1) *
            (((n - (l + 1) + m).descFactorial m : ℂ) * c (n - (l + 1) + m))‖ := by
      symm
      refine Finset.sum_subset (Finset.range_mono (min_le_left n d)) fun l hl hld ↦ ?_
      have hln : l < n := Finset.mem_range.mp hl
      have hge : min n d ≤ l := not_lt.mp fun hlt ↦ hld (Finset.mem_range.mpr hlt)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        ((hdeg (Fin.last m)).trans_lt (by omega)), zero_mul, norm_zero]
    rw [htrim]
    have hinj : ∑ l ∈ Finset.Icc 1 (min n d),
          ((n + m).descFactorial m : ℝ) * B * ‖c (n - l + m)‖ =
        ∑ l ∈ Finset.range (min n d),
          ((n + m).descFactorial m : ℝ) * B * ‖c (n - (l + 1) + m)‖ := by
      symm
      refine Finset.sum_bij (fun l _ ↦ l + 1)
        (fun l hl ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hl; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hb; omega),
          by have := Finset.mem_Icc.mp hb; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hinj]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have h2 : ((n - (l + 1) + m).descFactorial m : ℝ) ≤ ((n + m).descFactorial m : ℝ) := by
      exact_mod_cast descFactorial_mono_left (by omega) m
    calc
      ‖(q (Fin.last m)).coeff (l + 1)‖ *
          (((n - (l + 1) + m).descFactorial m : ℝ) * ‖c (n - (l + 1) + m)‖)
        ≤ B * (((n + m).descFactorial m : ℝ) * ‖c (n - (l + 1) + m)‖) :=
          mul_le_mul (hcoeff_le (Fin.last m) (l + 1))
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity) hB.le
      _ = ((n + m).descFactorial m : ℝ) * B * ‖c (n - (l + 1) + m)‖ := by ring
  have hnorm_low : ‖∑ i : Fin m, ∑ l ∈ Finset.range (n + 1), (q i.castSucc).coeff l *
        (((n - l + (i : ℕ)).descFactorial (i : ℕ) : ℂ) * c (n - l + (i : ℕ)))‖ ≤
      (((n + m).descFactorial m : ℝ) / ((n + m : ℕ) : ℝ)) * B *
        ∑ i : Fin m, ∑ l ∈ Finset.range (min n d + 1), ‖c (n - l + (i : ℕ))‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    have hsub_i : ∑ l ∈ Finset.range (n + 1),
        ‖(q i.castSucc).coeff l *
          (((n - l + (i : ℕ)).descFactorial (i : ℕ) : ℂ) * c (n - l + (i : ℕ)))‖ =
        ∑ l ∈ Finset.range (min n d + 1),
          ‖(q i.castSucc).coeff l *
            (((n - l + (i : ℕ)).descFactorial (i : ℕ) : ℂ) * c (n - l + (i : ℕ)))‖ := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun l hl hld ↦ ?_
      have hln : l < n + 1 := Finset.mem_range.mp hl
      have hge : min n d + 1 ≤ l := not_lt.mp fun hlt ↦ hld (Finset.mem_range.mpr hlt)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        ((hdeg i.castSucc).trans_lt (by omega)), zero_mul, norm_zero]
    rw [hsub_i]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by positivity
    have h2 : (((n - l + (i : ℕ)).descFactorial (i : ℕ) : ℕ) : ℝ) ≤
        ((n + m).descFactorial m : ℝ) / ((n + m : ℕ) : ℝ) := by
      rw [le_div_iff₀ hnm_pos, mul_comm]
      exact_mod_cast nat_mul_descFactorial_le_descFactorial i.isLt n l
    calc
      ‖(q i.castSucc).coeff l‖ *
          ((((n - l + (i : ℕ)).descFactorial (i : ℕ) : ℕ) : ℝ) * ‖c (n - l + (i : ℕ))‖)
        ≤ B * ((((n + m).descFactorial m : ℝ) / ((n + m : ℕ) : ℝ)) *
            ‖c (n - l + (i : ℕ))‖) :=
          mul_le_mul (hcoeff_le i.castSucc l)
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity) hB.le
      _ = (((n + m).descFactorial m : ℝ) / ((n + m : ℕ) : ℝ)) * B *
            ‖c (n - l + (i : ℕ))‖ := by ring
  have hpos_prod : 0 < η * ((n + m).descFactorial m : ℝ) := mul_pos hη hdf_pos
  rw [← mul_le_mul_iff_right₀ hpos_prod]
  have htri : ‖(q (Fin.last m)).coeff 0 *
        (((n + m).descFactorial m : ℂ) * c (n + m))‖ ≤
      ‖∑ l ∈ Finset.range n, (q (Fin.last m)).coeff (l + 1) *
        (((n - (l + 1) + m).descFactorial m : ℂ) * c (n - (l + 1) + m))‖ +
      ‖∑ i : Fin m, ∑ l ∈ Finset.range (n + 1), (q i.castSucc).coeff l *
        (((n - l + (i : ℕ)).descFactorial (i : ℕ) : ℂ) * c (n - l + (i : ℕ)))‖ := by
    rw [hiso, norm_neg]; exact norm_add_le _ _
  refine (hnorm_lhs.trans (htri.trans (add_le_add hnorm_top hnorm_low))).trans (le_of_eq ?_)
  have hnm_ne : ((n + m : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hη.ne', hnm_ne]

private theorem radius_ge_of_uniform_ode_bounds {m d : ℕ} (hm : 1 ≤ m) {η B : ℝ}
    (hη : 0 < η) (hB : 0 < B) {c : ℕ → ℂ} {q : Fin (m + 1) → ℂ[X]}
    (hdeg : ∀ i, (q i).natDegree ≤ d)
    (hcoeff_le : ∀ i l, ‖(q i).coeff l‖ ≤ B)
    (hlead_ge : η ≤ ‖(q (Fin.last m)).coeff 0‖)
    (hode : ∑ i : Fin (m + 1), (q i : ℂ⟦X⟧) * (d⁄dX)^[i] (mk c) = 0) :
    let ρ : ℝ := min 1 (η / (2 * B * ((d + 1 : ℕ) : ℝ)))
    ENNReal.ofReal ρ ≤ (mk c).radius := by
  intro ρ
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hρ_le_one : ρ ≤ 1 := min_le_left _ _
  have hρ_bound : ρ ≤ η / (2 * B * ((d + 1 : ℕ) : ℝ)) := min_le_right _ _
  have htop_sum : ∑ l ∈ Finset.Icc 1 d, (B / η) * ρ ^ l ≤ 1 / 2 := by
    have h1 : ∑ l ∈ Finset.Icc 1 d, (B / η) * ρ ^ l ≤ ∑ _l ∈ Finset.Icc 1 d, (B / η) * ρ :=
      Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left
        (pow_le_of_le_one hρ_pos.le hρ_le_one (by have := (Finset.mem_Icc.mp hl).1; omega))
        (by positivity)
    rw [Finset.sum_const, Nat.card_Icc, show d + 1 - 1 = d by omega, nsmul_eq_mul] at h1
    have h2 : (d : ℝ) * ((B / η) * ρ) ≤ ((d + 1 : ℕ) : ℝ) * ((B / η) * ρ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ d) (by positivity)
    have h3 : ((d + 1 : ℕ) : ℝ) * ((B / η) * ρ) ≤
        ((d + 1 : ℕ) : ℝ) * ((B / η) * (η / (2 * B * ((d + 1 : ℕ) : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ_bound (by positivity)) (by positivity)
    have h4 : ((d + 1 : ℕ) * ((B / η) * (η / (2 * B * ((d + 1 : ℕ) : ℝ))))) = 1 / 2 := by
      have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hη.ne', hB.ne', hd1]
    linarith
  let C_low : ℝ := ∑ i : Fin m, ∑ l ∈ Finset.range (d + 1), (B / η) * ρ ^ (m - (i : ℕ) + l)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C_low)
  let A : ℝ := ∑ k ∈ Finset.range (N₀ + m), ‖c k‖ * ρ ^ k
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hbound : ∀ K : ℕ, ‖c K‖ * ρ ^ K ≤ A := by
    intro K
    induction K using Nat.strong_induction_on with
    | ind K ih =>
      by_cases hK : K < N₀ + m
      · exact Finset.single_le_sum (f := fun k ↦ ‖c k‖ * ρ ^ k)
          (fun k _ ↦ by positivity) (Finset.mem_range.mpr hK)
      · push Not at hK
        obtain ⟨n, rfl⟩ : ∃ n, K = n + m := ⟨K - m, by omega⟩
        have hnN₀ : N₀ ≤ n := by omega
        have hdiv := norm_coeff_ode_step hm hη hB hdeg hcoeff_le hlead_ge hode n
        have hmul_ρ := mul_le_mul_of_nonneg_right hdiv (pow_nonneg hρ_pos.le (n + m))
        have hpart1 : ((B / η) * ∑ l ∈ Finset.Icc 1 (min n d), ‖c (n - l + m)‖) *
              ρ ^ (n + m) ≤ A * (1 / 2) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          have hstep : ∑ l ∈ Finset.Icc 1 (min n d),
                (B / η) * ‖c (n - l + m)‖ * ρ ^ (n + m) ≤
              ∑ l ∈ Finset.Icc 1 (min n d), A * ((B / η) * ρ ^ l) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            obtain ⟨hl1, hlm⟩ := Finset.mem_Icc.mp hl
            have hln : l ≤ n := hlm.trans (min_le_left n d)
            rw [show n + m = (n - l + m) + l by omega, pow_add]
            calc
              (B / η) * ‖c (n - l + m)‖ * (ρ ^ (n - l + m) * ρ ^ l)
                = (‖c (n - l + m)‖ * ρ ^ (n - l + m)) * ((B / η) * ρ ^ l) := by ring
              _ ≤ A * ((B / η) * ρ ^ l) :=
                  mul_le_mul_of_nonneg_right (ih _ (by omega)) (by positivity)
          refine hstep.trans ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (min_le_right n d)) fun _ _ _ ↦ by positivity).trans
              htop_sum) hA_nonneg
        have hpart2 : (1 / ((n + m : ℕ) : ℝ)) * (B / η) *
              (∑ i : Fin m, ∑ l ∈ Finset.range (min n d + 1), ‖c (n - l + (i : ℕ))‖) *
              ρ ^ (n + m) ≤ A * (1 / 2) := by
          have hinner : (B / η) *
                (∑ i : Fin m, ∑ l ∈ Finset.range (min n d + 1), ‖c (n - l + (i : ℕ))‖) *
                ρ ^ (n + m) ≤ A * C_low := by
            rw [Finset.mul_sum, Finset.sum_mul]
            have hstep : ∑ i : Fin m, ((B / η) *
                  ∑ l ∈ Finset.range (min n d + 1), ‖c (n - l + (i : ℕ))‖) * ρ ^ (n + m) ≤
                ∑ i : Fin m, A * ∑ l ∈ Finset.range (d + 1),
                  (B / η) * ρ ^ (m - (i : ℕ) + l) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              refine (Finset.sum_le_sum fun l hl ↦ ?_).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                  fun _ _ _ ↦ by positivity)
              have hlt := Finset.mem_range.mp hl
              have hi_lt : (i : ℕ) < m := i.isLt
              rw [show n + m = (n - l + (i : ℕ)) + (m - (i : ℕ) + l) by omega, pow_add]
              calc
                (B / η) * ‖c (n - l + (i : ℕ))‖ *
                    (ρ ^ (n - l + (i : ℕ)) * ρ ^ (m - (i : ℕ) + l))
                  = (‖c (n - l + (i : ℕ))‖ * ρ ^ (n - l + (i : ℕ))) *
                      ((B / η) * ρ ^ (m - (i : ℕ) + l)) := by ring
                _ ≤ A * ((B / η) * ρ ^ (m - (i : ℕ) + l)) :=
                    mul_le_mul_of_nonneg_right (ih _ (by omega)) (by positivity)
            simpa only [C_low, Finset.mul_sum] using hstep
          have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by positivity
          have hC_div : (1 / ((n + m : ℕ) : ℝ)) * C_low ≤ 1 / 2 := by
            have hlt : 2 * C_low < ((n + m : ℕ) : ℝ) :=
              hN₀.trans_le (by exact_mod_cast (hnN₀.trans (Nat.le_add_right n m)))
            rw [one_div, inv_mul_le_iff₀ hnm_pos]; linarith
          calc
            (1 / ((n + m : ℕ) : ℝ)) * (B / η) *
                (∑ i : Fin m, ∑ l ∈ Finset.range (min n d + 1), ‖c (n - l + (i : ℕ))‖) *
                ρ ^ (n + m)
              = (1 / ((n + m : ℕ) : ℝ)) *
                  ((B / η) * (∑ i : Fin m, ∑ l ∈ Finset.range (min n d + 1),
                    ‖c (n - l + (i : ℕ))‖) * ρ ^ (n + m)) := by ring
            _ ≤ (1 / ((n + m : ℕ) : ℝ)) * (A * C_low) :=
                mul_le_mul_of_nonneg_left hinner (by positivity)
            _ = A * ((1 / ((n + m : ℕ) : ℝ)) * C_low) := by ring
            _ ≤ A * (1 / 2) := mul_le_mul_of_nonneg_left hC_div hA_nonneg
        rw [add_mul] at hmul_ρ
        linarith
  let ρ_nn : ℝ≥0 := ⟨ρ, hρ_pos.le⟩
  have hrad := le_radius_of_bound (f := mk c) A (r := ρ_nn) fun K ↦ by
    simp only [ρ_nn, coeff_mk]
    exact hbound K
  rwa [ENNReal.ofReal_eq_coe_nnreal hρ_pos.le]

private theorem exists_annulus_bounds_of_no_sphere_root {R : ℝ} (hR : 0 < R)
    {m : ℕ} (P : Fin (m + 1) → ℂ[X])
    (hnoroot : ∀ α : ℂ, ‖α‖ = R → (P (Fin.last m)).eval α ≠ 0) :
    ∃ (δ η B : ℝ), δ ∈ Set.Ioo 0 (R / 2) ∧ 0 < η ∧ 0 < B ∧
      ∀ z₁ : ℂ, R - δ ≤ ‖z₁‖ → ‖z₁‖ ≤ R →
        η ≤ ‖(P (Fin.last m)).eval z₁‖ ∧
          ∀ (i : Fin (m + 1)) (l : ℕ), ‖(Polynomial.taylor z₁ (P i)).coeff l‖ ≤ B := by
  have hsphere_ne : (Metric.sphere (0 : ℂ) R).Nonempty :=
    ⟨(R : ℂ), by simp [Real.norm_of_nonneg hR.le]⟩
  have hcont_lead : Continuous fun z : ℂ ↦ ‖(P (Fin.last m)).eval z‖ :=
    (P (Fin.last m)).continuous.norm
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    (isCompact_sphere (0 : ℂ) R).exists_isMinOn hsphere_ne hcont_lead.continuousOn
  let η₀ : ℝ := ‖(P (Fin.last m)).eval z₀‖
  have hη₀_pos : 0 < η₀ := norm_pos_iff.mpr (hnoroot z₀ (by simpa using hz₀_mem))
  let η : ℝ := η₀ / 2
  have hη_def : η = η₀ / 2 := rfl
  have hη_pos : 0 < η := half_pos hη₀_pos
  let K_bad : Set ℂ :=
    Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | ‖(P (Fin.last m)).eval z‖ ≤ η}
  obtain ⟨δ, hδ_mem, hδ_ann⟩ : ∃ δ ∈ Set.Ioo (0 : ℝ) (R / 2),
      ∀ z₁ : ℂ, R - δ ≤ ‖z₁‖ → ‖z₁‖ ≤ R → η ≤ ‖(P (Fin.last m)).eval z₁‖ := by
    by_cases hK_ne : K_bad.Nonempty
    · have hK_comp : IsCompact K_bad :=
        (isCompact_closedBall (0 : ℂ) R).inter_right (isClosed_le hcont_lead continuous_const)
      obtain ⟨z_max, hz_max_mem, hz_max⟩ :=
        hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
      have hz_max_le : ‖z_max‖ ≤ R := by simpa using hz_max_mem.1
      have hz_max_ne : ‖z_max‖ ≠ R := fun heq ↦ by
        have hge : η₀ ≤ ‖(P (Fin.last m)).eval z_max‖ := hz₀_min (by simpa using heq)
        have hle : ‖(P (Fin.last m)).eval z_max‖ ≤ η := hz_max_mem.2
        linarith
      have hz_max_lt : ‖z_max‖ < R := lt_of_le_of_ne hz_max_le hz_max_ne
      let δ : ℝ := min (R / 3) ((R - ‖z_max‖) / 2)
      refine ⟨δ, ⟨lt_min (by linarith) (by linarith),
        (min_le_left _ _).trans_lt (by linarith)⟩, fun z₁ hz₁_lo hz₁_hi ↦ ?_⟩
      by_contra hlt; push Not at hlt
      have hle_max : ‖z₁‖ ≤ ‖z_max‖ := hz_max ⟨by simpa using hz₁_hi, hlt.le⟩
      have hδ_le2 : δ ≤ (R - ‖z_max‖) / 2 := min_le_right _ _
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
      refine ⟨R / 3, ⟨by linarith, by linarith⟩, fun z₁ _ hz₁_hi ↦ ?_⟩
      by_contra hlt; push Not at hlt
      have hz₁_bad : z₁ ∈ K_bad := ⟨by simpa using hz₁_hi, hlt.le⟩
      rw [hK_ne] at hz₁_bad; exact hz₁_bad
  let d : ℕ := Finset.univ.sup fun i : Fin (m + 1) ↦ (P i).natDegree
  choose B_fn hB_fn using fun x : Fin (m + 1) × Fin (d + 1) ↦
    (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      (Polynomial.hasseDeriv (x.2 : ℕ) (P x.1)).continuous.continuousOn
  let B : ℝ := 1 + ∑ x : Fin (m + 1) × Fin (d + 1), max 0 (B_fn x)
  have hB_pos : 0 < B := by
    have hsum_nn : 0 ≤ ∑ x : Fin (m + 1) × Fin (d + 1), max 0 (B_fn x) :=
      Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
    linarith
  refine ⟨δ, η, B, hδ_mem, hη_pos, hB_pos, fun z₁ hz₁_lo hz₁_hi ↦ ⟨hδ_ann z₁ hz₁_lo hz₁_hi, ?_⟩⟩
  intro i l
  by_cases hld : l ≤ d
  · rw [Polynomial.taylor_coeff]
    let idx : Fin (m + 1) × Fin (d + 1) := (i, ⟨l, Nat.lt_succ_of_le hld⟩)
    have h1 : ‖(Polynomial.hasseDeriv l (P i)).eval z₁‖ ≤ B_fn idx :=
      hB_fn idx z₁ (by simpa using hz₁_hi)
    have h2 : B_fn idx ≤ max 0 (B_fn idx) := le_max_right _ _
    have h3 : max 0 (B_fn idx) ≤ ∑ x : Fin (m + 1) × Fin (d + 1), max 0 (B_fn x) :=
      Finset.single_le_sum (fun x _ ↦ le_max_left 0 (B_fn x)) (Finset.mem_univ idx)
    have hB_def : B = 1 + ∑ x : Fin (m + 1) × Fin (d + 1), max 0 (B_fn x) := rfl
    linarith
  · push Not at hld
    have hdeg_lt : (Polynomial.taylor z₁ (P i)).natDegree < l := by
      rw [Polynomial.natDegree_taylor]
      exact (Finset.le_sup (f := fun j : Fin (m + 1) ↦ (P j).natDegree)
        (Finset.mem_univ i)).trans_lt hld
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, norm_zero]
    exact hB_pos.le

private theorem false_of_uniform_taylor_radius_on_sphere {F : ℂ⟦X⟧} {R ρ ε : ℝ}
    (hF : F.HasConvergenceRadius R) (hρ_pos : 0 < ρ) (hε_pos : 0 < ε)
    (hε_R : ε ≤ R / 4) (hε_ρ : ε ≤ ρ / 8)
    (hrad_sphere : ∀ w : ℂ, ‖w‖ = R - ε →
      ENNReal.ofReal ρ ≤
        (FormalMultilinearSeries.ofScalars ℂ fun k ↦
          iteratedDeriv k F.evalSeries w / (k.factorial : ℂ)).radius) :
    False := by
  have hR : 0 < R := hF.pos
  let r₁ : ℝ := R - ε
  have hr₁_def : r₁ = R - ε := rfl
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₁_lt_R : r₁ < R := by linarith
  let g : ℂ → ℂ := F.evalSeries
  let p_at : ℂ → FormalMultilinearSeries ℂ ℂ ℂ := fun w ↦
    FormalMultilinearSeries.ofScalars ℂ fun k ↦ iteratedDeriv k g w / (k.factorial : ℂ)
  let h_at : ℂ → ℂ → ℂ := fun w z ↦ (p_at w).sum (z - w)
  have hana_h : ∀ w : ℂ, ‖w‖ = r₁ → AnalyticOnNhd ℂ (h_at w) (Metric.ball w ρ) := fun w hw ↦ by
    have h1 : AnalyticOnNhd ℂ (h_at w) (Metric.eball w (p_at w).radius) := by
      simpa [h_at] using (p_at w).analyticOnNhd.comp_sub w
    refine h1.mono fun z hz ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [Metric.mem_eball, eDist_eq_eNorm_sub, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
      coe_nnNorm]
    exact ((ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hz).trans_le (hrad_sphere w hw)
  have heq_on_inter : ∀ w : ℂ, ‖w‖ = r₁ →
      ∀ z ∈ Metric.ball (0 : ℂ) R ∩ Metric.ball w ρ, h_at w z = g z := fun w hw ↦ by
    let U : Set ℂ := Metric.ball (0 : ℂ) R ∩ Metric.ball w ρ
    have hU_pre : IsPreconnected U :=
      ((convex_ball (0 : ℂ) R).inter (convex_ball w ρ)).isPreconnected
    have hw_U : w ∈ U :=
      ⟨by simpa [Metric.mem_ball] using hw.trans_lt hr₁_lt_R, Metric.mem_ball_self hρ_pos⟩
    have hev : h_at w =ᶠ[𝓝 w] g := by
      obtain ⟨r₀, hr₀⟩ := (hF.analyticOnNhd_ball w
        (by simpa [Metric.mem_ball] using hw.trans_lt hr₁_lt_R)).hasFPowerSeriesAt
      have hp_pos : 0 < (p_at w).radius :=
        (ENNReal.ofReal_pos.mpr hρ_pos).trans_le (hrad_sphere w hw)
      have hh_ser : HasFPowerSeriesOnBall (h_at w) (p_at w) w (p_at w).radius := by
        simpa [h_at] using ((p_at w).hasFPowerSeriesOnBall hp_pos).comp_sub w
      have huniq := hr₀.unique (hh_ser.mono hr₀.r_pos hr₀.r_le)
      filter_upwards [Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hr₀.r_pos)] with z hz
      exact (huniq hz).symm
    exact ((hana_h w hw).mono Set.inter_subset_right).eqOn_of_preconnected_of_eventuallyEq
      (hF.analyticOnNhd_ball.mono Set.inter_subset_left) hU_pre hw_U hev
  have heq_overlap : ∀ w₁ w₂ : ℂ, ‖w₁‖ = r₁ → ‖w₂‖ = r₁ →
      ∀ z ∈ Metric.ball w₁ (ρ / 2) ∩ Metric.ball w₂ (ρ / 2), h_at w₁ z = h_at w₂ z := by
    intro w₁ w₂ hw₁ hw₂ z ⟨hz₁, hz₂⟩
    have hw_dist : ‖w₁ - w₂‖ < ρ := by
      have d1 : ‖z - w₁‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz₁
      have d2 : ‖z - w₂‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz₂
      calc
        ‖w₁ - w₂‖ = ‖(z - w₂) - (z - w₁)‖ := by ring_nf
        _ ≤ ‖z - w₂‖ + ‖z - w₁‖ := norm_sub_le _ _
        _ < ρ / 2 + ρ / 2 := add_lt_add d2 d1
        _ = ρ := add_halves ρ
    let m₀ : ℂ := (w₁ + w₂) / 2
    have hm₀_w₁ : m₀ ∈ Metric.ball w₁ ρ := by
      rw [Metric.mem_ball, dist_eq_norm, show m₀ - w₁ = -(w₁ - w₂) / 2 by simp [m₀]; ring,
        norm_div, norm_neg, Complex.norm_ofNat]
      linarith
    have hm₀_w₂ : m₀ ∈ Metric.ball w₂ ρ := by
      rw [Metric.mem_ball, dist_eq_norm, show m₀ - w₂ = (w₁ - w₂) / 2 by simp [m₀]; ring,
        norm_div, Complex.norm_ofNat]
      linarith
    have hm₀_R : m₀ ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]
      calc
        ‖m₀‖ = ‖w₁ + w₂‖ / 2 := by simp [m₀]
        _ ≤ (‖w₁‖ + ‖w₂‖) / 2 := div_le_div_of_nonneg_right (norm_add_le w₁ w₂) (by norm_num)
        _ = r₁ := by rw [hw₁, hw₂]; ring
        _ < R := hr₁_lt_R
    let V : Set ℂ := Metric.ball w₁ ρ ∩ Metric.ball w₂ ρ
    have hV_pre : IsPreconnected V :=
      ((convex_ball w₁ ρ).inter (convex_ball w₂ ρ)).isPreconnected
    have hz_V : z ∈ V :=
      ⟨Metric.ball_subset_ball (by linarith) hz₁, Metric.ball_subset_ball (by linarith) hz₂⟩
    have hev_m₀ : h_at w₁ =ᶠ[𝓝 m₀] h_at w₂ := by
      have hopen : IsOpen (Metric.ball (0 : ℂ) R ∩ V) :=
        Metric.isOpen_ball.inter (Metric.isOpen_ball.inter Metric.isOpen_ball)
      filter_upwards [hopen.mem_nhds ⟨hm₀_R, hm₀_w₁, hm₀_w₂⟩] with u ⟨huR, hu₁, hu₂⟩
      rw [heq_on_inter w₁ hw₁ u ⟨huR, hu₁⟩, heq_on_inter w₂ hw₂ u ⟨huR, hu₂⟩]
    exact ((hana_h w₁ hw₁).mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      ((hana_h w₂ hw₂).mono Set.inter_subset_right) hV_pre ⟨hm₀_w₁, hm₀_w₂⟩ hev_m₀ hz_V
  let proj : ℂ → ℂ := fun z ↦ ((r₁ / ‖z‖ : ℝ) : ℂ) * z
  have hproj_sphere : ∀ z : ℂ, R ≤ ‖z‖ → ‖proj z‖ = r₁ := fun z hz ↦ by
    have hz_pos : 0 < ‖z‖ := hR.trans_le hz
    simp only [proj, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hr₁_pos hz_pos).le]
    exact div_mul_cancel₀ r₁ hz_pos.ne'
  have hproj_dist : ∀ z : ℂ, R ≤ ‖z‖ → ‖z‖ < R + ε → z ∈ Metric.ball (proj z) (ρ / 2) := by
    intro z hz_lo hz_hi
    have hz_pos : 0 < ‖z‖ := hR.trans_le hz_lo
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - proj z = (((‖z‖ - r₁) / ‖z‖ : ℝ) : ℂ) * z := by
      simp only [proj]
      have hzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
      push_cast; field_simp [hzC]
    rw [hsub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (by linarith) hz_pos.le), div_mul_cancel₀ _ hz_pos.ne']
    linarith
  let g_ext : ℂ → ℂ := fun z ↦ if ‖z‖ < R then g z else h_at (proj z) z
  have hg_ext_eq_h : ∀ w : ℂ, ‖w‖ = r₁ →
      ∀ z ∈ Metric.ball w (ρ / 2) ∩ Metric.ball (0 : ℂ) (R + ε), g_ext z = h_at w z := by
    intro w hw z ⟨hz_w, hz_Rε⟩
    dsimp only [g_ext]
    split_ifs with hz_lt
    · exact (heq_on_inter w hw z ⟨by simpa [Metric.mem_ball] using hz_lt,
        Metric.ball_subset_ball (by linarith) hz_w⟩).symm
    · push Not at hz_lt
      exact heq_overlap (proj z) w (hproj_sphere z hz_lt) hw z
        ⟨hproj_dist z hz_lt (by simpa [Metric.mem_ball] using hz_Rε), hz_w⟩
  have hg_ext_ana : AnalyticOnNhd ℂ g_ext (Metric.ball (0 : ℂ) (R + ε)) := by
    intro z₀ hz₀
    have hz₀_hi : ‖z₀‖ < R + ε := by simpa [Metric.mem_ball] using hz₀
    by_cases hz₀_lt : ‖z₀‖ < R
    · refine (hF.analyticOnNhd_ball z₀ (by simpa [Metric.mem_ball] using hz₀_lt)).congr ?_
      filter_upwards [(Metric.isOpen_ball (x := (0 : ℂ)) (ε := R)).mem_nhds
        (by simpa [Metric.mem_ball] using hz₀_lt)] with z hz
      have hz' : ‖z‖ < R := by simpa [Metric.mem_ball] using hz
      simp only [g_ext, g, hz', ↓reduceIte]
    · push Not at hz₀_lt
      let w₀ := proj z₀
      have hw₀ : ‖w₀‖ = r₁ := hproj_sphere z₀ hz₀_lt
      have hz₀_w₀ : z₀ ∈ Metric.ball w₀ (ρ / 2) := hproj_dist z₀ hz₀_lt hz₀_hi
      refine (hana_h w₀ hw₀ z₀ (Metric.ball_subset_ball (by linarith) hz₀_w₀)).congr ?_
      have hopen : IsOpen (Metric.ball w₀ (ρ / 2) ∩ Metric.ball (0 : ℂ) (R + ε)) :=
        Metric.isOpen_ball.inter Metric.isOpen_ball
      filter_upwards [hopen.mem_nhds ⟨hz₀_w₀, hz₀⟩] with z hz
      exact (hg_ext_eq_h w₀ hw₀ z hz).symm
  let R' : ℝ≥0 := ⟨R + ε / 2, by linarith⟩
  have hR'_pos : (0 : ℝ≥0) < R' := by change (0 : ℝ) < R + ε / 2; linarith
  have hdiff_cl : DifferentiableOn ℂ g_ext (Metric.closedBall (0 : ℂ) R') :=
    hg_ext_ana.differentiableOn.mono fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]
      change ‖z‖ ≤ R + ε / 2 at hz
      linarith
  have hcauchy := hdiff_cl.hasFPowerSeriesOnBall hR'_pos
  have hev0 : F.evalSeries =ᶠ[𝓝 (0 : ℂ)] g_ext := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with z hz
    have hz_lt : ‖z‖ < R := by simpa [Metric.mem_ball] using hz
    simp only [g_ext, g, hz_lt, ↓reduceIte]
  have hp_eq := HasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    hF.hasFPowerSeriesOnBall.hasFPowerSeriesAt hcauchy.hasFPowerSeriesAt hev0
  have hle_rad : (R' : ℝ≥0∞) ≤ F.radius := by
    rw [radius_eq_radius_ofScalars ℂ F, hp_eq]; exact hcauchy.r_le
  rw [hF.radius_eq, ← ENNReal.ofReal_coe_nnreal] at hle_rad
  have hle_real : (R' : ℝ) ≤ R := (ENNReal.ofReal_le_ofReal_iff hR.le).mp hle_rad
  change R + ε / 2 ≤ R at hle_real
  linarith

end AnalyticODEHelpers

section MainRadiusTheorems

/-- **Boundary singularity of linear polynomial ODEs on the circle of convergence.** If `F : ℂ⟦X⟧`
has finite positive convergence radius `R` and satisfies a linear differential equation
`∑ i : Fin (m + 1), P i • (d⁄dX)^[i] F = 0` with `P : Fin (m + 1) → ℂ[X]` and
`P (Fin.last m) ≠ 0`, then `1 ≤ m` and the leading polynomial `P (Fin.last m)` has at least one
complex root `α` on the circle of convergence `‖α‖ = R`. -/
theorem exists_root_norm_eq_of_ode_of_hasConvergenceRadius {F : ℂ⟦X⟧} {R : ℝ}
    (hF : F.HasConvergenceRadius R) {m : ℕ} {P : Fin (m + 1) → ℂ[X]}
    (hPm : P (Fin.last m) ≠ 0) (hode : ∑ i : Fin (m + 1), P i • (d⁄dX)^[i] F = 0) :
    1 ≤ m ∧ ∃ α : ℂ, ‖α‖ = R ∧ (P (Fin.last m)).eval α = 0 := by
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    rw [Fin.sum_univ_one] at hode
    have hd0 : (d⁄dX)^[(0 : Fin 1)] F = F := rfl
    rw [hd0, complex_poly_smul_eq] at hode
    rcases mul_eq_zero.mp hode with hp0 | hF0
    · exact hPm (Polynomial.coe_injective ℂ (by simpa using hp0))
    · have hrad_top : F.radius = ⊤ := by simp [hF0]
      exact ENNReal.ofReal_ne_top (hF.radius_eq ▸ hrad_top)
  refine ⟨hm, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨δ, η, B, ⟨hδ_pos, _⟩, hη_pos, hB_pos, hann⟩ :=
    exists_annulus_bounds_of_no_sphere_root hF.pos P hno
  let d : ℕ := Finset.univ.sup fun i : Fin (m + 1) ↦ (P i).natDegree
  let ρ : ℝ := min 1 (η / (2 * B * ((d + 1 : ℕ) : ℝ)))
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (by positivity)
  let ε : ℝ := min (R / 4) (min (δ / 2) (ρ / 8))
  have hε_pos : 0 < ε := lt_min (by linarith [hF.pos]) (lt_min (by linarith) (by linarith))
  have hε_R : ε ≤ R / 4 := min_le_left _ _
  have hε_δ : ε ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_ρ : ε ≤ ρ / 8 := (min_le_right _ _).trans (min_le_right _ _)
  refine false_of_uniform_taylor_radius_on_sphere hF hρ_pos hε_pos hε_R hε_ρ fun w hw ↦ ?_
  have hw_lt : ‖w‖ < R := by linarith
  have hw_lo : R - δ ≤ ‖w‖ := by linarith
  obtain ⟨hlead_w, hcoeff_w⟩ := hann w hw_lo hw_lt.le
  have hdeg_w : ∀ i : Fin (m + 1), (Polynomial.taylor w (P i)).natDegree ≤ d := fun i ↦ by
    rw [Polynomial.natDegree_taylor]
    exact Finset.le_sup (f := fun j : Fin (m + 1) ↦ (P j).natDegree) (Finset.mem_univ i)
  have hlead_w' : η ≤ ‖(Polynomial.taylor w (P (Fin.last m))).coeff 0‖ := by
    rwa [Polynomial.taylor_coeff_zero]
  have hrad_mk := radius_ge_of_uniform_ode_bounds hm hη_pos hB_pos hdeg_w hcoeff_w
    hlead_w' (taylorSeries_ode_eq_zero hF hode hw_lt)
  rw [radius_eq_radius_ofScalars ℂ] at hrad_mk
  have hc_eq :
      (fun n ↦ coeff n (mk fun k ↦ iteratedDeriv k F.evalSeries w / (k.factorial : ℂ))) =
        fun k ↦ iteratedDeriv k F.evalSeries w / (k.factorial : ℂ) :=
    funext fun n ↦ coeff_mk n _
  simpa [hc_eq, ρ, d] using hrad_mk

/-- If `f : ℚ⟦X⟧` is D-finite over `ℚ` and its complex image `f.map (algebraMap ℚ ℂ)` has finite
positive convergence radius `R`, then `f` satisfies a polynomial linear ODE over `ℚ[X]` whose
nonzero leading polynomial has a root `α : ℂ` of norm `‖α‖ = R`. -/
theorem IsDFinite.exists_root_norm_eq_of_hasConvergenceRadius {f : ℚ⟦X⟧} {R : ℝ}
    (hf : IsDFinite ℚ f) (hfR : (f.map (algebraMap ℚ ℂ)).HasConvergenceRadius R) :
    ∃ (m : ℕ) (p : Fin (m + 1) → ℚ[X]), p (Fin.last m) ≠ 0 ∧
      ∑ i : Fin (m + 1), p i • (d⁄dX)^[i] f = 0 ∧
      ∃ α : ℂ, ‖α‖ = R ∧ Polynomial.aeval α (p (Fin.last m)) = 0 := by
  obtain ⟨m, p, hpm, hode⟩ := isDFinite_def.mp hf
  let P : Fin (m + 1) → ℂ[X] := fun i ↦ (p i).map (algebraMap ℚ ℂ)
  have hPm : P (Fin.last m) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hpm
  have hode_C : ∑ i : Fin (m + 1), P i • (d⁄dX)^[i] (f.map (algebraMap ℚ ℂ)) = 0 := by
    have hmap := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) hode
    rw [map_zero, map_sum] at hmap
    rw [← hmap]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiter : ∀ k : ℕ,
        (d⁄dX)^[k] (f.map (algebraMap ℚ ℂ)) = ((d⁄dX)^[k] f).map (algebraMap ℚ ℂ) := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_map]
    rw [complex_poly_smul_eq, Algebra.smul_def, map_mul, hiter i]
    congr 1
    rw [algebraMap_apply', show algebraMap ℚ ℚ = RingHom.id ℚ from rfl, map_id]
    exact Polynomial.polynomial_map_coe
  obtain ⟨_, α, hα_norm, hα_eval⟩ :=
    exists_root_norm_eq_of_ode_of_hasConvergenceRadius hfR hPm hode_C
  refine ⟨m, p, hpm, hode, α, hα_norm, ?_⟩
  rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

/-- If `f : ℚ⟦X⟧` has complex image `f.map (algebraMap ℚ ℂ)` that is D-finite over `ℂ` and has
finite positive convergence radius `R`, then `f` satisfies a polynomial linear ODE over `ℚ[X]`
whose nonzero leading polynomial has a root `α : ℂ` of norm `‖α‖ = R`. -/
theorem exists_root_norm_eq_of_isDFinite_of_hasConvergenceRadius {f : ℚ⟦X⟧} {R : ℝ}
    (hf : IsDFinite ℂ (f.map (algebraMap ℚ ℂ)))
    (hfR : (f.map (algebraMap ℚ ℂ)).HasConvergenceRadius R) :
    ∃ (m : ℕ) (p : Fin (m + 1) → ℚ[X]), p (Fin.last m) ≠ 0 ∧
      ∑ i : Fin (m + 1), p i • (d⁄dX)^[i] f = 0 ∧
      ∃ α : ℂ, ‖α‖ = R ∧ Polynomial.aeval α (p (Fin.last m)) = 0 :=
  ((isDFinite_map_iff (algebraMap ℚ ℂ) f).mp hf).exists_root_norm_eq_of_hasConvergenceRadius hfR

/-- **Algebraicity of the convergence radius of a D-finite rational power series (`ℚ` form).** If
`f : ℚ⟦X⟧` is D-finite over `ℚ` and `(f.map (algebraMap ℚ ℂ)).HasConvergenceRadius R`, then `R` is
algebraic over `ℚ`. -/
theorem IsDFinite.isAlgebraic_rat_of_hasConvergenceRadius {f : ℚ⟦X⟧} {R : ℝ}
    (hf : IsDFinite ℚ f) (hfR : (f.map (algebraMap ℚ ℂ)).HasConvergenceRadius R) :
    IsAlgebraic ℚ R := by
  obtain ⟨m, p, hpm, _, α, hα_norm, hα_root⟩ :=
    hf.exists_root_norm_eq_of_hasConvergenceRadius hfR
  have hα_alg : IsAlgebraic ℚ α := ⟨p (Fin.last m), hpm, hα_root⟩
  have hconj_alg : IsAlgebraic ℚ (starRingEnd ℂ α) :=
    hα_alg.algHom ((Complex.conjAe : ℂ →ₐ[ℝ] ℂ).restrictScalars ℚ)
  have hprod : α * starRingEnd ℂ α = ((R ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', hα_norm]; norm_cast
  have hR2_C : IsAlgebraic ℚ ((R ^ 2 : ℝ) : ℂ) := hprod ▸ hα_alg.mul hconj_alg
  have hR2 : IsAlgebraic ℚ (R ^ 2) :=
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ) Complex.ofReal_injective).mp hR2_C
  exact IsAlgebraic.of_pow two_pos hR2

/-- **Algebraicity of the convergence radius of a D-finite rational power series (`ℂ` form).** If
`f : ℚ⟦X⟧` satisfies `IsDFinite ℂ (f.map (algebraMap ℚ ℂ))` and
`(f.map (algebraMap ℚ ℂ)).HasConvergenceRadius R`, then `R` is algebraic over `ℚ`. -/
theorem isAlgebraic_rat_of_isDFinite_of_hasConvergenceRadius {f : ℚ⟦X⟧} {R : ℝ}
    (hf : IsDFinite ℂ (f.map (algebraMap ℚ ℂ)))
    (hfR : (f.map (algebraMap ℚ ℂ)).HasConvergenceRadius R) :
    IsAlgebraic ℚ R :=
  ((isDFinite_map_iff (algebraMap ℚ ℂ) f).mp hf).isAlgebraic_rat_of_hasConvergenceRadius hfR

/-- **Radius-equality form of convergence-radius algebraicity.** If `f : ℚ⟦X⟧` satisfies
`IsDFinite ℂ (f.map (algebraMap ℚ ℂ))`, `0 < R`, and
`(f.map (algebraMap ℚ ℂ)).radius = ENNReal.ofReal R`, then `R` is algebraic over `ℚ`. -/
theorem isAlgebraic_rat_of_isDFinite_of_radius_eq {f : ℚ⟦X⟧} {R : ℝ}
    (hf : IsDFinite ℂ (f.map (algebraMap ℚ ℂ))) (hR : 0 < R)
    (hrad : (f.map (algebraMap ℚ ℂ)).radius = ENNReal.ofReal R) :
    IsAlgebraic ℚ R :=
  isAlgebraic_rat_of_isDFinite_of_hasConvergenceRadius hf
    (hasConvergenceRadius_iff_radius_eq.mpr ⟨hR, hrad⟩)

end MainRadiusTheorems

/-! ### Part 3: Positive benchmark and hypothesis-sharpness witnesses -/

section Witnesses

/-- Positive rational benchmark: the geometric power series `(1 - 2 X)⁻¹ = ∑ 2ⁿ Xⁿ ∈ ℚ⟦X⟧`, which
is D-finite over `ℚ` and has finite algebraic convergence radius `1 / 2`. -/
noncomputable def ratTwoGeomSeries : ℚ⟦X⟧ :=
  (1 - C 2 * X : ℚ⟦X⟧)⁻¹

/-- Definitional unfolding of `PowerSeries.ratTwoGeomSeries`. -/
theorem ratTwoGeomSeries_def : ratTwoGeomSeries = (1 - C 2 * X : ℚ⟦X⟧)⁻¹ :=
  rfl

private theorem ratTwoGeomSeries_eq_mk : ratTwoGeomSeries = mk fun n ↦ (2 : ℚ) ^ n := by
  rw [ratTwoGeomSeries_def, PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
  simpa using TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (2 : ℚ)

/-- The `n`-th coefficient of `ratTwoGeomSeries` is `2 ^ n`. -/
@[simp, grind =]
theorem coeff_ratTwoGeomSeries (n : ℕ) : coeff n ratTwoGeomSeries = (2 : ℚ) ^ n := by
  rw [ratTwoGeomSeries_eq_mk, coeff_mk]

/-- `ratTwoGeomSeries = (1 - 2 X)⁻¹` is D-finite over `ℚ`. -/
theorem isDFinite_ratTwoGeomSeries : IsDFinite ℚ ratTwoGeomSeries := by
  rw [ratTwoGeomSeries_eq_mk]
  simpa using isDFinite_mk_pow (K := ℚ) ℚ (2 : ℚ)

/-- The complex image of `ratTwoGeomSeries` has finite positive convergence radius `1 / 2`, which
is algebraic over `ℚ`. -/
theorem hasConvergenceRadius_map_ratTwoGeomSeries :
    (ratTwoGeomSeries.map (algebraMap ℚ ℂ)).HasConvergenceRadius (1 / 2) ∧
      IsAlgebraic ℚ (1 / 2 : ℝ) := by
  have hrad : (ratTwoGeomSeries.map (algebraMap ℚ ℂ)).HasConvergenceRadius (1 / 2) := by
    rw [hasConvergenceRadius_iff_radius_eq]
    refine ⟨by norm_num, ?_⟩
    have hmap : ratTwoGeomSeries.map (algebraMap ℚ ℂ) = mk fun n ↦ (2 : ℂ) ^ n := by
      ext n; simp [coeff_ratTwoGeomSeries]
    rw [hmap, radius_mk_pow (2 : ℂ), show (‖(2 : ℂ)‖₊ : ℝ≥0∞) = 2 by simp,
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  exact ⟨hrad, isDFinite_ratTwoGeomSeries.isAlgebraic_rat_of_hasConvergenceRadius hrad⟩

/-- Sharpness witness for finite radius: `PowerSeries.exp ℚ` is D-finite over `ℚ`, yet its complex
image has infinite radius `⊤` and therefore has no finite convergence radius `R : ℝ` (allowing its
leading ODE coefficient `1` to have no complex roots). -/
theorem not_hasConvergenceRadius_map_exp_rat (R : ℝ) :
    IsDFinite ℚ (PowerSeries.exp ℚ) ∧
      ((PowerSeries.exp ℚ).map (algebraMap ℚ ℂ)).radius = ⊤ ∧
      ¬ ((PowerSeries.exp ℚ).map (algebraMap ℚ ℂ)).HasConvergenceRadius R := by
  have hexp_map : (PowerSeries.exp ℚ).map (algebraMap ℚ ℂ) = PowerSeries.exp ℂ := by
    ext n; simp [coeff_exp]
  have hrad_top : ((PowerSeries.exp ℚ).map (algebraMap ℚ ℂ)).radius = ⊤ := by
    rw [hexp_map, radius_eq_top_iff, isEntire_iff]
    intro r
    rw [isRestricted_iff', tendsto_zero_iff_norm_tendsto_zero]
    refine (Real.summable_pow_div_factorial |r|).tendsto_atTop_zero.congr fun n ↦ ?_
    rw [coeff_exp, map_div₀, map_one, map_natCast, norm_div, norm_one, Complex.norm_natCast,
      Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_one, Nat.abs_cast, one_div_mul_eq_div]
  refine ⟨isDFinite_exp, hrad_top, fun hR ↦ ?_⟩
  have heq := hR.radius_eq
  rw [hrad_top] at heq
  exact ENNReal.ofReal_ne_top heq.symm

/-- Sharpness witness for rational coefficients: the complex geometric series
`∑_{n ≥ 0} π⁻ⁿ Xⁿ ∈ ℂ⟦X⟧`, whose coefficients are transcendental rather than rational. -/
noncomputable def invPiGeomSeries : ℂ⟦X⟧ :=
  mk fun n ↦ ((Real.pi : ℂ)⁻¹) ^ n

/-- Definitional unfolding of `PowerSeries.invPiGeomSeries`. -/
theorem invPiGeomSeries_def : invPiGeomSeries = mk fun n ↦ ((Real.pi : ℂ)⁻¹) ^ n :=
  rfl

/-- The `n`-th coefficient of `invPiGeomSeries` is `((Real.pi : ℂ)⁻¹) ^ n`. -/
@[simp, grind =]
theorem coeff_invPiGeomSeries (n : ℕ) : coeff n invPiGeomSeries = ((Real.pi : ℂ)⁻¹) ^ n :=
  coeff_mk n _

/-- `invPiGeomSeries` is D-finite over `ℂ`. -/
theorem isDFinite_invPiGeomSeries : IsDFinite ℂ invPiGeomSeries := by
  rw [invPiGeomSeries_def]
  simpa using isDFinite_mk_pow (K := ℂ) ℂ ((Real.pi : ℂ)⁻¹)

/-- `invPiGeomSeries` has finite positive convergence radius `Real.pi`. -/
theorem hasConvergenceRadius_invPiGeomSeries :
    invPiGeomSeries.HasConvergenceRadius Real.pi := by
  rw [hasConvergenceRadius_iff_radius_eq]
  refine ⟨Real.pi_pos, ?_⟩
  have hne : NNReal.mk Real.pi Real.pi_pos.le ≠ 0 :=
    fun h ↦ Real.pi_pos.ne' (congrArg NNReal.toReal h)
  rw [invPiGeomSeries_def, radius_mk_pow ((Real.pi : ℂ)⁻¹), nnNorm_inv, Complex.nnNorm_real,
    Real.nnNorm_of_nonneg Real.pi_pos.le, ENNReal.coe_inv hne, inv_inv,
    ← ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]

/-- The convergence radius `Real.pi` of the complex D-finite series `invPiGeomSeries` is
transcendental over `ℚ`, showing that the rational-coefficient hypothesis in
`PowerSeries.isAlgebraic_rat_of_isDFinite_of_hasConvergenceRadius` cannot be dropped. -/
theorem transcendental_rat_pi_radius : Transcendental ℚ Real.pi := by
  intro halg
  have hpiC : IsAlgebraic ℚ (Real.pi : ℂ) :=
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ) Complex.ofReal_injective).mpr halg
  exact Complex.transcendental_rat_I_mul_pi ((Complex.isIntegral_I ℚ).isAlgebraic.mul hpiC)

end Witnesses

end PowerSeries
