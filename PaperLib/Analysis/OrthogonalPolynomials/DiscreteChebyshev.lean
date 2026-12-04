module

public import PaperLib.Algebra.Polynomial.FiniteDifference
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Rising Binomial, Discrete Landau, and Discrete Chebyshev Polynomials

This module develops the algebraic, finite-difference, orthogonality, extremal, and real-root
theory of three closely linked polynomial families over `ℚ`:

1. The **rising binomial polynomials** `PaperLib.Polynomial.risingBinomial n : ℚ[X]`, given by
   `rₙ(X) = (n!)⁻¹ * ∏_{j=1}^n (X + j)` (with `r₀ = 1`), together with their unit-step backward
   difference identity `rₙ₊₁(X) - rₙ₊₁(X - 1) = rₙ(X)`, iterated backward differences, integer
   evaluations, sign and strict monotonicity on `[-1, ∞)` and `(-∞, -n]`, and discrete summation
   formula.
2. The **polynomial backward difference operator** `PaperLib.Polynomial.bwdDiffLinearMap : R[X]
   →ₗ[R] R[X]`
   sending `P ↦ P - P.comp (X - 1)`, together with its `aeval` bridge to `backwardDiff 1` and
   exact degree and leading-coefficient drop formulas in characteristic-zero domains.
3. The **discrete Landau polynomials** `PaperLib.Polynomial.discreteLandau N n : ℚ[X]`, given by
   `Lₙ^{(N)}(X) = rₙ(X - 1) * rₙ(X - (N + 1))`, together with boundary vanishing, sign structure,
   discrete summation by parts, and exact binomial sum over `{1, ..., N}`.
4. The **discrete Chebyshev polynomials** `PaperLib.Polynomial.discreteChebyshev N n : ℚ[X]`, given
   by
   `Tₙ^{(N)}(X) = n! * C(2n, n)⁻¹ * (Δⁿ Lₙ^{(N)})(X)` (Szegő §2.8), proving monicity, exact
   degree `n`, discrete `L²({1, ..., N})` orthogonality, exact squared norm
   `(n!)² * C(2n, n)⁻¹ * C(N + n, 2n + 1)`, optimality among monic degree-`n` polynomials over `ℂ`
   and `ℝ`, and splitting over `ℝ` (all roots real whenever `n < N`).

## Main declarations

* `PaperLib.Polynomial.risingBinomial`, `PaperLib.Polynomial.risingBinomial_def`,
  `PaperLib.Polynomial.risingBinomial_zero`,
  `PaperLib.Polynomial.risingBinomial_one`, `PaperLib.Polynomial.risingBinomial_succ`: definition
  and low-degree /
  recursive identities for the rising binomial polynomials.
* `PaperLib.Polynomial.eval_risingBinomial`, `PaperLib.Polynomial.aeval_risingBinomial`,
  `PaperLib.Polynomial.eval_zero_risingBinomial`, `PaperLib.Polynomial.aeval_zero_risingBinomial`,
  `PaperLib.Polynomial.eval_natCast_risingBinomial`,
  `PaperLib.Polynomial.aeval_natCast_risingBinomial`,
  `PaperLib.Polynomial.eval_int_risingBinomial_eq_zero`,
  `PaperLib.Polynomial.eval_int_risingBinomial_mem_range_intCast`: evaluation formulas, roots on
  `{-n, ..., -1}`, and integer-valuedness on `ℤ`.
* `PaperLib.Polynomial.aeval_risingBinomial_pos_of_gt`,
  `PaperLib.Polynomial.strictMonoOn_aeval_risingBinomial`,
  `PaperLib.Polynomial.neg_one_pow_mul_aeval_risingBinomial_pos`,
  `PaperLib.Polynomial.strictAntiOn_neg_one_pow_mul_aeval_risingBinomial`: sign and strict
  monotonicity on
  `ℝ`.
* `PaperLib.Polynomial.degree_risingBinomial`, `PaperLib.Polynomial.natDegree_risingBinomial`,
  `PaperLib.Polynomial.risingBinomial_ne_zero`, `PaperLib.Polynomial.leadingCoeff_risingBinomial`:
  degree and
  leading coefficient of `risingBinomial n`.
* `PaperLib.Polynomial.risingBinomial_sub_comp_X_sub_one`,
  `PaperLib.Polynomial.backwardDiff_aeval_risingBinomial`,
  `PaperLib.Polynomial.backwardDiff_iter_aeval_risingBinomial`,
  `PaperLib.Polynomial.sum_range_succ_aeval_risingBinomial`: backward difference and summation
  formulas.
* `PaperLib.Polynomial.bwdDiffLinearMap`, `PaperLib.Polynomial.bwdDiffLinearMap_def`,
  `PaperLib.Polynomial.bwdDiffLinearMap_apply`, `PaperLib.Polynomial.eval_bwdDiffLinearMap`,
  `PaperLib.Polynomial.aeval_bwdDiffLinearMap`, `PaperLib.Polynomial.aeval_bwdDiffLinearMap_pow`,
  `PaperLib.Polynomial.natDegree_bwdDiffLinearMap_le`,
  `PaperLib.Polynomial.natDegree_bwdDiffLinearMap_eq`,
  `PaperLib.Polynomial.leadingCoeff_bwdDiffLinearMap`,
  `PaperLib.Polynomial.natDegree_bwdDiffLinearMap_pow`,
  `PaperLib.Polynomial.leadingCoeff_bwdDiffLinearMap_pow`,
  `PaperLib.Polynomial.bwdDiffLinearMap_risingBinomial`:
  polynomial backward difference linear operator and its degree/leading-coefficient calculus.
* `PaperLib.Polynomial.sum_Icc_backwardDiff_iter_mul_eq`: discrete summation by parts for iterated
  unit-step
  backward and forward differences on `Finset.Icc (1 : ℤ) N`.
* `PaperLib.Polynomial.discreteLandau`, `PaperLib.Polynomial.discreteLandau_def`,
  `PaperLib.Polynomial.discreteLandau_zero`,
  `PaperLib.Polynomial.aeval_discreteLandau`, `PaperLib.Polynomial.degree_discreteLandau`,
  `PaperLib.Polynomial.natDegree_discreteLandau`, `PaperLib.Polynomial.leadingCoeff_discreteLandau`,
  `PaperLib.Polynomial.eval_int_discreteLandau_eq_zero_of_le_zero`,
  `PaperLib.Polynomial.eval_int_discreteLandau_eq_zero_of_gt_sub`,
  `PaperLib.Polynomial.neg_one_pow_mul_aeval_discreteLandau_pos`,
  `PaperLib.Polynomial.neg_one_pow_mul_eval_discreteLandau_nonneg`,
  `PaperLib.Polynomial.sum_discreteLandau_eq`,
  `PaperLib.Polynomial.sum_Icc_abs_aeval_discreteLandau`:
  discrete Landau polynomials, boundary vanishing, sign structure, and exact sums.
* `PaperLib.Polynomial.discreteChebyshev`, `PaperLib.Polynomial.discreteChebyshev_def`,
  `PaperLib.Polynomial.discreteChebyshev_zero`, `PaperLib.Polynomial.discreteChebyshev_monic`,
  `PaperLib.Polynomial.natDegree_discreteChebyshev`, `PaperLib.Polynomial.degree_discreteChebyshev`,
  `PaperLib.Polynomial.sum_discreteChebyshev_mul_eval_eq_zero`,
  `PaperLib.Polynomial.sum_discreteChebyshev_mul_aeval_eq_zero`,
  `PaperLib.Polynomial.sum_discreteChebyshev_mul_discreteChebyshev_eq_zero`,
  `PaperLib.Polynomial.sum_discreteChebyshev_sq`,
  `PaperLib.Polynomial.sum_aeval_discreteChebyshev_sq_le_complex`,
  `PaperLib.Polynomial.sum_aeval_discreteChebyshev_sq_le_real`,
  `PaperLib.Polynomial.splits_map_real_discreteChebyshev`: discrete Chebyshev polynomials,
  orthogonality,
  squared norm, extremal minimization over `ℂ` and `ℝ`, and real splitting.
* `PaperLib.Polynomial.discreteChebyshev_two_one`,
  `PaperLib.Polynomial.discreteChebyshev_three_one`:
  concrete low-degree witnesses at `(N, n) = (2, 1)` and `(3, 1)`.
-/

public section

open scoped Nat

open Polynomial
namespace PaperLib.Polynomial

/-! ### Private helpers -/

private lemma algebraMap_inv_factorial_pos (n : ℕ) :
    (0 : ℝ) < algebraMap ℚ ℝ (n.factorial : ℚ)⁻¹ := by
  rw [map_inv₀, map_natCast]
  exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))

private lemma neg_one_pow_mul_prod_Icc {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (-1 : R) ^ n * ∏ j ∈ Finset.Icc 1 n, (x + (j : R)) =
      ∏ j ∈ Finset.Icc 1 n, (-(x + (j : R))) := by
  have hcard : (Finset.Icc 1 n).card = n := by simp
  calc (-1 : R) ^ n * ∏ j ∈ Finset.Icc 1 n, (x + (j : R))
      = (∏ _j ∈ Finset.Icc 1 n, (-1 : R)) * ∏ j ∈ Finset.Icc 1 n, (x + (j : R)) := by
        rw [Finset.prod_const, hcard]
    _ = ∏ j ∈ Finset.Icc 1 n, (-(x + (j : R))) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ ↦ by ring

private lemma aeval_self_eq_eval (P : ℚ[X]) (x : ℚ) : aeval x P = P.eval x := by
  rw [aeval_def, Algebra.algebraMap_self]
  rfl

private lemma prod_real_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hfi : 0 ≤ f i := hf i (Finset.mem_insert_self i s)
    have hfs : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hgs : 0 ≤ ∏ j ∈ s, g j :=
      Finset.prod_nonneg fun j hj ↦
        (hf j (Finset.mem_insert_of_mem hj)).trans (hfg j (Finset.mem_insert_of_mem hj))
    exact mul_le_mul (hfg i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)))
      hfs (hfi.trans (hfg i (Finset.mem_insert_self i s)))

private lemma aeval_natCast_eq_algebraMap_eval {R : Type*} [CommRing R] [Algebra ℚ R]
    (P : ℚ[X]) (k : ℕ) :
    aeval (k : R) P = algebraMap ℚ R (P.eval (k : ℚ)) := by
  rw [← map_natCast (algebraMap ℚ R) k, aeval_algebraMap_apply_eq_algebraMap_eval]

private lemma sum_Icc_nat_eq_int {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℤ → R) :
    ∑ k ∈ Finset.Icc 1 N, f (k : ℤ) = ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ), f k := by
  refine Finset.sum_bij (fun k _ ↦ (k : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro _ _ _ _ h; exact Int.ofNat.inj h
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨k.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩

/-! ### Rising binomial polynomials -/

/-- The `n`-th rising binomial polynomial `rₙ(X) = (n!)⁻¹ * ∏_{j=1}^n (X + j)` in `ℚ[X]`,
expressed via `ascPochhammer ℚ n` composed with `X + 1`. -/
@[expose] noncomputable def risingBinomial (n : ℕ) : ℚ[X] :=
  C ((n.factorial : ℚ)⁻¹) * (ascPochhammer ℚ n).comp (X + 1)

/-- Definitional expansion of `risingBinomial n`. -/
theorem risingBinomial_def (n : ℕ) :
    risingBinomial n = C ((n.factorial : ℚ)⁻¹) * (ascPochhammer ℚ n).comp (X + 1) :=
  rfl

/-- The degree-`0` rising binomial polynomial is `1`. -/
@[simp, grind =]
theorem risingBinomial_zero : risingBinomial 0 = 1 := by
  simp [risingBinomial_def]

/-- The degree-`1` rising binomial polynomial is `X + 1`. -/
@[simp, grind =]
theorem risingBinomial_one : risingBinomial 1 = X + 1 := by
  simp [risingBinomial_def]

/-- One-step multiplicative recurrence for `risingBinomial`. -/
theorem risingBinomial_succ (n : ℕ) :
    risingBinomial (n + 1) =
      C (((n + 1 : ℕ) : ℚ)⁻¹) * risingBinomial n * (X + C ((n + 1 : ℕ) : ℚ)) := by
  rw [risingBinomial_def, risingBinomial_def, ascPochhammer_succ_right, mul_comp, add_comp, X_comp,
    natCast_comp, Nat.factorial_succ]
  have hfac : (((n + 1) * n.factorial : ℕ) : ℚ)⁻¹ =
      (((n + 1 : ℕ) : ℚ)⁻¹) * (n.factorial : ℚ)⁻¹ := by
    push_cast; rw [mul_inv]
  have hX : X + 1 + (n : ℚ[X]) = X + C ((n + 1 : ℕ) : ℚ) := by
    rw [C_eq_natCast, Nat.cast_add, Nat.cast_one]; ring
  rw [hfac, C_mul, hX]
  ring

/-- Evaluation of `risingBinomial n` in any commutative `ℚ`-algebra as `(n!)⁻¹ * ∏_{j=1}^n (x + j)`.
-/
theorem aeval_risingBinomial {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    aeval x (risingBinomial n) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ * ∏ j ∈ Finset.Icc 1 n, (x + (j : R)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [risingBinomial_succ, map_mul, map_mul, map_add, aeval_X, aeval_C, aeval_C, ih,
      Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), Nat.factorial_succ]
    have hfac : (((n + 1) * n.factorial : ℕ) : ℚ)⁻¹ =
        (((n + 1 : ℕ) : ℚ)⁻¹) * (n.factorial : ℚ)⁻¹ := by
      push_cast; rw [mul_inv]
    rw [hfac, map_mul, map_natCast]
    ring

/-- Evaluation of `risingBinomial n` at `x : ℚ` as `(n!)⁻¹ * ∏_{j=1}^n (x + j)`. -/
theorem eval_risingBinomial (n : ℕ) (x : ℚ) :
    (risingBinomial n).eval x = (n.factorial : ℚ)⁻¹ * ∏ j ∈ Finset.Icc 1 n, (x + (j : ℚ)) := by
  simpa using aeval_risingBinomial (R := ℚ) n x

/-- Every rising binomial polynomial evaluates to `1` at `0`. -/
@[simp, grind =]
theorem eval_zero_risingBinomial (n : ℕ) : (risingBinomial n).eval 0 = 1 := by
  rw [risingBinomial_def, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_one, zero_add,
    ascPochhammer_eval_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- Every rising binomial polynomial evaluates to `1` at `0` in any commutative `ℚ`-algebra. -/
@[simp, grind =]
theorem aeval_zero_risingBinomial {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    aeval (0 : R) (risingBinomial n) = 1 := by
  rw [← map_zero (algebraMap ℚ R), aeval_algebraMap_apply_eq_algebraMap_eval,
    eval_zero_risingBinomial, map_one]

/-- Evaluation of `risingBinomial n` at a natural number `k` equals `C(k + n, n)`. -/
theorem eval_natCast_risingBinomial (n k : ℕ) :
    (risingBinomial n).eval (k : ℚ) = ((k + n).choose n : ℚ) := by
  rw [risingBinomial_def, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_one]
  have h1 := factorial_mul_ascPochhammer ℚ k n
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n k)
  rw [Nat.add_sub_cancel] at h2
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2q : (((k + n).choose n : ℚ) * (n.factorial : ℚ)) * (k.factorial : ℚ) =
      ((k + n).factorial : ℚ) := by exact_mod_cast h2
  have h3 : (ascPochhammer ℚ n).eval ((k : ℚ) + 1) =
      ((k + n).choose n : ℚ) * (n.factorial : ℚ) := by
    apply mul_left_cancel₀ hk0
    rw [h1]
    linarith
  rw [h3]
  field_simp

/-- Evaluation of `risingBinomial n` at `k : ℕ` in any commutative `ℚ`-algebra equals
`C(k + n, n)`. -/
theorem aeval_natCast_risingBinomial {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    aeval (k : R) (risingBinomial n) = ((k + n).choose n : R) := by
  rw [aeval_natCast_eq_algebraMap_eval, eval_natCast_risingBinomial, map_natCast]

/-- `risingBinomial n` vanishes at every integer `m ∈ {-n, ..., -1}`. -/
theorem eval_int_risingBinomial_eq_zero {n : ℕ} {m : ℤ} (hm1 : -(n : ℤ) ≤ m) (hm2 : m ≤ -1) :
    (risingBinomial n).eval (m : ℚ) = 0 := by
  rw [eval_risingBinomial]
  have hmem : (-m).toNat ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hzero : (m : ℚ) + (((-m).toNat : ℕ) : ℚ) = 0 := by
    have h1 : (((-m).toNat : ℕ) : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have h2 : (((-m).toNat : ℕ) : ℚ) = -(m : ℚ) := by exact_mod_cast h1
    linarith
  rw [Finset.prod_eq_zero hmem hzero, mul_zero]

/-- On `(-1, ∞)`, `risingBinomial n` is strictly positive. -/
theorem aeval_risingBinomial_pos_of_gt {n : ℕ} {x : ℝ} (hx : -(1 : ℝ) < x) :
    0 < aeval x (risingBinomial n) := by
  rw [aeval_risingBinomial]
  refine mul_pos (algebraMap_inv_factorial_pos n) (Finset.prod_pos fun j hj ↦ ?_)
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  linarith

/-- For `n ≥ 1`, `x ↦ aeval x (risingBinomial n)` is strictly increasing on `[-1, ∞)`. -/
theorem strictMonoOn_aeval_risingBinomial {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (fun x : ℝ ↦ aeval x (risingBinomial n)) (Set.Ici (-1 : ℝ)) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  dsimp only
  rw [aeval_risingBinomial, aeval_risingBinomial]
  refine mul_lt_mul_of_pos_left ?_ (algebraMap_inv_factorial_pos n)
  have h1mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  rw [← Finset.mul_prod_erase _ _ h1mem, ← Finset.mul_prod_erase _ _ h1mem]
  have hprod_le : ∏ j ∈ (Finset.Icc 1 n).erase 1, (x + (j : ℝ)) ≤
      ∏ j ∈ (Finset.Icc 1 n).erase 1, (y + (j : ℝ)) :=
    prod_real_le_prod _ _ _ (fun j hj ↦ by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).1
      linarith) (fun _ _ ↦ by linarith)
  have hprod_pos : 0 < ∏ j ∈ (Finset.Icc 1 n).erase 1, (y + (j : ℝ)) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).1
    linarith
  calc (x + (1 : ℕ)) * ∏ j ∈ (Finset.Icc 1 n).erase 1, (x + (j : ℝ))
      ≤ (x + (1 : ℕ)) * ∏ j ∈ (Finset.Icc 1 n).erase 1, (y + (j : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_le (by push_cast; linarith)
    _ < (y + (1 : ℕ)) * ∏ j ∈ (Finset.Icc 1 n).erase 1, (y + (j : ℝ)) :=
        mul_lt_mul_of_pos_right (by push_cast; linarith) hprod_pos

/-- On `(-∞, -n)`, `(-1) ^ n * aeval x (risingBinomial n)` is strictly positive. -/
theorem neg_one_pow_mul_aeval_risingBinomial_pos {n : ℕ} {x : ℝ} (hx : x < -(n : ℝ)) :
    0 < (-1 : ℝ) ^ n * aeval x (risingBinomial n) := by
  rw [aeval_risingBinomial, mul_left_comm, neg_one_pow_mul_prod_Icc]
  refine mul_pos (algebraMap_inv_factorial_pos n) (Finset.prod_pos fun j hj ↦ ?_)
  have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
  linarith

/-- For `n ≥ 1`, `x ↦ (-1) ^ n * aeval x (risingBinomial n)` is strictly decreasing on
`(-∞, -n]`. -/
theorem strictAntiOn_neg_one_pow_mul_aeval_risingBinomial {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (fun x : ℝ ↦ (-1 : ℝ) ^ n * aeval x (risingBinomial n)) (Set.Iic (-(n : ℝ))) := by
  intro x hx y hy hxy
  simp only [Set.mem_Iic] at hx hy
  dsimp only
  have hrew : ∀ z : ℝ, (-1 : ℝ) ^ n * aeval z (risingBinomial n) =
      algebraMap ℚ ℝ (n.factorial : ℚ)⁻¹ * ∏ j ∈ Finset.Icc 1 n, (-(z + (j : ℝ))) := fun z ↦ by
    rw [aeval_risingBinomial, mul_left_comm, neg_one_pow_mul_prod_Icc]
  rw [hrew y, hrew x]
  refine mul_lt_mul_of_pos_left ?_ (algebraMap_inv_factorial_pos n)
  have hnmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  rw [← Finset.mul_prod_erase _ _ hnmem, ← Finset.mul_prod_erase _ _ hnmem]
  have hprod_le : ∏ j ∈ (Finset.Icc 1 n).erase n, (-(y + (j : ℝ))) ≤
      ∏ j ∈ (Finset.Icc 1 n).erase n, (-(x + (j : ℝ))) :=
    prod_real_le_prod _ _ _ (fun j hj ↦ by
      have hjn : (j : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).2
      linarith) (fun _ _ ↦ by linarith)
  have hprod_pos : 0 < ∏ j ∈ (Finset.Icc 1 n).erase n, (-(x + (j : ℝ))) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hjn : (j : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).2
    linarith
  calc -(y + (n : ℝ)) * ∏ j ∈ (Finset.Icc 1 n).erase n, (-(y + (j : ℝ)))
      ≤ -(y + (n : ℝ)) * ∏ j ∈ (Finset.Icc 1 n).erase n, (-(x + (j : ℝ))) :=
        mul_le_mul_of_nonneg_left hprod_le (by linarith)
    _ < -(x + (n : ℝ)) * ∏ j ∈ (Finset.Icc 1 n).erase n, (-(x + (j : ℝ))) :=
        mul_lt_mul_of_pos_right (by linarith) hprod_pos

/-- The leading coefficient of `risingBinomial n` is `(n!)⁻¹`. -/
@[simp]
theorem leadingCoeff_risingBinomial (n : ℕ) :
    (risingBinomial n).leadingCoeff = (n.factorial : ℚ)⁻¹ := by
  have h1 : (X + 1 : ℚ[X]) = X + C (1 : ℚ) := by simp
  rw [risingBinomial_def, h1, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_comp (ne_zero_of_eq_one (natDegree_X_add_C (1 : ℚ))),
    (monic_ascPochhammer ℚ n).leadingCoeff, leadingCoeff_X_add_C, one_pow, mul_one, mul_one]

/-- Every rising binomial polynomial is nonzero. -/
@[simp]
theorem risingBinomial_ne_zero (n : ℕ) : risingBinomial n ≠ 0 := by
  intro h
  have hlc := leadingCoeff_risingBinomial n
  rw [h, leadingCoeff_zero] at hlc
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hlc.symm

/-- The natural degree of `risingBinomial n` is `n`. -/
@[simp]
theorem natDegree_risingBinomial (n : ℕ) : (risingBinomial n).natDegree = n := by
  have hc : C ((n.factorial : ℚ)⁻¹) ≠ 0 :=
    C_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
  have hp : (ascPochhammer ℚ n).comp (X + 1) ≠ 0 := fun h ↦
    risingBinomial_ne_zero n (by rw [risingBinomial_def, h, mul_zero])
  have h1 : (X + 1 : ℚ[X]) = X + C (1 : ℚ) := by simp
  rw [risingBinomial_def, natDegree_mul hc hp, natDegree_C, zero_add, h1, natDegree_comp,
    ascPochhammer_natDegree, natDegree_X_add_C, mul_one]

/-- The degree of `risingBinomial n` is `n`. -/
@[simp]
theorem degree_risingBinomial (n : ℕ) : (risingBinomial n).degree = n := by
  rw [degree_eq_natDegree (risingBinomial_ne_zero n), natDegree_risingBinomial]

/-- Unit-step polynomial backward difference identity:
`rₙ₊₁(X) - rₙ₊₁(X - 1) = rₙ(X)`. -/
theorem risingBinomial_sub_comp_X_sub_one (n : ℕ) :
    risingBinomial (n + 1) - (risingBinomial (n + 1)).comp (X - 1) = risingBinomial n := by
  rw [risingBinomial_def, risingBinomial_def, mul_comp, C_comp, comp_assoc]
  have hX1 : (X + 1 : ℚ[X]).comp (X - 1) = X := by simp [add_comp, X_comp, one_comp]
  rw [hX1, comp_X, ascPochhammer_succ_comp_X_add_one ℚ n, nsmul_eq_mul, mul_add,
    add_sub_cancel_left, ← mul_assoc, ← C_eq_natCast, ← C_mul, Nat.factorial_succ]
  have hfac : (((n + 1) * n.factorial : ℕ) : ℚ)⁻¹ * ((n + 1 : ℕ) : ℚ) = (n.factorial : ℚ)⁻¹ := by
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    push_cast
    field_simp
  rw [hfac]

/-- Function-level unit-step backward difference of `risingBinomial (n + 1)` over any commutative
`ℚ`-algebra equals `risingBinomial n`. -/
theorem backwardDiff_aeval_risingBinomial {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    backwardDiff (1 : R) (fun x : R ↦ aeval x (risingBinomial (n + 1))) =
      fun x : R ↦ aeval x (risingBinomial n) := by
  ext x
  rw [backwardDiff_apply, ← risingBinomial_sub_comp_X_sub_one n, map_sub, aeval_comp, map_sub,
    aeval_X, map_one]

/-- Iterated unit-step backward difference of `risingBinomial (n + m)` reduces the index by `m`. -/
theorem backwardDiff_iter_aeval_risingBinomial {R : Type*} [CommRing R] [Algebra ℚ R] (m n : ℕ) :
    (backwardDiff (1 : R))^[m] (fun x : R ↦ aeval x (risingBinomial (n + m))) =
      fun x : R ↦ aeval x (risingBinomial n) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, Nat.add_succ, backwardDiff_aeval_risingBinomial, ih]

/-- Discrete summation formula (hockey-stick identity for rising binomial polynomials):
`∑_{j=0}^k rₙ(j) = rₙ₊₁(k)`. -/
theorem sum_range_succ_aeval_risingBinomial {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), aeval (j : R) (risingBinomial n) =
      aeval (k : R) (risingBinomial (n + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep := congrFun (backwardDiff_aeval_risingBinomial (R := R) n) ((k + 1 : ℕ) : R)
    simp only [backwardDiff_apply] at hstep
    have hsub : ((k + 1 : ℕ) : R) - 1 = (k : R) := by push_cast; ring
    rw [hsub] at hstep
    rw [← hstep]
    ring

/-- Integer-valuedness of `risingBinomial n` at every `m : ℤ`: it equals `C(m + n, n)` for `m ≥ 0`,
`0` for `-n ≤ m ≤ -1`, and `(-1) ^ n * C(-m - 1, n)` for `m ≤ -n - 1`. -/
theorem eval_int_risingBinomial_mem_range_intCast (n : ℕ) (m : ℤ) :
    ∃ z : ℤ, (z : ℚ) = (risingBinomial n).eval (m : ℚ) := by
  by_cases hm0 : 0 ≤ m
  · refine ⟨((m.toNat + n).choose n : ℤ), ?_⟩
    have hm : (m : ℚ) = (m.toNat : ℚ) := by exact_mod_cast (Int.toNat_of_nonneg hm0).symm
    rw [hm, eval_natCast_risingBinomial]
    push_cast; rfl
  · by_cases hmn : -(n : ℤ) ≤ m
    · exact ⟨0, by rw [eval_int_risingBinomial_eq_zero hmn (by omega)]; simp⟩
    · set k : ℕ := (-m - 1 - (n : ℤ)).toNat
      have hk : (k : ℤ) = -m - 1 - (n : ℤ) := Int.toNat_of_nonneg (by omega)
      refine ⟨(-1 : ℤ) ^ n * ((k + n).choose n : ℤ), ?_⟩
      rw [eval_risingBinomial]
      have hprod : ∏ j ∈ Finset.Icc 1 n, ((m : ℚ) + (j : ℚ)) =
          (-1 : ℚ) ^ n * ∏ j ∈ Finset.Icc 1 n, ((k : ℚ) + (j : ℚ)) := by
        have h1 : ∏ j ∈ Finset.Icc 1 n, ((m : ℚ) + (j : ℚ)) =
            (-1 : ℚ) ^ n * ∏ j ∈ Finset.Icc 1 n, (-((m : ℚ) + (j : ℚ))) := by
          rw [← neg_one_pow_mul_prod_Icc, ← mul_assoc, ← mul_pow]
          norm_num
        rw [h1]
        congr 1
        refine Finset.prod_bij (fun j _ ↦ n + 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨n + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          rw [Finset.mem_Icc] at hj
          have hkj : ((n + 1 - j : ℕ) : ℚ) = (n : ℚ) + 1 - (j : ℚ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          have hkq : (k : ℚ) = -(m : ℚ) - 1 - (n : ℚ) := by exact_mod_cast hk
          rw [hkj, hkq]; ring
      have hnat := eval_natCast_risingBinomial n k
      rw [eval_risingBinomial] at hnat
      rw [hprod]
      push_cast
      rw [← hnat]
      ring

/-! ### Polynomial backward difference linear operator -/

section BwdDiffLinearMap

variable {R : Type*} [CommRing R]

/-- The unit-step polynomial backward difference linear operator `P ↦ P - P.comp (X - 1)` on
`R[X]`. -/
@[expose] noncomputable def bwdDiffLinearMap : R[X] →ₗ[R] R[X] where
  toFun P := P - P.comp (X - 1)
  map_add' P Q := by rw [add_comp]; ring
  map_smul' r P := by simp only [smul_eq_C_mul, mul_comp, C_comp, RingHom.id_apply]; ring

/-- Definitional expansion of `bwdDiffLinearMap`. -/
theorem bwdDiffLinearMap_def (P : R[X]) : bwdDiffLinearMap P = P - P.comp (X - 1) :=
  rfl

/-- Application formula for `bwdDiffLinearMap`. -/
@[simp, grind =]
theorem bwdDiffLinearMap_apply (P : R[X]) : bwdDiffLinearMap P = P - P.comp (X - 1) :=
  rfl

/-- Evaluation of `bwdDiffLinearMap P` agrees with `backwardDiff 1 P.eval`. -/
theorem eval_bwdDiffLinearMap (P : R[X]) (x : R) :
    (bwdDiffLinearMap P).eval x = backwardDiff (1 : R) P.eval x := by
  simp [backwardDiff_apply]

/-- Algebra evaluation of `bwdDiffLinearMap P` agrees with `backwardDiff 1 (fun y ↦ aeval y P)`. -/
theorem aeval_bwdDiffLinearMap {S : Type*} [CommRing S] [Algebra R S] (P : R[X]) (x : S) :
    aeval x (bwdDiffLinearMap P) = backwardDiff (1 : S) (fun y : S ↦ aeval y P) x := by
  simp [backwardDiff_apply, aeval_comp]

/-- Algebra evaluation of the `k`-th iterate `(bwdDiffLinearMap ^ k) P` agrees with
`(backwardDiff 1)^[k] (fun y ↦ aeval y P)`. -/
theorem aeval_bwdDiffLinearMap_pow {S : Type*} [CommRing S] [Algebra R S] (k : ℕ) (P : R[X])
    (x : S) :
    aeval x ((bwdDiffLinearMap ^ k) P) = (backwardDiff (1 : S))^[k] (fun y : S ↦ aeval y P) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, aeval_bwdDiffLinearMap, Function.iterate_succ_apply']
    have hfun : (fun y : S ↦ aeval y ((bwdDiffLinearMap ^ k) P)) =
        (backwardDiff (1 : S))^[k] (fun y : S ↦ aeval y P) := by
      ext y
      exact ih y
    rw [hfun]

/-- `bwdDiffLinearMap` lowers `risingBinomial (n + 1)` to `risingBinomial n`. -/
theorem bwdDiffLinearMap_risingBinomial (n : ℕ) :
    bwdDiffLinearMap (risingBinomial (n + 1)) = risingBinomial n :=
  risingBinomial_sub_comp_X_sub_one n

private lemma bwdDiffLinearMap_X_pow (m : ℕ) :
    bwdDiffLinearMap (X ^ m : R[X]) =
      ∑ j ∈ Finset.range m, C (-((-1 : R) ^ (m - j) * (m.choose j : R))) * X ^ j := by
  rw [bwdDiffLinearMap_apply, pow_comp, X_comp, sub_eq_add_neg (X : R[X]) 1, add_pow,
    Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one, mul_one,
    sub_add_cancel_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [C_neg, C_mul, C_pow, C_neg, C_1, C_eq_natCast]
  ring

private lemma bwdDiffLinearMap_eq_sum (P : R[X]) :
    bwdDiffLinearMap P =
      ∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * bwdDiffLinearMap (X ^ i) := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_eq_C_mul, LinearMap.map_smul, smul_eq_C_mul]

private lemma coeff_bwdDiffLinearMap_of_ge {P : R[X]} {k : ℕ} (hk : P.natDegree ≤ k) :
    (bwdDiffLinearMap P).coeff k = 0 := by
  rw [bwdDiffLinearMap_eq_sum, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_C_mul, bwdDiffLinearMap_X_pow, finsetSum_coeff]
  have h0 : ∑ j ∈ Finset.range i,
      (C (-((-1 : R) ^ (i - j) * (i.choose j : R))) * X ^ j).coeff k = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [coeff_C_mul_X_pow]
    have hjlt : j < k := lt_of_lt_of_le (Finset.mem_range.mp hj) (le_trans hi_le hk)
    simp [ne_of_gt hjlt]
  rw [h0, mul_zero]

private lemma coeff_bwdDiffLinearMap_pred (P : R[X]) (hdeg : 1 ≤ P.natDegree) :
    (bwdDiffLinearMap P).coeff (P.natDegree - 1) = (P.natDegree : R) * P.leadingCoeff := by
  set d := P.natDegree
  rw [bwdDiffLinearMap_eq_sum, finsetSum_coeff, Finset.sum_range_succ]
  have hlower : ∑ i ∈ Finset.range d, (C (P.coeff i) * bwdDiffLinearMap (X ^ i)).coeff (d - 1) =
      0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [coeff_C_mul, bwdDiffLinearMap_X_pow, finsetSum_coeff]
    have h0 : ∑ j ∈ Finset.range i,
        (C (-((-1 : R) ^ (i - j) * (i.choose j : R))) * X ^ j).coeff (d - 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [coeff_C_mul_X_pow]
      have hjlt : j < d - 1 := by
        have := Finset.mem_range.mp hj
        have := Finset.mem_range.mp hi
        omega
      simp [ne_of_gt hjlt]
    rw [h0, mul_zero]
  rw [hlower, zero_add, coeff_C_mul, bwdDiffLinearMap_X_pow, finsetSum_coeff]
  have hmem : d - 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (d - 1)]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    have hsub : d - (d - 1) = 1 := by omega
    have hch : d.choose (d - 1) = d := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      rw [hm, show m.succ - 1 = m by omega]
      exact Nat.choose_succ_self_right m
    rw [hsub, hch, pow_one, neg_mul, one_mul, neg_neg, ← leadingCoeff]
    ring
  · intro j _ hne
    rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hne)]
  · intro hnot
    exact absurd hmem hnot

/-- The natural degree of `bwdDiffLinearMap P` is at most `P.natDegree - 1`. -/
theorem natDegree_bwdDiffLinearMap_le (P : R[X]) :
    (bwdDiffLinearMap P).natDegree ≤ P.natDegree - 1 := by
  by_cases h0 : P.natDegree = 0
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp h0
    simp [bwdDiffLinearMap_apply]
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ coeff_bwdDiffLinearMap_of_ge (by omega)

section CharZeroDomain

variable [IsDomain R] [CharZero R]

/-- For a polynomial `P` of degree at least `1` over a characteristic-zero integral domain,
`bwdDiffLinearMap P` has natural degree `P.natDegree - 1`. -/
theorem natDegree_bwdDiffLinearMap_eq {P : R[X]} (hP : 1 ≤ P.natDegree) :
    (bwdDiffLinearMap P).natDegree = P.natDegree - 1 := by
  refine le_antisymm (natDegree_bwdDiffLinearMap_le P) (le_natDegree_of_ne_zero ?_)
  rw [coeff_bwdDiffLinearMap_pred P hP]
  have hP0 : P ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hP; omega
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (leadingCoeff_ne_zero.mpr hP0)

/-- For a polynomial `P` of degree at least `1` over a characteristic-zero integral domain,
the leading coefficient of `bwdDiffLinearMap P` is `P.natDegree * P.leadingCoeff`. -/
theorem leadingCoeff_bwdDiffLinearMap {P : R[X]} (hP : 1 ≤ P.natDegree) :
    (bwdDiffLinearMap P).leadingCoeff = (P.natDegree : R) * P.leadingCoeff := by
  rw [leadingCoeff, natDegree_bwdDiffLinearMap_eq hP, coeff_bwdDiffLinearMap_pred P hP]

/-- Iterated degree drop: for `k ≤ P.natDegree` over a characteristic-zero integral domain,
`(bwdDiffLinearMap ^ k) P` has natural degree `P.natDegree - k`. -/
theorem natDegree_bwdDiffLinearMap_pow {P : R[X]} {k : ℕ} (hk : k ≤ P.natDegree) :
    ((bwdDiffLinearMap ^ k) P).natDegree = P.natDegree - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have hdeg_k := ih (Nat.le_of_succ_le hk)
    rw [natDegree_bwdDiffLinearMap_eq (by omega), hdeg_k]
    omega

/-- Iterated leading coefficient formula: for `k ≤ P.natDegree` over a characteristic-zero
integral domain, the leading coefficient of `(bwdDiffLinearMap ^ k) P` is
`P.natDegree.descFactorial k * P.leadingCoeff`. -/
theorem leadingCoeff_bwdDiffLinearMap_pow {P : R[X]} {k : ℕ} (hk : k ≤ P.natDegree) :
    ((bwdDiffLinearMap ^ k) P).leadingCoeff =
      (P.natDegree.descFactorial k : R) * P.leadingCoeff := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have hdeg_k := natDegree_bwdDiffLinearMap_pow (P := P) (Nat.le_of_succ_le hk)
    rw [leadingCoeff_bwdDiffLinearMap (by omega), hdeg_k, ih (Nat.le_of_succ_le hk),
      Nat.descFactorial_succ]
    push_cast
    ring

end CharZeroDomain

end BwdDiffLinearMap

/-! ### Discrete summation by parts -/

private lemma sum_Icc_backwardDiff_mul_eq_of_prod {R : Type*} [CommRing R] (f g : ℤ → R) {N : ℤ}
    (hN : 0 ≤ N) (h0 : f 0 * g 1 = 0) (hN0 : f N * g (N + 1) = 0) :
    ∑ k ∈ Finset.Icc (1 : ℤ) N, backwardDiff (1 : ℤ) f k * g k =
      -∑ k ∈ Finset.Icc (1 : ℤ) N, f k * fwdDiff (1 : ℤ) g k := by
  have h1 : ∑ k ∈ Finset.Icc (1 : ℤ) N, backwardDiff (1 : ℤ) f k * g k =
      (∑ k ∈ Finset.Icc (1 : ℤ) N, f k * g k) -
      ∑ k ∈ Finset.Icc (1 : ℤ) N, f (k - 1) * g k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [backwardDiff_apply]; ring
  have hshift : ∑ k ∈ Finset.Icc (1 : ℤ) N, f (k - 1) * g k =
      ∑ k ∈ Finset.Icc (0 : ℤ) (N - 1), f k * g (k + 1) := by
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ (fun k _ ↦ by ring_nf)
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro _ _ _ _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hshift2 : ∑ k ∈ Finset.Icc (0 : ℤ) (N - 1), f k * g (k + 1) =
      ∑ k ∈ Finset.Icc (1 : ℤ) N, f k * g (k + 1) := by
    rcases eq_or_lt_of_le hN with rfl | hNpos
    · simp
    · have hleft : Finset.Icc (0 : ℤ) (N - 1) = insert 0 (Finset.Icc 1 (N - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hright : Finset.Icc (1 : ℤ) N = insert N (Finset.Icc 1 (N - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hleft, Finset.sum_insert (by simp), zero_add, h0, zero_add,
        hright, Finset.sum_insert (by simp), hN0, zero_add]
  rw [h1, hshift, hshift2, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [fwdDiff]; ring

private lemma sum_Icc_backwardDiff_iter_mul_eq_of_prod {R : Type*} [CommRing R] (f g : ℤ → R)
    {N : ℤ} (hN : 0 ≤ N) (m : ℕ)
    (hbdry : ∀ r < m,
      (backwardDiff (1 : ℤ))^[r] f 0 * (fwdDiff (1 : ℤ))^[m - 1 - r] g 1 = 0 ∧
      (backwardDiff (1 : ℤ))^[r] f N * (fwdDiff (1 : ℤ))^[m - 1 - r] g (N + 1) = 0) :
    ∑ k ∈ Finset.Icc (1 : ℤ) N, (backwardDiff (1 : ℤ))^[m] f k * g k =
      (-1 : R) ^ m * ∑ k ∈ Finset.Icc (1 : ℤ) N, f k * (fwdDiff (1 : ℤ))^[m] g k := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    have hm := hbdry m (Nat.lt_succ_self m)
    simp only [Nat.add_sub_cancel, Nat.sub_self, Function.iterate_zero, id_eq] at hm
    have hstep := sum_Icc_backwardDiff_mul_eq_of_prod ((backwardDiff (1 : ℤ))^[m] f) g hN hm.1 hm.2
    have hrew : (∑ k ∈ Finset.Icc (1 : ℤ) N, (backwardDiff (1 : ℤ))^[m + 1] f k * g k) =
        ∑ k ∈ Finset.Icc (1 : ℤ) N, backwardDiff (1 : ℤ) ((backwardDiff (1 : ℤ))^[m] f) k * g k :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [Function.iterate_succ_apply']
    have hbdry' : ∀ r < m,
        (backwardDiff (1 : ℤ))^[r] f 0 * (fwdDiff (1 : ℤ))^[m - 1 - r] (fwdDiff (1 : ℤ) g) 1 = 0 ∧
        (backwardDiff (1 : ℤ))^[r] f N *
          (fwdDiff (1 : ℤ))^[m - 1 - r] (fwdDiff (1 : ℤ) g) (N + 1) = 0 := by
      intro r hr
      have hsub : (m - 1 - r).succ = m + 1 - 1 - r := by omega
      have h1 : (fwdDiff (1 : ℤ))^[m - 1 - r] (fwdDiff (1 : ℤ) g) =
          (fwdDiff (1 : ℤ))^[m + 1 - 1 - r] g := by
        rw [← Function.iterate_succ_apply, hsub]
      rw [h1]
      exact hbdry r (Nat.lt_succ_of_lt hr)
    rw [hrew, hstep, ih (fwdDiff (1 : ℤ) g) hbdry']
    have hiter : (∑ k ∈ Finset.Icc (1 : ℤ) N, f k * (fwdDiff (1 : ℤ))^[m] (fwdDiff (1 : ℤ) g) k) =
        ∑ k ∈ Finset.Icc (1 : ℤ) N, f k * (fwdDiff (1 : ℤ))^[m + 1] g k :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [← Function.iterate_succ_apply]
    rw [hiter, pow_succ]
    ring

/-- Iterated discrete summation by parts on `Finset.Icc (1 : ℤ) N`: if `(backwardDiff 1)^[r] f`
vanishes at both `0` and `N` for every `r < m`, then
`∑_{k=1}^N (Δ^m f)(k) g(k) = (-1)^m ∑_{k=1}^N f(k) (Δ_+^m g)(k)`. -/
theorem sum_Icc_backwardDiff_iter_mul_eq {R : Type*} [CommRing R] (f g : ℤ → R) {N : ℤ}
    (hN : 0 ≤ N) (m : ℕ)
    (hbdry : ∀ r < m, (backwardDiff (1 : ℤ))^[r] f 0 = 0 ∧ (backwardDiff (1 : ℤ))^[r] f N = 0) :
    ∑ k ∈ Finset.Icc (1 : ℤ) N, (backwardDiff (1 : ℤ))^[m] f k * g k =
      (-1 : R) ^ m * ∑ k ∈ Finset.Icc (1 : ℤ) N, f k * (fwdDiff (1 : ℤ))^[m] g k :=
  sum_Icc_backwardDiff_iter_mul_eq_of_prod f g hN m fun r hr ↦ by
    rw [(hbdry r hr).1, (hbdry r hr).2, zero_mul, zero_mul]
    exact ⟨rfl, rfl⟩

/-! ### Discrete Landau polynomials -/

/-- The discrete Landau polynomial `Lₙ^{(N)}(X) = rₙ(X - 1) * rₙ(X - (N + 1))` in `ℚ[X]`. -/
@[expose] noncomputable def discreteLandau (N n : ℕ) : ℚ[X] :=
  (risingBinomial n).comp (X - 1) * (risingBinomial n).comp (X - C ((N + 1 : ℕ) : ℚ))

/-- Definitional expansion of `discreteLandau N n`. -/
theorem discreteLandau_def (N n : ℕ) :
    discreteLandau N n =
      (risingBinomial n).comp (X - 1) * (risingBinomial n).comp (X - C ((N + 1 : ℕ) : ℚ)) :=
  rfl

/-- The degree-`0` discrete Landau polynomial is `1`. -/
@[simp, grind =]
theorem discreteLandau_zero (N : ℕ) : discreteLandau N 0 = 1 := by
  simp [discreteLandau_def]

/-- Evaluation of `discreteLandau N n` in any commutative `ℚ`-algebra. -/
theorem aeval_discreteLandau {R : Type*} [CommRing R] [Algebra ℚ R] (N n : ℕ) (x : R) :
    aeval x (discreteLandau N n) =
      aeval (x - 1) (risingBinomial n) * aeval (x - ((N + 1 : ℕ) : R)) (risingBinomial n) := by
  rw [discreteLandau_def, map_mul, aeval_comp, aeval_comp, map_sub, map_sub, aeval_X, map_one,
    aeval_C, map_natCast]

/-- Leading coefficient of `discreteLandau N n` is `((n!) ^ 2)⁻¹`. -/
@[simp]
theorem leadingCoeff_discreteLandau (N n : ℕ) :
    (discreteLandau N n).leadingCoeff = ((n.factorial : ℚ) ^ 2)⁻¹ := by
  have h1 : (X - 1 : ℚ[X]) = X - C (1 : ℚ) := by simp
  rw [discreteLandau_def, h1, leadingCoeff_mul,
    leadingCoeff_comp (ne_zero_of_eq_one (natDegree_X_sub_C (1 : ℚ))),
    leadingCoeff_comp (ne_zero_of_eq_one (natDegree_X_sub_C ((N + 1 : ℕ) : ℚ))),
    leadingCoeff_risingBinomial, leadingCoeff_X_sub_C, leadingCoeff_X_sub_C, one_pow, mul_one,
    sq, mul_inv]

/-- Every discrete Landau polynomial is nonzero. -/
@[simp]
theorem discreteLandau_ne_zero (N n : ℕ) : discreteLandau N n ≠ 0 := by
  intro h
  have hlc := leadingCoeff_discreteLandau N n
  rw [h, leadingCoeff_zero] at hlc
  exact inv_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hlc.symm

/-- The natural degree of `discreteLandau N n` is `2 * n`. -/
@[simp]
theorem natDegree_discreteLandau (N n : ℕ) : (discreteLandau N n).natDegree = 2 * n := by
  have h1 : (risingBinomial n).comp (X - 1) ≠ 0 := fun h ↦
    discreteLandau_ne_zero N n (by rw [discreteLandau_def, h, zero_mul])
  have h2 : (risingBinomial n).comp (X - C ((N + 1 : ℕ) : ℚ)) ≠ 0 := fun h ↦
    discreteLandau_ne_zero N n (by rw [discreteLandau_def, h, mul_zero])
  have hX1 : (X - 1 : ℚ[X]) = X - C (1 : ℚ) := by simp
  rw [discreteLandau_def, natDegree_mul h1 h2, hX1, natDegree_comp, natDegree_comp,
    natDegree_risingBinomial, natDegree_X_sub_C, natDegree_X_sub_C]
  omega

/-- The degree of `discreteLandau N n` is `2 * n`. -/
@[simp]
theorem degree_discreteLandau (N n : ℕ) : (discreteLandau N n).degree = 2 * n := by
  rw [degree_eq_natDegree (discreteLandau_ne_zero N n), natDegree_discreteLandau]
  norm_cast

/-- `discreteLandau N n` vanishes on the left boundary `{-n + 1, ..., 0}`. -/
theorem eval_int_discreteLandau_eq_zero_of_le_zero (N n : ℕ) {m : ℤ}
    (hm1 : 1 - (n : ℤ) ≤ m) (hm2 : m ≤ 0) :
    (discreteLandau N n).eval (m : ℚ) = 0 := by
  have h := aeval_discreteLandau (R := ℚ) N n (m : ℚ)
  simp only [aeval_self_eq_eval] at h
  rw [h]
  have hcast : (m : ℚ) - 1 = ((m - 1 : ℤ) : ℚ) := by push_cast; ring
  rw [hcast, eval_int_risingBinomial_eq_zero (by omega) (by omega), zero_mul]

/-- `discreteLandau N n` vanishes on the right boundary `{N - n + 1, ..., N}`. -/
theorem eval_int_discreteLandau_eq_zero_of_gt_sub (N n : ℕ) {m : ℤ}
    (hm1 : (N : ℤ) - (n : ℤ) + 1 ≤ m) (hm2 : m ≤ N) :
    (discreteLandau N n).eval (m : ℚ) = 0 := by
  have h := aeval_discreteLandau (R := ℚ) N n (m : ℚ)
  simp only [aeval_self_eq_eval] at h
  rw [h]
  have hcast : (m : ℚ) - ((N + 1 : ℕ) : ℚ) = ((m - ((N : ℤ) + 1) : ℤ) : ℚ) := by
    push_cast; ring
  rw [hcast, eval_int_risingBinomial_eq_zero (by omega) (by omega), mul_zero]

/-- On the interior `{1, ..., N - n}`, `(-1) ^ n * discreteLandau N n` is strictly positive. -/
theorem neg_one_pow_mul_aeval_discreteLandau_pos {N n j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + n ≤ N) :
    0 < (-1 : ℝ) ^ n * aeval (j : ℝ) (discreteLandau N n) := by
  rw [aeval_discreteLandau, mul_left_comm]
  refine mul_pos (aeval_risingBinomial_pos_of_gt ?_) (neg_one_pow_mul_aeval_risingBinomial_pos ?_)
  · have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    linarith
  · have : (j : ℝ) + (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj2
    push_cast; linarith

/-- Across `{1, ..., N}`, `(-1) ^ n * (discreteLandau N n).eval j` is nonnegative. -/
theorem neg_one_pow_mul_eval_discreteLandau_nonneg {N n j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ N) :
    0 ≤ (-1 : ℚ) ^ n * (discreteLandau N n).eval (j : ℚ) := by
  by_cases hjn : j + n ≤ N
  · have hreal := neg_one_pow_mul_aeval_discreteLandau_pos hj1 hjn
    rw [aeval_natCast_eq_algebraMap_eval] at hreal
    have hcast : (-1 : ℝ) ^ n * algebraMap ℚ ℝ ((discreteLandau N n).eval (j : ℚ)) =
        (((-1 : ℚ) ^ n * (discreteLandau N n).eval (j : ℚ) : ℚ) : ℝ) := by
      simp
    rw [hcast] at hreal
    exact le_of_lt (Rat.cast_pos.mp hreal)
  · have hzero := eval_int_discreteLandau_eq_zero_of_gt_sub N n (m := (j : ℤ))
      (by omega) (by omega)
    simp only [Int.cast_natCast] at hzero
    rw [hzero, mul_zero]

private lemma backwardDiff_iter_eval_int (P : ℚ[X]) (m : ℕ) (k : ℤ) :
    (backwardDiff (1 : ℚ))^[m] P.eval (k : ℚ) =
      (backwardDiff (1 : ℤ))^[m] (fun z : ℤ ↦ P.eval (z : ℚ)) k := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', backwardDiff_apply,
      backwardDiff_apply, ih k]
    have hcast : (k : ℚ) - 1 = ((k - 1 : ℤ) : ℚ) := by push_cast; ring
    rw [hcast, ih (k - 1)]

private lemma fwdDiff_iter_eval_int (P : ℚ[X]) (m : ℕ) (k : ℤ) :
    (fwdDiff (1 : ℚ))^[m] P.eval (k : ℚ) =
      (fwdDiff (1 : ℤ))^[m] (fun z : ℤ ↦ P.eval (z : ℚ)) k := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, fwdDiff, ih k]
    have hcast : (k : ℚ) + 1 = ((k + 1 : ℤ) : ℚ) := by push_cast; ring
    rw [hcast, ih (k + 1)]

private lemma backwardDiff_iter_discreteLandau_bdry {N n r : ℕ} (hr : r < n) :
    (backwardDiff (1 : ℤ))^[r] (fun k : ℤ ↦ (discreteLandau N n).eval (k : ℚ)) 0 = 0 ∧
    (backwardDiff (1 : ℤ))^[r] (fun k : ℤ ↦ (discreteLandau N n).eval (k : ℚ)) (N : ℤ) = 0 := by
  have hform : ∀ m : ℤ,
      (backwardDiff (1 : ℤ))^[r] (fun k : ℤ ↦ (discreteLandau N n).eval (k : ℚ)) m =
        ∑ j ∈ Finset.range (r + 1),
          ((-1 : ℤ) ^ j * r.choose j) • (discreteLandau N n).eval ((m - (j : ℤ) : ℤ) : ℚ) := by
    intro m
    rw [backwardDiff_iter_eq_sum_range]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  constructor
  · rw [hform 0]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [eval_int_discreteLandau_eq_zero_of_le_zero N n (by omega) (by omega), smul_zero]
  · rw [hform (N : ℤ)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [eval_int_discreteLandau_eq_zero_of_gt_sub N n (by omega) (by omega), smul_zero]

/-- Exact sum of the discrete Landau polynomial over `{1, ..., N}` for arbitrary `N, n : ℕ`:
`(-1) ^ n * ∑_{k=1}^N Lₙ^{(N)}(k) = C(N + n, 2n + 1)`. -/
theorem sum_discreteLandau_eq (N n : ℕ) :
    (-1 : ℚ) ^ n * ∑ k ∈ Finset.Icc 1 N, (discreteLandau N n).eval (k : ℚ) =
      ((N + n).choose (2 * n + 1) : ℚ) := by
  by_cases hn : n < N
  · let f : ℤ → ℚ := fun k ↦ (risingBinomial (2 * n)).eval ((k : ℚ) - 1)
    let g : ℤ → ℚ := fun k ↦ (risingBinomial n).eval ((k : ℚ) - ((N + 1 : ℕ) : ℚ))
    have hf_diff : ∀ r ≤ 2 * n, ∀ k : ℤ,
        (backwardDiff (1 : ℤ))^[r] f k = (risingBinomial (2 * n - r)).eval ((k : ℚ) - 1) := by
      intro r hr
      induction r with
      | zero => intro k; simp [f]
      | succ r ih =>
        intro k
        rw [Function.iterate_succ_apply', backwardDiff_apply, ih (Nat.le_of_succ_le hr),
          ih (Nat.le_of_succ_le hr), show 2 * n - r = (2 * n - (r + 1)) + 1 by omega]
        have hstep := congrFun (backwardDiff_aeval_risingBinomial (R := ℚ) (2 * n - (r + 1)))
          ((k : ℚ) - 1)
        simp only [backwardDiff_apply, aeval_self_eq_eval] at hstep
        have hcast : ((k - 1 : ℤ) : ℚ) - 1 = ((k : ℚ) - 1) - 1 := by push_cast; ring
        rw [hcast]; exact hstep
    have hg_fwd : ∀ r ≤ n, ∀ k : ℤ,
        (fwdDiff (1 : ℤ))^[r] g k =
          (risingBinomial (n - r)).eval ((k : ℚ) + (r : ℚ) - ((N + 1 : ℕ) : ℚ)) := by
      intro r hr
      induction r with
      | zero => intro k; simp [g]
      | succ r ih =>
        intro k
        rw [Function.iterate_succ_apply', fwdDiff, ih (Nat.le_of_succ_le hr),
          ih (Nat.le_of_succ_le hr), show n - r = (n - (r + 1)) + 1 by omega]
        have hstep := congrFun (backwardDiff_aeval_risingBinomial (R := ℚ) (n - (r + 1)))
          ((k : ℚ) + ((r + 1 : ℕ) : ℚ) - ((N + 1 : ℕ) : ℚ))
        simp only [backwardDiff_apply, aeval_self_eq_eval] at hstep
        have h1 : ((k + 1 : ℤ) : ℚ) + (r : ℚ) - ((N + 1 : ℕ) : ℚ) =
            (k : ℚ) + ((r + 1 : ℕ) : ℚ) - ((N + 1 : ℕ) : ℚ) := by push_cast; ring
        have h2 : (k : ℚ) + (r : ℚ) - ((N + 1 : ℕ) : ℚ) =
            ((k : ℚ) + ((r + 1 : ℕ) : ℚ) - ((N + 1 : ℕ) : ℚ)) - 1 := by push_cast; ring
        rw [h1, h2]; exact hstep
    have hsum_eq : ∑ k ∈ Finset.Icc 1 N, (discreteLandau N n).eval (k : ℚ) =
        ∑ k ∈ Finset.Icc (1 : ℤ) ((N - n : ℕ) : ℤ),
          (backwardDiff (1 : ℤ))^[n] f k * g k := by
      have hsplit : ∑ k ∈ Finset.Icc 1 N, (discreteLandau N n).eval (k : ℚ) =
          ∑ k ∈ Finset.Icc 1 (N - n), (discreteLandau N n).eval (k : ℚ) := by
        refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le N n)) ?_).symm
        intro k hk hk'
        rw [Finset.mem_Icc] at hk hk'
        have := eval_int_discreteLandau_eq_zero_of_gt_sub N n (m := (k : ℤ)) (by omega) (by omega)
        simpa using this
      rw [hsplit, ← sum_Icc_nat_eq_int (N - n) (fun k ↦ (backwardDiff (1 : ℤ))^[n] f k * g k)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hae := aeval_discreteLandau (R := ℚ) N n (k : ℚ)
      simp only [aeval_self_eq_eval] at hae
      rw [hae, hf_diff n (by omega), show 2 * n - n = n by omega]
      simp [g]
    have hbdry : ∀ r < n,
        (backwardDiff (1 : ℤ))^[r] f 0 * (fwdDiff (1 : ℤ))^[n - 1 - r] g 1 = 0 ∧
        (backwardDiff (1 : ℤ))^[r] f ((N - n : ℕ) : ℤ) *
          (fwdDiff (1 : ℤ))^[n - 1 - r] g (((N - n : ℕ) : ℤ) + 1) = 0 := by
      intro r hr
      constructor
      · rw [hf_diff r (by omega)]
        have hc : ((0 : ℤ) : ℚ) - 1 = ((-1 : ℤ) : ℚ) := by norm_num
        rw [hc, eval_int_risingBinomial_eq_zero (by omega) (by omega), zero_mul]
      · rw [hg_fwd (n - 1 - r) (by omega)]
        have harg : (((((N - n : ℕ) : ℤ) + 1 : ℤ) : ℚ) + ((n - 1 - r : ℕ) : ℚ) -
            ((N + 1 : ℕ) : ℚ)) = ((-(r : ℤ) - 1 : ℤ) : ℚ) := by
          have h1 : ((N - n : ℕ) : ℚ) = (N : ℚ) - (n : ℚ) := Nat.cast_sub (le_of_lt hn)
          have h2 : ((n - 1 - r : ℕ) : ℚ) = (n : ℚ) - 1 - (r : ℚ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
          push_cast; rw [h1, h2]; ring
        rw [harg, eval_int_risingBinomial_eq_zero (by omega) (by omega), mul_zero]
    rw [hsum_eq, sum_Icc_backwardDiff_iter_mul_eq_of_prod f g (Int.natCast_nonneg (N - n)) n hbdry,
      ← mul_assoc, ← mul_pow, show (-1 : ℚ) * (-1) = 1 by norm_num, one_pow, one_mul]
    have hconst : ∀ k : ℤ, (fwdDiff (1 : ℤ))^[n] g k = 1 := fun k ↦ by
      rw [hg_fwd n le_rfl, Nat.sub_self, risingBinomial_zero, eval_one]
    have hfin : ∑ k ∈ Finset.Icc (1 : ℤ) ((N - n : ℕ) : ℤ), f k * (fwdDiff (1 : ℤ))^[n] g k =
        ∑ j ∈ Finset.range (N - n), aeval (j : ℚ) (risingBinomial (2 * n)) := by
      refine Finset.sum_bij (fun k _ ↦ (k - 1).toNat) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨(j : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [hconst k, mul_one, aeval_self_eq_eval]
        have hcast : (((k - 1).toNat : ℕ) : ℚ) = (k : ℚ) - 1 := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k - 1)
        rw [hcast]
    rw [hfin, show N - n = (N - n - 1) + 1 by omega, sum_range_succ_aeval_risingBinomial,
      aeval_natCast_risingBinomial, show (N - n - 1) + (2 * n + 1) = N + n by omega]
  · have hsum0 : ∑ k ∈ Finset.Icc 1 N, (discreteLandau N n).eval (k : ℚ) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have := eval_int_discreteLandau_eq_zero_of_gt_sub N n (m := (k : ℤ)) (by omega) (by omega)
      simpa using this
    rw [hsum0, mul_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Exact `ℓ¹` sum of `discreteLandau (d + α) α` over `{1, ..., d}`:
`∑_{j=1}^d |L_α^{(d + α)}(j)| = C(d + 2α, 2α + 1)`. -/
theorem sum_Icc_abs_aeval_discreteLandau (d α : ℕ) :
    ∑ j ∈ Finset.Icc 1 d, |aeval (j : ℝ) (discreteLandau (d + α) α)| =
      ((d + 2 * α).choose (2 * α + 1) : ℝ) := by
  have hterm : ∀ j ∈ Finset.Icc 1 d,
      |aeval (j : ℝ) (discreteLandau (d + α) α)| =
        (-1 : ℝ) ^ α * aeval (j : ℝ) (discreteLandau (d + α) α) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hpos := neg_one_pow_mul_aeval_discreteLandau_pos (N := d + α) (n := α) hj.1 (by omega)
    calc |aeval (j : ℝ) (discreteLandau (d + α) α)|
        = |(-1 : ℝ) ^ α| * |aeval (j : ℝ) (discreteLandau (d + α) α)| := by simp
      _ = |(-1 : ℝ) ^ α * aeval (j : ℝ) (discreteLandau (d + α) α)| := (abs_mul _ _).symm
      _ = (-1 : ℝ) ^ α * aeval (j : ℝ) (discreteLandau (d + α) α) := abs_of_pos hpos
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hext : ∑ j ∈ Finset.Icc 1 d, aeval (j : ℝ) (discreteLandau (d + α) α) =
      ∑ j ∈ Finset.Icc 1 (d + α), aeval (j : ℝ) (discreteLandau (d + α) α) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_add_right d α)) ?_
    intro j hj hj'
    rw [Finset.mem_Icc] at hj hj'
    have hq := eval_int_discreteLandau_eq_zero_of_gt_sub (d + α) α (m := (j : ℤ))
      (by omega) (by omega)
    simp only [Int.cast_natCast] at hq
    rw [aeval_natCast_eq_algebraMap_eval, hq, map_zero]
  rw [hext]
  have hcast := congrArg (algebraMap ℚ ℝ) (sum_discreteLandau_eq (d + α) α)
  simp only [map_mul, map_pow, map_neg, map_one, map_sum, map_natCast] at hcast
  simp_rw [aeval_natCast_eq_algebraMap_eval]
  rw [hcast, show d + α + α = d + 2 * α by omega]

/-! ### Discrete Chebyshev polynomials -/

/-- The `n`-th monic discrete Chebyshev polynomial (Szegő §2.8) on `{1, ..., N}`:
`Tₙ^{(N)}(X) = n! * C(2n, n)⁻¹ * (Δⁿ Lₙ^{(N)})(X)`. -/
@[expose] noncomputable def discreteChebyshev (N n : ℕ) : ℚ[X] :=
  C ((n.factorial : ℚ) * ((2 * n).choose n : ℚ)⁻¹) * (bwdDiffLinearMap ^ n) (discreteLandau N n)

/-- Definitional expansion of `discreteChebyshev N n`. -/
theorem discreteChebyshev_def (N n : ℕ) :
    discreteChebyshev N n =
      C ((n.factorial : ℚ) * ((2 * n).choose n : ℚ)⁻¹) *
        (bwdDiffLinearMap ^ n) (discreteLandau N n) :=
  rfl

/-- The degree-`0` discrete Chebyshev polynomial is `1`. -/
@[simp, grind =]
theorem discreteChebyshev_zero (N : ℕ) : discreteChebyshev N 0 = 1 := by
  simp [discreteChebyshev_def]

/-- Every discrete Chebyshev polynomial `discreteChebyshev N n` is monic. -/
theorem discreteChebyshev_monic (N n : ℕ) : (discreteChebyshev N n).Monic := by
  rw [Monic.def, discreteChebyshev_def, leadingCoeff_mul, leadingCoeff_C]
  have hle : n ≤ (discreteLandau N n).natDegree := by rw [natDegree_discreteLandau]; omega
  rw [leadingCoeff_bwdDiffLinearMap_pow hle, natDegree_discreteLandau, leadingCoeff_discreteLandau,
    Nat.descFactorial_eq_factorial_mul_choose]
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch0 : ((2 * n).choose n : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  push_cast
  field_simp

/-- The natural degree of `discreteChebyshev N n` is `n`. -/
@[simp]
theorem natDegree_discreteChebyshev (N n : ℕ) : (discreteChebyshev N n).natDegree = n := by
  have hc0 : C ((n.factorial : ℚ) * ((2 * n).choose n : ℚ)⁻¹) ≠ 0 :=
    C_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega))))))
  have hle : n ≤ (discreteLandau N n).natDegree := by rw [natDegree_discreteLandau]; omega
  have hp0 : (bwdDiffLinearMap ^ n) (discreteLandau N n) ≠ 0 := fun h ↦ by
    have hm := discreteChebyshev_monic N n
    rw [discreteChebyshev_def, h, mul_zero] at hm
    simp [Monic.def] at hm
  rw [discreteChebyshev_def, natDegree_mul hc0 hp0, natDegree_C, zero_add,
    natDegree_bwdDiffLinearMap_pow hle, natDegree_discreteLandau]
  omega

/-- The degree of `discreteChebyshev N n` is `n`. -/
@[simp]
theorem degree_discreteChebyshev (N n : ℕ) : (discreteChebyshev N n).degree = n := by
  rw [degree_eq_natDegree (discreteChebyshev_monic N n).ne_zero, natDegree_discreteChebyshev]

private lemma eval_discreteChebyshev_eq_backwardDiff (N n k : ℕ) :
    (discreteChebyshev N n).eval (k : ℚ) =
      ((n.factorial : ℚ) * ((2 * n).choose n : ℚ)⁻¹) *
        (backwardDiff (1 : ℤ))^[n] (fun m : ℤ ↦ (discreteLandau N n).eval (m : ℚ)) (k : ℤ) := by
  rw [discreteChebyshev_def, eval_mul, eval_C]
  have hae := aeval_bwdDiffLinearMap_pow (R := ℚ) (S := ℚ) n (discreteLandau N n) (k : ℚ)
  simp only [aeval_self_eq_eval] at hae
  rw [hae, ← Int.cast_natCast k, backwardDiff_iter_eval_int]

/-- Discrete orthogonality over `ℚ`: `discreteChebyshev N n` is orthogonal on `{1, ..., N}` to
every polynomial `q : ℚ[X]` of degree strictly less than `n`. -/
theorem sum_discreteChebyshev_mul_eval_eq_zero (N n : ℕ) {q : ℚ[X]} (hq : q.degree < n) :
    ∑ k ∈ Finset.Icc 1 N, (discreteChebyshev N n).eval (k : ℚ) * q.eval (k : ℚ) = 0 := by
  by_cases hq0 : q = 0
  · simp [hq0]
  have hqnat : q.natDegree < n := by
    rw [degree_eq_natDegree hq0] at hq
    exact Nat.cast_lt.mp hq
  have hsum : ∑ k ∈ Finset.Icc 1 N, (discreteChebyshev N n).eval (k : ℚ) * q.eval (k : ℚ) =
      ((n.factorial : ℚ) * ((2 * n).choose n : ℚ)⁻¹) *
        ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          (backwardDiff (1 : ℤ))^[n] (fun m : ℤ ↦ (discreteLandau N n).eval (m : ℚ)) k *
            q.eval (k : ℚ) := by
    rw [← sum_Icc_nat_eq_int, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eval_discreteChebyshev_eq_backwardDiff]
    simp [mul_assoc]
  rw [hsum, sum_Icc_backwardDiff_iter_mul_eq _ _ (Int.natCast_nonneg N) n
    (fun _ hr ↦ backwardDiff_iter_discreteLandau_bdry hr)]
  have hzero : ∀ k : ℤ, (fwdDiff (1 : ℤ))^[n] (fun z : ℤ ↦ q.eval (z : ℚ)) k = 0 := fun k ↦ by
    rw [← fwdDiff_iter_eval_int, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hqnat, Pi.zero_apply]
  simp [hzero]

/-- Discrete orthogonality over any commutative `ℚ`-algebra `R`: `discreteChebyshev N n` is
orthogonal on `{1, ..., N}` to every polynomial `q : R[X]` of degree strictly less than `n`. -/
theorem sum_discreteChebyshev_mul_aeval_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (N n : ℕ) {q : R[X]} (hq : q.degree < n) :
    ∑ k ∈ Finset.Icc 1 N, aeval (k : R) (discreteChebyshev N n) * q.eval (k : R) = 0 := by
  by_cases hq0 : q = 0
  · simp [hq0]
  have hqnat : q.natDegree < n := by
    rw [degree_eq_natDegree hq0] at hq
    exact Nat.cast_lt.mp hq
  simp_rw [eval_eq_sum_range' hqnat, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hpull : ∑ k ∈ Finset.Icc 1 N, aeval (k : R) (discreteChebyshev N n) *
      (q.coeff i * (k : R) ^ i) =
      q.coeff i * ∑ k ∈ Finset.Icc 1 N, aeval (k : R) (discreteChebyshev N n) * (k : R) ^ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull]
  have hqdeg : (X ^ i : ℚ[X]).degree < n := by
    rw [degree_X_pow]
    exact Nat.cast_lt.mpr (Finset.mem_range.mp hi)
  have hcast := congrArg (algebraMap ℚ R) (sum_discreteChebyshev_mul_eval_eq_zero N n hqdeg)
  simp only [map_sum, map_mul, eval_pow, eval_X, map_pow, map_natCast, map_zero] at hcast
  simp_rw [aeval_natCast_eq_algebraMap_eval]
  rw [hcast, mul_zero]

/-- Pairwise discrete orthogonality: distinct discrete Chebyshev polynomials are orthogonal on
`{1, ..., N}`. -/
theorem sum_discreteChebyshev_mul_discreteChebyshev_eq_zero {N m n : ℕ} (hmn : m ≠ n) :
    ∑ k ∈ Finset.Icc 1 N,
      (discreteChebyshev N m).eval (k : ℚ) * (discreteChebyshev N n).eval (k : ℚ) = 0 := by
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hdeg : (discreteChebyshev N m).degree < n := by
      rw [degree_discreteChebyshev]; exact Nat.cast_lt.mpr hlt
    simpa only [mul_comm] using sum_discreteChebyshev_mul_eval_eq_zero N n hdeg
  · have hdeg : (discreteChebyshev N n).degree < m := by
      rw [degree_discreteChebyshev]; exact Nat.cast_lt.mpr hgt
    exact sum_discreteChebyshev_mul_eval_eq_zero N m hdeg

/-- Exact discrete `L²` squared norm of `discreteChebyshev N n` on `{1, ..., N}` (Szegő (2.8.3)):
`∑_{k=1}^N (Tₙ^{(N)}(k))² = (n!)² * C(2n, n)⁻¹ * C(N + n, 2n + 1)`. -/
theorem sum_discreteChebyshev_sq (N n : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ((discreteChebyshev N n).eval (k : ℚ)) ^ 2 =
      ((n.factorial : ℚ) ^ 2) * (((2 * n).choose n : ℚ)⁻¹) * ((N + n).choose (2 * n + 1) : ℚ) := by
  have hsum : ∑ k ∈ Finset.Icc 1 N, ((discreteChebyshev N n).eval (k : ℚ)) ^ 2 =
      ((n.factorial : ℚ) * ((2 * n).choose n : ℚ)⁻¹) *
        ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          (backwardDiff (1 : ℤ))^[n] (fun m : ℤ ↦ (discreteLandau N n).eval (m : ℚ)) k *
            (discreteChebyshev N n).eval (k : ℚ) := by
    rw [← sum_Icc_nat_eq_int, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sq, Int.cast_natCast]
    nth_rw 1 [eval_discreteChebyshev_eq_backwardDiff]
    ring
  rw [hsum, sum_Icc_backwardDiff_iter_mul_eq _ _ (Int.natCast_nonneg N) n
    (fun _ hr ↦ backwardDiff_iter_discreteLandau_bdry hr)]
  have hfwd : ∀ k : ℤ,
      (fwdDiff (1 : ℤ))^[n] (fun z : ℤ ↦ (discreteChebyshev N n).eval (z : ℚ)) k =
        (n.factorial : ℚ) := fun k ↦ by
    rw [← fwdDiff_iter_eval_int]
    have h := congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial (discreteChebyshev N n)) (k : ℚ)
    rw [natDegree_discreteChebyshev, (discreteChebyshev_monic N n).leadingCoeff] at h
    simpa using h
  simp_rw [hfwd]
  rw [← sum_Icc_nat_eq_int (N := N) (f := fun k ↦ (discreteLandau N n).eval (k : ℚ) *
    (n.factorial : ℚ))]
  simp only [Int.cast_natCast, ← Finset.sum_mul]
  have hL := sum_discreteLandau_eq N n
  calc ((n.factorial : ℚ) * ((2 * n).choose n : ℚ)⁻¹) *
        ((-1 : ℚ) ^ n * ((∑ k ∈ Finset.Icc 1 N, (discreteLandau N n).eval (k : ℚ)) *
          (n.factorial : ℚ)))
      = ((n.factorial : ℚ) ^ 2) * (((2 * n).choose n : ℚ)⁻¹) *
          ((-1 : ℚ) ^ n * ∑ k ∈ Finset.Icc 1 N, (discreteLandau N n).eval (k : ℚ)) := by ring
    _ = ((n.factorial : ℚ) ^ 2) * (((2 * n).choose n : ℚ)⁻¹) *
          ((N + n).choose (2 * n + 1) : ℚ) := by
          rw [hL]

/-- Extremal `L²({1, ..., N})` property over `ℂ`: `discreteChebyshev N n` minimizes
`∑_{k=1}^N ‖p(k)‖²` among all monic polynomials `p : ℂ[X]` of degree `n`. -/
theorem sum_aeval_discreteChebyshev_sq_le_complex (N n : ℕ) {p : ℂ[X]} (hpm : p.Monic)
    (hpdeg : p.natDegree = n) :
    ∑ k ∈ Finset.Icc 1 N, ‖aeval (k : ℂ) (discreteChebyshev N n)‖ ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 N, ‖p.eval (k : ℂ)‖ ^ 2 := by
  let Tℂ : ℂ[X] := (discreteChebyshev N n).map (algebraMap ℚ ℂ)
  let q : ℂ[X] := p - Tℂ
  have hTmon : Tℂ.Monic := (discreteChebyshev_monic N n).map (algebraMap ℚ ℂ)
  have hTdeg : Tℂ.natDegree = n := by
    rw [Monic.natDegree_map (discreteChebyshev_monic N n) (algebraMap ℚ ℂ),
      natDegree_discreteChebyshev]
  have hqdeg : q.degree < n := by
    have hlt : (p - Tℂ).degree < p.degree :=
      degree_sub_lt_left (by rw [degree_eq_natDegree hpm.ne_zero, degree_eq_natDegree hTmon.ne_zero,
        hpdeg, hTdeg]) hpm.ne_zero (by rw [hpm.leadingCoeff, hTmon.leadingCoeff])
    rwa [degree_eq_natDegree hpm.ne_zero, hpdeg] at hlt
  have horth := sum_discreteChebyshev_mul_aeval_eq_zero (R := ℂ) N n hqdeg
  have hTreal : ∀ k : ℕ, (aeval (k : ℂ) (discreteChebyshev N n)).im = 0 := fun k ↦ by
    rw [aeval_natCast_eq_algebraMap_eval]
    simp
  have hcross : ∑ k ∈ Finset.Icc 1 N,
      (aeval (k : ℂ) (discreteChebyshev N n)).re * (q.eval (k : ℂ)).re = 0 := by
    have hre := congrArg Complex.re horth
    rw [Complex.re_sum, Complex.zero_re] at hre
    rw [← hre]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.mul_re, hTreal k, zero_mul, sub_zero]
  have hexpand : ∀ k : ℕ, ‖p.eval (k : ℂ)‖ ^ 2 =
      ‖aeval (k : ℂ) (discreteChebyshev N n)‖ ^ 2 + ‖q.eval (k : ℂ)‖ ^ 2 +
        2 * ((aeval (k : ℂ) (discreteChebyshev N n)).re * (q.eval (k : ℂ)).re) := by
    intro k
    have hpq : p.eval (k : ℂ) = aeval (k : ℂ) (discreteChebyshev N n) + q.eval (k : ℂ) := by
      have hTev : Tℂ.eval (k : ℂ) = aeval (k : ℂ) (discreteChebyshev N n) := by
        rw [aeval_def, eval_map]
      simp only [q, eval_sub, hTev]
      ring
    rw [hpq, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im, hTreal k,
      zero_add, mul_zero, add_zero]
    ring
  have hsum_eq : ∑ k ∈ Finset.Icc 1 N, ‖p.eval (k : ℂ)‖ ^ 2 =
      (∑ k ∈ Finset.Icc 1 N, ‖aeval (k : ℂ) (discreteChebyshev N n)‖ ^ 2) +
      ∑ k ∈ Finset.Icc 1 N, ‖q.eval (k : ℂ)‖ ^ 2 := by
    simp_rw [hexpand]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero,
      add_zero]
  rw [hsum_eq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Extremal `L²({1, ..., N})` property over `ℝ`: `discreteChebyshev N n` minimizes
`∑_{k=1}^N (p(k))²` among all monic polynomials `p : ℝ[X]` of degree `n`. -/
theorem sum_aeval_discreteChebyshev_sq_le_real (N n : ℕ) {p : ℝ[X]} (hpm : p.Monic)
    (hpdeg : p.natDegree = n) :
    ∑ k ∈ Finset.Icc 1 N, (aeval (k : ℝ) (discreteChebyshev N n)) ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 N, (p.eval (k : ℝ)) ^ 2 := by
  let pℂ : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have h := sum_aeval_discreteChebyshev_sq_le_complex N n (hpm.map (algebraMap ℝ ℂ))
    (by rw [Monic.natDegree_map hpm (algebraMap ℝ ℂ), hpdeg])
  have hL : ∑ k ∈ Finset.Icc 1 N, ‖aeval (k : ℂ) (discreteChebyshev N n)‖ ^ 2 =
      ∑ k ∈ Finset.Icc 1 N, (aeval (k : ℝ) (discreteChebyshev N n)) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [aeval_natCast_eq_algebraMap_eval, aeval_natCast_eq_algebraMap_eval]
    have hq : algebraMap ℚ ℂ ((discreteChebyshev N n).eval (k : ℚ)) =
        ((algebraMap ℚ ℝ ((discreteChebyshev N n).eval (k : ℚ)) : ℝ) : ℂ) := by simp
    rw [hq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hR : ∑ k ∈ Finset.Icc 1 N, ‖pℂ.eval (k : ℂ)‖ ^ 2 =
      ∑ k ∈ Finset.Icc 1 N, (p.eval (k : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hev : pℂ.eval (k : ℂ) = ((p.eval (k : ℝ) : ℝ) : ℂ) := by
      rw [show (k : ℂ) = algebraMap ℝ ℂ (k : ℝ) by simp, eval_map_apply]; rfl
    rw [hev, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rwa [hL, hR] at h

private lemma norm_sub_re_sq_le (k : ℕ) (z : ℂ) :
    ‖(k : ℂ) - (z.re : ℂ)‖ ^ 2 ≤ ‖(k : ℂ) - z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_sub, mul_zero, add_zero, neg_mul,
    mul_neg, neg_neg]
  nlinarith

private lemma norm_sub_re_sq_lt (k : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖(k : ℂ) - (z.re : ℂ)‖ ^ 2 < ‖(k : ℂ) - z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_sub, mul_zero, add_zero, neg_mul,
    mul_neg, neg_neg]
  nlinarith [sq_pos_of_ne_zero hz]

private lemma norm_eval_multiset_prod_sq (s : Multiset ℂ) (k : ℕ) :
    ‖(s.map fun z ↦ X - C z).prod.eval (k : ℂ)‖ ^ 2 =
      (s.map fun z ↦ ‖(k : ℂ) - z‖ ^ 2).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C,
      norm_mul, mul_pow, ih]

private lemma prod_norm_sub_re_sq_le (s : Multiset ℂ) (k : ℕ) :
    (s.map fun z ↦ ‖(k : ℂ) - (z.re : ℂ)‖ ^ 2).prod ≤
      (s.map fun z ↦ ‖(k : ℂ) - z‖ ^ 2).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hnonneg : 0 ≤ (s.map fun z ↦ ‖(k : ℂ) - (z.re : ℂ)‖ ^ 2).prod :=
      Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg _
    exact mul_le_mul (norm_sub_re_sq_le k a) ih hnonneg (sq_nonneg _)

/-- For `n < N`, the discrete Chebyshev polynomial `discreteChebyshev N n` splits completely over
`ℝ` (all its roots are real). -/
theorem splits_map_real_discreteChebyshev {N n : ℕ} (hn : n < N) :
    ((discreteChebyshev N n).map (algebraMap ℚ ℝ)).Splits := by
  let Tℝ : ℝ[X] := (discreteChebyshev N n).map (algebraMap ℚ ℝ)
  let Tℂ : ℂ[X] := Tℝ.map (algebraMap ℝ ℂ)
  have hTℂ_eq : Tℂ = (discreteChebyshev N n).map (algebraMap ℚ ℂ) := by
    simp only [Tℂ, Tℝ, Polynomial.map_map]; rfl
  have hTℂ_monic : Tℂ.Monic := hTℂ_eq ▸ (discreteChebyshev_monic N n).map (algebraMap ℚ ℂ)
  have hTℂ_deg : Tℂ.natDegree = n := by
    rw [hTℂ_eq, Monic.natDegree_map (discreteChebyshev_monic N n) (algebraMap ℚ ℂ),
      natDegree_discreteChebyshev]
  have hcard : Tℂ.roots.card = n := by
    rw [← hTℂ_deg]
    exact (IsAlgClosed.splits Tℂ).natDegree_eq_card_roots.symm
  have hTℂ_prod : (Tℂ.roots.map fun z ↦ X - C z).prod = Tℂ :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hTℂ_monic (hcard.trans hTℂ_deg.symm)
  let qℝ : ℝ[X] := ((Tℂ.roots.map Complex.re).map fun r ↦ X - C r).prod
  let qℂ : ℂ[X] := qℝ.map (algebraMap ℝ ℂ)
  have hqℂ_monic : qℂ.Monic := (monic_multisetProd_X_sub_C _).map (algebraMap ℝ ℂ)
  have hqℂ_prod : qℂ = ((Tℂ.roots.map fun z ↦ (z.re : ℂ)).map fun z ↦ X - C z).prod := by
    simp only [qℂ, qℝ, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.map_sub, map_X, map_C]
    rfl
  have hqℂ_deg : qℂ.natDegree = n := by
    rw [hqℂ_prod, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, hcard]
  have heval_le : ∀ k : ℕ, ‖qℂ.eval (k : ℂ)‖ ^ 2 ≤ ‖Tℂ.eval (k : ℂ)‖ ^ 2 := fun k ↦ by
    have hq_ev : ‖qℂ.eval (k : ℂ)‖ ^ 2 =
        (Tℂ.roots.map fun z ↦ ‖(k : ℂ) - (z.re : ℂ)‖ ^ 2).prod := by
      rw [hqℂ_prod, norm_eval_multiset_prod_sq, Multiset.map_map]; rfl
    have hT_ev : ‖Tℂ.eval (k : ℂ)‖ ^ 2 = (Tℂ.roots.map fun z ↦ ‖(k : ℂ) - z‖ ^ 2).prod := by
      conv_lhs => rw [← hTℂ_prod]
      exact norm_eval_multiset_prod_sq Tℂ.roots k
    rw [hq_ev, hT_ev]
    exact prod_norm_sub_re_sq_le Tℂ.roots k
  have hall_real : ∀ z ∈ Tℂ.roots, z.im = 0 := by
    intro z₀ hz₀
    by_contra hz₀_im
    have hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 N, ‖Tℂ.eval (k : ℂ)‖ ^ 2 := by
      have hcast := congrArg (algebraMap ℚ ℝ) (sum_discreteChebyshev_sq N n)
      simp only [map_sum, map_pow, map_mul, map_inv₀, map_natCast] at hcast
      have hrew : ∑ k ∈ Finset.Icc 1 N, ‖Tℂ.eval (k : ℂ)‖ ^ 2 =
          ∑ k ∈ Finset.Icc 1 N,
            (algebraMap ℚ ℝ ((discreteChebyshev N n).eval (k : ℚ))) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h1 : Tℂ.eval (k : ℂ) =
            ((algebraMap ℚ ℝ ((discreteChebyshev N n).eval (k : ℚ)) : ℝ) : ℂ) := by
          rw [hTℂ_eq, show (k : ℂ) = algebraMap ℚ ℂ (k : ℚ) by simp, eval_map_apply]; simp
        rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hrew, hcast]
      exact mul_pos (mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) 2)
        (inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))))
        (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    obtain ⟨k₀, hk₀, hk₀_ne⟩ : ∃ k₀ ∈ Finset.Icc 1 N, ‖Tℂ.eval (k₀ : ℂ)‖ ^ 2 ≠ 0 := by
      by_contra h; push Not at h
      exact lt_irrefl 0 (Finset.sum_eq_zero h ▸ hsum_pos)
    have hk₀_pos : 0 < ‖Tℂ.eval (k₀ : ℂ)‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hk₀_ne)
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hz₀
    have hk₀_lt : ‖qℂ.eval (k₀ : ℂ)‖ ^ 2 < ‖Tℂ.eval (k₀ : ℂ)‖ ^ 2 := by
      have hq_sq : ‖qℂ.eval (k₀ : ℂ)‖ ^ 2 =
          ‖(k₀ : ℂ) - (z₀.re : ℂ)‖ ^ 2 * (s.map fun z ↦ ‖(k₀ : ℂ) - (z.re : ℂ)‖ ^ 2).prod := by
        rw [hqℂ_prod, hs, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, eval_mul,
          eval_sub, eval_X, eval_C, norm_mul, mul_pow, norm_eval_multiset_prod_sq,
          Multiset.map_map]
        rfl
      have hT_sq : ‖Tℂ.eval (k₀ : ℂ)‖ ^ 2 =
          ‖(k₀ : ℂ) - z₀‖ ^ 2 * (s.map fun z ↦ ‖(k₀ : ℂ) - z‖ ^ 2).prod := by
        conv_lhs => rw [← hTℂ_prod, hs]
        rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X,
          eval_C, norm_mul, mul_pow, norm_eval_multiset_prod_sq]
      rw [hq_sq, hT_sq]
      have hs_pos : 0 < (s.map fun z ↦ ‖(k₀ : ℂ) - z‖ ^ 2).prod := by
        rw [hT_sq] at hk₀_pos
        have hnonneg : 0 ≤ (s.map fun z ↦ ‖(k₀ : ℂ) - z‖ ^ 2).prod :=
          Multiset.prod_nonneg fun x hx ↦ by
            obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg _
        rcases eq_or_lt_of_le hnonneg with heq | hpos
        · rw [← heq, mul_zero] at hk₀_pos; exact absurd hk₀_pos (lt_irrefl 0)
        · exact hpos
      calc ‖(k₀ : ℂ) - (z₀.re : ℂ)‖ ^ 2 * (s.map fun z ↦ ‖(k₀ : ℂ) - (z.re : ℂ)‖ ^ 2).prod
          ≤ ‖(k₀ : ℂ) - (z₀.re : ℂ)‖ ^ 2 * (s.map fun z ↦ ‖(k₀ : ℂ) - z‖ ^ 2).prod :=
            mul_le_mul_of_nonneg_left (prod_norm_sub_re_sq_le s k₀) (sq_nonneg _)
        _ < ‖(k₀ : ℂ) - z₀‖ ^ 2 * (s.map fun z ↦ ‖(k₀ : ℂ) - z‖ ^ 2).prod :=
            mul_lt_mul_of_pos_right (norm_sub_re_sq_lt k₀ hz₀_im) hs_pos
    have hsum_lt := Finset.sum_lt_sum (fun k _ ↦ heval_le k) ⟨k₀, hk₀, hk₀_lt⟩
    have hmin := sum_aeval_discreteChebyshev_sq_le_complex N n hqℂ_monic hqℂ_deg
    have hTae : ∑ k ∈ Finset.Icc 1 N, ‖Tℂ.eval (k : ℂ)‖ ^ 2 =
        ∑ k ∈ Finset.Icc 1 N, ‖aeval (k : ℂ) (discreteChebyshev N n)‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hTℂ_eq, aeval_def, eval_map]
    linarith
  have hqℂ_eq_Tℂ : qℂ = Tℂ := by
    rw [hqℂ_prod, Multiset.map_map]
    conv_rhs => rw [← hTℂ_prod]
    congr 1
    refine Multiset.map_congr rfl fun z hz ↦ ?_
    have hzre : (z.re : ℂ) = z := Complex.ext rfl (hall_real z hz).symm
    change X - C (z.re : ℂ) = X - C z
    rw [hzre]
  have hTℝ_eq : Tℝ = qℝ :=
    Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective hqℂ_eq_Tℂ.symm
  change Tℝ.Splits
  rw [hTℝ_eq]
  refine Splits.multisetProd fun f hf ↦ ?_
  obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hf
  exact Splits.X_sub_C r

/-! ### Concrete low-degree witnesses -/

/-- Explicit witness at `N = 2, n = 1`: `T₁^{(2)}(X) = X - 3 / 2`. -/
theorem discreteChebyshev_two_one :
    discreteChebyshev 2 1 = X - C (3 / 2 : ℚ) := by
  rw [discreteChebyshev_def, pow_one, bwdDiffLinearMap_apply, discreteLandau_def,
    risingBinomial_one]
  have h1 : (X + 1 : ℚ[X]).comp (X - 1) = X := by simp [add_comp, X_comp, one_comp]
  have h2 : (X + 1 : ℚ[X]).comp (X - C ((2 + 1 : ℕ) : ℚ)) = X - 2 := by
    simp only [add_comp, X_comp, one_comp]
    have hc : C ((2 + 1 : ℕ) : ℚ) = 3 := by rw [← C_ofNat]; norm_num
    rw [hc]; ring
  rw [h1, h2, mul_comp, X_comp, sub_comp, X_comp, ofNat_comp]
  have hc : C (((1 : ℕ).factorial : ℚ) * ((2 * 1).choose 1 : ℚ)⁻¹) = C (1 / 2 : ℚ) := by norm_num
  have hC : C (1 / 2 : ℚ) * 2 = 1 := by rw [← C_ofNat, ← C_mul]; norm_num
  have h32 : C (3 / 2 : ℚ) = C (1 / 2 : ℚ) * 3 := by rw [← C_ofNat, ← C_mul]; norm_num
  rw [hc, h32]
  calc C (1 / 2 : ℚ) * (X * (X - 2) - (X - 1) * (X - 1 - 2))
      = (C (1 / 2 : ℚ) * 2) * X - C (1 / 2 : ℚ) * 3 := by ring
    _ = X - C (1 / 2 : ℚ) * 3 := by rw [hC, one_mul]

/-- Explicit witness at `N = 3, n = 1`: `T₁^{(3)}(X) = X - 2`. -/
theorem discreteChebyshev_three_one :
    discreteChebyshev 3 1 = X - C (2 : ℚ) := by
  rw [discreteChebyshev_def, pow_one, bwdDiffLinearMap_apply, discreteLandau_def,
    risingBinomial_one]
  have h1 : (X + 1 : ℚ[X]).comp (X - 1) = X := by simp [add_comp, X_comp, one_comp]
  have h2 : (X + 1 : ℚ[X]).comp (X - C ((3 + 1 : ℕ) : ℚ)) = X - 3 := by
    simp only [add_comp, X_comp, one_comp]
    have hc : C ((3 + 1 : ℕ) : ℚ) = 4 := by rw [← C_ofNat]; norm_num
    rw [hc]; ring
  rw [h1, h2, mul_comp, X_comp, sub_comp, X_comp, ofNat_comp]
  have hc : C (((1 : ℕ).factorial : ℚ) * ((2 * 1).choose 1 : ℚ)⁻¹) = C (1 / 2 : ℚ) := by norm_num
  have hC : C (1 / 2 : ℚ) * 2 = 1 := by rw [← C_ofNat, ← C_mul]; norm_num
  have h2c : C (2 : ℚ) = C (1 / 2 : ℚ) * 4 := by rw [← C_ofNat, ← C_mul]; norm_num
  rw [hc, h2c]
  calc C (1 / 2 : ℚ) * (X * (X - 3) - (X - 1) * (X - 1 - 3))
      = (C (1 / 2 : ℚ) * 2) * X - C (1 / 2 : ℚ) * 4 := by ring
    _ = X - C (1 / 2 : ℚ) * 4 := by rw [hC, one_mul]

end PaperLib.Polynomial
