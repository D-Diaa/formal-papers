/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Finite-Field Lazy Rademacher Walks

Discrete Fourier analysis, symmetry, unimodality at zero, and Gaussian-comparison monotonicity
for $\mu$-lazy Rademacher walks $\sum_{i \in \iota} \xi_i v_i$ over a prime field $\mathbb{F}_p$,
where $\xi_i \in \{0, 1, -1\}$ takes value $0$ with probability $1 - \mu$ and values $\pm 1$ each
with probability $\mu / 2$.

## Main declarations

* `ProbabilityTheory.lazyTernaryCoeff`, `ProbabilityTheory.lazyTernaryWeight`:
  the ternary step alphabet $\{0, 1, -1\}$ and $\mu$-lazy weight distribution
  $(1 - \mu, \mu / 2, \mu / 2)$.
* `ProbabilityTheory.lazyRademacherProb`, `ProbabilityTheory.lazyRademacherMaxProb`,
  `ProbabilityTheory.rademacherMaxProb`, `ProbabilityTheory.lazyRademacherNeighborhood`:
  point mass, maximum atom probability, classical Rademacher maximum atom probability, and
  half-maximum neighborhood $N_\mu(w)$ over `ZMod p`.
* `ProbabilityTheory.lazyRademacherProb_fourier`:
  exact discrete Fourier formula on `ZMod p` with factors $1 - 2\mu \sin^2(\pi (v_i \xi)/p)$.
* `ProbabilityTheory.lazyRademacherProb_nonneg`, `ProbabilityTheory.sum_lazyRademacherProb_eq_one`,
  `ProbabilityTheory.lazyRademacherProb_neg`, `ProbabilityTheory.lazyRademacherProb_zero_empty`,
  `ProbabilityTheory.lazyRademacherProb_le_zero`, `ProbabilityTheory.lazyRademacherMaxProb_eq_zero`:
  nonnegativity, normalization, sign-flip symmetry, empty-index evaluation, and unimodality at
  `0` for `0 ≤ μ ≤ 1 / 2`.
* `ProbabilityTheory.rademacherMaxProb_eq_card_div`,
  `ProbabilityTheory.rademacherMaxProb_le_lazyRademacherMaxProb`:
  Boolean-cube characterization and comparison $\rho_1(v) \le \rho_\mu(v)$ for $\mu \in (0, 1/8]$
  over odd prime fields.
-/

public section
noncomputable section

open Finset Real
open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Definitions and Basic Evaluation API -/

/-- The ternary step values `(0, 1, -1)` for a lazy Rademacher increment. -/
@[expose] def lazyTernaryCoeff : Fin 3 → ℤ := ![0, 1, -1]

/-- Definitional equation for `lazyTernaryCoeff`. -/
theorem lazyTernaryCoeff_def : lazyTernaryCoeff = ![0, 1, -1] := rfl

@[simp]
theorem lazyTernaryCoeff_zero : lazyTernaryCoeff 0 = 0 := rfl

@[simp]
theorem lazyTernaryCoeff_one : lazyTernaryCoeff 1 = 1 := rfl

@[simp]
theorem lazyTernaryCoeff_two : lazyTernaryCoeff 2 = -1 := rfl

/-- The `μ`-lazy ternary weights `(1 - μ, μ / 2, μ / 2)` on `Fin 3`. -/
@[expose] def lazyTernaryWeight (μ : ℝ) : Fin 3 → ℝ := ![1 - μ, μ / 2, μ / 2]

/-- Definitional equation for `lazyTernaryWeight`. -/
theorem lazyTernaryWeight_def (μ : ℝ) : lazyTernaryWeight μ = ![1 - μ, μ / 2, μ / 2] := rfl

@[simp]
theorem lazyTernaryWeight_zero (μ : ℝ) : lazyTernaryWeight μ 0 = 1 - μ := rfl

@[simp]
theorem lazyTernaryWeight_one (μ : ℝ) : lazyTernaryWeight μ 1 = μ / 2 := rfl

@[simp]
theorem lazyTernaryWeight_two (μ : ℝ) : lazyTernaryWeight μ 2 = μ / 2 := rfl

/-- Point-mass probability `ℙ(∑ i, ξ_i v_i = x)` in `ZMod p` for independent `μ`-lazy ternary
random variables `ξ_i`. -/
@[expose] def lazyRademacherProb {ι : Type*} [Fintype ι] {p : ℕ} (μ : ℝ) (v : ι → ZMod p)
    (x : ZMod p) : ℝ :=
  let _ := Classical.decEq ι
  ∑ ε : ι → Fin 3, (∏ i : ι, lazyTernaryWeight μ (ε i)) *
    if (∑ i : ι, (lazyTernaryCoeff (ε i) : ZMod p) * v i) = x then (1 : ℝ) else 0

/-- Definitional equation for `lazyRademacherProb`. -/
theorem lazyRademacherProb_def {ι : Type*} [Fintype ι] {p : ℕ} (μ : ℝ) (v : ι → ZMod p)
    (x : ZMod p) :
    lazyRademacherProb μ v x =
      let _ := Classical.decEq ι
      ∑ ε : ι → Fin 3, (∏ i : ι, lazyTernaryWeight μ (ε i)) *
        if (∑ i : ι, (lazyTernaryCoeff (ε i) : ZMod p) * v i) = x then (1 : ℝ) else 0 :=
  rfl

/-- Maximum atom probability `max_{x ∈ ZMod p} lazyRademacherProb μ v x`. -/
@[expose] def lazyRademacherMaxProb {ι : Type*} [Fintype ι] {p : ℕ} [NeZero p] (μ : ℝ)
    (v : ι → ZMod p) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : ZMod p ↦ lazyRademacherProb μ v x)

/-- Definitional equation for `lazyRademacherMaxProb`. -/
theorem lazyRademacherMaxProb_def {ι : Type*} [Fintype ι] {p : ℕ} [NeZero p] (μ : ℝ)
    (v : ι → ZMod p) :
    lazyRademacherMaxProb μ v =
      Finset.univ.sup' Finset.univ_nonempty (fun x : ZMod p ↦ lazyRademacherProb μ v x) :=
  rfl

/-- Maximum atom probability of the classical (`μ = 1`) Rademacher walk over `ZMod p`. -/
@[expose] def rademacherMaxProb {ι : Type*} [Fintype ι] {p : ℕ} [NeZero p] (v : ι → ZMod p) : ℝ :=
  lazyRademacherMaxProb 1 v

/-- Definitional equation for `rademacherMaxProb`. -/
theorem rademacherMaxProb_def {ι : Type*} [Fintype ι] {p : ℕ} [NeZero p] (v : ι → ZMod p) :
    rademacherMaxProb v = lazyRademacherMaxProb 1 v :=
  rfl

/-- Half-maximum neighborhood `{x ∈ ZMod p | (1 / 2) * ℙ(X_μ(w) = 0) ≤ ℙ(X_μ(w) = x)}`. -/
@[expose] def lazyRademacherNeighborhood {ι : Type*} [Fintype ι] {p : ℕ} [NeZero p] (μ : ℝ)
    (w : ι → ZMod p) : Finset (ZMod p) :=
  Finset.univ.filter fun x : ZMod p ↦
    (1 / 2 : ℝ) * lazyRademacherProb μ w 0 ≤ lazyRademacherProb μ w x

/-- Definitional equation for `lazyRademacherNeighborhood`. -/
theorem lazyRademacherNeighborhood_def {ι : Type*} [Fintype ι] {p : ℕ} [NeZero p] (μ : ℝ)
    (w : ι → ZMod p) :
    lazyRademacherNeighborhood μ w =
      Finset.univ.filter fun x : ZMod p ↦
        (1 / 2 : ℝ) * lazyRademacherProb μ w 0 ≤ lazyRademacherProb μ w x :=
  rfl

@[simp]
theorem mem_lazyRademacherNeighborhood_iff {ι : Type*} [Fintype ι] {p : ℕ} [NeZero p] (μ : ℝ)
    (w : ι → ZMod p) (x : ZMod p) :
    x ∈ lazyRademacherNeighborhood μ w ↔
      (1 / 2 : ℝ) * lazyRademacherProb μ w 0 ≤ lazyRademacherProb μ w x := by
  simp [lazyRademacherNeighborhood]

/-! ### 2. Discrete Fourier Formula and Basic Properties -/

section DiscreteFourier

private def zmodUnitRoot (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

private def zmodChar (q : ℕ) (t : ZMod q) : ℂ :=
  (zmodUnitRoot q) ^ t.val

private lemma zmodUnitRoot_pow_self {q : ℕ} (hq : q ≠ 0) : (zmodUnitRoot q) ^ q = 1 := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [zmodUnitRoot, ← Complex.exp_nat_mul,
    show (q : ℂ) * (2 * Real.pi * Complex.I / (q : ℂ)) = 2 * Real.pi * Complex.I by field_simp]
  exact Complex.exp_two_pi_mul_I

private lemma zmodUnitRoot_ne_one {q : ℕ} (hq : 1 < q) : zmodUnitRoot q ≠ 1 := by
  intro h; rw [zmodUnitRoot, Complex.exp_eq_one_iff] at h; rcases h with ⟨k, hk⟩
  have hq0 : (0 : ℝ) < q := by positivity
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [show 2 * Real.pi * Complex.I / (q : ℂ) = ((2 * Real.pi / q : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    show (k : ℂ) * (2 * Real.pi * Complex.I) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by
      push_cast; ring] at hk
  have him := congr_arg Complex.im hk
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, zero_mul, add_zero] at him
  have h1 : (1 : ℝ) / q = k := mul_right_cancel₀ hpi.ne' (by rw [← him]; ring)
  have hk_lt : k < 1 :=
    by exact_mod_cast h1.symm.trans_lt ((div_lt_one hq0).mpr (by exact_mod_cast hq))
  have hk_pos : (0 : ℤ) < k := by exact_mod_cast h1.symm.trans_gt (div_pos zero_lt_one hq0)
  omega

private lemma zmodChar_zero (q : ℕ) : zmodChar q 0 = 1 := by simp [zmodChar, ZMod.val_zero]

private lemma zmodChar_add {q : ℕ} (hq : q ≠ 0) (a b : ZMod q) :
    zmodChar q (a + b) = zmodChar q a * zmodChar q b := by
  have : NeZero q := ⟨hq⟩
  simp only [zmodChar, ZMod.val_add]
  calc (zmodUnitRoot q) ^ ((a.val + b.val) % q)
      = ((zmodUnitRoot q) ^ q) ^ ((a.val + b.val) / q) *
          (zmodUnitRoot q) ^ ((a.val + b.val) % q) := by
        rw [zmodUnitRoot_pow_self hq, one_pow, one_mul]
    _ = (zmodUnitRoot q) ^ (a.val + b.val) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ = (zmodUnitRoot q) ^ a.val * (zmodUnitRoot q) ^ b.val := pow_add _ _ _

private lemma zmodChar_neg {q : ℕ} (hq : q ≠ 0) (a : ZMod q) :
    zmodChar q (-a) = (zmodChar q a)⁻¹ := by
  have h := zmodChar_add hq (-a) a; rw [neg_add_cancel, zmodChar_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

private lemma zmodChar_eq_cexp (q : ℕ) (t : ZMod q) :
    zmodChar q t = Complex.exp (2 * Real.pi * (t.val : ℂ) / (q : ℂ) * Complex.I) := by
  rw [zmodChar, zmodUnitRoot, ← Complex.exp_nat_mul]; congr 1; ring

private lemma zmodChar_neg_re (q : ℕ) (t : ZMod q) :
    (zmodChar q (-t)).re = Real.cos (2 * Real.pi * (t.val : ℝ) / q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [zmodChar, zmodUnitRoot]
  · rw [zmodChar_neg hq t, zmodChar_eq_cexp, ← Complex.exp_neg]
    set θ : ℝ := 2 * Real.pi * (t.val : ℝ) / q
    rw [show -((2 * Real.pi * (t.val : ℂ) / (q : ℂ)) * Complex.I) =
        ((-θ : ℝ) : ℂ) * Complex.I by simp only [θ]; push_cast; ring, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re]

private lemma zmodChar_add_neg_div_two {q : ℕ} (hq : q ≠ 0) (t : ZMod q) :
    (zmodChar q t + zmodChar q (-t)) / 2 =
      (Real.cos (2 * Real.pi * (t.val : ℝ) / q) : ℂ) := by
  rw [zmodChar_neg hq t, zmodChar_eq_cexp, ← Complex.exp_neg]
  set θ : ℝ := 2 * Real.pi * (t.val : ℝ) / q
  rw [show (2 * Real.pi * (t.val : ℂ) / (q : ℂ)) * Complex.I = (θ : ℂ) * Complex.I by
      simp only [θ]; push_cast; ring, Complex.exp_mul_I,
    show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  norm_cast; simp [Real.cos_neg, Real.sin_neg]; ring

private lemma sum_zmodChar_mul_eq {q : ℕ} [Fact (Nat.Prime q)] (y : ZMod q) :
    ∑ ξ : ZMod q, zmodChar q (y * ξ) = if y = 0 then (q : ℂ) else 0 := by
  have hprime : Nat.Prime q := Fact.out
  split_ifs with hy
  · subst hy; simp [zmodChar_zero, ZMod.card]
  · have hbij : ∑ ξ : ZMod q, zmodChar q (y * ξ) = ∑ u : ZMod q, zmodChar q u :=
      Fintype.sum_equiv (Equiv.mulLeft₀ y hy) _ _ (fun _ ↦ rfl)
    have hrange : ∑ u : ZMod q, zmodChar q u = ∑ k ∈ Finset.range q, (zmodUnitRoot q) ^ k :=
      Finset.sum_bij (fun u _ ↦ u.val) (fun u _ ↦ Finset.mem_range.mpr (ZMod.val_lt u))
        (fun _ _ _ _ h ↦ ZMod.val_injective q h)
        (fun k hk ↦ ⟨(k : ZMod q), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, hrange, geom_sum_eq (zmodUnitRoot_ne_one hprime.one_lt),
      zmodUnitRoot_pow_self hprime.ne_zero, sub_self, zero_div]

private lemma one_sub_mu_add_mu_cos_two_mul (μ θ : ℝ) :
    (1 - μ) + μ * Real.cos (2 * θ) = 1 - 2 * μ * (Real.sin θ) ^ 2 := by
  rw [Real.cos_two_mul', Real.sin_sq]; ring

/-- Exact discrete Fourier representation of `lazyRademacherProb μ v x` over a prime field
`ZMod p`. -/
theorem lazyRademacherProb_fourier {ι : Type*} [Fintype ι] {p : ℕ} [Fact (Nat.Prime p)]
    (μ : ℝ) (v : ι → ZMod p) (x : ZMod p) :
    lazyRademacherProb μ v x =
      (1 / (p : ℝ)) * ∑ ξ : ZMod p,
        Real.cos (2 * Real.pi * ((x * ξ).val : ℝ) / p) *
          ∏ i : ι, (1 - 2 * μ * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2) := by
  classical
  have hprime : Nat.Prime p := Fact.out
  have hp0 : p ≠ 0 := hprime.ne_zero
  let S : (ι → Fin 3) → ZMod p := fun ε ↦ ∑ i : ι, (lazyTernaryCoeff (ε i) : ZMod p) * v i
  have hind : ∀ ε : ι → Fin 3,
      ((if S ε = x then (1 : ℝ) else 0 : ℝ) : ℂ) =
        (1 / (p : ℂ)) * ∑ ξ : ZMod p, zmodChar p ((S ε - x) * ξ) := by
    intro ε
    have hsum := sum_zmodChar_mul_eq (S ε - x)
    split_ifs at hsum with hEq1
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (sub_eq_zero.mp hEq1))),
        hsum, one_div_mul_cancel (Nat.cast_ne_zero.mpr hp0)]
      norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hEq1 (sub_eq_zero.mpr h))),
        hsum, mul_zero]
      norm_num
  have hprod : ∀ ξ : ZMod p,
      ∑ ε : ι → Fin 3, (∏ i : ι, (lazyTernaryWeight μ (ε i) : ℂ)) *
          zmodChar p ((S ε - x) * ξ) =
        zmodChar p (-x * ξ) * ∏ i : ι,
          ((1 - 2 * μ * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2 : ℝ) : ℂ) := by
    intro ξ
    have hdecomp : ∀ ε : ι → Fin 3,
        (∏ i : ι, (lazyTernaryWeight μ (ε i) : ℂ)) * zmodChar p ((S ε - x) * ξ) =
          zmodChar p (-x * ξ) * ∏ i : ι,
            ((lazyTernaryWeight μ (ε i) : ℂ) *
              zmodChar p ((lazyTernaryCoeff (ε i) : ZMod p) * v i * ξ)) := by
      intro ε
      have harg : (S ε - x) * ξ =
          -x * ξ + ∑ i : ι, (lazyTernaryCoeff (ε i) : ZMod p) * v i * ξ := by
        rw [sub_eq_add_neg, add_mul, add_comm, neg_mul]; congr 1
        simp only [S, Finset.sum_mul]
      rw [harg, zmodChar_add hp0]
      have hchar_prod : zmodChar p (∑ i : ι, (lazyTernaryCoeff (ε i) : ZMod p) * v i * ξ) =
          ∏ i : ι, zmodChar p ((lazyTernaryCoeff (ε i) : ZMod p) * v i * ξ) := by
        induction (Finset.univ : Finset ι) using Finset.induction_on with
        | empty => simp [zmodChar_zero]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zmodChar_add hp0, ih]
      rw [hchar_prod, Finset.prod_mul_distrib]; ring
    simp_rw [hdecomp, ← Finset.mul_sum]; congr 1
    rw [← Fintype.prod_sum (fun (i : ι) (k : Fin 3) ↦
      (lazyTernaryWeight μ k : ℂ) * zmodChar p ((lazyTernaryCoeff k : ZMod p) * v i * ξ))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_three]
    simp only [lazyTernaryWeight_zero, lazyTernaryWeight_one, lazyTernaryWeight_two,
      lazyTernaryCoeff_zero, lazyTernaryCoeff_one, lazyTernaryCoeff_two,
      Int.cast_zero, zero_mul, zmodChar_zero, mul_one, Int.cast_one, one_mul,
      Int.cast_neg, neg_mul]
    have hcos_eq : ((μ / 2 : ℝ) : ℂ) * zmodChar p (v i * ξ) +
        ((μ / 2 : ℝ) : ℂ) * zmodChar p (-(v i * ξ)) =
        (μ : ℂ) * (Real.cos (2 * Real.pi * ((v i * ξ).val : ℝ) / p) : ℂ) := by
      rw [show ((μ / 2 : ℝ) : ℂ) = (μ : ℂ) / 2 by push_cast; rfl]
      linear_combination (μ : ℂ) * zmodChar_add_neg_div_two hp0 (v i * ξ)
    have hangle : 2 * Real.pi * ((v i * ξ).val : ℝ) / p =
        2 * (Real.pi * ((v i * ξ).val : ℝ) / p) := by ring
    calc ((1 - μ : ℝ) : ℂ) + ((μ / 2 : ℝ) : ℂ) * zmodChar p (v i * ξ) +
          ((μ / 2 : ℝ) : ℂ) * zmodChar p (-(v i * ξ))
        = ((1 - μ : ℝ) : ℂ) + (((μ / 2 : ℝ) : ℂ) * zmodChar p (v i * ξ) +
            ((μ / 2 : ℝ) : ℂ) * zmodChar p (-(v i * ξ))) := by ring
      _ = ((1 - μ : ℝ) : ℂ) + (μ : ℂ) *
            (Real.cos (2 * Real.pi * ((v i * ξ).val : ℝ) / p) : ℂ) := by rw [hcos_eq]
      _ = (((1 - μ) + μ * Real.cos (2 * (Real.pi * ((v i * ξ).val : ℝ) / p)) : ℝ) : ℂ) := by
            rw [hangle]; push_cast; ring
      _ = ((1 - 2 * μ * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2 : ℝ) : ℂ) := by
            rw [one_sub_mu_add_mu_cos_two_mul]
  have hcast : ((lazyRademacherProb μ v x : ℝ) : ℂ) =
      (1 / (p : ℂ)) * ∑ ξ : ZMod p, zmodChar p (-x * ξ) * ∏ i : ι,
        ((1 - 2 * μ * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2 : ℝ) : ℂ) := by
    rw [lazyRademacherProb_def, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, Complex.ofReal_prod]
    rw [Finset.sum_congr rfl fun ε _ ↦
      congr_arg ((∏ i : ι, (lazyTernaryWeight μ (ε i) : ℂ)) * ·) (hind ε)]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [← hprod ξ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ ↦ by ring
  have hre := congr_arg Complex.re hcast
  rw [Complex.ofReal_re, show (1 / (p : ℂ)) = ((1 / (p : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_sum] at hre
  rw [hre]; congr 1
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [← Complex.ofReal_prod, neg_mul, mul_comm, Complex.re_ofReal_mul, zmodChar_neg_re, mul_comm]

end DiscreteFourier

/-! ### 3. Nonnegativity, Normalization, Symmetry, and Maximum at Zero -/

private lemma lazyTernaryWeight_nonneg {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (k : Fin 3) :
    0 ≤ lazyTernaryWeight μ k := by
  fin_cases k <;> simp <;> linarith

/-- Every point-mass probability of a `μ`-lazy Rademacher walk (`0 ≤ μ ≤ 1`) is nonnegative. -/
theorem lazyRademacherProb_nonneg {ι : Type*} [Fintype ι] {p : ℕ} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (v : ι → ZMod p) (x : ZMod p) :
    0 ≤ lazyRademacherProb μ v x := by
  simp only [lazyRademacherProb_def]
  refine Finset.sum_nonneg fun ε _ ↦ mul_nonneg ?_ ?_
  · exact Finset.prod_nonneg fun i _ ↦ lazyTernaryWeight_nonneg hμ0 hμ1 (ε i)
  · split_ifs <;> norm_num

/-- The point-mass probabilities of a `μ`-lazy Rademacher walk sum to `1` over `ZMod p`. -/
theorem sum_lazyRademacherProb_eq_one {ι : Type*} [Fintype ι] {p : ℕ} [NeZero p] (μ : ℝ)
    (v : ι → ZMod p) :
    ∑ x : ZMod p, lazyRademacherProb μ v x = 1 := by
  simp only [lazyRademacherProb_def]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
  let _ := Classical.decEq ι
  rw [← Fintype.prod_sum (fun (_ : ι) (k : Fin 3) ↦ lazyTernaryWeight μ k)]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [Fin.sum_univ_three]; simp; ring

private def negFin3 : Fin 3 → Fin 3 := ![0, 2, 1]

private lemma negFin3_involutive : Function.Involutive negFin3 := fun k ↦ by
  fin_cases k <;> rfl

private lemma lazyTernaryWeight_negFin3 (μ : ℝ) (k : Fin 3) :
    lazyTernaryWeight μ (negFin3 k) = lazyTernaryWeight μ k := by
  fin_cases k <;> rfl

private lemma lazyTernaryCoeff_negFin3 (k : Fin 3) :
    lazyTernaryCoeff (negFin3 k) = -lazyTernaryCoeff k := by
  fin_cases k <;> rfl

/-- Symmetry of the `μ`-lazy Rademacher walk: `ℙ(X_μ(v) = -x) = ℙ(X_μ(v) = x)`. -/
theorem lazyRademacherProb_neg {ι : Type*} [Fintype ι] {p : ℕ} (μ : ℝ)
    (v : ι → ZMod p) (x : ZMod p) :
    lazyRademacherProb μ v (-x) = lazyRademacherProb μ v x := by
  classical
  simp only [lazyRademacherProb_def]
  let e : (ι → Fin 3) ≃ (ι → Fin 3) :=
    Equiv.piCongrRight fun _ ↦ negFin3_involutive.toPerm negFin3
  refine Fintype.sum_equiv e _ _ fun ε ↦ ?_
  have hwt : ∏ i : ι, lazyTernaryWeight μ (e ε i) = ∏ i : ι, lazyTernaryWeight μ (ε i) :=
    Finset.prod_congr rfl fun i _ ↦ lazyTernaryWeight_negFin3 μ (ε i)
  have hsum : ∑ i : ι, (lazyTernaryCoeff (e ε i) : ZMod p) * v i =
      -(∑ i : ι, (lazyTernaryCoeff (ε i) : ZMod p) * v i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (lazyTernaryCoeff (negFin3 (ε i)) : ZMod p) * v i =
      -((lazyTernaryCoeff (ε i) : ZMod p) * v i)
    rw [lazyTernaryCoeff_negFin3, Int.cast_neg, neg_mul]
  rw [hwt, hsum]
  congr 2
  exact propext neg_eq_iff_eq_neg.symm

/-- On an empty index set, the `μ`-lazy Rademacher walk hits `0` with probability `1`. -/
theorem lazyRademacherProb_zero_empty {ι : Type*} [Fintype ι] [IsEmpty ι] {p : ℕ}
    (μ : ℝ) (v : ι → ZMod p) :
    lazyRademacherProb μ v 0 = 1 := by
  simp only [lazyRademacherProb_def]
  rw [Finset.sum_congr (congr_arg (@Finset.univ (ι → Fin 3)) (Subsingleton.elim _ _))
    (fun _ _ ↦ rfl), Fintype.sum_unique]
  simp

private lemma one_sub_two_mul_mu_sin_sq_nonneg {μ : ℝ} (hμ1 : μ ≤ 1 / 2)
    (θ : ℝ) : 0 ≤ 1 - 2 * μ * (Real.sin θ) ^ 2 := by
  have hsin0 : 0 ≤ (Real.sin θ) ^ 2 := sq_nonneg _
  have hsin1 : (Real.sin θ) ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  nlinarith

/-- For `μ ≤ 1/2` over a prime field `ZMod p`, the `μ`-lazy Rademacher walk achieves its
maximum atom probability at `0`. -/
theorem lazyRademacherProb_le_zero {ι : Type*} [Fintype ι] {p : ℕ} [Fact (Nat.Prime p)]
    {μ : ℝ} (hμ1 : μ ≤ 1 / 2) (v : ι → ZMod p) (x : ZMod p) :
    lazyRademacherProb μ v x ≤ lazyRademacherProb μ v 0 := by
  rw [lazyRademacherProb_fourier μ v x, lazyRademacherProb_fourier μ v 0]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  gcongr with ξ _
  · exact Finset.prod_nonneg fun i _ ↦ one_sub_two_mul_mu_sin_sq_nonneg hμ1 _
  · rw [zero_mul, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
    exact Real.cos_le_one _

/-- For `μ ≤ 1/2` over a prime field `ZMod p`, `lazyRademacherMaxProb μ v` equals
`lazyRademacherProb μ v 0`. -/
theorem lazyRademacherMaxProb_eq_zero {ι : Type*} [Fintype ι] {p : ℕ} [Fact (Nat.Prime p)]
    {μ : ℝ} (hμ1 : μ ≤ 1 / 2) (v : ι → ZMod p) :
    lazyRademacherMaxProb μ v = lazyRademacherProb μ v 0 := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun x _ ↦ lazyRademacherProb_le_zero hμ1 v x
  · exact Finset.le_sup' (fun x : ZMod p ↦ lazyRademacherProb μ v x) (Finset.mem_univ (0 : ZMod p))

/-! ### 4. Boolean-Cube Equivalence and Lazy Monotonicity -/

private def boolToFin3 (b : Bool) : Fin 3 := if b then 1 else 2

/-- `rademacherMaxProb v` equals the supremum over `x : ZMod p` of the Boolean-cube atom
probabilities `#{ε : ι → Bool | ∑ i, (±1) * v i = x} / 2 ^ |ι|`. -/
theorem rademacherMaxProb_eq_card_div {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [NeZero p]
    (v : ι → ZMod p) :
    rademacherMaxProb v =
      ⨆ x : ZMod p,
        ((Finset.univ.filter fun ε : ι → Bool ↦
            (∑ i : ι, (if ε i then (1 : ZMod p) else -1) * v i) = x).card : ℝ) /
          (2 : ℝ) ^ Fintype.card ι := by
  classical
  rw [rademacherMaxProb_def, lazyRademacherMaxProb_def, Finset.sup'_univ_eq_ciSup]
  congr 1; ext x
  simp only [lazyRademacherProb_def]
  have hzero : ∀ ε : ι → Fin 3, (∃ i : ι, ε i = 0) →
      (∏ i : ι, lazyTernaryWeight 1 (ε i)) *
        (if (∑ i : ι, (lazyTernaryCoeff (ε i) : ZMod p) * v i) = x then (1 : ℝ) else 0) = 0 := by
    rintro ε ⟨i, hi⟩
    have hpi : ∏ j : ι, lazyTernaryWeight 1 (ε j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hpi, zero_mul]
  let φ : (ι → Bool) → (ι → Fin 3) := fun b i ↦ boolToFin3 (b i)
  have hφ_inj : Function.Injective φ := by
    intro b₁ b₂ h; ext i
    have hi := congr_fun h i
    dsimp [φ, boolToFin3] at hi
    cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp [hb1, hb2] at hi ⊢
  have hφ_wt : ∀ b : ι → Bool, ∏ i : ι, lazyTernaryWeight 1 (φ b i) =
      1 / (2 : ℝ) ^ Fintype.card ι := by
    intro b
    have hcoord : ∀ i : ι, lazyTernaryWeight 1 (φ b i) = 1 / 2 := fun i ↦ by
      dsimp [φ, boolToFin3]
      cases b i <;> simp
    simp_rw [hcoord, Finset.prod_const, Finset.card_univ, one_div, inv_pow]
  have hφ_sum : ∀ b : ι → Bool,
      ∑ i : ι, (lazyTernaryCoeff (φ b i) : ZMod p) * v i =
        ∑ i : ι, (if b i then (1 : ZMod p) else -1) * v i := by
    intro b; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [φ, boolToFin3]
    cases b i <;> simp
  have hsum_img :
      ∑ ε : ι → Fin 3, (∏ i : ι, lazyTernaryWeight 1 (ε i)) *
          (if (∑ i : ι, (lazyTernaryCoeff (ε i) : ZMod p) * v i) = x then (1 : ℝ) else 0) =
        ∑ b : ι → Bool, (∏ i : ι, lazyTernaryWeight 1 (φ b i)) *
          (if (∑ i : ι, (lazyTernaryCoeff (φ b i) : ZMod p) * v i) = x then (1 : ℝ) else 0) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ)),
      Finset.sum_image hφ_inj.injOn]
    intro ε _ hnot
    refine hzero ε ?_
    by_contra! hne
    apply hnot
    refine Finset.mem_image.mpr ⟨fun i ↦ decide (ε i = 1), Finset.mem_univ _, ?_⟩
    ext i
    have hi := hne i
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, ε i = k := ⟨ε i, rfl⟩
    fin_cases k
    · exact False.elim (hi hk)
    · simp [φ, boolToFin3, hk]
    · simp [φ, boolToFin3, hk]
  rw [Finset.sum_congr (congr_arg (@Finset.univ (ι → Fin 3)) (Subsingleton.elim _ _))
    (fun _ _ ↦ rfl), hsum_img]
  simp_rw [hφ_wt, hφ_sum]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  ring

private lemma abs_cos_le_exp_neg_half_sin_sq (φ : ℝ) :
    |Real.cos φ| ≤ Real.exp (-(Real.sin φ) ^ 2 / 2) := by
  have hsq : |Real.cos φ| ^ 2 ≤ (Real.exp (-(Real.sin φ) ^ 2 / 2)) ^ 2 := by
    rw [sq_abs, ← Real.exp_nat_mul,
      show (2 : ℕ) * (-(Real.sin φ) ^ 2 / 2) = -(Real.sin φ) ^ 2 by push_cast; ring]
    have hcos_sq : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
    linarith [Real.add_one_le_exp (-(Real.sin φ) ^ 2)]
  exact abs_le_of_sq_le_sq' hsq (Real.exp_pos _).le |>.2

private lemma sin_sq_two_pi_val_eq_sin_sq_pi_two_mul_val {p : ℕ} [Fact (Nat.Prime p)]
    (a : ZMod p) :
    (Real.sin (2 * Real.pi * (a.val : ℝ) / p)) ^ 2 =
      (Real.sin (Real.pi * ((2 * a).val : ℝ) / p)) ^ 2 := by
  have hprime : Nat.Prime p := Fact.out
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  have hmod : (((2 * a).val : ℤ) : ZMod p) = ((2 * (a.val : ℤ) : ℤ) : ZMod p) := by simp
  obtain ⟨k, hk⟩ : (p : ℤ) ∣ ((2 * a).val : ℤ) - 2 * (a.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, sub_self]
  have hangle : Real.pi * ((2 * a).val : ℝ) / p =
      2 * Real.pi * (a.val : ℝ) / p + (k : ℝ) * Real.pi := by
    have hkR : ((2 * a).val : ℝ) = 2 * (a.val : ℝ) + (p : ℝ) * (k : ℝ) := by
      exact_mod_cast eq_add_of_sub_eq' hk
    field_simp; linarith
  rw [hangle]
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show ((m + m : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  · rw [show ((2 * m + 1 : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) + Real.pi by
      push_cast; ring, ← add_assoc, Real.sin_add_pi, Real.sin_add_int_mul_two_pi, neg_sq]

private lemma exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h1t : 0 < 1 - t := by linarith
  rw [show -2 * t = -(2 * t) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1t]
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * t by linarith) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
  have hfact2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  rw [hfact2] at hsum
  have hpoly : (1 - t)⁻¹ ≤ 1 + 2 * t + (2 * t) ^ 2 / 2 := by
    rw [inv_le_iff_one_le_mul₀ h1t]
    nlinarith [sq_nonneg t]
  exact hpoly.trans hsum

private lemma exp_neg_half_sin_sq_le_lazy_factor {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 8)
    (θ : ℝ) :
    Real.exp (-(Real.sin θ) ^ 2 / 2) ≤ 1 - 2 * μ * (Real.sin θ) ^ 2 := by
  have hsin0 : 0 ≤ (Real.sin θ) ^ 2 := sq_nonneg _
  have hsin1 : (Real.sin θ) ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  set t : ℝ := 2 * μ * (Real.sin θ) ^ 2
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by nlinarith
  have h2t : 2 * t ≤ (Real.sin θ) ^ 2 / 2 := by
    have h8μ : 8 * μ * (Real.sin θ) ^ 2 ≤ 1 * (Real.sin θ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hsin0
    have h4t_eq : 4 * t = 8 * μ * (Real.sin θ) ^ 2 := by simp only [t]; ring
    linarith
  calc Real.exp (-(Real.sin θ) ^ 2 / 2)
      ≤ Real.exp (-2 * t) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1 - t := exp_neg_two_mul_le_one_sub ht0 ht1

private lemma zmod_two_ne_zero {p : ℕ} [Fact (Nat.Prime p)] (hq_odd : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  have hprime : Nat.Prime p := Fact.out
  intro h; rw [← Nat.cast_two, ZMod.natCast_eq_zero_iff] at h
  exact hq_odd (by have := Nat.le_of_dvd zero_lt_two h; have := hprime.two_le; omega)

private lemma rademacherProb_le_sum_exp_neg_half_sinSqEnergy {ι : Type*} [Fintype ι]
    {p : ℕ} [Fact (Nat.Prime p)] (hq_odd : p ≠ 2) (v : ι → ZMod p) (x : ZMod p) :
    lazyRademacherProb 1 v x ≤
      (1 / (p : ℝ)) * ∑ η : ZMod p,
        ∏ i : ι, Real.exp (-(Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2 / 2) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have h2_ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hq_odd
  rw [lazyRademacherProb_fourier 1 v x]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ ξ : ZMod p, Real.cos (2 * Real.pi * ((x * ξ).val : ℝ) / p) *
          ∏ i : ι, (1 - 2 * 1 * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2)
      ≤ ∑ ξ : ZMod p, ∏ i : ι,
          Real.exp (-(Real.sin (Real.pi * ((v i * (2 * ξ)).val : ℝ) / p)) ^ 2 / 2) := by
        refine Finset.sum_le_sum fun ξ _ ↦ ?_
        have h1 : Real.cos (2 * Real.pi * ((x * ξ).val : ℝ) / p) *
            ∏ i : ι, (1 - 2 * 1 * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2) ≤
            1 * ∏ i : ι, |1 - 2 * 1 * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2| := by
          have habs_prod :
              |∏ i : ι, (1 - 2 * 1 * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2)| =
                ∏ i : ι, |1 - 2 * 1 * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2| :=
            Finset.abs_prod _ _
          rw [← habs_prod, one_mul]
          calc Real.cos (2 * Real.pi * ((x * ξ).val : ℝ) / p) *
                ∏ i : ι, (1 - 2 * 1 * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2)
              ≤ |Real.cos (2 * Real.pi * ((x * ξ).val : ℝ) / p) *
                  ∏ i : ι, (1 - 2 * 1 * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2)| :=
                le_abs_self _
            _ = |Real.cos (2 * Real.pi * ((x * ξ).val : ℝ) / p)| *
                  |∏ i : ι, (1 - 2 * 1 * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2)| :=
                abs_mul _ _
            _ ≤ |∏ i : ι, (1 - 2 * 1 * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2)| := by
                have := Real.abs_cos_le_one (2 * Real.pi * ((x * ξ).val : ℝ) / p)
                nlinarith [abs_nonneg
                  (∏ i : ι, (1 - 2 * 1 * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2))]
        rw [one_mul] at h1
        refine h1.trans ?_
        gcongr with i _
        have hcos_eq : 1 - 2 * 1 * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2 =
            Real.cos (2 * Real.pi * ((v i * ξ).val : ℝ) / p) := by
          rw [show 2 * Real.pi * ((v i * ξ).val : ℝ) / p =
            2 * (Real.pi * ((v i * ξ).val : ℝ) / p) by ring, Real.cos_two_mul', Real.sin_sq]
          ring
        rw [hcos_eq]
        refine (abs_cos_le_exp_neg_half_sin_sq _).trans_eq ?_
        rw [sin_sq_two_pi_val_eq_sin_sq_pi_two_mul_val (v i * ξ), mul_left_comm]
    _ = ∑ η : ZMod p, ∏ i : ι,
          Real.exp (-(Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2 / 2) :=
        Fintype.sum_equiv (Equiv.mulLeft₀ (2 : ZMod p) h2_ne) _ _ (fun _ ↦ rfl)

/-- For `μ ∈ (0, 1/8]` over an odd prime field `ZMod p`, the classical Rademacher maximum atom
probability is bounded above by the `μ`-lazy Rademacher maximum atom probability. -/
theorem rademacherMaxProb_le_lazyRademacherMaxProb {ι : Type*} [Fintype ι]
    {p : ℕ} [Fact (Nat.Prime p)] (hq_odd : p ≠ 2) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 8)
    (v : ι → ZMod p) :
    rademacherMaxProb v ≤ lazyRademacherMaxProb μ v := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  rw [rademacherMaxProb_def, lazyRademacherMaxProb_def,
    lazyRademacherMaxProb_eq_zero (by linarith)]
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  refine (rademacherProb_le_sum_exp_neg_half_sinSqEnergy hq_odd v x).trans ?_
  rw [lazyRademacherProb_fourier μ v 0]
  gcongr with η _
  rw [zero_mul, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, one_mul]
  gcongr with i _
  exact exp_neg_half_sin_sq_le_lazy_factor hμ0 hμ1 _

end ProbabilityTheory
end
end
