/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Tijdeman Distance Products, Lagrange Node Bounds, and Siegel's Box Principle

This module formalizes lower bounds on products of absolute values of finite sets of nonzero
integers, Tijdeman's integer distance product estimate
$\prod_{a \in S \setminus \{a_1\}} |a_1 - a| \ge \frac{(\#S - 1)!}{2^{\#S - 1}}$,
Lagrange interpolation node ratio bounds bridged directly to Mathlib's canonical
`Lagrange.basis`, box-range extrema for integer linear forms (`PaperLib.Int.linearFormBoxMin`,
`PaperLib.Int.linearFormBoxMax`), and Siegel's box-principle theorems over $\mathbb{Z}$ in
coordinate-sum, `Matrix.mulVec`, and `Fin m`/`Fin n` forms. For norm-based formulations of Siegel's
lemma, see `Mathlib.NumberTheory.SiegelsLemma`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Int.linearFormBoxMin`, `PaperLib.Int.linearFormBoxMax`: lower and upper box endpoints
  for integer linear forms on $\{0, \dots, B\}^\kappa$.

## Main results

- `PaperLib.Int.card_le_two_mul_of_zero_notMem`,
  `PaperLib.Int.exists_mem_card_le_two_mul_natAbs_of_zero_notMem`,
  `PaperLib.Int.factorial_div_two_pow_le_prod_abs_of_zero_notMem`,
  `PaperLib.Int.factorial_div_two_pow_le_prod_abs_sub`,
  `PaperLib.Int.factorial_div_two_pow_le_prod_abs_sub_right`,
  `PaperLib.Int.factorial_div_two_pow_le_prod_abs_sub_fin`:
  nonzero integer counting and product bounds, and Tijdeman's integer distance product estimates.
- `PaperLib.Int.prod_inv_abs_sub_le_two_pow_div_factorial`,
  `PaperLib.Int.prod_abs_div_abs_sub_le_pow_div_factorial`,
  `PaperLib.Int.prod_abs_div_abs_sub_le_two_pow_mul_exp`,
  `PaperLib.Int.prod_abs_div_abs_sub_le_two_mul_exp_pow`,
  `PaperLib.Lagrange.abs_eval_lagrangeBasis_eq_prod_abs_div`,
  `PaperLib.Lagrange.abs_eval_lagrangeBasis_le_pow_div_factorial`,
  `PaperLib.Lagrange.abs_eval_lagrangeBasis_le_two_pow_mul_exp`,
  `PaperLib.Lagrange.abs_eval_lagrangeBasis_le_two_mul_exp_pow`:
  Lagrange interpolation node ratio estimates and bounds on `Lagrange.basis`.
- `PaperLib.Int.linearFormBoxMin_le_sum_mul`,
  `PaperLib.Int.sum_mul_le_linearFormBoxMax`,
  `PaperLib.Int.linearFormBoxMax_sub_linearFormBoxMin`,
  `PaperLib.Int.exists_ne_zero_int_vec_sum_eq_zero_of_pow_lt`,
  `PaperLib.Int.exists_ne_zero_int_vec_sum_eq_zero`,
  `PaperLib.Int.exists_ne_zero_int_vec_sum_eq_zero_of_abs_le`,
  `PaperLib.Int.exists_ne_zero_int_vec_sum_eq_zero_of_two_mul_card_le`,
  `PaperLib.Int.exists_ne_zero_int_vec_sum_eq_zero_of_two_mul_card_le_real`,
  `PaperLib.Int.exists_ne_zero_int_vec_sum_eq_zero_fin`,
  `PaperLib.Int.exists_ne_zero_int_vec_sum_eq_zero_of_two_mul_le_fin`,
  `PaperLib.Int.exists_ne_zero_int_vec_sum_eq_zero_of_two_mul_le_real_fin`,
  `PaperLib.Int.Matrix.exists_int_vec_mulVec_eq_zero_of_pow_lt`,
  `PaperLib.Int.Matrix.exists_int_vec_mulVec_eq_zero_bound`,
  `PaperLib.Int.Matrix.exists_int_vec_mulVec_eq_zero_fin`:
  box extrema bounds and Siegel's box principle over $\mathbb{Z}$ in coordinate-sum,
  `Matrix.mulVec`, and `Fin m`/`Fin n` forms.

## References

* C. L. Siegel, *Über einige Anwendungen diophantischer Approximationen* (1929), Abhandlungen der
  Preußischen Akademie der Wissenschaften, Physikalisch-Mathematische Klasse 1, §1, Hilfssatz.
* A. Baker, *Transcendental Number Theory* (1975), Cambridge University Press, Chapters 2--3.
* [M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*][hindrysilverman00]
  (2000), Graduate Texts in Mathematics 201, Appendix D, §D.4.
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups* (2000), Grundlehren der
  mathematischen Wissenschaften 326, Chapter 4, §4.3.

## Tags

Tijdeman distance product, Lagrange interpolation, Siegel's lemma, box principle, linear forms,
transcendental number theory
-/

public section

namespace PaperLib

namespace Int

section TijdemanDistanceProduct

open Finset

/-- For any finite set $T \subseteq \mathbb{Z} \setminus \{0\}$ and $B \in \mathbb{N}$ such that
$|x| \le B$ for all $x \in T$, $\#T \le 2 B$. -/
theorem card_le_two_mul_of_zero_notMem {T : Finset ℤ} {B : ℕ} (h0 : (0 : ℤ) ∉ T)
    (hB : ∀ x ∈ T, x.natAbs ≤ B) : #T ≤ 2 * B := by
  have hsub : T ⊆ (Icc (-(B : ℤ)) (B : ℤ)).erase 0 := fun x hx ↦ by
    rw [mem_erase, mem_Icc]
    have hxB := hB x hx
    exact ⟨fun h ↦ h0 (h ▸ hx), by omega, by omega⟩
  have hcard : #((Icc (-(B : ℤ)) (B : ℤ)).erase 0) = 2 * B := by
    rw [card_erase_of_mem (by rw [mem_Icc]; omega), _root_.Int.card_Icc]
    omega
  exact (card_le_card hsub).trans hcard.le

-- Sharpness witness for `PaperLib.Int.card_le_two_mul_of_zero_notMem`: the nonzero integer set
-- `{-1, 1}` satisfies `|x| ≤ 1` for all `x ∈ T` and attains `#T = 2 * 1`.
example : ∃ T : Finset ℤ, (0 : ℤ) ∉ T ∧ (∀ x ∈ T, x.natAbs ≤ 1) ∧ #T = 2 * 1 :=
  ⟨{-1, 1}, by decide, by decide, by decide⟩

/-- Any nonempty finite set $T \subseteq \mathbb{Z} \setminus \{0\}$ contains $x \in T$ with
$\#T \le 2 |x|$. -/
theorem exists_mem_card_le_two_mul_natAbs_of_zero_notMem {T : Finset ℤ} (hT : T.Nonempty)
    (h0 : (0 : ℤ) ∉ T) : ∃ x ∈ T, #T ≤ 2 * x.natAbs := by
  obtain ⟨x, hx, hmax⟩ := T.exists_max_image (fun y : ℤ ↦ y.natAbs) hT
  exact ⟨x, hx, card_le_two_mul_of_zero_notMem h0 hmax⟩

/-- For any finite set $T \subseteq \mathbb{Z}$ of nonzero integers,
$\frac{(\#T)!}{2^{\#T}} \le \prod_{x \in T} |x|$. -/
theorem factorial_div_two_pow_le_prod_abs_of_zero_notMem {T : Finset ℤ} (h0 : (0 : ℤ) ∉ T) :
    ((#T).factorial : ℝ) / (2 : ℝ) ^ #T ≤ ∏ x ∈ T, |(x : ℝ)| := by
  induction hn : #T using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    rcases n with _ | m
    · rw [card_eq_zero.mp hn]
      simp
    · obtain ⟨x, hx, hcard⟩ := exists_mem_card_le_two_mul_natAbs_of_zero_notMem
        (card_pos.mp (by omega)) h0
      have hih := ih m (Nat.lt_succ_self m) (fun h ↦ h0 (mem_of_mem_erase h))
        (by rw [card_erase_of_mem hx, hn]; rfl)
      have hx_le : ((m + 1 : ℕ) : ℝ) / 2 ≤ |(x : ℝ)| := by
        have h1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (x.natAbs : ℝ) := by
          rw [← hn]
          exact_mod_cast hcard
        have h2 : (x.natAbs : ℝ) = |(x : ℝ)| := (Nat.cast_natAbs x).trans _root_.Int.cast_abs
        linarith
      rw [← mul_prod_erase T (fun y : ℤ ↦ |(y : ℝ)|) hx, Nat.factorial_succ, pow_succ',
        Nat.cast_mul, ← div_mul_div_comm]
      exact mul_le_mul hx_le hih (by positivity) (abs_nonneg (x : ℝ))

/-- **Tijdeman's integer distance product bound**: for any finite set $S \subset \mathbb{Z}$ and
$a_1 \in S$, $\frac{(\#S - 1)!}{2^{\#S - 1}} \le \prod_{a \in S \setminus \{a_1\}} |a_1 - a|$. -/
theorem factorial_div_two_pow_le_prod_abs_sub {S : Finset ℤ} {a₁ : ℤ} (ha₁ : a₁ ∈ S) :
    ((#S - 1).factorial : ℝ) / (2 : ℝ) ^ (#S - 1) ≤
      ∏ a ∈ S.erase a₁, |(a₁ : ℝ) - (a : ℝ)| := by
  let e : ℤ ↪ ℤ := ⟨fun a ↦ a₁ - a, fun a b h ↦ by linarith⟩
  have h0 : (0 : ℤ) ∉ (S.erase a₁).map e := fun hmem ↦ by
    obtain ⟨a, ha, heq⟩ := mem_map.mp hmem
    exact (mem_erase.mp ha).1 (by have : a₁ - a = 0 := heq; omega)
  have hle := factorial_div_two_pow_le_prod_abs_of_zero_notMem h0
  have hprod : (∏ a ∈ S.erase a₁, |(e a : ℝ)|) = ∏ a ∈ S.erase a₁, |(a₁ : ℝ) - (a : ℝ)| :=
    prod_congr rfl fun a _ ↦ by
      have hea : e a = a₁ - a := rfl
      rw [hea]
      push_cast
      rfl
  rwa [card_map, card_erase_of_mem ha₁, prod_map, hprod] at hle

/-- For any finite set $S \subset \mathbb{Z}$ and $a_1 \in S$,
$\frac{(\#S - 1)!}{2^{\#S - 1}} \le \prod_{a \in S \setminus \{a_1\}} |a - a_1|$. -/
theorem factorial_div_two_pow_le_prod_abs_sub_right {S : Finset ℤ} {a₁ : ℤ} (ha₁ : a₁ ∈ S) :
    ((#S - 1).factorial : ℝ) / (2 : ℝ) ^ (#S - 1) ≤
      ∏ a ∈ S.erase a₁, |(a : ℝ) - (a₁ : ℝ)| :=
  (factorial_div_two_pow_le_prod_abs_sub ha₁).trans_eq
    (prod_congr rfl fun a _ ↦ abs_sub_comm (a₁ : ℝ) (a : ℝ))

/-- For any $N \in \mathbb{N}$, injective tuple $a : \{0, \dots, N\} \to \mathbb{Z}$, and index
$i_0 \in \{0, \dots, N\}$, $\frac{N!}{2^N} \le
\prod_{j \in \{0, \dots, N\} \setminus \{i_0\}} |a_{i_0} - a_j|$. -/
theorem factorial_div_two_pow_le_prod_abs_sub_fin {N : ℕ} {a : Fin (N + 1) → ℤ}
    (ha : Function.Injective a) (i₀ : Fin (N + 1)) :
    (N.factorial : ℝ) / (2 : ℝ) ^ N ≤ ∏ j ∈ univ.erase i₀, |(a i₀ : ℝ) - (a j : ℝ)| := by
  have hle := factorial_div_two_pow_le_prod_abs_sub (mem_image_of_mem a (mem_univ i₀))
  rwa [show #(univ.image a) - 1 = N by rw [card_image_of_injective _ ha, card_fin]; omega,
    ← image_erase ha univ i₀, prod_image fun j _ k _ hjk ↦ ha hjk] at hle

/-- For any finite set $S \subset \mathbb{Z}$ and $a_1 \in S$,
$\prod_{a \in S \setminus \{a_1\}} |a - a_1|^{-1} \le \frac{2^{\#S - 1}}{(\#S - 1)!}$. -/
theorem prod_inv_abs_sub_le_two_pow_div_factorial {S : Finset ℤ} {a₁ : ℤ} (ha₁ : a₁ ∈ S) :
    (∏ a ∈ S.erase a₁, |(a : ℝ) - (a₁ : ℝ)|⁻¹) ≤
      (2 : ℝ) ^ (#S - 1) / ((#S - 1).factorial : ℝ) := by
  rw [prod_inv_distrib, ← inv_div]
  exact inv_anti₀ (by positivity) (factorial_div_two_pow_le_prod_abs_sub_right ha₁)

/-- **Lagrange interpolation node ratio bound**: for any finite set $S \subset \mathbb{Z}$,
$a_1 \in S$, $x \in \mathbb{R}$, and $B \in \mathbb{R}$ with $0 \le B$, if $|x - a| \le B$ for all
$a \in S \setminus \{a_1\}$, then
$\prod_{a \in S \setminus \{a_1\}} \frac{|x - a|}{|a - a_1|} \le
\frac{(2 B)^{\#S - 1}}{(\#S - 1)!}$. -/
theorem prod_abs_div_abs_sub_le_pow_div_factorial {S : Finset ℤ} {a₁ : ℤ} {x B : ℝ}
    (ha₁ : a₁ ∈ S) (hB0 : 0 ≤ B)
    (hB : ∀ a ∈ S.erase a₁, |x - (a : ℝ)| ≤ B) :
    (∏ a ∈ S.erase a₁, |x - (a : ℝ)| / |(a : ℝ) - (a₁ : ℝ)|) ≤
      (2 * B) ^ (#S - 1) / ((#S - 1).factorial : ℝ) := by
  have hnum : (∏ a ∈ S.erase a₁, |x - (a : ℝ)|) ≤ B ^ (#S - 1) :=
    (prod_le_prod₀ (fun a _ ↦ abs_nonneg _) hB).trans_eq (by rw [prod_const, card_erase_of_mem ha₁])
  rw [show (∏ a ∈ S.erase a₁, |x - (a : ℝ)| / |(a : ℝ) - (a₁ : ℝ)|) =
      (∏ a ∈ S.erase a₁, |x - (a : ℝ)|) * (∏ a ∈ S.erase a₁, |(a : ℝ) - (a₁ : ℝ)|⁻¹) by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun a _ ↦ div_eq_mul_inv _ _]
  refine (mul_le_mul hnum (prod_inv_abs_sub_le_two_pow_div_factorial ha₁)
    (prod_nonneg fun a _ ↦ inv_nonneg.mpr (abs_nonneg _)) (pow_nonneg hB0 _)).trans_eq ?_
  rw [mul_pow, mul_div_assoc', mul_comm (B ^ (#S - 1))]

/-- For any finite set $S \subset \mathbb{Z}$, $a_1 \in S$, $x \in \mathbb{R}$, and
$B \in \mathbb{R}$ with $0 \le B$, if $|x - a| \le B$ for all $a \in S \setminus \{a_1\}$, then
$\prod_{a \in S \setminus \{a_1\}} \frac{|x - a|}{|a - a_1|} \le 2^{\#S - 1} e^B$. -/
theorem prod_abs_div_abs_sub_le_two_pow_mul_exp {S : Finset ℤ} {a₁ : ℤ} {x B : ℝ}
    (ha₁ : a₁ ∈ S) (hB0 : 0 ≤ B)
    (hB : ∀ a ∈ S.erase a₁, |x - (a : ℝ)| ≤ B) :
    (∏ a ∈ S.erase a₁, |x - (a : ℝ)| / |(a : ℝ) - (a₁ : ℝ)|) ≤
      (2 : ℝ) ^ (#S - 1) * Real.exp B := by
  refine (prod_abs_div_abs_sub_le_pow_div_factorial ha₁ hB0 hB).trans ?_
  rw [mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp B hB0 (#S - 1)) (by positivity)

/-- For any finite set $S \subset \mathbb{Z}$, $a_1 \in S$, $x \in \mathbb{R}$, and
$c \in \mathbb{R}$ with $0 \le c$, if $|x - a| \le c (\#S - 1)$ for all
$a \in S \setminus \{a_1\}$, then
$\prod_{a \in S \setminus \{a_1\}} \frac{|x - a|}{|a - a_1|} \le (2 e^c)^{\#S - 1}$. -/
theorem prod_abs_div_abs_sub_le_two_mul_exp_pow {S : Finset ℤ} {a₁ : ℤ} {x c : ℝ}
    (ha₁ : a₁ ∈ S) (hc : 0 ≤ c)
    (hB : ∀ a ∈ S.erase a₁, |x - (a : ℝ)| ≤ c * ((#S - 1 : ℕ) : ℝ)) :
    (∏ a ∈ S.erase a₁, |x - (a : ℝ)| / |(a : ℝ) - (a₁ : ℝ)|) ≤
      (2 * Real.exp c) ^ (#S - 1) := by
  refine (prod_abs_div_abs_sub_le_two_pow_mul_exp ha₁ (by positivity) hB).trans_eq ?_
  rw [mul_pow, mul_comm c, Real.exp_nat_mul]

end TijdemanDistanceProduct

end Int

namespace Lagrange

open Finset

/-- For any finite set $S \subset \mathbb{Z}$, $a_1 \in \mathbb{Z}$, and $x \in \mathbb{R}$, the
absolute value of the Lagrange basis polynomial $\ell_{S, a_1}(X) \in \mathbb{R}[X]$
(`Lagrange.basis`) evaluated at $x$ equals
$\prod_{a \in S \setminus \{a_1\}} \frac{|x - a|}{|a - a_1|}$. -/
theorem abs_eval_lagrangeBasis_eq_prod_abs_div (S : Finset ℤ) (a₁ : ℤ) (x : ℝ) :
    |(_root_.Lagrange.basis S (_root_.Int.cast : ℤ → ℝ) a₁).eval x| =
      ∏ a ∈ S.erase a₁, |x - (a : ℝ)| / |(a : ℝ) - (a₁ : ℝ)| := by
  rw [_root_.Lagrange.basis, Polynomial.eval_prod, abs_prod]
  refine prod_congr rfl fun a _ ↦ ?_
  rw [_root_.Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, abs_mul, abs_inv, abs_sub_comm (a₁ : ℝ) (a : ℝ),
    inv_mul_eq_div]

/-- For any finite set $S \subset \mathbb{Z}$, $a_1 \in S$, $x \in \mathbb{R}$, and
$B \in \mathbb{R}$ with $0 \le B$, if $|x - a| \le B$ for all $a \in S \setminus \{a_1\}$, then
the Lagrange basis polynomial $\ell_{S, a_1}(X) \in \mathbb{R}[X]$ (`Lagrange.basis`) evaluated at
$x$ satisfies $|\ell_{S, a_1}(x)| \le \frac{(2 B)^{\#S - 1}}{(\#S - 1)!}$. -/
theorem abs_eval_lagrangeBasis_le_pow_div_factorial {S : Finset ℤ} {a₁ : ℤ} {x B : ℝ}
    (ha₁ : a₁ ∈ S) (hB0 : 0 ≤ B)
    (hB : ∀ a ∈ S.erase a₁, |x - (a : ℝ)| ≤ B) :
    |(_root_.Lagrange.basis S (_root_.Int.cast : ℤ → ℝ) a₁).eval x| ≤
      (2 * B) ^ (#S - 1) / ((#S - 1).factorial : ℝ) := by
  rw [abs_eval_lagrangeBasis_eq_prod_abs_div]
  exact Int.prod_abs_div_abs_sub_le_pow_div_factorial ha₁ hB0 hB

/-- For any finite set $S \subset \mathbb{Z}$, $a_1 \in S$, $x \in \mathbb{R}$, and
$B \in \mathbb{R}$ with $0 \le B$, if $|x - a| \le B$ for all $a \in S \setminus \{a_1\}$, then
the Lagrange basis polynomial $\ell_{S, a_1}(X) \in \mathbb{R}[X]$ (`Lagrange.basis`) evaluated at
$x$ satisfies $|\ell_{S, a_1}(x)| \le 2^{\#S - 1} e^B$. -/
theorem abs_eval_lagrangeBasis_le_two_pow_mul_exp {S : Finset ℤ} {a₁ : ℤ} {x B : ℝ}
    (ha₁ : a₁ ∈ S) (hB0 : 0 ≤ B)
    (hB : ∀ a ∈ S.erase a₁, |x - (a : ℝ)| ≤ B) :
    |(_root_.Lagrange.basis S (_root_.Int.cast : ℤ → ℝ) a₁).eval x| ≤
      (2 : ℝ) ^ (#S - 1) * Real.exp B := by
  rw [abs_eval_lagrangeBasis_eq_prod_abs_div]
  exact Int.prod_abs_div_abs_sub_le_two_pow_mul_exp ha₁ hB0 hB

/-- For any finite set $S \subset \mathbb{Z}$, $a_1 \in S$, $x \in \mathbb{R}$, and
$c \in \mathbb{R}$ with $0 \le c$, if $|x - a| \le c (\#S - 1)$ for all
$a \in S \setminus \{a_1\}$, then the Lagrange basis polynomial
$\ell_{S, a_1}(X) \in \mathbb{R}[X]$ (`Lagrange.basis`) evaluated at $x$ satisfies
$|\ell_{S, a_1}(x)| \le (2 e^c)^{\#S - 1}$. -/
theorem abs_eval_lagrangeBasis_le_two_mul_exp_pow {S : Finset ℤ} {a₁ : ℤ} {x c : ℝ}
    (ha₁ : a₁ ∈ S) (hc : 0 ≤ c)
    (hB : ∀ a ∈ S.erase a₁, |x - (a : ℝ)| ≤ c * ((#S - 1 : ℕ) : ℝ)) :
    |(_root_.Lagrange.basis S (_root_.Int.cast : ℤ → ℝ) a₁).eval x| ≤
      (2 * Real.exp c) ^ (#S - 1) := by
  rw [abs_eval_lagrangeBasis_eq_prod_abs_div]
  exact Int.prod_abs_div_abs_sub_le_two_mul_exp_pow ha₁ hc hB

end Lagrange

namespace Int

section SiegelBoxPrinciple

open Finset

variable {ι κ : Type*} [Fintype κ]

/-- For index types $\iota$ and $\kappa$ with $\kappa$ finite, integer coefficients
$a : \iota \to \kappa \to \mathbb{Z}$, $B \in \mathbb{N}$, and $i \in \iota$, the lower box
endpoint $L_{\min}(a, B, i) = \sum_{j \in \kappa} \min(a_{i, j} B, 0)$ of
$\sum_{j \in \kappa} a_{i, j} x_j$ on $\{0, \dots, B\}^\kappa$. -/
def linearFormBoxMin (a : ι → κ → ℤ) (B : ℕ) (i : ι) : ℤ :=
  ∑ j : κ, min (a i j * (B : ℤ)) 0

/-- For index types $\iota$ and $\kappa$ with $\kappa$ finite, integer coefficients
$a : \iota \to \kappa \to \mathbb{Z}$, $B \in \mathbb{N}$, and $i \in \iota$, the upper box
endpoint $L_{\max}(a, B, i) = \sum_{j \in \kappa} \max(a_{i, j} B, 0)$ of
$\sum_{j \in \kappa} a_{i, j} x_j$ on $\{0, \dots, B\}^\kappa$. -/
def linearFormBoxMax (a : ι → κ → ℤ) (B : ℕ) (i : ι) : ℤ :=
  ∑ j : κ, max (a i j * (B : ℤ)) 0

/-- Definitional formula for `PaperLib.Int.linearFormBoxMin`. -/
theorem linearFormBoxMin_def (a : ι → κ → ℤ) (B : ℕ) (i : ι) :
    linearFormBoxMin a B i = ∑ j : κ, min (a i j * (B : ℤ)) 0 := by
  rfl

/-- Definitional formula for `PaperLib.Int.linearFormBoxMax`. -/
theorem linearFormBoxMax_def (a : ι → κ → ℤ) (B : ℕ) (i : ι) :
    linearFormBoxMax a B i = ∑ j : κ, max (a i j * (B : ℤ)) 0 := by
  rfl

/-- At $a = 0$, the lower box endpoint `PaperLib.Int.linearFormBoxMin` vanishes. -/
@[simp] theorem linearFormBoxMin_zero_left (B : ℕ) (i : ι) :
    linearFormBoxMin (0 : ι → κ → ℤ) B i = 0 := by
  simp [linearFormBoxMin]

/-- At $B = 0$, the lower box endpoint `PaperLib.Int.linearFormBoxMin` vanishes. -/
@[simp] theorem linearFormBoxMin_zero_right (a : ι → κ → ℤ) (i : ι) :
    linearFormBoxMin a 0 i = 0 := by
  simp [linearFormBoxMin]

/-- At $a = 0$, the upper box endpoint `PaperLib.Int.linearFormBoxMax` vanishes. -/
@[simp] theorem linearFormBoxMax_zero_left (B : ℕ) (i : ι) :
    linearFormBoxMax (0 : ι → κ → ℤ) B i = 0 := by
  simp [linearFormBoxMax]

/-- At $B = 0$, the upper box endpoint `PaperLib.Int.linearFormBoxMax` vanishes. -/
@[simp] theorem linearFormBoxMax_zero_right (a : ι → κ → ℤ) (i : ι) :
    linearFormBoxMax a 0 i = 0 := by
  simp [linearFormBoxMax]

/-- The lower box endpoint `PaperLib.Int.linearFormBoxMin` is nonpositive. -/
theorem linearFormBoxMin_nonpos (a : ι → κ → ℤ) (B : ℕ) (i : ι) :
    linearFormBoxMin a B i ≤ 0 :=
  sum_nonpos fun _ _ ↦ min_le_right _ 0

/-- The upper box endpoint `PaperLib.Int.linearFormBoxMax` is nonnegative. -/
theorem linearFormBoxMax_nonneg (a : ι → κ → ℤ) (B : ℕ) (i : ι) :
    0 ≤ linearFormBoxMax a B i :=
  sum_nonneg fun _ _ ↦ le_max_right _ 0

/-- The lower box endpoint is at most the upper box endpoint. -/
theorem linearFormBoxMin_le_linearFormBoxMax (a : ι → κ → ℤ) (B : ℕ) (i : ι) :
    linearFormBoxMin a B i ≤ linearFormBoxMax a B i :=
  (linearFormBoxMin_nonpos a B i).trans (linearFormBoxMax_nonneg a B i)

/-- Negating the coefficient matrix swaps `PaperLib.Int.linearFormBoxMin` and
`-PaperLib.Int.linearFormBoxMax`. -/
@[simp] theorem linearFormBoxMin_neg (a : ι → κ → ℤ) (B : ℕ) (i : ι) :
    linearFormBoxMin (-a) B i = -linearFormBoxMax a B i := by
  simp only [linearFormBoxMin, linearFormBoxMax, Pi.neg_apply, neg_mul, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ ↦ by omega

/-- Negating the coefficient matrix swaps `PaperLib.Int.linearFormBoxMax` and
`-PaperLib.Int.linearFormBoxMin`. -/
@[simp] theorem linearFormBoxMax_neg (a : ι → κ → ℤ) (B : ℕ) (i : ι) :
    linearFormBoxMax (-a) B i = -linearFormBoxMin a B i := by
  simp only [linearFormBoxMin, linearFormBoxMax, Pi.neg_apply, neg_mul, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ ↦ by omega

/-- `PaperLib.Int.linearFormBoxMin` is antitone in the box radius $B$. -/
@[gcongr] theorem linearFormBoxMin_antitone_right (a : ι → κ → ℤ) {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    (i : ι) : linearFormBoxMin a B₂ i ≤ linearFormBoxMin a B₁ i :=
  sum_le_sum fun j _ ↦ by
    rcases le_or_gt 0 (a i j) with hc | hc
    · rw [min_eq_right (by positivity), min_eq_right (by positivity)]
    · exact min_le_min_right 0 (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hB) hc.le)

/-- `PaperLib.Int.linearFormBoxMax` is monotone in the box radius $B$. -/
@[gcongr] theorem linearFormBoxMax_monotone_right (a : ι → κ → ℤ) {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    (i : ι) : linearFormBoxMax a B₁ i ≤ linearFormBoxMax a B₂ i :=
  sum_le_sum fun j _ ↦ by
    rcases le_or_gt 0 (a i j) with hc | hc
    · exact max_le_max_right 0 (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hB) hc)
    · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg hc.le (Nat.cast_nonneg _)),
        max_eq_right (mul_nonpos_of_nonpos_of_nonneg hc.le (Nat.cast_nonneg _))]

/-- For integer vectors $x : \kappa \to \mathbb{Z}$ with $x_j \in [0, B]$ for all $j \in \kappa$,
$L_{\min}(a, B, i) \le \sum_{j \in \kappa} a_{i, j} x_j$ (`PaperLib.Int.linearFormBoxMin`). -/
theorem linearFormBoxMin_le_sum_mul_of_mem_Icc (a : ι → κ → ℤ) {B : ℕ} {x : κ → ℤ}
    (hx : ∀ j, x j ∈ Icc 0 (B : ℤ)) (i : ι) :
    linearFormBoxMin a B i ≤ ∑ j : κ, a i j * x j :=
  sum_le_sum fun j _ ↦ by
    obtain ⟨hx0, hxB⟩ := mem_Icc.mp (hx j)
    rcases le_or_gt 0 (a i j) with hc | hc
    · rw [min_eq_right (by positivity)]
      exact mul_nonneg hc hx0
    · rw [min_eq_left (mul_nonpos_of_nonpos_of_nonneg hc.le (Nat.cast_nonneg B))]
      exact mul_le_mul_of_nonpos_left hxB hc.le

/-- For integer vectors $x : \kappa \to \mathbb{Z}$ with $x_j \in [0, B]$ for all $j \in \kappa$,
$\sum_{j \in \kappa} a_{i, j} x_j \le L_{\max}(a, B, i)$ (`PaperLib.Int.linearFormBoxMax`). -/
theorem sum_mul_le_linearFormBoxMax_of_mem_Icc (a : ι → κ → ℤ) {B : ℕ} {x : κ → ℤ}
    (hx : ∀ j, x j ∈ Icc 0 (B : ℤ)) (i : ι) :
    ∑ j : κ, a i j * x j ≤ linearFormBoxMax a B i :=
  sum_le_sum fun j _ ↦ by
    obtain ⟨hx0, hxB⟩ := mem_Icc.mp (hx j)
    rcases le_or_gt 0 (a i j) with hc | hc
    · rw [max_eq_left (by positivity)]
      exact mul_le_mul_of_nonneg_left hxB hc
    · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg hc.le (Nat.cast_nonneg B))]
      exact mul_nonpos_of_nonpos_of_nonneg hc.le hx0

/-- For index types $\iota$ and $\kappa$ with $\kappa$ finite, integer coefficients
$a : \iota \to \kappa \to \mathbb{Z}$, $B \in \mathbb{N}$, $x : \kappa \to \{0, \dots, B\}$, and
$i \in \iota$, $L_{\min}(a, B, i) \le \sum_{j \in \kappa} a_{i, j} x_j$
(`PaperLib.Int.linearFormBoxMin`). -/
theorem linearFormBoxMin_le_sum_mul (a : ι → κ → ℤ) {B : ℕ} (x : κ → Fin (B + 1)) (i : ι) :
    linearFormBoxMin a B i ≤ ∑ j : κ, a i j * (x j : ℤ) :=
  linearFormBoxMin_le_sum_mul_of_mem_Icc a
    (fun j ↦ mem_Icc.mpr ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.lt_succ_iff.mp (x j).isLt)⟩) i

/-- For index types $\iota$ and $\kappa$ with $\kappa$ finite, integer coefficients
$a : \iota \to \kappa \to \mathbb{Z}$, $B \in \mathbb{N}$, $x : \kappa \to \{0, \dots, B\}$, and
$i \in \iota$, $\sum_{j \in \kappa} a_{i, j} x_j \le L_{\max}(a, B, i)$
(`PaperLib.Int.linearFormBoxMax`). -/
theorem sum_mul_le_linearFormBoxMax (a : ι → κ → ℤ) {B : ℕ} (x : κ → Fin (B + 1)) (i : ι) :
    ∑ j : κ, a i j * (x j : ℤ) ≤ linearFormBoxMax a B i :=
  sum_mul_le_linearFormBoxMax_of_mem_Icc a
    (fun j ↦ mem_Icc.mpr ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.lt_succ_iff.mp (x j).isLt)⟩) i

/-- For index types $\iota$ and $\kappa$ with $\kappa$ finite, integer coefficients
$a : \iota \to \kappa \to \mathbb{Z}$, $B \in \mathbb{N}$, $x : \kappa \to \{0, \dots, B\}$, and
$i \in \iota$, the shifted linear form $\sum_{j \in \kappa} a_{i, j} x_j - L_{\min}(a, B, i)$
(`PaperLib.Int.linearFormBoxMin`) is nonnegative. -/
theorem sub_linearFormBoxMin_nonneg (a : ι → κ → ℤ) {B : ℕ} (x : κ → Fin (B + 1)) (i : ι) :
    0 ≤ (∑ j : κ, a i j * (x j : ℤ)) - linearFormBoxMin a B i :=
  sub_nonneg.mpr (linearFormBoxMin_le_sum_mul a x i)

/-- For index types $\iota$ and $\kappa$ with $\kappa$ finite, integer coefficients
$a : \iota \to \kappa \to \mathbb{Z}$, $B \in \mathbb{N}$, $x : \kappa \to \{0, \dots, B\}$, and
$i \in \iota$, $\sum_{j \in \kappa} a_{i, j} x_j - L_{\min}(a, B, i) \le
L_{\max}(a, B, i) - L_{\min}(a, B, i)$
(`PaperLib.Int.linearFormBoxMin`, `PaperLib.Int.linearFormBoxMax`). -/
theorem sub_linearFormBoxMin_le_linearFormBoxMax_sub (a : ι → κ → ℤ) {B : ℕ}
    (x : κ → Fin (B + 1)) (i : ι) :
    (∑ j : κ, a i j * (x j : ℤ)) - linearFormBoxMin a B i ≤
      linearFormBoxMax a B i - linearFormBoxMin a B i :=
  sub_le_sub_right (sum_mul_le_linearFormBoxMax a x i) (linearFormBoxMin a B i)

/-- For index types $\iota$ and $\kappa$ with $\kappa$ finite, integer coefficients
$a : \iota \to \kappa \to \mathbb{Z}$, $B \in \mathbb{N}$, and $i \in \iota$, the box width
$L_{\max}(a, B, i) - L_{\min}(a, B, i)$
(`PaperLib.Int.linearFormBoxMax`, `PaperLib.Int.linearFormBoxMin`) equals
$\sum_{j \in \kappa} |a_{i, j}| B$. -/
@[simp] theorem linearFormBoxMax_sub_linearFormBoxMin (a : ι → κ → ℤ) (B : ℕ) (i : ι) :
    linearFormBoxMax a B i - linearFormBoxMin a B i = ∑ j : κ, |a i j| * (B : ℤ) := by
  simp [linearFormBoxMax, linearFormBoxMin, ← sum_sub_distrib, max_sub_min_eq_abs, abs_mul]

/-- For index types $\iota$ and $\kappa$ with $\kappa$ finite, integer coefficients
$a : \iota \to \kappa \to \mathbb{Z}$, $A, B \in \mathbb{N}$ with $|a_{i, j}| \le A$ for all
$i, j$, $x : \kappa \to \{0, \dots, B\}$, and $i \in \iota$,
$\sum_{j \in \kappa} a_{i, j} x_j - L_{\min}(a, B, i) \le |\kappa| A B$
(`PaperLib.Int.linearFormBoxMin`). -/
theorem sub_linearFormBoxMin_le_card_mul {a : ι → κ → ℤ} {A B : ℕ}
    (ha : ∀ i j, (a i j).natAbs ≤ A) (x : κ → Fin (B + 1)) (i : ι) :
    (∑ j : κ, a i j * (x j : ℤ)) - linearFormBoxMin a B i ≤
      (Fintype.card κ : ℤ) * (A : ℤ) * (B : ℤ) := by
  refine ((sub_linearFormBoxMin_le_linearFormBoxMax_sub a x i).trans_eq
    (linearFormBoxMax_sub_linearFormBoxMin a B i)).trans ?_
  have h3 : (∑ j : κ, |a i j| * (B : ℤ)) ≤ ∑ _ : κ, (A : ℤ) * (B : ℤ) :=
    sum_le_sum fun j _ ↦ by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg B)
      rw [← _root_.Int.natCast_natAbs]
      exact Nat.cast_le.mpr (ha i j)
  rwa [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc] at h3

/-- For index types $\iota$ and $\kappa$ with $\kappa$ finite, integer coefficients
$a : \iota \to \kappa \to \mathbb{Z}$, $A, B \in \mathbb{N}$ with $|a_{i, j}| \le A$ for all
$i, j$, $x : \kappa \to \{0, \dots, B\}$, and $i \in \iota$, `Int.toNat` of
$\sum_{j \in \kappa} a_{i, j} x_j - L_{\min}(a, B, i)$ (`PaperLib.Int.linearFormBoxMin`) is
strictly less than $|\kappa| A B + 1$. -/
theorem sub_linearFormBoxMin_toNat_lt {a : ι → κ → ℤ} {A B : ℕ}
    (ha : ∀ i j, (a i j).natAbs ≤ A) (x : κ → Fin (B + 1)) (i : ι) :
    ((∑ j : κ, a i j * (x j : ℤ)) - linearFormBoxMin a B i).toNat <
      Fintype.card κ * A * B + 1 := by
  refine Nat.lt_succ_of_le ?_
  zify
  rw [_root_.Int.toNat_of_nonneg (sub_linearFormBoxMin_nonneg a x i)]
  simpa only [Nat.cast_mul] using sub_linearFormBoxMin_le_card_mul ha x i

variable [Fintype ι]

/-- **Siegel's box principle over $\mathbb{Z}$** (pigeonhole form): for finite index types
$\iota$ and $\kappa$, integer coefficients $a : \iota \to \kappa \to \mathbb{Z}$, and
$A, B \in \mathbb{N}$ with $|a_{i, j}| \le A$ for all $i, j$ and
$(|\kappa| A B + 1)^{|\iota|} < (B + 1)^{|\kappa|}$, there exists a nonzero
$x : \kappa \to \mathbb{Z}$ with $x_j \in [-B, B]$ for all $j \in \kappa$ and
$\sum_{j \in \kappa} a_{i, j} x_j = 0$ for all $i \in \iota$. -/
theorem exists_ne_zero_int_vec_sum_eq_zero_of_pow_lt {a : ι → κ → ℤ} {A B : ℕ}
    (ha : ∀ i j, (a i j).natAbs ≤ A)
    (hcard : (Fintype.card κ * A * B + 1) ^ Fintype.card ι < (B + 1) ^ Fintype.card κ) :
    ∃ x : κ → ℤ, x ≠ 0 ∧ (∀ j, x j ∈ Icc (-(B : ℤ)) (B : ℤ)) ∧
      ∀ i, ∑ j : κ, a i j * x j = 0 := by
  classical
  -- Step 1: Apply pigeonhole to the shifted box map `{0, ..., B}^κ → {0, ..., |κ| A B}^ι`.
  let f : (κ → Fin (B + 1)) → (ι → Fin (Fintype.card κ * A * B + 1)) :=
    fun y i ↦ ⟨((∑ j : κ, a i j * (y j : ℤ)) - linearFormBoxMin a B i).toNat,
      sub_linearFormBoxMin_toNat_lt ha y i⟩
  obtain ⟨y, z, hyz, hfyz⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_fun, Fintype.card_fin] using hcard)
  -- Step 2: Check that `y - z` is nonzero, lies in `[-B, B]^κ`, and solves the system.
  refine ⟨fun j ↦ (y j : ℤ) - (z j : ℤ), fun hzero ↦ hyz ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · ext j
    have hj : (y j : ℤ) - (z j : ℤ) = 0 := congr_fun hzero j
    omega
  · change (y j : ℤ) - (z j : ℤ) ∈ Icc (-(B : ℤ)) (B : ℤ)
    rw [mem_Icc]
    have hyj := (y j).isLt
    have hzj := (z j).isLt
    omega
  · have hfi : (f y i).val = (f z i).val := congr_arg Fin.val (congr_fun hfyz i)
    dsimp only [f] at hfi
    have hy_nonneg := sub_linearFormBoxMin_nonneg a y i
    have hz_nonneg := sub_linearFormBoxMin_nonneg a z i
    have hsum_eq : ∑ j : κ, a i j * (y j : ℤ) = ∑ j : κ, a i j * (z j : ℤ) := by omega
    rw [show (∑ j : κ, a i j * ((y j : ℤ) - (z j : ℤ))) =
        (∑ j : κ, a i j * (y j : ℤ)) - ∑ j : κ, a i j * (z j : ℤ) by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ ↦ mul_sub _ _ _, sub_eq_zero.mpr hsum_eq]

private lemma mul_add_one_pow_lt_add_one_pow {M N K B : ℕ} (hMN : M < N) (hK : 0 < K)
    (hB : 1 ≤ B) (hpow : K ^ M ≤ B ^ (N - M)) :
    (K * B + 1) ^ M < (B + 1) ^ N := by
  rcases M.eq_zero_or_pos with rfl | _
  · rw [pow_zero]
    exact Nat.one_lt_pow (by omega) (by omega)
  · have hmul : (K * B) ^ M ≤ B ^ (N - M) * B ^ M := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_right (B ^ M) hpow
    have hstep : (K * B + 1) * B ≤ K * B * (B + 1) := by
      calc (K * B + 1) * B = K * B * B + B := by ring
        _ ≤ K * B * B + K * B := Nat.add_le_add_left (Nat.le_mul_of_pos_left B hK) _
        _ = K * B * (B + 1) := by ring
    have hpow_step := Nat.pow_le_pow_left hstep M
    rw [Nat.mul_pow, Nat.mul_pow] at hpow_step
    have hle : (K * B + 1) ^ M * B ^ M ≤ B ^ (N - M) * (B + 1) ^ M * B ^ M :=
      hpow_step.trans ((Nat.mul_le_mul_right ((B + 1) ^ M) hmul).trans_eq (by ring))
    refine (Nat.le_of_mul_le_mul_right hle (Nat.pow_pos hB)).trans_lt ?_
    refine (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left (Nat.lt_succ_self B) (by omega))
      (Nat.pow_pos (Nat.succ_pos B))).trans_eq ?_
    rw [← pow_add, Nat.sub_add_cancel hMN.le]

/-- **Siegel's box principle over $\mathbb{Z}$** (real exponent form): for finite index types
$\iota$ and $\kappa$ with $|\iota| < |\kappa|$, integer coefficients
$a : \iota \to \kappa \to \mathbb{Z}$, and $A, B \in \mathbb{N}$ with $1 \le A$, $|a_{i, j}| \le A$
for all $i, j$, and $(|\kappa| A)^{|\iota| / (|\kappa| - |\iota|)} \le B$, there exists a nonzero
$x : \kappa \to \mathbb{Z}$ with $x_j \in [-B, B]$ for all $j \in \kappa$ and
$\sum_{j \in \kappa} a_{i, j} x_j = 0$ for all $i \in \iota$. -/
theorem exists_ne_zero_int_vec_sum_eq_zero {a : ι → κ → ℤ} {A B : ℕ}
    (hMN : Fintype.card ι < Fintype.card κ) (hA : 1 ≤ A) (ha : ∀ i j, (a i j).natAbs ≤ A)
    (hB : ((Fintype.card κ * A : ℕ) : ℝ) ^
      ((Fintype.card ι : ℝ) / ((Fintype.card κ - Fintype.card ι : ℕ) : ℝ)) ≤ (B : ℝ)) :
    ∃ x : κ → ℤ, x ≠ 0 ∧ (∀ j, x j ∈ Icc (-(B : ℤ)) (B : ℤ)) ∧
      ∀ i, ∑ j : κ, a i j * x j = 0 := by
  -- Step 1: Raise the real-exponent assumption to power `N - M` to get `(N * A) ^ M ≤ B ^ (N - M)`.
  set M := Fintype.card ι
  set N := Fintype.card κ
  have hNM_pos : 0 < N - M := by omega
  have hNM_real_pos : (0 : ℝ) < ((N - M : ℕ) : ℝ) := Nat.cast_pos.mpr hNM_pos
  have hNA_pos : 0 < N * A := Nat.mul_pos (by omega) hA
  have hB_pos : 1 ≤ B := Nat.one_le_cast.mp
    ((Real.one_le_rpow (Nat.one_le_cast.mpr hNA_pos) (by positivity)).trans hB)
  have hnat_pow_le : (N * A) ^ M ≤ B ^ (N - M) := by
    have h1 := Real.rpow_le_rpow (by positivity) hB hNM_real_pos.le
    rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hNM_real_pos.ne',
      Real.rpow_natCast, Real.rpow_natCast] at h1
    exact_mod_cast h1
  -- Step 2: Deduce the strict pigeonhole cardinality inequality and apply `of_pow_lt`.
  exact exists_ne_zero_int_vec_sum_eq_zero_of_pow_lt ha
    (mul_add_one_pow_lt_add_one_pow hMN hNA_pos hB_pos hnat_pow_le)

/-- For finite index types $\iota$ and $\kappa$ with $|\iota| < |\kappa|$, integer coefficients
$a : \iota \to \kappa \to \mathbb{Z}$, and $A, B \in \mathbb{N}$ with $1 \le A$, $|a_{i, j}| \le A$
for all $i, j$, and $(|\kappa| A)^{|\iota| / (|\kappa| - |\iota|)} \le B$, there exists a nonzero
$x : \kappa \to \mathbb{Z}$ with $|x_j| \le B$ for all $j \in \kappa$ and
$\sum_{j \in \kappa} a_{i, j} x_j = 0$ for all $i \in \iota$. -/
theorem exists_ne_zero_int_vec_sum_eq_zero_of_abs_le {a : ι → κ → ℤ} {A B : ℕ}
    (hMN : Fintype.card ι < Fintype.card κ) (hA : 1 ≤ A) (ha : ∀ i j, |a i j| ≤ (A : ℤ))
    (hB : ((Fintype.card κ * A : ℕ) : ℝ) ^
      ((Fintype.card ι : ℝ) / ((Fintype.card κ - Fintype.card ι : ℕ) : ℝ)) ≤ (B : ℝ)) :
    ∃ x : κ → ℤ, x ≠ 0 ∧ (∀ j, |x j| ≤ (B : ℤ)) ∧ ∀ i, ∑ j : κ, a i j * x j = 0 := by
  have ha' : ∀ i j, (a i j).natAbs ≤ A := fun i j ↦ by
    have h := ha i j
    rw [← _root_.Int.natCast_natAbs] at h
    exact Nat.cast_le.mp h
  obtain ⟨x, hx0, hxB, hsum⟩ := exists_ne_zero_int_vec_sum_eq_zero hMN hA ha' hB
  exact ⟨x, hx0, fun j ↦ abs_le.mpr (mem_Icc.mp (hxB j)), hsum⟩

/-- For finite index types $\iota$ and $\kappa$ with $2 |\iota| \le |\kappa|$ and $0 < |\kappa|$,
integer coefficients $a : \iota \to \kappa \to \mathbb{Z}$, and $A \in \mathbb{N}$ with $1 \le A$
and $|a_{i, j}| \le A$ for all $i, j$, there exists $x : \kappa \to \mathbb{Z}$ with
$\exists j, x_j \neq 0$, $|x_j| \le |\kappa| A$ for all $j \in \kappa$, and
$\sum_{j \in \kappa} a_{i, j} x_j = 0$ for all $i \in \iota$. -/
theorem exists_ne_zero_int_vec_sum_eq_zero_of_two_mul_card_le {a : ι → κ → ℤ} {A : ℕ}
    (hMN : 2 * Fintype.card ι ≤ Fintype.card κ) (hN : 0 < Fintype.card κ) (hA : 1 ≤ A)
    (ha : ∀ i j, |a i j| ≤ (A : ℤ)) :
    ∃ x : κ → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, |x j| ≤ (Fintype.card κ : ℤ) * (A : ℤ)) ∧
      ∀ i, ∑ j : κ, a i j * x j = 0 := by
  have hexp_le : (Fintype.card ι : ℝ) / ((Fintype.card κ - Fintype.card ι : ℕ) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
  have hbase : (1 : ℝ) ≤ ((Fintype.card κ * A : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.mul_pos hN hA)
  obtain ⟨x, hx0, hxB, hsum⟩ := exists_ne_zero_int_vec_sum_eq_zero_of_abs_le
    (B := Fintype.card κ * A) (by omega) hA ha
    (by simpa using Real.rpow_le_rpow_of_exponent_le hbase hexp_le)
  exact ⟨x, Function.ne_iff.mp hx0, fun j ↦ by simpa only [Nat.cast_mul] using hxB j, hsum⟩

/-- For finite index types $\iota$ and $\kappa$ with $2 |\iota| \le |\kappa|$ and $0 < |\kappa|$,
integer coefficients $a : \iota \to \kappa \to \mathbb{Z}$, and $B \in \mathbb{R}$ with $1 \le B$
and $|a_{i, j}| \le B$ in $\mathbb{R}$ for all $i, j$, there exists $x : \kappa \to \mathbb{Z}$
with $\exists j, x_j \neq 0$, $|x_j| \le |\kappa| B$ in $\mathbb{R}$ for all $j \in \kappa$, and
$\sum_{j \in \kappa} a_{i, j} x_j = 0$ for all $i \in \iota$. -/
theorem exists_ne_zero_int_vec_sum_eq_zero_of_two_mul_card_le_real {a : ι → κ → ℤ} {B : ℝ}
    (hMN : 2 * Fintype.card ι ≤ Fintype.card κ) (hN : 0 < Fintype.card κ) (hB : 1 ≤ B)
    (ha : ∀ i j, |(a i j : ℝ)| ≤ B) :
    ∃ x : κ → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, |(x j : ℝ)| ≤ (Fintype.card κ : ℝ) * B) ∧
      ∀ i, ∑ j : κ, a i j * x j = 0 := by
  have ha_floor : ∀ i j, |a i j| ≤ (⌊B⌋₊ : ℤ) := fun i j ↦ by
    rw [← _root_.Int.natCast_natAbs]
    exact Nat.cast_le.mpr (Nat.le_floor
      (by rw [(Nat.cast_natAbs _).trans _root_.Int.cast_abs]; exact ha i j))
  obtain ⟨x, hx0, hxA, hsum⟩ := exists_ne_zero_int_vec_sum_eq_zero_of_two_mul_card_le hMN hN
    (Nat.le_floor (by simpa using hB)) ha_floor
  refine ⟨x, hx0, fun j ↦ ?_, hsum⟩
  have hxj : |(x j : ℝ)| ≤ (Fintype.card κ : ℝ) * (⌊B⌋₊ : ℝ) := by
    simpa only [_root_.Int.cast_abs, _root_.Int.cast_mul, _root_.Int.cast_natCast] using
      _root_.Int.cast_le (R := ℝ).mpr (hxA j)
  exact hxj.trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le (zero_le_one.trans hB)) (Nat.cast_nonneg _))

/-- Specialization of Siegel's box principle to `Fin m` and `Fin n`: for $m < n$,
$a : \mathrm{Fin}\, m \to \mathrm{Fin}\, n \to \mathbb{Z}$, and $A, B \in \mathbb{N}$ with
$1 \le A$, $|a_{i, j}| \le A$, and $(n A)^{m / (n - m)} \le B$, there exists a nonzero
$x : \mathrm{Fin}\, n \to \mathbb{Z}$ with $|x_j| \le B$ and
$\sum_{j} a_{i, j} x_j = 0$ for all $i$. -/
theorem exists_ne_zero_int_vec_sum_eq_zero_fin {m n A B : ℕ} {a : Fin m → Fin n → ℤ}
    (hmn : m < n) (hA : 1 ≤ A) (ha : ∀ i j, |a i j| ≤ (A : ℤ))
    (hB : ((n * A : ℕ) : ℝ) ^ ((m : ℝ) / ((n - m : ℕ) : ℝ)) ≤ (B : ℝ)) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ (∀ j, |x j| ≤ (B : ℤ)) ∧ ∀ i, ∑ j : Fin n, a i j * x j = 0 := by
  refine exists_ne_zero_int_vec_sum_eq_zero_of_abs_le (by simpa using hmn) hA ha ?_
  simpa only [Fintype.card_fin] using hB

/-- Specialization of Siegel's box principle to `Fin m` and `Fin n` with $2 m \le n$ and $0 < n$:
for $a : \mathrm{Fin}\, m \to \mathrm{Fin}\, n \to \mathbb{Z}$ and $A \in \mathbb{N}$ with
$1 \le A$ and $|a_{i, j}| \le A$, there exists $x : \mathrm{Fin}\, n \to \mathbb{Z}$ with
$\exists j, x_j \neq 0$, $|x_j| \le n A$, and $\sum_{j} a_{i, j} x_j = 0$ for all $i$. -/
theorem exists_ne_zero_int_vec_sum_eq_zero_of_two_mul_le_fin {m n A : ℕ}
    {a : Fin m → Fin n → ℤ} (hmn : 2 * m ≤ n) (hn : 0 < n) (hA : 1 ≤ A)
    (ha : ∀ i j, |a i j| ≤ (A : ℤ)) :
    ∃ x : Fin n → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, |x j| ≤ (n : ℤ) * (A : ℤ)) ∧
      ∀ i, ∑ j : Fin n, a i j * x j = 0 := by
  simpa only [Fintype.card_fin] using
    exists_ne_zero_int_vec_sum_eq_zero_of_two_mul_card_le
      (by simpa using hmn) (by simpa using hn) hA ha

/-- Real-bound specialization of Siegel's box principle to `Fin m` and `Fin n` with $2 m \le n$
and $0 < n$: for $a : \mathrm{Fin}\, m \to \mathrm{Fin}\, n \to \mathbb{Z}$ and $B \in \mathbb{R}$
with $1 \le B$ and $|a_{i, j}| \le B$ in $\mathbb{R}$, there exists
$x : \mathrm{Fin}\, n \to \mathbb{Z}$ with $\exists j, x_j \neq 0$, $|x_j| \le n B$ in
$\mathbb{R}$, and $\sum_{j} a_{i, j} x_j = 0$ for all $i$. -/
theorem exists_ne_zero_int_vec_sum_eq_zero_of_two_mul_le_real_fin {m n : ℕ}
    {a : Fin m → Fin n → ℤ} {B : ℝ} (hmn : 2 * m ≤ n) (hn : 0 < n) (hB : 1 ≤ B)
    (ha : ∀ i j, |(a i j : ℝ)| ≤ B) :
    ∃ x : Fin n → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, |(x j : ℝ)| ≤ (n : ℝ) * B) ∧
      ∀ i, ∑ j : Fin n, a i j * x j = 0 := by
  simpa only [Fintype.card_fin] using
    exists_ne_zero_int_vec_sum_eq_zero_of_two_mul_card_le_real
      (by simpa using hmn) (by simpa using hn) hB ha

end SiegelBoxPrinciple

namespace Matrix

open Finset

variable {ι κ : Type*} [Fintype κ] [Fintype ι]

/-- **Siegel's box principle in `Matrix.mulVec` pigeonhole form**: for finite index types $\iota$
and $\kappa$, an integer matrix $M \in \mathbb{Z}^{\iota \times \kappa}$, and $A, B \in \mathbb{N}$
with $|M_{i, j}| \le A$ for all $i, j$ and $(|\kappa| A B + 1)^{|\iota|} < (B + 1)^{|\kappa|}$,
there exists a nonzero integer vector $x : \kappa \to \mathbb{Z}$ with $x_j \in [-B, B]$ for all
$j \in \kappa$ and $M x = 0$ (via `Matrix.mulVec`). -/
theorem exists_int_vec_mulVec_eq_zero_of_pow_lt {M : _root_.Matrix ι κ ℤ} {A B : ℕ}
    (hM : ∀ i j, (M i j).natAbs ≤ A)
    (hcard : (Fintype.card κ * A * B + 1) ^ Fintype.card ι < (B + 1) ^ Fintype.card κ) :
    ∃ x : κ → ℤ, x ≠ 0 ∧ (∀ j, x j ∈ Icc (-(B : ℤ)) (B : ℤ)) ∧ _root_.Matrix.mulVec M x = 0 := by
  obtain ⟨x, hx0, hxB, hsum⟩ := Int.exists_ne_zero_int_vec_sum_eq_zero_of_pow_lt hM hcard
  exact ⟨x, hx0, hxB, funext hsum⟩

/-- **Siegel's box principle in `Matrix.mulVec` form**: for finite index types $\iota$ and $\kappa$
with $|\iota| < |\kappa|$, an integer matrix $M \in \mathbb{Z}^{\iota \times \kappa}$, and
$A, B \in \mathbb{N}$ with $1 \le A$, $|M_{i, j}| \le A$ for all $i, j$, and
$(|\kappa| A)^{|\iota| / (|\kappa| - |\iota|)} \le B$, there exists a nonzero integer vector
$x : \kappa \to \mathbb{Z}$ with $|x_j| \le B$ for all $j \in \kappa$ and $M x = 0$ (via
`Matrix.mulVec`). -/
theorem exists_int_vec_mulVec_eq_zero_bound {M : _root_.Matrix ι κ ℤ} {A B : ℕ}
    (hMN : Fintype.card ι < Fintype.card κ) (hA : 1 ≤ A) (hM : ∀ i j, |M i j| ≤ (A : ℤ))
    (hB : ((Fintype.card κ * A : ℕ) : ℝ) ^
      ((Fintype.card ι : ℝ) / ((Fintype.card κ - Fintype.card ι : ℕ) : ℝ)) ≤ (B : ℝ)) :
    ∃ x : κ → ℤ, x ≠ 0 ∧ (∀ j, |x j| ≤ (B : ℤ)) ∧ _root_.Matrix.mulVec M x = 0 := by
  obtain ⟨x, hx0, hxB, hsum⟩ := Int.exists_ne_zero_int_vec_sum_eq_zero_of_abs_le hMN hA hM hB
  exact ⟨x, hx0, hxB, funext hsum⟩

/-- Specialization of `PaperLib.Int.Matrix.exists_int_vec_mulVec_eq_zero_bound` to `Fin m` and
`Fin n`: for $m < n$, $M \in \mathbb{Z}^{\mathrm{Fin}\, m \times \mathrm{Fin}\, n}$, and
$A, B \in \mathbb{N}$ with $1 \le A$, $|M_{i, j}| \le A$, and $(n A)^{m / (n - m)} \le B$, there
exists a nonzero $x : \mathrm{Fin}\, n \to \mathbb{Z}$ with $|x_j| \le B$ and $M x = 0$. -/
theorem exists_int_vec_mulVec_eq_zero_fin {m n A B : ℕ} {M : _root_.Matrix (Fin m) (Fin n) ℤ}
    (hmn : m < n) (hA : 1 ≤ A) (hM : ∀ i j, |M i j| ≤ (A : ℤ))
    (hB : ((n * A : ℕ) : ℝ) ^ ((m : ℝ) / ((n - m : ℕ) : ℝ)) ≤ (B : ℝ)) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ (∀ j, |x j| ≤ (B : ℤ)) ∧ _root_.Matrix.mulVec M x = 0 := by
  obtain ⟨x, hx0, hxB, hsum⟩ := Int.exists_ne_zero_int_vec_sum_eq_zero_fin hmn hA hM hB
  exact ⟨x, hx0, hxB, funext hsum⟩

-- Concrete non-vacuity witness for `PaperLib.Int.Matrix.exists_int_vec_mulVec_eq_zero_fin`: the
-- nontrivial `1 × 2` integer system `2 x₀ - 3 x₁ = 0` satisfies all hypotheses with `A = 3` and
-- `B = 6`, yielding a nonzero solution `x : Fin 2 → ℤ` with `|x j| ≤ 6` and `M *ᵥ x = 0`.
example :
    ∃ x : Fin 2 → ℤ, x ≠ 0 ∧ (∀ j, |x j| ≤ (6 : ℤ)) ∧
      _root_.Matrix.mulVec
        (_root_.Matrix.of (m := Fin 1) (n := Fin 2) fun _ j ↦ if j = 0 then (2 : ℤ) else -3)
        x = 0 := by
  refine exists_int_vec_mulVec_eq_zero_fin (A := 3) (B := 6) (by decide) (by decide)
    (fun i j ↦ ?_) (by norm_num)
  fin_cases i
  fin_cases j <;> decide

end Matrix

end Int

end PaperLib
