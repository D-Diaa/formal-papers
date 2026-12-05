module

public import PaperLib.NumberTheory.BoundedPrimeGaps.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Multidimensional Selberg Sieve on Well-Distributed Subsets

Discrete multidimensional Selberg sieve machinery for the Maynard--Tao method on well-distributed
subsets of $\mathbb{N}$:
- **Multidimensional sieve weights and sums** (`maynardSieveWeight`, `maynardSieveS1`,
  `maynardSieveS2`) and the Maynard positivity criterion
  (`exists_mem_card_primes_ge_of_maynardSieve_gt`).
- **Congruence-sum expansions and prime-coordinate reduction** (`congruenceSum`,
  `primeCongruenceSum`, `maynardSieveS1_eq_sum_congruenceSum`,
  `maynardSieveS2_eq_sum_primeCongruenceSum`, `maynardSieveS2_eq_filter_eq_one`,
  `abs_maynardSieveS1_sub_le`, `abs_maynardSieveS2_sub_le`).
- **Exact multidimensional Selberg diagonalization** (`selbergShiftTotient`,
  `selbergQuadForm1_eq_diag`, `selbergQuadForm2_eq_diag`, positive semidefiniteness).
- **Pairwise-coprime odd squarefree divisor-lattice evaluations and Mertens amplification**
  (`selbergQuadForm1_divisors_pi`, `selbergQuadForm2_divisors_slice`,
  `exists_coprime_maynard_quadForm_ratio_gt`, `exists_mem_card_primes_ge_of_wellDistributed`,
  `exists_admissible_coprime_wellDistributed_primes`) together with concrete pairwise-coprime
  sharpness and exact CRT non-vacuity witnesses (`selbergQuadForm_ratio_coprime_three_five`,
  `congruenceSum_Icc_three_five_exact`, `maynardSieve_witness_zero_two`,
  `wellDistributed_primeCluster_witness_three_five`).

All results are proved unconditionally from standard Lean axioms.
-/

public section

namespace Pretentious

open Finset
open scoped BigOperators

/-! ## Multidimensional Selberg Sieve Weights and Positivity Criterion -/

/-- Squared Selberg sieve weight at $n$ for support $S$, weights $\lambda$, and shift tuple $h$. -/
noncomputable def maynardSieveWeight {k : ℕ} (S : Finset (Fin k → ℕ))
    (lam : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (n : ℕ) : ℝ :=
  (∑ v ∈ S, if ∀ i, v i ∣ n + h i then lam v else 0) ^ 2

theorem maynardSieveWeight_def {k : ℕ} (S : Finset (Fin k → ℕ))
    (lam : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (n : ℕ) :
    maynardSieveWeight S lam h n =
      (∑ v ∈ S, if ∀ i, v i ∣ n + h i then lam v else 0) ^ 2 := by rfl

theorem maynardSieveWeight_nonneg {k : ℕ} (S : Finset (Fin k → ℕ))
    (lam : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (n : ℕ) : 0 ≤ maynardSieveWeight S lam h n :=
  sq_nonneg _

/-- First Maynard--Selberg sieve sum $S_1(A, w; S, \lambda, h)$. -/
noncomputable def maynardSieveS1 (A : Finset ℕ) (w : ℕ → ℝ) {k : ℕ}
    (S : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) : ℝ :=
  ∑ n ∈ A, w n * maynardSieveWeight S lam h n

theorem maynardSieveS1_def (A : Finset ℕ) (w : ℕ → ℝ) {k : ℕ}
    (S : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) :
    maynardSieveS1 A w S lam h = ∑ n ∈ A, w n * maynardSieveWeight S lam h n := by rfl

theorem maynardSieveS1_nonneg {A : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ n ∈ A, 0 ≤ w n)
    {k : ℕ} (S : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) :
    0 ≤ maynardSieveS1 A w S lam h :=
  Finset.sum_nonneg fun n hn ↦ mul_nonneg (hw n hn) (maynardSieveWeight_nonneg S lam h n)

/-- Prime-weighted $j$-th Maynard--Selberg sieve sum $S_2^{(j)}(A, w; S, \lambda, h)$. -/
noncomputable def maynardSieveS2 (A : Finset ℕ) (w : ℕ → ℝ) {k : ℕ}
    (S : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (j : Fin k) : ℝ :=
  ∑ n ∈ A, if (n + h j).Prime then w n * maynardSieveWeight S lam h n else 0

theorem maynardSieveS2_def (A : Finset ℕ) (w : ℕ → ℝ) {k : ℕ}
    (S : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (j : Fin k) :
    maynardSieveS2 A w S lam h j =
      ∑ n ∈ A, if (n + h j).Prime then w n * maynardSieveWeight S lam h n else 0 := by rfl

theorem maynardSieveS2_nonneg {A : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ n ∈ A, 0 ≤ w n)
    {k : ℕ} (S : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (j : Fin k) :
    0 ≤ maynardSieveS2 A w S lam h j :=
  Finset.sum_nonneg fun n hn ↦ by
    split_ifs
    · exact mul_nonneg (hw n hn) (maynardSieveWeight_nonneg S lam h n)
    · exact le_rfl

/-- **Maynard Positivity Criterion**: if $\rho S_1 < \sum_j S_2^{(j)}$ on a nonnegatively weighted
finite set $(A, w)$ for an injective shift tuple $h$, then some $n \in A$ with $w(n) > 0$ has at
least $\lfloor \rho \rfloor + 1$ primes among $\{n + h_i\}$. -/
theorem exists_mem_card_primes_ge_of_maynardSieve_gt {A : Finset ℕ} {w : ℕ → ℝ} {k : ℕ}
    {S : Finset (Fin k → ℕ)} {lam : (Fin k → ℕ) → ℝ} {h : Fin k → ℕ} {ρ : ℝ}
    (hw : ∀ n ∈ A, 0 ≤ w n) (hh : Function.Injective h) (hρ : 0 ≤ ρ)
    (hgt : ρ * maynardSieveS1 A w S lam h < ∑ j : Fin k, maynardSieveS2 A w S lam h j) :
    ∃ n ∈ A, 0 < w n ∧
      ⌊ρ⌋₊ + 1 ≤ ((Finset.univ.image h).filter (fun shift ↦ (n + shift).Prime)).card := by
  have hdiff : 0 < ∑ n ∈ A, w n * maynardSieveWeight S lam h n *
      ((∑ j : Fin k, if (n + h j).Prime then (1 : ℝ) else 0) - ρ) := by
    have heq : (∑ j : Fin k, maynardSieveS2 A w S lam h j) - ρ * maynardSieveS1 A w S lam h =
        ∑ n ∈ A, w n * maynardSieveWeight S lam h n *
          ((∑ j : Fin k, if (n + h j).Prime then (1 : ℝ) else 0) - ρ) := by
      rw [maynardSieveS1_def, Finset.mul_sum]; simp_rw [maynardSieveS2_def]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_sub, Finset.mul_sum, mul_comm ρ]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    linarith
  have hex : ∃ n ∈ A, 0 < w n * maynardSieveWeight S lam h n *
      ((∑ j : Fin k, if (n + h j).Prime then (1 : ℝ) else 0) - ρ) := by
    by_contra hcontra; push Not at hcontra; linarith [Finset.sum_nonpos hcontra]
  rcases hex with ⟨n, hnA, hpos⟩
  have hwn_pos : 0 < w n := (hw n hnA).lt_of_ne' fun h0 ↦ by
    simp only [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hW_pos : 0 < maynardSieveWeight S lam h n :=
    (maynardSieveWeight_nonneg S lam h n).lt_of_ne' fun h0 ↦ by
      simp only [h0, mul_zero, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hsum_gt : ρ < ∑ j : Fin k, if (n + h j).Prime then (1 : ℝ) else 0 := by
    linarith [pos_of_mul_pos_right hpos (mul_pos hwn_pos hW_pos).le]
  have hcard_eq : (∑ j : Fin k, if (n + h j).Prime then (1 : ℝ) else 0) =
      (((Finset.univ.image h).filter (fun shift ↦ (n + shift).Prime)).card : ℝ) := by
    rw [Finset.sum_boole]
    have hset : (Finset.univ.image h).filter (fun shift ↦ (n + shift).Prime) =
        (Finset.univ.filter (fun j : Fin k ↦ (n + h j).Prime)).image h := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨j, hj⟩, hp⟩ ↦ ⟨j, hj ▸ hp, hj⟩, fun ⟨j, hp, hj⟩ ↦ ⟨⟨j, hj⟩, hj ▸ hp⟩⟩
    rw [hset, Finset.card_image_of_injective _ hh]
  rw [hcard_eq] at hsum_gt
  exact ⟨n, hnA, hwn_pos, Nat.succ_le_of_lt ((Nat.floor_lt hρ).mpr hsum_gt)⟩

/-! ## Congruence-Sum Expansions and Prime-Coordinate Reduction -/

/-- Congruence sum $\sum_{n \in A,\, \forall i,\, m_i \mid n + h_i} w(n)$. -/
def congruenceSum (A : Finset ℕ) (w : ℕ → ℝ) {k : ℕ} (h : Fin k → ℕ) (m : Fin k → ℕ) : ℝ :=
  ∑ n ∈ A, if ∀ i, m i ∣ n + h i then w n else 0

theorem congruenceSum_def (A : Finset ℕ) (w : ℕ → ℝ) {k : ℕ} (h : Fin k → ℕ) (m : Fin k → ℕ) :
    congruenceSum A w h m = ∑ n ∈ A, if ∀ i, m i ∣ n + h i then w n else 0 := by rfl

/-- Prime-weighted congruence sum $\sum_{n \in A,\, (n + h_j)\text{ prime},\,
\forall i,\, m_i \mid n + h_i} w(n)$. -/
def primeCongruenceSum (A : Finset ℕ) (w : ℕ → ℝ) {k : ℕ} (h : Fin k → ℕ)
    (j : Fin k) (m : Fin k → ℕ) : ℝ :=
  ∑ n ∈ A, if (n + h j).Prime ∧ ∀ i, m i ∣ n + h i then w n else 0

theorem primeCongruenceSum_def (A : Finset ℕ) (w : ℕ → ℝ) {k : ℕ} (h : Fin k → ℕ)
    (j : Fin k) (m : Fin k → ℕ) :
    primeCongruenceSum A w h j m =
      ∑ n ∈ A, if (n + h j).Prime ∧ ∀ i, m i ∣ n + h i then w n else 0 := by rfl

private lemma sum_weighted_sq_eq_sum_lcm (A : Finset ℕ) (u : ℕ → ℝ) {k : ℕ}
    (S : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) :
    ∑ n ∈ A, u n * maynardSieveWeight S lam h n =
      ∑ v₁ ∈ S, ∑ v₂ ∈ S, lam v₁ * lam v₂ *
        ∑ n ∈ A, if ∀ i, Nat.lcm (v₁ i) (v₂ i) ∣ n + h i then u n else 0 := by
  simp_rw [maynardSieveWeight_def, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v₂ _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have hlcm : (∀ i, Nat.lcm (v₁ i) (v₂ i) ∣ n + h i) ↔
      (∀ i, v₁ i ∣ n + h i) ∧ (∀ i, v₂ i ∣ n + h i) := by simp only [Nat.lcm_dvd_iff, forall_and]
  by_cases h1 : ∀ i, v₁ i ∣ n + h i <;> by_cases h2 : ∀ i, v₂ i ∣ n + h i <;>
    simp [hlcm, h1, h2]; ring

/-- Exact algebraic expansion of `maynardSieveS1` into pairwise lcm congruence sums. -/
theorem maynardSieveS1_eq_sum_congruenceSum (A : Finset ℕ) (w : ℕ → ℝ) {k : ℕ}
    (S : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) :
    maynardSieveS1 A w S lam h =
      ∑ v₁ ∈ S, ∑ v₂ ∈ S, lam v₁ * lam v₂ *
        congruenceSum A w h (fun i ↦ Nat.lcm (v₁ i) (v₂ i)) :=
  sum_weighted_sq_eq_sum_lcm A w S lam h

/-- Exact algebraic expansion of `maynardSieveS2` into pairwise lcm prime congruence sums. -/
theorem maynardSieveS2_eq_sum_primeCongruenceSum (A : Finset ℕ) (w : ℕ → ℝ) {k : ℕ}
    (S : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (j : Fin k) :
    maynardSieveS2 A w S lam h j =
      ∑ v₁ ∈ S, ∑ v₂ ∈ S, lam v₁ * lam v₂ *
        primeCongruenceSum A w h j (fun i ↦ Nat.lcm (v₁ i) (v₂ i)) := by
  have hlhs : maynardSieveS2 A w S lam h j =
      ∑ n ∈ A, (if (n + h j).Prime then w n else 0) * maynardSieveWeight S lam h n := by
    rw [maynardSieveS2_def]; exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp
  rw [hlhs, sum_weighted_sq_eq_sum_lcm]
  refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ congrArg _ ?_
  rw [primeCongruenceSum_def]; exact Finset.sum_congr rfl fun n _ ↦ by
    by_cases hp : (n + h j).Prime <;> by_cases hd : ∀ i, Nat.lcm (v₁ i) (v₂ i) ∣ n + h i <;>
      simp [hp, hd]

/-- Prime-coordinate reduction for `maynardSieveS2`. -/
theorem maynardSieveS2_eq_filter_eq_one {A : Finset ℕ} (w : ℕ → ℝ) {k : ℕ}
    {S : Finset (Fin k → ℕ)} (lam : (Fin k → ℕ) → ℝ) {h : Fin k → ℕ} (j : Fin k)
    (hsmall : ∀ n ∈ A, (n + h j).Prime → ∀ v ∈ S, v j < n + h j) :
    maynardSieveS2 A w S lam h j = maynardSieveS2 A w (S.filter fun v ↦ v j = 1) lam h j := by
  simp only [maynardSieveS2_def, maynardSieveWeight_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  by_cases hp : (n + h j).Prime
  · simp only [hp, ite_true]; congr 2; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    by_cases hdvd : ∀ i, v i ∣ n + h i
    · have hv1 : v j = 1 :=
        (hp.eq_one_or_self_of_dvd (v j) (hdvd j)).resolve_right (ne_of_lt (hsmall n hn hp v hv))
      simp [hdvd, hv1]
    · simp [hdvd]
  · simp [hp]

private lemma abs_double_sum_sub_le {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (c g : ι → ι → ℝ) (X : ℝ) :
    |(∑ v₁ ∈ S, ∑ v₂ ∈ S, a v₁ * a v₂ * c v₁ v₂) -
      X * ∑ v₁ ∈ S, ∑ v₂ ∈ S, a v₁ * a v₂ * g v₁ v₂| ≤
      ∑ v₁ ∈ S, ∑ v₂ ∈ S, |a v₁ * a v₂| * |c v₁ v₂ - X * g v₁ v₂| := by
  rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v₁ _ ↦ ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v₂ _ ↦ ?_)
  rw [← abs_mul]; exact le_of_eq (congrArg abs (by ring))

/-- Remainder bound for `maynardSieveS1` against a general density $g_1$ and scale $X_1$. -/
theorem abs_maynardSieveS1_sub_le (A : Finset ℕ) (w : ℕ → ℝ) {k : ℕ}
    (S : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ)
    (X₁ : ℝ) (g₁ : (Fin k → ℕ) → ℝ) :
    |maynardSieveS1 A w S lam h -
      X₁ * ∑ v₁ ∈ S, ∑ v₂ ∈ S, lam v₁ * lam v₂ * g₁ (fun i ↦ Nat.lcm (v₁ i) (v₂ i))| ≤
      ∑ v₁ ∈ S, ∑ v₂ ∈ S, |lam v₁ * lam v₂| *
        |congruenceSum A w h (fun i ↦ Nat.lcm (v₁ i) (v₂ i)) -
          X₁ * g₁ (fun i ↦ Nat.lcm (v₁ i) (v₂ i))| := by
  rw [maynardSieveS1_eq_sum_congruenceSum]; exact abs_double_sum_sub_le S lam _ _ X₁

/-- Remainder bound for `maynardSieveS2` against a general density $g_2$ and scale $X_2$. -/
theorem abs_maynardSieveS2_sub_le (A : Finset ℕ) (w : ℕ → ℝ) {k : ℕ}
    (S : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (j : Fin k)
    (X₂ : ℝ) (g₂ : (Fin k → ℕ) → ℝ) :
    |maynardSieveS2 A w S lam h j -
      X₂ * ∑ v₁ ∈ S, ∑ v₂ ∈ S, lam v₁ * lam v₂ * g₂ (fun i ↦ Nat.lcm (v₁ i) (v₂ i))| ≤
      ∑ v₁ ∈ S, ∑ v₂ ∈ S, |lam v₁ * lam v₂| *
        |primeCongruenceSum A w h j (fun i ↦ Nat.lcm (v₁ i) (v₂ i)) -
          X₂ * g₂ (fun i ↦ Nat.lcm (v₁ i) (v₂ i))| := by
  rw [maynardSieveS2_eq_sum_primeCongruenceSum]; exact abs_double_sum_sub_le S lam _ _ X₂

/-! ## Exact Multidimensional Selberg Diagonalization -/

/-- Shifted totient function $\varphi_2(r) = \prod_{p \mid r} (p - 2)$. -/
def selbergShiftTotient (r : ℕ) : ℕ := ∏ p ∈ r.primeFactors, (p - 2)

theorem selbergShiftTotient_def (r : ℕ) :
    selbergShiftTotient r = ∏ p ∈ r.primeFactors, (p - 2) := by rfl

@[simp] theorem selbergShiftTotient_one : selbergShiftTotient 1 = 1 := by
  simp [selbergShiftTotient_def]

theorem selbergShiftTotient_prime {p : ℕ} (hp : p.Prime) : selbergShiftTotient p = p - 2 := by
  simp [selbergShiftTotient_def, hp.primeFactors]

theorem selbergShiftTotient_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    selbergShiftTotient (a * b) = selbergShiftTotient a * selbergShiftTotient b := by
  by_cases ha : a = 0
  · subst ha; simp only [Nat.coprime_zero_left] at hab; subst hab; simp
  by_cases hb : b = 0
  · subst hb; simp only [Nat.coprime_zero_right] at hab; subst hab; simp
  rw [selbergShiftTotient_def, selbergShiftTotient_def, selbergShiftTotient_def,
    Nat.primeFactors_mul ha hb, Finset.prod_union hab.disjoint_primeFactors]

/-- Divisor-sum identity $\sum_{r \mid m} \varphi_2(r) = \varphi(m)$ for odd squarefree $m$. -/
theorem sum_divisors_selbergShiftTotient {m : ℕ} (hm : Squarefree m) (h2 : m.Coprime 2) :
    ∑ r ∈ m.divisors, selbergShiftTotient r = m.totient := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
    set p : ℕ := m.minFac; have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m := Nat.minFac_dvd m
    set m' : ℕ := m / p; have hm_eq : m = p * m' := (Nat.mul_div_cancel' hpm).symm
    have hcop : p.Coprime m' := hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      hp.not_isUnit (hm p (hm_eq ▸ mul_dvd_mul_left p hdvd))
    have hm'_sq : Squarefree m' := hm.squarefree_of_dvd (hm_eq ▸ dvd_mul_left m' p)
    have hm'_2 : m'.Coprime 2 := h2.coprime_dvd_left (hm_eq ▸ dvd_mul_left m' p)
    have hp_ge3 : 3 ≤ p := by
      have hp2 := hp.two_le
      have hne2 : p ≠ 2 := fun hpeq ↦ by
        have := Nat.dvd_gcd (hpeq ▸ hpm) (dvd_refl 2); rw [h2.gcd_eq_one] at this; omega
      omega
    have hdiv : m.divisors = m'.divisors ∪ m'.divisors.image (p * ·) := by
      ext r; simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, hm.ne_zero,
        hm'_sq.ne_zero, and_true, ne_eq, not_false_eq_true]
      exact ⟨fun hrm ↦ if hpr : p ∣ r then Or.inr (let ⟨s, hs⟩ := hpr; ⟨s,
        (Nat.mul_dvd_mul_iff_left hp.pos).mp (hm_eq ▸ hs ▸ hrm), hs.symm⟩)
        else Or.inl ((hp.coprime_iff_not_dvd.mpr hpr).symm.dvd_of_dvd_mul_left (hm_eq ▸ hrm)),
        fun h ↦ h.elim (fun hrm' ↦ hm_eq ▸ dvd_mul_of_dvd_right hrm' p)
          (fun ⟨s, hsm', hs⟩ ↦ hs ▸ hm_eq ▸ mul_dvd_mul_left p hsm')⟩
    have hdisj : Disjoint m'.divisors (m'.divisors.image (p * ·)) :=
      Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
        rcases Finset.mem_image.mp hr2 with ⟨s, _, rfl⟩
        exact (hp.coprime_iff_not_dvd.mp hcop)
          (dvd_trans (dvd_mul_right p s) (Nat.dvd_of_mem_divisors hr1))
    rw [hdiv, Finset.sum_union hdisj,
      Finset.sum_image fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h,
      show ∑ s ∈ m'.divisors, selbergShiftTotient (p * s) =
          (p - 2) * ∑ s ∈ m'.divisors, selbergShiftTotient s by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s hs ↦ by
          rw [selbergShiftTotient_mul_of_coprime
            (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hs)), selbergShiftTotient_prime hp],
      ih m' (Nat.div_lt_self hm_pos hp.one_lt) hm'_sq hm'_2,
      hm_eq, Nat.totient_mul hcop, Nat.totient_prime hp, ← one_add_mul,
      show 1 + (p - 2) = p - 1 by omega]

/-- Elementary reciprocal-lcm identity. -/
theorem inv_lcm_eq_sum_totient {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    ((Nat.lcm d e : ℕ) : ℝ)⁻¹ =
      (d : ℝ)⁻¹ * (e : ℝ)⁻¹ * ∑ r ∈ (Nat.gcd d e).divisors, (r.totient : ℝ) := by
  have hsum : (∑ r ∈ (Nat.gcd d e).divisors, (r.totient : ℝ)) = ((Nat.gcd d e : ℕ) : ℝ) := by
    exact_mod_cast Nat.sum_totient (Nat.gcd d e)
  have hmul : ((Nat.gcd d e : ℕ) : ℝ) * ((Nat.lcm d e : ℕ) : ℝ) = (d : ℝ) * (e : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm d e
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have he' : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he
  have hl' : ((Nat.lcm d e : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero hd he)
  rw [hsum]; field_simp [hd', he', hl']; linarith

/-- Shifted-totient reciprocal-lcm identity for odd squarefree $d$ and nonzero $e$. -/
theorem inv_totient_lcm_eq_sum_shiftTotient {d e : ℕ} (hd : Squarefree d) (hd2 : d.Coprime 2)
    (he : e ≠ 0) :
    ((Nat.lcm d e).totient : ℝ)⁻¹ =
      (d.totient : ℝ)⁻¹ * (e.totient : ℝ)⁻¹ *
        ∑ r ∈ (Nat.gcd d e).divisors, (selbergShiftTotient r : ℝ) := by
  set g : ℕ := Nat.gcd d e; have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d e
  have hg_sq : Squarefree g := hd.squarefree_of_dvd hg_dvd_d
  set d' : ℕ := d / g; have hd_eq : g * d' = d := Nat.mul_div_cancel' hg_dvd_d
  have hg_cop_d' : g.Coprime d' := Nat.coprime_iff_gcd_eq_one.mpr <| by
    by_contra hne; exact (Nat.minFac_prime hne).not_isUnit (hd _ (hd_eq ▸ mul_dvd_mul
      (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _))
      (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _))))
  have hd'_cop_e : d'.Coprime e := Nat.coprime_iff_gcd_eq_one.mpr <| by
    by_contra hne; set q : ℕ := (d'.gcd e).minFac
    have hqd' : q ∣ d' := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    exact (Nat.minFac_prime hne).not_isUnit (hd q (hd_eq ▸ mul_dvd_mul
      (Nat.dvd_gcd (hd_eq ▸ dvd_mul_of_dvd_right hqd' g)
        (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _))) hqd'))
  have hlcm_eq : Nat.lcm d e = d' * e :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg_sq.ne_zero)
      (by rw [Nat.gcd_mul_lcm, ← mul_assoc, hd_eq])
  have htotR : ((Nat.lcm d e).totient : ℝ) * (g.totient : ℝ) =
      (d.totient : ℝ) * (e.totient : ℝ) :=
    by exact_mod_cast (show (Nat.lcm d e).totient * g.totient = d.totient * e.totient by
      rw [hlcm_eq, Nat.totient_mul hd'_cop_e, ← hd_eq, Nat.totient_mul hg_cop_d']; ring)
  have hsum : (∑ r ∈ g.divisors, (selbergShiftTotient r : ℝ)) = (g.totient : ℝ) := by
    exact_mod_cast sum_divisors_selbergShiftTotient hg_sq (hd2.coprime_dvd_left hg_dvd_d)
  have hd_t : (d.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd.ne_zero)).ne'
  have he_t : (e.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero he)).ne'
  have hl_t : ((Nat.lcm d e).totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne_zero he))).ne'
  rw [hsum]; field_simp [hd_t, he_t, hl_t]; linarith

private lemma selbergQuadForm_eq_diag_aux {k : ℕ} {S Rset : Finset (Fin k → ℕ)}
    (lam : (Fin k → ℕ) → ℝ) (f g : ℕ → ℝ) (hpos : ∀ v ∈ S, ∀ i, v i ≠ 0)
    (hdiv : ∀ v ∈ S, ∀ r : Fin k → ℕ, (∀ i, r i ∣ v i) → r ∈ Rset)
    (hlcm : ∀ v₁ ∈ S, ∀ v₂ ∈ S, ∀ i,
      (f (Nat.lcm (v₁ i) (v₂ i)))⁻¹ =
        (f (v₁ i))⁻¹ * (f (v₂ i))⁻¹ * ∑ r ∈ (Nat.gcd (v₁ i) (v₂ i)).divisors, g r) :
    ∑ v₁ ∈ S, ∑ v₂ ∈ S, lam v₁ * lam v₂ / ∏ i : Fin k, f (Nat.lcm (v₁ i) (v₂ i)) =
      ∑ r ∈ Rset, (∏ i : Fin k, g (r i)) *
        (∑ v ∈ S, if ∀ i, r i ∣ v i then lam v / ∏ i : Fin k, f (v i) else 0) ^ 2 := by
  have hterm : ∀ v₁ ∈ S, ∀ v₂ ∈ S,
      lam v₁ * lam v₂ / ∏ i : Fin k, f (Nat.lcm (v₁ i) (v₂ i)) =
        ∑ r ∈ Rset, if (∀ i, r i ∣ v₁ i) ∧ (∀ i, r i ∣ v₂ i) then
          (∏ i : Fin k, g (r i)) *
            (lam v₁ / ∏ i, f (v₁ i)) * (lam v₂ / ∏ i, f (v₂ i)) else 0 := fun v₁ hv₁ v₂ hv₂ ↦ by
    have hprod : (∏ i : Fin k, f (Nat.lcm (v₁ i) (v₂ i)))⁻¹ =
        (∏ i : Fin k, (f (v₁ i))⁻¹) * (∏ i : Fin k, (f (v₂ i))⁻¹) *
          ∑ r ∈ Fintype.piFinset (fun i : Fin k ↦ (Nat.gcd (v₁ i) (v₂ i)).divisors),
            ∏ i : Fin k, g (r i) := by
      rw [← Finset.prod_inv_distrib]
      simp_rw [hlcm v₁ hv₁ v₂ hv₂, Finset.prod_mul_distrib, Finset.prod_univ_sum]
    have hsum_eq : ∑ r ∈ Fintype.piFinset (fun i : Fin k ↦ (Nat.gcd (v₁ i) (v₂ i)).divisors),
          ∏ i : Fin k, g (r i) =
        ∑ r ∈ Rset, if (∀ i, r i ∣ v₁ i) ∧ (∀ i, r i ∣ v₂ i) then
          ∏ i : Fin k, g (r i) else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext r; simp only [Fintype.mem_piFinset, Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff,
        ne_eq]
      exact ⟨fun hr ↦ ⟨hdiv v₁ hv₁ r fun i ↦ (hr i).1.1, fun i ↦ (hr i).1.1, fun i ↦ (hr i).1.2⟩,
        fun ⟨_, h1, h2⟩ i ↦ ⟨⟨h1 i, h2 i⟩, Nat.gcd_ne_zero_left (hpos v₁ hv₁ i)⟩⟩
    rw [div_eq_mul_inv, hprod, hsum_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs
    · rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib]; ring
    · ring
  rw [Finset.sum_congr rfl fun v₁ hv₁ ↦ Finset.sum_congr rfl fun v₂ hv₂ ↦ hterm v₁ hv₁ v₂ hv₂,
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun v₁ _ ↦
    Finset.sum_congr rfl fun v₂ _ ↦ by
      by_cases h1 : ∀ i, r i ∣ v₁ i <;> by_cases h2 : ∀ i, r i ∣ v₂ i <;> simp [h1, h2]; ring

/-- Multidimensional Selberg quadratic form for $S_1$. -/
noncomputable def selbergQuadForm1 {k : ℕ} (S : Finset (Fin k → ℕ))
    (lam : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ v₁ ∈ S, ∑ v₂ ∈ S, lam v₁ * lam v₂ / ∏ i : Fin k, (Nat.lcm (v₁ i) (v₂ i) : ℝ)

theorem selbergQuadForm1_def {k : ℕ} (S : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ) :
    selbergQuadForm1 S lam =
      ∑ v₁ ∈ S, ∑ v₂ ∈ S, lam v₁ * lam v₂ / ∏ i : Fin k, (Nat.lcm (v₁ i) (v₂ i) : ℝ) := by rfl

/-- Selberg linear form $y_1(r) = \sum_{v \in S,\, r \mid v} \lambda_v / \prod_i v_i$. -/
noncomputable def maynardY1 {k : ℕ} (S : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ)
    (r : Fin k → ℕ) : ℝ :=
  ∑ v ∈ S, if ∀ i, r i ∣ v i then lam v / ∏ i : Fin k, (v i : ℝ) else 0

theorem maynardY1_def {k : ℕ} (S : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ) (r : Fin k → ℕ) :
    maynardY1 S lam r =
      ∑ v ∈ S, if ∀ i, r i ∣ v i then lam v / ∏ i : Fin k, (v i : ℝ) else 0 := by rfl

/-- Diagonalized $S_1$ Selberg quadratic form $\sum_{r \in R} (\prod_i \varphi(r_i)) y(r)^2$. -/
noncomputable def maynardDiagQuadForm1 {k : ℕ} (Rset : Finset (Fin k → ℕ))
    (y : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ r ∈ Rset, (∏ i : Fin k, ((r i).totient : ℝ)) * (y r) ^ 2

theorem maynardDiagQuadForm1_def {k : ℕ} (Rset : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ) :
    maynardDiagQuadForm1 Rset y =
      ∑ r ∈ Rset, (∏ i : Fin k, ((r i).totient : ℝ)) * (y r) ^ 2 := by rfl

/-- **Exact Multidimensional Selberg Diagonalization for $S_1$**. -/
theorem selbergQuadForm1_eq_diag {k : ℕ} {S Rset : Finset (Fin k → ℕ)}
    (lam : (Fin k → ℕ) → ℝ) (hpos : ∀ v ∈ S, ∀ i, v i ≠ 0)
    (hdiv : ∀ v ∈ S, ∀ r : Fin k → ℕ, (∀ i, r i ∣ v i) → r ∈ Rset) :
    selbergQuadForm1 S lam = maynardDiagQuadForm1 Rset (maynardY1 S lam) :=
  selbergQuadForm_eq_diag_aux lam (fun n ↦ (n : ℝ)) (fun r ↦ (r.totient : ℝ)) hpos hdiv
    fun v₁ hv₁ v₂ hv₂ i ↦ inv_lcm_eq_sum_totient (hpos v₁ hv₁ i) (hpos v₂ hv₂ i)

/-- Positive semidefiniteness of `selbergQuadForm1`. -/
theorem selbergQuadForm1_nonneg {k : ℕ} {S : Finset (Fin k → ℕ)} (lam : (Fin k → ℕ) → ℝ)
    (hpos : ∀ v ∈ S, ∀ i, v i ≠ 0) : 0 ≤ selbergQuadForm1 S lam := by
  let Rset : Finset (Fin k → ℕ) := S.biUnion fun v ↦ Fintype.piFinset fun i ↦ (v i).divisors
  rw [selbergQuadForm1_eq_diag (Rset := Rset) lam hpos fun v hv r hr ↦
    Finset.mem_biUnion.mpr ⟨v, hv, Fintype.mem_piFinset.mpr fun i ↦
      Nat.mem_divisors.mpr ⟨hr i, hpos v hv i⟩⟩, maynardDiagQuadForm1_def]
  exact Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (sq_nonneg _)

/-- Multidimensional Selberg quadratic form for $S_2$. -/
noncomputable def selbergQuadForm2 {k : ℕ} (S : Finset (Fin k → ℕ))
    (lam : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ v₁ ∈ S, ∑ v₂ ∈ S, lam v₁ * lam v₂ / ∏ i : Fin k, ((Nat.lcm (v₁ i) (v₂ i)).totient : ℝ)

theorem selbergQuadForm2_def {k : ℕ} (S : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ) :
    selbergQuadForm2 S lam = ∑ v₁ ∈ S, ∑ v₂ ∈ S,
      lam v₁ * lam v₂ / ∏ i : Fin k, ((Nat.lcm (v₁ i) (v₂ i)).totient : ℝ) := by rfl

/-- Prime-weighted Selberg linear form $y_2(r) = \sum_{v \in S,\, r \mid v} \lambda_v /
\prod_i \varphi(v_i)$. -/
noncomputable def maynardY2 {k : ℕ} (S : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ)
    (r : Fin k → ℕ) : ℝ :=
  ∑ v ∈ S, if ∀ i, r i ∣ v i then lam v / ∏ i : Fin k, ((v i).totient : ℝ) else 0

theorem maynardY2_def {k : ℕ} (S : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ) (r : Fin k → ℕ) :
    maynardY2 S lam r =
      ∑ v ∈ S, if ∀ i, r i ∣ v i then lam v / ∏ i : Fin k, ((v i).totient : ℝ) else 0 := by rfl

/-- Diagonalized $S_2$ Selberg quadratic form $\sum_{r \in R} (\prod_i \varphi_2(r_i)) y(r)^2$. -/
noncomputable def maynardDiagQuadForm2 {k : ℕ} (Rset : Finset (Fin k → ℕ))
    (y : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ r ∈ Rset, (∏ i : Fin k, (selbergShiftTotient (r i) : ℝ)) * (y r) ^ 2

theorem maynardDiagQuadForm2_def {k : ℕ} (Rset : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ) :
    maynardDiagQuadForm2 Rset y =
      ∑ r ∈ Rset, (∏ i : Fin k, (selbergShiftTotient (r i) : ℝ)) * (y r) ^ 2 := by rfl

/-- **Exact Multidimensional Selberg Diagonalization for $S_2$**. -/
theorem selbergQuadForm2_eq_diag {k : ℕ} {S Rset : Finset (Fin k → ℕ)}
    (lam : (Fin k → ℕ) → ℝ)
    (hodd : ∀ v ∈ S, ∀ i, Squarefree (v i) ∧ (v i).Coprime 2)
    (hdiv : ∀ v ∈ S, ∀ r : Fin k → ℕ, (∀ i, r i ∣ v i) → r ∈ Rset) :
    selbergQuadForm2 S lam = maynardDiagQuadForm2 Rset (maynardY2 S lam) :=
  selbergQuadForm_eq_diag_aux lam (fun n ↦ (n.totient : ℝ)) (fun r ↦ (selbergShiftTotient r : ℝ))
    (fun v hv i ↦ (hodd v hv i).1.ne_zero) hdiv fun v₁ hv₁ v₂ hv₂ i ↦
      inv_totient_lcm_eq_sum_shiftTotient (hodd v₁ hv₁ i).1 (hodd v₁ hv₁ i).2
        (hodd v₂ hv₂ i).1.ne_zero

/-- Positive semidefiniteness of `selbergQuadForm2` on odd squarefree divisor supports. -/
theorem selbergQuadForm2_nonneg {k : ℕ} {S : Finset (Fin k → ℕ)} (lam : (Fin k → ℕ) → ℝ)
    (hodd : ∀ v ∈ S, ∀ i, Squarefree (v i) ∧ (v i).Coprime 2) :
    0 ≤ selbergQuadForm2 S lam := by
  let Rset : Finset (Fin k → ℕ) := S.biUnion fun v ↦ Fintype.piFinset fun i ↦ (v i).divisors
  rw [selbergQuadForm2_eq_diag (Rset := Rset) lam hodd fun v hv r hr ↦
    Finset.mem_biUnion.mpr ⟨v, hv, Fintype.mem_piFinset.mpr fun i ↦
      Nat.mem_divisors.mpr ⟨hr i, (hodd v hv i).1.ne_zero⟩⟩, maynardDiagQuadForm2_def]
  exact Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (sq_nonneg _)

/-! ## Pairwise-Coprime Divisor-Lattice Evaluations and Mertens Amplification -/

private lemma pi_quadForm_eq_prod {k : ℕ} (U : Fin k → Finset ℕ) (K : Fin k → ℕ → ℕ → ℝ) :
    ∑ v₁ ∈ Fintype.piFinset U, ∑ v₂ ∈ Fintype.piFinset U, ∏ i : Fin k, K i (v₁ i) (v₂ i) =
      ∏ i : Fin k, ∑ a ∈ U i, ∑ b ∈ U i, K i a b := by
  have hrhs : (∏ i : Fin k, ∑ a ∈ U i, ∑ b ∈ U i, K i a b) =
      ∏ i : Fin k, ∑ q ∈ U i ×ˢ U i, K i q.1 q.2 :=
    Finset.prod_congr rfl fun i _ ↦ (Finset.sum_product (s := U i) (t := U i)
      (f := fun q : ℕ × ℕ ↦ K i q.1 q.2)).symm
  rw [hrhs, Finset.prod_univ_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun q _ i ↦ (q.1 i, q.2 i))
    (fun q hq ↦ let ⟨h1, h2⟩ := Finset.mem_product.mp hq
      Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp h1 i, Fintype.mem_piFinset.mp h2 i⟩)
    (fun _ _ _ _ heq ↦ by
      ext i
      · exact congrArg Prod.fst (congrFun heq i)
      · exact congrArg Prod.snd (congrFun heq i))
    (fun r hr ↦ ⟨(fun i ↦ (r i).1, fun i ↦ (r i).2), Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr fun i ↦ (Finset.mem_product.mp (Fintype.mem_piFinset.mp hr i)).1,
       Fintype.mem_piFinset.mpr fun i ↦ (Finset.mem_product.mp (Fintype.mem_piFinset.mp hr i)).2⟩,
      by ext i <;> rfl⟩) (fun _ _ ↦ rfl)

private lemma lcm_mul_of_coprime {c d a₁ b₁ a₂ b₂ : ℕ} (hcd : c.Coprime d)
    (ha₁ : a₁ ∣ c) (hb₁ : b₁ ∣ c) (ha₂ : a₂ ∣ d) (hb₂ : b₂ ∣ d) :
    Nat.lcm (a₁ * a₂) (b₁ * b₂) = Nat.lcm a₁ b₁ * Nat.lcm a₂ b₂ := by
  have hl1 : Nat.lcm a₁ b₁ ∣ c := Nat.lcm_dvd ha₁ hb₁
  have hl2 : Nat.lcm a₂ b₂ ∣ d := Nat.lcm_dvd ha₂ hb₂
  have hcop : (Nat.lcm a₁ b₁).Coprime (Nat.lcm a₂ b₂) :=
    (hcd.coprime_dvd_left hl1).coprime_dvd_right hl2
  refine Nat.dvd_antisymm
    (Nat.lcm_dvd (mul_dvd_mul (Nat.dvd_lcm_left a₁ b₁) (Nat.dvd_lcm_left a₂ b₂))
      (mul_dvd_mul (Nat.dvd_lcm_right a₁ b₁) (Nat.dvd_lcm_right a₂ b₂)))
    (hcop.mul_dvd_of_dvd_of_dvd
      (Nat.lcm_dvd (dvd_trans (dvd_mul_right a₁ a₂) (Nat.dvd_lcm_left _ _))
        (dvd_trans (dvd_mul_right b₁ b₂) (Nat.dvd_lcm_right _ _)))
      (Nat.lcm_dvd (dvd_trans (dvd_mul_left a₂ a₁) (Nat.dvd_lcm_left _ _))
        (dvd_trans (dvd_mul_left b₂ b₁) (Nat.dvd_lcm_right _ _))))

private lemma sum_divisors_quad_eq_mult {K : ℕ → ℕ → ℝ} {f : ℕ → ℝ} {Pcond : ℕ → Prop}
    (h1 : K 1 1 = 1) (hf1 : f 1 = 1)
    (hfmul : ∀ {p m' : ℕ}, p.Prime → p.Coprime m' → f (p * m') = f p * f m')
    (hmul : ∀ {p m' a b : ℕ}, p.Prime → p.Coprime m' → a ∣ m' → b ∣ m' →
      K (p * a) b = K p 1 * K a b ∧ K a (p * b) = K 1 p * K a b ∧
        K (p * a) (p * b) = K p p * K a b)
    (hfp : ∀ {p : ℕ}, p.Prime → Pcond p → K 1 1 + K 1 p + K p 1 + K p p = f p)
    {m : ℕ} (hm : Squarefree m) (hP : ∀ p ∈ m.primeFactors, Pcond p) :
    ∑ a ∈ m.divisors, ∑ b ∈ m.divisors, K a b = f m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simpa [h1] using hf1.symm
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
    set p : ℕ := m.minFac; have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m := Nat.minFac_dvd m
    set m' : ℕ := m / p; have hm_eq : m = p * m' := (Nat.mul_div_cancel' hpm).symm
    have hcop : p.Coprime m' := hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      hp.not_isUnit (hm p (hm_eq ▸ mul_dvd_mul_left p hdvd))
    have hm'_sq : Squarefree m' := hm.squarefree_of_dvd (hm_eq ▸ dvd_mul_left m' p)
    have hdiv : m.divisors = m'.divisors ∪ m'.divisors.image (p * ·) := by
      ext r; simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, hm.ne_zero,
        hm'_sq.ne_zero, and_true, ne_eq, not_false_eq_true]
      exact ⟨fun hrm ↦ if hpr : p ∣ r then Or.inr (let ⟨s, hs⟩ := hpr; ⟨s,
        (Nat.mul_dvd_mul_iff_left hp.pos).mp (hm_eq ▸ hs ▸ hrm), hs.symm⟩)
        else Or.inl ((hp.coprime_iff_not_dvd.mpr hpr).symm.dvd_of_dvd_mul_left (hm_eq ▸ hrm)),
        fun h ↦ h.elim (fun hrm' ↦ hm_eq ▸ dvd_mul_of_dvd_right hrm' p)
          (fun ⟨s, hsm', hs⟩ ↦ hs ▸ hm_eq ▸ mul_dvd_mul_left p hsm')⟩
    have hdisj : Disjoint m'.divisors (m'.divisors.image (p * ·)) :=
      Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
        rcases Finset.mem_image.mp hr2 with ⟨s, _, rfl⟩
        exact (hp.coprime_iff_not_dvd.mp hcop)
          (dvd_trans (dvd_mul_right p s) (Nat.dvd_of_mem_divisors hr1))
    have hinj : Function.Injective (p * ·) := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h
    have hsplit : ∀ g : ℕ → ℝ,
        ∑ r ∈ m.divisors, g r = ∑ r ∈ m'.divisors, (g r + g (p * r)) := fun g ↦ by
      rw [hdiv, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
        Finset.sum_add_distrib]
    have hPm' : ∀ q ∈ m'.primeFactors, Pcond q := fun q hq ↦
      hP q (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hq).1,
        dvd_trans (Nat.mem_primeFactors.mp hq).2.1 (hm_eq ▸ dvd_mul_left m' p), hm.ne_zero⟩)
    have hPp : Pcond p := hP p (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne_zero⟩)
    rw [hsplit]
    simp_rw [hsplit]
    have hfac : ∑ a ∈ m'.divisors, ((∑ b ∈ m'.divisors, (K a b + K a (p * b))) +
          ∑ b ∈ m'.divisors, (K (p * a) b + K (p * a) (p * b))) =
        (K 1 1 + K 1 p + K p 1 + K p p) *
          ∑ a ∈ m'.divisors, ∑ b ∈ m'.divisors, K a b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      obtain ⟨hpa, hpb, hpab⟩ :=
        hmul hp hcop (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
      rw [hpa, hpb, hpab, h1]; ring
    rw [hfac, hfp hp hPp, ih m' (Nat.div_lt_self hm_pos hp.one_lt) hm'_sq hPm', hm_eq,
      hfmul hp hcop]

private lemma sum_divisors_quad1 {m : ℕ} (hm : Squarefree m) :
    ∑ a ∈ m.divisors, ∑ b ∈ m.divisors,
      (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) /
        (Nat.lcm a b : ℝ) = (m.totient : ℝ) / (m : ℝ) := by
  refine sum_divisors_quad_eq_mult
    (K := fun a b ↦ (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) /
      (Nat.lcm a b : ℝ))
    (f := fun n ↦ (n.totient : ℝ) / (n : ℝ)) (Pcond := fun _ ↦ True)
    (by simp) (by simp)
    (fun {p m'} _ hcop ↦ by
      rw [Nat.totient_mul hcop]; push_cast; rw [mul_div_mul_comm])
    (fun {p m' a b} hp hcop ha hb ↦ ?_)
    (fun {p} hp _ ↦ ?_) hm (fun _ _ ↦ trivial)
  · have hpa : p.Coprime a := hcop.coprime_dvd_right ha
    have hpb : p.Coprime b := hcop.coprime_dvd_right hb
    have h1 : Nat.lcm (p * a) b = p * Nat.lcm a b := by
      simpa using lcm_mul_of_coprime hcop (dvd_refl p) (one_dvd p) ha hb
    have h2 : Nat.lcm a (p * b) = p * Nat.lcm a b := by
      simpa using lcm_mul_of_coprime hcop (one_dvd p) (dvd_refl p) ha hb
    have h3 : Nat.lcm (p * a) (p * b) = p * Nat.lcm a b := by
      simpa using lcm_mul_of_coprime hcop (dvd_refl p) (dvd_refl p) ha hb
    refine ⟨?_, ?_, ?_⟩
    · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hpa, h1]
      simp only [ArithmeticFunction.moebius_apply_one, Nat.lcm_one_right, Int.cast_mul,
        Int.cast_one, Nat.cast_mul, mul_one]; ring
    · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hpb, h2]
      simp only [ArithmeticFunction.moebius_apply_one, Nat.lcm_one_left, Int.cast_mul, Int.cast_one,
        Nat.cast_mul, one_mul]; ring
    · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hpa,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hpb, h3]
      simp only [Nat.lcm_self, Int.cast_mul, Nat.cast_mul]; ring
  · simp only [Nat.lcm_one_left, Nat.lcm_one_right, Nat.lcm_self,
      ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
      Nat.totient_prime hp, Int.cast_one, Int.cast_neg, Nat.cast_one]
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    field_simp [Nat.cast_ne_zero.mpr hp.ne_zero]; ring

private lemma sum_divisors_quad2 {m : ℕ} (hm : Squarefree m) (h2 : m.Coprime 2) :
    ∑ a ∈ m.divisors, ∑ b ∈ m.divisors,
      (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) /
        ((Nat.lcm a b).totient : ℝ) = (selbergShiftTotient m : ℝ) / (m.totient : ℝ) := by
  refine sum_divisors_quad_eq_mult
    (K := fun a b ↦ (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) /
      ((Nat.lcm a b).totient : ℝ))
    (f := fun n ↦ (selbergShiftTotient n : ℝ) / (n.totient : ℝ)) (Pcond := fun p ↦ 2 < p)
    (by simp) (by simp)
    (fun {p m'} _ hcop ↦ by
      rw [selbergShiftTotient_mul_of_coprime hcop, Nat.totient_mul hcop]
      push_cast; rw [mul_div_mul_comm])
    (fun {p m' a b} hp hcop ha hb ↦ ?_)
    (fun {p} hp hp2 ↦ ?_) hm (fun p hp ↦ ?_)
  · have hpa : p.Coprime a := hcop.coprime_dvd_right ha
    have hpb : p.Coprime b := hcop.coprime_dvd_right hb
    have hpl : p.Coprime (Nat.lcm a b) := hcop.coprime_dvd_right (Nat.lcm_dvd ha hb)
    have h1 : Nat.lcm (p * a) b = p * Nat.lcm a b := by
      simpa using lcm_mul_of_coprime hcop (dvd_refl p) (one_dvd p) ha hb
    have h2' : Nat.lcm a (p * b) = p * Nat.lcm a b := by
      simpa using lcm_mul_of_coprime hcop (one_dvd p) (dvd_refl p) ha hb
    have h3 : Nat.lcm (p * a) (p * b) = p * Nat.lcm a b := by
      simpa using lcm_mul_of_coprime hcop (dvd_refl p) (dvd_refl p) ha hb
    refine ⟨?_, ?_, ?_⟩
    · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hpa, h1,
        Nat.totient_mul hpl]
      simp only [ArithmeticFunction.moebius_apply_one, Nat.lcm_one_right, Int.cast_mul,
        Int.cast_one,
        Nat.cast_mul, mul_one]; ring
    · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hpb, h2',
        Nat.totient_mul hpl]
      simp only [ArithmeticFunction.moebius_apply_one, Nat.lcm_one_left, Int.cast_mul, Int.cast_one,
        Nat.cast_mul, one_mul]; ring
    · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hpa,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hpb, h3,
        Nat.totient_mul hpl]
      simp only [Nat.lcm_self, Int.cast_mul, Nat.cast_mul]; ring
  · simp only [Nat.lcm_one_left, Nat.lcm_one_right, Nat.lcm_self, Nat.totient_one,
      Nat.totient_prime hp, selbergShiftTotient_prime hp, ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime hp, Int.cast_one, Int.cast_neg, Nat.cast_one]
    rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_sub hp.one_lt.le]; push_cast
    have hpR2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  · obtain ⟨hp_prime, hpm, _⟩ := Nat.mem_primeFactors.mp hp
    have hp2_le := hp_prime.two_le
    have hne2 : p ≠ 2 := fun hpeq ↦ by
      have := Nat.dvd_gcd (hpeq ▸ hpm) (dvd_refl 2); rw [h2.gcd_eq_one] at this; omega
    omega

/-- Exact evaluation of `selbergQuadForm1` on the product divisor lattice $\prod_i \{d \mid D_i\}$
with Möbius weights $\lambda_v = \prod_i \mu(v_i)$ for squarefree moduli $D_i$. -/
theorem selbergQuadForm1_divisors_pi {k : ℕ} (D : Fin k → ℕ) (hsq : ∀ i, Squarefree (D i)) :
    selbergQuadForm1 (Fintype.piFinset fun i ↦ (D i).divisors)
      (fun v ↦ ∏ i, (ArithmeticFunction.moebius (v i) : ℝ)) =
      ∏ i : Fin k, ((D i).totient : ℝ) / (D i : ℝ) := by
  rw [selbergQuadForm1_def]; simp_rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  rw [pi_quadForm_eq_prod (fun i ↦ (D i).divisors) (fun _ a b ↦
    (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) / (Nat.lcm a b : ℝ))]
  exact Finset.prod_congr rfl fun i _ ↦ sum_divisors_quad1 (hsq i)

/-- Exact evaluation of `selbergQuadForm2` on the $j$-th slice $\{v \in \prod_i \{d \mid D_i\} \mid
v_j = 1\}$ with Möbius weights for odd squarefree moduli $D_i$. -/
theorem selbergQuadForm2_divisors_slice {d : ℕ} (D : Fin (d + 1) → ℕ)
    (hodd : ∀ i, Squarefree (D i) ∧ (D i).Coprime 2) (j : Fin (d + 1)) :
    selbergQuadForm2 ((Fintype.piFinset fun i ↦ (D i).divisors).filter fun v ↦ v j = 1)
      (fun v ↦ ∏ i, (ArithmeticFunction.moebius (v i) : ℝ)) =
      ∏ i ∈ Finset.univ.erase j, (selbergShiftTotient (D i) : ℝ) / ((D i).totient : ℝ) := by
  have hfilter : ((Fintype.piFinset fun i ↦ (D i).divisors).filter fun v ↦ v j = 1) =
      Fintype.piFinset fun i ↦ if i = j then {1} else (D i).divisors := by
    ext v; simp only [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun ⟨hv, hvj⟩ i ↦ ?_, fun hv ↦ ⟨fun i ↦ ?_, ?_⟩⟩
    · split_ifs with hij
      · subst hij; simp [hvj]
      · exact hv i
    · have hvi := hv i; split_ifs at hvi with hij
      · subst hij; rw [Finset.mem_singleton.mp hvi]
        exact Nat.mem_divisors.mpr ⟨one_dvd _, (hodd i).1.ne_zero⟩
      · exact hvi
    · simpa using hv j
  rw [hfilter, selbergQuadForm2_def]; simp_rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  rw [pi_quadForm_eq_prod (fun i ↦ if i = j then {1} else (D i).divisors) (fun _ a b ↦
    (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) /
      ((Nat.lcm a b).totient : ℝ))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hj_one : (∑ a ∈ (if j = j then ({1} : Finset ℕ) else (D j).divisors),
      ∑ b ∈ (if j = j then ({1} : Finset ℕ) else (D j).divisors),
        (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) /
          ((Nat.lcm a b).totient : ℝ)) = 1 := by simp
  rw [hj_one, one_mul]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  simp only [Finset.ne_of_mem_erase hi, ite_false]
  exact sum_divisors_quad2 (hodd i).1 (hodd i).2

private lemma exists_primeBlock_sum_inv_gt {B : ℕ} (hB : 3 ≤ B) (L : ℝ) :
    ∃ B' : ℕ, B < B' ∧
      L < ∑ p ∈ Nat.primesLE B' \ Nat.primesLE B, (1 : ℝ) / (p : ℝ) := by
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 2 ≤ B)
  have hB3 : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hB_exp : Real.exp 1 < (B : ℝ) :=
    lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)) hB3
  have hlogB_gt : 1 < Real.log (B : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hB_exp
  have hlogB_pos : 0 < Real.log (B : ℝ) := by linarith
  set Y : ℝ := Real.exp (Real.log (Real.log (B : ℝ)) + max L 0 + 31)
  set B' : ℕ := max (B + 1) ⌈Real.exp Y⌉₊
  have hBB' : B < B' := lt_of_lt_of_le (Nat.lt_succ_self B) (le_max_left _ _)
  have hB'_ge_expY : Real.exp Y ≤ (B' : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (B + 1) ⌈Real.exp Y⌉₊)
  have hB'2 : (2 : ℝ) ≤ (B' : ℝ) := le_trans hB2 (by exact_mod_cast hBB'.le)
  have hlogB'_ge : Y ≤ Real.log (B' : ℝ) := by
    rw [← Real.log_exp Y]; exact Real.log_le_log (Real.exp_pos Y) hB'_ge_expY
  have hlogB'_gt : 1 < Real.log (B' : ℝ) :=
    lt_of_lt_of_le hlogB_gt (Real.log_le_log (by linarith) (by exact_mod_cast hBB'.le))
  have hloglogB'_ge : Real.log (Real.log (B : ℝ)) + max L 0 + 31 ≤
      Real.log (Real.log (B' : ℝ)) := by
    rw [← Real.log_exp (Real.log (Real.log (B : ℝ)) + max L 0 + 31)]
    exact Real.log_le_log (Real.exp_pos _) hlogB'_ge
  have hmB := abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hB2)
  have hmB' := abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hB'2)
  have h15B : 15 / Real.log (B : ℝ) ≤ 15 := div_le_self (by norm_num) hlogB_gt.le
  have h15B' : 15 / Real.log (B' : ℝ) ≤ 15 := div_le_self (by norm_num) hlogB'_gt.le
  have hdiff_gt : L < EulerProduct.mertensSecondSum (B' : ℝ) -
      EulerProduct.mertensSecondSum (B : ℝ) := by
    have hL_le : L ≤ max L 0 := le_max_left _ _
    linarith [hmB.2, hmB'.1]
  have hsdiff : ∑ p ∈ Nat.primesLE B' \ Nat.primesLE B, (1 : ℝ) / (p : ℝ) =
      EulerProduct.mertensSecondSum (B' : ℝ) - EulerProduct.mertensSecondSum (B : ℝ) := by
    rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq,
      Nat.floor_natCast, Nat.floor_natCast]
    have hsub : Nat.primesLE B ⊆ Nat.primesLE B' := Nat.primesLE_mono hBB'.le
    linarith [Finset.sum_sdiff (f := fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) hsub]
  exact ⟨B', hBB', hsdiff ▸ hdiff_gt⟩

private noncomputable def nextPrimeBlock (L : ℝ) (B : ℕ) : ℕ :=
  if h : 3 ≤ B then Classical.choose (exists_primeBlock_sum_inv_gt h L) else B + 1

private lemma one_add_sum_le_prod_one_add {α : Type*} (s : Finset α)
    (a : α → ℝ) (ha : ∀ x ∈ s, 0 ≤ a x) :
    1 + ∑ x ∈ s, a x ≤ ∏ x ∈ s, (1 + a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs]
    have hax : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hsum : 0 ≤ ∑ y ∈ s, a y :=
      Finset.sum_nonneg fun y hy ↦ ha y (Finset.mem_insert_of_mem hy)
    have hih := ih fun y hy ↦ ha y (Finset.mem_insert_of_mem hy)
    nlinarith

private lemma one_sub_sum_le_prod_one_sub {α : Type*} (s : Finset α)
    (b : α → ℝ) (hb : ∀ x ∈ s, 0 ≤ b x ∧ b x ≤ 1) :
    1 - ∑ x ∈ s, b x ≤ ∏ x ∈ s, (1 - b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs]
    have hbx := hb x (Finset.mem_insert_self x s)
    have hsum : 0 ≤ ∑ y ∈ s, b y :=
      Finset.sum_nonneg fun y hy ↦ (hb y (Finset.mem_insert_of_mem hy)).1
    have hih := ih fun y hy ↦ hb y (Finset.mem_insert_of_mem hy)
    nlinarith

private lemma prod_primes_properties (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    Squarefree (∏ p ∈ P, p) ∧ (∏ p ∈ P, p).Coprime 2 ∧
      (∏ p ∈ P, p).primeFactors = P ∧
      (∏ p ∈ P, p).totient = ∏ p ∈ P, (p - 1) ∧
      selbergShiftTotient (∏ p ∈ P, p) = ∏ p ∈ P, (p - 2) := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp := hP p (Finset.mem_insert_self p s)
    obtain ⟨hs_sq, hs_2, hs_pf, hs_tot, hs_st⟩ := ih fun q hq ↦ hP q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr fun q hq ↦
      (Nat.coprime_primes hp.1 (hP q (Finset.mem_insert_of_mem hq)).1).mpr fun heq ↦
        hps (heq ▸ hq)
    have hp2 : p.Coprime 2 := (Nat.coprime_primes hp.1 Nat.prime_two).mpr (by omega)
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Finset.prod_insert hps]
    refine ⟨?_, hp2.mul_left hs_2, ?_, ?_, ?_⟩
    · exact (Nat.squarefree_mul hcop).mpr ⟨hp.1.squarefree, hs_sq⟩
    · rw [Nat.primeFactors_mul hp.1.ne_zero hs_sq.ne_zero, hp.1.primeFactors, hs_pf,
        Finset.singleton_union]
    · rw [Nat.totient_mul hcop, Nat.totient_prime hp.1, hs_tot]
    · rw [selbergShiftTotient_mul_of_coprime hcop, selbergShiftTotient_prime hp.1, hs_st]

private lemma euler_prod_gt_100_mem_Icc (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime ∧ 100 < p) :
    (3 / 4 : ℝ) ≤ ∏ p ∈ U, (1 - 1 / ((p : ℝ) - 1) ^ 2) ∧
      ∏ p ∈ U, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ 1 := by
  have hweier : 1 - ∑ p ∈ U, (1 / ((p : ℝ) - 1) ^ 2) ≤
      ∏ p ∈ U, (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
    one_sub_sum_le_prod_one_sub U _ fun p hp ↦ by
      have hpR : (100 : ℝ) < (p : ℝ) := by exact_mod_cast (hU p hp).2
      exact ⟨by positivity, (div_le_one (by nlinarith)).mpr (by nlinarith)⟩
  have hsum_le : ∑ p ∈ U, (1 / ((p : ℝ) - 1) ^ 2) ≤
      4 * ∑ p ∈ U, (if p.Prime ∧ (100 : ℝ) < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨hp_prime, hp100⟩ := hU p hp
    have hpR : (100 : ℝ) < (p : ℝ) := by exact_mod_cast hp100
    simp only [hp_prime, hpR, and_self, ite_true]
    rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith
  have htsum_le : ∑ p ∈ U, (if p.Prime ∧ (100 : ℝ) < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) ≤
      ∑' p : ℕ, (if p.Prime ∧ (100 : ℝ) < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) :=
    (EulerProduct.summable_prime_gt_one_div_sq 100).sum_le_tsum U fun p _ ↦ by
      split_ifs <;> positivity
  have htail := EulerProduct.tsum_prime_gt_one_div_sq_le
    (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 100))
  have hnum : 4 * (4 * Real.log 4 / (100 * Real.log 100)) ≤ 1 / 4 := by
    rw [show 4 * (4 * Real.log 4 / (100 * Real.log 100)) =
      (16 / 100) * (Real.log 4 / Real.log 100) by ring]
    have hle : Real.log 4 / Real.log 100 ≤ 1 :=
      (div_le_one (Real.log_pos (by norm_num))).mpr (Real.log_le_log (by norm_num) (by norm_num))
    linarith
  refine ⟨by linarith, (Finset.prod_le_prod₀ (s := U)
    (f := fun p : ℕ ↦ 1 - 1 / ((p : ℝ) - 1) ^ 2) (g := fun _ ↦ (1 : ℝ))
    (fun p hp ↦ by
      have hpR : (100 : ℝ) < (p : ℝ) := by exact_mod_cast (hU p hp).2
      have h1 : (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 := (div_le_one (by nlinarith)).mpr (by nlinarith)
      linarith)
    (fun p hp ↦ by
      have hpR : (100 : ℝ) < (p : ℝ) := by exact_mod_cast (hU p hp).2
      have h0 : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith)).trans Finset.prod_const_one.le⟩

private lemma primeBlock_divisors_ratio_bounds {d : ℕ} (h : Fin (d + 1) → ℕ)
    (B : ℕ → ℕ) (hB0 : max 100 (Finset.univ.sup h + 2) ≤ B 0) (hB_mono : StrictMono B) :
    let P : Fin (d + 1) → Finset ℕ :=
      fun i ↦ Nat.primesLE (B (i.val + 1)) \ Nat.primesLE (B i.val)
    let D : Fin (d + 1) → ℕ := fun i ↦ ∏ p ∈ P i, p
    let S : Finset (Fin (d + 1) → ℕ) := Fintype.piFinset fun i ↦ (D i).divisors
    let lam : (Fin (d + 1) → ℕ) → ℝ := fun v ↦ ∏ i, (ArithmeticFunction.moebius (v i) : ℝ)
    (∀ i, Squarefree (D i) ∧ (D i).Coprime 2) ∧ Pairwise (fun i j ↦ (D i).Coprime (D j)) ∧
    (∀ i, ∀ p ∈ (D i).primeFactors, 2 < p ∧
      ∀ a b : Fin (d + 1), h a ≠ h b → ¬ p ∣ Int.natAbs ((h a : ℤ) - (h b : ℤ))) ∧
    0 < selbergQuadForm1 S lam ∧
    ∀ j : Fin (d + 1),
      (3 / 4 : ℝ) * (∏ p ∈ P j, (p : ℝ) / ((p : ℝ) - 1)) ≤
        selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam / selbergQuadForm1 S lam ∧
      selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam / selbergQuadForm1 S lam ≤
        ∏ p ∈ P j, (p : ℝ) / ((p : ℝ) - 1) := by
  set B₀ : ℕ := max 100 (Finset.univ.sup h + 2)
  have hB_ge : ∀ n, B₀ ≤ B n := fun n ↦ le_trans hB0 (hB_mono.monotone (Nat.zero_le n))
  let P : Fin (d + 1) → Finset ℕ :=
    fun i ↦ Nat.primesLE (B (i.val + 1)) \ Nat.primesLE (B i.val)
  let D : Fin (d + 1) → ℕ := fun i ↦ ∏ p ∈ P i, p
  have hP_mem : ∀ i, ∀ p ∈ P i, p.Prime ∧ B i.val < p ∧ p ≤ B (i.val + 1) := fun i p hp ↦ by
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
    refine ⟨hp.1.2, ?_, hp.1.1⟩; by_contra hle; exact hp.2 ⟨Nat.le_of_not_lt hle, hp.1.2⟩
  have hP_gt : ∀ i, ∀ p ∈ P i, p.Prime ∧ B₀ < p := fun i p hp ↦
    ⟨(hP_mem i p hp).1, lt_of_le_of_lt (hB_ge i.val) (hP_mem i p hp).2.1⟩
  have hP_prop : ∀ i, Squarefree (D i) ∧ (D i).Coprime 2 ∧ (D i).primeFactors = P i ∧
      (D i).totient = ∏ p ∈ P i, (p - 1) ∧ selbergShiftTotient (D i) = ∏ p ∈ P i, (p - 2) :=
    fun i ↦ prod_primes_properties (P i) fun p hp ↦
      ⟨(hP_gt i p hp).1, lt_of_le_of_lt (le_trans (by decide : 2 ≤ 100) (le_max_left _ _))
        (hP_gt i p hp).2⟩
  have hP_disj : Pairwise fun i j ↦ Disjoint (P i) (P j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun p hpi hpj ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have := (hP_mem i p hpi).2.2; have := (hP_mem j p hpj).2.1
        have : B (i.val + 1) ≤ B j.val := hB_mono.monotone (Nat.succ_le_of_lt hlt); omega
      · have := (hP_mem j p hpj).2.2; have := (hP_mem i p hpi).2.1
        have : B (j.val + 1) ≤ B i.val := hB_mono.monotone (Nat.succ_le_of_lt hgt); omega
  have hD_cop : Pairwise fun i j ↦ (D i).Coprime (D j) := fun i j hij ↦
    Nat.coprime_prod_left_iff.mpr fun p hpi ↦ Nat.coprime_prod_right_iff.mpr fun q hqj ↦
      (Nat.coprime_primes (hP_gt i p hpi).1 (hP_gt j q hqj).1).mpr fun heq ↦
        Finset.disjoint_left.mp (hP_disj hij) hpi (heq ▸ hqj)
  have hD_avoid : ∀ i, ∀ p ∈ (D i).primeFactors, 2 < p ∧
      ∀ a b : Fin (d + 1), h a ≠ h b → ¬ p ∣ Int.natAbs ((h a : ℤ) - (h b : ℤ)) := fun i p hp ↦ by
    rw [(hP_prop i).2.2.1] at hp; have hp_gt := (hP_gt i p hp).2
    refine ⟨lt_of_le_of_lt (le_trans (by decide : 2 ≤ 100) (le_max_left _ _)) hp_gt,
      fun a b hab hdvd ↦ ?_⟩
    have := Finset.le_sup (f := h) (Finset.mem_univ a)
    have := Finset.le_sup (f := h) (Finset.mem_univ b)
    have hpos : 0 < Int.natAbs ((h a : ℤ) - (h b : ℤ)) :=
      Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hab))
    have := Nat.le_of_dvd hpos hdvd
    have : Finset.univ.sup h < p := lt_of_le_of_lt (le_trans (by omega) (le_max_right 100 _)) hp_gt
    omega
  set S : Finset (Fin (d + 1) → ℕ) := Fintype.piFinset fun i ↦ (D i).divisors
  set lam : (Fin (d + 1) → ℕ) → ℝ := fun v ↦ ∏ i, (ArithmeticFunction.moebius (v i) : ℝ)
  have hD_pos : ∀ i, (0 : ℝ) < (D i : ℝ) := fun i ↦
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hP_prop i).1.ne_zero)
  have htot_pos : ∀ i, (0 : ℝ) < ((D i).totient : ℝ) := fun i ↦
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hP_prop i).1.ne_zero))
  have hQ1_eq : selbergQuadForm1 S lam = ∏ i : Fin (d + 1), ((D i).totient : ℝ) / (D i : ℝ) :=
    selbergQuadForm1_divisors_pi D fun i ↦ (hP_prop i).1
  have hQ2_eq : ∀ j : Fin (d + 1), selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam =
      ∏ i ∈ Finset.univ.erase j, (selbergShiftTotient (D i) : ℝ) / ((D i).totient : ℝ) :=
    fun j ↦ selbergQuadForm2_divisors_slice D (fun i ↦ ⟨(hP_prop i).1, (hP_prop i).2.1⟩) j
  have hQ1_pos : 0 < selbergQuadForm1 S lam := by
    rw [hQ1_eq]; exact Finset.prod_pos fun i _ ↦ div_pos (htot_pos i) (hD_pos i)
  refine ⟨fun i ↦ ⟨(hP_prop i).1, (hP_prop i).2.1⟩, hD_cop, hD_avoid, hQ1_pos, fun j ↦ ?_⟩
  have hsplit : selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam / selbergQuadForm1 S lam =
      ((D j : ℝ) / ((D j).totient : ℝ)) * ∏ i ∈ Finset.univ.erase j,
        ((D i : ℝ) * (selbergShiftTotient (D i) : ℝ) / ((D i).totient : ℝ) ^ 2) := by
    rw [hQ1_eq, hQ2_eq j, ← Finset.mul_prod_erase Finset.univ
      (fun i ↦ ((D i).totient : ℝ) / (D i : ℝ)) (Finset.mem_univ j),
      div_mul_eq_div_div_swap, ← Finset.prod_div_distrib, div_div_eq_mul_div,
      mul_comm _ (D j : ℝ), mul_div_right_comm]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ by field_simp [(hD_pos i).ne', (htot_pos i).ne']
  have hfac1_eq : (D j : ℝ) / ((D j).totient : ℝ) = ∏ p ∈ P j, (p : ℝ) / ((p : ℝ) - 1) := by
    rw [show (D j : ℝ) = ∏ p ∈ P j, (p : ℝ) by simp [D],
      (hP_prop j).2.2.2.1, Nat.cast_prod, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [Nat.cast_sub (hP_gt j p hp).1.one_lt.le,
      Nat.cast_one]
  have hfac2_eq : ∏ i ∈ Finset.univ.erase j,
        ((D i : ℝ) * (selbergShiftTotient (D i) : ℝ) / ((D i).totient : ℝ) ^ 2) =
      ∏ p ∈ (Finset.univ.erase j).biUnion P, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    rw [Finset.prod_biUnion fun i _ i' _ hii' ↦ hP_disj hii']
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show (D i : ℝ) = ∏ p ∈ P i, (p : ℝ) by simp [D],
      (hP_prop i).2.2.2.2, (hP_prop i).2.2.2.1, Nat.cast_prod, Nat.cast_prod,
      ← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_gt : 100 < p := lt_of_le_of_lt (le_max_left _ _) (hP_gt i p hp).2
    rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_sub (by omega : 1 ≤ p),
      Nat.cast_ofNat, Nat.cast_one]
    have hpR : (100 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  obtain ⟨hF2_lo, hF2_hi⟩ := euler_prod_gt_100_mem_Icc ((Finset.univ.erase j).biUnion P)
    fun p hp ↦ by
      rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
      exact ⟨(hP_gt i p hpi).1, lt_of_le_of_lt (le_max_left _ _) (hP_gt i p hpi).2⟩
  have hF1_nn : 0 ≤ ∏ p ∈ P j, (p : ℝ) / ((p : ℝ) - 1) :=
    Finset.prod_nonneg fun p hp ↦ by
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP_gt j p hp).1.two_le
      exact div_nonneg (by linarith) (by linarith)
  rw [hsplit, hfac1_eq, hfac2_eq]; exact ⟨by nlinarith, by nlinarith⟩

/-- **Pairwise-Coprime Unbounded Discrete Selberg Ratio Bound**: for any dimension $d + 1$, any
shift tuple $h : \mathrm{Fin}(d + 1) \to \mathbb{N}$, and any threshold $M \in \mathbb{R}$, there
exist pairwise-coprime odd squarefree moduli $D_0, \dots, D_d$ avoiding all nonzero shift
differences $|h_a - h_b|$ whose Möbius-weighted divisor lattice achieves quadratic-form ratio
strictly exceeding $M$ (via Mertens divergence even at fixed $d$). -/
theorem exists_coprime_maynard_quadForm_ratio_gt {d : ℕ} (h : Fin (d + 1) → ℕ) (M : ℝ) :
    ∃ D : Fin (d + 1) → ℕ,
      (∀ i, Squarefree (D i) ∧ (D i).Coprime 2) ∧
      Pairwise (fun i j ↦ (D i).Coprime (D j)) ∧
      (∀ i, ∀ p ∈ (D i).primeFactors, 2 < p ∧
        ∀ a b : Fin (d + 1), h a ≠ h b → ¬ p ∣ Int.natAbs ((h a : ℤ) - (h b : ℤ))) ∧
      let S : Finset (Fin (d + 1) → ℕ) := Fintype.piFinset fun i ↦ (D i).divisors
      let lam : (Fin (d + 1) → ℕ) → ℝ := fun v ↦ ∏ i, (ArithmeticFunction.moebius (v i) : ℝ)
      0 < selbergQuadForm1 S lam ∧
      M < (∑ j : Fin (d + 1), selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam) /
            selbergQuadForm1 S lam := by
  set B₀ : ℕ := max 100 (Finset.univ.sup h + 2)
  set L : ℝ := max 1 (2 * M + 1)
  let B : ℕ → ℕ := fun n ↦ (nextPrimeBlock L)^[n] B₀
  have hB_ge : ∀ n, B₀ ≤ B n := by
    intro n; induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have h3 : 3 ≤ B n := le_trans (le_trans (by decide : 3 ≤ 100) (le_max_left _ _)) ih
      have hstep : B n < B (n + 1) := by
        rw [show B (n + 1) = nextPrimeBlock L (B n) from Function.iterate_succ_apply' ..]
        simp only [nextPrimeBlock, h3, dite_true]
        exact (Classical.choose_spec (exists_primeBlock_sum_inv_gt h3 L)).1
      exact le_trans ih hstep.le
  have hB_step : ∀ n, B n < B (n + 1) ∧
      L < ∑ p ∈ Nat.primesLE (B (n + 1)) \ Nat.primesLE (B n), (1 : ℝ) / (p : ℝ) := fun n ↦ by
    have h3 : 3 ≤ B n := le_trans (le_trans (by decide : 3 ≤ 100) (le_max_left _ _)) (hB_ge n)
    rw [show B (n + 1) = nextPrimeBlock L (B n) from Function.iterate_succ_apply' ..]
    simp only [nextPrimeBlock, h3, dite_true]
    exact Classical.choose_spec (exists_primeBlock_sum_inv_gt h3 L)
  have hB_mono : StrictMono B := strictMono_nat_of_lt_succ fun n ↦ (hB_step n).1
  obtain ⟨hodd, hcop, havoid, hQ1_pos, hratio⟩ :=
    primeBlock_divisors_ratio_bounds h B le_rfl hB_mono
  dsimp only at hodd hcop havoid hQ1_pos hratio
  let D : Fin (d + 1) → ℕ :=
    fun i ↦ ∏ p ∈ Nat.primesLE (B (i.val + 1)) \ Nat.primesLE (B i.val), p
  refine ⟨D, hodd, hcop, havoid, hQ1_pos, ?_⟩
  rw [Finset.sum_div]
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hterm_gt : ∀ j : Fin (d + 1), L / 2 <
      selbergQuadForm2 ((Fintype.piFinset fun i ↦ (D i).divisors).filter fun v ↦ v j = 1)
          (fun v ↦ ∏ i, (ArithmeticFunction.moebius (v i) : ℝ)) /
        selbergQuadForm1 (Fintype.piFinset fun i ↦ (D i).divisors)
          (fun v ↦ ∏ i, (ArithmeticFunction.moebius (v i) : ℝ)) := fun j ↦ by
    have hge : ∏ p ∈ Nat.primesLE (B (j.val + 1)) \ Nat.primesLE (B j.val),
          (1 + (1 : ℝ) / (p : ℝ)) ≤
        ∏ p ∈ Nat.primesLE (B (j.val + 1)) \ Nat.primesLE (B j.val),
          (p : ℝ) / ((p : ℝ) - 1) := by
      refine Finset.prod_le_prod₀ (fun p _ ↦ by positivity) fun p hp ↦ ?_
      have hp' := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.two_le
      rw [one_add_div (by linarith : (p : ℝ) ≠ 0),
        div_le_div_iff₀ (by linarith) (by linarith : 0 < (p : ℝ) - 1)]; nlinarith
    have hsum := one_add_sum_le_prod_one_add
      (Nat.primesLE (B (j.val + 1)) \ Nat.primesLE (B j.val))
      (fun p ↦ (1 : ℝ) / (p : ℝ)) fun p _ ↦ by positivity
    linarith [(hB_step j.val).2, (hratio j).1]
  have hsum_gt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hterm_gt j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_gt
  have hL_ge : 2 * M + 1 ≤ L := le_max_right _ _
  have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
  nlinarith

/-- **Well-Distributed Subset Prime-Cluster Theorem**: on any finite nonnegatively weighted set
$(A, w)$ with injective shift tuple $h$ and support $S$ satisfying $v_j < n + h_j$ whenever
$n + h_j$ is prime, if the congruence and prime-congruence sums approximate the Selberg main
terms at scales $X_1, X_2$ with total weighted errors $E_1, E_2(j)$ and
$\rho (X_1 Q_1 + E_1) < X_2 \sum_j Q_2(S_j) - \sum_j E_2(j)$, then some $n \in A$ with
$w(n) > 0$ has at least $\lfloor \rho \rfloor + 1$ primes among $\{n + h_i\}$. -/
theorem exists_mem_card_primes_ge_of_wellDistributed {A : Finset ℕ} {w : ℕ → ℝ} {k : ℕ}
    {S : Finset (Fin k → ℕ)} {lam : (Fin k → ℕ) → ℝ} {h : Fin k → ℕ}
    {X₁ X₂ ρ E₁ : ℝ} {E₂ : Fin k → ℝ}
    (hw : ∀ n ∈ A, 0 ≤ w n) (hh : Function.Injective h) (hρ : 0 ≤ ρ)
    (hsmall : ∀ n ∈ A, ∀ j : Fin k, (n + h j).Prime → ∀ v ∈ S, v j < n + h j)
    (hE₁ : ∑ v₁ ∈ S, ∑ v₂ ∈ S, |lam v₁ * lam v₂| *
      |congruenceSum A w h (fun i ↦ Nat.lcm (v₁ i) (v₂ i)) -
        X₁ * (∏ i : Fin k, (Nat.lcm (v₁ i) (v₂ i) : ℝ))⁻¹| ≤ E₁)
    (hE₂ : ∀ j : Fin k,
      ∑ v₁ ∈ S.filter (fun v ↦ v j = 1), ∑ v₂ ∈ S.filter (fun v ↦ v j = 1),
        |lam v₁ * lam v₂| *
          |primeCongruenceSum A w h j (fun i ↦ Nat.lcm (v₁ i) (v₂ i)) -
            X₂ * (∏ i : Fin k, ((Nat.lcm (v₁ i) (v₂ i)).totient : ℝ))⁻¹| ≤ E₂ j)
    (hratio : ρ * (X₁ * selbergQuadForm1 S lam + E₁) <
      X₂ * (∑ j : Fin k, selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam) -
        ∑ j : Fin k, E₂ j) :
    ∃ n ∈ A, 0 < w n ∧
      ⌊ρ⌋₊ + 1 ≤ ((Finset.univ.image h).filter (fun shift ↦ (n + shift).Prime)).card := by
  have hS1_le : maynardSieveS1 A w S lam h ≤ X₁ * selbergQuadForm1 S lam + E₁ := by
    have habs := abs_maynardSieveS1_sub_le A w S lam h X₁ (fun u ↦ (∏ i, (u i : ℝ))⁻¹)
    rw [show ∑ v₁ ∈ S, ∑ v₂ ∈ S, lam v₁ * lam v₂ *
        (∏ i : Fin k, (Nat.lcm (v₁ i) (v₂ i) : ℝ))⁻¹ = selbergQuadForm1 S lam by
      rw [selbergQuadForm1_def]; simp_rw [div_eq_mul_inv]] at habs
    linarith [(abs_le.mp (habs.trans hE₁)).2]
  have hS2_ge : X₂ * (∑ j : Fin k, selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam) -
      ∑ j : Fin k, E₂ j ≤ ∑ j : Fin k, maynardSieveS2 A w S lam h j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [maynardSieveS2_eq_filter_eq_one w lam j fun n hn hp v hv ↦ hsmall n hn j hp v hv]
    have habs := abs_maynardSieveS2_sub_le A w (S.filter fun v ↦ v j = 1) lam h j X₂
      (fun u ↦ (∏ i, ((u i).totient : ℝ))⁻¹)
    rw [show ∑ v₁ ∈ S.filter (fun v ↦ v j = 1), ∑ v₂ ∈ S.filter (fun v ↦ v j = 1),
        lam v₁ * lam v₂ * (∏ i : Fin k, ((Nat.lcm (v₁ i) (v₂ i)).totient : ℝ))⁻¹ =
        selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam by
      rw [selbergQuadForm2_def]; simp_rw [div_eq_mul_inv]] at habs
    linarith [(abs_le.mp (habs.trans (hE₂ j))).1]
  have hgt : ρ * maynardSieveS1 A w S lam h < ∑ j : Fin k, maynardSieveS2 A w S lam h j :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hS1_le hρ) (lt_of_lt_of_le hratio hS2_ge)
  exact exists_mem_card_primes_ge_of_maynardSieve_gt hw hh hρ hgt

private lemma exists_primeBlock_prod_mem_Icc {B : ℕ} (hB : 100 ≤ B) {L : ℝ} (hL : 1 < L) :
    ∃ B' : ℕ, B < B' ∧
      L ≤ ∏ p ∈ Nat.primesLE B' \ Nat.primesLE B, (p : ℝ) / ((p : ℝ) - 1) ∧
      ∏ p ∈ Nat.primesLE B' \ Nat.primesLE B, (p : ℝ) / ((p : ℝ) - 1) ≤ (101 / 100) * L := by
  classical
  have hex : ∃ N : ℕ, L ≤ ∏ p ∈ Nat.primesLE N \ Nat.primesLE B, (p : ℝ) / ((p : ℝ) - 1) := by
    obtain ⟨B₁, _, hsum⟩ := exists_primeBlock_sum_inv_gt (by omega : 3 ≤ B) L
    refine ⟨B₁, ?_⟩
    have hge : ∏ p ∈ Nat.primesLE B₁ \ Nat.primesLE B, (1 + (1 : ℝ) / (p : ℝ)) ≤
        ∏ p ∈ Nat.primesLE B₁ \ Nat.primesLE B, (p : ℝ) / ((p : ℝ) - 1) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ by
        have hpR : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2.two_le
        rw [one_add_div (by linarith : (p : ℝ) ≠ 0),
          div_le_div_iff₀ (by linarith) (by linarith : 0 < (p : ℝ) - 1)]; nlinarith
    linarith [one_add_sum_le_prod_one_add (Nat.primesLE B₁ \ Nat.primesLE B)
      (fun p ↦ (1 : ℝ) / (p : ℝ)) fun _ _ ↦ by positivity]
  set N : ℕ := Nat.find hex
  have hN_ge : L ≤ ∏ p ∈ Nat.primesLE N \ Nat.primesLE B, (p : ℝ) / ((p : ℝ) - 1) :=
    Nat.find_spec hex
  have hBN : B < N := by
    by_contra hle
    have hsub : Nat.primesLE N ⊆ Nat.primesLE B := Nat.primesLE_mono (Nat.le_of_not_lt hle)
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.prod_empty] at hN_ge; linarith
  have hN_min : ∏ p ∈ Nat.primesLE (N - 1) \ Nat.primesLE B, (p : ℝ) / ((p : ℝ) - 1) < L :=
    lt_of_not_ge (Nat.find_min hex (Nat.sub_lt (by omega : 0 < N) zero_lt_one))
  have hN_prime : N.Prime := by
    by_contra hnp
    have heq : Nat.primesLE N = Nat.primesLE (N - 1) := by
      ext p; simp only [Nat.mem_primesLE]
      exact ⟨fun ⟨hpN, hpp⟩ ↦ ⟨by have : p ≠ N := fun h ↦ hnp (h ▸ hpp); omega, hpp⟩,
        fun ⟨hpN, hpp⟩ ↦ ⟨by omega, hpp⟩⟩
    rw [heq] at hN_ge; linarith
  have hN_ins : Nat.primesLE N \ Nat.primesLE B =
      insert N (Nat.primesLE (N - 1) \ Nat.primesLE B) := by
    ext p; simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_insert]
    exact ⟨fun ⟨⟨hpN, hpp⟩, hnotB⟩ ↦ if hpeq : p = N then Or.inl hpeq
        else Or.inr ⟨⟨by omega, hpp⟩, hnotB⟩,
      fun h ↦ h.elim (fun h ↦ by subst h; exact ⟨⟨le_rfl, hN_prime⟩, fun h' ↦ by omega⟩)
        fun ⟨⟨hpN, hpp⟩, hnotB⟩ ↦ ⟨⟨by omega, hpp⟩, hnotB⟩⟩
  have hN_not_mem : N ∉ Nat.primesLE (N - 1) \ Nat.primesLE B := by
    simp only [Finset.mem_sdiff, Nat.mem_primesLE]; omega
  refine ⟨N, hBN, hN_ge, ?_⟩
  rw [hN_ins, Finset.prod_insert hN_not_mem]
  have hNR : (101 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 101 ≤ N)
  have hfac_le : (N : ℝ) / ((N : ℝ) - 1) ≤ 101 / 100 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hprod_nn : 0 ≤ ∏ p ∈ Nat.primesLE (N - 1) \ Nat.primesLE B, (p : ℝ) / ((p : ℝ) - 1) :=
    Finset.prod_nonneg fun p hp ↦ by
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2.two_le
      exact div_nonneg (by linarith) (by linarith)
  exact mul_le_mul hfac_le hN_min.le hprod_nn (by norm_num)

private noncomputable def nextWindowedPrimeBlock (L : ℝ) (B : ℕ) : ℕ :=
  if h : 100 ≤ B ∧ 1 < L then Classical.choose (exists_primeBlock_prod_mem_Icc h.1 h.2) else B + 1

/-- **Windowed Admissible Pairwise-Coprime Well-Distributed Prime-Cluster Theorem**: for every
target prime-cluster size $m \in \mathbb{N}$ and density ratio $\theta \in (0, 1/2]$, there exist
a dimension $d + 1 \ge m$, an injective prime-admissible $(d + 1)$-tuple $h$, and pairwise-coprime
odd squarefree moduli $D_0, \dots, D_d$ avoiding all nonzero shift differences $|h_a - h_b|$ such
that every coordinate ratio $Q_2(S_j) / Q_1$ lies in $[1/(2\theta), 1/\theta]$ (consistent with
$S_2^{(j)} \le S_1$) and well-distribution on $S = \prod_i \{v_i \mid D_i\}$ at scales
$X_2 \ge \theta X_1 > 0$ within $1/4$ of the main terms forces a positively weighted $n \in A$
with at least $m$ primes among $\{n + h_i\}$. -/
theorem exists_admissible_coprime_wellDistributed_primes (m : ℕ) {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 2) :
    ∃ (d : ℕ) (h : Fin (d + 1) → ℕ) (D : Fin (d + 1) → ℕ),
      m ≤ d + 1 ∧ Function.Injective h ∧ (Finset.univ.image h).IsPrimeAdmissible ∧
      (∀ i, Squarefree (D i) ∧ (D i).Coprime 2) ∧
      Pairwise (fun i j ↦ (D i).Coprime (D j)) ∧
      (∀ i, ∀ p ∈ (D i).primeFactors, 2 < p ∧
        ∀ a b : Fin (d + 1), h a ≠ h b → ¬ p ∣ Int.natAbs ((h a : ℤ) - (h b : ℤ))) ∧
      let S : Finset (Fin (d + 1) → ℕ) := Fintype.piFinset fun i ↦ (D i).divisors
      let lam : (Fin (d + 1) → ℕ) → ℝ := fun v ↦ ∏ i, (ArithmeticFunction.moebius (v i) : ℝ)
      0 < selbergQuadForm1 S lam ∧
      (∀ j : Fin (d + 1),
        1 / (2 * θ) ≤ selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam / selbergQuadForm1 S lam ∧
        selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam / selbergQuadForm1 S lam ≤ 1 / θ) ∧
      ∀ {A : Finset ℕ} {w : ℕ → ℝ} {X₁ X₂ : ℝ},
        (∀ n ∈ A, 0 ≤ w n) → (∀ n ∈ A, ∀ j : Fin (d + 1), D j < n + h j) →
        0 < X₁ → θ * X₁ ≤ X₂ →
        (∑ v₁ ∈ S, ∑ v₂ ∈ S, |lam v₁ * lam v₂| *
          |congruenceSum A w h (fun i ↦ Nat.lcm (v₁ i) (v₂ i)) -
            X₁ * (∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ))⁻¹|) ≤
          (1 / 4) * X₁ * selbergQuadForm1 S lam →
        (∀ j : Fin (d + 1),
          ∑ v₁ ∈ S.filter (fun v ↦ v j = 1), ∑ v₂ ∈ S.filter (fun v ↦ v j = 1),
            |lam v₁ * lam v₂| *
              |primeCongruenceSum A w h j (fun i ↦ Nat.lcm (v₁ i) (v₂ i)) -
                X₂ * (∏ i : Fin (d + 1), ((Nat.lcm (v₁ i) (v₂ i)).totient : ℝ))⁻¹| ≤
            (1 / 4) * X₂ * selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam) →
        ∃ n ∈ A, 0 < w n ∧
          m ≤ ((Finset.univ.image h).filter (fun shift ↦ (n + shift).Prime)).card := by
  set d : ℕ := 4 * m + 1
  obtain ⟨H, hH_card, hH_adm⟩ := Nat.exists_isPrimeAdmissible_card_eq (d + 1)
  let e : Fin (d + 1) ≃ H := (Fintype.equivFinOfCardEq (by simp [hH_card])).symm
  let h : Fin (d + 1) → ℕ := fun i ↦ (e i).val
  have hh_inj : Function.Injective h := Subtype.val_injective.comp e.injective
  have hh_img : Finset.univ.image h = H := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, h]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  set B₀ : ℕ := max 100 (Finset.univ.sup h + 2)
  set L : ℝ := 2 / (3 * θ)
  have hL_gt : 1 < L := by rw [lt_div_iff₀ (by positivity : 0 < 3 * θ)]; linarith
  let B : ℕ → ℕ := fun n ↦ (nextWindowedPrimeBlock L)^[n] B₀
  have hB_ge : ∀ n, B₀ ≤ B n := by
    intro n; induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have h100 : 100 ≤ B n := le_trans (le_max_left _ _) ih
      have hstep : B n < B (n + 1) := by
        rw [show B (n + 1) = nextWindowedPrimeBlock L (B n) from Function.iterate_succ_apply' ..]
        simp only [nextWindowedPrimeBlock, h100, hL_gt, and_self, dite_true]
        exact (Classical.choose_spec (exists_primeBlock_prod_mem_Icc h100 hL_gt)).1
      exact le_trans ih hstep.le
  have hB_step : ∀ n, B n < B (n + 1) ∧
      L ≤ ∏ p ∈ Nat.primesLE (B (n + 1)) \ Nat.primesLE (B n), (p : ℝ) / ((p : ℝ) - 1) ∧
      ∏ p ∈ Nat.primesLE (B (n + 1)) \ Nat.primesLE (B n), (p : ℝ) / ((p : ℝ) - 1) ≤
        (101 / 100) * L := fun n ↦ by
    have h100 : 100 ≤ B n := le_trans (le_max_left _ _) (hB_ge n)
    rw [show B (n + 1) = nextWindowedPrimeBlock L (B n) from Function.iterate_succ_apply' ..]
    simp only [nextWindowedPrimeBlock, h100, hL_gt, and_self, dite_true]
    exact Classical.choose_spec (exists_primeBlock_prod_mem_Icc h100 hL_gt)
  have hB_mono : StrictMono B := strictMono_nat_of_lt_succ fun n ↦ (hB_step n).1
  obtain ⟨hodd, hcop, havoid, hQ1_pos, hratio_blk⟩ :=
    primeBlock_divisors_ratio_bounds h B le_rfl hB_mono
  let D : Fin (d + 1) → ℕ :=
    fun i ↦ ∏ p ∈ Nat.primesLE (B (i.val + 1)) \ Nat.primesLE (B i.val), p
  set S : Finset (Fin (d + 1) → ℕ) := Fintype.piFinset fun i ↦ (D i).divisors
  set lam : (Fin (d + 1) → ℕ) → ℝ := fun v ↦ ∏ i, (ArithmeticFunction.moebius (v i) : ℝ)
  have hratio_win : ∀ j : Fin (d + 1),
      1 / (2 * θ) ≤ selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam / selbergQuadForm1 S lam ∧
      selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam / selbergQuadForm1 S lam ≤ 1 / θ := fun j ↦ by
    obtain ⟨_, hF1_lo, hF1_hi⟩ := hB_step j.val; obtain ⟨hblk_lo, hblk_hi⟩ := hratio_blk j
    have hlo : (3 / 4 : ℝ) * L = 1 / (2 * θ) := by simp only [L]; field_simp [hθ_pos.ne']; ring
    have hhi : (101 / 100 : ℝ) * L ≤ 1 / θ := by
      simp only [L]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hθ_pos]; linarith
    exact ⟨by linarith, by linarith⟩
  refine ⟨d, h, D, by omega, hh_inj, hh_img ▸ hH_adm, hodd, hcop, havoid, hQ1_pos, hratio_win, ?_⟩
  intro A w X₁ X₂ hw hbig hX₁ hX₂ hE₁ hE₂
  have hsmall : ∀ n ∈ A, ∀ j : Fin (d + 1), (n + h j).Prime → ∀ v ∈ S, v j < n + h j :=
    fun n hn j _ v hv ↦ lt_of_le_of_lt
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (hodd j).1.ne_zero)
        (Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hv j))) (hbig n hn j)
  have hQ2_sum : ((2 * (m : ℝ) + 1) / θ) * selbergQuadForm1 S lam ≤
      ∑ j : Fin (d + 1), selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam := by
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      (le_div_iff₀ hQ1_pos).mp (hratio_win j).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have heq : ((d + 1 : ℕ) : ℝ) * ((1 / (2 * θ)) * selbergQuadForm1 S lam) =
        ((2 * (m : ℝ) + 1) / θ) * selbergQuadForm1 S lam := by
      rw [show ((d + 1 : ℕ) : ℝ) = 4 * (m : ℝ) + 2 by simp only [d]; push_cast; ring]
      field_simp [hθ_pos.ne']; ring
    linarith
  have hRHS_ge : (3 / 4 : ℝ) * (2 * (m : ℝ) + 1) * X₁ * selbergQuadForm1 S lam ≤
      X₂ * (∑ j : Fin (d + 1), selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam) -
        ∑ j : Fin (d + 1), (1 / 4) * X₂ * selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam := by
    rw [← Finset.mul_sum]
    have hstep1 := mul_le_mul (by linarith : (3 / 4 : ℝ) * (θ * X₁) ≤ (3 / 4) * X₂) hQ2_sum
      (by positivity) (by nlinarith)
    have hsimp : (3 / 4 : ℝ) * (θ * X₁) * (((2 * (m : ℝ) + 1) / θ) * selbergQuadForm1 S lam) =
        (3 / 4) * (2 * (m : ℝ) + 1) * X₁ * selbergQuadForm1 S lam := by field_simp [hθ_pos.ne']
    linarith
  have hratio : ((m - 1 : ℕ) : ℝ) * (X₁ * selbergQuadForm1 S lam +
        (1 / 4) * X₁ * selbergQuadForm1 S lam) <
      X₂ * (∑ j : Fin (d + 1), selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam) -
        ∑ j : Fin (d + 1), (1 / 4) * X₂ * selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam := by
    have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have hXQ_pos : 0 < X₁ * selbergQuadForm1 S lam := mul_pos hX₁ hQ1_pos
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨n, hn, hwn, hcard⟩ := exists_mem_card_primes_ge_of_wellDistributed
    hw hh_inj (Nat.cast_nonneg (m - 1)) hsmall hE₁ hE₂ hratio
  rw [Nat.floor_natCast] at hcard; exact ⟨n, hn, hwn, le_trans (by omega) hcard⟩

/-! ## Concrete Pairwise-Coprime Sharpness and Exact CRT Non-Vacuity Witnesses -/

/-- Concrete pairwise-coprime sharpness witness: on $\{1, 3\} \times \{1, 5\}$, the exact discrete
Selberg quadratic-form ratio is $75/32 > 2$. -/
theorem selbergQuadForm_ratio_coprime_three_five :
    let D : Fin 2 → ℕ := ![3, 5]
    let S : Finset (Fin 2 → ℕ) := Fintype.piFinset fun i ↦ (D i).divisors
    let lam : (Fin 2 → ℕ) → ℝ := fun v ↦ ∏ i, (ArithmeticFunction.moebius (v i) : ℝ)
    (∑ j : Fin 2, selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam) /
      selbergQuadForm1 S lam = 75 / 32 := by
  dsimp only
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have hodd : ∀ i : Fin 2, Squarefree ((![3, 5] : Fin 2 → ℕ) i) ∧
      ((![3, 5] : Fin 2 → ℕ) i).Coprime 2 := by
    intro i; fin_cases i
    · exact ⟨h3.squarefree, by decide⟩
    · exact ⟨h5.squarefree, by decide⟩
  rw [selbergQuadForm1_divisors_pi ![3, 5] (fun i ↦ (hodd i).1)]
  simp_rw [selbergQuadForm2_divisors_slice ![3, 5] hodd]
  rw [Fin.sum_univ_two, Fin.prod_univ_two]
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Nat.totient_prime h3, Nat.totient_prime h5, selbergShiftTotient_prime h3,
    selbergShiftTotient_prime h5]
  norm_num

/-- Concrete exact zero-error CRT non-vacuity witness: on $A = \{16, \dots, 30\}$ with admissible
twin-prime shifts $h = (0, 2)$ and pairwise-coprime moduli $D = (3, 5)$, every lcm congruence sum
on $S = \{1, 3\} \times \{1, 5\}$ equals $15 \cdot (\prod_i \mathrm{lcm}(v_{1,i}, v_{2,i}))^{-1}$
with zero remainder (and $n \in \{17, 29\} \subset A$ yield twin primes). -/
theorem congruenceSum_Icc_three_five_exact :
    let D : Fin 2 → ℕ := ![3, 5]
    let S : Finset (Fin 2 → ℕ) := Fintype.piFinset fun i ↦ (D i).divisors
    ∀ v₁ ∈ S, ∀ v₂ ∈ S,
      congruenceSum (Finset.Icc 16 30) (fun _ ↦ 1) ![0, 2] (fun i ↦ Nat.lcm (v₁ i) (v₂ i)) =
        15 * (∏ i : Fin 2, (Nat.lcm (v₁ i) (v₂ i) : ℝ))⁻¹ := by
  dsimp only; intro v₁ hv₁ v₂ hv₂
  have h3 : (3 : ℕ).divisors = {1, 3} := (by decide : Nat.Prime 3).divisors
  have h5 : (5 : ℕ).divisors = {1, 5} := (by decide : Nat.Prime 5).divisors
  have hv₁0 : v₁ 0 = 1 ∨ v₁ 0 = 3 := by
    have := Fintype.mem_piFinset.mp hv₁ 0; simpa [h3] using this
  have hv₂0 : v₂ 0 = 1 ∨ v₂ 0 = 3 := by
    have := Fintype.mem_piFinset.mp hv₂ 0; simpa [h3] using this
  have hv₁1 : v₁ 1 = 1 ∨ v₁ 1 = 5 := by
    have := Fintype.mem_piFinset.mp hv₁ 1; simpa [h5] using this
  have hv₂1 : v₂ 1 = 1 ∨ v₂ 1 = 5 := by
    have := Fintype.mem_piFinset.mp hv₂ 1; simpa [h5] using this
  have hm0 : Nat.lcm (v₁ 0) (v₂ 0) = 1 ∨ Nat.lcm (v₁ 0) (v₂ 0) = 3 := by
    rcases hv₁0 with h1 | h1 <;> rcases hv₂0 with h2 | h2 <;> simp [h1, h2]
  have hm1 : Nat.lcm (v₁ 1) (v₂ 1) = 1 ∨ Nat.lcm (v₁ 1) (v₂ 1) = 5 := by
    rcases hv₁1 with h1 | h1 <;> rcases hv₂1 with h2 | h2 <;> simp [h1, h2]
  rw [congruenceSum_def, Fin.prod_univ_two, Finset.sum_boole]
  have hfilt : ((Finset.Icc 16 30).filter fun n ↦
        ∀ i : Fin 2, Nat.lcm (v₁ i) (v₂ i) ∣ n + (![0, 2] : Fin 2 → ℕ) i) =
      (Finset.Icc 16 30).filter fun n ↦
        Nat.lcm (v₁ 0) (v₂ 0) ∣ n ∧ Nat.lcm (v₁ 1) (v₂ 1) ∣ n + 2 := by
    ext n; simp [Fin.forall_fin_two]
  rw [hfilt]
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 <;> rw [h0, h1]
  · have hc : ((Finset.Icc 16 30).filter fun n ↦ 1 ∣ n ∧ 1 ∣ n + 2).card = 15 := by decide
    rw [hc]; norm_num
  · have hc : ((Finset.Icc 16 30).filter fun n ↦ 1 ∣ n ∧ 5 ∣ n + 2).card = 3 := by decide
    rw [hc]; norm_num
  · have hc : ((Finset.Icc 16 30).filter fun n ↦ 3 ∣ n ∧ 1 ∣ n + 2).card = 5 := by decide
    rw [hc]; norm_num
  · have hc : ((Finset.Icc 16 30).filter fun n ↦ 3 ∣ n ∧ 5 ∣ n + 2).card = 1 := by decide
    rw [hc]; norm_num

/-- Concrete discrete sieve non-vacuity witness: on $A = \{3\}$ with admissible twin-prime shifts
$h = (0, 2)$ and unit weight, the Maynard positivity criterion fires with $\rho = 1$. -/
theorem maynardSieve_witness_zero_two :
    let S : Finset (Fin 2 → ℕ) := {fun _ ↦ 1}
    maynardSieveS1 {3} (fun _ ↦ 1) S (fun _ ↦ 1) ![0, 2] = 1 ∧
      (∑ j : Fin 2, maynardSieveS2 {3} (fun _ ↦ 1) S (fun _ ↦ 1) ![0, 2] j) = 2 := by
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  constructor
  · rw [maynardSieveS1_def, Finset.sum_singleton, one_mul, maynardSieveWeight_def,
      Finset.sum_singleton]; simp
  · simp only [maynardSieveS2_def, Finset.sum_singleton, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h3, h5, ite_true,
      one_mul, maynardSieveWeight_def, Finset.sum_singleton, Fin.forall_fin_two, one_dvd,
      and_self, one_pow]; norm_num

/-- Unconditional joint-hypothesis non-vacuity witness for
`exists_mem_card_primes_ge_of_wellDistributed`: on $A = \{n \in \{16, \dots, 45\} \mid 2 \nmid n\}$
with $w \equiv 1$, $h = (0, 2)$, $D = (3, 5)$, $X_1 = 15$, $X_2 = 8$, $\rho = 1$, $E_1 = E_2 = 0$,
every congruence and prime-congruence sum matches its Selberg main term with zero error and
$8 < 10$, producing a twin-prime pair in $A$. -/
theorem wellDistributed_primeCluster_witness_three_five :
    let A : Finset ℕ := (Finset.Icc 16 45).filter Odd
    let w : ℕ → ℝ := fun _ ↦ 1
    let h : Fin 2 → ℕ := ![0, 2]
    let D : Fin 2 → ℕ := ![3, 5]
    let S : Finset (Fin 2 → ℕ) := Fintype.piFinset fun i ↦ (D i).divisors
    let lam : (Fin 2 → ℕ) → ℝ := fun v ↦ ∏ i, (ArithmeticFunction.moebius (v i) : ℝ)
    (∀ n ∈ A, 0 ≤ w n) ∧ Function.Injective h ∧ (0 : ℝ) ≤ 1 ∧
      (∀ n ∈ A, ∀ j : Fin 2, (n + h j).Prime → ∀ v ∈ S, v j < n + h j) ∧
      (∑ v₁ ∈ S, ∑ v₂ ∈ S, |lam v₁ * lam v₂| *
        |congruenceSum A w h (fun i ↦ Nat.lcm (v₁ i) (v₂ i)) -
          15 * (∏ i : Fin 2, (Nat.lcm (v₁ i) (v₂ i) : ℝ))⁻¹| ≤ 0) ∧
      (∀ j : Fin 2,
        ∑ v₁ ∈ S.filter (fun v ↦ v j = 1), ∑ v₂ ∈ S.filter (fun v ↦ v j = 1),
          |lam v₁ * lam v₂| *
            |primeCongruenceSum A w h j (fun i ↦ Nat.lcm (v₁ i) (v₂ i)) -
              8 * (∏ i : Fin 2, ((Nat.lcm (v₁ i) (v₂ i)).totient : ℝ))⁻¹| ≤ 0) ∧
      (1 : ℝ) * (15 * selbergQuadForm1 S lam + 0) <
        8 * (∑ j : Fin 2, selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam) -
          ∑ _j : Fin 2, (0 : ℝ) ∧
      ∃ n ∈ A, 0 < w n ∧
        2 ≤ ((Finset.univ.image h).filter fun shift ↦ (n + shift).Prime).card := by
  dsimp only
  set A : Finset ℕ := (Finset.Icc 16 45).filter Odd
  set w : ℕ → ℝ := fun _ ↦ 1
  set h : Fin 2 → ℕ := ![0, 2]
  set D : Fin 2 → ℕ := ![3, 5]
  set S : Finset (Fin 2 → ℕ) := Fintype.piFinset fun i ↦ (D i).divisors
  set lam : (Fin 2 → ℕ) → ℝ := fun v ↦ ∏ i, (ArithmeticFunction.moebius (v i) : ℝ)
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have hS0 : ∀ v ∈ S, v 0 = 1 ∨ v 0 = 3 := fun v hv ↦ by
    have := Fintype.mem_piFinset.mp hv 0; simpa [D, h3.divisors] using this
  have hS1 : ∀ v ∈ S, v 1 = 1 ∨ v 1 = 5 := fun v hv ↦ by
    have := Fintype.mem_piFinset.mp hv 1; simpa [D, h5.divisors] using this
  have hw : ∀ n ∈ A, 0 ≤ w n := fun _ _ ↦ zero_le_one
  have hh : Function.Injective h := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [h]
  have hsmall : ∀ n ∈ A, ∀ j : Fin 2, (n + h j).Prime → ∀ v ∈ S, v j < n + h j := by
    intro n hn j _ v hv
    have hn16 : 16 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    fin_cases j
    · rcases hS0 v hv with h0 | h0 <;> simp [h, h0] <;> omega
    · rcases hS1 v hv with h1 | h1 <;> simp [h, h1]; omega
  have hE₁ : ∑ v₁ ∈ S, ∑ v₂ ∈ S, |lam v₁ * lam v₂| *
      |congruenceSum A w h (fun i ↦ Nat.lcm (v₁ i) (v₂ i)) -
        15 * (∏ i : Fin 2, (Nat.lcm (v₁ i) (v₂ i) : ℝ))⁻¹| ≤ 0 := by
    refine le_of_eq (Finset.sum_eq_zero fun v₁ hv₁ ↦ Finset.sum_eq_zero fun v₂ hv₂ ↦ ?_)
    have hm0 : Nat.lcm (v₁ 0) (v₂ 0) = 1 ∨ Nat.lcm (v₁ 0) (v₂ 0) = 3 := by
      rcases hS0 v₁ hv₁ with h1 | h1 <;> rcases hS0 v₂ hv₂ with h2 | h2 <;> simp [h1, h2]
    have hm1 : Nat.lcm (v₁ 1) (v₂ 1) = 1 ∨ Nat.lcm (v₁ 1) (v₂ 1) = 5 := by
      rcases hS1 v₁ hv₁ with h1 | h1 <;> rcases hS1 v₂ hv₂ with h2 | h2 <;> simp [h1, h2]
    have hEq : congruenceSum A w h (fun i ↦ Nat.lcm (v₁ i) (v₂ i)) =
        15 * (∏ i : Fin 2, (Nat.lcm (v₁ i) (v₂ i) : ℝ))⁻¹ := by
      rw [congruenceSum_def, Fin.prod_univ_two, Finset.sum_boole]
      have hfilt : (A.filter fun n ↦ ∀ i : Fin 2, Nat.lcm (v₁ i) (v₂ i) ∣ n + h i) =
          A.filter fun n ↦ Nat.lcm (v₁ 0) (v₂ 0) ∣ n ∧ Nat.lcm (v₁ 1) (v₂ 1) ∣ n + 2 := by
        ext n; simp [h, Fin.forall_fin_two]
      rw [hfilt]; rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 <;> rw [h0, h1]
      · rw [show (A.filter fun n ↦ 1 ∣ n ∧ 1 ∣ n + 2).card = 15 by decide]; norm_num
      · rw [show (A.filter fun n ↦ 1 ∣ n ∧ 5 ∣ n + 2).card = 3 by decide]; norm_num
      · rw [show (A.filter fun n ↦ 3 ∣ n ∧ 1 ∣ n + 2).card = 5 by decide]; norm_num
      · rw [show (A.filter fun n ↦ 3 ∣ n ∧ 5 ∣ n + 2).card = 1 by decide]; norm_num
    rw [hEq, sub_self, abs_zero, mul_zero]
  have hE₂ : ∀ j : Fin 2,
      ∑ v₁ ∈ S.filter (fun v ↦ v j = 1), ∑ v₂ ∈ S.filter (fun v ↦ v j = 1),
        |lam v₁ * lam v₂| *
          |primeCongruenceSum A w h j (fun i ↦ Nat.lcm (v₁ i) (v₂ i)) -
            8 * (∏ i : Fin 2, ((Nat.lcm (v₁ i) (v₂ i)).totient : ℝ))⁻¹| ≤ 0 :=
    Fin.forall_fin_two.mpr ⟨le_of_eq <| Finset.sum_eq_zero fun v₁ hv₁ ↦
      Finset.sum_eq_zero fun v₂ hv₂ ↦ by
        obtain ⟨hv₁S, hv₁0⟩ := Finset.mem_filter.mp hv₁
        obtain ⟨hv₂S, hv₂0⟩ := Finset.mem_filter.mp hv₂
        have hm0 : Nat.lcm (v₁ 0) (v₂ 0) = 1 := by simp [hv₁0, hv₂0]
        have hm1 : Nat.lcm (v₁ 1) (v₂ 1) = 1 ∨ Nat.lcm (v₁ 1) (v₂ 1) = 5 := by
          rcases hS1 v₁ hv₁S with h1 | h1 <;> rcases hS1 v₂ hv₂S with h2 | h2 <;> simp [h1, h2]
        have hEq : primeCongruenceSum A w h 0 (fun i ↦ Nat.lcm (v₁ i) (v₂ i)) =
            8 * (∏ i : Fin 2, ((Nat.lcm (v₁ i) (v₂ i)).totient : ℝ))⁻¹ := by
          rw [primeCongruenceSum_def, Fin.prod_univ_two, Finset.sum_boole,
            show (A.filter fun n ↦ (n + h 0).Prime ∧ ∀ i, Nat.lcm (v₁ i) (v₂ i) ∣ n + h i) =
              A.filter fun n ↦ n.Prime ∧ Nat.lcm (v₁ 0) (v₂ 0) ∣ n ∧ Nat.lcm (v₁ 1) (v₂ 1) ∣ n + 2
              from by ext n; simp [h, Fin.forall_fin_two], hm0]
          rcases hm1 with h1 | h1 <;> rw [h1]
          · rw [show (A.filter fun n ↦ n.Prime ∧ 1 ∣ n ∧ 1 ∣ n + 2).card = 8 by decide]; norm_num
          · rw [show (A.filter fun n ↦ n.Prime ∧ 1 ∣ n ∧ 5 ∣ n + 2).card = 2 by decide,
              Nat.totient_prime h5]; norm_num
        rw [hEq, sub_self, abs_zero, mul_zero],
      le_of_eq <| Finset.sum_eq_zero fun v₁ hv₁ ↦ Finset.sum_eq_zero fun v₂ hv₂ ↦ by
        obtain ⟨hv₁S, hv₁1⟩ := Finset.mem_filter.mp hv₁
        obtain ⟨hv₂S, hv₂1⟩ := Finset.mem_filter.mp hv₂
        have hm1 : Nat.lcm (v₁ 1) (v₂ 1) = 1 := by simp [hv₁1, hv₂1]
        have hm0 : Nat.lcm (v₁ 0) (v₂ 0) = 1 ∨ Nat.lcm (v₁ 0) (v₂ 0) = 3 := by
          rcases hS0 v₁ hv₁S with h1 | h1 <;> rcases hS0 v₂ hv₂S with h2 | h2 <;> simp [h1, h2]
        have hEq : primeCongruenceSum A w h 1 (fun i ↦ Nat.lcm (v₁ i) (v₂ i)) =
            8 * (∏ i : Fin 2, ((Nat.lcm (v₁ i) (v₂ i)).totient : ℝ))⁻¹ := by
          rw [primeCongruenceSum_def, Fin.prod_univ_two, Finset.sum_boole,
            show (A.filter fun n ↦ (n + h 1).Prime ∧ ∀ i, Nat.lcm (v₁ i) (v₂ i) ∣ n + h i) =
              A.filter fun n ↦ (n + 2).Prime ∧
                Nat.lcm (v₁ 0) (v₂ 0) ∣ n ∧ Nat.lcm (v₁ 1) (v₂ 1) ∣ n + 2
              from by ext n; simp [h, Fin.forall_fin_two], hm1]
          rcases hm0 with h0 | h0 <;> rw [h0]
          · rw [show (A.filter fun n ↦ (n + 2).Prime ∧ 1 ∣ n ∧ 1 ∣ n + 2).card = 8 by decide]
            norm_num
          · rw [show (A.filter fun n ↦ (n + 2).Prime ∧ 3 ∣ n ∧ 1 ∣ n + 2).card = 4 by decide,
              Nat.totient_prime h3]; norm_num
        rw [hEq, sub_self, abs_zero, mul_zero]⟩
  have hratio : (1 : ℝ) * (15 * selbergQuadForm1 S lam + 0) <
      8 * (∑ j : Fin 2, selbergQuadForm2 (S.filter fun v ↦ v j = 1) lam) -
        ∑ _j : Fin 2, (0 : ℝ) := by
    have hodd : ∀ i : Fin 2, Squarefree (D i) ∧ (D i).Coprime 2 :=
      Fin.forall_fin_two.mpr ⟨⟨h3.squarefree, by decide⟩, ⟨h5.squarefree, by decide⟩⟩
    dsimp only [S, lam]; rw [selbergQuadForm1_divisors_pi D (fun i ↦ (hodd i).1)]
    simp_rw [selbergQuadForm2_divisors_slice D hodd]
    rw [Fin.sum_univ_two, Fin.prod_univ_two,
      show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      show Finset.univ.erase (1 : Fin 2) = {0} by decide,
      Finset.prod_singleton, Finset.prod_singleton]
    simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Nat.totient_prime h3, Nat.totient_prime h5, selbergShiftTotient_prime h3,
      selbergShiftTotient_prime h5, Finset.sum_const_zero]; norm_num
  have hmain := exists_mem_card_primes_ge_of_wellDistributed hw hh (by norm_num : (0 : ℝ) ≤ 1)
    hsmall hE₁ hE₂ hratio
  rw [Nat.floor_one] at hmain
  exact ⟨hw, hh, zero_le_one, hsmall, hE₁, hE₂, hratio, hmain⟩

end Pretentious
