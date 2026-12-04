module

public import PaperLib.NumberTheory.DrinfeldModular.GossPolynomialProp

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Goss Polynomials and Characterizing Properties

Defines the Goss polynomials `gossPoly Λ k` ($G_{k,\Lambda}(X)$) of a discrete $F$-subspace
$\Lambda \subseteq C_\infty$ and proves their characterizing algebraic and analytic properties:
recursion (`gossPoly_rec`), monicity/degree (`gossPoly_monic`, `natDegree_gossPoly`), vanishing at
zero (`eval_zero_gossPoly`), small-$k$ power (`gossPoly_eq_X_pow`), differential equation
(`X_sq_mul_derivative_gossPoly`), Frobenius power (`gossPoly_mul_char`), logarithm formula
(`gossPoly_q_pow_sub_one`), finite-dimensional divisibility (`X_pow_dvd_gossPoly_of_finite`),
evaluation (`eval_gossPoly_inv_latticeExp`, `eval_gossPoly_finite_sum`), scaling (`gossPoly_scale`),
and sharpness/non-vacuity witnesses (`not_X_pow_dvd_gossPoly_bot`, `witness_oneDim_zmodTwo`).
-/

@[expose] public section

noncomputable section

open Filter Finset Polynomial
open scoped NNReal Pointwise PowerSeries Topology

namespace DrinfeldModular

/-! ### 1. Definition and Basic Algebraic Properties of Goss Polynomials -/

section GossPolyDef

variable {F : Type*} [Field F] [Finite F]

/-- The $k$-th Goss polynomial $G_{k,\Lambda}(X) \in C_\infty[X]$ of an $F$-subspace $\Lambda$,
defined by $G_0 = 0$, $G_1 = X$, and for $k \ge 2$,
$$G_k(X) = X \sum_{j : q^j < k} \alpha_j(\Lambda) G_{k - q^j}(X).$$ -/
def gossPoly (Λ : Submodule F (RatFunc.InftyComplex F)) : ℕ → (RatFunc.InftyComplex F)[X]
  | 0 => 0
  | 1 => X
  | k + 2 =>
    X * ∑ j ∈ Finset.range (k + 2),
      if 0 < Nat.card F ^ j ∧ Nat.card F ^ j < k + 2 then
        C (expCoeff Λ j) * gossPoly Λ (k + 2 - Nat.card F ^ j)
      else 0
termination_by k => k
decreasing_by omega

/-- $G_{0,\Lambda}(X) = 0$. -/
@[simp, grind =] theorem gossPoly_zero (Λ : Submodule F (RatFunc.InftyComplex F)) :
    gossPoly Λ 0 = 0 := by rw [gossPoly]

/-- $G_{1,\Lambda}(X) = X$. -/
@[simp, grind =] theorem gossPoly_one (Λ : Submodule F (RatFunc.InftyComplex F)) :
    gossPoly Λ 1 = X := by rw [gossPoly]

/-- Helper bound: $q^j < k \implies j < k$ for $q = |F| > 1$. -/
private lemma lt_of_natCard_pow_lt {j k : ℕ} (h : Nat.card F ^ j < k) : j < k :=
  lt_of_le_of_lt (Nat.le_of_lt (Nat.lt_pow_self (Finite.one_lt_card (α := F)))) h

/-- Recursive formula for Goss polynomials ($k \ge 2$):
$G_k(X) = X \sum_{j \in \mathrm{range}\,k,\, q^j < k} \alpha_j(\Lambda) G_{k - q^j}(X)$. -/
theorem gossPoly_rec (Λ : Submodule F (RatFunc.InftyComplex F)) {k : ℕ} (hk : 2 ≤ k) :
    gossPoly Λ k =
      X * ∑ j ∈ Finset.range k,
        if Nat.card F ^ j < k then
          C (expCoeff Λ j) * gossPoly Λ (k - Nat.card F ^ j)
        else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [gossPoly]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpos : 0 < Nat.card F ^ j := Nat.pow_pos (zero_lt_one.trans Finite.one_lt_card)
  simp [hpos]

/-- Equivalent form of `gossPoly_rec` over any `Finset.range N` with `k ≤ N`, using
`gossPoly Λ 0 = 0` to drop the `q^j < k` guard into `k - q^j`. -/
theorem gossPoly_rec_of_le (Λ : Submodule F (RatFunc.InftyComplex F)) {k N : ℕ}
    (hk : 2 ≤ k) (hN : k ≤ N) :
    gossPoly Λ k =
      X * ∑ j ∈ Finset.range N, C (expCoeff Λ j) * gossPoly Λ (k - Nat.card F ^ j) := by
  rw [gossPoly_rec Λ hk]
  congr 1
  have hsub : Finset.range k ⊆ Finset.range N := Finset.range_mono hN
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hlt
    · rfl
    · have : k - Nat.card F ^ j = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlt)
      rw [this, gossPoly_zero, mul_zero]
  · intro j hj hnot
    have hjk : k ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hnot)
    have hle : k ≤ Nat.card F ^ j :=
      hjk.trans (Nat.lt_pow_self (Finite.one_lt_card (α := F))).le
    rw [Nat.sub_eq_zero_of_le hle, gossPoly_zero, mul_zero]

/-- Even sharper bound: `gossPoly_rec` holds over `Finset.range N` whenever `k ≤ q ^ N`. -/
theorem gossPoly_rec_of_le_pow (Λ : Submodule F (RatFunc.InftyComplex F)) {k N : ℕ}
    (hk : 2 ≤ k) (hN : k ≤ Nat.card F ^ N) :
    gossPoly Λ k =
      X * ∑ j ∈ Finset.range N, C (expCoeff Λ j) * gossPoly Λ (k - Nat.card F ^ j) := by
  rw [gossPoly_rec_of_le Λ hk (le_max_left k N)]
  congr 1
  symm
  refine Finset.sum_subset (Finset.range_mono (le_max_right k N)) fun j _ hnot ↦ ?_
  have hjN : N ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hnot)
  have hle : k ≤ Nat.card F ^ j :=
    hN.trans (Nat.pow_le_pow_right (zero_lt_one.trans Finite.one_lt_card) hjN)
  rw [Nat.sub_eq_zero_of_le hle, gossPoly_zero, mul_zero]

/-- Every Goss polynomial vanishes at zero: $G_{k,\Lambda}(0) = 0$ for all $k \in \mathbb{N}$. -/
@[simp, grind =] theorem eval_zero_gossPoly (Λ : Submodule F (RatFunc.InftyComplex F)) (k : ℕ) :
    (gossPoly Λ k).eval 0 = 0 := by
  match k with
  | 0 => simp
  | 1 => simp
  | m + 2 => rw [gossPoly_rec Λ (by omega), eval_mul, eval_X, zero_mul]

/-- $X \mid G_{k,\Lambda}(X)$ for all $k \in \mathbb{N}$. -/
theorem X_dvd_gossPoly (Λ : Submodule F (RatFunc.InftyComplex F)) (k : ℕ) :
    X ∣ gossPoly Λ k :=
  Polynomial.X_dvd_iff.mpr (by simp [Polynomial.coeff_zero_eq_eval_zero])

/-- For $k \ge 1$, $G_{k,\Lambda}$ is monic of degree $k$. -/
private lemma gossPoly_monic_and_natDegree (Λ : Submodule F (RatFunc.InftyComplex F)) :
    ∀ k : ℕ, 1 ≤ k → (gossPoly Λ k).Monic ∧ (gossPoly Λ k).natDegree = k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [gossPoly_one]; exact ⟨monic_X, natDegree_X⟩
    · rw [gossPoly_rec_of_le Λ hk2 le_rfl]
      have h0mem : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      have hsplit : ∑ j ∈ Finset.range k, C (expCoeff Λ j) * gossPoly Λ (k - Nat.card F ^ j) =
          gossPoly Λ (k - 1) +
            ∑ j ∈ (Finset.range k).erase 0, C (expCoeff Λ j) * gossPoly Λ (k - Nat.card F ^ j) := by
        rw [← Finset.add_sum_erase _ _ h0mem]
        simp [expCoeff_zero]
      rw [hsplit]
      have hmain := ih (k - 1) (by omega) (by omega)
      have hdeg_tail :
          (∑ j ∈ (Finset.range k).erase 0,
            C (expCoeff Λ j) * gossPoly Λ (k - Nat.card F ^ j)).natDegree < k - 1 ∨
          (∑ j ∈ (Finset.range k).erase 0,
            C (expCoeff Λ j) * gossPoly Λ (k - Nat.card F ^ j)) = 0 := by
        by_cases hz : (∑ j ∈ (Finset.range k).erase 0,
            C (expCoeff Λ j) * gossPoly Λ (k - Nat.card F ^ j)) = 0
        · exact Or.inr hz
        · left
          refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
          rw [Finset.fold_max_lt]
          refine ⟨by omega, fun j hj ↦ ?_⟩
          dsimp only [Function.comp_apply]
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
          have hq1 : 1 < Nat.card F := Finite.one_lt_card
          have hqj : 2 ≤ Nat.card F ^ j := by
            calc 2 ≤ Nat.card F := hq1
              _ = Nat.card F ^ 1 := (pow_one _).symm
              _ ≤ Nat.card F ^ j := Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hj0)
          by_cases hlt : Nat.card F ^ j < k
          · have hsub := ih (k - Nat.card F ^ j) (by omega) (by omega)
            calc (C (expCoeff Λ j) * gossPoly Λ (k - Nat.card F ^ j)).natDegree
                ≤ (C (expCoeff Λ j)).natDegree + (gossPoly Λ (k - Nat.card F ^ j)).natDegree :=
                  natDegree_mul_le
              _ = k - Nat.card F ^ j := by rw [natDegree_C, zero_add, hsub.2]
              _ < k - 1 := by omega
          · have hzero : k - Nat.card F ^ j = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlt)
            rw [hzero, gossPoly_zero, mul_zero, natDegree_zero]
            omega
      have hsum_monic :
          (gossPoly Λ (k - 1) +
            ∑ j ∈ (Finset.range k).erase 0,
              C (expCoeff Λ j) * gossPoly Λ (k - Nat.card F ^ j)).Monic ∧
          (gossPoly Λ (k - 1) +
            ∑ j ∈ (Finset.range k).erase 0,
              C (expCoeff Λ j) * gossPoly Λ (k - Nat.card F ^ j)).natDegree = k - 1 := by
        rcases hdeg_tail with hlt | hzero
        · have hlt' : (∑ j ∈ (Finset.range k).erase 0,
              C (expCoeff Λ j) * gossPoly Λ (k - Nat.card F ^ j)).natDegree <
              (gossPoly Λ (k - 1)).natDegree := by rw [hmain.2]; exact hlt
          refine ⟨?_, ?_⟩
          · rw [Polynomial.Monic, add_comm, Polynomial.leadingCoeff_add_of_degree_lt
              (Polynomial.degree_lt_degree hlt')]
            exact hmain.1
          · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt', hmain.2]
        · rw [hzero, add_zero]; exact hmain
      refine ⟨monic_X.mul hsum_monic.1, ?_⟩
      rw [Polynomial.natDegree_X_mul hsum_monic.1.ne_zero, hsum_monic.2]
      omega

/-- Monicity of Goss polynomials: $G_{k,\Lambda}$ is monic for all $k \ge 1$. -/
theorem gossPoly_monic (Λ : Submodule F (RatFunc.InftyComplex F)) {k : ℕ} (hk : 1 ≤ k) :
    (gossPoly Λ k).Monic :=
  (gossPoly_monic_and_natDegree Λ k hk).1

/-- Degree of Goss polynomials: $\deg G_{k,\Lambda} = k$ for all $k \ge 1$. -/
@[simp, grind =] theorem natDegree_gossPoly (Λ : Submodule F (RatFunc.InftyComplex F))
    {k : ℕ} (hk : 1 ≤ k) :
    (gossPoly Λ k).natDegree = k :=
  (gossPoly_monic_and_natDegree Λ k hk).2

/-- Small-degree Goss polynomials: $G_{k,\Lambda}(X) = X^k$ for $1 \le k \le q = |F|$. -/
theorem gossPoly_eq_X_pow (Λ : Submodule F (RatFunc.InftyComplex F))
    {k : ℕ} (hk1 : 1 ≤ k) (hkq : k ≤ Nat.card F) :
    gossPoly Λ k = X ^ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simp
    · rw [gossPoly_rec_of_le_pow Λ hk2 (N := 1) (by simpa [pow_one] using hkq)]
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, expCoeff_zero, map_one, one_mul]
      rw [ih (k - 1) (by omega) (by omega) (by omega), ← pow_succ']
      congr 1; omega

/-- Differential equation for Goss polynomials: $X^2 G_{k,\Lambda}'(X) = k G_{k+1,\Lambda}(X)$. -/
theorem X_sq_mul_derivative_gossPoly (Λ : Submodule F (RatFunc.InftyComplex F)) (k : ℕ) :
    X ^ 2 * Polynomial.derivative (gossPoly Λ k) =
      (k : (RatFunc.InftyComplex F)[X]) * gossPoly Λ (k + 1) := by
  let _ := Fintype.ofFinite F
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 =>
      have h2 : gossPoly Λ 2 = X ^ 2 := gossPoly_eq_X_pow Λ (by omega) (Finite.one_lt_card (α := F))
      simp [h2]
    | m + 2 =>
      set n := m + 2
      have hn2 : 2 ≤ n := by omega
      have hqchar : ((Nat.card F : ℕ) : (RatFunc.InftyComplex F)[X]) = 0 := by
        have hF : ((Nat.card F : ℕ) : F) = 0 := by
          rw [Nat.card_eq_fintype_card]; exact FiniteField.cast_card_eq_zero F
        have hC : ((Nat.card F : ℕ) : RatFunc.InftyComplex F) = 0 := by
          rw [← map_natCast (algebraMap F (RatFunc.InftyComplex F)), hF, map_zero]
        rw [← map_natCast (C : RatFunc.InftyComplex F →+* (RatFunc.InftyComplex F)[X]), hC,
          map_zero]
      have hqpow_char : ∀ j : ℕ, 1 ≤ j →
          ((Nat.card F ^ j : ℕ) : (RatFunc.InftyComplex F)[X]) = 0 := fun j hj ↦ by
        rw [Nat.cast_pow, hqchar, zero_pow (by omega)]
      rw [gossPoly_rec_of_le Λ hn2 (Nat.le_succ n), derivative_mul, derivative_X, one_mul]
      have hderiv_sum :
          Polynomial.derivative (∑ j ∈ Finset.range (n + 1),
            C (expCoeff Λ j) * gossPoly Λ (n - Nat.card F ^ j)) =
          ∑ j ∈ Finset.range (n + 1),
            C (expCoeff Λ j) * Polynomial.derivative (gossPoly Λ (n - Nat.card F ^ j)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ derivative_C_mul _ _
      rw [hderiv_sum, mul_add]
      have hterm1 :
          X ^ 2 * ∑ j ∈ Finset.range (n + 1), C (expCoeff Λ j) * gossPoly Λ (n - Nat.card F ^ j) =
            X * gossPoly Λ n := by
        rw [sq, mul_assoc, ← gossPoly_rec_of_le Λ hn2 (Nat.le_succ n)]
      have hterm2 :
          X ^ 2 * (X * ∑ j ∈ Finset.range (n + 1),
            C (expCoeff Λ j) * Polynomial.derivative (gossPoly Λ (n - Nat.card F ^ j))) =
          X * ∑ j ∈ Finset.range (n + 1),
            C (expCoeff Λ j) * (((n - Nat.card F ^ j : ℕ) : (RatFunc.InftyComplex F)[X]) *
              gossPoly Λ (n - Nat.card F ^ j + 1)) := by
        rw [show X ^ 2 * (X * ∑ j ∈ Finset.range (n + 1),
              C (expCoeff Λ j) * Polynomial.derivative (gossPoly Λ (n - Nat.card F ^ j))) =
            X * (X ^ 2 * ∑ j ∈ Finset.range (n + 1),
              C (expCoeff Λ j) * Polynomial.derivative (gossPoly Λ (n - Nat.card F ^ j))) by ring]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpos : 0 < Nat.card F ^ j := Nat.pow_pos (zero_lt_one.trans Finite.one_lt_card)
        have hlt : n - Nat.card F ^ j < n := by omega
        calc X ^ 2 * (C (expCoeff Λ j) * Polynomial.derivative (gossPoly Λ (n - Nat.card F ^ j)))
            = C (expCoeff Λ j) *
                (X ^ 2 * Polynomial.derivative (gossPoly Λ (n - Nat.card F ^ j))) := by ring
          _ = C (expCoeff Λ j) * (((n - Nat.card F ^ j : ℕ) : (RatFunc.InftyComplex F)[X]) *
                gossPoly Λ (n - Nat.card F ^ j + 1)) := by rw [ih _ hlt]
      rw [hterm1, hterm2]
      have hsplit_sum :
          ∑ j ∈ Finset.range (n + 1),
            C (expCoeff Λ j) * (((n - Nat.card F ^ j : ℕ) : (RatFunc.InftyComplex F)[X]) *
              gossPoly Λ (n - Nat.card F ^ j + 1)) =
          ((n - 1 : ℕ) : (RatFunc.InftyComplex F)[X]) * gossPoly Λ n +
            ∑ j ∈ (Finset.range (n + 1)).erase 0,
              C (expCoeff Λ j) * (((n - Nat.card F ^ j : ℕ) : (RatFunc.InftyComplex F)[X]) *
                gossPoly Λ (n - Nat.card F ^ j + 1)) := by
        rw [← Finset.add_sum_erase _ _
          (Finset.mem_range.mpr (by omega) : 0 ∈ Finset.range (n + 1))]
        simp only [pow_zero, expCoeff_zero, map_one, one_mul, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [hsplit_sum, mul_add]
      have hcombine0 :
          X * gossPoly Λ n + X * (((n - 1 : ℕ) : (RatFunc.InftyComplex F)[X]) * gossPoly Λ n) =
            (n : (RatFunc.InftyComplex F)[X]) * (X * gossPoly Λ n) := by
        have hn1 : ((n - 1 : ℕ) : (RatFunc.InftyComplex F)[X]) + 1 =
            (n : (RatFunc.InftyComplex F)[X]) := by
          have : ((n - 1 + 1 : ℕ) : (RatFunc.InftyComplex F)[X]) =
              (n : (RatFunc.InftyComplex F)[X]) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
          simpa [Nat.cast_add] using this
        linear_combination (X * gossPoly Λ n) * hn1
      rw [← add_assoc, hcombine0]
      have hrest :
          ∑ j ∈ (Finset.range (n + 1)).erase 0,
            C (expCoeff Λ j) * (((n - Nat.card F ^ j : ℕ) : (RatFunc.InftyComplex F)[X]) *
              gossPoly Λ (n - Nat.card F ^ j + 1)) =
          (n : (RatFunc.InftyComplex F)[X]) *
            ∑ j ∈ (Finset.range (n + 1)).erase 0,
              C (expCoeff Λ j) * gossPoly Λ (n + 1 - Nat.card F ^ j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj0 : 1 ≤ j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
        by_cases hle : Nat.card F ^ j ≤ n
        · have hcast : ((n - Nat.card F ^ j : ℕ) : (RatFunc.InftyComplex F)[X]) =
              (n : (RatFunc.InftyComplex F)[X]) := by
            rw [Nat.cast_sub hle, hqpow_char j hj0, sub_zero]
          have hsub : n - Nat.card F ^ j + 1 = n + 1 - Nat.card F ^ j := by omega
          rw [hcast, hsub]; ring
        · have hlt : n < Nat.card F ^ j := not_le.mp hle
          have hz1 : n - Nat.card F ^ j = 0 := Nat.sub_eq_zero_of_le hlt.le
          have hz2 : n + 1 - Nat.card F ^ j = 0 := by omega
          rw [hz1, hz2, Nat.cast_zero, zero_mul, mul_zero, gossPoly_zero, mul_zero, mul_zero]
      rw [hrest]
      have hrhs : gossPoly Λ (n + 1) =
          X * gossPoly Λ n +
            X * ∑ j ∈ (Finset.range (n + 1)).erase 0,
              C (expCoeff Λ j) * gossPoly Λ (n + 1 - Nat.card F ^ j) := by
        rw [gossPoly_rec_of_le Λ (by omega) le_rfl]
        rw [← Finset.add_sum_erase _ _
          (Finset.mem_range.mpr (by omega) : 0 ∈ Finset.range (n + 1))]
        simp only [pow_zero, expCoeff_zero, map_one, one_mul, Nat.add_sub_cancel, mul_add]
      rw [hrhs]; ring

/-- Divisibility by a power of $X$ for finite-dimensional subspaces: if $W \subseteq C_\infty$ is
a finite-dimensional $F$-subspace of dimension $m \ge 1$, then
$X^{\lfloor k / q^m \rfloor + 1} \mid G_{k, W}(X)$ for all $k$. -/
theorem X_pow_dvd_gossPoly_of_finite (W : Submodule F (RatFunc.InftyComplex F))
    [Module.Finite F W] (hm : 1 ≤ Module.finrank F W) (k : ℕ) :
    X ^ (k / Nat.card F ^ Module.finrank F W + 1) ∣ gossPoly W k := by
  set m := Module.finrank F W
  set q := Nat.card F
  have hq1 : 1 < q := Finite.one_lt_card
  have hqm_pos : 0 < q ^ m := Nat.pow_pos (by omega)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 =>
      have h1 : 1 / q ^ m = 0 := Nat.div_eq_of_lt (one_lt_pow₀ hq1 (by omega))
      simp [h1]
    | n + 2 =>
      rw [gossPoly_rec_of_le W (by omega) (le_max_left (n + 2) (m + 1))]
      have hcut : ∑ j ∈ Finset.range (max (n + 2) (m + 1)),
            C (expCoeff W j) * gossPoly W (n + 2 - q ^ j) =
          ∑ j ∈ Finset.range (m + 1), C (expCoeff W j) * gossPoly W (n + 2 - q ^ j) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hnot ↦ ?_
        have hgt : m < j := by have := Finset.mem_range.not.mp hnot; omega
        rw [expCoeff_eq_zero_of_finrank_lt W hgt, map_zero, zero_mul]
      rw [hcut, pow_succ']
      refine mul_dvd_mul_left X (Finset.dvd_sum fun j hj ↦ ?_)
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hqj_pos : 0 < q ^ j := Nat.pow_pos (by omega)
      have hqj_le : q ^ j ≤ q ^ m := Nat.pow_le_pow_right (by omega) hjm
      by_cases hlt : q ^ j ≤ n + 2
      · have hdiv_le : (n + 2) / q ^ m ≤ (n + 2 - q ^ j) / q ^ m + 1 := by
          have h1 : n + 2 ≤ (n + 2 - q ^ j) + q ^ m := by omega
          calc (n + 2) / q ^ m ≤ ((n + 2 - q ^ j) + q ^ m) / q ^ m := Nat.div_le_div_right h1
            _ = (n + 2 - q ^ j) / q ^ m + 1 := Nat.add_div_right _ hqm_pos
        exact dvd_mul_of_dvd_right
          ((pow_dvd_pow X hdiv_le).trans (ih (n + 2 - q ^ j) (by omega))) _
      · rw [Nat.sub_eq_zero_of_le (not_le.mp hlt).le, gossPoly_zero, mul_zero]
        exact dvd_zero _

/-- Scaling covariance of Goss polynomials:
$G_{k, c\Lambda}(X) = c^{-k} G_{k, \Lambda}(c X)$. -/
theorem IsDiscreteSubspace.gossPoly_scale {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) {c : RatFunc.InftyComplex F} (hc : c ≠ 0) (k : ℕ) :
    gossPoly (c • Λ) k = C (c⁻¹ ^ k) * (gossPoly Λ k).comp (C c * X) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc]
    | n + 2 =>
      rw [gossPoly_rec_of_le (c • Λ) (by omega) le_rfl,
        gossPoly_rec_of_le Λ (by omega) le_rfl, Polynomial.mul_comp, Polynomial.X_comp]
      rw [show (∑ j ∈ Finset.range (n + 2),
            C (expCoeff Λ j) * gossPoly Λ (n + 2 - Nat.card F ^ j)).comp (C c * X) =
          ∑ j ∈ Finset.range (n + 2),
            C (expCoeff Λ j) * (gossPoly Λ (n + 2 - Nat.card F ^ j)).comp (C c * X) by
        rw [Polynomial.sum_comp]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.mul_comp, Polynomial.C_comp]]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpos : 0 < Nat.card F ^ j := Nat.pow_pos (zero_lt_one.trans Finite.one_lt_card)
      by_cases hlt : Nat.card F ^ j < n + 2
      · have hexp_coeff : expCoeff (c • Λ) j = c⁻¹ ^ (Nat.card F ^ j - 1) * expCoeff Λ j := by
          have h := hΛ.expCoeff_scale hc j
          rw [inv_pow]
          exact (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hc)).mpr h
        rw [ih (n + 2 - Nat.card F ^ j) (by omega), hexp_coeff]
        have hexp : c⁻¹ ^ (Nat.card F ^ j - 1) * c⁻¹ ^ (n + 2 - Nat.card F ^ j) =
            c⁻¹ ^ (n + 2) * c := by
          have h1 : (Nat.card F ^ j - 1) + (n + 2 - Nat.card F ^ j) = n + 1 := by omega
          rw [← pow_add, h1, show n + 2 = (n + 1) + 1 by omega, pow_succ (c⁻¹) (n + 1),
            mul_assoc, inv_mul_cancel₀ hc, mul_one]
        calc X * (C (c⁻¹ ^ (Nat.card F ^ j - 1) * expCoeff Λ j) *
                (C (c⁻¹ ^ (n + 2 - Nat.card F ^ j)) *
                  (gossPoly Λ (n + 2 - Nat.card F ^ j)).comp (C c * X)))
            = C (c⁻¹ ^ (Nat.card F ^ j - 1) * c⁻¹ ^ (n + 2 - Nat.card F ^ j)) *
                (X * (C (expCoeff Λ j) *
                  (gossPoly Λ (n + 2 - Nat.card F ^ j)).comp (C c * X))) := by
              rw [map_mul, map_mul]; ring
          _ = C (c⁻¹ ^ (n + 2) * c) *
                (X * (C (expCoeff Λ j) *
                  (gossPoly Λ (n + 2 - Nat.card F ^ j)).comp (C c * X))) := by rw [hexp]
          _ = C (c⁻¹ ^ (n + 2)) * (C c * X *
                (C (expCoeff Λ j) *
                  (gossPoly Λ (n + 2 - Nat.card F ^ j)).comp (C c * X))) := by
              rw [map_mul]; ring
      · have hz : n + 2 - Nat.card F ^ j = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlt)
        simp [hz]

/-- Evaluated scaling law: $G_{k, c\Lambda}(u) = c^{-k} G_{k, \Lambda}(c u)$. -/
theorem IsDiscreteSubspace.eval_gossPoly_scale {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) {c : RatFunc.InftyComplex F} (hc : c ≠ 0)
    (k : ℕ) (u : RatFunc.InftyComplex F) :
    (gossPoly (c • Λ) k).eval u = c⁻¹ ^ k * (gossPoly Λ k).eval (c * u) := by
  rw [hΛ.gossPoly_scale hc k, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X]

end GossPolyDef

/-! ### 2. Generating Power Series, Frobenius Identity, and Logarithm Formula -/

section GossGenerating

variable {F : Type*} [Field F] [Finite F]

/-- The formal generating series of Goss polynomials of $\Lambda$ in
$C_\infty[u]\llbracket X \rrbracket$: $\sum_{k \ge 1} G_{k,\Lambda}(u)\, X^k$. -/
private def gossGenSeries (Λ : Submodule F (RatFunc.InftyComplex F)) :
    ((RatFunc.InftyComplex F)[X])⟦X⟧ :=
  PowerSeries.mk fun k ↦ gossPoly Λ k

@[simp] private lemma coeff_gossGenSeries (Λ : Submodule F (RatFunc.InftyComplex F)) (k : ℕ) :
    PowerSeries.coeff k (gossGenSeries Λ) = gossPoly Λ k :=
  PowerSeries.coeff_mk k _

/-- Map a scalar power series over $C_\infty$ to $(C_\infty[u])\llbracket X \rrbracket$ via `C`. -/
private def liftExpSeries (Λ : Submodule F (RatFunc.InftyComplex F)) :
    ((RatFunc.InftyComplex F)[X])⟦X⟧ :=
  PowerSeries.map (C : RatFunc.InftyComplex F →+* (RatFunc.InftyComplex F)[X]) (expSeries Λ)

@[simp] private lemma coeff_liftExpSeries (Λ : Submodule F (RatFunc.InftyComplex F)) (n : ℕ) :
    PowerSeries.coeff n (liftExpSeries Λ) = C (PowerSeries.coeff n (expSeries Λ)) :=
  PowerSeries.coeff_map _ _ _

/-- Key generating-series identity over $C_\infty[u]\llbracket X \rrbracket$:
$$(1 - u \cdot e^\Lambda(X)) \cdot \sum_{k \ge 1} G_{k,\Lambda}(u) X^k = u X.$$ -/
private theorem one_sub_X_mul_liftExpSeries_mul_gossGenSeries
    (Λ : Submodule F (RatFunc.InftyComplex F)) :
    (1 - PowerSeries.C (X : (RatFunc.InftyComplex F)[X]) * liftExpSeries Λ) * gossGenSeries Λ =
      PowerSeries.C (X : (RatFunc.InftyComplex F)[X]) * PowerSeries.X := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X, coeff_gossGenSeries]
  match k with
  | 0 => simp [PowerSeries.coeff_mul]
  | 1 =>
    simp only [↓reduceIte, mul_one, gossPoly_one]
    have h0 : PowerSeries.coeff 1 (liftExpSeries Λ * gossGenSeries Λ) = 0 := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
      have hsum : a + b = 1 := Finset.mem_antidiagonal.mp hab
      rcases (by omega : a = 0 ∨ b = 0) with rfl | rfl
      · simp [constantCoeff_expSeries]
      · simp
    rw [h0, mul_zero, sub_zero]
  | n + 2 =>
    simp only [show n + 2 ≠ 1 by omega, ↓reduceIte, mul_zero]
    rw [sub_eq_zero, gossPoly_rec_of_le Λ (by omega) le_rfl]
    congr 1
    rw [PowerSeries.coeff_mul]
    have hsupp : ∀ ab ∈ Finset.antidiagonal (n + 2),
        PowerSeries.coeff ab.1 (liftExpSeries Λ) * PowerSeries.coeff ab.2 (gossGenSeries Λ) ≠ 0 →
        ∃ j ∈ Finset.range (n + 2), ab = (Nat.card F ^ j, n + 2 - Nat.card F ^ j) := by
      intro ⟨a, b⟩ hab hne
      have hab_sum : a + b = n + 2 := Finset.mem_antidiagonal.mp hab
      rw [coeff_liftExpSeries, coeff_gossGenSeries] at hne
      have ha : PowerSeries.coeff a (expSeries Λ) ≠ 0 := fun h ↦ by simp [h] at hne
      have hex : ∃ j, a = Nat.card F ^ j := by
        by_contra hno; push Not at hno
        exact ha (coeff_expSeries_eq_zero_of_forall_ne Λ hno)
      obtain ⟨j, rfl⟩ := hex
      have hb0 : b ≠ 0 := fun h ↦ by subst h; simp at hne
      have hlt : Nat.card F ^ j < n + 2 := by omega
      exact ⟨j, Finset.mem_range.mpr (lt_of_natCard_pow_lt hlt),
        Prod.ext rfl (by omega)⟩
    symm
    rw [← Finset.sum_subset (s₁ := (Finset.range (n + 2)).filter (fun j ↦ Nat.card F ^ j < n + 2)
        |>.image (fun j ↦ (Nat.card F ^ j, n + 2 - Nat.card F ^ j)))
      (s₂ := Finset.antidiagonal (n + 2))]
    · rw [Finset.sum_image]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hlt
        · simp [expCoeff_def]
        · have hz : n + 2 - Nat.card F ^ j = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlt)
          rw [hz, gossPoly_zero, mul_zero]
      · intro a _ b _ h
        exact Nat.pow_right_injective Finite.one_lt_card (congrArg Prod.fst h)
    · intro ab hab
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hab
      have hlt : Nat.card F ^ j < n + 2 := (Finset.mem_filter.mp hj).2
      exact Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hlt.le)
    · intro ab hab hnot
      by_contra hne
      obtain ⟨j, hj, rfl⟩ := hsupp ab hab hne
      have hab_sum : Nat.card F ^ j + (n + 2 - Nat.card F ^ j) = n + 2 :=
        Finset.mem_antidiagonal.mp hab
      have hb0 : n + 2 - Nat.card F ^ j ≠ 0 := fun h ↦ by
        rw [h, coeff_gossGenSeries, gossPoly_zero, mul_zero] at hne; exact hne rfl
      have hlt : Nat.card F ^ j < n + 2 := by omega
      exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hlt⟩, rfl⟩)

/-- Helper: in characteristic $p$, multiplying two power series where the first has support on
multiples of $p$ commutes with extracting the $p$-section `k ↦ coeff (p * k)`. -/
private lemma coeff_mul_p_section {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p)
    {A B : R⟦X⟧} (hA : ∀ n, ¬ p ∣ n → PowerSeries.coeff n A = 0) (k : ℕ) :
    PowerSeries.coeff (p * k) (A * B) =
      ∑ ab ∈ Finset.antidiagonal k,
        PowerSeries.coeff (p * ab.1) A * PowerSeries.coeff (p * ab.2) B := by
  rw [PowerSeries.coeff_mul]
  symm
  rw [← Finset.sum_subset (s₁ := (Finset.antidiagonal k).image (fun ab ↦ (p * ab.1, p * ab.2)))
    (s₂ := Finset.antidiagonal (p * k))]
  · rw [Finset.sum_image]
    intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp h.1) (Nat.eq_of_mul_eq_mul_left hp h.2)
  · intro ab hab
    obtain ⟨⟨a, b⟩, hab', rfl⟩ := Finset.mem_image.mp hab
    rw [Finset.mem_antidiagonal] at hab' ⊢
    rw [← mul_add, hab']
  · intro ⟨a, b⟩ hab hnot
    by_cases hpa : p ∣ a
    · obtain ⟨a', rfl⟩ := hpa
      have hab' : p * a' + b = p * k := Finset.mem_antidiagonal.mp hab
      have hpb : p ∣ b := by
        refine ⟨k - a', ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      obtain ⟨b', rfl⟩ := hpb
      have hsum : a' + b' = k := by nlinarith
      exfalso
      exact hnot (Finset.mem_image.mpr ⟨(a', b'), Finset.mem_antidiagonal.mpr hsum, rfl⟩)
    · rw [hA a hpa, zero_mul]

/-- Helper: `CharP R⟦X⟧ p` derived from `CharP R p` via the injective `PowerSeries.C` embedding. -/
private lemma charP_powerSeries {R : Type*} [CommRing R] {p : ℕ} [CharP R p] : CharP R⟦X⟧ p :=
  CharP.mk fun n ↦ by
    constructor
    · intro h
      have h0 := congrArg PowerSeries.constantCoeff h
      simp only [map_natCast, map_zero] at h0
      exact (CharP.cast_eq_zero_iff R p n).mp h0
    · intro hdvd
      have h0 : (n : R) = 0 := (CharP.cast_eq_zero_iff R p n).mpr hdvd
      simpa using congrArg (PowerSeries.C (R := R)) h0

/-- Helper: in characteristic $p$, `(f ^ p).coeff n` is `(f.coeff (n / p)) ^ p` if `p ∣ n`
and `0` otherwise. -/
private lemma coeff_pow_char {R : Type*} [CommRing R] {p : ℕ} (hp : Nat.Prime p) [CharP R p]
    (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f ^ p) =
      if p ∣ n then (PowerSeries.coeff (n / p) f) ^ p else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP R⟦X⟧ p := charP_powerSeries
  let N := n + 1
  let P : R[X] := f.trunc N
  have hagree : PowerSeries.coeff n (f ^ p) = PowerSeries.coeff n ((P : R⟦X⟧) ^ p) := by
    have hdiff : f - (P : R⟦X⟧) =
        PowerSeries.X ^ N * PowerSeries.mk (fun k ↦ PowerSeries.coeff (N + k) f) := by
      refine PowerSeries.ext fun j ↦ ?_
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_X_pow_mul']
      by_cases hlt : j < N
      · simp [hlt, show ¬ N ≤ j by omega]
      · simp [hlt, show N ≤ j by omega, Nat.add_sub_of_le (by omega : N ≤ j)]
    have hfp : f ^ p - (P : R⟦X⟧) ^ p = (f - (P : R⟦X⟧)) ^ p := (sub_pow_char f _).symm
    have hcoeff0 : PowerSeries.coeff n ((f - (P : R⟦X⟧)) ^ p) = 0 := by
      rw [hdiff, mul_pow, ← pow_mul, PowerSeries.coeff_X_pow_mul']
      have hn_lt : n < N * p := by have := Nat.le_mul_of_pos_right N hp.pos; omega
      simp [not_le.mpr hn_lt]
    exact sub_eq_zero.mp (by rw [← map_sub, hfp, hcoeff0])
  rw [hagree, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  have hP_sum : P = ∑ i ∈ Finset.range N,
      Polynomial.C (PowerSeries.coeff i f) * Polynomial.X ^ i := by
    ext j
    rw [PowerSeries.coeff_trunc, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hlt : j < N
    · simp only [hlt, ↓reduceIte]; rw [Finset.sum_eq_single j]
      · simp
      · exact fun i _ hij ↦ by simp [Ne.symm hij]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr hlt) hnot
    · simp only [hlt, ↓reduceIte]
      exact (Finset.sum_eq_zero fun i hi ↦ by
        have := Finset.mem_range.mp hi; simp only [show j ≠ i by omega, ↓reduceIte]).symm
  have hP_pow : P ^ p = ∑ i ∈ Finset.range N,
      Polynomial.C ((PowerSeries.coeff i f) ^ p) * Polynomial.X ^ (p * i) := by
    conv_lhs => rw [hP_sum]
    have hsum_pow : ∀ (s : Finset ℕ) (g : ℕ → R[X]),
        (∑ i ∈ s, g i) ^ p = ∑ i ∈ s, (g i) ^ p := fun s g ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp [zero_pow hp.pos.ne']
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
    rw [hsum_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm i p]
  rw [hP_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left k hp.pos]
    have hkN : k < N := by
      have h1 : k ≤ p * k := Nat.le_mul_of_pos_left k hp.pos
      omega
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [show p * k ≠ p * i from fun h ↦ hik (Nat.eq_of_mul_eq_mul_left hp.pos h).symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hkN) hnot
  · exact Finset.sum_eq_zero fun i _ ↦ by
      simp [show n ≠ p * i from fun h ↦ hdvd ⟨i, h⟩]

/-- Frobenius $p$-th power identity: $G_{p k,\Lambda}(X) = (G_{k,\Lambda}(X))^p$ where
$p = \mathrm{ringChar}\,F$. -/
theorem gossPoly_mul_char (Λ : Submodule F (RatFunc.InftyComplex F)) (k : ℕ) :
    gossPoly Λ (ringChar F * k) = (gossPoly Λ k) ^ (ringChar F) := by
  let _ := Fintype.ofFinite F
  let p := ringChar F
  have hp_prime : Nat.Prime p := CharP.char_is_prime F p
  have : CharP (RatFunc.InftyComplex F) p :=
    charP_of_injective_algebraMap (algebraMap F (RatFunc.InftyComplex F)).injective p
  have : CharP ((RatFunc.InftyComplex F)[X]) p := Polynomial.charP
  have : CharP (((RatFunc.InftyComplex F)[X])⟦X⟧) p := charP_powerSeries
  have hp_pos : 0 < p := hp_prime.pos
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨r, _, hcard⟩ := FiniteField.card F p
  have hq_eq : Nat.card F = p ^ (r : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
  have hp_dvd_q : p ∣ Nat.card F := by rw [hq_eq]; exact dvd_pow_self p r.ne_zero
  set u : ((RatFunc.InftyComplex F)[X])⟦X⟧ := PowerSeries.C (X : (RatFunc.InftyComplex F)[X])
  set B : ((RatFunc.InftyComplex F)[X])⟦X⟧ := u * PowerSeries.X
  set A : ((RatFunc.InftyComplex F)[X])⟦X⟧ := 1 - u * (liftExpSeries Λ - PowerSeries.X)
  have hAB : A - B = 1 - u * liftExpSeries Λ := by ring
  have hA_supp : ∀ n, ¬ p ∣ n → PowerSeries.coeff n A = 0 := by
    intro n hndvd
    have hn0 : n ≠ 0 := fun h ↦ hndvd (h ▸ dvd_zero p)
    simp only [A, map_sub, PowerSeries.coeff_one, hn0, ↓reduceIte, zero_sub, neg_eq_zero,
      u, PowerSeries.coeff_C_mul, coeff_liftExpSeries, PowerSeries.coeff_X]
    by_cases h1 : n = 1
    · subst h1
      have hα0 : PowerSeries.coeff 1 (expSeries Λ) = 1 := by
        simpa [expCoeff_def] using expCoeff_zero Λ
      simp [hα0]
    · simp only [h1, ↓reduceIte, sub_zero]
      have hnotpow : ∀ j : ℕ, n ≠ Nat.card F ^ j := by
        intro j hj
        rcases eq_or_ne j 0 with rfl | hj0
        · exact h1 (by simpa using hj)
        · exact hndvd (hj ▸ dvd_pow hp_dvd_q hj0)
      rw [coeff_expSeries_eq_zero_of_forall_ne Λ hnotpow, map_zero, mul_zero]
  have hA_pow_supp : ∀ m n, ¬ p ∣ n → PowerSeries.coeff n (A ^ m) = 0 := by
    intro m
    induction m with
    | zero =>
      intro n hndvd
      have hn0 : n ≠ 0 := fun h ↦ hndvd (h ▸ dvd_zero p)
      simp [PowerSeries.coeff_one, hn0]
    | succ m ih =>
      intro n hndvd
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
      by_cases h1 : p ∣ ab.1
      · rw [hA_supp ab.2 (fun h2 ↦ hndvd (hsum ▸ dvd_add h1 h2)), mul_zero]
      · rw [ih ab.1 h1, zero_mul]
  have htele : (∑ i ∈ Finset.range p, A ^ (p - 1 - i) * B ^ i) * (A - B) = (A - B) ^ p := by
    have hgeom : (A - B) * ∑ i ∈ Finset.range p, A ^ (p - 1 - i) * B ^ i = A ^ p - B ^ p := by
      have h := Commute.mul_geom_sum₂ (Commute.all A B) p
      have hsym : ∑ i ∈ Finset.range p, A ^ i * B ^ (p - 1 - i) =
          ∑ i ∈ Finset.range p, A ^ (p - 1 - i) * B ^ i := by
        rw [← Finset.sum_range_reflect (fun i ↦ A ^ (p - 1 - i) * B ^ i) p]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : i < p := Finset.mem_range.mp hi
        rw [show p - 1 - (p - 1 - i) = i by omega]
      rw [← hsym, ← h]
    rw [mul_comm, hgeom, ← sub_pow_char A B]
  have hkey : (A - B) ^ p * gossGenSeries Λ =
      ∑ i ∈ Finset.range p, A ^ (p - 1 - i) * B ^ (i + 1) := by
    have hbase := one_sub_X_mul_liftExpSeries_mul_gossGenSeries Λ
    rw [← hAB] at hbase
    calc (A - B) ^ p * gossGenSeries Λ
        = (∑ i ∈ Finset.range p, A ^ (p - 1 - i) * B ^ i) * ((A - B) * gossGenSeries Λ) := by
          rw [← mul_assoc, htele]
      _ = (∑ i ∈ Finset.range p, A ^ (p - 1 - i) * B ^ i) * B := by rw [hbase]
      _ = ∑ i ∈ Finset.range p, A ^ (p - 1 - i) * B ^ (i + 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ, mul_assoc]
  have hrhs_p : ∀ m, PowerSeries.coeff (p * m)
      (∑ i ∈ Finset.range p, A ^ (p - 1 - i) * B ^ (i + 1)) =
      PowerSeries.coeff (p * m) (B ^ p) := by
    intro m
    rw [map_sum, Finset.sum_eq_single (p - 1)]
    · rw [Nat.sub_self, pow_zero, one_mul, Nat.sub_add_cancel hp_pos]
    · intro i hi hne
      have hi_lt : i < p - 1 := by have := Finset.mem_range.mp hi; omega
      have hBp : B ^ (i + 1) = u ^ (i + 1) * PowerSeries.X ^ (i + 1) := by simp [B, mul_pow]
      rw [hBp, ← mul_assoc, mul_comm (A ^ (p - 1 - i)) (u ^ (i + 1)), mul_assoc]
      have hu_pow : u ^ (i + 1) = PowerSeries.C ((X : (RatFunc.InftyComplex F)[X]) ^ (i + 1)) := by
        simp [u, map_pow]
      rw [hu_pow, PowerSeries.coeff_C_mul, mul_comm (A ^ (p - 1 - i)),
        PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · have hndvd : ¬ p ∣ (p * m - (i + 1)) := by
          intro ⟨t, ht⟩
          have h1 : i + 1 = p * (m - t) := by rw [Nat.mul_sub_left_distrib]; omega
          have hpos : 0 < m - t := by
            by_contra h0; push Not at h0
            have : m - t = 0 := by omega
            rw [this, mul_zero] at h1; omega
          have : p ≤ i + 1 := by
            calc p = p * 1 := (mul_one p).symm
              _ ≤ p * (m - t) := Nat.mul_le_mul_left p hpos
              _ = i + 1 := h1.symm
          omega
        rw [hA_pow_supp _ _ hndvd, mul_zero]
      · rw [mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega : p - 1 < p)) hnot
  let Q : ((RatFunc.InftyComplex F)[X])⟦X⟧ :=
    PowerSeries.mk fun n ↦ if p ∣ n then gossPoly Λ n else 0
  have hABp_supp : ∀ n, ¬ p ∣ n → PowerSeries.coeff n ((A - B) ^ p) = 0 := fun n hndvd ↦ by
    rw [coeff_pow_char hp_prime]; simp [hndvd]
  have hQ_eq : (A - B) ^ p * Q = B ^ p := by
    refine PowerSeries.ext fun n ↦ ?_
    by_cases hpn : p ∣ n
    · obtain ⟨m, rfl⟩ := hpn
      rw [coeff_mul_p_section hp_pos hABp_supp]
      have h1 := congrArg (PowerSeries.coeff (p * m)) hkey
      rw [hrhs_p m, coeff_mul_p_section hp_pos hABp_supp] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      simp only [Q, PowerSeries.coeff_mk, dvd_mul_right, ↓reduceIte, coeff_gossGenSeries]
    · rw [PowerSeries.coeff_mul, coeff_pow_char hp_prime]
      simp only [hpn, ↓reduceIte]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
      by_cases h1 : p ∣ ab.1
      · have h2 : ¬ p ∣ ab.2 := fun h2 ↦ hpn (hsum ▸ dvd_add h1 h2)
        simp only [Q, PowerSeries.coeff_mk, h2, ↓reduceIte, mul_zero]
      · rw [hABp_supp ab.1 h1, zero_mul]
  have hR_eq : (A - B) ^ p * (gossGenSeries Λ) ^ p = B ^ p := by
    have hbase := one_sub_X_mul_liftExpSeries_mul_gossGenSeries Λ
    rw [← hAB] at hbase; rw [← mul_pow, hbase]
  have hunit : IsUnit ((A - B) ^ p) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hcc : PowerSeries.constantCoeff (A - B) = 1 := by
      rw [hAB, ← PowerSeries.coeff_zero_eq_constantCoeff, map_sub,
        PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff.map_one,
        PowerSeries.constantCoeff.map_mul]
      have hcc_lift : PowerSeries.constantCoeff (liftExpSeries Λ) = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_liftExpSeries,
          PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_expSeries, map_zero]
      rw [hcc_lift, mul_zero, sub_zero]
    rw [PowerSeries.constantCoeff.map_pow, hcc, one_pow]; exact isUnit_one
  have hQR : Q = (gossGenSeries Λ) ^ p := hunit.mul_left_cancel (hQ_eq.trans hR_eq.symm)
  have hcoeff := congrArg (PowerSeries.coeff (p * k)) hQR
  rw [PowerSeries.coeff_mk, coeff_pow_char hp_prime] at hcoeff
  simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left k hp_pos,
    coeff_gossGenSeries] at hcoeff
  exact hcoeff

/-- Helper: for any $q$-sparse power series $f(X) = \sum_{j \ge 0} c_j X^{q^j}$ with $c_0 = 1$,
for every $b < q$ and $m$, nonzero `[X^m](f^b)` satisfies `m % q ≤ b`, and if `m % q = b` then
`[X^m](f^b) = if m = b then 1 else 0`. -/
private lemma coeff_q_sparse_pow_of_mod_eq {f : (RatFunc.InftyComplex F)⟦X⟧}
    (hf0 : PowerSeries.coeff 1 f = 1)
    (hf : ∀ n, (∀ i, n ≠ Nat.card F ^ i) → PowerSeries.coeff n f = 0) :
    ∀ b : ℕ, b < Nat.card F → ∀ m : ℕ,
      (PowerSeries.coeff m (f ^ b) ≠ 0 → m % Nat.card F ≤ b) ∧
      (m % Nat.card F = b → PowerSeries.coeff m (f ^ b) = if m = b then 1 else 0) := by
  set q := Nat.card F
  have hq1 : 1 < q := Finite.one_lt_card
  have hq0 : 0 < q := zero_lt_one.trans hq1
  intro b
  induction b with
  | zero =>
    intro _ m
    rw [pow_zero, PowerSeries.coeff_one]
    refine ⟨fun h ↦ by by_cases hm : m = 0 <;> simp [hm] at h ⊢, fun _ ↦ rfl⟩
  | succ b ih =>
    intro hbq m
    have ih' := ih (by omega)
    have hterm : ∀ a c : ℕ, PowerSeries.coeff a (f ^ b) * PowerSeries.coeff c f ≠ 0 →
        a % q ≤ b ∧ (c = 1 ∨ q ∣ c) := by
      intro a c hne
      have ha : PowerSeries.coeff a (f ^ b) ≠ 0 := fun h ↦ hne (by simp [h])
      have hc : PowerSeries.coeff c f ≠ 0 := fun h ↦ hne (by simp [h])
      have h1 : a % q ≤ b := (ih' a).1 ha
      have hex : ∃ j, c = q ^ j := by
        by_contra hno; push Not at hno; exact hc (hf c hno)
      obtain ⟨j, rfl⟩ := hex
      rcases eq_or_ne j 0 with rfl | hj0
      · exact ⟨h1, Or.inl (pow_zero q)⟩
      · exact ⟨h1, Or.inr (dvd_pow_self q hj0)⟩
    constructor
    · intro hne
      rw [pow_succ, PowerSeries.coeff_mul] at hne
      obtain ⟨⟨a, c⟩, hab, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hsum : a + c = m := Finset.mem_antidiagonal.mp hab
      obtain ⟨h1, h2⟩ := hterm a c hne'
      rcases h2 with rfl | ⟨t, rfl⟩
      · have hmod : (a + 1) % q = a % q + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt (by omega)]
        rw [← hsum, hmod]; omega
      · rw [← hsum, Nat.add_mul_mod_self_left]; omega
    · intro hmod
      rw [pow_succ, PowerSeries.coeff_mul]
      by_cases hmb : m = b + 1
      · subst hmb
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (b, 1)]
        · rw [(ih' b).2 (Nat.mod_eq_of_lt (by omega))]
          simp [hf0]
        · intro ⟨a, c⟩ hab hne_pair
          by_contra hne
          have hsum : a + c = b + 1 := Finset.mem_antidiagonal.mp hab
          obtain ⟨h1, h2⟩ := hterm a c hne
          rcases h2 with rfl | ⟨t, rfl⟩
          · exact hne_pair (Prod.ext (by omega) rfl)
          · rcases eq_or_ne t 0 with rfl | ht0
            · rw [mul_zero] at hne
              have hc0 : PowerSeries.coeff 0 f = 0 := hf 0 fun j ↦ (Nat.pow_pos hq0).ne
              rw [hc0, mul_zero] at hne; exact hne rfl
            · have : q ≤ q * t := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero ht0)
              omega
        · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : b + 1 = b + 1)) hnot
      · simp only [hmb, ↓reduceIte]
        refine Finset.sum_eq_zero fun ⟨a, c⟩ hab ↦ ?_
        by_contra hne
        have hsum : a + c = m := Finset.mem_antidiagonal.mp hab
        obtain ⟨h1, h2⟩ := hterm a c hne
        rcases h2 with rfl | ⟨t, rfl⟩
        · have hm' : (a + 1) % q = a % q + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt (by omega)]
          have hmod_a : a % q = b := by rw [← hsum, hm'] at hmod; omega
          have hab_eq := (ih' a).2 hmod_a
          have ha_ne : a ≠ b := by omega
          rw [hab_eq] at hne; simp [ha_ne] at hne
        · have hm' : (a + q * t) % q = a % q := Nat.add_mul_mod_self_left a q t
          rw [← hsum, hm'] at hmod; omega

/-- Core vanishing lemma for `q`-sparse series: if `f` is `q`-sparse with `coeff 1 f = 1`, then
for every `n : ℕ` and `r < q ^ n`, `coeff (q ^ n - 1) (f ^ r)` is `1` if `r = q ^ n - 1` and
`0` otherwise. -/
private lemma coeff_q_sparse_pow_q_pow_sub_one {f : (RatFunc.InftyComplex F)⟦X⟧}
    (hf0 : PowerSeries.coeff 1 f = 1)
    (hf : ∀ m, (∀ i, m ≠ Nat.card F ^ i) → PowerSeries.coeff m f = 0) :
    ∀ n r : ℕ, r < Nat.card F ^ n →
      PowerSeries.coeff (Nat.card F ^ n - 1) (f ^ r) =
        if r = Nat.card F ^ n - 1 then 1 else 0 := by
  let _ := Fintype.ofFinite F
  set q := Nat.card F
  have hq1 : 1 < q := Finite.one_lt_card
  have hq0 : 0 < q := zero_lt_one.trans hq1
  let p := ringChar F
  have hp_prime : Nat.Prime p := CharP.char_is_prime F p
  have : CharP (RatFunc.InftyComplex F) p :=
    charP_of_injective_algebraMap (algebraMap F (RatFunc.InftyComplex F)).injective p
  have : CharP ((RatFunc.InftyComplex F)⟦X⟧) p := charP_powerSeries
  obtain ⟨d, _, hcard⟩ := FiniteField.card F p
  have hq_eq : q = p ^ (d : ℕ) := by
    rw [show q = Fintype.card F from Nat.card_eq_fintype_card, hcard]
  have hpow_q : ∀ (g : (RatFunc.InftyComplex F)⟦X⟧) (m : ℕ),
      PowerSeries.coeff m (g ^ q) = if q ∣ m then (PowerSeries.coeff (m / q) g) ^ q else 0 := by
    intro g m
    have hpk : ∀ (k : ℕ) (h : (RatFunc.InftyComplex F)⟦X⟧) (m : ℕ),
        PowerSeries.coeff m (h ^ (p ^ k)) =
          if p ^ k ∣ m then (PowerSeries.coeff (m / p ^ k) h) ^ (p ^ k) else 0 := by
      intro k
      induction k with
      | zero => intro h m; simp
      | succ k ih =>
        intro h m
        rw [pow_succ, pow_mul, coeff_pow_char hp_prime]
        by_cases hp_dvd : p ∣ m
        · simp only [hp_dvd, ↓reduceIte, ih]
          by_cases hpk_dvd : p ^ k ∣ m / p
          · have hpk1 : p * p ^ k ∣ m := by
              obtain ⟨t, ht⟩ := hpk_dvd
              exact ⟨t, by rw [mul_assoc, ← ht, Nat.mul_div_cancel' hp_dvd]⟩
            simp only [hpk_dvd, ↓reduceIte, ← pow_mul, Nat.div_div_eq_div_mul,
              mul_comm (p ^ k) p, hpk1]
          · have hpk1 : ¬ p ^ k * p ∣ m := fun ⟨t, ht⟩ ↦ hpk_dvd ⟨t, by
              rw [ht, show p ^ k * p * t = p * (p ^ k * t) by ring,
                Nat.mul_div_cancel_left _ hp_prime.pos]⟩
            simp [hpk_dvd, hpk1, zero_pow hp_prime.pos.ne']
        · have hpk1 : ¬ p ^ k * p ∣ m := fun hdvd ↦
            hp_dvd ((dvd_mul_left p (p ^ k)).trans hdvd)
          simp [hp_dvd, hpk1]
    rw [hq_eq]; exact hpk d g m
  intro n
  induction n with
  | zero =>
    intro r hr
    rw [pow_zero] at hr ⊢
    have hr0 : r = 0 := by omega
    subst hr0; simp
  | succ n ih =>
    intro r hr
    let a := r / q
    let b := r % q
    have hr_eq : r = q * a + b := (Nat.div_add_mod r q).symm
    have hb_lt : b < q := Nat.mod_lt r hq0
    have hqn_pos : 1 ≤ q ^ n := Nat.one_le_pow n q hq0
    have hqn_succ : q ^ (n + 1) = q * q ^ n := pow_succ' q n
    have hqn_sub : q ^ (n + 1) - 1 = q * (q ^ n - 1) + (q - 1) := by
      rw [hqn_succ, Nat.mul_sub_left_distrib, mul_one]
      have hge : q ≤ q * q ^ n := Nat.le_mul_of_pos_right q (by omega)
      omega
    have ha_lt : a < q ^ n := by nlinarith
    have hsplit : f ^ r = (f ^ a) ^ q * f ^ b := by
      rw [hr_eq, pow_add, mul_comm q a, pow_mul]
    rw [hsplit, PowerSeries.coeff_mul]
    have hmod_target : (q ^ (n + 1) - 1) % q = q - 1 := by
      rw [hqn_sub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    by_cases hb_top : b = q - 1
    · have hpair : (q * (q ^ n - 1), q - 1) ∈ Finset.antidiagonal (q ^ (n + 1) - 1) :=
        Finset.mem_antidiagonal.mpr hqn_sub.symm
      rw [Finset.sum_eq_single (q * (q ^ n - 1), q - 1)]
      · rw [hpow_q]
        simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hq0]
        rw [(coeff_q_sparse_pow_of_mod_eq hf0 hf b hb_lt (q - 1)).2
          (by rw [hb_top, Nat.mod_eq_of_lt (by omega)])]
        simp only [hb_top.symm, ↓reduceIte, mul_one, ih a ha_lt]
        have hr_iff : r = q ^ (n + 1) - 1 ↔ a = q ^ n - 1 := by
          rw [hr_eq, hb_top, hqn_sub]
          constructor
          · intro h; nlinarith
          · intro h; rw [h]
        by_cases ha_top : a = q ^ n - 1
        · simp [ha_top, hr_iff.mpr ha_top]
        · have hr_ne : r ≠ q ^ (n + 1) - 1 := fun h ↦ ha_top (hr_iff.mp h)
          simp [ha_top, hr_ne, zero_pow hq0.ne']
      · intro ⟨u, v⟩ huv hne_pair
        by_contra hne
        have hu : PowerSeries.coeff u ((f ^ a) ^ q) ≠ 0 := fun h ↦ hne (by simp [h])
        rw [hpow_q] at hu
        have hqu : q ∣ u := by by_contra hno; simp [hno] at hu
        obtain ⟨u', rfl⟩ := hqu
        have hsum : q * u' + v = q ^ (n + 1) - 1 := Finset.mem_antidiagonal.mp huv
        have hv_mod : v % q = b := by
          rw [hb_top, ← hmod_target, ← hsum, Nat.mul_add_mod]
        have hv_eq := (coeff_q_sparse_pow_of_mod_eq hf0 hf b hb_lt v).2 hv_mod
        by_cases hv : v = b
        · subst hv; rw [hb_top, hqn_sub] at hsum
          apply hne_pair
          have hu_eq : q * u' = q * (q ^ n - 1) := by omega
          exact Prod.ext hu_eq hb_top
        · rw [hv_eq] at hne; simp [hv] at hne
      · intro hnot; exact absurd hpair hnot
    · have hr_ne : r ≠ q ^ (n + 1) - 1 := fun h ↦ hb_top (by rw [← hmod_target, ← h])
      simp only [hr_ne, ↓reduceIte]
      refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
      by_contra hne
      have hu : PowerSeries.coeff u ((f ^ a) ^ q) ≠ 0 := fun h ↦ hne (by simp [h])
      have hv : PowerSeries.coeff v (f ^ b) ≠ 0 := fun h ↦ hne (by simp [h])
      rw [hpow_q] at hu
      have hqu : q ∣ u := by by_contra hno; simp [hno] at hu
      obtain ⟨u', rfl⟩ := hqu
      have hsum : q * u' + v = q ^ (n + 1) - 1 := Finset.mem_antidiagonal.mp huv
      have hv_mod : v % q = q - 1 := by rw [← hmod_target, ← hsum, Nat.mul_add_mod]
      have hle : v % q ≤ b := (coeff_q_sparse_pow_of_mod_eq hf0 hf b hb_lt v).1 hv
      omega

/-- Helper: `C` preserves finite sums in `(InftyComplex F)[X]`. -/
private lemma C_finset_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc.InftyComplex F) :
    C (∑ i ∈ s, f i) = ∑ i ∈ s, C (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, C_add, ih]

/-- Explicit formula at $k = q^j - 1$: for every discrete $F$-subspace $\Lambda$ and $j \ge 0$,
$$G_{q^j - 1, \Lambda}(X) = \sum_{0 \le i < j} \beta_i(\Lambda) X^{q^j - q^i}.$$ -/
theorem IsDiscreteSubspace.gossPoly_q_pow_sub_one
    {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ) (j : ℕ) :
    gossPoly Λ (Nat.card F ^ j - 1) =
      ∑ i ∈ Finset.range j, C (logCoeff Λ i) * X ^ (Nat.card F ^ j - Nat.card F ^ i) := by
  set q := Nat.card F
  have hq1 : 1 < q := Finite.one_lt_card
  have hq0 : 0 < q := zero_lt_one.trans hq1
  match j with
  | 0 => simp
  | m + 1 =>
    set n := m + 1
    set u : ((RatFunc.InftyComplex F)[X])⟦X⟧ := PowerSeries.C (X : (RatFunc.InftyComplex F)[X])
    set E : ((RatFunc.InftyComplex F)[X])⟦X⟧ := liftExpSeries Λ
    set H : ((RatFunc.InftyComplex F)[X])⟦X⟧ :=
      ∑ i ∈ Finset.range n, PowerSeries.C (C (logCoeff Λ i)) * E ^ (q ^ i)
    have hE_cc : PowerSeries.constantCoeff E = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_liftExpSeries,
        PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_expSeries, map_zero]
    have hH_agree : ∀ k < q ^ n, PowerSeries.coeff k H = PowerSeries.coeff k PowerSeries.X := by
      intro k hk
      have hk_subst := congrArg (PowerSeries.coeff k) hΛ.logSeries_subst_expSeries
      have hdom : PowerSeries.HasSubst (expSeries Λ) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_expSeries Λ)
      rw [PowerSeries.coeff_subst' hdom] at hk_subst
      have hfin : ∑ᶠ d : ℕ, PowerSeries.coeff d (logSeries Λ) •
            PowerSeries.coeff k (expSeries Λ ^ d) =
          ∑ i ∈ Finset.range n, logCoeff Λ i * PowerSeries.coeff k (expSeries Λ ^ (q ^ i)) := by
        rw [finsum_eq_sum_of_support_subset _
          (s := (Finset.range n).image (fun i ↦ q ^ i))]
        · rw [Finset.sum_image (fun a _ b _ h ↦ Nat.pow_right_injective hq1 h)]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, coeff_logSeries_q_pow]
        · intro d hd
          rw [Function.mem_support] at hd
          have hld : PowerSeries.coeff d (logSeries Λ) ≠ 0 := fun h ↦ hd (by simp [h])
          have hex : ∃ i, d = q ^ i := by
            by_contra hno; push Not at hno
            exact hld (coeff_logSeries_eq_zero_of_forall_ne Λ hno)
          obtain ⟨i, rfl⟩ := hex
          have hi_lt : i < n := by
            by_contra hge; push Not at hge
            have hle : q ^ n ≤ q ^ i := Nat.pow_le_pow_right hq0 hge
            obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr (constantCoeff_expSeries Λ)
            have hpow_zero : PowerSeries.coeff k (expSeries Λ ^ (q ^ i)) = 0 := by
              rw [hg, mul_pow, PowerSeries.coeff_X_pow_mul']
              simp [not_le.mpr (lt_of_lt_of_le hk hle)]
            rw [hpow_zero, smul_zero] at hd; exact hd rfl
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi_lt, rfl⟩)
      rw [hfin] at hk_subst
      have hH_coeff : PowerSeries.coeff k H =
          C (∑ i ∈ Finset.range n, logCoeff Λ i * PowerSeries.coeff k (expSeries Λ ^ (q ^ i))) := by
        rw [C_finset_sum]
        simp only [H, map_sum, PowerSeries.coeff_C_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmap_pow : E ^ (q ^ i) =
            PowerSeries.map (C : RatFunc.InftyComplex F →+* (RatFunc.InftyComplex F)[X])
              (expSeries Λ ^ (q ^ i)) := (map_pow _ _ _).symm
        rw [hmap_pow, PowerSeries.coeff_map, map_mul]
      rw [hH_coeff, hk_subst, PowerSeries.coeff_X, PowerSeries.coeff_X]
      split_ifs <;> simp
    let P : ((RatFunc.InftyComplex F)[X])⟦X⟧ :=
      ∑ i ∈ Finset.range n, PowerSeries.C (C (logCoeff Λ i)) *
        ∑ t ∈ Finset.range (q ^ n - q ^ i), u ^ (t + 1) * E ^ (q ^ i + t)
    have hP_mul : (1 - u * E) * P =
        u * H - ∑ i ∈ Finset.range n,
          PowerSeries.C (C (logCoeff Λ i)) * u ^ (q ^ n - q ^ i + 1) * E ^ (q ^ n) := by
      simp only [P, H, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hqi_le : q ^ i ≤ q ^ n := Nat.pow_le_pow_right hq0 hi_lt.le
      set N := q ^ n - q ^ i
      have htele : (1 - u * E) * ∑ t ∈ Finset.range N, u ^ (t + 1) * E ^ (q ^ i + t) =
          u * E ^ (q ^ i) - u ^ (N + 1) * E ^ (q ^ n) := by
        have hfactor : ∑ t ∈ Finset.range N, u ^ (t + 1) * E ^ (q ^ i + t) =
            u * E ^ (q ^ i) * ∑ t ∈ Finset.range N, (u * E) ^ t := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ by rw [mul_pow, pow_succ', pow_add]; ring
        have hgeom : (1 - u * E) * ∑ t ∈ Finset.range N, (u * E) ^ t = 1 - (u * E) ^ N := by
          have h := geom_sum_mul (u * E) N
          linear_combination -h
        have hadd : q ^ i + N = q ^ n := Nat.add_sub_of_le hqi_le
        calc (1 - u * E) * ∑ t ∈ Finset.range N, u ^ (t + 1) * E ^ (q ^ i + t)
            = u * E ^ (q ^ i) * ((1 - u * E) * ∑ t ∈ Finset.range N, (u * E) ^ t) := by
                rw [hfactor]; ring
          _ = u * E ^ (q ^ i) * (1 - (u * E) ^ N) := by rw [hgeom]
          _ = u * E ^ (q ^ i) - (u * u ^ N) * (E ^ (q ^ i) * E ^ N) := by rw [mul_pow]; ring
          _ = u * E ^ (q ^ i) - u ^ (N + 1) * E ^ (q ^ n) := by
              rw [← pow_succ', ← pow_add, hadd]
      calc ∑ x ∈ Finset.range N,
              (1 - u * E) * (PowerSeries.C (C (logCoeff Λ i)) * (u ^ (x + 1) * E ^ (q ^ i + x)))
          = PowerSeries.C (C (logCoeff Λ i)) *
              ((1 - u * E) * ∑ t ∈ Finset.range N, u ^ (t + 1) * E ^ (q ^ i + t)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = PowerSeries.C (C (logCoeff Λ i)) * (u * E ^ (q ^ i) - u ^ (N + 1) * E ^ (q ^ n)) := by
            rw [htele]
        _ = u * (PowerSeries.C (C (logCoeff Λ i)) * E ^ (q ^ i)) -
              PowerSeries.C (C (logCoeff Λ i)) * u ^ (N + 1) * E ^ (q ^ n) := by ring
    have hdiff_zero : ∀ k < q ^ n, PowerSeries.coeff k (gossGenSeries Λ - P) = 0 := by
      have hmul_zero : ∀ k < q ^ n,
          PowerSeries.coeff k ((1 - u * E) * (gossGenSeries Λ - P)) = 0 := by
        intro k hk
        rw [mul_sub, one_sub_X_mul_liftExpSeries_mul_gossGenSeries, hP_mul]
        have hE_pow_zero : PowerSeries.coeff k (E ^ (q ^ n)) = 0 := by
          obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr hE_cc
          rw [hg, mul_pow, PowerSeries.coeff_X_pow_mul']
          simp [not_le.mpr hk]
        have htail : PowerSeries.coeff k (∑ i ∈ Finset.range n,
            PowerSeries.C (C (logCoeff Λ i)) * u ^ (q ^ n - q ^ i + 1) * E ^ (q ^ n)) = 0 := by
          rw [map_sum]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [mul_assoc, PowerSeries.coeff_C_mul]
          have hu_pow : u ^ (q ^ n - q ^ i + 1) =
              PowerSeries.C ((X : (RatFunc.InftyComplex F)[X]) ^ (q ^ n - q ^ i + 1)) := by
            simp [u, map_pow]
          rw [hu_pow, PowerSeries.coeff_C_mul, hE_pow_zero, mul_zero, mul_zero]
        rw [map_sub, map_sub, htail, sub_zero, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
          hH_agree k hk, sub_self]
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        have h0 := hmul_zero k hk
        rw [PowerSeries.coeff_mul] at h0
        have hsingle : ∑ ab ∈ Finset.antidiagonal k,
            PowerSeries.coeff ab.1 (1 - u * E) * PowerSeries.coeff ab.2 (gossGenSeries Λ - P) =
            PowerSeries.coeff k (gossGenSeries Λ - P) := by
          rw [Finset.sum_eq_single (0, k)]
          · have hcc : PowerSeries.coeff 0 (1 - u * E) = 1 := by
              rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff,
                PowerSeries.constantCoeff.map_one, PowerSeries.constantCoeff.map_mul,
                hE_cc, mul_zero, sub_zero]
            rw [hcc, one_mul]
          · intro ⟨a, b⟩ hab hne
            have hsum : a + b = k := Finset.mem_antidiagonal.mp hab
            have hb_lt : b < k := by
              by_contra hge
              exact hne (Prod.ext (by omega) (by omega))
            rw [ih b hb_lt (hb_lt.trans hk), mul_zero]
          · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) hnot
        rwa [hsingle] at h0
    have hk_lt : q ^ n - 1 < q ^ n := Nat.sub_lt (Nat.pow_pos hq0) zero_lt_one
    have hgoss_eq : gossPoly Λ (q ^ n - 1) = PowerSeries.coeff (q ^ n - 1) P := by
      have h0 := hdiff_zero (q ^ n - 1) hk_lt
      rw [map_sub, coeff_gossGenSeries, sub_eq_zero] at h0
      exact h0
    rw [hgoss_eq]
    simp only [P, map_sum, PowerSeries.coeff_C_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hqi_le : q ^ i < q ^ n := Nat.pow_lt_pow_right hq1 hi_lt
    congr 1
    rw [Finset.sum_eq_single (q ^ n - 1 - q ^ i)]
    · have hu_pow : u ^ (q ^ n - 1 - q ^ i + 1) =
          PowerSeries.C ((X : (RatFunc.InftyComplex F)[X]) ^ (q ^ n - q ^ i)) := by
        rw [show q ^ n - 1 - q ^ i + 1 = q ^ n - q ^ i by omega]; simp [u, map_pow]
      have hadd : q ^ i + (q ^ n - 1 - q ^ i) = q ^ n - 1 := by omega
      rw [hu_pow, hadd, PowerSeries.coeff_C_mul]
      have hmap_pow : E ^ (q ^ n - 1) =
          PowerSeries.map (C : RatFunc.InftyComplex F →+* (RatFunc.InftyComplex F)[X])
            (expSeries Λ ^ (q ^ n - 1)) := (map_pow _ _ _).symm
      rw [hmap_pow, PowerSeries.coeff_map]
      have h1 := coeff_q_sparse_pow_q_pow_sub_one
        (by simpa [expCoeff_def] using expCoeff_zero Λ)
        (fun m hm ↦ coeff_expSeries_eq_zero_of_forall_ne Λ hm)
        n (q ^ n - 1) hk_lt
      simp only [q] at h1 ⊢
      rw [h1]; simp
    · intro t ht hne
      have ht_lt : t < q ^ n - q ^ i := Finset.mem_range.mp ht
      have hlt_tot : q ^ i + t < q ^ n - 1 := by omega
      have hlt_tot' : q ^ i + t < Nat.card F ^ n := by
        change q ^ i + t < q ^ n; omega
      have hu_pow : u ^ (t + 1) =
          PowerSeries.C ((X : (RatFunc.InftyComplex F)[X]) ^ (t + 1)) := by simp [u, map_pow]
      rw [hu_pow, PowerSeries.coeff_C_mul]
      have hmap_pow : E ^ (q ^ i + t) =
          PowerSeries.map (C : RatFunc.InftyComplex F →+* (RatFunc.InftyComplex F)[X])
            (expSeries Λ ^ (q ^ i + t)) := (map_pow _ _ _).symm
      rw [hmap_pow, PowerSeries.coeff_map]
      have h0 := coeff_q_sparse_pow_q_pow_sub_one
        (by simpa [expCoeff_def] using expCoeff_zero Λ)
        (fun m hm ↦ coeff_expSeries_eq_zero_of_forall_ne Λ hm)
        n (q ^ i + t) hlt_tot'
      have hne' : q ^ i + t ≠ Nat.card F ^ n - 1 := hlt_tot.ne
      rw [show q ^ n - 1 = Nat.card F ^ n - 1 from rfl, h0]
      simp only [hne', ↓reduceIte, map_zero, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

end GossGenerating

/-! ### 3. Evaluation Identity and Finite-Subspace Sum -/

section GossEvaluation

variable {F : Type*} [Field F] [Finite F]

/-- Finite-subspace evaluation: for finite-dimensional $W \subseteq C_\infty$, $z \notin W$, and
$k \ge 1$, $G_{k, W}((e^W(z))^{-1}) = \sum_{w \in W} (z - w)^{-k}$. -/
theorem eval_gossPoly_finite_sum (W : Submodule F (RatFunc.InftyComplex F)) [Module.Finite F W]
    {z : RatFunc.InftyComplex F} (hz : z ∉ W) {k : ℕ} (hk : 1 ≤ k) :
    (gossPoly W k).eval (latticeExp W z)⁻¹ =
      ∑' w : W, (z - w.1)⁻¹ ^ k := by
  classical
  have : Finite W := Module.finite_of_finite F
  let _ : Fintype W := Fintype.ofFinite W
  rw [tsum_fintype]
  have hez : latticeExp W z ≠ 0 :=
    ((isDiscreteSubspace_of_finite W).latticeExp_eq_zero_iff z).not.mpr hz
  have hzw : ∀ w : W, z - w.1 ≠ 0 := fun w h0 ↦ hz (sub_eq_zero.mp h0 ▸ w.2)
  set u := (latticeExp W z)⁻¹
  let S : (RatFunc.InftyComplex F)⟦X⟧ :=
    PowerSeries.mk fun k ↦ if k = 0 then 0 else ∑ w : W, (z - w.1)⁻¹ ^ k
  let Sw (w : W) : (RatFunc.InftyComplex F)⟦X⟧ :=
    PowerSeries.mk fun k ↦ if k = 0 then 0 else (z - w.1)⁻¹ ^ k
  have hSw_mul : ∀ w : W,
      (PowerSeries.C (z - w.1) - PowerSeries.X) * Sw w = PowerSeries.X := by
    intro w
    refine PowerSeries.ext fun n ↦ ?_
    rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    match n with
    | 0 => simp [Sw, PowerSeries.coeff_zero_X_mul]
    | 1 =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp only [Sw, ↓reduceIte, PowerSeries.coeff_mk, Nat.one_ne_zero, pow_one, sub_zero]
      exact mul_inv_cancel₀ (hzw w)
    | m + 2 =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp only [Sw, show m + 2 ≠ 1 by omega, ↓reduceIte, PowerSeries.coeff_mk,
        show m + 2 ≠ 0 by omega, show m + 1 ≠ 0 by omega, pow_succ']
      rw [← mul_assoc, mul_inv_cancel₀ (hzw w), one_mul, sub_self]
  have hS_eq : S = ∑ w : W, Sw w := by
    refine PowerSeries.ext fun n ↦ ?_
    simp only [S, Sw, map_sum, PowerSeries.coeff_mk]
    split_ifs <;> simp
  have hcomp_exp : (finiteExpPoly W).comp (C z - X) = C (latticeExp W z) - finiteExpPoly W := by
    refine Polynomial.funext fun x ↦ ?_
    have hneg : latticeExp W (-x) = -latticeExp W x := by
      simpa using (isDiscreteSubspace_of_finite W).latticeExp_smul (-1 : F) x
    rw [eval_comp, eval_sub, eval_C, eval_X, eval_sub, eval_C,
      eval_finiteExpPoly W (z - x), eval_finiteExpPoly W x,
      sub_eq_add_neg, (isDiscreteSubspace_of_finite W).latticeExp_add,
      hneg, ← sub_eq_add_neg]
  have hlc_prod : finiteExpPoly W =
      C (finiteExpPoly W).leadingCoeff * ∏ w : W, (X - C w.1) := by
    have hlc : (finiteExpPoly W).leadingCoeff =
        ∏' w : {w : RatFunc.InftyComplex F // w ∈ W ∧ w ≠ 0}, (-w.1)⁻¹ := by
      rw [finiteExpPoly_def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        (Submodule.monic_subspacePolynomial W).leadingCoeff, mul_one]
    rw [hlc, finiteExpPoly_def, Submodule.subspacePolynomial_eq_prod]
  have hcomp_prod : C (latticeExp W z) - finiteExpPoly W =
      C (finiteExpPoly W).leadingCoeff * ∏ w : W, (C (z - w.1) - X) := by
    rw [← hcomp_exp]
    conv_lhs => rw [hlc_prod]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, C_sub]
    ring
  have hderiv_one : C (finiteExpPoly W).leadingCoeff *
      ∑ w : W, ∏ v ∈ Finset.univ.erase w, (C (z - v.1) - X) = 1 := by
    have hder : Polynomial.derivative (finiteExpPoly W) = 1 := derivative_finiteExpPoly W
    have hder_comp : (Polynomial.derivative (finiteExpPoly W)).comp (C z - X) = 1 := by
      rw [hder, Polynomial.one_comp]
    have hder_prod : Polynomial.derivative (finiteExpPoly W) =
        C (finiteExpPoly W).leadingCoeff *
          ∑ w : W, ∏ v ∈ Finset.univ.erase w, (X - C v.1) := by
      conv_lhs => rw [hlc_prod]
      rw [derivative_C_mul, derivative_prod_finset]
      congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
    rw [hder_prod, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sum_comp] at hder_comp
    rw [← hder_comp]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, C_sub]
    ring
  have hmul_S : (PowerSeries.C (latticeExp W z) - expSeries W) * S = PowerSeries.X := by
    let ι : (RatFunc.InftyComplex F)[X] →+* (RatFunc.InftyComplex F)⟦X⟧ :=
      Polynomial.coeToPowerSeries.ringHom
    have hE_eq : PowerSeries.C (latticeExp W z) - expSeries W =
        ι (C (latticeExp W z) - finiteExpPoly W) := by
      rw [ι.map_sub, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
        Polynomial.coeToPowerSeries.ringHom_apply, expSeries_eq_finiteExpPoly W]
    rw [hE_eq, hcomp_prod, ι.map_mul, map_prod ι, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, hS_eq, Finset.mul_sum]
    have hterm_eq : ∀ w : W,
        PowerSeries.C (finiteExpPoly W).leadingCoeff *
            (∏ v : W, ι (C (z - v.1) - X)) * Sw w =
        PowerSeries.C (finiteExpPoly W).leadingCoeff *
            (∏ v ∈ Finset.univ.erase w, ι (C (z - v.1) - X)) * PowerSeries.X := by
      intro w
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
      have hcoe : ι (C (z - w.1) - X) = PowerSeries.C (z - w.1) - PowerSeries.X := by
        rw [ι.map_sub, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
      calc PowerSeries.C (finiteExpPoly W).leadingCoeff *
              (ι (C (z - w.1) - X) * ∏ v ∈ Finset.univ.erase w, ι (C (z - v.1) - X)) * Sw w
          = PowerSeries.C (finiteExpPoly W).leadingCoeff *
              (∏ v ∈ Finset.univ.erase w, ι (C (z - v.1) - X)) *
              ((PowerSeries.C (z - w.1) - PowerSeries.X) * Sw w) := by rw [hcoe]; ring
        _ = PowerSeries.C (finiteExpPoly W).leadingCoeff *
              (∏ v ∈ Finset.univ.erase w, ι (C (z - v.1) - X)) * PowerSeries.X := by rw [hSw_mul w]
    simp_rw [hterm_eq, ← Finset.sum_mul, ← Finset.mul_sum]
    have hcoe_one : PowerSeries.C (finiteExpPoly W).leadingCoeff *
        ∑ w : W, ∏ v ∈ Finset.univ.erase w, ι (C (z - v.1) - X) = 1 := by
      have hi_sum : ∀ (s : Finset W) (f : W → (RatFunc.InftyComplex F)[X]),
          ι (∑ w ∈ s, f w) = ∑ w ∈ s, ι (f w) := fun s f ↦ by
        induction s using Finset.induction_on with
        | empty => exact ι.map_zero
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ι.map_add, ih]
      have hi_prod : ∀ (s : Finset W) (f : W → (RatFunc.InftyComplex F)[X]),
          ι (∏ w ∈ s, f w) = ∏ w ∈ s, ι (f w) := fun s f ↦ by
        induction s using Finset.induction_on with
        | empty => exact ι.map_one
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ι.map_mul, ih]
      have h := congrArg ι hderiv_one
      rw [ι.map_mul, ι.map_one, hi_sum] at h
      simp_rw [hi_prod] at h
      simpa [ι] using h
    rw [hcoe_one, one_mul]
  have hS_unit_eq : (1 - PowerSeries.C u * expSeries W) * S = PowerSeries.C u * PowerSeries.X := by
    have h1 : 1 - PowerSeries.C u * expSeries W =
        PowerSeries.C u * (PowerSeries.C (latticeExp W z) - expSeries W) := by
      rw [mul_sub, ← map_mul, inv_mul_cancel₀ hez, map_one]
    rw [h1, mul_assoc, hmul_S]
  let ev : ((RatFunc.InftyComplex F)[X])⟦X⟧ →+* (RatFunc.InftyComplex F)⟦X⟧ :=
    PowerSeries.map (Polynomial.evalRingHom u)
  have hev_eq : (1 - PowerSeries.C u * expSeries W) * ev (gossGenSeries W) =
      PowerSeries.C u * PowerSeries.X := by
    have h := congrArg ev (one_sub_X_mul_liftExpSeries_mul_gossGenSeries W)
    have hev_lift : ev (liftExpSeries W) = expSeries W := by
      refine PowerSeries.ext fun n ↦ ?_
      simp [ev, liftExpSeries]
    have hev_C : ev (PowerSeries.C (X : (RatFunc.InftyComplex F)[X])) = PowerSeries.C u := by
      refine PowerSeries.ext fun n ↦ ?_
      simp [ev, PowerSeries.coeff_C]
    rw [ev.map_mul, ev.map_sub, ev.map_one, ev.map_mul, ev.map_mul, hev_C, hev_lift,
      PowerSeries.map_X] at h
    exact h
  have hunit : IsUnit (1 - PowerSeries.C u * expSeries W) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff, map_sub,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff.map_one,
      PowerSeries.constantCoeff.map_mul, constantCoeff_expSeries, mul_zero, sub_zero]
    exact isUnit_one
  have heq_series : ev (gossGenSeries W) = S :=
    hunit.mul_left_cancel (hev_eq.trans hS_unit_eq.symm)
  have hcoeff := congrArg (PowerSeries.coeff k) heq_series
  have hk0 : k ≠ 0 := by omega
  simp only [ev, S, PowerSeries.coeff_map, coeff_gossGenSeries, PowerSeries.coeff_mk,
    Polynomial.coe_evalRingHom, hk0, ↓reduceIte] at hcoeff
  exact hcoeff

/-- Convergence of `gossPoly` under ball truncation: for every discrete subspace $\Lambda$ and
$k \in \mathbb{N}$, $(G_{k, \Lambda_R}).\mathrm{eval}\,(u_R) \to (G_{k, \Lambda}).\mathrm{eval}\,u$
whenever $u_R \to u$. -/
theorem IsDiscreteSubspace.tendsto_eval_gossPoly_discreteBall
    {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ)
    {u : ℝ → RatFunc.InftyComplex F} {u₀ : RatFunc.InftyComplex F}
    (hu : Tendsto u atTop (𝓝 u₀)) (k : ℕ) :
    Tendsto (fun R : ℝ ↦ (gossPoly (discreteBallSubmodule Λ R) k).eval (u R))
      atTop (𝓝 ((gossPoly Λ k).eval u₀)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simpa using hu
    | n + 2 =>
      have hrec : ∀ (M : Submodule F (RatFunc.InftyComplex F)) (x : RatFunc.InftyComplex F),
          (gossPoly M (n + 2)).eval x =
            x * ∑ j ∈ Finset.range (n + 2),
              expCoeff M j * (gossPoly M (n + 2 - Nat.card F ^ j)).eval x := fun M x ↦ by
        rw [gossPoly_rec_of_le M (by omega) le_rfl, eval_mul, eval_X]
        congr 1
        have heval_sum : ∀ (s : Finset ℕ) (f : ℕ → (RatFunc.InftyComplex F)[X]),
            (∑ j ∈ s, f j).eval x = ∑ j ∈ s, (f j).eval x := fun s f ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ihs]
        rw [heval_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [eval_mul, eval_C]
      simp_rw [hrec]
      refine hu.mul (tendsto_finsetSum _ fun j _ ↦ ?_)
      have ha : Tendsto (fun R : ℝ ↦ expCoeff (discreteBallSubmodule Λ R) j)
          atTop (𝓝 (expCoeff Λ j)) := by
        have h1 := hΛ.tendsto_coeff_expSeries (Nat.card F ^ j)
        refine h1.congr fun R ↦ ?_
        let _ := finite_discreteBallSubmodule hΛ R
        rw [expCoeff_def, expSeries_eq_finiteExpPoly, Polynomial.coeff_coe]; rfl
      have hpos : 0 < Nat.card F ^ j := Nat.pow_pos (zero_lt_one.trans Finite.one_lt_card)
      exact ha.mul (ih (n + 2 - Nat.card F ^ j) (by omega))

/-- Evaluation identity: for every discrete $F$-subspace $\Lambda \subseteq C_\infty$,
$z \notin \Lambda$, and $k \ge 1$, $G_{k, \Lambda}(s_1^\Lambda(z)) = s_k^\Lambda(z)$. -/
theorem IsDiscreteSubspace.eval_gossPoly_inv_latticeExp
    {Λ : Submodule F (RatFunc.InftyComplex F)} (hΛ : IsDiscreteSubspace Λ)
    {z : RatFunc.InftyComplex F} (hz : z ∉ Λ) {k : ℕ} (hk : 1 ≤ k) :
    (gossPoly Λ k).eval (recipPowerSum Λ 1 z) = recipPowerSum Λ k z := by
  rw [hΛ.recipPowerSum_one_eq_inv_latticeExp hz]
  have hez : latticeExp Λ z ≠ 0 := (hΛ.latticeExp_eq_zero_iff z).not.mpr hz
  have hu : Tendsto (fun R : ℝ ↦ (latticeExp (discreteBallSubmodule Λ R) z)⁻¹)
      atTop (𝓝 (latticeExp Λ z)⁻¹) :=
    (hΛ.tendsto_latticeExp_discreteBall z).inv₀ hez
  have h1 := hΛ.tendsto_eval_gossPoly_discreteBall hu k
  have h2 := hΛ.tendsto_recipPowerSum_discreteBall (by omega : 0 < k) z
  have heq : ∀ R : ℝ,
      (gossPoly (discreteBallSubmodule Λ R) k).eval (latticeExp (discreteBallSubmodule Λ R) z)⁻¹ =
        recipPowerSum (discreteBallSubmodule Λ R) k z := fun R ↦ by
    let _ := finite_discreteBallSubmodule hΛ R
    have hzR : z ∉ discreteBallSubmodule Λ R := fun h ↦ hz (discreteBallSubmodule_le Λ R h)
    rw [eval_gossPoly_finite_sum (discreteBallSubmodule Λ R) hzR hk, recipPowerSum_def]
  exact tendsto_nhds_unique h1 (h2.congr fun R ↦ (heq R).symm)

end GossEvaluation

/-! ### 4. Sharpness Counterexamples and Non-Vacuity Witnesses -/

section Witnesses

/-- Sharpness of the $m \ge 1$ hypothesis in finite-dimensional divisibility: for $\Lambda = \bot$
over $\mathbb{F}_2$, $G_{1,\bot}(X) = X$, so $X^{\lfloor 1/q^0 \rfloor + 1} \nmid G_{1,\bot}(X)$. -/
theorem not_X_pow_dvd_gossPoly_bot :
    ¬ (X ^ (1 / Nat.card (ZMod 2) ^ Module.finrank (ZMod 2)
        (⊥ : Submodule (ZMod 2) (RatFunc.InftyComplex (ZMod 2))) + 1) ∣
      gossPoly (⊥ : Submodule (ZMod 2) (RatFunc.InftyComplex (ZMod 2))) 1) := by
  rw [finrank_bot (ZMod 2) (RatFunc.InftyComplex (ZMod 2)), pow_zero, Nat.div_one, gossPoly_one]
  intro hdvd
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
  simp at hdeg

/-- Non-vacuity witness over $\mathbb{F}_2$ for $W = \mathbb{F}_2 \cdot 1$:
$W$ is discrete of dimension $1$ and $X^2 \mid G_{3,W}(X)$. -/
theorem witness_oneDim_zmodTwo :
    let W : Submodule (ZMod 2) (RatFunc.InftyComplex (ZMod 2)) :=
      Submodule.span (ZMod 2) {(1 : RatFunc.InftyComplex (ZMod 2))}
    IsDiscreteSubspace W ∧ Module.finrank (ZMod 2) W = 1 ∧ X ^ 2 ∣ gossPoly W 3 := by
  let W : Submodule (ZMod 2) (RatFunc.InftyComplex (ZMod 2)) :=
    Submodule.span (ZMod 2) {(1 : RatFunc.InftyComplex (ZMod 2))}
  have : Module.Finite (ZMod 2) W :=
    Module.Finite.span_of_finite (ZMod 2) (Set.finite_singleton 1)
  have hfin : Module.finrank (ZMod 2) W = 1 := finrank_span_singleton one_ne_zero
  have hdvd := X_pow_dvd_gossPoly_of_finite W (by omega : 1 ≤ Module.finrank (ZMod 2) W) 3
  rw [hfin, Nat.card_zmod 2, pow_one] at hdvd
  exact ⟨isDiscreteSubspace_of_finite W, hfin, hdvd⟩

/-- Negative witness: the full space $\top$ over $\mathbb{F}_2$ is not discrete in $C_\infty$. -/
theorem not_isDiscreteSubspace_top :
    ¬ IsDiscreteSubspace (⊤ : Submodule (ZMod 2) (RatFunc.InftyComplex (ZMod 2))) := by
  intro htop
  have hinf : ({x : RatFunc.InftyComplex (ZMod 2) |
      x ∈ (⊤ : Submodule (ZMod 2) (RatFunc.InftyComplex (ZMod 2))) ∧ ‖x‖ ≤ 1}).Infinite := by
    let f : ℕ → RatFunc.InftyComplex (ZMod 2) := fun n ↦
      (algebraMap (Polynomial (ZMod 2)) (RatFunc.InftyComplex (ZMod 2)) (Polynomial.X ^ n))⁻¹
    have hnorm : ∀ n : ℕ, ‖algebraMap (Polynomial (ZMod 2)) (RatFunc.InftyComplex (ZMod 2))
        (Polynomial.X ^ n)‖ = (2 : ℝ) ^ n := fun n ↦ by
      rw [IsScalarTower.algebraMap_apply (Polynomial (ZMod 2))
        (RatFunc.InftyField (ZMod 2)) (RatFunc.InftyComplex (ZMod 2)),
        RatFunc.InftyComplex.norm_algebraMap_inftyField,
        RatFunc.InftyField.norm_polynomial (ZMod 2) (pow_ne_zero n Polynomial.X_ne_zero),
        Polynomial.natDegree_X_pow, Nat.card_zmod]; norm_num
    refine Set.infinite_of_injective_forall_mem (f := f) ?_ fun n ↦ ⟨trivial, ?_⟩
    · intro m n hmn
      have heq := congrArg norm (inv_injective hmn)
      rw [hnorm m, hnorm n] at heq
      exact Nat.pow_right_injective (by decide : 1 < 2) (by exact_mod_cast heq)
    · simp only [f, norm_inv, hnorm]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  exact hinf (htop 1)

end Witnesses

end DrinfeldModular
