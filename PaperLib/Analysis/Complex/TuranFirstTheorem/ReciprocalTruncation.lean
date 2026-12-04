module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reciprocal Node Polynomials and Localized Power-Sum Filter Truncation

This module develops Montgomery's reciprocal-series truncation construction for Turán's first
power-sum theorem over `ℂ`, valid unconditionally for arbitrary node tuples `z : Fin n → ℂ`
including repeated nodes of arbitrary multiplicity.

Setting `recipNodePoly z = ∏_{j=0}^{n-1} (1 - z_j⁻¹ X)` and truncating its formal inverse at
degree `m` via the complete homogeneous reciprocal coefficients `completeHomogRecip z r`, the
localized filter polynomial `turanFilterPoly z m = 1 - recipNodePoly z * recipTruncPoly z m`
cancels all degrees `0, …, m` identically, concentrates its monomial support inside
`Finset.Icc (m + 1) (m + n)`, evaluates to `1` at every nonzero node `z_j`, and osculates to `1`
to full multiplicity at repeated nodes.

## Main declarations

* `TuranFirst.recipFactor`, `TuranFirst.recipNodePoly`: reciprocal linear factor `1 - ζ⁻¹ X` and
  node product `∏ j, (1 - (z j)⁻¹ X)`.
* `TuranFirst.completeHomogRecip`: complete homogeneous symmetric coefficients in `(z j)⁻¹`.
* `TuranFirst.recipTruncPoly`, `TuranFirst.turanFilterPoly`: degree-`m` reciprocal truncation and
  localized filter polynomial `1 - recipNodePoly z * recipTruncPoly z m`.
* `TuranFirst.coeff_recipFactor_mul_recipTruncPoly`,
  `TuranFirst.coeff_recipNode_mul_trunc_eq_ite`: single-step and full telescoping cancellation.
* `TuranFirst.support_turanFilterPoly_subset`, `TuranFirst.eval_recipNodePoly_self`,
  `TuranFirst.eval_turanFilterPoly_self`: support localization and unit node interpolation.
* `TuranFirst.norm_completeHomogRecip_le_choose`,
  `TuranFirst.sum_norm_coeff_turanFilterPoly_le`: stars-and-bars binomial norm bound and `ℓ¹`
  filter-coefficient bound `2 ^ n * (m + n).choose n`.
* `TuranFirst.X_pow_succ_dvd_turanFilterPoly`,
  `TuranFirst.prod_X_sub_C_dvd_one_sub_turanFilterPoly`,
  `TuranFirst.eval_iterate_derivative_turanFilterPoly_eq_zero_of_pos`: origin order `m + 1` and
  Hermite osculation at repeated nodes.
* `TuranFirst.turanFilterPoly_one`, `TuranFirst.turanFilterPoly_two`,
  `TuranFirst.turanFilterPoly_pair_one_one`: explicit closed forms and numerical witnesses.
* `TuranFirst.no_poly_support_subset_Icc_sub_one_eval_eq_one`: Rolle-type minimal-degree sharpness.

## References

* H. L. Montgomery (1994), *Ten Lectures on the Interface Between Analytic Number Theory and
  Harmonic Analysis*, CBMS Regional Conference Series in Mathematics, Vol. 84, AMS, Chapter 5.
* P. Turán (1984), *On a New Method of Analysis and Its Applications*, Wiley-Interscience,
  Chapter 6.
-/

@[expose] public section

namespace TuranFirst

open scoped BigOperators Polynomial

/-! ### Section 1: Montgomery's Reciprocal Factors and Reciprocal Node Polynomial -/

/-- Montgomery's reciprocal linear factor `1 - ζ⁻¹ X` over `ℂ` (`\ref{def:tft-rt-node-poly}`). -/
noncomputable def recipFactor (ζ : ℂ) : Polynomial ℂ :=
  1 - Polynomial.C ζ⁻¹ * Polynomial.X

/-- At `ζ = 0`, totalized inversion `0⁻¹ = 0` collapses `recipFactor 0` to `1`
(`\ref{def:tft-rt-node-poly}`). -/
@[simp]
theorem recipFactor_zero : recipFactor 0 = 1 := by simp [recipFactor]

/-- Full coefficient formula for `recipFactor ζ` (`\ref{lem:tft-rt-node-basic}`). -/
theorem coeff_recipFactor (ζ : ℂ) (k : ℕ) :
    (recipFactor ζ).coeff k = if k = 0 then 1 else if k = 1 then -ζ⁻¹ else 0 := by
  rw [recipFactor, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
  rcases k with _ | _ | k
  · simp
  · simp
  · simp

/-- Every reciprocal factor `recipFactor ζ` is nonzero (`\ref{lem:tft-rt-node-basic}`). -/
theorem recipFactor_ne_zero (ζ : ℂ) : recipFactor ζ ≠ 0 := by
  intro h
  have h0 : (recipFactor ζ).coeff 0 = 0 := by rw [h, Polynomial.coeff_zero]
  rw [coeff_recipFactor] at h0
  simp at h0

/-- `recipFactor ζ` has `natDegree ≤ 1` for every `ζ : ℂ` (`\ref{lem:tft-rt-node-basic}`). -/
theorem natDegree_recipFactor_le (ζ : ℂ) : (recipFactor ζ).natDegree ≤ 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  simp [coeff_recipFactor, hk0, hk1]

/-- For `ζ ≠ 0`, `recipFactor ζ` has exact degree `1` (`\ref{lem:tft-rt-node-basic}`). -/
theorem natDegree_recipFactor_eq_one {ζ : ℂ} (hζ : ζ ≠ 0) :
    (recipFactor ζ).natDegree = 1 := by
  refine le_antisymm (natDegree_recipFactor_le ζ) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_recipFactor]
  simpa using inv_ne_zero hζ

/-- Pointwise evaluation `(recipFactor ζ).eval w = 1 - ζ⁻¹ * w` (`\ref{lem:tft-rt-node-basic}`). -/
theorem eval_recipFactor (ζ w : ℂ) : (recipFactor ζ).eval w = 1 - ζ⁻¹ * w := by
  simp [recipFactor]

/-- For `ζ ≠ 0`, `recipFactor ζ` vanishes at `ζ` (`\ref{lem:tft-rt-node-basic}`). -/
theorem eval_recipFactor_self {ζ : ℂ} (hζ : ζ ≠ 0) : (recipFactor ζ).eval ζ = 0 := by
  rw [eval_recipFactor, inv_mul_cancel₀ hζ, sub_self]

/-- For `ζ ≠ 0`, `recipFactor ζ = -C ζ⁻¹ * (X - C ζ)` (`\ref{lem:tft-rt-node-basic}`). -/
theorem recipFactor_eq_neg_C_inv_mul_X_sub_C {ζ : ℂ} (hζ : ζ ≠ 0) :
    recipFactor ζ = -Polynomial.C ζ⁻¹ * (Polynomial.X - Polynomial.C ζ) := by
  rw [recipFactor, mul_sub, neg_mul, neg_mul, sub_neg_eq_add, ← Polynomial.C_mul,
    inv_mul_cancel₀ hζ, Polynomial.C_1]
  ring

/-- For `ζ ≠ 0`, `X - C ζ` divides `recipFactor ζ` (`\ref{lem:tft-rt-node-basic}`). -/
theorem X_sub_C_dvd_recipFactor {ζ : ℂ} (hζ : ζ ≠ 0) :
    (Polynomial.X - Polynomial.C ζ) ∣ recipFactor ζ := by
  refine ⟨-Polynomial.C ζ⁻¹, ?_⟩
  rw [recipFactor_eq_neg_C_inv_mul_X_sub_C hζ, mul_comm]

/-- Montgomery's reciprocal node polynomial `∏ j : Fin n, (1 - (z j)⁻¹ X)` associated to an
arbitrary `n`-tuple `z : Fin n → ℂ` (`\ref{def:tft-rt-node-poly}`). -/
noncomputable def recipNodePoly {n : ℕ} (z : Fin n → ℂ) : Polynomial ℂ :=
  ∏ j : Fin n, recipFactor (z j)

/-- On `0` nodes, `recipNodePoly` is `1` (`\ref{def:tft-rt-node-poly}`). -/
@[simp]
theorem recipNodePoly_empty (z : Fin 0 → ℂ) : recipNodePoly z = 1 := by simp [recipNodePoly]

/-- Head-tail factorization of `recipNodePoly` on `n + 1` nodes (`\ref{lem:tft-rt-node-basic}`). -/
theorem recipNodePoly_succ {n : ℕ} (z : Fin (n + 1) → ℂ) :
    recipNodePoly z = recipFactor (z 0) * recipNodePoly (Fin.tail z) := by
  rw [recipNodePoly, Fin.prod_univ_succ]
  rfl

/-- Permutation invariance of `recipNodePoly` (`\ref{lem:tft-rt-node-basic}`). -/
theorem recipNodePoly_comp_perm {n : ℕ} (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    recipNodePoly (z ∘ σ) = recipNodePoly z :=
  Equiv.prod_comp σ (fun j ↦ recipFactor (z j))

/-- Constant coefficient `(recipNodePoly z).coeff 0 = 1` (`\ref{lem:tft-rt-node-basic}`). -/
theorem coeff_zero_recipNodePoly {n : ℕ} (z : Fin n → ℂ) :
    (recipNodePoly z).coeff 0 = 1 := by
  rw [recipNodePoly, Polynomial.coeff_zero_prod]
  simp [coeff_recipFactor]

/-- `recipNodePoly z` is never the zero polynomial (`\ref{lem:tft-rt-node-basic}`). -/
theorem recipNodePoly_ne_zero {n : ℕ} (z : Fin n → ℂ) : recipNodePoly z ≠ 0 := by
  intro h
  have h0 : (recipNodePoly z).coeff 0 = 0 := by rw [h, Polynomial.coeff_zero]
  rw [coeff_zero_recipNodePoly] at h0
  exact one_ne_zero h0

/-- `recipNodePoly z` has `natDegree ≤ n` for every `z : Fin n → ℂ`
(`\ref{lem:tft-rt-node-basic}`). -/
theorem natDegree_recipNodePoly_le {n : ℕ} (z : Fin n → ℂ) :
    (recipNodePoly z).natDegree ≤ n := by
  rw [recipNodePoly]
  calc
    (∏ j : Fin n, recipFactor (z j)).natDegree
        ≤ ∑ j : Fin n, (recipFactor (z j)).natDegree :=
          Polynomial.natDegree_prod_le Finset.univ (fun j ↦ recipFactor (z j))
    _ ≤ ∑ _j : Fin n, 1 := Finset.sum_le_sum (fun j _ ↦ natDegree_recipFactor_le (z j))
    _ = n := by simp

/-- When all nodes `z j` are nonzero, `recipNodePoly z` has exact degree `n`
(`\ref{lem:tft-rt-node-basic}`). -/
theorem natDegree_recipNodePoly_eq {n : ℕ} (z : Fin n → ℂ) (hz : ∀ j : Fin n, z j ≠ 0) :
    (recipNodePoly z).natDegree = n := by
  rw [recipNodePoly, Polynomial.natDegree_prod _ _ (fun j _ ↦ recipFactor_ne_zero (z j))]
  simp [fun j ↦ natDegree_recipFactor_eq_one (hz j)]

private lemma coeff_mul_of_natDegree_le {P Q : Polynomial ℂ} {a b : ℕ}
    (ha : P.natDegree ≤ a) (hb : Q.natDegree ≤ b) :
    (P * Q).coeff (a + b) = P.coeff a * Q.coeff b := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (a, b) ?_ (fun habs ↦ (habs (Finset.mem_antidiagonal.mpr rfl)).elim)
  intro p hp hne
  rw [Finset.mem_antidiagonal] at hp
  rcases Nat.lt_or_ge a p.1 with hgt1 | hle1
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (ha.trans_lt hgt1), zero_mul]
  · have hgt2 : b < p.2 := by
      by_contra hle2
      push Not at hle2
      apply hne
      ext
      · omega
      · omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hb.trans_lt hgt2), mul_zero]

/-- Exact degree-`n` coefficient `(recipNodePoly z).coeff n = (-1) ^ n * ∏ j, (z j)⁻¹`
(`\ref{lem:tft-rt-node-basic}`). -/
theorem coeff_top_recipNodePoly {n : ℕ} (z : Fin n → ℂ) :
    (recipNodePoly z).coeff n = (-1 : ℂ) ^ n * ∏ j : Fin n, (z j)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [recipNodePoly_succ, mul_comm (recipFactor (z 0)),
      coeff_mul_of_natDegree_le (natDegree_recipNodePoly_le (Fin.tail z))
        (natDegree_recipFactor_le (z 0)),
      coeff_recipFactor, ih (Fin.tail z), Fin.prod_univ_succ, pow_succ']
    simp only [one_ne_zero, ↓reduceIte, Fin.tail_def]
    ring

/-- Pointwise evaluation formula for `recipNodePoly z` (`\ref{lem:tft-rt-node-basic}`). -/
theorem eval_recipNodePoly {n : ℕ} (z : Fin n → ℂ) (w : ℂ) :
    (recipNodePoly z).eval w = ∏ j : Fin n, (1 - (z j)⁻¹ * w) := by
  rw [recipNodePoly, Polynomial.eval_prod]
  simp only [eval_recipFactor]

/-- Node vanishing at a single nonzero node `z j ≠ 0`. -/
private lemma eval_recipNodePoly_of_ne_zero {n : ℕ} (z : Fin n → ℂ) {j : Fin n} (hj : z j ≠ 0) :
    (recipNodePoly z).eval (z j) = 0 := by
  rw [recipNodePoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (eval_recipFactor_self hj)

/-- When all nodes are nonzero, `recipNodePoly z` vanishes at every node `z j`
(`\ref{lem:tft-rt-node-basic}`). -/
theorem eval_recipNodePoly_self {n : ℕ} (z : Fin n → ℂ)
    (hz : ∀ j : Fin n, z j ≠ 0) (j : Fin n) :
    (recipNodePoly z).eval (z j) = 0 :=
  eval_recipNodePoly_of_ne_zero z (hz j)

/-! ### Section 2: Complete Homogeneous Reciprocal Symmetric Coefficients -/

/-- The degree-`r` complete homogeneous symmetric polynomial `h_r(z₀⁻¹, …, z_{n-1}⁻¹)` in the
reciprocal nodes, defined recursively on `(n, r)` (`\ref{def:tft-rt-homog-recip}`). -/
noncomputable def completeHomogRecip : ∀ {n : ℕ}, (Fin n → ℂ) → ℕ → ℂ
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | _ + 1, _, 0 => 1
  | _ + 1, z, r + 1 =>
      completeHomogRecip (Fin.tail z) (r + 1) + (z 0)⁻¹ * completeHomogRecip z r

/-- Positive-degree vanishing on `0` variables (`\ref{def:tft-rt-homog-recip}`). -/
@[simp]
theorem completeHomogRecip_zero_succ (z : Fin 0 → ℂ) (r : ℕ) :
    completeHomogRecip z (r + 1) = 0 := by rw [completeHomogRecip]

/-- Universal degree-zero normalization `completeHomogRecip z 0 = 1`
(`\ref{def:tft-rt-homog-recip}`). -/
@[simp]
theorem completeHomogRecip_zero_right {n : ℕ} (z : Fin n → ℂ) :
    completeHomogRecip z 0 = 1 := by
  cases n with
  | zero => rw [completeHomogRecip]
  | succ _ => rw [completeHomogRecip]

/-- Step recurrence peeling off `(z 0)⁻¹` (`\ref{def:tft-rt-homog-recip}`). -/
@[simp]
theorem completeHomogRecip_succ_succ {n : ℕ} (z : Fin (n + 1) → ℂ) (r : ℕ) :
    completeHomogRecip z (r + 1) =
      completeHomogRecip (Fin.tail z) (r + 1) + (z 0)⁻¹ * completeHomogRecip z r := by
  rw [completeHomogRecip]

/-- At degree `r = 1`, `completeHomogRecip z 1 = ∑ j, (z j)⁻¹`
(`\ref{prop:tft-rt-homog-identities}`). -/
theorem completeHomogRecip_one_right {n : ℕ} (z : Fin n → ℂ) :
    completeHomogRecip z 1 = ∑ j : Fin n, (z j)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [completeHomogRecip_succ_succ, completeHomogRecip_zero_right, mul_one, ih,
      Fin.sum_univ_succ, add_comm]
    rfl

/-- Closed form on `n = 1` node: `completeHomogRecip z r = (z 0)⁻¹ ^ r`
(`\ref{prop:tft-rt-homog-identities}`). -/
theorem completeHomogRecip_one (z : Fin 1 → ℂ) (r : ℕ) :
    completeHomogRecip z r = (z 0)⁻¹ ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [completeHomogRecip_succ_succ, completeHomogRecip_zero_succ, zero_add, ih, pow_succ']

/-- Convolution closed form on `n = 2` nodes (`\ref{prop:tft-rt-homog-identities}`). -/
theorem completeHomogRecip_two (z : Fin 2 → ℂ) (r : ℕ) :
    completeHomogRecip z r =
      ∑ k ∈ Finset.range (r + 1), (z 0)⁻¹ ^ k * (z 1)⁻¹ ^ (r - k) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have htail0 : Fin.tail z 0 = z 1 := rfl
    rw [completeHomogRecip_succ_succ, completeHomogRecip_one, htail0, ih, Finset.mul_sum,
      add_comm ((z 1)⁻¹ ^ (r + 1))]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero]
    refine congrArg (· + (z 1)⁻¹ ^ (r + 1)) (Finset.sum_congr rfl (fun k _ ↦ ?_))
    rw [Nat.succ_sub_succ_eq_sub, ← mul_assoc, ← pow_succ']

/-- Telescoping divided-difference identity on `n = 2` nodes
(`\ref{prop:tft-rt-homog-identities}`). -/
theorem mul_sub_completeHomogRecip_two (z : Fin 2 → ℂ) (r : ℕ) :
    ((z 0)⁻¹ - (z 1)⁻¹) * completeHomogRecip z r =
      (z 0)⁻¹ ^ (r + 1) - (z 1)⁻¹ ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [completeHomogRecip_succ_succ, completeHomogRecip_one, Fin.tail_def, mul_add,
      ← mul_assoc ((z 0)⁻¹ - (z 1)⁻¹), mul_comm ((z 0)⁻¹ - (z 1)⁻¹) (z 0)⁻¹, mul_assoc, ih]
    simp only [Fin.succ_zero_eq_one, pow_succ']
    ring

/-- Homogeneous reciprocal scaling of degree `-r` (`\ref{prop:tft-rt-homog-identities}`). -/
theorem completeHomogRecip_mul_const {n : ℕ} (z : Fin n → ℂ) (c : ℂ) (r : ℕ) :
    completeHomogRecip (fun j ↦ c * z j) r = c⁻¹ ^ r * completeHomogRecip z r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ _ => simp
  | succ n ih =>
    induction r with
    | zero => simp
    | succ r ihr =>
      have htail : Fin.tail (fun j : Fin (n + 1) ↦ c * z j) = fun j : Fin n ↦ c * Fin.tail z j :=
        rfl
      rw [completeHomogRecip_succ_succ, completeHomogRecip_succ_succ, htail, ih (Fin.tail z), ihr,
        mul_inv, pow_succ']
      ring

private lemma choose_add_succ_succ (r k : ℕ) :
    Nat.choose (r + 1 + (k + 1)) (k + 1) =
      Nat.choose (r + 1 + k) k + Nat.choose (r + (k + 1)) (k + 1) := by
  have h1 : r + 1 + (k + 1) = (r + k + 1) + 1 := by omega
  have h2 : r + 1 + k = r + k + 1 := by omega
  have h3 : r + (k + 1) = r + k + 1 := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ]

private lemma completeHomogRecip_const_succ {k : ℕ} (ζ : ℂ) (r : ℕ) :
    completeHomogRecip (fun _ : Fin (k + 1) ↦ ζ) r = (Nat.choose (r + k) k : ℂ) * ζ⁻¹ ^ r := by
  induction k generalizing r with
  | zero => rw [completeHomogRecip_one, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  | succ k ih =>
    induction r with
    | zero => simp
    | succ r ihr =>
      have htail : Fin.tail (fun _ : Fin (k + 2) ↦ ζ) = fun _ : Fin (k + 1) ↦ ζ := rfl
      rw [completeHomogRecip_succ_succ, htail, ih (r + 1), ihr, choose_add_succ_succ, Nat.cast_add,
        pow_succ']
      ring

/-- Closed form for `n > 0` identical nodes `fun _ : Fin n ↦ ζ`
(`\ref{prop:tft-rt-homog-identities}`). -/
theorem completeHomogRecip_const {n : ℕ} (hn : 0 < n) (ζ : ℂ) (r : ℕ) :
    completeHomogRecip (fun _ : Fin n ↦ ζ) r =
      (Nat.choose (r + n - 1) (n - 1) : ℂ) * ζ⁻¹ ^ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa using completeHomogRecip_const_succ ζ r

private lemma exists_pos_real_completeHomogRecip_succ {k : ℕ} (x : Fin (k + 1) → ℝ)
    (hx : ∀ j : Fin (k + 1), 0 < x j) (r : ℕ) :
    ∃ u : ℝ, 0 < u ∧ completeHomogRecip (fun j ↦ (x j : ℂ)) r = (u : ℂ) := by
  induction k generalizing r with
  | zero =>
    refine ⟨(x 0)⁻¹ ^ r, pow_pos (inv_pos.mpr (hx 0)) r, ?_⟩
    rw [completeHomogRecip_one]
    push_cast
    rfl
  | succ k ih =>
    induction r with
    | zero => exact ⟨1, zero_lt_one, by simp⟩
    | succ r ihr =>
      obtain ⟨u₁, hu₁_pos, hu₁_eq⟩ := ih (Fin.tail x) (fun j ↦ hx j.succ) (r + 1)
      obtain ⟨u₂, hu₂_pos, hu₂_eq⟩ := ihr
      have hx0 : 0 < x 0 := hx 0
      refine ⟨u₁ + (x 0)⁻¹ * u₂, by positivity, ?_⟩
      have htail_coe :
          Fin.tail (fun j : Fin (k + 2) ↦ (x j : ℂ)) =
            fun j : Fin (k + 1) ↦ (Fin.tail x j : ℂ) := rfl
      rw [completeHomogRecip_succ_succ, htail_coe, hu₁_eq, hu₂_eq]
      push_cast
      rfl

/-- For `0 < n` and strictly positive real nodes `x j > 0`, `completeHomogRecip` is nonzero at
every degree `r : ℕ` (`\ref{prop:tft-rt-homog-identities}`). -/
theorem completeHomogRecip_ne_zero_of_pos_real {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ j : Fin n, 0 < x j) (r : ℕ) :
    completeHomogRecip (fun j ↦ (x j : ℂ)) r ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨u, hu_pos, hu_eq⟩ := exists_pos_real_completeHomogRecip_succ x hx r
  rw [hu_eq]
  exact Complex.ofReal_ne_zero.mpr hu_pos.ne'

/-! ### Section 3: Truncated Reciprocal Series and Telescoping Cancellation -/

/-- Degree-`m` polynomial truncation `∑_{r=0}^m h_r(z₀⁻¹, …, z_{n-1}⁻¹) X^r` of the formal
power-series inverse of `recipNodePoly z` (`\ref{def:tft-rt-trunc-poly}`). -/
noncomputable def recipTruncPoly {n : ℕ} (z : Fin n → ℂ) (m : ℕ) : Polynomial ℂ :=
  ∑ r ∈ Finset.range (m + 1), Polynomial.C (completeHomogRecip z r) * Polynomial.X ^ r

/-- At truncation degree `m = 0`, `recipTruncPoly z 0 = 1` (`\ref{def:tft-rt-trunc-poly}`). -/
@[simp]
theorem recipTruncPoly_zero {n : ℕ} (z : Fin n → ℂ) : recipTruncPoly z 0 = 1 := by
  simp [recipTruncPoly]

/-- Step expansion of `recipTruncPoly` in `m` (`\ref{def:tft-rt-trunc-poly}`). -/
theorem recipTruncPoly_succ {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    recipTruncPoly z (m + 1) =
      recipTruncPoly z m +
        Polynomial.C (completeHomogRecip z (m + 1)) * Polynomial.X ^ (m + 1) := by
  rw [recipTruncPoly, Finset.sum_range_succ, ← recipTruncPoly]

/-- On `0` nodes, `recipTruncPoly z m = 1` for every `m : ℕ` (`\ref{def:tft-rt-trunc-poly}`). -/
theorem recipTruncPoly_empty (z : Fin 0 → ℂ) (m : ℕ) : recipTruncPoly z m = 1 := by
  induction m with
  | zero => exact recipTruncPoly_zero z
  | succ m ih =>
    rw [recipTruncPoly_succ, ih, completeHomogRecip_zero_succ, Polynomial.C_0, zero_mul, add_zero]

/-- Exact coefficient formula for `recipTruncPoly z m` (`\ref{thm:tft-rt-telescoping}`). -/
theorem coeff_recipTruncPoly {n : ℕ} (z : Fin n → ℂ) (m r : ℕ) :
    (recipTruncPoly z m).coeff r = if r ≤ m then completeHomogRecip z r else 0 := by
  rw [recipTruncPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

private lemma coeff_recipTruncPoly_of_le {n : ℕ} (z : Fin n → ℂ) {m r : ℕ} (hr : r ≤ m) :
    (recipTruncPoly z m).coeff r = completeHomogRecip z r := by
  simp [coeff_recipTruncPoly, hr]

private lemma coeff_recipTruncPoly_of_gt {n : ℕ} (z : Fin n → ℂ) {m r : ℕ} (hr : m < r) :
    (recipTruncPoly z m).coeff r = 0 := by
  simp [coeff_recipTruncPoly, not_le.mpr hr]

/-- Constant coefficient `(recipTruncPoly z m).coeff 0 = 1` (`\ref{thm:tft-rt-telescoping}`). -/
theorem coeff_zero_recipTruncPoly {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    (recipTruncPoly z m).coeff 0 = 1 := by
  rw [coeff_recipTruncPoly_of_le z (Nat.zero_le m), completeHomogRecip_zero_right]

/-- `recipTruncPoly z m` has `natDegree ≤ m` (`\ref{thm:tft-rt-telescoping}`). -/
theorem natDegree_recipTruncPoly_le {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    (recipTruncPoly z m).natDegree ≤ m :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun _ hr ↦ coeff_recipTruncPoly_of_gt z hr)

/-- `(recipNodePoly z * recipTruncPoly z m).coeff 0 = 1` (`\ref{thm:tft-rt-telescoping}`). -/
theorem coeff_zero_recipNode_mul_trunc {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    (recipNodePoly z * recipTruncPoly z m).coeff 0 = 1 := by
  rw [Polynomial.mul_coeff_zero, coeff_zero_recipNodePoly, coeff_zero_recipTruncPoly, one_mul]

/-- `(recipNodePoly z * recipTruncPoly z m).natDegree ≤ m + n` (`\ref{thm:tft-rt-telescoping}`). -/
theorem natDegree_recipNode_mul_trunc_le {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    (recipNodePoly z * recipTruncPoly z m).natDegree ≤ m + n :=
  Polynomial.natDegree_mul_le.trans
    ((Nat.add_le_add (natDegree_recipNodePoly_le z)
      (natDegree_recipTruncPoly_le z m)).trans_eq (Nat.add_comm n m))

private lemma coeff_recipFactor_mul_zero (ζ : ℂ) (P : Polynomial ℂ) :
    (recipFactor ζ * P).coeff 0 = P.coeff 0 := by
  rw [recipFactor, sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul_zero, mul_zero, sub_zero]

private lemma coeff_recipFactor_mul_succ (ζ : ℂ) (P : Polynomial ℂ) (r : ℕ) :
    (recipFactor ζ * P).coeff (r + 1) = P.coeff (r + 1) - ζ⁻¹ * P.coeff r := by
  rw [recipFactor, sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul]

/-- **Single-step telescoping cancellation**: multiplying `recipTruncPoly z m` by
`recipFactor (z 0)` reduces every coefficient of degree `s ≤ m` to
`recipTruncPoly (Fin.tail z) m` (`\ref{thm:tft-rt-telescoping}`). -/
theorem coeff_recipFactor_mul_recipTruncPoly {n : ℕ} (z : Fin (n + 1) → ℂ) (m s : ℕ)
    (hs : s ≤ m) :
    (recipFactor (z 0) * recipTruncPoly z m).coeff s =
      (recipTruncPoly (Fin.tail z) m).coeff s := by
  cases s with
  | zero => rw [coeff_recipFactor_mul_zero, coeff_zero_recipTruncPoly, coeff_zero_recipTruncPoly]
  | succ r =>
    rw [coeff_recipFactor_mul_succ, coeff_recipTruncPoly_of_le z hs,
      coeff_recipTruncPoly_of_le z (Nat.le_of_succ_le hs),
      coeff_recipTruncPoly_of_le (Fin.tail z) hs, completeHomogRecip_succ_succ]
    ring

/-- Exact polynomial identity for single-step reciprocal multiplication
(`\ref{thm:tft-rt-telescoping}`). -/
theorem recipFactor_mul_recipTruncPoly {n : ℕ} (z : Fin (n + 1) → ℂ) (m : ℕ) :
    recipFactor (z 0) * recipTruncPoly z m =
      recipTruncPoly (Fin.tail z) m -
        Polynomial.C ((z 0)⁻¹ * completeHomogRecip z m) * Polynomial.X ^ (m + 1) := by
  ext s
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
  rcases lt_trichotomy s (m + 1) with hlt | rfl | hgt
  · rw [coeff_recipFactor_mul_recipTruncPoly z m s (Nat.lt_succ_iff.mp hlt)]
    simp [hlt.ne]
  · rw [coeff_recipFactor_mul_succ, coeff_recipTruncPoly_of_gt z (Nat.lt_succ_self m),
      coeff_recipTruncPoly_of_le z (le_refl m),
      coeff_recipTruncPoly_of_gt (Fin.tail z) (Nat.lt_succ_self m)]
    simp
  · rw [coeff_recipTruncPoly_of_gt _ (Nat.lt_trans (Nat.lt_succ_self m) hgt)]
    have hdeg : (recipFactor (z 0) * recipTruncPoly z m).natDegree < s :=
      Polynomial.natDegree_mul_le.trans_lt
        (((Nat.add_le_add (natDegree_recipFactor_le (z 0))
          (natDegree_recipTruncPoly_le z m)).trans_eq (Nat.add_comm 1 m)).trans_lt hgt)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
    simp [hgt.ne']

/-- **Full telescoping cancellation**: for any `z : Fin n → ℂ` and `s ≤ m`,
`(recipNodePoly z * recipTruncPoly z m).coeff s = if s = 0 then 1 else 0`
(`\ref{thm:tft-rt-telescoping}`). -/
theorem coeff_recipNode_mul_trunc_eq_ite {n : ℕ} (z : Fin n → ℂ) (m s : ℕ) (hs : s ≤ m) :
    (recipNodePoly z * recipTruncPoly z m).coeff s = if s = 0 then 1 else 0 := by
  induction n with
  | zero => rw [recipNodePoly_empty, recipTruncPoly_empty, one_mul, Polynomial.coeff_one]
  | succ n ih =>
    have hprod :
        recipNodePoly z * recipTruncPoly z m =
          recipNodePoly (Fin.tail z) * (recipFactor (z 0) * recipTruncPoly z m) := by
      rw [recipNodePoly_succ]
      ring
    rw [hprod, recipFactor_mul_recipTruncPoly, mul_sub, Polynomial.coeff_sub]
    have hvanish :
        (recipNodePoly (Fin.tail z) *
            (Polynomial.C ((z 0)⁻¹ * completeHomogRecip z m) * Polynomial.X ^ (m + 1))).coeff s =
          0 := by
      have hassoc :
          recipNodePoly (Fin.tail z) *
              (Polynomial.C ((z 0)⁻¹ * completeHomogRecip z m) * Polynomial.X ^ (m + 1)) =
            (recipNodePoly (Fin.tail z) * Polynomial.C ((z 0)⁻¹ * completeHomogRecip z m)) *
              Polynomial.X ^ (m + 1) := by ring
      rw [hassoc, Polynomial.coeff_mul_X_pow']
      have hnot : ¬ m + 1 ≤ s := by omega
      simp [hnot]
    rw [hvanish, sub_zero, ih (Fin.tail z)]

/-- Uniqueness helper for truncated formal inverses with unit constant term. -/
private lemma coeff_eq_zero_of_mul_coeff_eq_zero {A D : Polynomial ℂ} (hA : A.coeff 0 = 1)
    {m : ℕ} (hAD : ∀ s ≤ m, (A * D).coeff s = 0) :
    ∀ s ≤ m, D.coeff s = 0 := by
  intro s hs
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    have hsum := hAD s hs
    rw [Polynomial.coeff_mul] at hsum
    have hsplit :
        ∑ p ∈ Finset.antidiagonal s, A.coeff p.1 * D.coeff p.2 = A.coeff 0 * D.coeff s := by
      refine Finset.sum_eq_single (0, s) ?_
        (fun habs ↦ (habs (Finset.mem_antidiagonal.mpr (zero_add s))).elim)
      intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      have hp2_lt : p.2 < s := by
        rcases eq_or_ne p.1 0 with hp0 | hp0
        · exfalso
          apply hne
          ext
          · exact hp0
          · omega
        · omega
      rw [ih p.2 hp2_lt (hp2_lt.le.trans hs), mul_zero]
    rw [hsplit, hA, one_mul] at hsum
    exact hsum

/-- Permutation invariance of `completeHomogRecip z r` (`\ref{thm:tft-rt-telescoping}`). -/
theorem completeHomogRecip_comp_perm {n : ℕ} (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (r : ℕ) :
    completeHomogRecip (z ∘ σ) r = completeHomogRecip z r := by
  have hvan :
      ∀ s ≤ r,
        (recipNodePoly z * (recipTruncPoly (z ∘ σ) r - recipTruncPoly z r)).coeff s = 0 := by
    intro s hs
    rw [mul_sub, Polynomial.coeff_sub, ← recipNodePoly_comp_perm z σ,
      coeff_recipNode_mul_trunc_eq_ite (z ∘ σ) r s hs, recipNodePoly_comp_perm z σ,
      coeff_recipNode_mul_trunc_eq_ite z r s hs, sub_self]
  have hzero :=
    coeff_eq_zero_of_mul_coeff_eq_zero (coeff_zero_recipNodePoly z) hvan r (le_refl r)
  rw [Polynomial.coeff_sub, coeff_recipTruncPoly_of_le (z ∘ σ) (le_refl r),
    coeff_recipTruncPoly_of_le z (le_refl r), sub_eq_zero] at hzero
  exact hzero

/-- Permutation invariance of `recipTruncPoly z m` (`\ref{thm:tft-rt-telescoping}`). -/
theorem recipTruncPoly_comp_perm {n : ℕ} (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (m : ℕ) :
    recipTruncPoly (z ∘ σ) m = recipTruncPoly z m := by
  simp only [recipTruncPoly, completeHomogRecip_comp_perm z σ]

/-! ### Section 4: Turán's Localized Filter Polynomial: Support, Interpolation & Step Recursion -/

/-- Turán's localized power-sum filter polynomial
`1 - recipNodePoly z * recipTruncPoly z m` (`\ref{def:tft-rt-filter-poly}`). -/
noncomputable def turanFilterPoly {n : ℕ} (z : Fin n → ℂ) (m : ℕ) : Polynomial ℂ :=
  1 - recipNodePoly z * recipTruncPoly z m

/-- Complementary factorization `1 - turanFilterPoly z m = recipNodePoly z * recipTruncPoly z m`
(`\ref{def:tft-rt-filter-poly}`). -/
theorem one_sub_turanFilterPoly {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    1 - turanFilterPoly z m = recipNodePoly z * recipTruncPoly z m := by
  rw [turanFilterPoly, sub_sub_cancel]

/-- On `0` nodes, `turanFilterPoly z m = 0` (`\ref{def:tft-rt-filter-poly}`). -/
@[simp]
theorem turanFilterPoly_empty (z : Fin 0 → ℂ) (m : ℕ) : turanFilterPoly z m = 0 := by
  rw [turanFilterPoly, recipNodePoly_empty, recipTruncPoly_empty, one_mul, sub_self]

/-- Permutation invariance of `turanFilterPoly z m` (`\ref{thm:tft-rt-filter-core}`). -/
theorem turanFilterPoly_comp_perm {n : ℕ} (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (m : ℕ) :
    turanFilterPoly (z ∘ σ) m = turanFilterPoly z m := by
  rw [turanFilterPoly, recipNodePoly_comp_perm, recipTruncPoly_comp_perm, ← turanFilterPoly]

/-- Inductive step recursion for `turanFilterPoly` (`\ref{thm:tft-rt-filter-core}`). -/
theorem turanFilterPoly_succ {n : ℕ} (z : Fin (n + 1) → ℂ) (m : ℕ) :
    turanFilterPoly z m =
      turanFilterPoly (Fin.tail z) m +
        Polynomial.C ((z 0)⁻¹ * completeHomogRecip z m) *
          recipNodePoly (Fin.tail z) * Polynomial.X ^ (m + 1) := by
  rw [turanFilterPoly, turanFilterPoly, recipNodePoly_succ]
  have hcomm :
      recipFactor (z 0) * recipNodePoly (Fin.tail z) * recipTruncPoly z m =
        recipNodePoly (Fin.tail z) * (recipFactor (z 0) * recipTruncPoly z m) := by ring
  rw [hcomm, recipFactor_mul_recipTruncPoly]
  ring

/-- Every coefficient of `turanFilterPoly z m` of degree `s ≤ m` vanishes
(`\ref{thm:tft-rt-filter-core}`). -/
theorem coeff_turanFilterPoly_of_le {n : ℕ} (z : Fin n → ℂ) {m s : ℕ} (hs : s ≤ m) :
    (turanFilterPoly z m).coeff s = 0 := by
  rw [turanFilterPoly, Polynomial.coeff_sub, Polynomial.coeff_one,
    coeff_recipNode_mul_trunc_eq_ite z m s hs, sub_self]

/-- Constant coefficient `(turanFilterPoly z m).coeff 0 = 0` (`\ref{thm:tft-rt-filter-core}`). -/
theorem coeff_zero_turanFilterPoly {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    (turanFilterPoly z m).coeff 0 = 0 :=
  coeff_turanFilterPoly_of_le z (Nat.zero_le m)

/-- For `0 < k`, `(turanFilterPoly z m).coeff k = -(recipNodePoly z * recipTruncPoly z m).coeff k`
(`\ref{thm:tft-rt-filter-core}`). -/
theorem coeff_turanFilterPoly_of_pos {n : ℕ} (z : Fin n → ℂ) (m : ℕ) {k : ℕ} (hk : 0 < k) :
    (turanFilterPoly z m).coeff k = -(recipNodePoly z * recipTruncPoly z m).coeff k := by
  rw [turanFilterPoly, Polynomial.coeff_sub, Polynomial.coeff_one]
  simp [hk.ne']

/-- Above degree `m + n`, every coefficient of `turanFilterPoly z m` vanishes
(`\ref{thm:tft-rt-filter-core}`). -/
theorem coeff_turanFilterPoly_of_gt {n : ℕ} (z : Fin n → ℂ) {m k : ℕ} (hk : m + n < k) :
    (turanFilterPoly z m).coeff k = 0 := by
  have hk_pos : 0 < k := by omega
  rw [coeff_turanFilterPoly_of_pos z m hk_pos, neg_eq_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    ((natDegree_recipNode_mul_trunc_le z m).trans_lt hk)

/-- `turanFilterPoly z m` has `natDegree ≤ m + n` (`\ref{thm:tft-rt-filter-core}`). -/
theorem natDegree_turanFilterPoly_le {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    (turanFilterPoly z m).natDegree ≤ m + n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact fun _ hk ↦ coeff_turanFilterPoly_of_gt z hk

/-- Exact top-degree coefficient `(turanFilterPoly z m).coeff (m + n)` for `0 < n`
(`\ref{thm:tft-rt-filter-core}`). -/
theorem coeff_top_turanFilterPoly {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (m : ℕ) :
    (turanFilterPoly z m).coeff (m + n) =
      -((-1 : ℂ) ^ n * (∏ j : Fin n, (z j)⁻¹) * completeHomogRecip z m) := by
  have hpos : 0 < m + n := by omega
  rw [coeff_turanFilterPoly_of_pos z m hpos, Nat.add_comm m n,
    coeff_mul_of_natDegree_le (natDegree_recipNodePoly_le z) (natDegree_recipTruncPoly_le z m),
    coeff_top_recipNodePoly, coeff_recipTruncPoly_of_le z (le_refl m)]

/-- Exact degree `m + n` of `turanFilterPoly z m` whenever `0 < n`, all nodes are nonzero, and
`completeHomogRecip z m ≠ 0` (`\ref{thm:tft-rt-filter-core}`). -/
theorem natDegree_turanFilterPoly_eq {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (hz : ∀ j : Fin n, z j ≠ 0) {m : ℕ} (hhom : completeHomogRecip z m ≠ 0) :
    (turanFilterPoly z m).natDegree = m + n := by
  refine le_antisymm (natDegree_turanFilterPoly_le z m) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_top_turanFilterPoly hn z m, neg_ne_zero]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) ?_) hhom
  exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ inv_ne_zero (hz j))

/-- **Support localization of `turanFilterPoly`**: every nonzero monomial exponent of
`turanFilterPoly z m` lies in `Finset.Icc (m + 1) (m + n)` (`\ref{thm:tft-rt-filter-core}`). -/
theorem support_turanFilterPoly_subset {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    ∀ k ∈ (turanFilterPoly z m).support, k ∈ Finset.Icc (m + 1) (m + n) := by
  intro k hk
  rw [Polynomial.mem_support_iff] at hk
  rw [Finset.mem_Icc]
  constructor
  · by_contra hlt
    push Not at hlt
    exact hk (coeff_turanFilterPoly_of_le z (Nat.lt_succ_iff.mp hlt))
  · by_contra hgt
    push Not at hgt
    exact hk (coeff_turanFilterPoly_of_gt z hgt)

/-- Explicit monomial expansion of `turanFilterPoly z m` over `Finset.Icc (m + 1) (m + n)`
(`\ref{thm:tft-rt-filter-core}`). -/
theorem turanFilterPoly_eq_sum_Icc {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    turanFilterPoly z m =
      ∑ k ∈ Finset.Icc (m + 1) (m + n),
        Polynomial.C ((turanFilterPoly z m).coeff k) * Polynomial.X ^ k := by
  conv_lhs => rw [(turanFilterPoly z m).as_sum_support_C_mul_X_pow]
  refine Finset.sum_subset (fun k hk ↦ support_turanFilterPoly_subset z m k hk) (fun k _ hnot ↦ ?_)
  rw [Polynomial.mem_support_iff, not_not] at hnot
  rw [hnot, Polynomial.C_0, zero_mul]

/-- Helper commuting `Polynomial.eval` with `Finset.sum`. -/
private lemma eval_finset_sum_eq {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (w : R) :
    (∑ i ∈ s, f i).eval w = ∑ i ∈ s, (f i).eval w := by
  rw [← Polynomial.coe_evalRingHom, map_sum]

/-- `turanFilterPoly z m` vanishes at `0` (`\ref{thm:tft-rt-filter-core}`). -/
theorem eval_turanFilterPoly_zero {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    (turanFilterPoly z m).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_turanFilterPoly]

/-- Single-node evaluation helper for `z j ≠ 0`. -/
private lemma eval_turanFilterPoly_of_ne_zero {n : ℕ} (z : Fin n → ℂ) (m : ℕ) {j : Fin n}
    (hj : z j ≠ 0) :
    (turanFilterPoly z m).eval (z j) = 1 := by
  rw [turanFilterPoly, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    eval_recipNodePoly_of_ne_zero z hj, zero_mul, sub_zero]

/-- **Unit node interpolation**: when all nodes are nonzero, `turanFilterPoly z m` evaluates to
`1` at every node `z j` (`\ref{thm:tft-rt-filter-core}`). -/
theorem eval_turanFilterPoly_self {n : ℕ} (z : Fin n → ℂ)
    (hz : ∀ j : Fin n, z j ≠ 0) (m : ℕ) (j : Fin n) :
    (turanFilterPoly z m).eval (z j) = 1 :=
  eval_turanFilterPoly_of_ne_zero z m (hz j)

/-- Pointwise evaluation of `turanFilterPoly z m` expanded over `Finset.Icc (m + 1) (m + n)`
(`\ref{thm:tft-rt-filter-core}`). -/
theorem eval_turanFilterPoly_eq_sum_Icc {n : ℕ} (z : Fin n → ℂ) (m : ℕ) (w : ℂ) :
    (turanFilterPoly z m).eval w =
      ∑ k ∈ Finset.Icc (m + 1) (m + n), (turanFilterPoly z m).coeff k * w ^ k := by
  conv_lhs => rw [turanFilterPoly_eq_sum_Icc z m]
  rw [eval_finset_sum_eq]
  exact Finset.sum_congr rfl (fun _ _ ↦ by simp)

/-- **Weighted power-sum localization identity**: for any weights `b : Fin n → ℂ` and nonzero
nodes `z : Fin n → ℂ`, `∑ j, b j` equals a linear combination of the localized power sums
`∑ j, b j * (z j) ^ k` over `k ∈ Finset.Icc (m + 1) (m + n)` (`\ref{thm:tft-rt-filter-core}`). -/
theorem sum_weights_eq_sum_Icc_power_sums {n : ℕ} (b z : Fin n → ℂ)
    (hz : ∀ j : Fin n, z j ≠ 0) (m : ℕ) :
    ∑ j : Fin n, b j =
      ∑ k ∈ Finset.Icc (m + 1) (m + n),
        (turanFilterPoly z m).coeff k * (∑ j : Fin n, b j * z j ^ k) := by
  have h1 : ∑ j : Fin n, b j = ∑ j : Fin n, b j * (turanFilterPoly z m).eval (z j) :=
    Finset.sum_congr rfl (fun j _ ↦ by rw [eval_turanFilterPoly_self z hz m j, mul_one])
  rw [h1]
  simp only [eval_turanFilterPoly_eq_sum_Icc, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl (fun _ _ ↦ by ring))

/-! ### Section 5: Stars-and-Bars Binomial Bounds and `ℓ¹` Coefficient Estimates -/

private lemma norm_completeHomogRecip_succ_le_choose {k : ℕ} (z : Fin (k + 1) → ℂ)
    (hz : ∀ j : Fin (k + 1), 1 ≤ ‖z j‖) (r : ℕ) :
    ‖completeHomogRecip z r‖ ≤ (Nat.choose (r + k) k : ℝ) := by
  induction k generalizing r with
  | zero =>
    rw [completeHomogRecip_one, norm_pow, norm_inv, add_zero, Nat.choose_zero_right, Nat.cast_one]
    exact pow_le_one₀ (inv_nonneg.mpr (norm_nonneg (z 0))) (inv_le_one_of_one_le₀ (hz 0))
  | succ k ih =>
    induction r with
    | zero => simp
    | succ r ihr =>
      have h1 := ih (Fin.tail z) (fun j ↦ hz j.succ) (r + 1)
      have hinv : ‖(z 0)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (hz 0)
      have h2 : ‖(z 0)⁻¹ * completeHomogRecip z r‖ ≤ (Nat.choose (r + (k + 1)) (k + 1) : ℝ) := by
        rw [norm_mul]
        exact (mul_le_mul hinv ihr (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [completeHomogRecip_succ_succ]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      rw [choose_add_succ_succ, Nat.cast_add]

/-- **Stars-and-bars binomial norm bound**: for `0 < n` and nodes satisfying `1 ≤ ‖z j‖` for all
`j`, `‖completeHomogRecip z r‖ ≤ ((r + n - 1).choose (n - 1) : ℝ)`
(`\ref{thm:tft-rt-stars-and-bars}`). -/
theorem norm_completeHomogRecip_le_choose {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) (r : ℕ) :
    ‖completeHomogRecip z r‖ ≤ (Nat.choose (r + n - 1) (n - 1) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa using norm_completeHomogRecip_succ_le_choose z hz r

/-- Sharpness of `norm_completeHomogRecip_le_choose` on the all-ones node tuple
(`\ref{thm:tft-rt-stars-and-bars}`). -/
theorem norm_completeHomogRecip_const_one {n : ℕ} (hn : 0 < n) (r : ℕ) :
    ‖completeHomogRecip (fun _ : Fin n ↦ (1 : ℂ)) r‖ =
      (Nat.choose (r + n - 1) (n - 1) : ℝ) := by
  rw [completeHomogRecip_const hn 1 r, inv_one, one_pow, mul_one, Complex.norm_natCast]

/-- Hockey-stick binomial identity `∑ r ≤ m, (r + k).choose k = (m + k + 1).choose (k + 1)`
(`\ref{cor:tft-rt-l1-filter-bound}`). -/
theorem sum_choose_add_eq_choose (m k : ℕ) :
    ∑ r ∈ Finset.range (m + 1), Nat.choose (r + k) k = Nat.choose (m + k + 1) (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : m + 1 + k + 1 = (m + k + 1) + 1 := by omega
    have h2 : m + 1 + k = m + k + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (m + k + 1) k, add_comm]

/-- `ℓ¹` norm bound on `recipTruncPoly z m` when `0 < n` and `∀ j, 1 ≤ ‖z j‖`
(`\ref{cor:tft-rt-l1-filter-bound}`). -/
theorem sum_norm_coeff_recipTruncPoly_le_choose {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), ‖(recipTruncPoly z m).coeff r‖ ≤
      (Nat.choose (m + n) n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h1 :
      ∑ r ∈ Finset.range (m + 1), ‖(recipTruncPoly z m).coeff r‖ =
        ∑ r ∈ Finset.range (m + 1), ‖completeHomogRecip z r‖ :=
    Finset.sum_congr rfl (fun r hr ↦ by
      rw [coeff_recipTruncPoly_of_le z (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))])
  rw [h1]
  refine (Finset.sum_le_sum (fun r _ ↦ norm_completeHomogRecip_succ_le_choose z hz r)).trans_eq ?_
  rw [← Nat.cast_sum, sum_choose_add_eq_choose, Nat.add_assoc]

/-- Elementary symmetric coefficient bound `‖(recipNodePoly z).coeff s‖ ≤ n.choose s` when
`∀ j, 1 ≤ ‖z j‖` (`\ref{cor:tft-rt-l1-filter-bound}`). -/
theorem norm_coeff_recipNodePoly_le_choose {n : ℕ} (z : Fin n → ℂ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) (s : ℕ) :
    ‖(recipNodePoly z).coeff s‖ ≤ (Nat.choose n s : ℝ) := by
  induction n generalizing s with
  | zero =>
    rw [recipNodePoly_empty, Polynomial.coeff_one]
    cases s with
    | zero => simp
    | succ _ => simp
  | succ n ih =>
    cases s with
    | zero => simp [coeff_zero_recipNodePoly]
    | succ r =>
      rw [recipNodePoly_succ, coeff_recipFactor_mul_succ]
      have h1 := ih (Fin.tail z) (fun j ↦ hz j.succ) (r + 1)
      have hinv : ‖(z 0)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (hz 0)
      have h2 : ‖(z 0)⁻¹ * (recipNodePoly (Fin.tail z)).coeff r‖ ≤ (Nat.choose n r : ℝ) := by
        rw [norm_mul]
        exact (mul_le_mul hinv (ih (Fin.tail z) (fun j ↦ hz j.succ) r)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      rw [Nat.choose_succ_succ, Nat.cast_add, add_comm]

/-- `ℓ¹` norm bound `∑ s ≤ n, ‖(recipNodePoly z).coeff s‖ ≤ 2 ^ n` when `∀ j, 1 ≤ ‖z j‖`
(`\ref{cor:tft-rt-l1-filter-bound}`). -/
theorem sum_norm_coeff_recipNodePoly_le_two_pow {n : ℕ} (z : Fin n → ℂ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ∑ s ∈ Finset.range (n + 1), ‖(recipNodePoly z).coeff s‖ ≤ (2 : ℝ) ^ n := by
  refine (Finset.sum_le_sum (fun s _ ↦ norm_coeff_recipNodePoly_le_choose z hz s)).trans_eq ?_
  rw [← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  rfl

private lemma sum_norm_coeff_mul_le {P Q : Polynomial ℂ} {a b : ℕ}
    (ha : P.natDegree ≤ a) (hb : Q.natDegree ≤ b) :
    ∑ k ∈ Finset.range (a + b + 1), ‖(P * Q).coeff k‖ ≤
      (∑ i ∈ Finset.range (a + 1), ‖P.coeff i‖) *
        (∑ j ∈ Finset.range (b + 1), ‖Q.coeff j‖) := by
  let B : Finset (ℕ × ℕ) := (Finset.range (a + b + 1)).biUnion Finset.antidiagonal
  let S : Finset (ℕ × ℕ) := Finset.range (a + 1) ×ˢ Finset.range (b + 1)
  have hterm :
      ∀ k : ℕ, ‖(P * Q).coeff k‖ ≤ ∑ p ∈ Finset.antidiagonal k, ‖P.coeff p.1‖ * ‖Q.coeff p.2‖ := by
    intro k
    rw [Polynomial.coeff_mul]
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum (fun p _ ↦ le_of_eq (norm_mul (P.coeff p.1) (Q.coeff p.2))))
  have hB_eq :
      ∑ p ∈ B, ‖P.coeff p.1‖ * ‖Q.coeff p.2‖ = ∑ p ∈ B ∩ S, ‖P.coeff p.1‖ * ‖Q.coeff p.2‖ := by
    refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
    intro p hpB hpnot
    have hpS : p ∉ S := fun hs ↦ hpnot (Finset.mem_inter.mpr ⟨hpB, hs⟩)
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or] at hpS
    rcases hpS with h1 | h2
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (ha.trans_lt (by omega)), norm_zero, zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hb.trans_lt (by omega)), norm_zero, mul_zero]
  calc
    ∑ k ∈ Finset.range (a + b + 1), ‖(P * Q).coeff k‖
        ≤ ∑ k ∈ Finset.range (a + b + 1),
            ∑ p ∈ Finset.antidiagonal k, ‖P.coeff p.1‖ * ‖Q.coeff p.2‖ :=
          Finset.sum_le_sum (fun k _ ↦ hterm k)
    _ = ∑ p ∈ B, ‖P.coeff p.1‖ * ‖Q.coeff p.2‖ := by
          rw [Finset.sum_biUnion]
          exact fun x _ y _ hxy ↦ Finset.disjoint_left.mpr (fun p hpx hpy ↦ hxy (by
            rw [Finset.mem_antidiagonal] at hpx hpy
            omega))
    _ = ∑ p ∈ B ∩ S, ‖P.coeff p.1‖ * ‖Q.coeff p.2‖ := hB_eq
    _ ≤ ∑ p ∈ S, ‖P.coeff p.1‖ * ‖Q.coeff p.2‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            (fun _ _ _ ↦ by positivity)
    _ = (∑ i ∈ Finset.range (a + 1), ‖P.coeff i‖) *
          (∑ j ∈ Finset.range (b + 1), ‖Q.coeff j‖) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']

/-- **Montgomery's `ℓ¹` coefficient bound for `turanFilterPoly`**: when `0 < n` and
`∀ j, 1 ≤ ‖z j‖`, `∑ k ∈ Icc (m + 1) (m + n), ‖(turanFilterPoly z m).coeff k‖ ≤
2 ^ n * (m + n).choose n` (`\ref{cor:tft-rt-l1-filter-bound}`). -/
theorem sum_norm_coeff_turanFilterPoly_le {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) (m : ℕ) :
    ∑ k ∈ Finset.Icc (m + 1) (m + n), ‖(turanFilterPoly z m).coeff k‖ ≤
      (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) := by
  have hsub : Finset.Icc (m + 1) (m + n) ⊆ Finset.range (n + m + 1) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  have heq :
      ∑ k ∈ Finset.Icc (m + 1) (m + n), ‖(turanFilterPoly z m).coeff k‖ =
        ∑ k ∈ Finset.Icc (m + 1) (m + n), ‖(recipNodePoly z * recipTruncPoly z m).coeff k‖ :=
    Finset.sum_congr rfl (fun k hk ↦ by
      have hk_pos : 0 < k := by
        rw [Finset.mem_Icc] at hk
        omega
      rw [coeff_turanFilterPoly_of_pos z m hk_pos, norm_neg])
  rw [heq]
  exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ norm_nonneg _)).trans
    (sum_norm_coeff_mul_le (natDegree_recipNodePoly_le z)
      (natDegree_recipTruncPoly_le z m))).trans
    (mul_le_mul (sum_norm_coeff_recipNodePoly_le_two_pow z hz)
      (sum_norm_coeff_recipTruncPoly_le_choose hn z hz m)
      (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)) (by positivity))

/-- Pointwise norm bound `‖(turanFilterPoly z m).coeff k‖ ≤ 2 ^ n * (m + n).choose n` when
`0 < n` and `∀ j, 1 ≤ ‖z j‖` (`\ref{cor:tft-rt-l1-filter-bound}`). -/
theorem norm_coeff_turanFilterPoly_le {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) (m k : ℕ) :
    ‖(turanFilterPoly z m).coeff k‖ ≤ (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) := by
  by_cases hmem : k ∈ Finset.Icc (m + 1) (m + n)
  · exact (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hmem).trans
      (sum_norm_coeff_turanFilterPoly_le hn z hz m)
  · have hzero : (turanFilterPoly z m).coeff k = 0 := by
      by_contra hne
      exact hmem (support_turanFilterPoly_subset z m k (Polynomial.mem_support_iff.mpr hne))
    rw [hzero, norm_zero]
    positivity

/-! ### Section 6: Divisibility and Hermite Multiplicity Osculation at Repeated Nodes -/

/-- **Origin divisibility**: `X ^ (m + 1) ∣ turanFilterPoly z m` for all node tuples `z`
(`\ref{thm:tft-rt-hermite-osculation}`). -/
theorem X_pow_succ_dvd_turanFilterPoly {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    Polynomial.X ^ (m + 1) ∣ turanFilterPoly z m :=
  Polynomial.X_pow_dvd_iff.mpr (fun _ hd ↦ coeff_turanFilterPoly_of_le z (Nat.lt_succ_iff.mp hd))

/-- Monic linear-factor product divisibility into `recipNodePoly z`
(`\ref{thm:tft-rt-hermite-osculation}`). -/
theorem prod_X_sub_C_dvd_recipNodePoly {n : ℕ} (z : Fin n → ℂ) (S : Finset (Fin n))
    (hS : ∀ j ∈ S, z j ≠ 0) :
    (∏ j ∈ S, (Polynomial.X - Polynomial.C (z j))) ∣ recipNodePoly z := by
  refine (Finset.prod_dvd_prod_of_dvd _ _ (fun j hj ↦ X_sub_C_dvd_recipFactor (hS j hj))).trans ?_
  rw [recipNodePoly, ← Finset.prod_sdiff (Finset.subset_univ S)]
  exact dvd_mul_left _ _

/-- **Multiplicity divisibility**: for any index subset `S : Finset (Fin n)` of nonzero nodes,
`(∏ j ∈ S, (X - C (z j))) ∣ (1 - turanFilterPoly z m)` (`\ref{thm:tft-rt-hermite-osculation}`). -/
theorem prod_X_sub_C_dvd_one_sub_turanFilterPoly {n : ℕ} (z : Fin n → ℂ) (m : ℕ)
    (S : Finset (Fin n)) (hS : ∀ j ∈ S, z j ≠ 0) :
    (∏ j ∈ S, (Polynomial.X - Polynomial.C (z j))) ∣ (1 - turanFilterPoly z m) := by
  rw [one_sub_turanFilterPoly]
  exact (prod_X_sub_C_dvd_recipNodePoly z S hS).trans (dvd_mul_right _ _)

/-- Full-product divisibility `(∏ j : Fin n, (X - C (z j))) ∣ (1 - turanFilterPoly z m)` when all
nodes are nonzero (`\ref{thm:tft-rt-hermite-osculation}`). -/
theorem prod_univ_X_sub_C_dvd_one_sub_turanFilterPoly {n : ℕ} (z : Fin n → ℂ)
    (hz : ∀ j : Fin n, z j ≠ 0) (m : ℕ) :
    (∏ j : Fin n, (Polynomial.X - Polynomial.C (z j))) ∣ (1 - turanFilterPoly z m) :=
  prod_X_sub_C_dvd_one_sub_turanFilterPoly z m Finset.univ (fun j _ ↦ hz j)

/-- Fiber-multiplicity divisibility `(X - C w) ^ μ ∣ (1 - turanFilterPoly z m)` for any `w ≠ 0`
(`\ref{thm:tft-rt-hermite-osculation}`). -/
theorem X_sub_C_pow_card_filter_dvd_one_sub_turanFilterPoly {n : ℕ} (z : Fin n → ℂ) (m : ℕ)
    {w : ℂ} (hw : w ≠ 0) :
    (Polynomial.X - Polynomial.C w) ^ (Finset.univ.filter (fun j : Fin n ↦ z j = w)).card ∣
      (1 - turanFilterPoly z m) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ z j = w)
  have hS : ∀ j ∈ S, z j ≠ 0 := fun j hj ↦ (Finset.mem_filter.mp hj).2 ▸ hw
  have hprod :
      ∏ j ∈ S, (Polynomial.X - Polynomial.C (z j)) = (Polynomial.X - Polynomial.C w) ^ S.card :=
    (Finset.prod_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2])).trans
      (Finset.prod_const _)
  rw [← hprod]
  exact prod_X_sub_C_dvd_one_sub_turanFilterPoly z m S hS

private lemma X_sub_C_pow_dvd_derivative {Q : Polynomial ℂ} {w : ℂ} {μ : ℕ}
    (hdvd : (Polynomial.X - Polynomial.C w) ^ (μ + 1) ∣ Q) :
    (Polynomial.X - Polynomial.C w) ^ μ ∣ Q.derivative := by
  obtain ⟨R, rfl⟩ := hdvd
  rw [Polynomial.derivative_mul]
  refine dvd_add ?_ ?_
  · rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one, mul_assoc]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [pow_succ, mul_assoc]
    exact dvd_mul_right _ _

/-- Iterated algebraic derivative vanishing from `(X - C w) ^ μ ∣ Q`
(`\ref{thm:tft-rt-hermite-osculation}`). -/
theorem eval_iterate_derivative_eq_zero_of_X_sub_C_pow_dvd {Q : Polynomial ℂ} {w : ℂ} {μ k : ℕ}
    (hdvd : (Polynomial.X - Polynomial.C w) ^ μ ∣ Q) (hk : k < μ) :
    (Polynomial.derivative^[k] Q).eval w = 0 := by
  induction k generalizing Q μ with
  | zero =>
    cases μ with
    | zero => omega
    | succ d =>
      obtain ⟨R, rfl⟩ := hdvd
      simp [pow_succ']
  | succ k ih =>
    cases μ with
    | zero => omega
    | succ d =>
      rw [Function.iterate_succ_apply]
      exact ih (X_sub_C_pow_dvd_derivative hdvd) (Nat.lt_of_succ_lt_succ hk)

/-- Iterated derivative vanishing of `turanFilterPoly z m` at `0` for all `k ≤ m`
(`\ref{thm:tft-rt-hermite-osculation}`). -/
theorem eval_iterate_derivative_turanFilterPoly_zero {n : ℕ} (z : Fin n → ℂ) (m : ℕ) {k : ℕ}
    (hk : k ≤ m) :
    (Polynomial.derivative^[k] (turanFilterPoly z m)).eval 0 = 0 :=
  eval_iterate_derivative_eq_zero_of_X_sub_C_pow_dvd
    (by simpa using X_pow_succ_dvd_turanFilterPoly z m) (Nat.lt_succ_of_le hk)

private lemma iterate_derivative_one_sub {k : ℕ} (hk : 0 < k) (P : Polynomial ℂ) :
    Polynomial.derivative^[k] (1 - P) = -Polynomial.derivative^[k] P := by
  cases k with
  | zero => omega
  | succ d =>
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih (Nat.succ_pos d), map_neg,
        ← Function.iterate_succ_apply' Polynomial.derivative (d + 1) P]

/-- **Hermite derivative vanishing of `turanFilterPoly`**: at any nonzero node `w ≠ 0` of
multiplicity `μ` in `z`, every derivative of order `1 ≤ k < μ` vanishes at `w`
(`\ref{thm:tft-rt-hermite-osculation}`). -/
theorem eval_iterate_derivative_turanFilterPoly_eq_zero_of_pos {n : ℕ} (z : Fin n → ℂ) (m : ℕ)
    {w : ℂ} (hw : w ≠ 0) {k : ℕ} (hk_pos : 0 < k)
    (hk : k < (Finset.univ.filter (fun j : Fin n ↦ z j = w)).card) :
    (Polynomial.derivative^[k] (turanFilterPoly z m)).eval w = 0 := by
  have hsub := eval_iterate_derivative_eq_zero_of_X_sub_C_pow_dvd
    (X_sub_C_pow_card_filter_dvd_one_sub_turanFilterPoly z m hw) hk
  rw [iterate_derivative_one_sub hk_pos, Polynomial.eval_neg, neg_eq_zero] at hsub
  exact hsub

/-! ### Section 7: Explicit Closed Forms and Concrete Numerical Witnesses -/

/-- Closed form of `recipNodePoly` on `n = 1` node (`\ref{prop:tft-rt-closed-forms}`). -/
theorem recipNodePoly_one (z : Fin 1 → ℂ) :
    recipNodePoly z = 1 - Polynomial.C (z 0)⁻¹ * Polynomial.X := by
  rw [recipNodePoly_succ, recipNodePoly_empty, mul_one, recipFactor]

/-- Closed form of `recipTruncPoly` on `n = 1` node (`\ref{prop:tft-rt-closed-forms}`). -/
theorem recipTruncPoly_one (z : Fin 1 → ℂ) (m : ℕ) :
    recipTruncPoly z m =
      ∑ r ∈ Finset.range (m + 1), Polynomial.C ((z 0)⁻¹ ^ r) * Polynomial.X ^ r := by
  simp only [recipTruncPoly, completeHomogRecip_one]

/-- **Single-node closed form (`n = 1`)**:
`turanFilterPoly z m = Polynomial.C ((z 0)⁻¹ ^ (m + 1)) * Polynomial.X ^ (m + 1)`
(`\ref{prop:tft-rt-closed-forms}`). -/
theorem turanFilterPoly_one (z : Fin 1 → ℂ) (m : ℕ) :
    turanFilterPoly z m = Polynomial.C ((z 0)⁻¹ ^ (m + 1)) * Polynomial.X ^ (m + 1) := by
  rw [turanFilterPoly_succ, turanFilterPoly_empty, recipNodePoly_empty, completeHomogRecip_one,
    zero_add, mul_one, ← pow_succ']

/-- Single-node degree and leading coefficient when `z 0 ≠ 0`
(`\ref{prop:tft-rt-closed-forms}`). -/
theorem natDegree_turanFilterPoly_one {z : Fin 1 → ℂ} (hz : z 0 ≠ 0) (m : ℕ) :
    (turanFilterPoly z m).natDegree = m + 1 ∧
      (turanFilterPoly z m).leadingCoeff = (z 0)⁻¹ ^ (m + 1) := by
  have hne : (z 0)⁻¹ ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (inv_ne_zero hz)
  rw [turanFilterPoly_one]
  exact ⟨Polynomial.natDegree_C_mul_X_pow (m + 1) _ hne,
    Polynomial.leadingCoeff_C_mul_X_pow _ (m + 1)⟩

/-- **Zero-gap closed form (`m = 0`)**: `turanFilterPoly z 0 = 1 - recipNodePoly z`
(`\ref{prop:tft-rt-closed-forms}`). -/
theorem turanFilterPoly_zero {n : ℕ} (z : Fin n → ℂ) :
    turanFilterPoly z 0 = 1 - recipNodePoly z := by
  rw [turanFilterPoly, recipTruncPoly_zero, mul_one]

/-- Explicit two-node closed form (`n = 2`, arbitrary `m : ℕ`)
(`\ref{prop:tft-rt-closed-forms}`). -/
theorem turanFilterPoly_two (z : Fin 2 → ℂ) (m : ℕ) :
    turanFilterPoly z m =
      Polynomial.C (completeHomogRecip z (m + 1)) * Polynomial.X ^ (m + 1) -
        Polynomial.C ((z 0)⁻¹ * (z 1)⁻¹ * completeHomogRecip z m) * Polynomial.X ^ (m + 2) := by
  rw [turanFilterPoly_succ, turanFilterPoly_one, recipNodePoly_one, completeHomogRecip_succ_succ,
    completeHomogRecip_one]
  simp only [Fin.tail_def, Fin.succ_zero_eq_one, map_add, map_mul, pow_succ]
  ring

/-- Two-node zero-gap closed form (`n = 2, m = 0`) (`\ref{prop:tft-rt-closed-forms}`). -/
theorem turanFilterPoly_two_zero (z : Fin 2 → ℂ) :
    turanFilterPoly z 0 =
      Polynomial.C ((z 0)⁻¹ + (z 1)⁻¹) * Polynomial.X -
        Polynomial.C ((z 0)⁻¹ * (z 1)⁻¹) * Polynomial.X ^ 2 := by
  rw [turanFilterPoly_two, completeHomogRecip_one_right, Fin.sum_univ_two,
    completeHomogRecip_zero_right, mul_one, zero_add, pow_one]

/-- Complete homogeneous reciprocal coefficients at `z = ![1, 1]`:
`completeHomogRecip ![1, 1] r = r + 1` (`\ref{ex:tft-rt-witnesses}`). -/
theorem completeHomogRecip_pair_one_one (r : ℕ) :
    completeHomogRecip ![(1 : ℂ), 1] r = (r + 1 : ℂ) := by
  have heq : (![(1 : ℂ), 1] : Fin 2 → ℂ) = fun _ : Fin 2 ↦ (1 : ℂ) := by
    ext j
    fin_cases j
    · rfl
    · rfl
  rw [heq, completeHomogRecip_const_succ 1 r, inv_one, one_pow, mul_one, Nat.choose_one_right,
    Nat.cast_add, Nat.cast_one]

/-- **Equal-node closed form at `z = ![1, 1]`**:
`turanFilterPoly ![1, 1] m = C (m + 2) * X ^ (m + 1) - C (m + 1) * X ^ (m + 2)`
(`\ref{ex:tft-rt-witnesses}`). -/
theorem turanFilterPoly_pair_one_one (m : ℕ) :
    turanFilterPoly ![(1 : ℂ), 1] m =
      Polynomial.C (m + 2 : ℂ) * Polynomial.X ^ (m + 1) -
        Polynomial.C (m + 1 : ℂ) * Polynomial.X ^ (m + 2) := by
  rw [turanFilterPoly_two, completeHomogRecip_pair_one_one (m + 1),
    completeHomogRecip_pair_one_one m]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, inv_one, one_mul]
  congr 2
  · push_cast
    ring_nf

/-- Osculation witness at `z = ![1, 1]` (`\ref{ex:tft-rt-witnesses}`). -/
theorem osculation_turanFilterPoly_pair_one_one (m : ℕ) :
    (turanFilterPoly ![(1 : ℂ), 1] m).eval 1 = 1 ∧
      (turanFilterPoly ![(1 : ℂ), 1] m).derivative.eval 1 = 0 := by
  refine ⟨eval_turanFilterPoly_of_ne_zero ![(1 : ℂ), 1] m (j := 0) one_ne_zero, ?_⟩
  have hfilt :
      Finset.univ.filter (fun j : Fin 2 ↦ (![(1 : ℂ), 1] : Fin 2 → ℂ) j = 1) = Finset.univ := by
    ext j
    fin_cases j
    · simp
    · simp
  have hcard :
      1 < (Finset.univ.filter (fun j : Fin 2 ↦ (![(1 : ℂ), 1] : Fin 2 → ℂ) j = 1)).card := by
    rw [hfilt, Finset.card_fin]
    omega
  simpa using eval_iterate_derivative_turanFilterPoly_eq_zero_of_pos ![(1 : ℂ), 1] m one_ne_zero
    Nat.one_pos hcard

/-- Concrete numerical witness (`n = 1`, `z = ![2]`, `m = 2`) (`\ref{ex:tft-rt-witnesses}`). -/
theorem turanFilterPoly_singleton_two_witness :
    turanFilterPoly ![(2 : ℂ)] 2 = Polynomial.C (1 / 8 : ℂ) * Polynomial.X ^ 3 := by
  rw [turanFilterPoly_one]
  congr 2
  norm_num

/-- Concrete distinct-node numerical witness (`n = 2`, `z = ![1, 2]`, `m = 1`)
(`\ref{ex:tft-rt-witnesses}`). -/
theorem turanFilterPoly_pair_one_two_witness :
    turanFilterPoly ![(1 : ℂ), 2] 1 =
        Polynomial.C (7 / 4 : ℂ) * Polynomial.X ^ 2 -
          Polynomial.C (3 / 4 : ℂ) * Polynomial.X ^ 3 ∧
      (turanFilterPoly ![(1 : ℂ), 2] 1).eval 1 = 1 ∧
      (turanFilterPoly ![(1 : ℂ), 2] 1).eval 2 = 1 := by
  refine ⟨?_, eval_turanFilterPoly_of_ne_zero ![(1 : ℂ), 2] 1 (j := 0) one_ne_zero,
    eval_turanFilterPoly_of_ne_zero ![(1 : ℂ), 2] 1 (j := 1) two_ne_zero⟩
  rw [turanFilterPoly_two]
  have h1 : completeHomogRecip ![(1 : ℂ), 2] 1 = (3 / 2 : ℂ) := by
    rw [completeHomogRecip_one_right, Fin.sum_univ_two]
    norm_num
  have h2 : completeHomogRecip ![(1 : ℂ), 2] 2 = (7 / 4 : ℂ) := by
    rw [completeHomogRecip_succ_succ, completeHomogRecip_one, Fin.tail_def, h1]
    norm_num
  rw [h1, h2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hc2 : (1 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (3 / 2 : ℂ) = 3 / 4 := by norm_num
  rw [hc2]

/-- Concrete repeated-node witness (`n = 2`, `z = ![1, 1]`, `m = 1`)
(`\ref{ex:tft-rt-witnesses}`). -/
theorem turanFilterPoly_pair_one_one_one_witness :
    turanFilterPoly ![(1 : ℂ), 1] 1 =
      Polynomial.C (3 : ℂ) * Polynomial.X ^ 2 - Polynomial.C (2 : ℂ) * Polynomial.X ^ 3 := by
  rw [turanFilterPoly_pair_one_one]
  norm_num

/-! ### Section 8: Minimal-Degree Sharpness via Rolle's Theorem -/

private lemma coeff_eq_zero_of_support_Icc {R : Type*} [Semiring R] {P : Polynomial R}
    {a b k : ℕ} (hsupp : ∀ r ∈ P.support, r ∈ Finset.Icc a b) (hk : k < a ∨ b < k) :
    P.coeff k = 0 := by
  by_contra hne
  have hmem := Finset.mem_Icc.mp (hsupp k (Polynomial.mem_support_iff.mpr hne))
  omega

/-- At `n = 1`, `Finset.Icc (m + 1) m` is empty, so no polynomial supported in it can evaluate to
`1` (`\ref{thm:tft-rt-minimal-degree}`). -/
theorem no_poly_support_subset_Icc_one_eval_eq_one (z : Fin 1 → ℂ) (m : ℕ)
    (P : Polynomial ℂ) (hsupp : ∀ k ∈ P.support, k ∈ Finset.Icc (m + 1) m) :
    P.eval (z 0) ≠ 1 := by
  have hP0 : P = 0 :=
    (fun h ↦ AddMonoidAlgebra.ext (DFunLike.ext _ _ h)) (fun k ↦ coeff_eq_zero_of_support_Icc
      hsupp (by omega))
  rw [hP0, Polynomial.eval_zero]
  exact zero_ne_one

private lemma exists_X_pow_mul_derivative_of_support_Icc (m d : ℕ) (P : Polynomial ℝ)
    (hsupp : ∀ k ∈ P.support, k ∈ Finset.Icc (m + 1) (m + d + 1)) :
    ∃ R : Polynomial ℝ, P.derivative = Polynomial.X ^ m * R ∧ R.natDegree ≤ d := by
  have hdvd : Polynomial.X ^ m ∣ P.derivative := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_derivative, coeff_eq_zero_of_support_Icc hsupp (by omega), zero_mul]
  obtain ⟨R, hR⟩ := hdvd
  refine ⟨R, hR, Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun s hs ↦ ?_)⟩
  rw [← Polynomial.coeff_X_pow_mul R m s, ← hR, Polynomial.coeff_derivative,
    coeff_eq_zero_of_support_Icc hsupp (by omega), zero_mul]

/-- **Minimal-degree sharpness over `ℝ`**: for `0 < n`, `m : ℕ`, and `n` distinct strictly
positive real nodes `x : Fin n → ℝ`, no real polynomial `P` supported in
`Finset.Icc (m + 1) (m + n - 1)` can satisfy `∀ j, P.eval (x j) = 1`
(`\ref{thm:tft-rt-minimal-degree}`). -/
theorem no_real_poly_support_subset_Icc_sub_one_eval_eq_one {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (hx_pos : ∀ j : Fin n, 0 < x j) (hx_inj : Function.Injective x)
    (m : ℕ) (P : Polynomial ℝ)
    (hsupp : ∀ k ∈ P.support, k ∈ Finset.Icc (m + 1) (m + n - 1)) :
    ¬ ∀ j : Fin n, P.eval (x j) = 1 := by
  intro heval
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  cases k with
  | zero =>
    have hP0 : P = 0
      :=
      (fun h ↦ AddMonoidAlgebra.ext (DFunLike.ext _ _ h)) (fun r ↦ coeff_eq_zero_of_support_Icc
        hsupp (by omega))
    have h01 := heval 0
    rw [hP0, Polynomial.eval_zero] at h01
    exact zero_ne_one h01
  | succ d =>
    have hbound_eq : m + (d + 2) - 1 = m + d + 1 := by omega
    have hsupp' : ∀ r ∈ P.support, r ∈ Finset.Icc (m + 1) (m + d + 1) := by
      simpa [hbound_eq] using hsupp
    let y : Fin (d + 2) → ℝ := x ∘ Tuple.sort x
    have hy_strict : StrictMono y :=
      (Tuple.monotone_sort x).strictMono_of_injective (hx_inj.comp (Tuple.sort x).injective)
    have hy_pos : ∀ i : Fin (d + 2), 0 < y i := fun i ↦ hx_pos (Tuple.sort x i)
    have hy_eval : ∀ i : Fin (d + 2), P.eval (y i) = 1 := fun i ↦ heval (Tuple.sort x i)
    have hrolle :
        ∀ i : Fin (d + 1),
          ∃ c : ℝ, y i.castSucc < c ∧ c < y i.succ ∧ P.derivative.eval c = 0 := by
      intro i
      have hlt : y i.castSucc < y i.succ := hy_strict Fin.castSucc_lt_succ
      have hcont : ContinuousOn (fun t : ℝ ↦ P.eval t) (Set.Icc (y i.castSucc) (y i.succ)) :=
        (continuous_iff_continuousAt.mpr (fun t ↦ (P.hasDerivAt t).continuousAt)).continuousOn
      have hsame : P.eval (y i.castSucc) = P.eval (y i.succ) := by rw [hy_eval, hy_eval]
      obtain ⟨c, hc_mem, hc_zero⟩ :=
        exists_hasDerivAt_eq_zero hlt hcont hsame (fun t _ ↦ P.hasDerivAt t)
      exact ⟨c, hc_mem.1, hc_mem.2, hc_zero⟩
    let ξ : Fin (d + 1) → ℝ := fun i ↦ Classical.choose (hrolle i)
    have hξ_spec :
        ∀ i : Fin (d + 1),
          y i.castSucc < ξ i ∧ ξ i < y i.succ ∧ P.derivative.eval (ξ i) = 0 :=
      fun i ↦ Classical.choose_spec (hrolle i)
    have hξ_strict : StrictMono ξ := fun i j hij ↦
      ((hξ_spec i).2.1.trans_le (hy_strict.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans
        (hξ_spec j).1
    obtain ⟨R, hR_eq, hR_deg⟩ := exists_X_pow_mul_derivative_of_support_Icc m d P hsupp'
    have hR_eval : ∀ i : Fin (d + 1), R.eval (ξ i) = 0 := by
      intro i
      have hpos_i : 0 < ξ i := (hy_pos i.castSucc).trans (hξ_spec i).1
      have hd := (hξ_spec i).2.2
      rw [hR_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hd
      exact (mul_eq_zero.mp hd).resolve_left (pow_ne_zero m hpos_i.ne')
    have hcard_lt : R.natDegree < Fintype.card (Fin (d + 1)) := by
      rw [Fintype.card_fin]
      omega
    have hR0 : R = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero R hξ_strict.injective hR_eval hcard_lt
    have hderiv0 : P.derivative = 0 := by rw [hR_eq, hR0, mul_zero]
    have hP0 : P = 0 := by
      ext r
      rw [Polynomial.coeff_zero]
      cases r with
      | zero => exact coeff_eq_zero_of_support_Icc hsupp' (by omega)
      | succ s =>
        have hd : P.derivative.coeff s = 0 := by rw [hderiv0, Polynomial.coeff_zero]
        rw [Polynomial.coeff_derivative] at hd
        have hc : ((s : ℝ) + 1) * P.coeff (s + 1) = 0 := by linarith
        have hs_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
        exact (mul_eq_zero.mp hc).resolve_left hs_pos.ne'
    have h01 := hy_eval 0
    rw [hP0, Polynomial.eval_zero] at h01
    exact zero_ne_one h01

private noncomputable def realPartPoly (P : Polynomial ℂ) : Polynomial ℝ :=
  ∑ k ∈ P.support, Polynomial.C (P.coeff k).re * Polynomial.X ^ k

private lemma eval_realPartPoly (P : Polynomial ℂ) (t : ℝ) :
    (realPartPoly P).eval t = (P.eval (t : ℂ)).re := by
  conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
  rw [realPartPoly, eval_finset_sum_eq, eval_finset_sum_eq, Complex.re_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ by simp [Complex.mul_re, ← Complex.ofReal_pow])

private lemma support_realPartPoly_subset (P : Polynomial ℂ) :
    (realPartPoly P).support ⊆ P.support := by
  intro k hk
  rw [Polynomial.mem_support_iff] at hk ⊢
  intro h0
  apply hk
  rw [realPartPoly, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero (fun r _ ↦ ?_)
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hkr
  · subst hkr
    rw [h0, Complex.zero_re]
  · rfl

/-- **Minimal-degree sharpness over `ℂ`**: for `0 < n`, `m : ℕ`, and `n` distinct strictly
positive real nodes `x : Fin n → ℝ`, no complex polynomial `P : Polynomial ℂ` supported in
`Finset.Icc (m + 1) (m + n - 1)` can evaluate to `1` at every `(x j : ℂ)`
(`\ref{thm:tft-rt-minimal-degree}`). -/
theorem no_poly_support_subset_Icc_sub_one_eval_eq_one {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (hx_pos : ∀ j : Fin n, 0 < x j) (hx_inj : Function.Injective x)
    (m : ℕ) (P : Polynomial ℂ)
    (hsupp : ∀ k ∈ P.support, k ∈ Finset.Icc (m + 1) (m + n - 1)) :
    ¬ ∀ j : Fin n, P.eval (x j : ℂ) = 1 := by
  intro heval
  refine no_real_poly_support_subset_Icc_sub_one_eval_eq_one hn x hx_pos hx_inj m
    (realPartPoly P) (fun k hk ↦ hsupp k (support_realPartPoly_subset P hk)) (fun j ↦ ?_)
  rw [eval_realPartPoly, heval j, Complex.one_re]

/-- Exact degree `m + n` of `turanFilterPoly` on any `n > 0` strictly positive real nodes
(`\ref{thm:tft-rt-minimal-degree}`). -/
theorem natDegree_turanFilterPoly_of_pos_real {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (hx_pos : ∀ j : Fin n, 0 < x j) (m : ℕ) :
    (turanFilterPoly (fun j ↦ (x j : ℂ)) m).natDegree = m + n :=
  natDegree_turanFilterPoly_eq hn (fun j ↦ (x j : ℂ))
    (fun j ↦ Complex.ofReal_ne_zero.mpr (hx_pos j).ne')
    (completeHomogRecip_ne_zero_of_pos_real hn x hx_pos m)

end TuranFirst
