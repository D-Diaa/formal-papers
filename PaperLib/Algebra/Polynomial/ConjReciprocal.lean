/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import TauCeti.Algebra.Polynomial.ConjReciprocal

import Mathlib.Algebra.Polynomial.Roots

/-!
# Algebraic Theory of Conjugate-Reciprocal Polynomials

This module extends `TauCeti.Algebra.Polynomial.ConjReciprocal` with the algebraic, differential,
and root-product theory of the real vector spaces `TauCeti.conjReciprocalPolynomials k` of
conjugate-reciprocal complex polynomials of degree at most `k`.

For a natural number `m`, a polynomial `p : ℂ[X]` belongs to `conjReciprocalPolynomials m` if and
only if its coefficients above `m` vanish and it obeys the functional equation
`z ^ m * conj (p.eval (conj z)⁻¹) = p.eval z` for all nonzero `z : ℂ`. From this characterization
follow multiplicative and exact-division closure across degrees, leading and constant coefficient
symmetry, root symmetry under inversion across the unit circle `z ↦ (conj z)⁻¹`, reality of
normalized evaluations on the unit circle, invariance under the first-order differential operator
`p ↦ i * (X * p' - (m / 2) * p)`, explicit low-degree descriptions in degrees `0`, `1`, and `2`
(including unit-circle linear factor bases and vanishing hyperplanes), and a root-product
constructor for even-degree conjugate-reciprocal polynomials.

## Main declarations

* `TauCeti.mem_conjReciprocalPolynomials_nat_iff_eval`,
  `TauCeti.natTrailingDegree_add_natDegree_eq_of_mem_conjReciprocalPolynomials`: functional-equation
  characterization and degree bounds for `conjReciprocalPolynomials m`.
* `TauCeti.mul_mem_conjReciprocalPolynomials`, `TauCeti.mem_conjReciprocalPolynomials_of_mul_eq`:
  multiplicative and exact-division closure across degrees.
* `TauCeti.coeff_top_of_mem_conjReciprocalPolynomials`,
  `TauCeti.monic_of_mem_conjReciprocalPolynomials_of_eval_zero_eq_one`,
  `TauCeti.eval_conj_inv_eq_zero_iff_of_mem_conjReciprocalPolynomials`: coefficient and root
  symmetry.
* `TauCeti.im_inv_pow_mul_eval_sq_eq_zero`, `TauCeti.im_inv_pow_mul_eval_eq_zero`: reality of
  normalized evaluations on the unit circle.
* `TauCeti.conjReciprocalDeriv`, `TauCeti.conjReciprocalDerivOp`: invariant differential operator
  `p ↦ i * (X * p' - (m / 2) * p)`.
* `TauCeti.evalZeroEquivOne`, `TauCeti.unitLinearFactor`, `TauCeti.unitLinearDual`,
  `TauCeti.conjReciprocalVanishing`, `TauCeti.evalZeroEquivTwoVanishing`: low-degree structure
  (`m = 0, 1, 2`), unit-circle linear-factor bases, and vanishing subspaces.
* `TauCeti.conjReciprocalQuad`, `TauCeti.conjReciprocalRootProd`: root-product constructor for
  `conjReciprocalPolynomials (2 * g)`.
-/

public section

namespace TauCeti

open Complex Module Polynomial
open scoped ComplexConjugate

private theorem real_smul_eq_C_mul (r : ℝ) (p : ℂ[X]) : r • p = C (r : ℂ) * p := by
  ext n; simp [Complex.real_smul]

private theorem eval_real_smul (r : ℝ) (p : ℂ[X]) (z : ℂ) :
    (r • p).eval z = (r : ℂ) * p.eval z := by
  rw [real_smul_eq_C_mul, eval_mul, eval_C]

/-! ### Degree bounds and functional-equation characterization -/

/-- Every polynomial in `conjReciprocalPolynomials m` has natural degree at most `m`. -/
theorem natDegree_le_of_mem_conjReciprocalPolynomials {m : ℕ} {p : ℂ[X]}
    (hp : p ∈ conjReciprocalPolynomials m) : p.natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦
    (mem_conjReciprocalPolynomials_iff.mp hp).1 n (by exact_mod_cast hn)

/-- Polynomial obtained by reflecting and conjugating the coefficients of `p` up to degree `m`. -/
private noncomputable def conjReflect (m : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (m + 1), C (conj (p.coeff (m - j))) * X ^ j

private theorem coeff_conjReflect {m : ℕ} {p : ℂ[X]} {n : ℕ} (hn : n ≤ m) :
    (conjReflect m p).coeff n = conj (p.coeff (m - n)) := by
  simp only [conjReflect, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    (fun j _ hjn ↦ ite_eq_right hjn.symm), ite_eq_left rfl]

private theorem eval_conjReflect {m : ℕ} {p : ℂ[X]} (hdeg : ∀ n : ℕ, m < n → p.coeff n = 0)
    {z : ℂ} (hz : z ≠ 0) :
    (conjReflect m p).eval z = z ^ m * conj (p.eval (conj z)⁻¹) := by
  have hpdeg : p.natDegree < m + 1 :=
    Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr hdeg)
  rw [conjReflect, eval_finsetSum, eval_eq_sum_range' hpdeg, map_sum, Finset.mul_sum,
    ← Finset.sum_range_reflect _ (m + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le him
  simp only [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, map_inv₀, conj_conj,
    Nat.add_sub_cancel_left, add_tsub_cancel_right]
  rw [pow_add, inv_pow]
  field_simp

/-- A conjugate-reciprocal polynomial of degree at most `m` satisfies the functional equation
`z ^ m * conj (p.eval (conj z)⁻¹) = p.eval z` for every nonzero `z : ℂ`. -/
theorem pow_mul_conj_eval_conj_inv_of_mem_conjReciprocalPolynomials {m : ℕ} {p : ℂ[X]}
    (hp : p ∈ conjReciprocalPolynomials m) {z : ℂ} (hz : z ≠ 0) :
    z ^ m * conj (p.eval (conj z)⁻¹) = p.eval z := by
  obtain ⟨hdeg, hsym⟩ := mem_conjReciprocalPolynomials_iff.mp hp
  have hdeg' : ∀ n : ℕ, m < n → p.coeff n = 0 := fun n hn ↦ hdeg n (by exact_mod_cast hn)
  rw [← eval_conjReflect hdeg' hz]
  congr 1
  ext n
  by_cases hn : n ≤ m
  · rw [coeff_conjReflect hn, hsym n (m - n) (by omega)]
  · simp only [conjReflect, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by have := Finset.mem_range.mp hj; omega),
      hdeg' n (Nat.lt_of_not_ge hn)]

/-- A complex polynomial `p` belongs to `conjReciprocalPolynomials m` if and only if all
coefficients above degree `m` vanish and `p` satisfies the functional equation
`z ^ m * conj (p.eval (conj z)⁻¹) = p.eval z` for all nonzero `z : ℂ`. -/
theorem mem_conjReciprocalPolynomials_nat_iff_eval {m : ℕ} {p : ℂ[X]} :
    p ∈ conjReciprocalPolynomials m ↔
      (∀ n : ℕ, m < n → p.coeff n = 0) ∧
        ∀ z : ℂ, z ≠ 0 → z ^ m * conj (p.eval (conj z)⁻¹) = p.eval z := by
  constructor
  · intro hp
    exact ⟨fun n hn ↦ (mem_conjReciprocalPolynomials_iff.mp hp).1 n (by exact_mod_cast hn),
      fun z hz ↦ pow_mul_conj_eval_conj_inv_of_mem_conjReciprocalPolynomials hp hz⟩
  · rintro ⟨hdeg, heval⟩
    have hinf : Set.Infinite {z : ℂ | (conjReflect m p).eval z = p.eval z} := by
      refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono fun z hz ↦ ?_
      have hz0 : z ≠ 0 := by simpa using hz
      change (conjReflect m p).eval z = p.eval z
      rw [eval_conjReflect hdeg hz0, heval z hz0]
    have hqp : conjReflect m p = p := Polynomial.eq_of_infinite_eval_eq _ _ hinf
    refine mem_conjReciprocalPolynomials_iff.mpr ⟨fun n hn ↦ hdeg n (by exact_mod_cast hn),
      fun i j hij ↦ ?_⟩
    have hi : i ≤ m := by omega
    have hmj : m - i = j := by omega
    conv_lhs => rw [← hqp, coeff_conjReflect hi, hmj]

/-- For a nonzero polynomial `p ∈ conjReciprocalPolynomials m`, the sum of its trailing degree and
natural degree equals `m`. -/
theorem natTrailingDegree_add_natDegree_eq_of_mem_conjReciprocalPolynomials {m : ℕ} {p : ℂ[X]}
    (hp : p ∈ conjReciprocalPolynomials m) (hp0 : p ≠ 0) :
    p.natTrailingDegree + p.natDegree = m := by
  obtain ⟨_, hsym⟩ := mem_conjReciprocalPolynomials_iff.mp hp
  have hd_le : p.natDegree ≤ m := natDegree_le_of_mem_conjReciprocalPolynomials hp
  have htd_le : p.natTrailingDegree ≤ m := le_trans (natTrailingDegree_le_natDegree p) hd_le
  have h1 : p.natTrailingDegree ≤ m - p.natDegree := by
    refine natTrailingDegree_le_of_ne_zero ?_
    rw [hsym (m - p.natDegree) p.natDegree (by omega)]
    exact (map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hp0)
  have h2 : m - p.natTrailingDegree ≤ p.natDegree := by
    refine le_natDegree_of_ne_zero ?_
    rw [hsym (m - p.natTrailingDegree) p.natTrailingDegree (by omega)]
    exact (map_ne_zero _).mpr (trailingCoeff_ne_zero.mpr hp0)
  omega

/-! ### Multiplicative and exact-division closure -/

/-- The product of polynomials in `conjReciprocalPolynomials k` and `conjReciprocalPolynomials l`
belongs to `conjReciprocalPolynomials (k + l)`. -/
theorem mul_mem_conjReciprocalPolynomials {k l : ℤ} {p q : ℂ[X]}
    (hp : p ∈ conjReciprocalPolynomials k) (hq : q ∈ conjReciprocalPolynomials l) :
    p * q ∈ conjReciprocalPolynomials (k + l) := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [conjReciprocalPolynomials_eq_bot hk, Submodule.mem_bot] at hp; simp [hp]
  rcases lt_or_ge l 0 with hl | hl
  · rw [conjReciprocalPolynomials_eq_bot hl, Submodule.mem_bot] at hq; simp [hq]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, l = n := ⟨l.toNat, by omega⟩
  rw [← Nat.cast_add, mem_conjReciprocalPolynomials_nat_iff_eval]
  refine ⟨fun d hd ↦ coeff_eq_zero_of_natDegree_lt ?_, fun z hz ↦ ?_⟩
  · exact lt_of_le_of_lt (natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_le_of_mem_conjReciprocalPolynomials hp)
        (natDegree_le_of_mem_conjReciprocalPolynomials hq))) hd
  · rw [eval_mul, map_mul, pow_add, mul_mul_mul_comm,
      pow_mul_conj_eval_conj_inv_of_mem_conjReciprocalPolynomials hp hz,
      pow_mul_conj_eval_conj_inv_of_mem_conjReciprocalPolynomials hq hz, eval_mul]

/-- A finite product of conjugate-reciprocal polynomials of degrees `d i` belongs to
`conjReciprocalPolynomials (∑ i ∈ s, d i)`. -/
theorem prod_mem_conjReciprocalPolynomials {ι : Type*} (s : Finset ι) (d : ι → ℤ) (f : ι → ℂ[X])
    (hf : ∀ i ∈ s, f i ∈ conjReciprocalPolynomials (d i)) :
    ∏ i ∈ s, f i ∈ conjReciprocalPolynomials (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, mem_conjReciprocalPolynomials_iff]
    refine ⟨fun n hn ↦ coeff_one.trans (ite_eq_right (by omega)), fun i j hij ↦ ?_⟩
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    simp [hi, hj]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_conjReciprocalPolynomials (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Exact division closure: if `p ∈ conjReciprocalPolynomials k`, `q ∈ conjReciprocalPolynomials l`
with `q ≠ 0`, and `p = q * r`, then `r ∈ conjReciprocalPolynomials (k - l)`. -/
theorem mem_conjReciprocalPolynomials_of_mul_eq {k l : ℤ} {p q r : ℂ[X]}
    (hp : p ∈ conjReciprocalPolynomials k) (hq : q ∈ conjReciprocalPolynomials l)
    (hq0 : q ≠ 0) (h : p = q * r) : r ∈ conjReciprocalPolynomials (k - l) := by
  by_cases hr0 : r = 0
  · simp [hr0]
  have hp0 : p ≠ 0 := h ▸ mul_ne_zero hq0 hr0
  have hk : 0 ≤ k := by_contra fun hk ↦
    hp0 ((Submodule.mem_bot ℝ).mp (conjReciprocalPolynomials_eq_bot (not_le.mp hk) ▸ hp))
  have hl : 0 ≤ l := by_contra fun hl ↦
    hq0 ((Submodule.mem_bot ℝ).mp (conjReciprocalPolynomials_eq_bot (not_le.mp hl) ▸ hq))
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, l = n := ⟨l.toNat, by omega⟩
  have hpm := natTrailingDegree_add_natDegree_eq_of_mem_conjReciprocalPolynomials hp hp0
  have hqn := natTrailingDegree_add_natDegree_eq_of_mem_conjReciprocalPolynomials hq hq0
  have hdeg_mul : p.natDegree = q.natDegree + r.natDegree := by rw [h, natDegree_mul hq0 hr0]
  have htdeg_mul : p.natTrailingDegree = q.natTrailingDegree + r.natTrailingDegree := by
    rw [h, natTrailingDegree_mul hq0 hr0]
  have hnm : n ≤ m := by omega
  have hr_van : ∀ d : ℕ, m - n < d → r.coeff d = 0 :=
    fun d hd ↦ coeff_eq_zero_of_natDegree_lt (by omega)
  let bad : Set ℂ := {0} ∪ (fun w : ℂ ↦ (conj w)⁻¹) '' {w : ℂ | q.eval w = 0}
  have hbad_fin : bad.Finite := (Set.finite_singleton (0 : ℂ)).union
    (((q.roots.toFinset.finite_toSet).subset fun w hw ↦ by
      change w ∈ q.roots.toFinset; rw [Multiset.mem_toFinset, mem_roots hq0]; exact hw).image _)
  have hinf : Set.Infinite {z : ℂ | (conjReflect (m - n) r).eval z = r.eval z} := by
    refine (Set.infinite_univ.sdiff hbad_fin).mono fun z hz ↦ ?_
    have hz0 : z ≠ 0 := fun h0 ↦ hz.2 (Or.inl h0)
    have hqz : q.eval (conj z)⁻¹ ≠ 0 := fun hq_eval ↦ hz.2 (Or.inr ⟨(conj z)⁻¹, hq_eval, by simp⟩)
    change (conjReflect (m - n) r).eval z = r.eval z
    rw [eval_conjReflect hr_van hz0]
    have hpe := pow_mul_conj_eval_conj_inv_of_mem_conjReciprocalPolynomials hp hz0
    have hqe := pow_mul_conj_eval_conj_inv_of_mem_conjReciprocalPolynomials hq hz0
    rw [h, eval_mul, eval_mul, map_mul] at hpe
    have hpow : z ^ m = z ^ n * z ^ (m - n) := by rw [← pow_add, Nat.add_sub_cancel' hnm]
    have hmul : z ^ n * conj (q.eval (conj z)⁻¹) * (z ^ (m - n) * conj (r.eval (conj z)⁻¹)) =
        z ^ n * conj (q.eval (conj z)⁻¹) * r.eval z := by
      calc
        z ^ n * conj (q.eval (conj z)⁻¹) * (z ^ (m - n) * conj (r.eval (conj z)⁻¹))
            = z ^ m * (conj (q.eval (conj z)⁻¹) * conj (r.eval (conj z)⁻¹)) := by rw [hpow]; ring
        _ = q.eval z * r.eval z := hpe
        _ = z ^ n * conj (q.eval (conj z)⁻¹) * r.eval z := by rw [hqe]
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n hz0) ((map_ne_zero _).mpr hqz)) hmul
  have hqr : conjReflect (m - n) r = r := Polynomial.eq_of_infinite_eval_eq _ _ hinf
  rw [← Nat.cast_sub hnm]
  refine mem_conjReciprocalPolynomials_iff.mpr ⟨fun d hd ↦ hr_van d (by exact_mod_cast hd),
    fun i j hij ↦ ?_⟩
  conv_lhs => rw [← hqr, coeff_conjReflect (by omega), show m - n - i = j by omega]

/-! ### Leading and constant coefficient symmetry, and root symmetry -/

/-- For `p ∈ conjReciprocalPolynomials m`, the degree-`m` coefficient is the complex conjugate of
the constant coefficient. -/
theorem coeff_top_of_mem_conjReciprocalPolynomials {m : ℕ} {p : ℂ[X]}
    (hp : p ∈ conjReciprocalPolynomials m) : p.coeff m = conj (p.coeff 0) :=
  (mem_conjReciprocalPolynomials_iff.mp hp).2 m 0 (by simp)

/-- If `p ∈ conjReciprocalPolynomials m` vanishes at `0`, then its degree-`m` coefficient is `0`. -/
theorem coeff_top_eq_zero_of_mem_conjReciprocalPolynomials_of_eval_zero_eq_zero {m : ℕ} {p : ℂ[X]}
    (hp : p ∈ conjReciprocalPolynomials m) (h0 : p.eval 0 = 0) : p.coeff m = 0 := by
  rw [coeff_top_of_mem_conjReciprocalPolynomials hp, coeff_zero_eq_eval_zero, h0, map_zero]

/-- If `p ∈ conjReciprocalPolynomials m` satisfies `p(0) ≠ 0`, then `p` has exact natural degree
`m`. -/
theorem natDegree_eq_of_mem_conjReciprocalPolynomials_of_eval_zero_ne_zero {m : ℕ} {p : ℂ[X]}
    (hp : p ∈ conjReciprocalPolynomials m) (h0 : p.eval 0 ≠ 0) : p.natDegree = m := by
  refine le_antisymm (natDegree_le_of_mem_conjReciprocalPolynomials hp) (le_natDegree_of_ne_zero ?_)
  rw [coeff_top_of_mem_conjReciprocalPolynomials hp, coeff_zero_eq_eval_zero]
  exact (map_ne_zero _).mpr h0

/-- If `p ∈ conjReciprocalPolynomials m` satisfies `p(0) ≠ 0`, then its leading coefficient equals
`conj (p.eval 0)`. -/
theorem leadingCoeff_of_mem_conjReciprocalPolynomials_of_eval_zero_ne_zero {m : ℕ} {p : ℂ[X]}
    (hp : p ∈ conjReciprocalPolynomials m) (h0 : p.eval 0 ≠ 0) :
    p.leadingCoeff = conj (p.eval 0) := by
  rw [Polynomial.leadingCoeff,
    natDegree_eq_of_mem_conjReciprocalPolynomials_of_eval_zero_ne_zero hp h0,
    coeff_top_of_mem_conjReciprocalPolynomials hp, coeff_zero_eq_eval_zero]

/-- If `p ∈ conjReciprocalPolynomials m` satisfies `p(0) = 1`, then `p` is monic. -/
theorem monic_of_mem_conjReciprocalPolynomials_of_eval_zero_eq_one {m : ℕ} {p : ℂ[X]}
    (hp : p ∈ conjReciprocalPolynomials m) (h0 : p.eval 0 = 1) : p.Monic := by
  have hne : p.eval 0 ≠ 0 := by rw [h0]; exact one_ne_zero
  rw [Polynomial.Monic,
    leadingCoeff_of_mem_conjReciprocalPolynomials_of_eval_zero_ne_zero hp hne, h0, map_one]

/-- The nonzero roots of a conjugate-reciprocal polynomial are invariant under inversion across the
unit circle `z ↦ (conj z)⁻¹`. -/
theorem eval_conj_inv_eq_zero_iff_of_mem_conjReciprocalPolynomials {k : ℤ} {p : ℂ[X]}
    (hp : p ∈ conjReciprocalPolynomials k) {z : ℂ} (hz : z ≠ 0) :
    p.eval (conj z)⁻¹ = 0 ↔ p.eval z = 0 := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [conjReciprocalPolynomials_eq_bot hk, Submodule.mem_bot] at hp; simp [hp]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, by omega⟩
  rw [← pow_mul_conj_eval_conj_inv_of_mem_conjReciprocalPolynomials hp hz]
  simp [pow_ne_zero m hz]

/-! ### Unit-circle reality -/

/-- If `p ∈ conjReciprocalPolynomials m` and `‖w‖ = 1`, then `(w ^ m)⁻¹ * p(w ^ 2)` is real. -/
theorem im_inv_pow_mul_eval_sq_eq_zero {m : ℕ} {p : ℂ[X]}
    (hp : p ∈ conjReciprocalPolynomials m) {w : ℂ} (hw : ‖w‖ = 1) :
    ((w ^ m)⁻¹ * p.eval (w ^ 2)).im = 0 := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hconj_w : conj w = w⁻¹ := (inv_eq_conj hw).symm
  have hw2_norm : ‖w ^ 2‖ = 1 := by simp [hw]
  have hconj_inv : (conj (w ^ 2))⁻¹ = w ^ 2 := by rw [← inv_eq_conj hw2_norm, inv_inv]
  have hfe := pow_mul_conj_eval_conj_inv_of_mem_conjReciprocalPolynomials hp (pow_ne_zero 2 hw0)
  rw [hconj_inv, show (w ^ 2) ^ m = w ^ m * w ^ m by ring] at hfe
  rw [← Complex.conj_eq_iff_im, map_mul, map_inv₀, map_pow, hconj_w, inv_pow, inv_inv]
  calc
    w ^ m * conj (p.eval (w ^ 2))
        = (w ^ m)⁻¹ * (w ^ m * w ^ m * conj (p.eval (w ^ 2))) := by field_simp [pow_ne_zero m hw0]
    _ = (w ^ m)⁻¹ * p.eval (w ^ 2) := by rw [hfe]

/-- If `p ∈ conjReciprocalPolynomials (2 * g)` and `‖z‖ = 1`, then `(z ^ g)⁻¹ * p(z)` is real. -/
theorem im_inv_pow_mul_eval_eq_zero {g : ℕ} {p : ℂ[X]}
    (hp : p ∈ conjReciprocalPolynomials (2 * g)) {z : ℂ} (hz : ‖z‖ = 1) :
    ((z ^ g)⁻¹ * p.eval z).im = 0 := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hconj_z : conj z = z⁻¹ := (inv_eq_conj hz).symm
  have hconj_inv : (conj z)⁻¹ = z := by rw [hconj_z, inv_inv]
  have hp' : p ∈ conjReciprocalPolynomials ((2 * g : ℕ) : ℤ) := by rw [Nat.cast_mul]; exact hp
  have hfe := pow_mul_conj_eval_conj_inv_of_mem_conjReciprocalPolynomials hp' hz0
  rw [hconj_inv, two_mul, pow_add] at hfe
  rw [← Complex.conj_eq_iff_im, map_mul, map_inv₀, map_pow, hconj_z, inv_pow, inv_inv]
  calc
    z ^ g * conj (p.eval z)
        = (z ^ g)⁻¹ * (z ^ g * z ^ g * conj (p.eval z)) := by field_simp [pow_ne_zero g hz0]
    _ = (z ^ g)⁻¹ * p.eval z := by rw [hfe]

/-! ### Invariant differential operator -/

/-- The `ℝ`-linear differential operator on `ℂ[X]` associated to degree `m`, sending
`p ↦ i * (X * p' - (m / 2) * p)`. It preserves `conjReciprocalPolynomials m`. -/
noncomputable def conjReciprocalDeriv (m : ℕ) : ℂ[X] →ₗ[ℝ] ℂ[X] where
  toFun p := C Complex.I * (X * p.derivative - C ((m : ℂ) / 2) * p)
  map_add' p q := by simp [derivative_add]; ring
  map_smul' r p := by
    simp only [RingHom.id_apply, real_smul_eq_C_mul, derivative_mul, derivative_C,
      zero_mul, zero_add]
    ring

@[simp]
theorem conjReciprocalDeriv_apply (m : ℕ) (p : ℂ[X]) :
    conjReciprocalDeriv m p = C Complex.I * (X * p.derivative - C ((m : ℂ) / 2) * p) := by rfl

/-- Coefficient formula for `conjReciprocalDeriv`: the `n`-th coefficient is
`i * (n - m / 2) * p.coeff n`. -/
theorem coeff_conjReciprocalDeriv (m : ℕ) (p : ℂ[X]) (n : ℕ) :
    (conjReciprocalDeriv m p).coeff n = Complex.I * ((n : ℂ) - (m : ℂ) / 2) * p.coeff n := by
  rw [conjReciprocalDeriv_apply, coeff_C_mul, coeff_sub, coeff_C_mul]
  cases n with
  | zero => simp; ring
  | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- Constant-term evaluation of `conjReciprocalDeriv m p`. -/
theorem conjReciprocalDeriv_eval_zero (m : ℕ) (p : ℂ[X]) :
    (conjReciprocalDeriv m p).eval 0 = -(Complex.I * ((m : ℂ) / 2)) * p.eval 0 := by
  rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_conjReciprocalDeriv]; simp

/-- The differential operator `conjReciprocalDeriv m` preserves `conjReciprocalPolynomials m`. -/
theorem conjReciprocalDeriv_mem {m : ℕ} {p : ℂ[X]} (hp : p ∈ conjReciprocalPolynomials m) :
    conjReciprocalDeriv m p ∈ conjReciprocalPolynomials m := by
  obtain ⟨hdeg, hsym⟩ := mem_conjReciprocalPolynomials_iff.mp hp
  refine mem_conjReciprocalPolynomials_iff.mpr ⟨fun n hn ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [coeff_conjReciprocalDeriv, hdeg n hn, mul_zero]
  · rw [coeff_conjReciprocalDeriv, coeff_conjReciprocalDeriv, map_mul, map_mul, conj_I, map_sub,
      map_div₀, map_natCast, map_natCast, map_ofNat, ← hsym i j hij]
    have hijC : (i : ℂ) + (j : ℂ) = (m : ℂ) := by exact_mod_cast hij
    linear_combination Complex.I * p.coeff i * hijC

/-- The restriction of `conjReciprocalDeriv m` as an `ℝ`-linear endomorphism of
`conjReciprocalPolynomials m`. -/
noncomputable def conjReciprocalDerivOp (m : ℕ) :
    conjReciprocalPolynomials m →ₗ[ℝ] conjReciprocalPolynomials m where
  toFun p := ⟨conjReciprocalDeriv m p, conjReciprocalDeriv_mem p.2⟩
  map_add' p q := Subtype.ext (map_add (conjReciprocalDeriv m) (p : ℂ[X]) (q : ℂ[X]))
  map_smul' r p := Subtype.ext (map_smul (conjReciprocalDeriv m) r (p : ℂ[X]))

@[simp]
theorem conjReciprocalDerivOp_apply (m : ℕ) (p : conjReciprocalPolynomials m) :
    (conjReciprocalDerivOp m p : ℂ[X]) = conjReciprocalDeriv m p := by rfl

/-- In degree `0`, the invariant derivative operator `conjReciprocalDerivOp 0` vanishes
identically. -/
theorem conjReciprocalDerivOp_zero_eq_zero : conjReciprocalDerivOp 0 = 0 := by
  ext p n
  simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero, coeff_zero, conjReciprocalDerivOp_apply,
    coeff_conjReciprocalDeriv]
  rcases n with _ | k
  · simp
  · have h0 := (mem_conjReciprocalPolynomials_iff.mp p.2).1 (k + 1) (by omega)
    simp [h0]

/-! ### Low-degree characterizations (`m = 0, 1`) and unit-circle linear factors -/

/-- A complex polynomial lies in `conjReciprocalPolynomials 0` if and only if it is a real
constant. -/
theorem mem_conjReciprocalPolynomials_zero_iff {p : ℂ[X]} :
    p ∈ conjReciprocalPolynomials 0 ↔ ∃ r : ℝ, p = C (r : ℂ) := by
  constructor
  · intro hp
    obtain ⟨hdeg, hsym⟩ := mem_conjReciprocalPolynomials_iff.mp hp
    refine ⟨(p.coeff 0).re, ?_⟩
    have hre : ((p.coeff 0).re : ℂ) = p.coeff 0 :=
      conj_eq_iff_re.mp (hsym 0 0 (by simp)).symm
    ext n
    rcases n with _ | k
    · simp [hre]
    · rw [hdeg (k + 1) (by omega), coeff_C_of_ne_zero k.succ_ne_zero]
  · rintro ⟨r, rfl⟩
    refine mem_conjReciprocalPolynomials_iff.mpr ⟨fun n hn ↦ coeff_C_of_ne_zero (by omega),
      fun i j hij ↦ ?_⟩
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    simp [hi, hj]

/-- A complex polynomial lies in `conjReciprocalPolynomials 1` if and only if it has the form
`C c + C (conj c) * X` for some `c : ℂ`. -/
theorem mem_conjReciprocalPolynomials_one_iff {p : ℂ[X]} :
    p ∈ conjReciprocalPolynomials 1 ↔ ∃ c : ℂ, p = C c + C (conj c) * X := by
  constructor
  · intro hp
    obtain ⟨hdeg, hsym⟩ := mem_conjReciprocalPolynomials_iff.mp hp
    refine ⟨p.coeff 0, ?_⟩
    ext n
    rcases n with _ | _ | k
    · simp
    · simp [hsym 1 0 (by simp)]
    · rw [hdeg (k + 2) (by omega)]; simp
  · rintro ⟨c, rfl⟩
    refine mem_conjReciprocalPolynomials_iff.mpr ⟨fun n hn ↦ ?_, fun i j hij ↦ ?_⟩
    · rcases n with _ | _ | k
      · omega
      · omega
      · simp
    · have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Evaluation at `0` is an `ℝ`-linear isomorphism from `conjReciprocalPolynomials 1` onto `ℂ`,
with inverse `c ↦ C c + C (conj c) * X`. -/
noncomputable def evalZeroEquivOne : conjReciprocalPolynomials 1 ≃ₗ[ℝ] ℂ where
  toFun b := (b : ℂ[X]).eval 0
  map_add' b₁ b₂ := by simp
  map_smul' r b := by simp [eval_real_smul, real_smul]
  invFun c := ⟨C c + C (conj c) * X, mem_conjReciprocalPolynomials_one_iff.mpr ⟨c, rfl⟩⟩
  left_inv b := by
    obtain ⟨c, hc⟩ := mem_conjReciprocalPolynomials_one_iff.mp b.2
    exact Subtype.ext (by simp [hc])
  right_inv c := by simp

@[simp]
theorem evalZeroEquivOne_apply (b : conjReciprocalPolynomials 1) :
    evalZeroEquivOne b = (b : ℂ[X]).eval 0 := by rfl

@[simp]
theorem evalZeroEquivOne_symm_apply (c : ℂ) :
    (evalZeroEquivOne.symm c : ℂ[X]) = C c + C (conj c) * X := by rfl

/-- The linear conjugate-reciprocal factor `i * w⁻¹ * (X - w ^ 2)` vanishing at `w ^ 2`. -/
noncomputable def unitLinearFactor (w : ℂ) : ℂ[X] :=
  C (Complex.I * w⁻¹) * (X - C (w ^ 2))

/-- Definitional formula for `unitLinearFactor`. -/
theorem unitLinearFactor_def (w : ℂ) :
    unitLinearFactor w = C (Complex.I * w⁻¹) * (X - C (w ^ 2)) := by rfl

@[simp]
theorem eval_unitLinearFactor (w z : ℂ) :
    (unitLinearFactor w).eval z = Complex.I * w⁻¹ * (z - w ^ 2) := by
  simp [unitLinearFactor]

/-- `unitLinearFactor w` vanishes at `w ^ 2`. -/
theorem unitLinearFactor_eval_sq (w : ℂ) : (unitLinearFactor w).eval (w ^ 2) = 0 := by simp

/-- Value of `unitLinearFactor w` at `0` for `w ≠ 0`. -/
theorem unitLinearFactor_eval_zero {w : ℂ} (hw : w ≠ 0) :
    (unitLinearFactor w).eval 0 = -(Complex.I * w) := by
  rw [eval_unitLinearFactor]; field_simp; ring

/-- For `‖w‖ = 1`, `unitLinearFactor w` belongs to `conjReciprocalPolynomials 1`. -/
theorem unitLinearFactor_mem {w : ℂ} (hw : ‖w‖ = 1) :
    unitLinearFactor w ∈ conjReciprocalPolynomials 1 := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hconj : conj w = w⁻¹ := (inv_eq_conj hw).symm
  refine mem_conjReciprocalPolynomials_one_iff.mpr ⟨-(Complex.I * w), ?_⟩
  rw [unitLinearFactor_def, mul_sub, ← C_mul,
    show Complex.I * w⁻¹ * w ^ 2 = Complex.I * w by field_simp]
  simp only [map_neg, map_mul, conj_I, hconj, neg_mul, neg_neg]
  ring

/-- The complementary linear conjugate-reciprocal factor `w⁻¹ * (X + w ^ 2)` dual to
`unitLinearFactor w`. -/
noncomputable def unitLinearDual (w : ℂ) : ℂ[X] :=
  C w⁻¹ * (X + C (w ^ 2))

/-- Definitional formula for `unitLinearDual`. -/
theorem unitLinearDual_def (w : ℂ) : unitLinearDual w = C w⁻¹ * (X + C (w ^ 2)) := by rfl

@[simp]
theorem eval_unitLinearDual (w z : ℂ) :
    (unitLinearDual w).eval z = w⁻¹ * (z + w ^ 2) := by
  simp [unitLinearDual]

/-- Value of `unitLinearDual w` at `w ^ 2` for `w ≠ 0`. -/
theorem unitLinearDual_eval_sq {w : ℂ} (hw : w ≠ 0) :
    (unitLinearDual w).eval (w ^ 2) = 2 * w := by
  rw [eval_unitLinearDual]; field_simp; ring

/-- Value of `unitLinearDual w` at `0` for `w ≠ 0`. -/
theorem unitLinearDual_eval_zero {w : ℂ} (hw : w ≠ 0) : (unitLinearDual w).eval 0 = w := by
  rw [eval_unitLinearDual]; field_simp; ring

/-- For `‖w‖ = 1`, `unitLinearDual w` belongs to `conjReciprocalPolynomials 1`. -/
theorem unitLinearDual_mem {w : ℂ} (hw : ‖w‖ = 1) :
    unitLinearDual w ∈ conjReciprocalPolynomials 1 := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hconj : conj w = w⁻¹ := (inv_eq_conj hw).symm
  refine mem_conjReciprocalPolynomials_one_iff.mpr ⟨w, ?_⟩
  rw [unitLinearDual_def, mul_add, ← C_mul, hconj, show w⁻¹ * w ^ 2 = w by field_simp, add_comm]

/-- For `‖w‖ = 1`, `unitLinearFactor w` and `unitLinearDual w` are `ℝ`-linearly independent. -/
theorem linearIndependent_unitLinearFactor_unitLinearDual {w : ℂ} (hw : ‖w‖ = 1) :
    LinearIndependent ℝ ![unitLinearFactor w, unitLinearDual w] := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hev := congrArg (Polynomial.eval (0 : ℂ)) hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, eval_add, eval_real_smul,
    eval_zero, unitLinearFactor_eval_zero hw0, unitLinearDual_eval_zero hw0] at hev
  have hfac : ((g 1 : ℂ) - (g 0 : ℂ) * Complex.I) * w = 0 := by linear_combination hev
  have h0 : (g 1 : ℂ) - (g 0 : ℂ) * Complex.I = 0 := (mul_eq_zero.mp hfac).resolve_right hw0
  intro i
  fin_cases i
  · simpa using congrArg Complex.im h0
  · simpa using congrArg Complex.re h0

/-- For `‖w‖ = 1`, `unitLinearFactor w` and `unitLinearDual w` span `conjReciprocalPolynomials 1`
over `ℝ`. -/
theorem span_unitLinearFactor_unitLinearDual {w : ℂ} (hw : ‖w‖ = 1) :
    Submodule.span ℝ ({unitLinearFactor w, unitLinearDual w} : Set ℂ[X]) =
      conjReciprocalPolynomials 1 := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro p (rfl | rfl)
    · exact unitLinearFactor_mem hw
    · exact unitLinearDual_mem hw
  · intro p hp
    let a : ℝ := -(p.eval 0 * w⁻¹).im
    let b : ℝ := (p.eval 0 * w⁻¹).re
    let q : ℂ[X] := a • unitLinearFactor w + b • unitLinearDual w
    have hq_mem : q ∈ conjReciprocalPolynomials 1 :=
      Submodule.add_mem _ (Submodule.smul_mem _ a (unitLinearFactor_mem hw))
        (Submodule.smul_mem _ b (unitLinearDual_mem hw))
    have hq_eval : q.eval 0 = p.eval 0 := by
      simp only [q, eval_add, eval_real_smul, unitLinearFactor_eval_zero hw0,
        unitLinearDual_eval_zero hw0]
      have hreim : ((b : ℂ) + (-(a : ℂ)) * Complex.I) = p.eval 0 * w⁻¹ := by
        simp only [a, b, Complex.ofReal_neg, neg_neg]; exact Complex.re_add_im (p.eval 0 * w⁻¹)
      calc
        (a : ℂ) * -(Complex.I * w) + (b : ℂ) * w = ((b : ℂ) + (-(a : ℂ)) * Complex.I) * w := by ring
        _ = p.eval 0 * w⁻¹ * w := by rw [hreim]
        _ = p.eval 0 := by field_simp
    have hqp : q = p := congrArg Subtype.val
      (evalZeroEquivOne.injective (a₁ := ⟨q, hq_mem⟩) (a₂ := ⟨p, hp⟩) hq_eval)
    rw [← hqp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- A polynomial in `conjReciprocalPolynomials 1` vanishing at `w ^ 2` (with `‖w‖ = 1`) is a real
multiple of `unitLinearFactor w`. -/
theorem eq_smul_unitLinearFactor_of_eval_sq_eq_zero {w : ℂ} (hw : ‖w‖ = 1) {p : ℂ[X]}
    (hp : p ∈ conjReciprocalPolynomials 1) (h0 : p.eval (w ^ 2) = 0) :
    ∃ r : ℝ, p = r • unitLinearFactor w := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hmem : p ∈ Submodule.span ℝ ({unitLinearFactor w, unitLinearDual w} : Set ℂ[X]) := by
    rw [span_unitLinearFactor_unitLinearDual hw]; exact hp
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
  have hev := congrArg (Polynomial.eval (w ^ 2)) hab
  rw [eval_add, eval_real_smul, eval_real_smul, unitLinearFactor_eval_sq,
    unitLinearDual_eval_sq hw0, mul_zero, zero_add, h0] at hev
  have hb : b = 0 :=
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hev).resolve_right (mul_ne_zero two_ne_zero hw0))
  exact ⟨a, by rw [← hab, hb, zero_smul, add_zero]⟩

/-! ### Degree-`2` characterization and vanishing subspaces -/

/-- A complex polynomial lies in `conjReciprocalPolynomials 2` if and only if it has the form
`C c + C (r : ℂ) * X + C (conj c) * X ^ 2` for some `c : ℂ` and `r : ℝ`. -/
theorem mem_conjReciprocalPolynomials_two_iff {p : ℂ[X]} :
    p ∈ conjReciprocalPolynomials 2 ↔
      ∃ (c : ℂ) (r : ℝ), p = C c + C (r : ℂ) * X + C (conj c) * X ^ 2 := by
  constructor
  · intro hp
    obtain ⟨hdeg, hsym⟩ := mem_conjReciprocalPolynomials_iff.mp hp
    refine ⟨p.coeff 0, (p.coeff 1).re, ?_⟩
    have h1 : ((p.coeff 1).re : ℂ) = p.coeff 1 :=
      conj_eq_iff_re.mp (hsym 1 1 (by norm_num)).symm
    ext n
    rcases n with _ | _ | _ | k
    · simp
    · simp [h1]
    · simp [hsym 2 0 (by norm_num)]
    · rw [hdeg (k + 3) (by omega)]; simp
  · rintro ⟨c, r, rfl⟩
    refine mem_conjReciprocalPolynomials_iff.mpr ⟨fun n hn ↦ ?_, fun i j hij ↦ ?_⟩
    · rcases n with _ | _ | _ | k
      · omega
      · omega
      · omega
      · simp
    · have : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- A polynomial lies in `conjReciprocalPolynomials 2` and vanishes at `0` if and only if it is a
real multiple of `X`. -/
theorem mem_conjReciprocalPolynomials_two_eval_zero_iff {p : ℂ[X]} :
    (p ∈ conjReciprocalPolynomials 2 ∧ p.eval 0 = 0) ↔ ∃ r : ℝ, p = C (r : ℂ) * X := by
  constructor
  · rintro ⟨hp, h0⟩
    obtain ⟨c, r, rfl⟩ := mem_conjReciprocalPolynomials_two_iff.mp hp
    have hc : c = 0 := by simpa using h0
    exact ⟨r, by simp [hc]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨mem_conjReciprocalPolynomials_two_iff.mpr ⟨0, r, by simp⟩, by simp⟩

/-- A polynomial in `conjReciprocalPolynomials 2` that vanishes both at `0` and at a nonzero point
`β : ℂ` is zero. -/
theorem eq_zero_of_mem_conjReciprocalPolynomials_two_of_eval_eq_zero {Q : ℂ[X]} {β : ℂ}
    (hQ : Q ∈ conjReciprocalPolynomials 2) (hβ : β ≠ 0) (hQβ : Q.eval β = 0)
    (hQ0 : Q.eval 0 = 0) : Q = 0 := by
  obtain ⟨r, rfl⟩ := mem_conjReciprocalPolynomials_two_eval_zero_iff.mp ⟨hQ, hQ0⟩
  have hr : (r : ℂ) * β = 0 := by simpa using hQβ
  simp [(mul_eq_zero.mp hr).resolve_right hβ]

/-- The real subspace of `conjReciprocalPolynomials k` consisting of polynomials vanishing at
`β : ℂ`. -/
def conjReciprocalVanishing (k : ℤ) (β : ℂ) : Submodule ℝ (conjReciprocalPolynomials k) where
  carrier := {Q | (Q : ℂ[X]).eval β = 0}
  add_mem' := fun {P Q} hP hQ ↦ by
    change ((P : ℂ[X]) + (Q : ℂ[X])).eval β = 0; rw [eval_add, hP, hQ, add_zero]
  zero_mem' := by simp
  smul_mem' := fun c {Q} hQ ↦ by
    change (c • (Q : ℂ[X])).eval β = 0; rw [eval_real_smul, hQ, mul_zero]

@[simp]
theorem mem_conjReciprocalVanishing_iff {k : ℤ} {β : ℂ} {Q : conjReciprocalPolynomials k} :
    Q ∈ conjReciprocalVanishing k β ↔ (Q : ℂ[X]).eval β = 0 := by rfl

private theorem eval_twoVanishing_inv {β : ℂ} (hβ : ‖β‖ = 1) (c : ℂ) :
    (C c + C ((-2 * (c * conj β).re : ℝ) : ℂ) * X + C (conj c) * X ^ 2).eval β = 0 := by
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ
  have hconj : conj β * β = 1 := by rw [← inv_eq_conj hβ, inv_mul_cancel₀ hβ0]
  have hre : (2 * (c * conj β).re : ℂ) = c * conj β + conj c * β := by
    have h := Complex.add_conj (c * conj β); simp only [map_mul, conj_conj] at h
    exact_mod_cast h.symm
  simp only [eval_add, eval_C, eval_mul, eval_X, eval_pow, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  linear_combination -β * hre - c * hconj

/-- For `‖β‖ = 1`, evaluation at `0` is an `ℝ`-linear isomorphism from the vanishing subspace
`conjReciprocalVanishing 2 β` onto `ℂ`, with explicit inverse
`c ↦ C c + C (-2 * (c * conj β).re : ℝ) * X + C (conj c) * X ^ 2`. -/
noncomputable def evalZeroEquivTwoVanishing (β : ℂ) (hβ : ‖β‖ = 1) :
    conjReciprocalVanishing 2 β ≃ₗ[ℝ] ℂ where
  toFun Q := ((Q : conjReciprocalPolynomials 2) : ℂ[X]).eval 0
  map_add' P Q := by simp
  map_smul' r Q := by simp [eval_real_smul, real_smul]
  invFun c :=
    ⟨⟨C c + C ((-2 * (c * conj β).re : ℝ) : ℂ) * X + C (conj c) * X ^ 2,
      mem_conjReciprocalPolynomials_two_iff.mpr ⟨c, -2 * (c * conj β).re, rfl⟩⟩,
      eval_twoVanishing_inv hβ c⟩
  left_inv Q := by
    have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ
    apply Subtype.ext; apply Subtype.ext
    set q : ℂ[X] := ((Q : conjReciprocalPolynomials 2) : ℂ[X])
    set p : ℂ[X] :=
      C (q.eval 0) + C ((-2 * (q.eval 0 * conj β).re : ℝ) : ℂ) * X + C (conj (q.eval 0)) * X ^ 2
    have hdiff_mem : q - p ∈ conjReciprocalPolynomials 2 :=
      Submodule.sub_mem _ Q.1.2 (mem_conjReciprocalPolynomials_two_iff.mpr ⟨_, _, rfl⟩)
    have hdiff_0 : (q - p).eval 0 = 0 := by simp [p]
    have hdiff_β : (q - p).eval β = 0 := by
      rw [eval_sub, mem_conjReciprocalVanishing_iff.mp Q.2, eval_twoVanishing_inv hβ, sub_self]
    exact (sub_eq_zero.mp (eq_zero_of_mem_conjReciprocalPolynomials_two_of_eval_eq_zero
      hdiff_mem hβ0 hdiff_β hdiff_0)).symm
  right_inv c := by simp

@[simp]
theorem evalZeroEquivTwoVanishing_apply (β : ℂ) (hβ : ‖β‖ = 1)
    (Q : conjReciprocalVanishing 2 β) :
    evalZeroEquivTwoVanishing β hβ Q = ((Q : conjReciprocalPolynomials 2) : ℂ[X]).eval 0 := by rfl

@[simp]
theorem evalZeroEquivTwoVanishing_symm_apply (β : ℂ) (hβ : ‖β‖ = 1) (c : ℂ) :
    (((evalZeroEquivTwoVanishing β hβ).symm c : conjReciprocalPolynomials 2) : ℂ[X]) =
      C c + C ((-2 * (c * conj β).re : ℝ) : ℂ) * X + C (conj c) * X ^ 2 := by rfl

/-- For `‖β‖ = 1`, the vanishing subspace `conjReciprocalVanishing 2 β` has real dimension `2`. -/
theorem finrank_conjReciprocalVanishing_two {β : ℂ} (hβ : ‖β‖ = 1) :
    finrank ℝ (conjReciprocalVanishing 2 β) = 2 :=
  (evalZeroEquivTwoVanishing β hβ).finrank_eq.trans Complex.finrank_real_complex

/-! ### Root-product constructor for even degree `2 * g` -/

/-- The conjugate-reciprocal quadratic factor `(X - α) * (1 - conj α * X)` associated to a root
parameter `α : ℂ`. -/
noncomputable def conjReciprocalQuad (α : ℂ) : ℂ[X] :=
  (X - C α) * (1 - C (conj α) * X)

/-- Definitional formula for `conjReciprocalQuad`. -/
theorem conjReciprocalQuad_def (α : ℂ) :
    conjReciprocalQuad α = (X - C α) * (1 - C (conj α) * X) := by rfl

/-- Expanded coefficient form of `conjReciprocalQuad α`. -/
theorem conjReciprocalQuad_eq_sum (α : ℂ) :
    conjReciprocalQuad α =
      C (-α) + C ((1 + ‖α‖ ^ 2 : ℝ) : ℂ) * X + C (-conj α) * X ^ 2 := by
  have hnorm : α * conj α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [conjReciprocalQuad_def]
  simp only [Complex.ofReal_add, Complex.ofReal_one, ← hnorm, map_add, map_neg, map_mul, map_one]
  ring

/-- Every quadratic factor `conjReciprocalQuad α` belongs to `conjReciprocalPolynomials 2`. -/
theorem conjReciprocalQuad_mem (α : ℂ) : conjReciprocalQuad α ∈ conjReciprocalPolynomials 2 := by
  rw [conjReciprocalQuad_eq_sum]
  exact mem_conjReciprocalPolynomials_two_iff.mpr ⟨-α, 1 + ‖α‖ ^ 2, by simp⟩

@[simp]
theorem eval_conjReciprocalQuad (α z : ℂ) :
    (conjReciprocalQuad α).eval z = (z - α) * (1 - conj α * z) := by
  simp [conjReciprocalQuad]

/-- Constant term of `conjReciprocalQuad α`. -/
theorem eval_zero_conjReciprocalQuad (α : ℂ) : (conjReciprocalQuad α).eval 0 = -α := by simp

/-- On the unit circle `‖z‖ = 1`, `z⁻¹ * (conjReciprocalQuad α).eval z = ‖z - α‖ ^ 2`. -/
theorem inv_mul_eval_conjReciprocalQuad (α : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    z⁻¹ * (conjReciprocalQuad α).eval z = ((‖z - α‖ ^ 2 : ℝ) : ℂ) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hconj : z⁻¹ = conj z := inv_eq_conj hz
  rw [eval_conjReciprocalQuad, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have h1 : z⁻¹ * (1 - conj α * z) = conj (z - α) := by
    rw [map_sub, ← hconj, mul_sub, mul_one, mul_left_comm, inv_mul_cancel₀ hz0, mul_one]
  calc
    z⁻¹ * ((z - α) * (1 - conj α * z)) = (z - α) * (z⁻¹ * (1 - conj α * z)) := by ring
    _ = (z - α) * conj (z - α) := by rw [h1]

/-- Root characterization for `conjReciprocalQuad α`. -/
theorem eval_conjReciprocalQuad_eq_zero_iff (α z : ℂ) :
    (conjReciprocalQuad α).eval z = 0 ↔ z = α ∨ conj α * z = 1 := by
  rw [eval_conjReciprocalQuad, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℂ))]

/-- The even-degree conjugate-reciprocal polynomial built from a real scaling factor `R : ℝ` and
`g` root parameters `α : Fin g → ℂ`, namely
`R * ∏ j : Fin g, (X - C (α j)) * (1 - C (conj (α j)) * X)`. -/
noncomputable def conjReciprocalRootProd {g : ℕ} (R : ℝ) (α : Fin g → ℂ) : ℂ[X] :=
  C (R : ℂ) * ∏ j : Fin g, conjReciprocalQuad (α j)

/-- Definitional formula for `conjReciprocalRootProd`. -/
theorem conjReciprocalRootProd_def {g : ℕ} (R : ℝ) (α : Fin g → ℂ) :
    conjReciprocalRootProd R α = C (R : ℂ) * ∏ j : Fin g, conjReciprocalQuad (α j) := by rfl

@[simp]
theorem eval_conjReciprocalRootProd {g : ℕ} (R : ℝ) (α : Fin g → ℂ) (z : ℂ) :
    (conjReciprocalRootProd R α).eval z =
      (R : ℂ) * ∏ j : Fin g, (z - α j) * (1 - conj (α j) * z) := by
  simp [conjReciprocalRootProd, eval_prod]

/-- Constant-term evaluation of `conjReciprocalRootProd R α`. -/
theorem eval_zero_conjReciprocalRootProd {g : ℕ} (R : ℝ) (α : Fin g → ℂ) :
    (conjReciprocalRootProd R α).eval 0 = (R : ℂ) * (-1) ^ g * ∏ j : Fin g, α j := by
  simp only [eval_conjReciprocalRootProd, zero_sub, mul_zero, sub_zero, mul_one,
    Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  ring

/-- `conjReciprocalRootProd R α` always belongs to `conjReciprocalPolynomials (2 * g)`. -/
theorem conjReciprocalRootProd_mem {g : ℕ} (R : ℝ) (α : Fin g → ℂ) :
    conjReciprocalRootProd R α ∈ conjReciprocalPolynomials (2 * g) := by
  have hprod : ∏ j : Fin g, conjReciprocalQuad (α j) ∈ conjReciprocalPolynomials (2 * g) := by
    have h := prod_mem_conjReciprocalPolynomials (Finset.univ : Finset (Fin g)) (fun _ ↦ (2 : ℤ))
      (fun j ↦ conjReciprocalQuad (α j)) (fun j _ ↦ conjReciprocalQuad_mem (α j))
    simpa [mul_comm] using h
  rw [conjReciprocalRootProd_def, ← real_smul_eq_C_mul]
  exact Submodule.smul_mem _ R hprod

/-- On the unit circle `‖z‖ = 1`, `(z ^ g)⁻¹ * (conjReciprocalRootProd R α).eval z` equals the
real product `R * ∏ j, ‖z - α j‖ ^ 2`. -/
theorem inv_pow_mul_eval_conjReciprocalRootProd {g : ℕ} (R : ℝ) (α : Fin g → ℂ) {z : ℂ}
    (hz : ‖z‖ = 1) :
    (z ^ g)⁻¹ * (conjReciprocalRootProd R α).eval z =
      ((R * ∏ j : Fin g, ‖z - α j‖ ^ 2 : ℝ) : ℂ) := by
  rw [conjReciprocalRootProd_def, eval_mul, eval_C, eval_prod]
  have hpow : (z ^ g)⁻¹ = ∏ _j : Fin g, z⁻¹ := by simp
  rw [hpow, ← mul_assoc, mul_comm (∏ _j : Fin g, z⁻¹), mul_assoc, ← Finset.prod_mul_distrib]
  simp only [inv_mul_eval_conjReciprocalQuad _ hz, Complex.ofReal_mul, Complex.ofReal_prod]

/-- When `0 ≤ R`, the normalized unit-circle evaluation of `conjReciprocalRootProd R α` has
nonnegative real part. -/
theorem re_inv_pow_mul_eval_conjReciprocalRootProd_nonneg {g : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (α : Fin g → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ ((z ^ g)⁻¹ * (conjReciprocalRootProd R α).eval z).re := by
  rw [inv_pow_mul_eval_conjReciprocalRootProd R α hz, Complex.ofReal_re]
  exact mul_nonneg hR (Finset.prod_nonneg fun j _ ↦ sq_nonneg _)

/-- When `0 < R` and no parameter `α j` lies on the unit circle, the normalized unit-circle
evaluation of `conjReciprocalRootProd R α` has strictly positive real part. -/
theorem re_inv_pow_mul_eval_conjReciprocalRootProd_pos {g : ℕ} {R : ℝ} (hR : 0 < R)
    {α : Fin g → ℂ} (hα : ∀ j : Fin g, ‖α j‖ ≠ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    0 < ((z ^ g)⁻¹ * (conjReciprocalRootProd R α).eval z).re := by
  rw [inv_pow_mul_eval_conjReciprocalRootProd R α hz, Complex.ofReal_re]
  exact mul_pos hR (Finset.prod_pos fun j _ ↦
    sq_pos_of_pos (norm_pos_iff.mpr fun hsub ↦ hα j ((sub_eq_zero.mp hsub) ▸ hz)))

/-- Root characterization for `conjReciprocalRootProd R α` when `R ≠ 0`. -/
theorem eval_conjReciprocalRootProd_eq_zero_iff {g : ℕ} {R : ℝ} (hR : R ≠ 0) (α : Fin g → ℂ)
    (z : ℂ) :
    (conjReciprocalRootProd R α).eval z = 0 ↔ ∃ j : Fin g, z = α j ∨ conj (α j) * z = 1 := by
  rw [conjReciprocalRootProd_def, eval_mul, eval_C, eval_prod, mul_eq_zero,
    or_iff_right (Complex.ofReal_ne_zero.mpr hR), Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, eval_conjReciprocalQuad_eq_zero_iff]

/-- Normalization of `conjReciprocalRootProd R α` at `0`: if all `α j` are nonzero,
`R = (∏ j, ‖α j‖)⁻¹`, and `∑ j, arg (α j) ≡ π * g (mod 2π)`, then
`(conjReciprocalRootProd R α).eval 0 = 1`. -/
theorem eval_zero_conjReciprocalRootProd_eq_one_of_arg_sum {g : ℕ} {R : ℝ} {α : Fin g → ℂ}
    (hα : ∀ j : Fin g, α j ≠ 0) (hR : R = (∏ j : Fin g, ‖α j‖)⁻¹)
    (harg : ∃ k : ℤ, ∑ j : Fin g, Complex.arg (α j) = Real.pi * g + k * (2 * Real.pi)) :
    (conjReciprocalRootProd R α).eval 0 = 1 := by
  obtain ⟨k, hk⟩ := harg
  have hprod_α : ∏ j : Fin g, α j = ((∏ j : Fin g, ‖α j‖ : ℝ) : ℂ) *
      Complex.exp (((∑ j : Fin g, Complex.arg (α j) : ℝ) : ℂ) * Complex.I) := by
    rw [← Finset.prod_congr rfl fun j _ ↦ Complex.norm_mul_exp_arg_mul_I (α j),
      Finset.prod_mul_distrib, Complex.ofReal_prod, ← Complex.exp_sum, ← Finset.sum_mul,
      Complex.ofReal_sum]
  have hexp : Complex.exp (((∑ j : Fin g, Complex.arg (α j) : ℝ) : ℂ) * Complex.I) =
      (-1 : ℂ) ^ g := by
    rw [hk]; push_cast; rw [add_mul, Complex.exp_add,
      show (Real.pi : ℂ) * (g : ℂ) * Complex.I = (g : ℕ) * ((Real.pi : ℂ) * Complex.I) by ring,
      show (k : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I =
        (k : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hnorm_ne : (∏ j : Fin g, ‖α j‖) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ norm_ne_zero_iff.mpr (hα j)
  rw [eval_zero_conjReciprocalRootProd, hprod_α, hexp, hR, Complex.ofReal_inv]
  have hneg : ((-1 : ℂ) ^ g) * ((-1 : ℂ) ^ g) = 1 := by rw [← mul_pow]; norm_num
  have hinv : (((∏ j : Fin g, ‖α j‖ : ℝ) : ℂ)⁻¹) * ((∏ j : Fin g, ‖α j‖ : ℝ) : ℂ) = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm_ne)
  linear_combination ((-1 : ℂ) ^ g * (-1 : ℂ) ^ g) * hinv + hneg

/-- Under the root-product normalization hypotheses, `conjReciprocalRootProd R α` is monic of
degree `2 * g`. -/
theorem monic_conjReciprocalRootProd_of_arg_sum {g : ℕ} {R : ℝ} {α : Fin g → ℂ}
    (hα : ∀ j : Fin g, α j ≠ 0) (hR : R = (∏ j : Fin g, ‖α j‖)⁻¹)
    (harg : ∃ k : ℤ, ∑ j : Fin g, Complex.arg (α j) = Real.pi * g + k * (2 * Real.pi)) :
    (conjReciprocalRootProd R α).Monic := by
  have hmem : conjReciprocalRootProd R α ∈ conjReciprocalPolynomials ((2 * g : ℕ) : ℤ) := by
    rw [Nat.cast_mul]; exact conjReciprocalRootProd_mem R α
  exact monic_of_mem_conjReciprocalPolynomials_of_eval_zero_eq_one hmem
    (eval_zero_conjReciprocalRootProd_eq_one_of_arg_sum hα hR harg)

/-! ### Positive and negative non-degeneracy witnesses -/

private theorem one_add_X_pow_mem_conjReciprocalPolynomials (m : ℕ) :
    (1 + X ^ m : ℂ[X]) ∈ conjReciprocalPolynomials m := by
  refine mem_conjReciprocalPolynomials_iff.mpr ⟨fun n hn ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [coeff_add, coeff_one, coeff_X_pow, ite_eq_right (by omega), ite_eq_right (by omega),
      add_zero]
  · simp only [coeff_add, coeff_one, coeff_X_pow, map_add]
    split_ifs <;> first | omega | simp

/-- `1` is a nonzero conjugate-reciprocal polynomial of degree `0`. -/
theorem one_mem_conjReciprocalPolynomials_zero : (1 : ℂ[X]) ∈ conjReciprocalPolynomials 0 :=
  mem_conjReciprocalPolynomials_zero_iff.mpr ⟨1, by simp⟩

/-- `X + 1` is a conjugate-reciprocal polynomial of degree `1`. -/
theorem X_add_one_mem_conjReciprocalPolynomials_one :
    (X + 1 : ℂ[X]) ∈ conjReciprocalPolynomials 1 :=
  mem_conjReciprocalPolynomials_one_iff.mpr ⟨1, by simp [add_comm]⟩

/-- `X` is a conjugate-reciprocal polynomial of degree `2`. -/
theorem X_mem_conjReciprocalPolynomials_two : (X : ℂ[X]) ∈ conjReciprocalPolynomials 2 :=
  mem_conjReciprocalPolynomials_two_iff.mpr ⟨0, 1, by simp⟩

/-- For every natural number `m`, `conjReciprocalPolynomials m` contains a nonzero polynomial,
witnessed by `1 + X ^ m`. -/
theorem exists_mem_conjReciprocalPolynomials_ne_zero (m : ℕ) :
    ∃ p : ℂ[X], p ∈ conjReciprocalPolynomials m ∧ p ≠ 0 := by
  refine ⟨1 + X ^ m, one_add_X_pow_mem_conjReciprocalPolynomials m, fun h0 ↦ ?_⟩
  have hc := congrArg (fun q : ℂ[X] ↦ q.coeff 0) h0
  rcases m with _ | k
  · norm_num at hc
  · simp at hc

/-- `C Complex.I` is not in `conjReciprocalPolynomials 0`. -/
theorem C_I_not_mem_conjReciprocalPolynomials_zero :
    C Complex.I ∉ conjReciprocalPolynomials 0 := by
  intro h
  obtain ⟨r, hr⟩ := mem_conjReciprocalPolynomials_zero_iff.mp h
  have hc : Complex.I = (r : ℂ) := by simpa using congrArg (fun q : ℂ[X] ↦ q.coeff 0) hr
  simpa using congrArg Complex.im hc

/-- `X` is not in `conjReciprocalPolynomials 1`. -/
theorem X_not_mem_conjReciprocalPolynomials_one :
    (X : ℂ[X]) ∉ conjReciprocalPolynomials 1 := by
  intro h
  have hc := coeff_top_of_mem_conjReciprocalPolynomials h
  simp at hc

/-- For every integer `k`, there exists a complex polynomial outside
`conjReciprocalPolynomials k`. -/
theorem exists_not_mem_conjReciprocalPolynomials (k : ℤ) :
    ∃ p : ℂ[X], p ∉ conjReciprocalPolynomials k := by
  refine ⟨X ^ (k.toNat + 1), fun h ↦ ?_⟩
  have h0 := (mem_conjReciprocalPolynomials_iff.mp h).1 (k.toNat + 1) (by omega)
  simp at h0

/-- For every positive `m : ℕ`, the invariant derivative operator `conjReciprocalDerivOp m` is
nonzero. -/
theorem conjReciprocalDerivOp_ne_zero_of_pos {m : ℕ} (hm : 0 < m) :
    conjReciprocalDerivOp m ≠ 0 := by
  intro h0
  have hval := congrArg (fun f : conjReciprocalPolynomials m →ₗ[ℝ] conjReciprocalPolynomials m ↦
    (f ⟨1 + X ^ m, one_add_X_pow_mem_conjReciprocalPolynomials m⟩ : ℂ[X]).eval 0) h0
  simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero, eval_zero, conjReciprocalDerivOp_apply,
    conjReciprocalDeriv_eval_zero, eval_add, eval_one, eval_pow, eval_X,
    zero_pow hm.ne', add_zero, mul_one, neg_eq_zero, mul_eq_zero, Complex.I_ne_zero,
    false_or] at hval
  have hm0 : (m : ℂ) = 0 := (div_eq_zero_iff.mp hval).resolve_right two_ne_zero
  exact hm.ne' (Nat.cast_eq_zero.mp hm0)

end TauCeti
