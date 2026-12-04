module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Newtonian Polynomial Bases and Divided-Difference Matrix Inversion

This module develops the Newtonian polynomial basis $v_n(t) = \prod_{j=0}^{n-1} (t - x_j)$
associated with a sequence of nodes $x : \mathbb{N} \to R$ over a commutative ring $R$, including
degree and monicity properties, vanishing at initial nodes, basis expansion of arbitrary
polynomials, derivative evaluations at distinct nodes over a field, and the discrete
Cauchy/divided-difference biorthogonality identity inverting the infinite lower-triangular
evaluation matrix $(v_k(x_j))_{j, k \ge 0}$.

## Main declarations

* `Polynomial.newtonBasis`, `Polynomial.newtonBasis_zero`, `Polynomial.newtonBasis_one`,
  `Polynomial.newtonBasis_succ`: the Newtonian polynomial sequence $v_n(t) = \prod_{j<n} (t - x_j)$.
* `Polynomial.monic_newtonBasis`, `Polynomial.natDegree_newtonBasis`,
  `Polynomial.degree_newtonBasis`, `Polynomial.newtonBasis_ne_zero`: monicity and exact degree
  formulas.
* `Polynomial.eval_newtonBasis`, `Polynomial.eval_newtonBasis_eq_zero_of_lt`,
  `Polynomial.eval_newtonBasis_succ_self`: evaluations at arbitrary points and node vanishing.
* `Polynomial.exists_eq_sum_newtonBasis`, `Polynomial.newtonBasisBasis`,
  `Polynomial.newtonBasisBasis_apply`: `R`-module basis of `R[X]` formed by `newtonBasis x`.
* `Polynomial.derivative_eval_newtonBasis_succ`, `Lagrange.sum_newtonBasis_div_derivative_eq_ite`:
  product expression for $v'_{j+1}(x_k)$ ($k \le j$) and the divided-difference inversion law
  $\sum_{j=k}^m \frac{v_k(x_j)}{v'_{m+1}(x_j)} = \delta_{k,m}$ for $k \le m$.
* `Polynomial.newtonBasis_witness_pos`: non-vacuity and non-degeneracy witness over `ℚ`.
-/

public section

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R]

/-- The Newtonian basis polynomial $v_n(t) = \prod_{j=0}^{n-1} (t - x_j)$ over a commutative
ring `R`. -/
noncomputable def newtonBasis (x : ℕ → R) (n : ℕ) : R[X] :=
  ∏ j ∈ Finset.range n, (X - C (x j))

/-- Unapplied unfolding equation for `Polynomial.newtonBasis`. -/
theorem newtonBasis_def (x : ℕ → R) :
    newtonBasis x = fun n ↦ ∏ j ∈ Finset.range n, (X - C (x j)) := by
  ext n; rfl

/-- At index `0`, the Newtonian basis polynomial `newtonBasis x 0` equals `1`. -/
@[simp, grind =]
theorem newtonBasis_zero (x : ℕ → R) : newtonBasis x 0 = 1 := by
  simp [newtonBasis]

/-- At index `1`, the Newtonian basis polynomial `newtonBasis x 1` equals `X - C (x 0)`. -/
@[simp, grind =]
theorem newtonBasis_one (x : ℕ → R) : newtonBasis x 1 = X - C (x 0) := by
  simp [newtonBasis]

/-- Inductive recurrence `newtonBasis x (n + 1) = newtonBasis x n * (X - C (x n))`. -/
theorem newtonBasis_succ (x : ℕ → R) (n : ℕ) :
    newtonBasis x (n + 1) = newtonBasis x n * (X - C (x n)) := by
  simp [newtonBasis, Finset.prod_range_succ]

/-- Every Newtonian basis polynomial `newtonBasis x n` is monic. -/
theorem monic_newtonBasis (x : ℕ → R) (n : ℕ) : (newtonBasis x n).Monic := by
  rw [newtonBasis_def]
  exact monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (x j)

/-- Exact `natDegree` of `newtonBasis x n` over a nontrivial commutative ring `R`. -/
@[simp, grind =]
theorem natDegree_newtonBasis [Nontrivial R] (x : ℕ → R) (n : ℕ) :
    (newtonBasis x n).natDegree = n := by
  rw [newtonBasis_def, natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (x j)]
  simp

/-- Exact `degree` of `newtonBasis x n` over a nontrivial commutative ring `R`. -/
@[simp, grind =]
theorem degree_newtonBasis [Nontrivial R] (x : ℕ → R) (n : ℕ) :
    (newtonBasis x n).degree = n := by
  rw [degree_eq_natDegree (monic_newtonBasis x n).ne_zero, natDegree_newtonBasis]

/-- Every Newtonian basis polynomial is nonzero over a nontrivial commutative ring `R`. -/
theorem newtonBasis_ne_zero [Nontrivial R] (x : ℕ → R) (n : ℕ) :
    newtonBasis x n ≠ 0 :=
  (monic_newtonBasis x n).ne_zero

/-- Evaluates `newtonBasis x n` at `t` as `∏ j ∈ Finset.range n, (t - x j)`. -/
@[simp, grind =]
theorem eval_newtonBasis (x : ℕ → R) (n : ℕ) (t : R) :
    (newtonBasis x n).eval t = ∏ j ∈ Finset.range n, (t - x j) := by
  simp [newtonBasis_def, eval_prod]

/-- Vanishing of `newtonBasis x n` at every preceding node `x k` with `k < n`. -/
theorem eval_newtonBasis_eq_zero_of_lt (x : ℕ → R) {k n : ℕ} (hkn : k < n) :
    (newtonBasis x n).eval (x k) = 0 := by
  rw [eval_newtonBasis]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hkn) (sub_self (x k))

/-- Diagonal evaluation `(newtonBasis x (n + 1)).eval (x n) = 0`. -/
theorem eval_newtonBasis_succ_self (x : ℕ → R) (n : ℕ) :
    (newtonBasis x (n + 1)).eval (x n) = 0 :=
  eval_newtonBasis_eq_zero_of_lt x (Nat.lt_succ_self n)

/-- Every polynomial `p : R[X]` over a nontrivial commutative ring admits an expansion as a finite
`R`-linear combination of `newtonBasis x k` for `k ≤ p.natDegree`. -/
theorem exists_eq_sum_newtonBasis [Nontrivial R] (x : ℕ → R) (p : R[X]) :
    ∃ c : ℕ → R, p = ∑ k ∈ Finset.range (p.natDegree + 1), C (c k) * newtonBasis x k := by
  suffices h : ∀ d : ℕ, ∀ q : R[X], q.natDegree ≤ d →
      ∃ c : ℕ → R, q = ∑ k ∈ Finset.range (d + 1), C (c k) * newtonBasis x k from
    h p.natDegree p le_rfl
  intro d
  induction d with
  | zero =>
    intro q hq
    refine ⟨fun _ ↦ q.coeff 0, ?_⟩
    simpa [newtonBasis_zero] using eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)
  | succ d ih =>
    intro q hq
    let a : R := q.coeff (d + 1)
    let r : R[X] := q - C a * newtonBasis x (d + 1)
    have hr_deg : r.natDegree ≤ d := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      have hm_ge : d + 1 ≤ m := by omega
      rcases eq_or_lt_of_le hm_ge with rfl | hgt
      · simp only [r, coeff_sub, coeff_C_mul]
        have hmon : (newtonBasis x (d + 1)).coeff (d + 1) = 1 := by
          simpa [natDegree_newtonBasis] using (monic_newtonBasis x (d + 1)).coeff_natDegree
        simp [a, hmon]
      · simp only [r, coeff_sub, coeff_C_mul]
        have hq0 : q.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        have hm0 : (newtonBasis x (d + 1)).coeff m = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [natDegree_newtonBasis]; omega)
        simp [hq0, hm0]
    obtain ⟨c, hc⟩ := ih r hr_deg
    refine ⟨fun k ↦ if k = d + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hsum : ∑ k ∈ Finset.range (d + 1),
        C (if k = d + 1 then a else c k) * newtonBasis x k = r := by
      rw [hc]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ne : k ≠ d + 1 := by
        rw [Finset.mem_range] at hk
        omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne]
    rw [hsum]
    simp [r]

/-- The `R`-module basis of `R[X]` formed by the Newtonian polynomials `newtonBasis x`. -/
noncomputable def newtonBasisBasis [Nontrivial R] (x : ℕ → R) : Module.Basis ℕ R R[X] :=
  Module.Basis.mk
    (v := newtonBasis x)
    (by
      classical
      refine linearIndependent_iff'.mpr fun s g hg i hi ↦ ?_
      by_contra hgi
      have hne : (s.filter fun k ↦ g k ≠ 0).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
      let m := (s.filter fun k ↦ g k ≠ 0).max' hne
      have hm_mem : m ∈ s.filter fun k ↦ g k ≠ 0 := Finset.max'_mem _ hne
      have hgm : g m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
      have hcoeff := congrArg (fun p : R[X] ↦ p.coeff m) hg
      rw [coeff_zero, finsetSum_coeff] at hcoeff
      have hsum : ∑ k ∈ s, (g k • newtonBasis x k).coeff m = g m := by
        rw [Finset.sum_eq_single m]
        · rw [smul_eq_C_mul, coeff_C_mul]
          have hmon : (newtonBasis x m).coeff m = 1 := by
            simpa [natDegree_newtonBasis] using (monic_newtonBasis x m).coeff_natDegree
          rw [hmon, mul_one]
        · intro k hks hkm
          by_cases hgk : g k = 0
          · simp [hgk]
          · have hkle : k ≤ m := Finset.le_max' _ k (Finset.mem_filter.mpr ⟨hks, hgk⟩)
            have hklt : k < m := lt_of_le_of_ne hkle hkm
            rw [smul_eq_C_mul, coeff_C_mul, coeff_eq_zero_of_natDegree_lt
              (by rw [natDegree_newtonBasis]; exact hklt), mul_zero]
        · intro hm_not
          exact absurd (Finset.mem_filter.mp hm_mem).1 hm_not
      exact hgm (hsum ▸ hcoeff))
    (by
      intro p _
      obtain ⟨c, hc⟩ := exists_eq_sum_newtonBasis x p
      rw [hc]
      exact Submodule.sum_mem _ fun k _ ↦ by
        rw [← smul_eq_C_mul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-- Evaluates `newtonBasisBasis x n` as `newtonBasis x n`. -/
@[simp, grind =]
theorem newtonBasisBasis_apply [Nontrivial R] (x : ℕ → R) (n : ℕ) :
    newtonBasisBasis x n = newtonBasis x n := by
  rw [newtonBasisBasis, Module.Basis.coe_mk]

/-- Derivative evaluation of `newtonBasis x (j + 1)` at a node `x k` for `k ≤ j`:
`eval (x k) (derivative (newtonBasis x (j + 1))) =
∏ i ∈ (Finset.range (j + 1)).erase k, (x k - x i)`. -/
theorem derivative_eval_newtonBasis_succ (x : ℕ → R) {k j : ℕ} (hkj : k ≤ j) :
    (derivative (newtonBasis x (j + 1))).eval (x k) =
      ∏ i ∈ (Finset.range (j + 1)).erase k, (x k - x i) := by
  classical
  have hk_mem : k ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkj)
  have hnodal : newtonBasis x (j + 1) = Lagrange.nodal (Finset.range (j + 1)) x := by
    rw [newtonBasis_def, Lagrange.nodal_eq]
  rw [hnodal, Lagrange.eval_nodal_derivative_eval_node_eq hk_mem, Lagrange.eval_nodal]

end CommRing

end Polynomial

namespace Lagrange

open Polynomial

/-- **Newtonian Divided-Difference Biorthogonality**: if `x : ℕ → K` is injective on
`Finset.range (m + 1)` over a field `K` and `k ≤ m`, then
$\sum_{j = k}^m \frac{v_k(x_j)}{v'_{m+1}(x_j)} = \delta_{k, m}$,
establishing that the lower-triangular matrix $(1 / v'_{j+1}(x_k))_{j \ge k}$ is the two-sided
inverse of the lower-triangular Newtonian evaluation matrix $(v_k(x_j))_{j \ge k}$. -/
theorem sum_newtonBasis_div_derivative_eq_ite {K : Type*} [Field K] {x : ℕ → K} {k m : ℕ}
    (hx : Set.InjOn x (Finset.range (m + 1))) (hkm : k ≤ m) :
    ∑ j ∈ Finset.Icc k m,
        (Polynomial.newtonBasis x k).eval (x j) /
          (Polynomial.derivative (Polynomial.newtonBasis x (m + 1))).eval (x j) =
      if k = m then 1 else 0 := by
  classical
  let s : Finset ℕ := Finset.range (m + 1)
  let P : K[X] := Polynomial.newtonBasis x k
  have hs_card : s.card = m + 1 := Finset.card_range (m + 1)
  have hP_deg : P.degree < s.card := by
    rw [Polynomial.degree_newtonBasis, hs_card]
    exact_mod_cast Nat.lt_succ_of_le hkm
  have hcoeff := Lagrange.coeff_eq_sum (s := s) (v := x) hx hP_deg
  rw [hs_card, Nat.add_sub_cancel] at hcoeff
  have hP_coeff : P.coeff m = if k = m then 1 else 0 := by
    by_cases h : k = m
    · subst h
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn]
      simpa [P, Polynomial.natDegree_newtonBasis] using
        (Polynomial.monic_newtonBasis x k).coeff_natDegree
    · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [Polynomial.natDegree_newtonBasis]; exact lt_of_le_of_ne hkm h)
  rw [hP_coeff] at hcoeff
  have hsum_range :
      ∑ j ∈ Finset.range (m + 1),
          P.eval (x j) / (Polynomial.derivative (Polynomial.newtonBasis x (m + 1))).eval (x j) =
        if k = m then 1 else 0 := by
    rw [hcoeff]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.derivative_eval_newtonBasis_succ x hjm]
  rw [← hsum_range]
  refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)) ?_
  intro j hj hj_not
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjk : j < k := by
    rw [Finset.mem_Icc, not_and] at hj_not
    by_contra! hle
    exact hj_not hle hjm
  rw [Polynomial.eval_newtonBasis_eq_zero_of_lt x hjk, zero_div]

end Lagrange

namespace Polynomial

/-- Concrete non-vacuity and non-degeneracy witness over `ℚ`: for nodes `x k = (k : ℚ)` and
`m = 2`, the Newtonian biorthogonality identity yields `0` for `k = 0` and `1` for `k = 2`. -/
theorem newtonBasis_witness_pos :
    (∑ j ∈ Finset.Icc (0 : ℕ) 2,
        (newtonBasis (fun i : ℕ ↦ (i : ℚ)) 0).eval (j : ℚ) /
          (derivative (newtonBasis (fun i : ℕ ↦ (i : ℚ)) 3)).eval (j : ℚ) = 0) ∧
    (∑ j ∈ Finset.Icc (2 : ℕ) 2,
        (newtonBasis (fun i : ℕ ↦ (i : ℚ)) 2).eval (j : ℚ) /
          (derivative (newtonBasis (fun i : ℕ ↦ (i : ℚ)) 3)).eval (j : ℚ) = 1) := by
  have hx : Set.InjOn (fun i : ℕ ↦ (i : ℚ)) (Finset.range 3) := by
    intro a _ b _ h
    exact Nat.cast_injective h
  have h0 := Lagrange.sum_newtonBasis_div_derivative_eq_ite hx (k := 0) (m := 2) (by decide)
  have h2 := Lagrange.sum_newtonBasis_div_derivative_eq_ite hx (k := 2) (m := 2) le_rfl
  simpa using And.intro h0 h2

end Polynomial
