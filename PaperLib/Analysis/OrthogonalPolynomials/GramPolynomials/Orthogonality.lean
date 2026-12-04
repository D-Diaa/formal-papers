module

public import PaperLib.Algebra.Polynomial.FiniteDifference
public import PaperLib.Analysis.OrthogonalPolynomials.GramPolynomials.Defs

/-!
# Gram Polynomials: Discrete Rodrigues Formula, Orthonormality, and Basis Expansion

Unit-step polynomial forward and backward difference operators `polyFwdDiff` and `polyBwdDiff`,
the discrete Legendre Rodrigues seed `discreteLegendreSeed` and unnormalized Rodrigues polynomial
`rodriguesGramPoly`, summation by parts on `0, …, N`, exact combinatorial norm evaluation,
identification of `rodriguesGramPoly` with the Dahlquist–Björck recurrence polynomials `gramPoly`,
discrete orthonormality with respect to `discreteEquidistantInner`, linear independence, unique
Fourier–Gram polynomial basis expansion, and Parseval's identity.

## Main definitions

* `PaperLib.Polynomial.polyFwdDiff`, `PaperLib.Polynomial.polyBwdDiff`:
  unit-step forward and backward difference operators on `ℝ[X]`.
* `PaperLib.Polynomial.discreteLegendreSeed`, `PaperLib.Polynomial.rodriguesGramPoly`:
  the degree-`2m` discrete Legendre Rodrigues seed and unnormalized Rodrigues polynomial.

## Main results

* `PaperLib.Polynomial.eval_polyFwdDiff`,
  `PaperLib.Polynomial.eval_iterate_polyFwdDiff_eq_fwdDiff_iter`,
  `PaperLib.Polynomial.natDegree_iterate_polyFwdDiff`,
  `PaperLib.Polynomial.leadingCoeff_iterate_polyFwdDiff`,
  `PaperLib.Polynomial.eval_polyBwdDiff`,
  `PaperLib.Polynomial.eval_iterate_polyBwdDiff_eq_backwardDiff_iter`:
  bridges to `fwdDiff 1` and `backwardDiff 1`, and exact degree and leading coefficient formulas.
* `PaperLib.Polynomial.natDegree_rodriguesGramPoly`,
  `PaperLib.Polynomial.leadingCoeff_rodriguesGramPoly`,
  `PaperLib.Polynomial.rodriguesGramPoly_comp_symm`,
  `PaperLib.Polynomial.eval_rodriguesGramPoly_sub`,
  `PaperLib.Polynomial.sum_polyFwdDiff_mul_eq`,
  `PaperLib.Polynomial.sum_rodriguesGramPoly_mul_eval`,
  `PaperLib.Polynomial.sum_rodriguesGramPoly_mul_eval_eq_zero_of_degree_lt`,
  `PaperLib.Polynomial.sum_rodriguesGramPoly_mul_eval_eq_zero_of_natDegree_lt`:
  discrete Rodrigues degree, reflection symmetry, summation by parts, and orthogonality to
  lower-degree polynomials.
* `PaperLib.Polynomial.sum_range_choose_mul_choose_sub`,
  `PaperLib.Polynomial.sum_choose_mul_choose_add_sub`,
  `PaperLib.Polynomial.sum_rodriguesGramPoly_sq`,
  `PaperLib.Polynomial.rodriguesGramPoly_comp_affine_eq_smul_gramPoly`:
  binomial convolution identity, squared discrete norm of `rodriguesGramPoly`, and affine
  identification with `gramPoly`.
* `PaperLib.Polynomial.eq_zero_of_discreteEquidistantInner_self_eq_zero`,
  `PaperLib.Polynomial.discreteEquidistantInner_gramPoly`,
  `PaperLib.Polynomial.linearIndependent_gramPoly`,
  `PaperLib.Polynomial.existsUnique_poly_eq_sum_gramPoly`,
  `PaperLib.Polynomial.poly_eq_sum_gramPoly`,
  `PaperLib.Polynomial.discreteEquidistantInner_eq_parseval`,
  `PaperLib.Polynomial.discreteEquidistantInner_self_eq_parseval`:
  positive-definiteness up to degree `N`, discrete orthonormality, linear independence, unique
  Fourier–Gram expansion, and Parseval's identity.
* `PaperLib.Polynomial.gramPoly_four_two`, `PaperLib.Polynomial.X_sq_eq_sum_gramPoly_four`,
  `PaperLib.Polynomial.sum_rodriguesGramPoly_sq_three_two`,
  `PaperLib.Polynomial.gramPoly_succ_self_eq_zero`,
  `PaperLib.Polynomial.discreteEquidistantInner_gramPoly_succ_self_ne_one`,
  `PaperLib.Polynomial.rodriguesGramPoly_one_two_comp_ne_smul_gramPoly`,
  `PaperLib.Polynomial.gramPoly_ne_sum_gramPoly_of_lt`:
  explicit low-degree evaluations and boundary examples illustrating the degree hypotheses.

## References

* G. Szegő, *Orthogonal Polynomials*, American Mathematical Society Colloquium Publications,
  Vol. 23, 1939, DOI: 10.1090/coll/023.
* Å. Björck, *Numerical Methods for Least Squares Problems*, SIAM, 1996,
  DOI: 10.1137/1.9781611971484.
* A. B. J. Kuijlaars and E. A. Rakhmanov, *Zero distributions for discrete orthogonal polynomials*,
  J. Comput. Appl. Math. **99** (1998), no. 1–2, 255–274, DOI: 10.1016/s0377-0427(98)00161-7.
* M. E. H. Ismail, I. Nikolova, and P. Simeonov, *Difference Equations and Discriminants for
  Discrete Orthogonal Polynomials*, Ramanujan J. **8** (2005), no. 4, 475–502,
  DOI: 10.1007/s11139-005-0276-z.
* A. Ronveaux, S. Belmehdi, E. Godoy, and A. Zarzo, *Recurrence relation approach for connection
  coefficients. Applications to classical discrete orthogonal polynomials*, CRM Proc. Lecture
  Notes **9** (1996), 319–335, DOI: 10.1090/crmp/009/29.
-/

public section

open scoped Polynomial
open Polynomial

namespace PaperLib.Polynomial

/-! ### Discrete polynomial forward and backward differences -/

/-- The unit-step forward difference operator `(Δp)(X) = p(X + 1) - p(X)` on `ℝ[X]`. -/
noncomputable def polyFwdDiff (p : ℝ[X]) : ℝ[X] :=
  p.comp (X + 1) - p

theorem polyFwdDiff_def (p : ℝ[X]) : polyFwdDiff p = p.comp (X + 1) - p := by
  rfl

@[simp, grind =]
theorem eval_polyFwdDiff (p : ℝ[X]) (x : ℝ) :
    (polyFwdDiff p).eval x = p.eval (x + 1) - p.eval x := by
  simp [polyFwdDiff_def]

@[simp]
theorem polyFwdDiff_zero : polyFwdDiff 0 = 0 := by
  simp [polyFwdDiff_def]

@[simp]
theorem polyFwdDiff_C (c : ℝ) : polyFwdDiff (C c) = 0 := by
  simp [polyFwdDiff_def]

@[simp]
theorem polyFwdDiff_add (p q : ℝ[X]) : polyFwdDiff (p + q) = polyFwdDiff p + polyFwdDiff q := by
  rw [polyFwdDiff_def, polyFwdDiff_def, polyFwdDiff_def, add_comp]
  ring

@[simp]
theorem polyFwdDiff_neg (p : ℝ[X]) : polyFwdDiff (-p) = -polyFwdDiff p := by
  rw [polyFwdDiff_def, polyFwdDiff_def, neg_comp]
  ring

@[simp]
theorem polyFwdDiff_sub (p q : ℝ[X]) : polyFwdDiff (p - q) = polyFwdDiff p - polyFwdDiff q := by
  rw [sub_eq_add_neg, polyFwdDiff_add, polyFwdDiff_neg, ← sub_eq_add_neg]

@[simp]
theorem polyFwdDiff_C_mul (c : ℝ) (p : ℝ[X]) : polyFwdDiff (C c * p) = C c * polyFwdDiff p := by
  rw [polyFwdDiff_def, polyFwdDiff_def, mul_comp, C_comp]
  ring

private theorem polyFwdDiff_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    polyFwdDiff (∑ i ∈ s, f i) = ∑ i ∈ s, polyFwdDiff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

private theorem iterate_polyFwdDiff_neg (k : ℕ) (p : ℝ[X]) :
    polyFwdDiff^[k] (-p) = -(polyFwdDiff^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih]

private theorem eval_polyFwdDiff_eq_fwdDiff (p : ℝ[X]) :
    (polyFwdDiff p).eval = fwdDiff (1 : ℝ) p.eval := by
  ext x
  rw [eval_polyFwdDiff, fwdDiff]

/-- Iterating `polyFwdDiff` on `p : ℝ[X]` and evaluating at `x` agrees with iterating
`fwdDiff (1 : ℝ)` on `p.eval`. -/
theorem eval_iterate_polyFwdDiff_eq_fwdDiff_iter (k : ℕ) (p : ℝ[X]) (x : ℝ) :
    (polyFwdDiff^[k] p).eval x = (fwdDiff (1 : ℝ))^[k] p.eval x := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (polyFwdDiff p), eval_polyFwdDiff_eq_fwdDiff,
      ← Function.iterate_succ_apply]

/-- The unit-step backward difference operator `(∇p)(X) = p(X) - p(X - 1)` on `ℝ[X]`. -/
noncomputable def polyBwdDiff (p : ℝ[X]) : ℝ[X] :=
  p - p.comp (X - 1)

theorem polyBwdDiff_def (p : ℝ[X]) : polyBwdDiff p = p - p.comp (X - 1) := by
  rfl

@[simp, grind =]
theorem eval_polyBwdDiff (p : ℝ[X]) (x : ℝ) :
    (polyBwdDiff p).eval x = p.eval x - p.eval (x - 1) := by
  simp [polyBwdDiff_def]

@[simp]
theorem polyBwdDiff_zero : polyBwdDiff 0 = 0 := by
  simp [polyBwdDiff_def]

@[simp]
theorem polyBwdDiff_C (c : ℝ) : polyBwdDiff (C c) = 0 := by
  simp [polyBwdDiff_def]

@[simp]
theorem polyBwdDiff_add (p q : ℝ[X]) : polyBwdDiff (p + q) = polyBwdDiff p + polyBwdDiff q := by
  rw [polyBwdDiff_def, polyBwdDiff_def, polyBwdDiff_def, add_comp]
  ring

@[simp]
theorem polyBwdDiff_neg (p : ℝ[X]) : polyBwdDiff (-p) = -polyBwdDiff p := by
  rw [polyBwdDiff_def, polyBwdDiff_def, neg_comp]
  ring

@[simp]
theorem polyBwdDiff_sub (p q : ℝ[X]) : polyBwdDiff (p - q) = polyBwdDiff p - polyBwdDiff q := by
  rw [sub_eq_add_neg, polyBwdDiff_add, polyBwdDiff_neg, ← sub_eq_add_neg]

@[simp]
theorem polyBwdDiff_C_mul (c : ℝ) (p : ℝ[X]) : polyBwdDiff (C c * p) = C c * polyBwdDiff p := by
  rw [polyBwdDiff_def, polyBwdDiff_def, mul_comp, C_comp]
  ring

private theorem eval_polyBwdDiff_eq_backwardDiff (p : ℝ[X]) :
    (polyBwdDiff p).eval = backwardDiff (1 : ℝ) p.eval := by
  ext x
  rw [eval_polyBwdDiff, backwardDiff_apply]

/-- Iterating `polyBwdDiff` on `p : ℝ[X]` and evaluating at `x` agrees with iterating
`backwardDiff (1 : ℝ)` on `p.eval`. -/
theorem eval_iterate_polyBwdDiff_eq_backwardDiff_iter (k : ℕ) (p : ℝ[X]) (x : ℝ) :
    (polyBwdDiff^[k] p).eval x = (backwardDiff (1 : ℝ))^[k] p.eval x := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (polyBwdDiff p), eval_polyBwdDiff_eq_backwardDiff,
      ← Function.iterate_succ_apply]

/-- Binomial expansion of the forward difference of a monomial `X ^ n` in `ℝ[X]`. -/
theorem polyFwdDiff_X_pow (n : ℕ) :
    polyFwdDiff (X ^ n) = ∑ j ∈ Finset.range n, C (n.choose j : ℝ) * X ^ j := by
  rw [polyFwdDiff_def, pow_comp, X_comp, add_pow, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one, ← C_eq_natCast, mul_comm]

private theorem natDegree_polyFwdDiff_X_pow_le (n : ℕ) :
    (polyFwdDiff (X ^ n)).natDegree ≤ n - 1 := by
  rw [polyFwdDiff_X_pow]
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
  have hj' : j < n := Finset.mem_range.mp hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

private theorem natDegree_polyFwdDiff_le (p : ℝ[X]) :
    (polyFwdDiff p).natDegree ≤ p.natDegree - 1 := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [polyFwdDiff_finsetSum]
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Function.comp_apply, polyFwdDiff_C_mul]
  exact (natDegree_C_mul_le _ _).trans ((natDegree_polyFwdDiff_X_pow_le i).trans (by omega))

private theorem coeff_polyFwdDiff_X_pow_pred (m : ℕ) :
    (polyFwdDiff (X ^ (m + 1))).coeff m = ((m + 1 : ℕ) : ℝ) := by
  rw [polyFwdDiff_X_pow, finsetSum_coeff]
  have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  rw [Finset.sum_eq_single m]
  · rw [coeff_C_mul, coeff_X_pow_self, mul_one, Nat.choose_succ_self_right]
  · intro j _ hjm
    simp [coeff_X_pow, hjm.symm]
  · intro hm
    exact absurd hmem hm

private theorem coeff_polyFwdDiff_eq_zero_of_natDegree_le {q : ℝ[X]} {m : ℕ}
    (hq : q.natDegree ≤ m) : (polyFwdDiff q).coeff m = 0 := by
  cases m with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq), polyFwdDiff_C, coeff_zero]
  | succ k =>
    exact coeff_eq_zero_of_natDegree_lt
      ((natDegree_polyFwdDiff_le q).trans_lt (by omega))

private theorem coeff_polyFwdDiff_pred {p : ℝ[X]} {m : ℕ} (hp : p.natDegree = m + 1) :
    (polyFwdDiff p).coeff m = ((m + 1 : ℕ) : ℝ) * p.leadingCoeff := by
  have hdecomp : p = p.eraseLead + C p.leadingCoeff * X ^ (m + 1) := by
    simpa [hp] using p.eraseLead_add_C_mul_X_pow.symm
  have herase : p.eraseLead.natDegree ≤ m := by
    by_cases he : p.eraseLead = 0
    · simp [he]
    · have hlt := p.eraseLead_natDegree_lt_or_eraseLead_eq_zero.resolve_right he
      omega
  conv_lhs => rw [hdecomp]
  rw [polyFwdDiff_add, polyFwdDiff_C_mul, coeff_add,
    coeff_polyFwdDiff_eq_zero_of_natDegree_le herase, zero_add, coeff_C_mul,
    coeff_polyFwdDiff_X_pow_pred, mul_comm]

/-- Applying `polyFwdDiff` lowers `natDegree` by `1` (with `0 - 1 = 0` on constants). -/
theorem natDegree_polyFwdDiff (p : ℝ[X]) :
    (polyFwdDiff p).natDegree = p.natDegree - 1 := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · have hle := natDegree_polyFwdDiff_le p
    rw [h0] at hle ⊢
    exact Nat.eq_zero_of_le_zero hle
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
    have hp_ne : p ≠ 0 := ne_zero_of_natDegree_gt hpos
    have hcoeff : (polyFwdDiff p).coeff m ≠ 0 := by
      rw [coeff_polyFwdDiff_pred hm]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (leadingCoeff_ne_zero.mpr hp_ne)
    have hle := natDegree_polyFwdDiff_le p
    rw [hm, Nat.add_sub_cancel] at hle ⊢
    exact le_antisymm hle (le_natDegree_of_ne_zero hcoeff)

/-- Leading coefficient of `polyFwdDiff p`: `(p.natDegree : ℝ) * p.leadingCoeff`. -/
theorem leadingCoeff_polyFwdDiff (p : ℝ[X]) :
    (polyFwdDiff p).leadingCoeff = (p.natDegree : ℝ) * p.leadingCoeff := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · rw [eq_C_of_natDegree_eq_zero h0, polyFwdDiff_C, natDegree_C, Nat.cast_zero, zero_mul,
      leadingCoeff_zero]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
    rw [leadingCoeff, natDegree_polyFwdDiff, hm, Nat.add_sub_cancel, coeff_polyFwdDiff_pred hm]

/-- Exact `natDegree` of `polyFwdDiff^[k] p` for all `k : ℕ` and `p : ℝ[X]`. -/
theorem natDegree_iterate_polyFwdDiff (k : ℕ) (p : ℝ[X]) :
    (polyFwdDiff^[k] p).natDegree = p.natDegree - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', natDegree_polyFwdDiff, ih, Nat.sub_sub]

/-- Exact leading coefficient of `polyFwdDiff^[k] p` for all `k : ℕ` and `p : ℝ[X]`. -/
theorem leadingCoeff_iterate_polyFwdDiff (k : ℕ) (p : ℝ[X]) :
    (polyFwdDiff^[k] p).leadingCoeff = (p.natDegree.descFactorial k : ℝ) * p.leadingCoeff := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', leadingCoeff_polyFwdDiff, natDegree_iterate_polyFwdDiff, ih,
      ← mul_assoc, ← Nat.cast_mul, ← Nat.descFactorial_succ]

/-! ### Discrete Rodrigues polynomial and summation by parts -/

/-- The degree-`2m` monic seed polynomial
`F_{N, m}(X) = (∏_{j=0}^{m-1} (X - j)) (∏_{j=0}^{m-1} (X - N - 1 - j))`
for the discrete Rodrigues formula on `{0, …, N}`. -/
noncomputable def discreteLegendreSeed (N m : ℕ) : ℝ[X] :=
  descPochhammer ℝ m * (descPochhammer ℝ m).comp (X - C ((N + 1 : ℕ) : ℝ))

theorem discreteLegendreSeed_def (N m : ℕ) :
    discreteLegendreSeed N m =
      descPochhammer ℝ m * (descPochhammer ℝ m).comp (X - C ((N + 1 : ℕ) : ℝ)) := by
  rfl

@[simp, grind =]
theorem eval_discreteLegendreSeed (N m : ℕ) (t : ℝ) :
    (discreteLegendreSeed N m).eval t =
      (descPochhammer ℝ m).eval t * (descPochhammer ℝ m).eval (t - ((N + 1 : ℕ) : ℝ)) := by
  simp [discreteLegendreSeed_def]

/-- Product expansion of `(discreteLegendreSeed N m).eval t` matching
`∏ j ∈ Finset.range m, (t - j) * (t - N - 1 - j)`. -/
theorem eval_discreteLegendreSeed_eq_prod (N m : ℕ) (t : ℝ) :
    (discreteLegendreSeed N m).eval t =
      ∏ j ∈ Finset.range m, (t - (j : ℝ)) * (t - (N : ℝ) - 1 - (j : ℝ)) := by
  rw [eval_discreteLegendreSeed, descPochhammer_eval_eq_prod_range,
    descPochhammer_eval_eq_prod_range, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- `discreteLegendreSeed N m` is monic of degree `2 * m`. -/
theorem monic_discreteLegendreSeed (N m : ℕ) : (discreteLegendreSeed N m).Monic := by
  rw [discreteLegendreSeed_def]
  exact (monic_descPochhammer ℝ m).mul ((monic_descPochhammer ℝ m).comp_X_sub_C _)

/-- Exact `natDegree` of `discreteLegendreSeed N m`. -/
@[simp]
theorem natDegree_discreteLegendreSeed (N m : ℕ) :
    (discreteLegendreSeed N m).natDegree = 2 * m := by
  rw [discreteLegendreSeed_def,
    ((monic_descPochhammer ℝ m).natDegree_mul ((monic_descPochhammer ℝ m).comp_X_sub_C _)),
    descPochhammer_natDegree, natDegree_comp, descPochhammer_natDegree, natDegree_X_sub_C,
    mul_one, two_mul]

/-- The unnormalized discrete Rodrigues Gram polynomial `Q_{N, m} = Δ^m F_{N, m}`. -/
noncomputable def rodriguesGramPoly (N m : ℕ) : ℝ[X] :=
  polyFwdDiff^[m] (discreteLegendreSeed N m)

theorem rodriguesGramPoly_def (N m : ℕ) :
    rodriguesGramPoly N m = polyFwdDiff^[m] (discreteLegendreSeed N m) := by
  rfl

@[simp]
theorem rodriguesGramPoly_zero (N : ℕ) : rodriguesGramPoly N 0 = 1 := by
  simp [rodriguesGramPoly_def, discreteLegendreSeed_def]

/-- `rodriguesGramPoly N m` has exact natural degree `m`. -/
@[simp]
theorem natDegree_rodriguesGramPoly (N m : ℕ) : (rodriguesGramPoly N m).natDegree = m := by
  rw [rodriguesGramPoly_def, natDegree_iterate_polyFwdDiff, natDegree_discreteLegendreSeed]
  omega

/-- The leading coefficient of `rodriguesGramPoly N m` equals `(2m)! / m!`. -/
theorem leadingCoeff_rodriguesGramPoly (N m : ℕ) :
    (rodriguesGramPoly N m).leadingCoeff = ((2 * m).factorial : ℝ) / (m.factorial : ℝ) := by
  rw [rodriguesGramPoly_def, leadingCoeff_iterate_polyFwdDiff, natDegree_discreteLegendreSeed,
    (monic_discreteLegendreSeed N m).leadingCoeff, mul_one]
  have hfac : m.factorial * (2 * m).descFactorial m = (2 * m).factorial := by
    simpa [Nat.two_mul] using Nat.factorial_mul_descFactorial (n := 2 * m) (k := m) (by omega)
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [eq_div_iff hm_ne, mul_comm, ← Nat.cast_mul, hfac]

private theorem descPochhammer_eval_reflect (m : ℕ) (r : ℝ) :
    (descPochhammer ℝ m).eval r =
      (-1 : ℝ) ^ m * (descPochhammer ℝ m).eval ((m : ℝ) - 1 - r) := by
  rw [descPochhammer_eval_eq_ascPochhammer,
    show r - (m : ℝ) + 1 = -((m : ℝ) - 1 - r) by ring,
    ascPochhammer_eval_neg_eq_descPochhammer]

private theorem discreteLegendreSeed_comp_symm (N m : ℕ) :
    (discreteLegendreSeed N m).comp (C ((N : ℝ) + (m : ℝ)) - X) = discreteLegendreSeed N m := by
  refine Polynomial.funext fun t ↦ ?_
  simp only [eval_comp, eval_sub, eval_C, eval_X, eval_discreteLegendreSeed]
  have h1 : (descPochhammer ℝ m).eval ((N : ℝ) + (m : ℝ) - t) =
      (-1 : ℝ) ^ m * (descPochhammer ℝ m).eval (t - ((N + 1 : ℕ) : ℝ)) := by
    rw [descPochhammer_eval_reflect m ((N : ℝ) + (m : ℝ) - t)]
    congr 2
    push_cast
    ring
  have h2 : (descPochhammer ℝ m).eval ((N : ℝ) + (m : ℝ) - t - ((N + 1 : ℕ) : ℝ)) =
      (-1 : ℝ) ^ m * (descPochhammer ℝ m).eval t := by
    rw [descPochhammer_eval_reflect m ((N : ℝ) + (m : ℝ) - t - ((N + 1 : ℕ) : ℝ))]
    congr 2
    push_cast
    ring
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  rw [h1, h2]
  calc ((-1 : ℝ) ^ m * (descPochhammer ℝ m).eval (t - ((N + 1 : ℕ) : ℝ))) *
        ((-1 : ℝ) ^ m * (descPochhammer ℝ m).eval t)
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
          ((descPochhammer ℝ m).eval t * (descPochhammer ℝ m).eval (t - ((N + 1 : ℕ) : ℝ))) := by
        ring
    _ = (descPochhammer ℝ m).eval t * (descPochhammer ℝ m).eval (t - ((N + 1 : ℕ) : ℝ)) := by
        rw [hsign, one_mul]

private theorem polyFwdDiff_comp_sub (p : ℝ[X]) (c : ℝ) :
    polyFwdDiff (p.comp (C c - X)) = -(polyFwdDiff p).comp (C (c - 1) - X) := by
  refine Polynomial.funext fun t ↦ ?_
  simp only [eval_polyFwdDiff, eval_neg, eval_comp, eval_sub, eval_C, eval_X]
  have h1 : c - (t + 1) = c - 1 - t := by ring
  have h2 : c - 1 - t + 1 = c - t := by ring
  rw [h1, h2]
  ring

private theorem iterate_polyFwdDiff_comp_sub (k : ℕ) (p : ℝ[X]) (c : ℝ) :
    polyFwdDiff^[k] (p.comp (C c - X)) =
      C ((-1 : ℝ) ^ k) * (polyFwdDiff^[k] p).comp (C (c - (k : ℝ)) - X) := by
  induction k generalizing p c with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, polyFwdDiff_comp_sub, iterate_polyFwdDiff_neg,
      ih (polyFwdDiff p) (c - 1), ← Function.iterate_succ_apply]
    have hshift : c - 1 - (k : ℝ) = c - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hshift, pow_succ, map_mul, map_neg, map_one]
    ring

/-- Reflection symmetry of `rodriguesGramPoly N m` around `N / 2` in polynomial form:
`Q_{N, m}(N - X) = (-1)^m Q_{N, m}(X)`. -/
theorem rodriguesGramPoly_comp_symm (N m : ℕ) :
    (rodriguesGramPoly N m).comp (C (N : ℝ) - X) =
      C ((-1 : ℝ) ^ m) * rodriguesGramPoly N m := by
  have h := iterate_polyFwdDiff_comp_sub m (discreteLegendreSeed N m) ((N : ℝ) + (m : ℝ))
  rw [discreteLegendreSeed_comp_symm, add_sub_cancel_right, ← rodriguesGramPoly_def] at h
  have hmul := congrArg (C ((-1 : ℝ) ^ m) * ·) h
  have hsign : C ((-1 : ℝ) ^ m) * C ((-1 : ℝ) ^ m) = (1 : ℝ[X]) := by
    rw [← map_mul, ← mul_pow]; norm_num
  rw [← mul_assoc, hsign, one_mul] at hmul
  exact hmul.symm

/-- Pointwise reflection symmetry `Q_{N, m}(N - t) = (-1)^m Q_{N, m}(t)`. -/
theorem eval_rodriguesGramPoly_sub (N m : ℕ) (t : ℝ) :
    (rodriguesGramPoly N m).eval ((N : ℝ) - t) =
      (-1 : ℝ) ^ m * (rodriguesGramPoly N m).eval t := by
  have h := congrArg (eval t) (rodriguesGramPoly_comp_symm N m)
  simpa [eval_comp] using h

/-- Discrete summation by parts on `0, …, N` for real-valued functions:
`∑_{i=0}^N (Δf)(i) g(i) = f(N + 1) g(N) - f(0) g(-1) - ∑_{i=0}^N f(i) (∇g)(i)`. -/
theorem sum_fwdDiff_one_mul_eq (N : ℕ) (f g : ℝ → ℝ) :
    ∑ i ∈ Finset.range (N + 1), fwdDiff (1 : ℝ) f (i : ℝ) * g (i : ℝ) =
      f ((N + 1 : ℕ) : ℝ) * g (N : ℝ) - f 0 * g (-1 : ℝ) -
        ∑ i ∈ Finset.range (N + 1), f (i : ℝ) * backwardDiff (1 : ℝ) g (i : ℝ) := by
  induction N with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, Nat.cast_one,
      fwdDiff, backwardDiff_apply, zero_sub]
    ring
  | succ k ih =>
    rw [Finset.sum_range_succ _ (k + 1), ih, Finset.sum_range_succ _ (k + 1)]
    simp only [fwdDiff, backwardDiff_apply]
    have h1 : ((k + 1 : ℕ) : ℝ) + 1 = ((k + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
    have h2 : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    rw [h1, h2]
    ring

/-- Polynomial discrete summation by parts on `0, …, N` relating `polyFwdDiff` and `polyBwdDiff`. -/
theorem sum_polyFwdDiff_mul_eq (N : ℕ) (u v : ℝ[X]) :
    ∑ i ∈ Finset.range (N + 1), (polyFwdDiff u).eval (i : ℝ) * v.eval (i : ℝ) =
      u.eval ((N + 1 : ℕ) : ℝ) * v.eval (N : ℝ) - u.eval 0 * v.eval (-1 : ℝ) -
        ∑ i ∈ Finset.range (N + 1), u.eval (i : ℝ) * (polyBwdDiff v).eval (i : ℝ) := by
  simp only [eval_polyFwdDiff, eval_polyBwdDiff]
  simpa only [fwdDiff, backwardDiff_apply] using sum_fwdDiff_one_mul_eq N u.eval v.eval

private theorem eval_discreteLegendreSeed_natCast_eq_zero_of_lt {N m k : ℕ} (hk : k < m) :
    (discreteLegendreSeed N m).eval (k : ℝ) = 0 := by
  rw [eval_discreteLegendreSeed, descPochhammer_eval_natCast_of_lt hk, zero_mul]

private theorem eval_discreteLegendreSeed_add_natCast_eq_zero_of_lt {N m k : ℕ} (hk : k < m) :
    (discreteLegendreSeed N m).eval ((N + 1 + k : ℕ) : ℝ) = 0 := by
  rw [eval_discreteLegendreSeed]
  have hsub : ((N + 1 + k : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ) = (k : ℝ) := by push_cast; ring
  rw [hsub, descPochhammer_eval_natCast_of_lt hk, mul_zero]

private theorem eval_iterate_polyFwdDiff_seed_zero {N m r : ℕ} (hr : r < m) :
    (polyFwdDiff^[r] (discreteLegendreSeed N m)).eval 0 = 0 := by
  rw [eval_iterate_polyFwdDiff_eq_fwdDiff_iter, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hsm : s < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hr
  have harg : (0 : ℝ) + s • (1 : ℝ) = (s : ℝ) := by simp
  rw [harg, eval_discreteLegendreSeed_natCast_eq_zero_of_lt hsm, smul_zero]

private theorem eval_iterate_polyFwdDiff_seed_succ_N {N m r : ℕ} (hr : r < m) :
    (polyFwdDiff^[r] (discreteLegendreSeed N m)).eval ((N + 1 : ℕ) : ℝ) = 0 := by
  rw [eval_iterate_polyFwdDiff_eq_fwdDiff_iter, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hsm : s < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hr
  have harg : ((N + 1 : ℕ) : ℝ) + s • (1 : ℝ) = ((N + 1 + s : ℕ) : ℝ) := by
    simp [Nat.cast_add]
  rw [harg, eval_discreteLegendreSeed_add_natCast_eq_zero_of_lt hsm, smul_zero]

private theorem sum_iterate_polyFwdDiff_seed_mul_aux (N m : ℕ) :
    ∀ {k : ℕ}, k ≤ m → ∀ g : ℝ[X],
      ∑ i ∈ Finset.range (N + 1),
          (polyFwdDiff^[m] (discreteLegendreSeed N m)).eval (i : ℝ) * g.eval (i : ℝ) =
        (-1 : ℝ) ^ k * ∑ i ∈ Finset.range (N + 1),
          (polyFwdDiff^[m - k] (discreteLegendreSeed N m)).eval (i : ℝ) *
            (polyBwdDiff^[k] g).eval (i : ℝ)
  | 0, _, g => by simp
  | k + 1, hk, g => by
    rw [sum_iterate_polyFwdDiff_seed_mul_aux N m (Nat.le_of_succ_le hk) g]
    have hsub : m - k = (m - (k + 1)) + 1 := by omega
    have hlt : m - (k + 1) < m := by omega
    have hstep : ∑ i ∈ Finset.range (N + 1),
        (polyFwdDiff^[m - k] (discreteLegendreSeed N m)).eval (i : ℝ) *
          (polyBwdDiff^[k] g).eval (i : ℝ) =
      -∑ i ∈ Finset.range (N + 1),
        (polyFwdDiff^[m - (k + 1)] (discreteLegendreSeed N m)).eval (i : ℝ) *
          (polyBwdDiff^[k + 1] g).eval (i : ℝ) := by
      rw [hsub, Function.iterate_succ_apply' polyFwdDiff,
        sum_polyFwdDiff_mul_eq N (polyFwdDiff^[m - (k + 1)] (discreteLegendreSeed N m))
          (polyBwdDiff^[k] g),
        eval_iterate_polyFwdDiff_seed_succ_N hlt, eval_iterate_polyFwdDiff_seed_zero hlt]
      simp only [zero_mul, sub_zero, zero_sub, Function.iterate_succ_apply' polyBwdDiff]
    rw [hstep, pow_succ]
    ring

/-- `m`-fold discrete summation by parts against `rodriguesGramPoly N m`, eliminating all boundary
terms via the roots `{0, …, m - 1}` and `{N + 1, …, N + m}` of `discreteLegendreSeed N m`. -/
theorem sum_rodriguesGramPoly_mul_eval (N m : ℕ) (g : ℝ[X]) :
    ∑ i ∈ Finset.range (N + 1), (rodriguesGramPoly N m).eval (i : ℝ) * g.eval (i : ℝ) =
      (-1 : ℝ) ^ m * ∑ i ∈ Finset.range (N + 1),
        (discreteLegendreSeed N m).eval (i : ℝ) * (polyBwdDiff^[m] g).eval (i : ℝ) := by
  simpa [rodriguesGramPoly_def] using sum_iterate_polyFwdDiff_seed_mul_aux N m le_rfl g

/-- `rodriguesGramPoly N m` is orthogonal over `{0, …, N}` to every polynomial `g : ℝ[X]` of
`degree` strictly less than `m` (including `(g = 0, m = 0)`). -/
theorem sum_rodriguesGramPoly_mul_eval_eq_zero_of_degree_lt {N m : ℕ} {g : ℝ[X]}
    (hg : g.degree < (m : ℕ)) :
    ∑ i ∈ Finset.range (N + 1), (rodriguesGramPoly N m).eval (i : ℝ) * g.eval (i : ℝ) = 0 := by
  by_cases hg0 : g = 0
  · subst hg0
    simp
  · have hnat : g.natDegree < m := (natDegree_lt_iff_degree_lt hg0).mpr hg
    rw [sum_rodriguesGramPoly_mul_eval]
    suffices hzero : ∑ i ∈ Finset.range (N + 1),
        (discreteLegendreSeed N m).eval (i : ℝ) * (polyBwdDiff^[m] g).eval (i : ℝ) = 0 by
      rw [hzero, mul_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [eval_iterate_polyBwdDiff_eq_backwardDiff_iter,
      backwardDiff_iter_eval_eq_zero_of_natDegree_lt hnat, mul_zero]

/-- `rodriguesGramPoly N m` is orthogonal over `{0, …, N}` to every polynomial `g : ℝ[X]` of
`natDegree` strictly less than `m`. -/
theorem sum_rodriguesGramPoly_mul_eval_eq_zero_of_natDegree_lt {N m : ℕ} {g : ℝ[X]}
    (hg : g.natDegree < m) :
    ∑ i ∈ Finset.range (N + 1), (rodriguesGramPoly N m).eval (i : ℝ) * g.eval (i : ℝ) = 0 :=
  sum_rodriguesGramPoly_mul_eval_eq_zero_of_degree_lt
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hg))

/-! ### Combinatorial binomial convolution and exact norm of `rodriguesGramPoly` -/

/-- Upper-index Vandermonde convolution:
`∑_{i=0}^K C(i, a) * C(K - i, b) = C(K + 1, a + b + 1)`. -/
theorem sum_range_choose_mul_choose_sub (K a b : ℕ) :
    ∑ i ∈ Finset.range (K + 1), i.choose a * (K - i).choose b =
      (K + 1).choose (a + b + 1) := by
  induction K generalizing b with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b' => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < b' + 2)]
    | succ a' =>
      simp [Nat.choose_eq_zero_of_lt (by omega : 1 < a' + 1 + b + 1)]
  | succ K ih =>
    cases b with
    | zero =>
      have h0 := ih 0
      simp only [Nat.choose_zero_right, mul_one, add_zero] at h0 ⊢
      rw [Finset.sum_range_succ, h0, Nat.add_comm ((K + 1).choose (a + 1)),
        ← Nat.choose_succ_succ]
    | succ b' =>
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have hsplit : ∑ i ∈ Finset.range (K + 1), i.choose a * (K + 1 - i).choose (b' + 1) =
          (∑ i ∈ Finset.range (K + 1), i.choose a * (K - i).choose b') +
            ∑ i ∈ Finset.range (K + 1), i.choose a * (K - i).choose (b' + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show K + 1 - i = K - i + 1 by omega, Nat.choose_succ_succ, mul_add]
      rw [hsplit, ih b', ih (b' + 1), show a + (b' + 1) + 1 = (a + b' + 1) + 1 by omega,
        ← Nat.choose_succ_succ]

/-- Binomial convolution identity `∑_{i=0}^N C(i, m) * C(N + m - i, m) = C(N + m + 1, 2m + 1)`. -/
theorem sum_choose_mul_choose_add_sub (N m : ℕ) :
    ∑ i ∈ Finset.range (N + 1), i.choose m * (N + m - i).choose m =
      (N + m + 1).choose (2 * m + 1) := by
  have hfull : ∑ i ∈ Finset.range (N + m + 1), i.choose m * (N + m - i).choose m =
      (N + m + 1).choose (2 * m + 1) := by
    simpa [Nat.two_mul, Nat.add_assoc] using sum_range_choose_mul_choose_sub (N + m) m m
  rw [← hfull]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hni ↦ ?_
  have hi_gt : N + 1 ≤ i := Nat.not_lt.mp (mt Finset.mem_range.mpr hni)
  have hi_ub : i < N + m + 1 := Finset.mem_range.mp hi
  rw [Nat.choose_eq_zero_of_lt (by omega : N + m - i < m), mul_zero]

private theorem neg_one_pow_mul_eval_discreteLegendreSeed_natCast {N m i : ℕ} (hi : i ≤ N) :
    (-1 : ℝ) ^ m * (discreteLegendreSeed N m).eval (i : ℝ) =
      (m.factorial : ℝ) ^ 2 * ((i.choose m * (N + m - i).choose m : ℕ) : ℝ) := by
  rw [eval_discreteLegendreSeed]
  have h1 : (descPochhammer ℝ m).eval (i : ℝ) = (m.factorial : ℝ) * (i.choose m : ℝ) := by
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
  have h2 : (-1 : ℝ) ^ m * (descPochhammer ℝ m).eval ((i : ℝ) - ((N + 1 : ℕ) : ℝ)) =
      (m.factorial : ℝ) * ((N + m - i).choose m : ℝ) := by
    rw [descPochhammer_eval_reflect m ((i : ℝ) - ((N + 1 : ℕ) : ℝ))]
    have harg : (m : ℝ) - 1 - ((i : ℝ) - ((N + 1 : ℕ) : ℝ)) = ((N + m - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : i ≤ N + m)]
      push_cast
      ring
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← mul_pow]; norm_num
    rw [harg, ← mul_assoc, hsign, one_mul, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  calc (-1 : ℝ) ^ m *
        ((descPochhammer ℝ m).eval (i : ℝ) *
          (descPochhammer ℝ m).eval ((i : ℝ) - ((N + 1 : ℕ) : ℝ)))
      = (descPochhammer ℝ m).eval (i : ℝ) *
          ((-1 : ℝ) ^ m * (descPochhammer ℝ m).eval ((i : ℝ) - ((N + 1 : ℕ) : ℝ))) := by
        ring
    _ = ((m.factorial : ℝ) * (i.choose m : ℝ)) *
          ((m.factorial : ℝ) * ((N + m - i).choose m : ℝ)) := by
        rw [h1, h2]
    _ = (m.factorial : ℝ) ^ 2 * ((i.choose m * (N + m - i).choose m : ℕ) : ℝ) := by
        push_cast; ring

/-- Exact squared discrete norm of `rodriguesGramPoly N m` over `{0, …, N}`:
`∑_{i=0}^N Q_{N, m}(i)^2 = (2m)! (m!)^2 C(N + m + 1, 2m + 1)`. -/
theorem sum_rodriguesGramPoly_sq (N m : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (rodriguesGramPoly N m).eval (i : ℝ) ^ 2 =
      ((2 * m).factorial : ℝ) * (m.factorial : ℝ) ^ 2 *
        ((N + m + 1).choose (2 * m + 1) : ℝ) := by
  conv_lhs => simp only [sq]
  rw [sum_rodriguesGramPoly_mul_eval, Finset.mul_sum]
  have hbwd : ∀ x : ℝ, (polyBwdDiff^[m] (rodriguesGramPoly N m)).eval x =
      ((2 * m).factorial : ℝ) := fun x ↦ by
    rw [eval_iterate_polyBwdDiff_eq_backwardDiff_iter,
      backwardDiff_iter_eval_eq_factorial_mul_coeff (natDegree_rodriguesGramPoly N m).le]
    have hcoeff : (rodriguesGramPoly N m).coeff m = (rodriguesGramPoly N m).leadingCoeff := by
      rw [leadingCoeff, natDegree_rodriguesGramPoly]
    rw [hcoeff, leadingCoeff_rodriguesGramPoly,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]
  calc ∑ i ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ m *
          ((discreteLegendreSeed N m).eval (i : ℝ) *
            (polyBwdDiff^[m] (rodriguesGramPoly N m)).eval (i : ℝ))
      = ∑ i ∈ Finset.range (N + 1),
          ((2 * m).factorial : ℝ) * (m.factorial : ℝ) ^ 2 *
            ((i.choose m * (N + m - i).choose m : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hbwd, ← mul_assoc, neg_one_pow_mul_eval_discreteLegendreSeed_natCast hiN]
        ring
    _ = ((2 * m).factorial : ℝ) * (m.factorial : ℝ) ^ 2 *
          ((∑ i ∈ Finset.range (N + 1), i.choose m * (N + m - i).choose m : ℕ) : ℝ) := by
        rw [← Finset.mul_sum, Nat.cast_sum]
    _ = ((2 * m).factorial : ℝ) * (m.factorial : ℝ) ^ 2 *
          ((N + m + 1).choose (2 * m + 1) : ℝ) := by
        rw [sum_choose_mul_choose_add_sub]

/-! ### Positive-definiteness and identification with `gramPoly` -/

/-- Positive-definiteness of `discreteEquidistantInner N` on polynomials of degree at most `N`:
if `p.natDegree ≤ N` and `discreteEquidistantInner N p p = 0`, then `p = 0`. -/
theorem eq_zero_of_discreteEquidistantInner_self_eq_zero {N : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ N) (h0 : discreteEquidistantInner N p p = 0) : p = 0 := by
  rw [discreteEquidistantInner_apply] at h0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _).mp h0
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (injective_equidistantSymmNode N)
    (fun i ↦ mul_self_eq_zero.mp (hall i (Finset.mem_univ i))) ?_
  rw [Fintype.card_fin]
  omega

private noncomputable def rodNormSq (N m : ℕ) : ℝ :=
  ((2 * m).factorial : ℝ) * (m.factorial : ℝ) ^ 2 * ((N + m + 1).choose (2 * m + 1) : ℝ)

private noncomputable def rodNormConst (N m : ℕ) : ℝ :=
  Real.sqrt (rodNormSq N m)

private theorem rodNormSq_pos {N m : ℕ} (hm : m ≤ N) : 0 < rodNormSq N m := by
  rw [rodNormSq]
  have hc : 0 < (N + m + 1).choose (2 * m + 1) := Nat.choose_pos (by omega)
  positivity

private theorem rodNormConst_pos {N m : ℕ} (hm : m ≤ N) : 0 < rodNormConst N m :=
  Real.sqrt_pos.mpr (rodNormSq_pos hm)

private theorem sq_rodNormConst {N m : ℕ} (hm : m ≤ N) :
    rodNormConst N m ^ 2 = rodNormSq N m :=
  Real.sq_sqrt (rodNormSq_pos hm).le

private noncomputable def tildeGram (N m : ℕ) : ℝ[X] :=
  C ((rodNormConst N m)⁻¹) * (rodriguesGramPoly N m).comp (C ((N : ℝ) / 2) * (X + 1))

private theorem tildeGram_zero (N : ℕ) : tildeGram N 0 = gramPoly N 0 := by
  simp [tildeGram, rodNormConst, rodNormSq]

private theorem eval_tildeGram_equidistantSymmNode {N : ℕ} (hN : 1 ≤ N) (m : ℕ)
    (i : Fin (N + 1)) :
    (tildeGram N m).eval (equidistantSymmNode N i) =
      (rodNormConst N m)⁻¹ * (rodriguesGramPoly N m).eval (i : ℝ) := by
  have hN0 : N ≠ 0 := Nat.one_le_iff_ne_zero.mp hN
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  simp only [tildeGram, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_one,
    equidistantSymmNode_apply, hN0, ↓reduceIte]
  congr 2
  field_simp [hN_ne]
  ring

private theorem discreteEquidistantInner_tildeGram_eq_zero_of_natDegree_lt {N m : ℕ}
    (hN : 1 ≤ N) {q : ℝ[X]} (hq : q.natDegree < m) :
    discreteEquidistantInner N (tildeGram N m) q = 0 := by
  have hN0 : N ≠ 0 := Nat.one_le_iff_ne_zero.mp hN
  rw [discreteEquidistantInner_apply]
  let q_aff : ℝ[X] := q.comp (C (2 / (N : ℝ)) * X - 1)
  have hq_aff_eval : ∀ i : Fin (N + 1),
      q.eval (equidistantSymmNode N i) = q_aff.eval (i : ℝ) := fun i ↦ by
    simp only [q_aff, eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one,
      equidistantSymmNode_apply, hN0, ↓reduceIte]
    congr 1
    ring
  have hlin_deg : (C (2 / (N : ℝ)) * X - 1).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hq_aff_deg : q_aff.natDegree < m := by
    refine (natDegree_comp_le).trans_lt ?_
    calc q.natDegree * (C (2 / (N : ℝ)) * X - 1).natDegree
        ≤ q.natDegree * 1 := Nat.mul_le_mul_left _ hlin_deg
      _ = q.natDegree := mul_one _
      _ < m := hq
  calc ∑ i : Fin (N + 1),
        (tildeGram N m).eval (equidistantSymmNode N i) * q.eval (equidistantSymmNode N i)
      = (rodNormConst N m)⁻¹ * ∑ i : Fin (N + 1),
          (rodriguesGramPoly N m).eval (i : ℝ) * q_aff.eval (i : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [eval_tildeGram_equidistantSymmNode hN, hq_aff_eval, mul_assoc]
    _ = (rodNormConst N m)⁻¹ * ∑ i ∈ Finset.range (N + 1),
          (rodriguesGramPoly N m).eval (i : ℝ) * q_aff.eval (i : ℝ) := by
        rw [Fin.sum_univ_eq_sum_range
          (fun i : ℕ ↦ (rodriguesGramPoly N m).eval (i : ℝ) * q_aff.eval (i : ℝ))]
    _ = 0 := by
        rw [sum_rodriguesGramPoly_mul_eval_eq_zero_of_natDegree_lt hq_aff_deg, mul_zero]

private theorem affine_arg_natDegree {N : ℕ} (hN : 1 ≤ N) :
    (C ((N : ℝ) / 2) * (X + 1)).natDegree = 1 := by
  have hN_ne : ((N : ℝ) / 2) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero
  have heq : C ((N : ℝ) / 2) * (X + 1) = C ((N : ℝ) / 2) * X + C ((N : ℝ) / 2) := by ring
  rw [heq, natDegree_add_C, natDegree_C_mul hN_ne, natDegree_X]

private theorem affine_arg_leadingCoeff {N : ℕ} (hN : 1 ≤ N) :
    (C ((N : ℝ) / 2) * (X + 1)).leadingCoeff = (N : ℝ) / 2 := by
  rw [leadingCoeff, affine_arg_natDegree hN]
  have heq : C ((N : ℝ) / 2) * (X + 1) = C ((N : ℝ) / 2) * X + C ((N : ℝ) / 2) := by ring
  simp [heq]

private theorem natDegree_tildeGram {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) :
    (tildeGram N m).natDegree = m := by
  rw [tildeGram, natDegree_C_mul (inv_ne_zero (rodNormConst_pos hm).ne'), natDegree_comp,
    natDegree_rodriguesGramPoly, affine_arg_natDegree hN, mul_one]

private theorem leadingCoeff_tildeGram {N m : ℕ} (hN : 1 ≤ N) :
    (tildeGram N m).leadingCoeff =
      (rodNormConst N m)⁻¹ *
        ((((2 * m).factorial : ℝ) / (m.factorial : ℝ)) * ((N : ℝ) / 2) ^ m) := by
  have hdeg_ne : (C ((N : ℝ) / 2) * (X + 1)).natDegree ≠ 0 := by
    rw [affine_arg_natDegree hN]; exact one_ne_zero
  rw [tildeGram, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp hdeg_ne,
    leadingCoeff_rodriguesGramPoly, natDegree_rodriguesGramPoly, affine_arg_leadingCoeff hN]

private theorem leadingCoeff_tildeGram_pos {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) :
    0 < (tildeGram N m).leadingCoeff := by
  rw [leadingCoeff_tildeGram hN]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hf1 : (0 : ℝ) < (2 * m).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf2 : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hrc := rodNormConst_pos hm
  exact mul_pos (inv_pos.mpr hrc) (mul_pos (div_pos hf1 hf2) (pow_pos (div_pos hN_pos two_pos) m))

private theorem discreteEquidistantInner_tildeGram {N k l : ℕ} (hN : 1 ≤ N)
    (hk : k ≤ N) (hl : l ≤ N) :
    discreteEquidistantInner N (tildeGram N k) (tildeGram N l) = if k = l then 1 else 0 := by
  rcases lt_trichotomy k l with hlt | rfl | hgt
  · simp only [hlt.ne, ↓reduceIte]
    rw [discreteEquidistantInner_def, discreteInner_comm, ← discreteEquidistantInner_def]
    exact discreteEquidistantInner_tildeGram_eq_zero_of_natDegree_lt hN
      ((natDegree_tildeGram hN hk).trans_lt hlt)
  · simp only [↓reduceIte, discreteEquidistantInner_apply]
    have hsum : ∑ i : Fin (N + 1),
        (tildeGram N k).eval (equidistantSymmNode N i) *
          (tildeGram N k).eval (equidistantSymmNode N i) =
      (rodNormConst N k ^ 2)⁻¹ *
        ∑ i ∈ Finset.range (N + 1), (rodriguesGramPoly N k).eval (i : ℝ) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (rodriguesGramPoly N k).eval (i : ℝ) ^ 2),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eval_tildeGram_equidistantSymmNode hN]
      ring
    rw [hsum, sum_rodriguesGramPoly_sq, sq_rodNormConst hk]
    change (rodNormSq N k)⁻¹ * rodNormSq N k = 1
    exact inv_mul_cancel₀ (rodNormSq_pos hk).ne'
  · simp only [hgt.ne', ↓reduceIte]
    exact discreteEquidistantInner_tildeGram_eq_zero_of_natDegree_lt hN
      ((natDegree_tildeGram hN hl).trans_lt hgt)

private theorem tildeGram_comp_neg_X (N m : ℕ) :
    (tildeGram N m).comp (-X) = C ((-1 : ℝ) ^ m) * tildeGram N m := by
  rw [tildeGram, mul_comp, C_comp, comp_assoc]
  have haff : (C ((N : ℝ) / 2) * (X + 1)).comp (-X) =
      (C (N : ℝ) - X).comp (C ((N : ℝ) / 2) * (X + 1)) := by
    refine Polynomial.funext fun t ↦ ?_
    simp only [eval_comp, eval_mul, eval_add, eval_sub, eval_neg, eval_C, eval_X, eval_one]
    ring
  rw [haff, ← comp_assoc, rodriguesGramPoly_comp_symm, mul_comp, C_comp]
  ring

private theorem choose_succ_step_mul {N m : ℕ} (hm : m < N) :
    (N + m + 2).choose (2 * m + 3) * (2 * m + 3) * (2 * m + 2) =
      (N + m + 2) * (N - m) * (N + m + 1).choose (2 * m + 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := N + m + 2) (k := 2 * m + 3) (by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (n := N + m + 1) (k := 2 * m + 1) (by omega)
  have hsub1 : N + m + 2 - (2 * m + 3) = N - m - 1 := by omega
  have hsub2 : N + m + 1 - (2 * m + 1) = (N - m - 1) + 1 := by omega
  rw [hsub1] at h1
  rw [hsub2, Nat.factorial_succ (N - m - 1), show (N - m - 1) + 1 = N - m by omega] at h2
  have hfac23 : (2 * m + 3).factorial = (2 * m + 3) * ((2 * m + 2) * (2 * m + 1).factorial) := by
    rw [show 2 * m + 3 = (2 * m + 2) + 1 from rfl, Nat.factorial_succ,
      show 2 * m + 2 = (2 * m + 1) + 1 from rfl, Nat.factorial_succ]
  have hfacN : (N + m + 2).factorial = (N + m + 2) * (N + m + 1).factorial := by
    rw [show N + m + 2 = (N + m + 1) + 1 by omega, Nat.factorial_succ]
  rw [hfac23, hfacN, ← h2] at h1
  have hpos : 0 < (2 * m + 1).factorial * (N - m - 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc (N + m + 2).choose (2 * m + 3) * (2 * m + 3) * (2 * m + 2) *
        ((2 * m + 1).factorial * (N - m - 1).factorial)
      = (N + m + 2).choose (2 * m + 3) *
          ((2 * m + 3) * ((2 * m + 2) * (2 * m + 1).factorial)) *
          (N - m - 1).factorial := by ring
    _ = (N + m + 2) * ((N + m + 1).choose (2 * m + 1) * (2 * m + 1).factorial *
          ((N - m) * (N - m - 1).factorial)) := h1
    _ = (N + m + 2) * (N - m) * (N + m + 1).choose (2 * m + 1) *
          ((2 * m + 1).factorial * (N - m - 1).factorial) := by ring

private theorem leadingCoeff_tildeGram_succ {N m : ℕ} (hN : 1 ≤ N) (hm : m < N) :
    (tildeGram N (m + 1)).leadingCoeff = gramRecAlpha N m * (tildeGram N m).leadingCoeff := by
  have hm_le : m ≤ N := hm.le
  have hm1_le : m + 1 ≤ N := hm
  refine (sq_eq_sq₀ (leadingCoeff_tildeGram_pos hN hm1_le).le
    (mul_pos (gramRecAlpha_pos hN hm) (leadingCoeff_tildeGram_pos hN hm_le)).le).mp ?_
  have hsq_gen : ∀ j ≤ N, (tildeGram N j).leadingCoeff ^ 2 =
      ((2 * j).factorial : ℝ) * ((N : ℝ) / 2) ^ (2 * j) /
        ((j.factorial : ℝ) ^ 4 * ((N + j + 1).choose (2 * j + 1) : ℝ)) := fun j hj ↦ by
    rw [leadingCoeff_tildeGram hN, mul_pow, inv_pow, sq_rodNormConst hj, rodNormSq, mul_pow,
      div_pow, ← pow_mul, show j * 2 = 2 * j by omega]
    have hf1 : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hc : ((N + j + 1).choose (2 * j + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    field_simp [hf1, hf2, hc]
  rw [mul_pow, hsq_gen (m + 1) hm1_le, hsq_gen m hm_le, gramRecAlpha_def, mul_pow]
  have hnum_pos : (0 : ℝ) < 4 * ((m : ℝ) + 1) ^ 2 - 1 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hm1_lt : (m : ℝ) + 1 < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hm
  have hden_pos : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 - ((m : ℝ) + 1) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) m, hm1_lt]
  rw [Real.sq_sqrt (div_pos hnum_pos hden_pos).le]
  have hm2 : 2 * (m + 1) = 2 * m + 2 := by omega
  have hm3 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
  have hNm : N + (m + 1) + 1 = N + m + 2 := by omega
  rw [hm3, hNm]
  have h23_pos : (0 : ℝ) < (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2) := by positivity
  have hchoose_eq : (((N + m + 2).choose (2 * m + 3) : ℕ) : ℝ) =
      (((N : ℝ) + 1) ^ 2 - ((m : ℝ) + 1) ^ 2) *
        (((N + m + 1).choose (2 * m + 1) : ℕ) : ℝ) /
        ((2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2)) := by
    have hcast := congrArg (Nat.cast (R := ℝ)) (choose_succ_step_mul hm)
    push_cast at hcast
    rw [Nat.cast_sub hm.le] at hcast
    rw [eq_div_iff h23_pos.ne']
    linear_combination hcast
  have hfac2 : ((2 * (m + 1)).factorial : ℝ) =
      (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    ring
  have hfac1 : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hc1_ne : (((N + m + 1).choose (2 * m + 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [hchoose_eq, hfac2, hfac1, hm2, pow_add ((N : ℝ) / 2) (2 * m) 2]
  field_simp [hf_ne, hm1_ne, hc1_ne, hden_pos.ne', h23_pos.ne']
  ring

private theorem coeff_comp_neg_X (p : ℝ[X]) (j : ℕ) :
    (p.comp (-X)).coeff j = (-1 : ℝ) ^ j * p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [add_comp, coeff_add, ihp, ihq, coeff_add, mul_add]
  | monomial n a =>
    have hneg : (-X : ℝ[X]) = C (-1) * X := by simp
    rw [monomial_comp, hneg, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      C_mul_X_pow_eq_monomial, coeff_monomial, coeff_monomial,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · simp

private theorem coeff_eq_zero_of_comp_neg_X_opp {p : ℝ[X]} {j : ℕ}
    (hp : p.comp (-X) = C ((-1 : ℝ) ^ (j + 1)) * p) : p.coeff j = 0 := by
  have hc := congrArg (fun q : ℝ[X] ↦ q.coeff j) hp
  rw [coeff_comp_neg_X, coeff_C_mul, pow_succ] at hc
  have hmul : (-1 : ℝ) ^ j * p.coeff j = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero j (by norm_num))

private theorem natDegree_le_of_natDegree_le_succ_of_coeff_eq_zero {p : ℝ[X]} {d : ℕ}
    (hdeg : p.natDegree ≤ d + 1) (hc : p.coeff (d + 1) = 0) : p.natDegree ≤ d := by
  by_contra hlt
  have heq : p.natDegree = d + 1 := by omega
  have hpos : 0 < p.natDegree := by omega
  have hne : p ≠ 0 := ne_zero_of_natDegree_gt hpos
  exact leadingCoeff_ne_zero.mpr hne (by rw [leadingCoeff, heq, hc])

private theorem tildeGram_one {N : ℕ} (hN : 1 ≤ N) :
    tildeGram N 1 = C (gramRecAlpha N 0) * X * tildeGram N 0 := by
  let D : ℝ[X] := tildeGram N 1 - C (gramRecAlpha N 0) * X * tildeGram N 0
  have hD_deg1 : D.natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_tildeGram hN hN]) ?_)
    refine natDegree_mul_le.trans ?_
    rw [natDegree_tildeGram hN (Nat.zero_le N), add_zero]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hD_c1 : D.coeff 1 = 0 := by
    have ht0 : tildeGram N 0 = C (tildeGram N 0).leadingCoeff := by
      have h0 := natDegree_tildeGram hN (Nat.zero_le N)
      rw [leadingCoeff, h0]
      exact eq_C_of_natDegree_eq_zero h0
    have hmul : C (gramRecAlpha N 0) * X * tildeGram N 0 =
        C (gramRecAlpha N 0 * (tildeGram N 0).leadingCoeff) * X := by
      conv_lhs => rw [ht0]
      simp only [map_mul]
      ring
    simp only [D, coeff_sub, hmul]
    have ht1 : (tildeGram N 1).coeff 1 = (tildeGram N 1).leadingCoeff := by
      rw [leadingCoeff, natDegree_tildeGram hN hN]
    rw [ht1, leadingCoeff_tildeGram_succ hN hN]
    simp
  have hD_deg0 : D.natDegree ≤ 0 :=
    natDegree_le_of_natDegree_le_succ_of_coeff_eq_zero hD_deg1 hD_c1
  have hD_par : D.comp (-X) = C ((-1 : ℝ) ^ (0 + 1)) * D := by
    simp only [D, sub_comp, mul_comp, C_comp, X_comp, tildeGram_comp_neg_X, Nat.zero_add,
      pow_zero, pow_one, map_one, map_neg]
    ring
  have hD_c0 : D.coeff 0 = 0 := coeff_eq_zero_of_comp_neg_X_opp hD_par
  have hD_zero : D = 0 := by
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hD_deg0), hD_c0, map_zero]
  exact sub_eq_zero.mp hD_zero

private theorem tildeGram_succ_succ {N k : ℕ} (hk2 : k + 2 ≤ N) :
    tildeGram N (k + 2) =
      C (gramRecAlpha N (k + 1)) * X * tildeGram N (k + 1) -
        C (gramGamma N (k + 1)) * tildeGram N k := by
  have hN : 1 ≤ N := by omega
  have hk_lt : k < N := by omega
  have hk1_lt : k + 1 < N := by omega
  have hk_le : k ≤ N := by omega
  have hk1_le : k + 1 ≤ N := by omega
  let D : ℝ[X] := tildeGram N (k + 2) -
      (C (gramRecAlpha N (k + 1)) * X * tildeGram N (k + 1) -
        C (gramGamma N (k + 1)) * tildeGram N k)
  have hD_deg2 : D.natDegree ≤ k + 2 := by
    refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_tildeGram hN hk2]) ?_)
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_tildeGram hN hk1_le]
      have hCX : (C (gramRecAlpha N (k + 1)) * X).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans natDegree_X_le
      omega
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_tildeGram hN hk_le]; omega)
  have hD_ck2 : D.coeff (k + 2) = 0 := by
    have hc_top : (tildeGram N (k + 2)).coeff (k + 2) = (tildeGram N (k + 2)).leadingCoeff := by
      rw [leadingCoeff, natDegree_tildeGram hN hk2]
    have hc_mid : (C (gramRecAlpha N (k + 1)) * X * tildeGram N (k + 1)).coeff (k + 2) =
        gramRecAlpha N (k + 1) * (tildeGram N (k + 1)).leadingCoeff := by
      have hmul : C (gramRecAlpha N (k + 1)) * X * tildeGram N (k + 1) =
          C (gramRecAlpha N (k + 1)) * (tildeGram N (k + 1) * X) := by ring
      rw [hmul, coeff_C_mul, show k + 2 = (k + 1) + 1 from rfl, coeff_mul_X,
        leadingCoeff, natDegree_tildeGram hN hk1_le]
    have hc_low : (C (gramGamma N (k + 1)) * tildeGram N k).coeff (k + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt
        ((natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_tildeGram hN hk_le]; omega))
    simp only [D, coeff_sub, hc_top, hc_mid, hc_low, sub_zero,
      leadingCoeff_tildeGram_succ hN hk1_lt, sub_self]
  have hD_deg1 : D.natDegree ≤ k + 1 :=
    natDegree_le_of_natDegree_le_succ_of_coeff_eq_zero hD_deg2 hD_ck2
  have hD_par : D.comp (-X) = C ((-1 : ℝ) ^ ((k + 1) + 1)) * D := by
    simp only [D, sub_comp, mul_comp, C_comp, X_comp, tildeGram_comp_neg_X]
    simp only [pow_succ, map_mul, map_neg, map_one]
    ring
  have hD_ck1 : D.coeff (k + 1) = 0 := coeff_eq_zero_of_comp_neg_X_opp hD_par
  have hD_degk : D.natDegree ≤ k :=
    natDegree_le_of_natDegree_le_succ_of_coeff_eq_zero hD_deg1 hD_ck1
  have hD_lt : ∀ q : ℝ[X], q.natDegree < k → discreteEquidistantInner N D q = 0 := fun q hq ↦ by
    have hXq : (X * q).natDegree < k + 1 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · exact (natDegree_mul_le).trans_lt (by have := natDegree_X_le (R := ℝ); omega)
    have h1 := discreteEquidistantInner_tildeGram_eq_zero_of_natDegree_lt hN
      (m := k + 2) (by omega : q.natDegree < k + 2)
    have h2 : discreteEquidistantInner N (C (gramRecAlpha N (k + 1)) * X * tildeGram N (k + 1)) q =
        0 := by
      rw [mul_assoc, discreteEquidistantInner_def, discreteInner_C_mul_left, discreteInner_mul_X,
        ← discreteEquidistantInner_def,
        discreteEquidistantInner_tildeGram_eq_zero_of_natDegree_lt hN hXq, mul_zero]
    have h3 := discreteEquidistantInner_tildeGram_eq_zero_of_natDegree_lt hN hq
    dsimp only [D]
    rw [discreteEquidistantInner_def, discreteInner_sub_left, discreteInner_sub_left,
      discreteInner_C_mul_left]
    simp only [← discreteEquidistantInner_def, h1, h2, h3, mul_zero, sub_zero]
  have hD_tk : discreteEquidistantInner N D (tildeGram N k) = 0 := by
    have h1 : discreteEquidistantInner N (tildeGram N (k + 2)) (tildeGram N k) = 0 := by
      rw [discreteEquidistantInner_tildeGram hN hk2 hk_le]
      simp
    have h3 : discreteEquidistantInner N (tildeGram N k) (tildeGram N k) = 1 := by
      rw [discreteEquidistantInner_tildeGram hN hk_le hk_le]
      simp
    let Ek : ℝ[X] := X * tildeGram N k - C ((gramRecAlpha N k)⁻¹) * tildeGram N (k + 1)
    have hEk_deg1 : Ek.natDegree ≤ k + 1 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans (by
          rw [natDegree_tildeGram hN hk_le]; have := natDegree_X_le (R := ℝ); omega)
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_tildeGram hN hk1_le])
    have hEk_ck1 : Ek.coeff (k + 1) = 0 := by
      have hXtk : (X * tildeGram N k).coeff (k + 1) = (tildeGram N k).leadingCoeff := by
        rw [mul_comm, coeff_mul_X, leadingCoeff, natDegree_tildeGram hN hk_le]
      simp only [Ek, coeff_sub, hXtk, coeff_C_mul]
      rw [show (tildeGram N (k + 1)).coeff (k + 1) = (tildeGram N (k + 1)).leadingCoeff by
        rw [leadingCoeff, natDegree_tildeGram hN hk1_le]]
      rw [leadingCoeff_tildeGram_succ hN hk_lt,
        inv_mul_cancel_left₀ (gramRecAlpha_ne_zero hN hk_lt), sub_self]
    have hEk_degk : Ek.natDegree ≤ k :=
      natDegree_le_of_natDegree_le_succ_of_coeff_eq_zero hEk_deg1 hEk_ck1
    have hXtk_decomp : X * tildeGram N k =
        C ((gramRecAlpha N k)⁻¹) * tildeGram N (k + 1) + Ek := by
      simp [Ek]
    have h2 : discreteEquidistantInner N (C (gramRecAlpha N (k + 1)) * X * tildeGram N (k + 1))
        (tildeGram N k) = gramGamma N (k + 1) := by
      rw [mul_assoc, discreteEquidistantInner_def, discreteInner_C_mul_left, discreteInner_mul_X,
        hXtk_decomp, discreteInner_add_right, discreteInner_C_mul_right]
      simp only [← discreteEquidistantInner_def,
        discreteEquidistantInner_tildeGram hN hk1_le hk1_le, ↓reduceIte, mul_one,
        discreteEquidistantInner_tildeGram_eq_zero_of_natDegree_lt hN
          (Nat.lt_succ_of_le hEk_degk), add_zero, gramGamma_succ, div_eq_mul_inv]
    dsimp only [D]
    rw [discreteEquidistantInner_def, discreteInner_sub_left, discreteInner_sub_left,
      discreteInner_C_mul_left]
    simp only [← discreteEquidistantInner_def, h1, h2, h3, mul_one, sub_self]
  let c : ℝ := D.coeff k / (tildeGram N k).leadingCoeff
  let F : ℝ[X] := D - C c * tildeGram N k
  have hF_degk : F.natDegree ≤ k :=
    (natDegree_sub_le _ _).trans
      (max_le hD_degk ((natDegree_C_mul_le _ _).trans (by rw [natDegree_tildeGram hN hk_le])))
  have hF_ck : F.coeff k = 0 := by
    simp only [F, c, coeff_sub, coeff_C_mul]
    rw [show (tildeGram N k).coeff k = (tildeGram N k).leadingCoeff by
      rw [leadingCoeff, natDegree_tildeGram hN hk_le]]
    rw [div_mul_cancel₀ _ (leadingCoeff_tildeGram_pos hN hk_le).ne', sub_self]
  have hDF : discreteEquidistantInner N D F = 0 := by
    cases k with
    | zero =>
      have hF0 : F = 0 := by
        rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hF_degk), hF_ck, map_zero]
      rw [hF0, discreteEquidistantInner_def, discreteInner_zero_right]
    | succ j =>
      exact hD_lt F (Nat.lt_succ_of_le
        (natDegree_le_of_natDegree_le_succ_of_coeff_eq_zero hF_degk hF_ck))
  have hDD : discreteEquidistantInner N D D = 0 := by
    have hD_decomp : D = C c * tildeGram N k + F := by simp [F]
    conv_lhs => rhs; rw [hD_decomp]
    rw [discreteEquidistantInner_def, discreteInner_add_right, discreteInner_C_mul_right]
    simp only [← discreteEquidistantInner_def, hD_tk, hDF, mul_zero, add_zero]
  exact sub_eq_zero.mp (eq_zero_of_discreteEquidistantInner_self_eq_zero (hD_degk.trans hk_le) hDD)

private theorem tildeGram_eq_gramPoly {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) :
    tildeGram N m = gramPoly N m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => exact tildeGram_zero N
    | 1 => rw [tildeGram_one hN, tildeGram_zero N, gramPoly_one]
    | k + 2 =>
      rw [tildeGram_succ_succ hm, ih (k + 1) (by omega) (by omega),
        ih k (by omega) (by omega), gramPoly_succ_succ]

/-- Identification of the rescaled discrete Rodrigues polynomial with `gramPoly N m` for `m ≤ N`:
`Q_{N, m}((N / 2)(X + 1)) = √((2m)! (m!)^2 C(N + m + 1, 2m + 1)) G_m(X)`. -/
theorem rodriguesGramPoly_comp_affine_eq_smul_gramPoly {N m : ℕ} (hm : m ≤ N) :
    (rodriguesGramPoly N m).comp (C ((N : ℝ) / 2) * (X + 1)) =
      C (Real.sqrt (((2 * m).factorial : ℝ) * (m.factorial : ℝ) ^ 2 *
        ((N + m + 1).choose (2 * m + 1) : ℝ))) * gramPoly N m := by
  by_cases hN : N = 0
  · subst hN
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    simp
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
    have h := congrArg (C (rodNormConst N m) * ·) (tildeGram_eq_gramPoly hN1 hm)
    simp only [tildeGram, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (rodNormConst_pos hm).ne', map_one, one_mul] at h
    exact h

/-! ### Discrete orthonormality, linear independence, and Fourier–Gram basis expansion -/

/-- **Discrete Orthonormality of Gram Polynomials**: for all `k ≤ N` and `l ≤ N`,
`discreteEquidistantInner N (gramPoly N k) (gramPoly N l) = δ_{k, l}`. -/
theorem discreteEquidistantInner_gramPoly {N k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) :
    discreteEquidistantInner N (gramPoly N k) (gramPoly N l) = if k = l then 1 else 0 := by
  by_cases hN : N = 0
  · subst hN
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hl
    simp [discreteEquidistantInner_apply]
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
    rw [← tildeGram_eq_gramPoly hN1 hk, ← tildeGram_eq_gramPoly hN1 hl]
    exact discreteEquidistantInner_tildeGram hN1 hk hl

private theorem discreteEquidistantInner_sum_gramPoly {N M : ℕ} (hMN : M ≤ N)
    (c : Fin (M + 1) → ℝ) (k : Fin (M + 1)) :
    discreteEquidistantInner N (∑ m : Fin (M + 1), C (c m) * gramPoly N m) (gramPoly N k) =
      c k := by
  rw [discreteEquidistantInner_def, discreteInner_sum_left]
  have hterm : ∀ m : Fin (M + 1),
      discreteInner Finset.univ (equidistantSymmNode N)
          (C (c m) * gramPoly N m) (gramPoly N k) =
        if m = k then c m else 0 := fun m ↦ by
    rw [discreteInner_C_mul_left, ← discreteEquidistantInner_def,
      discreteEquidistantInner_gramPoly (by omega) (by omega)]
    by_cases hmk : m = k
    · subst hmk; simp
    · have hval : (m : ℕ) ≠ (k : ℕ) := mt Fin.ext hmk
      simp [hmk, hval]
  simp_rw [hterm]
  simp

/-- The family `(gramPoly N 0, …, gramPoly N N)` is linearly independent over `ℝ`. -/
theorem linearIndependent_gramPoly (N : ℕ) :
    LinearIndependent ℝ (fun m : Fin (N + 1) ↦ gramPoly N m) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have hsum : ∑ m : Fin (N + 1), C (g m) * gramPoly N m = 0 := by
    simpa only [smul_eq_C_mul] using hg
  have h := congrArg (fun p ↦ discreteEquidistantInner N p (gramPoly N k)) hsum
  rw [discreteEquidistantInner_sum_gramPoly le_rfl g k, discreteEquidistantInner_def,
    discreteInner_zero_left] at h
  exact h

private theorem exists_eq_sum_gramPoly {N M : ℕ} (hMN : M ≤ N) {p : ℝ[X]}
    (hp : p.natDegree ≤ M) :
    ∃ c : Fin (M + 1) → ℝ, p = ∑ m : Fin (M + 1), C (c m) * gramPoly N m := by
  induction M generalizing p with
  | zero =>
    refine ⟨fun _ ↦ p.coeff 0 * Real.sqrt ((N : ℝ) + 1), ?_⟩
    rw [Fin.sum_univ_one, Fin.val_zero, gramPoly_zero, ← map_mul, mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', mul_one]
    exact eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
  | succ d ih =>
    let a : ℝ := p.coeff (d + 1) / (gramPoly N (d + 1)).leadingCoeff
    let q : ℝ[X] := p - C a * gramPoly N (d + 1)
    have hq_deg1 : q.natDegree ≤ d + 1 :=
      (natDegree_sub_le _ _).trans
        (max_le hp ((natDegree_C_mul_le _ _).trans (natDegree_gramPoly_le N (d + 1))))
    have hq_cd1 : q.coeff (d + 1) = 0 := by
      simp only [q, a, coeff_sub, coeff_C_mul]
      rw [show (gramPoly N (d + 1)).coeff (d + 1) = (gramPoly N (d + 1)).leadingCoeff by
        rw [leadingCoeff, natDegree_gramPoly hMN]]
      rw [div_mul_cancel₀ _ (leadingCoeff_gramPoly_pos hMN).ne', sub_self]
    have hq_deg : q.natDegree ≤ d :=
      natDegree_le_of_natDegree_le_succ_of_coeff_eq_zero hq_deg1 hq_cd1
    obtain ⟨c₀, hc₀⟩ := ih (by omega) hq_deg
    refine ⟨Fin.snoc c₀ a, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last, ← hc₀, q]
    ring

/-- **Fourier–Gram Basis Expansion**: for `M ≤ N` and `p.natDegree ≤ M`, `p` equals its truncated
Fourier–Gram series `∑_{m=0}^M u_N(p, G_m) G_m`. -/
theorem poly_eq_sum_gramPoly {N M : ℕ} (hMN : M ≤ N) {p : ℝ[X]} (hp : p.natDegree ≤ M) :
    p = ∑ m : Fin (M + 1), C (discreteEquidistantInner N p (gramPoly N m)) * gramPoly N m := by
  obtain ⟨c, hc⟩ := exists_eq_sum_gramPoly hMN hp
  have hcoeff : ∀ m : Fin (M + 1), c m = discreteEquidistantInner N p (gramPoly N m) := fun m ↦ by
    have h := discreteEquidistantInner_sum_gramPoly hMN c m
    rw [← hc] at h
    exact h.symm
  conv_lhs => rw [hc]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [hcoeff m]

/-- **Uniqueness and Existence of Fourier–Gram Expansion**: for `M ≤ N` and `p.natDegree ≤ M`,
there exists a unique coefficient tuple `c : Fin (M + 1) → ℝ` with
`p = ∑ m : Fin (M + 1), C (c m) * gramPoly N m`. -/
theorem existsUnique_poly_eq_sum_gramPoly {N M : ℕ} (hMN : M ≤ N) {p : ℝ[X]}
    (hp : p.natDegree ≤ M) :
    ∃! c : Fin (M + 1) → ℝ, p = ∑ m : Fin (M + 1), C (c m) * gramPoly N m := by
  refine ⟨fun m ↦ discreteEquidistantInner N p (gramPoly N m), poly_eq_sum_gramPoly hMN hp, ?_⟩
  intro c hc
  funext m
  have h := discreteEquidistantInner_sum_gramPoly hMN c m
  rw [← hc] at h
  exact h.symm

/-- **Parseval's Identity for Gram Polynomials**: for `M ≤ N` and polynomials `p, q : ℝ[X]` of
natural degree at most `M`,
`u_N(p, q) = ∑_{m=0}^M u_N(p, G_m) u_N(q, G_m)`. -/
theorem discreteEquidistantInner_eq_parseval {N M : ℕ} (hMN : M ≤ N) {p q : ℝ[X]}
    (hp : p.natDegree ≤ M) (hq : q.natDegree ≤ M) :
    discreteEquidistantInner N p q =
      ∑ m : Fin (M + 1),
        discreteEquidistantInner N p (gramPoly N m) *
          discreteEquidistantInner N q (gramPoly N m) := by
  let cp : Fin (M + 1) → ℝ := fun m ↦ discreteEquidistantInner N p (gramPoly N m)
  let cq : Fin (M + 1) → ℝ := fun m ↦ discreteEquidistantInner N q (gramPoly N m)
  have hp_exp : p = ∑ m : Fin (M + 1), C (cp m) * gramPoly N m := poly_eq_sum_gramPoly hMN hp
  have hq_exp : q = ∑ m : Fin (M + 1), C (cq m) * gramPoly N m := poly_eq_sum_gramPoly hMN hq
  change discreteEquidistantInner N p q = ∑ m : Fin (M + 1), cp m * cq m
  rw [hp_exp, hq_exp, discreteEquidistantInner_def, discreteInner_sum_left]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [discreteInner_C_mul_left, discreteInner_comm, ← discreteEquidistantInner_def,
    discreteEquidistantInner_sum_gramPoly hMN]

/-- Diagonal Parseval identity: for `M ≤ N` and `p.natDegree ≤ M`,
`u_N(p, p) = ∑_{m=0}^M u_N(p, G_m)^2`. -/
theorem discreteEquidistantInner_self_eq_parseval {N M : ℕ} (hMN : M ≤ N) {p : ℝ[X]}
    (hp : p.natDegree ≤ M) :
    discreteEquidistantInner N p p =
      ∑ m : Fin (M + 1), discreteEquidistantInner N p (gramPoly N m) ^ 2 := by
  simpa only [sq] using discreteEquidistantInner_eq_parseval hMN hp hp

/-! ### Concrete positive and sharpness witnesses -/

/-- Closed-form evaluation of `gramPoly 4 2`: `√(2 / 7) * (2 X^2 - 1)`. -/
theorem gramPoly_four_two :
    gramPoly 4 2 = C (Real.sqrt (2 / 7)) * (C 2 * X ^ 2 - 1) := by
  have ha0 : gramRecAlpha 4 0 = Real.sqrt 2 := by
    rw [gramRecAlpha_def]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have ha1 : gramRecAlpha 4 1 = 2 * Real.sqrt (5 / 7) := by
    rw [gramRecAlpha_def]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  rw [gramPoly_succ_succ, gramPoly_one, gramPoly_zero, gramGamma_succ, ha0, ha1]
  have hs5 : Real.sqrt (((4 : ℕ) : ℝ) + 1) = Real.sqrt 5 := by norm_num
  rw [hs5]
  have hs57 : Real.sqrt (5 / 7) ^ 2 = 5 / 7 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs5' : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs27 : Real.sqrt (2 / 7) ^ 2 = 2 / 7 := Real.sq_sqrt (by norm_num)
  have hc1 : 2 * Real.sqrt (5 / 7) * (Real.sqrt 2 * (Real.sqrt 5)⁻¹) =
      Real.sqrt (2 / 7) * 2 := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    field_simp
    ring_nf
    rw [hs57, hs2, hs5', hs27]
    norm_num
  have hc2 : 2 * Real.sqrt (5 / 7) / Real.sqrt 2 * (Real.sqrt 5)⁻¹ =
      Real.sqrt (2 / 7) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    field_simp
    ring_nf
    rw [hs57, hs2, hs5', hs27]
    norm_num
  calc C (2 * Real.sqrt (5 / 7)) * X * (C (Real.sqrt 2) * X * C ((Real.sqrt 5)⁻¹)) -
        C (2 * Real.sqrt (5 / 7) / Real.sqrt 2) * C ((Real.sqrt 5)⁻¹)
      = C (2 * Real.sqrt (5 / 7) * (Real.sqrt 2 * (Real.sqrt 5)⁻¹)) * X ^ 2 -
          C (2 * Real.sqrt (5 / 7) / Real.sqrt 2 * (Real.sqrt 5)⁻¹) := by
        simp only [map_mul]; ring
    _ = C (Real.sqrt (2 / 7) * 2) * X ^ 2 - C (Real.sqrt (2 / 7)) := by rw [hc1, hc2]
    _ = C (Real.sqrt (2 / 7)) * (C 2 * X ^ 2 - 1) := by
        simp only [map_mul]; ring

/-- Concrete Fourier–Gram expansion of `X ^ 2` on the `5`-point grid (`N = 4, M = 2`):
`X^2 = (√5 / 2) G_0 + (√(7 / 8)) G_2`. -/
theorem X_sq_eq_sum_gramPoly_four :
    (X ^ 2 : ℝ[X]) =
      C (Real.sqrt 5 / 2) * gramPoly 4 0 + C (Real.sqrt (7 / 8)) * gramPoly 4 2 := by
  have h := poly_eq_sum_gramPoly (N := 4) (M := 2) (by omega) (p := X ^ 2) (by simp)
  rw [Fin.sum_univ_three] at h
  have hc0 : discreteEquidistantInner 4 (X ^ 2) (gramPoly 4 0) = Real.sqrt 5 / 2 := by
    rw [discreteEquidistantInner_apply, Fin.sum_univ_five]
    simp only [equidistantSymmNode_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
      gramPoly_zero, eval_pow, eval_X, eval_C]
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs5_ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    norm_num
    field_simp [hs5_ne]
    nlinarith [hs5]
  have hc1 : discreteEquidistantInner 4 (X ^ 2) (gramPoly 4 1) = 0 := by
    have hcomp := discreteEquidistantInner_comp_neg_X 4 (X ^ 2) (gramPoly 4 1)
    have hX2 : (-X : ℝ[X]) ^ 2 = X ^ 2 := by ring
    rw [pow_comp, X_comp, hX2, gramPoly_comp_neg_X 4 1, pow_one, map_neg, map_one, neg_one_mul,
      discreteEquidistantInner_def, discreteInner_neg_right, ← discreteEquidistantInner_def]
      at hcomp
    linarith
  have hc2 : discreteEquidistantInner 4 (X ^ 2) (gramPoly 4 2) = Real.sqrt (7 / 8) := by
    rw [discreteEquidistantInner_apply, Fin.sum_univ_five]
    simp only [equidistantSymmNode_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
      gramPoly_four_two, eval_pow, eval_mul, eval_sub, eval_X, eval_C, eval_one]
    trans (7 / 4 : ℝ) * Real.sqrt (2 / 7)
    · norm_num; ring
    · refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
  rw [Fin.val_zero, Fin.val_one, Fin.val_two, hc0, hc1, hc2, map_zero, zero_mul, add_zero] at h
  exact h

/-- Concrete evaluation of `sum_rodriguesGramPoly_sq` at `N = 3, m = 2`: `576`. -/
theorem sum_rodriguesGramPoly_sq_three_two :
    ∑ i ∈ Finset.range 4, (rodriguesGramPoly 3 2).eval (i : ℝ) ^ 2 = 576 := by
  rw [sum_rodriguesGramPoly_sq]
  norm_num [Nat.factorial]

/-- Sharpness witness for `m ≤ N`: for every `N : ℕ`, `gramPoly N (N + 1) = 0` because the
Dahlquist–Björck denominator `(N + 1)^2 - (N + 1)^2` vanishes at `m = N`. -/
theorem gramPoly_succ_self_eq_zero (N : ℕ) : gramPoly N (N + 1) = 0 := by
  have halpha : gramRecAlpha N N = 0 := by
    rw [gramRecAlpha_def, sub_self, div_zero, Real.sqrt_zero, mul_zero]
  cases N with
  | zero => exact gramPoly_zero_one
  | succ k =>
    have hgamma : gramGamma (k + 1) (k + 1) = 0 := by
      rw [gramGamma_succ, halpha, zero_div]
    rw [gramPoly_succ_succ, halpha, hgamma, map_zero]
    ring

/-- Sharpness of `k, l ≤ N` in `discreteEquidistantInner_gramPoly`: at `m = N + 1`, the diagonal
inner product vanishes rather than equalling `1`. -/
theorem discreteEquidistantInner_gramPoly_succ_self_ne_one (N : ℕ) :
    discreteEquidistantInner N (gramPoly N (N + 1)) (gramPoly N (N + 1)) ≠ 1 := by
  rw [gramPoly_succ_self_eq_zero, discreteEquidistantInner_def, discreteInner_zero_left]
  exact zero_ne_one

/-- Sharpness of `hm : m ≤ N` in `rodriguesGramPoly_comp_affine_eq_smul_gramPoly`: at `N = 1`,
`m = 2`, the rescaled Rodrigues polynomial is nonzero of degree `2` while the Gram-side expression
vanishes. -/
theorem rodriguesGramPoly_one_two_comp_ne_smul_gramPoly :
    (rodriguesGramPoly 1 2).comp (C ((1 : ℝ) / 2) * (X + 1)) ≠
      C (Real.sqrt (((2 * 2).factorial : ℝ) * ((2 : ℕ).factorial : ℝ) ^ 2 *
        ((1 + 2 + 1).choose (2 * 2 + 1) : ℝ))) * gramPoly 1 2 := by
  rw [gramPoly_succ_self_eq_zero 1, mul_zero]
  have h1 := affine_arg_natDegree (N := 1) (le_refl 1)
  norm_num at h1
  have hdeg : ((rodriguesGramPoly 1 2).comp (C ((1 : ℝ) / 2) * (X + 1))).natDegree = 2 := by
    rw [natDegree_comp, natDegree_rodriguesGramPoly, h1, mul_one]
  exact ne_zero_of_natDegree_gt (n := 0) (by rw [hdeg]; omega)

/-- Sharpness of `hp : p.natDegree ≤ M` in `poly_eq_sum_gramPoly`: when `M < N`,
`gramPoly N (M + 1)` is orthogonal to `gramPoly N 0, …, gramPoly N M` and therefore does not equal
its degree-`M` Fourier–Gram projection `0`. -/
theorem gramPoly_ne_sum_gramPoly_of_lt {N M : ℕ} (hMN : M < N) :
    gramPoly N (M + 1) ≠
      ∑ m : Fin (M + 1),
        C (discreteEquidistantInner N (gramPoly N (M + 1)) (gramPoly N m)) * gramPoly N m := by
  have hzero : ∑ m : Fin (M + 1),
      C (discreteEquidistantInner N (gramPoly N (M + 1)) (gramPoly N m)) * gramPoly N m = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hne : M + 1 ≠ (m : ℕ) := by omega
    rw [discreteEquidistantInner_gramPoly hMN (by omega)]
    simp [hne]
  rw [hzero]
  exact gramPoly_ne_zero hMN

end PaperLib.Polynomial
