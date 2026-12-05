module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Generalized Hypergeometric Series, Quadratic-Lattice Difference Operators, and Racah Polynomials

This module develops generalized hypergeometric series `ₚF_q`, second-order integer-lattice
difference operators with Odake–Sasaki gauge similarity and bidiagonal eigenfunction criteria, the
unconditional commutative-ring bidiagonal action of quadratic-coefficient difference operators on
the `(2t + 1)`-weighted quadratic-lattice Newton basis, and univariate Racah polynomials:

1. **Generalized hypergeometric series `ₚF_q`** (`Hypergeometric.generalizedCoeff`,
   `Hypergeometric.generalized`, `Hypergeometric.terminatingGeneralized`,
   `Hypergeometric.terminating4F3One`): rising-Pochhammer terms over fields, recurrences,
   negative-integer termination, symmetries, base change, and bridges to `ordinaryHypergeometric`
   (`₂F₁`) and `Complex.regularizedHGFunCoeff`.
2. **Second-order difference operators** (`Hypergeometric.secondOrderDiffOp`): Odake–Sasaki gauge
   similarity, finite-basis bidiagonal eigenfunction criterion, and two-point uniqueness.
3. **Quadratic lattice and weighted Newton basis** (`Hypergeometric.quadLattice`,
   `Hypergeometric.quadFallingBasis`, `Hypergeometric.weightedQuadBasis`): reflection symmetry,
   Pochhammer factorization, shift/difference identities, and unconditional ring-level bidiagonal
   action of quadratic-coefficient difference operators.
4. **Racah polynomials** (`Hypergeometric.racahPolynomial`): degree bound, origin value, degree-`1`
   formula, `₄F₃(1)` quadratic-lattice evaluation, base change, and nontrivial `ℚ`/`ℤ` witnesses.

## Main declarations

* `Hypergeometric.generalizedCoeff`, `Hypergeometric.generalized`,
  `Hypergeometric.terminatingGeneralized`, `Hypergeometric.terminating4F3One`,
  `Hypergeometric.generalizedCoeff_two_one_eq_ordinaryHypergeometricCoefficient`,
  `Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric`,
  `Hypergeometric.gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff`.
* `Hypergeometric.secondOrderDiffOp`, `Hypergeometric.mul_gauge_threeTerm_eq`,
  `Hypergeometric.normalized_threeTerm_eq_zero_iff_secondOrderDiffOp`,
  `Hypergeometric.div_gauge_threeTerm_eq_zero_iff`, `Hypergeometric.map_sum_eq_smul_of_bidiagonal`,
  `Hypergeometric.secondOrderDiffOp_sum_eq_smul_of_bidiagonal`,
  `Hypergeometric.eq_of_secondOrderDiffOp_eq`.
* `Hypergeometric.quadLattice`, `Hypergeometric.quadFallingBasis`,
  `Hypergeometric.weightedQuadBasis`, `Hypergeometric.secondOrderDiffOp_weightedQuadBasis_zero`,
  `Hypergeometric.secondOrderDiffOp_weightedQuadBasis_of_one_le`,
  `Hypergeometric.secondOrderDiffOp_sum_weightedQuadBasis_eq_smul`.
* `Hypergeometric.racahPolynomial`, `Hypergeometric.racahPolynomial_natDegree_le`,
  `Hypergeometric.racahPolynomial_eval_lattice`,
  `Hypergeometric.racahPolynomial_eval_quadLattice_of_add_eq_zero`,
  `Hypergeometric.map_racahPolynomial`.
-/

@[expose] public section

namespace Hypergeometric
open Finset Polynomial
/-! ### 1. Generalized Hypergeometric Series `ₚF_q` -/
private lemma ascPochhammer_eval_eq_prod_range {R : Type*} [CommSemiring R] (k : ℕ) (a : R) :
    (ascPochhammer R k).eval a = ∏ j ∈ range k, (a + j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

private lemma map_ascPochhammer_eval {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (k : ℕ) (a : R) :
    f ((ascPochhammer R k).eval a) = (ascPochhammer S k).eval (f a) := by
  rw [← eval_map_apply, ascPochhammer_map]

private lemma poly_eval_sum {R ι : Type*} [CommSemiring R] (s : Finset ι) (p : ι → R[X]) (x : R) :
    (∑ k ∈ s, p k).eval x = ∑ k ∈ s, (p k).eval x := map_sum (evalRingHom x) p s

private lemma complex_gamma_add_nat_eq_mul_ascPochhammer {w : ℂ} (k : ℕ)
    (hw : ∀ n < k, w + (n : ℂ) ≠ 0) :
    Complex.Gamma (w + k) = Complex.Gamma w * (ascPochhammer ℂ k).eval w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hwk : w + (k : ℂ) ≠ 0 := hw k (Nat.lt_succ_self k)
    have hadd : w + ((k + 1 : ℕ) : ℂ) = (w + k) + 1 := by push_cast; ring
    rw [hadd, Complex.Gamma_add_one (w + k) hwk, ih (fun n hn ↦ hw n (Nat.lt_succ_of_lt hn)),
      ascPochhammer_succ_eval]; ring

section GeneralizedCoeff
variable {K : Type*} [Field K] {p q : ℕ}
/-- The `k`-th term `((∏ i, (a i)_k) * z^k) / (k! * ∏ j, (b j)_k)` of `ₚF_q(a; b; z)`. -/
noncomputable def generalizedCoeff (a : Fin p → K) (b : Fin q → K) (z : K) (k : ℕ) : K :=
  ((∏ i : Fin p, (ascPochhammer K k).eval (a i)) * z ^ k) /
    ((k.factorial : K) * ∏ j : Fin q, (ascPochhammer K k).eval (b j))

/-- Definitional expansion of `Hypergeometric.generalizedCoeff`. -/
theorem generalizedCoeff_def (a : Fin p → K) (b : Fin q → K) (z : K) (k : ℕ) :
    generalizedCoeff a b z k = ((∏ i : Fin p, (ascPochhammer K k).eval (a i)) * z ^ k) /
      ((k.factorial : K) * ∏ j : Fin q, (ascPochhammer K k).eval (b j)) := rfl

/-- Initial value `c_0(a; b; z) = 1`. -/
@[simp, grind =] theorem generalizedCoeff_zero (a : Fin p → K) (b : Fin q → K) (z : K) :
    generalizedCoeff a b z 0 = 1 := by simp [generalizedCoeff_def]

/-- Vanishing at `z = 0` for `k ≠ 0`. -/
@[simp, grind =] theorem generalizedCoeff_zero_arg (a : Fin p → K) (b : Fin q → K) {k : ℕ}
    (hk : k ≠ 0) : generalizedCoeff a b 0 k = 0 := by simp [generalizedCoeff_def, zero_pow hk]

/-- Multiplicative recurrence for consecutive generalized hypergeometric terms when the `(k + 1)`-th
denominator is nonzero in `K`. -/
theorem mul_generalizedCoeff_succ (a : Fin p → K) (b : Fin q → K) (z : K) (k : ℕ)
    (hk : ((k + 1).factorial : K) ≠ 0)
    (hb : ∀ j : Fin q, (ascPochhammer K (k + 1)).eval (b j) ≠ 0) :
    ((k + 1 : K) * ∏ j : Fin q, (b j + k)) * generalizedCoeff a b z (k + 1) =
      ((∏ i : Fin p, (a i + k)) * z) * generalizedCoeff a b z k := by
  have hfac : ((k + 1).factorial : K) = (k + 1 : K) * (k.factorial : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk1 : (k + 1 : K) ≠ 0 := left_ne_zero_of_mul (hfac ▸ hk)
  have hkf : (k.factorial : K) ≠ 0 := right_ne_zero_of_mul (hfac ▸ hk)
  have hprod_bk : (∏ j : Fin q, (ascPochhammer K k).eval (b j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ left_ne_zero_of_mul (ascPochhammer_succ_eval k (b j) ▸ hb j)
  have hprod_step : (∏ j : Fin q, (b j + (k : K))) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ right_ne_zero_of_mul (ascPochhammer_succ_eval k (b j) ▸ hb j)
  have hnum : (∏ i : Fin p, (ascPochhammer K (k + 1)).eval (a i)) =
      (∏ i : Fin p, (ascPochhammer K k).eval (a i)) * ∏ i : Fin p, (a i + k) := by
    simp_rw [ascPochhammer_succ_eval, prod_mul_distrib]
  have hden : (∏ j : Fin q, (ascPochhammer K (k + 1)).eval (b j)) =
      (∏ j : Fin q, (ascPochhammer K k).eval (b j)) * ∏ j : Fin q, (b j + k) := by
    simp_rw [ascPochhammer_succ_eval, prod_mul_distrib]
  rw [generalizedCoeff_def, generalizedCoeff_def, hnum, hden, hfac, pow_succ]
  field_simp [hk1, hkf, hprod_bk, hprod_step]

/-- Ratio-step recurrence for `generalizedCoeff a b z (k + 1)` under nonvanishing denominator. -/
theorem generalizedCoeff_succ (a : Fin p → K) (b : Fin q → K) (z : K) (k : ℕ)
    (hk : ((k + 1).factorial : K) ≠ 0)
    (hb : ∀ j : Fin q, (ascPochhammer K (k + 1)).eval (b j) ≠ 0) :
    generalizedCoeff a b z (k + 1) =
      (((∏ i : Fin p, (a i + k)) * z) / ((k + 1 : K) * ∏ j : Fin q, (b j + k))) *
        generalizedCoeff a b z k := by
  have hfac : ((k + 1).factorial : K) = (k + 1 : K) * (k.factorial : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk1 : (k + 1 : K) ≠ 0 := left_ne_zero_of_mul (hfac ▸ hk)
  have hstep : (∏ j : Fin q, (b j + (k : K))) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ right_ne_zero_of_mul (ascPochhammer_succ_eval k (b j) ▸ hb j)
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hk1 hstep), mul_comm,
    mul_generalizedCoeff_succ a b z k hk hb]

/-- Consecutive term ratio `generalizedCoeff a b z (k + 1) / generalizedCoeff a b z k`. -/
theorem generalizedCoeff_succ_div_self (a : Fin p → K) (b : Fin q → K) (z : K) (k : ℕ)
    (hc : generalizedCoeff a b z k ≠ 0) (hk : (k + 1 : K) ≠ 0)
    (hb : ∀ j : Fin q, b j + (k : K) ≠ 0) :
    generalizedCoeff a b z (k + 1) / generalizedCoeff a b z k =
      ((∏ i : Fin p, (a i + k)) * z) / ((k + 1 : K) * ∏ j : Fin q, (b j + k)) := by
  have hden_k : (k.factorial : K) * ∏ j : Fin q, (ascPochhammer K k).eval (b j) ≠ 0 := fun h0 ↦
    hc (by rw [generalizedCoeff_def, h0, div_zero])
  have hfac1 : ((k + 1).factorial : K) ≠ 0 := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact mul_ne_zero hk (left_ne_zero_of_mul hden_k)
  have hb1 : ∀ j : Fin q, (ascPochhammer K (k + 1)).eval (b j) ≠ 0 := fun j ↦ by
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero (prod_ne_zero_iff.mp (right_ne_zero_of_mul hden_k) j (mem_univ j)) (hb j)
  rw [generalizedCoeff_succ a b z k hfac1 hb1, mul_div_cancel_right₀ _ hc]

/-- If an upper parameter equals `-(m : K)` for `m < k`, then `generalizedCoeff a b z k = 0`. -/
theorem generalizedCoeff_neg_natCast_eq_zero_of_lt {a : Fin p → K} (b : Fin q → K) (z : K)
    {i₀ : Fin p} {m k : ℕ} (ha : a i₀ = -(m : K)) (hm : m < k) :
    generalizedCoeff a b z k = 0 := by
  have hzero : ∏ i : Fin p, (ascPochhammer K k).eval (a i) = 0 :=
    prod_eq_zero (mem_univ i₀) (ha ▸ ascPochhammer_eval_neg_natCast_of_lt hm)
  simp [generalizedCoeff_def, hzero]

/-- `Hypergeometric.generalizedCoeff` is invariant under permuting the upper parameters. -/
theorem generalizedCoeff_comp_perm_upper (a : Fin p → K) (b : Fin q → K) (z : K) (k : ℕ)
    (σ : Equiv.Perm (Fin p)) : generalizedCoeff (a ∘ σ) b z k = generalizedCoeff a b z k := by
  simp only [generalizedCoeff_def, Function.comp_apply]
  rw [Equiv.prod_comp σ (fun i ↦ (ascPochhammer K k).eval (a i))]

/-- `Hypergeometric.generalizedCoeff` is invariant under permuting the lower parameters. -/
theorem generalizedCoeff_comp_perm_lower (a : Fin p → K) (b : Fin q → K) (z : K) (k : ℕ)
    (τ : Equiv.Perm (Fin q)) : generalizedCoeff a (b ∘ τ) z k = generalizedCoeff a b z k := by
  simp only [generalizedCoeff_def, Function.comp_apply]
  rw [Equiv.prod_comp τ (fun j ↦ (ascPochhammer K k).eval (b j))]

/-- At `(p, q) = (2, 1)`, `generalizedCoeff` equals `ordinaryHypergeometricCoefficient * z^k`. -/
theorem generalizedCoeff_two_one_eq_ordinaryHypergeometricCoefficient (a₀ a₁ b₀ z : K) (k : ℕ) :
    generalizedCoeff ![a₀, a₁] ![b₀] z k =
      ordinaryHypergeometricCoefficient a₀ a₁ b₀ k * z ^ k := by
  rw [generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv, mul_inv]; ring

/-- Degree-`m` partial sum `∑ k ∈ range (m + 1), generalizedCoeff a b z k` of `ₚF_q(a; b; z)`. -/
noncomputable def terminatingGeneralized (m : ℕ) (a : Fin p → K) (b : Fin q → K) (z : K) : K :=
  ∑ k ∈ range (m + 1), generalizedCoeff a b z k

/-- Definitional expansion of `Hypergeometric.terminatingGeneralized`. -/
theorem terminatingGeneralized_def (m : ℕ) (a : Fin p → K) (b : Fin q → K) (z : K) :
    terminatingGeneralized m a b z = ∑ k ∈ range (m + 1), generalizedCoeff a b z k := rfl

/-- Initial value `terminatingGeneralized 0 a b z = 1`. -/
@[simp, grind =] theorem terminatingGeneralized_zero (a : Fin p → K) (b : Fin q → K) (z : K) :
    terminatingGeneralized 0 a b z = 1 := by simp [terminatingGeneralized_def]

/-- Origin evaluation `terminatingGeneralized m a b 0 = 1`. -/
@[simp, grind =] theorem terminatingGeneralized_zero_arg (m : ℕ) (a : Fin p → K) (b : Fin q → K) :
    terminatingGeneralized m a b 0 = 1 := by
  rw [terminatingGeneralized_def, sum_eq_single 0 (fun k _ hk ↦ generalizedCoeff_zero_arg a b hk)]
  · exact generalizedCoeff_zero a b 0
  · simp

/-- Extending the truncation index above `a i₀ = -(m : K)` leaves the finite sum unchanged. -/
theorem terminatingGeneralized_eq_sum_range_of_le {m M : ℕ} {a : Fin p → K} (b : Fin q → K)
    (z : K) {i₀ : Fin p} (ha : a i₀ = -(m : K)) (hm : m ≤ M) :
    terminatingGeneralized m a b z = ∑ k ∈ range (M + 1), generalizedCoeff a b z k := by
  rw [terminatingGeneralized_def]
  refine sum_subset (range_mono (Nat.succ_le_succ hm)) fun k _ hkm ↦ ?_
  have hlt : m < k := Nat.lt_of_not_ge fun hle ↦ hkm (mem_range.mpr (Nat.lt_succ_of_le hle))
  exact generalizedCoeff_neg_natCast_eq_zero_of_lt b z ha hlt

/-- `Hypergeometric.terminatingGeneralized` is invariant under permuting the upper parameters. -/
theorem terminatingGeneralized_comp_perm_upper (m : ℕ) (a : Fin p → K) (b : Fin q → K) (z : K)
    (σ : Equiv.Perm (Fin p)) :
    terminatingGeneralized m (a ∘ σ) b z = terminatingGeneralized m a b z := by
  simp_rw [terminatingGeneralized_def, generalizedCoeff_comp_perm_upper]

/-- `Hypergeometric.terminatingGeneralized` is invariant under permuting the lower parameters. -/
theorem terminatingGeneralized_comp_perm_lower (m : ℕ) (a : Fin p → K) (b : Fin q → K) (z : K)
    (τ : Equiv.Perm (Fin q)) :
    terminatingGeneralized m a (b ∘ τ) z = terminatingGeneralized m a b z := by
  simp_rw [terminatingGeneralized_def, generalizedCoeff_comp_perm_lower]

/-- The terminating unit-argument `₄F₃(-m, a₁, a₂, a₃; b₁, b₂, b₃; 1)` hypergeometric sum. -/
noncomputable def terminating4F3One (m : ℕ) (a₁ a₂ a₃ b₁ b₂ b₃ : K) : K :=
  terminatingGeneralized m ![-(m : K), a₁, a₂, a₃] ![b₁, b₂, b₃] 1

/-- Definitional expansion of `Hypergeometric.terminating4F3One`. -/
theorem terminating4F3One_def (m : ℕ) (a₁ a₂ a₃ b₁ b₂ b₃ : K) :
    terminating4F3One m a₁ a₂ a₃ b₁ b₂ b₃ =
      terminatingGeneralized m ![-(m : K), a₁, a₂, a₃] ![b₁, b₂, b₃] 1 := rfl

/-- Initial value `terminating4F3One 0 a₁ a₂ a₃ b₁ b₂ b₃ = 1`. -/
@[simp, grind =] theorem terminating4F3One_zero (a₁ a₂ a₃ b₁ b₂ b₃ : K) :
    terminating4F3One 0 a₁ a₂ a₃ b₁ b₂ b₃ = 1 := terminatingGeneralized_zero _ _ 1

/-- Exact degree-`1` evaluation `1 - (a₁ * a₂ * a₃) / (b₁ * b₂ * b₃)` over any field `K`. -/
theorem terminating4F3One_one (a₁ a₂ a₃ b₁ b₂ b₃ : K) :
    terminating4F3One 1 a₁ a₂ a₃ b₁ b₂ b₃ = 1 - (a₁ * a₂ * a₃) / (b₁ * b₂ * b₃) := by
  rw [terminating4F3One_def, terminatingGeneralized_def, sum_range_succ, sum_range_one,
    generalizedCoeff_zero, generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, ascPochhammer_one, eval_X, pow_one, mul_one,
    Nat.factorial_one, Nat.cast_one, one_mul]; ring

/-- Symmetry of `Hypergeometric.terminating4F3One` under swapping `b₂` and `b₃`. -/
theorem terminating4F3One_swap_lower23 (m : ℕ) (a₁ a₂ a₃ b₁ b₂ b₃ : K) :
    terminating4F3One m a₁ a₂ a₃ b₁ b₂ b₃ = terminating4F3One m a₁ a₂ a₃ b₁ b₃ b₂ := by
  rw [terminating4F3One_def, terminating4F3One_def]
  have hswap : (![b₁, b₃, b₂] : Fin 3 → K) = ![b₁, b₂, b₃] ∘ Equiv.swap 1 2 := by
    funext j; fin_cases j <;> rfl
  rw [hswap, terminatingGeneralized_comp_perm_lower]
end GeneralizedCoeff

/-- Field homomorphisms commute with `Hypergeometric.generalizedCoeff`. -/
theorem map_generalizedCoeff {K L : Type*} [Field K] [Field L] (f : K →+* L) {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) (z : K) (k : ℕ) :
    f (generalizedCoeff a b z k) = generalizedCoeff (f ∘ a) (f ∘ b) (f z) k := by
  simp [generalizedCoeff_def, map_div₀, map_prod, map_ascPochhammer_eval]

/-- Field homomorphisms commute with `Hypergeometric.terminatingGeneralized`. -/
theorem map_terminatingGeneralized {K L : Type*} [Field K] [Field L] (f : K →+* L) {p q : ℕ}
    (m : ℕ) (a : Fin p → K) (b : Fin q → K) (z : K) :
    f (terminatingGeneralized m a b z) = terminatingGeneralized m (f ∘ a) (f ∘ b) (f z) := by
  simp [terminatingGeneralized_def, map_sum, map_generalizedCoeff]

/-- Field homomorphisms commute with `Hypergeometric.terminating4F3One`. -/
theorem map_terminating4F3One {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (m : ℕ) (a₁ a₂ a₃ b₁ b₂ b₃ : K) :
    f (terminating4F3One m a₁ a₂ a₃ b₁ b₂ b₃) =
      terminating4F3One m (f a₁) (f a₂) (f a₃) (f b₁) (f b₂) (f b₃) := by
  rw [terminating4F3One_def, terminating4F3One_def, map_terminatingGeneralized, map_one]; congr 1
  · funext i; fin_cases i <;> simp
  · funext j; fin_cases j <;> simp

/-- The generalized hypergeometric series `ₚF_q(a; b; z) = ∑' k, generalizedCoeff a b z k`. -/
noncomputable def generalized {K : Type*} [Field K] [TopologicalSpace K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) (z : K) : K := ∑' k : ℕ, generalizedCoeff a b z k

/-- Definitional expansion of `Hypergeometric.generalized`. -/
theorem generalized_def {K : Type*} [Field K] [TopologicalSpace K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) (z : K) :
    generalized a b z = ∑' k : ℕ, generalizedCoeff a b z k := rfl

/-- Origin value `generalized a b 0 = 1`. -/
@[simp, grind =] theorem generalized_zero {K : Type*} [Field K] [TopologicalSpace K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) : generalized a b 0 = 1 := by
  rw [generalized_def, tsum_eq_single 0 (fun k hk ↦ generalizedCoeff_zero_arg a b hk),
    generalizedCoeff_zero]

/-- When `a i₀ = -(m : K)`, `terminatingGeneralized m a b z` agrees with `generalized a b z`. -/
theorem terminatingGeneralized_eq_generalized {K : Type*} [Field K] [TopologicalSpace K] {p q : ℕ}
    {m : ℕ} {a : Fin p → K} (b : Fin q → K) (z : K) {i₀ : Fin p} (ha : a i₀ = -(m : K)) :
    terminatingGeneralized m a b z = generalized a b z := by
  rw [generalized_def, terminatingGeneralized_def, eq_comm]
  refine tsum_eq_sum fun k hk ↦ generalizedCoeff_neg_natCast_eq_zero_of_lt b z ha ?_
  exact Nat.lt_of_not_ge fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle))

/-- Over a topological field, `generalized ![a₀, a₁] ![b₀] z` equals `₂F₁ a₀ a₁ b₀ z`. -/
theorem generalized_two_one_eq_ordinaryHypergeometric
    {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] (a₀ a₁ b₀ z : K) :
    generalized ![a₀, a₁] ![b₀] z = ordinaryHypergeometric a₀ a₁ b₀ z := by
  rw [generalized_def, ordinaryHypergeometric_eq_tsum]
  exact tsum_congr fun k ↦ by
    rw [generalizedCoeff_two_one_eq_ordinaryHypergeometricCoefficient, smul_eq_mul]

/-- Over `ℂ`, when `b j + n ≠ 0` for all `j` and `n : ℕ`, multiplying
`Complex.regularizedHGFunCoeff` by `∏ j, Complex.Gamma (b j)` and `z ^ k` recovers
`Hypergeometric.generalizedCoeff a b z k`. -/
theorem gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff {p q : ℕ}
    (a : Fin p → ℂ) (b : Fin q → ℂ) (z : ℂ) (k : ℕ)
    (hb : ∀ j : Fin q, ∀ n : ℕ, b j + (n : ℂ) ≠ 0) :
    (∏ j : Fin q, Complex.Gamma (b j)) *
        Complex.regularizedHGFunCoeff
          (Multiset.ofList (List.ofFn a)) (Multiset.ofList (List.ofFn b)) k * z ^ k =
      generalizedCoeff a b z k := by
  have hgamma_ne : (∏ j : Fin q, Complex.Gamma (b j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ Complex.Gamma_ne_zero fun m hm ↦ hb j m (by rw [hm]; simp)
  have ha_prod : ((Multiset.ofList (List.ofFn a)).map (ascPochhammer ℂ k).eval).prod =
      ∏ i : Fin p, (ascPochhammer ℂ k).eval (a i) := by simp [Fin.prod_ofFn]
  have hb_prod : ((Multiset.ofList (List.ofFn b)).map fun x : ℂ ↦ Complex.Gamma (x + k)).prod =
      (∏ j : Fin q, Complex.Gamma (b j)) * ∏ j : Fin q, (ascPochhammer ℂ k).eval (b j) := by
    calc ((Multiset.ofList (List.ofFn b)).map fun x : ℂ ↦ Complex.Gamma (x + k)).prod
        = ∏ j : Fin q, Complex.Gamma (b j + k) := by simp [Fin.prod_ofFn]
      _ = ∏ j : Fin q, (Complex.Gamma (b j) * (ascPochhammer ℂ k).eval (b j)) :=
          prod_congr rfl fun j _ ↦ complex_gamma_add_nat_eq_mul_ascPochhammer k (fun n _ ↦ hb j n)
      _ = (∏ j : Fin q, Complex.Gamma (b j)) * ∏ j : Fin q, (ascPochhammer ℂ k).eval (b j) :=
          prod_mul_distrib
  rw [Complex.regularizedHGFunCoeff, generalizedCoeff_def, ha_prod, hb_prod]
  have hassoc : (k.factorial : ℂ) *
      ((∏ j : Fin q, Complex.Gamma (b j)) * ∏ j : Fin q, (ascPochhammer ℂ k).eval (b j)) =
      (∏ j : Fin q, Complex.Gamma (b j)) *
        ((k.factorial : ℂ) * ∏ j : Fin q, (ascPochhammer ℂ k).eval (b j)) := by ring
  rw [hassoc, mul_div_assoc', mul_div_mul_left _ _ hgamma_ne, div_mul_eq_mul_div]

/-! ### 2. Second-Order Difference Operators, Gauge Similarity, and Eigenfunction Theory -/
section DifferenceOperators
variable {R : Type*} [CommRing R]
/-- The `R`-linear second-order integer-lattice difference operator
`(secondOrderDiffOp B D f) n = B n * (f (n + 1) - f n) + D n * (f (n - 1) - f n)`. -/
def secondOrderDiffOp (B D : ℤ → R) : (ℤ → R) →ₗ[R] (ℤ → R) where
  toFun f n := B n * (f (n + 1) - f n) + D n * (f (n - 1) - f n)
  map_add' f g := by ext n; simp only [Pi.add_apply]; ring
  map_smul' r f := by ext n; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Definitional expansion of `Hypergeometric.secondOrderDiffOp`. -/
theorem secondOrderDiffOp_def (B D : ℤ → R) (f : ℤ → R) :
    secondOrderDiffOp B D f = fun n ↦ B n * (f (n + 1) - f n) + D n * (f (n - 1) - f n) := rfl

/-- Pointwise evaluation of `Hypergeometric.secondOrderDiffOp`. -/
@[simp, grind =] theorem secondOrderDiffOp_apply (B D : ℤ → R) (f : ℤ → R) (n : ℤ) :
    secondOrderDiffOp B D f n = B n * (f (n + 1) - f n) + D n * (f (n - 1) - f n) := rfl

/-- `Hypergeometric.secondOrderDiffOp` annihilates every constant sequence. -/
@[simp] theorem secondOrderDiffOp_const (B D : ℤ → R) (c : R) :
    secondOrderDiffOp B D (fun _ ↦ c) = 0 := by ext n; simp

/-- **Odake–Sasaki multiplicative gauge identity** splitting a three-term operator on `d * u` into
shifted first differences of `u` plus `μ * d n * u n`. -/
theorem mul_gauge_threeTerm_eq {L C A d : ℤ → R} (u : ℤ → R) {μ : R} {n : ℤ}
    (hd : L n * d (n + 1) + C n * d n + A n * d (n - 1) = μ * d n) :
    L n * (d (n + 1) * u (n + 1)) + C n * (d n * u n) + A n * (d (n - 1) * u (n - 1)) =
      L n * d (n + 1) * (u (n + 1) - u n) + A n * d (n - 1) * (u (n - 1) - u n) +
        μ * d n * u n := by linear_combination u n * hd

/-- Operator form of `Hypergeometric.mul_gauge_threeTerm_eq` via `secondOrderDiffOp`. -/
theorem mul_gauge_threeTerm_eq_secondOrderDiffOp {L C A d : ℤ → R} (u : ℤ → R) {μ : R} {n : ℤ}
    (hd : L n * d (n + 1) + C n * d n + A n * d (n - 1) = μ * d n) :
    L n * (d (n + 1) * u (n + 1)) + C n * (d n * u n) + A n * (d (n - 1) * u (n - 1)) =
      secondOrderDiffOp (fun k ↦ L k * d (k + 1)) (fun k ↦ A k * d (k - 1)) u n +
        μ * d n * u n := by rw [secondOrderDiffOp_apply]; exact mul_gauge_threeTerm_eq u hd

/-- Rewriting `L (n + 1) * u (n + 1) - A n * u n + D n * u (n - 1)` via `secondOrderDiffOp`. -/
theorem normalized_threeTerm_eq_secondOrderDiffOp_add {L A D : ℤ → R} (u : ℤ → R) {κ : R} {n : ℤ}
    (hκ : L (n + 1) + D n - A n = κ) :
    L (n + 1) * u (n + 1) - A n * u n + D n * u (n - 1) =
      secondOrderDiffOp (fun k ↦ L (k + 1)) D u n + κ * u n := by
  rw [secondOrderDiffOp_apply, ← hκ]; ring

/-- Equivalence between a normalized three-term recurrence and an eigenvalue equation for
`secondOrderDiffOp (fun k ↦ L (k + 1)) D` when `L (n + 1) + D n - A n = κ`. -/
theorem normalized_threeTerm_eq_zero_iff_secondOrderDiffOp {L A D : ℤ → R} (u : ℤ → R)
    {κ : R} {n : ℤ} (hκ : L (n + 1) + D n - A n = κ) :
    L (n + 1) * u (n + 1) - A n * u n + D n * u (n - 1) = 0 ↔
      secondOrderDiffOp (fun k ↦ L (k + 1)) D u n = -κ * u n := by
  rw [normalized_threeTerm_eq_secondOrderDiffOp_add u hκ, add_eq_zero_iff_eq_neg, neg_mul]
end DifferenceOperators

/-- Quotient gauge equivalence over a field `K` between monic and normalized three-term
recurrences when `d n = L n * d (n - 1)`, `d (n + 1) = L (n + 1) * d n`, and `d (n + 1) ≠ 0`. -/
theorem div_gauge_threeTerm_eq_zero_iff {K : Type*} [Field K] {L A D d g u : ℤ → K} {n : ℤ}
    (hd_curr : d n = L n * d (n - 1)) (hd_next : d (n + 1) = L (n + 1) * d n)
    (hd_next_ne : d (n + 1) ≠ 0) (hu_prev : u (n - 1) = g (n - 1) / d (n - 1))
    (hu_curr : u n = g n / d n) (hu_next : u (n + 1) = g (n + 1) / d (n + 1)) :
    g (n + 1) - A n * g n + (L n * D n) * g (n - 1) = 0 ↔
      L (n + 1) * u (n + 1) - A n * u n + D n * u (n - 1) = 0 := by
  have hd_curr_ne : d n ≠ 0 := right_ne_zero_of_mul (hd_next ▸ hd_next_ne)
  have hd_prev_ne : d (n - 1) ≠ 0 := right_ne_zero_of_mul (hd_curr ▸ hd_curr_ne)
  have hg_prev : g (n - 1) = d (n - 1) * u (n - 1) := by rw [hu_prev, mul_div_cancel₀ _ hd_prev_ne]
  have hg_curr : g n = d n * u n := by rw [hu_curr, mul_div_cancel₀ _ hd_curr_ne]
  have hg_next : g (n + 1) = d (n + 1) * u (n + 1) := by rw [hu_next, mul_div_cancel₀ _ hd_next_ne]
  have hfactor : g (n + 1) - A n * g n + (L n * D n) * g (n - 1) =
      d n * (L (n + 1) * u (n + 1) - A n * u n + D n * u (n - 1)) := by
    rw [hg_next, hg_curr, hg_prev, hd_next]; linear_combination -D n * u (n - 1) * hd_curr
  rw [hfactor, mul_eq_zero, or_iff_right hd_curr_ne]

/-- **Bidiagonal finite-basis eigenfunction criterion**: if `T : M →ₗ[R] M` acts lower-bidiagonally
on `φ 0, …, φ m` and `c k * eig k + c (k + 1) * sub (k + 1) = c k * eig m` for `k < m`, then
`∑ k ∈ range (m + 1), c k • φ k` is an eigenvector of `T` with eigenvalue `eig m`. -/
theorem map_sum_eq_smul_of_bidiagonal {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (T : M →ₗ[R] M) (φ : ℕ → M) (eig sub c : ℕ → R) (m : ℕ)
    (h0 : T (φ 0) = eig 0 • φ 0)
    (hstep : ∀ k, 1 ≤ k → k ≤ m → T (φ k) = eig k • φ k + sub k • φ (k - 1))
    (hrec : ∀ k, k < m → c k * eig k + c (k + 1) * sub (k + 1) = c k * eig m) :
    T (∑ k ∈ range (m + 1), c k • φ k) = eig m • ∑ k ∈ range (m + 1), c k • φ k := by
  rw [map_sum]; simp_rw [map_smul]; rw [sum_range_succ' (fun k ↦ c k • T (φ k)) m, h0, smul_smul]
  have htail : ∑ k ∈ range m, c (k + 1) • T (φ (k + 1)) =
      (∑ k ∈ range m, (c (k + 1) * eig (k + 1)) • φ (k + 1)) +
        ∑ k ∈ range m, (c (k + 1) * sub (k + 1)) • φ k := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun k hk ↦ ?_
    rw [hstep (k + 1) (Nat.succ_pos k) (Nat.succ_le_of_lt (mem_range.mp hk)),
      Nat.add_sub_cancel, smul_add, smul_smul, smul_smul]
  rw [htail, add_right_comm _ _ ((c 0 * eig 0) • φ 0),
    ← sum_range_succ' (fun k ↦ (c k * eig k) • φ k) m,
    sum_range_succ (fun k ↦ (c k * eig k) • φ k) m,
    add_right_comm _ ((c m * eig m) • φ m), ← sum_add_distrib]
  have hcomb : ∑ k ∈ range m, ((c k * eig k) • φ k + (c (k + 1) * sub (k + 1)) • φ k) =
      ∑ k ∈ range m, (c k * eig m) • φ k :=
    sum_congr rfl fun k hk ↦ by rw [← add_smul, hrec k (mem_range.mp hk)]
  rw [hcomb, ← sum_range_succ (fun k ↦ (c k * eig m) • φ k) m, smul_sum]
  exact sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm]

/-- Specialization of `Hypergeometric.map_sum_eq_smul_of_bidiagonal` to `secondOrderDiffOp B D`. -/
theorem secondOrderDiffOp_sum_eq_smul_of_bidiagonal {R : Type*} [CommRing R]
    (B D : ℤ → R) (φ : ℕ → ℤ → R) (eig sub c : ℕ → R) (m : ℕ)
    (h0 : secondOrderDiffOp B D (φ 0) = eig 0 • φ 0)
    (hstep : ∀ k, 1 ≤ k → k ≤ m → secondOrderDiffOp B D (φ k) = eig k • φ k + sub k • φ (k - 1))
    (hrec : ∀ k, k < m → c k * eig k + c (k + 1) * sub (k + 1) = c k * eig m) :
    secondOrderDiffOp B D (∑ k ∈ range (m + 1), c k • φ k) =
      eig m • ∑ k ∈ range (m + 1), c k • φ k :=
  map_sum_eq_smul_of_bidiagonal (secondOrderDiffOp B D) φ eig sub c m h0 hstep hrec

private lemma eq_zero_of_secondOrderDiffOp_eq {R : Type*} [CommRing R] [IsDomain R]
    {B D w : ℤ → R} {μ : R} {M : ℕ} (h0 : w 0 = 0) (h1 : w 1 = 0)
    (hB : ∀ n : ℕ, 1 ≤ n → n < M → B (n : ℤ) ≠ 0)
    (hw : ∀ n : ℕ, 1 ≤ n → n < M → secondOrderDiffOp B D w (n : ℤ) = μ * w (n : ℤ)) :
    ∀ n : ℕ, n ≤ M → w (n : ℤ) = 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnM; rcases n with _ | _ | m
    · simpa using h0
    · simpa using h1
    · have hm1_pos : 1 ≤ m + 1 := Nat.succ_pos m
      have hm1_lt : m + 1 < M := Nat.lt_of_succ_le hnM
      have hwm : w (m : ℤ) = 0 := ih m (by omega) (by omega)
      have hwm1 : w ((m + 1 : ℕ) : ℤ) = 0 := ih (m + 1) (by omega) (by omega)
      have heq := hw (m + 1) hm1_pos hm1_lt
      have hprev : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
      have hnext : (((m + 1 : ℕ) : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [secondOrderDiffOp_apply] at heq
      simp only [hprev, hnext, hwm, hwm1, sub_zero, mul_zero, add_zero] at heq
      exact (mul_eq_zero.mp heq).resolve_left (hB (m + 1) hm1_pos hm1_lt)

/-- **Two-point initial-value uniqueness on integer intervals**: over an integral domain `R`, two
eigenfunctions `u, v : ℤ → R` of `secondOrderDiffOp B D` with eigenvalue `μ` agreeing at `0` and
`1` agree at every `n ≤ M` provided `B n ≠ 0` for `1 ≤ n < M`. -/
theorem eq_of_secondOrderDiffOp_eq {R : Type*} [CommRing R] [IsDomain R]
    {B D u v : ℤ → R} {μ : R} {M : ℕ} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (hB : ∀ n : ℕ, 1 ≤ n → n < M → B (n : ℤ) ≠ 0)
    (hu : ∀ n : ℕ, 1 ≤ n → n < M → secondOrderDiffOp B D u (n : ℤ) = μ * u (n : ℤ))
    (hv : ∀ n : ℕ, 1 ≤ n → n < M → secondOrderDiffOp B D v (n : ℤ) = μ * v (n : ℤ)) :
    ∀ n : ℕ, n ≤ M → u (n : ℤ) = v (n : ℤ) := by
  have hw := eq_zero_of_secondOrderDiffOp_eq (B := B) (D := D) (w := u - v) (μ := μ) (M := M)
    (sub_eq_zero.mpr h0) (sub_eq_zero.mpr h1) hB fun n hn1 hnM ↦ by
      rw [map_sub, Pi.sub_apply, hu n hn1 hnM, hv n hn1 hnM, Pi.sub_apply, mul_sub]
  exact fun n hnM ↦ sub_eq_zero.mp (hw n hnM)

/-- Sharpness witness for `B n ≠ 0` in `Hypergeometric.eq_of_secondOrderDiffOp_eq`. -/
theorem exists_secondOrderDiffOp_eq_zero_and_ne :
    ∃ B D u v : ℤ → ℤ, u 0 = v 0 ∧ u 1 = v 1 ∧ (∀ n : ℤ, secondOrderDiffOp B D u n = 0) ∧
      (∀ n : ℤ, secondOrderDiffOp B D v n = 0) ∧ u 2 ≠ v 2 :=
  ⟨0, 0, 0, fun n ↦ if n = 2 then 1 else 0, by simp, by simp, fun _ ↦ by simp, fun _ ↦ by simp,
    by simp⟩

/-! ### 3. Quadratic Lattice, Weighted Newton Basis, and Ring-Level Bidiagonal Action -/
section QuadraticLattice
variable {R : Type*} [CommRing R]
/-- The quadratic lattice map `Λ(t) = t * (t + 1)` over a commutative ring `R`. -/
def quadLattice (t : R) : R := t * (t + 1)

/-- Definitional expansion of `Hypergeometric.quadLattice`. -/
theorem quadLattice_def (t : R) : quadLattice t = t * (t + 1) := rfl

/-- Origin value `Λ(0) = 0`. -/
@[simp, grind =] theorem quadLattice_zero : quadLattice (0 : R) = 0 := by simp [quadLattice_def]

/-- Value `Λ(-1) = 0`. -/
@[simp, grind =] theorem quadLattice_neg_one : quadLattice (-1 : R) = 0 := by simp [quadLattice_def]

/-- Reflection symmetry `Λ(-t - 1) = Λ(t)` of the quadratic lattice. -/
theorem quadLattice_neg_sub_one (t : R) : quadLattice (-t - 1) = quadLattice t := by
  rw [quadLattice_def, quadLattice_def]; ring

/-- Difference factorization `Λ(t) - Λ(u) = (t - u) * (t + u + 1)`. -/
theorem quadLattice_sub_quadLattice (t u : R) :
    quadLattice t - quadLattice u = (t - u) * (t + u + 1) := by
  rw [quadLattice_def, quadLattice_def]; ring

/-- The quadratic falling Newton basis `∏ j ∈ range k, (Λ(t) - Λ(j))` over `R`. -/
def quadFallingBasis (k : ℕ) (t : R) : R := ∏ j ∈ range k, (quadLattice t - quadLattice (j : R))

/-- Definitional expansion of `Hypergeometric.quadFallingBasis`. -/
theorem quadFallingBasis_def (k : ℕ) (t : R) :
    quadFallingBasis k t = ∏ j ∈ range k, (quadLattice t - quadLattice (j : R)) := rfl

/-- Initial value `quadFallingBasis 0 t = 1`. -/
@[simp, grind =] theorem quadFallingBasis_zero (t : R) : quadFallingBasis 0 t = 1 := by
  simp [quadFallingBasis_def]

/-- Step recurrence `quadFallingBasis (k + 1) t = quadFallingBasis k t * (Λ(t) - Λ(k))`. -/
theorem quadFallingBasis_succ (k : ℕ) (t : R) :
    quadFallingBasis (k + 1) t = quadFallingBasis k t * (quadLattice t - quadLattice (k : R)) :=
  prod_range_succ _ k

/-- Reflection invariance `quadFallingBasis k (-t - 1) = quadFallingBasis k t`. -/
theorem quadFallingBasis_neg_sub_one (k : ℕ) (t : R) :
    quadFallingBasis k (-t - 1) = quadFallingBasis k t := by
  simp_rw [quadFallingBasis_def, quadLattice_neg_sub_one]

/-- Vanishing of `quadFallingBasis k` at natural-number lattice nodes `m < k`. -/
theorem quadFallingBasis_natCast_eq_zero_of_lt {m k : ℕ} (hm : m < k) :
    quadFallingBasis k (m : R) = 0 := by
  rw [quadFallingBasis_def]; exact prod_eq_zero (mem_range.mpr hm) (sub_self _)

/-- Rising-Pochhammer factorization `quadFallingBasis k t = (-1)^k * (-t)_k * (t + 1)_k`. -/
theorem quadFallingBasis_eq_neg_one_pow_mul_ascPochhammer (k : ℕ) (t : R) :
    quadFallingBasis k t =
      (-1 : R) ^ k * (ascPochhammer R k).eval (-t) * (ascPochhammer R k).eval (t + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [quadFallingBasis_succ, ih, quadLattice_sub_quadLattice, pow_succ,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval]; ring

/-- Forward shift identity for `quadFallingBasis` when `1 ≤ k`. -/
theorem quadFallingBasis_add_one {k : ℕ} (hk : 1 ≤ k) (t : R) :
    quadFallingBasis k (t + 1) = (t + k) * (t + k + 1) * quadFallingBasis (k - 1) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk; simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    simp only [quadFallingBasis_succ, quadFallingBasis_zero, quadLattice_sub_quadLattice,
      Nat.cast_zero]; ring
  | succ m ih =>
    rw [quadFallingBasis_succ (m + 1) (t + 1), ih, quadFallingBasis_succ m t,
      quadLattice_sub_quadLattice, quadLattice_sub_quadLattice]; push_cast; ring

/-- Backward shift identity for `quadFallingBasis` when `1 ≤ k`. -/
theorem quadFallingBasis_sub_one {k : ℕ} (hk : 1 ≤ k) (t : R) :
    quadFallingBasis k (t - 1) = (t + 1 - k) * (t - k) * quadFallingBasis (k - 1) t := by
  have hrefl : quadFallingBasis k (t - 1) = quadFallingBasis k ((-t - 1) + 1) := by
    rw [← quadFallingBasis_neg_sub_one k (t - 1)]; congr 1; ring
  rw [hrefl, quadFallingBasis_add_one hk (-t - 1), quadFallingBasis_neg_sub_one]; ring

/-- Degree-lowering identity for `quadFallingBasis k t` when `1 ≤ k`. -/
theorem quadFallingBasis_eq_mul_pred {k : ℕ} (hk : 1 ≤ k) (t : R) :
    quadFallingBasis k t = (t + 1 - k) * (t + k) * quadFallingBasis (k - 1) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, quadFallingBasis_succ, quadLattice_sub_quadLattice]; push_cast; ring

/-- The `(2t + 1)`-weighted quadratic Newton basis `φ_k(t) = (2 * t + 1) * quadFallingBasis k t`. -/
def weightedQuadBasis (k : ℕ) (t : R) : R := (2 * t + 1) * quadFallingBasis k t

/-- Definitional expansion of `Hypergeometric.weightedQuadBasis`. -/
theorem weightedQuadBasis_def (k : ℕ) (t : R) :
    weightedQuadBasis k t = (2 * t + 1) * quadFallingBasis k t := rfl

/-- Initial basis function `weightedQuadBasis 0 t = 2 * t + 1`. -/
@[simp, grind =] theorem weightedQuadBasis_zero (t : R) : weightedQuadBasis 0 t = 2 * t + 1 := by
  simp [weightedQuadBasis_def]

/-- Origin normalization `weightedQuadBasis 0 0 = 1`. -/
@[grind =] theorem weightedQuadBasis_zero_zero : weightedQuadBasis 0 (0 : R) = 1 := by simp

/-- At `t = 0`, `weightedQuadBasis k 0 = 0` for every `k ≥ 1`. -/
theorem weightedQuadBasis_zero_of_pos {k : ℕ} (hk : 1 ≤ k) : weightedQuadBasis k (0 : R) = 0 := by
  have h0 : quadFallingBasis k (0 : R) = 0 := by
    simpa using quadFallingBasis_natCast_eq_zero_of_lt (R := R) (Nat.zero_lt_of_lt hk)
  rw [weightedQuadBasis_def, h0, mul_zero]

/-- Skew-symmetry `weightedQuadBasis k (-t - 1) = -weightedQuadBasis k t` under `t ↦ -t - 1`. -/
theorem weightedQuadBasis_neg_sub_one (k : ℕ) (t : R) :
    weightedQuadBasis k (-t - 1) = -weightedQuadBasis k t := by
  rw [weightedQuadBasis_def, weightedQuadBasis_def, quadFallingBasis_neg_sub_one]; ring

/-- Rising-Pochhammer factorization `φ_k(t) = (2 * t + 1) * (-1)^k * (-t)_k * (t + 1)_k`. -/
theorem weightedQuadBasis_eq_mul_ascPochhammer (k : ℕ) (t : R) :
    weightedQuadBasis k t = (2 * t + 1) * (-1 : R) ^ k * (ascPochhammer R k).eval (-t) *
      (ascPochhammer R k).eval (t + 1) := by
  rw [weightedQuadBasis_def, quadFallingBasis_eq_neg_one_pow_mul_ascPochhammer]; ring

/-- Forward two-term ratio relation for `weightedQuadBasis k`. -/
theorem weightedQuadBasis_add_one_mul (k : ℕ) (t : R) :
    (2 * t + 1) * (t - k + 1) * weightedQuadBasis k (t + 1) =
      (2 * t + 3) * (t + k + 1) * weightedQuadBasis k t := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [weightedQuadBasis_zero, Nat.cast_zero]; ring
  · rw [weightedQuadBasis_def, weightedQuadBasis_def, quadFallingBasis_add_one hk,
      quadFallingBasis_eq_mul_pred hk]; ring

/-- Backward two-term ratio relation for `weightedQuadBasis k`. -/
theorem weightedQuadBasis_sub_one_mul (k : ℕ) (t : R) :
    (2 * t + 1) * (t + k) * weightedQuadBasis k (t - 1) =
      (2 * t - 1) * (t - k) * weightedQuadBasis k t := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [weightedQuadBasis_zero, Nat.cast_zero]; ring
  · rw [weightedQuadBasis_def, weightedQuadBasis_def, quadFallingBasis_sub_one hk,
      quadFallingBasis_eq_mul_pred hk]; ring

/-- Degree-lowering identity for `weightedQuadBasis k t` when `1 ≤ k`. -/
theorem weightedQuadBasis_eq_mul_pred {k : ℕ} (hk : 1 ≤ k) (t : R) :
    weightedQuadBasis k t = (t - k + 1) * (t + k) * weightedQuadBasis (k - 1) t := by
  rw [weightedQuadBasis_def, weightedQuadBasis_def, quadFallingBasis_eq_mul_pred hk]; ring

/-- Exact forward first difference of `weightedQuadBasis k` for `1 ≤ k`. -/
theorem weightedQuadBasis_add_one_sub {k : ℕ} (hk : 1 ≤ k) (t : R) :
    weightedQuadBasis k (t + 1) - weightedQuadBasis k t =
      2 * (2 * k + 1) * (t + 1) * (t + k) * quadFallingBasis (k - 1) t := by
  rw [weightedQuadBasis_def, weightedQuadBasis_def, quadFallingBasis_add_one hk,
    quadFallingBasis_eq_mul_pred hk]; ring

/-- Exact backward first difference of `weightedQuadBasis k` for `1 ≤ k`. -/
theorem weightedQuadBasis_sub_one_sub {k : ℕ} (hk : 1 ≤ k) (t : R) :
    weightedQuadBasis k (t - 1) - weightedQuadBasis k t =
      -2 * (2 * k + 1) * t * (t + 1 - k) * quadFallingBasis (k - 1) t := by
  rw [weightedQuadBasis_def, weightedQuadBasis_def, quadFallingBasis_sub_one hk,
    quadFallingBasis_eq_mul_pred hk]; ring

/-- **Unconditional ring-level action at `k = 0`** on `n ↦ weightedQuadBasis 0 n`. -/
theorem secondOrderDiffOp_weightedQuadBasis_zero (b c : R) :
    secondOrderDiffOp (fun n : ℤ ↦ ((n : R) + 1) ^ 2 - b * ((n : R) + 1) + c)
        (fun n : ℤ ↦ (n : R) ^ 2 + b * (n : R) + c) (fun n : ℤ ↦ weightedQuadBasis 0 (n : R)) =
      (-2 * (b - 1)) • (fun n : ℤ ↦ weightedQuadBasis 0 (n : R)) := by
  ext n; simp only [secondOrderDiffOp_apply, weightedQuadBasis_zero, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

/-- **Unconditional ring-level bidiagonal action for `1 ≤ k`** on `n ↦ weightedQuadBasis k n`. -/
theorem secondOrderDiffOp_weightedQuadBasis_of_one_le (b c : R) {k : ℕ} (hk : 1 ≤ k) :
    secondOrderDiffOp (fun n : ℤ ↦ ((n : R) + 1) ^ 2 - b * ((n : R) + 1) + c)
        (fun n : ℤ ↦ (n : R) ^ 2 + b * (n : R) + c) (fun n : ℤ ↦ weightedQuadBasis k (n : R)) =
      (-2 * (2 * (k : R) + 1) * (b - (k : R) - 1)) • (fun n : ℤ ↦ weightedQuadBasis k (n : R)) +
        (2 * (k : R) * (2 * (k : R) + 1) * ((k : R) ^ 2 - b * (k : R) + c)) •
          (fun n : ℤ ↦ weightedQuadBasis (k - 1) (n : R)) := by
  ext n; simp only [secondOrderDiffOp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hnext : (((n + 1 : ℤ) : R)) = (n : R) + 1 := by push_cast; ring
  have hprev : (((n - 1 : ℤ) : R)) = (n : R) - 1 := by push_cast; ring
  rw [hnext, hprev, weightedQuadBasis_add_one_sub hk (n : R),
    weightedQuadBasis_sub_one_sub hk (n : R), weightedQuadBasis_def k (n : R),
    weightedQuadBasis_def (k - 1) (n : R), quadFallingBasis_eq_mul_pred hk (n : R)]; ring

/-- Combining the ring-level bidiagonal action with the finite-basis eigenfunction criterion. -/
theorem secondOrderDiffOp_sum_weightedQuadBasis_eq_smul (b c : R) (coeff : ℕ → R) (m : ℕ)
    (hrec : ∀ k, k < m →
      coeff k * (-2 * (2 * (k : R) + 1) * (b - (k : R) - 1)) +
        coeff (k + 1) * (2 * ((k + 1 : ℕ) : R) * (2 * ((k + 1 : ℕ) : R) + 1) *
          (((k + 1 : ℕ) : R) ^ 2 - b * ((k + 1 : ℕ) : R) + c)) =
        coeff k * (-2 * (2 * (m : R) + 1) * (b - (m : R) - 1))) :
    secondOrderDiffOp (fun n : ℤ ↦ ((n : R) + 1) ^ 2 - b * ((n : R) + 1) + c)
        (fun n : ℤ ↦ (n : R) ^ 2 + b * (n : R) + c)
        (∑ k ∈ range (m + 1), coeff k • (fun n : ℤ ↦ weightedQuadBasis k (n : R))) =
      (-2 * (2 * (m : R) + 1) * (b - (m : R) - 1)) •
        ∑ k ∈ range (m + 1), coeff k • (fun n : ℤ ↦ weightedQuadBasis k (n : R)) := by
  refine secondOrderDiffOp_sum_eq_smul_of_bidiagonal _ _ (fun k n ↦ weightedQuadBasis k (n : R))
    (fun k ↦ -2 * (2 * (k : R) + 1) * (b - (k : R) - 1))
    (fun k ↦ 2 * (k : R) * (2 * (k : R) + 1) * ((k : R) ^ 2 - b * (k : R) + c))
    coeff m ?_ (fun k hk1 _ ↦ secondOrderDiffOp_weightedQuadBasis_of_one_le b c hk1) hrec
  rw [secondOrderDiffOp_weightedQuadBasis_zero]; congr 1; simp only [Nat.cast_zero]; ring
end QuadraticLattice

/-- Ring homomorphisms commute with `Hypergeometric.quadLattice`. -/
theorem map_quadLattice {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : R) :
    f (quadLattice t) = quadLattice (f t) := by simp [quadLattice_def]

/-- Ring homomorphisms commute with `Hypergeometric.quadFallingBasis`. -/
theorem map_quadFallingBasis {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k : ℕ) (t : R) : f (quadFallingBasis k t) = quadFallingBasis k (f t) := by
  simp [quadFallingBasis_def, map_prod, map_quadLattice]

/-- Ring homomorphisms commute with `Hypergeometric.weightedQuadBasis`. -/
theorem map_weightedQuadBasis {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k : ℕ) (t : R) : f (weightedQuadBasis k t) = weightedQuadBasis k (f t) := by
  simp [weightedQuadBasis_def, map_quadFallingBasis, map_ofNat]

/-! ### 4. Racah Polynomials and Non-Vacuity Witnesses -/
section RacahPolynomial
variable {K : Type*} [Field K]
/-- The univariate degree-`m` Racah polynomial `R_m(X; α, β, γ, δ) ∈ K[X]` over a field `K`. -/
noncomputable def racahPolynomial (m : ℕ) (α β γ δ : K) : Polynomial K :=
  ∑ k ∈ range (m + 1),
    Polynomial.C (((-1 : K) ^ k * (ascPochhammer K k).eval (-(m : K)) *
        (ascPochhammer K k).eval (m + α + β + 1)) /
      ((k.factorial : K) * (ascPochhammer K k).eval (α + 1) *
        (ascPochhammer K k).eval (β + δ + 1) * (ascPochhammer K k).eval (γ + 1))) *
    ∏ j ∈ range k, (Polynomial.X - Polynomial.C ((j : K) * ((j : K) + γ + δ + 1)))

/-- Definitional expansion of `Hypergeometric.racahPolynomial`. -/
theorem racahPolynomial_def (m : ℕ) (α β γ δ : K) :
    racahPolynomial m α β γ δ = ∑ k ∈ range (m + 1),
      Polynomial.C (((-1 : K) ^ k * (ascPochhammer K k).eval (-(m : K)) *
          (ascPochhammer K k).eval (m + α + β + 1)) /
        ((k.factorial : K) * (ascPochhammer K k).eval (α + 1) *
          (ascPochhammer K k).eval (β + δ + 1) * (ascPochhammer K k).eval (γ + 1))) *
      ∏ j ∈ range k, (Polynomial.X - Polynomial.C ((j : K) * ((j : K) + γ + δ + 1))) := rfl

/-- Degree-`0` Racah polynomial `racahPolynomial 0 α β γ δ = 1`. -/
@[simp, grind =] theorem racahPolynomial_zero (α β γ δ : K) : racahPolynomial 0 α β γ δ = 1 := by
  simp [racahPolynomial_def]

/-- Origin normalization `(racahPolynomial m α β γ δ).eval 0 = 1`. -/
@[simp, grind =] theorem racahPolynomial_eval_zero (m : ℕ) (α β γ δ : K) :
    (racahPolynomial m α β γ δ).eval 0 = 1 := by
  rw [racahPolynomial_def, poly_eval_sum, sum_eq_single 0]
  · simp
  · intro k _ hk0; rw [eval_mul, eval_prod]
    have hprod : ∏ j ∈ range k,
        (Polynomial.X - Polynomial.C ((j : K) * ((j : K) + γ + δ + 1))).eval 0 = 0 :=
      prod_eq_zero (mem_range.mpr (Nat.pos_of_ne_zero hk0)) (by simp)
    rw [hprod, mul_zero]
  · simp

/-- Closed-form linear expansion of `racahPolynomial 1 α β γ δ`. -/
theorem racahPolynomial_one (α β γ δ : K) :
    racahPolynomial 1 α β γ δ =
      1 + Polynomial.C ((α + β + 2) / ((α + 1) * (β + δ + 1) * (γ + 1))) * Polynomial.X := by
  rw [racahPolynomial_def, sum_range_succ, sum_range_one, prod_range_zero, prod_range_one]
  simp only [pow_zero, ascPochhammer_zero, eval_one, mul_one, Nat.factorial_zero, Nat.cast_one,
    div_one, map_one, pow_one, ascPochhammer_one, eval_X, Nat.factorial_one, one_mul,
    Nat.cast_zero, zero_mul, map_zero, sub_zero]
  congr 2; apply congrArg Polynomial.C; ring

/-- The polynomial degree of `racahPolynomial m α β γ δ` is at most `m`. -/
theorem racahPolynomial_degree_le (m : ℕ) (α β γ δ : K) :
    (racahPolynomial m α β γ δ).degree ≤ m := by
  rw [racahPolynomial_def]
  refine (degree_sum_le (range (m + 1)) _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hprod : (∏ j ∈ range k,
      (Polynomial.X - Polynomial.C ((j : K) * ((j : K) + γ + δ + 1)))).degree ≤ (k : WithBot ℕ) :=
    (degree_prod_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ degree_X_sub_C_le _).trans (by simp))
  exact (degree_mul_le _ _).trans
    ((add_le_add degree_C_le hprod).trans (by simpa using WithBot.coe_le_coe.mpr hkm))

/-- The `natDegree` of `racahPolynomial m α β γ δ` is at most `m`. -/
theorem racahPolynomial_natDegree_le (m : ℕ) (α β γ δ : K) :
    (racahPolynomial m α β γ δ).natDegree ≤ m :=
  natDegree_le_iff_degree_le.mpr (racahPolynomial_degree_le m α β γ δ)

/-- Evaluating `racahPolynomial m α β γ δ` at `t * (t + γ + δ + 1)` yields the terminating `₄F₃(1)`
hypergeometric sum. -/
@[simp, grind =] theorem racahPolynomial_eval_lattice (m : ℕ) (α β γ δ t : K) :
    (racahPolynomial m α β γ δ).eval (t * (t + γ + δ + 1)) =
      terminating4F3One m (m + α + β + 1) (-t) (t + γ + δ + 1) (α + 1) (β + δ + 1) (γ + 1) := by
  rw [racahPolynomial_def, terminating4F3One_def, terminatingGeneralized_def, poly_eval_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_prod]
  have hfac : ∏ j ∈ range k,
      (Polynomial.X - Polynomial.C ((j : K) * ((j : K) + γ + δ + 1))).eval (t * (t + γ + δ + 1)) =
      (-1 : K) ^ k * (ascPochhammer K k).eval (-t) * (ascPochhammer K k).eval (t + γ + δ + 1) := by
    have hstep : ∀ j : ℕ,
        (Polynomial.X - Polynomial.C ((j : K) * ((j : K) + γ + δ + 1))).eval
            (t * (t + γ + δ + 1)) = (-1 : K) * (-t + j) * ((t + γ + δ + 1) + j) := fun j ↦ by
      simp only [eval_sub, eval_X, eval_C]; ring
    simp_rw [hstep, prod_mul_distrib, prod_const, card_range, ← ascPochhammer_eval_eq_prod_range]
  have hneg : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [hfac, generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  rw [div_mul_eq_mul_div]; congr 1
  · linear_combination
      (ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval (m + α + β + 1) *
        (ascPochhammer K k).eval (-t) * (ascPochhammer K k).eval (t + γ + δ + 1) * hneg
  · ring

/-- Specialization of `racahPolynomial_eval_lattice` to `quadLattice t` when `γ + δ = 0`. -/
theorem racahPolynomial_eval_quadLattice_of_add_eq_zero (m : ℕ) {α β γ δ : K}
    (hγδ : γ + δ = 0) (t : K) :
    (racahPolynomial m α β γ δ).eval (quadLattice t) =
      terminating4F3One m (m + α + β + 1) (-t) (t + 1) (α + 1) (β + δ + 1) (γ + 1) := by
  have hlat : quadLattice t = t * (t + γ + δ + 1) := by
    rw [quadLattice_def]; linear_combination -t * hγδ
  have hpar : t + γ + δ + 1 = t + 1 := by linear_combination hγδ
  rw [hlat, racahPolynomial_eval_lattice, hpar]
end RacahPolynomial

/-- Coefficientwise field homomorphisms commute with `Hypergeometric.racahPolynomial`. -/
theorem map_racahPolynomial {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (m : ℕ) (α β γ δ : K) :
    (racahPolynomial m α β γ δ).map f = racahPolynomial m (f α) (f β) (f γ) (f δ) := by
  rw [racahPolynomial_def, racahPolynomial_def, Polynomial.map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]; congr 1
  · apply congrArg Polynomial.C; simp [map_div₀, map_ascPochhammer_eval]
  · exact prod_congr rfl fun j _ ↦ by simp

/-- Concrete degree-`1` Racah polynomial witness over `ℚ`: `1 + 2 * X`. -/
theorem racahPolynomial_one_zero_rat :
    racahPolynomial 1 (0 : ℚ) 0 0 0 = 1 + Polynomial.C 2 * Polynomial.X := by
  rw [racahPolynomial_one]; norm_num

/-- The concrete witness `racahPolynomial 1 (0 : ℚ) 0 0 0` has exact `natDegree` equal to `1`. -/
theorem racahPolynomial_one_zero_rat_natDegree :
    (racahPolynomial 1 (0 : ℚ) 0 0 0).natDegree = 1 := by
  rw [racahPolynomial_one_zero_rat, add_comm, Polynomial.C_ofNat]; compute_degree!

/-- Concrete nontrivial integer-lattice eigenfunction witness over `ℤ` with eigenvalue `-12`. -/
theorem exists_nontrivial_weightedQuadBasis_eigenfunction_int :
    ∃ ψ : ℤ → ℤ, ψ 0 ≠ ψ 1 ∧
      secondOrderDiffOp (fun n : ℤ ↦ (n + 1) ^ 2 - 4 * (n + 1))
        (fun n : ℤ ↦ n ^ 2 + 4 * n) ψ = (-12 : ℤ) • ψ := by
  refine ⟨∑ k ∈ range 2, (if k = 0 then (3 : ℤ) else 1) • (fun n : ℤ ↦ weightedQuadBasis k n),
    ?_, ?_⟩
  · simp [sum_range_succ, weightedQuadBasis_def, quadFallingBasis_def, quadLattice_def]
  · have h := secondOrderDiffOp_sum_weightedQuadBasis_eq_smul (R := ℤ) 4 0
      (fun k ↦ if k = 0 then 3 else 1) 1 fun k hk ↦ by interval_cases k; norm_num
    simpa using h
end Hypergeometric
