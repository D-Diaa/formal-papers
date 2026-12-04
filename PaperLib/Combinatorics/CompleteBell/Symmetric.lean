module

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic

/-!
# Universal Complete Bell Polynomials, Power Sums, and Multiplicative Series

This module develops the universal polynomial and symmetric-function realizations of the complete
exponential Bell polynomials together with the multiplicative generating series theorem:

1. **Universal complete Bell polynomials (`Combinatorics.CompleteBell.completeBellUniversal`)**:
   realizes $Y_n$ in $\mathbb{Z}[X_0, X_1, \dots]$ as a weighted-homogeneous polynomial of weight
   $n$ for weight $\mathrm{id} : \mathbb{N} \to \mathbb{N}$, specializing universally to
   `completeBellPoly n b` for any sequence `b : ℕ → R` over any commutative ring `R`.
2. **Power-sum specialization (`Combinatorics.CompleteBell.completeBellPowerSum`)**: substitutes
   $b_k = a_k p_k$ into $Y_n$ to obtain symmetric homogeneous polynomials of degree $n$ in
   `TauCeti.symmetricHomogeneousSubmodule (Fin m) R n`, compatible with evaluation and ring maps.
3. **Multiplicative generating series
   (`Combinatorics.CompleteBell.prod_rescale_eq_completeBellSeries`)**: over any commutative
   $\mathbb{Q}$-algebra `R`, proves that for any $G \in R[\![X]\!]$ with $G(0) = 1$ and
   $\log G = \sum_{k \ge 1} \frac{a_k}{k!} X^k$ and any finite family $(x_i)_{i \in \iota}$,
   $$\prod_{i \in \iota} G(x_i X)
     = \sum_{n \ge 0} \frac{Y_n\bigl(k \mapsto a_k \sum_{i \in \iota} x_i^k\bigr)}{n!} X^n,$$
   along with its polynomial-ring power-sum EGF
   `Combinatorics.CompleteBell.exp_subst_expLogCoeffSeries_powerSum` and concrete non-vacuity
   witnesses.

## Main declarations

- `Combinatorics.CompleteBell.completeBellUniversal`, `completeBellUniversal_def`,
  `completeBellUniversal_zero`, `aeval_completeBellUniversal`,
  `isWeightedHomogeneous_completeBellUniversal`: universal complete Bell polynomial in
  `MvPolynomial ℕ ℤ`.
- `Combinatorics.CompleteBell.completeBellPowerSum`, `completeBellPowerSum_def`,
  `completeBellPowerSum_zero`, `isSymmetric_completeBellPowerSum`,
  `isHomogeneous_completeBellPowerSum`, `mem_symmetricHomogeneousSubmodule_completeBellPowerSum`,
  `aeval_completeBellPowerSum`, `eval_completeBellPowerSum`, `map_completeBellPowerSum`:
  symmetric homogeneous power-sum specialization.
- `Combinatorics.CompleteBell.prod_rescale_eq_completeBellSeries`,
  `Combinatorics.CompleteBell.factorial_mul_coeff_prod_rescale`,
  `Combinatorics.CompleteBell.exp_subst_expLogCoeffSeries_powerSum`,
  `Combinatorics.CompleteBell.prod_rescale_X_eq_completeBellPowerSumSeries`: multiplicative
  generating series theorem and polynomial-ring power-sum specialization.
- `Combinatorics.CompleteBell.completeBellPoly_const_one_four`,
  `Combinatorics.CompleteBell.completeBellUniversal_four_ne_zero`: concrete non-vacuity witnesses.

## References

- E. T. Bell, *Exponential polynomials*, Ann. of Math. **35** (1934), no. 2, 258–277.
- L. Comtet, *Advanced Combinatorics*, Reidel, Dordrecht, 1974.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Univ. Press, 1995.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge Univ. Press, 1999.
-/

public section

namespace Combinatorics.CompleteBell

/-! ### Universal Complete Bell Polynomials -/

section Universal

/-- The $n$-th universal complete exponential Bell polynomial
$Y_n(X_1, X_2, \dots, X_n) \in \mathbb{Z}[X_0, X_1, \dots]$. -/
@[expose] noncomputable def completeBellUniversal (n : ℕ) : MvPolynomial ℕ ℤ :=
  completeBellPoly n MvPolynomial.X

/-- Definitional unfolding of `Combinatorics.CompleteBell.completeBellUniversal`. -/
theorem completeBellUniversal_def (n : ℕ) :
    completeBellUniversal n = completeBellPoly n MvPolynomial.X := rfl

/-- The zeroth universal complete Bell polynomial is $1$. -/
@[simp, grind =]
theorem completeBellUniversal_zero : completeBellUniversal 0 = 1 :=
  completeBellPoly_zero _

/-- Universal specialization property: evaluating `completeBellUniversal n` at `b : ℕ → R`
over any commutative ring `R` yields `completeBellPoly n b`. -/
theorem aeval_completeBellUniversal {R : Type*} [CommRing R] (n : ℕ) (b : ℕ → R) :
    MvPolynomial.aeval b (completeBellUniversal n) = completeBellPoly n b := by
  rw [completeBellUniversal_def, ← AlgHom.coe_toRingHom, map_completeBellPoly]
  simp

/-- Weighted homogeneity of `completeBellUniversal n`: it is weighted homogeneous of weight `n`
with respect to the weight function `id : ℕ → ℕ`. -/
theorem isWeightedHomogeneous_completeBellUniversal (n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (id : ℕ → ℕ) (completeBellUniversal n) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [completeBellUniversal_zero]
      exact MvPolynomial.isWeightedHomogeneous_one ℤ id
    | succ m =>
      rw [completeBellUniversal_def, completeBellPoly_succ_eq_sum_choose]
      refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hcast : ((m.choose k : ℕ) : MvPolynomial ℕ ℤ) = MvPolynomial.C (m.choose k : ℤ) := by
        rw [← map_natCast MvPolynomial.C]
      rw [hcast, mul_assoc]
      refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
      have hX : MvPolynomial.IsWeightedHomogeneous (id : ℕ → ℕ)
          (MvPolynomial.X (k + 1) : MvPolynomial ℕ ℤ) (k + 1) :=
        MvPolynomial.isWeightedHomogeneous_X ℤ id (k + 1)
      have hY : MvPolynomial.IsWeightedHomogeneous (id : ℕ → ℕ)
          (completeBellPoly (m - k) MvPolynomial.X) (m - k) :=
        ih (m - k) (by omega)
      simpa [show k + 1 + (m - k) = m + 1 by omega] using hX.mul hY

end Universal

/-! ### Power-Sum Specialization -/

section PowerSum

/-- The power-sum complete exponential Bell polynomial
$Y_n(k \mapsto a_k p_k(x_0, \dots, x_{m - 1})) \in R[x_0, \dots, x_{m - 1}]$. -/
@[expose] noncomputable def completeBellPowerSum (m n : ℕ) {R : Type*} [CommRing R] (a : ℕ → R) :
    MvPolynomial (Fin m) R :=
  completeBellPoly n (fun k ↦ MvPolynomial.C (a k) * MvPolynomial.psum (Fin m) R k)

/-- Definitional unfolding of `Combinatorics.CompleteBell.completeBellPowerSum`. -/
theorem completeBellPowerSum_def (m n : ℕ) {R : Type*} [CommRing R] (a : ℕ → R) :
    completeBellPowerSum m n a =
      completeBellPoly n (fun k ↦ MvPolynomial.C (a k) * MvPolynomial.psum (Fin m) R k) := rfl

/-- The zeroth power-sum complete Bell polynomial is $1$. -/
@[simp, grind =]
theorem completeBellPowerSum_zero (m : ℕ) {R : Type*} [CommRing R] (a : ℕ → R) :
    completeBellPowerSum m 0 a = 1 :=
  completeBellPoly_zero _

/-- Every `completeBellPowerSum m n a` is symmetric under permutations of the `m` variables. -/
theorem isSymmetric_completeBellPowerSum (m n : ℕ) {R : Type*} [CommRing R] (a : ℕ → R) :
    (completeBellPowerSum m n a).IsSymmetric := by
  intro e
  rw [completeBellPowerSum_def, ← AlgHom.coe_toRingHom, map_completeBellPoly]
  refine completeBellPoly_congr fun k _ _ ↦ ?_
  simp [MvPolynomial.rename_psum]

/-- Every `completeBellPowerSum m n a` is homogeneous of total degree `n`. -/
theorem isHomogeneous_completeBellPowerSum (m n : ℕ) {R : Type*} [CommRing R] (a : ℕ → R) :
    (completeBellPowerSum m n a).IsHomogeneous n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [completeBellPowerSum_zero]
      exact MvPolynomial.isHomogeneous_one (Fin m) R
    | succ j =>
      rw [completeBellPowerSum_def, completeBellPoly_succ_eq_sum_choose]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hcast : ((j.choose k : ℕ) : MvPolynomial (Fin m) R) =
          MvPolynomial.C (j.choose k : R) := by
        rw [← map_natCast MvPolynomial.C]
      rw [hcast, mul_assoc]
      refine MvPolynomial.IsHomogeneous.C_mul ?_ _
      have hp : (MvPolynomial.C (a (k + 1)) * MvPolynomial.psum (Fin m) R (k + 1)).IsHomogeneous
          (k + 1) :=
        (TauCeti.isHomogeneous_psum R (k + 1)).C_mul (a (k + 1))
      have hY : (completeBellPoly (j - k)
          (fun l ↦ MvPolynomial.C (a l) * MvPolynomial.psum (Fin m) R l)).IsHomogeneous (j - k) :=
        ih (j - k) (by omega)
      simpa [show k + 1 + (j - k) = j + 1 by omega] using hp.mul hY

/-- Every `completeBellPowerSum m n a` belongs to
`TauCeti.symmetricHomogeneousSubmodule (Fin m) R n`. -/
theorem mem_symmetricHomogeneousSubmodule_completeBellPowerSum
    (m n : ℕ) {R : Type*} [CommRing R] (a : ℕ → R) :
    completeBellPowerSum m n a ∈ TauCeti.symmetricHomogeneousSubmodule (Fin m) R n :=
  TauCeti.mem_symmetricHomogeneousSubmodule.mpr
    ⟨isSymmetric_completeBellPowerSum m n a, isHomogeneous_completeBellPowerSum m n a⟩

/-- Algebra evaluation of `completeBellPowerSum m n a` at `x : Fin m → S`:
`aeval x (completeBellPowerSum m n a)` equals
`completeBellPoly n (fun k ↦ algebraMap R S (a k) * ∑ i, x i ^ k)`. -/
theorem aeval_completeBellPowerSum {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (m n : ℕ) (a : ℕ → R) (x : Fin m → S) :
    MvPolynomial.aeval x (completeBellPowerSum m n a) =
      completeBellPoly n (fun k ↦ algebraMap R S (a k) * ∑ i : Fin m, x i ^ k) := by
  rw [completeBellPowerSum_def, ← AlgHom.coe_toRingHom, map_completeBellPoly]
  refine completeBellPoly_congr fun k _ _ ↦ ?_
  simp [MvPolynomial.psum]

/-- Ring evaluation of `completeBellPowerSum m n a` at `x : Fin m → R`:
`eval x (completeBellPowerSum m n a) = completeBellPoly n (fun k ↦ a k * ∑ i, x i ^ k)`. -/
theorem eval_completeBellPowerSum {R : Type*} [CommRing R] (m n : ℕ) (a : ℕ → R)
    (x : Fin m → R) :
    MvPolynomial.eval x (completeBellPowerSum m n a) =
      completeBellPoly n (fun k ↦ a k * ∑ i : Fin m, x i ^ k) := by
  rw [completeBellPowerSum_def]
  change (MvPolynomial.eval₂Hom (RingHom.id R) x) _ = _
  rw [map_completeBellPoly]
  refine completeBellPoly_congr fun k _ _ ↦ ?_
  simp [MvPolynomial.psum]

/-- Coefficient-ring homomorphism compatibility of
`Combinatorics.CompleteBell.completeBellPowerSum`. -/
theorem map_completeBellPowerSum (m n : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : ℕ → R) :
    MvPolynomial.map f (completeBellPowerSum m n a) =
      completeBellPowerSum m n (fun k ↦ f (a k)) := by
  rw [completeBellPowerSum_def, completeBellPowerSum_def, map_completeBellPoly]
  refine completeBellPoly_congr fun k _ _ ↦ ?_
  simp [MvPolynomial.psum]

end PowerSum

/-! ### Multiplicative Generating Series Theorem -/

section MultiplicativeGeneratingSeries

open PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private theorem constantCoeff_and_logOf_prod_rescale_finset {ι : Type*} (s : Finset ι)
    (a : ℕ → R) (x : ι → R) {G : R⟦X⟧} (hG0 : constantCoeff G = 1)
    (hGlog : logOf G = expGenSeries a) :
    constantCoeff (∏ i ∈ s, rescale (x i) G) = 1 ∧
      logOf (∏ i ∈ s, rescale (x i) G) =
        ∑ i ∈ s, expGenSeries (fun k ↦ x i ^ k * a k) := by
  classical
  have hG_eq : G = completeBellSeries a := by
    rw [← subst_exp_logOf hG0, hGlog, subst_exp_expGenSeries_eq_completeBellSeries]
  have hfactor : ∀ i : ι,
      constantCoeff (rescale (x i) G) = 1 ∧
        logOf (rescale (x i) G) = expGenSeries (fun k ↦ x i ^ k * a k) := fun i ↦ by
    rw [hG_eq, rescale_completeBellSeries]
    exact ⟨constantCoeff_completeBellSeries _, logOf_completeBellSeries _⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine ⟨?_, ?_⟩
    · rw [map_mul, (hfactor i).1, ih.1, mul_one]
    · rw [logOf_mul (hfactor i).1 ih.1, (hfactor i).2, ih.2]

private theorem sum_expGenSeries_smul_pow {ι : Type*} [Fintype ι] (a : ℕ → R) (x : ι → R) :
    (∑ i : ι, expGenSeries (fun k ↦ x i ^ k * a k)) =
      expGenSeries (fun k ↦ a k * ∑ i : ι, x i ^ k) := by
  ext k
  rw [map_sum]
  cases k with
  | zero => simp
  | succ k =>
    simp only [coeff_expGenSeries_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- **Multiplicative Generating Series Theorem**: over any commutative $\mathbb{Q}$-algebra `R`,
for any formal power series $G \in R[\![X]\!]$ with $G(0) = 1$ and
$\log G = \sum_{k \ge 1} \frac{a_k}{k!} X^k$ and any finite family `x : ι → R`,
$$\prod_{i \in \iota} G(x_i X)
  = \sum_{n \ge 0} \frac{Y_n\bigl(k \mapsto a_k \sum_{i \in \iota} x_i^k\bigr)}{n!} X^n.$$ -/
theorem prod_rescale_eq_completeBellSeries {ι : Type*} [Fintype ι] (a : ℕ → R) (x : ι → R)
    {G : R⟦X⟧} (hG0 : constantCoeff G = 1) (hGlog : logOf G = expGenSeries a) :
    ∏ i : ι, rescale (x i) G = completeBellSeries (fun k ↦ a k * ∑ i : ι, x i ^ k) := by
  have hprod := constantCoeff_and_logOf_prod_rescale_finset Finset.univ a x hG0 hGlog
  rw [← subst_exp_logOf hprod.1, hprod.2, sum_expGenSeries_smul_pow,
    subst_exp_expGenSeries_eq_completeBellSeries]

/-- Coefficient extraction form of the multiplicative generating series theorem:
$n! \cdot [X^n] \prod_{i \in \iota} G(x_i X)
  = Y_n\bigl(k \mapsto a_k \sum_{i \in \iota} x_i^k\bigr)$. -/
theorem factorial_mul_coeff_prod_rescale {ι : Type*} [Fintype ι] (a : ℕ → R) (x : ι → R)
    {G : R⟦X⟧} (hG0 : constantCoeff G = 1) (hGlog : logOf G = expGenSeries a) (n : ℕ) :
    algebraMap ℚ R (n.factorial : ℚ) * coeff n (∏ i : ι, rescale (x i) G) =
      completeBellPoly n (fun k ↦ a k * ∑ i : ι, x i ^ k) := by
  rw [prod_rescale_eq_completeBellSeries a x hG0 hGlog, coeff_completeBellSeries, ← mul_assoc,
    ← map_mul]
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_inv_cancel₀ hnf, map_one, one_mul]

/-- Exponential generating series of the power-sum complete Bell polynomials in
`(MvPolynomial (Fin m) R)⟦X⟧`:
$\exp\bigl(\sum_{k \ge 1} \frac{a_k p_k}{k!} X^k\bigr)
  = \sum_{n \ge 0} \frac{P_{m, n}(a)}{n!} X^n$. -/
theorem exp_subst_expLogCoeffSeries_powerSum (m : ℕ) (a : ℕ → R) :
    (exp (MvPolynomial (Fin m) R)).subst
        (expGenSeries (fun k ↦ MvPolynomial.C (a k) * MvPolynomial.psum (Fin m) R k)) =
      mk fun n ↦
        MvPolynomial.C (algebraMap ℚ R (1 / (n.factorial : ℚ))) *
          completeBellPowerSum m n a := by
  rw [subst_exp_expGenSeries_eq_completeBellSeries]
  ext n
  simp only [coeff_completeBellSeries, coeff_mk, MvPolynomial.algebraMap_apply,
    completeBellPowerSum_def, one_div]

/-- Multiplicative rescaling product over the $m$ polynomial indeterminates `MvPolynomial.X i`:
for $G \in R[\![X]\!]$ with $G(0) = 1$ and $\log G = \sum_{k \ge 1} \frac{a_k}{k!} X^k$,
$\prod_{i = 0}^{m - 1} G_*(x_i X) = \sum_{n \ge 0} \frac{P_{m, n}(a)}{n!} X^n$. -/
theorem prod_rescale_X_eq_completeBellPowerSumSeries (m : ℕ) (a : ℕ → R) {G : R⟦X⟧}
    (hG0 : constantCoeff G = 1) (hGlog : logOf G = expGenSeries a) :
    ∏ i : Fin m, rescale (MvPolynomial.X i) (map MvPolynomial.C G) =
      mk fun n ↦
        MvPolynomial.C (algebraMap ℚ R (1 / (n.factorial : ℚ))) *
          completeBellPowerSum m n a := by
  have hG_eq : G = completeBellSeries a := by
    rw [← subst_exp_logOf hG0, hGlog, subst_exp_expGenSeries_eq_completeBellSeries]
  have hmap : map (MvPolynomial.C : R →+* MvPolynomial (Fin m) R) G =
      completeBellSeries (fun k ↦ MvPolynomial.C (a k)) := by
    rw [hG_eq, map_completeBellSeries]
  have h0 : constantCoeff (map (MvPolynomial.C : R →+* MvPolynomial (Fin m) R) G) = 1 := by
    rw [hmap, constantCoeff_completeBellSeries]
  have hlog : logOf (map (MvPolynomial.C : R →+* MvPolynomial (Fin m) R) G) =
      expGenSeries (fun k ↦ MvPolynomial.C (a k)) := by
    rw [hmap, logOf_completeBellSeries]
  rw [prod_rescale_eq_completeBellSeries (fun k ↦ MvPolynomial.C (a k)) MvPolynomial.X h0 hlog]
  ext n
  simp only [coeff_completeBellSeries, coeff_mk, MvPolynomial.algebraMap_apply,
    completeBellPowerSum_def, MvPolynomial.psum, one_div]

end MultiplicativeGeneratingSeries

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete Bell-number witness at $n = 4$: $Y_4(1, 1, \dots) = 15 = B_4$. -/
theorem completeBellPoly_const_one_four : completeBellPoly 4 (fun _ ↦ (1 : ℕ)) = 15 := by
  rw [completeBellPoly_four]
  norm_num

/-- Non-degeneracy witness for the universal complete Bell polynomial at degree $4$:
$Y_4^{\mathrm{univ}} \neq 0$ in `MvPolynomial ℕ ℤ`. -/
theorem completeBellUniversal_four_ne_zero : completeBellUniversal 4 ≠ 0 := by
  intro h0
  have heval := congrArg (MvPolynomial.aeval (fun _ : ℕ ↦ (1 : ℤ))) h0
  rw [aeval_completeBellUniversal, map_zero, completeBellPoly_four] at heval
  norm_num at heval

end Combinatorics.CompleteBell
